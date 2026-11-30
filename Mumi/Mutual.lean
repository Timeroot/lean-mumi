/-
Copyright (c) 2026 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/
module

public meta import Mumi.Options
public meta import Mumi.CompileRecursors
public meta import Mumi.Elab
public meta import Mumi.Rescue
public meta import Mumi.IR.Frontend
public meta import Mumi.IR.Family
public import Mumi.IR.Basic
public meta import Mumi.IR.RawDef
public meta import Lean.Elab.Declaration
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Closure

/-!
# Taking over `mutual`

Importing this module makes `mutual` accept heterogeneous inductive blocks,
proof-mediated induction-induction, and a bounded experimental IR fragment.

A `@[command_elab]` registered downstream runs *before* the builtin one, because
`Lean.KeyedDeclsAttribute` prepends.  `throwUnsupportedSyntax` hands the block
back to the builtin and rolls back any state the override touched.  So the
elaborator below is a filter: it either lowers the block or steps aside.

For a block mixing plain `inductive` and `def` declarations, stock Lean gets the
first attempt. Only its mixed-block rejection triggers the IR frontend. The
`mumi.mahlo` option selects the upper graph (default) or lower reflected carrier.
IR generation is transactional, including errors reported without exceptions.
A block of inductives that some other route leaves with a `Prop` member and no
recursor for it is read again through the IR frontend as well
(`retryIfWithoutRecursor`).

Otherwise it steps aside for everything except a block of plain `inductive`
declarations.  `mutual def`, `structure`, `class` and `coinductive` blocks reach
the same Lean code as before and keep their incremental elaboration.

A block of plain `inductive`s is lowered if `Lean.Elab.Command.checkHeaders`
would reject its headers for living in several universes.  Otherwise it goes to
Lean's `elabMutual`, and if that fails it is retried as an induction-inductive
block, which is the only way a homogeneous `mutual` whose members nest can
succeed.  `Mumi.Rescue` says why the retry waits for Lean to fail.

Set `mumi.enabled` to `false` to step aside unconditionally.
-/

public section

open Lean Lean.Elab Lean.Elab.Command

namespace Mumi

open Lean Meta in
/-- `congrArg motive eq : motive a = motive b` for `eq : a = b`, its ends given rather than read off
`eq`'s type: `mkCongrArg` reads them after `whnf`, which in lower mode may be where Meta sees
through a recursion the kernel does not unfold. -/
meta def congrArgAt (motive a b eq : Expr) : MetaM Expr := do
  let α ← inferType a
  let mty ← whnf (← inferType motive)
  let .forallE _ _ β _ := mty | throwError "congrArgAt: not a function{indentExpr motive}"
  if β.hasLooseBVars then throwError "congrArgAt: a dependent function{indentExpr motive}"
  return mkAppN (mkConst ``congrArg [← getLevel α, ← getLevel β]) #[α, β, a, b, motive, eq]

open Lean Meta in
/-- `e` with one definition unfolded where it computes first: under a projection, at the
structure projected; else at its head. -/
private meta partial def unfoldOnce (e : Expr) : MetaM (Option Expr) := do
  let e := e.headBeta
  if let .proj s i x := e then
    return (← unfoldOnce x).map fun x => .proj s i x
  let f := e.getAppFn
  if let .const n _ := f then
    if let some info ← getProjectionFnInfo? n then
      let args := e.getAppArgs
      if h : info.numParams < args.size then
        if let some x ← unfoldOnce args[info.numParams] then
          return some (mkAppN f (args.set info.numParams x))
  withTransparency .all <| unfoldDefinition? e

open Lean Meta in
/-- In `cur`, an application of an eliminator `K` with a rule `K_short` that is an instance of the
rule's left side: it, the rule there, and the rule's right side. -/
private meta def ruledIn (cur : Expr) (short : String) : MetaM (Option (Expr × Expr × Expr)) := do
  let env ← getEnv
  let cands := cur.foldConsts #[] fun n acc => if env.contains (n.appendAfter ("_" ++ short)) then acc.push n else acc
  for k in cands do
    let rule := k.appendAfter ("_" ++ short)
    let ri ← getConstInfo rule
    let prf := mkConst rule (← ri.levelParams.mapM fun _ => mkFreshLevelMVar)
    let (ms, _, rty) ← forallMetaTelescope (← inferType prf)
    let some (_, l, r) := rty.eq? | continue
    let some sub := cur.find? fun t => t.isAppOf k && t.getAppNumArgs == l.getAppNumArgs && !t.hasLooseBVars | continue
    unless ← isDefEq l sub do continue
    let eq ← instantiateMVars (mkAppN prf ms)
    if eq.hasMVar then continue
    return some (sub, eq, ← instantiateMVars r)
  return none

open Lean Meta in
/-- `lhs = rhs`, where unfolding `lhs` meets an eliminator `K` at constructor `short` with a rule
`K_short`: that subterm rewritten by it, and the rest `rfl`.  An eliminator published over the
frontend's computes at a constructor as the frontend's does, which at the universe written is
by its rule (the stage engine unfolds only by equation since the kernel renovation, lean4#13851). -/
private meta def ruleThroughUnfolding (lhs rhs : Expr) (short : String) : MetaM Expr := do
  let env ← getEnv
  let mut cur := lhs
  for _ in [:12] do
    -- an eliminator with a rule at this constructor, applied in `cur`
    -- a constructor the frontend holds under `_nested_` (one with a field at a copy of `Eq`) is
    -- that constructor in the frontend's eliminators
    let found ← match ← ruledIn cur short with
      | some f => pure (some f)
      | none => ruledIn cur ("_nested_" ++ short)
    if let some (sub, eq, r) := found then
      -- every occurrence, or where that does not type (one inside a proof already cast along the
      -- rule, as a minor premise's may be), one at a time
      let subTy ← inferType sub
      let motiveAt (occs : Occurrences) : MetaM (Option (Expr × Expr)) := do
        let body ← kabstract cur sub occs
        unless body.hasLooseBVars do return none
        let motive ← withLocalDeclD `z subTy fun z => mkLambdaFVars #[z] (body.instantiate1 z)
        unless ← isTypeCorrect motive do return none
        return some (motive, (body.instantiate1 r).headBeta)
      let mut chosen ← motiveAt .all
      if chosen.isNone then
        for i in [1:9] do
          if let some (m, after) ← motiveAt (.pos [i]) then
            if ← isDefEq after rhs then
              chosen := some (m, after)
              break
      let some (motive, after) := chosen | throwError "no motive at `{sub.getAppFn}` that types"
      unless ← isDefEq after rhs do throwError "past `{sub.getAppFn}`'s rule, not the right side"
      let step ← congrArgAt motive sub r eq
      return ← mkExpectedTypeHint step (← mkEq lhs rhs)
    let some next ← unfoldOnce cur | throwError "no eliminator with a rule at `{short}` in{indentExpr lhs}"
    cur := next
  throwError "no eliminator with a rule at `{short}` in{indentExpr lhs}"

/-- `mumi_rule c` closes `lhs = rhs` where unfolding `lhs` meets an eliminator with a rule at
constructor `c` (`K_c`), the rest being definitional: an equation of something defined by a
recursion, at the universe written, where the recursion unfolds only by its rules. -/
syntax (name := mumiRule) "mumi_rule " ident : tactic

open Lean Elab Tactic Meta in
@[tactic mumiRule] meta def evalMumiRule : Tactic := fun stx => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let some (_, lhs, rhs) := ty.eq? | throwError "mumi_rule: not an equation{indentExpr ty}"
  g.assign (← ruleThroughUnfolding lhs rhs stx[1].getId.toString)
  replaceMainGoal []

open Lean Meta in
/-- `E_c : E … (c fields) = minor fields ihs` for a published data member's eliminator `E` (`X.rec`,
`X.casesOn`) at each constructor, where it is not declared: by `rfl`, else through what it is built
on (`ruleThroughUnfolding`).  A hypothesis at a field is the recursion there, by the `.rec` of the
member whose motive it is at (`members`, in the motives' order); a constructor with a hypothesis at
no member's motive is left without its rule. -/
meta def addPublishedRules (members : Array Name) (mem : Name) (ctors : Array Name) (elim : Name) :
    MetaM Unit := do
  let some ei := (← getEnv).find? elim | return
  let us := ei.levelParams.map mkLevelParam
  for c in ctors do
    let short := c.getString!
    let name := elim.appendAfter ("_" ++ short)
    if (← getEnv).contains name then continue
    discard <| MultiuniverseInductive.attempt? `Mumi m!"no rule `{name}`" do
      forallTelescope ei.type fun xs _ => do
        let motives ← xs.filterM fun x => return (← x.fvarId!.getUserName).toString.startsWith "motive"
        -- the minor premise at `c`, and the major: the last binder at the member
        let mut minorAt? : Option Nat := none
        let mut majorAt? : Option Nat := none
        for i in [:xs.size] do
          let ty ← inferType xs[i]!
          let concl ← forallTelescope ty fun _ b => pure b
          if concl.getAppFn.isFVar && motives.contains concl.getAppFn then
            if let some a := concl.getAppArgs.back? then
              if a.getAppFn.isConstOf c then minorAt? := some i
          if ty.getAppFn.isConstOf mem then majorAt? := some i
        -- what every member's recursor shares: through the last minor premise
        let mut front := 0
        for i in [:xs.size] do
          let concl ← forallTelescope (← inferType xs[i]!) fun _ b => pure b
          if concl.getAppFn.isFVar && motives.contains concl.getAppFn then front := i + 1
        let some mi := minorAt? | throwError "no minor premise at `{c}`"
        let some ma := majorAt? | throwError "no major premise"
        let minor := xs[mi]!
        forallTelescope (← inferType minor) fun ys _ => do
          let mut fields := #[]
          let mut margs := #[]
          for y in ys do
            -- at the values of the hypotheses before it
            let yty := (← inferType y).replaceFVars (ys.extract 0 margs.size) margs
            let atMotive ← forallTelescope yty fun _ b => pure (b.getAppFn.isFVar && motives.contains b.getAppFn)
            unless atMotive do
              fields := fields.push y
              margs := margs.push y
              continue
            margs := margs.push <| ← forallTelescope yty fun dom b => do
              let some k := motives.idxOf? b.getAppFn | throwError "a hypothesis at no motive"
              -- past the members, a copy's motive: its recursor is the first member's `rec_i`
              let recM ← match members[k]? with
                | some m => pure (m ++ `rec)
                | none =>
                  let some m0 := members[0]? | throwError "a hypothesis at no member"
                  pure (Name.mkStr m0 s!"rec_{k + 1 - members.size}")
              unless (← getEnv).contains recM do throwError "no `{recM}`"
              -- the recursor past what is shared, at what the hypothesis' type says
              let f := mkAppN (mkConst recM us) (xs.extract 0 front)
              let (ms, _, rty) ← forallMetaTelescope (← inferType f)
              let atHyp ← isDefEq rty b
              -- in lower mode a recursion at a constructor (`A.rec … A.a0`) is its minor premise only
              -- by that constructor's rule: a proposition's hypothesis is had through the rules
              let byRules := !atHyp && (← isProp b)
              unless atHyp || byRules do throwError "`{recM}` is not at the hypothesis"
              -- a proof argument the unifier passes over (irrelevant) is what the hypothesis has there
              let rec assignAlong (x y : Expr) (fuel : Nat) : MetaM Unit := do
                match fuel with
                | 0 => pure ()
                | fuel + 1 =>
                  let x ← instantiateMVars x
                  unless x.hasExprMVar do return
                  if let .mvar m := x then
                    unless ← m.isAssigned do m.assign y
                    return
                  if x.getAppFn == y.getAppFn && x.getAppNumArgs == y.getAppNumArgs && x.getAppNumArgs > 0 then
                    for a in x.getAppArgs, a' in y.getAppArgs do assignAlong a a' fuel
              assignAlong rty b.headBeta 16
              let v ← instantiateMVars (mkAppN f ms)
              if byRules then
                if v.hasExprMVar then throwError "`{recM}` is not at the hypothesis"
                let rty ← instantiateMVars rty
                let goal ← mkFreshExprSyntheticOpaqueMVar (← mkEq rty b)
                let mut thms : SimpTheorems := {}
                for c' in ctors do
                  let r := elim.appendAfter ("_" ++ c'.getString!)
                  if (← getEnv).contains r then thms ← thms.addConst r
                let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
                let (rest, _) ← simpTarget goal.mvarId! ctx
                -- what is left is one statement at two proofs, the same to the kernel
                if let some g := rest then
                  try withDefault g.refl catch _ => pure ()
                if let some g := rest then
                  if !(← g.isAssigned) then throwError "`{recM}` is not at the hypothesis, nor by the rules:{indentExpr (← g.getType)}"
                return ← mkLambdaFVars dom (← mkEqMP (← instantiateMVars goal) v)
              mkLambdaFVars dom v
          -- `c` at the parameters and the fields, and the indices its type gives
          let cinfo ← getConstInfo c
          let np := cinfo.type.getForallArity - fields.size
          -- at the parameters the major's type gives: a nested occurrence's (`List A`) are not the block's
          let mty ← whnfR (← inferType xs[ma]!)
          let cps := if mty.getAppNumArgs ≥ np then mty.getAppArgs.extract 0 np else xs.extract 0 np
          let clvls ← match mty.getAppFn with
            | .const _ ls => if ls.length == cinfo.levelParams.length then pure ls else pure (cinfo.levelParams.map mkLevelParam)
            | _ => pure (cinfo.levelParams.map mkLevelParam)
          let capp := mkAppN (mkConst c clvls) (cps ++ fields)
          let cty ← whnfR (← inferType capp)
          let idx := cty.getAppArgs.extract np cty.getAppNumArgs
          let ni := idx.size
          let isIdx (i : Nat) : Bool := i < ma && i + ni ≥ ma
          let args := xs.mapIdx fun i x =>
            if i == ma then capp else if isIdx i then idx[i + ni - ma]! else x
          let lhs := mkAppN (mkConst elim us) args
          let rhs := mkAppN minor margs
          let keep := (xs.toList.zipIdx.filter fun (_, i) => i != ma && !isIdx i).map (·.1) |>.toArray
          let type ← mkForallFVars (keep ++ fields) (← mkEq lhs rhs)
          let byRfl ← mkLambdaFVars (keep ++ fields) (← mkEqRefl lhs)
          let env ← getEnv
          try addDecl (.thmDecl { name, levelParams := ei.levelParams, type, value := byRfl })
          catch ex =>
            trace[Mumi] "`{name}` not by `rfl`: {ex.toMessageData}"
            setEnv env
            let v ← mkLambdaFVars (keep ++ fields) (← ruleThroughUnfolding lhs rhs short)
            addDecl (.thmDecl { name, levelParams := ei.levelParams, type, value := v })
          modifyEnv fun env => addProtected env name
          -- `@[simp]`, as the frontend's own rules are
          let simpAttr ← ofExcept <| getAttributeImpl (← getEnv) `simp
          simpAttr.add name default .global

/--
`inj` and `injEq` for the constructors of the data members an induction-recursion
declared as definitions, read back through each member's `casesOn`. -/
meta def publishIRInjs (elems : Array Syntax) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let mut data : Array (Name × Array Name) := #[]
  let mut params := 0
  for e in elems do
    unless e[1].isOfKind ``Lean.Parser.Command.«inductive» do continue
    let mem := ns ++ e[1][1][0].getId
    let env ← getEnv
    unless (env.find? mem).any (·.isDefinition) do continue
    let ctors := e[1][4].getArgs.map fun c => mem ++ c[3].getId
    unless ctors.all env.contains && env.contains (mem ++ `casesOn) do continue
    if ← liftTermElabM do
        Meta.forallTelescope (← getConstInfo mem).type fun _ s => pure !s.isProp then
      data := data.push (mem, ctors)
      params := ← liftTermElabM (casesParams mem)
    liftTermElabM do
      if ← Meta.forallTelescope (← getConstInfo mem).type fun _ s => pure s.isProp then return
      let np ← casesParams mem
      if (← getEnv).contains (mem ++ `rec) then
        discard <| MultiuniverseInductive.attempt? `Mumi m!"no `recOn` for `{mem}`" <|
          addMajorFirst np mem (mem ++ `rec) (mem ++ `recOn)
      -- the published eliminators' rules, where they do not hold by `rfl`
      let written := elems.filter (·[1].isOfKind ``Lean.Parser.Command.«inductive») |>.map (ns ++ ·[1][1][0].getId)
      addPublishedRules written mem ctors (mem ++ `rec)
      addPublishedRules written mem ctors (mem ++ `casesOn)
      discard <| MultiuniverseInductive.attempt? `Mumi m!"no rules for `{mem}.casesOn`" <|
        addCaseRulesOverCopies np mem ctors
      for c in ctors do
        if (← getConstInfo c).isCtor then continue
        discard <| MultiuniverseInductive.attempt? `Mumi m!"no injectivity for `{c}`" <|
          addInjViaCases np mem c ctors
  -- the recursions over the nested occurrences (`A.rec_2 … (x :: xs)`), at the original
  -- inductive's constructors, as the members' are; where they are data
  unless data.isEmpty do
    let written := elems.filter (·[1].isOfKind ``Lean.Parser.Command.«inductive») |>.map (ns ++ ·[1][1][0].getId)
    let env ← getEnv
    if let some m0 := written.find? fun m => env.contains (Name.mkStr m s!"rec_1") then
      liftTermElabM do
        let mut k := 1
        while (← getEnv).contains (Name.mkStr m0 s!"rec_{k}") do
          let elim := Name.mkStr m0 s!"rec_{k}"
          discard <| MultiuniverseInductive.attempt? `Mumi m!"no rules for `{elim}`" do
            let ei ← getConstInfo elim
            Meta.forallTelescope ei.type fun xs _ => do
              let some maj := xs.back? | return
              let mty ← Meta.inferType maj
              if ← Meta.isProp mty then return
              let .const I _ := mty.getAppFn | return
              let some (.inductInfo ii) := (← getEnv).find? I | return
              addPublishedRules written I ii.ctors.toArray elim
          k := k + 1
  liftTermElabM <| addFactsOverRec params data
  -- structural recursion over the carriers that are structures with no indices, declared together,
  -- by their recursors with every other motive trivial; of a block with a nesting, by the ones over
  -- the copies, which are what reduces at a constructor with a nested field
  for (mem, _) in data do
    let env ← getEnv
    let some (.inductInfo ii) := env.find? (IndInd.subName mem) | continue
    if env.contains (IndInd.subName mem ++ `brecOn) then continue
    unless (← liftTermElabM <| Meta.forallTelescope ii.type fun xs _ => pure xs.size) == params do continue
    let level ← liftTermElabM <| Meta.forallTelescope ii.type fun _ s => pure s.sortLevel!
    for (r, cs) in [(`rec, `cases), (`_nested_rec, `_nested_cases)] do
      let env ← getEnv
      if env.contains (IndInd.subName mem ++ `brecOn) then continue
      let mems : Array IndInd.BRecOnMember := ii.all.toArray.map fun sub =>
        { name := sub.getPrefix, sub, recN := sub.getPrefix ++ r, casesN := sub.getPrefix ++ cs }
      unless mems.all fun m => env.contains m.recN && env.contains m.casesN do continue
      discard <| liftTermElabM <| MultiuniverseInductive.attempt? `Mumi m!"no `brecOn` for `{mem}`" do
        IndInd.addBRecOn params ii.levelParams level mems

/-- Whether a block elaborated by another route left something of it unsaid.  A `Prop` member with no
recursor: a proof there carries a datum nothing vouches for, the erasure's well-formedness being a
function of the data alone, so the type declared is not the least one either; only one encoding has
the well-formedness and the proofs in one `mutual`.  A constructor at a copy of a nested occurrence,
as of an equation between values of an indexed member.  A recursor with no motive for a `Prop`
member. -/
meta def leftWithoutRecursor (elems : Array Syntax) : CommandElabM Bool := do
  let ns ← getCurrNamespace
  let env ← getEnv
  let mut mems : Array (Name × Bool) := #[]
  for e in elems do
    unless e[1].isOfKind ``Lean.Parser.Command.«inductive» do continue
    let mem := ns ++ e[1][1][0].getId
    let some info := env.find? mem | continue
    let isProp ← liftTermElabM <| Meta.forallTelescope info.type fun _ s => pure s.isProp
    if isProp && !env.contains (mem ++ `rec) then return true
    mems := mems.push (mem, isProp)
    for c in e[1][4].getArgs do
      let some ci := env.find? (mem ++ c[3].getId) | continue
      if ci.type.getUsedConstants.any fun n => match n with
          | .str _ s => s.startsWith "nested_"
          | _ => false then return true
  -- Lean's own recursors have every motive
  for (m, isProp) in mems do
    if isProp || (env.find? m).any (·.isInductive) then continue
    let some r := env.find? (m ++ `rec) | continue
    for (p, pIsProp) in mems do
      if pIsProp && !r.type.getUsedConstants.contains p then return true
  return false

/-- The constructors' binders that `elems` writes without a type, `(p)`, with the types Lean inferred
for them when the block was read before: the IR frontend reads types off the syntax.  One it cannot
place is left as it is. -/
meta def withBinderTypes (elems : Array Syntax) : CommandElabM (Array Syntax) := do
  let ns ← getCurrNamespace
  elems.mapM fun e => do
    unless e[1].isOfKind ``Lean.Parser.Command.«inductive» do return e
    let mem := ns ++ e[1][1][0].getId
    let cs ← e[1][4].getArgs.mapM fun c => do
      let bs := c[4][0].getArgs
      let untyped (b : Syntax) : Bool :=
        b.isIdent || (b.isOfKind ``Lean.Parser.Term.explicitBinder ||
          b.isOfKind ``Lean.Parser.Term.implicitBinder ||
          b.isOfKind ``Lean.Parser.Term.strictImplicitBinder) && b[2].getNumArgs == 0
      unless bs.any untyped do return c
      let some info := (← getEnv).find? (mem ++ c[3].getId) | return c
      -- each binder's type, by name where the name is one binder's alone
      let types : Array (Name × Term) ← liftTermElabM <|
        withOptions (fun o => (o.setBool `pp.fieldNotation false).setBool `pp.proofs true) do
          Meta.forallTelescope info.type fun xs _ => do
            let names ← xs.mapM fun x => return (← x.fvarId!.getDecl).userName
            let mut out := #[]
            for x in xs, n in names do
              if n.hasMacroScopes || (names.filter (· == n)).size != 1 then continue
              let ty ← instantiateMVars (← Meta.inferType x)
              out := out.push (n, ← PrettyPrinter.delab ty)
            return out
      let mut bs' := #[]
      for b in bs do
        unless untyped b do
          bs' := bs'.push b
          continue
        let ids := if b.isIdent then #[b] else b[1].getArgs
        let tys := ids.map fun x => (types.find? (·.1 == x.getId)).map (·.2)
        if tys.any (·.isNone) then
          bs' := bs'.push b
          continue
        for x in ids, ty? in tys do
          let some ty := ty? | continue
          -- read back from its text, as the rest of the block is syntax as written
          let ty ← IndRec.parseTerm (← IndRec.text ty)
          let x : Ident := ⟨x⟩
          let ty : Term := ⟨ty⟩
          let b' ← if b.isOfKind ``Lean.Parser.Term.implicitBinder then `(bracketedBinder| {$x : $ty})
            else if b.isOfKind ``Lean.Parser.Term.strictImplicitBinder then `(bracketedBinder| ⦃$x : $ty⦄)
            else `(bracketedBinder| ($x : $ty))
          bs' := bs'.push b'.raw
      return c.setArg 4 (c[4].setArg 0 (c[4][0].setArgs bs'))
    return e.setArg 1 (e[1].setArg 4 (e[1][4].setArgs cs))

/-- What a block that `leftWithoutRecursor` is read as instead, from the state `before` it was read;
what it was read as stands if that does not go through. -/
meta def retryIfWithoutRecursor (before : Command.State) (elems : Array Syntax) : CommandElabM Unit := do
  unless ← leftWithoutRecursor elems do return
  trace[Mumi.rescue] "read again, with its proofs in one `mutual`"
  let after ← get
  let elems ← try withBinderTypes elems catch _ => pure elems
  set before
  let nmsgs := before.messages.reportedPlusUnreported.size
  let isInd (e : Syntax) := e[1].isOfKind ``Lean.Parser.Command.«inductive»
  let ok ← try
      withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) do
        let views ← IndInd.elemViews (elems.filter isInd)
        let bare := elems.map fun e =>
          if isInd e then e.setArg 1 (e[1].setArg 6 (e[1][6].setArg 0 (mkNullNode #[]))) else e
        IndRec.Family.carriersHere.set true
        try
          IndRec.elaborateAny bare
        finally
          IndRec.Family.carriersHere.set false
        publishIRInjs bare
        IndInd.deriveWrittenAgainstMembers views
      if ← errorLoggedSince nmsgs then
        let said ← ((← get).messages.reportedPlusUnreported.toList.drop nmsgs).filterMapM fun m => do
          if m.severity == .error then return some (← m.data.toString) else return none
        set after
        trace[Mumi.rescue] "the encoding with its proofs in one `mutual` said: {said}"
        return
      pure true
    catch ex =>
      set after
      trace[Mumi.rescue] "the encoding with its proofs in one `mutual` did not take: {ex.toMessageData}"
      return
  unless ok do set after

/-- Shared interception point for every Mumi `mutual` translation.  A mixed
`inductive`/`def` block tries stock Lean first and falls to the IR frontend; an
all-`inductive` block goes to the heterogeneous and induction-inductive routes;
everything else is deferred to Lean's own elaborator. -/
meta def elabMutualHeterogeneousCore : CommandElab := fun stx => do
  unless mumi.enabled.get (← getOptions) do
    throwUnsupportedSyntax
  let elems := stx[1].getArgs
  trace[Mumi.ir] "mutual gate: {stx.getKind}, IR = {IndRec.isIRBlock elems}"
  if IndRec.isIRBlock elems then
    let saved ← get
    let stockAccepted ← try
      -- Stock Lean gets the first opportunity, even for a syntactically mixed block.
      elabMutual stx
      pure true
    catch ex =>
      trace[Mumi.ir] "stock rejected: {ex.toMessageData}"
      unless (← ex.toMessageData.toString).startsWith "invalid mutual block:" do throw ex
      set saved
      pure false
    unless stockAccepted do
      try
        withExporting (isExporting := (← getScope).isPublic) do
        withoutCommandIncrementality true do
        withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) do
          -- `deriving` comes after: it is written against what the block publishes
          let isInd (e : Syntax) := e[1].isOfKind ``Lean.Parser.Command.«inductive»
          let views ← IndInd.elemViews (elems.filter isInd)
          let bare := elems.map fun e =>
            if isInd e then e.setArg 1 (e[1].setArg 6 (e[1][6].setArg 0 (mkNullNode #[]))) else e
          IndRec.elaborateAny bare
          publishIRInjs bare
          IndInd.deriveWrittenAgainstMembers views
      catch ex =>
        unless mumi.ir.debug.get (← getOptions) do set saved
        logException ex
    return
  let route ← classifyBlock elems
  if route == .stock then
    -- anything else keeps its incremental elaboration, and `mutual def` needs it
    unless elems.all (·[1].getKind == ``Lean.Parser.Command.«inductive») do
      throwUnsupportedSyntax
    -- a block Lean rejects may still be one whose members nest into each other,
    -- which denesting makes induction-inductive; or one whose nesting is applied
    -- to a constructor-local, which `Mumi.Denest` handles by making the local an
    -- index; or an induction-induction that reached here only because its members
    -- shadow globals of the same name, so its arities elaborated against those
    -- and `classifyBlock` saw nothing to route on
    let before ← get
    rescuing (elabMutual stx)
      #[("the induction-inductive retry, over the originals",
          -- a route this block may have no use for, whose complaints are no diagnosis
          disowning (IndInd.elabNestedInductive elems (requireBridge := true))),
        ("the induction-inductive retry", IndInd.elabNestedInductive elems),
        ("lowering the denested block",
          elabHeterogeneousInductive elems (requireHeterogeneous := true)),
        ("the induction-inductive retry, with the members shadowing the globals",
          IndInd.elabInductionInductive elems (requireIndInd := true)
            (requireDeriving := false))]
    retryIfWithoutRecursor before elems
    return
  let before ← get
  withExporting (isExporting := (← getScope).isPublic) do
  withoutCommandIncrementality true do
    match route with
    | .indind =>
      -- the bridge that hides what an induction-inductive block denested into is
      -- all or nothing, so a declaration the kernel rejects must be rejected
      -- here; otherwise `addDecl` checks in a background task and the error
      -- surfaces after the point where rollback was possible
      withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) do
        discardingInfoOnError (IndInd.elabInductionInductive elems)
    | _ =>
      -- over the originals if it can be, as a lowering of a data copy is not
      withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) do
      preferring (IndInd.elabNestedInductive elems (requireBridge := true) (onlyOverOriginals := true)) <|
        rescuing (elabHeterogeneousInductive elems)
          #[("the induction-inductive retry", IndInd.elabInductionInductive elems)]
    retryIfWithoutRecursor before elems

/-- `lhs = rhs` by `rfl`, checked by the kernel alone: the goal becomes an
auxiliary theorem whose proof is `Eq.refl lhs`, which nothing but the kernel
looks at.  What the IR frontend states at variables of the written universe
is definitional there, and stays so at any terms put for them, but Meta's
unifier can wander off into the stage engine where the kernel decides it at
once; the frontend closes such goals, a constructor nested in an index among
them, this way. -/
syntax (name := irKernelRfl) "ir_kernel_rfl" : tactic

open Lean Elab Tactic in
@[tactic irKernelRfl] meta def evalIrKernelRfl : Tactic := fun _ => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let some (_, lhs, _) := ty.eq? | throwError "ir_kernel_rfl: the goal is not an equation{indentExpr ty}"
  if ty.hasExprMVar then throwError "ir_kernel_rfl: the goal has metavariables{indentExpr ty}"
  -- the kernel asked here: an auxiliary theorem is checked later, past any `first` around this
  -- over the goal's locals, as the auxiliary theorem is
  let fvars := (← getLCtx).getFVars
  let ty' ← Term.levelMVarToParam (← Meta.mkForallFVars fvars ty)
  let lps := (collectLevelParams {} ty').params.toList
  let value ← Meta.mkLambdaFVars fvars (← Meta.mkEqRefl lhs)
  let check := Declaration.thmDecl { name := `_ir_kernel_rfl_check, levelParams := lps, type := ty', value }
  unless (Kernel.Environment.addDecl (← getEnv).toKernelEnv (← getOptions) check) matches .ok _ do
    throwError "ir_kernel_rfl: the kernel does not take{indentExpr ty}\nby `rfl`"
  g.assign (← Meta.mkAuxTheorem ty (← Meta.mkEqRefl lhs))
  replaceMainGoal []

open Lean Meta in
/-- `e` a layer in, with `HEq e e'`: a cast's value (`cast_heq`), a transport's (its `_heq` lemma),
or a reducible definition unfolded. -/
private meta def peelOne (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e ← instantiateMVars e
  if e.isAppOfArity ``cast 4 then
    let args := e.getAppArgs
    return some (args[3]!, mkAppN (mkConst ``cast_heq e.getAppFn.constLevels!) args)
  let .const n us := e.getAppFn | return none
  let lemma := n.appendAfter "_heq"
  if (← getEnv).contains lemma && (n.toString.endsWith "_tr") then
    let args := e.getAppArgs
    return some (args.back!, mkAppN (mkConst lemma us) args)
  -- a published recursor: a definition over the frontend's, which reaches no stage engine
  if let .str _ s := n then
    if (s == "rec" || s.startsWith "rec_" || s == "_data_rec" || s.startsWith "_data_rec_") &&
        ((← getEnv).find? n).any (·.isDefinition) then
      if let some e' ← unfoldDefinition? e then
        return some (e'.headBeta, ← mkHEqRefl e)
  -- not a projection: congruence reads it as it is (`projAsApp`)
  if (← getReducibilityStatus n) == .reducible && (← getProjectionFnInfo? n).isNone then
    if let some e' ← unfoldDefinition? e then
      return some (e'.headBeta, ← mkHEqRefl e)
  return none

open Lean Meta in
/-- `e` with a projection of a semantic piece computed: the frontend's semantic definitions
(`_ir_…_sem`) unfolded under projections, which reaches nothing of the stage engine. -/
private meta partial def computeProj (e : Expr) : MetaM (Option Expr) := do
  let isSem (n : Name) := n.components.any (·.toString.startsWith "_ir_") && n.toString.endsWith "_sem"
  let rec unfoldSem (x : Expr) : MetaM (Option Expr) := do
    match x with
    | .proj s i y => return (← unfoldSem y).map (.proj s i ·)
    | _ =>
      let .const n _ := x.getAppFn | return none
      if let some info ← getProjectionFnInfo? n then
        let args := x.getAppArgs
        if h : info.numParams < args.size then
          return (← unfoldSem args[info.numParams]).map fun y => mkAppN x.getAppFn (args.set info.numParams y)
        return none
      if isSem n then unfoldDefinition? x else return none
  -- a description's evaluation at a literal tuple: the signature's, which reaches no stage engine
  let struct? : Option Expr := match e with
    | .proj _ _ x => some x
    | _ => none
  if let some x := struct? then
    if x.getAppFn.isConstOf ``IR.Desc.eval then
      let e' ← whnf e
      return if e' == e then none else some e'
  if e.getAppFn.isConst then
    if let some info ← getProjectionFnInfo? e.getAppFn.constName! then
      if let some x := e.getAppArgs[info.numParams]? then
        if x.getAppFn.isConstOf ``IR.Desc.eval then
          let e' ← whnf e
          return if e' == e then none else some e'
  let some e' ← unfoldSem e | return none
  let e'' ← withReducible (whnf e')
  return if e'' == e then none else some e''

open Lean Meta in
/-- A projection as its projection function applied, so that congruence sees its index. -/
private meta def projAsApp (e : Expr) : MetaM Expr := do
  let .proj s i x := e | return e
  let some info := getStructureInfo? (← getEnv) s | return e
  let some f := info.getProjFn? i | return e
  -- the structure's own type, its parameters read off it: past a decode's type, which names it
  let xty ← whnf (← inferType x)
  let .const h us := xty.getAppFn | return e
  unless h == s do return e
  return mkAppN (mkConst f us) (xty.getAppArgs.push x)

open Lean Meta in
/-- `e` with every projection written as its projection function applied: the form the rules'
left sides are in, which `simp` matches. -/
private meta def projsAsApps (e : Expr) : MetaM Expr :=
  transform e (post := fun t => do
    if t.isProj then return .done (← projAsApp t) else return .done t)

open Lean Meta in
/-- `p`, a rule's left side, matched against `e` syntactically, its variables assigned outright:
`simp` checks each variable's type as it assigns it, up to reducible definitions, and a
constructor's field is often stated at a type only definitionally its rule's. -/
private meta partial def matchAssign (p e : Expr) : MetaM Bool := do
  let p ← instantiateMVars p
  if let .mvar m := p then
    if ← m.isAssigned then return ← matchAssign (← instantiateMVars p) e
    m.assign e
    return true
  match p, e with
  | .app f a, .app g b => return (← matchAssign f g) && (← matchAssign a b)
  | .const n _, .const n' _ => return n == n' && (← isDefEq p e)
  | .proj s i x, .proj s' i' y => return s == s' && i == i' && (← matchAssign x y)
  | _, _ => withReducible (isDefEq p e)

open Lean in
/-- The closed subterms of `t` that apply `head` to `n` arguments. -/
private meta partial def appsOf (head : Name) (n : Nat) (t : Expr) (acc : Array Expr) : Array Expr :=
  let acc := if t.isAppOf head && t.getAppNumArgs == n && !t.hasLooseBVars then acc.push t else acc
  match t with
  | .app f a => appsOf head n a (appsOf head n f acc)
  | .lam _ d b _ | .forallE _ d b _ => appsOf head n b (appsOf head n d acc)
  | .letE _ ty v b _ => appsOf head n b (appsOf head n v (appsOf head n ty acc))
  | .mdata _ x | .proj _ _ x => appsOf head n x acc
  | _ => acc

open Lean Meta in
/-- `e` with one subterm rewritten by one of the equations `names`, matched by `matchAssign`. -/
private meta def rewriteOnce (names : Array Name) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  for n in names do
    let ri ← getConstInfo n
    let ruleTy := ri.type
    let some l0 := (← forallTelescope ruleTy fun _ b => pure (b.eq?.map (·.2.1))) | continue
    let .const head _ := l0.getAppFn | continue
    let nargs := l0.getAppNumArgs
    let cands := appsOf head nargs e #[]
    for t in cands do
      let s ← saveState
      let prf := mkConst n (← ri.levelParams.mapM fun _ => mkFreshLevelMVar)
      let (ms, _, rty) ← forallMetaTelescope (← inferType prf)
      let some (_, l, r) := rty.eq? | s.restore; continue
      if ← matchAssign (← projsAsApps l) t then
        let eq ← instantiateMVars (mkAppN prf ms)
        let r ← instantiateMVars r
        if !eq.hasMVar && !r.hasMVar then
          let tTy ← inferType t
          for body in #[← kabstract e t] do
            unless body.hasLooseBVars do continue
            let motive ← withLocalDeclD `z tTy fun z => mkLambdaFVars #[z] (body.instantiate1 z)
            -- only where the rest does not depend on it: `simp`'s and the peel's other steps go there
            unless ← isTypeCorrect motive do continue
            let out := (body.instantiate1 r).headBeta
            if let some p ← (try some <$> congrArgAt motive t r eq catch _ => pure none) then
              return some (out, p)
      s.restore
  return none

open Lean Meta in
/-- `e` rewritten by `rules`, its projections as applications first: by the named equations
matched syntactically (`rewriteOnce`), then by `simp`. -/
private meta def simpBy (rules : Simp.Context × Array Name) (e : Expr) : MetaM Simp.Result := do
  let mut cur ← projsAsApps e
  let mut proof? : Option Expr := none
  for _ in [:16] do
    let some (e', p) ← rewriteOnce rules.2 cur | break
    proof? := some (← match proof? with | none => pure p | some q => mkEqTrans q p)
    cur := e'
  let r := (← Meta.simp cur rules.1).1
  let p? ← match proof?, r.proof? with
    | none, none => pure none
    | some p, none => pure (some p)
    | none, some q => pure (some q)
    | some p, some q => some <$> mkEqTrans p q
  -- the step to applications is definitional
  match p? with
  | none => return { expr := r.expr }
  | some p => return { expr := r.expr, proof? := some (← mkExpectedTypeHint p (← mkEq e r.expr)) }

open Lean Meta in
/-- A proof of `HEq a b`, the two one value under casts, transports and reducible definitions:
those peeled off either side, by their lemmas and never by the unifier, which past a decode
reaches the stage engine and does not come back. -/
private meta partial def peelHEq (rules : Simp.Context × Array Name) (a b : Expr) (fuel : Nat := 64) : MetaM Expr := do
  if fuel == 0 then throwError "mumi_peel: out of fuel"
  if ← withReducible (isDefEq a b) then return ← mkHEqRefl a
  -- a hypothesis that says so
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if let some (_, x, _, y) := t.heq? then
      if (← withReducible (isDefEq x a)) && (← withReducible (isDefEq y b)) then return d.toExpr
    if let some (_, x, y) := t.eq? then
      if (← withReducible (isDefEq x a)) && (← withReducible (isDefEq y b)) then return ← mkHEqOfEq d.toExpr
  let a ← projAsApp a
  let b ← projAsApp b
  -- a rule at either side as it stands, before anything of it is unfolded
  if let some (a', pa) ← rewriteOnce rules.2 a then
    return ← mkHEqTrans (← mkHEqOfEq pa) (← peelHEq rules a' b (fuel - 1))
  if let some (b', pb) ← rewriteOnce rules.2 b then
    return ← mkHEqTrans (← peelHEq rules a b' (fuel - 1)) (← mkHEqSymm (← mkHEqOfEq pb))
  -- through binders, the domains alike
  match a, b with
  | .forallE n d body bi, .forallE _ d' body' _ =>
    if ← withReducible (isDefEq d d') then
      let eq ← withLocalDecl n bi d fun x => do
        mkLambdaFVars #[x] (← mkEqOfHEq (← peelHEq rules (body.instantiate1 x) (body'.instantiate1 x) (fuel - 1)))
      return ← mkHEqOfEq (← mkAppM ``Mumi.IR.pi_congr #[eq])
  | .lam n d body bi, .lam _ d' body' _ =>
    if ← withReducible (isDefEq d d') then
      let eq ← withLocalDecl n bi d fun x => do
        mkLambdaFVars #[x] (← mkEqOfHEq (← peelHEq rules (body.instantiate1 x) (body'.instantiate1 x) (fuel - 1)))
      return ← mkHEqOfEq (← mkFunExt eq)
  | _, _ => pure ()
  -- argument by argument, at one head
  let mut congrErr : Option MessageData := none
  let sameHead : Bool := match a.getAppFn, b.getAppFn with
    | .const n _, .const n' _ => n == n'
    | .fvar f, .fvar f' => f == f'
    | _, _ => false
  if sameHead && a.getAppNumArgs == b.getAppNumArgs && a.getAppNumArgs > 0 &&
      (← isDefEq a.getAppFn b.getAppFn) then
    let attempt ← try some <$> do
      let thm ← mkHCongrWithArity a.getAppFn a.getAppNumArgs
      let mut args := #[]
      for x in a.getAppArgs, y in b.getAppArgs, k in thm.argKinds do
        let p ← peelHEq rules x y (fuel - 1)
        let p ← if k == .eq then mkEqOfHEq p else pure p
        args := args.push x |>.push y |>.push p
      pure (mkAppN thm.proof args)
      catch ex => do
        congrErr := some ex.toMessageData
        pure none
    if let some p := attempt then return p
  -- a semantic piece's projection computed
  if let some a' ← computeProj a then
    return ← mkHEqTrans (← mkHEqRefl a) (← peelHEq rules a' b (fuel - 1))
  if let some b' ← computeProj b then
    return ← mkHEqTrans (← peelHEq rules a b' (fuel - 1)) (← mkHEqRefl b')
  if let some (a', pa) ← peelOne a then
    return ← mkHEqTrans pa (← peelHEq rules a' b (fuel - 1))
  if let some (b', pb) ← peelOne b then
    return ← mkHEqTrans (← peelHEq rules a b' (fuel - 1)) (← mkHEqSymm pb)
  -- the two at one type, and one normal form by the rules
  if ← withReducible (isDefEq (← inferType a) (← inferType b)) then
    let ra := (← simpBy rules a)
    let rb := (← simpBy rules b)
    -- the semantic pieces' projections computed throughout, which is definitional
    let norm (e : Expr) : MetaM Expr := transform e (post := fun t => do
      match ← computeProj t with
      | some t' => return .visit t'
      | none => return .done t)
    if ← withReducible (isDefEq (← norm ra.expr) (← norm rb.expr)) then
      let pa ← ra.getProof
      let pb ← rb.getProof
      return ← mkHEqOfEq (← mkEqTrans pa (← mkEqSymm pb))
  -- a projection's structure rewritten by the rules, the projection carried along: `simp` does
  -- not rewrite there, the projection's type depending on it
  let rewriteMajor (e : Expr) : MetaM (Option (Expr × Expr)) := do
    let .const n _ := e.getAppFn | return none
    let some info ← getProjectionFnInfo? n | return none
    let args := e.getAppArgs
    unless info.numParams + 1 == args.size do return none
    let x := args[info.numParams]!
    let r ← simpBy rules x
    if r.expr == x then return none
    let f ← withLocalDeclD `z (← inferType x) fun z => mkLambdaFVars #[z] (mkAppN e.getAppFn (args.set! info.numParams z))
    return some (mkApp f r.expr |>.headBeta,
      ← mkAppOptM ``Mumi.IR.dcongrArg #[none, none, some f, none, none, some (← r.getProof)])
  if let some (a', pa) ← rewriteMajor a then
    return ← mkHEqTrans pa (← peelHEq rules a' b (fuel - 1))
  if let some (b', pb) ← rewriteMajor b then
    return ← mkHEqTrans (← peelHEq rules a b' (fuel - 1)) (← mkHEqSymm pb)
  -- else each side rewritten by the rules where they apply, and the two peeled again
  let ra := (← simpBy rules a)
  let rb := (← simpBy rules b)
  if ra.expr != a || rb.expr != b then
    let mid ← peelHEq rules ra.expr rb.expr (fuel - 1)
    return ← mkHEqTrans (← mkHEqOfEq (← ra.getProof)) (← mkHEqTrans mid (← mkHEqSymm (← mkHEqOfEq (← rb.getProof))))
  match congrErr with
  | some m => throwError "mumi_peel: no layer to peel off{indentExpr a}\nor{indentExpr b}\nnor argument by argument: {m}"
  | none => throwError "mumi_peel: no layer to peel off{indentExpr a}\nor{indentExpr b}"

/-- `mumi_peel` closes `HEq a b` or `a = b` where the two sides are one value under casts,
transports (`X_tr`, with `X_tr_heq`) and reducible definitions. -/
syntax (name := mumiPeel) "mumi_peel" (" [" ident,* "]")? : tactic

open Lean Elab Tactic Meta in
@[tactic mumiPeel] meta def evalMumiPeel : Tactic := fun stx => withMainContext do
  let g ← getMainGoal
  let mut thms : SimpTheorems ← (← ({} : SimpTheorems).addConst ``cast_eq).addConst ``Mumi.IR.decode_raise
  let mut names : Array Name := #[``Mumi.IR.decode_raise]
  if stx[1].getNumArgs > 0 then
    for id in stx[1][1].getSepArgs do
      if let some (n, _) := (← resolveGlobalName id.getId).head? then
        if (← getEnv).contains n then
          thms ← thms.addConst n
          names := names.push n
  -- the equations among the hypotheses too: an induction's, say
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← instantiateMVars d.type).isAppOfArity ``Eq 3 then
      thms ← thms.add (.fvar d.fvarId) #[] d.toExpr
  let rules := (← Simp.mkContext (config := { zetaDelta := true }) (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems), names)
  let ty ← whnfR (← instantiateMVars (← g.getType))
  if let some (_, a, _, b) := ty.heq? then
    g.assign (← mkExpectedTypeHint (← peelHEq rules a b) ty)
  else if let some (_, a, b) := ty.eq? then
    g.assign (← mkEqOfHEq (← peelHEq rules a b))
  else throwError "mumi_peel: not an equation{indentExpr ty}"
  replaceMainGoal []

/-- `mumi_gen [r, …]` rewrites the goal by the first equation `r` whose left side occurs in it,
every occurrence at once: where what is at it depends on it (a projection of a structure whose
fields' types read its earlier fields), which `simp` and `rw` rewrite only where nothing does. -/
syntax (name := mumiGen) "mumi_gen" " [" ident,* "]" : tactic

open Lean Elab Tactic Meta in
@[tactic mumiGen] meta def evalMumiGen : Tactic := fun stx => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  for id in stx[2].getSepArgs do
    let some (n, _) := (← resolveGlobalName id.getId).head? | continue
    unless (← getEnv).contains n do continue
    let ri ← getConstInfo n
    let prf := mkConst n (← ri.levelParams.mapM fun _ => mkFreshLevelMVar)
    let (ms, _, rty) ← forallMetaTelescope (← inferType prf)
    let some (_, l, _) := rty.eq? | continue
    let .const head _ := l.getAppFn | continue
    for t in appsOf head l.getAppNumArgs ty #[] do
      let s ← saveState
      let (ms, _, rty) ← forallMetaTelescope (← inferType prf)
      let some (_, l, r) := rty.eq? | s.restore; continue
      if ← withReducible (isDefEq l t) then
        let eq ← instantiateMVars (mkAppN prf ms)
        let r ← instantiateMVars r
        if eq.hasMVar || r.hasMVar then s.restore; continue
        let body ← kabstract ty t
        unless body.hasLooseBVars do s.restore; continue
        let motive ← withLocalDeclD `z (← inferType t) fun z => mkLambdaFVars #[z] (body.instantiate1 z)
        unless ← isTypeCorrect motive do s.restore; continue
        let ng ← mkFreshExprSyntheticOpaqueMVar (body.instantiate1 r).headBeta
        g.assign (← mkEqMPR (← congrArgAt motive t r eq) ng)
        replaceMainGoal [ng.mvarId!]
        return
      s.restore
  throwError "mumi_gen: no equation's left side in{indentExpr ty}"

/-- `mumi_idx [r, …]` closes an equation, or `HEq`, between semantic values that are one value
but for casts and the semantic rules `r, …` at constructors, as an index `_ir_Ctx_sem (Γ.ext A)`
against the piece `(_ir_Ctx_ext_sem …)._ir_val` it is by its rule: each side rewritten by the
rules where they apply, then argument by argument.  Nothing is unified past reducible
definitions, as in lower mode Meta's unifier sees through a decode where the kernel does not. -/
syntax (name := mumiIdx) "mumi_idx" (num)? " [" ident,* "]" : tactic
macro_rules
  | `(tactic| mumi_idx [$rs,*]) => `(tactic| mumi_idx 6 [$rs,*])
  | `(tactic| mumi_idx $n:num [$rs,*]) => do
    let ls : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) ← rs.getElems.mapM fun r => `(Lean.Parser.Tactic.simpLemma| $r:ident)
    let leaves ← `(tactic| first
      | with_reducible rfl
      | with_reducible exact HEq.rfl
      | with_reducible exact cast_heq _ _
      | with_reducible exact (cast_heq _ _).symm
      | (simp only [$ls,*]; done))
    -- argument by argument only so deep: past that, nothing the rules would close
    if n.getNat == 0 then return leaves
    let m := Lean.Syntax.mkNumLit (toString (n.getNat - 1))
    `(tactic| first
      | $leaves:tactic
      | (refine Mumi.IR.pi_congr fun _ => ?_; mumi_idx $m [$rs,*])
      | (funext _; mumi_idx $m [$rs,*])
      | ((try simp only [$ls,*]); congr 1 <;> mumi_idx $m [$rs,*]))

/-- `mumi_cast% [r, …] e`: `e` where it elaborates; else `e` at the expected type with the
equations `r, …` rewritten in it, cast back; else `e` as it is, cast along both types rewritten
alike.  At the universe a block is written at, a decoder is what its clause says only by its
equation (the stage engine is built by `Acc.rec'`, which since the kernel renovation,
lean4#13851, unfolds only so): a clause that reads one decoder's value at another's type, as
`El (Γ.ext A) B ⟨ρ, a⟩` reads a pair at `Env (Γ.ext A)`, is stated with such a cast, as a reader
would write it.  An equation not yet declared is passed over. -/
syntax (name := mumiCast) "mumi_cast% " "[" ident,* "] " term:max : term

open Lean Elab Term Meta in
@[term_elab mumiCast] meta def elabMumiCast : TermElab := fun stx expected? => do
  let e := stx[4]
  -- the expected type known first: what an unassigned part of it became would be whatever
  -- Meta saw through, which the kernel need not
  discard <| tryPostponeIfHasMVars expected? "mumi_cast%: the expected type is not known"
  let some expected := expected? | return ← elabTerm e none
  let expected ← instantiateMVars expected
  let attempt {α} (k : TermElabM α) : TermElabM (Option α) := do
    let s ← saveState
    try some <$> withoutErrToSorry k
    catch _ => s.restore; pure none
  if let some v ← attempt do
      let v ← elabTermEnsuringType e expected
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars v then
    return v
  -- a cast between what has come to be one type is none
  let mut thms : SimpTheorems ← (← ({} : SimpTheorems).addConst ``cast_eq).addConst ``Mumi.IR.decode_raise
  let mut resolved : Array Name := #[``Mumi.IR.decode_raise]
  for id in stx[2].getSepArgs do
    if let some (n, _) := (← resolveGlobalName id.getId).head? then
      if (← getEnv).contains n then
        thms ← thms.addConst n
        resolved := resolved.push n
  let ctx := (← Simp.mkContext (config := { zetaDelta := true }) (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems), resolved)
  let normal (t : Expr) : TermElabM Simp.Result := do simpBy ctx (← instantiateMVars t)
  -- `v : α` to `β` along `h : α = β`, its ends given: inferred, they would be what Meta sees
  -- through, which the kernel need not
  let castAlong (α β h v : Expr) : TermElabM Expr := do
    let u ← getLevel α
    return mkApp4 (mkConst ``cast [u]) α β h v
  let back (r : Simp.Result) (v : Expr) : TermElabM Expr := do
    match r.proof? with
    | none => return v
    | some h =>
      let u ← getLevel expected
      castAlong r.expr expected (mkApp4 (mkConst ``Eq.symm [.succ u]) (mkSort u) expected r.expr h) v
  let r ← normal expected
  if let some v ← attempt do
      let v ← elabTermEnsuringType e r.expr
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars v then
    return ← back r v
  let v ← elabTerm e none
  synthesizeSyntheticMVarsNoPostponing
  let v ← instantiateMVars v
  let vty ← inferType v
  let r' ← normal vty
  unless ← isDefEq r'.expr r.expr do
    -- the two types one but for casts and transports inside them: by `mumi_peel`'s means
    let peelErr ← IO.mkRef (none : Option MessageData)
    let some h ← attempt (do
        try return ← mkEqOfHEq (← peelHEq ctx vty expected)
        catch e => peelErr.set (some e.toMessageData); throw e)
      | throwError m!"mumi_cast%: {indentExpr v}\nis not at{indentExpr expected}\nby the equations given {resolved}: the one is{indentExpr r'.expr}\nthe other{indentExpr r.expr}\nnor by peeling: {(← peelErr.get).getD m!""}"
    return ← castAlong vty expected h v
  let v ← match r'.proof? with
    | none => pure v
    | some h => castAlong (← inferType v) r'.expr h v
  back r v

/-- `elabMutualHeterogeneousCore`, then the recursors of what it declared given compiled
companions (`Mumi.CompileRecursors`). -/
@[command_elab Lean.Parser.Command.«mutual»]
meta def elabMutualHeterogeneous : CommandElab := fun stx => do
  let before ← getEnv
  elabMutualHeterogeneousCore stx
  try liftTermElabM (compileSince before) catch _ => pure ()

end Mumi
