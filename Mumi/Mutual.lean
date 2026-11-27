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
      discard <| MultiuniverseInductive.attempt? `Mumi m!"no rules for `{mem}.casesOn`" <|
        addCaseRulesOverCopies np mem ctors
      for c in ctors do
        if (← getConstInfo c).isCtor then continue
        discard <| MultiuniverseInductive.attempt? `Mumi m!"no injectivity for `{c}`" <|
          addInjViaCases np mem c ctors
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
  g.assign (← Meta.mkAuxTheorem ty (← Meta.mkEqRefl lhs))
  replaceMainGoal []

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
  let mut thms : SimpTheorems := {}
  for id in stx[2].getSepArgs do
    if let some (n, _) := (← resolveGlobalName id.getId).head? then
      if (← getEnv).contains n then thms ← thms.addConst n
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let normal (t : Expr) : TermElabM Simp.Result := do return (← Meta.simp (← instantiateMVars t) ctx).1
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
  let r' ← normal (← inferType v)
  unless ← isDefEq r'.expr r.expr do
    throwError "mumi_cast%: {indentExpr v}\nis not at{indentExpr expected}\nby the equations given"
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
