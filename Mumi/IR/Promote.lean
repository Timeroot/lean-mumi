/-
Copyright (c) 2026 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/
module

public import Lean
public import Mumi.Lowering
public import Mumi.CompileRecursors

/-!
# Indices Lean would promote to parameters

Lean promotes a prefix of an inductive's indices to parameters when every
constructor fixes them to fields of its own, at their places, and passes them
along unchanged (`inductive.autoPromoteIndices`): `inductive V : Nat → Type |
base (n : Nat) : V n` gets `V.rec : {a : Nat} → {motive : V a → Sort u} → motive
(V.base a) → (t : V a) → motive t`.  An induction-recursion keeps every index an
index, so its eliminators are declared under `_ir_unpromoted_` names and
restated here in the promoted shape:

* the promoted indices become implicit binders `a` after the parameters;
* each motive drops them, taking the value at `a`;
* each minor premise drops the fields that are them, reading `a` instead;
* the eliminator runs the unpromoted one at the motive `fun i … t => ∀ h : i =
  a, motive … (h ▸ t)`, each minor premise substituting its own field `i` by
  `a`, and at the end applies `rfl`.

At a constructor that `rfl` meets the substitution's, so every rule is `rfl`.
-/

public section

namespace Mumi.IR.Promote

open Lean Meta Elab Term

/-- How a binder of the unpromoted eliminator is restated. -/
private inductive Role where
  | param
  | motive (member : Nat)
  | minor
  | index (k : Nat)
  | major
  deriving Inhabited

/-- The roles of the binders of `ty`: `np` parameters, the motives (named `motive…`, numbered in
order), the major premise -- the last binder of a recursor, the first value binder of a case
split (`cases`) -- the implicit binders right before it its indices, the rest minor premises. -/
private def roles (np : Nat) (cases : Bool) (ty : Expr) : MetaM (Array Role) :=
  forallTelescope ty fun xs _ => do
    let decls ← xs.mapM (·.fvarId!.getDecl)
    let isMotive (k : Nat) := decls[k]!.userName.toString.startsWith "motive"
    let mut major := xs.size - 1
    if cases then
      let mut found := none
      for k in [np:xs.size] do
        if isMotive k || !decls[k]!.binderInfo.isExplicit then continue
        let ty ← whnfR decls[k]!.type
        if !ty.isForall && !ty.getAppFn.isFVar then
          found := some k
          break
      let some m := found | throwError "no major premise"
      major := m
    let mut idxStart := major
    while idxStart > np && !decls[idxStart - 1]!.binderInfo.isExplicit && !isMotive (idxStart - 1) do
      idxStart := idxStart - 1
    let mut out : Array Role := #[]
    let mut motives := 0
    for k in [:xs.size] do
      if k < np then out := out.push .param
      else if isMotive k then
        out := out.push (.motive motives)
        motives := motives + 1
      else if k == major then out := out.push .major
      else if idxStart ≤ k && k < major then out := out.push (.index (k - idxStart))
      else out := out.push .minor
    return out

/-- A hypothesis named as Lean names it: `x_ih` for the frontend's `_ir_ih_x`. -/
private def publicIH (n : Name) : Name :=
  match n with
  | .str .anonymous s => if s.startsWith "_ir_ih_" then Name.mkSimple ((s.drop 7).toString ++ "_ih") else n
  | _ => n

/-- `t`, at indices `i₁ … iₚ`, cast to `a₁ … aₚ` along `h₁ … hₚ`, one index at a time. -/
private def castAlong (t : Expr) (is as hs : Array Expr) : MetaM Expr := do
  let mut t := t
  for l in [:is.size] do
    let ty ← inferType t
    let motive ← withLocalDeclD `x (← inferType is[l]!) fun x => do
      mkLambdaFVars #[x] (ty.replaceFVar is[l]! x)
    t ← mkEqNDRec motive t hs[l]!
  return t

/-- A minor premise `d` (at the `Q`s) restated, its type, when `m'` is `none`; else the
unpromoted premise `m'` gives: each promoted field substituted by `a`, then `m'`. -/
private def minorOf (p : Nat) (d : Expr) (as : Array Expr) (qs : Array (Nat × Expr × Expr)) (m' : Option Expr) :
    MetaM Expr :=
  forallTelescope d fun xs concl => do
    let some (_, m, _) := qs.find? (fun (_, _, q) => concl.getAppFn == q) | throwError "no motive"
    let cargs := concl.getAppArgs
    let is := cargs.extract 0 p
    unless is.all (fun i => i.isFVar && xs.contains i) do throwError "a promoted index is no field"
    let others := xs.filter (!is.contains ·)
    -- a hypothesis: a `Q` at its conclusion
    let isIH (x : Expr) : MetaM (Option (Expr × Nat)) := do
      forallTelescope (← inferType x) fun zs c => do
        let some (_, m'', _) := qs.find? (fun (_, _, q) => c.getAppFn == q) | return none
        let a := c.getAppArgs
        return some (← mkForallFVars zs (mkAppN m'' (a.extract p a.size)), zs.size)
    let mut fields := #[]
    let mut ihs : Array (Expr × Expr × Nat) := #[]
    for x in others do
      match ← isIH x with
      | some (ty, nz) => ihs := ihs.push (x, ty, nz)
      | none => fields := fields.push x
    match m' with
    | none =>
      let concl' := mkAppN m (cargs.extract p cargs.size)
      let mut body := concl'
      for (x, ty, _) in ihs.reverse do
        body := .forallE (publicIH (← x.fvarId!.getUserName)) ty body .default
      return (← mkForallFVars fields body).replaceFVars is as
    | some m' =>
      let goal ← whnfCore concl
      let g ← mkFreshExprSyntheticOpaqueMVar goal
      let (hs, g0) ← g.mvarId!.introNP p
      let mut g' := g0
      let mut s : FVarSubst := {}
      for h in hs do
        let (s', g'') ← substCore g' (s.get h).fvarId! (symm := false) (fvarSubst := s)
        s := s'
        g' := g''
      g'.withContext do
        let ihVals ← ihs.mapM fun (x, _, nz) => do
          let x' := s.apply x
          -- its own binders only: past them its `Q` unfolds to the equations `rfl` answers
          forallBoundedTelescope (← inferType x') (some nz) fun zs _ => do
            let rfls ← as.mapM mkEqRefl
            mkLambdaFVars zs (mkAppN x' (zs ++ rfls))
        g'.assign (mkAppN m' (fields.map s.apply ++ ihVals))
      mkLambdaFVars xs (← instantiateMVars g)

/-- Walk the unpromoted eliminator's binders, restating each (see the module doc).  The
motives' restatements are kept as member ↦ (new motive, `Q`). -/
private partial def walk (np p : Nat) (srcC : Expr) (roles : Array Role)
    (indexNames : Array Name) (k : Nat) (ty : Expr) (args binders as : Array Expr) (qs : Array (Nat × Expr × Expr)) :
    MetaM (Expr × Expr) := do
  -- the promoted indices, once the parameters are bound
  if k == np && as.isEmpty && p > 0 then
    let .forallE _ firstMotive _ _ := ty | throwError "no motive after the parameters"
    let tys ← forallTelescope firstMotive fun ys _ => do
      let tys ← (ys.extract 0 p).mapM inferType
      for t in tys do
        if t.hasAnyFVar (fun f => ys.any (·.fvarId! == f)) then
          throwError "a promoted index's type depends on another index"
      return tys
    let decls := (Array.range p).map fun l =>
      (indexNames[l]?.getD (Name.mkSimple s!"a_{l}"), BinderInfo.implicit, fun (_ : Array Expr) => pure tys[l]!)
    return ← withLocalDecls decls fun as => walk np p srcC roles indexNames k ty args (binders ++ as) as qs
  match ty with
  | .forallE n d body bi =>
    match roles[k]! with
    | .param =>
      withLocalDecl n bi d fun x => walk np p srcC roles indexNames (k + 1) (body.instantiate1 x) (args.push x) (binders.push x) as qs
    | .motive j =>
      let mty ← forallTelescope d fun ys s => do
        let is := ys.extract 0 p
        let rest := ys.extract p (ys.size - 1)
        for r in rest do
          if (← inferType r).hasAnyFVar (fun f => is.any (·.fvarId! == f)) then
            throwError "an index after a promoted one depends on it"
        return (← mkForallFVars (rest.push ys.back!) s).replaceFVars is as
      withLocalDecl n .implicit mty fun m => do
        -- `Q`: the motive at `i`, as the new one at `a` when `i = a`
        let q ← forallTelescope d fun ys _ => do
          let is := ys.extract 0 p
          let rest := ys.extract p (ys.size - 1)
          let hdecls := (Array.range p).map fun l =>
            (Name.mkSimple s!"_ir_h{l}", BinderInfo.default, fun (_ : Array Expr) => mkEq is[l]! as[l]!)
          let q ← withLocalDecls hdecls fun hs => do
            let t' ← castAlong ys.back! is as hs
            mkForallFVars hs (mkAppN m (rest.push t'))
          mkLambdaFVars ys q
        walk np p srcC roles indexNames (k + 1) (body.instantiate1 q) (args.push q) (binders.push m) as (qs.push (j, m, q))
    | .index l =>
      if l < p then walk np p srcC roles indexNames (k + 1) (body.instantiate1 as[l]!) (args.push as[l]!) binders as qs
      else withLocalDecl n bi d fun x => walk np p srcC roles indexNames (k + 1) (body.instantiate1 x) (args.push x) (binders.push x) as qs
    | .major =>
      withLocalDecl `t bi d fun x => walk np p srcC roles indexNames (k + 1) (body.instantiate1 x) (args.push x) (binders.push x) as qs
    | .minor =>
      let newTy ← minorOf p d as qs none
      -- named by its constructor, as Lean names a minor premise
      let n ← forallTelescope newTy fun _ c => do
        let some ctor := c.getAppArgs.back?.bind (·.getAppFn.constName?) | return n
        return Name.mkSimple ctor.getString!
      withLocalDecl n bi newTy fun m' => do
        let v ← minorOf p d as qs (some m')
        walk np p srcC roles indexNames (k + 1) (body.instantiate1 v) (args.push v) (binders.push m') as qs
  | _ =>
    -- `ty` is `Q … t`: at `a` and the major, the new motive once `rfl` meets each `h`
    let some (_, m, q) := qs.find? (fun (_, _, q) => ty.getAppFn == q) | throwError "no motive at the end"
    let qargs := ty.getAppArgs
    let rfls ← as.mapM mkEqRefl
    let concl := mkAppN m (qargs.extract p qargs.size)
    let _ := q
    return (← mkForallFVars binders concl, ← mkLambdaFVars binders (mkAppN (mkAppN srcC args) rfls))

/-- Restate the eliminator `src` as `dst` with its first `p` indices as parameters.  Returns, per
minor premise, the restated premise's type (over the new binders) for the rules. -/
def promoteElim (np p : Nat) (cases : Bool) (src dst : Name) (indexNames : Array Name) :
    MetaM Unit := do
  let info ← getConstInfo src
  let us := info.levelParams.map mkLevelParam
  let srcC := Lean.mkConst src us
  let roles ← roles np cases info.type
  let (type, value) ← walk np p srcC roles indexNames 0 info.type #[] #[] #[] #[]
  let type ← instantiateMVars type
  let value ← instantiateMVars value
  let hints := ReducibilityHints.regular (getMaxHeight (← getEnv) value + 1)
  let decl := Declaration.defnDecl { name := dst, levelParams := info.levelParams, type, value, hints, safety := .safe }
  Lean.Elab.MultiuniverseInductive.addDeclNow decl
  -- its equation lemmas are made on demand, as a `def`'s
  enableRealizationsForConst dst
  try compileDecl decl (logErrors := false) catch _ => modifyEnv (addNoncomputable · dst)

/-- `X.rec_c` for `X.rec`: the rule's name, after the eliminator's. -/
private def ruleName (elim c : Name) : Name :=
  Name.mkStr elim.getPrefix (elim.getString! ++ "_" ++ c.getString!)

/-- The rules of the restated eliminator `dst` at each minor premise of its own motive's
constructors: its hypotheses at the fields are the restated recursors `recs` (by motive).  `rfl`
where the unpromoted one's is; else the unpromoted rule (`src`'s) read through `dst`. -/
def addRules (cases : Bool) (src dst : Name) (recs : Array Name) : TermElabM Unit := do
  let info ← getConstInfo dst
  let us := info.levelParams.map mkLevelParam
  let simpAttr ← ofExcept <| getAttributeImpl (← getEnv) `simp
  let rs ← roles 0 cases info.type
  let ruleTypes ← forallTelescope info.type fun xs concl => do
    let motives := (xs.zip rs).filterMap fun (x, r) => match r with | .motive _ => some x | _ => none
    let some majorAt := rs.findIdx? (· matches .major) | return #[]
    let idxAt := (Array.range xs.size).filter fun k => rs[k]! matches .index _
    let pre := xs.extract 0 (idxAt[0]?.getD majorAt)
    let self := concl.getAppFn
    let mut out := #[]
    for h : k in [:xs.size] do
      unless rs[k]! matches .minor do continue
      let m := xs[k]
      let r ← forallTelescope (← inferType m) fun ys mc => do
        unless mc.getAppFn == self do return none
        let cargs := mc.getAppArgs
        let some ctorApp := cargs.back? | return none
        let some c := ctorApp.getAppFn.constName? | return none
        let rest := cargs.extract 0 (cargs.size - 1)
        -- the eliminator at the constructor: its indices and major premise there
        let mut lhsArgs := #[]
        for h : i in [:xs.size] do
          if i == majorAt then lhsArgs := lhsArgs.push ctorApp
          else if let some l := idxAt.idxOf? i then lhsArgs := lhsArgs.push rest[l]!
          else lhsArgs := lhsArgs.push xs[i]
        let lhs := mkAppN (Lean.mkConst dst us) lhsArgs
        let vals ← ys.mapM fun y => do
          forallTelescope (← inferType y) fun zs c' => do
            let some j := motives.idxOf? c'.getAppFn | return y
            let some rj := recs[j]? | return y
            mkLambdaFVars zs (mkAppN (Lean.mkConst rj us) (pre ++ c'.getAppArgs))
        let rhs := mkAppN m vals
        -- the fields; a hypothesis is the recursion's value, not a binder
        let fields := (ys.zip vals).filterMap fun (y, v) => if v == y then some y else none
        let binders := ((Array.range xs.size).filter fun i => i != majorAt && !idxAt.contains i).map (xs[·]!) ++ fields
        return some (c, ← mkForallFVars binders (← mkEq lhs rhs), ← mkLambdaFVars binders (← mkEqRefl lhs))
      if let some r := r then out := out.push r
    return out
  for (c, type, value) in ruleTypes do
    let name := ruleName dst c
    if (← getEnv).contains name then continue
    let type ← instantiateMVars type
    let env ← getEnv
    let byRfl : TermElabM Unit := do
      Lean.Elab.MultiuniverseInductive.addDeclNow <| .thmDecl
        { name, levelParams := info.levelParams, type, value := ← instantiateMVars value }
    -- through the unpromoted rule, `dst` unfolded: what is left is `Eq.rec` at `rfl`
    let srcRule := ruleName src c
    let byRule : TermElabM Unit := do
      let g ← mkFreshExprSyntheticOpaqueMVar type
      let tac ← `(tactic| (intros; simp only [$(mkIdent dst):ident]; rw [$(mkIdent srcRule):ident]))
      let rest ← Lean.Elab.Tactic.run g.mvarId! (Lean.Elab.Tactic.evalTactic tac)
      for r in rest do r.refl
      Lean.Elab.MultiuniverseInductive.addDeclNow <| .thmDecl
        { name, levelParams := info.levelParams, type, value := ← instantiateMVars g }
    -- the unpromoted rule first where there is one: a rule that is not `rfl` there is not here
    -- either, and the kernel takes long to find that out (in lower mode, the whole recursion)
    let attempts := if env.contains srcRule then #[byRule, byRfl] else #[byRfl]
    let mut done := false
    let mut err : MessageData := m!"not by `rfl`, and no `{srcRule}`"
    for act in attempts do
      try
        act
        done := true
        break
      catch e =>
        setEnv env
        err := e.toMessageData
    unless done do
      trace[Mumi] "no rule `{name}`: {err}"
      continue
    simpAttr.add name default .global

/-- Restate the eliminators of a block with its first `p` indices promoted to parameters: each
`(src, dst, cases)`, `src` declared under an `_ir_unpromoted_` name; then their rules, and the
recursors and case splits registered for `induction` and `cases`.  `recs` are the restated
recursors in their motives' order, which a rule's hypotheses are at. -/
def promoteBlock (np p : Nat) (elims : Array (Name × Name × Bool)) (recs : Array Name) : TermElabM Unit := do
  -- the names Lean gives the indices, off the first unpromoted recursor's major premise
  let some (src0, _, _) := elims.find? (!·.2.2) | return
  let names ← do
    let ci ← getConstInfo src0
    let rs ← roles np false ci.type
    forallTelescope ci.type fun xs _ => do
      let idx := (Array.range xs.size).filter fun k => rs[k]! matches .index _
      (idx.extract 0 p).mapM (xs[·]!.fvarId!.getUserName)
  for (src, dst, cases) in elims do
    promoteElim np p cases src dst names
  for (src, dst, cases) in elims do
    addRules cases src dst recs
  for (_, dst, cases) in elims do
    Lean.Elab.MultiuniverseInductive.markElabAsElim dst (induction := !cases)

end Mumi.IR.Promote
