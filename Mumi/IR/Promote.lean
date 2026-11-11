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

open Lean Meta

/-- How a binder of the unpromoted eliminator is restated. -/
private inductive Role where
  | param
  | motive (member : Nat)
  | minor
  | index (k : Nat)
  | major
  deriving Inhabited

/-- The roles of the binders of `ty`: `np` parameters, the motives (named `motive…`), the major
premise (the first explicit binder at a member, after the motives), the indices just before it,
and the minor premises. -/
private def roles (members : Array Name) (np : Nat) (ty : Expr) : MetaM (Array Role) :=
  forallTelescope ty fun xs _ => do
    let mut out : Array Role := #[]
    let mut majorAt := none
    for h : k in [:xs.size] do
      let d ← xs[k].fvarId!.getDecl
      if k < np then continue
      if d.userName.toString.startsWith "motive" then continue
      if d.binderInfo.isExplicit then
        if let some _ := members.findIdx? (some · == (← whnfR d.type).getAppFn.constName?) then
          if majorAt.isNone then majorAt := some k
    let some major := majorAt | throwError "no major premise"
    let majorTy ← inferType xs[major]!
    let some mem := members.findIdx? (some · == majorTy.getAppFn.constName?) | throwError "no member"
    let numIdx ← forallTelescope (← getConstInfo members[mem]!).type fun ys _ => pure (ys.size - np)
    for h : k in [:xs.size] do
      let d ← xs[k].fvarId!.getDecl
      if k < np then out := out.push .param
      else if d.userName.toString.startsWith "motive" then
        let body ← forallTelescope d.type fun ys _ => do
          let some y := ys.back? | return none
          return members.findIdx? (some · == (← inferType y).getAppFn.constName?)
        let some j := body | throwError "a motive of no member"
        out := out.push (.motive j)
      else if k == major then out := out.push .major
      else if major - numIdx ≤ k && k < major then out := out.push (.index (k - (major - numIdx)))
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
private partial def walk (members : Array Name) (np p : Nat) (srcC : Expr) (roles : Array Role)
    (indexNames : Array Name) (k : Nat) (ty : Expr) (args binders as : Array Expr) (qs : Array (Nat × Expr × Expr)) :
    MetaM (Expr × Expr) := do
  -- the promoted indices, once the parameters are bound
  if k == np && as.isEmpty && p > 0 then
    let first ← getConstInfo members[0]!
    let tys ← forallTelescope (← instantiateForall first.type args) fun ys _ => do
      let tys ← (ys.extract 0 p).mapM inferType
      for t in tys do
        if t.hasAnyFVar (fun f => ys.any (·.fvarId! == f)) then
          throwError "a promoted index's type depends on another index"
      return tys
    let decls := (Array.range p).map fun l =>
      (indexNames[l]?.getD (Name.mkSimple s!"a_{l}"), BinderInfo.implicit, fun (_ : Array Expr) => pure tys[l]!)
    return ← withLocalDecls decls fun as => walk members np p srcC roles indexNames k ty args (binders ++ as) as qs
  match ty with
  | .forallE n d body bi =>
    match roles[k]! with
    | .param =>
      withLocalDecl n bi d fun x => walk members np p srcC roles indexNames (k + 1) (body.instantiate1 x) (args.push x) (binders.push x) as qs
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
        walk members np p srcC roles indexNames (k + 1) (body.instantiate1 q) (args.push q) (binders.push m) as (qs.push (j, m, q))
    | .index l =>
      if l < p then walk members np p srcC roles indexNames (k + 1) (body.instantiate1 as[l]!) (args.push as[l]!) binders as qs
      else withLocalDecl n bi d fun x => walk members np p srcC roles indexNames (k + 1) (body.instantiate1 x) (args.push x) (binders.push x) as qs
    | .major =>
      withLocalDecl `t bi d fun x => walk members np p srcC roles indexNames (k + 1) (body.instantiate1 x) (args.push x) (binders.push x) as qs
    | .minor =>
      let newTy ← minorOf p d as qs none
      -- named by its constructor, as Lean names a minor premise
      let n ← forallTelescope newTy fun _ c => do
        let some ctor := c.getAppArgs.back?.bind (·.getAppFn.constName?) | return n
        return Name.mkSimple ctor.getString!
      withLocalDecl n bi newTy fun m' => do
        let v ← minorOf p d as qs (some m')
        walk members np p srcC roles indexNames (k + 1) (body.instantiate1 v) (args.push v) (binders.push m') as qs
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
def promoteElim (members : Array Name) (np p : Nat) (src dst : Name) (indexNames : Array Name) :
    MetaM Unit := do
  let info ← getConstInfo src
  let us := info.levelParams.map mkLevelParam
  let srcC := mkConst src us
  let roles ← roles members np info.type
  let (type, value) ← walk members np p srcC roles indexNames 0 info.type #[] #[] #[] #[]
  let type ← instantiateMVars type
  let value ← instantiateMVars value
  let hints := ReducibilityHints.regular (getMaxHeight (← getEnv) value + 1)
  let decl := Declaration.defnDecl { name := dst, levelParams := info.levelParams, type, value, hints, safety := .safe }
  Lean.Elab.MultiuniverseInductive.addDeclNow decl
  try compileDecl decl (logErrors := false) catch _ => modifyEnv (addNoncomputable · dst)

/-- The rules of the restated eliminator `dst` of member `self`, `rfl`, at each minor premise
of a constructor of `self`: `X.rec_c` for the recursor, whose hypotheses are the recursors
`recs` (by member) at the fields, or `X.casesOn_c`. -/
def addRules (members : Array Name) (self : Nat) (dst : Name) (recs : Array Name) (ruleBase : String) :
    MetaM Unit := do
  let info ← getConstInfo dst
  let us := info.levelParams.map mkLevelParam
  let simpAttr ← ofExcept <| getAttributeImpl (← getEnv) `simp
  let ruleTypes ← forallTelescope info.type fun xs _ => do
    let decls ← xs.mapM (·.fvarId!.getDecl)
    let motives := (xs.zip decls).filter (fun (_, d) => d.userName.toString.startsWith "motive") |>.map (·.1)
    -- the major premise, and the indices before it
    let majorAt := xs.size - 1 - (if ruleBase == "casesOn" then
      ((decls.reverse.takeWhile fun d => d.binderInfo.isExplicit).size - 1) else 0)
    -- the indices: the implicit binders right before the major premise
    let mut idxStart := majorAt
    while idxStart > 0 && !decls[idxStart - 1]!.binderInfo.isExplicit &&
        !decls[idxStart - 1]!.userName.toString.startsWith "motive" do
      idxStart := idxStart - 1
    let pre := xs.extract 0 idxStart
    let mut out := #[]
    for h : k in [:xs.size] do
      let d := decls[k]!
      if k == majorAt || (idxStart ≤ k && k < majorAt) then continue
      unless d.binderInfo.isExplicit do continue
      let m := xs[k]
      let r ← forallTelescope d.type fun ys concl => do
        let some j := motives.idxOf? concl.getAppFn | return none
        unless j == self do return none
        let cargs := concl.getAppArgs
        let some ctorApp := cargs.back? | return none
        let some c := ctorApp.getAppFn.constName? | return none
        let rest := cargs.extract 0 (cargs.size - 1)
        -- the eliminator at the constructor: its indices and major premise there
        let mut lhsArgs := #[]
        for h : i in [:xs.size] do
          if i == majorAt then lhsArgs := lhsArgs.push ctorApp
          else if idxStart ≤ i && i < majorAt then lhsArgs := lhsArgs.push rest[i - idxStart]!
          else lhsArgs := lhsArgs.push xs[i]
        let lhs := mkAppN (mkConst dst us) lhsArgs
        let vals ← ys.mapM fun y => do
          forallTelescope (← inferType y) fun zs c' => do
            let some j' := motives.idxOf? c'.getAppFn | return y
            mkLambdaFVars zs (mkAppN (mkConst recs[j']! us) (pre ++ c'.getAppArgs))
        let rhs := mkAppN m vals
        let binders := (xs.extract 0 idxStart ++ xs.extract (majorAt + 1) xs.size) ++ ys
        let binders := binders.filter (fun x => x != xs[majorAt]!)
        return some (c, ← mkForallFVars binders (← mkEq lhs rhs), ← mkLambdaFVars binders (← mkEqRefl lhs))
      if let some r := r then out := out.push r
    return out
  for (c, type, value) in ruleTypes do
    let name := members[self]! ++ Name.mkSimple (ruleBase ++ "_" ++ c.getString!)
    if (← getEnv).contains name then continue
    try
      Lean.Elab.MultiuniverseInductive.addDeclNow <| .thmDecl
        { name, levelParams := info.levelParams, type := ← instantiateMVars type, value := ← instantiateMVars value }
      simpAttr.add name default .global
    catch e => trace[Mumi] "no rule `{name}`: {e.toMessageData}"

/-- Promote the first `p` indices of every member of a block whose eliminators were declared
under `_ir_unpromoted_` names: `X.rec`, `X.casesOn`, their rules, as Lean states them. -/
def promoteBlock (members : Array Name) (np p : Nat) : MetaM Unit := do
  -- the names Lean gives the indices, off the unpromoted recursor's major premise
  let names ← do
    let ci ← getConstInfo (members[0]! ++ `_ir_unpromoted_rec)
    forallTelescope ci.type fun xs _ => do
      let n := xs.size
      let numIdx ← forallTelescope (← getConstInfo members[0]!).type fun ys _ => pure (ys.size - np)
      (xs.extract (n - 1 - numIdx) (n - 1 - numIdx + p)).mapM (·.fvarId!.getUserName)
  for m in members do
    promoteElim members np p (m ++ `_ir_unpromoted_rec) (m ++ `rec) names
    promoteElim members np p (m ++ `_ir_unpromoted_casesOn) (m ++ `casesOn) names
  let recs := members.map (· ++ `rec)
  for h : k in [:members.size] do
    addRules members k (members[k] ++ `rec) recs "rec"
    addRules members k (members[k] ++ `casesOn) recs "casesOn"
  for m in members do
    Lean.Elab.MultiuniverseInductive.markElabAsElim (m ++ `rec) (induction := true)
    Lean.Elab.MultiuniverseInductive.markElabAsElim (m ++ `casesOn) (induction := false)

end Mumi.IR.Promote
