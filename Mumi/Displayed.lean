/-
Copyright (c) 2026 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/
module

public import Mumi.Public
import Lean.Elab.App

public section

/-!
# One recursion over the data and the proofs of a block

A block whose data members take proofs of its `Prop` members -- `U.pi (a : U)
(b : El a → U) (h : Good a)` beside `Good : U → Prop` -- has, were Lean to
accept it, one recursor over all of it.  Its `Prop` motives are *displayed*:
after each index of data type they take the value the data recursion computed
there, `motive_2 : (a : U) → motive_1 a → Good a → Prop`, and every minor premise
takes a hypothesis at every field, the proofs included:

```lean
pi : (a : U) → (b : El a → U) → (h : Good a) → (a_ih : motive_1 a) →
  (b_ih : (x : El a) → motive_1 (b x)) → motive_2 a a_ih h → motive_1 (U.pi a b h)
```

An encoding that declares the data and the proofs apart has two recursions
instead: one over the data, with no hypothesis at a proof, and one over the
proofs into `Prop`, with none at a datum.  This module builds the joint one out
of those two, whatever the encoding:

* `G x r` -- *`r` is the recursion's value at `x`* -- by the data recursion into
  `M x → Prop`: at a constructor, there are values at the fields `G` relates to
  them and proofs of the displayed motives at the proofs, and `r` is the minor
  premise at all of that;
* `UNIQ`: `G` is functional, by the data recursion into `Prop`;
* `LEM`, by the recursion over the proofs: a displayed motive holds at any
  values `G` relates to the proof's indices.  At a `Prop` constructor, the
  values at its data fields are read off `G` at the indices that name them, which
  the constructor's conclusion does; a field named twice is read once, `UNIQ`
  saying the readings agree;
* `J' x : (r : M x) ×' G x r` by the data recursion, the hypotheses at proofs
  from `LEM`;
* `X.rec := (J' …).1` and `P.rec := LEM` at those values.

All that is said of a proof is in `Prop`, so nothing is chosen and no axiom is
used.  `X.rec` at a constructor unfolds to `J'` there, which the data recursion
reduces to the minor premise at the fields' values: each rule holds by `rfl`
exactly where the data recursion's own do.

A datum a `Prop` constructor takes without its conclusion naming it (`Ok.yes (t :
T)` beside `T.pi … (h : Ok)`), whose value needs the proofs inside it, takes an
induction over the data and the proofs at once, which a frontend may supply
(below); or, if nothing else in the constructor mentions it, any element at all,
one the minor premises give the value of, since the proof is the same proof.  A
function into the data at an index (`Ok : (Nat → T) → Prop`) has its values taken by
`LEM`, though the motive does not display them.  A field an index pins at a term
(`GOk (.mk .nil)`) is read at the minor premises' value there, through `UNIQ`.

What this does not reach, the caller publishing its own eliminators instead
(`publish`): such a datum with no such induction and no such element, or mentioned by
another field; and a field named in a constructor nested inside another index.
A field named twice whose member's recursion is higher order (`E.refl (a : A) :
E a a`), where `G` is functional only up to `funext`, costs `Quot.sound`.

Everything is assembled as terms and checked by the kernel alone: the
statements unfold (`G` at a constructor) only definitionally, and for a block
lowered at the universe it is written at, Meta's unifier does not follow that
unfolding in reasonable time.
-/

namespace Mumi.Displayed
open Lean Meta Lean.Elab.MultiuniverseInductive

/-- `addDecl`, what the kernel says of it given the declaration's name. -/
private def addDeclNamed (d : Declaration) : CoreM Unit := do
  try addDecl d catch e => throwError "{d.getNames}: {e.toMessageData}"

/-- `k` with the binders of `xs` given the annotation `bi`. -/
private def withInfos {α} (xs : Array Expr) (bi : BinderInfo → BinderInfo) (k : MetaM α) : MetaM α := do
  let infos ← xs.mapM fun x => do return (x.fvarId!, bi (← x.fvarId!.getDecl).binderInfo)
  withNewBinderInfos infos k

/-- A member of the block, as the frontend declared it. -/
structure Member where
  /-- The type former. -/
  name : Name
  prop : Bool
  /-- The constructors, as the writer has them. -/
  ctors : Array Name
  /-- A data member's: the data members whose motives its recursion over the
  data takes, in order. -/
  scope : Array Nat := #[]
  /-- Its recursion, where it is not `X.<internal>rec`: a data member's over the
  data, a `Prop` member's into `Prop` (or any sort) over the `Prop` members of
  its `scope`, all of them when that is empty. -/
  source : Name := .anonymous
  /-- What the joint recursion at it is called, where it is not `X.rec`. -/
  out : Name := .anonymous
  /-- Its minor premises' names, where the constructors' are not the writer's. -/
  minorNames : Array Name := #[]
  deriving Inhabited

/-- What the block is. -/
structure Input where
  numParams : Nat
  members : Array Member
  /-- What the frontend's own eliminators are called: `X.<internal>rec` and so on. -/
  internal : String
  /-- The members as the frontend's induction over everything takes them, where not as here. -/
  allOrder : Array Nat := #[]
  deriving Inhabited

private def Input.elim (inp : Input) (k : Nat) (s : String) : Name :=
  if s == "rec" && !inp.members[k]!.source.isAnonymous then inp.members[k]!.source
  else inp.members[k]!.name ++ Name.mkSimple (inp.internal ++ s)

/-- What the joint recursion at member `k` is called. -/
private def Input.out (inp : Input) (k : Nat) : Name :=
  let m := inp.members[k]!
  if m.out.isAnonymous then m.name ++ `rec else m.out

/-- The construction cannot be made for this block. -/
private def gap {α} (msg : MessageData) : MetaM α :=
  throwError m!"no joint recursor: {msg}"

/-- What a hypothesis of a minor premise is at: a field of a data member, or a
proof of a `Prop` member. -/
private inductive Kind where
  | data (field member : Nat)
  | proof (field member : Nat)
  deriving Inhabited

private def Kind.field : Kind → Nat
  | .data f _ | .proof f _ => f

private def Kind.member : Kind → Nat
  | .data _ m | .proof _ m => m

private def Kind.isData : Kind → Bool
  | .data .. => true
  | .proof .. => false

/-- The kinds of the hypotheses at fields `fields`, in order. -/
private def kindsOf (inp : Input) (fields : Array Expr) : MetaM (Array Kind) := do
  let mut out := #[]
  for i in [:fields.size] do
    let k? ← forallTelescope (← inferType fields[i]!) fun _ ty => do
      let ty := (← instantiateMVars ty).headBeta
      let .const n _ := ty.getAppFn | return none
      return inp.members.findIdx? (·.name == n)
    if let some k := k? then
      out := out.push (if inp.members[k]!.prop then .proof i k else .data i k)
  return out

/-- The block, with everything the construction is abstracted over bound. -/
private structure Ctx where
  inp : Input
  ps : Array Expr
  /-- The block's universes. -/
  blockLvls : List Name
  /-- The motive's universe. -/
  u : Name
  /-- Members in the recursion's order: as written, a `Prop` one after the data
  its motive displays. -/
  targets : Array Nat
  /-- By target. -/
  motives : Array Expr
  /-- By member, by constructor. -/
  minorOf : Array (Array Expr)
  /-- In the order bound. -/
  minors : Array Expr
  /-- By member, by index: the data member a `Prop` member's index is of. -/
  displayAt : Array (Array (Option Nat))
  /-- By member, by index: the data member an index is a function into.  `Ok : (Nat → T) → Prop`
  has a motive that does not take values there, but `LEM` does, which is how it comes by them. -/
  arrowAt : Array (Array (Option Nat)) := #[]
  /-- The data members with a `UNIQ`. -/
  uniq : Array Nat := #[]

private def Ctx.np (c : Ctx) : Nat := c.inp.numParams
private def Ctx.pre (c : Ctx) : Array Expr := c.ps ++ c.motives ++ c.minors
private def Ctx.lps (c : Ctx) : List Name := c.u :: c.blockLvls
private def Ctx.uLvl (c : Ctx) : Level := mkLevelParam c.u
private def Ctx.motiveOf (c : Ctx) (k : Nat) : Expr := c.motives[(c.targets.idxOf? k).get!]!

/-- An auxiliary constant of member `k`. -/
private def auxName (inp : Input) (k : Nat) (s : String) : Name :=
  inp.members[k]!.name ++ Name.mkSimple ("_joint_" ++ s)

/-- An auxiliary constant at everything the construction is abstracted over. -/
private def Ctx.aux (c : Ctx) (k : Nat) (s : String) : Expr :=
  mkAppN (mkConst (auxName c.inp k s) (c.lps.map mkLevelParam)) c.pre

private def constAt (n : Name) : MetaM Expr := do
  let info ← getConstInfo n
  return mkConst n (info.levelParams.map mkLevelParam)

/-- Member `k` at the parameters and `idx`. -/
private def Ctx.memberAt (c : Ctx) (k : Nat) (idx : Array Expr) : MetaM Expr := do
  return mkAppN (← constAt c.inp.members[k]!.name) (c.ps ++ idx)

/-- The arity of member `k` at the parameters. -/
private def Ctx.arity (c : Ctx) (k : Nat) : MetaM Expr := do
  instantiateForall (← getConstInfo c.inp.members[k]!.name).type c.ps

/-- A motive at index arguments, the values displayed after those that have
one, and a major premise. -/
private def Ctx.motiveApp (c : Ctx) (k : Nat) (args : Array Expr) (vals : Array (Option Expr)) (major : Expr) : Expr :=
  Id.run do
    let mut out := #[]
    for i in [:args.size] do
      out := out.push args[i]!
      if let some (some v) := vals[i]? then out := out.push v
    mkAppN (c.motiveOf k) (out.push major)

/-- Read a displayed motive's arguments back: the index arguments, and the
values after the displayed ones. -/
private def Ctx.splitDisplayed (c : Ctx) (k : Nat) (args : Array Expr) : Array Expr × Array Expr := Id.run do
  let shown := c.displayAt[k]!
  let mut idx := #[]
  let mut vals := #[]
  let mut i := 0
  for a in [:shown.size] do
    idx := idx.push args[i]!
    i := i + 1
    if shown[a]!.isSome then
      vals := vals.push args[i]!
      i := i + 1
  return (idx, vals)

/-- The member and index of constructor `n`, if it is one of the block's. -/
private def ctorOf? (inp : Input) (n : Name) : Option (Nat × Nat) := Id.run do
  for k in [:inp.members.size] do
    if let some ci := inp.members[k]!.ctors.idxOf? n then return some (k, ci)
  return none

/-- Constructor `ci` of member `k` at the parameters and `fields`: its index
arguments and itself. -/
private def Ctx.ctorAt (c : Ctx) (k ci : Nat) (fields : Array Expr) : MetaM (Array Expr × Expr) := do
  let ctor ← constAt c.inp.members[k]!.ctors[ci]!
  let res ← instantiateForall (← inferType ctor) (c.ps ++ fields)
  return (res.getAppArgs.extract c.np res.getAppNumArgs, mkAppN ctor (c.ps ++ fields))

/-- How many fields constructor `ci` of member `k` has. -/
private def Ctx.numFields (c : Ctx) (k ci : Nat) : MetaM Nat := do
  forallTelescope (← getConstInfo c.inp.members[k]!.ctors[ci]!).type fun xs _ => pure (xs.size - c.np)

/-- The recursion's value at `e`, where it can follow it: a field, by its
hypothesis; a constructor of the block, by its minor premise at such values.
As the specification reads it. -/
private partial def valueOf (inp : Input) (minorOf : Array (Array Expr)) (hyps : Array (Expr × Expr))
    (e : Expr) : MetaM (Option Expr) := do
  let e ← instantiateMVars e
  let f := e.getAppFn
  let args := e.getAppArgs
  if f.isFVar then
    return (hyps.find? (·.1 == f)).map fun (_, h) => mkAppN h args
  let .const n _ := f | return none
  let some (k, ci) := ctorOf? inp n | return none
  let some m := (minorOf[k]?).bind (·[ci]?) | return none
  let fieldArgs := args.extract inp.numParams args.size
  let mut v := mkAppN m fieldArgs
  let mut ty ← instantiateForall (← inferType m) fieldArgs
  while ty.isForall do
    let .forallE _ d body _ := ty | break
    let some h ← forallTelescope d fun dom concl => do
        let some val ← valueOf inp minorOf hyps concl.appArg! | return none
        return some (← mkLambdaFVars dom val)
      | return none
    v := mkApp v h
    ty := body.instantiate1 h
  return some v

/-- Bind the parameters, the motives and the minor premises of the joint
recursor, as the block's own would have them. -/
private def withSpec {α} (inp : Input) (k : Ctx → MetaM α) : MetaM α := do
  let mut blockLvls : List Name := []
  for m in inp.members do
    for l in (← getConstInfo m.name).levelParams do
      unless blockLvls.contains l do blockLvls := blockLvls ++ [l]
  let u := ((List.range (blockLvls.length + 1)).map fun i =>
    if i == 0 then `u else Name.mkSimple s!"u_{i}").find? (!blockLvls.contains ·) |>.getD `u
  let info0 ← getConstInfo inp.members[0]!.name
  forallBoundedTelescope info0.type inp.numParams fun ps _ => do
  withInfos ps (fun _ => .implicit) do
  let c0 : Ctx :=
    { inp, ps, blockLvls, u, targets := #[], motives := #[], minorOf := inp.members.map fun _ => #[],
      minors := #[], displayAt := #[] }
  let displayAt ← (Array.range inp.members.size).mapM fun k => do
    if !inp.members[k]!.prop then return #[]
    forallTelescope (← c0.arity k) fun idx _ => idx.mapM fun i => do
      let ty ← instantiateMVars (← inferType i)
      let .const n _ := ty.getAppFn | return none
      return (inp.members.findIdx? (·.name == n)).filter (!inp.members[·]!.prop)
  -- the members as written, a `Prop` one after the data its motive displays, and after the data
  -- whose constructors its own name: a value displayed at `(t, n) :: ts` is a minor premise of each
  let namedData ← (Array.range inp.members.size).mapM fun k => do
    if !inp.members[k]!.prop then return #[]
    let mut out : Array Nat := #[]
    for ctor in inp.members[k]!.ctors do
      for u in (← getConstInfo ctor).type.getUsedConstants do
        if let some (s, _) := ctorOf? inp u then
          if !inp.members[s]!.prop && !out.contains s then out := out.push s
    return out
  let mut targets : Array Nat := #[]
  while targets.size < inp.members.size do
    let some q := (Array.range inp.members.size).find? fun q =>
        !targets.contains q && (displayAt[q]!.all fun j? => j?.all targets.contains) &&
          namedData[q]!.all targets.contains
      | break
    targets := targets.push q
  let arrowAt ← (Array.range inp.members.size).mapM fun k => do
    if !inp.members[k]!.prop then return #[]
    forallTelescope (← c0.arity k) fun idx _ => idx.mapM fun i => do
      forallTelescope (← inferType i) fun dom ty => do
        if dom.isEmpty then return none
        let .const n _ := (← instantiateMVars ty).getAppFn | return none
        return (inp.members.findIdx? (·.name == n)).filter (!inp.members[·]!.prop)
  let c0 := { c0 with displayAt, targets, arrowAt }
  let motiveName (t : Nat) := Name.mkSimple (if targets.size == 1 then "motive" else s!"motive_{t + 1}")
  -- the motives, each over those before it
  let rec motivesFrom (t : Nat) (c : Ctx) (k' : Ctx → MetaM α) : MetaM α := do
    if h : t < targets.size then
      let mk := targets[t]
      let ty ← forallTelescope (← c.arity mk) fun idx _ => do
        let major ← c.memberAt mk idx
        if !inp.members[mk]!.prop then
          withLocalDeclD `t major fun x => mkForallFVars (idx.push x) (mkSort c.uLvl)
        else
          -- after each index of data type, the value there
          let shown ← (Array.range idx.size).filterMapM fun i => do
            let some j := displayAt[mk]![i]! | return none
            let ity ← instantiateMVars (← inferType idx[i]!)
            return some (i, mkAppN (c.motiveOf j) ((ity.getAppArgs.extract inp.numParams ity.getAppNumArgs).push idx[i]!))
          let v ← mkFreshUserName `v
          withLocalDecls (shown.map fun (_, ty) => (v, BinderInfo.default, fun _ => pure ty)) fun vs => do
          withLocalDeclD `t major fun x => do
            let mut binders := #[]
            for i in [:idx.size] do
              binders := binders.push idx[i]!
              if let some n := shown.findIdx? (·.1 == i) then binders := binders.push vs[n]!
            mkForallFVars (binders.push x) (mkSort .zero)
      withLocalDecl (motiveName t) .implicit ty fun m =>
        motivesFrom (t + 1) { c with motives := c.motives.push m } k'
    else k' c
  motivesFrom 0 c0 fun c1 => do
  -- the minor premises, each over those before it
  let order : Array (Nat × Nat) := targets.flatMap fun mk =>
    (Array.range inp.members[mk]!.ctors.size).map (mk, ·)
  let rec minorsFrom (i : Nat) (c : Ctx) (k' : Ctx → MetaM α) : MetaM α := do
    if h : i < order.size then
      let (mk, ci) := order[i]
      let ctor := inp.members[mk]!.ctors[ci]!
      let ty ← forallTelescope (← instantiateForall (← inferType (← constAt ctor)) ps) fun fields _ => do
        let (idx, self) ← c.ctorAt mk ci fields
        let kinds ← kindsOf inp fields
        let rec hypsFrom (j : Nat) (hyps : Array (Expr × Expr)) : MetaM Expr := do
          if h : j < kinds.size then
            let f := fields[kinds[j].field]!
            let hty ← forallTelescope (← inferType f) fun dom fty => do
              let fty := (← instantiateMVars fty).headBeta
              let args := fty.getAppArgs.extract inp.numParams fty.getAppNumArgs
              match kinds[j] with
              | .data _ jm => mkForallFVars dom (mkAppN (c.motiveOf jm) (args.push (mkAppN f dom)))
              | .proof _ jm =>
                let mut vals := #[]
                for a in [:args.size] do
                  if (displayAt[jm]![a]?).join.isSome then
                    let some v ← valueOf inp c.minorOf hyps args[a]!
                      | gap m!"the hypothesis at a proof in `{ctor}`, at {args[a]!}"
                    vals := vals.push (some v)
                  else vals := vals.push none
                mkForallFVars dom (c.motiveApp jm args vals (mkAppN f dom))
            let n := (← f.fvarId!.getDecl).userName.appendAfter "_ih"
            withLocalDeclD n hty fun ih => hypsFrom (j + 1) (hyps.push (f, ih))
          else
            let mut vals := #[]
            if inp.members[mk]!.prop then
              for a in [:idx.size] do
                if (displayAt[mk]![a]?).join.isSome then
                  let some v ← valueOf inp c.minorOf hyps idx[a]!
                    | gap m!"the conclusion of `{ctor}`, at {idx[a]!}"
                  vals := vals.push (some v)
                else vals := vals.push none
            mkForallFVars (fields ++ hyps.map (·.2)) (c.motiveApp mk idx vals self)
        hypsFrom 0 #[]
      let minorName := inp.members[mk]!.minorNames[ci]?.getD (Name.mkSimple ctor.getString!)
      withLocalDeclD minorName ty fun m =>
        minorsFrom (i + 1) { c with minorOf := c.minorOf.modify mk (·.push m), minors := c.minors.push m } k'
    else k' c
  minorsFrom 0 c1 k

/-! ## Terms by hand -/

private def mkExists (α p : Expr) : MetaM Expr := do
  return mkApp2 (mkConst ``Exists [← getLevel α]) α p

/-- `@Eq.ndrec α a motive h b e : motive b`, into `Prop`. -/
private def ndrec (α a motive h b e : Expr) : MetaM Expr := do
  return mkAppN (mkConst ``Eq.ndrec [.zero, ← getLevel α]) #[α, a, motive, h, b, e]

/-- What a datum's value is to satisfy: `G` at each point of its domain.  `d` is
the hypothesis' type, `∀ dom, M args (f dom)`. -/
private def factAt (c : Ctx) (j : Nat) (d x : Expr) : MetaM Expr :=
  forallTelescope d fun dom body => do
    let args := body.getAppArgs
    mkForallFVars dom (mkAppN (c.aux j "G") (args ++ #[mkAppN x dom]))

/-- From the hypothesis `ty` of minor premise `m` at `fields` on, with values
`acc` given to the ones before: `∃ x, fact x ∧ …` at a datum, `∃ p, …` at a
proof, and at the end `r = m fields acc`. -/
private partial def stmtFrom (c : Ctx) (m : Expr) (fields : Array Expr) (r : Expr)
    (ty : Expr) (ks : List Kind) (acc : Array Expr) : MetaM Expr := do
  match ks with
  | [] => mkEq r (mkAppN m (fields ++ acc))
  | kd :: ks =>
    let .forallE n d body _ := ty | throwError m!"a minor premise ended early at {ty}"
    withLocalDeclD n d fun x => do
      let rest ← stmtFrom c m fields r (body.instantiate1 x) ks (acc.push x)
      let inner ← if kd.isData then pure (mkAnd (← factAt c kd.member d x) rest) else pure rest
      mkExists d (← mkLambdaFVars #[x] inner)

/-- `G` at a constructor of the data, unfolded: the statement minor premise `m`
at `fields` makes of `r`. -/
private def graphStmt (c : Ctx) (m : Expr) (fields : Array Expr) (r : Expr) : MetaM Expr := do
  stmtFrom c m fields r (← instantiateForall (← inferType m) fields) (← kindsOf c.inp fields).toList #[]

/-- `G idx (X.c fields) r = graphStmt …`, with its two sides: by the data recursor's rule at the
constructor, `X.rec_c`, where it has one -- at the universe a block is written at, a recursion
unfolds only by equation since the kernel renovation (lean4#13851) -- and by `rfl` where not. -/
private def graphEqAt (c : Ctx) (s ci : Nat) (fields : Array Expr) (r : Expr) : MetaM (Expr × Expr × Expr) := do
  let (idx, self) ← c.ctorAt s ci fields
  let m := c.minorOf[s]![ci]!
  let g := mkAppN (c.aux s "G") (idx.push self)
  let lhs := mkApp g r
  let rhs ← graphStmt c m fields r
  let goal ← mkEq lhs rhs
  let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkSort .zero) lhs
  let ctor := c.inp.members[s]!.ctors[ci]!
  let rule := (c.inp.elim s "rec").appendAfter ("_" ++ ctor.getString!)
  unless (← getEnv).contains rule do return (← mkExpectedTypeHint refl goal, lhs, rhs)
  try
    let ri ← getConstInfo rule
    let prf := mkConst rule (← ri.levelParams.mapM fun _ => mkFreshLevelMVar)
    let (ms, _, rty) ← forallMetaTelescope (← inferType prf)
    let some (_, l, _) := rty.eq? | throwError "`{rule}` is no equation"
    let some body ← withTransparency .all <| unfoldDefinition? g | throwError "`G` does not unfold"
    unless ← withTransparency .all <| isDefEq l body.headBeta do throwError "`{rule}` is not at `G`"
    let eq ← instantiateMVars (mkAppN prf ms)
    if eq.hasMVar then throwError "`{rule}` at `G` leaves holes"
    return (← mkExpectedTypeHint (← mkCongrFun eq r) goal, lhs, rhs)
  catch _ => return (← mkExpectedTypeHint refl goal, lhs, rhs)

/-- `h : G … (X.c fields) r` as `graphStmt …`. -/
private def toGraph (c : Ctx) (s ci : Nat) (fields : Array Expr) (r h : Expr) : MetaM Expr := do
  let (eq, lhs, rhs) ← graphEqAt c s ci fields r
  return mkApp4 (mkConst ``Eq.mp [.zero]) lhs rhs eq h

/-- `h : graphStmt …` as `G … (X.c fields) r`. -/
private def ofGraph (c : Ctx) (s ci : Nat) (fields : Array Expr) (r h : Expr) : MetaM Expr := do
  let (eq, lhs, rhs) ← graphEqAt c s ci fields r
  return mkApp4 (mkConst ``Eq.mpr [.zero]) lhs rhs eq h

/-- The predicate an existential of `stmtFrom` is over, at its first hypothesis. -/
private def predAt (c : Ctx) (m : Expr) (fields : Array Expr) (r : Expr) (kd : Kind)
    (n : Name) (d body : Expr) (ks : List Kind) (acc : Array Expr) : MetaM Expr :=
  withLocalDeclD n d fun x => do
    let rest ← stmtFrom c m fields r (body.instantiate1 x) ks (acc.push x)
    if kd.isData then mkLambdaFVars #[x] (mkAnd (← factAt c kd.member d x) rest)
    else mkLambdaFVars #[x] rest

/-- A proof of `stmtFrom … ty ks acc`, each hypothesis' value, and at a datum
the proof of its fact, given by `supply`. -/
private partial def introFrom (c : Ctx) (m : Expr) (fields : Array Expr) (r : Expr)
    (supply : Kind → Expr → MetaM (Expr × Option Expr)) (ty : Expr) (ks : List Kind) (acc : Array Expr) :
    MetaM Expr := do
  match ks with
  | [] =>
    let rty ← inferType r
    return mkApp2 (mkConst ``Eq.refl [← getLevel rty]) rty r
  | kd :: ks' =>
    let .forallE n d body _ := ty | throwError m!"a minor premise ended early at {ty}"
    let (w, wf?) ← supply kd d
    let rest ← introFrom c m fields r supply (body.instantiate1 w) ks' (acc.push w)
    let p ← predAt c m fields r kd n d body ks' acc
    let proof ← match kd, wf? with
      | .data .., some wf =>
        let restW ← stmtFrom c m fields r (body.instantiate1 w) ks' (acc.push w)
        pure (mkApp4 (mkConst ``And.intro) (← factAt c kd.member d w) restW wf rest)
      | .data .., none => throwError "a datum without its fact"
      | .proof .., _ => pure rest
    return mkApp4 (mkConst ``Exists.intro [← getLevel d]) d p w proof

/-- Take apart a proof `h` of `stmtFrom … ty ks acc` in a proof of `goal`.  At a
datum, `hook` may say the value is another already at hand, with an equation
and that one's fact, and the rest is read at it.  `k` gets the values and
proofs, the facts of the data, and the closing equation. -/
private partial def destructFrom (c : Ctx) (m : Expr) (fields : Array Expr) (r : Expr) (goal : Expr)
    (hook : Kind → Expr → Expr → Expr → MetaM (Option (Expr × Expr × Expr)))
    (h : Expr) (ty : Expr) (ks : List Kind) (acc facts : Array Expr)
    (k : Array Expr → Array Expr → Expr → MetaM Expr)
    (deeper : Kind → Expr → Expr → Expr → ((Expr × Expr × Expr) → MetaM Expr) → MetaM (Option Expr) :=
      fun _ _ _ _ _ => pure none) : MetaM Expr := do
  match ks with
  | [] => k acc facts h
  | kd :: ks' =>
    let .forallE n d body _ := ty | throwError m!"a minor premise ended early at {ty}"
    let p ← predAt c m fields r kd n d body ks' acc
    let cont ← withLocalDeclD n d fun x => do
      let px := (p.bindingBody!.instantiate1 x)
      withLocalDeclD `h px fun hx => do
        let inner ← if kd.isData then do
            let fx ← factAt c kd.member d x
            let restX ← stmtFrom c m fields r (body.instantiate1 x) ks' (acc.push x)
            let fact := mkApp3 (mkConst ``And.left) fx restX hx
            let rest := mkApp3 (mkConst ``And.right) fx restX hx
            -- the rest, read at a value already at hand
            let atValue : (Expr × Expr × Expr) → MetaM Expr := fun (y, e, fy) => do
              let mot ← withLocalDeclD n d fun z => do
                mkLambdaFVars #[z] (← stmtFrom c m fields r (body.instantiate1 z) ks' (acc.push z))
              let rest' ← ndrec d x mot rest y e
              destructFrom c m fields r goal hook rest' (body.instantiate1 y) ks' (acc.push y) (facts.push fy) k deeper
            match ← hook kd d x fact with
            | some triple => atValue triple
            | none =>
              match ← deeper kd d x fact atValue with
              | some done => pure done
              | none => destructFrom c m fields r goal hook rest (body.instantiate1 x) ks' (acc.push x) (facts.push fact) k deeper
          else destructFrom c m fields r goal hook hx (body.instantiate1 x) ks' (acc.push x) facts k deeper
        mkLambdaFVars #[x, hx] inner
    return mkAppN (mkConst ``Exists.elim [← getLevel d]) #[d, p, goal, h, cont]

/-! ## The construction -/

/-- A data member's recursion over the data at an elimination universe. -/
private def Ctx.dataRec (c : Ctx) (k : Nat) (lvl : Level) : MetaM Expr := do
  let info ← getConstInfo (c.inp.elim k "rec")
  let some e := info.levelParams.find? (!c.blockLvls.contains ·)
    | gap m!"`{info.name}` has no universe to eliminate into"
  return mkConst info.name (info.levelParams.map fun n => if n == e then lvl else mkLevelParam n)

/-- The binder types of the `n` minor premises a recursor takes after `args`. -/
private def minorTypes (rec : Expr) (args : Array Expr) (n : Nat) : MetaM (Array Expr) := do
  let mut ty ← instantiateForall (← inferType rec) args
  let mut out := #[]
  for _ in [:n] do
    let .forallE _ d b _ := ty | throwError "the recursor has fewer minor premises than constructors"
    out := out.push d
    ty := b
  return out

/-- A recursion's minor premise as a lambda over the binders its type has: the
fields and the hypotheses. -/
private def minorLambda (minorTy : Expr) (numFields : Nat) (body : Array Expr → Array Expr → MetaM Expr) :
    MetaM Expr :=
  forallTelescope minorTy fun xs _ => do
    mkLambdaFVars xs (← body (xs.extract 0 numFields) (xs.extract numFields xs.size))

/-- `fun idx x => body idx x` over member `k`. -/
private def Ctx.overMember (c : Ctx) (k : Nat) (body : Array Expr → Expr → MetaM Expr) : MetaM Expr := do
  forallTelescope (← c.arity k) fun idx _ => do
    withLocalDeclD `x (← c.memberAt k idx) fun x => do
      mkLambdaFVars (idx.push x) (← body idx x)

/-- `∀ idx x, body idx x` over member `k`. -/
private def Ctx.forallMember (c : Ctx) (k : Nat) (body : Array Expr → Expr → MetaM Expr) : MetaM Expr := do
  forallTelescope (← c.arity k) fun idx _ => do
    withLocalDeclD `x (← c.memberAt k idx) fun x => do
      mkForallFVars (idx.push x) (← body idx x)

/-- A definition or theorem over everything the construction is abstracted over. -/
private def Ctx.add (c : Ctx) (name : Name) (type value : Expr) (thm : Bool) : MetaM Unit := do
  let type ← mkForallFVars c.pre type
  let value ← mkLambdaFVars c.pre value
  if thm then addDeclNamed (.thmDecl { name, levelParams := c.lps, type, value })
  else addDef name c.lps type value (hints := some .abbrev)

/-- One recursion of the data, over `scope`, at motives `mots` and with a minor
premise at each constructor built by `minor` from the member, the constructor,
the fields and the hypotheses the recursion gives at those in `scope`. -/
private def Ctx.recursion (c : Ctx) (scope : Array Nat) (lvl : Level) (mots : Array Expr)
    (minor : Nat → Nat → Array Expr → Array Expr → MetaM Expr) : MetaM (Array Expr) := do
  let rec0 ← c.dataRec scope[0]! lvl
  let n := scope.foldl (fun n s => n + c.inp.members[s]!.ctors.size) 0
  let tys ← minorTypes rec0 (c.ps ++ mots) n
  let mut out := #[]
  let mut i := 0
  for s in scope do
    for ci in [:c.inp.members[s]!.ctors.size] do
      out := out.push (← minorLambda tys[i]! (← c.numFields s ci) (minor s ci))
      i := i + 1
  return out

/-- The hypotheses the recursion over `scope` gives at `fields`: one per datum of the scope, in order. -/
private def scopedIhs (scope : Array Nat) (kinds : Array Kind) (ihs : Array Expr) : Array (Nat × Expr) := Id.run do
  let mut out := #[]
  let mut n := 0
  for kd in kinds do
    if let .data f j := kd then
      if scope.contains j then
        out := out.push (f, ihs[n]!)
        n := n + 1
  return out

/-- `G` for the members of `scope`. -/
private def Ctx.addGraph (c : Ctx) (scope : Array Nat) : MetaM Unit := do
  let lvl := mkLevelMax' (mkLevelSucc .zero) c.uLvl
  let mots ← scope.mapM fun s => c.overMember s fun idx x =>
    mkArrow (mkAppN (c.motiveOf s) (idx.push x)) (mkSort .zero)
  let minors ← c.recursion scope lvl mots fun s ci fs ihs => do
    let kinds ← kindsOf c.inp fs
    let (idx, self) ← c.ctorAt s ci fs
    let ihAt := scopedIhs scope kinds ihs
    let m := c.minorOf[s]![ci]!
    -- the facts: the recursion's own predicate at a field of the scope, `G` elsewhere
    let rec go (ty : Expr) (ks : List Kind) (acc : Array Expr) (r : Expr) : MetaM Expr := do
      match ks with
      | [] => mkEq r (mkAppN m (fs ++ acc))
      | kd :: ks =>
        let .forallE n d body _ := ty | throwError m!"a minor premise ended early at {ty}"
        withLocalDeclD n d fun x => do
          let rest ← go (body.instantiate1 x) ks (acc.push x) r
          let inner ← if let .data f j := kd then do
              let fact ← match ihAt.find? (·.1 == f) with
                | some (_, ih) => forallTelescope d fun dom _ => mkForallFVars dom (mkApp (mkAppN ih dom) (mkAppN x dom))
                | none => factAt c j d x
              pure (mkAnd fact rest)
            else pure rest
          mkExists d (← mkLambdaFVars #[x] inner)
    withLocalDeclD `r (mkAppN (c.motiveOf s) (idx.push self)) fun r => do
      mkLambdaFVars #[r] (← go (← instantiateForall (← inferType m) fs) kinds.toList #[] r)
  for s in scope do
    let recS ← c.dataRec s lvl
    let value ← c.overMember s fun idx x => pure (mkAppN recS (c.ps ++ mots ++ minors ++ idx ++ #[x]))
    let type ← c.forallMember s fun idx x => mkArrow (mkAppN (c.motiveOf s) (idx.push x)) (mkSort .zero)
    c.add (auxName c.inp s "G") type value false

/-- The data members `G` is functional at with no `funext`: those whose
constructors' data fields are first order, of members that are so too. -/
private def Ctx.firstOrder (c : Ctx) : MetaM (Array Nat) := do
  -- each member's constructors' data fields: whether all first order, and of which members
  let mut deps : Array (Option (Array Nat)) := #[]
  for s in [:c.inp.members.size] do
    if c.inp.members[s]!.prop then
      deps := deps.push none
      continue
    let mut ms : Option (Array Nat) := some #[]
    for ci in [:c.inp.members[s]!.ctors.size] do
      let r ← forallTelescope (← instantiateForall (← inferType (← constAt c.inp.members[s]!.ctors[ci]!)) c.ps)
        fun fields _ => do
          let mut out := #[]
          for kd in ← kindsOf c.inp fields do
            if kd.isData then
              let higher ← forallTelescope (← inferType fields[kd.field]!) fun dom _ => pure !dom.isEmpty
              if higher then return none
              out := out.push kd.member
          return some out
      ms := match ms, r with
        | some a, some b => some (a ++ b)
        | _, _ => none
    deps := deps.push ms
  -- the greatest set closed under them
  let mut q := (Array.range c.inp.members.size).filter fun s => deps[s]!.isSome
  let mut changed := true
  while changed do
    let q' := q.filter fun s => deps[s]!.get!.all q.contains
    changed := q'.size != q.size
    q := q'
  return q

/-- Every data member: those `G` is functional at, up to `funext`. -/
private def Ctx.dataMembers (c : Ctx) : MetaM (Array Nat) :=
  return (Array.range c.inp.members.size).filter fun k => !c.inp.members[k]!.prop

/-- `x = y` for two values of a data field, the hypothesis' type `d` being `∀ dom, M args (f dom)`:
pointwise, by `uniq args dom`, and by `funext` over `dom`. -/
private def equalAt (d x y fx fy : Expr) (uniq : Array Expr → Array Expr → MetaM Expr) : MetaM Expr := do
  forallTelescope d fun dom body => do
    let args := (← whnfCore body).getAppArgs
    let mut pf := mkAppN (← uniq args dom) #[mkAppN x dom, mkAppN y dom, mkAppN fx dom, mkAppN fy dom]
    let mut lhs := mkAppN x dom
    let mut rhs := mkAppN y dom
    for z in dom.reverse do
      let α ← inferType z
      let β ← inferType lhs
      let f := (← mkLambdaFVars #[z] lhs)
      let g := (← mkLambdaFVars #[z] rhs)
      let fn (e : Expr) : Expr := match e with
        | .lam n t b _ => .lam n t b .default
        | e => e
      pf := mkApp5 (mkConst ``funext [← getLevel α, ← getLevel β]) α (fn (← mkLambdaFVars #[z] β)) (fn f) (fn g)
        (fn (← mkLambdaFVars #[z] pf))
      lhs := f.eta
      rhs := g.eta
    return pf

/-- `UNIQ` for the members of `scope` in `q`: `G x r → G x r' → r = r'`, the
others at `True`. -/
private def Ctx.addUniq (c : Ctx) (scope q : Array Nat) : MetaM Unit := do
  let stmt (s : Nat) (idx : Array Expr) (x : Expr) : MetaM Expr := do
    let mty := mkAppN (c.motiveOf s) (idx.push x)
    withLocalDeclD `r mty fun r => withLocalDeclD `r' mty fun r' => do
      let g := mkAppN (c.aux s "G") (idx ++ #[x])
      withLocalDeclD `hr (mkApp g r) fun hr => withLocalDeclD `hr' (mkApp g r') fun hr' => do
        mkForallFVars #[r, r', hr, hr'] (← mkEq r r')
  let mots ← scope.mapM fun s => c.overMember s fun idx x =>
    if q.contains s then stmt s idx x else pure (mkConst ``True)
  let minors ← c.recursion scope .zero mots fun s ci fs ihs => do
    unless q.contains s do return mkConst ``True.intro
    let kinds ← kindsOf c.inp fs
    let (idx, self) ← c.ctorAt s ci fs
    let ihAt := scopedIhs scope kinds ihs
    let m := c.minorOf[s]![ci]!
    let mty ← instantiateForall (← inferType m) fs
    let rty := mkAppN (c.motiveOf s) (idx.push self)
    withLocalDeclD `r rty fun r => withLocalDeclD `r' rty fun r' => do
    let g := mkAppN (c.aux s "G") (idx.push self)
    withLocalDeclD `hr (mkApp g r) fun hr => withLocalDeclD `hr' (mkApp g r') fun hr' => do
    let goal ← mkEq r r'
    let gr ← toGraph c s ci fs r hr
    let gr' ← toGraph c s ci fs r' hr'
    let proof ← destructFrom c m fs r goal (fun _ _ _ _ => pure none) gr mty kinds.toList #[] #[] fun acc1 facts1 e1 => do
      -- the second, each value read at the first's
      let datas := (kinds.zipIdx.filter (·.1.isData)).map (·.2)
      let hook (kd : Kind) (d x fact : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
        let .data f j := kd | return none
        let some pos := kinds.findIdx? (·.field == f) | return none
        let some di := datas.idxOf? pos | return none
        let y := acc1[pos]!
        let fy := facts1[di]!
        let eq ← equalAt d x y fact fy fun args dom => return match ihAt.find? (·.1 == f) with
          | some (_, ih) => mkAppN ih dom
          | none => mkAppN (c.aux j "UNIQ") args
        return some (y, eq, fy)
      destructFrom c m fs r' goal hook gr' mty kinds.toList #[] #[] fun _ _ e2 => do
        -- `r = m fs acc₁` and `r' = m fs acc₂`, the two the same but for proofs
        mkEqTrans e1 (← mkEqSymm e2)
    mkLambdaFVars #[r, r', hr, hr'] proof
  for s in scope do
    unless q.contains s do continue
    let recS ← c.dataRec s .zero
    let value ← c.overMember s fun idx x => pure (mkAppN recS (c.ps ++ mots ++ minors ++ idx ++ #[x]))
    let type ← c.forallMember s (stmt s)
    c.add (auxName c.inp s "UNIQ") type value true

/-- A proof that `G` relates the index term `t` to the value `w`: a value at
hand, or a minor premise at fields and values, whose `G` is by construction. -/
private partial def proveG (c : Ctx) (known : Array (Expr × Expr)) (w : Expr) : MetaM Expr := do
  let w := w.headBeta
  if let some (_, fact) := known.find? (·.1 == w) then return fact
  let f := w.getAppFn
  if let some (_, fact) := known.find? (·.1 == f) then return mkAppN fact w.getAppArgs
  -- a minor premise at its fields and hypotheses
  for k in [:c.inp.members.size] do
    if let some ci := c.minorOf[k]!.idxOf? f then
      let nf ← c.numFields k ci
      let args := w.getAppArgs
      let fs := args.extract 0 nf
      let hyps := args.extract nf args.size
      let kinds ← kindsOf c.inp fs
      let mty ← instantiateForall (← inferType f) fs
      let mut i := 0
      let mut supplied := #[]
      for kd in kinds do
        let v := hyps[i]!
        i := i + 1
        if kd.isData then
          let d ← forallTelescope (← inferType fs[kd.field]!) fun dom _ => pure dom.isEmpty
          let fact ← if d then proveG c known v else
            -- over a domain: pointwise
            forallTelescope (← inferType v) fun dom _ => do
              mkLambdaFVars dom (← proveG c known (mkAppN v dom))
          supplied := supplied.push (v, some fact)
        else supplied := supplied.push (v, none)
      let given := supplied
      let idxRef ← IO.mkRef 0
      return ← ofGraph c k ci fs w <| ← introFrom c f fs w (fun _ _ => do
          let n ← idxRef.get
          idxRef.set (n + 1)
          return given[n]!) mty kinds.toList #[]
  gap m!"no reading of `G` at {w}"

/-- What `LEM` of member `j` is applied to, past its major premise: at each index in turn, the value
its motive displays with its fact, or for a function into a data member the field's value and fact,
which `fields` has per field. -/
private def Ctx.lemArgs (c : Ctx) (known : Array (Expr × Expr)) (fields : Array (Expr × Expr × Expr))
    (j : Nat) (idx vals : Array Expr) : MetaM (Array Expr × Array Expr) := do
  let mut vs := #[]
  let mut facts := #[]
  let mut n := 0
  for a in [:idx.size] do
    if c.displayAt[j]![a]!.isSome then
      vs := vs.push vals[n]!
      facts := facts.push (← proveG c known vals[n]!)
      n := n + 1
    else if c.arrowAt[j]![a]!.isSome then
      let some (_, y, fy) := fields.find? (·.1 == idx[a]!)
        | gap m!"a function index that is no field: {idx[a]!}"
      vs := vs.push y
      facts := facts.push fy
  return (vs, facts)

/-- The proof of a displayed motive at a proof field: `LEM` at the values the
hypothesis' type displays, with their facts. -/
private def proofHyp (c : Ctx) (known : Array (Expr × Expr)) (fields : Array (Expr × Expr × Expr))
    (j : Nat) (h d : Expr) : MetaM Expr :=
  forallTelescope d fun dom body => do
    let args := body.getAppArgs
    let (idx, vals) := c.splitDisplayed j args.pop
    let (vs, facts) ← c.lemArgs known fields j idx vals
    mkLambdaFVars dom (mkAppN (c.aux j "LEM") (idx ++ #[mkAppN h dom] ++ vs ++ facts))

/-- What `LEM` says of a proof `g` of `Prop` member `j`: `∀ vs, facts → motive (displayed) g`. -/
private def Ctx.lemStmt (c : Ctx) (j : Nat) (idx : Array Expr) (g : Expr) : MetaM Expr := do
  let shown := c.displayAt[j]!
  let rec go (a : Nat) (vals : Array (Option Expr)) (vs facts : Array Expr) : MetaM Expr := do
    if h : a < idx.size then
      match shown[a]! with
      | none =>
        let some k := c.arrowAt[j]![a]! | go (a + 1) (vals.push none) vs facts
        -- not for the motive: for the minor premise, whose hypothesis at the field it is
        let vty ← forallTelescope (← inferType idx[a]) fun dom ty => do
          let ty := (← instantiateMVars ty).headBeta
          let iargs := ty.getAppArgs.extract c.np ty.getAppNumArgs
          mkForallFVars dom (mkAppN (c.motiveOf k) (iargs.push (mkAppN idx[a] dom)))
        withLocalDeclD `v vty fun v => do
          go (a + 1) (vals.push none) (vs.push v) (facts.push (← factAt c k vty v))
      | some k =>
        let ity ← instantiateMVars (← inferType idx[a])
        let iargs := ity.getAppArgs.extract c.np ity.getAppNumArgs
        withLocalDeclD `v (mkAppN (c.motiveOf k) (iargs.push idx[a])) fun v =>
          go (a + 1) (vals.push (some v)) (vs.push v) (facts.push (mkAppN (c.aux k "G") (iargs ++ #[idx[a], v])))
    else
      let body := c.motiveApp j idx vals g
      let rec bindFacts (i : Nat) (hs : Array Expr) : MetaM Expr := do
        if h : i < facts.size then withLocalDeclD `hv facts[i] fun hv => bindFacts (i + 1) (hs.push hv)
        else mkForallFVars (vs ++ hs) body
      bindFacts 0 #[]
  go 0 #[] #[] #[]

/-- An element of `ty` made of the block's constructors and what instance search has, with no
free variable of a constructor's in it, if there is one by `fuel` constructors.  The data members
take no proofs on the way: what proves one is the recursion being built. -/
private partial def Ctx.closedElem (c : Ctx) (ty : Expr) (fuel : Nat) : MetaM (Option Expr) := do
  forallTelescope ty fun dom body => do
    let body := (← instantiateMVars body).headBeta
    let found? : Option Expr ← do
      let k? : Option Nat := match body.getAppFn with
        | .const n _ => c.inp.members.findIdx? fun (m : Member) => m.name == n
        | _ => none
      match k? with
      | none =>

        if ← isProp body then return none
        match ← trySynthInstance (← mkAppM ``Inhabited #[body]) with
        | .some inst => mkAppOptM ``Inhabited.default #[body, inst]
        | _ => return none
      | some k =>
        if c.inp.members[k]!.prop || fuel == 0 then return none
        -- the constructors' own conclusions say which index they are at, and none is compared
        if body.getAppNumArgs != c.np then return none
        let mut out := none
        for ctor in c.inp.members[k]!.ctors do
          let cst ← constAt ctor
          let mut t ← instantiateForall (← inferType cst) c.ps
          let mut vals := #[]
          let mut ok := true
          while t.isForall do
            let .forallE _ d b _ := t | break
            let some v ← c.closedElem d (fuel - 1) | ok := false; break
            vals := vals.push v
            t := b.instantiate1 v
          if ok then
            out := some (mkAppN cst (c.ps ++ vals))
            break
        pure out
    return ← found?.mapM (mkLambdaFVars dom)

/-- `LEM`'s minor premise at constructor `ci` of `Prop` member `j`, of type `mty`,
at `fs` and the hypotheses `pihs` there: at the proofs of `props`, or, under
`all`, at every field of the block, which reaches a datum no index names. -/
private partial def Ctx.lemMinor (c : Ctx) (props : Array Nat) (j ci : Nat) (mty : Expr) (fs pihs : Array Expr)
    (all : Bool := false) : MetaM Expr := do
  let kinds ← kindsOf c.inp fs
  let (cidx, self) ← c.ctorAt j ci fs
  let pihOf := (kinds.filter fun kd => all || (!kd.isData && props.contains kd.member)).map (·.field) |>.zip pihs
  let goalTy := (← instantiateForall mty (fs ++ pihs)).headBeta
  forallTelescope goalTy fun vhs goal => do
    let nv := vhs.size / 2
    let vs := vhs.extract 0 nv
    let hs := vhs.extract nv vhs.size
    let shownAt := (Array.range cidx.size).filter fun a =>
      c.displayAt[j]![a]!.isSome || c.arrowAt[j]![a]!.isSome
    -- the values at the data fields, read off `G` at the indices that name them
    let known ← IO.mkRef (#[] : Array (Expr × Expr × Expr))
    let disp ← IO.mkRef (#[] : Array (Expr × Option Expr))
    let rec atIndex (n : Nat) : MetaM Expr := do
      if h : n < shownAt.size then
        let a := shownAt[n]
        let t := cidx[a]!
        let v := vs[n]!
        let hv := hs[n]!
        if c.displayAt[j]![a]!.isNone then
          -- a function into the data: nothing to display, only a field's value to learn
          if t.isFVar && fs.contains t && !((← known.get).any (·.1 == t)) then
            known.modify (·.push (t, v, hv))
          return ← atIndex (n + 1)
        let k := c.displayAt[j]![a]!.get!
        if t.isFVar && fs.contains t then
          match (← known.get).find? (·.1 == t) with
          | some (_, y, fy) =>
            unless c.uniq.contains k do gap m!"a field named twice, of `{c.inp.members[k]!.name}`"
            let ity ← instantiateMVars (← inferType t)
            let iargs := ity.getAppArgs.extract c.np ity.getAppNumArgs
            disp.modify (·.push (y, some (mkAppN (c.aux k "UNIQ") (iargs ++ #[t, y, v, fy, hv]))))
          | none =>
            known.modify (·.push (t, v, hv))
            disp.modify (·.push (v, none))
          atIndex (n + 1)
        else
          let .const cn _ := t.getAppFn | gap m!"an index the recursion cannot follow: {t}"
          let some (s, ci') := ctorOf? c.inp cn | gap m!"an index the recursion cannot follow: {t}"
          let targs := t.getAppArgs.extract c.np t.getAppNumArgs
          let m := c.minorOf[s]![ci']!
          let mty ← instantiateForall (← inferType m) targs
          let tkinds ← kindsOf c.inp targs
          let hookAt (targs : Array Expr) (kd : Kind) (d x fact : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
            let a' := targs[kd.field]!
            unless a'.isFVar && fs.contains a' do
              -- a term the conclusion pins the field at: what is read off `G` there is what the
              -- minor premises give there, and the motive is displayed at that
              unless c.uniq.contains kd.member do return none
              let ks ← known.get
              let some y ← valueOf c.inp c.minorOf (ks.map fun (t, y, _) => (t, y)) a' | return none
              let fy ← proveG c (ks.map fun (_, y, fy) => (y, fy)) y
              return some (y, ← equalAt d x y fact fy fun args _ => return mkAppN (c.aux kd.member "UNIQ") args, fy)
            match (← known.get).find? (·.1 == a') with
            | some (_, y, fy) =>
              unless c.uniq.contains kd.member do gap m!"a field named twice, of `{c.inp.members[kd.member]!.name}`"
              return some (y, ← equalAt d x y fact fy fun args _ => return mkAppN (c.aux kd.member "UNIQ") args, fy)
            | none =>
              known.modify (·.push (a', x, fact))
              return none
          -- a field in a constructor in the index: read off `G` there, a level down
          let rec deeperAt (targs : Array Expr) (kd : Kind) (_d x fact : Expr)
              (kont : (Expr × Expr × Expr) → MetaM Expr) : MetaM (Option Expr) := do
            let a' := targs[kd.field]!
            let .const cn' _ := a'.getAppFn | return none
            let some (s', ci'') := ctorOf? c.inp cn' | return none
            let targs' := a'.getAppArgs.extract c.np a'.getAppNumArgs
            let m' := c.minorOf[s']![ci'']!
            let mty' ← instantiateForall (← inferType m') targs'
            let kinds' ← kindsOf c.inp targs'
            return some (← destructFrom c m' targs' x goal (hookAt targs') (← toGraph c s' ci'' targs' x fact) mty' kinds'.toList #[] #[]
              (fun acc' _ e' => do
                let y := mkAppN m' (targs' ++ acc')
                let ks ← known.get
                let fy ← proveG c (ks.map fun (_, y', fy') => (y', fy')) y
                kont (y, e', fy))
              (deeperAt targs'))
          destructFrom c m targs v goal (hookAt targs) (← toGraph c s ci' targs v hv) mty tkinds.toList #[] #[] (fun acc _ e => do
            disp.modify (·.push (mkAppN m (targs ++ acc), some (← mkEqSymm e)))
            atIndex (n + 1)) (deeperAt targs)
      else
        -- every datum of the constructor has its value: read off `G` at the
        -- indices that name them, or, of one none names, computed from the
        -- hypothesis there that all the proofs inside it are as they should be
        let finish (ks : Array (Expr × Expr × Expr)) (standIn : Array (Expr × Expr) := #[]) : MetaM Expr := do
          let facts := ks.map fun (_, y, fy) => (y, fy)
          let mut hyps := #[]
          let fsAt := fs.map fun x => ((standIn.find? (·.1 == x)).map (·.2)).getD x
          let mut ty ← instantiateForall (← inferType c.minorOf[j]![ci]!) fsAt
          for kd in kinds do
            let .forallE _ d body _ := ty | throwError m!"a minor premise ended early at {ty}"
            let v ← if kd.isData then
                pure ((ks.find? (·.1 == fs[kd.field]!)).get!.2.1)
              else if !props.contains kd.member then
                proofHyp c facts ks kd.member fs[kd.field]! d
              else
                let some (_, pih) := pihOf.find? (·.1 == kd.field) | throwError "no hypothesis at a proof"
                -- the recursion's hypothesis there, at its values
                forallTelescope d fun dom dbody => do
                  let dargs := dbody.getAppArgs
                  let (idx', vals) := c.splitDisplayed kd.member dargs.pop
                  let (vs', vfacts) ← c.lemArgs facts ks kd.member idx' vals
                  mkLambdaFVars dom (mkAppN pih (dom ++ vs' ++ vfacts))
            hyps := hyps.push v
            ty := body.instantiate1 v
          let shownVs := (Array.range vs.size).filterMap fun n =>
            if c.displayAt[j]![shownAt[n]!]!.isSome then some vs[n]! else none
          let mut proof := mkAppN c.minorOf[j]![ci]! (fsAt ++ hyps)
          -- the displayed values carried over to the ones given
          let ds ← disp.get
          for i in [:ds.size] do
            let some e := ds[i]!.2 | continue
            let before := (shownVs.extract 0 i).map some
            let after := (ds.extract (i + 1) ds.size).map (some ·.1)
            let vty ← inferType shownVs[i]!
            let mot ← withLocalDeclD `x vty fun x => do
              let ws := before ++ #[some x] ++ after
              let mut vals := #[]
              let mut wi := 0
              for a in [:cidx.size] do
                if c.displayAt[j]![a]!.isSome then
                  vals := vals.push ws[wi]!
                  wi := wi + 1
                else vals := vals.push none
              mkLambdaFVars #[x] (c.motiveApp j cidx vals self)
            proof ← ndrec vty ds[i]!.1 mot proof shownVs[i]! e
          return proof
        let ks0 ← known.get
        let missing := kinds.filter fun kd => kd.isData && !(ks0.any (·.1 == fs[kd.field]!))
        -- a datum nothing else in the constructor mentions: the proof is the proof whichever datum
        -- it is at, so any element will do, one the minor premises give the value of
        if !all && !missing.isEmpty then
          let mentioned (f : Expr) : MetaM Bool := do
            let fv := f.fvarId!
            if self.getAppArgs.any (fun a => a != f && a.hasAnyFVar (· == fv)) then return true
            if cidx.any (·.hasAnyFVar (· == fv)) then return true
            fs.anyM fun y => return (← inferType y).hasAnyFVar (· == fv)
          let mut stands : Array (Expr × Expr) := #[]
          let mut ks := ks0
          for kd in missing do
            let f := fs[kd.field]!
            let fty ← inferType f
            if ← mentioned f then
              gap m!"a datum of `{c.inp.members[j]!.ctors[ci]!}` its conclusion does not name"
            let some e ← c.closedElem fty 6
              | gap m!"a datum of `{c.inp.members[j]!.ctors[ci]!}` its conclusion does not name, of a \
                  type with no element to stand in for it"
            let (val, fact) ← forallTelescope fty fun dom _ => do
              let at_ := e.beta dom
              let some v ← valueOf c.inp c.minorOf #[] at_ | gap m!"no value at {at_}"
              return (← mkLambdaFVars dom v, ← mkLambdaFVars dom (← proveG c #[] v))
            ks := ks.push (f, val, fact)
            stands := stands.push (f, e)
          return ← finish ks stands
        let rec named (i : Nat) (ks : Array (Expr × Expr × Expr)) : MetaM Expr := do
          if h : i < missing.size then
            let .data fi jm := missing[i] | throwError "not a datum"
            let f := fs[fi]!
            let some (_, ih) := pihOf.find? (·.1 == fi) | throwError "no hypothesis at a datum"
            let (d, val, fact) ← forallTelescope (← inferType f) fun dom fty => do
              let fty := (← instantiateMVars fty).headBeta
              let args := fty.getAppArgs.extract c.np fty.getAppNumArgs
              let fx := mkAppN f dom
              let α := mkAppN (c.motiveOf jm) (args.push fx)
              let β ← withLocalDeclD `r α fun r => mkLambdaFVars #[r] (mkAppN (c.aux jm "G") (args ++ #[fx, r]))
              let p := mkAppN (c.aux jm "JQ") (args ++ #[fx, mkAppN ih dom])
              return (← mkForallFVars dom α,
                ← mkLambdaFVars dom (mkApp3 (mkConst ``PSigma.fst [c.uLvl, .zero]) α β p),
                ← mkLambdaFVars dom (mkApp3 (mkConst ``PSigma.snd [c.uLvl, .zero]) α β p))
            withLocalDeclD `v d fun v => do
            withLocalDeclD `hv (← factAt c jm d v) fun hv => do
              let inner ← named (i + 1) (ks.push (f, v, hv))
              return mkApp2 (← mkLambdaFVars #[v, hv] inner) val fact
          else finish ks
        named 0 ks0
    mkLambdaFVars vhs (← atIndex 0)

/-- `LEM` for the `Prop` members of `props`, out of their recursion into `Prop`;
a proof of one outside it by its `LEM`, which comes first. -/
private def Ctx.addLem (c : Ctx) (props : Array Nat) : MetaM Unit := do
  let mots ← props.mapM fun j => c.overMember j (c.lemStmt j)
  -- a recursion that may eliminate into any sort does so into `Prop`
  let recAt (j : Nat) : MetaM Expr := do
    let info ← getConstInfo (c.inp.elim j "rec")
    return mkConst info.name (info.levelParams.map fun n =>
      if c.blockLvls.contains n then mkLevelParam n else .zero)
  let rec0 ← recAt props[0]!
  let n := props.foldl (fun n j => n + c.inp.members[j]!.ctors.size) 0
  let tys ← minorTypes rec0 (c.ps ++ mots) n
  let mut minors := #[]
  let mut ti := 0
  for j in props do
    for ci in [:c.inp.members[j]!.ctors.size] do
      let mty := tys[ti]!
      ti := ti + 1
      minors := minors.push <| ← minorLambda mty (← c.numFields j ci) (c.lemMinor props j ci mty)
  for j in props do
    let recJ ← recAt j
    let value ← c.overMember j fun idx g => pure (mkAppN recJ (c.ps ++ mots ++ minors ++ idx ++ #[g]))
    let type ← c.forallMember j (c.lemStmt j)
    c.add (auxName c.inp j "LEM") type value true

/-- `J'` for the members of `scope`: the value and its `G`. -/
private def Ctx.addValue (c : Ctx) (scope : Array Nat) : MetaM Unit := do
  let lvl := mkLevelMax' (mkLevelSucc .zero) c.uLvl
  let sigmaOf (s : Nat) (idx : Array Expr) (x : Expr) : MetaM Expr := do
    let α := mkAppN (c.motiveOf s) (idx.push x)
    let β ← withLocalDeclD `r α fun r => mkLambdaFVars #[r] (mkAppN (c.aux s "G") (idx ++ #[x, r]))
    return mkApp2 (mkConst ``PSigma [c.uLvl, .zero]) α β
  let mots ← scope.mapM fun s => c.overMember s (sigmaOf s)
  let minors ← c.recursion scope lvl mots fun s ci fs ihs => do
    let kinds ← kindsOf c.inp fs
    let (idx, self) ← c.ctorAt s ci fs
    let ihAt := scopedIhs scope kinds ihs
    let m := c.minorOf[s]![ci]!
    let mty ← instantiateForall (← inferType m) fs
    -- each datum's value and fact: the recursion's, or `J'` across components
    let mut known := #[]
    let mut fieldsAt := #[]
    let mut supplied := #[]
    let mut ty := mty
    for kd in kinds do
      let .forallE _ d body _ := ty | throwError m!"a minor premise ended early at {ty}"
      let (v, fact?) ← if let .data f j := kd then do
          let pair ← forallTelescope d fun dom dbody => do
            let p := match ihAt.find? (·.1 == f) with
              | some (_, ih) => mkAppN ih dom
              | none => mkAppN (c.aux j "J") (dbody.getAppArgs)
            let pty ← whnfCore (← inferType p)
            let .app (.app _ α) β := pty | throwError "not a pair: {pty}"
            let fst := mkApp3 (mkConst ``PSigma.fst [c.uLvl, .zero]) α β p
            let snd := mkApp3 (mkConst ``PSigma.snd [c.uLvl, .zero]) α β p
            return (← mkLambdaFVars dom fst, ← mkLambdaFVars dom snd)
          pure (pair.1, some pair.2)
        else do
          let .proof f j := kd | unreachable!
          pure (← proofHyp c known fieldsAt j fs[f]! d, none)
      if let some fact := fact? then
        known := known.push (v, fact)
        fieldsAt := fieldsAt.push (fs[kd.field]!, v, fact)
      supplied := supplied.push (v, fact?)
      ty := body.instantiate1 v
    let val := mkAppN m (fs ++ supplied.map (·.1))
    let idxRef ← IO.mkRef 0
    let gproof ← ofGraph c s ci fs val <| ← introFrom c m fs val (fun _ _ => do
        let n ← idxRef.get
        idxRef.set (n + 1)
        return supplied[n]!) mty kinds.toList #[]
    let α := mkAppN (c.motiveOf s) (idx.push self)
    let β ← withLocalDeclD `r α fun r => mkLambdaFVars #[r] (mkAppN (c.aux s "G") (idx ++ #[self, r]))
    return mkApp4 (mkConst ``PSigma.mk [c.uLvl, .zero]) α β val gproof
  for s in scope do
    let recS ← c.dataRec s lvl
    let value ← c.overMember s fun idx x => pure (mkAppN recS (c.ps ++ mots ++ minors ++ idx ++ #[x]))
    let type ← c.forallMember s (sigmaOf s)
    c.add (auxName c.inp s "J") type value false

/-! ### A datum no index names

`Ok.yes (t : T)` beside `T.pi … (h : Ok)`: a proof carries a datum its conclusion
does not name, so `LEM` wants the recursion's value at it, and the recursion's
value wants `LEM` at the proofs inside.  Neither recursion over the data nor over
the proofs alone gets through that, but an induction over both does, and the
encoding has one: its well-formedness is one `mutual`, and a frontend gives it as
`X.<internal>recAll`, into `Prop`, with a hypothesis at every field of the block.
It cannot compute a value, so it is asked only for what is in `Prop`:

* `Q x` -- *every proof inside `x` is as `LEM` says* -- by the data recursion;
* `JQ x : Q x → (r : M x) ×' G x r` by the data recursion, each proof's hypothesis
  read off `Q` rather than out of `LEM`;
* `QALL x : Q x` and `LEM` together by `recAll`: at a datum no index names, `JQ` at
  the hypothesis there;
* `J x := JQ x (QALL x)`.

So `X.rec` at a constructor still unfolds to the minor premise, at values `JQ`
computed from a part of `Q`, which proof irrelevance makes the `QALL` of the
field: each rule holds by `rfl` exactly where it did. -/

/-- A right-nested conjunction, ending in `True`. -/
private def conjOf (parts : Array Expr) : Expr :=
  parts.foldr mkAnd (mkConst ``True)

/-- Conjunct `i` of a proof `q` of `conjOf parts`. -/
private def conjAt (parts : Array Expr) (q : Expr) (i : Nat) : Expr := Id.run do
  let mut cur := q
  for n in [:i] do
    cur := mkApp3 (mkConst ``And.right) parts[n]! (conjOf (parts.extract (n + 1) parts.size)) cur
  return mkApp3 (mkConst ``And.left) parts[i]! (conjOf (parts.extract (i + 1) parts.size)) cur

/-- A proof of `conjOf parts` from a proof of each. -/
private def conjIntro (parts proofs : Array Expr) : Expr := Id.run do
  let mut out := mkConst ``True.intro
  for n in (List.range parts.size).reverse do
    out := mkApp4 (mkConst ``And.intro) parts[n]! (conjOf (parts.extract (n + 1) parts.size)) proofs[n]! out
  return out

/-- What `Q` asks of a constructor at `fs`, per hypothesis: `atData` at a datum's
points, `LEM`'s statement at a proof's. -/
private def Ctx.qParts (c : Ctx) (fs : Array Expr) (kinds : Array Kind)
    (atData : Nat → Nat → Array Expr → Array Expr → Expr → MetaM Expr) : MetaM (Array Expr) :=
  kinds.mapM fun kd => do
    let f := fs[kd.field]!
    forallTelescope (← inferType f) fun dom fty => do
      let fty := (← instantiateMVars fty).headBeta
      let args := fty.getAppArgs.extract c.np fty.getAppNumArgs
      match kd with
      | .data fi j => mkForallFVars dom (← atData fi j dom args (mkAppN f dom))
      | .proof _ j => mkForallFVars dom (← c.lemStmt j args (mkAppN f dom))

/-- `Q` for the members of `scope`. -/
private def Ctx.addQ (c : Ctx) (scope : Array Nat) : MetaM Unit := do
  let lvl := mkLevelSucc .zero
  let mots ← scope.mapM fun s => c.overMember s fun _ _ => pure (mkSort .zero)
  let minors ← c.recursion scope lvl mots fun _ _ fs ihs => do
    let kinds ← kindsOf c.inp fs
    let ihAt := scopedIhs scope kinds ihs
    return conjOf (← c.qParts fs kinds fun fi j dom args x =>
      match ihAt.find? (·.1 == fi) with
      | some (_, ih) => pure (mkAppN ih dom)
      | none => pure (mkAppN (c.aux j "Q") (args.push x)))
  for s in scope do
    let recS ← c.dataRec s lvl
    let value ← c.overMember s fun idx x => pure (mkAppN recS (c.ps ++ mots ++ minors ++ idx ++ #[x]))
    let type ← c.forallMember s fun _ _ => pure (mkSort .zero)
    c.add (auxName c.inp s "Q") type value false

/-- `Q` at a constructor at `fs`, unfolded. -/
private def Ctx.qAt (c : Ctx) (fs : Array Expr) (kinds : Array Kind) : MetaM (Array Expr) :=
  c.qParts fs kinds fun _ j _ args x => pure (mkAppN (c.aux j "Q") (args.push x))

/-- `Q idx (X.c fields) = conjOf (qAt …)`: by the data recursor's rule at the constructor, where it
has one -- at the universe a block is written at, a recursion unfolds only by equation since the
kernel renovation (lean4#13851) -- and by `rfl` where not.  As `graphEqAt` for `G`. -/
private def Ctx.qEqAt (c : Ctx) (s ci : Nat) (fs : Array Expr) : MetaM Expr := do
  let (idx, self) ← c.ctorAt s ci fs
  let lhs := mkAppN (c.aux s "Q") (idx.push self)
  let rhs := conjOf (← c.qAt fs (← kindsOf c.inp fs))
  let goal ← mkEq lhs rhs
  let refl ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [1]) (mkSort .zero) lhs) goal
  let ctor := c.inp.members[s]!.ctors[ci]!
  let rule := (c.inp.elim s "rec").appendAfter ("_" ++ ctor.getString!)
  unless (← getEnv).contains rule do return refl
  try
    let ri ← getConstInfo rule
    let prf := mkConst rule (← ri.levelParams.mapM fun _ => mkFreshLevelMVar)
    let (ms, _, rty) ← forallMetaTelescope (← inferType prf)
    let some (_, l, _) := rty.eq? | throwError "`{rule}` is no equation"
    let some body ← withTransparency .all <| unfoldDefinition? lhs | throwError "`Q` does not unfold"
    unless ← withTransparency .all <| isDefEq l body.headBeta do throwError "`{rule}` is not at `Q`"
    let eq ← instantiateMVars (mkAppN prf ms)
    if eq.hasMVar then throwError "`{rule}` at `Q` leaves holes"
    mkExpectedTypeHint eq goal
  catch _ => return refl

/-- `JQ` for the members of `scope`. -/
private def Ctx.addValueQ (c : Ctx) (scope : Array Nat) : MetaM Unit := do
  let lvl := mkLevelMax' (mkLevelSucc .zero) c.uLvl
  let sigmaOf (s : Nat) (idx : Array Expr) (x : Expr) : MetaM Expr := do
    let α := mkAppN (c.motiveOf s) (idx.push x)
    let β ← withLocalDeclD `r α fun r => mkLambdaFVars #[r] (mkAppN (c.aux s "G") (idx ++ #[x, r]))
    return mkApp2 (mkConst ``PSigma [c.uLvl, .zero]) α β
  let motOf (s : Nat) (idx : Array Expr) (x : Expr) : MetaM Expr := do
    mkArrow (mkAppN (c.aux s "Q") (idx.push x)) (← sigmaOf s idx x)
  let mots ← scope.mapM fun s => c.overMember s (motOf s)
  let minors ← c.recursion scope lvl mots fun s ci fs ihs => do
    let kinds ← kindsOf c.inp fs
    let (idx, self) ← c.ctorAt s ci fs
    let ihAt := scopedIhs scope kinds ihs
    let m := c.minorOf[s]![ci]!
    let mty ← instantiateForall (← inferType m) fs
    let parts ← c.qAt fs kinds
    withLocalDeclD `q (mkAppN (c.aux s "Q") (idx.push self)) fun q0 => do
    let q := mkApp4 (mkConst ``Eq.mp [.zero]) (mkAppN (c.aux s "Q") (idx.push self)) (conjOf parts) (← c.qEqAt s ci fs) q0
    let mut known := #[]
    let mut fieldsAt := #[]
    let mut supplied := #[]
    let mut ty := mty
    for n in [:kinds.size] do
      let kd := kinds[n]!
      let .forallE _ d body _ := ty | throwError m!"a minor premise ended early at {ty}"
      let part := conjAt parts q n
      let (v, fact?) ← if let .data f j := kd then do
          let pair ← forallTelescope d fun dom dbody => do
            let qx := mkAppN part dom
            let args := dbody.getAppArgs
            let p := match ihAt.find? (·.1 == f) with
              | some (_, ih) => mkApp (mkAppN ih dom) qx
              | none => mkAppN (c.aux j "JQ") (args.push qx)
            let α := dbody
            let β ← withLocalDeclD `r α fun r => mkLambdaFVars #[r] (mkAppN (c.aux j "G") (args.push r))
            let fst := mkApp3 (mkConst ``PSigma.fst [c.uLvl, .zero]) α β p
            let snd := mkApp3 (mkConst ``PSigma.snd [c.uLvl, .zero]) α β p
            return (← mkLambdaFVars dom fst, ← mkLambdaFVars dom snd)
          pure (pair.1, some pair.2)
        else do
          let .proof _ j := kd | unreachable!
          -- `LEM`'s statement is at hand: at the values the hypothesis displays
          let w ← forallTelescope d fun dom dbody => do
            let (idx', vals) := c.splitDisplayed j dbody.getAppArgs.pop
            let (vs', facts) ← c.lemArgs known fieldsAt j idx' vals
            mkLambdaFVars dom (mkAppN part (dom ++ vs' ++ facts))
          pure (w, none)
      if let some fact := fact? then
        known := known.push (v, fact)
        fieldsAt := fieldsAt.push (fs[kd.field]!, v, fact)
      supplied := supplied.push (v, fact?)
      ty := body.instantiate1 v
    let val := mkAppN m (fs ++ supplied.map (·.1))
    let idxRef ← IO.mkRef 0
    let gproof ← ofGraph c s ci fs val <| ← introFrom c m fs val (fun _ _ => do
        let n ← idxRef.get
        idxRef.set (n + 1)
        return supplied[n]!) mty kinds.toList #[]
    let α := mkAppN (c.motiveOf s) (idx.push self)
    let β ← withLocalDeclD `r α fun r => mkLambdaFVars #[r] (mkAppN (c.aux s "G") (idx ++ #[self, r]))
    mkLambdaFVars #[q0] (mkApp4 (mkConst ``PSigma.mk [c.uLvl, .zero]) α β val gproof)
  for s in scope do
    let recS ← c.dataRec s lvl
    let value ← c.overMember s fun idx x => pure (mkAppN recS (c.ps ++ mots ++ minors ++ idx ++ #[x]))
    let type ← c.forallMember s (motOf s)
    c.add (auxName c.inp s "JQ") type value false

/-- `QALL` and `LEM`, by the induction over everything; then `J`. -/
private def Ctx.addAll (c : Ctx) : MetaM Unit := do
  let ks := if c.inp.allOrder.isEmpty then Array.range c.inp.members.size else c.inp.allOrder
  let mots ← ks.mapM fun k => c.overMember k fun idx x =>
    if c.inp.members[k]!.prop then c.lemStmt k idx x else pure (mkAppN (c.aux k "Q") (idx.push x))
  let recOfMember (k : Nat) : MetaM Expr := constAt (c.inp.elim k "recAll")
  let rec0 ← recOfMember 0
  let count := ks.foldl (fun a k => a + c.inp.members[k]!.ctors.size) 0
  let tys ← minorTypes rec0 (c.ps ++ mots) count
  let props := ks.filter (c.inp.members[·]!.prop)
  let mut minors := #[]
  let mut ti := 0
  for k in ks do
    for ci in [:c.inp.members[k]!.ctors.size] do
      let mty := tys[ti]!
      ti := ti + 1
      let nf ← c.numFields k ci
      minors := minors.push <| ← if c.inp.members[k]!.prop then
          minorLambda mty nf fun fs ihs => c.lemMinor props k ci mty fs ihs (all := true)
        else
          minorLambda mty nf fun fs ihs => do
            let kinds ← kindsOf c.inp fs
            let (idx, self) ← c.ctorAt k ci fs
            return mkApp4 (mkConst ``Eq.mpr [.zero]) (mkAppN (c.aux k "Q") (idx.push self)) (conjOf (← c.qAt fs kinds))
              (← c.qEqAt k ci fs) (conjIntro (← c.qAt fs kinds) ihs)
  for k in ks do
    let recK ← recOfMember k
    let value ← c.overMember k fun idx x => pure (mkAppN recK (c.ps ++ mots ++ minors ++ idx ++ #[x]))
    if c.inp.members[k]!.prop then
      c.add (auxName c.inp k "LEM") (← c.forallMember k (c.lemStmt k)) value true
    else
      c.add (auxName c.inp k "QALL") (← c.forallMember k fun idx x => pure (mkAppN (c.aux k "Q") (idx.push x))) value true
  for k in ks do
    if c.inp.members[k]!.prop then continue
    let value ← c.overMember k fun idx x =>
      pure (mkAppN (c.aux k "JQ") (idx ++ #[x, mkAppN (c.aux k "QALL") (idx.push x)]))
    let type ← c.forallMember k fun idx x => do
      let α := mkAppN (c.motiveOf k) (idx.push x)
      let β ← withLocalDeclD `r α fun r => mkLambdaFVars #[r] (mkAppN (c.aux k "G") (idx ++ #[x, r]))
      return mkApp2 (mkConst ``PSigma [c.uLvl, .zero]) α β
    c.add (auxName c.inp k "J") type value false

/-- The public recursors: a data member's the value `J'` computes, a `Prop`
member's `LEM` at those values. -/
private def Ctx.addRecs (c : Ctx) : MetaM Unit := do
  let lvls := c.lps.map mkLevelParam
  let implicitIdx {α} (idx : Array Expr) (k : MetaM α) : MetaM α := withInfos idx (fun bi => if bi == .instImplicit then bi else .implicit) k
  for k in c.targets do
    let mem := c.inp.members[k]!
    let (type, value) ← forallTelescope (← c.arity k) fun idx _ => implicitIdx idx do
      withLocalDeclD `t (← c.memberAt k idx) fun t => do
        if !mem.prop then
          let p := mkAppN (c.aux k "J") (idx.push t)
          let α := mkAppN (c.motiveOf k) (idx.push t)
          let β ← withLocalDeclD `r α fun r => mkLambdaFVars #[r] (mkAppN (c.aux k "G") (idx ++ #[t, r]))
          let v := mkApp3 (mkConst ``PSigma.fst [c.uLvl, .zero]) α β p
          return (← mkForallFVars (c.pre ++ idx.push t) α, ← mkLambdaFVars (c.pre ++ idx.push t) v)
        else
          let mut vals := #[]
          let mut facts := #[]
          let mut extra := #[]
          for a in [:idx.size] do
            match c.displayAt[k]![a]! with
            | none =>
              vals := vals.push none
              if let some j := c.arrowAt[k]![a]! then
                let (v, fact) ← forallTelescope (← inferType idx[a]!) fun dom ty => do
                  let ty := (← instantiateMVars ty).headBeta
                  let iargs := ty.getAppArgs.extract c.np ty.getAppNumArgs
                  let x := mkAppN idx[a]! dom
                  let bound := iargs.push x
                  let p := mkAppN (c.aux j "J") bound
                  let α := mkAppN (c.motiveOf j) bound
                  let β ← withLocalDeclD `r α fun r => mkLambdaFVars #[r] (mkAppN (c.aux j "G") (bound.push r))
                  return (← mkLambdaFVars dom (mkAppN (mkConst (c.inp.out j) lvls) (c.pre ++ bound)),
                    ← mkLambdaFVars dom (mkApp3 (mkConst ``PSigma.snd [c.uLvl, .zero]) α β p))
                extra := extra.push v
                facts := facts.push fact
            | some j =>
              let ity ← instantiateMVars (← inferType idx[a]!)
              let iargs := ity.getAppArgs.extract c.np ity.getAppNumArgs
              let recJ := mkAppN (mkConst (c.inp.out j) lvls) (c.pre ++ iargs.push idx[a]!)
              vals := vals.push (some recJ)
              extra := extra.push recJ
              let p := mkAppN (c.aux j "J") (iargs.push idx[a]!)
              let α := mkAppN (c.motiveOf j) (iargs.push idx[a]!)
              let β ← withLocalDeclD `r α fun r => mkLambdaFVars #[r] (mkAppN (c.aux j "G") (iargs ++ #[idx[a]!, r]))
              facts := facts.push (mkApp3 (mkConst ``PSigma.snd [c.uLvl, .zero]) α β p)
          let concl := c.motiveApp k idx vals t
          let v := mkAppN (c.aux k "LEM") (idx ++ #[t] ++ extra ++ facts)
          return (← mkForallFVars (c.pre ++ idx.push t) concl, ← mkLambdaFVars (c.pre ++ idx.push t) v)
    let name := c.inp.out k
    if mem.prop then addDeclNamed (.thmDecl { name, levelParams := c.lps, type, value })
    else addDef name c.lps type value

/-- The joint recursion's rule at each constructor of a data member, `out_c : out … (X.c fields) =
m fields (out … at the fields)`, where the data recursion has its own as an equation (`X.rec_c`):
at the universe a block is written at, where a recursion unfolds only by equation since the kernel
renovation (lean4#13851).  `out` is `(J …).1`, `J` the data recursion at the minor premises
`addValue` makes, each a pair whose first half is the written minor premise at the recursion's
values, so the rule is the data recursion's under `PSigma.fst`.  Where it cannot be stated so, none
is added. -/
private def Ctx.addRules (c : Ctx) : MetaM Unit := do
  let lvls := c.lps.map mkLevelParam
  let fstOf (α β p : Expr) : Expr := mkApp3 (mkConst ``PSigma.fst [c.uLvl, .zero]) α β p
  for k in c.targets do
    let mem := c.inp.members[k]!
    if mem.prop then continue
    for ci in [:mem.ctors.size] do
      let ctor := mem.ctors[ci]!
      let rule := (c.inp.elim k "rec").appendAfter ("_" ++ ctor.getString!)
      unless (← getEnv).contains rule do continue
      let name := (c.inp.out k).appendAfter ("_" ++ ctor.getString!)
      if (← getEnv).contains name then continue
      let env ← getEnv
      try
        let ctorTy ← instantiateForall (← inferType (← constAt ctor)) c.ps
        let (type, value) ← forallTelescope ctorTy fun fs _ => do
          let (idx, self) ← c.ctorAt k ci fs
          let lhs := mkAppN (mkConst (c.inp.out k) lvls) (c.pre ++ idx.push self)
          let j := mkAppN (c.aux k "J") (idx.push self)
          let ri ← getConstInfo rule
          let prf := mkConst rule (← ri.levelParams.mapM fun _ => mkFreshLevelMVar)
          let (ms, _, rty) ← forallMetaTelescope (← inferType prf)
          let some (_, l, _) := rty.eq? | throwError "`{rule}` is no equation"
          -- `J` is the data recursion, or `JQ` at `QALL` (`buildAll`): the rule at the function
          let eqJ ← if ← isDefEq l j then instantiateMVars (mkAppN prf ms) else do
            let some jb ← unfoldDefinition? j | throwError "`J` does not unfold"
            let jb := jb.headBeta
            unless jb.isApp do throwError "`{rule}` is not at `J`"
            unless ← isDefEq l jb.appFn! do throwError "`{rule}` is not at `J`"
            mkCongrFun (← instantiateMVars (mkAppN prf ms)) jb.appArg!
          if eqJ.hasMVar then throwError "`{rule}` at `J` leaves holes"
          let jty ← whnfCore (← inferType j)
          let .app (.app _ α) β := jty | throwError "not a pair: {jty}"
          let fstFn ← withLocalDeclD `p jty fun p => mkLambdaFVars #[p] (fstOf α β p)
          let eq ← mkCongrArg fstFn eqJ
          let some (_, _, r) := (← instantiateMVars (← inferType eq)).eq? | throwError "no equation"
          let r ← Core.betaReduce r
          -- the first half of the pair the minor premise makes
          let r := if r.isAppOfArity ``PSigma.fst 3 && r.appArg!.isAppOfArity ``PSigma.mk 4 then
              r.appArg!.appFn!.appArg! else r
          -- the recursion's values at the fields, as the joint recursion's
          let recName := l.getAppFn.constName!
          let r ← Meta.transform r (post := fun e => do
            unless e.isAppOfArity ``PSigma.fst 3 do return .continue
            let p := e.appArg!
            let head := p.getAppFn
            let isJ := head.isConst && (head.constName! == recName ||
              (c.inp.members.size.fold (init := false) fun j _ acc => acc || head.constName! == auxName c.inp j "J" ||
                head.constName! == auxName c.inp j "JQ" || head.constName! == c.inp.elim j "rec"))
            unless isJ do return .continue
            -- the major premise: last, or before the proof of `Q` there (`JQ`)
            let memberOf (x : Expr) : MetaM (Option (Nat × Expr)) := do
              let xty ← instantiateMVars (← inferType x)
              let .const xn _ := xty.getAppFn | return none
              return (c.inp.members.findIdx? (·.name == xn)).map (·, xty)
            let args := p.getAppArgs
            let some x := (← (args.size - 1 |> fun n => [n, n - 1]).findSomeM? fun i => do
                return (← memberOf args[i]!).map fun _ => args[i]!) | return .continue
            let some (j, xty) ← memberOf x | return .continue
            let idx' := xty.getAppArgs.extract c.np xty.getAppNumArgs
            return .done (mkAppN (mkConst (c.inp.out j) lvls) (c.pre ++ idx'.push x)))
          let stmt ← mkEq lhs r
          return (← mkForallFVars fs stmt, ← mkLambdaFVars fs (← mkExpectedTypeHint eq stmt))
        c.add name type value true
        -- a public recursor's rule as the frontend states its own: protected, `@[simp]`
        unless (c.inp.out k).getString!.startsWith "_" do
          modifyEnv fun env => addProtected env name
          let simpAttr ← ofExcept <| getAttributeImpl (← getEnv) `simp
          simpAttr.add name default .global
      catch e =>
        setEnv env
        trace[Mumi] "no rule `{name}`: {e.toMessageData}"

/-- Build the joint recursor of a block, or say why it cannot be. -/
private def build (inp : Input) (higher := false) : MetaM Unit := withSpec inp fun c => do
  -- the data's recursions, in the order the frontend declared them
  let mut scopes : Array (Array Nat) := #[]
  for k in [:inp.members.size] do
    let m := inp.members[k]!
    if !m.prop && !scopes.contains m.scope then scopes := scopes.push m.scope
  for scope in scopes do c.addGraph scope
  let q ← if higher then c.dataMembers else c.firstOrder
  for scope in scopes do
    if scope.any q.contains then c.addUniq scope q
  let c := { c with uniq := q }
  -- the propositions' recursions, in the order given
  let mut propScopes : Array (Array Nat) := #[]
  let allProps := (Array.range inp.members.size).filter (inp.members[·]!.prop)
  for k in allProps do
    let sc := if inp.members[k]!.scope.isEmpty then allProps else inp.members[k]!.scope
    if !propScopes.contains sc then propScopes := propScopes.push sc
  for sc in propScopes do c.addLem sc
  for scope in scopes do c.addValue scope
  c.addRecs
  c.addRules

/-- As `build`, by the frontend's induction over everything: a datum no index names. -/
private def buildAll (inp : Input) (higher := false) : MetaM Unit := withSpec inp fun c => do
  let mut scopes : Array (Array Nat) := #[]
  for k in [:inp.members.size] do
    let m := inp.members[k]!
    if !m.prop && !scopes.contains m.scope then scopes := scopes.push m.scope
  for scope in scopes do c.addGraph scope
  let q ← if higher then c.dataMembers else c.firstOrder
  for scope in scopes do
    if scope.any q.contains then c.addUniq scope q
  let c := { c with uniq := q }
  for scope in scopes do c.addQ scope
  for scope in scopes do c.addValueQ scope
  c.addAll
  c.addRecs
  c.addRules

/-! ## Over what a block nests

A nested occurrence has no copy to be a member here: the recursions the construction is
given are over the originals already, `List (Code 0)` among them.  What it reads off a name
is read off an alias: a reducible name per member, per nesting, and per constructor of each.
The statement built over those is put back as it was written. -/

/-- A member or a nesting, as `statementsOverNesting` is given it. -/
structure Target where
  /-- A nesting's `fun ps => I args`; a member's constant. -/
  app : Expr
  prop : Bool
  /-- The constructors. -/
  ctors : Array Name
  /-- What the joint recursion at it is called. -/
  out : Name
  deriving Inhabited

/-- What `holes` must be for `pat` to be `e`, on top of `acc`.  A hole is a metavariable, and stands
for a field of the constructor the nesting sat in. -/
private partial def matchHoles (holes : Array Expr) (pat e : Expr) (acc : Array (Expr × Expr)) :
    Option (Array (Expr × Expr)) :=
  if holes.contains pat then
    match acc.find? (·.1 == pat) with
    | some (_, v) => if v == e then some acc else none
    | none => some (acc.push (pat, e))
  else
    match pat, e with
    | .app f a, .app g b => do matchHoles holes a b (← matchHoles holes f g acc)
    | _, _ => if pat == e then some acc else none

private partial def spellWith (table : Array (Name × Array Expr × Array Expr × Expr)) (e : Expr) : Expr :=
  let go := spellWith table
  match e with
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    match f with
    | .const n _ =>
      let hit := table.findSome? fun (m, pre, holes, to) =>
        if m != n || args.size < pre.size then none else
        let matched := (Array.range pre.size).foldl (init := some #[]) fun acc i =>
          acc.bind (matchHoles holes pre[i]! args[i]!)
        matched.bind fun ms =>
          let vals := holes.filterMap fun h => (ms.find? (·.1 == h)).map (·.2)
          if vals.size == holes.size then some (to, vals, pre.size) else none
      match hit with
      | some (to, vals, n') => mkAppN to (vals.map go ++ (args.extract n' args.size).map go)
      | none => mkAppN f (args.map go)
    | _ => mkAppN (go f) (args.map go)
  | .const n _ =>
    match table.find? fun (m, pre, _, _) => m == n && pre.isEmpty with
    | some (_, _, _, to) => to
    | none => e
  | .forallE n d b bi => .forallE n (go d) (go b) bi
  | .lam n d b bi => .lam n (go d) (go b) bi
  | .letE n t v b nd => .letE n (go t) (go v) (go b) nd
  | .mdata m b => .mdata m (go b)
  | .proj s i b => .proj s i (go b)
  | _ => e

/-- What the joint recursion over `targets` says of each, as written. -/
def statementsOverNesting (np : Nat) (targets : Array Target) (base : Name) : MetaM (Array Expr) := do
  let first ← getConstInfo targets[0]!.app.getAppFn.constName!
  forallBoundedTelescope first.type np fun ps _ => do
    let mut lpsAcc : List Name := []
    for t in targets do
      let more ← if t.app.isConst then pure (← getConstInfo t.app.constName!).levelParams
        else pure (collectLevelParams {} t.app).params.toList
      for l in more do
        unless lpsAcc.contains l do lpsAcc := lpsAcc ++ [l]
    let lps := lpsAcc
    let lvls := lps.map mkLevelParam
    -- each name, and what stands for it: the alias at the parameters, or for a member the
    -- alias itself, at the same arguments
    let mut table : Array (Name × Array Expr × Array Expr × Expr) := #[]
    let mut aliases : Array (Name × Array Name) := #[]
    for k in [:targets.size] do
      let t := targets[k]!
      let alias := base ++ Name.mkSimple s!"_j{k}"
      let ctorAliases := t.ctors.map fun c => alias ++ Name.mkSimple c.getString!
      aliases := aliases.push (alias, ctorAliases)
      if t.app.isConst then
        table := table.push (t.app.constName!, #[], #[], mkConst alias lvls)
        for c in t.ctors, a in ctorAliases do
          table := table.push (c, #[], #[], mkConst a lvls)
      else
        -- what a nesting at a field of its constructor is at, as holes
        let (holes, _, body) ← lambdaMetaTelescope (t.app.beta ps)
        let args := body.getAppArgs
        table := table.push (body.getAppFn.constName!, args, holes, mkAppN (mkConst alias lvls) ps)
        for c in t.ctors, a in ctorAliases do
          table := table.push (c, args, holes, mkAppN (mkConst a lvls) ps)
    let spell := spellWith table
    let addAlias (name : Name) (type value : Expr) (prf : Bool) : MetaM Unit := do
      if prf then addDeclNamed (.thmDecl { name, levelParams := lps, type, value })
      else
        addDef name lps type value (hints := some .abbrev)
        setReducibleAttribute name
    -- the aliases, each after those it names: one statement may need another's constructor
    let mut pending : Array (Name × Expr × Expr × Bool) := #[]
    for k in [:targets.size] do
      let t := targets[k]!
      let (alias, ctorAliases) := aliases[k]!
      if t.app.isConst then
        let n := t.app.constName!
        let i ← getConstInfo n
        let cst := mkConst n (i.levelParams.map mkLevelParam)
        pending := pending.push (alias, spell i.type, cst, false)
        for c in t.ctors, a in ctorAliases do
          let ci ← getConstInfo c
          let cc := mkConst c (ci.levelParams.map mkLevelParam)
          let ty ← forallBoundedTelescope ci.type np fun qs body => do
            mkForallFVars qs ((spell (body.replaceFVars qs ps)).replaceFVars ps qs)
          pending := pending.push (a, ty, cc, t.prop)
      else
        let entries ← lambdaTelescope (t.app.beta ps) fun ls app => do
          let .const _ us := app.getAppFn | gap m!"a nesting with no inductive at its head"
          let args := app.getAppArgs
          let front := ps ++ ls
          let mut out : Array (Name × Expr × Expr × Bool) :=
            #[(alias, ← mkForallFVars ps (spell (← mkForallFVars ls (← inferType app))), ← mkLambdaFVars front app, false)]
          for c in t.ctors, a in ctorAliases do
            let ci ← getConstInfo c
            let cty ← instantiateForall (ci.type.instantiateLevelParams ci.levelParams us) args
            out := out.push (a, ← mkForallFVars ps (spell (← mkForallFVars ls cty)),
              ← mkLambdaFVars front (mkAppN (mkConst c us) args), t.prop)
          return out
        pending := pending ++ entries
    let names := pending.map (·.1)
    while !pending.isEmpty do
      let e ← getEnv
      let ready := pending.filter fun (_, ty, _, _) =>
        ty.getUsedConstants.all fun u => !names.contains u || e.contains u
      if ready.isEmpty then gap m!"the block's statements name each other in a circle"
      for (a, ty, v, prf) in ready do
        addAlias a ty v prf
      pending := pending.filter fun (a, _, _, _) => !ready.any (·.1 == a)
    -- the statements
    let members := targets.mapIdx fun k t =>
      ({ name := aliases[k]!.1, prop := t.prop, ctors := aliases[k]!.2
         -- one held back at a copy goes by the writer's name
         minorNames := t.ctors.map fun c =>
           let s := c.getString!
           Name.mkSimple (if s.startsWith "_nested_" then (s.drop "_nested_".length).toString else s) } : Member)
    let inp : Input := { numParams := np, members, internal := "" }
    let spelled ← withSpec inp fun c => do
      let mut out := #[]
      for k in [:targets.size] do
        let ty ← forallTelescope (← c.arity k) fun idx _ =>
          withInfos idx (fun bi => if bi == .instImplicit then bi else .implicit) do
          withLocalDeclD `t (← c.memberAt k idx) fun t => do
            let body ← if !members[k]!.prop then
                pure (mkAppN (c.motiveOf k) (idx.push t))
              else
                -- as `addRecs` concludes: at the recursion's values
                let mut vals := #[]
                let lvls' := c.lps.map mkLevelParam
                for a in [:idx.size] do
                  match c.displayAt[k]![a]! with
                  | none => vals := vals.push none
                  | some j =>
                    let ity ← instantiateMVars (← inferType idx[a]!)
                    let iargs := ity.getAppArgs.extract np ity.getAppNumArgs
                    vals := vals.push (some (mkAppN (mkConst (c.inp.out j) lvls') (c.pre ++ iargs.push idx[a]!)))
                pure (c.motiveApp k idx vals t)
            mkForallFVars (c.pre ++ idx.push t) body
        out := out.push ty
      return (out, c.lps)
    let (types, stLps) := spelled
    -- read back, the recursions by their names
    let mut result := #[]
    for ty0 in types do
      let mut ty := ty0
      for k' in [:targets.size] do
        let (al, cs) := aliases[k']!
        for nm in #[al] ++ cs do
          let ai ← getConstInfo nm
          let v := match ai with
            | .thmInfo th => th.value
            | _ => ai.value!
          ty := ty.replace fun e => match e with
            | .const m _ => if m == nm then some v else none
            | _ => none
        ty := ty.replace fun e => match e with
          | .const m us => if m == al ++ `rec then some (.const targets[k']!.out us) else none
          | _ => none
      result := result.push (← Core.betaReduce ty)
    let _ := stLps
    return result

/-- Tag `n` `@[elab_as_elim]`, without registering it with the tactics. -/
private def tagElim (n : Name) : MetaM Unit := do
  try
    discard <| Lean.Elab.Term.getElabElimInfo n
    Lean.Elab.Term.elabAsElim.setTag n
  catch _ => pure ()

/-! ## A proposition declared after the block it is stated over

`Deep.mk (t u : T) : Wrap (Deep u) → Deep t` names a datum nothing says is well formed, so it cannot
stay in the block, and it nests itself at a field, so it cannot leave as it is: the kernel refuses
that.  It leaves as a declaration of its own, over the real `T`, whose recursion runs at motives that
display what the block's computes. -/

/-- The joint recursion over a block whose recursions are `cores`, each with its public name, and the
propositions `late` declared after it, their own stated with `Mumi.overShadowName`.  `written` is the
block in the order written, `ctorsOf` its members' constructors, `coreCopies` its nestings. -/
def joinOverLate (np : Nat) (written : Array Name) (cores : Array (Name × Name))
    (late : Array Name) (ctorsOf : Name → Array Name) (coreCopies : Array Name) : MetaM Unit := do
  let env ← getEnv
  let first := written[0]!
  let lateCopies := if late.isEmpty then #[] else nestedCopiesOf env late[0]!
  -- the targets
  let targetsW ← written.mapM fun w => do
    let info ← getConstInfo w
    let prop ← forallTelescope info.type fun _ s => pure s.isProp
    return ({ app := mkConst w (info.levelParams.map mkLevelParam), prop, ctors := ctorsOf w
              out := w ++ `rec } : Target)
  let copyTarget (cp : Name) (k : Nat) : MetaM Target := do
    let toO ← getConstInfo (cp ++ `toOrig)
    forallTelescope toO.type fun xs orig => do
      let orig ← instantiateMVars orig
      let h ← whnfR orig
      let .const i _ := h.getAppFn | throwError "a copy of no inductive"
      let ii ← getConstInfoInduct i
      let pubCtor (c : Name) : Name :=
        match orig.getAppFn with
        | .const hd _ => Name.str hd c.getString!
        | _ => c
      return { app := ← mkLambdaFVars xs.pop orig, prop := ← isProp orig
               ctors := ii.ctors.toArray.map pubCtor, out := Name.mkStr first s!"rec_{k + 1}" }
  let allCopies := coreCopies ++ lateCopies
  let targetsC ← (Array.range allCopies.size).mapM fun k => copyTarget allCopies[k]! k
  let targets := targetsW ++ targetsC
  let statements ← statementsOverNesting np targets first
  let nM := targets.size
  let nMin := targets.foldl (fun a t => a + t.ctors.size) 0
  -- the target a type is at, and its arguments past the parameters
  let targetAt (ps : Array Expr) (ty : Expr) : MetaM (Option (Nat × Array Expr)) := do
    let ty ← instantiateMVars ty
    for q in [:targets.size] do
      let t := targets[q]!
      if t.app.isConst then
        if ty.getAppFn.isConstOf t.app.constName! then
          return some (q, ty.getAppArgs.extract np ty.getAppNumArgs)
      else
        let app := t.app.beta ps
        let (ls, _, body) ← lambdaMetaTelescope app
        unless body.getAppFn.constName? == ty.getAppFn.constName? do continue
        if ← isDefEq body ty then
          return some (q, ← ls.mapM instantiateMVars)
    return none
  let order ← forallBoundedTelescope statements[0]! (np + nM) fun xs _ => do
    let ps := xs.extract 0 np
    (xs.extract np xs.size).mapM fun mot => do
      forallTelescope (← inferType mot) fun zs _ => do
        let some (q, _) ← targetAt ps (← inferType zs.back!) | throwError "a motive of no target"
        return q
  let startOf (t : Nat) : Nat :=
    (order.foldl (init := ((0 : Nat), (none : Option Nat))) fun acc tgt =>
      match acc with
      | (a, some r) => (a, some r)
      | (a, none) => if tgt == t then (a, some a) else (a + targets[tgt]!.ctors.size, none)).2.getD 0
  let lps := (collectLevelParams {} statements[0]!).params.toList
  -- the universe a statement eliminates into first, as `Ctx.lps` has it
  let blockLps ← do
    let mut acc : List Name := []
    for w in written do
      for l in (← getConstInfo w).levelParams do
        unless acc.contains l do acc := acc ++ [l]
    pure acc
  let elimU := (lps.find? (!blockLps.contains ·)).getD `u
  let lps := elimU :: blockLps
  let us := lps.map mkLevelParam
  let at_ (n : Name) : MetaM Expr := do
    let i ← getConstInfo n
    return mkConst n (i.levelParams.map fun l =>
      if blockLps.contains l then mkLevelParam l else mkLevelParam elimU)
  -- what a recursion over the block is called at the statement's binders: its motives and minor
  -- premises are those of the targets it is over, in its own order
  -- the data's first: a proposition's statement displays what they compute
  let isPropTarget (w : Name) : Bool :=
    ((targets.find? (·.out == w)).map (·.prop)).getD false
  for (c, w) in cores.filter (!isPropTarget ·.2) ++ cores.filter (isPropTarget ·.2) do
    let q := (Array.range targets.size).find? fun q => targets[q]!.out == w
    let some t := q | continue
    let cinfo ← getConstInfo c
    let value ← forallBoundedTelescope statements[t]! (np + nM + nMin) fun front concl => do
      let ps := front.extract 0 np
      let mots := front.extract np (np + nM)
      let mins := front.extract (np + nM) front.size
      let cty ← instantiateForall (← inferType (← at_ c)) ps
      -- its motives
      let mut coreTsAcc : Array Nat := #[]
      let mut walking := cty
      repeat
        let .forallE _ d b _ := walking | break
        unless ← forallTelescope d fun _ s => pure s.isSort do break
        let some (tq, _) ← forallTelescope d fun zs _ => do targetAt ps (← inferType zs.back!)
          | break
        coreTsAcc := coreTsAcc.push tq
        walking := b.instantiate1 (mkSort .zero)
      let coreTs := coreTsAcc
      let coreMots := coreTs.map fun tq => mots[(order.idxOf? tq).getD 0]!
      let coreMins := coreTs.flatMap fun tq =>
        let s := startOf tq
        (Array.range targets[tq]!.ctors.size).map fun i => mins[s + i]!
      forallTelescope concl fun majors _ => do
        mkLambdaFVars (front ++ majors) (mkAppN (← at_ c) (ps ++ coreMots ++ coreMins ++ majors))
    let _ := cinfo
    let name := w
    if (← isProp statements[t]!) then
      addDeclNamed (.thmDecl { name, levelParams := lps, type := statements[t]!, value })
    else
      addDef name lps statements[t]! value
    tagElim name
  -- the late ones, at motives that display what the block's recursion computes
  let dataValue (front : Array Expr) (ty : Expr) (x : Expr) : MetaM (Option Expr) := do
    let ps := front.extract 0 np
    let some (q, idx) ← targetAt ps ty | return none
    return some (mkAppN (mkConst targets[q]!.out us) (front ++ idx.push x))
  let lateValue (t : Nat) (oldName : Name) : MetaM Expr := do
    forallBoundedTelescope statements[t]! (np + nM + nMin) fun front concl => do
      let ps := front.extract 0 np
      let mots := front.extract np (np + nM)
      let mins := front.extract (np + nM) front.size
      let oldTy ← instantiateForall (← inferType (← at_ oldName)) ps
      -- its motives: each a late target's, displaying what is data among its indices
      let mut rawMotsAcc : Array Expr := #[]
      let mut rawTsAcc : Array Nat := #[]
      let mut afterMotsAcc := oldTy
      repeat
        let .forallE _ d b _ := afterMotsAcc | break
        unless ← forallTelescope d fun _ s => pure s.isSort do break
        let (m, tq) ← forallTelescope d fun zs _ => do
          let some (tq, _) ← targetAt ps (← inferType zs.back!) | throwError "a motive of no target"
          let mut args := #[]
          for z in zs.pop do
            args := args.push z
            let zty ← instantiateMVars (← inferType z)
            if let some (q, _) ← targetAt ps zty then
              unless targets[q]!.prop do
                let some v ← dataValue front zty z | throwError "no value at an index"
                args := args.push v
          let newM := mots[(order.idxOf? tq).getD 0]!
          return (← mkLambdaFVars zs (mkAppN newM (args.push zs.back!)), tq)
        rawMotsAcc := rawMotsAcc.push m
        rawTsAcc := rawTsAcc.push tq
        afterMotsAcc := b.instantiate1 m
      let (rawMots, rawTs, afterMots) := (rawMotsAcc, rawTsAcc, afterMotsAcc)
      -- its minor premises
      let mut remaining := afterMots
      let mut rawMins : Array Expr := #[]
      for tq in rawTs do
        for ci in [:targets[tq]!.ctors.size] do
          let .forallE _ d b _ := remaining | throwError "too few minor premises"
          let mNew := mins[startOf tq + ci]!
          let v ← forallTelescope (← Core.betaReduce d) fun args _ => do
            -- the fields, then a hypothesis at each late proof among them
            let mut fields : Array Expr := #[]
            let mut ihs : Array Expr := #[]
            for a in args do
              let aty ← whnfCore (← inferType a)
              if rawMots.any (fun m => aty.getAppFn == m) || mots.contains aty.getAppFn then ihs := ihs.push a
              else fields := fields.push a
            let mut hyps := #[]
            let mut used := 0
            for f in fields do
              let fty ← instantiateMVars (← inferType f)
              let some (q, idx) ← targetAt ps fty | continue
              if rawTs.contains q then
                hyps := hyps.push ihs[used]!
                used := used + 1
              else
                hyps := hyps.push (mkAppN (mkConst targets[q]!.out us) (front ++ idx.push f))
            mkLambdaFVars args (mkAppN mNew (fields ++ hyps))
          remaining := b.instantiate1 v
          rawMins := rawMins.push v
      forallTelescope concl fun majors _ => do
        mkLambdaFVars (front ++ majors) (mkAppN (← at_ oldName) (ps ++ rawMots ++ rawMins ++ majors))
  for k in [:late.size] do
    let w := late[k]!
    let some t := (Array.range targets.size).find? fun q => targets[q]!.out == w ++ `rec | continue
    addDeclNamed (.thmDecl { name := w ++ `rec, levelParams := lps, type := statements[t]!
                             value := ← lateValue t (overShadowName (w ++ `rec)) })
    tagElim (w ++ `rec)
  for i in [:lateCopies.size] do
    let t := written.size + coreCopies.size + i
    let old := overShadowName (Name.mkStr late[0]! s!"rec_{i + 1}")
    addDeclNamed (.thmDecl { name := targets[t]!.out, levelParams := lps, type := statements[t]!
                             value := ← lateValue t old })
    tagElim targets[t]!.out

/-! ## At what a lowered `Prop` member nests

`Sp α : Prop` with a field at `SList (Sp α)` is lowered with a shadow standing for that data: a
`Prop` the writer has no name for.  A block nesting `Sp St` has a recursion with a motive into
`Prop` at the shadow, where it is owed one into any sort at `SList (Sp St)`, as `Sp`'s own has.  Over
a shadow the motive is that there is such a datum with such a value.  A constructor of the member
at a shadow takes the datum out of its hypothesis, since it is a proof it is making and any datum
makes the same one; a constructor of the shadow builds the datum and its value.  At the datum itself
the value is the kernel's recursion over it, each proof in it by the members' recursion. -/

/-- `X.rec` and `X.rec_k` over the datum, from the same restated by `Public` with the shadow left in
under `Mumi.overShadowName`. -/
def addRecsOverShadows (np : Nat) (written : Array Name) : MetaM Unit := do
  let first := written[0]!
  let env ← getEnv
  let copies := Mumi.nestedCopiesOf env first
  let lps := (← getConstInfo (overShadowName (first ++ `rec))).levelParams
  let us := lps.map mkLevelParam
  let elimName := lps.head!
  let blockLps := lps.tail!
  -- the targets
  let targetsW ← written.mapM fun w => do
    let info ← getConstInfo w
    let prop ← forallTelescope info.type fun _ s => pure s.isProp
    let ind := aliasIndName w
    let ctors := match env.find? ind with
      | some (.inductInfo ii) => ii.ctors.toArray.map fun c => Name.str w c.getString!
      | _ => #[]
    return ({ app := mkConst w (info.levelParams.map mkLevelParam), prop, ctors, out := w ++ `rec } : Target)
  let targetsC ← (Array.range copies.size).mapM fun k => do
    let cp := copies[k]!
    let toO ← getConstInfo (cp ++ `toOrig)
    forallTelescope toO.type fun xs orig => do
      let ps := xs.pop
      let orig ← instantiateMVars orig
      let shadowData ← dataBehindShadow? orig
      let app := shadowData.getD orig
      let h ← whnfR app
      let .const i _ := h.getAppFn | throwError "a copy of no inductive"
      let ii ← getConstInfoInduct i
      let pubCtor (c : Name) : Name :=
        match app.getAppFn with
        | .const hd _ => Name.str hd c.getString!
        | _ => c
      let ctors := ii.ctors.toArray.map pubCtor
      return ({ app := ← mkLambdaFVars ps app, prop := ← isProp app, ctors
                out := Name.mkStr first s!"rec_{k + 1}" } : Target)
  let targets := targetsW ++ targetsC
  let statements ← statementsOverNesting np targets first
  let nM := targets.size
  let nMin := targets.foldl (fun a t => a + t.ctors.size) 0
  let order ← forallBoundedTelescope statements[0]! (np + nM) fun xs _ => do
    let ps := xs.extract 0 np
    (xs.extract np xs.size).mapM fun mot => do
      forallTelescope (← inferType mot) fun zs _ => do
        let majorTy ← instantiateMVars (← inferType zs.back!)
        let some q := (Array.range targets.size).find? fun q =>
            if targets[q]!.app.isConst then majorTy.getAppFn.isConstOf targets[q]!.app.constName!
            else targets[q]!.app.beta ps == majorTy
          | throwError "a motive of no target"
        return q
  let firstMinor (t : Nat) : Nat :=
    (order.foldl (init := ((0 : Nat), (none : Option Nat))) fun acc tgt =>
      match acc with
      | (a, some r) => (a, some r)
      | (a, none) => if tgt == t then (a, some a) else (a + targets[tgt]!.ctors.size, none)).2.getD 0
  let isDatum (t : Nat) : MetaM Bool := do
    if t < written.size then return false
    let toO ← getConstInfo (copies[t - written.size]! ++ `toOrig)
    forallTelescope toO.type fun _ orig => do
      return (← dataBehindShadow? (← instantiateMVars orig)).isSome
  let data ← (Array.range targets.size).filterM isDatum
  -- the old recursion's arguments, from the new one's
  let rawAt (front : Array Expr) (old : Name) : MetaM (Array Expr × Array Expr) := do
    let ps := front.extract 0 np
    let mots := front.extract np (np + nM)
    let mins := front.extract (np + nM) front.size
    let oldType := (← getConstInfo old).type
    let lvl ← forallTelescope (← inferType mots[0]!) fun _ s => match s with
      | .sort u => pure u
      | _ => throwError "a motive that does not end in a sort"
    let rawMots ← order.mapIdxM fun q tgt => do
      let m := mots[q]!
      unless data.contains tgt do return m
      let d := targets[tgt]!.app.beta ps
      let .sort du ← whnf (← inferType d) | throwError "a datum that is not a type"
      let sig := mkApp2 (mkConst ``PSigma [du, lvl]) d m
      let packed := mkApp (mkConst ``Nonempty [mkLevelMax' (mkLevelSucc .zero) (mkLevelMax' du lvl)]) sig
      -- over the shadow the motive is over
      let oldMotTy ← do
        let mut t ← instantiateForall oldType ps
        for _ in [:q] do
          let .forallE _ _ b _ := t | throwError "too few motives"
          t := b.instantiate1 (mkConst ``True)
        let .forallE _ d' _ _ := t | throwError "too few motives"
        pure d'
      forallTelescope oldMotTy fun zs _ => mkLambdaFVars zs packed
    let mut remaining ← instantiateForall oldType (ps ++ rawMots)
    let mut acc : Array Expr := #[]
    for i in [:nMin] do
      let .forallE _ d body _ := remaining | throwError "too few minor premises"
      let mNew := mins[i]!
      let v ← forallTelescope (← Core.betaReduce d) fun args concl => do
        -- the fields at a shadow, and the hypotheses that are data with values
        let mut shadows : Array Expr := #[]
        let mut packs : Array Expr := #[]
        for a in args do
          let ty ← whnfCore (← inferType a)
          if ty.isAppOf ``Nonempty then packs := packs.push a
          else if (← dataBehindShadow? (← instantiateMVars ty)).isSome then shadows := shadows.push a
        unless shadows.size == packs.size do throwError "a field at a shadow with no hypothesis"
        let goal := concl.headBeta
        -- under the data taken out of the hypotheses
        let rec under (j : Nat) (qs : Array Expr) : MetaM Expr := do
          if h : j < packs.size then
            let pk := packs[j]
            let pkTy ← whnfCore (← inferType pk)
            let .app (.const _ nl) sig := pkTy | throwError "not a package"
            withLocalDeclD `q sig fun q => do
              let inner ← under (j + 1) (qs.push q)
              let lam ← mkLambdaFVars #[q] inner
              let isPr ← isProp goal
              unless isPr do throwError "a recursion into data at a shadow"
              return mkApp4 (mkConst ``Nonempty.elim nl) sig goal pk lam
          else
            mkFromQs args shadows packs qs goal mNew
        mkLambdaFVars args (← under 0 #[])
      remaining := body.instantiate1 v
      acc := acc.push v
    return (rawMots, acc)
  -- the members' and the proofs'
  let bare (t : Nat) := targets[t]!
  let mut declared : Array Nat := #[]
  for t in [:targets.size] do
    if data.contains t then continue
    let out := (bare t).out
    let value ← forallBoundedTelescope statements[t]! (np + nM + nMin) fun front concl => do
      let (rawMots, rawMins) ← rawAt front (overShadowName out)
      forallTelescope concl fun majors _ => do
        mkLambdaFVars (front ++ majors) (mkAppN (mkConst (overShadowName out) us)
          (front.extract 0 np ++ rawMots ++ rawMins ++ majors))
    if (bare t).prop && (← isProp statements[t]!) then
      addDeclNamed (.thmDecl { name := out, levelParams := lps, type := statements[t]!, value })
    else
      addDef out lps statements[t]! value
    declared := declared.push t
  -- a datum's, by the kernel's recursion over it
  for t in data do
    let value ← forallBoundedTelescope statements[t]! (np + nM + nMin) fun front concl => do
      let ps := front.extract 0 np
      let mots := front.extract np (np + nM)
      let mins := front.extract (np + nM) front.size
      let mot := mots[(order.idxOf? t).getD 0]!
      let lvl ← forallTelescope (← inferType mot) fun _ s => match s with
        | .sort u => pure u
        | _ => throwError "a motive that does not end in a sort"
      let app ← whnfR ((bare t).app.beta ps)
      let .const ind vs := app.getAppFn | throwError "no inductive behind the data"
      let ii ← getConstInfoInduct ind
      unless ii.all.length == 1 do throwError "a datum of a mutual block"
      let recI ← getConstInfoRec (mkRecName ind)
      let recVs := if recI.levelParams.length == ii.levelParams.length then vs else lvl :: vs
      let args := app.getAppArgs
      let recTy ← instantiateForall (recI.type.instantiateLevelParams recI.levelParams recVs) args
      let minorsTy ← instantiateForall recTy #[mot]
      let start := firstMinor t
      let kMin ← forallBoundedTelescope minorsTy recI.numMinors fun ms _ => do
        ms.mapIdxM fun w mk => do
          let nf := (← getConstInfoCtor ii.ctors[w]!).numFields
          forallBoundedTelescope (← inferType mk) nf fun fs rest => do
            forallTelescope rest fun ihs _ => do
              let mut vals := #[]
              let mut used := 0
              for f in fs do
                let fty ← instantiateMVars (← inferType f)
                let at_ := (Array.range targets.size).find? fun q =>
                  if q < written.size then fty.getAppFn.isConstOf targets[q]!.app.constName!
                  else targets[q]!.app.beta ps == fty
                let fty' ← whnfR fty
                let isSelf := fty' == app
                if isSelf then
                  vals := vals.push ihs[used]!
                  used := used + 1
                else if let some q := at_ then
                  let idx := if q < written.size then fty.getAppArgs.extract np fty.getAppNumArgs else #[]
                  vals := vals.push (mkAppN (mkConst targets[q]!.out us) (front ++ idx.push f))
              mkLambdaFVars (fs ++ ihs) (mkAppN mins[start + w]! (fs ++ vals))
      forallTelescope concl fun majors _ => do
        mkLambdaFVars (front ++ majors)
          (mkAppN (mkConst (mkRecName ind) recVs) (args ++ #[mot] ++ kMin ++ majors))
    addDef (bare t).out lps statements[t]! value
  let _ := (elimName, blockLps)
  for t in targets do
    tagElim t.out
where
  /-- The new minor premise at the old one's arguments, data in place of shadows; a constructor of
  the shadow concludes that there is the datum it built, and a proof, what it proved. -/
  mkFromQs (args shadows packs qs : Array Expr) (goal mNew : Expr) : MetaM Expr := do
    let mut vals := #[]
    for a in args do
      if let some j := packs.idxOf? a then
        let pty ← whnfCore (← inferType qs[j]!)
        vals := vals.push (mkApp3 (mkConst ``PSigma.snd pty.getAppFn.constLevels!) pty.getAppArgs[0]! pty.getAppArgs[1]! qs[j]!)
      else if let some j := shadows.idxOf? a then
        let pty ← whnfCore (← inferType qs[j]!)
        vals := vals.push (mkApp3 (mkConst ``PSigma.fst pty.getAppFn.constLevels!) pty.getAppArgs[0]! pty.getAppArgs[1]! qs[j]!)
      else vals := vals.push a
    let v := mkAppN mNew vals
    if goal.isAppOf ``Nonempty then
      let sig := goal.appArg!
      let conclTy ← whnfCore (← inferType v)
      let datum := conclTy.appArg!
      let .const _ sigUs := sig.getAppFn | throwError "not a package"
      let d := sig.getAppArgs[0]!
      let m := sig.getAppArgs[1]!
      let pack := mkApp4 (mkConst ``PSigma.mk sigUs) d m datum v
      return mkApp2 (mkConst ``Nonempty.intro goal.getAppFn.constLevels!) sig pack
    return v

/-- Give the frontend's own eliminators the public names, as they are. -/
private def publishOwn (inp : Input) : MetaM Unit := do
  let props := inp.members.filter (·.prop)
  for k in [:inp.members.size] do
    let m := inp.members[k]!
    let names := if m.prop then #["rec", "casesOn"] else #["rec", "recOn", "casesOn", "recD", "cases"]
    for s in names do
      discard <| attempt? `Mumi m!"no `{s}` for `{m.name}`" <| restate (inp.elim k s) (m.name ++ Name.mkSimple s)
    tagElim (m.name ++ `rec)
    if m.prop then
      if props.size == 1 then markElabAsElim (m.name ++ `rec) (induction := true)
      markElabAsElim (m.name ++ `casesOn) (induction := false)
    else
      tagElim (m.name ++ `recOn)
      tagElim (m.name ++ `cases)
      markElabAsElim (m.name ++ `recD) (induction := true)
      markElabAsElim (m.name ++ `casesOn) (induction := false)

/-- Everything else under the public names, around the joint recursor. -/
def publishAround (inp : Input) : MetaM Unit := do
  for k in [:inp.members.size] do
    let m := inp.members[k]!
    tagElim (m.name ++ `rec)
    discard <| attempt? `Mumi m!"no `recOn` for `{m.name}`" <|
      addMajorFirst inp.numParams m.name (m.name ++ `rec) (m.name ++ `recOn)
    tagElim (m.name ++ `recOn)
    if m.prop then
      -- the one into `Prop`, where the frontend's own eliminates into any sort
      let small := m.name ++ Name.mkSimple (inp.internal ++ "_prop_casesOn")
      let cases := if (← getEnv).contains small then small else inp.elim k "casesOn"
      discard <| attempt? `Mumi m!"no `casesOn` for `{m.name}`" <|
        addMajorFirst inp.numParams m.name cases (m.name ++ `casesOn)
      markElabAsElim (m.name ++ `casesOn) (induction := false)
    else
      let motive? ← motiveNameOf? inp.numParams m.name
      discard <| attempt? `Mumi m!"no `casesOn` for `{m.name}`" <|
        restate (inp.elim k "casesOn") (m.name ++ `casesOn) (motive?.map (inp.numParams, ·))
      markElabAsElim (m.name ++ `casesOn) (induction := false)
      for s in ["recD", "cases"] do
        discard <| attempt? `Mumi m!"no `{s}` for `{m.name}`" <|
          restate (inp.elim k s) (m.name ++ Name.mkSimple s)
      markElabAsElim (m.name ++ `recD) (induction := true)
      tagElim (m.name ++ `cases)

/-- Build the joint recursor, then run `around`; whether it could be built, the environment as it
was when it could not.  The ways it is tried: by the recursion over the proofs, or by the frontend's
induction over everything where there is one; and with `funext` only where neither does without. -/
private def buildAnyway (inp : Input) (around : MetaM Unit) : MetaM Bool := do
  let env ← getEnv
  for higher in [false, true] do
    try
      build inp higher
      around
      return true
    catch e =>
      setEnv env
      trace[Mumi] "{e.toMessageData}"
    if env.contains (inp.elim 0 "recAll") then
      try
        buildAll inp higher
        around
        return true
      catch e =>
        setEnv env
        trace[Mumi] "by the induction over everything: {e.toMessageData}"
  return false

/-- Build the joint recursor under the public names `X.rec`, out of the
recursions the members name; whether it could be, the environment as it was
when it could not. -/
def buildJoint (inp : Input) : MetaM Bool := buildAnyway inp (pure ())

/-- Publish the block's eliminators: the joint recursor where it can be built,
the frontend's own otherwise. -/
def publish (inp : Input) : MetaM Unit := do
  unless ← buildAnyway inp (publishAround inp) do
    trace[Mumi] "no joint recursor: the frontend's own eliminators are published"
    publishOwn inp

end Mumi.Displayed
