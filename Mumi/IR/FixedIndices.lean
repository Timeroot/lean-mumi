/-
Copyright (c) 2026 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/
module

public import Lean
public import Mumi.IR.Frontend

/-!
# Indices Lean would promote, read as parameters

Lean promotes a prefix of an inductive's indices to parameters where every
constructor has them as its own fields, at their places, and passes them along
unchanged (`inductive.autoPromoteIndices`): `inductive V : Nat → Type | base
(n : Nat) : V n` is `V (n : Nat)`, and `V.rec` takes the `n` before its motive.
`fixedIndices` rewrites a block to declare such indices as parameters, before
anything else reads it: the constructors lose the fields, the decoders take
them before their colon, and a clause is without its pattern for one.  The
encoding then has nothing left to promote.

What differs from a block whose author wrote the parameter is how it is
*bound*: explicitly in a constructor, as written there, and under the name the
arity gives it in the eliminators.  Inside the block it goes by a name of its
own, and `Mumi.IndRec.emit` gives each declaration the names it is to have
(`paramNames`).

It is read off the syntax, and a block it cannot read is left as it is.
-/

public section

namespace Mumi.IndRec
open Lean Elab Command

private def fixedId (k : Nat) : Syntax := mkIdent (fixedName k)

/-- What the block is, as its terms are read. -/
private structure Fixed where
  /-- Each carrier and decoder, with the number of arguments it takes before the indices. -/
  heads : Array (Name × Nat)
  /-- How many indices are read as parameters. -/
  k : Nat
  /-- Each constructor, with which of those fields it binds explicitly. -/
  ctors : Array (Name × Name × Array Bool) := #[]
  deriving Inhabited

/-- How many variables a bracketed binder binds. -/
private def binderSize (b : Syntax) : Nat :=
  if b.isOfKind ``Parser.Term.instBinder then 1 else b[1].getNumArgs

/-- How many variables `bs` bind, and how many of them explicitly. -/
private def countBinders (bs : Array Syntax) : Nat × Nat :=
  bs.foldl (init := (0, 0)) fun (n, e) b =>
    (n + binderSize b, if b.isOfKind ``Parser.Term.explicitBinder then e + binderSize b else e)

/-- The first `k` variables the binders `bs` bind, with their infos and types, and the binders
left; `none` where they are not plain. -/
private def popBinders (bs : Array Syntax) (k : Nat) :
    Option (Array (Name × BinderInfo × Syntax) × Array Syntax) := Id.run do
  let mut out := #[]
  let mut rest := #[]
  for b in bs do
    if out.size == k then
      rest := rest.push b
      continue
    let info? : Option BinderInfo :=
      if b.isOfKind ``Parser.Term.explicitBinder then some .default
      else if b.isOfKind ``Parser.Term.implicitBinder then some .implicit
      else if b.isOfKind ``Parser.Term.strictImplicitBinder then some .strictImplicit
      else none
    let some info := info? | return none
    unless b[2].getNumArgs > 1 do return none
    let ty := b[2][1]
    let mut left := #[]
    for x in b[1].getArgs do
      if out.size < k && left.isEmpty then
        unless x.isIdent do return none
        out := out.push (x.getId, info, ty)
      else left := left.push x
    unless left.isEmpty do rest := rest.push (b.setArg 1 (mkNullNode left))
  return some (out, rest)

/-- The first `k` variables the arrows of `ty` bind, and the type left. -/
private partial def popArrows (ty : Syntax) (k : Nat) :
    Option (Array (Name × BinderInfo × Syntax) × Syntax) := do
  if k == 0 then return (#[], ty)
  let ty := unparen ty
  guard (ty.isOfKind ``Parser.Term.depArrow)
  let n := ty[0][1].getNumArgs
  let (out, rest) ← popBinders #[ty[0]] (min n k)
  if let some b := rest[0]? then return (out, ty.setArg 0 b)
  let (out', ty) ← popArrows ty[2] (k - n)
  return (out ++ out', ty)

/-- The first `k` variables of a signature: of its binders, and then of its type's arrows. -/
private def popSig (bs : Array Syntax) (ty : Syntax) (k : Nat) :
    Option (Array (Name × BinderInfo × Syntax) × Array Syntax × Syntax) := do
  let (n, _) := countBinders bs
  if n ≥ k then
    let (out, rest) ← popBinders bs k
    return (out, rest, ty)
  let (out, _) ← popBinders bs n
  let (out', ty) ← popArrows ty (k - n)
  return (out ++ out', #[], ty)

/-- The arity's first `k` indices -- name (`none` written as an arrow) and type -- and what is left. -/
private partial def popArity (ty : Syntax) (k : Nat) : Option (Array (Option Name × Syntax) × Syntax) := do
  if k == 0 then return (#[], ty)
  let ty := unparen ty
  if ty.isOfKind ``Parser.Term.arrow then
    let (out, r) ← popArity ty[2] (k - 1)
    return (#[(none, ty[0])] ++ out, r)
  guard (ty.isOfKind ``Parser.Term.depArrow)
  let n := ty[0][1].getNumArgs
  let (out, rest) ← popBinders #[ty[0]] (min n k)
  guard (out.all fun (_, i, _) => i == .default)
  let here := out.map fun (n, _, t) => (some n, t)
  if let some b := rest[0]? then return (here, ty.setArg 0 b)
  let (out', r) ← popArity ty[2] (k - n)
  return (here ++ out', r)

/-- Of the constructor of the block that an identifier or `.c` names, which of the first fields
it binds explicitly. -/
private def Fixed.ctor? (fx : Fixed) (h : Syntax) : Option (Array Bool) := do
  let (owner?, c) ← (if h.isOfKind ``Parser.Term.dotIdent then some (none, h[1].getId)
    else if h.isIdent then match h.getId with
      | .str p s => if p.isAnonymous then none else some (some p, Name.mkSimple s)
      | _ => none
    else none : Option (Option Name × Name))
  let (_, _, e) ← fx.ctors.find? fun (m, c', _) => c' == c && owner?.all (· == m)
  return e

private def mkApp' (h : Syntax) (args : Array Syntax) : Syntax :=
  if args.isEmpty then h else mkNode ``Parser.Term.app #[h, mkNullNode args]

/-- `s` with the constructors' applications without the parameters, which it has under their
names already; `none` where a carrier, a decoder or a constructor is at anything else. -/
private partial def Fixed.term (fx : Fixed) (s : Syntax) : Option Syntax := do
  let isParam (j : Nat) (a : Syntax) : Bool := same a (fixedName j) || a.isOfKind ``Parser.Term.hole
  let (h, args) := unapp s
  if h.isOfKind ``Parser.Term.explicit then
    guard (fx.ctor? h[1]).isNone
    if fx.heads.any (same h[1] ·.1) then failure
  if let some expl := fx.ctor? h then
    let js := (Array.range fx.k).filter (expl[·]!)
    guard (args.size ≥ js.size)
    guard ((js.zip args).all fun (j, a) => isParam j a)
    return mkApp' h (← (args.extract js.size args.size).mapM fx.term)
  if h.isIdent then
    if let some (_, n) := fx.heads.find? (·.1 == h.getId) then
      guard (args.size ≥ n + fx.k)
      let as ← (Array.range args.size).mapM fun i => do
        if i ≥ n && i < n + fx.k then
          guard (isParam (i - n) args[i]!)
          return fixedId (i - n)
        fx.term args[i]!
      return mkApp' h as
  match s with
  | .node i k as => return .node i k (← as.mapM fx.term)
  | s => return s

/-- The binder `b`'s type under the parameters' names, and read. -/
private def Fixed.binder (fx : Fixed) (pairs : Array (Name × Syntax)) (b : Syntax) : Option Syntax := do
  guard (b.getNumArgs ≥ 3)
  return b.setArg 2 (← fx.term (subst b[2] pairs))

/-- The `j`-th index as a parameter's binder. -/
private def fixedBinder (j : Nat) (info : BinderInfo) (ty : Syntax) : Syntax :=
  let ids := mkNullNode #[fixedId j]
  let ty := mkNullNode #[mkAtom ":", ty]
  match info with
  | .implicit => mkNode ``Parser.Term.implicitBinder #[mkAtom "{", ids, ty, mkAtom "}"]
  | .strictImplicit => mkNode ``Parser.Term.strictImplicitBinder #[mkAtom "⦃", ids, ty, mkAtom "⦄"]
  | _ => mkNode ``Parser.Term.explicitBinder #[mkAtom "(", ids, ty, mkNullNode, mkAtom ")"]

/-- The block with its first `k` indices read as parameters. -/
private def fixAt (elems : Array Syntax) (k : Nat) : Option (Array Syntax × ParamNames) := do
  let isInd (e : Syntax) := e[1].isOfKind ``Parser.Command.«inductive»
  let inds := elems.filter isInd
  let (numParams, numExplicit) ← (inds.map fun e => countBinders e[1][2][0].getArgs)[0]?
  guard (inds.all fun e => countBinders e[1][2][0].getArgs == (numParams, numExplicit))
  let nameOf (e : Syntax) : Name := e[1][1][0].getId
  -- a decoder's own binders: the block's parameters, and what it binds besides
  let split (e : Syntax) : Option (Array Syntax × Array Syntax) := do
    let mut n := 0
    let mut ps := #[]
    let mut own := #[]
    for b in e[1][2][0].getArgs do
      if n < numParams then ps := ps.push b else own := own.push b
      n := n + binderSize b
    guard ((countBinders ps).1 == numParams)
    return (ps, own)
  let mut fx : Fixed := { k, heads := inds.map (nameOf · , numExplicit) }
  for e in elems do
    unless isInd e do
      let (ps, _) ← split e
      fx := { fx with heads := fx.heads.push (nameOf e, (countBinders ps).2) }
  let allNames := fx.heads.map (·.1)
  -- the arities
  let mut arities := #[]
  let mut shown := #[]
  let mut ownNames := #[]
  for e in inds do
    let sig := e[1][2]
    guard (sig[1].getNumArgs > 0)
    let (idx, rest) ← popArity sig[1][0][1] k
    if arities.isEmpty then shown := idx.map (·.1)
    ownNames := ownNames.push (nameOf e, idx.map fun (n, _) => (n, none))
    let pairs := ((Array.range k).zip idx).filterMap fun (j, n, _) => n.map (·, fixedId j)
    let types := idx.map fun (_, t) => subst t pairs
    guard (types.all (!mentions · allNames))
    arities := arities.push (types, subst rest pairs)
    for c in e[1][4].getArgs do
      let csig := c[4]
      guard (csig[1].getNumArgs > 0)
      let (fs, _, _) ← popSig csig[0].getArgs csig[1][0][1] k
      fx := { fx with ctors := fx.ctors.push (nameOf e, c[3].getId, fs.map (·.2.1 == .default)) }
  let (types, _) ← arities[0]?
  -- one type throughout
  let sameTypes (ts : Array Syntax) : Bool := ts.map toString == types.map toString
  guard (arities.all (sameTypes ·.1))
  let pairsOf (fs : Array (Name × BinderInfo × Syntax)) : Array (Name × Syntax) :=
    ((Array.range k).zip fs).map fun (j, n, _, _) => (n, fixedId j)
  let mut names : ParamNames := #[(.anonymous, shown.map (·, none))] ++ ownNames
  let mut out := #[]
  let mut at_ := 0
  for e in elems do
    let d := e[1]
    let sig := d[2]
    guard (sig[1].getNumArgs > 0)
    let typed (binders : Array Syntax) (ty : Syntax) : Syntax :=
      (sig.setArg 0 (mkNullNode binders)).setArg 1 (sig[1].setArg 0 (sig[1][0].setArg 1 ty))
    if isInd e then
      let (_, rest) ← arities[at_]?
      at_ := at_ + 1
      let bs := (Array.range k).map fun j => fixedBinder j .default types[j]!
      let sig := typed (sig[0].getArgs ++ bs) (← fx.term rest)
      let mut ctors := #[]
      for c in d[4].getArgs do
        let csig := c[4]
        let (fs, bs, ty) ← popSig csig[0].getArgs csig[1][0][1] k
        let pairs := pairsOf fs
        guard (sameTypes (fs.map fun (_, _, t) => subst t pairs))
        -- no field after goes by a name one had
        guard (bs.all fun b => b[1].getArgs.all fun x => fs.all fun (n, _, _) => !same x n)
        let ty := subst ty pairs
        -- it concludes at them, with no hole
        let mut r := unparen ty
        while r.isOfKind ``Parser.Term.arrow || r.isOfKind ``Parser.Term.depArrow do r := unparen r[2]
        let (h, args) := unapp r
        guard (same h (nameOf e))
        for j in [:k] do guard (args[numExplicit + j]?.any (same · (fixedName j)))
        let bs ← bs.mapM (fx.binder pairs)
        let csig := (csig.setArg 0 (mkNullNode bs)).setArg 1 (csig[1].setArg 0 (csig[1][0].setArg 1 (← fx.term ty)))
        ctors := ctors.push (c.setArg 4 csig)
        names := names.push (nameOf e ++ c[3].getId, fs.map fun (n, i, _) => (some n, some i))
      out := out.push (e.setArg 1 ((d.setArg 2 sig).setArg 4 (mkNullNode ctors)))
    else
      let (ps, own) ← split e
      let (fs, bs, ty) ← popSig own sig[1][0][1] k
      -- bound all before the colon or all after it
      guard (own.isEmpty || (countBinders own).1 ≥ k)
      let pairs := pairsOf fs
      guard (sameTypes (fs.map fun (_, _, t) => subst t pairs))
      let mine := (Array.range k).map fun j => fixedBinder j fs[j]!.2.1 types[j]!
      let bs ← bs.mapM (fx.binder pairs)
      let sig := typed (ps ++ mine ++ bs) (← fx.term (subst ty pairs))
      names := names.push (nameOf e, fs.map fun (n, i, _) => (some n, some i))
      -- the clauses, without a pattern for each bound after the colon
      guard (d[3].isOfKind ``Parser.Command.declValEqns)
      let nPats := if own.isEmpty then k else 0
      let mut alts := #[]
      for alt in d[3][0][0][0].getArgs do
        guard (alt[1].getNumArgs == 1)
        let pats := alt[1][0].getSepArgs
        guard (pats.size > nPats)
        let mut pairs := if own.isEmpty then #[] else pairs
        for j in [:nPats] do
          let p := unparen pats[j]!
          if p.isIdent then pairs := pairs.push (p.getId, fixedId j)
          else guard (p.isOfKind ``Parser.Term.hole)
        let mut rest := #[]
        for p in pats.extract nPats pats.size do
          let (h, args) := unapp p
          if let some expl := fx.ctor? h then
            let js := (Array.range k).filter (expl[·]!)
            guard (args.size ≥ js.size)
            for j in js, a in args do
              let a := unparen a
              if a.isIdent then pairs := pairs.push (a.getId, fixedId j)
              else guard (a.isOfKind ``Parser.Term.hole)
            rest := rest.push (mkApp' h (args.extract js.size args.size))
          else rest := rest.push p
        let sep := Id.run do
          let mut s := #[]
          for p in rest do
            unless s.isEmpty do s := s.push (mkAtom ", ")
            s := s.push p
          return s
        let rhs ← fx.term (subst alt[3] pairs)
        alts := alts.push ((alt.setArg 1 (alt[1].setArg 0 (mkNullNode sep))).setArg 3 rhs)
      let m := d[3][0][0].setArg 0 (mkNullNode alts)
      out := out.push (e.setArg 1 ((d.setArg 2 sig).setArg 3 (d[3].setArg 0 (d[3][0].setArg 0 m))))
  return (out, names)

/-- The block with the indices Lean would promote to parameters as parameters, and what each
declaration is to call them; nothing where there are none. -/
def fixedIndices (elems : Array Syntax) : CommandElabM (Option (Array Syntax × ParamNames)) := do
  unless inductive.autoPromoteIndices.get (← getOptions) do return none
  -- the longest prefix
  let mut best := none
  for k in [1:16] do
    match fixAt elems k with
    | some r => best := some r
    | none => break
  return best

end Mumi.IndRec
