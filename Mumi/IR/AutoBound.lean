/-
Copyright (c) 2026 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/
module

public import Lean
public import Mumi.IR.Frontend

/-!
# Auto-bound implicits of a constructor

`| w (v : V n) : V (n + 1)` binds `{n : Nat}` in Lean, and an induction-recursion is read off
its syntax, where nothing says so.  `bindAutoBound` writes such binders out, and the type of one
written without (`{n}`), before anything else reads the block.  A variable's type is that of
the place it stands at, as an argument of a carrier, a decoder, or a constant; one that is at
no such place is left as it is.
-/

public section

namespace Mumi.IndRec
open Lean Elab Command

/-- The names `s` binds, at any depth: what is not free in the whole is not told from what is
not free at its place. -/
private partial def boundNames (s : Syntax) : Array Name :=
  let k := s.getKind
  let here : Array Syntax :=
    if k == ``Parser.Term.explicitBinder || k == ``Parser.Term.implicitBinder ||
        k == ``Parser.Term.strictImplicitBinder || k == ``Parser.Term.instBinder then #[s[1]]
    else if k == ``Parser.Term.basicFun then #[s[0]]
    else if k == ``Parser.Term.forall || k == ``Parser.Term.matchAlt ||
        k == `Lean.bracketedExplicitBinders || k == `«term{_:_//_}» then #[s[1]]
    else if k == `Lean.binderIdent || k == `Lean.unbracketedExplicitBinders ||
        k == ``Parser.Term.letIdDecl || k == ``Parser.Term.letId then #[s[0]]
    else #[]
  here.flatMap idents ++ s.getArgs.flatMap boundNames
where
  idents (s : Syntax) : Array Name :=
    if s.isIdent then #[s.getId] else s.getArgs.flatMap idents

/-- The types of the explicit arguments of `h`, under their names. -/
private def argTypes (heads : Array (Name × Array Binder)) (h : Syntax) :
    CommandElabM (Array (Name × Syntax)) := do
  if let some (_, bs) := heads.find? (·.1 == h.getId) then
    return bs.map fun b => (b.name, b.type)
  let some c ← try
      pure <| match ← resolveGlobalConst h with
        | [c] => some c
        | _ => none
    catch _ => pure none
    | return #[]
  liftTermElabM do
    Meta.forallTelescope (← getConstInfo c).type fun xs _ => do
      let mut out := #[]
      for x in xs do
        let d ← x.fvarId!.getDecl
        unless d.binderInfo.isExplicit do continue
        -- a type that names what is not written says nothing here
        let implicits ← xs.filterM fun y => return !(← y.fvarId!.getDecl).binderInfo.isExplicit
        let ty ← if d.type.hasAnyFVar fun f => implicits.any (·.fvarId! == f) then pure Syntax.missing
          else pure (← PrettyPrinter.delab d.type).raw
        out := out.push (d.userName, ty)
      return out

/-- The variables among `want` at an argument's place in `s`, in order, each with the type there. -/
private partial def placed (heads : Array (Name × Array Binder)) (want : Name → Bool) (s : Syntax) :
    CommandElabM (Array (Name × Syntax)) := do
  let s := unparen s
  if s.isOfKind ``Parser.Term.app then
    let (h, args) := unapp s
    let tys ← if h.isIdent then argTypes heads h else pure #[]
    let mut out := #[]
    for k in [:args.size] do
      let a := unparen args[k]!
      if a.isIdent && want a.getId then
        if let some (_, ty) := tys[k]? then
          unless ty.isMissing do
            -- at what is written for the arguments before it
            let pairs := (tys.extract 0 k).zip args |>.map fun ((n, _), a) => (n, a)
            out := out.push (a.getId, subst ty pairs)
      out := out ++ (← placed heads want args[k]!)
    return out
  match s with
  | .node _ _ xs => return (← xs.mapM (placed heads want)).flatten
  | _ => return #[]

/-- The block with the auto-bound implicits of its constructors written out. -/
def bindAutoBound (elems : Array Syntax) : CommandElabM (Array Syntax) := do
  let opts ← getOptions
  let mut heads : Array (Name × Array Binder) := #[]
  let mut known : Array Name := (← getScope).varDecls.flatMap fun b => boundNames b.raw
  for e in elems do
    let d := e[1]
    unless d.isOfKind ``Parser.Command.«inductive» || d.isOfKind ``Parser.Command.definition do
      return elems
    let n := d[1][0].getId
    known := known.push n
    let some (bs, idx) ← (try
        let (bs, r) ← signature d[2]
        let (idx, _) ← telescope r
        pure (some (bs, idx))
      catch _ => pure none)
      | return elems
    heads := heads.push (n, (bs ++ idx).filter (·.info == .default))
  let mut out := #[]
  for e in elems do
    let d := e[1]
    unless d.isOfKind ``Parser.Command.«inductive» do
      out := out.push e
      continue
    let params := boundNames d[2][0]
    let mut cs := #[]
    for c in d[4].getArgs do
      let sig := c[4]
      let bound := boundNames sig
      let free (n : Name) : Bool :=
        !known.contains n && !params.contains n && !bound.contains n && !n.hasMacroScopes &&
          ((checkValidAutoBoundImplicitName n (autoImplicit.get opts) (relaxedAutoImplicit.get opts)).toOption.getD false)
      let unresolved (n : Name) : CommandElabM Bool := do
        return (← liftCoreM (resolveGlobalName n)).isEmpty
      let untyped := sig[0].getArgs.flatMap fun b =>
        if (b.isOfKind ``Parser.Term.implicitBinder || b.isOfKind ``Parser.Term.strictImplicitBinder ||
            b.isOfKind ``Parser.Term.explicitBinder) && b[2].getNumArgs == 0 then b[1].getArgs.map (·.getId)
        else #[]
      let found ← placed heads (fun n => free n || untyped.contains n) sig
      let mut types : Array (Name × Syntax) := #[]
      for (n, ty) in found do
        if types.any (·.1 == n) then continue
        if untyped.contains n || (← unresolved n) then types := types.push (n, ty)
      if types.isEmpty then
        cs := cs.push c
        continue
      -- a variable after those its type names
      let mut binds : Array (Name × Syntax) := #[]
      let mut todo := types.filter fun (n, _) => !untyped.contains n
      for _ in [:todo.size + 1] do
        let names := todo.map (·.1)
        for (n, ty) in todo do
          unless mentions ty (names.filter (· != n)) && todo.any (fun (m, _) => m != n && mentions ty #[m] && !binds.any (·.1 == m)) do
            binds := binds.push (n, ty)
        todo := todo.filter fun (n, _) => !binds.any (·.1 == n)
      let mut bs := #[]
      for (n, ty) in binds do
        let x := mkIdent n
        let ty : Term := ⟨← parseTerm (← text ty)⟩
        bs := bs.push (← `(bracketedBinder| {$x:ident : $ty})).raw
      for b in sig[0].getArgs do
        let ids := if b[2].getNumArgs == 0 then b[1].getArgs else #[]
        if !ids.isEmpty && ids.all fun x => untyped.contains x.getId && types.any (·.1 == x.getId) then
          for x in ids do
            let some (_, ty) := types.find? (·.1 == x.getId) | continue
            let x : Ident := ⟨x⟩
            let ty : Term := ⟨← parseTerm (← text ty)⟩
            bs := bs.push (← if b.isOfKind ``Parser.Term.implicitBinder then `(bracketedBinder| {$x:ident : $ty})
              else if b.isOfKind ``Parser.Term.strictImplicitBinder then `(bracketedBinder| ⦃$x:ident : $ty⦄)
              else `(bracketedBinder| ($x:ident : $ty))).raw
        else bs := bs.push b
      cs := cs.push (c.setArg 4 (sig.setArg 0 (mkNullNode bs)))
    out := out.push (e.setArg 1 (d.setArg 4 (mkNullNode cs)))
  return out

end Mumi.IndRec
