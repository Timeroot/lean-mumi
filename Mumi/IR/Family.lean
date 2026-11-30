module

public import Lean
public import Mumi.IR.Frontend
public import Mumi.IR.AutoBound
public import Mumi.IR.FixedIndices
public import Mumi.Options
public import Mumi.Displayed

public section

/-!
# Induction-induction and induction-recursion together

`Mumi.IR.Frontend` reads a block of unindexed carriers and their decoders.  This
module reads the general shape: carriers may be *indexed*, an index domain may
be another carrier of the block (induction-induction) or a decoder's value
(a type computed by recursion), and a decoder may recurse over an indexed
carrier.  One universe up, everything is lowered to the *graph* encoding the
frontend uses, described first below, and the induction-induction that is left after the decoders have
become indices is handed to `Mumi.IndInd` through the ordinary `mutual` command.

## The encoding

For every carrier `X (params) : (i₁ : I₁) → … → Type u` with decoders
`f₁ … fₖ`, a record `_ir_X_Sem` holds one field per decoder -- the *semantics* a
value of `X` computes -- and a graph `_ir_X` is indexed by those semantics:

```lean
structure _ir_X_Sem (params) (semantic halves of i₁ … iₙ) : Type (u+1) where
  _ir_out0 : R₁
  …
inductive _ir_X (params) : (i₁ … iₙ, each carrier-typed one split in two) →
    _ir_X_Sem … → Type (u+1)
```

An index `(Γ : Ctx)` of carrier type is split into its semantic half
`_ir_sem_Γ : _ir_Ctx_Sem` and its graph half `Γ : _ir_Ctx _ir_sem_Γ`; a plain
index keeps its type, rewritten so that every decoder application reads the
semantic half it is about.  A constructor field of carrier type splits the same
way, and the constructor's conclusion carries the decoders' clauses as its last
index.  The graph block is still induction-inductive whenever the block was --
`_ir_Ty`'s arity names `_ir_Ctx` -- and that is `Mumi.IndInd`'s job.

The public carrier is `X idx := (s : _ir_X_Sem …) × _ir_X … s`, a decoder is the
projection `fⱼ x := x.1._ir_outj`, a constructor packs the clauses with the graph
constructor, and the recursor is the graph's own recursor with its motives and
minor premises repacked.  Every decoder equation and every iota rule is `rfl`.

Each carrier's graph lands one universe above where the carrier was written,
so a block whose carriers sit in different universes is declared by `Mumi`
across them, and the recursor of each graph then takes motives for the
members of its own strongly connected component only; `X.rec` is read off it
(`graphRecMembers`).

## A `Prop` member

A `Prop` member of the block -- `P : A → Prop`, with `A.a1 … (h : P x)` -- has
no graph.  Its proofs are the well-formedness of the data: the graph
constructors take no proof fields, and after the graph block a `mutual` of
Lean's own declares, in `Prop`, a predicate `_ir_X_W` over every data member's
graph -- a node is well formed when its fields are and the proofs the
constructor was written with are at hand -- and `_ir_P_W` for every `Prop`
member, its fields of carrier type each followed by their well-formedness.
This is what lets a `Prop` constructor take a `B : Type 3` while `A : Type 1`
takes a proof of it: `Mumi.IndInd`'s erasure would lose the well-formedness
of a field the constructor's conclusion does not mention, whereas here the
proof carries it.  The public carrier is then the subtype
`{a : (s : _ir_X_Sem …) × _ir_X … s // _ir_X_W … a.1 a.2}`, `P idx := _ir_P_W …`,
and `X.rec` runs the graph's recursor at the motive
`fun s g => ∀ w, motive ⟨⟨s, g⟩, w⟩`, each minor premise reading the fields'
well-formedness and the proofs off the node's (`_ir_X_invert`, by cases on
the predicate at a motive `_ir_X_Inv` computed by cases on the node).  Iota
is `rfl` by structure eta and proof irrelevance.  `P.rec` and `P.casesOn` come
from `_ir_P_W`'s, with a hypothesis at each proof of a `Prop` member.

Those are the encoding's own eliminators, and in such a block they are
declared under `_ir_elim_` names (`X._ir_elim_rec`): the public `X.rec` and
`P.rec` are the block's one recursion, with displayed `Prop` motives and a
hypothesis at every field, which `Mumi.Displayed` builds out of the two
(`publishJoint`), or, where it cannot, these restated.

## At the universe written

Under `mumi.mahlo` the same block goes through the stage engine on `IR.mahlo`
instead (`emitLowerPublic`): one signature for all the carriers, certificates
`_ir_X_Good` over the raw values, and the public carrier the subtype they
certify.  A `Prop` member is a certificate among them.  `Mumi/IR/README.md`
describes both.

## Nested occurrences

`denest` rewrites a block with nested occurrences (`List U`, `Vec U n`) into one
with a copy of each nesting as a carrier, and `emitNestedPublic` states what comes
out over the originals; with a `Prop` member, `publishNestedJoint` does.

`match` runs through a view made from `X.casesOn` (`Mumi.addViewByCases`).
-/

namespace Mumi.IndRec.Family
open Lean Elab Command

/-- `addDecl`, what the kernel says of it given the declaration's name. -/
private def addDeclNamed (d : Declaration) : CoreM Unit := do
  try Lean.addDecl d catch e => throwError "{d.getNames}: {e.toMessageData}"

/-- A binder of a carrier's arity, after the shared parameters. -/
structure Index where
  name : Name
  type : Syntax
  /-- `some (k, args)` when the binder's type is carrier `k` at index arguments `args`. -/
  member : Option (Nat × Array Syntax) := none
  /-- The binder's type is a `Prop` member: the index is a proof, no data. -/
  proof : Bool := false
  deriving Inhabited

structure Field where
  name : Name
  type : Syntax
  /-- `some (k, args)` when the field is a carrier `k` at index arguments `args`,
  possibly under the binders `domain`. -/
  target : Option (Nat × Array Syntax) := none
  domain : Array Binder := #[]
  /-- `some t` for a hidden field: one the lower view adds for a constructor
  application `t` in an index term, over `domain`: an argument of another
  constructor application (`hiddenArg`), whose semantics is its value's, or a
  conclusion index with such an argument, whose semantics is its own decode. -/
  value : Option Syntax := none
  hiddenArg : Bool := false
  /-- As written: what the public constructor binds it as. -/
  info : BinderInfo := .default
  /-- The target's index arguments as written, proofs among them; `target` has
  the others, which are all the encoding sees. -/
  pubArgs : Array Syntax := #[]
  deriving Inhabited

def Field.implicit (f : Field) : Bool := f.info != .default

structure Ctor where
  name : Name
  fields : Array Field
  /-- The index arguments of the conclusion: those that are no proof. -/
  result : Array Syntax
  /-- Every index argument of the conclusion, as written. -/
  pubResult : Array Syntax := #[]
  /-- At the written universe: the fields and conclusion with every constructor
  application nested inside another in an index term named by a hidden field,
  so that each index term applies a constructor to fields only. -/
  lower : Option (Array Field × Array Syntax) := none
  /-- The documentation written on it, `/-- … -/` with a newline, or `""`. -/
  doc : String := ""
  deriving Inhabited

/-- The constructor as the raw world sees it. -/
def Ctor.lowerOf (c : Ctor) : Ctor :=
  match c.lower with
  | some (fields, result) => { c with fields, result }
  | none => c

structure Member where
  name : Name
  /-- The indices that are no proof: what the encoding sees. -/
  indices : Array Index
  /-- Every index, as written, proofs of the block's propositions among them. -/
  pubIndices : Array Index := #[]
  ctors : Array Ctor
  /-- A member declared in `Prop`: it has no decoders, no semantics and no
  graph; a field of its type is a proof, and one universe up it is a
  well-formedness predicate over the graphs. -/
  prop : Bool := false
  /-- The level of the member's `Type`, as written; `""` for a `Prop` member. -/
  level : String := ""
  doc : String := ""
  deriving Inhabited

structure Decoder where
  name : Name
  target : Nat
  /-- The decoder's own binders for the target's indices, as written. -/
  idx : Array Binder
  major : Name
  majorType : Syntax
  result : Syntax
  /-- One clause per constructor of the target, over the constructor's own field
  names, with the index patterns replaced by the conclusion's index terms. -/
  clauses : Array Syntax
  doc : String := ""
  /-- The shared parameters as the decoder binds them: explicit or implicit, as written. -/
  params : Array Binder := #[]
  deriving Inhabited

structure Block where
  members : Array Member
  decoders : Array Decoder
  params : Array Binder
  /-- The level of the first carrier's `Type`; at the written universe, of every carrier's. -/
  level : String
  /-- Whether the block is lowered at its own universe (`mumi.mahlo true`). -/
  lower : Bool := false
  /-- One universe up, whether the block has a `Prop` member: then every
  public carrier is the subtype of its graph by a well-formedness predicate,
  and the proofs are fields of those predicates' constructors, not of the graph's. -/
  wf : Bool := false
  /-- One universe up, for each data member, the data members whose motives
  its graph's recursor takes, in the recursor's order: every one when Lean
  declared the graph block, those of one strongly connected component when
  `Mumi` declared it across universes.  Empty until the graph is declared, and
  at the written universe, where the recursion is always joint. -/
  recs : Array (Array Nat) := #[]
  /-- At the written universe, the data members by universe, in an order every
  carrier's fields and indices of carrier type come before it: each is one
  stage engine, and to a later engine a carrier of an earlier one is a value
  of a type already declared. -/
  groups : Array (Array Nat) := #[]
  /-- Put before the eliminators' names: `_nested_` when the block is a nested
  one's denesting, whose eliminators over the copies are its own, the public
  ones being stated over the originals afterwards. -/
  elimPrefix : String := ""
  /-- Put after `elimPrefix` before the names of the `Prop` members'
  recursors into `Prop`: `_prop_` where the public ones eliminate into any sort. -/
  propPrefix : String := ""
  /-- The decoders over a `Prop` member: no part of the encoding, defined after
  the block by the member's recursor into any sort. -/
  propDecoders : Array Decoder := #[]
  /-- Whether the eliminators are the encoding's own, under `_ir_elim_` names, the
  public ones being the joint recursion over the data and the proofs that
  `Mumi.Displayed` builds out of them. -/
  internal : Bool := false
  /-- Whether a graph stays at the universe its carrier was written at: with no decoder, there is
  no semantics that wants one above it. -/
  atWritten : Bool := false
  deriving Inhabited

/-- The universe a member's graph lands in. -/
def Block.graphLevel (b : Block) (m : Member) : String :=
  if b.atWritten then m.level else m.level ++ "+1"

/-- The eliminator prefix the block being elaborated is given: `_nested_` while
a denesting is. -/
initialize nestedPrefix : IO.Ref String ← IO.mkRef ""

/-- Whether a block of inductives alone is this encoding's too: one whose well-formedness has to be
one `mutual` with its proofs, which only this encoding has it as (`Mumi.IndInd`'s routing says when). -/
initialize carriersHere : IO.Ref Bool ← IO.mkRef false

/-- While a written block is elaborated a component at a time: the members of
the components so far and the number of parameters, whose one recursion is
built once they all are. -/
initialize jointMembers : IO.Ref (Option (Array Mumi.Displayed.Member × Nat)) ← IO.mkRef none

/-- `s` with each subterm `f` maps replaced, outermost first. -/
partial def replaceStx (f : Syntax → Option Syntax) (s : Syntax) : Syntax :=
  match f s with
  | some t => t
  | none => match s with
    | .node info k xs => .node info k (xs.map (replaceStx f))
    | _ => s

/-- The name of member `m`'s eliminator `base`: `X.rec`, or `X._nested_rec`. -/
def elimName (b : Block) (m : Member) (base : String) : String :=
  m.name.toString ++ "." ++ b.elimPrefix ++ base

/-- The block as its `Prop` members' eliminators are named: publicly even in
the nested pass, which rebuilds only the data members' (theirs mention no
copy); the one into `Prop` set aside (`propPrefix`) where the large one, not
`small`, takes the public name. -/
def Block.forProp (b : Block) (small := true) : Block :=
  { b with elimPrefix := (if b.internal then "_ir_elim_" else if b.elimPrefix == "_nested_" then "_nested_" else "")
      ++ (if small then b.propPrefix else "") }

/-- `attrs` without the tactic registrations where the eliminators are not the
public ones. -/
def elimAttrs (b : Block) (attrs : String) : String :=
  if b.elimPrefix.isEmpty then attrs
  else (attrs.replace ", induction_eliminator" "").replace ", cases_eliminator" ""

/-- A variable of carrier type as the encoding sees it: its semantic half, and
its graph half one universe up, or its raw half and the coherence of that raw
half's decode with the semantics at the universe the block was written at. -/
structure Source where
  name : Name
  sem : String
  graph : String
  /-- At the written universe the coherence; one universe up in a block with
  a `Prop` member, the well-formedness of the graph half (`""` where none is in scope). -/
  coh : String := ""
  deriving Inhabited

/-- Whether a field with this target is a proof: of a `Prop` member. -/
private def isProofTarget (b : Block) (t : Option (Nat × Array Syntax)) : Bool :=
  t.any fun (k, _) => b.members[k]!.prop
/-- The field's target when it is a data member: the recursive fields. -/
private def dataTarget (b : Block) (f : Field) : Option (Nat × Array Syntax) :=
  f.target.filter fun (k, _) => !b.members[k]!.prop
/-- The data members, in order. -/
private def dataMembers (b : Block) : Array Nat :=
  (Array.range b.members.size).filter fun i => !b.members[i]!.prop
/-- The data members `X.rec` takes motives for: those its graph's recursor
does, or, where that is not known, every one. -/
private def scope (b : Block) (i : Nat) : Array Nat :=
  match b.recs[i]? with
  | some s => if s.isEmpty then dataMembers b else s
  | none => dataMembers b
/-- The field's target when it is a data member of `scope`: a field the recursor gives a hypothesis at. -/
private def scopedTarget (b : Block) (scope : Array Nat) (f : Field) : Option (Nat × Array Syntax) :=
  (dataTarget b f).filter fun (k, _) => scope.contains k

private def aux (n : Name) (suffix := "") : String :=
  (n.getPrefix ++ Name.mkSimple ("_ir_" ++ n.getString! ++ suffix)).toString
private def semName (m : Member) := aux m.name "_Sem"
/-- The graph of a data member; the well-formedness predicate of a `Prop` member, which has no graph. -/
private def graphName (m : Member) := if m.prop then aux m.name "_W" else aux m.name
/-- The well-formedness predicate over the graph. -/
private def wfName (m : Member) := aux m.name "_W"
/-- What the well-formedness of a node says of its fields, by cases on the node. -/
private def invName (m : Member) := aux m.name "_Inv"
private def invertName (m : Member) := aux m.name "_invert"
private def wfVar (n : Name) := "_ir_wf_" ++ n.toString
/-- The well-formedness of an index: named apart from a field's, which a
constructor's minor premise binds beside it under the same name. -/
private def idxWfVar (n : Name) := "_ir_xwf_" ++ n.toString
/-- The `Prop` members, in order. -/
private def propMembers (b : Block) : Array Nat :=
  (Array.range b.members.size).filter fun i => b.members[i]!.prop
private def semVar (n : Name) := "_ir_sem_" ++ n.toString
private def ihVar (n : Name) := "_ir_ih_" ++ n.toString
/-- The recursion's value at a recursive field, in a step. -/
private def recVar (n : Name) := "_ir_rec_" ++ n.toString
private def outField (i : Nat) := "_ir_out" ++ toString i
private def pArgs (b : Block) := b.params.map (pname ∘ Binder.name)
/-- The parameters as arguments where an anonymous instance is bound anonymously:
by `‹T›`. -/
private def anonArgs (b : Block) := b.params.map fun p => if p.anon then p.argText else pname p.name
private def withAnonParams (b : Block) (n : String) (xs : Array String) := app n (anonArgs b ++ xs)
private def atParams (b : Block) (n : String) := if b.params.isEmpty then n else app n (pArgs b)
private def withParams (b : Block) (n : String) (xs : Array String) := app n (pArgs b ++ xs)
private def fieldDecl (f : Binder) : CommandElabM String := do
  let d := f.name.toString ++ " : " ++ (← text f.type)
  -- an anonymous instance is bound as written where it is bound as written
  if f.anon && f.info == .instImplicit then return "[" ++ (← text f.type) ++ "]"
  return bracket f.info d
/-- The shared parameters as a generated declaration binds them: explicit, an
instance among them too, which is a local instance all the same.  Every
application of one is positional. -/
private def paramsDecl (b : Block) : CommandElabM String :=
  return join (← b.params.mapM fun p => fieldDecl { p with info := .default, anon := false })
/-- The shared parameters as the carriers bind them: as written. -/
private def carrierParamsDecl (b : Block) : CommandElabM String := return join (← b.params.mapM fieldDecl)
/-- The shared parameters as a public constructor or eliminator binds them: an
explicit one implicit, as Lean's own do, an instance an instance.  Every
application the frontend writes of one is `@`-qualified and positional. -/
private def pubParamsDecl (b : Block) : CommandElabM String :=
  return join (← b.params.mapM fun p => fieldDecl { p with info := if p.info == .default then .implicit else p.info, anon := false })
/-- A decoder's type after its indices: `X idx → R`, or `(a : X idx) → R` where
the result mentions the major, as Lean displays one declared either way. -/
private def decoderTail (d : Decoder) : CommandElabM String := do
  if mentions d.result #[d.major] then
    return "(" ++ d.major.toString ++ " : " ++ (← text d.majorType) ++ ") → " ++ (← text d.result)
  return (← text d.majorType) ++ " → " ++ (← text d.result)
/-- A decoder's shared parameters as its author bound them. -/
private def decParamsDecl (d : Decoder) : CommandElabM String := return join (← d.params.mapM fieldDecl)
/-- The shared parameters a call of decoder `d` writes: its explicit ones. -/
private def writtenParams (d : Decoder) : Array Binder := d.params.filter (!·.implicit)
private def lambda (bs : Array Binder) (body : String) : CommandElabM String := do
  if bs.isEmpty then return body
  return par ("fun " ++ join (← bs.mapM fieldDecl) ++ " => " ++ body)
private def forallS (bs : Array Binder) (body : String) : CommandElabM String := do
  if bs.isEmpty then return body
  return par ("∀ " ++ join (← bs.mapM fieldDecl) ++ ", " ++ body)
private def applyDomain (f : String) (bs : Array Binder) :=
  -- a binder written implicit is passed by its name, which any term of the type takes
  if bs.isEmpty then f else app f (bs.map fun x =>
    if x.info == .default then pname x.name else "(" ++ x.name.toString ++ " := " ++ pname x.name ++ ")")
private def untypedLambda (xs : Array String) (body : String) : String :=
  if xs.isEmpty then body else par ("fun " ++ join xs ++ " => " ++ body)

/-- The engine data member `k` belongs to, at the written universe. -/
private def groupOf (b : Block) (k : Nat) : Nat := (b.groups.findIdx? (·.contains k)).getD 0
/-- The member engine `g` is named after: its first. -/
private def gfirst (b : Block) (g : Nat) : Name := b.members[((b.groups[g]?.bind (·[0]?)).getD 0)]!.name
/-- The universe of engine `g`. -/
private def glevel (b : Block) (g : Nat) : String :=
  let l := b.members[((b.groups[g]?.bind (·[0]?)).getD 0)]!.level
  if l.isEmpty then b.level else l
/-- Whether carrier `j` is of another engine than carrier `k`'s. -/
private def foreign (b : Block) (k j : Nat) : Bool := groupOf b k != groupOf b j
private def sortName (b : Block) (g : Nat) := aux (gfirst b g) "_Sort"
private def sigName (b : Block) (g : Nat) := aux (gfirst b g) "_sig"
private def famName (b : Block) (g : Nat) := aux (gfirst b g) "_Fam"
private def motiveName (b : Block) (g : Nat) := aux (gfirst b g) "_Motive"
private def indName (b : Block) (g : Nat) := aux (gfirst b g) "_induction"
private def sortPat (b : Block) (i : Nat) := "⟨" ++ sortName b (groupOf b i) ++ ".s" ++ toString i ++ "⟩"
private def sortValue (b : Block) (i : Nat) := par (sortPat b i ++ " : ULift " ++ sortName b (groupOf b i))
private def tagName (m : Member) := aux m.name "_Tag"
private def iName (m : Member) := aux m.name "_I"
private def dName (m : Member) := aux m.name "_D"
private def trName (m : Member) := aux m.name "_tr"
private def rawName (m : Member) := aux m.name "_Raw"
private def decName (m : Member) := aux m.name "_dec"
private def goodName (m : Member) := aux m.name "_Good"
/-- A raw value's well-foundedness along its children, from its certificate. -/
private def childWfName (m : Member) := aux m.name "_wf"
/-- A public value's certificate, by cases. -/
private def certName (m : Member) := aux m.name "_cert"
private def pubSemName (m : Member) := aux m.name "_sem"
private def shapeName (m : Member) := aux m.name "_Shape"
private def shapeLemma (m : Member) := aux m.name "_shape"
private def castName (m : Member) := aux m.name "_cast"
private def pieceName (m : Member) (c : Ctor) := aux m.name ("_" ++ c.name.toString ++ "_sem")
private def contName (m : Member) (c : Ctor) (i : Nat) := aux m.name ("_" ++ c.name.toString ++ "_k" ++ toString i)
private def stepName (m : Member) (c : Ctor) := aux m.name ("_" ++ c.name.toString ++ "_step")
/-- The decode of a raw constructor is its piece: at variables, `rfl`. -/
private def valLemma (m : Member) (c : Ctor) := aux m.name ("_" ++ c.name.toString ++ "_val")
/-- A public constructor's raw half is the raw constructor: `rfl`. -/
private def rawLemma (m : Member) (c : Ctor) := aux m.name ("_" ++ c.name.toString ++ "_raw")
private def cohVar (n : Name) := "_ir_coh_" ++ n.toString
/-- The equation pinning a hidden field to its value. -/
private def eqVar (n : Name) := "_ir_eq_" ++ n.toString
private def hVar (n : Name) := "_ir_h_" ++ n.toString
private def pubVar (n : Name) := "_ir_pub_" ++ n.toString
private def packedVar (n : Name) := "_ir_packed_" ++ n.toString
private def cohboxVar (n : Name) := "_ir_cohbox_" ++ n.toString
private def boxVar (n : Name) := "_ir_box_" ++ n.toString
private def valuesVar (n : Name) := "_ir_values_" ++ n.toString
private def sigAt (b : Block) (g : Nat) := atParams b (sigName b g)
private def relationAt (b : Block) (g : Nat) := par ("Mumi.IR.model " ++ sigAt b g) ++ ".lt"
private def indexed (b : Block) (k : Nat) := !b.members[k]!.indices.isEmpty

/-- `s` read as carrier `k` at the shared parameters and some index arguments. -/
private def memberApp? (names : Array Name) (params : Array Binder) (s : Syntax) :
    Option (Nat × Array Syntax) := Id.run do
  -- a carrier is written at its explicit parameters, as Lean's own is, an
  -- implicit one at most named, `U (α := α)`
  let implicits := params.filter (·.info != .default)
  let params := params.filter (·.info == .default)
  let (head, args) := unapp s
  -- `@U α idx`, as the reader writes a carrier with an implicit parameter
  if head.isOfKind ``Parser.Term.explicit then
    let some i := names.findIdx? (same head[1] ·) | return none
    if args.size < implicits.size + params.size then return none
    return some (i, args.extract (implicits.size + params.size) args.size)
  let args := args.filter fun a => !(a.isOfKind ``Parser.Term.namedArgument &&
    implicits.any fun p => a[1].getId == p.name && same a[3] p.name)
  let some i := names.findIdx? (same head ·) | return none
  if args.size < params.size then return none
  if !((args.extract 0 params.size).zip params).all (fun (a, p) => same a p.name) then return none
  return some (i, args.extract params.size args.size)

/-- The constructor `s` names, as `X.c` or `.c` against the expected carrier. -/
private def ctorRef? (b : Block) (expect : Option Nat) (s : Syntax) : Option (Nat × Nat) := Id.run do
  -- `@X.c`, as the reader itself writes a qualified constructor
  let s := if s.isOfKind ``Parser.Term.explicit then s[1] else s
  if s.isOfKind ``Parser.Term.dotIdent then
    let some k := expect | return none
    let some ci := b.members[k]!.ctors.findIdx? (·.name == s[1].getId) | return none
    return some (k, ci)
  unless s.isIdent do return none
  let n := s.getId
  for k in [:b.members.size] do
    let m := b.members[k]!
    if m.name.isPrefixOf n && n != m.name then
      if let some ci := m.ctors.findIdx? (fun c => n == m.name ++ c.name) then
        return some (k, ci)
  return none

/-- The fields of constructor `ci` of carrier `k` an application of it with head
`h` writes, one per field, `none` for an implicit one left out: `@X.c` writes the
parameters and every field, `X.c` and `.c` every field or the explicit ones. -/
private def fieldArgs (b : Block) (k ci : Nat) (h : Syntax) (args : Array Syntax) : Option (Array (Option Syntax)) :=
  let c := b.members[k]!.ctors[ci]!
  if h.isOfKind ``Parser.Term.explicit then
    let fargs := args.extract b.params.size args.size
    if fargs.size == c.fields.size then some (fargs.map some) else none
  else if args.size == c.fields.size then some (args.map some)
  else if args.size == (c.fields.filter (!·.implicit)).size then Id.run do
    let mut out := #[]
    let mut j := 0
    for f in c.fields do
      if f.implicit then out := out.push none
      else
        out := out.push (some args[j]!)
        j := j + 1
    return some out
  else none

/-- `sol` extended by matching `p`, a term over the names `unknowns`, against `t`,
both of carrier `expect` if known: a sought name matches anything, and two
applications of one constructor of the block match field by field where both
write the field.  Anything else says nothing. -/
private partial def matchInto (b : Block) (unknowns : Array Name) (expect : Option Nat)
    (sol : Array (Name × Syntax)) (p t : Syntax) : Array (Name × Syntax) := Id.run do
  let p := unparen p
  let t := unparen t
  if p.isIdent && unknowns.contains p.getId then
    return if sol.any (·.1 == p.getId) then sol else sol.push (p.getId, t)
  let (hp, ap) := unapp p
  let (ht, at_) := unapp t
  -- a dotted head is resolved against the other side's, or the expected carrier
  let expect := expect <|> (ctorRef? b none hp).map (·.1) <|> (ctorRef? b none ht).map (·.1)
  let some (k, ci) := ctorRef? b expect hp | return sol
  unless ctorRef? b expect ht == some (k, ci) do return sol
  let some fp := fieldArgs b k ci hp ap | return sol
  let some ft := fieldArgs b k ci ht at_ | return sol
  let mut sol := sol
  for ((f, x), y) in (b.members[k]!.ctors[ci]!.fields.zip fp).zip ft do
    if let (some x, some y) := (x, y) then
      sol := matchInto b unknowns (f.target.map (·.1)) sol x y
  return sol

/-- The index arguments of a term of carrier `k`: of a variable, as `ctx`
declares it; of a constructor application of the block, its conclusion at the
fields it writes (`qualified`, the application with every field). -/
private def indicesOf (b : Block) (ctx : Array Binder) (k : Nat) (t : Syntax) (qualified : Option Syntax) :
    Option (Array Syntax) := Id.run do
  let t := unparen t
  if t.isIdent then
    let some x := ctx.findRev? (·.name == t.getId) | return none
    let some (k', idx) := memberApp? (b.members.map (·.name)) b.params x.type | return none
    return if k' == k then some idx else none
  let some q := qualified | return none
  let (h, args) := unapp q
  let some (k', ci) := ctorRef? b (some k) h | return none
  unless k' == k do return none
  let some fs := fieldArgs b k ci h args | return none
  let c := b.members[k]!.ctors[ci]!
  let pairs := (c.fields.zip fs).filterMap fun (f, a) => a.map (f.name, ·)
  return some (c.result.map (subst · pairs))


/-- `s` cast where it stands at a decoder's value, in lower mode (`lowerCasts`). -/
private def castIfLower (s : Syntax) : CommandElabM Syntax := do
  let names ← lowerCasts.get
  if names.isEmpty then pure s else castAnonymous names s

/-- A public index term of carrier `expect` as text, every constructor
application of the block in it given its full name with the parameters and
every field, so that the term can be read where no expected type resolves the
dot -- under `.val`, say -- and the encoding can see every field.  An implicit
field written nowhere is found as Lean's elaborator would find it, by matching
the constructor's conclusion against `expectIdx`, the index arguments the term
stands at, and the types of its explicit fields against those of the arguments,
which `ctx` declares where they are variables. -/
private partial def qualifyText (b : Block) (expect : Option Nat) (s : Syntax)
    (ctx : Array Binder := #[]) (expectIdx : Option (Array Syntax) := none) : CommandElabM String := do
  let s ← castIfLower s
  let (h, args) := unapp s
  let some (k, ci) := ctorRef? b expect h | text s
  let m := b.members[k]!
  let c := m.ctors[ci]!
  let some written := fieldArgs b k ci h args | text s
  -- the fields left out, solved for
  let unknowns := (c.fields.zip written).filterMap fun (f, a) => if a.isNone then some f.name else none
  let known := (c.fields.zip written).filterMap fun (f, a) => a.map (f.name, ·)
  let mut sol : Array (Name × Syntax) := #[]
  if !unknowns.isEmpty then
    if let some es := expectIdx then
      for ((x, r), e) in (m.indices.zip c.result).zip es do
        sol := matchInto b unknowns (x.member.map (·.1)) sol (subst r known) e
    for (f, a) in c.fields.zip written do
      let (some (j, pats), some a) := (f.target, a) | continue
      unless f.domain.isEmpty do continue
      let pats := pats.map (subst · known)
      let qa ← if (unapp a).1.isIdent && ctx.any (·.name == (unapp a).1.getId) then pure none
        else
          let solved := unknowns.all fun n => sol.any (·.1 == n)
          let ex := if solved then some (pats.map (subst · sol)) else none
          try pure (some (← parseTerm (← qualifyText b (some j) a ctx ex))) catch _ => pure none
      if let some idx := indicesOf b ctx j a qa then
        for ((x, pt), it) in (b.members[j]!.indices.zip pats).zip idx do
          sol := matchInto b unknowns (x.member.map (·.1)) sol pt it
    for n in unknowns do
      unless sol.any (·.1 == n) do
        throwErrorAt s "Cannot find the implicit field `{n}` of `{m.name}.{c.name}` here; write every field, `{m.name}.{c.name} {c.fields.map (·.name)}`"
  let full := (c.fields.zip written).map fun (f, a) => a.getD ((sol.find? (·.1 == f.name)).map (·.2) |>.getD Syntax.missing)
  let pairs := c.fields.zip full |>.map fun (f, a) => (f.name, a)
  let mut out := #[]
  for (f, a) in c.fields.zip full do
    let ex := f.target.bind fun (_, pats) => if f.domain.isEmpty then some (pats.map (subst · pairs)) else none
    out := out.push (← qualifyText b (f.target.map (·.1)) a ctx ex)
  -- every field, the implicit ones included, so `@`
  return withParams b ("@" ++ m.name.toString ++ "." ++ c.name.toString) out

/-- A decoder's clause with every constructor written `.c` in an index
argument of a decoder application, or in a constructor application of the
block, given its full name with the parameters, as `qualifyText` does for an
index term; the rest of the term is left as written. -/
private partial def qualifyClause (b : Block) (s : Syntax) : CommandElabM Syntax := do
  let (h, args) := unapp s
  if h.isIdent then
    if let some d := b.decoders.find? (·.name == h.getId) then
      let m := b.members[d.target]!
      let written := (Array.range d.idx.size).filter fun j => !d.idx[j]!.implicit
      let nidx := written.size
      let np := (writtenParams d).size
      if args.size ≥ np + nidx + 1 then
        let mut out := #[]
        for i in [:args.size] do
          let a := args[i]!
          if np ≤ i && i < np + nidx then
            let x := m.indices[written[i - np]!]!
            out := out.push (← parseTerm (← qualifyText b (x.member.map (·.1)) a))
          else out := out.push (← qualifyClause b a)
        return ← parseTerm (app (← text h) (← out.mapM text))
  -- `@X.c` too, as `qualifyText` writes one: not its name again inside the `@`
  if (ctorRef? b none h).isSome then
    return ← parseTerm (← qualifyText b none s)
  match s with
  | .node info k xs => return .node info k (← xs.mapM (qualifyClause b))
  | _ => return s

/-- The arguments `args` of carrier `k`'s indices as written, without those at a proof. -/
private def eraseArgs (members : Array Member) (k : Nat) (args : Array Syntax) : Array Syntax :=
  (members[k]!.indices.zip args).filterMap fun (x, a) => if x.proof then none else some a

/-- The block as the encoding sees it: an index that is a proof of one of the
block's propositions is no data, and is dropped from every arity, conclusion
and recursive field's indices, which keep what was written as `pubIndices`,
`pubResult` and `pubArgs` for the public declarations. -/
private def eraseProofs (b : Block) : Block :=
  let ms := b.members
  let members := ms.map fun m =>
    let indices := m.indices.filter (!·.proof) |>.map fun x =>
      { x with member := x.member.map fun (k, args) => (k, eraseArgs ms k args) }
    let ctors := m.ctors.map fun c =>
      let fields := c.fields.map fun f =>
        { f with target := f.target.map (fun (k, args) => (k, eraseArgs ms k args)),
                 pubArgs := (f.target.map (·.2)).getD #[] }
      { c with fields, result := eraseArgs ms (ms.findIdx? (·.name == m.name) |>.getD 0) c.result, pubResult := c.result }
    { m with indices, ctors, pubIndices := m.indices }
  { b with members }

/-- The state `emit` is retried from when a variant of a declaration fails. -/
private def emitFirst (variants : Array String) : CommandElabM Unit := do
  let mut last : Option Exception := none
  for v in variants do
    let saved ← get
    try
      emit v
      return
    catch e =>
      set saved
      last := some e
  if let some e := last then throw e

/-- A `def` that may have to be `noncomputable`: the graph recursor is a kernel
recursor when Lean declared the graph block, and a compiled definition when
`Mumi.IndInd` did. -/
private def emitDef (attrs : String) (rest : String) : CommandElabM Unit :=
  emitFirst #[attrs ++ "def " ++ rest, attrs ++ "noncomputable def " ++ rest]

/-! ## Reading the block -/

/-- `s` with every application of a carrier written in full, `@U α idx`: one
with an implicit parameter is written without it, which a generated
declaration, unlike the block, cannot infer. -/
private partial def pinCarriers (names : Array Name) (params : Array Binder) (s : Syntax) : CommandElabM Syntax := do
  if let some (_, idx) := memberApp? names params s then
    let head := (unapp s).1
    -- a bare carrier name inside a longer application is reached from the application
    let full := "@" ++ head.getId.toString ++ " " ++ String.intercalate " " (params.map fun p => if p.anon then p.argText else p.name.toString).toList
    let idx ← idx.mapM fun a => do
      let a ← pinCarriers names params a
      -- a name stays a name, which the reader compares binders with
      if (unparen a).isIdent then text (unparen a) else return par (← text a)
    return ← parseTerm (par (full ++ (if idx.isEmpty then "" else " " ++ String.intercalate " " idx.toList)))
  match s with
  | .node info k xs => return .node info k (← xs.mapM (pinCarriers names params))
  | _ => return s

/-- A signature with every carrier application in its binders' types and its
type written in full, the binders themselves kept. -/
private partial def pinSig (names : Array Name) (params : Array Binder) (s : Syntax) : CommandElabM Syntax := do
  -- the binders: only their types
  let bs ← s[0].getArgs.mapM fun x => do
    let typed := x.isOfKind ``Parser.Term.explicitBinder || x.isOfKind ``Parser.Term.implicitBinder ||
      x.isOfKind ``Parser.Term.strictImplicitBinder
    if typed && x[2].getNumArgs == 2 then return x.setArg 2 (x[2].setArg 1 (← pinCarriers names params x[2][1]))
    return x
  let s := s.setArg 0 (mkNullNode bs)
  if s[1].getNumArgs == 0 then return s
  return s.setArg 1 (s[1].setArg 0 (s[1][0].setArg 1 (← pinCarriers names params s[1][0][1])))

/-- An identifier in `s` that is `n` followed by more, `n.length`. -/
private partial def dottedOf (s : Syntax) (n : Name) : Option Syntax :=
  if s.isIdent then
    if s.getId != n && s.getId.getRoot == n && n.isPrefixOf s.getId then some s else none
  else s.getArgs.findSome? (dottedOf · n)

/-- `s` with each `n.rest`, for `(n, t)` among `pairs`, written `(t).rest`. -/
private partial def substDotted (s : Syntax) (pairs : Array (Name × Syntax)) : CommandElabM Syntax := do
  if s.isIdent then
    let id := s.getId
    if let some (n, t) := pairs.find? fun (n, _) => id != n && n.isPrefixOf id && id.getRoot == n then
      let rest := id.replacePrefix n .anonymous
      return ← parseTerm ("(" ++ (← text t) ++ ")." ++ rest.toString)
    return s
  match s with
  | .node info k xs => return .node info k (← xs.mapM (substDotted · pairs))
  | _ => return s

private def readBlock (elems : Array Syntax) : CommandElabM Block := do
  unless (← getScope).varDecls.isEmpty do
    throwError "IR prototype does not yet support section variables; write shared parameters on each declaration"
  let globalNames := elems.map (·[1][1][0].getId)
  -- a carrier with an implicit parameter is written in full from here on
  let elems ← do
    let carriers := elems.filter (·[1].isOfKind ``Parser.Command.«inductive»)
    let some first := carriers[0]? | pure elems
    let (ps, _) ← signature first[1][2]
    if ps.all (fun p => p.info == .default || p.info == .instImplicit) then pure elems
    else
      let names := carriers.map (·[1][1][0].getId)
      -- the bodies only: a declaration's own name and binders stay as written
      elems.mapM fun e => do
        let d := e[1]
        if d.isOfKind ``Parser.Command.«inductive» then
          return e.setArg 1 ((d.setArg 2 (← pinSig names ps d[2])).setArg 4 (← pinCarriers names ps d[4]))
        return e.setArg 1 ((d.setArg 2 (← pinSig names ps d[2])).setArg 3 (← pinCarriers names ps d[3]))
  let mut params : Array Binder := #[]
  let mut level := ""
  let mut heads : Array (Name × Array Binder × Bool × String × String) := #[]
  for e in elems do
    checkReservedNames e
    unless plainModifiers e[0] do throwErrorAt e "IR prototype does not yet support declaration modifiers or attributes inside a block"
    let d := e[1]
    -- a copy of a nested application is named under the first carrier
    unless d[1][0].getId.isAtomic || (d[1][0].getId.getString!.startsWith "nested_" && (← nestedPrefix.get) != "") do
      throwErrorAt d "IR prototype requires simple declaration names; place the mutual block inside a namespace"
    unless d[1][1].getNumArgs == 0 do throwErrorAt d "IR prototype uses surrounding universe declarations, not explicit declaration universe lists"
    if d.isOfKind ``Parser.Command.«inductive» then
      let (ps, result) ← signature d[2]
      let (idx, result) ← telescope result
      -- an index written as an arrow is named as Lean names it, `a`
      let fresh := domainNames (idx.map (·.name))
        (globalNames ++ ps.map (·.name) ++ (idx.filter (!·.name.toString.startsWith "_ir_arg")).map (·.name))
      let idx := (idx.zip fresh).map fun (x, n) =>
        if x.name.toString.startsWith "_ir_arg" then { x with name := n } else x
      let prop := result.isOfKind ``Parser.Term.prop
      unless prop || result.isOfKind ``Parser.Term.type do
        throwErrorAt result "IR prototype supports carriers declared in Type u, possibly indexed, and members in Prop"
      let l ← if prop then pure "" else if result[1].getNumArgs == 0 then pure "0" else pure (result[1][0].reprint.getD "0" |>.trimAscii.toString)
      if heads.isEmpty then params := ps
      else
        unless ps.size == params.size && (← (ps.zip params).allM fun (a,b) => do return a.name == b.name && (← text a.type) == (← text b.type)) do
          throwErrorAt d "IR prototype requires identical shared parameters on all declarations"
      unless prop do
        if level.isEmpty then level := l
      unless d[6][0].getNumArgs == 0 do throwErrorAt d "IR prototype does not yet support deriving clauses"
      heads := heads.push (d[1][0].getId, idx, prop, l, docOf e[0])
  checkDistinct (params.map (·.name)) globalNames
  for p in params do checkTermBinders (globalNames ++ params.map (·.name)) p.type
  let names := heads.map (·.1)
  -- the arities, now that every carrier's name and arity length are known
  let mut members : Array Member := #[]
  for (n, idx, prop, l, doc) in heads do
    checkDistinct (idx.map (·.name)) (globalNames ++ params.map (·.name))
    let mut indices := #[]
    for x in idx do
      checkTermBinders (globalNames ++ params.map (·.name) ++ idx.map (·.name)) x.type
      let member := memberApp? names params x.type
      if let some (k, args) := member then
        unless args.size == heads[k]!.2.1.size do
          throwErrorAt x.type "The carrier `{names[k]!}` takes {heads[k]!.2.1.size} indices"
      else if mentions x.type names then
        throwErrorAt x.type "An index domain may name a carrier only as that carrier applied to its indices; anything else has to go through a decoder"
      let proof := member.any fun (k, _) => heads[k]!.2.2.1
      indices := indices.push { name := x.name, type := x.type, member, proof }
    members := members.push { name := n, indices, ctors := #[], prop, level := l, doc }
  -- constructors
  let mut mi := 0
  for e in elems do
    let d := e[1]
    if d.isOfKind ``Parser.Command.«inductive» then
      let m := members[mi]!
      let mut ctors := #[]
      for c in d[4].getArgs do
        unless plainModifiers c[2] do throwErrorAt c "IR prototype does not yet support constructor modifiers"
        unless c[3].getId.isAtomic do throwErrorAt c "IR prototype requires simple constructor names"
        let (bs, result) ← signature c[4]
        let (tail, result) ← telescope result bs.size
        checkDistinct ((bs ++ tail).map (·.name)) (globalNames ++ params.map (·.name))
        let result ← if c[4][1].getNumArgs == 0 then
            if m.indices.isEmpty then parseTerm (app m.name.toString ((params.filter (·.info == .default)).map (pname ∘ Binder.name)))
            else throwErrorAt c "A constructor of the indexed carrier `{m.name}` has to state its conclusion"
          else pure result
        let some (k, idxArgs) := memberApp? names params result
          | throwErrorAt result "IR constructor must return its own carrier at the unchanged parameters"
        unless k == mi do throwErrorAt result "IR constructor must return its own carrier at the unchanged parameters"
        unless idxArgs.size == m.indices.size do
          throwErrorAt result "The carrier `{m.name}` takes {m.indices.size} indices"
        let fieldNames := (bs ++ tail).map (·.name)
        let fs ← (bs ++ tail).mapM fun f => do
          checkTermBinders (globalNames ++ params.map (·.name) ++ fieldNames) f.type
          let (domain, r) ← telescope f.type
          let target := memberApp? names params r
          if let some (k, args) := target then
            unless args.size == members[k]!.indices.size do
              throwErrorAt r "The carrier `{names[k]!}` takes {members[k]!.indices.size} indices"
          if target.isNone && mentions f.type names then
            throwErrorAt f.type "IR recursive occurrences must be a carrier or a function returning a carrier; nested and negative occurrences are not supported"
          if domain.any (fun x => mentions x.type names) && target.isSome then
            throwErrorAt f.type "IR recursive argument domains cannot contain the carriers themselves"
          let mut renamed := #[]
          let mut pairs : Array (Name × Syntax) := #[]
          let fresh := domainNames (domain.map (·.name))
            (globalNames ++ params.map (·.name) ++ fieldNames ++ m.indices.map (·.name) ++
              (identsOf f.type).filter fun n => !(domain.map (·.name)).contains n)
          for k in [:domain.size] do
            let x := domain[k]!
            let name := fresh[k]!
            renamed := renamed.push { x with name, type := subst x.type pairs }
            pairs := pairs.push (x.name, mkIdent name)
          let target := target.map fun (k, args) => (k, args.map (subst · pairs))
          return { name := f.name, type := f.type, target, domain := if target.isSome then renamed else #[], info := f.info : Field }
        for x in idxArgs do checkTermBinders (globalNames ++ params.map (·.name) ++ fieldNames) x
        ctors := ctors.push { name := c[3].getId, fields := fs, result := idxArgs, doc := docOf c[0] }
      if ctors.isEmpty then throwErrorAt d "IR prototype currently requires at least one constructor per carrier"
      members := members.modify mi fun m => { m with ctors }
      mi := mi + 1
  -- a constructor written `.c` or `X.c` in an index term is given its full
  -- name, applied to the parameters with `@`; a field's type is restated only
  -- where that changed it
  let tmp : Block := { members, decoders := #[], params, level }
  members ← members.mapIdxM fun mi' m => do
    let ctors ← m.ctors.mapM fun c => do
      let ctx := c.fields.map fun f => ({ name := f.name, type := f.type } : Binder)
      -- an index's own type at the arguments before it
      let at_ (k : Nat) (args : Array Syntax) (j : Nat) : Option (Array Syntax) := do
        let x := members[k]!.indices[j]!
        let some (_, idx) := x.member | none
        let pairs := (members[k]!.indices.zip args).extract 0 j |>.map fun (y, a) => (y.name, a)
        some (idx.map (subst · pairs))
      let mut qresult := #[]
      for j in [:m.indices.size] do
        let x := m.indices[j]!
        qresult := qresult.push (← parseTerm (← qualifyText tmp (x.member.map (·.1)) c.result[j]! ctx (at_ mi' c.result j)))
      let result := qresult
      let fields ← c.fields.mapM fun f => do
        let some (k, args) := f.target | pure f
        let mut qargs := #[]
        for j in [:members[k]!.indices.size] do
          let x := members[k]!.indices[j]!
          qargs := qargs.push (← parseTerm (← qualifyText tmp (x.member.map (·.1)) args[j]! (ctx ++ f.domain) (at_ k args j)))
        -- restated only where a dotted constructor was resolved: the `@` a
        -- qualified one gains is no change
        let plain (q : Syntax) : CommandElabM String := do return (← text q).replace "@" ""
        if (← args.mapM plain) == (← qargs.mapM plain) then return f
        let type ← parseTerm (← forallS f.domain (withParams tmp ("@" ++ members[k]!.name.toString) (← qargs.mapM text)))
        pure { f with target := some (k, qargs), type }
      pure { c with result, fields }
    pure { m with ctors }
  -- decoders
  let mut decoders : Array Decoder := #[]
  for e in elems do
    let d := e[1]
    if d.isOfKind ``Parser.Command.definition then
      let (ps, ty) ← signature d[2]
      -- explicit or implicit, as the author wishes
      unless ps.size ≥ params.size && (← (ps.zip params).allM fun (a,b) => do return a.name == b.name && (← text a.type) == (← text b.type)) do
        throwErrorAt d "IR decoder must repeat the shared parameters, followed by the carrier's indices and one carrier argument"
      -- the major is the last binder that is a carrier at exactly the binders
      -- before it; what follows it is the result.  Indices may be bound before
      -- the colon, implicit there if wished
      let mut acc : Array Binder := ps.extract params.size ps.size
      let mut cur := ty
      let mut found : Option (Nat × Nat) := none
      let mut result := ty
      repeat
        let (bs, rest) ← telescopeHead cur acc.size
        if bs.isEmpty then break
        for k in [:bs.size] do
          let x := bs[k]!
          if let some (i, idxArgs) := memberApp? names params x.type then
            if acc.size == members[i]!.indices.size && (idxArgs.zip acc).all (fun (a, y) => same a y.name) then
              found := some (i, acc.size)
              let trailing := bs.extract (k+1) bs.size
              result ← if trailing.isEmpty then pure rest else parseTerm (← forallS trailing (← text rest))
          acc := acc.push x
        cur := rest
      let some (i, pos) := found
        | throwErrorAt ty "IR decoder must have signature (indices) → Carrier indices → Result, with the carrier's indices bound in order just before it, not {← text ty}"
      let m := members[i]!
      let args := acc.extract 0 (pos+1)
      let major := args.back!
      checkDistinct (args.map (·.name)) (globalNames ++ params.map (·.name))
      for x in args do checkTermBinders (globalNames ++ params.map (·.name) ++ args.map (·.name)) x.type
      checkTermBinders (globalNames ++ params.map (·.name) ++ args.map (·.name)) result
      unless d[3].isOfKind ``Parser.Command.declValEqns do throwErrorAt d[3] "IR prototype requires equation-style decoder definitions"
      let eqns := d[3][0]
      -- a decoder recurses structurally by construction: a termination annotation says nothing
      unless eqns[2].getNumArgs == 0 do
        throwErrorAt eqns "IR prototype does not accept where declarations"
      let blk : Block := { members, decoders := #[], params, level }
      let alts ← Mumi.IndRec.flattenEquations eqns[0][0].getArgs m.ctors.size
        (fun h => match ctorRef? blk (some i) h with | some (k, ci) => if k == i then some ci else none | none => none)
        (fun ci n =>
          let fs := m.ctors[ci]!.fields
          if n == fs.size then some (fs.map (·.target.isSome))
          else if n == (fs.filter (!·.implicit)).size then some ((fs.filter (!·.implicit)).map (·.target.isSome))
          else none)
        (fun ci => parseTerm ("." ++ m.ctors[ci]!.name.toString))
        (fun ci => (m.ctors[ci]!.fields.filter (!·.implicit)).size)
      let mut clauses := Array.replicate m.ctors.size Syntax.missing
      for alt in alts do
        unless alt[1].getNumArgs == 1 do throwErrorAt alt "IR equations need one pattern list"
        let pats := alt[1][0].getSepArgs
        -- as Lean's own equations, they match only the indices bound after the
        -- colon, explicitly: one before it is read as the pattern of its name
        -- (`_` where a field of the constructor has the name), an implicit one as `_`
        let before := ps.size - params.size
        let written := (Array.range args.pop.size).filter fun i => i ≥ before && !args.pop[i]!.implicit
        let pats ← if pats.size == written.size + 1 && written.size < m.indices.size then do
            let mut full := #[]
            let mut k := 0
            for j in [:args.pop.size] do
              let x := args.pop[j]!
              if j < before then
                let (h, xs) := unapp pats.back!
                -- a field of that name is no clash where the conclusion has it at this index: a
                -- copy indexed by a local, `cons (n : Nat) … : C n`
                let fields := match ctorRef? { members, decoders := #[], params, level } (some i) h with
                  | some (k, ci) =>
                    let c := members[k]!.ctors[ci]!
                    (c.fields.map fun (f : Field) => f.name).filter fun f => !(c.result[j]?.any (same · f))
                  | none => #[]
                let taken := xs.any (same · x.name) || fields.contains x.name
                full := full.push (← parseTerm (if taken || x.implicit then "_" else x.name.toString))
              else if x.implicit then full := full.push (← parseTerm "_")
              else
                full := full.push pats[k]!
                k := k + 1
            pure (full.push pats.back!)
          else pure pats
        unless pats.size == m.indices.size + 1 do
          throwErrorAt alt "IR equations over `{m.name}` need {m.indices.size + 1} patterns: one per index (`_` or a name) and one flat constructor pattern"
        let mut idxPats : Array (Option Name) := #[]
        for p in pats.extract 0 m.indices.size do
          if p.isOfKind ``Parser.Term.hole then idxPats := idxPats.push none
          else if p.isIdent then idxPats := idxPats.push (some p.getId)
          else throwErrorAt p "An index pattern of an IR equation is `_` or a name"
        let (h, xs) := unapp pats.back!
        let some (k, ci) := ctorRef? { members, decoders := #[], params, level } (some i) h
          | throwErrorAt h "Unknown constructor in IR equation"
        unless k == i do throwErrorAt h "This constructor belongs to `{names[k]!}`, not `{m.name}`"
        let c := m.ctors[ci]!
        -- an implicit field may be left out of the pattern, as Lean's own are; it then goes by its own
        -- name, unless an index pattern has it (`| n, .cons a as` of `Vec.cons {n}`): then unnamed
        let explicitFields := c.fields.filter (!·.implicit)
        let idxTaken := idxPats.filterMap id
        let xs : Array Syntax := if xs.size == explicitFields.size && explicitFields.size < c.fields.size then Id.run do
            let mut full : Array Syntax := #[]
            let mut k := 0
            for f in c.fields do
              if f.implicit then
                full := full.push (if idxTaken.contains f.name then mkHole .missing else (mkIdent f.name).raw)
              else
                full := full.push xs[k]!
                k := k + 1
            full
          else xs
        -- `_` is a field the clause does not use, under a name of its own
        let xs := xs.mapIdx fun k x => if x.isOfKind ``Parser.Term.hole then (mkIdent (Name.mkSimple s!"_ir_hole_{k}")).raw else x
        unless xs.size == c.fields.size && xs.all (·.isIdent) do throwErrorAt alt "IR equations require one variable for each constructor field (no nested patterns)"
        let idxNames := idxPats.filterMap id
        checkDistinct (xs.map (·.getId) ++ idxNames) (globalNames ++ params.map (·.name))
        -- an index named as the field the conclusion has there is that field: a copy indexed by a
        -- local, `cons (n : Nat) … : C n`, read by `| n, v :: vs`
        let isField (n : Name) : Bool := (List.range idxPats.size).any fun j =>
          idxPats[j]! == some n && (c.result[j]?.any (same · n))
        -- a field the clause names, which the clause then reads under the field's own name
        let named (f : Field) : Bool := (xs.zip c.fields).any fun (x, g) =>
          g.name == f.name && !x.getId.toString.startsWith "_ir_hole_"
        for n in idxNames do
          if c.fields.any (fun f => f.name == n && named f) && !isField n then
            throwErrorAt alt "The index name `{n}` is also a field name of `{c.name}`; rename one"
        checkTermBinders (globalNames ++ params.map (·.name) ++ c.fields.map (·.name) ++ xs.map (·.getId) ++ idxNames) alt[3]
        for f in c.fields do
          -- an index's name is the index, whatever field has it too
          if !(xs.any (same · f.name)) && !idxNames.contains f.name && mentionsPrefix alt[3] f.name then
            throwErrorAt alt[3] "IR equation would capture constructor field name '{f.name}'; use the constructor's variable names or qualify the external reference"
        unless clauses[ci]!.isMissing do throwErrorAt alt "Duplicate IR constructor equation"
        let pairs := xs.zip c.fields |>.map fun (x,f) => (x.getId, mkIdent f.name)
        let rhs := subst alt[3] pairs
        -- an index the equation named stands for what the conclusion says it is
        let idxPairs := (idxPats.zip c.result).filterMap fun (p, t) => p.map fun n => (n, t)
        -- `n.succ` of it too; of one of carrier type that is reading it otherwise than through decoders
        for (p, x) in idxPats.zip m.indices do
          let some n := p | continue
          if let some s := (dottedOf rhs n) then
            if x.member.isSome then
              throwErrorAt s "IR continuations may use recursive fields and indices of carrier type only through their decoders"
        let rhs ← substDotted rhs idxPairs
        clauses := clauses.set! ci (subst rhs idxPairs)
      if clauses.any (·.isMissing) then throwErrorAt d "IR decoder must have exactly one equation for every constructor"
      let idx := args.extract 0 m.indices.size
      let name := d[1][0].getId
      decoders := decoders.push { name, target := i, idx, major := major.name, majorType := major.type, result, clauses, doc := docOf e[0], params := ps.extract 0 params.size }
  -- a decoder over a `Prop` member is no part of the encoding, and nothing in it may use one
  let propDecoders := decoders.filter fun d => members[d.target]!.prop
  let dataDecoders := decoders.filter fun d => !members[d.target]!.prop
  let pdNames := propDecoders.map (·.name)
  for e in elems do
    unless pdNames.contains e[1][1][0].getId do
      if mentions e[1] pdNames then
        throwErrorAt e "A decoder over a `Prop` member is defined after the block, by its recursor: nothing else in the block can use one"
  let b : Block := { members, decoders := dataDecoders, params, level, propDecoders }
  let qualify (d : Decoder) : CommandElabM Decoder := do return { d with clauses := ← d.clauses.mapM (qualifyClause b) }
  return eraseProofs { b with decoders := ← dataDecoders.mapM qualify, propDecoders := ← propDecoders.mapM qualify }

/-! ## The semantic world

Everything a decoder's clause, a decoder's result type, a plain index domain and
a non-recursive field are stated in, read so that a decoder applied to a
variable of carrier type becomes a projection out of that variable's semantic
half. -/

/-- Where `s` is `x ys` for a source `x`, the source and the arguments. -/
private def sourceApp? (src : Array Source) (s : Syntax) : Option (Source × Array Syntax) :=
  let (h, ys) := unapp s
  if h.isIdent then (src.findRev? (·.name == h.getId)).map (·, ys) else none

/-- The equations a raw constructor's decode is its piece by: `_at`, `_dec` at an indexed member,
`_val` at another. -/
private def decRules (b : Block) : Array String :=
  (dataMembers b).flatMap fun i =>
    let m := b.members[i]!
    m.ctors.flatMap fun c => if indexed b i then
        #[aux m.name ("_" ++ c.name.toString ++ "_at"), aux m.name ("_" ++ c.name.toString ++ "_dec")]
      else #[valLemma m c]

/-- `t` cast where it is stated at a piece and wanted at a raw constructor's decode, in lower mode. -/
private def castToDecode (b : Block) (t : String) : String :=
  if b.lower then par ("mumi_cast% [" ++ String.intercalate ", " (decRules b).toList ++ "] " ++ par t) else t

mutual

/-- `s` rewritten into the semantic world. -/
partial def semantic (b : Block) (src : Array Source) (s : Syntax) : CommandElabM Syntax := do
  let (head, args) := unapp s
  if let some di := b.decoders.findIdx? (same head ·.name) then
    let d := b.decoders[di]!
    -- the implicit indices are not written
    let nidx := (d.idx.filter (!·.implicit)).size
    -- and the implicit parameters
    let ps := writtenParams d
    unless args.size ≥ ps.size + nidx + 1 do
      throwErrorAt s "IR decoder calls must be fully applied to a value of the carrier"
    unless ((args.extract 0 ps.size).zip ps).all (fun (a,p) => same a p.name) do
      throwErrorAt s "IR decoder parameters must remain unchanged"
    -- the index arguments are determined by the major and are not read
    let major := args[ps.size + nidx]!
    let base ← semOfMajor b src major
    let base := if base.isEmpty then outField di else par base ++ "." ++ outField di
    let extra ← (args.extract (ps.size + nidx + 1) args.size).mapM (semantic b src)
    let extraText ← extra.mapM text
    return ← parseTerm (if extra.isEmpty then base else app base extraText)
  -- `x.length` is `x` read otherwise too
  if s.isIdent && (src.any (fun x => x.name == s.getId || x.name == s.getId.getRoot) ||
      b.members.any (·.name == s.getId) || b.decoders.any (·.name == s.getId)) then
    throwErrorAt s "IR continuations may use recursive fields and indices of carrier type only through their decoders"
  if s.isOfKind ``Parser.Term.explicitBinder then
    for n in s[1].getArgs do
      if src.any (·.name == n.getId) then throwErrorAt n "IR prototype does not support shadowing a recursive field name"
  match s with
  | .node info k xs => return .node info k (← xs.mapM (semantic b src))
  | _ => return s

/-- The semantic half of the major of a decoder call: `""` for the value a
decoder's result is about, otherwise a term. -/
partial def semOfMajor (b : Block) (src : Array Source) (s : Syntax) : CommandElabM String := do
  if let some (x, ys) := sourceApp? src s then
    if x.sem.isEmpty then
      unless ys.isEmpty do throwErrorAt s "A decoder's result may mention an earlier decoder of the same value only"
      return ""
    let ys ← ys.mapM (semText b src)
    return if ys.isEmpty then x.sem else app x.sem ys
  if (ctorRef? b none (unapp s).1).isSome then
    return (← pair b src none s).1
  throwErrorAt s "IR decoder calls must target a recursive field, an index of carrier type, or a constructor application"

/-- `semantic`, as text, parenthesised so that it can stand as an argument. -/
partial def semText (b : Block) (src : Array Source) (s : Syntax) : CommandElabM String := do
  return par (← text (← semantic b src s))

/-- A term of carrier type, as its halves: the semantic one, the graph or raw
one, and in lower mode the coherence of the raw one.  It is a source, a source
applied to arguments, or a constructor application. -/
partial def pair (b : Block) (src : Array Source) (expect : Option Nat) (s : Syntax) :
    CommandElabM (String × String × String) := do
  if let some (x, ys) := sourceApp? src s then
    if x.sem.isEmpty then throwErrorAt s "A decoder's result may mention the value it is about only through decoders"
    let ys ← ys.mapM (semText b src)
    let at_ (t : String) := if ys.isEmpty then t else app t ys
    return (at_ x.sem, at_ x.graph, if x.coh.isEmpty then "" else at_ x.coh)
  let (h, args) := unapp s
  let some (k, ci) := ctorRef? b expect h
    | throwErrorAt s "An index of carrier type has to be a recursive field, one applied to its arguments, or a constructor application, not {← text s}"
  if let some e := expect then
    unless e == k do throwErrorAt s "Expected a value of `{b.members[e]!.name}`"
  let m := b.members[k]!
  let c := m.ctors[ci]!
  -- `@X.c` carries the parameters; `X.c` and `.c` leave them implicit
  let np := if h.isOfKind ``Parser.Term.explicit then b.params.size else 0
  unless args.size == np + c.fields.size do
    throwErrorAt s "The constructor `{m.name}.{c.name}` takes {np + c.fields.size} arguments here, every field included"
  unless ((args.extract 0 np).zip b.params).all (fun (a,p) => same a p.name) do
    throwErrorAt s "IR constructor parameters must remain unchanged"
  let fargs := args.extract np args.size
  let (inner, pairs, split, semArgs, rawArgs) ← instantiate b src c fargs
  ctorPair b src inner pairs split semArgs rawArgs k ci

/-- The fields of `c` at the arguments `fargs`: sources for the recursive ones,
substitutions for the rest, the arguments the graph constructor takes, and the
semantic arguments and raw arguments the lower mode takes. -/
partial def instantiate (b : Block) (src : Array Source) (c : Ctor) (fargs : Array Syntax) :
    CommandElabM (Array Source × Array (Name × Syntax) × Array String × Array String × Array String) := do
  let mut inner : Array Source := #[]
  let mut pairs : Array (Name × Syntax) := #[]
  let mut split : Array String := #[]
  let mut semArgs : Array String := #[]
  let mut rawArgs : Array String := #[]
  let fpairs := (c.fields.zip fargs).map fun (f, a) => (f.name, a)
  for f in c.lowerOf.fields do
    -- a hidden field stands for its value at the arguments
    let a := match f.value with
      | some v => subst v fpairs
      | none => ((fpairs.find? (·.1 == f.name)).map (·.2)).getD Syntax.missing
    if let some (k, _) := dataTarget b f then
      unless f.value.isSome || f.domain.isEmpty || (unapp a).2.isEmpty || (sourceApp? src a).isSome do
        throwErrorAt a "A function-valued field passed to a constructor here has to be a name"
      let (sa, ga, ca) ← pair b src (some k) a
      -- a hidden field under binders is a function of them
      let dom := if f.value.isSome then f.domain else #[]
      let sa ← lambda dom sa
      let ga ← lambda dom ga
      let ca ← if ca.isEmpty then pure "" else lambda dom ca
      if f.value.isNone then
        inner := inner.push { name := f.name, sem := sa, graph := ga, coh := ca }
        split := split.push sa |>.push ga
      unless f.hiddenArg do semArgs := semArgs.push sa
      rawArgs := rawArgs.push ga
      -- stated at the semantic expression of the index, which the raw constructor's decode is only by
      -- the decode rules where the index is itself a raw constructor's
      if b.lower && !b.members[k]!.indices.isEmpty then rawArgs := rawArgs.push (if ca.isEmpty then ca else castToDecode b ca)
    else
      pairs := pairs.push (f.name, a)
      let v ← semText b src a
      -- a proof of a `Prop` member is no argument of the graph or raw
      -- constructor, nor of a semantic piece: it is the certificate's
      unless isProofTarget b f.target do
        split := split.push v
        semArgs := semArgs.push v
        rawArgs := rawArgs.push (castToDecode b v)
  return (inner, pairs, split, semArgs, rawArgs)

/-- The decoders' clauses at `X.c`, with the fields read as `ctx`/`pairs`. -/
partial def ctorVals (b : Block) (ctx : Array Source) (k ci : Nat) (pairs : Array (Name × Syntax)) :
    CommandElabM (Array String) := do
  let mut vals := #[]
  for di in [:b.decoders.size] do
    let d := b.decoders[di]!
    if d.target == k then vals := vals.push (← semText b ctx (subst d.clauses[ci]! pairs))
  return if vals.isEmpty then #["PUnit.unit"] else vals

/-- The halves of `X.c` at fields read as `inner`/`pairs`, whose graph
arguments are `split`, and whose semantic and raw arguments are `semArgs` and
`rawArgs`.  In lower mode the raw half is the raw constructor and the
coherence is `rfl`, the decode of a rolled raw term reducing to its semantics. -/
partial def ctorPair (b : Block) (src : Array Source) (inner : Array Source) (pairs : Array (Name × Syntax))
    (split semArgs rawArgs : Array String) (k ci : Nat) : CommandElabM (String × String × String) := do
  let m := b.members[k]!
  let c := m.ctors[ci]!
  let ctx := src ++ inner
  if b.lower then
    -- its coherence is the constructor's `_at` lemma, proved once at variables:
    -- inline `rfl` would need the decode of a rolled term inside another to
    -- reduce, which the stage engine does not do
    let coh := if m.indices.isEmpty then "" else castToDecode b (withParams b (aux m.name ("_" ++ c.name.toString ++ "_at")) rawArgs)
    return (par (withParams b (pieceName m c) semArgs ++ "._ir_val"),
      withParams b (rawName m ++ "." ++ c.name.toString) rawArgs, coh)
  -- the semantic halves of the conclusion's indices
  let mut semIdx := #[]
  for (x, t) in m.indices.zip c.result do
    let t := subst t pairs
    if let some (j, _) := x.member then semIdx := semIdx.push (← pair b ctx (some j) t).1
    else semIdx := semIdx.push (← semText b ctx t)
  let vals ← ctorVals b ctx k ci pairs
  let sem := app ("@" ++ semName m ++ ".mk") (pArgs b ++ semIdx ++ vals)
  -- in a well-formed block the third half is the node's well-formedness: the
  -- constructor of the predicate at the fields' and the proofs the arguments supply
  let wf ← if !b.wf || inner.any (·.coh.isEmpty) then pure "" else do
    let props ← (c.fields.filter fun f => isProofTarget b f.target).mapM fun f =>
      semText b src (((pairs.find? (·.1 == f.name)).map (·.2)).getD Syntax.missing)
    pure (app (wfName m ++ "." ++ c.name.toString) (split ++ inner.map (·.coh) ++ props))
  -- the graph constructor takes the block's parameters implicitly, as any constructor does
  return (sem, app (graphName m ++ "." ++ c.name.toString) split, wf)

end

/-- The index arguments `args` of carrier `k`, as the graph takes them: two
halves for an index of carrier type, one for a plain one. -/
private def graphIdx (b : Block) (src : Array Source) (k : Nat) (args : Array Syntax) : CommandElabM (Array String) := do
  let mut out := #[]
  for (x, t) in b.members[k]!.indices.zip args do
    if let some (j, _) := x.member then
      let (s, g, _) ← pair b src (some j) t
      out := out.push s |>.push g
    else out := out.push (← semText b src t)
  return out

/-- The semantic halves alone. -/
private def semIdx (b : Block) (src : Array Source) (k : Nat) (args : Array Syntax) : CommandElabM (Array String) := do
  let mut out := #[]
  for (x, t) in b.members[k]!.indices.zip args do
    if let some (j, _) := x.member then out := out.push (← pair b src (some j) t).1
    else out := out.push (← semText b src t)
  return out

/-- The arity of carrier `i` as the graph takes it, and the sources it binds. -/
private def graphArity (b : Block) (i : Nat) (implicit := false) : CommandElabM (Array String × Array Source) := do
  let mut out := #[]
  let mut src : Array Source := #[]
  let bind (d : String) := if implicit then "{" ++ d ++ "}" else par d
  for x in b.members[i]!.indices do
    if let some (k, args) := x.member then
      let sIdx ← semIdx b src k args
      let gIdx ← graphIdx b src k args
      out := out.push (bind (semVar x.name ++ " : " ++ withParams b (semName b.members[k]!) sIdx))
      out := out.push (bind (x.name.toString ++ " : " ++ withParams b (graphName b.members[k]!) (gIdx ++ #[semVar x.name])))
      src := src.push { name := x.name, sem := semVar x.name, graph := x.name.toString, coh := idxWfVar x.name }
    else
      out := out.push (bind (x.name.toString ++ " : " ++ (← semText b src x.type)))
  return (out, src)

/-- In a well-formed block, the well-formedness of a value of carrier `k` at
the graph index arguments `gIdx`, with the halves `s` and `g`. -/
private def wfAt (b : Block) (k : Nat) (gIdx : Array String) (s g : String) : String :=
  withParams b (wfName b.members[k]!) (gIdx ++ #[s, g])

/-- The well-formedness hypotheses of carrier `i`'s arity, one per index of
carrier type: `_ir_wf_x` and its type. -/
private def arityWf (b : Block) (i : Nat) : CommandElabM (Array (String × String)) := do
  let mut out := #[]
  let mut src : Array Source := #[]
  for x in b.members[i]!.indices do
    if let some (k, args) := x.member then
      let gIdx ← graphIdx b src k args
      out := out.push (idxWfVar x.name, wfAt b k gIdx (semVar x.name) x.name.toString)
      src := src.push { name := x.name, sem := semVar x.name, graph := x.name.toString, coh := idxWfVar x.name }
  return out

/-- The semantic halves of the arity of carrier `i`: what its `Sem` record is parameterised by. -/
private def semArity (b : Block) (i : Nat) : CommandElabM (Array String × Array Source) := do
  let mut out := #[]
  let mut src : Array Source := #[]
  for x in b.members[i]!.indices do
    if let some (k, args) := x.member then
      let sIdx ← semIdx b src k args
      out := out.push (par (semVar x.name ++ " : " ++ withParams b (semName b.members[k]!) sIdx))
      src := src.push { name := x.name, sem := semVar x.name, graph := x.name.toString }
    else
      out := out.push (par (x.name.toString ++ " : " ++ (← semText b src x.type)))
  return (out, src)

/-- The names the arity of carrier `i` binds, in the graph world / the semantic world. -/
private def graphIdxNames (b : Block) (i : Nat) : Array String :=
  b.members[i]!.indices.flatMap fun x =>
    if x.member.isSome then #[semVar x.name, x.name.toString] else #[x.name.toString]
private def semIdxNames (b : Block) (i : Nat) : Array String :=
  b.members[i]!.indices.map fun x => if x.member.isSome then semVar x.name else x.name.toString
/-- Every index of carrier `i` as written, proofs among them. -/
private def pubIndicesOf (b : Block) (i : Nat) : Array Index :=
  let m := b.members[i]!
  if m.pubIndices.size ≥ m.indices.size then m.pubIndices else m.indices
/-- The public index arguments of carrier `i`, at its own arity names. -/
private def pubIdxNames (b : Block) (i : Nat) : Array String :=
  (pubIndicesOf b i).map (·.name.toString)
/-- Public index terms, as the graph takes them: `x.1 x.2` for one of carrier
type, `x.1.1 x.1.2` in a well-formed block, none for a proof. -/
private def pubPairIdx (b : Block) (i : Nat) (args : Array String) : Array String :=
  ((pubIndicesOf b i).zip args).flatMap fun (x, a) =>
    if x.proof then #[]
    else if x.member.isSome then
      if b.wf then #[par a ++ ".1.1", par a ++ ".1.2"] else #[par a ++ ".1", par a ++ ".2"]
    else #[a]
/-- The well-formedness of the public index arguments `args` of carrier `i`:
`x.2` at each of carrier type; then the proofs among them, as they are. -/
private def pubIdxWf (b : Block) (i : Nat) (args : Array String) : Array String :=
  let is := (pubIndicesOf b i).zip args
  (is.filterMap fun (x, a) => if x.member.isSome && !x.proof then some (par a ++ ".2") else none) ++
    (is.filterMap fun (x, a) => if x.proof then some a else none)
/-- The public value of each index of carrier `i` out of its halves, at the
arity's names; a proof by its own name, which the motive binds. -/
private def repackIdx (b : Block) (i : Nat) : Array String :=
  (pubIndicesOf b i).map fun x =>
    if x.proof then "_ir_pf_" ++ x.name.toString
    else if x.member.isSome then
      if b.wf then "⟨⟨" ++ semVar x.name ++ ", " ++ x.name.toString ++ "⟩, " ++ idxWfVar x.name ++ "⟩"
      else "⟨" ++ semVar x.name ++ ", " ++ x.name.toString ++ "⟩"
    else x.name.toString
/-- The proofs among carrier `i`'s indices, bound at the graph's names: each
its own name and its type at the public values of the indices before it. -/
private def arityProofs (b : Block) (i : Nat) : CommandElabM (Array (String × String)) := do
  let is := pubIndicesOf b i
  let values := repackIdx b i
  let mut pairs : Array (Name × Syntax) := #[]
  let mut out := #[]
  for (x, v) in is.zip values do
    if x.proof then out := out.push ("_ir_pf_" ++ x.name.toString, ← text (subst x.type pairs))
    pairs := pairs.push (x.name, ← parseTerm v)
  return out
/-- What a motive of carrier `i` is under besides its graph indices: the
indices' well-formedness, then the proofs among them. -/
private def arityHyps (b : Block) (i : Nat) : CommandElabM (Array (String × String)) :=
  return (← arityWf b i) ++ (← arityProofs b i)
/-- The arity of carrier `i` as written, as binders. -/
private def pubArity (b : Block) (i : Nat) (implicit := false) : CommandElabM String := do
  let bs ← (pubIndicesOf b i).mapM fun x => do
    let d := x.name.toString ++ " : " ++ (← text x.type)
    return if implicit then "{" ++ d ++ "}" else par d
  return join bs
/-- `X params idx`. -/
private def typeAt (b : Block) (i : Nat) (idx : Array String) : String :=
  let m := b.members[i]!
  if b.params.isEmpty && idx.isEmpty then m.name.toString else withParams b ("@" ++ m.name.toString) idx

/-- The members in the order their constructors are declared: a nesting's copies
first, whose constructors name no other constructor and may be named by a written
member's -- `Good.nil : Good []` at the copy's `nil` -- and the rest as written. -/
private def ctorOrder (b : Block) : Array Nat :=
  let isCopy (k : Nat) : Bool :=
    match b.members[k]!.name with
    | .str _ s => s.startsWith "nested_"
    | _ => false
  -- a member after those its indices mention, whose constructors its own may be at
  let rest := (Array.range b.members.size).filter (!isCopy ·)
  let deps (k : Nat) : Array Nat :=
    rest.filter fun j => j != k && b.members[k]!.indices.any (mentions ·.type #[b.members[j]!.name])
  let sorted := Id.run do
    let mut out := #[]
    for _ in [:rest.size] do
      for k in rest do
        if !out.contains k && (deps k).all out.contains then out := out.push k
    -- what a cycle leaves, as written
    return out ++ rest.filter (!out.contains ·)
  (Array.range b.members.size).filter isCopy ++ sorted

/-- Members and decoders in an order every arity and signature can be declared in. -/
private def declarationOrder (b : Block) : CommandElabM (Array (Sum Nat Nat)) := do
  let n := b.members.size
  let names := b.members.map (·.name) ++ b.decoders.map (·.name)
  let node (x : Name) : Option Nat := names.findIdx? (· == x)
  let mentioned (ss : Array Syntax) : Array Nat := Id.run do
    let mut out := #[]
    for j in [:names.size] do
      if ss.any (mentions · #[names[j]!]) then out := out.push j
    return out
  let mut deps : Array (Array Nat) := #[]
  for m in b.members do deps := deps.push (mentioned (m.indices.map (·.type)))
  for d in b.decoders do
    deps := deps.push ((mentioned (d.idx.map (·.type) ++ #[d.majorType, d.result])).push d.target)
  let mut order := #[]
  let mut done : Array Bool := Array.replicate names.size false
  for _ in [:names.size] do
    for j in [:names.size] do
      if !done[j]! && deps[j]!.all (fun k => k == j || done[k]!) then
        done := done.set! j true
        order := order.push (if j < n then Sum.inl j else Sum.inr (j - n))
  unless order.size == names.size do
    throwError "The arities and decoder signatures of this block depend on one another in a cycle; \
      a carrier's arity may name an earlier carrier or decoder only"
  let _ := node
  return order

/-! ## Emitting -/

private def emitSemantics (b : Block) (order : Array (Sum Nat Nat)) : CommandElabM Unit := do
  let ps ← paramsDecl b
  for o in order do
    let .inl i := o | continue
    let m := b.members[i]!
    if m.prop then continue
    let (arity, src) ← semArity b i
    let mut fields := #[]
    for j in [:b.decoders.size] do
      let d := b.decoders[j]!
      if d.target == i then
        -- the decoder's own index names stand for the arity's
        let pairs := (d.idx.zip m.indices).map fun (x, y) => (x.name, mkIdent y.name)
        let result := subst d.result pairs
        fields := fields.push ("  " ++ outField j ++ " : " ++ (← semText b (src.push { name := d.major, sem := "", graph := "" }) result))
    if fields.isEmpty then fields := #["  _unit : PUnit.{" ++ b.graphLevel m ++ "+1}"]
    emit ("structure " ++ semName m ++ " " ++ ps ++ " " ++ join arity ++ " : Type (" ++ b.graphLevel m ++ ") where\n" ++ String.intercalate "\n" fields.toList)

/-- The fields of a constructor as the graph constructor takes them, and what
the well-formedness constructor adds. -/
private structure GraphFields where
  /-- The graph constructor's binders: a field of carrier type as its two halves. -/
  fields : Array String := #[]
  /-- Their names. -/
  names : Array String := #[]
  /-- Per field of carrier type, `_ir_wf_f` and its type: the well-formedness of the graph half. -/
  wf : Array (String × String) := #[]
  /-- Per proof of a `Prop` member, the field and its type at the graph halves. -/
  props : Array (String × String) := #[]
  src : Array Source := #[]

/-- The fields of `c` as the graph constructor takes them -- a proof of a
`Prop` member left out, it being the well-formedness constructor's -- and the
sources they bind. -/
private def graphFields (b : Block) (c : Ctor) : CommandElabM GraphFields := do
  let mut g : GraphFields := {}
  for f in c.fields do
    if let some (k, args) := f.target then
      let dom ← f.domain.mapM fun x => do return { x with type := ← semantic b g.src x.type }
      let gIdx ← graphIdx b g.src k args
      if b.members[k]!.prop then
        g := { g with props := g.props.push (f.name.toString, ← forallS dom (withParams b (wfName b.members[k]!) gIdx)) }
        continue
      let sIdx ← semIdx b g.src k args
      let sem := applyDomain (semVar f.name) dom
      g := { g with
        fields := g.fields.push (par (semVar f.name ++ " : " ++ (← forallS dom (withParams b (semName b.members[k]!) sIdx))))
          |>.push (par (f.name.toString ++ " : " ++ (← forallS dom (withParams b (graphName b.members[k]!) (gIdx ++ #[sem])))))
        names := g.names.push (semVar f.name) |>.push f.name.toString
        wf := g.wf.push (wfVar f.name, ← forallS dom (wfAt b k gIdx sem (applyDomain f.name.toString dom)))
        src := g.src.push { name := f.name, sem := semVar f.name, graph := f.name.toString, coh := wfVar f.name } }
    else
      g := { g with fields := g.fields.push (par (f.name.toString ++ " : " ++ (← semText b g.src f.type))), names := g.names.push f.name.toString }
  return g

private def emitGraph (b : Block) : CommandElabM Unit := do
  let ps ← paramsDecl b
  let mut ds := #[]
  for i in dataMembers b do
    let m := b.members[i]!
    let (arity, _) ← graphArity b i
    let mut cs := #[]
    for ci in [:m.ctors.size] do
      let c := m.ctors[ci]!
      let g ← graphFields b c
      let idx ← graphIdx b g.src i c.result
      let (sem, _, _) ← ctorPair b g.src #[] #[] #[] #[] #[] i ci
      cs := cs.push ("  | " ++ c.name.toString ++ " " ++ join g.fields ++ " : " ++ withParams b (graphName m) (idx ++ #[sem]))
    let arity := if arity.isEmpty then "" else String.intercalate " → " arity.toList ++ " → "
    ds := ds.push ("inductive " ++ graphName m ++ " " ++ ps ++ " : " ++ arity ++ withParams b (semName m) (semIdxNames b i) ++ " → Type (" ++ b.graphLevel m ++ ") where\n" ++ String.intercalate "\n" cs.toList)
  -- the block is induction-inductive whenever the written one was; keep the joint recursor
  emit ("set_option mumi.separate false in\nset_option inductive.autoPromoteIndices false in\nmutual\n" ++ String.intercalate "\n" ds.toList ++ "\nend")

/-- For each data member, the data members whose motives its graph's recursor
takes, read off the recursor's type. -/
private def graphRecMembers (b : Block) : CommandElabM (Array (Array Nat)) := do
  let ns ← getCurrNamespace
  let graphs := b.members.map fun m => ns ++ (graphName m).toName
  let mut out := #[]
  for i in [:b.members.size] do
    if b.members[i]!.prop then
      out := out.push #[]
      continue
    let recName := graphs[i]! ++ `rec
    let some info := (← getEnv).find? recName
      | throwError "IR frontend: the graph recursor `{recName}` was not declared"
    let members ← liftTermElabM <| Meta.forallTelescope info.type fun xs _ => do
      let mut ms := #[]
      for x in xs do
        -- a motive: binders ending in a sort, the last of them the major premise
        let k? ← Meta.forallTelescope (← Meta.inferType x) fun ys body => do
          unless body.isSort do return none
          let some y := ys.back? | return none
          return (← Meta.inferType y).getAppFn.constName?.bind fun n => graphs.findIdx? (· == n)
        if let some k := k? then ms := ms.push k
      return ms
    out := out.push members
  return out

/-- The well-formedness predicates: one `Prop` family per member over the
graphs, in one `mutual` of Lean's own.  A data member's says of a node that its
fields are well formed and carries the proofs the constructor was written with;
a `Prop` member's is the member itself, its fields of carrier type each
followed by their well-formedness. -/
private def emitWf (b : Block) : CommandElabM Unit := do
  let ps ← paramsDecl b
  let mut ds := #[]
  for i in dataMembers b ++ propMembers b do
    let m := b.members[i]!
    let (arity, _) ← graphArity b i
    let mut cs := #[]
    for ci in [:m.ctors.size] do
      let c := m.ctors[ci]!
      let g ← graphFields b c
      let idx ← graphIdx b g.src i c.result
      let binders := g.fields ++ (g.wf ++ g.props).map fun (n, t) => par (n ++ " : " ++ t)
      let concl := if m.prop then withParams b (wfName m) idx
        else withParams b (wfName m) (idx ++ #["_", app (graphName m ++ "." ++ c.name.toString) g.names])
      cs := cs.push ("  | " ++ c.name.toString ++ " " ++ join binders ++ " : " ++ concl)
    let arity := if arity.isEmpty then "" else String.intercalate " → " arity.toList ++ " → "
    let self := if m.prop then "" else
      "(_ir_s : " ++ withParams b (semName m) (semIdxNames b i) ++ ") → (_ir_a : " ++ withParams b (graphName m) (graphIdxNames b i ++ #["_ir_s"]) ++ ") → "
    ds := ds.push ("inductive " ++ wfName m ++ " " ++ ps ++ " : " ++ arity ++ self ++ "Prop where\n" ++ String.intercalate "\n" cs.toList)
  emit ("set_option inductive.autoPromoteIndices false in\nmutual\n" ++ String.intercalate "\n" ds.toList ++ "\nend")

/-- The conjunction of what constructor `ci` of `i`'s well-formedness carries, over the graph fields. -/
private def wfConj (b : Block) (i ci : Nat) : CommandElabM (GraphFields × String) := do
  let g ← graphFields b b.members[i]!.ctors[ci]!
  return (g, (g.wf ++ g.props).foldr (fun (_, t) acc => par (t ++ " ∧ " ++ acc)) "True")

/-- The inversion of a data member's well-formedness: `_ir_X_Inv`, by
recursion on the node -- the graph's recursor, which every graph has whoever
declared it, at `Prop` and with its hypotheses unused -- is the conjunction of
what the constructor's well-formedness carries, and `_ir_X_invert` proves it,
by cases on the well-formedness at that motive. -/
private def emitInv (b : Block) : CommandElabM Unit := do
  let ps ← paramsDecl b
  for i in dataMembers b do
    let m := b.members[i]!
    let scope := scope b i
    let (arity, _) ← graphArity b i
    let (implicitArity, _) ← graphArity b i (implicit := true)
    let gIdx := graphIdxNames b i
    let semTy := withParams b (semName m) (semIdxNames b i)
    let selfTy := withParams b (graphName m) (gIdx ++ #["_ir_s"])
    let mut rargs := pArgs b
    for k in scope do rargs := rargs.push (untypedLambda (graphIdxNames b k ++ #["_", "_"]) "Prop")
    for k in scope do
      for ck in [:b.members[k]!.ctors.size] do
        let (g, conj) ← wfConj b k ck
        let ihs := (b.members[k]!.ctors[ck]!.fields.filter fun f => (scopedTarget b scope f).isSome).map fun _ => "_"
        rargs := rargs.push (untypedLambda (g.names ++ ihs) conj)
    let mut inverts := #[]
    for ci in [:m.ctors.size] do
      let (g, conj) ← wfConj b i ci
      let parts := g.wf ++ g.props
      let witness := parts.foldr (fun (n, _) acc => "⟨" ++ n ++ ", " ++ acc ++ "⟩") "trivial"
      inverts := inverts.push (untypedLambda (g.names ++ parts.map (·.1)) (par (witness ++ " : " ++ conj)))
    let arityArrows := if arity.isEmpty then "" else String.intercalate " → " arity.toList ++ " → "
    emit ("def " ++ invName m ++ " " ++ ps ++ " : " ++ arityArrows ++ "(_ir_s : " ++ semTy ++ ") → " ++ selfTy ++ " → Prop := " ++
      untypedLambda (gIdx ++ #["_ir_s", "_ir_a"]) (app ("@" ++ graphName m ++ ".rec") (rargs ++ gIdx ++ #["_ir_s", "_ir_a"])))
    emit ("theorem " ++ invertName m ++ " " ++ ps ++ " " ++ join implicitArity ++ " {_ir_s : " ++ semTy ++ "} {_ir_a : " ++ selfTy ++ "} (_ir_w : " ++ wfAt b i gIdx "_ir_s" "_ir_a" ++ ") : " ++ withParams b (invName m) (gIdx ++ #["_ir_s", "_ir_a"]) ++ " := " ++
      app ("@" ++ wfName m ++ ".casesOn") (pArgs b ++ #[untypedLambda (gIdx ++ #["_ir_s", "_ir_a", "_"]) (withParams b (invName m) (gIdx ++ #["_ir_s", "_ir_a"]))] ++ gIdx ++ #["_ir_s", "_ir_a", "_ir_w"] ++ inverts))

private def emitPublic (b : Block) (order : Array (Sum Nat Nat)) : CommandElabM Unit := do
  -- the carriers with no indices are structures, those in one universe declared together
  let mut groups : Array (String × Array String) := #[]
  for i in [:b.members.size] do
    let m := b.members[i]!
    if m.prop || !m.pubIndices.isEmpty then continue
    let lvl := b.graphLevel m
    let fields := if b.wf then
        "val : Mumi.IR.Graph.Carrier " ++ withParams b (graphName m) #[] ++
          "\n  property : " ++ withParams b (wfName m) #["val.1", "val.2"]
      else
        "fst : " ++ withParams b (semName m) #[] ++ "\n  snd : " ++ withParams b (graphName m) #["fst"]
    let d := "structure " ++ m.name.toString ++ "._sub " ++ (← paramsDecl b) ++ " : Type (" ++ lvl ++ ") where\n  " ++ fields
    groups := match groups.findIdx? (·.1 == lvl) with
      | some g => groups.modify g fun (l, ds) => (l, ds.push d)
      | none => groups.push (lvl, #[d])
  for (_, ds) in groups do emitCarrierStructures ds
  let carrierAs (i : Nat) (value : String) : CommandElabM Unit := do
    let m := b.members[i]!
    let ty := " : Type (" ++ b.graphLevel m ++ ")"
    if m.pubIndices.isEmpty then
      emit (m.doc ++ "def " ++ m.name.toString ++ " " ++ (← carrierParamsDecl b) ++ ty ++ " := " ++ withAnonParams b (m.name.toString ++ "._sub") #[])
    else
      emit (m.doc ++ "def " ++ m.name.toString ++ " " ++ (← carrierParamsDecl b) ++ " " ++ (← pubArity b i) ++ ty ++ " := " ++ value)
  for o in order do
    match o with
    | .inl i =>
      let m := b.members[i]!
      let ppi := pubPairIdx b i (pubIdxNames b i)
      if m.prop then
        emit (m.doc ++ "@[reducible] def " ++ m.name.toString ++ " " ++ (← carrierParamsDecl b) ++ " " ++ (← pubArity b i) ++ " : Prop := " ++ withAnonParams b (wfName m) ppi)
      else if b.wf then
        carrierAs i ("{ _ir_a : Mumi.IR.Graph.Carrier " ++ withAnonParams b (graphName m) ppi ++ " // " ++ withAnonParams b (wfName m) (ppi ++ #["_ir_a.1", "_ir_a.2"]) ++ " }")
      else
        carrierAs i ("Mumi.IR.Graph.Carrier " ++ withAnonParams b (graphName m) ppi)
    | .inr j =>
      let d := b.decoders[j]!
      let idx ← d.idx.mapM fieldDecl
      let node := if b.wf then "_ir_self.1.1." else "_ir_self.1."
      emit (d.doc ++ "@[reducible] def " ++ d.name.toString ++ " " ++ (← decParamsDecl d) ++ " " ++ join idx ++ " : " ++ (← decoderTail d) ++ " := fun _ir_self => " ++ node ++ outField j)
  -- a proposition's constructors after the data's, whose constructors they may name
  for i in ctorOrder b do
    let m := b.members[i]!
    for ci in [:m.ctors.size] do
      let c := m.ctors[ci]!
      let mut xs := #[]
      let mut wfs := #[]
      let mut props := #[]
      for f in c.fields do
        if (dataTarget b f).isSome then
          let v := par (applyDomain f.name.toString f.domain)
          if b.wf then
            xs := xs.push (← lambda f.domain (v ++ ".1.1")) |>.push (← lambda f.domain (v ++ ".1.2"))
            wfs := wfs.push (← lambda f.domain (v ++ ".2"))
          else
            xs := xs.push (← lambda f.domain (v ++ ".1")) |>.push (← lambda f.domain (v ++ ".2"))
        else if isProofTarget b f.target then props := props.push f.name.toString
        else xs := xs.push f.name.toString
      let attrs := if c.fields.isEmpty then "@[reducible, match_pattern] " else "@[reducible] "
      let fields ← c.fields.mapM fun f => fieldDecl { name := f.name, type := f.type, info := f.info }
      let _ := fields
      let result ← c.pubResult.mapM text
      let head := m.name.toString ++ "." ++ c.name.toString ++ " " ++ (← pubParamsDecl b) ++ " " ++ join fields ++ " : " ++ typeAt b i result
      let wfApp := app (wfName m ++ "." ++ c.name.toString) (xs ++ wfs ++ props)
      -- the node's semantics as its decoders' equations say, by the public
      -- decoders: what unfolding one at the constructor shows
      let mut outs := #[]
      for j in [:b.decoders.size] do
        let d := b.decoders[j]!
        if d.target == i then outs := outs.push (outField j ++ " := " ++ (← text d.clauses[ci]!))
      let sem := if outs.isEmpty then "_" else "{ " ++ ", ".intercalate outs.toList ++ " }"
      if m.prop then
        emit (c.doc ++ "theorem " ++ head ++ " := " ++ wfApp)
      else if b.wf then
        emit (c.doc ++ attrs ++ "def " ++ head ++ " := ⟨⟨" ++ sem ++ ", " ++ app (graphName m ++ "." ++ c.name.toString) xs ++ "⟩, " ++ wfApp ++ "⟩")
      else
        emit (c.doc ++ attrs ++ "def " ++ head ++ " := ⟨" ++ sem ++ ", " ++ app (graphName m ++ "." ++ c.name.toString) xs ++ "⟩")

/-! ## Recursors -/

private def minor (b : Block) (i ci : Nat) := minorVar i ci b.members[i]!.ctors[ci]!.name
/-- The motive of data member `i`: `motive_k` for the `k`th data member, as the
recursion lists them, or `motive` alone. -/
private def motive (b : Block) (i : Nat) :=
  let ds := scope b i
  motiveFor (ds.size == 1) ((ds.findIdx? (· == i)).getD i)
private def motiveArgs (b : Block) (scope : Array Nat := dataMembers b) := scope.map (motive b)
private def minorArgs (b : Block) (scope : Array Nat := dataMembers b) :=
  scope.flatMap fun i => (Array.range b.members[i]!.ctors.size).map (minor b i)
private def motiveType (b : Block) (i : Nat) : CommandElabM String := do
  let arity ← pubArity b i
  -- the major named `t`, as Lean names a motive's
  let self := "(t : " ++ typeAt b i (pubIdxNames b i) ++ ")"
  return "∀ " ++ arity ++ " " ++ self ++ ", Sort _ir_elim"
private def motiveDecls (b : Block) (scope : Array Nat := dataMembers b) : CommandElabM String := do
  return join (← scope.mapM fun i => do return "{" ++ motive b i ++ " : " ++ (← motiveType b i) ++ "}")
/-- `@X.c params xs`: every field, the implicit ones included. -/
private def ctorApp (b : Block) (i ci : Nat) (xs : Array String) :=
  withParams b ("@" ++ b.members[i]!.name.toString ++ "." ++ b.members[i]!.ctors[ci]!.name.toString) xs
private def fieldNames (c : Ctor) := c.fields.map (·.name.toString)
/-- The fields of `c` as a lambda given for a minor premise binds them: an
implicit one in braces, as the minor premise binds it. -/
private def fieldBinders (c : Ctor) := c.fields.map fun f => if f.implicit then "{" ++ f.name.toString ++ "}" else f.name.toString

/-- The fields of `c` as the public constructor binds them: an implicit one implicit.  In lower mode a pair or an anonymous constructor in a field's
type cast where it stands at a decoder's value (`mumi_cast%`, over `lowerCasts`). -/
private def ctorDecl (c : Ctor) : CommandElabM String := do
  let names ← lowerCasts.get
  return join (← c.fields.mapM fun f => do
    let ty ← if names.isEmpty then pure f.type else castAnonymous names f.type
    fieldDecl { name := f.name, type := ty, info := f.info })

/-- An index of a constructor's conclusion as written; in lower mode cast as `ctorDecl`'s fields are. -/
private def resultText (s : Syntax) : CommandElabM String := do
  let names ← lowerCasts.get
  text (← if names.isEmpty then pure s else castAnonymous names s)

/-- The fields of `c`, all explicit; in lower mode cast as `ctorDecl`'s are. -/
private def fieldsDecl (c : Ctor) : CommandElabM String := do
  let names ← lowerCasts.get
  return join (← c.fields.mapM fun f => do
    let ty ← if names.isEmpty then pure f.type else castAnonymous names f.type
    fieldDecl { name := f.name, type := ty })
private def applyTo (f : String) (xs : Array String) := if xs.isEmpty then f else app f xs

/-- `motive_j idx (f dom)` for the recursive field `f`. -/
private def ihType (b : Block) (f : Field) (name : Option String := none) : CommandElabM String := do
  let some (j, args) := f.target | unreachable!
  let args := if f.pubArgs.size ≥ args.size then f.pubArgs else args
  let args ← args.mapM fun a => do text (← castIfLower a)
  forallS f.domain (app (name.getD (motive b j)) (args ++ #[applyDomain f.name.toString f.domain]))

private def minorDecls (b : Block) (induction : Bool) (scope : Array Nat := dataMembers b) : CommandElabM String := do
  let mut out := #[]
  for i in scope do
    for ci in [:b.members[i]!.ctors.size] do
      let c := b.members[i]!.ctors[ci]!
      let mut ihs := #[]
      if induction then
        for f in c.fields do
          if (scopedTarget b scope f).isSome then
            ihs := ihs.push (par (ihVar f.name ++ " : " ++ (← ihType b f)))
      let result ← c.pubResult.mapM resultText
      let concl := app (motive b i) (result ++ #[ctorApp b i ci (fieldNames c)])
      let decls ← ctorDecl c
      let ty := if c.fields.isEmpty then concl else "∀ " ++ decls ++ " " ++ join ihs ++ ", " ++ concl
      out := out.push (par (minor b i ci ++ " : " ++ ty))
  return join out

/-- The graph motive standing for the public `motive_i`: in a well-formed
block, under the well-formedness of the indices and of the node. -/
private def graphMotive (b : Block) (i : Nat) : CommandElabM String := do
  let value := app (motive b i) (repackIdx b i ++ #[if b.wf then "⟨⟨_ir_s, _ir_g⟩, _ir_w⟩" else "⟨_ir_s, _ir_g⟩"])
  let body ← if b.wf then do
      let hyps := (← arityHyps b i).map (fun (n, t) => par (n ++ " : " ++ t)) |>.push
        (par ("_ir_w : " ++ wfAt b i (graphIdxNames b i) "_ir_s" "_ir_g"))
      pure ("∀ " ++ join hyps ++ ", " ++ value)
    else pure value
  return untypedLambda (graphIdxNames b i ++ #["_ir_s", "_ir_g"]) body

/-- The `j`th conjunct of an inversion. -/
private def conjunct (inv : String) (j : Nat) : String :=
  par inv ++ String.join (List.replicate j ".2") ++ ".1"
/-- Where field `f` of `c` sits among the conjuncts: the fields of carrier type first, then the proofs. -/
private def conjunctIdx (b : Block) (c : Ctor) (f : Field) : Nat := Id.run do
  let data := c.fields.filter fun g => (dataTarget b g).isSome
  if let some j := data.findIdx? (·.name == f.name) then return j
  let props := c.fields.filter fun g => isProofTarget b g.target
  return data.size + ((props.findIdx? (·.name == f.name)).getD 0)

/-- The graph minor premise standing for the public one: the split fields
repacked, and in a well-formed block each with its well-formedness read off
the node's inversion, the proof fields too; a hypothesis is passed on at the
well-formedness of the field's indices and its own. -/
private def recImplName (m : Member) := m.name.toString ++ "._ir_recImpl"

/-- The graph minor premise standing for the public one: the split fields
repacked, and in a well-formed block each with its well-formedness read off
the node's inversion, the proof fields too; a hypothesis is passed on at the
well-formedness of the field's indices and its own.  For the compiled
companion (`impl`), a `casesOn` minor: no hypotheses are taken, and each is a
recursive call on the repacked field. -/
private def graphMinor (b : Block) (i ci : Nat) (minorName : String) (ihs : Bool) (scope : Array Nat) (impl := false) :
    CommandElabM String := do
  let c := b.members[i]!.ctors[ci]!
  let inv := withParams b (invertName b.members[i]!) #["_ir_w"]
  -- a proof field is no binder here: where an index term names one, it is the inversion's conjunct
  let propPairs ← (c.fields.filter fun f => isProofTarget b f.target).mapM fun f => do
    return (f.name, ← parseTerm (conjunct inv (conjunctIdx b c f)))
  let mut binders := #[]
  let mut images := #[]
  let mut ihNames := #[]
  let mut ihImages := #[]
  let mut src : Array Source := #[]
  -- each earlier field's public value, for a proof index term to be read at
  let mut pubPairs := propPairs
  for f in c.fields do
    if let some (k, args) := dataTarget b f then
      binders := binders.push (semVar f.name) |>.push f.name.toString
      let dom ← f.domain.mapM fun x => do return { x with type := ← semantic b src x.type }
      let w := if b.wf then conjunct inv (conjunctIdx b c f) else ""
      let halves := "⟨" ++ applyDomain (semVar f.name) dom ++ ", " ++ applyDomain f.name.toString dom ++ "⟩"
      let image := if b.wf then "⟨" ++ halves ++ ", " ++ applyDomain w dom ++ "⟩" else halves
      images := images.push (← lambda dom image)
      if scope.contains k then
        if impl then
          let recArgs := pArgs b ++ motiveArgs b scope ++ minorArgs b scope ++ (pubIndicesOf b k).map (fun _ => "_")
          ihImages := ihImages.push (← lambda dom (app ("@" ++ recImplName b.members[k]!) (recArgs.push image)))
        else
          ihNames := ihNames.push (ihVar f.name)
          if b.wf then
            let mut ws := #[]
            for (x, t) in b.members[k]!.indices.zip args do
              if let some (j, _) := x.member then ws := ws.push (← pair b src (some j) (subst t propPairs)).2.2
            -- a proof index of the field's type: the term written there, a proof field's conjunct
            for (x, t) in (pubIndicesOf b k).zip f.pubArgs do
              if x.proof then ws := ws.push (← qualifyText b (x.member.map (·.1)) (subst t pubPairs))
            ihImages := ihImages.push (← lambda dom (app (applyDomain (ihVar f.name) dom) (ws.push (applyDomain w dom))))
          else ihImages := ihImages.push (ihVar f.name)
      src := src.push { name := f.name, sem := semVar f.name, graph := f.name.toString, coh := w }
      if dom.isEmpty then pubPairs := pubPairs.push (f.name, ← parseTerm image)
    else if isProofTarget b f.target then
      images := images.push (conjunct inv (conjunctIdx b c f))
    else
      binders := binders.push f.name.toString
      images := images.push f.name.toString
  let idxWf ← arityHyps b i
  let tail := if b.wf then (idxWf.map (·.1)).push "_ir_w" else #[]
  return untypedLambda (binders ++ ihNames ++ tail) (app ("@" ++ minorName) (images ++ (if ihs then ihImages else #[])))

/-- `X.rec` is the graph's recursor at repacked motives and minor premises --
a kernel recursor application when Lean declared the graph block, which the
code generator does not compile -- so it is published beside a compiled
companion written out of the graph's `casesOn` and recursive calls, one
`mutual` of `unsafe` definitions per joint recursion, and wired up with
`implemented_by`; where the companion cannot be written, `X.rec` is
`noncomputable`.  Where the graph's kernel recursors have proven compiled copies
(`Mumi.CompileRecursors`), `X.rec` compiles over those, and no companion is written. -/
private def emitRec (b : Block) : CommandElabM Unit := do
  let ps ← pubParamsDecl b
  let mut done : Array (Array Nat) := #[]
  for i in dataMembers b do
    let scope := scope b i
    if done.contains scope then continue
    done := done.push scope
    let common := ps ++ " " ++ (← motiveDecls b scope) ++ " " ++ (← minorDecls b true scope)
    -- the companions, one per member of the joint recursion, out of the
    -- graph's `casesOn` (major first) or `casesD` (major last), whichever it has
    let ns ← getCurrNamespace
    -- where the graph's recursors run by proven copies (`Mumi.CompileRecursors`),
    -- `X.rec` compiles as it stands, and no companion is wanted
    let proven ← liftTermElabM <| scope.allM fun k => Mumi.runsProven (ns ++ (graphName b.members[k]!).toName ++ `rec)
    let mut impls := #[]
    let mut able := !proven
    for k in scope do
      let m := b.members[k]!
      let idx := pubIdxNames b k
      let major := if b.wf then #["_ir_self.1.1", "_ir_self.1.2"] else #["_ir_self.1", "_ir_self.2"]
      let extra := if b.wf then pubIdxWf b k idx ++ #["_ir_self.2"] else #[]
      let mut minors := #[]
      for ck in [:m.ctors.size] do
        minors := minors.push (← graphMinor b k ck (minor b k ck) true scope (impl := true))
      let cases ← if (← getEnv).contains (ns ++ (graphName m).toName ++ `casesOn) then
          pure (app ("@" ++ graphName m ++ ".casesOn") (pArgs b ++ #[← graphMotive b k] ++ pubPairIdx b k idx ++ major ++ minors ++ extra))
        else if (← getEnv).contains (ns ++ (graphName m).toName ++ `casesD) then
          pure (app ("@" ++ graphName m ++ ".casesD") (pArgs b ++ #[← graphMotive b k] ++ minors ++ pubPairIdx b k idx ++ major ++ extra))
        else
          able := false
          pure ""
      impls := impls.push ("unsafe def " ++ recImplName m ++ " " ++ common ++ " " ++ (← pubArity b k (implicit := true)) ++ " (_ir_self : " ++ typeAt b k idx ++ ") : " ++ app (motive b k) (idx ++ #["_ir_self"]) ++ " := " ++ cases)
    let saved ← get
    let compiled ← if proven then pure true else if !able then pure false else try
        emit ("mutual\n" ++ String.intercalate "\n" impls.toList ++ "\nend")
        pure true
      catch e =>
        set saved
        trace[Mumi.ir] "no compiled companion for the recursors of {scope.map (b.members[·]!.name)}, which are noncomputable:\n{e.toMessageData}"
        pure false
    let mut gargs := pArgs b
    for k in scope do gargs := gargs.push (← graphMotive b k)
    for k in scope do
      for ck in [:b.members[k]!.ctors.size] do
        gargs := gargs.push (← graphMinor b k ck (minor b k ck) true scope)
    for k in scope do
      let m := b.members[k]!
      let idx := pubIdxNames b k
      let self := if b.wf then #["_ir_self.1.1", "_ir_self.1.2"] ++ pubIdxWf b k idx ++ #["_ir_self.2"] else #["_ir_self.1", "_ir_self.2"]
      let rest := elimName b m "rec" ++ " " ++ common ++ " " ++ (← pubArity b k (implicit := true)) ++ " (_ir_self : " ++ typeAt b k idx ++ ") : " ++ app (motive b k) (idx ++ #["_ir_self"]) ++ " := " ++ app ("@" ++ graphName m ++ ".rec") (gargs ++ pubPairIdx b k idx ++ self)
      let attrs := if compiled && !proven then "@[implemented_by " ++ recImplName m ++ ", elab_as_elim] " else "@[elab_as_elim] "
      emitDef attrs rest

/-- The minor premise of a `Prop` member's recursor at constructor `ci`: the
constructor's name, which nothing else of the member's takes. -/
private def propMinor (b : Block) (i ci : Nat) : String := minorVar i ci b.members[i]!.ctors[ci]!.name
/-- The motive of `Prop` member `j`: `motive` when it is the only one. -/
private def propMotive (b : Block) (j : Nat) : String :=
  let ps := propMembers b
  motiveFor (ps.size == 1) ((ps.findIdx? (· == j)).getD j)

/-- The number of binders the well-formedness recursor's minor premise at a
data member's constructor takes: the graph fields, the well-formedness and
proof fields, and a hypothesis at each of the latter. -/
private def wfMinorArity (b : Block) (c : Ctor) : Nat :=
  c.fields.foldl (fun n f => n + (if (dataTarget b f).isSome then 4 else if isProofTarget b f.target then 2 else 1)) 0

/-- A `Prop` member's minor premise at constructor `ci` as the public
recursor binds it: the fields, a hypothesis at each proof field when `ihs`,
and the motive `conclName` at the constructor. -/
private def propMinorPub (b : Block) (j ci : Nat) (ihs : Bool) (conclName : String) : CommandElabM String := do
  let c := b.members[j]!.ctors[ci]!
  let mut hyps := #[]
  if ihs then
    for f in c.fields do
      if let some (k, _) := f.target then
        if b.members[k]!.prop then hyps := hyps.push (par (ihVar f.name ++ " : " ++ (← ihType b f (some (propMotive b k)))))
  let result ← c.pubResult.mapM resultText
  let concl := app conclName (result ++ #[ctorApp b j ci (fieldNames c)])
  let decls ← ctorDecl c
  let ty := if c.fields.isEmpty then concl else "∀ " ++ decls ++ " " ++ join hyps ++ ", " ++ concl
  return par (propMinor b j ci ++ " : " ++ ty)

/-- A `Prop` member's minor premise, public and as the well-formedness
recursor takes it: at `rec` with a hypothesis at each proof of a `Prop`
member, with `conclName` the motive the public one concludes at. -/
private def propMinorPair (b : Block) (j ci : Nat) (ihs : Bool) (conclName : String) : CommandElabM (String × String) := do
  let m := b.members[j]!
  let c := m.ctors[ci]!
  let pub ← propMinorPub b j ci ihs conclName
  -- the graph minor's binders: the graph fields, the well-formedness of each
  -- field of carrier type, the proof fields, a hypothesis at each of the
  -- latter two, and the well-formedness of the arity
  let mut binders := #[]
  let mut images := #[]
  let mut wfs := #[]
  let mut props := #[]
  let mut ihBinders := #[]
  let mut ihImages := #[]
  let mut src : Array Source := #[]
  -- each earlier data field's public value, for a proof index term to be read at
  let mut pubPairs : Array (Name × Syntax) := #[]
  for f in c.fields do
    if (dataTarget b f).isSome then
      binders := binders.push (semVar f.name) |>.push f.name.toString
      let dom ← f.domain.mapM fun x => do return { x with type := ← semantic b src x.type }
      images := images.push (← lambda dom ("⟨⟨" ++ applyDomain (semVar f.name) dom ++ ", " ++ applyDomain f.name.toString dom ++ "⟩, " ++ applyDomain (wfVar f.name) dom ++ "⟩"))
      if dom.isEmpty then pubPairs := pubPairs.push (f.name, ← parseTerm images.back!)
      wfs := wfs.push (wfVar f.name)
      src := src.push { name := f.name, sem := semVar f.name, graph := f.name.toString, coh := wfVar f.name }
    else if let some (k, args) := f.target then
      props := props.push f.name.toString
      images := images.push f.name.toString
      if ihs then
        ihBinders := ihBinders.push (ihVar f.name)
        let dom ← f.domain.mapM fun x => do return { x with type := ← semantic b src x.type }
        let mut ws := #[]
        for (x, t) in b.members[k]!.indices.zip args do
          if let some (jj, _) := x.member then ws := ws.push (← pair b src (some jj) t).2.2
        -- then the proofs among its indices, as written there
        for (x, t) in (pubIndicesOf b k).zip f.pubArgs do
          if x.proof then ws := ws.push (← qualifyText b (x.member.map (·.1)) (subst t pubPairs))
        ihImages := ihImages.push (← lambda dom (applyTo (applyDomain (ihVar f.name) dom) ws))
    else
      binders := binders.push f.name.toString
      images := images.push f.name.toString
  let wfIhs := if ihs then wfs.map fun _ => "_" else #[]
  let tail := (← arityHyps b j).map (·.1)
  let g := untypedLambda (binders ++ wfs ++ props ++ wfIhs ++ ihBinders ++ tail) (app ("@" ++ propMinor b j ci) (images ++ (if ihs then ihImages else #[])))
  return (pub, g)

/-- The `Prop` members' recursors and `casesOn`, from the well-formedness
block's: `rec` joint over the `Prop` members, with a hypothesis at each proof
of one, the data members' predicates at `True`; `casesOn` with one motive. -/
private def emitPropRec (b : Block) : CommandElabM Unit := do
  -- the recursors into `Prop` under a name of their own where large ones are public
  let bn : Block := b.forProp
  let ps ← pubParamsDecl b
  let props := propMembers b
  let mut motives := #[]
  for j in props do
    motives := motives.push ("{" ++ propMotive b j ++ " : ∀ " ++ (← pubArity b j) ++ " (_ir_self : " ++ typeAt b j (pubIdxNames b j) ++ "), Prop}")
  let mut gargs := pArgs b
  for k in dataMembers b ++ props do
    if b.members[k]!.prop then
      let hyps := (← arityHyps b k).map fun (n, t) => par (n ++ " : " ++ t)
      let value := app (propMotive b k) (repackIdx b k ++ #["_ir_h"])
      gargs := gargs.push (untypedLambda (graphIdxNames b k ++ #["_ir_h"]) (if hyps.isEmpty then value else "∀ " ++ join hyps ++ ", " ++ value))
    else
      gargs := gargs.push (untypedLambda (graphIdxNames b k ++ #["_ir_s", "_ir_a", "_ir_w"]) "True")
  let mut minors := #[]
  for k in dataMembers b ++ props do
    for ck in [:b.members[k]!.ctors.size] do
      if b.members[k]!.prop then
        let (pub, g) ← propMinorPair b k ck true (propMotive b k)
        minors := minors.push pub
        gargs := gargs.push g
      else
        gargs := gargs.push (untypedLambda ((Array.range (wfMinorArity b b.members[k]!.ctors[ck]!)).map fun _ => "_") "trivial")
  for j in props do
    let m := b.members[j]!
    let idx := pubIdxNames b j
    let attrs := if props.size == 1 then "@[elab_as_elim, induction_eliminator] " else "@[elab_as_elim] "
    emit (elimAttrs bn attrs ++ "theorem " ++ elimName bn m "rec" ++ " " ++ ps ++ " " ++ join motives ++ " " ++ join minors ++ " " ++ (← pubArity b j (implicit := true)) ++ " (_ir_self : " ++ typeAt b j idx ++ ") : " ++ app (propMotive b j) (idx ++ #["_ir_self"]) ++ " := " ++ app ("@" ++ wfName m ++ ".rec") (gargs ++ pubPairIdx b j idx ++ #["_ir_self"] ++ pubIdxWf b j idx))
    -- `casesOn`: the member's own constructors, no hypotheses
    let mot := "{motive : ∀ " ++ (← pubArity b j) ++ " (_ir_self : " ++ typeAt b j idx ++ "), Prop}"
    let hyps := (← arityHyps b j).map fun (n, t) => par (n ++ " : " ++ t)
    let value := app "motive" (repackIdx b j ++ #["_ir_h"])
    let gmotive := untypedLambda (graphIdxNames b j ++ #["_ir_h"]) (if hyps.isEmpty then value else "∀ " ++ join hyps ++ ", " ++ value)
    let mut cminors := #[]
    let mut cgminors := #[]
    for ci in [:m.ctors.size] do
      let (pub, g) ← propMinorPair b j ci false "motive"
      cminors := cminors.push pub
      cgminors := cgminors.push g
    emit (elimAttrs bn "@[elab_as_elim, cases_eliminator] " ++ "theorem " ++ elimName bn m "casesOn" ++ " " ++ ps ++ " " ++ mot ++ " " ++ join cminors ++ " " ++ (← pubArity b j (implicit := true)) ++ " (_ir_self : " ++ typeAt b j idx ++ ") : " ++ app "motive" (idx ++ #["_ir_self"]) ++ " := " ++ app ("@" ++ wfName m ++ ".casesOn") (pArgs b ++ #[gmotive] ++ pubPairIdx b j idx ++ #["_ir_self"] ++ cgminors ++ pubIdxWf b j idx))

/-- The motive of member `k` in the induction over everything. -/
private def allMotive (k : Nat) : String := "_ir_all_" ++ toString k

/-- A minor premise of the induction over everything as it is bound: the fields, a
hypothesis at each field of the block, and the motive at the constructor. -/
private def allMinorPub (b : Block) (j ci : Nat) : CommandElabM String := do
  let c := b.members[j]!.ctors[ci]!
  let mut hyps := #[]
  for f in c.fields do
    if let some (k, _) := f.target then
      hyps := hyps.push (par (ihVar f.name ++ " : " ++ (← ihType b f (some (allMotive k)))))
  let result ← c.pubResult.mapM resultText
  let concl := app (allMotive j) (result ++ #[ctorApp b j ci (fieldNames c)])
  let decls ← ctorDecl c
  let ty := if c.fields.isEmpty then concl else "∀ " ++ decls ++ " " ++ join hyps ++ ", " ++ concl
  return par (propMinor b j ci ++ " : " ++ ty)

/-- A minor premise of the induction over everything as the well-formedness
recursor takes it: as `propMinorPair`, but with the hypotheses at the fields of
carrier type kept, and at a data member's constructor as well as a `Prop`
member's. -/
private def allMinorWf (b : Block) (j ci : Nat) : CommandElabM String := do
  let c := b.members[j]!.ctors[ci]!
  let mut binders := #[]
  let mut images := #[]
  let mut wfs := #[]
  let mut props := #[]
  let mut wfIhs := #[]
  let mut ihBinders := #[]
  let mut ihImages := #[]
  let mut src : Array Source := #[]
  let mut pubPairs : Array (Name × Syntax) := #[]
  for f in c.fields do
    -- the hypothesis there, under the well-formedness of the field's indices
    let hypAt (k : Nat) (args : Array Syntax) (name : String) : CommandElabM String := do
      let dom ← f.domain.mapM fun x => do return { x with type := ← semantic b src x.type }
      let mut ws := #[]
      for (x, t) in b.members[k]!.indices.zip args do
        if let some (jj, _) := x.member then ws := ws.push (← pair b src (some jj) t).2.2
      for (x, t) in (pubIndicesOf b k).zip f.pubArgs do
        if x.proof then ws := ws.push (← qualifyText b (x.member.map (·.1)) (subst t pubPairs))
      lambda dom (applyTo (applyDomain name dom) ws)
    if let some (k, args) := dataTarget b f then
      let dom ← f.domain.mapM fun x => do return { x with type := ← semantic b src x.type }
      ihImages := ihImages.push (← hypAt k args ("_ir_ihw_" ++ f.name.toString))
      binders := binders.push (semVar f.name) |>.push f.name.toString
      images := images.push (← lambda dom ("⟨⟨" ++ applyDomain (semVar f.name) dom ++ ", " ++ applyDomain f.name.toString dom ++ "⟩, " ++ applyDomain (wfVar f.name) dom ++ "⟩"))
      if dom.isEmpty then pubPairs := pubPairs.push (f.name, ← parseTerm images.back!)
      wfs := wfs.push (wfVar f.name)
      wfIhs := wfIhs.push ("_ir_ihw_" ++ f.name.toString)
      src := src.push { name := f.name, sem := semVar f.name, graph := f.name.toString, coh := wfVar f.name }
    else if let some (k, args) := f.target then
      props := props.push f.name.toString
      images := images.push f.name.toString
      ihBinders := ihBinders.push (ihVar f.name)
      ihImages := ihImages.push (← hypAt k args (ihVar f.name))
    else
      binders := binders.push f.name.toString
      images := images.push f.name.toString
  let tail := (← arityHyps b j).map (·.1)
  return untypedLambda (binders ++ wfs ++ props ++ wfIhs ++ ihBinders ++ tail) (app ("@" ++ propMinor b j ci) (images ++ ihImages))

/-- The induction over everything, data and proofs, into `Prop`: the
well-formedness recursor, each member's predicate at its public motive.  It is
what `Mumi.Displayed` needs for a datum no index of its constructor names. -/
private def emitAllRec (b : Block) : CommandElabM Unit := do
  let ps ← pubParamsDecl b
  let members := Array.range b.members.size
  let wfOrder := dataMembers b ++ propMembers b
  let mut motives := #[]
  for k in members do
    motives := motives.push ("{" ++ allMotive k ++ " : ∀ " ++ (← pubArity b k) ++ " (_ir_self : " ++ typeAt b k (pubIdxNames b k) ++ "), Prop}")
  let mut gargs := pArgs b
  for k in wfOrder do
    let hyps := (← arityHyps b k).map fun (n, t) => par (n ++ " : " ++ t)
    let (binders, major) := if b.members[k]!.prop then (graphIdxNames b k ++ #["_ir_h"], "_ir_h")
      else (graphIdxNames b k ++ #["_ir_s", "_ir_a", "_ir_w"], "⟨⟨_ir_s, _ir_a⟩, _ir_w⟩")
    let value := app (allMotive k) (repackIdx b k ++ #[major])
    gargs := gargs.push (untypedLambda binders (if hyps.isEmpty then value else "∀ " ++ join hyps ++ ", " ++ value))
  for k in wfOrder do
    for ck in [:b.members[k]!.ctors.size] do
      gargs := gargs.push (← allMinorWf b k ck)
  let mut minors := #[]
  for k in members do
    for ck in [:b.members[k]!.ctors.size] do
      minors := minors.push (← allMinorPub b k ck)
  for k in members do
    let m := b.members[k]!
    let idx := pubIdxNames b k
    let major := if m.prop then #["_ir_self"] else #["_ir_self.1.1", "_ir_self.1.2", "_ir_self.2"]
    emit ("theorem " ++ elimName b m "recAll" ++ " " ++ ps ++ " " ++ join motives ++ " " ++ join minors ++ " " ++ (← pubArity b k (implicit := true)) ++ " (_ir_self : " ++ typeAt b k idx ++ ") : " ++ app (allMotive k) (idx ++ #["_ir_self"]) ++ " := " ++ app ("@" ++ wfName m ++ ".rec") (gargs ++ pubPairIdx b k idx ++ major ++ pubIdxWf b k idx))

/-! ### A decoder equation through a nested index

At the written universe the decode of a constructor nested inside another does
not reduce, so a decoder equation whose right-hand side reads a decoder at such
an index, `El Γ (.deep Γ A B C) = El (.ext (.ext Γ A) B) C`, is not
definitional: the left side transports the field's semantics to the index the
constructor recorded -- the semantic rules `_ir_X_c_pubsem` applied all the way
down -- and the right side to the public one, `_ir_Ctx_sem (.ext (.ext Γ A) B)`.
The two are equal by those rules, and that is the proof: the right side's
index is rewritten, one maximal nested semantics `s` at a time, to its normal
form `s'` by `Eq.rec` along `s = s'`, each transport's proof carried along, and
what that comes to is the left side by the kernel. -/

open Lean Meta in
/-- `p` against `e`, matched by shape: the metavariables of `p` assigned. -/
private partial def matchShape (p e : Expr) : MetaM Bool := do
  let p ← instantiateMVars p
  if p.isMVar then
    p.mvarId!.assign e
    return true
  if p == e then return true
  match p, e with
  | .app f a, .app g b => return (← matchShape f g) && (← matchShape a b)
  | .proj n i x, .proj n' i' y => return n == n' && i == i' && (← matchShape x y)
  | .mdata _ x, _ => matchShape x e
  | _, .mdata _ y => matchShape p y
  | .const n us, .const n' us' =>
    if n != n' || us.length != us'.length then return false
    for (u, u') in us.zip us' do
      unless ← isLevelDefEq u u' do return false
    return true
  | _, _ => return false

open Lean Meta in
/-- `t` rewritten by the first semantic rule whose left side it is. -/
private def rewriteSem (rules : Array Name) (t : Expr) : MetaM (Option Expr) := do
  let some h := t.getAppFn.constName? | return none
  for r in rules do
    let (_, _, ty) ← forallMetaTelescope (← inferType (← mkConstWithFreshMVarLevels r))
    let some (_, l, rr) := ty.eq? | continue
    unless l.getAppFn.constName? == some h && l.getAppNumArgs == t.getAppNumArgs do continue
    if ← matchShape l t then
      let rr ← instantiateMVars rr
      unless rr.hasExprMVar || rr.hasLevelMVar do return some rr
  return none

open Lean Meta in
/-- Every semantics of a constructor application rewritten by its rule, all the way down. -/
private def normSems (rules : Array Name) (e : Expr) : MetaM Expr :=
  transform e (post := fun t => do
    match ← rewriteSem rules t with
    | some r => return .visit r
    | none => return .done t)

open Lean Meta in
/-- `(_ir_Y_dec ps y.val)._ir_val` of a carrier without indices, folded back into `_ir_Y_sem ps y`. -/
private def foldSems (folds : Array (Name × Name)) (e : Expr) : MetaM Expr :=
  transform e (post := fun t => do
    let inner? : Option Expr := match t with
      | .proj _ 1 x => some x
      | _ =>
        match t.getAppFn with
        | .const n _ => if n.isStr && n.getString! == "_ir_val" && t.getAppNumArgs ≥ 1 then some t.appArg! else none
        | _ => none
    let some x := inner? | return .done t
    let .const dn us := x.getAppFn | return .done t
    let some (_, sn) := folds.find? (·.1 == dn) | return .done t
    let xs := x.getAppArgs
    if xs.isEmpty then return .done t
    let v := xs.back!
    unless v.isAppOfArity ``Subtype.val 3 do return .done t
    return .done (mkAppN (.const sn us) (xs.pop.push v.appArg!)))

open Lean Meta in
/-- The maximal closed semantics of a nested constructor application in `t`, in order. -/
private partial def nestedSems (rules heads : Array Name) (t : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
  if !t.hasLooseBVars then
    if let some h := t.getAppFn.constName? then
      if heads.contains h then
        if (← normSems rules t) != t then
          return if acc.contains t then acc else acc.push t
  match t with
  | .app f a => nestedSems rules heads a (← nestedSems rules heads f acc)
  | .lam _ d b _ => nestedSems rules heads b (← nestedSems rules heads d acc)
  | .forallE _ d b _ => nestedSems rules heads b (← nestedSems rules heads d acc)
  | .letE _ ty v b _ => nestedSems rules heads b (← nestedSems rules heads v (← nestedSems rules heads ty acc))
  | .mdata _ x => nestedSems rules heads x acc
  | .proj _ _ x => nestedSems rules heads x acc
  | _ => return acc

open Lean Meta in
/-- `swapSem` under the leading binders of `t`, whose types are the equation's type and stay. -/
private partial def swapUnder (swap : Expr → MetaM Expr) (t : Expr) : MetaM Expr := do
  match t with
  | .lam n d b bi => return .lam n d (← swapUnder swap b) bi
  | .mdata m x => return .mdata m (← swapUnder swap x)
  | _ => swap t

open Lean Meta in
/-- `t` with `s` put `y`, and each transport to an index mentioning `s` carried
along `e : s = y`. -/
private partial def swapSem (trs : Array Name) (s y e : Expr) (t : Expr) : MetaM Expr := do
  if t == s then return y
  if (t.find? (· == s)).isNone then return t
  let go := swapSem trs s y e
  match t with
  | .app .. =>
    let fn := t.getAppFn
    let args := t.getAppArgs
    if let some n := fn.constName? then
      if trs.contains n && args.size ≥ 4 then
        let k := args.size
        let i := args[k-4]!
        let j := args[k-3]!
        let h := args[k-2]!
        let v := args[k-1]!
        if (j.find? (· == s)).isSome && !j.hasLooseBVars && (i.find? (· == s)).isNone then
          let I ← inferType j
          let lI ← getLevel I
          let S ← inferType s
          let lS ← getLevel S
          let f ← withLocalDeclD `z S fun z => mkLambdaFVars #[z] (j.replace fun u => if u == s then some z else none)
          let j' := j.replace fun u => if u == s then some y else none
          let cg := mkAppN (.const ``congrArg [lS, lI]) #[S, I, s, y, f, e]
          let h' := mkAppN (.const ``Eq.trans [lI]) #[I, i, j, j', h, cg]
          let ps ← (args.extract 0 (k-4)).mapM go
          return mkAppN fn (ps ++ #[i, j', h', ← go v])
    return mkAppN (← go fn) (← args.mapM go)
  | .lam n d b bi => return .lam n (← go d) (← go b) bi
  | .forallE n d b bi => return .forallE n (← go d) (← go b) bi
  | .letE n ty v b nd => return .letE n (← go ty) (← go v) (← go b) nd
  | .mdata m x => return .mdata m (← go x)
  | .proj n i x => return .proj n i (← go x)
  | _ => return t

open Lean Meta Elab in
/-- A proof of the equation `ty` through its nested indices, as above. -/
private def proveThroughNested (rules unfold trs : Array Name) (folds : Array (Name × Name))
    (script : TSyntax ``Lean.Parser.Tactic.tacticSeq) (ty : Expr) : TermElabM Expr :=
  forallTelescope ty fun xs body => do
    let some (α, lhs, rhs) := body.eq? | throwError "not an equation"
    let lα ← getLevel α
    let rhs0 ← foldSems folds (← deltaExpand rhs (unfold.contains ·))
    let heads ← rules.filterMapM fun r => do
      let (_, _, ty) ← forallMetaTelescope (← inferType (← mkConstWithFreshMVarLevels r))
      return ty.eq?.bind fun (_, l, _) => l.getAppFn.constName?
    let ss ← nestedSems rules heads rhs0 #[]
    if ss.isEmpty then throwError "no nested index to rewrite"
    let mut cur := rhs0
    let mut chain : Option Expr := none
    for s in ss do
      let s' ← normSems rules s
      let S ← inferType s
      let lS ← getLevel S
      let e ← Lean.Elab.MultiuniverseInductive.proveBy (← mkEq s s') script
      let cur0 := cur
      let motive ← withLocalDeclD `y S fun y => do
        withLocalDeclD `e (← mkEq s y) fun ev => do
          let body ← swapUnder (swapSem trs s y ev) cur0
          mkLambdaFVars #[y, ev] (mkApp3 (.const ``Eq [lα]) α cur0 body)
      let next ← swapUnder (swapSem trs s s' e) cur
      let step := mkAppN (.const ``Eq.rec [.zero, lS]) #[S, s, motive, mkApp2 (.const ``Eq.refl [lα]) α cur, s', e]
      chain := some <| match chain with
        | none => step
        | some c => mkAppN (.const ``Eq.trans [lα]) #[α, rhs0, cur, next, c, step]
      cur := next
    let some c := chain | throwError "no nested index to rewrite"
    let back := mkApp4 (.const ``Eq.symm [lα]) α rhs0 cur c
    mkLambdaFVars xs (mkAppN (.const ``Eq.trans [lα]) #[α, lhs, cur, rhs, mkApp2 (.const ``Eq.refl [lα]) α lhs, back])

/-- What `proveThroughNested` reads of a block: the semantic rules, the
decoders and semantics to unfold, the transports, the semantics to fold. -/
private def nestedNames (b : Block) : CommandElabM (Array Name × Array Name × Array Name × Array (Name × Name)) := do
  let ns ← getCurrNamespace
  let env ← getEnv
  let full (s : String) : Name := ns ++ s.toName
  let mut rules := #[]
  let mut unfold := #[]
  let mut trs := #[]
  let mut folds := #[]
  for k in [:b.members.size] do
    let m := b.members[k]!
    if m.prop then continue
    for c in m.ctors do
      let r := full (aux m.name ("_" ++ c.name.toString ++ "_pubsem"))
      if env.contains r then rules := rules.push r
    if indexed b k then
      unfold := unfold.push (full (pubSemName m))
      trs := trs.push (full (trName m))
    else
      folds := folds.push (full (decName m), full (pubSemName m))
  for d in b.decoders do
    unfold := unfold.push (full d.name.toString)
  return (rules, unfold, trs, folds)

/-- Closing an equation, or `HEq`, between terms that agree but for transports and casts: argument by
argument, a transport or cast dropped under `HEq`, the indices by the rules `rules`. -/
private def heqScript (b : Block) (rules : Array String) : String :=
  let idx := b.members.toList.filter fun m => !m.prop && !m.indices.isEmpty
  let trs := idx.flatMap fun m => [trName m ++ "_heq_iff", trName m ++ "_heq_iff'", pubSemName m]
  let drop := "simp only [heq_self_iff_true, Mumi.IR.cast_heq_iff, Mumi.IR.heq_cast_iff" ++ String.join (trs.map (", " ++ ·)) ++ "]; done"
  let vals := idx.map fun m => "refine Mumi.IR.dcongrArg (fun (_ir_d : " ++ atParams b (dName m) ++ ") => _ir_d._ir_val) ?_"
  -- nothing here unfolds past reducible definitions but `congr`'s own steps: Meta's unifier is
  -- kept off the stage engine, where it does not come back within any budget
  "repeat' (first | with_reducible rfl | with_reducible exact HEq.rfl | (" ++ drop ++ ") | (apply eq_of_heq; " ++ drop ++
    ")" ++ String.join (vals.map (" | " ++ ·)) ++ " | (simp only [-eq_self, " ++ String.intercalate ", " rules.toList ++
    "]; done) | funext _ | refine Mumi.IR.pi_congr fun _ => ?_ | (apply eq_of_heq; congr 1) | congr 1)"

/-- An `HEq` between two terms that are one value under transports and casts, the outer ones
peeled a layer at a time on either side, by term: a goal stated over the encoding need not be
type-correct to `rw`'s check, which does not unfold a carrier. -/
private def peelScript (_b : Block) : String := "mumi_peel"

/-- `HEq` between a constructor's piece at its raw fields' semantics and at its public ones, at
member `m`: the pieces argument by argument, each the same but for transports and casts. -/
private def pieceScript (b : Block) (m : Member) : String :=
  -- a field's semantics against a decode transported elsewhere: the transports and casts dropped by `HEq`
  let trs := ((dataMembers b).filter (indexed b ·)).map fun i =>
    "exact HEq.trans (" ++ withParams b (trName b.members[i]! ++ "_heq") #["_", "_"] ++ ") (HEq.symm (" ++ withParams b (trName b.members[i]! ++ "_heq") #["_", "_"] ++ "))"
  let byTr := if trs.isEmpty then "" else
    "(apply eq_of_heq; (try simp only [Mumi.IR.cast_heq_iff, Mumi.IR.heq_cast_iff]); first | " ++
      String.intercalate " | " trs.toList ++ ") | "
  "refine Mumi.IR.dcongrArg (fun (_ir_d : " ++ atParams b (dName m) ++ ") => _ir_d._ir_val) ?_; (try congr 1) <;> " ++
    "(first | with_reducible rfl | " ++ byTr ++ "(apply eq_of_heq; " ++ peelScript b ++ ") | " ++ peelScript b ++ ")"

/-- A lower recursor's equation at a constructor: unfolded to the stage engine's recursion,
which takes its step by equation (`Mumi.IR.inductionW_roll`). -/
private def recScript (b : Block) (i : Nat) : String :=
  "unfold " ++ elimName b b.members[i]! "rec" ++ "; unfold " ++ indName b (groupOf b i) ++
    "; erw [Mumi.IR.inductionW_roll]; first | ir_kernel_rfl | rfl"

/-- An equation that is `rfl` where the encoding reduces.  One universe up it
is stated as a theorem and elaborated as any other.  At the universe the block
is written at, Meta's unifier is handed only the statement: the proof `Eq.refl`
goes straight to the kernel.  The two sides of such an equation are small as
shared graphs but astronomically large as trees -- a stage embeds the arguments
it bounds, a decode embeds the stage, an index embeds decodes, a transport
embeds indices, and so on down the block's dependency chain -- and the unifier
walks a bound variable's type without sharing (`getFunInfo`'s dependency scan)
once per variable it introduces, which takes a minute each for a block of any
depth; the kernel's definitional check is cached on the shared graph and takes
milliseconds.  An equation the kernel rejects -- a constructor whose conclusion
nests a constructor inside another -- is skipped and reported, rather than
failing the block. -/
private def emitEquation (b : Block) (name binders stmt : String) (nested := false) (via := "") (script := "") : CommandElabM Unit := do
  unless b.lower do
    return ← emit ("@[simp] theorem " ++ name ++ " " ++ binders ++ " : " ++ stmt ++ " := rfl")
  let text ← pinUniverses (if binders.trimAscii.toString.isEmpty then stmt else "∀ " ++ binders ++ ", " ++ stmt)
  unless mumi.ir.equations.get (← getOptions) do
    trace[Mumi.ir] "not tried, `mumi.ir.equations` is off:\n{name} : {text}"
    return
  trace[Mumi.ir] "kernel rfl: {name} : {text}"
  let stx ← match Parser.runParserCategory (← getEnv) `term text with
    | .ok t => pure t
    | .error e => throwError "IR frontend generated an invalid statement:\n{text}\n{e}"
  let declName := (← getCurrNamespace) ++ name.toName
  let levelNames := (← getScope).levelNames
  let saved ← get
  -- a later `set saved` takes back what was traced before it: the script's failure is kept here
  let mut scriptErr : MessageData := m!""
  try
    -- in lower mode no equation of a constructor is definitional: straight to its script
    if !script.isEmpty then throwError "not definitional in lower mode"
    withEnableInfoTree false <| liftTermElabM do
      let ty ← Term.elabType stx
      Term.synthesizeSyntheticMVarsNoPostponing
      let ty ← instantiateMVars ty
      let val ← Meta.forallTelescope ty fun xs body => do
        let some (_, lhs, _) := body.eq? | throwError "not an equation"
        Meta.mkLambdaFVars xs (← Meta.mkEqRefl lhs)
      let lps ← match sortDeclLevelParams levelNames [] (collectLevelParams {} ty).params with
        | .ok lps => pure lps
        | .error e => throwError e
      addDecl (.thmDecl { name := declName, levelParams := lps, type := ty, value := val })
    emit ("attribute [simp] " ++ declName.toString)
  catch e =>
    set saved
    -- since the kernel renovation (lean4#13851) a stage unfolds by equation: by `script`
    unless script.isEmpty do
      try
        let .ok tac := Parser.runParserCategory (← getEnv) `tactic ("(intros; " ++ script ++ ")") | throwError "bad script"
        withEnableInfoTree false <| liftTermElabM <| Term.withoutErrToSorry do
          let ty ← Term.elabType stx
          Term.synthesizeSyntheticMVarsNoPostponing
          let ty ← instantiateMVars ty
          if ty.hasSorry then throwError "the statement does not elaborate"
          let seq : TSyntax ``Lean.Parser.Tactic.tacticSeq ← `(Lean.Parser.Tactic.tacticSeq| $(⟨tac⟩):tactic)
          let val ← tryCatchRuntimeEx (do
              let val ← Term.elabTermEnsuringType (← `(by $seq)) ty
              Term.synthesizeSyntheticMVarsNoPostponing
              instantiateMVars val)
            fun ex => throwError "the script ran out: {ex.toMessageData}"
          if val.hasMVar || val.hasSorry then throwError "the script did not prove it"
          let lps ← match sortDeclLevelParams levelNames [] (collectLevelParams {} ty).params with
            | .ok lps => pure lps
            | .error e => throwError e
          addDecl (.thmDecl { name := declName, levelParams := lps, type := ty, value := val })
        emit ("attribute [simp] " ++ declName.toString)
        trace[Mumi.ir] "by its script: {name}"
        return
      catch e' =>
        set saved
        scriptErr := m!"not by its script either:\n{script}\n{e'.toMessageData}"
        trace[Mumi.ir] "{scriptErr}"
    -- an equation the block proved of the same terms, which `via` applies at the binders:
    -- the kernel sees that it states this one
    unless via.isEmpty do
      try
        let .ok vstx := Parser.runParserCategory (← getEnv) `term via | throwError "bad term"
        withEnableInfoTree false <| liftTermElabM do
          let ty ← Term.elabType stx
          Term.synthesizeSyntheticMVarsNoPostponing
          let ty ← instantiateMVars ty
          let val ← Meta.forallTelescope ty fun xs _ => do
            let v ← Term.elabTerm vstx none
            Term.synthesizeSyntheticMVarsNoPostponing
            Meta.mkLambdaFVars xs (← instantiateMVars v)
          let lps ← match sortDeclLevelParams levelNames [] (collectLevelParams {} ty).params with
            | .ok lps => pure lps
            | .error e => throwError e
          addDecl (.thmDecl { name := declName, levelParams := lps, type := ty, value := val })
        emit ("attribute [simp] " ++ declName.toString)
        trace[Mumi.ir] "through {via}: {name}"
        return
      catch e' =>
        set saved
        trace[Mumi.ir] "not through {via} either:
{e'.toMessageData}"
    -- a decoder read at a nested index: proved through the semantic rules
    if nested then
      let (rules, unfold, trs, folds) ← nestedNames b
      let script := "repeat' (first | with_reducible rfl | with_reducible exact HEq.rfl | simp only [-eq_self, " ++
        String.intercalate ", " (rules.toList.map toString) ++ "] | congr 1)"
      try
        let .ok tac := Parser.runParserCategory (← getEnv) `tactic script | throwError "bad script"
        withEnableInfoTree false <| liftTermElabM do
          let ty ← Term.elabType stx
          Term.synthesizeSyntheticMVarsNoPostponing
          let ty ← instantiateMVars ty
          let seq : TSyntax ``Lean.Parser.Tactic.tacticSeq ← `(Lean.Parser.Tactic.tacticSeq| $(⟨tac⟩):tactic)
          let val ← proveThroughNested rules unfold trs folds seq ty
          let lps ← match sortDeclLevelParams levelNames [] (collectLevelParams {} ty).params with
            | .ok lps => pure lps
            | .error e => throwError e
          addDecl (.thmDecl { name := declName, levelParams := lps, type := ty, value := val })
        emit ("attribute [simp] " ++ declName.toString)
        trace[Mumi.ir] "through the semantic rules: {name}"
        return
      catch e' =>
        set saved
        trace[Mumi.ir] "not definitional here, nor through the semantic rules, skipped:\n{name} : {text}\n{e.toMessageData}\n{scriptErr}\n{e'.toMessageData}"
        return
    trace[Mumi.ir] "not definitional here, skipped:\n{name} : {text}\n{e.toMessageData}
{scriptErr}"

private def emitEquations (b : Block) : CommandElabM Unit := do
  let ps ← paramsDecl b
  let (rules, _, _, _) ← nestedNames b
  let env ← getEnv
  let ns ← getCurrNamespace
  let decoderEqs := String.intercalate ", " <| b.decoders.toList.flatMap fun d =>
    b.members[d.target]!.ctors.toList.map fun c => d.name.toString ++ "_" ++ c.name.toString
  for j in [:b.decoders.size] do
    let d := b.decoders[j]!
    for ci in [:b.members[d.target]!.ctors.size] do
      let c := b.members[d.target]!.ctors[ci]!
      -- only this constructor's piece unfolded: the others are what the rules close an index by
      let piece := pieceName b.members[d.target]! c
      let hasPiece := !b.members[d.target]!.prop && env.contains (ns ++ piece.toName)
      let result ← c.pubResult.mapM resultText
      -- in lower mode a clause at an earlier decoder's value (`0 : El Γ (.nat Γ)`) is that only
      -- by the earlier decoder's rule: the whole of it cast as well as its pairs
      let clauseText ← if b.lower then
          pure (par ("mumi_cast% [" ++ decoderEqs ++ "] " ++ par (← text (← castAnonymous decoderEqs d.clauses[ci]!))))
        else pure (par (← text d.clauses[ci]!))
      emitEquation b (d.name.toString ++ "_" ++ c.name.toString) (ps ++ " " ++ (← fieldsDecl c)) (withParams b ("@" ++ d.name.toString) (result ++ #[ctorApp b d.target ci (fieldNames c)]) ++ " = " ++
        clauseText) (nested := true)
        -- a projection not reduced by `whnf`, which in lower mode sees through a decode the kernel does not
        (script := "simp" ++ (if b.lower then " -proj" else "") ++ " only [" ++ d.name.toString ++ ", " ++ String.intercalate ", " (rules.toList.map toString) ++ "] <;> first | ir_kernel_rfl | " ++
          -- where a decoder's value is typed by another's (`h : … → g l b → Type`), the semantics at
          -- the constructor rewritten everywhere at once, the decoders read as its projections
          "(dsimp -proj only [" ++ String.intercalate ", " (b.decoders.toList.map (·.name.toString)) ++ "]; mumi_gen [" ++ String.intercalate ", " (rules.toList.map toString) ++ "]; (repeat mumi_gen [" ++ String.intercalate ", " (rules.toList.map toString) ++ "]); first | ir_kernel_rfl | mumi_peel [" ++ String.intercalate ", " (rules.toList.map toString) ++ "]) | " ++
          -- where a piece's value is a field's, read out of a cast (`(cast ⋯ (_ir_Ty_sem _ C))._ir_out0`):
          -- the pieces unfolded, then the cast's index against the field's by the rules
          (if b.lower && hasPiece then "(dsimp only [" ++ piece ++ "]; mumi_idx [" ++ String.intercalate ", " (rules.toList.map toString) ++ "]) | " else "") ++
          "mumi_peel [" ++ String.intercalate ", " (rules.toList.map toString) ++ "] | (" ++
          heqScript b (rules.map toString) ++ ")")
  for i in dataMembers b do
    let scope := scope b i
    let common := ps ++ " " ++ (← motiveDecls b scope) ++ " " ++ (← minorDecls b true scope)
    let args := pArgs b ++ motiveArgs b scope ++ minorArgs b scope
    for ci in [:b.members[i]!.ctors.size] do
      let c := b.members[i]!.ctors[ci]!
      let mut ihs := #[]
      for f in c.fields do
        if let some (j, idx) := scopedTarget b scope f then
          -- an index at a decoder's value (`(c, y) : F (A.cons x c b y)`) cast, in lower mode
          let idx ← (if f.pubArgs.size ≥ idx.size then f.pubArgs else idx).mapM fun a => do text (← castIfLower a)
          ihs := ihs.push (← lambda f.domain (app ("@" ++ elimName b b.members[j]! "rec") (args ++ idx ++ #[applyDomain f.name.toString f.domain])))
      let result ← c.pubResult.mapM resultText
      emitEquation b (elimName b b.members[i]! "rec" ++ "_" ++ c.name.toString) (common ++ " " ++ (← fieldsDecl c)) (app ("@" ++ elimName b b.members[i]! "rec") (args ++ result ++ #[ctorApp b i ci (fieldNames c)]) ++ " = " ++ app ("@" ++ minor b i ci) (fieldNames c ++ ihs))
        (script := recScript b i)
    let m := b.members[i]!
    let idx := pubIdxNames b i
    emitDef "@[elab_as_elim] " (elimName b m "recOn" ++ " " ++ (← pubParamsDecl b) ++ " " ++ (← motiveDecls b scope) ++ " " ++ (← pubArity b i (implicit := true)) ++ " (_ir_self : " ++ typeAt b i idx ++ ") " ++ (← minorDecls b true scope) ++ " : " ++ app (motive b i) (idx ++ #["_ir_self"]) ++ " := " ++ app ("@" ++ elimName b m "rec") (args ++ idx ++ #["_ir_self"]))

/-- The minor premises of a one-motive eliminator for carrier `i`: with the
hypotheses at its own fields when `ihs`, none otherwise. -/
private def soloMinors (b : Block) (i : Nat) (ihs : Bool) : CommandElabM (Array String) := do
  let m := b.members[i]!
  let mut minors := #[]
  for ci in [:m.ctors.size] do
    let c := m.ctors[ci]!
    let mut hyps := #[]
    if ihs then
      for f in c.fields do
        if (dataTarget b f).any (·.1 == i) then
          hyps := hyps.push (par (ihVar f.name ++ " : " ++ (← ihType b f (some "motive"))))
    let result ← c.pubResult.mapM resultText
    let concl := app "motive" (result ++ #[ctorApp b i ci (fieldNames c)])
    let decls ← ctorDecl c
    let ty := if c.fields.isEmpty then concl else "∀ " ++ decls ++ " " ++ join hyps ++ ", " ++ concl
    minors := minors.push (par (minor b i ci ++ " : " ++ ty))
  return minors

/-- The recursor's arguments for a one-motive eliminator of carrier `i`: `motive`
there and `PUnit` everywhere else, with the minor premises to match. -/
private def soloArgs (b : Block) (i : Nat) (ihs : Bool) : Array String := Id.run do
  let scope := scope b i
  let mut args := pArgs b
  for k in scope do
    args := args.push (if k == i then "motive" else
      untypedLambda ((Array.range ((pubIndicesOf b k).size + 1)).map fun _ => "_") "PUnit")
  for k in scope do
    for ck in [:b.members[k]!.ctors.size] do
      let c := b.members[k]!.ctors[ck]!
      let recursive := c.fields.filter fun f => (scopedTarget b scope f).isSome
      if k == i then
        let own := recursive.filter fun f => (dataTarget b f).any (·.1 == i)
        let binders := fieldBinders c ++ recursive.map (ihVar ·.name)
        args := args.push (untypedLambda binders (app ("@" ++ minor b i ck) (fieldNames c ++ (if ihs then own.map (ihVar ·.name) else #[]))))
      else
        args := args.push (untypedLambda (c.fields.map (fun f => if f.implicit then "{_}" else "_") ++ recursive.map fun _ => "_") "PUnit.unit")
  return args

/-- `recD`, `casesOn` and `cases`: one motive, the others at `PUnit`.  `recD` is
what `induction` uses and `casesOn` what `cases` uses; the joint `rec` asks for
every motive and is for `induction … using`. -/
private def emitSolo (b : Block) : CommandElabM Unit := do
  let ps ← paramsDecl b
  let pubPs ← pubParamsDecl b
  for i in dataMembers b do
    let m := b.members[i]!
    let idx := pubIdxNames b i
    let mot := "{motive : " ++ (← motiveType b i) ++ "}"
    let arity ← pubArity b i (implicit := true)
    let self := "(_ir_self : " ++ typeAt b i idx ++ ")"
    let concl := app "motive" (idx ++ #["_ir_self"])
    let recD ← soloMinors b i true
    let recDRest := elimName b m "recD" ++ " " ++ pubPs ++ " " ++ mot ++ " " ++ arity ++ " " ++ self ++ " " ++ join recD ++ " : " ++ concl ++ " := " ++ app ("@" ++ elimName b m "rec") (soloArgs b i true ++ idx ++ #["_ir_self"])
    emitFirst #[elimAttrs b "@[elab_as_elim, induction_eliminator] " ++ "def " ++ recDRest,
      elimAttrs b "@[elab_as_elim, induction_eliminator] " ++ "noncomputable def " ++ recDRest,
      "@[elab_as_elim] def " ++ recDRest, "@[elab_as_elim] noncomputable def " ++ recDRest]
    let minors ← soloMinors b i false
    let minorNames := (Array.range m.ctors.size).map (minor b i)
    -- the motive named as the joint recursor names this member's
    let casesRest := renameMotive (motive b i) (elimName b m "casesOn" ++ " " ++ pubPs ++ " " ++ mot ++ " " ++ arity ++ " " ++ self ++ " " ++ join minors ++ " : " ++ concl ++ " := " ++ app ("@" ++ elimName b m "rec") (soloArgs b i false ++ idx ++ #["_ir_self"]))
    emitFirst #[elimAttrs b "@[elab_as_elim, cases_eliminator] " ++ "def " ++ casesRest,
      elimAttrs b "@[elab_as_elim, cases_eliminator] " ++ "noncomputable def " ++ casesRest,
      "@[elab_as_elim] def " ++ casesRest, "@[elab_as_elim] noncomputable def " ++ casesRest]
    emitDef "@[elab_as_elim] " (elimName b m "cases" ++ " " ++ pubPs ++ " " ++ mot ++ " " ++ join minors ++ " " ++ arity ++ " " ++ self ++ " : " ++ concl ++ " := " ++ app ("@" ++ elimName b m "casesOn") (pArgs b ++ #["motive"] ++ idx ++ #["_ir_self"] ++ minorNames))
    for ci in [:m.ctors.size] do
      let c := m.ctors[ci]!
      let result ← c.pubResult.mapM resultText
      emitEquation b (elimName b m "casesOn" ++ "_" ++ c.name.toString) (ps ++ " " ++ mot ++ " " ++ join minors ++ " " ++ (← fieldsDecl c)) (app ("@" ++ elimName b m "casesOn") (pArgs b ++ #["motive"] ++ result ++ #[ctorApp b i ci (fieldNames c)] ++ minorNames) ++ " = " ++ app ("@" ++ minor b i ci) (fieldNames c))
        (script := "first | (unfold " ++ elimName b m "casesOn" ++ "; rw [" ++ elimName b m "rec" ++ "_" ++ c.name.toString ++ "] <;> rfl) | (unfold " ++ elimName b m "casesOn" ++ "; " ++ recScript b i ++ ")")

/-! ## Lower mode: the carrier at `Type u`

Under `mumi.mahlo true` the carriers stay at the universe they were written at,
on the same stage engine and reflection axiom as the unindexed frontend
(`Mumi/IR/Mahlo.lean`).  A sort has to live in `Type u`, so a raw carrier
cannot be indexed by another carrier's semantics; every raw carrier is
unindexed, and each decoder output *records* the index semantics it is at:

```lean
structure _ir_Ty_I : Type (u+1) where            -- the semantic halves of the arity
  _ir_sem_Γ : _ir_Ctx_Sem
structure _ir_Ty_D : Type (u+1) where            -- what a raw `Ty` decodes to
  _ir_at : _ir_Ty_I
  _ir_val : _ir_Ty_Sem _ir_at._ir_sem_Γ
```

A recursive field of carrier type is followed in the description by a
*coherence* proof that its decode is at the semantics of the index it was
written at, and the field's semantics is transported along it (`_ir_Ty_tr`).
The certificates `_ir_X_Good` are indexed by the raw halves of the indices and
by the same coherence proofs, and the public carrier is the subtype.  A decoder
transports along the coherence its certificate yields, so at a constructor the
transport is along an equation whose sides are definitionally equal and
`Eq.rec` reduces: every decoder equation and iota rule is `rfl`.

The recursion is `Mumi.IR.inductionW` at a motive quantifying over the raw
indices and the certificate.  It recurses on a raw value's well-foundedness
along its actual children (`Mumi.IR.Wf`), which `_ir_X_wf` derives from the
certificate, a constructor's from its fields' -- so at a closed value it is
literal, and the recursion reduces all the way down, where recursing on the
stage's accessibility would stop one layer down at the reflection axiom's.
The step reads the constructor's arguments and the recursion's value at each
recursive field, the certificate's shape gives the node, the indices and the
sub-certificates as equations, and `_ir_X_cast` transports the minor premise
across all of them at once, which `Eq.rec` again reduces at a constructor.
The certificate is read by cases (`_ir_X_cert`) and the constructors and
well-foundedness proofs are `raw_def`s, so that no proof on the way is a
theorem, which `Meta` would not unfold.

Two things keep the reduction tractable.  Every semantic value a constructor
computes, and every level of a constructor's description, is its own named
definition, so `whnf` instantiates a small application instead of copying a
continuation; and every coherence is stated at the semantic *expression* of the
index it is about, never at the decode of a rolled raw term.

A `Prop` member is here what it is one universe up, a certificate: the raw
terms carry no proof of one, a data member's certificate constructor takes
each proof where it was written, as a proof of the `Prop` member's
certificate `_ir_P_Good` over the raw halves of its indices, which is in the
one `mutual` with the others, and the shape of a certificate yields the proofs
beside the fields' certificates.  `P.rec` is the certificates' joint recursor
at `True` for the data members, closed by tactic since it is a proof.

A sort lives in one `Type u`, so carriers in different universes are on
different stage engines: one per universe (`Block.groups`), in an order every
carrier's fields and indices of carrier type come before it, which their
universes guarantee.  To a later engine a carrier of an earlier one is a value
of a type already declared: a plain field of the description, boxed, with
the box of its coherence beside it when that carrier is indexed, its
semantics read off its decode; its certificate is demanded by the later
member's as a field's of the same engine is, so the public value is rebuilt
in the minor premises, but the recursion gives no hypothesis at it.  The
certificates of every member are one `mutual` after every engine, which is
what lets a `Prop` tie the universes together. -/

private def semAt (b : Block) (k : Nat) (idx : Array String) := withParams b (semName b.members[k]!) idx
private def rawAt (b : Block) (k : Nat) := atParams b (rawName b.members[k]!)
private def decAt (b : Block) (k : Nat) (a : String) := par (withParams b (decName b.members[k]!) #[a])
private def iAt (b : Block) (k : Nat) := atParams b (iName b.members[k]!)
private def trAt (b : Block) (k : Nat) (h v : String) := withParams b (trName b.members[k]!) #[h, v]
/-- Every command of this mode is emitted under a deeper recursion limit. -/
private def emitL (s : String) : CommandElabM Unit := emit ("set_option maxRecDepth 8000 in\n" ++ s)
private def emitDefL (attrs rest : String) : CommandElabM Unit :=
  emitFirst #["set_option maxRecDepth 8000 in\n" ++ attrs ++ "def " ++ rest,
    "set_option maxRecDepth 8000 in\n" ++ attrs ++ "noncomputable def " ++ rest]

private def packedType (b : Block) (g : Nat) (dom : Array Binder) : CommandElabM String := do
  let mut t := "PUnit.{1}"
  for x in dom.reverse do t := par (par (x.name.toString ++ " : " ++ (← text x.type)) ++ " ×' " ++ t)
  return "ULift.{" ++ glevel b g ++ "} " ++ par t
private def packedValue (dom : Array Binder) : String := Id.run do
  let mut t := "PUnit.unit"
  for x in dom.reverse do t := "⟨" ++ x.name.toString ++ ", " ++ t ++ "⟩"
  return "⟨" ++ t ++ "⟩"
private def unpacked (dom : Array Binder) (p : String) : Array String := Id.run do
  let mut t := p ++ ".down"
  let mut out := #[]
  -- a binder written implicit is passed by its name: what is applied binds it so
  for x in dom do
    out := out.push (if x.info == .default then t ++ ".1" else "(" ++ x.name.toString ++ " := " ++ t ++ ".1)")
    t := t ++ ".2"
  return out
private def tuple (tag : String) (values : Array String) : String := Id.run do
  let mut t := "PUnit.unit"
  for x in values.reverse do t := "⟨" ++ x ++ ", " ++ t ++ "⟩"
  return "⟨⟨" ++ tag ++ "⟩, " ++ t ++ "⟩"
/-- `.1`, `.2.1`, … into a right-nested conjunction. -/
private def conj (n : Nat) : String := String.join ((List.replicate n ".2")) ++ ".1"
/-- `⟨x₁, …, xₙ⟩ : _ir_X_I params`, as the `I` record of carrier `k`. -/
private def iMk (b : Block) (k : Nat) (xs : Array String) : String :=
  par ("⟨" ++ String.intercalate ", " xs.toList ++ "⟩ : " ++ iAt b k)
/-- The domain of a field with its binder types read in the world of `src`. -/
private def domIn (b : Block) (src : Array Source) (f : Field) : CommandElabM (Array Binder) :=
  f.domain.mapM fun x => do return { x with type := ← semantic b src x.type }

/-- The semantic value of index argument term `t` of carrier `j`, and for one of
carrier type the raw half and the coherence it comes with. -/
private def triple (b : Block) (src : Array Source) (j : Nat) (t : Syntax) : CommandElabM (String × String × String) :=
  pair b src (some j) t
/-- The arguments a certificate of carrier `k` takes at index arguments `args`:
the raw half, then the coherence when that carrier is indexed, for an index of
carrier type; the value for a plain one. -/
private def goodIdx (b : Block) (src : Array Source) (k : Nat) (args : Array Syntax) : CommandElabM (Array String) := do
  -- in lower mode a decode of a raw constructor is its piece by equation only: what is stated at
  -- the piece is cast to where a certificate is at the constructor (`mumi_cast%`)
  let rules := String.intercalate ", " <| (dataMembers b).toList.flatMap fun i =>
    let m := b.members[i]!
    m.ctors.toList.map fun c => if indexed b i then aux m.name ("_" ++ c.name.toString ++ "_at") else valLemma m c
  let cast (t : String) : String := if b.lower then par ("mumi_cast% [" ++ rules ++ "] " ++ par t) else t
  let mut out := #[]
  for (x, t) in b.members[k]!.indices.zip args do
    if let some (j, _) := x.member then
      let (_, r, c) ← triple b src j t
      out := out.push r
      if indexed b j then out := out.push (cast c)
    else out := out.push (cast (← semText b src t))
  return out

/-- The arity of carrier `k` in the raw world: the raw half of an index of
carrier type with, when that carrier is indexed, its coherence; and the sources
they bind, whose semantic halves are transported along those coherences. -/
private def rawArity (b : Block) (k : Nat) : CommandElabM (Array String × Array Source) := do
  let mut out := #[]
  let mut src : Array Source := #[]
  -- every index is bound under a name of its own, so that a field of the same
  -- name can be bound beside it
  let mut pairs : Array (Name × Syntax) := #[]
  for x in b.members[k]!.indices do
    let n := "_ir_idx_" ++ x.name.toString
    if let some (j, args) := x.member then
      let args := args.map (subst · pairs)
      out := out.push (par (n ++ " : " ++ rawAt b j))
      if indexed b j then
        let sIdx ← semIdx b src j args
        out := out.push (par (cohVar x.name ++ " : " ++ decAt b j n ++ "._ir_at = " ++ iMk b j sIdx))
        src := src.push { name := x.name, sem := par (trAt b j (cohVar x.name) (decAt b j n ++ "._ir_val")), graph := n, coh := cohVar x.name }
      else
        src := src.push { name := x.name, sem := par (decAt b j n ++ "._ir_val"), graph := n }
    else
      out := out.push (par (n ++ " : " ++ (← semText b src (subst x.type pairs))))
      pairs := pairs.push (x.name, mkIdent (Name.mkSimple n))
  return (out, src)
/-- The names `rawArity` binds, in order. -/
private def rawArityNames (b : Block) (k : Nat) : Array String :=
  b.members[k]!.indices.flatMap fun x =>
    let n := "_ir_idx_" ++ x.name.toString
    match x.member with
    | some (j, _) => if indexed b j then #[n, cohVar x.name] else #[n]
    | none => #[n]
/-- The `I` record of carrier `k` at the sources `rawArity` binds. -/
private def iOfArity (b : Block) (k : Nat) (src : Array Source) : String :=
  iMk b k (b.members[k]!.indices.map fun x =>
    if x.member.isSome then (src.find? (·.name == x.name)).map (·.sem) |>.getD x.name.toString
    else "_ir_idx_" ++ x.name.toString)

/-- The arity of carrier `k` at public values: per index of carrier type the
raw half `_ir_idx_x` and its certificate `_ir_hx_x`, each with its type, from
which the public value `⟨x, hx⟩` and the coherence are made, and a plain index
under a name of its own; the public index terms over those names; and the
certificate's index arguments over them. -/
private def pubTele (b : Block) (k : Nat) : CommandElabM (Array (String × String) × Array String × Array String) := do
  let mut comps : Array (String × String) := #[]
  let mut pub := #[]
  let mut good := #[]
  let mut pairs : Array (Name × Syntax) := #[]
  for x in pubIndicesOf b k do
    -- the raw index gets a name of its own, so that a field of the same name
    -- can be bound beside it
    let n := "_ir_idx_" ++ x.name.toString
    if x.proof then
      -- a proof: a component of its own, which the certificate does not take
      let n := "_ir_pf_" ++ x.name.toString
      comps := comps.push (n, ← text (subst x.type pairs))
      pub := pub.push n
      pairs := pairs.push (x.name, mkIdent (Name.mkSimple n))
    else if let some (j, args) := x.member then
      let hx := "_ir_hx_" ++ x.name.toString
      -- the certificate of `x` is at the public readings of its own indices
      let gargs ← goodIdxPub b j (args.map (subst · pairs))
      comps := comps.push (n, rawAt b j)
      comps := comps.push (hx, withParams b (goodName b.members[j]!) (gargs ++ #[n]))
      let p := par ("⟨" ++ n ++ ", " ++ hx ++ "⟩ : " ++ typeAt b j (← (args.map (subst · pairs)).mapM text))
      pub := pub.push p
      good := good.push n
      if indexed b j then good := good.push (par (withParams b (goodName b.members[j]! ++ ".coh") #[hx, "rfl"]))
      pairs := pairs.push (x.name, ← parseTerm p)
    else
      comps := comps.push (n, ← text (subst x.type pairs))
      pub := pub.push n
      good := good.push n
      pairs := pairs.push (x.name, mkIdent (Name.mkSimple n))
  return (comps, pub, good)
where
  /-- The certificate's index arguments at public terms: `.val`, the coherence
  from `.property`, or the plain value. -/
  goodIdxPub (b : Block) (j : Nat) (args : Array Syntax) : CommandElabM (Array String) := do
    let mut out := #[]
    for (y, t) in b.members[j]!.indices.zip args do
      if let some (i, _) := y.member then
        let t ← qualifyText b (some i) t
        out := out.push (par t ++ ".val")
        if indexed b i then out := out.push (par (withParams b (goodName b.members[i]! ++ ".coh") #[par t ++ ".property", "rfl"]))
      else out := out.push (← text t)
    return out

/-- The arity of carrier `k` as a motive sees it, packed into one `PSigma` of
`Type u` so that every carrier's arm of the motive lands in the same sort.
Returns the packed type, the names each component is read under with its
projection out of `_ir_p`, the public index terms and the certificate's index
arguments, both over those names. -/
private def motiveTele (b : Block) (k : Nat) : CommandElabM (String × Array (String × String) × Array String × Array String) := do
  let (comps, pub, good) ← pubTele b k
  -- the packed type, right-nested, with the components' names in scope for later ones
  let mut packed := "PUnit.{" ++ glevel b (groupOf b k) ++ "+1}"
  for (n, t) in comps.reverse do packed := par ("(" ++ n ++ " : " ++ t ++ ") ×' " ++ packed)
  let mut proj := #[]
  for i in [:comps.size] do
    proj := proj.push (comps[i]!.1, "_ir_p" ++ String.join (List.replicate i ".2") ++ ".1")
  return (packed, proj, pub, good)

/-- `s` with each packed component's name read as its projection. -/
private def atProj (proj : Array (String × String)) (s : String) : String := Id.run do
  let mut s := s
  -- longer names first, so that a name is never replaced inside another
  for (n, p) in proj.qsort (fun a b => a.1.length > b.1.length) do
    s := s.replace n p
  return s
/-- The packed components, as a value. -/
private def packTuple (xs : Array String) : String :=
  if xs.isEmpty then "PUnit.unit" else "⟨" ++ String.intercalate ", " (xs.toList ++ ["PUnit.unit"]) ++ "⟩"
/-- The `let`s that bind the packed components under their names. -/
private def projLets (proj : Array (String × String)) : String :=
  String.join (proj.toList.map fun (n, p) => "let " ++ n ++ " := " ++ p ++ "\n  ")

/-- The certificate's index arguments at public terms. -/
private def goodIdxPub (b : Block) (j : Nat) (args : Array Syntax) : CommandElabM (Array String) :=
  pubTele.goodIdxPub b j args

/-- The fields of `c` the raw term carries: every one but a proof of a `Prop`
member, which is the certificate's. -/
private def lowerFields (b : Block) (c : Ctor) : Array Field :=
  c.lowerOf.fields.filter fun f => !isProofTarget b f.target

/-! ### The description -/

/-! ### Constructors nested in index terms

At the written universe the decode of a constructor application nested inside
another does not reduce -- a node's field is decoded through the stage
engine's uniform accessibility proof, which is opaque -- so every raw index
term has to apply a constructor to fields only.  The lower view of a
constructor names each nested application by a hidden field: a raw field the
public constructor supplies with the application itself, and the certificate
pins to it rather than binding.  Both sides of every coherence then carry the
sub-node unreduced, and everything stays definitional. -/

mutual

/-- An index term of carrier `expect`: a constructor application has its
arguments of carrier type flattened, and when that named any, a conclusion's
(`conclusion`) becomes a hidden field itself; anything else stays. -/
private partial def flattenTop (b : Block) (expect : Option Nat) (conclusion : Bool) (dom : Array Binder) (t : Syntax) :
    StateT (Array Field) CommandElabM Syntax := do
  let (h, args) := unapp t
  let some (k, ci) := ctorRef? b expect h | return t
  let c := b.members[k]!.ctors[ci]!
  let np := if h.isOfKind ``Parser.Term.dotIdent then 0 else b.params.size
  unless args.size == np + c.fields.size do return t
  let before := (← get).size
  let mut out := args.extract 0 np
  for (f, a) in c.fields.zip (args.extract np args.size) do
    out := out.push (← match f.target with
      | some (j, _) => flattenArg b (some j) dom a
      | none => pure a)
  let texts ← (out.mapM text : CommandElabM (Array String))
  let t ← parseTerm (app (← text h) texts)
  if conclusion && (← get).size > before then hide b k c (out.extract np out.size) dom t (arg := false) else return t

/-- An argument of carrier `expect`: a constructor application becomes a hidden
field. -/
private partial def flattenArg (b : Block) (expect : Option Nat) (dom : Array Binder) (a : Syntax) :
    StateT (Array Field) CommandElabM Syntax := do
  if (ctorRef? b expect (unapp a).1).isNone then return a
  let t ← flattenTop b expect false dom a
  let (h, args) := unapp t
  let some (k, ci) := ctorRef? b expect h | return a
  let np := if h.isOfKind ``Parser.Term.dotIdent then 0 else b.params.size
  hide b k b.members[k]!.ctors[ci]! (args.extract np args.size) dom t (arg := true)

/-- A hidden field for the application `t` of constructor `c` of carrier `k`
to the field arguments `fargs`, at the indices `c`'s conclusion has there. -/
private partial def hide (b : Block) (k : Nat) (c : Ctor) (fargs : Array Syntax) (dom : Array Binder) (t : Syntax) (arg : Bool) :
    StateT (Array Field) CommandElabM Syntax := do
  let pairs := (c.fields.zip fargs).map fun (f, x) => (f.name, x)
  let idx ← ((b.members[k]!.indices.zip c.result).map fun (x, r) => (x.member.map (·.1), subst r pairs)).mapM
    fun (e, r) => flattenTop b e false dom r
  let name := Name.mkSimple ("_ir_sub_" ++ toString (← get).size)
  let idxTexts ← (idx.mapM text : CommandElabM (Array String))
  let type ← parseTerm (← forallS dom (typeAt b k idxTexts))
  modify (·.push { name, type, target := some (k, idx), domain := dom, value := some t, hiddenArg := arg })
  parseTerm (applyDomain name.toString dom)

end

/-- The lower view of `c`: each hidden field just before the field whose index
term names it, and those of the conclusion last. -/
private def flattenCtor (b : Block) (m : Member) (c : Ctor) : CommandElabM Ctor := do
  let mut hidden : Array Field := #[]
  let mut fields : Array Field := #[]
  for f in c.fields do
    if let some (j, args) := f.target then
      let before := hidden.size
      let expects := b.members[j]!.indices.map (·.member.map (·.1))
      let (args, hidden') ← ((args.zip expects).mapM fun (a, e) => flattenTop b e false f.domain a).run hidden
      hidden := hidden'
      fields := fields ++ hidden.extract before hidden.size
      fields := fields.push { f with target := some (j, args) }
    else fields := fields.push f
  let before := hidden.size
  let expects := m.indices.map (·.member.map (·.1))
  let (result, hidden') ← ((c.result.zip expects).mapM fun (r, e) => flattenTop b e true #[] r).run hidden
  hidden := hidden'
  fields := fields ++ hidden.extract before hidden.size
  if hidden.isEmpty then return c
  return { c with lower := some (fields, result) }

private def flattenLower (b : Block) : CommandElabM Block := do
  let members ← b.members.mapM fun m => do
    return { m with ctors := ← m.ctors.mapM (flattenCtor b m) }
  return { b with members }

/-- A hidden field as a source: the halves of its value at the sources so far. -/
private def hiddenSource (b : Block) (src : Array Source) (f : Field) : CommandElabM Source := do
  let some (j, _) := f.target | throwError "a hidden field is of carrier type"
  let some v := f.value | throwError "a hidden field has a value"
  let dom ← domIn b src f
  let (sem, graph, coh) ← pair b src (some j) v
  let sem ← lambda dom sem
  let graph ← lambda dom graph
  let coh ← if coh.isEmpty then pure "" else lambda dom coh
  return { name := f.name, sem, graph, coh }

/-- The sources the fields before `upto` of `c` bind in the description world,
and their binders: a recursive field is its (transported) semantics, a plain
one its value. -/
private def descSources (b : Block) (c : Ctor) (upto : Nat) : CommandElabM (Array Source × Array String) := do
  let mut src : Array Source := #[]
  let mut binders := #[]
  for f in (lowerFields b c).extract 0 upto do
    if f.hiddenArg then
      -- an argument's semantics is its value's: what is typed at it needs that
      src := src.push { ← hiddenSource b src f with graph := "", coh := "" }
      continue
    if let some (j, args) := f.target then
      let dom ← domIn b src f
      let sIdx ← semIdx b src j args
      binders := binders.push (par (semVar f.name ++ " : " ++ (← forallS dom (semAt b j sIdx))))
      src := src.push { name := f.name, sem := semVar f.name, graph := "", coh := "" }
    else
      binders := binders.push (par (f.name.toString ++ " : " ++ (← semText b src f.type)))
  return (src, binders)
private def descNames (b : Block) (c : Ctor) (upto : Nat) : Array String :=
  (((lowerFields b c).extract 0 upto).filter (!·.hiddenArg)).map fun f => if f.target.isSome then semVar f.name else f.name.toString

private def emitLowerSemantics (b : Block) (order : Array (Sum Nat Nat)) : CommandElabM Unit := do
  let ps ← paramsDecl b
  for o in order do
    let .inl k := o | continue
    let m := b.members[k]!
    if m.prop then continue
    let (arity, _) ← semArity b k
    emitL ("structure " ++ iName m ++ " " ++ ps ++ " : Type (" ++ m.level ++ "+1) where\n" ++
      String.intercalate "\n" (arity.toList.map ("  " ++ ·)))
    let at_ := semIdxNames b k |>.map ("_ir_at." ++ ·)
    emitL ("structure " ++ dName m ++ " " ++ ps ++ " : Type (" ++ m.level ++ "+1) where\n  _ir_at : " ++ iAt b k ++ "\n  _ir_val : " ++ semAt b k at_)
    if indexed b k then
      let atI := semIdxNames b k |>.map ("_ir_i." ++ ·)
      let atJ := semIdxNames b k |>.map ("_ir_j." ++ ·)
      emitL ("def " ++ trName m ++ " " ++ ps ++ " {_ir_i _ir_j : " ++ iAt b k ++ "} (_ir_h : _ir_i = _ir_j) (_ir_v : " ++ semAt b k atI ++ ") : " ++ semAt b k atJ ++ " := @Eq.rec " ++ par (iAt b k) ++ " _ir_i (fun _ir_j _ => " ++ semAt b k atJ ++ ") _ir_v _ir_j _ir_h")
      -- a decode's transport at an equal decode: a constructor's decode is its piece by equation
      emitL ("theorem " ++ trName m ++ "_heq " ++ ps ++ " {_ir_i _ir_j : " ++ iAt b k ++ "} (_ir_h : _ir_i = _ir_j) (_ir_v : " ++ semAt b k atI ++ ") : HEq " ++ par (withParams b (trName m) #["_ir_h", "_ir_v"]) ++ " _ir_v := by subst _ir_h; rfl")
      emitL ("theorem " ++ trName m ++ "_heq_iff " ++ ps ++ " {_ir_α : Sort _} {_ir_i _ir_j : " ++ iAt b k ++ "} (_ir_h : _ir_i = _ir_j) (_ir_v : " ++ semAt b k atI ++ ") (_ir_w : _ir_α) : HEq " ++ par (withParams b (trName m) #["_ir_h", "_ir_v"]) ++ " _ir_w ↔ HEq _ir_v _ir_w := by subst _ir_h; rfl")
      emitL ("theorem " ++ trName m ++ "_heq_iff' " ++ ps ++ " {_ir_α : Sort _} {_ir_i _ir_j : " ++ iAt b k ++ "} (_ir_h : _ir_i = _ir_j) (_ir_v : " ++ semAt b k atI ++ ") (_ir_w : _ir_α) : HEq _ir_w " ++ par (withParams b (trName m) #["_ir_h", "_ir_v"]) ++ " ↔ HEq _ir_w _ir_v := by subst _ir_h; rfl")
      emitL ("theorem " ++ trName m ++ "_dec " ++ ps ++ " {_ir_d _ir_d' : " ++ atParams b (dName m) ++ "} (_ir_e : _ir_d = _ir_d') {_ir_j : " ++ iAt b k ++ "} (_ir_h : _ir_d._ir_at = _ir_j) : " ++ withParams b (trName m) #["_ir_h", "_ir_d._ir_val"] ++ " = " ++ withParams b (trName m) #["(_ir_e ▸ _ir_h)", "_ir_d'._ir_val"] ++ " := by subst _ir_e; rfl")
  -- one semantic value per constructor; a copy's first, which another's index may name
  -- (`A.pair (b : B [A.nil])`)
  for k in (ctorOrder b).filter (!b.members[·]!.prop) do
    let m := b.members[k]!
    for ci in [:m.ctors.size] do
      let c := m.ctors[ci]!.lowerOf
      let (src, binders) ← descSources b c (lowerFields b c).size
      let sIdx ← semIdx b src k c.result
      let vals ← ctorVals b src k ci #[]
      emitL ("def " ++ pieceName m c ++ " " ++ ps ++ " " ++ join binders ++ " : " ++ atParams b (dName m) ++ " := ⟨" ++ iMk b k sIdx ++ ", " ++ app ("@" ++ semName m ++ ".mk") (pArgs b ++ sIdx ++ vals) ++ "⟩")

/-- Level `i` of the description of `X.c`: field `i` and what follows.  A
field of a carrier of another engine is a plain field -- a value of a type
already declared -- with, when that carrier is indexed, its coherence beside
it; what follows reads its semantics off its decode. -/
private def emitContinuations (b : Block) (g : Nat) : CommandElabM Unit := do
  let ps ← paramsDecl b
  let lvl := glevel b g
  for k in b.groups[g]! do
    let m := b.members[k]!
    for c in m.ctors do
      let c := c.lowerOf
      let fs := lowerFields b c
      for i in (List.range (fs.size + 1)).reverse do
        let (src, binders) ← descSources b c i
        let ty := "Mumi.IR.Desc " ++ atParams b (famName b g) ++ " " ++ sortValue b k
        let earlier := descNames b c i
        let body ←
          if i == fs.size then
            pure (".ret " ++ withParams b (pieceName m c) earlier)
          else
            let f := fs[i]!
            let next (x : String) :=
              if f.hiddenArg then withParams b (contName m c (i+1)) earlier
              else withParams b (contName m c (i+1)) (earlier ++ #[x])
            if let some (j, args) := f.target then
              let dom ← domIn b src f
              if foreign b k j then
                let box := boxVar f.name
                let value := applyDomain (box ++ ".down.1") dom
                let rawTy ← forallS dom (rawAt b j)
                if indexed b j then
                  let sIdx ← semIdx b src j args
                  let stmt ← forallS dom (decAt b j value ++ "._ir_at = " ++ iMk b j sIdx)
                  let sem ← lambda dom (trAt b j (applyDomain (cohboxVar f.name ++ ".down.1") dom) (decAt b j value ++ "._ir_val"))
                  pure (".sigma (ULift.{" ++ lvl ++ "} ((_ : " ++ rawTy ++ ") ×' PUnit.{1})) (fun " ++ box ++ " => .sigma (ULift.{" ++ lvl ++ "} ((_ : " ++ stmt ++ ") ×' PUnit.{1})) (fun " ++ cohboxVar f.name ++ " => " ++ next sem ++ "))")
                else
                  let sem ← lambda dom (decAt b j value ++ "._ir_val")
                  pure (".sigma (ULift.{" ++ lvl ++ "} ((_ : " ++ rawTy ++ ") ×' PUnit.{1})) (fun " ++ box ++ " => " ++ next sem ++ ")")
              else
                let packed ← packedType b g dom
                let value := app (valuesVar f.name) #[packedValue dom]
                if indexed b j then
                  let sIdx ← semIdx b src j args
                  -- the coherence, over the packed argument
                  let stmt := "∀ (_ir_p : " ++ packed ++ "), " ++ app (lambda' dom (par (app (valuesVar f.name) #["_ir_p"]) ++ "._ir_at = " ++ iMk b j sIdx)) (unpacked dom "_ir_p")
                  let sem ← lambda dom (trAt b j (par (cohVar f.name ++ ".down.1 " ++ packedValue dom)) (par value ++ "._ir_val"))
                  pure (".delta " ++ par packed ++ " (fun _ => " ++ sortValue b j ++ ") (fun " ++ valuesVar f.name ++ " => .sigma (ULift.{" ++ lvl ++ "} ((_ : " ++ stmt ++ ") ×' PUnit.{1})) (fun " ++ cohVar f.name ++ " => " ++ next sem ++ "))")
                else
                  let sem ← lambda dom (par value ++ "._ir_val")
                  pure (".delta " ++ par packed ++ " (fun _ => " ++ sortValue b j ++ ") (fun " ++ valuesVar f.name ++ " => " ++ next sem ++ ")")
            else
              pure (".sigma (ULift.{" ++ lvl ++ "} ((_ : " ++ (← semText b src f.type) ++ ") ×' PUnit.{1})) (fun " ++ boxVar f.name ++ " => " ++ next (boxVar f.name ++ ".down.1") ++ ")")
        emitL ("def " ++ contName m c i ++ " " ++ ps ++ " " ++ join binders ++ " : " ++ ty ++ " :=\n  " ++ body)
where
  /-- A lambda over the binders, or the body when there are none, applied by the caller. -/
  lambda' (bs : Array Binder) (body : String) : String :=
    if bs.isEmpty then body else par ("fun " ++ join (bs.map fun x =>
      if x.info == .default then x.name.toString else "{" ++ x.name.toString ++ "}") ++ " => " ++ body)

private def emitLowerSorts (b : Block) (g : Nat) : CommandElabM Unit := do
  let ps ← paramsDecl b
  let members := b.groups[g]!
  emitL ("inductive " ++ sortName b g ++ " where\n" ++ String.intercalate "\n" (members.toList.map fun i => "  | s" ++ toString i))
  for i in members do
    let m := b.members[i]!
    emitL ("inductive " ++ tagName m ++ " where\n" ++ String.intercalate "\n" (m.ctors.toList.map fun c => "  | " ++ c.name.toString))
  emitL ("def " ++ famName b g ++ " " ++ ps ++ " : ULift.{" ++ glevel b g ++ "} " ++ sortName b g ++ " → Type (" ++ glevel b g ++ "+1)\n" ++
    String.intercalate "\n" (members.toList.map fun i => "  | " ++ sortPat b i ++ " => " ++ atParams b (dName b.members[i]!)))

private def emitLowerSignature (b : Block) (g : Nat) : CommandElabM Unit := do
  let ps ← paramsDecl b
  let mut ss := #[]
  for k in b.groups[g]! do
    let m := b.members[k]!
    let cs := m.ctors.toList.map fun c => "    | ." ++ c.name.toString ++ " => " ++ atParams b (contName m c 0)
    ss := ss.push ("  | " ++ sortPat b k ++ " => .choose " ++ tagName m ++ " (fun\n" ++ String.intercalate "\n" cs ++ ")")
  emitL ("def " ++ sigName b g ++ " " ++ ps ++ " : Mumi.IR.Signature (ULift.{" ++ glevel b g ++ "} " ++ sortName b g ++ ") " ++ par (atParams b (famName b g)) ++ "\n" ++ String.intercalate "\n" ss.toList)
  for k in b.groups[g]! do
    let m := b.members[k]!
    emitDefL "" (rawName m ++ " " ++ ps ++ " : Type " ++ glevel b g ++ " := Mumi.IR.Raw " ++ sigAt b g ++ " " ++ sortValue b k)
    emitDefL "@[reducible] " (decName m ++ " " ++ ps ++ " (_ir_a : " ++ rawAt b k ++ ") : " ++ atParams b (dName m) ++ " := Mumi.IR.decode " ++ sigAt b g ++ " " ++ sortValue b k ++ " _ir_a")

/-! ### Raw constructors and certificates -/

/-- The kind of an argument of a certificate constructor. -/
private inductive GoodArg where
  /-- A raw field. -/
  | raw
  /-- The coherence of a raw field of an indexed carrier. -/
  | coh
  /-- The equation pinning a hidden conclusion field to its value. -/
  | eq
  /-- The certificate of a field of carrier type. -/
  | cert
  /-- A proof of a `Prop` member. -/
  | proof
  /-- A plain field. -/
  | plain
  deriving BEq, Inhabited

/-- The fields of `c` in the raw world: their binders, each under its name and
kind, the sources they bind, and the arguments the raw constructor is applied
to. -/
private structure RawFields where
  binders : Array String := #[]
  names : Array (String × GoodArg) := #[]
  src : Array Source := #[]
  rawArgs : Array String := #[]

private def RawFields.bind (r : RawFields) (n t : String) (k : GoodArg) : RawFields :=
  { r with binders := r.binders.push (par (n ++ " : " ++ t)), names := r.names.push (n, k) }
private def RawFields.arg (r : RawFields) (a : String) : RawFields := { r with rawArgs := r.rawArgs.push a }
private def RawFields.source (r : RawFields) (x : Source) : RawFields := { r with src := r.src.push x }

/-- The fields of `c` in the raw world, with their coherences.  For the
certificate (`forGood`) a hidden argument is not bound but stands for its
value, a hidden conclusion index is pinned to its value by an equation, a
field of carrier type is followed by its certificate, and a proof of a `Prop`
member -- which the raw term does not carry -- is bound as a proof of that
member's certificate, where it was written. -/
private def rawFields (b : Block) (c : Ctor) (forGood := false) : CommandElabM RawFields := do
  let mut r : RawFields := {}
  for f in c.lowerOf.fields do
    if let some (j, args) := f.target then
      if b.members[j]!.prop then
        if forGood then
          let dom ← domIn b r.src f
          r := r.bind f.name.toString (← forallS dom (withParams b (goodName b.members[j]!) (← goodIdx b r.src j args))) .proof
        continue
    if f.value.isSome then
      let some (j, args) := f.target | continue
      if forGood && f.hiddenArg then
        -- an argument stands for its value, whose decode reduces where it is used
        let h ← hiddenSource b r.src f
        r := r.source h |>.arg h.graph
        if h.coh != "" then r := r.arg h.coh
        continue
      let dom ← domIn b r.src f
      let value := applyDomain f.name.toString dom
      r := r.bind f.name.toString (← forallS dom (rawAt b j)) .raw |>.arg f.name.toString
      if indexed b j then
        let sIdx ← semIdx b r.src j args
        r := r.bind (cohVar f.name) (← forallS dom (decAt b j value ++ "._ir_at = " ++ iMk b j sIdx)) .coh |>.arg (cohVar f.name)
      if forGood then
        -- a conclusion index is bound, and pinned to its value at the fields
        let h ← hiddenSource b r.src f
        r := r.bind (eqVar f.name) (← forallS dom (value ++ " = " ++ app h.graph (dom.map (·.name.toString)))) .eq
      let coh := if indexed b j then cohVar f.name else ""
      if f.hiddenArg then
        r := r.source { ← hiddenSource b r.src f with graph := f.name.toString, coh }
      else if indexed b j then
        r := r.source { name := f.name, sem := ← lambda dom (trAt b j (applyDomain (cohVar f.name) dom) (decAt b j value ++ "._ir_val")), graph := f.name.toString, coh }
      else
        r := r.source { name := f.name, sem := ← lambda dom (decAt b j value ++ "._ir_val"), graph := f.name.toString }
      continue
    r := r.arg f.name.toString
    if let some (j, args) := f.target then
      if indexed b j then r := r.arg (cohVar f.name)
      let dom ← domIn b r.src f
      r := r.bind f.name.toString (← forallS dom (rawAt b j)) .raw
      let value := applyDomain f.name.toString dom
      if indexed b j then
        let sIdx ← semIdx b r.src j args
        r := r.bind (cohVar f.name) (← forallS dom (decAt b j value ++ "._ir_at = " ++ iMk b j sIdx)) .coh
        r := r.source { name := f.name, sem := ← lambda dom (trAt b j (applyDomain (cohVar f.name) dom) (decAt b j value ++ "._ir_val")), graph := f.name.toString, coh := cohVar f.name }
      else
        r := r.source { name := f.name, sem := ← lambda dom (decAt b j value ++ "._ir_val"), graph := f.name.toString }
      if forGood then
        r := r.bind (hVar f.name) (← forallS dom (withParams b (goodName b.members[j]!) ((← goodIdx b r.src j args) ++ #[value]))) .cert
    else
      r := r.bind f.name.toString (← semText b r.src f.type) .plain
  return r

private def emitRawCtors (b : Block) (g : Nat) : CommandElabM Unit := do
  let ps ← paramsDecl b
  for k in b.groups[g]! do
    let m := b.members[k]!
    for c in m.ctors do
      let r ← rawFields b c
      let (binders, src, args) := (r.binders, r.src, r.rawArgs)
      let mut values := #[]
      for f in lowerFields b c do
        if let some (j, _) := f.target then
          if foreign b k j then
            -- a value of another engine: a plain field, with its coherence
            values := values.push ("⟨⟨" ++ f.name.toString ++ ", PUnit.unit⟩⟩")
            if indexed b j then values := values.push ("⟨⟨" ++ cohVar f.name ++ ", PUnit.unit⟩⟩")
            continue
          values := values.push ("(fun _ir_position => " ++ app f.name.toString (unpacked f.domain "_ir_position") ++ ")")
          if indexed b j then
            values := values.push ("⟨⟨(fun _ir_position => " ++ app (cohVar f.name) (unpacked f.domain "_ir_position") ++ "), PUnit.unit⟩⟩")
        else values := values.push ("⟨⟨" ++ f.name.toString ++ ", PUnit.unit⟩⟩")
      emitDefL "" (rawName m ++ "." ++ c.name.toString ++ " " ++ ps ++ " " ++ join binders ++ " : " ++ rawAt b k ++ " := Mumi.IR.roll " ++ sigAt b g ++ " " ++ sortValue b k ++ " " ++ tuple (tagName m ++ "." ++ c.name.toString) values)
      -- its view and decode, by equation: a stage is built by `Acc.rec'`, which since the kernel
      -- renovation (lean4#13851) unfolds only so
      let rolled := withParams b (rawName m ++ "." ++ c.name.toString) args
      let view := rawName m ++ "." ++ c.name.toString ++ "_view"
      let decode := rawName m ++ "." ++ c.name.toString ++ "_decode"
      emitL ("theorem " ++ view ++ " " ++ ps ++ " " ++ join binders ++ " : Mumi.IR.view " ++ sigAt b g ++ " " ++ sortValue b k ++ " " ++ rolled ++ " = " ++ tuple (tagName m ++ "." ++ c.name.toString) values ++ " := Mumi.IR.view_roll _ _ _")
      emitL ("theorem " ++ decode ++ " " ++ ps ++ " " ++ join binders ++ " : Mumi.IR.decode " ++ sigAt b g ++ " " ++ sortValue b k ++ " " ++ rolled ++ " = _root_.IR.Desc.eval (Mumi.IR.Raw " ++ sigAt b g ++ ") (Mumi.IR.decode " ++ sigAt b g ++ ") (" ++ sigAt b g ++ " " ++ sortValue b k ++ ") " ++ tuple (tagName m ++ "." ++ c.name.toString) values ++ " := Mumi.IR.decode_roll _ _ _")
      -- what the constructor's decode is at, stated once over its raw fields
      if indexed b k then
        let sIdx ← semIdx b src k c.lowerOf.result
        emitL ("theorem " ++ aux m.name ("_" ++ c.name.toString ++ "_at") ++ " " ++ ps ++ " " ++ join binders ++ " : " ++ decAt b k rolled ++ "._ir_at = " ++ iMk b k sIdx ++ " := congrArg (fun _ir_d => _ir_d._ir_at) " ++ par (withParams b decode args))
      -- and what its decode is: its piece at the fields' semantics, which a
      -- constructor nested inside another in an index is rewritten by
      let sems := ((lowerFields b c).filter (!·.hiddenArg)).map fun f =>
        if f.target.isSome then ((src.findRev? (·.name == f.name)).map (·.sem)).getD f.name.toString else f.name.toString
      -- not `rfl` outright: `simp` would then rewrite by it definitionally,
      -- which at a nested instance the kernel cannot follow.  At an indexed member the two
      -- sides are at indices equal only by `_at`, and the statement is not made
      if indexed b k then
        emitL ("theorem " ++ aux m.name ("_" ++ c.name.toString ++ "_dec") ++ " " ++ ps ++ " " ++ join binders ++ " : " ++ decAt b k rolled ++ " = " ++ par (withParams b (pieceName m c) sems) ++ " := " ++ par (withParams b decode args))
      unless indexed b k do
        emitL ("theorem " ++ valLemma m c ++ " " ++ ps ++ " " ++ join binders ++ " : " ++ decAt b k rolled ++ "._ir_val = " ++ par (withParams b (pieceName m c) sems) ++ "._ir_val := Eq.trans (congrArg (fun _ir_d => _ir_d._ir_val) " ++ par (withParams b decode args) ++ ") rfl")

/-- The certificates, one `Prop` family per member over the raw terms in one
`mutual` of Lean's own: a data member's says of a raw term which constructor
it is, at which indices, that its fields are certified and that the proofs
the constructor was written with are at hand; a `Prop` member's is the
member itself, over the raw halves of its indices, its fields of carrier type
each followed by their certificate. -/
private def emitGood (b : Block) : CommandElabM Unit := do
  let ps ← paramsDecl b
  let mut gs := #[]
  for k in [:b.members.size] do
    let m := b.members[k]!
    let (arity, _) ← rawArity b k
    let mut cs := #[]
    for c in m.ctors do
      let r ← rawFields b c (forGood := true)
      let concl ← goodIdx b r.src k c.lowerOf.result
      let head := if m.prop then withParams b (goodName m) concl
        else withParams b (goodName m) (concl ++ #[withParams b (rawName m ++ "." ++ c.name.toString) r.rawArgs])
      cs := cs.push ("  | " ++ c.name.toString ++ " " ++ join r.binders ++ " : " ++ head)
    let arity := if arity.isEmpty then "" else String.intercalate " → " arity.toList ++ " → "
    let self := if m.prop then "" else rawAt b k ++ " → "
    gs := gs.push ("inductive " ++ goodName m ++ " " ++ ps ++ " : " ++ arity ++ self ++ "Prop where\n" ++ String.intercalate "\n" cs.toList)
  -- an index each constructor fixes to a field of its own (`base (n : Nat) : V n` alone) stays one
  emitL ("set_option inductive.autoPromoteIndices false in\nmutual\n" ++ String.intercalate "\n" gs.toList ++ "\nend")
  -- the coherence a certificate yields, stated at whatever the index's semantics is defeq to
  for k in dataMembers b do
    if !indexed b k then continue
    let m := b.members[k]!
    let (arity, src) ← rawArity b k
    let names := rawArityNames b k
    let arity := arity.map fun x => "{" ++ ((x.toSubstring.drop 1).dropRight 1).toString ++ "}"
    -- a constructor's index is its `_at` lemma's: a decode unfolds by equation
    let atLemmas := String.intercalate ", " (m.ctors.toList.map fun c => aux m.name ("_" ++ c.name.toString ++ "_at"))
    emitL ("theorem " ++ goodName m ++ ".coh " ++ ps ++ " " ++ join arity ++ " {_ir_a : " ++ rawAt b k ++ "} (_ir_h : " ++ withParams b (goodName m) (names ++ #["_ir_a"]) ++ ") {_ir_s : " ++ iAt b k ++ "} (_ir_hs : " ++ iOfArity b k src ++ " = _ir_s) : " ++ decAt b k "_ir_a" ++ "._ir_at = _ir_s := by\n  subst _ir_hs; cases _ir_h <;> (try simp only [" ++ atLemmas ++ "]) <;> first | rfl | mumi_peel [" ++ String.intercalate ", " (decRules b).toList ++ "]")

/-- Each data member's raw values are well-founded along their children
(`Mumi.IR.Wf`) where certified: by the certificates' recursor into `Prop`, a
constructor's from its fields' (`Mumi.IR.wfRoll`).  So a closed value's is
literal, and the recursion on it reduces.  A hidden field has no certificate
of its own and gets the proof by accessibility, which nothing recurses on. -/
private def emitWfs (b : Block) : CommandElabM Unit := do
  let ps ← paramsDecl b
  let mut motives := #[]
  for k in [:b.members.size] do
    let m := b.members[k]!
    if m.prop then motives := motives.push (untypedLambda (rawArityNames b k ++ #["_ir_h"]) "True")
    else
      let g := groupOf b k
      motives := motives.push (untypedLambda (rawArityNames b k ++ #["_ir_a", "_ir_h"])
        (par ("Mumi.IR.Wf " ++ sigAt b g ++ " " ++ sortValue b k ++ " _ir_a")))
  let mut minors := #[]
  for k in [:b.members.size] do
    let m := b.members[k]!
    for c in m.ctors do
      let r ← rawFields b c (forGood := true)
      let ihNames := (r.names.filter fun (_, kind) => kind == .cert || kind == .proof).map fun (n, _) => "_ir_ih_" ++ n
      let binders := r.names.map (·.1) ++ ihNames
      if m.prop then
        minors := minors.push (untypedLambda binders "True.intro")
        continue
      let g := groupOf b k
      let mut comps := #[]
      for f in lowerFields b c do
        let some (j, _) := f.target | continue
        if foreign b k j then continue
        if f.value.isNone then
          comps := comps.push (par ("fun _ir_position => " ++ app ("_ir_ih_" ++ hVar f.name) (unpacked f.domain "_ir_position")))
        else
          comps := comps.push (par ("fun _ir_position => Mumi.IR.wfAll " ++ sigAt b g ++ " _ _"))
      let mut all := "True.intro"
      for x in comps.reverse do all := par ("And.intro " ++ x ++ " " ++ all)
      minors := minors.push (untypedLambda binders (par ("Mumi.IR.wfRoll " ++ sigAt b g ++ " " ++ sortValue b k ++ " _ " ++ all)))
  for k in dataMembers b do
    let m := b.members[k]!
    let (arity, _) ← rawArity b k
    let names := rawArityNames b k
    let arity := arity.map fun x => "{" ++ ((x.toSubstring.drop 1).dropRight 1).toString ++ "}"
    emitL ("raw_def " ++ childWfName m ++ " " ++ ps ++ " " ++ join arity ++ " {_ir_a : " ++ rawAt b k ++ "} (_ir_h : " ++
      withParams b (goodName m) (names ++ #["_ir_a"]) ++ ") : Mumi.IR.Wf " ++ sigAt b (groupOf b k) ++ " " ++ sortValue b k ++ " _ir_a := " ++
      app ("@" ++ goodName m ++ ".rec") (pArgs b ++ motives ++ minors ++ names ++ #["_ir_a", "_ir_h"]))

/-! ### The public declarations -/

private def emitLowerPublic (b : Block) (order : Array (Sum Nat Nat)) : CommandElabM Unit := do
  let ps ← paramsDecl b
  for o in order do
    match o with
    | .inl k =>
      let m := b.members[k]!
      let gargs ← goodIdxPub b k (m.indices.map fun x => mkIdent x.name)
      if m.prop then
        emitL (m.doc ++ "@[reducible] def " ++ m.name.toString ++ " " ++ (← carrierParamsDecl b) ++ " " ++ (← pubArity b k) ++ " : Prop := " ++ withAnonParams b (goodName m) gargs)
        continue
      emitL (m.doc ++ "def " ++ m.name.toString ++ " " ++ (← carrierParamsDecl b) ++ " " ++ (← pubArity b k) ++ " : Type " ++ m.level ++ " := { _ir_a : " ++ app (rawName m) (anonArgs b) ++ " // " ++ withAnonParams b (goodName m) (gargs ++ #["_ir_a"]) ++ " }")
      -- its certificate, by cases: `Subtype.property` is a theorem, which `Meta`
      -- does not unfold, and the recursion on a closed value reduces through it
      let pgargs ← goodIdxPub b k (m.indices.map fun x => mkIdent x.name)
      emitL ("raw_def " ++ certName m ++ " " ++ ps ++ " " ++ (← pubArity b k (implicit := true)) ++ " (_ir_self : " ++ typeAt b k (pubIdxNames b k) ++ ") : " ++ withParams b (goodName m) (pgargs ++ #["_ir_self.val"]) ++ " := @Subtype.casesOn _ _ (fun _ir_x => " ++ withParams b (goodName m) (pgargs ++ #["_ir_x.val"]) ++ ") _ir_self (fun _ _ir_h => _ir_h)")
      -- the semantics of a public value, at the semantics of its indices
      let idx := pubIdxNames b k
      let sIdx ← m.indices.mapM fun x => do
        if let some (j, args) := x.member then return app (pubSemName b.members[j]!) (pArgs b ++ (← args.mapM text) ++ #[x.name.toString])
        else return x.name.toString
      let body := if indexed b k then
          trAt b k (par (withParams b (goodName m ++ ".coh") #["_ir_x.property", "rfl"])) (decAt b k "_ir_x.val" ++ "._ir_val")
        else decAt b k "_ir_x.val" ++ "._ir_val"
      emitDefL "@[reducible] " (pubSemName m ++ " " ++ ps ++ " " ++ (← pubArity b k) ++ " (_ir_x : " ++ typeAt b k idx ++ ") : " ++ semAt b k sIdx ++ " := " ++ body)
    | .inr j =>
      let d := b.decoders[j]!
      let m := b.members[d.target]!
      let idx ← d.idx.mapM fieldDecl
      emitDefL (d.doc ++ "@[reducible] ") (d.name.toString ++ " " ++ (← decParamsDecl d) ++ " " ++ join idx ++ " : " ++ (← decoderTail d) ++ " := fun _ir_self => " ++ par (app (pubSemName m) (anonArgs b ++ d.idx.map (·.name.toString) ++ #["_ir_self"])) ++ "." ++ outField j)
  -- the semantics of each public constructor application, at variables
  let mut pubsems : Array String := #[]
  for k in ctorOrder b do
    let m := b.members[k]!
    for ci in [:m.ctors.size] do
      let c := m.ctors[ci]!
      let mut raw := #[]
      -- the certificate's arguments interleave each field with its coherence
      -- and hypothesis; a hidden field is supplied with its value, which the
      -- certificate binds and pins for a conclusion index, and substitutes
      -- for an argument
      let mut gargs := #[]
      let mut hiddenPairs : Array (Name × Syntax) := #[]
      for f in c.lowerOf.fields do
        if isProofTarget b f.target then
          -- the certificate's, where it was written
          gargs := gargs.push f.name.toString
        else if let some (j, args) := f.target then
          let mut v := applyDomain f.name.toString f.domain
          if let some value := f.value then
            v ← qualifyText b (some j) (subst value hiddenPairs)
            hiddenPairs := hiddenPairs.push (f.name, ← parseTerm (← lambda f.domain v))
          raw := raw.push (← lambda f.domain (par v ++ ".val"))
          unless f.hiddenArg do gargs := gargs.push raw.back!
          if indexed b j then
            -- at an index with a constructor nested inside another, the
            -- decode of the nested one is not definitional and is rewritten
            let nested := (← args.mapM text).any fun t => (t.splitOn "_ir_sub_").length > 1
            -- the sub-node's decode does not reduce there: its semantics is
            -- rewritten by the constructors' semantic rules, a layer at a time
            -- (leaving `rfl` to close what it comes to: `simp` would do so by `propext`,
            -- and `conv` asks the unifier about these terms, which it cannot answer)
            -- in lower mode no decode of a constructor is definitional (lean4#13851)
            -- in lower mode by `mumi_peel`, which reaches no stage engine; `congr` and `rfl` would
            let hs := if b.lower then "(by first | with_reducible rfl | mumi_peel [" ++
                String.intercalate ", " (pubsems ++ decRules b).toList ++ "])"
              else if nested then "(by repeat' (first | with_reducible rfl | with_reducible exact HEq.rfl | simp only [-eq_self, " ++
                String.intercalate ", " pubsems.toList ++ "] | congr 1))" else "rfl"
            raw := raw.push (← lambda f.domain (withParams b (goodName b.members[j]! ++ ".coh") #[par v ++ ".property", hs]))
            unless f.hiddenArg do gargs := gargs.push raw.back!
          if f.value.isNone then
            gargs := gargs.push (← lambda f.domain (withParams b (certName b.members[j]!) #[v]))
          else if !f.hiddenArg then
            gargs := gargs.push (← lambda f.domain "rfl")
        else
          raw := raw.push f.name.toString
          gargs := gargs.push f.name.toString
      let result ← c.pubResult.mapM resultText
      -- the certificate's constructor takes the block's parameters implicitly, as any constructor does
      if m.prop then
        emitL (c.doc ++ "theorem " ++ m.name.toString ++ "." ++ c.name.toString ++ " " ++ (← pubParamsDecl b) ++ " " ++ (← ctorDecl c) ++ " : " ++ typeAt b k result ++ " := " ++ app (goodName m ++ "." ++ c.name.toString) gargs)
        continue
      -- its certificate is a proof the recursion reduces through: not abstracted into a theorem
      emitL (c.doc ++ "raw_def " ++ m.name.toString ++ "." ++ c.name.toString ++ " " ++ (← pubParamsDecl b) ++ " " ++ (← ctorDecl c) ++ " : " ++ typeAt b k result ++ " := ⟨" ++ withParams b (rawName m ++ "." ++ c.name.toString) raw ++ ", " ++ app (goodName m ++ "." ++ c.name.toString) gargs ++ "⟩")
      emitL ("theorem " ++ rawLemma m c ++ " " ++ ps ++ " " ++ (← fieldsDecl c) ++ " : " ++ par (ctorApp b k ci (fieldNames c)) ++ ".val = " ++ withParams b (rawName m ++ "." ++ c.name.toString) raw ++ " := Eq.trans rfl rfl")
      -- its semantics is its piece at its fields' semantics: definitional at
      -- variables, which is where the kernel checks it, and an instance of
      -- that is what a constructor nested in an index needs
      -- in lower mode also where the lower view hides a nested application: its value stands
      -- for it, and the piece takes a conclusion's semantics as that value's
      if c.lowerOf.fields.all (·.value.isNone) || b.lower then
        let mut sems := #[]
        let mut able := true
        let mut pairs : Array (Name × Syntax) := #[]
        for f in lowerFields b c do
          if let some v := f.value then
            let j := (f.target.map (·.1)).getD 0
            if f.target.isNone then able := false
            let vt ← qualifyText b (some j) (subst v pairs)
            pairs := pairs.push (f.name, ← parseTerm (← lambda f.domain (par vt)))
            if f.hiddenArg then continue
          if let some (j, args) := dataTarget b f then
            -- one universe up a foreign field's semantics is not its decode; in lower mode it is
            if foreign b k j && !b.lower then able := false
            let args := if f.pubArgs.size ≥ args.size then f.pubArgs else args
            let args := args.map (subst · pairs)
            -- in lower mode an index's anonymous constructor is at its type only through the rules: cast as the field's type is
            let argTexts ← if b.lower then args.mapM fun a => do text (← castIfLower a) else args.mapM text
            let self ← if f.value.isSome then text (subst (← parseTerm (applyDomain f.name.toString f.domain)) pairs)
              else pure (applyDomain f.name.toString f.domain)
            let sem := app (pubSemName b.members[j]!) (pArgs b ++ argTexts ++ #[self])
            -- in lower mode at the index the piece wants only by the earlier rules: cast there
            let sem := if b.lower && indexed b j then par ("mumi_cast% [" ++ String.intercalate ", " pubsems.toList ++ "] " ++ par sem) else sem
            sems := sems.push (← lambda f.domain sem)
          else sems := sems.push f.name.toString
        if able then
          let name := aux m.name ("_" ++ c.name.toString ++ "_pubsem")
          let saved ← get
          -- a conclusion the lower view hides is at the piece's own indices, equal to those written
          -- only by the rules in lower mode: the piece is cast there
          -- likewise a conclusion at a decoder's value, or at anything but the fields themselves
          let hid := b.lower && indexed b k && (c.lowerOf.fields.any (·.value.isSome) || !c.pubResult.all (·.isIdent))
          let piece := par (withParams b (pieceName m c) sems) ++ "._ir_val"
          -- the cast's proof by its indices one at a time, the piece's computed: on one line, the
          -- tactic block's extent being by column; the ends of the cast given by refining, a term
          -- elaborated with them (`mumi_cast%`) asking the unifier into the stage engine
          let simps := "simp only [" ++ String.intercalate ", " pubsems.toList ++ "]"
          let flat (t : String) : String := " ".intercalate ((t.splitOn "\n").map fun l => String.ofList (l.toList.dropWhile (· == ' ')))
          let rhs := if hid then "(by refine @cast _ _ ?_ " ++ par (flat piece) ++ "; all_goals (congr 1 <;> first | exact HEq.symm (cast_heq _ _) | exact cast_heq _ _ | (" ++ simps ++ "; done) | (" ++ simps ++ "; rfl) | rfl))" else piece
          let lhs := app (pubSemName m) (pArgs b ++ result ++ #[ctorApp b k ci (fieldNames c)])
          -- stated so, a decoder's projection of it would be of a cast: the rule is the semantics
          -- built at the indices written, field by field, from the cast's (`_cast`)
          let castName := name ++ "_cast"
          let outs := ((Array.range b.decoders.size).filter (b.decoders[·]!.target == k)).map fun j =>
            par ("mumi_cast% [" ++ String.intercalate ", " pubsems.toList ++ "] " ++ par (flat piece ++ "." ++ outField j))
          let outs := if outs.isEmpty then #[par (flat piece ++ "._unit")] else outs
          let underscores := (List.replicate ((pArgs b).size + m.indices.size) "_").toArray
          let built := par ("@" ++ semName m ++ ".mk " ++ " ".intercalate (underscores ++ outs).toList)
          let closers := "first | rfl | exact HEq.symm (cast_heq _ _) | exact cast_heq _ _ | (" ++ simps ++ "; done) | (" ++ simps ++ "; rfl) | mumi_peel [" ++ String.intercalate ", " pubsems.toList ++ "]"
          let name := if hid then castName else name
          try
            emitL ("theorem " ++ name ++ " " ++ ps ++ " " ++ (← fieldsDecl c) ++ " : " ++
              (if hid then "@Eq _ " ++ par lhs ++ " " ++ rhs else lhs ++ " = " ++ rhs) ++ "\n  := by " ++
              (if !b.lower then "ir_kernel_rfl"
               -- in lower mode never `rfl` outright: `simp` would rewrite by it definitionally, which at
               -- a constructor of a copy the kernel cannot follow
               else if !indexed b k then "first | (refine Eq.trans rfl ?_; ir_kernel_rfl) | exact " ++ par (withParams b (valLemma m c) raw)
               -- the transports and casts told apart by `HEq` only, the pieces compared argument by
               -- argument; Meta's unifier is kept off the stage engine, where it does not come back
               else "first | (refine Eq.trans rfl ?_; ir_kernel_rfl) | (apply eq_of_heq; " ++ (if hid then "refine HEq.trans ?_ (HEq.symm (cast_heq _ _)); " else "") ++ "refine HEq.trans (" ++ withParams b (trName m ++ "_heq") #["_", "_"] ++ ") ?_; rw [" ++ withParams b (rawLemma m c) (fieldNames c) ++ ", " ++ withParams b (aux m.name ("_" ++ c.name.toString ++ "_dec")) raw ++ "]; all_goals (" ++ pieceScript b m ++ "))"))
            if hid then
              let main := aux m.name ("_" ++ c.name.toString ++ "_pubsem")
              emitL ("theorem " ++ main ++ " " ++ ps ++ " " ++ (← fieldsDecl c) ++ " : @Eq _ " ++ par lhs ++ " " ++ built ++
                "\n  := by refine Eq.trans " ++ par (withParams b castName (fieldNames c)) ++ " ?_; apply eq_of_heq; refine HEq.trans (cast_heq _ _) ?_; (try dsimp only [" ++ pieceName m c ++ "]); all_goals (congr 1 <;> " ++ closers ++ ")")
              pubsems := pubsems.push main
            else pubsems := pubsems.push name
          catch e =>
            set saved
            trace[Mumi.ir] "no semantic rule for {m.name}.{c.name}:
{e.toMessageData}"

/-! ### The recursor -/

/-- The value the recursion computes at a raw value of carrier `k`: the motive at
the public value, for every raw index and certificate it could be at. -/
private def emitMotive (b : Block) (g : Nat) : CommandElabM Unit := do
  let ps ← paramsDecl b
  let mut cs := #[]
  for k in b.groups[g]! do
    let m := b.members[k]!
    let (packed, proj, pub, good) ← motiveTele b k
    -- one binder of `Type u` per arm, so that every arm lands in the same sort
    cs := cs.push ("  | " ++ sortPat b k ++ ", _ir_a => ∀ (_ir_p : " ++ packed ++ ") (_ir_h : " ++ atProj proj (withParams b (goodName m) (good ++ #["_ir_a"])) ++ "), " ++ atProj proj (app (motive b k) (pub ++ #["⟨_ir_a, _ir_h⟩"])))
  emitL ("def " ++ motiveName b g ++ " " ++ ps ++ " " ++ (← motiveDecls b b.groups[g]!) ++ " : (_ir_s : ULift.{" ++ glevel b g ++ "} " ++ sortName b g ++ ") → Mumi.IR.Raw " ++ sigAt b g ++ " _ir_s → Sort (imax (" ++ glevel b g ++ "+1) _ir_elim)\n" ++ String.intercalate "\n" cs.toList)

/-- The tuple pattern of `c`'s arguments, and the `let`s that unpack them into
the raw fields and coherences, in the world of `X`. -/
private def unpackedFields (b : Block) (k : Nat) (c : Ctor) (value : String → Array Binder → Nat → CommandElabM String) : CommandElabM (Array String × String × Array Source) := do
  let mut pats := #[]
  let mut lets := ""
  let mut src : Array Source := #[]
  for f in lowerFields b c do
    if let some (j, _) := f.target then
      let dom ← domIn b src f
      if foreign b k j then
        -- a value of another engine is a box, as a plain field is
        pats := pats.push (boxVar f.name)
        if indexed b j then pats := pats.push (cohboxVar f.name)
        if f.value.isSome then
          src := src.push (← hiddenSource b src f)
          continue
        lets := lets ++ "let " ++ f.name.toString ++ " := " ++ boxVar f.name ++ ".down.1\n  "
        if indexed b j then
          lets := lets ++ "let " ++ cohVar f.name ++ " := " ++ cohboxVar f.name ++ ".down.1\n  "
          src := src.push { name := f.name, sem := ← lambda dom (trAt b j (applyDomain (cohVar f.name) dom) (decAt b j (applyDomain f.name.toString dom) ++ "._ir_val")), graph := f.name.toString, coh := cohVar f.name }
        else
          src := src.push { name := f.name, sem := ← lambda dom (decAt b j (applyDomain f.name.toString dom) ++ "._ir_val"), graph := f.name.toString }
        continue
      pats := pats.push (packedVar f.name)
      if indexed b j then pats := pats.push (cohboxVar f.name)
      if f.value.isSome then
        -- the certificate pinned it to its value, and so does the shape
        src := src.push (← hiddenSource b src f)
        continue
      lets := lets ++ "let " ++ f.name.toString ++ " := " ++ (← lambda dom (← value (packedVar f.name) dom j)) ++ "\n  "
      if indexed b j then
        lets := lets ++ "let " ++ cohVar f.name ++ " := " ++ (← lambda dom (cohboxVar f.name ++ ".down.1 " ++ packedValue dom)) ++ "\n  "
        src := src.push { name := f.name, sem := ← lambda dom (trAt b j (applyDomain (cohVar f.name) dom) (decAt b j (applyDomain f.name.toString dom) ++ "._ir_val")), graph := f.name.toString, coh := cohVar f.name }
      else
        src := src.push { name := f.name, sem := ← lambda dom (decAt b j (applyDomain f.name.toString dom) ++ "._ir_val"), graph := f.name.toString }
    else
      pats := pats.push (boxVar f.name)
      lets := lets ++ "let " ++ f.name.toString ++ " := " ++ boxVar f.name ++ ".down.1\n  "
  return (pats, lets, src)

/-- The raw constructor's arguments at the sources `src`: a hidden field is
what its source says. -/
private def rawArgsAt (b : Block) (c : Ctor) (src : Array Source) : Array String :=
  (lowerFields b c).flatMap fun f => match f.target with
    | some (j, _) =>
      if f.value.isSome then
        match src.findRev? (·.name == f.name) with
        | some h => if h.coh.isEmpty then #[h.graph] else #[h.graph, h.coh]
        | none => #[]
      else if indexed b j then #[f.name.toString, cohVar f.name] else #[f.name.toString]
    | none => #[f.name.toString]

/-- What a certificate of `X.c` at raw indices `idx` says, over the raw fields:
the node, the indices, the sub-certificates. -/
private def shapeStmt (b : Block) (k ci : Nat) (idxNames : Array String) (src : Array Source) (self : String) : CommandElabM String := do
  let m := b.members[k]!
  let c := m.ctors[ci]!.lowerOf
  let mut parts := #[self ++ " = " ++ withParams b (rawName m ++ "." ++ c.name.toString) (rawArgsAt b c src)]
  -- one equation per index that is not a coherence
  let mut ni := 0
  for (x, t) in m.indices.zip c.result do
    if let some (j, _) := x.member then
      parts := parts.push (idxNames[ni]! ++ " = " ++ (← triple b src j t).2.1)
      ni := ni + (if indexed b j then 2 else 1)
    else
      -- heterogeneous: its type mentions the carrier indices before it, which
      -- are equated rather than substituted here
      parts := parts.push ("HEq " ++ idxNames[ni]! ++ " " ++ (← semText b src t))
      ni := ni + 1
  for f in c.fields do
    if f.value.isSome then continue
    if let some (j, args) := f.target then
      let dom ← domIn b src f
      -- a proof of a `Prop` member is a certificate too, of that member's, without a node
      let node := if b.members[j]!.prop then #[] else #[applyDomain f.name.toString dom]
      parts := parts.push (← forallS dom (withParams b (goodName b.members[j]!) ((← goodIdx b src j args) ++ node)))
  return String.intercalate " ∧ " (parts.toList ++ ["True"])

private def emitShapes (b : Block) (g : Nat) : CommandElabM Unit := do
  let ps ← paramsDecl b
  for k in b.groups[g]! do
    let m := b.members[k]!
    let (arity, _) ← rawArity b k
    let names := rawArityNames b k
    let mut cs := #[]
    let mut proofs := #[]
    for ci in [:m.ctors.size] do
      let c := m.ctors[ci]!
      let (pats, lets, src) ← unpackedFields b k c (fun p dom _ => pure (app p #[packedValue dom]))
      cs := cs.push ("  | " ++ tuple (tagName m ++ "." ++ c.name.toString) pats ++ " =>\n  " ++ lets ++ (← shapeStmt b k ci names src "_ir_self"))
      -- `cases` names the constructor's arguments in declaration order
      let r ← rawFields b c (forGood := true)
      let ordered := r.names.map (·.1)
      let hs := (r.names.filter fun (_, kind) => kind == .cert || kind == .proof).map (·.1)
      let eqs' := (r.names.filter (·.2 == .eq)).map (·.1)
      -- a plain index cast in lower mode (`mumi_cast%`) is the same value to `HEq`
      let eqs := m.indices.toList.map fun x => if x.member.isSome then "rfl"
        else if b.lower then "(by first | exact HEq.rfl | mumi_peel)" else "HEq.rfl"
      let substs := if eqs'.isEmpty then "" else "subst " ++ join eqs' ++ "; "
      proofs := proofs.push ("  | " ++ c.name.toString ++ " " ++ join ordered ++ " => " ++ substs ++ "rw [" ++ rawName m ++ "." ++ c.name.toString ++ "_view]; exact ⟨rfl, " ++ String.intercalate ", " (eqs ++ hs.toList ++ ["trivial"]) ++ "⟩")
    emitDefL "" (shapeName m ++ " " ++ ps ++ " " ++ join arity ++ " (_ir_self : " ++ rawAt b k ++ ") : Mumi.IR.Args (Mumi.IR.Raw " ++ sigAt b g ++ ") (Mumi.IR.decode " ++ sigAt b g ++ ") (" ++ sigAt b g ++ " " ++ sortValue b k ++ ") → Prop\n" ++ String.intercalate "\n" cs.toList)
    emitL ("theorem " ++ shapeLemma m ++ " " ++ ps ++ " " ++ join arity ++ " {_ir_self : " ++ rawAt b k ++ "} (_ir_good : " ++ withParams b (goodName m) (names ++ #["_ir_self"]) ++ ") : " ++ withParams b (shapeName m) (names ++ #["_ir_self", "(Mumi.IR.view " ++ sigAt b g ++ " " ++ sortValue b k ++ " _ir_self)"]) ++ " := by\n  cases _ir_good with\n" ++ String.intercalate "\n" proofs.toList)

/-- Transport a value of the motive across the equations a certificate yields:
every index, and the node. -/
private def emitCasts (b : Block) (g : Nat) : CommandElabM Unit := do
  let ps ← paramsDecl b
  for k in b.groups[g]! do
    let m := b.members[k]!
    let mut binders := #[]
    let mut discr := #[]
    let mut pats := #[]
    let mut pub := #[]
    let mut pub' := #[]
    let mut good := #[]
    let mut good' := #[]
    let mut pairs : Array (Name × Syntax) := #[]
    let mut pairs' : Array (Name × Syntax) := #[]
    for x in pubIndicesOf b k do
      let n := x.name.toString
      if x.proof then
        -- a proof on each side, which the match generalises: the two are one
        binders := binders.push (par (n ++ " : " ++ (← text (subst x.type pairs))))
        binders := binders.push (par (n ++ "' : " ++ (← text (subst x.type pairs'))))
        discr := discr.push (n ++ "'")
        pats := pats.push "_"
        pub := pub.push n
        pub' := pub'.push (n ++ "'")
        pairs := pairs.push (x.name, mkIdent x.name)
        pairs' := pairs'.push (x.name, mkIdent (Name.mkSimple (n ++ "'")))
      else if let some (j, args) := x.member then
        let hx := "_ir_hx_" ++ n
        let gargs ← goodIdxPub b j (args.map (subst · pairs))
        let gargs' ← goodIdxPub b j (args.map (subst · pairs'))
        binders := binders.push (par (n ++ " " ++ n ++ "' : " ++ rawAt b j))
        binders := binders.push (par ("_ir_e_" ++ n ++ " : " ++ n ++ " = " ++ n ++ "'"))
        binders := binders.push (par (hx ++ " : " ++ withParams b (goodName b.members[j]!) (gargs ++ #[n])))
        binders := binders.push (par (hx ++ "' : " ++ withParams b (goodName b.members[j]!) (gargs' ++ #[n ++ "'"])))
        -- the certificate right after its index, since the indices after
        -- it are typed at the public value `⟨x', hx'⟩`
        discr := discr.push (n ++ "'") |>.push ("_ir_e_" ++ n) |>.push (hx ++ "'")
        pats := pats.push "_" |>.push "rfl" |>.push "_"
        let ty ← (args.map (subst · pairs)).mapM text
        let ty' ← (args.map (subst · pairs')).mapM text
        pub := pub.push (par ("⟨" ++ n ++ ", " ++ hx ++ "⟩ : " ++ typeAt b j ty))
        pub' := pub'.push (par ("⟨" ++ n ++ "', " ++ hx ++ "'⟩ : " ++ typeAt b j ty'))
        good := good.push n
        good' := good'.push (n ++ "'")
        if indexed b j then
          good := good.push (par (withParams b (goodName b.members[j]! ++ ".coh") #[hx, "rfl"]))
          good' := good'.push (par (withParams b (goodName b.members[j]! ++ ".coh") #[hx ++ "'", "rfl"]))
        pairs := pairs.push (x.name, ← parseTerm (par ("⟨" ++ n ++ ", " ++ hx ++ "⟩ : " ++ typeAt b j ty)))
        pairs' := pairs'.push (x.name, ← parseTerm (par ("⟨" ++ n ++ "', " ++ hx ++ "'⟩ : " ++ typeAt b j ty')))
      else
        binders := binders.push (par (n ++ " : " ++ (← text (subst x.type pairs))))
        binders := binders.push (par (n ++ "' : " ++ (← text (subst x.type pairs'))))
        binders := binders.push (par ("_ir_e_" ++ n ++ " : HEq " ++ n ++ " " ++ n ++ "'"))
        discr := discr.push (n ++ "'") |>.push ("_ir_e_" ++ n)
        pats := pats.push "_" |>.push "HEq.rfl"
        pub := pub.push n
        pub' := pub'.push (n ++ "'")
        good := good.push n
        good' := good'.push (n ++ "'")
        pairs' := pairs'.push (x.name, mkIdent (Name.mkSimple (n ++ "'")))
    emitL ("def " ++ castName m ++ " " ++ ps ++ " " ++ (← motiveDecls b b.groups[g]!) ++ " " ++ join binders ++ " (_ir_a _ir_a' : " ++ rawAt b k ++ ") (_ir_ea : _ir_a = _ir_a') (_ir_good : " ++ withParams b (goodName m) (good ++ #["_ir_a"]) ++ ") (_ir_good' : " ++ withParams b (goodName m) (good' ++ #["_ir_a'"]) ++ ") (_ir_v : " ++ app (motive b k) (pub' ++ #["⟨_ir_a', _ir_good'⟩"]) ++ ") : " ++ app (motive b k) (pub ++ #["⟨_ir_a, _ir_good⟩"]) ++ " :=\n  match " ++ String.intercalate ", " (discr.toList ++ ["_ir_a'", "_ir_ea", "_ir_good'"]) ++ " with\n  | " ++ String.intercalate ", " (pats.toList ++ ["_", "rfl", "_"]) ++ " => _ir_v")

/-- The step of the recursion at `X.c`: the constructor's arguments in the
predecessor family, the certificate, and every motive and minor premise. -/
private def emitSteps (b : Block) (g : Nat) : CommandElabM Unit := do
  let ps ← paramsDecl b
  let scope := b.groups[g]!
  let lvl := glevel b g
  let common := ps ++ " " ++ (← motiveDecls b scope) ++ " " ++ (← minorDecls b true scope)
  let lt := relationAt b g
  let prev := "(fun _ir_j _ir_h => IR.Stage.build " ++ sigAt b g ++ " " ++ lt ++ " _ir_j (_ir_children _ir_j _ir_h))"
  let predAt (j : Nat) := "IR.Stage.Pred " ++ lt ++ " _ir_stage " ++ prev ++ " " ++ sortValue b j
  let predDecode (j : Nat) (p : String) := par ("IR.Stage.predDecode " ++ lt ++ " " ++ sortValue b j ++ " " ++ p)
  for k in scope do
    let m := b.members[k]!
    let (mPacked, mProj, mPub, mGood) ← motiveTele b k
    for ci in [:m.ctors.size] do
      let c := m.ctors[ci]!
      -- the arguments, in the predecessor world
      let mut comps := #[]
      let mut names := #[]
      let mut recs := #[]
      let mut psrc : Array Source := #[]
      -- a plain field is a box in the predecessor world; what follows reads it unboxed
      let mut boxes : Array (Name × Syntax) := #[]
      for f in lowerFields b c do
        let unbox (s : Syntax) : Syntax := subst s boxes
        let f : Field := { f with type := unbox f.type, target := f.target.map (fun p => (p.1, p.2.map unbox)), domain := f.domain.map (fun x => { name := x.name, type := unbox x.type }), value := f.value.map unbox }
        if let some (j, args) := f.target then
          let dom ← domIn b psrc f
          if foreign b k j then
            -- a value of another engine: a box, and the box of its coherence
            let value := applyDomain (boxVar f.name ++ ".down.1") dom
            comps := comps.push (par (boxVar f.name ++ " : ULift.{" ++ lvl ++ "} ((_ : " ++ (← forallS dom (rawAt b j)) ++ ") ×' PUnit.{1})"))
            names := names.push (boxVar f.name)
            if indexed b j then
              let sIdx ← semIdx b psrc j args
              let stmt ← forallS dom (decAt b j value ++ "._ir_at = " ++ iMk b j sIdx)
              comps := comps.push (par (cohboxVar f.name ++ " : ULift.{" ++ lvl ++ "} ((_ : " ++ stmt ++ ") ×' PUnit.{1})"))
              names := names.push (cohboxVar f.name)
              psrc := psrc.push { name := f.name, sem := ← lambda dom (trAt b j (applyDomain (cohboxVar f.name ++ ".down.1") dom) (decAt b j value ++ "._ir_val")), graph := f.name.toString, coh := "" }
            else
              psrc := psrc.push { name := f.name, sem := ← lambda dom (decAt b j value ++ "._ir_val"), graph := f.name.toString }
            if f.hiddenArg then
              psrc := psrc.pop.push { ← hiddenSource b psrc.pop f with graph := f.name.toString, coh := "" }
            continue
          let packed ← packedType b g dom
          comps := comps.push (par (packedVar f.name ++ " : " ++ packed ++ " → " ++ predAt j))
          names := names.push (packedVar f.name)
          -- the recursion's value at each of its children
          if f.value.isNone then
            recs := recs.push (par (recVar f.name ++ " : ∀ (_ir_p : " ++ packed ++ "), " ++ withParams b ("@" ++ motiveName b g) (motiveArgs b scope ++ #[sortValue b j, "(Mumi.IR.raise " ++ sigAt b g ++ " " ++ lt ++ " (children := _ir_children) " ++ sortValue b j ++ " " ++ par (app (packedVar f.name) #["_ir_p"]) ++ ")"])))
          let value (p : String) := predDecode j (app (packedVar f.name) #[p])
          if indexed b j then
            let sIdx ← semIdx b psrc j args
            let stmt := "∀ (_ir_p : " ++ packed ++ "), " ++ app (lambdaN dom (value "_ir_p" ++ "._ir_at = " ++ iMk b j sIdx)) (unpacked dom "_ir_p")
            comps := comps.push (par (cohboxVar f.name ++ " : ULift.{" ++ lvl ++ "} ((_ : " ++ stmt ++ ") ×' PUnit.{1})"))
            names := names.push (cohboxVar f.name)
            psrc := psrc.push { name := f.name, sem := ← lambda dom (trAt b j (par (cohboxVar f.name ++ ".down.1 " ++ packedValue dom)) (value (packedValue dom) ++ "._ir_val")), graph := f.name.toString, coh := "" }
          else
            psrc := psrc.push { name := f.name, sem := ← lambda dom (value (packedValue dom) ++ "._ir_val"), graph := f.name.toString }
          if f.hiddenArg then
            psrc := psrc.pop.push { ← hiddenSource b psrc.pop f with graph := f.name.toString, coh := "" }
        else
          comps := comps.push (par (boxVar f.name ++ " : ULift.{" ++ lvl ++ "} ((_ : " ++ (← semText b psrc f.type) ++ ") ×' PUnit.{1})"))
          names := names.push (boxVar f.name)
          boxes := boxes.push (f.name, ← parseTerm (boxVar f.name ++ ".down.1"))
      let node := "Mumi.IR.pack " ++ sigAt b g ++ " " ++ lt ++ " _ir_stage _ir_children " ++ sortValue b k ++ " " ++ tuple (tagName m ++ "." ++ c.name.toString) names
      -- the body: raise the fields, read the shape, rebuild the public fields, recurse, transport
      let (_, lets, src) ← unpackedFields b k c (fun p dom j => pure ("Mumi.IR.raise " ++ sigAt b g ++ " " ++ lt ++ " (children := _ir_children) " ++ sortValue b j ++ " " ++ par (app p #[packedValue dom])))
      let mut body := projLets mProj ++ lets ++ "let _ir_node := " ++ node ++ "\n  "
      -- the node's view is its fields by `view_pack`, an equation since the kernel renovation
      let viewPack := "Mumi.IR.view_pack " ++ sigAt b g ++ " _ir_stage _ir_children " ++ sortValue b k ++ " " ++ tuple (tagName m ++ "." ++ c.name.toString) names
      body := body ++ "let _ir_shape : " ++ (← shapeStmt b k ci mGood src "_ir_node") ++ " := cast (congrArg " ++ par (withParams b (shapeName m) (mGood ++ #["_ir_node"])) ++ " " ++ par viewPack ++ ") " ++ par (withParams b (shapeLemma m) (mGood ++ #["_ir_good"])) ++ "\n  "
      -- public fields and hypotheses
      let mut pubPairs : Array (Name × Syntax) := #[]
      let mut images := #[]
      let mut ihs := #[]
      let mut certAt := 1 + m.indices.size
      for f in c.fields do
        if isProofTarget b f.target then
          -- the proof the constructor was written with, off the shape; what
          -- follows may name it, in an index term
          let cert := "_ir_shape" ++ conj certAt
          certAt := certAt + 1
          images := images.push cert
          pubPairs := pubPairs.push (f.name, ← parseTerm cert)
        else if let some (j, args) := f.target then
          let args := if f.pubArgs.size ≥ args.size then f.pubArgs else args
          let pdom := f.domain.map fun x => { x with type := subst x.type pubPairs }
          let pargs ← ((if f.pubArgs.size ≥ args.size then f.pubArgs else args).map (subst · pubPairs)).mapM fun a => do text (← castIfLower a)
          let cert := "_ir_shape" ++ conj certAt
          certAt := certAt + 1
          body := body ++ "let " ++ pubVar f.name ++ " : " ++ (← forallS pdom (typeAt b j pargs)) ++ " := " ++ (← lambda pdom ("⟨" ++ applyDomain f.name.toString f.domain ++ ", " ++ applyDomain cert f.domain ++ "⟩")) ++ "\n  "
          -- a value of another engine is no part of this recursion: no hypothesis
          unless foreign b k j do
            let margs ← motiveArgsAt b j (args.map (subst · pubPairs))
            body := body ++ "let " ++ ihVar f.name ++ " : " ++ (← forallS pdom (app (motive b j) (pargs ++ #[applyDomain (pubVar f.name) pdom]))) ++ " := " ++ (← lambda pdom (app (recVar f.name) (#[packedValue f.domain, packTuple margs] ++ #[applyDomain cert f.domain]))) ++ "\n  "
            ihs := ihs.push (ihVar f.name)
          images := images.push (pubVar f.name)
          pubPairs := pubPairs.push (f.name, mkIdent (Name.mkSimple (pubVar f.name)))
        else
          images := images.push f.name.toString
      let ctor := ctorApp b k ci images
      -- the cast: for each index, the raw variable of the motive and the public term's raw half
      let mut castArgs := #[]
      let mut ei := 1
      for (x, t) in (pubIndicesOf b k).zip c.pubResult do
        let pt ← qualifyText b (x.member.map (·.1)) (subst t pubPairs)
        if x.proof then
          -- a proof: the motive's and the conclusion's, which is no conjunct of the shape
          castArgs := castArgs.push ("_ir_pf_" ++ x.name.toString) |>.push pt
          continue
        if x.member.isSome then
          castArgs := castArgs.push ("_ir_idx_" ++ x.name.toString) |>.push (par pt ++ ".val") |>.push ("_ir_shape" ++ conj ei) |>.push ("_ir_hx_" ++ x.name.toString) |>.push (par pt ++ ".property")
        else
          -- a plain index cast in lower mode (`mumi_cast%`), which the shape states as written
          let h := "_ir_shape" ++ conj ei
          let h := if (pt.splitOn "mumi_cast%").length > 1 then "(HEq.trans " ++ h ++ " (cast_heq _ _).symm)" else h
          castArgs := castArgs.push ("_ir_idx_" ++ x.name.toString) |>.push pt |>.push h
        ei := ei + 1
      body := body ++ withParams b ("@" ++ castName m) (motiveArgs b scope ++ castArgs ++ #["_ir_node", par ctor ++ ".val", "_ir_shape.1", "_ir_good", par ctor ++ ".property", app ("@" ++ minor b k ci) (images ++ ihs)])
      emitDefL "" (stepName m c ++ " " ++ common ++ " (_ir_stage : (Mumi.IR.model " ++ sigAt b g ++ ").Level) (_ir_children : ∀ _ir_j, " ++ lt ++ " _ir_j _ir_stage → Acc " ++ lt ++ " _ir_j) " ++ join comps ++ " " ++ join recs ++ " (_ir_p : " ++ mPacked ++ ") (_ir_good : " ++ atProj mProj (withParams b (goodName m) (mGood ++ #[par node])) ++ ") : " ++ atProj mProj (app (motive b k) (mPub ++ #["⟨" ++ node ++ ", _ir_good⟩"])) ++ " :=\n  " ++ body)
  -- the induction itself, and the public recursors
  let mut ss := #[]
  for k in scope do
    let m := b.members[k]!
    let mut cs := #[]
    for ci in [:m.ctors.size] do
      let c := m.ctors[ci]!
      let (pats, _, _) ← unpackedFields b k c (fun p _ _ => pure p)
      -- the values at the children, one per recursive field, in the description's order
      let mut ihPats := #[]
      for f in lowerFields b c do
        if let some (j, _) := f.target then
          unless foreign b k j do ihPats := ihPats.push (if f.value.isNone then recVar f.name else "_")
      let mut ihPat := "_"
      for x in ihPats.reverse do ihPat := "⟨" ++ x ++ ", " ++ ihPat ++ "⟩"
      cs := cs.push ("      | " ++ tuple (tagName m ++ "." ++ c.name.toString) pats ++ ", " ++ ihPat ++ " => " ++ withParams b ("@" ++ stepName m c) (motiveArgs b scope ++ minorArgs b scope ++ #["_ir_stage", "_ir_children"] ++ pats ++ ihPats.filter (· != "_")))
    ss := ss.push ("    | " ++ sortPat b k ++ " => match _ir_args, _ir_ihs with\n" ++ String.intercalate "\n" cs.toList)
  emitDefL "" (indName b g ++ " " ++ common ++ " : ∀ _ir_s _ir_a, Mumi.IR.Wf " ++ sigAt b g ++ " _ir_s _ir_a → " ++ withParams b ("@" ++ motiveName b g) (motiveArgs b scope ++ #["_ir_s", "_ir_a"]) ++ " :=\n  Mumi.IR.inductionW " ++ sigAt b g ++ " (C := " ++ withParams b ("@" ++ motiveName b g) (motiveArgs b scope) ++ ") (fun _ir_stage _ir_children _ir_sort _ir_args _ir_ihs =>\n    match _ir_sort with\n" ++ String.intercalate "\n" ss.toList ++ ")")
  for k in scope do
    let m := b.members[k]!
    let idx := pubIdxNames b k
    let margs ← motiveArgsAt b k ((pubIndicesOf b k).map fun x => mkIdent x.name)
    let common := (← pubParamsDecl b) ++ " " ++ (← motiveDecls b scope) ++ " " ++ (← minorDecls b true scope)
    -- a public value's well-foundedness, over the value itself: an argument nothing abstracts away
    emitL ("raw_def " ++ childWfName m ++ "Of " ++ (← paramsDecl b) ++ " " ++ (← pubArity b k) ++ " (_ir_self : " ++ typeAt b k idx ++ ") : Mumi.IR.Wf " ++ sigAt b g ++ " " ++ sortValue b k ++ " _ir_self.val := " ++ withParams b (childWfName m) #[par (withParams b (certName m) #["_ir_self"])])
    emitDefL "@[elab_as_elim] " (elimName b m "rec" ++ " " ++ common ++ " " ++ (← pubArity b k (implicit := true)) ++ " (_ir_self : " ++ typeAt b k idx ++ ") : " ++ app (motive b k) (idx ++ #["_ir_self"]) ++ " := " ++ withParams b ("@" ++ indName b g) (motiveArgs b scope ++ minorArgs b scope ++ #[sortValue b k, "_ir_self.val", par (withParams b (childWfName m ++ "Of") (idx ++ #["_ir_self"])), packTuple margs, "_ir_self.property"]))
where
  /-- A lambda over the binders' names alone. -/
  lambdaN (bs : Array Binder) (body : String) : String :=
    if bs.isEmpty then body else par ("fun " ++ join (bs.map fun x =>
      if x.info == .default then x.name.toString else "{" ++ x.name.toString ++ "}") ++ " => " ++ body)
  /-- The arguments the motive at carrier `j` takes at public index terms:
  `.val` and `.property` of an index of carrier type, the value of a plain one. -/
  motiveArgsAt (b : Block) (j : Nat) (args : Array Syntax) : CommandElabM (Array String) := do
    let mut out := #[]
    for (y, t) in (pubIndicesOf b j).zip args do
      if y.proof then out := out.push (← text t)
      else if let some (i, _) := y.member then
        let t ← qualifyText b (some i) t
        out := out.push (par t ++ ".val") |>.push (par t ++ ".property")
      else out := out.push (← text (← castIfLower t))
    return out

/-- A `Prop` member's minor premise at the written universe, public and as
the certificates' recursor takes it.  The latter is a proof, so it is closed
by tactic: the equations pinning hidden conclusion fields substituted, the
written minor premise applied at the public values of the fields, and a
hypothesis at the certificates of its field's indices. -/
private def lowerPropMinor (b : Block) (j ci : Nat) (ihs : Bool) (conclName : String) : CommandElabM (String × String) := do
  let m := b.members[j]!
  let c := m.ctors[ci]!
  let pub ← propMinorPub b j ci ihs conclName
  -- the certificate's arguments, a hypothesis per certificate among them, the arity's certificates
  let r ← rawFields b c (forGood := true)
  let ihNames := (r.names.filter fun (_, kind) => kind == .cert || kind == .proof).map fun (n, kind) =>
    if kind == .proof then "_ir_ih_" ++ n else "_"
  let (comps, _, _) ← pubTele b j
  let hxs := (comps.filter fun (n, _) => n.startsWith "_ir_hx_" || n.startsWith "_ir_pf_").map (·.1)
  let binders := r.names.map (·.1) ++ (if ihs then ihNames else #[]) ++ hxs
  let mut pubPairs : Array (Name × Syntax) := #[]
  let mut lets := ""
  let mut images := #[]
  let mut ihImages := #[]
  for f in c.fields do
    if let some (k, args) := f.target then
      let pdom := f.domain.map fun x => { x with type := subst x.type pubPairs }
      if b.members[k]!.prop then
        images := images.push f.name.toString
        if ihs then
          -- the certificates of its indices and the proofs among them, in order
          let mut certs := #[]
          let pargs := if f.pubArgs.size ≥ args.size then f.pubArgs else args
          for (y, t) in (pubIndicesOf b k).zip (pargs.map (subst · pubPairs)) do
            if y.proof then certs := certs.push (← qualifyText b (y.member.map (·.1)) t)
            else if let some (i, _) := y.member then certs := certs.push (par (← qualifyText b (some i) t) ++ ".property")
          ihImages := ihImages.push (← lambda pdom (applyTo (applyDomain (ihVar f.name) f.domain) certs))
      else
        let pargs ← ((if f.pubArgs.size ≥ args.size then f.pubArgs else args).map (subst · pubPairs)).mapM text
        lets := lets ++ "let " ++ pubVar f.name ++ " : " ++ (← forallS pdom (typeAt b k pargs)) ++ " := " ++ (← lambda pdom ("⟨" ++ applyDomain f.name.toString f.domain ++ ", " ++ applyDomain (hVar f.name) f.domain ++ "⟩")) ++ "\n      "
        images := images.push (pubVar f.name)
        pubPairs := pubPairs.push (f.name, mkIdent (Name.mkSimple (pubVar f.name)))
    else images := images.push f.name.toString
  let eqs := (r.names.filter (·.2 == .eq)).map (·.1)
  let substs := if eqs.isEmpty then "" else "subst " ++ join eqs ++ "; "
  let body := "by " ++ substs ++ "exact\n      " ++ lets ++ app ("@" ++ propMinor b j ci) (images ++ (if ihs then ihImages else #[]))
  let g := if binders.isEmpty then par body else untypedLambda binders body
  return (pub, g)

/-- The `Prop` members' recursors and `casesOn` at the written universe, from
the certificates' joint recursor: a data member's certificate at the motive
`True`, a `Prop` member's at its public motive under the certificates of its
indices, which make the public values of those. -/
private def emitLowerPropRec (b : Block) : CommandElabM Unit := do
  -- the recursors into `Prop` under a name of their own where large ones are public
  let bn : Block := b.forProp
  let ps ← pubParamsDecl b
  let props := propMembers b
  let mut motives := #[]
  for j in props do
    motives := motives.push ("{" ++ propMotive b j ++ " : ∀ " ++ (← pubArity b j) ++ " (_ir_self : " ++ typeAt b j (pubIdxNames b j) ++ "), Prop}")
  let gmotive (k : Nat) (name : String) : CommandElabM String := do
    let (comps, pub, _) ← pubTele b k
    let hyps := (comps.filter fun (n, _) => n.startsWith "_ir_hx_" || n.startsWith "_ir_pf_").map fun (n, t) => par (n ++ " : " ++ t)
    let value := app name (pub ++ #["_ir_h"])
    return untypedLambda (rawArityNames b k ++ #["_ir_h"]) (if hyps.isEmpty then value else "∀ " ++ join hyps ++ ", " ++ value)
  let mut gargs := pArgs b
  for k in [:b.members.size] do
    if b.members[k]!.prop then gargs := gargs.push (← gmotive k (propMotive b k))
    else gargs := gargs.push (untypedLambda (rawArityNames b k ++ #["_ir_a", "_ir_h"]) "True")
  let mut minors := #[]
  for k in [:b.members.size] do
    for ck in [:b.members[k]!.ctors.size] do
      if b.members[k]!.prop then
        let (pub, g) ← lowerPropMinor b k ck true (propMotive b k)
        minors := minors.push pub
        gargs := gargs.push g
      else
        let r ← rawFields b b.members[k]!.ctors[ck]! (forGood := true)
        let certs := r.names.filter fun (_, kind) => kind == .cert || kind == .proof
        gargs := gargs.push (untypedLambda ((r.names ++ certs).map fun _ => "_") "trivial")
  for j in props do
    let m := b.members[j]!
    let idx := pubIdxNames b j
    let gIdx ← goodIdxPub b j (m.indices.map fun x => mkIdent x.name)
    -- the certificates of the major's indices and the proofs among them, in order
    let certs := (pubIndicesOf b j).filterMap fun x =>
      if x.proof then some x.name.toString
      else if x.member.isSome then some (x.name.toString ++ ".property") else none
    let attrs := if props.size == 1 then "@[elab_as_elim, induction_eliminator] " else "@[elab_as_elim] "
    emitL (elimAttrs bn attrs ++ "theorem " ++ elimName bn m "rec" ++ " " ++ ps ++ " " ++ join motives ++ " " ++ join minors ++ " " ++ (← pubArity b j (implicit := true)) ++ " (_ir_self : " ++ typeAt b j idx ++ ") : " ++ app (propMotive b j) (idx ++ #["_ir_self"]) ++ " := " ++ app ("@" ++ goodName m ++ ".rec") (gargs ++ gIdx ++ #["_ir_self"] ++ certs))
    let mot := "{motive : ∀ " ++ (← pubArity b j) ++ " (_ir_self : " ++ typeAt b j idx ++ "), Prop}"
    let mut cminors := #[]
    let mut cgminors := #[]
    for ci in [:m.ctors.size] do
      let (pub, g) ← lowerPropMinor b j ci false "motive"
      cminors := cminors.push pub
      cgminors := cgminors.push g
    emitL (elimAttrs bn "@[elab_as_elim, cases_eliminator] " ++ "theorem " ++ elimName bn m "casesOn" ++ " " ++ ps ++ " " ++ mot ++ " " ++ join cminors ++ " " ++ (← pubArity b j (implicit := true)) ++ " (_ir_self : " ++ typeAt b j idx ++ ") : " ++ app "motive" (idx ++ #["_ir_self"]) ++ " := " ++ app ("@" ++ goodName m ++ ".casesOn") (pArgs b ++ #[← gmotive j "motive"] ++ gIdx ++ #["_ir_self"] ++ cgminors ++ certs))

/-- A minor premise of the induction over everything as the certificates'
recursor takes it, as `lowerPropMinor` with the hypotheses at the fields of
carrier type kept. -/
private def lowerAllMinor (b : Block) (j ci : Nat) : CommandElabM String := do
  let m := b.members[j]!
  let c := m.ctors[ci]!
  let r ← rawFields b c (forGood := true)
  let ihNames := (r.names.filter fun (_, kind) => kind == .cert || kind == .proof).map fun (n, _) => "_ir_ih_" ++ n
  let (comps, _, _) ← pubTele b j
  let hxs := (comps.filter fun (n, _) => n.startsWith "_ir_hx_" || n.startsWith "_ir_pf_").map (·.1)
  let binders := r.names.map (·.1) ++ ihNames ++ hxs
  let mut pubPairs : Array (Name × Syntax) := #[]
  let mut lets := ""
  let mut images := #[]
  let mut ihImages := #[]
  for f in c.fields do
    if let some (k, args) := f.target then
      let pdom := f.domain.map fun x => { x with type := subst x.type pubPairs }
      -- the certificates of its indices and the proofs among them, in order
      let mut certs := #[]
      let pargs := if f.pubArgs.size ≥ args.size then f.pubArgs else args
      for (y, t) in (pubIndicesOf b k).zip (pargs.map (subst · pubPairs)) do
        if y.proof then certs := certs.push (← qualifyText b (y.member.map (·.1)) t)
        else if let some (i, _) := y.member then certs := certs.push (par (← qualifyText b (some i) t) ++ ".property")
      if b.members[k]!.prop then
        images := images.push f.name.toString
        ihImages := ihImages.push (← lambda pdom (applyTo (applyDomain ("_ir_ih_" ++ f.name.toString) f.domain) certs))
      else
        ihImages := ihImages.push (← lambda pdom (applyTo (applyDomain ("_ir_ih_" ++ hVar f.name) f.domain) certs))
        let pargs ← ((if f.pubArgs.size ≥ args.size then f.pubArgs else args).map (subst · pubPairs)).mapM text
        lets := lets ++ "let " ++ pubVar f.name ++ " : " ++ (← forallS pdom (typeAt b k pargs)) ++ " := " ++ (← lambda pdom ("⟨" ++ applyDomain f.name.toString f.domain ++ ", " ++ applyDomain (hVar f.name) f.domain ++ "⟩")) ++ "\n      "
        images := images.push (pubVar f.name)
        pubPairs := pubPairs.push (f.name, mkIdent (Name.mkSimple (pubVar f.name)))
    else images := images.push f.name.toString
  let eqs := (r.names.filter (·.2 == .eq)).map (·.1)
  let substs := if eqs.isEmpty then "" else "subst " ++ join eqs ++ "; "
  let body := "by " ++ substs ++ "exact\n      " ++ lets ++ app ("@" ++ propMinor b j ci) (images ++ ihImages)
  return if binders.isEmpty then par body else untypedLambda binders body

/-- The induction over everything at the written universe: the certificates'
recursor, each member's at its public motive. -/
private def emitLowerAllRec (b : Block) : CommandElabM Unit := do
  let ps ← pubParamsDecl b
  let members := Array.range b.members.size
  let mut motives := #[]
  for k in members do
    motives := motives.push ("{" ++ allMotive k ++ " : ∀ " ++ (← pubArity b k) ++ " (_ir_self : " ++ typeAt b k (pubIdxNames b k) ++ "), Prop}")
  let mut gargs := pArgs b
  for k in members do
    let (comps, pub, _) ← pubTele b k
    let hyps := (comps.filter fun (n, _) => n.startsWith "_ir_hx_" || n.startsWith "_ir_pf_").map fun (n, t) => par (n ++ " : " ++ t)
    let (binders, major) := if b.members[k]!.prop then (rawArityNames b k ++ #["_ir_h"], "_ir_h")
      else (rawArityNames b k ++ #["_ir_a", "_ir_h"], "⟨_ir_a, _ir_h⟩")
    let value := app (allMotive k) (pub ++ #[major])
    gargs := gargs.push (untypedLambda binders (if hyps.isEmpty then value else "∀ " ++ join hyps ++ ", " ++ value))
  for k in members do
    for ck in [:b.members[k]!.ctors.size] do
      gargs := gargs.push (← lowerAllMinor b k ck)
  let mut minors := #[]
  for k in members do
    for ck in [:b.members[k]!.ctors.size] do
      minors := minors.push (← allMinorPub b k ck)
  for k in members do
    let m := b.members[k]!
    let idx := pubIdxNames b k
    let gIdx ← goodIdxPub b k (m.indices.map fun x => mkIdent x.name)
    let certs := (pubIndicesOf b k).filterMap fun x =>
      if x.proof then some x.name.toString
      else if x.member.isSome then some (x.name.toString ++ ".property") else none
    let major := if m.prop then #["_ir_self"] else #["_ir_self.val", "_ir_self.property"]
    emitL ("theorem " ++ elimName b m "recAll" ++ " " ++ ps ++ " " ++ join motives ++ " " ++ join minors ++ " " ++ (← pubArity b k (implicit := true)) ++ " (_ir_self : " ++ typeAt b k idx ++ ") : " ++ app (allMotive k) (idx ++ #["_ir_self"]) ++ " := " ++ app ("@" ++ goodName m ++ ".rec") (gargs ++ gIdx ++ major ++ certs))

/-- The engines: the data members by universe, each group in an order every
carrier's fields and indices of carrier type come before it -- a carrier's
are at its universe or below, so there is one. -/
private def lowerGroups (b : Block) : CommandElabM (Array (Array Nat)) := do
  let mut groups : Array (String × Array Nat) := #[]
  for k in dataMembers b do
    let l := b.members[k]!.level
    if let some gi := groups.findIdx? (·.1 == l) then groups := groups.modify gi fun (l, ms) => (l, ms.push k)
    else groups := groups.push (l, #[k])
  let n := groups.size
  let names (a c : Nat) : Bool := groups[a]!.2.any fun k =>
    let m := b.members[k]!
    (m.indices.any fun x => x.member.any fun (j, _) => groups[c]!.2.contains j) ||
    (m.ctors.any fun ct => ct.fields.any fun f => f.target.any fun (j, _) => groups[c]!.2.contains j)
  let mut order := #[]
  let mut placed := Array.replicate n false
  for _ in [:n] do
    for a in [:n] do
      if !placed[a]! && (Array.range n).all (fun c => c == a || placed[c]! || !names a c) then
        placed := placed.set! a true
        order := order.push a
  unless order.size == n do
    throwError "Carriers in different universes name one another in their fields or indices both ways, which no universe allows"
  return order.map (groups[·]!.2)

/-! ## Large elimination

Lean lets a proposition eliminate into any sort when it is a syntactic
subsingleton: one constructor, whose fields are proofs or appear in its
indices -- `Acc`, `Eq`.  A `Prop` member of a block is a predicate of the
encoding, declared in one `mutual` with the others, which Lean never lets
eliminate large; so the member is declared once more on its own after the
block, its *shadow* `_ir_P_Large`, with the same constructor at the public
types, and Lean's kernel decides.  Where it allows it, the two are equivalent
(`P.toLarge`, `P.ofLarge`, each by the other's recursor into `Prop`) and
`P.induct` and `P.casesD` are the shadow's, at the motive read through `P.ofLarge`:
proof irrelevance makes that the motive at the proof itself, and `P.rec` is the
block's one recursion, into `Prop`, as a `mutual` of more than one type has it.  Its
rule at the constructor is an equation.  A decoder over a `Prop` member is
defined after the block by that recursor, and is refused over any other
member: equal proofs could decode differently. -/

private def shadowName (m : Member) := aux m.name "_Large"

/-- The single `Prop` member with a single constructor that could eliminate
into any sort, if there is one. -/
private def largeCandidate (b : Block) : Option Nat :=
  match propMembers b with
  | #[j] => if b.members[j]!.ctors.size == 1 then some j else none
  | _ => none

/-- Whether the shadow's constructor keeps field `x` of `Prop` member `j`'s at its own type, a proof
of the member: what comes after names it, as `Good (.suc a k)` does `k : Good a`, and the shadow is
no proof of the member yet.  The hypothesis at it is then that of a field of its own at the shadow. -/
private def keptInShadow (b : Block) (j x : Nat) : Bool :=
  let c := b.members[j]!.ctors[0]!
  let f := c.fields[x]!
  f.target.any (·.1 == j) && (c.pubResult.any (mentionsPrefix · f.name) ||
    (c.fields.extract (x + 1) c.fields.size).any fun g => mentionsPrefix g.type f.name)

/-- The shadow's own field beside one it keeps. -/
private def shadowTwin (f : Field) : String := "_ir_large_" ++ f.name.toString

/-- Declares the shadow of `Prop` member `j`, and whether Lean lets it
eliminate into any sort. -/
private def declareShadow (b : Block) (j : Nat) : CommandElabM Bool := do
  let m := b.members[j]!
  let c := m.ctors[0]!
  let sh := shadowName m
  let rename (t : String) := (renameToken t ("@" ++ m.name.toString) ("@" ++ sh)).replace "@@" "@"
  let rename (t : String) := renameToken (rename t) m.name.toString sh
  let mut fields := #[]
  for x in [:c.fields.size] do
    let f := c.fields[x]!
    if keptInShadow b j x then
      fields := fields.push (par (f.name.toString ++ " : " ++ (← text f.type)))
      fields := fields.push (par (shadowTwin f ++ " : " ++ rename (← text f.type)))
    else fields := fields.push (par (f.name.toString ++ " : " ++ rename (← text f.type)))
  let result ← c.pubResult.mapM resultText
  let arity ← pubArity b j
  let ty := if arity.isEmpty then "Prop" else "∀ " ++ arity ++ ", Prop"
  emit ("set_option inductive.autoPromoteIndices false in
inductive " ++ sh ++ " " ++ (← carrierParamsDecl b) ++ " : " ++ ty ++ " where\n  | " ++ c.name.toString ++ " " ++
    join fields ++ " : " ++ withParams b ("@" ++ sh) result)
  let ns ← getCurrNamespace
  let some ind := (← getEnv).find? (ns ++ sh.toName) | return false
  let some rec := (← getEnv).find? (ns ++ sh.toName ++ `rec) | return false
  return rec.levelParams.length > ind.levelParams.length

/-- The fields of the single constructor of `Prop` member `j` as the member's takes them, from the
shadow's: a recursive one through `conv`, the others, and one the shadow keeps, as they are. -/
private def memberFields (b : Block) (j : Nat) (conv : Field → CommandElabM String) : CommandElabM (Array String) := do
  let c := b.members[j]!.ctors[0]!
  (Array.range c.fields.size).mapM fun x => do
    let f := c.fields[x]!
    if f.target.any (·.1 == j) && !keptInShadow b j x then conv f else return f.name.toString

/-- And as the shadow's takes them, from the member's: one it keeps as it is and through `conv`. -/
private def shadowFields (b : Block) (j : Nat) (conv : Field → CommandElabM String) : CommandElabM (Array String) := do
  let c := b.members[j]!.ctors[0]!
  let mut out := #[]
  for x in [:c.fields.size] do
    let f := c.fields[x]!
    if !f.target.any (·.1 == j) then out := out.push f.name.toString
    else
      if keptInShadow b j x then out := out.push f.name.toString
      out := out.push (← conv f)
  return out

/-- The equivalence with the shadow, and the eliminators into any sort. -/
private def emitLarge (b : Block) (j : Nat) : CommandElabM Unit := do
  let m := b.members[j]!
  let c := m.ctors[0]!
  let sh := shadowName m
  let pubPs ← pubParamsDecl b
  let ps ← paramsDecl b
  let pa := pArgs b
  let idx := pubIdxNames b j
  let arityI ← pubArity b j (implicit := true)
  let self := "(_ir_self : " ++ typeAt b j idx ++ ")"
  let shadowAt (xs : Array String) := withParams b ("@" ++ sh) xs
  let recursive := c.fields.filter fun f => f.target.any (·.1 == j)
  let ihNames := recursive.map (ihVar ·.name)
  -- one way by the member's own recursion into `Prop`, the other by the shadow's
  let toFields ← shadowFields b j fun f => pure (ihVar f.name)
  let fromFields ← memberFields b j fun f => pure (ihVar f.name)
  -- the shadow's fields, as its cases bind them
  let shadowNames := (Array.range c.fields.size).flatMap fun x =>
    let f := c.fields[x]!
    if keptInShadow b j x then #[f.name.toString, shadowTwin f] else #[f.name.toString]
  emit ("theorem " ++ m.name.toString ++ ".toLarge " ++ pubPs ++ " " ++ arityI ++ " " ++ self ++ " : " ++ shadowAt idx ++ " := " ++
    app ("@" ++ elimName b.forProp m "rec")
      (pa ++ #[untypedLambda (idx ++ #["_"]) (shadowAt idx),
        untypedLambda (fieldBinders c ++ ihNames) (app ("@" ++ sh ++ "." ++ c.name.toString) (pa ++ toFields))] ++ idx ++ #["_ir_self"]))
  emit ("theorem " ++ m.name.toString ++ ".ofLarge " ++ pubPs ++ " " ++ arityI ++ " (_ir_self : " ++ shadowAt idx ++ ") : " ++ typeAt b j idx ++ " := " ++
    app ("@" ++ sh ++ ".rec")
      (pa ++ #[untypedLambda (idx ++ #["_"]) (typeAt b j idx),
        untypedLambda (shadowNames ++ ihNames) (ctorApp b j 0 fromFields)] ++ idx ++ #["_ir_self"]))
  -- the eliminators: the shadow's at the motive read back through `ofLarge`
  let mot := "{motive : ∀ " ++ (← pubArity b j) ++ " (_ir_self : " ++ typeAt b j idx ++ "), Sort _ir_elim}"
  let back := untypedLambda (idx ++ #["_ir_h"]) (app "motive" (idx ++ #[app (m.name.toString ++ ".ofLarge") #["_ir_h"]]))
  let ofFields ← memberFields b j fun f => lambda f.domain (app (m.name.toString ++ ".ofLarge") #[applyDomain f.name.toString f.domain])
  let minorName := propMinor b j 0
  let recMinor := untypedLambda (shadowNames ++ ihNames) (app ("@" ++ minorName) (ofFields ++ ihNames))
  let toMajor := app (m.name.toString ++ ".toLarge") #["_ir_self"]
  emitDef (elimAttrs (b.forProp false) "@[elab_as_elim, induction_eliminator] ") (elimName (b.forProp false) m "rec" ++ " " ++ pubPs ++ " " ++ mot ++ " " ++
    (← propMinorPub b j 0 true "motive") ++ " " ++ arityI ++ " " ++ self ++ " : " ++ app "motive" (idx ++ #["_ir_self"]) ++ " := " ++
    app ("@" ++ sh ++ ".rec") (pa ++ #[back, recMinor] ++ idx ++ #[toMajor]))
  emitDef (elimAttrs (b.forProp false) "@[elab_as_elim, cases_eliminator] ") (elimName (b.forProp false) m "casesOn" ++ " " ++ pubPs ++ " " ++ mot ++ " " ++ arityI ++ " " ++ self ++ " " ++
    (← propMinorPub b j 0 false "motive") ++ " : " ++ app "motive" (idx ++ #["_ir_self"]) ++ " := " ++
    app ("@" ++ sh ++ ".casesOn") (pa ++ #[back] ++ idx ++ #[toMajor, untypedLambda shadowNames (app ("@" ++ minorName) ofFields)]))
  -- the rule: the shadow's at the constructor.  In two steps, each `rfl`: the recursion at any proof is
  -- the shadow's at any of its, one being any other, and the shadow's own rule at its constructor (a rewrite of
  -- the major would take any proof at that index for it, a recursive field's among them)
  let result ← c.pubResult.mapM resultText
  let recAt (i : Array String) (t : String) := app ("@" ++ elimName (b.forProp false) m "rec") (pa ++ #["motive", minorName] ++ i ++ #[t])
  let mut ihs := #[]
  for f in recursive do
    let some (_, args) := f.target | continue
    let args := if f.pubArgs.size ≥ args.size then f.pubArgs else args
    ihs := ihs.push (← lambda f.domain (recAt (← args.mapM text) (applyDomain f.name.toString f.domain)))
  let toShadow ← shadowFields b j fun f => lambda f.domain (app (m.name.toString ++ ".toLarge") #[applyDomain f.name.toString f.domain])
  let lhs := recAt result (ctorApp b j 0 (fieldNames c))
  let shMk := app ("@" ++ sh ++ "." ++ c.name.toString) (pa ++ toShadow)
  emit ("theorem " ++ elimName (b.forProp false) m "rec" ++ "_" ++ c.name.toString ++ " " ++ ps ++ " " ++ mot ++ " " ++
    (← propMinorPub b j 0 true "motive") ++ " " ++ (← fieldsDecl c) ++ " : " ++ lhs ++ " = " ++ app ("@" ++ minorName) (fieldNames c ++ ihs) ++
    " := by\n  have _ir_h : ∀ (_ir_w : " ++ typeAt b j (result.map par) ++ ") (_ir_z : " ++ shadowAt (result.map par) ++ "), " ++
    recAt (result.map par) "_ir_w" ++ " = " ++
    app ("@" ++ sh ++ ".rec") (pa ++ #[back, recMinor] ++ result.map par ++ #["_ir_z"]) ++ " := fun _ _ => rfl" ++
    "\n  exact (_ir_h " ++ ctorApp b j 0 (fieldNames c) ++ " " ++ shMk ++ ").trans rfl")

/-- `s` with each call of decoder `d` at a recursive field `f` (or `f` applied)
read as `f`'s hypothesis (applied the same). -/
private partial def recCalls (d : Name) (recursive : Array Name) (s : Syntax) : Syntax := Id.run do
  let (h, args) := unapp s
  if same h d && !args.isEmpty then
    let (x, ys) := unapp args.back!
    if let some f := recursive.find? (fun f => same x f) then
      let ih := mkIdent (Name.mkSimple (ihVar f))
      return if ys.isEmpty then ih else mkNode ``Parser.Term.app #[ih, mkNullNode ys]
  match s with
  | .node info k xs => .node info k (xs.map (recCalls d recursive))
  | _ => s

/-- The decoders over `Prop` member `j`, by its recursor into any sort. -/
private def emitPropDecoders (b : Block) (j : Nat) : CommandElabM Unit := do
  let m := b.members[j]!
  let c := m.ctors[0]!
  let pa := pArgs b
  let ps ← paramsDecl b
  for d in b.propDecoders do
    let dargs := d.params.map fun p => if p.anon then p.argText else p.name.toString
    let idxNames := d.idx.map (·.name.toString)
    let motive := untypedLambda (idxNames ++ #[d.major.toString]) (par (← text d.result))
    -- a recursive call at a recursive field is that field's hypothesis
    let recursive := c.fields.filter fun f => f.target.any (·.1 == j)
    let clause := recCalls d.name (recursive.map (·.name)) d.clauses[0]!
    let minor := untypedLambda (fieldBinders c ++ recursive.map (ihVar ·.name)) (par (← text clause))
    emitDef (d.doc ++ "") (d.name.toString ++ " " ++ (← decParamsDecl d) ++ " " ++ join (← d.idx.mapM fieldDecl) ++ " : " ++
      (← decoderTail d) ++ " := fun _ir_self => " ++
      app ("@_root_." ++ ((← getCurrNamespace) ++ (elimName (b.forProp false) m "rec").toName).toString) (pa ++ #[motive, minor] ++ idxNames ++ #["_ir_self"]))
    let result ← c.pubResult.mapM resultText
    let name := d.name.toString ++ "_" ++ c.name.toString
    emit ("theorem " ++ name ++ " " ++ ps ++ " " ++ (← fieldsDecl c) ++ " : " ++
      app ("@" ++ d.name.toString) (dargs ++ result ++ #[ctorApp b j 0 (fieldNames c)]) ++ " = " ++ par (← text d.clauses[0]!) ++
      " := by\n  conv => lhs; simp only [" ++ d.name.toString ++ ", _root_." ++ ((← getCurrNamespace) ++ (elimName (b.forProp false) m "rec" ++ "_" ++ c.name.toString).toName).toString ++ "]")

/-- Large elimination for the block's `Prop` member, where Lean allows it, and
the decoders over it, which need it; what has to come before the member's own
recursor into `Prop`, whose public name it then leaves to the large one. -/
private def prepareLarge (b : Block) : CommandElabM Block := do
  if let some j := largeCandidate b then
    if ← declareShadow b j then return { b with propPrefix := "_prop_" }
  if let some d := b.propDecoders[0]? then
    let m := b.members[d.target]!
    throwError "A decoder may recurse over the `Prop` member `{m.name}` only if it is a subsingleton, as Lean would let it eliminate into any sort: one constructor, whose fields are proofs or appear in its indices. Over `{m.name}`, equal proofs could decode differently"
  return b

/-- After the member's recursor into `Prop`: the large one and the decoders. -/
private def finishLarge (b : Block) : CommandElabM Unit := do
  if b.propPrefix.isEmpty then return
  let some j := largeCandidate b | return
  emitLarge b j
  emitPropDecoders b j

/-- Whether the block's eliminators are to be the one recursion over all of it,
which the encoding's are not: a block with a `Prop` member, whose proofs the
encoding recurses over apart, or with carriers at several universes, whose
recursions it splits; but not a nested one's denesting (whose eliminators are
restated over the originals).  A `Prop` member that may eliminate into any sort joins
the one recursion like any other, as a `mutual` of more than one type has it, and its
large recursor goes by `P.induct`. -/
private def internalFor (b : Block) (deferred : Bool) : Bool :=
  let levels := (b.members.filter (!·.prop)).map (·.level)
  b.elimPrefix.isEmpty &&
    (deferred || b.members.any (·.prop) || levels.any (· != levels[0]!))

/-- A datum of a `Prop` constructor that its conclusion does not name, which is reached only by the
induction over everything. -/
private def unnamedDatum (b : Block) : Bool :=
  b.members.any fun m => m.prop && m.ctors.any fun c => c.fields.any fun f =>
    (dataTarget b f).isSome && !c.result.any (mentions · #[f.name])

/-! ## Equations between carriers

A field `(h : x = y)` between values of a carrier `A` nests the block inside `Eq`, and is read as
any nesting is, through a copy: a `Prop` member `E : A → A → Prop` with `refl (x : A) : E x x`
(`denestEquations`).  The block is elaborated with that, the constructors that take an equation under
hidden names, and what is published is stated over `=`: `E x y` and `x = y` are one another by
`E.ofOrig` and `E.toOrig`, and being propositions, to the kernel a statement over one is a statement
over the other read through them (`Mumi.restateOverOriginals`).  The recursor's motive at `Eq` is
displayed, as at any `Prop` member: `motive_2 : (x : A) → motive_1 x → (a : A) → motive_1 a → x = a →
Prop`.  Its minor premise names `x` twice, so where `A` has a higher-order field the recursor takes
`funext` (`Mumi.Displayed`). -/

/-- What `denestEquations` did to a block: the copies of `Eq`, each with the carrier it is at, and
the constructors with an equation, declared as `_nested_c`. -/
structure Equations where
  copies : Array (Name × Name)
  ctors : Array (Name × Name)
  deriving Inhabited

/-- The equations of the block being elaborated, until its recursor is published. -/
initialize equations : IO.Ref (Option Equations) ← IO.mkRef none

/-- What the eliminators of a nested block are published under, with equations still to be read in
their copies' place: a prefix of their names, and the recursions that have it, the data's first. -/
initialize overEquations : IO.Ref (Array Name) ← IO.mkRef #[]

def overPrefix : String := "_eq_over_"

open Lean.Meta in
/-- `E x y` and `x = y`, for each copy of `Eq`; the copies' case splits are `E.<elim>casesOn`. -/
private def bridgeEquations (eqs : Equations) (ns : Name) (np : Nat) (elim : String) : TermElabM Unit := do
  for (e, _) in eqs.copies do
    let e := ns ++ e
    let info ← getConstInfo e
    let us := info.levelParams.map mkLevelParam
    let (ofT, ofV, toT, toV) ← forallTelescope info.type fun xs _ => do
      let x := xs[xs.size - 2]!
      let a := xs[xs.size - 1]!
      let ex := mkAppN (Lean.mkConst e us) xs
      let eq ← mkEq x a
      let front := xs.pop
      let refl := mkAppN (Lean.mkConst (e ++ `refl) us) front
      let ofV ← withLocalDeclD `h eq fun h => do
        let mot ← mkLambdaFVars #[a] ex
        mkLambdaFVars (xs.push h) (← mkEqNDRec mot refl h)
      let toV ← withLocalDeclD `h ex fun h => do
        let ci ← getConstInfo (e ++ Name.mkSimple (elim ++ "casesOn"))
        let lvls := ci.levelParams.map fun l => if info.levelParams.contains l then mkLevelParam l else .zero
        let cases := mkAppN (Lean.mkConst ci.name lvls) (xs.extract 0 np)
        let .forallE _ mty _ _ ← whnf (← inferType cases) | throwError "`{ci.name}` has no motive"
        let mot ← forallTelescope mty fun zs _ => do
          mkLambdaFVars zs (← mkEq zs[zs.size - 3]! zs[zs.size - 2]!)
        -- the minor premise is first or last, as the eliminator is into `Prop` or any sort
        let mut e := mkApp cases mot
        let mut rest := ((xs.extract np xs.size).push h).toList
        for _ in [:xs.size - np + 2] do
          let .forallE _ d _ _ ← whnf (← inferType e) | throwError "`{ci.name}` takes too little"
          let atMajor ← match rest with
            | y :: _ => Lean.Meta.isDefEq d (← inferType y)
            | [] => pure false
          if atMajor then
            e := mkApp e rest.head!
            rest := rest.tail!
          else
            e := mkApp e (← forallTelescope d fun zs _ => do mkLambdaFVars zs (← mkEqRefl zs.back!))
        mkLambdaFVars (xs.push h) e
      return (← mkForallFVars xs (← mkArrow eq ex), ofV, ← mkForallFVars xs (← mkArrow ex eq), toV)
    for (s, type, value) in [(`ofOrig, ofT, ofV), (`toOrig, toT, toV)] do
      addDeclNamed (.thmDecl { name := e ++ s, levelParams := info.levelParams, type, value })
open Lean.Meta in
/-- The block `inp` published over the equations `eqs`, the copies of `Eq` being members of it. -/
private def publishOverEquations (eqs : Equations) (ns : Name) (inp : Mumi.Displayed.Input)
    (eqns : Array (Name × Name)) : TermElabM Unit := do
  let hide (n : Name) : Name := n.getPrefix ++ Name.mkSimple ("_nested_" ++ n.getString!)
  let np := inp.numParams
  let isCopy (n : Name) : Bool := eqs.copies.any fun (e, _) => ns ++ e == n
  -- the members written come before the copies, as before any nesting: a `Prop` member may be in
  -- a component after theirs
  let all := inp.members
  let perm := (Array.range all.size).filter (!isCopy all[·]!.name) ++
    (Array.range all.size).filter (isCopy all[·]!.name)
  let members : Array Mumi.Displayed.Member := perm.map fun k =>
    let m := all[k]!
    -- a proposition's, left out, is every proposition in the order there was
    let scope := if m.prop && m.scope.isEmpty then (Array.range all.size).filter (all[·]!.prop) else m.scope
    { m with scope := scope.map fun j => (perm.idxOf? j).getD j }
  let inp := { inp with members, allOrder := (Array.range all.size).map fun j => (perm.idxOf? j).getD j }
  bridgeEquations eqs ns np inp.internal
  -- the constructors, each taking the equation
  let held := eqs.ctors.map fun (m, c) => (hide (ns ++ m ++ c), ns ++ m ++ c)
  for (h, pub) in held do Mumi.restateCtor h pub
  -- the recursion over the copies, and that over the equations
  let levels ← inp.members.foldlM (init := []) fun ls m => do
    return (← getConstInfo m.name).levelParams.foldl (fun ls l => if ls.contains l then ls else ls ++ [l]) ls
  let written := inp.members.filter (!isCopy ·.name)
  let some first := written[0]? | return
  let copyAt (n : Name) : Nat := ((eqs.copies.findIdx? fun (e, _) => ns ++ e == n).getD 0) + 1
  let over := { inp with members := inp.members.map fun m => { m with
    out := m.name ++ `_copy_rec
    minorNames := m.ctors.map fun c =>
      let s := c.getString!
      Name.mkSimple (if s.startsWith "_nested_" then (s.drop "_nested_".length).toString else s) } }
  unless ← Mumi.Displayed.buildJoint over do
    throwError "IR prototype could not build the recursor over the equations between carriers"
  let mut done := #[]
  for m in inp.members.filter (!·.prop) ++ inp.members.filter (·.prop) do
    let src := m.name ++ `_copy_rec
    let dst := if isCopy m.name then first.name ++ Name.mkSimple ("rec_" ++ toString (copyAt m.name)) else m.name ++ `rec
    Mumi.restateOverOriginals held levels src dst (done := done)
    done := done.push (src, dst)
  -- the one-motive eliminators, under a prefix of their own
  for m in written do
    for s in ["rec", "casesOn", "_prop_casesOn", "recD", "cases"] do
      let src := m.name ++ Name.mkSimple (inp.internal ++ s)
      if (← getEnv).contains src then
        Mumi.restateOverOriginals held levels src (m.name ++ Name.mkSimple ("_eq_elim_" ++ s)) (mark := false)
  Mumi.Displayed.publishAround { inp with members := written, internal := "_eq_elim_" }
  -- the decoders' equations
  for (src, dst) in eqns do
    if (← getEnv).contains src then
      Mumi.restateOverOriginals held levels src dst (mark := false)
      let simpAttr ← ofExcept <| getAttributeImpl (← getEnv) `simp
      simpAttr.add dst default .global

/-- The block's public eliminators, out of the encoding's own. -/
private def publishJoint (b : Block) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  if unnamedDatum b then
    let saved ← get
    try
      if b.lower then emitLowerAllRec b else emitAllRec b
    catch e =>
      set saved
      trace[Mumi] "no induction over everything: {e.toMessageData}"
  -- the large recursion of a `Prop` member keeps a name of its own, which is what
  -- `induction` and `cases` run on
  unless b.propPrefix.isEmpty do
    if let some j := largeCandidate b then
      let m := b.members[j]!
      let large (s : String) : Name := ns ++ m.name ++ Name.mkSimple ("_ir_elim_" ++ s)
      let pub (s : String) : Name := ns ++ m.name ++ Name.mkSimple s
      liftTermElabM do
        Mumi.restate (large "rec") (pub "induct")
        Lean.Elab.MultiuniverseInductive.markElabAsElim (pub "induct") (induction := true)
        Mumi.restate (large "casesOn") (pub "casesD")
        Lean.Elab.MultiuniverseInductive.markElabAsElim (pub "casesD") (induction := false)
        for c in m.ctors do
          Mumi.restate (large s!"rec_{c.name}") (pub s!"induct_{c.name}")
  let members := b.members.mapIdx fun k m =>
    { name := ns ++ m.name, prop := m.prop, ctors := m.ctors.map (ns ++ m.name ++ ·.name),
      scope := b.recs[k]?.getD #[] : Mumi.Displayed.Member }
  -- one component of several: the recursion is built once they all are
  if let some (acc, _) ← jointMembers.get then
    let members := members.map fun m => { m with scope := m.scope.map (· + acc.size) }
    jointMembers.set (some (acc ++ members, b.params.size))
    return
  let inp : Mumi.Displayed.Input := { numParams := b.params.size, members, internal := "_ir_elim_" }
  if let some eqs ← equations.get then
    equations.set none
    let eqns := b.decoders.flatMap fun d => b.members[d.target]!.ctors.filterMap fun c =>
      let s := c.name.toString
      if s.startsWith "_nested_" then
        some (ns ++ Name.mkSimple (d.name.toString ++ "_" ++ s),
          ns ++ Name.mkSimple (d.name.toString ++ "_" ++ (s.drop "_nested_".length).toString))
      else none
    liftTermElabM <| publishOverEquations eqs ns inp eqns
    return
  liftTermElabM <| Mumi.Displayed.publish inp

/-- Lower mode, end to end: one stage engine per universe, in order, the
certificates of every member in one `mutual` after them all, and the
recursion of each engine at its own motives. -/
private def elaborateLowerCore (b : Block) (order : Array (Sum Nat Nat)) : CommandElabM Unit := do
  let b ← flattenLower b
  let groups ← lowerGroups b
  let b := { b with groups }
  let b := { b with recs := b.members.mapIdx fun k m => if m.prop then #[] else groups[groupOf b k]! }
  emit "universe _ir_elim"
  emitSemantics b order
  emitLowerSemantics b order
  for g in [:groups.size] do
    emitLowerSorts b g
    emitContinuations b g
    emitLowerSignature b g
    emitRawCtors b g
  emitGood b
  emitWfs b
  emitLowerPublic b order
  for g in [:groups.size] do
    emitMotive b g
    emitShapes b g
    emitCasts b g
    emitSteps b g
  let b ← prepareLarge b
  if b.members.any (·.prop) then emitLowerPropRec b
  finishLarge b
  emitEquations b
  emitSolo b
  if b.internal then publishJoint b
  else if b.elimPrefix == "_nested_" && unnamedDatum b then
    let saved ← get
    try emitLowerAllRec b
    catch e =>
      set saved
      trace[Mumi] "no induction over everything: {e.toMessageData}"

private def elaborateLower (b : Block) (order : Array (Sum Nat Nat)) : CommandElabM Unit := do
  if let some f ← IO.getEnv "MUMI_EMIT_LOG" then IO.FS.withFile f .append fun h => h.putStrLn "[emit] elaborateLower"
  -- every equation a decode of a constructor is by: whichever are declared when a cast is made
  let castNames := (decRules b).toList ++ (dataMembers b).toList.flatMap (fun i =>
      b.members[i]!.ctors.toList.flatMap fun c =>
        [aux b.members[i]!.name ("_" ++ c.name.toString ++ "_pubsem"), rawLemma b.members[i]! c]) ++
    b.decoders.toList.flatMap fun d => b.members[d.target]!.ctors.toList.map fun c => d.name.toString ++ "_" ++ c.name.toString
  lowerCasts.set (String.intercalate ", " castNames)
  try elaborateLowerCore b order finally lowerCasts.set ""

/-- Whether `s` has an implicit binder anywhere. -/
private partial def hasImplicit (s : Syntax) : Bool :=
  s.isOfKind ``Parser.Term.implicitBinder || s.isOfKind ``Parser.Term.strictImplicitBinder ||
    s.isOfKind ``Parser.Term.instBinder || s.getArgs.any hasImplicit

/-- Whether a block needs this path: some carrier is indexed, or a binder is implicit. -/
def isIndexed (elems : Array Syntax) : CommandElabM Bool := do
  for e in elems do
    let d := e[1]
    if d.isOfKind ``Parser.Command.«inductive» then
      let (_, result) ← signature d[2]
      unless (unparen result).isOfKind ``Parser.Term.type do return true
    if hasImplicit e then return true
  return false

def elaborate (elems : Array Syntax) : CommandElabM Unit := do
  if let some f ← IO.getEnv "MUMI_EMIT_LOG" then IO.FS.withFile f .append fun h => h.putStrLn "[emit] Family.elaborate"
  let b ← readBlock elems
  if let some f ← IO.getEnv "MUMI_EMIT_LOG" then IO.FS.withFile f .append fun h => h.putStrLn "[emit] read"
  let b := { b with elimPrefix := ← nestedPrefix.get }
  blockConsts.set {}
  elimUniverse.set {}
  let order ← declarationOrder b
  let b := if internalFor b (← jointMembers.get).isSome then { b with internal := true, elimPrefix := "_ir_elim_" } else b
  -- with nothing to decode, the written universe is where the graph is, and no reflection is asked for
  let b := { b with atWritten := (← carriersHere.get) && b.decoders.isEmpty }
  if mumi.mahlo.get (← getOptions) && !b.atWritten then
    elaborateLower { b with lower := true } order
    return
  emit "universe _ir_elim"
  let b := { b with wf := b.members.any (·.prop) }
  emitSemantics b order
  emitGraph b
  let b := { b with recs := ← graphRecMembers b }
  if b.wf then
    emitWf b
    emitInv b
  emitPublic b order
  emitRec b
  let b ← prepareLarge b
  if b.wf then emitPropRec b
  finishLarge b
  emitEquations b
  emitSolo b
  if b.internal then publishJoint b
  -- a denesting's is built over the originals afterwards, and wants the same induction
  else if b.elimPrefix == "_nested_" && b.wf && unnamedDatum b then
    try emitAllRec b
    catch e => trace[Mumi] "no induction over everything: {e.toMessageData}"


/-! ## Universes written as `Sort` -/

/-- `s` with each `Sort` spelled as the universe it is: `Sort (l+1)` and
`Sort n` for a numeral `n ≥ 1` as `Type`, `Sort 0` as `Prop`.  A `Sort l` that
may be `Prop` is refused, as Lean refuses it of an inductive: at `l = 0` the
carrier would be a proposition, and a decoder into a type would tell equal
proofs apart. -/
private partial def spellSorts (s : Syntax) : CommandElabM Syntax := do
  if s.isOfKind ``Parser.Term.sort then
    if s[1].getNumArgs == 0 then return ← parseTerm "Prop"
    let l := ((s[1][0].reprint.getD "").trimAscii.toString)
    let l := if l.startsWith "(" && l.endsWith ")" then ((l.drop 1).dropEnd 1).trimAscii.toString else l
    if let some n := l.toNat? then
      return ← parseTerm (if n == 0 then "Prop" else "Type " ++ toString (n - 1))
    let parts := l.splitOn "+"
    if parts.length == 2 && (parts[1]!.trimAscii.toString) == "1" then
      return ← parseTerm ("Type (" ++ parts[0]!.trimAscii.toString ++ ")")
    throwErrorAt s "An IR carrier in `Sort {l}` would be a proposition at `{l} = 0`, where a decoder into a type would tell equal proofs apart; declare it in `Type u` (or `Sort (u+1)`), or in `Prop` without a decoder"
  match s with
  | .node info k xs => return .node info k (← xs.mapM spellSorts)
  | _ => return s

/-- The block with its carriers' signatures' `Sort`s spelled as universes. -/
def normalizeSorts (elems : Array Syntax) : CommandElabM (Array Syntax) :=
  elems.mapM fun e => do
    unless e[1].isOfKind ``Parser.Command.«inductive» do return e
    -- the signature only: a constructor's types are terms like any other
    return e.setArg 1 (e[1].setArg 2 (← spellSorts e[1][2]))

/-! ## Parameters that vary

`inductive U (α : Type) | wrap (u : U (List α)) : U α` is refused by Lean 4,
and sound: as in Coq, a parameter some occurrence varies is an index.  From the
first one that varies on, the carriers' parameters become indices, each
constructor binds them as implicit fields, as Lean binds a parameter, and a
conclusion left out is written out.  A decoder binds the shared parameters and
then the carrier's indices, so it reads the same either way. -/

/-- A syntax node of kind `kind` parsed out of `src`, a command, at `path`. -/
private def templateNode (src : String) (path : List Nat) : CommandElabM Syntax := do
  let .ok stx := Parser.runParserCategory (← getEnv) `command src
    | throwError "IR frontend could not parse its template:
{src}"
  return path.foldl (fun s i => s[i]) stx

/-- The first explicit parameter an application of a carrier in `s` varies,
with the argument there. -/
private partial def varyingArg (names : Array Name) (explicit : Array Binder) (s : Syntax) : Option (Nat × Syntax) := Id.run do
  let (h, args) := unapp s
  if h.isIdent && names.contains h.getId then
    for j in [:min args.size explicit.size] do
      unless same args[j]! explicit[j]!.name do return some (j, args[j]!)
  for a in s.getArgs do
    if let some r := varyingArg names explicit a then return some r
  return none

/-- The block with every parameter from the first one an occurrence varies
made an index.  At the written universe a carrier records its indices, so one
of type `Type l` needs the carrier in a universe above it. -/
def promoteParams (elems : Array Syntax) : CommandElabM (Array Syntax) := do
  let carriers := elems.filter (·[1].isOfKind ``Parser.Command.«inductive»)
  let some first := carriers[0]? | return elems
  let names := carriers.map (·[1][1][0].getId)
  let (ps, _) ← signature first[1][2]
  let explicit := ps.filter (·.info == .default)
  -- the first explicit parameter an application of a carrier varies, where
  let mut varies : Option (Nat × String × String) := none
  for e in elems do
    let owner := e[1][1][0].getId
    let parts : Array (Name × Syntax) :=
      if e[1].isOfKind ``Parser.Command.«inductive» then
        e[1][4].getArgs.map fun c => (owner ++ c[3].getId, c[4])
      else #[(owner, e[1][2]), (owner, e[1][3])]
    for (ctx, part) in parts do
      if let some (j, a) := varyingArg names explicit part then
        if varies.all (j < ·.1) then varies := some (j, ← text (unparen a), ctx.toString)
  let some (j, arg, ctx) := varies | return elems
  -- every binder from it on
  let at_ := (ps.findIdx? (·.name == explicit[j]!.name)).getD 0
  let promoted := ps.extract at_ ps.size
  let lower := mumi.mahlo.get (← getOptions)
  let mut out := #[]
  for e in elems do
    let d := e[1]
    unless d.isOfKind ``Parser.Command.«inductive» do
      out := out.push e
      continue
    let (own, result) ← signature d[2]
    let level ← text result
    -- what it binds of the promoted, by name: another may bind them as indices already
    let promoted := promoted.filter fun x => own.any (·.name == x.name)
    let kept := own.filter fun x => !promoted.any (·.name == x.name)
    -- at the written universe a promoted `Type l` has to fit the carrier
    if lower then
      for x in promoted do
        let t ← text x.type
        if t.startsWith "Type" || t.startsWith "Sort" then
          let l := ((t.drop 4).trimAscii.toString)
          let need := if l.isEmpty || l == "0" then "Type 1" else "Type (" ++ l ++ " + 1)"
          let have_ := ((level.drop 4).trimAscii.toString)
          if level.startsWith "Type" && (have_ == l || (have_.isEmpty && (l.isEmpty || l == "0"))) then
            throwErrorAt d "The parameter `{x.name}` of `{d[1][0].getId}` varies (it is `{arg}` in `{ctx}`), so it is an index, which a value of `{d[1][0].getId}` at the written universe records: `{d[1][0].getId}` has to be declared in `{need}` to hold a `{t}`"
    -- the signature: the promoted binders after the colon
    let pis ← promoted.mapM fun x => do
      return bracket (if x.info == .default then .default else x.info) (x.name.toString ++ " : " ++ (← text x.type)) ++ " → "
    let keptText ← kept.mapM fun x => do
      if x.anon then return "[" ++ (← text x.type) ++ "]"
      return bracket x.info (x.name.toString ++ " : " ++ (← text x.type))
    let sig ← templateNode ("inductive _T " ++ String.intercalate " " keptText.toList ++ " : " ++
      String.join pis.toList ++ level ++ " where | c : _T") [1, 2]
    -- each constructor binds them implicitly; a conclusion left out is written
    let full := "@" ++ d[1][0].getId.toString ++ " " ++ String.intercalate " " (own.map (·.name.toString)).toList
    let implicitBs ← templateNode ("inductive _T where | c " ++ String.intercalate " "
      (← promoted.mapM fun x => do return "{" ++ x.name.toString ++ " : " ++ (← text x.type) ++ "}").toList ++ " : _T") [1, 4, 0, 4, 0]
    let resultTpl ← templateNode ("inductive _T where | c : " ++ par full) [1, 4, 0, 4, 1]
    let ctors := d[4].getArgs.map fun c =>
      let sig := c[4]
      let sig := sig.setArg 0 (mkNullNode (implicitBs.getArgs ++ sig[0].getArgs))
      let sig := if sig[1].getNumArgs == 0 then sig.setArg 1 resultTpl else sig
      c.setArg 4 sig
    out := out.push (e.setArg 1 ((d.setArg 2 sig).setArg 4 (mkNullNode ctors)))
  return out

/-! ## Nested occurrences

A carrier occurring inside another inductive type, `(fs : List U)`, is what Lean
calls a nested occurrence, and the kernel takes one by specialising the outer
type to the block: a copy `U.nested_List_1` with `nil` and `cons (head : U)
(tail : U.nested_List_1)`, declared with the block.  Here the copy is a carrier
of the block like any other, and the block is elaborated with every nested
application replaced by its copy -- a decoder over `List U` becoming one over
the copy, its `[]` and `a :: as` patterns the copy's constructors.  What the
writer sees is then stated over the originals, as `Mumi.IndInd` does for a
data copy: `ofOrig` and `toOrig` translate, the constructor `U.tuple` takes a
`List U`, the decoder `Els` is over `List U`, and `U.rec` has a motive for
`List U` with cases for `[]` and `::`, `U.rec_1` entering the recursion there.
The block's own eliminators, over the copies, keep the names `X._nested_rec`
and so on.

A nesting in an indexed family, `(fs : Vec U n)`, has a copy indexed as the
family is, `U.nested_Vec_1 : Nat → Type`, one for all its indices: its
constructors conclude at the original's indices, and bind their fields as the
original's do (`cons {n} (a : U) …`).  A copy indexed by a local as well (`Vec
(R n) m`) takes that first, named apart from the original's fields.

A value stores the copy, so the recursor's rule at a constructor with a nested
field holds as an equation, `U.rec_tuple`, proved through `toOrig (ofOrig fs)
= fs`; at a closed list it is `rfl`.  Every other rule, and every decoder
equation, is definitional. -/

/-- A nested application `I args` of the block's carriers and its copy. -/
structure Nesting where
  /-- `I args` as written. -/
  orig : String
  ind : Name
  args : Array String
  copy : Name
  /-- The fields or indices the arguments name, with their types: the copy is indexed by them,
  `V.nested_List_1 n` for `List (V n)`. -/
  idx : Array (Name × String) := #[]
  /-- The indices of an indexed family nested in (`Vec U n`), with their types: the copy is
  indexed by them after `idx`, and `orig` names them. -/
  cidx : Array (Name × String) := #[]
  deriving Inhabited

/-- What denesting did to the block. -/
structure Denested where
  /-- The block with every nested application replaced by its copy. -/
  elems : Array Syntax
  /-- The block as written. -/
  original : Array Syntax
  nestings : Array Nesting
  /-- `(member, constructor)` of each constructor with a nested field, declared as `_nested_c`. -/
  ctors : Array (Name × Name)
  /-- Each decoder over a nested application, declared as `_nested_d`, and the nesting. -/
  decoders : Array (Name × Nat)
  /-- Each `Prop` member indexed by a nested application, declared as `_nested_P` over the copy; `P`
  is that at `ofOrig`. -/
  heldProps : Array Name := #[]
  /-- Each decoder of a data member held over a copy, declared as `_nested_d` over the copy; `d` is
  that at `ofOrig` of the nested indices. -/
  heldDecoders : Array Name := #[]
  deriving Inhabited


private def hidden (n : Name) : Name := Name.mkSimple ("_nested_" ++ n.toString)

/-- `I args is` where `s` is an application of an inductive type declared before
the block to parameters `args` mentioning the carriers `members`, and to indices `is`
(`Vec U n`). -/
private def nestedApp? (members : Array Name) (s : Syntax) (params : Array Name := #[]) (locals : Array Name := #[]) : CommandElabM (Option (Name × Array Syntax × Array Syntax)) := do
  let s := unparen s
  -- a notation for one, `U × U`, as what it stands for
  let s ← if (s.getKind.toString.startsWith "«term") && mentions s members then liftMacroM (expandMacros s) else pure s
  let (h, args) := unapp s
  unless h.isIdent && !members.contains h.getId && mentions s members do return none
  let some ind ← (try some <$> resolveGlobalConstNoOverload h catch _ => pure none) | return none
  let some (.inductInfo info) := (← getEnv).find? ind | return none
  unless args.size == info.numParams + info.numIndices do return none
  let is := args.extract info.numParams args.size
  let args := args.extract 0 info.numParams
  -- the carriers in the parameters: an index is a term like any other
  unless args.any (mentions · members) do return none
  -- a copy takes the block's parameters, and is indexed by the fields and indices named
  -- (`locals`); anything else bound more locally is not understood
  for a in args do
    for x in identsOf a do
      unless x.isAnonymous || members.contains x || params.contains x || locals.contains x do
        if (← try some <$> resolveGlobalConstNoOverload (mkIdent x) catch _ => pure none).isNone then
          throwErrorAt s "IR prototype does not yet take a nested occurrence whose arguments name a field or an index, as `{x}` here (a parameter that varies is an index)"
  return some (ind, args, is)

/-- The constructor `ctor` of `I` at the parameters `args`, as text: each field with its binder
kind, and the indices of its conclusion. -/
private def ctorAt (ind ctor : Name) (args : Array Syntax) : CommandElabM (Array (Name × BinderInfo × String) × Array String) := do
  let some (.inductInfo info) := (← getEnv).find? ind | throwError "not an inductive: {ind}"
  let some ci := (← getEnv).find? ctor | throwError "unknown constructor {ctor}"
  let raw ← liftTermElabM do
    Meta.forallTelescope ci.type fun xs r => do
      let ps := xs.extract 0 info.numParams
      let fs := xs.extract info.numParams xs.size
      let pnames ← ps.mapM fun p => return (← p.fvarId!.getDecl).userName
      let out ← fs.mapM fun f => do
        let d ← f.fvarId!.getDecl
        let stx ← PrettyPrinter.delab d.type
        return (d.userName.eraseMacroScopes, d.binderInfo, stx.raw)
      let res ← (r.getAppArgs.extract info.numParams r.getAppNumArgs).mapM fun a => do
        return (← PrettyPrinter.delab a).raw
      return (pnames, out, res)
  let (pnames, out, res) := raw
  let pairs := pnames.zip args
  return (← out.mapM fun (n, bi, t) => do return (n, bi, ← text (subst t pairs)),
          ← res.mapM fun a => text (subst a pairs))

/-- The names of the fields of every constructor of `I`. -/
private def ctorFieldNames (ind : Name) : CommandElabM (Array Name) := do
  let some (.inductInfo info) := (← getEnv).find? ind | throwError "not an inductive: {ind}"
  liftTermElabM do
    let mut out := #[]
    for c in info.ctors do
      let ci ← getConstInfo c
      out := out ++ (← Meta.forallTelescope ci.type fun xs _ =>
        (xs.extract info.numParams xs.size).mapM fun x => return (← x.fvarId!.getDecl).userName.eraseMacroScopes)
    return out

/-- The indices of the family `I` at the parameters `args`: names for them, apart from `avoid`,
and their types as text. -/
private def familyIndices (ind : Name) (args : Array Syntax) (avoid : Array Name) : CommandElabM (Array (Name × String)) := do
  let some (.inductInfo info) := (← getEnv).find? ind | throwError "not an inductive: {ind}"
  let raw ← liftTermElabM do
    Meta.forallTelescope info.type fun xs _ => do
      let ps := xs.extract 0 info.numParams
      let is := xs.extract info.numParams xs.size
      let pnames ← ps.mapM fun p => return (← p.fvarId!.getDecl).userName
      let out ← is.mapM fun x => do
        let d ← x.fvarId!.getDecl
        return (d.userName.eraseMacroScopes, (← PrettyPrinter.delab d.type).raw)
      return (pnames, out)
  let (pnames, out) := raw
  let pairs := pnames.zip args
  let mut used := avoid
  let mut res := #[]
  for (n, ty) in out do
    -- as Lean names an index it is not told the name of
    let base := if n.isAnonymous || n.hasMacroScopes || !n.isAtomic then `a else n
    let mut x := base
    let mut j := 0
    while used.contains x do
      j := j + 1
      x := Name.mkSimple (base.toString ++ "_" ++ toString j)
    used := used.push x
    res := res.push (x, ← text (subst ty pairs))
  return res

/-- `s` without the named arguments `(x := x)` at the parameters `params`. -/
private partial def dropNamedParams (params : Array Name) (s : Syntax) : Syntax :=
  if s.isOfKind ``Parser.Term.app then
    let args := s[1].getArgs.filter fun a => !(a.isOfKind ``Parser.Term.namedArgument &&
      params.any fun p => a[1].getId == p && same a[3] p)
    let f := dropNamedParams params s[0]
    let args := args.map (dropNamedParams params)
    if args.isEmpty then f else (s.setArg 0 f).setArg 1 (mkNullNode args)
  else
    let s' := match s with
      | .node info k xs => .node info k (xs.map (dropNamedParams params))
      | _ => s
    -- `(Code)` is `Code`
    if s'.isOfKind ``Parser.Term.paren && (unparen s').isIdent then unparen s' else s'

/-- Whether `c` may continue a name, a `.` included. -/
private def qualChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\'' || c == '.' || c.val > 127

/-- `s` with every occurrence of `old` that is not part of a longer name
replaced by `new`. -/
private def replaceName (s old new : String) : String :=
  new.intercalate (cutAtWord qualChar qualChar s old).toList

/-- The fields and indices among `xs` (by `locals`, the block's binders), with those their
types name before them, each once, with its type: what a copy at them is indexed by.  A name
bound at two types in the block is not understood. -/
private partial def localsNamed (members params : Array Name) (locals : Array (Name × Syntax)) (xs : Array Name) :
    CommandElabM (Array (Name × String)) := do
  let mut out : Array (Name × String) := #[]
  for x in xs do
    if members.contains x || params.contains x || out.any (·.1 == x) then continue
    let tys := locals.filter (·.1 == x)
    let some (_, ty) := tys[0]? | continue
    let t ← text ty
    for (_, ty') in tys do
      unless (← text ty') == t do
        throwError "IR prototype does not yet take a nested occurrence whose arguments name `{x}`, which the block binds at more than one type"
    -- what its type names, first
    for (y, ty) in ← localsNamed members params locals (identsOf ty) do
      unless out.any (·.1 == y) do out := out.push (y, ty)
    unless out.any (·.1 == x) do out := out.push (x, t)
  return out

/-- `s` with every nested application the table names replaced by its copy,
and each new one added to the table.  `params` are the copies' arguments. -/
private partial def replaceNested (members : Array Name) (binders : Array Binder) (first : Name) (params : String)
    (table : IO.Ref (Array (String × Nesting))) (locals : Array (Name × Syntax)) (s : Syntax) : CommandElabM Syntax := do
  let paramNames := binders.map (·.name)
  if let some (ind, args, is) ← nestedApp? members s paramNames (locals.map (·.1)) then
    -- an indexed family's copy is one for all its indices: `Vec U n` as `Vec U`
    let s := if is.isEmpty then s else
      let (h, _) := unapp s
      (Syntax.mkApp ⟨h⟩ (args.map (⟨·⟩)) : Term).raw
    -- one copy per type: an implicit parameter written by name is no difference
    let written ← text (unparen (dropNamedParams paramNames s))
    let idx ← localsNamed members paramNames locals (args.flatMap identsOf)
    -- whatever the locals are called: `List (V n)` and `List (V m)` are one copy
    let key := idx.size.fold (init := written ++ " | " ++ String.intercalate ", " (idx.map (·.2)).toList)
      fun j _ k => replaceName k idx[j]!.1.toString ("_ir_local" ++ toString j)
    let tbl ← table.get
    let n ← match tbl.find? (·.1 == key) with
      | some (_, n) => pure n
      | none =>
        let copy := first ++ Name.mkSimple ("nested_" ++ ind.getString! ++ "_" ++ toString (tbl.size + 1))
        -- the original as generated declarations can state it: in full, where a parameter is implicit
        let orig ← if binders.all (fun p => p.info == .default || p.info == .instImplicit) then pure written
          else text (← pinCarriers members binders (dropNamedParams paramNames (unparen s)))
        -- the indices named apart from the original's fields, which its constructors bind after
        -- them in the copy's (`Vec.cons {n}` in the copy for `Vec (R n) m`, indexed by `n`)
        let fieldNs ← ctorFieldNames ind
        let mut used := fieldNs ++ idx.map (·.1)
        let mut ren : Array (Name × Name) := #[]
        for (x, _) in idx do
          if fieldNs.contains x then
            let mut x' := x
            let mut j := 0
            while used.contains x' do
              j := j + 1
              x' := Name.mkSimple (x.toString ++ "_" ++ toString j)
            used := used.push x'
            ren := ren.push (x, x')
        let rnT (s : String) : String := ren.foldl (fun s (a, b) => replaceName s a.toString b.toString) s
        let idx' := idx.map fun (x, t) => ((ren.find? (·.1 == x)).map (·.2) |>.getD x, rnT t)
        let cidx ← familyIndices ind args (members ++ paramNames ++ idx'.map (·.1))
        let orig := rnT orig
        let orig := if cidx.isEmpty then orig else orig ++ " " ++ join (cidx.map (·.1.toString))
        let n : Nesting := { orig, ind, args := ← args.mapM fun a => do return rnT (← text a), copy, idx := idx', cidx }
        table.modify (·.push (key, n))
        pure n
    -- at the locals here
    let idxArgs := idx.map (·.1.toString)
    let isArgs ← is.mapM fun a => do
      let a' ← replaceNested members binders first params table locals a
      -- a name as it is, which the reader compares binders by
      if (unparen a').isIdent then text (unparen a') else return par (← text a')
    let all := (if params.isEmpty then #[] else #[params]) ++ idxArgs ++ isArgs
    return ← parseTerm (if all.isEmpty then n.copy.toString else "(" ++ n.copy.toString ++ " " ++ join all ++ ")")
  match s with
  | .node info k xs => return .node info k (← xs.mapM (replaceNested members binders first params table locals))
  | _ => return s

/-- `s` with the qualified and dotted names of the renamed constructors, and
the names of the renamed decoders, given their hidden names. -/
private partial def renameHidden (ctors : Array (Name × Name)) (decoders : Array Name) (s : Syntax) : Syntax :=
  if s.isIdent then
    let n := s.getId
    if decoders.contains n then mkIdentFrom s (hidden n)
    -- a constructor of a hidden member, with it
    else if decoders.contains n.getPrefix then
      mkIdentFrom s (hidden n.getPrefix ++ Name.mkSimple n.getString!)
    else match ctors.find? (fun (m, c) => n == m ++ c) with
      | some (m, c) => mkIdentFrom s (m ++ hidden c)
      | none => s
  else if s.isOfKind ``Parser.Term.dotIdent && ctors.any (·.2 == s[1].getId) then
    s.setArg 1 (mkIdentFrom s[1] (hidden s[1].getId))
  else match s with
    | .node info k xs => .node info k (xs.map (renameHidden ctors decoders))
    | _ => s

/-- The block with each equation between values of a carrier, `(h : x = y)` in a constructor, at the
copy of `Eq` there, a `Prop` member (see "Equations between carriers"); nothing where there is none. -/
def denestEquations (elems : Array Syntax) : CommandElabM (Option (Array Syntax × Equations)) := do
  let carriers := elems.filter (·[1].isOfKind ``Parser.Command.«inductive»)
  let some first := carriers[0]? | return none
  let names := carriers.map (·[1][1][0].getId)
  let (ps, _) ← signature first[1][2]
  let explicit := (ps.filter (·.info == .default)).map (·.name.toString)
  let np := explicit.size
  let mut copies : Array (Name × Name) := #[]
  let mut decls : Array String := #[]
  let mut ctors : Array (Name × Name) := #[]
  let paramsDecl := String.intercalate " " (first[1][2][0].getArgs.map fun x => (x.reprint.getD "").trimAscii.toString).toList
  let mut out := #[]
  for e in elems do
    let d := e[1]
    unless d.isOfKind ``Parser.Command.«inductive» do
      out := out.push e
      continue
    let mut cs := #[]
    for c in d[4].getArgs do
      let (bs, result) ← signature c[4]
      let (tail, _) ← telescope result bs.size
      let fields := bs ++ tail
      -- the carrier a field is of, and its arguments
      let carrierOf (s : Syntax) : Option (Name × Array Syntax) := do
        let s := unparen s
        guard s.isIdent
        let f ← fields.find? (·.name == s.getId)
        let (h, args) := unapp f.type
        guard (h.isIdent && names.contains h.getId)
        return (h.getId, args)
      let mut found : Array (Name × String) := #[]
      for f in fields do
        let ty := unparen f.type
        unless ty.isOfKind `«term_=_» do continue
        let some (a, args) := carrierOf ty[0] | continue
        -- the copy at that carrier, made at the first equation there
        let copy := Name.mkSimple ("_nested_Eq_" ++ a.toString)
        unless copies.any (·.1 == copy) do
          let some ce := carriers.find? (·[1][1][0].getId == a) | continue
          let (_, arity) ← signature ce[1][2]
          let (idx, _) ← telescope arity
          -- an index goes by what the field has for it, as a copy indexed by a field's name is
          let given := args.extract np args.size
          let fresh := domainNames (idx.map (·.name)) (names ++ ps.map (·.name))
          let idxNames := (fresh.zip given).map fun (n, g) => if (unparen g).isIdent then (unparen g).getId else n
          let pairs := (idx.map (·.name)).zip (idxNames.map fun n => (mkIdent n).raw)
          let idxDecl ← (idx.zip idxNames).mapM fun (x, n) => do
            return "(" ++ n.toString ++ " : " ++ (← text (subst x.type pairs)) ++ ")"
          let at_ := app a.toString (explicit ++ idxNames.map (·.toString))
          let x := (unparen ty[0]).getId.toString
          let self := app copy.toString (explicit ++ idxNames.map (·.toString) ++ #[x, x])
          decls := decls.push ("inductive " ++ copy.toString ++ " " ++ paramsDecl ++ " : " ++
            String.join (idxDecl.map (· ++ " → ")).toList ++ "(" ++ x ++ " : " ++ at_ ++ ") → " ++ at_ ++
            " → Prop where\n  | refl " ++ join idxDecl ++ " (" ++ x ++ " : " ++ at_ ++ ") : " ++ self)
          copies := copies.push (copy, a)
        let to ← text ty[2]
        let here := app copy.toString ((← args.mapM fun x => do
            let t ← text x
            return if (unparen x).isIdent then t else par t) ++
          #[(unparen ty[0]).getId.toString, par to])
        found := found.push (f.name, here)
      if found.isEmpty then
        cs := cs.push c
        continue
      ctors := ctors.push (d[1][0].getId, c[3].getId)
      -- the binders' types, at the copies
      let rec put (s : Syntax) (n : Nat) : CommandElabM Syntax := do
        match n with
        | 0 => return s
        | n + 1 =>
          if s.isOfKind ``Parser.Term.explicitBinder || s.isOfKind ``Parser.Term.implicitBinder ||
              s.isOfKind ``Parser.Term.strictImplicitBinder then
            if let some (_, here) := found.find? fun (x, _) => s[1].getArgs.any (same · x) then
              return s.setArg 2 (s[2].setArg 1 (← parseTerm here))
          match s with
          | .node i k xs => return .node i k (← xs.mapM (put · n))
          | s => return s
      cs := cs.push (c.setArg 4 (← put c[4] 64))
    out := out.push (e.setArg 1 (d.setArg 4 (mkNullNode cs)))
  if ctors.isEmpty then return none
  -- the constructors under their hidden names
  let renamed := out.map fun e =>
    let e := renameHidden ctors #[] e
    let d := e[1]
    if d.isOfKind ``Parser.Command.«inductive» then
      e.setArg 1 (d.setArg 4 (mkNullNode (d[4].getArgs.map fun c =>
        if ctors.contains (d[1][0].getId, c[3].getId) then c.setArg 3 (mkIdentFrom c[3] (hidden c[3].getId)) else c)))
    else e
  let extra ← decls.mapM fun s => templateNode s []
  return some (renamed ++ extra, { copies, ctors })

/-- A decoder's constructor pattern over a nested application as one over its
copy: `[]` as `.nil`, `a :: as` as `.cons a as`, whatever notation it uses. -/
private def copyPattern (here : Array String) (n : Nesting) (p : Syntax) : CommandElabM Syntax := do
  let p' ← liftMacroM (expandMacros p)
  let (h, args) := unapp p'
  let short? : Option Name ← do
    if h.isOfKind ``Parser.Term.dotIdent then pure (some h[1].getId)
    else if h.isIdent then
      match ← (try some <$> resolveGlobalConstNoOverload h catch _ => pure none) with
      | some c => pure (if c.getPrefix == n.ind then some (Name.mkSimple c.getString!) else none)
      | none => pure none
    else pure none
  let some short := short? | throwErrorAt p "Expected a constructor of `{n.ind}` here"
  -- the copy's constructor binds its indices first: as the decoder names them
  parseTerm (app ("." ++ short.toString) (here ++ (← args.mapM text)))

/-- A term of a nested application, built out of `ind`'s constructors, as one of
its copy: `[a]` as `.cons a .nil`.  What is no constructor of `ind` stays.  A copy
indexed by locals takes them first, at each constructor: `here`. -/
private partial def copyTerm (ind : Name) (t : Syntax) (here : Array String := #[]) : CommandElabM Syntax := do
  let t' ← liftMacroM (expandMacros t)
  let (h, args) := unapp t'
  let short? : Option Name ← do
    if h.isIdent then
      match ← (try some <$> resolveGlobalConstNoOverload h catch _ => pure none) with
      | some c => pure (if c.getPrefix == ind && ((← getEnv).find? c).any (·.isCtor) then
          some (Name.mkSimple c.getString!) else none)
      | none => pure none
    else pure none
  let some short := short? | return t
  parseTerm (app ("(." ++ short.toString) (here ++ (← args.mapM fun a => do text (← copyTerm ind a here))) ++ ")")

/-- `s` with every application of a held proposition `P` read at its copy: an
argument at an index of a nested type, `P []`, built out of the copy's
constructors. -/
private partial def copyHeldArgs (held : Array (Name × Nat × Array (Nat × Name × Array Nat))) (s : Syntax) :
    CommandElabM Syntax := do
  let (h, args) := unapp s
  if h.isIdent && !args.isEmpty then
    if let some (_, np, pos) := held.find? (·.1 == h.getId) then
      let mut args' := #[]
      for k in [:args.size] do
        let a ← copyHeldArgs held args[k]!
        match pos.find? (·.1 + np == k) with
        -- the copy's own indices, the arguments at the indices its nesting names
        | some (_, ind, ip) =>
          -- the copy's own indices, not the family's, which its constructors' fields give
          let nFam := match (← getEnv).find? ind with
            | some (.inductInfo ii) => ii.numIndices
            | _ => 0
          let here ← (ip.extract 0 (ip.size - nFam)).mapM fun j => do
            let some x := args[np + j]? | throwErrorAt s "Expected an argument for every index of `{h.getId}` here"
            pure (par (← text x))
          args' := args'.push (← copyTerm ind a here)
        | none => args' := args'.push a
      return ← parseTerm ("(" ++ app (← text h) (← args'.mapM text) ++ ")")
  match s with
  | .node info k xs => return .node info k (← xs.mapM (copyHeldArgs held))
  | _ => return s

set_option maxHeartbeats 800000 in
/-- The block with its nested applications replaced by copies, and the copies
declared as carriers of it, or `none` where there is no nested application. -/
def denest (elems : Array Syntax) : CommandElabM (Option Denested) := do
  let inductives := elems.filter (·[1].isOfKind ``Parser.Command.«inductive»)
  if inductives.isEmpty then return none
  let members := inductives.map (·[1][1][0].getId)
  let first := members[0]!
  let d0 := inductives[0]![1]
  let (ps, _) ← signature d0[2]
  -- the copies take the block's parameters, explicit ones as arguments
  let paramsText := String.intercalate " " ((ps.filter (·.info == .default)).map (·.name.toString)).toList
  let paramNames := ps.map (·.name)
  let paramsDecl := String.intercalate " " (d0[2][0].getArgs.map fun x => (x.reprint.getD "").trimAscii.toString).toList
  let table ← IO.mkRef (#[] : Array (String × Nesting))
  -- the binders of the block's signatures, by name: what a nesting's arguments may name
  let mut locals : Array (Name × Syntax) := #[]
  for e in elems do
    let d := e[1]
    if d.isOfKind ``Parser.Command.«inductive» then
      let (_, ty) ← signature d[2]
      let (idx, _) ← telescope ty
      for x in idx do locals := locals.push (x.name, x.type)
      for c in d[4].getArgs do
        let (bs, result) ← signature c[4]
        let (tail, _) ← telescope result bs.size
        for x in bs ++ tail do locals := locals.push (x.name, x.type)
    else if d.isOfKind ``Parser.Command.definition then
      let (bs, ty) ← signature d[2]
      let (tail, _) ← telescope ty
      for x in bs ++ tail do locals := locals.push (x.name, x.type)
  locals := locals.filter fun (x, _) => !paramNames.contains x && !(x.toString.startsWith "_ir_")
  let localNames := locals.map (·.1)
  -- what is bound at a place: a name bound again further in is that one there
  let keep (ls : Array (Name × Syntax)) := ls.filter fun (x, _) => !paramNames.contains x && !(x.toString.startsWith "_ir_")
  let within (inner outer : Array (Name × Syntax)) := inner ++ outer.filter fun (x, _) => !inner.any (·.1 == x)
  let indexLocals (d : Syntax) : CommandElabM (Array (Name × Syntax)) := do
    let (_, ty) ← signature d[2]
    let (idx, _) ← telescope ty
    return keep (idx.map fun x => (x.name, x.type))
  let ctorLocals (c : Syntax) : CommandElabM (Array (Name × Syntax)) := do
    let (bs, result) ← signature c[4]
    let (tail, _) ← telescope result bs.size
    return keep ((bs ++ tail).map fun x => (x.name, x.type))
  let defLocals (d : Syntax) : CommandElabM (Array (Name × Syntax)) := do
    let (bs, ty) ← signature d[2]
    let (tail, _) ← telescope ty
    return keep ((bs ++ tail).map fun x => (x.name, x.type))
  -- the constructors with a nested field, and the decoders over a nested application
  let mut ctors : Array (Name × Name) := #[]
  -- a `Prop` member indexed by a nested application, where a block has no decoders to read it
  let mut heldProps : Array Name := #[]
  let mut heldDecoders : Array Name := #[]
  -- and where each is indexed by one: past the explicit parameters, the index, the nesting
  let mut heldAt : Array (Name × Nat × Array (Nat × Name × Array Nat)) := #[]
  -- of those, the data members
  let mut heldData : Array Name := #[]
  let nExplicit := (ps.filter (·.info == .default)).size
  for e in inductives do
    let (_, ty) ← signature e[1][2]
    let (idx, res) ← telescope ty
    let mut pos := #[]
    for k in [:idx.size] do
      if let some (ind, args, is) ← nestedApp? members idx[k]!.type paramNames localNames then
        -- the indices before it its nesting names, which its copy is indexed by
        let named ← localsNamed members paramNames (keep ((idx.extract 0 k).map fun x => (x.name, x.type))) (args.flatMap identsOf)
        let ip ← named.mapM fun (x, _) => do
          let some j := (idx.extract 0 k).findIdx? (·.name == x)
            | throwErrorAt idx[k]!.type "IR prototype does not yet take a carrier indexed by `{idx[k]!.type}`, a nested application naming `{x}`, which is no earlier index"
          pure j
        -- an indexed family's own indices, the copy's last: each an earlier index
        let ip ← is.foldlM (init := ip) fun ip i => do
          let i := unparen i
          let some j := (if i.isIdent then (idx.extract 0 k).findIdx? (·.name == i.getId) else none)
            | throwErrorAt idx[k]!.type "IR prototype does not yet take a carrier indexed by `{idx[k]!.type}`, a nested application of an indexed family at `{i}`, which is no earlier index"
          pure (ip.push j)
        -- a proposition's recursion is built with the data's, which takes one index at a nesting
        if !ip.isEmpty && (unparen res).isOfKind ``Parser.Term.prop then
          throwErrorAt idx[k]!.type "IR prototype does not yet take a proposition indexed by `{idx[k]!.type}`, a nested application naming an earlier index"
        pos := pos.push (k, ind, ip)
    unless pos.isEmpty do
      let name := e[1][1][0].getId
      -- a data member so held: its decoders are over the copy too
      unless (unparen res).isOfKind ``Parser.Term.prop do
        for e' in elems do
          if e'[1].isOfKind ``Parser.Command.definition then
            let (_, dty) ← signature e'[1][2]
            let (dbs, _) ← telescope dty
            -- the value it is about, which a result `g l b → Type` follows
            if dbs.any fun x => (unapp x.type).1.isIdent && (unapp x.type).1.getId == name then
              heldDecoders := heldDecoders.push e'[1][1][0].getId
              -- a call of it names the indices as `name` is applied to them
              heldAt := heldAt.push (e'[1][1][0].getId, nExplicit, pos)
      heldProps := heldProps.push name
      heldAt := heldAt.push (name, nExplicit, pos)
      unless (unparen res).isOfKind ``Parser.Term.prop do heldData := heldData.push name
  let elems ← if heldAt.isEmpty then pure elems else elems.mapM (copyHeldArgs heldAt)
  let inductives := elems.filter (·[1].isOfKind ``Parser.Command.«inductive»)
  for e in inductives do
    let d := e[1]
    if heldProps.contains d[1][0].getId then continue
    for c in d[4].getArgs do
      let (bs, result) ← signature c[4]
      let (tail, _) ← telescope result bs.size
      for f in bs ++ tail do
        let (_, r) ← telescope f.type
        -- a nested field, or one of a data member held over a copy, which is shown over the original
        if (← nestedApp? members r paramNames localNames).isSome || mentions f.type heldData then
          ctors := ctors.push (d[1][0].getId, c[3].getId)
          break
  let mut decoders : Array Name := #[]
  for e in elems do
    let d := e[1]
    if d.isOfKind ``Parser.Command.definition then
      let (_, ty) ← signature d[2]
      let (bs, _) ← telescope ty
      if let some x := bs.back? then
        if (← nestedApp? members x.type paramNames localNames).isSome then decoders := decoders.push d[1][0].getId
  if ctors.isEmpty && decoders.isEmpty && heldProps.isEmpty then return none
  -- rewrite: names first, then the nested applications
  let mut out := #[]
  for e in elems do
    let e := renameHidden ctors (decoders ++ heldProps ++ heldDecoders) e
    -- the declared name itself
    let e := if e[1].isOfKind ``Parser.Command.«inductive» then
        let d := e[1]
        let cs := d[4].getArgs.map fun c =>
          if ctors.contains (d[1][0].getId, c[3].getId) then c.setArg 3 (mkIdentFrom c[3] (hidden c[3].getId)) else c
        e.setArg 1 (d.setArg 4 (mkNullNode cs))
      else e
    -- each part at the binders in scope there
    let e ← if e[1].isOfKind ``Parser.Command.«inductive» then
        let d := e[1]
        let il ← indexLocals d
        let sig ← replaceNested members ps first paramsText table il d[2]
        let cs ← d[4].getArgs.mapM fun c => do
          replaceNested members ps first paramsText table (within (← ctorLocals c) il) c
        pure (e.setArg 1 ((d.setArg 2 sig).setArg 4 (mkNullNode cs)))
      else if e[1].isOfKind ``Parser.Command.definition then
        replaceNested members ps first paramsText table (← defLocals e[1]) e
      else replaceNested members ps first paramsText table locals e
    out := out.push e
  -- the decoders' patterns over a nested application
  let mut decoderNestings : Array (Name × Nat) := #[]
  for i in [:out.size] do
    let d := out[i]![1]
    unless d.isOfKind ``Parser.Command.definition do continue
    let name := d[1][0].getId
    unless decoders.any (hidden · == name) do continue
    let (_, ty) ← signature d[2]
    let (bs, _) ← telescope ty
    let (major, majorArgs) := unapp bs.back!.type
    let tbl ← table.get
    let some ni := tbl.findIdx? (·.2.copy == major.getId) | throwErrorAt ty "IR decoder over a nested application not understood"
    let n := tbl[ni]!.2
    decoderNestings := decoderNestings.push (decoders.find? (hidden · == name) |>.get!, ni)
    let alts := d[3][0][0][0].getArgs
    let alts ← alts.mapM fun alt => do
      let pats := alt[1][0].getSepArgs
      let last := pats.back!
      -- the copy's own indices, which its constructors take first: what the decoder's are, which
      -- its patterns name as they wish (`| n, v :: vs`)
      let here := (majorArgs.extract (majorArgs.size - n.cidx.size - n.idx.size) (majorArgs.size - n.cidx.size)).map fun _ => "_"
      let last' ← copyPattern here n last
      return alt.setArg 1 (replaceStx (fun s => if s == last then some last' else none) alt[1])
    out := out.set! i (out[i]!.setArg 1 (d.setArg 3 (d[3].setArg 0 (d[3][0].setArg 0 (d[3][0][0].setArg 0 (mkNullNode alts))))))
  -- the copies, each a carrier of the block; a copy's fields may nest further
  let level ← do
    let (_, r) ← signature d0[2]
    let (_, r) ← telescope r
    text r
  let mut done := 0
  let mut copies := #[]
  while done < (← table.get).size do
    let n := (← table.get)[done]!.2
    done := done + 1
    let some (.inductInfo info) := (← getEnv).find? n.ind | unreachable!
    let args ← n.args.mapM parseTerm
    let mut cs := #[]
    -- indexed by what the arguments name, each constructor binding it first
    let idxPis := String.join ((n.idx ++ n.cidx).map fun (x, t) => "(" ++ x.toString ++ " : " ++ t ++ ") → ").toList
    for ctor in info.ctors do
      let (fs, res) ← ctorAt n.ind ctor args
      -- explicitly, as the recursion over a nesting at locals binds them
      let mut binders := n.idx.map fun (x, t) => "(" ++ x.toString ++ " : " ++ t ++ ")"
      let idxNames := n.idx.map (·.1.toString)
      -- an index renamed apart from the original's fields is what it was, to the nestings in them
      let locals' ← n.idx.mapM fun (x, t) => do return (x, ← parseTerm t)
      for (fname, bi, fty) in fs do
        let fty ← replaceNested members ps first paramsText table locals' (← parseTerm fty)
        binders := binders.push (bracket bi (fname.toString ++ " : " ++ (← text fty)))
      let res ← res.mapM fun a => do return par (← text (← replaceNested members ps first paramsText table locals' (← parseTerm a)))
      let resArgs := (if paramsText.isEmpty then #[] else #[paramsText]) ++ idxNames ++ res
      let result := if resArgs.isEmpty then n.copy.toString else n.copy.toString ++ " " ++ join resArgs
      cs := cs.push ("  | " ++ ctor.getString! ++ " " ++ String.intercalate " " binders.toList ++ " : " ++ result)
    let src := "inductive " ++ n.copy.toString ++ " " ++ paramsDecl ++ " : " ++ idxPis ++ level ++ " where\n" ++ String.intercalate "\n" cs.toList
    let .ok stx := Parser.runParserCategory (← getEnv) `command src
      | throwError "IR frontend generated an invalid copy:\n{src}"
    copies := copies.push stx
  return some { elems := out ++ copies, original := elems, nestings := (← table.get).map (·.2),
                ctors, decoders := decoderNestings, heldProps, heldDecoders }

/-- The argument starting at `i` in `a` past blanks: a bracketed group or a run up to a blank or
a closing bracket, with where it ends, or `none` where there is none there. -/
private def argAt (a : Array Char) (i : Nat) : Option (String × Nat) := Id.run do
  let mut i := i
  while i < a.size && a[i]! == ' ' do i := i + 1
  if i ≥ a.size then return none
  let c := a[i]!
  if c == ')' || c == ']' || c == '}' || c == '⟩' || c == ',' || c == ':' || c == '=' || c == '\n' then return none
  let opens := ['(', '[', '{', '⟨']
  let closes := [')', ']', '}', '⟩']
  let start := i
  if opens.contains c then
    let mut depth := 0
    while i < a.size do
      let d := a[i]!
      if opens.contains d then depth := depth + 1
      else if closes.contains d then
        depth := depth - 1
        if depth == 0 then return some (String.mk (a.extract start (i + 1)).toList, i + 1)
      i := i + 1
    return none
  while i < a.size && !(a[i]! == ' ' || a[i]! == '\n' || closes.contains a[i]! || a[i]! == ',') do i := i + 1
  -- an operator is no argument
  let s := String.mk (a.extract start i).toList
  if s.all (fun c => !(c.isAlphanum || c == '_' || c == '\'' || c == '.' || c == '@' || c.val > 127)) then return none
  return some (s, i)

/-- `s` with every occurrence of `head`, not part of a longer name, and the `k` arguments after
it replaced by `f` of those; where fewer follow, by `f` at fresh names under a `fun`. -/
private def replaceApp (s head : String) (k : Nat) (f : Array String → String) : String := Id.run do
  if k == 0 then return replaceName s head (f #[])
  if (cutAtWord qualChar qualChar s head).size == 1 then return s
  let a := s.toList.toArray
  let o := head.toList.toArray
  let mut out := ""
  let mut i := 0
  while i < a.size do
    if a.extract i (i + o.size) == o && (i == 0 || !qualChar a[i-1]!) &&
        (i + o.size == a.size || !qualChar a[i + o.size]!) then
      let mut j := i + o.size
      let mut args := #[]
      while args.size < k do
        match argAt a j with
        | some (x, j') => args := args.push x; j := j'
        | none => break
      if args.size == k then
        out := out ++ f args
      else
        let fresh := (Array.range (k - args.size)).map fun t => "_ir_a" ++ toString t
        out := out ++ "(fun " ++ join fresh ++ " => " ++ f (args ++ fresh) ++ ")"
      i := j
    else
      out := out.push a[i]!
      i := i + 1
  return out

/-- `s` with the names `xs` replaced by the terms `ts` at once. -/
private def substNames (s : String) (xs : Array Name) (ts : Array String) : String := Id.run do
  let mut s := s
  for i in [:xs.size] do s := replaceName s xs[i]!.toString ("_ir_subst" ++ toString i)
  for i in [:xs.size] do s := replaceName s ("_ir_subst" ++ toString i) (par ts[i]!)
  return s

/-- Text the block's generators wrote over the copies, over the originals: a
copy as the application it copies, a copy's constructor as the original's, a
hidden constructor or decoder by its own name. -/
private def deCopy (b : Block) (dn : Denested) (s : String) : CommandElabM String := do
  let pa := pArgs b
  let paS := if pa.isEmpty then "" else " " ++ join pa
  let mut s := s
  for n in dn.nestings do
    let some (.inductInfo info) := (← getEnv).find? n.ind | continue
    -- at the copy's indices, the original at what they are; an indexed family's own indices
    -- are its constructors' fields
    let xs := n.idx.map (·.1)
    let k := xs.size
    let ys := xs ++ n.cidx.map (·.1)
    let origAt (ts : Array String) := par (substNames n.orig ys ts)
    for ctor in info.ctors do
      s := replaceApp s ("@" ++ n.copy.toString ++ "." ++ ctor.getString! ++ paS) k fun ts =>
        "@" ++ ctor.toString ++ " " ++ join (n.args.map fun a => par (substNames a xs ts))
    let k := ys.size
    s := replaceApp s ("@" ++ n.copy.toString ++ paS) k origAt
    s := replaceApp s (n.copy.toString ++ paS) k origAt
    -- as the denesting writes it: at the explicit parameters
    let explicit := (b.params.filter (·.info == .default)).map (pname ∘ Binder.name)
    s := replaceApp s (n.copy.toString ++ (if explicit.isEmpty then "" else " " ++ join explicit)) k origAt
  for (m, c) in dn.ctors do
    s := replaceName s (m ++ hidden c).toString (m ++ c).toString
    s := replaceName s (hidden c).toString c.toString
  for (d, _) in dn.decoders do
    s := replaceName s (hidden d).toString d.toString
  for d in dn.heldDecoders do
    s := replaceName s (hidden d).toString d.toString
  for d in dn.heldProps do
    -- its constructors by the writer's names, which the published ones have
    if let some m := b.members.find? (·.name == hidden d) then
      for c in m.ctors do
        s := replaceName s (hidden d ++ c.name).toString (d ++ c.name).toString
    s := replaceName s (hidden d).toString d.toString
  return s

open Lean.Meta in
/-- `e` read over the originals: `ofOrig` of a thing is the thing, a copy's constructor the
original's, a hidden member the writer's, at its indices so read. -/
private partial def heldReadBack (b : Block) (dn : Denested) (ns : Name) (ps : Array Expr) (e : Expr) : MetaM Expr := do
  let go := heldReadBack b dn ns ps
  match e with
  | .app .. | .const .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    let .const n us := f | return mkAppN (← go f) (← args.mapM go)
    let extra := args.extract ps.size args.size
    -- `ofOrig ps x`
    if dn.nestings.any (fun nest => ns ++ nest.copy ++ `ofOrig == n) then return ← go extra.back!
    if let some nest := dn.nestings.find? (fun nest => ns ++ nest.copy == n.getPrefix) then
      let cp ← getConstInfo (ns ++ nest.copy ++ `toOrig)
      let orig ← forallTelescope cp.type fun xs o => mkLambdaFVars xs.pop o
      -- a copy indexed by locals takes them first, `cons n v l`: the original at them
      let nIdx := nest.idx.size
      let idxArgs ← (extra.extract 0 nIdx).mapM go
      let app := (orig.instantiateLevelParams cp.levelParams us).beta (ps ++ idxArgs)
      -- an indexed family's constructor at its parameters alone: its indices are its fields'
      let (ind, ivs, pars) ← lambdaTelescope app fun _ body => do
        let body ← whnfR body
        let .const ind ivs := body.getAppFn | return (Name.anonymous, [], #[])
        let some (.inductInfo ii) := (← getEnv).find? ind | return (Name.anonymous, [], #[])
        return (ind, ivs, body.getAppArgs.extract 0 ii.numParams)
      if ind.isAnonymous then return mkAppN f (← args.mapM go)
      return mkAppN (mkConst (ind ++ Name.mkSimple n.getString!) ivs)
        (pars ++ (← (extra.extract nIdx extra.size).mapM go))
    if let some d := dn.heldProps.find? (fun d => ns ++ hidden d == n) then
      return mkAppN (mkConst (ns ++ d) us) (ps ++ (← extra.mapM go))
    return mkAppN f (← args.mapM go)
  | .forallE n d body bi => return .forallE n (← go d) (← go body) bi
  | .lam n d body bi => return .lam n (← go d) (← go body) bi
  | .mdata m x => return .mdata m (← go x)
  | _ => return e

open Lean.Meta in
/-- A `Prop` member indexed by a nested application: `P` is the member over the copy at `ofOrig`, and
its constructors what they are there.  The kernel takes each by unfolding. -/
private partial def publishHeldProps (b : Block) (dn : Denested) (ns : Name) (first : Bool) : TermElabM Unit := do
  let np := b.params.size
  -- what a binder at a copy is at, with the old one standing for its `ofOrig`
  let rec overOrig (ty : Expr) (news args : Array Expr) (k : Array Expr → Array Expr → Expr → MetaM (Expr × Expr)) :
      MetaM (Expr × Expr) := do
    match ty with
    | .forallE n d body bi =>
      let d' := d.headBeta
      let cp? := dn.nestings.find? fun nest => d'.getAppFn.isConstOf (ns ++ nest.copy)
      if let some nest := cp? then
        -- at the copy's parameters and indices, `List (V n)`'s `n`
        let ofO := mkAppN (← mkConstWithLevelParams (ns ++ nest.copy ++ `ofOrig)) d'.getAppArgs
        let oty ← whnfCore (← inferType ofO)
        let .forallE _ orig _ _ := oty | throwError "`ofOrig` takes nothing"
        withLocalDecl n bi orig fun y =>
          overOrig (body.instantiate1 (mkApp ofO y)) (news.push y) (args.push (mkApp ofO y)) k
      else
        let ps := args.extract 0 np
        let shown ← if args.size < np then pure d' else heldReadBack b dn ns ps d'
        withLocalDecl n bi shown fun y =>
          overOrig (body.instantiate1 y) (news.push y) (args.push y) k
    | _ => k news args ty
  for d in dn.heldProps do
    let raw := ns ++ hidden d
    let info ← getConstInfo raw
    unless first do
      let (type, value) ← overOrig info.type #[] #[] fun news args concl => do
        return (← mkForallFVars news concl,
          ← mkLambdaFVars news (mkAppN (mkConst raw (info.levelParams.map mkLevelParam)) args))
      Lean.Elab.MultiuniverseInductive.addDef (ns ++ d) info.levelParams type value (compile := false) (hints := some .abbrev)
      setReducibleAttribute (ns ++ d)
      -- the block's, so that its eliminators name their universes as Lean's do
      blockConsts.modify (·.insert (ns ++ d))
    if first then
      let some m := b.members.find? (·.name == hidden d) | continue
      for c in m.ctors do
        let cn := raw ++ c.name
        let ci ← getConstInfo cn
        let cst := mkConst cn (ci.levelParams.map mkLevelParam)
        let (type, value) ← overOrig ci.type #[] #[] fun news args concl => do
          return (← mkForallFVars news (← heldReadBack b dn ns (args.extract 0 np) concl),
            ← mkLambdaFVars news (mkAppN cst args))
        if m.prop then
          addDeclNamed (.thmDecl { name := ns ++ d ++ c.name, levelParams := ci.levelParams, type, value })
        else
          -- a data constructor is the copy's at `ofOrig`, unfolding to it
          Lean.Elab.MultiuniverseInductive.addDef (ns ++ d ++ c.name) ci.levelParams type value
            (hints := some .abbrev)
          setReducibleAttribute (ns ++ d ++ c.name)

/-- The copies, each after those its constructors have fields of: of two that do not need one
another, the one found later first. -/
private def copyOrder (b : Block) (dn : Denested) : Array Nat := Id.run do
  let copyOf (k : Nat) : Option Nat := dn.nestings.findIdx? (·.copy == b.members[k]!.name)
  let needs (i : Nat) : Array Nat :=
    (b.members.find? (·.name == dn.nestings[i]!.copy)).elim #[] fun m =>
      m.ctors.flatMap fun c => c.fields.filterMap fun f => f.target.bind fun (j, _) => copyOf j
  let rec visit (fuel : Nat) (out : Array Nat) (i : Nat) : Array Nat :=
    match fuel with
    | 0 => out
    | fuel + 1 =>
      if out.contains i then out else
        let out := (needs i).foldl (init := out) fun out j => if j == i then out else visit fuel out j
        if out.contains i then out else out.push i
  let mut out := #[]
  for i in (Array.range dn.nestings.size).reverse do out := visit (dn.nestings.size + 1) out i
  return out

/-- `e` is `pat` with something for each of its loose variables. -/
private partial def fitsHoles (pat e : Expr) : Bool :=
  if pat.isBVar || pat == e then true
  else match pat, e with
    | .app f a, .app g b => fitsHoles f g && fitsHoles a b
    | .mdata _ p, e => fitsHoles p e
    | p, .mdata _ e => fitsHoles p e
    | _, _ => false

open Lean.Meta in
/-- The public eliminators of a denested block with a `Prop` member.  Over the copies the block is
as any other, and `Mumi.Displayed` builds its one recursion.  What is published is that at motives
and minor premises moved across the bridge, stated over the originals; a nesting's own by the
kernel's recursion over the original, and a rule at a constructor with a field at a copy by the
round trip.  Where it cannot be built, the two recursions stand under the public names. -/
private def publishNestedJoint (b : Block) (dn : Denested) (ns : Name) : CommandElabM Unit := do
  let first := ns ++ b.members[0]!.name
  -- with equations, the eliminators go under names of their own, to be read over `=`
  let eqs := (← equations.get).getD default
  let over := !eqs.copies.isEmpty
  let named (s : String) : Name := Name.mkSimple (if over then overPrefix ++ s else s)
  let isEq (m : Member) : Bool := eqs.copies.any (·.1 == m.name)
  let copyOfMember (m : Member) := dn.nestings.findIdx? (·.copy == m.name)
  let written := b.members.filter (copyOfMember · |>.isNone)
  let writtenIdx := (Array.range b.members.size).filter fun k => (copyOfMember b.members[k]!).isNone
  let props := (Array.range b.members.size).filter fun k => b.members[k]!.prop
  let datas := (Array.range b.members.size).filter fun k => !b.members[k]!.prop
  let heldOf (m : Member) : Option Name := dn.heldProps.find? (hidden · == m.name)
  let publicName (m : Member) : Name := ns ++ (heldOf m).getD m.name
  let publicCtor (m : Member) (c : Ctor) : Name :=
    match dn.ctors.find? fun (mn, cn) => mn == m.name && hidden cn == c.name with
    | some (_, cn) => ns ++ m.name ++ cn
    | none => publicName m ++ c.name
  -- a proof with a constructor taking a field at a copy: its case split is cut out of its
  -- recursion, which is stated at the originals
  let fieldAtCopy (m : Member) : CoreM Bool := do
    let env ← Lean.getEnv
    return m.prop && m.ctors.any fun c =>
      match env.find? (ns ++ m.name ++ c.name) with
      | some ci => (ci.type.find? fun e => match e with
          | .const n _ => dn.nestings.any (ns ++ ·.copy == n)
          | _ => false).isSome
      | none => false
  let fallback : TermElabM Unit := do
    for k in writtenIdx do
      let m := b.members[k]!
      let n := ns ++ m.name
      let small := n ++ Name.mkSimple "_nested__prop_rec"
      let hasSmall := (← Lean.getEnv).contains small
      -- over a copy, and with no recursion over the originals: the raw one, as it is
      let src := if !m.prop then (if dn.heldProps.isEmpty then n ++ `_data_rec else n ++ `_nested_rec)
        else if hasSmall then small else n ++ `_nested_rec
      Mumi.restate src (publicName m ++ `rec)
    if dn.heldProps.isEmpty then
      for i in [:dn.nestings.size] do
        Mumi.restate (first ++ Name.mkSimple s!"_data_rec_{i + 1}") (first ++ Name.mkSimple s!"rec_{i + 1}")
  -- a `Prop` member's case split, under the binder names the writer's constructors give it
  let publishCases (motiveAt : Nat → Name) : TermElabM Unit := do
    for k in props do
      let m := b.members[k]!
      let n := ns ++ m.name
      -- stated at the originals, a case split is cut out of the recursion
      if (heldOf m).isSome then continue
      if isEq m then continue
      if (← fieldAtCopy m) && (← Lean.getEnv).contains (n ++ named "rec") then continue
      let env ← Lean.getEnv
      -- the one into `Prop`, where the encoding's own eliminates into any sort
      let small := n ++ Name.mkSimple "_nested__prop_casesOn"
      let cases := if env.contains small then small else n ++ `_nested_casesOn
      -- which keeps a name of its own, as `publishJoint` has it
      if env.contains small then
        Mumi.restate (n ++ `_nested_rec) (n ++ named "induct")
        Lean.Elab.MultiuniverseInductive.markElabAsElim (n ++ named "induct") (induction := true)
        Mumi.restate (n ++ `_nested_casesOn) (n ++ named "casesD")
        Lean.Elab.MultiuniverseInductive.markElabAsElim (n ++ named "casesD") (induction := false)
        for c in m.ctors do
          Mumi.restate (n ++ Name.mkSimple s!"_nested_rec_{c.name}") (n ++ named s!"induct_{c.name}")
      Mumi.addMajorFirst b.params.size n cases (n ++ `_nested_casesOn_major)
      let info ← Lean.getConstInfo (n ++ `_nested_casesOn_major)
      let ctorNames := m.ctors.map (·.name.toString)
      let rec rename : Lean.Expr → Nat → Lean.Expr
        | .forallE x d e bi, i =>
          let s := x.toString
          let x' :=
            if s == "motive" then motiveAt k
            else if s == "_ir_self" then `t
            else match ctorNames.find? (fun c => s.startsWith "_ir_minor_" && s.endsWith ("_" ++ c)) with
              | some c => Name.mkSimple c
              | none => x
          .forallE x' (rename d 0) (rename e (i + 1)) bi
        | e, _ => e
      addDeclNamed (.thmDecl { name := n ++ named "casesOn", levelParams := info.levelParams
                               type := rename info.type 0
                               value := Lean.mkConst info.name (info.levelParams.map Lean.mkLevelParam) })
      Lean.Elab.MultiuniverseInductive.markElabAsElim (n ++ named "casesOn") (induction := false)
  liftTermElabM do
    let np := b.params.size
    let env0 ← Lean.getEnv
    try
      -- the recursion over the copies
      let envNow ← Lean.getEnv
      -- the members a recursor has a motive for, in its order, which need not be the block's: a
      -- copy of `Eq` may come before a `Prop` member written, or be in another component
      let scopeOf (source : Name) (dflt : Array Nat) : Lean.MetaM (Array Nat) := do
        let some info := envNow.find? source | return dflt
        let found ← forallTelescope info.type fun xs _ => do
          let mut found : Array Nat := #[]
          for x in xs do
            let k? ← forallTelescope (← inferType x) fun ys c => do
              unless c.isSort do return none
              let some y := ys.back? | return none
              let .const h _ := (← inferType y).getAppFn | return none
              return b.members.findIdx? (ns ++ ·.name == h)
            if let some k := k? then found := found.push k
          return found
        return if found.isEmpty || !found.all dflt.contains then dflt else found
      let raw : Array Mumi.Displayed.Member ← b.members.mapM fun m => do
        let small := ns ++ m.name ++ Name.mkSimple "_nested__prop_rec"
        let source := if m.prop && envNow.contains small then small else ns ++ m.name ++ `_nested_rec
        let scope ← scopeOf source (if m.prop then props else datas)
        return {
          name := ns ++ m.name, prop := m.prop, ctors := m.ctors.map (ns ++ m.name ++ ·.name)
          scope := scope, source := source, out := ns ++ m.name ++ `_nested_joint
          minorNames := m.ctors.map fun c => Name.mkSimple (publicCtor m c).getString! }
      -- its statements over the originals
      let copies ← dn.nestings.mapM fun nest => do
        let ofO ← Lean.getConstInfo (ns ++ nest.copy ++ `ofOrig)
        forallTelescope ofO.type fun xs _ => do
          let some x := xs.back? | throwError "`ofOrig` takes nothing"
          let ty ← Lean.instantiateMVars (← inferType x)
          -- an indexed family at its parameters, its own indices the copy's last
          let nc := nest.cidx.size
          let ty := Lean.mkAppN ty.getAppFn (ty.getAppArgs.extract 0 (ty.getAppNumArgs - nc))
          let front := xs.pop.extract 0 (xs.size - 1 - nc)
          -- a local is explicit in the motives and the minor premises
          withNewBinderInfos ((front.extract np front.size).map fun x => (x.fvarId!, .default)) do mkLambdaFVars front ty
      let targetsM ← written.mapM fun m => do
        let n := publicName m
        let info ← Lean.getConstInfo n
        return ({ app := Lean.mkConst n (info.levelParams.map Lean.mkLevelParam), prop := m.prop
                  ctors := m.ctors.map (publicCtor m), out := n ++ named "rec" } : Mumi.Displayed.Target)
      let targetsC ← (Array.range copies.size).mapM fun i => do
        let app := copies[i]!
        let Lean.Expr.const ind _ ← lambdaTelescope app fun _ body => pure body.getAppFn
          | throwError "a nesting with no inductive at its head"
        let ii ← Lean.getConstInfoInduct ind
        return ({ app, prop := false, ctors := ii.ctors.toArray
                  out := first ++ Name.mkSimple s!"rec_{i + 1}" } : Mumi.Displayed.Target)
      let targets := targetsM ++ targetsC
      let rawOf (t : Nat) : Nat :=
        if t < written.size then writtenIdx[t]!
        else (b.members.findIdx? (·.name == dn.nestings[t - written.size]!.copy)).getD 0
      let copyName (i : Nat) : Name := ns ++ dn.nestings[i]!.copy
      let copyHead (ty : Lean.Expr) : Option Name := do
        let .const h _ := ty.getAppFn | none
        let i ← dn.nestings.findIdx? (ns ++ ·.copy == h)
        some (copyName i)
      -- `ty` is at the nesting `app` (at the parameters): an indexed family's at any indices, one
      -- at a constructor's locals at any for them
      let isAt (app ty : Lean.Expr) : Bool :=
        let body := app.getLambdaBody
        app == ty || (ty.getAppFn == body.getAppFn && ty.getAppNumArgs ≥ body.getAppNumArgs
          && fitsHoles body (Lean.mkAppN ty.getAppFn (ty.getAppArgs.extract 0 body.getAppNumArgs)))
      -- the locals a target takes before its major and its own indices
      let localsOf (t : Nat) (ps : Array Lean.Expr) : Nat :=
        (targets[t]!.app.beta ps).getNumHeadLambdas
      -- the order of the motives: the copies of `Eq` among the nestings, each after the last a
      -- constructor's field is of before one is of it, as Lean comes to them
      let perm : Array Nat ← if !over then pure (Array.range targets.size) else do
        let members := (Array.range written.size).filter (!isEq written[·]!)
        let eqTs := (Array.range written.size).filter (isEq written[·]!)
        let mut placed : Array (Nat × Nat) := #[]
        let mut seen := 0
        for t in members do
          for c in targets[t]!.ctors do
            let ty ← instantiateForall (← Lean.getConstInfo c).type #[]
            (placed, seen) ← forallTelescope ty fun fs _ => do
              let ps := fs.extract 0 np
              let mut placed := placed
              let mut seen := seen
              for f in fs.extract np fs.size do
                let fty ← forallTelescope (← inferType f) fun _ body => Lean.instantiateMVars body
                for e in eqTs do
                  if fty.getAppFn.isConstOf targets[e]!.app.constName! && !placed.any (·.1 == e) then
                    placed := placed.push (e, seen)
                for i in [:copies.size] do
                  let app := copies[i]!.beta ps
                  let (_, _, app) ← lambdaMetaTelescope app
                  if app.getAppFn == fty.getAppFn then
                    if (← withoutModifyingState (isDefEqGuarded
                        (Lean.mkAppN fty.getAppFn (fty.getAppArgs.extract 0 app.getAppNumArgs)) app)) then
                      seen := max seen (i + 1)
              return (placed, seen)
        let mut out := members
        for i in [:copies.size + 1] do
          for (e, at_) in placed do if at_ == i then out := out.push e
          if i < copies.size then out := out.push (written.size + i)
        for e in eqTs do unless out.contains e do out := out.push e
        pure out
      let targets := if !over then targets else targets.mapIdx fun t tgt =>
        if t < written.size && !isEq written[t]! then tgt else
          let at_ := (perm.idxOf? t).getD 0 - (written.filter (!isEq ·)).size
          { tgt with out := first ++ named s!"rec_{at_ + 1}" }
      let raw := if !over then raw else perm.map fun t =>
        let m := raw[rawOf t]!
        { m with scope := (m.scope.map fun k => (perm.findIdx? (rawOf · == k)).getD k) }
      -- the induction over everything takes the data, the copies among them, and then the proofs
      let allOrder := (← scopeOf (first ++ `_nested_recAll) (datas ++ props)).map fun k =>
        if over then (perm.findIdx? (rawOf · == k)).getD k else k
      unless ← Mumi.Displayed.buildJoint { numParams := np, members := raw, internal := "_nested_", allOrder } do
        throwError "no recursion over the copies"
      let stmts ← Mumi.Displayed.statementsOverNesting np (perm.map (targets[·]!)) first
      let statements := (Array.range targets.size).map fun t => stmts[(perm.idxOf? t).getD 0]!
      -- `c` at `pre`, then at what the type of `x` says, then at `x`
      let atX (c : Lean.Expr) (pre : Array Lean.Expr) (x : Lean.Expr) : Lean.MetaM Lean.Expr := do
        let ty ← instantiateForall (← inferType c) pre
        let (ms, _, _) ← forallMetaTelescopeReducing ty
        let some last := ms.back? | throwError "{c} takes nothing"
        unless ← isDefEq (← inferType last) (← inferType x) do
          throwError "{x} is not where {c} takes it"
        let args ← ms.pop.mapM Lean.instantiateMVars
        return Lean.mkAppN c (pre ++ args.push x)
      let nMotives := targets.size
      let nMinors := targets.foldl (fun a t => a + t.ctors.size) 0
      let rawInfo ← Lean.getConstInfo (ns ++ b.members[0]!.name ++ `_nested_joint)
      let lps := rawInfo.levelParams
      let us := lps.map Lean.mkLevelParam
      let cst (n : Name) : Lean.MetaM Lean.Expr := Lean.mkConstWithLevelParams n
      -- the targets in the order a statement binds them
      let order ← forallBoundedTelescope statements[0]! (np + nMotives) fun xs _ => do
        let ps := xs.extract 0 np
        (xs.extract np xs.size).mapM fun mot => do
          forallTelescope (← inferType mot) fun zs _ => do
            -- a displayed motive takes values, and its major is last
            let majorTy ← Lean.instantiateMVars (← inferType zs.back!)
            let some q := (Array.range targets.size).find? fun q =>
                if targets[q]!.app.isConst then majorTy.getAppFn.isConstOf targets[q]!.app.constName!
                else isAt (targets[q]!.app.beta ps) majorTy
              | throwError "a motive of no target"
            return q
      let toO (cp : Name) (ps : Array Lean.Expr) (x : Lean.Expr) : Lean.MetaM Lean.Expr := do
        atX (← cst (cp ++ `toOrig)) ps x
      let ofO (cp : Name) (ps : Array Lean.Expr) (x : Lean.Expr) : Lean.MetaM Lean.Expr := do
        atX (← cst (cp ++ `ofOrig)) ps x
      -- the raw motives and minor premises, from the public ones
      -- `h` at a type with each of `xs` read through its round trip
      let aroundTrips (ps : Array Lean.Expr) (h : Lean.Expr) (xs : Array (Lean.Expr × Name)) : Lean.MetaM Lean.Expr := do
        let mut out := h
        for (x, cp) in xs do
          let ty ← Lean.instantiateMVars (← inferType out)
          unless ty.containsFVar x.fvarId! do continue
          let there ← ofO cp ps (← toO cp ps x)
          let xTy ← inferType x
          let fam ← withLocalDeclD `y xTy fun y => mkLambdaFVars #[y] (ty.replaceFVar x y)
          let e := (← atX (← cst (cp ++ `ofOrig_toOrig)) ps x)
          let eq := Lean.mkApp6 (Lean.mkConst ``congrArg [← getLevel xTy, (Lean.mkLevelSucc .zero)]) xTy (Lean.mkSort .zero) x there fam
            (← mkEqSymm e)
          out := Lean.mkApp4 (Lean.mkConst ``Eq.mp [.zero]) ty (fam.beta #[there]) eq out
        return out
      let isHeldType (ty : Lean.Expr) : Bool :=
        dn.heldProps.any fun d => ty.getAppFn.isConstOf (ns ++ hidden d)
      let rawAt (front : Array Lean.Expr) : Lean.Elab.TermElabM (Array Lean.Expr × Array Lean.Expr) := do
        let ps := front.extract 0 np
        let mots := front.extract np (np + nMotives)
        let mins := front.extract (np + nMotives) front.size
        let mut motTy ← instantiateForall rawInfo.type ps
        let mut rawMotsAcc : Array Lean.Expr := #[]
        for q in [:order.size] do
          let tgt := order[q]!
          let .forallE _ d body _ := motTy | throwError "too few motives"
          let m := mots[q]!
          let v ← if tgt < written.size then
              if (heldOf written[tgt]!).isNone then pure m else
              -- over a copy: the writer's at each index's original, the proof carried across
              forallTelescope (← Core.betaReduce d) fun zs _ => do
                let mut args := #[]
                let mut across := #[]
                for z in zs.pop do
                  let zty ← Lean.instantiateMVars (← inferType z)
                  match copyHead zty with
                  | some cp =>
                    args := args.push (← toO cp ps z)
                    across := across.push (z, cp)
                  | none => args := args.push z
                mkLambdaFVars zs (Lean.mkAppN m (args.push (← aroundTrips ps zs.back! across)))
            else
              let copy := copyName (tgt - written.size)
              -- over the copy's indices, which the public motive takes first
              forallTelescope (← inferType (Lean.mkAppN (← cst copy) ps)) fun is _ => do
                withLocalDeclD `c (Lean.mkAppN (← cst copy) (ps ++ is)) fun c => do
                  mkLambdaFVars (is.push c) (Lean.mkAppN m (is.push (← toO copy ps c)))
          rawMotsAcc := rawMotsAcc.push v
          motTy := body.instantiate1 v
        let rawMots := rawMotsAcc
        let mut remaining := motTy
        let mut acc : Array Lean.Expr := #[]
        let mut mi := 0
        for tgt in order do
          let m := b.members[rawOf tgt]!
          for c in m.ctors do
            let .forallE _ d body _ := remaining | throwError "a minor premise too few"
            let v ← forallTelescope d fun args concl => do
              let nf := (← forallTelescope (← Lean.getConstInfo (ns ++ m.name ++ c.name)).type fun xs _ => pure xs.size) - np
              let fs := args.extract 0 nf
              let ihs := args.extract nf args.size
              let mut vals := #[]
              let mut across := #[]
              let mut proofsOver : Array Lean.Expr := #[]
              for f in fs do
                let fty ← Lean.instantiateMVars (← inferType f)
                match copyHead fty with
                | some cp =>
                  vals := vals.push (← toO cp ps f)
                  across := across.push (f, cp)
                | none =>
                  if isHeldType fty then
                    -- a proof over a copy, at the original the writer has its index at
                    vals := vals.push (← aroundTrips ps f across)
                    proofsOver := proofsOver.push f
                  else vals := vals.push f
              let mut out := Lean.mkAppN mins[mi]! (vals ++ ihs)
              -- a proof's constructor at a copy: its statement displays the data's values, which
              -- are cast along `ofOrig (toOrig x) = x` (below); along the same equation, over the
              -- field and the equation at once, so that at `rfl` the cast is gone
              if tgt < written.size && m.prop && !across.isEmpty then
                let rec along (k : Nat) (ty : Lean.Expr) : Lean.MetaM Lean.Expr := do
                  if h : k < across.size then
                    let (x, cp) := across[k]
                    let there ← ofO cp ps (← toO cp ps x)
                    let e := (← atX (← cst (cp ++ `ofOrig_toOrig)) ps x)
                    let xTy ← inferType x
                    let tO ← toO cp ps x
                    -- `toOrig x` stays as it is: the public readings are at it
                    withLocalDeclD `o (← inferType tO) fun o => do
                      let ty0 := (ty.replace fun s => if s == e then some (Lean.mkFVar ⟨`_ir_e⟩) else none)
                      let ty0 := ty0.replace fun s => if s == tO then some o else none
                      withLocalDeclD `y xTy fun y => do
                        withLocalDeclD `ey (← mkEq there y) fun ey => do
                          let body := ((ty0.replaceFVar (Lean.mkFVar ⟨`_ir_e⟩) ey).replaceFVar x y).replaceFVar o tO
                          let motive ← mkLambdaFVars #[y, ey] body
                          let atThere := (motive.beta #[there, ← mkEqRefl there])
                          let inner ← along (k + 1) (← Core.betaReduce atThere)
                          return Lean.mkAppN (Lean.mkConst ``Eq.rec [.zero, ← getLevel xTy])
                            #[xTy, there, motive, inner, x, e]
                  else return out
                out ← along 0 (← Core.betaReduce concl)
              -- a member's constructor at a copy: along `ofOrig (toOrig x) = x`, a field at a time
              if tgt < written.size && !m.prop then
                let fam := concl.appFn!
                let major := concl.appArg!
                let mut done : Array Lean.Expr := #[]
                for (x, cp) in across do
                  let there ← ofO cp ps (← toO cp ps x)
                  -- the fields after this one still round the trip, those before do not
                  let mut rest := major
                  for (y, cq) in across do
                    if y == x || done.contains y then continue
                    rest := rest.replaceFVar y (← ofO cq ps (← toO cq ps y))
                  let rest' := rest
                  let xTy ← inferType x
                  let e := (← atX (← cst (cp ++ `ofOrig_toOrig)) ps x)
                  let lA ← getLevel (Lean.mkApp fam major)
                  let famAt ← withLocalDeclD `y xTy fun y => do
                    mkLambdaFVars #[y] (Lean.mkApp fam (rest'.replaceFVar x y))
                  let dependents ← proofsOver.filterM fun p => do
                    return (← Lean.instantiateMVars (← inferType p)).containsFVar x.fvarId!
                  if dependents.isEmpty then
                    let A := famAt.beta #[there]
                    let B := famAt.beta #[x]
                    let eq := Lean.mkApp6 (Lean.mkConst ``congrArg [← getLevel xTy, Lean.mkLevelSucc lA])
                      xTy (Lean.mkSort lA) there x famAt e
                    out := Lean.mkApp4 (Lean.mkConst ``cast [lA]) A B eq out
                  else
                    -- a proof over this field follows it along, which the equation has to say
                    let later := across.filter fun (z, _) => z != x && !done.contains z
                    let atStage (y ey : Lean.Expr) : Lean.MetaM Lean.Expr := do
                      let mut e' := rest'.replaceFVar x y
                      for p in dependents do
                        let pl ← aroundTrips ps p later
                        let tyL ← Lean.instantiateMVars (← inferType pl)
                        let pThere ← aroundTrips ps pl #[(x, cp)]
                        let tyAt ← withLocalDeclD `z xTy fun z => mkLambdaFVars #[z] (tyL.replaceFVar x z)
                        let eqTy := Lean.mkApp6 (Lean.mkConst ``congrArg [← getLevel xTy, (Lean.mkLevelSucc .zero)])
                          xTy (Lean.mkSort .zero) there y tyAt ey
                        e' := e'.replaceFVar p (Lean.mkApp4 (Lean.mkConst ``Eq.mp [.zero]) (tyAt.beta #[there]) (tyAt.beta #[y]) eqTy pThere)
                      return Lean.mkApp fam e'
                    let thereEqThere := Lean.mkApp2 (Lean.mkConst ``Eq.refl [← getLevel xTy]) xTy there
                    let A ← atStage there thereEqThere
                    let eqLvl := Lean.mkLevelSucc lA
                    let motiveE ← withLocalDeclD `y xTy fun y => do
                      let eTy ← mkEq there y
                      withLocalDeclD `ey eTy fun ey => do
                        let B' ← atStage y ey
                        mkLambdaFVars #[y, ey] (Lean.mkApp3 (Lean.mkConst ``Eq [eqLvl]) (Lean.mkSort lA) A B')
                    let refl := Lean.mkApp2 (Lean.mkConst ``Eq.refl [eqLvl]) (Lean.mkSort lA) A
                    let eq := Lean.mkAppN (Lean.mkConst ``Eq.rec [.zero, ← getLevel xTy])
                      #[xTy, there, motiveE, refl, x, e]
                    out := Lean.mkApp4 (Lean.mkConst ``cast [lA]) A (Lean.mkApp fam (rest'.replaceFVar x x)) eq out
                  done := done.push x
              -- a copy's constructor: in lower mode the copy's `toOrig` is the original's
              -- constructor only by its rule, along which the original's minor premise is cast
              if tgt ≥ written.size && b.lower then
                let copy := copyName (tgt - written.size)
                let rule := copy ++ Name.mkSimple ("toOrig_" ++ c.name.toString)
                if (← Lean.getEnv).contains rule then
                  let goal ← Core.betaReduce (← Lean.instantiateMVars concl)
                  let ri ← Lean.getConstInfo rule
                  let prf := Lean.mkConst rule (← ri.levelParams.mapM fun _ => Lean.Meta.mkFreshLevelMVar)
                  let (ms, _, rty) ← forallMetaTelescope (← inferType prf)
                  if let some (_, l, r) := rty.eq? then
                    if let some sub := goal.find? fun t => t.isAppOf (copy ++ `toOrig) && t.getAppNumArgs == l.getAppNumArgs then
                      if ← isDefEq l sub then
                        let eq ← Lean.instantiateMVars (Lean.mkAppN prf ms)
                        let r ← Lean.instantiateMVars r
                        let body ← kabstract goal sub
                        let motive ← withLocalDeclD `z (← inferType sub) fun z => mkLambdaFVars #[z] (body.instantiate1 z)
                        let lvl ← getLevel goal
                        -- the ends stated, not read off the rule's type, which `whnf` may have unfolded
                        let subTy ← inferType sub
                        let cg := Lean.mkAppN (Lean.mkConst ``congrArg [← getLevel subTy, lvl.succ])
                          #[subTy, Lean.mkSort lvl, sub, r, motive, eq]
                        let h ← mkEqSymm cg
                        out := Lean.mkApp4 (Lean.mkConst ``cast [lvl]) (motive.beta #[r]) goal h out
              -- a proof's constructor at an index a copy's constructor: in lower mode its statement is
              -- the original's only by the copy's rules, under which what the motive reads along is
              -- cast too: the two compared argument by argument, and cast along that
              if tgt < written.size && m.prop && b.lower then
                let goal ← Core.betaReduce (← Lean.instantiateMVars concl)
                let have_ ← Lean.instantiateMVars (← inferType out)
                let copies := (order.filter (· ≥ written.size)).map fun i => copyName (i - written.size)
                let underCopy := goal.find? fun t => match t.getAppFn with
                  | .const n _ => copies.any (· ++ `toOrig == n)
                  | _ => false
                if have_ != goal && underCopy.isSome then
                  let env ← Lean.getEnv
                  let rules := copies.flatMap fun cp => (env.constants.map₂.toList.filterMap fun (n, _) =>
                    if n.getPrefix == cp && n.isStr && n.getString!.startsWith "toOrig_" && n.getString! != "toOrig_ofOrig" then some n else none).toArray
                  let rs := ", ".intercalate (rules.toList.map toString)
                  let script := "congr 1 <;> first | rfl | exact HEq.rfl | exact (cast_heq _ _).symm | exact cast_heq _ _ | (simp only [" ++ rs ++ "]; done) | (apply heq_of_eq; simp only [" ++ rs ++ "]; done) | (refine Mumi.heq_of_proofs ?_ _ _; simp only [" ++ rs ++ "])"
                  if let .ok stx := Lean.Parser.runParserCategory env `term ("by " ++ script) then
                    let saved ← saveState
                    try
                      let mv ← Lean.Meta.mkFreshExprMVar (← mkEq have_ goal)
                      discard <| Lean.Elab.Term.runTactic mv.mvarId! stx .term
                      let h ← Lean.instantiateMVars mv
                      unless h.hasExprMVar do
                        out := Lean.mkApp4 (Lean.mkConst ``cast [← getLevel goal]) have_ goal h out
                    catch _ => saved.restore
              mkLambdaFVars args out
            remaining := body.instantiate1 v
            acc := acc.push v
            mi := mi + 1
        return (rawMots, acc)
      -- the members
      -- the data's first: a proposition's statement displays what the nestings' compute
      let addMember (t : Nat) : Lean.Elab.TermElabM Unit := do
        let m := written[t]!
        let name := targets[t]!.out
        let value ← forallBoundedTelescope statements[t]! (np + nMotives + nMinors) fun front concl => do
          let (rawMots, rawMins) ← rawAt front
          forallTelescope concl fun majors _ => do
            mkLambdaFVars (front ++ majors) (Lean.mkAppN (Lean.mkConst (ns ++ m.name ++ `_nested_joint) us)
              (front.extract 0 np ++ rawMots ++ rawMins ++ majors))
        if m.prop then
          try addDeclNamed (.thmDecl { name, levelParams := lps, type := statements[t]!, value })
          catch e => throwError "`{name}`: {e.toMessageData}"
        else
          Lean.Elab.MultiuniverseInductive.addDef name lps statements[t]! value (compile := false)
          Mumi.compileOrNoncomputable name
      for t in [:written.size] do
        unless written[t]!.prop do addMember t
      -- where a target's minor premises start among the public ones
      let firstMinor (t : Nat) : Nat :=
        (order.foldl (init := ((0 : Nat), (none : Option Nat))) fun acc tgt =>
          match acc with
          | (a, some r) => (a, some r)
          | (a, none) => if tgt == t then (a, some a) else (a + targets[tgt]!.ctors.size, none)).2.getD 0
      let atOf (ps : Array Lean.Expr) (fty : Lean.Expr) : Option Nat :=
        (Array.range targets.size).find? fun q =>
          if q < written.size then fty.getAppFn.isConstOf targets[q]!.app.constName!
          else isAt (targets[q]!.app.beta ps) fty
      -- a nesting's, by the kernel's recursion over the original
      let kernelRec (t : Nat) (ps ls : Array Lean.Expr) (lvl : Lean.Level) :
          Lean.MetaM (Name × List Lean.Level × Array Lean.Expr × Lean.InductiveVal × Lean.RecursorVal) := do
        let app := targets[t]!.app.beta (ps ++ ls)
        let .const ind vs := app.getAppFn | throwError "a nesting with no inductive at its head"
        let ii ← Lean.getConstInfoInduct ind
        unless ii.all.length == 1 do throwError "a nesting into a mutual block"
        let recI ← Lean.getConstInfoRec (Lean.mkRecName ind)
        let recVs := if recI.levelParams.length == ii.levelParams.length then vs else lvl :: vs
        return (ind, recVs, app.getAppArgs, ii, recI)
      for i in copyOrder b dn do
        let t := written.size + i
        let stmt := statements[t]!
        let name := targets[t]!.out
        let value ← forallBoundedTelescope stmt (np + nMotives + nMinors) fun front concl => do
          let ps := front.extract 0 np
          let mots := front.extract np (np + nMotives)
          let mins := front.extract (np + nMotives) front.size
          forallTelescope concl fun majors _ => do
          let ls := majors.extract 0 (localsOf t ps)
          let mot := (mots[(order.idxOf? t).getD 0]!).beta ls
          let lvl ← forallTelescope (← inferType mot) fun _ s => match s with
            | .sort u => pure u
            | _ => throwError "a motive does not end in a sort"
          let (ind, recVs, args, ii, recI) ← kernelRec t ps ls lvl
          let recTy ← instantiateForall (recI.type.instantiateLevelParams recI.levelParams recVs) args
          let minorsTy ← instantiateForall recTy #[mot]
          let start := firstMinor t
          let lsVals ← ls.filterMapM fun l => do
            let lty ← Lean.instantiateMVars (← inferType l)
            match atOf ps lty with
            | none => return none
            | some q => return some (← atX (Lean.mkConst targets[q]!.out us) front l)
          let kMin ← forallBoundedTelescope minorsTy recI.numMinors fun ms _ => do
            ms.mapIdxM fun w mk => do
              let nf := (← Lean.getConstInfoCtor ii.ctors[w]!).numFields
              forallBoundedTelescope (← inferType mk) nf fun fs rest => do
                forallTelescope rest fun ihs _ => do
                  let mut vals := #[]
                  let mut used := 0
                  for f in fs do
                    let fty ← Lean.instantiateMVars (← inferType f)
                    match atOf ps fty with
                    | none => pure ()
                    | some q =>
                      if q == t then
                        vals := vals.push ihs[used]!
                        used := used + 1
                      else
                        let idx := if q < written.size then fty.getAppArgs.extract np fty.getAppNumArgs else #[]
                        vals := vals.push (← if q < written.size then pure (Lean.mkAppN (Lean.mkConst targets[q]!.out us) (front ++ idx.push f))
                          else atX (Lean.mkConst targets[q]!.out us) front f)
                  mkLambdaFVars (fs ++ ihs) (Lean.mkAppN mins[start + w]! (ls ++ fs ++ lsVals ++ vals))
          mkLambdaFVars (front ++ majors) (Lean.mkAppN (Lean.mkConst (Lean.mkRecName ind) recVs)
            (args ++ #[mot] ++ kMin ++ majors.extract ls.size majors.size))
        Lean.Elab.MultiuniverseInductive.addDef name lps stmt value (compile := false)
        Mumi.compileOrNoncomputable name
      -- what closes a goal at a minor premise's two readings, the fields' round trips and the
      -- agreements at them in the context
      let proving (goal : Lean.Expr) (s : Lean.TSyntax ``Lean.Parser.Tactic.tacticSeq) : Lean.Elab.TermElabM Lean.Expr := do
        try Lean.Elab.MultiuniverseInductive.proveBy goal s
        catch e => throwError "{e.toMessageData}{indentExpr goal}"
      -- `Mumi.heq_of_proofs` by its name where the script runs: it is not declared here
      let heqOfProofs := Lean.mkIdent `Mumi.heq_of_proofs
      let script : Lean.TSyntax ``Lean.Parser.Tactic.tacticSeq ←
        `(Lean.Parser.Tactic.tacticSeq| congr 1 <;> first
            | rfl | assumption | exact HEq.rfl
            | exact $heqOfProofs (by congr) _ _)
      -- the rule of the recursion over a copy at the constructor `e` steps to, and that
      -- constructor's value, beta reduced: `copy._nested_joint_c`, which `Mumi.Displayed` states
      -- where the recursion steps only by equation
      let jointRuleAt (joint : Name) (L : Lean.Expr) : Lean.MetaM (Option (Lean.Expr × Lean.Expr)) := do
        let L ← Lean.instantiateMVars L
        unless L.getAppFn.isConstOf joint do return none
        let copy := joint.getPrefix
        let mut x := L.appArg!
        let isCtorApp (e : Lean.Expr) : Lean.MetaM Bool := do
          let .const n _ := e.getAppFn | return false
          return (← Lean.getEnv).contains (copy ++ Name.mkSimple ("_nested_joint_" ++ n.getString!)) && n.getPrefix == copy
        for _ in [:8] do
          if ← isCtorApp x then break
          let x' ← whnfCore x
          if x' != x then
            x := x'
          else
            let some x'' ← Lean.Meta.unfoldDefinition? x | return none
            x := x''
        unless ← isCtorApp x do return none
        let .const cn _ := x.getAppFn | return none
        let rule := copy ++ Name.mkSimple ("_nested_joint_" ++ cn.getString!)
        let ri ← Lean.getConstInfo rule
        let prf := Lean.mkConst rule (← ri.levelParams.mapM fun _ => mkFreshLevelMVar)
        let (ms, _, rty) ← forallMetaTelescope (← inferType prf)
        let some (_, l, r) := rty.eq? | return none
        let target := Lean.mkAppN L.getAppFn (L.getAppArgs.pop.push x)
        unless ← isDefEq l target do return none
        let eq ← Lean.instantiateMVars (Lean.mkAppN prf ms)
        if eq.hasMVar then return none
        return some (eq, (← Core.betaReduce (← Lean.instantiateMVars r)))
      -- the recursion over a copy agrees with the nesting's at `ofOrig`
      let agreeName (i : Nat) : Name := copyName i ++ `_joint_ofOrig
      -- the raw recursion's value at a field of a member or a copy
      let rawValue (front rawMots rawMins : Array Lean.Expr) (ps : Array Lean.Expr) (f : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
        let fty ← Lean.instantiateMVars (← inferType f)
        let some q := atOf ps fty | return none
        if q < written.size then
          let idx := fty.getAppArgs.extract np fty.getAppNumArgs
          -- a member over a copy is at the copy's value of its index
          let idx ← idx.mapM fun a => do
            let aty ← Lean.instantiateMVars (← inferType a)
            match atOf ps aty with
            | some q' =>
              if (heldOf written[q]!).isSome && q' ≥ written.size then ofO (copyName (q' - written.size)) ps a
              else pure a
            | none => pure a
          return some (Lean.mkAppN (Lean.mkConst (ns ++ written[q]!.name ++ `_nested_joint) us)
            (ps ++ rawMots ++ rawMins ++ idx.push f))
        else
          let copy := copyName (q - written.size)
          return some (← atX (Lean.mkConst (copy ++ `_nested_joint) us)
            (ps ++ rawMots ++ rawMins) (← ofO copy ps f))
      for i in copyOrder b dn do
        let t := written.size + i
        let copy := copyName i
        let (stmtTy, value) ← forallBoundedTelescope statements[t]! (np + nMotives + nMinors) fun front concl => do
          let ps := front.extract 0 np
          let mots := front.extract np (np + nMotives)
          let mins := front.extract (np + nMotives) front.size
          let (rawMots, rawMins) ← rawAt front
          forallTelescope concl fun majors _ => do
          let ls := majors.extract 0 (localsOf t ps)
          let own := majors.extract ls.size majors.size
          let lhsAt (x : Lean.Expr) : Lean.MetaM Lean.Expr := do
            atX (Lean.mkConst (copy ++ `_nested_joint) us) (ps ++ rawMots ++ rawMins) (← ofO copy ps x)
          let rhsAt (x : Lean.Expr) : Lean.MetaM Lean.Expr := atX (Lean.mkConst targets[t]!.out us) front x
          let heqAt (x : Lean.Expr) : Lean.MetaM Lean.Expr := do mkHEq (← lhsAt x) (← rhsAt x)
          let (ind, recVs, args, ii, recI) ← kernelRec t ps ls .zero
          let motive ← mkLambdaFVars own (← heqAt own.back!)
          let recTy ← instantiateForall (recI.type.instantiateLevelParams recI.levelParams recVs) args
          let minorsTy ← instantiateForall recTy #[motive]
          let start := firstMinor t
          let atLs ← ls.filterMapM fun l => do
            let lty ← Lean.instantiateMVars (← inferType l)
            match atOf ps lty with
            | none => return none
            | some q => return some ((← rawValue front rawMots rawMins ps l).get!,
                ← atX (Lean.mkConst targets[q]!.out us) front l)
          let kMin ← forallBoundedTelescope minorsTy recI.numMinors fun ms _ => do
            ms.mapIdxM fun w mk => do
              let nf := (← Lean.getConstInfoCtor ii.ctors[w]!).numFields
              forallBoundedTelescope (← inferType mk) nf fun fs rest => do
                forallTelescope rest fun ihs tgt => do
                  -- the two readings of the minor premise
                  let mut vals1 := #[]
                  let mut hyps1 := #[]
                  let mut hyps2 := #[]
                  let mut haveTys := #[]
                  let mut haveVals := #[]
                  let mut used := 0
                  for f in fs do
                    let fty ← Lean.instantiateMVars (← inferType f)
                    match atOf ps fty with
                    | some q =>
                      hyps1 := hyps1.push (← (rawValue front rawMots rawMins ps f)).get!
                      let idx := if q < written.size then fty.getAppArgs.extract np fty.getAppNumArgs else #[]
                      hyps2 := hyps2.push (← if q < written.size then pure (Lean.mkAppN (Lean.mkConst targets[q]!.out us) (front ++ idx.push f))
                        else atX (Lean.mkConst targets[q]!.out us) front f)
                      if q < written.size then
                        vals1 := vals1.push f
                      else
                        let cq := copyName (q - written.size)
                        let round ← toO cq ps (← ofO cq ps f)
                        vals1 := vals1.push round
                        let e := (← atX (← cst (cq ++ `toOrig_ofOrig)) ps f)
                        haveTys := haveTys.push (← inferType e)
                        haveVals := haveVals.push e
                        let hv ← if q == t then pure ihs[used]!
                          else (atX (Lean.mkConst (agreeName (q - written.size)) us) front f)
                        if q == t then used := used + 1
                        haveTys := haveTys.push (← inferType hv)
                        haveVals := haveVals.push hv
                    | none => vals1 := vals1.push f
                  let goal ← mkHEq (Lean.mkAppN mins[start + w]! (ls ++ vals1 ++ atLs.map (·.1) ++ hyps1))
                    (Lean.mkAppN mins[start + w]! (ls ++ fs ++ atLs.map (·.2) ++ hyps2))
                  let decls := haveTys.map fun ty => (`_ir_h, fun (_ : Array Lean.Expr) => pure ty)
                  let pf ← withLocalDeclsD decls fun hs => do
                    let p ← proving goal script
                    mkLambdaFVars hs p
                  let pf := Lean.mkAppN pf haveVals
                  -- at the universe written, the copy's recursion steps by its rule, not by `rfl`
                  let pf ← try (do
                      let tgt := (← Lean.instantiateMVars tgt).headBeta
                      let some (_, L, _, _) := tgt.heq? | return pf
                      let some (ruleEq, rr) ← jointRuleAt (copy ++ `_nested_joint) L | return pf
                      let mut layers := #[]
                      let mut cur := rr
                      while cur.isAppOfArity ``cast 4 do
                        layers := layers.push cur
                        cur := cur.appArg!
                      let mut proof := pf
                      for layer in layers.reverse do
                        let args := layer.getAppArgs
                        let ch := Lean.mkApp4 (Lean.mkConst ``cast_heq [layer.getAppFn.constLevels!.head!]) args[0]! args[1]! args[2]! args[3]!
                        proof ← mkHEqTrans ch proof
                      let full ← mkHEqTrans (← mkAppM ``heq_of_eq #[ruleEq]) proof
                      mkExpectedTypeHint full tgt)
                    catch _ => pure pf
                  mkLambdaFVars (fs ++ ihs) pf
          let x := majors.back!
          return (← mkForallFVars (front ++ majors) (← heqAt x),
            ← mkLambdaFVars (front ++ majors)
              (Lean.mkAppN (Lean.mkConst (Lean.mkRecName ind) recVs) (args ++ #[motive] ++ kMin ++ own)))
        try addDeclNamed (.thmDecl { name := agreeName i, levelParams := lps, type := stmtTy, value })
        catch e => throwError "`{agreeName i}`: {e.toMessageData}"
      -- a proof over a copy: its index is the original's through the round trip, the value displayed
      -- there what the nesting's recursion computes by the agreement
      for t in [:written.size] do
        let m := written[t]!
        unless m.prop do continue
        if (heldOf m).isNone then
          addMember t
          continue
        let value ← forallBoundedTelescope statements[t]! (np + nMotives + nMinors) fun front concl => do
          let ps := front.extract 0 np
          let (rawMots, rawMins) ← rawAt front
          forallTelescope concl fun majors body => do
            let idx := majors.pop
            let major := majors.back!
            let mut rawIdx := #[]
            let mut copyAt : Array (Nat × Nat) := #[]
            for k in [:idx.size] do
              let a := idx[k]!
              let aty ← Lean.instantiateMVars (← inferType a)
              match atOf ps aty with
              | some q =>
                if q ≥ written.size then
                  rawIdx := rawIdx.push (← ofO (copyName (q - written.size)) ps a)
                  copyAt := copyAt.push (k, q - written.size)
                else rawIdx := rawIdx.push a
              | none => rawIdx := rawIdx.push a
            let proof := Lean.mkAppN (Lean.mkConst (ns ++ m.name ++ `_nested_joint) us)
              (ps ++ rawMots ++ rawMins ++ rawIdx.push major)
            let some (_, i) := copyAt[0]? | throwError "a member over a copy with no index at one"
            unless copyAt.size == 1 && idx.size == 1 do
              throwError "a proposition with more than one index, at a nesting"
            let A ← Core.betaReduce (← inferType proof)
            let a := idx[0]!
            let aArgs := A.getAppArgs
            let bArgs := body.getAppArgs
            let e := (← atX (← cst (copyName i ++ `toOrig_ofOrig)) ps a)
            let H := (← atX (Lean.mkConst (agreeName i) us) front a)
            let α ← inferType a
            let mot := body.getAppFn
            -- `M : (a : α) → β a → R a → Prop`, read off the motive itself
            let mTy ← inferType mot
            let .forallE _ _ (.forallE _ β0 _ _) _ := mTy | throwError "not a displayed motive"
            let β ← withLocalDeclD `z α fun z => mkLambdaFVars #[z] (β0.instantiate1 z)
            let pubCst ← cst (publicName m)
            let R ← withLocalDeclD `z α fun z => mkLambdaFVars #[z] (Lean.mkAppN pubCst (ps.push z))
            let vTy ← inferType bArgs[1]!
            let along := Lean.mkAppN (Lean.mkConst `Mumi.motive_along [← getLevel α, ← getLevel vTy])
              #[α, β, R, mot, aArgs[0]!, a, e, aArgs[1]!, bArgs[1]!, H, aArgs[2]!, major, proof]
            mkLambdaFVars (front ++ majors) along
        try addDeclNamed (.thmDecl { name := targets[t]!.out, levelParams := lps, type := statements[t]!, value })
        catch e => throwError "`{targets[t]!.out}`: {e.toMessageData}"
      -- the rule at a constructor with a field at a copy
      for t in [:written.size] do
        let m := written[t]!
        if m.prop then continue
        let rm := b.members[rawOf t]!
        for ci in [:rm.ctors.size] do
          let pub := publicCtor rm rm.ctors[ci]!
          let some cinfo := (← Lean.getEnv).find? pub | continue
          let (rule, value?) ← forallBoundedTelescope statements[t]! (np + nMotives + nMinors) fun front _ => do
            let ps := front.extract 0 np
            let mins := front.extract (np + nMotives) front.size
            let (rawMots, rawMins) ← rawAt front
            let start := firstMinor t
            let cty ← instantiateForall cinfo.type ps
            forallTelescope cty fun fs res => do
              let hasCopy ← fs.anyM fun f => do
                let fty ← Lean.instantiateMVars (← inferType f)
                return (atOf ps fty).any (· ≥ written.size)
              let idx := res.getAppArgs.extract np res.getAppNumArgs
              let self := Lean.mkAppN (← cst pub) (ps ++ fs)
              let lhs := Lean.mkAppN (Lean.mkConst targets[t]!.out us) (front ++ idx.push self)
              let mut vals1 := #[]
              let mut hyps1 := #[]
              let mut hyps2 := #[]
              let mut rawFields := #[]
              let mut haveTys := #[]
              let mut haveVals := #[]
              let mut fieldTysAcc : Array Lean.Expr := #[]
              for f in fs do
                let fty ← Lean.instantiateMVars (← inferType f)
                match atOf ps fty with
                | some q =>
                  fieldTysAcc := fieldTysAcc.push fty
                  let idxq := if q < written.size then fty.getAppArgs.extract np fty.getAppNumArgs else #[]
                  hyps1 := hyps1.push (← (rawValue front rawMots rawMins ps f)).get!
                  hyps2 := hyps2.push (← if q < written.size then pure (Lean.mkAppN (Lean.mkConst targets[q]!.out us) (front ++ idxq.push f))
                    else atX (Lean.mkConst targets[q]!.out us) front f)
                  if q < written.size then
                    vals1 := vals1.push f
                    rawFields := rawFields.push f
                  else
                    let cq := copyName (q - written.size)
                    rawFields := rawFields.push (← ofO cq ps f)
                    vals1 := vals1.push (← toO cq ps (← ofO cq ps f))
                    let e := (← atX (← cst (cq ++ `toOrig_ofOrig)) ps f)
                    let hv := (← atX (Lean.mkConst (agreeName (q - written.size)) us) front f)
                    haveTys := haveTys.push (← inferType e) |>.push (← inferType hv)
                    haveVals := haveVals.push e |>.push hv
                | none =>
                  vals1 := vals1.push f
                  rawFields := rawFields.push f
              let fieldTys := fieldTysAcc
              let mpub := mins[start + ci]!
              -- a hypothesis that is a proof is any proof of what the minor premise takes there: in
              -- lower mode the recursion at a constructor of an index (`rec … A.a0`) is that
              -- constructor's minor premise by its rule only, which is declared before
              let mut rules : Array Name := #[]
              for t' in [:written.size] do
                let rm' := b.members[rawOf t']!
                for c' in rm'.ctors do
                  let r := ns ++ written[t']!.name ++ named s!"rec_{(publicCtor rm' c').getString!}"
                  if (← Lean.getEnv).contains r then rules := rules.push r
              let mut rhs := mpub
              let mut rty ← inferType mpub
              for a in fs ++ hyps2 do
                let .forallE _ d body _ ← whnfCore rty | throwError "a minor premise too few"
                let mut a := a
                if b.lower && (← isProp d) && (← Lean.instantiateMVars (← inferType a)) != (← Lean.instantiateMVars d) then
                  let goal ← mkFreshExprSyntheticOpaqueMVar (← mkEq (← inferType a) d)
                  let thms ← rules.foldlM (fun (s : Lean.Meta.SimpTheorems) n => s.addConst n) {}
                  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
                  let (rest, _) ← simpTarget goal.mvarId! ctx
                  let closed ← match rest with
                    | none => pure true
                    | some g => do
                      -- what is left is one statement at two proofs
                      try withDefault g.refl; pure true catch _ => pure false
                  if closed then a ← mkEqMP (← Lean.instantiateMVars goal) a
                rhs := Lean.mkApp rhs a
                rty := body.instantiate1 a
              -- the value at the raw constructor is the raw minor premise, whose casts come off
              let rawMinor := rawMins[start + ci]!
              let reduced := (rawMinor.beta (rawFields ++ hyps1))
              let decls := haveTys.map fun ty => (`_ir_h, fun (_ : Array Lean.Expr) => pure ty)
              -- `cast` by `cast`, from the outside in
              let rec strip (e : Lean.Expr) (fuel : Nat) (acc : Array Lean.Expr) : Array Lean.Expr :=
                match fuel, e.getAppFn.isConstOf ``cast, e.getAppNumArgs with
                | fuel + 1, true, 4 => strip e.appArg! fuel (acc.push e)
                | _, _, _ => acc
              -- at the universe written, the raw recursion steps by its rule, not by `rfl`
              let jr ← try (do
                  let some L ← Lean.Meta.unfoldDefinition? lhs | pure none
                  jointRuleAt (ns ++ m.name ++ `_nested_joint) L.headBeta)
                catch _ => pure none
              -- a constructor with no field at a copy: the raw recursion's rule is the rule, where the
              -- recursion steps only by equation; by `rfl` where it steps by itself
              unless hasCopy do
                unless b.lower do return (Lean.Expr.const ``True [], none)
                let some (eq, rr) := jr | return (Lean.Expr.const ``True [], none)
                -- the raw recursion's values at the fields, as the public recursion's
                let nPre := np + rawMots.size + rawMins.size
                let rr := rr.replace fun e => Id.run do
                  let .const fn _ := e.getAppFn | return none
                  let some q := written.findIdx? (ns ++ ·.name ++ `_nested_joint == fn) | return none
                  let args := e.getAppArgs
                  unless args.size > nPre do return none
                  return some (Lean.mkAppN (Lean.mkConst targets[q]!.out us) (front ++ args.extract nPre args.size))
                let ty ← mkEq lhs rr
                return (← mkForallFVars (front ++ fs) ty, some (← mkLambdaFVars (front ++ fs) (← mkExpectedTypeHint eq ty)))
              let layers := strip ((jr.map (·.2)).getD reduced) fs.size #[]
              let innermost := (layers.back?.map (·.appArg!)).getD (Lean.mkAppN mpub (vals1 ++ hyps1))
              let inner ← mkHEq innermost rhs
              -- the minor premise at any arguments equal to the left side's, each equation substituted
              -- away: where congruence does not go through them, a proof over a copy among them, or a
              -- recursion at a constructor of an index the minor premise has as its own minor premise
              let byPlan : Lean.Elab.TermElabM Lean.Expr := do
                  let lArgs := innermost.getAppArgs
                  let rArgs := rhs.getAppArgs
                  let mut eqs : Array Lean.Expr := #[]
                  let mut heqs : Array Lean.Expr := #[]
                  for i in [:haveVals.size] do
                    if i % 2 == 0 then eqs := eqs.push haveVals[i]! else heqs := heqs.push haveVals[i]!
                  -- what stands at each argument: kept, a proof, or moved by a witness
                  let mut plan : Array (Option Lean.Expr × Bool) := #[]
                  let mut eqAt := 0
                  let mut heqAt := 0
                  for i in [:rArgs.size] do
                    let rArg := rArgs[i]!
                    if ← isProp (← inferType rArg) then plan := plan.push (none, true)
                    else if i < fs.size then
                      if (← Lean.instantiateMVars (← inferType rArg)) |> (atOf ps ·) |>.any (· ≥ written.size) then
                        plan := plan.push (some eqs[eqAt]!, false)
                        eqAt := eqAt + 1
                      else plan := plan.push (none, false)
                    else
                      let (some q) := atOf ps fieldTys[i - fs.size]! | throwError "a hypothesis at no target"
                      if q ≥ written.size then
                        plan := plan.push (some heqs[heqAt]!, false)
                        heqAt := heqAt + 1
                      else plan := plan.push (none, false)
                  -- `∀ y e …, HEq (m y …) rhs`
                  let plan' := plan
                  let rec stmt (i : Nat) (ty : Lean.Expr) (acc binders : Array Lean.Expr) : Lean.MetaM Lean.Expr := do
                    if h : i < plan'.size then
                      let .forallE n d b _ := ← whnfCore ty | throwError "a minor premise too few"
                      match plan'[i] with
                      | (none, false) => stmt (i + 1) (b.instantiate1 rArgs[i]!) (acc.push rArgs[i]!) binders
                      | (none, true) =>
                        withLocalDeclD n d fun y => stmt (i + 1) (b.instantiate1 y) (acc.push y) (binders.push y)
                      | (some _, _) =>
                        withLocalDeclD n d fun y => do
                          let eTy ← if ← isDefEq d (← inferType rArgs[i]!) then mkEq y rArgs[i]! else mkHEq y rArgs[i]!
                          withLocalDeclD `_ir_e eTy fun e =>
                            stmt (i + 1) (b.instantiate1 y) (acc.push y) (binders ++ #[y, e])
                    else
                      mkForallFVars binders (← mkHEq (Lean.mkAppN mpub acc) rhs)
                  let stmtTy ← stmt 0 (← inferType mpub) #[] #[]
                  let mv ← mkFreshExprSyntheticOpaqueMVar stmtTy
                  let rec discharge (g : Lean.MVarId) (j : Nat) : Lean.MetaM Unit := g.withContext do
                    if h : j < plan'.size then
                      match plan'[j] with
                      | (none, false) => discharge g (j + 1)
                      | (none, true) =>
                        let (_, g') ← g.intro1
                        discharge g' (j + 1)
                      | (some _, _) =>
                        let (_, g1) ← g.intro1
                        let (e, g2) ← g1.intro1
                        let eTy ← g2.withContext do Lean.instantiateMVars (← e.getType)
                        let (e, g3) ← if eTy.isHEq then do
                            g2.withContext (Lean.Meta.heqToEq g2 e)
                          else pure (e, g2)
                        let (_, g4) ← g3.withContext (Lean.Meta.substCore g3 e (symm := false))
                        discharge g4 (j + 1)
                    else
                      let tgt ← g.getType
                      let some (_, a, _, _) := tgt.heq? | throwError "not a heterogeneous equation"
                      g.assign (← mkHEqRefl a)
                  discharge mv.mvarId! 0
                  let mut applied ← Lean.instantiateMVars mv
                  for i in [:plan'.size] do
                    match plan'[i]! with
                    | (none, false) => pure ()
                    | (none, true) => applied := Lean.mkApp applied lArgs[i]!
                    | (some w, _) => applied := Lean.mkApp2 applied lArgs[i]! w
                  pure applied
              let innerPf ← if dn.heldProps.isEmpty then
                  try
                    let pf ← withLocalDeclsD decls fun hs => do
                      let p ← proving inner script
                      mkLambdaFVars hs p
                    pure (Lean.mkAppN pf haveVals)
                  catch e => try byPlan catch _ => throw e
                else byPlan
              let mut proof := innerPf
              for layer in layers.reverse do
                let args := layer.getAppArgs
                let ch := Lean.mkApp4 (Lean.mkConst ``cast_heq [layer.getAppFn.constLevels!.head!]) args[0]! args[1]! args[2]! args[3]!
                proof ← mkHEqTrans ch proof
              if let some (eq, _) := jr then proof ← mkHEqTrans (← mkHEqOfEq eq) proof
              let body ← mkEqOfHEq proof
              let ty ← mkEq lhs rhs
              return (← mkForallFVars (front ++ fs) ty, some (← mkLambdaFVars (front ++ fs) body))
          let some value := value? | continue
          let short := pub.getString!
          let name := ns ++ m.name ++ named s!"rec_{short}"
          if (← Lean.getEnv).contains name then continue
          try addDeclNamed (.thmDecl { name, levelParams := lps, type := rule, value })
          catch e => throwError "`{name}`: {e.toMessageData}"
      for t in targets do
        Lean.Elab.MultiuniverseInductive.markElabAsElim t.out
      -- as `publishAround` has them
      publishCases fun k =>
        let t := (writtenIdx.idxOf? k).getD 0
        Name.mkSimple s!"motive_{(order.idxOf? t).getD 0 + 1}"
      if over then
        overEquations.set <| (targets.filter (!·.prop) ++ targets.filter (·.prop)).map (·.out)
        return
      for k in props do
        let n := publicName b.members[k]!
        Mumi.addMajorFirst np n (n ++ `rec) (n ++ `recOn)
      -- stated at the originals, a case split is cut out of the recursion
      for m in written do
          unless !dn.heldProps.isEmpty || (← fieldAtCopy m) do continue
          let n := publicName m
          if (← Lean.getEnv).contains (n ++ `casesOn) then continue
          let elim := (← Lean.getConstInfo (n ++ `rec)).levelParams.take 1
          Lean.Elab.MultiuniverseInductive.addSoloElim np elim.toArray m.prop (n ++ `rec) (n ++ `casesD)
            (forCases := true) (evenIfWeaker := true)
          Mumi.addMajorFirst np n (n ++ `casesD) (n ++ `_casesOn_major)
          Mumi.restate (n ++ `_casesOn_major) (n ++ `casesOn)
            ((← Mumi.motiveNameOf? np n).map (np, ·))
          Lean.Elab.MultiuniverseInductive.markElabAsElim (n ++ `casesOn) (induction := false)
    catch e =>
      Lean.setEnv env0
      trace[Mumi] "no recursion over the data and the proofs at once: {e.toMessageData}"
      if over then throwError "IR prototype could not build the recursor over the equations between carriers: {e.toMessageData}"
      fallback
      publishCases fun _ => `motive

open Lean.Meta in
/-- A nested block's eliminators, published under `overPrefix`, as they are over the equations. -/
private def publishEquationsOverNesting (b : Block) (dn : Denested) (ns : Name) (eqs : Equations) : TermElabM Unit := do
  let np := b.params.size
  let strip (s : String) : String := if s.startsWith "_nested_" then (s.drop "_nested_".length).toString else s
  let isEq (m : Member) : Bool := eqs.copies.any (·.1 == m.name)
  let written := b.members.filter fun m => !isEq m && !dn.nestings.any (·.copy == m.name)
  bridgeEquations eqs ns np "_nested_"
  let held := eqs.ctors.map fun (m, c) => (ns ++ m ++ hidden c, ns ++ m ++ c)
  for (h, pub) in held do Mumi.restateCtor h pub
  let levels ← written.foldlM (init := []) fun ls m => do
    return (← getConstInfo (ns ++ m.name)).levelParams.foldl (fun ls l => if ls.contains l then ls else ls ++ [l]) ls
  let bare (n : Name) : String := strip (n.getString!.drop overPrefix.length).toString
  let mut done := #[]
  for src in ← overEquations.get do
    let dst := src.getPrefix ++ Name.mkSimple (bare src)
    Mumi.restateOverOriginals held levels src dst (done := done)
    done := done.push (src, dst)
  overEquations.set #[]
  for m in written do
    let n := ns ++ m.name
    let names := #["casesOn", "induct", "casesD"] ++ m.ctors.flatMap fun c =>
      let short := c.name.toString
      #["rec_" ++ short, "rec_" ++ strip short, "induct_" ++ short, "casesOn_" ++ strip short]
    for s in names do
      let src := n ++ Name.mkSimple (overPrefix ++ s)
      unless (← getEnv).contains src do continue
      let s := #["rec_", "induct_", "casesOn_"].foldl (init := s) fun s h =>
        if s.startsWith h then h ++ strip (s.drop h.length).toString else s
      -- `rec_c` and `rec_<stripped c>` are one name where `c` has nothing to strip
      if (← getEnv).contains (n ++ Name.mkSimple s) then continue
      Mumi.restateOverOriginals held levels src (n ++ Name.mkSimple s) (mark := false) (done := done)
    for (s, ind) in [("induct", true), ("casesD", false)] do
      if (← getEnv).contains (n ++ Name.mkSimple s) then
        Lean.Elab.MultiuniverseInductive.markElabAsElim (n ++ Name.mkSimple s) (induction := ind)
    if m.prop then
      Mumi.addMajorFirst np n (n ++ `rec) (n ++ `recOn)
      unless (← getEnv).contains (n ++ `casesOn) do
        Lean.Elab.MultiuniverseInductive.addSoloElim np #[] true (n ++ `rec) (n ++ `casesD)
          (forCases := true) (evenIfWeaker := true)
        Mumi.addMajorFirst np n (n ++ `casesD) (n ++ `_casesOn_major)
        Mumi.restate (n ++ `_casesOn_major) (n ++ `casesOn) ((← Mumi.motiveNameOf? np n).map (np, ·))
    Lean.Elab.MultiuniverseInductive.markElabAsElim (n ++ `casesOn) (induction := false)
  -- the decoders' equations
  for d in b.decoders do
    for (m, c) in eqs.ctors do
      let dname := dn.decoders.find? (hidden ·.1 == d.name) |>.map (·.1) |>.getD d.name
      let src := ns ++ Name.mkSimple (dname.toString ++ "_" ++ (hidden c).toString)
      let _ := m
      if (← getEnv).contains src then
        let dst := ns ++ Name.mkSimple (dname.toString ++ "_" ++ c.toString)
        Mumi.restateOverOriginals held levels src dst (mark := false)
        let simpAttr ← ofExcept <| getAttributeImpl (← getEnv) `simp
        simpAttr.add dst default .global

/-- `s` printed on one line: a `match` in it pasted into a one-line tactic block. -/
private def text1 (s : Syntax) : CommandElabM String := do
  return ((← text s).splitOn "
").foldl (fun acc l => if acc.isEmpty then l else acc ++ " " ++ l.trimAscii.toString) ""

/-- Where `f` is in the index term `s`, through constructor applications: each constructor's
short name, the argument it is at, and how many arguments it is applied to. -/
private partial def fieldPath (s : Syntax) (f : Name) : Option (List (Name × Nat × Nat)) := Id.run do
  let s := unparen s
  if s.isIdent && s.getId == f then return some []
  let (h, args) := unapp s
  -- `@C.c`, as generated declarations write a constructor
  let h := if h.isOfKind ``Parser.Term.explicit then h[1] else h
  let short? : Option Name :=
    if h.isOfKind ``Parser.Term.dotIdent then some h[1].getId
    else if h.isIdent && !h.getId.isAnonymous then some (Name.mkSimple h.getId.getString!) else none
  let some short := short? | return none
  for k in [:args.size] do
    if let some rest := fieldPath args[k]! f then return some ((short, k, args.size) :: rest)
  return none

/-- The public API of a denested block, over the originals. -/
def emitNestedPublic (dn : Denested) : CommandElabM Unit := do
  let lower := mumi.mahlo.get (← getOptions)
  let b ← readBlock dn.elems
  let b := { b with lower, elimPrefix := "_nested_" }
  let dc (s : String) := deCopy b dn s
  let ps ← paramsDecl b
  let pubPs ← pubParamsDecl b
  let pa := pArgs b
  let copyOf (k : Nat) : Option Nat := dn.nestings.findIdx? (·.copy == b.members[k]!.name)
  -- the recursion over the copies is over every data member; the public one is not over a copy
  -- met only in an index (`B : List A → Type`), which no field is of
  let full := dataMembers b
  -- a carrier at a universe of its own is declared apart, with a recursion of its own: not one
  -- the copies' recursion has a motive for.  One with a field of a copy is not taken
  let nsHere ← getCurrNamespace
  let inRec : Array Name ← match dn.nestings[0]? with
    | none => pure #[]
    | some n => do
      let some ci := (← getEnv).find? (nsHere ++ n.copy ++ Name.mkSimple (b.elimPrefix ++ "rec")) | pure #[]
      liftTermElabM <| Meta.forallTelescope ci.type fun xs _ => do
        let mut out := #[]
        for x in xs do
          let d ← x.fvarId!.getDecl
          unless d.userName.toString.startsWith "motive" do continue
          let some c ← Meta.forallTelescope d.type fun ys _ => do
              let some y := ys.back? | return none
              return (← Meta.inferType y).getAppFn.constName?
            | continue
          out := out.push c
        return out
  let apart := if inRec.isEmpty then #[] else
    full.filter fun k => (copyOf k).isNone && !inRec.contains (nsHere ++ b.members[k]!.name)
  for k in apart do
    for c in b.members[k]!.ctors do
      for f in c.fields do
        if let some (j, _) := f.target then
          if (copyOf j).isSome then
            throwError "IR prototype does not yet take a nested occurrence in a carrier at another universe than the one it is nested in"
  let full := full.filter (!apart.contains ·)
  -- such a one's case split is published with the others', and its recursion is joined to
  -- theirs (`publishNestedJoint`); one Lean declared is published already
  let apartHere ← apart.filterM fun k => return !(← getEnv).contains (nsHere ++ b.members[k]!.name ++ `casesOn)
  let reached : Array Nat := Id.run do
    let mut r : Array Nat := #[]
    let mut todo := full.filter (copyOf · |>.isNone)
    while h : 0 < todo.size do
      let k := todo.back
      todo := todo.pop
      for c in b.members[k]!.ctors do
        for f in c.fields do
          if let some (j, _) := dataTarget b f then
            if (copyOf j).isSome && !r.contains j then
              r := r.push j
              todo := todo.push j
    return r
  let scope := full.filter fun k => (copyOf k).isNone || reached.contains k
  let b := if scope.size == (dataMembers b).size then b else { b with recs := b.members.map fun _ => scope }
  -- a data member held over a copy, as `B` over `A.nested_List_1`: its name, and each index at a
  -- nesting, its copy and that copy's index arguments
  let heldName (k : Nat) : Option Name := dn.heldProps.find? (hidden · == b.members[k]!.name)
  let heldTbl ← (Array.range b.members.size).mapM fun k => do
    if b.members[k]!.prop || (heldName k).isNone then return #[]
    let is := pubIndicesOf b k
    let mut out : Array (Nat × Nat × Array String) := #[]
    for p in [:is.size] do
      if let some (j, args) := is[p]!.member then
        if let some i := copyOf j then out := out.push (p, i, ← args.mapM text)
    return out
  let heldAt (k : Nat) : Array (Nat × Nat × Array String) := heldTbl[k]!
  -- those index arguments of a copy (`n` of `List (V n)`) where `k`'s indices are called `idx`
  let hA (k : Nat) (as idx : Array String) : Array String :=
    as.map fun a => substNames a ((pubIndicesOf b k).map (·.name)) idx
  let memberOf (i : Nat) : Nat := (b.members.findIdx? (·.name == dn.nestings[i]!.copy)).getD 0
  let first := b.members[0]!.name.toString
  -- with a `Prop` member these are the recursion over the data, which the block's own is built
  -- out of (`publishNestedJoint`)
  -- and so with a carrier apart, whose recursion is joined to the copies' there
  let hasProp := b.members.any (·.prop) || !apartHere.isEmpty
  -- with equations, eliminators are under names of their own, to be read over `=`
  let eqs? ← equations.get
  if eqs?.isSome && !dn.heldProps.isEmpty then
    throwError "IR prototype does not yet take an equation between carriers beside a member indexed by a nested occurrence"
  if let some eqs := eqs? then
    for m in b.members do
      for c in m.ctors do
        for f in c.fields do
          let t ← text f.type
          unless eqs.copies.any fun (e, _) => (t.splitOn e.toString).length > 1 do continue
          let names := dn.ctors.map (fun (_, cn) => (hidden cn).toString) ++ dn.nestings.map (·.copy.toString)
          if names.any fun n => (t.splitOn n).length > 1 then
            throwError "IR prototype does not yet take an equation between carriers with a side built out of a nested occurrence"
  let casesName := if eqs?.isSome then overPrefix ++ "casesOn" else "casesOn"
  let recOf (k : Nat) : String := match copyOf k with
    | some i => first ++ (if hasProp then "._data_rec_" else ".rec_") ++ toString (i + 1)
    | none => ((heldName k).getD b.members[k]!.name).toString ++ (if hasProp then "._data_rec" else ".rec")
  let copyName (i : Nat) := dn.nestings[i]!.copy.toString
  let orig (i : Nat) := par dn.nestings[i]!.orig
  -- the original at the copy's index arguments `as`, `List (V m)`
  let origAt (i : Nat) (as : Array String) : String :=
    -- an indexed family's own indices after the copy's, where `as` has them
    let ys := (dn.nestings[i]!.idx ++ dn.nestings[i]!.cidx).map (·.1)
    par (substNames dn.nestings[i]!.orig (ys.extract 0 as.size) as)
  let at_ (n : String) (xs : Array String) := app ("@" ++ n) (pa ++ xs)
  -- an eliminator at a universe of its own: not the block's, which `emit` pins
  let ns ← getCurrNamespace
  let free (n : String) := "_root_." ++ (ns ++ n.toName).toString
  let motiveArgs := motiveArgs b scope
  -- as `@cons`: a minor premise with an implicit binder (`Vec.cons {n}`) is passed as it is,
  -- not as the `fun {n} => cons` an implicit lambda makes of it
  let minorArgs ← (minorArgs b scope).mapM fun a => return "@" ++ (← dc a)
  let motives ← dc (← motiveDecls b scope)
  let minors ← dc (← minorDecls b true scope)
  -- the copies, each after those its constructors have fields of
  let order := copyOrder b dn
  -- a copy-typed field of a constructor: its copy
  let copyField (f : Field) : Option Nat := f.target.bind fun (j, _) => copyOf j
  -- a copy is indexed by what its arguments name; its constructors bind that first, implicitly
  let nIdx (k : Nat) : Nat := match copyOf k with
    | some i => dn.nestings[i]!.idx.size
    | none => 0
  -- the fields the original's constructor has
  let origFields (k : Nat) (c : Ctor) : Array String := (fieldNames c).extract (nIdx k) c.fields.size
  -- the pattern of the original's constructor at a copy's: a constructor with a field not
  -- explicit (`Vec.cons {n}`) as `@`, past the parameters
  let origPat (k : Nat) (c : Ctor) : CommandElabM String := do
    let fs := join (origFields k c)
    if (c.fields.extract (nIdx k) c.fields.size).all (·.info == .default) then
      return "." ++ c.name.toString ++ " " ++ fs
    let some i := copyOf k | throwError "not a copy: {b.members[k]!.name}"
    let ind := dn.nestings[i]!.ind
    let some (.inductInfo info) := (← getEnv).find? ind | throwError "not an inductive: {ind}"
    return "@" ++ (ind ++ c.name).toString ++ String.join (List.replicate info.numParams " _") ++ " " ++ fs
  -- the index arguments of a field's target
  let fArgs (f : Field) : CommandElabM (Array String) := match f.target with
    | some (_, args) => args.mapM fun a => do return par (← text a)
    | none => pure #[]
  -- a copy-typed field `f` across: `ofOrig` or `toOrig` at its indices
  let across (dir : String) (i' : Nat) (f : Field) : CommandElabM String := do
    -- a field under binders goes across under them: `fun x => C.ofOrig (f x)`; a round trip,
    -- an equation, by `funext` under them
    let body := at_ (copyName i' ++ dir) ((← fArgs f) ++ #[applyDomain f.name.toString f.domain])
    if f.domain.isEmpty then return body
    if (dir.drop 1).contains '_' then
      return par (String.join (f.domain.toList.map fun x => "funext fun " ++ x.name.toString ++ " => ") ++ body)
    lambda f.domain body
  -- every field, the copy-typed ones across
  let convAll (dir : String) (c : Ctor) : CommandElabM (Array String) := c.fields.mapM fun f =>
    match copyField f with
    | some i' => across dir i' f
    | none => pure f.name.toString
  for i in order do
    let k := memberOf i
    let m := b.members[k]!
    let C := copyName i
    let idx := pubIdxNames b k
    let arity ← pubArity b k (implicit := true)
    let ty := typeAt b k idx
    -- `ofOrig`, by structural recursion on the original
    let mut cs := #[]
    for ci in [:m.ctors.size] do
      let c := m.ctors[ci]!
      let conv ← convAll ".ofOrig" c
      cs := cs.push ("  | " ++ (← origPat k c) ++ " => " ++ ctorApp b k ci conv)
    emitDef "" (C ++ ".ofOrig " ++ pubPs ++ " " ++ arity ++ " : " ++ orig i ++ " → " ++ ty ++ "\n" ++ String.intercalate "\n" cs.toList)
    -- `toOrig`, by the copy's own recursion
    let mut ms := #[]
    for ci in [:m.ctors.size] do
      let c := m.ctors[ci]!
      let own := c.fields.filter fun f => (dataTarget b f).any (·.1 == k)
      let mut conv := #[]
      for f in c.fields do
        if (dataTarget b f).any (·.1 == k) then conv := conv.push (ihVar f.name)
        else match copyField f with
          | some i' => conv := conv.push (← across ".toOrig" i' f)
          | none => conv := conv.push f.name.toString
      ms := ms.push (untypedLambda (fieldBinders c ++ own.map (ihVar ·.name)) (← dc (ctorApp b k ci conv)))
    emitDef "" (C ++ ".toOrig " ++ pubPs ++ " " ++ arity ++ " (_ir_c : " ++ ty ++ ") : " ++ orig i ++ " := " ++
      app ("@" ++ free (elimName b m "recD")) (pa ++ #["(fun " ++ join idx ++ " _ => " ++ orig i ++ ")"] ++ idx ++ #["_ir_c"] ++ ms))
    let mut eqs := #[]
    for ci in [:m.ctors.size] do
      let c := m.ctors[ci]!
      let conv ← convAll ".toOrig" c
      let name := C ++ ".toOrig_" ++ c.name.toString
      eqs := eqs.push name
      let result ← c.pubResult.mapM fun a => do return par (← resultText a)
      emitEquation b name (ps ++ " " ++ (← fieldsDecl c)) (at_ (C ++ ".toOrig") (result ++ #[ctorApp b k ci (fieldNames c)]) ++ " = " ++ (← dc (ctorApp b k ci conv)))
        (script := "mumi_rule " ++ c.name.toString)
    -- the round trips; an inner copy's are already there
    let inner := (order.extract 0 ((order.idxOf? i).getD 0)).toList
    let there := inner.map fun i' => copyName i' ++ ".toOrig_ofOrig"
    let back := inner.map fun i' => copyName i' ++ ".ofOrig_toOrig"
    emit ("theorem " ++ C ++ ".toOrig_ofOrig " ++ pubPs ++ " " ++ arity ++ " (_ir_x : " ++ orig i ++ ") : " ++
      at_ (C ++ ".toOrig") (idx ++ #[at_ (C ++ ".ofOrig") (idx ++ #["_ir_x"])]) ++ " = _ir_x := by\n  induction _ir_x <;> (conv => lhs; simp only [" ++
      String.intercalate ", " (eqs.toList ++ [free (C ++ ".ofOrig")] ++ there ++ ["*"]) ++ "])")
    let mut bs := #[]
    for ci in [:m.ctors.size] do
      let c := m.ctors[ci]!
      let own := c.fields.filter fun f => (dataTarget b f).any (·.1 == k)
      bs := bs.push (untypedLambda (fieldBinders c ++ own.map (ihVar ·.name))
        ("(by conv => lhs; simp only [" ++ String.intercalate ", " (eqs.toList ++ [free (C ++ ".ofOrig")] ++ back ++ ["*"]) ++ "])"))
    emit ("theorem " ++ C ++ ".ofOrig_toOrig " ++ pubPs ++ " " ++ arity ++ " (_ir_c : " ++ ty ++ ") : " ++
      at_ (C ++ ".ofOrig") (idx ++ #[at_ (C ++ ".toOrig") (idx ++ #["_ir_c"])]) ++ " = _ir_c := " ++
      app ("@" ++ free (elimName b m "recD")) (pa ++ #["(fun " ++ join idx ++ " _ir_c => " ++ at_ (C ++ ".ofOrig") (idx ++ #[at_ (C ++ ".toOrig") (idx ++ #["_ir_c"])]) ++ " = _ir_c)"] ++ idx ++ #["_ir_c"] ++ bs))
  unless dn.heldProps.isEmpty do liftTermElabM (publishHeldProps b dn ns (first := false))
  if !hasProp && !dn.heldProps.isEmpty then liftTermElabM (publishHeldProps b dn ns (first := true))
  -- the public constructors
  for (mn, cn) in dn.ctors do
    let some k := b.members.findIdx? (·.name == mn) | continue
    let some ci := b.members[k]!.ctors.findIdx? (·.name == hidden cn) | continue
    let c := b.members[k]!.ctors[ci]!
    let conv ← convAll ".ofOrig" c
    let result ← c.pubResult.mapM resultText
    -- its indices over the originals too: `Ok (U.tuple fs)`, of the public constructor
    let rest := (mn ++ cn).toString ++ " " ++ pubPs ++ " " ++ (← dc (← ctorDecl c)) ++ " : " ++
      (← dc (typeAt b k result)) ++ " := " ++ ctorApp b k ci conv
    -- a proof's is a theorem: nothing unfolds a proof
    if b.members[k]!.prop then emit (c.doc ++ "theorem " ++ rest)
    else emitDef (c.doc ++ "@[reducible] ") rest
  -- the public decoders over a nested application
  for (dname, i) in dn.decoders do
    let some d := b.decoders.find? (·.name == hidden dname) | continue
    let dargs := d.params.map fun p => if p.anon then p.argText else p.name.toString
    let didx := d.idx.map (·.name.toString)
    let idxDecl ← d.idx.mapM fieldDecl
    emitDef (d.doc ++ "@[reducible] ") (dname.toString ++ " " ++ (← decParamsDecl d) ++ " " ++ join idxDecl ++ " : " ++ (← dc (← decoderTail d)) ++
      " := fun _ir_x => " ++ app ("@" ++ (hidden dname).toString) (dargs ++ didx ++ #[app ("@" ++ copyName i ++ ".ofOrig") (anonArgs b ++ didx ++ #["_ir_x"])]))
  -- the public decoders of a held member: at `ofOrig` of its nested indices
  for dname in dn.heldDecoders do
    let some d := b.decoders.find? (·.name == hidden dname) | continue
    let held := heldAt d.target
    -- the index itself is the copy's inside, which a clause reads through decoders only, as
    -- it reads any index of carrier type: `fs l` is the copy's decoder at it
    let dargs := d.params.map fun p => if p.anon then p.argText else p.name.toString
    let mut didx := d.idx.map (·.name.toString)
    let dnames := didx
    for (p, i, as) in held do didx := didx.set! p (at_ (copyName i ++ ".ofOrig") (hA d.target as dnames ++ #[didx[p]!]))
    let idxDecl ← d.idx.mapM fun x => do dc (← fieldDecl x)
    emitDef (d.doc ++ "@[reducible] ") (dname.toString ++ " " ++ (← decParamsDecl d) ++ " " ++ join idxDecl ++ " : " ++
      (← dc (← decoderTail d)) ++ " := fun _ir_x => " ++ app ("@" ++ (hidden dname).toString) (dargs ++ didx ++ #["_ir_x"]))
  -- the decoders' equations at what changed: a hidden constructor, a copy's, a held member's
  for j in [:b.decoders.size] do
    let d := b.decoders[j]!
    let k := d.target
    let m := b.members[k]!
    let isCopy := (copyOf k).isSome
    let isHeld := dn.heldDecoders.any (hidden · == d.name)
    for ci in [:m.ctors.size] do
      let c := m.ctors[ci]!
      unless isCopy || isHeld || dn.ctors.any (fun (mn, cn) => mn == m.name && hidden cn == c.name) do continue
      let result ← c.pubResult.mapM resultText
      let dargs := d.params.map fun p => if p.anon then p.argText else p.name.toString
      let name := (← dc d.name.toString) ++ "_" ++ (← dc c.name.toString)
      -- where the kernel does not see it, the block's own at the fields over the copies
      let via := app ("@" ++ d.name.toString ++ "_" ++ c.name.toString) (pArgs b ++ (← convAll ".ofOrig" c))
      emitEquation b name (← dc (ps ++ " " ++ (← fieldsDecl c)))
        (← dc (app ("@" ++ d.name.toString) (dargs ++ result ++ #[ctorApp b k ci (fieldNames c)]) ++ " = " ++ par (← text d.clauses[ci]!)))
        (via := via)
  -- what is stated of a constructor at a proof over a copy is not moved across in text
  if hasProp && !dn.heldProps.isEmpty then
    liftTermElabM (publishHeldProps b dn ns (first := true))
    publishNestedJoint b dn ns
    return
  -- the eliminators
  let common := pubPs ++ " " ++ motives ++ " " ++ minors
  -- the index at the copy, for the recursion over the copies
  let heldIdx (k : Nat) : Array String := Id.run do
    let mut idx := pubIdxNames b k
    let idx0 := idx
    for (p, i, as) in heldAt k do idx := idx.set! p (at_ (copyName i ++ ".ofOrig") (hA k as idx0 ++ #[idx[p]!]))
    return idx
  -- the order the recursion over the copies takes its motives in: as the block was elaborated,
  -- dependencies first, which need not be as written (`B : List A → Type` after the copy)
  let internal : Array Nat ← do
    let m0 := b.members[full[0]!]!
    let some ci := (← getEnv).find? (ns ++ (elimName b m0 "rec").toName) | pure full
    liftTermElabM do Meta.forallTelescope ci.type fun xs _ => do
      let mut out := #[]
      for x in xs do
        let r ← Meta.forallTelescope (← Meta.inferType x) fun ys s => do
          if !s.isSort || ys.isEmpty then return none
          let .const n _ := (← Meta.inferType ys.back!).getAppFn | return none
          return b.members.findIdx? (ns ++ ·.name == n)
        match r with
        | some k => out := out.push k
        | none => if !out.isEmpty then break
      return if out.size == full.size then out else full
  -- A held member's motive is stated over the fibre of `ofOrig`, `∀ l, ofOrig l = x → motive l _`,
  -- and `B.rec l t` is the recursion at `ofOrig l` applied to `l` and `rfl`: only `ofOrig` runs at
  -- a constructor, which the kernel follows at the written universe, where it does not follow
  -- `toOrig` at a closed term of a copy (`toOrig (cons a nil)`; at `cons a l` it does).  That
  -- motive quantifies over the originals, so the others are lifted to its universe (`Mumi.Up`).
  let fibre := full.any fun k => !(heldAt k).isEmpty
  -- a copy a field is of is over the fibre of its own `ofOrig` as well, at the major
  let fibreCopy (k : Nat) : Bool := fibre && (copyOf k).isSome && scope.contains k
  -- Every motive of one recursion is at one universe: a held member's quantifies over the
  -- originals of its nested indices, one binder per slot, so each other one is lifted once per
  -- slot (`Mumi.Up`), and a held member with fewer such indices takes `PUnit`s first.  The slots
  -- are the most nested indices any held member has, at the universes of their originals.
  let sortOf (i : Nat) : CommandElabM String := do
    let ci ← getConstInfo (ns ++ dn.nestings[i]!.copy)
    liftTermElabM do Meta.forallTelescope ci.type fun _ s => pure (toString (format s.sortLevel!))
  let slots : Array String ← do
    let mut best : Array String := #[]
    for k in full do
      if (heldAt k).size > best.size then best ← (heldAt k).mapM fun (_, i, _) => sortOf i
    pure best
  -- a held member's slots line up with the last of those, as a copy's one does
  for k in full do
    let hs := heldAt k
    let mine ← hs.mapM fun (_, i, _) => sortOf i
    let mine ← if fibreCopy k then pure #[← sortOf (copyOf k).get!] else pure mine
    unless mine == slots.extract (slots.size - mine.size) slots.size do
      throwError "IR prototype does not yet take carriers indexed by nested applications at different universes, as `{(heldName k).getD b.members[k]!.name}`"
  let padOf (k : Nat) : Nat := slots.size - (if fibreCopy k then 1 else (heldAt k).size)
  let upT (s : String) : String := Id.run do
    let mut v := s
    let mut lev := "_ir_elim"
    for sl in slots.reverse do
      v := "(Mumi.Up.{" ++ lev ++ ", " ++ sl ++ "} " ++ v ++ ")"
      lev := "imax (" ++ sl ++ ") (" ++ lev ++ ")"
    return v
  let upV (s : String) : String := Id.run do
    let mut v := s
    let mut lev := "_ir_elim"
    for sl in slots.reverse do
      v := "(Mumi.Up.up.{" ++ lev ++ ", " ++ sl ++ "} " ++ v ++ ")"
      lev := "imax (" ++ sl ++ ") (" ++ lev ++ ")"
    return v
  let downs (s : String) : String := Id.run do
    let mut v := s
    for _ in slots do v := "(" ++ v ++ ").down"
    return v
  -- the `PUnit`s, and the originals and `rfl`, which the motive over the fibre takes
  let fibreArgs (k : Nat) (at? : Nat → String) : Array String :=
    (Array.replicate (slots.size - (heldAt k).size) "PUnit.unit") ++
      (heldAt k).flatMap fun (p, _, _) => #[at? p, "rfl"]
  -- the copies' `toOrig` at their constructors, by which an original is what `ofOrig` took
  let toOrigEqs : Array String := order.flatMap fun i =>
    b.members[memberOf i]!.ctors.map fun c => copyName i ++ ".toOrig_" ++ c.name.toString
  let lV (n : Nat) := "_ir_l" ++ toString n
  let eV (n : Nat) := "_ir_e" ++ toString n
  -- `j` at `base` is `j` at `base` with `ofOrig l` at each nested index, by the `_ir_e`s
  let fibreEq (j : Nat) (base : Array String) : String := Id.run do
    let mut state := base
    let mut e := ""
    let hs := heldAt j
    for n in [:hs.size] do
      let (p, i, as) := hs[n]!
      let c := "(congrArg (fun _ir_z => " ++ typeAt b j (state.set! p "_ir_z") ++ ") " ++ eV n ++ ")"
      e := if n == 0 then c else "(Eq.trans " ++ c ++ " " ++ e ++ ")"
      state := state.set! p (at_ (copyName i ++ ".ofOrig") (hA j as base ++ #[lV n]))
    return "(Eq.symm " ++ e ++ ")"
  -- an index term `targ` at copy `i`, in a constructor `c`, over the originals: its copy-typed
  -- fields through `toOrig`, with `ofOrig` of that being `targ`
  -- What a copy-typed field `f` of a constructor of member `j` is over the originals, with a
  -- proof that `ofOrig` of that is `f`: `toOrig f`, or, in a held member's case over the fibre,
  -- read off the point `l` of the fibre where `f` is in the conclusion's index (`l`'s tail for
  -- `B.cons a l b : B (a :: l)`), so that at the constructor the two indices agree on the nose
  let fieldTable (j ci : Nat) : CommandElabM (Array (Name × String × String)) := do
    let c := b.members[j]!.ctors[ci]!
    let hs := if fibre then heldAt j else #[]
    let byEqs := "repeat (first " ++ String.join (toOrigEqs.toList.map fun e => "| rw [" ++ e ++ "] ") ++ ")"
    let mut out := #[]
    for f in c.fields do
      let some i' := copyField f | continue
      let deflt ← across ".toOrig" i' f
      let mut entry := (f.name, deflt, ← across ".ofOrig_toOrig" i' f)
      let res ← c.result.mapM fun a => do return par (← text a)
      for n in [:hs.size] do
        let (p, i, as) := hs[n]!
        let as := hA j as res
        let some path := fieldPath c.result[p]! f.name | continue
        -- past the copy's own indices, which the original's constructor does not take
        let nI := dn.nestings[i]!.idx.size
        if path.any (fun (_, k, _) => k < nI) then continue
        let path := path.map fun (s, k, a) => (s, k - nI, a - nI)
        let some (.inductInfo ii) := (← getEnv).find? dn.nestings[i]!.ind | continue
        -- not in an indexed family: a `match` there solves the index by `propext`, and the field
        -- stays read through `toOrig`, its case split at the constructor an equation
        if ii.numIndices > 0 then continue
        -- every constructor's alternative, a default one taking `propext`
        let others ← ii.ctors.toArray.mapM fun ctor => do
          let some (.ctorInfo cinfo) := (← getEnv).find? ctor | return (ctor, 0)
          return (ctor, cinfo.numFields)
        -- as `@ctor`, its parameters left to the match: a field may be implicit (`Vec.cons {n}`)
        let holes := String.join (List.replicate ii.numParams " _")
        -- each step a `match` on a constructor of the original, the field's own value otherwise
        let rec proj (e : String) (d : Nat) : List (Name × Nat × Nat) → Option String
          | [] => some e
          | (short, k, arity) :: rest =>
            let ctor := dn.nestings[i]!.ind ++ short
            if !ii.ctors.contains ctor then none else
            let pats := (List.range arity).map fun x => if x == k then "_ir_v" ++ toString d else "_"
            (proj ("_ir_v" ++ toString d) (d + 1) rest).map fun inner =>
              "(match (generalizing := false) " ++ e ++ " with | @" ++ ctor.toString ++ holes ++ " " ++ " ".intercalate pats ++ " => " ++ inner ++
                String.join (others.toList.filter (·.1 != ctor) |>.map fun (c', n) =>
                  " | @" ++ c'.toString ++ holes ++ String.join ((List.replicate n " _")) ++ " => " ++ deflt) ++ ")"
        let some pub := proj (lV n) 0 path | continue
        let toO := at_ (copyName i ++ ".toOrig") as
        let fa ← fArgs f
        let prf := "(by have _ir_h : " ++ lV n ++ " = " ++ app toO #[par (← text c.result[p]!)] ++
          " := Eq.trans (Eq.symm " ++ at_ (copyName i ++ ".toOrig_ofOrig") (as ++ #[lV n]) ++ ") (congrArg " ++ toO ++ " " ++ eV n ++
          "); subst _ir_h; " ++ byEqs ++ "; exact " ++ (← across ".ofOrig_toOrig" i' f) ++ ")"
        -- stated, wherever it is used
        let prf := "(" ++ prf ++ " : @Eq " ++ par (at_ (copyName i') fa) ++ " " ++ at_ (copyName i' ++ ".ofOrig") (fa ++ #[pub]) ++ " " ++ f.name.toString ++ ")"
        entry := (f.name, pub, prf)
        break
      out := out.push entry
    return out
  let overOrig (c : Ctor) (i : Nat) (ias : Array String) (targ : Syntax) (table : Array (Name × String × String)) :
      CommandElabM (String × String) := do
    let copyFields := c.fields.filter fun f => (copyField f).isSome
    let mut toPub : Array (Name × Syntax) := #[]
    let mut back : Array (Name × Syntax) := #[]
    for f in copyFields do
      let i' := (copyField f).get!
      let some (_, pub, _) := table.find? (·.1 == f.name) | continue
      toPub := toPub.push (f.name, ← parseTerm pub)
      back := back.push (f.name, ← parseTerm (at_ (copyName i' ++ ".ofOrig") ((← fArgs f) ++ #[pub])))
    let named := copyFields.filter fun f => mentions targ #[f.name]
    let pub ← dc (← text1 (subst targ toPub))
    if named.isEmpty then return (pub, "rfl")
    let mut haves := #[]
    let mut qs := #[]
    for f in named do
      let some (_, _, prf) := table.find? (·.1 == f.name) | continue
      let q := "_ir_q_" ++ f.name.toString
      haves := haves.push ("have " ++ q ++ " := " ++ prf)
      qs := qs.push q
    let e := "(by " ++ "; ".intercalate haves.toList ++ "; show @Eq " ++ par (at_ (copyName i) ias) ++ " " ++ par (← text1 (subst targ back)) ++ " " ++
      par (← text targ) ++ "; repeat (first " ++ String.join (qs.toList.map fun q => "| rw [" ++ q ++ "] ") ++ "))"
    return (pub, e)
  -- `v`, the public case of a copy's constructor, over the fibre: at `l`, the original it is
  let copyCase (j ci : Nat) (mot v : String) : CommandElabM String := do
    let c := b.members[j]!.ctors[ci]!
    let i := (copyOf j).get!
    let conv ← convAll ".toOrig" c
    let pubCtor ← dc (ctorApp b j ci conv)
    let byEqs := "(by repeat (first " ++ String.join (toOrigEqs.toList.map fun e => "| rw [" ++ e ++ "] ") ++ "))"
    -- a copy indexed by locals (`List (V n)`) at the indices of the constructor's conclusion
    let cidx ← c.pubResult.mapM fun a => do return par (← resultText a)
    let toO := at_ (copyName i ++ ".toOrig") cidx
    let d := "(Eq.symm (Eq.trans (Eq.symm " ++ at_ (copyName i ++ ".toOrig_ofOrig") (cidx ++ #["_ir_l0"]) ++
      ") (Eq.trans (congrArg " ++ toO ++ " _ir_e0) (" ++ byEqs ++ " : " ++ app toO #[ctorApp b j ci (fieldNames c)] ++ " = " ++ pubCtor ++ "))))"
    let pads := Array.replicate (padOf j) "_"
    return "(fun " ++ join pads ++ " _ir_l0 _ir_e0 => cast (congrArg (fun _ir_z => " ++ app mot (cidx ++ #["_ir_z"]) ++ ") " ++ d ++ ") " ++ v ++ ")"
  -- the motive of a held member over the fibre
  let fibreMotive (j : Nat) (mot : String) : String := Id.run do
    let idx := pubIdxNames b j
    let hs := heldAt j
    let mut bs := (Array.range (padOf j)).map fun s => "(_ : PUnit.{" ++ slots[s]! ++ "})"
    let mut at_l := idx
    for n in [:hs.size] do
      let (p, i, as) := hs[n]!
      let as := hA j as idx
      bs := bs.push ("(" ++ lV n ++ " : " ++ origAt i as ++ ") (" ++ eV n ++ " : " ++ at_ (copyName i ++ ".ofOrig") (as ++ #[lV n]) ++ " = " ++ idx[p]! ++ ")")
      at_l := at_l.set! p (lV n)
    return "(fun " ++ join idx ++ " (_ir_t : " ++ typeAt b j idx ++ ") => ∀ " ++ join bs ++ ", " ++
      app mot (at_l ++ #["(cast " ++ fibreEq j idx ++ " _ir_t)"]) ++ ")"
  -- `v`, the public case of a held member's constructor, over the fibre: moved from the
  -- originals of its indices to the `l`s, at once
  let fibreCase (j ci : Nat) (mot v : String) (conv : Array String) (table : Array (Name × String × String)) :
      CommandElabM String := do
    let c := b.members[j]!.ctors[ci]!
    let hs := heldAt j
    let res ← c.result.mapM fun a => do return par (← text a)
    -- the copy-typed fields as the public case has them
    let copyFields := c.fields.filter fun f => (copyField f).isSome
    let toPub ← table.mapM fun (n, pub, _) => do return (n, ← parseTerm pub)
    let pubs ← c.result.mapM fun a => do return par (← dc (← text1 (subst a toPub)))
    let byEqs := "repeat (first " ++ String.join (toOrigEqs.toList.map fun e => "| rw [" ++ e ++ "] ") ++ ")"
    -- `pub = l`: `l` is `toOrig x` by the fibre, which is the original by `toOrig`'s equations
    let dEq (n : Nat) : String :=
      let (p, i, as) := hs[n]!
      let as := hA j as res
      let toO := at_ (copyName i ++ ".toOrig") as
      "(by have _ir_h : " ++ lV n ++ " = " ++ app toO #[res[p]!] ++ " := Eq.trans (Eq.symm " ++
        at_ (copyName i ++ ".toOrig_ofOrig") (as ++ #[lV n]) ++ ") (congrArg " ++ toO ++ " " ++ eV n ++ "); subst _ir_h; " ++
        byEqs ++ "; try rfl)"
    -- one index alone, or the tuple of them
    let types := hs.map fun (_, i, as) => origAt i (hA j as pubs)
    let tupleType := Id.run do
      let mut ty := types.back!
      for n in (List.range (types.size - 1)).reverse do ty := "(PProd " ++ types[n]! ++ " " ++ ty ++ ")"
      return ty
    let tuple (xs : Array String) : String := Id.run do
      let mut v := xs.back!
      let mut ty := types.back!
      for n in (List.range (xs.size - 1)).reverse do
        v := "(@PProd.mk " ++ types[n]! ++ " " ++ ty ++ " " ++ xs[n]! ++ " " ++ v ++ ")"
        ty := "(PProd " ++ types[n]! ++ " " ++ ty ++ ")"
      return v
    let proj (z : String) (n : Nat) : String := Id.run do
      if hs.size == 1 then return z
      let mut s := z
      for _ in [:n] do s := s ++ ".2"
      return if n + 1 == hs.size then s else s ++ ".1"
    let tupleEq : String := Id.run do
      if hs.size == 1 then return dEq 0
      let mut e := dEq (hs.size - 1)
      let mut ty := types.back!
      for n in (List.range (hs.size - 1)).reverse do
        e := "(congr (congrArg (@PProd.mk " ++ types[n]! ++ " " ++ ty ++ ") " ++ dEq n ++ ") " ++ e ++ ")"
        ty := "(PProd " ++ types[n]! ++ " " ++ ty ++ ")"
      return e
    let mut atZ := pubs
    for n in [:hs.size] do atZ := atZ.set! hs[n]!.1 (proj "_ir_z" n)
    let fam := "(I := " ++ tupleType ++ ") (F := fun _ir_z => " ++ (← dc (typeAt b j atZ)) ++ ")"
    let motive := "(fun _ir_z _ir_u => " ++ app mot (atZ ++ #["_ir_u"]) ++ ")"
    let x := ctorApp b j ci (fieldNames c)
    let heq := "(cast_heq " ++ fibreEq j res ++ " " ++ x ++ ").symm"
    -- the public constructor at its fields is this one at `ofOrig (toOrig f)` and the casts
    let heq ← if copyFields.isEmpty then pure heq else do
      let inner ← (Array.range c.fields.size).mapM fun n => do
        let f := c.fields[n]!
        match copyField f with
        | some i' => return at_ (copyName i' ++ ".ofOrig") ((← fArgs f) ++ #[conv[n]!])
        | none => return conv[n]!
      let prfs := table.map (·.2.2)
      let h1 := "(by congr 1 <;> first | rfl | exact HEq.rfl" ++
        String.join (prfs.toList.map fun l => " | exact " ++ l ++ " | exact heq_of_eq " ++ l) ++
        " | exact cast_heq _ _)"
      let _ := copyFields
      pure ("(HEq.trans (" ++ h1 ++ " : HEq " ++ ctorApp b j ci inner ++ " " ++ x ++ ") " ++ heq ++ ")")
    let binders := (Array.replicate (padOf j) "_") ++ (Array.range hs.size).flatMap fun n => #[lV n, eV n]
    let _ := tuple
    -- a cast along the motive's equation: where the fibre point is the constructor's, as
    -- `alongIdx` would, and at a motive into a fixed type (`ctorIdx`) at any point
    return "(fun " ++ join binders ++ " => cast (Mumi.motive_eq_along " ++ fam ++ " " ++ motive ++ " " ++ tupleEq ++ " " ++ heq ++ ") " ++ v ++ ")"
  let mut motivesC := #[]
  for j in internal do
    let idx := pubIdxNames b j
    if !scope.contains j then
      motivesC := motivesC.push ("(fun " ++ join (idx.map fun _ => "_") ++ " _ => PUnit)")
      continue
    if fibreCopy j then
      let i := (copyOf j).get!
      let pads := (Array.range (padOf j)).map fun s => "(_ : PUnit.{" ++ slots[s]! ++ "})"
      motivesC := motivesC.push ("(fun " ++ join idx ++ " (_ir_c : " ++ typeAt b j idx ++ ") => ∀ " ++ join pads ++ " (_ir_l0 : " ++ origAt i idx ++
        ") (_ir_e0 : " ++ at_ (copyName i ++ ".ofOrig") (idx ++ #["_ir_l0"]) ++ " = _ir_c), " ++ app (motive b j) (idx ++ #["_ir_l0"]) ++ ")")
      continue
    if fibre then
      motivesC := motivesC.push (if (heldAt j).isEmpty then
          "(fun " ++ join idx ++ " _ir_t => " ++ upT (app (motive b j) (idx ++ #["_ir_t"])) ++ ")"
        else fibreMotive j (motive b j))
      continue
    motivesC := motivesC.push (match copyOf j with
      | some i =>
        "(fun " ++ join idx ++ " (_ir_c : " ++ typeAt b j idx ++ ") => " ++ app (motive b j) (idx ++ #[at_ (copyName i ++ ".toOrig") (idx ++ #["_ir_c"])]) ++ ")"
      | none => motive b j)
  let pubMinor (j ci : Nat) : CommandElabM String := dc (minor b j ci)
  -- a minor premise of the recursion over the copies, from the public one
  let copyMinor (j ci : Nat) (ihs : Bool) (motiveName : String) : CommandElabM String := do
    let m := b.members[j]!
    let c := m.ctors[ci]!
    let recs := if ihs then c.fields.filter fun f => (scopedTarget b full f).isSome else #[]
    let binders := fieldBinders c ++ recs.map (ihVar ·.name)
    let table ← fieldTable j ci
    let conv ← c.fields.mapM fun f => do
      match table.find? (·.1 == f.name) with
      | some (_, pub, _) => return pub
      | none => return (← convAll ".toOrig" { c with fields := #[f] })[0]!
    -- over the fibre: a hypothesis at a held member at its original and `rfl`, at another
    -- lifted; the case of a held member over the fibre, of another lifted
    let mut ihArgs := #[]
    for f in recs do
      let ih := ihVar f.name
      let dom := f.domain.map (·.name.toString)
      if !fibre then
        ihArgs := ihArgs.push ih
      else match f.target with
        | some (t', targs) =>
          if fibreCopy t' then
            -- at the field's value over the originals, as the case has it
            let (pub, prf) := match table.find? (·.1 == f.name) with
              | some (_, pub, prf) => (pub, prf)
              | none => let i' := (copyOf t').get!
                let fa := targs.map fun a => par (a.reprint.getD "").trimAscii.toString
                (at_ (copyName i' ++ ".toOrig") (fa ++ #[f.name.toString]), at_ (copyName i' ++ ".ofOrig_toOrig") (fa ++ #[f.name.toString]))
            ihArgs := ihArgs.push (untypedLambda dom (app ih (dom ++ Array.replicate (padOf t') "PUnit.unit" ++ #[pub, prf])))
          else if (heldAt t').isEmpty then
            ihArgs := ihArgs.push (untypedLambda dom (downs (app ih dom)))
          else
            let mut fa := Array.replicate (padOf t') "PUnit.unit"
            let targsT ← targs.mapM fun a => do return par (← text a)
            for (p, i', as) in heldAt t' do
              let (pub, e) ← overOrig c i' (hA t' as targsT) targs[p]! table
              fa := fa ++ #[par pub, e]
            ihArgs := ihArgs.push (untypedLambda dom (app ih (dom ++ fa)))
        | none => ihArgs := ihArgs.push ih
    let conv ← if !fibre then pure conv else (Array.range c.fields.size).mapM fun x => do
      let f := c.fields[x]!
      match f.target with
      | some (t', targs) =>
        if (heldAt t').isEmpty || !f.domain.isEmpty then return conv[x]!
        -- `_nested_B l` read as `B (toOrig l)`, `_nested_B (ofOrig (toOrig l))`
        let mut state := ← targs.mapM fun a => do return par (← text a)
        let mut e := ""
        let mut n := 0
        let mut moved := false
        let state0 := state
        for (p, i', as) in heldAt t' do
          let as := hA t' as state0
          let (pub, pe) ← overOrig c i' as targs[p]! table
          if pe != "rfl" then moved := true
          let cg := "(congrArg (fun _ir_z => " ++ typeAt b t' (state.set! p "_ir_z") ++ ") " ++ pe ++ ")"
          e := if n == 0 then cg else "(Eq.trans " ++ cg ++ " " ++ e ++ ")"
          state := state.set! p (at_ (copyName i' ++ ".ofOrig") (as ++ #[par pub]))
          n := n + 1
        if !moved then return f.name.toString
        return "(cast (Eq.symm " ++ e ++ ") " ++ f.name.toString ++ ")"
      | none => return conv[x]!
    let base := app ("@" ++ (← pubMinor j ci)) (conv ++ ihArgs)
    if fibreCopy j then return untypedLambda binders (← copyCase j ci motiveName base)
    if fibre && !(heldAt j).isEmpty then return untypedLambda binders (← fibreCase j ci motiveName base conv table)
    -- lifted, once moved to the copy-typed fields themselves
    let lift (v : String) := if fibre && ihs then upV v else v
    -- in lower mode a copy's `toOrig` is its original's at a constructor only by its rule
    let toOrigCast (v : String) : String :=
      if b.lower then par ("mumi_cast% [" ++ String.intercalate ", " toOrigEqs.toList ++ "] " ++ par v) else v
    if (copyOf j).isSome then return untypedLambda binders (toOrigCast (lift base))
    let copies := (Array.range c.fields.size).filter fun x => (copyField c.fields[x]!).isSome
    if copies.isEmpty then return untypedLambda binders (toOrigCast (lift base))
    -- transported along `ofOrig (toOrig x) = x`, one copy-typed field at a time
    let result ← c.pubResult.mapM resultText
    -- a field at a held member over one copy-typed field (`b : B v`): the case has it cast to
    -- the round trip, and it moves with that field
    let dependsOn (y : Nat) : Option Nat :=
      let g := c.fields[y]!
      match g.target with
      | some (t', _) =>
        if (heldAt t').size != 1 || !g.domain.isEmpty then none
        else
          let ms := copies.filter fun x => mentions g.type #[c.fields[x]!.name]
          if ms.size == 1 then some ms[0]! else none
      | none => none
    let mut v := base
    for x in copies do
      let f := c.fields[x]!
      let i' := (copyField f).get!
      let mut args := #[]
      for y in [:c.fields.size] do
        let g := c.fields[y]!
        if y == x then args := args.push "_ir_y"
        else if copies.contains y && y > x then
          let iy := (copyField g).get!
          let ga ← fArgs g
          -- under the field's binders, if it has any
          args := args.push (← lambda g.domain (at_ (copyName iy ++ ".ofOrig")
            (ga ++ #[at_ (copyName iy ++ ".toOrig") (ga ++ #[applyDomain g.name.toString g.domain])])))
        else match dependsOn y with
          | some x' =>
            if x' == x then args := args.push "_ir_b"
            else if x' > x then args := args.push conv[y]!
            else args := args.push g.name.toString
          | none => args := args.push g.name.toString
      let deps := (Array.range c.fields.size).filter fun y => dependsOn y == some x
      if let some y := deps[0]? then
        if deps.size == 1 then
          let g := c.fields[y]!
          let gty := replaceName (← text g.type) f.name.toString "_ir_y"
          let fam := "(fun _ir_y _ir_b => " ++ app motiveName (result ++ #[ctorApp b j ci args]) ++ ")"
          -- a cast along the motive's equation, not `alongIdx`: at a motive into a fixed type
          -- (`ctorIdx`) the kernel takes it at once
          v := "(cast (Mumi.motive_eq_along (F := fun _ir_y => " ++ gty ++ ") " ++ fam ++ " " ++ (← across ".ofOrig_toOrig" i' f) ++
            " (t' := " ++ conv[y]! ++ ") (cast_heq _ " ++ g.name.toString ++ ")) " ++ v ++ ")"
          continue
      let fam := "(fun _ir_y => " ++ app motiveName (result ++ #[ctorApp b j ci args]) ++ ")"
      v := "(cast (congrArg " ++ fam ++ " " ++ (← across ".ofOrig_toOrig" i' f) ++ ") " ++ v ++ ")"
    return untypedLambda binders (toOrigCast (lift v))
  let mut minorsC := #[]
  for j in internal do
    for ci in [:b.members[j]!.ctors.size] do
      if scope.contains j then
        minorsC := minorsC.push (← copyMinor j ci true (motive b j))
      else
        let c := b.members[j]!.ctors[ci]!
        let recs := c.fields.filter fun f => (scopedTarget b full f).isSome
        minorsC := minorsC.push (untypedLambda (c.fields.map (fun f => if f.implicit then "{_}" else "_") ++
          recs.map fun _ => "_") "PUnit.unit")
  -- `X.rec`, for each member written
  for k in scope do
    if (copyOf k).isSome then continue
    let m := b.members[k]!
    let idx := pubIdxNames b k
    let header ← dc (recOf k ++ " " ++ common ++ " " ++ (← pubArity b k (implicit := true)) ++
      " (_ir_self : " ++ typeAt b k idx ++ ") : " ++ app (motive b k) (idx ++ #["_ir_self"]))
    if fibre then
      -- at a universe of its own, which the lifted motives give
      let inner (xs : Array String) := app ("@" ++ free (elimName b m "rec")) (pa ++ motivesC ++ minorsC ++ xs)
      let body := if (heldAt k).isEmpty then downs (inner (idx ++ #["_ir_self"]))
        else app (inner (heldIdx k ++ #["_ir_self"])) (fibreArgs k (idx[·]!))
      emitDef "@[elab_as_elim] " (header ++ " := " ++ body)
      continue
    emitDef "@[elab_as_elim] " (recOf k ++ " " ++ common ++ " " ++ (← pubArity b k (implicit := true)) ++
      " (_ir_self : " ++ typeAt b k idx ++ ") : " ++ app (motive b k) (idx ++ #["_ir_self"]) ++ " := " ++
      app ("@" ++ elimName b m "rec") (pa ++ motivesC ++ minorsC ++ idx ++ #["_ir_self"]))
  -- over the fibre a held member's recursion is the same at equal points of it, whatever the
  -- proofs: what a rule at a constructor with a copy-typed field needs, its hypothesis being
  -- at `toOrig (ofOrig l)` there and at `l` in the public recursion
  let irrelArgs (k : Nat) : Array String :=
    (pa.map fun _ => "_") ++ motiveArgs.map (fun _ => "_") ++ minorArgs.map (fun _ => "_") ++
      (pubIdxNames b k).map (fun _ => "_") ++ #["_"] ++ (Array.range (padOf k)).map (fun _ => "_") ++
      (heldAt k).flatMap fun _ => #["_", "_", "(by first | rfl | assumption)", "_", "_"]
  if fibre then
    for k in scope do
      if (heldAt k).isEmpty then continue
      let m := b.members[k]!
      let idx := pubIdxNames b k
      let pads := (Array.range (padOf k)).map fun s => "_ir_p" ++ toString s
      let padBs := (Array.range (padOf k)).map fun s => "(_ir_p" ++ toString s ++ " : PUnit.{" ++ slots[s]! ++ "})"
      let mut bs := #[]
      let mut lhsA := #[]
      let mut rhsA := #[]
      let mut substs := #[]
      for n in [:(heldAt k).size] do
        let (p, i, as) := (heldAt k)[n]!
        let as := hA k as idx
        let a := "_ir_a" ++ toString n
        let b' := "_ir_b" ++ toString n
        bs := bs.push ("(" ++ a ++ " " ++ b' ++ " : " ++ origAt i as ++ ") (_ir_h" ++ toString n ++ " : " ++ a ++ " = " ++ b' ++ ") (_ir_x" ++
          toString n ++ " : " ++ at_ (copyName i ++ ".ofOrig") (as ++ #[a]) ++ " = " ++ idx[p]! ++ ") (_ir_y" ++ toString n ++ " : " ++
          at_ (copyName i ++ ".ofOrig") (as ++ #[b']) ++ " = " ++ idx[p]! ++ ")")
        lhsA := lhsA ++ #[a, "_ir_x" ++ toString n]
        rhsA := rhsA ++ #[b', "_ir_y" ++ toString n]
        substs := substs.push ("subst _ir_h" ++ toString n)
      let g := app ("@" ++ free (elimName b m "rec")) (pa ++ motivesC ++ minorsC ++ idx ++ #["_ir_t"] ++ pads)
      emit ("theorem " ++ ((heldName k).get!.toString) ++ "._fibre_irrel " ++ common ++ " " ++ (← pubArity b k) ++
        " (_ir_t : " ++ typeAt b k idx ++ ") " ++ join padBs ++ " " ++ join bs ++ " : HEq " ++ app g lhsA ++ " " ++ app g rhsA ++
        " := by
  " ++ String.intercalate "
  " (substs.push "rfl").toList)
  -- `F.rec_i`, for each copy, by structural recursion on the original
  for i in order do
    let k := memberOf i
    unless scope.contains k do continue
    let m := b.members[k]!
    let mut cs := #[]
    for ci in [:m.ctors.size] do
      let c := m.ctors[ci]!
      let mut ihs := #[]
      for f in c.fields do
        if let some (j, args) := scopedTarget b scope f then
          let args ← args.mapM text
          ihs := ihs.push (app ("@" ++ recOf j) (pa ++ motiveArgs ++ minorArgs ++ args ++ #[f.name.toString]))
      cs := cs.push ("  | " ++ (← origPat k c) ++ " => " ++ app ("@" ++ (← pubMinor k ci)) (fieldNames c ++ ihs))
    let idx := pubIdxNames b k
    emitDef "@[elab_as_elim] " (recOf k ++ " " ++ common ++ " " ++ (← pubArity b k (implicit := true)) ++ " : (_ir_self : " ++ orig i ++ ") → " ++ app (motive b k) (idx ++ #["_ir_self"]) ++ "\n" ++
      String.intercalate "\n" cs.toList)
  -- `X.casesOn`, for each member written
  for k in scope ++ apartHere do
    if (copyOf k).isSome then continue
    let m := b.members[k]!
    let idx := pubIdxNames b k
    let mot := "{motive : " ++ (← motiveType b k) ++ "}"
    let cminors ← (← soloMinors b k false).mapM dc
    let mut cargs := #[]
    for ci in [:m.ctors.size] do
      cargs := cargs.push (← copyMinor k ci false "motive")
    if !(heldAt k).isEmpty then
      let body := app (app ("@" ++ free (elimName b m "casesOn")) (pa ++ #[fibreMotive k "motive"] ++
        heldIdx k ++ #["_ir_self"] ++ cargs)) (fibreArgs k (idx[·]!))
      emitDef "@[elab_as_elim, cases_eliminator] " (renameMotive (motive b k) ((← dc ((heldName k).get!.toString ++ ".casesOn " ++ pubPs ++ " " ++ mot ++ " " ++
        (← pubArity b k (implicit := true)) ++ " (_ir_self : " ++ typeAt b k idx ++ ") " ++ join cminors ++ " : " ++
        app "motive" (idx ++ #["_ir_self"]))) ++ " := " ++ body))
      continue
    emitDef "@[elab_as_elim, cases_eliminator] "
      (renameMotive (motive b k) (m.name.toString ++ "." ++ casesName ++ " " ++ pubPs ++ " " ++ mot ++ " " ++
      (← pubArity b k (implicit := true)) ++ " (_ir_self : " ++ typeAt b k idx ++ ") " ++ join cminors ++ " : " ++
      app "motive" (idx ++ #["_ir_self"]) ++ " := " ++
      app ("@" ++ elimName b m "casesOn") (pa ++ #["motive"] ++ idx ++ #["_ir_self"] ++ cargs)))
  -- the rules: at a copy's constructor and at a constructor without nested fields, `rfl`
  let eqBinders := ps ++ " " ++ motives ++ " " ++ minors
  let ihsAt (c : Ctor) : CommandElabM (Array String) := do
    let mut ihs := #[]
    for f in c.fields do
      if let some (j, args) := scopedTarget b scope f then
        -- at a held member, its index over the original
        let args ← args.mapM fun a => do dc (← text a)
        ihs := ihs.push (← lambda f.domain (app ("@" ++ recOf j) (pa ++ motiveArgs ++ minorArgs ++
          args ++ #[applyDomain f.name.toString f.domain])))
    return ihs
  for k in scope do
    let m := b.members[k]!
    for ci in [:m.ctors.size] do
      let c := m.ctors[ci]!
      -- a held member's indices over the originals
      let result ← c.pubResult.mapM fun a => do dc (← text a)
      let major ← dc (ctorApp b k ci (fieldNames c))
      let lhs := app ("@" ++ recOf k) (pa ++ motiveArgs ++ minorArgs ++ result ++ #[major])
      let rhs := app ("@" ++ (← pubMinor k ci)) (fieldNames c ++ (← ihsAt c))
      let name := recOf k ++ "_" ++ (← dc c.name.toString)
      let copies := c.fields.filter fun f => (copyField f).isSome
      if (copyOf k).isSome || copies.isEmpty then
        emitEquation b name (eqBinders ++ " " ++ (← dc (← fieldsDecl c))) (lhs ++ " = " ++ rhs)
  -- the copies' recursions agree with the public ones at `ofOrig`, by induction on the original
  for i in order do
    let k := memberOf i
    unless scope.contains k do continue
    let m := b.members[k]!
    let C := copyName i
    if fibreCopy k then
      -- over the fibre: at any point `l` of it, the public recursion at `l`; by the copy's own
      -- induction, each case at `l` being at the original of the constructor
      let pads := (Array.range (padOf k)).map fun s => "_ir_p" ++ toString s
      let padBs := (Array.range (padOf k)).map fun s => "(_ir_p" ++ toString s ++ " : PUnit.{" ++ slots[s]! ++ "})"
      let kidx := pubIdxNames b k
      let stmt (xs : Array String) (c : String) := "∀ " ++ join padBs ++ " (_ir_l0 : " ++ origAt i xs ++ ") (_ir_e0 : " ++
        at_ (C ++ ".ofOrig") (xs ++ #["_ir_l0"]) ++ " = " ++ c ++ "), " ++
        app ("@" ++ free (elimName b m "rec")) (pa ++ motivesC ++ minorsC ++ xs ++ #[c] ++ pads ++ #["_ir_l0", "_ir_e0"]) ++ " = " ++
        app ("@" ++ recOf k) (pa ++ motiveArgs ++ minorArgs ++ xs ++ #["_ir_l0"])
      let byEqs := "(by repeat (first " ++ String.join (toOrigEqs.toList.map fun e => "| rw [" ++ e ++ "] ") ++ "))"
      let otherCopies := order.extract 0 ((order.idxOf? i).getD 0)
      let mut ms := #[]
      for ci in [:m.ctors.size] do
        let c := m.ctors[ci]!
        let own := c.fields.filter fun f => (dataTarget b f).any (·.1 == k)
        let conv ← convAll ".toOrig" c
        let pubC ← dc (ctorApp b k ci conv)
        let cidx ← c.pubResult.mapM fun a => do return par (← resultText a)
        let toO := at_ (C ++ ".toOrig") cidx
        let hl := "(Eq.trans (Eq.symm " ++ at_ (C ++ ".toOrig_ofOrig") (cidx ++ #["_ir_l0"]) ++ ") (Eq.trans (congrArg " ++ toO ++
          " _ir_e0) (" ++ byEqs ++ " : " ++ app toO #[ctorApp b k ci (fieldNames c)] ++ " = " ++ pubC ++ ")))"
        let rws := own.map (fun f => "_ir_ihI_" ++ f.name.toString) ++
          otherCopies.map (fun i' => copyName i' ++ ".rec_ofOrig")
        let steps := #["intro " ++ join pads ++ " _ir_l0 _ir_e0", "have _ir_hl : _ir_l0 = " ++ pubC ++ " := " ++ hl,
          "subst _ir_hl", "rw [" ++ free (elimName b m "rec" ++ "_" ++ c.name.toString) ++ "]", "try dsimp only"] ++
          (if rws.isEmpty then #[] else #["repeat (first " ++ String.join (rws.toList.map fun l => "| rw [" ++ l ++ "] ") ++ ")"]) ++
          #["rfl"]
        ms := ms.push (untypedLambda (fieldBinders c ++ own.map (fun f => "_ir_ihI_" ++ f.name.toString))
          ("(by
    " ++ String.intercalate "
    " steps.toList ++ ")"))
      emit ("theorem " ++ C ++ ".rec_ofOrig " ++ common ++ " " ++ (← pubArity b k (implicit := true)) ++ " (_ir_c : " ++ typeAt b k kidx ++ ") : " ++
        stmt kidx "_ir_c" ++ " :=
  " ++
        app ("@" ++ free (elimName b m "recD")) (pa ++ #["(fun " ++ join kidx ++ " _ir_c => " ++ stmt kidx "_ir_c" ++ ")"] ++ kidx ++ #["_ir_c"] ++ ms))
      continue
    let idx := pubIdxNames b k
    let copyRec (x : String) := app ("@" ++ elimName b m "rec") (pa ++ motivesC ++ minorsC ++ idx ++ #[at_ (C ++ ".ofOrig") (idx ++ #[x])])
    let mut alts := #[]
    for ci in [:m.ctors.size] do
      let c := m.ctors[ci]!
      let own := c.fields.filter fun f => (dataTarget b f).any (·.1 == k)
      -- the copy's rule needs `toOrig` unfolded to match: `erw`
      let mut steps := #["simp only [" ++ free (C ++ ".ofOrig") ++ "]", "erw [" ++ elimName b m "rec" ++ "_" ++ c.name.toString ++ "]",
        "simp only [" ++ recOf k ++ "_" ++ (← dc c.name.toString) ++ "]"]
      for f in c.fields do
        let some i' := copyField f | continue
        let fa ← fArgs f
        let h := if i' == i then "_ir_ihI_" ++ f.name.toString
          else app ("@" ++ copyName i' ++ ".rec_ofOrig") (pa ++ motiveArgs ++ minorArgs ++ fa ++ #[f.name.toString])
        steps := steps ++ #["have _ir_E_" ++ f.name.toString ++ " := " ++ (← across ".toOrig_ofOrig" i' f),
          "have _ir_H_" ++ f.name.toString ++ " := " ++ h]
      -- argument by argument: a copy-typed field by its round trip, its hypothesis by the agreement
      -- a minor premise cast by the copies' `toOrig` rules in lower mode: `HEq` to itself
      -- the raw minor premise's casts, which the rule leaves outside, off first
      steps := steps.push "repeat refine HEq.trans (cast_heq _ _) ?_"
      steps := steps.push ("congr 1 <;> first | rfl | assumption | exact HEq.rfl | exact cast_heq _ _ | exact (cast_heq _ _).symm | mumi_peel [" ++
        String.intercalate ", " toOrigEqs.toList ++ "]")
      -- every field named, the implicit ones by `@`
      let at? := if (c.fields.extract (nIdx k) c.fields.size).all (·.info == .default) then "" else "@"
      alts := alts.push ("  | " ++ at? ++ c.name.toString ++ " " ++ join (origFields k c) ++ " " ++ join (own.map fun f => "_ir_ihI_" ++ f.name.toString) ++
        " =>\n    " ++ String.intercalate "\n    " steps.toList)
    emit ("theorem " ++ C ++ ".rec_ofOrig " ++ common ++ " " ++ (← pubArity b k (implicit := true)) ++ " (_ir_x : " ++ orig i ++ ") : HEq " ++ copyRec "_ir_x" ++ " " ++
      app ("@" ++ recOf k) (pa ++ motiveArgs ++ minorArgs ++ idx ++ #["_ir_x"]) ++ " := by\n  induction _ir_x with\n" ++ String.intercalate "\n" alts.toList)
  -- the rule at a constructor with a nested field, by those
  for k in scope do
    if (copyOf k).isSome then continue
    let m := b.members[k]!
    for ci in [:m.ctors.size] do
      let c := m.ctors[ci]!
      let copies := c.fields.filter fun f => (copyField f).isSome
      -- in lower mode one without a nested field is not by `rfl` either: by the copies' too
      if copies.isEmpty && !(b.lower && fibre) then continue
      -- a held member's indices over the originals
      let result ← c.pubResult.mapM fun a => do dc (← text a)
      let major ← dc (ctorApp b k ci (fieldNames c))
      let lhs := app ("@" ++ recOf k) (pa ++ motiveArgs ++ minorArgs ++ result ++ #[major])
      let rhs := app ("@" ++ (← pubMinor k ci)) (fieldNames c ++ (← ihsAt c))
      let pubCtor ← dc (m.name.toString ++ "." ++ c.name.toString)
      if fibre then
        -- the recursion over the copies at the constructor, its case read back: the copies'
        -- recursions are the public ones, and what is at `toOrig (ofOrig l)` is what is at `l`
        let copyRecs := order.filter (fun i' => scope.contains (memberOf i')) |>.map fun i' => copyName i' ++ ".rec_ofOrig"
        let mut steps := #["simp only [" ++ recOf k ++ ".eq_1, " ++ free pubCtor ++ "]",
          "erw [" ++ free (elimName b m "rec" ++ "_" ++ c.name.toString) ++ "]",
          "try dsimp only [Mumi.Up.down, Mumi.Up.up]"] ++
          (if copyRecs.isEmpty then #[] else #["repeat (first " ++ String.join (copyRecs.toList.map fun l => "| rw [" ++ l ++ "] ") ++ ")"]) ++
          #["apply eq_of_heq",
            "repeat (first | refine (cast_heq _ _).trans ?_ | refine (Mumi.alongIdx_heq _ _ _ _).trans ?_)"]
        for f in copies do
          let i' := (copyField f).get!
          steps := steps.push ("have _ir_E_" ++ f.name.toString ++ " := " ++ (← across ".toOrig_ofOrig" i' f))
        -- proofs at `toOrig (ofOrig l)` and at `l` are of propositions equal by the round trips
        let rts := "repeat (first " ++ String.join (copies.toList.map fun f => "| rw [_ir_E_" ++ f.name.toString ++ "] ") ++ ")"
        let proofs := if copies.isEmpty then "rfl" else "(refine Mumi.heq_of_proofs ?_ _ _; " ++ rts ++ ")"
        -- a hypothesis at a held member: the same at the point `toOrig (ofOrig l)` and at `l`
        let irrels := (scope.filter fun k' => !(heldAt k').isEmpty).map fun k' =>
          "exact " ++ app ("@" ++ (heldName k').get!.toString ++ "._fibre_irrel") (irrelArgs k')
        steps := steps.push ("congr 1 <;> first | rfl | exact HEq.rfl | exact heq_of_eq (by assumption) | " ++
          "exact Mumi.heq_app _ (by assumption) | exact cast_heq _ _ | assumption | " ++
          String.join (irrels.toList.map (· ++ " | ")) ++
          "(congr 1 <;> first | rfl | exact HEq.rfl | assumption | exact heq_of_eq (by assumption) | " ++ proofs ++ ")")
        let name := recOf k ++ "_" ++ (← dc c.name.toString)
        -- what is at `ofOrig` of a constructor is at the copy's, which a rewrite checks
        let localRed := "set_option allowUnsafeReducibility true in\nattribute [local reducible] " ++ " ".intercalate (order.toList.map fun i' => copyName i' ++ ".ofOrig") ++ " in\n"
        let stmt := localRed ++ "theorem " ++ name ++ " " ++ eqBinders ++ " " ++ (← dc (← fieldsDecl c)) ++ " : " ++ lhs ++ " = " ++ rhs ++
          " := by\n  " ++ String.intercalate "\n  " steps.toList
        if copies.isEmpty then
          -- where the kernel took it, it is there already
          let msgs := (← get).messages
          try emit stmt catch e =>
            modify fun st => { st with messages := msgs }
            trace[Mumi.ir] "no rule over the originals at {c.name}: {e.toMessageData}"
        else emit stmt
        -- a held member's case split likewise, which the round trips' own prover does not reach
        if let some hn := heldName k then
          let mot := "{motive : " ++ (← motiveType b k) ++ "}"
          let cminors ← soloMinors b k false
          let minorNames := (Array.range m.ctors.size).map (minor b k ·)
          let clhs := app ("@" ++ hn.toString ++ ".casesOn") (pa ++ #["motive"] ++ result ++ #[major] ++ minorNames)
          let crhs := app ("@" ++ minor b k ci) (fieldNames c)
          let from_ := (steps.findIdx? (· == "apply eq_of_heq")).getD 0
          let csteps := #["simp only [" ++ hn.toString ++ ".casesOn.eq_1, " ++ free pubCtor ++ "]",
            "erw [" ++ free (elimName b m "casesOn" ++ "_" ++ c.name.toString) ++ "]", "try dsimp only"] ++
            steps.extract from_ steps.size
          let cstmt := localRed ++ "theorem " ++ hn.toString ++ ".casesOn_" ++ (← dc c.name.toString) ++ " " ++ ps ++ " " ++ (← dc mot) ++ " " ++
            join (← cminors.mapM dc) ++ " " ++ (← dc (← fieldsDecl c)) ++ " : " ++ clhs ++ " = " ++ (← dc crhs) ++
            " := by\n  " ++ String.intercalate "\n  " csteps.toList
          if copies.isEmpty then
            let msgs := (← get).messages
            try emit cstmt catch e =>
              modify fun st => { st with messages := msgs }
              trace[Mumi.ir] "no case split over the originals at {c.name}: {e.toMessageData}"
          else emit cstmt
        continue
      let mut steps := #["simp only [" ++ recOf k ++ ".eq_1, " ++ free pubCtor ++ "]", -- at the root, the only place there is for it: `erw` tries every subterm, at length
        "first | refine (" ++ elimName b m "rec" ++ "_" ++ c.name.toString ++ " ..).trans ?_ | erw [" ++ elimName b m "rec" ++ "_" ++ c.name.toString ++ "]",
        "try dsimp only", "apply eq_of_heq"]
      for _ in copies do steps := steps.push "refine (cast_heq _ _).trans ?_"
      for f in copies do
        let i' := (copyField f).get!
        let h := app ("@" ++ copyName i' ++ ".rec_ofOrig") (pa ++ motiveArgs ++ minorArgs ++ (← fArgs f) ++ #[applyDomain f.name.toString f.domain])
        -- under binders, pointwise: the two sides are functions into one family
        let h := if f.domain.isEmpty then h else
          String.join (f.domain.toList.map fun x => "Mumi.hfunext fun " ++ x.name.toString ++ " => ") ++ h
        steps := steps ++ #["have _ir_E_" ++ f.name.toString ++ " := " ++ (← across ".toOrig_ofOrig" i' f),
          "have _ir_H_" ++ f.name.toString ++ " := " ++ h]
      -- a minor premise cast by the copies' `toOrig` rules in lower mode: `HEq` to itself
      steps := steps.push ("congr 1 <;> first | rfl | assumption | exact HEq.rfl | exact cast_heq _ _ | exact (cast_heq _ _).symm | mumi_peel [" ++
        String.intercalate ", " toOrigEqs.toList ++ "]")
      let name := recOf k ++ "_" ++ (← dc c.name.toString)
      -- where its proof does not go through, the block stands without it, which the rule's absence says
      let msgs := (← get).messages
      try
        -- checked here, not in the background, where a failure would only be logged
        emit ("set_option Elab.async false in\ntheorem " ++ name ++ " " ++ eqBinders ++ " " ++ (← dc (← fieldsDecl c)) ++ " : " ++ lhs ++ " = " ++ rhs ++
          " := by\n  " ++ String.intercalate "\n  " steps.toList)
      catch e =>
        modify fun st => { st with messages := msgs }
        trace[Mumi.ir] "no rule over the originals at {c.name}: {e.toMessageData}"
  if hasProp then publishNestedJoint b dn ns
  if let some eqs := eqs? then
    equations.set none
    liftTermElabM <| publishEquationsOverNesting b dn ns eqs

end Mumi.IndRec.Family

namespace Mumi.IndRec
open Lean Elab Command

/-- Whether `e` declares an inductive in `Prop`. -/
private def isPropInductive (e : Syntax) : CommandElabM Bool := do
  let d := e[1]
  unless d.isOfKind ``Parser.Command.«inductive» do return false
  let (_, result) ← signature d[2]
  let (_, result) ← telescope result
  return result.isOfKind ``Parser.Term.prop

/-- The carrier a definition recurses over: the last binder of its signature
whose type is one of the block's inductives, if any. -/
private def majorOf (inductives : Array Name) (e : Syntax) : CommandElabM (Option Name) := do
  let d := e[1]
  unless d.isOfKind ``Parser.Command.definition do return none
  let (ps, ty) ← signature d[2]
  let (tele, _) ← telescope ty
  let mut out := none
  for b in ps ++ tele do
    let h := (unapp b.type).1
    if h.isIdent && inductives.contains h.getId then out := some h.getId
  return out

/-- The components of the block's declarations, each in source order,
dependencies first.  `e` depends on `f` when it mentions `f`'s name, and a
definition recursing over one of the block's inductives is kept with it, since
it matches on constructors that are the induction-recursion's to give. -/
private def components (elems : Array Syntax) : CommandElabM (Array (Array Syntax)) := do
  let names := elems.map (·[1][1][0].getId)
  let n := elems.size
  let inductives := (elems.zip names).filterMap fun (e, nm) =>
    if e[1].isOfKind ``Parser.Command.«inductive» then some nm else none
  -- a definition and the carrier it recurses over are one node
  let mut group : Array Nat := Array.range n
  for i in [:n] do
    if let some m ← majorOf inductives elems[i]! then
      if let some k := names.findIdx? (· == m) then
        let (gi, gk) := (group[i]!, group[k]!)
        group := group.map fun g => if g == gi then gk else g
  let roots := (Array.range n).filter fun i => group[i]! == i
  let members := roots.map fun r => (Array.range n).filter fun i => group[i]! == r
  let m := roots.size
  let deps : Array (Array Nat) := (Array.range m).map fun a =>
    (Array.range m).filter fun b => a != b &&
      members[a]!.any fun i => members[b]!.any fun j => mentions elems[i]! #[names[j]!]
  -- Tarjan over the quotient: components come out dependencies first
  let mut index : Array (Option Nat) := Array.replicate m none
  let mut low : Array Nat := Array.replicate m 0
  let mut onStack : Array Bool := Array.replicate m false
  let mut stack : Array Nat := #[]
  let mut counter := 0
  let mut out : Array (Array Nat) := #[]
  for root in [:m] do
    if index[root]!.isSome then continue
    let mut work : Array (Nat × Nat) := #[(root, 0)]
    index := index.set! root (some counter); low := low.set! root counter; counter := counter + 1
    stack := stack.push root; onStack := onStack.set! root true
    while !work.isEmpty do
      let (v, k) := work.back!
      if k < deps[v]!.size then
        work := work.pop.push (v, k + 1)
        let w := deps[v]![k]!
        match index[w]! with
        | none =>
          index := index.set! w (some counter); low := low.set! w counter; counter := counter + 1
          stack := stack.push w; onStack := onStack.set! w true
          work := work.push (w, 0)
        | some iw => if onStack[w]! then low := low.set! v (min low[v]! iw)
      else
        work := work.pop
        if let some (u, _) := work.back? then low := low.set! u (min low[u]! low[v]!)
        if low[v]! == index[v]!.get! then
          let mut comp := #[]
          let mut go := true
          while go do
            let w := stack.back!
            stack := stack.pop; onStack := onStack.set! w false
            comp := comp.push w
            go := w != v
          out := out.push comp
  return out.map fun comp => ((comp.flatMap fun a => members[a]!).qsort (· < ·)).map (elems[·]!)

/-- The universe an inductive is declared in, as written: `"Prop"`, or the
level of its `Type`. -/
private def levelOf (e : Syntax) : CommandElabM String := do
  let (_, result) ← signature e[1][2]
  let (_, result) ← telescope result
  if result.isOfKind ``Parser.Term.prop then return "Prop"
  if result.isOfKind ``Parser.Term.type then
    return if result[1].getNumArgs == 0 then "0" else (result[1][0].reprint.getD "0").trimAscii.toString
  return "?"

/-- The IR frontend.  The block is split only where it has to be: into its
strongly connected components, dependencies first, which are then regrouped
as far as a group can be one block -- carriers in one universe, with their
decoders and any inductives alone there -- so that a block in one universe
stays one block with one joint recursion, as a `mutual` is.  A group of
carriers and decoders is an induction-recursion and goes one universe up
through `Family` when indexed, otherwise through the original path; a group of
definitions alone, or of `Prop` inductives, is Lean's.  So members may sit in
different universes, and a `Prop` inductive the rest only refers to is
declared right after what it refers to.  An inductive of a group's universe
that names its carriers joins it, with the groups between, as does a `Prop`
inductive that names them, at any universe. -/
partial def elaborateAny (elems : Array Syntax) : CommandElabM Unit := do
  let elems ← bindAutoBound elems
  let elems ← Family.normalizeSorts elems
  let elems ← Family.promoteParams elems
  -- an equation between carriers is read at a copy of `Eq`
  if (← Family.nestedPrefix.get).isEmpty then
    if let some (elems, eqs) ← Family.denestEquations elems then
      Family.equations.set (some eqs)
      try
        elaborateAny elems
        if (← Family.equations.get).isSome then
          throwError "IR prototype does not yet take an equation between carriers of several components"
      finally Family.equations.set none
      return
  -- an index Lean would promote is a parameter, unless the block does not go through so
  if (← Family.nestedPrefix.get).isEmpty && (← paramNames.get).isEmpty then
    if let some (fixed, names) ← fixedIndices elems then
      let saved ← get
      try
        paramNames.set names
        elaborateRead fixed
        return
      catch e =>
        trace[Mumi.ir] "not with its fixed indices as parameters: {e.toMessageData}"
        set saved
      finally paramNames.set #[]
  elaborateRead elems
where
 /-- A block as it is read. -/
 elaborateRead (elems : Array Syntax) : CommandElabM Unit := do
  -- a nested occurrence: the block with copies, then its API over the originals
  if (← Family.nestedPrefix.get).isEmpty then
    if let some dn ← Family.denest elems then
      Family.nestedPrefix.set "_nested_"
      try
        elaborateRead (← Family.promoteParams (← Family.normalizeSorts dn.elems))
        Family.emitNestedPublic dn
      finally Family.nestedPrefix.set ""
      return
  let isInductive (e : Syntax) := e[1].isOfKind ``Parser.Command.«inductive»
  -- regroup: a component joins the group before it when both are carriers in
  -- the same universe (with their decoders)
  let mut groups : Array (Array Syntax × String) := #[]
  for comp in ← components elems do
    let inductives := comp.filter isInductive
    let levels ← inductives.mapM levelOf
    let level := levels.getD 0 ""
    let level := (levels.filter (· != "Prop")).getD 0 level
    let plain := level != "Prop" && !inductives.isEmpty
    if plain then
      if let some (g, l) := groups.back? then
        if l == level then
          groups := groups.pop.push (g ++ comp, l)
          continue
    groups := groups.push (comp, if plain then level else "")
  -- an inductive of the same universe naming the carriers of an earlier
  -- induction-recursion joins it, with what lies between, which it may need:
  -- one recursion, as in a `mutual`, and one universe up the only place its
  -- indices can be
  -- carriers with no decoder are one here where they are kept here for their proofs
  let keptHere ← Family.carriersHere.get
  let isIR (g : Array Syntax) := g.any isInductive &&
    (keptHere || g.any (·[1].isOfKind ``Parser.Command.definition))
  let mut i := 0
  while i < groups.size do
    let (comp, l) := groups[i]!
    -- `Prop` inductives over the carriers join whichever universe those are at:
    -- the block's one recursion is over the proofs as well
    let props := (← (comp.filter isInductive).filterM isPropInductive).size
    let allProp := props > 0 && props == (comp.filter isInductive).size
    if (!l.isEmpty || allProp) && (allProp || !isIR comp) then
      let carriers (g : Array Syntax) := (g.filter isInductive).map (·[1][1][0].getId)
      if let some j := (Array.range i).find? fun j =>
          (allProp || groups[j]!.2 == l) && isIR groups[j]!.1 && comp.any (mentions · (carriers groups[j]!.1)) then
        let merged := (groups.extract j (i+1)).flatMap (·.1)
        groups := (groups.extract 0 j).push (merged, groups[j]!.2) ++ groups.extract (i+1) groups.size
        i := j + 1
        continue
    i := i + 1
  -- carriers in several components, each an induction-recursion: the block's
  -- one recursion is built over theirs, once they are all declared
  let carrierGroups := groups.filter fun (comp, _) => comp.any isInductive
  let mut joint := (← Family.nestedPrefix.get).isEmpty && carrierGroups.size > 1 &&
    carrierGroups.all (isIR ·.1)
  for (comp, _) in carrierGroups do
    if !(← (comp.filter isInductive).filterM isPropInductive).isEmpty then joint := false
  if joint then Family.jointMembers.set (some (#[], 0))
  -- with a nesting, carriers at several universes: each is declared as the copies' are, under
  -- the names the API over the originals is built out of
  let levels := (groups.filter fun (comp, _) => comp.any isInductive).map (·.2) |>.filter (· != "")
  let apart := !(← Family.nestedPrefix.get).isEmpty && levels.any (· != levels.getD 0 "")
  let collected ← try
      for (comp, _) in groups do
        -- what an earlier group declared is the block's still, for the API over the nesting
        let consts ← blockConsts.get
        let elims ← elimUniverse.get
        elaborateGroup comp joint apart
        if apart then
          blockConsts.modify fun s => consts.foldl (·.insert ·) s
          elimUniverse.modify fun m => elims.foldl (fun m k v => if m.contains k then m else m.insert k v) m
      Family.jointMembers.get
    finally
      if joint then Family.jointMembers.set none
  if let some (ms, np) := collected then
    -- the members in the order written, which the recursion's motives follow
    let ns ← getCurrNamespace
    let written := (elems.filter isInductive).map (·[1][1][0].getId)
    let rank (m : Mumi.Displayed.Member) := (written.idxOf? (m.name.replacePrefix ns .anonymous)).getD written.size
    let perm := (Array.range ms.size).qsort fun a b => rank ms[a]! < rank ms[b]!
    let members := perm.map fun k =>
      { ms[k]! with scope := ms[k]!.scope.map fun j => (perm.idxOf? j).getD j }
    liftTermElabM <| Mumi.Displayed.publish { numParams := np, members, internal := "_ir_elim_" }
 elaborateGroup (comp : Array Syntax) (joint : Bool) (apart : Bool := false) : CommandElabM Unit := do
    let isInductive (e : Syntax) := e[1].isOfKind ``Parser.Command.«inductive»
    let inductives := comp.filter isInductive
    let props ← inductives.filterM isPropInductive
    let here := ((← Family.carriersHere.get) || apart) && props.size != inductives.size && !inductives.isEmpty
    if !here && (inductives.isEmpty || inductives.size == comp.size || props.size == inductives.size) then
      -- Lean's own: a block of definitions, or of inductives, with `mutual` taking several
      if h : comp.size = 1 then elabCommand comp[0]
      else elabCommand (mkNode ``Parser.Command.«mutual» #[mkAtom "mutual", mkNullNode comp, mkAtom "end", mkNullNode])
    else
      -- carriers at several universes: the block's one recursion is built over
      -- the encoding's, which only this path does
      let datas ← inductives.filterM fun e => return !(← isPropInductive e)
      let levels ← datas.mapM levelOf
      let several := levels.any (· != levels.getD 0 "")
      if here || (← Family.isIndexed comp) || several || joint || !(← Family.nestedPrefix.get).isEmpty then
        Family.elaborate comp
      else elaborate comp

end Mumi.IndRec
