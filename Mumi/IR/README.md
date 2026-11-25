# Experimental induction–recursion frontend

On the `mahlo-ir` branch, `import Mumi` also enables a syntax-directed IR
prototype. It shares Mumi's existing `mutual` interceptor. Stock Lean is tried
first; the rejection of a block mixing `inductive` and `def` triggers IR
translation. One kind of block without decoders comes here too, at the universe
written and with no axiom: an induction-induction whose own route leaves a `Prop`
member with no recursor, a proof there carrying a datum nothing in its conclusion
vouches for. Other mutual definitions and inductives keep their existing
elaboration. `set_option mumi.enabled false` disables all Mumi interception.

## Two representations

For a carrier written `inductive U : Type u`:

| Option | Generated carrier | Additional axiom used | Computation |
| --- | --- | --- | --- |
| `mumi.mahlo false` (default) | `U : Type (u+1)` | None | Ordinary graph induction; kernel reduction and compiled execution |
| `mumi.mahlo true` | `U : Type u` | `IR.mahlo.{u}` (and `Quot.sound`, through `funext`) | Stage-based carriers; general constructor equations reduce, and recursors and decoders reduce on closed values; compiled execution |

Upper mode deliberately changes the declared carrier universe. Decoder result
types are not shifted. Both modes use the same source syntax and public API.
Importing `Mumi` declares the reflection axiom in the environment even in upper
mode, but upper-mode definitions do not depend on it.

```lean
import Mumi

set_option mumi.mahlo false -- change to true for the small carrier
universe u
namespace MyTypes

mutual
  inductive U (A : Type u) : Type u where
    | base : U A
    | pi (a : U A) (b : El A a → U A) : U A
  def El (A : Type u) : U A → Type u
    | .base => A
    | .pi a b => (x : El A a) → El A (b x)
end

example (A : Type u) (a : U A) (b : El A a → U A) :
    El A (U.pi a b) = ((x : El A a) → El A (b x)) := rfl

def inhabit (A : Type u) (a₀ : A) (a : U A) : El A a :=
  U.rec a₀ (fun _ _ _ ih => fun x => ih x) a

example : inhabit Nat 7 (U.pi U.base (fun _ => U.base)) (42 : Nat) = (7 : Nat) := rfl
#eval (inhabit Nat 7 (U.pi U.base (fun _ => U.base)) (42 : Nat) : Nat) -- 7

end MyTypes
```

The closed example and `#eval` hold in both modes.  In lower mode the
recursion is on each value's well-foundedness along its actual children
(`IR.Stage.Wf`), built from its fields' own, so it is literal at a closed value,
and a node hands each child an accessibility proof that matches on a flag in
the child's stage first (`IR.flaggedAcc`): literal at a closed child, stuck at a
variable one exactly as the child's own proof is.  So `U.rec` and `El` reduce all
the way down a closed value, for the kernel and for `rfl` and `decide` alike, and
the variable-general `El_pi` and recursor equations are still literal `rfl`.
One thing stays: instance search unfolds only reducible definitions, so a
numeral or operation at a decoded type wants an ascription, `(42 : Nat)`.

## Generated API

Each member gets its named constructors and:

- `U.rec`: dependent mutual elimination into any `Sort`, with recursive
  hypotheses for every direct or function-valued recursive field;
- `U.recOn`: the major premise precedes the constructor cases;
- `U.cases` and `U.casesOn`: nonrecursive, dependent case analysis;
- `@[simp]` decoder equations such as `El_pi`, recursor equations such as
  `U.rec_pi`, and case equations such as `U.casesOn_pi`;
- `U.pi.inj`, `U.pi.injEq`, `U.pi.sizeOf_spec`, `U.ctorIdx` and `U.noConfusion`,
  as Lean states them.

Shared parameters follow Lean's own convention: the carrier takes them
explicitly (`U A`), its constructors and eliminators implicitly (`U.pi a b`,
`U.rec`), and a decoder as its author bound them. Every public declaration
reads as Lean's own would, binder for binder: all recursor motives share one
elimination universe, named and ordered as Lean names a recursor's (`U.rec.{u_1,
u}`: the motive's first, `u` unless the carrier uses it); for mutual blocks the
motives are named `motive_1`, `motive_2`, etc., in carrier declaration order
(just `motive` when a recursor has one); the minor premises are named by their
constructors, two of them alike where two members' constructors are, and bind
the fields as the constructor does, an implicit one implicitly; the hypothesis
at a field `x` is `x_ih`, and the major premise `t`. Cases follow carrier order
and then constructor order; recursive hypotheses follow the constructor's
ordinary arguments.

The recursors are registered with `induction_eliminator`; case analysis uses
`cases_eliminator`. Thus ordinary `induction a` works for a single carrier, and
`cases a` works for single and mutual carriers. For mutual induction, specify
the other motives when Lean cannot infer them, for example:

```lean
-- For the two-carrier example in MumiTests/IRMutual.lean:
example (a : IRMutualLower.Ty) : True := by
  induction a using IRMutualLower.Ty.rec (motive_2 := fun _ => True) <;> trivial
```

The public carriers are definitions, not new kernel inductive declarations.
Every carrier has a one-step view (`U.view`, built from `U.casesOn`), and `match`
goes through it, so a consumer is written as usual, structural recursion included:

```lean
-- In the MyTypes namespace from above:
def rank {A : Type u} (n : Nat) : U A → Nat
  | .base => n
  | .pi a _ => rank n a + 1
```

This compiles and runs in both modes. `contradiction`, `injection`, `cases` and
the rest work on equations between constructors as they do for an inductive.

A definition by `match` that recurses on a carrier is structural one universe up where the
carrier has no indices: it unfolds by `rfl`, computes under `decide`, and takes no axiom
(`MumiTests/IRStructural.lean`). So is one over several such carriers at once, which
are declared together. In a block with a nesting that holds of recursion on a
carrier's own fields, with the rule at a nested field by `rfl` only where the field is
closed. Otherwise -- at the written universe, over an indexed carrier, or over a carrier
and a nesting at once -- Lean takes the definition by well-founded recursion.

## Indexed carriers, and induction-induction in the same block

A carrier may be *indexed*, and an index domain may be another carrier of
the block or a type a decoder computes.  A decoder may then recurse
over an indexed carrier, and its result may read the decoders of the indices.
So one `mutual` may hold induction-induction and induction-recursion at once:

```lean
mutual
inductive Ctx : Type where
  | nil : Ctx
  | ext (Γ : Ctx) (A : Ty Γ) : Ctx
inductive Ty : (Γ : Ctx) → Type where
  | U (Γ : Ctx) : Ty Γ
  | Pi (Γ : Ctx) (A : Ty Γ) (B : Ty (Ctx.ext Γ A)) : Ty Γ
def Env : Ctx → Type
  | .nil => PUnit
  | .ext Γ A => (ρ : Env Γ) × El Γ A ρ
def El : (Γ : Ctx) → Ty Γ → Env Γ → Type
  | _, .U Γ => fun _ => Nat
  | _, .Pi Γ A B => fun ρ => (a : El Γ A ρ) → El (Ctx.ext Γ A) B ⟨ρ, a⟩
end

example (Γ : Ctx) (A : Ty Γ) (B : Ty (Ctx.ext Γ A)) :
    El Γ (Ty.Pi Γ A B) = fun ρ => (a : El Γ A ρ) → El (Ctx.ext Γ A) B ⟨ρ, a⟩ := rfl
```

`MumiTests/IRTangle.lean` is the stress case: a carrier `A` holding a `B` and a
`D`, `F : A → Type` reading `D` at the `B` inside, `B` indexed by an `A` and by
`F` of it, `D` a type computed from a `B`, and `E` indexed by all three, in one
strongly connected block.

One universe up, [Family.lean](Family.lean) does this by the same graph
encoding as above.  A carrier `X` with decoders `f₁ … fₖ` becomes a record
`_ir_X_Sem` of the decoders' values and a graph `_ir_X` indexed by it; an index
of carrier type is split into its semantic half and its graph half, and a
decoder applied to it reads the semantic half.  What is left is a `mutual` of
indexed graph families that is still induction-inductive wherever the written
block was, and it goes through the ordinary `mutual` command -- to Lean when
its arities are plain, to `Mumi.IndInd` when they name each other, with
`mumi.separate false` so the joint recursor is kept.  The public carrier is
`(s : _ir_X_Sem …) × _ir_X … s`, a decoder is a projection, a constructor packs
the decoders' clauses with the graph constructor, and `X.rec` is the graph's
recursor with its motives and minor premises repacked.  Every decoder equation
and iota rule is `rfl`, and no axiom is added.

At the universe the block is written at, `set_option mumi.mahlo true`, the
same block goes through the stage engine.  The raw carriers are not indexed:
one signature holds every carrier, its descriptions read the indices'
semantics off the decoded fields, and a constructor's coherence -- that the
index recorded in its decode is the one written -- is a proof field after its
recursive fields.  On top of the raw carriers sits `_ir_X_Good`, a mutual
`Prop` family over raw values and their coherences, and the public `X i₁ … iₙ`
is the subtype of raw values it certifies; a decoder is the recorded semantics
transported along the certificate's coherence, and `X.rec` is the stage
engine's induction -- on the raw value's well-foundedness along its children,
which the certificate yields -- with the packed index and certificate as its motive's
arguments, cast back to the written index by the equations the certificate
yields.  The decoder equations and iota rules are still definitional, and are
stated as `@[simp]` theorems proved by `Eq.refl` -- checked by the kernel
directly, with only the statement elaborated: the two sides are small as
shared graphs but astronomically large as trees, which the elaborator's
unifier walks without sharing and the kernel does not.  One the kernel rejects
is skipped and reported under `trace.Mumi.ir` rather than failing the block;
`set_option mumi.ir.equations false` states none of them.  Recursors and decoders at a closed term normalise; as everywhere in lower
mode, numerals a decoder computes want an ascription, `(0 : Nat)`, since
instance search does not unfold the encoding.  What is defined through the recursors
compiles and runs: at run time a value is its constructor arguments together
with its outputs, computed once when it is built (`IR.Stage.Runtime`), a
node's field is the same object, and the reflection axiom is never executed.

The generated API is as above -- `X.rec` over every motive in the block,
`X.recOn`, `X.casesOn`, `X.cases`, `@[simp]` decoder, recursor and case
equations -- plus `X.recD`, the one-motive recursor with the other carriers'
motives discharged at `PUnit`, which is what `induction x` uses (`X.rec` asks for
every motive, so it is for `induction … using` and term mode).  Motives are
`motive_1`, `motive_2`, … in carrier order (`motive` for a single carrier).
The constructors' semantics are written by the decoders' clauses, so that a
decoder at a constructor unfolds to what its clause says (`F (A.cons x c b d)` to
`F x × D x c b`), and an index term elaborated against one holds no encoding.

Its restrictions, beyond the general ones below:

- A decoder is `def f (params) : (i₁ : I₁) → … → (iₙ : Iₙ) → X params i₁ … iₙ → R`:
  the carrier's indices bound in order just before it, at exactly those names.
  Its equations take one pattern per index (`_` or a name) and a constructor
  pattern, read as the next item says.
- An index domain that mentions a carrier is that carrier applied outright to
  its indices, or a nested application (`Good : List Code → Prop`, `B : List U →
  Type`), which is declared over the copy of the nesting and read back at
  `ofOrig`, its `Good []` at the copy's `nil`.  Anything else about a value of carrier
  type -- an index, a field, the value a decoder is about -- is read only
  through decoders.  The exception is an equation, `(h : x = t)` for a field `x`
  of carrier type and any index term `t`: it is a nesting of the block in `Eq`, whose
  motive the recursor displays (`motive_2 : (x : A) → motive_1 x → (a : A) → motive_1 a →
  x = a → Prop`).  Other nested occurrences may stand beside it
  (`MumiTests/IREqualityNested.lean`), but not yet one that indexes a member, or one `t` is built out of; nor carriers that split into several
  components.  One universe up the recursor takes `Quot.sound`, for `funext`,
  where the carrier has a higher-order field (`MumiTests/IREquality.lean`).
- An index argument of carrier type is a field, a field applied to its own
  binders, or a constructor application (written `Ctx.ext Γ A` or `.ext Γ A`).
  A constructor application whose argument is a function field applied to a
  binder, `Ty (.ext Γ (f n))`, goes through in both modes; one universe up the
  erasure underneath reaches its hypothesis through `f`, under `n`.  A constructor nested inside another in an
  index term, `E (A.cons (A.cons …) …) …`, goes through in both modes.  One
  universe up its decode reduces and every equation is `rfl`.  At the written
  universe the lower view names each nested application by a hidden raw field
  the public constructor supplies -- one that is an argument of another
  application is substituted for in the certificate, one that is a conclusion
  index is bound and pinned by an equation -- and the recursors, `casesOn` and
  iota rules are definitional as before.  At an indexed carrier the coherence
  of such an index -- `Tm Γ (.pi A .base)`, a constructor of `Ty` nested in
  another's -- is proved by rewriting its semantics a layer at a time with the
  constructors' semantic rules `_ir_X_c_pubsem`, each checked by the kernel at
  variables, where it is definitional (`ir_kernel_rfl`).  A decoder equation whose
  right-hand side reads a decoder at such a nested index, as
  `El Γ (Ty.deep Γ A B C) = El (.ext (.ext Γ A) B) C` does, transports along
  the decode of that index; it is generated by rewriting the index to the
  semantics the constructor recorded, by the same semantic rules, and since a
  nested node's decode reduces (`IR.flaggedAcc`) it holds by `rfl` as well.
  (The hidden fields and these proofs date from when it did not, and could now
  be simplified.)  At an index one constructor deep,
  `E (A.cons x c b d) …`, every equation is `rfl`.
- `X.rec` compiles whoever declares the graph block: where that is Lean, its kernel
  recursor gets a copy proven equal to it (`Mumi/CompileRecursors.lean`).
- A carrier gets a view from its `X.casesOn` (`Mumi.addViewByCases`), so `match` runs
  through it, and a definition has an equation for each constructor
  (`MumiTests/IRMatchIndexed.lean`). In lower mode a carrier with a constructor at an index
  that has its type only by a decoder computing, `(c, d)` at `F (cons c d)`, is matched by
  `cases` instead, and has only the one equation.
- `match` and `cases` at an index that is a constructor, on a `Ty (.ext c a)`, solve it by the
  constructor's injectivity (`Mumi/CtorTactics.lean`), through the view.  `rw` has an equation
  for each constructor the index leaves; `simp` has them where the definition recurses.

## Components, and members in different universes

A block is split only where it has to be.  Its strongly connected components,
dependencies first, are regrouped as far as a group can be one block --
carriers in one universe with their decoders -- so that a block in one
universe stays one block with one joint recursion, as a `mutual` has.  A group
of carriers and decoders is an induction-recursion of its own; one of
definitions alone, or of `Prop` inductives, is Lean's.  So the members may sit
in different universes as long as no component mixes them -- and without a
`Prop` to run a dependency through, none can, since a `Type 1` carrier cannot
take a `Type 3` field: in `MumiTests/IRUniverses.lean` `A : Type 1` and `F`
are one group, `B : Type 3` and `G`, which read them, another, and each lands
where it was written (one universe up, one above).  With a `Prop` to run the
dependency through, one component does span universes: `A : Type 1` takes a
proof of `P x`, `P`'s constructor takes a `B : Type 3`, and `B` takes an `A`.
One universe up that is taken, as the next section says;
`MumiTests/IRUniversesProp.lean` is it, in both modes: at the written
universe each carrier stays where it was written, on one stage engine per
universe, `A`'s first, `B`'s reading `A`'s raw terms and decoder as values of
a type already there -- a plain field, with its certificate demanded by `B`'s
-- and the certificates of all of them in one `mutual` after every engine.
The encoding then has a recursion per component or engine, with no hypothesis at
another's carrier, and `Mumi/Displayed.lean` joins them: `A.rec` and `B.rec` are
one recursion over the block.

## A `Prop` in the block

A decoder may land in `Prop`, and a constructor may take a proof of it as a
field: `Inh : U → Prop` below is recursive with `U` and `El`, and `U.pi`
asks for `Inh a`.  A `Prop` inductive may sit in the same `mutual` too, indexed
by the carriers and reading the decoders -- `Good` here, with `Fine` mutual
with it.  Nothing is defined by recursion on a proof, so such a member is no part
of the induction-recursion proper, but it is of the block all the same: it goes
through the encoding with the carriers, and there is one recursor over the data
and the proofs, whether or not a carrier mentions it.

The case that needs this is a carrier that does mention it -- `U.pi (a : U) (b : El a → U) (h : Good a)`,
with `Good : U → Prop` in the block -- the `Prop` member is in the component
and goes through the encoding, one universe up, as the data's
well-formedness: the graph constructors take no proof fields, and after the
graph block a `mutual` of Lean's own declares, in `Prop`, a predicate over
every carrier's graph -- a node is well formed when its fields are and the
proofs the constructor was written with are at hand -- and the `Prop` member
itself, over the graphs, its fields of carrier type each followed by their
well-formedness.  The public carrier is the subtype of its graph by the
predicate.  The encoding's two recursions, over the data and over the proofs, are
internal (`X._ir_elim_rec`), and the public `U.rec` and `Good.rec` are one joint
recursion built out of them (`Mumi/Displayed.lean`): a motive per member, `Good`'s
*displayed*, `motive_2 : (a : U) → motive_1 a → Good a → Prop`, and a hypothesis at
every field, the proofs included, with iota still `rfl`.  `cases` drives
`Good.casesOn`.  A `Prop` constructor may
take a field of carrier type its conclusion does not mention -- the proof
carries its well-formedness -- which is what lets a `Prop` tie carriers in
different universes together (`MumiTests/IRUniversesProp.lean`).  One thing
changes for the writer: a proof a constructor was built with is no field of
the data, so `Good.pi _ _ h …` has to name `h` where `Good.pi _ _ _ …` used to
infer it.

A `Prop` member may relate several values (`Conv : (A : Ty) → Tm A → Tm A →
Prop`), and may be indexed by a proof of another (`Sound : (Γ : Ctx) → Ok Γ →
Prop`), which is erased as for a data member (below).  A `Prop` member that
Lean would let eliminate into any sort -- a syntactic subsingleton, one
constructor whose fields are proofs or appear in its indices, as `Acc` -- does
so here too, when it is the block's only proposition: the member is declared
again on its own after the block (`_ir_P_Large`), Lean's kernel decides, and
where it allows it `P.induct` and `P.casesD` are the copy's, through
`P.toLarge`/`P.ofLarge`, at the motive read back by proof irrelevance, with
the rule `P.induct_c` an equation (`MumiTests/IRPropMore.lean`); `P.rec` is the
joint recursion, into `Prop`.  A proof of the member that the constructor's own
conclusion names (`Good (.suc a k)` with `k : Good a`) the copy keeps as it is, beside
one of its own.  A decoder may
recurse over such a member, and over no other one, where equal proofs could
decode differently; it is defined after the block by that recursor, with its
equations, and nothing in the block may use it.

A `Prop` member may be an index domain, `Tm : (Γ : Ctx) → Closed Γ → Ty Γ →
Type` or `Ty : (Γ : Ctx) → Ok Γ → Type` with `Ok` and `Ctx` naming `Ty` back
(`MumiTests/IRPropIndex.lean`).  A proof is no data here either: the index is
erased from the graphs, the raw carriers and the certificates, and kept for
the types to say, so `Tm Γ h A` and `Tm Γ h' A` are the same type by `rfl`, as
of a real inductive family; the motive takes it like any other index, a
recursion quantifies its graph or stage motive over it, and the conclusion's
proof and the motive's agree by proof irrelevance.  An inductive of the
block's universe that names the carriers -- `Tm` with no decoder of its own --
joins the block, with what lies between, as in a `mutual` it would: one joint
recursion, and one universe up the only place its indices can be.

At the written universe the same idea lands on what is already there: the
raw terms carry no proofs, the certificates `_ir_X_Good` do -- a data member's
constructor takes each proof where it was written, as a proof of the `Prop`
member's certificate -- and the `Prop` member is a certificate `_ir_P_Good`
over the raw halves of its indices, in the one `mutual` with the others.  The
recursion reads the proofs off the certificate's shape like the fields'
certificates, the proofs' own recursion comes from the certificates' joint
recursor, the public `U.rec` and `P.rec` are joined as above, and every equation is
`rfl` as before.
`MumiTests/IRPropSCC.lean` is this block, and an indexed one with a `Prop`
its carriers need, in both modes.

```lean
mutual
inductive U : Type where
  | base : U
  | pi (a : U) (b : El a → U) (h : Inh a) : U
inductive Good : U → Prop where
  | base : Good .base
  | pi (a : U) (b : El a → U) (h : Inh a) (ha : Good a) (hb : ∀ x, Good (b x)) : Good (.pi a b h)
inductive Fine : U → Prop where
  | base : Fine .base
  | pi (a : U) (b : El a → U) (h : Inh a) (ha : Good a) (hb : ∀ x, Fine (b x)) : Fine (.pi a b h)
def El : U → Type
  | .base => Nat
  | .pi a b h => (x : El a) → El (b x)
def Inh : U → Prop
  | .base => True
  | .pi a b h => ∀ x : El a, Inh (b x)
end
```

`MumiTests/IRProp.lean` is this block in both modes, and
`MumiTests/IRUniverses.lean` has carriers in `Type 1` and `Type 3`, one
component each, in both modes.

## Supported input fragment

The prototype supports several carriers and several recursive functions per
carrier, including dependent outputs. A later decoder's result may refer to an
earlier decoder on the same argument. Constructor fields can use earlier
recursive arguments' decoded types, values, and numerical measures. Recursive
fields may be dependent functions with several arguments, and ordinary fields
may be proofs. Function-valued decoder results are supported as well.

Current restrictions are explicit:

- Carriers are nonempty declarations, indexed or not, in both modes (see the
  sections above). Their recursive occurrences are direct, functions
  returning a carrier, or nested in an inductive type declared before the block
  (`List U`, `Option (U α)`, `U × U`, one inside another). Negative
  occurrences and carriers in recursive argument domains are rejected.
- A nested occurrence is taken as Lean's kernel takes one, by a copy of the
  outer type specialised to the block (`U.nested_List_1`), a carrier like any
  other, with `ofOrig`/`toOrig` and their round trips. What is public is stated
  over the original: the constructor takes `List U`, a decoder over `List U`
  matches on `[]` and `a :: as`, and `U.rec` has a motive per nested
  application with its constructors' cases, `U.rec_1`, `U.rec_2`, … entering
  the recursion there; `U.casesOn` is over the original too. Every decoder
  equation and every rule of `U.rec_i` is `rfl`, as is the rule of `U.rec` at a
  constructor without a nested field; at one with, `U.rec_tuple` is a theorem,
  since a value stores the copy and `toOrig (ofOrig fs) = fs` is not
  definitional; at a closed `fs` it is `rfl` again. The block's own eliminators,
  over the copies, are `X._nested_rec` and so on. A nesting whose arguments
  name a field or an index (`List (U n)` where `n` varies, `List (Fin k × U)`
  in a constructor with a field `k`) has its copy indexed by them, and its
  motive takes them first, `motive_2 : (n : Nat) → List (U n) → Sort _`, as in
  `Mumi.IndInd`; one copy serves however the block names them. A proposition
  indexed by a nested application (`Good : List U → Prop`) is the member over
  the copy at `ofOrig`, and so is a data carrier so indexed (`B : List U →
  Type`, `B.mk (a : U) : B [a]`), at any number of indices, with nested fields
  of its own (`B.cons (a : U) (l : List U) (b : B l) : B (a :: l)`), beside
  nested fields elsewhere, and with decoders (`g : (l : List U) → B l → Type`,
  `g l b` being the decoder over the copy at `ofOrig l`), whose clauses read the
  index as any index of carrier type, through decoders (`| l, .mk a => fs l`,
  `fs` the decoder over `List U`; `l.length` is refused); a constructor with a
  field at `B` is published over the original. Inside, `B`'s motive is stated
  over the fibre of `ofOrig`, `∀ l, ofOrig l = x → motive l _`, the other
  motives lifted to its universe (`Mumi.Up`), and `B.rec l t` is the recursion
  at `ofOrig l` at `l` and `rfl`: only `ofOrig` has to compute at a
  constructor, which at the written universe the kernel does, where it does not
  follow `toOrig` at a closed term of a copy. A copy a field is of is over the
  fibre of its own `ofOrig`, and in `B.cons`'s case the field `l` is read off
  the point `a :: l` of the fibre, so the case split computes at the
  constructor. Every rule is `rfl` but at a constructor with a nested field,
  where its hypothesis there is `U.rec_i`'s and it holds by `simp`, as for any
  nested field. The nesting may name an earlier index of the carrier (`B : (n :
  Nat) → List (V n) → Type`): its copy is indexed by it, and `B n l` is the
  member over it at `ofOrig l` all the same. A nested occurrence may sit under
  binders (`(f : Nat → List U)`): the constructor stores `fun n => ofOrig (f n)`,
  and its rule holds by `simp`, the round trip there needing `funext`. A nested
  occurrence may be in an indexed family (`(fs : Vec U n)`): the copy is then an
  indexed family itself, one for all the family's indices, its constructors at
  the indices the original's conclude at, and `U.rec`'s motive for it is Lean's,
  `(a : Nat) → Vec U a → Sort u` (tests in `MumiTests/IRNestedIndexed.lean`).
  A proposition beside nested fields (`Ok : U → Prop` with `U.pair (h : Ok a)`)
  makes `U.rec` the joint recursion with `Ok`'s motive displayed over `U`'s,
  also where `Ok`'s own constructors take a nested field (`Ok.tuple (fs : List
  U)`, at `Vec U n` or `List (V k)` as well): its case is moved across the round
  trip as the data's is, and `Ok.casesOn` is cut out of `Ok.rec`.
  A carrier may be indexed by such a nesting at earlier indices (`B : (n : Nat) →
  Vec A n → Type`); a nested field of its constructors is read through `toOrig`,
  so its case split there holds by `simp`. A constructor may take both a nested
  field and one held over it (`A.box (v : List A) (b : B v)`), and a nesting may
  name several of the block's types (`Hom U V n`). Not yet: the family's index there at
  another term (`Vec A (n + 1)`); a
  proposition indexed by a nesting naming an earlier index (`P : (n : Nat) →
  List (V n) → Prop`), whose recursion is built with the data's, which takes one
  index at a nesting; carriers indexed by nestings landing at different universes;
  each of these is refused with a message saying so. `induction` with every motive
  is `induction … using U.rec`, as for Lean's own nested inductives. An index every constructor fixes to a field of its own
  (`V : Nat → Type` with `base (n : Nat) : V n` alone), which Lean promotes to a
  parameter, is read as one (`Mumi.IR.FixedIndices`): `V.rec : {a : Nat} → {motive : V a →
  Sort u} → motive (V.base a) → (t : V a) → motive t`, the constructor binding it
  as written.
- Shared parameters must be typed and repeated identically on all
  declarations, bound as the author wishes: explicit, implicit
  (`inductive U {α : Type}`, which a carrier is then written without inside
  the block, or as `U (α := α)`), or instances (`[BEq α]`, named or not), on
  the carriers as on a decoder. The public constructors and eliminators take them
  implicitly. Inside the block a constructor is written without them, `U.pi a b`
  or `.pi a b` (or `@U.pi A a b`, all of them), and a decoder call writes the
  ones its declaration binds explicitly. Use surrounding `universe`
  declarations; members may sit at different levels of them, `Type u` beside
  `Type (u+1)`; `Sort (u+1)` is `Type u`, and `Sort u` is refused, as Lean
  refuses it of an inductive: at `u = 0` the carrier would be a proposition,
  and a decoder into a type would tell equal proofs apart. Section variables,
  default parameters, and per-declaration universe lists are not supported.
- A parameter may vary, `wrap (u : U (List α)) : U α`, which Lean 4 refuses
  and which is sound, as in Coq: from the first parameter an occurrence
  varies on, the parameters are indices, each constructor binds them
  implicitly (`U.wrap : {α : Type} → U (List α) → U α`), the motive takes them,
  and a decoder binding them before its colon reads as before. One universe up
  this costs nothing; at the written universe a carrier records its indices,
  so one of type `Type` needs the carrier in `Type 1`, and a small one, `(n :
  Nat)`, varies in `Type` as well.
- A constructor field written `{x : T}`, `⦃x : T⦄` or `[x : T]` is bound so
  in the public constructor and in the minor premises, as Lean's own are. Inside the block a constructor application in an index term writes
  every field or only the explicit ones, `Tm Γ (.pi A .base)` for
  `Ty.pi {Γ} (A) (B)`; the implicit ones are found as Lean's elaborator would
  find them here, by matching the constructor's conclusion against the index
  the application stands at and the types of its explicit fields against those
  of the arguments, and one that cannot be found so is an error. An index of a decoder written `{Γ : Ctx}` before the
  colon is implicit in the public decoder, and the clauses and the equation
  patterns write the explicit ones only. A binder of a field written without
  a type, `(hb : ∀ x, Good (b x))`, is left to inference; what a clause says is
  passed through as the term it is, whatever notation it uses.
- Decoder headers have the form `def f (params) : U params → Result` or
  `def f (params) : (a : U params) → Result a`. The equations are written as a
  `def`'s are and read into one per constructor (`flattenEquations`): `_` for a
  field the clause does not use; a catch-all, `| _ => r`, covering every
  constructor no earlier equation does; several equations of one constructor, or
  a nested pattern on a field of no carrier type (`| .fin 0 => …`, `| .fin (n+1)
  => …`), read as one whose right side is a `match` on those fields.  A field of
  carrier type is read only through decoders, so its pattern is a name or `_`; a
  nested pattern into it is refused.  Recursive calls must explicitly name the
  decoder, repeat its explicit shared parameters unchanged, and target a
  recursive field (possibly applied to its arguments) -- any of them, in a
  clause; in a later field's type, an earlier one.  A termination annotation is
  accepted and ignored: a decoder recurses structurally by construction
  (`MumiTests/IREquations.lean`).
- A constructor in an index term or a clause may be written `.c`; when the
  block is read it is given its full name, applied to the parameters with `@`,
  so that it is read the same where no expected type resolves the dot.
- Use simple declaration names inside a `namespace`. A documentation comment
  on a member, a constructor or a decoder goes onto the public declaration;
  attributes, other modifiers and `where` declarations are not yet supported. A
  `deriving` clause on a member takes `Repr`, `BEq`, `Hashable`, `Inhabited` and
  `Nonempty`, not `DecidableEq`.
- This is syntax-directed translation, not arbitrary Lean term elaboration:
  opaque binding macros and hidden/aliased recursive occurrences are outside
  its contract. Ordinary lambdas, dependent function types, lets, and matches
  are supported with fresh local names. Shadowing block/parameter/field/equation
  names is rejected, as are ambiguous equation-variable renamings. Move tactic
  proofs, `do` notation, and local recursive definitions into external helpers.
  `_ir_...` names are reserved, as are recursor binder names `motive...`.
- Lower-mode ordinary argument types and recursive index domains must fit in
  `Type u` (proof arguments are boxed automatically). Both modes' bundled
  decoder outputs must fit in `Type (u+1)`.

Rejected generation is rolled back, including declarations already emitted
before a later type error; `set_option mumi.ir.debug true` keeps what was
emitted instead, so that it can be inspected. Turn on
`set_option trace.Mumi.ir true` to inspect the generated commands. Large
lower-mode blocks may need a higher `maxRecDepth`; tests use 4000–6000.

## Implementation and trust boundary

[Frontend.lean](Frontend.lean) generates ordinary Lean declarations and has them
elaborated and kernel checked. It does not introduce placeholder axioms, skip
kernel checking, or use `sorry`. The lower mode's stage engine runs, at run time, on
`unsafe` companions wired in by `implemented_by` (`Basic.lean`, `Stages.lean`), and
so does an eliminator for which no proven copy can be made. Public computational
definitions are exposed across modern Lean `module` boundaries; the tests
include a separate importing module.

Upper mode generates semantic records and a mutually inductive graph of their
interpretations. The public carrier pairs an interpretation with its graph
derivation. Lower mode generates positive descriptions, uses the shared
accessibility/stage engine, and restricts raw codes by mutually inductive `Prop`
certificates. The certificates recover canonical children for the stage-free
public eliminators. Proof irrelevance is essential to their conversion behavior.

[Basic.lean](Basic.lean) provides the shared `Mumi.IR` vocabulary; the stage
engine is not regenerated per block. For `MyTypes.Biggie`, block-specific names
look like `MyTypes._ir_Biggie`, `MyTypes._ir_Biggie_Sem`,
`MyTypes._ir_Biggie_Good`, and `MyTypes.Biggie._ir_view`. These are deliberately
underscored, not opaque or inaccessible private declarations.

The underlying backend retains its `IR` namespace for compatibility, including
the exact sole additional axiom in [Mahlo.lean](Mahlo.lean):

```lean
axiom IR.mahlo.{u} : IR.Reflection.{u,u+1}
```

This is an operational Mahlo-style reflection assumption. Its proposed
set-theoretic justification is not formalized, and kernel checks do not prove
its consistency. Adding blocks does not add axioms. Generated upper-mode definitions are
axiom-free, but for `Quot.sound` where a nesting is under binders; lower-mode
definitions use `IR.mahlo` and `Quot.sound`. As usual, Lean's own
automatically generated constructor `injEq` lemmas can use `propext`.

## Tests

Run `lake test`, or `lake build Mumi MumiTests`. Both build modules in parallel and
some take over 2 GB each; on a small machine build them one at a time.

Most blocks are tested by specification with `mumi_spec`, as the main README's
"Testing against a specification" describes; for an induction-recursion the
one thing the specification takes from the mode is the universe of an
upper-mode carrier.  What the IR frontend does not yet give is marked at each
block with `xfail`.
`MumiTests/IRUpper.lean` and `MumiTests/IRLower.lean` are written out by hand,
as a reader's first stop.

`MumiTests/IRFamily.lean` and `MumiTests/IRTangle.lean` cover the indexed and
induction-inductive blocks of the section above one universe up, what they
reject included; `MumiTests/IRFamilyLower.lean` and
`MumiTests/IRTangleLower.lean` cover the same blocks at the written universe.
`MumiTests/IRTangle2.lean` and `MumiTests/IRTangle2Lower.lean` add a data
decoder the rest of the block reads: as a field's type, as the index a
constructor sits at, and as what two type-valued decoders compute with.
Others go by feature: `IRNested` and `IRNestedIndexed` (nested occurrences),
`IRProp`, `IRPropSCC`, `IRPropIndex` and `IRPropMore` (`Prop` members),
`IRUniverses` and `IRUniversesProp`, `IRParams` and `IRImplicitArgs` (binders),
`IREquations` and `IRNotation` (what a clause may say), `IRRejection` and
`IRAxiomAudit`.
The rest of the `MumiTests/IR*.lean` suite covers both modes, polymorphic universes, two
carriers with six recursive outputs, dependent type/value outputs, numerical
branching, multi-argument recursive domains, proof fields, equation-variable
renaming, dependent elimination, views, tactics, compiled upper-mode execution,
module boundaries, rejection/rollback, and transitive axiom audits.
