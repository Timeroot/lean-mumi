# lean-mumi

**Mu**ltiple-**u**niverse **m**utual **i**nductives for Lean 4.

Lean puts two restrictions on `mutual` inductive blocks that the type theory
does not force: every member must land in the same universe, and no member's
*arity* may mention a sibling. Import `Mumi` and both are lifted. There is no
new syntax and no patched toolchain — you write `mutual`, and the recursors you
get reduce in the kernel and run in compiled code.

```toml
[[require]]
name = "lean-mumi"
git = "https://github.com/Timeroot/lean-mumi"
rev = "main"
```

Built against `leanprover/lean4-nightly:nightly-2026-11-26`.

## Members in different universes

Stock Lean:

```lean
mutual
inductive A : Prop where
  | mk : B → A
inductive B : Type where
  | leaf : Nat → B
  | fromA : A → B
end
```

```
error: Invalid mutually inductive types: The resulting type of this declaration
  Type
differs from a preceding one
  Prop

Note: All inductive types declared in the same `mutual` block must belong to the same type universe
```

With `import Mumi` the same block compiles, and every member gets a recursor
over the whole family:

```lean
def bTag : B → Nat :=
  B.rec (motive_1 := fun _ => True) (motive_2 := fun _ => Nat)
    (fun _ _ => trivial) (fun n => n) (fun _ _ => 0)

example : bTag (B.leaf 7) = 7 := rfl   -- iota, in the kernel
#eval bTag (B.leaf 7)                  -- 7, in compiled code
```

`Xᵢ.rec` is stated as Lean states a `mutual` block's: a motive per member, a
minor premise per constructor, one universe for the data motives. `Xᵢ.mutualRec`
is the same recursion with a universe of its own for each data motive. A data
member is an inductive under its name (`Xᵢ._ind`, which `Xᵢ` unfolds to), so
`match`, `cases` and structural recursion on it are Lean's.

### Indices, parameters and several universes

Nothing above is special to two members or to `Prop`-and-`Type`. Universes are
derived per member, so each one sits exactly where it would if you had declared
it alone:

```lean
universe u v w

mutual
inductive Wf (α : Type u) (β : Type v) : Nat → Prop where
  | zero : Wf α β 0
  | succ (n : Nat) : Layer α β n → Wf α β (n + 1)
inductive Layer (α : Type u) (β : Type v) : Nat → Type (max u v) where
  | base : α → β → Layer α β 0
  | more (n : Nat) (h : Wf α β n) : Layer α β n → Layer α β (n + 1)
inductive Tagged (α : Type u) (β : Type v) : Type (max u v (w + 1)) where
  | mk : Type w → Layer α β 1 → Tagged α β
end

#check Layer   -- Layer.{u, v, w} (α : Type u) (β : Type v) : Nat → Type (max u v)
#check Tagged  -- Tagged.{u, v, w} (α : Type u) (β : Type v) : Type (max u v (w + 1))
```

and it still computes:

```lean
def depth {α : Type u} {β : Type v} : (n : Nat) → Layer α β n → Nat :=
  fun n t => @Layer.mutualRec α β (fun _ _ => True) (fun _ _ => Nat) (fun _ => Nat)
    trivial (fun _ _ _ => trivial)
    (fun _ _ => 0) (fun _ _ _ _ ih => ih + 1)
    (fun _ _ ih => ih) n t

example : depth 1 (Layer.more 0 .zero (.base 1 "x")) = 1 := rfl
#eval depth.{0, 0, 0} 1 (Layer.more 0 .zero (.base 1 "x"))   -- 1
```

**Elimination is not derived per member.** A `Prop` member is still
small-eliminating unless it independently qualifies for subsingleton
elimination, exactly as it would be on its own. That boundary is what makes the
translation conservative: everything the block produces is definable in vanilla
Lean, just tediously. One axiom does show up — a `Prop` member's recursor uses
`Classical.choice` when any member of the block has an infinitary field, and a
data member's recursor inherits that only if it has a field of a `Prop` member's
type. `#print axioms` will say which case you are in.

### Nested inductives

A nested inductive mentions itself under another type constructor. The kernel
handles one by specialising the nesting type to the block and checking the
enlarged block instead — so a nested inductive is a mutual block in disguise,
and it inherits the same restriction:

```lean
inductive T : Type where
  | mk1 : T
  | mkT : Nonempty T → T   -- without Mumi: "(kernel) mutually inductive types must live in the same universe"
```

`Nonempty T` is a `Prop` and `T` is a `Type`. With `Mumi` imported the
declaration goes through, and reads the way it was written:

```lean
#check @T.mkT          -- Nonempty T → T

def T.two : T := T.mkT ⟨T.mk1⟩
#print axioms T.two    -- 'T.two' does not depend on any axioms
```

Underneath, the kernel holds the field at an auxiliary *copy* of `Nonempty`
specialised to `T`, and the copy cannot be avoided: a constructor `Nonempty T →
T` of the inductive itself is precisely what the kernel refuses. What can be
arranged is that its name is never needed. A `Prop` copy is not merely
isomorphic to the original but *equal*, and maps each way between the two are
built by recursion, with no axiom. The inductive is declared as `T._ind`, and
the writer's `T.mkT` is a definition at the type written that packs its
argument into the copy. Every move across the copy is between two proofs of
one proposition, so it holds by proof irrelevance alone: `T.rec` is stated over
the originals, with a motive at `Nonempty T` and a minor premise at
`Nonempty.intro`, and so are `T.rec_1`, `casesOn` and the rest, with their
rules holding by `rfl`; `cases` and `induction` use those eliminators, so the
fields they bind are at the originals. A `match` goes through a view, an
inductive over `T` whose constructors take what the writer's do (`Mumi.View`,
`Mumi.MatchView`), so `| .mkT h =>` binds `h : Nonempty T` and nothing else, and
the code it compiles to is a case split on `T._ind`. Nothing is printed under a
name it does not have: the copy appears, under its own name, in the internal
declarations that mention it.

**Nested inductives that already work are untouched.** Denesting is the kernel's
own feature, so `Mumi/Declaration.lean` is a *catch-and-retry*: Lean elaborates
the declaration first, and only if that fails, and only if denesting it ourselves
yields something Lean could not have yielded, do we take the block over. Anything
else is rolled back and Lean's error rethrown verbatim.

Doing it in the elaborator lifts a second kernel restriction along the way, that
a nested application's parameters be closed:

```lean
inductive Ix : Nat → Type where
  | base : Ix 0
  | step : (n : Nat) → Nonempty (Ix n) → Ix (n + 1)
  -- (kernel) invalid nested inductive datatype 'Nonempty', nested inductive
  -- datatypes parameters cannot contain local variables.
```

`Ix n` mentions a constructor field, so there is no single member it could
become; we abstract the field and make it an *index* of the auxiliary member.

That is the second thing denesting can yield that Lean cannot, and it is a reason
to take a block over in its own right — the result need not be heterogeneous at
all. A plain data nesting whose parameter mentions a field works the same way:

```lean
inductive Wrap (α : Type) (n : Nat) | mk (a : α)

inductive A where
  | tip
  | mk (n : Nat) (v : List (Wrap A n))     -- same kernel refusal, same rescue

#check @A.mk    -- (n : Nat) → List (Wrap A n) → A
```

so does the same shape inside a `mutual` of data members.

Both retries recognise this shape, and the induction-inductive one is offered it
first, because that route can state the block back over the type it copied: it
is `A.mk 3 [.mk .tip]` written with list syntax, and `A.rec`'s minor premises
are `List`'s own. `A.mk` is then a `def`, and `match` and `cases` on an `A` go
through a view (see "Matching on a member").

A data copy is another matter than a `Prop` one: it is isomorphic to what it
copies, not equal, which is the most that can be true of two distinct data types.
Where the kernel will denest the occurrence itself there is no copy at all --
`N.mk : Nonempty (List N) → N` and `S.t : Tree S → S` are stated, and recursed
over, at `List N` and `Tree S`. Where it will not, the block is offered to the
induction-inductive route first, and a copy is left showing only when neither
works, as at a type that nests itself (`Rose T`, whose field is a `List (Rose
T)`) beside a `Prop` nesting. Such a copy gets `toOrig` and `ofOrig` and a
coercion each way, and keeps its own name wherever it is the type. Which copies
are settled together is read off the recursor, so a copy reached through another
copy is bridged in the same pass, and a cycle of them goes in as one mutually
recursive group. `MumiTests/Nested.lean` covers all of this.

### How it works

The block is lowered to declarations the kernel already accepts: an all-`Prop`
**shadow** of the whole block, which is a legal homogeneous mutual inductive;
then the **data members**, declared separately against that shadow, grouped into
strongly connected components of the data-only dependency graph and emitted in
topological order; then the user-facing names, constructors and recursors on
top. `Mumi/Lowering.lean`'s module docstring carries the argument — why every
data SCC is necessarily homogeneous, why the derived recursors have exactly the
elimination strength they should, and why each iota rule holds.

Each data recursor also gets a `Xᵢ.mutualRec.impl` — a `casesOn` recursion put
through Lean's own `Structural.structuralRecursion` — plus a kernel-checked
`Xᵢ.mutualRec.eq_impl` registered with `@[csimp]`: an unprovable equation is an
error at declaration time, never a miscompilation. The other eliminators that
rest on a kernel recursor, which Lean's code generator does not compile, run the
same way (`Mumi/CompileRecursors.lean`). One kind of recursor has no structural
copy, an inductive predicate's that eliminates into data; those run on an
unchecked `unsafe` companion wired in by `implemented_by`.

`Mumi` is a filter on `mutual`, not a replacement. `Lean.KeyedDeclsAttribute`
prepends, so an imported `@[command_elab]` is tried before the builtin, and
`throwUnsupportedSyntax` hands the block back with any state the override
touched rolled back. To decide, it elaborates the headers with the same-universe
check removed and runs Lean's **own, unmodified** `checkHeaders` on the result,
taking over exactly when that throws. A syntax error, a `mutual def`, an unknown
identifier, a genuine universe error inside one member — all answer "not ours",
and Lean elaborates the block and reports it in its own words;
`MumiTests/NonInterference.lean` pins that down to the byte. Reaching Lean's
`private` elaboration functions from downstream is done with
`import all Lean.Elab.MutualInductive`: five sit on the path from `mutual` to
the kernel and two of them enforce the restriction being lifted, so those five
are reproduced in `Mumi/Elab.lean` with the check dropped.

## Induction-induction through `Prop`

A block is *induction-inductive* when one member's arity mentions another. This
is a different obstruction: the block does not elaborate at all, because Lean
elaborates every arity before any member is in scope. Collapsing the block to
one universe would not help.

```lean
mutual
inductive Ctx : Type where
  | nil : Ctx
  | snoc : (Γ : Ctx) → (x : String) → Fresh x Γ → Ctx   -- unknown identifier 'Fresh'
inductive Fresh : String → Ctx → Prop where             -- unknown identifier 'Ctx'
  | nil : (x : String) → Fresh x .nil
  | snoc : (x y : String) → (Γ : Ctx) → (h : Fresh y Γ) → x ≠ y → Fresh x Γ →
    Fresh x (.snoc Γ y h)
end
```

`Mumi` takes such a block when it is **narrow** — every field of a data
constructor whose type mentions a `Prop` member is itself a proof. Every member
then gets a recursor stated over the block as written, and
they are all the *same* recursion: one `Sort u` motive per data member, and one
`Prop` motive per predicate, each taking the value the data motive produced at
the index it is about. That last argument is the point — it is what lets a proof
by `Fresh.rec` say something about a function defined by `Ctx.rec`.

```lean
def Ctx.names : Ctx → List String :=
  Ctx.rec (motive_1 := fun _ => List String) (motive_2 := fun x _ ns _ => x ∉ ns)
    [] (fun _ x _ ih _ => x :: ih)
    (fun _ => by simp)
    (fun _ _ _ _ hne _ _ _ ih => by simp only [List.mem_cons, not_or]; exact ⟨hne, ih⟩)

theorem Fresh.not_mem {x : String} {Γ : Ctx} (h : Fresh x Γ) : x ∉ Γ.names :=
  Fresh.rec (motive_1 := fun _ => List String) (motive_2 := fun x _ ns _ => x ∉ ns)
    [] (fun _ x _ ih _ => x :: ih)
    (fun _ => by simp)
    (fun _ _ _ _ hne _ _ _ ih => by simp only [List.mem_cons, not_or]; exact ⟨hne, ih⟩)
    h
```

The dependency need not run through a proof. A *data* member's arity may mention
the block as well, which is the shape every dependent type theory is written in:

```lean
mutual
inductive Ctx : Type where
  | nil  : Ctx
  | snoc : (Γ : Ctx) → Ty Γ → Ctx
inductive Ty : Ctx → Type where
  | base : (Γ : Ctx) → Ty Γ
  | pi   : (Γ : Ctx) → (A : Ty Γ) → Ty (Ctx.snoc Γ A) → Ty Γ
inductive Tm : (Γ : Ctx) → Ty Γ → Type where
  | var : (Γ : Ctx) → (A : Ty Γ) → Tm (Ctx.snoc Γ A) (Ty.base (Ctx.snoc Γ A))
  | lam : (Γ : Ctx) → (A : Ty Γ) → (B : Ty (Ctx.snoc Γ A)) →
      Tm (Ctx.snoc Γ A) B → Tm Γ (Ty.pi Γ A B)
end

#check @Tm.rec
-- … → ((Γ : Ctx) → (A : Ty Γ) → motive_1 Γ → motive_2 Γ A →
--        motive_3 (Γ.snoc A) (Ty.base (Γ.snoc A)) (Tm.var Γ A)) → …
```

An index like `Ty`'s is *deleted*: the pre-world has no `Ctx` to state a `Ty` at,
so `Ty._pre` carries no index and the well-formedness puts a `Ctx._pre` back. A
constructor either gives a deleted index as a field of its own or **builds** it —
`Tm.var` builds both of its, the second out of the first — and the alternative is
handed the index the recursion arrived at rather than the constructor's reading
of it, with the equation the well-formedness carries to get from the one to the
other. What comes out is the alternative the block was written with, and terms
compute.

Motives and minor premises are named as they are for a Lean `mutual` —
`motive_1 … motive_n` in block order (just `motive` when a recursor has one),
minors after their constructors with repeats numbered — so `induction Γ using
Ctx.rec with | nil | snoc … | nil_1 | snoc_1` reads the way it would for a real
inductive.

That recursor asks for every motive in the block, and a goal about one member
determines only its own, so it is `using`-only — as a Lean `mutual` block's
recursors are. So each member also gets a recursor with the others' motives
discharged and one motive left:

```lean
#check @Ctx.recD    -- {motive : Ctx → Sort u_1} → …, every `Prop` motive at `True`
#check @Fresh.recP  -- {motive : … → Prop} → …, every data motive at `Unit`

example (Γ : Ctx) : True := by induction Γ with | nil => trivial | snoc Γ x h ih => trivial
```

Discharging a motive of the *other* kind costs nothing a proof of that shape
could have used: `True` is what a goal with no predicate motive was going to
prove at each proposition anyway, and `Unit` is what a proof about a predicate
was going to compute at each data member. Discharging one of the same kind —
two data members, or two propositions — does cost the hypotheses at the member
that went, and is done anyway: a member here is a `def`, so a bare `induction`
that finds no eliminator does not stop the way mainline stops a `mutual`, it
unfolds the member and splits on the wrapper it is encoded as. `X.recD` keeps the full `Sort u`
elimination; `X.recP` lands in `Prop`, as the block-wide recursion does. Both
are registered as the `induction` tactic's default eliminator for their member,
so a bare `induction Γ` and a bare `induction h` work, and the corresponding
`X.casesD` and `X.casesP` do the same for `cases`. `MumiTests/SoloRec.lean`
pins which blocks get what.

Every recursor is `@[elab_as_elim]`, which Lean gives its own recursors for free
and a `def` has to be told, so an application generalises its motive over the
major premise rather than taking whatever the expected type unifies with. The
block-wide recursor is the exception at a predicate: `Fresh.rec` is for term
mode, because `induction … using` reads an eliminator's targets only up to the
first motive argument that is not a local variable, and for a predicate motive
that is the data value the proposition stands at. `Fresh.recP`, which has no
data motive left to take one, is the one the tactic drives.

A `Prop` member may be indexed by no data member or by several, and a
constructor's index may *pin* a field rather than name it: `Rel : L → L → Prop`
displays both values, `motive_2 : (a : L) → motive_1 a → (b : L) → motive_1 b →
Rel a b → Prop`, and `Short.one (a h) : Short (.cons a .nil h)` reads the tail's
value off the minor premise at `.nil`. Where no one data member's recursion can
carry the proofs along, the recursion over the whole block is assembled from the
data's and the proofs' own (`Mumi/Displayed.lean`). `set_option trace.Mumi true`
reports which recursor a block got, and which ones took `@[elab_as_elim]`.

Any number of members of either kind are allowed, with parameters, universe
parameters, indices on either kind, infinitary recursive fields, and members
named under one another. A data member may be indexed by one of the propositions
— `Tm : (Γ : Ctx) → Ok Γ → Type` — and the index is deleted like any other and
handed back to the well-formedness, where being a proof only means the predicate
never looks at it: `Tm Γ h` and `Tm Γ h'` are then the same type by `rfl`, as
they are of a real inductive family. A constructor may build such an index
(`Tm.top : Tm .nil .nil`). A nested application in a `Prop` member's arity
(`Ok : List C → Prop`) or an equation between members (`(h : a = b)`) is a
nesting, denested along with the rest. What erasure cannot reach is rejected with
an explanation rather than lowered wrongly: a field that *binds* a member
(`(f : C → C)`, `(f : C → Nat)`), a data member's index that is a function
into the block, and a proof field at a nested term built from the constructor's
other fields (`(p : Ok [c])`, where `(l : List C) (p : Ok l)` is fine). We only
claim a block whose headers Lean has *already* failed to elaborate and one of whose arities
names a sibling; `MumiTests/IndInd.lean` pins all of it.

### Matching on a member

A data member is a `def` over a wrapper (`Ctx._sub`, a pre-term with the proof
that it is well formed), and the equation compiler reduces a
discriminant's type until it reaches an inductive, so left to itself it reaches
the wrapper and offers its `mk`. Each data member is therefore given a *view*
— a real inductive over the member itself, with one constructor per the
member's own — and `match` is rewritten to go through it. Neither name has to
be written:

```lean
def len (c : Ctx) : Nat :=
  match c with
  | .nil      => 0
  | .snoc Γ _ => len Γ + 1

#eval len (.snoc (.snoc .nil .nil) (.snoc .nil .nil))   -- 2

#print Ctx.View
-- inductive Ctx.View : Ctx → Type
--   | nil  : Ctx.nil.View
--   | snoc (Γ : Ctx) (h : Ok Γ) : (Γ.snoc h).View
#check @Ctx.view    -- (x : Ctx) → x.View
```

`Ctx.view` is `Ctx.casesD` at the view's own motive, so it is one step and it
computes. The rewrite is a `@[term_elab]` that reads `match c with | p => e` as
`match c, c.view with | _, p => e`: the member stays a discriminant and stays
first, so it is generalised before the view is looked at and the view's index
refines it, and each alternative sees `c` as the constructor it matched. A
`match` whose alternatives name no constructor of a member with a view is
handed straight back to Lean, so nothing else about `match` changes.

`def`s by equations, `fun` with alternatives, `match h : c with`, several
discriminants at once, a member beside an ordinary type, `match` in tactic
position and a motive that mentions the discriminant all read as they would of
a real inductive.

The `match` of a `do` block is a `do` element rather than a term and has an
elaborator of its own, so it gets a second override on the same plan. The
rewritten `match` goes back to that elaborator rather than to a term one, which
is what keeps `return`, `break`, `continue` and mutable variables working
inside an alternative; `if let` and `let p := c | alt` reach it by expanding to
one.

A view is not a subterm of what it presents, so what a recursion goes by is the
member underneath. The wrapper the member unfolds to is given the same four
declarations Lean's own construction makes — `below`, `brecOn`, `brecOn.go` and
`brecOn.eq` — built out of the block's recursors rather than out of the
wrapper's, which is a one-constructor pair and knows nothing about anything
smaller. So the recursion is structural and its equations hold by `rfl`. An
indexed member is covered as well, the table being built over the recursor for
the pre-block: an index the pre-type deleted is a parameter of the wrapper and is
simply held fixed there, and one it kept is bound by that recursor, so the motive
quantifies over everything downstream that mentions it — the wrapper, the
caller's own motive, its step, and any deleted index whose type names it — and
puts them back at the caller's where the table is applied. What is not covered is
a recursive call at a *different* index, since a table whose motive is about one
wrapper has no column for a row about another. That case is
still well-founded: the block emits the `X._sizeOf_inst` and the
`@[simp] X.c.sizeOf_spec` lemmas the termination goals need, so a definition
that plainly decreases goes through unaided, at the price of equations that
hold by `simp` rather than by `rfl`.

One thing a view cannot present, and says so. A proof index forces the indices
before it to be the view's *parameters* rather than its fields — a parameter
cannot depend on an index — which drops the constructor fields that pinned them,
exactly as Lean's own `cases` drops them. The rewrite hides that much: those
fields are still written, and one given a name is bound on the right-hand side to
what the discriminant's type says it is. What it cannot do is let a pattern
*constrain* one, or take the proof index as a discriminant of its own: bind it
before the colon, `def f (Γ : Ctx) (h : Ok Γ) : Tm Γ h → Nat`. A pattern inside
another is compiled into a `match` on the view beneath, and a missing alternative
is reported by the member's constructor. `MumiTests/Match.lean` pins all of it.

### A nested type that denests to one

Nobody writes an induction-inductive block by accident, but Lean will build one
for you. Denesting specialises the nesting type constructor to the block, and if
that type is a family indexed by another type being specialised, the enlarged
block is induction-inductive. A tree that is well-formed by construction and
stores itself is the smallest interesting case:

```lean
inductive Tree (α : Type u) where
  | empty
  | node (key : Nat) (value : α) (l r : Tree α)
inductive Tree.WFWith (α : Type u) : Tree α → List Nat → Prop where ...
inductive Tree.WF (α : Type u) : Tree α → Prop where
  | intro (l : List Nat) (t : Tree α) (h : Tree.WFWith α t l) : Tree.WF α t
inductive WFTree (α : Type u) : Type u where
  | mk (x : Tree α) (h : x.WF)

inductive RecWFTree where
  | mk (x : WFTree RecWFTree)
```

Copying `WFTree` at `RecWFTree` drags in `Tree`, and copying `Tree` drags in
`Tree.WF` and `Tree.WFWith`, whose arities are indexed by the copy of `Tree`:
five members, and exactly the narrow class above. Here the copies are only
*isomorphic* to the originals — the `propext` route does not apply, and
`WFTree RecWFTree` cannot even be written until `RecWFTree` exists — but the
isomorphism is definable, so everything anyone reads is stated over the
originals anyway:

```lean
#check @RecWFTree.mk    -- WFTree RecWFTree → RecWFTree
#check @RecWFTree.rec
-- {motive_1 : RecWFTree → Sort u_1} → {motive_2 : WFTree RecWFTree → Sort u_1} →
--   {motive_3 : Tree RecWFTree → Sort u_1} →
--     {motive_4 : (a : Tree RecWFTree) → motive_3 a → Tree.WF RecWFTree a → Prop} →
--       {motive_5 : (a : Tree RecWFTree) → motive_3 a → (l : List Nat) →
--                     Tree.WFWith RecWFTree a l → Prop} →
--         ((x : WFTree RecWFTree) → motive_2 x → motive_1 (RecWFTree.mk x)) → … →
--           (t : RecWFTree) → motive_1 t
```

Five members, five motives, seven minors — the same single recursor the block
would get if it had been written out by hand, and none of it mentions a copy.
The predicate motives are the reason to want it. Without them, the minor for
`WFTree.mk (x : Tree α) (h : x.WF)` is handed a proof that the tree it was
*given* is well-formed and asked for a value at the tree the recursion *built*,
and nothing bridges the two: a map defined by recursion over `RecWFTree` gets
stuck at exactly that step. With them, `motive_4` says the rebuilt tree is
well-formed, the `WFWith` minors maintain it, and an isomorphism between two
copies of this block is definable from the user-side constants alone — no
`sorry`, no appeal to the underlying subtype, and no axioms.

`RecWFTree._nested_mk` and `._nested_rec` are the kernel-facing forms; the plain
names are built from them out of `X.ofOrig`, `X.toOrig` and the round-trip
equation `X.ofOrig_toOrig`. The plain `.rec` is always free to take, because
every member of a lowered block is a `def` and Lean generates no recursor of its
own for it. The bridge is all or nothing: if any step fails — a group of copies
mixing data and `Prop` has no shape to compile in, one being a function and the
other a theorem — the environment is rolled back and the plain names are the raw
declarations again, which `set_option trace.Mumi.indind true` will say.

Copies that need each other are found and built together rather than in
sequence: `Rose α`, whose own field is a `List (Rose α)`, and the two members of
a `mutual` family, since specialising one of those calls for specialising all of
them. Each copy in such a group is given a real motive when the others are
built, so a sibling arrives as an induction hypothesis instead of as a call to a
declaration that does not exist yet.

Only the type the writer declared gets its own name for the whole-block
recursor. The other members of a denested block are types that already existed,
and their `.rec` is Lean's own; the recursion over the enlarged block is reached
through the writer's.

`MumiTests/NestedIndInd.lean` pins the motivating block, along with parameters
and indices carried into the copies, a nesting type that nests again
(`Rose`, into `List (Rose _)`), one that is a member of a `mutual` family, and
one applied to a field of the constructor it sits in, which copies a whole
family at once and indexes it by that field.
Two sweeps follow it. `MumiTests/GrandRec.lean` varies the block: abstract
universes and two parameters, two predicates over one data member, infinitary
fields in both the data and the `Prop` member, two unrelated nesting families in
one constructor, and a `mutual` family of two `Prop`s where the copy of the
member nobody wrote still gets a motive.
`MumiTests/Shapes.lean` varies the path from the writer's constructor down to
the recursive occurrence, holding one family fixed: through a second copy of
that family (`WFTree (WFTree R)`, which copies it twice over and gives seven
motives), through a `List`, twice in one constructor, at an indexed member,
through a function field, from a writer with its own parameter at an
abstract universe, and from an indexed writer that passes its own index into the
nesting (`mk (n : Nat) (x : WFTree (R n)) : R n`). It also varies how the bundle of a value and its proof is
spelled — an `inductive`, a `structure`, or just `{ t : Tree R // t.WF }`, which
needs no new declaration at all and gives the same four-motive recursor — and
puts an ordinary nesting beside the induction-inductive one (`mk (x : WFTree R)
(l : List R)`), a container inside the family's parameter (`WFTree (Option R)`),
and a second writer nested at a first (`WFTree (Ra × Rb)`, where only `Rb` is
being defined and only `Rb` gets an induction hypothesis). Both sweeps also hold
the shapes that do not come out whole.

### How it works

Erase the proof fields and declare what is left; put back what erasure forgot
with a *function*, not an inductive; take the subtype.

```lean
inductive Ctx._pre : Type where
  | nil  : Ctx._pre
  | snoc : Ctx._pre → String → Ctx._pre

inductive Fresh._pre : String → Ctx._pre → Prop where ...

def Ctx._wf : Ctx._pre → Prop :=
  Ctx._pre.rec (motive := fun _ => Prop) True (fun Γ x ih => ih ∧ Fresh._pre x Γ)

def Ctx := { Γ : Ctx._pre // Ctx._wf Γ }
def Fresh (x : String) (Γ : Ctx) : Prop := Fresh._pre x Γ.val
```

(The subtype is a structure of the block's own, `Ctx._sub`.) `_wf` being a function is what makes this cheap: `Ctx._wf (.snoc Γ x)` *is*
`Ctx._wf Γ ∧ Fresh._pre x Γ`, definitionally, so "inversion" is `And.left` and
`And.right` and no inversion lemmas have to be generated — one conjunct per
recursive field, one per erased proof.

The recursion is structural on the pre-type with the well-formedness proof
threaded through, so it is computable for the same reason the heterogeneous
recursors are. The iota rules hold by `rfl`, resting on the same two things as
the lowering above: proof irrelevance, which collapses the `_wf` proofs, and
definitional eta for structures, which gives `⟨Γ.val, Γ.property⟩ ≡ Γ`.

What that recursion computes is a *bundle*: at each data pre-value, the value of
the data motive, paired with a proof of the predicate motive for every proof of
every `Prop` member standing at that value. One `PSigma`, so all of it lands in
one universe, and one recursion, so the two halves see each other — that is why
a minor premise for a data constructor may use the induction hypotheses of the
proofs it carries, and why a predicate's minor premise gets to talk about the
value the data motive produced. `Ctx.rec` is the bundle's first projection and
`Fresh.rec` the matching conjunct of its second, so the cross-member iota rule
above is `rfl` too.

Where the block falls back to split recursors, the `Prop` half needs none of
that machinery, because `Fresh` *is* `Fresh._pre` at the `.val`s of its indices —
the only thing wrong with `Fresh._pre.rec` is the world its motive and minor
premises are stated in. So it is run at the transported motive
`fun Γ₀ h => ∀ w, C ⟨Γ₀, w⟩ h`, a statement about *every* way of making `Γ₀`
well-formed, and the result applied to the major premise's own indices, where
`⟨Γ.val, Γ.property⟩ ≡ Γ` closes it. A minor handed a data field in the
pre-world puts it back at its subtype using a proof read off the conclusion's
`_wf`, which contains the well-formedness of everything the constructor was
built from.

## Turning it off

```lean
set_option mumi.enabled false
```

Stock behaviour returns immediately, including the stock error message.

## Blocks that separate

A block whose members have no cyclic dependency is a sequence of ordinary
declarations, and is handed back to Lean one member at a time. Each member is
then a genuine `inductive`, with everything Lean gives one, and the members'
recursors are joined: `X.rec` is still the recursion over the whole block.

```lean
set_option mumi.separate false
```

keeps such a block on the encoding instead. A block whose members really are
simultaneous is unaffected either way.

## Other options

| Option | Default | |
| --- | --- | --- |
| `mumi.mahlo` | `false` | Induction–recursion at the universe written, on `IR.mahlo` ([guide](Mumi/IR/README.md)) |
| `mumi.roundTripRules` | `true` | State the rules a nested copy keeps from holding by `rfl` as `@[simp]` lemmas |
| `mumi.provenRecursors` | `true` | Compile a kernel recursor by a copy proven equal to it; off, by an unchecked one |
| `mumi.ir.equations` | `true` | State an induction–recursion's equations when `mumi.mahlo` is on |
| `mumi.ir.debug` | `false` | Keep what a failed induction–recursion managed to declare |

`trace.Mumi`, `trace.Mumi.indind`, `trace.Mumi.view`, `trace.Mumi.ir`,
`trace.Mumi.compile` and `trace.Mumi.rescue` say what was tried and why it was
not used.

## Limitations

* A member's universe has to be decidably `Prop`-or-not, so `inductive X : Sort u`
  and `Sort (imax u v)` are rejected — as they are by Lean itself. `imax` inside
  a *field* is fine.
* Two data members that hold each other are in one component and must share a
  universe. Universes may differ only across components.
* For a heterogeneous block, universe parameters have to be declared with
  `universe` up front: with auto-bound implicits each member gets its own
  parameter list, and `mutual` rejects the block before we see it. (An
  induction-inductive block elaborates its own headers, so `Type u` works
  undeclared there.)
* Structures, classes and coinductive members are not lowered; a `mutual` block
  containing one is left to Lean.
* A *data* copy that neither the kernel's denesting nor the induction-inductive
  route hides -- at a type that nests itself, as `Rose T` with a `List (Rose T)`
  inside, beside a `Prop` nesting -- keeps its own name in signatures, goals and
  error messages; `toOrig`, `ofOrig` and a coercion each way cross between it and
  what it copies. A function that recurses into such a nesting has to take the
  copy: the coercion from the original is a function, so an argument of the
  original type is a subterm of nothing. `set_option trace.Mumi true` names the
  copies that could not be bridged and why.
* A `Prop` nesting under a function field keeps its copy in the constructor's
  type: `m (f : Nat → Nonempty Z)` is at `Nat → Z.nested_Nonempty_1`.
* A `Prop` nesting beside a member of a `mutual` family of *data* types, `m (r :
  R X) (h : Nonempty X)` with `R` mutual with another type, is not rescued.
* An induction-inductive block must be *narrow*. A data member's index may
  mention the block, and the erasure deletes such an index outright, so it has
  to be a member's own type applied to arguments — `(f : Nat → Ctx)` is not one,
  and neither is a proof of one of the block's propositions, since erasure keeps
  a proposition's proofs nowhere. What is left of the deleted index's type may
  name the indices that *stayed* but not the ones that went, because the deleted
  indices are handed round as an array and an array has nowhere for one entry to
  have bound another: `Ctx : Nat → Type` beside `Ty : (n : Nat) → Ctx n → Type`
  is fine, the deleted `Ctx n` reading `Ctx._pre n` and `n` being an index that
  stayed. An index that stays may not mention one that goes. No data member may
  sit at a bare `Sort u`.
  Its data members need not share a universe: they become one erased pre-block,
  and that pre-block is emitted through the lowering rather than straight to the
  kernel, so the two passes compose — erasure removes the arity dependency, and
  the lowering removes the universe difference in what is left. The rules
  underneath survive: data members that recurse into *one another* still have to
  agree, since an edge puts one universe at or below the other and a cycle makes
  them equal, and a field still has to fit inside the member it belongs to.
* Its constructors are `def`s, so `match` works through the view above rather
  than on the member itself, and a pattern may not constrain a field the view
  carries as a parameter. A constructor written inside another pattern is fine:
  the alternatives are compiled one column at a time into `match`es on views
  (and on ordinary inductives above them), first fit first, and what each
  alternative sees, what is reported missing and what is redundant read as
  for Lean's own `match`. The names an `inductive` answers to are there
  anyway: `X.casesOn` and `X.recOn` permute the telescope of `X.casesD` and
  `X.rec` the way `mkRecOn` permutes a recursor's, and `X.noConfusionType`,
  `X.noConfusion` and `X.ctorIdx` restate the view's — the view being a real
  inductive, those are Lean's own. Each is stated about the member, and each
  reduces wherever the block's own iota rules reduce, so a nested constructor
  leaves `X.noConfusionType` stuck exactly where it leaves `match` stuck. The
  two eliminators are reducible definitions rather than tagged auxiliary
  recursors, since the code generator reads a tagged `X.casesOn` as a case
  split over constructors that a `def` does not have; untagged, they compile,
  and `induction ... using X.casesOn` still names the cases that were written. A
  `Prop` member has no view and needs none, and gets the two eliminators as
  well, its `casesOn` off the one that eliminates into `Prop`.
  Constructors also get `X.c.inj` and a
  `@[simp] X.c.injEq`, stated exactly
  as the ones a real inductive's constructors get — the field an index pins is
  shared rather than compared, a proof field is left out, a dependent field is
  compared with `HEq` — so `simp` takes a constructor equation apart the way it
  would anywhere else. A field at a *denested copy* works too: the equation
  reduces to that copy's `ofOrig` of either side, and the bridge proves each
  copy an `X.ofOrig_inj` out of the round trip taken from the original, which
  reads it back. Two *different* constructors
  are told apart by a simproc instead of a theorem — a lemma per pair would be
  quadratically many declarations, and the one simproc pushes the equation
  through the wrapper's `val` and asks the erased pre-block's own `noConfusion` —
  so `Ctx.nil ≠ Ctx.snoc Γ A` and the rest of that family go by `simp` as well, at
  a denested copy included. `injection`, `injections`, `contradiction`, `cases`,
  `rcases` and `obtain` work on a constructor equation too (`Mumi/CtorTactics.lean`),
  and so do `cases` and `match` on a term whose index is one of these constructors.
  `induction` and `cases` on a member work,
  on the `X.recD`/`X.recP` and
  `X.casesD`/`X.casesP` registered as their defaults; where the block had to
  discharge a motive of the same kind to get one — two data members, or two
  propositions — the hypotheses at the member that went are gone with it, and
  `induction Γ using Ctx.rec` with the motives the goal does not fix is still
  the strong reading. `cases` on a proof of one of the block's propositions at a
  constructor, `h : Ok (.ext c p)`, can fail to solve the index. The block-wide
  recursor does not drive `induction … using`
  at a *predicate* — `getElimInfo` reads targets only up to the first motive
  argument that is not a local, and the data value is not one — so use that one
  in term mode, or wrap it in a lemma whose motive takes only the indices.
* `deriving` on an induction-inductive block reaches its members only through
  the wrapper a data member is. The class is derived for the
  pre-type, where the constructors are, and lifted; `DecidableEq` and `Repr`
  come across that way, `Repr` printing the pre-term, constructor names and all.
  It is the clause on the block that does this, not a later
  `deriving instance C for X`, which goes the way anything else that reduces a
  member's type goes and finds the wrapper.
  A class with nothing to lift, `Inhabited` among them, says so and leaves the
  block standing. For a block that was rescued rather than written as a
  `mutual`, the clause helps pick the route: a class this path can answer keeps
  the field as it was written, and one it cannot sends the block to lowering,
  which can.
* One recursor serves the whole block, so every use supplies every motive, and
  two recursions that differ in the motives they were given are not defeq. A
  `Prop` member covered by it eliminates only into `Prop`, even a subsingleton
  one that could have had large elimination under the split.
* A `Prop` constructor with a data field its *conclusion* never mentions —
  `Pair.cons (t u : C) (p : Pair t) (hu : Pair u) : Pair (.ext t p)`, where `u` goes
  nowhere — cannot have that field put back at its wrapper from the conclusion. If
  nothing else mentions it either, any element will do. Otherwise the block is read
  again through the induction–recursion encoding (`Mumi/IR/Family.lean`, at the
  universe written and with no axiom), whose proofs carry the field's
  well-formedness, and gets its one recursion that way.
* Two `Prop` members each in the other's arity are out of scope, and that is all
  that is left of the restriction. No member of a mutual inductive may appear in
  another's arity, but nothing says the propositions have to be *one* mutual
  inductive: nothing is defined by recursion across the whole of them, so they
  are declared in layers, and one indexed by an earlier one names its pre-type
  as freely as it names the data. A genuine cycle admits no such order.
* A copy's parameters are fixed before its constructors are known, so a nesting
  applied to something that mentions a field of the constructor it appears in
  cannot be copied at one parameter. Both routes abstract the field out and make
  it an *index* of the copy instead, so one copy stands for the whole family:
  `mk (n : Nat) (x : WFTree (R n)) : R n` gets a copy
  `R.nested_WFTree_1 : Nat → Type`, and the recursor's motive for it is over
  `WFTree (R n)` with the `n` in front. A
  field whose own type is of the block goes through as well: `mk (b : Box R)
  (h : Never b)` and `mk (a b : Z) (h : a = b)` denest to an induction-induction,
  the copy indexed by the member.
* The head of a nesting has to be an inductive, so `Quot` at one is out and
  stays out: there is nothing to specialise to the block.
* In a denested block only the writer's own type carries the whole-block
  recursor; the other members are pre-existing types whose `.rec` is Lean's.
  The recursion at each nested target is `X.rec_k`, numbered as Lean numbers a
  nested inductive's: every type one constructor nests, then what those nest.
* A field at a denested copy is stored as the copy and read back through
  `toOrig (ofOrig x)`, which is `x` only by induction, so the recursors' and
  `casesOn`'s rules at such a constructor do not hold by `rfl`.  Each is stated
  instead as a `@[simp]` lemma under the name the rule would have, `X.rec_c`,
  `X.rec_k_c` or `X.casesOn_c`, which `simp` and `rw` use as Lean's own
  definitional rules would be used; `set_option mumi.roundTripRules false`
  skips them.
* The recursors add no axiom but in two cases: `Classical.choice` as said under
  "Members in different universes", and `Quot.sound` for a nesting under a
  function field (`Nat → List T`), because the round trip between a copy and its
  original is the identity only up to `funext`. A *function* on an indexed member
  with a recursive call at another index is well-founded, and costs the `propext`
  and `Quot.sound` that well-founded recursion does.
* A nested inductive whose denesting is induction-inductive is rescued from a
  standalone `inductive` and from a `mutual` block of data members alike, the
  nesting type may itself be a member of a mutual family, and the nesting's
  parameters may mention a field of the constructor they sit in. A `Prop` member
  with *no constructors* is asked for its parameters with no constructors to
  read them off, so Lean promotes the index it was written with to one;
  denesting specialises only as far as the block reaches, which leaves the
  promotion an index of the copy again and gets the writer the block they wrote.
  A declaration we decline reports *Lean's* error and drops ours, which is right
  for a block that was never ours and unhelpful for one that was:
  `set_option trace.Mumi.rescue true` keeps every retry's reason.
* Importing this library changes the formatting of a few kernel error messages
  (some gain a `(kernel)` prefix). This affects declarations the library never
  touches, and `set_option mumi.enabled false` does not suppress it.

## Testing against a specification

Most blocks in `MumiTests/` are tested by specification: `mumi_spec` before a
`mutual` (or an `inductive`) elaborates it, then computes from the block as
written what Lean's own rules say it should declare, and checks every
declaration against that
([MumiTests/Spec/Harness.lean](MumiTests/Spec/Harness.lean)).  For a block Lean
takes, that is what Lean does; for one it refuses, what Lean would do were the
restriction lifted:

- the type formers and constructors, binder for binder;
- one recursion over the whole block, as a `mutual` has: a motive per data
  member, per nested occurrence (abstracted over the fields it names, as
  `fun Γ => List (Ty Γ)`), and per `Prop` member, whose motive is *displayed* --
  it takes the value the data recursion produced at each of its indices of data
  type -- and minor premises named by their constructors with a hypothesis
  `f_ih` at every field of the block, proofs included;
- `X.recOn`, `X.casesOn`, `X.c.inj` and `X.c.injEq` as Lean derives them;
- `X.c.sizeOf_spec` and `X.ctorIdx`, and the tactics on an equation between
  constructors (`contradiction`, `injection`, `cases`, `rcases`, `simp`, …);
- `cases` on every member, and `induction` on a lone one; `match` on every member
  as a term, a tactic and a `fun`, and at an index that is a constructor;
- a recursive definition by `match` on every data member has an equation at each
  constructor, which `rw` and `simp` use;
- each rule -- a recursor's and a `casesOn`'s at each constructor, a decoder's at
  each clause -- by `rfl` in the kernel;
- computing: `casesOn`, `rec` and `recOn` run on a value of each constructor, the
  kernel reduces them to the same, and the compiled code is proven theirs;
- no axiom anywhere but `propext` in an `injEq`, and `IR.mahlo` and `Quot.sound`
  under `mumi.mahlo`.

Binder names, binder annotations and universes have to agree exactly, and no
internal name may show where a reader would see it.  What a frontend does not
yet do is marked at the block: `(xfail := [rec, injEq, …])` the kinds of claim
it fails, `(simp := [X.rec_c])` a rule that holds only by `simp`,
`(unproven := [d_c])` one that holds neither way -- and a marked kind that
starts to hold is reported, so the marks are a list of what to work on next
(`set_option mumi.spec.showXFail true` shows the failures behind them).

A recursor that cannot be stated in full -- a proof field whose index the
recursion cannot follow, as `Ok (Γs.headD .nil)` -- is a *gap*: the block is to
be rejected.  `mumi_spec (rejects)` pins a rejection.  The computing claims
run the eliminators on a value of each constructor the harness finds; where it
finds none, `(inhabited := [t, …])` gives it values to use instead.

`MumiTests/Grid.lean` is written by `scripts/grid.py`: blocks in which every two of the
features it lists (mode, index, nesting, proposition, equation, parameter, binders, a
second carrier mutual or a universe up, a field at a decoder's value, `deriving`) are
together at least once, each marked with what it fails. `python scripts/grid.py 3 OUT`
writes every three.

What a test file states beside a `mumi_spec` is what the specification leaves
out: values computed and run, functions defined through the recursors, the
extra eliminators (`mutualRec`, `recD`, views), tactics, rejections.
`MumiTests/IRUpper.lean` and `MumiTests/IRLower.lean` are written out by hand,
as a reader's first stop.

## Status

This started as an in-tree Lean elaborator under a separate
`mutual_multiuniverse` command, and there is an open draft PR to put similar
functionality into core Lean:
[leanprover/lean4#14945](https://github.com/leanprover/lean4/pull/14945). This
library is the downstream version of it, and needs no patched toolchain. If you
want this in Lean proper, saying so upstream is the thing that would help.

## Experimental induction–recursion (`mahlo-ir` branch)

`import Mumi` now also handles a bounded fragment of mixed `mutual` blocks
containing inductive carriers and their recursive decoders. Stock Lean gets the
first attempt. Several carriers and several dependent recursive outputs are
supported, with constructors, `.rec`, `.recOn`, `.cases`, `.casesOn`, simp
equations, injectivity, `match`, and induction/cases tactic integration generated
automatically.
Shared parameters follow Lean's convention: explicit on the carriers,
implicit on their constructors and eliminators, as written on a decoder.

- `set_option mumi.mahlo false` (the default): an axiom-free graph construction
  puts carriers one universe above their written `Type u`; it reduces and runs
  as ordinary Lean code.
- `set_option mumi.mahlo true`: carriers stay in the written `Type u`, using
  the single axiom `IR.mahlo.{u} : IR.Reflection.{u,u+1}` (and `Quot.sound`, through
  `funext`). Equations at general constructors are `rfl`, and recursors and decoders
  reduce on closed values. What is defined through the recursors compiles and runs;
  the axiom is never executed.

In both modes the carriers may also be *indexed* -- by other carriers of the
block, and by types the decoders compute, with constructors nested inside
constructors in the index terms -- so induction-induction and
induction-recursion go in one `mutual`; `MumiTests/IRTangle.lean` and
`MumiTests/IRTangleLower.lean` are one strongly connected block of all of it,
and everything it produces is `rfl` in either mode (at the written universe,
checked by the kernel directly).  A `Prop` member may sit in the block too,
mentioned by the carriers, and one universe up it may run a dependency between
universes -- `A : Type 1` takes a proof of `P x`, `P` takes a `B : Type 3`,
`B` takes an `A` -- with every recursor and every iota rule as before, in
both modes (`MumiTests/IRUniversesProp.lean`): at the written universe each
carrier stays where it was written, on one stage engine per universe.

The recursor of a block with a `Prop` member is the block's one recursion, as a
`mutual` Lean accepted would have it: a motive per member, the `Prop` ones
*displayed* (after each index of data type, the value the recursion computed
there), and a hypothesis at every field, the proofs included. The encoding has
two recursions, one over the data and one over the proofs into `Prop`;
`Mumi/Displayed.lean` builds the joint one out of them, with no axiom, and its
rules hold by `rfl` wherever the data's own do. The same goes for carriers at
several universes, which the encoding declares a component at a time, each with
a recursion of its own (`MumiTests/IRUniverses.lean`). A `Prop` constructor taking
a datum its conclusion does not name (`Ok.yes (t : T)`) goes through an induction
over the data and the proofs at once. A carrier may occur nested (`List U`, `Vec U
n`, under binders, beside a `Prop` member, beside a carrier at another universe), with
decoders over the nesting and the recursors stated over the original type
(`MumiTests/IRNestedApart.lean`).

See [the frontend guide](Mumi/IR/README.md) for syntax, generated APIs, the exact
supported fragment, and the reflection assumption. This is not an unrestricted
Lean IR elaborator.

## License

Apache 2.0, matching Lean. `Mumi/Elab.lean` contains code adapted from
leanprover/lean4; see the header there.
