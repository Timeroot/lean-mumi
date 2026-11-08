import MumiTests.Spec.Harness

/-!
# Induction-induction and induction-recursion in one block

The `Family` path of the IR frontend: carriers indexed by other carriers and by
decoder values, decoders over indexed carriers, and the equations each of them
comes with.  Everything here is one universe up, and every equation is `rfl`:
`mumi_spec` checks each block's declarations and rules against what Lean's own
rules say they should be; what follows each block is what that leaves out --
values computed, functions through the recursors, tactics, axioms.
-/

set_option autoImplicit false
set_option mumi.mahlo false

/-! ## The canonical case

`Ty` is indexed by `Ctx`, `Env` computes a type from a `Ctx`, and `El` computes
a type from a `Ty` at an environment.  `Ty.Pi` builds the index of its second
field out of a constructor. -/

namespace CtxTy

mumi_spec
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

/-- The one-motive recursor `induction` drives: the other motive is discharged at
`PUnit`, and the hypothesis at a field of the other carrier goes with it. -/
example (Γ : Ctx) (A : Ty Γ) : True := by
  induction A with
  | U _ => trivial
  | Pi _ _ _ ihA ihB => trivial

/--
info: @Ty.recD : {motive : (Γ : Ctx) → Ty Γ → Sort u_1} →
  {Γ : Ctx} →
    (t : Ty Γ) →
      ((Γ : Ctx) → motive Γ (Ty.U Γ)) →
        ((Γ : Ctx) → (A : Ty Γ) → (B : Ty (Γ.ext A)) → motive Γ A → motive (Γ.ext A) B → motive Γ (Ty.Pi Γ A B)) →
          motive Γ t
-/
#guard_msgs in
#check @Ty.recD

/-- The number of `ext`s, by the recursor. -/
def len : Ctx → Nat :=
  Ctx.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ _ => Unit)
    0 (fun _ _ ih _ => ih + 1) (fun _ _ => ()) (fun _ _ _ _ _ _ => ())

example : len (Ctx.ext (Ctx.ext Ctx.nil (Ty.U _)) (Ty.U _)) = 2 := rfl

/-- A closed environment for every context, by the joint recursion. -/
def env : (Γ : Ctx) → Env Γ :=
  Ctx.rec (motive_1 := fun Γ => Env Γ) (motive_2 := fun Γ A => (ρ : Env Γ) → El Γ A ρ)
    PUnit.unit
    (fun _ _ ρ a => ⟨ρ, a ρ⟩)
    (fun _ _ _ => 0)
    (fun _ _ _ _ _ ihB ρ => fun a => ihB ⟨ρ, a⟩)

example : env Ctx.nil = PUnit.unit := rfl
example (Γ : Ctx) (A : Ty Γ) : (env (Ctx.ext Γ A)).1 = env Γ := rfl

example (Γ : Ctx) : True := by cases Γ <;> trivial
example (Γ : Ctx) (A : Ty Γ) : True := by cases A <;> trivial

/-- info: 'CtxTy.env' does not depend on any axioms -/
#guard_msgs in
#print axioms env

end CtxTy

/-! ## A decoder into values, and an index a decoder computes

`size` is a decoder into `Nat`; `Path` is indexed by a `Code` and by a `Nat`
that its constructors fill with `size` of their fields. -/

namespace ByValue

mumi_spec
mutual
inductive Code : Type where
  | one : Code
  | pair (a b : Code) : Code
inductive Path : (c : Code) → Nat → Type where
  | stop (c : Code) : Path c (size c)
  | left (a b : Code) (p : Path a (size a)) : Path (Code.pair a b) (size a + size b)
def size : Code → Nat
  | .one => 1
  | .pair a b => size a + size b
def depth : (c : Code) → (n : Nat) → Path c n → Nat
  | _, _, .stop c => 0
  | _, _, .left a b p => depth a (size a) p + 1
end

example : size (Code.pair Code.one Code.one) = 2 := rfl
example : depth _ _ (Path.left Code.one Code.one (Path.stop Code.one)) = 1 := rfl

/-- info: 'ByValue.depth_left' does not depend on any axioms -/
#guard_msgs in
#print axioms depth_left

end ByValue

/-! ## Universe polymorphism, parameters, and an infinitary field at a built index -/

namespace Poly
universe u

mumi_spec
mutual
inductive Ctx (X : Type u) : Type u where
  | nil : Ctx X
  | ext (Γ : Ctx X) (A : Ty X Γ) : Ctx X
inductive Ty (X : Type u) : (Γ : Ctx X) → Type u where
  | base (Γ : Ctx X) (x : X) : Ty X Γ
  | pi (Γ : Ctx X) (A : Ty X Γ) (B : El X Γ A → Ty X (Ctx.ext Γ A)) : Ty X Γ
def El (X : Type u) : (Γ : Ctx X) → Ty X Γ → Type u
  | _, .base Γ x => PUnit
  | _, .pi Γ A B => (a : El X Γ A) → El X (Ctx.ext Γ A) (B a)
end

/-- info: 'Poly.El_pi' does not depend on any axioms -/
#guard_msgs in
#print axioms El_pi

end Poly

/-! ## Constructors written with a dot -/

namespace Dotted

mumi_spec
mutual
inductive Ctx : Type where
  | nil : Ctx
  | ext (Γ : Ctx) (A : Ty Γ) : Ctx
inductive Ty : (Γ : Ctx) → Type where
  | base (Γ : Ctx) : Ty Γ
  | many (Γ : Ctx) (A : Ty Γ) (g : Nat → Ty (.ext Γ A)) : Ty Γ
def El : (Γ : Ctx) → Ty Γ → Type
  | _, .base Γ => Nat
  | _, .many Γ A g => (n : Nat) → El (.ext Γ A) (g n)
end

example (Γ : Ctx) (A : Ty Γ) : True := by
  induction A with
  | base _ => trivial
  | many _ _ _ ihA ihg => trivial

end Dotted

/-! ## No carrier in any arity

`Vec` is indexed by a `Nat` only, so the graph block is a plain mutual family
and Lean declares it; its recursor is a kernel recursor of a mutual family,
which the code generator does not compile, so `Vec.rec` and what is defined
through it are `noncomputable`. -/

namespace Plain

mumi_spec
mutual
inductive Vec : Nat → Type where
  | nil : Vec 0
  | cons (n : Nat) (a : Code) (v : Vec n) : Vec (n + 1)
inductive Code : Type where
  | one : Code
  | many (n : Nat) (v : Vec n) : Code
def El : Code → Type
  | .one => Nat
  | .many n v => Env n v
def Env : (n : Nat) → Vec n → Type
  | _, .nil => PUnit
  | _, .cons n a v => El a × Env n v
end

noncomputable def len (n : Nat) (v : Vec n) : Nat :=
  Vec.rec (motive_1 := fun _ _ => Nat) (motive_2 := fun _ => Unit)
    0 (fun _ _ _ _ ih => ih + 1) () (fun _ _ _ => ()) v

example : len 2 (Vec.cons 1 Code.one (Vec.cons 0 Code.one Vec.nil)) = 2 := rfl
example (n : Nat) (v : Vec n) : True := by
  induction v with
  | nil => trivial
  | cons _ _ _ ih => trivial

/-- info: 'Plain.len' does not depend on any axioms -/
#guard_msgs in
#print axioms len

end Plain

/-! ## What the path declines -/

open Lean Elab Command in
elab "reject_ir " expected:str " in " c:command : command => do
  let saved ← get
  let count := saved.messages.reportedPlusUnreported.size
  try elabCommand c
  catch ex => logException ex
  let errors := ((← get).messages.reportedPlusUnreported.toList.drop count).filter (·.severity == .error)
  let messages ← errors.mapM (fun e => e.data.toString)
  set saved
  unless messages.any (fun s => (s.splitOn expected.getString).length > 1) do
    throwError "Expected IR rejection containing {expected.getString}, got {messages}"

namespace Rejected

-- an index domain mentioning a carrier is that carrier applied outright, or
-- a nested application of it, `B : List A → Type`: `B` is the member over the
-- copy at `ofOrig`, and `B.rec` the recursion over the copies moved along
-- `toOrig (ofOrig l) = l` (`Mumi.alongIdx`); no motive for `List A`, which no
-- field is of, and every rule `rfl`
namespace NestedIndexData
mumi_spec
mutual
inductive A : Type where
  | nil : A
  | arr (x y : A) : A
inductive B : List A → Type where
  | mk (a : A) : B [a]
  | two (a a' : A) (b : B [a]) : B [a, a']
def f : A → Type
  | .nil => Nat
  | .arr x y => f x → f y
end

example (a : A) : B.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ _ => Nat) 0 (fun _ _ _ _ => 0)
    (fun _ _ => 1) (fun _ _ _ _ _ n => n + 1) (B.two a a (B.mk a)) = 2 := rfl
/-- info: 'Rejected.NestedIndexData.B.rec' does not depend on any axioms -/
#guard_msgs in
#print axioms B.rec
end NestedIndexData

-- and mutually: `A.pair`'s field is at `B [A.nil]`, published over the original
namespace NestedIndexMutual
mumi_spec
mutual
inductive A : Type where
  | nil : A
  | pair (b : B [A.nil]) : A
inductive B : List A → Type where
  | mk (a : A) : B [a]
  | two (a a' : A) (b : B [a]) : B [a, a']
def f : A → Type
  | .nil => Nat
  | .pair b => Unit
end

example (a : A) : B.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ _ => Nat) 0 (fun _ n => n)
    (fun _ _ => 1) (fun _ _ _ _ _ n => n + 1) (B.two a a (B.mk a)) = 2 := rfl
end NestedIndexMutual

-- several indices at nested applications: the fibre over each, moved at once
namespace NestedIndexTwo
mumi_spec
mutual
inductive A : Type where
  | nil : A
  | arr (x y : A) : A
inductive B : List A → List A → Type where
  | mk (a : A) : B [a] [a]
  | swap (a a' : A) (b : B [a] [a']) : B [a'] [a, a]
def f : A → Type
  | .nil => Nat
  | .arr x y => f x → f y
end
end NestedIndexTwo

namespace NestedIndexMixed
mumi_spec
mutual
inductive A : Type where
  | nil : A
inductive B : List A → Nat → Option A → Type where
  | mk (a : A) (n : Nat) : B [a] n (some a)
  | none (n : Nat) : B [] (n + 1) Option.none
def f : A → Type
  | .nil => Nat
end
end NestedIndexMixed

-- two such carriers with different numbers of them: `C`'s motive takes a `PUnit` first, so
-- that every motive of the one recursion is at one universe
namespace NestedIndexPad
mumi_spec
mutual
inductive A : Type where
  | nil : A
  | box (c : C [A.nil]) : A
inductive B : List A → List A → Type where
  | mk (a : A) (c : C [a]) : B [a] []
inductive C : List A → Type where
  | one (a : A) : C [a]
def f : A → Type
  | .nil => Nat
  | .box c => Unit
end
end NestedIndexPad

-- with a nested field beside it: the copy a field is of is over the fibre of its `ofOrig` too,
-- and the rule at `A.many` holds by `simp`, as at any constructor with a nested field
namespace NestedIndexBeside
mumi_spec (simp := [A.rec_many, A.casesOn_many])
mutual
inductive A : Type where
  | nil : A
  | many (as : List A) : A
inductive B : List A → Type where
  | mk (a : A) : B [a]
def f : A → Type
  | .nil => Nat
  | .many as => Unit
end
end NestedIndexBeside

-- a nested field in such a carrier's own constructor: in `B.cons`'s case the field `l` is read
-- off the point of the fibre, `a :: l`, so the case split computes there; the recursion's rule
-- holds by `simp`, its hypothesis at `l` being `rec_1`'s
namespace NestedIndexField
mumi_spec (simp := [B.rec_cons])
mutual
inductive A : Type where
  | nil : A
inductive B : List A → Type where
  | nil : B []
  | cons (a : A) (l : List A) (b : B l) : B (a :: l)
def f : A → Type
  | .nil => Nat
end

example (a : A) : B.casesOn (motive_2 := fun _ _ => Nat) (B.cons a [] B.nil) 0 (fun _ _ _ => 1) = 1 := rfl
end NestedIndexField

-- a decoder of such a carrier: over the copy, `g l b` being it at `ofOrig l`, every equation `rfl`
namespace NestedIndexDecoder
mumi_spec
mutual
inductive A : Type where
  | nil : A
  | arr (x y : A) : A
inductive B : List A → Type where
  | mk (a : A) : B [a]
  | two (a a' : A) (b : B [a]) : B [a, a']
def f : A → Type
  | .nil => Nat
  | .arr x y => f x → f y
def g : (l : List A) → B l → Type
  | _, .mk a => f a
  | _, .two a a' b => g [a] b × f a'
end

example (a : A) : g [a] (B.mk a) = f a := rfl
end NestedIndexDecoder

namespace NestedIndexDecoderField
mumi_spec (simp := [B.rec_cons])
mutual
inductive A : Type where
  | nil : A
inductive B : List A → Type where
  | nil : B []
  | cons (a : A) (l : List A) (b : B l) : B (a :: l)
def f : A → Type
  | .nil => Nat
def g : (l : List A) → B l → Type
  | _, .nil => Unit
  | _, .cons a l b => f a × g l b
end
end NestedIndexDecoderField

-- a clause naming the index itself, read through the decoder over the nesting: `fs l` is
-- that decoder at the copy's own index inside
namespace NestedIndexDecoderIdx
mumi_spec (simp := [B.rec_cons])
mutual
inductive A : Type where
  | nil : A
  | arr (x y : A) : A
inductive B : List A → Type where
  | mk (a : A) : B [a]
  | cons (a : A) (t : List A) (b : B t) : B (a :: t)
def f : A → Type
  | .nil => Nat
  | .arr x y => f x → f y
def fs : List A → Type
  | [] => Unit
  | a :: as => f a × fs as
def g : (l : List A) → B l → Type
  | l, .mk a => fs l
  | l, .cons a t b => fs l × g t b
end

example (a : A) : g [a] (B.mk a) = (f a × Unit) := rfl
end NestedIndexDecoderIdx

-- a later decoder of the held carrier, its result after the value it is about
namespace NestedIndexDecoderLater
mumi_spec
mutual
inductive A : Type where
  | nil : A
inductive B : List A → Type where
  | mk (a : A) : B [a]
def f : A → Type
  | .nil => Nat
def fs : List A → Type
  | [] => Unit
  | a :: as => f a × fs as
def g : (l : List A) → B l → Type
  | l, .mk a => fs l
def h : (l : List A) → (b : B l) → g l b → Type
  | l, .mk a => fun _ => fs l
end
end NestedIndexDecoderLater

-- a clause reads the index through decoders, as any index of carrier type: not `l.length`
reject_ir "only through their decoders" in
mutual
inductive A : Type where
  | nil : A
inductive B : List A → Type where
  | mk (a : A) : B [a]
def f : A → Type
  | .nil => Nat
def g : (l : List A) → B l → Type
  | l, .mk a => Fin l.length
end

-- a decoder binds the indices of its carrier, in order, just before it
reject_ir "bound in order just before it" in
mutual
inductive A : Type where
  | nil : A
inductive B : A → Type where
  | mk (a : A) : B a
def f : (b : B A.nil) → Type
  | .mk a => Nat
end

-- a field of carrier type is read only through decoders
reject_ir "only through their decoders" in
mutual
inductive A : Type where
  | nil : A
  | mk (x y : A) (h : x = y) : A
inductive B : A → Type where
  | mk (a : A) : B a
def f : A → Type
  | .nil => Nat
  | .mk x y h => Nat
end

end Rejected

/-! ## Constructors nested inside constructors in index terms

The upper half of `NestedL` in `IRFamilyLower`: one universe up the decode of a
nested index reduces, and every decoder equation is `rfl`.  The carriers sit in
`Type 1` here, the semantics holding a `Type`, and a conclusion two
constructors deep is an index the erasure underneath computes rather than takes. -/

namespace NestedU

mumi_spec
mutual
inductive Ctx : Type where
  | nil : Ctx
  | ext (Γ : Ctx) (A : Ty Γ) : Ctx
inductive Ty : (Γ : Ctx) → Type where
  | U (Γ : Ctx) : Ty Γ
  -- a field at an index three deep
  | deep (Γ : Ctx) (A : Ty Γ) (B : Ty (.ext Γ A)) (C : Ty (.ext (.ext Γ A) B)) : Ty Γ
  -- a conclusion three deep, and a function field whose index nests under its binder
  | shift (Γ : Ctx) (A : Ty Γ) (B : Ty (.ext Γ A)) (f : (n : Nat) → Ty (.ext (.ext Γ A) B)) :
      Ty (.ext (.ext Γ A) B)
def El : (Γ : Ctx) → Ty Γ → Type
  | _, .U Γ => Nat
  | _, .deep Γ A B C => El (.ext (.ext Γ A) B) C
  | _, .shift Γ A B f => (n : Nat) → El (.ext (.ext Γ A) B) (f n)
def depth : Ctx → Nat
  | .nil => 0
  | .ext Γ A => depth Γ + 1
end

example (Γ : Ctx) (A : Ty Γ) (B : Ty (.ext Γ A)) (f : Nat → Ty (.ext (.ext Γ A) B)) :
    El _ (.deep Γ A B (.shift Γ A B f)) = ((n : Nat) → El (.ext (.ext Γ A) B) (f n)) := rfl

/-- info: 3 -/
#guard_msgs in
#eval depth (.ext (.ext (.ext .nil (.U .nil)) (.U _)) (.shift .nil (.U .nil) (.U _) fun _ => .U _))

end NestedU

/-! ## An index built out of a function field applied to a binder

`Ty.many`'s field `g` sits at `Ty (.ext Γ (f n))`: the erasure underneath deletes
that index and reaches the hypothesis it wants there through `f`, under `n`. -/

namespace UnderBinderU

mumi_spec
mutual
inductive Ctx : Type where
  | nil : Ctx
  | ext (Γ : Ctx) (A : Ty Γ) : Ctx
inductive Ty : (Γ : Ctx) → Type where
  | base (Γ : Ctx) : Ty Γ
  | many (Γ : Ctx) (f : Nat → Ty Γ) (g : (n : Nat) → Ty (.ext Γ (f n))) : Ty Γ
def El : (Γ : Ctx) → Ty Γ → Type
  | _, .base Γ => Nat
  | _, .many Γ f g => (n : Nat) → El (.ext Γ (f n)) (g n)
end

example (Γ : Ctx) (f : Nat → Ty Γ) (g : (n : Nat) → Ty (.ext Γ (f n))) :
    El Γ (.many Γ f g) = ((n : Nat) → El (.ext Γ (f n)) (g n)) := rfl

end UnderBinderU
