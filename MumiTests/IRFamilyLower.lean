import MumiTests.Spec.Harness

/-!
# Induction-induction and induction-recursion in one block, at the universe written

The `Family` path of the IR frontend: carriers indexed by other carriers and by
decoder values, decoders over indexed carriers, and the equations each of them
comes with.  Everything here stays at the universe it was written at, on the reflection
axiom, and every equation is still `rfl` unless marked `simp`.  The closed checks of
the upper file are not repeated.  `mumi_spec` checks each block's declarations and rules; what
follows a block is what that leaves out.
-/

set_option autoImplicit false
set_option mumi.mahlo true

/-! ## The canonical case

`Ty` is indexed by `Ctx`, `Env` computes a type from a `Ctx`, and `El` computes
a type from a `Ty` at an environment.  `Ty.Pi` builds the index of its second
field out of a constructor. -/

namespace CtxTyL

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

/-- info: 2 -/
#guard_msgs in
#eval len (Ctx.ext (Ctx.ext Ctx.nil (Ty.U Ctx.nil)) (Ty.U _))


/-- A closed environment for every context, by the joint recursion.  A decoder is what its clause
says only by its equation here, so the values are cast along them. -/
def env : (Γ : Ctx) → Env Γ :=
  Ctx.rec (motive_1 := fun Γ => Env Γ) (motive_2 := fun Γ A => (ρ : Env Γ) → El Γ A ρ)
    (cast Env_nil.symm PUnit.unit)
    (fun Γ A ρ a => cast (Env_ext Γ A).symm ⟨ρ, a ρ⟩)
    (fun Γ _ ρ => cast (congrFun (El_U Γ) ρ).symm (0 : Nat))
    (fun Γ A B _ _ ihB ρ => cast (congrFun (El_Pi Γ A B) ρ).symm fun a => ihB (cast (Env_ext Γ A).symm ⟨ρ, a⟩))

example (Γ : Ctx) (A : Ty Γ) : (cast (Env_ext Γ A) (env (Ctx.ext Γ A))).1 = env Γ := by
  simp [env, Ctx.rec_ext]

example (Γ : Ctx) : True := by cases Γ <;> trivial
example (Γ : Ctx) (A : Ty Γ) : True := by cases A <;> trivial

/-- info: 'CtxTyL.env' depends on axioms: [IR.mahlo, Quot.sound] -/
#guard_msgs in
#print axioms env

end CtxTyL

/-! ## A decoder into values, and an index a decoder computes

`size` is a decoder into `Nat`; `Path` is indexed by a `Code` and by a `Nat`
that its constructors fill with `size` of their fields. -/

namespace ByValueL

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

/-- info: 'ByValueL.depth_left' depends on axioms: [IR.mahlo, Quot.sound] -/
#guard_msgs in
#print axioms depth_left

end ByValueL

/-! ## Universe polymorphism, parameters, and an infinitary field at a built index -/

namespace PolyL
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

/-- info: 'PolyL.El_pi' depends on axioms: [IR.mahlo, Quot.sound] -/
#guard_msgs in
#print axioms El_pi

end PolyL

/-! ## Constructors written with a dot -/

namespace DottedL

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

end DottedL

/-! ## No carrier in any arity

`Vec` is indexed by a `Nat` only.  One universe up the graph block is a plain
mutual family whose kernel recursor the code generator does not compile; here
the recursor is the stage engine's, and it runs. -/

namespace PlainL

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

def len (n : Nat) (v : Vec n) : Nat :=
  Vec.rec (motive_1 := fun _ _ => Nat) (motive_2 := fun _ => Unit)
    0 (fun _ _ _ _ ih => ih + 1) () (fun _ _ _ => ()) v

/-- info: 2 -/
#guard_msgs in
#eval len 2 (Vec.cons 1 Code.one (Vec.cons 0 Code.one Vec.nil))

example (n : Nat) (v : Vec n) : True := by
  induction v with
  | nil => trivial
  | cons _ _ _ ih => trivial

/-- info: 'PlainL.len' depends on axioms: [IR.mahlo, Quot.sound] -/
#guard_msgs in
#print axioms len

end PlainL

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

namespace RejectedL

-- an index domain mentioning a carrier is that carrier applied outright, or
-- a nested application of it, `B : List A → Type 1`.  Here the kernel does not
-- follow `toOrig` at a closed term of the copy (`toOrig (cons a nil)`), so
-- `B`'s motive inside is stated over the fibre of `ofOrig`, `∀ l, ofOrig l = x →
-- motive l _`, the others lifted to its universe (`Mumi.Up`); `B.rec l t` is the
-- recursion at `ofOrig l` at `l` and `rfl`, and every rule is `rfl` again
namespace NestedIndexData
mumi_spec
mutual
inductive A : Type 1 where
  | nil : A
  | arr (x y : A) : A
inductive B : List A → Type 1 where
  | mk (a : A) : B [a]
  | two (a a' : A) (b : B [a]) : B [a, a']
def f : A → Type
  | .nil => Nat
  | .arr x y => f x → f y
end
/-- info: 'RejectedL.NestedIndexData.B.rec' depends on axioms: [IR.mahlo, Quot.sound] -/
#guard_msgs in
#print axioms B.rec
end NestedIndexData

namespace NestedIndexMutual
mumi_spec
mutual
inductive A : Type 1 where
  | nil : A
  | pair (b : B [A.nil]) : A
inductive B : List A → Type 1 where
  | mk (a : A) : B [a]
  | two (a a' : A) (b : B [a]) : B [a, a']
def f : A → Type
  | .nil => Nat
  | .pair b => Unit
end

example (a : A) : B.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ _ => Nat) 0 (fun _ n => n)
    (fun _ _ => 1) (fun _ _ _ _ _ n => n + 1) (B.two a a (B.mk a)) = 2 := by simp
end NestedIndexMutual

-- several indices at nested applications: the fibre over each, moved at once
namespace NestedIndexTwo
mumi_spec
mutual
inductive A : Type 1 where
  | nil : A
  | arr (x y : A) : A
inductive B : List A → List A → Type 1 where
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
inductive A : Type 1 where
  | nil : A
inductive B : List A → Nat → Option A → Type 1 where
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
inductive A : Type 1 where
  | nil : A
  | box (c : C [A.nil]) : A
inductive B : List A → List A → Type 1 where
  | mk (a : A) (c : C [a]) : B [a] []
inductive C : List A → Type 1 where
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
inductive A : Type 1 where
  | nil : A
  | many (as : List A) : A
inductive B : List A → Type 1 where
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
inductive A : Type 1 where
  | nil : A
inductive B : List A → Type 1 where
  | nil : B []
  | cons (a : A) (l : List A) (b : B l) : B (a :: l)
def f : A → Type
  | .nil => Nat
end

example (a : A) : B.casesOn (motive_2 := fun _ _ => Nat) (B.cons a [] B.nil) 0 (fun _ _ _ => 1) = 1 := rfl
end NestedIndexField

namespace NestedIndexDecoder
mumi_spec
mutual
inductive A : Type 1 where
  | nil : A
  | arr (x y : A) : A
inductive B : List A → Type 1 where
  | mk (a : A) : B [a]
  | two (a a' : A) (b : B [a]) : B [a, a']
def f : A → Type
  | .nil => Nat
  | .arr x y => f x → f y
def g : (l : List A) → B l → Type
  | _, .mk a => f a
  | _, .two a a' b => g [a] b × f a'
end
end NestedIndexDecoder

-- a clause naming the index, through the decoder over the nesting: `fs [a]` reads a decoder at
-- a constructor of the copy; `g_mk` is the hidden decoder's equation, proved through the semantic
-- rules, at `ofOrig` of the fields, and (since closed decodes reduce) it holds by `rfl` as well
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

example (a : A) : g [a] (B.mk a) = fs [a] := g_mk a
-- definitional too, now that a nested constructor's decode reduces
example (a : A) : g [a] (B.mk a) = fs [a] := by ir_kernel_rfl
/-- info: 'RejectedL.NestedIndexDecoderIdx.g_mk' depends on axioms: [IR.mahlo, Quot.sound] -/
#guard_msgs in
#print axioms g_mk
end NestedIndexDecoderIdx

-- `h_mk`'s side is a function, whose binder's type is the equation's and is not rewritten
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

-- at a copy indexed by an earlier index
namespace NestedIndexAtIndex
mumi_spec
mutual
inductive V : Nat → Type where
  | base (n : Nat) : V n
  | up (n : Nat) (v : V (n + 1)) : V n
inductive B : (n : Nat) → List (V n) → Type where
  | mk (n : Nat) (v : V n) : B n [v]
  | two (n : Nat) (v w : V n) (b : B n [v]) : B n [v, w]
def f : (n : Nat) → V n → Type
  | _, .base n => Fin n
  | _, .up n v => f (n + 1) v
def g : (n : Nat) → (l : List (V n)) → B n l → Type
  | _, _, .mk n v => f n v
  | _, _, .two n v w b => g n [v] b × f n w
end
end NestedIndexAtIndex

namespace NestedIndexAtIndexField
mumi_spec (simp := [B.rec_cons])
mutual
inductive V : Nat → Type where
  | base (n : Nat) : V n
  | up (n : Nat) (v : V (n + 1)) : V n
inductive B : (n : Nat) → List (V n) → Type where
  | nil (n : Nat) : B n []
  | cons (n : Nat) (v : V n) (t : List (V n)) (b : B n t) : B n (v :: t)
def f : (n : Nat) → V n → Type
  | _, .base n => Fin n
  | _, .up n v => f (n + 1) v
end
end NestedIndexAtIndexField

namespace NestedIndexAtIndexBeside
-- Lean promotes `n` to a parameter, through the nesting as well (`List (R n)` at every
-- occurrence)
mumi_spec (simp := [V.rec_many, V.casesOn_many])
mutual
inductive V : Nat → Type where
  | base (n : Nat) : V n
  | many (n : Nat) (vs : List (V n)) : V n
inductive B : (n : Nat) → List (V n) → Type where
  | mk (n : Nat) (v : V n) : B n [v]
def f : (n : Nat) → V n → Type
  | _, .base n => Fin n
  | _, .many n vs => Unit
end
end NestedIndexAtIndexBeside

-- an index every constructor fixes to a field: Lean promotes it to a parameter, and so do the
-- eliminators here, restated over the encoding's (`IRFamily`); its `Good` was once promoted, and
-- the block failed here
namespace PromotableIndex
mumi_spec
mutual
inductive V : Nat → Type where
  | base (n : Nat) : V n
def f : (n : Nat) → V n → Type
  | _, .base n => Fin n
end
end PromotableIndex

-- a promoted index beside one that stays an index, under recursive fields and a recursive decoder:
-- Lean promotes the `Nat` (each constructor's own first field, passed along unchanged), not the
-- `Bool`
namespace PromotedBesideL
mumi_spec
mutual
inductive W : Nat → Bool → Type where
  | leaf (n : Nat) : W n true
  | node (n : Nat) (b : Bool) (l : W n b) (r : W n false) : W n true
def g : (n : Nat) → (b : Bool) → W n b → Type
  | _, _, .leaf n => Fin n
  | _, _, .node n b l r => g n b l × g n false r
end

/-- info: @W.rec : {a : Nat} →
  {motive : (a_1 : Bool) → W a a_1 → Sort u_1} →
    motive true (W.leaf a) →
      ((b : Bool) → (l : W a b) → (r : W a false) → motive b l → motive false r → motive true (W.node a b l r)) →
        {a_1 : Bool} → (t : W a a_1) → motive a_1 t -/
#guard_msgs in
#check @W.rec

def size {n : Nat} {b : Bool} (w : W n b) : Nat :=
  W.rec (motive := fun _ _ => Nat) 1 (fun _ _ _ sl sr => sl + sr + 1) w
/-- info: 1 -/
#guard_msgs in
#eval size (W.leaf 3)
example (n : Nat) : size (W.leaf n) = 1 := by ir_kernel_rfl
end PromotedBesideL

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

-- a field of carrier type is read only through decoders (or an equation: `MumiTests/IREquality.lean`)
reject_ir "only through their decoders" in
mutual
inductive A : Type where
  | nil : A
  | mk (x y : A) (h : x ≠ y) : A
inductive B : A → Type where
  | mk (a : A) : B a
def f : A → Type
  | .nil => Nat
  | .mk x y h => Nat
end

end RejectedL

/-! ## An index built out of a function field applied to a binder

One universe up this block is rejected: the erasure underneath cannot delete
an index that recurses under a binder.  At the universe it is written at
nothing is erased, so it goes through, equations included. -/

namespace UnderBinderL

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

end UnderBinderL

/-! ## Constructors nested inside constructors in index terms

At the written universe the decode of a nested constructor does not reduce,
so the lower view names each nested application by a hidden raw field the
constructor supplies and the certificate pins; nothing is asked of the user,
and every equation is still definitional. -/

namespace NestedL

-- A decoder equation whose right-hand side reads a decoder at a nested index
-- transports along the decode of that index.  That decode reduces now (a child's
-- accessibility proof matches on its stage's flag first), so `El_deep` and
-- `El_shift` hold by `rfl` too, though they are still generated through the
-- constructors' semantic rules.  The iota rules are `rfl`.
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
-- a decoder on the nested carrier, so that its semantics is not trivial
def depth : Ctx → Nat
  | .nil => 0
  | .ext Γ A => depth Γ + 1
end

/-- How many `ext`s a context has, counting through the types it holds. -/
def size : Ctx → Nat :=
  Ctx.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ _ => Nat)
    0 (fun _ _ ihΓ ihA => ihΓ + ihA + 1) (fun _ _ => 0)
    (fun _ _ _ _ _ ihA ihB ihC => ihA + ihB + ihC) (fun _ _ _ _ _ ihA ihB ihf => ihA + ihB + ihf 0)

/-- info: 2 -/
#guard_msgs in
#eval size (.ext (.ext .nil (.U .nil)) (.deep (.ext .nil (.U .nil)) (.U _) (.U _) (.U _)))

/-- info: 'NestedL.size' depends on axioms: [IR.mahlo, Quot.sound] -/
#guard_msgs in
#print axioms size

example (Γ : Ctx) (A : Ty Γ) : True := by induction A <;> trivial
example (Γ : Ctx) (A : Ty Γ) : True := by cases A <;> trivial

/-- The decoder unfolds at a nested index by its equation. -/
example (Γ : Ctx) (A : Ty Γ) (B : Ty (.ext Γ A)) (f : Nat → Ty (.ext (.ext Γ A) B)) :
    El _ (.deep Γ A B (.shift Γ A B f)) = ((n : Nat) → El (.ext (.ext Γ A) B) (f n)) := by
  simp only [El_deep, El_shift]

-- and definitionally
example (Γ : Ctx) (A : Ty Γ) (B : Ty (.ext Γ A)) (f : Nat → Ty (.ext (.ext Γ A) B)) :
    El _ (.deep Γ A B (.shift Γ A B f)) = ((n : Nat) → El (.ext (.ext Γ A) B) (f n)) := by
  ir_kernel_rfl

/-- info: 'NestedL.El_deep' depends on axioms: [IR.mahlo, Quot.sound] -/
#guard_msgs in
#print axioms El_deep

end NestedL
