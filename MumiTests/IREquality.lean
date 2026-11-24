import MumiTests.Spec.Harness

/-!
# Equations between carriers of an induction-recursion

`(h : x = y)` in a constructor, at values of a carrier: a nesting of the block in
`Eq`, with a displayed motive in the recursor as at a nested proposition in an
induction-induction (see "Equations between carriers" in `Mumi/IR/Family.lean`).
-/

namespace MumiTests.IREquality

universe u

namespace Upper
set_option mumi.mahlo false

/-! A higher-order field: `refl` names `x` twice, and the recursor takes `funext` one universe up. -/

namespace HigherOrder
mumi_spec (xfail := [axioms])
mutual
inductive A : Type where
  | a0 : A
  | a1 (x y : A) (h : x = y) (f : El x → A) : A
def El : A → Type
  | .a0 => Nat
  | .a1 x y h f => (n : El x) → El (f n)
end

/-- info: MumiTests.IREquality.Upper.HigherOrder.El_a1 (x y : A) (h : x = y) (f : El x → A) :
  El (x.a1 y h f) = ((n : El x) → El (f n)) -/
#guard_msgs in
#check El_a1

def ex : A := .a1 .a0 .a0 rfl fun _ => .a0
example : El ex = (Nat → Nat) := rfl
example : El ex = (Nat → Nat) := by simp [ex]
example (x y : A) (h : x = y) (f : El x → A) : A.a1 x y h f ≠ .a0 := by simp

/-- Its depth, the sides of an equation together. -/
def depth : A → Nat :=
  A.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ m _ n _ => m = n)
    0 (fun _ _ _ _ m n _ _ => m + n + 1) (fun _ _ => rfl)

example : depth ex = 1 := by ir_kernel_rfl

-- the equation's motive: the two sides of one are as deep
example (x y : A) (h : x = y) : depth x = depth y :=
  A.rec_1 (motive_1 := fun _ => Nat) (motive_2 := fun _ m _ n _ => m = n)
    0 (fun _ _ _ _ m n _ _ => m + n + 1) (fun _ _ => rfl) h

def sides : A → Option (A × A)
  | .a0 => none
  | .a1 x y _ _ => some (x, y)

example : sides ex = some (.a0, .a0) := rfl
end HigherOrder

/-! None, and it takes no axiom. -/

namespace FirstOrder
mumi_spec
mutual
inductive A : Type where
  | a0 : A
  | a1 (x y : A) (h : x = y) : A
def El : A → Type
  | .a0 => Nat
  | .a1 x y h => El x × El y
end
end FirstOrder

/-! An indexed carrier. -/

namespace Indexed
mumi_spec
mutual
inductive Ctx : Type where
  | nil : Ctx
  | ext (c : Ctx) (a : Ty c) : Ctx
inductive Ty : Ctx → Type where
  | base (c : Ctx) : Ty c
  | eq (c : Ctx) (a b : Ty c) (h : a = b) : Ty c
def El : (c : Ctx) → Ty c → Type
  | _, .base c => Nat
  | _, .eq c a b h => El c a × El c b
end
end Indexed

/-! Parameters, two carriers, two equations at one, a proposition taking one. -/

namespace Several
mumi_spec
mutual
inductive A (α : Type u) : Type u where
  | a0 (i : α) : A α
  | a1 (x y : A α) (h : x = y) (p : P α x) (b c : B α) (hb : b = c) (h2 : y = x) : A α
inductive B (α : Type u) : Type u where
  | mk (x : A α) : B α
inductive P (α : Type u) : A α → Prop where
  | mk (x y : A α) (h : x = y) : P α x
def El (α : Type u) : A α → Type u
  | .a0 _ => α
  | .a1 x y h p b c hb h2 => El α x × El α y
end
end Several

/-! The right side is any index term. -/

namespace AtConstructor
mumi_spec
mutual
inductive A : Type where
  | a0 : A
  | a1 (x : A) (h : x = .a0) : A
def El : A → Type
  | .a0 => Nat
  | .a1 x h => El x
end
end AtConstructor

/-! The left side is a field, and there are no nested occurrences beside it. -/

/-- error: IR continuations may use recursive fields only through their decoders -/
#guard_msgs in
mutual
inductive A1 : Type where
  | a0 : A1
  | a1 (x : A1) (h : .a0 = x) : A1
def El1 : A1 → Type
  | .a0 => Nat
  | .a1 x h => El1 x
end

/-- error: IR prototype does not yet take an equation between carriers in this block (beside nested occurrences, or carriers of several components) -/
#guard_msgs in
mutual
inductive A2 : Type where
  | a0 : A2
  | a1 (x y : A2) (h : x = y) (xs : List A2) : A2
def El2 : A2 → Type
  | .a0 => Nat
  | .a1 x y h xs => El2 x
end

end Upper

namespace Lower
set_option mumi.mahlo true
set_option maxRecDepth 8000

/-! A higher-order field: `refl` names `x` twice, and the recursor takes `funext` one universe up. -/

namespace HigherOrder
mumi_spec
mutual
inductive A : Type where
  | a0 : A
  | a1 (x y : A) (h : x = y) (f : El x → A) : A
def El : A → Type
  | .a0 => Nat
  | .a1 x y h f => (n : El x) → El (f n)
end

/-- info: MumiTests.IREquality.Lower.HigherOrder.El_a1 (x y : A) (h : x = y) (f : El x → A) :
  El (x.a1 y h f) = ((n : El x) → El (f n)) -/
#guard_msgs in
#check El_a1

def ex : A := .a1 .a0 .a0 rfl fun _ => .a0
example : El ex = (Nat → Nat) := rfl
example : El ex = (Nat → Nat) := by simp [ex]
example (x y : A) (h : x = y) (f : El x → A) : A.a1 x y h f ≠ .a0 := by simp

/-- Its depth, the sides of an equation together. -/
def depth : A → Nat :=
  A.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ m _ n _ => m = n)
    0 (fun _ _ _ _ m n _ _ => m + n + 1) (fun _ _ => rfl)

example : depth ex = 1 := by ir_kernel_rfl

-- the equation's motive: the two sides of one are as deep
example (x y : A) (h : x = y) : depth x = depth y :=
  A.rec_1 (motive_1 := fun _ => Nat) (motive_2 := fun _ m _ n _ => m = n)
    0 (fun _ _ _ _ m n _ _ => m + n + 1) (fun _ _ => rfl) h

def sides : A → Option (A × A)
  | .a0 => none
  | .a1 x y _ _ => some (x, y)

example : sides ex = some (.a0, .a0) := by ir_kernel_rfl
end HigherOrder

/-! None, and it takes no axiom. -/

namespace FirstOrder
mumi_spec
mutual
inductive A : Type where
  | a0 : A
  | a1 (x y : A) (h : x = y) : A
def El : A → Type
  | .a0 => Nat
  | .a1 x y h => El x × El y
end
end FirstOrder

/-! An indexed carrier. -/

namespace Indexed
mumi_spec
mutual
inductive Ctx : Type where
  | nil : Ctx
  | ext (c : Ctx) (a : Ty c) : Ctx
inductive Ty : Ctx → Type where
  | base (c : Ctx) : Ty c
  | eq (c : Ctx) (a b : Ty c) (h : a = b) : Ty c
def El : (c : Ctx) → Ty c → Type
  | _, .base c => Nat
  | _, .eq c a b h => El c a × El c b
end
end Indexed

/-! Parameters, two carriers, two equations at one, a proposition taking one. -/

namespace Several
mumi_spec
mutual
inductive A (α : Type u) : Type u where
  | a0 (i : α) : A α
  | a1 (x y : A α) (h : x = y) (p : P α x) (b c : B α) (hb : b = c) (h2 : y = x) : A α
inductive B (α : Type u) : Type u where
  | mk (x : A α) : B α
inductive P (α : Type u) : A α → Prop where
  | mk (x y : A α) (h : x = y) : P α x
def El (α : Type u) : A α → Type u
  | .a0 _ => α
  | .a1 x y h p b c hb h2 => El α x × El α y
end
end Several

/-! The right side is any index term. -/

namespace AtConstructor
mumi_spec
mutual
inductive A : Type where
  | a0 : A
  | a1 (x : A) (h : x = .a0) : A
def El : A → Type
  | .a0 => Nat
  | .a1 x h => El x
end
end AtConstructor

end Lower

/-! The induction-inductive reading of the same, at a universe parameter. -/

namespace NoDecoder
mumi_spec
inductive Z (α : Type u) : Type u where
  | z0 (i : α) : Z α
  | z1 (x y : Z α) (h : x = y) (h2 : y = x) : Z α
end NoDecoder

end MumiTests.IREquality
