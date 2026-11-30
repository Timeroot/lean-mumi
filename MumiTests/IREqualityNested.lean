import MumiTests.Spec.Harness

/-!
# Equations between carriers of an induction-recursion, beside nested occurrences

`(h : x = y)` in a block that nests as well: the recursor over the data's nestings, stated over the
copies of `Eq`, is read over `=` in turn (`publishEquationsOverNesting` in `Mumi/IR/Family.lean`).
The motives come in the order Lean meets the nestings in, whichever of the two they are.
-/

namespace MumiTests.IREqualityNested

universe u

namespace Upper
set_option mumi.mahlo false

namespace EqFirst
mumi_spec (simp := [A.rec_a1, A.casesOn_a1])
mutual
inductive A : Type where
  | a0 : A
  | a1 (x y : A) (h : x = y) (xs : List A) : A
def El : A → Type
  | .a0 => Nat
  | .a1 x y h xs => El x
end
def ex : A := .a1 .a0 .a0 rfl [.a0, .a0]
example : El ex = Nat := rfl

/-- Its depth, the sides of an equation together. -/
def depth : A → Nat :=
  A.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ m _ n _ => m = n) (motive_3 := fun _ => Nat)
    0 (fun _ _ _ _ m n _ k => m + n + k + 1) (fun _ _ => rfl) 0 (fun _ _ m n => m + n + 1)

example : depth ex = 3 := by
  simp [depth, ex, A.rec_a1]
  rfl
-- the equation's motive: the two sides of one are as deep
example (x y : A) (h : x = y) : depth x = depth y :=
  A.rec_1 (motive_1 := fun _ => Nat) (motive_2 := fun _ m _ n _ => m = n) (motive_3 := fun _ => Nat)
    0 (fun _ _ _ _ m n _ k => m + n + k + 1) (fun _ _ => rfl) 0 (fun _ _ m n => m + n + 1) h

def sides : A → Option (A × A)
  | .a0 => none
  | .a1 x y _ _ => some (x, y)
example (x y h xs) : sides (.a1 x y h xs) = some (x, y) := by simp [sides]

-- the recursion at each side of the equation is at that side
def q : A → Nat
  | .a0 => 0
  | .a1 x y _ _ => q y + (2 * q x + 1)
example (x y : A) (h : x = y) (xs : List A) : q (.a1 x y h xs) = q y + (2 * q x + 1) := by rw [q]
example (x : A) : q (.a1 x x rfl [.a0]) = q x + (2 * q x + 1) := by simp [q]
end EqFirst

namespace ListFirst
mumi_spec (simp := [A.rec_a1, A.casesOn_a1])
mutual
inductive A : Type where
  | a0 : A
  | a1 (xs : List A) (x y : A) (h : x = y) : A
def El : A → Type
  | .a0 => Nat
  | .a1 xs x y h => El x
end
end ListFirst

/-! The nesting met first by another constructor, a later one through it, a higher-order field, and a
decoder over the nesting. -/

namespace Apart
mumi_spec (xfail := [axioms]) (simp := [A.rec_a1, A.casesOn_a1, A.rec_a3, A.casesOn_a3])
mutual
inductive A : Type where
  | a0 : A
  | a1 (xs : List A) : A
  | a2 (x y : A) (h : x = y) (f : El x → A) : A
  | a3 (o : Option (List A)) : A
def El : A → Type
  | .a0 => Nat
  | .a1 xs => Els xs
  | .a2 x y h f => (n : El x) → El (f n)
  | .a3 o => Unit
def Els : List A → Type
  | [] => Unit
  | x :: xs => El x × Els xs
end
end Apart

/-! A `Prop` member beside both, parameters, and two carriers with an equation at each. -/

namespace Several
mumi_spec (simp := [A.rec_a1, A.casesOn_a1, B.rec_mk, B.casesOn_mk])
mutual
inductive A (α : Type u) : Type u where
  | a0 (i : α) : A α
  | a1 (x y : A α) (h : x = y) (p : P α x) (b c : B α) (hb : b = c) (bs : List (B α)) (h2 : y = x) : A α
inductive B (α : Type u) : Type u where
  | mk (x : A α) (o : Option (A α)) : B α
inductive P (α : Type u) : A α → Prop where
  | mk (x y : A α) (h : x = y) : P α x
def El (α : Type u) : A α → Type u
  | .a0 _ => α
  | .a1 x y h p b c hb bs h2 => El α x × El α y
end

def q {α : Type u} : A α → Nat
  | .a0 _ => 0
  | .a1 x y _ _ _ _ _ _ _ => q y + (2 * q x + 1)
example {α : Type u} (x y : A α) (h p b c hb bs h2) :
    q (.a1 x y h p b c hb bs h2) = q y + (2 * q x + 1) := by rw [q]
example {α : Type u} (i : α) : q (.a0 i) = 0 := by simp [q]
end Several

/-! An indexed carrier. -/

namespace Indexed
mumi_spec (simp := [Ctx.rec_ext, Ctx.casesOn_ext])
mutual
inductive Ctx : Type where
  | nil : Ctx
  | ext (cs : List Ctx) (c : Ctx) (a : Ty c) : Ctx
inductive Ty : Ctx → Type where
  | base (c : Ctx) : Ty c
  | eq (c : Ctx) (a b : Ty c) (h : a = b) : Ty c
def El : (c : Ctx) → Ty c → Type
  | _, .base c => Nat
  | _, .eq c a b h => El c a × El c b
end
end Indexed

/-! A block met by the way: a nesting at a universe parameter whose copy's `ofOrig` does not recurse. -/

namespace NoEquation
mumi_spec (simp := [A.rec_mk, A.casesOn_mk])
mutual
inductive A (α : Type u) : Type u where
  | a0 (i : α) : A α
  | mk (x : A α) (o : Option (A α)) : A α
def El (α : Type u) : A α → Type u
  | .a0 _ => α
  | .mk x y => El α x
end
end NoEquation

/-! The right side a constructor. -/

namespace AtNested
mumi_spec (simp := [A.rec_a1, A.casesOn_a1])
mutual
inductive A : Type where
  | a0 : A
  | a1 (x : A) (xs : List A) (h : x = .a0) : A
def El : A → Type
  | .a0 => Nat
  | .a1 x xs h => El x
end
end AtNested


/-! Refused: a side built out of a nested occurrence. -/

/-- error: IR prototype does not yet take an equation between carriers with a side built out of a nested occurrence -/
#guard_msgs in
mutual
inductive A1 : Type where
  | a0 : A1
  | a1 (xs : List A1) : A1
  | a2 (x : A1) (xs : List A1) (h : x = .a1 xs) : A1
def El1 : A1 → Type
  | .a0 => Nat
  | .a1 xs => Nat
  | .a2 x xs h => El1 x
end

end Upper

namespace Lower
set_option mumi.mahlo true
set_option maxRecDepth 8000

namespace EqFirst
mumi_spec (simp := [A.rec_a1, A.casesOn_a1])
mutual
inductive A : Type where
  | a0 : A
  | a1 (x y : A) (h : x = y) (xs : List A) : A
def El : A → Type
  | .a0 => Nat
  | .a1 x y h xs => El x
end
def ex : A := .a1 .a0 .a0 rfl [.a0, .a0]
-- a decoder at a closed term is what its clauses say by its equations, in lower mode only so
example : El ex = Nat := by simp [ex]

/-- Its depth, the sides of an equation together. -/
def depth : A → Nat :=
  A.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ m _ n _ => m = n) (motive_3 := fun _ => Nat)
    0 (fun _ _ _ _ m n _ k => m + n + k + 1) (fun _ _ => rfl) 0 (fun _ _ m n => m + n + 1)

-- in lower mode the recursion through the nested list, `A.rec_2`, has no rules of its own, so a
-- closed term's depth is not computed through it: the step at `a1` and the base are its rules
example : depth ex = depth .a0 + depth .a0 +
    A.rec_2 (motive_1 := fun _ => Nat) (motive_2 := fun _ m _ n _ => m = n) (motive_3 := fun _ => Nat)
      0 (fun _ _ _ _ m n _ k => m + n + k + 1) (fun _ _ => rfl) 0 (fun _ _ m n => m + n + 1) [.a0, .a0] + 1 := by
  rw [depth, ex, A.rec_a1]
example : depth .a0 = 0 := by rw [depth, A.rec_a0]
-- the equation's motive: the two sides of one are as deep
example (x y : A) (h : x = y) : depth x = depth y :=
  A.rec_1 (motive_1 := fun _ => Nat) (motive_2 := fun _ m _ n _ => m = n) (motive_3 := fun _ => Nat)
    0 (fun _ _ _ _ m n _ k => m + n + k + 1) (fun _ _ => rfl) 0 (fun _ _ m n => m + n + 1) h

def sides : A → Option (A × A)
  | .a0 => none
  | .a1 x y _ _ => some (x, y)
example (x y h xs) : sides (.a1 x y h xs) = some (x, y) := by simp [sides]

-- the recursion at each side of the equation is at that side
def q : A → Nat
  | .a0 => 0
  | .a1 x y _ _ => q y + (2 * q x + 1)
example (x y : A) (h : x = y) (xs : List A) : q (.a1 x y h xs) = q y + (2 * q x + 1) := by rw [q]
example (x : A) : q (.a1 x x rfl [.a0]) = q x + (2 * q x + 1) := by simp [q]
end EqFirst

namespace ListFirst
mumi_spec (simp := [A.rec_a1, A.casesOn_a1])
mutual
inductive A : Type where
  | a0 : A
  | a1 (xs : List A) (x y : A) (h : x = y) : A
def El : A → Type
  | .a0 => Nat
  | .a1 xs x y h => El x
end
end ListFirst

/-! The nesting met first by another constructor, a later one through it, a higher-order field, and a
decoder over the nesting. -/

namespace Apart
mumi_spec (simp := [A.rec_a1, A.casesOn_a1, A.rec_a3, A.casesOn_a3])
mutual
inductive A : Type where
  | a0 : A
  | a1 (xs : List A) : A
  | a2 (x y : A) (h : x = y) (f : El x → A) : A
  | a3 (o : Option (List A)) : A
def El : A → Type
  | .a0 => Nat
  | .a1 xs => Els xs
  | .a2 x y h f => (n : El x) → El (f n)
  | .a3 o => Unit
def Els : List A → Type
  | [] => Unit
  | x :: xs => El x × Els xs
end
end Apart

/-! A `Prop` member beside both, parameters, and two carriers with an equation at each. -/

namespace Several
mumi_spec (simp := [A.rec_a1, A.casesOn_a1, B.rec_mk, B.casesOn_mk])
mutual
inductive A (α : Type u) : Type u where
  | a0 (i : α) : A α
  | a1 (x y : A α) (h : x = y) (p : P α x) (b c : B α) (hb : b = c) (bs : List (B α)) (h2 : y = x) : A α
inductive B (α : Type u) : Type u where
  | mk (x : A α) (o : Option (A α)) : B α
inductive P (α : Type u) : A α → Prop where
  | mk (x y : A α) (h : x = y) : P α x
def El (α : Type u) : A α → Type u
  | .a0 _ => α
  | .a1 x y h p b c hb bs h2 => El α x × El α y
end

def q {α : Type u} : A α → Nat
  | .a0 _ => 0
  | .a1 x y _ _ _ _ _ _ _ => q y + (2 * q x + 1)
example {α : Type u} (x y : A α) (h p b c hb bs h2) :
    q (.a1 x y h p b c hb bs h2) = q y + (2 * q x + 1) := by rw [q]
example {α : Type u} (i : α) : q (.a0 i) = 0 := by simp [q]
end Several

/-! An indexed carrier. -/

namespace Indexed
mumi_spec (simp := [Ctx.rec_ext, Ctx.casesOn_ext])
mutual
inductive Ctx : Type where
  | nil : Ctx
  | ext (cs : List Ctx) (c : Ctx) (a : Ty c) : Ctx
inductive Ty : Ctx → Type where
  | base (c : Ctx) : Ty c
  | eq (c : Ctx) (a b : Ty c) (h : a = b) : Ty c
def El : (c : Ctx) → Ty c → Type
  | _, .base c => Nat
  | _, .eq c a b h => El c a × El c b
end
end Indexed

/-! A block met by the way: a nesting at a universe parameter whose copy's `ofOrig` does not recurse. -/

namespace NoEquation
mumi_spec (simp := [A.rec_mk, A.casesOn_mk])
mutual
inductive A (α : Type u) : Type u where
  | a0 (i : α) : A α
  | mk (x : A α) (o : Option (A α)) : A α
def El (α : Type u) : A α → Type u
  | .a0 _ => α
  | .mk x y => El α x
end
end NoEquation

/-! The right side a constructor. -/

namespace AtNested
mumi_spec (simp := [A.rec_a1, A.casesOn_a1])
mutual
inductive A : Type where
  | a0 : A
  | a1 (x : A) (xs : List A) (h : x = .a0) : A
def El : A → Type
  | .a0 => Nat
  | .a1 x xs h => El x
end
end AtNested


end Lower

end MumiTests.IREqualityNested
