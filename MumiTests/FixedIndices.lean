import MumiTests.Spec.Harness

/-!
# Indices Lean promotes to parameters

An index every constructor has as its own field, at its place, and passes along
unchanged is a parameter to Lean (`inductive.autoPromoteIndices`), and so it is to
a block of ours: the recursors bind it first, the motives are at it, and no
constructor counts it as a field.  The specification says which.  In an
induction-induction it is one more parameter of the block as elaborated
(`Mumi.IndInd.promoteIndices`); an induction-recursion is read with it written so
(`Mumi.IR.FixedIndices`).
-/

namespace MumiTests.FixedIndices

/-! ## Induction-induction -/

namespace Plain
mumi_spec
mutual
inductive C : Nat → Type where
  | nil (n : Nat) : C n
  | snoc (n : Nat) (c : C n) (h : F n c) : C n
inductive F : (n : Nat) → C n → Prop where
  | nil (n : Nat) : F n (.nil n)
end

/-- info: MumiTests.FixedIndices.Plain.C.snoc (n : Nat) (c : C n) (h : F n c) : C n -/
#guard_msgs in
#check C.snoc

def length {n : Nat} : C n → Nat
  | .nil _ => 0
  | .snoc _ c _ => length c + 1

example : length (.snoc 3 (.nil 3) (.nil 3)) = 1 := rfl
example (n : Nat) (c : C n) : True := by induction c <;> trivial
end Plain

namespace DataOnDataII
mumi_spec
mutual
inductive C : Nat → Type where
  | nil (n : Nat) : C n
  | snoc (n : Nat) (c : C n) (h : T n c) : C n
inductive T : (n : Nat) → C n → Type where
  | b (n : Nat) (c : C n) : T n c
end
end DataOnDataII

/-! One occurrence at another value, and it stays an index. -/

namespace Varies
mumi_spec
mutual
inductive C : Nat → Type where
  | nil (n : Nat) : C n
  | snoc (n : Nat) (c : C (n + 1)) (h : F (n + 1) c) : C n
inductive F : (n : Nat) → C n → Prop where
  | nil (n : Nat) : F n (.nil n)
end
end Varies

namespace Off
set_option inductive.autoPromoteIndices false
mumi_spec
mutual
inductive C : Nat → Type where
  | nil (n : Nat) : C n
  | snoc (n : Nat) (c : C n) (h : F n c) : C n
inductive F : (n : Nat) → C n → Prop where
  | nil (n : Nat) : F n (.nil n)
end
end Off

namespace NestedPartly
mumi_spec (simp := [C.rec_1_cons, C.rec_many, C.casesOn_many])
mutual
inductive C : Nat → Bool → Type where
  | nil (n : Nat) : C n true
  | many (n : Nat) (b : Bool) (cs : List (C n b)) (t : T n b (.nil n)) : C n true
inductive T : (n : Nat) → (b : Bool) → C n true → Type where
  | b (n : Nat) (b : Bool) (c : C n true) : T n b c
end
end NestedPartly

namespace Nested
mumi_spec (simp := [C.rec_1_cons, C.rec_many, C.casesOn_many])
mutual
inductive C : Nat → Type where
  | nil (n : Nat) : C n
  | many (n : Nat) (cs : List (C n)) (c : C n) (t : T n c) : C n
inductive T : (n : Nat) → C n → Type where
  | b (n : Nat) (c : C n) : T n c
end
end Nested

namespace Implicit
universe u
mumi_spec
mutual
inductive C (α : Type u) : Nat → Type u where
  | nil {n : Nat} : C α n
  | snoc {n : Nat} (c : C α n) (a : α) (h : F α n c) : C α n
inductive F (α : Type u) : (n : Nat) → C α n → Prop where
  | nil {n : Nat} : F α n (.nil)
end
end Implicit

namespace PropFirst
mumi_spec
mutual
inductive F : (n : Nat) → C n → Prop where
  | nil (n : Nat) : F n (.nil n)
inductive C : Nat → Type where
  | nil (n : Nat) : C n
  | snoc (n : Nat) (c : C n) (h : F n c) : C n
end
end PropFirst

/-! ## Induction-recursion, one universe up -/

namespace Upper
set_option mumi.mahlo false

namespace WithProp
mumi_spec
mutual
inductive U : Nat → Type where
  | base (n : Nat) : U n
  | s (n : Nat) (a : U n) (h : P n a) : U n
inductive P : (n : Nat) → U n → Prop where
  | mk (n : Nat) : P n (.base n)
def f : (n : Nat) → U n → Type
  | _, .base n => Fin n
  | _, .s n a h => f n a
end
end WithProp

namespace DataOnData
mumi_spec
mutual
inductive U : Nat → Type where
  | base (n : Nat) : U n
  | s (n : Nat) (a : U n) (b : B n a) : U n
inductive B : (n : Nat) → U n → Type where
  | mk (n : Nat) (a : U n) : B n a
def f : (n : Nat) → U n → Type
  | _, .base n => Fin n
  | _, .s n a h => f n a
end
end DataOnData

namespace IRNested
mumi_spec (simp := [U.rec_s, U.casesOn_s])
mutual
inductive U : Nat → Type where
  | base (n : Nat) : U n
  | s (n : Nat) (a : List (U n)) : U n
def f : (n : Nat) → U n → Type
  | _, .base n => Fin n
  | _, .s n a => Unit
end
end IRNested

namespace IRNestedWithProp
mumi_spec (simp := [U.rec_s, U.casesOn_s])
mutual
inductive U : Nat → Type where
  | base (n : Nat) : U n
  | s (n : Nat) (a : List (U n)) (u : U n) (h : P n u) : U n
inductive P : (n : Nat) → U n → Prop where
  | mk (n : Nat) : P n (.base n)
def f : (n : Nat) → U n → Type
  | _, .base n => Fin n
  | _, .s n a u h => Unit
end
end IRNestedWithProp

namespace Named
mumi_spec
mutual
inductive U (α : Type) : (n : Nat) → Fin n → Bool → Type where
  | base {n : Nat} (i : Fin n) (a : α) : U α n i true
  | s {m : Nat} (j : Fin m) (b : Bool) (a : U α m j b) (g : El α m j b a → U α m j true) : U α m j b
def El (α : Type) : (n : Nat) → (i : Fin n) → (b : Bool) → U α n i b → Type
  | n, _, _, .base i _ => Fin n × Fin i.1
  | k, i, _, .s _ _ a _ => Fin k × El α k i _ a
end

/-- info: MumiTests.FixedIndices.Upper.Named.U.base {α : Type} {n : Nat} (i : Fin n) (a : α) : U α n i true -/
#guard_msgs in
#check U.base
end Named

/-! Two decoders, one at a nesting; a clause names the index in its pattern for it, in the
constructor's, or in neither. -/

namespace Decoders
-- `Quot.sound`: the rule at a nested field beside a function field goes through `funext`, with `n`
-- written as a parameter all the same
mumi_spec (simp := [U.rec_pi, U.casesOn_pi]) (xfail := [axioms])
mutual
inductive U : Nat → Type where
  | fin (n : Nat) : U n
  | pi (n : Nat) (a : U n) (f : El n a → U n) (xs : List (U n)) : U n
def El : (n : Nat) → U n → Type
  | n, .fin _ => Fin n
  | _, .pi n a f xs => ((x : El n a) → El n (f x)) × Els n xs
def Els : (n : Nat) → List (U n) → Type
  | _, [] => Unit
  | n, a :: as => El n a × Els n as
end
end Decoders

namespace Varies
mumi_spec
mutual
inductive U : Nat → Type where
  | fin (n : Nat) : U n
  | up (n : Nat) (a : U (n + 1)) : U n
def El : (n : Nat) → U n → Type
  | n, .fin _ => Fin n
  | n, .up _ a => El (n + 1) a
end
end Varies

end Upper

/-! ## At the written universe -/

namespace Lower
set_option mumi.mahlo true
set_option maxRecDepth 8000

namespace WithProp
mumi_spec
mutual
inductive U : Nat → Type where
  | base (n : Nat) : U n
  | s (n : Nat) (a : U n) (h : P n a) : U n
inductive P : (n : Nat) → U n → Prop where
  | mk (n : Nat) : P n (.base n)
def f : (n : Nat) → U n → Type
  | _, .base n => Fin n
  | _, .s n a h => f n a
end
end WithProp

namespace DataOnData
mumi_spec
mutual
inductive U : Nat → Type where
  | base (n : Nat) : U n
  | s (n : Nat) (a : U n) (b : B n a) : U n
inductive B : (n : Nat) → U n → Type where
  | mk (n : Nat) (a : U n) : B n a
def f : (n : Nat) → U n → Type
  | _, .base n => Fin n
  | _, .s n a h => f n a
end
end DataOnData

namespace IRNested
mumi_spec (simp := [U.rec_s, U.casesOn_s])
mutual
inductive U : Nat → Type where
  | base (n : Nat) : U n
  | s (n : Nat) (a : List (U n)) : U n
def f : (n : Nat) → U n → Type
  | _, .base n => Fin n
  | _, .s n a => Unit
end
end IRNested

namespace IRNestedWithProp
mumi_spec (simp := [U.rec_s, U.casesOn_s])
mutual
inductive U : Nat → Type where
  | base (n : Nat) : U n
  | s (n : Nat) (a : List (U n)) (u : U n) (h : P n u) : U n
inductive P : (n : Nat) → U n → Prop where
  | mk (n : Nat) : P n (.base n)
def f : (n : Nat) → U n → Type
  | _, .base n => Fin n
  | _, .s n a u h => Unit
end
end IRNestedWithProp

namespace Named
mumi_spec
mutual
inductive U (α : Type) : (n : Nat) → Fin n → Bool → Type where
  | base {n : Nat} (i : Fin n) (a : α) : U α n i true
  | s {m : Nat} (j : Fin m) (b : Bool) (a : U α m j b) (g : El α m j b a → U α m j true) : U α m j b
def El (α : Type) : (n : Nat) → (i : Fin n) → (b : Bool) → U α n i b → Type
  | n, _, _, .base i _ => Fin n × Fin i.1
  | k, i, _, .s _ _ a _ => Fin k × El α k i _ a
end

/-- info: MumiTests.FixedIndices.Lower.Named.U.base {α : Type} {n : Nat} (i : Fin n) (a : α) : U α n i true -/
#guard_msgs in
#check U.base
end Named

/-! Two decoders, one at a nesting; a clause names the index in its pattern for it, in the
constructor's, or in neither. -/

namespace Decoders
mumi_spec (simp := [U.rec_pi, U.casesOn_pi])
mutual
inductive U : Nat → Type where
  | fin (n : Nat) : U n
  | pi (n : Nat) (a : U n) (f : El n a → U n) (xs : List (U n)) : U n
def El : (n : Nat) → U n → Type
  | n, .fin _ => Fin n
  | _, .pi n a f xs => ((x : El n a) → El n (f x)) × Els n xs
def Els : (n : Nat) → List (U n) → Type
  | _, [] => Unit
  | n, a :: as => El n a × Els n as
end
end Decoders

namespace Varies
mumi_spec
mutual
inductive U : Nat → Type where
  | fin (n : Nat) : U n
  | up (n : Nat) (a : U (n + 1)) : U n
def El : (n : Nat) → U n → Type
  | n, .fin _ => Fin n
  | n, .up _ a => El (n + 1) a
end
end Varies

end Lower

end MumiTests.FixedIndices
