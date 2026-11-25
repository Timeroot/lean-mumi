import MumiTests.Spec.Harness

/-!
# Auto-bound implicits of a constructor of an induction-recursion

`| w (v : V n) : V (n + 1)` binds `{n : Nat}` (`Mumi/IR/AutoBound.lean`).
-/

namespace MumiTests.IRAutoBound

namespace Upper
set_option mumi.mahlo false

namespace Index
mumi_spec
mutual
inductive U : Type where
  | nat : U
  | pi (a : U) (b : El a → U) : U
  | of (v : V 0) : U
inductive V : Nat → Type where
  | v (a : U) : V 0
  | w (v : V n) : V (n + 1)
def El : U → Type
  | .nat => Nat
  | .pi a b => (x : El a) → El (b x)
  | .of v => Ev 0 v
def Ev : (n : Nat) → V n → Type
  | _, .v a => El a
  | _, .w _ => Unit
end

example : {n : Nat} → V n → V (n + 1) := @V.w

def len : V n → Nat
  | .v _ => 0
  | .w v => len v + 1
example (v : V n) : len (.w v) = len v + 1 := by rw [len]
example : len (.w (.v .nat)) = 1 := by simp [len]
end Index

/-! One whose type names another, a constant's argument, a binder written without its type, and a
variable bound locally that is none. -/

namespace More
mumi_spec
mutual
inductive Ctx : Type where
  | nil : Ctx
  | ext (c : Ctx) (a : Ty c) : Ctx
inductive Ty : Ctx → Type where
  | base (c : Ctx) : Ty c
  | arr (a : Ty c) (b : Ty c) (i : Fin k) (h : ∃ m, m < k) : Ty c
  | id {c} (a : Ty c) : Ty c
inductive P : (c : Ctx) → Ty c → Prop where
  | mk (a : Ty c) : P c a
def El : (c : Ctx) → Ty c → Type
  | _, .base c => Nat
  | _, .arr a b i h => El _ a → El _ b
  | _, .id a => El _ a
end
end More

end Upper

namespace Lower
set_option mumi.mahlo true
set_option maxRecDepth 8000

namespace Index
mumi_spec
mutual
inductive U : Type where
  | nat : U
  | pi (a : U) (b : El a → U) : U
  | of (v : V 0) : U
inductive V : Nat → Type where
  | v (a : U) : V 0
  | w (v : V n) : V (n + 1)
def El : U → Type
  | .nat => Nat
  | .pi a b => (x : El a) → El (b x)
  | .of v => Ev 0 v
def Ev : (n : Nat) → V n → Type
  | _, .v a => El a
  | _, .w _ => Unit
end

example : {n : Nat} → V n → V (n + 1) := @V.w

def len : V n → Nat
  | .v _ => 0
  | .w v => len v + 1
example (v : V n) : len (.w v) = len v + 1 := by rw [len]
example : len (.w (.v .nat)) = 1 := by simp [len]
end Index

/-! One whose type names another, a constant's argument, a binder written without its type, and a
variable bound locally that is none. -/

namespace More
mumi_spec
mutual
inductive Ctx : Type where
  | nil : Ctx
  | ext (c : Ctx) (a : Ty c) : Ctx
inductive Ty : Ctx → Type where
  | base (c : Ctx) : Ty c
  | arr (a : Ty c) (b : Ty c) (i : Fin k) (h : ∃ m, m < k) : Ty c
  | id {c} (a : Ty c) : Ty c
inductive P : (c : Ctx) → Ty c → Prop where
  | mk (a : Ty c) : P c a
def El : (c : Ctx) → Ty c → Type
  | _, .base c => Nat
  | _, .arr a b i h => El _ a → El _ b
  | _, .id a => El _ a
end
end More

end Lower

end MumiTests.IRAutoBound
