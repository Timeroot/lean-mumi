import MumiTests.Spec.Harness

/-!
# Recursion by `match` over an indexed carrier

A definition by `match` on a carrier at an index a constructor computes has an equation for each
constructor, in both modes: `rw` and `simp` use them, and an index can be matched beside it.
-/

namespace MumiTests.IRMatchIndexed

namespace Upper
set_option mumi.mahlo false

namespace Nats
mumi_spec
mutual
inductive V : Nat → Type where
  | z : V 0
  | w {n : Nat} (v : V n) (f : El v → Nat) : V (n + 1)
def El : {n : Nat} → V n → Type
  | _, .z => Nat
  | _, .w v f => El v × Nat
end
def len {n : Nat} : V n → Nat
  | .z => 0
  | .w v _ => len v + 1
example {n} (v : V n) (f) : len (.w v f) = len v + 1 := by rw [len]
example {n} (v : V n) (f) : len (.w v f) = len v + 1 := by simp [len]
def len2 : {n : Nat} → V n → Nat
  | _, .z => 0
  | _, .w v _ => len2 v + 1
def isz  : (n : Nat) → V n → Nat
  | 0, .z => 0
  | _+1, .w v f => 1
example {n} (v : V n) (f) : isz _ (.w v f) = 1 := by rw [isz]
example : isz 0 .z = 0 := by simp [isz]
def pred : {n : Nat} → V (n+1) → V n
  | _, .w v _ => v
example {n} (v : V n) (f) : pred (.w v f) = v := by rw [pred]
def both : {n : Nat} → V n → V n → Nat
  | _, .z, .z => 0
  | _, .w a _, .w b _ => both a b + 1
example {n} (a b : V n) (f g) : both (.w a f) (.w b g) = both a b + 1 := by rw [both]
example {n} (v : V n) (f) (g) : len (.w (.w v f) g) = len v + 2 := by simp [len]
def two : {n : Nat} → V n → Nat
  | _, .z => 0
  | _, .w .z _ => 1
  | _, .w (.w v _) _ => two v + 2
example {n} (v : V n) (f g) : two (.w (.w v f) g) = two v + 2 := by rw [two]
theorem t {n} (v : V n) : 0 ≤ len v := by
  match v with
  | .z => simp [len]
  | .w v _ => simp [len]
theorem t' {n} (v : V n) : len v = len2 v := by
  fun_induction len v <;> simp_all [len2]
theorem t'' {n} (v : V n) : len v = len2 v := by
  induction v <;> simp_all [len, len2]
end Nats
namespace Mixed
mumi_spec
mutual
inductive U : Type where
  | nat : U
  | pi (a : U) (b : El a → U) : U
  | of (v : V 0) : U
inductive V : Nat → Type where
  | v (a : U) : V 0
  | w {n : Nat} (v : V n) : V (n + 1)
def El : U → Type
  | .nat => Nat
  | .pi a b => (x : El a) → El (b x)
  | .of v => Ev 0 v
def Ev : (n : Nat) → V n → Type
  | _, .v a => El a
  | _, .w _ => Unit
end
def len {n : Nat} : V n → Nat
  | .v _ => 0
  | .w v => len v + 1
example {n} (v : V n) : len (.w v) = len v + 1 := by rw [len]
example (a : U) : len (.w (.w (.v a))) = 2 := by simp [len]
def g : V 0 → Nat
  | .v _ => 0
example (a : U) : g (.v a) = 0 := by rw [g]
end Mixed
namespace Contexts
mumi_spec
mutual
inductive Ctx : Type where
  | nil : Ctx
  | ext (c : Ctx) (a : Ty c) : Ctx
inductive Ty : Ctx → Type where
  | base (c : Ctx) : Ty c
  | wk (c : Ctx) (a b : Ty c) : Ty (.ext c a)
  | arr (c : Ctx) (a : Ty c) (b : El c a → Ty c) : Ty c
def El : (c : Ctx) → Ty c → Type
  | _, .base c => Nat
  | _, .wk c a b => El c a
  | _, .arr c a b => (x : El c a) → El c (b x)
end
def sz : (c : Ctx) → Ty c → Nat
  | _, .base c => 1
  | _, .wk c a b => sz c b + 1
  | _, .arr c a b => sz c a
example (c) (a b : Ty c) : sz _ (.wk c a b) = sz c b + 1 := by rw [sz]
example (c) (a b : Ty c) : sz _ (.wk c a (.arr c b fun _ => a)) = sz c b + 1 := by simp [sz]
def top (c : Ctx) : Ty c → Nat
  | .base _ => 1
  | .wk _ a b => 2
  | .arr _ a b => 3
example (c) (a b : Ty c) : top _ (.wk c a b) = 2 := by rw [top]
-- the decoder still computes
example : El .nil (.base .nil) := (5 : Nat)
example : El (.ext .nil (.base _)) (.wk _ _ (.base _)) = Nat := rfl
end Contexts

end Upper

namespace Lower
set_option mumi.mahlo true

namespace Nats
mumi_spec
mutual
inductive V : Nat → Type where
  | z : V 0
  | w {n : Nat} (v : V n) (f : El v → Nat) : V (n + 1)
def El : {n : Nat} → V n → Type
  | _, .z => Nat
  | _, .w v f => El v × Nat
end
def len {n : Nat} : V n → Nat
  | .z => 0
  | .w v _ => len v + 1
example {n} (v : V n) (f) : len (.w v f) = len v + 1 := by rw [len]
example {n} (v : V n) (f) : len (.w v f) = len v + 1 := by simp [len]
def len2 : {n : Nat} → V n → Nat
  | _, .z => 0
  | _, .w v _ => len2 v + 1
def isz  : (n : Nat) → V n → Nat
  | 0, .z => 0
  | _+1, .w v f => 1
example {n} (v : V n) (f) : isz _ (.w v f) = 1 := by rw [isz]
example : isz 0 .z = 0 := by simp [isz]
def pred : {n : Nat} → V (n+1) → V n
  | _, .w v _ => v
example {n} (v : V n) (f) : pred (.w v f) = v := by rw [pred]
def both : {n : Nat} → V n → V n → Nat
  | _, .z, .z => 0
  | _, .w a _, .w b _ => both a b + 1
example {n} (a b : V n) (f g) : both (.w a f) (.w b g) = both a b + 1 := by rw [both]
example {n} (v : V n) (f) (g) : len (.w (.w v f) g) = len v + 2 := by simp [len]
def two : {n : Nat} → V n → Nat
  | _, .z => 0
  | _, .w .z _ => 1
  | _, .w (.w v _) _ => two v + 2
example {n} (v : V n) (f g) : two (.w (.w v f) g) = two v + 2 := by rw [two]
theorem t {n} (v : V n) : 0 ≤ len v := by
  match v with
  | .z => simp [len]
  | .w v _ => simp [len]
theorem t' {n} (v : V n) : len v = len2 v := by
  fun_induction len v <;> simp_all [len2]
theorem t'' {n} (v : V n) : len v = len2 v := by
  induction v <;> simp_all [len, len2]
end Nats
namespace Mixed
mumi_spec
mutual
inductive U : Type where
  | nat : U
  | pi (a : U) (b : El a → U) : U
  | of (v : V 0) : U
inductive V : Nat → Type where
  | v (a : U) : V 0
  | w {n : Nat} (v : V n) : V (n + 1)
def El : U → Type
  | .nat => Nat
  | .pi a b => (x : El a) → El (b x)
  | .of v => Ev 0 v
def Ev : (n : Nat) → V n → Type
  | _, .v a => El a
  | _, .w _ => Unit
end
def len {n : Nat} : V n → Nat
  | .v _ => 0
  | .w v => len v + 1
example {n} (v : V n) : len (.w v) = len v + 1 := by rw [len]
example (a : U) : len (.w (.w (.v a))) = 2 := by simp [len]
def g : V 0 → Nat
  | .v _ => 0
example (a : U) : g (.v a) = 0 := by rw [g]
end Mixed
namespace Contexts
mumi_spec
mutual
inductive Ctx : Type where
  | nil : Ctx
  | ext (c : Ctx) (a : Ty c) : Ctx
inductive Ty : Ctx → Type where
  | base (c : Ctx) : Ty c
  | wk (c : Ctx) (a b : Ty c) : Ty (.ext c a)
  | arr (c : Ctx) (a : Ty c) (b : El c a → Ty c) : Ty c
def El : (c : Ctx) → Ty c → Type
  | _, .base c => Nat
  | _, .wk c a b => El c a
  | _, .arr c a b => (x : El c a) → El c (b x)
end
def sz : (c : Ctx) → Ty c → Nat
  | _, .base c => 1
  | _, .wk c a b => sz c b + 1
  | _, .arr c a b => sz c a
example (c) (a b : Ty c) : sz _ (.wk c a b) = sz c b + 1 := by rw [sz]
example (c) (a b : Ty c) : sz _ (.wk c a (.arr c b fun _ => a)) = sz c b + 1 := by simp [sz]
def top (c : Ctx) : Ty c → Nat
  | .base _ => 1
  | .wk _ a b => 2
  | .arr _ a b => 3
example (c) (a b : Ty c) : top _ (.wk c a b) = 2 := by rw [top]
-- the decoder still computes
example : El .nil (.base .nil) := (5 : Nat)
example : El (.ext .nil (.base _)) (.wk _ _ (.base _)) = Nat := rfl
end Contexts

end Lower

end MumiTests.IRMatchIndexed
