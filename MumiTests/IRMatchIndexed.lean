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
/-! At an index that is a constructor of a carrier. -/

def un (c : Ctx) (a : Ty c) : Ty (.ext c a) → Nat
  | .base _ => 1
  | .wk _ _ b => 2
  | .arr _ a b => 3
example (c) (a b : Ty c) : un c a (.wk c a b) = 2 := by rw [un]
def unr (c : Ctx) (a : Ty c) : Ty (.ext c a) → Nat
  | .base _ => 1
  | .wk _ _ b => 2
  | .arr _ d b => unr c a d + 1
example (c) (a b : Ty c) : unr c a (.wk c a b) = 2 := by rw [unr]
example (c) (a : Ty c) (d b) : unr c a (.arr _ d b) = unr c a d + 1 := by simp [unr]
def strip (c : Ctx) (a : Ty c) : Ty (.ext c a) → Ty c
  | .base _ => a
  | .wk _ _ b => b
  | .arr _ d b => strip c a d
example (c) (a b : Ty c) : strip c a (.wk c a b) = b := by simp [strip]
-- the case the index rules out is not asked for
def atNil : Ty .nil → Nat
  | .base _ => 1
  | .arr _ d b => atNil d
example (a : Ty .nil) : 0 = 0 := by
  match a with
  | .base _ => rfl
  | .arr _ d b => rfl
example (c) (a : Ty c) (t : Ty (.ext c a)) : 0 < unr c a t := by
  match t with
  | .base _ => simp [unr]
  | .wk _ _ b => simp [unr]
  | .arr _ a b => simp [unr]
example (c) (a : Ty c) (t : Ty (.ext c a)) : 0 < unr c a t := by
  cases t with
  | base => simp [unr]
  | wk => simp [unr]
  | arr => simp [unr]
-- and with the index taken apart beside it, or a field
def two : (c : Ctx) → Ty c → Nat
  | .ext _ _, .wk c a b => 1
  | _, _ => 0
def nest (c : Ctx) (a : Ty c) : Ty (.ext c a) → Nat
  | .wk _ _ (.base _) => 2
  | .wk _ _ _ => 5
  | _ => 3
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
example : El .nil (.base .nil) := cast (by simp) (5 : Nat)
example : El (.ext .nil (.base _)) (.wk _ _ (.base _)) = Nat := by simp
/-! At an index that is a constructor of a carrier. -/

def un (c : Ctx) (a : Ty c) : Ty (.ext c a) → Nat
  | .base _ => 1
  | .wk _ _ b => 2
  | .arr _ a b => 3
example (c) (a b : Ty c) : un c a (.wk c a b) = 2 := by rw [un]
def unr (c : Ctx) (a : Ty c) : Ty (.ext c a) → Nat
  | .base _ => 1
  | .wk _ _ b => 2
  | .arr _ d b => unr c a d + 1
example (c) (a b : Ty c) : unr c a (.wk c a b) = 2 := by rw [unr]
example (c) (a : Ty c) (d b) : unr c a (.arr _ d b) = unr c a d + 1 := by simp [unr]
def strip (c : Ctx) (a : Ty c) : Ty (.ext c a) → Ty c
  | .base _ => a
  | .wk _ _ b => b
  | .arr _ d b => strip c a d
example (c) (a b : Ty c) : strip c a (.wk c a b) = b := by simp [strip]
-- the case the index rules out is not asked for
def atNil : Ty .nil → Nat
  | .base _ => 1
  | .arr _ d b => atNil d
example (a : Ty .nil) : 0 = 0 := by
  match a with
  | .base _ => rfl
  | .arr _ d b => rfl
example (c) (a : Ty c) (t : Ty (.ext c a)) : 0 < unr c a t := by
  match t with
  | .base _ => simp [unr]
  | .wk _ _ b => simp [unr]
  | .arr _ a b => simp [unr]
example (c) (a : Ty c) (t : Ty (.ext c a)) : 0 < unr c a t := by
  cases t with
  | base => simp [unr]
  | wk => simp [unr]
  | arr => simp [unr]
-- and with the index taken apart beside it, or a field
def two : (c : Ctx) → Ty c → Nat
  | .ext _ _, .wk c a b => 1
  | _, _ => 0
def nest (c : Ctx) (a : Ty c) : Ty (.ext c a) → Nat
  | .wk _ _ (.base _) => 2
  | .wk _ _ _ => 5
  | _ => 3
end Contexts

end Lower

/-! Induction-induction, with no decoder. -/

namespace Plain
mumi_spec
mutual
inductive Ctx : Type where
  | nil : Ctx
  | ext (c : Ctx) (a : Ty c) : Ctx
inductive Ty : Ctx → Type where
  | base (c : Ctx) : Ty c
  | wk (c : Ctx) (a b : Ty c) : Ty (.ext c a)
  | arr (c : Ctx) (a : Ty c) (b : Ty c) : Ty c
end
/-! At an index that is a constructor of a carrier. -/

def un (c : Ctx) (a : Ty c) : Ty (.ext c a) → Nat
  | .base _ => 1
  | .wk _ _ b => 2
  | .arr _ a b => 3
example (c) (a b : Ty c) : un c a (.wk c a b) = 2 := by rw [un]
def unr (c : Ctx) (a : Ty c) : Ty (.ext c a) → Nat
  | .base _ => 1
  | .wk _ _ b => 2
  | .arr _ d b => unr c a d + 1
example (c) (a b : Ty c) : unr c a (.wk c a b) = 2 := by rw [unr]
example (c) (a : Ty c) (d b) : unr c a (.arr _ d b) = unr c a d + 1 := by simp [unr]
def strip (c : Ctx) (a : Ty c) : Ty (.ext c a) → Ty c
  | .base _ => a
  | .wk _ _ b => b
  | .arr _ d b => strip c a d
example (c) (a b : Ty c) : strip c a (.wk c a b) = b := by simp [strip]
-- the case the index rules out is not asked for
def atNil : Ty .nil → Nat
  | .base _ => 1
  | .arr _ d b => atNil d
example (a : Ty .nil) : 0 = 0 := by
  match a with
  | .base _ => rfl
  | .arr _ d b => rfl
example (c) (a : Ty c) (t : Ty (.ext c a)) : 0 < unr c a t := by
  match t with
  | .base _ => simp [unr]
  | .wk _ _ b => simp [unr]
  | .arr _ a b => simp [unr]
example (c) (a : Ty c) (t : Ty (.ext c a)) : 0 < unr c a t := by
  cases t with
  | base => simp [unr]
  | wk => simp [unr]
  | arr => simp [unr]
-- and with the index taken apart beside it, or a field
def two : (c : Ctx) → Ty c → Nat
  | .ext _ _, .wk c a b => 1
  | _, _ => 0
def nest (c : Ctx) (a : Ty c) : Ty (.ext c a) → Nat
  | .wk _ _ (.base _) => 2
  | .wk _ _ _ => 5
  | _ => 3
-- two fields recursed at, whose equations took Lean longer than it has
def size : (c : Ctx) → Ty c → Nat
  | _, .base _ => 0
  | _, .wk _ a b => size _ b + (size _ a + 1)
  | _, .arr _ a b => size _ b + (size _ a + 1)
example (c) (a b : Ty c) : size c (.arr c a b) = size c b + (size c a + 1) := by rw [size]
end Plain

/-! A nesting at a carrier, a constructor at a constructor of another, and a proposition beside:
read through the encoding with the proofs in one `mutual`, whose view a `match` must not unfold. -/

namespace NestedAtCtor
mumi_spec (simp := [M.rec_node, M.casesOn_node, Ctx.rec_1_cons])
mutual
inductive Ctx : Type where
  | nil : Ctx
  | ext (c : Ctx) (x : M c) : Ctx
inductive M : Ctx → Type where
  | base : M c
  | node (x y : M c) (ns : List (M c)) : M c
  | wk (x y : M c) : M (.ext c x)
inductive P : (c : Ctx) → M c → Prop where
  | base : P c .base
  | again (c : Ctx) (x : M c) (p : P c x) : P c x
end
def f (c : Ctx) (t : M c) : Nat := match t with
  | .base => 0
  | .node x y _ => f _ y + (f _ x + 1)
  | .wk _ y => f _ y + 1
example (c) (x y : M c) : f _ (.wk x y) = f _ y + 1 := by rw [f]
end NestedAtCtor

end MumiTests.IRMatchIndexed
