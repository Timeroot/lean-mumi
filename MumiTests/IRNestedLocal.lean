import MumiTests.Spec.Harness

/-!
# A nesting at a constructor's local, beside a `Prop` member

`List (V n)` at a field `n`: the recursor over the data and the proofs at once has the nesting's
motive over `n`, and its minor premises take `n` first.
-/

namespace MumiTests.IRNestedLocal

namespace Upper
set_option mumi.mahlo false

namespace AtNat
mumi_spec (simp := [V.rec_w, V.casesOn_w])
mutual
inductive U : Type where
  | nat : U
  | of (v : V 0) (h : P v) : U
inductive V : Nat → Type where
  | v (a : U) : V 0
  | w (n : Nat) (vs : List (V n)) : V (n + 1)
inductive P : V 0 → Prop where
  | mk (v : V 0) : P v
def El : U → Type
  | .nat => Nat
  | .of v h => Nat
end
end AtNat

/-! At a carrier. -/

namespace AtCarrier
mumi_spec (simp := [Ctx.rec_ext, Ctx.casesOn_ext])
mutual
inductive Ctx : Type where
  | nil : Ctx
  | ext (c : Ctx) (as : List (Ty c)) : Ctx
inductive Ty : Ctx → Type where
  | base (c : Ctx) : Ty c
  | eq (c : Ctx) (a b : Ty c) (h : P c a b) : Ty c
inductive P : (c : Ctx) → Ty c → Ty c → Prop where
  | mk (c : Ctx) (a b : Ty c) : P c a b
def El : (c : Ctx) → Ty c → Type
  | _, .base c => Nat
  | _, .eq c a b h => El c a × El c b
end
end AtCarrier

/-! An equation, two levels of nesting. -/

namespace Equation
mumi_spec (simp := [Ctx.rec_ext, Ctx.casesOn_ext])
mutual
inductive Ctx : Type where
  | nil : Ctx
  | ext (c : Ctx) (as : List (Option (Ty c))) : Ctx
inductive Ty : Ctx → Type where
  | base (c : Ctx) : Ty c
  | eq (c : Ctx) (a b : Ty c) (h : a = b) : Ty c
def El : (c : Ctx) → Ty c → Type
  | _, .base c => Nat
  | _, .eq c a b h => El c a × El c b
end
end Equation

end Upper

namespace Lower
set_option mumi.mahlo true
set_option maxRecDepth 8000

namespace AtNat
mumi_spec (simp := [V.rec_w, V.casesOn_w])
mutual
inductive U : Type where
  | nat : U
  | of (v : V 0) (h : P v) : U
inductive V : Nat → Type where
  | v (a : U) : V 0
  | w (n : Nat) (vs : List (V n)) : V (n + 1)
inductive P : V 0 → Prop where
  | mk (v : V 0) : P v
def El : U → Type
  | .nat => Nat
  | .of v h => Nat
end
end AtNat

/-! At a carrier. -/

namespace AtCarrier
mumi_spec (simp := [Ctx.rec_ext, Ctx.casesOn_ext])
mutual
inductive Ctx : Type where
  | nil : Ctx
  | ext (c : Ctx) (as : List (Ty c)) : Ctx
inductive Ty : Ctx → Type where
  | base (c : Ctx) : Ty c
  | eq (c : Ctx) (a b : Ty c) (h : P c a b) : Ty c
inductive P : (c : Ctx) → Ty c → Ty c → Prop where
  | mk (c : Ctx) (a b : Ty c) : P c a b
def El : (c : Ctx) → Ty c → Type
  | _, .base c => Nat
  | _, .eq c a b h => El c a × El c b
end
end AtCarrier

/-! An equation, two levels of nesting. -/

namespace Equation
mumi_spec (simp := [Ctx.rec_ext, Ctx.casesOn_ext])
mutual
inductive Ctx : Type where
  | nil : Ctx
  | ext (c : Ctx) (as : List (Option (Ty c))) : Ctx
inductive Ty : Ctx → Type where
  | base (c : Ctx) : Ty c
  | eq (c : Ctx) (a b : Ty c) (h : a = b) : Ty c
def El : (c : Ctx) → Ty c → Type
  | _, .base c => Nat
  | _, .eq c a b h => El c a × El c b
end
end Equation

end Lower

end MumiTests.IRNestedLocal
