import MumiTests.Spec.Harness

/-!
# Features of a block, combined

Written by `scripts/grid.py`, not by hand: every two of the features it lists are together in
some block here.
-/

namespace MumiTests.Grid
universe u

namespace upper_o_optlist_field_eq_param_written
set_option mumi.mahlo false
mumi_spec (simp := [M.rec_node, M.casesOn_node]) (xfail := [axioms])
mutual
inductive M (α : Type u) : Type u where
  | leaf (i : α) : M α
  | base : M α
  | node (x y : M α) (h : x = y) (ns : Option (List (M α))) (p : P α x) : M α
  | pi (x : M α) (f : El α x → M α) : M α
inductive P (α : Type u) : M α → Prop where
  | base : P α .base
  | again (x : M α) (p : P α x) : P α x
def El (α : Type u) : M α → Type u
  | .leaf i => α
  | .base => PUnit
  | .node x y h ns p => El α x
  | .pi x f => (z : El α x) → El α (f z)
end
end upper_o_optlist_field_eq_param_written

namespace lower_ctor_o_beside_written
set_option mumi.mahlo true
set_option maxRecDepth 8000
mumi_spec
mutual
inductive Ctx : Type where
  | nil : Ctx
  | ext (c : Ctx) (x : M c) : Ctx
inductive M : Ctx → Type where
  | base (c : Ctx) : M c
  | node (c : Ctx) (x y : M c) : M c
  | wk (c : Ctx) (x y : M c) : M (.ext c x)
  | pi (c : Ctx) (x : M c) (f : El c x → M c) : M c
inductive P : (c : Ctx) → M c → Prop where
  | base (c : Ctx) : P c (.base c)
  | again (c : Ctx) (x : M c) (p : P c x) : P c x
def El : (c : Ctx) → M c → Type
  | _, .base c => Nat
  | _, .node c x y => El _ x
  | _, .wk c x y => El _ y
  | _, .pi c x f => (z : El _ x) → El _ (f z)
end
end lower_ctor_o_beside_written

namespace o_carrier_list_o_eq_auto
mumi_spec (simp := [M.rec_node, M.casesOn_node])
mutual
inductive Ctx : Type where
  | nil : Ctx
  | ext (c : Ctx) (x : M c) : Ctx
inductive M : Ctx → Type where
  | base : M c
  | node (x y : M c) (h : x = y) (ns : List (M c)) : M c
end
end o_carrier_list_o_eq_auto

namespace lower_nat_prod_free_param_auto
set_option mumi.mahlo true
set_option maxRecDepth 8000
mumi_spec
mutual
inductive M (α : Type u) : Nat → Type u where
  | leaf (i : α) : M α 0
  | base : M α 0
  | node (x y : M α n) (ns : (M α n) × (M α n)) : M α (n + 1)
  | pi (x : M α n) (f : El α n x → M α n) : M α n
inductive P (α : Type u) : (n : Nat) → M α n → Prop where
  | base : P α 0 .base
  | any (n : Nat) (x y : M α n) (p : P α n x) : P α n y
def El (α : Type u) : (n : Nat) → M α n → Type u
  | _, .leaf i => α
  | _, .base => PUnit
  | _, .node x y ns => El α _ x
  | _, .pi x f => (z : El α _ x) → El α _ (f z)
end
end lower_nat_prod_free_param_auto

namespace upper_carrier_fun_field_auto
set_option mumi.mahlo false
mumi_spec (xfail := [axioms])
mutual
inductive Ctx : Type where
  | nil : Ctx
  | ext (c : Ctx) (x : M c) : Ctx
inductive M : Ctx → Type where
  | base : M c
  | node (x y : M c) (ns : Nat → M c) (p : P c x) : M c
  | pi (x : M c) (f : El c x → M c) : M c
inductive P : (c : Ctx) → M c → Prop where
  | base : P c .base
  | again (c : Ctx) (x : M c) (p : P c x) : P c x
def El : (c : Ctx) → M c → Type
  | _, .base => Nat
  | _, .node x y ns p => El _ x
  | _, .pi x f => (z : El _ x) → El _ (f z)
end
end upper_carrier_fun_field_auto

namespace o_ctor_fun_free_eq_param_written
mumi_spec (xfail := [axioms])
mutual
inductive Ctx (α : Type u) : Type u where
  | nil : Ctx α
  | ext (c : Ctx α) (x : M α c) : Ctx α
inductive M (α : Type u) : Ctx α → Type u where
  | leaf (c : Ctx α) (i : α) : M α c
  | base (c : Ctx α) : M α c
  | node (c : Ctx α) (x y : M α c) (h : x = y) (ns : Nat → M α c) : M α c
  | wk (c : Ctx α) (x y : M α c) : M α (.ext c x)
inductive P (α : Type u) : (c : Ctx α) → M α c → Prop where
  | base (c : Ctx α) : P α c (.base c)
  | any (c : Ctx α) (x y : M α c) (p : P α c x) : P α c y
end
end o_ctor_fun_free_eq_param_written

namespace o_nat_optlist_beside_auto
mumi_spec (simp := [M.rec_node, M.casesOn_node])
mutual
inductive M : Nat → Type where
  | base : M 0
  | node (x y : M n) (ns : Option (List (M n))) : M (n + 1)
inductive P : (n : Nat) → M n → Prop where
  | base : P 0 .base
  | again (n : Nat) (x : M n) (p : P n x) : P n x
end
end o_nat_optlist_beside_auto

namespace lower_o_list_o_param_written
set_option mumi.mahlo true
set_option maxRecDepth 8000
mumi_spec (simp := [M.rec_node, M.casesOn_node])
mutual
inductive M (α : Type u) : Type u where
  | leaf (i : α) : M α
  | base : M α
  | node (x y : M α) (ns : List (M α)) : M α
  | pi (x : M α) (f : El α x → M α) : M α
def El (α : Type u) : M α → Type u
  | .leaf i => α
  | .base => PUnit
  | .node x y ns => El α x
  | .pi x f => (z : El α x) → El α (f z)
end
end lower_o_list_o_param_written

namespace upper_carrier_prod_beside_eq_param_written
set_option mumi.mahlo false
mumi_spec (xfail := [axioms])
mutual
inductive Ctx (α : Type u) : Type u where
  | nil : Ctx α
  | ext (c : Ctx α) (x : M α c) : Ctx α
inductive M (α : Type u) : Ctx α → Type u where
  | leaf (c : Ctx α) (i : α) : M α c
  | base (c : Ctx α) : M α c
  | node (c : Ctx α) (x y : M α c) (h : x = y) (ns : (M α c) × (M α c)) : M α c
  | pi (c : Ctx α) (x : M α c) (f : El α c x → M α c) : M α c
inductive P (α : Type u) : (c : Ctx α) → M α c → Prop where
  | base (c : Ctx α) : P α c (.base c)
  | again (c : Ctx α) (x : M α c) (p : P α c x) : P α c x
def El (α : Type u) : (c : Ctx α) → M α c → Type u
  | _, .leaf c i => α
  | _, .base c => PUnit
  | _, .node c x y h ns => El α _ x
  | _, .pi c x f => (z : El α _ x) → El α _ (f z)
end
end upper_carrier_prod_beside_eq_param_written

namespace upper_nat_o_o_eq_param_written
set_option mumi.mahlo false
mumi_spec (xfail := [axioms])
mutual
inductive M (α : Type u) : Nat → Type u where
  | leaf (i : α) : M α 0
  | base : M α 0
  | node {n : Nat} (x y : M α n) (h : x = y) : M α (n + 1)
  | pi {n : Nat} (x : M α n) (f : El α n x → M α n) : M α n
def El (α : Type u) : (n : Nat) → M α n → Type u
  | _, .leaf i => α
  | _, .base => PUnit
  | _, .node x y h => El α _ x
  | _, .pi x f => (z : El α _ x) → El α _ (f z)
end
end upper_nat_o_o_eq_param_written

namespace lower_carrier_o_free_eq_auto
set_option mumi.mahlo true
set_option maxRecDepth 8000
mumi_spec
mutual
inductive Ctx : Type where
  | nil : Ctx
  | ext (c : Ctx) (x : M c) : Ctx
inductive M : Ctx → Type where
  | base : M c
  | node (x y : M c) (h : x = y) : M c
  | pi (x : M c) (f : El c x → M c) : M c
inductive P : (c : Ctx) → M c → Prop where
  | base : P c .base
  | any (c : Ctx) (x y : M c) (p : P c x) : P c y
def El : (c : Ctx) → M c → Type
  | _, .base => Nat
  | _, .node x y h => El _ x
  | _, .pi x f => (z : El _ x) → El _ (f z)
end
end lower_carrier_o_free_eq_auto

namespace o_o_prod_field_eq_written
mumi_spec
mutual
inductive M : Type where
  | base : M
  | node (x y : M) (h : x = y) (ns : M × M) (p : P x) : M
inductive P : M → Prop where
  | base : P .base
  | again (x : M) (p : P x) : P x
end
end o_o_prod_field_eq_written

namespace upper_ctor_list_field_param_auto
set_option mumi.mahlo false
mumi_spec (simp := [M.rec_node, M.casesOn_node]) (xfail := [axioms])
mutual
inductive Ctx (α : Type u) : Type u where
  | nil : Ctx α
  | ext (c : Ctx α) (x : M α c) : Ctx α
inductive M (α : Type u) : Ctx α → Type u where
  | leaf (i : α) : M α c
  | base : M α c
  | node (x y : M α c) (ns : List (M α c)) (p : P α c x) : M α c
  | wk (x y : M α c) : M α (.ext c x)
  | pi (x : M α c) (f : El α c x → M α c) : M α c
inductive P (α : Type u) : (c : Ctx α) → M α c → Prop where
  | base : P α c .base
  | again (c : Ctx α) (x : M α c) (p : P α c x) : P α c x
def El (α : Type u) : (c : Ctx α) → M α c → Type u
  | _, .leaf i => α
  | _, .base => PUnit
  | _, .node x y ns p => El α _ x
  | _, .wk x y => El α _ y
  | _, .pi x f => (z : El α _ x) → El α _ (f z)
end
end upper_ctor_list_field_param_auto

namespace lower_nat_fun_field_auto
set_option mumi.mahlo true
set_option maxRecDepth 8000
mumi_spec
mutual
inductive M : Nat → Type where
  | base : M 0
  | node (x y : M n) (ns : Nat → M n) (p : P n x) : M (n + 1)
  | pi (x : M n) (f : El n x → M n) : M n
inductive P : (n : Nat) → M n → Prop where
  | base : P 0 .base
  | again (n : Nat) (x : M n) (p : P n x) : P n x
def El : (n : Nat) → M n → Type
  | _, .base => Nat
  | _, .node x y ns p => El _ x
  | _, .pi x f => (z : El _ x) → El _ (f z)
end
end lower_nat_fun_field_auto

namespace lower_ctor_optlist_o_param_auto
set_option mumi.mahlo true
set_option maxRecDepth 8000
mumi_spec (simp := [M.rec_node, M.casesOn_node])
mutual
inductive Ctx (α : Type u) : Type u where
  | nil : Ctx α
  | ext (c : Ctx α) (x : M α c) : Ctx α
inductive M (α : Type u) : Ctx α → Type u where
  | leaf (i : α) : M α c
  | base : M α c
  | node (x y : M α c) (ns : Option (List (M α c))) : M α c
  | wk (x y : M α c) : M α (.ext c x)
  | pi (x : M α c) (f : El α c x → M α c) : M α c
def El (α : Type u) : (c : Ctx α) → M α c → Type u
  | _, .leaf i => α
  | _, .base => PUnit
  | _, .node x y ns => El α _ x
  | _, .wk x y => El α _ y
  | _, .pi x f => (z : El α _ x) → El α _ (f z)
end
end lower_ctor_optlist_o_param_auto

namespace upper_o_fun_free_eq_written
set_option mumi.mahlo false
mumi_spec (xfail := [axioms])
mutual
inductive M : Type where
  | base : M
  | node (x y : M) (h : x = y) (ns : Nat → M) : M
  | pi (x : M) (f : El x → M) : M
inductive P : M → Prop where
  | base : P .base
  | any (x y : M) (p : P x) : P y
def El : M → Type
  | .base => Nat
  | .node x y h ns => El x
  | .pi x f => (z : El x) → El (f z)
end
end upper_o_fun_free_eq_written

namespace o_o_o_beside_param_written
mumi_spec
mutual
inductive M (α : Type u) : Type u where
  | leaf (i : α) : M α
  | base : M α
  | node (x y : M α) : M α
inductive P (α : Type u) : M α → Prop where
  | base : P α .base
  | again (x : M α) (p : P α x) : P α x
end
end o_o_o_beside_param_written

namespace lower_carrier_optlist_free_eq_auto
set_option mumi.mahlo true
set_option maxRecDepth 8000
mumi_spec (simp := [M.rec_node, M.casesOn_node])
mutual
inductive Ctx : Type where
  | nil : Ctx
  | ext (c : Ctx) (x : M c) : Ctx
inductive M : Ctx → Type where
  | base : M c
  | node (x y : M c) (h : x = y) (ns : Option (List (M c))) : M c
  | pi (x : M c) (f : El c x → M c) : M c
inductive P : (c : Ctx) → M c → Prop where
  | base : P c .base
  | any (c : Ctx) (x y : M c) (p : P c x) : P c y
def El : (c : Ctx) → M c → Type
  | _, .base => Nat
  | _, .node x y h ns => El _ x
  | _, .pi x f => (z : El _ x) → El _ (f z)
end
end lower_carrier_optlist_free_eq_auto

namespace upper_ctor_prod_o_written
set_option mumi.mahlo false
mumi_spec
mutual
inductive Ctx : Type where
  | nil : Ctx
  | ext (c : Ctx) (x : M c) : Ctx
inductive M : Ctx → Type where
  | base (c : Ctx) : M c
  | node (c : Ctx) (x y : M c) (ns : (M c) × (M c)) : M c
  | wk (c : Ctx) (x y : M c) : M (.ext c x)
  | pi (c : Ctx) (x : M c) (f : El c x → M c) : M c
def El : (c : Ctx) → M c → Type
  | _, .base c => Nat
  | _, .node c x y ns => El _ x
  | _, .wk c x y => El _ y
  | _, .pi c x f => (z : El _ x) → El _ (f z)
end
end upper_ctor_prod_o_written

namespace o_nat_list_beside_param_written
mumi_spec (simp := [M.rec_node, M.casesOn_node])
mutual
inductive M (α : Type u) : Nat → Type u where
  | leaf (i : α) : M α 0
  | base : M α 0
  | node {n : Nat} (x y : M α n) (ns : List (M α n)) : M α (n + 1)
inductive P (α : Type u) : (n : Nat) → M α n → Prop where
  | base : P α 0 .base
  | again (n : Nat) (x : M α n) (p : P α n x) : P α n x
end
end o_nat_list_beside_param_written

namespace o_carrier_fun_o_written
mumi_spec
mutual
inductive Ctx : Type where
  | nil : Ctx
  | ext (c : Ctx) (x : M c) : Ctx
inductive M : Ctx → Type where
  | base (c : Ctx) : M c
  | node (c : Ctx) (x y : M c) (ns : Nat → M c) : M c
end
end o_carrier_fun_o_written

namespace upper_carrier_list_free_param_auto
set_option mumi.mahlo false
mumi_spec (simp := [M.rec_node, M.casesOn_node]) (xfail := [axioms])
mutual
inductive Ctx (α : Type u) : Type u where
  | nil : Ctx α
  | ext (c : Ctx α) (x : M α c) : Ctx α
inductive M (α : Type u) : Ctx α → Type u where
  | leaf (i : α) : M α c
  | base : M α c
  | node (x y : M α c) (ns : List (M α c)) : M α c
  | pi (x : M α c) (f : El α c x → M α c) : M α c
inductive P (α : Type u) : (c : Ctx α) → M α c → Prop where
  | base : P α c .base
  | any (c : Ctx α) (x y : M α c) (p : P α c x) : P α c y
def El (α : Type u) : (c : Ctx α) → M α c → Type u
  | _, .leaf i => α
  | _, .base => PUnit
  | _, .node x y ns => El α _ x
  | _, .pi x f => (z : El α _ x) → El α _ (f z)
end
end upper_carrier_list_free_param_auto

namespace lower_nat_o_field_eq_written
set_option mumi.mahlo true
set_option maxRecDepth 8000
mumi_spec
mutual
inductive M : Nat → Type where
  | base : M 0
  | node {n : Nat} (x y : M n) (h : x = y) (p : P n x) : M (n + 1)
  | pi {n : Nat} (x : M n) (f : El n x → M n) : M n
inductive P : (n : Nat) → M n → Prop where
  | base : P 0 .base
  | again (n : Nat) (x : M n) (p : P n x) : P n x
def El : (n : Nat) → M n → Type
  | _, .base => Nat
  | _, .node x y h p => El _ x
  | _, .pi x f => (z : El _ x) → El _ (f z)
end
end lower_nat_o_field_eq_written

namespace upper_carrier_fun_beside_eq_auto
set_option mumi.mahlo false
mumi_spec (xfail := [axioms])
mutual
inductive Ctx : Type where
  | nil : Ctx
  | ext (c : Ctx) (x : M c) : Ctx
inductive M : Ctx → Type where
  | base : M c
  | node (x y : M c) (h : x = y) (ns : Nat → M c) : M c
  | pi (x : M c) (f : El c x → M c) : M c
inductive P : (c : Ctx) → M c → Prop where
  | base : P c .base
  | again (c : Ctx) (x : M c) (p : P c x) : P c x
def El : (c : Ctx) → M c → Type
  | _, .base => Nat
  | _, .node x y h ns => El _ x
  | _, .pi x f => (z : El _ x) → El _ (f z)
end
end upper_carrier_fun_beside_eq_auto

end MumiTests.Grid
