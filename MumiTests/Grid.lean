import MumiTests.Spec.Harness

/-!
# Features of a block, combined

Written by `scripts/grid.py`, not by hand: every two of the features it lists are together in
some block here.
-/

namespace MumiTests.Grid
universe u

namespace upper_ctor_list_free_eq_param_written_mutual_inhabited
set_option mumi.mahlo false
mumi_spec (simp := [M.rec_node, M.casesOn_node]) (xfail := [axioms])
mutual
inductive Ctx (α : Type u) : Type u where
  | nil : Ctx α
  | ext (c : Ctx α) (x : M α c) : Ctx α
inductive M (α : Type u) : Ctx α → Type u where
  | leaf (c : Ctx α) (i : α) : M α c
  | base (c : Ctx α) : M α c
  | node (c : Ctx α) (x y : M α c) (h : x = y) (ns : List (M α c)) (s : N α) : M α c
  | wk (c : Ctx α) (x y : M α c) : M α (.ext c x)
  | pi (c : Ctx α) (x : M α c) (f : El α c x → M α c) : M α c
inductive N (α : Type u) : Type u where
  | stop : N α
  | go (m : M α .nil) (k : N α) : N α
inductive P (α : Type u) : (c : Ctx α) → M α c → Prop where
  | base (c : Ctx α) : P α c (.base c)
  | any (c : Ctx α) (x y : M α c) (p : P α c x) : P α c y
def El (α : Type u) : (c : Ctx α) → M α c → Type u
  | _, .leaf c i => α
  | _, .base c => PUnit
  | _, .node c x y h ns s => El α _ x
  | _, .wk c x y => El α _ y
  | _, .pi c x f => (z : El α _ x) → El α _ (f z)
end
end upper_ctor_list_free_eq_param_written_mutual_inhabited

namespace lower_carrier_o_beside_param_auto_big_dfield
set_option mumi.mahlo true
set_option maxRecDepth 8000
mumi_spec
mutual
inductive Ctx (α : Type u) : Type u where
  | nil : Ctx α
  | ext (c : Ctx α) (x : M α c) : Ctx α
inductive M (α : Type u) : Ctx α → Type u where
  | leaf (i : α) : M α c
  | base : M α c
  | node (x y : M α c) (e : El α c x) : M α c
  | pi (x : M α c) (f : El α c x → M α c) : M α c
inductive N (α : Type u) : Type (u + 1) where
  | stop : N α
  | hold (T : Type u) (t : T) (m : M α .nil) : N α
inductive P (α : Type u) : (c : Ctx α) → M α c → Prop where
  | base : P α c .base
  | again (c : Ctx α) (x : M α c) (p : P α c x) : P α c x
def El (α : Type u) : (c : Ctx α) → M α c → Type u
  | _, .leaf i => α
  | _, .base => PUnit
  | _, .node x y e => El α _ x
  | _, .pi x f => (z : El α _ x) → El α _ (f z)
end
end lower_carrier_o_beside_param_auto_big_dfield

namespace o_o_optlist_o_written_none
mumi_spec
inductive M : Type where
  | base : M
  | node (x y : M) (ns : Option (List M)) : M
end o_o_optlist_o_written_none

namespace lower_nat_prod_field_eq_auto_o_dfield_inhabited
set_option mumi.mahlo true
set_option maxRecDepth 8000
mumi_spec
mutual
inductive M : Nat → Type where
  | base : M 0
  | node (x y : M n) (h : x = y) (ns : (M n) × (M n)) (p : P n x) (e : El n x) : M (n + 1)
  | pi (x : M n) (f : El n x → M n) : M n
inductive P : (n : Nat) → M n → Prop where
  | base : P 0 .base
  | again (n : Nat) (x : M n) (p : P n x) : P n x
def El : (n : Nat) → M n → Type
  | _, .base => Nat
  | _, .node x y h ns p e => El _ x
  | _, .pi x f => (z : El _ x) → El _ (f z)
end
end lower_nat_prod_field_eq_auto_o_dfield_inhabited

namespace upper_ctor_fun_o_auto_mutual_dfield
set_option mumi.mahlo false
mumi_spec
mutual
inductive Ctx : Type where
  | nil : Ctx
  | ext (c : Ctx) (x : M c) : Ctx
inductive M : Ctx → Type where
  | base : M c
  | node (x y : M c) (ns : Nat → M c) (e : El c x) (s : N) : M c
  | wk (x y : M c) : M (.ext c x)
  | pi (x : M c) (f : El c x → M c) : M c
inductive N : Type where
  | stop : N
  | go (m : M .nil) (k : N) : N
def El : (c : Ctx) → M c → Type
  | _, .base => Nat
  | _, .node x y ns e s => El _ x
  | _, .wk x y => El _ y
  | _, .pi x f => (z : El _ x) → El _ (f z)
end
end upper_ctor_fun_o_auto_mutual_dfield

namespace o_carrier_fun_beside_eq_written_big_inhabited
mumi_spec (xfail := [axioms])
mutual
inductive Ctx : Type where
  | nil : Ctx
  | ext (c : Ctx) (x : M c) : Ctx
inductive M : Ctx → Type where
  | base (c : Ctx) : M c
  | node (c : Ctx) (x y : M c) (h : x = y) (ns : Nat → M c) : M c
inductive N : Type 1 where
  | stop : N
  | hold (T : Type) (t : T) (m : M .nil) : N
inductive P : (c : Ctx) → M c → Prop where
  | base (c : Ctx) : P c (.base c)
  | again (c : Ctx) (x : M c) (p : P c x) : P c x
end
end o_carrier_fun_beside_eq_written_big_inhabited

namespace o_nat_prod_field_param_written_mutual
mumi_spec
mutual
inductive M (α : Type u) : Nat → Type u where
  | leaf (i : α) : M α 0
  | base : M α 0
  | node {n : Nat} (x y : M α n) (ns : (M α n) × (M α n)) (p : P α n x) (s : N α) : M α (n + 1)
inductive N (α : Type u) : Type u where
  | stop : N α
  | go (m : M α 0) (k : N α) : N α
inductive P (α : Type u) : (n : Nat) → M α n → Prop where
  | base : P α 0 .base
  | again (n : Nat) (x : M α n) (p : P α n x) : P α n x
end
end o_nat_prod_field_param_written_mutual

namespace lower_o_optlist_free_param_written_big_dfield_inhabited
set_option mumi.mahlo true
set_option maxRecDepth 8000
mumi_spec (simp := [M.rec_node, M.casesOn_node])
mutual
inductive M (α : Type u) : Type u where
  | leaf (i : α) : M α
  | base : M α
  | node (x y : M α) (ns : Option (List (M α))) (e : El α x) : M α
  | pi (x : M α) (f : El α x → M α) : M α
  deriving Inhabited
inductive N (α : Type u) : Type (u + 1) where
  | stop : N α
  | hold (T : Type u) (t : T) (m : M α) : N α
inductive P (α : Type u) : M α → Prop where
  | base : P α .base
  | any (x y : M α) (p : P α x) : P α y
def El (α : Type u) : M α → Type u
  | .leaf i => α
  | .base => PUnit
  | .node x y ns e => El α x
  | .pi x f => (z : El α x) → El α (f z)
end
end lower_o_optlist_free_param_written_big_dfield_inhabited

namespace o_ctor_o_free_eq_auto_none
mumi_spec
mutual
inductive Ctx : Type where
  | nil : Ctx
  | ext (c : Ctx) (x : M c) : Ctx
inductive M : Ctx → Type where
  | base : M c
  | node (x y : M c) (h : x = y) : M c
  | wk (x y : M c) : M (.ext c x)
inductive P : (c : Ctx) → M c → Prop where
  | base : P c .base
  | any (c : Ctx) (x y : M c) (p : P c x) : P c y
end
end o_ctor_o_free_eq_auto_none

namespace upper_carrier_list_o_eq_param_auto_o_dfield
set_option mumi.mahlo false
mumi_spec (simp := [M.rec_node, M.casesOn_node]) (xfail := [axioms])
mutual
inductive Ctx (α : Type u) : Type u where
  | nil : Ctx α
  | ext (c : Ctx α) (x : M α c) : Ctx α
inductive M (α : Type u) : Ctx α → Type u where
  | leaf (i : α) : M α c
  | base : M α c
  | node (x y : M α c) (h : x = y) (ns : List (M α c)) (e : El α c x) : M α c
  | pi (x : M α c) (f : El α c x → M α c) : M α c
def El (α : Type u) : (c : Ctx α) → M α c → Type u
  | _, .leaf i => α
  | _, .base => PUnit
  | _, .node x y h ns e => El α _ x
  | _, .pi x f => (z : El α _ x) → El α _ (f z)
end
end upper_carrier_list_o_eq_param_auto_o_dfield

namespace upper_o_o_field_eq_written_mutual_inhabited
set_option mumi.mahlo false
mumi_spec (xfail := [axioms])
mutual
inductive M : Type where
  | base : M
  | node (x y : M) (h : x = y) (p : P x) (s : N) : M
  | pi (x : M) (f : El x → M) : M
  deriving Inhabited
inductive N : Type where
  | stop : N
  | go (m : M) (k : N) : N
inductive P : M → Prop where
  | base : P .base
  | again (x : M) (p : P x) : P x
def El : M → Type
  | .base => Nat
  | .node x y h p s => El x
  | .pi x f => (z : El x) → El (f z)
end
end upper_o_o_field_eq_written_mutual_inhabited

namespace lower_nat_list_o_auto_big_inhabited
set_option mumi.mahlo true
set_option maxRecDepth 8000
mumi_spec (simp := [M.rec_node, M.casesOn_node])
mutual
inductive M : Nat → Type where
  | base : M 0
  | node (x y : M n) (ns : List (M n)) : M (n + 1)
  | pi (x : M n) (f : El n x → M n) : M n
inductive N : Type 1 where
  | stop : N
  | hold (T : Type) (t : T) (m : M 0) : N
def El : (n : Nat) → M n → Type
  | _, .base => Nat
  | _, .node x y ns => El _ x
  | _, .pi x f => (z : El _ x) → El _ (f z)
end
end lower_nat_list_o_auto_big_inhabited

namespace upper_nat_optlist_beside_eq_param_auto_mutual_dfield
set_option mumi.mahlo false
mumi_spec (simp := [M.rec_node, M.casesOn_node]) (xfail := [axioms])
mutual
inductive M (α : Type u) : Nat → Type u where
  | leaf (i : α) : M α 0
  | base : M α 0
  | node (x y : M α n) (h : x = y) (ns : Option (List (M α n))) (e : El α n x) (s : N α) : M α (n + 1)
  | pi (x : M α n) (f : El α n x → M α n) : M α n
inductive N (α : Type u) : Type u where
  | stop : N α
  | go (m : M α 0) (k : N α) : N α
inductive P (α : Type u) : (n : Nat) → M α n → Prop where
  | base : P α 0 .base
  | again (n : Nat) (x : M α n) (p : P α n x) : P α n x
def El (α : Type u) : (n : Nat) → M α n → Type u
  | _, .leaf i => α
  | _, .base => PUnit
  | _, .node x y h ns e s => El α _ x
  | _, .pi x f => (z : El α _ x) → El α _ (f z)
end
end upper_nat_optlist_beside_eq_param_auto_mutual_dfield

namespace upper_ctor_prod_field_auto_big_dfield_inhabited
set_option mumi.mahlo false
mumi_spec (xfail := [axioms])
mutual
inductive Ctx : Type where
  | nil : Ctx
  | ext (c : Ctx) (x : M c) : Ctx
inductive M : Ctx → Type where
  | base : M c
  | node (x y : M c) (ns : (M c) × (M c)) (p : P c x) (e : El c x) : M c
  | wk (x y : M c) : M (.ext c x)
  | pi (x : M c) (f : El c x → M c) : M c
inductive N : Type 1 where
  | stop : N
  | hold (T : Type) (t : T) (m : M .nil) : N
inductive P : (c : Ctx) → M c → Prop where
  | base : P c .base
  | again (c : Ctx) (x : M c) (p : P c x) : P c x
def El : (c : Ctx) → M c → Type
  | _, .base => Nat
  | _, .node x y ns p e => El _ x
  | _, .wk x y => El _ y
  | _, .pi x f => (z : El _ x) → El _ (f z)
end
end upper_ctor_prod_field_auto_big_dfield_inhabited

namespace lower_o_fun_beside_eq_param_written_none
set_option mumi.mahlo true
set_option maxRecDepth 8000
mumi_spec
mutual
inductive M (α : Type u) : Type u where
  | leaf (i : α) : M α
  | base : M α
  | node (x y : M α) (h : x = y) (ns : Nat → M α) : M α
  | pi (x : M α) (f : El α x → M α) : M α
inductive P (α : Type u) : M α → Prop where
  | base : P α .base
  | again (x : M α) (p : P α x) : P α x
def El (α : Type u) : M α → Type u
  | .leaf i => α
  | .base => PUnit
  | .node x y h ns => El α x
  | .pi x f => (z : El α x) → El α (f z)
end
end lower_o_fun_beside_eq_param_written_none

namespace lower_carrier_optlist_field_param_written_mutual_dfield_inhabited
set_option mumi.mahlo true
set_option maxRecDepth 8000
mumi_spec (simp := [M.rec_node, M.casesOn_node])
mutual
inductive Ctx (α : Type u) : Type u where
  | nil : Ctx α
  | ext (c : Ctx α) (x : M α c) : Ctx α
inductive M (α : Type u) : Ctx α → Type u where
  | leaf (c : Ctx α) (i : α) : M α c
  | base (c : Ctx α) : M α c
  | node (c : Ctx α) (x y : M α c) (ns : Option (List (M α c))) (p : P α c x) (e : El α c x) (s : N α) : M α c
  | pi (c : Ctx α) (x : M α c) (f : El α c x → M α c) : M α c
inductive N (α : Type u) : Type u where
  | stop : N α
  | go (m : M α .nil) (k : N α) : N α
inductive P (α : Type u) : (c : Ctx α) → M α c → Prop where
  | base (c : Ctx α) : P α c (.base c)
  | again (c : Ctx α) (x : M α c) (p : P α c x) : P α c x
def El (α : Type u) : (c : Ctx α) → M α c → Type u
  | _, .leaf c i => α
  | _, .base c => PUnit
  | _, .node c x y ns p e s => El α _ x
  | _, .pi c x f => (z : El α _ x) → El α _ (f z)
end
end lower_carrier_optlist_field_param_written_mutual_dfield_inhabited

namespace lower_ctor_prod_beside_eq_param_written_mutual_dfield_inhabited
set_option mumi.mahlo true
set_option maxRecDepth 8000
mumi_spec
mutual
inductive Ctx (α : Type u) : Type u where
  | nil : Ctx α
  | ext (c : Ctx α) (x : M α c) : Ctx α
inductive M (α : Type u) : Ctx α → Type u where
  | leaf (c : Ctx α) (i : α) : M α c
  | base (c : Ctx α) : M α c
  | node (c : Ctx α) (x y : M α c) (h : x = y) (ns : (M α c) × (M α c)) (e : El α c x) (s : N α) : M α c
  | wk (c : Ctx α) (x y : M α c) : M α (.ext c x)
  | pi (c : Ctx α) (x : M α c) (f : El α c x → M α c) : M α c
inductive N (α : Type u) : Type u where
  | stop : N α
  | go (m : M α .nil) (k : N α) : N α
inductive P (α : Type u) : (c : Ctx α) → M α c → Prop where
  | base (c : Ctx α) : P α c (.base c)
  | again (c : Ctx α) (x : M α c) (p : P α c x) : P α c x
def El (α : Type u) : (c : Ctx α) → M α c → Type u
  | _, .leaf c i => α
  | _, .base c => PUnit
  | _, .node c x y h ns e s => El α _ x
  | _, .wk c x y => El α _ y
  | _, .pi c x f => (z : El α _ x) → El α _ (f z)
end
end lower_ctor_prod_beside_eq_param_written_mutual_dfield_inhabited

namespace upper_carrier_prod_free_param_auto_big
set_option mumi.mahlo false
mumi_spec (xfail := [axioms])
mutual
inductive Ctx (α : Type u) : Type u where
  | nil : Ctx α
  | ext (c : Ctx α) (x : M α c) : Ctx α
inductive M (α : Type u) : Ctx α → Type u where
  | leaf (i : α) : M α c
  | base : M α c
  | node (x y : M α c) (ns : (M α c) × (M α c)) : M α c
  | pi (x : M α c) (f : El α c x → M α c) : M α c
inductive N (α : Type u) : Type (u + 1) where
  | stop : N α
  | hold (T : Type u) (t : T) (m : M α .nil) : N α
inductive P (α : Type u) : (c : Ctx α) → M α c → Prop where
  | base : P α c .base
  | any (c : Ctx α) (x y : M α c) (p : P α c x) : P α c y
def El (α : Type u) : (c : Ctx α) → M α c → Type u
  | _, .leaf i => α
  | _, .base => PUnit
  | _, .node x y ns => El α _ x
  | _, .pi x f => (z : El α _ x) → El α _ (f z)
end
end upper_carrier_prod_free_param_auto_big

namespace o_o_list_beside_eq_written_mutual_inhabited
mumi_spec (simp := [M.rec_node, M.rec_2_cons, M.casesOn_node])
mutual
inductive M : Type where
  | base : M
  | node (x y : M) (h : x = y) (ns : List M) (s : N) : M
  deriving Inhabited
inductive N : Type where
  | stop : N
  | go (m : M) (k : N) : N
inductive P : M → Prop where
  | base : P .base
  | again (x : M) (p : P x) : P x
end
end o_o_list_beside_eq_written_mutual_inhabited

namespace upper_nat_fun_free_eq_auto_mutual_dfield_inhabited
set_option mumi.mahlo false
mumi_spec (xfail := [axioms])
mutual
inductive M : Nat → Type where
  | base : M 0
  | node (x y : M n) (h : x = y) (ns : Nat → M n) (e : El n x) (s : N) : M (n + 1)
  | pi (x : M n) (f : El n x → M n) : M n
inductive N : Type where
  | stop : N
  | go (m : M 0) (k : N) : N
inductive P : (n : Nat) → M n → Prop where
  | base : P 0 .base
  | any (n : Nat) (x y : M n) (p : P n x) : P n y
def El : (n : Nat) → M n → Type
  | _, .base => Nat
  | _, .node x y h ns e s => El _ x
  | _, .pi x f => (z : El _ x) → El _ (f z)
end
end upper_nat_fun_free_eq_auto_mutual_dfield_inhabited

namespace upper_nat_o_o_param_auto_o_inhabited
set_option mumi.mahlo false
mumi_spec
mutual
inductive M (α : Type u) : Nat → Type u where
  | leaf (i : α) : M α 0
  | base : M α 0
  | node (x y : M α n) : M α (n + 1)
  | pi (x : M α n) (f : El α n x → M α n) : M α n
def El (α : Type u) : (n : Nat) → M α n → Type u
  | _, .leaf i => α
  | _, .base => PUnit
  | _, .node x y => El α _ x
  | _, .pi x f => (z : El α _ x) → El α _ (f z)
end
end upper_nat_o_o_param_auto_o_inhabited

namespace lower_o_prod_o_eq_written_big
set_option mumi.mahlo true
set_option maxRecDepth 8000
mumi_spec
mutual
inductive M : Type where
  | base : M
  | node (x y : M) (h : x = y) (ns : M × M) : M
  | pi (x : M) (f : El x → M) : M
inductive N : Type 1 where
  | stop : N
  | hold (T : Type) (t : T) (m : M) : N
def El : M → Type
  | .base => Nat
  | .node x y h ns => El x
  | .pi x f => (z : El x) → El (f z)
end
end lower_o_prod_o_eq_written_big

namespace upper_ctor_fun_field_eq_written_big_dfield
set_option mumi.mahlo false
mumi_spec (xfail := [types, sizeOf, rec, recOn, casesOn, axioms])
mutual
inductive Ctx : Type where
  | nil : Ctx
  | ext (c : Ctx) (x : M c) : Ctx
inductive M : Ctx → Type where
  | base (c : Ctx) : M c
  | node (c : Ctx) (x y : M c) (h : x = y) (ns : Nat → M c) (p : P c x) (e : El c x) : M c
  | wk (c : Ctx) (x y : M c) : M (.ext c x)
  | pi (c : Ctx) (x : M c) (f : El c x → M c) : M c
inductive N : Type 1 where
  | stop : N
  | hold (T : Type) (t : T) (m : M .nil) : N
inductive P : (c : Ctx) → M c → Prop where
  | base (c : Ctx) : P c (.base c)
  | again (c : Ctx) (x : M c) (p : P c x) : P c x
def El : (c : Ctx) → M c → Type
  | _, .base c => Nat
  | _, .node c x y h ns p e => El _ x
  | _, .wk c x y => El _ y
  | _, .pi c x f => (z : El _ x) → El _ (f z)
end
end upper_ctor_fun_field_eq_written_big_dfield

namespace upper_carrier_list_field_param_auto_big_dfield_inhabited
set_option mumi.mahlo false
mumi_spec (simp := [M.rec_node, M.casesOn_node]) (xfail := [axioms])
mutual
inductive Ctx (α : Type u) : Type u where
  | nil : Ctx α
  | ext (c : Ctx α) (x : M α c) : Ctx α
inductive M (α : Type u) : Ctx α → Type u where
  | leaf (i : α) : M α c
  | base : M α c
  | node (x y : M α c) (ns : List (M α c)) (p : P α c x) (e : El α c x) : M α c
  | pi (x : M α c) (f : El α c x → M α c) : M α c
inductive N (α : Type u) : Type (u + 1) where
  | stop : N α
  | hold (T : Type u) (t : T) (m : M α .nil) : N α
inductive P (α : Type u) : (c : Ctx α) → M α c → Prop where
  | base : P α c .base
  | again (c : Ctx α) (x : M α c) (p : P α c x) : P α c x
def El (α : Type u) : (c : Ctx α) → M α c → Type u
  | _, .leaf i => α
  | _, .base => PUnit
  | _, .node x y ns p e => El α _ x
  | _, .pi x f => (z : El α _ x) → El α _ (f z)
end
end upper_carrier_list_field_param_auto_big_dfield_inhabited

namespace upper_ctor_optlist_o_eq_param_written_big_dfield
set_option mumi.mahlo false
mumi_spec (simp := [M.rec_node, M.casesOn_node]) (xfail := [axioms])
mutual
inductive Ctx (α : Type u) : Type u where
  | nil : Ctx α
  | ext (c : Ctx α) (x : M α c) : Ctx α
inductive M (α : Type u) : Ctx α → Type u where
  | leaf (c : Ctx α) (i : α) : M α c
  | base (c : Ctx α) : M α c
  | node (c : Ctx α) (x y : M α c) (h : x = y) (ns : Option (List (M α c))) (e : El α c x) : M α c
  | wk (c : Ctx α) (x y : M α c) : M α (.ext c x)
  | pi (c : Ctx α) (x : M α c) (f : El α c x → M α c) : M α c
inductive N (α : Type u) : Type (u + 1) where
  | stop : N α
  | hold (T : Type u) (t : T) (m : M α .nil) : N α
def El (α : Type u) : (c : Ctx α) → M α c → Type u
  | _, .leaf c i => α
  | _, .base c => PUnit
  | _, .node c x y h ns e => El α _ x
  | _, .wk c x y => El α _ y
  | _, .pi c x f => (z : El α _ x) → El α _ (f z)
end
end upper_ctor_optlist_o_eq_param_written_big_dfield

end MumiTests.Grid
