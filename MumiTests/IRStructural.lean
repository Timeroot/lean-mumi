import MumiTests.Spec.Harness

/-!
# Structural recursion over a carrier of an induction-recursion

One universe up, a carrier with no indices is a structure `X._sub` with a `brecOn`
built from its recursor, so a definition by `match` over it is structural: it
unfolds by `rfl`, `decide` computes with it, and it takes no axiom.  In a block with
a nesting the recursor is the one over the copies, which reduces at a constructor
with a nested field; the `match` there does where the nested field is closed.
-/

namespace MumiTests.IRStructural
set_option mumi.mahlo false

namespace One
mumi_spec
mutual
inductive U : Type where
  | nat : U
  | pi (a : U) (b : El a → U) : U
def El : U → Type
  | .nat => Nat
  | .pi a b => (x : El a) → El (b x)
end

def depth : U → Nat
  | .nat => 0
  | .pi a _ => depth a + 1
termination_by structural u => u

example : depth (.pi .nat fun _ => .nat) = 1 := rfl
example : depth (.pi .nat fun _ => .nat) = 1 := by decide
example (a b) : depth (.pi a b) = depth a + 1 := rfl

/-- info: 'MumiTests.IRStructural.One.depth' does not depend on any axioms -/
#guard_msgs in
#print axioms depth

/-- Under a binder, and into a type. -/
def Path : U → Type
  | .nat => Unit
  | .pi a b => Path a ⊕ ((x : El a) × Path (b x))

example (a b) : Path (.pi a b) = (Path a ⊕ ((x : El a) × Path (b x))) := rfl

/-- info: 2 -/
#guard_msgs in
#eval depth (.pi (.pi .nat fun _ => .nat) fun _ => .nat)
end One

namespace Two
mumi_spec
mutual
inductive U : Type where
  | nat : U
  | pi (a : U) (b : El a → U) : U
  | of (v : V) : U
inductive V : Type where
  | v (a : U) : V
  | w (v : V) : V
def El : U → Type
  | .nat => Nat
  | .pi a b => (x : El a) → El (b x)
  | .of v => Ev v
def Ev : V → Type
  | .v a => El a
  | .w v => Ev v
end
def d : U → Nat
  | .nat => 0
  | .pi a _ => d a + 1
  | .of _ => 5
example (a b) : d (.pi a b) = d a + 1 := rfl
def e : V → Nat
  | .v _ => 0
  | .w v => e v + 1
example (v) : e (.w v) = e v + 1 := rfl

/-- info: 'MumiTests.IRStructural.Two.d' does not depend on any axioms -/
#guard_msgs in
#print axioms d

-- over both at once it is not: each carrier is a structure by itself to Lean
mutual
def d' : U → Nat
  | .nat => 0
  | .pi a _ => d' a + 1
  | .of v => e' v
def e' : V → Nat
  | .v a => d' a
  | .w v => e' v + 1
end

example (a b) : d' (.pi a b) = d' a + 1 := by simp [d']

#guard_msgs (drop error) in
example (a b) : d' (.pi a b) = d' a + 1 := rfl
end Two

namespace WithP
mumi_spec
mutual
inductive U (α : Type) : Type where
  | nat (x : α) : U α
  | pi (a : U α) (h : Ok α a) (b : El α a → U α) : U α
inductive Ok (α : Type) : U α → Prop where
  | nat (x : α) : Ok α (.nat x)
def El (α : Type) : U α → Type
  | .nat _ => Nat
  | .pi a _ b => (x : El α a) → El α (b x)
end
def d : U α → Nat
  | .nat _ => 0
  | .pi a _ _ => d a + 1
example (a : U α) (h b) : d (.pi a h b) = d a + 1 := rfl

/-- info: 'MumiTests.IRStructural.WithP.d' does not depend on any axioms -/
#guard_msgs in
#print axioms d
end WithP

namespace Nest
mumi_spec (simp := [U.rec_node, U.casesOn_node])
mutual
inductive U : Type where
  | leaf : U
  | node (cs : List U) (u : U) : U
def El : U → Type
  | .leaf => Nat
  | .node cs _ => Els cs
def Els : List U → Type
  | [] => Unit
  | c :: cs => El c × Els cs
end
def d : U → Nat
  | .leaf => 0
  | .node _ u => d u + 1

/-- info: 'MumiTests.IRStructural.Nest.d' does not depend on any axioms -/
#guard_msgs in
#print axioms d

example : d (.node [.leaf] (.node [] .leaf)) = 2 := rfl
example : d (.node [.leaf] (.node [] .leaf)) = 2 := by decide
example (u) : d (.node [] u) = d u + 1 := rfl
example (cs u) : d (.node cs u) = d u + 1 := by simp [d]

-- through the nesting it is not: Lean finds `U` and `List U` in no one group
mutual
def size : U → Nat
  | .leaf => 1
  | .node cs u => sizes cs + size u
def sizes : List U → Nat
  | [] => 0
  | c :: cs => size c + sizes cs
end

example : size (.node [.leaf] (.node [] .leaf)) = 2 := by simp [size, sizes]
example : size (.node [.leaf] (.node [] .leaf)) = 2 := by decide +kernel
end Nest

end MumiTests.IRStructural
