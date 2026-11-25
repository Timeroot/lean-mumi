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

-- over both at once, by one group as Lean's mutual inductives are
mutual
def d' : U → Nat
  | .nat => 0
  | .pi a _ => d' a + 1
  | .of v => e' v
termination_by structural u => u
def e' : V → Nat
  | .v a => d' a
  | .w v => e' v + 1
termination_by structural v => v
end

example (a b) : d' (.pi a b) = d' a + 1 := rfl
example (v) : d' (.of v) = e' v := rfl
example : d' (.of (.w (.v (.pi .nat fun _ => .nat)))) = 2 := by decide

/-- info: 'MumiTests.IRStructural.Two.d'' does not depend on any axioms -/
#guard_msgs in
#print axioms d'
end Two

/-! Three carriers, with parameters, a function field into each, and a `Prop` member beside them. -/
namespace Three
mumi_spec
mutual
inductive A (α : Type) : Type where
  | a (x : α) : A α
  | ab (b : B α) (h : Ok α b) : A α
inductive B (α : Type) : Type where
  | b (f : Nat → C α) : B α
  | ba (a : A α) (f : Ea α a → A α) : B α
inductive C (α : Type) : Type where
  | nil : C α
  | c (a : A α) (b : B α) (c : C α) : C α
inductive Ok (α : Type) : B α → Prop where
  | ok (b : B α) : Ok α b
def Ea (α : Type) : A α → Type
  | .a _ => Nat
  | .ab b _ => Eb α b
def Eb (α : Type) : B α → Type
  | .b f => Ec α (f 0)
  | .ba a _ => Ea α a
def Ec (α : Type) : C α → Type
  | .nil => Unit
  | .c a _ c => Ea α a × Ec α c
end
mutual
def sa : A α → Nat
  | .a _ => 1
  | .ab b _ => sb b + 1
termination_by structural x => x
def sb : B α → Nat
  | .b f => sc (f 0) + sc (f 1)
  | .ba a _ => sa a
termination_by structural x => x
def sc : C α → Nat
  | .nil => 0
  | .c a b c => sa a + sb b + sc c
termination_by structural x => x
end
example (b : B α) (h) : sa (.ab b h) = sb b + 1 := rfl
example (f : Nat → C α) : sb (.b f) = sc (f 0) + sc (f 1) := rfl
example (a : A α) (b c) : sc (.c a b c) = sa a + sb b + sc c := rfl
example : sc (.c (.a 3) (.ba (.a 2) fun _ => .a 1) .nil) = 2 := by decide

/-- info: 'MumiTests.IRStructural.Three.sa' does not depend on any axioms -/
#guard_msgs in
#print axioms sa

/-- info: 2 -/
#guard_msgs in
#eval sc (.c (.a 3) (.ba (.a 2) fun _ => .a 1) .nil)

-- two of the three, and two functions on one
mutual
def ta : A α → Nat
  | .a _ => 1
  | .ab b _ => tb b + 1
termination_by structural x => x
def tb : B α → Nat
  | .b _ => 0
  | .ba a _ => ta' a + ta a
termination_by structural x => x
def ta' : A α → Nat
  | .a _ => 2
  | .ab b _ => tb b
termination_by structural x => x
end
example (a : A α) (f) : tb (.ba a f) = ta' a + ta a := rfl
end Three

/-! Five, in a ring. -/
namespace Five
mumi_spec
mutual
inductive A : Type where
  | z : A
  | s (x : B) : A
inductive B : Type where
  | s (x : C) : B
inductive C : Type where
  | z : C
  | s (x : D) : C
inductive D : Type where
  | s (x : E) (f : Ee x → A) : D
inductive E : Type where
  | s (x : A) : E
def Ee : E → Type
  | .s _ => Nat
end
mutual
def fa : A → Nat
  | .z => 0
  | .s x => fb x + 1
termination_by structural x => x
def fb : B → Nat
  | .s x => fc x
termination_by structural x => x
def fc : C → Nat
  | .z => 0
  | .s x => fd x
termination_by structural x => x
def fd : D → Nat
  | .s x _ => fe x
termination_by structural x => x
def fe : E → Nat
  | .s x => fa x
termination_by structural x => x
end
example (x : B) : fa (.s x) = fb x + 1 := rfl
example (x : E) (f) : fd (.s x f) = fe x := rfl
example : fa (.s (.s (.s (.s (.s .z) fun _ => .z)))) = 1 := by decide
end Five

/-! Two carriers of which one is indexed: the other keeps its own recursion. -/
namespace OneIndexed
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
def d : U → Nat
  | .nat => 0
  | .pi a _ => d a + 1
  | .of _ => 5
example (a b) : d (.pi a b) = d a + 1 := rfl
end OneIndexed

/-! Two carriers beside a nesting. -/
namespace TwoNest
mumi_spec (simp := [U.rec_node, U.casesOn_node])
mutual
inductive U : Type where
  | leaf : U
  | node (cs : List U) (v : V) : U
inductive V : Type where
  | v (u : U) (f : El u → V) : V
  | nil : V
def El : U → Type
  | .leaf => Nat
  | .node cs _ => Els cs
def Els : List U → Type
  | [] => Unit
  | c :: cs => El c × Els cs
end
mutual
def d : U → Nat
  | .leaf => 0
  | .node _ v => e v + 1
termination_by structural u => u
def e : V → Nat
  | .v u _ => d u
  | .nil => 0
termination_by structural v => v
end
example (u f) : e (.v u f) = d u := rfl
example (v) : d (.node [] v) = e v + 1 := rfl
example : d (.node [.leaf] (.v .leaf fun _ => .nil)) = 1 := by decide

/-- info: 'MumiTests.IRStructural.TwoNest.d' does not depend on any axioms -/
#guard_msgs in
#print axioms d
end TwoNest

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
