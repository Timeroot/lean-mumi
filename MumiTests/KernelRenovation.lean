/-!
# What the kernel renovation (lean4#14977) changes under Mumi

On nightly-2026-11-26: a recursive predicate does not eliminate into data (lean4#13851), and a
proof that is a definition is not unfolded to a constructor for a recursor's iota rule: the
large-eliminating predicate below computes at its constructor and not at a definition of it.
This is what `MumiTests/IndInd.lean`'s `Sub.tag` meets, `Sub.id` being `Sub._ind.id` by definition.
-/

namespace MumiTests.KernelRenovation
set_option linter.defProp false

/--
error: Type mismatch
  Nat
has type
  Type
of sort `Type 1` but is expected to have type
  Prop
of sort `Type`
-/
#guard_msgs in
noncomputable def accDepth {n : Nat} (h : Acc (· < ·) n) : Nat :=
  Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 0) h

inductive P : Nat → Nat → Prop where
  | mk (n : Nat) : P 0 n

def P.mk' (n : Nat) : P 0 n := P.mk n

noncomputable def P.get {m n} (h : P m n) : Nat := P.rec (motive := fun _ _ _ => Nat) (fun k => k) h

example : (P.mk 3).get = 3 := rfl

/--
error: Type mismatch
  rfl
has type
  ?m.8 = ?m.8
but is expected to have type
  ⋯.get = 3
-/
#guard_msgs in
example : (P.mk' 3).get = 3 := rfl

example : (P.mk' 3).get = 3 := by unfold P.mk'; rfl

end MumiTests.KernelRenovation
