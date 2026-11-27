import MumiTests.Spec.Harness

/-!
# Decoder equations as Lean's own are written

A decoder's equations may be written as a `def`'s are, and are read into the
one equation per constructor the induction-recursion frontends take
(`Mumi.IndRec.flattenEquations`): a catch-all covers every constructor no
earlier equation does; several equations of a constructor, or a nested pattern
on a field of no carrier type, become one equation whose right side is a
`match`; a termination annotation is accepted and says nothing, a decoder being
structural by construction; and a clause may read any field's decoder, earlier
or later.  A field of carrier type is read only through decoders, so a nested
pattern on one is refused.  Each holds in both modes.
-/

set_option autoImplicit false

namespace CatchAll
mumi_spec
mutual
inductive U : Type where
  | nat : U
  | bool : U
  | pi (a : U) (b : El a → U) : U
def El : U → Type
  | .pi a b => (x : El a) → El (b x)
  | _ => Nat
end
example : El .bool = Nat := rfl
example (a : U) (b : El a → U) : El (.pi a b) = ((x : El a) → El (b x)) := rfl
end CatchAll

namespace Nested
mumi_spec
mutual
inductive U : Type where
  | fin (n : Nat) : U
  | pi (a : U) (b : El a → U) : U
def El : U → Type
  | .fin 0 => Empty
  | .fin (n+1) => Fin (n+1)
  | .pi a b => (x : El a) → El (b x)
end
example : El (.fin 0) = Empty := rfl
example : El (.fin 3) = Fin 3 := rfl
end Nested

namespace Later
mumi_spec
mutual
inductive U : Type where
  | nat : U
  | pair (a b : U) : U
def El : U → Type
  | .nat => Nat
  | .pair a b => El b × El a
termination_by structural u => u
end
example (a b : U) : El (.pair a b) = (El b × El a) := rfl
end Later

namespace Indexed
mumi_spec
mutual
inductive T : Nat → Type where
  | leaf (n : Nat) : T n
  | twice (n : Nat) (k : Nat) (t : T n) : T (n + 1)
def V : (n : Nat) → T n → Type
  | _, .twice _ 0 t => V _ t
  | _, .twice n (k+1) t => V n t × Fin (k+1)
  | _, _ => Unit
end
example (n : Nat) : V n (.leaf n) = Unit := rfl
end Indexed

namespace IndexedL
set_option mumi.mahlo true
mumi_spec
mutual
inductive T : Nat → Type where
  | leaf (n : Nat) : T n
  | twice (n : Nat) (k : Nat) (t : T n) : T (n + 1)
def V : (n : Nat) → T n → Type
  | _, .twice _ 0 t => V _ t
  | _, .twice n (k+1) t => V n t × Fin (k+1)
  | _, _ => Unit
end
end IndexedL

namespace NestedL
set_option mumi.mahlo true
mumi_spec
mutual
inductive U : Type where
  | fin (n : Nat) : U
  | pi (a : U) (b : El a → U) : U
def El : U → Type
  | .fin 0 => Empty
  | .fin (n+1) => Fin (n+1)
  | .pi a b => (x : El a) → El (b x)
end
example : El (.fin 3) = Fin 3 := by simp
end NestedL

namespace Refused
/-- error: A field of carrier type is read only through decoders: its pattern is a name or `_` -/
#guard_msgs in
mutual
inductive U : Type where
  | nat : U
  | pi (a : U) (b : El a → U) : U
def El : U → Type
  | .pi .nat b => Nat
  | _ => Nat
end
end Refused
