import MumiTests.Spec.Harness

/-!
# A nesting beside a carrier apart, and a nesting's names in their places

A nested occurrence in a block whose carriers are at several universes: the carrier one up is
declared apart, as the encoding declares a component at a time, and the block's recursor is
still the one recursion over all of it, the nesting's motive after the carriers'.

A nested occurrence's arguments name what is bound where it stands: a field of another
constructor named the same, at another type, is no matter (`n : Nat` in `node`, `n : N` in
`go`).
-/

namespace MumiTests.IRNestedApart

namespace Upper
set_option mumi.mahlo false

namespace Apart
mumi_spec (simp := [M.rec_node, M.casesOn_node])
mutual
inductive M : Type where
  | base : M
  | node (ns : List M) : M
  | pi (x : M) (f : El x → M) : M
inductive N : Type 1 where
  | stop : N
  | hold (T : Type) (t : T) (m : M) : N
def El : M → Type
  | .base => Nat
  | .node ns => Unit
  | .pi x f => (z : El x) → El (f z)
end
/-- info: @M.rec : {motive_1 : M → Sort u_1} →
  {motive_2 : N → Sort u_1} →
    {motive_3 : List M → Sort u_1} →
      motive_1 M.base →
        ((ns : List M) → motive_3 ns → motive_1 (M.node ns)) →
          ((x : M) → (f : El x → M) → motive_1 x → ((a : El x) → motive_1 (f a)) → motive_1 (x.pi f)) →
            motive_2 N.stop →
              ((T : Type) → (t : T) → (m : M) → motive_1 m → motive_2 (N.hold T t m)) →
                motive_3 [] →
                  ((head : M) → (tail : List M) → motive_1 head → motive_3 tail → motive_3 (head :: tail)) →
                    (t : M) → motive_1 t -/
#guard_msgs in #check @M.rec
def size : M → Nat
  | .base => 1
  | .node ns => ns.length + 1
  | .pi x _ => size x + 1
example : size (.node [.base, .base]) = 3 := by rfl
example : N.hold Nat 3 .base ≠ N.stop := by simp
end Apart

namespace Clash
mumi_spec (simp := [M.rec_node, M.casesOn_node])
mutual
inductive M : Nat → Type where
  | base : M 0
  | node (x : M n) (ns : List (M n)) : M (n + 1)
  | pi (x : M n) (f : El n x → M n) : M n
inductive N : Type where
  | stop : N
  | go (m : M 0) (n : N) : N
def El : (n : Nat) → M n → Type
  | _, .base => Nat
  | _, .node x ns => El _ x
  | _, .pi x f => (z : El _ x) → El _ (f z)
end
end Clash
end Upper

namespace Lower
set_option mumi.mahlo true
set_option maxRecDepth 8000

namespace Apart
mumi_spec (simp := [M.rec_node, M.casesOn_node])
mutual
inductive M : Type where
  | base : M
  | node (ns : List M) : M
  | pi (x : M) (f : El x → M) : M
inductive N : Type 1 where
  | stop : N
  | hold (T : Type) (t : T) (m : M) : N
def El : M → Type
  | .base => Nat
  | .node ns => Unit
  | .pi x f => (z : El x) → El (f z)
end
end Apart

namespace Clash
mumi_spec (simp := [M.rec_node, M.casesOn_node])
mutual
inductive M : Nat → Type where
  | base : M 0
  | node (x : M n) (ns : List (M n)) : M (n + 1)
  | pi (x : M n) (f : El n x → M n) : M n
inductive N : Type where
  | stop : N
  | go (m : M 0) (n : N) : N
def El : (n : Nat) → M n → Type
  | _, .base => Nat
  | _, .node x ns => El _ x
  | _, .pi x f => (z : El _ x) → El _ (f z)
end
end Clash
end Lower

end MumiTests.IRNestedApart
