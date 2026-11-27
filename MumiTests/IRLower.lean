import Mumi

/-!
# The baseline, at the universe written

`IRUpper.lean`'s block on the reflection axiom, where the carrier stays in the
universe it was written at.  Written out by hand, as a reader's first stop.
-/

set_option autoImplicit false
set_option mumi.mahlo true
set_option maxRecDepth 4000

namespace IRLower
universe u

mutual
  inductive U (A : Type u) : Type u where
    | base : U A
    | pi (a : U A) (b : El A a → U A) : U A
  def El (A : Type u) : U A → Type u
    | .base => A
    | .pi a b => (x : El A a) → El A (b x)
end

/--
info: @U.rec : {A : Type u_2} →
  {motive : U A → Sort u_1} →
    motive U.base →
      ((a : U A) → (b : El A a → U A) → motive a → ((a_1 : El A a) → motive (b a_1)) → motive (a.pi b)) →
        (t : U A) → motive t
-/
#guard_msgs in
#check @U.rec

example (A : Type u) : Type u := U A
-- since the kernel renovation (lean4#13851) a stage is built by `Acc.rec'`, which unfolds only by
-- equation: a decoder is what its clause says by its equation, not by `rfl`
example (A : Type u) : El A .base = A := El_base A
example (A : Type u) (a : U A) (b : El A a → U A) :
    El A (U.pi a b) = ((x : El A a) → El A (b x)) := El_pi A a b

example : Type 1 := U Type
example : El Type .base = Type := by simp
example : El (Type 3) .base = Type 3 := by simp

-- closed values decode by the equations, nested in the domain and in the codomain
example : El Nat (.pi .base (fun _ => .base)) = (Nat → Nat) := by simp
example : El Nat (.pi (.pi .base fun _ => .base) fun _ => .base) = ((Nat → Nat) → Nat) := by simp
example : El Nat (.pi .base fun _ => .pi .base fun _ => .base) = (Nat → Nat → Nat) := by simp
example : El Nat (.pi .base (fun _ => .base)) = (Nat → Nat) := by rw [El_pi, El_base]

-- a value at a decoder's output is cast along its equation
def inhabit (A : Type u) (a₀ : A) (a : U A) : El A a :=
  U.rec (cast (El_base A).symm a₀) (fun a b _ ih => cast (El_pi A a b).symm fun x => ih x) a

example (A : Type u) (a₀ : A) : cast (El_base A) (inhabit A a₀ .base) = a₀ := by simp [inhabit]
example (A : Type u) (a₀ : A) (a : U A) (b : El A a → U A) (x : El A a) :
    cast (El_pi A a b) (inhabit A a₀ (.pi a b)) x = inhabit A a₀ (b x) := by simp [inhabit]

-- what is defined through the recursor runs: a value is its arguments at run time, and a cast
-- is nothing there
/-- info: 7 -/
#guard_msgs in
#eval cast (El_base Nat) (inhabit Nat 7 .base)

/-- info: 7 -/
#guard_msgs in
#eval (cast (by rw [El_pi, El_base] : El Nat (.pi .base fun _ => .base) = (Nat → Nat))
  (inhabit Nat 7 (.pi .base fun _ => .base))) 42

def top (A : Type u) (a : U A) : Bool :=
  match U._ir_view A a with
  | .base => true
  | .pi _ _ => false

/-- info: false -/
#guard_msgs in
#eval top Nat (.pi .base fun _ => .base)

example (A : Type u) : top A .base = true := by simp [top]
example (A : Type u) (a : U A) (b : El A a → U A) : top A (.pi a b) = false := by simp [top]
example (A : Type u) (a : U A) : True := by induction a <;> trivial
example (A : Type u) (a : U A) : True := by cases a <;> trivial

/-! ## Closed recursion, by its rules

Since the kernel renovation the recursion takes a step only by its rule (`U.rec_pi`), so a closed
value's recursion is computed by `simp`, not by `rfl` or `decide`; compiled, it runs. -/

def depth (A : Type u) : U A → Nat := U.rec 0 (fun _ _ da _ => da + 1)

example : depth Nat (.pi (.pi (.pi .base fun _ => .base) fun _ => .base) fun _ => .base) = 3 := by
  simp [depth]

/-- info: 3 -/
#guard_msgs in
#eval depth Nat (.pi (.pi (.pi .base fun _ => .base) fun _ => .base) fun _ => .base)

-- through a function-valued field, at a point the recursion computes
def depthAt (A : Type u) (a₀ : A) : U A → Nat :=
  U.rec 0 (fun a _ _ db => db (inhabit A a₀ a) + 1)

def branchy : U Nat :=
  .pi .base (fun n => if cast (El_base Nat) n = 0 then .pi .base (fun _ => .base) else .base)

example : depthAt Nat 0 branchy = 2 := by simp [depthAt, branchy, inhabit]
example : depthAt Nat 5 branchy = 1 := by simp [depthAt, branchy, inhabit]
example : depthAt Nat 0 (.pi .base fun _ => .base) = 1 := by simp [depthAt]

/-- info: 2 -/
#guard_msgs in
#eval depthAt Nat 0 branchy


end IRLower
