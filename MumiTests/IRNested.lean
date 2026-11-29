import MumiTests.Spec.Harness

/-!
# Nested occurrences in an IR block

A carrier may occur nested in another inductive type, `(fs : List U)`, and a
decoder may recurse over that type, with Lean's own patterns.  What the block
gets is what Lean gives a nested inductive: the constructor takes the original
`List U`, the decoder is over `List U`, `U.rec` has a motive for `List U` with
cases for `[]` and `::`, and `U.rec_1` enters the same recursion at a list.

Underneath, the kernel sees a copy of `List` specialised to `U`, as it does for
any nested inductive.  A value stores the copy, so the recursor's rule at the
nested constructor itself, `U.rec … (U.tuple fs)`, holds as the equation
`U.rec_tuple`, and by `rfl` once `fs` is closed; every other rule, and every
decoder equation, is `rfl`.  `mumi_spec` checks all of it, the nested rules
named; what follows each block is what that leaves out.
-/

set_option autoImplicit false

namespace Codes
set_option mumi.mahlo false

mumi_spec (simp := [U.rec_tuple, U.rec_opt, U.casesOn_tuple, U.casesOn_opt])
mutual
inductive U : Type where
  | nat : U
  | tuple (fs : List U) : U
  | opt (o : Option U) : U
  | pi (a : U) (b : El a → U) : U
def El : U → Type
  | .nat => Nat
  | .tuple fs => Els fs
  | .opt o => Elo o
  | .pi a b => (x : El a) → El (b x)
def Els : List U → Type
  | [] => Unit
  | a :: as => El a × Els as
def Elo : Option U → Type
  | none => Unit
  | some a => El a
end

-- the decoders compute at a closed value
example : El (.tuple [.nat, .opt (some .nat)]) = (Nat × Nat × Unit) := rfl

def size : U → Nat :=
  U.rec (motive_2 := fun _ => Nat) (motive_3 := fun _ => Nat)
    1 (fun _ ih => ih + 1) (fun _ ih => ih + 1) (fun _ _ ih _ => ih + 1)
    0 (fun _ _ ih ihs => ih + ihs) 0 (fun _ ih => ih)
def sizes : List U → Nat :=
  U.rec_1 (motive_1 := fun _ => Nat) (motive_3 := fun _ => Nat)
    1 (fun _ ih => ih + 1) (fun _ ih => ih + 1) (fun _ _ ih _ => ih + 1)
    0 (fun _ _ ih ihs => ih + ihs) 0 (fun _ ih => ih)

-- the rules at every constructor but the nested one are `rfl`
example (a : U) (b : El a → U) : size (.pi a b) = size a + 1 := rfl
example (a : U) (as : List U) : sizes (a :: as) = size a + sizes as := rfl
example : sizes [] = 0 := rfl
-- the nested one is an equation, and `rfl` at a closed list
example (fs : List U) : size (.tuple fs) = sizes fs + 1 := by
  simp only [size, sizes, U.rec_tuple]
example : size (.tuple [.nat, .nat]) = 3 := rfl

/-- info: 4 -/
#guard_msgs in
#eval size (.tuple [.nat, .opt (some .nat)])

example (t : U) : True := by cases t <;> trivial

end Codes

namespace CodesLower
set_option mumi.mahlo true
set_option maxRecDepth 8000

mumi_spec (simp := [U.rec_tuple, U.rec_opt, U.casesOn_tuple, U.casesOn_opt])
mutual
inductive U : Type where
  | nat : U
  | tuple (fs : List U) : U
  | opt (o : Option U) : U
  | pi (a : U) (b : El a → U) : U
def El : U → Type
  | .nat => Nat
  | .tuple fs => Els fs
  | .opt o => Elo o
  | .pi a b => (x : El a) → El (b x)
def Els : List U → Type
  | [] => Unit
  | a :: as => El a × Els as
def Elo : Option U → Type
  | none => Unit
  | some a => El a
end

def size : U → Nat :=
  U.rec (motive_2 := fun _ => Nat) (motive_3 := fun _ => Nat)
    1 (fun _ ih => ih + 1) (fun _ ih => ih + 1) (fun _ _ ih _ => ih + 1)
    0 (fun _ _ ih ihs => ih + ihs) 0 (fun _ ih => ih)
def sizes : List U → Nat :=
  U.rec_1 (motive_1 := fun _ => Nat) (motive_3 := fun _ => Nat)
    1 (fun _ ih => ih + 1) (fun _ ih => ih + 1) (fun _ _ ih _ => ih + 1)
    0 (fun _ _ ih ihs => ih + ihs) 0 (fun _ ih => ih)

example (a : U) (b : El a → U) : size (.pi a b) = size a + 1 := by simp [size]
example (a : U) (as : List U) : sizes (a :: as) = size a + sizes as := rfl
example (fs : List U) : size (.tuple fs) = sizes fs + 1 := by
  simp only [size, sizes, U.rec_tuple]

/-- info: 4 -/
#guard_msgs in
#eval size (.tuple [.nat, .opt (some .nat)])

end CodesLower

/-! ## Parameters, nesting within nesting, several arguments -/

namespace Shapes
set_option mumi.mahlo false

-- one motive per nested application, in the order they are met: the inner
-- `Option (U α)` last
mumi_spec (simp := [U.rec_tuple, U.casesOn_tuple])
mutual
inductive U (α : Type) : Type where
  | atom (a : α) : U α
  | tuple (fs : List (Option (U α))) : U α
  | pair (p : U α × U α) : U α
def El (α : Type) : U α → Type
  | .atom a => α
  | .tuple fs => Elss α fs
  | .pair p => Elp α p
def Elss (α : Type) : List (Option (U α)) → Type
  | [] => Unit
  | o :: os => Elo α o × Elss α os
def Elo (α : Type) : Option (U α) → Type
  | none => PUnit
  | some u => El α u
def Elp (α : Type) : U α × U α → Type
  | (a, b) => El α a ⊕ El α b
end

example : El Nat (.tuple [some (.atom 1), none]) = (Nat × PUnit × Unit) := rfl

def leaves {α : Type} : U α → Nat :=
  U.rec (motive_2 := fun _ => Nat) (motive_3 := fun _ => Nat) (motive_4 := fun _ => Nat)
    (fun _ => 1) (fun _ ih => ih) (fun _ ih => ih)
    0 (fun _ _ ih ihs => ih + ihs) (fun _ _ iha ihb => iha + ihb) 0 (fun _ ih => ih)
example : leaves (U.tuple [some (.atom 1), none, some (.pair (.atom 2, .atom 3))]) = 3 := rfl
example {α : Type} (a b : U α) : leaves (.pair (a, b)) = leaves a + leaves b := by
  simp only [leaves, U.rec_pair, U.rec_2_mk]

end Shapes

namespace ShapesLower
set_option mumi.mahlo true
set_option maxRecDepth 8000

mumi_spec (simp := [U.rec_tuple, U.casesOn_tuple])
mutual
inductive U (α : Type) : Type where
  | atom (a : α) : U α
  | tuple (fs : List (U α)) : U α
def El (α : Type) : U α → Type
  | .atom a => α
  | .tuple fs => Els α fs
def Els (α : Type) : List (U α) → Type
  | [] => Unit
  | a :: as => El α a × Els α as
end

end ShapesLower

/-! ## Minor premises named twice

`nil` is `U`'s and `List`'s, and Lean binds both under it. -/

namespace NamesTwice
set_option mumi.mahlo false

mumi_spec (simp := [U.rec_tuple, U.casesOn_tuple])
mutual
inductive U : Type where
  | nil : U
  | tuple (fs : List U) : U
def El : U → Type
  | .nil => Unit
  | .tuple fs => Els fs
def Els : List U → Type
  | [] => Unit
  | a :: as => El a × Els as
end

end NamesTwice

/-! ## Under binders

A nested occurrence may sit under binders, `(f : Nat → List U)`: the constructor
takes the original and stores `fun n => ofOrig (f n)`, the hypothesis at it is
the recursion at each `f n`.  The round trip `toOrig (ofOrig (f n)) = f n` is
propositional at each `n`, so at the constructor the rule holds by `simp` with
its lemma, through `funext` (and so `Quot.sound`) -- as for a function field under
a nesting anywhere (`MumiTests/Nested.lean`, `LocFun`).  Lower mode admits
`Quot.sound` throughout. -/

namespace Binders
mumi_spec (simp := [U.rec_many, U.casesOn_many]) (xfail := [axioms])
mutual
inductive U : Type where
  | nat : U
  | many (f : Nat → List U) : U
def El : U → Type
  | .nat => Nat
  | .many f => Unit
end

/-- info: U.many : (Nat → List U) → U -/
#guard_msgs in
#check @U.many

/-- How many `U`s the first list holds, counting through it. -/
def count : U → Nat :=
  U.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat) 1 (fun _ ih => ih 0 + 1) 0
    (fun _ _ ih ihs => ih + ihs)

example (f : Nat → List U) : count (.many f) = U.rec_1 (motive_1 := fun _ => Nat)
    (motive_2 := fun _ => Nat) 1 (fun _ ih => ih 0 + 1) 0 (fun _ _ ih ihs => ih + ihs) (f 0) + 1 := by
  simp [count, U.rec_many]
end Binders

namespace BindersL
set_option mumi.mahlo true
mumi_spec (simp := [U.rec_many, U.casesOn_many])
mutual
inductive U : Type where
  | nat : U
  | many (f : Nat → List U) : U
def El : U → Type
  | .nat => Nat
  | .many f => Unit
end
end BindersL

-- a decoder reading through the field: over `List U` at each point
namespace BindersDec
mumi_spec (simp := [U.rec_many, U.casesOn_many]) (xfail := [axioms])
mutual
inductive U : Type where
  | nat : U
  | many (n : Nat) (f : Fin n → List U) : U
def El : U → Type
  | .nat => Nat
  | .many n f => (i : Fin n) → Els (f i)
def Els : List U → Type
  | [] => Unit
  | a :: as => El a × Els as
end
example (n : Nat) (f : Fin n → List U) : El (.many n f) = ((i : Fin n) → Els (f i)) := by simp
end BindersDec

-- several binders, a dependent one and an implicit proof, and fields in any order around
-- such a field and another container under binders
namespace BindersTwo
mumi_spec (simp := [U.rec_many, U.casesOn_many]) (xfail := [axioms])
mutual
inductive U : Type where
  | nat : U
  | many (f : Nat → Bool → List U) : U
def El : U → Type
  | .nat => Nat
  | .many f => Unit
end
end BindersTwo

namespace BindersDep
mumi_spec (simp := [U.rec_many, U.casesOn_many]) (xfail := [axioms])
mutual
inductive U : Type where
  | nat : U
  | many (f : (x : Nat) → {h : x > 0} → List U) : U
def El : U → Type
  | .nat => Nat
  | .many f => Unit
end

/-- info: BindersDep.U.many (f : (x : Nat) → {h : x > 0} → List U) : U -/
#guard_msgs in
#check U.many
end BindersDep

namespace BindersMixed
mumi_spec (simp := [U.rec_many, U.casesOn_many]) (xfail := [axioms])
mutual
inductive U : Type where
  | nat : U
  | many (n : Nat) (f : Fin n → List U) (a : U) (g : Bool → Option U) : U
def El : U → Type
  | .nat => Nat
  | .many n f a g => (i : Fin n) → Els (f i) × El a
def Els : List U → Type
  | [] => Unit
  | a :: as => El a × Els as
end
end BindersMixed

namespace BindersTwoL
set_option mumi.mahlo true
mumi_spec (simp := [U.rec_many, U.casesOn_many])
mutual
inductive U : Type where
  | nat : U
  | many (f : Nat → Bool → List U) : U
def El : U → Type
  | .nat => Nat
  | .many f => Unit
end
end BindersTwoL

namespace BindersDepL
set_option mumi.mahlo true
mumi_spec (simp := [U.rec_many, U.casesOn_many])
mutual
inductive U : Type where
  | nat : U
  | many (f : (x : Nat) → {h : x > 0} → List U) : U
def El : U → Type
  | .nat => Nat
  | .many f => Unit
end
end BindersDepL

-- an index Lean promotes to a parameter, through a nesting: `R.rec` takes it as a parameter and
-- the nested list's motive is at `List (R n)` for that one `n`, as Lean's own would
namespace PromotedNested
mumi_spec (simp := [R.rec_mk, R.casesOn_mk])
mutual
inductive R : Nat → Type where
  | tip (n : Nat) : R n
  | mk (n : Nat) (x : List (R n)) : R n
def f : (n : Nat) → R n → Type
  | _, .tip n => Fin n
  | _, .mk n x => Unit
end

/--
info: @R.rec : {a : Nat} →
  {motive_1 : R a → Sort u_1} →
    {motive_2 : List (R a) → Sort u_1} →
      motive_1 (R.tip a) →
        ((x : List (R a)) → motive_2 x → motive_1 (R.mk a x)) →
          motive_2 [] →
            ((head : R a) → (tail : List (R a)) → motive_1 head → motive_2 tail → motive_2 (head :: tail)) →
              (t : R a) → motive_1 t
-/
#guard_msgs in
#check @R.rec

-- recursion through the nesting, by the restated recursor
def R.size {n : Nat} : R n → Nat
  | .tip _ => 1
  | .mk _ xs => 1 + (xs.attach.map fun ⟨x, _⟩ => x.size).sum
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem ‹_›
  simp_all [R.mk.sizeOf_spec]; omega

-- its equations are the native ones: no hypothesis about the view the match runs through
/--
info: PromotedNested.R.size.eq_2 {n : Nat} (x_2 : List (R n)) :
  (R.mk n x_2).size =
    1 +
      (List.map
          (fun x =>
            match x with
            | ⟨x, property⟩ => x.size)
          x_2.attach).sum
-/
#guard_msgs in
#check R.size.eq_2

example : (R.mk 3 [.tip 3, .mk 3 [.tip 3]]).size = 4 := by
  simp [R.size]
end PromotedNested

namespace PromotedNestedL
set_option mumi.mahlo true
mumi_spec (simp := [R.rec_mk, R.casesOn_mk])
mutual
inductive R : Nat → Type where
  | tip (n : Nat) : R n
  | mk (n : Nat) (x : List (R n)) : R n
def f : (n : Nat) → R n → Type
  | _, .tip n => Fin n
  | _, .mk n x => Unit
end
end PromotedNestedL

-- two containers, one under a binder, and an index promoted beside one that is not
namespace PromotedNestedTwo
mumi_spec (simp := [R.rec_mk, R.casesOn_mk]) (xfail := [axioms])
mutual
inductive R : Nat → Bool → Type where
  | tip (n : Nat) : R n true
  | mk (n : Nat) (x : List (R n true)) (g : Fin n → Option (R n false)) : R n false
def f : (n : Nat) → (b : Bool) → R n b → Type
  | _, _, .tip n => Fin n
  | _, _, .mk n x g => Unit
end
end PromotedNestedTwo

-- two members, each nesting the other, both at the promoted index
namespace PromotedNestedMutual
mumi_spec (simp := [A.rec_mk, A.casesOn_mk, B.rec_mk, B.casesOn_mk])
mutual
inductive A : Nat → Type where
  | leaf (n : Nat) : A n
  | mk (n : Nat) (bs : List (B n)) : A n
inductive B : Nat → Type where
  | mk (n : Nat) (as : Option (A n)) : B n
def f : (n : Nat) → A n → Type
  | _, .leaf n => Fin n
  | _, .mk n bs => Unit
end
end PromotedNestedMutual

/-! ## A `Prop` member beside a nested field

`Ok` is indexed by `U` alone, and `U.pair` holds a proof of it, so `U.rec` is
Lean's joint recursion with a motive for `Ok`, displayed over `U`'s.  `Ok.tuple`
takes a nested field itself: its case in the recursion is moved across the
round trip as `U.tuple`'s is, and `Ok.casesOn` is cut out of `Ok.rec`. -/

namespace PropBesideNested
set_option mumi.mahlo false

mumi_spec (simp := [U.rec_tuple, U.casesOn_tuple])
mutual
inductive U : Type where
  | nat : U
  | tuple (fs : List U) : U
  | pair (a b : U) (h : Ok a) : U
inductive Ok : U → Prop where
  | nat : Ok .nat
  | tuple (fs : List U) : Ok (.tuple fs)
def El : U → Type
  | .nat => Nat
  | .tuple fs => Els fs
  | .pair a b _ => El a × El b
def Els : List U → Type
  | [] => Unit
  | a :: as => El a × Els as
end

/-- info: PropBesideNested.Ok.tuple (fs : List U) : Ok (U.tuple fs) -/
#guard_msgs in
#check Ok.tuple

end PropBesideNested

namespace PropBesideNestedLower
set_option mumi.mahlo true
set_option maxRecDepth 8000

mumi_spec (simp := [U.rec_tuple, U.casesOn_tuple])
mutual
inductive U : Type where
  | nat : U
  | tuple (fs : List U) : U
  | pair (a b : U) (h : Ok a) : U
inductive Ok : U → Prop where
  | nat : Ok .nat
  | tuple (fs : List U) : Ok (.tuple fs)
def El : U → Type
  | .nat => Nat
  | .tuple fs => Els fs
  | .pair a b _ => El a × El b
def Els : List U → Type
  | [] => Unit
  | a :: as => El a × Els as
end

end PropBesideNestedLower

/-! Two nested fields in a proof's constructor, and a proof among its fields: the
case is moved across each round trip in turn. -/

namespace PropTwoNested
set_option mumi.mahlo false

mumi_spec (simp := [U.rec_two, U.casesOn_two])
mutual
inductive U : Type where
  | nat : U
  | two (fs gs : List U) : U
  | pair (a : U) (h : Ok a) : U
inductive Ok : U → Prop where
  | nat : Ok .nat
  | two (fs gs : List U) (h : Ok .nat) : Ok (.two fs gs)
  | pair (a : U) (h : Ok a) : Ok (.pair a h)
def El : U → Type
  | .nat => Nat
  | .two fs gs => Els fs × Els gs
  | .pair a _ => El a
def Els : List U → Type
  | [] => Unit
  | a :: as => El a × Els as
end

/--
info: @Ok.rec : ∀ {motive_1 : U → Sort u_1} {motive_2 : (a : U) → motive_1 a → Ok a → Prop} {motive_3 : List U → Sort u_1}
  (nat : motive_1 U.nat) (two : (fs gs : List U) → motive_3 fs → motive_3 gs → motive_1 (U.two fs gs))
  (pair : (a : U) → (h : Ok a) → (a_ih : motive_1 a) → motive_2 a a_ih h → motive_1 (a.pair h))
  (nat_1 : motive_2 U.nat nat Ok.nat)
  (two_1 :
    ∀ (fs gs : List U) (h : Ok U.nat) (fs_ih : motive_3 fs) (gs_ih : motive_3 gs),
      motive_2 U.nat nat h → motive_2 (U.two fs gs) (two fs gs fs_ih gs_ih) ⋯)
  (pair_1 :
    ∀ (a : U) (h : Ok a) (a_ih : motive_1 a) (h_ih : motive_2 a a_ih h), motive_2 (a.pair h) (pair a h a_ih h_ih) ⋯)
  (nil : motive_3 []) (cons : (head : U) → (tail : List U) → motive_1 head → motive_3 tail → motive_3 (head :: tail))
  {a : U} (t : Ok a), motive_2 a (U.rec nat two pair nat_1 two_1 pair_1 nil cons a) t
-/
#guard_msgs in #check @Ok.rec

end PropTwoNested

/-! At a nesting indexed by a field, `List (V k)`: the same, the nesting's motive
over `k`.  `V.rec_1` is reached through the copy, so at `cons` it is an equation. -/

namespace PropAtIndexedNesting
set_option mumi.mahlo false

mumi_spec (simp := [V.rec_mk, V.casesOn_mk, V.rec_1_cons])
mutual
inductive V : Nat → Type where
  | base (k : Nat) : V k
  | mk (k : Nat) (xs : List (V k)) : V (k + 1)
  | chk (k : Nat) (v : V k) (h : Ok k v) : V k
inductive Ok : (k : Nat) → V k → Prop where
  | base (k : Nat) : Ok k (.base k)
  | mk (k : Nat) (xs : List (V k)) : Ok (k + 1) (.mk k xs)
end

end PropAtIndexedNesting

namespace PropAtIndexedNestingLower
set_option mumi.mahlo true
set_option maxRecDepth 8000

mumi_spec (simp := [V.rec_mk, V.casesOn_mk, V.rec_1_cons])
mutual
inductive V : Nat → Type where
  | base (k : Nat) : V k
  | mk (k : Nat) (xs : List (V k)) : V (k + 1)
  | chk (k : Nat) (v : V k) (h : Ok k v) : V k
inductive Ok : (k : Nat) → V k → Prop where
  | base (k : Nat) : Ok k (.base k)
  | mk (k : Nat) (xs : List (V k)) : Ok (k + 1) (.mk k xs)
end

end PropAtIndexedNestingLower

/-! A constructor with a nested field and a field held over it, `A.box (v : List A)
(b : B v)`: `b` moves with `v` across the round trip. -/

namespace HeldBeside
set_option mumi.mahlo false

mumi_spec (simp := [A.rec_box, B.rec_cons, A.casesOn_box])
mutual
inductive A : Type where
  | z : A
  | box (v : List A) (b : B v) : A
inductive B : List A → Type where
  | nil : B []
  | cons (a : A) (v : List A) (b : B v) : B (a :: v)
def f : A → Type
  | .z => Unit
  | .box v b => g v b
def g : (v : List A) → B v → Type
  | _, .nil => Unit
  | _, .cons a v b => f a × g v b
end

end HeldBeside

namespace HeldBesideLower
set_option mumi.mahlo true
set_option maxRecDepth 8000

mumi_spec (simp := [A.rec_box, B.rec_cons, A.casesOn_box])
mutual
inductive A : Type where
  | z : A
  | box (v : List A) (b : B v) : A
inductive B : List A → Type where
  | nil : B []
  | cons (a : A) (v : List A) (b : B v) : B (a :: v)
def f : A → Type
  | .z => Unit
  | .box v b => g v b
def g : (v : List A) → B v → Type
  | _, .nil => Unit
  | _, .cons a v b => f a × g v b
end

end HeldBesideLower
