import MumiTests.Spec.Harness

/-!
# Nesting in an indexed family

A carrier may occur nested in an indexed family, `(fs : Vec U n)`, as Lean's own
nested inductives allow.  The copy is then an indexed family itself, one for all
the family's indices: `U.nested_Vec_1 : Nat → Type`, its constructors at the
indices the original's conclude at, `cons {n} (a : U) (v : U.nested_Vec_1 n) :
U.nested_Vec_1 (n + 1)`.  What the block gets is what Lean gives: `U.rec` has a
motive `(a : Nat) → Vec U a → Sort u`, its cases for `Vec.nil` and `Vec.cons`
bind `{n}` as `Vec.cons` does, and `U.rec_1` enters the recursion at any `Vec U
a`.  The rule at the constructor with the nested field is an equation, as for any
nesting; every other rule, and every decoder equation, is `rfl`.  A carrier may be
indexed by such a nesting in turn, `B : (n : Nat) → Vec A n → Type`, and a
proposition may sit beside one.

`Vec` here is universe polymorphic, as `List` is: one universe up (the upper
mode) the block's carriers are in `Type 1`.
-/

set_option autoImplicit false

universe u

inductive Vec (α : Type u) : Nat → Type u where
  | nil : Vec α 0
  | cons {n : Nat} (a : α) (v : Vec α n) : Vec α (n + 1)

/-- Two indices. -/
inductive Mat (α : Type u) : Nat → Nat → Type u where
  | row {n : Nat} (v : Vec α n) : Mat α 1 n
  | more {m n : Nat} (v : Vec α n) (rest : Mat α m n) : Mat α (m + 1) n

namespace Codes
set_option mumi.mahlo false

mumi_spec (simp := [U.rec_tuple, U.casesOn_tuple])
mutual
inductive U : Type where
  | nat : U
  | tuple (n : Nat) (fs : Vec U n) : U
def El : U → Type
  | .nat => Nat
  | .tuple n fs => Els n fs
def Els : (n : Nat) → Vec U n → Type
  | _, .nil => Unit
  | _, .cons a as => El a × Els _ as
end

/--
info: @U.rec : {motive_1 : U → Sort u_1} →
  {motive_2 : (a : Nat) → Vec U a → Sort u_1} →
    motive_1 U.nat →
      ((n : Nat) → (fs : Vec U n) → motive_2 n fs → motive_1 (U.tuple n fs)) →
        motive_2 0 Vec.nil →
          ({n : Nat} → (a : U) → (v : Vec U n) → motive_1 a → motive_2 n v → motive_2 (n + 1) (Vec.cons a v)) →
            (t : U) → motive_1 t
-/
#guard_msgs in
#check @U.rec

/--
info: Codes.Els_cons (n : Nat) (a : U) (v : Vec U n) : Els (n + 1) (Vec.cons a v) = (El a × Els n v)
-/
#guard_msgs in
#check Els_cons

-- the decoders compute at a closed value
example : El (.tuple 2 (.cons .nat (.cons .nat .nil))) = (Nat × Nat × Unit) := rfl

def size : U → Nat :=
  U.rec (motive_2 := fun _ _ => Nat) 1 (fun _ _ ih => ih + 1) 0 (fun _ _ ih ihs => ih + ihs)
def sizes {n : Nat} : Vec U n → Nat :=
  U.rec_1 (motive_1 := fun _ => Nat) (motive_2 := fun _ _ => Nat) 1 (fun _ _ ih => ih + 1) 0
    (fun _ _ ih ihs => ih + ihs)

example (n : Nat) (a : U) (v : Vec U n) : sizes (.cons a v) = size a + sizes v := rfl
-- the nested rule is an equation, and `rfl` at a closed vector
example (n : Nat) (fs : Vec U n) : size (.tuple n fs) = sizes fs + 1 := by
  simp only [size, sizes, U.rec_tuple]
example : size (.tuple 2 (.cons .nat (.cons .nat .nil))) = 3 := rfl

/-- info: 3 -/
#guard_msgs in
#eval size (.tuple 2 (.cons .nat (.cons .nat .nil)))

example (t : U) : True := by cases t <;> trivial

end Codes

namespace CodesLower
set_option mumi.mahlo true
set_option maxRecDepth 8000

mumi_spec (simp := [U.rec_tuple, U.casesOn_tuple])
mutual
inductive U : Type where
  | nat : U
  | tuple (n : Nat) (fs : Vec U n) : U
def El : U → Type
  | .nat => Nat
  | .tuple n fs => Els n fs
def Els : (n : Nat) → Vec U n → Type
  | _, .nil => Unit
  | _, .cons a as => El a × Els _ as
end

def size : U → Nat :=
  U.rec (motive_2 := fun _ _ => Nat) 1 (fun _ _ ih => ih + 1) 0 (fun _ _ ih ihs => ih + ihs)
example : size (.tuple 2 (.cons .nat (.cons .nat .nil))) = 3 := by simp [size, U.rec_tuple]

/-- info: 3 -/
#guard_msgs in
#eval size (.tuple 2 (.cons .nat (.cons .nat .nil)))

end CodesLower

/-! ## An index that is no variable -/

namespace Succ
set_option mumi.mahlo false

mumi_spec (simp := [U.rec_tuple, U.casesOn_tuple])
mutual
inductive U : Type where
  | nat : U
  | tuple (n : Nat) (fs : Vec U (n + 1)) : U
def El : U → Type
  | .nat => Nat
  | .tuple n fs => Els (n + 1) fs
def Els : (n : Nat) → Vec U n → Type
  | _, .nil => Unit
  | _, .cons a as => El a × Els _ as
end

/--
info: U.tuple : (n : Nat) → Vec U (n + 1) → U
-/
#guard_msgs in
#check @U.tuple

end Succ

namespace SuccLower
set_option mumi.mahlo true
set_option maxRecDepth 8000

mumi_spec (simp := [U.rec_tuple, U.casesOn_tuple])
mutual
inductive U : Type where
  | nat : U
  | tuple (n : Nat) (fs : Vec U (n + 1)) : U
def El : U → Type
  | .nat => Nat
  | .tuple n fs => Els (n + 1) fs
def Els : (n : Nat) → Vec U n → Type
  | _, .nil => Unit
  | _, .cons a as => El a × Els _ as
end

end SuccLower

/-! ## Inside another nesting, and around one

`List (Vec U n)` names the field `n`, so the copy of `List` is indexed by it (its
constructors take it first, as for any nesting at a local), and that copy's
`head` is of the copy of `Vec`. -/

namespace InList
set_option mumi.mahlo false

mumi_spec (simp := [U.rec_tuple, U.casesOn_tuple])
mutual
inductive U : Type where
  | nat : U
  | tuple (n : Nat) (fs : List (Vec U n)) : U
def El : U → Type
  | .nat => Nat
  | .tuple n fs => Elss n fs
def Elss : (n : Nat) → List (Vec U n) → Type
  | _, [] => Unit
  | n, v :: vs => Els n v × Elss n vs
def Els : (n : Nat) → Vec U n → Type
  | _, .nil => Unit
  | _, .cons a as => El a × Els _ as
end

/--
info: @U.rec : {motive_1 : U → Sort u_1} →
  {motive_2 : (n : Nat) → List (Vec U n) → Sort u_1} →
    {motive_3 : (a : Nat) → Vec U a → Sort u_1} →
      motive_1 U.nat →
        ((n : Nat) → (fs : List (Vec U n)) → motive_2 n fs → motive_1 (U.tuple n fs)) →
          ((n : Nat) → motive_2 n []) →
            ((n : Nat) →
                (head : Vec U n) →
                  (tail : List (Vec U n)) → motive_3 n head → motive_2 n tail → motive_2 n (head :: tail)) →
              motive_3 0 Vec.nil →
                ({n : Nat} → (a : U) → (v : Vec U n) → motive_1 a → motive_3 n v → motive_3 (n + 1) (Vec.cons a v)) →
                  (t : U) → motive_1 t
-/
#guard_msgs in
#check @U.rec

end InList

namespace OfList
set_option mumi.mahlo false

mumi_spec (simp := [U.rec_tuple, U.casesOn_tuple])
mutual
inductive U : Type where
  | nat : U
  | tuple (n : Nat) (fs : Vec (List U) n) : U
def El : U → Type
  | .nat => Nat
  | .tuple n fs => Els n fs
def Els : (n : Nat) → Vec (List U) n → Type
  | _, .nil => Unit
  | _, .cons a as => Ell a × Els _ as
def Ell : List U → Type
  | [] => Unit
  | a :: as => El a × Ell as
end

end OfList

namespace InListLower
set_option mumi.mahlo true
set_option maxRecDepth 8000

mumi_spec (simp := [U.rec_tuple, U.casesOn_tuple])
mutual
inductive U : Type where
  | nat : U
  | tuple (n : Nat) (fs : List (Vec U n)) : U
def El : U → Type
  | .nat => Nat
  | .tuple n fs => Elss n fs
def Elss : (n : Nat) → List (Vec U n) → Type
  | _, [] => Unit
  | n, v :: vs => Els n v × Elss n vs
def Els : (n : Nat) → Vec U n → Type
  | _, .nil => Unit
  | _, .cons a as => El a × Els _ as
end

end InListLower

/-! ## Two indices -/

namespace Matrix
set_option mumi.mahlo false

mumi_spec (simp := [U.rec_grid, U.casesOn_grid])
mutual
inductive U : Type where
  | nat : U
  | grid (m n : Nat) (g : Mat U m n) : U
def El : U → Type
  | .nat => Nat
  | .grid m n g => Elm m n g
def Elm : (m n : Nat) → Mat U m n → Type
  | _, _, .row v => Els _ v
  | _, _, .more v rest => Els _ v × Elm _ _ rest
def Els : (n : Nat) → Vec U n → Type
  | _, .nil => Unit
  | _, .cons a as => El a × Els _ as
end

/--
info: @U.rec_1 : {motive_1 : U → Sort u_1} →
  {motive_2 : (a a_1 : Nat) → Mat U a a_1 → Sort u_1} →
    {motive_3 : (a : Nat) → Vec U a → Sort u_1} →
      motive_1 U.nat →
        ((m n : Nat) → (g : Mat U m n) → motive_2 m n g → motive_1 (U.grid m n g)) →
          ({n : Nat} → (v : Vec U n) → motive_3 n v → motive_2 1 n (Mat.row v)) →
            ({m n : Nat} →
                (v : Vec U n) →
                  (rest : Mat U m n) → motive_3 n v → motive_2 m n rest → motive_2 (m + 1) n (Mat.more v rest)) →
              motive_3 0 Vec.nil →
                ({n : Nat} → (a : U) → (v : Vec U n) → motive_1 a → motive_3 n v → motive_3 (n + 1) (Vec.cons a v)) →
                  {a a_1 : Nat} → (t : Mat U a a_1) → motive_2 a a_1 t
-/
#guard_msgs in
#check @U.rec_1

end Matrix

namespace MatrixLower
set_option mumi.mahlo true
set_option maxRecDepth 8000

mumi_spec (simp := [U.rec_grid, U.casesOn_grid])
mutual
inductive U : Type where
  | nat : U
  | grid (m n : Nat) (g : Mat U m n) : U
def El : U → Type
  | .nat => Nat
  | .grid m n g => Elm m n g
def Elm : (m n : Nat) → Mat U m n → Type
  | _, _, .row v => Els _ v
  | _, _, .more v rest => Els _ v × Elm _ _ rest
def Els : (n : Nat) → Vec U n → Type
  | _, .nil => Unit
  | _, .cons a as => El a × Els _ as
end

end MatrixLower

/-! ## At an indexed member

The member's own index in the nesting's parameters, `Vec (V k) m`: the copy is
indexed by `k`, as for any nesting at a local, and then by the family's own. -/

namespace Indexed
set_option mumi.mahlo false

mumi_spec (simp := [V.rec_mk, V.casesOn_mk])
mutual
inductive V : Nat → Type where
  | base (k : Nat) : V k
  | mk (k m : Nat) (xs : Vec (V k) m) : V (k + 1)
def E : (k : Nat) → V k → Type
  | _, .base k => Fin k
  | _, .mk k m xs => Es k m xs
def Es : (k m : Nat) → Vec (V k) m → Type
  | _, _, .nil => Unit
  | k, _, .cons a as => E k a × Es k _ as
end

end Indexed

namespace IndexedLower
set_option mumi.mahlo true
set_option maxRecDepth 8000

mumi_spec (simp := [V.rec_mk, V.casesOn_mk])
mutual
inductive V : Nat → Type where
  | base (k : Nat) : V k
  | mk (k m : Nat) (xs : Vec (V k) m) : V (k + 1)
def E : (k : Nat) → V k → Type
  | _, .base k => Fin k
  | _, .mk k m xs => Es k m xs
def Es : (k m : Nat) → Vec (V k) m → Type
  | _, _, .nil => Unit
  | k, _, .cons a as => E k a × Es k _ as
end

end IndexedLower

/-! ## An index Lean promotes

`R`'s index is a field of every constructor, so Lean makes it a parameter, through
the nesting too: `Vec (R a) a_1`.  The copy is indexed by `n` (renamed apart from
`Vec.cons`'s own `{n}` inside), which promotion turns into that parameter, and
`Vec.cons`'s case binds `{n}` as Lean's does.  The decoder's `| n, _, .cons a as`
names the index `n`, whatever the constructor's implicit field is called. -/

namespace Promoted
set_option mumi.mahlo false

mumi_spec (simp := [R.rec_mk, R.casesOn_mk])
mutual
inductive R : Nat → Type where
  | tip (n : Nat) : R n
  | mk (n : Nat) (m : Nat) (x : Vec (R n) m) : R n
def f : (n : Nat) → R n → Type
  | _, .tip n => Fin n
  | _, .mk n m x => fs n m x
def fs : (n m : Nat) → Vec (R n) m → Type
  | _, _, .nil => Unit
  | n, _, .cons a as => f n a × fs n _ as
end

/--
info: @R.rec : {a : Nat} →
  {motive_1 : R a → Sort u_1} →
    {motive_2 : (a_1 : Nat) → Vec (R a) a_1 → Sort u_1} →
      motive_1 (R.tip a) →
        ((m : Nat) → (x : Vec (R a) m) → motive_2 m x → motive_1 (R.mk a m x)) →
          motive_2 0 Vec.nil →
            ({n : Nat} →
                (a_1 : R a) → (v : Vec (R a) n) → motive_1 a_1 → motive_2 n v → motive_2 (n + 1) (Vec.cons a_1 v)) →
              (t : R a) → motive_1 t
-/
#guard_msgs in
#check @R.rec

end Promoted

namespace PromotedLower
set_option mumi.mahlo true
set_option maxRecDepth 8000

mumi_spec (simp := [R.rec_mk, R.casesOn_mk])
mutual
inductive R : Nat → Type where
  | tip (n : Nat) : R n
  | mk (n : Nat) (m : Nat) (x : Vec (R n) m) : R n
def f : (n : Nat) → R n → Type
  | _, .tip n => Fin n
  | _, .mk n m x => fs n m x
def fs : (n m : Nat) → Vec (R n) m → Type
  | _, _, .nil => Unit
  | n, _, .cons a as => f n a × fs n _ as
end

end PromotedLower

/-! ## Under binders

As for `List U` under a binder: one universe up the round trip there is by
`funext`, so `Quot.sound`; at the written universe nothing takes an axiom. -/

namespace Binder
set_option mumi.mahlo false

mumi_spec (simp := [U.rec_fam, U.casesOn_fam]) (xfail := [axioms])
mutual
inductive U : Type where
  | nat : U
  | fam (n : Nat) (f : Bool → Vec U n) : U
def El : U → Type
  | .nat => Nat
  | .fam n f => (b : Bool) → Els n (f b)
def Els : (n : Nat) → Vec U n → Type
  | _, .nil => Unit
  | _, .cons a as => El a × Els _ as
end

end Binder

namespace BinderLower
set_option mumi.mahlo true
set_option maxRecDepth 8000

mumi_spec (simp := [U.rec_fam, U.casesOn_fam])
mutual
inductive U : Type where
  | nat : U
  | fam (n : Nat) (f : Bool → Vec U n) : U
def El : U → Type
  | .nat => Nat
  | .fam n f => (b : Bool) → Els n (f b)
def Els : (n : Nat) → Vec U n → Type
  | _, .nil => Unit
  | _, .cons a as => El a × Els _ as
end

end BinderLower

/-! ## Several block types in one nesting

The family's parameters may name more than one of the block's types, two members
(`Hom U V n`) or one member twice around a value (`Foo U 3 U n`): one copy for the
application, its constructors' fields at each. -/

/-- Paths alternating between two types. -/
inductive Hom (α β : Type u) : Nat → Type u where
  | id : Hom α β 0
  | step {n : Nat} (a : α) (b : β) (h : Hom α β n) : Hom α β (n + 1)

/-- Two type parameters around a value parameter, and an index. -/
inductive Foo (α : Type u) (k : Nat) (β : Type u) : Nat → Type u where
  | nil : Foo α k β 0
  | cons {n : Nat} (a : α) (i : Fin k) (b : β) (rest : Foo α k β n) : Foo α k β (n + 1)

namespace TwoMembers
set_option mumi.mahlo false

mumi_spec (simp := [U.rec_hom, U.casesOn_hom])
mutual
inductive U : Type where
  | nat : U
  | hom (n : Nat) (h : Hom U V n) : U
inductive V : Type where
  | unit : V
  | wrap (u : U) : V
def El : U → Type
  | .nat => Nat
  | .hom n h => Elh n h
def Ev : V → Type
  | .unit => Unit
  | .wrap u => El u
def Elh : (n : Nat) → Hom U V n → Type
  | _, .id => Unit
  | _, .step a b h => El a × Ev b × Elh _ h
end

/--
info: @U.rec : {motive_1 : U → Sort u_1} →
  {motive_2 : V → Sort u_1} →
    {motive_3 : (a : Nat) → Hom U V a → Sort u_1} →
      motive_1 U.nat →
        ((n : Nat) → (h : Hom U V n) → motive_3 n h → motive_1 (U.hom n h)) →
          motive_2 V.unit →
            ((u : U) → motive_1 u → motive_2 (V.wrap u)) →
              motive_3 0 Hom.id →
                ({n : Nat} →
                    (a : U) →
                      (b : V) →
                        (h : Hom U V n) → motive_1 a → motive_2 b → motive_3 n h → motive_3 (n + 1) (Hom.step a b h)) →
                  (t : U) → motive_1 t
-/
#guard_msgs in #check @U.rec

end TwoMembers

namespace TwoMembersLower
set_option mumi.mahlo true
set_option maxRecDepth 8000

mumi_spec (simp := [U.rec_hom, U.casesOn_hom])
mutual
inductive U : Type where
  | nat : U
  | hom (n : Nat) (h : Hom U V n) : U
inductive V : Type where
  | unit : V
  | wrap (u : U) : V
def El : U → Type
  | .nat => Nat
  | .hom n h => Elh n h
def Ev : V → Type
  | .unit => Unit
  | .wrap u => El u
def Elh : (n : Nat) → Hom U V n → Type
  | _, .id => Unit
  | _, .step a b h => El a × Ev b × Elh _ h
end

end TwoMembersLower

namespace Twice
set_option mumi.mahlo false

mumi_spec (simp := [U.rec_foo, U.casesOn_foo])
mutual
inductive U : Type where
  | nat : U
  | foo (n : Nat) (x : Foo U 3 U n) : U
def El : U → Type
  | .nat => Nat
  | .foo n x => Elf n x
def Elf : (n : Nat) → Foo U 3 U n → Type
  | _, .nil => Unit
  | _, .cons a i b r => El a × Fin i.val × El b × Elf _ r
end

/--
info: @U.rec : {motive_1 : U → Sort u_1} →
  {motive_2 : (a : Nat) → Foo U 3 U a → Sort u_1} →
    motive_1 U.nat →
      ((n : Nat) → (x : Foo U 3 U n) → motive_2 n x → motive_1 (U.foo n x)) →
        motive_2 0 Foo.nil →
          ({n : Nat} →
              (a : U) →
                (i : Fin 3) →
                  (b : U) →
                    (rest : Foo U 3 U n) →
                      motive_1 a → motive_1 b → motive_2 n rest → motive_2 (n + 1) (Foo.cons a i b rest)) →
            (t : U) → motive_1 t
-/
#guard_msgs in #check @U.rec

end Twice

namespace TwiceLower
set_option mumi.mahlo true
set_option maxRecDepth 8000

mumi_spec (simp := [U.rec_foo, U.casesOn_foo])
mutual
inductive U : Type where
  | nat : U
  | foo (n : Nat) (x : Foo U 3 U n) : U
def El : U → Type
  | .nat => Nat
  | .foo n x => Elf n x
def Elf : (n : Nat) → Foo U 3 U n → Type
  | _, .nil => Unit
  | _, .cons a i b r => El a × Fin i.val × El b × Elf _ r
end

end TwiceLower

/-! ## A `Prop` member beside the nesting

As with `List`, `U.rec` is the joint recursion with `Ok`'s motive displayed over
`U`'s, the nesting's motive over the family's index, and `Ok.tuple` takes the
nested field itself. -/

namespace PropBeside
set_option mumi.mahlo false

mumi_spec (simp := [U.rec_tuple, U.casesOn_tuple])
mutual
inductive U : Type where
  | nat : U
  | tuple (n : Nat) (fs : Vec U n) : U
  | pair (a b : U) (h : Ok a) : U
inductive Ok : U → Prop where
  | nat : Ok .nat
  | tuple (n : Nat) (fs : Vec U n) : Ok (.tuple n fs)
def El : U → Type
  | .nat => Nat
  | .tuple n fs => Els n fs
  | .pair a b _ => El a × El b
def Els : (n : Nat) → Vec U n → Type
  | _, .nil => Unit
  | _, .cons a as => El a × Els _ as
end

/--
info: @Ok.casesOn : ∀ {motive_2 : (a : U) → Ok a → Prop} {a : U} (t : Ok a),
  motive_2 U.nat Ok.nat → (∀ (n : Nat) (fs : Vec U n), motive_2 (U.tuple n fs) ⋯) → motive_2 a t
-/
#guard_msgs in #check @Ok.casesOn

end PropBeside

namespace PropBesideLower
set_option mumi.mahlo true
set_option maxRecDepth 8000

mumi_spec (simp := [U.rec_tuple, U.casesOn_tuple])
mutual
inductive U : Type where
  | nat : U
  | tuple (n : Nat) (fs : Vec U n) : U
  | pair (a b : U) (h : Ok a) : U
inductive Ok : U → Prop where
  | nat : Ok .nat
  | tuple (n : Nat) (fs : Vec U n) : Ok (.tuple n fs)
def El : U → Type
  | .nat => Nat
  | .tuple n fs => Els n fs
  | .pair a b _ => El a × El b
def Els : (n : Nat) → Vec U n → Type
  | _, .nil => Unit
  | _, .cons a as => El a × Els _ as
end

end PropBesideLower

/-! ## A carrier indexed by the nesting

`B : (n : Nat) → Vec A n → Type` is held over the copy as for `List`, the copy at
`n`, `Vec`'s own index; `B.rec` is Lean's. -/

namespace Held
set_option mumi.mahlo false

mumi_spec
mutual
inductive A : Type where
  | z : A
  | s (a : A) : A
inductive B : (n : Nat) → Vec A n → Type where
  | mk (a : A) : B 1 (.cons a .nil)
def f : A → Type
  | .z => Unit
  | .s a => f a
def g : (n : Nat) → (v : Vec A n) → B n v → Type
  | _, _, .mk a => f a
end

/--
info: @B.rec : {motive_1 : A → Sort u_1} →
  {motive_2 : (n : Nat) → (a : Vec A n) → B n a → Sort u_1} →
    motive_1 A.z →
      ((a : A) → motive_1 a → motive_1 a.s) →
        ((a : A) → motive_1 a → motive_2 1 (Vec.cons a Vec.nil) (B.mk a)) →
          {n : Nat} → {a : Vec A n} → (t : B n a) → motive_2 n a t
-/
#guard_msgs in #check @B.rec

end Held

namespace HeldLower
set_option mumi.mahlo true
set_option maxRecDepth 8000

mumi_spec
mutual
inductive A : Type where
  | z : A
  | s (a : A) : A
inductive B : (n : Nat) → Vec A n → Type where
  | mk (a : A) : B 1 (.cons a .nil)
def f : A → Type
  | .z => Unit
  | .s a => f a
def g : (n : Nat) → (v : Vec A n) → B n v → Type
  | _, _, .mk a => f a
end

end HeldLower

/-! `B` recursive at its own index, and `A` holding a `B` at a `Vec` field.  A field
of `B.cons` is not read off the point of the fibre as it is for `List` (a `match` in
an indexed family solves the index by `propext`), so `B`'s case split at `B.cons`
is an equation, as `A`'s at `A.box` is. -/

namespace HeldRec
set_option mumi.mahlo false

mumi_spec (simp := [A.rec_box, B.rec_cons, A.casesOn_box, B.casesOn_cons])
mutual
inductive A : Type where
  | z : A
  | box (n : Nat) (v : Vec A n) (b : B n v) : A
inductive B : (n : Nat) → Vec A n → Type where
  | nil : B 0 .nil
  | cons (n : Nat) (a : A) (v : Vec A n) (b : B n v) : B (n + 1) (.cons a v)
def f : A → Type
  | .z => Unit
  | .box n v b => g n v b
def g : (n : Nat) → (v : Vec A n) → B n v → Type
  | _, _, .nil => Unit
  | _, _, .cons n a v b => f a × g n v b
end

end HeldRec

namespace HeldRecLower
set_option mumi.mahlo true
set_option maxRecDepth 8000

mumi_spec (simp := [A.rec_box, B.rec_cons, A.casesOn_box, B.casesOn_cons])
mutual
inductive A : Type where
  | z : A
  | box (n : Nat) (v : Vec A n) (b : B n v) : A
inductive B : (n : Nat) → Vec A n → Type where
  | nil : B 0 .nil
  | cons (n : Nat) (a : A) (v : Vec A n) (b : B n v) : B (n + 1) (.cons a v)
def f : A → Type
  | .z => Unit
  | .box n v b => g n v b
def g : (n : Nat) → (v : Vec A n) → B n v → Type
  | _, _, .nil => Unit
  | _, _, .cons n a v b => f a × g n v b
end

end HeldRecLower

/-! ## Not yet: the family's index at a term other than an earlier index -/

namespace HeldAtTerm
set_option mumi.mahlo false

/--
error: IR prototype does not yet take a carrier indexed by `Vec A
  (n + 1)`, a nested application of an indexed family at `n + 1`, which is no earlier index
-/
#guard_msgs in
mutual
inductive A : Type where
  | z : A
inductive B : (n : Nat) → Vec A (n + 1) → Type where
  | mk (a : A) : B 0 (.cons a .nil)
def g : (n : Nat) → (v : Vec A (n + 1)) → B n v → Type
  | _, _, .mk _ => Unit
end

end HeldAtTerm
