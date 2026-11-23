/-
Copyright (c) 2026 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/
module

public import Init.Data.Repr

/-!
# What emitted declarations refer to

A data member of an induction-inductive block is a wrapper around its pre-type.
A class instance for the wrapper is the pre-type's instance read through the
wrapper's `.val`, which is how `Subtype` gets its instances in core.  Building
each such instance directly as an `Expr` would repeat the same term per class.

`reprOfVal`, `beqOfVal` and the others like them replace that: an emitted instance
is one application of one of them.  Each takes the map down to the underlying type,
and, where the class must also go back, a proof that the map is injective.

The rest is what generated terms and proofs are made with: telling constructors
apart by their index (`ne_of_ctorIdx`), moving a value or a motive along an equation
of indices (`alongIdx`, `motive_along`, `motive_eq_along`), and lifting a motive to
another universe (`Up`).
-/

public section

namespace Mumi

/-- `Nat.beq_refl`, which core proves by `simp` at the cost of `propext`. -/
theorem beq_self : (n : Nat) → Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

/-- What `X.noConfusionType` is between two terms of one constructor, from the same thing
in the case the indices are not yet known to agree. -/
@[reducible] def condOfEq.{w} {C P : Sort w} {i j : Nat} (h : i = j) (c : C) :
    cond (Nat.beq i j) C P :=
  match j, h with
  | _, rfl => @Eq.rec Bool true (fun r _ => cond r C P) c (Nat.beq i i) (beq_self i).symm

/-- Two terms a function sends to different numerals are different. -/
theorem ne_of_ctorIdx.{w} {α : Sort w} (f : α → Nat) {a b : α} {i j : Nat}
    (ha : f a = i) (hb : f b = j) (hne : Nat.beq i j = false) : a ≠ b :=
  fun h => Nat.ne_of_beq_eq_false hne (ha.symm.trans ((congrArg f h).trans hb))

universe u v

/-- Show `a` as whatever `f a` shows as.  This is the `Repr` that `Subtype` has. -/
@[instance_reducible]
def reprOfVal {α : Type u} {β : Type v} [Repr β] (f : α → β) : Repr α where
  reprPrec a := reprPrec (f a)

/-- Hash `a` as `f a` hashes.  This is the `Hashable` that `Subtype` has. -/
@[instance_reducible]
def hashableOfVal {α : Type u} {β : Type v} [Hashable β] (f : α → β) : Hashable α where
  hash a := hash (f a)

/-- Compare `a` and `b` as `f a` and `f b` compare.  This is the `BEq` that `Subtype` has. -/
@[instance_reducible]
def beqOfVal {α : Type u} {β : Type v} [BEq β] (f : α → β) : BEq α where
  beq a b := f a == f b

/-- Order `a` and `b` as `f a` and `f b` are ordered. -/
@[instance_reducible]
def ordOfVal {α : Type u} {β : Type v} [Ord β] (f : α → β) : Ord α where
  compare a b := compare (f a) (f b)

/-- Decide `a = b` by deciding `f a = f b`, which is valid when `f` is injective.
This is the `DecidableEq` that `Subtype` has, with `f` its `.val` and `ext` its
`Subtype.ext`. -/
def decEqOfVal {α : Sort u} {β : Sort v} [DecidableEq β] (f : α → β)
    (ext : ∀ {a b : α}, f a = f b → a = b) : DecidableEq α := fun a b =>
  if h : f a = f b then isTrue (ext h) else isFalse fun e => h (congrArg f e)

/-- Two proofs of equal propositions, with no `propext`: what a rule at a constructor with a proof
over a copy comes to, its index read through a round trip on one side. -/
theorem heq_of_proofs {p q : Prop} (e : p = q) (a : p) (b : q) : HEq a b := by
  subst e
  exact HEq.rfl

/-- A displayed motive at the same index and value by another road. -/
theorem motive_along {α : Sort u} {β : α → Sort v} {R : α → Prop} (M : (a : α) → β a → R a → Prop)
    {a' a : α} (e : a' = a) {v' : β a'} {v : β a} (h : HEq v' v) (r' : R a') (r : R a)
    (p : M a' v' r') : M a v r := by
  subst e
  cases h
  exact p

/-- A motive at an index and a value there, moved along an equation of indices: what a recursion
over a carrier indexed by a nested application, stated at the copy's round trip `toOrig (ofOrig l)`,
is at `l`.  At a constructor the indices agree and it is the value itself. -/
@[reducible] def alongIdx {I : Sort u} {F : I → Sort v} (motive : (i : I) → F i → Sort w)
    {i j : I} (e : i = j) {t' : F i} {t : F j} (h : HEq t' t) (x : motive i t') : motive j t :=
  match i, e, t', h with
  | _, rfl, _, HEq.rfl => x

/-- `alongIdx` moves a value and changes nothing else about it. -/
theorem alongIdx_heq {I : Sort u} {F : I → Sort v} (motive : (i : I) → F i → Sort w)
    {i j : I} (e : i = j) {t' : F i} {t : F j} (h : HEq t' t) (x : motive i t') :
    HEq (alongIdx motive e h x) x := by
  subst e
  cases h
  rfl

/-- The motive at an index and a value there is the motive where they are moved to: a cast along
this is one along an equation of types, which the kernel takes at once where the two are one type
(a motive into a fixed type), as it does not take `alongIdx`'s match on the equation of indices. -/
theorem motive_eq_along {I : Sort u} {F : I → Sort v} (motive : (i : I) → F i → Sort w)
    {i j : I} (e : i = j) {t' : F i} {t : F j} (h : HEq t' t) : motive i t' = motive j t := by
  subst e
  cases h
  rfl

/-- Functions pointwise heterogeneously equal are: the recursion at a nested field under binders,
`fun x => …` at `toOrig (ofOrig (f x))` and at `f x`. -/
theorem hfunext {α : Sort u} {β β' : α → Sort v} {f : (a : α) → β a} {g : (a : α) → β' a}
    (h : ∀ a, HEq (f a) (g a)) : HEq f g := by
  have e : β = β' := funext fun a => type_eq_of_heq (h a)
  subst e
  exact heq_of_eq (funext fun a => eq_of_heq (h a))

/-- A function at equal arguments. -/
theorem heq_app {α : Sort u} {β : α → Sort v} (g : (a : α) → β a) {a b : α} (h : a = b) :
    HEq (g a) (g b) := by
  subst h
  rfl

/-- A function over a fibre, `(l : L) → R l → P l`, at equal points of it: what the recursion
over a carrier indexed by a nested application is at `l` and at `toOrig (ofOrig l)`. -/
theorem fibre_heq {L : Sort u} {R : L → Prop} {P : (l : L) → R l → Sort v} (g : (l : L) → (e : R l) → P l e)
    {l₁ l₂ : L} (h : l₁ = l₂) (e₁ : R l₁) (e₂ : R l₂) : HEq (g l₁ e₁) (g l₂ e₂) := by
  subst h
  rfl

/-- A motive's value at the universe `imax b a` of a motive quantifying over a type in `Sort b`:
at the written universe the recursion over a carrier indexed by a nested application is stated
over the fibre of `ofOrig`, a motive quantifying over the original, and every other motive of
that recursion is lifted to meet it.  A function out of `PUnit`, so a proposition stays one. -/
@[expose, reducible] def Up.{a, b} (α : Sort a) : Sort (imax b a) := PUnit.{b} → α

@[expose, reducible] def Up.up.{a, b} {α : Sort a} (x : α) : Up.{a, b} α := fun _ => x

@[expose, reducible] def Up.down.{a, b} {α : Sort a} (x : Up.{a, b} α) : α := x PUnit.unit

end Mumi
