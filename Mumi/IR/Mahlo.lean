module

public import Mumi.IR.Elimination
public meta import Mumi.IR.RawDef

@[expose] public section

/-!
One universe-polymorphic operational reflection principle, only at `(u, u+1)`.

This is a proposed Mahlo-style interface, NOT a formalization or a proved
equivalence with a set-theoretic Mahlo cardinal axiom. Reflection chooses stages
for each positive description. It does not postulate IR carriers, decoders,
eliminators, or their computation rules.

The engine runs on flagged stages (`Flagged`): a level and a `Bool` it sets,
related by the levels alone.  The flag is there for computation: a node hands
each child an accessibility proof that matches on the child's flag first
(`flaggedAcc`), stuck at a variable child as that child's own proof is,
literal at a closed one.  So decoders reduce on closed values while every
open-term equation stays definitional.  The axiom closes the bare levels; the
flagged carrier's closure is derived from it (`model`), each flagged value
mapped to one of the axiom's carrier at its level that decodes alike
(`Flag.shadow`), which takes function extensionality: lower mode rests on
`IR.mahlo` and `Quot.sound`.
-/

universe u v w

namespace IR

-- The two independent levels occur in the structure's sort through a maximum.
set_option linter.checkUnivs false in
structure Reflection where
  reflect : ∀ (S : Type u) (D : S → Type v) (sig : Signature S D), StageModel sig

/-- The sole additional axiom: small carriers and successor-universe outputs. -/
axiom mahlo : Reflection.{u, u+1}

/-- `Acc.intro` unfolded `n` deep, from any proof. -/
raw_def deepAcc {L : Type u} (lt : L → L → Prop) (n : Nat) : ∀ {i : L}, Acc lt i → Acc lt i :=
  @Nat.rec (fun _ => ∀ {i : L}, Acc lt i → Acc lt i) (fun h => h)
    (fun _ ih {i} h => Acc.intro i (fun _ hj => ih (Acc.inv h hj))) n

/-- A flagged stage's accessibility from its level's, each predecessor's matched
on its flag before anything else. -/
raw_def liftAcc {L : Type u} (lt : L → L → Prop) {k : L} (p : Acc lt k) :
    ∀ b : Bool, Acc (flagLt lt) (k, b) :=
  @Acc.rec L lt (fun k _ => ∀ b : Bool, Acc (flagLt lt) (k, b))
    (fun k _ ih b => Acc.intro (k, b) (fun y h =>
      @Bool.rec (fun c => Acc (flagLt lt) (y.1, c)) (ih y.1 h false) (ih y.1 h true) y.2)) k p

/-- The accessibility a node hands a child at flagged stage `y`: by cases on
the flag, then the level's unfolded to a depth no closed term reaches.  At a
variable child the flag is a projection and this is stuck, as the child's own
proof is, so the two compare by proof irrelevance and every open-term decoder
equation stays definitional; at a closed child the flag is `true` and the
child decodes, its children likewise.  (Unfolding the level's proof alone,
uniformly in the child, breaks those equations: the kernel normalises a
recursor's major before comparing, so one side reduces and the other not.) -/
raw_def flaggedAcc {L : Type u} (lt : L → L → Prop) (wf : WellFounded lt) (y : Flagged L) :
    Acc (flagLt lt) y :=
  @Bool.rec (fun c => Acc (flagLt lt) (y.1, c))
    (liftAcc lt (deepAcc lt (nat_lit 18446744073709551616) (wf.apply y.1)) false)
    (liftAcc lt (deepAcc lt (nat_lit 18446744073709551616) (wf.apply y.1)) true) y.2

/-- The axiom's model of a signature: bare levels. -/
noncomputable def baseModel {S : Type u} {D : S → Type (u+1)} (sig : Signature S D) : StageModel sig :=
  mahlo.{u}.reflect S D sig

namespace Flag

variable {S : Type u} {D : S → Type (u+1)} (sig : Signature S D)

/-- Flagged stages, related by the axiom's levels. -/
abbrev rel : Flagged (baseModel sig).Level → Flagged (baseModel sig).Level → Prop :=
  flagLt (baseModel sig).lt

/-- A value of the flagged carrier, as one of the axiom's at its level that
decodes alike: by induction, each node rolled at its level from its fields'
images.  Function extensionality carries the decodes into the description's
continuations. -/
noncomputable def shadow : ∀ s (x : Stage.U sig (rel sig) s),
    {y : Stage.U sig (baseModel sig).lt s //
      y.stage = x.stage.1 ∧ Stage.decode sig (baseModel sig).lt s y = Stage.decode sig (rel sig) s x} :=
  Stage.induction sig (rel sig)
    (C := fun s x => {y : Stage.U sig (baseModel sig).lt s //
      y.stage = x.stage.1 ∧ Stage.decode sig (baseModel sig).lt s y = Stage.decode sig (rel sig) s x})
    (fun i ch s args ih =>
      let f := fun t (p : Stage.Pred (rel sig) i (fun j h => Stage.build sig (rel sig) j (ch j h)) t) =>
        (ih t p).val
      have hf : (fun t p => Stage.decode sig (baseModel sig).lt t (f t p)) = Stage.predDecode (rel sig) :=
        funext fun t => funext fun p => (ih t p).property.2
      have bound : Desc.All (Stage.U sig (baseModel sig).lt) (Stage.decode sig (baseModel sig).lt)
          (fun _ a => (baseModel sig).lt a.stage i.1) (sig s) (Desc.map f hf (sig s) args) :=
        (Desc.All_map f hf _ (sig s) args).2 (Desc.All_of_forall _ (fun t p => by
          show (baseModel sig).lt (ih t p).val.stage i.1
          rw [(ih t p).property.1]; exact p.lower) _ _)
      ⟨Stage.rollAt sig (baseModel sig).lt (baseModel sig).wf (fun _ j _ => (baseModel sig).wf.apply j)
          i.1 s (Desc.map f hf (sig s) args) bound,
        rfl,
        (Stage.decode_rollAt sig (baseModel sig).lt (baseModel sig).wf _ i.1 s _ bound).trans
          ((Desc.eval_map f hf (sig s) args).trans (Stage.decode_pack sig (rel sig) i ch s args).symm)⟩)

end Flag

namespace Flag

variable {S : Type u} {D : S → Type (u+1)} (sig : Signature S D)

theorem wf : WellFounded (rel sig) :=
  InvImage.wf (fun x : Flagged (baseModel sig).Level => x.1) (baseModel sig).wf

/-- The level of a node with fields `args`: the axiom's closure at their `shadow`s.  Opaque, as
nothing computes with a level: recursion reads a stage's flag and proofs.  Were it to unfold, two
nodes at different fields would be told apart only after all of `shadow`, stages being compared
before fields, and the kernel takes about a second to fail. -/
noncomputable opaque level (s : S) (args : Desc.Args (Stage.U sig (rel sig)) (Stage.decode sig (rel sig)) (sig s)) :
    {b : (baseModel sig).Level // Desc.All (Stage.U sig (rel sig)) (Stage.decode sig (rel sig))
      (fun _ a => rel sig a.stage (b, true)) (sig s) args} :=
  let hφ : (fun t x => Stage.decode sig (baseModel sig).lt t (shadow sig t x).val) =
      Stage.decode sig (rel sig) :=
    funext fun t => funext fun x => (shadow sig t x).property.2
  let b := (baseModel sig).bound s (Desc.map (fun t x => (shadow sig t x).val) hφ (sig s) args)
  ⟨b.val, Desc.All_imp (fun t x (h : (baseModel sig).lt (shadow sig t x).val.stage b.val) => by
      show (baseModel sig).lt x.stage.1 b.val
      rw [← (shadow sig t x).property.1]; exact h) (sig s) args
    ((Desc.All_map _ hφ _ (sig s) args).1 b.property)⟩

/-- The flagged carrier's closure: the fields' level, its flag literal. -/
noncomputable def bound (s : S) (args : Desc.Args (Stage.U sig (rel sig)) (Stage.decode sig (rel sig)) (sig s)) :
    {i : Flagged (baseModel sig).Level // Desc.All (Stage.U sig (rel sig)) (Stage.decode sig (rel sig))
      (fun _ a => rel sig a.stage i) (sig s) args} :=
  ⟨((level sig s args).val, true), (level sig s args).property⟩

end Flag

/-- The stage model the engine runs on: the axiom's levels, flagged.  Its
closure is the axiom's, through each value's `shadow` (`Flag.bound`).  Kept
small: it is unfolded wherever a stage or its relation is read. -/
noncomputable def model {S : Type u} {D : S → Type (u+1)} (sig : Signature S D) : StageModel sig where
  Level := Flagged (baseModel sig).Level
  lt := Flag.rel sig
  wf := Flag.wf sig
  bound := Flag.bound sig

/-- The accessibility a rolled node hands its children (`flaggedAcc`). -/
raw_def childAcc {S : Type u} {D : S → Type (u+1)} (sig : Signature S D) :
    ∀ i j, (model sig).lt j i → Acc (model sig).lt j :=
  fun _ j _ => flaggedAcc (baseModel sig).lt (baseModel sig).wf j

namespace Raw

variable {S : Type u} {D : S → Type (u+1)} (sig : Signature S D)

noncomputable def U : S → Type u := Stage.U sig (model sig).lt
noncomputable def decode : (s : S) → U sig s → D s := Stage.decode sig (model sig).lt

noncomputable def roll (s : S) (args : Desc.Args (U sig) (decode sig) (sig s)) : U sig s :=
  Stage.rollAt sig (model sig).lt (model sig).wf (childAcc sig)
    ((model sig).bound s args).val s args ((model sig).bound s args).property

theorem decode_roll (s : S) (args : Desc.Args (U sig) (decode sig) (sig s)) :
    decode sig s (roll sig s args) = Desc.eval (U sig) (decode sig) (sig s) args :=
  Stage.decode_rollAt sig (model sig).lt (model sig).wf (childAcc sig)
    ((model sig).bound s args).val s args ((model sig).bound s args).property

end Raw
end IR

namespace IR.Raw

variable {S : Type u} {D : S → Type (u+1)} (sig : Signature S D)

noncomputable def view (s : S) (a : U sig s) : Desc.Args (U sig) (decode sig) (sig s) :=
  Stage.view sig (model sig).lt s a

theorem decode_view (s : S) (a : U sig s) :
    Desc.eval (U sig) (decode sig) (sig s) (view sig s a) = decode sig s a :=
  Stage.decode_view sig (model sig).lt s a

@[elab_as_elim] noncomputable def induction {C : (s : S) → U sig s → Sort w}
    (step : Stage.Step sig (model sig).lt C) (s : S) (a : U sig s) : C s a :=
  Stage.induction sig (model sig).lt step s a

/-- Well-founded along a value's actual children. -/
abbrev Wf (s : S) (a : U sig s) : Prop := Stage.Wf sig (model sig).lt s a

@[elab_as_elim] noncomputable def inductionW {C : (s : S) → U sig s → Sort w}
    (step : Stage.StepW sig (model sig).lt C) (s : S) (a : U sig s) (h : Wf sig s a) : C s a :=
  Stage.inductionW sig (model sig).lt step s a h

end IR.Raw
