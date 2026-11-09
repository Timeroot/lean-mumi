module

public import Mumi.IR.Stages
public meta import Mumi.IR.RawDef

@[expose] public section

/-!
One universe-polymorphic operational reflection principle, only at `(u, u+1)`.

This is a proposed Mahlo-style interface, NOT a formalization or a proved
equivalence with a set-theoretic Mahlo cardinal axiom. Reflection chooses stages
for each positive description. It does not postulate IR carriers, decoders,
eliminators, or their computation rules.

The stages it closes are flagged (`Flagged`): a level and a `Bool` the engine
sets, related by the levels alone, so the flag carries no information and the
reflection is the same as for bare levels.  The flag is there for
computation: a node hands each child an accessibility proof that matches on
the child's flag first (`flaggedAcc`), stuck at a variable child as that
child's own proof is, literal at a closed one.  So decoders reduce on closed
values while every open-term equation stays definitional.
-/

universe u v

namespace IR

-- The two independent levels occur in the structure's sort through a maximum.
set_option linter.checkUnivs false in
structure Reflection where
  reflect : ∀ (S : Type u) (D : S → Type v) (sig : Signature S D), BaseModel sig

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

/-- The stage model the engine runs on: the axiom's levels, flagged. -/
noncomputable def model {S : Type u} {D : S → Type (u+1)} (sig : Signature S D) : StageModel sig :=
  let base := mahlo.{u}.reflect S D sig
  { Level := Flagged base.Level
    lt := flagLt base.lt
    wf := InvImage.wf (fun x : Flagged base.Level => x.1) base.wf
    bound := fun s args => ⟨((base.bound s args).val, true), (base.bound s args).property⟩ }

/-- The accessibility a rolled node hands its children (`flaggedAcc`). -/
noncomputable def childAcc {S : Type u} {D : S → Type (u+1)} (sig : Signature S D) :
    ∀ i j, (model sig).lt j i → Acc (model sig).lt j :=
  fun _ j _ => flaggedAcc (mahlo.{u}.reflect S D sig).lt (mahlo.{u}.reflect S D sig).wf j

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
