module

public import Mumi.IR.Mahlo

@[expose] public section

/-!
Generic stage-aware dependent elimination and a one-layer view.

The step is stated in the predecessor family at a stage. This low-level interface
works for every description, including value-dependent delta continuations;
it does not assert canonical initiality of the redundant raw carrier.
-/

set_option maxRecDepth 3000
set_option linter.defProp false

universe u v w

namespace IR.Stage

variable {S : Type u} {D : S → Type v} (sig : Signature S D)
variable {I : Type u} (r : I → I → Prop)

noncomputable def raise {i : I} {children : ∀ j, r j i → Acc r j} (s : S)
    (p : Pred r i (fun j h => build sig r j (children j h)) s) : U sig r s :=
  ⟨p.stage, children p.stage p.lower, p.code⟩

theorem decode_raise {i : I} {children : ∀ j, r j i → Acc r j} :
    (fun s p => decode sig r s (raise sig r (children := children) s p)) = predDecode r := rfl

def _expandAccess {i : I} (h : Acc r i) : Acc r i :=
  .intro i (fun _ p => Acc.inv h p)

noncomputable def _exposeFamily {i : I} (h : Acc r i) (s : S)
    (x : carrier (build sig r i h) s) : carrier (build sig r i (_expandAccess r h)) s := x

noncomputable def _exposeArgs {i : I} (h : Acc r i) (s : S)
    (x : carrier (build sig r i (_expandAccess r h)) s) :
    Desc.Args (Pred r i (fun j p => build sig r j (Acc.inv h p))) (predDecode r) (sig s) := x

/-- `Desc.map` at `raise`, without a transport: `decode` of a raised value is
`predDecode` of it definitionally.  See `lowerArgs`. -/
noncomputable def raiseArgs {i : I} {children : ∀ j, r j i → Acc r j} :
    (d : Desc D s) → Desc.Args (Pred r i (fun j h => build sig r j (children j h))) (predDecode r) d →
    Desc.Args (U sig r) (decode sig r) d
  | .ret _, _ => PUnit.unit
  | .sigma _ next, ⟨a, rest⟩ => ⟨a, raiseArgs (next a) rest⟩
  | .delta _ sort next, ⟨xs, rest⟩ =>
    ⟨fun a => raise sig r (children := children) (sort a) (xs a),
      raiseArgs (next (fun a => predDecode r (sort a) (xs a))) rest⟩

theorem eval_raiseArgs {i : I} {children : ∀ j, r j i → Acc r j} (d : Desc D s)
    (args : Desc.Args (Pred r i (fun j h => build sig r j (children j h))) (predDecode r) d) :
    Desc.eval (U sig r) (decode sig r) d (raiseArgs sig r d args) = Desc.eval _ (predDecode r) d args := by
  induction d with
  | ret value => rfl
  | sigma A next ih => exact ih args.1 args.2
  | delta A sort next ih => exact ih _ args.2

noncomputable def view (s : S) (a : U sig r s) : Desc.Args (U sig r) (decode sig r) (sig s) :=
  raiseArgs sig r (sig s)
    (_exposeArgs sig r (getAcc sig r a) s (_exposeFamily sig r (getAcc sig r a) s a.code))

noncomputable def _exposedDecode {i : I} (h : Acc r i) (s : S)
    (x : carrier (build sig r i h) s) : D s :=
  decoder (build sig r i (_expandAccess r h)) s (_exposeFamily sig r h s x)

private theorem exposedDecode_eq {i : I} (h : Acc r i) (s : S)
    (x : carrier (build sig r i h) s) :
    _exposedDecode sig r h s x = decoder (build sig r i h) s x := rfl

theorem decode_view (s : S) (a : U sig r s) :
    Desc.eval (U sig r) (decode sig r) (sig s) (view sig r s a) = decode sig r s a :=
  (eval_raiseArgs sig r (sig s) _).trans
    (exposedDecode_eq sig r (getAcc sig r a) s a.code)

theorem view_pack (i : I) (children : ∀ j, r j i → Acc r j) (s : S)
    (args : Desc.Args (Pred r i (fun j h => build sig r j (children j h))) (predDecode r) (sig s)) :
    view sig r s (pack sig r i children s args) = raiseArgs sig r (sig s) args := rfl

/-- A dependent induction step with access to every earlier-stage recursive result. -/
def Step (C : (s : S) → U sig r s → Sort w) :=
  ∀ (i : I) (children : ∀ j, r j i → Acc r j) (s : S)
    (args : Desc.Args (Pred r i (fun j h => build sig r j (children j h))) (predDecode r) (sig s)),
    (∀ t (p : Pred r i (fun j h => build sig r j (children j h)) t), C t (raise sig r t p)) →
      C s (pack sig r i children s args)

noncomputable def _inductionAt {C : (s : S) → U sig r s → Sort w}
    (step : Step sig r C) (i : I) (h : Acc r i) :
    (s : S) → (x : carrier (build sig r i h) s) → C s ⟨i, h, x⟩ :=
  @Acc.rec I r (fun i h => (s : S) → (x : carrier (build sig r i h) s) → C s ⟨i, h, x⟩)
    (fun i children ih s args => step i children s args (fun t p => ih p.stage p.lower t p.code)) i h

noncomputable def induction {C : (s : S) → U sig r s → Sort w}
    (step : Step sig r C) (s : S) (a : U sig r s) : C s a :=
  _inductionAt sig r step a.stage (getAcc sig r a) s a.code

theorem induction_pack {C : (s : S) → U sig r s → Sort w} (step : Step sig r C)
    (i : I) (children : ∀ j, r j i → Acc r j) (s : S)
    (args : Desc.Args (Pred r i (fun j h => build sig r j (children j h))) (predDecode r) (sig s)) :
    induction sig r step s (pack sig r i children s args) =
      step i children s args (fun t p => induction sig r step t (raise sig r t p)) := rfl

/-! ### Recursion along the actual children

`induction` recurses on the accessibility proof of a value's stage, and a
child's is handed down by its parent: `rollAt` hands down the reflection
axiom's, so at a closed value the recursion stops one layer down.  `Wf` is
well-foundedness along a value's actual children, its positions; it is built
from the children's own (`Mumi.IR.wfRoll`), so it is literal at a closed value, and
`inductionW` recursing on it reduces all the way.  `Wf` has one constructor
whose fields are a proof and its indices, so it eliminates into any sort. -/

/-- Well-founded along a value's actual children. -/
inductive Wf : (s : S) → U sig r s → Prop
  | mk (s : S) (a : U sig r s)
      (h : ∀ q : Desc.Pos (sig s) (view sig r s a),
        Wf (Desc.Pos.sort (sig s) (view sig r s a) q) (Desc.Pos.child (sig s) (view sig r s a) q)) : Wf s a

/-- An induction step with a value at each actual child. -/
def StepW (C : (s : S) → U sig r s → Sort w) :=
  ∀ (i : I) (children : ∀ j, r j i → Acc r j) (s : S)
    (args : Desc.Args (Pred r i (fun j h => build sig r j (children j h))) (predDecode r) (sig s)),
    Desc.IH C (sig s) (raiseArgs sig r (sig s) args) → C s (pack sig r i children s args)

noncomputable def inductionW {C : (s : S) → U sig r s → Sort w} (step : StepW sig r C)
    (s : S) (a : U sig r s) (w : Wf sig r s a) : C s a :=
  @Wf.rec S D sig I r (fun s a _ => C s a)
    (fun s a _ ih => step a.stage (fun _ p => Acc.inv (getAcc sig r a) p) s
      (_exposeArgs sig r (getAcc sig r a) s (_exposeFamily sig r (getAcc sig r a) s a.code))
      (Desc.ihOf C (sig s) (view sig r s a) ih)) s a w

theorem inductionW_pack {C : (s : S) → U sig r s → Sort w} (step : StepW sig r C)
    (i : I) (children : ∀ j, r j i → Acc r j) (s : S)
    (args : Desc.Args (Pred r i (fun j h => build sig r j (children j h))) (predDecode r) (sig s))
    (h : ∀ q : Desc.Pos (sig s) (raiseArgs sig r (sig s) args),
      Wf sig r (Desc.Pos.sort (sig s) _ q) (Desc.Pos.child (sig s) _ q)) :
    inductionW sig r step s (pack sig r i children s args) (.mk s _ h) =
      step i children s args (Desc.ihOf C (sig s) _ fun q => inductionW sig r step _ _ (h q)) := rfl

/-- Every raised child is well-founded, when every raised predecessor is. -/
theorem allRaise {i : I} {children : ∀ j, r j i → Acc r j} {s : S} (P : (s : S) → U sig r s → Prop)
    (ih : ∀ t (p : Pred r i (fun j h => build sig r j (children j h)) t), P t (raise sig r t p)) :
    (d : Desc D s) → (args : Desc.Args (Pred r i (fun j h => build sig r j (children j h))) (predDecode r) d) →
    ∀ q : Desc.Pos d (raiseArgs sig r d args), P (Desc.Pos.sort d _ q) (Desc.Pos.child d _ q) := by
  intro d
  induction d with
  | ret _ => intro _ q; cases q
  | sigma A next ih' => intro args; exact ih' args.1 args.2
  | delta A sort next ih' =>
    intro args q
    cases q with
    | inl a => exact ih _ (args.1 a)
    | inr q => exact ih' _ args.2 q

/-- Every value is well-founded along its children.  This proof is by the
accessibility of its stage, so it does not reduce at a closed value: it
stands in at children the recursion never visits. -/
theorem wfAll (s : S) (a : U sig r s) : Wf sig r s a :=
  induction sig r (C := fun s a => Wf sig r s a)
    (fun _ _ s args ih => .mk s _ (allRaise sig r (Wf sig r) ih (sig s) args)) s a

end IR.Stage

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
