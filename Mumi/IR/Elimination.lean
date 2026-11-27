module

public import Mumi.IR.Stages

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
    Desc.Args (Pred r i (fun j p => build sig r j (Acc.inv h p))) (predDecode r) (sig s) :=
  cast (carrier_build sig r i (fun _ p => Acc.inv h p) s) x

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
  by
    unfold view
    rw [eval_raiseArgs]
    show _ = decoder (build sig r a.stage (_expandAccess r (getAcc sig r a))) s
      (_exposeFamily sig r (getAcc sig r a) s a.code)
    rw [decoder_cast' (build_intro sig r a.stage (fun _ p => Acc.inv (getAcc sig r a) p))]
    rfl

theorem view_pack (i : I) (children : ∀ j, r j i → Acc r j) (s : S)
    (args : Desc.Args (Pred r i (fun j h => build sig r j (children j h))) (predDecode r) (sig s)) :
    view sig r s (pack sig r i children s args) = raiseArgs sig r (sig s) args := by
  unfold view _exposeArgs _exposeFamily pack
  rw [cast_cast]
  rfl

/-- Raising what was lowered gives the fields back: a raised value is the lowered one with its
own stage and code, at another accessibility proof. -/
theorem raiseArgs_lowerArgs (wf : WellFounded r) {i : I} (children : ∀ j, r j i → Acc r j) {s : S} :
    (d : Desc D s) → (args : Desc.Args (U sig r) (decode sig r) d) →
    (h : Desc.All (U sig r) (decode sig r) (fun _ a => r a.stage i) d args) →
    raiseArgs sig r (children := children) d (lowerArgs sig r wf d args h) = args
  | .ret _, _, _ => rfl
  | .sigma A next, ⟨a, rest⟩, h =>
    congrArg (fun t => (⟨a, t⟩ : Desc.Args (U sig r) (decode sig r) (.sigma A next)))
      (raiseArgs_lowerArgs wf children (next a) rest h)
  | .delta A sort next, ⟨xs, rest⟩, h =>
    congrArg (fun t => (⟨xs, t⟩ : Desc.Args (U sig r) (decode sig r) (.delta A sort next)))
      (raiseArgs_lowerArgs wf children _ rest h.2)

/-- A rolled node's view is its fields. -/
theorem view_rollAt (wf : WellFounded r) (children : ∀ i j, r j i → Acc r j) (i : I) (s : S)
    (args : Desc.Args (U sig r) (decode sig r) (sig s))
    (bound : Desc.All (U sig r) (decode sig r) (fun _ a => r a.stage i) (sig s) args) :
    view sig r s (rollAt sig r wf children i s args bound) = args :=
  (view_pack sig r i (children i) s _).trans (raiseArgs_lowerArgs sig r wf (children i) (sig s) args bound)

/-- A dependent induction step with access to every earlier-stage recursive result. -/
def Step (C : (s : S) → U sig r s → Sort w) :=
  ∀ (i : I) (children : ∀ j, r j i → Acc r j) (s : S)
    (args : Desc.Args (Pred r i (fun j h => build sig r j (children j h))) (predDecode r) (sig s)),
    (∀ t (p : Pred r i (fun j h => build sig r j (children j h)) t), C t (raise sig r t p)) →
      C s (pack sig r i children s args)

noncomputable def _inductionAt {C : (s : S) → U sig r s → Sort w}
    (step : Step sig r C) (i : I) (h : Acc r i) :
    (s : S) → (x : carrier (build sig r i h) s) → C s ⟨i, h, x⟩ :=
  @Acc.rec' I r (fun i h => (s : S) → (x : carrier (build sig r i h) s) → C s ⟨i, h, x⟩)
    (fun i children ih s x => castRec (carrier_build sig r i children s)
      (M := fun x => C s ⟨i, .intro i children, x⟩)
      (fun args => step i children s args (fun t p => ih p.stage p.lower t p.code)) x) i h

noncomputable def induction {C : (s : S) → U sig r s → Sort w}
    (step : Step sig r C) (s : S) (a : U sig r s) : C s a :=
  _inductionAt sig r step a.stage (getAcc sig r a) s a.code

theorem induction_pack {C : (s : S) → U sig r s → Sort w} (step : Step sig r C)
    (i : I) (children : ∀ j, r j i → Acc r j) (s : S)
    (args : Desc.Args (Pred r i (fun j h => build sig r j (children j h))) (predDecode r) (sig s)) :
    induction sig r step s (pack sig r i children s args) =
      step i children s args (fun t p => induction sig r step t (raise sig r t p)) := by
  unfold induction _inductionAt
  rw [Acc.rec'_eq]
  exact castRec_cast _ _ _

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

/-- A value at every child of a raised layer, from one at every raised predecessor. -/
noncomputable def allRaiseS {i : I} {children : ∀ j, r j i → Acc r j} {s : S} (P : (s : S) → U sig r s → Sort w)
    (ih : ∀ t (p : Pred r i (fun j h => build sig r j (children j h)) t), P t (raise sig r t p)) :
    (d : Desc D s) → (args : Desc.Args (Pred r i (fun j h => build sig r j (children j h))) (predDecode r) d) →
    ∀ q : Desc.Pos d (raiseArgs sig r d args), P (Desc.Pos.sort d _ q) (Desc.Pos.child d _ q)
  | .ret _, _, q => nomatch q
  | .sigma _ next, ⟨a, rest⟩, q => allRaiseS P ih (next a) rest q
  | .delta _ _ _, ⟨xs, _⟩, .inl a => ih _ (xs a)
  | .delta _ _ next, ⟨_, rest⟩, .inr q => allRaiseS P ih (next _) rest q

theorem allRaiseS_eq {i : I} {children : ∀ j, r j i → Acc r j} {s : S} (P : (s : S) → U sig r s → Sort w)
    (F : ∀ t a, P t a) :
    (d : Desc D s) → (args : Desc.Args (Pred r i (fun j h => build sig r j (children j h))) (predDecode r) d) →
    ∀ q, allRaiseS sig r P (fun t p => F t (raise sig r t p)) d args q = F _ (Desc.Pos.child d _ q)
  | .ret _, _, q => nomatch q
  | .sigma _ next, ⟨a, rest⟩, q => allRaiseS_eq P F (next a) rest q
  | .delta _ _ _, ⟨xs, _⟩, .inl a => rfl
  | .delta _ _ next, ⟨_, rest⟩, .inr q => allRaiseS_eq P F (next _) rest q

/-- Recursion at the actual children.  `Wf` is a recursive predicate, so since the kernel
renovation (lean4#13851) it does not eliminate into data: this is `induction`, and `w` is
not looked at. -/
noncomputable def inductionW {C : (s : S) → U sig r s → Sort w} (step : StepW sig r C)
    (s : S) (a : U sig r s) (_w : Wf sig r s a) : C s a :=
  induction sig r (C := C)
    (fun i ch s args ih => step i ch s args (Desc.ihOf C (sig s) _ (allRaiseS sig r C ih (sig s) args))) s a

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
    (fun _ _ s args ih => .mk s _ (by rw [view_pack]; exact allRaise sig r (Wf sig r) ih (sig s) args)) s a

theorem inductionW_pack {C : (s : S) → U sig r s → Sort w} (step : StepW sig r C)
    (i : I) (children : ∀ j, r j i → Acc r j) (s : S)
    (args : Desc.Args (Pred r i (fun j h => build sig r j (children j h))) (predDecode r) (sig s))
    (w : Wf sig r s (pack sig r i children s args)) :
    inductionW sig r step s (pack sig r i children s args) w =
      step i children s args (Desc.ihOf C (sig s) _ fun q => inductionW sig r step _ _ (wfAll sig r _ _)) := by
  unfold inductionW
  refine (induction_pack sig r _ i children s args).trans ?_
  congr 1
  refine congrArg (Desc.ihOf C (sig s) _) ?_
  funext q
  exact allRaiseS_eq sig r C (fun t a => induction sig r _ t a) (sig s) args q

end IR.Stage
