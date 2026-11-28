module

public import Mumi.IR.Mahlo
public meta import Mumi.IR.RawDef

@[expose] public section

/-! Shared vocabulary for the experimental IR frontend. The upper representation
is a graph family; the lower representation uses the single `IR.mahlo` axiom.
Block-specific graphs, canonical predicates, and eliminators are generated.
-/

universe u v w

namespace Mumi.IR

abbrev Desc {S : Type u} (D : S → Type v) := _root_.IR.Desc D
abbrev Signature (S : Type u) (D : S → Type v) := _root_.IR.Signature S D
abbrev Args {S : Type u} {D : S → Type v} (X : S → Type u)
    (decode : (s : S) → X s → D s) {s : S} (d : Desc D s) := _root_.IR.Desc.Args X decode d

namespace Graph

def Carrier {D : Type u} (G : D → Type v) := (d : D) × G d
def decode {D : Type u} {G : D → Type v} (a : Carrier G) : D := a.1
def pack {D : Type u} {G : D → Type v} (d : D) (g : G d) : Carrier G := ⟨d, g⟩

@[elab_as_elim] def induction {D : Type u} {G : D → Type v}
    {C : Carrier G → Sort w} (f : ∀ d g, C (pack d g)) (a : Carrier G) : C a :=
  f a.1 a.2

end Graph

variable {S : Type u} {D : S → Type (u+1)} (sig : Signature S D)

noncomputable def model : _root_.IR.StageModel sig := _root_.IR.model sig
noncomputable def Raw : S → Type u := _root_.IR.Raw.U sig

/-! Every primitive has a run-time implementation on `IR.Stage.Runtime`, so
that what a lower block generates compiles: a value is its arguments with its
outputs, a field is the same object, and the reflection axiom is never run. -/

unsafe def decodeImpl (s : S) (a : Raw sig s) : D s :=
  (unsafeCast a : _root_.IR.Stage.Runtime (D s)).value

@[implemented_by decodeImpl]
def decode : (s : S) → Raw sig s → D s := _root_.IR.Raw.decode sig

unsafe def rollImpl (s : S) (args : _root_.IR.Desc.Args (Raw sig) (decode sig) (sig s)) : Raw sig s :=
  unsafeCast (_root_.IR.Stage.Runtime.mk (β := D s) (unsafeCast args)
    (_root_.IR.Desc.eval (Raw sig) (decode sig) (sig s) args))

@[implemented_by rollImpl]
def roll (s : S) (args : _root_.IR.Desc.Args (Raw sig) (decode sig) (sig s)) : Raw sig s :=
  _root_.IR.Raw.roll sig s args

unsafe def viewImpl (s : S) (a : Raw sig s) : _root_.IR.Desc.Args (Raw sig) (decode sig) (sig s) :=
  unsafeCast (unsafeCast a : _root_.IR.Stage.Runtime (D s)).args

@[implemented_by viewImpl]
def view (s : S) (a : Raw sig s) :
    _root_.IR.Desc.Args (Raw sig) (decode sig) (sig s) := _root_.IR.Raw.view sig s a

unsafe def inductionImpl {C : (s : S) → Raw sig s → Sort w}
    (step : _root_.IR.Stage.Step sig (model sig).lt C) (s : S) (a : Raw sig s) : C s a :=
  unsafeCast (step (unsafeCast ()) (unsafeCast ()) s (unsafeCast (viewImpl sig s a))
    (fun t p => unsafeCast (inductionImpl step t (unsafeCast p))))

@[elab_as_elim, implemented_by inductionImpl]
def induction {C : (s : S) → Raw sig s → Sort w}
    (step : _root_.IR.Stage.Step sig (model sig).lt C) (s : S) (a : Raw sig s) : C s a :=
  _root_.IR.Raw.induction sig step s a

/-- Well-founded along a value's actual children (`IR.Stage.Wf`): what the
recursion recurses on, literal at every closed value. -/
abbrev Wf (s : S) (a : Raw sig s) : Prop := _root_.IR.Raw.Wf sig s a

/-- A rolled value's children are its fields: every position of a rolled
value is well-founded by its field's own proof.  A `raw_def`, as `wfRoll`, so
that it unfolds wherever the recursion is reduced. -/
raw_def allPos {S : Type u} {D : S → Type v} (sig : _root_.IR.Signature S D) {I : Type u}
    (r : I → I → Prop) (wf : WellFounded r) (children : ∀ i j, r j i → Acc r j) {i : I} {s : S} (d : _root_.IR.Desc D s)
    (args : _root_.IR.Desc.Args (_root_.IR.Stage.U sig r) (_root_.IR.Stage.decode sig r) d)
    (bound : _root_.IR.Desc.All (_root_.IR.Stage.U sig r) (_root_.IR.Stage.decode sig r) (fun _ a => r a.stage i) d args)
    (hw : _root_.IR.Desc.All (_root_.IR.Stage.U sig r) (_root_.IR.Stage.decode sig r)
      (fun t a => _root_.IR.Stage.Wf sig r t a) d args) :
    ∀ q : _root_.IR.Desc.Pos d (_root_.IR.Stage.raiseArgs sig r (children := children i) d
        (_root_.IR.Stage.lowerArgs sig r wf d args bound)),
      _root_.IR.Stage.Wf sig r (_root_.IR.Desc.Pos.sort d _ q) (_root_.IR.Desc.Pos.child d _ q) := by
  induction d with
  | ret _ => intro q; cases q
  | sigma A next ih => exact ih args.1 args.2 bound hw
  | delta A sort next ih =>
    -- by cases, not `.1`: `And.left` is a theorem, which `Meta` does not unfold
    obtain ⟨here, rest⟩ := hw
    intro q
    cases q with
    | inl a => exact here a
    | inr q => exact ih _ args.2 bound.2 rest q

/-- A rolled value is well-founded by its fields' own proofs. -/
raw_def wfRoll {S : Type u} {D : S → Type (u+1)} (sig : Signature S D) (s : S)
    (args : _root_.IR.Desc.Args (Raw sig) (decode sig) (sig s))
    (h : _root_.IR.Desc.All (Raw sig) (decode sig) (fun t a => Wf sig t a) (sig s) args) :
    Wf sig s (roll sig s args) :=
  .mk s _ ((_root_.IR.Stage.view_pack sig (model sig).lt _ _ s _).symm ▸
    allPos sig (model sig).lt (model sig).wf (_root_.IR.childAcc sig) (sig s) args ((model sig).bound s args).property h)

theorem wfAll (s : S) (a : Raw sig s) : Wf sig s a := _root_.IR.Stage.wfAll sig (model sig).lt s a

unsafe def inductionWImpl {C : (s : S) → Raw sig s → Sort w}
    (step : _root_.IR.Stage.StepW sig (model sig).lt C) (s : S) (a : Raw sig s) (_ : Wf sig s a) : C s a :=
  let args := viewImpl sig s a
  unsafeCast (step (unsafeCast ()) (unsafeCast ()) s (unsafeCast args)
    (unsafeCast (_root_.IR.Desc.ihOf C (sig s) args
      fun q => inductionWImpl step _ (_root_.IR.Desc.Pos.child (sig s) args q) lcProof)))

@[elab_as_elim, implemented_by inductionWImpl]
def inductionW {C : (s : S) → Raw sig s → Sort w}
    (step : _root_.IR.Stage.StepW sig (model sig).lt C) (s : S) (a : Raw sig s) (h : Wf sig s a) : C s a :=
  _root_.IR.Raw.inductionW sig step s a h

/-! ### One layer, by equation

Since the kernel renovation (lean4#13851) a stage is built by `Acc.rec'`, which unfolds only by
equation: a rolled value's view, decode and recursion are its fields' by these, not by `rfl`. -/

@[simp] theorem view_roll (s : S) (args : _root_.IR.Desc.Args (Raw sig) (decode sig) (sig s)) :
    view sig s (roll sig s args) = args :=
  _root_.IR.Stage.view_rollAt sig (model sig).lt (model sig).wf (_root_.IR.childAcc sig) _ s args _

@[simp] theorem decode_roll (s : S) (args : _root_.IR.Desc.Args (Raw sig) (decode sig) (sig s)) :
    decode sig s (roll sig s args) = _root_.IR.Desc.eval (Raw sig) (decode sig) (sig s) args :=
  _root_.IR.Raw.decode_roll sig s args

theorem induction_roll {C : (s : S) → Raw sig s → Sort w}
    (step : _root_.IR.Stage.Step sig (model sig).lt C) (s : S)
    (args : _root_.IR.Desc.Args (Raw sig) (decode sig) (sig s)) :
    @induction _ _ sig C step s (roll sig s args) =
      step _ (_root_.IR.childAcc sig _) s
        (_root_.IR.Stage.lowerArgs sig (model sig).lt (model sig).wf (sig s) args ((model sig).bound s args).property)
        (fun t p => @induction _ _ sig C step t (_root_.IR.Stage.raise sig (model sig).lt t p)) :=
  _root_.IR.Stage.induction_pack sig (model sig).lt step _ _ s _

theorem inductionW_roll {C : (s : S) → Raw sig s → Sort w}
    (step : _root_.IR.Stage.StepW sig (model sig).lt C) (s : S)
    (args : _root_.IR.Desc.Args (Raw sig) (decode sig) (sig s)) (h : Wf sig s (roll sig s args)) :
    @inductionW _ _ sig C step s (roll sig s args) h =
      step _ (_root_.IR.childAcc sig _) s
        (_root_.IR.Stage.lowerArgs sig (model sig).lt (model sig).wf (sig s) args ((model sig).bound s args).property)
        (_root_.IR.Desc.ihOf C (sig s) _ fun q => @inductionW _ _ sig C step _ _ (wfAll sig _ _)) :=
  _root_.IR.Stage.inductionW_pack sig (model sig).lt step _ _ s _ h

theorem view_pack (i : (model sig).Level) (children : ∀ j, (model sig).lt j i → Acc (model sig).lt j) (s : S)
    (args : _root_.IR.Desc.Args (_root_.IR.Stage.Pred (model sig).lt i
      (fun j h => _root_.IR.Stage.build sig (model sig).lt j (children j h))) (_root_.IR.Stage.predDecode (model sig).lt) (sig s)) :
    view sig s (_root_.IR.Stage.pack sig (model sig).lt i children s args) =
      _root_.IR.Stage.raiseArgs sig (model sig).lt (sig s) args :=
  _root_.IR.Stage.view_pack sig (model sig).lt i children s args

/-- A cast is the same value, to `HEq`. -/
theorem cast_heq_iff {α β γ : Sort u} (h : α = β) (a : α) (b : γ) : HEq (cast h a) b ↔ HEq a b := by
  subst h; rfl

theorem heq_cast_iff {α β γ : Sort u} (h : α = β) (a : α) (b : γ) : HEq b (cast h a) ↔ HEq b a := by
  subst h; rfl

/-- A dependent function at equal arguments. -/
theorem dcongrArg {α : Sort u} {β : α → Sort v} (f : (a : α) → β a) {a b : α} (h : a = b) :
    HEq (f a) (f b) := by subst h; rfl

/-- Function types equal at equal codomains. -/
theorem pi_congr {α : Sort u} {β γ : α → Sort v} (h : ∀ a, β a = γ a) :
    ((a : α) → β a) = ((a : α) → γ a) := by
  have : β = γ := funext h
  subst this; rfl

/-- A function of a value and a proof about it, at an equal value: the proof carried along. -/
theorem dcongr {α : Sort u} {P : α → Sort v} {β : Sort w} (f : (a : α) → P a → β) {x y : α} (h : x = y)
    (p : P x) : f x p = f y (h ▸ p) := by subst h; rfl

variable {I : Type u} (r : I → I → Prop)

unsafe def packImpl (i : I) (children : ∀ j, r j i → Acc r j) (s : S)
    (args : Args (_root_.IR.Stage.Pred r i (fun j h => _root_.IR.Stage.build sig r j (children j h)))
      (_root_.IR.Stage.predDecode r) (sig s)) : _root_.IR.Stage.U sig r s :=
  -- the fields are values, and read as such
  unsafeCast (_root_.IR.Stage.Runtime.mk (β := D s) (unsafeCast args)
    (_root_.IR.Desc.eval (Raw sig) (decode sig) (sig s) (unsafeCast args)))

@[implemented_by packImpl]
def pack (i : I) (children : ∀ j, r j i → Acc r j) (s : S)
    (args : Args (_root_.IR.Stage.Pred r i (fun j h => _root_.IR.Stage.build sig r j (children j h)))
      (_root_.IR.Stage.predDecode r) (sig s)) : _root_.IR.Stage.U sig r s :=
  _root_.IR.Stage.pack sig r i children s args

unsafe def raiseImpl {i : I} {children : ∀ j, r j i → Acc r j} (s : S)
    (p : _root_.IR.Stage.Pred r i (fun j h => _root_.IR.Stage.build sig r j (children j h)) s) :
    _root_.IR.Stage.U sig r s := unsafeCast p

@[implemented_by raiseImpl]
def raise {i : I} {children : ∀ j, r j i → Acc r j} (s : S)
    (p : _root_.IR.Stage.Pred r i (fun j h => _root_.IR.Stage.build sig r j (children j h)) s) :
    _root_.IR.Stage.U sig r s := _root_.IR.Stage.raise sig r s p

/-- A raised predecessor's decode is its own: what a step reads of a field. -/
theorem decode_raise {S : Type u} {D : S → Type (u+1)} (sig : Signature S D) {i : (model sig).Level}
    {children : ∀ j, (model sig).lt j i → Acc (model sig).lt j} (s : S)
    (p : _root_.IR.Stage.Pred (model sig).lt i (fun j h => _root_.IR.Stage.build sig (model sig).lt j (children j h)) s) :
    decode sig s (raise sig (model sig).lt (children := children) s p) = _root_.IR.Stage.predDecode (model sig).lt s p :=
  rfl

end Mumi.IR
