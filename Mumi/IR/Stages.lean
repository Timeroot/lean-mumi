module

public import Mumi.IR.Description

@[expose] public section

/-! The axiom-free accessibility construction for an arbitrary indexed IR signature. -/

set_option maxRecDepth 3000
set_option linter.defProp false

universe u v w w'

namespace IR

structure Family (S : Type u) (D : S → Type v) where
  carrier : S → Type u
  decode : (s : S) → carrier s → D s

def carrier {S : Type u} {D : S → Type v} (f : Family S D) := f.carrier
def decoder {S : Type u} {D : S → Type v} (f : Family S D) := f.decode

namespace Stage

variable {S : Type u} {D : S → Type v} (sig : Signature S D)
variable {I : Type u} (r : I → I → Prop)

structure Pred (i : I) (prev : ∀ j, r j i → Family S D) (s : S) : Type u where
  stage : I
  lower : r stage i
  code : carrier (prev stage lower) s

/-- What a value is at run time: its constructor arguments and its outputs,
computed once when it was built.  A node's field is the same object as the
value it came from, and stages and their proofs are never looked at, so nothing
below the reflection axiom runs. -/
structure Runtime (β : Type v) : Type v where
  args : Array Unit
  value : β

unsafe def predDecodeImpl {i : I} {prev : ∀ j, r j i → Family S D} (s : S) (p : Pred r i prev s) : D s :=
  (unsafeCast p : Runtime (D s)).value

@[implemented_by predDecodeImpl]
def predDecode {i : I} {prev : ∀ j, r j i → Family S D} (s : S) (p : Pred r i prev s) : D s :=
  decoder (prev p.stage p.lower) s p.code

def step (i : I) (prev : ∀ j, r j i → Family S D) : Family S D :=
  ⟨fun s => Desc.Args (Pred r i prev) (predDecode r) (sig s),
    fun s => Desc.eval (Pred r i prev) (predDecode r) (sig s)⟩

noncomputable def build (i : I) (h : Acc r i) : Family S D :=
  @Acc.rec' I r (fun _ _ => Family S D) (fun i _ ih => step sig r i ih) i h

/-- `build`'s unfolding.  Since the kernel renovation (lean4#13851) `Acc` has no large
elimination: `Acc.rec'` is by choice, and this holds only as an equation. -/
theorem build_intro (i : I) (children : ∀ j, r j i → Acc r j) :
    build sig r i (.intro i children) = step sig r i (fun j h => build sig r j (children j h)) :=
  Acc.rec'_intro _ i children

/-- A node's code is its fields, along `build_intro`. -/
theorem carrier_build (i : I) (children : ∀ j, r j i → Acc r j) (s : S) :
    carrier (build sig r i (.intro i children)) s =
      Desc.Args (Pred r i (fun j h => build sig r j (children j h))) (predDecode r) (sig s) :=
  congrArg (fun F => carrier F s) (build_intro sig r i children)

end Stage

/-- Eliminate a value along a cast, by eliminating its image. -/
def castRec {α β : Sort w} (e : α = β) {M : α → Sort w'} (f : (b : β) → M (cast e.symm b)) (a : α) : M a :=
  (cast_cast e e.symm a ▸ f (cast e a) : M (cast (e.trans e.symm) a))

theorem castRec_cast {α β : Sort w} (e : α = β) {M : α → Sort w'} (f : (b : β) → M (cast e.symm b)) (b : β) :
    castRec e f (cast e.symm b) = f b := by subst e; rfl

theorem decoder_cast {S : Type u} {D : S → Type v} {F G : Family S D} (h : F = G) (s : S)
    (x : carrier G s) :
    decoder F s (cast (congrArg (fun F => carrier F s) h.symm) x) = decoder G s x := by subst h; rfl

theorem decoder_cast' {S : Type u} {D : S → Type v} {F G : Family S D} (h : F = G) (s : S)
    (x : carrier F s) :
    decoder F s x = decoder G s (cast (congrArg (fun F => carrier F s) h) x) := by subst h; rfl

namespace Stage
variable {S : Type u} {D : S → Type v} (sig : Signature S D)
variable {I : Type u} (r : I → I → Prop)

structure U (s : S) : Type u where
  stage : I
  access : Acc r stage
  code : carrier (build sig r stage access) s

def getAcc {s : S} (a : U sig r s) : Acc r a.stage :=
  @U.rec S D sig I r s (fun a => Acc r a.stage) (fun _ ac _ => ac) a

noncomputable def decode (s : S) (a : U sig r s) : D s :=
  decoder (build sig r a.stage (getAcc sig r a)) s a.code

noncomputable def pack (i : I) (children : ∀ j, r j i → Acc r j) (s : S)
    (args : Desc.Args (Pred r i (fun j h => build sig r j (children j h))) (predDecode r) (sig s)) :
    U sig r s := ⟨i, .intro i children, cast (carrier_build sig r i children s).symm args⟩

theorem decode_pack (i : I) (children : ∀ j, r j i → Acc r j) (s : S)
    (args : Desc.Args (Pred r i (fun j h => build sig r j (children j h))) (predDecode r) (sig s)) :
    decode sig r s (pack sig r i children s args) = Desc.eval (Pred r i _) (predDecode r) (sig s) args :=
  decoder_cast (build_intro sig r i children) s args

variable (wf : WellFounded r)

/-- A field is lowered into the family of the proofs `wf` gives; a rolled node
hands its children other proofs (`rollAt`'s `children`), the same families
by proof irrelevance.  A child decodes inside its parent through the proof
its parent hands it, and only where that is a literal `Acc.intro`.  It must
also be stuck exactly where the child is a variable: iota on the parent's
`build` hands a child the recursor term `Acc.rec _ j (children j h)`, not
`build j _`, and the kernel normalises a recursor's major before comparing,
so were the parent's proof to reduce at a variable child while that child's
own `Acc.rec _ j a.access` does not, every open-term decoder equation would
break.  (Tried 2026-11-09: `Acc.intro` unfolded a literal `n` deep, uniform
in the child, broke `El_pi` in the kernel and in `Meta`.)  `IR.flaggedAcc`
meets both: it matches on a flag in the child's stage first. -/
noncomputable def lower {i : I} (s : S) (a : U sig r s) (h : r a.stage i) :
    Pred r i (fun j _ => build sig r j (wf.apply j)) s := ⟨a.stage, h, a.code⟩

theorem decode_lower {i : I} (s : S) (a : U sig r s) (h : r a.stage i) :
    predDecode r s (lower sig r wf (i := i) s a h) = decode sig r s a := rfl

/-- Function-level preservation avoids assuming function extensionality in the backend. -/
theorem decode_lowerAll {i : I} :
    (fun s (a : U sig r s) (h : r a.stage i) => predDecode r s (lower sig r wf s a h)) =
      (fun s (a : U sig r s) (_ : r a.stage i) => decode sig r s a) := rfl

/-- `Desc.mapAll` at `lower`, without a transport: `predDecode` of a lowered
value is `decode` of it definitionally, so no equation has to be carried and
nothing is cast.  Reducing through a node therefore never has to compare a
lowered decode with a reduced one, which the transport's `Eq.rec` would. -/
noncomputable def lowerArgs {i : I} :
    (d : Desc D s) → (args : Desc.Args (U sig r) (decode sig r) d) →
    Desc.All (U sig r) (decode sig r) (fun _ a => r a.stage i) d args →
    Desc.Args (Pred r i (fun j _ => build sig r j (wf.apply j))) (predDecode r) d
  | .ret _, _, _ => PUnit.unit
  | .sigma _ next, ⟨a, rest⟩, h => ⟨a, lowerArgs (next a) rest h⟩
  | .delta _ sort next, ⟨xs, rest⟩, h =>
    ⟨fun a => lower sig r wf (sort a) (xs a) (h.1 a),
      lowerArgs (next (fun a => decode sig r (sort a) (xs a))) rest h.2⟩

theorem eval_lowerArgs {i : I} (d : Desc D s) (args : Desc.Args (U sig r) (decode sig r) d)
    (h : Desc.All (U sig r) (decode sig r) (fun _ a => r a.stage i) d args) :
    Desc.eval _ (predDecode r) d (lowerArgs sig r wf d args h) =
      Desc.eval (U sig r) (decode sig r) d args := by
  induction d with
  | ret value => rfl
  | sigma A next ih => exact ih args.1 args.2 h
  | delta A sort next ih => exact ih _ args.2 h.2

/-- A node at stage `i` from its fields, handing its children the accessibility
proofs `children`.  The fields' code is lowered at the proofs `wf` gives; any
other proofs build the same families, since proofs are irrelevant. -/
noncomputable def rollAt (children : ∀ i j, r j i → Acc r j) (i : I) (s : S)
    (args : Desc.Args (U sig r) (decode sig r) (sig s))
    (bound : Desc.All (U sig r) (decode sig r) (fun _ a => r a.stage i) (sig s) args) : U sig r s :=
  pack sig r i (children i) s (lowerArgs sig r wf (sig s) args bound)

theorem decode_rollAt (children : ∀ i j, r j i → Acc r j) (i : I) (s : S)
    (args : Desc.Args (U sig r) (decode sig r) (sig s))
    (bound : Desc.All (U sig r) (decode sig r) (fun _ a => r a.stage i) (sig s) args) :
    decode sig r s (rollAt sig r wf children i s args bound) = Desc.eval (U sig r) (decode sig r) (sig s) args :=
  (decoder_cast (build_intro sig r i (children i)) s _).trans (eval_lowerArgs sig r wf (sig s) args bound)

end Stage

/-- The stages of the reflection axiom, flagged: a stage is a level and a
`Bool` the engine sets, related by the levels alone.  The flag is the one part
of a stage that is a constructor at a closed value and a projection at a
variable, so an accessibility proof can match on it first: literal for a
closed child, stuck for a variable one (`IR.flaggedAcc`). -/
def Flagged (L : Type u) := L × Bool

/-- The flagged stages' relation: the levels'. -/
def flagLt {L : Type u} (lt : L → L → Prop) (x y : Flagged L) : Prop := lt x.1 y.1

/-- Only stage existence and closure are assumed; the IR types and equations are derived. -/
structure StageModel {S : Type u} {D : S → Type v} (sig : Signature S D) where
  Level : Type u
  lt : Level → Level → Prop
  wf : WellFounded lt
  bound : ∀ s (args : Desc.Args (Stage.U sig lt) (Stage.decode sig lt) (sig s)),
    {i : Level // Desc.All (Stage.U sig lt) (Stage.decode sig lt) (fun _ a => lt a.stage i) (sig s) args}

end IR
