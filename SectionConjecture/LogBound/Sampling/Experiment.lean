import SectionConjecture.LogBound.Sampling.Law
import SectionConjecture.LogBound.Realization.Orbit

/-!
# The arithmetic experiment with its prescribed private action

Lemma 23.2 (`lem:orbit`) and §23.8. The finite colour can depend
on the arithmetic data. It stays fixed when translating the private
coordinate. The event for a replica is allowed to depend on the full
sample and the angle.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SectionConjecture.LogBound.Sampling

noncomputable section

open Flags Flags.PhaseTests

/-- Data at one scale and one list depth. The auxiliary law may
depend on the shared parameter and on the cloud index. -/
structure Model where
  Ω : Type
  [space : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  Y : ℕ → Type
  [aux : ∀ b, MeasurableSpace (Y b)]
  κ : ∀ b, Kernel Ω (Y b)
  [markov : ∀ b, IsMarkovKernel (κ b)]
  d : ℕ
  colors : ℕ
  label : ∀ b, Ω × Y b → Fin colors
  bad : ∀ b, ℕ → Set ((Ω × Y b) × UnitAddTorus (Fin d))
  measurable : ∀ b j, MeasurableSet (bad b j)

attribute [local instance] Model.space Model.prob Model.aux Model.markov

namespace Model

variable (B : Model)

/-- The independent angle is sampled after the arithmetic pair. -/
def product (b : ℕ) := (B.μ ⊗ₘ B.κ b).prod (law B.d)

/-- Translation preserves the law even with the starting angle
sampled first, as required for the common subsequence argument. -/
def experiment : Experiment where
  Θ := B.Ω × UnitAddTorus (Fin B.d)
  Y := B.Y
  μ := B.μ.prod (law B.d)
  κ b := Kernel.prodMkRight _ (B.κ b)
  shift := Prod.map id (fun w => w + (rotation B.d).choose)
  invariant _ := lift_preserving
    ((MeasurePreserving.id B.μ).prod (rotation B.d).choose_spec.1) (fun _ => rfl)
  fail b j := group ⁻¹' B.bad b j
  measurable b j := (B.measurable b j).preimage
    (group_preserving B.μ (B.κ b) (law B.d)).measurable
  colors := B.colors
  color b z := B.label b (group z).1

/-- The private rotation uses the translation fixed before any
auxiliary choices. -/
def action : Realization.Rotation B.experiment where
  n := B.d
  v := (rotation B.d).choose
  average := (rotation B.d).choose_spec.2
  angle := Prod.snd
  shift _ := rfl

/-- Use the independent product when estimating a test. -/
theorem regroup (b : ℕ) :
    MeasurePreserving group (B.experiment.μ ⊗ₘ B.experiment.κ b) (B.product b) :=
  group_preserving B.μ (B.κ b) (law B.d)

/-- The same arithmetic pair is used along the whole private orbit. -/
def pair (r : B.experiment.Outcome) (l : ℕ) : B.Ω × B.Y (r.index l) :=
  (r.phase.1, r.sample l)

/-- All positions have the finite label fixed on the subsequence. -/
theorem fixed (r : B.experiment.Outcome) (l : ℕ) :
    B.label (r.index l) (B.pair r l) = r.mark := r.fixed l

/-- Success is measured at the very same phase as the later
complex readings. Neither the parameter nor the auxiliary data
change with the orbit position or the replica. -/
theorem ok (r : B.experiment.Outcome) (j l i : ℕ) :
    r.ok j l i ↔
      (B.pair r l, B.action.angle r.phase + i • B.action.v) ∉ B.bad (r.index l) j := by
  have fst : (B.experiment.shift^[i] r.phase).1 = r.phase.1 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply']; exact ih
  rw [Realization.orbit_ok, ← B.action.iterate]
  change ((_, _), _) ∉ B.bad _ _ ↔ _
  rw [fst]
  rfl

end Model

end
end SectionConjecture.LogBound.Sampling
