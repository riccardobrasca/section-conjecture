import SectionConjecture.LogBound.Trace.Moving

/-!
# Probability law for the trace estimate

Lemma 22.4 (`lem:fixed5`). Express the quadrature in the
trace estimate as integration for the independent pair of a uniform
division point and a uniform angle in the full product of circles.
-/

open Filter Topology MeasureTheory Set

namespace SectionConjecture.LogBound.Trace

noncomputable section

open ProbabilityTheory
open scoped ENNReal

variable {g m : ℕ}

/-- Uniform probability on the box of angular parameters. -/
def angular (g : ℕ) := ProbabilityTheory.cond volume (angles g)

/-- Uniform probability on the unconditioned fibre when `m` is positive. -/
def fibre (g m : ℕ) := ProbabilityTheory.cond (Measure.count : Measure (Index g m)) univ

/-- Joint distribution, before imposing the working event. -/
def law (g m : ℕ) := (fibre g m).prod (angular g)

private theorem angles_mass :
    (volume (angles g)).toReal = (2 * Real.pi) ^ g := by
  have h : (0 : Fin g → ℝ) ≤ (fun _ => 2 * Real.pi) := fun _ => by
    change (0 : ℝ) ≤ 2 * Real.pi
    positivity
  simp [angles, Real.volume_Icc_pi_toReal h]

private theorem count_mass :
    ((Measure.count : Measure (Index g m)) univ).toReal = (m : ℝ) ^ (2 * g) := by
  rw [Measure.count_apply_finite _ finite_univ]
  simp [Index]

private theorem angular_prob (g : ℕ) : IsProbabilityMeasure (angular g) := by
  have h := ENNReal.toReal_pos_iff.mp (show 0 < (volume (angles g)).toReal by
    rw [angles_mass]
    positivity)
  exact cond_isProbabilityMeasure_of_finite h.1.ne' h.2.ne

private theorem fibre_prob (g : ℕ) (hm : 1 ≤ m) : IsProbabilityMeasure (fibre g m) := by
  have h := ENNReal.toReal_pos_iff.mp
    (show 0 < ((Measure.count : Measure (Index g m)) univ).toReal by
      rw [count_mass]
      positivity)
  exact cond_isProbabilityMeasure_of_finite h.1.ne' h.2.ne

/-- Each factor is a probability, even in dimension zero. -/
theorem law_prob (g : ℕ) (hm : 1 ≤ m) : IsProbabilityMeasure (law g m) := by
  let _ := angular_prob g
  let _ := fibre_prob g hm
  unfold law
  infer_instance

/-- Integrability on every slice suffices, with no joint measurability
hypothesis on a choice of representatives. -/
theorem integrable_law (hm : 1 ≤ m) {u : Index g m → (Fin g → ℝ) → ℝ}
    (hu : ∀ i, IntegrableOn (u i) (angles g)) :
    Integrable (Function.uncurry u) (law g m) := by
  let _ := angular_prob g
  let _ := fibre_prob g hm
  have h : (volume (angles g))⁻¹ ≠ ∞ := by
    exact ENNReal.inv_ne_top.mpr (ENNReal.toReal_pos_iff.mp
      (show 0 < (volume (angles g)).toReal by
        rw [angles_mass]
        positivity)).1.ne'
  have hi (i) : Integrable (u i) (angular g) := (hu i).smul_measure h
  let v (i : Index g m) : Index g m × (Fin g → ℝ) → ℝ :=
    (Prod.fst ⁻¹' {i}).indicator fun z => u i z.2
  have he : Function.uncurry u = fun z => ∑ i, v i z := by
    funext z
    simp [v, indicator, Function.uncurry]
  rw [he]
  exact integrable_finsetSum _ fun i _ => ((hi i).comp_snd (fibre g m)).indicator
    (measurable_fst (measurableSet_singleton i))

/-- The product probability gives the exact normalization used by
the angular estimate. -/
theorem integral_law (hm : 1 ≤ m) {u : Index g m → (Fin g → ℝ) → ℝ}
    (hu : ∀ i, IntegrableOn (u i) (angles g)) :
    ∫ z, Function.uncurry u z ∂law g m = fullMean u := by
  let _ := angular_prob g
  let _ := fibre_prob g hm
  rw [law, integral_prod _ (integrable_law hm hu)]
  simp only [fibre, angular, ProbabilityTheory.cond, Measure.restrict_univ,
    integral_smul_measure, ENNReal.toReal_inv, count_mass, angles_mass, smul_eq_mul,
    integral_count]
  rfl

end
end SectionConjecture.LogBound.Trace
