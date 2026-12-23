import SectionConjecture.LogBound.Trace.Law

/-!
# The trace estimate for samples with repetitions

Proposition 12.1(1) and Lemma 22.4 (`lem:fixed5`). It suffices
to identify the distribution of the point and the angles. Distinct
choices of the remaining parameters may give the same point.
-/

open Filter Topology MeasureTheory Set

namespace SectionConjecture.LogBound.Trace

noncomputable section

variable {g m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {x : Ω → Index g m × (Fin g → ℝ)} {u : Index g m → (Fin g → ℝ) → ℝ}

/-- The observation may forget the remaining parameters. Its pushforward
is taken before imposing the working event. -/
theorem transport (hm : 1 ≤ m) (hx : MeasurePreserving x μ (law g m))
    (hu : ∀ i, IntegrableOn (u i) (angles g)) :
    Integrable (Function.uncurry u ∘ x) μ ∧
      (∫ z, Function.uncurry u (x z) ∂μ) = fullMean u := by
  have hi := integrable_law hm hu
  refine ⟨hx.integrable_comp_of_integrable hi, ?_⟩
  rw [← integral_law hm hu, ← hx.map_eq]
  exact (integral_map hx.measurable.aemeasurable
    (hx.map_eq.symm ▸ hi.aestronglyMeasurable)).symm

/-- An auxiliary cost can be smaller on exceptional lifts. Charge
only the positive loss from the averaged internal row. -/
theorem cost_le (hm : 1 ≤ m) (hx : MeasurePreserving x μ (law g m))
    (hu : ∀ i, IntegrableOn (u i) (angles g)) {Z : ℝ}
    {v : Ω → ℝ} (hv : Integrable v μ)
    (h : ∀ᵐ z ∂μ, v z ≤ Z * Function.uncurry u (x z)) :
    (∫ z, v z ∂μ) ≤ Z * fullMean u := by
  obtain ⟨hi, he⟩ := transport hm hx hu
  rw [← he, ← integral_const_mul]
  exact integral_mono_ae hv (hi.const_mul Z) h

end
end SectionConjecture.LogBound.Trace
