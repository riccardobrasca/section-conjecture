import SectionConjecture.LogBound.Sampling.Experiment

/-!
# Testing the first moments on the independent product

Equations (23.1)–(23.3) and Lemma 23.2 (`lem:orbit`).
Each cost can be a function of the full list of markings. Only
the mean cost needs an integral estimate over the product law.
A separate exception set accounts for the cloud approximations.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SectionConjecture.LogBound.Sampling

noncomputable section

open Flags Flags.PhaseTests

private theorem embedding {Ω X T : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace T] :
    MeasurableEmbedding (group : (Ω × T) × X → (Ω × X) × T) := by
  let e : (Ω × T) × X ≃ᵐ (Ω × X) × T :=
    { toFun := group
      invFun := group
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := show Measurable (@group Ω X T) by unfold group; fun_prop
      measurable_invFun := show Measurable (@group Ω T X) by unfold group; fun_prop }
  exact e.measurableEmbedding

attribute [local instance] Model.space Model.prob Model.aux Model.markov

namespace Model

variable (B : Model)

/-- A sample for taking the iterated expectation in §23.8. -/
abbrev Point (b : ℕ) := (B.Ω × B.Y b) × UnitAddTorus (Fin B.d)

/-- Charge the cloud exceptions once, then use the conditional
expectation over the private torus at fixed arithmetic data. -/
theorem moments {b j n : ℕ} {bound : Fin n → ℝ} {ε : ℝ}
    (E : Set (B.Point b)) (meas : MeasurableSet E)
    (cost : Fin n → B.Point b → ℝ) (hc : ∀ a, Integrable (cost a) (B.product b))
    (cover : ∀ᵐ z ∂B.product b, (∀ a, 0 ≤ cost a z) ∧
      (z ∈ B.bad b j → z ∈ E ∨ ∃ a, 1 ≤ cost a z))
    (mass : (B.product b).real E ≤ ε)
    (hc' : ∀ a, (∫ x, ∫ w, cost a (x, w) ∂law B.d ∂(B.μ ⊗ₘ B.κ b)) ≤ bound a) :
    B.experiment.Moments b j bound ε := by
  have hp := B.regroup b
  have : IsProbabilityMeasure (B.product b) := by unfold product; infer_instance
  let bad := E.indicator (1 : B.Point b → ℝ)
  have hi : Integrable bad (B.product b) := (integrable_const _).indicator meas
  refine ⟨bad ∘ group, fun a => cost a ∘ group, hp.integrable_comp_of_integrable hi,
    fun a => hp.integrable_comp_of_integrable (hc a), ?_, ?_, ?_⟩
  · filter_upwards [hp.quasiMeasurePreserving.tendsto_ae.eventually cover] with z hz
    refine ⟨?_, hz.1, fun h => (hz.2 h).imp_left fun hE => ?_⟩
    · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    · exact (Set.indicator_of_mem hE (1 : B.Point b → ℝ)).ge
  · exact (hp.integral_comp embedding bad).trans_le ((integral_indicator_one meas).trans_le mass)
  · exact fun a => (hp.integral_comp embedding (cost a)).trans_le
      ((integral_prod _ (hc a)).trans_le (hc' a))

end Model

end
end SectionConjecture.LogBound.Sampling
