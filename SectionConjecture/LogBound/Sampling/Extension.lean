import SectionConjecture.LogBound.Sampling.Templates

/-!
# Cost of adding the template conditions

Section 23.8, application of Lemma 23.2 (`lem:orbit`).
Add the probability of the union of the template exceptions
to the cloud allowance. All costs assigned to the original
marked means are kept unchanged.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SectionConjecture.LogBound.Sampling

noncomputable section

open Flags Flags.PhaseTests

attribute [local instance] Model.space Model.prob Model.aux Model.markov

variable {B : Model} {l : Filter ℕ} {s : ℕ → ℕ}

namespace Templates

variable (T : Templates B) {j m n : ℕ} {bound : Fin n → ℝ}

/-- The arithmetic marginal is the conditional pair before the
independent private angle is sampled. -/
theorem marginal (B : Model) (b : ℕ) :
    MeasurePreserving (Prod.fst ∘ group)
      (B.experiment.μ ⊗ₘ B.experiment.κ b) (B.μ ⊗ₘ B.κ b) :=
  (measurePreserving_fst (ν := law B.d)).comp (B.regroup b)

/-- One extra indicator covers every new template failure.
The cost is its mass on the arithmetic marginal alone. -/
theorem extend {ε δ : ℝ} (h : B.experiment.Moments (s m) j bound ε)
    (hT : (B.μ ⊗ₘ B.κ (s m)).real (T.reject (s m) j m) ≤ δ) {η : ℝ} (hη : ε + δ ≤ η) :
    (T.retain s).experiment.Moments m j bound η := by
  obtain ⟨bad, cost, hb, hc, hcover, hmass, hcost⟩ := h
  let E : Set (B.experiment.Θ × B.experiment.Y (s m)) :=
    (Prod.fst ∘ group) ⁻¹' T.reject (s m) j m
  have hp := marginal B (s m)
  have he := T.measurable_reject (s m) j m
  have hm : MeasurableSet E := he.preimage hp.measurable
  have hi : Integrable (E.indicator 1 : _ → ℝ)
      (B.experiment.μ ⊗ₘ B.experiment.κ (s m)) := (integrable_const _).indicator hm
  refine ⟨bad + E.indicator 1, cost, hb.add hi, hc, ?_, ?_, hcost⟩
  · filter_upwards [hcover] with z hz
    have h₀ : 0 ≤ (E.indicator 1 z : ℝ) := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    refine ⟨add_nonneg hz.1 h₀, hz.2.1, ?_⟩
    rintro (ha | ht)
    · exact (hz.2.2 ha).imp_left fun h => h.trans (le_add_of_nonneg_right h₀)
    · have h₁ : (E.indicator 1 z : ℝ) = 1 :=
        Set.indicator_of_mem (show z ∈ E from ht) _
      exact Or.inl (h₁.ge.trans (le_add_of_nonneg_left hz.1))
  · refine le_trans ?_ hη
    refine (integral_add hb hi).trans_le (add_le_add hmass ?_)
    exact (integral_indicator_one hm).trans_le
      ((hp.measureReal_preimage he.nullMeasurableSet).trans_le hT)

end Templates

end
end SectionConjecture.LogBound.Sampling
