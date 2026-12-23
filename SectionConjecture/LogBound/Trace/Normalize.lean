import SectionConjecture.LogBound.Trace.Moving

/-!
# Rescaling the angular estimate

Lemma 22.4 (`lem:fixed5`). Remove the normalization by a
uniform positive bound after taking the positive part of the
difference of the two averages.
-/

open Filter Topology MeasureTheory Set

namespace SectionConjecture.LogBound.Trace

noncomputable section

variable {g m : ℕ} {S : Set (Space g)} {f : Space g → ℝ} {M : ℝ}

/-- Multiplying by the reciprocal of a positive bound preserves
the submean inequality and upper semicontinuity. -/
theorem PshOn.normalize (h : PshOn f S) (hM : 0 < M) :
    PshOn (fun x => M⁻¹ * f x) S := by
  constructor
  · intro x hx a ha
    exact (h.1 x hx _ ((inv_mul_lt_iff₀ hM).mp ha)).mono fun _ hy =>
      (inv_mul_lt_iff₀ hM).mpr hy
  intro x hx v
  filter_upwards [h.2 x hx v] with r hr
  have he : Real.circleAverage (fun z : ℂ => M⁻¹ * f (x + z • v)) 0 r =
      M⁻¹ * Real.circleAverage (fun z : ℂ => f (x + z • v)) 0 r :=
    Real.circleAverage_fun_smul (a := M⁻¹) (f := fun z : ℂ => f (x + z • v))
  exact (mul_le_mul_of_nonneg_left hr (inv_pos.mpr hM).le).trans_eq he.symm

/-- Undo the bound normalization pointwise, including outside
the working event. -/
theorem loss_rescale (hM : 0 < M) (B : Basis g) (κ : Space g → Space g) (K : ℝ)
    (a : Space g) (good : Set (Index g m)) (t : Index g m → (Fin g → ℝ) → ℝ) :
    loss B κ K a f good t = fun i θ => M * loss B κ K a (fun x => M⁻¹ * f x) good
      (fun j u => M⁻¹ * t j u) i θ := by
  classical
  funext i θ
  unfold loss
  by_cases h : i ∈ good
  · simp only [ite_eq_left h, mul_max_of_nonneg _ _ hM.le, mul_sub, mul_inv_cancel_left₀ hM.ne',
      mul_zero]
  · simp only [ite_eq_right h, mul_zero]

/-- Homogeneity for the full denominator, independent of the working event. -/
theorem fullMean_scale (M : ℝ) (u : Index g m → (Fin g → ℝ) → ℝ) :
    fullMean (fun i θ => M * u i θ) = M * fullMean u := by
  unfold fullMean
  rw [mul_left_comm M, Finset.mul_sum _ _ M]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, mul_left_comm M]

end
end SectionConjecture.LogBound.Trace
