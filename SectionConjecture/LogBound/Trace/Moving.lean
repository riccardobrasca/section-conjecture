import SectionConjecture.LogBound.Trace.Estimate

/-!
# Angular loss averaged over the full division fibre

Lemma 22.4 (`lem:fixed5`). On the working event apply the
trace estimate to a single function of the moving point. Its
values have already been averaged over the lifts, markings and
windows. Off the working event the loss is set to zero.
-/

open Filter Topology MeasureTheory Set

namespace SectionConjecture.LogBound.Trace

noncomputable section

variable {g : ℕ} {B : Basis g} {D C U : Set (Space g)}
  {b : Space g → ℝ} {κ : Space g → Space g}

variable {m : ℕ}

/-- Coordinates on the full fibre over a point of the complex torus. -/
abbrev Index (g m : ℕ) := Fin (2 * g) → Fin m

/-- The box for the unscaled angular variables. -/
def angles (g : ℕ) := Icc (0 : Fin g → ℝ) (fun _ => 2 * Real.pi)

/-- Actual signed loss with the working event imposed, before
conditioning. The arc value may depend on the angle. -/
def loss (B : Basis g) (κ : Space g → Space g) (K : ℝ) (a : Space g)
    (f : Space g → ℝ) (good : Set (Index g m))
    (t : Index g m → (Fin g → ℝ) → ℝ) (i : Index g m) (θ : Fin g → ℝ) : ℝ := by
  classical
  exact if i ∈ good then max (t i θ - f (lift B m a i + κ (angle K θ))) 0 else 0

/-- The denominator runs over every point of the division fibre. -/
def fullMean (u : Index g m → (Fin g → ℝ) → ℝ) :=
  ((m : ℝ) ^ (2 * g))⁻¹ * ∑ i, ((2 * Real.pi) ^ g)⁻¹ * ∫ θ in angles g, u i θ

/-- Trace estimate for the signed loss. The working event may
be a subset of the indices whose centre has a lift in D. -/
theorem moving (hg : 0 < g) (hb : Depth B U b)
    (hD : IsCompact D) (hDU : D ⊆ U) (hC : IsCompact C) (hCU : C ⊆ U) (hne : C.Nonempty)
    (hκ : AnalyticAt ℂ κ 0) (hz : κ 0 = 0) (hinv : Function.Bijective (fderiv ℂ κ 0)) :
    ∃ A K₀ L₀ : ℝ, 0 < A ∧ 0 < K₀ ∧ 0 < L₀ ∧
      ∀ K ≥ K₀, ∀ L ≥ L₀, ∀ m : ℕ, 1 ≤ m → ∀ a : Space g, ∀ f : Space g → ℝ,
      Periodic B f → PshOn f {x | x ∈ U ∧ b x < L} →
      (∀ x ∈ U, b x < L → |f x| ≤ 1) →
      ∀ (good : Set (Index g m)) (t : Index g m → (Fin g → ℝ) → ℝ),
      (∀ i ∈ good, ∃ n, lift B m a i + period B n ∈ D) →
      (∀ i ∈ good, Measurable (t i) ∧ ∀ θ, ∃ y ∈ C, t i θ = f y) →
      (∀ i, IntegrableOn (loss B κ K a f good t i) (angles g)) ∧
      fullMean (loss B κ K a f good t) ≤ A / L * (1 + max (K - Real.log m) 0 / (m : ℝ) ^ 2) := by
  classical
  obtain ⟨A, K₀, L₀, hA, hK, hL, hd⟩ := estimate hg hb hD hDU hC hCU hne κ hκ hz hinv
  obtain ⟨K₁, L₁, he⟩ := moving_bound hb hD hDU hC hCU hκ hz
  refine ⟨A, max K₀ K₁, max L₀ L₁, hA, lt_max_of_lt_left hK, lt_max_of_lt_left hL, ?_⟩
  intro K hK' L hL' m hm a f hp hf hbound good t hi ht
  have ha (i) (h : i ∈ good) := he K ((le_max_right ..).trans hK') L
    ((le_max_right ..).trans hL') f hf.1 hbound _ (hi i h) _ (ht i h).1 (ht i h).2
  constructor
  · intro i
    unfold loss
    by_cases h : i ∈ good
    · simp only [ite_eq_left h]
      exact (ha i h).1
    · simp only [ite_eq_right h]
      exact integrable_zero ..
  refine le_trans ?_ (hd K ((le_max_left ..).trans hK') L
    ((le_max_left ..).trans hL') m hm a f hp hf hbound)
  unfold fullMean deficit
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  by_cases h : i ∈ good
  · simp only [loss, ite_eq_left h, ite_eq_left (hi i h)]
    exact (ha i h).2
  · simp only [loss, ite_eq_right h, integral_zero, mul_zero]
    split
    · exact mul_nonneg (by positivity) (integral_nonneg fun _ => le_max_right ..)
    · exact le_rfl

end
end SectionConjecture.LogBound.Trace
