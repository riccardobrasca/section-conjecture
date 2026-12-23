import SectionConjecture.LogBound.Trace.Atlas
import SectionConjecture.LogBound.Trace.Normalize

/-!
# Trace bound for the moving internal volume

Lemma 22.4 (`lem:fixed5`), complex estimate. One atlas and one
scale are used over the entire fibre. The constants from Theorem 22.3
are uniform over all such atlases, including the cloud level and the
number of lifts and markings.
-/

open Filter Topology MeasureTheory Set

namespace SectionConjecture.LogBound.Trace

noncomputable section

variable {g : ℕ} {B : Basis g} {D C U : Set (Space g)}
  {b : Space g → ℝ} {κ : Space g → Space g}

/-- The working set may be smaller than the compact test. The arc
map can depend measurably on all of the angles. Only its range on
the working set matters. -/
theorem volume_bound (hg : 0 < g) (hb : Depth B U b)
    (hD : IsCompact D) (hDU : D ⊆ U) (hC : IsCompact C) (hCU : C ⊆ U) (hne : C.Nonempty)
    (hκ : AnalyticAt ℂ κ 0) (hz : κ 0 = 0) (hinv : Function.Bijective (fderiv ℂ κ 0)) :
    ∃ A K₀ L₀ : ℝ, 0 < A ∧ 0 < K₀ ∧ 0 < L₀ ∧
      ∀ K ≥ K₀, ∀ L ≥ L₀, ∀ m : ℕ, 1 ≤ m → ∀ a : Space g, ∀ R M : ℝ, 0 < R → 0 < M →
      ∀ F : Atlas B {x | x ∈ U ∧ b x < L},
      (∀ z, ∀ i, |((F.chart z).sheet i).value z| ≤ R * M) →
      ∀ (good : Set (Index g m)) (arc : Index g m → (Fin g → ℝ) → Space g),
      (∀ i ∈ good, ∃ n, lift B m a i + period B n ∈ D) →
      (∀ i ∈ good, Measurable (arc i) ∧ ∀ θ, arc i θ ∈ C) →
      let t := fun i θ => F.value R (arc i θ)
      (∀ i, IntegrableOn (loss B κ K a (F.value R) good t i) (angles g)) ∧
      fullMean (loss B κ K a (F.value R) good t) ≤
        M * (A / L * (1 + max (K - Real.log m) 0 / (m : ℝ) ^ 2)) := by
  obtain ⟨A, K₀, L₀, hA, hK, hL, hd⟩ := moving hg hb hD hDU hC hCU hne hκ hz hinv
  refine ⟨A, K₀, L₀, hA, hK, hL, ?_⟩
  intro K hK' L hL' m hm a R M hR hM F hF good arc hi ht t
  have hf := F.bound hR hF
  have hp := F.psh hR fun x hx => (abs_le.mp (hf x hx)).1
  have hs : ∀ n x, x + period B n ∈ {z | z ∈ U ∧ b z < L} ↔ x ∈ {z | z ∈ U ∧ b z < L} := by
    intro n x
    simp only [mem_ofPred, hb.invariant]
    exact and_congr_right fun hx => by rw [hb.periodic n x hx]
  obtain ⟨hi', he⟩ := hd K hK' L hL' m hm a (fun x => M⁻¹ * F.value R x)
    (fun n x => congrArg (M⁻¹ * ·) (F.periodic R hs n x)) (hp.normalize hM)
    (fun x hx h => by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hM), inv_mul_le_iff₀ hM, mul_one]
      exact hf x ⟨hx, h⟩) good (fun i θ => M⁻¹ * t i θ) hi
    (fun i h => ⟨measurable_const.mul ((Atlas.measurable hp).comp (ht i h).1),
      fun θ => ⟨_, (ht i h).2 θ, rfl⟩⟩)
  rw [loss_rescale hM, fullMean_scale]
  exact ⟨fun i => (hi' i).const_mul M, mul_le_mul_of_nonneg_left he hM.le⟩

end
end SectionConjecture.LogBound.Trace
