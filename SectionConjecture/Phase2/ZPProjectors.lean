import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent

set_option autoImplicit false

open Filter
open scoped Topology

namespace SectionConjecture.Standard

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Fixed-rank orthogonal projectors in a subspace of the endomorphism space
have a convergent subsequence in the same subspace. Trace preserves rank
because it equals the rank on idempotents. This is the compactness step
in the proof of the sequence theorem (`eq:initial-limit-projector`). -/
theorem exists_subseq_starProjection (S : Submodule ℝ (V →L[ℝ] V)) (P : ℕ → S) (r : ℕ)
    (hP : ∀ n, IsStarProjection (P n : V →L[ℝ] V))
    (hr : ∀ n, Module.finrank ℝ (LinearMap.range (P n : V →L[ℝ] V).toLinearMap) = r) :
    ∃ (Q : S) (u : ℕ → ℕ), StrictMono u ∧ Tendsto (P ∘ u) atTop (𝓝 Q) ∧
      IsStarProjection (Q : V →L[ℝ] V) ∧
      Module.finrank ℝ (LinearMap.range (Q : V →L[ℝ] V).toLinearMap) = r := by
  have hb (n : ℕ) : P n ∈ Metric.closedBall (0 : S) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖(P n : V →L[ℝ] V)‖ ≤ 1
    exact (hP n).norm_le _
  obtain ⟨Q, -, u, hu, hlim⟩ := (isCompact_closedBall (0 : S) 1).tendsto_subseq hb
  have ht : Tendsto (fun n => (P (u n) : V →L[ℝ] V)) atTop (𝓝 (Q : V →L[ℝ] V)) :=
    (continuous_subtype_val.tendsto Q).comp hlim
  have hclosedIdem : IsClosed {A : V →L[ℝ] V | IsIdempotentElem A} :=
    isClosed_eq (continuous_id.mul continuous_id) continuous_id
  have hclosedAdj : IsClosed {A : V →L[ℝ] V | IsSelfAdjoint A} :=
    isClosed_eq continuous_star continuous_id
  have hQ : IsStarProjection (Q : V →L[ℝ] V) :=
    ⟨hclosedIdem.mem_of_tendsto ht (Eventually.of_forall fun n => (hP (u n)).isIdempotentElem),
      hclosedAdj.mem_of_tendsto ht (Eventually.of_forall fun n => (hP (u n)).isSelfAdjoint)⟩
  let tr : (V →L[ℝ] V) →ₗ[ℝ] ℝ :=
    (LinearMap.trace ℝ V).comp (ContinuousLinearMap.coeLM ℝ)
  have htrace {A : V →L[ℝ] V} (hA : IsStarProjection A) :
      tr A = (Module.finrank ℝ (LinearMap.range A.toLinearMap) : ℝ) :=
    ((LinearMap.isProj_range_iff_isIdempotentElem A.toLinearMap).mpr
      (ContinuousLinearMap.isIdempotentElem_toLinearMap_iff.mpr hA.isIdempotentElem)).trace
  have hclosedTrace : IsClosed {A : V →L[ℝ] V | tr A = (r : ℝ)} :=
    isClosed_eq tr.continuous_of_finiteDimensional continuous_const
  have htr : tr (Q : V →L[ℝ] V) = (r : ℝ) :=
    hclosedTrace.mem_of_tendsto ht (Eventually.of_forall fun n => by
      change tr (P (u n) : V →L[ℝ] V) = (r : ℝ)
      rw [htrace (hP (u n)), hr (u n)])
  exact ⟨Q, u, hu, hlim, hQ, Nat.cast_injective ((htrace hQ).symm.trans htr)⟩

/-- Operator norm convergence transfers a fixed-point equation to a vanishing
error for a bounded sequence of vectors, as in `eq:initial-limit-projector`. -/
theorem tendsto_clm_apply_sub_self_of_bounded {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (A : ℕ → H →L[ℝ] H) (L : H →L[ℝ] H)
    (hA : Tendsto A atTop (𝓝 L)) (x : ℕ → H) (hx : ∃ B : ℝ, ∀ n, ‖x n‖ ≤ B)
    (hfix : ∀ n, A n (x n) = x n) :
    Tendsto (fun n => L (x n) - x n) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hx
  have ht : Tendsto (fun n => ‖L - A n‖ * B) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_mul] using
      (((tendsto_const_nhds (x := L)).sub hA).norm.mul_const B)
  refine squeeze_zero_norm (fun n => ?_) ht
  calc
    ‖L (x n) - x n‖ = ‖(L - A n) (x n)‖ := by rw [sub_apply, hfix]
    _ ≤ ‖L - A n‖ * ‖x n‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖L - A n‖ * B := mul_le_mul_of_nonneg_left (hB n) (norm_nonneg _)

/-- The projector subsequence and its limit action on bounded normalized
height vectors in the sequence theorem (`eq:initial-limit-projector`). -/
theorem exists_subseq_starProjection_with_action {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (S : Submodule ℝ (V →L[ℝ] V)) (P : ℕ → S) (r : ℕ)
    (hP : ∀ n, IsStarProjection (P n : V →L[ℝ] V))
    (hr : ∀ n, Module.finrank ℝ (LinearMap.range (P n : V →L[ℝ] V).toLinearMap) = r)
    (ρ : S →L[ℝ] (H →L[ℝ] H)) (x : ℕ → H) (hx : ∃ B : ℝ, ∀ n, ‖x n‖ ≤ B)
    (hfix : ∀ n, ρ (P n) (x n) = x n) :
    ∃ (Q : S) (u : ℕ → ℕ), StrictMono u ∧ Tendsto (P ∘ u) atTop (𝓝 Q) ∧
      IsStarProjection (Q : V →L[ℝ] V) ∧
      Module.finrank ℝ (LinearMap.range (Q : V →L[ℝ] V).toLinearMap) = r ∧
      Tendsto (fun n => ρ Q (x (u n)) - x (u n)) atTop (𝓝 0) := by
  obtain ⟨Q, u, hu, hlim, hQ, hrank⟩ := exists_subseq_starProjection S P r hP hr
  obtain ⟨B, hB⟩ := hx
  refine ⟨Q, u, hu, hlim, hQ, hrank, tendsto_clm_apply_sub_self_of_bounded
    (fun n => ρ (P (u n))) (ρ Q) ((ρ.continuous.tendsto Q).comp hlim) (x ∘ u)
    ⟨B, fun n => hB (u n)⟩ (fun n => hfix (u n))⟩

end SectionConjecture.Standard
