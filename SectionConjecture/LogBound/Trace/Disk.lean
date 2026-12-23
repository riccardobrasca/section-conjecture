import OAI.NumberTheory.Transcendence.Schanuel.Subharmonic.Limit

/-!
# Submean inequality for a decreasing limit on a closed disk

Lemma 22.4 (`lem:fixed5`) and addendum (V1). In the application
to holomorphic generators, [S] supplies the continuous subharmonic
functions at finite hub distance. Only the limiting function needs
a uniform lower bound on the circle.
-/

open Filter Topology MeasureTheory Set

namespace SectionConjecture.LogBound.Trace

noncomputable section

open OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence.Schanuel
open Metric

/-- Apply the circle inequality at finite hub distance and then
use dominated convergence on the fixed circle. -/
theorem disk_mean {f : ℂ → ℝ} {c : ℂ} {r M : ℝ}
    (h : SubharmonicLimit f (closedBall c r)) (hr : 0 < r)
    (hM : ∀ z ∈ sphere c r, -M ≤ f z) : f c ≤ Real.circleAverage f c r := by
  obtain ⟨p, hp, ha, he⟩ := h
  have hs (θ : ℝ) : circleMap c r θ ∈ sphere c r := by
    simpa only [abs_of_pos hr] using circleMap_mem_sphere' c r θ
  have hb (θ) := sphere_subset_closedBall (hs θ)
  have hc (i) : Continuous (fun θ => p i (circleMap c r θ)) :=
    (hp i).continuousOn.comp_continuous (by fun_prop) hb
  have ht : Tendsto (fun i => Real.circleAverage (p i) c r) atTop
      (𝓝 (Real.circleAverage f c r)) := by
    simp only [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      smul_eq_mul]
    refine tendsto_const_nhds.mul
      (tendsto_integral_of_dominated_convergence (fun θ => |p 0 (circleMap c r θ)| + |M|)
        (fun i => (hc i).aestronglyMeasurable) ?_ ?_ ?_)
    · exact ((hc 0).abs.add continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · intro i
      refine Eventually.of_forall fun θ => ?_
      have low := (hM _ (hs θ)).trans ((ha _ (hb θ)).le_of_tendsto (he _ (hb θ)) i)
      have up : p i (circleMap c r θ) ≤ |p 0 (circleMap c r θ)| :=
        (ha _ (hb θ) (Nat.zero_le i)).trans (le_abs_self _)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(neg_le_neg ((le_abs_self M).trans
        (le_add_of_nonneg_left (abs_nonneg _)))).trans low,
        up.trans (le_add_of_nonneg_right (abs_nonneg _))⟩
    · exact Eventually.of_forall fun θ => he _ (hb θ)
  exact le_of_tendsto_of_tendsto (he c (mem_closedBall_self hr.le)) ht
    (.of_forall fun i => (hp i).le_avg hr)

end
end SectionConjecture.LogBound.Trace
