import SectionConjecture.LogBound.Trace.Disk
import SectionConjecture.LogBound.Trace.Estimate

/-!
# Local disk tests for the trace estimate

Lemma 22.4 (`lem:fixed5`). Work on one open set of the
trivialization at a time. The several-variable upper
semicontinuity and the decreasing limits on complex lines
are separate inputs. The lower bound is on the mean.
-/

open Filter Topology MeasureTheory Set

namespace SectionConjecture.LogBound.Trace

noncomputable section

open OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence.Schanuel
open Metric

variable {g : ℕ} {S : Set (Space g)} {f : Space g → ℝ}

/-- Properties of the lifted function on a single chart. -/
structure Lines (f : Space g → ℝ) (S : Set (Space g)) : Prop where
  upper : UpperSemicontinuousOn f S
  disk : ∀ (x v : Space g) (r : ℝ),
    MapsTo (fun z : ℂ => x + z • v) (closedBall 0 r) S →
    SubharmonicLimit (fun z : ℂ => f (x + z • v)) (closedBall 0 r)

namespace Lines

/-- A local formula for the marked mean suffices. -/
theorem congr {u : Space g → ℝ} (h : Lines f S) (hu : EqOn u f S) : Lines u S := by
  constructor
  · intro x hx b hb
    rw [hu hx] at hb
    filter_upwards [h.upper x hx b hb, self_mem_nhdsWithin] with y hy hs
    rwa [hu hs]
  · exact fun x v r hm => (h.disk x v r hm).congr fun _ h => hu (hm h)

/-- Positive weights preserve both properties, including the
several-variable upper semicontinuity. -/
theorem scale (h : Lines f S) {c : ℝ} (hc : 0 ≤ c) :
    Lines (fun x => c * f x) S := by
  refine ⟨?_, fun x v r hs => (h.disk x v r hs).nonneg_mul hc⟩
  rcases hc.eq_or_lt with he | hp
  · subst c
    simpa only [zero_mul] using (upperSemicontinuousOn_const (z := (0 : ℝ)) (s := S))
  intro x hx a ha
  exact (h.upper x hx _ ((lt_div_iff₀' hp).mpr ha)).mono fun _ hy =>
    (lt_div_iff₀' hp).mp hy

/-- One sum over all the local sheets, with no need for a global
labelling of the summands. -/
theorem sum {ι : Type*} [Fintype ι] {u : ι → Space g → ℝ}
    (h : ∀ i, Lines (u i) S) : Lines (fun x => ∑ i, u i x) S := by
  exact ⟨upperSemicontinuousOn_sum (fun i _ => (h i).upper),
    fun x v r hs => SubharmonicLimit.sum (F := fun i z => u i (x + z • v))
      fun i _ => (h i).disk x v r hs⟩

/-- Local formulas can use different charts and different finite
lists. They must all describe one function on the full open set. -/
theorem psh_of_locally {M : ℝ}
    (hl : ∀ x ∈ S, ∃ V ∈ 𝓝 x, V ⊆ S ∧ Lines f V)
    (hb : ∀ x ∈ S, -M ≤ f x) : PshOn f S := by
  constructor
  · intro x hx b hb
    obtain ⟨V, hv, _, h⟩ := hl x hx
    have he := h.upper x (mem_of_mem_nhds hv) b hb
    rw [nhdsWithin_eq_nhds.mpr hv] at he
    exact he.filter_mono nhdsWithin_le_nhds
  · intro x hx v
    obtain ⟨V, hv, hvs, h⟩ := hl x hx
    have hm : (0 : ℂ) ∈ interior ((fun z : ℂ => x + z • v) ⁻¹' V) := by
      apply mem_interior_iff_mem_nhds.mpr
      have hc : Continuous (fun z : ℂ => x + z • v) := by fun_prop
      exact hc.continuousAt.preimage_mem_nhds (by simpa)
    filter_upwards [Subharmonic.small hm] with r hr
    have he := disk_mean (M := M) (h.disk x v r hr.2) hr.1
      (fun _ hz => hb _ (hvs (hr.2 (sphere_subset_closedBall hz))))
    simpa only [zero_smul, add_zero] using he

end Lines

end
end SectionConjecture.LogBound.Trace
