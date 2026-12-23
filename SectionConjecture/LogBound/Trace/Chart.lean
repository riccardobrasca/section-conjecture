import SectionConjecture.LogBound.Trace.Generator

/-!
# Local sheets of the internal volume

Lemma 22.4 (`lem:fixed5`). Include the lift, marking and
window in one finite index. The scale is the same on every
chart. Transition maps may permute the entire list.
-/

open Filter Topology MeasureTheory Set

namespace SectionConjecture.LogBound.Trace

noncomputable section

variable {g : ℕ} {S : Set (Space g)} {B : Basis g} {R M : ℝ}

/-- A single chart with a finite list of branches. -/
structure Chart (g : ℕ) where
  domain : Set (Space g)
  I : Type
  [fin : Fintype I]
  [ne : Nonempty I]
  sheet : I → Generator g domain

attribute [local instance] Chart.fin Chart.ne

namespace Chart

variable (F : Chart g)

/-- Uniform average of per-row volumes, normalized by the signal scale. -/
def mean (R : ℝ) (z : Space g) : ℝ :=
  (Fintype.card F.I : ℝ)⁻¹ * ∑ i, R⁻¹ * (F.sheet i).value z

/-- The local volume passes the disk tests in all directions. -/
theorem lines (hR : 0 < R) : Lines (F.mean R) F.domain :=
  (Lines.sum (fun i => (F.sheet i).lines.scale (inv_nonneg.mpr hR.le))).scale (by positivity)

/-- Matching an entire list at two points gives equality of the
means. No single summand has to be invariant. -/
theorem mean_eq {G : Chart g} {x y : Space g} (R : ℝ) (e : F.I ≃ G.I)
    (he : ∀ i, (F.sheet i).value x = (G.sheet (e i)).value y) :
    F.mean R x = G.mean R y := by
  unfold mean
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ fun i => congrArg (R⁻¹ * ·) (he i)

/-- The bound on each unnormalized branch suffices, independently of
the size of the cover. -/
theorem bound {z : Space g} (hR : 0 < R)
    (h : ∀ i, |(F.sheet i).value z| ≤ R * M) : |F.mean R z| ≤ M := by
  have hc : 0 < (Fintype.card F.I : ℝ) := by positivity
  unfold mean
  rw [abs_mul, abs_of_pos (inv_pos.mpr hc), inv_mul_le_iff₀ hc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hi (i) : |R⁻¹ * (F.sheet i).value z| ≤ M := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hR), inv_mul_le_iff₀ hR]
    exact h i
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)

end Chart

end
end SectionConjecture.LogBound.Trace
