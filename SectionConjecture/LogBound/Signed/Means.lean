import SectionConjecture.LogBound.Flags.Increments

/-!
# Comparing marked row means before the cloud limit

Equations (23.1)–(23.3), Lemma 22.4 (`lem:fixed5`) and §23.7.
Keep the positive row at the receiver one-sided on the arc.
The other one-sided estimate concerns the two complex *means*
of the subtracted row.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Signed

noncomputable section

open Flags

variable {U : Ultrafilter ℕ} {η : ℝ}

/-- The four means at a cloud index, divided by the signal scale.
The matched receiver entries can still be suprema. On the arc
the receiver's negative entry is the matched internal test. -/
structure Means where
  pPlus : ℝ
  pMinus : ℝ
  cPlus : ℝ
  cMinus : ℝ

namespace Means

variable (x : Means)

/-- Sum of absolute errors against the two shared numerical targets. -/
def common (E F : ℝ) : ℝ :=
  (|x.pPlus - E| + |x.cPlus - E|) + (|x.pMinus - F| + |x.cMinus - F|)

/-- Errors on the arc. The last pair compares the internal test
at both places to the *same* matched target F. -/
def arc (E F b : ℝ) : ℝ :=
  max (x.pPlus - E) 0 + |x.cPlus - E| +
    max (x.cMinus - b) 0 + (|b - F| + |x.pMinus - F|)

/-- Common comparison with numerical targets removed. -/
theorem common_le (E F : ℝ) :
    |x.pPlus - x.cPlus| + |x.pMinus - x.cMinus| ≤ x.common E F := by
  simp only [← Real.dist_eq, common]
  exact add_le_add (dist_triangle_right ..) (dist_triangle_right ..)

/-- Remove the target of the matched internal pair. Keep both
the positive-row target and the internal volume at infinity. -/
theorem arc_le (E F b : ℝ) :
    max (x.pPlus - E) 0 + |x.cPlus - E| +
      max (x.cMinus - b) 0 + |b - x.pMinus| ≤ x.arc E F b := by
  unfold arc
  apply add_le_add le_rfl
  simp only [← Real.dist_eq]
  exact dist_triangle_right ..

/-- The bound on the signed comparison also controls the two
auxiliary quantities needed in its limiting form. -/
theorem targets (E F b : ℝ) :
    |E - x.cPlus| ≤ x.arc E F b ∧ |b - x.pMinus| ≤ x.arc E F b := by
  rw [abs_sub_comm E]
  have h := x.arc_le E F b
  constructor <;> linarith only [h, le_max_right (x.pPlus - E) (0 : ℝ),
    le_max_right (x.cMinus - b) (0 : ℝ), abs_nonneg (b - x.pMinus), abs_nonneg (x.cPlus - E)]

end Means

/-- All four entries have their prescribed limits on one cloud. -/
structure Reads (U : Ultrafilter ℕ) (x : ℕ → Means) (s : Scores) : Prop where
  pPlus : Tendsto (fun i => (x i).pPlus) U.toFilter (𝓝 s.pPlus)
  pMinus : Tendsto (fun i => (x i).pMinus) U.toFilter (𝓝 s.pMinus)
  cPlus : Tendsto (fun i => (x i).cPlus) U.toFilter (𝓝 s.cPlus)
  cMinus : Tendsto (fun i => (x i).cMinus) U.toFilter (𝓝 s.cMinus)

end
end SectionConjecture.LogBound.Signed
