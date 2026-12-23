import SectionConjecture.LogBound.Signed.Means

/-!
# Keeping the signed targets on the prescribed cloud

Section 23.7 and addendum Lemma 22 (`lem:signed`). The targets
and internal complex means need no extra convergence hypothesis.
The estimates themselves put their differences with convergent
entries in a compact interval on the chosen ultrafilter.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Signed

noncomputable section

open Flags

variable {U : Ultrafilter ℕ} {η : ℝ}

private theorem nearby {f g : ℕ → ℝ} {x C : ℝ}
    (hf : Tendsto f U.toFilter (𝓝 x)) (hg : ∀ᶠ i in U, |g i - f i| ≤ C) :
    ∃ y, Tendsto g U.toFilter (𝓝 y) := by
  have hb : ∀ᶠ i in U, g i - f i ∈ Set.Icc (-C) C := hg.mono fun _ h => abs_le.mp h
  obtain ⟨r, _, hr⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map (fun i => g i - f i)) hb
  have h : Tendsto (fun i => g i - f i) U.toFilter (𝓝 r) := hr
  exact ⟨r + x, by simpa only [sub_add_cancel] using h.add hf⟩

namespace Reads

variable {x : ℕ → Means} {s : Scores} {E F b : ℕ → ℝ}

/-- At the common centre cancel each numerical target before
passing to the limit. -/
theorem common (r : Reads U x s)
    (h : ∀ᶠ i in U, s.weight * (x i).common (E i) (F i) ≤ η) :
    s.Common η := by
  have ht := (((r.pPlus.sub r.cPlus).abs).add (r.pMinus.sub r.cMinus).abs).const_mul s.weight
  exact le_of_tendsto ht (h.mono fun i hi =>
    (mul_le_mul_of_nonneg_left ((x i).common_le _ _) s.nonneg).trans hi)

/-- The positive term of the arc is only tested from above at p.
The matched internal negative term in the receiver is already
identified. Both witnesses are obtained on the original cloud. -/
theorem arc (r : Reads U x s) (hw : 0 < s.weight)
    (h : ∀ᶠ i in U, s.weight * (x i).arc (E i) (F i) (b i) ≤ η) :
    s.Arc η := by
  have he (i : ℕ) (hi : s.weight * (x i).arc (E i) (F i) (b i) ≤ η) :
      (x i).arc (E i) (F i) (b i) ≤ η / s.weight := (le_div_iff₀' hw).mpr hi
  obtain ⟨e, hE⟩ := nearby (g := E) r.cPlus (h.mono fun i hi =>
    ((x i).targets (E i) (F i) (b i)).1.trans (he i hi))
  obtain ⟨c, hC⟩ := nearby (g := b) r.pMinus (h.mono fun i hi =>
    ((x i).targets (E i) (F i) (b i)).2.trans (he i hi))
  have hp := ((r.pPlus.sub hE).max (tendsto_const_nhds (x := (0 : ℝ)))).add
    (r.cPlus.sub hE).abs
  have hm := (r.cMinus.sub hC).max (tendsto_const_nhds (x := (0 : ℝ)))
  have ht := ((hp.add hm).add (hC.sub r.pMinus).abs).const_mul s.weight
  refine ⟨e, s.pMinus, c, rfl, le_of_tendsto ht ?_⟩
  exact h.mono fun i hi => (mul_le_mul_of_nonneg_left
    ((x i).arc_le (E i) (F i) (b i)) s.nonneg).trans hi

end Reads

end
end SectionConjecture.LogBound.Signed
