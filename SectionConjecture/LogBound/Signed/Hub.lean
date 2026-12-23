import SectionConjecture.LogBound.Volume.Pivots
import SectionConjecture.LogBound.Hubs.List

/-!
# Using the selected units in a mean of matched volumes

Section 23.8 and Corollary 23.5 (`cor:orduse`).
Fix the replica and orbit position. The whole list at each receiver
uses one tuple of units. The entry of the list corresponding to
a particular marking and window can vary with the cloud index.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Signed

noncomputable section

open Flags Volume

variable {n : ℕ} {l : Filter ℕ} {R : ℝ}

open Hubs UnitGrid

variable {p h d j : ℕ} [Fact p.Prime] {U : Ultrafilter ℕ} {ok : ℕ → ℕ → Prop}
  {L : Lists p h d U ok} {u : ∀ i ν, Torus p (L.dim i ν)} {ν : Request h d}

/-- A matched row in the arithmetic list. The two values are the
hub limit of suprema and the hub limit at the selected tuple. -/
def Matched (L : Lists p h d U ok) (j : ℕ) (u : ∀ i ν, Torus p (L.dim i ν))
    (ν : Request h d) (best actual : ℕ → ℝ) : Prop :=
  ∀ᶠ i in U, ∀ hj : ok i j, ∃ a : Fin (L.family j i ν hj).n,
    best i = ((L.family j i ν hj).row a).bestLimit ∧
    actual i = ((L.family j i ν hj).row a).limit (((L.family j i ν hj).root a).lower (u i ν))

/-- The matched estimate on a supremum passes to the actual
receiver in the cloud limit. -/
theorem Matched.limit {best actual : ℕ → ℝ} {v : ℝ}
    (z : Matched L j u ν best actual) (hs : L.Chosen j u)
    (h : Tendsto actual U.toFilter (𝓝 v)) : Tendsto best U.toFilter (𝓝 v) := by
  have he : Tendsto (fun i => best i - actual i) U.toFilter (𝓝 0) := by
    refine L.loss_tendsto hs ?_
    filter_upwards [z] with i hi hj
    obtain ⟨a, ha, hb⟩ := hi hj
    exact ⟨ν, a, congrArg₂ (· - ·) ha hb⟩
  simpa only [sub_add_cancel, zero_add] using he.add h

/-- A fixed finite list at the chosen scale may be averaged
before taking the limit. -/
theorem tendsto_score {f : ℕ → Fin n → ℝ} {v : Fin n → ℝ}
    (h : ∀ a, Tendsto (fun i => f i a) l (𝓝 (v a))) (R : ℝ) :
    Tendsto (fun i => score R (f i)) l (𝓝 (score R v)) :=
  tendsto_finsetSum Finset.univ fun a _ => ((h a).div_const R).const_mul _

/-- Replace all the suprema for one mean simultaneously without
choosing fresh units for individual windows. -/
theorem matched_score {b a : ℕ → Fin n → ℝ} {v : Fin n → ℝ}
    (z : ∀ t, Matched L j u ν (fun i => b i t) (fun i => a i t)) (hs : L.Chosen j u)
    (ha : ∀ t, Tendsto (fun i => a i t) U.toFilter (𝓝 (v t))) (R : ℝ) :
    Tendsto (fun i => score R (b i)) U.toFilter (𝓝 (score R v)) :=
  tendsto_score (fun t => (z t).limit hs (ha t)) R

end
end SectionConjecture.LogBound.Signed
