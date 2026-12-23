import SectionConjecture.LogBound.Sampling.Extension
import SectionConjecture.LogBound.Flags.Retention

/-!
# One subsequence for all replicas and template conditions

Section 23.8, application of Lemma 23.2 (`lem:orbit`).
At a fixed scale and list depth use only finitely many requirements
at each step. This gives ordinary eventual moment bounds from bounds
along a possibly finer filter. The subsequence may also retain a
prescribed countable set of deterministic requirements.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SectionConjecture.LogBound.Sampling

noncomputable section

open Flags Flags.PhaseTests

attribute [local instance] Model.space Model.prob Model.aux Model.markov

variable {B : Model} {l : Filter ℕ} {s : ℕ → ℕ}

namespace Templates

variable (T : Templates B) {j m n : ℕ} {bound : Fin n → ℝ}

/-- Impose growing lists of template conditions, preserving the
row budgets of the original experiment. At each fixed replica
the new cloud allowance still tends to zero. -/
theorem diagonal [l.NeBot] (hl : l ≤ atTop) (hT : T.Vanishes l)
    (h : ∀ j, ∀ ε > (0 : ℝ), ∀ᶠ b in l, B.experiment.Moments b j bound ε)
    {keep : ℕ → ℕ → Prop} (hk : ∀ n, ∀ᶠ b in l, keep n b) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ i n, n ≤ i → keep n (s i)) ∧
      ∀ j, ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, (T.retain s).experiment.Moments i j bound ε := by
  let r (i : ℕ) : ℝ := 1 / (i + 1 : ℝ)
  have hr (i : ℕ) : 0 < r i / 2 := by unfold r; positivity
  have hw (i : ℕ) : ∀ᶠ b in l, keep i b ∧ ∀ j : Fin (i+1),
      B.experiment.Moments b j bound (r i / 2) ∧
      (B.μ ⊗ₘ B.κ b).real (T.reject b j i) ≤ r i / 2 := by
    exact (hk i).and (eventually_all.mpr fun j => (h j _ (hr i)).and
      ((T.small hT j i).eventually_le_const (hr i)))
  obtain ⟨s, hs, _, hkeep⟩ := Markings.extract_retained hl hw
    ((frequently_true_iff_neBot l).mpr inferInstance)
  refine ⟨s, hs, fun i n hn => (hkeep i n hn).1, fun j ε hε => ?_⟩
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop j, ht.eventually_le_const hε] with i hi hi'
  obtain ⟨hm, ha⟩ := (hkeep i i le_rfl).2 ⟨j, Nat.lt_succ_of_le hi⟩
  exact T.extend hm ha ((add_halves (r i)).trans_le hi')

end Templates

end
end SectionConjecture.LogBound.Sampling
