import SectionConjecture.LogBound.Sampling.Diagonal
import SectionConjecture.LogBound.Realization.Survey

/-!
# Choosing the arithmetic experiments at all list depths

Section 23.8 and Theorem 19.1 (`thm:pair5`). The row list
at each fixed depth is chosen before the scale. Choose a single
subsequence of cloud indices at each admissible scale and depth,
before imposing any of the later geometric phase conditions.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SectionConjecture.LogBound.Sampling

noncomputable section

open Flags Flags.PhaseTests

variable {K : ℕ → ℕ} {α : ℝ} {W : ℕ → Prop} {band : Scales.Band}
  {x : Scales.Rounded K α W}

/-- Arithmetic data before selecting a cloud subsequence.
The cloud filter may depend on the scale and list depth. -/
structure Plan (band : Scales.Band) (x : Scales.Rounded K α W) where
  B : ℕ → ℕ → Model
  T : ∀ i m, Templates (B i m)
  keep : ℕ → ℕ → ℕ → ℕ → Prop
  valid : ℕ → ℕ → Prop
  eventually_valid : ∀ m, ∀ᶠ i in atTop, valid i m
  count : ℕ → ℕ
  rows : ∀ m, Fin (count m) → Row band (fun i => x.k i)

namespace Plan

variable (P : Plan band x)

/-- Fixed-scale probability estimates, before adding the
template exceptions. The extra conditions are deterministic. -/
def Estimates : Prop :=
  ∀ i m, P.valid i m → ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧
    (P.T i m).Vanishes l ∧ (∀ n, ∀ᶠ b in l, P.keep i m n b) ∧
    ∀ j, ∀ ε > (0 : ℝ), ∀ᶠ b in l,
      (P.B i m).experiment.Moments b j (fun a => (P.rows m a).bound i) ε

/-- An experiment at each scale in the rounding sequence.
The depth cap keeps the factorial divisibility conditions. -/
def experiments (s : ℕ → ℕ → ℕ → ℕ) : Realization.Experiments band x where
  s :=
    { band := band
      scale := x.k
      asc := x.increasing
      cap := x.depth
      unbounded := x.grows.tendsto_atTop
      admissible := P.valid
      test i m := ((P.T i m).retain (s i m)).experiment }
  range_eq := rfl
  scale_eq := rfl
  angle i m := ((P.T i m).retain (s i m)).action

/-- The original cloud indices are still available for all the
calculations on the selected sequence. -/
def Selected (s : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ i m, P.valid i m → StrictMono (s i m) ∧
    ∀ b n, n ≤ b → P.keep i m n (s i m b)

/-- Pass from fixed-depth estimates along arbitrary given filters
to a survey with ordinary cloud limits and the same row budgets. -/
theorem select (h : P.Estimates) :
    ∃ s, P.Selected s ∧ (P.experiments s).s.Estimates := by
  have H (i m : ℕ) : ∃ s : ℕ → ℕ, P.valid i m → StrictMono s ∧
      (∀ b n, n ≤ b → P.keep i m n (s b)) ∧
      ∀ j, ∀ ε > (0 : ℝ), ∀ᶠ b in atTop,
        ((P.T i m).retain s).experiment.Moments b j (fun a => (P.rows m a).bound i) ε := by
    by_cases hv : P.valid i m
    · obtain ⟨l, hn, hl, ht, hk, hm⟩ := h i m hv
      obtain ⟨s, hs⟩ := (P.T i m).diagonal hl ht hm hk
      exact ⟨s, fun _ => hs⟩
    · exact ⟨id, fun hv' => (hv hv').elim⟩
  choose s hs using H
  refine ⟨s, fun i m hv => ⟨(hs i m hv).1, (hs i m hv).2.1⟩, fun m =>
    ⟨P.count m, P.rows m, ?_⟩⟩
  exact (P.eventually_valid m).mono fun i hi => ⟨hi, (hs i m hi).2.2⟩

end Plan

end
end SectionConjecture.LogBound.Sampling
