import SectionConjecture.LogBound.Sampling.Expectation

/-!
# Imposing growing finite lists of template conditions

Section 23.8, application of Lemma 23.2 (`lem:orbit`).
Test the first m+1 conditions separately at each replica. Each
condition concerns the arithmetic pair and excludes the entire
private torus when it fails.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SectionConjecture.LogBound.Sampling

noncomputable section

open Flags Flags.PhaseTests

attribute [local instance] Model.space Model.prob Model.aux Model.markov

variable {B : Model} {l : Filter ℕ} {s : ℕ → ℕ}

/-- Exceptional sets of the individual template conditions on the
original cloud index, replica and list position. -/
structure Templates (B : Model) where
  fail : ∀ b, ℕ → ℕ → Set (B.Ω × B.Y b)
  measurable : ∀ b j t, MeasurableSet (fail b j t)

namespace Templates

variable (T : Templates B)

/-- A failure among the first m+1 conditions. -/
def reject (b j m : ℕ) := ⋃ t : Fin (m + 1), T.fail b j t

/-- The finite list of template failures defines a measurable event. -/
theorem measurable_reject (b j m : ℕ) : MeasurableSet (T.reject b j m) :=
  MeasurableSet.iUnion fun _ => T.measurable _ _ _

/-- The template limits only have to hold along the given filter. -/
def Vanishes (l : Filter ℕ) : Prop :=
  ∀ j t, Tendsto (fun b => (B.μ ⊗ₘ B.κ b).real (T.fail b j t)) l (𝓝 0)

/-- For fixed depth the finite union still has vanishing mass.
No independence of the tests is used. -/
theorem small (h : T.Vanishes l) (j m : ℕ) :
    Tendsto (fun b => (B.μ ⊗ₘ B.κ b).real (T.reject b j m)) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ => measureReal_nonneg) (fun b =>
      measureReal_iUnion_fintype_le (μ := B.μ ⊗ₘ B.κ b)
        (fun t : Fin (m+1) => T.fail b j t))
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
    (fun t (_ : t ∈ (Finset.univ : Finset (Fin (m+1)))) => h j t)

/-- At retained cloud index m, use original data s(m) and test
the first m+1 conditions together with every original requirement. -/
def retain (s : ℕ → ℕ) : Model where
  Ω := B.Ω
  μ := B.μ
  Y m := B.Y (s m)
  κ m := B.κ (s m)
  d := B.d
  colors := B.colors
  label m := B.label (s m)
  bad m j := B.bad (s m) j ∪ (Prod.fst ⁻¹' T.reject (s m) j m)
  measurable _ _ := (B.measurable _ _).union
    ((T.measurable_reject _ _ _).preimage measurable_fst)

/-- A single successful replica guarantees each fixed template
condition on all sufficiently late terms of the same sequence. -/
theorem eventually_ok (r : (T.retain s).experiment.Outcome) {j : ℕ}
    (hj : r.success j) (t : ℕ) :
    ∀ᶠ i in atTop, (T.retain s).pair r i ∉ T.fail (s (r.index i)) j t := by
  filter_upwards [r.origin hj, r.asc.tendsto_atTop.eventually_ge_atTop t] with i hi hti
  intro hf
  apply ((T.retain s).ok r j i 0).mp hi
  exact Or.inr (mem_iUnion.mpr ⟨⟨t, Nat.lt_succ_of_le hti⟩, hf⟩)

/-- The original arithmetic tests are read on the same cloud
index and the same private phase as the retained tests. -/
theorem original (r : (T.retain s).experiment.Outcome) {j i q : ℕ}
    (h : r.ok j i q) :
    ((T.retain s).pair r i, (T.retain s).action.angle r.phase +
      q • (T.retain s).action.v) ∉ B.bad (s (r.index i)) j :=
  fun he => ((T.retain s).ok r j i q).mp h (Or.inl he)

end Templates

end
end SectionConjecture.LogBound.Sampling
