import SectionConjecture.LogBound.Trace.Bounds
import SectionConjecture.LogBound.Trace.Rate
import SectionConjecture.LogBound.Trace.Transport

/-!
# One moment bound for the complex internal comparison

Lemma 22.4 (`lem:fixed5`), (22.2) and §23.5. The common
endpoint uses only the division point and the angles. The arc
endpoint can use the rest of the sample. Maximization on the
compact is performed on a mean of volumes.
-/

open Filter Topology MeasureTheory Set

namespace SectionConjecture.LogBound.Trace

noncomputable section

variable {g : ℕ} {B : Basis g} {D C U : Set (Space g)}
  {b : Space g → ℝ} {κ : Space g → Space g}

/-- The common data at one cloud index and fixed values of the
other complex parameters. -/
structure Internal (B : Basis g) (D U : Set (Space g)) (b : Space g → ℝ)
    (L M : ℝ) (m : ℕ) where
  F : Atlas B {x | x ∈ U ∧ b x < L}
  R : ℝ
  pos : 0 < R
  bound : ∀ z, ∀ i, |((F.chart z).sheet i).value z| ≤ R * M
  a : Space g
  good : Set (Index g m)
  compact : ∀ i ∈ good, ∃ n, lift B m a i + period B n ∈ D

namespace Internal

variable {L M : ℝ} {m : ℕ} (T : Internal B D U b L M m)

/-- Positive part after the average over lifts, markings and windows.
No normalization by the mass of the working event. -/
def error (κ : Space g → Space g) (K : ℝ) (x : Index g m × (Fin g → ℝ)) (y : Space g) : ℝ :=
  loss B κ K T.a (T.F.value T.R) T.good (fun _ _ => T.F.value T.R y) x.1 x.2

/-- Maximize the whole internal mean on the compact set once.
The extra sample data need no conditional independence assumption. -/
theorem envelope (hC : IsCompact C) (hne : C.Nonempty)
    (hCL : C ⊆ {x | x ∈ U ∧ b x < L}) :
    ∃ w ∈ C, ∀ (κ : Space g → Space g) (K : ℝ) (x : Index g m × (Fin g → ℝ)) (y : Space g),
      (x.1 ∈ T.good → y ∈ C) → T.error κ K x y ≤ T.error κ K x w := by
  classical
  have hf := T.F.bound T.pos T.bound
  have hp := T.F.psh T.pos fun x hx => (abs_le.mp (hf x hx)).1
  obtain ⟨w, hw, hw'⟩ := UpperSemicontinuousOn.exists_isMaxOn hne hC (hp.1.mono hCL)
  refine ⟨w, hw, ?_⟩
  intro κ K x y hy
  unfold error loss
  by_cases h : x.1 ∈ T.good
  · simp only [ite_eq_left h]
    exact max_le_max (sub_le_sub (hw' (hy h)) le_rfl) le_rfl
  · simp only [ite_eq_right h, le_refl]

end Internal

/-- A single admissible row controls all replicas of the trace
contribution, including over repeated observations of the same point.
The thresholds and the row precede the choice of the sample law and
the actual charts. -/
theorem internal_row {B' : Scales.Band} {k a s P : ℕ → ℝ} {eligible : ℕ → ℕ → Prop}
    {M Z c H : ℝ}
    (hg : 0 < g) (hb : Depth B U b) (hD : IsCompact D) (hDU : D ⊆ U)
    (hC : IsCompact C) (hCU : C ⊆ U) (hne : C.Nonempty)
    (hκ : AnalyticAt ℂ κ 0) (hz : κ 0 = 0) (hinv : Function.Bijective (fderiv ℂ κ 0))
    (hM : 0 < M) (hZ : 0 ≤ Z) (hc : 0 < c) (hH : 0 ≤ H)
    (hk : Tendsto k atTop atTop) (ha : ∀ᶠ i in atTop, B'.admits (a i) (s i))
    (hw : ∃ W, ∀ᶠ i in atTop, |P i| ≤ W * k i ^ B'.δ)
    (hd : ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ m, eligible i m →
      k i ^ (B'.lambda₀ - ε) ≤ (m : ℝ)) :
    ∃ (r : Flags.Row B' k) (K₀ L₀ : ℝ), ∀ᶠ i in atTop,
      ∀ m, eligible i m → 1 ≤ m →
      ∀ K L : ℝ, K₀ ≤ K → L₀ ≤ L → K ≤ H * k i → c * k i ^ s i ≤ L →
      ∀ (T : Internal B D U b L M m) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
        (x : Ω → Index g m × (Fin g → ℝ)) (y : Ω → Space g) (v : Ω → ℝ),
      MeasurePreserving x μ (law g m) → Integrable v μ →
      (∀ᵐ z ∂μ, ((x z).1 ∈ T.good → y z ∈ C) ∧
        v z ≤ Z * P i ^ 2 * T.error κ K (x z) (y z)) →
      (∫ z, v z ∂μ) ≤ r.bound i := by
  obtain ⟨A, K₀, L₀, hA, _, _, hf⟩ := volume_bound hg hb hD hDU hC hCU hne hκ hz hinv
  obtain ⟨r, hr⟩ := row hM.le hA.le hc hH hZ hk ha hw hd
  obtain ⟨J, hJ⟩ := hC.bddAbove_image (hb.continuous.mono hCU)
  refine ⟨r, K₀, max L₀ (J + 1), ?_⟩
  filter_upwards [hr] with i hi
  intro m he hm K L hK hL hK' hL' T Ω inst μ x y v hx hv hv'
  have hCL : C ⊆ {z | z ∈ U ∧ b z < L} := by
    intro z h
    exact ⟨hCU h, (hJ (mem_image_of_mem _ h)).trans_lt
      ((lt_add_one _).trans_le ((le_max_right ..).trans hL))⟩
  obtain ⟨w, hw', hw''⟩ := T.envelope hC hne hCL
  obtain ⟨hu, hu'⟩ := hf K hK L ((le_max_left ..).trans hL) m hm T.a T.R M T.pos hM
    T.F T.bound T.good (fun _ _ => w) T.compact (fun _ _ => ⟨measurable_const, fun _ => hw'⟩)
  have hpos : 0 ≤ Z * P i ^ 2 := by positivity
  refine (cost_le hm hx hu (Z := Z * P i ^ 2) hv ?_).trans
    ((mul_le_mul_of_nonneg_left hu' hpos).trans (hi m he hm K L hK' hL'))
  exact hv'.mono fun z hz => hz.2.trans (mul_le_mul_of_nonneg_left
    (hw'' κ K (x z) (y z) hz.1) hpos)

end
end SectionConjecture.LogBound.Trace
