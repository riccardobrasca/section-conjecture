import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.TorusIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Semicontinuity.Basic
import OAI.Analysis.Harmonic.Convexity
/-!
# The trace of a bounded plurisubharmonic function

Theorem 22.3 (`thm:trace`), addendum Proposition 41. Work in the Lie
coordinates of the proof. A real basis gives the lattice. The compact sets
are represented by compact sets of lifts, with membership taken modulo
the lattice. For the divisor we use precisely its analytic properties from
Step 1 of the addendum. In particular the bound on the curvature is
independent of L.
-/

open Filter MeasureTheory Set Topology

namespace SectionConjecture.LogBound.Trace

noncomputable section

variable {g : ℕ}

/-- Lie coordinates on the universal cover. -/
abbrev Space (g : ℕ) := Fin g → ℂ

/-- A real basis, with the integer span as the period lattice. -/
abbrev Basis (g : ℕ) := (Fin (2 * g) → ℝ) ≃L[ℝ] Space g

/-- The period attached to an integral coordinate vector. -/
def period (B : Basis g) (n : Fin (2 * g) → ℤ) : Space g := B fun i => (n i : ℝ)

/-- A lifted function on the complex torus. -/
def Periodic (B : Basis g) (f : Space g → ℝ) : Prop :=
  ∀ n, Function.Periodic f (period B n)

/-- Plurisubharmonicity on an open set, by the local submean inequality
on complex lines. The functions in the trace estimate are locally bounded.
The continuous one-variable predicate in OAI `Analysis/Harmonic/Subharmonic`
would impose continuity in place of upper semicontinuity. -/
def PshOn (f : Space g → ℝ) (U : Set (Space g)) : Prop :=
  UpperSemicontinuousOn f U ∧ ∀ x ∈ U, ∀ v : Space g,
    ∀ᶠ r in 𝓝[>] (0 : ℝ), f x ≤ Real.circleAverage (fun z : ℂ => f (x + z • v)) 0 r

/-- Squared Euclidean norm in the curvature correction. -/
def square (x : Space g) : ℝ := ∑ i, Complex.normSq (x i)

/-- Analytic hypotheses on the depth in Theorem 22.3. For a divisor, U is
the lifted complement, b the negative log norm in a smooth metric. The last
field is the upper curvature bound on b used in addendum Proposition 41,
Step 1. No value of b on the divisor is used. -/
structure Depth (B : Basis g) (U : Set (Space g)) (b : Space g → ℝ) : Prop where
  isOpen : IsOpen U
  invariant : ∀ n x, x + period B n ∈ U ↔ x ∈ U
  periodic : ∀ n x, x ∈ U → b (x + period B n) = b x
  nonneg : ∀ x ∈ U, 0 ≤ b x
  continuous : ContinuousOn b U
  sublevel : ∀ r : ℝ, IsClosed {x | x ∈ U ∧ b x ≤ r}
  curvature : ∃ C : ℝ, 0 ≤ C ∧ PshOn (fun z => -b z + C * square z) U

/-- The inverse images under multiplication by m of the class of a,
one per residue vector. -/
def lift (B : Basis g) (m : ℕ) (a : Space g) (i : Fin (2 * g) → Fin m) : Space g :=
  (m : ℝ)⁻¹ • (a + B (fun j => ((i j).val : ℝ)))

/-- Angular average over the product of g circles of radius exp(−K)
in the chart coordinates, with total mass one. -/
def average (K : ℝ) (f : Space g → ℝ) : ℝ :=
  ((2 * Real.pi) ^ g)⁻¹ * ∫ θ in Icc (0 : Fin g → ℝ) (fun _ => 2 * Real.pi),
    f (torusMap 0 (fun _ => Real.exp (-K)) θ)

/-- The positive part is taken relative to the supremum on C. The
normalization is by the full fibre, even when few of its points lie in D. -/
def deficit (B : Basis g) (D C : Set (Space g)) (κ : Space g → Space g)
    (K : ℝ) (m : ℕ) (a : Space g) (f : Space g → ℝ) : ℝ := by
  classical
  exact ((m : ℝ) ^ (2 * g))⁻¹ * ∑ i : Fin (2 * g) → Fin m,
    if ∃ n, lift B m a i + period B n ∈ D then
      average K fun Δ => max ((⨆ y : C, f y) - f (lift B m a i + κ Δ)) 0
    else 0

/-! ### Global potentials and truncation (addendum Proposition 41, Step 1) -/

/-- A bounded periodic potential with curvature cost ε in Lie coordinates. -/
structure Potential (B : Basis g) (ε : ℝ) (v : Space g → ℝ) : Prop where
  periodic : Periodic B v
  bounded : ∃ M : ℝ, ∀ x, |v x| ≤ M
  psh : PshOn (fun z => v z + ε * square z) univ

variable {B : Basis g} {ε : ℝ} {v : Space g → ℝ}

private lemma Potential.le_sup (hv : Potential B ε v) (x : Space g) :
    v x ≤ ⨆ z, v z := by
  obtain ⟨M, hM⟩ := hv.bounded
  exact le_ciSup (show BddAbove (range v) from ⟨M, by
    rintro _ ⟨z, rfl⟩
    exact (le_abs_self _).trans (hM z)⟩) x

private lemma Potential.measurable (hv : Potential B ε v) : Measurable v := by
  have h : Continuous (fun z : Space g => ε * square z) := by
    unfold square
    fun_prop
  simpa only [Pi.sub_def, add_sub_cancel_right] using
    (upperSemicontinuousOn_univ_iff.mp hv.psh.1).measurable.sub h.measurable

private lemma Potential.integrableOn {n : ℕ} (hv : Potential B ε v)
    {p : (Fin n → ℝ) → Space g} (hp : Continuous p) (l u : Fin n → ℝ) :
    IntegrableOn (fun t => v (p t)) (Icc l u) := by
  obtain ⟨M, hM⟩ := hv.bounded
  refine Integrable.mono' (integrableOn_const (C := M) measure_Icc_lt_top.ne)
    (hv.measurable.comp hp.measurable).aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by simpa using hM (p t)

private lemma continuous_square : Continuous (square (g := g)) := by
  unfold square
  fun_prop

private lemma square_add_square_sub (x y : Space g) :
    square (x + y) + square (x - y) = 2 * (square x + square y) := by
  simp only [square, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.add_apply, Pi.sub_apply, Complex.normSq_add, Complex.normSq_sub]
  ring

private lemma square_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] (z : 𝕜) (d : Space g) :
    square (z • d) = ‖z‖ ^ 2 * square d := by
  simp only [square, Pi.smul_apply, Complex.normSq_eq_norm_sq, norm_smul, mul_pow, Finset.mul_sum]

/-- Pair opposite points on the circle to cancel the linear terms. -/
private lemma circleAverage_square (x d : Space g) (r : ℝ) :
    Real.circleAverage (fun z : ℂ => square (x + z • d)) 0 r =
      square x + r ^ 2 * square d := by
  let F := fun z : ℂ => square (x + z • d)
  have hc : Continuous F := by unfold F square; fun_prop
  have hc' : Continuous (fun z => F (-z)) := hc.comp continuous_neg
  have hn : Real.circleAverage (fun z => F (-z)) 0 r = Real.circleAverage F 0 r := by
    rw [← Real.circleAverage_neg_radius (f := F)]
    simp [Real.circleAverage, circleMap]
  have h : Real.circleAverage (fun z => F z + F (-z)) 0 r =
      2 * (square x + r ^ 2 * square d) := by
    apply Real.circleAverage_const_on_circle
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    dsimp only [F]
    rw [neg_smul, ← sub_eq_add_neg, square_add_square_sub, square_smul, hz, sq_abs]
  rw [Real.circleAverage_fun_add hc.continuousOn.circleIntegrable'
    hc'.continuousOn.circleIntegrable', hn] at h
  change Real.circleAverage F 0 r = _
  linarith

private lemma circleAverage_mul (c : ℝ) (f : ℂ → ℝ) (r : ℝ) :
    Real.circleAverage (fun z => c * f z) 0 r = c * Real.circleAverage f 0 r :=
  Real.circleAverage_fun_smul (a := c) (f := f)

private lemma circleAverage_add_square {f : Space g → ℝ} {x d : Space g} {r : ℝ}
    (hi : CircleIntegrable (fun z : ℂ => f (x + z • d)) 0 r) (c : ℝ) :
    Real.circleAverage (fun z : ℂ => f (x + z • d) + c * square (x + z • d)) 0 r =
      Real.circleAverage (fun z : ℂ => f (x + z • d)) 0 r +
        c * (square x + r ^ 2 * square d) := by
  have hc : Continuous (fun z : ℂ => c * square (x + z • d)) := by unfold square; fun_prop
  rw [Real.circleAverage_fun_add hi hc.continuousOn.circleIntegrable', circleAverage_mul,
    circleAverage_square]

private lemma circleIntegrable_line {S : Set (Space g)} {f : Space g → ℝ} {M : ℝ}
    (hf : UpperSemicontinuousOn f S) (hb : ∀ y ∈ S, |f y| ≤ M)
    {x d : Space g} {r : ℝ}
    (hs : MapsTo (fun z : ℂ => x + z • d) (Metric.sphere 0 |r|) S) :
    CircleIntegrable (fun z : ℂ => f (x + z • d)) 0 r := by
  let p := fun θ => x + circleMap 0 r θ • d
  have hp : Continuous p := by unfold p; fun_prop
  have hm : Measurable (f ∘ p) := (upperSemicontinuousOn_univ_iff.mp
    (hf.comp hp.continuousOn (fun θ _ => hs (circleMap_mem_sphere' 0 r θ)))).measurable
  refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M))
    hm.aestronglyMeasurable ?_
  exact Eventually.of_forall fun θ => by
    simpa [p] using hb (p θ) (hs (circleMap_mem_sphere' 0 r θ))

/-- The extension by the constant branch in Proposition 41, Step 1. -/
def truncate (U : Set (Space g)) (b : Space g → ℝ) (L : ℝ) (f : Space g → ℝ)
    (x : Space g) : ℝ := by
  classical
  exact if x ∈ U ∧ b x < L then max (f x - 8 * b x / L) (-3) else -3

private lemma eventually_mapsTo_line {x : Space g} {S : Set (Space g)} (hs : S ∈ 𝓝 x)
    (d : Space g) : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      MapsTo (fun z : ℂ => x + z • d) (Metric.sphere 0 |r|) S := by
  have hc : ContinuousAt (fun z : ℂ => x + z • d) 0 := by fun_prop
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.mp
    (hc.preimage_mem_nhds (t := S) (by simpa using hs))
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr z hz
  rw [Metric.mem_sphere, abs_of_pos hr.1] at hz
  exact hsub (Metric.mem_ball.mpr (hz.trans_lt hr.2))

private lemma pshOn_univ_of_locally {f : Space g → ℝ}
    (h : ∀ x, ∃ S ∈ 𝓝 x, ∃ w, PshOn w S ∧ EqOn w f S) : PshOn f univ := by
  constructor
  · rw [upperSemicontinuousOn_univ_iff]
    intro x a ha
    obtain ⟨S, hs, w, hw, he⟩ := h x
    have hx := mem_of_mem_nhds hs
    have ht := upperSemicontinuousWithinAt_iff.mp (hw.1 x hx) a (by rwa [he hx])
    rw [nhdsWithin_eq_nhds.mpr hs] at ht
    filter_upwards [ht, hs] with y hy hys
    exact (he hys).symm.trans_lt hy
  · intro x _ d
    obtain ⟨S, hs, w, hw, he⟩ := h x
    have hx := mem_of_mem_nhds hs
    filter_upwards [hw.2 x hx d, eventually_mapsTo_line hs d] with r hr hmap
    rw [← he hx]
    exact hr.trans_eq (Real.circleAverage_congr_sphere fun _ hz => he (hmap hz))

private lemma pshOn_const_add_square (S : Set (Space g)) (c : ℝ) (hε : 0 ≤ ε) :
    PshOn (fun x => c + ε * square x) S := by
  have hc : Continuous (fun x : Space g => c + ε * square x) :=
    continuous_const.add (continuous_const.mul continuous_square)
  refine ⟨hc.continuousOn.upperSemicontinuousOn, fun x _ d => Eventually.of_forall fun r => ?_⟩
  rw [circleAverage_add_square (f := fun _ => c) (x := x) (d := d) (circleIntegrable_const c 0 r),
    Real.circleAverage_const]
  have hd : 0 ≤ square d := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hε)

private lemma le_circleAverage_max {F G : ℂ → ℝ} {r a b : ℝ}
    (hi : CircleIntegrable F 0 r) (hj : CircleIntegrable G 0 r)
    (ha : a ≤ Real.circleAverage F 0 r) (hb : b ≤ Real.circleAverage G 0 r) :
    max a b ≤ Real.circleAverage (fun z => max (F z) (G z)) 0 r := by
  have hmax : CircleIntegrable (fun z => max (F z) (G z)) 0 r := by
    rw [circleIntegrable_def, intervalIntegrable_iff] at hi hj ⊢
    exact hi.integrable.sup hj.integrable
  exact max_le (ha.trans (Real.circleAverage_mono hi hmax fun _ _ => le_max_left ..))
    (hb.trans (Real.circleAverage_mono hj hmax fun _ _ => le_max_right ..))

/-- On the strict sublevel, only the first summand needs a boundedness hypothesis.
The two corrections are continuous there. -/
private lemma pshOn_max_add {S : Set (Space g)} (hs : IsOpen S) {f u w : Space g → ℝ}
    (hf : PshOn f S) (hb : ∀ y ∈ S, |f y| ≤ 1)
    (hu : PshOn u S) (huc : ContinuousOn u S) (hw : PshOn w S) (hwc : ContinuousOn w S)
    {c : ℝ} (hc : 0 ≤ c) : PshOn (fun x => max (f x + c * u x) (w x)) S := by
  have hcu : ContinuousOn (fun x => c * u x) S := continuousOn_const.mul huc
  refine ⟨(hf.1.add hcu.upperSemicontinuousOn).sup hw.1, ?_⟩
  intro x hx d
  filter_upwards [eventually_mapsTo_line (hs.mem_nhds hx) d, hf.2 x hx d, hu.2 x hx d,
    hw.2 x hx d] with r hmap hfr hur hwr
  have hp : Continuous (fun z : ℂ => x + z • d) := by fun_prop
  have hi := circleIntegrable_line hf.1 hb hmap
  have hj : CircleIntegrable (fun z : ℂ => c * u (x + z • d)) 0 r :=
    (hcu.comp hp.continuousOn hmap).circleIntegrable'
  have hk : CircleIntegrable (fun z : ℂ => w (x + z • d)) 0 r :=
    (hwc.comp hp.continuousOn hmap).circleIntegrable'
  refine le_circleAverage_max (hi.add hj) hk ?_ hwr
  rw [Real.circleAverage_fun_add hi hj, circleAverage_mul]
  exact add_le_add hfr (mul_le_mul_of_nonneg_left hur hc)

/-- Theorem 22.3, addendum Proposition 41,
Step 1. On the strict sublevel use the maximum of two corrected psh functions.
Off the closed half sublevel the constant branch applies locally. -/
theorem truncate_psh {U : Set (Space g)} {b f : Space g → ℝ}
    (hb : Depth B U b) {H : ℝ} (hH : 0 ≤ H) (hbH : PshOn (fun z => -b z + H * square z) U)
    {L : ℝ} (hL : 0 < L) (hf : PshOn f {x | x ∈ U ∧ b x < L})
    (hbound : ∀ x ∈ U, b x < L → |f x| ≤ 1) :
    PshOn (fun z => truncate U b L f z + 8 * H / L * square z) univ := by
  let S := {y | y ∈ U ∧ b y < L}
  let u := fun y => -b y + H * square y
  let w := fun y : Space g => -3 + 8 * H / L * square y
  have hw (T : Set (Space g)) : PshOn w T := pshOn_const_add_square T (-3) (by positivity)
  apply pshOn_univ_of_locally
  intro x
  by_cases hx : x ∈ S
  · have hs : IsOpen S := hb.continuous.isOpen_inter_preimage hb.isOpen isOpen_Iio
    have hsub : S ⊆ U := fun _ hy => hy.1
    have hu : PshOn u S := ⟨hbH.1.mono hsub, fun y hy => hbH.2 y (hsub hy)⟩
    have huc : ContinuousOn u S := (hb.continuous.mono hsub).neg.add
      (continuousOn_const.mul continuous_square.continuousOn)
    have hwc : Continuous w := continuous_const.add (continuous_const.mul continuous_square)
    refine ⟨S, hs.mem_nhds hx, _, pshOn_max_add hs hf (fun y hy => hbound y hy.1 hy.2)
      hu huc (hw S) hwc.continuousOn (c := 8 / L) (by positivity), ?_⟩
    intro y hy
    simp only [truncate, ite_eq_left (show y ∈ U ∧ b y < L from hy), u, w]
    rw [← max_add_add_right]
    congr 1
    ring
  · let T := {y | y ∈ U ∧ b y ≤ L / 2}ᶜ
    have ht : x ∈ T := fun h => hx ⟨h.1, h.2.trans_lt (half_lt_self hL)⟩
    refine ⟨T, (hb.sublevel (L / 2)).isOpen_compl.mem_nhds ht, w, hw T, ?_⟩
    intro y hy
    dsimp only [truncate, w]
    split
    · next h =>
      have hhalf : L / 2 < b y := lt_of_not_ge fun he => hy ⟨h.1, he⟩
      have hpen : 4 ≤ 8 * b y / L := (le_div_iff₀ hL).mpr (by linarith)
      have hf' := (abs_le.mp (hbound y h.1 h.2)).2
      rw [max_eq_right (by linarith : f y - 8 * b y / L ≤ -3)]
    · rfl

private lemma truncate_potential {U : Set (Space g)} {b f : Space g → ℝ}
    (hb : Depth B U b) {H : ℝ} (hH : 0 ≤ H) (hbH : PshOn (fun z => -b z + H * square z) U)
    {L : ℝ} (hL : 0 < L) (hp : Periodic B f) (hf : PshOn f {x | x ∈ U ∧ b x < L})
    (hbound : ∀ x ∈ U, b x < L → |f x| ≤ 1) :
    Potential B (8 * H / L) (truncate U b L f) := by
  classical
  refine ⟨?_, ⟨3, ?_⟩, truncate_psh hb hH hbH hL hf hbound⟩
  · intro n x
    by_cases hx : x ∈ U
    · simp [truncate, hb.invariant, hx, hb.periodic n x hx, hp n x]
    · simp [truncate, hb.invariant, hx]
  · intro x
    unfold truncate
    split
    · next h =>
      have h₁ := (abs_le.mp (hbound x h.1 h.2)).2
      have h₂ := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (hb.nonneg x h.1)) hL.le
      exact abs_le.mpr ⟨le_max_right .., max_le (by linarith) (by norm_num)⟩
    · norm_num

/-! ### The normalized trace (addendum Proposition 41, Steps 2–3) -/

private def fibreMean (g m : ℕ) (F : (Fin (2 * g) → Fin m) → ℝ) : ℝ :=
  ((m : ℝ) ^ (2 * g))⁻¹ * ∑ i, F i

private lemma fibreMean_mono {m : ℕ} {F G : (Fin (2 * g) → Fin m) → ℝ}
    (h : ∀ i, F i ≤ G i) : fibreMean g m F ≤ fibreMean g m G :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by positivity)

private lemma fibreMean_const {m : ℕ} (hm : 1 ≤ m) (c : ℝ) :
    fibreMean g m (fun _ => c) = c := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  simp [fibreMean, hm'.ne']

/-- Normalized trace along multiplication by m, Proposition 41, Step 3. -/
def fibreTrace (B : Basis g) (m : ℕ) (v : Space g → ℝ) (a : Space g) : ℝ :=
  fibreMean g m fun i => v (lift B m a i)

private lemma fibreTrace_bounded {m : ℕ} (hm : 1 ≤ m) (hv : Potential B ε v) :
    ∃ M : ℝ, ∀ x, |fibreTrace B m v x| ≤ M := by
  obtain ⟨M, hM⟩ := hv.bounded
  refine ⟨M, fun x => abs_le.mpr ⟨?_, ?_⟩⟩
  · rw [← fibreMean_const (g := g) hm (-M)]
    exact fibreMean_mono fun i => (abs_le.mp (hM _)).1
  · rw [← fibreMean_const (g := g) hm M]
    exact fibreMean_mono fun i => (abs_le.mp (hM _)).2

/-- The torus mean in real basis coordinates, Proposition 41, Step 2. -/
def latticeMean (B : Basis g) (v : Space g → ℝ) : ℝ :=
  ⨍ t in Icc (0 : Fin (2 * g) → ℝ) (fun _ => 1), v (B t)

private lemma latticeMean_le_sup (hv : Potential B ε v) : latticeMean B v ≤ ⨆ z, v z := by
  have h := hv.integrableOn B.continuous 0 (fun _ => 1)
  obtain ⟨x, _, hx⟩ := exists_setAverage_le (by
    intro he
    have hvol := Real.volume_Icc_pi_toReal (fun _ : Fin (2 * g) =>
      (zero_le_one : (0 : ℝ) ≤ 1))
    simp [Pi.zero_def] at he
    simp [he] at hvol) measure_Icc_lt_top.ne h
  exact hx.trans (hv.le_sup _)

open scoped Pointwise in
private lemma integral_sum_unitCube {n m : ℕ} (hm : 0 < (m : ℝ)) (w : (Fin n → ℝ) → ℝ) :
    let Q := Set.pi univ (fun _ : Fin n => Ico (0 : ℝ) 1)
    let a := fun (i : Fin n → Fin m) (j : Fin n) => ((i j).val : ℝ)
    (∀ i, IntegrableOn (fun t => w (t + a i)) Q) →
      (∫ t in Q, ∑ i, w (t + a i)) = ∫ t in (m : ℝ) • Q, w t := by
  intro Q a hi
  let S := fun i => (· + a i) '' Q
  -- Each coordinate's floor recovers the unique translate containing the point.
  have hmem (i : Fin n → Fin m) (x : Fin n → ℝ) :
      x ∈ S i ↔ ∀ j, 0 ≤ x j ∧ ⌊x j⌋₊ = (i j).val := by
    constructor
    · rintro ⟨t, ht, rfl⟩ j
      obtain ⟨hl, hu⟩ := mem_univ_pi.mp ht j
      refine ⟨add_nonneg hl (Nat.cast_nonneg _), ?_⟩
      simp only [Pi.add_apply, a, Nat.floor_add_natCast hl, Nat.floor_eq_zero.mpr hu, zero_add]
    · intro hx
      refine ⟨x - a i, mem_univ_pi.mpr fun j => ?_, sub_add_cancel ..⟩
      change x j - ((i j).val : ℝ) ∈ Ico (0 : ℝ) 1
      rw [← (hx j).2]
      exact ⟨Nat.zero_le_self_sub_floor (hx j).1, Nat.self_sub_floor_lt_one _⟩
  have hd : Pairwise (fun i k => Disjoint (S i) (S k)) := by
    intro i k hik
    refine Set.disjoint_left.mpr fun x hx hy => hik ?_
    exact funext fun j => Fin.ext (((hmem i x).mp hx j).2.symm.trans ((hmem k x).mp hy j).2)
  have hcover : (m : ℝ) • Q = ⋃ i, S i := by
    ext x
    simp only [mem_smul_set_iff_inv_smul_mem₀ hm.ne', Q, mem_univ_pi, Pi.smul_apply,
      smul_eq_mul, mem_Ico, le_inv_mul_iff₀ hm, inv_mul_lt_iff₀ hm, mul_zero, mul_one,
      mem_iUnion, hmem]
    constructor
    · intro hx
      exact ⟨fun j => ⟨⌊x j⌋₊, (Nat.floor_lt (hx j).1).mpr (hx j).2⟩, fun j => ⟨(hx j).1, rfl⟩⟩
    · rintro ⟨i, hi⟩ j
      refine ⟨(hi j).1, Nat.lt_of_floor_lt ?_⟩
      rw [(hi j).2]
      exact (i j).isLt
  have hQ : MeasurableSet Q := MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ico
  have hs (i) : MeasurableSet (S i) := (measurableEmbedding_addRight (a i)).measurableSet_image' hQ
  have hw (i) : IntegrableOn w (S i) :=
    ((measurePreserving_add_right volume (a i)).integrableOn_image
      (measurableEmbedding_addRight (a i))).mpr (hi i)
  rw [integral_finsetSum _ (fun i _ => hi i), hcover, integral_iUnion_fintype hs hd hw]
  exact Finset.sum_congr rfl fun i _ =>
    ((measurePreserving_add_right volume (a i)).setIntegral_image_emb
      (measurableEmbedding_addRight (a i)) w Q).symm

/-- Theorem 22.3, addendum Proposition 41, Step 3. Under the affine
lifts the unit cube splits into subcubes of volume m⁻²ᵍ with null overlaps. -/
theorem latticeMean_fibreTrace (B : Basis g) {m : ℕ} (hm : 1 ≤ m)
    (hv : Measurable v) (hb : ∃ M : ℝ, ∀ x, |v x| ≤ M) :
    latticeMean B (fibreTrace B m v) = latticeMean B v := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let Q := Set.pi univ (fun _ : Fin (2 * g) => Ico (0 : ℝ) 1)
  have hQ : Q =ᵐ[volume] Icc (0 : Fin (2 * g) → ℝ) (fun _ => 1) :=
    Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : Fin (2 * g) => (volume : Measure ℝ))
      (f := 0) (g := fun _ => 1)
  let w := fun t => v (B ((m : ℝ)⁻¹ • t))
  let a := fun (i : Fin (2 * g) → Fin m) (j : Fin (2 * g)) => ((i j).val : ℝ)
  have hi (i) : IntegrableOn (fun t => w (t + a i)) Q := by
    obtain ⟨M, hM⟩ := hb
    have hc : Continuous (fun t => B ((m : ℝ)⁻¹ • (t + a i))) := by fun_prop
    refine IntegrableOn.congr_set_ae ?_ hQ
    refine Integrable.mono' (integrableOn_const (C := M) measure_Icc_lt_top.ne)
      (hv.comp hc.measurable).aestronglyMeasurable ?_
    exact Eventually.of_forall fun t => by simpa [w] using hM (B ((m : ℝ)⁻¹ • (t + a i)))
  unfold latticeMean
  rw [setAverage_eq, setAverage_eq]
  congr 1
  rw [← setIntegral_congr_set hQ, ← setIntegral_congr_set hQ]
  simp only [fibreTrace, fibreMean, lift, ← map_add, ← map_smul]
  rw [integral_const_mul, integral_sum_unitCube hm' w hi]
  simpa only [w, inv_smul_smul₀ hm'.ne', Module.finrank_pi, Fintype.card_fin, smul_eq_mul]
    using (Measure.setIntegral_comp_smul_of_pos volume w Q hm').symm

private lemma Potential.upperSemicontinuous (hv : Potential B ε v) :
    UpperSemicontinuous v := by
  have hc : Continuous (fun x : Space g => -(ε * square x)) :=
    (continuous_const.mul continuous_square).neg
  simpa only [add_neg_cancel_right] using
    (upperSemicontinuousOn_univ_iff.mp hv.psh.1).add hc.upperSemicontinuous

private lemma Potential.circleIntegrable (hv : Potential B ε v) (x d : Space g) (r : ℝ) :
    CircleIntegrable (fun z : ℂ => v (x + z • d)) 0 r := by
  obtain ⟨M, hM⟩ := hv.bounded
  exact circleIntegrable_line (hv.upperSemicontinuous.upperSemicontinuousOn univ)
    (fun y _ => hM y) (mapsTo_univ _ _)

/-- After cancelling the central quadratic, the error depends only on the direction. -/
private lemma Potential.submean (hv : Potential B ε v) (x d : Space g) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), v x ≤
      Real.circleAverage (fun z : ℂ => v (x + z • d)) 0 r + ε * (r ^ 2 * square d) := by
  filter_upwards [hv.psh.2 x (mem_univ _) d] with r hr
  rw [circleAverage_add_square (hv.circleIntegrable x d r)] at hr
  linarith only [hr]

private lemma fibreMean_add_const {m : ℕ} (hm : 1 ≤ m) (F : (Fin (2 * g) → Fin m) → ℝ)
    (c : ℝ) : fibreMean g m (fun i => F i + c) = fibreMean g m F + c := by
  have h := fibreMean_const (g := g) hm c
  unfold fibreMean at *
  rw [Finset.sum_add_distrib, mul_add, h]

private lemma upperSemicontinuous_fibreTrace {m : ℕ} (hm : 1 ≤ m) (hv : Potential B ε v) :
    UpperSemicontinuous (fibreTrace B m v) := by
  have hsum : UpperSemicontinuous (fun x => ∑ i, v (lift B m x i)) := by
    apply upperSemicontinuous_sum
    intro i _
    exact hv.upperSemicontinuous.comp (by unfold lift; fun_prop :
      Continuous (fun x => lift B m x i))
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hw : 0 < ((m : ℝ) ^ (2 * g))⁻¹ := by positivity
  intro x y hy
  exact (hsum x _ ((lt_div_iff₀' hw).mpr hy)).mono fun _ ht => (lt_div_iff₀' hw).mp ht

private lemma circleAverage_fibreMean {m : ℕ} {r : ℝ}
    {F : (Fin (2 * g) → Fin m) → ℂ → ℝ} (hi : ∀ i, CircleIntegrable (F i) 0 r) :
    Real.circleAverage (fun z => fibreMean g m (fun i => F i z)) 0 r =
      fibreMean g m (fun i => Real.circleAverage (F i) 0 r) := by
  unfold fibreMean
  rw [circleAverage_mul, Real.circleAverage_fun_sum (fun i _ => hi i)]

/-- Theorem 22.3, addendum Proposition 41,
Step 3. Pull back the corrected line means, remove the affine part of the
translated quadratic and average over the finitely many lifts. -/
theorem fibreTrace_psh {m : ℕ} (hm : 1 ≤ m) (hε : 0 ≤ ε) (hv : Potential B ε v) :
    PshOn (fun z => fibreTrace B m v z + ε / (m : ℝ) ^ 2 * square z) univ := by
  let δ := ε / (m : ℝ) ^ 2
  have hu := upperSemicontinuous_fibreTrace hm hv
  have hc : Continuous (fun x : Space g => δ * square x) := continuous_const.mul continuous_square
  refine ⟨upperSemicontinuousOn_univ_iff.mpr (hu.add hc.upperSemicontinuous), ?_⟩
  intro x _ d
  let D := (m : ℝ)⁻¹ • d
  let F := fun (i : Fin (2 * g) → Fin m) (z : ℂ) => v (lift B m x i + z • D)
  have he (z : ℂ) : fibreTrace B m v (x + z • d) = fibreMean g m (fun i => F i z) := by
    unfold fibreTrace F D lift
    simp only [add_right_comm x (z • d), smul_add, smul_comm (m : ℝ)⁻¹ z]
  have hall : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, v (lift B m x i) ≤
      Real.circleAverage (F i) 0 r + ε * (r ^ 2 * square D) :=
    eventually_all.mpr fun i => hv.submean (lift B m x i) D
  filter_upwards [hall] with r hr
  obtain ⟨M, hM⟩ := fibreTrace_bounded hm hv
  have hi : CircleIntegrable (fun z : ℂ => fibreTrace B m v (x + z • d)) 0 r :=
    circleIntegrable_line (hu.upperSemicontinuousOn univ) (fun y _ => hM y) (mapsTo_univ _ _)
  rw [circleAverage_add_square hi]
  simp_rw [he]
  rw [circleAverage_fibreMean (F := F) (fun i => hv.circleIntegrable _ _ r)]
  have h := fibreMean_mono hr
  rw [fibreMean_add_const hm] at h
  have hD : ε * (r ^ 2 * square D) ≤ δ * (r ^ 2 * square d) := by
    unfold D δ
    rw [div_mul_eq_mul_div, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hε
    rw [square_smul, Real.norm_eq_abs, sq_abs]
    exact le_of_eq (by ring)
  change fibreTrace B m v x ≤ _ at h
  change fibreTrace B m v x + δ * square x ≤ _ + δ * _
  linarith only [h, hD]

private lemma fibreTrace_periodic {m : ℕ} (hm : 1 ≤ m) (hp : Periodic B v) :
    Periodic B (fibreTrace B m v) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have : NeZero m := ⟨by omega⟩
  intro n a
  let r : Fin (2 * g) → Fin m := fun j =>
    ⟨(n j % m).toNat, by
      have := Int.emod_lt_of_pos (n j) (show (0 : ℤ) < m by omega)
      omega⟩
  unfold fibreTrace fibreMean
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun i => ?_
  let q : Fin (2 * g) → ℤ := fun j =>
    n j / m + if m ≤ (i j).val + (r j).val then 1 else 0
  have he : (fun j => (n j : ℝ)) + (fun j => ((i j).val : ℝ)) =
      (fun j => (((i + r) j).val : ℝ)) + (m : ℝ) • (fun j => (q j : ℝ)) := by
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    suffices n j + ((i j).val : ℤ) = ((i j + r j).val : ℤ) + (m : ℤ) * q j by
      exact_mod_cast this
    have hr : ((r j).val : ℤ) = n j % m :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    rw [Fin.val_add_eq_ite]
    simp only [q, mul_add]
    have := Int.emod_add_mul_ediv (n j) m
    split <;> simp only [mul_one, mul_zero] <;> omega
  change v (lift B m (a + period B n) i) = v (lift B m a (i + r))
  rw [← hp q (lift B m a (i + r))]
  unfold lift period
  rw [add_assoc, ← map_add, he, map_add, map_smul, ← add_assoc, smul_add,
    inv_smul_smul₀ hm'.ne']

private lemma fibreTrace_potential {m : ℕ} (hm : 1 ≤ m) (hε : 0 ≤ ε)
    (hv : Potential B ε v) : Potential B (ε / (m : ℝ) ^ 2) (fibreTrace B m v) :=
  ⟨fibreTrace_periodic hm hv.periodic, fibreTrace_bounded hm hv, fibreTrace_psh hm hε hv⟩

/-! ### Angular means and the common displacement (Proposition 41, Steps 4–5) -/

/-- The deficit after correcting for curvature at radius exp(−T). -/
def correctedDeficit (w : Space g → ℝ) (δ : ℝ) (a : Space g) (T : ℝ) : ℝ :=
  average T (fun z => (⨆ y, w y) - w (a + z)) - δ * g * Real.exp (-T) ^ 2

section

open OAI.Analysis.Harmonic

/-- Theorem 22.3, addendum Proposition 41, Step 4. Recentring the quadratic
at a makes the restriction to each complex line subharmonic. -/
private lemma Potential.subharmonic_line (hv : Potential B ε v) (hc : Continuous v)
    (a d : Space g) :
    Subharmonic (fun u : ℂ => v (a + u • d) + ε * square (u • d)) univ := by
  refine ⟨(show Continuous _ by unfold square; fun_prop).continuousOn, ?_⟩
  intro u _
  filter_upwards [hv.submean (a + u • d) d] with r hr
  have hi : CircleIntegrable (fun z : ℂ => v (a + (u • d + z • d))) 0 r := by
    simpa only [add_assoc] using hv.circleIntegrable (a + u • d) d r
  rw [← Real.circleAverage_map_add_const]
  simp only [add_comm _ u, add_smul]
  rw [circleAverage_add_square (f := fun y => v (a + y)) (x := u • d) (d := d) hi]
  simp only [add_assoc] at hr
  linarith only [hr]

/-- Theorem 22.3, addendum Proposition 41, Step 4. The global disc inequality
lets us integrate the submean without a uniform choice of local radii. -/
private lemma subharmonic_integral {F : ℂ → (Fin g → ℝ) → ℝ} {S : Set (Fin g → ℝ)}
    (hS : IsCompact S) (hc : Continuous (Function.uncurry F))
    (hs : ∀ θ, Subharmonic (fun u => F u θ) univ) :
    Subharmonic (fun u => ∫ θ in S, F u θ) univ := by
  refine Subharmonic.of_le
    (continuous_parametric_integral_of_continuous hc hS).continuousOn ?_
  intro u r hr _
  let G := fun (θ : Fin g → ℝ) (t : ℝ) => F (circleMap u r t) θ
  have hG : Continuous (Function.uncurry G) :=
    hc.comp (((continuous_circleMap u r).comp continuous_snd).prodMk continuous_fst)
  have hi : Integrable (Function.uncurry G)
      ((volume.restrict S).prod (volume.restrict (Icc 0 (2 * Real.pi)))) := by
    rw [Measure.prod_restrict]
    exact hG.continuousOn.integrableOn_compact (hS.prod isCompact_Icc)
  have hu : Continuous (F u) := hc.comp (continuous_const.prodMk continuous_id)
  rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ← integral_Icc_eq_integral_Ioc, smul_eq_mul, ← integral_integral_swap hi,
    ← integral_const_mul]
  refine integral_mono (hu.continuousOn.integrableOn_compact hS)
    (hi.integral_prod_left.const_mul _) fun θ => ?_
  simpa only [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ← integral_Icc_eq_integral_Ioc, smul_eq_mul, G] using
      (hs θ).le hr (subset_univ (Metric.closedBall u r))

/-- The directions ζ in Theorem 22.3, addendum Proposition 41, Step 4. -/
private def unitTorus (θ : Fin g → ℝ) : Space g := torusMap 0 (fun _ => 1) θ

/-- Theorem 22.3, addendum Proposition 41, Step 4. Translating the angles
changes the fundamental domain for the same lattice of periods. -/
private lemma integral_unitTorus_add (F : Space g → ℝ) (b : Fin g → ℝ) :
    (∫ θ in Icc (0 : Fin g → ℝ) (fun _ => 2 * Real.pi), F (unitTorus (b + θ))) =
      ∫ θ in Icc (0 : Fin g → ℝ) (fun _ => 2 * Real.pi), F (unitTorus θ) := by
  let Q := Set.pi univ (fun _ : Fin g => Ico (0 : ℝ) (2 * Real.pi))
  have hQ : Q =ᵐ[volume] Icc (0 : Fin g → ℝ) (fun _ => 2 * Real.pi) :=
    Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : Fin g => (volume : Measure ℝ))
      (f := 0) (g := fun _ => 2 * Real.pi)
  let e := LinearEquiv.smulOfNeZero ℝ (Fin g → ℝ) (2 * Real.pi) Real.two_pi_pos.ne'
  let D := (Pi.basisFun ℝ (Fin g)).map e
  have hrepr (t : Fin g → ℝ) (i : Fin g) : D.repr t i = (2 * Real.pi)⁻¹ * t i := by
    change (Pi.basisFun ℝ (Fin g)).repr (e.symm t) i = _
    rw [Pi.basisFun_repr]
    rfl
  have hfund := ZSpan.isAddFundamentalDomain' D volume
  have heq : ZSpan.fundamentalDomain D = Q := by
    ext t
    simp only [ZSpan.mem_fundamentalDomain, hrepr, Q, mem_univ_pi, mem_Ico,
      le_inv_mul_iff₀ Real.two_pi_pos, inv_mul_lt_iff₀ Real.two_pi_pos, mul_zero, mul_one]
  rw [heq] at hfund
  have hshift := (measurePreserving_add_left volume b).setIntegral_image_emb
    (measurableEmbedding_addLeft _) (fun θ => F (unitTorus θ)) Q
  rw [← setIntegral_congr_set hQ, ← setIntegral_congr_set hQ, ← hshift]
  let L := Submodule.span ℤ (range D)
  have : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
  refine (hfund.vadd_of_comm b).setIntegral_eq hfund (f := fun θ => F (unitTorus θ)) ?_
  intro x θ
  change F (unitTorus ((x : Fin g → ℝ) + θ)) = F (unitTorus θ)
  congr 1
  funext i
  obtain ⟨n, hn⟩ := (D.mem_span_iff_repr_mem ℤ _).mp x.property i
  rw [hrepr, eq_inv_mul_iff_mul_eq₀ Real.two_pi_pos.ne'] at hn
  change circleMap 0 1 ((x : Fin g → ℝ) i + θ i) = circleMap 0 1 (θ i)
  rw [← hn, mul_comm, add_comm]
  exact (periodic_circleMap 0 1).int_mul n (θ i)

/-- The imaginary part produces the common phase in Theorem 22.3,
addendum Proposition 41, Step 4. -/
private lemma exp_smul_unitTorus (z : ℂ) (θ : Fin g → ℝ) :
    Complex.exp (-z) • unitTorus θ =
      Complex.exp (-(z.re : ℂ)) • unitTorus ((fun _ => -z.im) + θ) := by
  funext i
  simp only [unitTorus, torusMap, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_add,
    Complex.ofReal_one, one_mul, Pi.add_apply, Complex.ofReal_add, Complex.ofReal_neg,
    ← Complex.exp_add]
  congr 1
  rw [show -z = -((z.re : ℂ) + z.im * Complex.I) by rw [Complex.re_add_im]]
  ring

/-- Theorem 22.3, addendum Proposition 41, Step 4. After exponential
substitution the angular mean depends only on the real part. -/
private lemma convex_average_of_subharmonic (W : Space g → ℝ) (hc : Continuous W)
    (hs : ∀ d : Space g, Subharmonic (fun u : ℂ => W (u • d)) univ) :
    ConvexOn ℝ univ (fun T => average T W) := by
  let Θ := Icc (0 : Fin g → ℝ) (fun _ => 2 * Real.pi)
  let F := fun (u : ℂ) (θ : Fin g → ℝ) => W (u • unitTorus θ)
  have hF : Continuous (Function.uncurry F) := by
    unfold F Function.uncurry unitTorus torusMap
    fun_prop
  have hi := subharmonic_integral (S := Θ) isCompact_Icc hF (fun θ => hs (unitTorus θ))
  have hG := (hi.nonneg_mul (by positivity : 0 ≤ ((2 * Real.pi) ^ g)⁻¹)).comp_analytic
    (φ := fun z => Complex.exp (-z)) (s := univ) (by intro z _; fun_prop) (mapsTo_univ _ _)
  refine (hG.convex_real ?_).congr ?_
  · intro z
    simp only [Function.comp_apply, F, exp_smul_unitTorus z]
    exact congrArg (fun m => ((2 * Real.pi) ^ g)⁻¹ * m)
      (integral_unitTorus_add (fun d => W (Complex.exp (-(z.re : ℂ)) • d)) (fun _ => -z.im))
  · intro T _
    have he (θ : Fin g → ℝ) : Complex.exp (-(T : ℂ)) • unitTorus θ =
        torusMap 0 (fun _ => Real.exp (-T)) θ := by
      funext i
      simp [unitTorus, torusMap, Complex.ofReal_exp]
    simp only [Function.comp_apply, F, he, average, Θ]

/-- Theorem 22.3, addendum Proposition 41, Step 4 for continuous potentials.
A fixed constant H can be kept through pointwise approximation. -/
private lemma concave_correctedDeficit_of_continuous (hv : Potential B ε v) (hc : Continuous v)
    (a : Space g) (H : ℝ) :
    ConcaveOn ℝ univ (fun T =>
      average T (fun z => H - v (a + z)) - ε * g * Real.exp (-T) ^ 2) := by
  let W := fun x => ε * square x - (H - v (a + x))
  have hw : Continuous W := by unfold W square; fun_prop
  have hs (d : Space g) : Subharmonic (fun u : ℂ => W (u • d)) univ := by
    refine ((hv.subharmonic_line hc a d).add_const (-H)).congr ?_
    intro u _
    unfold W
    ring
  refine (convex_average_of_subharmonic W hw hs).neg.congr ?_
  intro T _
  let Θ := Icc (0 : Fin g → ℝ) (fun _ => 2 * Real.pi)
  let Z := torusMap (0 : Space g) (fun _ => Real.exp (-T))
  have hZ (θ : Fin g → ℝ) : square (Z θ) = g * Real.exp (-T) ^ 2 := by
    simp [square, Z, torusMap, Complex.normSq_eq_norm_sq, Complex.norm_exp]
  have hi : IntegrableOn (fun θ => H - v (a + Z θ)) Θ := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    unfold Z torusMap
    fun_prop
  have hΘ : volume.real Θ = (2 * Real.pi) ^ g := by
    simp only [measureReal_def, Θ, Pi.zero_def,
      Real.volume_Icc_pi_toReal fun _ => Real.two_pi_pos.le, sub_zero, Fin.prod_const]
  change -(((2 * Real.pi) ^ g)⁻¹ * ∫ θ in Θ, W (Z θ)) =
    ((2 * Real.pi) ^ g)⁻¹ * (∫ θ in Θ, H - v (a + Z θ)) - ε * g * Real.exp (-T) ^ 2
  simp only [W, hZ]
  rw [integral_sub (integrableOn_const (C := ε * (g * Real.exp (-T) ^ 2))
      measure_Icc_lt_top.ne) hi, setIntegral_const, hΘ, smul_eq_mul, mul_sub,
    inv_mul_cancel_left₀ (by positivity : (2 * Real.pi) ^ g ≠ 0)]
  ring

end

/-- Theorem 22.3, addendum Proposition 41, Step 4. Approximate the potential
from above by taking the supremum of translates with a distance penalty. -/
private def regularize (v : Space g → ℝ) (n : ℕ) (x : Space g) : ℝ :=
  ⨆ y, v y - (n + 1 : ℝ) * dist x y

private lemma regularize_le {H : ℝ} (hH : ∀ y, v y ≤ H) (n : ℕ) (x : Space g) :
    regularize v n x ≤ H :=
  ciSup_le fun y => (sub_le_self _ (by positivity)).trans (hH y)

private lemma Potential.sub_dist_le_regularize (hv : Potential B ε v) (n : ℕ) (x y : Space g) :
    v y - (n + 1 : ℝ) * dist x y ≤ regularize v n x := by
  obtain ⟨M, hM⟩ := hv.bounded
  refine le_ciSup (f := fun z => v z - (n + 1 : ℝ) * dist x z) ⟨M, ?_⟩ y
  rintro _ ⟨z, rfl⟩
  exact (sub_le_self _ (by positivity)).trans (abs_le.mp (hM z)).2

private lemma Potential.le_regularize (hv : Potential B ε v) (n : ℕ) (x : Space g) :
    v x ≤ regularize v n x := by
  simpa using hv.sub_dist_le_regularize n x x

/-- Theorem 22.3, addendum Proposition 41, Step 4. The penalty outside a
fixed compact ball exceeds the oscillation, so the supremum is attained. -/
private lemma Potential.exists_regularize_eq (hv : Potential B ε v) (n : ℕ) (x : Space g) :
    ∃ y, regularize v n x = v y - (n + 1 : ℝ) * dist x y := by
  obtain ⟨M, hM⟩ := hv.bounded
  have hM₀ := (abs_nonneg _).trans (hM x)
  have hx : x ∈ Metric.closedBall x (2 * M + 1) := Metric.mem_closedBall_self (by positivity)
  have hc : Continuous (fun y => -((n + 1 : ℝ) * dist x y)) := by fun_prop
  have hu : UpperSemicontinuous (fun y => v y - (n + 1 : ℝ) * dist x y) :=
    hv.upperSemicontinuous.add hc.upperSemicontinuous
  obtain ⟨y, _, hy⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨x, hx⟩
    (isCompact_closedBall _ _) (hu.upperSemicontinuousOn _)
  refine ⟨y, le_antisymm (ciSup_le fun z => ?_) (hv.sub_dist_le_regularize n x y)⟩
  by_cases hz : z ∈ Metric.closedBall x (2 * M + 1)
  · exact hy hz
  · refine le_trans ?_ (hy hx)
    rw [Metric.mem_closedBall, dist_comm, not_le] at hz
    simp only [dist_self, mul_zero, sub_zero]
    linarith only [hz, (abs_le.mp (hM z)).2, (abs_le.mp (hM x)).1,
      show 0 ≤ (n : ℝ) * dist x z by positivity]

/-- Comparing the same translate at two centres gives the Lipschitz bound. -/
private lemma Potential.continuous_regularize (hv : Potential B ε v) (n : ℕ) :
    Continuous (regularize v n) := by
  refine (LipschitzWith.of_le_add_mul' (n + 1 : ℝ) ?_).continuous
  intro x x'
  refine ciSup_le fun y => ?_
  have h := mul_le_mul_of_nonneg_left (dist_triangle_left x' y x)
    (by positivity : 0 ≤ (n + 1 : ℝ))
  linarith only [h, hv.sub_dist_le_regularize n x' y]

private lemma Periodic.regularize_periodic (hp : Periodic B v) (n : ℕ) :
    Periodic B (regularize v n) := by
  intro m x
  symm
  refine (Equiv.addRight (period B m)).iSup_congr fun y => ?_
  simp only [Equiv.coe_addRight, hp m y, dist_add_right]

private lemma Potential.abs_regularize_le (hv : Potential B ε v) {M : ℝ} (hM : ∀ y, |v y| ≤ M)
    (n : ℕ) (x : Space g) : |regularize v n x| ≤ M :=
  abs_le.mpr ⟨(abs_le.mp (hM x)).1.trans (hv.le_regularize n x),
    regularize_le (fun y => (abs_le.mp (hM y)).2) n x⟩

/-- Theorem 22.3, addendum Proposition 41, Step 4. A translate attaining
the supremum at the centre supplies the local submean with unchanged cost. -/
private lemma Potential.regularize_potential (hv : Potential B ε v) (n : ℕ) :
    Potential B ε (regularize v n) := by
  obtain ⟨M, hM⟩ := hv.bounded
  have hc := hv.continuous_regularize n
  have hu := hc.add ((continuous_const (y := ε)).mul continuous_square)
  refine ⟨hv.periodic.regularize_periodic n, ⟨M, hv.abs_regularize_le hM n⟩,
    hu.continuousOn.upperSemicontinuousOn, ?_⟩
  intro x _ d
  obtain ⟨y, hy⟩ := hv.exists_regularize_eq n x
  filter_upwards [hv.submean y d] with r hr
  have hi : CircleIntegrable (fun z : ℂ => regularize v n (x + z • d)) 0 r :=
    (hc.comp (by fun_prop : Continuous (fun z : ℂ => x + z • d))).continuousOn.circleIntegrable'
  have h := Real.circleAverage_mono ((hv.circleIntegrable y d r).sub
    (circleIntegrable_const ((n + 1 : ℝ) * dist x y) 0 r)) hi (by
      intro z _
      simpa only [Pi.sub_apply, dist_add_right] using
        hv.sub_dist_le_regularize n (x + z • d) (y + z • d))
  rw [Real.circleAverage_sub (hv.circleIntegrable y d r) (circleIntegrable_const _ _ _),
    Real.circleAverage_const] at h
  rw [circleAverage_add_square hi, hy]
  linarith only [hr, h]

/-- Theorem 22.3, addendum Proposition 41, Step 4. The maximizing points
approach the centre, where upper semicontinuity bounds their values. -/
private lemma Potential.tendsto_regularize (hv : Potential B ε v) (x : Space g) :
    Tendsto (fun n => regularize v n x) atTop (𝓝 (v x)) := by
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun n =>
    hb.trans_le (hv.le_regularize n x), fun b hb => ?_⟩
  obtain ⟨M, hM⟩ := hv.bounded
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp (hv.upperSemicontinuous x b hb)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2 * M / δ))]
    with n hn
  obtain ⟨y, hy⟩ := hv.exists_regularize_eq n x
  have hdist : (n + 1 : ℝ) * dist x y ≤ 2 * M := by
    linarith only [hy, hv.le_regularize n x, (abs_le.mp (hM x)).1, (abs_le.mp (hM y)).2]
  have hlarge : 2 * M < (n + 1 : ℝ) * δ :=
    (div_lt_iff₀ hδ).mp (hn.trans (lt_add_one _))
  have hxy := lt_of_mul_lt_mul_left (hdist.trans_lt hlarge) (by positivity)
  rw [hy]
  exact (sub_le_self _ (by positivity)).trans_lt (hnear (by rwa [dist_comm]))

/-- Theorem 22.3, addendum Proposition 41, Step 4. Dominated convergence
for the angular means with a fixed reference value H. -/
private lemma Potential.tendsto_average_regularize (hv : Potential B ε v) (T H : ℝ)
    (p : Space g → Space g) (hp : ContinuousOn
      (fun θ => p (torusMap 0 (fun _ => Real.exp (-T)) θ))
      (Icc (0 : Fin g → ℝ) (fun _ => 2 * Real.pi))) :
    Tendsto (fun n => average T (fun z => H - regularize v n (p z))) atTop
      (𝓝 (average T (fun z => H - v (p z)))) := by
  obtain ⟨M, hM⟩ := hv.bounded
  unfold average
  refine tendsto_const_nhds.mul (tendsto_integral_of_dominated_convergence (fun _ => |H| + M)
    (fun n => ?_) (integrableOn_const measure_Icc_lt_top.ne) (fun n => ?_) ?_)
  · have hc := (hv.continuous_regularize n).comp_continuousOn hp
    exact (continuousOn_const.sub hc).aestronglyMeasurable measurableSet_Icc
  · refine Eventually.of_forall fun θ => ?_
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add le_rfl (hv.abs_regularize_le hM n _))
  · exact Eventually.of_forall fun θ => tendsto_const_nhds.sub (hv.tendsto_regularize _)

/-- Theorem 22.3, addendum Proposition 41, Step 4. Pass concavity of the
corrected angular means from continuous potentials to their pointwise limit. -/
theorem concave_correctedDeficit (hg : 0 < g) (hε : 0 ≤ ε) (hv : Potential B ε v)
    (a : Space g) : ConcaveOn ℝ univ (correctedDeficit v ε a) := by
  -- The trace estimate assumes these bounds, but concavity holds for all g and ε.
  have _ := hg
  have _ := hε
  let H := ⨆ y, v y
  let J := fun (n : ℕ) (T : ℝ) =>
    average T (fun z => H - regularize v n (a + z)) - ε * g * Real.exp (-T) ^ 2
  have hc (n : ℕ) : ConcaveOn ℝ univ (J n) :=
    concave_correctedDeficit_of_continuous (hv.regularize_potential n)
      (hv.continuous_regularize n) a H
  have hlim (T : ℝ) : Tendsto (fun n => J n T) atTop (𝓝 (correctedDeficit v ε a T)) := by
    have h := hv.tendsto_average_regularize T H (fun z => a + z) (by unfold torusMap; fun_prop)
    exact h.sub tendsto_const_nhds
  refine ⟨convex_univ, ?_⟩
  intro s hs t ht α β hα hβ hab
  exact le_of_tendsto_of_tendsto' (((hlim s).const_smul α).add ((hlim t).const_smul β))
    (hlim _) fun n => (hc n).2 hs ht hα hβ hab

/-! ### Analytic discs in the chart comparison (addendum Proposition 41, Step 6) -/

section

open Metric OAI.Analysis.Harmonic
open scoped ComplexConjugate

/-- Recentring at x preserves the local submean on every translated complex line. -/
private lemma Potential.subharmonic_affine (hv : Potential B ε v) (hc : Continuous v)
    (x y d : Space g) :
    Subharmonic (fun t : ℂ => v (x + (y + t • d)) + ε * square (y + t • d)) univ := by
  refine ⟨(show Continuous _ by unfold square; fun_prop).continuousOn, ?_⟩
  intro u _
  filter_upwards [hv.submean (x + (y + u • d)) d] with r hr
  have hi : CircleIntegrable (fun t : ℂ => v (x + (y + u • d + t • d))) 0 r := by
    simpa only [add_assoc] using hv.circleIntegrable (x + (y + u • d)) d r
  rw [← Real.circleAverage_map_add_const]
  simp only [add_comm _ u, add_smul, ← add_assoc y]
  rw [circleAverage_add_square (f := fun b => v (x + b)) (x := y + u • d) (d := d) hi]
  simp only [add_assoc] at hr ⊢
  linarith only [hr]

/-- A subharmonic line restriction plus a harmonic term cannot have a strict local maximum. -/
private lemma no_strict_max {f : ℂ → ℝ} (hf : Subharmonic f univ) {H : ℂ → ℂ}
    (hH : AnalyticAt ℂ H 0)
    (h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), f t + (H t).re < f 0 + (H 0).re) : False := by
  let s := {t | AnalyticAt ℂ H t}
  have h0 : (0 : ℂ) ∈ interior s :=
    mem_interior_iff_mem_nhds.mpr hH.eventually_analyticAt
  have hs : Subharmonic (fun t => (H t).re) s :=
    Subharmonic.harmonicOnNhd fun _ ht => AnalyticAt.harmonicAt_re ht
  have hm : IsLocalMax (fun t => f t + (H t).re) 0 := by
    filter_upwards [eventually_nhdsWithin_iff.mp h] with t ht
    rcases eq_or_ne t 0 with rfl | hne
    · exact le_rfl
    · exact (ht hne).le
  have he := ((hf.mono (subset_univ s)).add hs).of_localMax h0 hm
  obtain ⟨t, ht, heq⟩ := (h.and (eventually_nhdsWithin_of_eventually_nhds he)).exists
  exact ht.ne heq

/-- The two norms in the chart comparison bound the quadratic penalty from below and above. -/
private lemma square_bounds (h : Space g) :
    ‖h‖ ^ 2 ≤ square h ∧ square h ≤ g * ‖h‖ ^ 2 := by
  constructor
  · have hq : 0 ≤ square h := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    rw [← Real.le_sqrt (norm_nonneg _) hq, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    apply Real.le_sqrt_of_sq_le
    rw [← Complex.normSq_eq_norm_sq]
    exact Finset.single_le_sum (f := fun j => Complex.normSq (h j))
      (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  · calc
      _ ≤ ∑ _i : Fin g, ‖h‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [Complex.normSq_eq_norm_sq]
        gcongr
        exact norm_le_pi_norm h i
      _ = _ := by simp

/-- The squared error of the tangent approximation is negligible compared with the
strict quadratic perturbation in the disc variable. -/
private lemma tangent_penalty {e : ℂ → Space g}
    (he : e =o[𝓝 0] fun t => t) {A η : ℝ} (hA : 0 < A) (hη : 0 < η) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), A * square (e t) < η * Complex.normSq t := by
  have h := ((he.norm_norm.pow (n := 2) (by decide)).const_mul_left (A * g)).bound (half_pos hη)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h, self_mem_nhdsWithin] with t ht hne
  have ht₀ : 0 < ‖t‖ ^ 2 := pow_pos (norm_pos_iff.mpr hne) _
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg ht₀.le] at ht
  calc
    _ ≤ A * (g * ‖e t‖ ^ 2) := mul_le_mul_of_nonneg_left (square_bounds _).2 hA.le
    _ = A * g * ‖e t‖ ^ 2 := (mul_assoc ..).symm
    _ ≤ η / 2 * ‖t‖ ^ 2 := ht
    _ < _ := by rw [Complex.normSq_eq_norm_sq]; exact mul_lt_mul_of_pos_right (half_lt_self hη) ht₀

/-- The cross term in the penalty is the real part of a complex linear functional. -/
private lemma square_add_cross (e h : Space g) :
    square (e + h) = square e + square h + 2 * (∑ i, e i * conj (h i)).re := by
  simp only [square, Pi.add_apply, Complex.normSq_add, Finset.sum_add_distrib,
    Complex.re_sum, Finset.mul_sum]

variable {U : Space g → ℝ} {γ : ℂ → Space g} {F : ℂ → ℂ} {c : ℂ} {R : ℝ}

/-- Excess over the analytic majorant, with a strict perturbation in the disc
variable and a penalty for translating the disc. -/
private def discExcess (U : Space g → ℝ) (γ : ℂ → Space g) (F : ℂ → ℂ) (η A : ℝ)
    (p : ℂ × Space g) : ℝ :=
  U (γ p.1 + p.2) - (F p.1).re + η * Complex.normSq p.1 - A * square p.2

/-- Strict comparison on the boundary persists for small translations and perturbations. -/
private lemma discExcess_boundary (hu : Continuous U)
    (ha : AnalyticOnNhd ℂ γ (closedBall c R)) (hF : AnalyticOnNhd ℂ F (closedBall c R))
    (hb : ∀ z ∈ sphere c R, U (γ z) < (F z).re) :
    ∃ δ > 0, ∀ h ∈ closedBall (0 : Space g) δ, ∀ z ∈ sphere c R,
      discExcess U γ F δ 0 (z, h) < 0 := by
  have hnear : ∀ᶠ q : Space g × ℝ in 𝓝 (0, 0), ∀ z ∈ sphere c R,
      discExcess U γ F q.2 0 (z, q.1) < 0 := by
    refine (isCompact_sphere c R).eventually_forall_of_forall_eventually
      (P := fun (q : Space g × ℝ) z => discExcess U γ F q.2 0 (z, q.1) < 0) ?_
    intro z hz
    have hγ := (ha z (sphere_subset_closedBall hz)).continuousAt
    have hf := (hF z (sphere_subset_closedBall hz)).continuousAt
    have hc : ContinuousAt (fun p : (Space g × ℝ) × ℂ =>
        discExcess U γ F p.1.2 0 (p.2, p.1.1)) ((0, 0), z) := by
      simp only [discExcess, zero_mul, sub_zero]
      exact ((hu.continuousAt.comp (hγ.snd'.add continuousAt_fst.fst)).sub
        (Complex.continuous_re.continuousAt.comp hf.snd')).add
          (continuousAt_fst.snd.mul (Complex.continuous_normSq.continuousAt.comp continuousAt_snd))
    exact hc.eventually (gt_mem_nhds (by simpa [discExcess] using sub_neg.mpr (hb z hz)))
  obtain ⟨δ, hδ, hsub⟩ := nhds_basis_closedBall.mem_iff.mp hnear
  rw [← closedBall_prod_same] at hsub
  refine ⟨δ, hδ, fun h hh => hsub (a := (h, δ)) ⟨hh, ?_⟩⟩
  simp [mem_closedBall, abs_of_pos hδ]

/-- Failure of comparison forces a local maximum inside the product of the disc
and a small closed ball of translations. -/
private lemma discExcess_exists_max (hu : Continuous U) (hR : 0 < R)
    (ha : AnalyticOnNhd ℂ γ (closedBall c R)) (hF : AnalyticOnNhd ℂ F (closedBall c R))
    (hb : ∀ z ∈ sphere c R, U (γ z) < (F z).re) (hc : (F c).re < U (γ c)) :
    ∃ η A : ℝ, 0 < η ∧ 0 < A ∧ ∃ w ∈ closedBall c R, ∃ h : Space g,
      IsLocalMax (discExcess U γ F η A) (w, h) := by
  obtain ⟨δ, hδ, hbd⟩ := discExcess_boundary hu ha hF hb
  let K := closedBall c R ×ˢ closedBall (0 : Space g) δ
  have hk : IsCompact K := (isCompact_closedBall ..).prod (isCompact_closedBall ..)
  have hcont (A : ℝ) : ContinuousOn (discExcess U γ F δ A) K := by
    rintro ⟨w, h⟩ hw
    apply ContinuousAt.continuousWithinAt
    exact (((hu.continuousAt.comp ((ha w hw.1).continuousAt.fst'.add continuousAt_snd)).sub
      (Complex.continuous_re.continuousAt.comp (hF w hw.1).continuousAt.fst')).add
      (continuousAt_const.mul (Complex.continuous_normSq.continuousAt.comp continuousAt_fst))).sub
      (continuousAt_const.mul (continuous_square.continuousAt.comp continuousAt_snd))
  obtain ⟨M, hM⟩ := hk.bddAbove_image (hcont 0)
  let A := (|M| + 1) / δ ^ 2
  have hA : 0 < A := by unfold A; positivity
  have h0 : (c, (0 : Space g)) ∈ K := ⟨mem_closedBall_self hR.le, mem_closedBall_self hδ.le⟩
  obtain ⟨⟨w, h⟩, hw, hm⟩ := hk.exists_isMaxOn ⟨_, h0⟩ (hcont A)
  have hp : 0 < discExcess U γ F δ A (w, h) := by
    refine lt_of_lt_of_le ?_ (hm h0)
    simpa [discExcess, square] using add_pos_of_pos_of_nonneg (sub_pos.mpr hc)
      (mul_nonneg hδ.le (Complex.normSq_nonneg c))
  have hw' : w ∈ ball c R := by
    refine (mem_closedBall.mp hw.1).lt_of_ne fun he => ?_
    have hn := hbd h hw.2 w (mem_sphere.mpr he)
    have hq : 0 ≤ A * square h :=
      mul_nonneg hA.le ((sq_nonneg _).trans (square_bounds h).1)
    simp only [discExcess, zero_mul, sub_zero] at hn hp
    linarith only [hn, hp, hq]
  have hh : h ∈ ball (0 : Space g) δ := by
    refine (mem_closedBall.mp hw.2).lt_of_ne fun he => ?_
    rw [dist_zero_right] at he
    have hq : |M| + 1 ≤ A * square h := by
      have hle := mul_le_mul_of_nonneg_left (square_bounds h).1 hA.le
      rwa [he, show A * δ ^ 2 = |M| + 1 from div_mul_cancel₀ _ (by positivity)] at hle
    have hm' : discExcess U γ F δ 0 (w, h) ≤ M := hM (mem_image_of_mem _ hw)
    simp only [discExcess, zero_mul, sub_zero] at hm' hp
    linarith only [hp, hm', hq, le_abs_self M]
  exact ⟨δ, A, hδ, hA, w, hw.1, h, hm.isLocalMax
    (prod_mem_nhds (closedBall_mem_nhds_of_mem hw') (closedBall_mem_nhds_of_mem hh))⟩

/-- The two cross terms along the tangent lift combine with the majorant to
give the real part of an analytic function. -/
private lemma analyticAt_cross_terms {w : ℂ} {e : ℂ → Space g}
    (hF : AnalyticAt ℂ F w) (he : AnalyticAt ℂ e 0) (h : Space g) (η A : ℝ) :
    AnalyticAt ℂ (fun t => -F (w + t) + ↑(2 * η) * (t * conj w) -
      ↑(2 * A) * (∑ i, e t i * conj (h i))) 0 := by
  have hf : AnalyticAt ℂ (fun t => F (w + t)) 0 :=
    hF.comp_of_eq (show AnalyticAt ℂ (fun t => w + t) 0 by fun_prop) (add_zero w)
  have hs : AnalyticAt ℂ (fun t => ∑ i, e t i * conj (h i)) 0 := by
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    have hi : AnalyticAt ℂ (fun t => e t i) 0 :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) i).analyticAt _).comp he
    exact hi.mul analyticAt_const
  exact (hf.neg.add (analyticAt_const.mul (analyticAt_id.mul analyticAt_const))).sub
    (analyticAt_const.mul hs)

/-- At an interior maximum compensate for the curvature of the disc by translating it
by the error of its tangent approximation. The strict perturbation dominates the cost. -/
private lemma discExcess_no_max
    (hl : ∀ y d : Space g, Subharmonic (fun t : ℂ => U (y + t • d)) univ)
    {w : ℂ} (ha : AnalyticAt ℂ γ w) (hF : AnalyticAt ℂ F w)
    {η A : ℝ} (hη : 0 < η) (hA : 0 < A) {h : Space g}
    (hm : IsLocalMax (discExcess U γ F η A) (w, h)) : False := by
  let d := deriv γ w
  let e := fun t : ℂ => -(γ (w + t) - γ w - t • d)
  have he0 : e 0 = 0 := by simp [e]
  have he : e =o[𝓝 0] fun t => t :=
    (hasDerivAt_iff_isLittleO_nhds_zero.mp ha.differentiableAt.hasDerivAt).neg_left
  have he' : AnalyticAt ℂ e 0 := by
    have hg : AnalyticAt ℂ (fun t => γ (w + t)) 0 :=
      ha.comp_of_eq (show AnalyticAt ℂ (fun t => w + t) 0 by fun_prop) (add_zero w)
    exact ((hg.sub analyticAt_const).sub (analyticAt_id.smul analyticAt_const)).neg
  have hpath : Tendsto (fun t => (w + t, e t + h)) (𝓝 0) (𝓝 (w, h)) := by
    have hp : ContinuousAt (fun t => (w + t, e t + h)) 0 :=
      (continuousAt_const.add continuousAt_id).prodMk (he'.continuousAt.add continuousAt_const)
    simpa only [he0, zero_add, add_zero] using hp.tendsto
  apply no_strict_max (hl (γ w + h) d) (analyticAt_cross_terms hF he' h η A)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hpath.eventually hm),
    tangent_penalty he hA hη] with t ht hlt
  have heq : γ (w + t) + (e t + h) = γ w + h + t • d := by unfold e; abel
  have hsq : Complex.normSq (w + t) =
      Complex.normSq t + Complex.normSq w + 2 * (t * conj w).re := by
    rw [add_comm w t, Complex.normSq_add]
  simp only [discExcess, heq, hsq, square_add_cross (e t) h] at ht
  simp only [he0, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_smul, add_zero,
    Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.re_ofReal_mul, mul_zero, sub_zero]
  linarith only [ht, hlt]

/-- Theorem 22.3, addendum Proposition 41, Step 6. After recentering the correction
in Lie coordinates, the continuous potential restricts to a subharmonic function
along every analytic disc. -/
theorem Potential.subharmonic_disc (hv : Potential B ε v) (hc : Continuous v)
    (x : Space g) {γ : ℂ → Space g} {s : Set ℂ} (ha : AnalyticOnNhd ℂ γ s) :
    Subharmonic (fun z => v (x + γ z) + ε * square (γ z)) s := by
  let U := fun y => v (x + y) + ε * square y
  have hu : Continuous U := by unfold U square; fun_prop
  refine Subharmonic.of_compare (hu.comp_continuousOn ha.continuousOn) ?_
  intro c R hR hs F hF hb
  by_contra! h
  have hd : AnalyticOnNhd ℂ γ (closedBall c R) := fun z hz => ha z (hs hz)
  obtain ⟨η, A, hη, hA, w, hw, t, hm⟩ := discExcess_exists_max hu hR hd hF hb h
  exact discExcess_no_max (U := U) (hv.subharmonic_affine hc x) (hd w hw) (hF w hw) hη hA hm

end

/-! ### Product Poisson inequality (addendum Proposition 41, Steps 4 and 6) -/

section

open Metric OAI.Analysis.Harmonic

/-- Addendum Proposition 41, Step 4. At points in the half disc the Poisson kernel
is at least one third of the uniform density. -/
private lemma one_third_le_poissonKernel {r : ℝ} (hr : 0 < r) {z u : ℂ}
    (hz : ‖z‖ ≤ r / 2) (hu : u ∈ sphere 0 r) : 1 / 3 ≤ poissonKernel 0 z u := by
  have hz' : z ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr (hz.trans_lt (half_lt_self hr))
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  refine le_trans ?_ (le_re_herglotzRieszKernel hu hz')
  rw [sub_zero, le_div_iff₀ (by positivity)]
  linarith

/-- The one-variable loss estimate in addendum Proposition 41, Step 4. Multiplication
by the negative loss reverses the lower bound for the Poisson kernel. -/
private lemma circleAverage_loss_le {r : ℝ} (hr : 0 < r) {f : ℂ → ℝ}
    (hn : ∀ u ∈ sphere 0 r, 0 ≤ f u) (hs : Subharmonic (fun u => -f u) (closedBall 0 r))
    {z : ℂ} (hz : ‖z‖ ≤ r / 2) : Real.circleAverage f 0 r ≤ 3 * f z := by
  have hz' : z ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr (hz.trans_lt (half_lt_self hr))
  have hc := hs.continuousOn.mono sphere_subset_closedBall
  have hp := hs.le_poisson hr z (ball_subset_closedBall hz')
  rw [poisson.of_ball hz'] at hp
  have h : -f z ≤ Real.circleAverage (fun u => -(1 / 3 : ℝ) * f u) 0 r := by
    refine hp.trans (Real.circleAverage_mono (poisson.cInt hc hz') ?_ ?_)
    · have hf : ContinuousOn f (sphere 0 r) := continuousOn_neg_iff.mp hc
      exact (continuousOn_const.mul hf).circleIntegrable hr.le
    · rw [abs_of_pos hr]
      intro u hu
      change poissonKernel 0 z u * -f u ≤ _
      rw [mul_neg, neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right (one_third_le_poissonKernel hr hz hu) (hn u hu)
  rw [circleAverage_mul] at h
  linarith only [h]

/-- For the iteration in addendum Proposition 41, Step 6, replace the coordinates in
`s` by boundary points and keep the others at `w`. -/
private def partialTorus (r : ℝ) (w : Space g) (s : Finset (Fin g)) (θ : Fin g → ℝ) :
    Space g := fun j => if j ∈ s then circleMap 0 r (θ j) else w j

/-- All intermediate points in Step 6 of addendum Proposition 41 stay in the closed
polydisc, so the loss can be evaluated using only its local hypotheses. -/
private lemma partialTorus_mem {r : ℝ} (hr : 0 < r) {w : Space g} (hw : ‖w‖ ≤ r / 2)
    (s : Finset (Fin g)) (θ : Fin g → ℝ) : partialTorus r w s θ ∈ closedBall 0 r := by
  rw [closedBall_pi _ hr.le, mem_univ_pi]
  intro j
  by_cases hj : j ∈ s
  · rw [partialTorus, ite_eq_left hj, Pi.zero_apply]
    exact circleMap_mem_closedBall 0 hr.le (θ j)
  · rw [partialTorus, ite_eq_right hj, Pi.zero_apply, mem_closedBall_zero_iff]
    exact (norm_le_pi_norm w j).trans (hw.trans (half_lt_self hr).le)

/-- Each coordinate in the iteration of addendum Proposition 41, Step 6, is constant
or varies continuously around a circle. -/
private lemma continuous_partialTorus (r : ℝ) (w : Space g) (s : Finset (Fin g)) :
    Continuous (partialTorus r w s) := by
  refine continuous_pi fun j => ?_
  by_cases hj : j ∈ s
  · simp only [partialTorus, ite_eq_left hj]
    exact (continuous_circleMap 0 r).comp (continuous_apply j)
  · simp only [partialTorus, ite_eq_right hj]
    exact continuous_const

/-- In the iteration of addendum Proposition 41, Step 6, shifting the phase of a newly
inserted coordinate traces its circle with the other coordinates fixed. -/
private lemma partialTorus_insert (r : ℝ) (w : Space g) (s : Finset (Fin g)) (i : Fin g)
    (θ : Fin g → ℝ) (t : ℝ) :
    partialTorus r w (insert i s) (Pi.single i t + θ) =
      Function.update (partialTorus r w s θ) i (circleMap 0 r (t + θ i)) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [partialTorus]
  · simp [partialTorus, hj]

/-- The change of domain in addendum Proposition 41, Step 4, gives translation
invariance of the angular integral for any subset of boundary coordinates. -/
private lemma integral_partialTorus_add (L : Space g → ℝ) (r : ℝ) (w : Space g)
    (s : Finset (Fin g)) (b : Fin g → ℝ) :
    (∫ θ in Icc (0 : Fin g → ℝ) (fun _ => 2 * Real.pi), L (partialTorus r w s (b + θ))) =
      ∫ θ in Icc (0 : Fin g → ℝ) (fun _ => 2 * Real.pi), L (partialTorus r w s θ) := by
  let F := fun ζ : Space g => L fun j => if j ∈ s then (r : ℂ) * ζ j else w j
  unfold partialTorus
  simpa [F, circleMap, unitTorus, torusMap] using integral_unitTorus_add F b

/-- Addendum Proposition 41, Step 6. Inserting one coordinate costs at most a factor
of three after averaging over its phase, even with other coordinates on the boundary. -/
private lemma partialTorus_phase_le {r : ℝ} (hr : 0 < r) {w : Space g} (hw : ‖w‖ ≤ r / 2)
    {L : Space g → ℝ} (hn : ∀ y ∈ closedBall 0 r, 0 ≤ L y)
    (hs : ∀ y ∈ closedBall 0 r, ∀ i : Fin g,
      Subharmonic (fun u => -L (Function.update y i u)) (closedBall 0 r))
    {s : Finset (Fin g)} {i : Fin g} (hi : i ∉ s) (θ : Fin g → ℝ) :
    (2 * Real.pi)⁻¹ * (∫ t in Icc 0 (2 * Real.pi),
      L (partialTorus r w (insert i s) (Pi.single i t + θ))) ≤ 3 * L (partialTorus r w s θ) := by
  let y := partialTorus r w s θ
  have hy : y ∈ closedBall 0 r := partialTorus_mem hr hw s θ
  have hi' : ‖y i‖ ≤ r / 2 := by
    simpa only [y, partialTorus, ite_eq_right hi] using (norm_le_pi_norm w i).trans hw
  have hn' : ∀ u ∈ sphere 0 r, 0 ≤ L (Function.update y i u) := by
    intro u hu
    apply hn
    rw [closedBall_pi _ hr.le] at hy ⊢
    exact (update_mem_pi_iff_of_mem hy).mpr fun _ => sphere_subset_closedBall hu
  have h := circleAverage_loss_le hr (f := fun u => L (Function.update y i u)) hn' (hs y hy i) hi'
  rw [Real.circleAverage_eq_integral_add (θ i), intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ← integral_Icc_eq_integral_Ioc, smul_eq_mul, Function.update_eq_self] at h
  simpa only [partialTorus_insert] using h

/-- As in addendum Proposition 41, Step 4, Fubini removes the extra uniform phase
from a translation-invariant integral. -/
private lemma integral_le_of_phase_average {S : Set (Fin g → ℝ)} (hS : IsCompact S)
    {F G : (Fin g → ℝ) → ℝ} (hF : Continuous F) (hG : Continuous G) (i : Fin g)
    (hinv : ∀ b, (∫ θ in S, F (b + θ)) = ∫ θ in S, F θ)
    (hle : ∀ θ, (2 * Real.pi)⁻¹ * (∫ t in Icc 0 (2 * Real.pi), F (Pi.single i t + θ)) ≤ G θ) :
    (∫ θ in S, F θ) ≤ ∫ θ in S, G θ := by
  let H := fun (θ : Fin g → ℝ) (t : ℝ) => F (Pi.single i t + θ)
  have hsingle : Continuous (fun t : ℝ => (Pi.single i t : Fin g → ℝ)) :=
    continuous_const.update i continuous_id
  have hH : Continuous (Function.uncurry H) :=
    hF.comp ((hsingle.comp continuous_snd).add continuous_fst)
  have hi : Integrable (Function.uncurry H)
      ((volume.restrict S).prod (volume.restrict (Icc 0 (2 * Real.pi)))) := by
    rw [Measure.prod_restrict]
    exact hH.continuousOn.integrableOn_compact (hS.prod isCompact_Icc)
  calc
    _ = (2 * Real.pi)⁻¹ * (∫ t in Icc 0 (2 * Real.pi), ∫ θ in S, H θ t) := by
      simp only [H, hinv, setIntegral_const, Real.volume_real_Icc_of_le Real.two_pi_pos.le,
        sub_zero, smul_eq_mul, inv_mul_cancel_left₀ Real.two_pi_pos.ne']
    _ ≤ _ := by
      rw [← integral_integral_swap hi, ← integral_const_mul]
      exact integral_mono (hi.integral_prod_left.const_mul _)
        (hG.continuousOn.integrableOn_compact hS) hle

/-- Theorem 22.3, addendum Proposition 41, Steps 4 and 6. Product Poisson bounds the
boundary mean of a nonnegative loss by its value anywhere in the half polydisc
times three per coordinate. All hypotheses are local to the closed polydisc. -/
theorem average_loss_le {K : ℝ} {L : Space g → ℝ}
    (hc : ContinuousOn L (closedBall 0 (Real.exp (-K))))
    (hn : ∀ y ∈ closedBall 0 (Real.exp (-K)), 0 ≤ L y)
    (hs : ∀ y ∈ closedBall 0 (Real.exp (-K)), ∀ i : Fin g,
      Subharmonic (fun u => -L (Function.update y i u)) (closedBall 0 (Real.exp (-K))))
    {w : Space g} (hw : ‖w‖ ≤ Real.exp (-K) / 2) :
    average K L ≤ (3 : ℝ) ^ g * L w := by
  let r := Real.exp (-K)
  have hr : 0 < r := Real.exp_pos _
  let Θ := Icc (0 : Fin g → ℝ) (fun _ => 2 * Real.pi)
  let F := fun (s : Finset (Fin g)) θ => L (partialTorus r w s θ)
  have hF (s) : Continuous (F s) :=
    hc.comp_continuous (continuous_partialTorus r w s) (partialTorus_mem hr hw s)
  have step (s : Finset (Fin g)) (i : Fin g) (hi : i ∉ s) :
      (∫ θ in Θ, F (insert i s) θ) ≤ 3 * ∫ θ in Θ, F s θ := by
    rw [← integral_const_mul]
    exact integral_le_of_phase_average (S := Θ) isCompact_Icc (hF _)
      (continuous_const.mul (hF s)) i (integral_partialTorus_add L r w _)
      (partialTorus_phase_le hr hw hn hs hi)
  have bound (s : Finset (Fin g)) :
      ((2 * Real.pi) ^ g)⁻¹ * (∫ θ in Θ, F s θ) ≤ 3 ^ s.card * L w := by
    induction s using Finset.induction_on with
    | empty =>
      have he : partialTorus r w ∅ = fun _ => w := by
        funext θ j
        simp [partialTorus]
      have vol : volume.real Θ = (2 * Real.pi) ^ g := by
        simp only [measureReal_def, Θ, Pi.zero_def,
          Real.volume_Icc_pi_toReal fun _ => Real.two_pi_pos.le, sub_zero, Fin.prod_const]
      simp [F, he, vol, smul_eq_mul]
    | @insert i s hi ih =>
      refine (mul_le_mul_of_nonneg_left (step s i hi) (by positivity)).trans ?_
      rw [mul_left_comm, Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (by norm_num)
  have hfull : partialTorus r w Finset.univ = torusMap 0 (fun _ => r) := by
    funext θ j
    simp [partialTorus, torusMap, circleMap]
  simpa only [average, F, hfull, Finset.card_univ, Fintype.card_fin] using bound Finset.univ

end

/-! ### Comparison in a translated chart (addendum Proposition 41, Step 6) -/

section

open Metric

/-- Theorem 22.3, addendum Proposition 41, Step 6. Differentiability of the local
inverse at zero bounds the size of a preimage of each small displacement. -/
private lemma exists_preimage_norm_le {κ : Space g → Space g} (hκ : AnalyticAt ℂ κ 0)
    (hz : κ 0 = 0) (hinv : Function.Bijective (fderiv ℂ κ 0)) :
    ∃ C > (0 : ℝ), ∀ᶠ d in 𝓝 (0 : Space g), ∃ w, κ w = d ∧ ‖w‖ ≤ C * ‖d‖ := by
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℂ κ 0)
    (LinearMap.ker_eq_bot.mpr hinv.1) (LinearMap.range_eq_top.mpr hinv.2)
  have hd : HasStrictFDerivAt κ (e : Space g →L[ℂ] Space g) 0 := by
    rw [show (e : Space g →L[ℂ] Space g) = fderiv ℂ κ 0 from
      ContinuousLinearEquiv.coe_ofBijective ..]
    exact hκ.hasStrictFDerivAt
  obtain ⟨C, hC, hbound⟩ := Asymptotics.isBigO_iff'.mp
    hd.to_localInverse.hasFDerivAt.isBigO_sub
  have hright := hd.eventually_right_inverse
  have hzero := hd.localInverse_apply_image
  rw [hz] at hbound hright hzero
  refine ⟨C, hC, ?_⟩
  filter_upwards [hright, hbound] with d hd' hle
  exact ⟨_, hd', by simpa only [hzero, sub_zero] using hle⟩

/-- Theorem 22.3, addendum Proposition 41, Step 6. Shrink the chart so its squared
norm is at most one. A fixed further shrinkage on the target puts the inverse
image in the half polydisc at every sufficiently small scale. -/
private lemma exists_chart_scale {κ : Space g → Space g} (hκ : AnalyticAt ℂ κ 0)
    (hz : κ 0 = 0) (hinv : Function.Bijective (fderiv ℂ κ 0)) :
    ∃ c ≥ (0 : ℝ), ∀ᶠ K in atTop,
      AnalyticOnNhd ℂ κ (closedBall 0 (Real.exp (-K))) ∧
      (∀ y ∈ closedBall 0 (Real.exp (-K)), square (κ y) ≤ 1) ∧
      ∀ d, ‖d‖ ≤ Real.exp (-K - c) → ∃ w, κ w = d ∧ ‖w‖ ≤ Real.exp (-K) / 2 := by
  obtain ⟨C, hC, hi⟩ := exists_preimage_norm_le hκ hz hinv
  have hq : ∀ᶠ y in 𝓝 (0 : Space g), square (κ y) < 1 :=
    (continuous_square.continuousAt.comp hκ.continuousAt).eventually
      (gt_mem_nhds (by simp [hz, square]))
  have hc : C * Real.exp (-(2 * C)) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [Real.add_one_le_exp (2 * C)]
  refine ⟨2 * C, by positivity, ?_⟩
  have hnear := hκ.eventually_analyticAt.and (hq.and hi)
  filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually
    (eventually_closedBall_subset hnear)] with K hK
  refine ⟨fun y hy => (hK hy).1, fun y hy => (hK hy).2.1.le, ?_⟩
  intro d hd
  have hd' : d ∈ closedBall 0 (Real.exp (-K)) :=
    mem_closedBall_zero_iff.mpr (hd.trans (Real.exp_le_exp.mpr (sub_le_self _ (by positivity))))
  obtain ⟨w, hw, hle⟩ := (hK hd').2.2
  refine ⟨w, hw, hle.trans ?_⟩
  calc
    _ ≤ C * Real.exp (-K - 2 * C) := mul_le_mul_of_nonneg_left hd hC.le
    _ = Real.exp (-K) * (C * Real.exp (-(2 * C))) := by
      rw [sub_eq_add_neg, Real.exp_add, mul_left_comm]
    _ ≤ Real.exp (-K) * (1 / 2) := mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
    _ = _ := by ring

private lemma continuous_angles (T : ℝ) :
    Continuous (torusMap (0 : Space g) (fun _ => Real.exp (-T))) := by
  unfold torusMap
  fun_prop

private lemma norm_angles_le (T : ℝ) (θ : Fin g → ℝ) :
    ‖torusMap 0 (fun _ => Real.exp (-T)) θ‖ ≤ Real.exp (-T) := by
  apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
  intro i
  simp [torusMap, Complex.norm_exp]

/-- In addendum Proposition 41, Step 6, comparison of losses on the closed
polydisc passes to their means on its distinguished boundary. -/
private lemma average_mono_on_closedBall {K : ℝ} {f l : Space g → ℝ}
    (hf : ContinuousOn f (closedBall 0 (Real.exp (-K))))
    (hl : ContinuousOn l (closedBall 0 (Real.exp (-K))))
    (h : ∀ y ∈ closedBall 0 (Real.exp (-K)), f y ≤ l y) :
    average K f ≤ average K l := by
  have ht (θ : Fin g → ℝ) : torusMap 0 (fun _ => Real.exp (-K)) θ ∈
      closedBall (0 : Space g) (Real.exp (-K)) :=
    mem_closedBall_zero_iff.mpr (norm_angles_le K θ)
  unfold average
  refine mul_le_mul_of_nonneg_left (integral_mono ?_ ?_ (fun θ => h _ (ht θ))) (by positivity)
  · exact (hf.comp_continuous (continuous_angles K) ht).integrableOn_Icc
  · exact (hl.comp_continuous (continuous_angles K) ht).integrableOn_Icc

/-- The coordinate discs used for product Poisson in addendum Proposition 41,
Step 6 stay in the chart and give analytic discs in Lie coordinates. -/
private lemma analyticOnNhd_chart_update {r : ℝ} (hr : 0 ≤ r) {κ : Space g → Space g}
    (hκ : AnalyticOnNhd ℂ κ (closedBall 0 r)) {y : Space g} (hy : y ∈ closedBall 0 r)
    (i : Fin g) : AnalyticOnNhd ℂ (fun u => κ (Function.update y i u)) (closedBall 0 r) := by
  refine hκ.comp (f := fun u => Function.update y i u) ?_ ?_
  · intro z _
    refine AnalyticAt.pi (f := fun j u => Function.update y i u j) ?_
    intro j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self]
      exact analyticAt_id
    · simp only [Function.update_of_ne hj]
      exact analyticAt_const
  · intro z hz
    rw [closedBall_pi _ hr] at hy ⊢
    exact (update_mem_pi_iff_of_mem hy).mpr fun _ => hz

/-- Theorem 22.3, addendum Proposition 41, Step 6 for continuous potentials.
The correction in Lie coordinates costs at most ε on the small polydisc. -/
private lemma chart_estimate_of_continuous {K : ℝ} {κ : Space g → Space g}
    (hκ : AnalyticOnNhd ℂ κ (closedBall 0 (Real.exp (-K))))
    (hq : ∀ y ∈ closedBall 0 (Real.exp (-K)), square (κ y) ≤ 1)
    (hε : 0 ≤ ε) (hv : Potential B ε v) (hc : Continuous v) {h : ℝ} (hh : ∀ y, v y ≤ h)
    (x : Space g) {w : Space g} (hw : ‖w‖ ≤ Real.exp (-K) / 2) :
    average K (fun y => h - v (x + κ y)) ≤ (3 : ℝ) ^ g * (h - v (x + κ w) + ε) := by
  let L := fun y => h + ε - (v (x + κ y) + ε * square (κ y))
  have hvκ : ContinuousOn (fun y => v (x + κ y)) (closedBall 0 (Real.exp (-K))) :=
    hc.comp_continuousOn (continuousOn_const.add hκ.continuousOn)
  have hL : ContinuousOn L (closedBall 0 (Real.exp (-K))) :=
    continuousOn_const.sub (hvκ.add (continuousOn_const.mul
      (continuous_square.comp_continuousOn hκ.continuousOn)))
  have hle : ∀ y ∈ closedBall 0 (Real.exp (-K)), h - v (x + κ y) ≤ L y := by
    intro y hy
    unfold L
    linarith only [mul_le_mul_of_nonneg_left (hq y hy) hε]
  have hn : ∀ y ∈ closedBall 0 (Real.exp (-K)), 0 ≤ L y :=
    fun y hy => (sub_nonneg.mpr (hh _)).trans (hle y hy)
  refine (average_mono_on_closedBall (continuousOn_const.sub hvκ) hL hle).trans
    ((average_loss_le hL hn ?_ hw).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  · intro y hy i
    have ha := analyticOnNhd_chart_update (Real.exp_pos _).le hκ hy i
    refine ((hv.subharmonic_disc hc x ha).add_const (-(h + ε))).congr ?_
    intro u _
    dsimp only [L]
    rw [neg_sub, sub_eq_add_neg]
  · have hq₀ := (sq_nonneg _).trans (square_bounds (κ w)).1
    unfold L
    linarith only [mul_nonneg hε hq₀]

end

/-- Theorem 22.3, addendum Proposition 41, Step 6 for one centre. The local inverse
puts the displacement in the half polydisc. Apply product Poisson to the loss
corrected in Lie coordinates along analytic discs, then pass to the angular
limit of the continuous regularizations. -/
theorem chart_estimate (hg : 0 < g) (κ : Space g → Space g) (hκ : AnalyticAt ℂ κ 0)
    (hz : κ 0 = 0) (hinv : Function.Bijective (fderiv ℂ κ 0)) :
    ∃ P c K₂ : ℝ, 0 < P ∧ 0 ≤ c ∧ 0 < K₂ ∧ ∀ K ≥ K₂,
      ∀ {B : Basis g} {ε : ℝ} {v : Space g → ℝ}, 0 ≤ ε → Potential B ε v →
      ∀ h : ℝ, (∀ y, v y ≤ h) → ∀ x d : Space g, ‖d‖ ≤ Real.exp (-K - c) →
        average K (fun Δ => h - v (x + κ Δ)) ≤ P * (h - v (x + d) + ε) := by
  have _ := hg
  obtain ⟨c, hc, hscale⟩ := exists_chart_scale hκ hz hinv
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.1 hscale
  refine ⟨3 ^ g, c, max K₂ 1, by positivity, hc, by positivity, ?_⟩
  intro K hK B ε v hε hv h hh x d hd
  obtain ⟨ha, hq, hi⟩ := hK₂ K ((le_max_left ..).trans hK)
  obtain ⟨w, hw, hnorm⟩ := hi d hd
  have hlim := hv.tendsto_average_regularize K h (fun y => x + κ y) (by
    apply continuousOn_const.add
    exact (ha.continuousOn.comp_continuous (continuous_angles K)
      fun θ => mem_closedBall_zero_iff.mpr (norm_angles_le K θ)).continuousOn)
  refine le_of_tendsto' hlim fun n => ?_
  have hmean := chart_estimate_of_continuous ha hq hε (hv.regularize_potential n)
    (hv.continuous_regularize n) (regularize_le hh n) x hnorm
  rw [hw] at hmean
  exact hmean.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (sub_le_sub_left (hv.le_regularize n _) h) ε) (by positivity))

private lemma exists_near_period (B : Basis g) (x : Space g) :
    ∃ n, ‖x - period B n‖ ≤ ‖B.toContinuousLinearMap‖ := by
  let n := fun i => ⌊B.symm x i⌋
  refine ⟨n, ?_⟩
  have he : x - period B n = B (B.symm x - fun i => (n i : ℝ)) := by
    rw [map_sub, B.apply_symm_apply]
    rfl
  rw [he]
  refine B.toContinuousLinearMap.unit_le_opNorm _ ((pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_)
  intro i
  change ‖Int.fract (B.symm x i)‖ ≤ 1
  rw [Real.norm_eq_abs, Int.abs_fract]
  exact (Int.fract_lt_one _).le

/-- Dilation divides the periods by the scale and multiplies the curvature cost
by its square. -/
private lemma Potential.dilate (hv : Potential B ε v) {r : ℝ} (hr : 0 < r) :
    ∃ B' : Basis g, Potential B' (ε * r ^ 2) (fun z => v (r • z)) := by
  let e : Space g ≃L[ℝ] Space g :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 r⁻¹ (inv_ne_zero hr.ne'))
  refine ⟨B.trans e, ?_, ?_, ?_⟩
  · intro n x
    change v (r • (x + r⁻¹ • period B n)) = v (r • x)
    rw [smul_add, smul_inv_smul₀ hr.ne', hv.periodic n]
  · obtain ⟨M, hM⟩ := hv.bounded
    exact ⟨M, fun x => hM (r • x)⟩
  · have he : (fun z => v (r • z) + ε * r ^ 2 * square z) =
        (fun z => v z + ε * square z) ∘ (fun z => r • z) := by
      funext z
      simp only [Function.comp_apply, square_smul, Real.norm_eq_abs, sq_abs, mul_assoc]
    rw [he]
    refine ⟨hv.psh.1.comp (continuous_const_smul r).continuousOn (mapsTo_univ _ _), ?_⟩
    intro x _ d
    simp only [Function.comp_apply, smul_add, smul_comm r (_ : ℂ)]
    exact hv.psh.2 (r • x) (mem_univ _) (r • d)

private lemma average_dilate (S K : ℝ) (f : Space g → ℝ) :
    average K (fun z => f (Real.exp (S + K) • z)) = average (-S) f := by
  have he : Real.exp (S + K) * Real.exp (-K) = Real.exp S := by
    rw [← Real.exp_add, add_neg_cancel_right]
  have hθ (θ : Fin g → ℝ) : Real.exp (S + K) • torusMap 0 (fun _ => Real.exp (-K)) θ =
      torusMap 0 (fun _ => Real.exp S) θ := by
    funext i
    simp only [Pi.smul_apply, torusMap, Pi.zero_apply, zero_add, Complex.real_smul,
      ← mul_assoc, ← Complex.ofReal_mul, he]
  simp only [average, neg_neg, hθ]

/-- Theorem 22.3, addendum Proposition 41, Step 4. Dilate the identity chart
until the comparison covers a fundamental domain, then take the supremum
over all comparison points. -/
theorem large_radius_estimate (hg : 0 < g) (B : Basis g) :
    ∃ S D : ℝ, 0 < S ∧ 0 < D ∧ ∀ {δ : ℝ} {w : Space g → ℝ}, 0 ≤ δ → Potential B δ w →
      ∀ a : Space g, average (-S) (fun z => (⨆ y, w y) - w (a + z)) ≤ D * δ := by
  -- The identity chart gives constants uniform in the rescaled period basis.
  obtain ⟨P, c, K₂, hP, hc, hK₂, hchart⟩ := chart_estimate hg id analyticAt_id rfl
    (by rw [fderiv_id]; exact Function.bijective_id)
  let S := ‖B.toContinuousLinearMap‖ + c + 1
  let r := Real.exp (S + K₂)
  have hr : 0 < r := Real.exp_pos _
  have hR : ‖B.toContinuousLinearMap‖ ≤ r * Real.exp (-K₂ - c) := by
    unfold r
    rw [← Real.exp_add]
    refine le_trans ?_ (Real.add_one_le_exp _)
    unfold S
    linarith
  refine ⟨S, P * r ^ 2, by unfold S; positivity, by positivity, ?_⟩
  intro δ w hδ hw a
  obtain ⟨B', hv⟩ := hw.dilate hr
  let h := ⨆ y, w y
  let A := average (-S) (fun z => h - w (a + z))
  have hmean : average K₂ (fun z => h - w (a + r • z)) = A :=
    average_dilate S K₂ (fun z => h - w (a + z))
  have H := hchart K₂ le_rfl (by positivity : 0 ≤ δ * r ^ 2) hv h
    (fun z => hw.le_sup (r • z)) (r⁻¹ • a)
  simp only [id_eq, smul_add, smul_inv_smul₀ hr.ne', hmean] at H
  -- Compare with every value of w modulo periods, then take the supremum.
  have hsup : h ≤ h + δ * r ^ 2 - A / P := by
    apply ciSup_le
    intro y
    obtain ⟨n, hn⟩ := exists_near_period B (y - a)
    have hd : ‖r⁻¹ • (y - a - period B n)‖ ≤ Real.exp (-K₂ - c) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr]
      exact hn.trans hR
    have hy := H _ hd
    rw [smul_inv_smul₀ hr.ne', ← add_sub_assoc, add_sub_cancel, (hw.periodic n).sub_eq] at hy
    rw [le_sub_comm, div_le_iff₀' hP, add_sub_right_comm]
    exact hy
  have hA : A / P ≤ δ * r ^ 2 := by linarith only [hsup]
  exact ((div_le_iff₀' hP).mp hA).trans_eq (by ring)

private lemma extrapolate {J : ℝ → ℝ} (hj : ConcaveOn ℝ univ J)
    {S T d q : ℝ} (hS : 0 < S) (hT : 0 ≤ T) (hd : J (-S) ≤ d) (hq : -q ≤ J (-S - 1)) :
    J T ≤ d + (d + q) * (T + S) := by
  have hst : -S < T := by linarith
  have hs := hj.slope_anti_adjacent (mem_univ (-S - 1)) (mem_univ T) (by linarith) hst
  rw [show -S - (-S - 1) = 1 by ring, div_one, div_le_iff₀ (sub_pos.mpr hst),
    sub_neg_eq_add] at hs
  exact (sub_le_iff_le_add'.mp hs).trans
    (add_le_add hd (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))

/-- Theorem 22.3, addendum Proposition 41, Step 4, (eq:radial). Extrapolate
the unit secant in logarithmic coordinates to every radius at most one. -/
theorem radial_estimate (hg : 0 < g) (B : Basis g) :
    ∃ R : ℝ, 0 < R ∧ ∀ {δ : ℝ} {w : Space g → ℝ}, 0 ≤ δ → Potential B δ w →
      ∀ a : Space g, ∀ T : ℝ, 0 ≤ T →
        average T (fun z => (⨆ y, w y) - w (a + z)) ≤ R * δ * (1 + T) := by
  obtain ⟨S, D, hS, hD, hlarge⟩ := large_radius_estimate hg B
  let Q := (g : ℝ) * Real.exp (-(-S - 1)) ^ 2
  have hQ : 0 ≤ Q := by unfold Q; positivity
  refine ⟨D + g + (D + Q) * (1 + S), by positivity, ?_⟩
  intro δ w hδ hw a T hT
  have hd : correctedDeficit w δ a (-S) ≤ D * δ :=
    (sub_le_self _ (by positivity)).trans (hlarge hδ hw a)
  have hq : -(Q * δ) ≤ correctedDeficit w δ a (-S - 1) := by
    have hnonneg : 0 ≤ average (-S - 1) (fun z => (⨆ y, w y) - w (a + z)) :=
      mul_nonneg (by positivity) (integral_nonneg fun _ => sub_nonneg.mpr (hw.le_sup _))
    unfold correctedDeficit Q
    linarith only [hnonneg]
  have hsec := extrapolate (concave_correctedDeficit hg hδ hw a) hS hT hd hq
  have he : Real.exp (-T) ^ 2 ≤ 1 :=
    pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
  unfold correctedDeficit at hsec
  calc
    _ ≤ D * δ + (D * δ + Q * δ) * (T + S) + δ * g * Real.exp (-T) ^ 2 :=
      sub_le_iff_le_add.mp hsec
    _ ≤ D * δ + (D * δ + Q * δ) * ((1 + T) * (1 + S)) + δ * g * 1 := by
      have : T + S ≤ (1 + T) * (1 + S) := by nlinarith
      gcongr
    _ ≤ _ := by
      linarith only [show 0 ≤ (D + g) * δ * T by positivity]

private lemma exists_le_angular_mean (hv : Potential B ε v) (a : Space g) (T : ℝ) :
    ∃ z : Space g, ‖z‖ ≤ Real.exp (-T) ∧
      (⨆ y, v y) - v (a + z) ≤ average T (fun z => (⨆ y, v y) - v (a + z)) := by
  have hi := hv.integrableOn ((continuous_const (y := a)).add (continuous_angles T))
    0 (fun _ => 2 * Real.pi)
  have vol : (volume (Icc (0 : Fin g → ℝ) (fun _ => 2 * Real.pi))).toReal =
      (2 * Real.pi) ^ g := by
    simp only [Pi.zero_def, Real.volume_Icc_pi_toReal fun _ => Real.two_pi_pos.le,
      sub_zero, Fin.prod_const]
  obtain ⟨θ, _, hθ⟩ := exists_le_setAverage (by
    intro h
    rw [h, ENNReal.toReal_zero] at vol
    exact (by positivity : 0 < (2 * Real.pi) ^ g).ne vol)
    measure_Icc_lt_top.ne ((integrableOn_const (C := ⨆ y, v y) measure_Icc_lt_top.ne).sub hi)
  refine ⟨_, norm_angles_le T θ, ?_⟩
  simpa only [setAverage_eq, measureReal_def, vol, smul_eq_mul, average, Pi.sub_apply,
    Pi.add_apply] using hθ

private lemma Periodic.integral_add (hv : Periodic B v) (z : Space g) :
    (∫ t in Icc (0 : Fin (2 * g) → ℝ) (fun _ => 1), v (B t + z)) =
      ∫ t in Icc (0 : Fin (2 * g) → ℝ) (fun _ => 1), v (B t) := by
  let Q := Set.pi univ (fun _ : Fin (2 * g) => Ico (0 : ℝ) 1)
  have hQ : Q =ᵐ[volume] Icc (0 : Fin (2 * g) → ℝ) (fun _ => 1) :=
    Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : Fin (2 * g) => (volume : Measure ℝ))
      (f := 0) (g := fun _ => 1)
  have hfund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin (2 * g))) volume
  rw [ZSpan.fundamentalDomain_pi_basisFun] at hfund
  have hshift := (measurePreserving_add_left volume (B.symm z)).setIntegral_image_emb
    (measurableEmbedding_addLeft _) (fun t => v (B t)) Q
  simp only [map_add, B.apply_symm_apply, add_comm z] at hshift
  rw [← setIntegral_congr_set hQ, ← setIntegral_congr_set hQ, ← hshift]
  let L := Submodule.span ℤ (range (Pi.basisFun ℝ (Fin (2 * g))))
  have : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
  refine (hfund.vadd_of_comm (B.symm z)).setIntegral_eq hfund (f := fun t => v (B t)) ?_
  intro x t
  have hx (i : Fin (2 * g)) : ∃ n : ℤ, (n : ℝ) = (x : Fin (2 * g) → ℝ) i :=
    ((Pi.basisFun ℝ _).mem_span_iff_repr_mem ℤ _).mp x.property i
  choose n hn using hx
  change v (B ((x : Fin (2 * g) → ℝ) + t)) = v (B t)
  rw [map_add, add_comm, ← funext hn]
  exact hv n (B t)

/-- Theorem 22.3, addendum Proposition 41, Step 2, (eq:mean). Average the
fixed-radius estimate over a fundamental domain and use translation
invariance of the integral of a periodic function. -/
theorem sup_le_latticeMean (hg : 0 < g) (B : Basis g) :
    ∃ M : ℝ, 0 < M ∧ ∀ {ε : ℝ} {v : Space g → ℝ}, 0 ≤ ε → Potential B ε v →
      (⨆ z, v z) ≤ latticeMean B v + M * ε := by
  obtain ⟨S, D, _, hD, hlarge⟩ := large_radius_estimate hg B
  refine ⟨D, hD, ?_⟩
  intro ε v hε hv
  let Q := Icc (0 : Fin (2 * g) → ℝ) (fun _ => 1)
  let Θ := Icc (0 : Fin g → ℝ) (fun _ => 2 * Real.pi)
  have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have : IsFiniteMeasure (volume.restrict Θ) := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hQ : volume.real Q = 1 := by
    simp only [measureReal_def, Q, Pi.zero_def, Real.volume_Icc_pi_toReal fun _ => zero_le_one,
      sub_zero, Finset.prod_const_one]
  have hΘ : volume.real Θ = (2 * Real.pi) ^ g := by
    simp only [measureReal_def, Θ, Pi.zero_def,
      Real.volume_Icc_pi_toReal fun _ => Real.two_pi_pos.le, sub_zero, Fin.prod_const]
  let Z := torusMap (0 : Space g) (fun _ => Real.exp (-(-S)))
  let F := fun (t : Fin (2 * g) → ℝ) (θ : Fin g → ℝ) => (⨆ y, v y) - v (B t + Z θ)
  have hF : Integrable (Function.uncurry F)
      ((volume.restrict Q).prod (volume.restrict Θ)) := by
    obtain ⟨M, hM⟩ := hv.bounded
    have hc : Continuous (fun p : (Fin (2 * g) → ℝ) × (Fin g → ℝ) => B p.1 + Z p.2) :=
      (B.continuous.comp continuous_fst).add ((continuous_angles (-S)).comp continuous_snd)
    refine (integrable_const (⨆ y, v y)).sub' (Integrable.of_bound
      (hv.measurable.comp hc.measurable).aestronglyMeasurable M ?_)
    exact Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hM _
  have hmean (θ : Fin g → ℝ) : (∫ t in Q, F t θ) = (⨆ y, v y) - latticeMean B v := by
    have hi : IntegrableOn (fun t => v (B t + Z θ)) Q :=
      hv.integrableOn (B.continuous.add (continuous_const (y := Z θ))) 0 (fun _ => 1)
    unfold F latticeMean
    rw [integral_sub (integrable_const _) hi, setIntegral_const, hv.periodic.integral_add,
      setAverage_eq, hQ, inv_one, one_smul, one_smul]
  apply sub_le_iff_le_add'.mp
  calc
    _ = ((2 * Real.pi) ^ g)⁻¹ * ∫ θ in Θ, ∫ t in Q, F t θ := by
      simp only [hmean, setIntegral_const, hΘ, smul_eq_mul,
        inv_mul_cancel_left₀ (by positivity : (2 * Real.pi) ^ g ≠ 0)]
    _ = ∫ t in Q, ((2 * Real.pi) ^ g)⁻¹ * ∫ θ in Θ, F t θ := by
      rw [← integral_integral_swap hF, integral_const_mul]
    _ ≤ ∫ _t in Q, D * ε :=
      integral_mono (hF.integral_prod_left.const_mul _) (integrable_const _)
        fun t => hlarge hε hv (B t)
    _ = _ := by rw [setIntegral_const, hQ, one_smul]

private lemma radius_le {K c : ℝ} {m : ℕ} (hm : 1 ≤ m)
    {T : ℝ} (hT : K - Real.log m + c ≤ T) {z : Space g} (hz : ‖z‖ ≤ Real.exp (-T)) :
    ‖(m : ℝ)⁻¹ • z‖ ≤ Real.exp (-K - c) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm'), inv_mul_le_iff₀ hm']
  refine hz.trans ?_
  conv_rhs => lhs; rw [← Real.exp_log hm']
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

/-! ### Chart comparison (addendum Proposition 41, Step 6) -/

private lemma compact_bounds {U : Set (Space g)} {b : Space g → ℝ}
    (hb : Depth B U b) {D C : Set (Space g)}
    (hD : IsCompact D) (hDU : D ⊆ U) (hC : IsCompact C) (hCU : C ⊆ U)
    {κ : Space g → Space g} (hκ : AnalyticAt ℂ κ 0) (hz : κ 0 = 0) :
    ∃ b₀ K₁ : ℝ, 0 < b₀ ∧ 0 < K₁ ∧ (∀ y ∈ C, b y < b₀) ∧
      ∀ K ≥ K₁, ∀ Δ : Space g, ‖Δ‖ ≤ Real.exp (-K) →
        ContinuousAt κ Δ ∧ ∀ x : Space g, (∃ n, x + period B n ∈ D) →
          x + κ Δ ∈ U ∧ b (x + κ Δ) < b₀ := by
  obtain ⟨M, hM⟩ := (hD.union hC).bddAbove_image (hb.continuous.mono (union_subset hDU hCU))
  let b₀ := max M 0 + 1
  have hbound : ∀ x ∈ D ∪ C, b x < b₀ := fun x hx =>
    lt_of_le_of_lt ((hM (mem_image_of_mem b hx)).trans (le_max_left M 0))
      (lt_add_one _)
  let S := U ∩ b ⁻¹' Iio b₀
  have hopen : IsOpen S := hb.continuous.isOpen_inter_preimage hb.isOpen isOpen_Iio
  obtain ⟨V, W, _, hW, hV, hzero, hVW⟩ := generalized_tube_lemma hD
    (isCompact_singleton (x := (0 : Space g))) (hopen.preimage continuous_add) (by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      have : y = 0 := hy
      change x + y ∈ S
      rw [this, add_zero]
      exact ⟨hDU hx, hbound x (Or.inl hx)⟩)
  have hnear : ∀ᶠ Δ in 𝓝 (0 : Space g), ContinuousAt κ Δ ∧ κ Δ ∈ W :=
    hκ.eventually_continuousAt.and (hκ.continuousAt.eventually
      (hW.eventually_mem (hz.symm ▸ hzero (mem_singleton 0))))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hr))
  refine ⟨b₀, max K₁ 1, by unfold b₀; positivity, by positivity,
    fun y hy => hbound y (Or.inr hy), ?_⟩
  intro K hK Δ hΔ
  obtain ⟨hc, hw⟩ := hball (show Δ ∈ Metric.ball 0 r by
    rw [Metric.mem_ball, dist_zero_right]
    exact hΔ.trans_lt (hK₁ K ((le_max_left ..).trans hK)))
  refine ⟨hc, ?_⟩
  rintro x ⟨n, hn⟩
  have hs : x + period B n + κ Δ ∈ S := hVW (a := (x + period B n, κ Δ)) ⟨hV hn, hw⟩
  rw [add_right_comm] at hs
  have hx := (hb.invariant n _).mp hs.1
  exact ⟨hx, (hb.periodic n _ hx) ▸ hs.2⟩

private lemma fibreMean_loss {m : ℕ} (hm : 1 ≤ m) (P h ε : ℝ)
    (F : (Fin (2 * g) → Fin m) → ℝ) :
    fibreMean g m (fun i => P * (h - F i + ε)) = P * (h - fibreMean g m F + ε) := by
  have h₁ := fibreMean_const (g := g) hm h
  have h₂ := fibreMean_const (g := g) hm ε
  unfold fibreMean at *
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_left_comm,
    mul_add, mul_sub, h₁, h₂]

private lemma lift_add (B : Basis g) (m : ℕ) (a z : Space g) (i : Fin (2 * g) → Fin m) :
    lift B m (a + z) i = lift B m a i + (m : ℝ)⁻¹ • z := by
  unfold lift
  rw [add_right_comm, smul_add]

private lemma integrable_chart_loss {S : Set (Space g)} {f : Space g → ℝ}
    (hf : UpperSemicontinuousOn f S) (hb : ∀ y ∈ S, |f y| ≤ 1)
    {p : (Fin g → ℝ) → Space g} (hp : Continuous p) (hs : ∀ θ, p θ ∈ S) (s : ℝ) :
    IntegrableOn (fun θ => max (s - f (p θ)) 0)
      (Icc (0 : Fin g → ℝ) (fun _ => 2 * Real.pi)) := by
  have hm : Measurable (f ∘ p) := (upperSemicontinuousOn_univ_iff.mp
    (hf.comp hp.continuousOn (fun θ _ => hs θ))).measurable
  refine Integrable.pos_part (Integrable.sub
    (integrableOn_const (C := s) measure_Icc_lt_top.ne)
    (Integrable.mono' (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne)
      hm.aestronglyMeasurable ?_))
  exact Eventually.of_forall fun θ => by simpa using hb (p θ) (hs θ)

/-- A single displacement works at every centre. Keep the full normalization
even at the centres whose contributions to the original deficit vanish. -/
private lemma deficit_le_trace {D C : Set (Space g)} {κ : Space g → Space g}
    {K h P : ℝ} {m : ℕ} (hm : 1 ≤ m) (a z : Space g) {f : Space g → ℝ}
    {S : Set (Space g)} (hf : UpperSemicontinuousOn f S) (hb : ∀ y ∈ S, |f y| ≤ 1)
    (hv : Potential B ε v) (hε : 0 ≤ ε) (hP : 0 ≤ P)
    (hc : ∀ Δ : Space g, ‖Δ‖ ≤ Real.exp (-K) → ContinuousAt κ Δ)
    (hupper : ∀ y, v y ≤ h) (hC : (⨆ y : C, f y) ≤ h)
    (hD : ∀ x : Space g, (∃ n, x + period B n ∈ D) →
      ∀ Δ : Space g, ‖Δ‖ ≤ Real.exp (-K) → x + κ Δ ∈ S ∧ v (x + κ Δ) ≤ f (x + κ Δ))
    (hchart : ∀ x, average K (fun Δ => h - v (x + κ Δ)) ≤
      P * (h - v (x + (m : ℝ)⁻¹ • z) + ε)) :
    deficit B D C κ K m a f ≤ P * (h - fibreTrace B m v (a + z) + ε) := by
  classical
  unfold fibreTrace
  rw [← fibreMean_loss hm]
  unfold deficit
  apply fibreMean_mono
  intro i
  rw [lift_add]
  split
  · next hi =>
    let x := lift B m a i
    refine le_trans ?_ (hchart x)
    have hcont : Continuous (fun θ : Fin g → ℝ =>
        x + κ (torusMap 0 (fun _ => Real.exp (-K)) θ)) := by
      apply continuous_const.add
      exact continuous_iff_continuousAt.mpr fun θ =>
        (hc _ (norm_angles_le K θ)).comp (continuous_angles K).continuousAt
    have hint := hv.integrableOn hcont 0 (fun _ => 2 * Real.pi)
    have hfint := integrable_chart_loss hf hb hcont
      (fun θ => (hD x hi _ (norm_angles_le K θ)).1) (⨆ y : C, f y)
    unfold average
    refine mul_le_mul_of_nonneg_left (integral_mono hfint
      (Integrable.sub (integrableOn_const (C := h) measure_Icc_lt_top.ne) hint) ?_)
      (by positivity)
    exact fun θ => max_le (sub_le_sub hC (hD x hi _ (norm_angles_le K θ)).2)
      (sub_nonneg.mpr (hupper _))
  · exact mul_nonneg hP (add_nonneg (sub_nonneg.mpr (hupper _)) hε)

private lemma estimate_arithmetic {A M R P b₀ L K c : ℝ} {m : ℕ}
    (hA : 0 ≤ A) (hM : 0 < M) (hR : 0 < R) (hP : 0 < P) (hb : 0 < b₀)
    (hL : 0 < L) (hc : 0 ≤ c) (hm : 1 ≤ m) :
    P * (8 * b₀ / L + M * (A / L) + R * (A / L / (m : ℝ) ^ 2) *
        (1 + max 0 (K - Real.log m + c)) + A / L) ≤
      P * (8 * b₀ + (M + 1) * A + R * A * (1 + c)) / L *
        (1 + max (K - Real.log m) 0 / (m : ℝ) ^ 2) := by
  let X := max (K - Real.log m) 0
  have hx : 0 ≤ X := le_max_right ..
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₂ : 1 ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm'
  have ht : max 0 (K - Real.log m + c) ≤ X + c :=
    max_le (add_nonneg hx hc) (add_le_add_left (le_max_left ..) _)
  have hs : (1 + max 0 (K - Real.log m + c)) / (m : ℝ) ^ 2 ≤
      1 + c + X / (m : ℝ) ^ 2 := by
    calc
      _ ≤ (1 + c + X) / (m : ℝ) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        linarith only [ht]
      _ ≤ _ := by rw [add_div]; gcongr; exact div_le_self (by positivity) hm₂
  let F := 8 * b₀ + (M + 1) * A + R * A * (1 + c)
  have hF : R * A ≤ F := by
    unfold F
    nlinarith [show 0 ≤ M * A by positivity, show 0 ≤ R * A * c by positivity]
  calc
    _ = P / L * (8 * b₀ + (M + 1) * A +
        R * A * ((1 + max 0 (K - Real.log m + c)) / (m : ℝ) ^ 2)) := by ring
    _ ≤ P / L * (8 * b₀ + (M + 1) * A + R * A * (1 + c + X / (m : ℝ) ^ 2)) := by
      gcongr
    _ = P / L * (F + R * A * (X / (m : ℝ) ^ 2)) := by unfold F; ring
    _ ≤ P / L * (F + F * (X / (m : ℝ) ^ 2)) := by gcongr
    _ = _ := by unfold F X; ring

set_option maxHeartbeats 400000 in
/-- Theorem 22.3, (22.4)
(`eq:trace`), addendum Proposition 41 (`prop:T223`). Uniform in the
bounded function, the order and the fibre. The chart is the lift of the
chart at zero. A function built by averaging over a finite étale cover
enters only via its descended plurisubharmonic mean. -/
theorem estimate (hg : 0 < g) {B : Basis g} {U : Set (Space g)} {b : Space g → ℝ}
    (hb : Depth B U b) {D C : Set (Space g)}
    (hD : IsCompact D) (hDU : D ⊆ U) (hC : IsCompact C) (hCU : C ⊆ U) (hne : C.Nonempty)
    (κ : Space g → Space g) (hκ : AnalyticAt ℂ κ 0) (hz : κ 0 = 0)
    (hinv : Function.Bijective (fderiv ℂ κ 0)) :
    ∃ C₀ K₀ L₀ : ℝ, 0 < C₀ ∧ 0 < K₀ ∧ 0 < L₀ ∧
      ∀ K ≥ K₀, ∀ L ≥ L₀, ∀ m : ℕ, 1 ≤ m → ∀ a : Space g, ∀ f : Space g → ℝ,
        Periodic B f → PshOn f {x | x ∈ U ∧ b x < L} →
        (∀ x ∈ U, b x < L → |f x| ≤ 1) →
        deficit B D C κ K m a f ≤
          C₀ / L * (1 + max (K - Real.log m) 0 / (m : ℝ) ^ 2) := by
  obtain ⟨H, hH, hbH⟩ := hb.curvature
  obtain ⟨b₀, K₁, hb₀, hK₁, hC₀, hD₀⟩ := compact_bounds hb hD hDU hC hCU hκ hz
  obtain ⟨M, hM, hmean⟩ := sup_le_latticeMean hg B
  obtain ⟨R, hR, hrad⟩ := radial_estimate hg B
  obtain ⟨P, c, K₂, hP, hc, hK₂, hchart⟩ := chart_estimate hg κ hκ hz hinv
  let A := 8 * H
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨P * (8 * b₀ + (M + 1) * A + R * A * (1 + c)), max K₁ K₂, b₀,
    by positivity, by positivity, hb₀, ?_⟩
  intro K hK L hL m hm a f hp hf hbound
  have hL' := hb₀.trans_le hL
  have hε : 0 ≤ A / L := div_nonneg hA hL'.le
  let v := truncate U b L f
  have hv : Potential B (A / L) v := truncate_potential hb hH hbH hL' hp hf hbound
  have hw := fibreTrace_potential hm hε hv
  have hgap := hmean hε hv
  rw [← latticeMean_fibreTrace B hm hv.measurable hv.bounded] at hgap
  have hsup := hgap.trans (add_le_add_left (latticeMean_le_sup hw) _)
  let T := max 0 (K - Real.log m + c)
  obtain ⟨z, hzT, hloss⟩ := exists_le_angular_mean hw a T
  have hflat := hloss.trans (hrad (by positivity) hw a T (le_max_left ..))
  have hd := radius_le (K := K) (c := c) hm (le_max_right ..) hzT
  let h := (⨆ y, v y) + 8 * b₀ / L
  have hupper : ∀ y, v y ≤ h := fun y =>
    (hv.le_sup y).trans (le_add_of_nonneg_right (by positivity))
  have hC' : (⨆ y : C, f y) ≤ h := by
    have : Nonempty C := hne.to_subtype
    apply ciSup_le
    intro y
    have hy := hC₀ y y.property
    have h₁ : f y - 8 * b y / L ≤ v y := by
      simp only [v, truncate, ite_eq_left (And.intro (hCU y.property) (hy.trans_le hL))]
      exact le_max_left ..
    exact (sub_le_iff_le_add.mp h₁).trans
      (add_le_add (hv.le_sup _) (by gcongr))
  have hsmall := hD₀ K ((le_max_left ..).trans hK)
  have hD' : ∀ x : Space g, (∃ n, x + period B n ∈ D) →
      ∀ Δ : Space g, ‖Δ‖ ≤ Real.exp (-K) →
        x + κ Δ ∈ {y | y ∈ U ∧ b y < L} ∧ v (x + κ Δ) ≤ f (x + κ Δ) := by
    intro x hx Δ hΔ
    obtain ⟨hu, ht⟩ := (hsmall Δ hΔ).2 x hx
    have hlt := ht.trans_le hL
    refine ⟨⟨hu, hlt⟩, ?_⟩
    simp only [v, truncate, ite_eq_left (And.intro hu hlt)]
    have hb' := hb.nonneg _ hu
    exact max_le (sub_le_self _ (by positivity))
      (le_trans (by norm_num : (-3 : ℝ) ≤ -1) (abs_le.mp (hbound _ hu hlt)).1)
  refine (deficit_le_trace hm a z hf.1 (fun y hy => hbound y hy.1 hy.2)
    hv hε hP.le (fun Δ hΔ => (hsmall Δ hΔ).1)
    hupper hC' hD' (fun x => hchart K ((le_max_right ..).trans hK)
      hε hv h hupper x _ hd)).trans ?_
  refine le_trans ?_ (estimate_arithmetic (K := K) hA hM hR hP hb₀ hL' hc hm)
  apply mul_le_mul_of_nonneg_left _ hP.le
  unfold h
  dsimp only [T] at hflat
  linarith only [hsup, hflat]

/-- The angular parameter of the translated common chart in
Lemma 22.4 (`lem:fixed5`). -/
def angle (K : ℝ) (θ : Fin g → ℝ) : Space g :=
  torusMap 0 (fun _ => Real.exp (-K)) θ

/-- Lemma 22.4 (`lem:fixed5`). The moving endpoint can depend on
the perturbation. It suffices that its measured value occur on C.
The bound on K and L is independent of the potential, the endpoint
and the lift of the centre. -/
theorem moving_bound {U : Set (Space g)} {b : Space g → ℝ}
    (hb : Depth B U b) {D C : Set (Space g)}
    (hD : IsCompact D) (hDU : D ⊆ U) (hC : IsCompact C) (hCU : C ⊆ U)
    {κ : Space g → Space g} (hκ : AnalyticAt ℂ κ 0) (hz : κ 0 = 0) :
    ∃ K₁ L₁ : ℝ, ∀ K ≥ K₁, ∀ L ≥ L₁, ∀ f : Space g → ℝ,
      UpperSemicontinuousOn f {y | y ∈ U ∧ b y < L} →
      (∀ y ∈ U, b y < L → |f y| ≤ 1) →
      ∀ x : Space g, (∃ n, x + period B n ∈ D) →
      ∀ t : (Fin g → ℝ) → ℝ, Measurable t → (∀ θ, ∃ y ∈ C, t θ = f y) →
      let Q := Icc (0 : Fin g → ℝ) (fun _ => 2 * Real.pi)
      let loss := fun θ => max (t θ - f (x + κ (angle K θ))) 0
      IntegrableOn loss Q ∧ ((2 * Real.pi) ^ g)⁻¹ * (∫ θ in Q, loss θ) ≤
        average K fun Δ => max ((⨆ y : C, f y) - f (x + κ Δ)) 0 := by
  obtain ⟨L₁, K₁, _, _, hc, hd⟩ := compact_bounds hb hD hDU hC hCU hκ hz
  refine ⟨K₁, L₁, fun K hK L hL f hf hbound x hx t ht ht' => ?_⟩
  intro Q loss
  let p := fun θ : Fin g → ℝ => x + κ (angle K θ)
  have hp : Continuous p := by
    apply continuous_const.add
    exact continuous_iff_continuousAt.mpr fun θ =>
      ((hd K hK _ (norm_angles_le K θ)).1).comp (continuous_angles K).continuousAt
  have hs (θ) : p θ ∈ {y | y ∈ U ∧ b y < L} := by
    obtain ⟨hu, h⟩ := (hd K hK _ (norm_angles_le K θ)).2 x hx
    exact ⟨hu, h.trans_le hL⟩
  have hm : Measurable (f ∘ p) := (upperSemicontinuousOn_univ_iff.mp
    (hf.comp hp.continuousOn (fun θ _ => hs θ))).measurable
  let S := ⨆ y : C, f y
  have hsup : BddAbove (Set.range fun y : C => f y) :=
    ⟨1, forall_mem_range.mpr fun y =>
      (le_abs_self _).trans (hbound y (hCU y.property) ((hc y y.property).trans_le hL))⟩
  have hle (θ) : loss θ ≤ max (S - f (p θ)) 0 := by
    obtain ⟨y, hy, he⟩ := ht' θ
    exact max_le_max (sub_le_sub (he.trans_le (le_ciSup hsup ⟨y, hy⟩)) le_rfl) le_rfl
  have hu := integrable_chart_loss hf (fun y hy => hbound y hy.1 hy.2) hp hs S
  have hi : IntegrableOn loss Q := by
    refine Integrable.mono' hu ((ht.sub hm).max measurable_const).aestronglyMeasurable ?_
    exact Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ loss θ from le_max_right ..)]
      exact hle θ
  exact ⟨hi, mul_le_mul_of_nonneg_left (integral_mono hi hu hle) (by positivity)⟩

end

end SectionConjecture.LogBound.Trace
