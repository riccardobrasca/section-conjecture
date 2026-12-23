import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Contracting

namespace SectionConjecture.Phase2

open Metric
open scoped NNReal

private theorem norm_mul_sub_one_bound {A : Type*} [NormedCommRing A] (x y : A) :
    ‖x * y - 1‖ ≤ ‖x - 1‖ * ‖y‖ + ‖y - 1‖ := by
  rw [show x * y - 1 = (x - 1) * y + (y - 1) by ring]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)

private theorem norm_pow_sub_one_bound {A : Type*} [NormedCommRing A] {x : A} {r : ℝ}
    (hx : ‖x - 1‖ ≤ r) (hx₂ : ‖x‖ ≤ 2) (n : ℕ) :
    ‖x ^ n - 1‖ ≤ 3 ^ n * r := by
  have hr := (norm_nonneg _).trans hx
  induction n with
  | zero => simpa only [pow_zero, one_mul, sub_self, norm_zero] using hr
  | succ n ih =>
    rw [pow_succ x]
    calc
      _ ≤ ‖x ^ n - 1‖ * ‖x‖ + ‖x - 1‖ := norm_mul_sub_one_bound _ _
      _ ≤ (3 ^ n * r) * 2 + r :=
        add_le_add (mul_le_mul ih hx₂ (norm_nonneg _) (by positivity)) hx
      _ ≤ 3 ^ (n + 1) * r := by
        have hn : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
        rw [pow_succ]
        nlinarith [mul_nonneg (sub_nonneg.mpr hn) hr]

private theorem norm_geometric_term_sub_one_bound {A : Type*} [NormedCommRing A]
    [NormOneClass A] {x y : A} {r : ℝ} (hr : r ≤ 1) (hx : ‖x - 1‖ ≤ r)
    (hy : ‖y - 1‖ ≤ r) {i j m : ℕ} (hij : i + j ≤ m) :
    ‖x ^ i * y ^ j - 1‖ ≤ (2 * 3 ^ m) * r := by
  have hr₀ := (norm_nonneg _).trans hx
  have norm_le_two {z : A} (hz : ‖z - 1‖ ≤ r) : ‖z‖ ≤ 2 := by
    calc
      ‖z‖ = ‖(z - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - 1‖ + 1 := by simpa only [norm_one] using norm_add_le (z - 1) 1
      _ ≤ 2 := by linarith
  have hfront : (3 : ℝ) ^ i * 2 ^ j ≤ 3 ^ m := by
    calc
      _ ≤ (3 : ℝ) ^ i * 3 ^ j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
      _ = 3 ^ (i + j) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hij
  have hlast : (3 : ℝ) ^ j ≤ 3 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ ‖x ^ i - 1‖ * ‖y ^ j‖ + ‖y ^ j - 1‖ := norm_mul_sub_one_bound _ _
    _ ≤ (3 ^ i * r) * 2 ^ j + 3 ^ j * r :=
      add_le_add (mul_le_mul (norm_pow_sub_one_bound hx (norm_le_two hx) _)
        ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (norm_le_two hy) _))
        (norm_nonneg _) (by positivity)) (norm_pow_sub_one_bound hy (norm_le_two hy) _)
    _ = (3 ^ i * 2 ^ j) * r + 3 ^ j * r := by ring
    _ ≤ 3 ^ m * r + 3 ^ m * r := add_le_add
      (mul_le_mul_of_nonneg_right hfront hr₀) (mul_le_mul_of_nonneg_right hlast hr₀)
    _ = _ := by ring

/-- For fixed exponent and base field, a single radius works for the power map
on the units of every complete normed commutative algebra with unit of norm one.
This is the small-unit root step in §5 of the p-adic section conjecture preprint. -/
theorem exists_uniform_unit_root_radius (K : Type*) [NormedField K] [CharZero K]
    (m : ℕ) (hm : 0 < m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (A : Type*) [NormedCommRing A] [NormOneClass A]
      [NormedAlgebra K A] [CompleteSpace A], ∀ h : A, ‖h‖ < δ →
        ∃ u : Aˣ, (u : A) ^ m = 1 + h := by
  let a : K := (m : K)
  have ha : a ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have ha' : 0 < ‖a⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero ha)
  let C : ℝ := ‖a⁻¹‖ * ((m : ℝ) * (2 * 3 ^ m))
  have hC : 0 < C := by
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    dsimp [C]
    positivity
  let r := min (1 / 2) ((1 / 2) / C)
  have hr : 0 < r := lt_min (by norm_num) (div_pos (by norm_num) hC)
  have hr1 : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hrC : C * r ≤ 1 / 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (min_le_right _ _)
  refine ⟨(r / 2) / ‖a⁻¹‖, div_pos (half_pos hr) ha', ?_⟩
  intro A _ _ _ _ h hh
  let S := closedBall (1 : A) r
  have hOne : (1 : A) ∈ S := mem_closedBall_self hr.le
  let G (x y : A) : A := 1 - a⁻¹ • ∑ i ∈ Finset.range m, x ^ i * y ^ (m - 1 - i)
  have hSmall {x y : A} (hx : x ∈ S) (hy : y ∈ S) : ‖G x y‖ ≤ 1 / 2 := by
    have hx' : ‖x - 1‖ ≤ r := by simpa only [dist_eq_norm] using mem_closedBall.mp hx
    have hy' : ‖y - 1‖ ≤ r := by simpa only [dist_eq_norm] using mem_closedBall.mp hy
    have hScale : a⁻¹ • (∑ _i ∈ Finset.range m, (1 : A)) = 1 := by
      simp only [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul K, smul_smul,
        show (m : K) = a from rfl, inv_mul_cancel₀ ha, one_smul]
    have he : G x y = a⁻¹ • -(∑ i ∈ Finset.range m, (x ^ i * y ^ (m - 1 - i) - 1)) := by
      rw [Finset.sum_sub_distrib, neg_sub, smul_sub, hScale]
    have hsum : ‖∑ i ∈ Finset.range m, (x ^ i * y ^ (m - 1 - i) - 1)‖ ≤
        (m : ℝ) * ((2 * 3 ^ m) * r) := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _i ∈ Finset.range m, (2 * 3 ^ m) * r := Finset.sum_le_sum fun i hi ↦ by
          have hi' := Finset.mem_range.mp hi
          exact norm_geometric_term_sub_one_bound hr1.le hx' hy' (by omega)
        _ = _ := by simp
    rw [he, norm_smul, norm_neg]
    calc
      _ ≤ ‖a⁻¹‖ * ((m : ℝ) * ((2 * 3 ^ m) * r)) :=
        mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
      _ = C * r := by unfold C; ring
      _ ≤ _ := hrC
  let f (x : A) := x + a⁻¹ • (1 + h - x ^ m)
  have hf1 : ‖f 1 - 1‖ ≤ r / 2 := by
    have he : f 1 - 1 = a⁻¹ • h := by simp [f, add_sub_cancel_left]
    rw [he, norm_smul, mul_comm]
    exact ((lt_div_iff₀ ha').mp hh).le
  have hLip {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
      ‖f x - f y‖ ≤ (1 / 2) * ‖x - y‖ := by
    have he : f x - f y = G x y * (x - y) := by
      dsimp [f, G]
      simp only [Algebra.smul_def, sub_mul, one_mul, mul_assoc]
      rw [geom_sum₂_mul]
      ring
    rw [he]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hSmall hx hy) (norm_nonneg _))
  have hf : Set.MapsTo f S S := by
    intro x hx
    change dist (f x) 1 ≤ r
    rw [dist_eq_norm, ← sub_add_sub_cancel (f x) (f 1) 1]
    have hxr : ‖x - 1‖ ≤ r := by simpa only [dist_eq_norm] using mem_closedBall.mp hx
    calc
      _ ≤ ‖f x - f 1‖ + ‖f 1 - 1‖ := norm_add_le _ _
      _ ≤ (1 / 2) * r + r / 2 := add_le_add
        ((hLip hx hOne).trans (mul_le_mul_of_nonneg_left hxr (by norm_num))) hf1
      _ = r := by ring
  let c : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hcon : ContractingWith c (hf.restrict f S S) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
    · change (1 / 2 : ℝ) < 1
      norm_num
    · intro x y
      change dist (f x.val) (f y.val) ≤ (1 / 2 : ℝ) * dist x.val y.val
      simpa only [dist_eq_norm] using hLip x.property y.property
  obtain ⟨x, hx, hfix, _, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hf hcon hOne (edist_ne_top _ _)
  have hzero : a⁻¹ • (1 + h - x ^ m) = 0 := by
    have he : x + a⁻¹ • (1 + h - x ^ m) = x := hfix.eq
    exact add_left_cancel (he.trans (add_zero _).symm)
  have hp : x ^ m = 1 + h := by
    apply (sub_eq_zero.mp ?_).symm
    simpa only [smul_smul, mul_inv_cancel₀ ha, one_smul, smul_zero] using
      congrArg (fun z : A ↦ a • z) hzero
  have hunit : IsUnit x := by
    have hnorm : ‖1 - x‖ < 1 := by
      rw [norm_sub_rev]
      have hxr : ‖x - 1‖ ≤ r := by simpa only [dist_eq_norm] using mem_closedBall.mp hx
      exact hxr.trans_lt hr1
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one hnorm
  obtain ⟨u, hu⟩ := hunit
  exact ⟨u, hu.symm ▸ hp⟩

end SectionConjecture.Phase2
