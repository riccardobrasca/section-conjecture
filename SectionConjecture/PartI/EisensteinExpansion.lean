import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# The Eisenstein expansion at bounded different (draft Lemma 2.4)

Lemma 2.4 of the draft (`lem:eisen`, intnorms.tex l.313–330), item B3 of the Theorem 5.1 work
list (#557). Setup (l.315–319): for a finite extension `L/k` of a finite unramified extension
`k/ℚ_p`, let `L₀` be the maximal unramified subextension, `R = O_{L₀}`, `e = [L : L₀]`, and `ϖ` a
uniformizer of `L` with Eisenstein polynomial `P` over `R`, so that `v_p(P'(ϖ)) = ∂(L/k)`.
"Everything below allows `e` and `[L₀ : k]` to vary."

We work inside `ℂ_p`, with `‖p‖ = p⁻¹`. A finite extension `L₀` of `ℚ_p` is unramified when its
nonzero elements have norms in `p^ℤ`; then `R` is the set of elements of `L₀` of norm `≤ 1` and
`pR` the set of those of norm `< 1`. A monic `P` with coefficients in `R`, non-leading
coefficients in `pR` and constant term of norm `p⁻¹` is Eisenstein, any root `ϖ` is a uniformizer
of `L = L₀(ϖ)`, and every pair `(L, ϖ)` as in the draft arises this way. Since `L₀/k` is
unramified, `∂(L/k) = v_p(P'(ϖ))`. The threshold for `n` depends on `p, H, a, N` only, so we may
take `k = ℚ_p`. A power series `G = ∑ cᵢ tⁱ ∈ R[[t]]` lies in `(p^a, t^{Ne})` when `‖cᵢ‖ ≤ p^{-a}`
for `i < Ne`.
-/

namespace SectionConjecture.PartI

open Polynomial

namespace EisensteinExpansion

variable {p : ℕ} [hp : Fact p.Prime]

/-- The integers `{x ∈ L₀ | ‖x‖ ≤ 1}` of an intermediate field `L₀`, as a subring of `ℂ_[p]`. -/
def intSubring (L₀ : IntermediateField ℚ_[p] ℂ_[p]) : Subring ℂ_[p] where
  carrier := {x | x ∈ L₀ ∧ ‖x‖ ≤ 1}
  mul_mem' {x y} hx hy := ⟨L₀.mul_mem hx.1 hy.1, by
    rw [norm_mul]; simpa using mul_le_mul hx.2 hy.2 (norm_nonneg _) zero_le_one⟩
  one_mem' := ⟨L₀.one_mem, by simp⟩
  add_mem' {x y} hx hy := ⟨L₀.add_mem hx.1 hy.1,
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx.2 hy.2)⟩
  zero_mem' := ⟨L₀.zero_mem, by simp⟩
  neg_mem' {x} hx := ⟨L₀.neg_mem hx.1, by rw [norm_neg]; exact hx.2⟩

/-- The coefficients of an integral polynomial lie in `L₀` and have norm `≤ 1`. -/
theorem coeff_of_lifts {L₀ : IntermediateField ℚ_[p] ℂ_[p]} {F : ℂ_[p][X]}
    (hF : F ∈ lifts (intSubring L₀).subtype) (i : ℕ) :
    F.coeff i ∈ L₀ ∧ ‖F.coeff i‖ ≤ 1 := by
  rw [lifts_iff_coeff_lifts] at hF
  obtain ⟨⟨x, hx⟩, h⟩ := hF i
  rw [← h]
  exact hx

/-- A polynomial with coefficients in `L₀` of norm `≤ 1` is integral. -/
theorem lifts_of_coeff {L₀ : IntermediateField ℚ_[p] ℂ_[p]} {F : ℂ_[p][X]}
    (h : ∀ i, F.coeff i ∈ L₀ ∧ ‖F.coeff i‖ ≤ 1) : F ∈ lifts (intSubring L₀).subtype := by
  rw [lifts_iff_coeff_lifts]
  exact fun i ↦ ⟨⟨_, h i⟩, rfl⟩

/-- Division by a monic integral polynomial preserves integrality. -/
theorem lifts_divByMonic {L₀ : IntermediateField ℚ_[p] ℂ_[p]} {F P : ℂ_[p][X]}
    (hF : F ∈ lifts (intSubring L₀).subtype) (hP : P ∈ lifts (intSubring L₀).subtype)
    (hm : P.Monic) :
    F /ₘ P ∈ lifts (intSubring L₀).subtype ∧ F %ₘ P ∈ lifts (intSubring L₀).subtype := by
  obtain ⟨F', rfl⟩ := (mem_lifts F).mp hF
  obtain ⟨P', rfl, -, hm'⟩ := lifts_and_degree_eq_and_monic hP hm
  exact ⟨(mem_lifts _).mpr ⟨F' /ₘ P', map_divByMonic _ hm'⟩,
    (mem_lifts _).mpr ⟨F' %ₘ P', map_modByMonic _ hm'⟩⟩

/-- Coefficients of a product with an integral polynomial. -/
theorem norm_coeff_mul_le {f g : ℂ_[p][X]} {δ : ℝ} (hδ : 0 ≤ δ) (hf : ∀ i, ‖f.coeff i‖ ≤ δ)
    (hg : ∀ i, ‖g.coeff i‖ ≤ 1) (n : ℕ) : ‖(f * g).coeff n‖ ≤ δ := by
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ fun x _ ↦ ?_
  rw [norm_mul]
  simpa using mul_le_mul (hf x.1) (hg x.2) (norm_nonneg _) hδ

/-- Taylor coefficients at an integral point are bounded by the coefficients. -/
theorem norm_taylor_coeff_le {f : ℂ_[p][X]} {r : ℂ_[p]} {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ i, ‖f.coeff i‖ ≤ δ) (hr : ‖r‖ ≤ 1) (j : ℕ) : ‖(taylor r f).coeff j‖ ≤ δ := by
  rw [taylor_coeff, eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ fun i _ ↦ ?_
  rw [hasseDeriv_coeff, norm_mul, norm_mul, norm_pow]
  calc ‖(((i + j).choose j : ℕ) : ℂ_[p])‖ * ‖f.coeff (i + j)‖ * ‖r‖ ^ i ≤ 1 * δ * 1 := by
        gcongr
        · exact IsUltrametricDist.norm_natCast_le_one _ _
        · exact hf _
        · exact pow_le_one₀ (norm_nonneg _) hr
    _ = δ := by ring

/-- Taylor coefficients of the derivative. -/
theorem taylor_derivative_coeff (f : ℂ_[p][X]) (r : ℂ_[p]) (j : ℕ) :
    (taylor r (derivative f)).coeff j = ((j + 1 : ℕ) : ℂ_[p]) * (taylor r f).coeff (j + 1) := by
  have h := LinearMap.congr_fun (hasseDeriv_comp (R := ℂ_[p]) j 1) f
  simp only [LinearMap.coe_comp, Function.comp_apply, hasseDeriv_one', LinearMap.smul_apply,
    Nat.choose_succ_self_right] at h
  rw [taylor_coeff, taylor_coeff, h, eval_smul, nsmul_eq_mul]

/-- A nonzero element of `L₀` of norm `< 1` has norm `≤ p⁻¹`. -/
theorem norm_le_inv_of_lt_one {L₀ : IntermediateField ℚ_[p] ℂ_[p]}
    (hL : ∀ x ∈ L₀, x ≠ 0 → ∃ m : ℤ, ‖x‖ = (p : ℝ) ^ m) {x : ℂ_[p]} (hx : x ∈ L₀)
    (h : ‖x‖ < 1) : ‖x‖ ≤ (p : ℝ)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp
  obtain ⟨m, hm⟩ := hL x hx h0
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  rw [hm] at h ⊢
  have : m < 0 := (zpow_lt_one_iff_right₀ hp1).mp h
  calc (p : ℝ) ^ m ≤ (p : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ hp1.le (by omega)
    _ = (p : ℝ)⁻¹ := zpow_neg_one _

/-- A root of an Eisenstein-type polynomial of degree `e` has norm `p^{-1/e}`. -/
theorem norm_root_pow {P : ℂ_[p][X]} {ϖ : ℂ_[p]} (hm : P.Monic) (he : 1 ≤ P.natDegree)
    (hc : ∀ i < P.natDegree, ‖P.coeff i‖ ≤ (p : ℝ)⁻¹) (h0 : ‖P.coeff 0‖ = (p : ℝ)⁻¹)
    (hr : P.eval ϖ = 0) : ‖ϖ‖ ^ P.natDegree = (p : ℝ)⁻¹ := by
  set e := P.natDegree with he_def
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hpinv0 : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
  have hsum := eval_eq_sum_range (p := P) ϖ
  rw [hr] at hsum
  have hne : (Finset.range e).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  rcases lt_trichotomy (‖ϖ‖ ^ e) (p : ℝ)⁻¹ with hlt | heq | hgt
  · exfalso
    have hϖ : ‖ϖ‖ < 1 := by
      by_contra h
      have := one_le_pow₀ (n := e) (not_lt.mp h)
      linarith
    rw [Finset.sum_range_succ'] at hsum
    have hlt' : ‖∑ i ∈ Finset.range e, P.coeff (i + 1) * ϖ ^ (i + 1)‖ < (p : ℝ)⁻¹ := by
      obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
        (fun i ↦ P.coeff (i + 1) * ϖ ^ (i + 1))
      refine hle.trans_lt ?_
      rw [Finset.mem_range] at hi
      rw [norm_mul, norm_pow]
      rcases Nat.lt_or_ge (i + 1) e with h | h
      · calc ‖P.coeff (i + 1)‖ * ‖ϖ‖ ^ (i + 1) ≤ (p : ℝ)⁻¹ * ‖ϖ‖ ^ (i + 1) :=
              mul_le_mul_of_nonneg_right (hc _ h) (by positivity)
          _ < (p : ℝ)⁻¹ :=
              mul_lt_of_lt_one_right hpinv0 (pow_lt_one₀ (norm_nonneg _) hϖ (by omega))
      · have : i + 1 = e := by omega
        rw [this, hm.coeff_natDegree, norm_one, one_mul]
        exact hlt
    have : P.coeff 0 = -∑ i ∈ Finset.range e, P.coeff (i + 1) * ϖ ^ (i + 1) := by
      simp only [pow_zero, mul_one] at hsum
      linear_combination -hsum
    rw [this, norm_neg] at h0
    linarith
  · exact heq
  · exfalso
    rw [Finset.sum_range_succ, hm.coeff_natDegree, one_mul] at hsum
    have hlt' : ‖∑ i ∈ Finset.range e, P.coeff i * ϖ ^ i‖ < ‖ϖ‖ ^ e := by
      obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
        (fun i ↦ P.coeff i * ϖ ^ i)
      refine hle.trans_lt ?_
      rw [Finset.mem_range] at hi
      rw [norm_mul, norm_pow]
      rcases le_or_gt ‖ϖ‖ 1 with h | h
      · calc ‖P.coeff i‖ * ‖ϖ‖ ^ i ≤ (p : ℝ)⁻¹ * 1 :=
              mul_le_mul (hc i hi) (pow_le_one₀ (norm_nonneg _) h) (by positivity) hpinv0.le
          _ < ‖ϖ‖ ^ e := by rw [mul_one]; exact hgt
      · calc ‖P.coeff i‖ * ‖ϖ‖ ^ i ≤ (p : ℝ)⁻¹ * ‖ϖ‖ ^ e :=
              mul_le_mul (hc i hi) (pow_le_pow_right₀ h.le hi.le) (by positivity) hpinv0.le
          _ < ‖ϖ‖ ^ e := mul_lt_of_lt_one_left (by positivity) hpinv
    have : ϖ ^ e = -∑ i ∈ Finset.range e, P.coeff i * ϖ ^ i := by linear_combination -hsum
    have h' := congrArg norm this
    rw [norm_neg, norm_pow] at h'
    linarith

/-- A polynomial over `L₀` of degree `< e` has coefficients bounded by `p` times its value at
`ϖ`, when `‖ϖ‖^e = p⁻¹`: the nonzero terms have distinct norms. -/
theorem norm_coeff_le_of_natDegree_lt {L₀ : IntermediateField ℚ_[p] ℂ_[p]}
    (hL : ∀ x ∈ L₀, x ≠ 0 → ∃ m : ℤ, ‖x‖ = (p : ℝ) ^ m) {ϖ : ℂ_[p]} {e : ℕ}
    (hϖ : ‖ϖ‖ ^ e = (p : ℝ)⁻¹) (hϖ1 : ‖ϖ‖ ≤ 1) {Q : ℂ_[p][X]} (hQ : ∀ i, Q.coeff i ∈ L₀)
    (hdeg : Q.natDegree < e) (k : ℕ) : ‖Q.coeff k‖ ≤ p * ‖Q.eval ϖ‖ := by
  classical
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  rcases eq_or_ne (Q.coeff k) 0 with h0 | h0
  · rw [h0, norm_zero]; positivity
  have hk : k < e := lt_of_le_of_lt (le_natDegree_of_ne_zero h0) hdeg
  set s := (Finset.range e).filter (fun i ↦ Q.coeff i ≠ 0) with hs
  have hks : k ∈ s := by simp [hs, hk, h0]
  have heval : Q.eval ϖ = ∑ i ∈ s, Q.coeff i * ϖ ^ i := by
    rw [eval_eq_sum_range' hdeg, hs,
      Finset.sum_filter_of_ne (fun x _ hx ↦ left_ne_zero_of_mul hx)]
  have hpair : Set.Pairwise (s : Set ℕ)
      (fun i j ↦ ‖Q.coeff i * ϖ ^ i‖ ≠ ‖Q.coeff j * ϖ ^ j‖) := by
    intro i hi j hj hij heq
    simp only [hs, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
    obtain ⟨a, ha⟩ := hL _ (hQ i) hi.2
    obtain ⟨b, hb⟩ := hL _ (hQ j) hj.2
    rw [norm_mul, norm_mul, norm_pow, norm_pow, ha, hb] at heq
    have hx : ∀ i : ℕ, (‖ϖ‖ ^ i) ^ e = (p : ℝ) ^ (-(i : ℤ)) := fun i ↦ by
      rw [← pow_mul, mul_comm, pow_mul, hϖ, zpow_neg, zpow_natCast, inv_pow]
    have hz : ∀ a : ℤ, ((p : ℝ) ^ a) ^ e = (p : ℝ) ^ (a * e) := fun a ↦ by
      rw [← zpow_natCast, ← zpow_mul]
    have h' := congrArg (· ^ e) heq
    simp only [mul_pow, hx, hz] at h'
    rw [← zpow_add₀ hp0.ne', ← zpow_add₀ hp0.ne'] at h'
    have h'' := zpow_right_injective₀ hp0 (by exact_mod_cast hp.out.one_lt.ne') h'
    have hdvd : (e : ℤ) ∣ (i : ℤ) - j := ⟨a - b, by linear_combination -h''⟩
    have := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.mpr ⟨by omega, by omega⟩)
    omega
  have hle : ‖Q.coeff k * ϖ ^ k‖ ≤ ‖Q.eval ϖ‖ := by
    rw [heval, IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne ⟨k, hks⟩ hpair]
    exact Finset.le_sup' (fun i ↦ ‖Q.coeff i * ϖ ^ i‖) hks
  rw [norm_mul, norm_pow] at hle
  have hk' : (p : ℝ)⁻¹ ≤ ‖ϖ‖ ^ k :=
    calc (p : ℝ)⁻¹ = ‖ϖ‖ ^ e := hϖ.symm
      _ ≤ ‖ϖ‖ ^ k := pow_le_pow_of_le_one (norm_nonneg _) hϖ1 hk.le
  calc ‖Q.coeff k‖ = p * (‖Q.coeff k‖ * (p : ℝ)⁻¹) := by field_simp
    _ ≤ p * (‖Q.coeff k‖ * ‖ϖ‖ ^ k) := by gcongr
    _ ≤ p * ‖Q.eval ϖ‖ := by gcongr

/-- One step of the `P`-adic expansion: if the first `J + 1` Taylor coefficients of `F` at `ϖ`
are bounded by `ε`, the remainder `F %ₘ P` has coefficients bounded by `p ε`, and the first `J`
Taylor coefficients of the quotient `F /ₘ P` are bounded by `c ^ J p ε`. -/
theorem step_bound {L₀ : IntermediateField ℚ_[p] ℂ_[p]}
    (hL : ∀ x ∈ L₀, x ≠ 0 → ∃ m : ℤ, ‖x‖ = (p : ℝ) ^ m) {P : ℂ_[p][X]} {ϖ : ℂ_[p]}
    (hPm : P.Monic) (he : 1 ≤ P.natDegree) (hP : P ∈ lifts (intSubring L₀).subtype)
    (hr : P.eval ϖ = 0) (hϖ : ‖ϖ‖ ^ P.natDegree = (p : ℝ)⁻¹) (hϖ1 : ‖ϖ‖ ≤ 1) {c : ℝ}
    (hc : 1 ≤ c) (hd : c⁻¹ ≤ ‖P.derivative.eval ϖ‖) {F : ℂ_[p][X]}
    (hF : F ∈ lifts (intSubring L₀).subtype) {J : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hFε : ∀ j ≤ J, ‖(taylor ϖ F).coeff j‖ ≤ ε) :
    (∀ k, ‖(F %ₘ P).coeff k‖ ≤ p * ε) ∧
      ∀ j < J, ‖(taylor ϖ (F /ₘ P)).coeff j‖ ≤ c ^ J * p * ε := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  obtain ⟨-, hmod⟩ := lifts_divByMonic hF hP hPm
  set H := F %ₘ P with hH_def
  set Q := F /ₘ P with hQ_def
  have hHdeg : H.natDegree < P.natDegree :=
    natDegree_modByMonic_lt F hPm (by rintro rfl; simp at he)
  have hdecomp : H + P * Q = F := modByMonic_add_div F P
  have hHeval : H.eval ϖ = F.eval ϖ := by
    rw [← hdecomp, eval_add, eval_mul, hr, zero_mul, add_zero]
  have hH : ∀ k, ‖H.coeff k‖ ≤ p * ε := fun k ↦ by
    have := norm_coeff_le_of_natDegree_lt hL hϖ hϖ1 (fun i ↦ (coeff_of_lifts hmod i).1)
      hHdeg k
    rw [hHeval, ← taylor_coeff_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (hFε 0 (Nat.zero_le _)) (by positivity))
  refine ⟨hH, ?_⟩
  have hP0 : (taylor ϖ P).coeff 0 = 0 := by rw [taylor_coeff_zero, hr]
  obtain ⟨T, hT⟩ := X_dvd_iff.mpr hP0
  have hTc : ∀ u, T.coeff u = (taylor ϖ P).coeff (u + 1) := fun u ↦ by rw [hT, coeff_X_mul]
  have hT1 : ∀ u, ‖T.coeff u‖ ≤ 1 := fun u ↦ by
    rw [hTc]
    exact norm_taylor_coeff_le zero_le_one (fun i ↦ (coeff_of_lifts hP i).2) hϖ1 _
  have hT0 : T.coeff 0 = P.derivative.eval ϖ := by rw [hTc, taylor_coeff_one]
  have hrel : taylor ϖ F = taylor ϖ H + X * (T * taylor ϖ Q) := by
    rw [← hdecomp, map_add, taylor_mul, hT, mul_assoc]
  have hcoef : ∀ j, (taylor ϖ F).coeff (j + 1) = (taylor ϖ H).coeff (j + 1) +
      (∑ k ∈ Finset.range j, T.coeff (k + 1) * (taylor ϖ Q).coeff (j - (k + 1)) +
        T.coeff 0 * (taylor ϖ Q).coeff j) := by
    intro j
    rw [hrel, coeff_add, coeff_X_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ T.coeff a * (taylor ϖ Q).coeff b),
      Finset.sum_range_succ', Nat.sub_zero]
  have hpε : ε ≤ p * ε := le_mul_of_one_le_left hε hp1
  have hHt : ∀ j, ‖(taylor ϖ H).coeff j‖ ≤ p * ε :=
    norm_taylor_coeff_le (by positivity) hH hϖ1
  have key : ∀ j < J, ‖(taylor ϖ Q).coeff j‖ ≤ c ^ (j + 1) * p * ε := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have hsolve : T.coeff 0 * (taylor ϖ Q).coeff j = (taylor ϖ F).coeff (j + 1) -
          (taylor ϖ H).coeff (j + 1) -
          ∑ k ∈ Finset.range j, T.coeff (k + 1) * (taylor ϖ Q).coeff (j - (k + 1)) := by
        rw [hcoef]; ring
      have hcj : 1 ≤ c ^ j := one_le_pow₀ hc
      have hpε' : p * ε ≤ c ^ j * p * ε := by
        rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hcj
      have hbound : ‖T.coeff 0 * (taylor ϖ Q).coeff j‖ ≤ c ^ j * p * ε := by
        rw [hsolve]
        have hsub : ∀ x y : ℂ_[p], ‖x - y‖ ≤ max ‖x‖ ‖y‖ := fun x y ↦ by
          simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max x (-y)
        refine (hsub _ _).trans (max_le ((hsub _ _).trans (max_le ?_ ?_)) ?_)
        · exact (hFε _ (by omega)).trans (hpε.trans hpε')
        · exact (hHt _).trans hpε'
        · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
            (hε.trans (hpε.trans hpε')) fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          rw [norm_mul]
          calc ‖T.coeff (k + 1)‖ * ‖(taylor ϖ Q).coeff (j - (k + 1))‖
              ≤ 1 * (c ^ (j - (k + 1) + 1) * p * ε) :=
                mul_le_mul (hT1 _) (ih _ (by omega) (by omega)) (norm_nonneg _) zero_le_one
            _ ≤ c ^ j * p * ε := by
                rw [one_mul]
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (pow_le_pow_right₀ hc (by omega)) (by positivity)) hε
      rw [norm_mul, hT0] at hbound
      have hcpos : 0 < c := zero_lt_one.trans_le hc
      calc ‖(taylor ϖ Q).coeff j‖ = c * (c⁻¹ * ‖(taylor ϖ Q).coeff j‖) := by
            field_simp
        _ ≤ c * (‖P.derivative.eval ϖ‖ * ‖(taylor ϖ Q).coeff j‖) := by gcongr
        _ ≤ c * (c ^ j * p * ε) := by gcongr
        _ = c ^ (j + 1) * p * ε := by ring
  intro j hj
  exact (key j hj).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hc (by omega)) (by positivity)) hε)

/-- Coefficients of `P ^ m * F` for an Eisenstein-type `P` of degree `e` and integral `F`:
the `i`-th coefficient has norm `≤ p^{-(m - ⌊i/e⌋)}`. -/
theorem norm_coeff_pow_mul_le {P F : ℂ_[p][X]} (hPm : P.Monic) (he : 1 ≤ P.natDegree)
    (hc : ∀ i < P.natDegree, ‖P.coeff i‖ ≤ (p : ℝ)⁻¹) (hF : ∀ i, ‖F.coeff i‖ ≤ 1) (m i : ℕ) :
    ‖(P ^ m * F).coeff i‖ ≤ ((p : ℝ)⁻¹) ^ (m - i / P.natDegree) := by
  set e := P.natDegree with he_def
  have hp0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hp1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_lt.le)
  induction m generalizing i with
  | zero => simpa using hF i
  | succ m ih =>
    rw [pow_succ', mul_assoc, coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    rw [norm_mul]
    rcases lt_trichotomy x.1 e with h | h | h
    · have hdiv : x.2 / e ≤ i / e := Nat.div_le_div_right (by omega)
      calc ‖P.coeff x.1‖ * ‖(P ^ m * F).coeff x.2‖
          ≤ (p : ℝ)⁻¹ * (p : ℝ)⁻¹ ^ (m - x.2 / e) := mul_le_mul (hc _ h) (ih _) (norm_nonneg _) hp0
        _ = (p : ℝ)⁻¹ ^ (m - x.2 / e + 1) := by rw [pow_succ']
        _ ≤ _ := pow_le_pow_of_le_one hp0 hp1 (by omega)
    · have hdiv : i / e = x.2 / e + 1 := by
        rw [← hx, h, add_comm, Nat.add_div_right _ (by omega)]
      rw [h, hPm.coeff_natDegree, norm_one, one_mul]
      exact (ih _).trans (pow_le_pow_of_le_one hp0 hp1 (by omega))
    · rw [coeff_eq_zero_of_natDegree_lt h, norm_zero, zero_mul]
      positivity

end EisensteinExpansion

open EisensteinExpansion in
/-- **The Eisenstein expansion at bounded different, polynomial form** (draft Lemma 2.4,
`lem:eisen`, intnorms.tex l.321–330). Suppose `∂(L/k) ≤ H`, and `G ∈ R[t]` has
`‖G(ϖ)‖ ≤ p^{-n}` and `G' ∈ p^n R[t]`. For any fixed `a, N` and all `n` large enough in terms
of `p, H, a, N`, `G ∈ (p^a, t^{Ne}) R[t]`. -/
theorem eisenstein_expansion_poly (p : ℕ) [Fact p.Prime] (H : ℝ) (a N : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L₀ : IntermediateField ℚ_[p] ℂ_[p], FiniteDimensional ℚ_[p] L₀ →
      (∀ x ∈ L₀, x ≠ 0 → ∃ m : ℤ, ‖x‖ = (p : ℝ) ^ m) →
      ∀ (P : ℂ_[p][X]) (ϖ : ℂ_[p]), P.Monic → 1 ≤ P.natDegree → (∀ i, P.coeff i ∈ L₀) →
        (∀ i < P.natDegree, ‖P.coeff i‖ < 1) → ‖P.coeff 0‖ = (p : ℝ)⁻¹ →
        P.eval ϖ = 0 → (p : ℝ) ^ (-H) ≤ ‖P.derivative.eval ϖ‖ →
      ∀ G : ℂ_[p][X], (∀ i, G.coeff i ∈ L₀ ∧ ‖G.coeff i‖ ≤ 1) →
        ‖G.eval ϖ‖ ≤ (p : ℝ) ^ (-(n : ℤ)) →
        (∀ i, ‖G.derivative.coeff i‖ ≤ (p : ℝ) ^ (-(n : ℤ))) →
        ∀ i < N * P.natDegree, ‖G.coeff i‖ ≤ (p : ℝ) ^ (-(a : ℤ)) := by
  classical
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  have hpi0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hpi1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1.le
  set J0 := N + a with hJ0
  set c : ℝ := max 1 ((p : ℝ) ^ H) with hc_def
  have hc1 : 1 ≤ c := le_max_left _ _
  set D : ℝ := c ^ J0 * p with hD_def
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc1) hp1.le
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  set C0 : ℝ := 1 + ∑ j ∈ Finset.range J0, ‖((j + 1 : ℕ) : ℂ_[p])‖⁻¹ with hC0_def
  have hC01 : 1 ≤ C0 := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hC00 : 0 ≤ C0 := zero_le_one.trans hC01
  set B : ℝ := p * D ^ J0 * C0 with hB_def
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt (B * (p : ℝ) ^ a) hp1
  refine ⟨n₀, fun n hn L₀ _ hL P ϖ hPm he hPL hPc hP0 hr hd G hG hGev hGder i hi ↦ ?_⟩
  -- Facts about `P` and `ϖ`.
  have hPc' : ∀ i < P.natDegree, ‖P.coeff i‖ ≤ (p : ℝ)⁻¹ := fun i hi ↦
    norm_le_inv_of_lt_one hL (hPL i) (hPc i hi)
  have hP1 : ∀ i, ‖P.coeff i‖ ≤ 1 := by
    intro i
    rcases lt_trichotomy i P.natDegree with h | h | h
    · exact (hPc' i h).trans hpi1
    · rw [h, hPm.coeff_natDegree, norm_one]
    · rw [coeff_eq_zero_of_natDegree_lt h, norm_zero]; exact zero_le_one
  have hPlifts : P ∈ lifts (intSubring L₀).subtype := lifts_of_coeff fun i ↦ ⟨hPL i, hP1 i⟩
  have hϖ := norm_root_pow hPm he hPc' hP0 hr
  have hϖ1 : ‖ϖ‖ ≤ 1 := by
    by_contra h
    have := one_lt_pow₀ (not_le.mp h) (by omega : P.natDegree ≠ 0)
    rw [hϖ] at this
    linarith [inv_lt_one_of_one_lt₀ hp1]
  have hdc : c⁻¹ ≤ ‖P.derivative.eval ϖ‖ := by
    refine (inv_anti₀ (Real.rpow_pos_of_pos hp0 H) (le_max_right _ _)).trans ?_
    rwa [← Real.rpow_neg hp0.le]
  set e := P.natDegree with he_def
  -- `G` is integral, and its Taylor coefficients at `ϖ` are small.
  have hGl : G ∈ lifts (intSubring L₀).subtype := lifts_of_coeff hG
  have hpow : (p : ℝ) ^ (-(n : ℤ)) = (p : ℝ)⁻¹ ^ n := by rw [zpow_neg, zpow_natCast, inv_pow]
  have hpn : 0 < (p : ℝ)⁻¹ ^ n := by positivity
  have hG0 : ‖(taylor ϖ G).coeff 0‖ ≤ (p : ℝ)⁻¹ ^ n := by
    rw [taylor_coeff_zero, ← hpow]; exact hGev
  have hGd : ∀ j, ‖((j + 1 : ℕ) : ℂ_[p]) * (taylor ϖ G).coeff (j + 1)‖ ≤ (p : ℝ)⁻¹ ^ n := by
    intro j
    rw [← taylor_derivative_coeff]
    exact norm_taylor_coeff_le hpn.le (fun k ↦ by rw [← hpow]; exact hGder k) hϖ1 j
  set ε₀ : ℝ := C0 * (p : ℝ)⁻¹ ^ n with hε₀_def
  have hε₀ : 0 ≤ ε₀ := by positivity
  have hGε : ∀ j ≤ J0, ‖(taylor ϖ G).coeff j‖ ≤ ε₀ := by
    intro j hj
    rcases j with _ | j
    · exact hG0.trans (le_mul_of_one_le_left hpn.le hC01)
    · have hne : ((j + 1 : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hnorm : 0 < ‖((j + 1 : ℕ) : ℂ_[p])‖ := norm_pos_iff.mpr hne
      have h1 := hGd j
      rw [norm_mul] at h1
      have hterm : ‖((j + 1 : ℕ) : ℂ_[p])‖⁻¹ ≤ C0 := by
        have : ‖((j + 1 : ℕ) : ℂ_[p])‖⁻¹ ≤
            ∑ k ∈ Finset.range J0, ‖((k + 1 : ℕ) : ℂ_[p])‖⁻¹ :=
          Finset.single_le_sum (f := fun k ↦ ‖((k + 1 : ℕ) : ℂ_[p])‖⁻¹)
            (fun k _ ↦ by positivity) (Finset.mem_range.mpr (by omega))
        linarith
      calc ‖(taylor ϖ G).coeff (j + 1)‖ = ‖((j + 1 : ℕ) : ℂ_[p])‖⁻¹ *
            (‖((j + 1 : ℕ) : ℂ_[p])‖ * ‖(taylor ϖ G).coeff (j + 1)‖) := by
            field_simp
        _ ≤ C0 * (p : ℝ)⁻¹ ^ n := mul_le_mul hterm h1 (by positivity) hC00
  -- The `P`-adic expansion of `G`.
  obtain ⟨Gs, hGs0, hGsS⟩ : ∃ Gs : ℕ → ℂ_[p][X], Gs 0 = G ∧ ∀ l, Gs (l + 1) = Gs l /ₘ P :=
    ⟨fun l ↦ (fun F ↦ F /ₘ P)^[l] G, rfl, fun l ↦ Function.iterate_succ_apply' _ _ _⟩
  have hiter : ∀ l ≤ J0, Gs l ∈ lifts (intSubring L₀).subtype ∧
      ∀ j ≤ J0 - l, ‖(taylor ϖ (Gs l)).coeff j‖ ≤ D ^ l * ε₀ := by
    intro l
    induction l with
    | zero =>
      intro _
      refine ⟨hGs0 ▸ hGl, fun j hj ↦ ?_⟩
      rw [hGs0, pow_zero, one_mul]
      exact hGε j (by omega)
    | succ l ih =>
      intro hl
      obtain ⟨hl1, hl2⟩ := ih (by omega)
      have hs := step_bound hL hPm he hPlifts hr hϖ hϖ1 hc1 hdc hl1 (J := J0 - l)
        (mul_nonneg (pow_nonneg hD0 _) hε₀) hl2
      refine ⟨hGsS l ▸ (lifts_divByMonic hl1 hPlifts hPm).1, fun j hj ↦ ?_⟩
      rw [hGsS]
      refine (hs.2 j (by omega)).trans ?_
      have : c ^ (J0 - l) ≤ c ^ J0 := pow_le_pow_right₀ hc1 (by omega)
      have h2 : 0 ≤ D ^ l * ε₀ := mul_nonneg (pow_nonneg hD0 _) hε₀
      calc c ^ (J0 - l) * p * (D ^ l * ε₀) ≤ c ^ J0 * p * (D ^ l * ε₀) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hp0.le) h2
        _ = D ^ (l + 1) * ε₀ := by rw [hD_def]; ring
  have hexp : ∀ m, G = ∑ l ∈ Finset.range m, (Gs l %ₘ P) * P ^ l + P ^ m * Gs m := by
    intro m
    induction m with
    | zero => simp [hGs0]
    | succ m ih =>
      rw [Finset.sum_range_succ, hGsS]
      have h := modByMonic_add_div (Gs m) P
      linear_combination ih - P ^ m * h
  -- Conclusion.
  have htarget : (p : ℝ) ^ (-(a : ℤ)) = (p : ℝ)⁻¹ ^ a := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  have hB : p * (D ^ J0 * ε₀) ≤ (p : ℝ)⁻¹ ^ a := by
    have hpn' : (p : ℝ) ^ n * (p : ℝ)⁻¹ ^ n = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hp0.ne', one_pow]
    have hpa' : (p : ℝ) ^ a * (p : ℝ)⁻¹ ^ a = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hp0.ne', one_pow]
    calc p * (D ^ J0 * ε₀) = (B * (p : ℝ) ^ a) * (p : ℝ)⁻¹ ^ n * (p : ℝ)⁻¹ ^ a := by
          rw [hB_def, hε₀_def]
          linear_combination (-(p * D ^ J0 * C0 * (p : ℝ)⁻¹ ^ n)) * hpa'
      _ ≤ (p : ℝ) ^ n * (p : ℝ)⁻¹ ^ n * (p : ℝ)⁻¹ ^ a := by
          gcongr
          exact hn₀.le.trans (pow_le_pow_right₀ hp1.le hn)
      _ = (p : ℝ)⁻¹ ^ a := by rw [hpn', one_mul]
  rw [hexp J0, coeff_add, finsetSum_coeff, htarget]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l hl ↦ ?_
    rw [Finset.mem_range] at hl
    obtain ⟨hl1, hl2⟩ := hiter l hl.le
    have hs := step_bound hL hPm he hPlifts hr hϖ hϖ1 hc1 hdc hl1 (J := J0 - l)
      (mul_nonneg (pow_nonneg hD0 _) hε₀) hl2
    refine (norm_coeff_mul_le (by positivity) hs.1
      (fun k ↦ (coeff_of_lifts (pow_mem hPlifts l) k).2) i).trans (le_trans ?_ hB)
    gcongr
  · obtain ⟨hl1, -⟩ := hiter J0 le_rfl
    refine (norm_coeff_pow_mul_le hPm he hPc' (fun k ↦ (coeff_of_lifts hl1 k).2) J0 i).trans ?_
    have : i / P.natDegree < N := (Nat.div_lt_iff_lt_mul (by rw [← he_def]; omega)).mpr hi
    exact pow_le_pow_of_le_one hpi0 hpi1 (by omega)

open EisensteinExpansion in
/-- **The Eisenstein expansion at bounded different** (draft Lemma 2.4, `lem:eisen`,
intnorms.tex l.321–330). Suppose `∂(L/k) ≤ H` and `G ∈ R[[t]]` satisfies `G(ϖ) = 0` and
`G' ∈ p^n R[[t]]`. For any fixed `a, N` and all `n` large enough in terms of `p, H, a, N`,
`G ∈ (p^a, t^{Ne}) R[[t]]`. -/
theorem eisenstein_expansion (p : ℕ) [Fact p.Prime] (H : ℝ) (a N : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L₀ : IntermediateField ℚ_[p] ℂ_[p], FiniteDimensional ℚ_[p] L₀ →
      (∀ x ∈ L₀, x ≠ 0 → ∃ m : ℤ, ‖x‖ = (p : ℝ) ^ m) →
      ∀ (P : ℂ_[p][X]) (ϖ : ℂ_[p]), P.Monic → 1 ≤ P.natDegree → (∀ i, P.coeff i ∈ L₀) →
        (∀ i < P.natDegree, ‖P.coeff i‖ < 1) → ‖P.coeff 0‖ = (p : ℝ)⁻¹ →
        P.eval ϖ = 0 → (p : ℝ) ^ (-H) ≤ ‖P.derivative.eval ϖ‖ →
      ∀ c : ℕ → ℂ_[p], (∀ i, c i ∈ L₀ ∧ ‖c i‖ ≤ 1) →
        HasSum (fun i ↦ c i * ϖ ^ i) 0 →
        (∀ i : ℕ, ‖((i + 1 : ℕ) : ℂ_[p]) * c (i + 1)‖ ≤ (p : ℝ) ^ (-(n : ℤ))) →
        ∀ i < N * P.natDegree, ‖c i‖ ≤ (p : ℝ) ^ (-(a : ℤ)) := by
  obtain ⟨n₀, hn₀⟩ := eisenstein_expansion_poly p H a N
  refine ⟨n₀, fun n hn L₀ hfin hL P ϖ hPm he hPL hPc hP0 hr hd c hc hsum hder i hi ↦ ?_⟩
  have hpi1 : (p : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hϖ := norm_root_pow hPm he
    (fun j hj ↦ norm_le_inv_of_lt_one hL (hPL j) (hPc j hj)) hP0 hr
  have hϖ1 : ‖ϖ‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg ϖ)
    (by omega : P.natDegree ≠ 0)).mp (hϖ.trans_le hpi1)
  -- Apply the polynomial form to the truncation `G` of the series.
  set M := (n + N) * P.natDegree with hM_def
  set G : ℂ_[p][X] := ∑ k ∈ Finset.range M, C (c k) * X ^ k with hG_def
  have hGc : ∀ k, G.coeff k = if k < M then c k else 0 := by
    intro k
    simp [hG_def]
  have hiM : i < M := by
    rw [hM_def]
    exact hi.trans_le (Nat.mul_le_mul_right _ (by omega))
  have hGi : G.coeff i = c i := by simp [hGc, hiM]
  rw [← hGi]
  refine hn₀ n hn L₀ hfin hL P ϖ hPm he hPL hPc hP0 hr hd G (fun k ↦ ?_) ?_ (fun k ↦ ?_) i hi
  · rw [hGc]
    split_ifs
    · exact hc k
    · exact ⟨L₀.zero_mem, by simp⟩
  · -- `G(ϖ)` is minus the tail of the series, which starts in degree `M = (n + N) e`.
    have hpow : (p : ℝ) ^ (-(n : ℤ)) = (p : ℝ)⁻¹ ^ n := by rw [zpow_neg, zpow_natCast, inv_pow]
    have heval : G.eval ϖ = ∑ k ∈ Finset.range M, c k * ϖ ^ k := by
      simp [hG_def, eval_finsetSum]
    have htail := (hasSum_nat_add_iff' M).mpr hsum
    rw [hpow, heval, ← neg_neg (∑ k ∈ Finset.range M, c k * ϖ ^ k), norm_neg, ← zero_sub,
      ← htail.tsum_eq]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun k ↦ ?_
    rw [norm_mul, norm_pow]
    calc ‖c (k + M)‖ * ‖ϖ‖ ^ (k + M) ≤ 1 * ‖ϖ‖ ^ M :=
          mul_le_mul (hc _).2 (pow_le_pow_of_le_one (norm_nonneg _) hϖ1 (by omega))
            (by positivity) zero_le_one
      _ = (p : ℝ)⁻¹ ^ (n + N) := by rw [one_mul, hM_def, pow_mul', hϖ]
      _ ≤ (p : ℝ)⁻¹ ^ n := pow_le_pow_of_le_one (by positivity) hpi1 (by omega)
  · rw [coeff_derivative, hGc]
    split_ifs
    · rw [mul_comm]
      exact_mod_cast hder k
    · rw [zero_mul, norm_zero]
      positivity

end SectionConjecture.PartI
