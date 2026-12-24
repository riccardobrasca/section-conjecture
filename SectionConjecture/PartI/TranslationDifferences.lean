import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.Algebra.OpenSubgroup
import SectionConjecture.PartI.IntegralMeasure

/-!
# Translation differences preserve nonvanishing

Draft §5, immediately after `eq:diffprod`. A translation fixing an integral
measure forces divisibility by the lengths of its orbits in every fiber of a
finite quotient. For a nonzero translation in a torsion-free `ℤ_p`-module,
refining the quotient makes these lengths divisible by arbitrarily high
powers of `p`. This contradicts the finite order of a nonzero measure.
-/

namespace SectionConjecture.PartI.IntegralMeasure

/-- If a group-ring element is invariant under right translation by an element of
the kernel, its pushforward coefficients are divisible by the order of that element.
The fibers are unions of left cosets of the generated cyclic subgroup
(`splitglobal.tex`, equation `eq:diffprod`). -/
theorem orderOf_dvd_coeff_mapDomain_of_mul_single_eq
    {R G H : Type*} [CommSemiring R] [Group G] [Finite G] [Group H]
    (f : G →* H) (b : G) (ν : MonoidAlgebra R G)
    (hb : f b = 1) (hν : ν * MonoidAlgebra.single b 1 = ν) (h : H) :
    (orderOf b : R) ∣ (MonoidAlgebra.mapDomain f ν).coeff h := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let stabilizer : Subgroup G := {
    carrier := {a | ∀ x, ν.coeff (x * a) = ν.coeff x},
    one_mem' := fun x ↦ by simp,
    mul_mem' := fun ha ha' x ↦ by rw [← mul_assoc, ha', ha],
    inv_mem' := fun {a} ha x ↦ by simpa using (ha (x * a⁻¹)).symm }
  let S := Subgroup.zpowers b
  have hS : S ≤ stabilizer := Subgroup.zpowers_le.mpr (fun x ↦ by
    simpa only [MonoidAlgebra.coeff_mul_single_mul, mul_one] using
      (congrArg (fun μ : MonoidAlgebra R G ↦ μ.coeff (x * b)) hν).symm)
  have hker : S ≤ f.ker := Subgroup.zpowers_le.mpr (MonoidHom.mem_ker.mpr hb)
  let q : G → G ⧸ S := QuotientGroup.mk
  let weight (x : G) : R := if f x = h then ν.coeff x else 0
  let : Fintype (G ⧸ S) := Fintype.ofFinite (G ⧸ S)
  have hsum : (MonoidAlgebra.mapDomain f ν).coeff h = ∑ x, weight x := by
    change Finsupp.mapDomain f ν.coeff h = _
    rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.single_apply, weight]
  have hcard : Fintype.card S = orderOf b := Fintype.card_zpowers
  have hfiber (c : G ⧸ S) : (∑ x : {x // q x = c}, weight x) =
      (orderOf b : R) * weight c.out := by
    let e : S ≃ {x // q x = c} := {
      toFun a := ⟨c.out * a, (QuotientGroup.mk_mul_of_mem c.out a.prop).trans
        (QuotientGroup.out_eq' c)⟩,
      invFun x := ⟨c.out⁻¹ * x, QuotientGroup.eq.mp
        ((QuotientGroup.out_eq' c).trans x.prop.symm)⟩,
      left_inv := fun a ↦ Subtype.ext (by simp),
      right_inv := fun x ↦ Subtype.ext (by simp) }
    rw [← e.sum_comp (fun x ↦ weight x)]
    have he (a : S) : weight (e a) = weight c.out := by
      change weight (c.out * a) = _
      have hcoeff : ν.coeff (c.out * a) = ν.coeff c.out := hS a.prop c.out
      simp only [weight, map_mul, MonoidHom.mem_ker.mp (hker a.prop), mul_one, hcoeff]
    simp only [he, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  refine ⟨∑ c : G ⧸ S, weight c.out, ?_⟩
  rw [hsum, ← Fintype.sum_fiberwise q weight, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ hfiber c

open TauCeti
open TauCeti.completedGroupAlgebra (of proj)

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ]
  {p : ℕ} [Fact p.Prime]

/-- At every finite level, refine the level so the subgroup of translations
acting trivially downstairs contains an element of order divisible by any given
power of `p`. The two assumptions say that the cyclic group is infinite and its
finite images are `p`-groups. Draft §5, immediately after `eq:diffprod`. -/
theorem exists_deeper_translation (a : Γ) (hinf : ∀ i : ℕ, a ^ (p ^ i) ≠ 1)
    (hpro : ∀ U : OpenNormalSubgroup Γ, ∃ i : ℕ, a ^ (p ^ i) ∈ U)
    (U : OpenNormalSubgroup Γ) (n : ℕ) :
    ∃ V : OpenNormalSubgroup Γ, V ≤ U ∧ ∃ m : ℕ, a ^ m ∈ U ∧
      p ^ n ∣ orderOf (QuotientGroup.mk' V.toSubgroup (a ^ m)) := by
  obtain ⟨i, hi⟩ := hpro U
  have hex : ∃ T : OpenNormalSubgroup Γ, a ^ (p ^ (i + n)) ∉ T := by
    by_contra! h
    exact hinf (i + n) (Subgroup.eq_one_of_mem_iInf_openNormalSubgroup h)
  obtain ⟨T, hT⟩ := hex
  let V := T ⊓ U
  let q := QuotientGroup.mk' V.toSubgroup
  refine ⟨V, inf_le_right, p ^ i, hi, ?_⟩
  obtain ⟨j, hj⟩ := hpro V
  have hv : q (a ^ (p ^ j)) = 1 := (QuotientGroup.eq_one_iff _).mpr hj
  have hb : q (a ^ (p ^ i)) ^ (p ^ j) = 1 := by
    rw [← map_pow, ← pow_mul, Nat.mul_comm, pow_mul, map_pow, hv, one_pow]
  obtain ⟨l, _, hl⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
    (orderOf_dvd_of_pow_eq_one hb)
  change p ^ n ∣ orderOf (q (a ^ (p ^ i)))
  rw [hl]
  apply pow_dvd_pow
  by_contra! hn
  have he : q (a ^ (p ^ i)) ^ (p ^ n) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (hl ▸ pow_dvd_pow p hn.le)
  rw [← map_pow, ← pow_mul, ← pow_add] at he
  exact hT ((show V ≤ T from inf_le_left) ((QuotientGroup.eq_one_iff _).mp he))

/-- No nonzero integral measure can be invariant by a translation of infinite
order whose images in the finite quotients have `p`-power order. This is the
orbit argument of draft §5, immediately after `eq:diffprod`. -/
theorem mul_sub_one_ne_zero_of_pro_p (μ : IntegralMeasure p Γ) (hμ : μ ≠ 0)
    (a : Γ) (hinf : ∀ i : ℕ, a ^ (p ^ i) ≠ 1)
    (hpro : ∀ U : OpenNormalSubgroup Γ, ∃ i : ℕ, a ^ (p ^ i) ∈ U) :
    μ * (of ℤ_[p] Γ a - 1) ≠ 0 := by
  intro h
  rw [mul_sub, mul_one, sub_eq_zero] at h
  have hpow (m : ℕ) : μ * of ℤ_[p] Γ (a ^ m) = μ := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, map_mul, ← mul_assoc, ih, h]
  let n := μ.padicOrder hμ + 1
  obtain ⟨ν, hν⟩ := (exists_smul_iff_dvd_coeff μ
    (pow_ne_zero n (NeZero.ne (p : ℤ_[p])))).mpr (by
      intro U g
      obtain ⟨V, hVU, m, hm, hd⟩ := exists_deeper_translation a hinf hpro U n
      let f : (Γ ⧸ V.toSubgroup) →* Γ ⧸ U.toSubgroup := QuotientGroup.mapOfLE hVU
      let b := QuotientGroup.mk' V.toSubgroup (a ^ m)
      have hb : f b = 1 := (QuotientGroup.eq_one_iff _).mpr hm
      have hinv := congrArg (proj ℤ_[p] Γ V) (hpow m)
      rw [map_mul, completedGroupAlgebra.proj_of] at hinv
      have hdiv := orderOf_dvd_coeff_mapDomain_of_mul_single_eq f b
        (proj ℤ_[p] Γ V μ) hb hinv g
      have hpd : (p : ℤ_[p]) ^ n ∣ (orderOf b : ℤ_[p]) := by
        rw [← Nat.cast_pow]
        exact Nat.cast_dvd_cast hd
      rw [← completedGroupAlgebra.mapDomain_mapOfLE_proj hVU μ]
      exact hpd.trans hdiv)
  exact (Nat.not_succ_le_self _) (μ.le_padicOrder hμ hν)



open Filter
open scoped Topology

/-- A nonzero translation from a torsion-free `ℤ_p`-module has infinite order,
and some `p`-power lies in every open normal subgroup of the ambient group.
These are the two translation properties used in draft §5 after `eq:diffprod`. -/
theorem translation_pow_conditions {p : ℕ} [Fact p.Prime]
    {T Γ : Type*} [AddCommGroup T] [Module ℤ_[p] T] [Module.IsTorsionFree ℤ_[p] T]
    [TopologicalSpace T] [ContinuousSMul ℤ_[p] T] [Group Γ] [TopologicalSpace Γ]
    (ι : Multiplicative T →* Γ) (hι : Function.Injective ι) (hc : Continuous ι)
    {t : T} (ht : t ≠ 0) :
    let a := ι (Multiplicative.ofAdd t)
    (∀ i : ℕ, a ^ (p ^ i) ≠ 1) ∧
      ∀ U : OpenNormalSubgroup Γ, ∃ i : ℕ, a ^ (p ^ i) ∈ U := by
  intro a
  have ha (i : ℕ) : a ^ (p ^ i) = ι (Multiplicative.ofAdd ((p : ℤ_[p]) ^ i • t)) := by
    rw [← Nat.cast_pow (α := ℤ_[p]), Nat.cast_smul_eq_nsmul, ofAdd_nsmul, map_pow]
  constructor
  · intro i hi
    rw [ha, ← map_one ι] at hi
    exact smul_ne_zero (pow_ne_zero i (NeZero.ne (p : ℤ_[p]))) ht
      (congrArg Multiplicative.toAdd (hι hi))
  · have hp : ‖(p : ℤ_[p])‖ < 1 := by
      rw [PadicInt.norm_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    have hlimT : Tendsto (fun i : ℕ ↦ (p : ℤ_[p]) ^ i • t) atTop (𝓝 (0 : T)) := by
      simpa only [zero_smul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp).smul_const t
    have hlim : Tendsto (fun i : ℕ ↦ a ^ (p ^ i)) atTop (𝓝 1) := by
      have h := ((hc.comp continuous_ofAdd).tendsto (0 : T)).comp hlimT
      change Tendsto (fun i : ℕ ↦ ι (Multiplicative.ofAdd ((p : ℤ_[p]) ^ i • t)))
        atTop (𝓝 (ι (1 : Multiplicative T))) at h
      rw [map_one] at h
      simpa only [ha] using h
    intro U
    exact (hlim.eventually (U.isOpen.eventually_mem U.one_mem)).exists

end SectionConjecture.PartI.IntegralMeasure

namespace SectionConjecture.PartI.IntegralMeasure
open TauCeti
open TauCeti.completedGroupAlgebra (of)

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ]
  {p : ℕ} [Fact p.Prime] {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]
  [Module.IsTorsionFree ℤ_[p] T] [TopologicalSpace T] [ContinuousSMul ℤ_[p] T]
  (ι : Multiplicative T →* Γ) (hι : Function.Injective ι) (hc : Continuous ι)

include hι hc in
/-- Right multiplication by a nonzero translation difference in draft §5,
`eq:diffprod`, preserves nonzero integral measures. -/
theorem mul_translation_sub_one_ne_zero (μ : IntegralMeasure p Γ) (hμ : μ ≠ 0)
    {t : T} (ht : t ≠ 0) :
    μ * (of ℤ_[p] Γ (ι (Multiplicative.ofAdd t)) - 1) ≠ 0 := by
  obtain ⟨hinf, hpro⟩ := translation_pow_conditions (p := p) ι hι hc ht
  exact mul_sub_one_ne_zero_of_pro_p μ hμ _ hinf hpro

include hι hc in
/-- The nonvanishing of `μ'` in draft §5, `eq:diffprod`. This holds for
every ordering of the chosen nonzero translations. -/
theorem mul_translation_differences_ne_zero (μ : IntegralMeasure p Γ) (hμ : μ ≠ 0)
    (ts : List T) (hts : ∀ t ∈ ts, t ≠ 0) :
    μ * (ts.map fun t ↦ of ℤ_[p] Γ (ι (Multiplicative.ofAdd t)) - 1).prod ≠ 0 := by
  induction ts generalizing μ with
  | nil => simpa
  | cons t ts ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc]
    exact ih _ (mul_translation_sub_one_ne_zero ι hι hc μ hμ (hts t (by simp)))
      (fun a ha ↦ hts a (List.mem_cons_of_mem _ ha))

end SectionConjecture.PartI.IntegralMeasure
