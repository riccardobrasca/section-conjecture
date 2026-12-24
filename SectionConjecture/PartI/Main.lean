import Mathlib.GroupTheory.Abelianization.Finite
import Mathlib.RingTheory.Localization.BaseChange
import SectionConjecture.AbelianVarieties.Tate
import SectionConjecture.AbelianVarieties.Local.Recurrence
import SectionConjecture.Curves.GenusComparison
import SectionConjecture.Curves.Hurwitz
import SectionConjecture.Inputs.OpenAI
import SectionConjecture.Inputs.Classical
import SectionConjecture.LogBound.Kummer.Constants
import SectionConjecture.LogBound.Statement
import SectionConjecture.NumberField.OddDecomposition
import SectionConjecture.PartI.Avoid
import SectionConjecture.PartI.ConstantGenus
import SectionConjecture.PartI.FiniteLogTest
import SectionConjecture.PartI.Pic0FG
import SectionConjecture.PartI.PointKummer
import SectionConjecture.PartI.PointSection
import SectionConjecture.PartI.GeometricBaseChange
import SectionConjecture.PartI.PointedRestriction
import SectionConjecture.PartI.GeometricRestriction
import SectionConjecture.PartI.InertiaLift
import SectionConjecture.PartI.FreeEtale
import SectionConjecture.PartI.LocalConstants
import SectionConjecture.PartI.Restriction
import SectionConjecture.PartI.SplitAvoidance
import SectionConjecture.PartI.JointLogs
import SectionConjecture.PartI.GeometricValues
import SectionConjecture.PartI.OmissionLevel
import SectionConjecture.PartI.CompleteSplit
import SectionConjecture.PartI.MarkedTuple
import SectionConjecture.PartI.TowerSpace
import SectionConjecture.PartI.MarkedTests
import SectionConjecture.PartI.MarkedComparison
import SectionConjecture.PartI.AbelPoint
import SectionConjecture.PartI.PointField
import SectionConjecture.PartI.AbelBaseChange
import SectionConjecture.PartI.LocalTower
import SectionConjecture.PartI.UnramifiedRadicals
import SectionConjecture.PartI.RadicalDivisor
import SectionConjecture.PartI.GenericAbel
import SectionConjecture.PartI.AbelRigidity
import SectionConjecture.PartI.IntrinsicDivisor
import SectionConjecture.PartI.KummerCriterion
import SectionConjecture.PartI.ForgetCentreReduction
import SectionConjecture.NumberField.SplitCompletely

/-!
# Part I: from the logarithm bound (L) to the section conjecture (draft §§2–9)

The deduction of draft Thm 1.1 (`thm:main6`) from (L) (Thm 1.2, `thm:as6`) and the
openai/math inputs. The chain is: Thm 5.1 → Props 7.2 and 7.4 → Thm 7.5 → Criterion 6.1
→ Prop 9.1 → Cor 9.4 → Thm 1.1. See `blueprint/PartI.md`.
-/

namespace SectionConjecture

/-- **Point sections exist.** A rational place `P` has a point section. The decomposition group
of a place `W` of `Ω` over `P` maps onto `G_K`, with kernel the inertia group of `W` (the
residue field of `W` is `K̄`, that of `P` is `K`). Inertia dies in `π₁`, so lifting into the
decomposition group gives a continuous splitting. This is the definition of the point map
`X(K) → 𝒮(X/K)` in draft §1 (see Stix, *Rational points and arithmetic of fundamental
groups*, LNM 2054). -/
theorem exists_pointSection_of_isRational (K : Type) [Field K] [NumberField K] (F : Type)
    [Field F] [Algebra K F] (hF : IsCurveFunctionField K F) (P : Place K F)
    (hP : P.IsRational) : ∃ s : GaloisSection K F, IsPointSection K F P s :=
  exists_pointSection K F hP

/-- **Injectivity of the point map.** A Galois section is a point section for at most one
rational place. Draft Cor 9.4 (`cor:full`), last sentence: "Injectivity follows by Abel
embedding and Kummer theory on the finitely generated Mordell–Weil group." Kummer theory
makes the class of `P - Q` divisible by every `N` in `Pic⁰(F/K)`
(`exists_sub_nsmul_mem_principals_of_isPointSection`), which is finitely generated since `F/K`
has a rational place (`Divisor.fg_pic0_of_isRational`), so `P - Q` is principal. In positive
genus this forces `P = Q` (`Place.eq_of_ord_eq_single_sub_single`). -/
theorem pointSection_injective (ci : ClassicalInputs) (K : Type) [Field K] [NumberField K]
    (F : Type) [Field F] [Algebra K F] (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (s : GaloisSection K F) (P Q : Place K F) (hP : P.IsRational) (hQ : Q.IsRational)
    (hsP : IsPointSection K F P s) (hsQ : IsPointSection K F Q s) : P = Q := by
  classical
  have hP' : P.degree = 1 := hP
  have hQ' : Q.degree = 1 := hQ
  have hD : (Finsupp.single P 1 - Finsupp.single Q 1 : Divisor K F).deg = 0 := by
    rw [← Divisor.degHom_apply, map_sub, Divisor.degHom_apply, Divisor.degHom_apply,
      Divisor.deg_single, Divisor.deg_single, hP', hQ', sub_self]
  -- Kummer theory and Mordell–Weil: `P - Q` is principal.
  obtain ⟨u, -, hu⟩ := Divisor.mem_principals_of_forall_exists_sub_nsmul_mem hF
    (Divisor.fg_pic0_of_isRational hF hQ) hD fun N hN =>
      exists_sub_nsmul_mem_principals_of_isPointSection hF s hP hQ hsP hsQ N hN
  -- A function with divisor `P - Q` forces `P = Q` in positive genus.
  refine Place.eq_of_ord_eq_single_sub_single hF (by omega) hQ (u := u) fun R => ?_
  rw [← hu, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp only [eq_comm]

section Surjectivity

open _root_.ValuationSubring
open scoped Pointwise

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- The representative condition on a section makes it a right inverse of restriction. -/
theorem GaloisSection.pi1Res_apply (s : GaloisSection K F) (g : GK K F) :
    pi1Res K F (s.toHom g) = g := by
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (s.toHom g)
  rw [← hσ]
  exact s.isSection g σ hσ

/-- At each prolongation to `K̄` of an odd finite place, one geometric conjugator works
on the entire decomposition group. The conjugator may depend on the prolongation. -/
def GaloisSection.LocallyConjugateAtOddPlaces (s t : GaloisSection K F) : Prop :=
  ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
    ∃ a ∈ (pi1Res K F).ker, ∀ g ∈ decompositionSubgroup K V,
      a * t.toHom g * a⁻¹ = s.toHom g

/-- The subgroup of the cover pointed by `s` in draft Cor 9.4 (`cor:full`).
We take the geometric subgroup `D = Δ ∩ U`, which is normal in the arithmetic group. -/
noncomputable def GaloisSection.pointedSubgroup (s : GaloisSection K F)
    (U : OpenNormalSubgroup (Pi1 K F)) : Subgroup (Pi1 K F) :=
  (pi1Res K F).ker ⊓ U.toSubgroup ⊔ s.toHom.toMonoidHom.range

/-! ### Geometric conjugation and local conjugacy -/

/-- Global geometric conjugation of `t` preserves local conjugacy with `s`. -/
theorem GaloisSection.LocallyConjugateAtOddPlaces.of_conj {s t t' : GaloisSection K F}
    (h : s.LocallyConjugateAtOddPlaces t) {c : Pi1 K F} (hc : c ∈ (pi1Res K F).ker)
    (htt' : ∀ g, c * t.toHom g * c⁻¹ = t'.toHom g) : s.LocallyConjugateAtOddPlaces t' := by
  intro V hV
  obtain ⟨a, ha, hag⟩ := h V hV
  refine ⟨a * c⁻¹, mul_mem ha (inv_mem hc), fun g hg => ?_⟩
  rw [← htt', ← hag g hg]
  group

/-- **Changing the prolongation.** A geometric conjugator `b` at `V` gives the geometric
conjugator `s(γ) b t(γ)⁻¹` at `γ V`. See `blueprint/PartI.md`, "Diagonal local marks", last
paragraph (draft Cor 9.4, `cor:full`). -/
theorem GaloisSection.exists_conj_decompositionSubgroup_smul {s t : GaloisSection K F}
    {V : ValuationSubring (Kbar K F)} {b : Pi1 K F} (hb : b ∈ (pi1Res K F).ker)
    (h : ∀ g ∈ decompositionSubgroup K V, b * t.toHom g * b⁻¹ = s.toHom g) (γ : GK K F) :
    ∃ b' ∈ (pi1Res K F).ker, ∀ g ∈ decompositionSubgroup K (γ • V),
      b' * t.toHom g * b'⁻¹ = s.toHom g := by
  refine ⟨s.toHom γ * b * (t.toHom γ)⁻¹, ?_, fun g hg => ?_⟩
  · rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hb,
      s.pi1Res_apply, t.pi1Res_apply, mul_one, mul_inv_cancel]
  · have hg' : γ⁻¹ * g * γ ∈ decompositionSubgroup K V := by
      have hg0 : g • γ • V = γ • V := MulAction.mem_stabilizer_iff.mp hg
      refine MulAction.mem_stabilizer_iff.mpr ?_
      rw [mul_smul, mul_smul, hg0, inv_smul_smul]
    have := h _ hg'
    rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv] at this
    calc s.toHom γ * b * (t.toHom γ)⁻¹ * t.toHom g * (s.toHom γ * b * (t.toHom γ)⁻¹)⁻¹
        = s.toHom γ * (b * ((t.toHom γ)⁻¹ * t.toHom g * t.toHom γ) * b⁻¹) *
            (s.toHom γ)⁻¹ := by group
      _ = s.toHom γ * ((s.toHom γ)⁻¹ * s.toHom g * s.toHom γ) * (s.toHom γ)⁻¹ := by
          rw [this]
      _ = s.toHom g := by group

/-! ### Point sections of one rational place are geometrically conjugate -/

/-- For `W` over `P`, an element of `F` lies in `m_W` exactly when it lies in `m_P`. -/
theorem valuation_lt_one_iff_of_liesOver {P : Place K F} {W : ValuationSubring (Ω F)}
    (hW : LiesOver K F W P) (a : F) :
    W.valuation (algebraMap F (Ω F) a) < 1 ↔ a ∈ P.maxSubmodule := by
  refine ⟨fun h => ?_, valuation_lt_one_of_mem_maxSubmodule hW⟩
  by_cases ha0 : a = 0
  · exact .inl ha0
  rcases (valuation_le_one_iff_of_liesOver hW a).mp h.le with h1 | h1
  · exact .inl h1
  refine .inr (lt_of_le_of_ne h1 fun h0 => ?_)
  have hinv : a⁻¹ ∈ P.valuationSubring := .inr (by rw [P.ord_inv ha0, ← h0, neg_zero])
  rw [← valuation_le_one_iff_of_liesOver hW, map_inv₀, map_inv₀] at hinv
  have hv0 : W.valuation (algebraMap F (Ω F) a) ≠ 0 := by
    rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap F (Ω F)).injective]
    exact ha0
  exact not_lt.mpr ((inv_le_one₀ (zero_lt_iff.mpr hv0)).mp hinv) h

/-- **Conjugacy of prolongations.** `Gal(Ω/F)` acts transitively on the places of `Ω` over a
place `P` of `F/K`. We apply Mathlib's profinite transitivity theorem
(`Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite`) to the centers in
`omegaIntegers P`; a place over `P` is the localization at its center
(`exists_denominator`). -/
theorem exists_smul_eq_of_liesOver_of_charZero [CharZero K] {P : Place K F}
    {W W' : ValuationSubring (Ω F)} (hW : LiesOver K F W P) (hW' : LiesOver K F W' P) :
    ∃ ρ : Gal(Ω F / F), ρ • W = W' := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  set B := P.omegaIntegers
  set A := P.valuationSubring
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have : ContinuousSMul Gal(Ω F / F) B := ⟨continuous_prod_of_discrete_right.mpr fun b =>
    (IsLocallyConstant.desc (fun σ : Gal(Ω F / F) => σ • b) Subtype.val
      (isLocallyConstant_apply (b : Ω F)) Subtype.val_injective).continuous⟩
  have : Algebra.IsInvariant A B Gal(Ω F / F) := ⟨fun b hb => by
    have hfix : (b : Ω F) ∈ (⊥ : IntermediateField F (Ω F)) :=
      (InfiniteGalois.mem_bot_iff_fixed _).mpr fun σ => congrArg Subtype.val (hb σ)
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp hfix
    have hyA : y ∈ A := (hW y).mp (hy ▸ b.2 W hW.below)
    exact ⟨⟨y, hyA⟩, Subtype.ext hy⟩⟩
  -- a place over `P` is determined by its center in `B`
  have key : ∀ {W₁ W₂ : ValuationSubring (Ω F)}, LiesOver K F W₁ P → LiesOver K F W₂ P →
      ∀ ρ : Gal(Ω F / F), (∀ b : B, W₂.valuation (ρ b) < 1 → W₁.valuation (b : Ω F) < 1) →
        ∀ y ∈ W₁, ρ y ∈ W₂ := by
    intro W₁ W₂ h₁ h₂ ρ hρ y hy
    obtain ⟨s, hs1, hs⟩ := exists_denominator h₁ hy
    have hsB : s ∈ B := fun V hV => (hs V hV).1
    have hsyB : s * y ∈ B := fun V hV => (hs V hV).2
    have hρs : W₂.valuation (ρ s) = 1 := by
      refine le_antisymm ((W₂.valuation_le_one_iff _).mpr
        (smul_mem_omegaIntegers ρ hsB W₂ h₂.below)) (not_lt.mp fun hlt => ?_)
      exact (ne_of_lt (hρ ⟨s, hsB⟩ hlt)) hs1
    have h2 : W₂.valuation (ρ (s * y)) ≤ 1 :=
      (W₂.valuation_le_one_iff _).mpr (smul_mem_omegaIntegers ρ hsyB W₂ h₂.below)
    rw [map_mul, map_mul, hρs, one_mul] at h2
    exact (W₂.valuation_le_one_iff _).mp h2
  have hBW : B ≤ W.toSubring := fun b hb => hb W hW.below
  have hBW' : B ≤ W'.toSubring := fun b hb => hb W' hW'.below
  let Q : Ideal B := (IsLocalRing.maximalIdeal W).comap (Subring.inclusion hBW)
  let Q' : Ideal B := (IsLocalRing.maximalIdeal W').comap (Subring.inclusion hBW')
  have hQ : ∀ b : B, b ∈ Q ↔ W.valuation (b : Ω F) < 1 := fun b =>
    W.valuation_lt_one_iff (Subring.inclusion hBW b)
  have hQ' : ∀ b : B, b ∈ Q' ↔ W'.valuation (b : Ω F) < 1 := fun b =>
    W'.valuation_lt_one_iff (Subring.inclusion hBW' b)
  have hunder : Q.under A = Q'.under A := by
    ext a
    change algebraMap A B a ∈ Q ↔ algebraMap A B a ∈ Q'
    rw [hQ, hQ', coe_algebraMap_omegaIntegers,
      valuation_lt_one_iff_of_liesOver hW, valuation_lt_one_iff_of_liesOver hW']
  obtain ⟨ρ, hρ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (G := Gal(Ω F / F)) Q Q' hunder
  have h1 : ∀ y ∈ W, ρ y ∈ W' := key hW hW' ρ fun b hb => by
    have hmem : ρ • b ∈ Q' := (hQ' _).mpr hb
    rw [hρ, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul] at hmem
    exact (hQ b).mp hmem
  have h2 : ∀ y ∈ W', ρ⁻¹ y ∈ W := key hW' hW ρ⁻¹ fun b hb => by
    have hmem : ρ⁻¹ • b ∈ Q := (hQ _).mpr hb
    rw [← inv_inv ρ, ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, ← hρ] at hmem
    exact (hQ' b).mp hmem
  refine ⟨ρ, ?_⟩
  ext y
  rw [mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def]
  constructor
  · intro hy
    have := h1 _ hy
    rwa [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] at this
  · exact h2 y

/-- Over a number field, any two prolongations of a place of `F/K` are conjugate. -/
theorem exists_smul_eq_of_liesOver [NumberField K] {P : Place K F}
    {W W' : ValuationSubring (Ω F)} (hW : LiesOver K F W P) (hW' : LiesOver K F W' P) :
    ∃ ρ : Gal(Ω F / F), ρ • W = W' :=
  exists_smul_eq_of_liesOver_of_charZero hW hW'

/-- **Point sections of a rational place form one `Δ_X`-conjugacy class.** The places of `Ω`
over `P` are conjugate, the conjugating element can be taken to act trivially on `K̄`
(`exists_mem_decompositionSubgroup_res_eq_of_charZero`), and a section with values in the image of a
decomposition group is unique, since its kernel on `K̄` lies in the inertia kernel
(`mem_inertiaKernel_of_res_eq_one`). Draft §1, definition of the point map. -/
theorem IsPointSection.exists_conj_of_charZero [CharZero K] {P : Place K F} (hP : P.IsRational)
    {t t' : GaloisSection K F} (ht : IsPointSection K F P t) (ht' : IsPointSection K F P t') :
    ∃ c ∈ (pi1Res K F).ker, ∀ g, c * t.toHom g * c⁻¹ = t'.toHom g := by
  obtain ⟨W, hW, htW⟩ := ht
  obtain ⟨W', hW', htW'⟩ := ht'
  obtain ⟨ρ, hρ⟩ := exists_smul_eq_of_liesOver_of_charZero hW hW'
  obtain ⟨ρ', hρW, hres⟩ : ∃ ρ' : Gal(Ω F / F), ρ' • W = W' ∧ res K F ρ' = 1 := by
    obtain ⟨τ, hτ, hτres⟩ :=
      exists_mem_decompositionSubgroup_res_eq_of_charZero hP hW (res K F ρ)⁻¹
    refine ⟨ρ * τ, ?_, ?_⟩
    · rw [mul_smul, MulAction.mem_stabilizer_iff.mp hτ, hρ]
    · rw [map_mul, hτres, mul_inv_cancel]
  refine ⟨(ρ' : Pi1 K F), MonoidHom.mem_ker.mpr hres, fun g => ?_⟩
  obtain ⟨σ, hσ, hσt⟩ := htW g
  obtain ⟨σ', hσ', hσt'⟩ := htW' g
  have hσg : res K F σ = g := t.isSection g σ hσt
  have hσg' : res K F σ' = g := t'.isSection g σ' hσt'
  set ψ := ρ' * σ * ρ'⁻¹
  have hψ : ψ ∈ decompositionSubgroup F W' := by
    refine MulAction.mem_stabilizer_iff.mpr ?_
    rw [← hρW, mul_smul, mul_smul, inv_smul_smul, MulAction.mem_stabilizer_iff.mp hσ]
  have hk : ψ⁻¹ * σ' ∈ inertiaKernel K F := by
    refine mem_inertiaKernel_of_res_eq_one hP hW' (mul_mem (inv_mem hψ) hσ') ?_
    simp only [ψ, map_mul, map_inv, hres, hσg, hσg']
    group
  rw [← hσt, ← hσt', ← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
  exact QuotientGroup.eq.mpr hk

/-- Over a number field, two sections of the same rational place are geometrically conjugate. -/
theorem IsPointSection.exists_conj [NumberField K] {P : Place K F} (hP : P.IsRational)
    {t t' : GaloisSection K F} (ht : IsPointSection K F P t) (ht' : IsPointSection K F P t') :
    ∃ c ∈ (pi1Res K F).ker, ∀ g, c * t.toHom g * c⁻¹ = t'.toHom g :=
  ht.exists_conj_of_charZero hP ht'

/-- Transport a point section by translating the valuation subring above its place. -/
theorem IsPointSection.of_conjugate {P : Place K F} {s t : GaloisSection K F}
    (ht : IsPointSection K F P t) {a : Pi1 K F}
    (h : ∀ g, a * t.toHom g * a⁻¹ = s.toHom g) : IsPointSection K F P s := by
  obtain ⟨W, hW, htW⟩ := ht
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective a
  refine ⟨σ • W, fun x => ?_, fun g => ?_⟩
  · rw [mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def, AlgEquiv.commutes]
    exact hW x
  · obtain ⟨τ, hτ, he⟩ := htW g
    refine ⟨σ * τ * σ⁻¹, ?_, ?_⟩
    · rw [decompositionSubgroup, MulAction.stabilizer_smul_eq_stabilizer_map_conj]
      exact ⟨τ, hτ, rfl⟩
    · rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, he]
      exact h g

/-! ### Local point tests on the curve and its pointed covers -/

/-- **Local Kummer injectivity** for the Abel tests of draft Lemma 9.3 (`lem:fibre`) and
Cor 9.4 (`cor:full`). After geometric conjugation the sections agree modulo the closed
geometric commutator subgroup, so the class of `R - S` is divisible by every positive
integer. It therefore lies in every finite-index subgroup of the local Jacobian.
Arbitrarily small such subgroups force the class to vanish, and positive genus then
gives `R = S`. -/
theorem eq_of_local_pointSections_conj_mod_commutator (p : ℕ) [Fact p.Prime]
    {k : Type} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    {L : Type} [Field L] [Algebra k L] (hL : IsCurveFunctionField k L) (hg : 2 ≤ genus k L)
    {R S : Place k L} (hR : R.IsRational) (hS : S.IsRational)
    {u v : GaloisSection k L} (hu : IsPointSection k L R u) (hv : IsPointSection k L S v)
    (h : ∃ c ∈ (pi1Res k L).ker, ∀ g, c * u.toHom g * c⁻¹ * (v.toHom g)⁻¹ ∈
      (⁅(pi1Res k L).ker, (pi1Res k L).ker⁆ : Subgroup (Pi1 k L)).topologicalClosure) :
    R = S := by
  classical
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  obtain ⟨c, hc, h⟩ := h
  let s : GaloisSection k L :=
    { toHom :=
        { toMonoidHom := (MulAut.conj c).toMonoidHom.comp u.toHom.toMonoidHom
          continuous_toFun := (continuous_const.mul u.toHom.continuous).mul continuous_const }
      isSection := by
        intro g σ hσ
        change (σ : Pi1 k L) = c * u.toHom g * c⁻¹ at hσ
        change pi1Res k L (σ : Pi1 k L) = g
        rw [hσ, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hc, u.pi1Res_apply,
          one_mul, inv_one, mul_one] }
  have hs : IsPointSection k L R s := hu.of_conjugate (a := c) fun _ => rfl
  obtain ⟨f, -, hf⟩ := PointKummer.principal_of_sections_mod_commutator hL hR hS hs hv
    (pi1Res k L).ker (fun _ hσ => hσ) h (AV.Local.eq_zero_of_forall_nsmul p)
  refine Place.eq_of_principal_difference hL (by omega) hS (u := f) fun T => ?_
  rw [← hf, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp only [eq_comm]

/-- A curve over a finite extension of `ℚ_p` with comparison maps to the global groups.
The images of the local Galois group and the geometric fundamental group are `B` and `D`. -/
structure LocalCurve (B : Subgroup (GK K F)) (D : Subgroup (Pi1 K F)) where
  p : ℕ
  [prime : Fact p.Prime]
  k : Type
  [fieldK : Field k]
  [algebraK : Algebra ℚ_[p] k]
  [finiteK : FiniteDimensional ℚ_[p] k]
  L : Type
  [fieldL : Field L]
  [algebraL : Algebra k L]
  curve : IsCurveFunctionField k L
  genus_ge : 2 ≤ genus k L
  γ : GK k L →* GK K F
  range_γ : γ.range = B
  ι : Pi1 k L →ₜ* Pi1 K F
  injective : Function.Injective ι
  map_ker : (pi1Res k L).ker.map ι.toMonoidHom = D
  commutes : ∀ x, pi1Res K F (ι x) = γ (pi1Res k L x)

attribute [local instance] LocalCurve.prime LocalCurve.fieldK LocalCurve.algebraK
  LocalCurve.finiteK LocalCurve.fieldL LocalCurve.algebraL

/-- Geometric representatives of sheets `a⁻¹ H` fixed by `B` via the section `t`. -/
abbrev GaloisSection.FixedSheet (t : GaloisSection K F) (B : Subgroup (GK K F))
    (H : Subgroup (Pi1 K F)) :=
  {a : Pi1 K F // a ∈ (pi1Res K F).ker ∧ ∀ g ∈ B, a * t.toHom g * a⁻¹ ∈ H}

/-- The geometric factor of an element lies in `U` exactly when the element is in the
pointed subgroup. -/
private theorem GaloisSection.mem_pointedSubgroup_iff (s : GaloisSection K F)
    (U : OpenNormalSubgroup (Pi1 K F)) (x : Pi1 K F) :
    x ∈ s.pointedSubgroup U ↔ x * (s.toHom (pi1Res K F x))⁻¹ ∈ U := by
  constructor
  · intro hx
    change x ∈ (pi1Res K F).ker ⊓ U.toSubgroup ⊔ s.toHom.toMonoidHom.range at hx
    obtain ⟨d, hd, _, ⟨g, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
    change d * s.toHom g * (s.toHom (pi1Res K F (d * s.toHom g)))⁻¹ ∈ U
    rw [map_mul, MonoidHom.mem_ker.mp hd.1, s.pi1Res_apply, one_mul, mul_inv_cancel_right]
    exact hd.2
  · intro hx
    have hd : x * (s.toHom (pi1Res K F x))⁻¹ ∈ (pi1Res K F).ker ⊓ U.toSubgroup := by
      refine ⟨?_, hx⟩
      change x * (s.toHom (pi1Res K F x))⁻¹ ∈ (pi1Res K F).ker
      rw [MonoidHom.mem_ker, map_mul, map_inv, s.pi1Res_apply, mul_inv_cancel]
    have h : x * (s.toHom (pi1Res K F x))⁻¹ * s.toHom (pi1Res K F x) ∈ s.pointedSubgroup U :=
      mul_mem (le_sup_left (b := s.toHom.toMonoidHom.range) hd)
        (le_sup_right (a := (pi1Res K F).ker ⊓ U.toSubgroup) ⟨pi1Res K F x, rfl⟩)
    rwa [inv_mul_cancel_right] at h

/-- The pointed subgroup is open by the continuous projection onto the geometric factor. -/
private theorem GaloisSection.isOpen_pointedSubgroup (s : GaloisSection K F)
    (U : OpenNormalSubgroup (Pi1 K F)) : IsOpen (s.pointedSubgroup U : Set (Pi1 K F)) := by
  have hres : Continuous (pi1Res K F) :=
    (QuotientGroup.isQuotientMap_mk (inertiaKernel K F)).continuous_iff.mpr (continuous_res K F)
  have hgeom : Continuous (fun x : Pi1 K F ↦ x * (s.toHom (pi1Res K F x))⁻¹) :=
    continuous_id.mul (s.toHom.continuous.comp hres).inv
  convert U.toOpenSubgroup.isOpen.preimage hgeom using 1
  ext x
  exact s.mem_pointedSubgroup_iff U x

/-- On the decomposition group above a rational place, the class of an automorphism in
`π₁` is determined by its restriction to the constants. -/
private theorem pointSection_eq_of_mem_decomposition {P : Place K F}
    (hP : P.IsRational) {W : ValuationSubring (Ω F)} (hW : LiesOver K F W P)
    {t : GaloisSection K F}
    (ht : ∀ g, ∃ τ ∈ decompositionSubgroup F W, (τ : Pi1 K F) = t.toHom g)
    {σ : Gal(Ω F / F)} (hσ : σ ∈ decompositionSubgroup F W) :
    (σ : Pi1 K F) = t.toHom (res K F σ) := by
  obtain ⟨τ, hτ, he⟩ := ht (res K F σ)
  have hr := t.isSection _ τ he
  rw [← he]
  exact QuotientGroup.eq.mpr (mem_inertiaKernel_of_res_eq_one hP hW
    (mul_mem (inv_mem hσ) hτ) (by rw [map_mul, map_inv, hr, inv_mul_cancel]))

/-- If an automorphism moves one translate of the chosen prolongation to another, moving
the translates back gives the original point section evaluated at its constants action. -/
private theorem pointSection_translate {P : Place K F} (hP : P.IsRational)
    {W : ValuationSubring (Ω F)} (hW : LiesOver K F W P) {t : GaloisSection K F}
    (ht : ∀ g, ∃ τ ∈ decompositionSubgroup F W, (τ : Pi1 K F) = t.toHom g)
    {ρ₁ ρ₂ σ : Gal(Ω F / F)} (hρ₁ : res K F ρ₁ = 1) (hρ₂ : res K F ρ₂ = 1)
    (hσ : σ • (ρ₁ • W) = ρ₂ • W) :
    (ρ₂ : Pi1 K F)⁻¹ * (σ : Pi1 K F) * (ρ₁ : Pi1 K F) = t.toHom (res K F σ) := by
  have hstab : ρ₂⁻¹ * σ * ρ₁ ∈ decompositionSubgroup F W := by
    apply MulAction.mem_stabilizer_iff.mpr
    rw [mul_smul, mul_smul, hσ, inv_smul_smul]
  have hr : res K F (ρ₂⁻¹ * σ * ρ₁) = res K F σ := by
    rw [map_mul, map_mul, map_inv, hρ₂, hρ₁, inv_one, one_mul, mul_one]
  simpa only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hr] using
    pointSection_eq_of_mem_decomposition hP hW ht hstab

/-- A continuous splitting over the local constants lifts through the injective
fundamental group comparison as soon as its image lies in the comparison subgroup. -/
private theorem LocalCurve.exists_section_lift {B : Subgroup (GK K F)}
    {D : Subgroup (Pi1 K F)} (M : LocalCurve B D) (hγ : Function.Injective M.γ)
    (f : GK M.k M.L →ₜ* Pi1 K F) (hf : ∀ g, f g ∈ M.ι.toMonoidHom.range)
    (hr : ∀ g, pi1Res K F (f g) = M.γ g) :
    ∃ u : GaloisSection M.k M.L, ∀ g, M.ι (u.toHom g) = f g := by
  have : CharZero M.k := charZero_of_injective_algebraMap (algebraMap ℚ_[M.p] M.k).injective
  have : CharZero M.L := charZero_of_injective_algebraMap (algebraMap M.k M.L).injective
  have : IsClosed (inertiaKernel K F : Set Gal(Ω F / F)) :=
    Subgroup.isClosed_topologicalClosure _
  let e := MonoidHom.ofInjective (f := M.ι.toMonoidHom) M.injective
  let u := e.symm.toMonoidHom.comp (f.toMonoidHom.codRestrict _ hf)
  have hu (g : GK M.k M.L) : M.ι (u g) = f g :=
    MonoidHom.apply_ofInjective_symm M.injective ⟨f g, hf g⟩
  have huc : Continuous u := by
    apply (M.ι.continuous.isClosedEmbedding M.injective).isInducing.continuous_iff.mpr
    change Continuous (M.ι ∘ u)
    rw [show (M.ι ∘ u) = f from funext hu]
    exact f.continuous
  refine ⟨⟨⟨u, huc⟩, ?_⟩, hu⟩
  intro g σ hσ
  apply hγ
  change M.γ (pi1Res M.k M.L (σ : Pi1 M.k M.L)) = M.γ g
  rw [← M.commutes, hσ]
  exact (congrArg (pi1Res K F) (hu g)).trans (hr g)

/-- If the comparison identifies the local decomposition image with the given splitting,
the lifted splitting is a point section of the rational place. -/
private theorem LocalCurve.exists_pointSection_lift {B : Subgroup (GK K F)}
    {D : Subgroup (Pi1 K F)} (M : LocalCurve B D) (hγ : Function.Injective M.γ)
    (f : GK M.k M.L →ₜ* Pi1 K F) (hf : ∀ g, f g ∈ M.ι.toMonoidHom.range)
    (hr : ∀ g, pi1Res K F (f g) = M.γ g) {R : Place M.k M.L} (hR : R.IsRational)
    {Z : ValuationSubring (Ω M.L)} (hZ : LiesOver M.k M.L Z R)
    (hcomp : ∀ σ ∈ decompositionSubgroup M.L Z, M.ι (σ : Pi1 M.k M.L) = f (res M.k M.L σ)) :
    ∃ u : GaloisSection M.k M.L, IsPointSection M.k M.L R u ∧
      ∀ g, M.ι (u.toHom g) = f g := by
  have : CharZero M.k := charZero_of_injective_algebraMap (algebraMap ℚ_[M.p] M.k).injective
  obtain ⟨u, hu⟩ := M.exists_section_lift hγ f hf hr
  refine ⟨u, ⟨Z, hZ, fun g ↦ ?_⟩, hu⟩
  obtain ⟨σ, hσ, hσres⟩ :=
    exists_mem_decompositionSubgroup_res_eq_of_charZero (K := M.k) (F := M.L) hR hZ g
  exact ⟨σ, hσ, M.injective ((hcomp σ hσ).trans ((congrArg f hσres).trans (hu g).symm))⟩

/-- Inside the chosen local algebraic closure, the local function field is the compositum of
the local constants and the function field of the cover with group `H`. The chosen embedding
also sends the global constants into the local constants. -/
def LocalCurve.IsPointedBaseChange {B : Subgroup (GK K F)} {D : Subgroup (Pi1 K F)}
    (M : LocalCurve B D) (H : Subgroup (Pi1 K F)) (e : Ω F →+* Ω M.L) : Prop :=
  let E := IntermediateField.fixedField (H.comap (QuotientGroup.mk' (inertiaKernel K F)))
  (∃ i : K →+* M.k, (algebraMap M.k (Ω M.L)).comp i = e.comp (algebraMap K (Ω F))) ∧
    (algebraMap M.L (Ω M.L)).fieldRange =
      (algebraMap M.k (Ω M.L)).fieldRange ⊔ E.toSubfield.map e

/-- The embedding for a pointed base change sends algebraic constants to algebraic constants. -/
theorem LocalCurve.IsPointedBaseChange.map_mem_kbar {B : Subgroup (GK K F)}
    {D : Subgroup (Pi1 K F)} {M : LocalCurve B D} {H : Subgroup (Pi1 K F)}
    {e : Ω F →+* Ω M.L} (h : M.IsPointedBaseChange H e) {x : Ω F} (hx : x ∈ Kbar K F) :
    e x ∈ Kbar M.k M.L := by
  obtain ⟨i, hi⟩ := h.1
  exact mem_algebraicClosure_iff.mpr
    ((mem_algebraicClosure_iff.mp hx).ringHom_of_comp_eq i e i.injective hi)

/-- Compatibility of arithmetic fundamental groups and of algebraic-closure automorphisms
implies that restriction of automorphisms on the constants is given by the local Galois map. -/
private theorem LocalCurve.res_restrict_eq {B : Subgroup (GK K F)}
    {D : Subgroup (Pi1 K F)} (M : LocalCurve B D)
    (j : Gal(Ω M.L / M.L) →* Gal(Ω F / F))
    (hj : ∀ σ, (j σ : Pi1 K F) = M.ι (σ : Pi1 M.k M.L)) (σ : Gal(Ω M.L / M.L)) :
    res K F (j σ) = M.γ (res M.k M.L σ) := by
  change pi1Res K F (j σ : Pi1 K F) = M.γ (pi1Res M.k M.L (σ : Pi1 M.k M.L))
  rw [hj, M.commutes]

section ValuationCenters

open IsLocalRing Polynomial

variable {Ω' : Type*} [Field Ω']

/-- Integers prime to the residue characteristic are units. -/
private theorem valuation_intCast_eq_one (V : ValuationSubring Ω') {n : ℤ}
    (hn : ¬ (ringChar (ResidueField V) : ℤ) ∣ n) : V.valuation (n : Ω') = 1 := by
  have h : residue V (n : V) ≠ 0 := by
    rw [map_intCast, Ne, CharP.intCast_eq_zero_iff (ResidueField V) (ringChar _) n]
    exact hn
  rw [Ne, residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, _root_.mem_nonunits_iff, not_not,
    V.valuation_eq_one_iff] at h
  simpa using h

/-- For `x ∈ V` there is `s` with `v_V(s) = 1` such that `s` and `s x` lie in every valuation
subring of `Ω'`. The proof is that of `exists_denominator`, for a primitive integer polynomial
of `x` in place of the normalized minimal polynomial. -/
private theorem exists_denominator_int [CharZero Ω'] [IsAlgClosed Ω'] [Algebra.IsAlgebraic ℚ Ω']
    (V : ValuationSubring Ω') {x : Ω'} (hx : x ∈ V) :
    ∃ s : Ω', V.valuation s = 1 ∧ ∀ W : ValuationSubring Ω', s ∈ W ∧ s * x ∈ W := by
  classical
  set v := V.valuation
  set p := ringChar (ResidueField V)
  have hxv : v x ≤ 1 := (V.valuation_le_one_iff x).mpr hx
  obtain ⟨g₀, hg₀, hg₀x⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ Ω').mpr
    (Algebra.IsAlgebraic.isAlgebraic x)
  set g₁ := g₀.primPart
  have hg₁x : aeval x g₁ = 0 := aeval_primPart_eq_zero hg₀ hg₀x
  have hp : ¬ IsUnit (p : ℤ) := by
    rw [Int.isUnit_iff]
    have : p ≠ 1 := CharP.ringChar_ne_one
    omega
  obtain ⟨j, hj⟩ : ∃ j, ¬ (p : ℤ) ∣ g₁.coeff j := by
    by_contra! h
    exact hp (g₀.isPrimitive_primPart _ ((C_dvd_iff_dvd_coeff _ _).mpr h))
  set g : Ω'[X] := g₁.map (algebraMap ℤ Ω')
  have hgcoeff : ∀ i, g.coeff i = ((g₁.coeff i : ℤ) : Ω') := fun i => by simp [g]
  have hg0 : g ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℤ Ω').injective_int).mpr g₀.primPart_ne_zero
  have hroot : x ∈ g.roots := by
    rw [mem_roots hg0, IsRoot, eval_map_algebraMap]
    exact hg₁x
  set M := g.roots
  set a := g.leadingCoeff
  have hsplit := (IsAlgClosed.splits g).eq_prod_roots
  have hG : ∀ W : ValuationSubring Ω', IsGaussNorm W.valuation g
      (W.valuation a * (M.map fun r => max 1 (W.valuation r)).prod) := fun W => by
    have h := isGaussNorm_C_mul_prod W.valuation a M
    rwa [← hsplit] at h
  have hle : ∀ W : ValuationSubring Ω',
      W.valuation a * (M.map fun r => max 1 (W.valuation r)).prod ≤ 1 := fun W => by
    obtain ⟨i, hi⟩ := (hG W).2
    rw [← hi, hgcoeff, W.valuation_le_one_iff]
    exact intCast_mem W _
  have hgauss : v a * (M.map fun r => max 1 (v r)).prod = 1 := by
    refine le_antisymm (hle V) ?_
    have h := (hG V).1 j
    rwa [hgcoeff, valuation_intCast_eq_one V hj] at h
  have hbound : ∀ W : ValuationSubring Ω', ∀ N R : Multiset Ω', N + R = M →
      W.valuation a * (N.map W.valuation).prod ≤ 1 := by
    intro W N R hNR
    refine le_trans ?_ (hle W)
    rw [← hNR, Multiset.map_add, Multiset.prod_add, ← mul_assoc]
    refine le_trans ?_ (le_mul_of_one_le_right' (Multiset.one_le_prod_of_one_le ?_))
    · exact mul_le_mul' le_rfl (Multiset.prod_map_le_prod_map _ _ fun r _ => le_max_right _ _)
    · intro y hy
      obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hy
      exact le_max_left _ _
  set T := M.filter fun r => 1 < v r
  obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem (s := M.filter fun r => ¬ 1 < v r)
    (Multiset.mem_filter.mpr ⟨hroot, not_lt.mpr hxv⟩)
  refine ⟨a * T.prod, ?_, fun W => ⟨?_, ?_⟩⟩
  · have h := hgauss
    rw [← Multiset.filter_add_not (fun r => 1 < v r) M, Multiset.map_add,
      Multiset.prod_add] at h
    have hT : (T.map fun r => max 1 (v r)) = T.map v :=
      Multiset.map_congr rfl fun r hr => max_eq_right (Multiset.mem_filter.mp hr).2.le
    have hT' : ((M.filter fun r => ¬ 1 < v r).map fun r => max 1 (v r)).prod = 1 :=
      Multiset.prod_eq_one fun y hy => by
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
        exact max_eq_left (not_lt.mp (Multiset.mem_filter.mp hr).2)
    rw [hT, hT', mul_one] at h
    rw [map_mul, map_multiset_prod]
    exact h
  · rw [← W.valuation_le_one_iff, map_mul, map_multiset_prod]
    exact hbound W T _ (Multiset.filter_add_not _ M)
  · rw [← W.valuation_le_one_iff, map_mul, map_mul, map_multiset_prod, mul_assoc,
      mul_comm _ (W.valuation x), ← Multiset.prod_cons, ← Multiset.map_cons]
    refine hbound W (x ::ₘ T) R ?_
    rw [Multiset.cons_add, ← Multiset.add_cons, ← hR, Multiset.filter_add_not]

/-- Two valuation subrings of `Ω'` with the same center on the ring of elements lying in every
valuation subring coincide. -/
private theorem le_of_forall_valuation_lt_one_iff [CharZero Ω'] [IsAlgClosed Ω']
    [Algebra.IsAlgebraic ℚ Ω'] {V W : ValuationSubring Ω'}
    (hc : ∀ b : Ω', (∀ U : ValuationSubring Ω', b ∈ U) →
      (V.valuation b < 1 ↔ W.valuation b < 1)) : V ≤ W := by
  intro x hx
  obtain ⟨s, hs1, hs⟩ := exists_denominator_int V hx
  have hsW : W.valuation s = 1 := le_antisymm ((W.valuation_le_one_iff _).mpr (hs W).1)
    (not_lt.mp fun h => ((hc s fun U => (hs U).1).mpr h).ne hs1)
  have h := (W.valuation_le_one_iff _).mpr (hs W).2
  rwa [map_mul, hsW, one_mul, W.valuation_le_one_iff] at h

/-- `v(x) < 1` iff `x = 0` or `x⁻¹ ∉ V`. -/
private theorem valuation_lt_one_iff_inv_notMem {L : Type*} [Field L] (V : ValuationSubring L)
    (x : L) :
    V.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ V := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [← V.valuation_le_one_iff, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).mpr hx)]
    simp [hx]

private theorem smul_valuation_lt_one_iff {L G : Type*} [Field L] [Group G] [MulSemiringAction G L]
    (g : G) (V : ValuationSubring L) (x : L) :
    (g • V : ValuationSubring L).valuation x < 1 ↔ V.valuation (g⁻¹ • x) < 1 := by
  rw [valuation_lt_one_iff_inv_notMem, valuation_lt_one_iff_inv_notMem,
    mem_pointwise_smul_iff_inv_smul_mem, smul_inv'', smul_eq_zero_iff_eq]

/-- The elements of `L` lying in every valuation subring. -/
private def allIntegers (L : Type*) [Field L] : Subring L where
  carrier := {b | ∀ V : ValuationSubring L, b ∈ V}
  mul_mem' ha hb V := mul_mem (ha V) (hb V)
  one_mem' V := V.one_mem
  add_mem' ha hb V := add_mem (ha V) (hb V)
  zero_mem' V := V.zero_mem
  neg_mem' ha V := neg_mem (ha V)

private theorem smul_mem_allIntegers {L G : Type*} [Field L] [Group G] [MulSemiringAction G L]
    (g : G) {b : L} (hb : b ∈ allIntegers L) : g • b ∈ allIntegers L := fun V => by
  have := hb (g⁻¹ • V)
  rwa [mem_pointwise_smul_iff_inv_smul_mem, inv_inv] at this

instance {L G : Type*} [Field L] [Group G] [MulSemiringAction G L] :
    MulSemiringAction G (allIntegers L) where
  smul g b := ⟨g • (b : L), smul_mem_allIntegers g b.2⟩
  one_smul b := Subtype.ext (one_smul G (b : L))
  mul_smul g h b := Subtype.ext (mul_smul g h (b : L))
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g a b := Subtype.ext (smul_add g (a : L) b)
  smul_one g := Subtype.ext (smul_one g)
  smul_mul g a b := Subtype.ext (smul_mul' g (a : L) b)

private theorem coe_smul_allIntegers {L G : Type*} [Field L] [Group G] [MulSemiringAction G L]
    (g : G) (b : allIntegers L) : ((g • b : allIntegers L) : L) = g • (b : L) :=
  rfl

/-- The center of `V` on `allIntegers L`. -/
private def centerIdeal {L : Type*} [Field L] (V : ValuationSubring L) : Ideal (allIntegers L) :=
  (IsLocalRing.maximalIdeal V).comap
    (Subring.inclusion (show allIntegers L ≤ V.toSubring from fun _ hb => hb V))

instance {L : Type*} [Field L] (V : ValuationSubring L) : (centerIdeal V).IsPrime :=
  Ideal.comap_isPrime _ _

private theorem mem_centerIdeal {L : Type*} [Field L] (V : ValuationSubring L) (b : allIntegers L) :
    b ∈ centerIdeal V ↔ V.valuation (b : L) < 1 :=
  V.valuation_lt_one_iff _

private theorem isIntegral_of_mem_allIntegers {L : Type*} [Field L] {b : L}
    (hb : b ∈ allIntegers L) :
    IsIntegral ℤ b := by
  have : IsIntegrallyClosedIn (integralClosure ℤ L).toSubring L :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure ℤ L) L)
  have h : b ∈ ⨅ V : {V : ValuationSubring L // (integralClosure ℤ L).toSubring ≤ V.toSubring},
      V.1.toSubring := Subring.mem_iInf.mpr fun V => hb V.1
  rw [← Subring.eq_iInf_of_isIntegrallyClosedIn] at h
  exact h

open OAI.NumberTheory.Transcendence.Arith.Local

/-- Prolongations of a rational prime to an algebraic closure of ℚ are conjugate.
Their centers on the algebraic integers lie over the same prime, and the center
determines the valuation ring. -/
private theorem conjugate_of_same_residueChar [CharZero Ω'] [IsAlgClosed Ω']
    [Algebra.IsAlgebraic ℚ Ω'] (V W : ValuationSubring Ω')
    (hp : ringChar (ResidueField V) = ringChar (ResidueField W)) :
    ∃ σ : Gal(Ω' / ℚ), V = σ • W := by
  classical
  have : IsAlgClosure ℚ Ω' := ⟨inferInstance, inferInstance⟩
  let B := allIntegers Ω'
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have hlc (x : Ω') : IsLocallyConstant fun σ : Gal(Ω' / ℚ) ↦ σ x := by
    exact (IsLocallyConstant.iff_eventually_eq _).mpr
      (OAI.NumberTheory.Transcendence.eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x))
  have : ContinuousSMul Gal(Ω' / ℚ) B := ⟨continuous_prod_of_discrete_right.mpr fun b ↦
    (IsLocallyConstant.desc (fun σ : Gal(Ω' / ℚ) ↦ σ • b) Subtype.val
      (hlc (b : Ω')) Subtype.val_injective).continuous⟩
  have : Algebra.IsInvariant ℤ B Gal(Ω' / ℚ) := ⟨fun b hb ↦ by
    have hfix : (b : Ω') ∈ (⊥ : IntermediateField ℚ Ω') :=
      (InfiniteGalois.mem_bot_iff_fixed _).mpr fun σ ↦ congrArg Subtype.val (hb σ)
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hfix
    have hi : IsIntegral ℤ q :=
      (isIntegral_algHom_iff (algebraMap ℚ Ω').toIntAlgHom (algebraMap ℚ Ω').injective).mp
        (hq.symm ▸ isIntegral_of_mem_allIntegers b.2)
    obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
    exact ⟨z, Subtype.ext (by simpa using hq)⟩⟩
  have hunder : (centerIdeal W).under ℤ = (centerIdeal V).under ℤ := by
    have h (U : ValuationSubring Ω') (z : ℤ) :
        z ∈ (centerIdeal U).under ℤ ↔ (ringChar (ResidueField U) : ℤ) ∣ z := by
      rw [Ideal.under_def, Ideal.mem_comap, mem_centerIdeal,
        ← CharP.intCast_eq_zero_iff (ResidueField U) (ringChar _) z, ← map_intCast (residue U),
        residue_eq_zero_iff, valuation_lt_one_iff]
      simp
    ext z
    rw [h, h, hp]
  obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (G := Gal(Ω' / ℚ)) (centerIdeal W) (centerIdeal V) hunder
  have hc : ∀ b : Ω', (∀ U : ValuationSubring Ω', b ∈ U) →
      (V.valuation b < 1 ↔ (σ • W).valuation b < 1) := by
    intro b hb
    rw [smul_valuation_lt_one_iff]
    have h := mem_centerIdeal V ⟨b, hb⟩
    rw [hσ, Ideal.mem_pointwise_smul_iff_inv_smul_mem] at h
    exact h.symm.trans (mem_centerIdeal W _)
  exact ⟨σ, le_antisymm (le_of_forall_valuation_lt_one_iff hc)
    (le_of_forall_valuation_lt_one_iff fun b hb ↦ (hc b hb).symm)⟩

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- Realize a chosen odd place by an embedding into an algebraic closure of ℚ_p,
as used in the local comparison of draft Lemma 9.3 (`lem:fibre`). -/
private theorem exists_padicEmbedding_comap_integers [NumberField K]
    (V : ValuationSubring (Kbar K F)) (hV : Odd (ringChar (ResidueField V))) :
    ∃ (q : Nat.Primes) (j : Kbar K F →+* Qpbar q.val),
      ringChar (ResidueField V) = q.val ∧ V = (integers (Qpbar q.val)).comap j := by
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have : CharZero (Kbar K F) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : Algebra.IsAlgebraic ℚ (Kbar K F) := Algebra.IsAlgebraic.trans ℚ K (Kbar K F)
  let q : Nat.Primes := ⟨ringChar (ResidueField V),
    (CharP.char_is_prime_or_zero (ResidueField V) _).resolve_right (by obtain ⟨k, hk⟩ := hV; omega)⟩
  have : Fact q.val.Prime := ⟨q.property⟩
  let j := (IsAlgClosed.lift (R := ℚ) (S := Kbar K F) (M := Qpbar q.val)).toRingHom
  let W := (integers (Qpbar q.val)).comap j
  have hp : ringChar (ResidueField W) = q.val := by
    let f : W →+* integers (Qpbar q.val) :=
      (j.comp W.subtype).codRestrict (integers (Qpbar q.val)) fun x ↦ x.property
    refine ringChar.eq (ResidueField W) q.val (C := ?_)
    rw [CharP.charP_iff_prime_eq_zero q.property, ← map_natCast (residue W),
      residue_eq_zero_iff]
    change ¬ IsUnit (q.val : W)
    intro h
    have hu := h.map f
    rw [map_natCast] at hu
    exact p_mem_maximalIdeal q.val (Qpbar q.val) hu
  obtain ⟨σ, hσ⟩ := conjugate_of_same_residueChar V W hp.symm
  refine ⟨q, j.comp σ.symm.toRingHom, rfl, ?_⟩
  rw [hσ]
  ext x
  rw [mem_pointwise_smul_iff_inv_smul_mem]
  rfl

end ValuationCenters

private theorem fixingSubgroup_fixedField_open_preimage {K F : Type}
    [Field K] [Field F] [Algebra K F] [CharZero F] (H : OpenSubgroup (Pi1 K F)) :
    (IntermediateField.fixedField
      (H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F)))).fixingSubgroup =
      H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F)) :=
  PartI.fixingSubgroup_fixedField_open_preimage H

/-- The extension of the geometric function field is still of transcendence degree one,
and the image of the global field contains an element transcendental over the new
constants. Otherwise the compositum would be algebraic over the local base. -/
private theorem trdeg_one_of_pointed_baseChange {k L : Type} [Field k] [Field L] [Algebra k L]
    (hF : IsCurveFunctionField K F) (hL : IsCurveFunctionField k L)
    (E : IntermediateField F (Ω F)) (e : Ω F →+* Ω L)
    (hbase : (algebraMap L (Ω L)).fieldRange =
      (algebraMap k (Ω L)).fieldRange ⊔ E.toSubfield.map e) :
    Algebra.trdeg (Kbar K F) (Ω F) = 1 ∧ ∃ z, Transcendental (Kbar k L) (e z) :=
  PartI.trdeg_one_of_pointed_baseChange hF hL E e hbase

set_option maxHeartbeats 400000 in
/-- Assemble the comparison of the pointed cover in draft Corollary 9.4 (`cor:full`)
for a chosen extension of the constants whose absolute Galois group maps onto `B`.
Besides the comparison of fundamental groups, record the identification of the
algebraic constants of the local curve with `A`, and the induced map of Galois groups. -/
theorem exists_local_cover_over_constants [NumberField K] (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (H : OpenSubgroup (Pi1 K F))
    (hH : H.toSubgroup.map (pi1Res K F) = ⊤) (B : Subgroup (GK K F))
    (p : ℕ) [Fact p.Prime] (k A : Type) [Field k] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] [Field A] [Algebra k A] [IsAlgClosure k A]
    (i : K →+* k) (t : Kbar K F →+* A) (γ : Gal(A / k) →* GK K F)
    (hi : (algebraMap k A).comp i = t.comp (algebraMap K (Kbar K F)))
    (hγi : Function.Injective γ) (hγr : γ.range = B) (hγ : ∀ σ x, t (γ σ x) = σ (t x)) :
    ∃ M : LocalCurve B ((pi1Res K F).ker ⊓ H.toSubgroup),
      Function.Injective M.γ ∧ Continuous M.γ ∧
      M.ι.toMonoidHom.range = H.toSubgroup ⊓ B.comap (pi1Res K F) ∧
      ∃ (e : Ω F →+* Ω M.L) (j : Gal(Ω M.L / M.L) →* Gal(Ω F / F)),
        M.IsPointedBaseChange H.toSubgroup e ∧
        (∀ σ x, e (j σ x) = σ (e x)) ∧
        (∀ σ, (j σ : Pi1 K F) = M.ι (σ : Pi1 M.k M.L)) ∧
        Function.Surjective (pi1Res M.k M.L) ∧
        ∃ (ψ : Kbar K F →+* Kbar M.k M.L) (u : Kbar M.k M.L →+* A)
          (ρ : Gal(A / k) →* GK M.k M.L),
          (∀ x : Kbar K F, e x = (ψ x : Ω M.L)) ∧ (∀ x, u (ψ x) = t x) ∧
          (∀ σ, M.γ (ρ σ) = γ σ) ∧ ∀ σ x, u (ρ σ x) = σ (u x) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  let E := IntermediateField.fixedField (H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F)))
  have : FiniteDimensional F E := finiteDimensional_fixedField_open_preimage H
  have hE := curve_of_finite_extension hF E (algebraic_mem_range_pointed_fixedField H hH)
  obtain ⟨L, _, _, hL, hgL, e, w, hw, hbase⟩ :=
    exists_curve_constant_extension E hE (two_le_genus_of_finite hF hE hg) i t hi
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have hi' : (algebraMap k (Ω L)).comp i = e.comp (algebraMap K (Ω F)) := by
    refine RingHom.ext fun x ↦ ?_
    have ht' : t (algebraMap K (Kbar K F) x) = algebraMap k (A) (i x) :=
      DFunLike.congr_fun hi.symm x
    have h := hw (algebraMap K (Kbar K F) x)
    rw [ht', w.commutes] at h
    exact h.symm
  have hsub : E.toSubfield.map e ≤ (algebraMap L (Ω L)).fieldRange := by
    rw [hbase]
    exact le_sup_right
  have he : (algebraMap F (Ω F)).fieldRange.map e ≤ E.toSubfield.map e := by
    intro y hy
    obtain ⟨x, ⟨a, rfl⟩, rfl⟩ := Subfield.mem_map.mp hy
    exact Subfield.mem_map.mpr ⟨_, E.algebraMap_mem a, rfl⟩
  obtain ⟨j, hc, hj⟩ := exists_continuous_restriction e (le_trans he hsub)
  obtain ⟨δ, hδi, hδc, hδr, hδ⟩ :=
    transfer_constants hL _ t γ hγi hγr hγ e w hw j hc hj
  have hker : (inertiaKernel K F).comap j = inertiaKernel k L := by
    refine le_antisymm ?_ (inertiaKernel_le_comap_restriction hF i e hi' j hc hj)
    intro σ hσ
    have hres : res k L σ = 1 := hδi (by
      rw [← hδ, map_one]
      exact inertiaKernel_le_ker_res hσ)
    exact mem_inertiaKernel_of_geometric_restriction hF H hH hL i e hi' hbase
      σ hres (j σ) hσ (hj σ)
  have hconst (x : Kbar K F) : e x ∈ Kbar k L := by
    rw [hw]
    exact (w (t x)).property
  obtain ⟨htr, hz⟩ := trdeg_one_of_pointed_baseChange hF hL E e hbase
  have hgeom := geometric_restriction_surjective H e j hj hbase hconst htr hz
  obtain ⟨ι, hι, hmap, hcomm, hrange, hcomp⟩ := exists_pi1_restriction H δ j hc hδ
    (surjective_res_of_curve hL) (image_geometric_restriction H e j hj hsub) hker hgeom
  rw [hδr] at hrange
  let M : LocalCurve B
      ((pi1Res K F).ker ⊓ H.toSubgroup) :=
    { p := p
      k := k
      L := L
      curve := hL
      genus_ge := hgL
      γ := δ
      range_γ := hδr
      ι := ι
      injective := hι
      map_ker := hmap
      commutes := hcomm }
  have hδγ (τ : GK k L) : δ τ = γ (w.symm.autCongr τ) := by
    obtain ⟨σ, rfl⟩ := surjective_res_of_curve hL τ
    rw [← hδ]
    refine AlgEquiv.ext fun x ↦ t.injective ?_
    rw [hγ]
    apply w.injective
    refine Subtype.ext ?_
    calc
      (w (t (res K F (j σ) x)) : Ω L) = e (j σ (x : Ω F)) := by
        rw [← hw, res_apply_coe]
      _ = σ (e x) := hj _ _
      _ = (w (w.symm.autCongr (res k L σ) (t x)) : Ω L) := by
        rw [hw, AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
          AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply, res_apply_coe]
  refine ⟨M, hδi, hδc, hrange, e, j, ⟨⟨i, hi'⟩, hbase⟩, hj, hcomp, fun g ↦ ?_,
    w.toRingHom.comp t, w.symm.toRingHom, w.autCongr, fun x ↦ hw x,
    fun x ↦ w.symm_apply_apply (t x), fun σ ↦ ?_, fun σ x ↦ ?_⟩
  · obtain ⟨σ, rfl⟩ := surjective_res_of_curve hL g
    exact ⟨(σ : Pi1 k L), rfl⟩
  · show δ (w.autCongr σ) = γ σ
    rw [hδγ, ← AlgEquiv.autCongr_symm, MulEquiv.symm_apply_apply]
  · exact w.symm_apply_apply (σ (w.symm x))


/-- Assemble the comparison of the pointed cover in draft Corollary 9.4 (`cor:full`)
for a chosen extension of the constants whose absolute Galois group maps onto `B`. -/
private theorem exists_local_cover_over [NumberField K] (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (H : OpenSubgroup (Pi1 K F))
    (hH : H.toSubgroup.map (pi1Res K F) = ⊤) (B : Subgroup (GK K F))
    (p : ℕ) [Fact p.Prime] (k A : Type) [Field k] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] [Field A] [Algebra k A] [IsAlgClosure k A]
    (i : K →+* k) (t : Kbar K F →+* A) (γ : Gal(A / k) →* GK K F)
    (hi : (algebraMap k A).comp i = t.comp (algebraMap K (Kbar K F)))
    (hγi : Function.Injective γ) (hγr : γ.range = B) (hγ : ∀ σ x, t (γ σ x) = σ (t x)) :
    ∃ M : LocalCurve B ((pi1Res K F).ker ⊓ H.toSubgroup),
      Function.Injective M.γ ∧ Continuous M.γ ∧
      M.ι.toMonoidHom.range = H.toSubgroup ⊓ B.comap (pi1Res K F) ∧
      ∃ (e : Ω F →+* Ω M.L) (j : Gal(Ω M.L / M.L) →* Gal(Ω F / F)),
        M.IsPointedBaseChange H.toSubgroup e ∧
        (∀ σ x, e (j σ x) = σ (e x)) ∧
        ∀ σ, (j σ : Pi1 K F) = M.ι (σ : Pi1 M.k M.L) := by
  obtain ⟨M, h1, h2, h3, e, j, h4, h5, h6, -⟩ :=
    exists_local_cover_over_constants hF hg H hH B p k A i t γ hi hγi hγr hγ
  exact ⟨M, h1, h2, h3, e, j, h4, h5, h6⟩

open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar) in
/-- **Geometric comparison for the pointed cover**, draft Corollary 9.4 (`cor:full`),
second paragraph, and Lemma 9.3 (`lem:fibre`). Realize the open subgroup `H`, which
surjects onto the constants, by a geometrically connected finite étale cover, and base change to
the finite extension of the completion with Galois subgroup `B = D_V ∩ G'`.
Hurwitz gives the genus bound and invariance of the geometric fundamental group identifies
the local arithmetic group with the part of `H` over `B`. Choose the comparison maps by
restricting automorphisms along an embedding of the global algebraic closure into the local
one. -/
theorem exists_local_cover_comparison [NumberField K] (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (H : OpenSubgroup (Pi1 K F))
    (hH : H.toSubgroup.map (pi1Res K F) = ⊤)
    {V : ValuationSubring (Kbar K F)} (hV : Odd (ringChar (IsLocalRing.ResidueField V)))
    (G' : OpenSubgroup (GK K F)) :
    let B := decompositionSubgroup K V ⊓ G'.toSubgroup
    ∃ M : LocalCurve B ((pi1Res K F).ker ⊓ H.toSubgroup),
      Function.Injective M.γ ∧ Continuous M.γ ∧
      M.ι.toMonoidHom.range = H.toSubgroup ⊓ B.comap (pi1Res K F) ∧
      ∃ (e : Ω F →+* Ω M.L) (j : Gal(Ω M.L / M.L) →* Gal(Ω F / F)),
        M.IsPointedBaseChange H.toSubgroup e ∧
        (∀ σ x, e (j σ x) = σ (e x)) ∧
        ∀ σ, (j σ : Pi1 K F) = M.ι (σ : Pi1 M.k M.L) := by
  obtain ⟨q, t, _, ht⟩ := exists_padicEmbedding_comap_integers V hV
  have : Fact q.val.Prime := ⟨q.property⟩
  obtain ⟨k, hk, i, γ, hi, hγi, hγr, hγ⟩ :=
    exists_decomposition_realization G' V q.val t ht
  have : IsAlgClosure k (Qpbar q.val) := ⟨inferInstance, inferInstance⟩
  exact exists_local_cover_over hF hg H hH _ q.val k (Qpbar q.val) i t γ hi hγi hγr hγ

/-- A place is rational if every element of its valuation ring is congruent to a constant. -/
private theorem Place.isRational_of_forall_exists_sub_mem {P : Place K F}
    (h : ∀ a ∈ P.valuationSubring, ∃ k : K, a - algebraMap K F k ∈ P.maxSubmodule) :
    P.IsRational := by
  have h1 : (1 : F) ∈ P.intSubmodule := .inr P.ord_one.ge
  have hne : (Submodule.Quotient.mk ⟨1, h1⟩ :
      P.intSubmodule ⧸ P.maxSubmodule.comap P.intSubmodule.subtype) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    rintro (h | h)
    · exact one_ne_zero h
    · rw [Submodule.subtype_apply, P.ord_one] at h
      exact lt_irrefl _ h
  refine (finrank_eq_one_iff_of_nonzero' _ hne).mpr fun w ↦ ?_
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  obtain ⟨k, hk⟩ := h a ha
  refine ⟨k, ?_⟩
  rw [← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq]
  simpa [Algebra.smul_def] using hk

/-- A restriction to the function field descends to a rational place if residue classes on
the geometric compositum are constants and the valuation there is Galois invariant. -/
theorem exists_rational_place_of_invariant_valuation [CharZero K]
    (hF : IsCurveFunctionField K F) (Z : ValuationSubring (Ω F)) (C : Subfield (Ω F))
    (hK : ∀ c : Kbar K F, (c : Ω F) ∈ Z)
    (hKC : (Kbar K F).toSubfield ≤ C)
    (hFC : (algebraMap F (Ω F)).fieldRange ≤ C)
    (hproper : ∃ a : F, algebraMap F (Ω F) a ∉ Z)
    (hinv : ∀ (σ : Gal(Ω F / F)) {x : Ω F}, x ∈ C → (σ x ∈ Z ↔ x ∈ Z)) :
    ∃ R : Place K F, R.IsRational ∧ LiesOver K F Z R := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : WeilCurves.FunctionField.IsFunctionField K F := hF.isFunctionField
  let : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  let Q : WeilCurves.FunctionField.Place K F :=
    ⟨Z.comap (algebraMap F (Ω F)), by
      obtain ⟨a, ha⟩ := hproper
      exact fun he ↦ ha (show a ∈ Z.comap (algebraMap F (Ω F)) from he ▸ trivial),
      fun k ↦ by
        change algebraMap F (Ω F) (algebraMap K F k) ∈ Z
        rw [← IsScalarTower.algebraMap_apply]
        exact hK (algebraMap K (Kbar K F) k)⟩
  let R := Place.ofWC Q
  have hZR : LiesOver K F Z R := fun x ↦ Q.mem_iff_ord_nonneg
  have hlt (σ : Gal(Ω F / F)) {x : Ω F} (hx : x ∈ C) :
      Z.valuation (σ x) < 1 ↔ Z.valuation x < 1 := by
    by_cases h0 : x = 0
    · simp [h0]
    have hv0 : 0 < Z.valuation x := zero_lt_iff.mpr (by simpa using h0)
    have hσv0 : 0 < Z.valuation (σ x) :=
      zero_lt_iff.mpr (by simpa using (map_ne_zero σ).mpr h0)
    have h := hinv σ (inv_mem hx)
    simp only [← Z.valuation_le_one_iff, map_inv₀, inv_le_one₀ hv0, inv_le_one₀ hσv0] at h
    simpa only [not_le] using not_congr h
  let kZ : Kbar K F →+* Z := (Kbar K F).val.toRingHom.codRestrict Z.toSubring hK
  let ι : Q.1 →+* Z := ((algebraMap F (Ω F)).comp Q.1.subtype).codRestrict Z.toSubring
    (fun x ↦ x.2)
  let : IsLocalHom ι := by
    refine ⟨fun x hx ↦ ?_⟩
    obtain ⟨y, hxy⟩ := isUnit_iff_exists_inv.mp hx
    have hxy' : algebraMap F (Ω F) (x : F) * (y : Ω F) = 1 := congrArg Subtype.val hxy
    have hx0 : (x : F) ≠ 0 := by
      intro h
      rw [h, map_zero, zero_mul] at hxy'
      exact zero_ne_one hxy'
    have hyeq : (y : Ω F) = algebraMap F (Ω F) (x : F)⁻¹ := by
      rw [map_inv₀]
      exact eq_inv_of_mul_eq_one_right hxy'
    have hinv : (x : F)⁻¹ ∈ Q.1 := by
      change algebraMap F (Ω F) (x : F)⁻¹ ∈ Z
      rw [← hyeq]
      exact y.2
    exact isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩
  let ρ : Q.ResidueField →+* IsLocalRing.ResidueField Z := IsLocalRing.ResidueField.map ι
  let : Algebra K (IsLocalRing.ResidueField Z) := (ρ.comp (algebraMap K Q.ResidueField)).toAlgebra
  let : Algebra (Kbar K F) (IsLocalRing.ResidueField Z) :=
    ((IsLocalRing.residue Z).comp kZ).toAlgebra
  let : IsScalarTower K (Kbar K F) (IsLocalRing.ResidueField Z) :=
    IsScalarTower.of_algebraMap_eq fun k ↦ by
      change ρ (algebraMap K Q.ResidueField k) =
        IsLocalRing.residue Z (kZ (algebraMap K (Kbar K F) k))
      rw [Q.algebraMap_residueField]
      change IsLocalRing.ResidueField.map ι (IsLocalRing.residue Q.1 (Q.baseHom k)) = _
      rw [IsLocalRing.ResidueField.map_residue]
      rfl
  let φ : Q.ResidueField →ₐ[K] IsLocalRing.ResidueField Z := ⟨ρ, fun _ ↦ rfl⟩
  refine ⟨R, Place.isRational_of_forall_exists_sub_mem ?_, hZR⟩
  intro a ha
  have haZ : algebraMap F (Ω F) a ∈ Z := (hZR a).2 ha
  let aZ : Z := ⟨algebraMap F (Ω F) a, haZ⟩
  have haC : algebraMap F (Ω F) a ∈ C := hFC ⟨a, rfl⟩
  let aQ : Q.1 := ⟨a, haZ⟩
  have halg : IsIntegral K (φ (Q.residue aQ)) :=
    (Algebra.IsIntegral.isIntegral (Q.residue aQ)).map φ
  have hres : φ (Q.residue aQ) = IsLocalRing.residue Z aZ := by
    change IsLocalRing.ResidueField.map ι (IsLocalRing.residue Q.1 aQ) = _
    rw [IsLocalRing.ResidueField.map_residue]
    rfl
  obtain ⟨c, hc⟩ : ∃ c : Kbar K F,
      algebraMap (Kbar K F) (IsLocalRing.ResidueField Z) c = φ (Q.residue aQ) :=
    halg.mem_range_algebraMap_of_minpoly_splits (IsAlgClosed.splits _)
  have hc' : IsLocalRing.residue Z aZ = IsLocalRing.residue Z (kZ c) :=
    hres.symm.trans hc.symm
  have hac : Z.valuation (algebraMap F (Ω F) a - (c : Ω F)) < 1 := by
    apply (Z.valuation_lt_one_iff (aZ - kZ c)).1
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact hc'
  have hcfix (σ : Gal(Ω F / F)) : σ (c : Ω F) = c := by
    have hσ := (hlt σ (sub_mem haC (hKC c.2))).2 hac
    rw [map_sub, AlgEquiv.commutes] at hσ
    rw [← res_apply_coe K F σ c] at hσ
    have heq : IsLocalRing.residue Z aZ = IsLocalRing.residue Z (kZ (res K F σ c)) := by
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, Z.valuation_lt_one_iff]
      exact hσ
    exact (res_apply_coe K F σ c).symm.trans
      (congrArg Subtype.val (((IsLocalRing.residue Z).comp kZ).injective (heq.symm.trans hc')))
  obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp
    ((InfiniteGalois.mem_bot_iff_fixed (c : Ω F)).mpr hcfix)
  have hb_alg : IsAlgebraic K b := by
    apply (isAlgebraic_algebraMap_iff (algebraMap F (Ω F)).injective).mp
    rw [hb]
    exact mem_algebraicClosure_iff.mp c.2
  obtain ⟨k, hk⟩ := hF.algClosed b hb_alg
  refine ⟨k, (valuation_lt_one_iff_of_liesOver hZR _).1 ?_⟩
  rw [map_sub, hk, hb]
  exact hac

/-- **Base change of the geometric point**, draft Lemma 9.3 (`lem:fibre`) and Corollary 9.4
(`cor:full`). Extend the global prolongation to a valuation trivial on the local constants.
The residue field of the global prolongation consists of algebraic constants. Consequently
its restriction to the geometric cover determines the restriction of the new valuation
to the cover after base change. -/
theorem LocalCurve.exists_prolongation_at_geometric_baseChange [NumberField K]
    (hF : IsCurveFunctionField K F) {B : Subgroup (GK K F)} {D : Subgroup (Pi1 K F)}
    (M : LocalCurve B D) (H : OpenSubgroup (Pi1 K F)) (e : Ω F →+* Ω M.L)
    (hbase : M.IsPointedBaseChange H.toSubgroup e) {P : Place K F} (hP : P.IsRational)
    {W : ValuationSubring (Ω F)} (hW : LiesOver K F W P) :
    let E := IntermediateField.fixedField
      (H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F)))
    let C := (Kbar K F).toSubfield ⊔ E.toSubfield
    let C' := C.map e ⊔ (Kbar M.k M.L).toSubfield
    ∃ Z : ValuationSubring (Ω M.L), Z.comap e = W ∧
      (∀ c : Kbar M.k M.L, (c : Ω M.L) ∈ Z) ∧
      ∀ Z' : ValuationSubring (Ω M.L), (∀ c : Kbar M.k M.L, (c : Ω M.L) ∈ Z') →
        (∀ x ∈ C, e x ∈ Z' ↔ x ∈ W) → ∀ x ∈ C', x ∈ Z' ↔ x ∈ Z := by
  intro E C C'
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  let i : Kbar K F →+* Kbar M.k M.L :=
    (e.comp (algebraMap (Kbar K F) (Ω F))).codRestrict (Kbar M.k M.L)
      fun c => hbase.map_mem_kbar c.2
  have hi : (algebraMap (Kbar M.k M.L) (Ω M.L)).comp i =
      e.comp (algebraMap (Kbar K F) (Ω F)) := RingHom.ext fun _ => rfl
  obtain ⟨htr, z, hz'⟩ := trdeg_one_of_pointed_baseChange hF M.curve E e hbase.2
  have hres : ∀ x ∈ W, ∃ a : Kbar K F,
      W.valuation (x - algebraMap (Kbar K F) (Ω F) a) < 1 := by
    intro x hx
    obtain ⟨c, hc, h⟩ := exists_residue_eq_of_liesOver hP hW ⟨x, hx⟩
    refine ⟨c, (W.valuation_lt_one_iff (⟨x, hx⟩ - ⟨c, hc⟩)).mp ?_⟩
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact h
  obtain ⟨Z, hZe, hZk⟩ := GeometricBaseChange.exists_valuationSubring_comap_eq
    i e hi htr hz' W (coe_mem_of_liesOver hW)
  refine ⟨Z, hZe, hZk, fun Z' hZ' hZ'W x hx => ?_⟩
  refine GeometricBaseChange.mem_iff_mem_of_mem_sup (C := C) (W := W) i hi
    (fun a => (le_sup_left : (Kbar K F).toSubfield ≤ C) a.2) hres hZ' hZk hZ'W
    (fun y _ => by rw [← ValuationSubring.mem_comap, hZe]) ?_
  exact (sup_le le_sup_left (le_sup_of_le_right fun y hy => ⟨⟨y, hy⟩, rfl⟩) :
    C' ≤ C.map e ⊔ (algebraMap (Kbar M.k M.L) (Ω M.L)).fieldRange) hx

/-- **Descent of the geometric lift**, draft Lemma 9.3 (`lem:fibre`) and Corollary 9.4
(`cor:full`), second paragraph. Restrict `W` to the compositum of the function field of
the cover and the algebraic global constants. For each local automorphism `σ`, the lift
`τ` fixes the cover field and agrees with `j σ` on the algebraic constants. Thus they
act alike on this compositum, and `j σ` preserves the restricted valuation. The corresponding
geometric point after base change descends to a rational place of the local cover, with
a prolongation restricting to `W`. -/
theorem exists_rational_place_of_invariant_prolongation [NumberField K]
    (hF : IsCurveFunctionField K F) {B : Subgroup (GK K F)} {D : Subgroup (Pi1 K F)}
    (H : OpenSubgroup (Pi1 K F)) (M : LocalCurve B D)
    (e : Ω F →+* Ω M.L) (j : Gal(Ω M.L / M.L) →* Gal(Ω F / F))
    (he : ∀ σ x, e (j σ x) = σ (e x))
    (hbase : M.IsPointedBaseChange H.toSubgroup e)
    (hjH : ∀ σ, (j σ : Pi1 K F) ∈ H)
    {P : Place K F} (hP : P.IsRational) {W : ValuationSubring (Ω F)} (hW : LiesOver K F W P)
    (hfix : ∀ σ, ∃ τ : Gal(Ω F / F),
      (τ : Pi1 K F) ∈ H ∧ res K F τ = res K F (j σ) ∧ τ • W = W) :
    ∃ (R : Place M.k M.L) (Z : ValuationSubring (Ω M.L)),
      R.IsRational ∧ LiesOver M.k M.L Z R ∧ Z.comap e = W := by
  have : CharZero M.k := charZero_of_injective_algebraMap (algebraMap ℚ_[M.p] M.k).injective
  let E := IntermediateField.fixedField
    (H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F)))
  let C := (Kbar K F).toSubfield ⊔ E.toSubfield
  let C' := C.map e ⊔ (Kbar M.k M.L).toSubfield
  have hbasePoint := M.exists_prolongation_at_geometric_baseChange hF H e hbase hP hW
  dsimp only at hbasePoint
  obtain ⟨Z, hZe, hZk, hunique⟩ := hbasePoint
  have hFC : (algebraMap M.L (Ω M.L)).fieldRange ≤ C' := by
    rw [hbase.2]
    refine sup_le ?_ ?_
    · refine le_sup_of_le_right ?_
      rintro _ ⟨k, rfl⟩
      exact IntermediateField.algebraMap_mem (Kbar M.k M.L) k
    · apply le_sup_of_le_left
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Subfield.mem_map.mp hx
      exact Subfield.mem_map.mpr ⟨y, (show E.toSubfield ≤ C from le_sup_right) hy, rfl⟩
  have hproper : ∃ a : M.L, algebraMap M.L (Ω M.L) a ∉ Z := by
    obtain ⟨z, hz0, hz⟩ := P.exists_ord_one_ne_zero
    have hzW : algebraMap F (Ω F) z⁻¹ ∉ W := by
      rw [hW, P.ord_inv hz0, hz]
      rintro (h | h)
      · exact inv_ne_zero hz0 h
      · omega
    have hmem : e (algebraMap F (Ω F) z⁻¹) ∈ (algebraMap M.L (Ω M.L)).fieldRange := by
      rw [hbase.2]
      exact le_sup_right (a := (algebraMap M.k (Ω M.L)).fieldRange)
        (Subfield.mem_map.mpr ⟨_, IntermediateField.algebraMap_mem E _, rfl⟩)
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.mp hmem
    refine ⟨x, ?_⟩
    rw [hx, ← ValuationSubring.mem_comap, hZe]
    exact hzW
  have hstable (σ : Gal(Ω M.L / M.L)) {x : Ω M.L} (hx : x ∈ C') :
      σ x ∈ Z ↔ x ∈ Z := by
    obtain ⟨τ, hτH, hτres, hτW⟩ := hfix σ
    have hacts : C ≤ (j σ).toRingHom.eqLocusField τ.toRingHom := by
      refine sup_le ?_ ?_
      · intro y hy
        let c : Kbar K F := ⟨y, hy⟩
        change j σ (c : Ω F) = τ (c : Ω F)
        rw [← res_apply_coe K F (j σ) c, ← res_apply_coe K F τ c, hτres]
      · intro y hy
        change y ∈ E at hy
        dsimp only [E] at hy
        rw [IntermediateField.mem_fixedField_iff] at hy
        have h₁ := hy (j σ) (hjH σ)
        have h₂ := hy τ hτH
        exact h₁.trans h₂.symm
    have hk' (c : Kbar M.k M.L) : (c : Ω M.L) ∈ σ⁻¹ • Z := by
      rw [mem_inv_pointwise_smul_iff, AlgEquiv.smul_def, ← res_apply_coe M.k M.L σ c]
      exact hZk _
    have hrestr (y : Ω F) (hy : y ∈ C) : e y ∈ σ⁻¹ • Z ↔ y ∈ W := by
      rw [mem_inv_pointwise_smul_iff, AlgEquiv.smul_def, ← he σ y,
        ← ValuationSubring.mem_comap, hZe, show j σ y = τ y from hacts hy]
      simpa only [hτW, AlgEquiv.smul_def] using
        (smul_mem_pointwise_smul_iff (g := τ) (x := y) (S := W))
    exact (mem_inv_pointwise_smul_iff (g := σ) (S := Z) (x := x)).symm.trans
      (hunique (σ⁻¹ • Z) hk' hrestr x hx)
  obtain ⟨R, hR, hRZ⟩ := exists_rational_place_of_invariant_valuation M.curve Z C' hZk
    le_sup_right hFC hproper hstable
  exact ⟨R, Z, hR, hRZ, hZe⟩

/-- Conjugate the decomposition lifts by a representative of a fixed sheet to see that
the translated prolongation has the invariance required for descent. -/
private theorem exists_rational_place_of_fixed_sheet [NumberField K]
    (hF : IsCurveFunctionField K F) {B : Subgroup (GK K F)} {D : Subgroup (Pi1 K F)}
    (H : OpenSubgroup (Pi1 K F)) (M : LocalCurve B D)
    (e : Ω F →+* Ω M.L) (j : Gal(Ω M.L / M.L) →* Gal(Ω F / F))
    (he : ∀ σ x, e (j σ x) = σ (e x))
    (hj : ∀ σ, (j σ : Pi1 K F) = M.ι (σ : Pi1 M.k M.L))
    (hbase : M.IsPointedBaseChange H.toSubgroup e)
    (hι : M.ι.toMonoidHom.range ≤ H.toSubgroup)
    {P : Place K F} (hP : P.IsRational) {W : ValuationSubring (Ω F)} (hW : LiesOver K F W P)
    {a : Pi1 K F} (ha : a ∈ (pi1Res K F).ker)
    (hfix : ∀ τ ∈ decompositionSubgroup F W, res K F τ ∈ B →
      a * (τ : Pi1 K F) * a⁻¹ ∈ H) :
    ∃ (ρ : Gal(Ω F / F)) (R : Place M.k M.L) (Z : ValuationSubring (Ω M.L)),
      (ρ : Pi1 K F) = a ∧ R.IsRational ∧ LiesOver M.k M.L Z R ∧ Z.comap e = ρ • W := by
  obtain ⟨ρ, hρ⟩ := QuotientGroup.mk_surjective a
  have hρres : res K F ρ = 1 := by
    change pi1Res K F (ρ : Pi1 K F) = 1
    rwa [hρ]
  have hWρ : LiesOver K F (ρ • W) P := by
    intro x
    rw [mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def, AlgEquiv.commutes]
    exact hW x
  have hjH (σ : Gal(Ω M.L / M.L)) : (j σ : Pi1 K F) ∈ H :=
    hι ⟨σ, (hj σ).symm⟩
  have hfixρ (σ : Gal(Ω M.L / M.L)) : ∃ τ : Gal(Ω F / F),
      (τ : Pi1 K F) ∈ H ∧ res K F τ = res K F (j σ) ∧ τ • (ρ • W) = ρ • W := by
    have hσB : res K F (j σ) ∈ B := by
      rw [M.res_restrict_eq j hj]
      exact M.range_γ.le ⟨_, rfl⟩
    obtain ⟨τ, hτ, hτres⟩ := exists_mem_decompositionSubgroup_res_eq hP hW (res K F (j σ))
    refine ⟨ρ * τ * ρ⁻¹, ?_, ?_, ?_⟩
    · rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hρ]
      apply hfix τ hτ
      rwa [hτres]
    · rw [map_mul, map_mul, map_inv, hρres, hτres, one_mul, inv_one, mul_one]
    · rw [mul_smul, mul_smul, inv_smul_smul, MulAction.mem_stabilizer_iff.mp hτ]
  obtain ⟨R, Z, hR, hZ, heZ⟩ :=
    exists_rational_place_of_invariant_prolongation hF H M e j he hbase hjH hP hWρ hfixρ
  exact ⟨ρ, R, Z, hρ, hR, hZ, heZ⟩

set_option maxHeartbeats 400000 in
/-- **Local comparison for the pointed cover** in draft Lemma 9.3 (`lem:fibre`) and
Cor 9.4 (`cor:full`), second paragraph. Base change the cover for `H = s.pointedSubgroup U`
to the finite extension of `K_v` corresponding to `D_V ∩ G'`. The cover is geometrically
connected since `H` surjects onto `G_K`, and Hurwitz gives the genus bound. Invariance of
geometric fundamental groups identifies its arithmetic group with the part of `H` over
`D_V ∩ G'`. The section `s` lifts, and lifting the path for `t` at a fixed sheet gives
the point section of the corresponding rational lift. This needs further decomposition. -/
theorem exists_local_cover [NumberField K] (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    {P : Place K F} (hP : P.IsRational) (s : GaloisSection K F) {t : GaloisSection K F}
    (ht : IsPointSection K F P t) (U : OpenNormalSubgroup (Pi1 K F))
    {V : ValuationSubring (Kbar K F)} (hV : Odd (ringChar (IsLocalRing.ResidueField V)))
    (G' : OpenSubgroup (GK K F)) :
    ∃ M : LocalCurve (decompositionSubgroup K V ⊓ G'.toSubgroup) ((pi1Res K F).ker ⊓ U.toSubgroup),
      (∃ v : GaloisSection M.k M.L, ∀ g, M.ι (v.toHom g) = s.toHom (M.γ g)) ∧
      ∃ R : t.FixedSheet (decompositionSubgroup K V ⊓ G'.toSubgroup) (s.pointedSubgroup U) →
          Place M.k M.L,
        (∀ a b, R a = R b → b.val * a.val⁻¹ ∈ s.pointedSubgroup U) ∧
        ∀ a, (R a).IsRational ∧ ∃ u : GaloisSection M.k M.L, IsPointSection M.k M.L (R a) u ∧
          ∀ g, M.ι (u.toHom g) = a.val * t.toHom (M.γ g) * a.val⁻¹ := by
  classical
  obtain ⟨W, hW, htW⟩ := ht
  let B := decompositionSubgroup K V ⊓ G'.toSubgroup
  let H := s.pointedSubgroup U
  have hsH (g : GK K F) : s.toHom g ∈ H :=
    le_sup_right (a := (pi1Res K F).ker ⊓ U.toSubgroup) ⟨g, rfl⟩
  let Hopen : OpenSubgroup (Pi1 K F) := ⟨H, s.isOpen_pointedSubgroup U⟩
  have hHsurj : Hopen.toSubgroup.map (pi1Res K F) = ⊤ := by
    apply top_unique
    intro g _
    exact ⟨s.toHom g, hsH g, s.pi1Res_apply g⟩
  have hD : (pi1Res K F).ker ⊓ Hopen.toSubgroup = (pi1Res K F).ker ⊓ U.toSubgroup := by
    ext x
    constructor
    · rintro ⟨hx, hxH⟩
      refine ⟨hx, ?_⟩
      have h := (s.mem_pointedSubgroup_iff U x).mp hxH
      rwa [MonoidHom.mem_ker.mp hx, map_one, inv_one, mul_one] at h
    · intro hx
      exact ⟨hx.1, le_sup_left (b := s.toHom.toMonoidHom.range) hx⟩
  have hcomparison := exists_local_cover_comparison hF hg Hopen hHsurj hV G'
  dsimp only at hcomparison
  rw [hD] at hcomparison
  obtain ⟨M, hγ, hγc, hι, e, j, hbase, he, hj⟩ := hcomparison
  let γ : GK M.k M.L →ₜ* GK K F := ⟨M.γ, hγc⟩
  have hγB (g : GK M.k M.L) : M.γ g ∈ B := M.range_γ.le ⟨g, rfl⟩
  refine ⟨M, M.exists_section_lift hγ (s.toHom.comp γ) (fun g ↦ ?_)
    (fun g ↦ s.pi1Res_apply (M.γ g)), ?_⟩
  · rw [hι]
    refine ⟨hsH _, ?_⟩
    change pi1Res K F (s.toHom (M.γ g)) ∈ B
    rw [s.pi1Res_apply]
    exact hγB g
  have hιH : M.ι.toMonoidHom.range ≤ Hopen.toSubgroup := hι.le.trans inf_le_left
  have hplaces (a : t.FixedSheet B H) :=
    exists_rational_place_of_fixed_sheet hF Hopen M e j he hj hbase hιH hP hW a.2.1
      fun τ hτ hτB ↦ by
        rw [pointSection_eq_of_mem_decomposition hP hW htW hτ]
        exact a.2.2 _ hτB
  choose ρ R Z hρ hR hZW hZ using hplaces
  have hρres (a : t.FixedSheet B H) : res K F (ρ a) = 1 := by
    change pi1Res K F (ρ a : Pi1 K F) = 1
    rw [hρ a]
    exact a.2.1
  have hcomap (σ : Gal(Ω M.L / M.L)) (Q : ValuationSubring (Ω M.L)) :
      (σ • Q).comap e = j σ • Q.comap e := by
    ext x
    simp only [ValuationSubring.mem_comap, mem_pointwise_smul_iff_inv_smul_mem,
      AlgEquiv.smul_def, ← he, map_inv]
  have htranslate (a b : t.FixedSheet B H) (σ : Gal(Ω M.L / M.L))
      (hσ : σ • Z a = Z b) :
      b.val⁻¹ * (j σ : Pi1 K F) * a.val = t.toHom (M.γ (res M.k M.L σ)) := by
    have hσW : j σ • (ρ a • W) = ρ b • W := calc
      _ = j σ • (Z a).comap e := congrArg (fun Q ↦ j σ • Q) (hZ a).symm
      _ = (σ • Z a).comap e := (hcomap σ (Z a)).symm
      _ = (Z b).comap e := congrArg (fun Q : ValuationSubring (Ω M.L) ↦ Q.comap e) hσ
      _ = _ := hZ b
    have h := pointSection_translate hP hW htW (hρres a) (hρres b) hσW
    calc
      _ = (ρ b : Pi1 K F)⁻¹ * (j σ : Pi1 K F) * (ρ a : Pi1 K F) :=
        congrArg₂ (fun x y : Pi1 K F ↦ x⁻¹ * (j σ : Pi1 K F) * y) (hρ b).symm (hρ a).symm
      _ = _ := h.trans (congrArg t.toHom (M.res_restrict_eq j hj σ))
  have : CharZero M.k := charZero_of_injective_algebraMap (algebraMap ℚ_[M.p] M.k).injective
  refine ⟨R, ?_, ?_⟩
  · intro a b hab
    have hZW' : LiesOver M.k M.L (Z b) (R a) := by
      rw [hab]
      exact hZW b
    obtain ⟨σ, hσ⟩ := exists_smul_eq_of_liesOver_of_charZero (hZW a) hZW'
    have hs := htranslate a b σ hσ
    have hσH : (j σ : Pi1 K F) ∈ H := hιH ⟨σ, (hj σ).symm⟩
    have haH := a.2.2 _ (hγB (res M.k M.L σ))
    rw [← hs] at haH
    have hd := mul_mem haH (inv_mem hσH)
    have heq : a.val * (b.val⁻¹ * (j σ : Pi1 K F) * a.val) * a.val⁻¹ *
        (j σ : Pi1 K F)⁻¹ = a.val * b.val⁻¹ := by group
    rw [heq] at hd
    simpa only [mul_inv_rev, inv_inv] using inv_mem hd
  · intro a
    let f : GK M.k M.L →ₜ* Pi1 K F :=
      { toMonoidHom := (MulAut.conj a.val).toMonoidHom.comp (t.toHom.comp γ).toMonoidHom
        continuous_toFun :=
          (continuous_const.mul (t.toHom.comp γ).continuous).mul continuous_const }
    have hres (g : GK M.k M.L) : pi1Res K F (f g) = M.γ g := by
      change pi1Res K F (a.val * t.toHom (M.γ g) * a.val⁻¹) = M.γ g
      rw [map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp a.2.1, t.pi1Res_apply,
        one_mul, inv_one, mul_one]
    have hf (g : GK M.k M.L) : f g ∈ M.ι.toMonoidHom.range := by
      rw [hι]
      refine ⟨a.2.2 _ (hγB g), ?_⟩
      change pi1Res K F (f g) ∈ B
      rw [hres]
      exact hγB g
    refine ⟨hR a, M.exists_pointSection_lift hγ f hf hres (hR a) (hZW a) ?_⟩
    intro σ hσ
    have hs := htranslate a a σ (MulAction.mem_stabilizer_iff.mp hσ)
    calc
      _ = (j σ : Pi1 K F) := (hj σ).symm
      _ = a.val * (a.val⁻¹ * (j σ : Pi1 K F) * a.val) * a.val⁻¹ := by group
      _ = _ := congrArg (fun x : Pi1 K F ↦ a.val * x * a.val⁻¹) hs

namespace LocalCurve

variable {B : Subgroup (GK K F)} {D : Subgroup (Pi1 K F)} (M : LocalCurve B D)

/-- The closed derived subgroup of `D` pulls back to the local closed geometric commutator. -/
theorem mem_closure_commutator {x : Pi1 M.k M.L}
    (hx : M.ι x ∈ (⁅D, D⁆ : Subgroup (Pi1 K F)).topologicalClosure) :
    x ∈ (⁅(pi1Res M.k M.L).ker, (pi1Res M.k M.L).ker⁆ :
      Subgroup (Pi1 M.k M.L)).topologicalClosure := by
  have : CharZero M.k := charZero_of_injective_algebraMap (algebraMap ℚ_[M.p] M.k).injective
  have : CharZero M.L := charZero_of_injective_algebraMap (algebraMap M.k M.L).injective
  have : IsClosed (inertiaKernel K F : Set Gal(Ω F / F)) := Subgroup.isClosed_topologicalClosure _
  let E := (pi1Res M.k M.L).ker
  have he : (⁅E, E⁆ : Subgroup (Pi1 M.k M.L)).map M.ι.toMonoidHom = ⁅D, D⁆ := by
    rw [Subgroup.map_commutator, M.map_ker]
  rw [← he] at hx
  obtain ⟨y, hy, hyx⟩ := M.ι.continuous.isClosedMap.closure_image_subset
    (⁅E, E⁆ : Subgroup (Pi1 M.k M.L)) hx
  exact M.injective hyx ▸ hy

/-- Apply the local Abel test after lifting the conjugator and pulling back the differences. -/
theorem eq_of_conj_mod_commutator {R S : Place M.k M.L} (hR : R.IsRational) (hS : S.IsRational)
    {u v : GaloisSection M.k M.L} (hu : IsPointSection M.k M.L R u)
    (hv : IsPointSection M.k M.L S v) {d : Pi1 K F} (hd : d ∈ D)
    (h : ∀ g, d * M.ι (u.toHom g) * d⁻¹ * (M.ι (v.toHom g))⁻¹ ∈
      (⁅D, D⁆ : Subgroup (Pi1 K F)).topologicalClosure) : R = S := by
  obtain ⟨c, hc, hcd⟩ := show d ∈ (pi1Res M.k M.L).ker.map M.ι.toMonoidHom by
    rw [M.map_ker]
    exact hd
  change M.ι c = d at hcd
  refine eq_of_local_pointSections_conj_mod_commutator M.p M.curve M.genus_ge hR hS hu hv
    ⟨c, hc, fun g => M.mem_closure_commutator ?_⟩
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, hcd]
  exact h g

end LocalCurve

/-! ### Diagonal local marks: the abelian marks and the local section theorem -/

/-- The local marks of draft Cor 9.4 (`cor:full`), before the abelian test of §6
(`sec:solv`). For each local comparison with continuous Galois map and surjective
restriction to constants, a rational place induces the pullback of `f`. -/
def HasLocalMarks (f : GK K F → Pi1 K F) : Prop :=
  ∀ (V : ValuationSubring (Kbar K F))
    (M : LocalCurve (decompositionSubgroup K V) (pi1Res K F).ker),
    Continuous M.γ → Function.Surjective (pi1Res M.k M.L) →
      ∃ (R : Place M.k M.L) (v : GaloisSection M.k M.L),
        R.IsRational ∧ IsPointSection M.k M.L R v ∧
          ∀ g, M.ι (v.toHom g) = f (M.γ g)

/-- **Local section theorem in draft Cor 9.4** (`cor:full`). Lift the restriction of
`s` through the comparison on fundamental groups and apply `OpenAIInputs.pAdicSection`.
The input applies at every finite place, including those above 2. -/
theorem GaloisSection.hasLocalMarks [NumberField K] (oai : OpenAIInputs)
    (s : GaloisSection K F) : HasLocalMarks s.toHom := by
  intro V M hγ hsurj
  have hlift (g : GK M.k M.L) : ∃ z : Pi1 M.k M.L,
      pi1Res M.k M.L z = g ∧ M.ι z = s.toHom (M.γ g) := by
    obtain ⟨y, hy⟩ := hsurj g
    have hd : s.toHom (M.γ g) / M.ι y ∈ (pi1Res K F).ker := by
      rw [MonoidHom.div_mem_ker_iff, s.pi1Res_apply, M.commutes, hy]
    obtain ⟨x, hx, hxy⟩ := M.map_ker.ge hd
    change M.ι x = s.toHom (M.γ g) / M.ι y at hxy
    refine ⟨x * y, ?_, ?_⟩
    · rw [map_mul, MonoidHom.mem_ker.mp hx, one_mul, hy]
    · rw [map_mul, hxy, div_mul_cancel]
  choose f hf hι using hlift
  have hmul (g h : GK M.k M.L) : f (g * h) = f g * f h := by
    apply M.injective
    simp only [map_mul, hι]
  have hcont : Continuous f := by
    have : CharZero M.k := charZero_of_injective_algebraMap (algebraMap ℚ_[M.p] M.k).injective
    have : CharZero M.L := charZero_of_injective_algebraMap (algebraMap M.k M.L).injective
    have : IsClosed (inertiaKernel K F : Set Gal(Ω F / F)) := Subgroup.isClosed_topologicalClosure _
    have he : Topology.IsEmbedding M.ι :=
      (M.ι.continuous.isClosedEmbedding M.injective).isEmbedding
    rw [he.continuous_iff, show M.ι ∘ f = s.toHom ∘ M.γ from funext hι]
    exact s.toHom.continuous.comp hγ
  let v : GaloisSection M.k M.L :=
    { toHom := ⟨MonoidHom.mk' f hmul, hcont⟩
      isSection := by
        intro g σ hσ
        change pi1Res M.k M.L (σ : Pi1 M.k M.L) = g
        rw [hσ]
        exact hf g }
  obtain ⟨R, ⟨hR, hv⟩, -⟩ := (oai.pAdicSection M.p M.k M.L M.curve M.genus_ge).1 v
  exact ⟨R, v, hR, hv, hι⟩

/-- The simultaneous logarithm test of §6 (`eq:mv`) on each geometrically abelian
cover pointed by `f`. The equivalence `e` allows a change of algebraic closure
between the Galois groups used for Kummer theory and for the curve. -/
def PassesPointedLogTests [NumberField K] (f : GK K F → Pi1 K F) : Prop :=
  ∀ (U : OpenSubgroup (Pi1 K F)),
    (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure ≤
      U.toSubgroup →
    ∀ (hU : ∀ g, f g ∈ U) (e : SAV.GK K ≃* GK K F), Continuous e →
      PartI.PassesLogTest (e.symm.toMonoidHom.comp ((pi1Res K F).comp U.toSubgroup.subtype))
        (fun g => (⟨f (e g), hU (e g)⟩ : U))

/-- Draft Prop 9.1 (`prop:pairtest`) for a full section. Restrict its codomain to the
pointed subgroup, pull back the Kummer cocycles and take simultaneous logarithms. -/
theorem GaloisSection.passesPointedLogTests [NumberField K] (s : GaloisSection K F) :
    PassesPointedLogTests s.toHom := by
  intro U _ hU e he
  let u : SAV.GK K →* U :=
    (s.toHom.toMonoidHom.comp e.toMonoidHom).codRestrict U.toSubgroup (fun g => hU (e g))
  have hu : Continuous u := (s.toHom.continuous.comp he).subtype_mk (fun g => hU (e g))
  refine PartI.PassesCoverTest.log (PartI.passesCoverTest_of_section _ u hu ?_)
  intro g
  change e.symm (pi1Res K F (s.toHom (e g))) = g
  rw [s.pi1Res_apply, e.symm_apply_apply]

/-- The arithmetic subgroup of the cover pointed by a geometrically abelian section.
The section descends modulo the geometric subgroup of the cover. The inverse image
of its range is open by the continuous projection onto the geometric factor.
This constructs the pointed subgroups used in draft Criterion 6.1 (`crit:sc`). -/
private theorem exists_open_pointedSubgroup_of_section_mod
    {E G : Type*} [Group E] [Group G] [TopologicalSpace E] [IsTopologicalGroup E]
    [TopologicalSpace G] (π : E →* G) (hπ : Continuous π)
    (f : G → E) (hf : Continuous f) (hres : ∀ g, π (f g) = g)
    (N D : Subgroup E) [D.Normal] (hND : N ≤ D) (hD : D ≤ π.ker)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈ N)
    (hopen : IsOpen ((π.ker.subtype : π.ker → E) ⁻¹' (D : Set E))) :
    ∃ H : OpenSubgroup E, (∀ g, f g ∈ H) ∧ H.toSubgroup ⊓ π.ker = D := by
  let q := QuotientGroup.mk' D
  have hmem (x y : E) : x * y⁻¹ ∈ D ↔ q x = q y := by
    rw [← QuotientGroup.eq_one_iff (N := D)]
    change q (x * y⁻¹) = 1 ↔ q x = q y
    rw [map_mul, map_inv, mul_inv_eq_one]
  let s : G →* E ⧸ D := MonoidHom.mk' (fun g ↦ q (f g)) fun g h ↦
    ((hmem _ _).mp (hND (hab g h))).trans (map_mul q _ _)
  let H := s.range.comap q
  let r := QuotientGroup.lift D π hD
  have hH (x : E) : x ∈ H ↔ x * (f (π x))⁻¹ ∈ D := by
    rw [hmem]
    change (∃ g, s g = q x) ↔ q x = q (f (π x))
    constructor
    · rintro ⟨g, hg⟩
      have he := congrArg r hg
      change π (f g) = π x at he
      rw [hres g] at he
      exact hg.symm.trans (congrArg (fun y ↦ q (f y)) he)
    · intro hx
      exact ⟨π x, hx.symm⟩
  let p : E → π.ker := fun x ↦ ⟨x * (f (π x))⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hres (π x), mul_inv_cancel]⟩
  have hp : Continuous p := (continuous_id.mul (hf.comp hπ).inv).subtype_mk _
  have hHopen : IsOpen (H : Set E) := by
    have he : (H : Set E) = p ⁻¹' ((π.ker.subtype : π.ker → E) ⁻¹' (D : Set E)) :=
      Set.ext hH
    rw [he]
    exact hopen.preimage hp
  refine ⟨⟨H, hHopen⟩, fun g ↦ ⟨g, rfl⟩, ?_⟩
  have hf1 : f 1 ∈ D := (QuotientGroup.eq_one_iff (f 1)).mp s.map_one
  ext x
  constructor
  · rintro ⟨hx, hxπ⟩
    have hxD := (hH x).mp hx
    rw [MonoidHom.mem_ker.mp hxπ] at hxD
    have h := mul_mem hxD hf1
    rwa [inv_mul_cancel_right] at h
  · intro hx
    have hxπ := hD hx
    refine ⟨(hH x).mpr ?_, hxπ⟩
    rw [MonoidHom.mem_ker.mp hxπ]
    exact mul_mem hx (inv_mem hf1)

/-- Transport conjugacy of two homomorphisms from the stabilizer of a point to the
stabilizer of its translate. -/
private theorem conj_eq_of_mem_stabilizer_smul
    {G E X : Type*} [Group G] [Group E] [MulAction G X]
    (s t : G →* E) {x : X} {b : E}
    (h : ∀ g ∈ MulAction.stabilizer G x, b * t g * b⁻¹ = s g)
    (γ : G) {g : G} (hg : g ∈ MulAction.stabilizer G (γ • x)) :
    (s γ * b * (t γ)⁻¹) * t g * (s γ * b * (t γ)⁻¹)⁻¹ = s g := by
  have hg' : γ⁻¹ * g * γ ∈ MulAction.stabilizer G x := by
    have hx := MulAction.mem_stabilizer_iff.mp hg
    apply MulAction.mem_stabilizer_iff.mpr
    rw [mul_smul, mul_smul, hx, inv_smul_smul]
  have h' := h _ hg'
  simp only [map_mul, map_inv] at h'
  calc
    _ = s γ * (b * ((t γ)⁻¹ * t g * t γ) * b⁻¹) * (s γ)⁻¹ := by group
    _ = s γ * ((s γ)⁻¹ * s g * s γ) * (s γ)⁻¹ := by rw [h']
    _ = s g := by group

/-- Transport a geometric conjugator to a different prolongation in the geometrically
abelian quotient. Draft Corollary 9.4 (`cor:full`) and Criterion 6.1 (`crit:sc`). -/
private theorem transport_conjugator (f : GK K F → Pi1 K F)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    {t : GaloisSection K F} {V : ValuationSubring (Kbar K F)} {b : Pi1 K F}
    (hb : b ∈ (pi1Res K F).ker)
    (h : ∀ g ∈ decompositionSubgroup K V, b * t.toHom g * b⁻¹ = f g) (γ : GK K F) :
    ∃ a ∈ (pi1Res K F).ker, ∀ g ∈ decompositionSubgroup K (γ • V),
      a * t.toHom g * a⁻¹ * (f g)⁻¹ ∈
        (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure := by
  let Δ := (pi1Res K F).ker
  let N := (⁅Δ, Δ⁆ : Subgroup (Pi1 K F)).topologicalClosure
  have : N.Normal := Subgroup.is_normal_topologicalClosure _
  let q := QuotientGroup.mk' N
  let s : GK K F →* Pi1 K F ⧸ N := MonoidHom.mk' (fun g ↦ q (f g)) fun g h ↦ by
    have hq : q (f (g * h) * (f g * f h)⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hab g h)
    simpa only [map_mul, map_inv, mul_inv_eq_one] using hq
  let tq := q.comp t.toHom.toMonoidHom
  have hq (g : GK K F) (hg : g ∈ decompositionSubgroup K V) :
      q b * tq g * (q b)⁻¹ = s g := by
    change q b * q (t.toHom g) * (q b)⁻¹ = q (f g)
    rw [← map_inv, ← map_mul, ← map_mul, h g hg]
  let a := f γ * b * (t.toHom γ)⁻¹
  have ha : a ∈ (pi1Res K F).ker := by
    change f γ * b * (t.toHom γ)⁻¹ ∈ (pi1Res K F).ker
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hb,
      hres γ, t.pi1Res_apply, mul_one, mul_inv_cancel]
  have hqa : q a = s γ * q b * (tq γ)⁻¹ := by
    change q (f γ * b * (t.toHom γ)⁻¹) = q (f γ) * q b * (q (t.toHom γ))⁻¹
    rw [map_mul, map_mul, map_inv]
  refine ⟨a, ha, fun g hg ↦ ?_⟩
  have hgq : q a * tq g * (q a)⁻¹ = s g := by
    rw [hqa]
    exact conj_eq_of_mem_stabilizer_smul s tq (x := V) (b := q b) hq γ hg
  apply (QuotientGroup.eq_one_iff (N := N) _).mp
  change q (a * t.toHom g * a⁻¹ * (f g)⁻¹) = 1
  rw [map_mul, map_mul, map_mul, map_inv, map_inv]
  change q a * tq g * (q a)⁻¹ * (s g)⁻¹ = 1
  rw [hgq, mul_inv_cancel]

/-- For each normal open geometric subgroup in the abelian tower of §6
(`sec:solv`), there is a pointed arithmetic cover on which the logarithm
test (`eq:mv`) requires Kummer representatives only at finite places. -/
def HasFiniteCoverTests [NumberField K] (f : GK K F → Pi1 K F) : Prop :=
  ∀ (D : Subgroup (Pi1 K F)) [D.Normal],
    (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure ≤ D →
    D ≤ (pi1Res K F).ker →
    IsOpen ((pi1Res K F).ker.subtype ⁻¹' (D : Set (Pi1 K F))) →
    ∃ (U : OpenSubgroup (Pi1 K F)) (hU : ∀ g, f g ∈ U),
      U.toSubgroup ⊓ (pi1Res K F).ker = D ∧
        ∀ e : SAV.GK K ≃* GK K F, Continuous e →
          PartI.PassesFiniteLogTest
            (e.symm.toMonoidHom.comp ((pi1Res K F).comp U.toSubgroup.subtype))
            (fun g => (⟨f (e g), hU (e g)⟩ : U))

/-- Point the covers using the section modulo the geometric commutator.
The representative respects the relations at infinity, so we can restrict
the test of Proposition 9.1 (`prop:pairtest`) to finite places. -/
theorem PassesPointedLogTests.finite [NumberField K] {f : GK K F → Pi1 K F}
    (htests : PassesPointedLogTests f) (hcont : Continuous f) (h1 : f 1 = 1)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (hreal : ∀ g, g ^ 2 = 1 → f g ^ 2 = 1) : HasFiniteCoverTests f := by
  intro D _ hND hD hopen
  have hπ : Continuous (pi1Res K F) :=
    (QuotientGroup.isQuotientMap_mk (inertiaKernel K F)).continuous_iff.mpr (continuous_res K F)
  obtain ⟨U, hU, hUD⟩ := exists_open_pointedSubgroup_of_section_mod
    (pi1Res K F) hπ f hcont hres _ D hND hD hab hopen
  have hNU := hND.trans (hUD.ge.trans inf_le_left)
  refine ⟨U, hU, hUD, fun e he ↦ (htests U hNU hU e he).finite ?_ ?_ ?_⟩
  · apply Subtype.ext
    change f (e 1) = 1
    rw [map_one, h1]
  · intro g
    change e.symm (pi1Res K F (f (e g))) = g
    rw [hres, e.symm_apply_apply]
  · intro g hg
    apply Subtype.ext
    change f (e g) ^ 2 = 1
    exact hreal _ (by rw [← map_pow, hg, map_one])

/-- The diagonal conclusion of Criterion 6.1 (`crit:sc`) for one prolongation
above each odd place. The two paths, from the global point and from the local
mark, give point sections of the same local rational place. -/
def HasSameLocalMark (f : GK K F → Pi1 K F) (P : Place K F)
    (V : ValuationSubring (Kbar K F)) : Prop :=
  ∃ (M : LocalCurve (decompositionSubgroup K V) (pi1Res K F).ker)
    (R : Place M.k M.L) (u v : GaloisSection M.k M.L) (t : GaloisSection K F),
    R.IsRational ∧ IsPointSection M.k M.L R u ∧ IsPointSection M.k M.L R v ∧
      IsPointSection K F P t ∧ (∀ g, M.ι (u.toHom g) = t.toHom (M.γ g)) ∧
        ∀ g, M.ι (v.toHom g) = f (M.γ g)

/-- Change the two paths at the common local mark and the global path at
the rational point in draft Corollary 9.4 (`cor:full`). -/
theorem HasSameLocalMark.exists_conj [NumberField K] {f : GK K F → Pi1 K F}
    {P : Place K F} {V : ValuationSubring (Kbar K F)} (h : HasSameLocalMark f P V)
    (hP : P.IsRational) {t : GaloisSection K F} (ht : IsPointSection K F P t) :
    ∃ b ∈ (pi1Res K F).ker, ∀ g ∈ decompositionSubgroup K V,
      b * t.toHom g * b⁻¹ = f g := by
  obtain ⟨M, R, u, v, t', hR, hu, hv, ht', huι, hvι⟩ := h
  have : CharZero M.k := charZero_of_injective_algebraMap (algebraMap ℚ_[M.p] M.k).injective
  obtain ⟨a, ha, he⟩ := hu.exists_conj_of_charZero hR hv
  obtain ⟨c, hc, htc⟩ := ht.exists_conj hP ht'
  have haι : M.ι a ∈ (pi1Res K F).ker := by
    rw [MonoidHom.mem_ker, M.commutes, MonoidHom.mem_ker.mp ha, map_one]
  refine ⟨M.ι a * c, mul_mem haι hc, fun g hg ↦ ?_⟩
  rw [← M.range_γ] at hg
  obtain ⟨x, rfl⟩ := hg
  calc
    _ = M.ι a * (c * t.toHom (M.γ x) * c⁻¹) * (M.ι a)⁻¹ := by group
    _ = f (M.γ x) := by
      rw [htc, ← huι, ← map_inv, ← map_mul, ← map_mul, he, hvι]

/-! ### The abelian tests of Lemma 9.3 on the pointed cover

Let `H = s.pointedSubgroup U` be the group of the pointed cover `Y`, and `D = Δ_X ∩ U` its
geometric group, so that `D / D'` is `T̂ J_Y` for the closed derived subgroup `D'` of `D`.
Over an open subgroup `G'` of `G_K` fixing every sheet `a⁻¹ H` over `x`, the test `y' = y_a` of
draft Lemma 9.3 (`lem:fibre`) for the lift `y_a` of `x` with this sheet is the Abel embedding of
`Y` based at `y_a`. Its class in `H¹(G', D / D')` is the cocycle `g ↦ s(g) (a t(g) a⁻¹)⁻¹`. The
test holds at a place `V` when this class vanishes on `D_V ∩ G'`, that is when, for some
`d ∈ D`, every `s(g) (d a t(g) a⁻¹ d⁻¹)⁻¹` with `g ∈ D_V ∩ G'` lies in `D'`. -/

/-- The test for the sheet of `a` at `V` in draft Lemma 9.3 (`lem:fibre`).
One conjugator must work on the whole local group over the splitting field. -/
def GaloisSection.SheetTest (s t : GaloisSection K F) (U : OpenNormalSubgroup (Pi1 K F))
    (G' : OpenSubgroup (GK K F)) (a : Pi1 K F) (V : ValuationSubring (Kbar K F)) : Prop :=
  let D := (pi1Res K F).ker ⊓ U.toSubgroup
  ∃ d ∈ D, ∀ g ∈ decompositionSubgroup K V, g ∈ G' →
    s.toHom g * (d * (a * t.toHom g * a⁻¹) * d⁻¹)⁻¹ ∈
      (⁅D, D⁆ : Subgroup (Pi1 K F)).topologicalClosure

/-- The elements passing the test of draft Lemma 9.3 (`lem:fibre`) individually.
Here the conjugator can depend on the element. -/
def GaloisSection.sheetTestSet (s t : GaloisSection K F) (U : OpenNormalSubgroup (Pi1 K F))
    (a : Pi1 K F) : Set (GK K F) :=
  let D := (pi1Res K F).ker ⊓ U.toSubgroup
  {g | ∃ d ∈ D, s.toHom g * (d * (a * t.toHom g * a⁻¹) * d⁻¹)⁻¹ ∈
    (⁅D, D⁆ : Subgroup (Pi1 K F)).topologicalClosure}

/-- A fixed sheet gives conjugacy modulo `U`. Projection to the constants determines
which element of the splitting occurs in the pointed subgroup. -/
theorem GaloisSection.conj_mul_inv_mem_of_mem_pointedSubgroup {s t : GaloisSection K F}
    {U : OpenNormalSubgroup (Pi1 K F)} {a : Pi1 K F} (ha : a ∈ (pi1Res K F).ker)
    {g : GK K F} (hg : a * t.toHom g * a⁻¹ ∈ s.pointedSubgroup U) :
    a * t.toHom g * a⁻¹ * (s.toHom g)⁻¹ ∈ U := by
  unfold pointedSubgroup at hg
  obtain ⟨d, hd, _, ⟨h, rfl⟩, he⟩ := Subgroup.mem_sup_of_normal_left.mp hg
  change d * s.toHom h = a * t.toHom g * a⁻¹ at he
  have hh := congrArg (pi1Res K F) he
  rw [map_mul, MonoidHom.mem_ker.mp hd.1, s.pi1Res_apply, one_mul, map_mul, map_mul,
    map_inv, MonoidHom.mem_ker.mp ha, t.pi1Res_apply, one_mul, inv_one, mul_one] at hh
  rw [← he, hh, mul_inv_cancel_right]
  exact hd.2

section TateComparison

open TauCeti
open scoped TensorProduct nonZeroDivisors

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

open Filter
open scoped Topology
open OAI.NumberTheory.Transcendence (eventually_krull_apply_eq)

/-- The closed commutator subgroup of the geometric group is detected by its
continuous finite abelian quotients. -/
private theorem mem_derived_of_finite_abelian [NumberField K] (D : Subgroup (Pi1 K F))
    (x : D) (hx : ∀ (A : Type) [CommGroup A] [Finite A] (φ : D →* A),
      IsOpen (φ.ker : Set D) → φ x = 1) :
    x.val ∈ (⁅D, D⁆ : Subgroup (Pi1 K F)).topologicalClosure := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let C := (⁅D, D⁆ : Subgroup (Pi1 K F)).topologicalClosure
  by_contra hn
  let q := QuotientGroup.mk' (inertiaKernel K F)
  have hopen : IsOpen {v : Gal(Ω F / F) | x.val * q v ∉ C} :=
    (Subgroup.isClosed_topologicalClosure _).isOpen_compl.preimage
      (continuous_const.mul QuotientGroup.continuous_mk)
  have hone : (1 : Gal(Ω F / F)) ∈ {v | x.val * q v ∉ C} := by
    change x.val * q 1 ∉ C
    simpa only [map_one, mul_one] using hn
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hopen hone
  let U : OpenNormalSubgroup (Pi1 K F) :=
    { toSubgroup := V.toSubgroup.map q
      isOpen' := QuotientGroup.isOpenMap_coe _ V.toOpenSubgroup.isOpen
      isNormal' := V.isNormal'.map q (QuotientGroup.mk'_surjective _) }
  have hU (z : U) : x.val * z.val ∉ C := by
    obtain ⟨v, hv, he⟩ := z.property
    rw [← he]
    exact hV hv
  let f := (QuotientGroup.mk' U.toSubgroup).comp D.subtype
  let φ : D →* Abelianization f.range := Abelianization.of.comp f.rangeRestrict
  have : Finite (Pi1 K F ⧸ U.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ U.toOpenSubgroup.isOpen
  have hfopen : IsOpen (f.ker : Set D) := by
    have hcoe : Continuous ((↑) : D → Pi1 K F) := continuous_subtype_val
    convert U.toOpenSubgroup.isOpen.preimage hcoe using 1
    ext d
    exact QuotientGroup.eq_one_iff d.val
  have hle : f.ker ≤ φ.ker := by
    intro d hd
    rw [← MonoidHom.ker_rangeRestrict f, MonoidHom.mem_ker] at hd
    change Abelianization.of (f.rangeRestrict d) = 1
    rw [hd, map_one]
  have hx' : f.rangeRestrict x ∈ commutator f.range := by
    rw [← Abelianization.ker_of]
    exact hx _ φ (Subgroup.isOpen_mono hle hfopen)
  have himage : (commutator D).map f.rangeRestrict = commutator f.range := by
    change Subgroup.map f.rangeRestrict ⁅(⊤ : Subgroup D), ⊤⁆ =
      ⁅(⊤ : Subgroup f.range), ⊤⁆
    rw [Subgroup.map_commutator, Subgroup.map_top,
      f.rangeRestrict.range_eq_top_of_surjective f.rangeRestrict_surjective]
  rw [← himage] at hx'
  obtain ⟨y, hy, he⟩ := hx'
  have hy' : y.val ∈ C := by
    apply Subgroup.le_topologicalClosure
    have hm : Subgroup.map D.subtype (commutator D) = ⁅D, D⁆ := by
      change Subgroup.map D.subtype ⁅(⊤ : Subgroup D), ⊤⁆ = _
      rw [Subgroup.map_commutator, Subgroup.map_top, D.range_subtype]
    rw [← hm]
    exact ⟨y, hy, rfl⟩
  have he' : QuotientGroup.mk' U.toSubgroup x.val = QuotientGroup.mk' U.toSubgroup y.val :=
    (congrArg Subtype.val he).symm
  have hz : x.val⁻¹ * y.val ∈ U.toSubgroup := QuotientGroup.eq.mp he'
  apply hU ⟨_, hz⟩
  change x.val * (x.val⁻¹ * y.val) ∈ C
  simpa only [← mul_assoc, mul_inv_cancel, one_mul] using hy'

private theorem map_gal_mul (J : SAV.AbVar K) (σ τ : Gal(Ω F / F)) (p : J.Point (Ω F)) :
    J.map ((σ * τ).toAlgHom.restrictScalars K) p =
      J.map (σ.toAlgHom.restrictScalars K) (J.map (τ.toAlgHom.restrictScalars K) p) :=
  J.map_comp (σ.toAlgHom.restrictScalars K) (τ.toAlgHom.restrictScalars K) p

/-- The differences on a division fibre descend to constant torsion points.
If inertia fixes the division point, a difference depends only on the class in `π₁`.
This is the Kummer construction used for the Abel tests in Lemma 9.3 (`lem:fibre`). -/
theorem exists_divisionCocycle [NumberField K] (J : SAV.AbVar K) (H : Subgroup (Pi1 K F))
    (a : J.Point (Ω F)) (N : ℕ) (hN : 0 < N) (b : J.Point (Ω F)) (hb : N • b = a)
    (hfix : ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ H →
      J.map (σ.toAlgHom.restrictScalars K) a = a)
    (hI : ∀ σ ∈ inertiaKernel K F, J.map (σ.toAlgHom.restrictScalars K) b = b) :
    ∃ c : H → J.Point (Kbar K F),
      ∀ (σ : Gal(Ω F / F)) (hσ : (σ : Pi1 K F) ∈ H),
        J.map (Kbar K F).val (c ⟨σ, hσ⟩) = J.map (σ.toAlgHom.restrictScalars K) b - b := by
  classical
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have hex (x : H) : ∃ t : J.Point (Kbar K F),
      ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) = x.val →
        J.map (Kbar K F).val t = J.map (σ.toAlgHom.restrictScalars K) b - b := by
    obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective x.val
    have hσH : (σ : Pi1 K F) ∈ H := hσ.symm ▸ x.property
    have ht : N • (J.map (σ.toAlgHom.restrictScalars K) b - b) = 0 := by
      rw [smul_sub, ← map_nsmul, hb, hfix σ hσH, sub_self]
    obtain ⟨t, -, ht⟩ := SAV.PowAPI.desc J hN (Kbar K F).val _ ht
    refine ⟨t, fun τ hτ ↦ ?_⟩
    have hστ : σ⁻¹ * τ ∈ inertiaKernel K F := QuotientGroup.eq.mp (hσ.trans hτ.symm)
    have hmul : σ * (σ⁻¹ * τ) = τ := by group
    have hact : J.map (τ.toAlgHom.restrictScalars K) b =
        J.map (σ.toAlgHom.restrictScalars K) b :=
      calc
        J.map (τ.toAlgHom.restrictScalars K) b =
            J.map ((σ * (σ⁻¹ * τ)).toAlgHom.restrictScalars K) b := by rw [hmul]
        _ = J.map (σ.toAlgHom.restrictScalars K) b := by
          rw [map_gal_mul, hI _ hστ]
    rw [ht, hact]
  choose c hc using hex
  exact ⟨c, fun σ hσ ↦ hc ⟨σ, hσ⟩ σ rfl⟩

/-- The Kummer differences satisfy the crossed relation with the action on the constants
induced by restriction to `K̄`, as used in the Abel tests of Lemma 9.3 (`lem:fibre`). -/
theorem divisionCocycle_crossed (J : SAV.AbVar K) (H : Subgroup (Pi1 K F))
    (b : J.Point (Ω F)) (c : H → J.Point (Kbar K F))
    (hc : ∀ (σ : Gal(Ω F / F)) (hσ : (σ : Pi1 K F) ∈ H),
      J.map (Kbar K F).val (c ⟨σ, hσ⟩) = J.map (σ.toAlgHom.restrictScalars K) b - b) :
    ∀ x y, c (x * y) = c x + J.map (pi1Res K F x.val).toAlgHom (c y) := by
  intro x y
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective x.val
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective y.val
  have hσH : (σ : Pi1 K F) ∈ H := hσ.symm ▸ x.property
  have hτH : (τ : Pi1 K F) ∈ H := hτ.symm ▸ y.property
  have hx : (⟨σ, hσH⟩ : H) = x := Subtype.ext hσ
  have hy : (⟨τ, hτH⟩ : H) = y := Subtype.ext hτ
  have hστ : ((σ * τ : Gal(Ω F / F)) : Pi1 K F) ∈ H := H.mul_mem hσH hτH
  have hxy : (⟨(σ * τ : Gal(Ω F / F)), hστ⟩ : H) = x * y :=
    Subtype.ext (congrArg₂ (· * ·) hσ hτ)
  have he : (σ.toAlgHom.restrictScalars K).comp (Kbar K F).val =
      (Kbar K F).val.comp (pi1Res K F x.val).toAlgHom := by
    rw [← hσ]
    exact AlgHom.ext fun t ↦ (res_apply_coe K F σ t).symm
  apply J.map_injective (Kbar K F).val
  rw [← hxy, hc, map_add, ← J.map_comp, ← he, J.map_comp, ← hx, ← hy, hc, hc,
    map_sub, map_gal_mul]
  abel

/-- The finite-level division-point difference descends to a locally constant map
on the subgroup of the pointed cover, as used in draft Lemma 9.3 (`lem:fibre`). -/
private theorem isLocallyConstant_division_diff [NumberField K] (J : SAV.AbVar K)
    (H : Subgroup (Pi1 K F)) (b : J.Point (Ω F)) (c : H → J.Point (Kbar K F))
    (hc : ∀ (σ : Gal(Ω F / F)) (hσ : (σ : Pi1 K F) ∈ H),
      J.map (Kbar K F).val (c ⟨σ, hσ⟩) = J.map (σ.toAlgHom.restrictScalars K) b - b) :
    IsLocallyConstant c := by
  have hb := isLocallyConstant_functionFieldOrbit J b
  let q : Gal(Ω F / F) → Pi1 K F := QuotientGroup.mk
  let r := (H : Set (Pi1 K F)).restrictPreimage q
  have hr : Topology.IsQuotientMap r :=
    ((QuotientGroup.isOpenQuotientMap_mk (N := inertiaKernel K F)).restrictPreimage
      (H : Set (Pi1 K F))).isQuotientMap
  have hcr : IsLocallyConstant (c ∘ r) := by
    refine IsLocallyConstant.desc _ (J.map (Kbar K F).val) ?_ (J.map_injective _)
    have he : J.map (Kbar K F).val ∘ (c ∘ r) =
        (fun σ : Gal(Ω F / F) ↦ J.map (σ.toAlgHom.restrictScalars K) b - b) ∘ Subtype.val :=
      funext fun σ ↦ hc σ.val σ.property
    rw [he]
    exact (hb.comp (fun z ↦ z - b)).comp_continuous continuous_subtype_val
  intro s
  apply hr.isOpen_preimage.mp
  rw [← Set.preimage_comp]
  exact hcr s

/-- On the geometric subgroup the division cocycle is additive and equivariant for
conjugation by the section. Draft Lemma 9.3 (`lem:fibre`). -/
private theorem restrict_division (J : SAV.AbVar K)
    (H D : Subgroup (Pi1 K F)) [D.Normal] (hle : D ≤ H) (hD : D ≤ (pi1Res K F).ker)
    (s : GaloisSection K F) (hs : ∀ g, s.toHom g ∈ H) (c : H → J.Point (Kbar K F))
    (hc : ∀ x y, c (x * y) = c x + J.map (pi1Res K F x.val).toAlgHom (c y)) :
    let d := fun x : D ↦ c (Subgroup.inclusion hle x)
    (∀ x y, d (x * y) = d x + d y) ∧
      (∀ g x, d (MulAut.conjNormal (s.toHom g) x) = J.map g.toAlgHom (d x)) := by
  dsimp only
  have hresD (x : D) : pi1Res K F (Subgroup.inclusion hle x).val = 1 :=
    MonoidHom.mem_ker.mp (hD x.2)
  have hmap1 (z : J.Point (Kbar K F)) : J.map (1 : GK K F).toAlgHom z = z := J.map_id z
  constructor
  · intro x y
    rw [map_mul, hc, hresD x, hmap1]
  · intro g x
    let a : H := ⟨s.toHom g, hs g⟩
    let X : H := Subgroup.inclusion hle x
    let Y : H := Subgroup.inclusion hle (MulAut.conjNormal (s.toHom g) x)
    have hax : a * X = Y * a := by
      apply Subtype.ext
      change s.toHom g * x.val = (s.toHom g * x.val * (s.toHom g)⁻¹) * s.toHom g
      rw [inv_mul_cancel_right]
    have ha : pi1Res K F a.val = g := s.pi1Res_apply g
    have hY : pi1Res K F Y.val = 1 := hresD (MulAut.conjNormal (s.toHom g) x)
    have h := congrArg c hax
    rw [hc a X, hc Y a, ha, hY, hmap1, add_comm (c Y) (c a)] at h
    exact (add_left_cancel h).symm

/-- For the Abel tests in Lemma 9.3 (`lem:fibre`), a geometric automorphism that fixes
one division point at each prime-power level fixes the whole division fibre at every
positive level. The differences of division points are constant torsion points. -/
private theorem fixed_all_division [NumberField K] (J : SAV.AbVar K)
    (a : J.Point (Ω F)) (σ : Gal(Ω F / F)) (hσ : res K F σ = 1)
    (hp : ∀ (p : Nat.Primes) (n : ℕ), ∃ y : J.Point (Ω F),
      (p.val ^ n : ℕ) • y = a ∧ J.map (σ.toAlgHom.restrictScalars K) y = y)
    (N : ℕ) (hN : 0 < N) (b : J.Point (Ω F)) (hb : N • b = a) :
    J.map (σ.toAlgHom.restrictScalars K) b = b := by
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have hconst : (σ.toAlgHom.restrictScalars K).comp (Kbar K F).val = (Kbar K F).val := by
    refine AlgHom.ext fun t ↦ ?_
    change σ t = (t : Ω F)
    rw [← res_apply_coe K F σ t, hσ]
    rfl
  induction N using Nat.recOnPrimeCoprime generalizing b with
  | zero => omega
  | prime_pow p n hp' =>
    obtain ⟨y, hy, hfy⟩ := hp ⟨p, hp'⟩ n
    have ht : (p ^ n : ℕ) • (b - y) = 0 := by
      change (p ^ n : ℕ) • y = a at hy
      rw [smul_sub, hb, hy, sub_self]
    obtain ⟨t, -, ht⟩ := SAV.PowAPI.desc J hN (Kbar K F).val _ ht
    have hdiff : J.map (σ.toAlgHom.restrictScalars K) (b - y) = b - y := by
      rw [← ht, ← J.map_comp, hconst]
    rw [map_sub, hfy, sub_left_inj] at hdiff
    exact hdiff
  | coprime m n hm hn hmn ihm ihn =>
    have hmb : m • (n • b) = a := by rw [← mul_smul, hb]
    have hnb : n • (m • b) = a := by rw [← mul_smul, Nat.mul_comm n m, hb]
    have htm : m • (J.map (σ.toAlgHom.restrictScalars K) b - b) = 0 := by
      rw [smul_sub, ← map_nsmul, ihn (by omega) _ hnb, sub_self]
    have htn : n • (J.map (σ.toAlgHom.restrictScalars K) b - b) = 0 := by
      rw [smul_sub, ← map_nsmul, ihm (by omega) _ hmb, sub_self]
    apply sub_eq_zero.mp
    simpa only [hmn.gcd_eq_one, one_nsmul] using gcd_nsmul_eq_zero.mpr ⟨htm, htn⟩

/-- For Lemma 9.3 (`lem:fibre`), choose a compatible tower of division points
above the generic Abel image. At each level the difference cocycle on the
arithmetic group takes values in the corresponding constant torsion group. -/
private theorem exists_division_tower [NumberField K] (J : SAV.AbVar K)
    (H : Subgroup (Pi1 K F)) (a : J.Point (Ω F))
    (hfix : ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ H →
      J.map (σ.toAlgHom.restrictScalars K) a = a) (p : Nat.Primes) :
    ∃ (b : ℕ → J.Point (Ω F)) (c : ℕ → H → J.Point (Kbar K F)),
      (∀ n, (p.val ^ n : ℕ) • b n = a) ∧
      (∀ n (σ : Gal(Ω F / F)) (hσ : (σ : Pi1 K F) ∈ H),
        J.map (Kbar K F).val (c n ⟨σ, hσ⟩) =
          J.map (σ.toAlgHom.restrictScalars K) (b n) - b n) ∧
      (∀ n x, (p.val ^ n : ℕ) • c n x = 0) ∧
      (∀ n x, p.val • c (n + 1) x = c n x) := by
  choose r hr using SAV.PowAPI.surj J (Ω F) p.property.pos
  let b : ℕ → J.Point (Ω F) := Nat.rec a (fun _ y => r y)
  have hs (n : ℕ) : p.val • b (n + 1) = b n := hr _
  have hb (n : ℕ) : (p.val ^ n : ℕ) • b n = a := by
    induction n with
    | zero => rw [pow_zero, one_smul]; rfl
    | succ n ih => rw [pow_succ, mul_smul, hs, ih]
  have hI (n : ℕ) (σ : Gal(Ω F / F)) (hσ : σ ∈ inertiaKernel K F) :
      J.map (σ.toAlgHom.restrictScalars K) (b n) = b n := by
    apply PointKummer.fixed_division_of_fixed_inertiaKernel J (pow_pos p.property.pos n)
      (b n) _ σ hσ
    intro τ hτ
    rw [hb]
    apply hfix
    rw [(QuotientGroup.eq_one_iff _).mpr hτ]
    exact H.one_mem
  choose c hc using fun n => exists_divisionCocycle J H a (p.val ^ n)
    (pow_pos p.property.pos n) (b n) (hb n) hfix (hI n)
  refine ⟨b, c, hb, hc, ?_, ?_⟩
  · intro n x
    obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective x.val
    have hm : (σ : Pi1 K F) ∈ H := hσ.symm ▸ x.property
    have hx : (⟨σ, hm⟩ : H) = x := Subtype.ext hσ
    apply J.map_injective (Kbar K F).val
    rw [← hx, map_nsmul, hc, smul_sub, ← map_nsmul, hb, hfix σ hm, sub_self, map_zero]
  · intro n x
    obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective x.val
    have hm : (σ : Pi1 K F) ∈ H := hσ.symm ▸ x.property
    have hx : (⟨σ, hm⟩ : H) = x := Subtype.ext hσ
    apply J.map_injective (Kbar K F).val
    rw [← hx, map_nsmul, hc, hc, smul_sub, ← map_nsmul, hs]

/-- The arithmetic cocycle on a tower restricts to an equivariant homomorphism
on the geometric group. Its kernel fixes the chosen division points at every
level. Draft Lemma 9.3 (`lem:fibre`). -/
private theorem exists_division_tateMap [NumberField K] (J : SAV.AbVar K)
    (H D : Subgroup (Pi1 K F)) [D.Normal] (hle : D ≤ H) (hD : D ≤ (pi1Res K F).ker)
    (s : GaloisSection K F) (hs : ∀ g, s.toHom g ∈ H)
    (a : J.Point (Ω F)) (hfix : ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ H →
      J.map (σ.toAlgHom.restrictScalars K) a = a) (p : Nat.Primes) :
    ∃ θ : D → TateModule p.val (J.Point (Kbar K F)),
      (∀ x y, θ (x * y) = θ x + θ y) ∧
      (∀ n, IsLocallyConstant fun x ↦ TateModule.proj n (θ x)) ∧
      (∀ g x, θ (MulAut.conjNormal (s.toHom g) x) =
        TateModule.mapLinearMap (J.map g.toAlgHom) (θ x)) ∧
      (∀ (σ : Gal(Ω F / F)) (hσ : (σ : Pi1 K F) ∈ D), θ ⟨σ, hσ⟩ = 0 →
        ∀ n : ℕ, ∃ y : J.Point (Ω F), (p.val ^ n : ℕ) • y = a ∧
          J.map (σ.toAlgHom.restrictScalars K) y = y) := by
  obtain ⟨b, c, hb, hc, ht, hstep⟩ := exists_division_tower J H a hfix p
  let i := Subgroup.inclusion hle
  let θ (x : D) : TateModule p.val (J.Point (Kbar K F)) := TateModule.mk
    (fun n => ⟨c n (i x), AddSubgroup.torsionBy.nsmul_iff.mpr (ht n (i x))⟩)
    fun n => Subtype.ext ((tateModuleTransition_apply p.val _ n _).trans (hstep n (i x)))
  have he (n : ℕ) (x : D) : (TateModule.proj n (θ x)).val = c n (i x) := by
    unfold θ
    rw [TateModule.proj_mk]
  have hres (n : ℕ) := restrict_division J H D hle hD s hs (c n)
    (divisionCocycle_crossed J H (b n) (c n) (hc n))
  refine ⟨θ, ?_, ?_, ?_, ?_⟩
  · intro x y
    refine TateModule.ext fun n => Subtype.ext ?_
    rw [map_add, AddSubgroup.coe_add, he, he, he]
    exact (hres n).1 x y
  · intro n
    have h := isLocallyConstant_division_diff J H (b n) (c n) (hc n)
    refine IsLocallyConstant.desc _ Subtype.val ?_ Subtype.val_injective
    change IsLocallyConstant (fun x : D ↦ (TateModule.proj n (θ x)).val)
    simp_rw [he]
    exact h.comp_continuous (continuous_subtype_val.subtype_mk _)
  · intro g x
    refine TateModule.ext fun n => Subtype.ext ?_
    change (TateModule.proj n (θ _)).val = J.map g.toAlgHom (TateModule.proj n (θ x)).val
    rw [he, he]
    exact (hres n).2 g x
  · intro σ hσ hzero n
    refine ⟨b n, hb n, sub_eq_zero.mp ?_⟩
    rw [← hc n σ (hle hσ)]
    change J.map (Kbar K F).val (c n (i ⟨σ, hσ⟩)) = 0
    rw [← he, hzero, map_zero]
    exact map_zero _

/-- The geometric cover field in draft Lemma 9.3 (`lem:fibre`) and Corollary 9.4 (`cor:full`)
is fixed by the preimage of the geometric part of the pointed cover subgroup. -/
theorem fixingSubgroup_geometric_cover {K F : Type}
    [Field K] [Field F] [Algebra K F] [CharZero K] (H : OpenSubgroup (Pi1 K F)) :
    (IntermediateField.fixedField
      (H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F))) ⊔
      IntermediateField.adjoin F (Kbar K F : Set (Ω F))).fixingSubgroup =
      ((pi1Res K F).ker ⊓ H.toSubgroup).comap (QuotientGroup.mk' (inertiaKernel K F)) := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let q := QuotientGroup.mk' (inertiaKernel K F)
  have hE : (IntermediateField.fixedField (H.toSubgroup.comap q)).fixingSubgroup =
      H.toSubgroup.comap q :=
    fixingSubgroup_fixedField_open_preimage H
  have hconst : (IntermediateField.adjoin F (Kbar K F : Set (Ω F))).fixingSubgroup =
      (res K F).ker := by
    ext σ
    rw [IntermediateField.mem_fixingSubgroup_iff, MonoidHom.mem_ker]
    change (∀ x ∈ IntermediateField.adjoin F (Kbar K F : Set (Ω F)), σ • x = x) ↔ _
    rw [IntermediateField.forall_mem_adjoin_smul_eq_self_iff]
    constructor
    · intro h
      exact AlgEquiv.ext fun c => Subtype.ext ((res_apply_coe K F σ c).trans (h c c.2))
    · intro h x hx
      exact (res_apply_coe K F σ ⟨x, hx⟩).symm.trans
        (congrArg Subtype.val (DFunLike.congr_fun h ⟨x, hx⟩))
  rw [IntermediateField.fixingSubgroup_sup, hE, hconst, Subgroup.comap_inf]
  exact inf_comm _ _

open AlgebraicGeometry CategoryTheory in
/-- **Torsion divisor classes on the division cover**, for the Abel maps in §6
(`sec:solv`) and Lemma 9.3 (`lem:fibre`). Use the Albanese map over the function
field pointed at the generic point and translate by the value at a geometric base
point. On the curve over the algebraic closure of the constants, write
`div(c) = n D`. The character associated to the class of `D` vanishes on the
stabilizer of a division point of this Abel value.

Extend the constants of the geometric curve from `K̄` to `Ω`. The generic point
gives the diagonal place `P`, and the geometric base point gives a constant
place `Q`. The Albanese property transfers the division point to the Picard
scheme. After dividing `c` by an `n`th power, Weil reciprocity gives a fixed
`n`th root of `c(P)/c(Q)`. The roots of `c(Q)` lie in `K̄`, and `c(P)` is
`c` in `Ω`. This supplies the character calculation for the abelian tests in
Lemma 9.3 (cf. Milne, *Jacobian Varieties*, Proposition 9.1 and Lemma 9.2). -/
theorem fixes_radical_of_abel_division [NumberField K]
    (E : IntermediateField F (Ω F)) [FiniteDimensional F E] [IsScalarTower K E (Ω F)]
    (hE : IsCurveFunctionField K E) (hg : 2 ≤ genus K E)
    (X : SmoothProjCurve K) (η : SAV.spec K E ⟶ X.toOver) (hflat : Flat η.left)
    (hmono : Mono η.left) (jd : JacobianData K X) (q : SAV.spec K (Kbar K F) ⟶ X.toOver)
    {n : ℕ} (hn : 0 < n) (b : (ofTC jd.J).Point (Ω F))
    (hb : n • b = genericAbelDifference X (ofTC jd.J) (jd.genericAbel η)
      (IsScalarTower.toAlgHom K E (Ω F)) η q) :
    let B := IntermediateField.adjoin (Kbar K F) (E : Set (Ω F))
    ∀ (c : Bˣ) (D : Divisor.degZero (Kbar K F) B),
      (∀ P : Place (Kbar K F) B, P.ord (c : B) = (n : ℤ) * D.val P) →
      ∀ z : Ω F, z ^ n = algebraMap B (Ω F) (c : B) →
      ∀ σ ∈ (E ⊔ IntermediateField.adjoin F (Kbar K F : Set (Ω F))).fixingSubgroup,
        (ofTC jd.J).map (σ.toAlgHom.restrictScalars K) b = b → σ z = z := by
  -- The reciprocity argument works in every genus.
  clear hg
  intro B c D hc z hz σ hσ hσb
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have : CharZero (Kbar K F) :=
    charZero_of_injective_algebraMap (algebraMap K (Kbar K F)).injective
  have : CharZero (Ω F) := charZero_of_injective_algebraMap (algebraMap K (Ω F)).injective
  have hs : ∀ b : B, σ b = b := ConstantExtension.fixes_geometric_cover hσ
  let s : Gal(Ω F / Kbar K F) :=
    { σ.toRingEquiv with commutes' := fun a ↦ hs (algebraMap (Kbar K F) B a) }
  obtain ⟨hB, hf, hm⟩ :=
    ConstantExtension.geometricCoverGenericPoint_properties E hE X η hflat hmono
  refine ConstantExtension.fixes_root_of_tensor_division X η
    (ConstantExtension.geometricCoverGenericPoint E X η) hf hm hB B.val
    (X.forgetCentre_geometricCoverGenericPoint E η) (X.liftCentre q) hn s hs ?_ ?_ z hz
  · intro A ψ
    rw [X.forgetCentre_specMap_kbar q]
    exact jd.exists_fixed_abelDifference_division E η q A ψ n b hb σ hσ hσb
  · intro R
    let u := (AlgEquiv.refl : B ≃ₐ[Kbar K F] B)
    obtain ⟨P, rfl⟩ := (Place.tauCetiEquiv u).surjective R
    exact ⟨D.val P, (Place.ord_tauCetiEquiv u P (c : B)).trans (hc P)⟩

/-- **Pullback of a divisible principal divisor by the division cover**, for the
Abel maps in §6 (`sec:solv`) and Lemma 9.3 (`lem:fibre`). Let `M` be the geometric
function field of the cover. Choose an Abel map with a geometric base point and
let `a` denote its generic value. A change of base point translates it by a constant.

If the divisor of `c` on the geometric curve is divisible by `n`, then `c` becomes an
`n`th power in the field of a point above `a` under multiplication by `n`. The
valuation condition says that at each place the value of `c` is the `n`th power of
a value attained in `M`. Apply the Jacobian pullback to the torsion divisor class
`div(c) / n`. See Milne, *Jacobian Varieties*, Proposition 9.1 and Lemma 9.2.
The character calculation is `fixes_radical_of_abel_division`. -/
theorem exists_abel_division_of_divisible_divisor [NumberField K] (hJ : JacobiansExist)
    (hF : IsCurveFunctionField K F) (E : IntermediateField F (Ω F)) [FiniteDimensional F E]
    (hE : IsCurveFunctionField K E) (hg : 2 ≤ genus K E) :
    let M := E ⊔ IntermediateField.adjoin F (Kbar K F : Set (Ω F))
    ∃ (J : SAV.AbVar K) (a : J.Point (Ω F)),
      (∀ σ ∈ E.fixingSubgroup, ∃ t : J.Point (Kbar K F),
        J.map (σ.toAlgHom.restrictScalars K) a = a + J.map (Kbar K F).val t) ∧
      ∀ n : ℕ, 0 < n → ∃ b : J.Point (Ω F), n • b = a ∧
        ∀ c ∈ M, c ≠ 0 →
          (∀ (P : Place K F) (W : ValuationSubring (Ω F)), LiesOver K F W P →
            ∃ y ∈ M, W.valuation c = W.valuation y ^ n) →
          ∃ z : Ω F, z ^ n = c ∧ ∀ σ ∈ M.fixingSubgroup,
            J.map (σ.toAlgHom.restrictScalars K) b = b → σ z = z := by
  let : IsScalarTower K E (Ω F) := IsScalarTower.of_algebraMap_eq fun t ↦ by
    rw [IsScalarTower.algebraMap_apply K F (Ω F), IsScalarTower.algebraMap_apply K F E]
    rfl
  obtain ⟨X, η, hflat, hmono⟩ := hE.exists_smoothProjCurve
  obtain ⟨jd⟩ := hJ K X
  obtain ⟨q⟩ := X.exists_kbar_point (F := F) η
  let J := ofTC jd.J
  let i := IsScalarTower.toAlgHom K E (Ω F)
  let a := genericAbelDifference X J (jd.genericAbel η) i η q
  intro M
  refine ⟨J, a, map_genericAbelDifference_of_fixingSubgroup E X J _ η q
    (jd.abelValue_sub_constant hF (jd.genericAbel η) i), ?_⟩
  intro n hn
  obtain ⟨b, hb⟩ := SAV.PowAPI.surj J (Ω F) hn a
  refine ⟨b, hb, ?_⟩
  intro c hc hc₀ hv
  let B := IntermediateField.adjoin (Kbar K F) (E : Set (Ω F))
  have hB := isCurve_geometric_cover_adjoin E hE
  have hcB : c ∈ B := by
    change c ∈ B.toSubfield
    rw [geometric_cover_adjoin_toSubfield_eq E]
    exact hc
  let u : Bˣ := Units.mk0 ⟨c, hcB⟩ fun h ↦ hc₀ (congrArg Subtype.val h)
  obtain ⟨D, hD⟩ := exists_geometric_divisor_of_ambient_value hF E hn hB u hv
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c hn
  refine ⟨z, hz, fixes_radical_of_abel_division E hE hg X η hflat hmono jd q hn b hb
    u D ?_ z hz⟩
  intro P
  have hp := DFunLike.congr_fun hD P
  rwa [Divisor.principalOfCurve_apply, Finsupp.smul_apply, nsmul_eq_mul] at hp

/-- **Geometric Abel test for unramified radicals**, for draft Lemma 9.3
(`lem:fibre`) and the Abel maps in §6 (`sec:solv`). Choose a geometric base point
on the pointed cover, and take the generic value `a` of its Abel map. Changing
the base point translates `a` by a constant. Over the algebraic closure, a radical
`x` of degree `n` unramified on the cover defines an `n`-torsion divisor class
via the divisor of `x ^ n`. The pullback of multiplication by `n` on the Jacobian
trivializes this character, so a geometric automorphism fixing the chosen
division point fixes `x`. See Milne, *Jacobian Varieties*, Proposition 9.1
and Lemma 9.2. The divisibility step is proved below. -/
theorem exists_pointedCover_abelRadicals [NumberField K] (hJ : JacobiansExist)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (s : GaloisSection K F)
    (U : OpenNormalSubgroup (Pi1 K F)) :
    let D := (pi1Res K F).ker ⊓ U.toSubgroup
    ∃ (J : SAV.AbVar K) (a : J.Point (Ω F)),
      (∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ s.pointedSubgroup U →
        ∃ c : J.Point (Kbar K F), J.map (σ.toAlgHom.restrictScalars K) a =
          a + J.map (Kbar K F).val c) ∧
      ∀ n : ℕ, 0 < n → ∃ b : J.Point (Ω F), n • b = a ∧
        ∀ (σ : Gal(Ω F / F)), (σ : Pi1 K F) ∈ D →
          J.map (σ.toAlgHom.restrictScalars K) b = b →
          ∀ x : Ω F, (∀ τ ∈ inertiaKernel K F, τ x = x) →
            (∀ τ : Gal(Ω F / F), (τ : Pi1 K F) ∈ D → τ (x ^ n) = x ^ n) → σ x = x := by
  let H : OpenSubgroup (Pi1 K F) := ⟨s.pointedSubgroup U, s.isOpen_pointedSubgroup U⟩
  have hH : H.toSubgroup.map (pi1Res K F) = ⊤ := by
    refine top_unique fun g _ ↦ ⟨s.toHom g, ?_, s.pi1Res_apply g⟩
    exact le_sup_right (a := (pi1Res K F).ker ⊓ U.toSubgroup) ⟨g, rfl⟩
  have hD : (pi1Res K F).ker ⊓ H.toSubgroup = (pi1Res K F).ker ⊓ U.toSubgroup := by
    ext x
    constructor
    · rintro ⟨hx, hxH⟩
      refine ⟨hx, ?_⟩
      have h := (s.mem_pointedSubgroup_iff U x).mp hxH
      rwa [MonoidHom.mem_ker.mp hx, map_one, inv_one, mul_one] at h
    · intro hx
      exact ⟨hx.1, le_sup_left (b := s.toHom.toMonoidHom.range) hx⟩
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let E := IntermediateField.fixedField (H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F)))
  let M := E ⊔ IntermediateField.adjoin F (Kbar K F : Set (Ω F))
  have : FiniteDimensional F E := finiteDimensional_fixedField_open_preimage H
  have hE := curve_of_finite_extension hF E (algebraic_mem_range_pointed_fixedField H hH)
  have he : E.fixingSubgroup = H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F)) :=
    fixingSubgroup_fixedField_open_preimage H
  have hm : M.fixingSubgroup = ((pi1Res K F).ker ⊓ U.toSubgroup).comap
      (QuotientGroup.mk' (inertiaKernel K F)) := by
    rw [← hD]
    exact fixingSubgroup_geometric_cover H
  have hconst (c : Kbar K F) : (c : Ω F) ∈ M :=
    (show IntermediateField.adjoin F (Kbar K F : Set (Ω F)) ≤ M from le_sup_right)
      (IntermediateField.subset_adjoin F _ c.property)
  obtain ⟨J, a, ha, hb⟩ := exists_abel_division_of_divisible_divisor hJ hF E hE
    (two_le_genus_of_finite hF hE hg)
  refine ⟨J, a, fun σ hσ ↦ ha σ (by rw [he]; exact hσ), fun n hn ↦ ?_⟩
  obtain ⟨b, hb, hdiv⟩ := hb n hn
  refine ⟨b, hb, fun σ hσ hsb x hxI hx ↦ ?_⟩
  by_cases hx0 : x = 0
  · rw [hx0, map_zero]
  have hxn : x ^ n ∈ M := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup M, IntermediateField.mem_fixedField_iff, hm]
    exact hx
  have hval (P : Place K F) (W : ValuationSubring (Ω F)) (hW : LiesOver K F W P) :
      ∃ y ∈ M, W.valuation (x ^ n) = W.valuation y ^ n := by
    obtain ⟨y, hy, hv⟩ := exists_same_value_of_unramified_radical hF hW M hconst hxI hn hxn
    exact ⟨y, hy, by rw [map_pow, hv]⟩
  obtain ⟨z, hz, hfix⟩ := hdiv _ hxn (pow_ne_zero _ hx0) hval
  have hσM : σ ∈ M.fixingSubgroup := by rw [hm]; exact hσ
  have hratio : z / x ∈ Kbar K F := by
    apply mem_algebraicClosure_iff.mpr
    exact (IsIntegral.of_pow hn (by
      rw [div_pow, hz, div_self (pow_ne_zero _ hx0)]
      exact isIntegral_one)).isAlgebraic
  have heq := (IntermediateField.mem_fixingSubgroup_iff M σ).mp hσM _
    (hconst ⟨z / x, hratio⟩)
  change σ (z / x) = z / x at heq
  rw [map_div₀, hfix σ hσM hsb, div_eq_div_iff ((map_ne_zero σ).mpr hx0) hx0] at heq
  have hz0 : z ≠ 0 := fun h ↦ (pow_ne_zero n hx0) (by rw [← hz, h, zero_pow hn.ne'])
  exact (mul_left_cancel₀ hz0 heq).symm

/-- **Finite abelian covers of the pointed curve**, draft Lemma 9.3
(`lem:fibre`) and §6 (`sec:solv`). Start with a geometric Abel point. Summing
its orbit produces an arithmetic point up to the same two operations as in
the canonical normalization of §6, multiplication by a positive integer and
translation by a constant. For a finite abelian quotient take the division
level to be its order times that positive integer. Geometric automorphisms
fix the constant translation, and characters detect every nontrivial image. -/
theorem exists_pointedCover_divisionCovers [NumberField K] (hJ : JacobiansExist)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (s : GaloisSection K F)
    (U : OpenNormalSubgroup (Pi1 K F)) :
    let D := (pi1Res K F).ker ⊓ U.toSubgroup
    ∃ (J : SAV.AbVar K) (a : J.Point (Ω F)),
      (∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ s.pointedSubgroup U →
        J.map (σ.toAlgHom.restrictScalars K) a = a) ∧
      ∀ (A : Type) [CommGroup A] [Finite A] (φ : D →* A), IsOpen (φ.ker : Set D) →
        ∃ N : ℕ, 0 < N ∧ ∃ b : J.Point (Ω F), N • b = a ∧
          ∀ (σ : Gal(Ω F / F)) (hσ : (σ : Pi1 K F) ∈ D),
            J.map (σ.toAlgHom.restrictScalars K) b = b → φ ⟨σ, hσ⟩ = 1 := by
  let H := s.pointedSubgroup U
  let D := (pi1Res K F).ker ⊓ U.toSubgroup
  have hD : D ≤ (pi1Res K F).ker := inf_le_left
  have hclosed : IsClosed (D : Set (Pi1 K F)) := by
    have : T2Space (GK K F) := krullTopology_t2
    have : T1Space (GK K F) := T2Space.t1Space
    have hr : Continuous (pi1Res K F) :=
      (QuotientGroup.isQuotientMap_mk (inertiaKernel K F)).continuous_iff.mpr (continuous_res K F)
    exact ((isClosed_singleton (x := 1)).preimage hr).inter U.toOpenSubgroup.isClosed
  obtain ⟨J, a, ha, hrad⟩ := exists_pointedCover_abelRadicals hJ hF hg s U
  obtain ⟨m, c, hm, hfix⟩ := exists_invariant_multiple J H a ha
  refine ⟨J, m • a + J.map (Kbar K F).val c, hfix, ?_⟩
  intro A _ _ φ hφ
  let n := Nat.card A
  have hn : 0 < n := Nat.card_pos
  obtain ⟨b, hb, htest⟩ := hrad n hn
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  obtain ⟨d, hd⟩ := SAV.PowAPI.surj J (Kbar K F) (Nat.mul_pos hm hn) c
  change (m * n) • d = c at hd
  refine ⟨m * n, Nat.mul_pos hm hn, b + J.map (Kbar K F).val d, ?_, ?_⟩
  · rw [smul_add, ← map_nsmul, hd, mul_smul, hb]
  intro σ hσ heq
  have hr : res K F σ = 1 := MonoidHom.mem_ker.mp (hD hσ)
  have hc : (σ.toAlgHom.restrictScalars K).comp (Kbar K F).val = (Kbar K F).val := by
    refine AlgHom.ext fun t ↦ ?_
    change σ t = (t : Ω F)
    rw [← res_apply_coe K F σ t, hr]
    rfl
  rw [map_add, ← J.map_comp _ _ d, hc, add_left_inj] at heq
  exact eq_one_of_fixes_unramified_radicals D (fun _ h ↦ hD h) hclosed φ hφ σ hσ
    (htest σ hσ heq)

/-- The integral Abel comparison for draft Lemma 9.3 (`lem:fibre`). For the geometrically
connected pointed cover, the Abel map induces equivariant maps to the Tate modules of its
Jacobian. At every finite torsion level these maps are locally constant. The maps detect the
closed derived subgroup. -/
theorem exists_pointedCover_integralTateComparison [NumberField K] (hJ : JacobiansExist)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (s : GaloisSection K F)
    (U : OpenNormalSubgroup (Pi1 K F)) :
    let D := (pi1Res K F).ker ⊓ U.toSubgroup
    ∃ (J : SAV.AbVar K)
      (θ : ∀ p : Nat.Primes, D → TateModule p.val (J.Point (Kbar K F))),
      (∀ p x y, θ p (x * y) = θ p x + θ p y) ∧
      (∀ p n, IsLocallyConstant fun x ↦ TateModule.proj n (θ p x)) ∧
      (∀ p g x, θ p (MulAut.conjNormal (s.toHom g) x) =
        TateModule.mapLinearMap (J.map g.toAlgHom) (θ p x)) ∧
      (∀ x : D, (∀ p, θ p x = 0) →
        (x : Pi1 K F) ∈ (⁅D, D⁆ : Subgroup (Pi1 K F)).topologicalClosure) := by
  let H := s.pointedSubgroup U
  let D := (pi1Res K F).ker ⊓ U.toSubgroup
  have hle : D ≤ H := le_sup_left
  have hD : D ≤ (pi1Res K F).ker := inf_le_left
  have hs (g : GK K F) : s.toHom g ∈ H :=
    le_sup_right (a := D) (b := s.toHom.toMonoidHom.range) ⟨g, rfl⟩
  obtain ⟨J, a, hfix, hcov⟩ := exists_pointedCover_divisionCovers hJ hF hg s U
  choose θ hmul hloc heq hker using exists_division_tateMap J H D hle hD s hs a hfix
  refine ⟨J, θ, hmul, hloc, heq, fun x hx ↦ mem_derived_of_finite_abelian D x ?_⟩
  intro A _ _ φ hφ
  obtain ⟨N, hN, b, hb, hstab⟩ := hcov A φ hφ
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective x.val
  have hm : (σ : Pi1 K F) ∈ D := hσ.symm ▸ x.property
  have hxσ : (⟨σ, hm⟩ : D) = x := Subtype.ext hσ
  have hr : res K F σ = 1 := MonoidHom.mem_ker.mp (hD hm)
  rw [← hxσ]
  apply hstab σ hm
  refine fixed_all_division J a σ hr (fun p ↦ hker p σ hm ?_) N hN b hb
  rw [hxσ, hx]

/-- An orbit map on geometric points is locally constant, as used for the Tate representations
in draft Lemma 9.3 (`lem:fibre`). On an affine chart, the images of finitely many generators
determine the point. -/
private theorem isLocallyConstant_galoisPoint (J : SAV.AbVar K) (x : J.Point (Kbar K F)) :
    IsLocallyConstant fun g : GK K F ↦ J.map g.toAlgHom x := by
  obtain ⟨C, f, rfl⟩ := AV.exists_chart x
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := K) (A := C.R)
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g ↦ ?_
  have h : ∀ᶠ h : GK K F in 𝓝 g, ∀ a ∈ S, h (f a) = g (f a) :=
    (Filter.eventually_all_finset S).mpr fun a _ ↦
      eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (f a)) g
  filter_upwards [h] with g' hg'
  rw [AV.Chart.map_point, AV.Chart.map_point]
  exact congrArg C.point (AlgHom.ext_of_adjoin_eq_top hS fun a ha ↦ hg' a ha)

/-- Coordinate and continuity comparison for the Tate representations of draft Lemma 9.3
(`lem:fibre`). The integral basis gives continuous coordinates because its inverse is a
finite linear combination map from a compact space to a Hausdorff space. -/
private theorem exists_tateCoordinates [NumberField K] (J : SAV.AbVar K) (p : Nat.Primes) :
    ∃ (d : ℕ) (ρ : GK K F →*
        (PartI.AdicSpace p d →L[ℚ_[p.val]] PartI.AdicSpace p d))
      (e : PartI.AdicSpace p d ≃ₗ[ℚ_[p.val]] LogBound.FixedField.V J (Kbar K F) p.val),
      Continuous ρ ∧
      (∀ g x, e (ρ g x) =
        LogBound.FixedField.linear J (Kbar K F) p.val (J.map g.toAlgHom) (e x)) ∧
      Continuous (fun t ↦ e.symm (1 ⊗ₜ[ℤ_[p.val]] t)) ∧
      Function.Injective (fun t ↦ e.symm (1 ⊗ₜ[ℤ_[p.val]] t)) := by
  classical
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  let M := TateModule p.val (J.Point (Kbar K F))
  obtain ⟨r, hr⟩ := AV.tate_card J (Kbar K F) p.val
  obtain ⟨c⟩ : Nonempty (M ≃ₗ[ℤ_[p.val]] (Fin r → ℤ_[p.val])) :=
    TateModule.nonempty_linearEquiv_of_natCard hr
  let b := (Pi.basisFun ℤ_[p.val] (Fin r)).map c.symm
  let B := b.baseChange ℚ_[p.val]
  let e := B.equivFun.symm
  let i (x : M) := e.symm (1 ⊗ₜ[ℤ_[p.val]] x)
  have hc : Continuous b.equivFun.symm := by
    change Continuous fun x : Fin r → ℤ_[p.val] ↦ b.equivFun.symm x
    simp only [Module.Basis.equivFun_symm_apply]
    exact continuous_finsetSum _ fun j _ ↦ (continuous_apply j).smul continuous_const
  have hb : Continuous b.equivFun :=
    Continuous.continuous_symm_of_equiv_compact_to_t2
      (f := b.equivFun.symm.toEquiv) hc
  have hi (x : M) (j : Fin r) : i x j = (b.equivFun x j : ℚ_[p.val]) := by
    simp [i, e, B, Algebra.smul_def, PadicInt.algebraMap_apply]
  have hci : Continuous i := by
    refine continuous_pi fun j ↦ ?_
    have hcoe : Continuous (fun z : ℤ_[p.val] ↦ (z : ℚ_[p.val])) := continuous_subtype_val
    simp only [hi]
    exact hcoe.comp ((continuous_apply j).comp hb)
  have hii : Function.Injective i := by
    intro x y he
    apply b.equivFun.injective
    ext j
    exact Subtype.val_injective (by simpa only [hi] using congrFun he j)
  let a : AddMonoid.End (J.Point (Kbar K F)) →* Module.End ℤ_[p.val] M :=
    { toFun := TateModule.mapLinearMap
      map_one' := by ext x n; rfl
      map_mul' := by intro f g; ext x n; rfl }
  let α := a.comp (LogBound.Kummer.absolute (K := Kbar K F) J)
  let ρ₀ := e.symm.conjRingEquiv.toMonoidHom.comp
    ((Module.End.baseChangeHom ℤ_[p.val] ℚ_[p.val] M).toMonoidHom.comp α)
  let ρ := (Module.End.toContinuousLinearMap (𝕜 := ℚ_[p.val])
    (PartI.AdicSpace p r)).toMonoidHom.comp ρ₀
  have hρ (g : GK K F) (v : PartI.AdicSpace p r) :
      ρ g v = e.symm (LogBound.FixedField.linear J (Kbar K F) p.val (J.map g.toAlgHom) (e v)) :=
    rfl
  have hρi (g : GK K F) (x : M) : ρ g (i x) = i (α g x) := by
    rw [hρ]
    change e.symm ((α g).baseChange ℚ_[p.val] (e (e.symm (1 ⊗ₜ[ℤ_[p.val]] x)))) = _
    rw [e.apply_symm_apply, LinearMap.baseChange_tmul]
  have hact (x : M) : Continuous fun g ↦ α g x := by
    refine TateModule.continuous_iff.mpr fun n ↦ ?_
    exact IsLocallyConstant.desc _ Subtype.val
      (isLocallyConstant_galoisPoint J (TateModule.proj n x).val) Subtype.val_injective
  have hρc : Continuous ρ := by
    refine continuous_clm_apply.mpr fun v ↦ ?_
    have hv : v = ∑ j, v j • i (b j) := by
      apply e.injective
      simp only [map_sum, map_smul, i, e.apply_symm_apply, e, Module.Basis.equivFun_symm_apply,
        B, Module.Basis.baseChange_apply]
    have h : (fun g ↦ ρ g v) = fun g ↦ ∑ j, v j • i (α g (b j)) := funext fun g ↦ by
      conv_lhs => rw [hv]
      simp only [map_sum, map_smul, hρi]
    rw [h]
    refine continuous_finsetSum _ fun j _ ↦ ?_
    have hj : Continuous (fun g : GK K F ↦ i (α g (b j))) := hci.comp (hact (b j))
    exact (continuous_const (y := v j)).smul hj
  exact ⟨r, ρ, e, hρc, fun g v ↦ by rw [hρ, e.apply_symm_apply], hci, hii⟩

open scoped commutatorElement in
/-- A continuous additive comparison kills the closed derived subgroup in draft
Lemma 9.3 (`lem:fibre`). -/
private theorem comparison_eq_zero_of_mem_closure_commutator {B W : Type*}
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [AddCommGroup W]
    [TopologicalSpace W] [T1Space W] {D : Subgroup B} (hD : IsClosed (D : Set B))
    (τ : D → W) (hmul : ∀ x y, τ (x * y) = τ x + τ y) (hτ : Continuous τ) (x : D)
    (hx : (x : B) ∈ (⁅D, D⁆ : Subgroup B).topologicalClosure) : τ x = 0 := by
  let φ : D →* Multiplicative W := MonoidHom.mk' (fun y ↦ Multiplicative.ofAdd (τ y)) hmul
  let S := φ.ker.map D.subtype
  have hS : IsClosed (S : Set B) :=
    hD.isClosedEmbedding_subtypeVal.isClosedMap _
      ((isClosed_singleton (x := (0 : W))).preimage hτ)
  have hle : ⁅D, D⁆ ≤ S := Subgroup.commutator_le.mpr fun g hg h hh ↦
    ⟨⁅(⟨g, hg⟩ : D), (⟨h, hh⟩ : D)⁆, by
      change φ _ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact mul_comm _ _, rfl⟩
  obtain ⟨y, hy, he⟩ := Subgroup.topologicalClosure_minimal _ hle hS hx
  exact (Subtype.ext he : y = x) ▸ hy

/-- The Abel comparison for the pointed cover in draft Lemma 9.3 (`lem:fibre`).
The geometrically connected cover with group `D s(G_K)` has a Jacobian whose rational Tate
representations admit coordinates. The Abel map gives the equivariant additive maps out of
`D` with common kernel its closed derived subgroup. -/
theorem exists_pointedCover_tateCoordinates [NumberField K] (hJ : JacobiansExist)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (s : GaloisSection K F)
    (U : OpenNormalSubgroup (Pi1 K F)) :
    let D := (pi1Res K F).ker ⊓ U.toSubgroup
    ∃ (J : SAV.AbVar K) (dim : Nat.Primes → ℕ)
      (ρ : ∀ p : Nat.Primes, GK K F →*
        (PartI.AdicSpace p (dim p) →L[ℚ_[p.val]] PartI.AdicSpace p (dim p)))
      (e : ∀ p : Nat.Primes, PartI.AdicSpace p (dim p) ≃ₗ[ℚ_[p.val]]
        LogBound.FixedField.V J (Kbar K F) p.val)
      (τ : ∀ p : Nat.Primes, D → PartI.AdicSpace p (dim p)),
      (∀ p, Continuous (ρ p)) ∧
      (∀ p g x, e p (ρ p g x) =
        LogBound.FixedField.linear J (Kbar K F) p.val (J.map g.toAlgHom) (e p x)) ∧
      (∀ p x y, τ p (x * y) = τ p x + τ p y) ∧ (∀ p, Continuous (τ p)) ∧
      (∀ p g x, τ p (MulAut.conjNormal (s.toHom g) x) = ρ p g (τ p x)) ∧
      (∀ x : D, (x : Pi1 K F) ∈ (⁅D, D⁆ : Subgroup (Pi1 K F)).topologicalClosure ↔
        ∀ p, τ p x = 0) := by
  intro D
  obtain ⟨J, θ, hmul, hloc, heθ, hker⟩ := exists_pointedCover_integralTateComparison hJ hF hg s U
  choose dim ρ e hρ he hci hii using fun p : Nat.Primes ↦
    exists_tateCoordinates (F := F) J p
  let τ (p : Nat.Primes) (x : D) := (e p).symm (1 ⊗ₜ[ℤ_[p.val]] θ p x)
  have hτ (p : Nat.Primes) : Continuous (τ p) :=
    (hci p).comp (TateModule.continuous_iff.mpr (hloc p))
  have hτmul (p : Nat.Primes) (x y : D) : τ p (x * y) = τ p x + τ p y := by
    simp [τ, hmul, TensorProduct.tmul_add]
  have : T2Space (GK K F) := krullTopology_t2
  have : T1Space (GK K F) := T2Space.t1Space
  have hres : Continuous (pi1Res K F) :=
    (QuotientGroup.isQuotientMap_mk (inertiaKernel K F)).continuous_iff.mpr (continuous_res K F)
  have hD : IsClosed (D : Set (Pi1 K F)) :=
    ((isClosed_singleton (x := 1)).preimage hres).inter U.toOpenSubgroup.isClosed
  refine ⟨J, dim, ρ, e, τ, hρ, he, hτmul, hτ, ?_, ?_⟩
  · intro p g x
    apply (e p).injective
    rw [he]
    change (e p) ((e p).symm (1 ⊗ₜ[ℤ_[p.val]]
      θ p (MulAut.conjNormal (s.toHom g) x))) =
      (TateModule.mapLinearMap (J.map g.toAlgHom)).baseChange ℚ_[p.val]
        ((e p) ((e p).symm (1 ⊗ₜ[ℤ_[p.val]] θ p x)))
    rw [(e p).apply_symm_apply, (e p).apply_symm_apply, LinearMap.baseChange_tmul, heθ]
  · intro x
    constructor
    · exact fun hx p ↦ comparison_eq_zero_of_mem_closure_commutator hD (τ p)
        (hτmul p) (hτ p) x hx
    · intro hx
      apply hker x
      intro p
      apply hii p
      simpa only [τ, TensorProduct.tmul_zero, map_zero] using hx p

/-- Geometric points fixed by a subgroup of the arithmetic Galois group. Used for the local
Tate comparison in draft Lemma 9.3 (`lem:fibre`). -/
def tateFixedPoints (J : SAV.AbVar K) (H : Subgroup (GK K F)) :
    AddSubgroup (J.Point (Kbar K F)) where
  carrier := {x | ∀ g ∈ H, J.map g.toAlgHom x = x}
  zero_mem' := fun g _ ↦ map_zero (J.map g.toAlgHom)
  add_mem' := fun hx hy g hg ↦ by rw [map_add, hx g hg, hy g hg]
  neg_mem' := fun hx g hg ↦ by rw [map_neg, hx g hg]

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- Fixed geometric points descend to the fixed field, as needed for the local Tate
comparison in draft Lemma 9.3 (`lem:fibre`). -/
private noncomputable def pointsOver_fixedField (J : SAV.AbVar K)
    (H : Subgroup (GK K F)) :
    tateFixedPoints J H ≃+ J.Point (IntermediateField.fixedField H) := by
  let E := IntermediateField.fixedField H
  let f := (J.map E.val).codRestrict (tateFixedPoints J H) (fun x g hg ↦ by
    have he : g.toAlgHom.comp E.val = E.val :=
      AlgHom.ext fun a ↦ (IntermediateField.mem_fixedField_iff H a.val).mp a.property g hg
    rw [← J.map_comp, he])
  refine (AddEquiv.ofBijective f ⟨?_, ?_⟩).symm
  · intro x y he
    exact J.map_injective E.val (congrArg Subtype.val he)
  · intro x
    obtain ⟨y, hy⟩ := SAV.spec_descent_of_fixed E.val
      (fun g : H ↦ g.val.toAlgHom)
      (fun a ha ↦ ⟨⟨a, (IntermediateField.mem_fixedField_iff H a).mpr
        (fun g hg ↦ ha ⟨g, hg⟩)⟩, rfl⟩)
      (Additive.toMul x.val) (fun g : H ↦ x.property g.val g.property)
    exact ⟨Additive.ofMul y, Subtype.ext hy⟩

open scoped MonObj CategoryTheory.Obj in
/-- Base change carries the local points in draft Lemma 9.3 (`lem:fibre`) to points of the
base-changed abelian variety. The point map comes from the pullback of the group object. -/
private theorem exists_baseChange_pointEmbedding (J : SAV.AbVar K)
    (L : Type) [Field L] [Algebra K L] :
    ∃ (B : SAV.AbVar L) (f : J.Point L →+ B.Point L), Function.Injective f := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let P := Over.pullback f
  let B : SAV.AbVar L :=
    { sch := P.obj J.sch
      proper := inferInstanceAs (IsProper (pullback.snd J.sch.hom f))
      integral := inferInstanceAs (GeometricallyIntegral (pullback.snd J.sch.hom f))
      group := Functor.grpObjObj }
  let δ : SAV.spec L L ⟶ P.obj (SAV.spec K L) :=
    Over.homMk (pullback.lift (𝟙 _) (SAV.spec L L).hom (by simp [SAV.spec, f]))
      (by exact pullback.lift_snd _ _ _)
  let j : J.Point L →+ B.Point L :=
    { toFun := fun x ↦ Additive.ofMul (δ ≫ P.map (Additive.toMul x))
      map_zero' := by
        change δ ≫ P.map (1 : SAV.spec K L ⟶ J.sch) = 1
        rw [Functor.map_one, MonObj.comp_one]
      map_add' := fun x y ↦ by
        change δ ≫ P.map (Additive.toMul x * Additive.toMul y) =
          (δ ≫ P.map (Additive.toMul x)) * (δ ≫ P.map (Additive.toMul y))
        rw [Functor.map_mul, MonObj.comp_mul] }
  have hfst (x : J.Point L) : (Additive.toMul (j x)).left ≫ pullback.fst J.sch.hom f =
      (Additive.toMul x).left := by
    change (δ ≫ P.map (Additive.toMul x)).left ≫ pullback.fst J.sch.hom f = _
    rw [Over.comp_left, Category.assoc]
    change δ.left ≫ pullback.lift (pullback.fst (SAV.spec K L).hom f ≫ (Additive.toMul x).left)
      (pullback.snd (SAV.spec K L).hom f) _ ≫ pullback.fst J.sch.hom f = _
    rw [pullback.lift_fst, ← Category.assoc]
    change pullback.lift (𝟙 _) (SAV.spec L L).hom _ ≫
      pullback.fst (SAV.spec K L).hom f ≫ (Additive.toMul x).left = _
    rw [← Category.assoc, pullback.lift_fst, Category.id_comp]
  refine ⟨B, j, fun x y h ↦ ?_⟩
  apply_fun Additive.toMul at h
  change Additive.toMul x = Additive.toMul y
  ext1
  rw [← hfst x, ← hfst y, h]

open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar GQp norm_gqp_apply)

/-- The arithmetic field comparison in draft Lemma 9.3 (`lem:fibre`). For a prolongation of
an odd place to the algebraic closure, intersect its decomposition group with an open subgroup
of the absolute Galois group. The resulting fixed field embeds in a finite extension of the
corresponding `ℚ_p`. -/
theorem exists_padicEmbedding_fixedField_decomposition [NumberField K]
    (G' : OpenSubgroup (GK K F)) (V : ValuationSubring (Kbar K F))
    (hV : Odd (ringChar (IsLocalRing.ResidueField V))) :
    ∃ (q : Nat.Primes) (L : Type) (_ : Field L) (_ : Algebra ℚ_[q.val] L)
      (_ : FiniteDimensional ℚ_[q.val] L),
      ringChar (IsLocalRing.ResidueField V) = q.val ∧ Nonempty
        (IntermediateField.fixedField (G'.toSubgroup ⊓ decompositionSubgroup K V) →+* L) := by
  obtain ⟨q, t, hq, ht⟩ := exists_padicEmbedding_comap_integers V hV
  obtain ⟨k, hk, _, γ, _, _, hγr, hγ⟩ := exists_decomposition_realization G' V q.val t ht
  let C := IntermediateField.fixedField (G'.toSubgroup ⊓ decompositionSubgroup K V)
  have hfix (x : C) : t x.val ∈ k := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup k, IntermediateField.mem_fixedField_iff]
    intro σ hσ
    let τ : Gal(Qpbar q.val / k) := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun y ↦
      (IntermediateField.mem_fixingSubgroup_iff k σ).mp hσ _ y.property
    have hg : γ τ ∈ G'.toSubgroup ⊓ decompositionSubgroup K V := by
      rw [inf_comm, ← hγr]
      exact ⟨τ, rfl⟩
    exact (hγ τ x.val).symm.trans (congrArg t
      ((IntermediateField.mem_fixedField_iff _ x.val).mp x.property (γ τ) hg))
  exact ⟨q, k, inferInstance, inferInstance, hk, hq,
    ⟨(t.comp C.val.toRingHom).codRestrict k.toSubring hfix⟩⟩

/-- The local point comparison for draft Lemma 9.3 (`lem:fibre`). For the decomposition group
of an odd place and an open arithmetic subgroup, the fixed points embed into the points of the
base-changed abelian variety over a finite extension of the corresponding local field.
The fixed field embeds there via the chosen prolongation. -/
theorem exists_localPointEmbedding [NumberField K] (J : SAV.AbVar K)
    (G' : OpenSubgroup (GK K F)) (V : ValuationSubring (Kbar K F))
    (hV : Odd (ringChar (IsLocalRing.ResidueField V))) :
    ∃ (q : Nat.Primes) (L : Type) (_ : Field L) (_ : Algebra ℚ_[q.val] L)
      (_ : FiniteDimensional ℚ_[q.val] L) (B : SAV.AbVar L)
      (f : tateFixedPoints J (G'.toSubgroup ⊓ decompositionSubgroup K V) →+ B.Point L),
      ringChar (IsLocalRing.ResidueField V) = q.val ∧ Function.Injective f := by
  obtain ⟨q, L, _, _, _, hq, ⟨i⟩⟩ := exists_padicEmbedding_fixedField_decomposition G' V hV
  let H := G'.toSubgroup ⊓ decompositionSubgroup K V
  let E := IntermediateField.fixedField H
  let : Algebra K L := (i.comp (algebraMap K E)).toAlgebra
  let j : E →ₐ[K] L := { i with commutes' := fun _ ↦ rfl }
  obtain ⟨B, f, hf⟩ := exists_baseChange_pointEmbedding J L
  let e := pointsOver_fixedField J H
  exact ⟨q, L, inferInstance, inferInstance, inferInstance, B,
    f.comp ((J.map j).comp e.toAddMonoidHom), hq,
    hf.comp ((J.map_injective j).comp e.injective)⟩

/-- Restrict the Bogomolov homothety of draft Lemma 8.1 (`lem:avoid`) to the open subgroup
needed in Lemma 9.3 (`lem:fibre`). Finite index supplies a positive power still acting by
a scalar different from one, since the original scalar is an integer greater than one. -/
private theorem exists_tateScalar_onOpen [NumberField K] (ci : ClassicalInputs) (J : SAV.AbVar K)
    (G' : OpenSubgroup (GK K F)) (p : Nat.Primes) (d : ℕ)
    (ρ : GK K F →* (PartI.AdicSpace p d →L[ℚ_[p.val]] PartI.AdicSpace p d))
    (e : PartI.AdicSpace p d ≃ₗ[ℚ_[p.val]] LogBound.FixedField.V J (Kbar K F) p.val)
    (he : ∀ g x, e (ρ g x) =
      LogBound.FixedField.linear J (Kbar K F) p.val (J.map g.toAlgHom) (e x)) :
    ∃ (g : G') (c : ℚ_[p.val]), c ≠ 1 ∧ ∀ x, ρ g x = c • x := by
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  obtain ⟨b, hb⟩ := ci.logarithm.scalar K (Kbar K F) J p.val
  obtain ⟨g, hg⟩ := hb b le_rfl
  let n : ℕ := 1 + p.val ^ b
  have hn : 1 < n := Nat.lt_add_of_pos_right (pow_pos p.property.pos _)
  have hlin : LogBound.FixedField.linear J (Kbar K F) p.val (J.map g.toAlgHom) =
      n • (1 : Module.End ℚ_[p.val] (LogBound.FixedField.V J (Kbar K F) p.val)) := by
    unfold LogBound.FixedField.linear
    rw [hg, map_nsmul, map_one]
  have hscalar (x : PartI.AdicSpace p d) : ρ g x = (n : ℚ_[p.val]) • x := by
    apply e.injective
    rw [he, hlin, e.map_smul, Nat.cast_smul_eq_nsmul]
    simp
  have hpow (m : ℕ) (x : PartI.AdicSpace p d) :
      ρ (g ^ m) x = (n : ℚ_[p.val]) ^ m • x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', map_mul]
      change ρ g (ρ (g ^ m) x) = _
      rw [ih, hscalar, pow_succ', mul_smul]
  have : Finite (GK K F ⧸ G'.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ G'.isOpen
  have hfin : G'.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨m, hm, _, hmem⟩ :=
    G'.toSubgroup.exists_pow_mem_of_index_ne_zero hfin.index_ne_zero g
  refine ⟨⟨g ^ m, hmem⟩, (n : ℚ_[p.val]) ^ m, ?_, hpow m⟩
  exact_mod_cast (one_lt_pow₀ hn hm.ne').ne'

/-- The levels of a compatible tower of `p`-power torsion points are divisible by every
positive integer. This is the local finite-quotient step of draft Lemma 8.1 (`lem:avoid`)
in the Tate comparison for Lemma 9.3 (`lem:fibre`). -/
private theorem tate_tower_divisible {M : Type*} [AddCommGroup M] {p : ℕ} (hp : p.Prime)
    (x : ℕ → M) (hstep : ∀ k, p • x (k + 1) = x k)
    (htorsion : ∀ k, p ^ k • x k = 0) (n : ℕ) (hn : 0 < n) (k : ℕ) :
    ∃ y : M, n • y = x k := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases h : p ∣ n
    · obtain ⟨m, rfl⟩ := h
      have hm : 0 < m := Nat.pos_of_ne_zero fun hm ↦ by simp [hm] at hn
      obtain ⟨y, hy⟩ := ih m (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hm) hm (k + 1)
      exact ⟨y, by rw [mul_smul, hy, hstep]⟩
    · have hcop : n.Coprime (p ^ k) := hp.coprime_pow_of_not_dvd h
      have he := Nat.gcd_eq_gcd_ab n (p ^ k)
      rw [hcop.gcd_eq_one, Nat.cast_one] at he
      refine ⟨Nat.gcdA n (p ^ k) • x k, ?_⟩
      have hzero : ((p ^ k : ℕ) : ℤ) • x k = 0 := by
        simpa only [natCast_zsmul] using htorsion k
      have hh := congrArg (fun a : ℤ ↦ a • x k) he
      rw [one_zsmul, add_zsmul, mul_zsmul, mul_comm ((p ^ k : ℕ) : ℤ), mul_zsmul,
        hzero, smul_zero, add_zero, natCast_zsmul] at hh
      exact hh.symm

/-- The local invariant vanishing for the integral Tate module, in draft Lemma 9.3
(`lem:fibre`). The tower descends into the local point group, where the finite quotients
detect each of its infinitely divisible levels. -/
private theorem tate_fixed_zero [NumberField K] (J : SAV.AbVar K)
    (G' : OpenSubgroup (GK K F)) (V : ValuationSubring (Kbar K F))
    (hV : Odd (ringChar (IsLocalRing.ResidueField V))) (p : Nat.Primes)
    (t : TateModule p.val (J.Point (Kbar K F)))
    (ht : ∀ g : G', (g : GK K F) ∈ decompositionSubgroup K V →
      TateModule.mapLinearMap (J.map g.val.toAlgHom) t = t) : t = 0 := by
  obtain ⟨q, L, _, _, _, B, f, _, hf⟩ := exists_localPointEmbedding J G' V hV
  let u (k : ℕ) : tateFixedPoints J (G'.toSubgroup ⊓ decompositionSubgroup K V) :=
    ⟨(TateModule.proj k t).val, fun g hg ↦ by
      exact congrArg (fun a : TateModule p.val (J.Point (Kbar K F)) ↦
        (TateModule.proj k a).val) (ht ⟨g, hg.1⟩ hg.2)⟩
  have hstep (k : ℕ) : p.val • f (u (k + 1)) = f (u k) := by
    rw [← map_nsmul]
    congr 1
    apply Subtype.ext
    change p.val • (TateModule.proj (k + 1) t).val = (TateModule.proj k t).val
    simpa only [pow_one] using (TateModule.coe_proj_eq_pow_nsmul t k 1).symm
  have htorsion (k : ℕ) : p.val ^ k • f (u k) = 0 := by
    rw [← map_nsmul, ← map_zero f]
    congr 1
    apply Subtype.ext
    exact AddSubgroup.torsionBy.nsmul_iff.mp (TateModule.proj k t).property
  apply TateModule.ext
  intro k
  have hk : f (u k) = 0 :=
    AV.Local.eq_zero_of_forall_nsmul q.val B _ fun n hn ↦
      tate_tower_divisible p.property (f ∘ u) hstep htorsion n hn k
  have hu : u k = 0 := hf (hk.trans (map_zero f).symm)
  rw [map_zero]
  exact Subtype.ext (show (u k : J.Point (Kbar K F)) = 0 from congrArg Subtype.val hu)

/-- Clearing a denominator reduces the local fixed-vector calculation in draft Lemma 9.3
(`lem:fibre`) to the integral Tate module. -/
private theorem rationalTate_fixed_zero [NumberField K] (J : SAV.AbVar K)
    (G' : OpenSubgroup (GK K F)) (V : ValuationSubring (Kbar K F))
    (hV : Odd (ringChar (IsLocalRing.ResidueField V))) (p : Nat.Primes)
    (v : LogBound.FixedField.V J (Kbar K F) p.val)
    (hv : ∀ g : G', (g : GK K F) ∈ decompositionSubgroup K V →
      LogBound.FixedField.linear J (Kbar K F) p.val (J.map g.val.toAlgHom) v = v) :
    v = 0 := by
  let M := TateModule p.val (J.Point (Kbar K F))
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have : Module.Free ℤ_[p.val] M := by
    obtain ⟨r, hr⟩ := AV.tate_card J (Kbar K F) p.val
    exact TateModule.free_of_natCard hr
  let ι := TensorProduct.mk ℤ_[p.val] ℚ_[p.val] M 1
  let S := (ℤ_[p.val])⁰
  have hι : Function.Injective ι :=
    (IsLocalizedModule.injective_iff_isRegular S ι).mpr fun c ↦
      IsSMulRegular.of_ne_zero (nonZeroDivisors.ne_zero c.property)
  obtain ⟨⟨t, c⟩, ht⟩ := IsLocalizedModule.surj S ι v
  have htzero : t = 0 := tate_fixed_zero J G' V hV p t fun g hg ↦ by
    apply hι
    change LogBound.FixedField.linear J (Kbar K F) p.val (J.map g.val.toAlgHom) (ι t) = ι t
    rw [← ht]
    simp only [Submonoid.smul_def, LinearMap.map_smul_of_tower, hv g hg]
  rw [htzero, map_zero] at ht
  exact IsLocalizedModule.smul_injective ι c (ht.trans (smul_zero c).symm)

/-- **Tate comparison for the pointed cover** in draft Lemma 9.3 (`lem:fibre`), for the
restriction argument of Lemma 8.1 (`lem:avoid`). The cover with group `D s(G_K)` is
geometrically connected since this group maps onto `G_K`. The Abel map identifies `D / D'`
equivariantly with the product of the integral Tate modules of its Jacobian, which embeds
in the product of the rational Tate spaces. A positive power of the element supplied by
`ci.logarithm.scalar` lies in `G'` and still acts by a scalar different from one.
Local fixed vectors vanish since the Jacobian has finite torsion over each finite extension
of a completion at an odd place. This needs further decomposition. -/
theorem exists_pointedCover_tateComparison [NumberField K] (ci : ClassicalInputs)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (s : GaloisSection K F)
    (U : OpenNormalSubgroup (Pi1 K F)) (G' : OpenSubgroup (GK K F)) :
    let D := (pi1Res K F).ker ⊓ U.toSubgroup
    let σ := s.toHom.toMonoidHom.comp G'.toSubgroup.subtype
    ∃ T : PartI.AdicSystem G', Nonempty (T.Comparison σ D) ∧
      ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
        ∀ p (v : PartI.AdicSpace p (T.dim p)),
          (∀ g : G', (g : GK K F) ∈ decompositionSubgroup K V → T.ρ p g v = v) → v = 0 := by
  intro D σ
  obtain ⟨J, dim, ρ, e, τ, hcont, hρ, hmul, hτ, he, hker⟩ :=
    exists_pointedCover_tateCoordinates ci.jacobians hF hg s U
  let T : PartI.AdicSystem G' :=
    { dim := dim
      ρ := fun p ↦ (ρ p).comp G'.toSubgroup.subtype
      cont := fun p ↦ (hcont p).comp continuous_subtype_val
      scalar := fun p ↦ exists_tateScalar_onOpen ci J G' p (dim p) (ρ p) (e p) (hρ p) }
  refine ⟨T, ⟨⟨τ, hmul, hτ, fun p g x ↦ he p g x, hker⟩⟩, ?_⟩
  intro V hV p v hv
  apply (e p).injective
  rw [map_zero]
  apply rationalTate_fixed_zero J G' V hV p
  intro g hg
  have hvg : ρ p g v = v := hv g hg
  rw [← hρ p, hvg]

namespace PartI

/-- An integral Tate cocycle for a test in draft Lemma 8.1 (`lem:avoid`). -/
structure TateTest (J : SAV.AbVar K) where
  /-- A torsion prime at which the test is nonzero. -/
  q : Nat.Primes
  /-- The cocycle on the absolute Galois group. -/
  z : GK K K → TateModule q.val (J.Point (Kbar K K))
  /-- The cocycle is continuous in the inverse limit topology. -/
  cont : Continuous z
  /-- The cocycle identity for the natural action on the Tate module. -/
  cocycle : ∀ g h, z (g * h) =
    z g + TateModule.mapLinearMap (J.map g.toAlgHom) (z h)
  /-- The cocycle is not an integral coboundary. -/
  nonzero : ¬ ∃ t, ∀ g, z g = TateModule.mapLinearMap (J.map g.toAlgHom) t - t

/-- The cocycle is an integral coboundary on the decomposition group of a local zero. -/
def TateTest.LocalZero {J : SAV.AbVar K} (C : TateTest J)
    (V : ValuationSubring (Kbar K K)) : Prop :=
  ∃ t : TateModule C.q.val (J.Point (Kbar K K)), ∀ g ∈ decompositionSubgroup K V,
    C.z g = TateModule.mapLinearMap (J.map g.toAlgHom) t - t

end PartI

/-- Realize the integral Kummer tests of draft Lemma 8.1 (`lem:avoid`) in a common
system of rational Tate coordinates. The integral lattice is compact, and every
local integral coboundary supplies a local witness in that lattice. -/
theorem exists_tateTest_coordinates [NumberField K] (ci : ClassicalInputs) (J : SAV.AbVar K) :
    ∃ T : PartI.AdicSystem (GK K K),
      (∀ V : ValuationSubring (Kbar K K), Odd (ringChar (IsLocalRing.ResidueField V)) →
        ∀ (q : Nat.Primes) (v : PartI.AdicSpace q (T.dim q)),
          (∀ g ∈ decompositionSubgroup K V, T.ρ q g v = v) → v = 0) ∧
      ∀ C : PartI.TateTest J, ∃ B : T.KummerTest, ∀ V,
        C.LocalZero V → B.LocalZero (decompositionSubgroup K V) := by
  classical
  choose dim ρ e hρc hρ hic hii using fun p ↦ exists_tateCoordinates (F := K) J p
  let G' : OpenSubgroup (GK K K) := ⊤
  let T : PartI.AdicSystem (GK K K) :=
    { dim := dim
      ρ := ρ
      cont := hρc
      scalar := fun q ↦ by
        obtain ⟨g, c, hc, h⟩ := exists_tateScalar_onOpen ci J G' q _ _ _ (hρ q)
        exact ⟨g.val, c, hc, h⟩ }
  refine ⟨T, ?_, ?_⟩
  · intro V hV q v hv
    apply (e q).injective
    rw [map_zero]
    apply rationalTate_fixed_zero J G' V hV q
    intro g hg
    have hg' : ρ q g.val v = v := hv g.val hg
    rw [← hρ q, hg']
  · intro C
    let q := C.q
    let M := TateModule q.val (J.Point (Kbar K K))
    let i : M →ₗ[ℤ_[q.val]] PartI.AdicSpace q (dim q) :=
      ((e q).symm.toLinearMap.restrictScalars ℤ_[q.val]).comp
        (TensorProduct.mk ℤ_[q.val] ℚ_[q.val] M 1)
    have hact (g : GK K K) (x : M) :
        ρ q g (i x) = i (TateModule.mapLinearMap (J.map g.toAlgHom) x) := by
      apply (e q).injective
      rw [hρ q]
      change LogBound.FixedField.linear J (Kbar K K) q.val (J.map g.toAlgHom)
          ((e q) ((e q).symm (1 ⊗ₜ[ℤ_[q.val]] x))) =
        (e q) ((e q).symm (1 ⊗ₜ[ℤ_[q.val]] (TateModule.mapLinearMap (J.map g.toAlgHom) x)))
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      exact LinearMap.baseChange_tmul _ _ _
    have : IsAlgClosed (Kbar K K) := IsAlgClosure.isAlgClosed K
    obtain ⟨r, hr⟩ := AV.tate_card J (Kbar K K) q.val
    have (n : ℕ) : Finite (TateModuleLevel q.val (J.Point (Kbar K K)) n) :=
      Nat.finite_of_card_ne_zero (by rw [hr n]; exact pow_ne_zero _ (pow_ne_zero _ q.property.ne_zero))
    let B : T.KummerTest :=
      { q := q
        z := i ∘ C.z
        S := Set.range i
        compact := isCompact_range (hic q)
        cont := (hic q).comp C.cont
        cocycle := by
          intro g h
          change i (C.z (g * h)) = i (C.z g) + ρ q g (i (C.z h))
          rw [C.cocycle, map_add, hact]
        nonzero := by
          rintro ⟨_, ⟨a, rfl⟩, h⟩
          apply C.nonzero
          refine ⟨a, fun g ↦ ?_⟩
          apply hii q
          change i (C.z g) = i (TateModule.mapLinearMap (J.map g.toAlgHom) a - a)
          rw [map_sub, ← hact]
          exact h g }
    refine ⟨B, fun V hV ↦ ?_⟩
    obtain ⟨a, ha⟩ := hV
    refine ⟨i a, ⟨a, rfl⟩, fun g hg ↦ ?_⟩
    change i (C.z g) = ρ q g (i a) - i a
    rw [ha g hg, map_sub, hact]

end TateComparison

/-! ### Specialization of the finite-place Kummer tests -/

section SpecializedTests

/-- A change of algebraic closure is continuous for the Krull topologies. -/
theorem continuous_autCongr {k A B : Type*} [Field k] [Field A] [Field B] [Algebra k A]
    [Algebra k B] (φ : A ≃ₐ[k] B) : Continuous (AlgEquiv.autCongr φ) := by
  refine OAI.NumberTheory.Transcendence.continuous_krull_iff.mpr fun x hx σ ↦ ?_
  filter_upwards
    [OAI.NumberTheory.Transcendence.eventually_krull_apply_eq (hx.algHom φ.symm.toAlgHom) σ]
    with τ hτ
  exact congrArg φ hτ

/-- The projection of the group of a pointed cover to `SAV.GK K` through `φ`
(Prop 9.1, `prop:pairtest`). -/
noncomputable abbrev coverProj (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F)
    (U : OpenSubgroup (Pi1 K F)) : U.toSubgroup →* SAV.GK K :=
  (AlgEquiv.autCongr φ : SAV.GK K ≃* GK K F).symm.toMonoidHom.comp
    ((pi1Res K F).comp U.toSubgroup.subtype)

/-- Kummer cocycles of a compatible `ℓ`-power division tower of a point fixed by the group
of a pointed cover, moved to `SAV.GK K` by `φ`. Draft Prop 9.1 (`prop:pairtest`);
`blueprint/PartI.md`, "Remaining application of Criterion 6.1", second test. -/
theorem exists_kummerCoverCocycle [NumberField K] (J : SAV.AbVar K)
    (U : OpenSubgroup (Pi1 K F)) (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F)
    (a : J.Point (Ω F)) (hfix : ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ U →
      J.map (σ.toAlgHom.restrictScalars K) a = a) (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    ∃ (C : PartI.CoverCocycle (coverProj φ U) J ℓ) (β : ℕ → J.Point (Ω F)),
      (∀ n, (ℓ ^ n : ℕ) • β n = a) ∧
      ∀ n (σ : Gal(Ω F / F)) (hσ : (σ : Pi1 K F) ∈ U),
        J.map (Kbar K F).val (J.map φ.toAlgHom (C.c n ⟨(σ : Pi1 K F), hσ⟩)) =
          J.map (σ.toAlgHom.restrictScalars K) (β n) - β n := by
  obtain ⟨β, c, hβ, hc, ht, hstep⟩ :=
    exists_division_tower J U.toSubgroup a hfix ⟨ℓ, hℓ.out⟩
  have hβ' : ∀ n, (ℓ ^ n : ℕ) • β n = a := hβ
  have ht' : ∀ n x, (ℓ ^ n : ℕ) • c n x = 0 := ht
  have hstep' : ∀ n x, ℓ • c (n + 1) x = c n x := hstep
  let ψ : Kbar K F →ₐ[K] AlgebraicClosure K := φ.symm.toAlgHom
  have hψ (z : J.Point (Kbar K F)) : J.map φ.toAlgHom (J.map ψ z) = z := by
    rw [← J.map_comp, show φ.toAlgHom.comp ψ = AlgHom.id K (Kbar K F) from
      AlgHom.ext fun t => φ.apply_symm_apply t]
    exact J.map_id z
  refine ⟨⟨fun n x => J.map ψ (c n x),
      fun n => (isLocallyConstant_division_diff J U.toSubgroup (β n) (c n) (hc n)).comp
        (J.map ψ),
      fun n x y => ?_, fun n x => ?_, fun n x => ?_⟩, β, hβ', fun n σ hσ => ?_⟩
  · have hcomm : ψ.comp (pi1Res K F x.val).toAlgHom =
        ((AlgEquiv.autCongr φ).symm (pi1Res K F x.val)).toAlgHom.comp ψ := by
      refine AlgHom.ext fun t ↦ ?_
      change φ.symm (pi1Res K F x.val t) =
        φ.symm (pi1Res K F x.val (φ (φ.symm t)))
      rw [φ.apply_symm_apply]
    show J.map ψ (c n (x * y)) = J.map ψ (c n x) +
      J.act ((AlgEquiv.autCongr φ).symm (pi1Res K F x.val)) (J.map ψ (c n y))
    rw [divisionCocycle_crossed J U.toSubgroup (β n) (c n) (hc n) x y, map_add,
      ← J.map_comp, hcomm, J.map_comp]
    rfl
  · show (ℓ ^ n : ℕ) • J.map ψ (c n x) = 0
    rw [← map_nsmul, ht', map_zero]
  · show ℓ • J.map ψ (c (n + 1) x) = J.map ψ (c n x)
    rw [← map_nsmul, hstep']
  · show J.map (Kbar K F).val (J.map φ.toAlgHom (J.map ψ (c n ⟨(σ : Pi1 K F), hσ⟩))) = _
    rw [hψ, hc n σ hσ]

attribute [local instance] MarkedPlace.alg MarkedPlace.tower

/-- The local point condition in Proposition 9.1 (`prop:pairtest`), together with
specialization on the global field for each comparison compatible with the specified
embedding of constants. The comparison maps are restriction on automorphisms (`j`),
on the corresponding fundamental groups (`M.ι`), and on the constants (`M.γ`). -/
def HasMarkedPlaces [NumberField K] (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F)
    (f : GK K F → Pi1 K F) : Prop :=
  ∀ (V : ValuationSubring (Kbar K F))
    (M : LocalCurve (decompositionSubgroup K V) (pi1Res K F).ker),
    Continuous M.γ → Function.Surjective (pi1Res M.k M.L) →
    ∃ (R : Place M.k M.L) (u : GaloisSection M.k M.L),
      R.IsRational ∧ IsPointSection M.k M.L R u ∧
        (∀ g, M.ι (u.toHom g) = f (M.γ g)) ∧
        ∀ (v : SAV.Place K) (e : Ω F →+* Ω M.L) (j : Gal(Ω M.L / M.L) →* Gal(Ω F / F)),
          (∀ σ x, e (j σ x) = σ (e x)) →
          (∀ σ, (j σ : Pi1 K F) = M.ι (σ : Pi1 M.k M.L)) →
          ∀ (ψ : Kbar K F →+* Kbar M.k M.L) (b : Kbar M.k M.L →+* AlgebraicClosure v.Completion),
            (∀ x : Kbar K F, e x = (ψ x : Ω M.L)) →
            (∀ x, b (ψ (φ x)) = (v.lift K).top x) →
            ∀ ρ : SAV.GK v.Completion → GK M.k M.L,
              (∀ g, M.γ (ρ g) = φ.autCongr ((v.lift K).res g)) →
              (∀ g x, b (ρ g x) = g (b x)) → Nonempty (MarkedPlace φ f v)

/-- Pull the place of the local point back along the comparison. The residue-field
identification gives the equivariance required by the Kummer test. -/
theorem HasLocalMarks.markedPlaces [NumberField K] {f : GK K F → Pi1 K F}
    (h : HasLocalMarks f) (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) :
    HasMarkedPlaces φ f := by
  intro V M hc hs
  obtain ⟨R, u, hR, hu, he⟩ := h V M hc hs
  refine ⟨R, u, hR, hu, he, ?_⟩
  intro v e j hj hι ψ b hψ hb ρ hρ hg
  have : CharZero M.k := charZero_of_injective_algebraMap (algebraMap ℚ_[M.p] M.k).injective
  have hbase (x : K) :
      b (ψ (algebraMap K (Kbar K F) x)) = algebraMap K (AlgebraicClosure v.Completion) x := by
    have ht := hb (algebraMap K (AlgebraicClosure K) x)
    rw [φ.commutes, AlgHom.commutes] at ht
    exact ht
  obtain ⟨W, alg, tower, r, c, hcoe, hrc, hlift⟩ :=
    PointKummer.exists_placeHom_pullback_of_isPointSection R hR u hu e j hj ψ hψ b hbase
  refine ⟨⟨W, r, c, hcoe, fun x ↦ (hrc _).trans (hb x), fun g ↦ ?_⟩⟩
  obtain ⟨τ, σ, hτ, hσ, hact⟩ := hlift (ρ g)
  refine ⟨σ, ?_, fun z ↦ ?_⟩
  · rw [hσ, hι, hτ, he, hρ]
  · obtain ⟨x, hx, hx'⟩ := hact z
    rw [hx, hx', hg]

/-- The finite logarithm tests hold on any pointed open subgroup with normal
geometric intersection. The section and the intersection determine the subgroup. -/
theorem HasFiniteCoverTests.apply [NumberField K] {f : GK K F → Pi1 K F}
    (h : HasFiniteCoverTests f) (hr : ∀ g, pi1Res K F (f g) = g)
    (U : OpenSubgroup (Pi1 K F)) (hU : ∀ g, f g ∈ U)
    (hn : (U.toSubgroup ⊓ (pi1Res K F).ker).Normal)
    (hab : (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure ≤
      U.toSubgroup) (e : SAV.GK K ≃* GK K F) (he : Continuous e) :
    PartI.PassesFiniteLogTest
      (e.symm.toMonoidHom.comp ((pi1Res K F).comp U.toSubgroup.subtype))
      (fun g ↦ (⟨f (e g), hU (e g)⟩ : U)) := by
  let Δ := (pi1Res K F).ker
  let D := U.toSubgroup ⊓ Δ
  have : D.Normal := hn
  have : T2Space (GK K F) := krullTopology_t2
  have : T1Space (GK K F) := T2Space.t1Space
  have hπ : Continuous (pi1Res K F) :=
    (QuotientGroup.isQuotientMap_mk (inertiaKernel K F)).continuous_iff.mpr (continuous_res K F)
  have hc : IsClosed (Δ : Set (Pi1 K F)) := isClosed_singleton.preimage hπ
  have hΔ : (⁅Δ, Δ⁆ : Subgroup (Pi1 K F)).topologicalClosure ≤ Δ :=
    Subgroup.topologicalClosure_minimal _ Δ.commutator_le_self hc
  have hDopen : IsOpen (Δ.subtype ⁻¹' (D : Set (Pi1 K F))) := by
    have hcoe : Continuous (Δ.subtype : Δ → Pi1 K F) := continuous_subtype_val
    convert U.isOpen.preimage hcoe using 1
    ext x
    change x.val ∈ U ∧ x.val ∈ Δ ↔ x.val ∈ U
    exact and_iff_left x.property
  obtain ⟨V, hV, hVD, htest⟩ := h D (le_inf hab hΔ) inf_le_right hDopen
  have hmem (W : OpenSubgroup (Pi1 K F)) (hW : ∀ g, f g ∈ W) (x : Pi1 K F) :
      x ∈ W ↔ x * (f (pi1Res K F x))⁻¹ ∈ W.toSubgroup ⊓ Δ := by
    have hk : x * (f (pi1Res K F x))⁻¹ ∈ Δ := by
      change pi1Res K F (x * (f (pi1Res K F x))⁻¹) = 1
      rw [map_mul, map_inv, hr, mul_inv_cancel]
    refine ⟨fun hx ↦ ⟨W.mul_mem hx (W.inv_mem (hW _)), hk⟩, fun hx ↦ ?_⟩
    have hmul := W.mul_mem hx.1 (hW (pi1Res K F x))
    rwa [inv_mul_cancel_right] at hmul
  have hVU : V = U := by
    ext x
    rw [hmem V hV, hmem U hU, hVD]
  subst V
  exact htest e he

open scoped _root_.NumberField
open IsDedekindDomain

set_option maxHeartbeats 400000 in
/-- At each finite place, specialize a single generic point by an equivariant valuation.
The local points then pass the simultaneous logarithm test of §6 (`eq:mv`). -/
theorem HasFiniteCoverTests.span_of_specialization [NumberField K]
    {f : GK K F → Pi1 K F} (h : HasFiniteCoverTests f) (hr : ∀ g, pi1Res K F (f g) = g)
    (U : OpenSubgroup (Pi1 K F)) (hU : ∀ g, f g ∈ U)
    (hn : (U.toSubgroup ⊓ (pi1Res K F).ker).Normal)
    (hab : (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure ≤
      U.toSubgroup) (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F)
    (J : SAV.AbVar K) (a : J.Point (Ω F))
    (hfix : ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ U → J.map (σ.toAlgHom.restrictScalars K) a = a)
    (y : ∀ w : HeightOneSpectrum (𝓞 K), J.Point (SAV.Place.finite w).Completion)
    (hy : ∀ w, let v := SAV.Place.finite w
      ∃ Z : MarkedPlace φ f v, PointKummer.reduce J Z.r a = J.toGeom v.Completion (y w))
    (ℓ : ℕ) [Fact ℓ.Prime] (hodd : Odd ℓ)
    (d : ℕ) (L : (∀ w : HeightOneSpectrum (𝓞 K), J.Point (SAV.Place.finite w).Completion) →+
      (Fin d → ℚ_[ℓ])) (hL : ∃ B : ℝ, ∀ x, ‖L x‖ ≤ B) :
    L y ∈ Submodule.span ℚ_[ℓ] (Set.range fun P : J.Point K =>
      L (fun w => J.map (Algebra.ofId K (SAV.Place.finite w).Completion) P)) := by
  obtain ⟨C, β, hβ, hc⟩ := exists_kummerCoverCocycle J U φ a hfix ℓ
  refine h.apply hr U hU hn hab φ.autCongr (continuous_autCongr φ) ℓ hodd J C y ?_ d L hL
  intro n w
  obtain ⟨Z, hz⟩ := hy w
  let v := SAV.Place.finite w
  let d' (g : SAV.GK v.Completion) := C.c n
    ⟨f (φ.autCongr ((v.lift K).res g)), hU _⟩
  refine PointKummer.exists_local_division_specialization J v φ f Z.W Z.r Z.c Z.coe_c
    Z.on_constants Z.equivariant a (β n) (ℓ ^ n) (hβ n) (y w) hz d' ?_
  intro g σ hσ
  have hm : (σ : Pi1 K F) ∈ U := hσ.symm ▸ hU _
  have he : (⟨(σ : Pi1 K F), hm⟩ : U) =
      ⟨f (φ.autCongr ((v.lift K).res g)), hU _⟩ := Subtype.ext hσ
  unfold d'
  rw [← he]
  exact hc n σ hm

/-- The noncontainment in the logarithmic test (draft, Criterion 6.1, `eq:mv`) yields a bounded
scalar additive map separating `y` from `S`. -/
theorem exists_bounded_scalar_of_notMem_log_span {G : Type*} [AddCommGroup G]
    (ℓ : ℕ) [Fact ℓ.Prime] (S : Set G) (y : G) (d : ℕ)
    (L : G →+ (Fin d → ℚ_[ℓ])) (hb : ∃ B : ℝ, ∀ x, ‖L x‖ ≤ B)
    (hy : L y ∉ Submodule.span ℚ_[ℓ] (L '' S)) :
    ∃ M : G →+ ℚ_[ℓ], (∃ C : ℝ, ∀ x, ‖M x‖ ≤ C) ∧
      (∀ x ∈ S, M x = 0) ∧ M y ≠ 0 := by
  obtain ⟨f, hfy, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hy inferInstance
  let fc : (Fin d → ℚ_[ℓ]) →L[ℚ_[ℓ]] ℚ_[ℓ] := ⟨f, f.continuous_of_finiteDimensional⟩
  refine ⟨f.toAddMonoidHom.comp L, ?_, ?_, hfy⟩
  · obtain ⟨B, hB⟩ := hb
    exact ⟨‖fc‖ * B, fun x ↦ fc.le_opNorm_of_le (hB x)⟩
  · intro x hx
    have hm : f (L x) ∈ (Submodule.span ℚ_[ℓ] (L '' S)).map f :=
      ⟨L x, Submodule.subset_span ⟨x, hx, rfl⟩, rfl⟩
    rw [hf, Submodule.mem_bot] at hm
    exact hm

/-- A bounded scalar additive map separating `y` from `S` gives a one-coordinate witness
for the logarithmic test (draft, Criterion 6.1, `eq:mv`). -/
theorem exists_one_coordinate_log_notMem_span_of_scalar {G : Type*} [AddCommGroup G]
    (ℓ : ℕ) [Fact ℓ.Prime] (S : Set G) (y : G)
    (M : G →+ ℚ_[ℓ]) (hb : ∃ C : ℝ, ∀ x, ‖M x‖ ≤ C)
    (hzero : ∀ x ∈ S, M x = 0) (hy : M y ≠ 0) :
    ∃ L : G →+ (Fin 1 → ℚ_[ℓ]), (∃ B : ℝ, ∀ x, ‖L x‖ ≤ B) ∧
      L y ∉ Submodule.span ℚ_[ℓ] (L '' S) := by
  let L : G →+ (Fin 1 → ℚ_[ℓ]) :=
    { toFun := fun x _ ↦ M x
      map_zero' := funext fun _ ↦ M.map_zero
      map_add' := fun x z ↦ funext fun _ ↦ M.map_add x z }
  refine ⟨L, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hb
    exact ⟨C, fun x ↦ (pi_norm_const_le (M x)).trans (hC x)⟩
  · have hspan : Submodule.span ℚ_[ℓ] (L '' S) ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, rfl⟩
      change L x ∈ (⊥ : Submodule ℚ_[ℓ] (Fin 1 → ℚ_[ℓ]))
      rw [Submodule.mem_bot]
      exact funext fun _ ↦ hzero x hx
    intro hmem
    have hLy := hspan hmem
    rw [Submodule.mem_bot] at hLy
    exact hy (congrFun hLy 0)

/-- A point fixed by equivariant decomposition lifts specializes to a local point. The
specializations `b_n(x_{n,v})` of Proposition 9.1 (`prop:pairtest`) are rational over the
completion. Galois descent applies since the lifts act through the local Galois group on the
residue values. -/
theorem PointKummer.exists_reduce_eq_toGeom [NumberField K] (J : SAV.AbVar K)
    (v : SAV.Place K) {W : ValuationSubring (Ω F)} [Algebra K W] [IsScalarTower K W (Ω F)]
    (r : W →ₐ[K] AlgebraicClosure v.Completion) (a : J.Point (Ω F))
    (h : ∀ g : SAV.GK v.Completion, ∃ τ : decompositionSubgroup F W,
      J.map (τ.val.toAlgHom.restrictScalars K) a = a ∧ ∀ z : W, r (τ • z) = g (r z)) :
    ∃ y : J.Point v.Completion, PointKummer.reduce J r a = J.toGeom v.Completion y := by
  let incl : W →ₐ[K] Ω F := IsScalarTower.toAlgHom K W (Ω F)
  obtain ⟨e, he, hred⟩ : ∃ e : J.Point W ≃+ J.Point (Ω F), (∀ z, e z = J.map incl z) ∧
      ∀ x, PointKummer.reduce J r x = J.map r (e.symm x) := ⟨_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hfix (g : SAV.GK v.Completion) :
      J.act g (PointKummer.reduce J r a) = PointKummer.reduce J r a := by
    obtain ⟨τ, hτa, hτr⟩ := h g
    let t : W →ₐ[K] W :=
      { MulSemiringAction.toRingHom (decompositionSubgroup F W) W τ with
        commutes' := fun k => by
          apply Subtype.ext
          change (τ.val.toAlgHom.restrictScalars K) (incl (algebraMap K W k)) =
            incl (algebraMap K W k)
          rw [AlgHom.commutes, AlgHom.commutes] }
    have ht : (τ.val.toAlgHom.restrictScalars K).comp incl = incl.comp t :=
      AlgHom.ext fun _ => rfl
    have hg : r.comp t = (SAV.galHom K g).comp r := AlgHom.ext hτr
    obtain ⟨z, rfl⟩ := e.surjective a
    have hz : J.map (τ.val.toAlgHom.restrictScalars K) (e z) = e (J.map t z) := by
      rw [he, he, ← J.map_comp, ht, J.map_comp]
    rw [hz, e.injective.eq_iff] at hτa
    rw [hred, e.symm_apply_apply, SAV.AbVar.act, ← J.map_comp, ← hg, J.map_comp, hτa]
  obtain ⟨y, hy⟩ := J.descent _ hfix
  exact ⟨y, hy.symm⟩

/-- The completion at a finite place is algebraic over `ℚ_p` for its residue characteristic
`p`. The `ℚ`-completion maps continuously into it, and Mathlib's finiteness of completions
of a number field over those of `ℚ` applies. Used to compare `G_{K_v}` with decomposition
groups in Proposition 9.1 (`prop:pairtest`). -/
theorem exists_padic_completion [NumberField K] (w : HeightOneSpectrum (𝓞 K)) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (ι : ℚ_[p] →+* (SAV.Place.finite w).Completion),
      Continuous ι ∧
      (letI := ι.toAlgebra; Algebra.IsAlgebraic ℚ_[p] (SAV.Place.finite w).Completion) := by
  let v := w.under (𝓞 ℚ)
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have hu := HeightOneSpectrum.uniformContinuous_algebraMap_liesOver (A := 𝓞 ℚ) ℚ K v w
  let ι0 : v.adicCompletion ℚ →+* w.adicCompletion K :=
    (HeightOneSpectrum.adicCompletion.equiv K w).symm.toRingHom.comp
      ((UniformSpace.Completion.mapRingHom _ hu.continuous).comp
        (HeightOneSpectrum.adicCompletion.equiv ℚ v).toRingHom)
  have hι0 : Continuous ι0 :=
    (HeightOneSpectrum.adicCompletion.continuous_ofCompletion K w).comp
      ((UniformSpace.Completion.continuous_map).comp
        (HeightOneSpectrum.adicCompletion.continuous_toCompletion ℚ v))
  let : Algebra (v.adicCompletion ℚ) (w.adicCompletion K) := ι0.toAlgebra
  have : ContinuousSMul (v.adicCompletion ℚ) (w.adicCompletion K) :=
    continuousSMul_of_algebraMap _ _ hι0
  have : IsScalarTower ℚ (v.adicCompletion ℚ) (w.adicCompletion K) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ by
      rw [← RingHom.comp_apply]
      exact congrFun (congrArg DFunLike.coe (Subsingleton.elim _ _)) _
  have hfin : Module.Finite (v.adicCompletion ℚ) (w.adicCompletion K) := inferInstance
  let e := Rat.HeightOneSpectrum.adicCompletion.padicEquiv v
  let p := (Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes)
  have : Fact p.val.Prime := ⟨p.property⟩
  refine ⟨p.val, inferInstance, ι0.comp e.symm.toRingHom, hι0.comp e.symm.continuous, ?_⟩
  let : Algebra ℚ_[p.val] (v.adicCompletion ℚ) := e.symm.toRingHom.toAlgebra
  let : Algebra ℚ_[p.val] (w.adicCompletion K) := (ι0.comp e.symm.toRingHom).toAlgebra
  have : IsScalarTower ℚ_[p.val] (v.adicCompletion ℚ) (w.adicCompletion K) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsIntegral ℚ_[p.val] (v.adicCompletion ℚ) :=
    Algebra.isIntegral_of_surjective e.symm.surjective
  have : Algebra.IsAlgebraic (v.adicCompletion ℚ) (w.adicCompletion K) := inferInstance
  exact Algebra.IsAlgebraic.trans ℚ_[p.val] (v.adicCompletion ℚ) (w.adicCompletion K)


open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar GQp integers norm_gqp_apply) in
/-- **Local marks at every finite place** (draft Proposition 9.1, `prop:pairtest`;
`blueprint/PartI.md`, "Tests for a full section"). Let `v` be the finite place `w` and `p`
its residue characteristic. `K_v` is algebraic over `ℚ_p`, so its algebraic closure is
identified with `Qpbar p`. Let `V` be the prolongation of `v` to `Kbar K F` given by
`(v.lift K).top` and `φ`. Realize `D_V` by a finite extension `k` of `ℚ_p` and base change the
curve to `k` (`exists_local_cover_over_constants`). The local Galois group acts on `Qpbar p`
through `k`, since an element of `Gal(Qpbar p / ℚ_p)` is determined on the algebraic constants.
These comparison maps satisfy the hypotheses of `HasMarkedPlaces`, which then gives a marked
place. No condition on the residue characteristic is needed, so this works also above 2. -/
theorem HasMarkedPlaces.nonempty_markedPlace [NumberField K] (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    (h : HasMarkedPlaces φ f) (w : HeightOneSpectrum (𝓞 K)) :
    Nonempty (MarkedPlace φ f (SAV.Place.finite w)) := by
  classical
  let v := SAV.Place.finite w
  obtain ⟨p, _, ι, -, halg⟩ := exists_padic_completion w
  let Kv := v.Completion
  let Av := AlgebraicClosure Kv
  let : Algebra ℚ_[p] Kv := ι.toAlgebra
  have : Algebra.IsAlgebraic ℚ_[p] Kv := halg
  have : IsAlgClosure ℚ_[p] Av := ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ_[p] Kv Av⟩
  let β : Qpbar p ≃ₐ[ℚ_[p]] Av := IsAlgClosure.equiv ℚ_[p] (Qpbar p) Av
  let top := (v.lift K).top
  let t : Kbar K F →+* Qpbar p :=
    β.symm.toRingHom.comp (top.toRingHom.comp φ.symm.toRingHom)
  let V := (integers (Qpbar p)).comap t
  -- The local Galois group acts on `Qpbar p` through `β`.
  let g' (g : SAV.GK v.Completion) : GQp p :=
    AlgEquiv.autCongr β.symm (g.restrictScalars ℚ_[p])
  have hg' (g : SAV.GK v.Completion) (x : Kbar K F) :
      t (φ.autCongr ((v.lift K).res g) x) = g' g (t x) := by
    change β.symm (top (φ.symm (φ ((v.lift K).res g (φ.symm x))))) =
      β.symm (g (β (β.symm (top (φ.symm x)))))
    rw [φ.symm_apply_apply, β.apply_symm_apply]
    exact congrArg β.symm ((v.lift K).res_spec g _)
  have hD (g : SAV.GK v.Completion) :
      φ.autCongr ((v.lift K).res g) ∈ decompositionSubgroup K V := by
    refine MulAction.mem_stabilizer_iff.mpr ?_
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    change ‖t ((φ.autCongr ((v.lift K).res g))⁻¹ x)‖ ≤ 1 ↔ ‖t x‖ ≤ 1
    rw [← map_inv, ← map_inv, hg', norm_gqp_apply]
  obtain ⟨k, hk, i, γ, hi, hγi, hγr, hγ⟩ := exists_decomposition_realization ⊤ V p t rfl
  rw [OpenSubgroup.toSubgroup_top, inf_top_eq] at hγr
  have : IsAlgClosure k (Qpbar p) := ⟨inferInstance, inferInstance⟩
  have hsurjF : Function.Surjective (pi1Res K F) := fun g ↦ by
    obtain ⟨σ, rfl⟩ := surjective_res_of_curve hF g
    exact ⟨(σ : Pi1 K F), rfl⟩
  have hH : (⊤ : OpenSubgroup (Pi1 K F)).toSubgroup.map (pi1Res K F) = ⊤ := by
    rw [OpenSubgroup.toSubgroup_top, Subgroup.map_top, MonoidHom.range_eq_top.mpr hsurjF]
  obtain ⟨M, -, hMc, -, e, j, -, hj, hjι, hsurj, ψ, u, ρ, hψ, hu, hργ, huρ⟩ :=
    exists_local_cover_over_constants hF hg ⊤ hH _ p k (Qpbar p) i t γ hi hγi hγr hγ
  let M' : LocalCurve (decompositionSubgroup K V) (pi1Res K F).ker :=
    { M with map_ker := by rw [M.map_ker, OpenSubgroup.toSubgroup_top, inf_top_eq] }
  obtain ⟨-, -, -, -, -, hfin⟩ := h V M' hMc hsurj
  -- Choose the local Galois elements over `k`.
  have hs (g : SAV.GK v.Completion) :
      ∃ s : Gal(Qpbar p / k), γ s = φ.autCongr ((v.lift K).res g) := by
    rw [← hγr] at hD
    exact hD g
  choose s hs using hs
  have hsg (g : SAV.GK v.Completion) (y : Qpbar p) : s g y = g' g y := by
    have h1 : (g' g)⁻¹ * (s g).restrictScalars ℚ_[p] = 1 := by
      refine eq_one_of_fixes_padicEmbedding t _ fun x ↦ ?_
      rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv]
      change (g' g).symm (s g (t x)) = t x
      rw [← hγ, hs, hg', AlgEquiv.symm_apply_apply]
    have h2 := congrArg (fun σ : GQp p ↦ σ y) (inv_mul_eq_one.mp h1)
    exact h2.symm
  let b : Kbar M'.k M'.L →+* AlgebraicClosure v.Completion := β.toRingHom.comp u
  refine hfin v e j hj hjι ψ b (fun x ↦ hψ x) (fun x ↦ ?_) (fun g ↦ ρ (s g))
    (fun g ↦ (hργ (s g)).trans (hs g)) (fun g x ↦ ?_)
  · change β (u (ψ (φ x))) = top x
    rw [hu]
    change β (β.symm (top (φ.symm (φ x)))) = top x
    rw [β.apply_symm_apply, φ.symm_apply_apply]
  · change β (u (ρ (s g) x)) = g (β (u x))
    rw [huρ, hsg]
    change β (β.symm (g (β (u x)))) = _
    rw [β.apply_symm_apply]

/-- At a finite place the specialization of a point fixed by a pointed cover depends only on
the local section. Specializing a common division point gives the same local Galois differences
for both marks, so the difference of the specializations is divisible by every positive integer.
This is the finite-quotient argument of draft §8, Lemma `lem:avoid`. -/
theorem MarkedPlace.specialization_unique {K F : Type} [Field K] [NumberField K]
    [Field F] [Algebra K F] {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}
    {f : GK K F → Pi1 K F} (U : OpenSubgroup (Pi1 K F)) (hU : ∀ g, f g ∈ U)
    (J : SAV.AbVar K) (a : J.Point (Ω F))
    (hfix : ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ U →
      J.map (σ.toAlgHom.restrictScalars K) a = a)
    (w : HeightOneSpectrum (𝓞 K)) (Z Z' : MarkedPlace φ f (SAV.Place.finite w))
    (y y' : J.Point (SAV.Place.finite w).Completion)
    (hy : PointKummer.reduce J Z.r a = J.toGeom (SAV.Place.finite w).Completion y)
    (hy' : PointKummer.reduce J Z'.r a = J.toGeom (SAV.Place.finite w).Completion y') :
    y = y' := by
  let v := SAV.Place.finite w
  apply sub_eq_zero.mp
  apply AV.Local.eq_zero_of_forall_nsmul_local (G := J)
  intro N hN
  obtain ⟨b, hb⟩ := SAV.PowAPI.surj J (Ω F) hN a
  change N • b = a at hb
  have hI : ∀ σ ∈ inertiaKernel K F, J.map (σ.toAlgHom.restrictScalars K) b = b := by
    refine PointKummer.fixed_division_of_fixed_inertiaKernel J hN b ?_
    intro τ hτ
    rw [hb]
    apply hfix
    rw [(QuotientGroup.eq_one_iff _).mpr hτ]
    exact U.one_mem
  obtain ⟨c, hc⟩ := exists_divisionCocycle J U.toSubgroup a N hN b hb hfix hI
  let d (g : SAV.GK v.Completion) : J.Point (AlgebraicClosure K) :=
    J.map φ.symm.toAlgHom (c ⟨f (φ.autCongr ((v.lift K).res g)), hU _⟩)
  have hd (g : SAV.GK v.Completion) (σ : Gal(Ω F / F))
      (hσ : (σ : Pi1 K F) = f (φ.autCongr ((v.lift K).res g))) :
      J.map (Kbar K F).val (J.map φ.toAlgHom (d g)) =
        J.map (σ.toAlgHom.restrictScalars K) b - b := by
    have hm : (σ : Pi1 K F) ∈ U := hσ.symm ▸ hU _
    have he : (⟨(σ : Pi1 K F), hm⟩ : U) = ⟨_, hU _⟩ := Subtype.ext hσ
    dsimp only [d]
    rw [← J.map_comp φ.toAlgHom φ.symm.toAlgHom,
      show φ.toAlgHom.comp φ.symm.toAlgHom = AlgHom.id K (Kbar K F) from
      AlgHom.ext φ.apply_symm_apply, J.map_id, ← he, hc]
  obtain ⟨Q, hQ, hQd⟩ := PointKummer.exists_local_division_specialization J v φ f
    Z.W Z.r Z.c Z.coe_c Z.on_constants Z.equivariant a b N hb y hy d hd
  obtain ⟨Q', hQ', hQ'd⟩ := PointKummer.exists_local_division_specialization J v φ f
    Z'.W Z'.r Z'.c Z'.coe_c Z'.on_constants Z'.equivariant a b N hb y' hy' d hd
  have hfixed (g : SAV.GK v.Completion) : J.act g (Q - Q') = Q - Q' := by
    have he := (hQd g).trans (hQ'd g).symm
    change J.act g Q - Q = J.act g Q' - Q' at he
    rw [map_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mp he
  obtain ⟨R, hR⟩ := J.descent _ hfixed
  change J.toGeom v.Completion R = Q - Q' at hR
  refine ⟨R, ?_⟩
  apply J.map_injective (IsScalarTower.toAlgHom K v.Completion (AlgebraicClosure v.Completion))
  change J.toGeom v.Completion (N • R) = J.toGeom v.Completion (y - y')
  rw [map_nsmul, hR, smul_sub, hQ, hQ', map_sub]

section MarkedComparisons

namespace PartI

open scoped commutatorElement

/-- At each level, a cover cocycle pulls back along an abelian section, as used in
the construction of the classes in draft §8 (`sec:joint`). The restriction of
the cover cocycle to the geometric kernel is a locally constant homomorphism
to an abelian group, so it kills the closed geometric commutator. -/
theorem CoverCocycle.crossed_of_section_mod {K F : Type} [Field K] [NumberField K]
    [Field F] [Algebra K F] (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F)
    (f : GK K F → Pi1 K F) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    {J : SAV.AbVar K} {q : ℕ} (C : CoverCocycle (coverProj φ (⊤ : OpenSubgroup (Pi1 K F))) J q)
    (n : ℕ) (g h : SAV.GK K) :
    let s : SAV.GK K → (⊤ : OpenSubgroup (Pi1 K F)).toSubgroup :=
      fun σ ↦ ⟨f (φ.autCongr σ), trivial⟩
    C.c n (s (g * h)) = C.c n (s g) + J.act g (C.c n (s h)) := by
  intro s
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : T2Space (GK K F) := krullTopology_t2
  have : T1Space (GK K F) := T2Space.t1Space
  let U : OpenSubgroup (Pi1 K F) := ⊤
  let D := (pi1Res K F).ker
  let i : Pi1 K F →* U.toSubgroup := (MonoidHom.id _).codRestrict _ (fun _ ↦ trivial)
  have hi (a : Pi1 K F) : coverProj φ U (i a) = (φ.autCongr).symm (pi1Res K F a) := rfl
  have hiD (a : D) : coverProj φ U (i a.val) = 1 := by
    rw [hi, MonoidHom.mem_ker.mp a.property, map_one]
  have hproj : Continuous (pi1Res K F) :=
    (QuotientGroup.isQuotientMap_mk (inertiaKernel K F)).continuous_iff.mpr (continuous_res K F)
  have hD : IsClosed (D : Set (Pi1 K F)) :=
    (isClosed_singleton (x := (1 : GK K F))).preimage hproj
  have hic : Continuous i := by
    change Continuous (fun a : Pi1 K F ↦ (⟨a, trivial⟩ : U.toSubgroup))
    exact continuous_id.subtype_mk _
  let t (a : D) := C.c n (i a.val)
  have ht : IsLocallyConstant t :=
    (C.locallyConstant n).comp_continuous (hic.comp continuous_subtype_val)
  let b : D →* Multiplicative (J.Point (AlgebraicClosure K)) :=
    MonoidHom.mk' (fun a ↦ Multiplicative.ofAdd (t a)) fun a a' ↦ by
      change C.c n (i (a.val * a'.val)) = C.c n (i a.val) + C.c n (i a'.val)
      rw [map_mul, C.crossed, hiD, J.act_one]
  let S := b.ker.map D.subtype
  have hS : IsClosed (S : Set (Pi1 K F)) :=
    hD.isClosedEmbedding_subtypeVal.isClosedMap _ (ht.isClosed_fiber 0)
  have hcomm : (⁅D, D⁆ : Subgroup (Pi1 K F)).topologicalClosure ≤ S := by
    apply Subgroup.topologicalClosure_minimal _ _ hS
    exact Subgroup.commutator_le.mpr fun a ha a' ha' ↦
      ⟨⁅(⟨a, ha⟩ : D), (⟨a', ha'⟩ : D)⁆, by
        change b _ = 1
        rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
        exact mul_comm _ _, rfl⟩
  let r := f (φ.autCongr (g * h)) * (f (φ.autCongr g) * f (φ.autCongr h))⁻¹
  have hr : r ∈ (⁅D, D⁆ : Subgroup (Pi1 K F)).topologicalClosure := by
    unfold r
    rw [map_mul]
    exact hab _ _
  obtain ⟨a, ha, he⟩ := hcomm hr
  have hzero : C.c n (i r) = 0 := by
    rw [← he]
    exact ha
  have hπr : coverProj φ U (i r) = 1 := by
    rw [← he]
    exact hiD a
  have hπg : coverProj φ U (s g) = g := by
    change (φ.autCongr).symm (pi1Res K F (f (φ.autCongr g))) = g
    rw [hres, MulEquiv.symm_apply_apply]
  have hmul : i r * (s g * s h) = s (g * h) := by
    apply Subtype.ext
    change r * (f (φ.autCongr g) * f (φ.autCongr h)) = f (φ.autCongr (g * h))
    exact inv_mul_cancel_right _ _
  rw [← hmul, C.crossed, hzero, hπr, J.act_one, zero_add, C.crossed, hπg]

end PartI

namespace PartI

open TauCeti

/-- An integral Tate test that is a coboundary on a subgroup remains a coboundary
on subgroups of its conjugates, as used in draft Lemma 8.1 (`lem:avoid`). -/
theorem TateTest.exists_coboundary_of_conj {L : Type} [Field L] {A : SAV.AbVar L}
    (T : TateTest A) (H H' : Subgroup (GK L L)) (τ : GK L L)
    (hconj : ∀ g ∈ H', τ * g * τ⁻¹ ∈ H)
    (h : ∃ t, ∀ g ∈ H, T.z g = TateModule.mapLinearMap (A.map g.toAlgHom) t - t) :
    ∃ t, ∀ g ∈ H', T.z g = TateModule.mapLinearMap (A.map g.toAlgHom) t - t := by
  let M := TateModule T.q.val (A.Point (Kbar L L))
  let ρ (g : GK L L) : M →ₗ[ℤ_[T.q.val]] M := TateModule.mapLinearMap (A.map g.toAlgHom)
  have hmul (g h : GK L L) (x : M) : ρ (g * h) x = ρ g (ρ h x) := by
    have hm : A.map (g * h).toAlgHom = (A.map g.toAlgHom).comp (A.map h.toAlgHom) :=
      AddMonoidHom.ext (A.map_comp g.toAlgHom h.toAlgHom)
    change TateModule.map (A.map (g * h).toAlgHom) x =
      TateModule.map (A.map g.toAlgHom) (TateModule.map (A.map h.toAlgHom) x)
    rw [hm, TateModule.map_comp, AddMonoidHom.comp_apply]
  have hone (x : M) : ρ 1 x = x := by
    have hm : A.map (1 : GK L L).toAlgHom = AddMonoidHom.id _ :=
      AddMonoidHom.ext A.map_id
    change TateModule.map (A.map (1 : GK L L).toAlgHom) x = x
    rw [hm, TateModule.map_id, AddMonoidHom.id_apply]
  have hinv : Function.LeftInverse (ρ τ⁻¹) (ρ τ) := by
    intro x
    rw [← hmul, inv_mul_cancel, hone]
  obtain ⟨t, ht⟩ := h
  change ∀ g ∈ H, T.z g = ρ g t - t at ht
  let t' := ρ τ⁻¹ (t + T.z τ)
  have ht' : ρ τ t' = t + T.z τ := by
    rw [show t' = ρ τ⁻¹ (t + T.z τ) from rfl, ← hmul, mul_inv_cancel, hone]
  refine ⟨t', fun g hg => ?_⟩
  let a := τ * g * τ⁻¹
  have he : τ * g = a * τ := by simp [a, mul_assoc]
  change T.z g = ρ g t' - t'
  apply hinv.injective
  calc
    ρ τ (T.z g) = T.z (τ * g) - T.z τ := by
      rw [T.cocycle, add_sub_cancel_left]
    _ = ρ a (t + T.z τ) - (t + T.z τ) := by
      rw [he, T.cocycle]
      change T.z a + ρ a (T.z τ) - T.z τ = _
      rw [ht a (hconj g hg), map_add]
      abel
    _ = ρ τ (ρ g t' - t') := by
      rw [← ht', ← hmul a τ t', ← he, hmul τ g t', map_sub]

end PartI

namespace PartI

open _root_.ValuationSubring TauCeti IsDedekindDomain
open scoped _root_.NumberField

variable {L : Type} [Field L] [NumberField L]

local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

namespace DivisionTest

variable {A : SAV.AbVar L} (C : DivisionTest A)

/-- A nonzero value somewhere yields a single integral test. At any place with
zero value the test is locally trivial (draft Lemma 8.1). -/
theorem exists_tateTest {H : Subgroup (GK L L)}
    {w : HeightOneSpectrum (𝓞 L)} {y : A.Point (SAV.Place.finite w).Completion}
    (hy : C.HasValue H w y) (hne : y ≠ 0) :
    ∃ T : TateTest A, ∀ H' w', C.HasValue H' w' 0 →
      ∃ t, ∀ g ∈ H', T.z g = TateModule.mapLinearMap (A.map g.toAlgHom) t - t := by
  obtain ⟨q, hq⟩ := C.exists_not_coboundary hy hne
  exact ⟨⟨q, C.tate q, C.continuous_tate q, C.tate_mul q, hq⟩,
    fun _ _ h ↦ C.local_coboundary_of_zero h q⟩

end DivisionTest

attribute [local instance] MarkedMap.field MarkedMap.alg MarkedPlace.alg MarkedPlace.tower

namespace MarkedMap

variable {A : SAV.AbVar L} (B : MarkedMap A)

omit [NumberField L] in
/-- The generic value is fixed by the arithmetic Galois group. -/
theorem map_generic (σ : Gal(Ω B.F / B.F)) : A.map (σ.toAlgHom.restrictScalars L) B.generic =
    B.generic := by
  unfold generic
  rw [← A.map_comp, show (σ.toAlgHom.restrictScalars L).comp (IsScalarTower.toAlgHom L B.F
    (Ω B.F)) = IsScalarTower.toAlgHom L B.F (Ω B.F) from AlgHom.ext σ.commutes]

/-- Pull the finite Kummer cocycles back along the representative. Only their
restriction to the abelian quotient is needed. -/
theorem exists_localized_cocycles (q : Nat.Primes) :
    ∃ c : ℕ → SAV.GK L → A.Point (AlgebraicClosure L),
      (∀ n, IsLocallyConstant (c n)) ∧ (∀ n g, (q.val ^ n) • c n g = 0) ∧
      (∀ n g, q.val • c (n + 1) g = c n g) ∧
      (∀ n g h, c n (g * h) = c n g + A.act g (c n h)) ∧
      ∀ w y, B.HasValue w y → ∀ n : ℕ, let v := SAV.Place.finite w
        ∃ b : A.Point (AlgebraicClosure v.Completion),
          (q.val ^ n) • b = A.toGeom v.Completion y ∧
          ∀ g, A.act g b - b = A.map (v.lift L).top (c n ((v.lift L).res g)) := by
  let U : OpenSubgroup (Pi1 L B.F) := ⊤
  obtain ⟨C, β, hβ, hc⟩ := exists_kummerCoverCocycle A U B.φ B.generic
    (fun σ _ ↦ B.map_generic σ) q.val
  let s : SAV.GK L → U.toSubgroup := fun g ↦ ⟨B.f (B.φ.autCongr g), trivial⟩
  have hs : Continuous s := (B.cont.comp (continuous_autCongr B.φ)).subtype_mk _
  refine ⟨fun n g ↦ C.c n (s g), fun n ↦ (C.locallyConstant n).comp_continuous hs,
    fun n g ↦ C.torsion n (s g), fun n g ↦ C.compatible n (s g),
    fun n g h ↦ C.crossed_of_section_mod B.φ B.f B.res B.ab n g h, ?_⟩
  rintro w y ⟨Z, hy⟩ n
  let v := SAV.Place.finite w
  let d (g : SAV.GK v.Completion) := C.c n (s ((v.lift L).res g))
  refine PointKummer.exists_local_division_specialization A v B.φ B.f Z.W Z.r Z.c Z.coe_c
    Z.on_constants Z.equivariant B.generic (β n) (q.val ^ n) (hβ n) y hy d ?_
  intro g σ hσ
  have he : s ((v.lift L).res g) = ⟨(σ : Pi1 L B.F), trivial⟩ := Subtype.ext hσ.symm
  unfold d
  rw [he]
  exact hc n σ trivial

/-- **Point and graph differences**, draft §8, `sec:joint`. The two sides of an
equality can be maps on different conjugate factors. Pull their Kummer cocycles
back separately. After subtraction we still obtain a global cocycle at every
level, and its restrictions are the Kummer classes of the actual differences. -/
theorem exists_difference (D : MarkedMap A) (e : AlgebraicClosure L ≃ₐ[L] Kbar L L) :
    ∃ C : DivisionTest A, ∀ w x y, B.HasValue w x → D.HasValue w y →
      C.HasValue (localGaloisRestriction e w).range w (x - y) := by
  choose c hc hct hcs hcm hcl using B.exists_localized_cocycles
  choose d hd hdt hds hdm hdl using D.exists_localized_cocycles
  let z (q : Nat.Primes) (n : ℕ) (g : SAV.GK L) := c q n g - d q n g
  let t (q : Nat.Primes) (n : ℕ) := transportKummerCocycle A e (z q n)
  have hcst : ∀ q n, IsLocallyConstant (t q n) := by
    intro q n
    have hz : IsLocallyConstant (z q n) := (hc q n).sub (hd q n)
    exact (hz.comp_continuous (continuous_autCongr e.symm)).comp (A.map e.toAlgHom)
  have ht (q : Nat.Primes) (n : ℕ) (g : GK L L) : (q.val ^ n) • t q n g = 0 := by
    unfold t transportKummerCocycle z
    rw [← map_nsmul, smul_sub, hct, hdt, sub_self, map_zero]
  have hs (q : Nat.Primes) (n : ℕ) (g : GK L L) : q.val • t q (n + 1) g = t q n g := by
    unfold t transportKummerCocycle z
    rw [← map_nsmul, smul_sub, hcs, hds]
  have hm (q : Nat.Primes) (n : ℕ) (g h : GK L L) :
      t q n (g * h) = t q n g + A.map g.toAlgHom (t q n h) := by
    apply transportKummerCocycle_mul A e (z q n) _ g h
    intro σ τ
    unfold z
    rw [hcm, hdm, map_sub]
    abel
  refine ⟨⟨t, hcst, ht, hs, hm⟩, fun w x y hx hy ↦ ?_⟩
  let v := SAV.Place.finite w
  refine ⟨localConstantEmbedding e w, localGaloisRestriction e w, rfl,
    localConstantEmbedding_equivariant e w, fun q n ↦ ?_⟩
  obtain ⟨b, hb, hb'⟩ := hcl q w x hx n
  obtain ⟨a, ha, ha'⟩ := hdl q w y hy n
  refine ⟨b - a, by rw [smul_sub, hb, ha, map_sub], fun g ↦ ?_⟩
  change A.act g (b - a) - (b - a) =
    A.map (localConstantEmbedding e w) (transportKummerCocycle A e (z q n)
      (localGaloisRestriction e w g))
  rw [map_transportKummerCocycle_localRestriction]
  unfold z
  rw [map_sub, map_sub, ← hb' g, ← ha' g]
  abel

/-- An equality of two marked values which fails somewhere gives a single
integral Tate test. Where the equality holds, the test is a coboundary on
every conjugate decomposition group. Draft Lemma 8.1 (`lem:avoid`). -/
theorem exists_tateTest (D : MarkedMap A) (e : AlgebraicClosure L ≃ₐ[L] Kbar L L)
    (hne : ∃ w x y, B.HasValue w x ∧ D.HasValue w y ∧ x ≠ y) :
    ∃ T : TateTest A, ∀ w x, B.HasValue w x → D.HasValue w x →
      ∀ V : ValuationSubring (Kbar L L), (∃ τ : GK L L,
        ∀ g ∈ decompositionSubgroup L V, τ * g * τ⁻¹ ∈ (localGaloisRestriction e w).range) →
        T.LocalZero V := by
  obtain ⟨C, hC⟩ := B.exists_difference D e
  obtain ⟨w, x, y, hx, hy, hxy⟩ := hne
  obtain ⟨T, hT⟩ := C.exists_tateTest (hC w x y hx hy) (sub_ne_zero.mpr hxy)
  refine ⟨T, ?_⟩
  rintro w' x' h₁ h₂ V ⟨τ, hτ⟩
  have h := hC w' x' x' h₁ h₂
  rw [sub_self] at h
  exact T.exists_coboundary_of_conj _ _ τ hτ (hT _ _ h)

end MarkedMap

end PartI

end MarkedComparisons

section SplitTests

open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar integers)
open Filter

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- **A point section through a given prolongation** (draft §1, the point map). Conjugate any
point section by an automorphism trivial on `K̄` moving its prolongation to `W`. -/
theorem exists_pointSection_of_liesOver [CharZero K] {P : Place K F} (hP : P.IsRational)
    {W : ValuationSubring (Ω F)} (hW : LiesOver K F W P) :
    ∃ t : GaloisSection K F,
      ∀ g, ∃ σ ∈ decompositionSubgroup F W, (σ : Pi1 K F) = t.toHom g := by
  obtain ⟨t₀, W₀, hW₀, ht₀⟩ := exists_pointSection_of_charZero K F hP
  obtain ⟨ρ, hρ⟩ := exists_smul_eq_of_liesOver_of_charZero hW₀ hW
  obtain ⟨ρ', hρW, hres⟩ : ∃ ρ' : Gal(Ω F / F), ρ' • W₀ = W ∧ res K F ρ' = 1 := by
    obtain ⟨τ, hτ, hτres⟩ :=
      exists_mem_decompositionSubgroup_res_eq_of_charZero hP hW₀ (res K F ρ)⁻¹
    refine ⟨ρ * τ, ?_, ?_⟩
    · rw [mul_smul, MulAction.mem_stabilizer_iff.mp hτ, hρ]
    · rw [map_mul, hτres, mul_inv_cancel]
  have hc : (ρ' : Pi1 K F) ∈ (pi1Res K F).ker := MonoidHom.mem_ker.mpr hres
  let t : GaloisSection K F :=
    { toHom :=
        { toMonoidHom := (MulAut.conj (ρ' : Pi1 K F)).toMonoidHom.comp t₀.toHom.toMonoidHom
          continuous_toFun := (continuous_const.mul t₀.toHom.continuous).mul continuous_const }
      isSection := by
        intro g σ hσ
        change (σ : Pi1 K F) = (ρ' : Pi1 K F) * t₀.toHom g * (ρ' : Pi1 K F)⁻¹ at hσ
        change pi1Res K F (σ : Pi1 K F) = g
        rw [hσ, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hc, t₀.pi1Res_apply,
          one_mul, inv_one, mul_one] }
  refine ⟨t, fun g ↦ ?_⟩
  obtain ⟨σ, hσ, he⟩ := ht₀ g
  refine ⟨ρ' * σ * ρ'⁻¹, ?_, ?_⟩
  · rw [← hρW, decompositionSubgroup, MulAction.stabilizer_smul_eq_stabilizer_map_conj]
    exact ⟨σ, hσ, rfl⟩
  · show ((ρ' * σ * ρ'⁻¹ : Gal(Ω F / F)) : Pi1 K F) =
      (ρ' : Pi1 K F) * t₀.toHom g * (ρ' : Pi1 K F)⁻¹
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, he]

/-- **Descent of a geometric point** (draft §8, proof of Lemma 8.2, `lem:graph`, second
paragraph). Let `W` be a place of `Ω` trivial on `K̄` and nontrivial on `F`. If every element of
an odd decomposition group lifts to an automorphism preserving the trace of `W` on `C = K̄ F`,
then so does every element of `G_K`: the lifts form a closed set, its image is compact, and the
odd decomposition groups are dense (`dense_odd_decomposition`). The point then descends to a
rational place (`exists_rational_place_of_invariant_valuation`). -/
theorem exists_rational_place_of_forall_decomposition_invariant [NumberField K]
    (hF : IsCurveFunctionField K F) (W : ValuationSubring (Ω F))
    (hWK : ∀ c : Kbar K F, (c : Ω F) ∈ W) (hproper : ∃ a : F, algebraMap F (Ω F) a ∉ W)
    (hfix : ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
      ∀ g ∈ decompositionSubgroup K V, ∃ σ : Gal(Ω F / F), res K F σ = g ∧
        ∀ x ∈ (Kbar K F).toSubfield ⊔ (algebraMap F (Ω F)).fieldRange, σ x ∈ W ↔ x ∈ W) :
    ∃ P : Place K F, P.IsRational ∧ LiesOver K F W P := by
  have : T2Space (GK K F) := krullTopology_t2
  let C : Subfield (Ω F) := (Kbar K F).toSubfield ⊔ (algebraMap F (Ω F)).fieldRange
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let T : Set Gal(Ω F / F) := ⋂ x : C, {σ | σ (x : Ω F) ∈ W ↔ (x : Ω F) ∈ W}
  have hT : IsClosed T := by
    refine isClosed_iInter fun x => ?_
    by_cases hx : (x : Ω F) ∈ W
    · simp only [hx, iff_true]
      have h1 := isLocallyConstant_apply (x : Ω F) ((W : Set (Ω F))ᶜ)
      rw [Set.preimage_compl] at h1
      exact isOpen_compl_iff.mp h1
    · simp only [hx, iff_false]
      exact (isLocallyConstant_apply (x : Ω F) (W : Set (Ω F))).isClosed_compl
  have hS : IsClosed (res K F '' T) := (hT.isCompact.image (continuous_res K F)).isClosed
  have hsub : {g : GK K F | ∃ V : ValuationSubring (Kbar K F),
      Odd (ringChar (IsLocalRing.ResidueField V)) ∧ g ∈ decompositionSubgroup K V} ⊆
        res K F '' T := by
    rintro g ⟨V, hV, hg⟩
    obtain ⟨σ, hσ, hσW⟩ := hfix V hV g hg
    exact ⟨σ, Set.mem_iInter.mpr fun x => hσW x x.2, hσ⟩
  have hinv (σ : Gal(Ω F / F)) {x : Ω F} (hx : x ∈ C) : σ x ∈ W ↔ x ∈ W := by
    obtain ⟨τ, hτ, hτσ⟩ :=
      closure_minimal hsub hS (dense_odd_decomposition K (Kbar K F) (res K F σ))
    have hagree : C ≤ σ.toRingHom.eqLocusField τ.toRingHom := by
      refine sup_le ?_ ?_
      · intro y hy
        let c : Kbar K F := ⟨y, hy⟩
        change σ (c : Ω F) = τ (c : Ω F)
        rw [← res_apply_coe K F σ c, ← res_apply_coe K F τ c, hτσ]
      · rintro _ ⟨a, rfl⟩
        change σ (algebraMap F (Ω F) a) = τ (algebraMap F (Ω F) a)
        rw [AlgEquiv.commutes, AlgEquiv.commutes]
    rw [show σ x = τ x from hagree hx]
    exact Set.mem_iInter.mp hτ ⟨x, hx⟩
  exact exists_rational_place_of_invariant_valuation hF W C hWK le_sup_left le_sup_right
    hproper hinv

/-- The local mark of `f` at `V` is the geometric point `W` (draft §8, `lem:graph`: "one
coordinate is identically equal to an algebraic point"). For a local comparison `M` at `V`, a
rational place `R` whose point section induces `f` has a prolongation `Z` which restricts along
the embedding `e` of algebraic closures to the same place of the compositum `K̄ F` as `W`. -/
def IsLocalMark (f : GK K F → Pi1 K F) (W : ValuationSubring (Ω F))
    (V : ValuationSubring (Kbar K F)) : Prop :=
  ∃ M : LocalCurve (decompositionSubgroup K V) (pi1Res K F).ker,
    Function.Injective M.γ ∧ Continuous M.γ ∧
    (decompositionSubgroup K V).comap (pi1Res K F) ≤ M.ι.toMonoidHom.range ∧
    ∃ (e : Ω F →+* Ω M.L) (j : Gal(Ω M.L / M.L) →* Gal(Ω F / F)),
      (∀ σ x, e (j σ x) = σ (e x)) ∧ (∀ σ, (j σ : Pi1 K F) = M.ι (σ : Pi1 M.k M.L)) ∧
      ∃ (R : Place M.k M.L) (v : GaloisSection M.k M.L) (Z : ValuationSubring (Ω M.L)),
        R.IsRational ∧ IsPointSection M.k M.L R v ∧ (∀ g, M.ι (v.toHom g) = f (M.γ g)) ∧
        LiesOver M.k M.L Z R ∧
        ∀ x ∈ (Kbar K F).toSubfield ⊔ (algebraMap F (Ω F)).fieldRange, e x ∈ Z ↔ x ∈ W

/-- **A mark equal to a rational point is diagonal** (draft §8, `lem:graph`, "This makes the
family diagonal"). Take a point section `t` through the trace `Z.comap e` of the mark; the lift
of `t ∘ γ` through the comparison is a point section of the same local place `R`. -/
theorem hasSameLocalMark_of_mark_eq [CharZero K] {f : GK K F → Pi1 K F} {P : Place K F}
    (hP : P.IsRational) {W : ValuationSubring (Ω F)} (hWP : LiesOver K F W P)
    {V : ValuationSubring (Kbar K F)} (M : LocalCurve (decompositionSubgroup K V) (pi1Res K F).ker)
    (hγi : Function.Injective M.γ) (hγc : Continuous M.γ)
    (hι : (decompositionSubgroup K V).comap (pi1Res K F) ≤ M.ι.toMonoidHom.range)
    (e : Ω F →+* Ω M.L) (j : Gal(Ω M.L / M.L) →* Gal(Ω F / F))
    (he : ∀ σ x, e (j σ x) = σ (e x)) (hj : ∀ σ, (j σ : Pi1 K F) = M.ι (σ : Pi1 M.k M.L))
    {R : Place M.k M.L} (hR : R.IsRational) {v : GaloisSection M.k M.L}
    (hv : IsPointSection M.k M.L R v) (hvf : ∀ g, M.ι (v.toHom g) = f (M.γ g))
    {Z : ValuationSubring (Ω M.L)} (hZ : LiesOver M.k M.L Z R)
    (hagree : ∀ a : F, e (algebraMap F (Ω F) a) ∈ Z ↔ algebraMap F (Ω F) a ∈ W) :
    HasSameLocalMark f P V := by
  have hW' : LiesOver K F (Z.comap e) P := by
    intro a
    rw [ValuationSubring.mem_comap, hagree a]
    exact hWP a
  obtain ⟨t, ht⟩ := exists_pointSection_of_liesOver hP hW'
  let γ : GK M.k M.L →ₜ* GK K F := ⟨M.γ, hγc⟩
  have hcomap (σ : Gal(Ω M.L / M.L)) (Q : ValuationSubring (Ω M.L)) :
      (σ • Q).comap e = j σ • Q.comap e := by
    ext x
    simp only [ValuationSubring.mem_comap, mem_pointwise_smul_iff_inv_smul_mem,
      AlgEquiv.smul_def, ← he, map_inv]
  have hf (g : GK M.k M.L) : (t.toHom.comp γ) g ∈ M.ι.toMonoidHom.range := by
    apply hι
    show pi1Res K F (t.toHom (M.γ g)) ∈ decompositionSubgroup K V
    rw [t.pi1Res_apply]
    exact M.range_γ.le ⟨g, rfl⟩
  obtain ⟨u, hu, huι⟩ := M.exists_pointSection_lift hγi (t.toHom.comp γ) hf
    (fun g ↦ t.pi1Res_apply (M.γ g)) hR hZ fun σ hσ ↦ by
      have hσW : j σ ∈ decompositionSubgroup F (Z.comap e) := by
        refine MulAction.mem_stabilizer_iff.mpr ?_
        rw [← hcomap σ Z, MulAction.mem_stabilizer_iff.mp hσ]
      rw [← hj σ]
      exact (pointSection_eq_of_mem_decomposition hP hW' ht hσW).trans
        (congrArg t.toHom (M.res_restrict_eq j hj σ))
  exact ⟨M, R, u, v, t, hR, hu, hv, ⟨Z.comap e, hW', ht⟩, huι, hvf⟩

/-- **A coordinate equal to an algebraic point at every odd place** (draft §8, proof of
Lemma 8.2, `lem:graph`, second paragraph). The point descends to a rational place `P` of
`F/K`, and the local marks of `f` are diagonal for `P`. -/
theorem exists_hasSameLocalMark_of_isLocalMark [NumberField K] (hF : IsCurveFunctionField K F)
    {f : GK K F → Pi1 K F} {W : ValuationSubring (Ω F)} (hWK : ∀ c : Kbar K F, (c : Ω F) ∈ W)
    (hproper : ∃ a : F, algebraMap F (Ω F) a ∉ W)
    (hmark : ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
      IsLocalMark f W V) :
    ∃ P : Place K F, P.IsRational ∧ LiesOver K F W P ∧
      ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
        HasSameLocalMark f P V := by
  let C : Subfield (Ω F) := (Kbar K F).toSubfield ⊔ (algebraMap F (Ω F)).fieldRange
  have hCstab (τ : Gal(Ω F / F)) {y : Ω F} (hy : y ∈ C) : τ y ∈ C := by
    have hle : C ≤ C.comap τ.toRingHom := by
      refine sup_le ?_ ?_
      · intro z hz
        let c : Kbar K F := ⟨z, hz⟩
        change τ (c : Ω F) ∈ C
        rw [← res_apply_coe K F τ c]
        exact (le_sup_left : (Kbar K F).toSubfield ≤ C) (res K F τ c).2
      · rintro _ ⟨a, rfl⟩
        change τ (algebraMap F (Ω F) a) ∈ C
        rw [AlgEquiv.commutes]
        exact (le_sup_right : (algebraMap F (Ω F)).fieldRange ≤ C)
          (RingHom.mem_fieldRange.mpr ⟨a, rfl⟩)
    exact hle hy
  obtain ⟨P, hP, hWP⟩ := exists_rational_place_of_forall_decomposition_invariant hF W hWK
    hproper fun V hV g hg ↦ by
      obtain ⟨M, -, -, -, e, j, he, hj, R, -, Z, hR, -, -, hZ, hagree⟩ := hmark V hV
      have : CharZero M.k :=
        charZero_of_injective_algebraMap (algebraMap ℚ_[M.p] M.k).injective
      rw [← M.range_γ] at hg
      obtain ⟨x, rfl⟩ := hg
      obtain ⟨σ, hσ, hσx⟩ :=
        exists_mem_decompositionSubgroup_res_eq_of_charZero (K := M.k) (F := M.L) hR hZ x
      refine ⟨j σ, by rw [M.res_restrict_eq j hj, hσx], fun y hy ↦ ?_⟩
      have hσZ : σ • Z = Z := MulAction.mem_stabilizer_iff.mp hσ
      rw [← hagree _ (hCstab (j σ) hy), he, ← hagree y hy]
      simpa only [hσZ, AlgEquiv.smul_def] using
        smul_mem_pointwise_smul_iff (g := σ) (x := e y) (S := Z)
  refine ⟨P, hP, hWP, fun V hV ↦ ?_⟩
  obtain ⟨M, hγi, hγc, hι, e, j, he, hj, R, v, Z, hR, hv, hvf, hZ, hagree⟩ := hmark V hV
  exact hasSameLocalMark_of_mark_eq hP hWP M hγi hγc hι e j he hj hR hv hvf hZ
    fun a ↦ hagree _ ((le_sup_right : (algebraMap F (Ω F)).fieldRange ≤ C)
      (RingHom.mem_fieldRange.mpr ⟨a, rfl⟩))

/-- In the nondiagonal case every algebraic point differs from the mark at some odd place
(draft §8, `lem:graph`: "in the nondiagonal case the marks in any one coordinate are dense"). -/
theorem exists_not_isLocalMark_of_no_diagonal [NumberField K] (hF : IsCurveFunctionField K F)
    {f : GK K F → Pi1 K F}
    (hnd : ¬ ∃ P : Place K F, P.IsRational ∧
      ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
        ∃ γ : GK K F, HasSameLocalMark f P (γ • V))
    {W : ValuationSubring (Ω F)} (hWK : ∀ c : Kbar K F, (c : Ω F) ∈ W)
    (hproper : ∃ a : F, algebraMap F (Ω F) a ∉ W) :
    ∃ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) ∧
      ¬ IsLocalMark f W V := by
  by_contra! h
  obtain ⟨P, hP, -, hsame⟩ := exists_hasSameLocalMark_of_isLocalMark hF hWK hproper h
  exact hnd ⟨P, hP, fun V hV ↦ ⟨1, by rw [one_smul]; exact hsame V hV⟩⟩

section RationalDomain

open Filter IsDedekindDomain _root_.ValuationSubring IsLocalRing
open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar GQp integers mem_integers norm_gqp_apply)
open scoped _root_.NumberField Pointwise Topology

attribute [local instance] MarkedPlace.alg MarkedPlace.tower
attribute [local instance] LocalCurve.prime LocalCurve.fieldK LocalCurve.algebraK
  LocalCurve.finiteK LocalCurve.fieldL LocalCurve.algebraL

variable [NumberField K]
variable {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}

/-- Pull a rational local residue mark back along a comparison of algebraic closures.
Equivariance only requires a compatible automorphism at each element of the local
Galois group. The resulting domain is the full pullback of the prolongation. -/
theorem exists_maximal_markedPlace_of_pointwise_pullback
    {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    {R : Place k L} (hR : R.IsRational) {Z : ValuationSubring (Ω L)} (hZ : LiesOver k L Z R)
    (v : SAV.Place K) (e : Ω F →+* Ω L)
    (ψ : Kbar K F →+* Kbar k L) (hψ : ∀ x : Kbar K F, e x = (ψ x : Ω L))
    (b : Kbar k L →+* AlgebraicClosure v.Completion)
    (hb : ∀ x, b (ψ (φ x)) = (v.lift K).top x)
    (ρ : SAV.GK v.Completion → GK k L)
    (hρ : ∀ g x, b (ρ g x) = g (b x))
    (ha : ∀ g : SAV.GK v.Completion, ∃ (σ : Gal(Ω L / L)),
      σ ∈ decompositionSubgroup L Z ∧ ∃ τ : Gal(Ω F / F),
        (∀ x, e (τ x) = σ (e x)) ∧
        (τ : Pi1 K F) = f (φ.autCongr ((v.lift K).res g)) ∧ res k L σ = ρ g) :
    ∃ T : MarkedPlace φ f v, T.HasMaximalDomain ∧ T.W = Z.comap e := by
  obtain ⟨algZ, towerZ, r₀, c₀, hc₀, hr₀, hz₀, he₀⟩ :=
    PointKummer.exists_equivariant_residue_of_liesOver hR hZ
  let W := Z.comap e
  have hW (x : Kbar K F) : (x : Ω F) ∈ W := by
    change e x ∈ Z
    rw [hψ x, ← hc₀ (ψ x)]
    exact (c₀ (ψ x)).property
  have hbase (x : K) : algebraMap K (Ω F) x ∈ W := hW (algebraMap K (Kbar K F) x)
  let : Algebra K W := ((algebraMap K (Ω F)).codRestrict W.toSubring hbase).toAlgebra
  have : IsScalarTower K W (Ω F) := .of_algebraMap_eq fun _ ↦ rfl
  let c : Kbar K F →ₐ[K] W :=
    ⟨(Kbar K F).val.toRingHom.codRestrict W.toSubring hW, fun _ ↦ Subtype.ext rfl⟩
  let l : W →+* Z := (e.comp W.subtype).codRestrict Z.toSubring fun z ↦ z.property
  have hlc (x : Kbar K F) : l (c x) = c₀ (ψ x) :=
    Subtype.ext ((hψ x).trans (hc₀ (ψ x)).symm)
  have hrl (x : Kbar K F) : r₀ (l (c x)) = ψ x := by
    rw [hlc]
    exact DFunLike.congr_fun hr₀ (ψ x)
  let r : W →ₐ[K] AlgebraicClosure v.Completion :=
    ⟨b.comp (r₀.toRingHom.comp l), fun x ↦ by
      change b (r₀ (l (algebraMap K W x))) = algebraMap K (AlgebraicClosure v.Completion) x
      rw [← c.commutes, hrl, ← φ.commutes, hb, AlgHom.commutes]⟩
  let T : MarkedPlace φ f v :=
    { W := W
      r := r
      c := c
      coe_c := fun _ ↦ rfl
      on_constants := fun x ↦ (congrArg b (hrl (φ x))).trans (hb x)
      equivariant := fun g ↦ by
        obtain ⟨σ, hσ, τ, hτσ, hπ, hσr⟩ := ha g
        have hstabZ : σ • Z = Z := MulAction.mem_stabilizer_iff.mp hσ
        have hpres (x : Ω F) : τ x ∈ W ↔ x ∈ W := by
          change e (τ x) ∈ Z ↔ e x ∈ Z
          rw [hτσ]
          simpa only [hstabZ, AlgEquiv.smul_def] using
            (smul_mem_pointwise_smul_iff (g := σ) (x := e x) (S := Z))
        have hstab : τ ∈ decompositionSubgroup F W := by
          apply MulAction.mem_stabilizer_iff.mpr
          ext x
          rw [mem_pointwise_smul_iff_inv_smul_mem]
          change (τ⁻¹ : Gal(Ω F / F)) x ∈ W ↔ x ∈ W
          simpa only [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] using (hpres (τ⁻¹ x)).symm
        let τ' : decompositionSubgroup F W := ⟨τ, hstab⟩
        refine ⟨τ', hπ, fun z ↦ ?_⟩
        have hl : l (τ' • z) = (⟨σ, hσ⟩ : decompositionSubgroup L Z) • l z :=
          Subtype.ext (hτσ (z : Ω F))
        change b (r₀ (l (τ' • z))) = g (b (r₀ (l z)))
        rw [hl, he₀]
        change b (res k L σ (r₀ (l z))) = _
        rw [hσr, hρ] }
  refine ⟨T, fun z hz ↦ ?_, rfl⟩
  have hres : residue Z (l z) ≠ 0 := fun h ↦ hz (by
    change b (r₀ (l z)) = 0
    rw [hz₀ _ h, map_zero])
  have hu : IsUnit (l z) :=
    (inferInstance : IsLocalHom (residue Z)).map_nonunit _ (isUnit_iff_ne_zero.mpr hres)
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
  have heq : (y : Ω L) = (e (z : Ω F))⁻¹ :=
    eq_inv_of_mul_eq_one_right (congrArg Subtype.val hy)
  change e ((z : Ω F)⁻¹) ∈ Z
  rw [map_inv₀, ← heq]
  exact y.property

/-- The residue mark obtained from a local rational point retains the pullback of its
prolongation as its domain. Draft Proposition 9.1 (`prop:pairtest`). -/
theorem exists_maximal_markedPlace_of_pullback
    {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    {R : Place k L} (hR : R.IsRational) {Z : ValuationSubring (Ω L)} (hZ : LiesOver k L Z R)
    (v : SAV.Place K) (e : Ω F →+* Ω L) (j : Gal(Ω L / L) →* Gal(Ω F / F))
    (hj : ∀ σ x, e (j σ x) = σ (e x))
    (ψ : Kbar K F →+* Kbar k L) (hψ : ∀ x : Kbar K F, e x = (ψ x : Ω L))
    (b : Kbar k L →+* AlgebraicClosure v.Completion)
    (hb : ∀ x, b (ψ (φ x)) = (v.lift K).top x)
    (ρ : SAV.GK v.Completion → GK k L)
    (hρ : ∀ g x, b (ρ g x) = g (b x))
    (ha : ∀ g : SAV.GK v.Completion, ∃ σ ∈ decompositionSubgroup L Z,
      (j σ : Pi1 K F) = f (φ.autCongr ((v.lift K).res g)) ∧ res k L σ = ρ g) :
    ∃ T : MarkedPlace φ f v, T.HasMaximalDomain ∧ T.W = Z.comap e := by
  refine exists_maximal_markedPlace_of_pointwise_pullback hR hZ v e ψ hψ b hb ρ hρ ?_
  intro g
  obtain ⟨σ, hσ, hπ, hσr⟩ := ha g
  exact ⟨σ, hσ, j σ, hj σ, hπ, hσr⟩

private theorem norm_le_one_iff_of_maps_unit_ball {A B : Type*} [NormedField A] [NormedField B]
    (j : A →+* B) (c : A) (hc : 0 < ‖c‖) (hjc : ‖j c‖ < 1)
    (h : ∀ a : A, ‖a‖ ≤ 1 → ‖j a‖ ≤ 1) (a : A) : ‖j a‖ ≤ 1 ↔ ‖a‖ ≤ 1 := by
  exact PartI.norm_le_one_iff_of_maps_unitBall j c hc hjc h a

private theorem norm_map_le_one_of_continuous_compact {A B : Type*}
    [NormedField A] [ProperSpace A] [NormedField B]
    (j : A →+* B) (hj : Continuous j) (a : A) (ha : ‖a‖ ≤ 1) : ‖j a‖ ≤ 1 := by
  obtain ⟨r, hr⟩ := ((isCompact_closedBall (0 : A) 1).image hj).isBounded.subset_ball (0 : B)
  by_contra! h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt r h
  have hm : a ^ n ∈ Metric.closedBall (0 : A) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) ha
  have hi := hr ⟨a ^ n, hm, rfl⟩
  rw [Metric.mem_ball, dist_zero_right, map_pow, norm_pow] at hi
  exact (not_lt_of_ge hn.le) hi

/-- The graph coming from the local point at the canonical prolongation retains the
domain of that point, and the canonical prolongation lies over the specified place of `K`.
Used for draft Lemma 8.2 (`lem:graph`). -/
theorem exists_isLocalMark_of_rational_domains_at_canonical
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (hmarks : HasMarkedPlaces φ f)
    (W : ValuationSubring (Ω F)) (p : Nat.Primes) [Fact p.val.Prime]
    (t : Kbar K F →+* Qpbar p)
    (hdom : ∀ G ∈ PartI.markedResidueGraphs φ f p, ∀ x ∈ PartI.geomField K F,
      x ∈ W ↔ ∃ z, (x, z) ∈ G) :
    ∃ V₀ : ValuationSubring (Kbar K F),
      V₀.comap (algebraMap K (Kbar K F)) =
        ((integers (Qpbar p)).comap t).comap (algebraMap K (Kbar K F)) ∧
      IsLocalMark f W V₀ := by
  classical
  obtain ⟨w, hw, β₁, hβ₁, htK⟩ :=
    PartI.exists_compatibleLocalEmbedding (algebraMap K (Kbar K F)) p t
  let v := SAV.Place.finite w
  let Kv := v.Completion
  let Av := AlgebraicClosure Kv
  obtain ⟨ι, hι, hfin⟩ := PartI.exists_padic_of_norm_lt_one p.val w hw
  let : Algebra ℚ_[p.val] Kv := ι.toAlgebra
  have : FiniteDimensional ℚ_[p.val] Kv := hfin
  have : ContinuousSMul ℚ_[p.val] Kv := continuousSMul_of_algebraMap _ _ hι
  have : IsAlgClosure ℚ_[p.val] Av :=
    ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ_[p.val] Kv Av⟩
  let β : Qpbar p ≃ₐ[ℚ_[p.val]] Av := IsAlgClosure.equiv ℚ_[p.val] (Qpbar p) Av
  let top := (v.lift K).top
  let t₀ : Kbar K F →+* Qpbar p :=
    β.symm.toRingHom.comp (top.toRingHom.comp φ.symm.toRingHom)
  let V₀ := (integers (Qpbar p)).comap t₀
  let j₀ := β.symm.toAlgHom.comp (IsScalarTower.toAlgHom ℚ_[p.val] Kv Av)
  let j₁ := β₁.comp (algebraMap Kv Av)
  have hc : 0 < ‖(p.val : Kv)‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr p.property.ne_zero)
  have hpq : ‖(p.val : Qpbar p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p.val] (Qpbar p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have hj₀ (a : Kv) : ‖j₀ a‖ ≤ 1 ↔ ‖a‖ ≤ 1 :=
    norm_le_one_iff_of_maps_unit_ball j₀.toRingHom p.val hc (by rw [map_natCast]; exact hpq)
      (norm_map_le_one_of_continuous_compact j₀.toRingHom
        j₀.toLinearMap.continuous_of_finiteDimensional) a
  have hj₁le (a : w.adicCompletion K) (ha : ‖a‖ ≤ 1) : ‖j₁ a‖ ≤ 1 :=
    mem_integers.mp (hβ₁ a (Valued.toNormedField.norm_le_one_iff.mp ha))
  have hj₁ (a : Kv) : ‖j₁ a‖ ≤ 1 ↔ ‖a‖ ≤ 1 :=
    norm_le_one_iff_of_maps_unit_ball j₁ p.val hc (by rw [map_natCast]; exact hpq) hj₁le a
  have ht₀K (a : K) : t₀ (algebraMap K (Kbar K F) a) = j₀ (algebraMap K Kv a) := by
    change β.symm (top (φ.symm (algebraMap K (Kbar K F) a))) = _
    rw [φ.symm.commutes, (v.lift K).comm]
    rfl
  have hvcomap : V₀.comap (algebraMap K (Kbar K F)) =
      ((integers (Qpbar p)).comap t).comap (algebraMap K (Kbar K F)) := by
    ext a
    change ‖t₀ (algebraMap K (Kbar K F) a)‖ ≤ 1 ↔ ‖t (algebraMap K (Kbar K F) a)‖ ≤ 1
    rw [ht₀K, hj₀, htK a]
    exact (hj₁ (algebraMap K Kv a)).symm
  let g' (g : SAV.GK v.Completion) : GQp p.val :=
    AlgEquiv.autCongr β.symm (g.restrictScalars ℚ_[p.val])
  have hg' (g : SAV.GK v.Completion) (x : Kbar K F) :
      t₀ (φ.autCongr ((v.lift K).res g) x) = g' g (t₀ x) := by
    change β.symm (top (φ.symm (φ ((v.lift K).res g (φ.symm x))))) =
      β.symm (g (β (β.symm (top (φ.symm x)))))
    rw [φ.symm_apply_apply, β.apply_symm_apply]
    exact congrArg β.symm ((v.lift K).res_spec g _)
  have hD (g : SAV.GK v.Completion) :
      φ.autCongr ((v.lift K).res g) ∈ decompositionSubgroup K V₀ := by
    refine MulAction.mem_stabilizer_iff.mpr ?_
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    change ‖t₀ ((φ.autCongr ((v.lift K).res g))⁻¹ x)‖ ≤ 1 ↔ ‖t₀ x‖ ≤ 1
    rw [← map_inv, ← map_inv, hg', norm_gqp_apply]
  obtain ⟨k, hk, i, γ, hi, hγi, hγr, hγ⟩ := exists_decomposition_realization ⊤ V₀ p.val t₀ rfl
  rw [OpenSubgroup.toSubgroup_top, inf_top_eq] at hγr
  have : IsAlgClosure k (Qpbar p) := ⟨inferInstance, inferInstance⟩
  have hsurjF : Function.Surjective (pi1Res K F) := fun g ↦ by
    obtain ⟨σ, rfl⟩ := surjective_res_of_curve hF g
    exact ⟨(σ : Pi1 K F), rfl⟩
  have hH : (⊤ : OpenSubgroup (Pi1 K F)).toSubgroup.map (pi1Res K F) = ⊤ := by
    rw [OpenSubgroup.toSubgroup_top, Subgroup.map_top, MonoidHom.range_eq_top.mpr hsurjF]
  obtain ⟨M, hMγi, hMc, hMι, e, j, -, hj, hjι, hsurj, ψ, u, ρ, hψ, hu, hργ, huρ⟩ :=
    exists_local_cover_over_constants hF hg ⊤ hH _ p.val k (Qpbar p) i t₀ γ hi hγi hγr hγ
  let M' : LocalCurve (decompositionSubgroup K V₀) (pi1Res K F).ker :=
    { M with map_ker := by rw [M.map_ker, OpenSubgroup.toSubgroup_top, inf_top_eq] }
  have hMι' : (decompositionSubgroup K V₀).comap (pi1Res K F) ≤ M'.ι.toMonoidHom.range := by
    change _ ≤ M.ι.toMonoidHom.range
    rw [hMι, OpenSubgroup.toSubgroup_top, top_inf_eq]
  obtain ⟨R, r, hR, hr, hrf, -⟩ := hmarks V₀ M' hMc hsurj
  obtain ⟨Z, hZ, hZr⟩ := hr
  have : CharZero M'.k := charZero_of_injective_algebraMap (algebraMap ℚ_[M'.p] M'.k).injective
  have hs (g : SAV.GK v.Completion) :
      ∃ s : Gal(Qpbar p / k), γ s = φ.autCongr ((v.lift K).res g) := by
    rw [← hγr] at hD
    exact hD g
  choose s hs using hs
  have hsg (g : SAV.GK v.Completion) (y : Qpbar p) : s g y = g' g y := by
    have h1 : (g' g)⁻¹ * (s g).restrictScalars ℚ_[p.val] = 1 := by
      refine eq_one_of_fixes_padicEmbedding t₀ _ fun x ↦ ?_
      rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv]
      change (g' g).symm (s g (t₀ x)) = t₀ x
      rw [← hγ, hs, hg', AlgEquiv.symm_apply_apply]
    have h2 := congrArg (fun σ : GQp p.val ↦ σ y) (inv_mul_eq_one.mp h1)
    exact h2.symm
  let b : Kbar M'.k M'.L →+* AlgebraicClosure v.Completion := β.toRingHom.comp u
  have hb (x : AlgebraicClosure K) : b (ψ (φ x)) = top x := by
    change β (u (ψ (φ x))) = top x
    rw [hu]
    change β (β.symm (top (φ.symm (φ x)))) = top x
    rw [β.apply_symm_apply, φ.symm_apply_apply]
  have hρ (g : SAV.GK v.Completion) (x : Kbar M'.k M'.L) : b (ρ (s g) x) = g (b x) := by
    change β (u (ρ (s g) x)) = g (β (u x))
    rw [huρ, hsg]
    change β (β.symm (g (β (u x)))) = _
    rw [β.apply_symm_apply]
  have ha (g : SAV.GK v.Completion) : ∃ σ ∈ decompositionSubgroup M'.L Z,
      (j σ : Pi1 K F) = f (φ.autCongr ((v.lift K).res g)) ∧
      res M'.k M'.L σ = ρ (s g) := by
    obtain ⟨σ, hσ, hπ⟩ := hZr (ρ (s g))
    refine ⟨σ, hσ, ?_, r.isSection _ σ hπ⟩
    rw [hjι, hπ]
    change M'.ι (r.toHom (ρ (s g))) = _
    rw [hrf]
    exact congrArg f ((hργ (s g)).trans (hs g))
  obtain ⟨T, hT, hTZ⟩ := exists_maximal_markedPlace_of_pullback hR hZ v e j hj ψ hψ b hb
    (fun g ↦ ρ (s g)) hρ ha
  have hG : PartI.twistedMarkedGraph T 1 β₁ ∈ PartI.markedResidueGraphs φ f p :=
    ⟨w, T, 1, β₁, hT, hβ₁, rfl⟩
  refine ⟨V₀, hvcomap, M', hMγi, hMc, hMι', e, j, hj, hjι, R, r, Z,
    hR, ⟨Z, hZ, hZr⟩, hrf, hZ, fun x hx ↦ ?_⟩
  have h := (hdom _ hG x hx).trans (PartI.exists_mem_twistedMarkedGraph_iff T 1 β₁ x)
  have h' := h.trans (and_iff_right hx)
  change (x ∈ W ↔ x ∈ T.W) at h'
  rw [hTZ, ValuationSubring.mem_comap] at h'
  exact h'.symm



/-- Conjugacy to the rational point modulo the geometric commutator identifies the
mark at a fixed prolongation. Use the actual rational local point supplied by
`HasMarkedPlaces` and compare it with the base-changed rational point. -/
theorem isLocalMark_of_rational_conj_mod_commutator
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (hmarks : HasMarkedPlaces φ f)
    {W : ValuationSubring (Ω F)} {P : Place K F} (hP : P.IsRational)
    (hWP : LiesOver K F W P) {t : GaloisSection K F}
    (htW : ∀ g, ∃ τ ∈ decompositionSubgroup F W, (τ : Pi1 K F) = t.toHom g)
    {V : ValuationSubring (Kbar K F)} (hV : Odd (ringChar (ResidueField V)))
    {a : Pi1 K F} (ha : a ∈ (pi1Res K F).ker)
    (h : ∀ g ∈ decompositionSubgroup K V, a * t.toHom g * a⁻¹ * (f g)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure) :
    IsLocalMark f W V := by
  let H : OpenSubgroup (Pi1 K F) := ⊤
  have hsurjF : Function.Surjective (pi1Res K F) := fun g ↦ by
    obtain ⟨σ, rfl⟩ := surjective_res_of_curve hF g
    exact ⟨(σ : Pi1 K F), rfl⟩
  have hH : H.toSubgroup.map (pi1Res K F) = ⊤ := by
    change (⊤ : Subgroup (Pi1 K F)).map _ = _
    rw [Subgroup.map_top, MonoidHom.range_eq_top.mpr hsurjF]
  obtain ⟨M₀, hγi, hγ, hι₀, e, j, hbase, he, hj⟩ :=
    exists_local_cover_comparison hF hg H hH hV ⊤
  let M : LocalCurve (decompositionSubgroup K V) (pi1Res K F).ker :=
    { M₀ with
      range_γ := by rw [M₀.range_γ, OpenSubgroup.toSubgroup_top, inf_top_eq]
      map_ker := by rw [M₀.map_ker, show H.toSubgroup = ⊤ from rfl, inf_top_eq] }
  have hι : M.ι.toMonoidHom.range = (decompositionSubgroup K V).comap (pi1Res K F) := by
    change M₀.ι.toMonoidHom.range = _
    rw [hι₀, show H.toSubgroup = ⊤ from rfl, OpenSubgroup.toSubgroup_top, inf_top_eq, top_inf_eq]
  have : CharZero M.k := charZero_of_injective_algebraMap (algebraMap ℚ_[M.p] M.k).injective
  have hsurj : Function.Surjective (pi1Res M.k M.L) := fun g ↦ by
    obtain ⟨σ, rfl⟩ := surjective_res_of_curve M.curve g
    exact ⟨(σ : Pi1 M.k M.L), rfl⟩
  obtain ⟨S, v, hS, hv, hvf, -⟩ := hmarks V M hγ hsurj
  have hfix (σ : Gal(Ω M.L / M.L)) : ∃ τ : Gal(Ω F / F),
      (τ : Pi1 K F) ∈ H ∧ res K F τ = res K F (j σ) ∧ τ • W = W := by
    obtain ⟨τ, hτ, hr⟩ := exists_mem_decompositionSubgroup_res_eq hP hWP (res K F (j σ))
    exact ⟨τ, Subgroup.mem_top _, hr, MulAction.mem_stabilizer_iff.mp hτ⟩
  obtain ⟨R, Z, hR, hZR, hZW⟩ := exists_rational_place_of_invariant_prolongation
    hF H M e j he hbase (fun _ ↦ Subgroup.mem_top _) hP hWP hfix
  let g : GK M.k M.L →ₜ* Pi1 K F := t.toHom.comp ⟨M.γ, hγ⟩
  have hmem (x : GK M.k M.L) : g x ∈ M.ι.toMonoidHom.range := by
    rw [hι]
    change pi1Res K F (t.toHom (M.γ x)) ∈ decompositionSubgroup K V
    rw [t.pi1Res_apply]
    exact M.range_γ.le ⟨x, rfl⟩
  obtain ⟨u, hu, hut⟩ := M.exists_pointSection_lift hγi g hmem
    (fun x ↦ t.pi1Res_apply (M.γ x)) hR hZR fun σ hσ ↦ by
      have hcomap : (σ • Z).comap e = j σ • W := by
        rw [← hZW]
        ext x
        simp only [ValuationSubring.mem_comap, mem_pointwise_smul_iff_inv_smul_mem,
          AlgEquiv.smul_def, ← he, map_inv]
      have hσW : j σ ∈ decompositionSubgroup F W := by
        refine MulAction.mem_stabilizer_iff.mpr ?_
        rw [← hcomap, MulAction.mem_stabilizer_iff.mp hσ, hZW]
      rw [← hj σ]
      exact (pointSection_eq_of_mem_decomposition hP hWP htW hσW).trans
        (congrArg t.toHom (M.res_restrict_eq j hj σ))
  have hRS : R = S := M.eq_of_conj_mod_commutator hR hS hu hv ha fun x ↦ by
    rw [hut x, hvf x]
    exact h (M.γ x) (M.range_γ.le ⟨x, rfl⟩)
  subst S
  exact ⟨M, hγi, hγ, hι.ge, e, j, he, hj, R, v, Z, hR, hv, hvf, hZR,
    fun x _ ↦ by rw [← ValuationSubring.mem_comap, hZW]⟩

/-- Domain equality at the finite prime suffices at every prolongation above a place
of `K`. Identify one canonical prolongation with the rational point, then transport its
conjugator in the geometric abelianization. Draft Lemma 8.2 (`lem:graph`). -/
theorem isLocalMark_of_rational_domains_of_padicEmbedding
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (hmarks : HasMarkedPlaces φ f)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (W : ValuationSubring (Ω F)) (P : Place K F) (hP : P.IsRational) (hWP : LiesOver K F W P)
    (V : ValuationSubring (Kbar K F)) (p : Nat.Primes) [Fact p.val.Prime]
    (hV : Odd (ringChar (ResidueField V)))
    (t : Kbar K F →+* Qpbar p) (ht : V = (integers (Qpbar p)).comap t)
    (hdom : ∀ G ∈ PartI.markedResidueGraphs φ f p, ∀ x ∈ PartI.geomField K F,
      x ∈ W ↔ ∃ z, (x, z) ∈ G) : IsLocalMark f W V := by
  obtain ⟨V₀, hV₀, hmark⟩ :=
    exists_isLocalMark_of_rational_domains_at_canonical hF hg hmarks W p t hdom
  rw [← ht] at hV₀
  obtain ⟨γ, hγ⟩ := exists_smul_eq_of_eq_comap V₀ V hV₀
  obtain ⟨u, hu⟩ := exists_pointSection_of_liesOver hP hWP
  obtain ⟨M, hγi, hγc, hι, e, j, he, hj, R, v, Z, hR, hv, hvf, hZ, hagree⟩ := hmark
  have hs : HasSameLocalMark f P V₀ := hasSameLocalMark_of_mark_eq hP hWP M hγi hγc hι
    e j he hj hR hv hvf hZ fun a ↦
      hagree _ ((le_sup_right : (algebraMap F (Ω F)).fieldRange ≤ PartI.geomField K F)
        (RingHom.mem_fieldRange.mpr ⟨a, rfl⟩))
  obtain ⟨b, hb, hb'⟩ := hs.exists_conj hP ⟨W, hWP, hu⟩
  obtain ⟨a, ha, ha'⟩ := transport_conjugator f hres hab hb hb' γ
  rw [hγ] at ha'
  exact isLocalMark_of_rational_conj_mod_commutator hF hg hmarks hP hWP hu hV ha ha'

end RationalDomain

/-- **Simultaneous avoidance for integral Tate classes** (draft Lemma 8.1,
`lem:avoid`). Work over the common field of definition and take for `A` the product
of the targets. If the field is Galois over the rationals, local degree one gives
complete splitting. For Criterion 6.1 we only need one embedding at one such prime. -/
theorem exists_split_avoiding_tateTests [NumberField K] (ci : ClassicalInputs)
    (A : SAV.AbVar K) {ι : Type} [Finite ι] (C : ι → PartI.TateTest A)
    (P : Nat.Primes → Prop) (hP : ∀ᶠ p in cofinite, P p) :
    ∃ p : Nat.Primes, P p ∧ Odd p.val ∧ ∃ j : Kbar K K →+* Qpbar p,
      (∀ a : K, ∃ t : ℚ_[p.val], j (algebraMap K (Kbar K K) a) =
        algebraMap ℚ_[p.val] (Qpbar p) t) ∧
      ∀ i, ¬ (C i).LocalZero ((integers (Qpbar p)).comap j) := by
  obtain ⟨T, hfix, hc⟩ := exists_tateTest_coordinates ci A
  choose B hB using fun i ↦ hc (C i)
  obtain ⟨p, hp, ho, j, hj, h⟩ := PartI.AdicSystem.exists_avoiding_localZeros B P hP hfix
  exact ⟨p, hp, ho, j, hj, fun i hzero ↦ h i (hB i _ hzero)⟩

section MarkedExtensions

open scoped Pointwise
attribute [local instance] PartI.MarkedConstantExtension.field PartI.MarkedConstantExtension.algebra

section
variable {L E : Type} [Field L] [Field E] [Algebra L E]

/-- At a rational place the conjugating automorphism between two prolongations
can be chosen to act trivially on the algebraic constants. -/
theorem exists_smul_eq_of_rational_liesOver [CharZero L] {P : Place L E}
    (hP : P.IsRational) {W W' : ValuationSubring (Ω E)}
    (hW : LiesOver L E W P) (hW' : LiesOver L E W' P) :
    ∃ σ : Gal(Ω E / E), σ • W = W' ∧ res L E σ = 1 := by
  obtain ⟨ρ, hρ⟩ := exists_smul_eq_of_liesOver_of_charZero hW hW'
  obtain ⟨τ, hτ, hτres⟩ :=
    exists_mem_decompositionSubgroup_res_eq_of_charZero hP hW (res L E ρ)⁻¹
  refine ⟨ρ * τ, ?_, ?_⟩
  · rw [mul_smul, MulAction.mem_stabilizer_iff.mp hτ, hρ]
  · rw [map_mul, hτres, mul_inv_cancel]

namespace PartI

/-- An automorphism over the function field that fixes the algebraic constants
fixes their compositum. -/
theorem fixes_geomField_of_res_eq_one {σ : Gal(Ω E / E)} (hσ : res L E σ = 1) :
    ∀ x ∈ geomField L E, σ x = x := by
  have hle : geomField L E ≤ σ.toRingHom.eqLocusField (RingHom.id (Ω E)) := by
    refine sup_le ?_ ?_
    · intro x hx
      let c : Kbar L E := ⟨x, hx⟩
      change σ (c : Ω E) = c
      rw [← res_apply_coe L E σ c, hσ]
      rfl
    · rintro _ ⟨a, rfl⟩
      exact σ.commutes a
  exact fun _ hx ↦ hle hx

/-- Two prolongations of one rational place have the same domain on the
geometric function field, as needed in draft §8, Lemma 8.2 (`lem:graph`). -/
theorem mem_iff_mem_of_rational_liesOver [CharZero L] {P : Place L E}
    (hP : P.IsRational) {W W' : ValuationSubring (Ω E)}
    (hW : LiesOver L E W P) (hW' : LiesOver L E W' P) :
    ∀ x ∈ geomField L E, x ∈ W ↔ x ∈ W' := by
  obtain ⟨σ, hσW, hσ⟩ := exists_smul_eq_of_rational_liesOver hP hW' hW
  have hσinv : res L E σ⁻¹ = 1 := by rw [map_inv, hσ, inv_one]
  intro x hx
  rw [← hσW, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def,
    fixes_geomField_of_res_eq_one hσinv x hx]

end PartI
end

namespace PartI

section
variable {K F L : Type} [Field K] [CharZero K] [Field F] [Algebra K F] [Field L] [CharZero L]

/-- Restrict the given continuous abelian section representative to the
marked factor over the coefficient field. Draft §8, `lem:graph`. -/
theorem exists_marked_section_extension (hF : IsCurveFunctionField K F)
    (jK : K →+* L) (i : L →+* Kbar K F)
    (hi : ∀ a : K, i (jK a) = algebraMap K (Kbar K F) a)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure) :
    ∃ B : MarkedConstantExtension i, ∃ fL : GK L B.fieldType → Pi1 L B.fieldType,
      Continuous fL ∧ (∀ g, pi1Res L B.fieldType (fL g) = g) ∧
        (∀ g h, fL (g * h) * (fL g * fL h)⁻¹ ∈
          (⁅(pi1Res L B.fieldType).ker, (pi1Res L B.fieldType).ker⁆ :
            Subgroup (Pi1 L B.fieldType)).topologicalClosure) ∧
        ∀ g, B.ι (fL g) = f (B.γ g) := by
  obtain ⟨B⟩ := exists_markedConstantExtension hF jK i hi
  exact ⟨B, exists_abelian_section_lift B.γ B.γ_injective B.γ_continuous B.ι B.ι_injective
    B.ι_commutes B.ι_geometric B.ι_range f hcont hres hab⟩

end

section
variable {K F L : Type} [Field K] [Field F] [Algebra K F] [Field L]

/-- For the rational point in draft §8, `lem:graph`, one checks its geometric
domain by checking that the pulled back valuation lies over the same rational
place of the coefficient-extended function field. -/
theorem MarkedConstantExtension.mem_domain_iff [CharZero L] {j : L →+* Kbar K F}
    (B : MarkedConstantExtension j) (W W' : ValuationSubring (Ω F))
    {P : Place L B.fieldType} (hP : P.IsRational)
    (hW : LiesOver L B.fieldType (W.comap B.e.symm.toRingHom) P) :
    (∀ x ∈ geomField K F, x ∈ W ↔ x ∈ W') ↔
      LiesOver L B.fieldType (W'.comap B.e.symm.toRingHom) P := by
  constructor
  · intro h a
    have hm : B.e.symm (algebraMap B.fieldType (Ω B.fieldType) a) ∈ geomField K F := by
      rw [← B.geomField_map_symm]
      have hbase : (algebraMap B.fieldType (Ω B.fieldType)).fieldRange ≤
          geomField L B.fieldType := le_sup_right
      exact ⟨_, hbase ⟨a, rfl⟩, rfl⟩
    exact (h _ hm).symm.trans (hW a)
  · intro h x hx
    rw [← B.geomField_map_symm] at hx
    obtain ⟨y, hy, rfl⟩ := Subfield.mem_map.mp hx
    exact mem_iff_mem_of_rational_liesOver hP hW h y hy

/-- Restrict an ambient valuation to a curve field and identify the normalized
place. If every residue is represented by a scalar, the place is rational. -/
theorem exists_rational_place_of_residue {k E N : Type} [Field k] [CharZero k]
    [Field E] [Field N] [Algebra k E] (hE : IsCurveFunctionField k E)
    (e : E →+* N) (W : ValuationSubring N) (hk : ∀ a : k, e (algebraMap k E a) ∈ W)
    (hn : ∃ a : E, e a ∉ W)
    (hres : ∀ x : E, e x ∈ W → ∃ a : k, W.valuation (e x - e (algebraMap k E a)) < 1) :
    ∃ P : Place k E, P.IsRational ∧
      (∀ x, e x ∈ W ↔ x ∈ P.valuationSubring) ∧
      (∀ x, W.valuation (e x) < 1 ↔ x ∈ P.maxSubmodule) := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let : WeilCurves.FunctionField.IsFunctionField k E := hE.isFunctionField
  let Q : WeilCurves.FunctionField.Place k E :=
    ⟨W.comap e, fun h ↦ by
      obtain ⟨a, ha⟩ := hn
      exact ha (show a ∈ W.comap e from h ▸ trivial), hk⟩
  let P := Place.ofWC Q
  have hP (x : E) : e x ∈ W ↔ x ∈ P.valuationSubring := Q.mem_iff_ord_nonneg
  have hlt (x : E) : W.valuation (e x) < 1 ↔ x ∈ P.maxSubmodule := by
    by_cases h0 : x = 0
    · simp [h0]
    have hv (y : E) : W.valuation (e y) ≤ 1 ↔ y ∈ P.valuationSubring :=
      (W.valuation_le_one_iff _).trans (hP y)
    have hpos : 0 < W.valuation (e x) := zero_lt_iff.mpr (by simp [h0])
    have hh := hv x⁻¹
    rw [map_inv₀, map_inv₀, inv_le_one₀ hpos, P.mem_valuationSubring_iff,
      P.ord_inv h0, or_iff_right (inv_ne_zero h0), neg_nonneg] at hh
    rw [← not_le, hh]
    change ¬ P.ord x ≤ 0 ↔ (x = 0 ∨ 0 < P.ord x)
    simp [h0]
  refine ⟨P, Place.isRational_of_forall_exists_sub_mem ?_, hP, hlt⟩
  intro x hx
  obtain ⟨a, ha⟩ := hres x ((hP x).mpr hx)
  refine ⟨a, (hlt _).mp ?_⟩
  simpa only [map_sub] using ha

/-- A point defined over the coefficients restricts to a rational place on
the chosen constant extension in draft §8, `lem:graph`. -/
theorem MarkedConstantExtension.exists_rational_place [CharZero L]
    {j : L →+* Kbar K F} (B : MarkedConstantExtension j)
    (W : ValuationSubring (Ω F)) (hW : PointDefinedOver W j) :
    ∃ P : Place L B.fieldType, P.IsRational ∧
      LiesOver L B.fieldType (W.comap B.e.symm.toRingHom) P := by
  let m := B.e.symm.toRingHom.comp (algebraMap B.fieldType (Ω B.fieldType))
  have hm : m.fieldRange =
      ((Kbar K F).val.toRingHom.comp j).fieldRange ⊔ (algebraMap F (Ω F)).fieldRange := by
    simpa only [m, RingHom.map_fieldRange] using B.base_range
  have hc (a : L) : m (algebraMap L B.fieldType a) = (j a : Ω F) := by
    apply B.e.injective
    change B.e (B.e.symm (algebraMap B.fieldType (Ω B.fieldType)
      (algebraMap L B.fieldType a))) = B.e (j a)
    rw [B.e.apply_symm_apply, B.e_constants, B.w_base]
    exact ((IsScalarTower.algebraMap_apply L B.fieldType (Ω B.fieldType) a).symm).trans
      (IsScalarTower.algebraMap_apply L (Kbar L B.fieldType) (Ω B.fieldType) a)
  obtain ⟨hK, hn, hres⟩ := hW
  have hk (a : L) : m (algebraMap L B.fieldType a) ∈ W := by
    rw [hc]
    exact hK (j a)
  have hnon : ∃ a : B.fieldType, m a ∉ W := by
    obtain ⟨x, hx⟩ := hn
    have hm' : algebraMap F (Ω F) x ∈ m.fieldRange := hm ▸ le_sup_right
      (α := Subfield (Ω F)) ⟨x, rfl⟩
    obtain ⟨a, ha⟩ := hm'
    exact ⟨a, ha ▸ hx⟩
  have hrs (x : B.fieldType) (hx : m x ∈ W) :
      ∃ a : L, W.valuation (m x - m (algebraMap L B.fieldType a)) < 1 := by
    have hx' : m x ∈ ((Kbar K F).val.toRingHom.comp j).fieldRange ⊔
        (algebraMap F (Ω F)).fieldRange := hm ▸ ⟨x, rfl⟩
    obtain ⟨d, hd⟩ := hres (m x) hx' hx
    obtain ⟨a, ha⟩ := d.property
    change (j a : Ω F) = (d : Ω F) at ha
    exact ⟨a, by rwa [hc, ha]⟩
  obtain ⟨P, hP, hval, _⟩ := exists_rational_place_of_residue B.curve m W hk hnon hrs
  exact ⟨P, hP, fun x ↦ (hval x).trans P.mem_valuationSubring_iff⟩

/-- The rational place construction also applies to the conjugate coefficient
embedding at a point defined over the original common Galois field. -/
theorem MarkedConstantExtension.exists_rational_place_twist [NumberField K] [NumberField L]
    [IsGalois ℚ L] (i : L →+* Kbar K F) (τ : RingAut (Kbar K F))
    (B : MarkedConstantExtension (τ.symm.toRingHom.comp i))
    (W : ValuationSubring (Ω F)) (hW : PointDefinedOver W i) :
    ∃ P : Place L B.fieldType, P.IsRational ∧
      LiesOver L B.fieldType (W.comap B.e.symm.toRingHom) P :=
  B.exists_rational_place W (pointDefinedOver_twist i τ W hW)

end

section
open Filter IsDedekindDomain _root_.ValuationSubring IsLocalRing
open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar GQp integers norm_gqp_apply)
open scoped _root_.NumberField Pointwise Topology

attribute [local instance] MarkedPlace.alg MarkedPlace.tower
attribute [local instance] LocalCurve.prime LocalCurve.fieldK LocalCurve.algebraK
  LocalCurve.finiteK LocalCurve.fieldL LocalCurve.algebraL
attribute [local instance] MarkedConstantExtension.field MarkedConstantExtension.algebra

variable {K F L : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
  [Field L] [NumberField L]

set_option maxHeartbeats 400000 in
/-- Each finite place of the coefficient field has a residue mark for the lifted
section representative, with the specified identification of its algebraic constants.
The domain is the full valuation ring pulled back from the local point.
This is the local comparison for the constant extension in draft §8, `lem:graph`. -/
theorem MarkedConstantExtension.exists_maximal_markedPlace
    {i : L →+* Kbar K F} (B : MarkedConstantExtension i)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    (hmarks : HasMarkedPlaces φ f) (fL : GK L B.fieldType → Pi1 L B.fieldType)
    (hfL : ∀ g, B.ι (fL g) = f (B.γ g))
    (φL : AlgebraicClosure L ≃ₐ[L] Kbar L B.fieldType) (w : HeightOneSpectrum (𝓞 L)) :
    ∃ T : MarkedPlace φL fL (SAV.Place.finite w), T.HasMaximalDomain := by
  classical
  let v := SAV.Place.finite w
  obtain ⟨p, _, ι, -, halg⟩ := exists_padic_completion w
  let Kv := v.Completion
  let Av := AlgebraicClosure Kv
  let : Algebra ℚ_[p] Kv := ι.toAlgebra
  have : Algebra.IsAlgebraic ℚ_[p] Kv := halg
  have : IsAlgClosure ℚ_[p] Av := ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ_[p] Kv Av⟩
  let β : Qpbar p ≃ₐ[ℚ_[p]] Av := IsAlgClosure.equiv ℚ_[p] (Qpbar p) Av
  let top := (v.lift L).top
  let t : Kbar K F →+* Qpbar p :=
    β.symm.toRingHom.comp (top.toRingHom.comp (φL.symm.toRingHom.comp B.w.toRingHom))
  let V := (integers (Qpbar p)).comap t
  let gL (g : SAV.GK v.Completion) : GK L B.fieldType :=
    φL.autCongr ((v.lift L).res g)
  let g' (g : SAV.GK v.Completion) : GQp p :=
    AlgEquiv.autCongr β.symm (g.restrictScalars ℚ_[p])
  have hg' (g : SAV.GK v.Completion) (x : Kbar K F) :
      t (B.γ (gL g) x) = g' g (t x) := by
    change β.symm (top (φL.symm (B.w (B.γ (gL g) x)))) =
      β.symm (g (β (β.symm (top (φL.symm (B.w x))))))
    rw [B.γ_apply, β.apply_symm_apply]
    change β.symm (top (φL.symm (φL ((v.lift L).res g (φL.symm (B.w x)))))) = _
    rw [φL.symm_apply_apply]
    exact congrArg β.symm ((v.lift L).res_spec g _)
  have hD (g : SAV.GK v.Completion) : B.γ (gL g) ∈ decompositionSubgroup K V := by
    refine MulAction.mem_stabilizer_iff.mpr ?_
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    change ‖t ((B.γ (φL.autCongr ((v.lift L).res g)))⁻¹ x)‖ ≤ 1 ↔ ‖t x‖ ≤ 1
    rw [← map_inv, ← map_inv, ← map_inv, hg', norm_gqp_apply]
  obtain ⟨k, hk, jK, γ, hi, hγi, hγr, hγ⟩ := exists_decomposition_realization ⊤ V p t rfl
  rw [OpenSubgroup.toSubgroup_top, inf_top_eq] at hγr
  have : IsAlgClosure k (Qpbar p) := ⟨inferInstance, inferInstance⟩
  have hsurjF : Function.Surjective (pi1Res K F) := fun g ↦ by
    obtain ⟨σ, rfl⟩ := surjective_res_of_curve hF g
    exact ⟨(σ : Pi1 K F), rfl⟩
  have hH : (⊤ : OpenSubgroup (Pi1 K F)).toSubgroup.map (pi1Res K F) = ⊤ := by
    rw [OpenSubgroup.toSubgroup_top, Subgroup.map_top, MonoidHom.range_eq_top.mpr hsurjF]
  obtain ⟨M, -, hMc, -, eK, jKgal, -, hjK, hιjK, hsurj, ψ, u, ρ, hψ, hu, hργ, huρ⟩ :=
    exists_local_cover_over_constants hF hg ⊤ hH _ p k (Qpbar p) jK t γ hi hγi hγr hγ
  let M' : LocalCurve (decompositionSubgroup K V) (pi1Res K F).ker :=
    { M with map_ker := by rw [M.map_ker, OpenSubgroup.toSubgroup_top, inf_top_eq] }
  obtain ⟨R, r, hR, hr, hrf, -⟩ := hmarks V M' hMc hsurj
  obtain ⟨Z, hZ, hdecomp⟩ := hr
  have : CharZero M'.k := charZero_of_injective_algebraMap (algebraMap ℚ_[M'.p] M'.k).injective
  have hs (g : SAV.GK v.Completion) : ∃ s : Gal(Qpbar p / k), γ s = B.γ (gL g) := by
    rw [← hγr] at hD
    exact hD g
  choose s hs using hs
  have hsg (g : SAV.GK v.Completion) (y : Qpbar p) : s g y = g' g y := by
    have h1 : (g' g)⁻¹ * (s g).restrictScalars ℚ_[p] = 1 := by
      refine eq_one_of_fixes_padicEmbedding t _ fun x ↦ ?_
      rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv]
      change (g' g).symm (s g (t x)) = t x
      rw [← hγ, hs, hg', AlgEquiv.symm_apply_apply]
    have h2 := congrArg (fun σ : GQp p ↦ σ y) (inv_mul_eq_one.mp h1)
    exact h2.symm
  let eL := eK.comp B.e.symm.toRingHom
  let ψL := ψ.comp B.w.symm.toRingHom
  let b : Kbar M'.k M'.L →+* AlgebraicClosure v.Completion := β.toRingHom.comp u
  have heψ (a : Kbar L B.fieldType) : eL a = (ψL a : Ω M'.L) := by
    have h : B.e.symm (a : Ω B.fieldType) = (B.w.symm a : Ω F) :=
      B.e.injective (by rw [B.e.apply_symm_apply, B.e_constants, B.w.apply_symm_apply])
    change eK (B.e.symm (a : Ω B.fieldType)) = (ψ (B.w.symm a) : Ω M'.L)
    rw [h, hψ]
  have hb (a : AlgebraicClosure L) : b (ψL (φL a)) = top a := by
    change β (u (ψ (B.w.symm (φL a)))) = top a
    rw [hu]
    change β (β.symm (top (φL.symm (B.w (B.w.symm (φL a)))))) = _
    rw [β.apply_symm_apply, B.w.apply_symm_apply, φL.symm_apply_apply]
  have hρb (g : SAV.GK v.Completion) (x : Kbar M'.k M'.L) :
      b (ρ (s g) x) = g (b x) := by
    change β (u (ρ (s g) x)) = g (β (u x))
    rw [huρ, hsg]
    change β (β.symm (g (β (u x)))) = _
    rw [β.apply_symm_apply]
  have ha (g : SAV.GK v.Completion) :
      ∃ (σ : Gal(Ω M'.L / M'.L)), σ ∈ decompositionSubgroup M'.L Z ∧
        ∃ τ : Gal(Ω B.fieldType / B.fieldType),
          (∀ x, eL (τ x) = σ (eL x)) ∧ (τ : Pi1 L B.fieldType) = fL (gL g) ∧
            res M'.k M'.L σ = ρ (s g) := by
    obtain ⟨σ, hσ, hσπ⟩ := hdecomp (ρ (s g))
    have hπ : (jKgal σ : Pi1 K F) = f (B.γ (gL g)) := by
      rw [hιjK, hσπ]
      change M'.ι (r.toHom (ρ (s g))) = _
      rw [hrf]
      exact congrArg f ((hργ (s g)).trans (hs g))
    have hconst : res K F (jKgal σ) = B.γ (gL g) := by
      change pi1Res K F (jKgal σ : Pi1 K F) = _
      rw [hιjK, hσπ]
      change pi1Res K F (M'.ι (r.toHom (ρ (s g)))) = _
      rw [M'.commutes, r.pi1Res_apply]
      exact (hργ (s g)).trans (hs g)
    have hjm : jKgal σ ∈ B.j.range := by
      rw [B.j_range]
      exact ⟨gL g, hconst.symm⟩
    obtain ⟨τ, hτ⟩ := hjm
    have hτπ : (τ : Pi1 L B.fieldType) = fL (gL g) := by
      apply B.ι_injective
      rw [← B.ι_apply, hτ, hfL, hπ]
    refine ⟨σ, hσ, τ, fun x ↦ ?_, hτπ, ?_⟩
    · have hτx : B.e.symm (τ x) = jKgal σ (B.e.symm x) := B.e.injective (by
        rw [← hτ, B.j_apply, B.e.apply_symm_apply, B.e.apply_symm_apply])
      change eK (B.e.symm (τ x)) = σ (eK (B.e.symm x))
      rw [hτx, hjK]
    · exact r.isSection _ σ hσπ
  obtain ⟨T, hT, -⟩ := exists_maximal_markedPlace_of_pointwise_pullback (φ := φL) (f := fL)
    hR hZ v eL ψL heψ b hb (fun g ↦ ρ (s g)) hρb ha
  exact ⟨T, hT⟩

end

open IsDedekindDomain
open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar)
open scoped _root_.NumberField

namespace MarkedMap
attribute [local instance] MarkedMap.field MarkedMap.alg MarkedPlace.alg MarkedPlace.tower

variable {L : Type} [Field L] [NumberField L] {A : SAV.AbVar L} (B : MarkedMap A)

/-- The constant map with value the identity of the target, on the same marked factor and
with the same section. It is the second side of a point condition in draft §8 (proof of
Lemma 8.2, `lem:graph`). -/
noncomputable abbrev withZero : MarkedMap A where
  F := B.F
  field := B.field
  alg := B.alg
  φ := B.φ
  f := B.f
  cont := B.cont
  res := B.res
  ab := B.ab
  a := 0

omit [NumberField L] in
/-- The constant map has generic value zero. -/
theorem withZero_generic : B.withZero.generic = 0 :=
  map_zero (A.map (IsScalarTower.toAlgHom L B.F (Ω B.F)))

/-- The constant map takes the value zero at every mark of its factor. -/
theorem withZero_hasValue {w : HeightOneSpectrum (𝓞 L)}
    (Z : MarkedPlace B.φ B.f (SAV.Place.finite w)) : B.withZero.HasValue w 0 := by
  refine ⟨Z, ?_⟩
  rw [withZero_generic, map_zero, map_zero]

/-- Wherever a marked map has a local value, the constant map zero on the same marks has
the value zero (draft §8, `lem:graph`). -/
theorem HasValue.withZero {M : MarkedMap A} {w : HeightOneSpectrum (𝓞 L)}
    {x : A.Point (SAV.Place.finite w).Completion} (h : M.HasValue w x) :
    M.withZero.HasValue w 0 := by
  obtain ⟨Z, -⟩ := h
  exact M.withZero_hasValue Z

/-- Specializing a map defined on the marked factor gives a rational local
value. Its vanishing can be checked in the algebraic closure. -/
theorem exists_value_iff_reduce_zero {w : HeightOneSpectrum (𝓞 L)}
    (Z : MarkedPlace B.φ B.f (SAV.Place.finite w)) :
    ∃ x, B.HasValue w x ∧ (x = 0 ↔ PointKummer.reduce A Z.r B.generic = 0) := by
  let v := SAV.Place.finite w
  have h : ∃ y : A.Point v.Completion,
      PointKummer.reduce A Z.r B.generic = A.toGeom v.Completion y := by
    refine PointKummer.exists_reduce_eq_toGeom A v Z.r B.generic fun g ↦ ?_
    obtain ⟨τ, -, hτ⟩ := Z.equivariant g
    refine ⟨τ, ?_, hτ⟩
    unfold generic
    rw [← A.map_comp]
    have eq : (τ.val.toAlgHom.restrictScalars L).comp
        (IsScalarTower.toAlgHom L B.F (Ω B.F)) =
        IsScalarTower.toAlgHom L B.F (Ω B.F) := by
      ext a
      exact τ.val.commutes a
    rw [eq]
  obtain ⟨x, hx⟩ := h
  refine ⟨x, ⟨Z, hx⟩, ?_⟩
  rw [hx]
  exact ⟨fun h ↦ h ▸ map_zero _, fun h ↦
    A.map_injective (IsScalarTower.toAlgHom L v.Completion (AlgebraicClosure v.Completion))
      (h.trans (map_zero (A.toGeom v.Completion)).symm)⟩

end MarkedMap


end PartI

end MarkedExtensions

namespace PartI

open TopologicalSpace

/-- A pointed level as used in (6.1), with its Abel value and local specializations.
After the descent of Lemma 8.2 the level is pulled back to the original field. -/
structure MarkedLevel [NumberField K] (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F)
    (f : GK K F → Pi1 K F) where
  /-- Arithmetic subgroup of the cover. -/
  U : OpenSubgroup (Pi1 K F)
  /-- The cover is pointed by the given section. -/
  pointed : ∀ g, f g ∈ U
  /-- Geometric normality. -/
  normal : (U.toSubgroup ⊓ (pi1Res K F).ker).Normal
  /-- The geometric cover is abelian. -/
  abelian : (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure ≤
    U.toSubgroup
  /-- Target of the Abel map. -/
  J : SAV.AbVar K
  /-- Generic value of the map on the cover. -/
  a : J.Point (Ω F)
  /-- The generic value is defined over the function field of the cover. -/
  fixed : ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ U → J.map (σ.toAlgHom.restrictScalars K) a = a
  /-- Values at the local lifts of the marks. -/
  y : ∀ w : HeightOneSpectrum (𝓞 K), J.Point (SAV.Place.finite w).Completion
  /-- The local values come from the same generic point. -/
  specializes : ∀ w, let v := SAV.Place.finite w
    ∃ Z : MarkedPlace φ f v, PointKummer.reduce J Z.r a = J.toGeom v.Completion (y w)

/-- Base tuples at odd split primes passing the simultaneous test at level `n`.
The set `T p` records the tuples over all split embeddings at `p`. -/
def testedTuples [NumberField K] {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}
    {f : GK K F → Pi1 K F} {X : Type}
    (T : Nat.Primes → Set X) (C : ℕ → MarkedLevel φ f) (n : ℕ) : Set X :=
  {x | ∃ p : Nat.Primes, Odd p.val ∧ JointLogTest (C n).J (C n).y p.val ∧ x ∈ T p}

/-- On each finite list of exceptional loci from Theorem 7.5, realize the
point or graph containing each locus by a pair of marked maps over a common
field. At each split place the same base tuple works for the whole list.
The unequal values witness that none of the chosen conditions holds
identically on the permitted marks (Lemma 8.2). -/
def RealizesExceptions {X : Type} (T : Nat.Primes → Set X) (Exc : Set (Set X)) : Prop :=
  ∀ C : Finset (Set X), (↑C ⊆ Exc) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L)
      (A : SAV.AbVar L) (B D : C → MarkedMap A),
      (∀ i, ∃ w x y, (B i).HasValue w x ∧ (D i).HasValue w y ∧ x ≠ y) ∧
      ∀ᶠ p : Nat.Primes in cofinite, Odd p.val →
        ∀ w : HeightOneSpectrum (𝓞 L), ‖(p.val : (SAV.Place.finite w).Completion)‖ < 1 →
          Nonempty ((SAV.Place.finite w).Completion ≃+* ℚ_[p.val]) →
            ∃ x ∈ T p, ∀ i : C, x ∈ i.val → ∃ z, (B i).HasValue w z ∧ (D i).HasValue w z

section

variable [NumberField K] (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (f : GK K F → Pi1 K F)

/-- An odd place witnessing failure of the point condition, or an odd
prime where the graph fails to permute the family of marked values. -/
def MarkCondition.Separated : MarkCondition K F → Prop
  | .point _ W => (∀ c : Kbar K F, (c : Ω F) ∈ W) ∧ (∃ a : F, algebraMap F (Ω F) a ∉ W) ∧
      ∃ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) ∧
        ¬ IsLocalMark f W V
  | .graph _ σ => (∀ x, x ∈ geomField K F ↔ σ x ∈ geomField K F) ∧
      ∃ (p : Nat.Primes) (_ : Odd p.val) (G : Set (Ω F × Qpbar p)),
        ¬ (G ∈ markedResidueGraphs φ f p ↔ (Prod.map σ id) ⁻¹' G ∈ markedResidueGraphs φ f p)

/-- After passing to the fixed field, no graph between distinct coordinates
can preserve the marks everywhere (draft Lemma 8.2, `lem:graph`). -/
theorem MarkCondition.separated_of_allowed
    (hne : ∀ W : ValuationSubring (Ω F), (∀ c : Kbar K F, (c : Ω F) ∈ W) →
      (∃ a : F, algebraMap F (Ω F) a ∉ W) →
        ∃ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) ∧
          ¬ IsLocalMark f W V)
    (D : MarkCondition K F) (hD : D.Allowed (fixedConstantsField K (markGraphSubgroup φ f))) :
    D.Separated φ f := by
  cases D with
  | point τ W => exact ⟨hD.1, hD.2, hne W hD.1 hD.2⟩
  | graph τ σ =>
    obtain ⟨hC, a, ha, hmove⟩ := hD
    refine ⟨hC, ?_⟩
    by_contra hf
    apply hmove
    refine (mem_fixedConstantsField_iff K _ a).mp ha σ ⟨hC, ?_⟩
    intro p hp ho G
    exact of_not_not fun h ↦ hf ⟨⟨p, hp.out⟩, ho, G, h⟩

end

section

variable [NumberField K]

/-- Exceptional loci in the product of the conjugate curves at the fixed
field of the marked subgroup. For each odd split embedding one tuple
works for all the loci (draft Theorem 7.5 and Lemma 8.2). -/
def HasExceptionalConditions (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F)
    (f : GK K F → Pi1 K F) {X : Type} (T : Nat.Primes → Set X) (Exc : Set (Set X)) : Prop :=
  ∃ D : Exc → MarkCondition K F,
    (∀ i, (D i).Allowed (fixedConstantsField K (markGraphSubgroup φ f))) ∧
    ∀ᶠ p : Nat.Primes in cofinite, Odd p.val → ∀ e : Kbar K F →+* Qpbar p,
      SplitsConjugates p e → ∀ t : MarkedTuple φ f p e,
        ∃ x ∈ T p, ∀ i : Exc, x ∈ i.val → t.Satisfies (D i)

section

variable (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (f : GK K F → Pi1 K F)

/-- An unequal pair for a graph can always be witnessed over one embedding
of the algebraic constants, in either direction of the failed comparison. -/
theorem exists_graph_comparison_of_separated
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (hmarks : HasMarkedPlaces φ f)
    (τ : RingAut (Kbar K F)) (σ : RingAut (Ω F))
    (hD : (MarkCondition.graph τ σ).Separated φ f) :
    ∃ (p : Nat.Primes) (_ : Odd p.val) (e : Kbar K F →+* Qpbar p),
      (MarkCondition.graph τ σ).Comparison φ f p e False := by
  obtain ⟨_, p, hp, G, hG⟩ := hD
  have hmax (v : HeightOneSpectrum (𝓞 K)) :
      ∃ Z : MarkedPlace φ f (SAV.Place.finite v), Z.HasMaximalDomain := by
    obtain ⟨Z⟩ := hmarks.nonempty_markedPlace hF hg v
    exact Z.exists_maximalDomain
  have haligned (j : Kbar K F →+* Qpbar p) : ∃ H ∈ markedResidueGraphs φ f p,
      ∀ a : Kbar K F, ((a : Ω F), j a) ∈ H := by
    obtain ⟨w, -, β, hβ, he⟩ := exists_compatibleLocalEmbedding (algebraMap K (Kbar K F)) p j
    exact exists_aligned_markedResidueGraph_of_local_embedding hF φ f hmax p j w β hβ
      fun a ↦ (he a).symm
  obtain ⟨e, G₁, H, hg, hh, he, he', hne⟩ :=
    exists_distinct_markedGraphs_of_graph_failure τ σ hG haligned
  exact ⟨p, hp, e, G₁, hg, H, hh, he, he', iff_of_false id hne⟩


/-- For a fixed coordinate, if no odd comparison separates the marks from
a geometric point, all Galois twists have the same domain there. The
point is therefore rational (draft Lemma 8.2, second paragraph). -/
theorem exists_point_comparison_of_separated
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (hmarks : HasMarkedPlaces φ f)
    (τ : RingAut (Kbar K F)) (W : ValuationSubring (Ω F))
    (hD : (MarkCondition.point τ W).Separated φ f)
    (hrat : ∀ (P : Place K F), P.IsRational → LiesOver K F W P →
      ∀ (V : ValuationSubring (Kbar K F)) (p : Nat.Primes),
      Odd p.val → ringChar (IsLocalRing.ResidueField V) = p.val →
      (∀ G ∈ markedResidueGraphs φ f p, ∀ x ∈ geomField K F,
        x ∈ W ↔ ∃ z, (x, z) ∈ G) → IsLocalMark f W V) :
    ∃ (p : Nat.Primes) (_ : Odd p.val) (e : Kbar K F →+* Qpbar p),
      (MarkCondition.point τ W).Comparison φ f p e False := by
  obtain ⟨hc, hproper, V, hV, hne⟩ := hD
  let p : Nat.Primes := ⟨ringChar (IsLocalRing.ResidueField V),
    (CharP.char_is_prime_or_zero (IsLocalRing.ResidueField V) _).resolve_right
      (by obtain ⟨k, hk⟩ := hV; omega)⟩
  have hp : Odd p.val := hV
  have : Fact p.val.Prime := ⟨p.property⟩
  by_contra hn
  have hall (G) (hG : G ∈ markedResidueGraphs φ f p) :
      ∀ x ∈ geomField K F, x ∈ W ↔ ∃ z, (x, z) ∈ G := by
    obtain ⟨j, hj⟩ := exists_constants_of_mem_markedResidueGraphs hG
    let e := j.comp τ.symm.toRingHom
    have he (a : Kbar K F) : ((a : Ω F), e (τ a)) ∈ G :=
      (hj _ _).mpr (congrArg j (τ.symm_apply_apply a).symm)
    exact of_not_not fun h ↦ hn ⟨p, hp, e, G, hG, he, iff_of_false id h⟩
  have : CharZero (Kbar K F) :=
    charZero_of_injective_algebraMap (algebraMap K (Kbar K F)).injective
  have : Algebra.IsAlgebraic ℚ (Kbar K F) := Algebra.IsAlgebraic.trans ℚ K (Kbar K F)
  let j := (IsAlgClosed.lift (R := ℚ) (S := Kbar K F) (M := Qpbar p.val)).toRingHom
  obtain ⟨w, -, β, hβ, -⟩ := exists_compatibleLocalEmbedding (algebraMap K (Kbar K F)) p j
  obtain ⟨Z⟩ := hmarks.nonempty_markedPlace hF hg w
  obtain ⟨Z, hz⟩ := Z.exists_maximalDomain
  let G := twistedMarkedGraph Z 1 β
  have hG : G ∈ markedResidueGraphs φ f p := ⟨w, Z, 1, β, hz, hβ, rfl⟩
  obtain ⟨P, hP, hWP⟩ :=
    exists_rational_place_of_invariant_valuation hF W (geomField K F) hc le_sup_left
      le_sup_right hproper fun σ x hx ↦ by
        have hσ : IsMarkGraph φ f σ.toRingEquiv := mem_markGraphSubgroup_galois φ f σ
        exact (hall G hG _ ((hσ.1 _).mp hx)).trans
          (hall _ ((hσ.2 p.val hp G).mp hG) x hx).symm
  exact hne (hrat P hP hWP V p hp rfl hall)

end

section AbelTests

attribute [local instance] MarkedConstantExtension.field MarkedConstantExtension.algebra
attribute [local instance] MarkedPlace.alg MarkedPlace.tower

variable (ci : ClassicalInputs) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (hmarks : HasMarkedPlaces φ f)

include hF hg hres hab hmarks

/-- **Local comparison at a rational point** (draft §8, `lem:graph`,
second paragraph, and §9, `prop:pairtest`). If the marked residue graphs
at an odd prime all have the domain of the same rational point, the
section at each prolongation above that prime has this local mark.
Compare the chosen completion with the one defining the graph. Use
local injectivity on abelianized point classes when changing the
prolongation. -/
theorem isLocalMark_of_rational_domains
    (W : ValuationSubring (Ω F)) (P : Place K F) (hP : P.IsRational) (hWP : LiesOver K F W P)
    (V : ValuationSubring (Kbar K F)) (p : Nat.Primes) (ho : Odd p.val)
    (hp : ringChar (IsLocalRing.ResidueField V) = p.val)
    (hdom : ∀ G ∈ markedResidueGraphs φ f p, ∀ x ∈ geomField K F,
      x ∈ W ↔ ∃ z, (x, z) ∈ G) : IsLocalMark f W V := by
  have hV : Odd (ringChar (IsLocalRing.ResidueField V)) := by simpa only [hp] using ho
  obtain ⟨q, t, hq, ht⟩ := exists_padicEmbedding_comap_integers V hV
  have hqp : q = p := Subtype.ext (hq.symm.trans hp)
  subst q
  exact isLocalMark_of_rational_domains_of_padicEmbedding hF hg hmarks hres hab W P hP hWP V p
    hV t ht hdom

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (jK : K →+* L) (i : L →+* Kbar K F) (hi : ∀ a : K, i (jK a) = algebraMap K (Kbar K F) a)

include ci hcont hi

/-- **One Abel map and a constant** (draft §8, `lem:graph`, first paragraph).
The point is defined over the given Galois field. On the indicated
conjugate curve, base the Abel map at that point and use zero for
the other map. Base change the section and marks to this field and use
injectivity of the Abel map on the specialized points. The comparison
uses the whole domain on the geometric function field, also for
transcendental local marks. Agreement on constants fixes the place.
Use division points and local divisibility to compare the reductions
after passage to the geometric abelianization. -/
theorem hasTestOver_point (τ : RingAut (Kbar K F)) (W : ValuationSubring (Ω F))
    (hW : PointDefinedOver W i) :
    (MarkCondition.point τ W).HasTestOver φ f i := by
  obtain ⟨j, hj⟩ := exists_markedBase_conjugate_constants jK i hi τ
  obtain ⟨B, fL, hcontL, hresL, habL, hfL⟩ :=
    exists_marked_section_extension hF j _ hj f hcont hres hab
  obtain ⟨P, hP, hWP⟩ := B.exists_rational_place_twist i τ W hW
  obtain ⟨A, a, ha⟩ := exists_abel_detecting_place B.curve (B.genus_eq.symm ▸ hg) hP
  let φL := IsAlgClosure.equiv L (AlgebraicClosure L) (Kbar L B.fieldType)
  let M : MarkedMap A := ⟨B.fieldType, φL, fL, hcontL, hresL, habL, a⟩
  refine ⟨A, M, M.withZero, fun p _ w _ e he R hR ↦ ?_⟩
  obtain ⟨G, hG, hc, hR⟩ := hR
  obtain ⟨T, _⟩ := B.exists_maximal_markedPlace hF hg hmarks fL hfL φL w
  obtain ⟨x, hx, hx0⟩ := M.exists_value_iff_reduce_zero T
  refine ⟨x, 0, hx, hx.withZero, hx0.trans ?_⟩
  obtain ⟨v, Z, g, β, hZ, hβ, rfl⟩ := hG
  have he' : CompatibleLocalEmbedding (τ.symm.toRingHom.comp i) p w (e.comp τ.toRingHom) := by
    obtain ⟨b, hb, hbe⟩ := he
    exact ⟨b, hb, fun t ↦ (congrArg e (τ.apply_symm_apply (i t))).trans (hbe t)⟩
  obtain ⟨u, hu, alg, tower, r, hr, hred⟩ :=
    B.exists_aligned_reduction j hj hres hab hfL Z hZ T g he' hβ hc
  change PointKummer.reduce A T.r
    (A.map (IsScalarTower.toAlgHom L B.fieldType (Ω B.fieldType)) a) = 0 ↔ R
  rw [hred A a, ha _ _ r hr, hR]
  let V := Z.W.comap g.toRingHom
  have hdom (y : Ω F) (hy : y ∈ geomField K F) :
      (∃ z, (y, z) ∈ twistedMarkedGraph Z g β) ↔ y ∈ V :=
    ⟨fun ⟨_, _, h, _⟩ ↦ h, fun h ↦ ⟨β (Z.r ⟨g y, h⟩), hy, h, rfl⟩⟩
  refine Iff.trans ?_ ((B.mem_domain_iff W V hP hWP).symm.trans ?_)
  · apply forall_congr'
    intro y
    refine iff_congr ?_ Iff.rfl
    change u (B.e.symm (algebraMap B.fieldType (Ω B.fieldType) y)) ∈ Z.W ↔
      g (B.e.symm (algebraMap B.fieldType (Ω B.fieldType) y)) ∈ Z.W
    rw [B.apply_eq_of_res_eq hu y]
  · exact forall_congr' fun y ↦ forall_congr' fun hy ↦ iff_congr Iff.rfl (hdom y hy).symm

/-- **Two Abel maps on an isomorphism graph** (draft §8, `lem:graph`,
first paragraph). The graph preserves the compositum with the given
Galois field. Use the specified rational base point on the first
conjugate curve and transport the other map along the isomorphism.
Base change the sections and the marks. After comparing constants at
each finite place, injectivity of the Abel embedding detects equality
of the full residue graphs. This needs further decomposition. -/
theorem hasTestOver_graph (τ : RingAut (Kbar K F)) (σ : RingAut (Ω F))
    (hσ : ∀ x, x ∈ geomField K F ↔ σ x ∈ geomField K F)
    (hL : let M := ((Kbar K F).val.toRingHom.comp i).fieldRange
      ∀ x : Ω F, x ∈ M ⊔ (algebraMap F (Ω F)).fieldRange ↔
        σ x ∈ M ⊔ (algebraMap F (Ω F)).fieldRange)
    (W : ValuationSubring (Ω F)) (hW : PointDefinedOver W i) :
    (MarkCondition.graph τ σ).HasTestOver φ f i := by
  have hloc : HasLocalMarks f := fun V M hc hs ↦ by
    obtain ⟨R, u, hR, hu, he, -⟩ := hmarks V M hc hs
    exact ⟨R, u, hR, hu, he⟩
  refine MarkCondition.hasTestOver_graph_of_baseChange ci hF hg f hcont hres hab φ
    (fun φ' w ↦ (hloc.markedPlaces φ').nonempty_markedPlace hF hg w) ?_ jK i hi τ σ hσ hL W hW
  intro A B w Z
  let _ : Field B.F := B.field
  let _ : Algebra L B.F := B.alg
  refine PointKummer.exists_reduce_eq_toGeom A _ Z.r B.generic fun g ↦ ?_
  obtain ⟨τ', -, hτ'⟩ := Z.equivariant g
  exact ⟨τ', B.map_generic τ'.val, hτ'⟩

end AbelTests

/-- **Realization of separated point and graph conditions** (draft §8,
`lem:graph`, first two paragraphs). Work over a common Galois field
containing the conjugates of the original field and defining the listed
points and isomorphisms. Use a product of Jacobians, with an Abel map
against a constant in the point case and two Abel maps after identification
in the graph case. Base change the marks to that field. Separation gives
unequal values at a place for each pair by injectivity of the Abel map.
At a split place choose one comparison of algebraic closures for all the
conditions. This needs further decomposition. -/
theorem exists_marked_maps_of_separated
    (ci : ClassicalInputs) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (hmarks : HasMarkedPlaces φ f)
    {ι : Type} [Finite ι] (D : ι → MarkCondition K F) (hD : ∀ i, (D i).Separated φ f) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L)
      (A : SAV.AbVar L) (B C : ι → MarkedMap A),
      (∀ i, ∃ w x y, (B i).HasValue w x ∧ (C i).HasValue w y ∧ x ≠ y) ∧
      ∀ᶠ p : Nat.Primes in cofinite, Odd p.val →
        ∀ w : HeightOneSpectrum (𝓞 L), ‖(p.val : (SAV.Place.finite w).Completion)‖ < 1 →
          Nonempty ((SAV.Place.finite w).Completion ≃+* ℚ_[p.val]) →
            ∃ e : Kbar K F →+* Qpbar p, SplitsConjugates p e ∧
              ∀ i, (D i).Holds φ f p e → ∃ z, (B i).HasValue w z ∧ (C i).HasValue w z := by
  refine exists_marked_maps_of_tests φ f D ?_ ?_
  · intro j
    have hj := hD j
    generalize D j = C at hj ⊢
    cases C with
    | point τ W =>
      obtain ⟨S, hS, hW⟩ := exists_point_support hF W hj.1 hj.2.1
      refine ⟨S, hS, ?_⟩
      intro L _ _ _ jK i hi hL
      exact hasTestOver_point ci hF hg f hcont hres hab φ hmarks jK i hi τ W (hW L jK i hi hL)
    | graph τ σ =>
      obtain ⟨W, hc, hn⟩ := exists_geometric_place hF
      obtain ⟨S, hS, hW⟩ := exists_point_support hF W hc hn
      obtain ⟨T, hT, hσ⟩ := exists_graphField_support hF σ hj.1
      refine ⟨S ∪ T, hS.union hT, ?_⟩
      intro L _ _ _ jK i hi hL
      exact hasTestOver_graph ci hF hg f hcont hres hab φ hmarks jK i hi τ σ hj.1
        (hσ L i (fun x hx ↦ hL x (.inr hx))) W (hW L jK i hi (fun x hx ↦ hL x (.inl hx)))
  · intro j
    have hj := hD j
    generalize D j = C at hj ⊢
    cases C with
    | point τ W =>
      exact exists_point_comparison_of_separated φ f hF hg hmarks τ W hj
        (isLocalMark_of_rational_domains hF hg f hres hab φ hmarks W)
    | graph τ σ =>
      exact exists_graph_comparison_of_separated φ f hF hg hmarks τ σ hj

/-- **Omission levels at the nondegenerate loci** (draft §5, `thm:metrotower`, Lemma 7.1,
`lem:separate`, Proposition 7.2, `prop:generate`, (eq:big), the proof of Theorem 7.5,
`thm:cutoff`, and Lemma 8.2, `lem:graph`). Let `E` be the fixed constants of the subgroup
preserving the marks. Descend once to `E` ("Take $Z=X$" to the end of "Descending the tests").
The marks are Zariski dense in each coordinate since they are nonconstant (`hne`), so each
isomorphism carrying them is unique and these give descent data for the curve. The geometrically
abelian section descends through its normalizer, and the marks at the permitted places descend
by equivariance. Take the pointed levels of the tower of the descended section at a prime `p`
as in §5, pulled back to `K`, with the local values at the marks.

For a nondegenerate locus apply Proposition 7.2 over `E` with all coordinates, and choose the
level `b` so that `δ_p(F_b/E)` exceeds twice the number of coordinates (Theorem 5.1). Use the
base change of `Res_{E/ℚ} F_b` for `B`, the product of the covers at level `b` over the chart for
`Y`, the product of the conjugate maps for `f`, and generators of `B(ℚ) = F_b(E)` for `P`. By
(eq:big) the defect bounds the rank, and each image has dimension at most the number of
coordinates. A tuple passing the test over `K` at a level `n ≥ b` lifts to level `b`. Its
logarithm condition passes down by norm, by the trace to `E`, and through the factor
projection. This needs further decomposition. -/
theorem exists_omissionLevels_of_nondegenerate
    (ci : ClassicalInputs) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (hmarks : HasMarkedPlaces φ f)
    (hne : ∀ W : ValuationSubring (Ω F), (∀ c : Kbar K F, (c : Ω F) ∈ W) →
      (∃ a : F, algebraMap F (Ω F) a ∉ W) →
        ∃ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) ∧
          ¬ IsLocalMark f W V) :
    ∃ C : ℕ → MarkedLevel φ f,
      ∀ x : TowerSpace K F (fixedConstantsField K (markGraphSubgroup φ f)), NondegenerateAt x →
        Nonempty (OmissionLevel
          (testedTuples (baseTuples (fixedConstantsField K (markGraphSubgroup φ f)) φ f) C) x) := by
  sorry

/-- **The tower over the fixed field of the marked subgroup** (draft §5,
`thm:metrotower`, Proposition 7.2, `prop:generate`, and Lemma 8.2,
`lem:graph`). Descend along the isomorphisms preserving the marks. Over
the fixed field use the product of the conjugate curves. In each exceptional
locus choose a constant coordinate or a graph between distinct coordinates.
For the other loci use generation on the dominant components and the
defect estimate at a sufficiently high level, depending on the locus.
Pull back the pointed levels to the original field and transfer the
logarithm test by norm, trace and projection. Here the space is `TowerSpace` for the fixed
constants, with `baseTuples` and `exceptionalLoci`. -/
theorem exists_tower_with_exceptional_conditions
    (ci : ClassicalInputs) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (hmarks : HasMarkedPlaces φ f)
    (hne : ∀ W : ValuationSubring (Ω F), (∀ c : Kbar K F, (c : Ω F) ∈ W) →
      (∃ a : F, algebraMap F (Ω F) a ∉ W) →
        ∃ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) ∧
          ¬ IsLocalMark f W V) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T0Space X)
      (_ : TopologicalSpace.NoetherianSpace X) (_ : QuasiSober X)
      (T : Nat.Primes → Set X) (Exc : Set (Set X)) (C : ℕ → MarkedLevel φ f),
      HasExceptionalConditions φ f T Exc ∧
        ∀ η, closure {η} ∉ Exc → Nonempty (OmissionLevel (testedTuples T C) η) := by
  set E := fixedConstantsField K (markGraphSubgroup φ f)
  obtain ⟨C, hC⟩ :=
    exists_omissionLevels_of_nondegenerate ci hF hg f hcont hres hab φ hmarks hne
  have := isNoetherianRing_towerRing (E := E) hF
  refine ⟨TowerSpace K F E, inferInstance, inferInstance, inferInstance, inferInstance,
    baseTuples E φ f, exceptionalLoci E φ f, C, ?_, fun x hx ↦ hC x
      (nondegenerateAt_of_closure_not_mem hF x hx)⟩
  refine ⟨fun i ↦ i.2.2.choose, fun i ↦ i.2.2.choose_spec.1, Filter.Eventually.of_forall ?_⟩
  intro p hp e he t
  obtain ⟨x, hx⟩ := tuplePoints_nonempty (E := E) t
  exact ⟨x, ⟨e, he, t, hx⟩, fun i hxi ↦ i.2.2.choose_spec.2 p hp e he t x hx hxi⟩

end

end PartI

set_option maxHeartbeats 400000 in
/-- **Tower and generating factors for the nondiagonal marks**, draft §5
(`thm:metrotower`), Proposition 7.2 (`prop:generate`) and Lemma 8.2 (`lem:graph`).
Descend the curve, abelian section and marks along universal graphs to a
terminal field. Use the product of its conjugate curves over the algebraic
closure of the rationals for `X`, with the base tuples at odd split primes.
The exceptional loci are those with a constant coordinate or lying on an
isomorphism graph. A constant mark would be diagonal, and a universal graph
would force a further descent. This gives the point and graph comparisons
over a common field after any finite list of exceptional loci is fixed.

Take the pulled-back pointed levels over the original field. For each
nonexceptional irreducible locus use Proposition 7.2, at a level chosen for
that locus, to obtain generation and the defect bound. Norm, trace to the
terminal field and projection give the linear span condition on the
lifted tuples. This needs further decomposition. -/
theorem exists_generating_tower_of_nonconstant_marks [NumberField K]
    (ci : ClassicalInputs) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (hmarks : HasMarkedPlaces φ f)
    (hne : ∀ W : ValuationSubring (Ω F), (∀ c : Kbar K F, (c : Ω F) ∈ W) →
      (∃ a : F, algebraMap F (Ω F) a ∉ W) →
        ∃ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) ∧
          ¬ IsLocalMark f W V) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T0Space X)
      (_ : TopologicalSpace.NoetherianSpace X) (_ : QuasiSober X)
      (T : Nat.Primes → Set X) (Exc : Set (Set X)) (C : ℕ → PartI.MarkedLevel φ f),
      PartI.RealizesExceptions T Exc ∧
        ∀ η, closure {η} ∉ Exc → Nonempty (PartI.OmissionLevel (PartI.testedTuples T C) η) := by
  obtain ⟨X, t, t0, no, qs, T, Exc, C, ⟨D, ha, ht⟩, hlevels⟩ :=
    PartI.exists_tower_with_exceptional_conditions ci hF hg f hcont hres hab φ hmarks hne
  refine ⟨X, t, t0, no, qs, T, Exc, C, ?_, hlevels⟩
  intro S hs
  let j : S → Exc := fun i ↦ ⟨i.val, hs i.property⟩
  obtain ⟨L, kL, nL, gL, A, B, B', hsep, hm⟩ :=
    PartI.exists_marked_maps_of_separated ci hF hg f hcont hres hab φ hmarks (D ∘ j)
      fun i ↦ (D (j i)).separated_of_allowed φ f hne (ha (j i))
  refine ⟨L, kL, nL, gL, A, B, B', hsep, ?_⟩
  filter_upwards [ht, hm] with p hp hmap
  intro ho w hw hsplit
  obtain ⟨e, he, heq⟩ := hmap ho w hw hsplit
  have hmax (v : HeightOneSpectrum (𝓞 K)) :
      ∃ Z : MarkedPlace φ f (SAV.Place.finite v), Z.HasMaximalDomain := by
    obtain ⟨Z⟩ := hmarks.nonempty_markedPlace hF hg v
    exact Z.exists_maximalDomain
  obtain ⟨u⟩ := PartI.exists_markedTuple hF hmax he
  obtain ⟨x, hx, hcond⟩ := hp ho e he u
  exact ⟨x, hx, fun i hi ↦ heq i (u.holds (hcond (j i) hi))⟩

/-- **Point and graph equalities at a split prime**, draft Theorem 7.5 (`thm:cutoff`)
and Lemma 8.2 (`lem:graph`). For the fixed nondiagonal marks, descend the abelian
section and marks while an isomorphism graph holds everywhere. The degree drops
at each step. An everywhere constant coordinate would give a rational point with
these marks. At the final descent take the level of Theorem 7.5, pull it back and
use trace to descend the logarithm condition at the testing prime.

Over a common Galois field `L` use the actual conjugate factors, taking their
sections and marks by restriction from the original field. Take `A` to be the
product of the Jacobians used in the tests. For a point condition compare the
based Abel map with a constant map. For a graph compare the two based Abel maps
after identification by the isomorphism. The maps of each pair land in the same
factor of `A`. Every equality fails at some place. At a testing prime where (6.1)
holds, at least one equality holds at the place of `L` induced by the specified
embedding. -/
theorem exists_point_graph_equalities_of_no_diagonal [NumberField K] (hZP : Inputs.RelativeAbelianZP)
    (ci : ClassicalInputs) (hL : LogBound) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (hmarks : HasMarkedPlaces φ f)
    (hnd : ¬ ∃ P : Place K F, P.IsRational ∧
      ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
        ∃ γ : GK K F, HasSameLocalMark f P (γ • V)) :
    ∃ U : OpenSubgroup (Pi1 K F), (∀ g, f g ∈ U) ∧
      (U.toSubgroup ⊓ (pi1Res K F).ker).Normal ∧
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure ≤
        U.toSubgroup ∧
      ∃ (J : SAV.AbVar K) (a : J.Point (Ω F)),
        (∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ U →
          J.map (σ.toAlgHom.restrictScalars K) a = a) ∧
        ∃ y : ∀ w : HeightOneSpectrum (𝓞 K), J.Point (SAV.Place.finite w).Completion,
          (∀ w, let v := SAV.Place.finite w
            ∃ Z : MarkedPlace φ f v, PointKummer.reduce J Z.r a = J.toGeom v.Completion (y w)) ∧
          ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L)
            (A : SAV.AbVar L) (ι : Type) (_ : Finite ι) (B D : ι → PartI.MarkedMap A),
            (∀ i, ∃ w x y, (B i).HasValue w x ∧ (D i).HasValue w y ∧ x ≠ y) ∧
            ∀ᶠ p : Nat.Primes in cofinite, Odd p.val → PartI.JointLogTest J y p.val →
              ∀ j : Kbar L L →+* Qpbar p,
                (∀ a : L, ∃ t : ℚ_[p.val], j (algebraMap L (Kbar L L) a) =
                  algebraMap ℚ_[p.val] (Qpbar p) t) →
                ∃ (w : HeightOneSpectrum (𝓞 L)) (χ : (SAV.Place.finite w).Completion ≃+* ℚ_[p.val]),
                  (∀ a : L, j (algebraMap L (Kbar L L) a) = algebraMap ℚ_[p.val] (Qpbar p)
                    (χ (algebraMap L (SAV.Place.finite w).Completion a))) ∧
                  ∃ i x, (B i).HasValue w x ∧ (D i).HasValue w x := by
  obtain ⟨X, _, _, _, _, T, Exc, C, hex, hlev⟩ :=
    exists_generating_tower_of_nonconstant_marks ci hF hg f hcont hres hab φ hmarks fun _ hw hproper ↦
      exists_not_isLocalMark_of_no_diagonal hF hnd hw hproper
  obtain ⟨n, S, hS, hcut⟩ := PartI.cutoff_of_omission_levels hL hZP
    (PartI.testedTuples T C) Exc hlev
  obtain ⟨L, _, _, hgal, A, B, D, hne, htuple⟩ := hex S hS
  refine ⟨(C n).U, (C n).pointed, (C n).normal, (C n).abelian, (C n).J, (C n).a,
    (C n).fixed, (C n).y, (C n).specializes, L, inferInstance, inferInstance, hgal,
    A, S, inferInstance, B, D, hne, ?_⟩
  filter_upwards [htuple] with p hp
  intro ho hlog j hj
  obtain ⟨w, χ, hχ, hw⟩ := PartI.exists_completion_equiv_of_split_embedding L p j hj
  obtain ⟨x, hx, h⟩ := hp ho w hw ⟨χ⟩
  obtain ⟨V, hV, hxV⟩ := hcut n le_rfl (show x ∈ PartI.testedTuples T C n from ⟨p, ho, hlog, hx⟩)
  exact ⟨w, χ, hχ, ⟨V, hV⟩, h ⟨V, hV⟩ hxV⟩

/-- **Point and graph tests on a high cover**, draft Theorem 7.5 (`thm:cutoff`)
and §8 (`lem:graph`, `lem:avoid`). For a fixed nondiagonal family first descend
the abelian section and marks along any isomorphism graph holding everywhere.
The degree drops at each step. An everywhere constant coordinate would already
give a rational point with these marks.

On the final descent choose the level of Theorem 7.5 and pull it back, with its
canonical Abel map, to `K`. Trace carries (6.1) down at the same split prime.
Thus (6.1) at just this prime forces one of finitely many point or graph equalities.
Over a common Galois field `L` take their based Abel differences, using the product
`A` of the targets. For each equality choose a prime where its integral Kummer
class is nonzero, possible by local Kummer injectivity at a place where it fails.
Where the equality holds, the class is locally a coboundary. Use the
finite-level Kummer comparison and the inverse limit of torsion witnesses. -/
theorem exists_point_graph_tests_of_no_diagonal [NumberField K] (hZP : Inputs.RelativeAbelianZP)
    (ci : ClassicalInputs) (hL : LogBound) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (hmarks : HasMarkedPlaces φ f)
    (hnd : ¬ ∃ P : Place K F, P.IsRational ∧
      ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
        ∃ γ : GK K F, HasSameLocalMark f P (γ • V)) :
    ∃ U : OpenSubgroup (Pi1 K F), (∀ g, f g ∈ U) ∧
      (U.toSubgroup ⊓ (pi1Res K F).ker).Normal ∧
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure ≤
        U.toSubgroup ∧
      ∃ (J : SAV.AbVar K) (a : J.Point (Ω F)),
        (∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ U →
          J.map (σ.toAlgHom.restrictScalars K) a = a) ∧
        ∃ y : ∀ w : HeightOneSpectrum (𝓞 K), J.Point (SAV.Place.finite w).Completion,
          (∀ w, let v := SAV.Place.finite w
            ∃ Z : MarkedPlace φ f v, PointKummer.reduce J Z.r a = J.toGeom v.Completion (y w)) ∧
          ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L)
            (A : SAV.AbVar L) (ι : Type) (_ : Finite ι) (C : ι → PartI.TateTest A),
            ∀ᶠ p : Nat.Primes in cofinite, Odd p.val → PartI.JointLogTest J y p.val →
              ∀ j : Kbar L L →+* Qpbar p,
                (∀ a : L, ∃ t : ℚ_[p.val], j (algebraMap L (Kbar L L) a) =
                  algebraMap ℚ_[p.val] (Qpbar p) t) →
                ∃ i, (C i).LocalZero ((integers (Qpbar p)).comap j) := by
  obtain ⟨U, hU, hn, hN, J, a, hfix, y, hy, L, _, _, hgal, A, ι, hfin, B, D, hne, hcut⟩ :=
    exists_point_graph_equalities_of_no_diagonal hZP ci hL hF hg f hcont hres hab φ hmarks hnd
  let e := IsAlgClosure.equiv L (AlgebraicClosure L) (Kbar L L)
  choose C hC using fun i ↦ (B i).exists_tateTest (D i) e (hne i)
  refine ⟨U, hU, hn, hN, J, a, hfix, y, hy, L, inferInstance, inferInstance, hgal, A,
    ι, hfin, C, ?_⟩
  filter_upwards [hcut] with p hp
  intro ho hlog j hj
  obtain ⟨w, χ, hχ, i, x, hx, hx'⟩ := hp ho hlog j hj
  exact ⟨i, hC i w x hx hx' _ (PartI.exists_splitConjugacy w e p.val j χ hχ)⟩

end SplitTests

/-- **Criterion 6.1 at one finite level** (§6, `crit:sc`, `eq:mv`; sufficiency, the proof is
in §8, `sec:joint`), for the local points of Proposition 9.1 (`prop:pairtest`) with
`S₀ = {2}`. Choose `p` as in §5 (`sec:metrotower`) and let `N` be the level given by the
criterion. Let `U` be the arithmetic group of the cover `C_N` pointed by the abelian section
`f`, with geometric deck group `J_X[p^N]`. Let `J = J_N` be its Jacobian and `a` the generic
value of the canonical Abel map `b_N`. A marked place specializes `a` to `b_N(x_{N,v})` for the
local lift `x_{N,v}` through the section. If these specializations `y` pass the simultaneous
logarithm test (6.1) at every odd prime `ℓ`, then the local marks of `f` at the odd places are
diagonal. Apply simultaneous avoidance to the tests from §8. -/
theorem exists_level_diagonal_of_logTests [NumberField K] (hZP : Inputs.RelativeAbelianZP)
    (ci : ClassicalInputs) (hL : LogBound) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (hmarks : HasMarkedPlaces φ f) :
    ∃ U : OpenSubgroup (Pi1 K F), (∀ g, f g ∈ U) ∧
      (U.toSubgroup ⊓ (pi1Res K F).ker).Normal ∧
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure ≤
        U.toSubgroup ∧
      ∃ (J : SAV.AbVar K) (a : J.Point (Ω F)),
        (∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ U →
          J.map (σ.toAlgHom.restrictScalars K) a = a) ∧
        ∀ y : ∀ w : HeightOneSpectrum (𝓞 K), J.Point (SAV.Place.finite w).Completion,
          (∀ w, let v := SAV.Place.finite w
            ∃ Z : MarkedPlace φ f v, PointKummer.reduce J Z.r a = J.toGeom v.Completion (y w)) →
          (∀ (ℓ : ℕ) [Fact ℓ.Prime], Odd ℓ → ∀ (d : ℕ)
            (L : (∀ w : HeightOneSpectrum (𝓞 K), J.Point (SAV.Place.finite w).Completion) →+
              (Fin d → ℚ_[ℓ])), (∃ B : ℝ, ∀ x, ‖L x‖ ≤ B) →
            L y ∈ Submodule.span ℚ_[ℓ] (Set.range fun P : J.Point K =>
              L (fun w => J.map (Algebra.ofId K (SAV.Place.finite w).Completion) P))) →
          ∃ P : Place K F, P.IsRational ∧
            ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
              ∃ γ : GK K F, HasSameLocalMark f P (γ • V) := by
  classical
  by_cases hd : ∃ P : Place K F, P.IsRational ∧
      ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
        ∃ γ : GK K F, HasSameLocalMark f P (γ • V)
  · obtain ⟨X, _, _, _⟩ := hF.exists_smoothProjCurve
    obtain ⟨jd⟩ := ci.jacobians K X
    refine ⟨⊤, fun _ ↦ trivial, ?_, le_top, ofTC jd.J, 0, fun _ _ ↦ map_zero _, fun _ _ _ ↦ hd⟩
    change ((⊤ : Subgroup (Pi1 K F)) ⊓ (pi1Res K F).ker).Normal
    rw [top_inf_eq]
    infer_instance
  obtain ⟨U, hU, hn, hN, J, a, hfix, y, hy, L, _, _, _, A, ι, _, C, hC⟩ :=
    exists_point_graph_tests_of_no_diagonal hZP ci hL hF hg f hcont hres hab φ hmarks hd
  refine ⟨U, hU, hn, hN, J, a, hfix, fun y' hy' hspan ↦ ?_⟩
  have he : y = y' := by
    funext w
    obtain ⟨Z, hZ⟩ := hy w
    obtain ⟨Z', hZ'⟩ := hy' w
    exact MarkedPlace.specialization_unique U hU J a hfix w Z Z' _ _ hZ hZ'
  subst y'
  obtain ⟨p, hp, ho, j, hj, havoid⟩ := exists_split_avoiding_tateTests ci A C _ hC
  let : Fact p.val.Prime := ⟨p.property⟩
  have hlog := PartI.jointLogTest_of_boundedSpanTest J y p.val (hspan p.val ho)
  obtain ⟨i, hi⟩ := hp ho hlog j hj
  exact (havoid i hi).elim

/-- **One-level obstruction in Criterion 6.1** (§6, `crit:sc`, `eq:mv`) for the
local points of Proposition 9.1 (`prop:pairtest`). Take the actual base changes in
`hmarks` and the pointed pro-`p` tower of the abelian section. If the odd-place marks
are not diagonal, at the level given by the criterion the canonical Abel map `b_N`
has generic value `a` with specializations `y` on the distinguished sheets. The local
points are available also over 2. At a split testing prime the simultaneous logarithm
vector fails (6.1). Compose the bounded logarithm on the product over this prime with
a separating linear form (`exists_bounded_scalar_of_notMem_log_span`).
This needs further decomposition. -/
theorem exists_log_obstruction_of_no_diagonal [NumberField K] (hZP : Inputs.RelativeAbelianZP)
    (ci : ClassicalInputs) (hL : LogBound) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (hmarks : HasMarkedPlaces φ f)
    (hnd : ¬ ∃ P : Place K F, P.IsRational ∧
      ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
        ∃ γ : GK K F, HasSameLocalMark f P (γ • V)) :
    ∃ U : OpenSubgroup (Pi1 K F), (∀ g, f g ∈ U) ∧
      (U.toSubgroup ⊓ (pi1Res K F).ker).Normal ∧
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure ≤
        U.toSubgroup ∧
      ∃ (J : SAV.AbVar K) (a : J.Point (Ω F)),
        (∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ U →
          J.map (σ.toAlgHom.restrictScalars K) a = a) ∧
        ∃ y : ∀ w : HeightOneSpectrum (𝓞 K), J.Point (SAV.Place.finite w).Completion,
          (∀ w, let v := SAV.Place.finite w
            ∃ Z : MarkedPlace φ f v, PointKummer.reduce J Z.r a = J.toGeom v.Completion (y w)) ∧
          ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime), Odd ℓ ∧
            ∃ L : (∀ w : HeightOneSpectrum (𝓞 K), J.Point (SAV.Place.finite w).Completion) →+ ℚ_[ℓ],
              (∃ B : ℝ, ∀ x, ‖L x‖ ≤ B) ∧
              (∀ P : J.Point K, L (fun w => J.map (Algebra.ofId K
                (SAV.Place.finite w).Completion) P) = 0) ∧ L y ≠ 0 := by
  obtain ⟨U, hU, hn, hN, J, a, hfix, hcrit⟩ :=
    exists_level_diagonal_of_logTests hZP ci hL hF hg f hcont hres hab φ hmarks
  have hZ (w : HeightOneSpectrum (𝓞 K)) : ∃ (Z : MarkedPlace φ f (SAV.Place.finite w))
      (y : J.Point (SAV.Place.finite w).Completion),
      PointKummer.reduce J Z.r a = J.toGeom (SAV.Place.finite w).Completion y := by
    obtain ⟨Z⟩ := hmarks.nonempty_markedPlace hF hg w
    refine ⟨Z, PointKummer.exists_reduce_eq_toGeom J _ Z.r a fun g ↦ ?_⟩
    obtain ⟨τ, hτ, hτr⟩ := Z.equivariant g
    exact ⟨τ, hfix τ.val (hτ ▸ hU _), hτr⟩
  choose Z y hy using hZ
  refine ⟨U, hU, hn, hN, J, a, hfix, y, fun w ↦ ⟨Z w, hy w⟩, ?_⟩
  by_contra hcon
  refine hnd (hcrit y (fun w ↦ ⟨Z w, hy w⟩) fun ℓ _ hodd d L hb ↦ ?_)
  by_contra hmem
  let δ (P : J.Point K) (w : HeightOneSpectrum (𝓞 K)) :=
    J.map (Algebra.ofId K (SAV.Place.finite w).Completion) P
  rw [show (Set.range fun P ↦ L (δ P)) = L '' Set.range δ from Set.range_comp L δ] at hmem
  obtain ⟨M, hM, hzero, hne⟩ :=
    exists_bounded_scalar_of_notMem_log_span ℓ (Set.range δ) y d L hb hmem
  exact hcon ⟨ℓ, inferInstance, hodd, M, hM, fun P ↦ hzero _ ⟨P, rfl⟩, hne⟩


/-- **Finite-place application of Criterion 6.1** (`crit:sc`, §6) in draft
Proposition 9.1 (`prop:pairtest`). Take the actual base changes in `hmarks`.
On the pro-`p` tower given by `hfinite`, the local point sections fix the
distinguished sheets. Pull the division towers back along the canonical
Abel maps `b_n` and specialize at these lifts to get the finite-place Kummer
representatives. The bounded logarithms over each split testing prime then
satisfy (6.1). Apply the criterion under (L) and abelian Zilber–Pink and
compare with the localizations of the resulting rational point. -/
theorem exists_diagonal_of_finiteCoverTests [NumberField K] (hZP : Inputs.RelativeAbelianZP)
    (ci : ClassicalInputs) (hL : LogBound) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (hmarks : HasLocalMarks f) (hfinite : HasFiniteCoverTests f) :
    ∃ P : Place K F, P.IsRational ∧
      ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
        ∃ γ : GK K F, HasSameLocalMark f P (γ • V) := by
  by_contra hnd
  let φ : AlgebraicClosure K ≃ₐ[K] Kbar K F := IsAlgClosure.equiv K _ _
  obtain ⟨U, hU, hn, hN, J, a, hfix, y, hy, ℓ, hℓ, hodd, L, hb, hdiag, hne⟩ :=
    exists_log_obstruction_of_no_diagonal hZP ci hL hF hg f hcont hres hab φ
      (hmarks.markedPlaces φ) hnd
  let δ (P : J.Point K) (w : HeightOneSpectrum (𝓞 K)) :=
    J.map (Algebra.ofId K (SAV.Place.finite w).Completion) P
  obtain ⟨M, hM, hfail⟩ :=
    exists_one_coordinate_log_notMem_span_of_scalar ℓ (Set.range δ) y L hb
      (by rintro _ ⟨P, rfl⟩; exact hdiag P) hne
  rw [← Set.range_comp] at hfail
  exact hfail (hfinite.span_of_specialization hres U hU hn hN φ J a hfix y hy ℓ hodd 1 M hM)

end SpecializedTests

/-- The diagonal conclusion for the geometrically abelian quotient in draft
Proposition 9.1 (`prop:pairtest`) and Corollary 9.4 (`cor:full`). Use the covers
with finite-place tests, choose a point section and transport the local
conjugators to all prolongations. -/
theorem exists_diagonal_of_pointedLogTests [NumberField K] (hZP : Inputs.RelativeAbelianZP)
    (ci : ClassicalInputs) (hL : LogBound) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (h1 : f 1 = 1)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (hreal : ∀ g, g ^ 2 = 1 → f g ^ 2 = 1)
    (hmarks : HasLocalMarks f) (htests : PassesPointedLogTests f) :
    ∃ P : Place K F, P.IsRational ∧ ∃ t : GaloisSection K F, IsPointSection K F P t ∧
      ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
        ∃ a ∈ (pi1Res K F).ker, ∀ g ∈ decompositionSubgroup K V,
          a * t.toHom g * a⁻¹ * (f g)⁻¹ ∈
            (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure := by
  obtain ⟨P, hP, hloc⟩ := exists_diagonal_of_finiteCoverTests hZP ci hL hF hg f hcont hres
    hab hmarks (htests.finite hcont h1 hres hab hreal)
  obtain ⟨t, ht⟩ := exists_pointSection_of_isRational K F hF P hP
  refine ⟨P, hP, t, ht, fun V hV ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hloc V hV
  obtain ⟨b, hb, he⟩ := hγ.exists_conj hP ht
  simpa only [inv_smul_smul] using transport_conjugator f hres hab hb he γ⁻¹

/-- **The local marks are diagonal at the abelian level.** Draft Cor 9.4 (`cor:full`),
first paragraph. The local section theorem gives the marks and the full section supplies
the simultaneous logarithm tests of Prop 9.1 (`prop:pairtest`). Criterion 6.1 (`crit:sc`)
then gives a rational point whose section agrees with `s` at each odd place up to
geometric conjugation and passage to the geometric abelianization. -/
theorem exists_isRational_conj_mul_inv_mem_closure_commutator [NumberField K]
    (oai : OpenAIInputs) (ci : ClassicalInputs) (hL : LogBound) (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (s : GaloisSection K F) :
    ∃ P : Place K F, P.IsRational ∧ ∃ t : GaloisSection K F, IsPointSection K F P t ∧
      ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
        ∃ a ∈ (pi1Res K F).ker, ∀ g ∈ decompositionSubgroup K V,
          a * t.toHom g * a⁻¹ * (s.toHom g)⁻¹ ∈
            (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure := by
  refine exists_diagonal_of_pointedLogTests oai.relativeAbelianZP ci hL hF hg s.toHom
    s.toHom.continuous (map_one s.toHom) s.pi1Res_apply ?_ ?_ (s.hasLocalMarks oai)
    s.passesPointedLogTests
  · intro g h
    rw [map_mul, mul_inv_cancel]
    exact one_mem _
  · intro g hg
    rw [← map_pow, hg, map_one]

/-- **Abelian local conjugacy to a rational point is local conjugacy.** Draft Cor 9.4
(`cor:full`), first paragraph: the local section theorem (`OpenAIInputs.pAdicSection`) at one
odd place `v`, with Kummer theory on `J_X(K_v)`. By the comparison
`π₁(X_{K_v}) ≅ π₁(X) ×_{G_K} D_V` (`blueprint/PartI.md`, "Diagonal local marks"), the
restriction of `s` to `D_V` is a section for `X_{K_v}`, so it is induced by a local point
`x_v ∈ X(K_v)`. The restriction of `t` is induced by the rational point `x`. The difference of
the two geometrically abelian sections is the Kummer class of `[x_v] - [x]` in
`H¹(K_v, T̂ J_X)`, and `Δ_X / Δ_X' = T̂ J_X`. The hypothesis says that this class vanishes. The
Kummer map is injective on `J_X(K_v)`, which has an open subgroup isomorphic to `O_v^g`, and the
Abel map is injective in positive genus. Hence `x_v = x`, and the two sections are conjugate
under the geometric group `Δ_X` of `X_{K_v}`. -/
theorem exists_conj_eq_of_conj_mul_inv_mem_closure_commutator [NumberField K]
    (oai : OpenAIInputs) (ci : ClassicalInputs) (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) {P : Place K F} (hP : P.IsRational) {s t : GaloisSection K F}
    (ht : IsPointSection K F P t) {V : ValuationSubring (Kbar K F)}
    (hV : Odd (ringChar (IsLocalRing.ResidueField V))) {a : Pi1 K F}
    (ha : a ∈ (pi1Res K F).ker)
    (h : ∀ g ∈ decompositionSubgroup K V, a * t.toHom g * a⁻¹ * (s.toHom g)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure) :
    ∃ b ∈ (pi1Res K F).ker, ∀ g ∈ decompositionSubgroup K V,
      b * t.toHom g * b⁻¹ = s.toHom g := by
  -- For the identity cover the geometric group is all of Δ and the sheet of 1 is fixed.
  let U : OpenNormalSubgroup (Pi1 K F) := { toSubgroup := ⊤, isOpen' := isOpen_univ }
  have hcover := exists_local_cover hF hg hP s ht U hV ⊤
  rw [OpenSubgroup.toSubgroup_top, inf_top_eq, show U.toSubgroup = ⊤ from rfl,
    inf_top_eq] at hcover
  obtain ⟨M, ⟨v, hv⟩, R, -, hR⟩ := hcover
  have hfix (g : GK K F) (_ : g ∈ decompositionSubgroup K V) :
      (1 : Pi1 K F) * t.toHom g * 1⁻¹ ∈ s.pointedSubgroup U := by
    rw [one_mul, inv_one, mul_one]
    have hd : t.toHom g * (s.toHom g)⁻¹ ∈ (pi1Res K F).ker ⊓ U.toSubgroup := by
      refine Subgroup.mem_inf.mpr ⟨?_, Subgroup.mem_top _⟩
      rw [MonoidHom.mem_ker, map_mul, map_inv, t.pi1Res_apply, s.pi1Res_apply, mul_inv_cancel]
    have hs : s.toHom g ∈ s.pointedSubgroup U :=
      le_sup_right (a := (pi1Res K F).ker ⊓ U.toSubgroup) ⟨g, rfl⟩
    have := mul_mem (le_sup_left (b := s.toHom.toMonoidHom.range) hd) hs
    rwa [inv_mul_cancel_right] at this
  obtain ⟨hr, u, hu, hu'⟩ := hR ⟨1, one_mem _, hfix⟩
  simp only [one_mul, inv_one, mul_one] at hu'
  -- The local section theorem gives a point for v. The abelian test identifies it with R.
  obtain ⟨S, ⟨hS, hvS⟩, -⟩ := (oai.pAdicSection M.p M.k M.L M.curve M.genus_ge).1 v
  have he := M.eq_of_conj_mod_commutator hr hS hu hvS ha fun g => by
    rw [hu', hv]
    exact h _ (M.range_γ.le ⟨g, rfl⟩)
  subst S
  have : CharZero M.k := charZero_of_injective_algebraMap (algebraMap ℚ_[M.p] M.k).injective
  obtain ⟨c, hc, hcuv⟩ := hu.exists_conj_of_charZero hr hvS
  refine ⟨M.ι c, M.map_ker.le ⟨c, hc, rfl⟩, fun g hg => ?_⟩
  obtain ⟨x, rfl⟩ := M.range_γ.ge hg
  simpa only [map_mul, map_inv, hu', hv] using congrArg M.ι (hcuv x)

/-- **Diagonal local marks at one prolongation of each place.** Draft Cor 9.4 (`cor:full`),
first paragraph: the local section theorem (`OpenAIInputs.pAdicSection`, with `S₀ = {2}`)
shows that the restriction of `s` to the decomposition group of each odd place is induced by
a local point. Prop 9.1 (`prop:pairtest`), through Criterion 6.1 (`crit:sc`) under (L) and
`T_ℓ Sha = 0`, shows that these local points are the diagonal family of one rational point.
Changing the local path gives a geometric conjugator on the decomposition group of a single
prolongation of each odd place. See `blueprint/PartI.md`, "Diagonal local marks".

This is the goal `exists_isRational_locallyConjugateAtOddPlaces` for one section `t` of the
point and one prolongation `γ V` of each place. The passage to all prolongations is
`GaloisSection.exists_conj_decompositionSubgroup_smul`, and to all sections of the point it is
`IsPointSection.exists_conj`. -/
theorem exists_isRational_locallyConjugateAtSomeProlongation [NumberField K]
    (oai : OpenAIInputs) (ci : ClassicalInputs) (hL : LogBound) (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (s : GaloisSection K F) :
    ∃ P : Place K F, P.IsRational ∧ ∃ t : GaloisSection K F, IsPointSection K F P t ∧
      ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
        ∃ γ : GK K F, ∃ a ∈ (pi1Res K F).ker, ∀ g ∈ decompositionSubgroup K (γ • V),
          a * t.toHom g * a⁻¹ = s.toHom g := by
  obtain ⟨P, hP, t, ht, h⟩ :=
    exists_isRational_conj_mul_inv_mem_closure_commutator oai ci hL hF hg s
  refine ⟨P, hP, t, ht, fun V hV => ⟨1, ?_⟩⟩
  obtain ⟨a, ha, hag⟩ := h V hV
  rw [one_smul]
  exact exists_conj_eq_of_conj_mul_inv_mem_closure_commutator oai ci hF hg hP ht hV ha hag

/-- **Diagonal local marks.** Draft Cor 9.4 (`cor:full`), first paragraph and application
of the local section theorem (`OpenAIInputs.pAdicSection`) with `S₀ = {2}`. Restrict to each
completion via base change of the fundamental group. The full section supplies both
projections in Prop 9.1 (`prop:pairtest`), so Criterion 6.1 (`crit:sc`) under (L) gives a
single rational point inducing all the local marks. Changing paths gives local geometric
conjugacy with any section of this point. This needs further decomposition. -/
theorem exists_isRational_locallyConjugateAtOddPlaces [NumberField K] (oai : OpenAIInputs)
    (ci : ClassicalInputs) (hL : LogBound) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (s : GaloisSection K F) :
    ∃ P : Place K F, P.IsRational ∧ ∀ t : GaloisSection K F, IsPointSection K F P t →
      s.LocallyConjugateAtOddPlaces t := by
  obtain ⟨P, hP, t, ht, h⟩ :=
    exists_isRational_locallyConjugateAtSomeProlongation oai ci hL hF hg s
  have hst : s.LocallyConjugateAtOddPlaces t := by
    intro V hV
    obtain ⟨γ, a, ha, hag⟩ := h V hV
    have := GaloisSection.exists_conj_decompositionSubgroup_smul ha hag γ⁻¹
    rwa [inv_smul_smul] at this
  refine ⟨P, hP, fun t' ht' => ?_⟩
  obtain ⟨c, hc, hct⟩ := ht.exists_conj hP ht'
  exact hst.of_conj hc hct

/-- **Restriction of the sheet classes** in draft Lemma 8.1 (`lem:avoid`), applied to the
pointed cover in Lemma 9.3 (`lem:fibre`). A conjugator at a passing place determines any
rational coboundary because the local action has no nonzero fixed vectors. Failure elsewhere
therefore gives a nonzero rational class at some prime. On the common kernel of the chosen
Tate actions, each class gives a nonzero homomorphism whose kernel has infinite index and
contains every element passing that sheet's test. -/
theorem exists_infiniteIndex_subgroups_of_sheetTests [NumberField K] (ci : ClassicalInputs)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) {P : Place K F} (hP : P.IsRational)
    {s t : GaloisSection K F} (ht : IsPointSection K F P t) (U : OpenNormalSubgroup (Pi1 K F))
    (G' : OpenSubgroup (GK K F))
    (hG' : ∀ a ∈ (pi1Res K F).ker, ∀ g ∈ G', a * t.toHom g * a⁻¹ ∈ s.pointedSubgroup U)
    (A : Set (Pi1 K F)) (hA : A.Finite) (hgeom : ∀ a : A, (a : Pi1 K F) ∈ (pi1Res K F).ker)
    (hpass : ∀ a : A, ∃ V : ValuationSubring (Kbar K F),
      Odd (ringChar (IsLocalRing.ResidueField V)) ∧ s.SheetTest t U G' a V)
    (hfail : ∀ a : A, ∃ V : ValuationSubring (Kbar K F),
      Odd (ringChar (IsLocalRing.ResidueField V)) ∧ ¬ s.SheetTest t U G' a V) :
    ∃ H : Subgroup (GK K F), H ≤ G'.toSubgroup ∧ ∀ a : A, ∃ N : Subgroup H,
      ¬ N.FiniteIndex ∧ ∀ g : H, (g : GK K F) ∈ s.sheetTestSet t U a → g ∈ N := by
  obtain ⟨T, ⟨C⟩, hfixed⟩ := exists_pointedCover_tateComparison ci hF hg s U G'
  let E (a : A) := {g : G' | (g : GK K F) ∈ s.sheetTestSet t U a}
  have hE (a : A) : T.Detected (E a) := by
    let u := (MulAut.conj (a : Pi1 K F)).toMonoidHom.comp
      (t.toHom.toMonoidHom.comp G'.toSubgroup.subtype)
    have ha := hgeom a
    have hδ (g : G') : u g * (s.toHom g)⁻¹ ∈ (pi1Res K F).ker ⊓ U.toSubgroup := by
      change (a : Pi1 K F) * t.toHom g * (a : Pi1 K F)⁻¹ * (s.toHom g)⁻¹ ∈ _
      refine Subgroup.mem_inf.mpr ⟨?_, GaloisSection.conj_mul_inv_mem_of_mem_pointedSubgroup
        ha (hG' a ha g g.property)⟩
      simp only [MonoidHom.mem_ker, map_mul, map_inv, MonoidHom.mem_ker.mp ha,
        t.pi1Res_apply, s.pi1Res_apply, inv_one, one_mul, mul_one, mul_inv_cancel]
    obtain ⟨V, hV, d, hd, htest⟩ := hpass a
    obtain ⟨W, -, hW⟩ := hfail a
    let L := {g : G' | (g : GK K F) ∈ decompositionSubgroup K V}
    refine C.detected u ?_ ?_ hδ L (E a) ⟨d, hd⟩ (hfixed V hV)
      (fun g hg => htest g hg g.property) ?_ (fun _ h => h)
    · exact s.toHom.continuous.comp continuous_subtype_val
    · exact (IsTopologicalGroup.continuous_conj (a : Pi1 K F)).comp
        (t.toHom.continuous.comp continuous_subtype_val)
    · by_contra! hall
      exact hW ⟨d, hd, fun g _ hg => hall ⟨g, hg⟩⟩
  have : Finite A := hA.to_subtype
  have : IsTopologicalGroup G' := inferInstanceAs (IsTopologicalGroup G'.toSubgroup)
  have : CompactSpace G' := isCompact_iff_compactSpace.mp G'.isClosed.isCompact
  obtain ⟨H, hH⟩ := T.exists_subgroups E hE
  -- Identify the common subgroup of G' with its image in the absolute Galois group.
  let e := H.equivMapOfInjective G'.toSubgroup.subtype G'.toSubgroup.subtype_injective
  refine ⟨H.map G'.toSubgroup.subtype, Subgroup.map_subtype_le (H := G'.toSubgroup) H,
    fun a => ?_⟩
  obtain ⟨N, hN, hmem⟩ := hH a
  refine ⟨N.comap e.symm.toMonoidHom, ?_, fun g hg => ?_⟩
  · rw [Subgroup.not_finiteIndex_iff, N.index_comap_of_surjective
      (f := e.symm.toMonoidHom) e.symm.surjective]
    exact Subgroup.not_finiteIndex_iff.mp hN
  · apply hmem (e.symm g)
    change (e (e.symm g) : GK K F) ∈ s.sheetTestSet t U a
    rwa [e.apply_symm_apply]

/-- For the pointwise test of draft Lemma 9.3, project the closed condition on `(g,d)`
along the compact factor of possible conjugators. -/
private theorem GaloisSection.isClosed_sheetTestSet [NumberField K] (s t : GaloisSection K F)
    (U : OpenNormalSubgroup (Pi1 K F)) (a : Pi1 K F) : IsClosed (s.sheetTestSet t U a) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : T2Space (GK K F) := krullTopology_t2
  have : T1Space (GK K F) := T2Space.t1Space
  have hr : Continuous (pi1Res K F) :=
    (QuotientGroup.isQuotientMap_mk (inertiaKernel K F)).continuous_iff.mpr (continuous_res K F)
  let D := (pi1Res K F).ker ⊓ U.toSubgroup
  have hD : IsClosed (D : Set (Pi1 K F)) :=
    ((isClosed_singleton (x := 1)).preimage hr).inter U.toOpenSubgroup.isClosed
  let f (p : GK K F × Pi1 K F) :=
    s.toHom p.1 * (p.2 * (a * t.toHom p.1 * a⁻¹) * p.2⁻¹)⁻¹
  have hf : Continuous f :=
    (s.toHom.continuous.comp continuous_fst).mul ((continuous_snd.mul
      ((continuous_const.mul (t.toHom.continuous.comp continuous_fst)).mul
        continuous_const)).mul continuous_snd.inv).inv
  let C := {p : GK K F × Pi1 K F | p.2 ∈ D ∧
    f p ∈ (⁅D, D⁆ : Subgroup (Pi1 K F)).topologicalClosure}
  have hC : IsClosed C := (hD.preimage continuous_snd).inter
    ((Subgroup.isClosed_topologicalClosure _).preimage hf)
  have he : s.sheetTestSet t U a = Prod.fst '' C := by
    ext g
    constructor
    · rintro ⟨d, hd, h⟩
      exact ⟨(g, d), ⟨hd, h⟩, rfl⟩
    · rintro ⟨⟨g, d⟩, ⟨hd, h⟩, rfl⟩
      exact ⟨d, hd, h⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace C hC

/-- **One abelian test holds at every odd place** (draft Lemma 9.3, `lem:fibre`: "If no test
held on all the local marks, the proof of Lemma 8.1 for one curve would give a split prime where
none holds"). If at every odd place one of the finitely many tests `y' = y_a` holds, then one of
them holds at every odd place.

Keep representatives for the sheets passing somewhere. The union of their pointwise tests
is closed and contains all of `G'` by density of the odd decomposition groups. If each failed
somewhere, restriction as in draft Lemma 8.1 (`lem:avoid`) would cover a subgroup of `G'`
by finitely many subgroups of infinite index, contradicting Neumann's lemma. -/
theorem exists_forall_conj_mem_closure_commutator [NumberField K] (ci : ClassicalInputs)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) {P : Place K F} (hP : P.IsRational)
    {s t : GaloisSection K F} (ht : IsPointSection K F P t) (U : OpenNormalSubgroup (Pi1 K F))
    (G' : OpenSubgroup (GK K F))
    (hG' : ∀ a ∈ (pi1Res K F).ker, ∀ g ∈ G', a * t.toHom g * a⁻¹ ∈ s.pointedSubgroup U)
    (h : ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
      ∃ a ∈ (pi1Res K F).ker, ∃ d ∈ (pi1Res K F).ker ⊓ U.toSubgroup,
        ∀ g ∈ decompositionSubgroup K V, g ∈ G' →
          s.toHom g * (d * (a * t.toHom g * a⁻¹) * d⁻¹)⁻¹ ∈
            (⁅(pi1Res K F).ker ⊓ U.toSubgroup, (pi1Res K F).ker ⊓ U.toSubgroup⁆ :
              Subgroup (Pi1 K F)).topologicalClosure) :
    ∃ a ∈ (pi1Res K F).ker, ∀ V : ValuationSubring (Kbar K F),
      Odd (ringChar (IsLocalRing.ResidueField V)) →
        ∃ d ∈ (pi1Res K F).ker ⊓ U.toSubgroup, ∀ g ∈ decompositionSubgroup K V, g ∈ G' →
          s.toHom g * (d * (a * t.toHom g * a⁻¹) * d⁻¹)⁻¹ ∈
            (⁅(pi1Res K F).ker ⊓ U.toSubgroup, (pi1Res K F).ker ⊓ U.toSubgroup⁆ :
              Subgroup (Pi1 K F)).topologicalClosure := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  -- Represent just the sheets passing somewhere, using the finite quotient by U.
  let B := {a : Pi1 K F | a ∈ (pi1Res K F).ker ∧ ∃ V : ValuationSubring (Kbar K F),
    Odd (ringChar (IsLocalRing.ResidueField V)) ∧ s.SheetTest t U G' a V}
  let q := QuotientGroup.mk' U.toSubgroup
  have : Finite (Pi1 K F ⧸ U.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ U.toOpenSubgroup.isOpen
  obtain ⟨A, hAB, hA, hq⟩ :=
    (q '' B).toFinite.exists_subset_finite_image_eq (Set.Subset.refl (q '' B))
  have : Finite A := hA.to_subtype
  have hlocal (V : ValuationSubring (Kbar K F))
      (hV : Odd (ringChar (IsLocalRing.ResidueField V))) : ∃ a : A, s.SheetTest t U G' a V := by
    obtain ⟨b, hb, d, hd, htest⟩ := h V hV
    have hqb : q b ∈ q '' A := by
      rw [hq]
      exact ⟨b, ⟨hb, V, hV, d, hd, htest⟩, rfl⟩
    obtain ⟨a, ha, he⟩ := hqb
    have hba : b * a⁻¹ ∈ (pi1Res K F).ker ⊓ U.toSubgroup := by
      rw [← div_eq_mul_inv]
      exact Subgroup.mem_inf.mpr ⟨(pi1Res K F).ker.div_mem hb (hAB ha).1,
        QuotientGroup.eq_iff_div_mem.mp he.symm⟩
    refine ⟨⟨a, ha⟩, d * (b * a⁻¹), mul_mem hd hba, fun g hg hg' => ?_⟩
    have heq : d * (b * a⁻¹) * (a * t.toHom g * a⁻¹) * (d * (b * a⁻¹))⁻¹ =
        d * (b * t.toHom g * b⁻¹) * d⁻¹ := by group
    rw [heq]
    exact htest g hg hg'
  -- A finite union of closed pointwise tests contains the dense intersection with G'.
  have hcover : (G' : Set (GK K F)) ⊆ ⋃ a : A, s.sheetTestSet t U a := by
    refine ((dense_odd_decomposition K (Kbar K F)).open_subset_closure_inter
      G'.isOpen).trans (closure_minimal ?_ (isClosed_iUnion_of_finite fun a =>
        s.isClosed_sheetTestSet t U a))
    rintro g ⟨hg', V, hV, hg⟩
    obtain ⟨a, d, hd, htest⟩ := hlocal V hV
    exact Set.mem_iUnion.mpr ⟨a, d, hd, htest g hg hg'⟩
  by_contra hnone
  have hfail (a : A) : ∃ V : ValuationSubring (Kbar K F),
      Odd (ringChar (IsLocalRing.ResidueField V)) ∧ ¬ s.SheetTest t U G' a V := by
    by_contra! hall
    exact hnone ⟨a, (hAB a.property).1, hall⟩
  obtain ⟨H, hH, hN⟩ := exists_infiniteIndex_subgroups_of_sheetTests ci hF hg hP ht U G' hG'
    A hA (fun a => (hAB a.property).1) (fun a => (hAB a.property).2) hfail
  choose N hindex hmem using hN
  obtain ⟨g, havoid⟩ := PartI.exists_forall_notMem_of_not_finiteIndex N hindex
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hcover (hH g.property))
  exact havoid a (hmem a g ha)

/-- **A local test determines the sheet** (draft Lemma 9.3, `lem:fibre`, the tests `y' = t`;
draft Cor 9.4, `cor:full`, second paragraph). Let `D_V ∩ G'` fix the sheets `a⁻¹ H` and
`b⁻¹ H` over `x`, and suppose the sections `a t a⁻¹` and `b t b⁻¹` of the two lifts agree on
`D_V ∩ G'` modulo `D'`, up to conjugation by `D`. Then the sheets are equal.

`D_V ∩ G'` is the absolute Galois group of a finite extension `L_w` of `K_v`, and the two
sheets are points `y_a, y_b ∈ Y(L_w)` above `x`. The difference of their geometrically abelian
sections is the Kummer class of `[y_b] - [y_a]` in `H¹(L_w, T̂ J_Y)`. The Kummer map is
injective on `J_Y(L_w)`, and the Abel map of `Y` is injective since `Y` has genus at least two
by Hurwitz. So `y_a = y_b`. -/
theorem mul_inv_mem_pointedSubgroup_of_conj_mem_closure_commutator [NumberField K]
    (ci : ClassicalInputs) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    {P : Place K F} (hP : P.IsRational) {s t : GaloisSection K F} (ht : IsPointSection K F P t)
    (U : OpenNormalSubgroup (Pi1 K F)) {V : ValuationSubring (Kbar K F)}
    (hV : Odd (ringChar (IsLocalRing.ResidueField V))) (G' : OpenSubgroup (GK K F))
    {a b : Pi1 K F} (ha : a ∈ (pi1Res K F).ker) (hb : b ∈ (pi1Res K F).ker)
    (hag : ∀ g ∈ decompositionSubgroup K V, g ∈ G' →
      a * t.toHom g * a⁻¹ ∈ s.pointedSubgroup U)
    (hbg : ∀ g ∈ decompositionSubgroup K V, g ∈ G' →
      b * t.toHom g * b⁻¹ ∈ s.pointedSubgroup U)
    (h : ∃ d ∈ (pi1Res K F).ker ⊓ U.toSubgroup, ∀ g ∈ decompositionSubgroup K V, g ∈ G' →
      b * t.toHom g * b⁻¹ * (d * (a * t.toHom g * a⁻¹) * d⁻¹)⁻¹ ∈
        (⁅(pi1Res K F).ker ⊓ U.toSubgroup, (pi1Res K F).ker ⊓ U.toSubgroup⁆ :
          Subgroup (Pi1 K F)).topologicalClosure) :
    b * a⁻¹ ∈ s.pointedSubgroup U := by
  obtain ⟨M, -, R, hR, hpt⟩ := exists_local_cover hF hg hP s ht U hV G'
  let B := decompositionSubgroup K V ⊓ G'.toSubgroup
  let x : t.FixedSheet B (s.pointedSubgroup U) := ⟨a, ha, fun g hg => hag g hg.1 hg.2⟩
  let y : t.FixedSheet B (s.pointedSubgroup U) := ⟨b, hb, fun g hg => hbg g hg.1 hg.2⟩
  obtain ⟨hx, u, hu, hu'⟩ := hpt x
  obtain ⟨hy, v, hv, hv'⟩ := hpt y
  obtain ⟨d, hd, hdg⟩ := h
  refine hR x y (M.eq_of_conj_mod_commutator hx hy hu hv hd fun g => ?_)
  rw [hu', hv']
  have hγ : M.γ g ∈ B := M.range_γ.le ⟨g, rfl⟩
  have hi := inv_mem (hdg _ hγ.1 hγ.2)
  rw [mul_inv_rev, inv_inv] at hi
  exact hi

/-- **The fixed sheet at the odd places** (draft Lemma 9.3, `lem:fibre`, first part of the
proof). Let `Y` be the cover pointed by `s` with group `H = s.pointedSubgroup U`, and `x` the
point of the rational place `P`, with path given by `t`. The sheets of `Y` over `x` are the
cosets `a⁻¹ H` with `a` geometric, and `a⁻¹ H` is fixed by a subgroup `D` of `G_K` exactly
when `a t(g) a⁻¹ ∈ H` for `g ∈ D`. At an odd place, the local conjugator of `hloc` gives the
fixed sheet `b⁻¹ H` of a local lift `y_v` inducing the restriction of `s` on `Y`
(draft Cor 9.4, `cor:full`, second paragraph). By the Abel embedding of `Y` and Lemma 8.1
(`lem:avoid`), one geometric point of the fibre equals `y_v` at every odd place, so its
sheet is fixed by every decomposition group at an odd place.

The draft then descends this point to `K`; here that step is
`eq_top_of_decompositionSubgroup_le`. -/
theorem exists_fixedSheet_at_oddPlaces [NumberField K] (ci : ClassicalInputs)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) {P : Place K F} (hP : P.IsRational)
    {s t : GaloisSection K F} (ht : IsPointSection K F P t)
    (hloc : s.LocallyConjugateAtOddPlaces t) (U : OpenNormalSubgroup (Pi1 K F)) :
    ∃ a ∈ (pi1Res K F).ker, ∀ V : ValuationSubring (Kbar K F),
      Odd (ringChar (IsLocalRing.ResidueField V)) →
        ∀ g ∈ decompositionSubgroup K V, a * t.toHom g * a⁻¹ ∈ s.pointedSubgroup U := by
  have hsH (g : GK K F) : s.toHom g ∈ s.pointedSubgroup U :=
    le_sup_right (a := (pi1Res K F).ker ⊓ U.toSubgroup) ⟨g, rfl⟩
  -- an open subgroup fixing every sheet over the point
  let G' : OpenSubgroup (GK K F) :=
    U.toOpenSubgroup.comap t.toHom.toMonoidHom t.toHom.continuous ⊓
      U.toOpenSubgroup.comap s.toHom.toMonoidHom s.toHom.continuous
  have hG' : ∀ a ∈ (pi1Res K F).ker, ∀ g ∈ G', a * t.toHom g * a⁻¹ ∈ s.pointedSubgroup U := by
    intro a ha g hg
    obtain ⟨htg, hsg⟩ := hg
    change t.toHom g ∈ U at htg
    change s.toHom g ∈ U at hsg
    have hx : a * t.toHom g * a⁻¹ * (s.toHom g)⁻¹ ∈ (pi1Res K F).ker ⊓ U.toSubgroup := by
      refine Subgroup.mem_inf.mpr ⟨?_,
        Subgroup.mul_mem _ (U.isNormal'.conj_mem _ htg a) (Subgroup.inv_mem _ hsg)⟩
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv,
        MonoidHom.mem_ker.mp ha, t.pi1Res_apply, s.pi1Res_apply]
      group
    have := mul_mem (le_sup_left (b := s.toHom.toMonoidHom.range) hx) (hsH g)
    rwa [inv_mul_cancel_right] at this
  -- at each odd place the sheet of the local conjugator passes the test
  obtain ⟨a, ha, hcob⟩ := exists_forall_conj_mem_closure_commutator ci hF hg hP ht U G' hG'
    fun V hV => by
      obtain ⟨b, hb, hbg⟩ := hloc V hV
      refine ⟨b, hb, 1, one_mem _, fun g hg _ => ?_⟩
      rw [one_mul, inv_one, mul_one, hbg g hg, mul_inv_cancel]
      exact one_mem _
  refine ⟨a, ha, fun V hV x hx => ?_⟩
  obtain ⟨b, hb, hbg⟩ := hloc V hV
  obtain ⟨d, hd, hdg⟩ := hcob V hV
  have hba : b * a⁻¹ ∈ s.pointedSubgroup U :=
    mul_inv_mem_pointedSubgroup_of_conj_mem_closure_commutator ci hF hg hP ht U hV G' ha hb
      (fun g _ hg' => hG' a ha g hg') (fun g hg _ => by rw [hbg g hg]; exact hsH g)
      ⟨d, hd, fun g hg hg' => by rw [hbg g hg]; exact hdg g hg hg'⟩
  have he : a * t.toHom x * a⁻¹ = (b * a⁻¹)⁻¹ * (b * t.toHom x * b⁻¹) * (b * a⁻¹) := by group
  rw [he, hbg x hx]
  exact mul_mem (mul_mem (inv_mem hba) (hsH x)) hba

section OddPlaces

open IsLocalRing Polynomial
open scoped _root_.NumberField

private theorem natCast_residue_eq_zero_iff {L : Type*} [Field L] (V : ValuationSubring L) (n : ℕ) :
    (n : ResidueField V) = 0 ↔ V.valuation (n : L) < 1 := by
  rw [← map_natCast (residue V), residue_eq_zero_iff, valuation_lt_one_iff]
  simp

private theorem ringChar_residueField_smul {L G : Type*} [Field L] [Group G] [MulSemiringAction G L]
    (g : G) (V : ValuationSubring L) :
    ringChar (ResidueField (g • V : ValuationSubring L)) = ringChar (ResidueField V) := by
  have : CharP (ResidueField (g • V : ValuationSubring L)) (ringChar (ResidueField V)) :=
    ⟨fun n => by
    rw [natCast_residue_eq_zero_iff, smul_valuation_lt_one_iff,
      show g⁻¹ • (n : L) = n from map_natCast (MulSemiringAction.toRingHom G L g⁻¹) n,
      ← natCast_residue_eq_zero_iff, ringChar.spec]⟩
  exact ringChar.eq _ _

/-- A prime `Q` of a domain `R ⊆ L` is the center of a valuation subring of `L`. -/
private theorem exists_valuationSubring_center {R L : Type*} [CommRing R] [IsDomain R] [Field L]
    (ι : R →+* L) (hι : Function.Injective ι) (Q : Ideal R) [Q.IsPrime] :
    ∃ V : ValuationSubring L, (∀ y, ι y ∈ V) ∧ ∀ y, V.valuation (ι y) < 1 ↔ y ∈ Q := by
  exact PartI.exists_valuationSubring_center ι hι Q

/-- A valuation subring centered at a nonzero prime not containing `2` has odd residue
characteristic. -/
private theorem odd_ringChar_of_center {R L : Type*} [CommRing R] [Field L] (ι : R →+* L)
    (V : ValuationSubring L) (Q : Ideal R) (hQ : ∀ y, V.valuation (ι y) < 1 ↔ y ∈ Q)
    {m : ℕ} (hm : m ≠ 0) (hmQ : (m : R) ∈ Q) (h2 : (2 : R) ∉ Q) :
    Odd (ringChar (ResidueField V)) := by
  have hm' : (m : ResidueField V) = 0 := by
    rw [natCast_residue_eq_zero_iff, ← map_natCast ι, hQ]
    exact hmQ
  have h2' : ((2 : ℕ) : ResidueField V) ≠ 0 := by
    rw [Ne, natCast_residue_eq_zero_iff, ← map_natCast ι, hQ]
    exact_mod_cast h2
  have hp0 : ringChar (ResidueField V) ≠ 0 := fun h => hm (by
    have := (ringChar.spec (ResidueField V) m).mp hm'
    rwa [h, zero_dvd_iff] at this)
  have hp : (ringChar (ResidueField V)).Prime :=
    (CharP.char_is_prime_or_zero (ResidueField V) _).resolve_right hp0
  refine hp.odd_of_ne_two fun h => h2' ?_
  rw [ringChar.spec, h]

/-- For `x ∈ K̄`, the map `σ ↦ σ x` on `G_K` is locally constant. -/
private theorem isLocallyConstant_apply_Kbar (x : Kbar K F) :
    IsLocallyConstant fun σ : GK K F => σ x := by
  have : Algebra.IsIntegral K (Kbar K F) := Algebra.IsAlgebraic.isIntegral
  refine IsLocallyConstant.iff_isOpen_fiber.mpr fun y => isOpen_iff_forall_mem_open.mpr ?_
  intro σ hσ
  refine ⟨(σ⁻¹ * ·) ⁻¹' MulAction.stabilizer (GK K F) x, ?_,
    (stabilizer_isOpen_of_isIntegral x).preimage (continuous_const.mul continuous_id), ?_⟩
  · intro τ hτ
    have hτ' : (σ⁻¹ * τ) x = x := hτ
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hσ ⊢
    calc τ x = σ ((σ⁻¹ * τ) x) := by
          rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
      _ = y := by rw [hτ', hσ]
  · change σ⁻¹ * σ ∈ MulAction.stabilizer _ x
    rw [inv_mul_cancel]
    exact one_mem _

/-- **Odd primes of a finite Galois subextension have trivial decomposition groups.** Let
`E ⊆ K̄` be finite Galois over `K` such that `Gal(K̄/E)` contains the decomposition group of
every place of `K̄` of odd residue characteristic. Then an element of `Gal(E/K)` fixing a
nonzero prime `Q` of `𝓞 E` with `2 ∉ Q` is trivial. Extend `Q` to a place `V` of `K̄`, lift
the element to `G_K`, and correct the lift by `Gal(K̄/E)` so that it fixes the center of `V`
on the ring of elements integral at every place
(`Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite`). It then fixes `V`
(`le_of_forall_valuation_lt_one_iff`), so it lies in `Gal(K̄/E)`. -/
private theorem eq_one_of_smul_eq [NumberField K] {E : IntermediateField K (Kbar K F)}
    [FiniteDimensional K E] [IsGalois K E]
    (hD : ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (ResidueField V)) →
      decompositionSubgroup K V ≤ E.fixingSubgroup)
    (Q : Ideal (𝓞 E)) [Q.IsPrime] (hQ0 : Q ≠ ⊥) (h2 : (2 : 𝓞 E) ∉ Q) (σ : Gal(E/K))
    (hσ : σ • Q = Q) : σ = 1 := by
  classical
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have : CharZero (Kbar K F) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : Algebra.IsAlgebraic ℚ (Kbar K F) := Algebra.IsAlgebraic.trans ℚ K (Kbar K F)
  have : NumberField E := NumberField.of_module_finite K E
  let ι : 𝓞 E →+* Kbar K F := E.val.toRingHom.comp (algebraMap (𝓞 E) E)
  have hι : Function.Injective ι := E.val.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 E) E)
  obtain ⟨V, -, hVQ⟩ := exists_valuationSubring_center ι hι Q
  have hodd := odd_ringChar_of_center ι V Q hVQ
    (fun h => hQ0 (Ideal.absNorm_eq_zero_iff.mp h)) (Ideal.absNorm_mem Q) h2
  set τ₀ : GK K F := σ.liftNormal (Kbar K F)
  have hτ₀ : ∀ e : E, τ₀ (e : Kbar K F) = (σ e : Kbar K F) := fun e =>
    AlgEquiv.liftNormal_commutes σ (Kbar K F) e
  have hτ₀' : ∀ e : E, τ₀⁻¹ (e : Kbar K F) = (σ⁻¹ e : Kbar K F) := fun e => by
    rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, hτ₀, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
  -- the profinite group `Gal(K̄/E)` acting on the integral elements
  set H := E.fixingSubgroup
  set B := allIntegers (Kbar K F)
  let A : Subring B := E.toSubalgebra.toSubring.comap B.subtype
  have : CompactSpace H :=
    isCompact_iff_compactSpace.mp (InfiniteGalois.fixingSubgroup_isClosed E).isCompact
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have : ContinuousSMul H B := ⟨continuous_prod_of_discrete_right.mpr fun b =>
    (IsLocallyConstant.desc (fun g : H => g • b) Subtype.val
      ((isLocallyConstant_apply_Kbar (b : Kbar K F)).comp_continuous continuous_subtype_val)
      Subtype.val_injective).continuous⟩
  have hfix : ∀ g : H, ∀ x ∈ E, (g : GK K F) x = x := fun g =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp g.2
  have : SMulCommClass H A B := ⟨fun g a b => Subtype.ext <| by
    change (g : GK K F) ((a : Kbar K F) * b) = (a : Kbar K F) * (g : GK K F) b
    rw [map_mul, hfix g ((a : B) : Kbar K F) a.2]⟩
  have : Algebra.IsInvariant A B H := ⟨fun b hb => by
    have hbE : (b : Kbar K F) ∈ E := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup E]
      exact fun g => congrArg Subtype.val (hb g)
    exact ⟨⟨b, hbE⟩, rfl⟩⟩
  -- the centers of `V` and `τ₀ • V` on `B` lie over the same prime of `A`
  have hunder : (centerIdeal (τ₀ • V)).under A = (centerIdeal V).under A := by
    ext a
    rw [Ideal.under_def, Ideal.mem_comap, Ideal.under_def, Ideal.mem_comap, mem_centerIdeal,
      mem_centerIdeal, smul_valuation_lt_one_iff]
    have haE : ((a : B) : Kbar K F) ∈ E := a.2
    let y : 𝓞 E := ⟨⟨_, haE⟩, (isIntegral_algHom_iff E.val.toRingHom.toIntAlgHom E.val.injective).mp
      (isIntegral_of_mem_allIntegers (a : B).2)⟩
    have hy : ι y = ((a : B) : Kbar K F) := rfl
    have hy' : τ₀⁻¹ • ((a : B) : Kbar K F) = ι (σ⁻¹ • y) := hτ₀' ⟨_, haE⟩
    change V.valuation (τ₀⁻¹ • ((a : B) : Kbar K F)) < 1 ↔ V.valuation ((a : B) : Kbar K F) < 1
    rw [hy', ← hy, hVQ, hVQ, ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, hσ]
  obtain ⟨h, hh⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := A)
    (G := H) (centerIdeal (τ₀ • V)) (centerIdeal V) hunder
  set τ : GK K F := (h : GK K F) * τ₀
  have hc : ∀ b : Kbar K F, (∀ U : ValuationSubring (Kbar K F), b ∈ U) →
      (V.valuation b < 1 ↔ (τ • V).valuation b < 1) := by
    intro b hb
    rw [mul_smul, smul_valuation_lt_one_iff]
    have h1 := mem_centerIdeal V ⟨b, hb⟩
    have h2 := mem_centerIdeal (τ₀ • V) (h⁻¹ • ⟨b, hb⟩)
    rw [hh, Ideal.mem_pointwise_smul_iff_inv_smul_mem] at h1
    rw [← h1, h2]
    rfl
  have hτV : τ • V = V := le_antisymm
    (le_of_forall_valuation_lt_one_iff fun b hb => (hc b hb).symm)
    (le_of_forall_valuation_lt_one_iff hc)
  have hτH : τ ∈ H := hD V hodd hτV
  refine AlgEquiv.ext fun e => Subtype.ext ?_
  have h1 := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hτH e e.2
  change (h : GK K F) (τ₀ e) = e at h1
  rw [hτ₀, hfix h _ (σ e).2] at h1
  exact h1

/-- Decomposition groups of the odd places lie in the normal core: the conjugate of `D_V` by
`b` is `D_{b V}`, and `b V` again has odd residue characteristic. -/
private theorem decompositionSubgroup_le_normalCore {S : Subgroup (GK K F)}
    (h : ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
      decompositionSubgroup K V ≤ S)
    (V : ValuationSubring (Kbar K F)) (hV : Odd (ringChar (IsLocalRing.ResidueField V))) :
    decompositionSubgroup K V ≤ S.normalCore := fun g hg b => by
  refine h (b • V) (by rwa [ringChar_residueField_smul]) ?_
  change (b * g * b⁻¹) • (b • V) = b • V
  rw [smul_smul, inv_mul_cancel_right, mul_smul, MulAction.mem_stabilizer_iff.mp hg]

end OddPlaces

/-- **Decomposition groups at the odd places generate `G_K`.** An open subgroup of `G_K`
containing the decomposition group of every place of `K̄` of odd residue characteristic is
everything. Its fixed field `M` is finite over `K`, and the Galois closure of `M` is split
completely at every odd place of `K`; by the Chebotarev density theorem it is `K`. This
replaces the descent in the last two sentences of the proof of Lemma 9.3 (`lem:fibre`); the
draft uses the Chebotarev theorem in the proof of Lemma 8.1 (`lem:avoid`). -/
theorem eq_top_of_decompositionSubgroup_le [NumberField K] {S : Subgroup (GK K F)}
    (hS : IsOpen (S : Set (GK K F)))
    (h : ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
      decompositionSubgroup K V ≤ S) : S = ⊤ := by
  classical
  -- the normal core `N` of `S` is open; its fixed field `E` is finite Galois over `K`
  have : Finite (GK K F ⧸ S) := Subgroup.quotient_finite_of_isOpen S hS
  have : S.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  set N := S.normalCore
  have hNc : IsClosed (N : Set (GK K F)) :=
    S.normalCore_isClosed (Subgroup.isClosed_of_isOpen S hS)
  have hNo : IsOpen (N : Set (GK K F)) := Subgroup.isOpen_of_isClosed_of_finiteIndex _ hNc
  set E := IntermediateField.fixedField N
  have hEN : E.fixingSubgroup = N := InfiniteGalois.fixingSubgroup_fixedField ⟨N, hNc⟩
  have : FiniteDimensional K E :=
    (InfiniteGalois.isOpen_iff_finite E).mp (by rw [hEN]; exact hNo)
  have : IsGalois K E :=
    (InfiniteGalois.normal_iff_isGalois E).mp (by rw [hEN]; infer_instance)
  have : NumberField E := NumberField.of_module_finite K E
  have hD : ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
      decompositionSubgroup K V ≤ E.fixingSubgroup := fun V hV =>
    hEN ▸ decompositionSubgroup_le_normalCore h V hV
  -- every odd prime of `E` splits completely, so `E = K`
  have h1 : Module.finrank K E = 1 :=
    NumberField.finrank_eq_one_of_stabilizer_trivial fun Q hQ hQ0 h2 σ hσ =>
      eq_one_of_smul_eq hD Q hQ0 h2 σ hσ
  have hE : E = ⊥ := IntermediateField.finrank_eq_one_iff.mp h1
  rw [_root_.eq_top_iff]
  calc ⊤ = E.fixingSubgroup := by rw [hE, IntermediateField.fixingSubgroup_bot]
    _ = N := hEN
    _ ≤ S := S.normalCore_le

/-- **A fixed sheet on one pointed cover.** Draft Cor 9.4 (`cor:full`), full group case.
For `H = s.pointedSubgroup U`, a local conjugator `b` gives a fixed sheet `b⁻¹H` over the
point. Lifting the path identifies the local section on the cover. Apply Lemma 9.3
(`lem:fibre`) to the geometrically abelian section on that cover to obtain a rational
sheet `a⁻¹H`. This needs further decomposition. -/
theorem exists_fixedSheet_of_locallyConjugateAtOddPlaces [NumberField K] (ci : ClassicalInputs)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) {P : Place K F} (hP : P.IsRational)
    {s t : GaloisSection K F} (ht : IsPointSection K F P t)
    (hloc : s.LocallyConjugateAtOddPlaces t) (U : OpenNormalSubgroup (Pi1 K F)) :
    ∃ a ∈ (pi1Res K F).ker, ∀ g, a * t.toHom g * a⁻¹ ∈ s.pointedSubgroup U := by
  obtain ⟨a, ha, hV⟩ := exists_fixedSheet_at_oddPlaces ci hF hg hP ht hloc U
  let S : Subgroup (GK K F) := (s.pointedSubgroup U).comap
    ((MulAut.conj a).toMonoidHom.comp t.toHom.toMonoidHom)
  have hmem : ∀ g, g ∈ S ↔ a * t.toHom g * a⁻¹ ∈ s.pointedSubgroup U := fun _ => Iff.rfl
  let T : OpenSubgroup (GK K F) :=
    U.toOpenSubgroup.comap t.toHom.toMonoidHom t.toHom.continuous ⊓
      U.toOpenSubgroup.comap s.toHom.toMonoidHom s.toHom.continuous
  have hTS : (T : Subgroup (GK K F)) ≤ S := by
    intro g hg
    obtain ⟨htg, hsg⟩ := hg
    change t.toHom g ∈ U at htg
    change s.toHom g ∈ U at hsg
    rw [hmem]
    have hx : a * t.toHom g * a⁻¹ * (s.toHom g)⁻¹ ∈ (pi1Res K F).ker ⊓ U.toSubgroup := by
      refine Subgroup.mem_inf.mpr ⟨?_,
        Subgroup.mul_mem _ (U.isNormal'.conj_mem _ htg a) (Subgroup.inv_mem _ hsg)⟩
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv,
        MonoidHom.mem_ker.mp ha, t.pi1Res_apply, s.pi1Res_apply]
      group
    have hs : s.toHom g ∈ s.pointedSubgroup U :=
      le_sup_right (a := (pi1Res K F).ker ⊓ U.toSubgroup) ⟨g, rfl⟩
    have := mul_mem (le_sup_left (b := s.toHom.toMonoidHom.range) hx) hs
    rwa [inv_mul_cancel_right] at this
  have hStop : S = ⊤ := eq_top_of_decompositionSubgroup_le
    (Subgroup.isOpen_mono hTS T.isOpen) fun V hodd g hg => (hmem g).mpr (hV V hodd g hg)
  exact ⟨a, ha, fun g => (hmem g).mp (hStop ▸ Subgroup.mem_top g)⟩

private theorem eq_one_of_mem_openNormalSubgroups_quotient {A : Type} [Group A]
    [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [TotallyDisconnectedSpace A]
    {N : Subgroup A} [N.Normal] (hN : IsClosed (N : Set A)) {x : A ⧸ N}
    (hx : ∀ U : OpenNormalSubgroup (A ⧸ N), x ∈ U) : x = 1 := by
  by_contra h
  have : T1Space (A ⧸ N) := QuotientGroup.t1Space_iff.mpr hN
  let q := QuotientGroup.mk' N
  have hq : Continuous q := QuotientGroup.continuous_mk
  have hopen : IsOpen (q ⁻¹' {x}ᶜ) := isClosed_singleton.isOpen_compl.preimage hq
  have hone : 1 ∈ q ⁻¹' {x}ᶜ := by
    rw [Set.mem_preimage, map_one]
    exact Ne.symm h
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hopen hone
  let U : OpenNormalSubgroup (A ⧸ N) :=
    { toSubgroup := V.toSubgroup.map q
      isOpen' := QuotientGroup.isOpenMap_coe _ V.toOpenSubgroup.isOpen
      isNormal' := V.isNormal'.map q (QuotientGroup.mk'_surjective N) }
  obtain ⟨y, hy, he⟩ := hx U
  exact hV hy he

/-- **Compactness in draft Cor 9.4** (`cor:full`). Simultaneous conjugacy modulo each
open normal subgroup gives one geometric conjugator for the two sections. -/
theorem GaloisSection.exists_conjugator_of_forall_openNormalSubgroup [NumberField K]
    {s t : GaloisSection K F} (h : ∀ U : OpenNormalSubgroup (Pi1 K F),
      ∃ a ∈ (pi1Res K F).ker, ∀ g, a * t.toHom g * a⁻¹ * (s.toHom g)⁻¹ ∈ U) :
    ∃ a ∈ (pi1Res K F).ker, ∀ g, a * t.toHom g * a⁻¹ = s.toHom g := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : T2Space (GK K F) := krullTopology_t2
  have : T1Space (GK K F) := T2Space.t1Space
  have hr : Continuous (pi1Res K F) :=
    (QuotientGroup.isQuotientMap_mk (inertiaKernel K F)).continuous_iff.mpr (continuous_res K F)
  let C (U : OpenNormalSubgroup (Pi1 K F)) : Set (Pi1 K F) :=
    {a | a ∈ (pi1Res K F).ker ∧ ∀ g, a * t.toHom g * a⁻¹ * (s.toHom g)⁻¹ ∈ U}
  have hclosed (U) : IsClosed (C U) := by
    simp only [C, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter ((isClosed_singleton (x := 1)).preimage hr) (isClosed_iInter fun g => ?_)
    have hc : Continuous fun a : Pi1 K F => a * t.toHom g * a⁻¹ * (s.toHom g)⁻¹ :=
      ((continuous_id.mul continuous_const).mul continuous_id.inv).mul continuous_const
    exact U.toOpenSubgroup.isClosed.preimage hc
  have hdir : Directed (· ⊇ ·) C := fun U V =>
    ⟨U ⊓ V, fun _ ha => ⟨ha.1, fun g => (ha.2 g).1⟩, fun _ ha => ⟨ha.1, fun g => (ha.2 g).2⟩⟩
  let top : OpenNormalSubgroup (Pi1 K F) := { toSubgroup := ⊤, isOpen' := isOpen_univ }
  have : Nonempty (OpenNormalSubgroup (Pi1 K F)) := ⟨top⟩
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C hdir h (fun U => (hclosed U).isCompact) hclosed
  refine ⟨a, (Set.mem_iInter.mp ha top).1, fun g => mul_inv_eq_one.mp ?_⟩
  exact eq_one_of_mem_openNormalSubgroups_quotient (N := inertiaKernel K F)
    (Subgroup.isClosed_topologicalClosure _) fun U => (Set.mem_iInter.mp ha U).2 g

end Surjectivity

/-- **Surjectivity of the point map** (the heart of Part I). Every Galois section is a point
section of some rational place. Draft Cor 9.4 (`cor:full`) for the full group: the local
section theorem (`OpenAIInputs.pAdicSection`) shows that the section is induced by local points
at the places away from `S₀ = {2}`; Prop 9.1 (`prop:pairtest`), through Criterion 6.1
(`crit:sc`) and hence (L), shows that this family of local points is the diagonal family of a
rational point `x`; Lemma 9.3 (`lem:fibre`) on characteristic covers and compactness give that
the section is the point section of `x`. -/
theorem exists_isRational_pointSection (oai : OpenAIInputs) (ci : ClassicalInputs)
    (hL : LogBound) (K : Type) [Field K] [NumberField K] (F : Type) [Field F] [Algebra K F]
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (s : GaloisSection K F) :
    ∃ P : Place K F, P.IsRational ∧ IsPointSection K F P s := by
  obtain ⟨P, hP, hlocal⟩ := exists_isRational_locallyConjugateAtOddPlaces oai ci hL hF hg s
  obtain ⟨t, ht⟩ := exists_pointSection K F hP
  have hsheet := exists_fixedSheet_of_locallyConjugateAtOddPlaces ci hF hg hP ht (hlocal t ht)
  refine ⟨P, hP, ?_⟩
  obtain ⟨a, _, ha⟩ := GaloisSection.exists_conjugator_of_forall_openNormalSubgroup
      (s := s) (t := t) fun U => by
    obtain ⟨b, hb, hbg⟩ := hsheet U
    exact ⟨b, hb, fun g => GaloisSection.conj_mul_inv_mem_of_mem_pointedSubgroup hb (hbg g)⟩
  exact ht.of_conjugate ha

/-- Part I of the draft: the section conjecture over number fields follows from (L) and the
openai/math and standard inputs. -/
theorem section_conjecture_of_logBound (oai : OpenAIInputs) (ci : ClassicalInputs) (hL : LogBound)
    (K : Type) [Field K] [NumberField K] (F : Type) [Field F] [Algebra K F]
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) : SectionConjectureFor K F := by
  refine ⟨fun s => ?_, fun P hP => exists_pointSection_of_isRational K F hF P hP⟩
  obtain ⟨P, hP, hsP⟩ := exists_isRational_pointSection oai ci hL K F hF hg s
  exact ⟨P, ⟨hP, hsP⟩, fun Q ⟨hQ, hsQ⟩ =>
    (pointSection_injective ci K F hF hg s P Q hP hQ hsP hsQ).symm⟩

end SectionConjecture
