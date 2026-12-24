/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import SectionConjecture.Ported.TauCeti.Lattice.Comparison
import SectionConjecture.Ported.TauCeti.Artin.PermutationOps
import TauCeti.NumberTheory.LocalField.GaloisAction
import TauCeti.NumberTheory.LocalField.IntegerRing.Padic
import TauCeti.NumberTheory.LocalField.NormalBasis
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic

/-!
# Lattice defect of the integers of a local field

Adapted from the indicated files in TauCetiProject/TauCeti at
commit `60d20a3f9e61779462285003ca03dae654693043`.
-/

noncomputable section

open scoped Pointwise

/-! Source: `TauCeti/RingTheory/DiscreteValuationRing/Basic.lean`. -/

namespace TauCeti

/-- A discrete valuation ring with finite residue field has finite quotients by nonzero ideals. -/
instance discreteValuationRing_hasFiniteQuotients (S : Type*) [CommRing S]
    [IsDomain S] [IsDiscreteValuationRing S] [Finite (IsLocalRing.ResidueField S)] :
    Ring.HasFiniteQuotients S where
  finiteQuotient {I} hI := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible S
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hϖ
    rw [hn, ← Ideal.span_singleton_pow, ← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ]
    infer_instance

end TauCeti

/-! Source: `TauCeti/RingTheory/Subring/Torsion.lean`. -/

namespace Subring

/-- A subring of a ring without zero divisors has no `n`-torsion when `n` is nonzero in the
ambient ring. -/
instance subsingleton_torsionBy {R : Type*} [Ring R] [NoZeroDivisors R] (S : Subring R)
    (n : ℕ) [NeZero (n : R)] : Subsingleton (Submodule.torsionBy ℤ S (n : ℤ)) := by
  have hn : (n : S) ≠ 0 := fun h ↦ NeZero.ne (n : R) (congrArg Subtype.val h)
  rw [Submodule.subsingleton_iff_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  simpa only [Submodule.mem_torsionBy_iff, natCast_zsmul, nsmul_eq_mul, mul_eq_zero, hn,
    false_or] using hx

/-- The additive reduction of a subring with finite quotients modulo `n` is finite when `n` is
nonzero in the ambient ring. -/
instance finite_quotSMulTop {R : Type*} [CommRing R] (S : Subring R)
    [Ring.HasFiniteQuotients S] (n : ℕ) [NeZero (n : R)] :
    Finite (QuotSMulTop (n : ℤ) S) := by
  have hn : (n : S) ≠ 0 := fun h ↦ NeZero.ne (n : R) (congrArg Subtype.val h)
  have : Finite (S ⧸ Ideal.span {(n : S)}) :=
    Ring.HasFiniteQuotients.finiteQuotient (Ideal.span_singleton_eq_bot.not.mpr hn)
  have h : (n : ℤ) • (⊤ : Submodule ℤ S) = (Ideal.span {(n : S)}).restrictScalars ℤ := by
    rw [← Submodule.restrictScalars_top (S := ℤ) (R := S), ← element_smul_restrictScalars]
    simp [← Submodule.ideal_span_singleton_smul]
  rw [QuotSMulTop, h]
  exact Finite.of_equiv _ (Submodule.Quotient.restrictScalarsEquiv ℤ _).toEquiv.symm

end Subring

/-! Source: `TauCeti/NumberTheory/LocalField/IntegerRing/LatticeDefect.lean`. -/

open Function ValuativeRel IsNonarchimedeanLocalField Module
open scoped Pointwise

namespace TauCeti

section Galois

attribute [local instance] Finsupp.comapSMul Finsupp.comapMulAction Finsupp.comapDistribMulAction

variable (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
  [IsGalois K L]

variable (k : Type) [CommRing k] (p : ℕ) [Fact p.Prime] [CharP k p] [FinitePadicExtension K p]
  [NeZero (p : L)]

/-- **The lattice defect of the ring of integers**: for a finite Galois extension `L/K` of
nonarchimedean local fields, with `K/ℚ_p` finite, the `p`-defect of `𝒪[L]` in `G₀(k[Gal(L/K)])` is
`[K : ℚ_p] · [k[G]]`, for `k` of characteristic `p`. The instance `NeZero (p : L)`, which holds
since `L` has characteristic zero, is what makes the defect of `𝒪[L]` defined. -/
theorem latticeDefect_integerRing_eq_finrank_smul :
    latticeDefect k (L ≃ₐ[K] L) p 𝒪[L] =
      finrank ℚ_[p] K • permK0 k (L ≃ₐ[K] L) (L ≃ₐ[K] L) := by
  classical
  set d := finrank ℚ_[p] K
  -- `θ ∈ 𝒪[L]` whose conjugates form a `K`-basis of `L`, and whose orbit spans a lattice
  obtain ⟨θ, hθ⟩ := exists_linearIndependent_algEquiv_apply_integerRing K L
  obtain ⟨n, hn⟩ := exists_pow_maximalIdeal_le_span_orbit hθ
  -- `𝒪[K]` and `𝒪[L]` as `ℤ_p`-algebras, through `𝒪[ℚ_p] ≃ ℤ_p` and `𝒪[K] → 𝒪[L]`
  let : Algebra ℤ_[p] 𝒪[K] :=
    ((algebraMap 𝒪[ℚ_[p]] 𝒪[K]).comp (Padic.integerRingEquiv p).symm.toRingHom).toAlgebra
  let : Algebra ℤ_[p] 𝒪[L] := ((algebraMap 𝒪[K] 𝒪[L]).comp (algebraMap ℤ_[p] 𝒪[K])).toAlgebra
  have : IsScalarTower ℤ_[p] 𝒪[K] 𝒪[L] := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Nontrivial 𝒪[ℚ_[p]] :=
    (Padic.integerRingEquiv p).toEquiv.nontrivial
  have : IsNoetherianRing 𝒪[ℚ_[p]] :=
    isNoetherianRing_of_ringEquiv ℤ_[p] (Padic.integerRingEquiv p).symm
  have : StrongRankCondition 𝒪[ℚ_[p]] := IsNoetherianRing.strongRankCondition 𝒪[ℚ_[p]]
  let b : Basis (Fin d) ℤ_[p] 𝒪[K] :=
    (Module.finBasisOfFinrankEq 𝒪[ℚ_[p]] 𝒪[K] (finrank_integerRing ℚ_[p] K)).mapCoeffs
      (Padic.integerRingEquiv p) fun c x ↦ by
        rw [Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
          RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.symm_apply_apply]
  -- the lattice `∑_{j,σ} ℤ_p b_j σθ = ∑_σ 𝒪[K] σθ`, free over `ℤ_p[G]`
  let e : (Σ _ : Fin d, L ≃ₐ[K] L) → 𝒪[L] := fun x ↦ b x.1 • x.2 • θ
  have he : LinearIndependent ℤ_[p] e :=
    (linearIndependent_smul b.linearIndependent (linearIndependent_smul_integerRing hθ)).comp
      (Equiv.sigmaEquivProd _ _) (Equiv.injective _)
  let ψ : ((Σ _ : Fin d, L ≃ₐ[K] L) →₀ ℤ_[p]) →+[L ≃ₐ[K] L] 𝒪[L] :=
    { (Finsupp.linearCombination ℤ_[p] e).toAddMonoidHom with
      map_smul' g f := by
        -- the underlying function of `ψ` is `Finsupp.linearCombination ℤ_[p] e`
        change Finsupp.linearCombination ℤ_[p] e (g • f) = g • Finsupp.linearCombination ℤ_[p] e f
        induction f using Finsupp.induction_linear with
        | zero => rw [smul_zero, map_zero, smul_zero]
        | add f₁ f₂ h₁ h₂ =>
          rw [smul_add, map_add, map_add, h₁, h₂]
          exact (smul_add (A := 𝒪[L]) g _ _).symm
        | single x c =>
          obtain ⟨j, σ⟩ := x
          rw [Finsupp.comapSMul_single, Finsupp.linearCombination_single,
            Finsupp.linearCombination_single, ← algebraMap_smul 𝒪[K] c,
            ← algebraMap_smul 𝒪[K] c (e _), smul_comm g (algebraMap ℤ_[p] 𝒪[K] c)]
          -- unfold `e` at `g • ⟨j, σ⟩ = ⟨j, g • σ⟩`
          change _ • b j • (g • σ) • θ = _ • g • b j • σ • θ
          rw [smul_comm g (b j), smul_eq_mul, mul_smul] }
  have : (ψ : ((Σ _ : Fin d, L ≃ₐ[K] L) →₀ ℤ_[p]) →+ 𝒪[L]).range.FiniteIndex := by
    -- a quotient by an ideal is by definition the quotient by its additive subgroup
    have : Finite (𝒪[L] ⧸ (𝓂[L] ^ n).toAddSubgroup) :=
      Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero n (IsDiscreteValuationRing.not_a_field _))
    have := AddSubgroup.finiteIndex_of_finite_quotient (H := (𝓂[L] ^ n).toAddSubgroup)
    refine AddSubgroup.finiteIndex_of_le (H := (𝓂[L] ^ n).toAddSubgroup) fun y hy ↦ ?_
    have hmem : y ∈ (Submodule.span 𝒪[K] (MulAction.orbit (L ≃ₐ[K] L) θ)).restrictScalars
        ℤ_[p] := hn hy
    have hrange : Set.range b • MulAction.orbit (L ≃ₐ[K] L) θ = Set.range e := by
      rw [MulAction.orbit, Set.range_smul_range]
      exact ((Equiv.sigmaEquivProd _ _).surjective.range_comp _).symm
    rw [← Submodule.span_smul_of_span_eq_top b.span_eq, hrange,
      ← Finsupp.range_linearCombination] at hmem
    exact hmem
  rw [← latticeDefect_eq_of_finiteIndex k _ p ψ he, latticeDefect_finsupp_padicInt,
    permK0_sigma_fin]

end Galois

end TauCeti
