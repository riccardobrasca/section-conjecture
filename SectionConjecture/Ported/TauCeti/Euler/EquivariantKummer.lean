/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import SectionConjecture.Ported.TauCeti.LocalCohomology.Sylow
import SectionConjecture.Ported.TauCeti.Euler.KummerCocycle
import SectionConjecture.Ported.TauCeti.Euler.PowerRep
import SectionConjecture.Ported.TauCeti.Euler.RankOne
import SectionConjecture.Ported.TauCeti.Lattice.Reduction
import SectionConjecture.Ported.TauCeti.Lattice.Units
import TauCeti.Algebra.Module.ZMod.SMulCommClass
import TauCeti.Data.ZMod.TrivialAction
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
import TauCeti.RepresentationTheory.Homological.ContCohomology.H1ZMod
import TauCeti.RingTheory.RootsOfUnity.ZMod

/-! # Equivariant Kummer theory on a normal layer

Ported from `TauCeti/FieldTheory/GaloisCohomology/EquivariantKummer.lean`
and `TauCeti/FieldTheory/GaloisCohomology/Coefficients.lean` at commit
`60d20a3f9e61779462285003ca03dae654693043`.
-/

noncomputable section

namespace TauCeti

open ContCohomology

universe u v

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]

/-- An additive identification of the Kummer coefficients with a cyclic group of order `n`. -/
def kummerCoeffAddEquivZMod {n : ℕ} (hn : IsUnit (n : K)) : KummerCoeff K n ≃+ ZMod n :=
  have : NeZero (n : K) := ⟨hn.ne_zero⟩
  have : NeZero n := NeZero.of_neZero_natCast K
  addEquivOfAddCyclicCardEq <| by rw [Nat.card_zmod, natCard_kummerCoeff hn]

section RootsOfUnity

variable (sigma : L →ₐ[K] SeparableClosure K) (n : ℕ)

/-- An `n`-torsion element of `Lˣ`, written additively, read as an `n`th root of unity of `Kˢ`
through the embedding `σ`. -/
private def torsionByUnitsToKummerCoeff :
    Submodule.torsionBy ℤ (Additive Lˣ) (n : ℤ) →+ KummerCoeff K n :=
  (restrictRootsOfUnity sigma n).toAdditive.comp (torsionByUnitsEquivRootsOfUnity n).toAddMonoidHom

private theorem bijective_torsionByUnitsToKummerCoeff
    (hN : ∀ g : AbsoluteGaloisGroup K, g ∈ sigma.fieldRange.fixingSubgroup →
      ∀ xi : KummerCoeff K n, g • xi = xi) :
    Function.Bijective (torsionByUnitsToKummerCoeff sigma n) := by
  refine ⟨fun x y h ↦ ?_, fun xi ↦ ?_⟩
  · have h' := congrArg (fun z : KummerCoeff K n ↦ ((z.toMul : (SeparableClosure K)ˣ) :
      SeparableClosure K)) h
    simp only [torsionByUnitsToKummerCoeff, AddMonoidHom.coe_comp, Function.comp_apply,
      MonoidHom.toAdditive_apply_apply, toMul_ofMul, restrictRootsOfUnity_coe_apply,
      AddEquiv.coe_toAddMonoidHom, coe_torsionByUnitsEquivRootsOfUnity_apply] at h'
    exact Subtype.ext (Additive.toMul.injective (Units.ext (sigma.injective h')))
  · have hu : Additive.ofMul (xi.toMul : (SeparableClosure K)ˣ) ∈
        H0 ↥sigma.fieldRange.fixingSubgroup (UnitsCoeff K) :=
      (FixedPoints.mem_addSubgroup _ _ _).2 fun g ↦ by
        have h := congrArg (fun z : KummerCoeff K n ↦ ((z.toMul : (SeparableClosure K)ˣ) :
          SeparableClosure K)) (hN g g.property xi)
        rw [Subgroup.smul_def (α := UnitsCoeff K)]
        refine Additive.toMul.injective (Units.ext ?_)
        simp only [Additive.toMul_smul]
        simpa [AlgEquiv.smul_units_def] using h
    obtain ⟨b, hb⟩ := mem_H0_fixingSubgroup_unitsCoeff_iff.1 hu
    have hbn : b ^ n = 1 := Units.map_injective sigma.toRingHom.injective <| by
      rw [map_pow, hb, map_one]
      exact (mem_rootsOfUnity n _).1 xi.toMul.property
    refine ⟨⟨Additive.ofMul b, (Submodule.mem_torsionBy_iff _ _).2 ?_⟩, ?_⟩
    · apply Additive.toMul.injective
      simpa [natCast_zsmul] using hbn
    · apply Additive.toMul.injective
      refine Subtype.ext (Units.ext ?_)
      simpa [torsionByUnitsToKummerCoeff, restrictRootsOfUnity_coe_apply,
        coe_torsionByUnitsEquivRootsOfUnity_apply] using congrArg Units.val hb

end RootsOfUnity

/-! ### Quotients of the absolute Galois action -/

section FiniteGalois

variable [Normal K L]
  (sigma : L →ₐ[K] SeparableClosure K) (n : ℕ)

/-- The roots-of-unity representation of `Gal(L/K)`, obtained by factoring the absolute Galois
action through the subgroup fixing `sigma(L)`. -/
def kummerCoeffFiniteRepresentation
    (hN : ∀ g : AbsoluteGaloisGroup K, g ∈ sigma.fieldRange.fixingSubgroup →
      ∀ xi : KummerCoeff K n, g • xi = xi) :
    Representation (ZMod n) Gal(L/K) (KummerCoeff K n) := by
  let rho : Representation (ZMod n) (AbsoluteGaloisGroup K) (KummerCoeff K n) :=
    Representation.ofDistribMulAction (ZMod n) (AbsoluteGaloisGroup K) (KummerCoeff K n)
  let _ : Representation.IsTrivial
      (rho.comp sigma.fieldRange.fixingSubgroup.subtype) :=
    ⟨fun g ↦ by
      apply LinearMap.ext
      intro xi
      exact hN g g.property xi⟩
  exact (rho.ofQuotient sigma.fieldRange.fixingSubgroup).comp
    (quotientFixingSubgroupFieldRangeEquiv K L sigma).symm.toMonoidHom

/-- The quotient roots-of-unity action, evaluated at the restriction of an absolute Galois
element, is its original action. -/
@[simp]
theorem kummerCoeffFiniteRepresentation_restrictNormalHom
    (hN : ∀ g : AbsoluteGaloisGroup K, g ∈ sigma.fieldRange.fixingSubgroup →
      ∀ xi : KummerCoeff K n, g • xi = xi)
    (g : AbsoluteGaloisGroup K) (xi : KummerCoeff K n) :
    kummerCoeffFiniteRepresentation sigma n hN (sigma.restrictNormalHom g) xi = g • xi := by
  let rho : Representation (ZMod n) (AbsoluteGaloisGroup K) (KummerCoeff K n) :=
    Representation.ofDistribMulAction (ZMod n) (AbsoluteGaloisGroup K) (KummerCoeff K n)
  let _ : Representation.IsTrivial
      (rho.comp sigma.fieldRange.fixingSubgroup.subtype) :=
    ⟨fun h ↦ by
      apply LinearMap.ext
      intro zeta
      exact hN h h.property zeta⟩
  unfold kummerCoeffFiniteRepresentation
  rw [← quotientFixingSubgroupFieldRangeEquiv_mk K L sigma g]
  rw [MonoidHom.comp_apply]
  have hq : (quotientFixingSubgroupFieldRangeEquiv K L sigma).symm.toMonoidHom
      ((quotientFixingSubgroupFieldRangeEquiv K L sigma)
        (g : AbsoluteGaloisGroup K ⧸ sigma.fieldRange.fixingSubgroup)) = g :=
    (quotientFixingSubgroupFieldRangeEquiv K L sigma).symm_apply_apply _
  rw [hq, Representation.ofQuotient_coe_apply]
  rfl

/-- **The roots of unity of `L` are those of `Kˢ`.** If the subgroup of `G_K` fixing `σ(L)`
fixes the `n`th roots of unity of `Kˢ`, then `σ` identifies the `n`-torsion `μ_n(L)` of `Lˣ`
with `μ_n(Kˢ)`, as representations of `Gal(L/K)`: an `n`th root of unity fixed by that subgroup
lies in `σ(L)` by infinite Galois theory (`InfiniteGalois.fixedField_fixingSubgroup`). -/
def torsionByUnitsEquivKummerCoeff
    (hN : ∀ g : AbsoluteGaloisGroup K, g ∈ sigma.fieldRange.fixingSubgroup →
      ∀ xi : KummerCoeff K n, g • xi = xi) :
    ((Representation.ofDistribMulAction ℤ Gal(L/K) (Additive Lˣ)).torsionBy n).Equiv
      ((kummerCoeffFiniteRepresentation sigma n hN).restrictScalars ℤ) := by
  refine .mk (AddEquiv.ofBijective _ (bijective_torsionByUnitsToKummerCoeff sigma n hN)
    ).toIntLinearEquiv fun tau ↦ LinearMap.ext fun x ↦ ?_
  obtain ⟨g, rfl⟩ := sigma.restrictNormalHom_surjective tau
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, AddEquiv.coe_toIntLinearEquiv,
    AddEquiv.ofBijective_apply, Representation.restrictScalars_apply]
  rw [kummerCoeffFiniteRepresentation_restrictNormalHom]
  apply Additive.toMul.injective
  ext
  simp [torsionByUnitsToKummerCoeff, restrictRootsOfUnity_coe_apply, AlgEquiv.smul_units_def]

/-- `torsionByUnitsEquivKummerCoeff` sends an `n`-torsion unit `x` of `L` to `σ x`. -/
@[simp]
theorem coe_torsionByUnitsEquivKummerCoeff_apply
    (hN : ∀ g : AbsoluteGaloisGroup K, g ∈ sigma.fieldRange.fixingSubgroup →
      ∀ xi : KummerCoeff K n, g • xi = xi)
    (x : Submodule.torsionBy ℤ (Additive Lˣ) (n : ℤ)) :
    (((torsionByUnitsEquivKummerCoeff sigma n hN x).toMul : (SeparableClosure K)ˣ) :
      SeparableClosure K) = sigma (x.val.toMul : L) := by
  simp [torsionByUnitsEquivKummerCoeff, torsionByUnitsToKummerCoeff]

/-- The absolute Galois group acts trivially on the constant coefficient module. -/
local instance : DistribMulAction (AbsoluteGaloisGroup K) (ZMod n) :=
  trivialZModAction n (AbsoluteGaloisGroup K)

local instance : ContinuousSMul (AbsoluteGaloisGroup K) (ZMod n) :=
  ⟨continuous_snd⟩

/-- The conjugation action of the absolute Galois group on first cohomology, as a linear
representation over `ZMod n`. -/
def kummerH1AbsoluteRepresentation :
    Representation (ZMod n) (AbsoluteGaloisGroup K)
      (H1 sigma.fieldRange.fixingSubgroup (ZMod n)) where
  toFun g := AddMonoidHom.toZModLinearMap n
    (ContCohomology.explicitConj1 sigma.fieldRange.fixingSubgroup g)
  map_one' := by
    ext x
    simp
  map_mul' g h := by
    ext x
    simp

/-- The conjugation representation on `H¹` is trivial on the subgroup acting by inner
automorphisms. -/
instance instIsTrivialKummerH1AbsoluteRepresentation : Representation.IsTrivial
    ((kummerH1AbsoluteRepresentation sigma n).comp
      sigma.fieldRange.fixingSubgroup.subtype) where
  out g := by
    ext x
    exact ContCohomology.smul_eq_self_of_mem sigma.fieldRange.fixingSubgroup g x

/-- The `Gal(L/K)`-representation on `H¹(Gal(Kˢ/sigma(L)), ZMod n)` induced by conjugation. -/
def kummerH1FiniteRepresentation :
    Representation (ZMod n) Gal(L/K)
      (H1 sigma.fieldRange.fixingSubgroup (ZMod n)) :=
  ((kummerH1AbsoluteRepresentation sigma n).ofQuotient
      sigma.fieldRange.fixingSubgroup).comp
    (quotientFixingSubgroupFieldRangeEquiv K L sigma).symm.toMonoidHom

/-- The finite-layer cohomology action, evaluated at the restriction of an absolute Galois
element, is conjugation by that element. -/
@[simp]
theorem kummerH1FiniteRepresentation_restrictNormalHom (g : AbsoluteGaloisGroup K)
    (x : H1 sigma.fieldRange.fixingSubgroup (ZMod n)) :
    kummerH1FiniteRepresentation sigma n (sigma.restrictNormalHom g) x = g • x := by
  unfold kummerH1FiniteRepresentation
  rw [← quotientFixingSubgroupFieldRangeEquiv_mk K L sigma g]
  rw [MonoidHom.comp_apply]
  have hq : (quotientFixingSubgroupFieldRangeEquiv K L sigma).symm.toMonoidHom
      ((quotientFixingSubgroupFieldRangeEquiv K L sigma)
        (g : AbsoluteGaloisGroup K ⧸ sigma.fieldRange.fixingSubgroup)) = g :=
    (quotientFixingSubgroupFieldRangeEquiv K L sigma).symm_apply_apply _
  rw [hq, Representation.ofQuotient_coe_apply]
  rfl

/-! ### Equivariant Kummer theory -/

set_option maxHeartbeats 400000 in
/-- The Kummer isomorphism with coefficients `ℤ/n` intertwines the actions of `Gal(L/K)` up to
the character of the roots-of-unity representation: the hypothesis of
`Representation.rankOneTwistEquiv` for `kummerH1FiniteRepresentationEquiv`. -/
private theorem rankOneCharacter_smul_kummerH1FiniteRepresentation (hn : IsUnit (n : K))
    (hN : ∀ g : AbsoluteGaloisGroup K, g ∈ sigma.fieldRange.fixingSubgroup →
      ∀ xi : KummerCoeff K n, g • xi = xi)
    (tau : Gal(L/K)) (x : Additive (powerClassQuotient Lˣ n)) :
    Representation.rankOneCharacter (kummerCoeffFiniteRepresentation sigma n hN)
        ((kummerCoeffAddEquivZMod hn).toLinearEquiv (ZMod.map_smul _)) tau •
        kummerH1FiniteRepresentation sigma n tau
          (fixingSubgroupKummerEquivOfTrivial sigma hn (kummerCoeffAddEquivZMod hn)
            (fun _ _ ↦ rfl) hN x) =
      fixingSubgroupKummerEquivOfTrivial sigma hn (kummerCoeffAddEquivZMod hn) (fun _ _ ↦ rfl) hN
        (powerClassRepresentation n tau x) := by
  have : NeZero n := ⟨by rintro rfl; simp at hn⟩
  obtain ⟨g, rfl⟩ := sigma.restrictNormalHom_surjective tau
  let e : KummerCoeff K n ≃ₗ[ZMod n] ZMod n :=
    (kummerCoeffAddEquivZMod hn).toLinearEquiv (ZMod.map_smul _)
  let c : ZMod n := Representation.rankOneCharacter
    (kummerCoeffFiniteRepresentation sigma n hN) e (sigma.restrictNormalHom g)
  have hc : (c.val : ZMod n) = c := ZMod.natCast_zmod_val c
  have hk (xi : KummerCoeff K n) : g • xi = c.val • xi := calc
    g • xi = kummerCoeffFiniteRepresentation sigma n hN (sigma.restrictNormalHom g) xi :=
      (kummerCoeffFiniteRepresentation_restrictNormalHom sigma n hN g xi).symm
    _ = c • xi := Representation.rankOneCharacter_smul _ e _ _
    _ = c.val • xi := by rw [← Nat.cast_smul_eq_nsmul (ZMod n), hc]
  let Ψ := fixingSubgroupKummerEquivOfTrivial sigma hn (kummerCoeffAddEquivZMod hn)
    (fun _ _ ↦ rfl) hN
  change c • kummerH1FiniteRepresentation sigma n (sigma.restrictNormalHom g) (Ψ x) =
    Ψ (powerClassRepresentation n (sigma.restrictNormalHom g) x)
  rw [kummerH1FiniteRepresentation_restrictNormalHom, ← hc, Nat.cast_smul_eq_nsmul]
  exact nsmul_smul_fixingSubgroupKummerEquivOfTrivial sigma hn (kummerCoeffAddEquivZMod hn)
    (fun _ _ ↦ rfl) hN g (sigma.restrictNormalHom g : L →ₐ[K] L)
    (sigma.restrictNormalHom_commutes g) c.val hk x

-- Adapted from the Tau Ceti lookahead branch
-- `lookahead/ClassFieldTheory/kummer-equiv-mixed-equivariant` (split 3).
/-- **Equivariant Kummer theory with constant coefficients.** Let `L/K` be normal, `n` invertible
in `K`, and let the subgroup `N` of `G_K` fixing `sigma(L)` act trivially on `μₙ`, that is,
`sigma(L)` contains the `n`th roots of unity. Then `H¹(N, ℤ/n)` is isomorphic to
`Hom(μₙ, ℤ/n) ⊗ Lˣ ⧸ (Lˣ)ⁿ` as a `ZMod n`-representation of `Gal(L/K)`, where `Gal(L/K)` acts on
`H¹(N, ℤ/n)` by conjugation, on `μₙ` through `G_K`, and on power classes through its action on
`Lˣ`. Being an isomorphism of representations, it is natural in the `K`-automorphisms of `L`.

The underlying isomorphism is the Kummer isomorphism with trivial coefficients
`fixingSubgroupKummerEquivOfTrivial`, along `μₙ ≃ ℤ/n` (`kummerCoeffAddEquivZMod`), with its
cyclotomic twist removed by `Representation.rankOneTwistEquiv`; it sends the class of `x` to
`ξ ↦ log ξ • x` (`dualTensorHom_kummerH1FiniteRepresentationEquiv`). -/
def kummerH1FiniteRepresentationEquiv (hn : IsUnit (n : K))
    (hN : ∀ g : AbsoluteGaloisGroup K, g ∈ sigma.fieldRange.fixingSubgroup →
      ∀ xi : KummerCoeff K n, g • xi = xi) :
    (kummerH1FiniteRepresentation sigma n).Equiv
      ((kummerCoeffFiniteRepresentation sigma n hN).dual.tprod
        (powerClassRepresentation (K := K) (L := L) n)) :=
  Representation.rankOneTwistEquiv (kummerCoeffFiniteRepresentation sigma n hN)
    (powerClassRepresentation n) (kummerH1FiniteRepresentation sigma n)
    ((kummerCoeffAddEquivZMod hn).toLinearEquiv (ZMod.map_smul _))
    ((fixingSubgroupKummerEquivOfTrivial sigma hn (kummerCoeffAddEquivZMod hn) (fun _ _ ↦ rfl)
      hN).toLinearEquiv (ZMod.map_smul _))
    fun tau x ↦ by
      rw [AddEquiv.coe_toLinearEquiv]
      exact rankOneCharacter_smul_kummerH1FiniteRepresentation sigma n hn hN tau x

/-- **The equivariant Kummer isomorphism on Kummer classes.** Under
`kummerH1FiniteRepresentationEquiv`, the Kummer class of a power class `x` corresponds to the
homomorphism `μₙ → Lˣ ⧸ (Lˣ)ⁿ` sending `ξ` to `log ξ • x`, with `log : μₙ ≃ ℤ/n` the
identification `kummerCoeffAddEquivZMod`. -/
@[simp]
theorem dualTensorHom_kummerH1FiniteRepresentationEquiv (hn : IsUnit (n : K))
    (hN : ∀ g : AbsoluteGaloisGroup K, g ∈ sigma.fieldRange.fixingSubgroup →
      ∀ xi : KummerCoeff K n, g • xi = xi)
    (x : Additive (powerClassQuotient Lˣ n)) (xi : KummerCoeff K n) :
    dualTensorHom (ZMod n) (KummerCoeff K n) (Additive (powerClassQuotient Lˣ n))
        (kummerH1FiniteRepresentationEquiv sigma n hn hN
          (fixingSubgroupKummerEquivOfTrivial sigma hn (kummerCoeffAddEquivZMod hn)
            (fun _ _ ↦ rfl) hN x)) xi =
      kummerCoeffAddEquivZMod hn xi • x := by
  rw [kummerH1FiniteRepresentationEquiv, Representation.dualTensorHom_rankOneTwistEquiv,
    LinearEquiv.rankOneHomEquiv_apply_apply]
  simp

end FiniteGalois

end TauCeti
