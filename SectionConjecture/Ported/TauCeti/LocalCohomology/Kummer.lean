/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import TauCeti.FieldTheory.GaloisCohomology.BrauerTorsion
import TauCeti.FieldTheory.GaloisCohomology.Kummer
import SectionConjecture.Ported.TauCeti.LocalCohomology.Units
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
import TauCeti.RepresentationTheory.Homological.ContCohomology.ClosedSubgroup
import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence
import TauCeti.RepresentationTheory.Homological.ContCohomology.RestrictScalars

/-! # The third cohomology of the roots of unity of a local field

Ported from TauCeti at commit `60d20a3f9e61779462285003ca03dae654693043`.
The original source paths appear before each group of declarations.
-/

noncomputable section

open CategoryTheory

namespace TauCeti.ClassFieldTheory

/-! Source: `TauCeti/NumberTheory/ClassFieldTheory/Local/CohomologicalDimension/RootsOfUnity.lean`. -/

open ContCohomology TauCeti.ContinuousCohomology

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

attribute [local instance] TopRep.distribMulAction

/-- The absolute Galois group, with the Krull topology, is locally compact. -/
local instance : LocallyCompactSpace (AbsoluteGaloisGroup K) :=
  have : R1Space (AbsoluteGaloisGroup K) := @T2Space.r1Space _ _ krullTopology_t2
  have : WeaklyLocallyCompactSpace (AbsoluteGaloisGroup K) :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  WeaklyLocallyCompactSpace.locallyCompactSpace

/-- Transport the vanishing of the third cohomology of the units to the separable-closure model. -/
private theorem subsingleton_h3_unitsCoeff :
    Subsingleton (continuousCohomology 3 (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (UnitsCoeff K))) := by
  let : Subsingleton (continuousCohomology 3 (unitsRep K)) := subsingleton_h3_unitsRep K
  let : Subsingleton (continuousCohomology 3
      (ofDiscreteModule ℤ (Field.absoluteGaloisGroup K) (unitsRep K).V)) :=
    (ofDiscreteModuleRestrictScalarsIntEquiv (unitsRep K) 3).injective.subsingleton
  refine subsingleton_continuousCohomology_ofDiscreteModule_of_continuousMulEquiv
    (absoluteGaloisGroupRestrictEquiv K).symm (unitsCoeffEquivUnitsRep K).symm.toIntLinearEquiv
    (fun g m ↦ ?_) 3
  obtain ⟨x, rfl⟩ := (unitsCoeffEquivUnitsRep K).surjective m
  apply (unitsCoeffEquivUnitsRep K).injective
  simp only [AddEquiv.coe_toIntLinearEquiv, AddEquiv.apply_symm_apply, AddEquiv.symm_apply_apply,
    TopRep.distribMulAction_smul]
  simpa only [ContinuousMulEquiv.apply_symm_apply] using
    (unitsCoeffEquivUnitsRep_smul K ((absoluteGaloisGroupRestrictEquiv K).symm g) x).symm

variable {n : ℕ}

/-- The Kummer power map on the Brauer group is surjective, by the local invariant. -/
private theorem surjective_coeffMap_unitsCoeffPow_two (hn : IsUnit (n : K)) :
    Function.Surjective (coeffMap (ofDiscreteModuleMap (kummerShortExact K n hn).proj.toIntLinearMap
      (kummerShortExact K n hn).proj_equivariant) 2) := by
  have hn0 : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.2 fun h ↦ by simp [h] at hn
  let e : H2 (AbsoluteGaloisGroup K) (UnitsCoeff K) ≃+ AddCircle (1 : ℚ) :=
    (unitsRepH2Equiv K).trans
      ((AddSubgroup.topEquiv.symm.trans (AddEquiv.addSubgroupCongr (unramifiedBr_eq_top K).symm)).trans
        (unramifiedBrInv K))
  rw [← DiscreteShortExact.ofDiscreteModuleMap_projDistribMulActionHom]
  intro y
  obtain ⟨x, rfl⟩ := (explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup K)
    (UnitsCoeff K)).surjective y
  obtain ⟨q, hq⟩ := DivisibleBy.surjective_smul (AddCircle (1 : ℚ)) ℤ hn0 (e x)
  refine ⟨explicitH2AddEquivContinuousCohomology _ _ (e.symm q), ?_⟩
  rw [explicitH2AddEquivContinuousCohomology_coeffMap, explicitCoeff2_kummerShortExact_proj]
  congr 1
  apply e.injective
  rw [map_nsmul, AddEquiv.apply_symm_apply, ← natCast_zsmul]
  exact hq

/-- The third cohomology of the Kummer module vanishes over a nonarchimedean local field. -/
theorem subsingleton_h3_kummerCoeff (hn : IsUnit (n : K)) :
    Subsingleton (continuousCohomology 3
      (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (KummerCoeff K n))) := by
  have := subsingleton_h3_unitsCoeff K
  let S := kummerShortExact K n hn
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨c, rfl⟩ := (S.longExact_exact₁ 2 x).1 (Subsingleton.elim _ _)
  obtain ⟨b, rfl⟩ := surjective_coeffMap_unitsCoeffPow_two K hn c
  exact (S.longExact_exact₃ 2).apply_apply_eq_zero b

variable {K}

/-- The third cohomology of the Kummer module vanishes on an open subgroup, by comparison
with the absolute Galois group of its finite fixed field. -/
theorem subsingleton_h3_kummerCoeff_of_isOpen (hn : IsUnit (n : K))
    (V : Subgroup (AbsoluteGaloisGroup K)) (hV : IsOpen (V : Set (AbsoluteGaloisGroup K))) :
    Subsingleton (continuousCohomology 3 (ofDiscreteModule ℤ V (KummerCoeff K n))) := by
  obtain ⟨E, _, rfl⟩ : ∃ E : IntermediateField K (SeparableClosure K),
      FiniteDimensional K E ∧ E.val.fieldRange.fixingSubgroup = V := by
    obtain ⟨E, hE⟩ : ∃ E : IntermediateField K (SeparableClosure K), E.fixingSubgroup = V :=
      ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨V, Subgroup.isClosed_of_isOpen V hV⟩⟩
    refine ⟨E, ?_, by rw [IntermediateField.fieldRange_val, hE]⟩
    rw [← InfiniteGalois.isOpen_iff_finite, hE]
    exact hV
  let _ := finiteExtensionValuativeRel K E
  let _ := finiteExtensionNormedFieldTopology K E
  have := finiteExtension_isNonarchimedeanLocalField K E
  let : Algebra E (SeparableClosure E) := (separableClosure E (AlgebraicClosure E)).algebra'
  let : Module E (SeparableClosure E) := Algebra.toModule
  let f : KummerCoeff E n ≃+ KummerCoeff K n :=
    { toFun := kummerCoeffMapSymm K n E E.val
      invFun := kummerCoeffMap K n E E.val
      left_inv := kummerCoeffMap_kummerCoeffMapSymm K n E E.val
      right_inv := kummerCoeffMapSymm_kummerCoeffMap K n E E.val
      map_add' := map_add _ }
  have hnE : IsUnit (n : E) := by simpa only [map_natCast] using hn.map (algebraMap K E)
  have := subsingleton_h3_kummerCoeff E hnE
  exact subsingleton_continuousCohomology_ofDiscreteModule_of_continuousMulEquiv
    (absoluteGaloisGroupEquivFixingSubgroup K E E.val).symm f.toIntLinearEquiv
    (kummerCoeffMapSymm_smul K n E E.val) 3

/-- For an invertible exponent, the third cohomology of the Kummer module vanishes on each
closed subgroup of the absolute Galois group of a nonarchimedean local field. -/
theorem subsingleton_h3_kummerCoeff_of_isClosed (hn : IsUnit (n : K))
    (V : Subgroup (AbsoluteGaloisGroup K)) (hV : IsClosed (V : Set (AbsoluteGaloisGroup K))) :
    Subsingleton (continuousCohomology 3 (ofDiscreteModule ℤ V (KummerCoeff K n))) := by
  refine subsingleton_of_forall_eq 0 fun y ↦ ?_
  obtain ⟨W, hVW, x, rfl⟩ := exists_openSubgroup_le_resLE_eq
    (ofDiscreteModule_isSmoothDiscrete ℤ (AbsoluteGaloisGroup K) (KummerCoeff K n)) hV y
  have : Subsingleton (continuousCohomology 3
      (TopRep.res ((W : Subgroup (AbsoluteGaloisGroup K)).subtype : W →* AbsoluteGaloisGroup K)
        (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (KummerCoeff K n)))) :=
    subsingleton_h3_kummerCoeff_of_isOpen hn (W : Subgroup (AbsoluteGaloisGroup K)) W.isOpen
  rw [Subsingleton.elim x 0]
  exact map_zero _

end TauCeti.ClassFieldTheory
