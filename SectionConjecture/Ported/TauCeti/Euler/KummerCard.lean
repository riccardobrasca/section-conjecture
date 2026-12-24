/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import SectionConjecture.Ported.TauCeti.Brauer.Invariant
import SectionConjecture.Ported.TauCeti.LocalCohomology.Transport
import TauCeti.Algebra.AddCircle
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Torsion
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic

/-! # Cardinality of the second cohomology of the Kummer module

The local invariant identifies second cohomology with the `n`-torsion in `ℚ/ℤ`. For an open
subgroup the argument passes to its finite fixed field as in
`TauCeti/NumberTheory/ClassFieldTheory/Local/CohomologicalDimension/RootsOfUnity.lean`
at `60d20a3f9e61779462285003ca03dae654693043`.
-/

noncomputable section

namespace TauCeti.ClassFieldTheory

open ContCohomology

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- By the local Brauer invariant, the second cohomology of the Kummer module
has order `n` when `n` is invertible in the base field. -/
theorem natCard_continuousCohomology_two_muNRep {n : ℕ} (hn : IsUnit (n : K)) :
    Nat.card (continuousCohomology 2 (muNRep n K)) = n := by
  let : NeZero n := ⟨fun h ↦ by simp [h] at hn⟩
  let e : Br K ≃+ AddCircle (1 : ℚ) :=
    (AddSubgroup.topEquiv.symm.trans (AddEquiv.addSubgroupCongr (unramifiedBr_eq_top K).symm)).trans
      (unramifiedBrInv K)
  let f := e.toAddMonoidHom.comp (h2MuToBr n K)
  have hr : f.range = (ZMod.toRatAddCircle n).range := by
    rw [ZMod.toRatAddCircle_range]
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [AddMonoidHom.mem_range, AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, ← map_zero e]
    simpa only [f, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
      e.injective.eq_iff] using h2MuToBr_range n K hn x
  let e₁ : continuousCohomology 2 (muNRep n K) ≃+ f.range :=
    AddMonoidHom.ofInjective (f := f) (e.injective.comp (h2MuToBr_injective n K hn))
  let e₂ : ZMod n ≃+ (ZMod.toRatAddCircle n).range :=
    AddMonoidHom.ofInjective (ZMod.toRatAddCircle_injective n)
  exact (Nat.card_congr ((e₁.trans (AddEquiv.addSubgroupCongr hr)).trans e₂.symm).toEquiv).trans
    (Nat.card_zmod n)

local instance : LocallyCompactSpace (AbsoluteGaloisGroup K) :=
  have : R1Space (AbsoluteGaloisGroup K) := @T2Space.r1Space _ _ krullTopology_t2
  have : WeaklyLocallyCompactSpace (AbsoluteGaloisGroup K) :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  WeaklyLocallyCompactSpace.locallyCompactSpace

/-- The order computation in the separable-closure model of the absolute Galois group. -/
theorem natCard_continuousCohomology_two_kummerCoeff {n : ℕ} (hn : IsUnit (n : K)) :
    Nat.card (continuousCohomology 2
      (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (KummerCoeff K n))) = n := by
  exact (Nat.card_congr (((explicitH2AddEquivContinuousCohomology
      (AbsoluteGaloisGroup K) (KummerCoeff K n)).symm.trans (muNRepH2Equiv n K)).toEquiv)).trans
    (natCard_continuousCohomology_two_muNRep K hn)

variable {K}

/-- The Kummer module also has second cohomology of order `n` on an open subgroup
of the absolute Galois group, by passing to its finite fixed field. -/
theorem natCard_continuousCohomology_two_kummerCoeff_of_isOpen {n : ℕ} (hn : IsUnit (n : K))
    (V : Subgroup (AbsoluteGaloisGroup K)) (hV : IsOpen (V : Set (AbsoluteGaloisGroup K))) :
    Nat.card (continuousCohomology 2 (ofDiscreteModule ℤ V (KummerCoeff K n))) = n := by
  obtain ⟨E, _, rfl⟩ : ∃ E : IntermediateField K (SeparableClosure K),
      FiniteDimensional K E ∧ E.val.fieldRange.fixingSubgroup = V := by
    obtain ⟨E, hE⟩ : ∃ E : IntermediateField K (SeparableClosure K), E.fixingSubgroup = V :=
      ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨V, Subgroup.isClosed_of_isOpen V hV⟩⟩
    refine ⟨E, ?_, by rw [IntermediateField.fieldRange_val, hE]⟩
    rwa [← InfiniteGalois.isOpen_iff_finite, hE]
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
  let e := (absoluteGaloisGroupEquivFixingSubgroup K E E.val).symm
  have hf := TauCeti.ContinuousCohomology.map_ofDiscreteModulePair_bijective_of_continuousMulEquiv
    e f.toIntLinearEquiv (kummerCoeffMapSymm_smul K n E E.val) 2
  exact (Nat.card_congr (Equiv.ofBijective _ hf).symm).trans
    (natCard_continuousCohomology_two_kummerCoeff E hnE)

end TauCeti.ClassFieldTheory
