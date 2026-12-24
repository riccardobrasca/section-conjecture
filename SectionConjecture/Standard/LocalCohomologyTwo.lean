/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import TauCeti.FieldTheory.GaloisCohomology.BrauerTorsion
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Basic
import SectionConjecture.Standard.LocalInvariant

import TauCeti.NumberTheory.ClassFieldTheory.FiniteCohomology
import TauCeti.RepresentationTheory.Homological.ContCohomology.RestrictScalars
import Mathlib.Algebra.Module.ZMod
import Mathlib.Topology.Instances.ZMod

/-!
# Finiteness of local Galois cohomology in degree two

Over a nonarchimedean local field, Kummer theory embeds the second cohomology of
roots of unity of order invertible in the field into the Brauer group. The invariant
identifies the image with a subgroup of the finite torsion of that order in ℚ/ℤ.
Over an open normal subgroup, this handles cyclic modules with trivial action.
The open-subgroup reduction then applies in degree two using also local H¹ finiteness.

The Kummer and cyclic arguments adapt
`TauCeti/NumberTheory/ClassFieldTheory/FiniteCohomology/DegreeTwo.lean`
at `0325f1d96e0a2e63a9b1b5d55c3a775363d3398a`. The open-subgroup argument adapts
`TauCeti/NumberTheory/ClassFieldTheory/FiniteCohomology.lean` at our pinned revision
`3bed7e37f3c504a99e8c07e9f309540812a7aa90`.
-/

namespace SectionConjecture.Standard

open TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology TauCeti.ContinuousCohomology

attribute [local instance] TopRep.distribMulAction

/-- For an exponent invertible in a nonarchimedean local field, degree-two Kummer
cohomology embeds into the finite torsion of the corresponding order in `ℚ/ℤ`. -/
theorem finite_kummer_H2 (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (hn : IsUnit (n : F)) :
    Finite (H2 (AbsoluteGaloisGroup F) (KummerCoeff F n)) := by
  have : T2Space (AbsoluteGaloisGroup F) := krullTopology_t2
  have compact (G : Type) [TopologicalSpace G] [CompactSpace G] [T2Space G] :
      LocallyCompactSpace G := inferInstance
  have : LocallyCompactSpace (AbsoluteGaloisGroup F) := compact _
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h ↦ hn.ne_zero (by simp [h])
  let B : continuousCohomology 2 (ofDiscreteModule ℤ (AbsoluteGaloisGroup F) (UnitsCoeff F)) ≃+
      Br F :=
    (explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup F) (UnitsCoeff F)).symm.trans
      (unitsRepH2Equiv F)
  let inv := (AddMonoidHom.mk' (brInv F) (brInv_add F)).comp B.toAddMonoidHom
  have inv_inj : Function.Injective inv := (brInv_bijective F).injective.comp B.injective
  let f : continuousCohomology 2 (ofDiscreteModule ℤ (AbsoluteGaloisGroup F) (KummerCoeff F n)) →
      {x : AddCircle (1 : ℚ) // n • x = 0} := fun x ↦
    ⟨inv ((h2KummerToUnits F n).hom x), by
      have h := (h2KummerToUnits_range hn _).mp ⟨x, rfl⟩
      rw [← map_nsmul, h, _root_.map_zero]⟩
  let : Finite {x : AddCircle (1 : ℚ) // n • x = 0} :=
    (AddCircle.finite_torsion (1 : ℚ) hn0).to_subtype
  let : Finite (continuousCohomology 2
      (ofDiscreteModule ℤ (AbsoluteGaloisGroup F) (KummerCoeff F n))) :=
    Finite.of_injective f fun _ _ h ↦
      h2KummerToUnits_injective hn (inv_inj (congrArg Subtype.val h))
  exact Finite.of_equiv _
    (explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup F) (KummerCoeff F n)).symm.toEquiv

/-- If the field contains a primitive `n`th root, every trivial cyclic coefficient group of
order dividing `n` identifies equivariantly with a roots-of-unity module. Finiteness of its
degree-two cohomology therefore follows from the Kummer coefficient case. -/
theorem finite_H2_of_isPrimitiveRoot_of_natCard_dvd {F : Type} [Field F]
    (hK : ∀ (m : ℕ), IsUnit (m : F) →
      Finite (H2 (AbsoluteGaloisGroup F) (KummerCoeff F m)))
    {n : ℕ} [NeZero n] {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    {H : Type} [Group H] [TopologicalSpace H] [ContinuousMul H]
    (φ : AbsoluteGaloisGroup F ≃ₜ* H) (M : Type) [AddCommGroup M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction H M] [IsAddCyclic M]
    [ContinuousSMul H M] (hMn : Nat.card M ∣ n) (htriv : ∀ (h : H) (m : M), h • m = m) :
    Finite (H2 H M) := by
  have : NeZero (Nat.card M) := ⟨fun h ↦ NeZero.ne n (Nat.eq_zero_of_zero_dvd (h ▸ hMn))⟩
  have hζM : IsPrimitiveRoot (ζ ^ (n / Nat.card M)) (Nat.card M) := by
    have h := hζ.pow_of_dvd
      (Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hMn) (NeZero.pos _)).ne'
      (Nat.div_dvd_of_dvd hMn)
    rwa [Nat.div_div_self hMn (NeZero.ne n)] at h
  have := hζM.neZero'
  have := hK (Nat.card M) (NeZero.ne (Nat.card M : F)).isUnit
  have hcard : Nat.card (KummerCoeff F (Nat.card M)) = Nat.card M :=
    (Nat.card_congr Additive.toMul).trans
      (hζM.map_of_injective (algebraMap F (SeparableClosure F)).injective).card_rootsOfUnity
  exact Finite.of_equiv _ (explicitMap2Equiv H M (AbsoluteGaloisGroup F)
    (KummerCoeff F (Nat.card M)) φ
    (addEquivOfAddCyclicCardEq hcard.symm) continuous_of_discreteTopology
    continuous_of_discreteTopology fun g m ↦ by
      rw [htriv, smul_kummerCoeff_eq_self hζM]).symm.toEquiv

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

/-- Finiteness of degree-two local cohomology for finite smooth Galois modules killed by `n`,
reduced to the case of trivial cyclic modules over local fields containing a primitive `n`th
root of unity. The open-subgroup reduction uses the finiteness of `H¹` from local Kummer theory. -/
theorem finite_continuousCohomology_two_local (hn : (n : F) ≠ 0) (A : GalRep n F)
    (hA : IsSmoothDiscrete (ZMod n) A) [Finite A.V] :
    Finite (continuousCohomology 2 A) := by
  have := hA.discreteTopology
  have := hA.continuousSMul
  suffices Finite (continuousCohomology 2 (ofDiscreteModule ℤ (Field.absoluteGaloisGroup F) A.V))
    from Finite.of_equiv _ (ofDiscreteModuleRestrictScalarsIntEquiv A 2).toEquiv
  -- Choose a finite Galois `L/F` trivializing `A` and containing `μ_n`,
  -- and apply the reduction through the subgroup `G_L` of `G_F` to Kummer theory. The subgroups
  -- are chosen in `Γ = Gal(Fˢ/F)` and pulled back to `G_F` along the restriction isomorphism `e`.
  set e := absoluteGaloisGroupRestrictEquiv F
  -- a primitive `n`th root of unity `ζ` in `Fˢ`
  have : NeZero (n : F) := ⟨hn⟩
  have : NeZero n := ⟨by rintro rfl; exact hn Nat.cast_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (SeparableClosure F) n
  -- an open normal subgroup `W` of `Γ` acting trivially on `A` and fixing `ζ`
  have hopen : IsOpen ({g : AbsoluteGaloisGroup F | ∀ a : A.V, e.symm g • a = a} ∩
      (MulAction.stabilizer (AbsoluteGaloisGroup F) ζ : Set (AbsoluteGaloisGroup F))) := by
    refine IsOpen.inter ?_ (stabilizer_isOpen_of_isIntegral ζ)
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun a ↦ (hA.stabilizer_isOpen a).preimage e.symm.continuous
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hopen
    ⟨fun a ↦ by rw [map_one, one_smul], MulAction.one_smul ζ⟩
  -- its class field `L`, a nonarchimedean local field containing `ζ`
  set L := classField F W
  let := finiteExtensionValuativeRel F L
  let := finiteExtensionNormedFieldTopology F L
  have := finiteExtension_isNonarchimedeanLocalField F L
  have hζL : ζ ∈ L := mem_classField.2 fun g hg ↦ (hW hg).2
  have hζ' : IsPrimitiveRoot (⟨ζ, hζL⟩ : L) n :=
    IsPrimitiveRoot.of_map_of_injective (f := L.val) hζ L.val.injective
  -- the subgroup `U = Gal(Fˢ/L) ≅ G_L`, which is `W`, and its image `V ≅ U` in `G_F`
  set U := (galoisSubgroup F L L.val).toSubgroup
  have hUW : U = W.toSubgroup := (galoisSubgroup_toSubgroup F L L.val).trans <| by
    rw [IntermediateField.fieldRange_val]
    exact fixingSubgroup_classField W
  set V := U.map (e.symm : AbsoluteGaloisGroup F →* Field.absoluteGaloisGroup F)
  have : V.Normal := (hUW ▸ W.isNormal' : U.Normal).map _ e.symm.surjective
  let ψ : U ≃ₜ* V :=
    { e.symm.toMulEquiv.subgroupMap U with
      continuous_toFun := continuous_induced_rng.2 (e.symm.continuous.comp continuous_subtype_val)
      continuous_invFun := continuous_induced_rng.2 (e.continuous.comp continuous_subtype_val) }
  have hV : IsOpen (V : Set (Field.absoluteGaloisGroup F)) :=
    e.symm.isOpenMap _ (galoisSubgroup F L L.val).isOpen
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hV).isCompact
  let eL := (galoisSubgroupEquiv F L L.val).trans ψ
  refine finite_continuousCohomology_of_isOpen_of_normal_of_prime (V := V)
    hV 2 (N := n) ?_ A.V (fun a ↦ ?_) fun v hv a ↦ ?_
  · intro j hj₀ hj M _ _ _ _ _ _ hM hMn hMtriv
    have := isAddCyclic_of_prime_card rfl (hp := ⟨hM⟩)
    rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
    · have := finite_H1_of_isPrimitiveRoot_of_natCard_dvd L hζ' eL M hMn hMtriv
      exact Finite.of_equiv _ (explicitH1AddEquivContinuousCohomology V M).toEquiv
    · have := finite_H2_of_isPrimitiveRoot_of_natCard_dvd (finite_kummer_H2 L) hζ' eL M hMn hMtriv
      exact Finite.of_equiv _ (explicitH2AddEquivContinuousCohomology V M).toEquiv
  · -- `A` is killed by `n`, being a `ZMod n`-module
    rw [← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul]
  · -- `V` acts trivially on `A`, being the image of `U = W`
    obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.1 hv
    exact (hW (hUW ▸ hu : u ∈ W.toSubgroup)).1 a

/-- A cohomological finiteness statement about smooth discrete `ZMod n`-representations
applies to a finite discrete integral representation killed by `n`. -/
theorem finite_continuousCohomology_of_zmod {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {n : ℕ} (M : TopRep.{0} ℤ G) [Finite M.V] [DiscreteTopology M.V]
    [ContinuousSMul G M.V] (hkill : ∀ x : M.V, n • x = 0) (i : ℕ)
    (hfinite : ∀ (A : TopRep.{0} (ZMod n) G), IsSmoothDiscrete (ZMod n) A →
      Finite A.V → Finite (continuousCohomology i A)) : Finite (continuousCohomology i M) := by
  let : Module (ZMod n) M.V := AddCommGroup.zmodModule hkill
  let : ContinuousSMul (ZMod n) M.V := ⟨continuous_of_discreteTopology⟩
  have : SMulCommClass G (ZMod n) M.V := ⟨fun g a x ↦ by
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective a
    simp only [Int.cast_smul_eq_zsmul]
    exact map_zsmul (M.ρ g) z x⟩
  let A : TopRep.{0} (ZMod n) G := ofDiscreteModule (ZMod n) G M.V
  have hA : IsSmoothDiscrete (ZMod n) A := ofDiscreteModule_isSmoothDiscrete (ZMod n) G M.V
  have : Finite (continuousCohomology i A) := hfinite A hA (by
    change Finite M.V
    infer_instance)
  let e := @ofDiscreteModuleRestrictScalarsIntEquiv (ZMod n) inferInstance inferInstance
    G inferInstance inferInstance inferInstance A hA.discreteTopology i
  have : Finite (continuousCohomology i (ofDiscreteModule ℤ G M.V)) :=
    Finite.of_equiv _ e.symm.toEquiv
  exact Finite.of_equiv _ (ofDiscreteModuleRestrictScalarsIntEquiv M i).toEquiv

end SectionConjecture.Standard
