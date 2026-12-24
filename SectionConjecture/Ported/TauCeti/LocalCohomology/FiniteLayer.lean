/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.TateTheorem
import SectionConjecture.Ported.TauCeti.Brauer.Invariant
import TauCeti.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Degree-three vanishing from Tate's cup-product theorem

The degree-three argument is adapted from
`TauCeti/NumberTheory/ClassFieldTheory/Formation/Tate/DegreeThree.lean`
and `TauCeti/NumberTheory/ClassFieldTheory/Formation/Tate/Theorem.lean` in
TauCetiProject/TauCeti at `60d20a3f9e61779462285003ca03dae654693043`.
-/

open CategoryTheory MonoidalCategory

namespace TauCeti

/-- Let `G` be finite and `N` a `G`-module over `ℤ`. If `H²(G,N)` is cyclic of order `|G|`, and
all subgroups `S` have `H¹(S,N) = 0` and `|H²(S,N)| = |S|`, then `H³(G,N) = 0`.
This is the degree-one case of Tate's cup-product theorem with the generator of `H²(G,N)`. -/
theorem subsingleton_h3_of_cyclic_h2 {G : Type} [Group G] [Fintype G] (N : Rep ℤ G)
    (hgen : ∃ u : groupCohomology N 2, ∀ y, ∃ m : ℤ, m • u = y)
    (hcardG : Nat.card (groupCohomology N 2) = Nat.card G)
    (h1 : ∀ S : Subgroup G, Subsingleton (groupCohomology (Rep.res S.subtype N) 1))
    (hcard : ∀ S : Subgroup G,
      Nat.card (groupCohomology (Rep.res S.subtype N) 2) = Nat.card S) :
    Subsingleton (groupCohomology N 3) := by
  obtain ⟨u, hu⟩ := hgen
  let e₂ : tateCohomology N 2 ≃ₗ[ℤ] groupCohomology N 2 :=
    ((_root_.TateCohomology.isoGroupCohomology 2).app N).toLinearEquiv
  have hgen' (y : tateCohomology N 2) : ∃ m : ℤ, m • e₂.symm u = y := by
    obtain ⟨m, hm⟩ := hu (e₂ y)
    refine ⟨m, e₂.injective ?_⟩
    rw [map_zsmul, e₂.apply_symm_apply, hm]
  have hcardG' := (Nat.card_congr e₂.toEquiv).trans hcardG
  have h1' (S : Subgroup G) [Fintype S] :
      Limits.IsZero (tateCohomology (Rep.res S.subtype N) 1) := by
    have := h1 S
    exact (ModuleCat.isZero_of_subsingleton (groupCohomology (Rep.res S.subtype N) 1)).of_iso
      ((_root_.TateCohomology.isoGroupCohomology 1).app (Rep.res S.subtype N))
  have hcard' (S : Subgroup G) [Fintype S] :
      Nat.card (tateCohomology (Rep.res S.subtype N) 2) = Nat.card S :=
    (Nat.card_congr
      ((_root_.TateCohomology.isoGroupCohomology 2).app (Rep.res S.subtype N)).toLinearEquiv.toEquiv
    ).trans (hcard S)
  have hcup := TateCohomology.cup_bijective_of_forall_isPGroup N (e₂.symm u) hgen' hcardG'
    (fun _ _ S _ _ ↦ h1' S) (fun _ _ S _ _ ↦ hcard' S) 1 3 rfl
  have : Subsingleton (tateCohomology (Rep.trivial ℤ G ℤ) 1) :=
    ModuleCat.subsingleton_of_isZero <|
      (TauCeti.groupCohomology.isZero_H1_of_isTrivial (Rep.trivial ℤ G ℤ)).of_iso
        ((_root_.TateCohomology.isoGroupCohomology 1).app (Rep.trivial ℤ G ℤ))
  let e₃ := ((tateCohomologyFunctor 3).mapIso (λ_ N) ≪≫
      (_root_.TateCohomology.isoGroupCohomology 3).app N).toLinearEquiv
  exact (e₃.surjective.comp hcup.surjective).subsingleton

end TauCeti

/-!
# Degree three for the units in a finite Galois extension

Apply Tate's theorem directly to the action of the finite Galois group. On a
subgroup the same order formula applies over its fixed field, and Hilbert 90
gives degree-one vanishing. This avoids constructing a class formation.
-/

noncomputable section

open IntermediateField Module

namespace TauCeti.ClassFieldTheory

variable (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Passing from an extension to its image in the separable closure does not
change the subgroup of split classes. -/
private theorem range_relBrInfl_fieldRange (σ : L →ₐ[K] SeparableClosure K)
    [FiniteDimensional K σ.fieldRange] [Normal K σ.fieldRange] :
    (relBrInfl K L σ).range = (relBrInfl K σ.fieldRange σ.fieldRange.val).range := by
  have hr (M : Type) [Field M] [Algebra K M] [FiniteDimensional K M] [Normal K M]
      (τ : M →ₐ[K] SeparableClosure K) :
      (relBrInfl K M τ).range = (brLevelInfl (galoisOpenNormalSubgroup K M τ)).range := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨relBrLevelEquiv K M τ y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(relBrLevelEquiv K M τ).symm y, by
        rw [relBrInfl_apply, AddEquiv.apply_symm_apply]⟩
  have hU : galoisOpenNormalSubgroup K L σ =
      galoisOpenNormalSubgroup K σ.fieldRange σ.fieldRange.val := by
    apply OpenNormalSubgroup.toSubgroup_injective
    dsimp only
    rw [galoisOpenNormalSubgroup_toSubgroup, galoisOpenNormalSubgroup_toSubgroup,
      IntermediateField.fieldRange_val]
  rw [hr, hr, hU]

/-- The relative Brauer group of a local field is cyclic of order the degree
of the splitting extension. -/
private def relativeEquivZMod :
    groupCohomology (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ) 2 ≃+ ZMod (finrank K L) := by
  let σ : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  have : FiniteDimensional K σ.fieldRange := Module.Finite.equiv σ.equivFieldRange.toLinearEquiv
  have : Normal K σ.fieldRange := Normal.of_algEquiv σ.equivFieldRange
  let U := unramifiedExtension K (SeparableClosure K) (finrank K L)
  have hn : finrank K L ≠ 0 := finrank_pos.ne'
  let _ := finiteExtensionValuativeRel K U
  let _ := finiteExtensionNormedFieldTopology K U
  have := finiteExtension_isNonarchimedeanLocalField K U
  have := finiteExtension_valuativeExtension K U
  have : IsUnramified K U := isUnramified_unramifiedExtension hn
  have h : (relBrInfl K L σ).range = (relBrInfl K U U.val).range := by
    rw [range_relBrInfl_fieldRange K L σ,
      range_relBrInfl_eq_range_relBrInfl_unramifiedExtension K σ.fieldRange,
      ← σ.equivFieldRange.toLinearEquiv.finrank_eq]
  refine (AddMonoidHom.ofInjective (relBrInfl_injective K L σ)).trans
    ((AddEquiv.addSubgroupCongr h).trans
      ((AddMonoidHom.ofInjective (relBrInfl_injective K U U.val)).symm.trans ?_))
  exact (unramifiedInvEquiv K U).trans
    (ZMod.ringEquivCongr (finrank_unramifiedExtension hn)).toAddEquiv

private theorem natCard_relative :
    Nat.card (groupCohomology (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ) 2) =
      Nat.card (L ≃ₐ[K] L) := by
  have : NeZero (finrank K L) := NeZero.of_pos finrank_pos
  rw [Nat.card_congr (relativeEquivZMod K L).toEquiv, Nat.card_zmod, IsGalois.card_aut_eq_finrank]

omit [IsGalois K L] in
private theorem subgroup_card_relative (S : Subgroup (L ≃ₐ[K] L)) :
    Nat.card (groupCohomology (Rep.res S.subtype
      (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ)) 2) = Nat.card S := by
  let E := fixedField S.subtype.range
  let _ := finiteIntermediateFieldValuativeRel K L E
  let _ := finiteIntermediateFieldTopology K L E
  have := finiteIntermediateField_isNonarchimedeanLocalField K L E
  rw [Nat.card_congr (groupCohomologyResUnitsIso S.subtype_injective 2).toLinearEquiv.toEquiv,
    natCard_relative E L, Nat.card_congr (galEquivOfInjective S.subtype_injective).toEquiv]

/-- Tate's theorem for the units in a finite Galois extension of local fields,
in degree three. Apply the relative Brauer group calculation to the fixed field
of each subgroup, and use Hilbert 90 in degree one. -/
theorem subsingleton_h3_finite_local :
    Subsingleton (groupCohomology (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ) 3) := by
  classical
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
  refine subsingleton_h3_of_cyclic_h2 _ ?_ (natCard_relative K L) (fun S ↦ ?_)
    (subgroup_card_relative K L)
  · let e := relativeEquivZMod K L
    have : NeZero (finrank K L) := NeZero.of_pos finrank_pos
    refine ⟨e.symm 1, fun y ↦ ⟨(e y).val, e.injective ?_⟩⟩
    rw [map_zsmul, AddEquiv.apply_symm_apply, zsmul_eq_mul, mul_one, Int.cast_natCast,
      ZMod.natCast_zmod_val]
  · exact ModuleCat.subsingleton_of_isZero (isZero_groupCohomology_one_res_units
      S.subtype_injective)

end TauCeti.ClassFieldTheory
