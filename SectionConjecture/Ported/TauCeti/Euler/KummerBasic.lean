/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import SectionConjecture.Ported.TauCeti.Euler.EquivariantKummer
import SectionConjecture.Ported.TauCeti.Euler.FiniteQuotient
import SectionConjecture.Ported.TauCeti.Euler.Subgroup

/-! # Equivariant Kummer theory on a finite Galois quotient

Ported from `TauCeti/NumberTheory/ClassFieldTheory/Local/EulerCharacteristic/Kummer/Basic.lean`
at commit `60d20a3f9e61779462285003ca03dae654693043`.
-/
noncomputable section

namespace TauCeti.ClassFieldTheory

open CategoryTheory ContCohomology

attribute [local instance] trivialZModAction

/-- `ZMod n`, with the discrete topology and the trivial action, is a continuous module. -/
local instance {n : ℕ} {H : Type*} [Monoid H] [TopologicalSpace H] :
    ContinuousSMul H (ZMod n) := ⟨continuous_snd⟩

variable {F : Type} [Field F] {L : Type*} [Field L] [Algebra F L] [FiniteDimensional F L]
  (σ : L →ₐ[F] SeparableClosure F) {V : OpenNormalSubgroup (Field.absoluteGaloisGroup F)}

/-! ### `H¹(G_L, ℤ/n)` in the two models of `G_F` -/

variable (n : ℕ)

/-- **`H¹(G_L, ℤ/n)` in the two models of `G_F`**: pullback along
`absoluteGaloisGroupRestrictSubgroupEquiv` identifies the first cohomology, with trivial
coefficients `ℤ/n`, of the subgroup of `Gal(Fˢ/F)` fixing `σ(L)` with that of `V`. -/
def restrictSubgroupH1Equiv (hV : (absoluteGaloisGroupExtend F L σ).range = V.toSubgroup) :
    H1 σ.fieldRange.fixingSubgroup (ZMod n) ≃+ H1 V.toSubgroup (ZMod n) :=
  explicitMap1Equiv _ _ _ _ (absoluteGaloisGroupRestrictSubgroupEquiv F L σ hV) (AddEquiv.refl _)
    continuous_of_discreteTopology continuous_of_discreteTopology fun _ _ ↦ rfl

/-- `restrictSubgroupH1Equiv` is the pullback along `absoluteGaloisGroupRestrictSubgroupEquiv`. -/
theorem restrictSubgroupH1Equiv_apply
    (hV : (absoluteGaloisGroupExtend F L σ).range = V.toSubgroup)
    (x : H1 σ.fieldRange.fixingSubgroup (ZMod n)) :
    restrictSubgroupH1Equiv σ n hV x =
      explicitMap1 _ _ _ _ ((absoluteGaloisGroupRestrictSubgroupEquiv F L σ hV) : V.toSubgroup →ₜ* σ.fieldRange.fixingSubgroup)
        (AddMonoidHom.id (ZMod n)) continuous_id (fun _ _ ↦ rfl) x :=
  explicitMap1Equiv_apply _ _ _ _ _ _ _ _ _ x

variable [Normal F L]

/-- **The identification of `H¹` is Galois equivariant**: it intertwines conjugation by the image
of `g ∈ G_F` in `Gal(Fˢ/F)` on the cohomology of the subgroup fixing `σ(L)` with conjugation by `g`
on the cohomology of `V`. -/
theorem restrictSubgroupH1Equiv_smul
    (hV : (absoluteGaloisGroupExtend F L σ).range = V.toSubgroup)
    (g : Field.absoluteGaloisGroup F) (x : H1 σ.fieldRange.fixingSubgroup (ZMod n)) :
    restrictSubgroupH1Equiv σ n hV (absoluteGaloisGroupRestrictEquiv F g • x) =
      g • restrictSubgroupH1Equiv σ n hV x := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    -- Write both conjugations as pullbacks (`smul_mk`), so each side is a composite of two
    -- `explicitMap1`s applied to the class of `c`.
    rw [restrictSubgroupH1Equiv_apply, restrictSubgroupH1Equiv_apply, explicitMap1_mk, smul_mk,
      smul_mk, ← explicitMap1_mk, ← explicitMap1_mk, ← explicitMap1_mk]
    -- The composites of the group homomorphisms agree because the restriction isomorphism is a
    -- homomorphism; those of the coefficient maps because the action on `ℤ/n` is trivial
    -- (`trivialZModAction`).
    exact explicitMap1_explicitMap1_of_comp_eq
      (hφ := ContinuousMonoidHom.ext fun _ ↦ Subtype.ext (by simp))
      (hqf := AddMonoidHom.ext fun _ ↦ rfl) ..

/-! ### The roots of unity as a representation of the quotient -/

variable {n}

/-- The isomorphism `e` read on `galRepOfQuotient`, whose underlying module is that of `M`. -/
private def inflationIso {M : FDRep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup)}
    (e : (fdGalRepOfQuotient n F V).obj M ≅ muNRep n F) :
    (galRepOfQuotient n F V).obj ((forget₂ (FDRep (ZMod n) (Field.absoluteGaloisGroup F ⧸
      V.toSubgroup)) (Rep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup))).obj M) ≅
        muNRep n F :=
  eqToIso (fdGalRepOfQuotient_obj n F V M).symm ≪≫ e

/-- The coordinate `M ≃ μₙ ≃ ℤ/n` on a representation `M` inflating to `μₙ`, through the chosen
identification `kummerCoeffAddEquivZMod`. -/
private def coordinate (hn : IsUnit (n : F))
    {M : FDRep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup)}
    (e : (fdGalRepOfQuotient n F V).obj M ≅ muNRep n F) : M ≃ₗ[ZMod n] ZMod n :=
  (({ toFun := fun x ↦ (inflationIso e).hom.hom x
      invFun := fun x ↦ (inflationIso e).inv.hom x
      left_inv := (inflationIso e).hom_inv_id_apply
      right_inv := (inflationIso e).inv_hom_id_apply
      map_add' := map_add (inflationIso e).hom.hom } : M ≃+ (muNRep n F).V).trans
    ((kummerCoeffEquivMuNRep n F).symm.trans
      (kummerCoeffAddEquivZMod hn))).toLinearEquiv
    (ZMod.map_smul _)

/-- `coordinate` is `e` followed by the coefficient dictionary and `kummerCoeffAddEquivZMod`. -/
private theorem coordinate_apply (hn : IsUnit (n : F))
    {M : FDRep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup)}
    (e : (fdGalRepOfQuotient n F V).obj M ≅ muNRep n F) (m : M) :
    coordinate hn e m =
      kummerCoeffAddEquivZMod hn
        ((kummerCoeffEquivMuNRep n F).symm
          ((inflationIso e).hom.hom m)) :=
  (rfl)

/-- The inverse of `coordinate`. -/
private theorem coordinate_symm_apply (hn : IsUnit (n : F))
    {M : FDRep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup)}
    (e : (fdGalRepOfQuotient n F V).obj M ≅ muNRep n F) (z : ZMod n) :
    (coordinate hn e).symm z =
      (inflationIso e).inv.hom
        (kummerCoeffEquivMuNRep n F
          ((kummerCoeffAddEquivZMod hn).symm z)) :=
  (rfl)

/-- If `M` inflates to `μₙ`, then the image of `g` in `Gal(Fˢ/F)` acts on `μₙ` as the class of
`g` acts on `M`, read through `coordinate`. -/
private theorem smul_kummerCoeff_eq (hn : IsUnit (n : F))
    {M : FDRep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup)}
    (e : (fdGalRepOfQuotient n F V).obj M ≅ muNRep n F) (g : Field.absoluteGaloisGroup F)
    (ξ : KummerCoeff F n) :
    absoluteGaloisGroupRestrictEquiv F g • ξ =
      (kummerCoeffAddEquivZMod hn).symm (coordinate hn e
        (M.ρ (g : Field.absoluteGaloisGroup F ⧸ V.toSubgroup)
          ((coordinate hn e).symm (kummerCoeffAddEquivZMod hn ξ)))) := by
  apply (kummerCoeffEquivMuNRep n F).injective
  simp only [kummerCoeffEquivMuNRep_smul, coordinate_apply, coordinate_symm_apply,
    AddEquiv.symm_apply_apply, AddEquiv.apply_symm_apply]
  conv_lhs =>
    rw [← (inflationIso e).inv_hom_id_apply
      (kummerCoeffEquivMuNRep n F ξ)]
  rw [← TopRep.hom_comm_apply]
  -- The inflated action is that of the class of `g` on the underlying representation of `M`.
  exact congrArg (inflationIso e).hom.hom ((galRepOfQuotient_ρ_apply n F V _ g _).trans
    (LinearMap.congr_fun (DFunLike.congr_fun (FDRep.forget₂_ρ M) _) _))

omit [Normal F L] in
/-- If `M` inflates to `μₙ`, the subgroup of `Gal(Fˢ/F)` fixing `σ(L)` acts trivially on `μₙ`. -/
theorem smul_kummerCoeff_eq_self_of_mem_fixingSubgroup (hn : IsUnit (n : F))
    (hV : (absoluteGaloisGroupExtend F L σ).range = V.toSubgroup)
    {M : FDRep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup)}
    (e : (fdGalRepOfQuotient n F V).obj M ≅ muNRep n F) (h : AbsoluteGaloisGroup F)
    (hh : h ∈ σ.fieldRange.fixingSubgroup) (ξ : KummerCoeff F n) : h • ξ = ξ := by
  rw [← map_range_absoluteGaloisGroupExtend F L σ, hV, Subgroup.mem_map] at hh
  obtain ⟨g, hg, rfl⟩ := hh
  change absoluteGaloisGroupRestrictEquiv F g • ξ = ξ
  rw [smul_kummerCoeff_eq hn e, (QuotientGroup.eq_one_iff g).2 hg, map_one]
  change (kummerCoeffAddEquivZMod hn).symm
    (coordinate hn e ((coordinate hn e).symm (kummerCoeffAddEquivZMod hn ξ))) = ξ
  rw [LinearEquiv.apply_symm_apply, AddEquiv.symm_apply_apply]

end TauCeti.ClassFieldTheory
