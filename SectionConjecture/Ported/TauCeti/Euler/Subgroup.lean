/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import SectionConjecture.Ported.TauCeti.Euler.Shapiro

/-!
# Galois subgroups and quotients via separable closure

Adapted from `TauCeti/FieldTheory/Galois/AbsoluteGaloisGroup/FiniteExtension.lean`
at `60d20a3f9e61779462285003ca03dae654693043`.
-/

noncomputable section

namespace TauCeti

open IntermediateField

variable (K : Type*) [Field K] (L : Type*) [Field L] [Algebra K L]
  (σ : L →ₐ[K] SeparableClosure K) [FiniteDimensional K L]

/-- **The image of `G_L` in Tau Ceti's model of `G_K` is the subgroup fixing `σ(L)`**: the
restriction isomorphism `absoluteGaloisGroupRestrictEquiv K` carries the image of
`absoluteGaloisGroupExtend K L σ` onto `σ.fieldRange.fixingSubgroup`. -/
theorem map_range_absoluteGaloisGroupExtend :
    (absoluteGaloisGroupExtend K L σ).range.map (absoluteGaloisGroupRestrictEquiv K :
      Field.absoluteGaloisGroup K →* AbsoluteGaloisGroup K) = σ.fieldRange.fixingSubgroup := by
  ext h
  rw [Subgroup.mem_map]
  refine ⟨fun ⟨g, hg, hgh⟩ ↦ hgh ▸ (mem_range_absoluteGaloisGroupExtend_iff K L σ).1 hg,
    fun hh ↦ ⟨(absoluteGaloisGroupRestrictEquiv K).symm h,
      (mem_range_absoluteGaloisGroupExtend_iff K L σ).2 ?_,
      (absoluteGaloisGroupRestrictEquiv K).apply_symm_apply h⟩⟩
  rw [ContinuousMulEquiv.apply_symm_apply]
  exact hh

/-- **`G_L` in the two models of `G_K`**: if `U` is the image of `G_L` in `G_K` along `σ`, the
restriction isomorphism `absoluteGaloisGroupRestrictEquiv K` carries `U` onto the subgroup of
`Gal(Kˢ/K)` fixing `σ(L)`, as topological groups. -/
def absoluteGaloisGroupRestrictSubgroupEquiv {U : Subgroup (Field.absoluteGaloisGroup K)}
    (hU : (absoluteGaloisGroupExtend K L σ).range = U) : U ≃ₜ* σ.fieldRange.fixingSubgroup :=
  let e := (absoluteGaloisGroupRestrictEquiv K).toMulEquiv.subgroupMap U
  let f := e.trans (MulEquiv.subgroupCongr (hU ▸ map_range_absoluteGaloisGroupExtend K L σ))
  { f with
    continuous_toFun := continuous_induced_rng.2
      ((absoluteGaloisGroupRestrictEquiv K).continuous.comp continuous_subtype_val)
    continuous_invFun := by
      apply continuous_induced_rng.2
      exact (absoluteGaloisGroupRestrictEquiv K).symm.continuous.comp continuous_subtype_val }

/-- `absoluteGaloisGroupRestrictSubgroupEquiv` is the restriction isomorphism
`absoluteGaloisGroupRestrictEquiv K`. -/
@[simp]
theorem coe_absoluteGaloisGroupRestrictSubgroupEquiv_apply
    {U : Subgroup (Field.absoluteGaloisGroup K)} (hU : (absoluteGaloisGroupExtend K L σ).range = U)
    (g : U) :
    (absoluteGaloisGroupRestrictSubgroupEquiv K L σ hU g : AbsoluteGaloisGroup K) =
      absoluteGaloisGroupRestrictEquiv K g :=
  rfl

variable [Normal K L]

/-- **The finite Galois quotient of `G_K` cut out by a finite normal extension**: if the image of
`G_L` in `G_K = Field.absoluteGaloisGroup K` along `σ` is the normal subgroup `U`, then
`G_K ⧸ U ≃* Gal(L/K)`, sending the class of `g` to the restriction along `σ` of its action on
`Kˢ` (`absoluteGaloisGroupExtendQuotientEquiv_mk`). It is `quotientFixingSubgroupFieldRangeEquiv`
read in Mathlib's model of `G_K`; for an intermediate field of the algebraic closure itself, the
corresponding isomorphism is `TauCeti.absoluteGaloisGroupQuotientEquiv`. -/
def absoluteGaloisGroupExtendQuotientEquiv {U : Subgroup (Field.absoluteGaloisGroup K)} [U.Normal]
    (hU : (absoluteGaloisGroupExtend K L σ).range = U) :
    Field.absoluteGaloisGroup K ⧸ U ≃* Gal(L/K) :=
  (QuotientGroup.congr U σ.fieldRange.fixingSubgroup (absoluteGaloisGroupRestrictEquiv K).toMulEquiv
    (hU ▸ map_range_absoluteGaloisGroupExtend K L σ)).trans
    (quotientFixingSubgroupFieldRangeEquiv K L σ)

/-- `absoluteGaloisGroupExtendQuotientEquiv` sends the class of `g` to the restriction along `σ`
of `g` read on the separable closure. -/
@[simp]
theorem absoluteGaloisGroupExtendQuotientEquiv_mk {U : Subgroup (Field.absoluteGaloisGroup K)}
    [U.Normal] (hU : (absoluteGaloisGroupExtend K L σ).range = U)
    (g : Field.absoluteGaloisGroup K) :
    absoluteGaloisGroupExtendQuotientEquiv K L σ hU g =
      σ.restrictNormalHom (absoluteGaloisGroupRestrictEquiv K g) := by
  rw [absoluteGaloisGroupExtendQuotientEquiv, MulEquiv.trans_apply]
  exact quotientFixingSubgroupFieldRangeEquiv_mk K L σ _

end TauCeti
