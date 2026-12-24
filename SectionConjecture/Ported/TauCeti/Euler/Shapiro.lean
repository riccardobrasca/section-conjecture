/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

import Mathlib.Algebra.Field.ZMod
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# The fixed field in the finite-quotient Shapiro argument

Adapted from `TauCeti/NumberTheory/ClassFieldTheory/Local/EulerCharacteristic/Shapiro.lean`
and `TauCeti/FieldTheory/Galois/AbsoluteGaloisGroup/FiniteExtension.lean`
at `60d20a3f9e61779462285003ca03dae654693043`.

Let `V` be an open normal subgroup of the absolute Galois group `G_F` and let `C` be a subgroup
of `G_F / V`. The open subgroup `shapiroOpenSubgroup F V C` is the preimage of `C` in `G_F`.
Write `shapiroField F V C` for its fixed field in the algebraic closure of `F`.

When the algebraic closure is Galois over `F`, the fixed field is finite of degree
`[G_F / V : C]` by `finrank_shapiroField`. Its inclusion factors through the separable closure
via `shapiroFieldEmbedding`. The image of its absolute Galois group under this embedding is
the preimage of `C` by `range_absoluteGaloisGroupExtend_shapiroFieldEmbedding`. These results
give the field interpretation of `TauCeti.ContinuousCohomology.indInflationShapiroIso`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, §VII.3,
  proof of (7.3.1).
* J. S. Milne, *Arithmetic Duality Theorems*, I, proof of Theorem 2.8.
-/

noncomputable section

namespace TauCeti

open IntermediateField

variable (K : Type*) [Field K] (L : Type*) [Field L] [Algebra K L]
  (σ : L →ₐ[K] SeparableClosure K) [FiniteDimensional K L]

/-! ### The embedding of Mathlib's absolute Galois groups -/

/-- **The absolute Galois group of a finite extension inside that of `K`**, along a `K`-embedding
`σ : L →ₐ[K] Kˢ`: identify `G_L` with the open subgroup of `G_K` fixing `σ(L)`, and include that
subgroup in `G_K`. The two absolute Galois groups use Mathlib's algebraic closures, while the
subgroup identification uses Tau Ceti's separable closures; `absoluteGaloisGroupRestrictEquiv`
transports between the two models. -/
def absoluteGaloisGroupExtend : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K :=
  (absoluteGaloisGroupRestrictEquiv K).symm.toMulEquiv.toMonoidHom.comp
    ((galoisSubgroup K L σ).toSubgroup.subtype.comp
      ((galoisSubgroupEquiv K L σ).toMulEquiv.toMonoidHom.comp
        (absoluteGaloisGroupRestrictEquiv L).toMulEquiv.toMonoidHom))

/-- Reading `absoluteGaloisGroupExtend` on separable closures gives the inclusion of the open
subgroup identified with `G_L`. -/
@[simp]
theorem absoluteGaloisGroupRestrictEquiv_absoluteGaloisGroupExtend
    (τ : Field.absoluteGaloisGroup L) :
    absoluteGaloisGroupRestrictEquiv K (absoluteGaloisGroupExtend K L σ τ) =
      (galoisSubgroupEquiv K L σ (absoluteGaloisGroupRestrictEquiv L τ) :
        AbsoluteGaloisGroup K) :=
  (absoluteGaloisGroupRestrictEquiv K).apply_symm_apply _

/-- The embedding of absolute Galois groups intertwines the actions on the identified separable
closures. -/
theorem absoluteGaloisGroupExtend_apply_separableClosureRingEquiv
    (τ : Field.absoluteGaloisGroup L) (x : SeparableClosure L) :
    absoluteGaloisGroupRestrictEquiv K (absoluteGaloisGroupExtend K L σ τ)
        (separableClosureRingEquiv K L σ x) =
      separableClosureRingEquiv K L σ (absoluteGaloisGroupRestrictEquiv L τ x) := by
  rw [absoluteGaloisGroupRestrictEquiv_absoluteGaloisGroupExtend]
  exact galoisSubgroupEquiv_apply_separableClosureRingEquiv K L σ _ x

/-- The embedding `G_L → G_K` induced by an embedding of a finite extension is continuous. -/
theorem continuous_absoluteGaloisGroupExtend : Continuous (absoluteGaloisGroupExtend K L σ) :=
  (absoluteGaloisGroupRestrictEquiv K).symm.continuous_toFun.comp <|
    continuous_subtype_val.comp <|
      (galoisSubgroupEquiv K L σ).continuous_toFun.comp
        (absoluteGaloisGroupRestrictEquiv L).continuous_toFun

/-- The map `G_L → G_K` induced by an embedding of a finite extension is injective. -/
theorem injective_absoluteGaloisGroupExtend :
    Function.Injective (absoluteGaloisGroupExtend K L σ) :=
  (absoluteGaloisGroupRestrictEquiv K).symm.injective.comp <|
    Subtype.val_injective.comp <|
      (galoisSubgroupEquiv K L σ).injective.comp
        (absoluteGaloisGroupRestrictEquiv L).injective

/-- **The image of `G_L` in `G_K`** is the open subgroup `galoisSubgroup K L σ` fixing `σ(L)`,
read in Mathlib's absolute Galois group through `absoluteGaloisGroupRestrictEquiv K`. -/
theorem mem_range_absoluteGaloisGroupExtend_iff {g : Field.absoluteGaloisGroup K} :
    g ∈ (absoluteGaloisGroupExtend K L σ).range ↔
      absoluteGaloisGroupRestrictEquiv K g ∈ galoisSubgroup K L σ := by
  refine ⟨?_, fun hg ↦ ?_⟩
  · rintro ⟨τ, rfl⟩
    rw [absoluteGaloisGroupRestrictEquiv_absoluteGaloisGroupExtend]
    exact (galoisSubgroupEquiv K L σ _).property
  · refine ⟨(absoluteGaloisGroupRestrictEquiv L).symm
      ((galoisSubgroupEquiv K L σ).symm ⟨absoluteGaloisGroupRestrictEquiv K g, hg⟩),
      (absoluteGaloisGroupRestrictEquiv K).injective ?_⟩
    rw [absoluteGaloisGroupRestrictEquiv_absoluteGaloisGroupExtend,
      ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply]

/-- **The image of `G_L` in `G_K` has index `[L : K]`.** -/
theorem index_range_absoluteGaloisGroupExtend :
    (absoluteGaloisGroupExtend K L σ).range.index = Module.finrank K L := by
  have h : (absoluteGaloisGroupExtend K L σ).range =
      (galoisSubgroup K L σ).toSubgroup.comap
        (absoluteGaloisGroupRestrictEquiv K).toMulEquiv.toMonoidHom :=
    Subgroup.ext fun _ ↦ mem_range_absoluteGaloisGroupExtend_iff K L σ
  rw [h, ← galoisSubgroup_index K L σ]
  apply Subgroup.index_comap_of_surjective
  exact (absoluteGaloisGroupRestrictEquiv K).surjective

/-- **`G_L` as a subgroup of `G_K`.** The embedding `absoluteGaloisGroupExtend K L σ` is an
isomorphism of topological groups onto any subgroup `U` of `G_K` that is its image: it is a
continuous injection from a compact group to a Hausdorff one. -/
def absoluteGaloisGroupExtendEquiv {U : Subgroup (Field.absoluteGaloisGroup K)}
    (hU : (absoluteGaloisGroupExtend K L σ).range = U) : Field.absoluteGaloisGroup L ≃ₜ* U :=
  have : T2Space (Field.absoluteGaloisGroup K) := krullTopology_t2
  let f := (absoluteGaloisGroupExtend K L σ).codRestrict U
    (fun x ↦ by rw [← hU]; exact ⟨x, rfl⟩)
  let e := MulEquiv.ofBijective f
    ⟨fun _ _ h ↦ injective_absoluteGaloisGroupExtend K L σ (congrArg Subtype.val h),
     fun y ↦ by
       obtain ⟨x, hx⟩ := (show y.val ∈ (absoluteGaloisGroupExtend K L σ).range from
         hU.symm ▸ y.property)
       exact ⟨x, Subtype.ext hx⟩⟩
  have hc : Continuous e := by
    apply continuous_induced_rng.2
    exact continuous_absoluteGaloisGroupExtend K L σ
  ⟨e, hc, hc.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv)⟩

/-- `absoluteGaloisGroupExtendEquiv` is `absoluteGaloisGroupExtend` with its codomain restricted
to the image. -/
@[simp]
theorem coe_absoluteGaloisGroupExtendEquiv_apply {U : Subgroup (Field.absoluteGaloisGroup K)}
    (hU : (absoluteGaloisGroupExtend K L σ).range = U) (g : Field.absoluteGaloisGroup L) :
    (absoluteGaloisGroupExtendEquiv K L σ hU g : Field.absoluteGaloisGroup K) =
      absoluteGaloisGroupExtend K L σ g := by
  rfl

end TauCeti

namespace TauCeti.ClassFieldTheory

universe u v w

variable (F : Type u) [Field F]
  (V : OpenNormalSubgroup (Field.absoluteGaloisGroup F))
  (C : Subgroup (Field.absoluteGaloisGroup F ⧸ V.toSubgroup))

/-- The open subgroup of `G_F` obtained as the preimage of `C ≤ G_F / V`. -/
noncomputable def shapiroOpenSubgroup : OpenSubgroup (Field.absoluteGaloisGroup F) :=
  (⟨C, by exact isOpen_discrete _⟩ : OpenSubgroup _).comap
    (QuotientGroup.mk' V.toSubgroup)
    QuotientGroup.continuous_mk

@[simp]
theorem shapiroOpenSubgroup_toSubgroup :
    (shapiroOpenSubgroup F V C).toSubgroup =
      C.comap (QuotientGroup.mk' V.toSubgroup) :=
  OpenSubgroup.toSubgroup_comap _ _ _

/-- The fixed field in an algebraic closure of the subgroup used by finite-quotient Shapiro. -/
noncomputable def shapiroField : IntermediateField F (AlgebraicClosure F) :=
  IntermediateField.fixedField (shapiroOpenSubgroup F V C).toSubgroup

/-- `shapiroField F V C` is the fixed field of `shapiroOpenSubgroup F V C`. -/
theorem shapiroField_def :
    shapiroField F V C = IntermediateField.fixedField (shapiroOpenSubgroup F V C).toSubgroup := by
  rw [shapiroField]

/-- An element lies in the Shapiro fixed field iff it is fixed by every element of `G_F` whose
image in `G_F / V` lies in `C`. -/
@[simp]
theorem mem_shapiroField {x : AlgebraicClosure F} :
    x ∈ shapiroField F V C ↔
      ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        (QuotientGroup.mk (σ : Field.absoluteGaloisGroup F) :
          Field.absoluteGaloisGroup F ⧸ V.toSubgroup) ∈ C → σ x = x := by
  rw [shapiroField_def]
  -- `Gal(AlgebraicClosure F/F)` and `G_F` carry different (defeq) group instances, so the
  -- membership condition cannot be rewritten by `simp`; it holds by `Subgroup.mem_comap`.
  exact IntermediateField.mem_fixedField_iff _ x

/-- The index of the preimage of `C` in `G_F` is the index of `C` in the finite quotient. -/
theorem shapiroOpenSubgroup_index :
    (shapiroOpenSubgroup F V C).toSubgroup.index = C.index := by
  rw [shapiroOpenSubgroup_toSubgroup]
  exact C.index_comap_of_surjective (QuotientGroup.mk'_surjective V.toSubgroup)

variable {F V C} in
/-- **The index of `C` is the degree of a field whose absolute Galois group is the preimage of
`C`.** If `L/F` is a finite extension embedded by `σ` and the image of `G_L` in `G_F` is the
preimage of `C`, then `[G_F / V : C] = [L : F]`. -/
theorem index_eq_finrank_of_range_absoluteGaloisGroupExtend_eq_comap {L : Type*} [Field L]
    [Algebra F L] [FiniteDimensional F L] {σ : L →ₐ[F] SeparableClosure F}
    (hσ : (absoluteGaloisGroupExtend F L σ).range = C.comap (QuotientGroup.mk' V.toSubgroup)) :
    C.index = Module.finrank F L := by
  rw [← shapiroOpenSubgroup_index, shapiroOpenSubgroup_toSubgroup, ← hσ,
    index_range_absoluteGaloisGroupExtend]

/-- The Shapiro fixed field is fixed exactly by the preimage of `C`. -/
theorem fixingSubgroup_shapiroField :
    (shapiroField F V C).fixingSubgroup = (shapiroOpenSubgroup F V C).toSubgroup := by
  rw [shapiroField_def]
  exact fixingSubgroup_fixedField (shapiroOpenSubgroup F V C).isClosed

/-- The degree of the Shapiro fixed field over `F` is the index of `C` in `G_F / V`. -/
theorem finrank_shapiroField [IsGalois F (AlgebraicClosure F)] :
    Module.finrank F (shapiroField F V C) = C.index := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, fixingSubgroup_shapiroField]
  exact shapiroOpenSubgroup_index F V C

/-- The Shapiro fixed field is a finite extension of `F`, of degree the index of `C`. -/
instance [IsGalois F (AlgebraicClosure F)] : FiniteDimensional F (shapiroField F V C) :=
  Module.finite_of_finrank_pos <| by
    rw [finrank_shapiroField, ← shapiroOpenSubgroup_index]
    exact Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero

/-- The inclusion of the Shapiro fixed field into the separable closure of `F`: when
`AlgebraicClosure F` is Galois over `F`, every element of it is separable over `F`. -/
noncomputable def shapiroFieldEmbedding [IsGalois F (AlgebraicClosure F)] :
    shapiroField F V C →ₐ[F] SeparableClosure F :=
  IntermediateField.inclusion fun x _ ↦
    (mem_separableClosure_iff (F := F)).2 (Algebra.IsSeparable.isSeparable F x)

/-- `shapiroFieldEmbedding` is the inclusion of subfields of `AlgebraicClosure F`. -/
@[simp]
theorem coe_shapiroFieldEmbedding_apply [IsGalois F (AlgebraicClosure F)]
    (x : shapiroField F V C) :
    (shapiroFieldEmbedding F V C x : AlgebraicClosure F) = x := by
  unfold shapiroFieldEmbedding
  exact IntermediateField.coe_inclusion _ x

/-- **The absolute Galois group of the Shapiro fixed field is the preimage of `C`.** Along the
inclusion `shapiroFieldEmbedding`, the image of `G_{K_C}` in `G_F` is the preimage of `C` in
`G_F`. -/
theorem range_absoluteGaloisGroupExtend_shapiroFieldEmbedding [IsGalois F (AlgebraicClosure F)] :
    (absoluteGaloisGroupExtend F (shapiroField F V C) (shapiroFieldEmbedding F V C)).range =
      C.comap (QuotientGroup.mk' V.toSubgroup) := by
  ext g
  rw [mem_range_absoluteGaloisGroupExtend_iff, mem_galoisSubgroup_iff,
    ← shapiroOpenSubgroup_toSubgroup, ← fixingSubgroup_shapiroField]
  -- `G_F` and `Gal(AlgebraicClosure F/F)` carry different (defeq) group instances, so the
  -- membership in the fixing subgroup is unfolded by `IntermediateField.mem_fixingSubgroup_iff`
  -- as a term, not rewritten.
  refine ⟨fun h ↦ (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx ↦ ?_,
    fun h x ↦ Subtype.ext ?_⟩
  · exact (coe_absoluteGaloisGroupRestrictEquiv_apply (K := F) g _).symm.trans
      (congrArg Subtype.val (h ⟨x, hx⟩))
  · exact (coe_absoluteGaloisGroupRestrictEquiv_apply (K := F) g _).trans
      ((IntermediateField.mem_fixingSubgroup_iff _ _).1 h x x.property)

end TauCeti.ClassFieldTheory
