import SectionConjecture.Standard.OpenSubgroupProP
import SectionConjecture.PartI.PointedRestriction
import SectionConjecture.PartI.MetroDimension

/-!
# Open subgroups of the geometric pro-`p` group

Realize an open subgroup as the geometric group of an unramified cover over the
algebraic closure of the constants and compute its genus by Riemann–Hurwitz.
This is used for the trace map in draft §5.
-/

noncomputable section
namespace SectionConjecture
open TauCeti IntermediateField Module Algebra

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- The cover of an open subgroup `H` of `π₁(X)` surjecting onto `G_K` (draft §5, splitglobal.tex
l.96–98): its geometric group is `Δ_X ∩ H`, and Riemann–Hurwitz gives its genus. -/
theorem exists_geometric_cover [CharZero K] (hF : IsCurveFunctionField K F)
    (H : OpenSubgroup (Pi1 K F)) (hH : H.toSubgroup.map (pi1Res K F) = ⊤) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L), IsCurveFunctionField K L ∧
      2 * (genus K L : ℤ) - 2 = H.toSubgroup.index * (2 * (genus K F : ℤ) - 2) ∧
      ∃ ι : Pi1 K L →ₜ* Pi1 K F, Function.Injective ι ∧
        (pi1Res K L).ker.map ι.toMonoidHom = (pi1Res K F).ker ⊓ H.toSubgroup := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let E := IntermediateField.fixedField
    (H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F)))
  have : FiniteDimensional F E := finiteDimensional_fixedField_open_preimage H
  have hE := curve_of_finite_extension hF E (algebraic_mem_range_pointed_fixedField H hH)
  let t := RingHom.id (Kbar K F)
  obtain ⟨L, _, _, hL, hgL, e, w, hw, hbase⟩ :=
    exists_curve_constant_extension_genus_eq E hE (RingHom.id K) t (RingHom.ext fun _ ↦ rfl)
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hi' : (algebraMap K (Ω L)).comp (RingHom.id K) = e.comp (algebraMap K (Ω F)) := by
    refine RingHom.ext fun x ↦ ?_
    have h := hw (algebraMap K (Kbar K F) x)
    rw [show t (algebraMap K (Kbar K F) x) = algebraMap K (Kbar K F) x from rfl,
      w.commutes] at h
    exact h.symm
  have hsub : E.toSubfield.map e ≤ (algebraMap L (Ω L)).fieldRange := by
    rw [hbase]; exact le_sup_right
  have he : (algebraMap F (Ω F)).fieldRange.map e ≤ E.toSubfield.map e := by
    intro y hy
    obtain ⟨x, ⟨a, rfl⟩, rfl⟩ := Subfield.mem_map.mp hy
    exact Subfield.mem_map.mpr ⟨_, E.algebraMap_mem a, rfl⟩
  obtain ⟨j, hc, hj⟩ := exists_continuous_restriction e (le_trans he hsub)
  obtain ⟨δ, hδi, -, -, hδ⟩ := transfer_constants hL ⊤ t (MonoidHom.id (GK K F))
    Function.injective_id (MonoidHom.range_eq_top.mpr Function.surjective_id)
    (fun _ _ ↦ rfl) e w hw j hc hj
  have hker : (inertiaKernel K F).comap j = inertiaKernel K L := by
    refine le_antisymm ?_
      (inertiaKernel_le_comap_restriction hF (RingHom.id K) e hi' j hc hj)
    intro σ hσ
    have hres : res K L σ = 1 := hδi (by
      rw [← hδ, map_one]
      exact inertiaKernel_le_ker_res hσ)
    exact mem_inertiaKernel_of_geometric_restriction hF H hH hL (RingHom.id K) e hi' hbase
      σ hres (j σ) hσ (hj σ)
  have hconst (x : Kbar K F) : e x ∈ Kbar K L := by
    rw [hw]; exact (w (t x)).property
  obtain ⟨htr, hz⟩ := PartI.trdeg_one_of_pointed_baseChange hF hL E e hbase
  obtain ⟨ι, hι, hmap, -, -, -⟩ := exists_pi1_restriction H δ j hc hδ
    (surjective_res_of_curve hL) (image_geometric_restriction H e j hj hsub) hker
    (geometric_restriction_surjective H e j hj hbase hconst htr hz)
  refine ⟨L, inferInstance, inferInstance, hL, ?_, ι, hι, hmap⟩
  have hle : E ≤ fixedField (inertiaKernel K F) := fixedField_le fun x hx ↦ by
    change (x : Pi1 K F) ∈ H.toSubgroup
    rw [(QuotientGroup.eq_one_iff (N := inertiaKernel K F) x).mpr hx]
    exact one_mem _
  have hfix : E.fixingSubgroup = H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F)) :=
    InfiniteGalois.fixingSubgroup_fixedField
      ⟨_, H.isClosed.preimage QuotientGroup.continuous_mk⟩
  have hdeg : finrank F E = H.toSubgroup.index := by
    rw [finrank_eq_fixingSubgroup_index, hfix,
      Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]
  rw [hgL, ← hdeg]
  exact two_mul_genus_sub_two_eq_of_unramified hF hE
    (Standard.ramIndex_eq_one_of_le_fixedField hF _ hE hle)

namespace PartI

attribute [local instance] MarkedConstantExtension.field MarkedConstantExtension.algebra

/-- **Open subgroups of `Δ` are pro-`p` groups of curves** (draft §5, splitglobal.tex l.142–154):
after extending the constants to `K̄`, `U` is `GeomProP` of the corresponding cover. -/
theorem exists_curve_geomProP_equiv [CharZero K] (hF : IsCurveFunctionField K F) (p : ℕ)
    [Fact p.Prime] (U : Subgroup (GeomProP K F p)) (hU : IsOpen (U : Set (GeomProP K F p))) :
    ∃ (C E : Type) (_ : Field C) (_ : Field E) (_ : Algebra C E) (_ : CharZero E),
      IsCurveFunctionField C E ∧
      2 * (genus C E : ℤ) - 2 = U.index * (2 * (genus K F : ℤ) - 2) ∧
      Nonempty (GeomProP C E p ≃ₜ* U) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : CharZero (Kbar K F) :=
    charZero_of_injective_algebraMap (algebraMap K (Kbar K F)).injective
  obtain ⟨B⟩ := exists_markedConstantExtension hF (algebraMap K (Kbar K F))
    (RingHom.id (Kbar K F)) fun _ ↦ rfl
  have hone (g : GK (Kbar K F) B.fieldType) : B.γ g = 1 :=
    AlgEquiv.ext fun a ↦ (B.γ_mem_range (B.γ g)).mp ⟨g, rfl⟩ a
  have : Subsingleton (GK (Kbar K F) B.fieldType) :=
    ⟨fun g h ↦ B.γ_injective ((hone g).trans (hone h).symm)⟩
  have hker (x : Pi1 (Kbar K F) B.fieldType) : x ∈ (pi1Res (Kbar K F) B.fieldType).ker :=
    MonoidHom.mem_ker.mpr (Subsingleton.elim _ _)
  have hκmem (x : Pi1 (Kbar K F) B.fieldType) : B.ι x ∈ (pi1Res K F).ker := by
    rw [← B.ι_geometric]; exact ⟨x, hker x, rfl⟩
  let κ : Pi1 (Kbar K F) B.fieldType →ₜ* (pi1Res K F).ker :=
    { toMonoidHom := B.ι.toMonoidHom.codRestrict _ hκmem
      continuous_toFun := B.ι.continuous_toFun.subtype_mk _ }
  have hκi : Function.Injective κ := fun x y h ↦ B.ι_injective (congrArg Subtype.val h)
  have hκs : Function.Surjective κ := fun y ↦ by
    have hy : (y : Pi1 K F) ∈
        (pi1Res (Kbar K F) B.fieldType).ker.map B.ι.toMonoidHom :=
      (congrArg (fun S : Subgroup (Pi1 K F) ↦ (y : Pi1 K F) ∈ S) B.ι_geometric).mpr y.2
    obtain ⟨x, -, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩
  let H : OpenSubgroup (Pi1 (Kbar K F) B.fieldType) :=
    { toSubgroup := U.comap ((geomProPMk K F p).comp κ.toMonoidHom)
      isOpen' := hU.preimage ((continuous_geomProPMk K F p).comp κ.continuous_toFun) }
  have hindex : H.toSubgroup.index = U.index :=
    Subgroup.index_comap_of_surjective _ ((geomProPMk_surjective K F p).comp hκs)
  obtain ⟨E, _, _, hE, hgE, ι, hι, hmap⟩ := exists_geometric_cover B.curve H
    (eq_top_iff.mpr fun g _ ↦ ⟨1, one_mem _, Subsingleton.elim _ _⟩)
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap (Kbar K F) E).injective
  let f : (pi1Res (Kbar K F) E).ker →ₜ* (pi1Res K F).ker :=
    { toMonoidHom := (κ.toMonoidHom.comp ι.toMonoidHom).comp (pi1Res (Kbar K F) E).ker.subtype
      continuous_toFun :=
        (κ.continuous_toFun.comp ι.continuous_toFun).comp continuous_subtype_val }
  have hfi : Function.Injective f := fun x y h ↦ Subtype.ext (hι (hκi h))
  have hfr : f.toMonoidHom.range =
      Subgroup.comap (maximalProPQuotient.mk p (pi1Res K F).ker) U := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      have hx : ι.toMonoidHom (x : Pi1 (Kbar K F) E) ∈
          (pi1Res (Kbar K F) E).ker.map ι.toMonoidHom := ⟨x, x.2, rfl⟩
      rw [hmap] at hx
      exact hx.2
    · intro hy
      obtain ⟨z, rfl⟩ := hκs y
      have hz : z ∈ (pi1Res (Kbar K F) B.fieldType).ker ⊓ H.toSubgroup := ⟨hker z, hy⟩
      rw [← hmap] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      exact ⟨⟨x, hx⟩, rfl⟩
  have := compactSpace_ker_pi1Res K F
  have := totallyDisconnectedSpace_ker_pi1Res K F
  have := t2Space_pi1 K F
  have := compactSpace_ker_pi1Res (Kbar K F) E
  rw [hindex, B.genus_eq] at hgE
  exact ⟨Kbar K F, E, inferInstance, inferInstance, inferInstance, inferInstance, hE, hgE,
    Standard.nonempty_maximalProPQuotient_equiv_of_range_eq_comap f hfi U hfr⟩

end PartI
end SectionConjecture
end
