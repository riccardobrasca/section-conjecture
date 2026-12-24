/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import SectionConjecture.Ported.TauCeti.Artin.Tensor
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Rep.TensorShortExact
import Mathlib.Algebra.Category.ModuleCat.Free
import Mathlib.RingTheory.PicardGroup

/-!
# Tensor invariants of equivariant power classes

Adapted from `TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/Invariants.lean`
and `TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/TensorInvariants.lean`
at TauCetiProject/TauCeti commit `60d20a3f9e61779462285003ca03dae654693043`.
The argument uses invariant dimension and tensoring as additive maps on the exact
Grothendieck group.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct
open scoped MonoidAlgebra

/-! The invariant vectors are the maps from the trivial line, as in
`TauCeti/RepresentationTheory/Invariants.lean` at the same upstream revision. -/

namespace Rep

variable {k G : Type*} [Field k] [Group G]

/-- Evaluation at one identifies maps from the trivial line with invariant vectors. -/
def trivialHomEquivInvariants (A : Rep k G) :
    (Rep.trivial k G k ⟶ A) ≃ₗ[k] A.ρ.invariants where
  toFun f := ⟨f.hom 1, fun g ↦ by simpa using (hom_comm_apply f g 1).symm⟩
  invFun x := Rep.ofHom
    ⟨LinearMap.toSpanSingleton k A x, fun g ↦ LinearMap.ext fun r ↦ by simp [x.property g]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext_ring <| one_smul k _
  right_inv x := Subtype.ext (one_smul k (x : A))

end Rep

namespace TauCeti

universe u

variable {k G : Type u} [Field k] [Group G] [Finite G] [NeZero (Nat.card G : k)]

/-- Invariant dimension is additive on short exact sequences when the group order is invertible. -/
private theorem finrank_invariants_add_of_shortExact {S : ShortComplex (FDRep k G)}
    (hS : S.ShortExact) :
    Module.finrank k (Representation.invariants S.X₂.ρ) =
      Module.finrank k (Representation.invariants S.X₁.ρ) +
        Module.finrank k (Representation.invariants S.X₃.ρ) := by
  let : Fintype G := Fintype.ofFinite G
  let : Invertible (Fintype.card G : k) :=
    invertibleOfNonzero (Nat.card_eq_fintype_card (α := G) ▸ NeZero.ne (Nat.card G : k))
  let T := S.map (forget₂ (FDRep k G) (Rep k G))
  have hT : T.ShortExact := hS.map_of_exact _
  let F := Rep.invariantsFunctor k G
  have hf := (Rep.mono_iff_injective T.f).1 hT.mono_f
  have hg := (Rep.epi_iff_surjective T.g).1 hT.epi_g
  have hfg := (Rep.exact_iff_function_exact T).1 hT.exact
  have hi : (T.map F).ShortExact := by
    refine ModuleCat.shortComplex_shortExact _ (fun y ↦ ?_) (fun x y h ↦ ?_) (fun y ↦ ?_)
    · constructor
      · intro hy
        obtain ⟨x, hx⟩ := (hfg y.val).1 (congrArg Subtype.val hy)
        refine ⟨⟨x, fun g ↦ hf ?_⟩, Subtype.ext hx⟩
        rw [Rep.hom_comm_apply, hx]
        exact y.property g
      · rintro ⟨x, rfl⟩
        apply Subtype.ext
        exact (hfg _).2 ⟨x.val, rfl⟩
    · exact Subtype.ext (hf (congrArg Subtype.val h))
    · obtain ⟨x, hx⟩ := hg y.val
      refine ⟨⟨T.X₂.ρ.averageMap x, T.X₂.ρ.averageMap_invariant x⟩, Subtype.ext ?_⟩
      change T.g.hom (T.X₂.ρ.averageMap x) = y.val
      have havg : T.g.hom (T.X₂.ρ.averageMap x) = T.X₃.ρ.averageMap (T.g.hom x) := by
        rw [Representation.averageMap_eq_invOf_card_smul_norm,
          Representation.averageMap_eq_invOf_card_smul_norm, LinearMap.smul_apply,
          LinearMap.smul_apply, map_smul]
        congr 1
        simp [Representation.norm, LinearMap.sum_apply, Rep.hom_comm_apply]
      rw [havg, hx, T.X₃.ρ.averageMap_id _ y.property]
  have : Module.Finite k (T.map F).X₁ :=
    Module.Finite.of_injective (Representation.invariants S.X₁.ρ).subtype Subtype.coe_injective
  have : Module.Finite k (T.map F).X₃ :=
    Module.Finite.of_injective (Representation.invariants S.X₃.ρ).subtype Subtype.coe_injective
  exact ModuleCat.free_shortExact_finrank_add hi rfl rfl

/-- Invariant dimension as an additive map on the exact Grothendieck group. -/
def finrankInvariantsK0 : ExactK0 (finiteModulesExactStructure k[G]) →+ ℤ :=
  liftFDRepK0 (fun V ↦ (Module.finrank k (Representation.invariants V.ρ) : ℤ))
    fun {_} hS ↦ by exact_mod_cast finrank_invariants_add_of_shortExact hS

/-- This map calculates invariant dimension on the class of an actual representation. -/
@[simp]
theorem finrankInvariantsK0_fdRepClass (V : FDRep k G) :
    finrankInvariantsK0 (fdRepClass V) = Module.finrank k (Representation.invariants V.ρ) :=
  liftFDRepK0_fdRepClass _ _ V

/-- Tensoring on the right, followed by invariant dimension, is additive on classes. -/
def finrankTensorInvariantsK0 (A : FDRep k G) :
    ExactK0 (finiteModulesExactStructure k[G]) →+ ℤ :=
  finrankInvariantsK0.comp (tensorRightK0 A)

/-- The tensor-invariant map calculates the invariant dimension of the tensor product. -/
@[simp]
theorem finrankTensorInvariantsK0_fdRepClass (A V : FDRep k G) :
    finrankTensorInvariantsK0 A (fdRepClass V) =
      Module.finrank k (Representation.invariants (V ⊗ A).ρ) := by
  simp [finrankTensorInvariantsK0]

/-! Induction preserves invariant dimension by the second Frobenius reciprocity. This is the
invariant specialization in `TauCeti/RepresentationTheory/Induction/FrobeniusReciprocity.lean`
at the same upstream revision. -/

omit [NeZero (Nat.card G : k)] in
private theorem finrank_invariants_indFDRep {S : Subgroup G} (A : FDRep k S) :
    Module.finrank k (Representation.invariants (indFDRep A).ρ) =
      Module.finrank k (Representation.invariants A.ρ) := by
  have h {H : Type u} [Group H] (B : FDRep k H) :
      Module.finrank k (FDRep.of (Representation.trivial k H k) ⟶ B) =
        Module.finrank k (Representation.invariants B.ρ) :=
    ((FDRep.forget₂HomLinearEquiv _ B).symm.trans
      (Rep.trivialHomEquivInvariants ((forget₂ (FDRep k H) (Rep k H)).obj B))).finrank_eq
  rw [← h, ← h]
  exact (finrank_hom_resFDRep A (FDRep.of (Representation.trivial k G k))).symm

/-- Tensoring with the regular representation and taking invariants gives the original
dimension. -/
theorem finrankTensorInvariantsK0_regular (V : FDRep k G) :
    finrankTensorInvariantsK0 V (permK0 k G G) = Module.finrank k V := by
  let S : Subgroup G := ⊥
  let R : FDRep k S := resFDRep S V
  have hperm : permK0 k G G = permK0 k G (G ⧸ S) :=
    permK0_congr k (QuotientGroup.quotientBot (G := G)).symm.toEquiv fun _ _ ↦ rfl
  have htop : Representation.invariants R.ρ = ⊤ := by
    refine eq_top_iff.2 fun v _ g ↦ ?_
    rw [Subsingleton.elim g 1, map_one]
    rfl
  rw [hperm, finrankTensorInvariantsK0, AddMonoidHom.comp_apply,
    tensorRightK0_permK0_cosets, indK0_fdRepClass, finrankInvariantsK0_fdRepClass]
  change (Module.finrank k (Representation.invariants (indFDRep R).ρ) : ℤ) = _
  rw [finrank_invariants_indFDRep, htop, finrank_top]
  rfl

omit [Finite G] [NeZero (Nat.card G : k)] in
private theorem fdRepClass_unit :
    fdRepClass (𝟙_ (FDRep k G)) = permK0 k G PUnit := by
  rw [permK0_of_subsingleton]
  rfl

private def dualTprodLineEquiv {V : Type u} [AddCommGroup V] [Module k V]
    [Module.Invertible k V] (ρ : Representation k G V) :
    (ρ.dual.tprod ρ).Equiv (Representation.trivial k G k) :=
  .mk (Module.Invertible.linearEquiv k V) fun g ↦ TensorProduct.ext' fun f v ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply, Representation.tprod_apply,
      TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, Module.Invertible.linearEquiv,
      LinearEquiv.ofBijective_apply, contractLeft_apply, Representation.dual_apply,
      Module.Dual.transpose_apply, Representation.trivial_apply]
    rw [Representation.inv_self_apply]

/-- The invariant dimension after taking the dual-line twist and tensoring with a test
representation follows by evaluating the three terms of the power-class identity. -/
theorem finrank_invariants_tprod_of_powerClass (M P H A : FDRep k G)
    (hM : Module.finrank k M = 1)
    (hH : H ≅ FDRep.of (Representation.dual M.ρ) ⊗ P) (c : ℕ)
    (hP : fdRepClass P = permK0 k G PUnit + fdRepClass M + c • permK0 k G G) :
    (Module.finrank k (Representation.invariants (H ⊗ A : FDRep k G).ρ) : ℤ) =
      Module.finrank k (Representation.invariants (FDRep.of (Representation.dual M.ρ) ⊗ A : FDRep k G).ρ) +
        Module.finrank k (Representation.invariants A.ρ) + c * Module.finrank k A := by
  let D := FDRep.of (Representation.dual M.ρ)
  let B : FDRep k G := D ⊗ A
  have hB : Module.finrank k B = Module.finrank k A := by
    change Module.finrank k (TensorProduct k (Module.Dual k M) A) = Module.finrank k A
    simp [Module.finrank_tensorProduct, Subspace.dual_finrank_eq, hM]
  have : Module.Invertible k M :=
    .congr (LinearEquiv.ofFinrankEq k M (by rw [Module.finrank_self, hM]))
  let e : D ⊗ M ≅ 𝟙_ (FDRep k G) :=
    (forget₂ (FDRep k G) (Rep k G)).preimageIso (Rep.mkIso (dualTprodLineEquiv M.ρ))
  have ht : fdRepClass (H ⊗ A) = fdRepClass (P ⊗ B) := by
    exact fdRepClass_congr ((hH ⊗ᵢ Iso.refl A) ≪≫
      ((β_ D P) ⊗ᵢ Iso.refl A) ≪≫ α_ P D A)
  have hc : fdRepClass (M ⊗ B) = fdRepClass A := by
    exact fdRepClass_congr ((α_ M D A).symm ≪≫ ((β_ M D) ⊗ᵢ Iso.refl A) ≪≫
      (e ⊗ᵢ Iso.refl A) ≪≫ λ_ A)
  have hu : finrankTensorInvariantsK0 B (permK0 k G PUnit) =
      Module.finrank k (Representation.invariants B.ρ) := by
    rw [← fdRepClass_unit, finrankTensorInvariantsK0, AddMonoidHom.comp_apply,
      tensorRightK0_fdRepClass, fdRepClass_congr (λ_ B), finrankInvariantsK0_fdRepClass]
  have hm : finrankTensorInvariantsK0 B (fdRepClass M) =
      Module.finrank k (Representation.invariants A.ρ) := by
    rw [finrankTensorInvariantsK0, AddMonoidHom.comp_apply,
      tensorRightK0_fdRepClass, hc, finrankInvariantsK0_fdRepClass]
  rw [← finrankInvariantsK0_fdRepClass, ht, ← tensorRightK0_fdRepClass,
    ← AddMonoidHom.comp_apply, ← finrankTensorInvariantsK0, hP]
  rw [map_add, map_add, map_nsmul, hu, hm, finrankTensorInvariantsK0_regular, hB,
    nsmul_eq_mul]

end TauCeti
