/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Mathlib.RingTheory.Flat.CategoryTheory
import SectionConjecture.Ported.TauCeti.Artin.Induction
import SectionConjecture.Ported.TauCeti.Artin.Permutation
import TauCeti.CategoryTheory.Action.Monoidal
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Projection
import TauCeti.RepresentationTheory.Induction.Permutation

/-!
# Tensoring a permutation class and inducing a restricted representation

Adapted from `TauCeti/RepresentationTheory/GrothendieckGroup/FDRep.lean` and
`TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/Projection.lean`
in TauCetiProject/TauCeti at `60d20a3f9e61779462285003ca03dae654693043`.
-/

open CategoryTheory MonoidalCategory
open scoped MonoidAlgebra

namespace TauCeti

universe u

variable {k G : Type u} [Field k] [Group G] [Finite G]

omit [Finite G] in
private theorem shortExact_tensorRight_fdRep {S : ShortComplex (FDRep k G)}
    (hS : S.ShortExact) (V : FDRep k G) : (S.map (tensorRight V)).ShortExact := by
  have hleft : (S.map (tensorLeft V)).ShortExact := by
    let F : FDRep k G ⥤ ModuleCat k :=
      Action.forget (FGModuleCat k) G ⋙ forget₂ (FGModuleCat k) (ModuleCat k)
    refine ShortExact.reflects_shortExact_of_faithful F ?_
    refine ShortComplex.shortExact_of_iso (S.mapNatIso (Functor.Monoidal.commTensorLeft F V)) ?_
    rw [ShortComplex.map_comp]
    exact (hS.map_of_exact F).map_of_exact (tensorLeft (F.obj V))
  exact ShortComplex.shortExact_of_iso (S.mapNatIso (BraidedCategory.tensorLeftIsoTensorRight V))
    hleft

/-- Tensor product on the right with a fixed finite-dimensional representation gives an additive
endomorphism of the exact Grothendieck group. -/
noncomputable def tensorRightK0 (B : FDRep k G) :
    ExactK0 (finiteModulesExactStructure k[G]) →+ ExactK0 (finiteModulesExactStructure k[G]) :=
  liftFDRepK0 (fun A ↦ fdRepClass (A ⊗ B)) fun {S} hS ↦ by
    have h := fdRepClass_shortExact (S := S.map (tensorRight B))
      (shortExact_tensorRight_fdRep hS B)
    change fdRepClass (S.X₂ ⊗ B) = fdRepClass (S.X₁ ⊗ B) + fdRepClass (S.X₃ ⊗ B) at h
    exact h

/-- Tensoring on the right by `B` sends the class of `A` to the class of `A ⊗ B`. -/
@[simp]
theorem tensorRightK0_fdRepClass (B A : FDRep k G) :
    tensorRightK0 B (fdRepClass A) = fdRepClass (A ⊗ B) :=
  liftFDRepK0_fdRepClass _ _ A

variable (k) in
private noncomputable def indTrivialFDRepIso (S : Subgroup G) :
    indFDRep (𝟙_ (FDRep k S)) ≅ FDRep.of (Representation.ofMulAction k G (G ⧸ S)) :=
  (forget₂ (FDRep k G) (Rep k G)).preimageIso
    (indFDRepForgetIso _ ≪≫ Rep.mkIso (indTrivialEquiv k S))

/-- Tensoring with the permutation class on `G/S` computes the induced restriction class. -/
theorem tensorRightK0_permK0_cosets (B : FDRep k G) (S : Subgroup G) :
    tensorRightK0 B (permK0 k G (G ⧸ S)) =
      indK0 k S (fdRepClass ((Action.res (FGModuleCat k) S.subtype).obj B)) := by
  let R := (Action.res (FGModuleCat k) S.subtype).obj B
  change tensorRightK0 B (fdRepClass (FDRep.of (Representation.ofMulAction k G (G ⧸ S)))) =
    indK0 k S (fdRepClass R)
  rw [tensorRightK0_fdRepClass, indK0_fdRepClass]
  apply fdRepClass_congr
  exact ((indTrivialFDRepIso k S).symm ⊗ᵢ Iso.refl B) ≪≫
    (indFDRepProjection (𝟙_ (FDRep k S)) B).symm ≪≫
    eqToIso (indFDRepFunctor_obj (𝟙_ (FDRep k S) ⊗ R)).symm ≪≫
    indFDRepFunctor.mapIso (λ_ R) ≪≫ eqToIso (indFDRepFunctor_obj R)

/-- Tensoring with the permutation class of a single point leaves the class unchanged. -/
theorem tensorRightK0_permK0_top (B : FDRep k G) :
    tensorRightK0 B (permK0 k G (G ⧸ (⊤ : Subgroup G))) = fdRepClass B := by
  let : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  rw [permK0_of_subsingleton]
  change tensorRightK0 B (fdRepClass (𝟙_ (FDRep k G))) = fdRepClass B
  rw [tensorRightK0_fdRepClass]
  exact fdRepClass_congr (λ_ B)

end TauCeti
