/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Mathlib.CategoryTheory.Adjunction.Unique
import SectionConjecture.Ported.TauCeti.Artin.Induction
import SectionConjecture.Ported.TauCeti.Artin.Permutation
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.PowerOrder
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.Transitivity

/-!
# The permutation classes of cosets under induction and prime-power quotients

Adapted from TauCetiProject/TauCeti at `60d20a3f9e61779462285003ca03dae654693043`:
* `TauCeti/RepresentationTheory/Induction/Transitivity.lean`
* `TauCeti/RepresentationTheory/Induction/Permutation.lean`
* `TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/Permutation/PrimePower.lean`
-/

open CategoryTheory MonoidalCategory
open scoped MonoidAlgebra

namespace TauCeti

universe u

variable {k G : Type u} [Field k] [Group G] [Finite G]

private noncomputable def indAlongMulEquivIso {H : Type u} [Group H] (e : G ≃* H) :
    Rep.indFunctor k e.toMonoidHom ≅ Rep.resFunctor e.symm.toMonoidHom :=
  (Rep.indResAdjunction k e.toMonoidHom).leftAdjointUniq
      ((resFunctorEquiv e).symm.toAdjunction.ofNatIsoRight
        (eqToIso (resFunctorEquiv_functor e))) ≪≫
    eqToIso (resFunctorEquiv_inverse e)

private noncomputable def indCosetStageIso {D C : Subgroup G} (h : D ≤ C) :
    Rep.indFunctor k (D.subgroupOf C).subtype ⋙ Rep.indFunctor k C.subtype ≅
      Rep.resFunctor (Subgroup.subgroupOfEquivOfLe h).symm.toMonoidHom ⋙
        Rep.indFunctor k D.subtype :=
  let e := Subgroup.subgroupOfEquivOfLe h
  Rep.indFunctorCompIso (D.subgroupOf C).subtype C.subtype ≪≫
    eqToIso (congrArg (Rep.indFunctor k) (show C.subtype.comp (D.subgroupOf C).subtype =
      D.subtype.comp e.toMonoidHom from rfl)) ≪≫
    (Rep.indFunctorCompIso e.toMonoidHom D.subtype).symm ≪≫
    Functor.isoWhiskerRight (indAlongMulEquivIso (k := k) e) (Rep.indFunctor k D.subtype)

private noncomputable def indCosetEquiv {D C : Subgroup G} (h : D ≤ C) :
    ((Representation.ofMulAction k C (C ⧸ D.subgroupOf C)).ind C.subtype).Equiv
      (Representation.ofMulAction k G (G ⧸ D)) :=
  (Representation.equivOfIso ((Rep.indFunctor k C.subtype).mapIso
    (Rep.mkIso (indTrivialEquiv k (D.subgroupOf C)).symm))).trans
    ((Representation.equivOfIso ((indCosetStageIso (k := k) h).app
      (Rep.trivial k (D.subgroupOf C) k))).trans (indTrivialEquiv k D))

/-- Inducing the permutation class on `C/(D ∩ C)` gives the permutation class on `G/D`
when `D ≤ C`. -/
theorem indK0_permK0_cosets {D C : Subgroup G} (h : D ≤ C) :
    indK0 k C (permK0 k C (C ⧸ D.subgroupOf C)) = permK0 k G (G ⧸ D) := by
  let A := FDRep.of (Representation.ofMulAction k C (C ⧸ D.subgroupOf C))
  let B := FDRep.of (Representation.ofMulAction k G (G ⧸ D))
  change indK0 k C (fdRepClass A) = fdRepClass B
  rw [indK0_fdRepClass]
  apply fdRepClass_congr
  exact (forget₂ (FDRep k G) (Rep k G)).preimageIso
    (indFDRepForgetIso A ≪≫ Rep.mkIso (indCosetEquiv (k := k) h))

/-- Inducing the trivial representation gives the permutation class of the cosets. -/
theorem indK0_trivial_fdRep (C : Subgroup G) :
    indK0 k C (fdRepClass (𝟙_ (FDRep k C))) = permK0 k G (G ⧸ C) := by
  let B := FDRep.of (Representation.ofMulAction k G (G ⧸ C))
  change indK0 k C (fdRepClass (𝟙_ (FDRep k C))) = fdRepClass B
  rw [indK0_fdRepClass]
  apply fdRepClass_congr
  exact (forget₂ (FDRep k G) (Rep k G)).preimageIso
    (indFDRepForgetIso _ ≪≫ Rep.mkIso (indTrivialEquiv k C))

/-- A normal quotient of `p`-power exponent has permutation class equal to its index times the
trivial class. -/
private theorem permK0_quotient_eq_index_nsmul (p : ℕ) [Fact p.Prime] [CharP k p]
    (D : Subgroup G) [D.Normal] (hpow : ∀ g : G, ∃ n : ℕ, g ^ p ^ n ∈ D) :
    permK0 k G (G ⧸ D) = D.index • fdRepClass (𝟙_ (FDRep k G)) := by
  classical
  let := Fintype.ofFinite (G ⧸ D)
  have hρ : ∀ g : G, ∃ n : ℕ,
      Representation.ofMulAction k G (G ⧸ D) g ^ p ^ n = 1 := by
    intro g
    obtain ⟨n, hn⟩ := hpow g
    refine ⟨n, ?_⟩
    rw [← map_pow]
    apply (MonoidAlgebra.basis (G ⧸ D) k).ext
    intro q
    simp only [MonoidAlgebra.basis_apply, Representation.ofMulAction_single,
      Module.End.one_apply]
    congr 1
    induction q using Quotient.inductionOn with
    | h x =>
      rw [MulAction.Quotient.smul_mk]
      apply QuotientGroup.eq.mpr
      simpa [mul_inv_rev, mul_assoc] using
        (inferInstance : D.Normal).conj_mem (g ^ p ^ n)⁻¹ (D.inv_mem hn) x⁻¹
  have h := exactK0_asModule_eq_finrank_nsmul_of_forall_pow_eq_one p
    (Representation.ofMulAction k G (G ⧸ D)) hρ
  rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (G ⧸ D) k),
    Fintype.card_eq_nat_card, ← D.index_eq_card] at h
  exact h

/-- If `D` is normal in `C` and `C/D` has `p`-power exponent, the permutation class on `G/D`
is the relative index `[C : D]` times the permutation class on `G/C`. -/
theorem permK0_cosets_eq_relIndex_nsmul (p : ℕ) [Fact p.Prime] [CharP k p]
    {D C : Subgroup G} (h : D ≤ C) [(D.subgroupOf C).Normal]
    (hpow : ∀ c ∈ C, ∃ n : ℕ, c ^ p ^ n ∈ D) :
    permK0 k G (G ⧸ D) = D.relIndex C • permK0 k G (G ⧸ C) := by
  rw [← indK0_permK0_cosets (k := k) h,
    permK0_quotient_eq_index_nsmul p (D.subgroupOf C) (fun c ↦ hpow c c.property),
    map_nsmul, indK0_trivial_fdRep]
  rfl

end TauCeti
