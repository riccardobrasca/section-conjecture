/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import SectionConjecture.Ported.TauCeti.Artin.Cosets
import SectionConjecture.Ported.TauCeti.Artin.PermutationOps
import SectionConjecture.Ported.TauCeti.Artin.Tensor
import SectionConjecture.Ported.TauCeti.Lattice.Comparison
import TauCeti.GroupTheory.SpecificGroups.Cyclic.CoprimePart
import TauCeti.RepresentationTheory.CharacterTable.FixedPointCount
import TauCeti.RepresentationTheory.Induction.Artin.PermutationIdentity

/-!
# Detection by induction from cyclic subgroups of prime-to-characteristic order

Adapted from TauCetiProject/TauCeti at `60d20a3f9e61779462285003ca03dae654693043`:
* `TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/Artin.lean`
* `TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/Permutation/FixedPointCount.lean`
* `TauCeti/RepresentationTheory/Induction/Artin/Spanning.lean`

See Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, VII.3, (7.3.4),
and Milne, *Arithmetic Duality Theorems*, I, Lemma 2.10.
-/

open MulAction
open scoped MonoidAlgebra

namespace TauCeti

universe u

attribute [local instance] Finsupp.comapSMul Finsupp.comapMulAction
  Finsupp.comapDistribMulAction comapSMulCommClass

/-- For a finite group, equal fixed-point counts give equal exact Grothendieck classes for
permutation representations over any field. -/
theorem permK0_eq_of_forall_natCard_fixedBy_eq (k : Type u) [Field k]
    {G X Y : Type u} [Group G] [Finite G] [MulAction G X] [MulAction G Y] [Finite X] [Finite Y]
    (h : ∀ g : G, Nat.card (fixedBy X g) = Nat.card (fixedBy Y g)) :
    permK0 k G X = permK0 k G Y := by
  obtain ⟨p, hp⟩ := CharP.exists k
  have : CharP k p := hp
  rcases CharP.char_is_prime_or_zero k p with hprime | rfl
  · have : Fact p.Prime := ⟨hprime⟩
    have hℚ : Nonempty ((Representation.baseChange ℚ
        (Representation.ofDistribMulAction ℤ G (X →₀ ℤ))).Equiv
        (Representation.baseChange ℚ
          (Representation.ofDistribMulAction ℤ G (Y →₀ ℤ)))) := by
      obtain ⟨e⟩ := (nonempty_equiv_ofMulAction_iff_forall_natCard_fixedBy_eq ℚ).2 h
      exact ⟨((baseChangeComapEquiv ℤ ℚ G X).trans e).trans
        (baseChangeComapEquiv ℤ ℚ G Y).symm⟩
    rw [← reductionK0_finsupp_int, ← reductionK0_finsupp_int]
    exact reductionK0_eq_of_nonempty_equiv_baseChange_rat_of_charP k G p _ _ hℚ
  · have : CharZero k := CharP.charP_to_charZero k
    obtain ⟨e⟩ := (nonempty_equiv_ofMulAction_iff_forall_natCard_fixedBy_eq k).2 h
    rw [permK0_eq_of_equiv k X _ e, permK0_def]

section Expansion

variable (k G : Type u) [CommRing k] [Group G] [Finite G]

/-- The class of the positive Artin set is the sum of the positive parts of the Artin
coefficients times the corresponding coset classes. -/
theorem permK0_artinPositiveSet : permK0 k G (ArtinPositiveSet G) =
    ∑ᶠ C : Subgroup G,
      (C.artinCoeff * (Nat.card C : ℤ)).toNat • permK0 k G (G ⧸ C) := by
  classical
  let := Fintype.ofFinite (Subgroup G)
  delta ArtinPositiveSet instMulActionArtinPositiveSet
  simp only [permK0_sigma, permK0_sigma_fin, finsum_eq_sum_of_fintype]

/-- The class of the negative Artin set is the sum of `|G|` fixed points and the negative parts
of the Artin coefficients times the corresponding coset classes. -/
theorem permK0_artinNegativeSet :
    permK0 k G (ArtinNegativeSet G) =
      Nat.card G • permK0 k G (G ⧸ (⊤ : Subgroup G)) +
        ∑ᶠ C : Subgroup G,
          (-(C.artinCoeff * (Nat.card C : ℤ))).toNat • permK0 k G (G ⧸ C) := by
  classical
  let := Fintype.ofFinite (Subgroup G)
  delta ArtinNegativeSet instMulActionArtinNegativeSet
  simp only [permK0_sum, permK0_sigma, permK0_sigma_fin, finsum_eq_sum_of_fintype]

end Expansion

section Field

variable (k G : Type u) [Field k] [Group G] [Finite G]

/-- The positive and negative Artin sets have equal permutation classes over every field. -/
theorem permK0_artinPositiveSet_eq_artinNegativeSet :
    permK0 k G (ArtinPositiveSet G) = permK0 k G (ArtinNegativeSet G) :=
  permK0_eq_of_forall_natCard_fixedBy_eq k
    card_fixedBy_artinPositiveSet_eq_card_fixedBy_artinNegativeSet

/-- **Artin's signed permutation identity in the exact Grothendieck group over every field.** -/
theorem natCard_nsmul_permK0_quotient_top_eq_sum_artinCoeff :
    Nat.card G • permK0 k G (G ⧸ (⊤ : Subgroup G)) =
      ∑ᶠ C : Subgroup G,
        (C.artinCoeff * (Nat.card C : ℤ)) • permK0 k G (G ⧸ C) := by
  classical
  let := Fintype.ofFinite (Subgroup G)
  have h := permK0_artinPositiveSet_eq_artinNegativeSet k G
  rw [permK0_artinPositiveSet, permK0_artinNegativeSet] at h
  simp only [finsum_eq_sum_of_fintype] at h ⊢
  calc
    Nat.card G • permK0 k G (G ⧸ (⊤ : Subgroup G)) =
        (∑ C : Subgroup G,
            (C.artinCoeff * (Nat.card C : ℤ)).toNat • permK0 k G (G ⧸ C)) -
          ∑ C : Subgroup G,
            (-(C.artinCoeff * (Nat.card C : ℤ))).toNat • permK0 k G (G ⧸ C) := by
              rw [h]
              abel
    _ = ∑ C : Subgroup G,
          ((C.artinCoeff * (Nat.card C : ℤ)).toNat • permK0 k G (G ⧸ C) -
            (-(C.artinCoeff * (Nat.card C : ℤ))).toNat • permK0 k G (G ⧸ C)) := by
              rw [Finset.sum_sub_distrib]
    _ = ∑ C : Subgroup G,
          (C.artinCoeff * (Nat.card C : ℤ)) • permK0 k G (G ⧸ C) := by
      apply Finset.sum_congr rfl
      intro C _
      rw [← natCast_zsmul, ← natCast_zsmul, sub_eq_add_neg, ← sub_zsmul,
        Int.toNat_sub_toNat_neg]

end Field

/-- Two additive invariants with torsion-free target agree if they agree after induction
from every cyclic subgroup of order prime to the characteristic. -/
theorem eq_of_comp_indK0_eq_of_cyclic_coprime {k G : Type u} [Field k] [Group G] [Finite G]
    (p : ℕ) [CharP k p] {M : Type*} [AddCommGroup M] [IsAddTorsionFree M]
    {f g : ExactK0 (finiteModulesExactStructure k[G]) →+ M}
    (h : ∀ D : Subgroup G, IsCyclic D ∧ ¬ p ∣ Nat.card D →
      f.comp (indK0 k D) = g.comp (indK0 k D)) : f = g := by
  classical
  let := Fintype.ofFinite (Subgroup G)
  apply hom_ext_fdRep
  intro B
  change f (fdRepClass B) = g (fdRepClass B)
  refine nsmul_right_injective (Nat.card_pos (α := G)).ne' ?_
  simp only [← map_nsmul]
  have hsum := congrArg (tensorRightK0 B) (natCard_nsmul_permK0_quotient_top_eq_sum_artinCoeff k G)
  simp only [finsum_eq_sum_of_fintype, map_nsmul, map_sum, map_zsmul,
    tensorRightK0_permK0_top] at hsum
  rw [hsum]
  simp only [map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  by_cases hC : IsCyclic C
  · have := hC
    obtain ⟨D, hDcyc, hDp, hcard⟩ : ∃ D : Subgroup G, IsCyclic D ∧ ¬ p ∣ Nat.card D ∧
        Nat.card C • permK0 k G (G ⧸ C) = Nat.card D • permK0 k G (G ⧸ D) := by
      rcases CharP.char_is_prime_or_zero k p with hprime | rfl
      · have : Fact p.Prime := ⟨hprime⟩
        obtain ⟨D, hDC, hDn, hDp, hpow, -⟩ := exists_coprimePart_of_isCyclic hprime (C := C)
        have := hDn
        refine ⟨D, Subgroup.isCyclic_of_le hDC, hDp, ?_⟩
        have hmul := (D.subgroupOf C).index_mul_card
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hDC).toEquiv] at hmul
        rw [permK0_cosets_eq_relIndex_nsmul p hDC hpow, ← mul_nsmul]
        exact congrArg (fun m : ℕ ↦ m • permK0 k G (G ⧸ C)) hmul.symm
      · exact ⟨C, hC, by simpa using (Nat.card_pos (α := C)).ne', rfl⟩
    have hcard' := congrArg (tensorRightK0 B) hcard
    simp only [map_nsmul] at hcard'
    have hD (A : ExactK0 (finiteModulesExactStructure k[D])) :
        f (indK0 k D A) = g (indK0 k D A) := DFunLike.congr_fun (h D ⟨hDcyc, hDp⟩) A
    simp only [mul_smul, natCast_zsmul, ← map_nsmul, hcard']
    simp only [map_nsmul, tensorRightK0_permK0_cosets, hD]
  · simp [C.artinCoeff_eq_zero_of_not_isCyclic hC]

end TauCeti
