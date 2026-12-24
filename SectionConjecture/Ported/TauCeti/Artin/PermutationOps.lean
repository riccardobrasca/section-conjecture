/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.Algebra.Group.Action.Sum
import Mathlib.Data.Fintype.Option
import SectionConjecture.Ported.TauCeti.Artin.Permutation
import SectionConjecture.Ported.TauCeti.Lattice.Exact
import TauCeti.Algebra.Category.FGModuleCat.Zero

/-!
# Disjoint unions and permutation classes

Adapted from TauCetiProject/TauCeti at `60d20a3f9e61779462285003ca03dae654693043`:
* `TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/Permutation/Basic.lean`
* `TauCeti/RepresentationTheory/AsModule.lean`
* `TauCeti/RepresentationTheory/Rep/OfMulAction.lean`
-/

open CategoryTheory
open scoped MonoidAlgebra

namespace TauCeti

universe u

section Product

variable {k G V W : Type u} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {ρ : Representation k G V} {σ : Representation k G W}

variable (ρ σ) in
/-- **The module of a product representation is equivalent to the product of the modules.** -/
noncomputable def _root_.Representation.prodAsModuleEquiv :
    (ρ.prod σ).asModule ≃ₗ[k[G]] ρ.asModule × σ.asModule where
  toAddEquiv := ((ρ.prod σ).asModuleEquiv ≪≫ₗ
    ρ.asModuleEquiv.symm.prodCongr σ.asModuleEquiv.symm).toAddEquiv
  map_smul' :=
    ((_root_.Representation.IntertwiningMap.equivLinearMapAsModule _ _
        (_root_.Representation.IntertwiningMap.fst k ρ σ)).prod
      (_root_.Representation.IntertwiningMap.equivLinearMapAsModule _ _
        (_root_.Representation.IntertwiningMap.snd k ρ σ))).map_smul

end Product

section Sum

variable (k : Type u) [CommRing k] {G : Type u} [Monoid G]
variable {X Y : Type u} [MulAction G X] [MulAction G Y]

/-- The permutation representation on a disjoint union of `G`-sets is the product of the
permutation representations on the two pieces. -/
noncomputable def ofMulActionSumEquiv :
    (Representation.ofMulAction k G (X ⊕ Y)).Equiv
      ((Representation.ofMulAction k G X).prod (Representation.ofMulAction k G Y)) :=
  .mk ((MonoidAlgebra.coeffLinearEquiv k).trans <| (Finsupp.sumFinsuppLEquivProdFinsupp k).trans <|
      ((MonoidAlgebra.coeffLinearEquiv k).prodCongr (MonoidAlgebra.coeffLinearEquiv k)).symm)
    fun _ ↦ by ext (_ | _) <;> simp [Representation.ofMulAction_single]

variable (X Y) [Finite X] [Finite Y]

/-- **The permutation class is additive in disjoint unions.** -/
@[simp]
theorem permK0_sum : permK0 k G (X ⊕ Y) = permK0 k G X + permK0 k G Y := by
  let : Module.Finite k[G]
      ((Representation.ofMulAction k G X).prod (Representation.ofMulAction k G Y)).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  let : Module.Finite k[G] (Representation.ofMulAction k G X).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  let : Module.Finite k[G] (Representation.ofMulAction k G Y).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  rw [permK0_eq_of_equiv k _ _ (ofMulActionSumEquiv k), permK0_def, permK0_def,
    ← exactK0_fgModuleCat_prod]
  exact ExactK0.of_congr (Representation.prodAsModuleEquiv _ _).toFGModuleCatIso

/-- The permutation class of the empty `G`-set is `0`. -/
@[simp]
theorem permK0_of_isEmpty (X : Type u) [MulAction G X] [IsEmpty X] : permK0 k G X = 0 :=
  ExactK0.of_eq_zero_of_isZero <| FGModuleCat.isZero_of_subsingleton _ <|
    ((Representation.ofMulAction k G X).asModuleEquiv.trans
      (MonoidAlgebra.coeffLinearEquiv k)).toEquiv.subsingleton

/-- **The permutation class of a finite disjoint union** is the sum of the classes of the pieces. -/
@[simp]
theorem permK0_sigma {ι : Type u} [Fintype ι] (X : ι → Type u) [∀ i, MulAction G (X i)]
    [∀ i, Finite (X i)] : permK0 k G (Σ i, X i) = ∑ i, permK0 k G (X i) := by
  revert X
  refine Fintype.induction_empty_option (P := fun ι _ ↦ ∀ (X : ι → Type u)
    [∀ i, MulAction G (X i)] [∀ i, Finite (X i)],
      permK0 k G (Σ i, X i) = ∑ i, permK0 k G (X i)) ?_ ?_ ?_ ι
  · intro α β _ e ih X _ _
    let : Fintype α := .ofEquiv β e.symm
    rw [← permK0_congr k (Equiv.sigmaCongrLeft e) fun _ _ ↦ rfl, ih, ← e.sum_comp]
  · intro X _ _
    simp [permK0_of_isEmpty]
  · intro α _ ih X _ _
    -- Split off the summand at `none`.
    let e : (Σ i, X i) ≃ X none ⊕ Σ i, X (some i) :=
      { toFun := fun | ⟨none, x⟩ => .inl x | ⟨some i, x⟩ => .inr ⟨i, x⟩
        invFun := fun | .inl x => ⟨none, x⟩ | .inr ⟨i, x⟩ => ⟨some i, x⟩
        left_inv := by rintro ⟨_ | i, x⟩ <;> rfl
        right_inv := by rintro (x | ⟨i, x⟩) <;> rfl }
    rw [Fintype.sum_option, ← ih, ← permK0_sum, permK0_congr k e ?_]
    rintro g ⟨_ | i, x⟩ <;> rfl

/-- The permutation class of `n` disjoint copies of a `G`-set is `n` times its class. -/
@[simp]
theorem permK0_sigma_fin (n : ℕ) : permK0 k G (Σ _ : Fin n, X) = n • permK0 k G X := by
  rw [permK0_congr k (Equiv.sigmaCongrLeft (Equiv.ulift.{u} (α := Fin n))).symm fun _ _ ↦ rfl,
    permK0_sigma]
  simp

end Sum

end TauCeti
