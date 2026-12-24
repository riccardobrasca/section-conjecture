/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RepresentationTheory.Invariants
import SectionConjecture.Ported.TauCeti.Euler.DegreeTwoCard
import SectionConjecture.Ported.TauCeti.FunctorEvaluation
import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive

/-!
# Degree-two cohomology on quotients of order prime to the coefficient characteristic

The degree-two formula is adapted from
`TauCeti/NumberTheory/ClassFieldTheory/Local/EulerCharacteristic/DegreeTwo.lean` in
TauCetiProject/TauCeti at `60d20a3f9e61779462285003ca03dae654693043`.
The Kummer and regular representation cardinalities determine the cohomology dimensions
by evaluation on intertwiners from the Kummer line `M`. The quotient `Q` has order prime to
`ℓ`, so its representations over `ZMod ℓ` are semisimple. Both `Hom_Q(M, A)` and
`Hom_Q(A, M)` then have dimension equal to the multiplicity of `M` in `A`. This is why the
dimension computed here agrees with the dimension given by local Tate duality in this case.
-/

open CategoryTheory Module

namespace TauCeti.ClassFieldTheory

open TauCeti.ContinuousCohomology

private theorem finrank_invariants_eq_of_repEquiv {k G X Y : Type} [Field k] [Group G]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    {ρ : Representation k G X} {σ : Representation k G Y} (e : ρ.Equiv σ) :
    finrank k ρ.invariants = finrank k σ.invariants :=
  ((Rep.invariantsFunctor k G).mapIso (Rep.mkIso (ρ := ρ) (σ := σ) e)).toLinearEquiv.finrank_eq

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : OpenNormalSubgroup (Field.absoluteGaloisGroup F)}

private theorem finrank_eq_one_of_natCard_eq_prime (ℓ : ℕ) [Fact ℓ.Prime]
    (X : Type) [AddCommGroup X] [Module (ZMod ℓ) X] (hX : Nat.card X = ℓ) :
    finrank (ZMod ℓ) X = 1 := by
  have hp : ℓ.Prime := Fact.out
  have : Finite X := Nat.finite_of_card_ne_zero (hX ▸ hp.ne_zero)
  apply Nat.pow_right_injective hp.two_le
  change ℓ ^ finrank (ZMod ℓ) X = ℓ ^ 1
  rw [FiniteField.pow_finrank_eq_natCard, hX, pow_one]

/-- Suppose the finite quotient has order prime to `ℓ` and the representation on the roots of
unity of order dividing `ℓ` is inflated from `M`. The dimension of second cohomology of the
inflation of `A` equals the dimension of the invariants of `M^∨ ⊗ A`. -/
theorem finrank_continuousCohomology_two_fdGalRepOfQuotient {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : F)) (hV : V.toSubgroup.index.Coprime ℓ)
    {M : FDRep (ZMod ℓ) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup)}
    (e : (fdGalRepOfQuotient ℓ F V).obj M ≅ muNRep ℓ F)
    (A : FDRep (ZMod ℓ) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup)) :
    finrank (ZMod ℓ) (continuousCohomology 2 ((fdGalRepOfQuotient ℓ F V).obj A)) =
      finrank (ZMod ℓ) (Representation.invariants
        (V := TensorProduct (ZMod ℓ) (Module.Dual (ZMod ℓ) M) A)
        (Representation.tprod (Representation.dual M.ρ) A.ρ)) := by
  let k := ZMod ℓ
  let G := Field.absoluteGaloisGroup F
  let Q := G ⧸ V.toSubgroup
  have hp : ℓ.Prime := Fact.out
  have : Finite Q := Subgroup.quotient_finite_of_isOpen _ V.isOpen'
  have hQ : IsUnit (Nat.card Q : k) := isUnit_iff_ne_zero.mpr <| by
    change (Nat.card Q : ZMod ℓ) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact (Nat.Prime.coprime_iff_not_dvd hp).1 hV.symm
  let R := forget₂ (FDRep k Q) (Rep k Q)
  let M' := R.obj M
  let A' := R.obj A
  let I := galRepOfQuotient ℓ F V
  let C := continuousCohomologyFunctor k G 2
  let U := forget₂ (TopModuleCat k) (ModuleCat k)
  let H := I ⋙ C ⋙ U
  let ε : I.obj M' ≅ muNRep ℓ F := eqToIso (fdGalRepOfQuotient_obj ℓ F V M).symm ≪≫ e
  have hVμ : ∀ g ∈ V, ∀ x : KummerCoeff F ℓ,
      absoluteGaloisGroupRestrictEquiv F g • x = x := by
    intro g hg x
    apply (kummerCoeffEquivMuNRep ℓ F).injective
    apply (Function.LeftInverse.injective (f := ε.inv.hom) (g := ε.hom.hom)
      (fun y ↦ ε.inv_hom_id_apply y))
    rw [kummerCoeffEquivMuNRep_smul, TopRep.hom_comm_apply]
    exact galRepOfQuotient_ρ_eq_self ℓ F V M' hg _
  have hdimM : finrank k M' = 1 := by
    apply finrank_eq_one_of_natCard_eq_prime ℓ
    exact (Nat.card_congr (((forget _).mapIso ε).toEquiv)).trans
      ((Nat.card_congr (kummerCoeffEquivMuNRep ℓ F).symm.toEquiv).trans (natCard_kummerCoeff hℓ))
  have hdimHM : finrank k (H.obj M') = 1 := by
    apply finrank_eq_one_of_natCard_eq_prime ℓ
    exact (Nat.card_congr (((C ⋙ U).mapIso ε).toLinearEquiv.toEquiv)).trans
      (natCard_continuousCohomology_two_muNRep F hℓ)
  have hdimHW : finrank k (H.obj (Rep.coindBot k Q k)) = 1 :=
    finrank_eq_one_of_natCard_eq_prime ℓ _ (natCard_H2_coindBot hℓ hVμ)
  have : FiniteDimensional k A' := by change FiniteDimensional k A; infer_instance
  have : I.Linear k := by
    constructor
    intro X Y f r
    ext x
    rfl
  have : U.Additive := by
    constructor
    intro X Y f g
    rfl
  have : U.Linear k := by
    constructor
    intro X Y f r
    rfl
  obtain ⟨a⟩ := nonempty_linearEquiv_hom_of_finrank_coindBot H hQ M' hdimM hdimHM hdimHW A'
  calc
    _ = finrank k (H.obj A') := rfl
    _ = finrank k (M' ⟶ A') := a.finrank_eq.symm
    _ = finrank k (M ⟶ A) := (FDRep.forget₂HomLinearEquiv M A).finrank_eq
    _ = finrank k (Representation.invariants (Representation.linHom M.ρ A.ρ)) :=
      (Representation.linHom.invariantsEquivFDRepHom M A).finrank_eq.symm
    _ = _ := (finrank_invariants_eq_of_repEquiv
      (Representation.Equiv.dualTensorHom M.ρ A.ρ)).symm

end TauCeti.ClassFieldTheory
