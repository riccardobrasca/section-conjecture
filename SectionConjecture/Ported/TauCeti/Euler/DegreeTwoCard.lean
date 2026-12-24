import SectionConjecture.Ported.TauCeti.Euler.FiniteQuotient
import SectionConjecture.Ported.TauCeti.Euler.KummerCard
import SectionConjecture.Ported.TauCeti.Euler.EquivariantKummer
import SectionConjecture.Ported.TauCeti.Euler.ShapiroInflation
import TauCeti.RepresentationTheory.Induction.TrivialSubgroup

/-! # Second cohomology of the regular representation of a local quotient

This proof was developed in SectionConjecture using the ported Kummer and Shapiro results.

Let `n` be invertible in the local field and suppose the open subgroup defining the quotient
fixes the roots of unity of order dividing `n`. Its trivial `ℤ/n`-module then identifies with
the Kummer module. By Shapiro's lemma the
second cohomology of the inflated regular representation is the second cohomology of this
module on the open subgroup. The Brauer invariant gives its order `n`.
-/

noncomputable section

open CategoryTheory

namespace TauCeti.ClassFieldTheory

open ContCohomology TauCeti.ContinuousCohomology

attribute [local instance] TopRep.distribMulAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {V : OpenNormalSubgroup (Field.absoluteGaloisGroup F)}

private theorem natCard_H2_indBot (hn : IsUnit (n : F))
    (hVμ : ∀ g ∈ V, ∀ x : KummerCoeff F n, absoluteGaloisGroupRestrictEquiv F g • x = x) :
    Nat.card (continuousCohomology 2 ((galRepOfQuotient n F V).obj
      (Rep.indBot (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup) (ZMod n)))) = n := by
  let G := Field.absoluteGaloisGroup F
  let Q := G ⧸ V.toSubgroup
  let C : Subgroup Q := ⊥
  let U := C.comap (QuotientGroup.mk' V.toSubgroup)
  let B := Rep.trivial (ZMod n) C (ZMod n)
  let X := (comapInflation V C B).obj
  have hU : U = V.toSubgroup := by
    ext x
    exact (QuotientGroup.eq_one_iff x)
  have hopen : IsOpen (U : Set G) := hU ▸ V.isOpen'
  let j := absoluteGaloisGroupRestrictEquiv F
  let U' := U.map (j : G →* AbsoluteGaloisGroup F)
  let jU : U ≃ₜ* U' :=
    { j.toMulEquiv.subgroupMap U with
      continuous_toFun := continuous_induced_rng.2 (j.continuous.comp continuous_subtype_val)
      continuous_invFun := continuous_induced_rng.2 (j.symm.continuous.comp continuous_subtype_val) }
  have hopen' : IsOpen (U' : Set (AbsoluteGaloisGroup F)) := j.toHomeomorph.isOpenMap _ hopen
  let f : KummerCoeff F n ≃ₗ[ℤ] X.V :=
    (kummerCoeffAddEquivZMod hn).toIntLinearEquiv.trans
      ((comapInflationLinearEquiv B).symm.restrictScalars ℤ)
  have hf (u : U) (x : KummerCoeff F n) : f (jU u • x) = u • f x := by
    change f (j u.val • x) = X.ρ u (f x)
    have hu : u.val ∈ V.toSubgroup := by rw [← hU]; exact u.property
    rw [hVμ u.val hu]
    exact (comapInflation_ρ_comapInflationLinearEquiv_symm_apply B u _).symm
  have : DiscreteTopology X.V := (comapInflation V C B).property.discreteTopology
  have hbij := map_ofDiscreteModulePair_bijective_of_continuousMulEquiv jU f hf 2
  calc
    _ = Nat.card (continuousCohomology 2 X) :=
      natCard_continuousCohomology_ind_inflation (V := V) B 2
    _ = Nat.card (continuousCohomology 2 (ofDiscreteModule ℤ U X.V)) :=
      Nat.card_congr (ofDiscreteModuleRestrictScalarsIntEquiv X 2).symm.toEquiv
    _ = Nat.card (continuousCohomology 2 (ofDiscreteModule ℤ U' (KummerCoeff F n))) :=
      Nat.card_congr (Equiv.ofBijective _ hbij).symm
    _ = n := natCard_continuousCohomology_two_kummerCoeff_of_isOpen hn U' hopen'

/-- The inflation of the coinduced trivial line has second cohomology of order `n`
when the subgroup defining the quotient fixes the roots of unity of order dividing `n`. -/
theorem natCard_H2_coindBot (hn : IsUnit (n : F))
    (hVμ : ∀ g ∈ V, ∀ x : KummerCoeff F n, absoluteGaloisGroupRestrictEquiv F g • x = x) :
    Nat.card (continuousCohomology 2 ((galRepOfQuotient n F V).obj
      (Rep.coindBot (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup) (ZMod n)))) = n := by
  let e := (Rep.indBotIsoCoindBot (ZMod n) :
    Rep.indBot (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup) (ZMod n) ≅
    Rep.coindBot (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup) (ZMod n))
  let f := (galRepOfQuotient n F V ⋙ continuousCohomologyFunctor _ _ 2).mapIso e
  exact (Nat.card_congr f.toContinuousLinearEquiv.symm.toEquiv).trans (natCard_H2_indBot hn hVμ)

end TauCeti.ClassFieldTheory
