/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import SectionConjecture.Ported.TauCeti.Artin.Universal
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction

/-!
# Induction on exact Grothendieck groups of group algebras

The statements for induction are from
`TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/Induction.lean`
in TauCetiProject/TauCeti at `60d20a3f9e61779462285003ca03dae654693043`.
Here we obtain the induced representation class using the exact finite-dimensional
induction functor, which is both left and right adjoint to restriction.
-/

open CategoryTheory
open scoped MonoidAlgebra

namespace TauCeti

universe u

variable {k G : Type u} [Field k] [Group G] [Finite G]

/-- The Grothendieck class of the group-algebra module of a finite-dimensional representation. -/
noncomputable def fdRepClass (A : FDRep k G) : ExactK0 (finiteModulesExactStructure k[G]) :=
  letI : Module.Finite k[G] (Representation.asModule A.ρ) :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  ExactK0.of (FGModuleCat.of k[G] (Representation.asModule A.ρ))

/-- Isomorphic finite-dimensional representations have the same Grothendieck class. -/
theorem fdRepClass_congr {A B : FDRep k G} (e : A ≅ B) : fdRepClass A = fdRepClass B := by
  have h (U : FDRep k G) : fdRepClass U = ExactK0.of ((fdRepEquivalence k G).functor.obj U) :=
    ExactK0.of_congr (ObjectProperty.isoMk _
      (eqToIso (fdRepEquivalence_functor_obj_obj k G U).symm))
  rw [h A, h B]
  exact ExactK0.of_congr ((fdRepEquivalence k G).functor.mapIso e)

/-- The Grothendieck class is additive on short exact sequences of finite-dimensional
representations. -/
theorem fdRepClass_shortExact {S : ShortComplex (FDRep k G)} (hS : S.ShortExact) :
    fdRepClass S.X₂ = fdRepClass S.X₁ + fdRepClass S.X₃ := by
  let e := ExactK0.mapEquiv (fdRepEquivalence k G)
    (isConflationExact_fdRepEquivalence_functor k G)
    (isConflationExact_fdRepEquivalence_inverse k G)
  have h (U : FDRep k G) : fdRepClass U = e (ExactK0.of U) := by
    rw [ExactK0.mapEquiv_of]
    exact ExactK0.of_congr (ObjectProperty.isoMk _
      (eqToIso (fdRepEquivalence_functor_obj_obj k G U).symm))
  rw [h S.X₂, h S.X₁, h S.X₃, ← map_add]
  exact congrArg e (ExactK0.of_conflation ((ExactStructure.abelian_conflation S).mpr hS))

/-- Evaluation of a descended invariant on the class of a finite-dimensional representation. -/
@[simp]
theorem liftFDRepK0_fdRepClass {B : Type*} [AddCommGroup B] (f : FDRep k G → B)
    (hf : ∀ ⦃S : ShortComplex (FDRep k G)⦄, S.ShortExact → f S.X₂ = f S.X₁ + f S.X₃)
    (A : FDRep k G) : liftFDRepK0 f hf (fdRepClass A) = f A :=
  liftFDRepK0_of f hf A

variable (k) in
/-- Induction from a subgroup, viewed as an additive map on exact Grothendieck groups. -/
noncomputable def indK0 (S : Subgroup G) :
    ExactK0 (finiteModulesExactStructure k[S]) →+ ExactK0 (finiteModulesExactStructure k[G]) :=
  liftFDRepK0 (fun A ↦ fdRepClass (indFDRep A)) <| fun {S'} hS' ↦ by
    simpa only [ShortComplex.map_X₁, ShortComplex.map_X₂, ShortComplex.map_X₃,
      indFDRepFunctor_obj] using
      fdRepClass_shortExact (hS'.map_of_exact (indFDRepFunctor (k := k) (S := S)))

/-- Induction sends the Grothendieck class of a representation to the class of its
finite-dimensional induction. -/
@[simp high]
theorem indK0_of_indFDRep (k : Type u) [Field k] {G : Type u} [Group G] [Finite G]
    {S : Subgroup G} (A : FDRep k S) :
    letI : Module.Finite k[S] (Representation.asModule A.ρ) :=
      Module.Finite.of_restrictScalars_finite k k[S] _
    letI : Module.Finite k[G] (Representation.asModule (indFDRep A).ρ) :=
      Module.Finite.of_restrictScalars_finite k k[G] _
    indK0 k S (ExactK0.of (FGModuleCat.of k[S] (Representation.asModule A.ρ))) =
      ExactK0.of (FGModuleCat.of k[G] (Representation.asModule (indFDRep A).ρ)) :=
  liftFDRepK0_of _ _ A

/-- Induction applied to a finite-dimensional representation class. -/
@[simp]
theorem indK0_fdRepClass (S : Subgroup G) (A : FDRep k S) :
    indK0 k S (fdRepClass A) = fdRepClass (indFDRep A) :=
  indK0_of_indFDRep k A

end TauCeti
