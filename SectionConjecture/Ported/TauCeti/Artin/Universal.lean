/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RepresentationTheory.Rep.Iso
import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
import TauCeti.CategoryTheory.Action.EssentiallySmall
import TauCeti.RepresentationTheory.OfModule

/-!
# Invariants of finite representations on the exact Grothendieck group

Adapted from TauCetiProject/TauCeti at `60d20a3f9e61779462285003ca03dae654693043`:
* `TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/Equivalence.lean`
* `TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/Universal.lean`
* `TauCeti/Algebra/Category/ModuleCat/CartanMap/Basic.lean`
-/

open CategoryTheory
open scoped MonoidAlgebra

namespace TauCeti

universe u

/-- Over a noetherian ring, the finitely generated modules carry their abelian exact structure:
the inclusion into all modules preserves and reflects short exact sequences. -/
theorem finiteModulesExactStructure_eq_abelian (R : Type u) [Ring R] [IsNoetherianRing R] :
    finiteModulesExactStructure R = ExactStructure.abelian (FGModuleCat.{u} R) := by
  apply ExactStructure.ext
  intro S
  rw [finiteModulesExactStructure_conflation_iff, ExactStructure.abelian_conflation]
  let F : FGModuleCat.{u} R ⥤ ModuleCat.{u} R := forget₂ _ _
  change (S.map F).ShortExact ↔ S.ShortExact
  exact ⟨ShortExact.reflects_shortExact_of_faithful F, fun h ↦ h.map_of_exact F⟩

variable (k G : Type u) [CommRing k] [Monoid G] [Finite G]

/-- The group-algebra module underlying a finite-dimensional representation, as a functor to
finitely generated modules. -/
private noncomputable def fdRepToFGModuleFunctor : FDRep k G ⥤ FGModuleCat.{u} k[G] :=
  ObjectProperty.lift (ModuleCat.isFG.{u} k[G])
    ((forget₂ (FDRep k G) (Rep.{u} k G)) ⋙
      Rep.toModuleMonoidAlgebra.{u, u, u})
    fun V ↦ (ModuleCat.isFG_iff _).mpr
      (Module.Finite.of_restrictScalars_finite k k[G]
        (_root_.Representation.asModule V.ρ))

private instance : (fdRepToFGModuleFunctor k G).Faithful := by
  dsimp [fdRepToFGModuleFunctor]
  infer_instance

private instance : (fdRepToFGModuleFunctor k G).Full := by
  dsimp [fdRepToFGModuleFunctor]
  infer_instance

private instance : (fdRepToFGModuleFunctor k G).Additive where
  map_add := by
    intros
    rfl

private instance : (fdRepToFGModuleFunctor k G).EssSurj := by
  constructor
  intro M
  let := Module.restrictScalars k k[G] M.obj
  have := IsScalarTower.restrictScalars k k[G] M.obj
  have : Module.Finite k[G] M.obj := M.property
  have : Module.Finite k M.obj := Module.Finite.trans k[G] M.obj
  let ρ := _root_.Representation.ofModule' (k := k) (G := G) M.obj
  have : Module.Finite k[G] ρ.asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] ρ.asModule
  let V : FDRep k G := FDRep.of ρ
  refine ⟨V, ⟨?_⟩⟩
  -- Unfolding `fdRepToFGModuleFunctor`, `ObjectProperty.lift` and `Rep.toModuleMonoidAlgebra`,
  -- the image of `V` is by definition `FGModuleCat.of k[G] ρ.asModule`, and `M` is the
  -- `FGModuleCat` object built from its own carrier.
  change FGModuleCat.of k[G]
      (_root_.Representation.ofModule' (k := k) (G := G) M.obj).asModule ≅
    FGModuleCat.of k[G] M.obj
  exact (Representation.ofModule'AsModuleEquiv M.obj).toFGModuleCatIso

/-- **Finite-dimensional representations are finitely generated group-algebra modules.** This is
the restriction of `Rep.equivalenceModuleMonoidAlgebra` to finite objects. -/
noncomputable def fdRepEquivalence : FDRep k G ≌ FGModuleCat.{u} k[G] :=
  letI : (fdRepToFGModuleFunctor k G).IsEquivalence :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  (fdRepToFGModuleFunctor k G).asEquivalence

instance : (fdRepEquivalence k G).functor.Additive := by
  rw [fdRepEquivalence, Functor.asEquivalence_functor]
  infer_instance

/-- The forward functor of `fdRepEquivalence` sends a representation to its underlying
group-algebra module. -/
@[simp]
theorem fdRepEquivalence_functor_obj_obj (V : FDRep k G) :
    ((fdRepEquivalence k G).functor.obj V).obj =
      ModuleCat.of k[G] (_root_.Representation.asModule V.ρ) := by
  rw [fdRepEquivalence, Functor.asEquivalence_functor]
  rfl

section Noetherian

variable [IsNoetherianRing k]

local instance : IsNoetherianRing k[G] := IsNoetherianRing.of_finite k k[G]

/-- The forward direction of `fdRepEquivalence` carries short exact sequences of
finite-dimensional representations to conflations of finitely generated group-algebra modules. -/
theorem isConflationExact_fdRepEquivalence_functor :
    (ExactStructure.abelian (FDRep k G)).IsConflationExact
      (finiteModulesExactStructure k[G]) (fdRepEquivalence k G).functor := by
  rw [finiteModulesExactStructure_eq_abelian]
  exact ExactStructure.isConflationExact_abelian (fdRepEquivalence k G).functor

/-- The inverse direction of `fdRepEquivalence` carries conflations of finitely generated
group-algebra modules to short exact sequences of finite-dimensional representations. -/
theorem isConflationExact_fdRepEquivalence_inverse :
    (finiteModulesExactStructure k[G]).IsConflationExact
      (ExactStructure.abelian (FDRep k G)) (fdRepEquivalence k G).inverse := by
  rw [finiteModulesExactStructure_eq_abelian]
  exact ExactStructure.isConflationExact_abelian (fdRepEquivalence k G).inverse

end Noetherian

end TauCeti

open CategoryTheory
open scoped MonoidAlgebra

namespace TauCeti

universe u

variable {k G : Type u} [CommRing k] [IsNoetherianRing k] [Monoid G] [Finite G]
  {A : Type*} [AddCommGroup A]

/-- A short-exact-additive function on finite representations descends to the exact
Grothendieck group of the group algebra. -/
noncomputable def liftFDRepK0 (f : FDRep k G → A)
    (hf : ∀ ⦃S : ShortComplex (FDRep k G)⦄, S.ShortExact → f S.X₂ = f S.X₁ + f S.X₃) :
    ExactK0 (finiteModulesExactStructure k[G]) →+ A :=
  (ExactK0.lift (E := ExactStructure.abelian (FDRep k G))
    { obj := f
      map_conflation := fun {S} hS ↦ hf ((ExactStructure.abelian_conflation S).mp hS) }).comp
    (ExactK0.mapEquiv (fdRepEquivalence k G)
      (isConflationExact_fdRepEquivalence_functor k G)
      (isConflationExact_fdRepEquivalence_inverse k G)).symm.toAddMonoidHom

/-- The descended invariant takes its original value on the class of a finite representation's
group-algebra module. -/
@[simp]
theorem liftFDRepK0_of (f : FDRep k G → A)
    (hf : ∀ ⦃S : ShortComplex (FDRep k G)⦄, S.ShortExact → f S.X₂ = f S.X₁ + f S.X₃)
    (V : FDRep k G) :
    letI : Module.Finite k[G] (_root_.Representation.asModule V.ρ) :=
      Module.Finite.of_restrictScalars_finite k k[G] _
    liftFDRepK0 f hf (ExactK0.of (FGModuleCat.of k[G]
      (_root_.Representation.asModule V.ρ))) = f V := by
  let : Module.Finite k[G] (_root_.Representation.asModule V.ρ) :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  have hV : (ExactK0.of (FGModuleCat.of k[G] (_root_.Representation.asModule V.ρ)) :
      ExactK0 (finiteModulesExactStructure k[G])) =
      ExactK0.mapEquiv (fdRepEquivalence k G)
        (isConflationExact_fdRepEquivalence_functor k G)
        (isConflationExact_fdRepEquivalence_inverse k G) (ExactK0.of V) := by
    rw [ExactK0.mapEquiv_of]
    exact ExactK0.of_congr (ObjectProperty.isoMk _
      (eqToIso (fdRepEquivalence_functor_obj_obj k G V).symm))
  rw [hV, liftFDRepK0, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply, ExactK0.lift_of]

/-- **Extensionality on finite representations.** Two additive homomorphisms out of the
group-algebra Grothendieck group agree if they agree on the class of every finite
representation's group-algebra module. -/
theorem hom_ext_fdRep {F F' : ExactK0 (finiteModulesExactStructure k[G]) →+ A}
    (h : ∀ V : FDRep k G,
      letI : Module.Finite k[G] (_root_.Representation.asModule V.ρ) :=
        Module.Finite.of_restrictScalars_finite k k[G] _
      F (ExactK0.of (FGModuleCat.of k[G] (_root_.Representation.asModule V.ρ))) =
        F' (ExactK0.of (FGModuleCat.of k[G] (_root_.Representation.asModule V.ρ)))) :
    F = F' := by
  let e := ExactK0.mapEquiv (fdRepEquivalence k G)
    (isConflationExact_fdRepEquivalence_functor k G)
    (isConflationExact_fdRepEquivalence_inverse k G)
  suffices h : F.comp e.toAddMonoidHom = F'.comp e.toAddMonoidHom by
    exact (AddMonoidHom.cancel_right e.surjective).mp h
  apply ExactK0.hom_ext
  intro V
  let : Module.Finite k[G] (_root_.Representation.asModule V.ρ) :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  have hV : e (ExactK0.of V) =
      (ExactK0.of (FGModuleCat.of k[G] (_root_.Representation.asModule V.ρ)) :
        ExactK0 (finiteModulesExactStructure k[G])) := by
    rw [ExactK0.mapEquiv_of]
    exact ExactK0.of_congr (ObjectProperty.isoMk _
      (eqToIso (fdRepEquivalence_functor_obj_obj k G V)))
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, hV]
  exact h V

/-- An additive homomorphism out of the group-algebra Grothendieck group is the descended
invariant if it agrees with that invariant on every finite representation. -/
theorem liftFDRepK0_unique (f : FDRep k G → A)
    (hf : ∀ ⦃S : ShortComplex (FDRep k G)⦄, S.ShortExact → f S.X₂ = f S.X₁ + f S.X₃)
    (F : ExactK0 (finiteModulesExactStructure k[G]) →+ A)
    (hF : ∀ V : FDRep k G,
      letI : Module.Finite k[G] (_root_.Representation.asModule V.ρ) :=
        Module.Finite.of_restrictScalars_finite k k[G] _
      F (ExactK0.of (FGModuleCat.of k[G] (_root_.Representation.asModule V.ρ))) = f V) :
    F = liftFDRepK0 f hf :=
  hom_ext_fdRep fun V ↦ by rw [liftFDRepK0_of]; exact hF V

end TauCeti
