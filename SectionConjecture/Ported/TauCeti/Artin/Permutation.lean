/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Rep.OfMulAction

/-!
# Permutation-representation classes

Adapted from TauCetiProject/TauCeti at `60d20a3f9e61779462285003ca03dae654693043`:
* `TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/Permutation/Basic.lean`
-/

open CategoryTheory
open scoped MonoidAlgebra

namespace TauCeti

universe u

section Monoid

variable (k : Type u) [CommRing k] {G : Type u} [Monoid G]

variable (G) in
/-- **The permutation class of a finite `G`-set.** The class in `G₀(k[G])` of the `k[G]`-module
of the permutation representation `k[X]`. It is characterized by `TauCeti.permK0_def`. -/
noncomputable def permK0 (X : Type u) [MulAction G X] [Finite X] :
    ExactK0 (finiteModulesExactStructure k[G]) :=
  letI : Module.Finite k[G] (Representation.ofMulAction k G X).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  ExactK0.of (FGModuleCat.of k[G] (Representation.ofMulAction k G X).asModule)

variable (X Y : Type u) [MulAction G X] [MulAction G Y] [Finite X] [Finite Y]

/-- The permutation class is the class of the `k[G]`-module of `Representation.ofMulAction`. -/
theorem permK0_def :
    letI : Module.Finite k[G] (Representation.ofMulAction k G X).asModule :=
      Module.Finite.of_restrictScalars_finite k k[G] _
    permK0 k G X = ExactK0.of (FGModuleCat.of k[G] (Representation.ofMulAction k G X).asModule) :=
  (rfl)

/-- **The permutation class of an equivalent representation.** If `σ` is a representation
equivalent to the permutation representation on `X`, the permutation class of `X` is the class
of the `k[G]`-module of `σ`. -/
theorem permK0_eq_of_equiv {W : Type u} [AddCommGroup W] [Module k W]
    (σ : Representation k G W) (e : (Representation.ofMulAction k G X).Equiv σ) :
    letI : Module.Finite k W := Module.Finite.equiv e.toLinearEquiv
    letI : Module.Finite k[G] σ.asModule := Module.Finite.of_restrictScalars_finite k k[G] _
    permK0 k G X = ExactK0.of (FGModuleCat.of k[G] σ.asModule) := by
  let : Module.Finite k W := Module.Finite.equiv e.toLinearEquiv
  let : Module.Finite k[G] σ.asModule := Module.Finite.of_restrictScalars_finite k k[G] _
  let : Module.Finite k[G] (Representation.ofMulAction k G X).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  exact ExactK0.of_congr (Representation.asModuleLinearEquivOfEquiv e).toFGModuleCatIso

variable {X Y} in
/-- **Isomorphic `G`-sets have the same permutation class.** -/
theorem permK0_congr (e : X ≃ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    permK0 k G X = permK0 k G Y :=
  permK0_eq_of_equiv k X _ (ofMulActionEquivCongr k e he)

/-- **The permutation class of a point.** A one-point `G`-set has the class of the trivial line. -/
@[simp]
theorem permK0_of_subsingleton (X : Type u) [MulAction G X] [Subsingleton X] [Nonempty X] :
    letI : Module.Finite k[G] (Representation.trivial k G k).asModule :=
      Module.Finite.of_restrictScalars_finite k k[G] _
    permK0 k G X = ExactK0.of (FGModuleCat.of k[G] (Representation.trivial k G k).asModule) :=
  permK0_eq_of_equiv k X _ <| .mk
    ((MonoidAlgebra.coeffLinearEquiv k).trans
      (Finsupp.uniqueLinearEquiv k k (Classical.arbitrary X)))
    fun g ↦ by ext x; simp [Representation.ofMulAction_single, Subsingleton.elim (g • x) x]

end Monoid

end TauCeti
