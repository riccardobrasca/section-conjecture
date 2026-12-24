/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

import SectionConjecture.Ported.TauCeti.Euler.Basic
import SectionConjecture.Ported.TauCeti.Euler.FiniteQuotient
import SectionConjecture.Ported.TauCeti.Euler.Shapiro
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Invariants

/-!
# Transport of invariant dimensions across a quotient

Adapted from `TauCeti/RepresentationTheory/Invariants.lean`
at `60d20a3f9e61779462285003ca03dae654693043`.
-/

noncomputable section

open ValuativeRel

namespace Representation.Equiv

variable {k G V W : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {ρ : Representation k G V} {σ : Representation k G W}

/-- **Equivalent representations have isomorphic invariants.** An equivalence of
representations maps invariant vectors to invariant vectors, and so does its inverse. -/
def invariantsLinearEquiv (φ : ρ.Equiv σ) : ρ.invariants ≃ₗ[k] σ.invariants where
  toFun x := ⟨φ x, fun g ↦
    (IntertwiningMap.isIntertwining ρ σ φ.toIntertwiningMap g x).symm.trans
      (congrArg φ (x.property g))⟩
  invFun x := ⟨φ.symm x, fun g ↦
    (IntertwiningMap.isIntertwining σ ρ φ.symm.toIntertwiningMap g x).symm.trans
      (congrArg φ.symm (x.property g))⟩
  map_add' x y := Subtype.ext (map_add φ (x : V) y)
  map_smul' r x := Subtype.ext (map_smul φ r (x : V))
  left_inv x := Subtype.ext (φ.symm_apply_apply (x : V))
  right_inv x := Subtype.ext (φ.apply_symm_apply (x : W))

/-- The dual of an isomorphism of representations, in the same direction. -/
def dual (φ : ρ.Equiv σ) : ρ.dual.Equiv σ.dual :=
  .mk φ.symm.toLinearEquiv.dualMap fun g ↦ by
    ext f w
    change f (ρ g⁻¹ (φ.symm w)) = f (φ.symm (σ g⁻¹ w))
    exact congrArg f (IntertwiningMap.isIntertwining σ ρ φ.symm.toIntertwiningMap g⁻¹ w).symm

/-- Tensor products respect isomorphisms of representations. -/
def tprod {V' W' : Type*} [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']
    {ρ' : Representation k G V'} {σ' : Representation k G W'}
    (φ : ρ.Equiv σ) (ψ : ρ'.Equiv σ') : (ρ.tprod ρ').Equiv (σ.tprod σ') :=
  .mk (TensorProduct.congr φ.toLinearEquiv ψ.toLinearEquiv) fun g ↦ by
    ext v w
    simp only [tprod_apply]
    exact congrArg₂ (TensorProduct.tmul k)
      (IntertwiningMap.isIntertwining ρ σ φ.toIntertwiningMap g v)
      (IntertwiningMap.isIntertwining ρ' σ' ψ.toIntertwiningMap g w)

end Representation.Equiv

namespace Representation

/-- **Restriction along a surjective homomorphism does not change the invariants**: a vector is
fixed by every `f g` exactly when it is fixed by every element of `H`. -/
theorem invariants_comp_of_surjective {k G H V : Type*} [CommRing k] [Group G] [Group H]
    [AddCommGroup V] [Module k V] (ρ : Representation k H V) (f : G →* H)
    (hf : Function.Surjective f) : invariants (ρ.comp f) = ρ.invariants := by
  ext v
  simp only [mem_invariants, MonoidHom.comp_apply]
  exact ⟨fun h g ↦ by obtain ⟨g, rfl⟩ := hf g; exact h g, fun h g ↦ h (f g)⟩

variable {k G H V W V' W' : Type} [Field k] [Group G] [Group H]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']

/-- **Invariant dimensions of tensor products along a surjective homomorphism of groups.** If the
restrictions of `X` and `Y` along a surjective `f : G →* H` are equivalent to `X'` and `Y'`, then
`X ⊗ Y` and `X' ⊗ Y'` have invariants of the same dimension: restriction along `f` does not change
the invariants (`Representation.invariants_comp_of_surjective`), and it commutes with tensor
products. -/
theorem finrank_invariants_tprod_of_comp {f : G →* H} (hf : Function.Surjective f)
    {X : Representation k H V} {Y : Representation k H W} {X' : Representation k G V'}
    {Y' : Representation k G W'} (e₁ : Equiv (X.comp f) X') (e₂ : Equiv (Y.comp f) Y') :
    Module.finrank k (X.tprod Y).invariants = Module.finrank k (X'.tprod Y').invariants := by
  rw [← invariants_comp_of_surjective (X.tprod Y) f hf]
  exact (e₁.tprod e₂).invariantsLinearEquiv.finrank_eq

end Representation
