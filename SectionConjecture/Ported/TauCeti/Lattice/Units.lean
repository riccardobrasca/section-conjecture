/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic
import TauCeti.RingTheory.RootsOfUnity.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.QuotSMulTop

/-!
# Torsion and reductions of the multiplicative group of a local field

Adapted from the indicated files in TauCetiProject/TauCeti at
commit `60d20a3f9e61779462285003ca03dae654693043`.
-/

namespace TauCeti

open Function ValuativeRel
open scoped Pointwise

/-! Source: `TauCeti/RingTheory/RootsOfUnity/Basic.lean`. -/

/-- The `n`-torsion of the unit group of a commutative monoid, written additively, is the group of
`n`-th roots of unity, written additively. -/
def torsionByUnitsEquivRootsOfUnity {M : Type*} [CommMonoid M] (n : ℕ) :
    Submodule.torsionBy ℤ (Additive Mˣ) (n : ℤ) ≃+ Additive (rootsOfUnity n M) where
  toFun x := Additive.ofMul ⟨x.val.toMul, (mem_rootsOfUnity _ _).2 <| by
    have hx := congrArg Additive.toMul ((Submodule.mem_torsionBy_iff _ _).1 x.property)
    rwa [natCast_zsmul, toMul_nsmul, toMul_zero] at hx⟩
  invFun ζ := ⟨Additive.ofMul (ζ.toMul : Mˣ), (Submodule.mem_torsionBy_iff _ _).2 <|
    Additive.toMul.injective <| by
      rw [natCast_zsmul, toMul_nsmul, toMul_ofMul, toMul_zero]
      exact (mem_rootsOfUnity _ _).1 ζ.toMul.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The torsion-to-roots-of-unity equivalence preserves the underlying unit. -/
@[simp]
theorem coe_torsionByUnitsEquivRootsOfUnity_apply {M : Type*} [CommMonoid M] (n : ℕ)
    (x : Submodule.torsionBy ℤ (Additive Mˣ) (n : ℤ)) :
    ((torsionByUnitsEquivRootsOfUnity n x).toMul : Mˣ) = x.val.toMul :=
  (rfl)

/-- The inverse roots-of-unity equivalence preserves the underlying unit,
written additively. -/
@[simp]
theorem coe_torsionByUnitsEquivRootsOfUnity_symm_apply {M : Type*} [CommMonoid M] (n : ℕ)
    (ζ : Additive (rootsOfUnity n M)) :
    ((torsionByUnitsEquivRootsOfUnity n).symm ζ : Additive Mˣ) = Additive.ofMul (ζ.toMul : Mˣ) :=
  (rfl)

/-- The `n`-torsion of the unit group of a commutative monoid, written additively, consists of the
`n`-th roots of unity; so it is finite when they are, for instance in a domain for `n ≠ 0`. -/
instance finite_torsionBy_additive_units {M : Type*} [CommMonoid M] (n : ℕ)
    [Finite (rootsOfUnity n M)] : Finite (Submodule.torsionBy ℤ (Additive Mˣ) (n : ℤ)) :=
  .of_equiv _ ((torsionByUnitsEquivRootsOfUnity n).toEquiv.trans Additive.toMul).symm

/-! Source: `TauCeti/NumberTheory/LocalField/PowerSubgroup/LatticeDefect.lean`. -/

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- When `n` is nonzero in `L`, the reduction `Lˣ ⧸ (Lˣ)^n` of the multiplicative group, written
additively, is finite. -/
instance finite_quotSMulTop_additive_units (n : ℕ) [NeZero (n : L)] :
    Finite (QuotSMulTop (n : ℤ) (Additive Lˣ)) := by
  have := finiteIndex_range_powMonoidHom (K := L) (NeZero.ne (n : L))
  -- the quotient map kills the `n`-th powers, so it factors through `Lˣ ⧸ (Lˣ)^n`
  let N : Submodule ℤ (Additive Lˣ) := (n : ℤ) • ⊤
  let φ : Lˣ →* Multiplicative (QuotSMulTop (n : ℤ) (Additive Lˣ)) :=
    AddMonoidHom.toMultiplicativeRight N.mkQ.toAddMonoidHom
  have hφ : (powMonoidHom n : Lˣ →* Lˣ).range ≤ φ.ker := by
    rintro _ ⟨x, rfl⟩
    rw [MonoidHom.mem_ker]
    exact congrArg Multiplicative.ofAdd <| (Submodule.Quotient.mk_eq_zero _).2 <|
      (Submodule.mem_smul_pointwise_iff_exists _ _ _).2
        ⟨Additive.ofMul x, Submodule.mem_top, by rw [natCast_zsmul, powMonoidHom_apply, ofMul_pow]⟩
  have := Finite.of_surjective _ (QuotientGroup.lift_surjective_of_surjective _ φ
    N.mkQ_surjective hφ)
  exact Finite.of_equiv _ Multiplicative.toAdd

end TauCeti
