/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

import SectionConjecture.Ported.TauCeti.Euler.Basic

/-!
# Numerical forms of the local Euler characteristic formula

Adapted from `TauCeti/NumberTheory/ClassFieldTheory/Local/EulerCharacteristic/Formula.lean`
at `60d20a3f9e61779462285003ca03dae654693043`.

For a finite smooth discrete Galois representation over a finite extension of `ℚ_p`, the local
Euler characteristic and the normalized absolute value of the coefficient order are positive
rational numbers. This file converts their equality into the usual cardinality formula

```text
#H¹ = #H⁰ · #H² · p ^ ([F : ℚ_p] v_p(#A)).
```

## References

* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, (7.3.1).
* J. S. Milne, *Arithmetic Duality Theorems*, second edition, I, Theorem 2.8.
-/

noncomputable section

namespace TauCeti.ClassFieldTheory

variable (p : ℕ) [Fact p.Prime]
  {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [FinitePadicExtension F p]

/-- **The cardinality form of the local Euler characteristic formula.** Equality of the local
Euler characteristic and the normalized absolute value of the coefficient order implies
`#H¹ = #H⁰ · #H² · p ^ ([F : ℚ_p] v_p(#A))`. -/
theorem natCard_continuousCohomology_one_eq_mul_of_localEulerCharacteristic_eq_localCardNorm
    (n : ℕ) [NeZero n] (A : GalRep n F) [Finite A.V]
    [Fact (IsSmoothDiscrete (ZMod n) A)]
    (h : localEulerCharacteristic (Nat.cast_ne_zero.2 (NeZero.ne n)) A = localCardNorm p A) :
    Nat.card (continuousCohomology 1 A) =
      Nat.card (continuousCohomology 0 A) * Nat.card (continuousCohomology 2 A) *
        p ^ (Module.finrank ℚ_[p] F * padicValNat p (Nat.card A.V)) := by
  have h₁ : Finite (continuousCohomology 1 A) :=
    finite_H (Nat.cast_ne_zero.2 (NeZero.ne n)) A Fact.out (by omega)
  have hcard₁ : 0 < Nat.card (continuousCohomology 1 A) := Nat.card_pos
  have hA : 0 < Nat.card A.V := Nat.card_pos
  have hq := congrArg (fun x : Units.posSubgroup ℚ ↦ ((x.val : ℚ))) h
  simp only [localEulerCharacteristic_coe, localCardNorm_coe] at hq
  rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hA.ne'),
    ← padicValRat_of_nat] at hq
  norm_num [zpow_neg, zpow_natCast] at hq
  field_simp [hcard₁.ne', (Fact.out : p.Prime).ne_zero] at hq
  have hq' :
      (Nat.card (continuousCohomology 1 A) : ℚ) =
        Nat.card (continuousCohomology 0 A) * Nat.card (continuousCohomology 2 A) *
          (p : ℚ) ^ (Module.finrank ℚ_[p] F * padicValNat p (Nat.card A.V)) := by
    rw [mul_comm (Module.finrank ℚ_[p] F) (padicValNat p (Nat.card A.V)), pow_mul]
    simpa only using hq.symm
  exact_mod_cast hq'

end TauCeti.ClassFieldTheory
