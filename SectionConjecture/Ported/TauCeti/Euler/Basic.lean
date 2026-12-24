/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

import Mathlib.Algebra.Ring.Subring.Units
import TauCeti.GroupTheory.Index.Exact
import SectionConjecture.Standard.LocalCohomologyTwo
import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex

/-!
# The local Euler characteristic

Adapted from `TauCeti/NumberTheory/ClassFieldTheory/Local/EulerCharacteristic/Basic.lean`
and `TauCeti/RepresentationTheory/Homological/ContCohomology/SmoothDiscrete/Basic.lean`
at `60d20a3f9e61779462285003ca03dae654693043`.

For a finite smooth discrete Galois representation `A` over a nonarchimedean local field, this
file defines the three-term local Euler characteristic

```text
χ_F(A) = |H⁰(F, A)| |H²(F, A)| / |H¹(F, A)|.
```

Over a finite compatible extension `F` of `ℚ_p` (`TauCeti.FinitePadicExtension`) it also defines
the normalized absolute value of the order of `A`,

```text
φ_F(A) = ‖#A‖_F = |#A|_p ^ [F : ℚ_p] = p ^ (-[F : ℚ_p] v_p(#A)),
```

so that Tate's local Euler characteristic formula reads `χ_F = φ_F`.

## Main results

* `TauCeti.ClassFieldTheory.localEulerCharacteristic`: the positive-rational-valued local Euler
  characteristic of a finite smooth discrete Galois representation.
* `TauCeti.ClassFieldTheory.localEulerCharacteristic_congr`: invariance under isomorphism.
* `TauCeti.ClassFieldTheory.localCardNorm`: the normalized absolute value `φ_F(A)` of the order.
* `TauCeti.ClassFieldTheory.localCardNorm_congr`: invariance under isomorphism.
* `TauCeti.ClassFieldTheory.localCardNorm_mul_of_exact`: multiplicativity in short exact sequences.
-/

noncomputable section

namespace TauCeti

open CategoryTheory

variable {R : Type} [CommRing R] [TopologicalSpace R] {G : Type} [Group G] [TopologicalSpace G]

attribute [local instance] TopRep.distribMulAction

/-- Smoothness passes to the source of an injective morphism: a continuous injection into a
discrete space has discrete source, and by equivariance the stabilizer of `x` is the stabilizer
of `f x`. -/
lemma IsSmoothDiscrete.of_injective {X Y : TopRep R G} (f : X ⟶ Y)
    (hf : Function.Injective f.hom) (hY : IsSmoothDiscrete R Y) : IsSmoothDiscrete R X := by
  have := hY.discreteTopology
  refine ⟨.of_continuous_injective f.hom.continuous hf, fun x ↦ ?_⟩
  have hstab : {g : G | X.ρ g x = x} = {g : G | Y.ρ g (f.hom x) = f.hom x} := by
    ext g
    simp only [Set.mem_ofPred_eq, ← f.hom.isIntertwining g x, hf.eq_iff]
  rw [hstab]
  exact hY.stabilizer_isOpen _

/-- Smoothness passes to the target of a surjective morphism with discrete target: the stabilizer
of `f x` is a subgroup containing the open stabilizer of `x`, hence open since `G` has separately
continuous multiplication. That continuity cannot be dropped: for `G` cyclic of order four with
only `{1}` open among its proper nonempty subsets, `ℤ[i]` with a generator acting by `i` is smooth
discrete, but in its quotient `ℤ[i]/2` the stabilizer of `1` is `{1, g²}`, which is not open.
Discreteness of the target is a hypothesis because the topology of `Y` is part of its data. Of the
source only the openness of its point stabilizers is used, not its discreteness, so a smooth
discrete source supplies `hX` as `TauCeti.IsSmoothDiscrete.stabilizer_isOpen`. -/
lemma IsSmoothDiscrete.of_surjective [SeparatelyContinuousMul G] {X Y : TopRep R G}
    [DiscreteTopology Y.V] (f : X ⟶ Y) (hf : Function.Surjective f.hom)
    (hX : ∀ x : X.V, IsOpen {g : G | X.ρ g x = x}) : IsSmoothDiscrete R Y := by
  refine ⟨‹_›, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf y
  rw [← TopRep.coe_stabilizer]
  apply Subgroup.isOpen_mono (H₁ := MulAction.stabilizer G x)
  · intro g hg
    simp only [MulAction.mem_stabilizer_iff, TopRep.distribMulAction_smul] at hg ⊢
    rw [← f.hom.isIntertwining, hg]
  · simpa only [TopRep.coe_stabilizer] using hX x

end TauCeti

namespace TauCeti.ClassFieldTheory

open ContCohomology TauCeti.ContinuousCohomology CategoryTheory

variable {n : ℕ}

section EulerCharacteristic

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Finiteness of the three cohomology groups in Tate's Euler characteristic. -/
theorem finite_H (hn : (n : F) ≠ 0) (A : GalRep n F)
    (hA : IsSmoothDiscrete (ZMod n) A) [Finite A.V] {i : ℕ} (hi : i ≤ 2) :
    Finite (continuousCohomology i A) := by
  rcases Nat.eq_or_lt_of_le hi with rfl | hi
  · exact SectionConjecture.Standard.finite_continuousCohomology_two_local hn A hA
  · exact finite_continuousCohomology_of_le_one hn A hA (by omega)

/-- **The three-term local Euler characteristic** of a finite smooth discrete Galois
representation, as a positive rational number:
`χ_F(A) = |H⁰(F, A)| |H²(F, A)| / |H¹(F, A)|`. -/
def localEulerCharacteristic (hn : (n : F) ≠ 0) (A : GalRep n F)
    [Finite A.V] [Fact (IsSmoothDiscrete (ZMod n) A)] :
    Units.posSubgroup ℚ := by
  have h₀ : Finite (continuousCohomology 0 A) :=
    finite_H (F := F) (n := n) hn A Fact.out (i := 0) (by omega)
  have h₁ : Finite (continuousCohomology 1 A) :=
    finite_H (F := F) (n := n) hn A Fact.out (i := 1) (by omega)
  have h₂ : Finite (continuousCohomology 2 A) :=
    finite_H (F := F) (n := n) hn A Fact.out (i := 2) (by omega)
  let q : ℚ :=
    (Nat.card (continuousCohomology 0 A) : ℚ) * Nat.card (continuousCohomology 2 A) /
      Nat.card (continuousCohomology 1 A)
  have hq : 0 < q := div_pos
    (mul_pos
      (by exact_mod_cast @Nat.card_pos (continuousCohomology 0 A) inferInstance h₀)
      (by exact_mod_cast @Nat.card_pos (continuousCohomology 2 A) inferInstance h₂))
    (by exact_mod_cast @Nat.card_pos (continuousCohomology 1 A) inferInstance h₁)
  exact ⟨Units.mk0 q hq.ne', hq⟩

/-- The value of `localEulerCharacteristic` in `ℚ`. -/
@[simp]
theorem localEulerCharacteristic_coe (hn : (n : F) ≠ 0) (A : GalRep n F)
    [Finite A.V] [Fact (IsSmoothDiscrete (ZMod n) A)] :
    ((localEulerCharacteristic hn A).val : ℚ) =
      (Nat.card (continuousCohomology 0 A) : ℚ) * Nat.card (continuousCohomology 2 A) /
        Nat.card (continuousCohomology 1 A) := by
  rfl

/-- **Isomorphism invariance of the local Euler characteristic.** Isomorphic representations have
the same local Euler characteristic; finiteness and smoothness of `B` follow from those of `A`
along the isomorphism. -/
theorem localEulerCharacteristic_congr (hn : (n : F) ≠ 0) {A B : GalRep n F}
    [Finite A.V] [Fact (IsSmoothDiscrete (ZMod n) A)] (e : A ≅ B) :
    haveI : Finite B.V := .of_surjective e.hom.hom fun y ↦ ⟨e.inv.hom y, by simp⟩
    haveI : Fact (IsSmoothDiscrete (ZMod n) B) :=
      ⟨.of_injective e.inv (fun x y h ↦ by simpa using congr(e.hom.hom $h)) Fact.out⟩
    localEulerCharacteristic hn A = localEulerCharacteristic hn B := by
  have hcard (i : ℕ) : Nat.card (continuousCohomology i A) = Nat.card (continuousCohomology i B) :=
    Nat.card_congr ((continuousCohomologyFunctor (ZMod n) _ i).mapIso
      e).toContinuousLinearEquiv.toEquiv
  apply Subtype.ext
  apply Units.ext
  simp only [localEulerCharacteristic_coe, hcard]

end EulerCharacteristic

section CardNorm

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (p : ℕ) [Fact p.Prime] [FinitePadicExtension F p]

/-- **The normalized absolute value of the order** of a finite Galois representation over a
finite compatible extension `F` of `ℚ_p`, as a positive rational number:
`φ_F(A) = ‖#A‖_F = |#A|_p ^ [F : ℚ_p] = p ^ (-[F : ℚ_p] v_p(#A))`, the right-hand side of Tate's
local Euler characteristic formula `χ_F(A) = φ_F(A)`. -/
def localCardNorm (A : GalRep n F) [Finite A.V] : Units.posSubgroup ℚ :=
  have hq : 0 < padicNorm p (Nat.card A.V) ^ Module.finrank ℚ_[p] F :=
    pow_pos ((padicNorm.nonneg _).lt_of_ne
      (padicNorm.nonzero (Nat.cast_ne_zero.2 Nat.card_pos.ne')).symm) _
  ⟨Units.mk0 _ hq.ne', hq⟩

/-- The value of `localCardNorm` in `ℚ`. -/
@[simp]
theorem localCardNorm_coe (A : GalRep n F) [Finite A.V] :
    ((localCardNorm p A).val : ℚ) = padicNorm p (Nat.card A.V) ^ Module.finrank ℚ_[p] F := by
  rfl

/-- **Isomorphism invariance of `localCardNorm`.** Isomorphic representations have the same
order, hence the same normalized absolute value of the order. -/
theorem localCardNorm_congr {A B : GalRep n F} [Finite A.V] (e : A ≅ B) :
    haveI : Finite B.V := .of_surjective e.hom.hom fun y ↦ ⟨e.inv.hom y, by simp⟩
    localCardNorm p A = localCardNorm p B := by
  apply Subtype.ext
  apply Units.ext
  simp only [localCardNorm_coe,
    Nat.card_congr ((CategoryTheory.forget (GalRep n F)).mapIso e).toEquiv]

/-- **Multiplicativity of `localCardNorm`.** If `0 → A → B → C → 0` is an exact sequence of
representations with `B` finite, then `φ_F(B) = φ_F(A) φ_F(C)`: the order of `B` is the product
of the orders of `A` and `C`, and the `p`-adic norm is multiplicative. -/
theorem localCardNorm_mul_of_exact {A B C : GalRep n F} [Finite B.V]
    (f : A ⟶ B) (g : B ⟶ C) (hf : Function.Injective f.hom)
    (hfg : Function.Exact f.hom g.hom) (hg : Function.Surjective g.hom) :
    haveI : Finite A.V := .of_injective _ hf
    haveI : Finite C.V := .of_surjective _ hg
    localCardNorm p B = localCardNorm p A * localCardNorm p C := by
  have : Finite A.V := .of_injective _ hf
  have : Finite C.V := .of_surjective _ hg
  have hcard : Nat.card B.V = Nat.card A.V * Nat.card C.V := by
    have hker : g.hom.toAddMonoidHom.ker = f.hom.toAddMonoidHom.range := by
      ext b
      exact (hfg b).trans Iff.rfl
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.hom.toAddMonoidHom.ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective
        g.hom.toAddMonoidHom hg).toEquiv, hker, mul_comm]
    exact congrArg (· * Nat.card C.V) (Nat.card_congr (Equiv.ofInjective _ hf)).symm
  apply Subtype.ext
  apply Units.ext
  simp only [localCardNorm_coe, Subgroup.coe_mul, Units.val_mul, hcard, Nat.cast_mul,
    padicNorm.mul, mul_pow]

end CardNorm

end TauCeti.ClassFieldTheory
