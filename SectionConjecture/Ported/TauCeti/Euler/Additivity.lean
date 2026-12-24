/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

import TauCeti.GroupTheory.Index.Exact
import SectionConjecture.Standard.LocalDimension
import SectionConjecture.Ported.TauCeti.Euler.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence
import TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeZero

/-!
# Additivity of the local Euler characteristic

Adapted from `TauCeti/NumberTheory/ClassFieldTheory/Local/EulerCharacteristic/Additivity.lean`
at `60d20a3f9e61779462285003ca03dae654693043`.

Let `F` be a characteristic-zero nonarchimedean local field and let `n` be invertible in `F`.
The three-term local Euler characteristic `χ_F` is multiplicative in short exact sequences of
finite smooth discrete `ZMod n`-representations. If `0 → A → B → C → 0` is exact, then
`χ_F(B) = χ_F(A) χ_F(C)`. Thus `χ_F` respects the relations defining the Grothendieck group
of finite smooth discrete Galois representations. A composition series computes `χ_F` as the
product of its values on the simple constituents. This reduction underlies Tate's local Euler
characteristic formula, which gives `χ_F(A)` as the reciprocal of the index of
`#A · 𝒪_F` in `𝒪_F`.

## Main results

* `TauCeti.ClassFieldTheory.localEulerCharacteristic_mul_of_exact`: multiplicativity in a short
  exact sequence `0 → A → B → C → 0` with `B` finite and smooth discrete and `C` discrete.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., I, Theorem 2.8.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (7.3.1).
-/

noncomputable section

namespace TauCeti.ClassFieldTheory

open CategoryTheory ContCohomology TauCeti.ContinuousCohomology

attribute [local instance] TopRep.distribMulAction

variable {n : ℕ} {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

/-- The cardinality identity of the nine-term long exact sequence `H⁰ → H¹ → H²` of a short exact
sequence `0 → A → B → C → 0`, in terms of the continuous cohomology of `A`, `B` and `C`. -/
private theorem natCard_continuousCohomology_identity_of_exact
    {A B C : GalRep n F} [Finite B.V] [Fact (IsSmoothDiscrete (ZMod n) B)]
    [DiscreteTopology A.V] [DiscreteTopology B.V] [DiscreteTopology C.V]
    [ContinuousSMul (Field.absoluteGaloisGroup F) A.V]
    [ContinuousSMul (Field.absoluteGaloisGroup F) B.V]
    [ContinuousSMul (Field.absoluteGaloisGroup F) C.V]
    (f : A ⟶ B) (g : B ⟶ C) (hf : Function.Injective f.hom)
    (hfg : Function.Exact f.hom g.hom) (hg : Function.Surjective g.hom) :
    Nat.card (continuousCohomology 0 B) * Nat.card (continuousCohomology 2 B) *
        (Nat.card (continuousCohomology 1 A) * Nat.card (continuousCohomology 1 C)) =
      Nat.card (continuousCohomology 1 B) *
        (Nat.card (continuousCohomology 0 A) * Nat.card (continuousCohomology 2 A) *
          (Nat.card (continuousCohomology 0 C) * Nat.card (continuousCohomology 2 C))) := by
  let S : DiscreteShortExact (Field.absoluteGaloisGroup F) A.V B.V C.V :=
    { incl := f.hom.toAddMonoidHom
      proj := g.hom.toAddMonoidHom
      incl_equivariant := fun σ a ↦ f.hom.isIntertwining σ a
      proj_equivariant := fun σ b ↦ g.hom.isIntertwining σ b
      incl_injective := hf
      proj_surjective := hg
      exact := hfg }
  have : Finite A.V := .of_injective _ hf
  have : Finite (ofDiscreteModule ℤ (Field.absoluteGaloisGroup F) A.V).V := ‹Finite A.V›
  have : ContinuousSMul (Field.absoluteGaloisGroup F)
      (ofDiscreteModule ℤ (Field.absoluteGaloisGroup F) A.V).V :=
    ‹ContinuousSMul (Field.absoluteGaloisGroup F) A.V›
  have : Subsingleton (continuousCohomology 3
      (ofDiscreteModule ℤ (Field.absoluteGaloisGroup F) A.V)) :=
    SectionConjecture.Standard.subsingleton_continuousCohomology_of_forall_prime_cd_le
      _ (SectionConjecture.Standard.local_cohomologicalDimensionAt_le_two F) (by decide)
  let i := ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant
  let p := ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant
  let fi (n : ℕ) := (coeffMap i n).hom.toLinearMap.toAddMonoidHom
  let fp (n : ℕ) := (coeffMap p n).hom.toLinearMap.toAddMonoidHom
  let δ (n : ℕ) := (S.delta n).hom.toLinearMap.toAddMonoidHom
  have hi (n : ℕ) : Function.Exact (fi n) (fp n) := S.longExact_exact₂ n
  have hp (n : ℕ) : Function.Exact (fp n) (δ n) := S.longExact_exact₃ n
  have hd (n : ℕ) : Function.Exact (δ n) (fi (n + 1)) := S.longExact_exact₁ n
  have hfirst : Function.Injective (fi 0) := by
    let eA := explicitH0IsoContinuousCohomology (Field.absoluteGaloisGroup F) A.V
    let eB := explicitH0IsoContinuousCohomology (Field.absoluteGaloisGroup F) B.V
    intro x y h
    obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso eA.hom).surjective x
    obtain ⟨b, rfl⟩ := (ConcreteCategory.bijective_of_isIso eA.hom).surjective y
    have hAB : eB.hom (explicitCoeff0 (Field.absoluteGaloisGroup F) A.V S.inclDistribMulActionHom a) =
        eB.hom (explicitCoeff0 (Field.absoluteGaloisGroup F) A.V S.inclDistribMulActionHom b) :=
      (explicitH0Iso_coeffMap (Field.absoluteGaloisGroup F) A.V B.V S.inclDistribMulActionHom a).symm.trans
        (h.trans (explicitH0Iso_coeffMap (Field.absoluteGaloisGroup F) A.V B.V S.inclDistribMulActionHom b))
    apply congrArg (fun z : H0 (Field.absoluteGaloisGroup F) A.V ↦ eA.hom z)
    exact Subtype.ext (S.incl_injective (congrArg Subtype.val
      ((ConcreteCategory.bijective_of_isIso eB.hom).injective hAB)))
  have hex := AddMonoidHom.card_mul_card_mul_card_mul_card_mul_card_of_exact
    (fi 0) (fp 0) (δ 0) (fi 1) (fp 1) (δ 1) (fi 2) (fp 2)
    hfirst (hi 0).addMonoidHom_ker_eq.symm (hp 0).addMonoidHom_ker_eq.symm
    (hd 0).addMonoidHom_ker_eq.symm (hi 1).addMonoidHom_ker_eq.symm
    (hp 1).addMonoidHom_ker_eq.symm (hd 1).addMonoidHom_ker_eq.symm
    (hi 2).addMonoidHom_ker_eq.symm (S.coeffMap_proj_surjective (n := 2))
  have card (X : GalRep n F) [DiscreteTopology X.V] (j : ℕ) :
      Nat.card (continuousCohomology j (ofDiscreteModule ℤ (Field.absoluteGaloisGroup F) X.V)) =
        Nat.card (continuousCohomology j X) :=
    Nat.card_congr (ofDiscreteModuleRestrictScalarsIntEquiv X j).toEquiv
  simp only [card A, card B, card C] at hex
  ring_nf at hex ⊢
  exact hex.symm

omit [CharZero F] in
/-- Multiplicativity of the local Euler characteristic follows from the cardinality identity
relating the continuous cohomology of `A`, `B` and `C`. -/
private theorem localEulerCharacteristic_mul_of_natCard_identity (hn : (n : F) ≠ 0)
    {A B C : GalRep n F} [Finite A.V] [Fact (IsSmoothDiscrete (ZMod n) A)] [Finite B.V]
    [Fact (IsSmoothDiscrete (ZMod n) B)] [Finite C.V] [Fact (IsSmoothDiscrete (ZMod n) C)]
    (h : Nat.card (continuousCohomology 0 B) * Nat.card (continuousCohomology 2 B) *
        (Nat.card (continuousCohomology 1 A) * Nat.card (continuousCohomology 1 C)) =
      Nat.card (continuousCohomology 1 B) *
        (Nat.card (continuousCohomology 0 A) * Nat.card (continuousCohomology 2 A) *
          (Nat.card (continuousCohomology 0 C) * Nat.card (continuousCohomology 2 C)))) :
    localEulerCharacteristic hn B =
      localEulerCharacteristic hn A * localEulerCharacteristic hn C := by
  apply Subtype.ext
  apply Units.ext
  simp only [localEulerCharacteristic_coe, Subgroup.coe_mul, Units.val_mul]
  have hhex : (Nat.card (continuousCohomology 0 B) : ℚ) *
          Nat.card (continuousCohomology 2 B) *
          (Nat.card (continuousCohomology 1 A) * Nat.card (continuousCohomology 1 C)) =
        Nat.card (continuousCohomology 1 B) *
          (Nat.card (continuousCohomology 0 A) * Nat.card (continuousCohomology 2 A) *
            (Nat.card (continuousCohomology 0 C) * Nat.card (continuousCohomology 2 C))) := by
    exact_mod_cast h
  have hA₁ : Finite (continuousCohomology 1 A) := finite_H hn A Fact.out (by omega)
  have hB₁ : Finite (continuousCohomology 1 B) := finite_H hn B Fact.out (by omega)
  have hC₁ : Finite (continuousCohomology 1 C) := finite_H hn C Fact.out (by omega)
  have hA₁ne : (Nat.card (continuousCohomology 1 A) : ℚ) ≠ 0 := by
    exact_mod_cast (@Nat.card_pos (continuousCohomology 1 A) inferInstance hA₁).ne'
  have hB₁ne : (Nat.card (continuousCohomology 1 B) : ℚ) ≠ 0 := by
    exact_mod_cast (@Nat.card_pos (continuousCohomology 1 B) inferInstance hB₁).ne'
  have hC₁ne : (Nat.card (continuousCohomology 1 C) : ℚ) ≠ 0 := by
    exact_mod_cast (@Nat.card_pos (continuousCohomology 1 C) inferInstance hC₁).ne'
  field_simp [hA₁ne, hB₁ne, hC₁ne]
  ring_nf at hhex ⊢
  exact hhex

/-- **Additivity of the local Euler characteristic.** If
`0 → A → B → C → 0` is an exact sequence of representations with `B` finite and smooth discrete
and `C` discrete, then `χ_F(B) = χ_F(A) χ_F(C)`. Finiteness of `A` and `C` and smoothness of `A`
and `C` follow from the sequence (`TauCeti.IsSmoothDiscrete.of_injective`,
`TauCeti.IsSmoothDiscrete.of_surjective`). Discreteness of `C` is assumed: the topology of `C` is
part of its data, and a continuous surjection from a discrete module need not have discrete
target. -/
theorem localEulerCharacteristic_mul_of_exact (hn : IsUnit (n : F)) {A B C : GalRep n F}
    [Finite B.V] [Fact (IsSmoothDiscrete (ZMod n) B)] [DiscreteTopology C.V]
    (f : A ⟶ B) (g : B ⟶ C) (hf : Function.Injective f.hom)
    (hfg : Function.Exact f.hom g.hom) (hg : Function.Surjective g.hom) :
    haveI : Finite A.V := .of_injective _ hf
    haveI : Finite C.V := .of_surjective _ hg
    haveI : Fact (IsSmoothDiscrete (ZMod n) A) := ⟨.of_injective f hf Fact.out⟩
    haveI : Fact (IsSmoothDiscrete (ZMod n) C) :=
      ⟨.of_surjective g hg (IsSmoothDiscrete.stabilizer_isOpen Fact.out)⟩
    localEulerCharacteristic hn.ne_zero B =
      localEulerCharacteristic hn.ne_zero A * localEulerCharacteristic hn.ne_zero C := by
  have : Finite A.V := .of_injective _ hf
  have : Finite C.V := .of_surjective _ hg
  have : Fact (IsSmoothDiscrete (ZMod n) A) := ⟨.of_injective f hf Fact.out⟩
  have : Fact (IsSmoothDiscrete (ZMod n) C) :=
    ⟨.of_surjective g hg (IsSmoothDiscrete.stabilizer_isOpen Fact.out)⟩
  let _ : DiscreteTopology A.V :=
    (Fact.out : IsSmoothDiscrete (ZMod n) A).discreteTopology
  let _ : DiscreteTopology B.V :=
    (Fact.out : IsSmoothDiscrete (ZMod n) B).discreteTopology
  let _ : ContinuousSMul (Field.absoluteGaloisGroup F) A.V :=
    (Fact.out : IsSmoothDiscrete (ZMod n) A).continuousSMul
  let _ : ContinuousSMul (Field.absoluteGaloisGroup F) B.V :=
    (Fact.out : IsSmoothDiscrete (ZMod n) B).continuousSMul
  let _ : ContinuousSMul (Field.absoluteGaloisGroup F) C.V :=
    (Fact.out : IsSmoothDiscrete (ZMod n) C).continuousSMul
  exact localEulerCharacteristic_mul_of_natCard_identity hn.ne_zero
    (natCard_continuousCohomology_identity_of_exact f g hf hfg hg)

end TauCeti.ClassFieldTheory
