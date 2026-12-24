/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.FieldTheory.GaloisCohomology.Coefficients
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Existence
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.CohomologicalDimension
import TauCeti.Topology.Algebra.Group.Profinite.ProP.CohomologicalDimension
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.TrivialFp

/-!
# The cohomological dimension bound from Kummer-coefficient vanishing

Adapted from TauCetiProject/TauCeti at `60d20a3f9e61779462285003ca03dae654693043`:
* `TauCeti/FieldTheory/GaloisCohomology/Coefficients.lean`
* `TauCeti/FieldTheory/GaloisCohomology/Kummer/CoeffProP.lean`
* `TauCeti/NumberTheory/ClassFieldTheory/Local/CohomologicalDimension/AbsoluteGaloisGroup.lean`

See J.-P. Serre, *Galois Cohomology*, Ch. II, §5.3, proof of Prop. 12.
-/

namespace TauCeti

variable {K : Type*} [Field K] {n ℓ : ℕ} [Fact ℓ.Prime]

/-- **`μₙ` has `n` elements** for `n` invertible in `K`. -/
theorem natCard_kummerCoeff (hn : IsUnit (n : K)) : Nat.card (KummerCoeff K n) = n := by
  have : NeZero (n : K) := ⟨hn.ne_zero⟩
  have : NeZero n := NeZero.of_neZero_natCast K
  exact (Nat.card_congr Additive.toMul).trans
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity (SeparableClosure K) n)

/-- **A pro-`ℓ` subgroup of `G_K` fixes the `ℓ`-th roots of unity**, for a prime `ℓ` invertible in
`K`: its image under the cyclotomic character `G_K → (ℤ/ℓ)ˣ` is an `ℓ`-group in a group of order
`ℓ - 1`, hence trivial. -/
theorem smul_kummerCoeff_eq_self_of_isProP (hℓ : IsUnit (ℓ : K))
    {P : Subgroup (AbsoluteGaloisGroup K)} (hP : IsProP ℓ P) (g : P) (x : KummerCoeff K ℓ) :
    g • x = x := by
  have : NeZero (ℓ : K) := ⟨hℓ.ne_zero⟩
  have hℓ1 : (1 : ZMod ℓ).val = 1 := ZMod.val_one ℓ
  set L := SeparableClosure K
  have hcard := HasEnoughRootsOfUnity.natCard_rootsOfUnity L ℓ
  let χ := modularCyclotomicCharacter L hcard
  let ρ := MulSemiringAction.toRingAut (AbsoluteGaloisGroup K) L
  let f : P →* (ZMod ℓ)ˣ := (χ.comp ρ).comp P.subtype
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L ℓ
  have hζu := hζ.isUnit_unit (Fact.out : ℓ.Prime).ne_zero
  -- an automorphism fixing `ζ` fixes every `ℓ`-th root of unity, so has trivial character
  have hker : IsOpen (f.ker : Set P) := by
    refine Subgroup.isOpen_mono (H₁ := (MulAction.stabilizer (AbsoluteGaloisGroup K) ζ).comap
      P.subtype) (fun g hg => ?_) ((stabilizer_isOpen_of_isIntegral ζ).preimage
        continuous_subtype_val)
    rw [MonoidHom.mem_ker]
    refine Units.ext (modularCyclotomicCharacter.unique L hcard (ρ g) (c := 1) fun t ht => ?_).symm
    obtain ⟨i, -, rfl⟩ := hζu.eq_pow_of_mem_rootsOfUnity ht
    have hg' : (g : AbsoluteGaloisGroup K) ζ = ζ := by
      rw [← AlgEquiv.smul_def]
      exact MulAction.mem_stabilizer_iff.1 (Subgroup.mem_comap.1 hg)
    rw [hℓ1, pow_one, Units.val_pow_eq_pow_val, IsUnit.unit_spec, map_pow]
    exact congrArg (· ^ i) hg'
  -- the character is trivial on `P`
  have hf : ∀ g, f g = 1 := fun g => by
    obtain ⟨k, hk⟩ := hP.isPGroup_range f hker ⟨f g, g, rfl⟩
    have h₁ : f g ^ ℓ ^ k = 1 := congrArg Subtype.val hk
    have h₂ : f g ^ (ℓ - 1) = 1 := by
      rw [← ZMod.card_units ℓ]
      exact pow_card_eq_one
    have hcop : (ℓ ^ k).Coprime (ℓ - 1) :=
      Nat.Coprime.pow_left _ ((Nat.coprime_self_sub_right (Fact.out : ℓ.Prime).one_le).2
        (Nat.coprime_one_right _))
    have h : f g ^ Nat.gcd (ℓ ^ k) (ℓ - 1) = 1 := pow_gcd_eq_one.2 ⟨h₁, h₂⟩
    rwa [hcop.gcd_eq_one, pow_one] at h
  -- unfolding `f` and the two compositions, `f g` is `χ (ρ g)`
  have hχ : χ (ρ g) = 1 := by simpa only [f, MonoidHom.comp_apply, Subgroup.coe_subtype] using hf g
  refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
  have h := modularCyclotomicCharacter.spec L hcard (ρ g) x.toMul.property
  rw [hχ, Units.val_one, hℓ1, pow_one] at h
  -- `MulSemiringAction.toRingAut` is the action of `g` on `Kˢ`, which is evaluation
  have hρ : ∀ y, ρ g y = (g : AbsoluteGaloisGroup K) y := fun y => AlgEquiv.smul_def _ y
  rw [hρ] at h
  simpa [Additive.toMul_smul, rootsOfUnity.coe_smul, Subgroup.smul_def, AlgEquiv.smul_units_def]
    using h

end TauCeti

namespace TauCeti.ClassFieldTheory

open ContCohomology

variable {K : Type} [Field K] {ℓ : ℕ} [Fact ℓ.Prime]

/-- If the third cohomology with `μ_ℓ` coefficients vanishes on the closed subgroups of
`Gal(Kˢ/K)`, its `ℓ`-cohomological dimension is at most two. The closed Sylow pro-`ℓ`
subgroup acts trivially on these coefficients, and its cohomology detects the bound. -/
theorem cohomologicalDimensionAt_absoluteGaloisGroup_le_two_of_h3_kummerCoeff
    (hℓ : IsUnit (ℓ : K))
    (hvan : ∀ (V : Subgroup (AbsoluteGaloisGroup K)),
      IsClosed (V : Set (AbsoluteGaloisGroup K)) →
      Subsingleton (continuousCohomology 3 (ofDiscreteModule ℤ V (KummerCoeff K ℓ)))) :
    cohomologicalDimensionAt.{0} ℓ (AbsoluteGaloisGroup K) ≤ 2 := by
  obtain ⟨P, hP⟩ := exists_isProPSylow ℓ (AbsoluteGaloisGroup K)
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP.isClosed.isCompact
  rw [hP.cohomologicalDimensionAt_eq]
  refine (hP.isProP.cohomologicalDimensionAt_le_iff_subsingleton_cohomFp 2).2 ?_
  refine (subsingleton_continuousCohomology_iff_subsingleton_cohomFp_of_natCard_eq
    (KummerCoeff K ℓ) (natCard_kummerCoeff hℓ)
    (smul_kummerCoeff_eq_self_of_isProP hℓ hP.isProP) 3).1 ?_
  exact hvan P hP.isClosed

end TauCeti.ClassFieldTheory
