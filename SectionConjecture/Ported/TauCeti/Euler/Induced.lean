/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
import SectionConjecture.Ported.TauCeti.Euler.FiniteQuotient
import SectionConjecture.Ported.TauCeti.Euler.Basic
import SectionConjecture.Ported.TauCeti.Euler.Shapiro
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import SectionConjecture.Ported.TauCeti.LocalCohomology.Transport
import SectionConjecture.Ported.TauCeti.Euler.ShapiroInflation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic

/-!
# The local Euler characteristic of an induced module

Adapted from `TauCeti/NumberTheory/ClassFieldTheory/Local/EulerCharacteristic/Induced.lean`
and `TauCeti/RepresentationTheory/Induction/FiniteDimensional/Basic.lean`
at `60d20a3f9e61779462285003ca03dae654693043`.

Let `V` be an open normal subgroup of `G_K`, `C` a subgroup of the finite quotient `G_K ⧸ V`, and
`L/K` a finite extension embedded by `σ : L →ₐ[K] Kˢ` whose absolute Galois group is the preimage
of `C` in `G_K`, so that `L` is the fixed field `K_C` of `C`. For a finite `ℤ/n`-representation `B`
of `C`, read as the Galois representation `shapiroGalRep` of `L`, this file proves the Shapiro step
of the dévissage of the local Euler-characteristic formula:

```text
χ_K(Ind_C^{G_K ⧸ V} B) = χ_L(B),        φ_K(Ind_C^{G_K ⧸ V} B) = φ_L(B).
```

The first is Shapiro's lemma for inflated induced representations
(`ContinuousCohomology.indInflationShapiroIso`), read on `G_L` through the isomorphism of `G_L`
with the preimage of `C`. The second is the cardinality formula `#Ind B = #B ^ [L : K]` together
with the tower formula `[L : ℚ_p] = [L : K] [K : ℚ_p]`.

When the algebraic closure of `K` is Galois over `K`, we can take `L` to be
`shapiroField K V C` with embedding `shapiroFieldEmbedding`. We also allow an abstract
finite embedded field `L` since the local-field structure is data. The normalized-order identity
uses compatible `ℚ_p`-algebras on `K` and `L` with `IsScalarTower ℚ_[p] K L`.

## Main definitions

* `TauCeti.ClassFieldTheory.shapiroGalRep`: a representation of `C` read as a Galois
  representation of `L`.

## Main results

* `TauCeti.ClassFieldTheory.localEulerCharacteristic_galRepOfQuotient_ind`:
  `χ_K(Ind_C^{G_K ⧸ V} B) = χ_L(B)`.
* `TauCeti.ClassFieldTheory.localCardNorm_galRepOfQuotient_ind`:
  `φ_K(Ind_C^{G_K ⧸ V} B) = φ_L(B)`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., proof of (7.3.1).
* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., I, proof of Theorem 2.8.
-/

noncomputable section

namespace TauCeti.Rep

universe u v w

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {S : Subgroup G}

/-- Induction from a subgroup of finite index preserves finite cardinality. -/
instance finite_ind [S.FiniteIndex] (A : Rep.{max w u} k S) [Finite A] :
    Finite (Rep.ind S.subtype A) :=
  have : Finite (Quotient (QuotientGroup.rightRel S)) :=
    .of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel S).symm
  .of_equiv _ (indSubtypeEquivPi A).symm.toEquiv

/-- **The cardinality of an induced representation**: induction from a subgroup of finite index
raises the cardinality of the underlying module to the power of the index. -/
theorem natCard_ind [S.FiniteIndex] (A : Rep.{max w u} k S) :
    Nat.card (Rep.ind S.subtype A) = Nat.card A ^ S.index := by
  have : Finite (Quotient (QuotientGroup.rightRel S)) :=
    .of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel S).symm
  rw [Nat.card_congr (indSubtypeEquivPi A).toEquiv, Nat.card_fun,
    Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel S), Subgroup.index]

end TauCeti.Rep

open TauCeti.ContCohomology in
attribute [local instance] TopRep.distribMulAction in
/-- Transport the cohomology orders of discrete coefficient modules along a
topological group isomorphism by restricting scalars to the integers. -/
theorem ContinuousMulEquiv.natCard_continuousCohomology_res
    {R G H : Type} [Ring R] [TopologicalSpace R]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (e : H ≃ₜ* G) (X : TopRep.{0} R G) [DiscreteTopology X.V] (n : ℕ) :
    Nat.card (continuousCohomology n (TopRep.res (e.toMulEquiv.toMonoidHom) X)) =
      Nat.card (continuousCohomology n X) := by
  let Y := TopRep.res (e.toMulEquiv.toMonoidHom) X
  have : DiscreteTopology Y.V := ‹DiscreteTopology X.V›
  let f : X.V ≃ₗ[ℤ] Y.V := LinearEquiv.refl ℤ _
  have hf : ∀ (h : H) (m : X.V), f (e h • m) = h • f m := fun _ _ ↦ rfl
  have h := TauCeti.ContinuousCohomology.map_ofDiscreteModulePair_bijective_of_continuousMulEquiv
    e f hf n
  exact Nat.card_congr (((ofDiscreteModuleRestrictScalarsIntEquiv Y n).symm.toEquiv.trans
    (Equiv.ofBijective _ h).symm).trans (ofDiscreteModuleRestrictScalarsIntEquiv X n).toEquiv)

namespace TauCeti.ClassFieldTheory

open CategoryTheory ContCohomology

variable {K : Type} [Field K] {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
  (σ : L →ₐ[K] SeparableClosure K)

/-! ### A representation of `C` as a Galois representation of `L` -/

variable (n : ℕ) {V : OpenNormalSubgroup (Field.absoluteGaloisGroup K)}
  {C : Subgroup (Field.absoluteGaloisGroup K ⧸ V.toSubgroup)}
  (hσ : (absoluteGaloisGroupExtend K L σ).range = C.comap (QuotientGroup.mk' V.toSubgroup))

/-- **A representation `B` of `C ≤ G_K ⧸ V` as a Galois representation of the fixed field `L` of
`C`**, when `G_L` is the preimage of `C`: `G_L` acts through `G_L ≅ π⁻¹(C) → C`, with the discrete
topology. It is the inflation `ContinuousCohomology.comapInflation` of `B` to the preimage of `C`,
read on `G_L` along `absoluteGaloisGroupExtendEquiv`. Its underlying module is identified with
that of `B` by `shapiroGalRepLinearEquiv`. -/
def shapiroGalRep (B : Rep (ZMod n) C) : GalRep n L :=
  TopRep.res ((absoluteGaloisGroupExtendEquiv K L σ hσ).toMulEquiv.toMonoidHom :
      Field.absoluteGaloisGroup L →* C.comap (QuotientGroup.mk' V.toSubgroup))
    (ContinuousCohomology.comapInflation V C B).obj

variable (B : Rep (ZMod n) C)

/-- The identification of the underlying module of `shapiroGalRep` with that of `B`. -/
def shapiroGalRepLinearEquiv : (shapiroGalRep σ n hσ B).V ≃ₗ[ZMod n] B.V :=
  ContinuousCohomology.comapInflationLinearEquiv B

/-- An element of `G_L` acts on `shapiroGalRep` through the class in `C` of its image in `G_K`
(`coe_absoluteGaloisGroupExtendEquiv_apply`). -/
@[simp]
theorem shapiroGalRepLinearEquiv_ρ_apply (g : Field.absoluteGaloisGroup L)
    (b : (shapiroGalRep σ n hσ B).V) :
    shapiroGalRepLinearEquiv σ n hσ B ((shapiroGalRep σ n hσ B).ρ g b) =
      B.ρ ((QuotientGroup.mk' V.toSubgroup).subgroupComap C
        (absoluteGaloisGroupExtendEquiv K L σ hσ g)) (shapiroGalRepLinearEquiv σ n hσ B b) :=
  ContinuousCohomology.comapInflationLinearEquiv_ρ_apply B _ b

/-- `shapiroGalRep` carries the discrete topology. -/
instance : DiscreteTopology (shapiroGalRep σ n hσ B).V :=
  (ContinuousCohomology.comapInflation V C B).property.discreteTopology

/-- `shapiroGalRep` of a finite representation is finite. -/
instance [Finite B] : Finite (shapiroGalRep σ n hσ B).V :=
  .of_equiv _ (shapiroGalRepLinearEquiv σ n hσ B).symm.toEquiv

/-- `shapiroGalRep` is smooth: it is the restriction of a smooth representation along a continuous
homomorphism. -/
instance : Fact (IsSmoothDiscrete (ZMod n) (shapiroGalRep σ n hσ B)) :=
  ⟨(ContinuousCohomology.comapInflation V C B).property.res
    (absoluteGaloisGroupExtendEquiv K L σ hσ).continuous_toFun⟩

/-! ### Shapiro's lemma for the two invariants -/

/-- **Shapiro's lemma for the local Euler characteristic.** For `L` the fixed field of
`C ≤ G_K ⧸ V`, the Euler characteristic over `K` of the inflation of `Ind_C^{G_K ⧸ V} B` is the
Euler characteristic over `L` of `B`: `χ_K(Ind B) = χ_L(B)`. -/
theorem localEulerCharacteristic_galRepOfQuotient_ind
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    (hn : (n : K) ≠ 0) [Finite B] :
    localEulerCharacteristic hn ((galRepOfQuotient n K V).obj (Rep.ind C.subtype B)) =
      localEulerCharacteristic
        (map_natCast (algebraMap K L) n ▸ (map_ne_zero (algebraMap K L)).2 hn)
        (shapiroGalRep σ n hσ B) := by
  have : DiscreteTopology (ContinuousCohomology.comapInflation V C B).obj.V :=
    (ContinuousCohomology.comapInflation V C B).property.discreteTopology
  have hcard (i : ℕ) :
      Nat.card (continuousCohomology i ((galRepOfQuotient n K V).obj (Rep.ind C.subtype B))) =
        Nat.card (continuousCohomology i (shapiroGalRep σ n hσ B)) :=
    (ContinuousCohomology.natCard_continuousCohomology_ind_inflation B i).trans
      (ContinuousMulEquiv.natCard_continuousCohomology_res
        (absoluteGaloisGroupExtendEquiv K L σ hσ) _ i).symm
  apply Subtype.ext
  apply Units.ext
  simp only [localEulerCharacteristic_coe, hcard]

/-- **Shapiro's lemma for the normalized order.** For `L` the fixed field of `C ≤ G_K ⧸ V`, the
invariant `φ_K(A) = ‖#A‖_K = |#A|_p ^ [K : ℚ_p]` of the inflation of `Ind_C^{G_K ⧸ V} B` is that of
`B` over `L`: `#Ind B = #B ^ [L : K]` and `[L : ℚ_p] = [K : ℚ_p] [L : K]`. -/
theorem localCardNorm_galRepOfQuotient_ind (p : ℕ) [Fact p.Prime]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [FinitePadicExtension K p]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [FinitePadicExtension L p]
    [IsScalarTower ℚ_[p] K L] [Finite B] :
    localCardNorm p ((galRepOfQuotient n K V).obj (Rep.ind C.subtype B)) =
      localCardNorm p (shapiroGalRep σ n hσ B) := by
  have hcard : Nat.card ((galRepOfQuotient n K V).obj (Rep.ind C.subtype B)).V =
      Nat.card B.V ^ Module.finrank K L := by
    rw [galRepOfQuotient_obj_V, Rep.natCard_ind,
      index_eq_finrank_of_range_absoluteGaloisGroupExtend_eq_comap hσ]
  have hcard' : Nat.card (shapiroGalRep σ n hσ B).V = Nat.card B.V :=
    Nat.card_congr (shapiroGalRepLinearEquiv σ n hσ B).toEquiv
  -- The tower formula, stated over an arbitrary base field: elaborating it at `ℚ_[p]` directly
  -- spends the instance budget on `StrongRankCondition ℚ_[p]`.
  have htower (k : Type) [Field k] [Algebra k K] [Algebra k L] [IsScalarTower k K L] :
      Module.finrank K L * Module.finrank k K = Module.finrank k L :=
    (mul_comm _ _).trans (Module.finrank_mul_finrank k K L)
  apply Subtype.ext
  apply Units.ext
  rw [localCardNorm_coe, localCardNorm_coe, hcard, hcard', Nat.cast_pow,
    IsAbsoluteValue.abv_pow (padicNorm p), ← pow_mul, htower]

end TauCeti.ClassFieldTheory
