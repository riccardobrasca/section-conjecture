/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

import Mathlib.RepresentationTheory.FDRep
import Mathlib.Data.ZMod.Aut
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.NumberTheory.ClassFieldTheory.FiniteCohomology
import TauCeti.NumberTheory.ClassFieldTheory.MuNRep
import SectionConjecture.Ported.TauCeti.Euler.Discrete
import TauCeti.Topology.Algebra.GroupAction.Discrete

import TauCeti.RepresentationTheory.Continuous.Restriction

/-!
# Finite-quotient Galois coefficient representations

Adapted from `TauCeti/NumberTheory/ClassFieldTheory/FiniteQuotient.lean`
and `TauCeti/GroupTheory/SpecificGroups/Cyclic/Action/{Character,Kernel}.lean`
at `60d20a3f9e61779462285003ca03dae654693043`.

For an open normal subgroup `V` of `G_F`, `galRepOfQuotient` equips a representation of `G_F / V`
with the discrete topology and pulls its action back to `G_F`. Its values are smooth, and finite
modules remain finite. Conversely, every finite smooth discrete Galois representation is
isomorphic to a value of this functor for some `V`.

This is the coefficient reduction used to apply finite-group representation theory to local
Euler characteristics. Neither a local-field hypothesis nor a prime exponent is needed for the
reduction itself.

The quotient can be enlarged by adjoining roots of unity. For prime orders this preserves coprimality of the index with the prime.

The functor uses `discreteTopRepFunctor` and Mathlib's `TopRep.resFunctor`. The converse uses the
existing finite-set open-stabilizer theorem, not a second finite-quotient or Galois carrier.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, §VII.3,
  proof of (7.3.1).
* J. S. Milne, *Arithmetic Duality Theorems*, I, proof of Theorem 2.8.
-/

section

namespace TauCeti

variable {G : Type*} [Group G] {A : Type*} [AddGroup A] [DistribMulAction G A] [IsAddCyclic A]
  {n : ℕ}

/-- **The character of an action on a cyclic group.** If `G` acts by additive automorphisms on a
cyclic group `A` with `n` elements, each `g` acts as multiplication by a unit `χ(g)` of `ℤ/n`
(`TauCeti.smul_eq_cyclicActionCharacter_nsmul`). It is `DistribMulAction.toAddAut` followed by
Mathlib's `ZMod.AddAutEquivUnits`, transported along an isomorphism `A ≃+ ℤ/n`. -/
noncomputable def cyclicActionCharacter (hA : Nat.card A = n) : G →* (ZMod n)ˣ :=
  ((AddAut.congr (addEquivOfAddCyclicCardEq (hA.trans (Nat.card_zmod n).symm))).trans
    (ZMod.AddAutEquivUnits n)).toMultiplicativeLeft.toMonoidHom.comp (DistribMulAction.toAddAut G A)

/-- **The kernel of the character is the kernel of the action.** -/
theorem ker_cyclicActionCharacter (hA : Nat.card A = n) :
    (cyclicActionCharacter (G := G) hA).ker = (MulAction.toPermHom G A).ker := by
  rw [cyclicActionCharacter, MonoidHom.ker_comp_of_injective _ _ (MulEquiv.injective _)]
  ext g
  simp only [MonoidHom.mem_ker, Equiv.ext_iff]
  -- `Multiplicative.toAdd` is the identity on the underlying automorphism `x ↦ g • x`, which
  -- `simp` does not see through, so both directions are closed up to that unfolding.
  constructor
  · intro h x
    exact DFunLike.congr_fun (congrArg Multiplicative.toAdd h) x
  · intro h
    exact Multiplicative.toAdd.injective (AddEquiv.ext h)

end TauCeti

namespace TauCeti

variable (G : Type*) [Group G] (A : Type*) [AddGroup A] [DistribMulAction G A] [IsAddCyclic A]

/-- **The kernel of an action on a cyclic group has index dividing `φ (Nat.card A)`**: the action
factors through the automorphism group of `A`, which has `φ (Nat.card A)` elements when `A` is
finite. For an infinite cyclic `A` the divisibility is trivial: `Nat.card A = 0` and `φ 0 = 0`. -/
theorem index_ker_toPermHom_dvd_totient :
    (MulAction.toPermHom G A).ker.index ∣ (Nat.card A).totient := by
  rcases finite_or_infinite A with hA | hA
  · have : NeZero (Nat.card A) := ⟨Nat.card_pos.ne'⟩
    rw [← ker_cyclicActionCharacter (G := G) rfl, Subgroup.index_ker]
    refine (Subgroup.card_subgroup_dvd_card (cyclicActionCharacter (G := G) rfl).range).trans
      (dvd_of_eq ?_)
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  · simp [Nat.card_eq_zero_of_infinite]

end TauCeti

namespace TauCeti.ClassFieldTheory

open CategoryTheory

universe u

variable (n : ℕ) (F : Type u) [Field F]

/-- Read a `ZMod n`-representation of a finite Galois quotient as a discrete representation of
`G_F`, by restriction along the canonical quotient map. The body is exposed so the pointwise
action and morphism equations can use the original algebraic carriers. -/
noncomputable def galRepOfQuotient
    (V : OpenNormalSubgroup (Field.absoluteGaloisGroup F)) :
    Rep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup) ⥤ GalRep n F :=
  discreteTopRepFunctor (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup) ⋙
    TopRep.resFunctor (QuotientGroup.mk' V.toSubgroup)

/-- Inflation preserves addition of coefficient morphisms, allowing short complexes to be mapped. -/
instance (V : OpenNormalSubgroup (Field.absoluteGaloisGroup F)) :
    (galRepOfQuotient n F V).Additive where
  map_add := by intros; ext a; rfl

/-- The coefficient object is the discrete representation restricted along the quotient map. -/
theorem galRepOfQuotient_obj (V : OpenNormalSubgroup (Field.absoluteGaloisGroup F))
    (A : Rep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup)) :
    (galRepOfQuotient n F V).obj A =
      TopRep.res (QuotientGroup.mk' V.toSubgroup)
        (discreteTopRep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup) A) :=
  (rfl)

/-- Inflation does not change the underlying algebraic coefficient module. -/
@[simp]
theorem galRepOfQuotient_obj_V (V : OpenNormalSubgroup (Field.absoluteGaloisGroup F))
    (A : Rep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup)) :
    ((galRepOfQuotient n F V).obj A).V = A.V :=
  (rfl)

/-- The inflated action is the quotient action evaluated on the class of the automorphism. -/
@[simp]
theorem galRepOfQuotient_ρ_apply (V : OpenNormalSubgroup (Field.absoluteGaloisGroup F))
    (A : Rep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup))
    (g : Field.absoluteGaloisGroup F) (a : A.V) :
    ((galRepOfQuotient n F V).obj A).ρ g a = A.ρ (QuotientGroup.mk g) a :=
  (rfl)

/-- The open normal subgroup `V` acts trivially on every inflated representation. -/
theorem galRepOfQuotient_ρ_eq_self (V : OpenNormalSubgroup (Field.absoluteGaloisGroup F))
    (A : Rep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup))
    {g : Field.absoluteGaloisGroup F} (hg : g ∈ V) (a : A.V) :
    ((galRepOfQuotient n F V).obj A).ρ g a = a := by
  rw [galRepOfQuotient_ρ_apply, (QuotientGroup.eq_one_iff g).2 hg, map_one]
  rfl

/-- The functor leaves the underlying coefficient map unchanged. -/
@[simp]
theorem galRepOfQuotient_map_apply (V : OpenNormalSubgroup (Field.absoluteGaloisGroup F))
    {A B : Rep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup)} (f : A ⟶ B) (a : A.V) :
    ((galRepOfQuotient n F V).map f).hom a = f.hom a :=
  (rfl)

/-- The inflated coefficient object carries the discrete topology. -/
instance (V : OpenNormalSubgroup (Field.absoluteGaloisGroup F))
    (A : Rep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup)) :
    DiscreteTopology ((galRepOfQuotient n F V).obj A).V :=
  ⟨rfl⟩

/-- Inflation preserves finiteness of the coefficient module. -/
instance (V : OpenNormalSubgroup (Field.absoluteGaloisGroup F))
    (A : Rep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup)) [Finite A.V] :
    Finite ((galRepOfQuotient n F V).obj A).V :=
  inferInstanceAs (Finite A.V)

/-- The open kernel of the quotient action makes the inflated representation smooth. -/
theorem isSmoothDiscrete_galRepOfQuotient (V : OpenNormalSubgroup (Field.absoluteGaloisGroup F))
    (A : Rep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup)) :
    IsSmoothDiscrete (ZMod n) ((galRepOfQuotient n F V).obj A) := by
  rw [galRepOfQuotient_obj]
  exact (isSmoothDiscrete_discreteTopRep (ZMod n) _ A).res
    (φ := QuotientGroup.mk' V.toSubgroup) QuotientGroup.continuous_mk

/-- Register the smoothness of an inflated representation for the local cohomology formulas. -/
instance (V : OpenNormalSubgroup (Field.absoluteGaloisGroup F))
    (A : Rep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup)) :
    Fact (IsSmoothDiscrete (ZMod n) ((galRepOfQuotient n F V).obj A)) :=
  ⟨isSmoothDiscrete_galRepOfQuotient n F V A⟩

/-- **Inflation of finite-dimensional representations** of a finite Galois quotient: the
restriction of `galRepOfQuotient` along Mathlib's forgetful functor `FDRep → Rep`. Its values are
finite for `n ≠ 0`. -/
noncomputable def fdGalRepOfQuotient
    (m : ℕ) (K : Type) [Field K]
    (V : OpenNormalSubgroup (Field.absoluteGaloisGroup K)) :
    FDRep (ZMod m) (Field.absoluteGaloisGroup K ⧸ V.toSubgroup) ⥤ GalRep m K :=
  forget₂ (FDRep (ZMod m) (Field.absoluteGaloisGroup K ⧸ V.toSubgroup))
    (Rep (ZMod m) (Field.absoluteGaloisGroup K ⧸ V.toSubgroup)) ⋙ galRepOfQuotient m K V

/-- The inflation of a finite-dimensional representation is `galRepOfQuotient` of its underlying
representation. -/
theorem fdGalRepOfQuotient_obj (m : ℕ) (K : Type) [Field K]
    (V : OpenNormalSubgroup (Field.absoluteGaloisGroup K))
    (A : FDRep (ZMod m) (Field.absoluteGaloisGroup K ⧸ V.toSubgroup)) :
    (fdGalRepOfQuotient m K V).obj A =
      (galRepOfQuotient m K V).obj
        ((forget₂ (FDRep (ZMod m) (Field.absoluteGaloisGroup K ⧸ V.toSubgroup))
          (Rep (ZMod m) (Field.absoluteGaloisGroup K ⧸ V.toSubgroup))).obj A) :=
  (rfl)

/-- The inflation of `FDRep.of A.ρ` is `galRepOfQuotient` of `A`. -/
theorem fdGalRepOfQuotient_obj_of (m : ℕ) (K : Type) [Field K]
    (V : OpenNormalSubgroup (Field.absoluteGaloisGroup K))
    (A : Rep (ZMod m) (Field.absoluteGaloisGroup K ⧸ V.toSubgroup))
    [Module.Finite (ZMod m) A.V] :
    (fdGalRepOfQuotient m K V).obj (FDRep.of A.ρ) = (galRepOfQuotient m K V).obj A :=
  (rfl)

/-- The inflated action is the quotient action evaluated on the class of the automorphism. -/
@[simp]
theorem fdGalRepOfQuotient_ρ_apply (m : ℕ) (K : Type) [Field K]
    (V : OpenNormalSubgroup (Field.absoluteGaloisGroup K))
    (A : FDRep (ZMod m) (Field.absoluteGaloisGroup K ⧸ V.toSubgroup))
    (g : Field.absoluteGaloisGroup K) (a : (fdGalRepOfQuotient m K V).obj A) :
    cast (congrArg (fun X : GalRep m K ↦ X.V) (fdGalRepOfQuotient_obj m K V A))
        (((fdGalRepOfQuotient m K V).obj A).ρ g a) =
      A.ρ (QuotientGroup.mk g)
        (cast (congrArg (fun X : GalRep m K ↦ X.V) (fdGalRepOfQuotient_obj m K V A)) a) := by
  unfold fdGalRepOfQuotient
  rfl

/-- The inflation leaves the underlying coefficient map unchanged. -/
@[simp]
theorem fdGalRepOfQuotient_map_apply (m : ℕ) (K : Type) [Field K]
    (V : OpenNormalSubgroup (Field.absoluteGaloisGroup K))
    {A B : FDRep (ZMod m) (Field.absoluteGaloisGroup K ⧸ V.toSubgroup)} (f : A ⟶ B)
    (a : (fdGalRepOfQuotient m K V).obj A) :
    cast (congrArg (fun X : GalRep m K ↦ X.V) (fdGalRepOfQuotient_obj m K V B))
        (((fdGalRepOfQuotient m K V).map f).hom a) =
      f.hom.hom
        (cast (congrArg (fun X : GalRep m K ↦ X.V) (fdGalRepOfQuotient_obj m K V A)) a) := by
  unfold fdGalRepOfQuotient
  rfl

/-- The inflated coefficient object carries the discrete topology. -/
instance (m : ℕ) (K : Type) [Field K]
    (V : OpenNormalSubgroup (Field.absoluteGaloisGroup K))
    (A : FDRep (ZMod m) (Field.absoluteGaloisGroup K ⧸ V.toSubgroup)) :
    DiscreteTopology ((fdGalRepOfQuotient m K V).obj A).V :=
  inferInstanceAs (DiscreteTopology ((galRepOfQuotient m K V).obj _).V)

/-- The inflation of a finite-dimensional representation is smooth. -/
instance (m : ℕ) (K : Type) [Field K]
    (V : OpenNormalSubgroup (Field.absoluteGaloisGroup K))
    (A : FDRep (ZMod m) (Field.absoluteGaloisGroup K ⧸ V.toSubgroup)) :
    Fact (IsSmoothDiscrete (ZMod m) ((fdGalRepOfQuotient m K V).obj A)) :=
  inferInstanceAs (Fact (IsSmoothDiscrete (ZMod m) ((galRepOfQuotient m K V).obj _)))

/-- For `n ≠ 0`, the inflation of a finite-dimensional representation has finite coefficients. -/
instance (m : ℕ) [NeZero m] (K : Type) [Field K]
    (V : OpenNormalSubgroup (Field.absoluteGaloisGroup K))
    (A : FDRep (ZMod m) (Field.absoluteGaloisGroup K ⧸ V.toSubgroup)) :
    Finite ((fdGalRepOfQuotient m K V).obj A).V :=
  Module.finite_of_finite (ZMod m) (M := A)

/-- The open normal subgroup acts trivially on an inflated finite-dimensional representation. -/
theorem fdGalRepOfQuotient_ρ_eq_self (m : ℕ) (K : Type) [Field K]
    (V : OpenNormalSubgroup (Field.absoluteGaloisGroup K))
    (A : FDRep (ZMod m) (Field.absoluteGaloisGroup K ⧸ V.toSubgroup))
    {g : Field.absoluteGaloisGroup K} (hg : g ∈ V)
    (a : (fdGalRepOfQuotient m K V).obj A) :
    ((fdGalRepOfQuotient m K V).obj A).ρ g a = a := by
  unfold fdGalRepOfQuotient
  exact galRepOfQuotient_ρ_eq_self m K V _ hg a

/-- Inflation preserves and reflects injectivity, exactness and surjectivity of a composable pair
of morphisms of finite-dimensional representations. -/
theorem fdGalRepOfQuotient_injective_exact_surjective_iff (m : ℕ) (K : Type) [Field K]
    (V : OpenNormalSubgroup (Field.absoluteGaloisGroup K))
    {A B C : FDRep (ZMod m) (Field.absoluteGaloisGroup K ⧸ V.toSubgroup)}
    (f : A ⟶ B) (g : B ⟶ C) :
    (Function.Injective ((fdGalRepOfQuotient m K V).map f).hom ∧
        Function.Exact ((fdGalRepOfQuotient m K V).map f).hom
          ((fdGalRepOfQuotient m K V).map g).hom ∧
        Function.Surjective ((fdGalRepOfQuotient m K V).map g).hom) ↔
      Function.Injective f.hom.hom ∧ Function.Exact f.hom.hom g.hom.hom ∧
        Function.Surjective g.hom.hom := by
  unfold fdGalRepOfQuotient
  rfl

/-- A discrete Galois representation killed by `V` is isomorphic to an inflated representation
of the quotient by that particular subgroup. -/
theorem exists_galRepOfQuotient_iso_of_trivial
    (V : OpenNormalSubgroup (Field.absoluteGaloisGroup F))
    (X : GalRep n F) [DiscreteTopology X.V]
    (hV : ∀ g ∈ V, ∀ x : X.V, X.ρ g x = x) :
    ∃ A : Rep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup),
      Nonempty ((galRepOfQuotient n F V).obj A ≅ X) :=
  exists_discreteTopRep_res_iso (ZMod n) (Field.absoluteGaloisGroup F) X V.toSubgroup hV

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

/-- Every finite smooth discrete Galois representation comes from a finite module over a finite
Galois quotient. Thus finite-group representation theory applies without changing coefficients. -/
theorem exists_galRepOfQuotient_iso (X : GalRep n F) [Finite X.V]
    [hX : Fact (IsSmoothDiscrete (ZMod n) X)] :
    ∃ (V : OpenNormalSubgroup (Field.absoluteGaloisGroup F))
      (A : Rep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup)),
      Finite A.V ∧ Nonempty ((galRepOfQuotient n F V).obj A ≅ X) := by
  have := hX.out.continuousSMul
  have := hX.out.discreteTopology
  obtain ⟨V, hV⟩ := (Set.finite_univ (α := X.V)).exists_openNormalSubgroup_smul_eq_self
    (G := Field.absoluteGaloisGroup F)
  obtain ⟨A, ⟨e⟩⟩ := exists_galRepOfQuotient_iso_of_trivial n F V X fun g hg x ↦
    (TopRep.distribMulAction_smul X g x).symm.trans (hV g hg x (Set.mem_univ x))
  refine ⟨V, A, ?_, ⟨e⟩⟩
  have hfin : Finite ((galRepOfQuotient n F V).obj A).V :=
    Finite.of_equiv X.V ((forget (GalRep n F)).mapIso e).toEquiv.symm
  rwa [galRepOfQuotient_obj_V] at hfin

/-- The order of the roots of unity is the exponent when this is invertible. -/
theorem natCard_muNRep {F : Type*} [Field F] {m : ℕ} (hm : IsUnit (m : F)) :
    Nat.card (muNRep m F).V = m := by
  have : NeZero (m : F) := ⟨hm.ne_zero⟩
  have : NeZero m := NeZero.of_neZero_natCast F
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (SeparableClosure F) m
  exact (Nat.card_congr (kummerCoeffEquivMuNRep m F).symm.toEquiv).trans
    ((Nat.card_congr Additive.toMul).trans hζ.card_rootsOfUnity)

instance {m : ℕ} [NeZero m] {L : Type*} [Field L] : Finite (muNRep m L).V :=
  Finite.of_equiv _ (kummerCoeffEquivMuNRep m L).toEquiv

/-- Adjoining the prime order roots of unity preserves an index prime to their order. -/
theorem exists_openNormalSubgroup_le_muNRep_ρ_eq_self_of_coprime
    {n : ℕ} [Fact n.Prime] {F : Type*} [Field F] (hn : IsUnit (n : F))
    (V : OpenNormalSubgroup (Field.absoluteGaloisGroup F))
    (hV : V.toSubgroup.index.Coprime n) :
    ∃ W : OpenNormalSubgroup (Field.absoluteGaloisGroup F), W ≤ V ∧
      (∀ g ∈ W, ∀ x : (muNRep n F).V, (muNRep n F).ρ g x = x) ∧
      W.toSubgroup.index.Coprime n := by
  have hcard := natCard_muNRep hn
  have : IsAddCyclic (muNRep n F).V := isAddCyclic_of_prime_card hcard
  set K := openActionKernel (Field.absoluteGaloisGroup F) (muNRep n F).V
  refine ⟨V ⊓ K, inf_le_left, fun g hg x => ?_, ?_⟩
  · exact (TopRep.distribMulAction_smul _ g x).symm.trans
      (openActionKernel_smul_eq_self _ _ ⟨g, (Subgroup.mem_inf.1 hg).2⟩ x)
  · have hK := index_ker_toPermHom_dvd_totient (Field.absoluteGaloisGroup F) (muNRep n F).V
    rw [hcard, ← openActionKernel_toSubgroup, Nat.totient_prime Fact.out] at hK
    change (V.toSubgroup ⊓ K.toSubgroup).index.Coprime n
    rw [← Subgroup.relIndex_mul_index (inf_le_right : V.toSubgroup ⊓ K.toSubgroup ≤ K.toSubgroup),
      Subgroup.inf_relIndex_right]
    exact Nat.coprime_mul_iff_left.2
      ⟨Nat.Coprime.coprime_dvd_left (Subgroup.relIndex_dvd_index_of_normal _ _) hV,
        Nat.Coprime.coprime_dvd_left hK
          ((Nat.coprime_self_sub_left (Fact.out : n.Prime).one_le).2 (Nat.coprime_one_left n))⟩

/-- **`μₙ` is inflated from the quotient** by an open normal subgroup `V` acting trivially on it:
some finite-dimensional representation of `G_F ⧸ V` inflates to `μₙ`
(`exists_galRepOfQuotient_iso_of_trivial`). -/
theorem exists_fdGalRepOfQuotient_iso_muNRep {n : ℕ} {F : Type} [Field F]
    {V : OpenNormalSubgroup (Field.absoluteGaloisGroup F)} (hn : IsUnit (n : F))
    (hV : ∀ g ∈ V, ∀ x : (muNRep n F).V, (muNRep n F).ρ g x = x) :
    ∃ M : FDRep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup),
      Nonempty ((fdGalRepOfQuotient n F V).obj M ≅ muNRep n F) := by
  have : NeZero n := NeZero.of_neZero_natCast F (h := ⟨hn.ne_zero⟩)
  obtain ⟨M, ⟨e⟩⟩ := exists_galRepOfQuotient_iso_of_trivial n F V (muNRep n F) hV
  have : Finite M.V := Finite.of_equiv _ ((forget (GalRep n F)).mapIso e).toEquiv.symm
  have : Module.Finite (ZMod n) M.V := Module.Finite.of_finite
  exact ⟨FDRep.of M.ρ, ⟨eqToIso (fdGalRepOfQuotient_obj_of n F V M) ≪≫ e⟩⟩

end TauCeti.ClassFieldTheory
