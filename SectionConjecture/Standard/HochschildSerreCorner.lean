import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
import SectionConjecture.Foundations.RationalCornerShift
import SectionConjecture.Standard.CupOneHomotopy
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.GradedComm
import TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeCast
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete

/-!
# Graded commutativity and the corner product of the Hochschild–Serre spectral sequence

Two standard inputs for the duality on an open subgroup of `Π_v` (draft §5, splitglobal.tex
l.338–346, "the two outside graded pieces are one-dimensional and pair perfectly"):

* `Standard.cup_eq_signed_flip`: graded commutativity of the cup product in every bidegree,
  `a ⌣ b = (-1)^{mn} b ⌣ a`, through Steenrod's cup-one product (`Standard/CupOneHomotopy.lean`).
* `Standard.rat_cup_inflation_ne_zero_of_restriction_ne_zero`: for an extension
  `1 → N → G → Q → 1` with `cd_p Q ≤ 2` and `cd_p N ≤ 2`, the product of a nonzero class inflated
  from `H²(Q, -)` with a class of nonzero restriction to `N` is nonzero, when the coefficients
  identify `E₂^{2,0}` with `E₂^{2,2} = H⁴(G, -)`. It is the product
  `E₂^{2,0} × E₂^{0,2} → E₂^{2,2}` of the Hochschild–Serre spectral sequence, and is proved by the
  dimension shift of `Foundations/RationalCornerShift.lean`.
-/

namespace SectionConjecture.Standard

open CategoryTheory TauCeti

/-- **Standard result.** Graded commutativity of the cup product: for a pairing
`P : X × Y → Z` of continuous representations of a topological group `G` and classes
`a ∈ Hᵐ(G, X)`, `b ∈ Hⁿ(G, Y)`, `a ⌣_P b = (-1)^{mn} (b ⌣_{P.flip} a)`, with the right side
transported from degree `n + m` to degree `m + n`. J. Neukirch, A. Schmidt and K. Wingberg,
*Cohomology of Number Fields*, 2nd ed., Springer, 2008, Proposition 1.4.4; for continuous
cochains the two products are homotopic through Steenrod's `∪₁`-products, which are given by
continuous formulas (N. E. Steenrod, *Products of cocycles and extensions of mappings*, Ann. of
Math. 48 (1947), 290–320).

Searched Mathlib and TauCeti: TauCeti proves the bidegrees `(0, n)` and `(1, n)`
(`TauCeti.TopPairing.cup_zero_eq_flip`, `TauCeti.TopPairing.cup_one_one_eq_neg_flip`,
`TauCeti.TopPairing.cup_one_succ_eq_signed_flip`, `Cup/GradedComm.lean`), not the general case.
Proof: from `TauCeti.TopPairing.cup_zero_eq_flip` and `Standard.cup_succ_succ_eq_signed_flip`. -/
theorem cup_eq_signed_flip {R : Type} [CommRing R] [TopologicalSpace R]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X Y Z : TopRep.{0} R G} (P : TopPairing X Y Z) (m n : ℕ)
    (a : continuousCohomology m X) (b : continuousCohomology n Y) :
    P.cup m n a b =
      (ContinuousCohomology.degreeCast Z (Nat.add_comm n m)).hom
        ((-1 : R) ^ (m * n) • P.flip.cup n m b a) := by
  rcases m with _ | p
  · rw [zero_mul, pow_zero, one_smul]
    exact P.cup_zero_eq_flip n a b
  rcases n with _ | q
  · rw [mul_zero, pow_zero, one_smul, P.flip.cup_zero_eq_flip (p + 1) b a, TopPairing.flip_flip,
      ← ConcreteCategory.comp_apply, ContinuousCohomology.degreeCast_hom_comp_degreeCast_hom,
      ContinuousCohomology.degreeCast_rfl, Iso.refl_hom, ConcreteCategory.id_apply]
  exact cup_succ_succ_eq_signed_flip P p q a b

/-- **Standard result.** Let `1 → N → G → Q → 1` be an extension of profinite groups, given by a
continuous surjection `f : G → Q` and an injective continuous `j : N → G` with image `ker f`, with
`cd_p Q ≤ 2`, `cd_p N ≤ 2`, and `Hᵇ(N, M)` finite for every finite discrete `N`-module `M`. Let
`μ : B × A → C` be a pairing of continuous `ℚ_p`-representations of `G`, with `A` and `C` finite
dimensional, and `φ : B₀ → B` a map from a one-dimensional representation `B₀` of `Q`, viewed on
`G` through `f`, such that `μ(φ b, -) : A → C` is bijective for `b ≠ 0`. The groups act
continuously: the action maps `G × A → A`, `Q × B₀ → B₀` and `G × C → C` are continuous (`hAc`,
`hB₀c`, `hCc`). Suppose `H²(N, A)` is one-dimensional. If `w ∈ H²(Q, B₀)` is nonzero and
`a ∈ H²(G, A)` restricts to a nonzero class on `N`, then `infl(w) ⌣ a ≠ 0` in `H⁴(G, C)`.

In the Hochschild–Serre spectral sequence `E₂^{rs} = H^r(Q, H^s(N, -)) ⇒ H^{r+s}(G, -)` the
terms with `r ≥ 3` or `s ≥ 3` vanish, so `H⁴(G, C) = E₂^{2,2} = H²(Q, H²(N, C))`, and the edge
map `H²(G, A) → E₂^{0,2} = H²(N, A)^Q` is restriction. The spectral sequence is multiplicative,
so `infl(w) ⌣ a` is the product of `w ∈ E₂^{2,0}` and `res a ∈ E₂^{0,2}`, the image of `w` under
the map `H²(Q, B₀) → H²(Q, H²(N, C))` induced by `b ↦ μ(φ b, -)_*(res a)`. That map of
coefficients is a `Q`-equivariant isomorphism of lines, since `res a ≠ 0`, `H²(N, A)` is a line
and each `μ(φ b, -)` with `b ≠ 0` is an `N`-equivariant isomorphism `A ≅ C`. G. Hochschild and
J.-P. Serre, *Cohomology of group extensions*, Trans. Amer. Math. Soc. 74 (1953), 110–134
(the products); J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
Springer, 2008, Theorem 2.4.1 and Ch. II, §7; U. Jannsen, *Continuous étale cohomology*,
Math. Ann. 280 (1988), 207–245, §2–3 (the spectral sequence for continuous cohomology with
`ℚ_p`-coefficients, which needs the finiteness of `Hᵇ(N, M)`).

Searched Mathlib and TauCeti for the Hochschild–Serre spectral sequence with non-discrete
coefficients and its products: neither has it (see the module docstrings of
`Standard/HochschildSerreCup.lean` and `Standard/HochschildSerreCupRational.lean`).

Proof: from `Foundations.CornerShift.cup_inflation_ne_zero_of_finiteDimensional`, which shifts
dimensions twice with the coinduced modules `C(G, -)` instead of using the spectral sequence. It
uses none of `hcdQ`, `hfinN` and `hB₀c`. -/
theorem rat_cup_inflation_ne_zero_of_restriction_ne_zero
    {G Q N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [T2Space Q] [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [CompactSpace N]
    (f : G →ₜ* Q) (hf : Function.Surjective f) (j : N →ₜ* G) (hj : Function.Injective j)
    (hjf : (j : N →* G).range = (f : G →* Q).ker)
    (p : ℕ) [Fact p.Prime] (hcdQ : CohomologicalDimensionLE.{0} p Q 2)
    (hcdN : CohomologicalDimensionLE.{0} p N 2)
    (hfinN : ∀ (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
      [DistribMulAction N M] [ContinuousSMul N M] [Finite M] (b : ℕ),
      Finite (continuousCohomology b (ofDiscreteModule ℤ N M)))
    {A B C : TopRep.{0} ℚ_[p] G} [FiniteDimensional ℚ_[p] A.V] [T2Space A.V]
    [FiniteDimensional ℚ_[p] C.V] [T2Space C.V]
    (hAc : Continuous fun x : G × A.V ↦ A.ρ x.1 x.2)
    (hCc : Continuous fun x : G × C.V ↦ C.ρ x.1 x.2)
    (B₀ : TopRep.{0} ℚ_[p] Q) [T2Space B₀.V] (hB₀ : Module.finrank ℚ_[p] B₀.V = 1)
    (hB₀c : Continuous fun x : Q × B₀.V ↦ B₀.ρ x.1 x.2)
    (φ : TopRep.res (f : G →* Q) B₀ ⟶ B) (μ : TopPairing B A C)
    (hμ : ∀ b : B₀.V, b ≠ 0 → Function.Bijective (μ.bil (φ.hom b)))
    (hA : Module.finrank ℚ_[p] (continuousCohomology 2 (TopRep.res (j : N →* G) A)) = 1)
    (w : continuousCohomology 2 B₀) (hw : w ≠ 0) (a : continuousCohomology 2 A)
    (ha : (ContinuousCohomology.map j (𝟙 (TopRep.res (j : N →* G) A)) 2).hom a ≠ 0) :
    μ.cup 2 2 ((ContinuousCohomology.map f φ 2).hom w) a ≠ 0 :=
  Foundations.CornerShift.cup_inflation_ne_zero_of_finiteDimensional f hf j hj hjf p hcdN hAc hCc
    B₀ hB₀ φ μ hμ hA w hw a ha

end SectionConjecture.Standard
