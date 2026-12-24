import SectionConjecture.Standard.EulerDimension

/-!
# The Euler formula for modules killed by a prime

The prime-exponent hypothesis supplies the low-degree cardinalities used to control
cohomology at the real places in the proof of the global Euler formula (draft §5).
-/

namespace SectionConjecture.Standard

open CategoryTheory TauCeti TauCeti.ContCohomology TauCeti.ContinuousCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type} [Fintype ι]

local notation "H[" n "," X "]" => continuousCohomology n (ofDiscreteModule ℤ G X)

/-- Low-degree inputs in the prime-exponent case of §5 (`lem:approx`). The order identity
is the integral form of the Euler formula so makes sense even before finiteness of
the second cohomology group is known. -/
structure PrimeEulerData (S : Set ℕ) (c : ι → G) (d : ℕ) : Prop where
  /-- All elements contributing to the fixed-point term have square one. -/
  sq : ∀ v, c v ^ 2 = 1
  /-- The Hermite–Minkowski input. -/
  finite_one (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] [Finite M] : Finite H[1,M]
  /-- The Euler formula for the indicated prime support. -/
  euler (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] [Finite M]
    (hs : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S)
    {p : ℕ} (hp : p.Prime) (hm : ∀ m : M, p • m = 0) :
    Nat.card H[1,M] * (∏ v, Nat.card {m : M // c v • m = m}) =
      Nat.card H[0,M] * Nat.card H[2,M] * Nat.card M ^ d

namespace PrimeEulerData

variable {S : Set ℕ} {c : ι → G} {d : ℕ} (D : PrimeEulerData S c d)
  {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M] [Finite M]

include D in
/-- Each factor on the left of the Euler formula has positive order. In particular
the natural cardinal of the second cohomology group is nonzero. -/
theorem finite_low (hs : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S)
    {p : ℕ} (hp : p.Prime) (hm : ∀ m : M, p • m = 0) (n : ℕ) (hn : n ≤ 2) :
    Finite H[n,M] := by
  have : Finite H[1,M] := D.finite_one M
  have hpos : 0 < Nat.card H[1,M] * (∏ v, Nat.card {m : M // c v • m = m}) := by
    refine Nat.mul_pos Nat.card_pos (Finset.prod_pos fun i _ ↦ ?_)
    let : Nonempty {m : M // c i • m = m} := ⟨0, smul_zero _⟩
    exact Nat.card_pos
  rw [D.euler M hs hp hm] at hpos
  interval_cases n
  · apply Nat.finite_of_card_ne_zero
    intro h
    simp [h] at hpos
  · assumption
  · apply Nat.finite_of_card_ne_zero
    intro h
    simp [h] at hpos

end PrimeEulerData

end SectionConjecture.Standard
