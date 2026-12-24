import SectionConjecture.Standard.EulerSequence
import SectionConjecture.Standard.FiniteEffacement
import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.TraceShortExact

/-! A trace presentation of coefficients with an acyclic middle term at the real places. -/

namespace SectionConjecture.Standard

open TauCeti TauCeti.ContCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
  {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M] [Finite M]

/-- A finite module killed by `p` has a trace presentation whose kernel and middle term are
also killed by `p`, with the same prime support bound. The middle term has vanishing Tate
cohomology at the indicated involutions. -/
theorem exists_traceShortExact_tateVanishing {ι : Type} [Finite ι] (S : Set ℕ)
    (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S)
    (c : ι → G) (hc : ∀ i, c i ^ 2 = 1) (hc' : 2 ∈ S → ∀ i, c i ≠ 1)
    {p : ℕ} (hm : ∀ m : M, p • m = 0) :
    ∃ (U : Subgroup G) (_hU : IsOpen (U : Set G)) (hidx : U.FiniteIndex),
      letI : U.FiniteIndex := hidx
      Finite (DiscreteCoind G U M) ∧
        (∀ q : ℕ, q.Prime → q ∣ Nat.card (DiscreteCoind G U M) → q ∈ S) ∧
        (∀ q : ℕ, q.Prime → q ∣ Nat.card (DiscreteCoind.traceKer G U M) → q ∈ S) ∧
        (∀ b : DiscreteCoind G U M, p • b = 0) ∧
        (∀ a : DiscreteCoind.traceKer G U M, p • a = 0) ∧
        TateVanishing c (DiscreteCoind G U M) := by
  obtain ⟨U, hU, _, hB, hBS, _, hn, hd⟩ :=
    exists_coindShortExact_effaces S hS c hc hc' 0 0
  have : Finite (G ⧸ U) := U.quotient_finite_of_isOpen hU
  have hidx : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let B := DiscreteCoind G U M
  let A := DiscreteCoind.traceKer G U M
  have hpB (b : B) : p • b = 0 := by
    apply DiscreteCoind.ext
    intro g
    rw [DiscreteCoind.coe_zero, Pi.zero_apply]
    exact (DiscreteCoind.coe_smul_scalar p b g).trans (hm (b g))
  have hpA (a : A) : p • a = 0 := by
    apply Subtype.ext
    exact hpB a.val
  have hAS (q : ℕ) (hq : q.Prime) (hdq : q ∣ Nat.card A) : q ∈ S :=
    hBS q hq (hdq.trans (AddSubgroup.card_addSubgroup_dvd_card A))
  exact ⟨U, hU, hidx, hB, hBS, hAS, hpB, hpA, hn, hd⟩

end SectionConjecture.Standard
