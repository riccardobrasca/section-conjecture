import SectionConjecture.Standard.RealComparison
import TauCeti.Topology.Algebra.GroupAction.QuotientAddGroup

/-! Dévissage of the global Euler formula along prime torsion submodules. -/

namespace SectionConjecture.Standard

open CategoryTheory TauCeti TauCeti.ContCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G] {ι : Type} [Fintype ι] {S : Set ℕ} {c : ι → G} {d : ℕ}

local notation "H[" n "," X "]" => continuousCohomology n (ofDiscreteModule ℤ G X)
local notation "FP[" c "," X "]" => ∏ v, Nat.card {m : X // c v • m = m}

/-- The Euler formula and real restriction surjectivity in degree two extend from modules
killed by a prime to all finite modules with the given prime support. Induct on the order
of the quotient by the prime-torsion submodule, using restriction injectivity in degree
three for that submodule to compare the global and real connecting images. -/
theorem PrimeEulerData.finite_low_surjective_euler (D : PrimeEulerData S c d) :
    ∀ (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
      [DistribMulAction G M] [ContinuousSMul G M] [Finite M],
      (∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S) →
      (∀ n ≤ 2, Finite H[n,M]) ∧ Function.Surjective (cohomologyResFamily (realSubgroups c) M 2) ∧
        Nat.card H[1,M] * FP[c,M] = Nat.card H[0,M] * Nat.card H[2,M] * Nat.card M ^ d := by
  have (i : {v : ι // c v ≠ 1}) : CompactSpace (realSubgroups c i) := by
    have := finite_realSubgroups c D.sq i
    infer_instance
  suffices h : ∀ N (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
      [DistribMulAction G M] [ContinuousSMul G M] [Finite M],
      Nat.card M = N → (∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S) →
        (∀ n ≤ 2, Finite H[n,M]) ∧
          Function.Surjective (cohomologyResFamily (realSubgroups c) M 2) ∧
          Nat.card H[1,M] * FP[c,M] = Nat.card H[0,M] * Nat.card H[2,M] * Nat.card M ^ d by
    intro M _ _ _ _ _ _ hs
    exact h _ M rfl hs
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro M _ _ _ _ _ _ hN hs
  rcases subsingleton_or_nontrivial M with _ | _
  · have hm (x : M) : 2 • x = 0 := Subsingleton.elim _ _
    exact ⟨D.finite_low hs Nat.prime_two hm, D.surjective_res_two M hs Nat.prime_two hm,
      D.euler M hs Nat.prime_two hm⟩
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card_iff_nontrivial.mpr ‹_›).ne'
  let P : AddSubgroup M := (nsmulAddMonoidHom p : M →+ M).ker
  have hPmem (x : M) : x ∈ P ↔ p • x = 0 := AddMonoidHom.mem_ker
  have hPs : ∀ g : G, ∀ x ∈ P, g • x ∈ P := fun g x hx ↦ by
    rw [hPmem] at hx ⊢
    rw [smul_comm, hx, smul_zero]
  let := P.restrictDistribMulAction hPs
  let := P.quotientDistribMulAction hPs
  have : ContinuousSMul G P := P.restrictDistribMulAction_continuousSMul hPs
  have : ContinuousAdd M := ⟨continuous_of_discreteTopology⟩
  have : ContinuousSMul G (M ⧸ P) := P.quotientDistribMulAction_continuousSMul hPs
  have hcard : Nat.card M = Nat.card (M ⧸ P) * Nat.card P :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup P
  have hPc : 1 < Nat.card P := by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hpd
    have hx0 : (⟨x, (hPmem x).mpr (hx ▸ addOrderOf_nsmul_eq_zero x)⟩ : P) ≠ 0 := by
      intro h
      have : x = 0 := congrArg Subtype.val h
      rw [this, addOrderOf_zero] at hx
      exact hp.one_lt.ne hx
    exact Finite.one_lt_card_iff_nontrivial.mpr ⟨_, _, hx0⟩
  have hQlt : Nat.card (M ⧸ P) < N := by
    rw [← hN, hcard]
    exact lt_mul_of_one_lt_right Nat.card_pos hPc
  have hpP (a : P) : p • a = 0 := Subtype.ext ((hPmem _).mp a.property)
  have hsP (q : ℕ) (hq : q.Prime) (hd : q ∣ Nat.card P) : q ∈ S :=
    hs q hq (hd.trans (AddSubgroup.card_addSubgroup_dvd_card P))
  have hsQ (q : ℕ) (hq : q.Prime) (hd : q ∣ Nat.card (M ⧸ P)) : q ∈ S :=
    hs q hq (hd.trans (AddSubgroup.card_quotient_dvd_card P))
  obtain ⟨hfinQ, hresQ, hEulerQ⟩ := ih _ hQlt (M ⧸ P) rfl hsQ
  let E := DiscreteShortExact.ofAddSubgroup P hPs
  have hfinP := D.finite_low hsP hp hpP
  have hfinM (n : ℕ) (hn : n ≤ 2) : Finite H[n,M] :=
    finite_continuousCohomology_middle E n (hfinP n hn) (hfinQ n hn)
  have hinjP := D.injective_res_three P hsP hp hpP
  have hresP := D.surjective_res_two P hsP hp hpP
  exact ⟨hfinM, surjective_cohomologyResFamily_middle E (realSubgroups c) 2 hresP hresQ hinjP,
    (euler_two_iff_boundary_card E c d hfinP hfinM hfinQ (D.euler P hsP hp hpP) hEulerQ).mpr
      (boundary_card_of_real_restriction E D.sq hinjP hresQ)⟩

/-- The Euler formula for modules killed by a prime and finiteness of degree one
suffice for all finite modules with the given prime support. -/
theorem PrimeEulerData.toEulerData (D : PrimeEulerData S c d) : EulerData S c d where
  sq := D.sq
  finite_one := D.finite_one
  euler M _ _ _ _ _ _ hs := (D.finite_low_surjective_euler M hs).2.2

end SectionConjecture.Standard
