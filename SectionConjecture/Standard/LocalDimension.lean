import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Torsion
import TauCeti.RepresentationTheory.Homological.ContCohomology.RestrictScalars
import TauCeti.RepresentationTheory.Homological.ContCohomology.Torsion

import SectionConjecture.Ported.TauCeti.LocalCohomology.Kummer
import SectionConjecture.Ported.TauCeti.LocalCohomology.Sylow

/-!
# An all-prime bound for finite continuous cohomology coefficients

The prime-primary tests for cohomological dimension give vanishing for finite
continuous discrete coefficients once the same dimension bound is known at every prime.
-/

namespace SectionConjecture.Standard

open TauCeti TauCeti.ContCohomology

attribute [local instance] TopRep.distribMulAction

/-- The continuous cohomology of a finite discrete integral representation vanishes in
any degree strictly above a common bound for the prime cohomological dimensions. -/
theorem subsingleton_continuousCohomology_of_forall_prime_cd_le {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (M : TopRep.{0} ℤ G) [Finite M.V] [DiscreteTopology M.V] [ContinuousSMul G M.V]
    {d n : ℕ} (hcd : ∀ ℓ : ℕ, ∀ [Fact ℓ.Prime], cohomologicalDimensionAt.{0} ℓ G ≤ d)
    (hn : d < n) : Subsingleton (continuousCohomology n M) := by
  apply (subsingleton_continuousCohomology_ofDiscreteModule_iff M n).mp
  let X := ofDiscreteModule ℤ G M.V
  change Subsingleton (continuousCohomology n X)
  have htorsion : IsAddTorsion (continuousCohomology n X) := by
    cases n with
    | zero => omega
    | succ j => exact TauCeti.ContinuousCohomology.isAddTorsion_continuousCohomology j
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  by_contra hx
  obtain ⟨ℓ, hℓ, m, hm⟩ :=
    Nat.exists_prime_and_dvd (mt AddMonoid.addOrderOf_eq_one_iff.mp hx)
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hprimary : AddCommGroup.primaryComponent (continuousCohomology n X) ℓ = ⊥ :=
    (cohomologicalDimensionAt_le_iff_torsion hℓ d).mp (hcd ℓ) M.V isAddTorsion_of_finite n hn
  have hymem : m • x ∈ AddCommGroup.primaryComponent (continuousCohomology n X) ℓ := by
    refine ⟨1, ?_⟩
    rw [pow_one, smul_smul, ← hm]
    exact addOrderOf_nsmul_eq_zero x
  have hyzero : m • x = 0 := AddSubgroup.mem_bot.mp (hprimary ▸ hymem)
  have hmpos : 0 < m := Nat.pos_of_ne_zero fun hmzero ↦
    (htorsion x).addOrderOf_pos.ne' (by simp [hm, hmzero])
  have hlt : m < addOrderOf x := by
    rw [hm]
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hℓ.one_lt hmpos
  exact hlt.not_ge (Nat.le_of_dvd hmpos (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hyzero))

/-- The absolute Galois group of a local field of characteristic zero has
cohomological dimension at most two at every prime, by the Sylow test and
degree-three Kummer vanishing. -/
theorem local_cohomologicalDimensionAt_le_two (K : Type) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (ℓ : ℕ) [Fact ℓ.Prime] :
    cohomologicalDimensionAt.{0} ℓ (Field.absoluteGaloisGroup K) ≤ (2 : ℕ) := by
  have hℓ : IsUnit (ℓ : K) := (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero).isUnit
  apply (cohomologicalDimensionAt_le_iff ℓ _ 2).mpr
  apply CohomologicalDimensionLE.of_continuousMulEquiv (absoluteGaloisGroupRestrictEquiv K)
  apply (cohomologicalDimensionAt_le_iff ℓ _ 2).mp
  exact TauCeti.ClassFieldTheory.cohomologicalDimensionAt_absoluteGaloisGroup_le_two_of_h3_kummerCoeff
    hℓ (TauCeti.ClassFieldTheory.subsingleton_h3_kummerCoeff_of_isClosed hℓ)

end SectionConjecture.Standard
