import Mathlib.NumberTheory.Padics.LocalField
import TauCeti.NumberTheory.ClassFieldTheory.FiniteCohomology
import SectionConjecture.Standard.LocalGaloisCohomology
import Mathlib.Algebra.Module.ZMod
import Mathlib.Topology.Instances.ZMod
import TauCeti.RepresentationTheory.Homological.ContCohomology.RestrictScalars

namespace SectionConjecture.Standard

open TauCeti TauCeti.ContCohomology

attribute [local instance] TopRep.distribMulAction

/-- A cohomological finiteness statement about smooth discrete `ZMod n`-representations
applies to a finite discrete integral representation killed by `n`. -/
theorem finite_continuousCohomology_of_zmod {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {n : ℕ} (M : TopRep.{0} ℤ G) [Finite M.V] [DiscreteTopology M.V]
    [ContinuousSMul G M.V] (hkill : ∀ x : M.V, n • x = 0) (i : ℕ)
    (hfinite : ∀ (A : TopRep.{0} (ZMod n) G), IsSmoothDiscrete (ZMod n) A →
      Finite A.V → Finite (continuousCohomology i A)) : Finite (continuousCohomology i M) := by
  let : Module (ZMod n) M.V := AddCommGroup.zmodModule hkill
  let : ContinuousSMul (ZMod n) M.V := ⟨continuous_of_discreteTopology⟩
  have : SMulCommClass G (ZMod n) M.V := ⟨fun g a x ↦ by
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective a
    simp only [Int.cast_smul_eq_zsmul]
    exact map_zsmul (M.ρ g) z x⟩
  let A : TopRep.{0} (ZMod n) G := ofDiscreteModule (ZMod n) G M.V
  have hA : IsSmoothDiscrete (ZMod n) A := ofDiscreteModule_isSmoothDiscrete (ZMod n) G M.V
  have : Finite (continuousCohomology i A) := hfinite A hA (by
    change Finite M.V
    infer_instance)
  let e := @ofDiscreteModuleRestrictScalarsIntEquiv (ZMod n) inferInstance inferInstance
    G inferInstance inferInstance inferInstance A hA.discreteTopology i
  have : Finite (continuousCohomology i (ofDiscreteModule ℤ G M.V)) :=
    Finite.of_equiv _ e.symm.toEquiv
  exact Finite.of_equiv _ (ofDiscreteModuleRestrictScalarsIntEquiv M i).toEquiv

/-- Apply finite cohomology for finite smooth Galois representations over `ZMod n`
to the corresponding integral Galois representation. -/
theorem finite_continuousCohomology_local_of_zmod {k : Type} [Field k] {n : ℕ}
    (M : TopRep.{0} ℤ (Field.absoluteGaloisGroup k)) (hM : IsFiniteDiscrete k M)
    (hkill : ∀ x : M.V, n • x = 0) (i : ℕ)
    (hfinite : ∀ (A : TopRep.{0} (ZMod n) (Field.absoluteGaloisGroup k)),
      IsSmoothDiscrete (ZMod n) A → Finite A.V → Finite (continuousCohomology i A)) :
    Finite (continuousCohomology i M) := by
  let : Finite M.V := hM.finite
  let : DiscreteTopology M.V := hM.discrete
  let : ContinuousSMul (Field.absoluteGaloisGroup k) M.V := ⟨hM.continuous_action⟩
  exact finite_continuousCohomology_of_zmod M hkill i hfinite

open TauCeti
open scoped Padic

/-- Finiteness of degrees zero and one for the local arithmetic group used in
§5 (`lem:approx`). The order of the finite module kills it and is nonzero in
the base field, so the result for smooth discrete Galois representations applies. -/
theorem finite_continuousCohomology_padic_of_le_one
    (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] (M : TopRep.{0} ℤ (Field.absoluteGaloisGroup k))
    (hM : IsFiniteDiscrete k M) (i : ℕ) (hi : i ≤ 1) :
    Finite (continuousCohomology i M) := by
  let : Finite M.V := hM.finite
  let := TauCeti.finiteExtensionValuativeRel ℚ_[p] k
  let := TauCeti.finiteExtensionNormedFieldTopology ℚ_[p] k
  have := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] k
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have hn : (↑(Nat.card M) : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  refine finite_continuousCohomology_local_of_zmod (n := Nat.card M) M hM
    (fun _ ↦ card_nsmul_eq_zero') i ?_
  intro A hA hfinite
  exact TauCeti.ClassFieldTheory.finite_continuousCohomology_of_le_one hn A hA hi

end SectionConjecture.Standard
