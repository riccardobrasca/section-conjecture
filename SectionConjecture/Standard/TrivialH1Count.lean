import SectionConjecture.Standard.PrimePowerTransitions
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Instances.ZMod

/-!
# First cohomology with trivial cyclic coefficients

For the geometric trace in §5 of `splitglobal.tex`, the order of the first
continuous cohomology group is the index of the subgroup of powers in the
topological abelianization.
-/

noncomputable section
namespace SectionConjecture.Standard
open ContRepresentation TauCeti TauCeti.ContCohomology

-- The same trivial action as in the coefficient transitions.
attribute [local instance] instDistribMulActionZMod_sectionConjecture
  instContinuousSMulZMod_sectionConjecture

private theorem multiplicative_zmod_pow (N : ℕ) (a : Multiplicative (ZMod N)) : a ^ N = 1 :=
  Multiplicative.toAdd.injective
    (by rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul])

/-- A finite abelian group killed by `N` has as many characters to `ℤ/N` as elements. -/
theorem card_monoidHom_zmod {Q : Type*} [CommGroup Q] [Finite Q] {N : ℕ} [NeZero N]
    (hQ : ∀ q : Q, q ^ N = 1) : Nat.card (Q →* Multiplicative (ZMod N)) = Nat.card Q := by
  have hN : HasEnoughRootsOfUnity (Multiplicative (ZMod N)) N :=
    { prim := ⟨Multiplicative.ofAdd 1, by
        rw [IsPrimitiveRoot.iff_orderOf, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]⟩
      cyc := by
        have : IsCyclic (Multiplicative (ZMod N))ˣ :=
          isCyclic_of_surjective (toUnits (G := Multiplicative (ZMod N))) toUnits.surjective
        infer_instance }
  have : HasEnoughRootsOfUnity (Multiplicative (ZMod N)) (Monoid.exponent Q) :=
    HasEnoughRootsOfUnity.of_dvd _ (Monoid.exponent_dvd_of_forall_pow_eq_one hQ)
  rw [← CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Q (Multiplicative (ZMod N))]
  exact Nat.card_congr (toUnits (G := Multiplicative (ZMod N))).monoidHomCongrRightEquiv

/-- `H¹(G, ℤ/N)` has order `[T : T^N]` for `T = G^{ab}`, if that index is finite. -/
theorem card_H1_trivial_zmod {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (N : ℕ) [NeZero N]
    (hN : (powMonoidHom N : TopologicalAbelianization G →* _).range.index ≠ 0) :
    Nat.card (continuousCohomology 1 (trivialRep ℤ (ZMod N) G)) =
      (powMonoidHom N : TopologicalAbelianization G →* _).range.index := by
  have : IsClosed ((commutator G).topologicalClosure : Set G) :=
    Subgroup.isClosed_topologicalClosure _
  let R : Subgroup (TopologicalAbelianization G) :=
    (powMonoidHom N : TopologicalAbelianization G →* _).range
  have hRc : IsClosed (R : Set (TopologicalAbelianization G)) := by
    change IsClosed ((powMonoidHom N : TopologicalAbelianization G →* _).range :
      Set (TopologicalAbelianization G))
    rw [MonoidHom.coe_range]
    exact (isCompact_range (continuous_pow N)).isClosed
  have : R.FiniteIndex := ⟨hN⟩
  have : DiscreteTopology (TopologicalAbelianization G ⧸ R) :=
    QuotientGroup.discreteTopology (Subgroup.isOpen_of_isClosed_of_finiteIndex R hRc)
  let q : G →* TopologicalAbelianization G ⧸ R :=
    (QuotientGroup.mk' R).comp (QuotientGroup.mk' _)
  have hqc : Continuous q := QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk
  have hqs : Function.Surjective q :=
    (QuotientGroup.mk'_surjective R).comp (QuotientGroup.mk'_surjective _)
  have hQ (x : TopologicalAbelianization G ⧸ R) : x ^ N = 1 := by
    obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective R x
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨t, rfl⟩
  let Φ : ((TopologicalAbelianization G ⧸ R) →* Multiplicative (ZMod N)) →
      (G →ₜ* Multiplicative (ZMod N)) := fun ψ ↦
    { toMonoidHom := ψ.comp q
      continuous_toFun := (continuous_of_discreteTopology (f := ψ)).comp hqc }
  have hΦ : Function.Bijective Φ := by
    refine ⟨fun ψ ψ' h ↦ (MonoidHom.cancel_right hqs).mp
      (congrArg ContinuousMonoidHom.toMonoidHom h), fun φ ↦ ?_⟩
    have hcl : IsClosed (φ.toMonoidHom.ker : Set G) :=
      isClosed_singleton.preimage φ.continuous_toFun
    let φ₁ : TopologicalAbelianization G →* Multiplicative (ZMod N) :=
      QuotientGroup.lift _ φ.toMonoidHom (Subgroup.topologicalClosure_minimal _
        (Abelianization.commutator_subset_ker φ.toMonoidHom) hcl)
    have h₂ : R ≤ φ₁.ker := by
      rintro _ ⟨t, rfl⟩
      change φ₁ (t ^ N) = 1
      rw [map_pow, multiplicative_zmod_pow]
    exact ⟨QuotientGroup.lift R φ₁ h₂, ContinuousMonoidHom.ext fun _ ↦ rfl⟩
  calc Nat.card (continuousCohomology 1 (trivialRep ℤ (ZMod N) G))
      = Nat.card (Additive (G →ₜ* Multiplicative (ZMod N))) :=
        Nat.card_congr ((explicitH1AddEquivContinuousCohomology G (ZMod N)).symm.trans
          (H1EquivOfSmulEqSelf fun _ _ ↦ rfl)).toEquiv
    _ = Nat.card ((TopologicalAbelianization G ⧸ R) →* Multiplicative (ZMod N)) :=
        (Nat.card_congr (Equiv.ofBijective Φ hΦ)).symm
    _ = Nat.card (TopologicalAbelianization G ⧸ R) := card_monoidHom_zmod hQ
    _ = _ := rfl


end SectionConjecture.Standard
end
