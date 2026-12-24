import SectionConjecture.Standard.RealSubgroups
import SectionConjecture.Standard.CohomologyRestriction
import SectionConjecture.Standard.CyclicTwoCohomology
import SectionConjecture.Standard.RelativeEffacement
import SectionConjecture.Standard.TracePresentation

/-!
# Comparing the global boundary with the real places

For the global Euler formula (draft §5), simultaneous restriction is injective in degree
three and surjective in degree two for prime-exponent modules. This gives a direct count
of the image of the connecting map, including the contribution at the real places.
-/

namespace SectionConjecture.Standard

open CategoryTheory TauCeti TauCeti.ContCohomology TauCeti.ContinuousCohomology

local notation "H[" G "," n "," M "]" => continuousCohomology n (ofDiscreteModule ℤ G M)
local notation "FP[" c "," X "]" => ∏ v, Nat.card {m : X // c v • m = m}

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : Type} {A B C : Type}
  [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  [ContinuousSMul G B]
  [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]

private theorem boundary_card_of_subsingleton (E : DiscreteShortExact G A B C)
    (R : ι → Subgroup G) [∀ i, CompactSpace (R i)]
    (hinj : Function.Injective (cohomologyResFamily R A 3))
    (hB : ∀ i, Subsingleton H[R i,2,B]) :
    Nat.card (E.delta 2).hom.toLinearMap.toAddMonoidHom.range =
      Nat.card (cohomologyResFamily R C 2).range := by
  let δ := (E.delta 2).hom.toLinearMap.toAddMonoidHom
  let r := cohomologyResFamily R C 2
  have he : δ.ker = r.ker := by
    ext x
    change E.delta 2 x = 0 ↔ r x = 0
    rw [delta_eq_zero_iff_restrict_projection E R 2 hinj, funext_iff]
    constructor
    · intro h i
      obtain ⟨y, hy⟩ := h i
      rw [(hB i).elim y 0] at hy
      exact hy.symm.trans (_root_.map_zero _)
    · intro h i
      exact ⟨0, (_root_.map_zero _).trans (h i).symm⟩
  change Nat.card δ.range = Nat.card r.range
  rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange δ).toEquiv,
    ← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange r).toEquiv, he]

variable [Fintype ι] [T2Space G] {c : ι → G}

omit [CompactSpace G] in
private theorem boundary_card_real_places (E : DiscreteShortExact G A B C)
    (hc : ∀ i, c i ^ 2 = 1) [DecidablePred (fun v ↦ c v ≠ 1)]
    [∀ i, CompactSpace (realSubgroups c i)] :
    (∏ i, Nat.card ((E.restrict (realSubgroups c i)).delta 2).hom.toLinearMap.toAddMonoidHom.range) *
      FP[c,B] = FP[c,A] * FP[c,C] := by
  apply prod_card_fixed_of_nontrivial c E
  intro i
  have := finite_realSubgroups c hc i
  let : DiscreteTopology (realSubgroups c i) := inferInstance
  exact cyclicTwo_card_delta_two_mul_fixed (E.restrict (realSubgroups c i)) (realGenerator c i)
    (Subtype.ext (show (c i) ^ 2 = 1 from hc i)) (fun h ↦ i.property (congrArg Subtype.val h))
    (realGenerator_cases c hc i)

/-- The global boundary has the order prescribed by the real places when restriction
is injective on the degree-three target and surjective on the degree-two source. -/
theorem boundary_card_of_real_restriction (E : DiscreteShortExact G A B C)
    (hc : ∀ i, c i ^ 2 = 1)
    (hinj : Function.Injective (cohomologyResFamily (realSubgroups c) A 3))
    (hs : Function.Surjective (cohomologyResFamily (realSubgroups c) C 2)) :
    Nat.card (E.delta 2).hom.toLinearMap.toAddMonoidHom.range * FP[c,B] = FP[c,A] * FP[c,C] := by
  classical
  have : ∀ i, Finite (realSubgroups c i) := finite_realSubgroups c hc
  have : ∀ i, CompactSpace (realSubgroups c i) := fun i ↦ inferInstance
  rw [card_boundary_range_eq_prod_of_restrict E (realSubgroups c) 2 hs hinj]
  exact boundary_card_real_places E hc

private theorem surjective_real_of_trace (E : DiscreteShortExact G A B C)
    [Finite B] [Finite C] [ContinuousSMul G C]
    (hc : ∀ i, c i ^ 2 = 1)
    (hinj : Function.Injective (cohomologyResFamily (realSubgroups c) A 3))
    (ht : TateVanishing (EulerData.nontrivialPlaces c) B)
    (he : Nat.card (E.delta 2).hom.toLinearMap.toAddMonoidHom.range * FP[c,B] =
      FP[c,A] * FP[c,C]) :
    Function.Surjective (cohomologyResFamily (realSubgroups c) C 2) := by
  classical
  let R := realSubgroups c
  have : ∀ i, Finite (R i) := finite_realSubgroups c hc
  have : ∀ i, CompactSpace (R i) := fun i ↦ inferInstance
  have : ∀ i, DiscreteTopology (R i) := fun i ↦ inferInstance
  have hB (i) : Subsingleton H[R i,2,B] :=
    cyclicTwo_subsingleton_continuousCohomology_two (realGenerator c i)
      (Subtype.ext (show (c i) ^ 2 = 1 from hc i)) (fun h ↦ i.property (congrArg Subtype.val h))
      (realGenerator_cases c hc i) (ht.1 i)
  have hC (i) : Finite H[R i,2,C] :=
    cyclicTwo_finite_continuousCohomology_two (realGenerator c i)
      (Subtype.ext (show (c i) ^ 2 = 1 from hc i)) (fun h ↦ i.property (congrArg Subtype.val h))
      (realGenerator_cases c hc i)
  have hδ (i) : Nat.card ((E.restrict (R i)).delta 2).hom.toLinearMap.toAddMonoidHom.range =
      Nat.card H[R i,2,C] := by
    let δ := ((E.restrict (R i)).delta 2).hom.toLinearMap.toAddMonoidHom
    have hi : Function.Injective δ := by
      apply (injective_iff_map_eq_zero δ).mpr
      intro z hz
      obtain ⟨y, rfl⟩ := ((E.restrict (R i)).longExact_exact₃ 2 z).mp hz
      rw [(hB i).elim y 0]
      exact _root_.map_zero _
    exact Nat.card_congr (Equiv.ofBijective δ.rangeRestrict
      ⟨fun _ _ h ↦ hi (congrArg Subtype.val h), δ.rangeRestrict_surjective⟩).symm
  let r := cohomologyResFamily R C 2
  have hcard : Nat.card r.range = Nat.card (∀ i, H[R i,2,C]) := by
    rw [Nat.card_pi, ← boundary_card_of_subsingleton E R hinj hB]
    apply Nat.eq_of_mul_eq_mul_right (show 0 < FP[c,B] from
      Finset.prod_pos fun i _ ↦ by
        let : Nonempty {b : B // c i • b = b} := ⟨0, smul_zero _⟩
        exact Nat.card_pos)
    rw [he, ← boundary_card_real_places E hc]
    exact congrArg (· * FP[c,B]) (Finset.prod_congr rfl fun i _ ↦ hδ i)
  have hs := ((Nat.bijective_iff_injective_and_card r.range.subtype).mpr
    ⟨Subtype.val_injective, hcard⟩).surjective
  exact hs.comp r.rangeRestrict_surjective

namespace PrimeEulerData

variable [TotallyDisconnectedSpace G] {S : Set ℕ} {d : ℕ} (D : PrimeEulerData S c d)
  (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M] [Finite M]

include D in
omit [T2Space G] in
/-- Degree-three classes of prime-exponent modules are detected by the simultaneous
restriction map at the nonidentity involutions. -/
theorem injective_res_three (hs : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S)
    {p : ℕ} (hp : p.Prime) (hm : ∀ m : M, p • m = 0) :
    Function.Injective (cohomologyResFamily (realSubgroups c) M 3) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  exact D.eq_zero_of_res_zpowers_three hs hp hm x fun i hi ↦ congrFun hx ⟨i, hi⟩

include D in
/-- Simultaneous restriction in degree two for prime-exponent modules. For the trace
presentation, local degree two vanishes on the middle term. The Euler identities thus
force the image of restriction on the quotient to have the order of its target. -/
theorem surjective_res_two (hs : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S)
    {p : ℕ} (hp : p.Prime) (hm : ∀ m : M, p • m = 0) :
    Function.Surjective (cohomologyResFamily (realSubgroups c) M 2) := by
  obtain ⟨U, hU, hidx, hB, hsB, hsA, hpB, hpA, ht⟩ :=
    exists_traceShortExact_tateVanishing S hs (EulerData.nontrivialPlaces c)
      (fun i ↦ D.sq i) (fun _ i ↦ i.property) hm
  let E := DiscreteCoind.traceShortExact G U M hU
  have : Finite (DiscreteCoind.traceKer G U M) := inferInstance
  refine surjective_real_of_trace E D.sq (D.injective_res_three _ hsA hp hpA) ht ?_
  exact (euler_two_iff_boundary_card E c d (D.finite_low hsA hp hpA) (D.finite_low hsB hp hpB)
    (D.finite_low hs hp hm) (D.euler _ hsA hp hpA) (D.euler M hs hp hm)).mp (D.euler _ hsB hp hpB)

end PrimeEulerData

end SectionConjecture.Standard
