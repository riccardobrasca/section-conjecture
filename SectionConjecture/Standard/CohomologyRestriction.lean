import SectionConjecture.Standard.EulerSequence

/-! The restriction diagram of short exact sequences of discrete coefficients. -/

namespace SectionConjecture.Standard

open CategoryTheory TauCeti TauCeti.ContCohomology TauCeti.ContinuousCohomology

local notation "H[" G "," n "," M "]" => continuousCohomology n (ofDiscreteModule ℤ G M)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ι : Type}

/-- Simultaneous restriction in a fixed degree to a family of subgroups. -/
noncomputable def cohomologyResFamily (D : ι → Subgroup G) (M : Type)
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
    (n : ℕ) : H[G,n,M] →+ (∀ i, H[D i,n,M]) :=
  AddMonoidHom.pi fun i ↦ (res (D i) (ofDiscreteModule ℤ G M) n).hom.toLinearMap.toAddMonoidHom

/-- Each component of simultaneous restriction is ordinary restriction to the subgroup. -/
@[simp] theorem cohomologyResFamily_apply (D : ι → Subgroup G) (M : Type)
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
    (n : ℕ) (x : H[G,n,M]) (i : ι) :
    cohomologyResFamily D M n x i = (res (D i) (ofDiscreteModule ℤ G M) n).hom x := rfl

variable {A B C : Type}
  [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  [ContinuousSMul G B]
  [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]

section MiddleFiniteness

variable [LocallyCompactSpace G]

/-- Finiteness of the endpoint cohomology groups in a short exact sequence implies
finiteness in the middle, by exactness of the maps in each degree. -/
theorem finite_continuousCohomology_middle (E : DiscreteShortExact G A B C) (n : ℕ)
    (hA : Finite H[G,n,A]) (hC : Finite H[G,n,C]) : Finite H[G,n,B] := by
  let fi := (coeffMap (ofDiscreteModuleMap E.incl.toIntLinearMap E.incl_equivariant)
    n).hom.toLinearMap.toAddMonoidHom
  let fp := (coeffMap (ofDiscreteModuleMap E.proj.toIntLinearMap E.proj_equivariant)
    n).hom.toLinearMap.toAddMonoidHom
  have he : Function.Exact fi fp := E.longExact_exact₂ n
  apply (AddMonoidHom.finite_iff_finite_ker_range fp).mpr
  rw [he.addMonoidHom_ker_eq]
  exact ⟨Finite.of_surjective _ (AddMonoidHom.rangeRestrict_surjective fi), inferInstance⟩

end MiddleFiniteness

variable [CompactSpace G]

private theorem restrictFamily_delta (E : DiscreteShortExact G A B C)
    (D : ι → Subgroup G) [∀ i, CompactSpace (D i)] (n : ℕ) (z : H[G,n,C]) (i : ι) :
    cohomologyResFamily D A (n + 1) (E.delta n z) i =
      (E.restrict (D i)).delta n (cohomologyResFamily D C n z i) := by
  have h := congrArg (fun f : H[G,n,C] ⟶ H[D i,n + 1,A] ↦ f.hom z) (E.delta_res (D i) n)
  change (res (D i) (ofDiscreteModule ℤ G A) (n + 1)).hom ((E.delta n).hom z) =
    ((E.restrict (D i)).delta n).hom ((res (D i) (ofDiscreteModule ℤ G C) n).hom z) at h
  exact h

/-- If simultaneous restriction detects classes in the target of the connecting map, a class
has boundary zero precisely when each restriction lifts along the local coefficient projection. -/
theorem delta_eq_zero_iff_restrict_projection (E : DiscreteShortExact G A B C)
    (D : ι → Subgroup G) [∀ i, CompactSpace (D i)] (n : ℕ)
    (hinj : Function.Injective (cohomologyResFamily D A (n + 1))) (z : H[G,n,C]) :
    E.delta n z = 0 ↔
      ∀ i, ∃ y : H[D i,n,B], coeffMap (ofDiscreteModuleMap (E.restrict (D i)).proj.toIntLinearMap
        (E.restrict (D i)).proj_equivariant) n y = cohomologyResFamily D C n z i := by
  have hcomm := restrictFamily_delta E D n z
  constructor
  · intro hz i
    apply ((E.restrict (D i)).longExact_exact₃ n _).mp
    rw [← hcomm i, hz, _root_.map_zero, Pi.zero_apply]
  · intro hz
    apply hinj
    funext i
    rw [hcomm i, _root_.map_zero, Pi.zero_apply]
    exact ((E.restrict (D i)).longExact_exact₃ n _).mpr (hz i)

/-- Surjectivity of restriction propagates across a short exact sequence if restriction
detects the connecting classes of the coefficient kernel in the following degree. -/
theorem surjective_cohomologyResFamily_middle (E : DiscreteShortExact G A B C)
    (D : ι → Subgroup G) [∀ i, CompactSpace (D i)] (n : ℕ)
    (hA : Function.Surjective (cohomologyResFamily D A n))
    (hC : Function.Surjective (cohomologyResFamily D C n))
    (hinj : Function.Injective (cohomologyResFamily D A (n + 1))) :
    Function.Surjective (cohomologyResFamily D B n) := by
  let fi := ofDiscreteModuleMap E.incl.toIntLinearMap E.incl_equivariant
  let fp := ofDiscreteModuleMap E.proj.toIntLinearMap E.proj_equivariant
  let fi' (i : ι) := ofDiscreteModuleMap (E.restrict (D i)).incl.toIntLinearMap
    (E.restrict (D i)).incl_equivariant
  let fp' (i : ι) := ofDiscreteModuleMap (E.restrict (D i)).proj.toIntLinearMap
    (E.restrict (D i)).proj_equivariant
  have hi (x : H[G,n,A]) (i : ι) :
      cohomologyResFamily D B n (coeffMap fi n x) i =
        coeffMap (fi' i) n (cohomologyResFamily D A n x i) :=
    ConcreteCategory.congr_hom (coeffMap_comp_res (D i) fi n) x
  have hp (x : H[G,n,B]) (i : ι) :
      cohomologyResFamily D C n (coeffMap fp n x) i =
        coeffMap (fp' i) n (cohomologyResFamily D B n x i) :=
    ConcreteCategory.congr_hom (coeffMap_comp_res (D i) fp n) x
  intro y
  obtain ⟨z, hz⟩ := hC (fun i ↦ coeffMap (fp' i) n (y i))
  have hδ := (delta_eq_zero_iff_restrict_projection E D n hinj z).mpr
    (fun i ↦ ⟨y i, (congrFun hz i).symm⟩)
  obtain ⟨b, rfl⟩ := (E.longExact_exact₃ n z).mp hδ
  have hlift (i : ι) : ∃ a : H[D i,n,A], coeffMap (fi' i) n a =
      y i - cohomologyResFamily D B n b i := by
    apply ((E.restrict (D i)).longExact_exact₂ n _).mp
    change (coeffMap (fp' i) n).hom (y i - cohomologyResFamily D B n b i) = 0
    rw [map_sub, ← hp b i, congrFun hz i, sub_self]
  choose a ha using hlift
  obtain ⟨x, hx⟩ := hA a
  refine ⟨coeffMap fi n x + b, ?_⟩
  funext i
  rw [_root_.map_add, Pi.add_apply, hi x i, congrFun hx i, ha i, sub_add_cancel]

/-- Under surjectivity of restriction on the source of the connecting map and injectivity
on its target, the global boundary image has order equal to the product of the local orders. -/
theorem card_boundary_range_eq_prod_of_restrict (E : DiscreteShortExact G A B C)
    [Fintype ι] (D : ι → Subgroup G) [∀ i, CompactSpace (D i)] (n : ℕ)
    (hC : Function.Surjective (cohomologyResFamily D C n))
    (hinj : Function.Injective (cohomologyResFamily D A (n + 1))) :
    Nat.card (E.delta n).hom.toLinearMap.toAddMonoidHom.range =
      ∏ i, Nat.card ((E.restrict (D i)).delta n).hom.toLinearMap.toAddMonoidHom.range := by
  let δ := (E.delta n).hom.toLinearMap.toAddMonoidHom
  let δ' (i : ι) := ((E.restrict (D i)).delta n).hom.toLinearMap.toAddMonoidHom
  let f (z : δ.range) (i : ι) : (δ' i).range :=
    ⟨cohomologyResFamily D A (n + 1) z.val i, by
      obtain ⟨u, hu⟩ := z.property
      refine ⟨cohomologyResFamily D C n u i, ?_⟩
      change _ = cohomologyResFamily D A (n + 1) z.val i
      rw [← hu]
      exact (restrictFamily_delta E D n u i).symm⟩
  have hf : Function.Injective f := by
    intro x y heq
    apply Subtype.ext
    apply hinj
    funext i
    exact congrArg Subtype.val (congrFun heq i)
  have hs : Function.Surjective f := by
    intro y
    choose z hz using fun i ↦ (y i).property
    obtain ⟨u, hu⟩ := hC z
    refine ⟨⟨δ u, ⟨u, rfl⟩⟩, ?_⟩
    funext i
    apply Subtype.ext
    change cohomologyResFamily D A (n + 1) (E.delta n u) i = (y i).val
    rw [restrictFamily_delta E D n u i, congrFun hu i]
    exact hz i
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hf, hs⟩)).trans Nat.card_pi

end SectionConjecture.Standard
