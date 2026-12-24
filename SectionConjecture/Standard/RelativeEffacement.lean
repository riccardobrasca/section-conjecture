import SectionConjecture.Standard.PrimeEulerData
import SectionConjecture.Standard.FiniteEffacement
import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
import TauCeti.Topology.Algebra.GroupAction.QuotientAddGroup

/-! # Finite effacement with splittings on prescribed closed subgroups -/

namespace SectionConjecture.Standard

noncomputable section

open CategoryTheory TauCeti TauCeti.ContCohomology TauCeti.ContinuousCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : Type} [Finite ι] {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- The product of the coinductions from a finite family of open subgroups, together with a
factor at `none` to make the family nonempty. -/
abbrev RelativeCoind (U : Option ι → OpenSubgroup G) (M : Type)
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M] :=
  (j : Option ι) → DiscreteCoind G (U j).toSubgroup M

private def diagonalCoindIncl (U : Option ι → OpenSubgroup G) :
    M →+ RelativeCoind U M :=
  AddMonoidHom.pi fun j ↦ (DiscreteCoind.unit G (U j).toSubgroup M).toAddMonoidHom

omit [CompactSpace G] [Finite ι] in
private theorem diagonalCoindIncl_equivariant (U : Option ι → OpenSubgroup G)
    (g : G) (a : M) : diagonalCoindIncl U (g • a) = g • diagonalCoindIncl U a :=
  funext fun j ↦ _root_.map_smul (DiscreteCoind.unit G (U j).toSubgroup M) g a

omit [CompactSpace G] [Finite ι] in
private theorem diagonalCoindIncl_injective (U : Option ι → OpenSubgroup G) :
    Function.Injective (diagonalCoindIncl (M := M) U) :=
  fun _ _ h ↦ DiscreteCoind.unit_injective (congrFun h none)

omit [CompactSpace G] [Finite ι] in
private theorem diagonalCoindIncl_stable (U : Option ι → OpenSubgroup G) :
    ∀ (g : G) (b : RelativeCoind U M), b ∈ (diagonalCoindIncl (M := M) U).range →
      g • b ∈ (diagonalCoindIncl (M := M) U).range := by
  rintro g _ ⟨m, rfl⟩
  exact ⟨g • m, diagonalCoindIncl_equivariant U g m⟩

/-- The quotient of the finite product of coinductions by the diagonal unit. -/
abbrev RelativeCoindQuotient (U : Option ι → OpenSubgroup G) (M : Type)
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
    [ContinuousSMul G M] :=
  RelativeCoind U M ⧸ (diagonalCoindIncl (M := M) U).range

instance (U : Option ι → OpenSubgroup G) : DistribMulAction G (RelativeCoindQuotient U M) :=
  (diagonalCoindIncl (M := M) U).range.quotientDistribMulAction (diagonalCoindIncl_stable U)

instance (U : Option ι → OpenSubgroup G) : ContinuousSMul G (RelativeCoindQuotient U M) := by
  let : ContinuousAdd (RelativeCoind U M) := ⟨continuous_of_discreteTopology⟩
  exact (diagonalCoindIncl (M := M) U).range.quotientDistribMulAction_continuousSMul
    (diagonalCoindIncl_stable U)

/-- The short exact sequence of the diagonal unit of coinduction. -/
def relativeCoindShortExact (U : Option ι → OpenSubgroup G) :
    DiscreteShortExact G M (RelativeCoind U M) (RelativeCoindQuotient U M) where
  incl := diagonalCoindIncl U
  proj := QuotientAddGroup.mk' _
  incl_equivariant := diagonalCoindIncl_equivariant U
  proj_equivariant g b := ((diagonalCoindIncl (M := M) U).range.quotientDistribMulAction_smul_mk
    (diagonalCoindIncl_stable U) g b).symm
  incl_injective := diagonalCoindIncl_injective U
  proj_surjective := QuotientAddGroup.mk'_surjective _
  exact b := QuotientAddGroup.eq_zero_iff b

variable [Finite M]

/-- A finite family of coinductions from open subgroups has finite product. -/
instance (U : Option ι → OpenSubgroup G) : Finite (RelativeCoind U M) := by
  have (j : Option ι) : (U j).toSubgroup.FiniteIndex :=
    @Subgroup.finiteIndex_of_finite_quotient _ _ _ ((U j).toSubgroup.quotient_finite_of_isOpen
      (U j).isOpen)
  exact Pi.finite

omit [CompactSpace G] [Finite M] in
/-- A finite product of coinductions of a module of bounded exponent has the same exponent
bound, as does its quotient by the diagonal unit. -/
theorem relativeCoind_killed (U : Option ι → OpenSubgroup G) (p : ℕ) (h : ∀ a : M, p • a = 0) :
    (∀ b : RelativeCoind U M, p • b = 0) ∧ (∀ b : RelativeCoindQuotient U M, p • b = 0) := by
  have hb (b : RelativeCoind U M) : p • b = 0 :=
    funext fun j ↦ DiscreteCoind.nsmul_eq_zero h (b j)
  refine ⟨hb, fun c ↦ ?_⟩
  obtain ⟨b, rfl⟩ := (relativeCoindShortExact (M := M) U).proj_surjective c
  rw [← map_nsmul, hb, _root_.map_zero]

variable [TotallyDisconnectedSpace G]

omit [Finite M] in
private theorem coind_unit_effaces (U : OpenSubgroup G) (n : ℕ)
    (x : continuousCohomology n (ofDiscreteModule ℤ G M))
    (hx : (res U.toSubgroup (ofDiscreteModule ℤ G M) n).hom x = 0) :
    let j := DiscreteCoind.unit G U.toSubgroup M
    coeffMap (ofDiscreteModuleMap j.toAddMonoidHom.toIntLinearMap
      (fun g a ↦ _root_.map_smul j g a)) n x = 0 := by
  dsimp only
  apply (bijective_shapiroMap U.toSubgroup U.isClosed M n).injective
  rw [_root_.map_zero, ← ConcreteCategory.comp_apply, coeffMap_unit_comp_shapiroMap]
  exact hx

omit [Finite M] in
private theorem relativeCoind_effaces (U : Option ι → OpenSubgroup G) (n : ℕ)
    (x : continuousCohomology n (ofDiscreteModule ℤ G M))
    (hx : ∀ j, (res (U j).toSubgroup (ofDiscreteModule ℤ G M) n).hom x = 0) :
    let E := relativeCoindShortExact (M := M) U
    coeffMap (ofDiscreteModuleMap E.incl.toIntLinearMap E.incl_equivariant) n x = 0 := by
  classical
  let : Fintype (Option ι) := Fintype.ofFinite _
  let F := continuousCohomologyFunctor ℤ G n
  let A := ofDiscreteModule ℤ G M
  let B := ofDiscreteModule ℤ G (RelativeCoind U M)
  let W (j : Option ι) := DiscreteCoind G (U j).toSubgroup M
  let I (j : Option ι) : A ⟶ ofDiscreteModule ℤ G (W j) :=
    let j₀ := DiscreteCoind.unit G (U j).toSubgroup M
    ofDiscreteModuleMap j₀.toAddMonoidHom.toIntLinearMap (fun g a ↦ _root_.map_smul j₀ g a)
  let J (j : Option ι) : ofDiscreteModule ℤ G (W j) ⟶ B :=
    ofDiscreteModuleMap (LinearMap.single ℤ W j) (fun g b ↦ by
      funext i
      by_cases h : i = j
      · subst i
        simp [LinearMap.single_apply]
      · simp [LinearMap.single_apply, Pi.single_eq_of_ne h])
  let E := relativeCoindShortExact (M := M) U
  have hsum : ofDiscreteModuleMap E.incl.toIntLinearMap E.incl_equivariant =
      ∑ j : Option ι, I j ≫ J j := by
    apply TopRep.hom_ext
    apply DFunLike.ext
    intro a
    funext j
    let ev : (A ⟶ B) →+ W j :=
      { toFun := fun f ↦ f.hom a j
        map_zero' := rfl
        map_add' _ _ := rfl }
    change DiscreteCoind.unit G (U j).toSubgroup M a = ev (∑ i, I i ≫ J i)
    rw [map_sum]
    change DiscreteCoind.unit G (U j).toSubgroup M a =
      ∑ i, (LinearMap.single ℤ W i (DiscreteCoind.unit G (U i).toSubgroup M a)) j
    rw [Finset.sum_eq_single j]
    · simp [LinearMap.single_apply]
    · intro i _ hij
      simp [LinearMap.single_apply, Pi.single_eq_of_ne hij.symm]
    · simp
  change F.map (ofDiscreteModuleMap E.incl.toIntLinearMap E.incl_equivariant) x = 0
  rw [hsum, Functor.map_sum]
  have hI (j : Option ι) : F.map (I j) x = 0 := coind_unit_effaces (U j) n x (hx j)
  let ev : (F.obj A ⟶ F.obj B) →+ F.obj B :=
    { toFun := fun f ↦ f x
      map_zero' := rfl
      map_add' _ _ := rfl }
  change ev (∑ j, F.map (I j ≫ J j)) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  change F.map (I j ≫ J j) x = 0
  rw [F.map_comp]
  change F.map (J j) (F.map (I j) x) = 0
  rw [hI, _root_.map_zero]

omit [Finite M] in
/-- A class vanishing on a finite family of closed subgroups is killed by finite coinduction
from larger open subgroups. The diagonal unit splits on each of the prescribed subgroups
by evaluation at the identity in its own coinduction factor. -/
theorem exists_relativeCoindShortExact_effaces (D : ι → Subgroup G)
    (hD : ∀ i, IsClosed (D i : Set G)) (n : ℕ)
    (x : continuousCohomology (n + 1) (ofDiscreteModule ℤ G M))
    (hx : ∀ i, (res (D i) (ofDiscreteModule ℤ G M) (n + 1)).hom x = 0) :
    ∃ U : Option ι → OpenSubgroup G,
      let E := relativeCoindShortExact (M := M) U
      coeffMap (ofDiscreteModuleMap E.incl.toIntLinearMap E.incl_equivariant) (n + 1) x = 0 ∧
        ∀ i, ∃ r : RelativeCoind U M →+ M, Function.LeftInverse r E.incl ∧
          ∀ (g : G), g ∈ D i → ∀ b : RelativeCoind U M, r (g • b) = g • r b := by
  classical
  let hA := ofDiscreteModule_isSmoothDiscrete ℤ G M
  obtain ⟨V, hV⟩ := exists_openSubgroup_res_eq_zero hA x
  choose U hU hzero using fun i ↦ exists_openSubgroup_le_res_eq_zero hA (hD i) (hx i)
  let W : Option ι → OpenSubgroup G := fun j ↦ j.elim V U
  have hW (j : Option ι) :
      (res (W j).toSubgroup (ofDiscreteModule ℤ G M) (n + 1)).hom x = 0 := by
    cases j with
    | none => exact hV
    | some i => exact hzero i
  refine ⟨W, relativeCoind_effaces W (n + 1) x hW, fun i ↦ ?_⟩
  let eval : DiscreteCoind G (U i).toSubgroup M →+ M :=
    (DiscreteCoind.evalLinear (R := ℤ) G (U i).toSubgroup M).toAddMonoidHom
  refine ⟨eval.comp (Pi.evalAddMonoidHom (fun j ↦ DiscreteCoind G (W j).toSubgroup M)
    (some i)), ?_, ?_⟩
  · intro a
    change DiscreteCoind.unit G (U i).toSubgroup M a 1 = a
    rw [DiscreteCoind.unit_apply, one_smul]
  · intro g hg b
    change (g • b (some i)) 1 = g • b (some i) 1
    rw [DiscreteCoind.coe_smul, one_mul]
    have h := apply_mul_of_mem_coind (b (some i)).property ⟨g, hU i hg⟩ (1 : G)
    change b (some i) (g * 1) = g • b (some i) 1 at h
    rwa [mul_one] at h

end

end SectionConjecture.Standard

namespace SectionConjecture.Standard

open CategoryTheory TauCeti TauCeti.ContCohomology TauCeti.ContinuousCohomology

namespace PrimeEulerData

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
  {ι : Type} [Fintype ι] {S : Set ℕ} {c : ι → G} {d : ℕ}
  {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M] [Finite M]

private theorem eq_prime_of_dvd_natCard_of_nsmul_eq_zero
    {X : Type} [AddCommGroup X] [Finite X] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hk : ∀ a : X, p • a = 0) (hd : q ∣ Nat.card X) : q = p := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨a, ha⟩ := exists_prime_addOrderOf_dvd_card' q hd
  apply (Nat.prime_dvd_prime_iff_eq hq hp).mp
  rw [← ha]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hk a)

/-- The prime-exponent Euler identity makes degree-three cohomology detectable on the cyclic
subgroups of the specified involutions. A class vanishing there can be effaced by a module
in which the inclusion splits on each subgroup. These splittings make the fixed-point terms
multiplicative, which forces the map on degree three to be injective. -/
theorem eq_zero_of_res_zpowers_three (D : PrimeEulerData S c d)
    (hs : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S)
    {p : ℕ} (hp : p.Prime) (hm : ∀ m : M, p • m = 0)
    (x : continuousCohomology 3 (ofDiscreteModule ℤ G M))
    (hx : ∀ i, c i ≠ 1 → (res (Subgroup.zpowers (c i)) (ofDiscreteModule ℤ G M) 3).hom x = 0) :
    x = 0 := by
  rcases subsingleton_or_nontrivial M with _ | _
  · have : Subsingleton (ofDiscreteModule ℤ G M).V := inferInstanceAs (Subsingleton M)
    have := subsingleton_continuousCohomology_of_subsingleton (ofDiscreteModule ℤ G M) 3
    exact Subsingleton.elim _ _
  have hpS : p ∈ S := by
    obtain ⟨q, hq, hqM⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card_iff_nontrivial.mpr
      ‹Nontrivial M›).ne'
    obtain rfl := eq_prime_of_dvd_natCard_of_nsmul_eq_zero hp hq hm hqM
    exact hs q hq hqM
  have hc (i : ι) : IsClosed (Subgroup.zpowers (c i) : Set G) := by
    have : Finite (Subgroup.zpowers (c i)) :=
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, D.sq i⟩).finite_zpowers
    exact (Set.toFinite _).isClosed
  have hres (i : ι) : (res (Subgroup.zpowers (c i)) (ofDiscreteModule ℤ G M) 3).hom x = 0 := by
    by_cases h : c i = 1
    · rw [Subgroup.zpowers_eq_bot.mpr h]
      exact Subsingleton.elim _ _
    · exact hx i h
  obtain ⟨U, hzero, hre⟩ := exists_relativeCoindShortExact_effaces
    (fun i ↦ Subgroup.zpowers (c i)) hc 2 x hres
  let B := RelativeCoind U M
  let C := RelativeCoindQuotient U M
  let E := relativeCoindShortExact (M := M) U
  have : Finite C := Finite.of_surjective E.proj E.proj_surjective
  obtain ⟨hB, hC⟩ := relativeCoind_killed U p hm
  have hsB (q : ℕ) (hq : q.Prime) (hd : q ∣ Nat.card B) : q ∈ S :=
    (eq_prime_of_dvd_natCard_of_nsmul_eq_zero hp hq hB hd).symm ▸ hpS
  have hsC (q : ℕ) (hq : q.Prime) (hd : q ∣ Nat.card C) : q ∈ S :=
    (eq_prime_of_dvd_natCard_of_nsmul_eq_zero hp hq hC hd).symm ▸ hpS
  have hfixed (i : ι) : Nat.card {m : B // c i • m = m} =
      Nat.card {m : M // c i • m = m} * Nat.card {m : C // c i • m = m} := by
    obtain ⟨r, hr, hrc⟩ := hre i
    exact card_fixed_of_equivariant_retraction E (c i) r hr
      (hrc (c i) (Subgroup.mem_zpowers (c i)))
  have hinj := injective_continuousCohomology_three_of_euler E c d
    (D.finite_low hs hp hm) (D.finite_low hsB hp hB) (D.finite_low hsC hp hC)
    (D.euler M hs hp hm) (D.euler B hsB hp hB) (D.euler C hsC hp hC) hfixed
  exact hinj (hzero.trans (_root_.map_zero _).symm)

end PrimeEulerData

end SectionConjecture.Standard
