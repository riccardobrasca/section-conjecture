import TauCeti.GroupTheory.Index.Exact
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence

/-!
# Degree-two cohomology for groups of order two

At the real places in the global Euler formula, every degree-two class has a normalized
cocycle supported on the pair of nonidentity elements. Its value at that pair is fixed by
the involution, and the zero classes are exactly the norm values.
-/

namespace SectionConjecture.Standard

open CategoryTheory TauCeti TauCeti.ContCohomology
open scoped Classical

variable {G : Type} [Group G]

/-- The subgroup fixed by the generator of a group of order two. -/
def cyclicTwoFixed (c : G) (M : Type) [AddCommGroup M] [DistribMulAction G M] :
    AddSubgroup M where
  carrier := {x | c • x = x}
  zero_mem' := smul_zero c
  add_mem' {x y} hx hy := by
    change c • (x + y) = x + y
    rw [smul_add, show c • x = x from hx, show c • y = y from hy]
  neg_mem' {x} hx := by
    change c • (-x) = -x
    rw [smul_neg, show c • x = x from hx]

variable {M N : Type} [AddCommGroup M] [DistribMulAction G M]
  [AddCommGroup N] [DistribMulAction G N]

/-- An equivariant map induces a map between the fixed subgroups. -/
def cyclicTwoFixedMap (c : G) (f : M →+[G] N) :
    cyclicTwoFixed c M →+ cyclicTwoFixed c N where
  toFun x := ⟨f x, by
    change c • f x = f x
    rw [← map_smul, show c • (x : M) = x from x.property]⟩
  map_zero' := Subtype.ext (map_zero f)
  map_add' x y := Subtype.ext (map_add f (x : M) (y : M))

section Cohomology

variable [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G] [LocallyCompactSpace G]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M]
  (c : G) (hc : c ^ 2 = 1) (hc₁ : c ≠ 1) (hgen : ∀ g : G, g = 1 ∨ g = c)

private noncomputable def cyclicTwoCochain (t : G) (a : M) (p : G × G) : M :=
  if p.1 = t ∧ p.2 = t then a else 0

private noncomputable def cyclicTwoCocycle : cyclicTwoFixed c M →+ Z2 G M where
  toFun a := ⟨cyclicTwoCochain c (a : M), by
    refine mem_Z2_iff.2 ⟨continuous_of_discreteTopology, ?_⟩
    have hc' : c * c = 1 := by simpa only [pow_two] using hc
    have ha : c • (a : M) = a := a.property
    intro g h i
    rcases hgen g with hg | hg <;> rcases hgen h with hh | hh <;>
      rcases hgen i with hi | hi <;> simp [hg, hh, hi, cyclicTwoCochain, hc', hc₁.symm, ha]⟩
  map_zero' := by
    apply Subtype.ext
    funext p
    simp [cyclicTwoCochain]
  map_add' a b := by
    apply Subtype.ext
    funext p
    by_cases h : p.1 = c ∧ p.2 = c <;> simp [cyclicTwoCochain, h]

/-- The class of the cocycle supported on `(c,c)` with the indicated fixed value. -/
noncomputable def cyclicTwoClass :
    cyclicTwoFixed c M →+ continuousCohomology 2 (ofDiscreteModule ℤ G M) :=
  (explicitH2AddEquivContinuousCohomology G M).toAddMonoidHom.comp
    ((H2pi G M).comp (cyclicTwoCocycle c hc hc₁ hgen))

private theorem cyclicTwoClass_apply (x : cyclicTwoFixed c M) :
    cyclicTwoClass c hc hc₁ hgen x =
      explicitH2AddEquivContinuousCohomology G M
        (cyclicTwoCocycle c hc hc₁ hgen x : H2 G M) := rfl

/-- Every degree-two class for a group of order two is represented by a fixed element. -/
theorem cyclicTwoClass_surjective :
    Function.Surjective (cyclicTwoClass (M := M) c hc hc₁ hgen) := by
  intro z
  obtain ⟨y, rfl⟩ := (explicitH2AddEquivContinuousCohomology G M).surjective z
  induction y using QuotientAddGroup.induction_on with
  | H f =>
    let w := (f : G × G → M)
    let a := w (c, c) + w (1, 1)
    have hc' : c * c = 1 := by simpa only [pow_two] using hc
    have hw₁ : w (1, c) = w (1, 1) := map_one_fst_of_mem_Z2 f.property c
    have hw₂ : w (c, 1) = c • w (1, 1) := map_one_snd_of_mem_Z2 f.property c
    have ha : c • a = a := by
      have hw := (mem_Z2_iff.1 f.property).2 c c c
      change w (c * c, c) + w (c, c) = c • w (c, c) + w (c, c * c) at hw
      rw [hc', hw₁, hw₂] at hw
      simpa only [a, smul_add, add_comm (w (1, 1)) (w (c, c))] using hw.symm
    refine ⟨⟨a, ha⟩, ?_⟩
    rw [cyclicTwoClass_apply]
    refine congrArg (explicitH2AddEquivContinuousCohomology G M) ?_
    symm
    rw [H2pi_eq_iff, mem_B2_iff']
    refine ⟨fun g ↦ if g = 1 then w (1, 1) else 0, continuous_of_discreteTopology, ?_⟩
    intro g h
    change g • (if h = 1 then w (1, 1) else 0) - (if g * h = 1 then w (1, 1) else 0) +
      (if g = 1 then w (1, 1) else 0) = w (g, h) - cyclicTwoCochain c a (g, h)
    rcases hgen g with hg | hg <;> rcases hgen h with hh | hh <;>
      simp [hg, hh, cyclicTwoCochain, hc₁, hc₁.symm, hc', a, hw₁, hw₂]

/-- A fixed element represents zero in degree two exactly when it is a norm. -/
theorem cyclicTwoClass_eq_zero_iff (a : cyclicTwoFixed c M) :
    cyclicTwoClass c hc hc₁ hgen a = 0 ↔ ∃ y : M, c • y + y = (a : M) := by
  rw [cyclicTwoClass_apply, ← map_zero (explicitH2AddEquivContinuousCohomology G M),
    (explicitH2AddEquivContinuousCohomology G M).injective.eq_iff,
    H2pi_eq_zero_iff, mem_B2_iff']
  have hc' : c * c = 1 := by simpa only [pow_two] using hc
  constructor
  · rintro ⟨f, _, hf⟩
    have h₁ := hf 1 1
    change (1 : G) • f 1 - f (1 * 1) + f 1 = cyclicTwoCochain c (a : M) (1, 1) at h₁
    simp [cyclicTwoCochain, hc₁.symm] at h₁
    refine ⟨f c, ?_⟩
    have h := hf c c
    change c • f c - f (c * c) + f c = cyclicTwoCochain c (a : M) (c, c) at h
    simpa [cyclicTwoCochain, hc', h₁] using h
  · rintro ⟨y, hy⟩
    refine ⟨fun g ↦ if g = c then y else 0, continuous_of_discreteTopology, ?_⟩
    intro g h
    change g • (if h = c then y else 0) - (if g * h = c then y else 0) +
      (if g = c then y else 0) = cyclicTwoCochain c (a : M) (g, h)
    rcases hgen g with hg | hg <;> rcases hgen h with hh | hh <;>
      simp [hg, hh, cyclicTwoCochain, hc₁.symm, hc', hy]

variable [TopologicalSpace N] [DiscreteTopology N] [ContinuousSMul G N]

/-- The degree-two fixed-element presentation commutes with coefficient maps. -/
theorem cyclicTwoClass_coeffMap (f : M →+[G] N) (a : cyclicTwoFixed c M) :
    TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap f.toAddMonoidHom.toIntLinearMap fun g x ↦ map_smul f g x) 2
      (cyclicTwoClass c hc hc₁ hgen a) =
      cyclicTwoClass c hc hc₁ hgen (cyclicTwoFixedMap c f a) := by
  rw [cyclicTwoClass_apply, cyclicTwoClass_apply, explicitH2AddEquivContinuousCohomology_coeffMap,
    explicitCoeff2_mk]
  congr 2
  apply Subtype.ext
  funext p
  change f (cyclicTwoCochain c (a : M) p) = cyclicTwoCochain c (f a) p
  by_cases h : p.1 = c ∧ p.2 = c <;> simp [cyclicTwoCochain, h]

include c hc hc₁ hgen in
/-- Finite coefficients have finite degree-two cohomology for groups of order two. -/
theorem cyclicTwo_finite_continuousCohomology_two [Finite M] :
    Finite (continuousCohomology 2 (ofDiscreteModule ℤ G M)) :=
  Finite.of_surjective _ (cyclicTwoClass_surjective (M := M) c hc hc₁ hgen)

include hc hc₁ hgen in
/-- When every fixed element is a norm, degree-two cohomology vanishes. -/
theorem cyclicTwo_subsingleton_continuousCohomology_two
    (hnorm : ∀ x : M, c • x = x → ∃ z : M, c • z + z = x) :
    Subsingleton (continuousCohomology 2 (ofDiscreteModule ℤ G M)) := by
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  obtain ⟨x, rfl⟩ := cyclicTwoClass_surjective (M := M) c hc hc₁ hgen z
  exact (cyclicTwoClass_eq_zero_iff c hc hc₁ hgen x).mpr (hnorm x x.property)

end Cohomology

section Exact

variable [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G] [CompactSpace G]
  {A : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  [ContinuousSMul G B]
  {C : Type} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]

/-- The order of the image of the degree-two connecting map is the defect of exactness
on fixed points for a group of order two. -/
theorem cyclicTwo_card_delta_two_mul_fixed (E : DiscreteShortExact G A B C)
    (c : G) (hc : c ^ 2 = 1) (hc₁ : c ≠ 1) (hgen : ∀ g : G, g = 1 ∨ g = c) :
    Nat.card (E.delta 2).hom.toLinearMap.toAddMonoidHom.range *
        Nat.card {m : B // c • m = m} =
      Nat.card {m : A // c • m = m} * Nat.card {m : C // c • m = m} := by
  let _ : ContinuousSMul G C := ⟨continuous_of_discreteTopology⟩
  let i := cyclicTwoFixedMap c E.inclDistribMulActionHom
  let p := cyclicTwoFixedMap c E.projDistribMulActionHom
  let δ := (E.delta 2).hom.toLinearMap.toAddMonoidHom
  let θB := cyclicTwoClass (M := B) c hc hc₁ hgen
  let θC := cyclicTwoClass (M := C) c hc hc₁ hgen
  let f := δ.comp θC
  let q := TauCeti.ContinuousCohomology.coeffMap
    (ofDiscreteModuleMap E.proj.toIntLinearMap E.proj_equivariant) 2
  have he (x : cyclicTwoFixed c B) : q (θB x) = θC (p x) :=
    cyclicTwoClass_coeffMap c hc hc₁ hgen E.projDistribMulActionHom x
  have hi : Function.Injective i := fun x y h ↦
    Subtype.ext (E.incl_injective (congrArg Subtype.val h))
  have hip : i.range = p.ker := by
    ext x
    rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker, Subtype.ext_iff]
    change (∃ y : cyclicTwoFixed c A, i y = x) ↔ E.proj x = 0
    constructor
    · rintro ⟨y, hy⟩
      have h := congrArg Subtype.val hy
      change E.incl (y : A) = (x : B) at h
      rw [← h, E.proj_incl]
    · intro hx
      obtain ⟨y, hy⟩ := (E.exact (x : B)).mp hx
      have hyfix : c • y = y := E.incl_injective (by
        rw [E.incl_equivariant, hy]
        exact x.property)
      exact ⟨⟨y, hyfix⟩, Subtype.ext hy⟩
  have hpf : p.range = f.ker := by
    ext x
    rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
    change (∃ y : cyclicTwoFixed c B, p y = x) ↔ δ (θC x) = 0
    constructor
    · rintro ⟨y, rfl⟩
      rw [← he]
      exact (E.longExact_exact₃ 2).apply_apply_eq_zero (θB y)
    · intro hx
      obtain ⟨z, hz⟩ := (E.longExact_exact₃ 2 (θC x)).mp hx
      obtain ⟨y, rfl⟩ := cyclicTwoClass_surjective (M := B) c hc hc₁ hgen z
      change q (θB y) = θC x at hz
      rw [he] at hz
      have hzero : θC (x - p y) = 0 := by rw [map_sub, hz, sub_self]
      obtain ⟨t, ht⟩ := (cyclicTwoClass_eq_zero_iff c hc hc₁ hgen (x - p y)).mp hzero
      obtain ⟨w, hw⟩ := E.proj_surjective t
      have hwfix : c • (c • w + w) = c • w + w := by
        rw [smul_add, ← mul_smul, ← pow_two, hc, one_smul, add_comm]
      let b : cyclicTwoFixed c B := ⟨c • w + w, hwfix⟩
      have hb : p b = x - p y := by
        apply Subtype.ext
        change E.proj (c • w + w) = ((x - p y : cyclicTwoFixed c C) : C)
        rw [map_add, E.proj_equivariant, hw]
        exact ht
      exact ⟨b + y, by rw [map_add, hb, sub_add_cancel]⟩
  have hfδ : f.range = δ.range := by
    ext x
    rw [AddMonoidHom.mem_range, AddMonoidHom.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨θC y, rfl⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := cyclicTwoClass_surjective (M := C) c hc hc₁ hgen y
      exact ⟨z, rfl⟩
  have hcard : Nat.card i.range = Nat.card (cyclicTwoFixed c A) :=
    Nat.card_congr (Equiv.ofBijective i.rangeRestrict
      ⟨fun _ _ h ↦ hi (congrArg Subtype.val h), AddMonoidHom.rangeRestrict_surjective i⟩).symm
  change Nat.card δ.range * Nat.card (cyclicTwoFixed c B) =
    Nat.card (cyclicTwoFixed c A) * Nat.card (cyclicTwoFixed c C)
  calc
    Nat.card δ.range * Nat.card (cyclicTwoFixed c B) =
        Nat.card f.range * (Nat.card p.ker * Nat.card p.range) := by
      rw [hfδ, AddSubgroup.card_ker_add_card_range p]
    _ = Nat.card (cyclicTwoFixed c A) * (Nat.card f.ker * Nat.card f.range) := by
      rw [← hip, hcard, hpf]
      ac_rfl
    _ = Nat.card (cyclicTwoFixed c A) * Nat.card (cyclicTwoFixed c C) := by
      rw [AddSubgroup.card_ker_add_card_range f]

end Exact

end SectionConjecture.Standard
