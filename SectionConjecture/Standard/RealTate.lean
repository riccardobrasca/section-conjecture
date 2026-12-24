import TauCeti.RepresentationTheory.Homological.ContCohomology.ShortExact

/-!
# Exactness at the real places

In the Euler formula for the arithmetic group of §5 (`lem:approx`), a real
place contributes the order of the subgroup fixed by complex conjugation.
Vanishing of the two Tate groups makes taking these fixed points exact.
-/

namespace SectionConjecture.Standard

open TauCeti.ContCohomology

variable {G : Type} [Group G] {ι : Type} {c : ι → G}

/-- Vanishing of Tate cohomology in degrees zero and minus one for each of the
involutions `c i`, in the form given by the cyclic resolution. -/
def TateVanishing (c : ι → G) (A : Type) [AddCommGroup A] [DistribMulAction G A] : Prop :=
  (∀ i (x : A), c i • x = x → ∃ y : A, c i • y + y = x) ∧
  (∀ i (x : A), c i • x + x = 0 → ∃ y : A, c i • y - y = x)

variable {A : Type} [AddCommGroup A] [DistribMulAction G A]

/-- Every involution has vanishing Tate cohomology on a finite group of odd order. -/
theorem tateVanishing_of_odd (c : ι → G) [Finite A] (hA : Odd (Nat.card A)) :
    TateVanishing c A := by
  obtain ⟨b, hb⟩ := hA
  have hh (x : A) : b • x + b • x + x = 0 := by
    rw [← add_smul, ← two_mul, ← succ_nsmul, ← hb]
    exact card_nsmul_eq_zero'
  constructor
  · intro i x hx
    refine ⟨-(b • x), ?_⟩
    rw [smul_neg, smul_comm (c i) b, hx, ← neg_add, neg_eq_iff_add_eq_zero]
    exact hh x
  · intro i x hx
    refine ⟨b • x, ?_⟩
    rw [smul_comm (c i) b, eq_neg_of_add_eq_zero_left hx, smul_neg, sub_eq_add_neg, ← neg_add,
      neg_eq_iff_add_eq_zero]
    exact hh x

variable [TopologicalSpace A] [DiscreteTopology A]
  {B : Type} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  {C : Type} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (E : DiscreteShortExact G A B C)

private theorem lift_fixed_of_tateVanishing (hc : ∀ i, c i ^ 2 = 1)
    (hA : TateVanishing c A) (i : ι) (x : C) (hx : c i • x = x) :
    ∃ y : B, c i • y = y ∧ E.proj y = x := by
  obtain ⟨y, rfl⟩ := E.proj_surjective x
  obtain ⟨a, ha⟩ := (E.exact (c i • y - y)).mp (by
    rw [map_sub, E.proj_equivariant, hx, sub_self])
  obtain ⟨b, hb⟩ := hA.2 i a (by
    apply E.incl_injective
    rw [map_add, E.incl_equivariant, ha, smul_sub, ← mul_smul, ← pow_two, hc, one_smul,
      map_zero]
    abel)
  refine ⟨y - E.incl b, ?_, ?_⟩
  · rw [← hb, map_sub, E.incl_equivariant] at ha
    rw [smul_sub]
    rw [sub_eq_iff_eq_add] at ha
    rw [ha]
    abel
  · rw [map_sub, (E.exact _).mpr ⟨b, rfl⟩, sub_zero]

/-- Fixed-point orders multiply if the projection maps fixed points onto fixed points. -/
theorem card_fixed_of_lift_fixed (E : DiscreteShortExact G A B C) (c : G)
    (hLift : ∀ x : C, c • x = x → ∃ y : B, c • y = y ∧ E.proj y = x) :
    Nat.card {x : B // c • x = x} =
      Nat.card {x : A // c • x = x} * Nat.card {x : C // c • x = x} := by
  let F (z : {x : B // c • x = x}) : {x : C // c • x = x} :=
    ⟨E.proj z, by rw [← E.proj_equivariant, z.property]⟩
  choose s hs hproj using fun z : {x : C // c • x = x} ↦ hLift z z.property
  let e (z : {x : A // c • x = x} × {x : C // c • x = x}) : {x : B // c • x = x} :=
    ⟨E.incl z.1 + s z.2, by rw [smul_add, ← E.incl_equivariant, z.1.property, hs]⟩
  have h (z : {x : A // c • x = x} × {x : C // c • x = x}) : F (e z) = z.2 := by
    apply Subtype.ext
    change E.proj (E.incl z.1 + s z.2) = z.2.val
    rw [map_add, (E.exact _).mpr ⟨_, rfl⟩, zero_add, hproj]
  rw [← Nat.card_prod, eq_comm]
  apply Nat.card_congr
  refine Equiv.ofBijective e ⟨fun z w he ↦ ?_, fun y ↦ ?_⟩
  · have h₂ : z.2 = w.2 := by rw [← h z, he, h]
    refine Prod.ext (Subtype.ext (E.incl_injective ?_)) h₂
    have := congrArg Subtype.val he
    change E.incl z.1 + s z.2 = E.incl w.1 + s w.2 at this
    rw [h₂] at this
    exact add_right_cancel this
  · obtain ⟨a, ha⟩ := (E.exact (y - s (F y))).mp (by
      rw [map_sub, hproj]
      exact sub_self _)
    have hfix : c • a = a := E.incl_injective (by
      rw [E.incl_equivariant, ha, smul_sub, y.property, hs])
    refine ⟨(⟨a, hfix⟩, F y), Subtype.ext ?_⟩
    change E.incl a + s (F y) = y
    rw [ha, sub_add_cancel]

/-- A retraction commuting with the action of an element makes fixed-point orders
multiplicative along the short exact sequence. -/
theorem card_fixed_of_equivariant_retraction (E : DiscreteShortExact G A B C) (c : G)
    (r : B →+ A) (hr : Function.LeftInverse r E.incl) (hre : ∀ y, r (c • y) = c • r y) :
    Nat.card {x : B // c • x = x} =
      Nat.card {x : A // c • x = x} * Nat.card {x : C // c • x = x} := by
  apply card_fixed_of_lift_fixed E c
  intro x hx
  obtain ⟨y, rfl⟩ := E.proj_surjective x
  obtain ⟨a, ha⟩ := (E.exact (c • y - y)).mp (by
    rw [map_sub, E.proj_equivariant, hx, sub_self])
  have ha' : a = c • r y - r y := (hr a).symm.trans (by
    simpa only [map_sub, hre] using congrArg r ha)
  refine ⟨y - E.incl (r y), ?_, ?_⟩
  · rw [smul_sub, ← E.incl_equivariant, sub_eq_sub_iff_sub_eq_sub, ← map_sub, ← ha', ha]
  · rw [map_sub, (E.exact _).mpr ⟨_, rfl⟩, sub_zero]

include E

/-- In a short exact sequence, vanishing on the first two modules implies
vanishing on their quotient. -/
theorem TateVanishing.quotient (hc : ∀ i, c i ^ 2 = 1) (hA : TateVanishing c A)
    (hB : TateVanishing c B) : TateVanishing c C := by
  constructor
  · intro i x hx
    obtain ⟨y, hy, rfl⟩ := lift_fixed_of_tateVanishing E hc hA i x hx
    obtain ⟨z, rfl⟩ := hB.1 i y hy
    exact ⟨E.proj z, by rw [map_add, E.proj_equivariant]⟩
  · intro i x hx
    obtain ⟨y, rfl⟩ := E.proj_surjective x
    obtain ⟨a, ha⟩ := (E.exact (c i • y + y)).mp (by
      rw [map_add, E.proj_equivariant, hx])
    obtain ⟨b, hb⟩ := hA.1 i a (by
      apply E.incl_injective
      rw [E.incl_equivariant, ha, smul_add, ← mul_smul, ← pow_two, hc, one_smul, add_comm])
    obtain ⟨z, hz⟩ := hB.2 i (y - E.incl b) (by
      rw [← hb, map_add, E.incl_equivariant] at ha
      rw [smul_sub, sub_add_sub_comm, ← ha, sub_self])
    refine ⟨E.proj z, ?_⟩
    rw [← E.proj_equivariant, ← map_sub, hz, map_sub, (E.exact _).mpr ⟨b, rfl⟩, sub_zero]

/-- With vanishing Tate cohomology on the kernel, fixed-point orders multiply. -/
theorem card_fixed_of_tateVanishing (hc : ∀ i, c i ^ 2 = 1) (hA : TateVanishing c A)
    (i : ι) :
    Nat.card {x : B // c i • x = x} =
      Nat.card {x : A // c i • x = x} * Nat.card {x : C // c i • x = x} := by
  exact card_fixed_of_lift_fixed E (c i) (lift_fixed_of_tateVanishing E hc hA i)

end SectionConjecture.Standard
