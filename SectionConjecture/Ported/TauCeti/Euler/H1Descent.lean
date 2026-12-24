/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiveTerm
import TauCeti.RepresentationTheory.Homological.ContCohomology.H1ZMod
import Mathlib.RepresentationTheory.Basic

/-! # Coprime descent in first cohomology

Ported from `TauCeti/RepresentationTheory/Homological/ContCohomology/Corestriction/CoprimeDescent.lean`
at commit `60d20a3f9e61779462285003ca03dae654693043`.
-/

noncomputable section

namespace TauCeti

private theorem nsmul_right_bijective_of_coprime' {M : Type*} [AddCommGroup M]
    {n e : ℕ} (he : ∀ x : M, e • x = 0) (hn : n.Coprime e) :
    Function.Bijective (n • · : M → M) := by
  let : Module (ZMod e) M := AddCommGroup.zmodModule he
  simpa only [Nat.cast_smul_eq_nsmul] using
    (ZMod.isUnit_iff_coprime n e).2 hn |>.smul_bijective (β := M)

end TauCeti

universe u v
namespace TauCeti.ContCohomology

/-! ### The restriction of a corestriction to a normal subgroup -/

section Cochain

variable (G : Type u) [Group G] (M : Type v) [AddCommGroup M] [DistribMulAction G M]
  (N : Subgroup G) [N.Normal] [N.FiniteIndex] (t : G ⧸ N → G)
  (ht : ∀ u : G ⧸ N, (QuotientGroup.mk (t u) : G ⧸ N) = u)

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- **The corestriction cochain on a normal subgroup is a sum of conjugates.** For `N` normal and
`γ ∈ N`, the degree-one corestriction cochain of `f : N → M` over the transversal `t` takes the
value `∑ u, t u • f ((t u)⁻¹ γ (t u))` at `γ`. -/
theorem cochainsCor1_apply_of_mem (f : N → M) {γ : G} (hγ : γ ∈ N) :
    cochainsCor1 G M N t ht f γ =
      ∑ u : G ⧸ N, t u • f ⟨(t u)⁻¹ * γ * t u, ‹N.Normal›.conj_mem' γ hγ (t u)⟩ := by
  rw [cochainsCor1_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 2
  apply Subtype.ext
  have h : (γ⁻¹ • u : G ⧸ N) = u := by
    induction u using QuotientGroup.induction_on with | H a => ?_
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.mk_mul,
      (QuotientGroup.eq_one_iff γ⁻¹).2 (N.inv_mem hγ), one_mul]
  change lWord N t u γ = (t u)⁻¹ * γ * t u
  rw [lWord_def, h]

end Cochain

section Cohomology

variable (G : Type u) [Group G] [TopologicalSpace G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

section Injectivity

variable {G M} [SeparatelyContinuousMul G]

/-- Restriction to an open subgroup of finite index is injective when multiplication by the
index is injective on ambient first cohomology. -/
theorem _root_.Subgroup.explicitRes1_injective_of_index_nsmul (U : Subgroup G) [U.FiniteIndex]
    (hU : IsOpen (U : Set G)) (hGmul : Function.Injective (U.index • · : H1 G M → H1 G M)) :
    Function.Injective (explicitRes1 G M U) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ hGmul ?_
  simp only [← explicitCor1_comp_res1 G M U hU x, hx, map_zero, nsmul_zero]

end Injectivity

variable [IsTopologicalGroup G]

section Normal

variable (N : Subgroup G) [N.Normal] [N.FiniteIndex] (hN : IsOpen (N : Set G))

/-- **`res ∘ cor = ∑_{gN} g` on `H¹(N, M)`** for an open normal subgroup `N` of finite index
(NSW (1.5.6) for a normal subgroup): restricting the corestriction of a class is the sum of its
conjugates `t u • x` (`TauCeti.ContCohomology.explicitConj1`) over any transversal `t` of
`G ⧸ N`. -/
theorem explicitRes1_explicitCor1_of_normal (t : G ⧸ N → G)
    (ht : ∀ u : G ⧸ N, (QuotientGroup.mk (t u) : G ⧸ N) = u) (x : H1 N M) :
    explicitRes1 G M N (explicitCor1 G M N hN x) = ∑ u : G ⧸ N, t u • x := by
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    rw [explicitCor1_eq_transversal G M N t ht hN, explicitCor1Transversal_mk, explicitRes1_mk]
    simp only [smul_mk]
    rw [← QuotientAddGroup.mk_sum]
    congr 1
    refine Subtype.ext (funext fun n => ?_)
    rw [AddSubgroup.val_finsetSum, Finset.sum_apply, cocyclesMap1_apply, AddMonoidHom.id_apply,
      ContinuousMonoidHom.subgroupSubtype_apply, coe_cocyclesCor1,
      cochainsCor1_apply_of_mem G M N t ht _ n.property]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [cocyclesMap1_apply, DistribSMul.toAddMonoidHom_apply,
      Subgroup.inverseConjugationHom_apply]

/-- **`res ∘ cor = [G : N]` on the conjugation invariants** of `H¹(N, M)`, for an open normal
subgroup `N` of finite index. -/
theorem explicitRes1_explicitCor1_of_mem_H1ConjInvariants {x : H1 N M}
    (hx : x ∈ H1ConjInvariants G M N) :
    explicitRes1 G M N (explicitCor1 G M N hN x) = N.index • x := by
  rw [explicitRes1_explicitCor1_of_normal G M N hN Quotient.out Quotient.out_eq]
  have hx' : ∀ u : G ⧸ N, (u.out : G) • x = x := fun u =>
    (explicitConj1_apply_eq_smul N u.out x).symm.trans
      ((mem_H1ConjInvariants_iff G M N).1 hx u.out)
  simp only [hx', Finset.sum_const, Finset.card_univ, Subgroup.index_eq_card,
    Nat.card_eq_fintype_card]

end Normal

variable {G M}

/-- Restriction to an open normal subgroup has conjugation-invariant image and is bijective
onto those invariants when multiplication by the index is bijective on ambient first cohomology
and injective on subgroup first cohomology. -/
theorem _root_.Subgroup.explicitResConj1_bijective_of_index_nsmul (N : Subgroup G) [N.Normal]
    [N.FiniteIndex]
    (hN : IsOpen (N : Set G))
    (hGmul : Function.Bijective (N.index • · : H1 G M → H1 G M))
    (hNmul : Function.Injective (N.index • · : H1 N M → H1 N M)) :
    Function.Bijective (explicitResConj1 G M N) := by
  refine ⟨fun x y h ↦ N.explicitRes1_injective_of_index_nsmul hN hGmul.injective ?_,
    fun y ↦ ?_⟩
  · simpa only [coe_explicitResConj1] using congrArg Subtype.val h
  · obtain ⟨x, hx⟩ := hGmul.surjective (explicitCor1 G M N hN y)
    refine ⟨x, Subtype.ext (hNmul ?_)⟩
    simp only [coe_explicitResConj1, ← map_nsmul, hx,
      explicitRes1_explicitCor1_of_mem_H1ConjInvariants G M N hN y.property]

/-- **Restriction onto the conjugation invariants is bijective for an index prime to the
coefficients** (NSW, proof of (7.3.1)). If `N` is an open normal subgroup of finite index and an
integer `e` prime to `[G : N]` kills `M`, then restriction `H¹(G, M) → H¹(N, M)^{G/N}` is
bijective: `cor ∘ res = [G : N]` and `res ∘ cor = [G : N]` on the invariants, and `[G : N]` is
invertible modulo `e`. -/
theorem explicitResConj1_bijective_of_coprime (N : Subgroup G) [N.Normal] [N.FiniteIndex]
    (hN : IsOpen (N : Set G)) {e : ℕ} (he : ∀ y : M, e • y = 0) (hcop : N.index.Coprime e) :
    Function.Bijective (explicitResConj1 G M N) :=
  N.explicitResConj1_bijective_of_index_nsmul hN
    (nsmul_right_bijective_of_coprime' (nsmul_H1_eq_zero (G := G) he) hcop)
    (nsmul_right_bijective_of_coprime' (nsmul_H1_eq_zero (G := N) he) hcop).injective

end Cohomology

end TauCeti.ContCohomology

namespace TauCeti

open ContCohomology

/-- First cohomology with `ℤ/n`-module coefficients inherits a `ℤ/n`-module structure. -/
instance (priority := 90) instModuleH1OfZModModule {n : ℕ} {G M : Type*}
    [Group G] [TopologicalSpace G] [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [DistribMulAction G M] [ContinuousSMul G M] [Module (ZMod n) M] :
    Module (ZMod n) (H1 G M) :=
  AddCommGroup.zmodModule (nsmul_H1_eq_zero (G := G) (ZModModule.char_nsmul_eq_zero n))

end TauCeti

namespace TauCeti

open ContCohomology

variable {n : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {N : Subgroup G} [N.Normal]
  {A : Type v} [AddCommGroup A] [Module (ZMod n) A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [DistribMulAction G A] [ContinuousSMul G A]

/-- **Coprime restriction as a linear equivalence onto the conjugation invariants.** If `N` is
open and normal of finite index prime to `n`, restriction identifies `H¹(G, A)` with the
`G/N`-invariant part of `H¹(N, A)`. -/
noncomputable def h1CoprimeDescentEquiv [N.FiniteIndex] (hopen : IsOpen (N : Set G))
    (hcop : N.index.Coprime n) :
    H1 G A ≃ₗ[ZMod n] AddSubgroup.toZModSubmodule n (H1ConjInvariants G A N) :=
  let f : H1 G A →ₗ[ZMod n]
      AddSubgroup.toZModSubmodule n (H1ConjInvariants G A N) :=
    LinearMap.codRestrict (AddSubgroup.toZModSubmodule n (H1ConjInvariants G A N))
      (AddMonoidHom.toZModLinearMap n (explicitRes1 G A N)) fun x ↦
        (AddSubgroup.mem_toZModSubmodule n).2 (explicitRes1_mem_conjInvariants G A N x)
  let hf : Function.Bijective f := by
    have hb := explicitResConj1_bijective_of_coprime N hopen
      (fun y : A ↦ ZModModule.char_nsmul_eq_zero n y) hcop
    constructor
    · intro x y hxy
      apply hb.injective
      apply Subtype.ext
      rw [coe_explicitResConj1, coe_explicitResConj1]
      simpa only [f, LinearMap.codRestrict_apply, AddMonoidHom.coe_toZModLinearMap] using
        congrArg Subtype.val hxy
    · intro y
      let z : H1ConjInvariants G A N :=
        ⟨y, (AddSubgroup.mem_toZModSubmodule n).1 y.property⟩
      obtain ⟨x, hx⟩ := hb.surjective z
      refine ⟨x, Subtype.ext ?_⟩
      have hx' := congrArg Subtype.val hx
      rw [coe_explicitResConj1] at hx'
      simpa only [f, LinearMap.codRestrict_apply, AddMonoidHom.coe_toZModLinearMap, z] using hx'
  LinearEquiv.ofBijective f hf

/-- The forward map of `h1CoprimeDescentEquiv` is restriction to the conjugation invariants. -/
@[simp]
theorem h1CoprimeDescentEquiv_apply [N.FiniteIndex] (hopen : IsOpen (N : Set G))
    (hcop : N.index.Coprime n) (x : H1 G A) :
    (h1CoprimeDescentEquiv hopen hcop x : H1 N A) =
      (explicitResConj1 G A N x : H1 N A) := by
  rw [h1CoprimeDescentEquiv]
  refine (congrArg Subtype.val (LinearEquiv.ofBijective_apply _ x)).trans ?_
  rw [LinearMap.codRestrict_apply, AddMonoidHom.coe_toZModLinearMap, coe_explicitResConj1]

/-! Source: `TauCeti/RepresentationTheory/Homological/ContCohomology/Conjugation/Semilinear.lean`. -/

private def h1ConjZMod (N : Subgroup G) [N.Normal] :
    Representation (ZMod n) G (H1 N A) where
  toFun g := AddMonoidHom.toZModLinearMap n (explicitConj1 N g)
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp

/-- The linear conjugation representation on first cohomology factors through the quotient
because the normal subgroup fixes all classes. -/
def h1ConjRepresentation : Representation (ZMod n) (G ⧸ N) (H1 N A) :=
  have : Representation.IsTrivial ((h1ConjZMod (n := n) (A := A) N).comp N.subtype) :=
    ⟨fun g ↦ LinearMap.ext (smul_eq_self_of_mem N g)⟩
  (h1ConjZMod (n := n) (A := A) N).ofQuotient N

/-- The representation sends the class of an element to its conjugation map. -/
@[simp]
theorem h1ConjRepresentation_quotient_mk_apply (g : G) (x : H1 N A) :
    h1ConjRepresentation (n := n) (N := N) (g : G ⧸ N) x = explicitConj1 N g x := by
  rw [h1ConjRepresentation, Representation.ofQuotient_coe_apply]
  rfl

end TauCeti
