/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic

/-! # Continuous cohomology under topological group isomorphisms

Ported from `TauCeti/RepresentationTheory/Homological/ContCohomology/Additive.lean`
at commit `60d20a3f9e61779462285003ca03dae654693043`.
-/

noncomputable section

open CategoryTheory

namespace TauCeti.ContinuousCohomology

/-! Source: `TauCeti/RepresentationTheory/Homological/ContCohomology/Additive.lean`. -/

open _root_.ContinuousCohomology

universe u v w

variable (R : Type u) [Ring R] [TopologicalSpace R]
  (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable {R G} in
/-- Along `e : H ≃ₜ* G` and an equivariant `f : M ≃ₗ[R] N`, the map along `e⁻¹` and `f⁻¹`
followed by the map along `e` and `f` is the identity of `Hⁿ(H, N)`: the composite coefficient
morphism is the identity of `N`, along `e⁻¹ ∘ e = id`. The hypothesis `hf'` is determined by `hf`;
it is taken as an argument so that the statement is symmetric in the two directions. -/
private theorem map_ofDiscreteModulePair_symm_comp_map_ofDiscreteModulePair
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (e : H ≃ₜ* G)
    {M N : Type (max v w)} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul R M]
    [AddCommGroup N] [Module R N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction H N] [SMulCommClass H R N] [ContinuousSMul R N]
    (f : M ≃ₗ[R] N) (hf : ∀ (h : H) (m : M), f (e h • m) = h • f m)
    (hf' : ∀ (g : G) (n : N), f.symm (e.symm g • n) = g • f.symm n) (n : ℕ) :
    map (e.symm : G →ₜ* H)
        (ofDiscreteModulePair ((e.symm : G →ₜ* H) : G →* H)
          f.symm.toLinearMap hf') n ≫
      map (e : H →ₜ* G)
        (ofDiscreteModulePair ((e : H →ₜ* G) : H →* G)
          f.toLinearMap hf) n = 𝟙 _ := by
  let φ : H →ₜ* G := (e : H →ₜ* G)
  let ψ : G →ₜ* H := (e.symm : G →ₜ* H)
  have hψφ : ψ.comp φ = ContinuousMonoidHom.id H := by
    ext h
    exact e.symm_apply_apply h
  have hid : ∀ (h : H) (m : N), (LinearMap.id : N →ₗ[R] N) ((ψ.comp φ : H →* H) h • m) =
      h • (LinearMap.id : N →ₗ[R] N) m := fun h m => by
    rw [hψφ]
    rfl
  -- the composite coefficient morphism is the identity of `N`, along `e⁻¹ ∘ e = id`
  have hcomp : (TopRep.resFunctor (φ : H →* G)).map
      (ofDiscreteModulePair (ψ : G →* H) f.symm.toLinearMap hf') ≫
        ofDiscreteModulePair (φ : H →* G) f.toLinearMap hf =
      ofDiscreteModulePair ((ψ.comp φ : H →ₜ* H) : H →* H) LinearMap.id hid := by
    refine TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext fun (m : N) ↦ ?_))
    change f (f.symm m) = m
    exact f.apply_symm_apply m
  rw [← _root_.ContinuousCohomology.map_comp ψ φ
    (ofDiscreteModulePair (ψ : G →* H) f.symm.toLinearMap hf')
    (ofDiscreteModulePair (φ : H →* G) f.toLinearMap hf) n,
    ← _root_.ContinuousCohomology.map_id (ofDiscreteModule R H N) n]
  refine map_congr hψφ ((heq_of_eq hcomp).trans ?_) n
  exact ofDiscreteModulePair_heq_of_hom_apply (G := H) (M := N) (N := N)
    (congrArg ContinuousMonoidHom.toMonoidHom hψφ) LinearMap.id hid
    (𝟙 (ofDiscreteModule R H N) : TopRep.res ((ContinuousMonoidHom.id H : H →ₜ* H) : H →* H)
      (ofDiscreteModule R H N) ⟶ ofDiscreteModule R H N) fun _ => rfl

variable {R G} in
/-- **Continuous cohomology is invariant under a topological group isomorphism**: for
`e : H ≃ₜ* G` and an `R`-linear isomorphism `f : M ≃ₗ[R] N` with `f (e h • m) = h • f m`, the map
`Hⁿ(G, M) → Hⁿ(H, N)` along `e` and `f` is bijective. -/
theorem map_ofDiscreteModulePair_bijective_of_continuousMulEquiv
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (e : H ≃ₜ* G)
    {M N : Type (max v w)} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul R M]
    [AddCommGroup N] [Module R N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction H N] [SMulCommClass H R N] [ContinuousSMul R N]
    (f : M ≃ₗ[R] N) (hf : ∀ (h : H) (m : M), f (e h • m) = h • f m) (n : ℕ) :
    Function.Bijective (map (e : H →ₜ* G)
      (ofDiscreteModulePair ((e : H →ₜ* G) : H →* G)
        f.toLinearMap hf) n) := by
  have hf' : ∀ (g : G) (n : N), f.symm (e.symm g • n) = g • f.symm n := fun g n =>
    f.injective <| by simpa using (hf (e.symm g) (f.symm n)).symm
  -- the two maps are mutually inverse, by the same computation at `e` and at `e⁻¹`
  have hBA := map_ofDiscreteModulePair_symm_comp_map_ofDiscreteModulePair e f hf hf' n
  have hAB := map_ofDiscreteModulePair_symm_comp_map_ofDiscreteModulePair e.symm f.symm hf' hf n
  have : IsIso (map (e : H →ₜ* G)
      (ofDiscreteModulePair ((e : H →ₜ* G) : H →* G)
        f.toLinearMap hf) n) := ⟨_, hAB, hBA⟩
  exact ConcreteCategory.bijective_of_isIso _

variable {R G} in
/-- Continuous cohomology vanishes on a discrete module carried along a topological group
isomorphism from one on which it vanishes: for `e : H ≃ₜ* G` and an `R`-linear isomorphism
`f : M ≃ₗ[R] N` with `f (e h • m) = h • f m`, the map along `e` and `f` is bijective
(`map_ofDiscreteModulePair_bijective_of_continuousMulEquiv`). -/
theorem subsingleton_continuousCohomology_ofDiscreteModule_of_continuousMulEquiv
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (e : H ≃ₜ* G)
    {M N : Type (max v w)} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul R M]
    [AddCommGroup N] [Module R N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction H N] [SMulCommClass H R N] [ContinuousSMul R N]
    (f : M ≃ₗ[R] N) (hf : ∀ (h : H) (m : M), f (e h • m) = h • f m) (n : ℕ)
    [Subsingleton (continuousCohomology n (ofDiscreteModule R G M))] :
    Subsingleton (continuousCohomology n (ofDiscreteModule R H N)) :=
  (Equiv.ofBijective _ (map_ofDiscreteModulePair_bijective_of_continuousMulEquiv e f hf n)).symm
    |>.subsingleton

end TauCeti.ContinuousCohomology

/-! The following theorem is from
`TauCeti/RepresentationTheory/Homological/ContCohomology/CohomologicalDimension/ContinuousMulEquiv.lean`
at the same revision. -/

namespace TauCeti

open CategoryTheory _root_.TauCeti.ContinuousCohomology

universe u v

variable {p : ℕ} {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- **The vanishing predicate transfers along a topological group isomorphism**: for
`e : G ≃ₜ* H`, `CohomologicalDimensionLE p H n` implies `CohomologicalDimensionLE p G n`. -/
theorem CohomologicalDimensionLE.of_continuousMulEquiv (e : G ≃ₜ* H) {n : ℕ}
    (h : CohomologicalDimensionLE.{v} p H n) : CohomologicalDimensionLE.{v} p G n := by
  rw [cohomologicalDimensionLE_iff] at h ⊢
  intro M _ _ _ _ _ hM i hi
  let : DistribMulAction H M := DistribMulAction.compHom M (e.symm : H →* G)
  have : ContinuousSMul H M := ⟨(continuous_smul (M := G) (X := M)).comp
    ((e.symm.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have := h M hM i hi
  refine subsingleton_continuousCohomology_ofDiscreteModule_of_continuousMulEquiv e
    (LinearEquiv.refl ℤ M) (fun g m => ?_) i
  simp [MulAction.compHom_smul_def]

end TauCeti
