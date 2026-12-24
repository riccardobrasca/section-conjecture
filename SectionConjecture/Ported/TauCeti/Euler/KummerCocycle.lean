/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import TauCeti.FieldTheory.GaloisCohomology.Kummer
import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation

/-! # Equivariant Kummer cocycles on fixing subgroups

Ported from TauCeti at commit `60d20a3f9e61779462285003ca03dae654693043`.
The source paths are given before each group of declarations.
-/

noncomputable section

namespace TauCeti.ContCohomology

/-! Source: `TauCeti/RepresentationTheory/Homological/ContCohomology/Conjugation/Basic.lean`. -/

variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction G M]
  [ContinuousSMul G M]

/-- **Coefficient maps intertwine conjugation up to a twist.** If a continuous `N`-equivariant
coefficient map `f : M → M'` satisfies `f (g • m) = k • g • f m`, then the map it induces on
`H¹(N, -)` satisfies the same relation with the conjugation action of `g`. For `k = 1` this says
that a `G`-equivariant coefficient map induces a `G`-equivariant map on `H¹(N, -)`. -/
theorem explicitCoeff1_smul_of_map_smul {M' : Type*} [AddCommGroup M'] [TopologicalSpace M']
    [IsTopologicalAddGroup M'] [DistribMulAction G M'] [ContinuousSMul G M']
    (N : Subgroup G) [N.Normal] (f : M →+[N] M') (hf : Continuous f) (g : G) (k : ℕ)
    (hg : ∀ m : M, f (g • m) = k • g • f m) (x : H1 N M) :
    explicitCoeff1 N M f hf (g • x) = k • g • explicitCoeff1 N M f hf x := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [smul_mk, explicitCoeff1_mk, explicitCoeff1_mk, smul_mk, ← QuotientAddGroup.mk_nsmul]
    congr 1
    ext h
    -- The coefficient leg of `explicitCoeff1_mk` is stated through `f.toMulActionHom`, so the
    -- pointwise formulas are applied as terms rather than by rewriting under that proof.
    rw [AddSubgroup.coe_nsmul, Pi.smul_apply]
    refine (cocyclesMap1_apply _ _ _ _ _ _ _ _ _ h).trans ?_
    refine Eq.trans ?_ (congrArg (k • ·) (cocyclesMap1_apply _ _ _ _ _ _ _ _ _ h)).symm
    refine Eq.trans ?_ (congrArg (fun m => k • DistribSMul.toAddMonoidHom M' g m)
      (cocyclesMap1_apply _ _ _ _ _ _ _ _ _ _)).symm
    rw [cocyclesMap1_apply]
    exact hg _

end TauCeti.ContCohomology

namespace TauCeti

open ContCohomology

/-! Source: `TauCeti/FieldTheory/GaloisCohomology/Kummer/Basic.lean`. -/

section
variable {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
  (σ : L →ₐ[K] SeparableClosure K) {α : (SeparableClosure K)ˣ}

/-- **Transporting an `n`th root of a conjugate to `Lˢ`**: if `α ∈ Kˢ` is an `n`th root of `σ b`
for `b ∈ Lˣ`, its image under the inverse of the identification
`separableClosureRingEquiv K L σ : Lˢ ≃+* Kˢ` is an `n`th root of `b`. -/
theorem units_map_separableClosureRingEquiv_symm_pow_eq {b : Lˣ}
    (hα : (α : SeparableClosure K) ^ n = σ b) :
    Units.map (separableClosureRingEquiv K L σ).symm.toMonoidHom α ^ n =
      Units.map (algebraMap L (SeparableClosure L)).toMonoidHom b := by
  ext
  simp [← map_pow, hα]

end

/-! Source: `TauCeti/FieldTheory/GaloisCohomology/EquivariantKummer.lean`. -/

section KummerIsomorphism

variable {K : Type*} [Field K] {n : ℕ} {L : Type*} [Field L] [Algebra K L]

/-! ### The Kummer cocycle on a subgroup fixing an `n`th power -/

section Cocycle

variable {N : Subgroup (AbsoluteGaloisGroup K)} {α : (SeparableClosure K)ˣ}

/-- The ratio `h α / α` is an `n`th root of unity when `h` fixes `αⁿ`. -/
theorem smul_mul_inv_mem_rootsOfUnity_of_smul_pow_eq (hα : ∀ h ∈ N, h • α ^ n = α ^ n) (h : N) :
    (h : AbsoluteGaloisGroup K) • α * α⁻¹ ∈ rootsOfUnity n (SeparableClosure K) := by
  rw [mem_rootsOfUnity, mul_pow, ← smul_pow', inv_pow, hα _ h.property, mul_inv_cancel]

/-- The function `h ↦ h α / α` on a subgroup `N` of `G_K` fixing `αⁿ`, with values in `μₙ`; the
underlying function of `subgroupKummerCocycle`. -/
private def subgroupKummerRatio (hα : ∀ h ∈ N, h • α ^ n = α ^ n) : N → KummerCoeff K n :=
  fun h => Additive.ofMul ⟨(h : AbsoluteGaloisGroup K) • α * α⁻¹,
    smul_mul_inv_mem_rootsOfUnity_of_smul_pow_eq hα h⟩

/-- The coefficient inclusion of `h α / α` is the coboundary ratio `h • α - α` in the units of
`Kˢ`. -/
private theorem kummerCoeffIncl_subgroupKummerRatio (hα : ∀ h ∈ N, h • α ^ n = α ^ n) (h : N) :
    kummerCoeffIncl K n (subgroupKummerRatio hα h) =
      d0 N (UnitsCoeff K) (Additive.ofMul α) h :=
  Additive.toMul.injective <| by
    rw [toMul_kummerCoeffIncl, d0_apply, toMul_sub, Subgroup.smul_def, Additive.toMul_smul,
      toMul_ofMul, div_eq_mul_inv]
    rfl

/-- **The Kummer cocycle on a subgroup** `N` of `G_K` fixing `αⁿ`: the continuous `1`-cocycle
`h ↦ h α / α` with values in `μₙ`, the counterpart for `N` of `TauCeti.kummerCocycle`. On the
subgroup fixing `σ(L)` and for `αⁿ = σ b`, its class is the Kummer class of `b ∈ Lˣ`
(`fixingSubgroupKummerEquiv_ofMul_mk`). -/
def subgroupKummerCocycle (hα : ∀ h ∈ N, h • α ^ n = α ^ n) : Z1 N (KummerCoeff K n) :=
  ⟨subgroupKummerRatio hα, by
    obtain ⟨hc, hmul⟩ := mem_Z1_iff.mp
      (B1_le_Z1 N (UnitsCoeff K) (d0_mem_B1 (Additive.ofMul α)))
    refine mem_Z1_iff.mpr ⟨continuous_of_injective_comp (kummerCoeffIncl_injective K n) ?_,
      fun g h ↦ ?_⟩
    · simpa only [kummerCoeffIncl_subgroupKummerRatio hα] using hc
    · apply (kummerCoeffIncl_injective K n)
      have hequiv (z : KummerCoeff K n) :
          kummerCoeffIncl K n (g • z) = g • kummerCoeffIncl K n z :=
        kummerCoeffIncl_equivariant K n (g : AbsoluteGaloisGroup K) z
      simpa only [map_add, hequiv, kummerCoeffIncl_subgroupKummerRatio hα] using hmul g h⟩

/-- The value of `subgroupKummerCocycle` at `h` is the ratio `h α / α`. -/
@[simp]
theorem toMul_subgroupKummerCocycle (hα : ∀ h ∈ N, h • α ^ n = α ^ n) (h : N) :
    (((subgroupKummerCocycle hα : N → KummerCoeff K n) h).toMul : (SeparableClosure K)ˣ) =
      (h : AbsoluteGaloisGroup K) • α * α⁻¹ :=
  (rfl)

end Cocycle

/-! ### The Kummer isomorphism on the subgroup fixing `σ(L)` -/

section FixingSubgroup

variable {σ : L →ₐ[K] SeparableClosure K} {b : Lˣ} {α : (SeparableClosure K)ˣ}

/-- An element fixing `σ(L)` fixes every `n`th root of `σ b`, raised to the `n`th power. -/
theorem smul_pow_eq_of_mem_fixingSubgroup (hα : (α : SeparableClosure K) ^ n = σ b) :
    ∀ h : AbsoluteGaloisGroup K, h ∈ σ.fieldRange.fixingSubgroup → h • α ^ n = α ^ n :=
  fun h hh => Units.ext <| by
  rw [AlgEquiv.smul_units_def, Units.coe_map]
  change h ((α : SeparableClosure K) ^ n) = (α : SeparableClosure K) ^ n
  rw [hα]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hh _ ⟨b, rfl⟩

/-- The cocycle of the Kummer class of `b ∈ Lˣ`, transported from `G_L` to the subgroup fixing
`σ(L)`, is `h ↦ h α / α` for the image `α ∈ Kˢ` of the chosen root. -/
private theorem cocyclesMap1_kummerCocycle (hα : (α : SeparableClosure K) ^ n = σ b) :
    cocyclesMap1 (AbsoluteGaloisGroup L) (KummerCoeff L n) ↥σ.fieldRange.fixingSubgroup
      (KummerCoeff K n)
      ((absoluteGaloisGroupEquivFixingSubgroup K L σ).symm :
        σ.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup L)
      (kummerCoeffMapSymm K n L σ) continuous_of_discreteTopology
      (kummerCoeffMapSymm_smul K n L σ)
      ⟨kummerCocycle (units_map_separableClosureRingEquiv_symm_pow_eq σ hα),
        kummerCocycle_mem_Z1 _⟩ =
      subgroupKummerCocycle (N := σ.fieldRange.fixingSubgroup)
        (smul_pow_eq_of_mem_fixingSubgroup hα) := by
  refine Subtype.ext (funext fun h => ?_)
  rw [cocyclesMap1_apply]
  exact Additive.toMul.injective (Subtype.ext (Units.ext (by simp)))

end FixingSubgroup

variable (σ : L →ₐ[K] SeparableClosure K)

/-- **The Kummer isomorphism of `L` on the subgroup of `G_K` fixing `σ(L)`**,
`Lˣ ⧸ (Lˣ)ⁿ ≃ H¹(Gal(Kˢ/σ(L)), μₙ(Kˢ))`, for `n` invertible in `K`: the Kummer isomorphism
`TauCeti.kummerIso` of `L`, transported along `absoluteGaloisGroupEquivFixingSubgroup K L σ` and
the identification of roots of unity `kummerCoeffMapSymm K n L σ`. The class of `b` is
represented by `h ↦ h α / α` for any `n`th root `α` of `σ b`
(`fixingSubgroupKummerEquiv_ofMul_mk`). -/
def fixingSubgroupKummerEquiv (hn : IsUnit (n : K)) :
    Additive (powerClassQuotient Lˣ n) ≃+
      H1 σ.fieldRange.fixingSubgroup (KummerCoeff K n) :=
  (MulEquiv.toAdditiveLeft (kummerIso L n (by simpa using hn.map (algebraMap K L)))).trans
    (explicitMap1Equiv (AbsoluteGaloisGroup L) (KummerCoeff L n) ↥σ.fieldRange.fixingSubgroup
      (KummerCoeff K n) (absoluteGaloisGroupEquivFixingSubgroup K L σ).symm
      (AddMonoidHom.toAddEquiv (kummerCoeffMapSymm K n L σ) (kummerCoeffMap K n L σ)
        (AddMonoidHom.ext (kummerCoeffMap_kummerCoeffMapSymm K n L σ))
        (AddMonoidHom.ext (kummerCoeffMapSymm_kummerCoeffMap K n L σ)))
      continuous_of_discreteTopology continuous_of_discreteTopology
      (kummerCoeffMapSymm_smul K n L σ))

/-- `fixingSubgroupKummerEquiv` is the Kummer isomorphism of `L` followed by the transport to the
subgroup fixing `σ(L)`. -/
theorem fixingSubgroupKummerEquiv_apply (hn : IsUnit (n : K))
    (x : Additive (powerClassQuotient Lˣ n)) :
    fixingSubgroupKummerEquiv σ hn x =
      explicitMap1 (AbsoluteGaloisGroup L) (KummerCoeff L n) ↥σ.fieldRange.fixingSubgroup
        (KummerCoeff K n)
        ((absoluteGaloisGroupEquivFixingSubgroup K L σ).symm :
        σ.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup L)
        (kummerCoeffMapSymm K n L σ) continuous_of_discreteTopology
        (kummerCoeffMapSymm_smul K n L σ)
        (Multiplicative.toAdd (kummerIso L n (by simpa using hn.map (algebraMap K L)) x.toMul)) :=
  explicitMap1Equiv_apply _ _ _ _ _ _ continuous_of_discreteTopology
    continuous_of_discreteTopology _ _

variable {σ} in
/-- **The Kummer class on the subgroup fixing `σ(L)` is represented by `h ↦ h α / α`**, for every
`n`th root `α ∈ Kˢ` of `σ b`. -/
theorem fixingSubgroupKummerEquiv_ofMul_mk (hn : IsUnit (n : K)) {b : Lˣ}
    {α : (SeparableClosure K)ˣ} (hα : (α : SeparableClosure K) ^ n = σ b) :
    fixingSubgroupKummerEquiv σ hn (Additive.ofMul (b : powerClassQuotient Lˣ n)) =
      H1pi _ _ (subgroupKummerCocycle (N := σ.fieldRange.fixingSubgroup)
        (smul_pow_eq_of_mem_fixingSubgroup hα)) := by
  have hnL : IsUnit (n : L) := by simpa using hn.map (algebraMap K L)
  simp only [fixingSubgroupKummerEquiv_apply, toMul_ofMul, kummerIso_mk,
    kummerMap_eq_kummerCocycleClass hnL (units_map_separableClosureRingEquiv_symm_pow_eq σ hα),
    kummerCocycleClass_def, H1pi, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply,
    explicitMap1_mk, cocyclesMap1_kummerCocycle hα]

set_option maxHeartbeats 400000 in
/-- **The Kummer isomorphism is Galois equivariant.** Let the subgroup `N` of `G_K` fixing `σ(L)`
be normal, so that `G_K` acts on `H¹(N, μₙ)` by conjugation. If `g ∈ G_K` and the
`K`-endomorphism `τ` of `L` satisfy `σ ∘ τ = g ∘ σ`, then conjugation by `g` corresponds under the
Kummer isomorphism to the map of power classes `Lˣ ⧸ (Lˣ)ⁿ → Lˣ ⧸ (Lˣ)ⁿ` induced by `τ`. -/
theorem smul_fixingSubgroupKummerEquiv [σ.fieldRange.fixingSubgroup.Normal] (hn : IsUnit (n : K))
    (g : AbsoluteGaloisGroup K) (τ : L →ₐ[K] L) (hτ : ∀ x, σ (τ x) = g (σ x))
    (x : Additive (powerClassQuotient Lˣ n)) :
    g • fixingSubgroupKummerEquiv σ hn x =
      fixingSubgroupKummerEquiv σ hn
        (MonoidHom.toAdditive (powerClassMap n (Units.map (τ : L →* L))) x) := by
  have hnL : IsUnit (n : L) := by simpa using hn.map (algebraMap K L)
  induction x using Additive.rec with | ofMul x => ?_
  induction x using QuotientGroup.induction_on with | H b => ?_
  -- An `n`th root `α ∈ Kˢ` of `σ b`, and its conjugate `g α`, an `n`th root of `σ (τ b)`.
  obtain ⟨β, hβ⟩ := exists_pow_eq_units_map hnL b
  set α := Units.map (separableClosureRingEquiv K L σ).toMonoidHom β
  have hα : (α : SeparableClosure K) ^ n = σ b := by
    rw [Units.coe_map, ← map_pow, ← Units.val_pow_eq_pow_val, hβ]
    simp
  have hgα : ((g • α : (SeparableClosure K)ˣ) : SeparableClosure K) ^ n =
      σ (Units.map (τ : L →* L) b : Lˣ) := by
    simp [← map_pow, hα, hτ]
  simp only [MonoidHom.toAdditive_apply_apply, toMul_ofMul, powerClassMap_mk,
    fixingSubgroupKummerEquiv_ofMul_mk hn hα, fixingSubgroupKummerEquiv_ofMul_mk hn hgα, H1pi,
    QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, smul_mk]
  refine congrArg _ (Subtype.ext (funext fun h => Additive.toMul.injective
    (Subtype.ext (Units.ext ?_))))
  rw [cocyclesMap1_apply]
  simp [mul_smul]

/-! ### Trivial coefficients and the cyclotomic twist -/

section Trivial

variable {M : Type*} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (AbsoluteGaloisGroup K) M]
  [ContinuousSMul (AbsoluteGaloisGroup K) M]

/-- **The Kummer isomorphism with trivial coefficients**, `Lˣ ⧸ (Lˣ)ⁿ ≃ H¹(N, M)` on the subgroup
`N` of `G_K` fixing `σ(L)`, when `N` acts trivially on `μₙ`, that is, when `σ(L)` contains the
`n`th roots of unity, and `e : μₙ ≃ M` identifies `μₙ` with a module on which `G_K` acts trivially:
`fixingSubgroupKummerEquiv` followed by the coefficient isomorphism induced by `e`, which is
`N`-equivariant because `N` acts trivially on both sides. -/
def fixingSubgroupKummerEquivOfTrivial (hn : IsUnit (n : K)) (e : KummerCoeff K n ≃+ M)
    (htriv : ∀ (g : AbsoluteGaloisGroup K) (m : M), g • m = m)
    (hN : ∀ h : AbsoluteGaloisGroup K, h ∈ σ.fieldRange.fixingSubgroup →
      ∀ ξ : KummerCoeff K n, h • ξ = ξ) :
    Additive (powerClassQuotient Lˣ n) ≃+ H1 σ.fieldRange.fixingSubgroup M :=
  (fixingSubgroupKummerEquiv σ hn).trans
    (explicitCoeff1Equiv σ.fieldRange.fixingSubgroup (KummerCoeff K n) e
      continuous_of_discreteTopology continuous_of_discreteTopology fun h ξ => by
        rw [Subgroup.smul_def, Subgroup.smul_def, hN _ h.property, htriv])

/-- `fixingSubgroupKummerEquivOfTrivial` is the Kummer isomorphism followed by the coefficient map
induced by `e`. -/
theorem fixingSubgroupKummerEquivOfTrivial_apply (hn : IsUnit (n : K)) (e : KummerCoeff K n ≃+ M)
    (htriv : ∀ (g : AbsoluteGaloisGroup K) (m : M), g • m = m)
    (hN : ∀ h : AbsoluteGaloisGroup K, h ∈ σ.fieldRange.fixingSubgroup →
      ∀ ξ : KummerCoeff K n, h • ξ = ξ)
    (x : Additive (powerClassQuotient Lˣ n)) :
    fixingSubgroupKummerEquivOfTrivial σ hn e htriv hN x =
      explicitCoeff1Equiv σ.fieldRange.fixingSubgroup (KummerCoeff K n) e
        continuous_of_discreteTopology continuous_of_discreteTopology
        (fun h ξ => by rw [Subgroup.smul_def, Subgroup.smul_def, hN _ h.property, htriv])
        (fixingSubgroupKummerEquiv σ hn x) :=
  (rfl)

set_option maxHeartbeats 400000 in
/-- **The Kummer isomorphism with trivial coefficients is equivariant up to the cyclotomic
twist.** If `g ∈ G_K` acts on `μₙ` as the `k`th power map and the `K`-endomorphism `τ` of `L`
satisfies `σ ∘ τ = g ∘ σ`, then `k` times the conjugate by `g` of the class of `x` is the class of
`τ x`. As `k` is the value at `g` of the cyclotomic character modulo `n`, this identifies `H¹(N, M)`
with `μₙ^{⊗ -1} ⊗ Lˣ ⧸ (Lˣ)ⁿ` as a module over `G_K ⧸ N`. -/
theorem nsmul_smul_fixingSubgroupKummerEquivOfTrivial [σ.fieldRange.fixingSubgroup.Normal]
    (hn : IsUnit (n : K)) (e : KummerCoeff K n ≃+ M)
    (htriv : ∀ (g : AbsoluteGaloisGroup K) (m : M), g • m = m)
    (hN : ∀ h : AbsoluteGaloisGroup K, h ∈ σ.fieldRange.fixingSubgroup →
      ∀ ξ : KummerCoeff K n, h • ξ = ξ)
    (g : AbsoluteGaloisGroup K) (τ : L →ₐ[K] L) (hτ : ∀ x, σ (τ x) = g (σ x)) (k : ℕ)
    (hk : ∀ ξ : KummerCoeff K n, g • ξ = k • ξ) (x : Additive (powerClassQuotient Lˣ n)) :
    k • g • fixingSubgroupKummerEquivOfTrivial σ hn e htriv hN x =
      fixingSubgroupKummerEquivOfTrivial σ hn e htriv hN
        (MonoidHom.toAdditive (powerClassMap n (Units.map (τ : L →* L))) x) := by
  rw [fixingSubgroupKummerEquivOfTrivial_apply, fixingSubgroupKummerEquivOfTrivial_apply,
    ← smul_fixingSubgroupKummerEquiv σ hn g τ hτ, explicitCoeff1Equiv_apply,
    explicitCoeff1Equiv_apply]
  refine (explicitCoeff1_smul_of_map_smul _ _ _ g k (fun ξ => ?_) _).symm
  simp [hk, htriv]

end Trivial

end KummerIsomorphism

end TauCeti
