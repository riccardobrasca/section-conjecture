/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import SectionConjecture.Ported.TauCeti.Lattice.IntegerRing
import SectionConjecture.Ported.TauCeti.Lattice.Units
import SectionConjecture.Ported.TauCeti.Euler.PowerRep
import TauCeti.NumberTheory.LocalField.DeepUnits.Basic
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup
import TauCeti.NumberTheory.LocalField.UnitFiltration.GaloisAction
import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
import TauCeti.Algebra.GroupAction.TypeTags
import Mathlib.GroupTheory.QuotientGroup.Finite

/-!
# Equivariant local power classes

Adapted from the indicated files in TauCetiProject/TauCeti at
commit `60d20a3f9e61779462285003ca03dae654693043`. The valuation sequence and finite-index
unit lattices compute the class of local power classes in the exact Grothendieck group.
-/

noncomputable section

open scoped TensorProduct MonoidAlgebra

/-! Source: `TauCeti/Algebra/Module/Torsion/Snake.lean`. -/

namespace TauCeti

open Function Submodule

open scoped Pointwise

variable {R M₁ M₂ M₃ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
  {r : R} {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}

/-- **Finiteness of `M₁ ⧸ rM₁` along an exact sequence** `0 → M₁ → M₂ → M₃`: if `M₃[r]` and
`M₂ ⧸ rM₂` are finite, so is `M₁ ⧸ rM₁`, which sits between them in the six-term sequence. The map
`g` need not be surjective: the sequence is read as a short exact sequence ending in the image of
`g`. -/
theorem finite_quotSMulTop_of_exact (hfg : Exact f g) (hf : Injective f)
    [Finite (torsionBy R M₃ r)] [Finite (QuotSMulTop r M₂)] : Finite (QuotSMulTop r M₁) := by
  have hfg' : Exact f g.rangeRestrict := LinearMap.exact_iff.mpr <| by
    rw [LinearMap.ker_rangeRestrict, hfg.linearMap_ker_eq]
  have : Finite (torsionBy R (LinearMap.range g) r) := Finite.of_injective _
    (injective_torsionByMap (r := r) (LinearMap.range g).injective_subtype)
  let := Fintype.ofFinite (torsionBy R (LinearMap.range g) r)
  let := Fintype.ofFinite (QuotSMulTop r M₂)
  have h := exact_torsionByδ_quotSMulTop_map (r := r) hfg' hf g.surjective_rangeRestrict
  exact (AddGroup.fintypeOfKerLeRange
    (torsionByδ r hfg' hf g.surjective_rangeRestrict).toAddMonoidHom
    (QuotSMulTop.map r f).toAddMonoidHom fun x hx ↦ (h x).1 hx).finite

end TauCeti

/-! Source: `TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/LatticeDefect/Trivial.lean`. -/

namespace TauCeti

open scoped MonoidAlgebra TensorProduct

variable (k G : Type) [Field k] [Monoid G] (ℓ : ℕ)

/-- **The lattice defect of `ℤ` with the trivial action is the class of the trivial line**: in
`G₀(k[G])` with `k` of characteristic `ℓ`, `[k ⊗_ℤ (ℤ ⧸ ℓℤ)] - [k ⊗_ℤ ℤ[ℓ]] = [k] = [k[PUnit]]`. -/
theorem latticeDefect_int_eq_permK0_punit [NeZero ℓ] [CharP k ℓ] [DistribMulAction G ℤ]
    (h : ∀ (g : G) (n : ℤ), g • n = n) : latticeDefect k G ℓ ℤ = permK0 k G PUnit := by
  have := AddMonoid.FG.to_moduleFinite_int (G := QuotSMulTop (ℓ : ℤ) ℤ)
  have := AddMonoid.FG.to_moduleFinite_int (G := Submodule.torsionBy ℤ ℤ (ℓ : ℤ))
  let ρ := Representation.ofDistribMulAction ℤ G ℤ
  -- the action is trivial, hence so is its reduction
  have hρ (g : G) : ρ g = LinearMap.id := LinearMap.ext fun n ↦ by
    rw [Representation.ofDistribMulAction_apply_apply, h, LinearMap.id_apply]
  -- `k ⊗_ℤ (ℤ ⧸ ℓℤ) ≅ k ⊗_ℤ ℤ ≅ k`, as `ℓ` vanishes in `k`
  let e : (Representation.baseChange k (ρ.quotSMulTop ℓ)).Equiv
      (Representation.trivial k G k) :=
    (ρ.baseChangeQuotSMulTopEquiv (by simp)).symm.trans
      { toLinearEquiv := TensorProduct.AlgebraTensorModule.rid ℤ k k
        isIntertwining' g := by
          ext
          simp [hρ] }
  have : Module.Finite k[G] (Representation.baseChange k (ρ.quotSMulTop ℓ)).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  rw [latticeDefect_def, reductionK0_eq_zero_of_subsingleton k (ρ.torsionBy ℓ), sub_zero,
    reductionK0_def, permK0_of_subsingleton]
  have : Module.Finite k[G] (Representation.trivial k G k).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  exact ExactK0.of_congr (Representation.asModuleLinearEquivOfEquiv e).toFGModuleCatIso

end TauCeti

/-! Source: `TauCeti/NumberTheory/LocalField/PowerSubgroup/LatticeDefect.lean`. -/

open Function ValuativeRel
open scoped Pointwise

namespace TauCeti

/-! ### Finiteness of the torsion and of the reductions modulo `ℓ` -/

section LocalField

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- The inclusion of `U(L,i)` in `Lˣ`, written additively, as a `ℤ`-linear map. -/
private noncomputable abbrev unitFiltrationSubtypeInt (i : ℕ) :
    Additive (unitFiltration L i) →ₗ[ℤ] Additive Lˣ :=
  (unitFiltration L i).subtype.toAdditive.toIntLinearMap

/-- For `n ≠ 0`, the `n`-torsion of each step of the unit filtration is finite. -/
instance finite_torsionBy_additive_unitFiltration (n : ℕ) [NeZero n] (i : ℕ) :
    Finite (Submodule.torsionBy ℤ (Additive (unitFiltration L i)) (n : ℤ)) :=
  Finite.of_injective _ (injective_torsionByMap (r := (n : ℤ)) (f := unitFiltrationSubtypeInt i)
    fun _ _ h ↦ Additive.toMul.injective (Subtype.ext (congrArg Additive.toMul h)))

/-- The normalized valuation `Lˣ → ℤ`, written additively, as a `ℤ`-linear map. -/
private noncomputable abbrev valuationInt : Additive Lˣ →ₗ[ℤ] ℤ :=
  (normalizedValuation L).toAdditiveLeft.toIntLinearMap

private theorem exact_unitFiltrationSubtypeInt_valuationInt :
    Exact (unitFiltrationSubtypeInt (L := L) 0) valuationInt := fun x ↦ by
  rw [AddMonoidHom.coe_toIntLinearMap, MonoidHom.coe_toAdditiveLeft, comp_apply, comp_apply,
    toAdd_eq_zero,
    ← MonoidHom.mem_ker, ker_normalizedValuation]
  exact ⟨fun hx ↦ ⟨Additive.ofMul ⟨x.toMul, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.toMul.property⟩

private theorem surjective_valuationInt : Surjective (valuationInt (L := L)) := fun n ↦
  (normalizedValuation_surjective (K := L) (Multiplicative.ofAdd n)).imp fun _ hx ↦
    congrArg Multiplicative.toAdd hx

/-- When `n` is nonzero in `L`, the reduction `𝒪[L]ˣ ⧸ (𝒪[L]ˣ)^n` of the unit group, written
additively, is finite: along the valuation sequence it injects into `Lˣ ⧸ (Lˣ)^n`. -/
private theorem finite_quotSMulTop_additive_unitFiltration_zero (n : ℕ) [NeZero (n : L)] :
    Finite (QuotSMulTop (n : ℤ) (Additive (unitFiltration L 0))) := by
  have : NeZero n := ⟨fun h ↦ NeZero.ne (n : L) (by simp [h])⟩
  exact finite_quotSMulTop_of_exact exact_unitFiltrationSubtypeInt_valuationInt
    (fun _ _ h ↦ Additive.toMul.injective (Subtype.ext (congrArg Additive.toMul h)))

/-- The inclusion of `U(L,j)` in `U(L,i)` for `i ≤ j`, written additively, as a `ℤ`-linear map. -/
private noncomputable abbrev unitFiltrationInclusionInt {i j : ℕ} (h : i ≤ j) :
    Additive (unitFiltration L j) →ₗ[ℤ] Additive (unitFiltration L i) :=
  (Subgroup.inclusion (unitFiltration_antitone h)).toAdditive.toIntLinearMap

private theorem injective_unitFiltrationInclusionInt {i j : ℕ} (h : i ≤ j) :
    Injective (unitFiltrationInclusionInt (L := L) h) := fun _ _ hxy ↦
  Additive.toMul.injective <|
    Subgroup.inclusion_injective (unitFiltration_antitone h) (congrArg Additive.toMul hxy)

/-- `U(L,i)`, written additively, has finite index in `U(L,0)`. -/
private theorem finiteIndex_toAddSubgroup_unitFiltration (i : ℕ) :
    (Subgroup.toAddSubgroup ((unitFiltration L i).subgroupOf (unitFiltration L 0))).FiniteIndex :=
  ⟨by
    rw [Subgroup.index_toAddSubgroup]
    exact (Subgroup.isFiniteRelIndex_iff_finiteIndex.mp inferInstance).index_ne_zero⟩

/-- When `n` is nonzero in `L`, the reduction `U(L,i) ⧸ U(L,i)^n` of every step of the unit
filtration, written additively, is finite. -/
instance finite_quotSMulTop_additive_unitFiltration (n : ℕ) [NeZero (n : L)] (i : ℕ) :
    Finite (QuotSMulTop (n : ℤ) (Additive (unitFiltration L i))) := by
  have : NeZero n := ⟨fun h ↦ NeZero.ne (n : L) (by simp [h])⟩
  have := finite_quotSMulTop_additive_unitFiltration_zero (L := L) n
  -- `U(L,i)` has finite index in `U(L,0)`
  let H := Subgroup.toAddSubgroup ((unitFiltration L i).subgroupOf (unitFiltration L 0))
  have : H.FiniteIndex := finiteIndex_toAddSubgroup_unitFiltration i
  let g : Additive (unitFiltration L 0) →ₗ[ℤ] Additive (unitFiltration L 0) ⧸ H :=
    (QuotientAddGroup.mk' H).toIntLinearMap
  refine finite_quotSMulTop_of_exact (g := g)
    (fun x ↦ ?_) (injective_unitFiltrationInclusionInt (Nat.zero_le i))
  rw [AddMonoidHom.coe_toIntLinearMap, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
    Additive.mem_toAddSubgroup, Subgroup.mem_subgroupOf]
  exact ⟨fun hx ↦ ⟨Additive.ofMul ⟨_, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.toMul.property⟩

end LocalField

/-! ### The Galois module `Lˣ` -/

section Galois

variable (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]

/-- The inclusion of `U(L,i)` in `Lˣ`, written additively, is Galois-equivariant. -/
private noncomputable def unitFiltrationSubtypeHom (i : ℕ) :
    Additive (unitFiltration L i) →+[L ≃ₐ[K] L] Additive Lˣ :=
  { (unitFiltrationSubtypeInt i).toAddMonoidHom with map_smul' := fun _ _ ↦ rfl }

/-- The inclusion of `U(L,j)` in `U(L,i)` for `i ≤ j`, written additively, is Galois-equivariant. -/
private noncomputable def unitFiltrationInclusionHom {i j : ℕ} (h : i ≤ j) :
    Additive (unitFiltration L j) →+[L ≃ₐ[K] L] Additive (unitFiltration L i) :=
  { (unitFiltrationInclusionInt h).toAddMonoidHom with map_smul' := fun _ _ ↦ rfl }

/-- The trivial action of the Galois group on `ℤ`, the value group of `L`. -/
@[instance_reducible]
private noncomputable def trivialDistribMulActionInt : DistribMulAction (L ≃ₐ[K] L) ℤ :=
  DistribMulAction.compHom ℤ (1 : (L ≃ₐ[K] L) →* ℤ)

attribute [local instance] trivialDistribMulActionInt

/-- The normalized valuation `Lˣ → ℤ`, written additively, is invariant under the Galois group. -/
private noncomputable def valuationHom : Additive Lˣ →+[L ≃ₐ[K] L] ℤ :=
  { (valuationInt (L := L)).toAddMonoidHom with
    map_smul' := fun σ x ↦ by
      change (normalizedValuation L (σ • x.toMul)).toAdd =
        (1 : ℤ) • (normalizedValuation L x.toMul).toAdd
      rw [one_smul]
      apply le_antisymm <;> rw [toAdd_normalizedValuation_le_iff_valuation_le] <;>
        simp [AlgEquiv.smul_units_def, σ.valuation_eq] }

variable (k : Type) (ℓ : ℕ)

/-- **The defect does not depend on the step of the unit filtration**: all the `U(L,i)` have finite
index in `U(L,0) = 𝒪[L]ˣ`, so they have the same lattice defect. -/
theorem latticeDefect_unitFiltration_eq [CommRing k] [Fact ℓ.Prime] [NeZero (ℓ : L)] (i j : ℕ) :
    latticeDefect k (L ≃ₐ[K] L) ℓ (Additive (unitFiltration L i)) =
      latticeDefect k (L ≃ₐ[K] L) ℓ (Additive (unitFiltration L j)) := by
  suffices h : ∀ i, latticeDefect k (L ≃ₐ[K] L) ℓ (Additive (unitFiltration L i)) =
      latticeDefect k (L ≃ₐ[K] L) ℓ (Additive (unitFiltration L 0)) by rw [h i, h j]
  intro i
  have : ((unitFiltrationInclusionHom K L (Nat.zero_le i) :
      Additive (unitFiltration L i) →+ Additive (unitFiltration L 0)).range).FiniteIndex :=
    have := finiteIndex_toAddSubgroup_unitFiltration (L := L) i
    AddSubgroup.finiteIndex_of_le
      (H := Subgroup.toAddSubgroup ((unitFiltration L i).subgroupOf (unitFiltration L 0)))
      fun x hx ↦ ⟨Additive.ofMul ⟨_, hx⟩, rfl⟩
  exact latticeDefect_eq_of_finiteIndex k _ ℓ (unitFiltrationInclusionHom K L (Nat.zero_le i))
    (injective_unitFiltrationInclusionInt (Nat.zero_le i))

/-- **The lattice defect of `Lˣ`**: along the valuation sequence `0 → 𝒪[L]ˣ → Lˣ → ℤ → 0`, whose
quotient `ℤ` carries the trivial action, and the inclusions of finite index `U(L,i) ⊆ 𝒪[L]ˣ`,
the defect of `Lˣ` is that of any step `U(L,i)` of the unit filtration plus the class `[k]` of
the trivial line. -/
theorem latticeDefect_units_eq_one_add [Field k] [Fact ℓ.Prime] [CharP k ℓ] [NeZero (ℓ : L)]
    (i : ℕ) :
    latticeDefect k (L ≃ₐ[K] L) ℓ (Additive Lˣ) =
      permK0 k (L ≃ₐ[K] L) PUnit + latticeDefect k (L ≃ₐ[K] L) ℓ (Additive (unitFiltration L i)) := by
  rw [latticeDefect_add_of_exact k _ ℓ (unitFiltrationSubtypeHom K L 0) (valuationHom K L)
      (fun _ _ h ↦ Additive.toMul.injective (Subtype.ext (congrArg Additive.toMul h)))
      exact_unitFiltrationSubtypeInt_valuationInt surjective_valuationInt,
    latticeDefect_int_eq_permK0_punit k _ ℓ (fun _ _ ↦ one_smul ℤ _), add_comm,
    latticeDefect_unitFiltration_eq K L k ℓ 0 i]

/-- **Away from the residue characteristic the principal units have zero defect**: if `ℓ` is a
unit of `𝒪[L]`, raising to the `ℓ`-th power is bijective on every positive-depth step
`U(L,i+1)`, so its reduction modulo `ℓ` and its `ℓ`-torsion both vanish. -/
theorem latticeDefect_unitFiltration_succ_eq_zero_of_isUnit [CommRing k]
    (hℓ : IsUnit (ℓ : 𝒪[L])) (i : ℕ) :
    haveI : NeZero (ℓ : L) := ⟨natCast_ne_zero_of_isUnit hℓ⟩
    haveI : NeZero ℓ := .of_neZero_natCast L
    latticeDefect k (L ≃ₐ[K] L) ℓ (Additive (unitFiltration L (i + 1))) = 0 := by
  have : NeZero (ℓ : L) := ⟨natCast_ne_zero_of_isUnit hℓ⟩
  have : NeZero ℓ := .of_neZero_natCast L
  refine latticeDefect_eq_zero_of_bijective_zsmul k _ ℓ _ ?_
  have h : (fun x : Additive (unitFiltration L (i + 1)) ↦ (ℓ : ℤ) • x) =
      Additive.ofMul ∘ powMonoidHom ℓ ∘ Additive.toMul := funext fun x ↦ by
    simp [natCast_zsmul]
  rw [h]
  exact Additive.ofMul.bijective.comp
    ((powMonoidHom_unitFiltration_succ_bijective_of_isUnit hℓ i).comp Additive.toMul.bijective)

/-- **The class of `Lˣ ⧸ (Lˣ)^ℓ`** in `G₀(k[Gal(L/K)])`, for `k` of characteristic `ℓ`: it is
`[k] + [μ_ℓ(L)] + latticeDefect (U(L,i))` for every step `U(L,i)` of the unit filtration, where
`μ_ℓ(L)` is the `ℓ`-torsion of `Lˣ`. -/
theorem reductionK0_quotSMulTop_units [Field k] [Fact ℓ.Prime] [CharP k ℓ] [NeZero (ℓ : L)]
    (i : ℕ) :
    reductionK0 k
        ((Representation.ofDistribMulAction ℤ (L ≃ₐ[K] L) (Additive Lˣ)).quotSMulTop ℓ) =
      permK0 k (L ≃ₐ[K] L) PUnit + reductionK0 k
          ((Representation.ofDistribMulAction ℤ (L ≃ₐ[K] L) (Additive Lˣ)).torsionBy ℓ) +
        latticeDefect k (L ≃ₐ[K] L) ℓ (Additive (unitFiltration L i)) := by
  have h := latticeDefect_units_eq_one_add K L k ℓ i
  rw [latticeDefect_def] at h
  rw [sub_eq_iff_eq_add.mp h]
  abel

/-- **The class of `Lˣ ⧸ (Lˣ)^ℓ` away from the residue characteristic**: if `ℓ` is a unit of
`𝒪[L]`, then `[Lˣ ⧸ (Lˣ)^ℓ] = [k] + [μ_ℓ(L)]` in `G₀(k[Gal(L/K)])`. -/
theorem reductionK0_quotSMulTop_units_of_isUnit [Field k] [Fact ℓ.Prime] [CharP k ℓ]
    (hℓ : IsUnit (ℓ : 𝒪[L])) :
    haveI : NeZero (ℓ : L) := ⟨natCast_ne_zero_of_isUnit hℓ⟩
    reductionK0 k
        ((Representation.ofDistribMulAction ℤ (L ≃ₐ[K] L) (Additive Lˣ)).quotSMulTop ℓ) =
      permK0 k (L ≃ₐ[K] L) PUnit + reductionK0 k
          ((Representation.ofDistribMulAction ℤ (L ≃ₐ[K] L) (Additive Lˣ)).torsionBy ℓ) := by
  have : NeZero (ℓ : L) := ⟨natCast_ne_zero_of_isUnit hℓ⟩
  rw [reductionK0_quotSMulTop_units K L k ℓ (0 + 1),
    latticeDefect_unitFiltration_succ_eq_zero_of_isUnit K L k ℓ hℓ 0, add_zero]

/-! ### The residue characteristic -/

variable (p : ℕ) [Fact p.Prime] [FinitePadicExtension L p] [CharZero L]

/-- The deep-unit logarithm `U(L,n) → 𝒪[L]`, written additively, is Galois-equivariant. -/
private noncomputable def deepUnitLogHom {n : ℕ}
    (hn : absoluteRamificationIndex L p < (p - 1) * n) :
    Additive (unitFiltration L n) →+[L ≃ₐ[K] L] 𝒪[L] where
  toFun u := ((deepUnitExpLogEquiv L hn u.toMul).toAdd : 𝒪[L])
  map_zero' := by simp
  map_add' u v := by simp
  map_smul' σ u := Subtype.ext <| by
    rw [AlgEquiv.coe_smul_integerRing, coe_deepUnitExpLogEquiv_apply,
      coe_deepUnitExpLogEquiv_apply, Additive.toMul_smul, AlgEquiv.val_coe_smul_unitFiltration]
    have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (by rintro rfl; simp at hn)
    exact (AlgEquiv.map_log_of_mem_unitFiltration_one σ p
      (unitFiltration_antitone hn' u.toMul.property)).symm

/-- **The deep units have the defect of the integers**: for `(p - 1) n > e`, the logarithm
identifies `U(L,n)` Galois-equivariantly with `𝓂[L]^n`, which has finite index in `𝒪[L]`, so
`U(L,n)` and the lattice `𝒪[L]` have the same `p`-defect. -/
theorem latticeDefect_unitFiltration_eq_integerRing [CommRing k] {n : ℕ}
    (hn : absoluteRamificationIndex L p < (p - 1) * n) :
    latticeDefect k (L ≃ₐ[K] L) p (Additive (unitFiltration L n)) =
      latticeDefect k (L ≃ₐ[K] L) p 𝒪[L] := by
  let e := deepUnitExpLogEquiv L hn
  -- the logarithm maps `U(L,n)` onto `𝓂[L] ^ n`, which has finite index in `𝒪[L]`
  have : (deepUnitLogHom K L p hn : Additive (unitFiltration L n) →+ 𝒪[L]).range.FiniteIndex := by
    -- a quotient by an ideal is by definition the quotient by its additive subgroup
    have : Finite (𝒪[L] ⧸ (𝓂[L] ^ n).toAddSubgroup) :=
      Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero n (IsDiscreteValuationRing.not_a_field _))
    have := AddSubgroup.finiteIndex_of_finite_quotient (H := (𝓂[L] ^ n).toAddSubgroup)
    refine AddSubgroup.finiteIndex_of_le (H := (𝓂[L] ^ n).toAddSubgroup) fun x hx ↦
      ⟨Additive.ofMul (e.symm (Multiplicative.ofAdd ⟨x, hx⟩)), ?_⟩
    -- the underlying function of `deepUnitLogHom` is the logarithm `e`, read in `𝒪[L]`
    change ((e (e.symm (Multiplicative.ofAdd ⟨x, hx⟩))).toAdd : 𝒪[L]) = x
    rw [ContinuousMulEquiv.apply_symm_apply]
    rfl
  exact latticeDefect_eq_of_finiteIndex k _ p (deepUnitLogHom K L p hn) fun u v h ↦
    Additive.toMul.injective (e.injective (Multiplicative.toAdd.injective (Subtype.ext h)))

variable [FinitePadicExtension K p] [IsGalois K L]

/-- **The `p`-defect of the unit filtration** of a finite Galois extension `L/K` of finite
extensions of `ℚ_p`: every step `U(L,i)` has defect `[K:ℚ_p] · [k[G]]` in `G₀(k[G])`,
`G = Gal(L/K)`, for `k` of characteristic `p`. -/
theorem latticeDefect_unitFiltration_eq_finrank_smul [CommRing k] [CharP k p] (i : ℕ) :
    latticeDefect k (L ≃ₐ[K] L) p (Additive (unitFiltration L i)) =
      Module.finrank ℚ_[p] K • permK0 k (L ≃ₐ[K] L) (L ≃ₐ[K] L) := by
  have hp := (Fact.out : p.Prime).one_lt
  have hp' : 1 ≤ p - 1 := by omega
  have hmul := Nat.mul_le_mul_right (absoluteRamificationIndex L p + 1) hp'
  have hn : absoluteRamificationIndex L p < (p - 1) * (absoluteRamificationIndex L p + 1) :=
    (Nat.lt_succ_self _).trans_le (by simpa only [one_mul] using hmul)
  rw [latticeDefect_unitFiltration_eq K L k p i _, latticeDefect_unitFiltration_eq_integerRing K L
    k p hn, latticeDefect_integerRing_eq_finrank_smul]

/-- **The class of `Lˣ ⧸ (Lˣ)^p`** in `G₀(k[Gal(L/K)])`, for `L/K` a finite Galois extension of
finite extensions of `ℚ_p` and `k` of characteristic `p`:
`[Lˣ ⧸ (Lˣ)^p] = [k] + [μ_p(L)] + [K:ℚ_p] · [k[G]]`. -/
theorem reductionK0_quotSMulTop_units_eq_add_finrank_smul [Field k] [CharP k p] :
    reductionK0 k
        ((Representation.ofDistribMulAction ℤ (L ≃ₐ[K] L) (Additive Lˣ)).quotSMulTop p) =
      permK0 k (L ≃ₐ[K] L) PUnit + reductionK0 k
          ((Representation.ofDistribMulAction ℤ (L ≃ₐ[K] L) (Additive Lˣ)).torsionBy p) +
        Module.finrank ℚ_[p] K • permK0 k (L ≃ₐ[K] L) (L ≃ₐ[K] L) := by
  rw [reductionK0_quotSMulTop_units K L k p 0, latticeDefect_unitFiltration_eq_finrank_smul]

end Galois

end TauCeti

/-! Source: `TauCeti/RepresentationTheory/BaseChange.lean`. -/

open TensorProduct

namespace Representation

variable {n : ℕ} {G : Type*} [Monoid G] {W : Type*} [AddCommGroup W] [Module (ZMod n) W]

/-- **The reduction of a `ZMod n`-module is itself**: `r ⊗ w ↦ r • w` is a `G`-equivariant
`ZMod n`-linear isomorphism `ZMod n ⊗_ℤ W ≃ W` for every representation `ρ` of `G` over
`ZMod n`. It is Mathlib's `TensorProduct.lidOfCompatibleSMul`, which applies because every element
of `ZMod n` is the image of an integer. -/
noncomputable def baseChangeRestrictScalarsIntEquiv (ρ : Representation (ZMod n) G W) :
    (baseChange (ZMod n) (ρ.restrictScalars ℤ)).Equiv ρ :=
  haveI : CompatibleSMul ℤ (ZMod n) (ZMod n) W :=
    .of_algebraMap_surjective _ _ ZMod.intCast_surjective
  .mk (TensorProduct.lidOfCompatibleSMul ℤ (ZMod n) W) fun g ↦ by
    ext w
    simp [TensorProduct.lidOfCompatibleSMul_tmul, baseChange_apply]

/-- The equivalence `ZMod n ⊗_ℤ W ≃ W` is the scalar multiplication on pure tensors. -/
@[simp]
theorem baseChangeRestrictScalarsIntEquiv_tmul (ρ : Representation (ZMod n) G W) (r : ZMod n)
    (w : W) : ρ.baseChangeRestrictScalarsIntEquiv (r ⊗ₜ w) = r • w := by
  rw [baseChangeRestrictScalarsIntEquiv, Equiv.mk_apply, TensorProduct.lidOfCompatibleSMul_tmul]

end Representation

/-! Source: `TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/LatticeDefect/ZMod.lean`. -/

open TensorProduct
open scoped MonoidAlgebra

variable {n : ℕ} {G : Type} [Monoid G] {W : Type} [AddCommGroup W] [Module (ZMod n) W]

namespace TauCeti

/-- **The reduction class of a `ZMod n`-representation is its class.** In `G₀(ZMod n[G])`,
the class of `ZMod n ⊗_ℤ W` is the class of the `ZMod n[G]`-module of `ρ`. -/
theorem reductionK0_restrictScalars [Module.Finite (ZMod n) W]
    (ρ : Representation (ZMod n) G W) :
    haveI : Module.Finite (ZMod n) (ZMod n ⊗[ℤ] W) :=
      Module.Finite.equiv (ρ.baseChangeRestrictScalarsIntEquiv).toLinearEquiv.symm
    haveI : Module.Finite (ZMod n)[G] ρ.asModule :=
      Module.Finite.of_restrictScalars_finite (ZMod n) (ZMod n)[G] _
    reductionK0 (ZMod n) (ρ.restrictScalars ℤ) =
      ExactK0.of (FGModuleCat.of (ZMod n)[G] ρ.asModule) := by
  have : Module.Finite (ZMod n) (ZMod n ⊗[ℤ] W) :=
    Module.Finite.equiv (ρ.baseChangeRestrictScalarsIntEquiv).toLinearEquiv.symm
  have : Module.Finite (ZMod n)[G] ρ.asModule :=
    Module.Finite.of_restrictScalars_finite (ZMod n) (ZMod n)[G] _
  have : Module.Finite (ZMod n)[G]
      (Representation.baseChange (ZMod n) (ρ.restrictScalars ℤ)).asModule :=
    Module.Finite.of_restrictScalars_finite (ZMod n) (ZMod n)[G] _
  rw [reductionK0_def]
  exact ExactK0.of_congr
    (Representation.asModuleLinearEquivOfEquiv (ρ.baseChangeRestrictScalarsIntEquiv)
      ).toFGModuleCatIso

end TauCeti

/-! Source: `TauCeti/NumberTheory/ClassFieldTheory/Local/EulerCharacteristic/PowerClasses.lean`. -/

open ValuativeRel
open scoped MonoidAlgebra

namespace TauCeti

/-! ### The class of the power-class representation -/

section LocalField

variable (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
  (ℓ : ℕ) [Fact ℓ.Prime]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [ValuativeExtension K L] [Module.Finite K L] in
/-- If `ℓ` is nonzero in the local field `L`, the quotient `Lˣ ⧸ (Lˣ)^ℓ`
is finite. -/
instance finite_additive_powerClassQuotient [NeZero (ℓ : L)] :
    Finite (Additive (powerClassQuotient Lˣ ℓ)) :=
  Finite.of_equiv _ (quotSMulTopPowerClassEquiv (G := Lˣ) ℓ).toEquiv

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [ValuativeExtension K L] [Module.Finite K L] in
/-- The class of the power-class representation is the reduction class of `Lˣ ⧸ ℓLˣ`. -/
private theorem exactK0_powerClassRepresentation_eq_reductionK0 [NeZero (ℓ : L)] :
    haveI : Module.Finite (ZMod ℓ)[Gal(L/K)]
        (powerClassRepresentation (K := K) (L := L) ℓ).asModule :=
      Module.Finite.of_restrictScalars_finite (ZMod ℓ) (ZMod ℓ)[Gal(L/K)] _
    ExactK0.of (FGModuleCat.of (ZMod ℓ)[Gal(L/K)]
        (powerClassRepresentation (K := K) (L := L) ℓ).asModule) =
      reductionK0 (ZMod ℓ)
        ((Representation.ofDistribMulAction ℤ (L ≃ₐ[K] L) (Additive Lˣ)).quotSMulTop ℓ) := by
  have : Module.Finite (ZMod ℓ)[Gal(L/K)]
      (powerClassRepresentation (K := K) (L := L) ℓ).asModule :=
    Module.Finite.of_restrictScalars_finite (ZMod ℓ) (ZMod ℓ)[Gal(L/K)] _
  have : Module.Finite (ZMod ℓ) (TensorProduct ℤ (ZMod ℓ) (Additive (powerClassQuotient Lˣ ℓ))) :=
    Module.Finite.equiv
      ((powerClassRepresentation (K := K) (L := L) ℓ).baseChangeRestrictScalarsIntEquiv
        ).toLinearEquiv.symm
  rw [← reductionK0_restrictScalars]
  exact (reductionK0_congr (ZMod ℓ) (quotSMulTopUnitsPowerClassRepresentationEquiv ℓ)).symm

/-- If `ℓ` is a unit of `𝒪[L]`, the power-class representation has class
`[𝔽_ℓ] + [μ_ℓ(L)]` in `G₀(𝔽_ℓ[Gal(L/K)])`. The first summand is the
class of the trivial line. -/
theorem exactK0_powerClassRepresentation_of_isUnit (hℓ : IsUnit (ℓ : 𝒪[L])) :
    haveI : NeZero (ℓ : L) := ⟨natCast_ne_zero_of_isUnit hℓ⟩
    haveI : Module.Finite (ZMod ℓ)[Gal(L/K)]
        (powerClassRepresentation (K := K) (L := L) ℓ).asModule :=
      Module.Finite.of_restrictScalars_finite (ZMod ℓ) (ZMod ℓ)[Gal(L/K)] _
    ExactK0.of (FGModuleCat.of (ZMod ℓ)[Gal(L/K)]
        (powerClassRepresentation (K := K) (L := L) ℓ).asModule) =
      permK0 (ZMod ℓ) (L ≃ₐ[K] L) PUnit + reductionK0 (ZMod ℓ)
        ((Representation.ofDistribMulAction ℤ (L ≃ₐ[K] L) (Additive Lˣ)).torsionBy ℓ) := by
  have : NeZero (ℓ : L) := ⟨natCast_ne_zero_of_isUnit hℓ⟩
  rw [exactK0_powerClassRepresentation_eq_reductionK0,
    reductionK0_quotSMulTop_units_of_isUnit K L (ZMod ℓ) ℓ hℓ]

/-- Let `L/K` be a finite Galois extension of finite extensions of `ℚ_p`.
The power-class representation has class
`[𝔽_p] + [μ_p(L)] + [K : ℚ_p] [𝔽_p[Gal(L/K)]]` in
`G₀(𝔽_p[Gal(L/K)])`. -/
theorem exactK0_powerClassRepresentation_eq_add_finrank_smul [FinitePadicExtension L ℓ]
    [FinitePadicExtension K ℓ] [IsGalois K L] :
    haveI : CharZero L := FinitePadicExtension.charZero L ℓ
    haveI : NeZero (ℓ : L) := ⟨Nat.cast_ne_zero.2 (NeZero.ne ℓ)⟩
    haveI : Module.Finite (ZMod ℓ)[Gal(L/K)]
        (powerClassRepresentation (K := K) (L := L) ℓ).asModule :=
      Module.Finite.of_restrictScalars_finite (ZMod ℓ) (ZMod ℓ)[Gal(L/K)] _
    ExactK0.of (FGModuleCat.of (ZMod ℓ)[Gal(L/K)]
        (powerClassRepresentation (K := K) (L := L) ℓ).asModule) =
      permK0 (ZMod ℓ) (L ≃ₐ[K] L) PUnit + reductionK0 (ZMod ℓ)
          ((Representation.ofDistribMulAction ℤ (L ≃ₐ[K] L) (Additive Lˣ)).torsionBy ℓ) +
        Module.finrank ℚ_[ℓ] K • permK0 (ZMod ℓ) (L ≃ₐ[K] L) (L ≃ₐ[K] L) := by
  have : CharZero L := FinitePadicExtension.charZero L ℓ
  have : NeZero (ℓ : L) := ⟨Nat.cast_ne_zero.2 (NeZero.ne ℓ)⟩
  rw [exactK0_powerClassRepresentation_eq_reductionK0,
    reductionK0_quotSMulTop_units_eq_add_finrank_smul K L (ZMod ℓ) ℓ]

end LocalField

end TauCeti
