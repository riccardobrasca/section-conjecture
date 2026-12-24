/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import SectionConjecture.Ported.TauCeti.Lattice.Exact
import SectionConjecture.Ported.TauCeti.Lattice.Reduction
import TauCeti.Algebra.GroupAction.QuotientAddGroup
import TauCeti.Algebra.Module.Torsion.Tensor
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Lattice defect and reduction modulo a prime

Adapted from the indicated files in TauCetiProject/TauCeti at
commit `60d20a3f9e61779462285003ca03dae654693043`.
-/

noncomputable section

/-! Source: `TauCeti/Algebra/Module/Torsion/Basic.lean`. -/

namespace Submodule

/-- The `a`-torsion submodule is zero exactly when multiplication by `a` is injective. -/
theorem subsingleton_torsionBy_iff_smul_right_injective {R M : Type*} [CommSemiring R]
    [AddCommGroup M] [Module R M] {a : R} :
    Subsingleton (torsionBy R M a) ↔ Function.Injective (a • · : M → M) := by
  -- `torsionBy R M a` is defined as the kernel of `DistribSMul.toLinearMap R M a`, i.e. of `a • ·`.
  rw [subsingleton_iff_eq_bot, torsionBy, LinearMap.ker_eq_bot']
  exact (injective_iff_map_eq_zero (DistribSMul.toLinearMap R M a)).symm

end Submodule

/-! Source: `TauCeti/RingTheory/QuotSMulTop.lean`. -/

namespace QuotSMulTop

open Function
open scoped Pointwise

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- `M ⧸ x M` is trivial exactly when multiplication by `x` on `M` is surjective. -/
theorem subsingleton_iff_smul_right_surjective {x : R} :
    Subsingleton (QuotSMulTop x M) ↔ Surjective (x • · : M → M) := by
  -- `x • ⊤` is the image of `⊤` under `DistribSMul.toLinearMap R M x`, i.e. the range of `x • ·`.
  rw [Submodule.Quotient.subsingleton_iff, Submodule.pointwise_smul_def, ← LinearMap.range_eq_map,
    LinearMap.range_eq_top]
  rfl

end QuotSMulTop

/-! Source: `TauCeti/Algebra/Module/Torsion/Int.lean`. -/

namespace TauCeti

variable (n : ℤ) [NeZero n] (M : Type*) [AddCommGroup M]

/-- A torsion-free abelian group, such as `ℤ`, has no nonzero `n`-torsion for `n ≠ 0`. -/
instance subsingleton_torsionBy_int [Module.IsTorsionFree ℤ M] :
    Subsingleton (Submodule.torsionBy ℤ M n) :=
  Submodule.subsingleton_iff_eq_bot.mpr <|
    (isSMulRegular_iff_torsionBy_eq_bot M n).mp (.of_ne_zero (NeZero.ne n))

/-- The reduction `M ⧸ nM` of a finitely generated abelian group, such as `ℤ ⧸ nℤ`, is finite for
`n ≠ 0`. -/
instance finite_quotSMulTop_int [Module.Finite ℤ M] : Finite (QuotSMulTop n M) :=
  Module.finite_of_fg_torsion _ fun x ↦
    ⟨⟨n, mem_nonZeroDivisors_of_ne_zero (NeZero.ne n)⟩,
      Module.mem_annihilator.mp (QuotSMulTop.mem_annihilator M n) x⟩

end TauCeti

/-! Source: `TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/LatticeDefect/Basic.lean`. -/

namespace TauCeti

open Function TensorProduct
open _root_.Representation (IntertwiningMap)
open scoped MonoidAlgebra

-- The `ℤ`-module structures on submodules, quotients and tensor products agree with the canonical
-- one of an abelian group, but not definitionally; prefer the structural ones, as the torsion and
-- reduction representations do.
attribute [local instance high] Submodule.module Submodule.Quotient.module TensorProduct.instModule

universe u

variable (k : Type u) [CommRing k] {G : Type u} [Monoid G]

/-- **The reduction of `W ⧸ ℓW` is that of `W`** in characteristic `ℓ`: the reduction classes of
`ρ.quotSMulTop ℓ` and of `ρ` agree. Here `k ⊗_ℤ W` is finitely generated over `k` as soon as
`k ⊗_ℤ (W ⧸ ℓW)` is, even when `W` is not. -/
theorem reductionK0_quotSMulTop (ℓ : ℕ) [CharP k ℓ] {W : Type u} [AddCommGroup W] [Module ℤ W]
    [Module.Finite k (k ⊗[ℤ] QuotSMulTop (ℓ : ℤ) W)] (ρ : Representation ℤ G W) :
    haveI : Module.Finite k (k ⊗[ℤ] W) :=
      Module.Finite.equiv
        (ρ.baseChangeQuotSMulTopEquiv (A := k) (r := (ℓ : ℤ)) (by simp)).symm.toLinearEquiv
    reductionK0 k (ρ.quotSMulTop ℓ) = reductionK0 k ρ :=
  haveI : Module.Finite k (k ⊗[ℤ] W) :=
    Module.Finite.equiv
      (ρ.baseChangeQuotSMulTopEquiv (A := k) (r := (ℓ : ℤ)) (by simp)).symm.toLinearEquiv
  reductionK0_congr_baseChange k (ρ.baseChangeQuotSMulTopEquiv (by simp)).symm

/-! ### The six-term sequence of reductions -/

section SixTerm

variable {W W' : Type u} [AddCommGroup W] [Module ℤ W] [AddCommGroup W'] [Module ℤ W']

/-- The module `k ⊗_ℤ W` of the reduction of a representation `ρ` on `W`. -/
private abbrev reductionModule (ρ : Representation ℤ G W) : Type u :=
  (Representation.baseChange k ρ).asModule

/-- The `k[G]`-linear map between the reductions induced by an intertwining map. -/
private noncomputable abbrev reductionLinearMap {ρ : Representation ℤ G W}
    {σ : Representation ℤ G W'} (f : IntertwiningMap ρ σ) :
    reductionModule k ρ →ₗ[k[G]] reductionModule k σ :=
  IntertwiningMap.equivLinearMapAsModule _ _ (f.baseChange k)

variable (ℓ : ℕ) [Fact ℓ.Prime] {V₁ V₂ V₃ : Type u} [AddCommGroup V₁] [Module ℤ V₁]
  [AddCommGroup V₂] [Module ℤ V₂] [AddCommGroup V₃] [Module ℤ V₃] {ρ₁ : Representation ℤ G V₁}
  {ρ₂ : Representation ℤ G V₂} {ρ₃ : Representation ℤ G V₃} {f : IntertwiningMap ρ₁ ρ₂}
  {g : IntertwiningMap ρ₂ ρ₃}

/-- The sums of the odd and even reduction classes agree in the six-term
sequence obtained from a short exact sequence by taking `ℓ`-torsion and
reduction modulo `ℓ`. For prime `ℓ`, the six terms are vector spaces over
`𝔽_ℓ`. Their exact sequence splits as vector spaces, so it remains exact
after tensoring with `k`. -/
private theorem reductionK0_six_term (hfg : Exact f g) (hf : Injective f) (hg : Surjective g)
    [Module.Finite ℤ (Submodule.torsionBy ℤ V₁ ℓ)] [Module.Finite ℤ (Submodule.torsionBy ℤ V₂ ℓ)]
    [Module.Finite ℤ (Submodule.torsionBy ℤ V₃ ℓ)] [Module.Finite ℤ (QuotSMulTop (ℓ : ℤ) V₁)]
    [Module.Finite ℤ (QuotSMulTop (ℓ : ℤ) V₂)] [Module.Finite ℤ (QuotSMulTop (ℓ : ℤ) V₃)] :
    reductionK0 k (ρ₁.torsionBy ℓ) + reductionK0 k (ρ₃.torsionBy ℓ) +
        reductionK0 k (ρ₂.quotSMulTop ℓ) =
      reductionK0 k (ρ₂.torsionBy ℓ) + reductionK0 k (ρ₁.quotSMulTop ℓ) +
        reductionK0 k (ρ₃.quotSMulTop ℓ) := by
  have htors {M : Type u} [AddCommGroup M] [Module ℤ M] :
      Module.IsTorsionBy ℤ (Submodule.torsionBy ℤ M ℓ) (ℓ : ℤ) :=
    Submodule.torsionBy_isTorsionBy _
  -- Exactness of each of the five reduced maps, from the tensored snake sequence.
  have h₁ : Injective (reductionLinearMap k (f.torsionBy ℓ)) := by
    rw [IntertwiningMap.coe_equivLinearMapAsModule_baseChange,
      IntertwiningMap.toLinearMap_torsionBy]
    exact LinearMap.lTensor_injective_of_isTorsionBy k _ ℓ (injective_torsionByMap hf) htors
  have h₁₂ : Exact (reductionLinearMap k (f.torsionBy ℓ))
      (reductionLinearMap k (g.torsionBy ℓ)) := by
    rw [IntertwiningMap.coe_equivLinearMapAsModule_baseChange,
      IntertwiningMap.coe_equivLinearMapAsModule_baseChange,
      IntertwiningMap.toLinearMap_torsionBy, IntertwiningMap.toLinearMap_torsionBy]
    exact lTensor_exact_of_isTorsionBy k ℓ (exact_torsionByMap hfg hf) htors
  have h₂₃ : Exact (reductionLinearMap k (g.torsionBy ℓ))
      (reductionLinearMap k (IntertwiningMap.torsionByδ (ℓ : ℤ) hfg hf hg)) := by
    rw [IntertwiningMap.coe_equivLinearMapAsModule_baseChange,
      IntertwiningMap.coe_equivLinearMapAsModule_baseChange,
      IntertwiningMap.toLinearMap_torsionBy, IntertwiningMap.toLinearMap_torsionByδ]
    exact lTensor_exact_torsionByMap_torsionByδ k ℓ hfg hf hg
  have h₃₄ : Exact (reductionLinearMap k (IntertwiningMap.torsionByδ (ℓ : ℤ) hfg hf hg))
      (reductionLinearMap k (f.quotSMulTop ℓ)) := by
    rw [IntertwiningMap.coe_equivLinearMapAsModule_baseChange,
      IntertwiningMap.coe_equivLinearMapAsModule_baseChange,
      IntertwiningMap.toLinearMap_torsionByδ, IntertwiningMap.toLinearMap_quotSMulTop]
    exact lTensor_exact_torsionByδ_quotSMulTop_map k ℓ hfg hf hg
  have h₄₅ : Exact (reductionLinearMap k (f.quotSMulTop ℓ))
      (reductionLinearMap k (g.quotSMulTop ℓ)) := by
    rw [IntertwiningMap.coe_equivLinearMapAsModule_baseChange,
      IntertwiningMap.coe_equivLinearMapAsModule_baseChange,
      IntertwiningMap.toLinearMap_quotSMulTop, IntertwiningMap.toLinearMap_quotSMulTop]
    exact lTensor_exact k (QuotSMulTop.map_exact _ hfg hg) (QuotSMulTop.map_surjective _ hg)
  have h₅ : Surjective (reductionLinearMap k (g.quotSMulTop ℓ)) := by
    rw [IntertwiningMap.coe_equivLinearMapAsModule_baseChange,
      IntertwiningMap.toLinearMap_quotSMulTop]
    exact LinearMap.lTensor_surjective k (QuotSMulTop.map_surjective _ hg)
  -- The module types are given explicitly: the instances of `Representation.asModule` used by
  -- `reductionLinearMap` differ syntactically from those `FGModuleCat.of` asks for.
  have {W : Type u} [AddCommGroup W] [Module ℤ W] [Module.Finite ℤ W]
      (ρ : Representation ℤ G W) : Module.Finite k[G] (reductionModule k ρ) :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  simp only [reductionK0_def]
  exact exactK0_add_add_eq_add_add_of_exact (R := k[G])
    (M₁ := reductionModule k (ρ₁.torsionBy ℓ)) (M₂ := reductionModule k (ρ₂.torsionBy ℓ))
    (M₃ := reductionModule k (ρ₃.torsionBy ℓ)) (M₄ := reductionModule k (ρ₁.quotSMulTop ℓ))
    (M₅ := reductionModule k (ρ₂.quotSMulTop ℓ)) (M₆ := reductionModule k (ρ₃.quotSMulTop ℓ))
    h₁ h₁₂ h₂₃ h₃₄ h₄₅ h₅

end SixTerm

/-! ### The lattice defect -/

section Defect

variable (G) (ℓ : ℕ)

/-- **The lattice defect** `[k ⊗_ℤ (V ⧸ ℓV)] - [k ⊗_ℤ V[ℓ]]` of a `G`-module `V` with `V ⧸ ℓV`
and `V[ℓ]` finite, in `G₀(k[G])`. At `k = 𝔽_ℓ` it is `[V ⧸ ℓV] - [V[ℓ]]`; it is additive in short
exact sequences (`TauCeti.latticeDefect_add_of_exact`). -/
noncomputable def latticeDefect (V : Type u) [AddCommGroup V] [DistribMulAction G V]
    [Finite (QuotSMulTop (ℓ : ℤ) V)] [Finite (Submodule.torsionBy ℤ V ℓ)] :
    ExactK0 (finiteModulesExactStructure k[G]) :=
  haveI := AddMonoid.FG.to_moduleFinite_int (G := QuotSMulTop (ℓ : ℤ) V)
  haveI := AddMonoid.FG.to_moduleFinite_int (G := Submodule.torsionBy ℤ V ℓ)
  reductionK0 k ((Representation.ofDistribMulAction ℤ G V).quotSMulTop ℓ) -
    reductionK0 k ((Representation.ofDistribMulAction ℤ G V).torsionBy ℓ)

/-- The lattice defect is the difference of the reduction classes of `V ⧸ ℓV` and of `V[ℓ]`. -/
theorem latticeDefect_def (V : Type u) [AddCommGroup V] [DistribMulAction G V]
    [Finite (QuotSMulTop (ℓ : ℤ) V)] [Finite (Submodule.torsionBy ℤ V ℓ)] :
    haveI := AddMonoid.FG.to_moduleFinite_int (G := QuotSMulTop (ℓ : ℤ) V)
    haveI := AddMonoid.FG.to_moduleFinite_int (G := Submodule.torsionBy ℤ V ℓ)
    latticeDefect k G ℓ V =
      reductionK0 k ((Representation.ofDistribMulAction ℤ G V).quotSMulTop ℓ) -
        reductionK0 k ((Representation.ofDistribMulAction ℤ G V).torsionBy ℓ) :=
  (rfl)

/-- **Additivity of the lattice defect** (Neukirch–Schmidt–Wingberg (7.3.3)): for a short exact
sequence `0 → A → B → C → 0` of `G`-modules whose reductions modulo `ℓ` and `ℓ`-torsion are finite,
the defect of `B` is the sum of the defects of `A` and `C`. -/
theorem latticeDefect_add_of_exact [Fact ℓ.Prime] {A B C : Type u} [AddCommGroup A]
    [DistribMulAction G A] [AddCommGroup B] [DistribMulAction G B] [AddCommGroup C]
    [DistribMulAction G C] (f : A →+[G] B) (g : B →+[G] C) (hf : Injective f)
    (hfg : Exact f g) (hg : Surjective g)
    [Finite (QuotSMulTop (ℓ : ℤ) A)] [Finite (Submodule.torsionBy ℤ A ℓ)]
    [Finite (QuotSMulTop (ℓ : ℤ) B)] [Finite (Submodule.torsionBy ℤ B ℓ)]
    [Finite (QuotSMulTop (ℓ : ℤ) C)] [Finite (Submodule.torsionBy ℤ C ℓ)] :
    latticeDefect k G ℓ B = latticeDefect k G ℓ A + latticeDefect k G ℓ C := by
  have := AddMonoid.FG.to_moduleFinite_int (G := QuotSMulTop (ℓ : ℤ) A)
  have := AddMonoid.FG.to_moduleFinite_int (G := Submodule.torsionBy ℤ A ℓ)
  have := AddMonoid.FG.to_moduleFinite_int (G := QuotSMulTop (ℓ : ℤ) B)
  have := AddMonoid.FG.to_moduleFinite_int (G := Submodule.torsionBy ℤ B ℓ)
  have := AddMonoid.FG.to_moduleFinite_int (G := QuotSMulTop (ℓ : ℤ) C)
  have := AddMonoid.FG.to_moduleFinite_int (G := Submodule.torsionBy ℤ C ℓ)
  have key := reductionK0_six_term k ℓ (f := f.toIntertwiningMap)
    (g := g.toIntertwiningMap)
    (by simpa only [DistribMulActionHom.coe_toIntertwiningMap] using hfg)
    (by simpa only [DistribMulActionHom.coe_toIntertwiningMap] using hf)
    (by simpa only [DistribMulActionHom.coe_toIntertwiningMap] using hg)
  rw [latticeDefect_def, latticeDefect_def, latticeDefect_def]
  linear_combination (norm := abel) key

end Defect

end TauCeti

/-! Source: `TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/LatticeDefect/Finite.lean`. -/

namespace TauCeti

open Function
open scoped MonoidAlgebra Pointwise

attribute [local instance high] Submodule.module Submodule.Quotient.module TensorProduct.instModule

universe u

variable (k G : Type u) [CommRing k] [Monoid G] (ℓ : ℕ)

/-- A module killed by `ℓ` has zero lattice defect: both its `ℓ`-torsion and its reduction
modulo `ℓ` are equivariantly isomorphic to the original module. -/
theorem latticeDefect_eq_zero_of_isTorsionBy (V : Type u) [AddCommGroup V]
    [DistribMulAction G V] [Finite V] (hV : Module.IsTorsionBy ℤ V (ℓ : ℤ)) :
    letI := Fintype.ofFinite V
    latticeDefect k G ℓ V = 0 := by
  let := Fintype.ofFinite V
  have := AddMonoid.FG.to_moduleFinite_int (G := V)
  let ρ := Representation.ofDistribMulAction ℤ G V
  have hbot : (ℓ : ℤ) • (⊤ : Submodule ℤ V) = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨y, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists x (ℓ : ℤ) ⊤).mp hx
    simpa using hV (x := y)
  let eQ : (ρ.quotSMulTop (ℓ : ℤ)).Equiv ρ :=
    { toLinearEquiv := ((ℓ : ℤ) • (⊤ : Submodule ℤ V)).quotEquivOfEqBot hbot
      isIntertwining' g := by
        ext x
        simp }
  let eT : (ρ.torsionBy (ℓ : ℤ)).Equiv ρ :=
    { toLinearEquiv := LinearEquiv.ofBijective (Submodule.torsionBy ℤ V (ℓ : ℤ)).subtype
        ⟨Subtype.coe_injective, fun x => ⟨⟨x, (Submodule.mem_torsionBy_iff _ _).mpr
          (hV (x := x))⟩, rfl⟩⟩
      isIntertwining' g := by
        ext x
        exact Representation.coe_torsionBy_apply ρ (ℓ : ℤ) g x }
  rw [latticeDefect_def, reductionK0_congr k eQ, reductionK0_congr k eT, sub_self]

/-- A module on which multiplication by `ℓ` is bijective has zero lattice defect: both its
reduction modulo `ℓ` and its `ℓ`-torsion vanish. Bijectivity alone makes both of them trivial,
hence finite, so no finiteness hypothesis is needed. -/
theorem latticeDefect_eq_zero_of_bijective_zsmul (V : Type u) [AddCommGroup V]
    [DistribMulAction G V] (hV : Bijective fun x : V => (ℓ : ℤ) • x) :
    haveI := QuotSMulTop.subsingleton_iff_smul_right_surjective.mpr hV.2
    haveI := Submodule.subsingleton_torsionBy_iff_smul_right_injective.mpr hV.1
    latticeDefect k G ℓ V = 0 := by
  have := QuotSMulTop.subsingleton_iff_smul_right_surjective.mpr hV.2
  have := Submodule.subsingleton_torsionBy_iff_smul_right_injective.mpr hV.1
  rw [latticeDefect_def]
  simp

/-- The non-injective step of `latticeDefect_eq_zero_of_finite`: if multiplication by `ℓ` is not
injective, the torsion kernel has zero defect and the image is strictly smaller, so the induction
hypothesis applies. -/
private theorem latticeDefect_eq_zero_of_not_injective_zsmul [Fact ℓ.Prime] {n : ℕ}
    (ih : ∀ m < n, ∀ (W : Type u) [AddCommGroup W] [DistribMulAction G W] [Finite W],
      Nat.card W = m → latticeDefect k G ℓ W = 0)
    (W : Type u) [AddCommGroup W] [DistribMulAction G W] [Finite W] (hn : Nat.card W = n)
    (hf : ¬ Injective fun x : W => (ℓ : ℤ) • x) :
    latticeDefect k G ℓ W = 0 := by
  classical
  let f : W →+[G] W := SMulCommClass.toDistribMulActionHom G W (ℓ : ℤ)
  -- The canonical integer-linear map has the same underlying function as `f`.
  let m := f.toAddMonoidHom.toIntLinearMap
  have hm (x : W) : m x = f x := rfl
  let T := Submodule.torsionBy ℤ W (ℓ : ℤ)
  let I := m.range
  let := Fintype.ofFinite T
  let := Fintype.ofFinite I
  -- Restrict the action to the kernel and image; Mathlib pulls back the action laws.
  let : SMul G T := ⟨fun g x => ⟨g • x, by
    rw [Submodule.mem_torsionBy_iff] at *
    rw [smul_comm, (Submodule.mem_torsionBy_iff _ _).mp x.property, smul_zero]⟩⟩
  let : DistribMulAction G T := Subtype.coe_injective.distribMulAction
    T.subtype.toAddMonoidHom (fun _ _ => rfl)
  let : SMul G I := ⟨fun g x => ⟨g • x, by
    obtain ⟨y, hy⟩ := x.property
    exact ⟨g • y, by simpa only [hm, map_smul f] using congrArg (g • ·) hy⟩⟩⟩
  let : DistribMulAction G I := Subtype.coe_injective.distribMulAction
    I.subtype.toAddMonoidHom (fun _ _ => rfl)
  let i : T →+[G] W :=
    { T.subtype.toAddMonoidHom with map_smul' := fun _ _ => rfl }
  let q : W →+[G] I :=
    { m.rangeRestrict.toAddMonoidHom with
      map_smul' := fun g x => Subtype.ext (map_smul f g x) }
  have hi : Injective i := Subtype.coe_injective
  have hq : Surjective q := m.surjective_rangeRestrict
  have hmker : m.ker = T := by
    ext x
    simp only [LinearMap.mem_ker, hm]
    rfl
  have hiq : Exact i q := LinearMap.exact_iff.mpr <| by
    rw [LinearMap.ker_rangeRestrict, Submodule.range_subtype, hmker]
  -- Noninjectivity forces a strict decrease, so the image satisfies the induction hypothesis.
  have hlt : Nat.card I < n := by
    rw [← hn]
    refine lt_of_le_of_ne (Nat.card_le_card_of_surjective q hq) ?_
    intro hcard
    apply hf
    intro x y hxy
    exact (hq.bijective_of_nat_card_le hcard.ge).1 (Subtype.ext hxy)
  have hT : latticeDefect k G ℓ T = 0 :=
    latticeDefect_eq_zero_of_isTorsionBy k G ℓ T
      (Submodule.torsionBy_isTorsionBy _)
  rw [latticeDefect_add_of_exact k G ℓ i q hi hiq hq, hT,
    ih (Nat.card I) hlt I rfl, zero_add]

/- The argument uses multiplication by a prime `ℓ`. Its kernel is killed by `ℓ` and therefore has
zero defect. If multiplication is injective, finiteness makes it bijective, so both reduction
and torsion vanish. Otherwise its image has smaller cardinality, and additivity reduces the
claim to that image. -/

/-- A finite module has zero lattice defect in the exact Grothendieck group. The torsion and
reduction representations have the same class; no equivariant isomorphism is asserted. -/
@[simp]
theorem latticeDefect_eq_zero_of_finite [Fact ℓ.Prime] (V : Type u) [AddCommGroup V]
    [DistribMulAction G V] [Finite V] :
    letI := Fintype.ofFinite V
    latticeDefect k G ℓ V = 0 := by
  classical
  suffices H : ∀ n (W : Type u) [AddCommGroup W] [DistribMulAction G W] [Finite W],
      Nat.card W = n → latticeDefect k G ℓ W = 0 from H _ V rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ _ hn
    let f : W →+[G] W := SMulCommClass.toDistribMulActionHom G W (ℓ : ℤ)
    by_cases hf : Injective f
    · exact latticeDefect_eq_zero_of_bijective_zsmul k G ℓ W
        ⟨hf, Finite.injective_iff_surjective.mp hf⟩
    · exact latticeDefect_eq_zero_of_not_injective_zsmul k G ℓ ih W hn hf

/-- An inclusion with finite cokernel preserves the lattice defect. The short exact sequence is
given by equivariant maps, so neither its source nor its middle term needs to be finite. -/
theorem latticeDefect_eq_of_exact_of_finite [Fact ℓ.Prime] {A B C : Type u}
    [AddCommGroup A] [DistribMulAction G A] [AddCommGroup B] [DistribMulAction G B]
    [AddCommGroup C] [DistribMulAction G C] [Finite C]
    (f : A →+[G] B) (g : B →+[G] C) (hf : Injective f) (hfg : Exact f g) (hg : Surjective g)
    [Finite (QuotSMulTop (ℓ : ℤ) A)] [Finite (Submodule.torsionBy ℤ A ℓ)]
    [Finite (QuotSMulTop (ℓ : ℤ) B)] [Finite (Submodule.torsionBy ℤ B ℓ)] :
    latticeDefect k G ℓ A = latticeDefect k G ℓ B := by
  let := Fintype.ofFinite C
  rw [latticeDefect_add_of_exact k G ℓ f g hf hfg hg,
    latticeDefect_eq_zero_of_finite k G ℓ C, add_zero]

/-- **Finite index preserves the lattice defect**: an injective equivariant map whose image has
finite index does not change the defect. The cokernel is the quotient by the image, with the
induced action. -/
theorem latticeDefect_eq_of_finiteIndex [Fact ℓ.Prime] {W V : Type u} [AddCommGroup W]
    [DistribMulAction G W] [AddCommGroup V] [DistribMulAction G V] (f : W →+[G] V)
    (hf : Injective f) [(f : W →+ V).range.FiniteIndex]
    [Finite (QuotSMulTop (ℓ : ℤ) W)] [Finite (Submodule.torsionBy ℤ W ℓ)]
    [Finite (QuotSMulTop (ℓ : ℤ) V)] [Finite (Submodule.torsionBy ℤ V ℓ)] :
    latticeDefect k G ℓ W = latticeDefect k G ℓ V := by
  set N := (f : W →+ V).range
  have hN : ∀ g : G, ∀ x ∈ N, g • x ∈ N := by
    rintro g _ ⟨w, rfl⟩
    exact ⟨g • w, map_smul f g w⟩
  let := N.quotientDistribMulAction hN
  let q : V →+[G] V ⧸ N :=
    { QuotientAddGroup.mk' N with
      map_smul' := fun g x ↦ N.quotientDistribMulAction_smul_mk hN g x }
  have : Finite (V ⧸ N) := AddSubgroup.finite_quotient_of_finiteIndex
  exact latticeDefect_eq_of_exact_of_finite k G ℓ f q hf (fun x ↦ QuotientAddGroup.eq_zero_iff x)
    (QuotientAddGroup.mk'_surjective N)

/-- **A uniquely `ℓ`-divisible cokernel preserves the lattice defect**: an injective equivariant
map whose cokernel is uniquely `ℓ`-divisible does not change the defect. The cokernel, which need
not be finite, has zero defect (`TauCeti.latticeDefect_eq_zero_of_bijective_zsmul`). -/
theorem latticeDefect_eq_of_bijective_zsmul_quotient [Fact ℓ.Prime] {W V : Type u}
    [AddCommGroup W] [DistribMulAction G W] [AddCommGroup V] [DistribMulAction G V]
    (f : W →+[G] V) (hf : Injective f)
    (h : Bijective fun x : V ⧸ (f : W →+ V).range ↦ (ℓ : ℤ) • x)
    [Finite (QuotSMulTop (ℓ : ℤ) W)] [Finite (Submodule.torsionBy ℤ W ℓ)]
    [Finite (QuotSMulTop (ℓ : ℤ) V)] [Finite (Submodule.torsionBy ℤ V ℓ)] :
    latticeDefect k G ℓ W = latticeDefect k G ℓ V := by
  set N := (f : W →+ V).range
  have hN : ∀ g : G, ∀ x ∈ N, g • x ∈ N := by
    rintro g _ ⟨w, rfl⟩
    exact ⟨g • w, map_smul f g w⟩
  let := N.quotientDistribMulAction hN
  let q : V →+[G] V ⧸ N :=
    { QuotientAddGroup.mk' N with
      map_smul' := fun g x ↦ N.quotientDistribMulAction_smul_mk hN g x }
  have := QuotSMulTop.subsingleton_iff_smul_right_surjective.mpr h.2
  have := Submodule.subsingleton_torsionBy_iff_smul_right_injective.mpr h.1
  rw [latticeDefect_add_of_exact k G ℓ f q hf (fun x ↦ QuotientAddGroup.eq_zero_iff x)
    (QuotientAddGroup.mk'_surjective N), latticeDefect_eq_zero_of_bijective_zsmul k G ℓ _ h,
    add_zero]

end TauCeti
