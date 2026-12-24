/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import SectionConjecture.Ported.TauCeti.Lattice.Defect
import SectionConjecture.Ported.TauCeti.Artin.Permutation
import TauCeti.RepresentationTheory.Lattice
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Comparing integral and prime-adic representation lattices

Adapted from the indicated files in TauCetiProject/TauCeti at
commit `60d20a3f9e61779462285003ca03dae654693043`.
-/

noncomputable section

/-! Source: `TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/LatticeDefect/Lattice.lean`. -/

open scoped TensorProduct

namespace TauCeti

attribute [local instance high] Submodule.module Submodule.Quotient.module TensorProduct.instModule

universe u

section CommRing

variable (k G : Type u) [CommRing k] [Monoid G] (ℓ : ℕ)

/-- **The lattice defect of a lattice is its reduction class**: in characteristic `ℓ`, a `G`-module
`V` with `V ⧸ ℓV` finite and without `ℓ`-torsion has defect `[k ⊗_ℤ V]`. Since `ℓ = 0` in `k`, the
reduction of `V ⧸ ℓV` is that of `V` (`TauCeti.reductionK0_quotSMulTop`). -/
theorem latticeDefect_eq_reductionK0 [CharP k ℓ] (V : Type u) [AddCommGroup V]
    [DistribMulAction G V] [Finite (QuotSMulTop (ℓ : ℤ) V)]
    [Subsingleton (Submodule.torsionBy ℤ V ℓ)] :
    haveI := finite_baseChange_of_finite_quotSMulTop k ℓ V
    latticeDefect k G ℓ V = reductionK0 k (Representation.ofDistribMulAction ℤ G V) := by
  have := AddMonoid.FG.to_moduleFinite_int (G := QuotSMulTop (ℓ : ℤ) V)
  let ρ := Representation.ofDistribMulAction ℤ G V
  rw [latticeDefect_def, reductionK0_eq_zero_of_subsingleton k (ρ.torsionBy ℓ), sub_zero,
    reductionK0_quotSMulTop k ℓ]

/-- **Lattices with equivalent rationalizations have the same reduction class** in
characteristic `ℓ`: for finitely generated torsion-free `G`-modules `V` and `W` with
`ℚ ⊗_ℤ V ≅ ℚ ⊗_ℤ W`, the classes `[k ⊗_ℤ V]` and `[k ⊗_ℤ W]` agree. The reductions themselves need
not be isomorphic. -/
theorem reductionK0_eq_of_nonempty_equiv_baseChange_rat_of_charP
    [Fact ℓ.Prime] [CharP k ℓ] (V W : Type u)
    [AddCommGroup V] [DistribMulAction G V] [Module.Finite ℤ V] [Module.IsTorsionFree ℤ V]
    [AddCommGroup W] [DistribMulAction G W] [Module.Finite ℤ W] [Module.IsTorsionFree ℤ W]
    (h : Nonempty ((Representation.baseChange ℚ (Representation.ofDistribMulAction ℤ G V)).Equiv
      (Representation.baseChange ℚ (Representation.ofDistribMulAction ℤ G W)))) :
    reductionK0 k (Representation.ofDistribMulAction ℤ G V) =
      reductionK0 k (Representation.ofDistribMulAction ℤ G W) := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  obtain ⟨g, hf, hfin⟩ := exists_injective_finite_quotient_range_of_nonempty_equiv h
  have : Finite (W ⧸ (g : V →+ W).range) := hfin
  have : (g : V →+ W).range.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
  rw [← latticeDefect_eq_reductionK0 k G ℓ V, ← latticeDefect_eq_reductionK0 k G ℓ W]
  exact latticeDefect_eq_of_finiteIndex k G ℓ g hf

section Permutation

attribute [local instance] Finsupp.comapSMul Finsupp.comapMulAction Finsupp.comapDistribMulAction
  comapSMulCommClass

/-- **The reduction class of a permutation lattice** `ℤ[X] = X →₀ ℤ`, on which `G` acts by
pushing the support forward (`Finsupp.comapDistribMulAction`), is the permutation class `[k[X]]`. -/
theorem reductionK0_finsupp_int (X : Type u) [MulAction G X] [Finite X] :
    reductionK0 k (Representation.ofDistribMulAction ℤ G (X →₀ ℤ)) = permK0 k G X := by
  rw [reductionK0_def, permK0_eq_of_equiv k X _ (baseChangeComapEquiv ℤ k G X).symm]

/-- **The lattice defect of a permutation lattice** `ℤ[X] = X →₀ ℤ`, on which `G` acts by pushing
the support forward (`Finsupp.comapDistribMulAction`), is the permutation class `[k[X]]` in
characteristic `ℓ ≠ 0`. -/
theorem latticeDefect_finsupp_int [CharP k ℓ] [NeZero ℓ] (X : Type u) [MulAction G X] [Finite X] :
    latticeDefect k G ℓ (X →₀ ℤ) = permK0 k G X := by
  rw [latticeDefect_eq_reductionK0, reductionK0_finsupp_int]

end Permutation

end CommRing

end TauCeti

/-! Source: `TauCeti/NumberTheory/Padics/FreeModuleReduction.lean`. -/

namespace PadicInt

open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {X : Type*}

/-- Every element of `ℤ_p[X] = X →₀ ℤ_[p]` lies in the integral lattice `ℤ[X]` modulo `p`: every
`p`-adic integer is congruent to an integer modulo `p`. -/
theorem exists_finsupp_eq_mapRange_intCast_add (v : X →₀ ℤ_[p]) :
    ∃ w : X →₀ ℤ, ∃ y : X →₀ ℤ_[p],
      v = Finsupp.mapRange.addMonoidHom (Int.castAddHom ℤ_[p]) w + (p : ℤ) • y := by
  classical
  have h (a : ℤ_[p]) : ∃ n : ℤ, ∃ z, a = n + p * z := by
    obtain ⟨n, -, hn⟩ := PadicInt.exists_mem_range a
    rw [PadicInt.maximalIdeal_eq_span_p (p := p)] at hn
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hn
    exact ⟨n, z, by push_cast; linear_combination -hz⟩
  choose n z hz using h
  -- choose the decomposition `0 = 0 + p • 0` at `0`, so that both parts are finitely supported
  refine ⟨v.mapRange (fun a ↦ if a = 0 then 0 else n a) (by simp),
    v.mapRange (fun a ↦ if a = 0 then 0 else z a) (by simp), Finsupp.ext fun x ↦ ?_⟩
  by_cases hx : v x = 0
  · simp [hx]
  · simpa [hx] using hz (v x)

/-- An element of `ℤ_p[X] = X →₀ ℤ_[p]` whose `p`-fold lies in the integral lattice `ℤ[X]` lies
in `ℤ[X]` itself: if `p a = n` for an integer `n`, then `‖n‖ < 1`, so `p ∣ n` and `a = n / p`. -/
theorem mem_range_finsupp_mapRange_intCast_of_smul_mem {v : X →₀ ℤ_[p]}
    (h : (p : ℤ) • v ∈ (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℤ_[p])).range) :
    v ∈ (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℤ_[p])).range := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w.mapRange (· / (p : ℤ)) (Int.zero_ediv _), Finsupp.ext fun x ↦ ?_⟩
  have hx : (p : ℤ_[p]) * v x = w x := by
    have := DFunLike.congr_fun hw x
    simp only [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply,
      Int.coe_castAddHom] at this
    rw [this, Finsupp.smul_apply, zsmul_eq_mul, Int.cast_natCast]
  obtain ⟨m, hm⟩ := (PadicInt.norm_int_lt_one_iff_dvd (w x)).mp <|
    (PadicInt.norm_lt_one_iff_dvd _).mpr ⟨v x, hx.symm⟩
  have hp : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply, Int.coe_castAddHom, hm,
    Int.mul_ediv_cancel_left _ hp]
  refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) ?_
  rw [hx, hm]
  push_cast
  ring

end PadicInt

/-! Source: `TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/LatticeDefect/PadicInt.lean`. -/

open Function
open scoped Pointwise

namespace TauCeti

attribute [local instance] Finsupp.comapSMul Finsupp.comapMulAction Finsupp.comapDistribMulAction

variable (p : ℕ) [Fact p.Prime]

variable {X : Type}

/-- The inclusion `ℤ[X] → ℤ_p[X]` of finitely supported functions. -/
private noncomputable abbrev finsuppIntCast : (X →₀ ℤ) →+ (X →₀ ℤ_[p]) :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom ℤ_[p])

variable [Finite X]

/-- The reduction `ℤ_p[X] ⧸ p` of the `p`-adic permutation lattice is finite: it is the image of
`ℤ[X] ⧸ p`. -/
instance finite_quotSMulTop_finsupp_padicInt : Finite (QuotSMulTop (p : ℤ) (X →₀ ℤ_[p])) :=
  Finite.of_surjective (QuotSMulTop.map (p : ℤ) (finsuppIntCast p (X := X)).toIntLinearMap)
    fun v ↦ Submodule.Quotient.induction_on _ v fun v ↦ by
      obtain ⟨w, y, rfl⟩ := PadicInt.exists_finsupp_eq_mapRange_intCast_add v
      refine ⟨Submodule.Quotient.mk w, (Submodule.Quotient.eq _).mpr ?_⟩
      -- `QuotSMulTop.map` is `Submodule.mapQ`, which sends the class of `w` to that of its image
      change finsuppIntCast p w - (finsuppIntCast p w + (p : ℤ) • y) ∈ _
      rw [sub_add_cancel_left]
      exact neg_mem (Submodule.smul_mem_pointwise_smul _ _ _ trivial)

variable (k G : Type) [CommRing k] [CharP k p] [Group G] [MulAction G X]

/-- **The lattice defect of a `p`-adic permutation lattice** `ℤ_p[X] = X →₀ ℤ_[p]`, on which `G`
acts by pushing the support forward, is the permutation class `[k[X]]` in characteristic `p`: the
inclusion `ℤ[X] ⊆ ℤ_p[X]` has a uniquely `p`-divisible cokernel, so `ℤ_p[X]` has the defect of
`ℤ[X]`. -/
theorem latticeDefect_finsupp_padicInt : latticeDefect k G p (X →₀ ℤ_[p]) = permK0 k G X := by
  rw [← latticeDefect_finsupp_int k G p X]
  let f : (X →₀ ℤ) →+[G] (X →₀ ℤ_[p]) :=
    { finsuppIntCast p with map_smul' g f := by ext x; simp [Finsupp.comapSMul_apply] }
  refine (latticeDefect_eq_of_bijective_zsmul_quotient k G p f (fun a b h ↦ Finsupp.ext fun x ↦
    Int.cast_injective (DFunLike.congr_fun h x)) ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩).symm
  · induction x using QuotientAddGroup.induction_on with | H a => ?_
    induction y using QuotientAddGroup.induction_on with | H b => ?_
    dsimp only at hxy
    rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq] at hxy
    rw [QuotientAddGroup.eq]
    refine PadicInt.mem_range_finsupp_mapRange_intCast_of_smul_mem ?_
    rwa [smul_add, smul_neg]
  · induction x using QuotientAddGroup.induction_on with | H v => ?_
    obtain ⟨w, y, rfl⟩ := PadicInt.exists_finsupp_eq_mapRange_intCast_add v
    refine ⟨y, ?_⟩
    dsimp only
    rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq]
    refine ⟨w, ?_⟩
    -- `f` is `finsuppIntCast p` with its equivariance recorded
    change finsuppIntCast p w = -((p : ℤ) • y) + (finsuppIntCast p w + (p : ℤ) • y)
    abel

end TauCeti
