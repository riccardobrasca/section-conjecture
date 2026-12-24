/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Exact relations for classes of finitely generated modules

Ported from `TauCeti/Algebra/Category/ModuleCat/CartanMap/Basic.lean`
at TauCetiProject/TauCeti commit `60d20a3f9e61779462285003ca03dae654693043`.
-/

namespace TauCeti

open CategoryTheory

universe u v

variable (R : Type u) [Ring R]

/-- **The class of a product of finitely generated modules** is the sum of the classes: the
inclusion of `M` and projection onto `N` give a short exact sequence. -/
@[simp]
theorem exactK0_fgModuleCat_prod (M N : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] :
    (ExactK0.of (FGModuleCat.of R (M × N)) : ExactK0 (finiteModulesExactStructure R)) =
      ExactK0.of (FGModuleCat.of R M) + ExactK0.of (FGModuleCat.of R N) := by
  let S : ShortComplex (FGModuleCat.{u} R) :=
    ShortComplex.mk (FGModuleCat.ofHom (LinearMap.inl R M N))
      (FGModuleCat.ofHom (LinearMap.snd R M N)) (by ext x; rfl)
  have hS : (finiteModulesExactStructure R).Conflation S :=
    (finiteModulesExactStructure_conflation_iff R S).mpr <|
      ModuleCat.shortComplex_shortExact _
        (LinearMap.exact_iff.mpr (LinearMap.ker_snd R M N))
        LinearMap.inl_injective LinearMap.snd_surjective
  exact ExactK0.of_conflation hS

/-- **The class of the middle term of an exact pair.** If `M → N → P` is exact at `N`, with `M`
and `N` finitely generated, then `[N]` is the sum of the classes of the images of the two maps in
`G₀(mod R)`: `0 → range f → N → range g → 0` is a short exact sequence of finitely generated
modules. Telescoping this along a longer exact sequence with zero ends makes its alternating sum of
classes vanish. -/
theorem exactK0_of_eq_range_add_range {M : Type v} {N P : Type u} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [AddCommGroup N] [Module R N] [Module.Finite R N] [AddCommGroup P]
    [Module R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P} (hfg : Function.Exact f g) :
    (ExactK0.of (FGModuleCat.of R N) : ExactK0 (finiteModulesExactStructure R)) =
      ExactK0.of (FGModuleCat.of R (LinearMap.range f)) +
        ExactK0.of (FGModuleCat.of R (LinearMap.range g)) := by
  have hex : Function.Exact (LinearMap.range f).subtype g.rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype,
      hfg.linearMap_ker_eq]
  let T : ShortComplex (FGModuleCat.{u} R) :=
    ShortComplex.mk (FGModuleCat.ofHom (LinearMap.range f).subtype)
      (FGModuleCat.ofHom g.rangeRestrict) (by
        ext x
        exact congrArg Subtype.val (hex.apply_apply_eq_zero x))
  have hT : (finiteModulesExactStructure R).Conflation T :=
    (finiteModulesExactStructure_conflation_iff R T).mpr <|
      ModuleCat.shortComplex_shortExact _ hex (LinearMap.range f).injective_subtype
        g.surjective_rangeRestrict
  exact ExactK0.of_conflation hT

/-- The image of an injective linear map out of a finitely generated module has the class of its
source in `G₀(mod R)`. -/
theorem exactK0_of_range_of_injective {M N : Type u} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [AddCommGroup N] [Module R N] {f : M →ₗ[R] N}
    (hf : Function.Injective f) :
    (ExactK0.of (FGModuleCat.of R (LinearMap.range f)) :
        ExactK0 (finiteModulesExactStructure R)) =
      ExactK0.of (FGModuleCat.of R M) :=
  ExactK0.of_congr (LinearEquiv.ofInjective f hf).symm.toFGModuleCatIso

/-- The image of a surjective linear map onto a finitely generated module has the class of its
target in `G₀(mod R)`. -/
theorem exactK0_of_range_of_surjective {M : Type v} {N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] {f : M →ₗ[R] N}
    (hf : Function.Surjective f) :
    letI := Module.Finite.equiv (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hf)).symm
    (ExactK0.of (FGModuleCat.of R (LinearMap.range f)) :
        ExactK0 (finiteModulesExactStructure R)) =
      ExactK0.of (FGModuleCat.of R N) := by
  let := Module.Finite.equiv (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hf)).symm
  exact ExactK0.of_congr (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hf)).toFGModuleCatIso

/-- **The Euler relation of a six-term exact sequence.** For an exact sequence
`0 → M₁ → M₂ → M₃ → M₄ → M₅ → M₆ → 0` of finitely generated modules, the classes of the odd-indexed
terms and of the even-indexed terms have the same sum in `G₀(mod R)`. This is the six-term case of
Euler–Poincaré (`TauCeti.ExactK0.sum_negOnePow_of_X_eq_sum_negOnePow_of_homology`), stated for
linear maps between finitely generated modules rather than for a cochain complex of modules whose
boundaries and cohomology are finitely generated. -/
theorem exactK0_add_add_eq_add_add_of_exact {M₁ M₂ M₃ M₄ M₅ M₆ : Type u}
    [AddCommGroup M₁] [Module R M₁] [Module.Finite R M₁] [AddCommGroup M₂] [Module R M₂]
    [Module.Finite R M₂] [AddCommGroup M₃] [Module R M₃] [Module.Finite R M₃]
    [AddCommGroup M₄] [Module R M₄] [Module.Finite R M₄] [AddCommGroup M₅] [Module R M₅]
    [Module.Finite R M₅] [AddCommGroup M₆] [Module R M₆] [Module.Finite R M₆]
    {f₁ : M₁ →ₗ[R] M₂} {f₂ : M₂ →ₗ[R] M₃} {f₃ : M₃ →ₗ[R] M₄} {f₄ : M₄ →ₗ[R] M₅}
    {f₅ : M₅ →ₗ[R] M₆} (h₁ : Function.Injective f₁) (h₁₂ : Function.Exact f₁ f₂)
    (h₂₃ : Function.Exact f₂ f₃) (h₃₄ : Function.Exact f₃ f₄) (h₄₅ : Function.Exact f₄ f₅)
    (h₅ : Function.Surjective f₅) :
    (ExactK0.of (FGModuleCat.of R M₁) + ExactK0.of (FGModuleCat.of R M₃) +
        ExactK0.of (FGModuleCat.of R M₅) : ExactK0 (finiteModulesExactStructure R)) =
      ExactK0.of (FGModuleCat.of R M₂) + ExactK0.of (FGModuleCat.of R M₄) +
        ExactK0.of (FGModuleCat.of R M₆) := by
  rw [exactK0_of_eq_range_add_range R h₁₂, exactK0_of_eq_range_add_range R h₂₃,
    exactK0_of_eq_range_add_range R h₃₄, exactK0_of_eq_range_add_range R h₄₅,
    exactK0_of_range_of_injective R h₁, exactK0_of_range_of_surjective R h₅]
  abel

end TauCeti
