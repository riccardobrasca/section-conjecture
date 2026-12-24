/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
import TauCeti.Algebra.Module.Torsion.Snake
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.BaseChange
import TauCeti.RepresentationTheory.QuotSMulTop

/-!
# Reduction and torsion of representations

The declarations below are adapted from the indicated files in TauCetiProject/TauCeti
at commit `60d20a3f9e61779462285003ca03dae654693043`.
-/

noncomputable section

open scoped TensorProduct MonoidAlgebra

/-! Source: `TauCeti/LinearAlgebra/TensorProduct/Quotient.lean`. -/

namespace QuotSMulTop

open LinearMap TensorProduct
open scoped Pointwise

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]

/-- **Base change kills reduction modulo a vanishing scalar.** If `r : R` maps to `0` in the
`R`-algebra `A`, the base change `A ⊗[R] M → A ⊗[R] (M ⧸ rM)` of the quotient map is
bijective. -/
theorem baseChange_mkQ_bijective {r : R} (hr : algebraMap R A r = 0) :
    Function.Bijective ((r • ⊤ : Submodule R M).mkQ.baseChange A) := by
  let p := r • (⊤ : Submodule R M)
  have hzero : lTensor A p.subtype = 0 := by
    ext a v
    obtain ⟨w, -, hw⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp v.property
    simp [← hw, smul_tmul', Algebra.smul_def, hr]
  change Function.Bijective (lTensor A p.mkQ)
  exact ⟨(injective_iff_eq_zero_of_exact
    (lTensor_exact A (exact_subtype_mkQ p) p.mkQ_surjective)).mpr hzero,
    lTensor_surjective A p.mkQ_surjective⟩

/-- **Finiteness of a base change killing a scalar.** If `r : R` maps to `0` in the `R`-algebra
`A` and `M ⧸ rM` is finitely generated over `R`, then `A ⊗[R] M` is finitely generated over `A`:
it is isomorphic to `A ⊗[R] (M ⧸ rM)` (`QuotSMulTop.baseChange_mkQ_bijective`). -/
theorem finite_baseChange {r : R} (hr : algebraMap R A r = 0) [Module.Finite R (QuotSMulTop r M)] :
    Module.Finite A (A ⊗[R] M) :=
  Module.Finite.equiv (LinearEquiv.ofBijective _ (baseChange_mkQ_bijective (M := M) hr)).symm

end QuotSMulTop

namespace TauCeti

open scoped TensorProduct

/-- **Finiteness of the reduction in characteristic `ℓ`.** If `k` has characteristic `ℓ` and
`V ⧸ ℓV` is finite, then `k ⊗_ℤ V` is finitely generated over `k`, even when `V` is not. -/
theorem finite_baseChange_of_finite_quotSMulTop (k : Type*) [Ring k] (ℓ : ℕ) [CharP k ℓ]
    (V : Type*) [AddCommGroup V] [Finite (QuotSMulTop (ℓ : ℤ) V)] :
    Module.Finite k (k ⊗[ℤ] V) :=
  have := AddMonoid.FG.to_moduleFinite_int (G := QuotSMulTop (ℓ : ℤ) V)
  QuotSMulTop.finite_baseChange (r := (ℓ : ℤ)) (by simp)

end TauCeti

/-! Source: `TauCeti/RepresentationTheory/QuotSMulTop.lean`. -/

namespace Representation

variable {k G V : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]

namespace IntertwiningMap

variable {W : Type*} [AddCommGroup W] [Module k W] {ρ : Representation k G V}
  {σ : Representation k G W}

/-- **Reduction of an intertwining map modulo `r`**: `QuotSMulTop.map r f : V ⧸ rV → W ⧸ rW`
intertwines `ρ.quotSMulTop r` and `σ.quotSMulTop r`. -/
noncomputable def quotSMulTop (f : IntertwiningMap ρ σ) (r : k) :
    IntertwiningMap (ρ.quotSMulTop r) (σ.quotSMulTop r) where
  toLinearMap := QuotSMulTop.map r f.toLinearMap
  isIntertwining' g := by
    simp only [quotSMulTop_apply, ← QuotSMulTop.map_comp, f.isIntertwining']

/-- The linear map underlying the reduction of an intertwining map is `QuotSMulTop.map`. -/
@[simp]
theorem toLinearMap_quotSMulTop (f : IntertwiningMap ρ σ) (r : k) :
    (f.quotSMulTop r).toLinearMap = QuotSMulTop.map r f.toLinearMap :=
  (rfl)

end IntertwiningMap

end Representation

/-! Source: `TauCeti/RepresentationTheory/TorsionBy.lean`. -/

open Function

namespace Representation

variable {k G V : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]

/-- The `r`-torsion `V[r] = Submodule.torsionBy k V r` as a subrepresentation of `ρ`: it is
`G`-stable because every operator `ρ g` is `k`-linear. -/
def torsionBySubrepresentation (ρ : Representation k G V) (r : k) : Subrepresentation ρ where
  toSubmodule := Submodule.torsionBy k V r
  apply_mem_toSubmodule g x hx := by
    rw [Submodule.mem_torsionBy_iff] at hx ⊢
    rw [← map_smul, hx, map_zero]

/-- The submodule underlying the `r`-torsion subrepresentation is `Submodule.torsionBy k V r`. -/
@[simp]
theorem toSubmodule_torsionBySubrepresentation (ρ : Representation k G V) (r : k) :
    (ρ.torsionBySubrepresentation r).toSubmodule = Submodule.torsionBy k V r :=
  (rfl)

/-- A vector lies in the `r`-torsion subrepresentation exactly when `r` kills it. -/
@[simp]
theorem mem_torsionBySubrepresentation {ρ : Representation k G V} {r : k} {x : V} :
    x ∈ ρ.torsionBySubrepresentation r ↔ r • x = 0 :=
  Submodule.mem_torsionBy_iff r x

/-- The representation induced by `ρ` on the `r`-torsion `V[r] = Submodule.torsionBy k V r`:
Mathlib's subrepresentation on the `G`-stable submodule `V[r]`
(`Representation.torsionBySubrepresentation`). Its operators are the restrictions
`TauCeti.torsionByMap r (ρ g)` (`Representation.torsionBy_apply`). -/
noncomputable def torsionBy (ρ : Representation k G V) (r : k) :
    Representation k G (Submodule.torsionBy k V r) :=
  ρ.subrepresentation (Submodule.torsionBy k V r)
    (ρ.torsionBySubrepresentation r).apply_mem_toSubmodule

/-- The operators of `ρ.torsionBy r` are the restrictions `TauCeti.torsionByMap r (ρ g)`. -/
@[simp]
theorem torsionBy_apply (ρ : Representation k G V) (r : k) (g : G) :
    ρ.torsionBy r g = TauCeti.torsionByMap r (ρ g) := by
  ext x
  rw [TauCeti.coe_torsionByMap_apply]
  rfl

/-- `ρ.torsionBy r g` acts on an `r`-torsion vector as `ρ g`. -/
theorem coe_torsionBy_apply (ρ : Representation k G V) (r : k) (g : G)
    (x : Submodule.torsionBy k V r) : (ρ.torsionBy r g x : V) = ρ g x :=
  (rfl)

namespace IntertwiningMap

variable {W : Type*} [AddCommGroup W] [Module k W] {ρ : Representation k G V}
  {σ : Representation k G W}

/-- **Restriction of an intertwining map to the `r`-torsion**: `TauCeti.torsionByMap r f`
intertwines `ρ.torsionBy r` and `σ.torsionBy r`. -/
noncomputable def torsionBy (f : IntertwiningMap ρ σ) (r : k) :
    IntertwiningMap (ρ.torsionBy r) (σ.torsionBy r) where
  toLinearMap := TauCeti.torsionByMap r f.toLinearMap
  isIntertwining' g := by
    rw [torsionBy_apply, torsionBy_apply, ← TauCeti.torsionByMap_comp,
      ← TauCeti.torsionByMap_comp, f.isIntertwining']

/-- The linear map underlying the restriction of an intertwining map is `TauCeti.torsionByMap`. -/
@[simp]
theorem toLinearMap_torsionBy (f : IntertwiningMap ρ σ) (r : k) :
    (f.torsionBy r).toLinearMap = TauCeti.torsionByMap r f.toLinearMap :=
  (rfl)

variable {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
  [AddCommGroup V₃] [Module k V₃] {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
  {ρ₃ : Representation k G V₃} {f : IntertwiningMap ρ₁ ρ₂} {g : IntertwiningMap ρ₂ ρ₃}

/-- **The connecting map of a short exact sequence of representations** for multiplication by
`r`: the snake-lemma map `TauCeti.torsionByδ r : V₃[r] → V₁ ⧸ rV₁` of
`0 → V₁ → V₂ → V₃ → 0` intertwines `ρ₃.torsionBy r` and `ρ₁.quotSMulTop r`. Each `γ : G` acts on
the sequence by the morphism `(ρ₁ γ, ρ₂ γ, ρ₃ γ)`, which the connecting map commutes with by
naturality. -/
noncomputable def torsionByδ (r : k) (hfg : Exact f g) (hf : Injective f) (hg : Surjective g) :
    IntertwiningMap (ρ₃.torsionBy r) (ρ₁.quotSMulTop r) where
  toLinearMap := TauCeti.torsionByδ r (f := f.toLinearMap) (g := g.toLinearMap) hfg hf hg
  isIntertwining' γ := by
    rw [torsionBy_apply, quotSMulTop_apply]
    exact TauCeti.torsionByδ_comp_torsionByMap hfg hf hg hfg hf hg (f.isIntertwining' γ).symm
      (g.isIntertwining' γ).symm

/-- The linear map underlying the connecting map of representations is `TauCeti.torsionByδ`. -/
@[simp]
theorem toLinearMap_torsionByδ (r : k) (hfg : Exact f g) (hf : Injective f)
    (hg : Surjective g) :
    (torsionByδ r hfg hf hg).toLinearMap =
      TauCeti.torsionByδ r (f := f.toLinearMap) (g := g.toLinearMap) hfg hf hg :=
  (rfl)

end IntertwiningMap

end Representation

/-! Source: `TauCeti/RepresentationTheory/BaseChange.lean`. -/

section

open TensorProduct

variable {R : Type*} [CommSemiring R] {G : Type*} [Monoid G]
  {V W : Type*} [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
  {ρ : Representation R G V} {σ : Representation R G W}

namespace Representation.IntertwiningMap

/-- **Base change transports an intertwining map**: `A ⊗ f : A ⊗[R] V → A ⊗[R] W` intertwines the
base-changed representations, because the extension acts on the second factor, where `f` already
intertwines the two actions. -/
def baseChange (f : IntertwiningMap ρ σ) (A : Type*) [CommSemiring A] [Algebra R A] :
    IntertwiningMap (Representation.baseChange A ρ) (Representation.baseChange A σ) where
  toLinearMap := f.toLinearMap.baseChange A
  isIntertwining' g := by
    ext a
    simp [f.isIntertwining]

/-- A base-changed intertwining map acts on the second factor of a pure tensor. -/
@[simp]
theorem baseChange_tmul (f : IntertwiningMap ρ σ) (A : Type*) [CommSemiring A] [Algebra R A]
    (a : A) (v : V) : f.baseChange A (a ⊗ₜ[R] v) = a ⊗ₜ[R] f v :=
  (rfl)

/-- The linear map underlying a base-changed intertwining map is the base change of the
underlying linear map. -/
@[simp]
theorem toLinearMap_baseChange
    (f : IntertwiningMap ρ σ) (A : Type*) [CommSemiring A] [Algebra R A] :
    (f.baseChange A).toLinearMap = f.toLinearMap.baseChange A :=
  (rfl)

/-- The `A[G]`-linear map attached to a base-changed intertwining map `f` is `A ⊗ f` on the
underlying types: `Representation.IntertwiningMap.equivLinearMapAsModule` keeps the
underlying function (`Representation.IntertwiningMap.equivLinearMapAsModule_apply`). -/
theorem coe_equivLinearMapAsModule_baseChange (f : IntertwiningMap ρ σ) (A : Type*)
    [CommSemiring A] [Algebra R A] :
    ⇑(equivLinearMapAsModule _ _ (f.baseChange A)) = f.toLinearMap.lTensor A := by
  funext x
  rw [equivLinearMapAsModule_apply, ← LinearMap.baseChange_eq_ltensor]
  -- `x : asModule` is an element of `A ⊗[R] V`, and `f.baseChange A` is
  -- `f.toLinearMap.baseChange A` (`Representation.IntertwiningMap.toLinearMap_baseChange`).
  rfl

end Representation.IntertwiningMap

end

section QuotSMulTop

variable {R A G V : Type*} [CommRing R] [CommRing A] [Algebra R A] [Monoid G] [AddCommGroup V]
  [Module R V]

namespace Representation

/-- **Base change only sees the reduction modulo a vanishing scalar.** If `r : R` maps to `0` in
the `R`-algebra `A`, the base change of the quotient map `V → V ⧸ rV` is an equivalence
`A ⊗[R] V ≃ A ⊗[R] (V ⧸ rV)` between the base changes of `ρ` and of its reduction
`ρ.quotSMulTop r`. For `R = ℤ` and `A` of characteristic `ℓ`, the reduction `A ⊗[ℤ] V` of a
`G`-module is that of `V ⧸ ℓV`. -/
noncomputable def baseChangeQuotSMulTopEquiv
    (ρ : Representation R G V) {r : R} (hr : algebraMap R A r = 0) :
    (baseChange A ρ).Equiv (baseChange A (ρ.quotSMulTop r)) :=
  Equiv.mk (LinearEquiv.ofBijective _ (QuotSMulTop.baseChange_mkQ_bijective hr)) fun g ↦ by
    ext v
    simp

/-- `Representation.baseChangeQuotSMulTopEquiv` reduces the second factor of a pure tensor. -/
@[simp]
theorem baseChangeQuotSMulTopEquiv_tmul (ρ : Representation R G V)
    {r : R} (hr : algebraMap R A r = 0) (a : A) (v : V) :
    ρ.baseChangeQuotSMulTopEquiv hr (a ⊗ₜ[R] v) = a ⊗ₜ[R] Submodule.Quotient.mk v :=
  (rfl)

/-- The inverse of `Representation.baseChangeQuotSMulTopEquiv` lifts the second factor of a pure
tensor along the quotient map. -/
@[simp]
theorem baseChangeQuotSMulTopEquiv_symm_tmul
    (ρ : Representation R G V) {r : R} (hr : algebraMap R A r = 0) (a : A) (v : V) :
    (ρ.baseChangeQuotSMulTopEquiv hr).symm (a ⊗ₜ[R] Submodule.Quotient.mk v) = a ⊗ₜ[R] v := by
  rw [← baseChangeQuotSMulTopEquiv_tmul ρ hr, Equiv.symm_apply_apply]

end Representation

end QuotSMulTop

/-! Source: `TauCeti/RepresentationTheory/Intertwining.lean`. -/

namespace DistribMulActionHom

open Representation

variable {G V W : Type*} [Monoid G] [AddCommGroup V] [DistribMulAction G V] [AddCommGroup W]
  [DistribMulAction G W]

/-- An equivariant additive map `f : V →+[G] W` of `G`-modules, as an intertwining map between the
representations `Representation.ofDistribMulAction ℤ G` on `V` and on `W`. -/
def toIntertwiningMap (f : V →+[G] W) :
    IntertwiningMap (ofDistribMulAction ℤ G V) (ofDistribMulAction ℤ G W) :=
  f.toAddMonoidHom.toIntLinearMap.intertwiningMap_of_isIntertwiningMap _ _ fun g v =>
    map_smul f g v

/-- The linear map underlying `f.toIntertwiningMap` is `f`, as a `ℤ`-linear map. -/
@[simp]
theorem toLinearMap_toIntertwiningMap (f : V →+[G] W) :
    f.toIntertwiningMap.toLinearMap = f.toAddMonoidHom.toIntLinearMap :=
  (rfl)

/-- `f.toIntertwiningMap` acts as `f`. -/
@[simp]
theorem coe_toIntertwiningMap (f : V →+[G] W) : ⇑f.toIntertwiningMap = ⇑f :=
  (rfl)

end DistribMulActionHom

/-! Source: `TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/Reduction.lean`. -/

namespace TauCeti

open scoped TensorProduct MonoidAlgebra

universe u

variable (k : Type u) [CommRing k] {G : Type u} [Monoid G] {O : Type*} [CommRing O] [Algebra O k]
variable {W : Type u} [AddCommGroup W] [Module O W] [Module.Finite k (k ⊗[O] W)]

/-- The reduction class is the class of the group algebra module of the base-changed
representation. -/
def reductionK0 (ρ : Representation O G W) :
    ExactK0 (finiteModulesExactStructure k[G]) :=
  haveI : Module.Finite k[G] (Representation.baseChange k ρ).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  ExactK0.of (FGModuleCat.of k[G] (Representation.baseChange k ρ).asModule)

/-- The reduction class is the class of the group algebra module of the base-changed
representation. -/
theorem reductionK0_def (ρ : Representation O G W) :
    haveI : Module.Finite k[G] (Representation.baseChange k ρ).asModule :=
      Module.Finite.of_restrictScalars_finite k k[G] _
    reductionK0 k ρ = ExactK0.of (FGModuleCat.of k[G] (Representation.baseChange k ρ).asModule) :=
  rfl

/-- Equivalent scalar extensions have equal reduction classes. -/
theorem reductionK0_congr_baseChange {W' : Type u} [AddCommGroup W'] [Module O W']
    [Module.Finite k (k ⊗[O] W')] {ρ : Representation O G W} {σ : Representation O G W'}
    (e : (Representation.baseChange k ρ).Equiv (Representation.baseChange k σ)) :
    reductionK0 k ρ = reductionK0 k σ := by
  have : Module.Finite k[G] (Representation.baseChange k ρ).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  have : Module.Finite k[G] (Representation.baseChange k σ).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  rw [reductionK0_def, reductionK0_def]
  exact ExactK0.of_congr (Representation.asModuleLinearEquivOfEquiv e).toFGModuleCatIso

/-- Equivalent representations have equal reduction classes. -/
theorem reductionK0_congr {W' : Type u} [AddCommGroup W'] [Module O W']
    [Module.Finite k (k ⊗[O] W')]
    {ρ : Representation O G W} {σ : Representation O G W'} (e : ρ.Equiv σ) :
    reductionK0 k ρ = reductionK0 k σ :=
  reductionK0_congr_baseChange k (e.baseChange k)

/-- The reduction class of a zero module is zero. -/
@[simp]
theorem reductionK0_eq_zero_of_subsingleton [Subsingleton W] (ρ : Representation O G W) :
    reductionK0 k ρ = 0 := by
  have : Subsingleton (Representation.baseChange k ρ).asModule :=
    (Representation.baseChange k ρ).asModuleEquiv.injective.subsingleton
  exact ExactK0.of_eq_zero_of_isZero <| CategoryTheory.Limits.IsZero.of_full_of_faithful_of_isZero
    (ModuleCat.isFG k[G]).ι _
      (ModuleCat.isZero_of_subsingleton
        (ModuleCat.of k[G] (Representation.baseChange k ρ).asModule))

end TauCeti
