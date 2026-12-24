/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Galois.Notation
import Mathlib.RepresentationTheory.Rep.Res
import TauCeti.Algebra.Group.PowerClassGroup
import TauCeti.Algebra.GroupAction.TypeTags
import TauCeti.RepresentationTheory.QuotSMulTop
import TauCeti.RepresentationTheory.RestrictScalars

/-! # The Galois representation on power classes

Ported from TauCeti at commit `60d20a3f9e61779462285003ca03dae654693043`.
The source paths are given before each group of declarations.
-/

open scoped Pointwise

noncomputable section

/-! Source: `TauCeti/RepresentationTheory/RestrictScalars.lean`. -/

namespace Representation

variable {k G V : Type*} [Semiring k] [Monoid G] [AddCommMonoid V] [Module k V]
variable (R : Type*) [Semiring R] [Module R V] [LinearMap.CompatibleSMul V V R k]

/-- A representation on a `k`-module, read as a representation over a semiring `R` whose action
is compatible with that of `k`: each operator is restricted to an `R`-linear map. For `R = ℤ`
this reads `ρ` as a representation on the underlying abelian group. Its operators are those of
`ρ` (`Representation.restrictScalars_apply`). -/
def restrictScalars (ρ : Representation k G V) : Representation R G V where
  toFun g := (ρ g).restrictScalars R
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

/-- The operators of `ρ.restrictScalars R` are those of `ρ`. -/
@[simp]
theorem restrictScalars_apply (ρ : Representation k G V) (g : G) (v : V) :
    ρ.restrictScalars R g v = ρ g v :=
  (rfl)

end Representation

namespace TauCeti

/-! Source: `TauCeti/Algebra/Group/PowerClassGroup/QuotSMulTop.lean`. -/

/-- In the additive group of a commutative group, the subgroup of integer multiples by `n` is the
additive form of the subgroup of `n`th powers. -/
theorem zsmulTop_toAddSubgroup_eq_powerSubgroup {G : Type*} [CommGroup G] (n : ℕ) :
    ((n : ℤ) • (⊤ : Submodule ℤ (Additive G))).toAddSubgroup =
      (powerSubgroup G n).toAddSubgroup := by
  ext x
  simp only [Submodule.mem_toAddSubgroup, Submodule.mem_smul_pointwise_iff_exists,
    Submodule.mem_top, true_and, Additive.mem_toAddSubgroup, mem_powerSubgroup_iff]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.toMul, by simp [natCast_zsmul]⟩
  · rintro ⟨y, hy⟩
    exact ⟨Additive.ofMul y, by simpa [natCast_zsmul] using congrArg Additive.ofMul hy⟩

/-- Reduction modulo `n` of a commutative group, written additively, is its group of `n`th power
classes. -/
noncomputable def quotSMulTopPowerClassEquiv {G : Type*} [CommGroup G] (n : ℕ) :
    QuotSMulTop (n : ℤ) (Additive G) ≃+ Additive (powerClassQuotient G n) := by
  let f : Additive G →+ Additive (powerClassQuotient G n) :=
    MonoidHom.toAdditive (powerClassHom G n)
  have hker : ((n : ℤ) • (⊤ : Submodule ℤ (Additive G))).toAddSubgroup = f.ker := by
    rw [zsmulTop_toAddSubgroup_eq_powerSubgroup]
    ext x
    -- Membership in `Additive.toAddSubgroup` and in the kernel of `toAdditive` unfold to these.
    change x.toMul ∈ powerSubgroup G n ↔ powerClassHom G n x.toMul = 1
    rw [← MonoidHom.mem_ker, ker_powerClassHom]
  exact (QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f (powerClassHom_surjective G n))

/-- The reduction/power-class equivalence sends the class of `x` to its power class. -/
@[simp]
theorem quotSMulTopPowerClassEquiv_mk {G : Type*} [CommGroup G] (n : ℕ) (x : Additive G) :
    quotSMulTopPowerClassEquiv n (Submodule.Quotient.mk x) =
      Additive.ofMul (powerClassHom G n x.toMul) := by
  -- Both quotient equivalences are `lift`s, which compute on classes by definition.
  rfl

/-- The reduction/power-class equivalence is natural: it intertwines the reduction modulo `n` of a
homomorphism `f` with the map `powerClassMap n f` of power classes. -/
theorem quotSMulTopPowerClassEquiv_map {G H : Type*} [CommGroup G] [CommGroup H] (n : ℕ)
    (f : G →* H) (x : QuotSMulTop (n : ℤ) (Additive G)) :
    quotSMulTopPowerClassEquiv n (QuotSMulTop.map (n : ℤ) f.toAdditive.toIntLinearMap x) =
      (powerClassMap n f).toAdditive (quotSMulTopPowerClassEquiv n x) := by
  induction x using Submodule.Quotient.induction_on with
  | H x => simp

/-! Source: `TauCeti/FieldTheory/GaloisCohomology/EquivariantKummer.lean`. -/

universe u v

/-! ### Power classes as a `ZMod`-module -/

/-- The `n`th power classes, written additively, form a `ZMod n`-module. -/
instance instModuleZModPowerClassQuotient {L : Type*} [Field L] (n : ℕ) :
    Module (ZMod n) (Additive (powerClassQuotient Lˣ n)) :=
  AddCommGroup.zmodModule fun x ↦ by
    induction x using Additive.rec with | ofMul x => ?_
    induction x using QuotientGroup.induction_on with | H a => ?_
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_zero, toMul_ofMul, ← QuotientGroup.mk_pow,
      QuotientGroup.eq_one_iff]
    exact (mem_powerSubgroup_iff n).2 ⟨a, rfl⟩

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]

/-- The action of `Gal(L/K)` on `n`th power classes, induced functorially by its action on
`Lˣ`. -/
def powerClassRepresentation (n : ℕ) :
    Representation (ZMod n) Gal(L/K) (Additive (powerClassQuotient Lˣ n)) where
  toFun tau := AddMonoidHom.toZModLinearMap n
    (MonoidHom.toAdditive (powerClassMap n (Units.map (tau : L →* L))))
  map_one' := by
    have hmap : Units.map ((1 : Gal(L/K)) : L →* L) = MonoidHom.id Lˣ := by
      ext a
      simp
    ext x
    -- Expose the additive map hidden by the representation and `ZMod`-linear-map wrappers.
    change MonoidHom.toAdditive (powerClassMap n (Units.map ((1 : Gal(L/K)) : L →* L))) x = x
    rw [hmap, powerClassMap_id]
    rfl
  map_mul' tau upsilon := by
    have hmap : Units.map ((tau * upsilon : Gal(L/K)) : L →* L) =
        (Units.map (tau : L →* L)).comp (Units.map (upsilon : L →* L)) := by
      ext a
      rfl
    ext x
    -- Expose the additive map hidden by the representation and `ZMod`-linear-map wrappers.
    change MonoidHom.toAdditive
      (powerClassMap n (Units.map ((tau * upsilon : Gal(L/K)) : L →* L))) x = _
    rw [hmap, powerClassMap_comp]
    rfl

/-- The action of a `K`-automorphism on the power-class representation is the map induced on
units. -/
@[simp]
theorem powerClassRepresentation_apply (n : ℕ) (tau : Gal(L/K))
    (x : Additive (powerClassQuotient Lˣ n)) :
    powerClassRepresentation (K := K) (L := L) n tau x =
      MonoidHom.toAdditive (powerClassMap n (Units.map (tau : L →* L))) x := by
  rw [powerClassRepresentation]
  rfl

/-- The natural identification of additive reduction with power classes is equivariant for the
action of `Gal(L/K)`. -/
def quotSMulTopUnitsPowerClassRepresentationEquiv (n : ℕ) :
    ((Representation.ofDistribMulAction ℤ Gal(L/K) (Additive Lˣ)).quotSMulTop
      (n : ℤ)).Equiv
        ((powerClassRepresentation (K := K) (L := L) n).restrictScalars ℤ) where
  toLinearEquiv := (quotSMulTopPowerClassEquiv n).toIntLinearEquiv
  isIntertwining' tau := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Representation.quotSMulTop_apply,
      Representation.restrictScalars_apply, powerClassRepresentation_apply]
    -- On `Additive Lˣ`, the action of `tau` is the map induced by `Units.map tau`.
    exact quotSMulTopPowerClassEquiv_map n (Units.map (tau : L →* L)) x

/-- The equivariant reduction/power-class identification sends the class of `x` to its power
class. -/
@[simp]
theorem quotSMulTopUnitsPowerClassRepresentationEquiv_mk (n : ℕ) (x : Additive Lˣ) :
    quotSMulTopUnitsPowerClassRepresentationEquiv (K := K) n (Submodule.Quotient.mk x) =
      Additive.ofMul (powerClassHom Lˣ n x.toMul) :=
  -- The underlying linear equivalence is `quotSMulTopPowerClassEquiv n`, read `ℤ`-linearly.
  quotSMulTopPowerClassEquiv_mk n x

end TauCeti
