import SectionConjecture.Standard.LocalDimension
import SectionConjecture.Standard.LocalCohomologyTwo
import Mathlib.NumberTheory.Padics.LocalField
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic

/-!
# Galois cohomology of finite modules over `p`-adic fields

Tate's theorems on the cohomology of finite Galois modules over a finite extension `k` of `ℚ_p`:
finiteness, vanishing above degree two, and the local Euler characteristic formula. The draft
uses them in §5 for the local groups `Π_v` (`sec:metrotower`, splitglobal.tex l.289–295, the
finiteness and dimension hypotheses of Lemma 5.2 `lem:approx` and the local duality in the proof
of Lemma 5.3 `lem:kcost`), citing Neukirch–Schmidt–Wingberg `[nsw]`.

A finite discrete `G_k`-module is a `TopRep ℤ G_k` whose underlying group is finite and discrete,
with a jointly continuous action. Cohomology is Mathlib's `continuousCohomology`.

For finiteness we use TauCeti’s results in degrees zero and one and the Kummer and
Brauer argument in LocalCohomologyTwo in degree two. Higher degrees use vanishing.
-/

namespace SectionConjecture.Standard

open CategoryTheory

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k]

/-- A finite discrete `G_k`-module: finite, discrete, with a jointly continuous action. -/
structure IsFiniteDiscrete (M : TopRep.{0} ℤ (Field.absoluteGaloisGroup k)) : Prop where
  finite : Finite M
  discrete : DiscreteTopology M
  continuous_action : Continuous fun x : Field.absoluteGaloisGroup k × M ↦ M.ρ x.1 x.2

section

open TauCeti TauCeti.ContCohomology

attribute [local instance] TopRep.distribMulAction

include p in
/-- Transfer a finiteness result over local fields with finite smooth coefficients to
the integral representation of a p-adic Galois group. The module order kills the
coefficients and is nonzero in the base field. -/
theorem finite_continuousCohomology_padic_of_local
    (M : TopRep.{0} ℤ (Field.absoluteGaloisGroup k)) (hM : IsFiniteDiscrete k M) (i : ℕ)
    (h : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] {m : ℕ}, (m : F) ≠ 0 →
      ∀ (A : TauCeti.ClassFieldTheory.GalRep m F), IsSmoothDiscrete (ZMod m) A →
        Finite A.V → Finite (continuousCohomology i A)) :
    Finite (continuousCohomology i M) := by
  let : Finite M.V := hM.finite
  let : DiscreteTopology M.V := hM.discrete
  let : ContinuousSMul (Field.absoluteGaloisGroup k) M.V := ⟨hM.continuous_action⟩
  let := TauCeti.finiteExtensionValuativeRel ℚ_[p] k
  let := TauCeti.finiteExtensionNormedFieldTopology ℚ_[p] k
  have := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] k
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have hn : (↑(Nat.card M) : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  exact finite_continuousCohomology_of_zmod (n := Nat.card M) M
    (fun _ ↦ card_nsmul_eq_zero') i (h hn)

include p in
/-- Finiteness of degrees zero and one for the local arithmetic group used in
§5 (`lem:approx`). The order of the finite module kills it and is nonzero in
the base field, so the result for smooth discrete Galois representations applies. -/
theorem finite_continuousCohomology_padic_of_le_one
    (M : TopRep.{0} ℤ (Field.absoluteGaloisGroup k))
    (hM : IsFiniteDiscrete k M) (i : ℕ) (hi : i ≤ 1) :
    Finite (continuousCohomology i M) := by
  apply finite_continuousCohomology_padic_of_local p k M hM i
  intro F _ _ _ _ m hn A hA hfinite
  exact TauCeti.ClassFieldTheory.finite_continuousCohomology_of_le_one hn A hA hi

end

attribute [local instance] TopRep.distribMulAction in
include p in
/-- **Standard result.** The absolute Galois group of a finite extension `k` of `ℚ_p` has
cohomological dimension `2`: the cohomology of a finite discrete module vanishes in degrees
`≥ 3`. J.-P. Serre, *Galois Cohomology*, Springer, 1997, Chapter II, §5.3;
J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer,
2008, Chapter VII, §1. -/
theorem subsingleton_continuousCohomology_padic (M : TopRep.{0} ℤ (Field.absoluteGaloisGroup k))
    (hM : IsFiniteDiscrete k M) {n : ℕ} (hn : 3 ≤ n) :
    Subsingleton (continuousCohomology n M) := by
  let : Finite M.V := hM.finite
  let : DiscreteTopology M.V := hM.discrete
  let : ContinuousSMul (Field.absoluteGaloisGroup k) M.V := ⟨hM.continuous_action⟩
  let := TauCeti.finiteExtensionValuativeRel ℚ_[p] k
  let := TauCeti.finiteExtensionNormedFieldTopology ℚ_[p] k
  have := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] k
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  exact subsingleton_continuousCohomology_of_forall_prime_cd_le M
    (local_cohomologicalDimensionAt_le_two k) hn

include p in
/-- **Standard result.** The continuous cohomology of a finite discrete Galois module over a
finite extension `k` of `ℚ_p` is finite in every degree. J.-P. Serre, *Galois Cohomology*,
Springer, 1997, Chapter II, §5.2; J. Neukirch, A. Schmidt and K. Wingberg,
*Cohomology of Number Fields*, 2nd ed., Springer, 2008, Chapter VII, §1. -/
theorem finite_continuousCohomology_padic (M : TopRep.{0} ℤ (Field.absoluteGaloisGroup k))
    (hM : IsFiniteDiscrete k M) (n : ℕ) :
    Finite (continuousCohomology n M) := by
  by_cases h : n ≤ 1
  · exact finite_continuousCohomology_padic_of_le_one p k M hM n h
  by_cases h' : n = 2
  · subst n
    apply finite_continuousCohomology_padic_of_local p k M hM 2
    intro F _ _ _ _ m hn A hA hfinite
    exact finite_continuousCohomology_two_local hn A hA
  · have := subsingleton_continuousCohomology_padic p k M hM (n := n) (by omega)
    infer_instance

/-- **Standard result.** Tate's local Euler characteristic formula: for a finite discrete
Galois module `M` over a finite extension `k` of `ℚ_p`,
`#H⁰(k, M) · #H²(k, M) / #H¹(k, M) = p^{-[k:ℚ_p] v_p(#M)}`. J.-P. Serre, *Galois Cohomology*,
Springer, 1997, Chapter II, §5.7, Theorem 5; J. Neukirch, A. Schmidt and K. Wingberg,
*Cohomology of Number Fields*, 2nd ed., Springer, 2008, Theorem 7.3.1. -/
theorem card_continuousCohomology_one_padic (M : TopRep.{0} ℤ (Field.absoluteGaloisGroup k))
    (hM : IsFiniteDiscrete k M) :
    Nat.card (continuousCohomology 1 M) =
      Nat.card (continuousCohomology 0 M) * Nat.card (continuousCohomology 2 M) *
        p ^ (Module.finrank ℚ_[p] k * padicValNat p (Nat.card M)) := by
  sorry

end SectionConjecture.Standard
