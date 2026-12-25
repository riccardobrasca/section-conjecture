import SectionConjecture.Standard.AbelSpecialization
import SectionConjecture.PartI.AbelKummer
import SectionConjecture.PartI.WeilReciprocity
import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.RiemannRoch.DegreeZero
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
import TauCeti.FieldTheory.FunctionField.Differential.Kaehler
import TauCeti.FieldTheory.FunctionField.SeparablyGenerated
import TauCeti.RingTheory.Kaehler.Separable
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Galois.Basic

/-!
# Abel sums and conorms of divisors

Auxiliary facts for the trace argument in Abel's theorem. They describe the effect of
conorm on Abel sums and the sum over cosets that occurs in a Galois closure.
-/

namespace SectionConjecture.AbelTrace

open AbelKummer AbelSpecialization
open TauCeti.AlgebraicGeometry (WeilDivisor)

noncomputable section

section Sums

variable {k F : Type} [Field k] [Field F] [Algebra k F]
  {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- An additive map commutes with sums over divisors. -/
theorem map_abelSum' (h : A →+ B) (α : TauCeti.Place k F → A) (D : TauCeti.Divisor k F) :
    h (abelSum α D) = abelSum (fun R ↦ h (α R)) D := by
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D E hD hE => simp only [map_add, hD, hE]
  | single P n => rw [abelSum_single, abelSum_single, map_zsmul]

/-- Multiplying all values by `d` multiplies the sum by `d`. -/
theorem abelSum_nsmul' (d : ℕ) (α : TauCeti.Place k F → A) (D : TauCeti.Divisor k F) :
    abelSum (fun R ↦ d • α R) D = d • abelSum α D := by
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero, nsmul_zero]
  | add D E hD hE => simp only [map_add, hD, hE, nsmul_add]
  | single P n => rw [abelSum_single, abelSum_single, smul_comm]

/-- The sum over a single point. -/
theorem abelSum_ofPoint (α : TauCeti.Place k F → A) (P : TauCeti.Place k F) :
    abelSum α (WeilDivisor.ofPoint P) = α P := by
  rw [WeilDivisor.ofPoint, abelSum_single, one_smul]

/-- A divisor is the sum of its points. -/
theorem abelSum_ofPoint_self (D : TauCeti.Divisor k F) :
    abelSum (fun R : TauCeti.Place k F ↦ (WeilDivisor.ofPoint R : TauCeti.Divisor k F)) D = D := by
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D E hD hE => rw [map_add, hD, hE]
  | single P n => rw [abelSum_single, WeilDivisor.single_eq_zsmul_ofPoint]

/-- An additive map on divisors is the sum of its values at points. -/
theorem addHom_eq_abelSum (S : TauCeti.Divisor k F →+ B) (D : TauCeti.Divisor k F) :
    S D = abelSum (fun t ↦ S (WeilDivisor.ofPoint t)) D := by
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D E hD hE => rw [map_add, map_add, hD, hE]
  | single P n => rw [abelSum_single, ← map_zsmul, ← WeilDivisor.single_eq_zsmul_ofPoint]

/-- The sum of a constant function, when all places have degree one. -/
theorem abelSum_const (hdeg : ∀ R : TauCeti.Place k F, R.degree = 1) (b : B)
    (D : TauCeti.Divisor k F) :
    abelSum (fun _ : TauCeti.Place k F ↦ b) D = TauCeti.Divisor.degree D • b := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D E hD hE => rw [map_add, hD, hE, TauCeti.Divisor.degree_add, add_smul]
  | single P n =>
    rw [abelSum_single, TauCeti.Divisor.degree_single, hdeg, Nat.cast_one, mul_one]

end Sums

section Conorm

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F'] [FiniteDimensional F F'] {A : Type*} [AddCommGroup A]

/-- Sums over a conorm, weighted by the ramification indices of the fibres. -/
theorem abelSum_conorm' (β : TauCeti.Place k F → A) (D : TauCeti.Divisor k F) :
    abelSum (fun P' : TauCeti.Place k F' ↦ β (P'.restrict k F)) (TauCeti.Divisor.conorm k F' D) =
      abelSum (fun P ↦ (∑ P' ∈ (TauCeti.Place.finite_setOf_restrict_eq (k' := k) (F' := F')
        k F P).toFinset, TauCeti.Place.ramificationIdx F P') • β P) D := by
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D E hD hE => simp only [map_add, hD, hE]
  | single P n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, map_zsmul,
      TauCeti.Divisor.conorm_ofPoint, WeilDivisor.ofFinsetWithMultiplicity_eq_sum, map_sum,
      WeilDivisor.ofPoint, abelSum_single, one_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun P' hP' ↦ ?_
    rw [map_zsmul, WeilDivisor.ofPoint, abelSum_single, one_smul,
      (Set.Finite.mem_toFinset _).1 hP', natCast_zsmul]

/-- Over algebraically closed constants, sums over a conorm are multiplied by the degree. -/
theorem abelSum_conorm_eq_finrank_smul' [IsAlgClosed k] (hF : TauCeti.IsFunctionField k F)
    (hF' : TauCeti.IsFunctionField k F') (β : TauCeti.Place k F → A) (D : TauCeti.Divisor k F) :
    abelSum (fun P' : TauCeti.Place k F' ↦ β (P'.restrict k F)) (TauCeti.Divisor.conorm k F' D) =
      Module.finrank F F' • abelSum β D := by
  rw [abelSum_conorm']
  simp_rw [WeilReciprocity.sum_ramificationIdx_eq_finrank hF hF' _
    fun _ ↦ Set.Finite.mem_toFinset _]
  exact abelSum_nsmul' _ β D

end Conorm

/-- Sums of right-`H`-invariant functions are `|H|` times the sum over a transversal. -/
theorem exists_transversal_sum {G : Type*} [Group G] [Fintype G] (H : Subgroup G) :
    ∃ T : Finset G, ∀ (N : Type) [AddCommMonoid N] (g : G → N),
      (∀ τ, ∀ ρ ∈ H, g (τ * ρ) = g τ) → ∑ τ, g τ = Nat.card H • ∑ τ ∈ T, g τ := by
  classical
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
  let _ : Fintype H := Fintype.ofFinite _
  have hout : Function.Injective (fun q : G ⧸ H ↦ q.out) := fun q q' h ↦
    (QuotientGroup.out_eq' q).symm.trans
      ((congrArg (QuotientGroup.mk (s := H)) h).trans (QuotientGroup.out_eq' q'))
  refine ⟨Finset.univ.map ⟨_, hout⟩, fun N _ g hg ↦ ?_⟩
  let e : (G ⧸ H) × H → G := fun p ↦ p.1.out * p.2
  have he : Function.Bijective e := by
    constructor
    · rintro ⟨q, h⟩ ⟨q', h'⟩ hqq
      have hq : q = q' := calc
        q = QuotientGroup.mk q.out := (QuotientGroup.out_eq' q).symm
        _ = QuotientGroup.mk (q.out * h) := (QuotientGroup.mk_mul_of_mem q.out h.2).symm
        _ = QuotientGroup.mk (q'.out * h') := congrArg (QuotientGroup.mk (s := H)) hqq
        _ = QuotientGroup.mk q'.out := QuotientGroup.mk_mul_of_mem q'.out h'.2
        _ = q' := QuotientGroup.out_eq' q'
      subst hq
      exact Prod.ext rfl (Subtype.ext
        (mul_left_cancel (show q.out * (h : G) = q.out * h' from hqq)))
    · intro τ
      exact ⟨((τ : G ⧸ H), ⟨(τ : G ⧸ H).out⁻¹ * τ,
        QuotientGroup.eq.mp (QuotientGroup.out_eq' _)⟩), mul_inv_cancel_left _ _⟩
  calc ∑ τ, g τ = ∑ p : (G ⧸ H) × H, g (e p) := (he.sum_comp g).symm
    _ = ∑ q : G ⧸ H, ∑ h : H, g (q.out * h) := Fintype.sum_prod_type _
    _ = ∑ q : G ⧸ H, Nat.card H • g q.out := Finset.sum_congr rfl fun q _ ↦ by
        rw [Finset.sum_congr rfl fun (h : H) _ ↦ hg q.out h h.2, Finset.sum_const,
          Finset.card_univ, Nat.card_eq_fintype_card]
    _ = Nat.card H • ∑ τ ∈ Finset.univ.map ⟨_, hout⟩, g τ := by
        rw [Finset.sum_nsmul]
        exact congrArg (Nat.card H • ·) (Finset.sum_map Finset.univ ⟨_, hout⟩ g).symm

/-- A finite separable extension lies in a finite Galois extension. -/
theorem exists_finite_isGalois_extension (F L : Type) [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L] :
    ∃ (M : Type) (_ : Field M) (_ : Algebra F M) (_ : Algebra L M),
      IsScalarTower F L M ∧ FiniteDimensional F M ∧ IsGalois F M := by
  let Ω := SeparableClosure F
  let j : L →ₐ[F] Ω := IsSepClosed.lift
  let _ : Algebra L Ω := j.toRingHom.toAlgebra
  have : IsScalarTower F L Ω := .of_algebraMap_eq fun c ↦ (j.commutes c).symm
  exact ⟨IntermediateField.normalClosure F L Ω, inferInstance, inferInstance, inferInstance,
    inferInstance, normalClosure.is_finiteDimensional F L Ω, IsGalois.normalClosure F L Ω⟩

end
end SectionConjecture.AbelTrace
