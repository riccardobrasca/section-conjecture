import SectionConjecture.Standard.AbelSpecialization
import SectionConjecture.Standard.AbelTrace
import SectionConjecture.Standard.AlbanesePicard
import SectionConjecture.PartI.AbelFactor
import SectionConjecture.Foundations.AbelJacobiSystem
import SectionConjecture.Foundations.ValuativeLift
import SectionConjecture.Standard.DualRestriction

/-!
# Abel's theorem and Jacobi inversion: assembly

The Abel value at a place `R` is the specialization at `R` of the generic Abel value in `J_k(L)`.
The Picard comparison reduces Abel's theorem and Jacobi inversion to removing the fixed
exponent in the identity for sums over principal divisors.
-/

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory Limits SAV AbelKummer ConstantExtension AbelSpecialization
open TauCeti.AlgebraicGeometry (AbelianVariety)
open scoped TensorProduct CategoryTheory.MonObj

variable {K : Type} [Field K]

/-- An Abel–Jacobi value along the identity is the image of the point `Spec k → X_k → J_k`. -/
theorem abelValue_id_eq' {k : Type} [Field k] [Algebra K k] {X : SmoothProjCurve K}
    (J : AbelianVariety K) (φ : X.baseChange k ⟶ (J.baseChange k).toOver)
    (w : SAV.spec K k ⟶ X.toOver) :
    abelValue (ofTC J) φ (AlgHom.id K k) w =
      (baseChangeAbVarPointEquiv (E := k) (L := k) J).symm
        (Additive.ofMul (CartesianMonoidalCategory.toUnit (SAV.spec k k) ≫
          X.rationalPointOfSpec w ≫ φ)) := by
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  have hu : (CartesianMonoidalCategory.toUnit (SAV.spec k k)).left = 𝟙 _ := by simp [SAV.spec]
  change baseChangePoint (AlgHom.id K k) w ≫ φ.left ≫
      Limits.pullback.fst J.toOver.hom (SAV.spec K k).hom =
    𝟙 _ ≫ (((CartesianMonoidalCategory.toUnit (SAV.spec k k)).left ≫
      (X.rationalPointOfSpec w).left ≫ φ.left) ≫
        Limits.pullback.fst J.toOver.hom (SAV.spec K k).hom)
  rw [hu, SmoothProjCurve.rationalPointOfSpec_left, Category.id_comp, Category.id_comp]
  exact (Category.assoc _ _ _).symm

variable {E k L : Type} [Field E] [Algebra K E] [Field k] [Algebra K k] [IsAlgClosed k]
  [Field L] [Algebra k L] [Algebra (k ⊗[K] E) L] [IsScalarTower k (k ⊗[K] E) L]
  [IsFractionRing (k ⊗[K] E) L]

omit [IsFractionRing (k ⊗[K] E) L] in
/-- The specialization of the generic Abel value at a place is the Abel value at its centre. -/
theorem specializeAt_genericPoint {X : SmoothProjCurve K} (ηX : spec K E ⟶ X.toOver)
    (hL : TauCeti.IsFunctionField k L) (J : AbelianVariety k) (a : X.baseChange k ⟶ J.toOver)
    (R : TauCeti.Place k L) :
    specializeAt (ofTC J) hL R
        (Additive.ofMul (tensorGenericPoint (k := k) (L := L) ηX ≫ a)) =
      Additive.ofMul (CartesianMonoidalCategory.toUnit (SAV.spec k k) ≫
        X.rationalPointOfSpec (tensorCentre ηX hL R) ≫ a) := by
  have : IsProper (X.baseChange k).hom := (X.baseChangeModel k).proper
  obtain ⟨l, hl⟩ := exists_valuativeLift R.integers (tensorGenericPoint (k := k) (L := L) ηX)
  obtain ⟨r, hr⟩ := exists_isLocalHom_residue hL R
  let z : (ofTC J).Point R.integers := Additive.ofMul (l ≫ a)
  have hz : (ofTC J).map (IsScalarTower.toAlgHom k R.integers L) z =
      Additive.ofMul (tensorGenericPoint (k := k) (L := L) ηX ≫ a) := by
    change Additive.ofMul (specMap _ ≫ l ≫ a) = _
    rw [← Category.assoc, hl]
  have he : specMap r ≫ l = CartesianMonoidalCategory.toUnit (SAV.spec k k) ≫
      X.rationalPointOfSpec (tensorCentre ηX hL R) := by
    apply Over.OverMorphism.ext
    have hu : (CartesianMonoidalCategory.toUnit (SAV.spec k k)).left = 𝟙 _ := by simp [SAV.spec]
    rw [Over.comp_left, Over.comp_left, hu, Category.id_comp]
    apply pullback.hom_ext
    · rw [SmoothProjCurve.rationalPointOfSpec_left, baseChangePoint, pullback.lift_fst,
        tensorCentre_left_eq ηX hL R l hl r hr]
      exact Category.assoc _ _ _
    · have h := l.w
      change l.left ≫ pullback.snd X.toOver.hom (spec K k).hom = (spec k R.integers).hom at h
      change ((specMap r).left ≫ l.left) ≫ pullback.snd X.toOver.hom (spec K k).hom = _
      rw [Category.assoc, h, (specMap r).w, SmoothProjCurve.rationalPointOfSpec_left,
        baseChangePoint, pullback.lift_snd, specMap_id, Over.id_left]
      simp only [SAV.spec, Over.mk_hom, Algebra.algebraMap_self, CommRingCat.ofHom_id,
        Spec.map_id, Over.mk_left]
  refine (congrArg (specializeAt (ofTC J) hL R) hz.symm).trans ?_
  rw [specializeAt_map _ hL R r]
  change Additive.ofMul (specMap r ≫ l ≫ a) = _
  rw [← Category.assoc, he, Category.assoc]

/-- Abel's theorem and Jacobi inversion from the vanishing of the specialization sums
on principal divisors when a fixed positive multiple vanishes. -/
theorem JacobianData.abel_jacobi_of_trace {X : SmoothProjCurve K}
    (htrace : ∀ (A : SAV.AbVar k) (hL : TauCeti.IsFunctionField k L) (x : A.Point L) {n : ℕ}, 0 < n →
      (∀ f : Lˣ, n • abelSum (fun R ↦ specializeAt A hL R x) (TauCeti.Divisor.principal hL f) = 0) →
      ∀ f : Lˣ, abelSum (fun R ↦ specializeAt A hL R x) (TauCeti.Divisor.principal hL f) = 0)
    (𝒥 : JacobianData K X) (ηX : spec K E ⟶ X.toOver) (hflat : Flat ηX.left)
    (hmono : Mono ηX.left) (hL : TauCeti.IsFunctionField k L) (y₀ : X.Point k) :
    let α := fun R : TauCeti.Place k L ↦
      abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k y₀) (AlgHom.id K k) (tensorCentre ηX hL R)
    (∀ f : Lˣ, abelSum α (TauCeti.Divisor.principal hL f) = 0) ∧
    (∀ D : TauCeti.Divisor k L, TauCeti.Divisor.degree D = 0 → abelSum α D = 0 →
      ∃ f : Lˣ, TauCeti.Divisor.principal hL f = D) ∧
    ∀ a : (ofTC 𝒥.J).Point k, ∃ D : TauCeti.Divisor k L,
      TauCeti.Divisor.degree D = 0 ∧ abelSum α D = a := by
  intro α
  let G := ofTC (𝒥.J.baseChange k)
  let α' : TauCeti.Place k L → G.Point k := fun R ↦ Additive.ofMul
    (CartesianMonoidalCategory.toUnit (SAV.spec k k) ≫
      X.rationalPointOfSpec (tensorCentre ηX hL R) ≫ 𝒥.abelJacobi k y₀)
  let x : G.Point L :=
    Additive.ofMul (tensorGenericPoint (k := k) (L := L) ηX ≫ 𝒥.abelJacobi k y₀)
  let e := baseChangeAbVarPointEquiv (E := k) (L := k) 𝒥.J
  have hα' : α' = fun R ↦ specializeAt G hL R x :=
    funext fun R ↦ (specializeAt_genericPoint ηX hL _ _ R).symm
  have hα (D : TauCeti.Divisor k L) : abelSum α D = e.symm (abelSum α' D) :=
    (congrArg (fun β ↦ abelSum β D) (funext fun R ↦ abelValue_id_eq' 𝒥.J _ _)).trans
      (AbelTrace.map_abelSum' e.symm.toAddMonoidHom α' D).symm
  obtain ⟨n, B, _, h, hn, hker, hprin, hinj, hsurj⟩ :=
    AlbanesePicard.exists_picard_comparison 𝒥 ηX hflat hmono hL y₀
  have h1 (f : Lˣ) : abelSum α' (TauCeti.Divisor.principal hL f) = 0 := by
    have h2 := htrace G hL x hn
      (fun g ↦ by rw [← hα']; exact hker _ (hprin g)) f
    rw [← hα'] at h2
    exact h2
  refine ⟨fun f ↦ by rw [hα, h1, map_zero], fun D hD h0 ↦ hinj D hD ?_, fun p ↦ ?_⟩
  · have h2 : abelSum α' D = 0 := e.symm.injective (by rw [← hα, h0, map_zero])
    change h (abelSum α' D) = 0
    rw [h2, map_zero]
  · obtain ⟨z, hz⟩ := Standard.nsmul_surjective G hn (e p)
    obtain ⟨D, hD, hDz⟩ := hsurj (h z)
    replace hDz : h (abelSum α' D) = h z := hDz
    have H := hker (z - abelSum α' D) (by rw [map_sub, hDz, sub_self])
    rw [smul_sub, sub_eq_zero] at H
    refine ⟨n • D, by rw [map_nsmul, hD, nsmul_zero], ?_⟩
    rw [hα, map_nsmul, ← H]
    exact (congrArg e.symm hz).trans (e.symm_apply_apply p)

end SectionConjecture
