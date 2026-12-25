import SectionConjecture.PartI.AbelPoint
import SectionConjecture.PartI.AbelClass
import SectionConjecture.PartI.CentreModel
import SectionConjecture.PartI.PicardEvaluation
import SectionConjecture.Foundations.LogHom
import SectionConjecture.Standard.AlbaneseBridge
import SectionConjecture.Standard.PointedAlbanese
import SectionConjecture.Standard.IsogenyFactor
import SectionConjecture.Standard.AbelTrace
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.IsogenyProof
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualProof

/-!
# The Albanese variety and the Picard realization

`exists_picard_comparison`: for a Jacobian of `X/K` and algebraically closed `k/K`, there is a
homomorphism from `J_k(k)` to `Pic⁰(X_k)`, with kernel of finite exponent, that takes the Abel sum of
a degree-zero divisor to its class.
-/

namespace SectionConjecture.AlbanesePicard

open CategoryTheory Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.AGp
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
open TauCeti.AlgebraicGeometry
open SectionConjecture.PicBaseChange
open AbelKummer ConstantExtension
open JacobianExistence (asTC model_group IsAbPart exists_abPart pointed_albanese)
open LogBound.Vertical (model model_abVar base points)
open scoped CategoryTheory.MonObj TensorProduct

noncomputable section

variable {K k : Type} [Field K] [Field k]

private theorem model_zero' (A : AbelianVariety K) :
    η[A.toOver].left = (model (ofTC A)).zeroHom.hom :=
  (congrArg (fun t : GrpObj A.toOver ↦ t.toMonObj.one.left) (model_group A)).symm

private theorem exists_tcHom' {A B : AbelianVariety K} (ψ : model (ofTC A) ⟶ model (ofTC B)) :
    ∃ Ψ : A ⟶ B, AbelianVariety.Hom.toOverHom Ψ = ψ.asOver := by
  have h : @IsMonHom _ _ _ A.toOver B.toOver (model (ofTC A)).overGrp.toMonObj
      (model (ofTC B)).overGrp.toMonObj ψ.asOver := inferInstanceAs (IsMonHom ψ.asOver)
  rw [model_group A, model_group B] at h
  let f : A.toOver ⟶ B.toOver := ψ.asOver
  have hf : IsMonHom f := h
  exact ⟨AbelianVariety.Hom.mk' f (IsMonHom.one_hom f) (IsMonHom.mul_hom f),
    AbelianVariety.Hom.toOverHom_mk' f _ _⟩

private lemma zeroHom_comp' {A B : AGp (Sp k)} (f : A ⟶ B) :
    A.zeroHom ≫ f.alg = B.zeroHom := by
  apply SFT.Hom.ext
  have h := congrArg Sec.hom (map_zero (Sec.map f (s := 𝟙 (Sp k))))
  rw [Sec.map_hom, Sec.zero_sec_hom, Sec.zero_sec_hom, Category.id_comp, Category.id_comp] at h
  exact h

local instance isMonHom_toOverHom_ofTC' {A B : AbelianVariety K} (f : A ⟶ B) :
    IsMonHom (M := (ofTC A).sch) (N := (ofTC B).sch) (AbelianVariety.Hom.toOverHom f) :=
  inferInstanceAs (IsMonHom (AbelianVariety.Hom.toOverHom f))

private theorem coheight_eq_one_of_section (X : SmoothProjCurve K)
    [IsIntegral X.toOver.left] {p : Sp K ⟶ X.toOver.left}
    (hp : p ≫ X.toOver.hom = 𝟙 _) : Order.coheight (p (⊥ : PrimeSpectrum K)) = 1 := by
  let x := p (⊥ : PrimeSpectrum K)
  have hxcl : IsClosed ({x} : Set X.toOver.left) :=
    (congrArg (fun z : PrimeSpectrum K ↦ IsClosed ({p z} : Set X.toOver.left))
      (Subsingleton.elim _ _)).mp (TauCeti.AlgebraicGeometry.isClosed_singleton_of_section hp)
  have hle : Order.coheight x ≤ 1 := by
    exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim x).trans X.dim_eq_one.le
  refine le_antisymm hle (Order.one_le_iff_ne_zero.mpr fun hzero ↦ ?_)
  have hs : genericPoint X.toOver.left ⤳ x := genericPoint_specializes x
  have hxg : x = genericPoint X.toOver.left :=
    (Specializes.antisymm ((Order.coheight_eq_zero.mp hzero) hs) hs).eq
  have hxy (y : X.toOver.left) : y = x := by
    have h : x ⤳ y := hxg ▸ genericPoint_specializes y
    exact Set.mem_singleton_iff.mp (h.mem_closed hxcl (Set.mem_singleton x))
  exact (not_le_of_gt zero_lt_one) (X.dim_eq_one ▸
    (show topologicalKrullDim X.toOver.left ≤ 0 by
      rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
      exact iSup_le fun y ↦ by rw [hxy y, hzero]; exact le_rfl))

private def rationalDivisor' (X : SmoothProjCurve K) [IsIntegral X.toOver.left]
    {p : Sp K ⟶ X.toOver.left} (hp : p ≫ X.toOver.hom = 𝟙 _) : X.toSFT.X.PrimeDiv :=
  ⟨p (⊥ : PrimeSpectrum K), coheight_eq_one_of_section X hp⟩

/-- Maps from a reduced scheme lift through the abelian part. -/
lemma factor_of_isReduced {C E : AGp (Sp k)} {i : C ⟶ E} (h : IsAbPart i)
    {Z : SchFT k} [IsReduced Z.X] (φ : Z ⟶ E.alg) : ∃ φ' : Z ⟶ C.alg, φ' ≫ i.alg = φ := by
  have := h.closed
  have := h.surj
  have : IsIso (pullback.fst φ.hom i.alg.hom) := isIso_of_isClosedImmersion_of_surjective _
  let l := inv (pullback.fst φ.hom i.alg.hom) ≫ pullback.snd φ.hom i.alg.hom
  have hl : l ≫ i.alg.hom = φ.hom := by
    dsimp only [l]
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
  exact ⟨⟨l, by rw [← i.alg.over, ← Category.assoc, hl, φ.over]⟩, SFT.Hom.ext hl⟩

/-- A homomorphism to `asTC A` as a homomorphism of algebraic groups. -/
theorem exists_agpHom_of_toAsTC {J : AbelianVariety k} {A : AGp (Sp k)} (hA : A.AbVar)
    (Ψ : J ⟶ asTC hA) :
    ∃ ψ : model (ofTC J) ⟶ A, ψ.asOver = AbelianVariety.Hom.toOverHom Ψ := by
  have h : @IsMonHom _ _ _ J.toOver A.over (model (ofTC J)).overGrp.toMonObj
      A.overGrp.toMonObj (AbelianVariety.Hom.toOverHom Ψ) := by
    rw [model_group J]
    change IsMonHom (AbelianVariety.Hom.toOverHom Ψ)
    infer_instance
  exact @AGp.exists_asOver _ (model (ofTC J)) A (AbelianVariety.Hom.toOverHom Ψ) h

/-- A surjection `Θ : G → C` onto an abelian variety whose dual surjects onto `G` has kernel of
finite exponent on points. -/
theorem exists_nsmul_eq_zero {G : AbelianVariety k} {C J' : AGp (Sp k)} {Q : Bi C J'}
    (q : IsDual C J' Q) (Θ : G ⟶ asTC q.left)
    (hΘ : Surjective (AbelianVariety.Hom.toOverHom Θ).left)
    (Ψ : J' ⟶ model (ofTC G)) (hΨ : Surjective Ψ.alg.hom) :
    ∃ n : ℕ, 0 < n ∧ ∀ x : (ofTC G).Point k,
      AV.homPoint (A := ofTC G) (A' := ofTC (asTC q.left))
        (AbelianVariety.Hom.toOverHom Θ) k x = 0 → n • x = 0 := by
  obtain ⟨f, hf⟩ := DualTheory.isogenous q
  obtain ⟨h₀, hh₀⟩ := exists_agpHom_of_toAsTC q.left Θ
  have h1 : Surjective h₀.alg.hom := by rw [← AGp.asOver_left, hh₀]; exact hΘ
  have h2 : Surjective f.alg.hom := hf.surj
  let ε : model (ofTC G) ⟶ model (ofTC G) := h₀ ≫ f ≫ Ψ
  have hs : Surjective ε.alg.hom := by
    change Surjective (h₀ ≫ f ≫ Ψ).alg.hom
    rw [comp_alg, comp_alg, SFT.comp_hom, SFT.comp_hom]
    infer_instance
  have hε := AGp.IsogenyTheory.of_surjective (model_abVar _) (model_abVar _) ε hs le_rfl
  obtain ⟨n, g, hn, hfg, -⟩ := IsogenyTheory.quasiInv hε
  let s := base k k
  let pC : (ofTC (asTC q.left)).Point k ≃+ C.pt s :=
    { toEquiv := Additive.toMul.trans (C.evalOver s)
      map_add' := fun x y ↦ C.evalOver_mul (Additive.toMul x) (Additive.toMul y) }
  refine ⟨n, Nat.pos_of_ne_zero hn, fun x hx ↦ (points (ofTC G) k).injective ?_⟩
  have h0 : h₀.pt (base k k) (points (ofTC G) k x) = 0 := by
    refine (AGp.evalOver_asOver (s := s) h₀ (Additive.toMul x)).symm.trans ?_
    rw [hh₀]
    exact (congrArg pC hx).trans (map_zero pC)
  have h := AGp.congr_pt hfg (points (ofTC G) k x)
  simp only [ε, AGp.comp_pt, AGp.nsmul_pt, AGp.id_pt, AddMonoidHom.comp_apply,
    AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply, h0, map_zero] at h
  rw [map_nsmul, map_zero]
  exact h.symm

/-- The class map of `SmoothProjCurve.geometric_divisor_classes` kills principal divisors. -/
theorem toPic_principal {k L : Type} [Field k] [Field L] [Algebra k L]
    (hL : TauCeti.IsFunctionField k L) {Y : Scheme.{0}} [IsIntegral Y]
    [AlgebraicGeometry.IsNoetherian Y] (reg : ∀ z, IsRegularLocalRing (Y.Os z))
    (e : TauCeti.Place k L ≃ Y.PrimeDiv) (t : L ≃+* Y.functionField)
    (ht : ∀ (R : TauCeti.Place k L) (f : L), f ≠ 0 → R.ord f = Y.ord (t f) (e R).val)
    (φ : TauCeti.Divisor k L →+ Y.Pic)
    (hφ : ∀ R, φ (Finsupp.single R 1) = Scheme.WeilDiv.toPic reg (Finsupp.single (e R) 1))
    (f : Lˣ) : φ (TauCeti.Divisor.principal hL f) = 0 := by
  let d : TauCeti.Divisor k L ≃+ Y.WeilDiv := Finsupp.domCongr e
  have hd (D : TauCeti.Divisor k L) : φ D = Scheme.WeilDiv.toPic reg (d D) := by
    induction D using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add D E hD hE => simp only [map_add, hD, hE]
    | single R n =>
      have h1 : (Finsupp.single R n : TauCeti.Divisor k L) = n • Finsupp.single R 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      have h2 : d (Finsupp.single R 1) = Finsupp.single (e R) 1 :=
        Finsupp.equivMapDomain_single e R 1
      rw [h1, map_zsmul, map_zsmul, map_zsmul, hφ, h2]
  have hdiv : d (TauCeti.Divisor.principal hL f) = (1 : Y.Line).divisor (t (f : L)) := by
    apply Finsupp.ext
    intro z
    have h1 : d (TauCeti.Divisor.principal hL f) z =
        (TauCeti.Divisor.principal hL f).coeff (e.symm z) := rfl
    refine h1.trans ?_
    rw [TauCeti.Divisor.coeff_principal, ht _ _ f.ne_zero, e.apply_symm_apply,
      LineBundle.divisor_apply, LineBundle.fiberValue, LineBundle.weight_one, div_one]
  rw [hd, hdiv, Scheme.WeilDiv.toPic_divisor reg _ ((map_ne_zero t).mpr f.ne_zero),
    Scheme.pic_one]

/-- If `j (α R) = φ R - u` at every place, then `j` of an Abel sum is `φ D - deg D • u`. -/
theorem map_abelSum_eq_sub {k L A H : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k]
    [AddCommGroup A] [AddCommGroup H] (hL : TauCeti.IsFunctionField k L)
    (α : TauCeti.Place k L → A) (j : A →+ H) (φ : TauCeti.Divisor k L →+ H) (u : H)
    (hval : ∀ R, j (α R) = φ (Finsupp.single R 1) - u) (D : TauCeti.Divisor k L) :
    j (abelSum α D) = φ D - TauCeti.Divisor.degree D • u := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D E h h' =>
    rw [map_add, map_add, h, h', map_add, TauCeti.Divisor.degree_add, add_smul]
    abel
  | single R n =>
    have hR := R.degree_eq_one_of_isAlgClosed_of_isFunctionField hL
    rw [abelSum_single, map_zsmul, hval, smul_sub, ← map_zsmul,
      TauCeti.Divisor.degree_single, hR, Nat.cast_one, mul_one,
      Finsupp.smul_single, smul_eq_mul, mul_one]

set_option maxHeartbeats 400000 in
/-- Albanese uniqueness against the Picard realization (J. S. Milne, *Jacobian Varieties*,
Proposition 6.1), up to a fixed exponent `n`: the Abel sums over degree-zero divisors map onto a
group `B`, with exactly the principal divisors going to zero, and `n` kills the kernel of
`J_k(k) → B`. -/
theorem exists_picard_comparison {E L : Type} [Field E] [Algebra K E] [Algebra K k]
    [IsAlgClosed k] [Field L] [Algebra k L] [Algebra (k ⊗[K] E) L]
    [IsScalarTower k (k ⊗[K] E) L] [IsFractionRing (k ⊗[K] E) L] {X : SmoothProjCurve K}
    (𝒥 : JacobianData K X) (ηX : SAV.spec K E ⟶ X.toOver) (hflat : Flat ηX.left)
    (hmono : Mono ηX.left) (hL : TauCeti.IsFunctionField k L) (y₀ : X.Point k) :
    let G := ofTC (𝒥.J.baseChange k)
    let α' : TauCeti.Place k L → G.Point k := fun R ↦ Additive.ofMul
      (CartesianMonoidalCategory.toUnit (SAV.spec k k) ≫
        X.rationalPointOfSpec (tensorCentre ηX hL R) ≫ 𝒥.abelJacobi k y₀)
    ∃ (n : ℕ) (B : Type) (_ : AddCommGroup B) (h : G.Point k →+ B), 0 < n ∧
      (∀ x, h x = 0 → n • x = 0) ∧
      (∀ f : Lˣ, h (abelSum α' (TauCeti.Divisor.principal hL f)) = 0) ∧
      (∀ D, TauCeti.Divisor.degree D = 0 → h (abelSum α' D) = 0 →
        ∃ f : Lˣ, TauCeti.Divisor.principal hL f = D) ∧
      ∀ b, ∃ D, TauCeti.Divisor.degree D = 0 ∧ h (abelSum α' D) = b := by
  intro G α'
  have : IsIntegral X.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  let i := (SAV.spec k k).hom
  have hi : i = 𝟙 _ := by simp [i, SAV.spec]
  let s : (Sp k).pt k := ⟨i⟩
  let Y := X.baseChangeModel k
  have : IsIntegral Y.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton Y.toOver.hom
  have : AlgebraicGeometry.IsNoetherian Y.toOver.left := Y.toOver.hom.noetherian_dom
  let reg (z : Y.toSFT.X) : IsRegularLocalRing (Y.toSFT.X.Os z) :=
    (Y.toOver.hom.smoothAt z).isRegularLocalRing
  have hd : Order.krullDim (X.sftBaseChange k).X = 1 := by
    change Order.krullDim Y.toOver.left = 1
    rw [← Scheme.topologicalKrullDim_eq]; exact Y.dim_eq_one
  let c : SFT.Cart i Y.toSFT (X.sftBaseChange k) :=
    (SFT.Cart.id (X.sftBaseChange k)).cast hi.symm
  have hcart (u : Over.mk i ⟶ PicCore.over (X.sftBaseChange k)) : (cartLift c u).hom = u.left :=
    c.pb.hom_ext ((c.pb.lift_fst ..).trans (Category.comp_id _).symm)
      ((c.pb.lift_snd ..).trans ((Over.w u).trans hi).symm)
  let q : star k ⟶ X.sftBaseChange k := ⟨y₀.left, Over.w y₀⟩
  have hq : q.hom ≫ c.hom = i ≫ q.hom := by
    change q.hom ≫ 𝟙 _ = i ≫ q.hom
    rw [hi, Category.comp_id, Category.id_comp]
  let QB : Y.toSFT.X.PrimeDiv := rationalDivisor' Y (p := q.hom) q.over
  -- The Picard realization, its abelian part `C`, and the dual `J'` of `C`.
  obtain ⟨E₀, P, hp, hc₀, r, ψ, hψ⟩ := X.exists_picardAbel_sftBaseChange k q
  have : IsProper E₀.alg.π := hp.isProper
  have : GeometricallyConnected E₀.alg.π := hc₀
  obtain ⟨C, ιC, hιC⟩ := exists_abPart E₀
  obtain ⟨J', Q, qd⟩ := DualTheory.exists_dual hιC.ab
  obtain ⟨b, hb, hu⟩ := pointed_albanese r hιC qd
  have : IsReduced (X.sftBaseChange k).X := Smooth.isReduced (X.sftBaseChange k).π
  obtain ⟨ψ', hψ'⟩ :=
    factor_of_isReduced hιC (⟨ψ.left, Over.w ψ⟩ : X.sftBaseChange k ⟶ E₀.alg)
  have hψιC : ψ'.hom ≫ ιC.alg.hom = ψ.left := congrArg SFT.Hom.hom hψ'
  have hbase : q ≫ ψ' = C.zeroHom := by
    have := hιC.closed
    apply SFT.Hom.ext
    apply (cancel_mono ιC.alg.hom).mp
    let tq : Over.mk i ⟶ PicCore.over (X.sftBaseChange k) :=
      Over.homMk q.hom (q.over.trans hi.symm)
    have h0 : (secOver E₀ (Over.mk i)).symm (tq ≫ ψ) = 0 := by
      apply r.onField_injective c
      rw [hψ c reg tq q hq QB QB (by rw [hcart]; rfl) rfl, sub_self, map_zero, map_zero]
    have h1 : tq ≫ ψ = secOver E₀ (Over.mk i) 0 := (Equiv.symm_apply_eq _).mp h0
    have h2 : q.hom ≫ ψ.left = E₀.zeroHom.hom :=
      (congrArg Over.Hom.left h1).trans (Sec.zero_sec_hom.trans
        ((congrArg (· ≫ E₀.zeroHom.hom) hi).trans (Category.id_comp _)))
    calc (q ≫ ψ').hom ≫ ιC.alg.hom = q.hom ≫ ψ'.hom ≫ ιC.alg.hom := Category.assoc _ _ _
      _ = q.hom ≫ ψ.left := congrArg (q.hom ≫ ·) hψιC
      _ = E₀.zeroHom.hom := h2
      _ = C.zeroHom.hom ≫ ιC.alg.hom := (congrArg SFT.Hom.hom (zeroHom_comp' ιC)).symm
  -- The universal property of `𝒥` gives `Θ : J_k → C`.
  let a := 𝒥.abelJacobi k y₀
  have ha := 𝒥.isAlbanese k y₀
  let f' : X.baseChange k ⟶ (asTC qd.left).toOver := Over.homMk ψ'.hom ψ'.over
  have hf' : y₀ ≫ f' = η[(asTC qd.left).toOver] :=
    Over.OverMorphism.ext (congrArg SFT.Hom.hom hbase)
  let Θ := ha.lift f' hf'
  -- Both `(J_k, a)` and `(J', b)` are Albanese, so `Ψ : J' → J_k` is surjective.
  let a' : X.sftBaseChange k ⟶ (model G).alg := ⟨a.left, Over.w a⟩
  obtain ⟨Ψ, hΨ, -⟩ := hu (model G) (model_abVar G) a'
    (SFT.Hom.ext ((congrArg Over.Hom.left ha.comp_eq_one).trans (model_zero' _)))
  let g' : X.baseChange k ⟶ (asTC qd.right).toOver := Over.homMk b.hom b.over
  have hg' : y₀ ≫ g' = η[(asTC qd.right).toOver] :=
    Over.OverMorphism.ext (congrArg SFT.Hom.hom hb)
  obtain ⟨Φ, hΦ⟩ := exists_agpHom_of_toAsTC qd.right (ha.lift g' hg')
  obtain ⟨Ω, hΩ⟩ := exists_tcHom' (Φ ≫ Ψ)
  have h6 : a' ≫ Φ.alg = b := by
    apply SFT.Hom.ext
    change a.left ≫ Φ.asOver.left = b.hom
    rw [hΦ]
    exact congrArg Over.Hom.left (ha.fac g' hg')
  have h8 : a' ≫ (Φ ≫ Ψ).alg = a' := by rw [comp_alg, ← Category.assoc, h6, hΨ]
  have hΩ1 : Ω = 𝟙 _ := by
    apply ha.hom_ext
    rw [hΩ, AbelianVariety.Hom.toOverHom_id, Category.comp_id]
    exact Over.OverMorphism.ext (congrArg SFT.Hom.hom h8)
  have hs : Surjective (Φ ≫ Ψ).alg.hom := by
    have h9 : (Φ ≫ Ψ).asOver = 𝟙 _ :=
      hΩ.symm.trans ((congrArg AbelianVariety.Hom.toOverHom hΩ1).trans
        (AbelianVariety.Hom.toOverHom_id _))
    have h10 : (Φ ≫ Ψ).alg.hom = 𝟙 _ := congrArg Over.Hom.left h9
    rw [h10]; infer_instance
  rw [comp_alg, SFT.comp_hom] at hs
  have hΨs : Surjective Ψ.alg.hom := Surjective.of_comp Φ.alg.hom Ψ.alg.hom
  -- On points, `Θ` followed by `C ⊆ E₀` is the divisor class.
  let h := AV.homPoint (A := ofTC (𝒥.J.baseChange k)) (A' := ofTC (asTC qd.left))
    (AbelianVariety.Hom.toOverHom Θ) k
  let sec : (ofTC (asTC qd.left)).Point k ≃+ Sec C i := (Sec.pushOver (E := C) (s := i)).symm
  let m : Sec C i →+ Sec E₀ i := Sec.map ιC
  have hm : Function.Injective m := by
    have := hιC.closed
    intro x y hxy
    apply Sec.ext
    apply (cancel_mono ιC.alg.hom).mp
    have h1 := congrArg Sec.hom hxy
    change (Sec.map ιC x).hom = (Sec.map ιC y).hom at h1
    rwa [Sec.map_hom, Sec.map_hom] at h1
  let j := (r.onField c).comp (m.comp sec.toAddMonoidHom)
  have hj : Function.Injective j := (r.onField_injective c).comp (hm.comp sec.injective)
  obtain ⟨e, t, he, ht, hcen⟩ := exists_centre_model hL X ηX hflat hmono
  have hdY : Order.krullDim Y.toSFT.X ≤ 1 := by
    rw [← Scheme.topologicalKrullDim_eq]; exact Y.dim_eq_one.le
  obtain ⟨φ, hφ, hker, hsurj⟩ :=
    SmoothProjCurve.geometric_divisor_classes (s := s) hL r hd c reg hdY e t he ht
  let u := Scheme.WeilDiv.toPic reg (Finsupp.single QB 1)
  have hval (R : TauCeti.Place k L) : j (h (α' R)) = φ (Finsupp.single R 1) - u := by
    let pR : star k ⟶ X.sftBaseChange k :=
      ⟨(X.rationalPointOfSpec (tensorCentre ηX hL R)).left, Over.w _⟩
    let tR : Over.mk i ⟶ PicCore.over (X.sftBaseChange k) :=
      Over.homMk pR.hom (pR.over.trans hi.symm)
    have hsec : m (sec (h (α' R))) = (secOver E₀ (Over.mk i)).symm (tR ≫ ψ) := by
      apply (secOver E₀ (Over.mk i)).eq_symm_apply.mpr
      apply Over.OverMorphism.ext
      change (Sec.map ιC (sec (h (α' R)))).hom = pR.hom ≫ ψ.left
      rw [Sec.map_hom]
      have h1 : a.left ≫ (AbelianVariety.Hom.toOverHom Θ).left = ψ'.hom :=
        congrArg Over.Hom.left (ha.fac f' hf')
      have h3 : (CartesianMonoidalCategory.toUnit (SAV.spec k k)).left = 𝟙 _ := by simp [SAV.spec]
      change (((CartesianMonoidalCategory.toUnit (SAV.spec k k)).left ≫ pR.hom ≫ a.left) ≫
        (AbelianVariety.Hom.toOverHom Θ).left) ≫ ιC.alg.hom = pR.hom ≫ ψ.left
      rw [h3, Category.id_comp]
      calc ((pR.hom ≫ a.left) ≫ (AbelianVariety.Hom.toOverHom Θ).left) ≫ ιC.alg.hom
          = pR.hom ≫ (a.left ≫ (AbelianVariety.Hom.toOverHom Θ).left) ≫ ιC.alg.hom := by
            exact (congrArg (fun f ↦ f ≫ ιC.alg.hom)
              (Category.assoc pR.hom a.left (AbelianVariety.Hom.toOverHom Θ).left)).trans
                (Category.assoc pR.hom _ ιC.alg.hom)
        _ = pR.hom ≫ ψ'.hom ≫ ιC.alg.hom := congrArg (fun f ↦ pR.hom ≫ f ≫ ιC.alg.hom) h1
        _ = pR.hom ≫ ψ.left := congrArg (pR.hom ≫ ·) hψιC
    change r.onField c (m (sec _)) =
      φ (Finsupp.single R 1) - Scheme.WeilDiv.toPic reg (Finsupp.single QB 1)
    rw [hsec, hφ, ← map_sub]
    exact hψ c reg tR q hq (e R) QB (by rw [hcart]; exact hcen R) rfl
  have hsurj' (x : (ofTC (asTC qd.left)).Point k) :
      ∃ D, TauCeti.Divisor.degree D = 0 ∧ φ D = j x := by
    obtain ⟨D, hD, hx⟩ := hsurj (Sec.toPt (m (sec x)))
    refine ⟨D, hD, hx.trans ?_⟩
    change r.onField c (Sec.toPt.symm (Sec.toPt (m (sec x)))) = _
    rw [AddEquiv.symm_apply_apply]
    rfl
  obtain ⟨hA, hB⟩ := abelSum_classes hL (fun R ↦ h (α' R)) j hj φ u hval hker hsurj'
  have hh (D : TauCeti.Divisor k L) : h (abelSum α' D) = abelSum (fun R ↦ h (α' R)) D :=
    AbelTrace.map_abelSum' h α' D
  have hhs : Function.Surjective h := fun y ↦ by
    obtain ⟨D, -, hD⟩ := hB y
    exact ⟨_, (hh D).trans hD⟩
  have hΘ : Surjective (AbelianVariety.Hom.toOverHom Θ).left :=
    Standard.IsogenyFactor.surjective_of_points (A := ofTC (𝒥.J.baseChange k))
      (Q := ofTC (asTC qd.left)) (f := h) (φ := AbelianVariety.Hom.toOverHom Θ) (fun _ ↦ rfl) hhs
  obtain ⟨n, hn, hker'⟩ := exists_nsmul_eq_zero qd Θ hΘ Ψ hΨs
  refine ⟨n, (ofTC (asTC qd.left)).Point k, inferInstance, h, hn, hker', fun f ↦ ?_,
    fun D hD h0 ↦ hA D hD ((hh D).symm.trans h0),
    fun y ↦ (hB y).imp fun D hD ↦ ⟨hD.1, (hh D).trans hD.2⟩⟩
  rw [hh]
  apply hj
  rw [map_zero, map_abelSum_eq_sub hL _ j φ u hval, toPic_principal hL reg e t ht φ hφ,
    TauCeti.Divisor.degree_principal, zero_smul, sub_zero]

end

end SectionConjecture.AlbanesePicard
