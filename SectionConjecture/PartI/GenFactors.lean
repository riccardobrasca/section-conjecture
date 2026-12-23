import SectionConjecture.AbelianVarieties.Local.Readout
import SectionConjecture.AbelianVarieties.Local.Existence
import SectionConjecture.PartI.JointLogs
import SectionConjecture.PartI.OmissionLevel

/-!
# Transfer of the logarithmic test to the factor (draft Thm 7.5, proof)

Draft §7, proof of Thm 7.5 (`thm:cutoff`), third paragraph: "For a tuple at level `n ≥ b`,
the logarithm condition passes down to level `b` by norm and then through the factor
projection by functoriality. Under Weil restriction `B(ℚ) = F_b(K)` and
`B(ℚ_ℓ) = ∏_{v∣ℓ} F_b(K_v)`." Draft §6, last paragraph: the norm takes `b_n(y)` to
`[p^{2g(n-b)}] b_b(y_b)`, and the test "passes down". This file proves these steps for
`JointLogTest` and assembles the `passes` field of `OmissionLevel`.
-/

open SAV Filter Topology CategoryTheory IsDedekindDomain NumberField
open scoped MonObj

namespace SectionConjecture.AV

noncomputable section

variable {k : Type} [Field k] {A B : AbVar k}

/-- Points pushed along a homomorphism of abelian varieties (draft §6 norm, §7 factor
projection). Same pattern as `Subvariety.embed`. -/
def pushHom (φ : A.sch ⟶ B.sch) [IsMonHom φ] (R : Type) [CommRing R] [Algebra k R] :
    A.Point R →+ B.Point R where
  toFun x := Additive.ofMul (Additive.toMul x ≫ φ)
  map_zero' := congrArg Additive.ofMul (MonObj.one_comp φ)
  map_add' x y := congrArg Additive.ofMul
    (MonObj.mul_comp (Additive.toMul x) (Additive.toMul y) φ)

/-- Pushing points along a homomorphism commutes with extension of scalars. -/
theorem pushHom_map (φ : A.sch ⟶ B.sch) [IsMonHom φ] {R S : Type} [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S] (e : R →ₐ[k] S) (x : A.Point R) :
    pushHom φ S (A.map e x) = B.map e (pushHom φ R x) := by
  show Additive.ofMul ((specMap e ≫ Additive.toMul x) ≫ φ) =
    Additive.ofMul (specMap e ≫ Additive.toMul x ≫ φ)
  rw [Category.assoc]

namespace OriginChart

/-- **Functoriality of the logarithm.** A homomorphism `φ` acts on logarithms through one
`L`-linear map between the chart coordinate spaces. Draft §7, proof of Thm 7.5 ("through
the factor projection by functoriality"); draft §6 (norm). Same method as
`exists_log_coordinate`, with `Local.readout` applied to `C.inclusion ≫ φ`. -/
theorem exists_logMap (φ : A.sch ⟶ B.sch) [IsMonHom φ] (C : OriginChart A) (D : OriginChart B)
    (L : Type) [NormedField L] [Algebra k L] :
    ∃ Λ : (C.R → L) →ₗ[L] (D.R → L), ∀ {P : A.Point L} {z : C.R → L},
      C.HasLog P z → D.HasLog (pushHom φ L P) (Λ z) := by
  classical
  have h0 : specMap (C.atZero L) ≫ (C.inclusion ≫ φ) = Additive.toMul (0 : B.Point L) := by
    have h := congrArg Additive.toMul (C.point_atZero (L := L))
    change specMap (C.atZero L) ≫ C.inclusion = (1 : spec k L ⟶ A.sch) at h
    rw [← Category.assoc, h]
    exact MonObj.one_comp φ
  obtain ⟨c⟩ := Local.readout D (C.inclusion ≫ φ) (C.atZero L) h0
  have hc0 : c.get (C.atZero L) = D.atZero L := by
    apply D.toChart.point_injective
    apply Additive.toMul.injective
    rw [c.point _ c.nonzero, h0, D.point_atZero]
  choose s m hs using c.repr
  let a (t : D.R) : C.R := s t - algebraMap k C.R (D.origin t) * c.den ^ m t
  have ha (x : C.R →ₐ[k] L) (hx : x c.den ≠ 0) (t : D.R) :
      x (a t) = (c.get x t - D.atZero L t) * x c.den ^ m t := by
    rw [sub_mul, (eq_div_iff (pow_ne_zero (m t) hx)).mp (hs t x hx)]
    simp only [a, map_sub, map_mul, map_pow, AlgHom.commutes]
    rfl
  have ha0 (t : D.R) : C.atZero L (a t) = 0 := by
    rw [ha _ c.nonzero t, hc0, sub_self, zero_mul]
  let d (t : D.R) : L := C.atZero L c.den ^ m t
  have hd (t : D.R) : d t ≠ 0 := pow_ne_zero _ c.nonzero
  let Λ : (C.R → L) →ₗ[L] (D.R → L) :=
    LinearMap.pi fun t ↦ (d t)⁻¹ • (LinearMap.proj (a t) : (C.R → L) →ₗ[L] L)
  refine ⟨Λ, fun {P z} h ↦ ?_⟩
  obtain ⟨u, hu, hz⟩ := h
  have hden : ∀ᶠ n in atTop, u n c.den ≠ 0 :=
    (hz c.den).1.eventually (eventually_ne_nhds c.nonzero)
  refine ⟨fun n ↦ c.get (u n), ?_, fun t ↦ ⟨?_, ?_⟩⟩
  · filter_upwards [hu, hden] with n hn hn'
    apply Additive.toMul.injective
    rw [c.point _ hn', ← Category.assoc]
    change Additive.toMul (C.toChart.point (u n)) ≫ φ = _
    rw [hn]
    exact congrArg Additive.toMul (map_nsmul (pushHom φ L) n.factorial P)
  · have h := c.tendsto (x := u) (fun r ↦ (hz r).1) t
    rwa [hc0] at h
  · have hlim := (hz (a t)).2.div ((hz c.den).1.pow (m t)) (hd t)
    have hΛ : Λ z t = z (a t) / d t := by
      show (d t)⁻¹ • z (a t) = z (a t) / d t
      rw [smul_eq_mul, div_eq_inv_mul]
    rw [hΛ]
    refine hlim.congr' ?_
    filter_upwards [hden] with n hn
    show (u n (a t) - C.atZero L (a t)) / (n.factorial : L) / u n c.den ^ m t =
      (c.get (u n) t - D.atZero L t) / (n.factorial : L)
    rw [ha0, sub_zero, ha _ hn t, mul_div_right_comm,
      mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]

end OriginChart

end

end SectionConjecture.AV

namespace SectionConjecture.PartI

open AV

noncomputable section

local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

variable {K : Type} [Field K] [NumberField K]

/-- The finite places of `K` above `ℓ`, as in `JointLogTest`. -/
abbrev PlacesAbove (K : Type) [Field K] [NumberField K] (ℓ : ℕ) :=
  {w : HeightOneSpectrum (𝓞 K) // ‖(ℓ : (SAV.Place.finite w).Completion)‖ < 1}

/-- **The test passes along homomorphisms.** Draft §6, last paragraph ("passes down"); draft
§7, proof of Thm 7.5 (norm and factor projection). -/
theorem JointLogTest.map {J J' : AbVar K} (φ : J.sch ⟶ J'.sch) [IsMonHom φ]
    {y : ∀ w : HeightOneSpectrum (𝓞 K), J.Point (SAV.Place.finite w).Completion}
    {ℓ : ℕ} [Fact ℓ.Prime] (h : JointLogTest J y ℓ) :
    JointLogTest J' (fun w ↦ pushHom φ _ (y w)) ℓ := by
  classical
  intro O'
  obtain ⟨O⟩ := originChart_nonempty J
  obtain ⟨emb, hemb, c, hc⟩ := h O
  refine ⟨emb, hemb, c.mapDomain (pushHom φ K), fun w u' ↦ ?_⟩
  obtain ⟨u⟩ := OriginChart.exists_logarithm O (Fact.out : ℓ.Prime) w.2
  obtain ⟨Λ, hΛ⟩ := OriginChart.exists_logMap φ O O' (SAV.Place.finite w.val).Completion
  have hlog (Q : J.Point (SAV.Place.finite w.val).Completion) :
      u'.log (pushHom φ _ Q) = Λ (u.log Q) := (u'.spec _).unique (hΛ (u.spec Q))
  show u'.log (pushHom φ _ (y w.val)) = _
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul]), hlog, hc w u]
  simp only [Finsupp.sum, map_sum, map_smul]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [← hlog, pushHom_map]

/-- **Dividing out the norm multiplier** `p^{2g(n-b)}`. Draft §6, last paragraph. This is the
analogue of `BoundedSpanTest.of_nsmul`. -/
theorem JointLogTest.of_nsmul {J : AbVar K}
    {y : ∀ w : HeightOneSpectrum (𝓞 K), J.Point (SAV.Place.finite w).Completion}
    {ℓ : ℕ} [Fact ℓ.Prime] {m : ℕ} (hm : m ≠ 0) (h : JointLogTest J (fun w ↦ m • y w) ℓ) :
    JointLogTest J y ℓ := by
  intro O
  obtain ⟨emb, hemb, c, hc⟩ := h O
  refine ⟨emb, hemb, (m : ℚ_[ℓ])⁻¹ • c, fun w u ↦ ?_⟩
  have hm' : (m : (SAV.Place.finite w.val).Completion) ≠ 0 := by
    rw [← map_natCast (algebraMap K (SAV.Place.finite w.val).Completion)]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hm)
  have h1 : m • u.log (y w.val) =
      c.sum fun P a ↦ emb w a • u.log (J.map (Algebra.ofId K _) P) := by
    rw [← map_nsmul]; exact hc w u
  have h2 : ((m : ℚ_[ℓ])⁻¹ • c).sum (fun P a ↦ emb w a • u.log (J.map (Algebra.ofId K _) P)) =
      (m : (SAV.Place.finite w.val).Completion)⁻¹ •
        c.sum (fun P a ↦ emb w a • u.log (J.map (Algebra.ofId K _) P)) := by
    rw [Finsupp.sum_smul_index (by simp), Finsupp.smul_sum]
    refine Finsupp.sum_congr fun P _ ↦ ?_
    rw [map_mul, map_inv₀, map_natCast, mul_smul]
  rw [h2, ← h1, ← Nat.cast_smul_eq_nsmul (SAV.Place.finite w.val).Completion, smul_smul,
    inv_mul_cancel₀ hm', one_smul]

/-- **Conjugate assembly at one prime `ℓ`.** Draft §7, proof of Thm 7.5: "Under Weil
restriction `B(ℚ) = F_b(K)` and `B(ℚ_ℓ) = ∏_{v∣ℓ} F_b(K_v)`". `Φ` assembles logarithms of
`F_b` at the places above `ℓ` into one logarithm on the product of conjugates `B` over `ℚ̄`.
It is `ℚ_ℓ`-linear, sends logarithms of the generators `R i` to logarithms of `P i`, and sends
those of the local tuple `g` to a logarithm of `Q`. -/
def ConjugateLogs (Fb : AbVar K)
    (g : ∀ w : HeightOneSpectrum (𝓞 K), Fb.Point (SAV.Place.finite w).Completion)
    {s : ℕ} (R : Fin s → Fb.Point K) {B : AbVar (AlgebraicClosure ℚ)}
    (P : Fin s → B.Point (AlgebraicClosure ℚ)) (ℓ : ℕ) [Fact ℓ.Prime]
    [Algebra (AlgebraicClosure ℚ) (PadicAlgCl ℓ)] (Q : B.Point (PadicAlgCl ℓ)) : Prop :=
  ∃ (OF : OriginChart Fb) (O : OriginChart B)
    (Φ : (∀ w : PlacesAbove K ℓ, OF.R → (SAV.Place.finite w.val).Completion) →+
      (O.R → PadicAlgCl ℓ)),
    (∀ emb : ∀ w : PlacesAbove K ℓ, ℚ_[ℓ] →+* (SAV.Place.finite w.val).Completion,
      (∀ w, Continuous (emb w)) → ∀ (a : ℚ_[ℓ]) v,
        Φ (fun w ↦ emb w a • v w) = algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) a • Φ v) ∧
    (∀ i v, (∀ w : PlacesAbove K ℓ, OF.HasLog
        (Fb.map (Algebra.ofId K (SAV.Place.finite w.val).Completion) (R i)) (v w)) →
      O.HasLog (B.map (Algebra.ofId (AlgebraicClosure ℚ) (PadicAlgCl ℓ)) (P i)) (Φ v)) ∧
    ∀ v, (∀ w : PlacesAbove K ℓ, OF.HasLog (g w.val) (v w)) → O.HasLog Q (Φ v)

/-- **The test at level `b` gives the span condition on the factor.** Draft §7, proof of
Thm 7.5: "Consequently the image of the tuple under `f` satisfies (eq:lincut)". -/
theorem logInSpan_of_conjugateLogs {Fb : AbVar K}
    {g : ∀ w : HeightOneSpectrum (𝓞 K), Fb.Point (SAV.Place.finite w).Completion}
    {s : ℕ} {R : Fin s → Fb.Point K} (hR : ∀ R' : Fb.Point K, ∃ n : Fin s → ℤ, R' = ∑ i, n i • R i)
    {B : AbVar (AlgebraicClosure ℚ)} {P : Fin s → B.Point (AlgebraicClosure ℚ)}
    {ℓ : ℕ} [Fact ℓ.Prime] [Algebra (AlgebraicClosure ℚ) (PadicAlgCl ℓ)]
    {Q : B.Point (PadicAlgCl ℓ)} (hC : ConjugateLogs Fb g R P ℓ Q)
    (hJ : JointLogTest Fb g ℓ) : LogInSpan P Q := by
  classical
  obtain ⟨OF, O, Φ, hΦ, hP, hQ⟩ := hC
  obtain ⟨emb, hemb, c, hc⟩ := hJ OF
  have hu (w : PlacesAbove K ℓ) : Nonempty (OF.Logarithm (SAV.Place.finite w.val).Completion) :=
    OriginChart.exists_logarithm OF (Fact.out : ℓ.Prime) w.2
  let u (w : PlacesAbove K ℓ) := (hu w).some
  let V : Fb.Point K →+ (∀ w : PlacesAbove K ℓ, OF.R → (SAV.Place.finite w.val).Completion) :=
    AddMonoidHom.pi fun w ↦ (u w).log.comp (Fb.map (Algebra.ofId K _))
  have hV (R' : Fb.Point K) (w : PlacesAbove K ℓ) :
      OF.HasLog (Fb.map (Algebra.ofId K _) R') (V R' w) := (u w).spec _
  refine ⟨O, fun i ↦ Φ (V (R i)), Φ (fun w ↦ (u w).log (g w.val)),
    fun i ↦ hP i _ (hV (R i)), hQ _ fun w ↦ (u w).spec _, ?_⟩
  have hspan (R' : Fb.Point K) :
      Φ (V R') ∈ Submodule.span (PadicAlgCl ℓ) (Set.range fun i ↦ Φ (V (R i))) := by
    obtain ⟨n, rfl⟩ := hR R'
    simp only [map_sum, map_zsmul]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hm : Φ (V (R i)) ∈ Submodule.span (PadicAlgCl ℓ) (Set.range fun i ↦ Φ (V (R i))) :=
      Submodule.subset_span (Set.mem_range_self i)
    exact zsmul_mem hm (n i)
  have hg : (fun w : PlacesAbove K ℓ ↦ (u w).log (g w.val)) =
      ∑ R' ∈ c.support, fun w ↦ emb w (c R') • V R' w := by
    funext w
    rw [Finset.sum_apply]
    exact hc w (u w)
  rw [hg, map_sum]
  refine Submodule.sum_mem _ fun R' _ ↦ ?_
  rw [hΦ emb hemb (c R') (V R')]
  exact Submodule.smul_mem _ _ (hspan R')

/-- The `passes` field of `OmissionLevel` in draft Theorem 7.5. Take the norm to
level `b` in the original tower, apply the field trace there, and project to
the factor. The conjugate comparison sends the resulting span condition to
the image of the lifted tuple. -/
theorem passes_of_transfer {K₀ : Type} [Field K₀] [NumberField K₀]
    {X : Type} [TopologicalSpace X] (T : Nat.Primes → Set X)
    (J₀ : ℕ → AbVar K₀)
    (y₀ : ∀ n (w : HeightOneSpectrum (𝓞 K₀)), (J₀ n).Point (SAV.Place.finite w).Completion)
    {x₀ : X} {Y : Type} (π : Y → X) {B : AbVar (AlgebraicClosure ℚ)} (fY : Y → B.sch.left)
    {s : ℕ} (P : Fin s → B.Point (AlgebraicClosure ℚ)) (b : ℕ)
    (J : AbVar K) (yv : ∀ w : HeightOneSpectrum (𝓞 K), J.Point (SAV.Place.finite w).Completion)
    (htrace : ∀ p : Nat.Primes, Odd p.val → (T p).Nonempty →
      JointLogTest (J₀ b) (y₀ b) p.val → JointLogTest J yv p.val)
    (Fb : AbVar K) (ρ : J.sch ⟶ Fb.sch) [IsMonHom ρ]
    (hnorm : ∀ n > b, ∃ (N : (J₀ n).sch ⟶ (J₀ b).sch) (_ : IsMonHom N) (m : ℕ), m ≠ 0 ∧
      ∀ w, pushHom N _ (y₀ n w) = m • y₀ b w)
    (R : Fin s → Fb.Point K) (hR : ∀ Q : Fb.Point K, ∃ n : Fin s → ℤ, Q = ∑ i, n i • R i)
    (hlift : ∀ p : Nat.Primes, Odd p.val → ∀ x ∈ T p ∩ closure {x₀}, ∃ y, π y = x ∧
      ∃ (_ : Algebra (AlgebraicClosure ℚ) (PadicAlgCl p.val)) (Q : B.Point (PadicAlgCl p.val)),
        fY y = image Q ∧ ConjugateLogs Fb (fun w ↦ pushHom ρ _ (yv w)) R P p.val Q) :
    ∀ n ≥ b, ∀ x ∈ {x | ∃ p : Nat.Primes, Odd p.val ∧ JointLogTest (J₀ n) (y₀ n) p.val ∧
        x ∈ T p} ∩ closure {x₀}, ∃ y, π y = x ∧
      ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (_ : Algebra (AlgebraicClosure ℚ) (PadicAlgCl ℓ))
        (Q : B.Point (PadicAlgCl ℓ)), Odd ℓ ∧ fY y = image Q ∧ LogInSpan P Q := by
  rintro n hn x ⟨⟨p, hodd, hlog, hx⟩, hη⟩
  have hb : JointLogTest (J₀ b) (y₀ b) p.val := by
    rcases hn.lt_or_eq with hlt | rfl
    · obtain ⟨N, hNmon, m, hm, hN⟩ := hnorm n hlt
      have h := JointLogTest.map N hlog
      have he : (fun w ↦ pushHom N _ (y₀ n w)) = fun w ↦ m • y₀ b w := funext hN
      rw [he] at h
      exact JointLogTest.of_nsmul hm h
    · exact hlog
  have hF := JointLogTest.map ρ (htrace p hodd ⟨x, hx⟩ hb)
  obtain ⟨y, hy, alg, Q, hQ, hC⟩ := hlift p hodd x ⟨hx, hη⟩
  exact ⟨y, hy, p.val, ⟨p.property⟩, alg, Q, hodd, hQ, logInSpan_of_conjugateLogs hR hC hF⟩

end

end SectionConjecture.PartI
