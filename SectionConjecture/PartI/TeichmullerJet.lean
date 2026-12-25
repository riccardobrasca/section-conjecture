import SectionConjecture.PartI.FirstJets
import SectionConjecture.PartI.UnramifiedReduction

/-!
# First jets of points over `R[t]` through the Teichmüller lift of `t`

For the Frobenius lift `t ↦ t^p` on `R[t]` one has `δ(t) = 0`, so the `W₂`-structure on `R[t]`
sends `t` to its Teichmüller lift. `teichJet θ₀ N : R[t] → W₂(F̄_p[t]/(t^N))` is the resulting
ring map. It kills `p²` and `t^N`, so it factors through `R[t]/(p², t^N)`. `firstJet_teichJet`
is `LocalCover.firstJet` for points over `R[t]/J` with `J ⊆ (p², t^N)` (draft l.383–410, with
polynomials in place of power series). `spec_comp_eq_of_const` turns "constant over
`F̄_p[t]/(t^m)`" into "the values at `t = ϖ` and `t = 0` agree", which is the congruence of
(eq:unrclose).
-/

noncomputable section

namespace SectionConjecture.LocalCover

open AlgebraicGeometry CategoryTheory

variable (p : ℕ) [Fact p.Prime]

local notation "F̄" => AlgebraicClosure (ZMod p)

/-- The truncated polynomial ring has characteristic dividing `p`. -/
theorem natCast_truncPoly (N : ℕ) : (p : truncPoly p N) = 0 := by
  rw [← map_natCast (algebraMap F̄ (truncPoly p N)), CharP.cast_eq_zero F̄ p, map_zero]

/-- `p² = 0` in `W₂(F̄_p[t]/(t^N))`. -/
theorem natCast_sq_truncatedWitt (N : ℕ) :
    (p : TruncatedWittVector p 2 (truncPoly p N)) ^ 2 = 0 := by
  have h : wittZero p (truncPoly p N) (p : TruncatedWittVector p 2 (truncPoly p N)) = 0 := by
    rw [map_natCast, natCast_truncPoly]
  rw [pow_two]
  exact wittZero_mul_eq_zero p (natCast_truncPoly p N) h h

/-- The truncated Teichmüller lift takes zero to zero. -/
theorem truncatedTeichmuller_zero (S : Type) [CommRing S] : truncatedTeichmuller p S 0 = 0 := by
  change WittVector.truncate 2 (WittVector.teichmuller p (0 : S)) = 0
  rw [WittVector.teichmuller_zero, map_zero]

/-- The jet map `R[t] → W₂(F̄_p[t]/(t^N))`: coefficients through the Witt lift `θ₀`, and `t` to
its Teichmüller lift (`δ(t) = 0` for the Frobenius lift `t ↦ t^p`). -/
def teichJet {R : Type} [CommRing R] (θ₀ : R →+* WittVector p F̄) (N : ℕ) :
    Polynomial R →+* TruncatedWittVector p 2 (truncPoly p N) :=
  Polynomial.eval₂RingHom
    ((WittVector.truncate 2).comp ((WittVector.map (algebraMap F̄ (truncPoly p N))).comp θ₀))
    (truncatedTeichmuller p (truncPoly p N)
      (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial F̄) ^ N}) Polynomial.X))

section TeichJet

variable {R : Type} [CommRing R] (θ₀ : R →+* WittVector p (AlgebraicClosure (ZMod p))) (N : ℕ)

/-- On coefficients the jet map applies the given Witt lift and truncates. -/
@[simp] theorem teichJet_C (r : R) :
    teichJet p θ₀ N (Polynomial.C r) =
      WittVector.truncate 2 (WittVector.map (algebraMap F̄ (truncPoly p N)) (θ₀ r)) := by
  simp only [teichJet, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply]

/-- The polynomial variable maps to its Teichmüller lift. -/
@[simp] theorem teichJet_X :
    teichJet p θ₀ N Polynomial.X = truncatedTeichmuller p (truncPoly p N)
      (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial F̄) ^ N}) Polynomial.X) := by
  simp only [teichJet, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

/-- The jet map kills the prescribed power of the polynomial variable. -/
theorem teichJet_X_pow : teichJet p θ₀ N (Polynomial.X ^ N) = 0 := by
  have h : (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial F̄) ^ N})
      Polynomial.X) ^ N = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  rw [map_pow, teichJet_X, ← map_pow, h, truncatedTeichmuller_zero]

/-- On constants, `teichJet` is the structure map `jetBase` of `FirstJets`. -/
theorem teichJet_comp_C_comp {O : Type} [CommRing O] (θ : O →+* WittVector p F̄)
    (ι : O →+* R) (hθ : θ₀.comp ι = θ) :
    (teichJet p θ₀ N).comp ((Polynomial.C : R →+* Polynomial R).comp ι) = jetBase p θ N := by
  subst hθ
  refine RingHom.ext fun o ↦ ?_
  show teichJet p θ₀ N (Polynomial.C (ι o)) = jetBase p (θ₀.comp ι) N o
  rw [teichJet_C]
  rfl

/-- The relations defining the truncated polynomial thickening vanish under the jet map. -/
theorem span_le_ker_teichJet :
    Ideal.span {Polynomial.C ((p : R) ^ 2), Polynomial.X ^ N} ≤ RingHom.ker (teichJet p θ₀ N) := by
  rw [Ideal.span_le]
  rintro _ (rfl | rfl) <;> rw [SetLike.mem_coe, RingHom.mem_ker]
  · simp only [map_pow, map_natCast]
    exact natCast_sq_truncatedWitt p N
  · exact teichJet_X_pow p θ₀ N

/-- The residue of the jet map: `wittZero ∘ teichJet` reduces coefficients through
`W(F̄_p) → F̄_p` and sends `t` to `t`. -/
theorem wittZero_comp_teichJet :
    (wittZero p (truncPoly p N)).comp (teichJet p θ₀ N) =
      Polynomial.eval₂RingHom
        ((algebraMap F̄ (truncPoly p N)).comp (WittVector.constantCoeff.comp θ₀))
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial F̄) ^ N}) Polynomial.X) := by
  refine Polynomial.ringHom_ext (fun r ↦ ?_) ?_
  · simp only [RingHom.comp_apply, teichJet_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      wittZero_apply, WittVector.coeff_truncate, WittVector.map_coeff]
    rfl
  · simp only [RingHom.comp_apply, teichJet_X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      wittZero_apply, truncatedTeichmuller_coeff_zero]

/-- The zeroth Witt coordinate commutes with further truncation of the polynomial variable. -/
theorem truncPolyMap_comp_wittZero_comp_teichJet {m : ℕ} (h : m ≤ N) :
    ((truncPolyMap p h).comp (wittZero p (truncPoly p N))).comp (teichJet p θ₀ N) =
      Polynomial.eval₂RingHom
        ((algebraMap F̄ (truncPoly p m)).comp (WittVector.constantCoeff.comp θ₀))
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial F̄) ^ m}) Polynomial.X) := by
  rw [RingHom.comp_assoc, wittZero_comp_teichJet]
  refine Polynomial.ringHom_ext (fun r ↦ ?_) ?_
  · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rfl
  · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rfl

/-- `teichJet` on `R[t]/(p², t^N)`. -/
def teichJetQuot :
    Polynomial R ⧸ Ideal.span {Polynomial.C ((p : R) ^ 2), Polynomial.X ^ N} →+*
      TruncatedWittVector p 2 (truncPoly p N) :=
  Ideal.Quotient.lift _ (teichJet p θ₀ N) fun _ ha ↦
    RingHom.mem_ker.mp (span_le_ker_teichJet p θ₀ N ha)

/-- On a polynomial class the induced jet map evaluates its representative. -/
@[simp] theorem teichJetQuot_mk (f : Polynomial R) :
    teichJetQuot p θ₀ N (Ideal.Quotient.mk _ f) = teichJet p θ₀ N f := rfl

/-- The induced jet map agrees with the prescribed base map on constants. -/
theorem teichJetQuot_comp_factor_comp {O : Type} [CommRing O] (θ : O →+* WittVector p F̄)
    (ι : O →+* R) (hθ : θ₀.comp ι = θ) {J : Ideal (Polynomial R)}
    (hJ : J ≤ Ideal.span {Polynomial.C ((p : R) ^ 2), Polynomial.X ^ N}) :
    ((teichJetQuot p θ₀ N).comp (Ideal.Quotient.factor hJ)).comp
        ((Ideal.Quotient.mk J).comp ((Polynomial.C : R →+* Polynomial R).comp ι)) =
      jetBase p θ N := by
  rw [← teichJet_comp_C_comp p θ₀ N θ ι hθ]
  exact RingHom.ext fun _ ↦ rfl

/-- The residue map of `R[t]/J`-points, read on `R[t]`. -/
theorem jetResidue_comp_mk {J : Ideal (Polynomial R)}
    (hJ : J ≤ Ideal.span {Polynomial.C ((p : R) ^ 2), Polynomial.X ^ N}) {m : ℕ} (h : m ≤ N) :
    (((truncPolyMap p h).comp (wittZero p (truncPoly p N))).comp
        ((teichJetQuot p θ₀ N).comp (Ideal.Quotient.factor hJ))).comp (Ideal.Quotient.mk J) =
      Polynomial.eval₂RingHom
        ((algebraMap F̄ (truncPoly p m)).comp (WittVector.constantCoeff.comp θ₀))
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial F̄) ^ m}) Polynomial.X) :=
  calc _ = ((truncPolyMap p h).comp (wittZero p (truncPoly p N))).comp (teichJet p θ₀ N) :=
        RingHom.ext fun _ ↦ rfl
    _ = _ := truncPolyMap_comp_wittZero_comp_teichJet p θ₀ N h

end TeichJet

/-! ### From constancy over `F̄_p[t]/(t^m)` to the congruence -/

section ConstantJets

private theorem spec_ofHom_comp' {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
    (f : A →+* B) (g : B →+* D) :
    Spec.map (CommRingCat.ofHom (g.comp f)) =
      Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) := by
  rw [CommRingCat.ofHom_comp, Spec.map_comp]

/-- **Constant jets give congruent values.** Let `ρ : E → T` be an injective local map of local
rings, e.g. `(R/p)[t]/(t^m) → F̄_p[t]/(t^m)` for `R = O_{L₀}` unramified. Use `s₀, ε₀` for
"constants" and "`t = 0`" on `E`, and `ι, εT` for the same on `T`. If `v ∈ 𝒵(E)` becomes
constant over `T`, then `v` is the constant point `v(0)`. So any two evaluations `a, b` of `E`
that agree on constants (`t ↦ ϖ` and `t ↦ 0` into `O_{ℂ_p}/p`, when `ϖ^m ∈ p O_{ℂ_p}`) give the
same point. -/
theorem spec_comp_eq_of_const {E E₀ T F C : Type} [CommRing E] [CommRing E₀] [CommRing T]
    [CommRing F] [CommRing C] [IsLocalRing E] [IsLocalRing T] (ρ : E →+* T) [IsLocalHom ρ]
    (hρ : Function.Injective ρ) (ε₀ : E →+* E₀) (s₀ : E₀ →+* E) (j : E₀ →+* F) (ι : F →+* T)
    (εT : T →+* F) (h1 : ρ.comp s₀ = ι.comp j) (h2 : εT.comp ρ = j.comp ε₀)
    (h3 : εT.comp ι = RingHom.id F) {𝒵 : Scheme.{0}} (v : Spec (.of E) ⟶ 𝒵)
    (s : Spec (.of F) ⟶ 𝒵)
    (hv : Spec.map (CommRingCat.ofHom ρ) ≫ v = Spec.map (CommRingCat.ofHom ι) ≫ s)
    (a b : E →+* C) (hab : a.comp s₀ = b.comp s₀) :
    Spec.map (CommRingCat.ofHom a) ≫ v = Spec.map (CommRingCat.ofHom b) ≫ v := by
  have e1 : ∀ {Z : Scheme.{0}} (h : Spec (.of E₀) ⟶ Z),
      Spec.map (CommRingCat.ofHom ρ) ≫ Spec.map (CommRingCat.ofHom s₀) ≫ h =
        Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom j) ≫ h := by
    intro Z h
    rw [← Category.assoc, ← Category.assoc, ← spec_ofHom_comp', ← spec_ofHom_comp', h1]
  have e2 : ∀ {Z : Scheme.{0}} (h : Spec (.of E) ⟶ Z),
      Spec.map (CommRingCat.ofHom j) ≫ Spec.map (CommRingCat.ofHom ε₀) ≫ h =
        Spec.map (CommRingCat.ofHom εT) ≫ Spec.map (CommRingCat.ofHom ρ) ≫ h := by
    intro Z h
    rw [← Category.assoc, ← Category.assoc, ← spec_ofHom_comp', ← spec_ofHom_comp', h2]
  have e3 : ∀ {Z : Scheme.{0}} (h : Spec (.of F) ⟶ Z),
      Spec.map (CommRingCat.ofHom εT) ≫ Spec.map (CommRingCat.ofHom ι) ≫ h = h := by
    intro Z h
    rw [← Category.assoc, ← spec_ofHom_comp', h3, CommRingCat.ofHom_id, Spec.map_id,
      Category.id_comp]
  have hconst : v = Spec.map (CommRingCat.ofHom s₀) ≫ Spec.map (CommRingCat.ofHom ε₀) ≫ v := by
    apply spec_comp_injective ρ hρ
    rw [e1, e2, hv, e3]
  rw [hconst, ← Category.assoc (Spec.map (CommRingCat.ofHom a)),
    ← Category.assoc (Spec.map (CommRingCat.ofHom b)), ← spec_ofHom_comp', ← spec_ofHom_comp',
    hab]

end ConstantJets

/-! ### `firstJet` for points over `R[t]/J` -/

variable {k : Type} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]]
  [IsScalarTower ℚ_[p] k ℂ_[p]] {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

/-- `firstJet` for points over any `B` whose structure map factors as `B → B' → W₂(F̄_p[t]/(t^N))`
compatibly with `jetBase`. The curve condition is asked only over `B'`. -/
theorem firstJet_of_factor (hp : p ≠ 2)
    (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (hg : 2 ≤ (ofTC 𝒥.J).dimNat) (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    (θ : placeSubring p (algebraMap k ℂ_[p]) →+* WittVector p F̄) :
    ∃ (S : Finset (Spec (.of F̄) ⟶ 𝒢.jac.sch.left)) (c : ℕ),
      ∀ (B B' : Type) [CommRing B] [CommRing B'] (β : placeSubring p (algebraMap k ℂ_[p]) →+* B)
        (π : B →+* B') (N m : ℕ) (hmN : (c + 1) * m ≤ N)
        (ψ : B' →+* TruncatedWittVector p 2 (truncPoly p N)),
        (ψ.comp π).comp β = jetBase p θ N → ∀ Y : 𝒢.jac.PointOf β,
        (∃ x : Spec (.of B') ⟶ 𝒢.curve.sch.left,
          x ≫ 𝒢.abel.left = Spec.map (CommRingCat.ofHom π) ≫ (Additive.toMul (p • Y)).left) →
        ∃ s ∈ S,
          Spec.map (CommRingCat.ofHom (((truncPolyMap p (le_trans (Nat.le_mul_of_pos_left m
              (Nat.succ_pos c)) hmN)).comp (wittZero p (truncPoly p N))).comp (ψ.comp π))) ≫
            (Additive.toMul (p • Y)).left =
          Spec.map (CommRingCat.ofHom (algebraMap F̄ (truncPoly p m))) ≫ s := by
  obtain ⟨S, c, hS⟩ := firstJet p 𝒥 z hp hk hg 𝒢 θ
  refine ⟨S, c, ?_⟩
  intro B B' _ _ β π N m hmN ψ hψ Y hY
  obtain ⟨x, hx⟩ := hY
  have hQ : (Additive.toMul (p • 𝒢.jac.pointMap (ψ.comp π) hψ Y)).left =
      Spec.map (CommRingCat.ofHom (ψ.comp π)) ≫ (Additive.toMul (p • Y)).left := by
    rw [← map_nsmul]; rfl
  obtain ⟨s, hs, hs'⟩ := hS N m hmN (𝒢.jac.pointMap (ψ.comp π) hψ Y)
    ⟨Spec.map (CommRingCat.ofHom ψ) ≫ x, by
      rw [Category.assoc, hx, hQ, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]⟩
  refine ⟨s, hs, ?_⟩
  rw [hQ, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp] at hs'
  exact hs'

/-- **First jets of points over `R[t]/J`** (draft l.383–410, polynomial form). For a Witt lift
`θ₀ : R → W(F̄_p)` extending `θ`, and `J ⊆ (p², t^N)`: if `[p] Y ∈ 𝒜(R[t]/J)` lies on `𝒳`
modulo `(p², t^N)`, then its residue in `𝒜(F̄_p[t]/(t^m))` is constant with value in `S`, for
`(c + 1) m ≤ N`. Here `S` and `c` depend only on `θ`. -/
theorem firstJet_teichJet (hp : p ≠ 2)
    (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (hg : 2 ≤ (ofTC 𝒥.J).dimNat) (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    (θ : placeSubring p (algebraMap k ℂ_[p]) →+* WittVector p F̄) :
    ∃ (S : Finset (Spec (.of F̄) ⟶ 𝒢.jac.sch.left)) (c : ℕ),
      ∀ {R : Type} [CommRing R] (ι : placeSubring p (algebraMap k ℂ_[p]) →+* R)
        (θ₀ : R →+* WittVector p F̄), θ₀.comp ι = θ →
      ∀ (J : Ideal (Polynomial R)) (N m : ℕ) (hmN : (c + 1) * m ≤ N)
        (hJ : J ≤ Ideal.span {Polynomial.C ((p : R) ^ 2), Polynomial.X ^ N})
        (Y : 𝒢.jac.PointOf ((Ideal.Quotient.mk J).comp
          ((Polynomial.C : R →+* Polynomial R).comp ι))),
        (∃ x : Spec (.of (Polynomial R ⧸
            Ideal.span {Polynomial.C ((p : R) ^ 2), Polynomial.X ^ N})) ⟶ 𝒢.curve.sch.left,
          x ≫ 𝒢.abel.left = Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hJ)) ≫
            (Additive.toMul (p • Y)).left) →
        ∃ s ∈ S,
          Spec.map (CommRingCat.ofHom (((truncPolyMap p (le_trans (Nat.le_mul_of_pos_left m
              (Nat.succ_pos c)) hmN)).comp (wittZero p (truncPoly p N))).comp
              ((teichJetQuot p θ₀ N).comp (Ideal.Quotient.factor hJ)))) ≫
            (Additive.toMul (p • Y)).left =
          Spec.map (CommRingCat.ofHom (algebraMap F̄ (truncPoly p m))) ≫ s := by
  obtain ⟨S, c, hS⟩ := firstJet_of_factor p 𝒥 z hp hk hg 𝒢 θ
  refine ⟨S, c, ?_⟩
  intro R _ ι θ₀ hθ J N m hmN hJ Y hY
  exact hS _ _ _ (Ideal.Quotient.factor hJ) N m hmN (teichJetQuot p θ₀ N)
    (teichJetQuot_comp_factor_comp p θ₀ N θ ι hθ hJ) Y hY

end SectionConjecture.LocalCover
