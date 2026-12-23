import SectionConjecture.Phase2.CollarTransfer

/-!
# Approximation of analytic collar roots

Analytic roots as in `prop:arbitrary-roots` give the algebraic sequence in
`HasCollarRoot` when the coordinate ring is dense and its evaluations satisfy
the norm bounds on the chosen closed annulus.
-/

namespace SectionConjecture.Phase2

section RootApproximation

/-- If the image of `S` is dense in `A₀` and the images of `e i` span `A` over `A₀`,
then the image of `R` is dense in `A`. In the collar approximation associated with
`prop:arbitrary-roots`, `S` is the ring of Laurent polynomials. -/
theorem denseRange_of_span_eq_top {S R A₀ A ι : Type*} [CommRing S] [CommRing R] [Algebra S R]
    [CommRing A₀] [TopologicalSpace A₀] [CommRing A] [TopologicalSpace A] [ContinuousAdd A]
    [Algebra A₀ A] [ContinuousSMul A₀ A] (g : S →+* A₀) (hg : DenseRange g) (f : R →+* A)
    (hfg : ∀ s, f (algebraMap S R s) = algebraMap A₀ A (g s)) (e : ι → R)
    (he : Submodule.span A₀ (Set.range fun i ↦ f (e i)) = ⊤) : DenseRange f := by
  intro y
  have hy : y ∈ Submodule.span A₀ (Set.range fun i ↦ f (e i)) := by
    rw [he]
    exact Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact subset_closure ⟨e i, rfl⟩
  | zero => exact subset_closure ⟨0, map_zero f⟩
  | add y z _ _ hy hz =>
    refine map_mem_closure₂ (f := fun a b : A ↦ a + b) continuous_add hy hz ?_
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨a + b, map_add f a b⟩
  | smul a y _ hy =>
    refine map_mem_closure₂ (f := fun (a : A₀) (b : A) ↦ a • b) continuous_smul (hg a) hy ?_
    rintro _ ⟨s, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨algebraMap S R s * b,
      show f (algebraMap S R s * b) = g s • f b by rw [map_mul, hfg, Algebra.smul_def]⟩

/-- Simultaneous approximation of an exact root by elements of a dense subring, with
prescribed errors for the powers and for the consecutive differences. -/
theorem exists_dense_root_approximation {R A : Type*} [CommRing R] [SeminormedCommRing A]
    (f : R →+* A) (hf : DenseRange f) {m : ℕ} {t : R} {z : A} (hz : z ^ m = f t)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) :
    ∃ q : ℕ → R, ∀ n, ‖f (q n ^ m - t)‖ ≤ r n ∧ ‖f (q (n + 1) - q n)‖ ≤ r n := by
  have hnear (n : ℕ) : ∃ x : R, ‖f x ^ m - f t‖ < r n ∧
      ‖f x - z‖ < r n / 2 ∧ ‖f x - z‖ < r (n - 1) / 2 := by
    have h₁ : IsOpen {y : A | ‖y ^ m - f t‖ < r n} := isOpen_lt (by fun_prop) continuous_const
    have h₂ (s : ℝ) : IsOpen {y : A | ‖y - z‖ < s} := isOpen_lt (by fun_prop) continuous_const
    obtain ⟨x, hx₁, hx₂, hx₃⟩ := hf.exists_mem_open
      (h₁.inter ((h₂ (r n / 2)).inter (h₂ (r (n - 1) / 2))))
      ⟨z, by change ‖z ^ m - f t‖ < r n; rw [hz, sub_self, norm_zero]; exact hr n,
        by change ‖z - z‖ < r n / 2; rw [sub_self, norm_zero]; exact half_pos (hr n),
        by change ‖z - z‖ < r (n - 1) / 2; rw [sub_self, norm_zero]; exact half_pos (hr _)⟩
    exact ⟨x, hx₁, hx₂, hx₃⟩
  choose q hq₁ hq₂ hq₃ using hnear
  refine ⟨q, fun n ↦ ⟨?_, ?_⟩⟩
  · rw [map_sub, map_pow]
    exact (hq₁ n).le
  · have h : ‖f (q (n + 1)) - z‖ < r n / 2 := by
      have h' := hq₃ (n + 1)
      rwa [Nat.add_sub_cancel] at h'
    have hd : f (q (n + 1) - q n) = (f (q (n + 1)) - z) - (f (q n) - z) := by
      rw [map_sub]
      ring
    rw [hd]
    exact ((norm_sub_le _ _).trans (add_le_add h.le (hq₂ n).le)).trans_eq (add_halves _)

/-- If a norm bound of one gives a valuation bound of one, dividing by powers of a unit `c`
gives the bounds at all levels. -/
theorem valuation_le_pow_of_norm_le_pow {R A M Γ₀ : Type*} [CommRing R] [SeminormedCommRing A]
    [Field M] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation M Γ₀) (f : R →+* A)
    (j : R →+* M) (c : Rˣ) {ρ : ℝ} (hρ : 0 < ρ) (hc : ‖f ((c⁻¹ : Rˣ) : R)‖ ≤ ρ⁻¹)
    (h : ∀ x, ‖f x‖ ≤ 1 → v (j x) ≤ 1) (n : ℕ) :
    ∀ x : R, ‖f x‖ ≤ ρ ^ n → v (j x) ≤ v (j (c : R)) ^ n := by
  induction n with
  | zero =>
    intro x hx
    rw [pow_zero] at hx ⊢
    exact h x hx
  | succ n ih =>
    intro x hx
    have hx' : ‖f (((c⁻¹ : Rˣ) : R) * x)‖ ≤ ρ ^ n := by
      calc
        ‖f (((c⁻¹ : Rˣ) : R) * x)‖ = ‖f ((c⁻¹ : Rˣ) : R) * f x‖ := by rw [map_mul]
        _ ≤ ‖f ((c⁻¹ : Rˣ) : R)‖ * ‖f x‖ := norm_mul_le _ _
        _ ≤ ρ⁻¹ * ρ ^ (n + 1) := mul_le_mul hc hx (norm_nonneg _) (inv_nonneg.mpr hρ.le)
        _ = ρ ^ n := by rw [pow_succ', inv_mul_cancel_left₀ hρ.ne']
    calc
      v (j x) = v (j (c : R)) * v (j (((c⁻¹ : Rˣ) : R) * x)) := by
        rw [← map_mul v, ← map_mul j, Units.mul_inv_cancel_left]
      _ ≤ v (j (c : R)) * v (j (c : R)) ^ n := mul_le_mul' le_rfl (ih _ hx')
      _ = v (j (c : R)) ^ (n + 1) := (pow_succ' _ _).symm

/-- In a rank-one valuation ring, an element with bounded powers is integral. -/
theorem mem_of_forall_mul_pow_mem {M : Type*} [Field M] {V : ValuationSubring M}
    (hV : IsCoatom V) {c x : M} (hc : c ≠ 0) (h : ∀ n : ℕ, c * x ^ (n + 1) ∈ V) : x ∈ V := by
  by_contra hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx V.zero_mem
  obtain ⟨u, huV, hux⟩ : ∃ u ∈ V, u * x = 1 :=
    ⟨x⁻¹, (V.mem_or_inv_mem x).resolve_left hx, inv_mul_cancel₀ hx0⟩
  obtain ⟨d, hdc⟩ : ∃ d, d * c = 1 := ⟨c⁻¹, inv_mul_cancel₀ hc⟩
  let S : Subring M :=
    { carrier := {y | ∃ n : ℕ, u ^ n * y ∈ V}
      zero_mem' := ⟨0, by rw [mul_zero]; exact V.zero_mem⟩
      one_mem' := ⟨0, by rw [pow_zero, one_mul]; exact V.one_mem⟩
      add_mem' := by
        rintro y z ⟨n, hn⟩ ⟨l, hl⟩
        refine ⟨n + l, ?_⟩
        rw [show u ^ (n + l) * (y + z) = u ^ l * (u ^ n * y) + u ^ n * (u ^ l * z) by ring]
        exact add_mem (mul_mem (pow_mem huV l) hn) (mul_mem (pow_mem huV n) hl)
      mul_mem' := by
        rintro y z ⟨n, hn⟩ ⟨l, hl⟩
        refine ⟨n + l, ?_⟩
        rw [show u ^ (n + l) * (y * z) = (u ^ n * y) * (u ^ l * z) by ring]
        exact mul_mem hn hl
      neg_mem' := by
        rintro y ⟨n, hn⟩
        refine ⟨n, ?_⟩
        rw [mul_neg]
        exact neg_mem hn }
  have hVS : V.toSubring ≤ S := fun y hy ↦ ⟨0, by rw [pow_zero, one_mul]; exact hy⟩
  have hle : V ≤ V.ofLE S hVS := hVS
  have hxS : x ∈ V.ofLE S hVS :=
    show ∃ n : ℕ, u ^ n * x ∈ V from ⟨1, by rw [pow_one, hux]; exact V.one_mem⟩
  have hlt : V < V.ofLE S hVS := lt_of_le_of_ne hle fun he ↦ hx (by rw [he]; exact hxS)
  have hdS : d ∈ V.ofLE S hVS := by
    rw [hV.2 _ hlt]
    trivial
  obtain ⟨n, hn⟩ : ∃ n : ℕ, u ^ n * d ∈ V := hdS
  have hxn : x = u ^ n * d * (c * x ^ (n + 1)) := by
    calc
      x = (u * x) ^ n * (d * c) * x := by rw [hux, hdc]; simp
      _ = u ^ n * d * (c * x ^ (n + 1)) := by ring
  exact hx (by rw [hxn]; exact mul_mem hn (h n))

/-- At a rank-one valuation, any bound on the norm unit ball improves to integrality. -/
theorem mem_of_norm_le_one {R A M : Type*} [CommRing R] [SeminormedCommRing A] [Field M]
    {V : ValuationSubring M} (hV : IsCoatom V) (f : R →+* A) (j : R →+* M) {c : M} (hc : c ≠ 0)
    (h : ∀ x, ‖f x‖ ≤ 1 → c * j x ∈ V) {x : R} (hx : ‖f x‖ ≤ 1) : j x ∈ V := by
  refine mem_of_forall_mul_pow_mem hV hc fun n ↦ ?_
  rw [← map_pow j]
  refine h _ ?_
  induction n with
  | zero => rwa [zero_add, pow_one]
  | succ n ih =>
    rw [pow_succ, map_mul]
    exact ((norm_mul_le _ _).trans
      (mul_le_mul ih hx (norm_nonneg _) zero_le_one)).trans_eq (one_mul 1)

/-- Continuity at zero bounds the norm unit ball, after scaling by a topologically
nilpotent element. -/
theorem exists_mul_mem_of_norm_lt {R A M : Type*} [CommRing R] [SeminormedCommRing A] [Field M]
    {V : ValuationSubring M} (f : R →+* A) (j : R →+* M) {c : R} (hfc : ‖f c‖ < 1)
    (hjc : j c ≠ 0) {ε : ℝ} (hε : 0 < ε) (h : ∀ x, ‖f x‖ < ε → j x ∈ V) :
    ∃ d : M, d ≠ 0 ∧ ∀ x, ‖f x‖ ≤ 1 → d * j x ∈ V := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hfc
  have hpow (x : R) (l : ℕ) : ‖f (c ^ l * x)‖ ≤ ‖f c‖ ^ l * ‖f x‖ := by
    induction l with
    | zero => simp
    | succ l ih =>
      calc
        ‖f (c ^ (l + 1) * x)‖ = ‖f c * f (c ^ l * x)‖ := by
          rw [← map_mul f, pow_succ', mul_assoc]
        _ ≤ ‖f c‖ * ‖f (c ^ l * x)‖ := norm_mul_le _ _
        _ ≤ ‖f c‖ * (‖f c‖ ^ l * ‖f x‖) := mul_le_mul_of_nonneg_left ih (norm_nonneg _)
        _ = ‖f c‖ ^ (l + 1) * ‖f x‖ := by ring
  refine ⟨j c ^ n, pow_ne_zero n hjc, fun x hx ↦ ?_⟩
  rw [← map_pow j, ← map_mul j]
  exact h _ ((hpow x n).trans_lt
    ((mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) n) hx).trans_lt hn))

end RootApproximation

section Specialization

variable {k F : Type} [Field k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

/-- Functions integral over the Laurent polynomials in `t` are regular where `t` is a unit. -/
theorem mem_of_isIntegral_adjoin {V : ValuationSubring (Ω F)}
    (hc : ∀ c : Kbar k F, (c : Ω F) ∈ V) {t x : Ω F} (ht : V.valuation t = 1)
    (hx : IsIntegral (Algebra.adjoin (Kbar k F) {t, t⁻¹}) x) : x ∈ V := by
  have hmem (y : Algebra.adjoin (Kbar k F) {t, t⁻¹}) : (y : Ω F) ∈ V := by
    obtain ⟨y, hy⟩ := y
    change y ∈ V
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with h | h
      · rw [h]
        exact (V.valuation_le_one_iff _).mp ht.le
      · rw [Set.mem_singleton_iff.mp h]
        exact (V.valuation_le_one_iff _).mp
          (show V.valuation t⁻¹ = 1 by rw [map_inv₀, ht, inv_one]).le
    | algebraMap c => exact hc c
    | add _ _ _ _ hy hz => exact add_mem hy hz
    | mul _ _ _ _ hy hz => exact mul_mem hy hz
  let g := (algebraMap (Algebra.adjoin (Kbar k F) {t, t⁻¹}) (Ω F)).codRestrict V.toSubring hmem
  exact LocalSubring.mem_of_isMax_of_isIntegral V.isMax_toLocalSubring
    (IsIntegral.map_of_comp_eq g (RingHom.id (Ω F)) (RingHom.ext fun _ ↦ rfl) hx)

/-- Approximate the analytic root in `prop:arbitrary-roots` by algebraic functions.
The norm bounds give uniform valuation bounds on the entire inverse image of the
closed annulus. For the usual normalization one can take `ρ = 1 / p`. -/
theorem HasCollarRoot.of_denseRange {p m N a b : ℕ} {W : ValuationSubring (Ω F)}
    {D : IntermediateField K₀ (Ω F)} {t : K₀} {R A : Type*} [CommRing R] [SeminormedCommRing A]
    (ha : N ≤ a) (hab : a < b) (j : R →+* Ω F) (hD : ∀ x, j x ∈ D)
    (hreg : ∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
      V.valuation (t : Ω F) = 1 → ∀ x, j x ∈ V)
    (f : R →+* A) (hf : DenseRange f) {ρ : ℝ} (hρ : 0 < ρ)
    (hbound : ∀ V : ValuationSubring (Ω F), IsCoatom V →
      (∀ c : Kbar k F, (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W) →
      V.valuation (p : Ω F) ^ b ≤ V.valuation (t : Ω F) →
      V.valuation (t : Ω F) ≤ V.valuation (p : Ω F) ^ a →
      ∀ (x : R) (n : ℕ), ‖f x‖ ≤ ρ ^ n → V.valuation (j x) ≤ V.valuation (p : Ω F) ^ n)
    {s : R} (hs : j s = (t : Ω F)) {z : A} (hz : z ^ m = f s) : HasCollarRoot p W D t m N := by
  obtain ⟨q, hq⟩ := exists_dense_root_approximation f hf hz (r := fun n ↦ ρ ^ n)
    (fun n ↦ pow_pos hρ n)
  refine ⟨a, b, ha, hab, fun n ↦ j (q n), fun n ↦ hD _, fun P V hP ht n ↦ hreg P V hP ht _,
    fun V hV hcV hb ht n ↦ ⟨?_, ?_⟩⟩
  · have h := hbound V hV hcV hb ht _ n (hq n).1
    rwa [map_sub j, map_pow j, hs] at h
  · have h := hbound V hV hcV hb ht _ n (hq n).2
    rwa [map_sub j] at h

/-- Turn continuity at zero at each rank-one valuation into the uniform valuation
bounds in `HasCollarRoot`. -/
theorem HasCollarRoot.of_denseRange_of_continuousAt {p m N a b : ℕ}
    {W : ValuationSubring (Ω F)} {D : IntermediateField K₀ (Ω F)} {t : K₀} {R A : Type*}
    [CommRing R] [SeminormedCommRing A]
    (ha : N ≤ a) (hab : a < b) (j : R →+* Ω F) (hD : ∀ x, j x ∈ D)
    (hreg : ∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
      V.valuation (t : Ω F) = 1 → ∀ x, j x ∈ V)
    (f : R →+* A) (hf : DenseRange f) (c : Rˣ) (hc : (c : R) = p) (hfc : ‖f (c : R)‖ < 1)
    (hcont : ∀ V : ValuationSubring (Ω F), IsCoatom V →
      (∀ c : Kbar k F, (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W) →
      V.valuation (p : Ω F) ^ b ≤ V.valuation (t : Ω F) →
      V.valuation (t : Ω F) ≤ V.valuation (p : Ω F) ^ a →
      ∃ ε : ℝ, 0 < ε ∧ ∀ x, ‖f x‖ < ε → j x ∈ V)
    {s : R} (hs : j s = (t : Ω F)) {z : A} (hz : z ^ m = f s) : HasCollarRoot p W D t m N := by
  have hjc : j (c : R) = (p : Ω F) := by rw [hc, map_natCast]
  have hjc0 : j (c : R) ≠ 0 := (c.isUnit.map j).ne_zero
  have hpos : 0 < ‖f ((c⁻¹ : Rˣ) : R)‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  refine HasCollarRoot.of_denseRange ha hab j hD hreg f hf (inv_pos.mpr hpos)
    (fun V hV hcV hb ht x n hx ↦ ?_) hs hz
  obtain ⟨ε, hε, hV'⟩ := hcont V hV hcV hb ht
  obtain ⟨d, hd, hbd⟩ := exists_mul_mem_of_norm_lt f j hfc hjc0 hε hV'
  rw [← hjc]
  exact valuation_le_pow_of_norm_le_pow V.valuation f j c (inv_pos.mpr hpos)
    (by rw [inv_inv]; exact le_add_of_nonneg_right zero_le_one)
    (fun y hy ↦ (V.valuation_le_one_iff _).mpr (mem_of_norm_le_one hV f j hd hbd hy)) n x hx

/-- For a finite cover, integrality over the Laurent polynomials gives horizontal
regularity, and contractive evaluations give the required valuation bounds. -/
theorem HasCollarRoot.of_contractive_evaluation {p m N a b : ℕ}
    {W : ValuationSubring (Ω F)} {D : IntermediateField K₀ (Ω F)} {t : K₀} {R A : Type*}
    [CommRing R] [SeminormedCommRing A]
    (ha : N ≤ a) (hab : a < b) (j : R →+* Ω F) (hD : ∀ x, j x ∈ D)
    (hint : ∀ x, IsIntegral (Algebra.adjoin (Kbar k F) {(t : Ω F), (t : Ω F)⁻¹}) (j x))
    (f : R →+* A) (hf : DenseRange f) (c : Rˣ) (hc : (c : R) = p) (hfc : ‖f (c : R)‖ < 1)
    (heval : ∀ V : ValuationSubring (Ω F), IsCoatom V →
      (∀ c : Kbar k F, (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W) →
      V.valuation (p : Ω F) ^ b ≤ V.valuation (t : Ω F) →
      V.valuation (t : Ω F) ≤ V.valuation (p : Ω F) ^ a →
      ∃ (H : Type) (_ : NormedField H) (u : Ω F →+* H) (ev : A →+* H),
        (∀ y, ‖ev y‖ ≤ ‖y‖) ∧ (∀ x, ev (f x) = u (j x)) ∧ ∀ y : Ω F, ‖u y‖ ≤ 1 → y ∈ V)
    {s : R} (hs : j s = (t : Ω F)) {z : A} (hz : z ^ m = f s) : HasCollarRoot p W D t m N := by
  refine HasCollarRoot.of_denseRange_of_continuousAt ha hab j hD
    (fun P V hP ht x ↦ mem_of_isIntegral_adjoin (coe_mem_of_liesOver hP) ht (hint x))
    f hf c hc hfc (fun V hV hcV hb ht ↦ ?_) hs hz
  obtain ⟨H, _, u, ev, hle, hev, hmem⟩ := heval V hV hcV hb ht
  refine ⟨1, one_pos, fun x hx ↦ hmem _ ?_⟩
  rw [← hev]
  exact (hle _).trans hx.le

end Specialization

end SectionConjecture.Phase2
