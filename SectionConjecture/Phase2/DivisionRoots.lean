import Mathlib.Algebra.Group.Torsion
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Roots of characters on the pullback of multiplication by `m`

The group-theoretic part of Lemma `division-roots`, §5 of *The p-adic section
conjecture* (6 October 2026). Let `q : T → J` have torsion-free kernel. For
`b ^ m = q a` and a character `χ` of `T`, choices on the periods modulo `m`-th
powers give an `m`-th root of `χ a` depending only on `(a, b)`. Where a local lift
`t` of `b` has constant period `t ^ m / a`, it is `χ t` divided by a constant.
-/

open Filter Topology

namespace SectionConjecture.Phase2

section Algebra

variable {T J A : Type*} [CommGroup T] [CommGroup J] [CommGroup A]

/-- A lift is determined by its image and its `m`-th power: the uniqueness of the
adjusted lift in Lemma `division-roots`. -/
theorem eq_of_lift_of_pow_eq (q : T →* J) {m : ℕ}
    (htf : ∀ μ ∈ q.ker, μ ^ m = 1 → μ = 1) {t u : T}
    (h : q t = q u) (hp : t ^ m = u ^ m) : t = u := by
  apply mul_inv_eq_one.mp
  apply htf
  · rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
  · rw [mul_pow, inv_pow, hp, mul_inv_cancel]

/-- A torsion-free kernel has no `m`-torsion for `m > 0`. -/
theorem ker_eq_one_of_pow_eq_one (q : T →* J) [IsMulTorsionFree q.ker] {m : ℕ}
    (hm : 0 < m) : ∀ μ ∈ q.ker, μ ^ m = 1 → μ = 1 := by
  intro μ hμ h
  have hk : (⟨μ, hμ⟩ : q.ker) ^ m = (1 : q.ker) ^ m :=
    Subtype.ext (by simpa using h)
  exact congrArg Subtype.val (pow_left_injective hm.ne' hk)

/-- The scalars correcting a lift of period `μ`. In the notation of Lemma
`division-roots`, `c μ = χ ν / d_λ`, where `λ = μ * ν ^ m` represents the class of `μ`. -/
structure IsPeriodScalar (q : T →* J) (χ : T →* A) (m : ℕ) (c : T → A) : Prop where
  pow_eq : ∀ μ ∈ q.ker, c μ ^ m = (χ μ)⁻¹
  mul_pow_eq : ∀ μ ∈ q.ker, ∀ ν ∈ q.ker, c (μ * ν ^ m) = c μ * (χ ν)⁻¹

/-- Representatives of the periods modulo `m`-th powers, and `m`-th roots of the
values of `χ` on them, give period scalars. -/
theorem exists_isPeriodScalar (q : T →* J) (χ : T →* A) {m : ℕ}
    (htf : ∀ μ ∈ q.ker, μ ^ m = 1 → μ = 1)
    (hroot : ∀ μ ∈ q.ker, ∃ d : A, d ^ m = χ μ) :
    ∃ c : T → A, IsPeriodScalar q χ m c := by
  obtain ⟨P, hP⟩ : ∃ P : Subgroup T, ∀ x, x ∈ P ↔ ∃ ν ∈ q.ker, ν ^ m = x :=
    ⟨q.ker.map (powMonoidHom m), fun _ ↦ Subgroup.mem_map⟩
  have hsurj : ∀ x : T ⧸ P, ∃ y : T, (QuotientGroup.mk y : T ⧸ P) = x :=
    QuotientGroup.mk_surjective
  choose r hr using hsurj
  have hcorr (μ : T) : ∃ ν ∈ q.ker, ν ^ m = μ⁻¹ * r (QuotientGroup.mk μ) :=
    (hP _).mp (QuotientGroup.eq.mp (hr (QuotientGroup.mk μ)).symm)
  choose ν hν hνe using hcorr
  choose! d hd using hroot
  refine ⟨fun μ ↦ χ (ν μ) * (d (r (QuotientGroup.mk μ)))⁻¹, ?_, ?_⟩
  · intro μ hμ
    have hrk : r (QuotientGroup.mk μ) = μ * ν μ ^ m := by
      rw [hνe, mul_inv_cancel_left]
    have hrm : r (QuotientGroup.mk μ) ∈ q.ker := by
      rw [hrk]
      exact mul_mem hμ (pow_mem (hν μ) m)
    change (χ (ν μ) * (d (r (QuotientGroup.mk μ)))⁻¹) ^ m = (χ μ)⁻¹
    rw [mul_pow, inv_pow, hd _ hrm, hrk, map_mul, map_pow, mul_inv_rev,
      mul_inv_cancel_left]
  · intro μ _ κ hκ
    have hmk : (QuotientGroup.mk (μ * κ ^ m) : T ⧸ P) = QuotientGroup.mk μ :=
      (QuotientGroup.eq.mpr
        ((hP _).mpr ⟨κ, hκ, (inv_mul_cancel_left μ (κ ^ m)).symm⟩)).symm
    have hνκ : ν (μ * κ ^ m) = ν μ * κ⁻¹ := by
      apply eq_of_lift_of_pow_eq q htf
      · rw [map_mul, map_inv, MonoidHom.mem_ker.mp (hν (μ * κ ^ m)),
          MonoidHom.mem_ker.mp (hν μ), MonoidHom.mem_ker.mp hκ, inv_one, mul_one]
      · rw [hνe (μ * κ ^ m), hmk, mul_pow, hνe μ, inv_pow, mul_inv, mul_right_comm]
    change χ (ν (μ * κ ^ m)) * (d (r (QuotientGroup.mk (μ * κ ^ m))))⁻¹ =
      χ (ν μ) * (d (r (QuotientGroup.mk μ)))⁻¹ * (χ κ)⁻¹
    rw [hνκ, hmk, map_mul, map_inv, mul_right_comm]

/-- If `t` lifts `b` and `b ^ m = q a`, then `t ^ m / a` is a period. -/
theorem lift_pow_mul_inv_mem_ker {q : T →* J} {m : ℕ} {a t : T} {b : J}
    (hab : b ^ m = q a) (ht : q t = b) : t ^ m * a⁻¹ ∈ q.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, ht, hab, mul_inv_cancel]

open Classical in
/-- The root in Lemma `division-roots` as a function of `(a, b)`. It is defined with a
chosen lift of `b`, but every lift gives the same value
(`IsPeriodScalar.divisionRoot_eq`). It is `1` if `b` has no lift. -/
noncomputable def divisionRoot (q : T →* J) (χ : T →* A) (m : ℕ) (c : T → A)
    (a : T) (b : J) : A :=
  if h : ∃ t, q t = b then χ h.choose * c (h.choose ^ m * a⁻¹) else 1

namespace IsPeriodScalar

variable {q : T →* J} {χ : T →* A} {m : ℕ} {c : T → A}

/-- The inverse scalar is an `m`-th root of `χ μ`. -/
theorem inv_pow_eq (hc : IsPeriodScalar q χ m c) {μ : T} (hμ : μ ∈ q.ker) :
    (c μ)⁻¹ ^ m = χ μ := by
  rw [inv_pow, hc.pow_eq μ hμ, inv_inv]

/-- Changing the lift by a period does not change the corrected value. -/
theorem lift_mul (hc : IsPeriodScalar q χ m c) {a t κ : T}
    (hμ : t ^ m * a⁻¹ ∈ q.ker) (hκ : κ ∈ q.ker) :
    χ (t * κ) * c ((t * κ) ^ m * a⁻¹) = χ t * c (t ^ m * a⁻¹) := by
  rw [mul_pow, mul_right_comm (t ^ m) (κ ^ m) a⁻¹, hc.mul_pow_eq _ hμ _ hκ, map_mul,
    mul_mul_mul_comm, mul_inv_cancel, mul_one]

/-- The root can be computed with any lift. -/
theorem divisionRoot_eq (hc : IsPeriodScalar q χ m c) {a t : T} {b : J}
    (hab : b ^ m = q a) (ht : q t = b) :
    divisionRoot q χ m c a b = χ t * c (t ^ m * a⁻¹) := by
  have hex : ∃ u, q u = b := ⟨t, ht⟩
  have hu : q hex.choose = b := hex.choose_spec
  have hκ : t⁻¹ * hex.choose ∈ q.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hu, ht, inv_mul_cancel]
  have h := hc.lift_mul (lift_pow_mul_inv_mem_ker hab ht) hκ
  rw [mul_inv_cancel_left] at h
  rw [divisionRoot, dite_eq_left hex]
  exact h

/-- `divisionRoot` is an `m`-th root of `χ a`. -/
theorem divisionRoot_pow (hc : IsPeriodScalar q χ m c) {a : T} {b : J}
    (hab : b ^ m = q a) (hb : ∃ t, q t = b) : divisionRoot q χ m c a b ^ m = χ a := by
  obtain ⟨t, ht⟩ := hb
  rw [hc.divisionRoot_eq hab ht, mul_pow, hc.pow_eq _ (lift_pow_mul_inv_mem_ker hab ht),
    map_mul, map_inv, map_pow, mul_inv_rev, inv_inv, mul_left_comm, mul_inv_cancel, mul_one]

section Pieces

variable {X : Type*} {a : X → T} {b : X → J}

/-- On a piece where the lift `s` has constant period `μ`, the root is `χ ∘ s` times
the fixed scalar `c μ`. -/
theorem divisionRoot_eq_of_const (hc : IsPeriodScalar q χ m c) {s : X → T} {U : Set X}
    {μ : T} (hab : ∀ x ∈ U, b x ^ m = q (a x)) (hs : ∀ x ∈ U, q (s x) = b x)
    (hμ : ∀ x ∈ U, s x ^ m * (a x)⁻¹ = μ) :
    ∀ x ∈ U, divisionRoot q χ m c (a x) (b x) = χ (s x) * c μ := by
  intro x hx
  rw [hc.divisionRoot_eq (hab x hx) (hs x hx), hμ x hx]

/-- The form in Lemma `division-roots`: on such a piece the root is `χ ∘ s` divided by a
fixed `m`-th root of the value of `χ` at the period. -/
theorem exists_divisionRoot_eq_div (hc : IsPeriodScalar q χ m c) {s : X → T} {U : Set X}
    (hab : ∀ x ∈ U, b x ^ m = q (a x)) (hs : ∀ x ∈ U, q (s x) = b x)
    (hconst : ∀ x ∈ U, ∀ y ∈ U, s x ^ m * (a x)⁻¹ = s y ^ m * (a y)⁻¹) :
    ∃ d : A, (∀ x ∈ U, d ^ m = χ (s x ^ m * (a x)⁻¹)) ∧
      ∀ x ∈ U, divisionRoot q χ m c (a x) (b x) = χ (s x) / d := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, fun x hx ↦ False.elim hx, fun x hx ↦ False.elim hx⟩
  · refine ⟨(c (s x₀ ^ m * (a x₀)⁻¹))⁻¹, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [hconst x hx x₀ hx₀]
      exact hc.inv_pow_eq (lift_pow_mul_inv_mem_ker (hab x₀ hx₀) (hs x₀ hx₀))
    · rw [div_inv_eq_mul]
      exact hc.divisionRoot_eq_of_const hab hs (fun y hy ↦ hconst y hy x₀ hx₀) x hx

/-- Gluing over a cover. `Good U f` stands for "`f` is analytic on `U`". Only the sheaf
property for this cover is used, so it applies to admissible covers in rigid geometry. -/
theorem divisionRoot_of_cover (hc : IsPeriodScalar q χ m c) {ι : Type*}
    (Good : Set X → (X → A) → Prop)
    (hcongr : ∀ (U : Set X) (f g : X → A), Set.EqOn f g U → Good U f → Good U g)
    (hscalar : ∀ (U : Set X) (f : X → A) (d : A), Good U f → Good U fun x ↦ f x * d)
    {V : Set X} {U : ι → Set X} (hglue : ∀ f : X → A, (∀ i, Good (U i) f) → Good V f)
    {s : ι → X → T} {μ : ι → T} (hab : ∀ i, ∀ x ∈ U i, b x ^ m = q (a x))
    (hs : ∀ i, ∀ x ∈ U i, q (s i x) = b x)
    (hμ : ∀ i, ∀ x ∈ U i, s i x ^ m * (a x)⁻¹ = μ i)
    (hgood : ∀ i, Good (U i) fun x ↦ χ (s i x)) :
    Good V fun x ↦ divisionRoot q χ m c (a x) (b x) := by
  refine hglue _ fun i ↦ hcongr (U i) (fun x ↦ χ (s i x) * c (μ i)) _ ?_
    (hscalar (U i) (fun x ↦ χ (s i x)) (c (μ i)) (hgood i))
  intro x hx
  exact (hc.divisionRoot_eq_of_const (hab i) (hs i) (hμ i) x hx).symm

end Pieces

end IsPeriodScalar

end Algebra

section Units

variable {T J C : Type*} [CommGroup T] [CommGroup J] [Field C] [IsAlgClosed C]

/-- Units of an algebraically closed field have `m`-th roots. -/
theorem exists_unit_pow_eq {m : ℕ} (hm : 0 < m) (u : Cˣ) : ∃ d : Cˣ, d ^ m = u := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u : C) hm
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact u.ne_zero (by rw [← hz, zero_pow hm.ne'])
  exact ⟨Units.mk0 z hz0, Units.ext (by simpa using hz)⟩

/-- Period scalars exist for characters with values in an algebraically closed field. -/
theorem exists_isPeriodScalar_units (q : T →* J) [IsMulTorsionFree q.ker] (χ : T →* Cˣ)
    {m : ℕ} (hm : 0 < m) : ∃ c : T → Cˣ, IsPeriodScalar q χ m c :=
  exists_isPeriodScalar q χ (ker_eq_one_of_pow_eq_one q hm)
    fun μ _ ↦ exists_unit_pow_eq hm (χ μ)

end Units

section Topology

variable {T J A X : Type*} [CommGroup T] [CommGroup J] [CommGroup A] [TopologicalSpace X]

/-- With discrete periods, the period of a continuous local lift is locally constant. -/
theorem eventually_lift_period_eq [TopologicalSpace T] [IsTopologicalGroup T]
    {q : T →* J} {m : ℕ} (hdisc : ∀ᶠ μ in 𝓝 (1 : T), μ ∈ q.ker → μ = 1)
    {a s : X → T} {b : X → J} {x : X} (hab : ∀ᶠ y in 𝓝 x, b y ^ m = q (a y))
    (hs : ∀ᶠ y in 𝓝 x, q (s y) = b y) (hac : ContinuousAt a x) (hsc : ContinuousAt s x) :
    ∀ᶠ y in 𝓝 x, s y ^ m * (a y)⁻¹ = s x ^ m * (a x)⁻¹ := by
  have hx := lift_pow_mul_inv_mem_ker hab.self_of_nhds hs.self_of_nhds
  have h : Tendsto (fun y ↦ s y ^ m * (a y)⁻¹ * (s x ^ m * (a x)⁻¹)⁻¹) (𝓝 x)
      (𝓝 (s x ^ m * (a x)⁻¹ * (s x ^ m * (a x)⁻¹)⁻¹)) :=
    ((hsc.tendsto.pow m).mul hac.tendsto.inv).mul tendsto_const_nhds
  rw [mul_inv_cancel (s x ^ m * (a x)⁻¹)] at h
  filter_upwards [hab, hs, h.eventually hdisc] with y h₁ h₂ h₃
  exact mul_inv_eq_one.mp (h₃ (mul_mem (lift_pow_mul_inv_mem_ker h₁ h₂) (inv_mem hx)))

/-- The neighborhood form of discreteness of the periods. -/
theorem eventually_mem_ker_eq_one [TopologicalSpace T] (q : T →* J)
    [DiscreteTopology q.ker] : ∀ᶠ μ in 𝓝 (1 : T), μ ∈ q.ker → μ = 1 := by
  obtain ⟨O, hO, he⟩ := isOpen_induced_iff.mp (isOpen_discrete ({1} : Set q.ker))
  have h1 : (1 : q.ker) ∈ Subtype.val ⁻¹' O := by
    rw [he]
    exact Set.mem_singleton 1
  filter_upwards [hO.mem_nhds h1] with μ hμO hμ
  have h : (⟨μ, hμ⟩ : q.ker) ∈ Subtype.val ⁻¹' O := hμO
  rw [he] at h
  exact congrArg Subtype.val (Set.mem_singleton_iff.mp h)

namespace IsPeriodScalar

variable {q : T →* J} {χ : T →* A} {m : ℕ} {c : T → A} {a : X → T} {b : X → J}

/-- A property of germs stable under scalars passes from `χ ∘ s` to the root. -/
theorem divisionRoot_of_germ (hc : IsPeriodScalar q χ m c) (P : (X → A) → X → Prop)
    (hcongr : ∀ (f g : X → A) (x : X), f =ᶠ[𝓝 x] g → P f x → P g x)
    (hscalar : ∀ (f : X → A) (x : X) (d : A), P f x → P (fun y ↦ f y * d) x)
    {s : X → T} {x : X} (hab : ∀ᶠ y in 𝓝 x, b y ^ m = q (a y))
    (hs : ∀ᶠ y in 𝓝 x, q (s y) = b y)
    (hconst : ∀ᶠ y in 𝓝 x, s y ^ m * (a y)⁻¹ = s x ^ m * (a x)⁻¹)
    (hP : P (fun y ↦ χ (s y)) x) : P (fun y ↦ divisionRoot q χ m c (a y) (b y)) x := by
  refine hcongr (fun y ↦ χ (s y) * c (s x ^ m * (a x)⁻¹)) _ x ?_
    (hscalar (fun y ↦ χ (s y)) x _ hP)
  filter_upwards [hab, hs, hconst] with y h₁ h₂ h₃
  rw [hc.divisionRoot_eq h₁ h₂, h₃]

/-- Pointwise gluing: local lifts near every point suffice; no global lift is assumed. -/
theorem divisionRoot_locally [TopologicalSpace T] [IsTopologicalGroup T]
    (hc : IsPeriodScalar q χ m c) (hdisc : ∀ᶠ μ in 𝓝 (1 : T), μ ∈ q.ker → μ = 1)
    (P : (X → A) → X → Prop)
    (hcongr : ∀ (f g : X → A) (x : X), f =ᶠ[𝓝 x] g → P f x → P g x)
    (hscalar : ∀ (f : X → A) (x : X) (d : A), P f x → P (fun y ↦ f y * d) x)
    (hab : ∀ x, b x ^ m = q (a x)) (ha : Continuous a)
    (hlift : ∀ x, ∃ s : X → T, ContinuousAt s x ∧ (∀ᶠ y in 𝓝 x, q (s y) = b y) ∧
      P (fun y ↦ χ (s y)) x) :
    ∀ x, P (fun y ↦ divisionRoot q χ m c (a y) (b y)) x := by
  intro x
  obtain ⟨s, hsc, hs, hP⟩ := hlift x
  have hab' : ∀ᶠ y in 𝓝 x, b y ^ m = q (a y) := Filter.Eventually.of_forall hab
  exact hc.divisionRoot_of_germ P hcongr hscalar hab' hs
    (eventually_lift_period_eq hdisc hab' hs ha.continuousAt hsc) hP

end IsPeriodScalar

end Topology

end SectionConjecture.Phase2
