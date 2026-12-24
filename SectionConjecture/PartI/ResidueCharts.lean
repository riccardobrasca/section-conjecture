import SectionConjecture.PartI.MarkedGraphs

/-!
# Residue graphs from chart coordinates

Draft §8, Lemma 8.2 (`lem:graph`): "A graph condition is an abelian test by the Abel
difference on the target curve." Two marks whose values agree on chart coordinates of
the Abel embedding (and on constants) have the same residue graph on the geometric
function field, because every function there is, at the common centre, a quotient of
chart functions with nonvanishing denominator, or the inverse of one.
-/

noncomputable section

namespace SectionConjecture.PartI

section Abstract

variable {E E₁ E₂ M : Type*} [Field E] [Field E₁] [Field E₂] [Field M]

/-- The subring where two twisted residue maps are both defined and agree. -/
def residueEqualizer (g₁ : E →+* E₁) (g₂ : E →+* E₂) (W₁ : ValuationSubring E₁)
    (W₂ : ValuationSubring E₂) (r₁ : W₁ →+* M) (r₂ : W₂ →+* M) : Subring E :=
  let D := W₁.toSubring.comap g₁ ⊓ W₂.toSubring.comap g₂
  let a := (g₁.comp D.subtype).codRestrict W₁.toSubring (fun x ↦ x.property.1)
  let b := (g₂.comp D.subtype).codRestrict W₂.toSubring (fun x ↦ x.property.2)
  ((r₁.comp a).eqLocus (r₂.comp b)).map D.subtype

/-- Membership in the equalizer records regularity and agreement of values. -/
theorem mem_residueEqualizer {g₁ : E →+* E₁} {g₂ : E →+* E₂} {W₁ : ValuationSubring E₁}
    {W₂ : ValuationSubring E₂} {r₁ : W₁ →+* M} {r₂ : W₂ →+* M} {x : E} :
    x ∈ residueEqualizer g₁ g₂ W₁ W₂ r₁ r₂ ↔
      ∃ (h₁ : g₁ x ∈ W₁) (h₂ : g₂ x ∈ W₂), r₁ ⟨g₁ x, h₁⟩ = r₂ ⟨g₂ x, h₂⟩ := by
  constructor
  · rintro ⟨⟨_, hx⟩, he, rfl⟩
    exact ⟨hx.1, hx.2, he⟩
  · rintro ⟨h₁, h₂, he⟩
    exact ⟨⟨x, h₁, h₂⟩, he, rfl⟩

/-- One residue map with the max-domain property is determined, at every function that is a
quotient of known regular functions or the inverse of one, by its values on them. -/
theorem mem_and_residue_of_regular (g : E →+* E₁) (W : ValuationSubring E₁) (r : W →+* M)
    (hmax : ∀ z : W, r z ≠ 0 → (z : E₁)⁻¹ ∈ W) (A : Set E) (v : E → M)
    (hA : ∀ a ∈ A, g a ∈ W) (hv : ∀ a (ha : a ∈ A), r ⟨g a, hA a ha⟩ = v a) {x : E}
    (hx : ∃ a ∈ A, ∃ b ∈ A, v b ≠ 0 ∧ (x * b = a ∨ b = x * a)) :
    (g x ∈ W ↔ ∃ a ∈ A, ∃ b ∈ A, v b ≠ 0 ∧ x * b = a) ∧
      ∀ (h : g x ∈ W), ∀ a ∈ A, ∀ b ∈ A, v b ≠ 0 → x * b = a → r ⟨g x, h⟩ = v a / v b := by
  have hunit (b : E) (hb : b ∈ A) (hvb : v b ≠ 0) : g b ≠ 0 ∧ (g b)⁻¹ ∈ W := by
    rw [← hv b hb] at hvb
    refine ⟨fun h0 ↦ hvb ?_, hmax _ hvb⟩
    rw [show (⟨g b, hA b hb⟩ : W) = 0 from Subtype.ext h0, map_zero]
  have hval (h : g x ∈ W) (a : E) (ha : a ∈ A) (b : E) (hb : b ∈ A) (hvb : v b ≠ 0)
      (hxb : x * b = a) : r ⟨g x, h⟩ = v a / v b := by
    rw [eq_div_iff hvb, ← hv a ha, ← hv b hb, ← map_mul]
    exact congrArg r (Subtype.ext (show g x * g b = g a by rw [← map_mul, hxb]))
  refine ⟨⟨fun h ↦ ?_, ?_⟩, hval⟩
  · obtain ⟨a, ha, b, hb, hvb, hxb | hbx⟩ := hx
    · exact ⟨a, ha, b, hb, hvb, hxb⟩
    · refine ⟨b, hb, a, ha, fun hva ↦ hvb ?_, hbx.symm⟩
      have hprod : (⟨g b, hA b hb⟩ : W) = ⟨g x, h⟩ * ⟨g a, hA a ha⟩ :=
        Subtype.ext (show g b = g x * g a by rw [hbx, map_mul])
      rw [← hv b hb, hprod, map_mul, hv a ha, hva, mul_zero]
  · rintro ⟨a, ha, b, hb, hvb, hxb⟩
    obtain ⟨hb0, hbinv⟩ := hunit b hb hvb
    have hgx : g x = g a * (g b)⁻¹ := by
      rw [← hxb, map_mul, mul_inv_cancel_right₀ hb0]
    rw [hgx]
    exact W.mul_mem _ _ (hA a ha) hbinv

theorem residue_eq_of_regular (g₁ : E →+* E₁) (g₂ : E →+* E₂) (W₁ : ValuationSubring E₁)
    (W₂ : ValuationSubring E₂) (r₁ : W₁ →+* M) (r₂ : W₂ →+* M)
    (hmax₁ : ∀ z : W₁, r₁ z ≠ 0 → (z : E₁)⁻¹ ∈ W₁)
    (hmax₂ : ∀ z : W₂, r₂ z ≠ 0 → (z : E₂)⁻¹ ∈ W₂) (A : Set E) (v : E → M)
    (hA₁ : ∀ a ∈ A, g₁ a ∈ W₁) (hA₂ : ∀ a ∈ A, g₂ a ∈ W₂)
    (hv₁ : ∀ a (ha : a ∈ A), r₁ ⟨g₁ a, hA₁ a ha⟩ = v a)
    (hv₂ : ∀ a (ha : a ∈ A), r₂ ⟨g₂ a, hA₂ a ha⟩ = v a) {x : E}
    (hx : ∃ a ∈ A, ∃ b ∈ A, v b ≠ 0 ∧ (x * b = a ∨ b = x * a)) :
    (g₁ x ∈ W₁ ↔ g₂ x ∈ W₂) ∧
      ∀ (h₁ : g₁ x ∈ W₁) (h₂ : g₂ x ∈ W₂), r₁ ⟨g₁ x, h₁⟩ = r₂ ⟨g₂ x, h₂⟩ := by
  obtain ⟨m₁, e₁⟩ := mem_and_residue_of_regular g₁ W₁ r₁ hmax₁ A v hA₁ hv₁ hx
  obtain ⟨m₂, e₂⟩ := mem_and_residue_of_regular g₂ W₂ r₂ hmax₂ A v hA₂ hv₂ hx
  refine ⟨m₁.trans m₂.symm, fun h₁ h₂ ↦ ?_⟩
  obtain ⟨a, ha, b, hb, hvb, hxb⟩ := m₁.mp h₁
  rw [e₁ h₁ a ha b hb hvb hxb, e₂ h₂ a ha b hb hvb hxb]

/-- The same, with the known functions being the whole equalizer. -/
theorem residue_eq_of_regular_equalizer (g₁ : E →+* E₁) (g₂ : E →+* E₂)
    (W₁ : ValuationSubring E₁) (W₂ : ValuationSubring E₂) (r₁ : W₁ →+* M) (r₂ : W₂ →+* M)
    (hmax₁ : ∀ z : W₁, r₁ z ≠ 0 → (z : E₁)⁻¹ ∈ W₁)
    (hmax₂ : ∀ z : W₂, r₂ z ≠ 0 → (z : E₂)⁻¹ ∈ W₂) {x : E}
    (hx : ∃ a ∈ residueEqualizer g₁ g₂ W₁ W₂ r₁ r₂, ∃ b ∈ residueEqualizer g₁ g₂ W₁ W₂ r₁ r₂,
      (∃ h : g₁ b ∈ W₁, r₁ ⟨g₁ b, h⟩ ≠ 0) ∧ (x * b = a ∨ b = x * a)) :
    (g₁ x ∈ W₁ ↔ g₂ x ∈ W₂) ∧
      ∀ (h₁ : g₁ x ∈ W₁) (h₂ : g₂ x ∈ W₂), r₁ ⟨g₁ x, h₁⟩ = r₂ ⟨g₂ x, h₂⟩ := by
  classical
  let A : Set E := residueEqualizer g₁ g₂ W₁ W₂ r₁ r₂
  let v : E → M := fun a ↦ if h : g₁ a ∈ W₁ then r₁ ⟨g₁ a, h⟩ else 0
  have hA₁ : ∀ a ∈ A, g₁ a ∈ W₁ := fun a ha ↦ (mem_residueEqualizer.mp ha).1
  have hA₂ : ∀ a ∈ A, g₂ a ∈ W₂ := fun a ha ↦ (mem_residueEqualizer.mp ha).2.1
  have hv₁ : ∀ a (ha : a ∈ A), r₁ ⟨g₁ a, hA₁ a ha⟩ = v a :=
    fun a ha ↦ by simp [v, hA₁ a ha]
  have hv₂ : ∀ a (ha : a ∈ A), r₂ ⟨g₂ a, hA₂ a ha⟩ = v a := fun a ha ↦
    (mem_residueEqualizer.mp ha).2.2.symm.trans (hv₁ a ha)
  refine residue_eq_of_regular g₁ g₂ W₁ W₂ r₁ r₂ hmax₁ hmax₂ A v hA₁ hA₂ hv₁ hv₂ ?_
  obtain ⟨a, ha, b, hb, ⟨h, hne⟩, hxb⟩ := hx
  exact ⟨a, ha, b, hb, by rwa [← hv₁ b hb], hxb⟩

/-- The residue graph of an evaluation, restricted to a set of test functions. -/
def residueGraphOn (D : Set E) (g : E →+* E₁) (W : ValuationSubring E₁)
    (r : W →+* M) : Set (E × M) :=
  {z | z.1 ∈ D ∧ ∃ h : g z.1 ∈ W, r ⟨g z.1, h⟩ = z.2}

/-- A common graph entry gives a function where both evaluations agree. -/
theorem mem_residueEqualizer_of_mem_residueGraphOn {D : Set E} {x : E} {y : M}
    {g₁ : E →+* E₁} {g₂ : E →+* E₂} {W₁ : ValuationSubring E₁} {W₂ : ValuationSubring E₂}
    {r₁ : W₁ →+* M} {r₂ : W₂ →+* M}
    (h₁ : (x, y) ∈ residueGraphOn D g₁ W₁ r₁) (h₂ : (x, y) ∈ residueGraphOn D g₂ W₂ r₂) :
    x ∈ residueEqualizer g₁ g₂ W₁ W₂ r₁ r₂ := by
  obtain ⟨_, hx₁, hv₁⟩ := h₁
  obtain ⟨_, hx₂, hv₂⟩ := h₂
  exact mem_residueEqualizer.mpr ⟨hx₁, hx₂, hv₁.trans hv₂.symm⟩

/-- Agreement of maximal domains and residue values is equivalent to equality
of the restricted graphs. -/
theorem residueGraphOn_eq_iff (D : Set E) (g₁ : E →+* E₁) (g₂ : E →+* E₂)
    (W₁ : ValuationSubring E₁) (W₂ : ValuationSubring E₂) (r₁ : W₁ →+* M) (r₂ : W₂ →+* M) :
    residueGraphOn D g₁ W₁ r₁ = residueGraphOn D g₂ W₂ r₂ ↔
      ∀ x ∈ D, (g₁ x ∈ W₁ ↔ g₂ x ∈ W₂) ∧
        ∀ h₁ h₂, r₁ ⟨g₁ x, h₁⟩ = r₂ ⟨g₂ x, h₂⟩ := by
  constructor
  · intro h x hx
    have h₁ (hm : g₁ x ∈ W₁) : ∃ hn : g₂ x ∈ W₂, r₂ ⟨g₂ x, hn⟩ = r₁ ⟨g₁ x, hm⟩ :=
      (show (x, r₁ ⟨g₁ x, hm⟩) ∈ residueGraphOn D g₂ W₂ r₂ from h ▸ ⟨hx, hm, rfl⟩).2
    have h₂ (hm : g₂ x ∈ W₂) : ∃ hn : g₁ x ∈ W₁, r₁ ⟨g₁ x, hn⟩ = r₂ ⟨g₂ x, hm⟩ :=
      (show (x, r₂ ⟨g₂ x, hm⟩) ∈ residueGraphOn D g₁ W₁ r₁ from h.symm ▸ ⟨hx, hm, rfl⟩).2
    exact ⟨⟨fun hm ↦ (h₁ hm).choose, fun hm ↦ (h₂ hm).choose⟩,
      fun hm hn ↦ (h₁ hm).choose_spec.symm⟩
  · intro h
    ext ⟨x, y⟩
    change (x ∈ D ∧ ∃ h₁ : g₁ x ∈ W₁, r₁ ⟨g₁ x, h₁⟩ = y) ↔
      (x ∈ D ∧ ∃ h₂ : g₂ x ∈ W₂, r₂ ⟨g₂ x, h₂⟩ = y)
    refine and_congr_right fun hx ↦ ?_
    obtain ⟨hm, he⟩ := h x hx
    exact ⟨fun ⟨h₁, hy⟩ ↦ ⟨hm.mp h₁, (he h₁ (hm.mp h₁)).symm.trans hy⟩,
      fun ⟨h₂, hy⟩ ↦ ⟨hm.mpr h₂, (he (hm.mpr h₂) h₂).trans hy⟩⟩

end Abstract

section Marks

open IsDedekindDomain
open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar)
open scoped _root_.NumberField

attribute [local instance] MarkedPlace.alg MarkedPlace.tower

variable {K F : Type} [Field K] [Field F] [Algebra K F] [NumberField K]
  {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
  {w : HeightOneSpectrum (𝓞 K)}

/-- Residue graph of a mark twisted by an arbitrary ring endomorphism of `Ω F`; the
twisted marked graph is the case of a Galois element, and pull-back along a graph
automorphism `σ` (draft Lemma 8.2, `lem:graph`) is precomposition. -/
def residueGraph (Z : MarkedPlace φ f (SAV.Place.finite w)) (g : Ω F →+* Ω F)
    {p : ℕ} [Fact p.Prime] (β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p) :
    Set (Ω F × Qpbar p) :=
  residueGraphOn (geomField K F) g Z.W (β.comp Z.r.toRingHom)

theorem twistedMarkedGraph_eq_residueGraph (Z : MarkedPlace φ f (SAV.Place.finite w))
    (g : Gal(Ω F / F)) {p : ℕ} [Fact p.Prime]
    (β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p) :
    twistedMarkedGraph Z g β = residueGraph Z g.toRingHom β := rfl

theorem preimage_residueGraph (Z : MarkedPlace φ f (SAV.Place.finite w)) (g : Ω F →+* Ω F)
    {p : ℕ} [Fact p.Prime] (β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p)
    (σ : RingAut (Ω F)) (hσ : ∀ x, x ∈ geomField K F ↔ σ x ∈ geomField K F) :
    Prod.map σ id ⁻¹' residueGraph Z g β = residueGraph Z (g.comp (σ : Ω F →+* Ω F)) β := by
  ext ⟨x, y⟩
  change (σ x ∈ geomField K F ∧ ∃ hz : g (σ x) ∈ Z.W, β (Z.r ⟨g (σ x), hz⟩) = y) ↔
    (x ∈ geomField K F ∧ ∃ hz : g (σ x) ∈ Z.W, β (Z.r ⟨g (σ x), hz⟩) = y)
  rw [← hσ x]

/-- Agreement of residues on the geometric function field gives equal residue graphs
for every local embedding `β`. -/
theorem residueGraph_eq_of_residue_agree (Z₁ Z₂ : MarkedPlace φ f (SAV.Place.finite w))
    (g₁ g₂ : Ω F →+* Ω F)
    (h : ∀ x ∈ geomField K F, (g₁ x ∈ Z₁.W ↔ g₂ x ∈ Z₂.W) ∧
      ∀ h₁ h₂, Z₁.r ⟨g₁ x, h₁⟩ = Z₂.r ⟨g₂ x, h₂⟩)
    {p : ℕ} [Fact p.Prime] (β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p) :
    residueGraph Z₁ g₁ β = residueGraph Z₂ g₂ β := by
  ext ⟨x, y⟩
  change (x ∈ geomField K F ∧ ∃ hz : g₁ x ∈ Z₁.W, β (Z₁.r ⟨g₁ x, hz⟩) = y) ↔
    (x ∈ geomField K F ∧ ∃ hz : g₂ x ∈ Z₂.W, β (Z₂.r ⟨g₂ x, hz⟩) = y)
  refine and_congr_right fun hx ↦ ?_
  obtain ⟨hm, he⟩ := h x hx
  exact ⟨fun ⟨h₁, hy⟩ ↦ ⟨hm.mp h₁, (congrArg β (he h₁ (hm.mp h₁))).symm.trans hy⟩,
    fun ⟨h₂, hy⟩ ↦ ⟨hm.mpr h₂, (congrArg β (he (hm.mpr h₂) h₂)).trans hy⟩⟩

/-- Constants on which two `K`-twists agree lie in the residue equalizer of two marks at
the same place (`on_constants`). -/
theorem mem_residueEqualizer_of_kbar (Z₁ Z₂ : MarkedPlace φ f (SAV.Place.finite w))
    (g₁ g₂ : Ω F →ₐ[K] Ω F) (x : Kbar K F) (hx : g₁ (x : Ω F) = g₂ x) :
    (x : Ω F) ∈ residueEqualizer g₁.toRingHom g₂.toRingHom Z₁.W Z₂.W
      Z₁.r.toRingHom Z₂.r.toRingHom := by
  let y : Kbar K F := ⟨g₁ x, mem_algebraicClosure_iff.mpr
    (IsAlgebraic.algHom g₁ (mem_algebraicClosure_iff.mp x.2))⟩
  have m₁ : (y : Ω F) ∈ Z₁.W := by rw [← Z₁.coe_c y]; exact (Z₁.c y).2
  have m₂ : (y : Ω F) ∈ Z₂.W := by rw [← Z₂.coe_c y]; exact (Z₂.c y).2
  have hval : Z₁.r ⟨y, m₁⟩ = Z₂.r ⟨y, m₂⟩ := by
    have h₁ := Z₁.on_constants (φ.symm y)
    have h₂ := Z₂.on_constants (φ.symm y)
    rw [φ.apply_symm_apply] at h₁ h₂
    rw [show (⟨y, m₁⟩ : Z₁.W) = Z₁.c y from Subtype.ext (Z₁.coe_c y).symm,
      show (⟨y, m₂⟩ : Z₂.W) = Z₂.c y from Subtype.ext (Z₂.coe_c y).symm, h₁, h₂]
  have m₂' : g₂ (x : Ω F) ∈ Z₂.W := by rw [← hx]; exact m₂
  refine mem_residueEqualizer.mpr ⟨m₁, m₂', ?_⟩
  change Z₁.r ⟨y, m₁⟩ = Z₂.r ⟨g₂ x, m₂'⟩
  rw [hval]
  exact congrArg Z₂.r (Subtype.ext hx)

end Marks

end SectionConjecture.PartI

namespace SectionConjecture.PointKummer

open AlgebraicGeometry CategoryTheory IsLocalRing

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- A chart through the centre of `x` at a valuation subring: the reduction is read off from
chart coordinates (draft Prop. 9.1, `prop:pairtest`, valuative criterion). -/
theorem exists_chart_reduce (J : SAV.AbVar K) {W : ValuationSubring (Ω F)} [Algebra K W]
    [IsScalarTower K W (Ω F)] {L : Type} [Field L] [Algebra K L] (r : W →ₐ[K] L)
    (x : J.Point (Ω F)) :
    ∃ (C : AV.Chart J) (d : C.R →ₐ[K] W),
      C.point ((IsScalarTower.toAlgHom K W (Ω F)).comp d) = x ∧
        reduce J r x = C.point (r.comp d) := by
  obtain ⟨e, he, hred⟩ : ∃ e : J.Point W ≃+ J.Point (Ω F),
      (∀ z, e z = J.map (IsScalarTower.toAlgHom K W (Ω F)) z) ∧
        ∀ y, reduce J r y = J.map r (e.symm y) := ⟨_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let l : SAV.spec K W ⟶ J.sch := Additive.toMul (e.symm x)
  obtain ⟨R, ring, alg, j, hj, hx⟩ := SAV.exists_spec_patch (X := J.sch) (l.left (closedPoint W))
  let C : AV.Chart J := { R := R, inclusion := j }
  obtain ⟨d, hd⟩ := SAV.lift_spec_patch j l (by
    rintro _ ⟨y, rfl⟩
    exact ((specializes_closedPoint y).map l.left.continuous).mem_open
      j.left.opensRange.isOpen hx)
  have eval {L' : Type} [Field L'] [Algebra K L'] (f' : W →ₐ[K] L') :
      C.point (f'.comp d) = J.map f' (e.symm x) := by
    have : SAV.specMap (f'.comp d) ≫ j = SAV.specMap f' ≫ l := by
      rw [SAV.specMap_comp, Category.assoc, hd]
    exact congrArg Additive.ofMul this
  refine ⟨C, d, ?_, ?_⟩
  · rw [eval, ← he, e.apply_symm_apply]
  · rw [hred, eval]

/-- A chart containing the scalar extension of a point can be used already
over the original coefficient field. -/
theorem exists_chart_lift_of_map {J : SAV.AbVar K}
    {E M : Type} [Field E] [Algebra K E] [Field M] [Algebra K M]
    (g : E →ₐ[K] M) (C : AV.Chart J) (d : C.R →ₐ[K] M) {x : J.Point E}
    (hd : C.point d = J.map g x) :
    ∃ c : C.R →ₐ[K] E, C.point c = x ∧ g.comp c = d := by
  obtain ⟨c, hc⟩ := SAV.lift_spec_patch C.inclusion (Additive.toMul x) (by
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim (α := PrimeSpectrum E) y default]
    change AV.image x ∈ _
    rw [← AV.image_map g x, ← hd]
    exact ⟨_, rfl⟩)
  have he : C.point c = x := congrArg Additive.ofMul hc
  exact ⟨c, he, AV.Chart.point_injective C (by rw [← AV.Chart.map_point C g c, he, hd])⟩

/-- **Separation core.** If two marks (the second with maximal domain) give the same
reduction of two `K`-twists of `x`, there is a chart through `x` whose coordinates are
regular for both marks with equal residues. -/
theorem exists_chart_of_reduce_eq (J : SAV.AbVar K)
    {F₂ : Type} [Field F₂] [Algebra K F₂]
    {W₁ : ValuationSubring (Ω F)} [Algebra K W₁] [IsScalarTower K W₁ (Ω F)]
    {W₂ : ValuationSubring (Ω F₂)} [Algebra K W₂] [IsScalarTower K W₂ (Ω F₂)]
    {L : Type} [Field L] [Algebra K L]
    (r₁ : W₁ →ₐ[K] L) (r₂ : W₂ →ₐ[K] L)
    (hr₂ : ∀ z : W₂, r₂ z ≠ 0 → (z : Ω F₂)⁻¹ ∈ W₂)
    {E : Type} [Field E] [Algebra K E]
    (g₁ : E →ₐ[K] Ω F) (g₂ : E →ₐ[K] Ω F₂) (x : J.Point E)
    (h : reduce J r₁ (J.map g₁ x) = reduce J r₂ (J.map g₂ x)) :
    ∃ (C : AV.Chart J) (c : C.R →ₐ[K] E), C.point c = x ∧
      ∀ u, ∃ (h₁ : g₁ (c u) ∈ W₁) (h₂ : g₂ (c u) ∈ W₂),
        r₁ ⟨g₁ (c u), h₁⟩ = r₂ ⟨g₂ (c u), h₂⟩ := by
  obtain ⟨C, d₁, hd₁, hred₁⟩ := exists_chart_reduce J r₁ (J.map g₁ x)
  obtain ⟨e, he, hred⟩ : ∃ e : J.Point W₂ ≃+ J.Point (Ω F₂),
      (∀ z, e z = J.map (IsScalarTower.toAlgHom K W₂ (Ω F₂)) z) ∧
        ∀ y, reduce J r₂ y = J.map r₂ (e.symm y) := ⟨_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let l : SAV.spec K W₂ ⟶ J.sch := Additive.toMul (e.symm (J.map g₂ x))
  have hloc : IsLocalHom r₂.toRingHom := ⟨fun z hz ↦ by
    have hz0 : r₂ z ≠ 0 := hz.ne_zero
    have hz' : (z : Ω F₂) ≠ 0 := fun h0 ↦
      hz0 (by rw [show z = 0 from Subtype.ext h0, map_zero])
    exact IsUnit.of_mul_eq_one ⟨_, hr₂ z hz0⟩ (Subtype.ext (mul_inv_cancel₀ hz'))⟩
  have himage : AV.image (reduce J r₂ (J.map g₂ x)) = l.left (closedPoint W₂) := by
    rw [hred]
    change l.left (Spec.map (CommRingCat.ofHom r₂.toRingHom) (default : PrimeSpectrum L)) = _
    rw [Subsingleton.elim (default : PrimeSpectrum L) (closedPoint L)]
    exact congrArg l.left (Spec_closedPoint (f := CommRingCat.ofHom r₂.toRingHom))
  have hclosed : l.left (closedPoint W₂) ∈ C.inclusion.left.opensRange := by
    rw [← himage, ← h, hred₁]; exact ⟨_, rfl⟩
  obtain ⟨d₂, hd₂⟩ := SAV.lift_spec_patch C.inclusion l (by
    rintro _ ⟨y, rfl⟩
    exact ((specializes_closedPoint y).map l.left.continuous).mem_open
      C.inclusion.left.opensRange.isOpen hclosed)
  obtain ⟨c, hcx, hc₁⟩ := exists_chart_lift_of_map g₁ C _ hd₁
  have eval₂ {L' : Type} [Field L'] [Algebra K L'] (f' : W₂ →ₐ[K] L') :
      C.point (f'.comp d₂) = J.map f' (e.symm (J.map g₂ x)) := by
    have : SAV.specMap (f'.comp d₂) ≫ C.inclusion = SAV.specMap f' ≫ l := by
      rw [SAV.specMap_comp, Category.assoc, hd₂]
    exact congrArg Additive.ofMul this
  have hc₂ : g₂.comp c = (IsScalarTower.toAlgHom K W₂ (Ω F₂)).comp d₂ :=
    AV.Chart.point_injective C (by
      rw [← AV.Chart.map_point C g₂ c, hcx, eval₂ (IsScalarTower.toAlgHom K W₂ (Ω F₂)), ← he,
        e.apply_symm_apply])
  have hr : r₁.comp d₁ = r₂.comp d₂ :=
    AV.Chart.point_injective C (by rw [← hred₁, h, hred, eval₂ r₂])
  refine ⟨C, c, hcx, fun u ↦ ?_⟩
  have e₁ : g₁ (c u) = (d₁ u : Ω F) := DFunLike.congr_fun hc₁ u
  have e₂ : g₂ (c u) = (d₂ u : Ω F₂) := DFunLike.congr_fun hc₂ u
  have m₁ : g₁ (c u) ∈ W₁ := by rw [e₁]; exact (d₁ u).2
  have m₂ : g₂ (c u) ∈ W₂ := by rw [e₂]; exact (d₂ u).2
  refine ⟨m₁, m₂, ?_⟩
  rw [show (⟨g₁ (c u), m₁⟩ : W₁) = d₁ u from Subtype.ext e₁,
    show (⟨g₂ (c u), m₂⟩ : W₂) = d₂ u from Subtype.ext e₂]
  exact DFunLike.congr_fun hr u

/-- Converse: agreement of two marks on chart coordinates gives equal reductions
(no maximal-domain hypothesis needed). -/
theorem reduce_eq_of_chart_agree (J : SAV.AbVar K)
    {F₂ : Type} [Field F₂] [Algebra K F₂]
    {W₁ : ValuationSubring (Ω F)} [Algebra K W₁] [IsScalarTower K W₁ (Ω F)]
    {W₂ : ValuationSubring (Ω F₂)} [Algebra K W₂] [IsScalarTower K W₂ (Ω F₂)]
    {L : Type} [Field L] [Algebra K L]
    (r₁ : W₁ →ₐ[K] L) (r₂ : W₂ →ₐ[K] L) {E : Type} [Field E] [Algebra K E]
    (g₁ : E →ₐ[K] Ω F) (g₂ : E →ₐ[K] Ω F₂) (C : AV.Chart J) (c : C.R →ₐ[K] E)
    (h₁ : ∀ u, g₁ (c u) ∈ W₁) (h₂ : ∀ u, g₂ (c u) ∈ W₂)
    (hagree : ∀ u, r₁ ⟨g₁ (c u), h₁ u⟩ = r₂ ⟨g₂ (c u), h₂ u⟩) :
    reduce J r₁ (J.map g₁ (C.point c)) = reduce J r₂ (J.map g₂ (C.point c)) := by
  have key {B : Type} [Field B] [Algebra K B] {W : ValuationSubring (Ω B)}
      [Algebra K W] [IsScalarTower K W (Ω B)]
      (r : W →ₐ[K] L) (g : E →ₐ[K] Ω B) (hg : ∀ u, g (c u) ∈ W) :
      ∃ d : C.R →ₐ[K] W, (∀ u, (d u : Ω B) = g (c u)) ∧
        reduce J r (J.map g (C.point c)) = C.point (r.comp d) := by
    obtain ⟨e, he, hred⟩ : ∃ e : J.Point W ≃+ J.Point (Ω B),
        (∀ z, e z = J.map (IsScalarTower.toAlgHom K W (Ω B)) z) ∧
          ∀ y, reduce J r y = J.map r (e.symm y) := ⟨_, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let d : C.R →ₐ[K] W :=
      { (g.comp c).toRingHom.codRestrict W.toSubring hg with
        commutes' := fun k ↦ Subtype.ext
          (((g.comp c).commutes k).trans ((IsScalarTower.toAlgHom K W (Ω B)).commutes k).symm) }
    let z : J.Point W := Additive.ofMul (SAV.specMap d ≫ C.inclusion)
    have hmap {L' : Type} [Field L'] [Algebra K L'] (u : W →ₐ[K] L') :
        J.map u z = C.point (u.comp d) := by
      change Additive.ofMul (SAV.specMap u ≫ SAV.specMap d ≫ C.inclusion) =
        Additive.ofMul (SAV.specMap (u.comp d) ≫ C.inclusion)
      rw [SAV.specMap_comp, Category.assoc]
    have hz : e z = J.map g (C.point c) := by
      rw [he, hmap, AV.Chart.map_point C g c]
      rfl
    refine ⟨d, fun _ ↦ rfl, ?_⟩
    rw [hred, ← hz, e.symm_apply_apply, hmap]
  obtain ⟨d₁, hd₁, hr₁⟩ := key r₁ g₁ h₁
  obtain ⟨d₂, hd₂, hr₂⟩ := key r₂ g₂ h₂
  rw [hr₁, hr₂]
  refine congrArg C.point (AlgHom.ext fun u ↦ ?_)
  change r₁ (d₁ u) = r₂ (d₂ u)
  rw [show d₁ u = ⟨g₁ (c u), h₁ u⟩ from Subtype.ext (hd₁ u),
    show d₂ u = ⟨g₂ (c u), h₂ u⟩ from Subtype.ext (hd₂ u)]
  exact hagree u

end SectionConjecture.PointKummer

namespace SectionConjecture.PartI

variable {K E F₁ F₂ L : Type} [Field K] [Field E] [Algebra K E]
  [Field F₁] [Algebra K F₁] [Field F₂] [Algebra K F₂] [Field L] [Algebra K L]

/-- Equality of the specialized values determines the whole residue graph when
the chart functions, together with the agreed constants, give fractions
regular at each prime or the inverses of such fractions. This criterion applies
also when the graph is defined on the entire geometric function field. -/
theorem residueGraphOn_eq_of_reduce_eq (J : SAV.AbVar K)
    {W₁ : ValuationSubring (Ω F₁)} [Algebra K W₁] [IsScalarTower K W₁ (Ω F₁)]
    {W₂ : ValuationSubring (Ω F₂)} [Algebra K W₂] [IsScalarTower K W₂ (Ω F₂)]
    (r₁ : W₁ →ₐ[K] L) (r₂ : W₂ →ₐ[K] L)
    (hmax₁ : ∀ z : W₁, r₁ z ≠ 0 → (z : Ω F₁)⁻¹ ∈ W₁)
    (hmax₂ : ∀ z : W₂, r₂ z ≠ 0 → (z : Ω F₂)⁻¹ ∈ W₂)
    (g₁ : E →ₐ[K] Ω F₁) (g₂ : E →ₐ[K] Ω F₂) {x : J.Point E} (D A : Set E)
    (hA : A ⊆ residueEqualizer g₁.toRingHom g₂.toRingHom W₁ W₂ r₁.toRingHom r₂.toRingHom)
    (hlocal : ∀ (C : AV.Chart J) (c : C.R →ₐ[K] E), C.point c = x →
      let T := Subring.closure (A ∪ Set.range c)
      ∀ P : Ideal T, P.IsPrime → ∀ y ∈ D, ∃ a b : T, b ∉ P ∧
        (y * (b : E) = a ∨ (b : E) = y * a))
    (h : PointKummer.reduce J r₁ (J.map g₁ x) = PointKummer.reduce J r₂ (J.map g₂ x)) :
    residueGraphOn D g₁.toRingHom W₁ r₁.toRingHom =
      residueGraphOn D g₂.toRingHom W₂ r₂.toRingHom := by
  obtain ⟨C, c, hc, hcc⟩ := PointKummer.exists_chart_of_reduce_eq J r₁ r₂ hmax₂ g₁ g₂ x h
  let S := residueEqualizer g₁.toRingHom g₂.toRingHom W₁ W₂ r₁.toRingHom r₂.toRingHom
  let T := Subring.closure (A ∪ Set.range c)
  have hTS : T ≤ S := Subring.closure_le.mpr fun y hy ↦ by
    rcases hy with hy | ⟨u, rfl⟩
    · exact hA hy
    · exact mem_residueEqualizer.mpr (hcc u)
  let r : T →+* L := r₁.toRingHom.comp ((g₁.toRingHom.comp T.subtype).codRestrict W₁.toSubring
    fun a ↦ (mem_residueEqualizer.mp (hTS a.property)).1)
  apply (residueGraphOn_eq_iff D _ _ _ _ _ _).mpr
  intro y hy
  obtain ⟨a, b, hb, he⟩ := hlocal C c hc (RingHom.ker r) (RingHom.ker_isPrime r) y hy
  exact residue_eq_of_regular_equalizer _ _ _ _ _ _ hmax₁ hmax₂
    ⟨a, hTS a.property, b, hTS b.property,
      ⟨(mem_residueEqualizer.mp (hTS b.property)).1, fun h₀ ↦ hb (RingHom.mem_ker.mpr h₀)⟩, he⟩

/-- Two agreeing residue graphs specialize a point to the same value when
its chart coordinates are among the functions included in the graphs. -/
theorem reduce_eq_of_residueGraphOn_eq (J : SAV.AbVar K)
    {W₁ : ValuationSubring (Ω F₁)} [Algebra K W₁] [IsScalarTower K W₁ (Ω F₁)]
    {W₂ : ValuationSubring (Ω F₂)} [Algebra K W₂] [IsScalarTower K W₂ (Ω F₂)]
    (r₁ : W₁ →ₐ[K] L) (r₂ : W₂ →ₐ[K] L)
    (g₁ : E →ₐ[K] Ω F₁) (g₂ : E →ₐ[K] Ω F₂) {x : J.Point E} (D : Set E)
    (hD : ∀ (C : AV.Chart J) (c : C.R →ₐ[K] E), C.point c = x → Set.range c ⊆ D)
    (h : residueGraphOn D g₁.toRingHom W₁ r₁.toRingHom =
      residueGraphOn D g₂.toRingHom W₂ r₂.toRingHom) :
    PointKummer.reduce J r₁ (J.map g₁ x) = PointKummer.reduce J r₂ (J.map g₂ x) := by
  obtain ⟨C, d₁, hd₁, _⟩ := PointKummer.exists_chart_reduce J r₁ (J.map g₁ x)
  obtain ⟨c, hc, hgc⟩ := PointKummer.exists_chart_lift_of_map g₁ C _ hd₁
  have hcompare (u : C.R) :=
    (residueGraphOn_eq_iff D _ _ _ _ _ _).mp h (c u) (hD C c hc (Set.mem_range_self u))
  have h₁ (u : C.R) : g₁ (c u) ∈ W₁ := by
    rw [show g₁ (c u) = (d₁ u : Ω F₁) from DFunLike.congr_fun hgc u]
    exact (d₁ u).property
  have h₂ (u : C.R) : g₂ (c u) ∈ W₂ := (hcompare u).1.mp (h₁ u)
  have hl := PointKummer.reduce_eq_of_chart_agree J r₁ r₂ g₁ g₂ C c h₁ h₂
    fun u ↦ (hcompare u).2 (h₁ u) (h₂ u)
  rwa [hc] at hl

/-- At every prime of a Dedekind domain, each element of its fraction field
is a regular fraction or the inverse of a regular fraction. The alternative
at the generic prime simply uses the fraction field itself. -/
theorem exists_fraction_or_inv_of_dedekind {R Q : Type*} [CommRing R] [IsDedekindDomain R]
    [Field Q] [Algebra R Q] [IsFractionRing R Q] (P : Ideal R) [P.IsPrime] (x : Q) :
    ∃ a b : R, b ∉ P ∧
      (x * algebraMap R Q b = algebraMap R Q a ∨ algebraMap R Q b = x * algebraMap R Q a) := by
  by_cases hP : P = ⊥
  · obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) x
    exact ⟨a, b.val, by simp [hP, nonZeroDivisors.ne_zero b.property], Or.inl h⟩
  let v : IsDedekindDomain.HeightOneSpectrum R := ⟨P, inferInstance, hP⟩
  let W := IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime Q v
  have reg (z : Q) (hz : z ∈ W) :
      ∃ a b : R, b ∉ P ∧ z * algebraMap R Q b = algebraMap R Q a := by
    change ∃ (a b : R) (_ : b ∈ v.asIdeal.primeCompl),
      z = algebraMap R Q a * (algebraMap R Q b)⁻¹ at hz
    obtain ⟨a, b, hb, rfl⟩ := hz
    have hb₀ : b ≠ 0 := nonZeroDivisors.ne_zero (v.asIdeal.primeCompl_le_nonZeroDivisors hb)
    have hmap : algebraMap R Q b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R Q)).mpr hb₀
    exact ⟨a, b, hb, by rw [mul_assoc, inv_mul_cancel₀ hmap, mul_one]⟩
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, 1, Ideal.one_notMem P, Or.inl (by simp)⟩
  rcases W.mem_or_inv_mem x with h | h
  · obtain ⟨a, b, hb, he⟩ := reg x h
    exact ⟨a, b, hb, Or.inl he⟩
  · obtain ⟨a, b, hb, he⟩ := reg x⁻¹ h
    refine ⟨a, b, hb, Or.inr ?_⟩
    rw [← he, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]

end SectionConjecture.PartI
