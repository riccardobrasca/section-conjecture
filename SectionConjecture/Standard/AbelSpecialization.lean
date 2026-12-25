import SectionConjecture.PartI.TensorCentre
import SectionConjecture.AbelianVarieties.Reduction
import SectionConjecture.AbelianVarieties.ChartMap
import SectionConjecture.Standard.TorsionFinite
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.FunctionField.Place.Zeros

/-!
# Specializing points of an abelian variety at the places of a function field

For an abelian variety `A` over an algebraically closed field `k` and a function field `L/k`, every
place `R` of `L` gives a specialization `A(L) → A(k)`. A point with the same specialization at
infinitely many places is constant.
-/

namespace SectionConjecture.AbelSpecialization

open CategoryTheory AlgebraicGeometry SAV ConstantExtension IsLocalRing

noncomputable section

variable {k L M : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field M] [Algebra k M]
  (A : SAV.AbVar k)

omit [IsAlgClosed k] in
/-- The valuation ring of a place has at most one `k`-algebra map to `k`. -/
theorem algHom_integers_eq (R : TauCeti.Place k L) (r r' : R.integers →ₐ[k] k) : r = r' := by
  have hloc : IsLocalHom r'.toRingHom :=
    IsLocalHom.of_surjective _ fun c ↦ ⟨algebraMap k R.integers c, r'.commutes c⟩
  ext a
  have h0 : r (a - algebraMap k R.integers (r a)) = 0 := by
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  have hnu : ¬ IsUnit (a - algebraMap k R.integers (r a)) := fun h ↦
    not_isUnit_zero (h0 ▸ h.map r.toRingHom)
  have h1 : r' (a - algebraMap k R.integers (r a)) = 0 := by
    by_contra hne
    exact hnu (IsLocalHom.map_nonunit (f := r'.toRingHom) _ (isUnit_iff_ne_zero.mpr hne))
  rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at h1
  exact h1.symm

/-- Specialization `A(L) → A(k)` at a place of `L`, by properness. -/
def specializeAt (hL : TauCeti.IsFunctionField k L) (R : TauCeti.Place k L) :
    A.Point L →+ A.Point k :=
  (A.map (exists_isLocalHom_residue hL R).choose).comp
    (A.valuationEquiv R.integers L).symm.toAddMonoidHom

/-- Specialization is computed by any lift over the valuation ring. -/
theorem specializeAt_map (hL : TauCeti.IsFunctionField k L) (R : TauCeti.Place k L)
    (r : R.integers →ₐ[k] k) (z : A.Point R.integers) :
    specializeAt A hL R (A.map (IsScalarTower.toAlgHom k R.integers L) z) = A.map r z := by
  have h : (A.valuationEquiv R.integers L).symm
      (A.map (IsScalarTower.toAlgHom k R.integers L) z) = z :=
    (A.valuationEquiv R.integers L).symm_apply_apply z
  change A.map (exists_isLocalHom_residue hL R).choose
    ((A.valuationEquiv R.integers L).symm _) = _
  rw [h]
  exact congrArg (fun s ↦ A.map s z) (algHom_integers_eq R _ r)

/-- Specialization is compatible with a map of function fields carrying valuation rings. -/
theorem specializeAt_map_algHom (hL : TauCeti.IsFunctionField k L)
    (hM : TauCeti.IsFunctionField k M) (φ : L →ₐ[k] M) (R : TauCeti.Place k L)
    (Q : TauCeti.Place k M) (h : ∀ f ∈ R.integers, φ f ∈ Q.integers) (x : A.Point L) :
    specializeAt A hM Q (A.map φ x) = specializeAt A hL R x := by
  obtain ⟨z, rfl⟩ := (A.valuationEquiv R.integers L).surjective x
  obtain ⟨r, -⟩ := exists_isLocalHom_residue hM Q
  let ψ : R.integers →ₐ[k] Q.integers :=
    ⟨(φ.toRingHom.comp R.integers.subtype).codRestrict Q.integers.toSubring (fun z ↦ h z z.2),
      fun c ↦ Subtype.ext (φ.commutes c)⟩
  have hψ : φ.comp (IsScalarTower.toAlgHom k R.integers L) =
      (IsScalarTower.toAlgHom k Q.integers M).comp ψ := AlgHom.ext fun _ ↦ rfl
  rw [SAV.AbVar.valuationEquiv_apply, ← A.map_comp, hψ, A.map_comp, specializeAt_map A hM Q r,
    ← A.map_comp, specializeAt_map A hL R (r.comp ψ)]

omit [IsAlgClosed k] in
private theorem algHom_base_ext {B : Type} [CommRing B] [Algebra k B] (φ ψ : k →ₐ[k] B) : φ = ψ :=
  AlgHom.ext fun x ↦ (φ.commutes x).trans (ψ.commutes x).symm

/-- A constant point specializes to itself. -/
theorem specializeAt_const (hL : TauCeti.IsFunctionField k L) (R : TauCeti.Place k L)
    (c : A.Point k) : specializeAt A hL R (A.map (Algebra.ofId k L) c) = c := by
  obtain ⟨r, -⟩ := exists_isLocalHom_residue hL R
  rw [algHom_base_ext (Algebra.ofId k L)
      ((IsScalarTower.toAlgHom k R.integers L).comp (Algebra.ofId k R.integers)),
    A.map_comp, specializeAt_map A hL R r, ← A.map_comp,
    algHom_base_ext (r.comp (Algebra.ofId k R.integers)) (AlgHom.id k k)]
  apply Additive.toMul.injective
  change specMap (AlgHom.id k k) ≫ Additive.toMul c = _
  rw [specMap_id, Category.id_comp]

/-- A point whose specialization is `c` at infinitely many places is the constant point `c`. -/
theorem eq_map_ofId_of_infinite (hL : TauCeti.IsFunctionField k L) {w : A.Point L}
    {c : A.Point k} (h : {R : TauCeti.Place k L | specializeAt A hL R w = c}.Infinite) :
    w = A.map (Algebra.ofId k L) c := by
  obtain ⟨B, _, _, i, hi, q, hq⟩ :=
    SAV.exists_spec_patch (X := A.sch) ((Additive.toMul c).left (closedPoint k))
  -- At each such place both points factor through one affine chart `Spec B`.
  have key (R : TauCeti.Place k L) (hR : specializeAt A hL R w = c) :
      ∃ (d : B →ₐ[k] R.integers) (r : R.integers →ₐ[k] k),
        specMap ((IsScalarTower.toAlgHom k R.integers L).comp d) ≫ i = Additive.toMul w ∧
        specMap (r.comp d) ≫ i = Additive.toMul c := by
    let r := (exists_isLocalHom_residue hL R).choose
    have hr : IsLocalHom r.toRingHom := (exists_isLocalHom_residue hL R).choose_spec
    let z := (A.valuationEquiv R.integers L).symm w
    have hz : specMap (IsScalarTower.toAlgHom k R.integers L) ≫ Additive.toMul z =
        Additive.toMul w :=
      congrArg Additive.toMul ((A.valuationEquiv R.integers L).apply_symm_apply w)
    have hc : specMap r ≫ Additive.toMul z = Additive.toMul c := congrArg Additive.toMul hR
    have hcl : (Additive.toMul z).left (closedPoint R.integers) =
        (Additive.toMul c).left (closedPoint k) := by
      rw [← hc]
      change _ = (Additive.toMul z).left
        (Spec.map (CommRingCat.ofHom r.toRingHom) (closedPoint k))
      rw [Spec_closedPoint]
    have hran : Set.range (Additive.toMul z).left ⊆ Set.range i.left := by
      rintro _ ⟨y, rfl⟩
      refine Specializes.mem_open ((specializes_closedPoint (R := R.integers) y).map
        (Additive.toMul z).left.continuous) i.left.isOpenEmbedding.isOpen_range ?_
      rw [hcl]
      exact ⟨q, hq⟩
    obtain ⟨d, hd⟩ := SAV.lift_spec_patch i (Additive.toMul z) hran
    refine ⟨d, r, ?_, ?_⟩
    · rw [specMap_comp, Category.assoc, hd, hz]
    · rw [specMap_comp, Category.assoc, hd, hc]
  obtain ⟨R₀, hR₀⟩ := h.nonempty
  obtain ⟨d₀, r₀, hw₀, hc₀⟩ := key R₀ hR₀
  let g : B →ₐ[k] L := (IsScalarTower.toAlgHom k R₀.integers L).comp d₀
  let κ : B →ₐ[k] k := r₀.comp d₀
  -- `g b - κ b` vanishes at infinitely many places, so it is zero.
  have hg : g = (Algebra.ofId k L).comp κ := by
    refine AlgHom.ext fun b ↦ ?_
    by_contra hne
    replace hne : g b ≠ algebraMap k L (κ b) := hne
    refine h ((TauCeti.Place.finite_setOf_ord_pos hL
      (g b - algebraMap k L (κ b))).subset fun R hR ↦ ?_)
    obtain ⟨d, r, hw, hc⟩ := key R hR
    have hdg : (IsScalarTower.toAlgHom k R.integers L).comp d = g :=
      SAV.specMap_patch_injective i (hw.trans hw₀.symm)
    have hdκ : r.comp d = κ := SAV.specMap_patch_injective i (hc.trans hc₀.symm)
    let e : R.integers := d b - algebraMap k R.integers (κ b)
    have he : (e : L) = g b - algebraMap k L (κ b) :=
      congrArg (· - algebraMap k L (κ b)) (DFunLike.congr_fun hdg b)
    have hre : r e = 0 := by
      change r (d b - algebraMap k R.integers (κ b)) = 0
      rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero]
      exact DFunLike.congr_fun hdκ b
    have hnu : ¬ IsUnit e := fun hu ↦ not_isUnit_zero (hre ▸ hu.map r.toRingHom)
    have hne' : (e : L) ≠ 0 := by rw [he]; exact sub_ne_zero.mpr hne
    change 0 < R.ord (g b - algebraMap k L (κ b))
    rw [← he]
    exact lt_of_le_of_ne (R.mem_integers_iff_ord_nonneg.mp e.2)
      fun h0 ↦ hnu ((R.isUnit_iff_ord_eq_zero hne').mpr h0.symm)
  apply Additive.toMul.injective
  change Additive.toMul w = specMap (Algebra.ofId k L) ≫ Additive.toMul c
  rw [← hw₀, ← hc₀, ← Category.assoc, ← specMap_comp]
  exact congrArg (fun φ ↦ specMap φ ≫ i) hg

/-- If the specializations of a point differ by `n`-torsion only, they all agree. -/
theorem specializeAt_eq_of_nsmul (hL : TauCeti.IsFunctionField k L) {n : ℕ} (hn : 0 < n)
    {w : A.Point L}
    (h : ∀ Q Q' : TauCeti.Place k L, n • (specializeAt A hL Q w - specializeAt A hL Q' w) = 0)
    (Q Q' : TauCeti.Place k L) : specializeAt A hL Q w = specializeAt A hL Q' w := by
  have := TauCeti.Place.infinite hL
  have := Standard.finite_nsmul_eq_zero A k hn
  let f : TauCeti.Place k L → {x : A.Point k // n • x = 0} := fun R ↦
    ⟨specializeAt A hL R w - specializeAt A hL Q w, h R Q⟩
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber f
  obtain ⟨c, hc⟩ : ∃ c, w = A.map (Algebra.ofId k L) c := by
    refine ⟨y.1 + specializeAt A hL Q w, eq_map_ofId_of_infinite A hL ?_⟩
    refine Set.Infinite.mono (fun R hR ↦ ?_) (Set.infinite_coe_iff.mp hy)
    exact sub_eq_iff_eq_add.mp (congrArg Subtype.val (show f R = y from hR))
  rw [hc, specializeAt_const, specializeAt_const]

end

end SectionConjecture.AbelSpecialization
