import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
import SectionConjecture.Ported.TauCeti.Euler.KernelCokernel
import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality
import TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeZero
import TauCeti.RepresentationTheory.Homological.ContCohomology.ExactCochains

/-!
# The connecting relation for continuous cohomology with topological coefficients

Let `X → Y → Z` be an exact sequence of topological representations of a topological group `G`,
with `ι : X → Y` a topological embedding. If it is not exact on cochains there is no connecting
map `Hⁿ(G, Z) → Hⁿ⁺¹(G, X)`, but there is always the relation `IsConnecting ι κ z' z`: the classes
`z'` and `z` have cocycles `c'` and `c` for which some cochain `ℓ` of `Y` satisfies `κ ℓ = c'` and
`d ℓ = ι c`. This file proves what a dimension shift needs of it.

* `IsConnecting.sub_smul`: the relation is linear.
* `IsConnecting.right_eq_zero`, `IsConnecting.right_eq_zero_zero`: `z = 0` if `z' = 0`; in positive
  degree this needs lifts of cochains along `κ`.
* `IsConnecting.left_eq_zero`: `z' = 0` if `z = 0` and `Y` is acyclic in the degree of `z'`.
  In general, `z'` then comes from `Y` (`IsConnecting.exists_coeffMap_eq`).
* `exists_isConnecting_left`, `exists_isConnecting_right`: existence of `z'` and of `z`.
* `IsConnecting.map`: the relation is natural for compatible pairs.
* `IsConnecting.cup`: `(w ⌣ z', (-1)ᵐ • (w ⌣ z))` is connecting if `(z', z)` is and `w` has
  degree `m`.
-/

namespace SectionConjecture.Foundations

open CategoryTheory TauCeti ContinuousCohomology

section Cochains

variable {k : Type} [Ring k] [TopologicalSpace k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A cocycle with zero class is a coboundary. -/
theorem exists_d_eq_iCycles_of_π_eq_zero {X : TopRep.{0} k G} {n : ℕ} (x : cocycles X (n + 1))
    (hx : π X (n + 1) x = 0) :
    ∃ y, ((TopRep.homogeneousCochains X).d n (n + 1)).hom y =
      (TopRep.homogeneousCochains X).iCycles (n + 1) x := by
  obtain ⟨y, hy⟩ := ((TopRep.homogeneousCochains X).homologyπ_eq_zero_iff (n + 1)
    (CochainComplex.prev_nat_succ n)).1 hx
  exact ⟨y, by rw [← hy, HomologicalComplex.iCycles_toCycles_apply]⟩

/-- A coboundary has zero class. -/
theorem π_eq_zero_of_d_eq_iCycles {X : TopRep.{0} k G} {n : ℕ} (x : cocycles X (n + 1))
    (y : (TopRep.homogeneousCochains X).X n)
    (hy : ((TopRep.homogeneousCochains X).d n (n + 1)).hom y =
      (TopRep.homogeneousCochains X).iCycles (n + 1) x) :
    π X (n + 1) x = 0 := by
  refine ((TopRep.homogeneousCochains X).homologyπ_eq_zero_iff (n + 1)
    (CochainComplex.prev_nat_succ n)).2 ⟨y, ?_⟩
  apply (TopRep.homogeneousCochains X).iCycles_injective (n + 1)
  rw [HomologicalComplex.iCycles_toCycles_apply, hy]

/-- A cocycle of degree zero with zero class is zero. -/
theorem iCycles_eq_zero_of_π_eq_zero {X : TopRep.{0} k G} (x : cocycles X 0)
    (hx : π X 0 x = 0) : (TopRep.homogeneousCochains X).iCycles 0 x = 0 := by
  have : x = 0 := (TopRep.homogeneousCochains X).homologyπ_injective_of_d_eq_zero
    CochainComplex.prev_nat_zero ((TopRep.homogeneousCochains X).shape 0 0 (by simp))
    (hx.trans (_root_.map_zero _).symm)
  rw [this, _root_.map_zero]

/-- A cochain with zero differential is a cocycle. -/
theorem exists_iCycles_eq {X : TopRep.{0} k G} {n : ℕ} (x : (TopRep.homogeneousCochains X).X n)
    (hx : ((TopRep.homogeneousCochains X).d n (n + 1)).hom x = 0) :
    ∃ c : cocycles X n, (TopRep.homogeneousCochains X).iCycles n c = x :=
  ⟨(TopRep.homogeneousCochains X).cyclesMkOfEq x (n + 1) (CochainComplex.next ℕ n) hx,
    HomologicalComplex.iCycles_cyclesMkOfEq _ _ _ _ _⟩

/-- The differential of a coboundary vanishes. -/
theorem cochain_d_d (X : TopRep.{0} k G) (n : ℕ) (x : (TopRep.homogeneousCochains X).X n) :
    ((TopRep.homogeneousCochains X).d (n + 1) (n + 2)).hom
      (((TopRep.homogeneousCochains X).d n (n + 1)).hom x) = 0 := by
  have := ConcreteCategory.congr_hom
    ((TopRep.homogeneousCochains X).d_comp_d n (n + 1) (n + 2)) x
  simpa only [ConcreteCategory.comp_apply, TopModuleCat.hom_zero_apply] using this

/-- Maps of cochains commute with the differentials. -/
theorem d_cochainsMap {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (φ : H →ₜ* G) {X : TopRep.{0} k G} {Y : TopRep.{0} k H}
    (g : TopRep.res (φ : H →* G) X ⟶ Y) (i j : ℕ) (x : (TopRep.homogeneousCochains X).X i) :
    ((TopRep.homogeneousCochains Y).d i j).hom ((cochainsMap φ g).f i x) =
      (cochainsMap φ g).f j (((TopRep.homogeneousCochains X).d i j).hom x) := by
  have := ConcreteCategory.congr_hom ((cochainsMap φ g).comm i j) x
  simpa only [ConcreteCategory.comp_apply] using this

/-- `d_cochainsMap` for a map of coefficients. -/
theorem d_cochainsMap_id {X Y : TopRep.{0} k G} (g : X ⟶ Y) (i j : ℕ)
    (x : (TopRep.homogeneousCochains X).X i) :
    ((TopRep.homogeneousCochains Y).d i j).hom
        ((cochainsMap (X := X) (ContinuousMonoidHom.id G) g).f i x) =
      (cochainsMap (X := X) (ContinuousMonoidHom.id G) g).f j
        (((TopRep.homogeneousCochains X).d i j).hom x) :=
  d_cochainsMap (ContinuousMonoidHom.id G) g i j x

/-- The identity induces the identity on cochains. -/
theorem cochainsMap_id_id (X : TopRep.{0} k G) (n : ℕ)
    (x : (TopRep.homogeneousCochains X).X n) :
    (cochainsMap (ContinuousMonoidHom.id G) (𝟙 X)).f n x = x := by
  rw [ContinuousCohomology.cochainsMap_id]
  rfl

/-- A map of coefficients on the class of a cocycle. -/
theorem coeffMap_π {X Y : TopRep.{0} k G} (g : X ⟶ Y) (n : ℕ) (x : cocycles X n) :
    TauCeti.ContinuousCohomology.coeffMap g n (π X n x) =
      π Y n (cocyclesMap (X := X) (ContinuousMonoidHom.id G) g n x) :=
  TauCeti.ContinuousCohomology.map_π_apply (X := X) (ContinuousMonoidHom.id G) g n x

/-- The cochain underlying the image of a cocycle under a map of coefficients. -/
theorem iCycles_cocyclesMap_id {X Y : TopRep.{0} k G} (g : X ⟶ Y) (n : ℕ) (x : cocycles X n) :
    (TopRep.homogeneousCochains Y).iCycles n
        (cocyclesMap (X := X) (ContinuousMonoidHom.id G) g n x) =
      (cochainsMap (X := X) (ContinuousMonoidHom.id G) g).f n
        ((TopRep.homogeneousCochains X).iCycles n x) :=
  TauCeti.ContinuousCohomology.iCycles_cocyclesMap_apply (X := X) (ContinuousMonoidHom.id G) g n x

private theorem resolutionMap_comm {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (φ : H →ₜ* G) {X Y : TopRep.{0} k G} {X' Y' : TopRep.{0} k H}
    (ι : X ⟶ Y) (ι' : X' ⟶ Y') (α : TopRep.res (φ : H →* G) X ⟶ X')
    (β : TopRep.res (φ : H →* G) Y ⟶ Y')
    (h : ∀ x : X.V, ι'.hom (α.hom x) = β.hom (ι.hom x)) :
    ∀ (i : ℕ) (F : (TopRep.resolutionX X i).V),
      (resolutionMap (ContinuousMonoidHom.id H) ι' i).hom ((resolutionMap φ α i).hom F) =
        (resolutionMap φ β i).hom ((resolutionMap (ContinuousMonoidHom.id G) ι i).hom F)
  | 0, x => h x
  | i + 1, F => ContinuousMap.ext fun g ↦ resolutionMap_comm φ ι ι' α β h i (F (φ g))

/-- A commutative square of coefficient maps induces one on cochains. -/
theorem cochainsMap_comm {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (φ : H →ₜ* G) {X Y : TopRep.{0} k G} {X' Y' : TopRep.{0} k H}
    (ι : X ⟶ Y) (ι' : X' ⟶ Y') (α : TopRep.res (φ : H →* G) X ⟶ X')
    (β : TopRep.res (φ : H →* G) Y ⟶ Y')
    (h : ∀ x : X.V, ι'.hom (α.hom x) = β.hom (ι.hom x)) (n : ℕ)
    (x : (TopRep.homogeneousCochains X).X n) :
    (cochainsMap (ContinuousMonoidHom.id H) ι').f n ((cochainsMap φ α).f n x) =
      (cochainsMap φ β).f n ((cochainsMap (ContinuousMonoidHom.id G) ι).f n x) :=
  Subtype.ext (resolutionMap_comm φ ι ι' α β h (n + 1) x.1)

end Cochains

section Relation

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X Y Z : TopRep.{0} k G}

/-- **The connecting relation** of a sequence `X → Y → Z` of topological representations: the
classes `z' ∈ Hⁿ(G, Z)` and `z ∈ Hⁿ⁺¹(G, X)` have cocycles `c'` and `c` for which a cochain `ℓ` of
`Y` satisfies `κ ℓ = c'` and `d ℓ = ι c`. -/
def IsConnecting (ι : X ⟶ Y) (κ : Y ⟶ Z) {n : ℕ} (z' : continuousCohomology n Z)
    (z : continuousCohomology (n + 1) X) : Prop :=
  ∃ (c' : cocycles Z n) (c : cocycles X (n + 1)) (ℓ : (TopRep.homogeneousCochains Y).X n),
    π Z n c' = z' ∧ π X (n + 1) c = z ∧
    (cochainsMap (X := Y) (ContinuousMonoidHom.id G) κ).f n ℓ =
      (TopRep.homogeneousCochains Z).iCycles n c' ∧
    ((TopRep.homogeneousCochains Y).d n (n + 1)).hom ℓ =
      (cochainsMap (X := X) (ContinuousMonoidHom.id G) ι).f (n + 1)
        ((TopRep.homogeneousCochains X).iCycles (n + 1) c)

variable {ι : X ⟶ Y} {κ : Y ⟶ Z} {n : ℕ}

/-- The connecting relation is linear. -/
theorem IsConnecting.sub_smul {z₁' z₂' : continuousCohomology n Z}
    {z₁ z₂ : continuousCohomology (n + 1) X} (h₁ : IsConnecting ι κ z₁' z₁)
    (h₂ : IsConnecting ι κ z₂' z₂) (r : k) :
    IsConnecting ι κ (z₁' - r • z₂') (z₁ - r • z₂) := by
  obtain ⟨c₁', c₁, ℓ₁, rfl, rfl, hκ₁, hd₁⟩ := h₁
  obtain ⟨c₂', c₂, ℓ₂, rfl, rfl, hκ₂, hd₂⟩ := h₂
  refine ⟨c₁' - r • c₂', c₁ - r • c₂, ℓ₁ - r • ℓ₂, ?_, ?_, ?_, ?_⟩
  · rw [map_sub, _root_.map_smul]
  · rw [map_sub, _root_.map_smul]
  · rw [map_sub, _root_.map_smul, map_sub, _root_.map_smul, hκ₁, hκ₂]
  · rw [map_sub, _root_.map_smul, map_sub, _root_.map_smul, map_sub, _root_.map_smul, hd₁, hd₂]

/-- In degree zero, `z` is determined by `z'`. -/
theorem IsConnecting.right_eq_zero_zero (hι : Topology.IsEmbedding ι.hom)
    (hex : Function.Exact ι.hom κ.hom) {z : continuousCohomology 1 X}
    (h : IsConnecting ι κ (n := 0) 0 z) : z = 0 := by
  obtain ⟨c', c, ℓ, hc', rfl, hκ, hd⟩ := h
  rw [iCycles_eq_zero_of_π_eq_zero c' hc'] at hκ
  obtain ⟨u, hu⟩ := (TauCeti.ContinuousCohomology.cochainsMap_id_f_exact hι hex 0 _).1 hκ
  refine π_eq_zero_of_d_eq_iCycles _ u ?_
  apply TauCeti.ContinuousCohomology.cochainsMap_f_injective (ContinuousMonoidHom.id G) ι
    Function.surjective_id hι.injective 1
  rw [← d_cochainsMap_id, ← hd]
  exact congrArg _ hu

/-- In positive degree, `z` is determined by `z'` if cochains lift along `Y → Z`. -/
theorem IsConnecting.right_eq_zero (hι : Topology.IsEmbedding ι.hom)
    (hex : Function.Exact ι.hom κ.hom)
    (hsurj : Function.Surjective ((cochainsMap (X := Y) (ContinuousMonoidHom.id G) κ).f n).hom)
    {z : continuousCohomology (n + 2) X}
    (h : IsConnecting ι κ (n := n + 1) 0 z) : z = 0 := by
  obtain ⟨c', c, ℓ, hc', rfl, hκ, hd⟩ := h
  obtain ⟨η, hη⟩ := exists_d_eq_iCycles_of_π_eq_zero c' hc'
  obtain ⟨l, hl⟩ := hsurj η
  have hθ : (cochainsMap (X := Y) (ContinuousMonoidHom.id G) κ).f (n + 1)
      (ℓ - ((TopRep.homogeneousCochains Y).d n (n + 1)).hom l) = 0 := by
    rw [map_sub, ← d_cochainsMap_id, hκ, ← hη]
    exact sub_eq_zero.2 (congrArg _ hl.symm)
  obtain ⟨u, hu⟩ := (TauCeti.ContinuousCohomology.cochainsMap_id_f_exact hι hex (n + 1) _).1 hθ
  refine π_eq_zero_of_d_eq_iCycles _ u ?_
  apply TauCeti.ContinuousCohomology.cochainsMap_f_injective (ContinuousMonoidHom.id G) ι
    Function.surjective_id hι.injective (n + 1 + 1)
  rw [← d_cochainsMap_id, ← hd]
  refine (congrArg ((TopRep.homogeneousCochains Y).d (n + 1) (n + 1 + 1)).hom hu).trans ?_
  rw [map_sub, cochain_d_d, sub_zero]

/-- If `z = 0` then `z'` is the image of a class of `Y`. -/
theorem IsConnecting.exists_coeffMap_eq {z' : continuousCohomology n Z}
    (hικ : ι ≫ κ = 0) (h : IsConnecting ι κ z' 0) :
    ∃ y : continuousCohomology n Y, TauCeti.ContinuousCohomology.coeffMap κ n y = z' := by
  obtain ⟨c', c, ℓ, rfl, hc, hκ, hd⟩ := h
  obtain ⟨u, hu⟩ := exists_d_eq_iCycles_of_π_eq_zero c hc
  obtain ⟨y, hy⟩ := exists_iCycles_eq
    (ℓ - (cochainsMap (X := X) (ContinuousMonoidHom.id G) ι).f n u) (by
      rw [map_sub, hd, d_cochainsMap_id, hu, sub_self])
  refine ⟨π Y n y, (coeffMap_π κ n y).trans ?_⟩
  congr 1
  apply (TopRep.homogeneousCochains Z).iCycles_injective n
  rw [iCycles_cocyclesMap_id, hy, map_sub, hκ]
  refine (congrArg (_ - ·) ?_).trans (sub_zero _)
  rw [TauCeti.ContinuousCohomology.cochainsMap_id_apply_of_comp_eq ι κ hικ n u]
  exact congrArg (fun F ↦ (F.f n).hom u)
    (TauCeti.ContinuousCohomology.cochainsMap_zero (X := X) (Y := Z) (ContinuousMonoidHom.id G))

/-- If `z = 0` and `Y` is acyclic in the degree of `z'`, then `z' = 0`. -/
theorem IsConnecting.left_eq_zero {z' : continuousCohomology n Z} (hικ : ι ≫ κ = 0)
    (hY : Subsingleton (continuousCohomology n Y)) (h : IsConnecting ι κ z' 0) : z' = 0 := by
  obtain ⟨y, rfl⟩ := h.exists_coeffMap_eq hικ
  rw [Subsingleton.elim y 0, _root_.map_zero]

/-- The image of a class of `Y` is related to `0`. -/
theorem isConnecting_coeffMap (y : continuousCohomology n Y) :
    IsConnecting ι κ (TauCeti.ContinuousCohomology.coeffMap κ n y) 0 := by
  obtain ⟨y, rfl⟩ := (TopRep.homogeneousCochains Y).homologyπ_surjective n y
  refine ⟨cocyclesMap (X := Y) (ContinuousMonoidHom.id G) κ n y, 0,
    (TopRep.homogeneousCochains Y).iCycles n y, (coeffMap_π κ n y).symm, _root_.map_zero _,
    (iCycles_cocyclesMap_id κ n y).symm, ?_⟩
  · rw [HomologicalComplex.d_iCycles_apply, _root_.map_zero, _root_.map_zero]

/-- If `Y` is acyclic in the degree of `z`, some `z'` is related to `z`. -/
theorem exists_isConnecting_left (hικ : ι ≫ κ = 0)
    (hY : Subsingleton (continuousCohomology (n + 1) Y)) (z : continuousCohomology (n + 1) X) :
    ∃ z' : continuousCohomology n Z, IsConnecting ι κ z' z := by
  obtain ⟨c, rfl⟩ := (TopRep.homogeneousCochains X).homologyπ_surjective (n + 1) z
  obtain ⟨ℓ, hℓ⟩ := exists_d_eq_iCycles_of_π_eq_zero
    (cocyclesMap (X := X) (ContinuousMonoidHom.id G) ι (n + 1) c) (Subsingleton.elim _ _)
  rw [iCycles_cocyclesMap_id] at hℓ
  obtain ⟨c', hc'⟩ := exists_iCycles_eq
    ((cochainsMap (X := Y) (ContinuousMonoidHom.id G) κ).f n ℓ) (by
      rw [d_cochainsMap_id, hℓ,
        TauCeti.ContinuousCohomology.cochainsMap_id_apply_of_comp_eq ι κ hικ (n + 1)]
      exact congrArg (fun F ↦ (F.f (n + 1)).hom ((TopRep.homogeneousCochains X).iCycles (n + 1) c))
        (TauCeti.ContinuousCohomology.cochainsMap_zero (X := X) (Y := Z)
          (ContinuousMonoidHom.id G)))
  exact ⟨π Z n c', c', c, ℓ, rfl, rfl, hc'.symm, hℓ⟩

/-- If cochains lift along `Y → Z`, some `z` is related to `z'`. -/
theorem exists_isConnecting_right (hι : Topology.IsEmbedding ι.hom)
    (hex : Function.Exact ι.hom κ.hom)
    (hsurj : Function.Surjective ((cochainsMap (X := Y) (ContinuousMonoidHom.id G) κ).f n).hom)
    (z' : continuousCohomology n Z) :
    ∃ z : continuousCohomology (n + 1) X, IsConnecting ι κ z' z := by
  obtain ⟨c', rfl⟩ := (TopRep.homogeneousCochains Z).homologyπ_surjective n z'
  obtain ⟨ℓ, hℓ⟩ := hsurj ((TopRep.homogeneousCochains Z).iCycles n c')
  have h0 : (cochainsMap (X := Y) (ContinuousMonoidHom.id G) κ).f (n + 1)
      (((TopRep.homogeneousCochains Y).d n (n + 1)).hom ℓ) = 0 := by
    rw [← d_cochainsMap_id]
    refine (congrArg ((TopRep.homogeneousCochains Z).d n (n + 1)).hom hℓ).trans ?_
    exact HomologicalComplex.d_iCycles_apply _ _ _
  obtain ⟨u, hu⟩ := (TauCeti.ContinuousCohomology.cochainsMap_id_f_exact hι hex (n + 1) _).1 h0
  obtain ⟨c, hc⟩ := exists_iCycles_eq u (by
    apply TauCeti.ContinuousCohomology.cochainsMap_f_injective (ContinuousMonoidHom.id G) ι
      Function.surjective_id hι.injective (n + 1 + 1)
    rw [← d_cochainsMap_id, _root_.map_zero]
    exact (congrArg ((TopRep.homogeneousCochains Y).d (n + 1) (n + 1 + 1)).hom hu).trans
      (cochain_d_d Y n ℓ))
  exact ⟨π X (n + 1) c, c', c, ℓ, rfl, rfl, hℓ, by rw [hc]; exact hu.symm⟩

/-- The connecting relation is natural for compatible pairs. -/
theorem IsConnecting.map {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X' Y' Z' : TopRep.{0} k H} {ι' : X' ⟶ Y'} {κ' : Y' ⟶ Z'} (φ : H →ₜ* G)
    (α : TopRep.res (φ : H →* G) X ⟶ X') (β : TopRep.res (φ : H →* G) Y ⟶ Y')
    (γ : TopRep.res (φ : H →* G) Z ⟶ Z')
    (hαβ : ∀ x : X.V, ι'.hom (α.hom x) = β.hom (ι.hom x))
    (hβγ : ∀ y : Y.V, κ'.hom (β.hom y) = γ.hom (κ.hom y))
    {z' : continuousCohomology n Z} {z : continuousCohomology (n + 1) X}
    (h : IsConnecting ι κ z' z) :
    IsConnecting ι' κ' (ContinuousCohomology.map φ γ n z')
      (ContinuousCohomology.map φ α (n + 1) z) := by
  obtain ⟨c', c, ℓ, rfl, rfl, hκ, hd⟩ := h
  refine ⟨cocyclesMap φ γ n c', cocyclesMap φ α (n + 1) c, (cochainsMap φ β).f n ℓ, ?_, ?_, ?_, ?_⟩
  · rw [TauCeti.ContinuousCohomology.map_π_apply]
  · rw [TauCeti.ContinuousCohomology.map_π_apply]
  · rw [cochainsMap_comm φ κ κ' β γ hβγ, hκ, TauCeti.ContinuousCohomology.iCycles_cocyclesMap_apply]
  · rw [d_cochainsMap, hd, TauCeti.ContinuousCohomology.iCycles_cocyclesMap_apply,
      cochainsMap_comm φ ι ι' α β hαβ]

/-- **The connecting relation and cup products.** Let pairings of `W` with `X`, `Y` and `Z` be
compatible with `X → Y → Z` and `X₁ → Y₁ → Z₁`. If `z'` and `z` are related and `w ∈ Hᵐ(G, W)`, then
`w ⌣ z'` and `(-1)ᵐ • (w ⌣ z)` are. -/
theorem IsConnecting.cup {W X₁ Y₁ Z₁ : TopRep.{0} k G} {ι₁ : X₁ ⟶ Y₁} {κ₁ : Y₁ ⟶ Z₁}
    (P : TopPairing W X X₁) (P' : TopPairing W Y Y₁) (P'' : TopPairing W Z Z₁)
    (hι : ∀ w x, ι₁.hom (P.bil w x) = P'.bil w (ι.hom x))
    (hκ : ∀ w y, κ₁.hom (P'.bil w y) = P''.bil w (κ.hom y)) (m : ℕ)
    (w : continuousCohomology m W)
    {z' : continuousCohomology n Z} {z : continuousCohomology (n + 1) X}
    (h : IsConnecting ι κ z' z) :
    IsConnecting ι₁ κ₁ (P''.cup m n w z') ((-1 : k) ^ m • P.cup m (n + 1) w z) := by
  obtain ⟨c', c, ℓ, rfl, rfl, hκℓ, hd⟩ := h
  obtain ⟨ω, rfl⟩ := (TopRep.homogeneousCochains W).homologyπ_surjective m w
  refine ⟨P''.cupCocycles m n ω c', (-1 : k) ^ m • P.cupCocycles m (n + 1) ω c,
    P'.cupCochain m n ((TopRep.homogeneousCochains W).iCycles m ω) ℓ, ?_, ?_, ?_, ?_⟩
  · rw [TopPairing.cup_π]
  · rw [TopPairing.cup_π]
    exact _root_.map_smul _ _ _
  · rw [TopPairing.iCycles_cupCocycles, P'.cupCochain_cochainsMap P'' (ContinuousMonoidHom.id G)
      (𝟙 W) κ κ₁ hκ, cochainsMap_id_id, hκℓ]
  · have hl := P'.cupCochain_leibniz m n ((TopRep.homogeneousCochains W).iCycles m ω) ℓ
    rw [HomologicalComplex.d_iCycles_apply, LinearMap.map_zero₂, _root_.map_zero, zero_add, hd]
      at hl
    refine hl.trans ?_
    change _ = (cochainsMap (X := X₁) (ContinuousMonoidHom.id G) ι₁).f (m + (n + 1))
      ((TopRep.homogeneousCochains X₁).iCycles (m + (n + 1))
        ((-1 : k) ^ m • P.cupCocycles m (n + 1) ω c))
    rw [_root_.map_smul, _root_.map_smul, TopPairing.iCycles_cupCocycles,
      P.cupCochain_cochainsMap P' (ContinuousMonoidHom.id G) (𝟙 W) ι ι₁ hι, cochainsMap_id_id]

end Relation

end SectionConjecture.Foundations
