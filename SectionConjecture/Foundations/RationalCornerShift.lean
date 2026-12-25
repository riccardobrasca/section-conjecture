import Mathlib.Analysis.Normed.Operator.Banach
import SectionConjecture.Foundations.InflationInjectiveTwo
import SectionConjecture.Foundations.RationalCupShift
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.GradedComm

/-!
# The corner product of the Hochschild–Serre spectral sequence, by dimension shifting

Let `1 → N → G → Q → 1` be an extension of profinite groups with `cd_p N ≤ 2`, and `μ : B × A → C`
a pairing of continuous `ℚ_p`-representations of `G`. This file proves that `infl(w) ⌣ a ≠ 0` in
`H⁴(G, C)` for a nonzero `w ∈ H²(Q, B₀)`, `B₀` a line mapping to `B`, and a class `a ∈ H²(G, A)`
whose restriction to `N` is nonzero, when `H²(N, A)` is a line and `μ(b, -) : A ≅ C` for the nonzero
`b ∈ B₀` (`cup_inflation_ne_zero_of_banach`). It does so without the spectral sequence. Write
`X₁ = C(G, X) ⧸ X` and `X₂ = (X₁)₁`.

* `C(G, X)` is acyclic for `G` and for `N`, so `a` is the double connecting image of an invariant
  vector `a₂ ∈ A₂ᴳ`, and `infl(w) ⌣ a` is that of `infl(w) ⌣ a₂ ∈ H²(G, C₂)`; if the first vanishes,
  so does the second (`IsConnecting.cup`, `IsConnecting.left_eq_zero`).
* `infl(w) ⌣ a₂` is the inflation of `ψ_* w`, for `ψ : B₀ → C₂ᴺ`, `b ↦ μ₂(b, a₂)`
  (`cup_degreeZeroClass`). As `H¹(N, C₂) ≅ H³(N, C) = 0`
  (`subsingleton_continuousCohomology_one_coindQuot_coindQuot`), inflation
  `H²(Q, C₂ᴺ) → H²(G, C₂)` is injective (`eq_zero_of_inflation_two_eq_zero`), and `ψ_* w = 0`.
* The double connecting map `C₂ᴺ → H²(N, C)` has kernel the image of `C(G, C₁)ᴺ`, and takes `ψ b` to
  the image of `res a` under `μ(b, -)`, a generator of the line `H²(N, C)` for `b ≠ 0`. So `C₂ᴺ` is
  the direct sum of the image of the Banach space `C(G, C₁)ᴺ` and of the line `ψ(B₀)`. By the open
  mapping theorem `ψ` has a continuous equivariant retraction (`exists_retraction`), so `ψ_*` is
  injective and `w = 0`.
-/

namespace SectionConjecture.Foundations.CornerShift

open CategoryTheory TauCeti ContinuousCohomology ContinuousCoinduction
open TauCeti.ContinuousCohomology (coeffMap degreeZeroClass)

section Pairing

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X Y Z : TopRep.{0} k G}

/-- Pairing with an invariant vector on the right, `x ↦ P x u`. -/
noncomputable def evalRight (P : TopPairing X Y Z) (u : Y.V) (hu : ∀ g : G, Y.ρ g u = u) : X ⟶ Z :=
  TopRep.ofHom
    { toContinuousLinearMap := ⟨P.bil.flip u, P.cont.comp (continuous_id.prodMk continuous_const)⟩
      isIntertwining' g := by
        refine ContinuousLinearMap.ext fun x ↦ ?_
        change P.bil (X.ρ g x) u = Z.ρ g (P.bil x u)
        rw [← P.equivariant, hu] }

/-- Pairing with a vector `b` on the left, `y ↦ P b y`, for `b` invariant under `N`. -/
noncomputable def evalLeft {N : Type} [Group N] [TopologicalSpace N] (j : N →ₜ* G)
    (P : TopPairing X Y Z) (b : X.V) (hb : ∀ n : N, X.ρ (j n) b = b) :
    TopRep.res (j : N →* G) Y ⟶ TopRep.res (j : N →* G) Z :=
  TopRep.ofHom
    { toContinuousLinearMap := ⟨P.bil b, P.cont.comp (continuous_const.prodMk continuous_id)⟩
      isIntertwining' n := by
        refine ContinuousLinearMap.ext fun y ↦ ?_
        change P.bil b (Y.ρ (j n) y) = Z.ρ (j n) (P.bil b y)
        rw [← P.equivariant, hb] }

private theorem resolutionCup_const (P : TopPairing X Y Z) (u : Y.V)
    (hu : ∀ g : G, Y.ρ g u = u) : ∀ (m : ℕ) (hk : m = 0 + m)
    (a : (TopRep.resolutionX X (m + 1)).V),
    P.resolutionCup m 0 m hk (a, (TopRep.d Y 0).hom u) =
      (resolutionMap (ContinuousMonoidHom.id G) (evalRight P u hu) (m + 1)).hom a
  | 0, _, a => ContinuousMap.ext fun g ↦ by
      rw [P.resolutionCup_zero_apply, P.pointwise_zero_apply]
      rfl
  | m + 1, hk, a => ContinuousMap.ext fun g ↦ by
      rw [P.resolutionCup_succ_apply]
      exact resolutionCup_const P u hu m _ (a g)

/-- **The cup product with the class of an invariant vector** is the map induced by pairing with
that vector. -/
theorem cup_degreeZeroClass (P : TopPairing X Y Z) (m : ℕ) (w : continuousCohomology m X)
    (u : Y.V) (hu : ∀ g : G, Y.ρ g u = u) :
    P.cup m 0 w (degreeZeroClass Y u hu) = coeffMap (evalRight P u hu) m w := by
  obtain ⟨w, rfl⟩ := (TopRep.homogeneousCochains X).homologyπ_surjective m w
  refine Eq.trans ?_ (coeffMap_π (evalRight P u hu) m w).symm
  rw [← TauCeti.ContinuousCohomology.π_degreeZeroCocycle, TopPairing.cup_π]
  congr 1
  apply (TopRep.homogeneousCochains Z).iCycles_injective m
  refine (P.iCycles_cupCocycles m 0 w _).trans ?_
  rw [iCycles_cocyclesMap_id]
  apply Subtype.ext
  refine (P.coe_cupCochain m 0 _ _).trans ?_
  rw [TauCeti.ContinuousCohomology.coe_iCycles_degreeZeroCocycle, P.resolutionCupPairing_apply]
  exact resolutionCup_const P u hu m _ _

/-- The class of an invariant vector is linear in the vector. -/
theorem degreeZeroClass_sub_smul (u v : X.V) (hu : ∀ g : G, X.ρ g u = u)
    (hv : ∀ g : G, X.ρ g v = v) (r : k) (h : ∀ g : G, X.ρ g (u - r • v) = u - r • v) :
    degreeZeroClass X (u - r • v) h = degreeZeroClass X u hu - r • degreeZeroClass X v hv := by
  rw [degreeZeroClass, degreeZeroClass, degreeZeroClass, ← _root_.map_smul, ← map_sub]
  rfl

/-- An invariant vector is determined by its class. -/
theorem degreeZeroClass_injective {u v : X.V} {hu : ∀ g : G, X.ρ g u = u}
    {hv : ∀ g : G, X.ρ g v = v} (h : degreeZeroClass X u hu = degreeZeroClass X v hv) : u = v := by
  have hu' := TauCeti.ContinuousCohomology.coe_zeroIso_hom_degreeZeroClass (X := X) u hu
  have hv' := TauCeti.ContinuousCohomology.coe_zeroIso_hom_degreeZeroClass (X := X) v hv
  rw [h] at hu'
  exact hu'.symm.trans hv'

/-- A class of degree zero in the image of `Y` is the image of an invariant vector. -/
theorem exists_eq_of_degreeZeroClass_eq_coeffMap (κ : Y ⟶ Z) {v : Z.V}
    {hv : ∀ g : G, Z.ρ g v = v} {y : continuousCohomology 0 Y}
    (h : coeffMap κ 0 y = degreeZeroClass Z v hv) :
    ∃ u : Y.V, (∀ g : G, Y.ρ g u = u) ∧ κ.hom u = v := by
  obtain ⟨u, hu, rfl⟩ := TauCeti.ContinuousCohomology.exists_degreeZeroClass_eq y
  refine ⟨u, hu, ?_⟩
  exact degreeZeroClass_injective
    ((TauCeti.ContinuousCohomology.map_degreeZeroClass (X := Y) (ContinuousMonoidHom.id G) κ u
      hu).symm.trans h)

end Pairing

section Restricted

/-- A class of degree one related to the image of a class of `Y` vanishes. -/
theorem eq_zero_of_isConnecting_coeffMap {k : Type} [CommRing k] [TopologicalSpace k]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X Y Z : TopRep.{0} k G}
    {ι : X ⟶ Y} {κ : Y ⟶ Z} (hι : Topology.IsEmbedding ι.hom) (hex : Function.Exact ι.hom κ.hom)
    {y : continuousCohomology 0 Y} {z : continuousCohomology 1 X}
    (h : IsConnecting ι κ (coeffMap κ 0 y) z) : z = 0 := by
  have h' := h.sub_smul (isConnecting_coeffMap (ι := ι) y) 1
  rw [one_smul, one_smul, sub_self, sub_zero] at h'
  exact h'.right_eq_zero_zero hι hex

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] (j : N →ₜ* G)

/-- The restriction to `N` of the unit `X → C(G, X)`. -/
abbrev resι (X : TopRep.{0} k G) :
    TopRep.res (j : N →* G) X ⟶ TopRep.res (j : N →* G) X.coind₁ :=
  (TopRep.resFunctor (j : N →* G)).map (coindι X)

/-- The restriction to `N` of the projection `C(G, X) → C(G, X) ⧸ X`. -/
abbrev resκ (X : TopRep.{0} k G) :
    TopRep.res (j : N →* G) X.coind₁ ⟶ TopRep.res (j : N →* G) (coindQuot X) :=
  (TopRep.resFunctor (j : N →* G)).map (coindπ X)

omit [IsTopologicalGroup N] in
/-- The restriction to `N` of `X → C(G, X)` is a topological embedding. -/
theorem isEmbedding_resι (X : TopRep.{0} k G) : Topology.IsEmbedding (resι j X).hom :=
  isEmbedding_coindι X

omit [IsTopologicalGroup N] in
/-- The restriction to `N` of `X → C(G, X) → C(G, X) ⧸ X` is exact. -/
theorem exact_resι (X : TopRep.{0} k G) : Function.Exact (resι j X).hom (resκ j X).hom :=
  exact_coindι X

omit [IsTopologicalGroup N] in
/-- The composite `X → C(G, X) → C(G, X) ⧸ X` vanishes over `N`. -/
theorem resι_comp_resκ (X : TopRep.{0} k G) : resι j X ≫ resκ j X = 0 := by
  ext v
  exact (exact_coindι X).apply_apply_eq_zero v

omit [IsTopologicalGroup N] in
/-- The twisted section of `C(G, X) → C(G, X) ⧸ X` is equivariant. -/
theorem coindTwistedSection_smul [LocallyCompactSpace G] (X : TopRep.{0} k G)
    (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2) (g h : G) (z : (coindQuot X).V) :
    X.coind₁.ρ g (coindTwistedSection X hX (h, z)) =
      coindTwistedSection X hX (g * h, (coindQuot X).ρ g z) := by
  change X.coind₁.ρ g (X.coind₁.ρ h (coindSection X ((coindQuot X).ρ h⁻¹ z))) =
    X.coind₁.ρ (g * h) (coindSection X ((coindQuot X).ρ (g * h)⁻¹ ((coindQuot X).ρ g z)))
  rw [← mul_apply_eq_comp ((coindQuot X).ρ (g * h)⁻¹), ← map_mul,
    mul_inv_rev, inv_mul_cancel_right, map_mul, mul_apply_eq_comp]

/-- The projection `C(G, X) → C(G, X) ⧸ X` is onto on homogeneous cochains of `N`. -/
theorem cochainsMap_resκ_surjective [LocallyCompactSpace G] [LocallyCompactSpace N]
    (X : TopRep.{0} k G)
    (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2) (n : ℕ) :
    Function.Surjective ((cochainsMap (X := TopRep.res (j : N →* G) X.coind₁)
      (ContinuousMonoidHom.id N) (resκ j X)).f n).hom := by
  refine TauCeti.ContinuousCohomology.cochainsMap_id_f_surjective_of_section (resκ j X)
    ((coindTwistedSection X hX).comp ⟨fun p : N × (coindQuot X).V ↦ (j p.1, p.2),
      (j.continuous.comp continuous_fst).prodMk continuous_snd⟩) (fun h z ↦ ?_)
    (fun g h z ↦ ?_) n
  · change (coindπ X).hom (X.coind₁.ρ (j h) (coindSection X ((coindQuot X).ρ (j h)⁻¹ z))) = z
    rw [TopRep.hom_comm_apply, coindπ_coindSection, ← mul_apply_eq_comp,
      ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  · refine (coindTwistedSection_smul X hX (j g) (j h) z).trans ?_
    rw [← map_mul j]
    rfl

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [CompactSpace N]
  (hj : Function.Injective j)
include hj

/-- `H¹(N, X₂) = 0` for `X₁ = C(G, X) ⧸ X`, `X₂ = C(G, X₁) ⧸ X₁`, when `H³(N, X) = 0`. -/
theorem subsingleton_continuousCohomology_one_coindQuot_coindQuot (X : TopRep.{0} k G)
    (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2)
    (h : Subsingleton (continuousCohomology 3 (TopRep.res (j : N →* G) X))) :
    Subsingleton (continuousCohomology 1 (TopRep.res (j : N →* G) (coindQuot (coindQuot X)))) := by
  have hX₁ := continuous_coindQuot_action X hX
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨z, hz⟩ := exists_isConnecting_right (ι := resι j (coindQuot X))
    (κ := resκ j (coindQuot X)) (isEmbedding_resι j _) (exact_resι j _)
    (cochainsMap_resκ_surjective j _ hX₁ 1) x
  obtain ⟨y, hy⟩ := exists_isConnecting_right (ι := resι j X) (κ := resκ j X)
    (isEmbedding_resι j _) (exact_resι j _) (cochainsMap_resκ_surjective j _ hX 2) z
  rw [Subsingleton.elim y 0] at hy
  rw [hy.left_eq_zero (resι_comp_resκ j X)
    (Standard.subsingleton_continuousCohomology_res_coind₁ j hj X hX 1)] at hz
  exact hz.left_eq_zero (resι_comp_resκ j _)
    (Standard.subsingleton_continuousCohomology_res_coind₁ j hj _ hX₁ 0)

omit hj [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [CompactSpace N] in
/-- The double connecting image of the image in `X₂` of an `N`-invariant vector of `C(G, X₁)`
vanishes. -/
theorem eq_zero_of_isConnecting_isConnecting [LocallyCompactSpace G] [LocallyCompactSpace N]
    (X : TopRep.{0} k G)
    (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2) {v : (coindQuot (coindQuot X)).V}
    (hv : ∀ n : N, (coindQuot (coindQuot X)).ρ (j n) v = v)
    {z₁ : continuousCohomology 1 (TopRep.res (j : N →* G) (coindQuot X))}
    {z : continuousCohomology 2 (TopRep.res (j : N →* G) X)}
    (h₁ : IsConnecting (resι j (coindQuot X)) (resκ j (coindQuot X))
      (degreeZeroClass (TopRep.res (j : N →* G) (coindQuot (coindQuot X))) v hv) z₁)
    (h : IsConnecting (resι j X) (resκ j X) z₁ z) (u : (coindQuot X).coind₁.V)
    (hu : ∀ n : N, (coindQuot X).coind₁.ρ (j n) u = u) (huv : (coindπ (coindQuot X)).hom u = v) :
    z = 0 := by
  subst huv
  have e : coeffMap (resκ j (coindQuot X)) 0
      (degreeZeroClass (TopRep.res (j : N →* G) (coindQuot X).coind₁) u hu) =
        degreeZeroClass (TopRep.res (j : N →* G) (coindQuot (coindQuot X)))
          ((coindπ (coindQuot X)).hom u) hv :=
    TauCeti.ContinuousCohomology.map_degreeZeroClass
      (X := TopRep.res (j : N →* G) (coindQuot X).coind₁) (ContinuousMonoidHom.id N)
      (resκ j (coindQuot X)) u hu
  rw [← e] at h₁
  have h₀ := eq_zero_of_isConnecting_coeffMap (isEmbedding_resι j _) (exact_resι j _) h₁
  subst h₀
  exact h.right_eq_zero (isEmbedding_resι j X) (exact_resι j X)
    (cochainsMap_resκ_surjective j X hX 0)

/-- If the double connecting image of `v - c • v₀ ∈ X₂ᴺ` vanishes, this vector comes from an
`N`-invariant vector of `C(G, X₁)`. -/
theorem exists_eq_of_isConnecting_isConnecting (X : TopRep.{0} k G)
    (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2) {v v₀ : (coindQuot (coindQuot X)).V}
    (hv : ∀ n : N, (coindQuot (coindQuot X)).ρ (j n) v = v)
    (hv₀ : ∀ n : N, (coindQuot (coindQuot X)).ρ (j n) v₀ = v₀)
    {z₁ t₁ : continuousCohomology 1 (TopRep.res (j : N →* G) (coindQuot X))}
    {z t : continuousCohomology 2 (TopRep.res (j : N →* G) X)}
    (hz₁ : IsConnecting (resι j (coindQuot X)) (resκ j (coindQuot X))
      (degreeZeroClass (TopRep.res (j : N →* G) (coindQuot (coindQuot X))) v hv) z₁)
    (hz : IsConnecting (resι j X) (resκ j X) z₁ z)
    (ht₁ : IsConnecting (resι j (coindQuot X)) (resκ j (coindQuot X))
      (degreeZeroClass (TopRep.res (j : N →* G) (coindQuot (coindQuot X))) v₀ hv₀) t₁)
    (ht : IsConnecting (resι j X) (resκ j X) t₁ t) (c : k) (hc : z = c • t) :
    ∃ u : (coindQuot X).coind₁.V, (∀ n : N, (coindQuot X).coind₁.ρ (j n) u = u) ∧
      (coindπ (coindQuot X)).hom u = v - c • v₀ := by
  have h := hz.sub_smul ht c
  rw [hc, sub_self] at h
  have h₁ := hz₁.sub_smul ht₁ c
  have hinv (n : N) : (TopRep.res (j : N →* G) (coindQuot (coindQuot X))).ρ n (v - c • v₀) =
      v - c • v₀ := by
    rw [map_sub, _root_.map_smul]
    exact congrArg₂ (fun a b ↦ a - c • b) (hv n) (hv₀ n)
  rw [h.left_eq_zero (resι_comp_resκ j X)
    (Standard.subsingleton_continuousCohomology_res_coind₁ j hj X hX 0),
    ← degreeZeroClass_sub_smul (X := TopRep.res (j : N →* G) (coindQuot (coindQuot X)))
      v v₀ hv hv₀ c hinv] at h₁
  obtain ⟨y, hy⟩ := h₁.exists_coeffMap_eq (resι_comp_resκ j _)
  exact exists_eq_of_degreeZeroClass_eq_coeffMap (resκ j (coindQuot X)) hy

end Restricted

section Retraction

/-- Let `T : U → V` be a continuous linear map of Banach spaces and `v₀ ∈ V` a vector outside its
image, such that the image and `v₀` span `V`. Then some continuous linear form on `V` vanishes on
the image and is `1` at `v₀`. -/
theorem exists_continuousLinearMap_eq_one {K U V : Type*} [NontriviallyNormedField K]
    [CompleteSpace K] [NormedAddCommGroup U] [NormedSpace K U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace K V] [CompleteSpace V] (T : U →L[K] V) (v₀ : V)
    (hsp : ∀ v, ∃ (c : K) (u : U), v = T u + c • v₀) (hne : ∀ u, T u ≠ v₀) :
    ∃ r : V →L[K] K, (∀ u, r (T u) = 0) ∧ r v₀ = 1 := by
  have huniq (u u' : U) (c c' : K) (h : T u + c • v₀ = T u' + c' • v₀) : c = c' := by
    by_contra hcc
    have hcc' : c - c' ≠ 0 := sub_ne_zero.2 hcc
    refine hne ((c - c')⁻¹ • (u' - u)) ?_
    rw [_root_.map_smul, map_sub, inv_smul_eq_iff₀ hcc', sub_smul, sub_eq_sub_iff_add_eq_add,
      ← h, add_comm]
  choose c u hcu using hsp
  let S : (U × K) →L[K] V := T.coprod (ContinuousLinearMap.toSpanSingleton K v₀)
  have hS (x : U × K) : S x = T x.1 + x.2 • v₀ := by
    simp [S, ContinuousLinearMap.toSpanSingleton_apply]
  have hc (x : U × K) : c (S x) = x.2 := huniq (u (S x)) x.1 _ _ (by rw [← hcu, hS])
  have hsurj : Function.Surjective S := fun v ↦ ⟨(u v, c v), by rw [hS, ← hcu]⟩
  let r : V →ₗ[K] K :=
    { toFun := c
      map_add' := fun v v' ↦ by
        obtain ⟨x, rfl⟩ := hsurj v
        obtain ⟨x', rfl⟩ := hsurj v'
        rw [← _root_.map_add, hc, hc, hc, Prod.snd_add]
      map_smul' := fun a v ↦ by
        obtain ⟨x, rfl⟩ := hsurj v
        rw [← _root_.map_smul, hc, hc, Prod.smul_snd, RingHom.id_apply] }
  have hr : Continuous r := by
    refine ((ContinuousLinearMap.isOpenMap S hsurj).isQuotientMap S.continuous
      hsurj).continuous_iff.2 ?_
    have : (r : V → K) ∘ S = Prod.snd := funext hc
    rw [this]
    exact continuous_snd
  refine ⟨⟨r, hr⟩, fun x ↦ ?_, ?_⟩
  · have := hc (x, 0)
    rwa [hS, zero_smul, add_zero] at this
  · have := hc (0, 1)
    rwa [hS, one_smul, _root_.map_zero, zero_add] at this

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  (f : G →ₜ* Q) (hf : Function.Surjective f) {p : ℕ} [Fact p.Prime]

omit [T2Space G] [IsTopologicalGroup Q] in
/-- Let `E` be a `ℚ_p`-Banach representation of `G`, `E₁ = C(G, E) ⧸ E`, `B₀` a line with an
action of `Q` and `ψ : B₀ → E₁ᴺ` an equivariant map such that `E₁ᴺ` is spanned by the image of
`C(G, E)ᴺ` and `ψ b₀`, and `ψ b₀` is not in that image. Then `ψ` has a continuous equivariant
retraction. -/
theorem exists_retraction {E : Type} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]
    [CompleteSpace E] (ρE : ContRepresentation ℚ_[p] G E) (B₀ : TopRep.{0} ℚ_[p] Q)
    (ψ : B₀ ⟶ invQ f hf (coindQuot (TopRep.of ρE))) (b₀ : B₀.V) (hb₀ : ∀ b, ∃ c : ℚ_[p], c • b₀ = b)
    (hsp : ∀ v : (invQ f hf (coindQuot (TopRep.of ρE))).V, ∃ (c : ℚ_[p])
      (u : (invQ f hf (TopRep.of ρE).coind₁).V),
      (v : (coindQuot (TopRep.of ρE)).V) = (coindπ (TopRep.of ρE)).hom u + c • (ψ.hom b₀).1)
    (hne : ∀ u : (invQ f hf (TopRep.of ρE).coind₁).V,
      (coindπ (TopRep.of ρE)).hom u ≠ (ψ.hom b₀).1) :
    ∃ r : invQ f hf (coindQuot (TopRep.of ρE)) ⟶ B₀, ψ ≫ r = 𝟙 B₀ := by
  have : IsClosed (LinearMap.range (ρE.coind₁ι.toContinuousLinearMap : E →ₗ[ℚ_[p]] C(G, E)) :
      Set C(G, E)) := isClosed_range_coind₁ι ρE
  have hclosed (X : TopRep.{0} ℚ_[p] G) [T2Space X.V] :
      IsClosed ((X.ρ.restrict (f : G →* Q).ker.subtype).invariants : Set X.V) := by
    have : ((X.ρ.restrict (f : G →* Q).ker.subtype).invariants : Set X.V) =
        ⋂ s : (f : G →* Q).ker, {v | X.ρ s v = v} := by
      ext v
      simp only [SetLike.mem_coe, ContRepresentation.mem_invariants, Set.mem_iInter]
      rfl
    rw [this]
    exact isClosed_iInter fun s ↦ isClosed_eq (X.ρ s).continuous continuous_id
  let V₁ : Submodule ℚ_[p] (C(G, E) ⧸
      LinearMap.range (ρE.coind₁ι.toContinuousLinearMap : E →ₗ[ℚ_[p]] C(G, E))) :=
    ((coindQuot (TopRep.of ρE)).ρ.restrict (f : G →* Q).ker.subtype).invariants
  let U₁ : Submodule ℚ_[p] C(G, E) :=
    ((TopRep.of ρE).coind₁.ρ.restrict (f : G →* Q).ker.subtype).invariants
  have hV : CompleteSpace V₁ := by
    have : T2Space (coindQuot (TopRep.of ρE)).V := inferInstanceAs (T2Space (C(G, E) ⧸
      LinearMap.range (ρE.coind₁ι.toContinuousLinearMap : E →ₗ[ℚ_[p]] C(G, E))))
    exact (hclosed (coindQuot (TopRep.of ρE))).completeSpace_coe
  have hU : CompleteSpace U₁ := by
    have : T2Space (TopRep.of ρE).coind₁.V := inferInstanceAs (T2Space C(G, E))
    exact (hclosed (TopRep.of ρE).coind₁).completeSpace_coe
  have hmem (u : U₁) : (coindπ (TopRep.of ρE)).hom (u : C(G, E)) ∈ V₁ := fun s ↦ by
    change (coindQuot (TopRep.of ρE)).ρ s _ = _
    rw [← TopRep.hom_comm_apply]
    exact congrArg _ (u.2 s)
  let T : U₁ →L[ℚ_[p]] V₁ :=
    ((coindπ (TopRep.of ρE)).hom.toContinuousLinearMap.comp U₁.subtypeL).codRestrict V₁ hmem
  let v₀ : V₁ := ψ.hom b₀
  have hsp' (v : V₁) : ∃ (c : ℚ_[p]) (u : U₁), v = T u + c • v₀ := by
    obtain ⟨c, u, h⟩ := hsp v
    exact ⟨c, u, Subtype.ext h⟩
  have hne' (u : U₁) : T u ≠ v₀ := fun h ↦ hne u (congrArg Subtype.val h)
  obtain ⟨r, hrT, hr₀⟩ := exists_continuousLinearMap_eq_one (K := ℚ_[p]) (U := U₁) (V := V₁)
    T v₀ hsp' hne'
  have hrψ (b : B₀.V) : r (ψ.hom b) • b₀ = b := by
    obtain ⟨c, rfl⟩ := hb₀ b
    have : r (ψ.hom (c • b₀)) = c * r (ψ.hom b₀) := by
      rw [_root_.map_smul ψ.hom]
      exact _root_.map_smul r c _
    rw [this, hr₀, mul_one]
  let R : (invQ f hf (coindQuot (TopRep.of ρE))).V →L[ℚ_[p]] B₀.V := r.smulRight b₀
  have hRT (u : U₁) : R (T u) = 0 := by
    change r (T u) • b₀ = 0
    rw [hrT, zero_smul]
  have hRψ (b : B₀.V) : R (ψ.hom b) = b := hrψ b
  refine ⟨TopRep.ofHom ⟨R, fun q ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩, by
    ext b
    exact hRψ b⟩
  change R ((invQ f hf (coindQuot (TopRep.of ρE))).ρ q v) = B₀.ρ q (R v)
  obtain ⟨g, rfl⟩ := hf q
  obtain ⟨c, u, h⟩ := hsp v
  have hv : v = T u + ψ.hom (c • b₀) := by
    rw [_root_.map_smul]
    exact Subtype.ext h
  have hTu : (invQ f hf (coindQuot (TopRep.of ρE))).ρ (f g) (T u) =
      T ((invQ f hf (TopRep.of ρE).coind₁).ρ (f g) u) := by
    apply Subtype.ext
    refine (invRep_apply f hf (coindQuot (TopRep.of ρE)) g (T u)).trans ?_
    refine (TopRep.hom_comm_apply (coindπ (TopRep.of ρE)) g (u : C(G, E))).symm.trans ?_
    exact congrArg _ (invRep_apply f hf (TopRep.of ρE).coind₁ g u).symm
  rw [hv, _root_.map_add, _root_.map_add, _root_.map_add, hTu, hRT, hRT, zero_add, zero_add, hRψ,
    ← TopRep.hom_comm_apply, hRψ]

end Retraction

section Corner

/-- The isomorphism `X ≅ Y` given by a bijective morphism of finite dimensional Hausdorff
representations over `ℚ_p`: its inverse is continuous. -/
theorem exists_inverse_of_bijective {N : Type} [Group N] {p : ℕ} [Fact p.Prime]
    {X Y : TopRep.{0} ℚ_[p] N} [FiniteDimensional ℚ_[p] X.V] [T2Space X.V]
    [FiniteDimensional ℚ_[p] Y.V] [T2Space Y.V] (g : X ⟶ Y) (hg : Function.Bijective g.hom) :
    ∃ h : Y ⟶ X, g ≫ h = 𝟙 X ∧ h ≫ g = 𝟙 Y := by
  let e : X.V ≃L[ℚ_[p]] Y.V :=
    (LinearEquiv.ofBijective g.hom.toContinuousLinearMap.toLinearMap hg).toContinuousLinearEquiv
  have he (x : X.V) : e x = g.hom x := rfl
  refine ⟨TopRep.ofHom ⟨(e.symm : Y.V →L[ℚ_[p]] X.V), fun n ↦ ContinuousLinearMap.ext fun y ↦ ?_⟩,
    ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    change e.symm (Y.ρ n (e x)) = X.ρ n (e.symm (e x))
    rw [he, ← TopRep.hom_comm_apply, ← he, e.symm_apply_apply, ← he, e.symm_apply_apply]
  · ext x
    exact e.symm_apply_apply x
  · ext y
    exact e.apply_symm_apply y

variable {G Q N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [T2Space Q] [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [CompactSpace N]
  (f : G →ₜ* Q) (hf : Function.Surjective f) (j : N →ₜ* G) (hj : Function.Injective j)
  (hjf : (j : N →* G).range = (f : G →* Q).ker)
  (p : ℕ) [Fact p.Prime]
include hf hj hjf

omit [IsTopologicalGroup Q] [T2Space Q] in
/-- Let `E` be a `ℚ_p`-Banach representation of `G`, `E₂ = (E₁)₁` with `E₁ = C(G, E) ⧸ E`, `B₀` a
line with an action of `Q` and `ψ : B₀ → E₂ᴺ` equivariant. If the double connecting map
`E₂ᴺ → H²(N, E)` takes `ψ b₀` to a generator `t` of a line `H²(N, E)`, then `ψ` has a continuous
equivariant retraction. -/
theorem exists_retraction_of_isConnecting {E : Type} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]
    [CompleteSpace E] (ρE : ContRepresentation ℚ_[p] G E)
    (hE : Continuous fun x : G × E ↦ ρE x.1 x.2) (B₀ : TopRep.{0} ℚ_[p] Q)
    (ψ : B₀ ⟶ invQ f hf (coindQuot (coindQuot (TopRep.of ρE)))) (b₀ : B₀.V)
    (hspan : ∀ b, ∃ c : ℚ_[p], c • b₀ = b)
    (hv₀ : ∀ n : N, (coindQuot (coindQuot (TopRep.of ρE))).ρ (j n) (ψ.hom b₀).1 = (ψ.hom b₀).1)
    {t₁ : continuousCohomology 1 (TopRep.res (j : N →* G) (coindQuot (TopRep.of ρE)))}
    {t : continuousCohomology 2 (TopRep.res (j : N →* G) (TopRep.of ρE))}
    (ht₁ : IsConnecting (resι j (coindQuot (TopRep.of ρE))) (resκ j (coindQuot (TopRep.of ρE)))
      (degreeZeroClass (TopRep.res (j : N →* G) (coindQuot (coindQuot (TopRep.of ρE))))
        (ψ.hom b₀).1 hv₀) t₁)
    (ht : IsConnecting (resι j (TopRep.of ρE)) (resκ j (TopRep.of ρE)) t₁ t) (ht0 : t ≠ 0)
    (hline : ∀ z : continuousCohomology 2 (TopRep.res (j : N →* G) (TopRep.of ρE)),
      ∃ c : ℚ_[p], z = c • t) :
    ∃ r : invQ f hf (coindQuot (coindQuot (TopRep.of ρE))) ⟶ B₀, ψ ≫ r = 𝟙 B₀ := by
  have hker (n : N) : f (j n) = 1 := by
    have : j n ∈ (f : G →* Q).ker := hjf ▸ ⟨n, rfl⟩
    exact this
  have hmem (s : (f : G →* Q).ker) : ∃ n, j n = s := by
    exact MonoidHom.mem_range.1 (hjf.symm.le s.2)
  have hinvN (v : (invQ f hf (coindQuot (coindQuot (TopRep.of ρE)))).V) (n : N) :
      (coindQuot (coindQuot (TopRep.of ρE))).ρ (j n) v = v := v.2 ⟨j n, hker n⟩
  have hC₁ := continuous_coindQuot_action (TopRep.of ρE) hE
  have hsp (v : (invQ f hf (coindQuot (coindQuot (TopRep.of ρE)))).V) : ∃ (c : ℚ_[p])
      (u : (invQ f hf (coindQuot (TopRep.of ρE)).coind₁).V),
      (v : (coindQuot (coindQuot (TopRep.of ρE))).V) =
        (coindπ (coindQuot (TopRep.of ρE))).hom u + c • (ψ.hom b₀).1 := by
    obtain ⟨z₁, hz₁⟩ := exists_isConnecting_right (ι := resι j (coindQuot (TopRep.of ρE)))
      (κ := resκ j (coindQuot (TopRep.of ρE))) (isEmbedding_resι j _) (exact_resι j _)
      (cochainsMap_resκ_surjective j _ hC₁ 0)
      (degreeZeroClass (TopRep.res (j : N →* G) (coindQuot (coindQuot (TopRep.of ρE)))) v.1
        (hinvN v))
    obtain ⟨z, hz⟩ := exists_isConnecting_right (ι := resι j (TopRep.of ρE))
      (κ := resκ j (TopRep.of ρE)) (isEmbedding_resι j _) (exact_resι j _)
      (cochainsMap_resκ_surjective j _ hE 1) z₁
    obtain ⟨c, hc⟩ := hline z
    obtain ⟨u, hu, huv⟩ := exists_eq_of_isConnecting_isConnecting j hj (TopRep.of ρE) hE (hinvN v)
      hv₀ hz₁ hz ht₁ ht c hc
    refine ⟨c, ⟨u, fun s ↦ ?_⟩, sub_eq_iff_eq_add.1 huv.symm⟩
    obtain ⟨n, hn⟩ := hmem s
    change (coindQuot (TopRep.of ρE)).coind₁.ρ s u = u
    rw [← hn]
    exact hu n
  have hne (u : (invQ f hf (coindQuot (TopRep.of ρE)).coind₁).V) :
      (coindπ (coindQuot (TopRep.of ρE))).hom u ≠ (ψ.hom b₀).1 := fun hu ↦
    ht0 (eq_zero_of_isConnecting_isConnecting j (TopRep.of ρE) hE hv₀ ht₁ ht u.1
      (fun n ↦ u.2 ⟨j n, hker n⟩) hu)
  have : IsClosed (LinearMap.range (ρE.coind₁ι.toContinuousLinearMap : E →ₗ[ℚ_[p]] C(G, E)) :
    Set C(G, E)) := isClosed_range_coind₁ι ρE
  exact exists_retraction (E := C(G, E) ⧸
    LinearMap.range (ρE.coind₁ι.toContinuousLinearMap : E →ₗ[ℚ_[p]] C(G, E))) f hf
    (coindQuot (TopRep.of ρE)).ρ B₀ ψ b₀ hspan hsp hne

/-- `cup_inflation_ne_zero_of_finiteDimensional` when the coefficients of the product are a
finite dimensional normed space `E` with ultrametric norm. -/
theorem cup_inflation_ne_zero_of_banach (hcdN : CohomologicalDimensionLE.{0} p N 2)
    {E : Type} [NormedAddCommGroup E] [IsUltrametricDist E] [NormedSpace ℚ_[p] E]
    [CompleteSpace E] [FiniteDimensional ℚ_[p] E]
    {A B : TopRep.{0} ℚ_[p] G} [FiniteDimensional ℚ_[p] A.V] [T2Space A.V]
    (ρE : ContRepresentation ℚ_[p] G E)
    (hA : Continuous fun x : G × A.V ↦ A.ρ x.1 x.2) (hE : Continuous fun x : G × E ↦ ρE x.1 x.2)
    (B₀ : TopRep.{0} ℚ_[p] Q) (hB₀ : Module.finrank ℚ_[p] B₀.V = 1)
    (φ : TopRep.res (f : G →* Q) B₀ ⟶ B) (μ : TopPairing B A (TopRep.of ρE))
    (hμ : ∀ b : B₀.V, b ≠ 0 → Function.Bijective (μ.bil (φ.hom b)))
    (hNA : Module.finrank ℚ_[p] (continuousCohomology 2 (TopRep.res (j : N →* G) A)) = 1)
    (w : continuousCohomology 2 B₀) (hw : w ≠ 0) (a : continuousCohomology 2 A)
    (ha : ContinuousCohomology.map j (𝟙 (TopRep.res (j : N →* G) A)) 2 a ≠ 0) :
    μ.cup 2 2 (ContinuousCohomology.map f φ 2 w) a ≠ 0 := by
  intro h0
  have hker (n : N) : f (j n) = 1 := by
    have : j n ∈ (f : G →* Q).ker := hjf ▸ ⟨n, rfl⟩
    exact this
  have acycG (X : TopRep.{0} ℚ_[p] G) (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2) (n : ℕ) :
      Subsingleton (continuousCohomology (n + 1) X.coind₁) :=
    Standard.subsingleton_continuousCohomology_res_coind₁ (ContinuousMonoidHom.id G)
      Function.injective_id X hX n
  let C : TopRep.{0} ℚ_[p] G := TopRep.of ρE
  have hA₁ := continuous_coindQuot_action A hA
  have hC₁ := continuous_coindQuot_action C hE
  have hC₂ := continuous_coindQuot_action (coindQuot C) hC₁
  let μ₁ : TopPairing B (coindQuot A) (coindQuot C) := quotPairing μ
  let μ₂ : TopPairing B (coindQuot (coindQuot A)) (coindQuot (coindQuot C)) := quotPairing μ₁
  -- `a` is the double connecting image of the invariant vector `a₂`
  obtain ⟨a₁, ha₁⟩ := exists_isConnecting_left (ι := coindι A) (κ := coindπ A)
    (coindι_comp_coindπ A) (acycG A hA 1) a
  obtain ⟨y, hy⟩ := exists_isConnecting_left (ι := coindι (coindQuot A))
    (κ := coindπ (coindQuot A)) (coindι_comp_coindπ _) (acycG _ hA₁ 0) a₁
  obtain ⟨a₂, ha₂, rfl⟩ := TauCeti.ContinuousCohomology.exists_degreeZeroClass_eq y
  -- so `infl(w) ⌣ a₂ = 0`
  have h₁ := ha₁.cup (ι₁ := coindι C) (κ₁ := coindπ C) μ (coindPairing μ) μ₁ (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) 2 (ContinuousCohomology.map f φ 2 w)
  rw [h0, smul_zero] at h₁
  have h₂ := hy.cup (ι₁ := coindι (coindQuot C)) (κ₁ := coindπ (coindQuot C)) μ₁ (coindPairing μ₁)
    μ₂ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) 2 (ContinuousCohomology.map f φ 2 w)
  rw [h₁.left_eq_zero (coindι_comp_coindπ C) (acycG C hE 2), smul_zero] at h₂
  have h₃ := h₂.left_eq_zero (coindι_comp_coindπ _) (acycG _ hC₁ 1)
  rw [cup_degreeZeroClass] at h₃
  -- `infl(w) ⌣ a₂` is inflated from `ψ_* w`
  let m₂ : (invQ f hf (coindQuot (coindQuot A))).V := ⟨a₂, fun s ↦ ha₂ s⟩
  have hm₂ (q : Q) : (invQ f hf (coindQuot (coindQuot A))).ρ q m₂ = m₂ := by
    obtain ⟨g, rfl⟩ := hf q
    exact Subtype.ext ((invRep_apply f hf _ g m₂).trans (ha₂ g))
  let ψ : B₀ ⟶ invQ f hf (coindQuot (coindQuot C)) :=
    evalRight (invPairing f hf B₀ φ μ₂) m₂ hm₂
  have hψ (b : B₀.V) : (ψ.hom b).1 = μ₂.bil (φ.hom b) a₂ := rfl
  have h₄ : ContinuousCohomology.map f (invQι f hf (coindQuot (coindQuot C))) 2
      (coeffMap ψ 2 w) = 0 := by
    have e := ConcreteCategory.congr_hom (TauCeti.ContinuousCohomology.map_comp_coeffMap f φ
      (invQι f hf (coindQuot (coindQuot C))) ψ (evalRight μ₂ a₂ ha₂) (by ext b; rfl) 2) w
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at e
    exact e.symm.trans h₃
  -- inflation is injective, as `H¹(N, C₂) ≅ H³(N, C) = 0`
  have hTN : T2Space N := T2Space.of_injective_continuous hj j.continuous
  have hDN : TotallyDisconnectedSpace N :=
    ⟨isTotallyDisconnected_of_image j.continuous.continuousOn hj
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  have hN3 : Subsingleton (continuousCohomology 3 (TopRep.res (j : N →* G) C)) :=
    Standard.subsingleton_continuousCohomology_of_banach (W := E) p hcdN
      (TopRep.res (j : N →* G) C).ρ
      (hE.comp ((j.continuous.comp continuous_fst).prodMk continuous_snd)) (by norm_num)
  have h₅ : coeffMap ψ 2 w = 0 := eq_zero_of_inflation_two_eq_zero f hf j hjf _ hC₂
    (subsingleton_continuousCohomology_one_coindQuot_coindQuot j hj C hE hN3) _ h₄
  -- the double connecting map takes `ψ b₀` to a generator `t` of `H²(N, C)`
  obtain ⟨b₀, hb₀, hspan⟩ := finrank_eq_one_iff'.1 hB₀
  have hφ (n : N) : B.ρ (j n) (φ.hom b₀) = φ.hom b₀ := by
    rw [← TopRep.hom_comm_apply φ (j n) b₀]
    change φ.hom (B₀.ρ (f (j n)) b₀) = φ.hom b₀
    rw [hker, map_one, one_apply_eq_self]
  let ev : TopRep.res (j : N →* G) A ⟶ TopRep.res (j : N →* G) C := evalLeft j μ (φ.hom b₀) hφ
  have ht := ha₁.map (ι' := resι j C) (κ' := resκ j C) j ev
    (evalLeft j (coindPairing μ) (φ.hom b₀) hφ) (evalLeft j μ₁ (φ.hom b₀) hφ)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  have ht₁ := hy.map (ι' := resι j (coindQuot C)) (κ' := resκ j (coindQuot C)) j
    (evalLeft j μ₁ (φ.hom b₀) hφ) (evalLeft j (coindPairing μ₁) (φ.hom b₀) hφ)
    (evalLeft j μ₂ (φ.hom b₀) hφ) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [TauCeti.ContinuousCohomology.map_degreeZeroClass] at ht₁
  set t := ContinuousCohomology.map j ev 2 a with htdef
  have hinvN (v : (invQ f hf (coindQuot (coindQuot C))).V) (n : N) :
      (coindQuot (coindQuot C)).ρ (j n) v = v := v.2 ⟨j n, hker n⟩
  have htev : coeffMap ev 2 (ContinuousCohomology.map j (𝟙 (TopRep.res (j : N →* G) A)) 2 a) =
      t := by
    have e := ConcreteCategory.congr_hom (TauCeti.ContinuousCohomology.map_comp_coeffMap j
      (𝟙 (TopRep.res (j : N →* G) A)) ev (𝟙 A) ev (by ext b; rfl) 2) a
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      TauCeti.ContinuousCohomology.coeffMap_id, ConcreteCategory.id_apply] at e
    exact e
  have hFA : FiniteDimensional ℚ_[p] (TopRep.res (j : N →* G) A).V :=
    inferInstanceAs (FiniteDimensional ℚ_[p] A.V)
  have hTA : T2Space (TopRep.res (j : N →* G) A).V := inferInstanceAs (T2Space A.V)
  have hFC : FiniteDimensional ℚ_[p] (TopRep.res (j : N →* G) C).V :=
    inferInstanceAs (FiniteDimensional ℚ_[p] E)
  have hTC : T2Space (TopRep.res (j : N →* G) C).V := inferInstanceAs (T2Space E)
  obtain ⟨ev', hev, hev'⟩ := exists_inverse_of_bijective ev (hμ b₀ hb₀)
  have ht0 : t ≠ 0 := fun h ↦ ha (by
    have e := ConcreteCategory.congr_hom (TauCeti.ContinuousCohomology.coeffMap_comp ev ev' 2)
      (ContinuousCohomology.map j (𝟙 (TopRep.res (j : N →* G) A)) 2 a)
    rw [hev, TauCeti.ContinuousCohomology.coeffMap_id, ConcreteCategory.id_apply,
      ConcreteCategory.comp_apply, htev, h, _root_.map_zero] at e
    exact e)
  have hline (z : continuousCohomology 2 (TopRep.res (j : N →* G) C)) : ∃ c : ℚ_[p], z = c • t := by
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hNA ha (coeffMap ev' 2 z)
    refine ⟨c, ?_⟩
    have e := ConcreteCategory.congr_hom (TauCeti.ContinuousCohomology.coeffMap_comp ev' ev 2) z
    rw [hev', TauCeti.ContinuousCohomology.coeffMap_id, ConcreteCategory.id_apply,
      ConcreteCategory.comp_apply, ← hc, _root_.map_smul, htev] at e
    exact e
  -- so `ψ` has a retraction, and `w = 0`
  obtain ⟨r, hr⟩ := exists_retraction_of_isConnecting f hf j hj hjf p ρE hE B₀ ψ b₀ hspan
    (fun n ↦ hinvN (ψ.hom b₀) n) ht₁ ht ht0 hline
  have e := ConcreteCategory.congr_hom (TauCeti.ContinuousCohomology.coeffMap_comp ψ r 2) w
  rw [hr, TauCeti.ContinuousCohomology.coeffMap_id, ConcreteCategory.id_apply,
    ConcreteCategory.comp_apply, h₅, _root_.map_zero] at e
  exact hw e

/-- **The corner product of the Hochschild–Serre spectral sequence, rationally.** Let
`1 → N → G → Q → 1` be an extension of profinite groups, given by `f` and `j`, with `cd_p N ≤ 2`,
let `μ : B × A → C` be a pairing of continuous `ℚ_p`-representations of `G` with `A` and `C` finite
dimensional and Hausdorff, and `φ : B₀ → B` a map from a line `B₀` with an action of `Q` such that
`μ(φ b, -) : A → C` is bijective for `b ≠ 0`. If `H²(N, A)` is a line, `w ∈ H²(Q, B₀)` is nonzero
and `a ∈ H²(G, A)` has nonzero restriction to `N`, then `infl(w) ⌣ a ≠ 0` in `H⁴(G, C)`.

`C` is identified with `ℚ_p^d` with the sup norm, and `cup_inflation_ne_zero_of_banach` applies
there. -/
theorem cup_inflation_ne_zero_of_finiteDimensional (hcdN : CohomologicalDimensionLE.{0} p N 2)
    {A B C : TopRep.{0} ℚ_[p] G} [FiniteDimensional ℚ_[p] A.V] [T2Space A.V]
    [FiniteDimensional ℚ_[p] C.V] [T2Space C.V]
    (hA : Continuous fun x : G × A.V ↦ A.ρ x.1 x.2) (hC : Continuous fun x : G × C.V ↦ C.ρ x.1 x.2)
    (B₀ : TopRep.{0} ℚ_[p] Q) (hB₀ : Module.finrank ℚ_[p] B₀.V = 1)
    (φ : TopRep.res (f : G →* Q) B₀ ⟶ B) (μ : TopPairing B A C)
    (hμ : ∀ b : B₀.V, b ≠ 0 → Function.Bijective (μ.bil (φ.hom b)))
    (hNA : Module.finrank ℚ_[p] (continuousCohomology 2 (TopRep.res (j : N →* G) A)) = 1)
    (w : continuousCohomology 2 B₀) (hw : w ≠ 0) (a : continuousCohomology 2 A)
    (ha : ContinuousCohomology.map j (𝟙 (TopRep.res (j : N →* G) A)) 2 a ≠ 0) :
    μ.cup 2 2 (ContinuousCohomology.map f φ 2 w) a ≠ 0 := by
  -- identify `C` with `ℚ_p^d`
  let e : C.V ≃L[ℚ_[p]] (Fin (Module.finrank ℚ_[p] C.V) → ℚ_[p]) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let ρE : ContRepresentation ℚ_[p] G (Fin (Module.finrank ℚ_[p] C.V) → ℚ_[p]) := .ofMonoidHom
    { toFun := fun g ↦ (e : C.V →L[ℚ_[p]] _).comp ((C.ρ g).comp (e.symm : _ →L[ℚ_[p]] C.V))
      map_one' := by
        ext v
        simp
      map_mul' := fun g h ↦ by
        ext v
        simp [map_mul] }
  have hρE (g : G) (v : C.V) : ρE g (e v) = e (C.ρ g v) := by
    change e (C.ρ g (e.symm (e v))) = e (C.ρ g v)
    rw [ContinuousLinearEquiv.symm_apply_apply]
  let eh : C ⟶ TopRep.of ρE := TopRep.ofHom
    { toContinuousLinearMap := (e : C.V →L[ℚ_[p]] _)
      isIntertwining' g := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        exact (hρE g v).symm }
  have hE : Continuous fun x : G × (Fin (Module.finrank ℚ_[p] C.V) → ℚ_[p]) ↦ ρE x.1 x.2 :=
    e.continuous.comp (hC.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
  -- the pairing with values in `ℚ_p^d`
  let μE : TopPairing B A (TopRep.of ρE) :=
    { bil := μ.bil.compr₂ (e : C.V →ₗ[ℚ_[p]] (Fin (Module.finrank ℚ_[p] C.V) → ℚ_[p]))
      cont := e.continuous.comp μ.cont
      equivariant g x y := by
        change e (μ.bil (B.ρ g x) (A.ρ g y)) = ρE g (e (μ.bil x y))
        rw [μ.equivariant, hρE] }
  intro h0
  refine cup_inflation_ne_zero_of_banach f hf j hj hjf p hcdN ρE hA hE B₀ hB₀ φ μE
    (fun b hb ↦ e.bijective.comp (hμ b hb)) hNA w hw a ha ?_
  have hcup := μ.cup_coeffMap_left_id μE (𝟙 A) eh (fun _ _ ↦ rfl) 2 2
    (ContinuousCohomology.map f φ 2 w) a
  rw [TauCeti.ContinuousCohomology.coeffMap_id, ConcreteCategory.id_apply, h0,
    _root_.map_zero] at hcup
  exact hcup.symm

end Corner

end SectionConjecture.Foundations.CornerShift
