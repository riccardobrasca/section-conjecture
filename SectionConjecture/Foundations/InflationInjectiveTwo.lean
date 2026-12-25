import SectionConjecture.Foundations.ConnectingRelation
import SectionConjecture.Foundations.ContinuousCoinduction
import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution

/-!
# Inflation in degree two for topological coefficients

Let `f : G → Q` be a continuous surjection from a compact group onto a Hausdorff group, with
kernel `N`, and `X` a continuous topological representation of `G`. If `H¹(N, X) = 0`, inflation
`H²(Q, X^N) → H²(G, X)` is injective (`eq_zero_of_inflation_two_eq_zero`). This is the exactness
of `H¹(N, X)^Q → H²(Q, X^N) → H²(G, X)` (J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of
Number Fields*, 2nd ed., Springer, 2008, (1.6.7)) in the case where the first term vanishes.

The proof is on homogeneous cochains. If the inflation of a two-cocycle `F` is `d ℓ`, then `ℓ`,
corrected by the constant `F(1, 1, 1)`, is a one-cocycle on `N`, so a coboundary; after subtracting
the coboundary of the same vector over `G`, `ℓ` factors through `Q × Q` and takes values in `X^N`
(`exists_descent`).
-/

namespace SectionConjecture.Foundations

open CategoryTheory TauCeti ContinuousCohomology ContinuousCoinduction

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A homogeneous one-cochain is equivariant. -/
theorem oneCochain_smul {X : TopRep.{0} k G} (ℓ : (TopRep.homogeneousCochains X).X 1)
    (s g h : G) : ℓ.val (s * g) (s * h) = X.ρ s (ℓ.val g h) := by
  have e := congr($(ℓ.property s) (s * g) (s * h))
  change X.ρ s (ℓ.val (s⁻¹ * (s * g)) (s⁻¹ * (s * h))) = ℓ.val (s * g) (s * h) at e
  rw [inv_mul_cancel_left, inv_mul_cancel_left] at e
  exact e.symm

/-- The homogeneous zero-cochain `g ↦ g • v`. -/
noncomputable def zeroCochain {X : TopRep.{0} k G} (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2)
    (v : X.V) : (TopRep.homogeneousCochains X).X 0 :=
  ⟨(⟨fun g ↦ X.ρ g v, hX.comp (continuous_id.prodMk continuous_const)⟩ : C(G, X.V)), fun s ↦ by
    refine ContinuousMap.ext fun g ↦ ?_
    change X.ρ s (X.ρ (s⁻¹ * g) v) = X.ρ g v
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]⟩

/-- The differential of a zero-cochain, evaluated. -/
theorem d_zeroCochain_apply {X : TopRep.{0} k G} (a : (TopRep.homogeneousCochains X).X 0)
    (g h : G) :
    ((((TopRep.homogeneousCochains X).d 0 1).hom a).val : C(G, C(G, X.V))) g h =
      a.val h - a.val g := by
  rw [TopRep.homogeneousCochains.d_apply]
  rfl

/-- A zero-cochain is `g ↦ g • a 1`. -/
theorem zeroCochain_apply_eq {X : TopRep.{0} k G} (a : (TopRep.homogeneousCochains X).X 0)
    (g : G) : a.val g = X.ρ g (a.val 1) := by
  have e := congr($(a.property g) g)
  change X.ρ g (a.val (g⁻¹ * g)) = a.val g at e
  rw [inv_mul_cancel] at e
  exact e.symm

variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [CompactSpace G] [T2Space Q] (f : G →ₜ* Q) (hf : Function.Surjective f)

omit [IsTopologicalGroup Q] in
/-- A homogeneous one-cochain of `G` that depends only on the images of its arguments in `Q` takes
values in the invariants of the kernel, and it is inflated from `Q`. -/
theorem exists_descent [LocallyCompactSpace G] [IsTopologicalGroup Q] {X : TopRep.{0} k G}
    (ℓ : (TopRep.homogeneousCochains X).X 1)
    (hℓ : ∀ g g' h h', f g = f g' → f h = f h' → ℓ.val g h = ℓ.val g' h') :
    ∃ L : (TopRep.homogeneousCochains (invQ f hf X)).X 1,
      (cochainsMap f (invQι f hf X)).f 1 L = ℓ := by
  have hfq : IsOpenQuotientMap f := MonoidHom.isOpenQuotientMap_of_isQuotientMap
    (f.continuous.isClosedMap.isQuotientMap f.continuous hf)
  have hinv (g h : G) : ℓ.val g h ∈ (X.ρ.restrict (f : G →* Q).ker.subtype).invariants := by
    rw [ContRepresentation.mem_invariants_restrict]
    intro s hs
    have hs' : f s = 1 := hs
    rw [← oneCochain_smul]
    exact hℓ _ _ _ _ (by rw [map_mul, hs', one_mul]) (by rw [map_mul, hs', one_mul])
  let e : G × G → invQ f hf X := fun x ↦ ⟨ℓ.val x.1 x.2, hinv x.1 x.2⟩
  have he : Continuous e := by
    refine continuous_induced_rng.2 ?_
    exact ContinuousMap.continuous_uncurry_of_continuous (ℓ.val : C(G, C(G, X.V)))
  let d : Q × Q → invQ f hf X :=
    fun q ↦ e (Function.surjInv hf q.1, Function.surjInv hf q.2)
  have hde (g h : G) : d (f g, f h) = e (g, h) :=
    Subtype.ext (hℓ _ _ _ _ (Function.surjInv_eq hf _) (Function.surjInv_eq hf _))
  have hd : Continuous d := by
    rw [(hfq.prodMap hfq).isQuotientMap.continuous_iff]
    convert he using 1
    exact funext fun x ↦ hde x.1 x.2
  let D : C(Q, C(Q, (invQ f hf X).V)) := ContinuousMap.curry ⟨d, hd⟩
  have hD (g h : G) : D (f g) (f h) = e (g, h) := hde g h
  refine ⟨⟨D, fun q ↦ ?_⟩, Subtype.ext (ContinuousMap.ext fun g ↦ ContinuousMap.ext fun h ↦ ?_)⟩
  · refine ContinuousMap.ext fun q₁ ↦ ContinuousMap.ext fun q₂ ↦ ?_
    obtain ⟨s, rfl⟩ := hf q
    obtain ⟨g, rfl⟩ := hf q₁
    obtain ⟨h, rfl⟩ := hf q₂
    change (invQ f hf X).ρ (f s) (D ((f s)⁻¹ * f g) ((f s)⁻¹ * f h)) = D (f g) (f h)
    rw [← map_inv, ← map_mul, ← map_mul, hD, hD]
    apply Subtype.ext
    refine (invRep_apply f hf X s _).trans ?_
    change X.ρ s (ℓ.val (s⁻¹ * g) (s⁻¹ * h)) = ℓ.val g h
    rw [← oneCochain_smul, mul_inv_cancel_left, mul_inv_cancel_left]
  · exact congrArg Subtype.val (hD g h)

/-- **Inflation is injective in degree two when `H¹(N, X) = 0`.** Let `f : G → Q` be a continuous
surjection from a compact group onto a Hausdorff group whose kernel is the image of `j : N → G`,
and let `G` act continuously on `X`. If `H¹(N, X) = 0`, a class of `H²(Q, X^N)` with zero inflation
to `G` is zero. J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
Springer, 2008, (1.6.7), for discrete modules. -/
theorem eq_zero_of_inflation_two_eq_zero {N : Type} [Group N] [TopologicalSpace N]
    [IsTopologicalGroup N] (j : N →ₜ* G) (hjf : (j : N →* G).range = (f : G →* Q).ker)
    (X : TopRep.{0} k G) (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2)
    (hN : Subsingleton (continuousCohomology 1 (TopRep.res (j : N →* G) X)))
    (x : continuousCohomology 2 (invQ f hf X))
    (hx : ContinuousCohomology.map f (invQι f hf X) 2 x = 0) : x = 0 := by
  obtain ⟨c, rfl⟩ := (TopRep.homogeneousCochains (invQ f hf X)).homologyπ_surjective 2 x
  have hx' := (TauCeti.ContinuousCohomology.map_π_apply f (invQι f hf X) 2 c).symm.trans hx
  obtain ⟨ℓ, hℓ⟩ := exists_d_eq_iCycles_of_π_eq_zero _ hx'
  rw [TauCeti.ContinuousCohomology.iCycles_cocyclesMap_apply] at hℓ
  set F := (TopRep.homogeneousCochains (invQ f hf X)).iCycles 2 c with hF
  have hker (n : N) : f (j n) = 1 := by
    have : j n ∈ (f : G →* Q).ker := hjf ▸ ⟨n, rfl⟩
    exact this
  -- `d ℓ = F` on values
  have hval (g h l : G) : ℓ.val h l - (ℓ.val g l - ℓ.val g h) =
      ((F.val (f g) (f h) (f l) : (invQ f hf X).V) : X.V) := by
    rw [← TopRep.homogeneousCochains.d_one_apply]
    exact congrArg (fun z : (TopRep.homogeneousCochains X).X 2 ↦
      (z.val : C(G, C(G, C(G, X.V)))) g h l) hℓ
  have hdiag (g : G) : ℓ.val g g = ((F.val (f g) (f g) (f g) : (invQ f hf X).V) : X.V) := by
    rw [← hval, sub_self, sub_zero]
  have hinv (n : N) : X.ρ (j n) (ℓ.val 1 1) = ℓ.val 1 1 := by
    rw [hdiag]
    exact (F.val (f 1) (f 1) (f 1) : (invQ f hf X).V).2 ⟨j n, hker n⟩
  -- over `N`, `ℓ - ℓ 1 1` is a cocycle, so the coboundary of a vector `v`
  let m : (TopRep.homogeneousCochains (TopRep.res (j : N →* G) X)).X 1 :=
    (cochainsMap j (𝟙 (TopRep.res (j : N →* G) X))).f 1 ℓ -
      ⟨ContinuousMap.const N (ContinuousMap.const N (ℓ.val 1 1)), fun n ↦
        ContinuousMap.ext fun _ ↦ ContinuousMap.ext fun _ ↦ hinv n⟩
  have hm (n n' : N) : m.val n n' = ℓ.val (j n) (j n') - ℓ.val 1 1 := rfl
  have hdm : ((TopRep.homogeneousCochains (TopRep.res (j : N →* G) X)).d 1 2).hom m = 0 := by
    refine Subtype.ext (ContinuousMap.ext fun a ↦ ContinuousMap.ext fun b ↦
      ContinuousMap.ext fun e ↦ ?_)
    refine (TopRep.homogeneousCochains.d_one_apply m a b e).trans ?_
    rw [hm, hm, hm]
    have h1 := hval (j a) (j b) (j e)
    have h2 := hdiag 1
    rw [hker, hker, hker] at h1
    rw [map_one f] at h2
    rw [← h2] at h1
    change _ = (0 : X.V)
    rw [← sub_eq_zero.2 h1]
    abel
  obtain ⟨m', hm'⟩ := exists_iCycles_eq m hdm
  obtain ⟨y, hy⟩ := exists_d_eq_iCycles_of_π_eq_zero m' (Subsingleton.elim _ _)
  rw [hm'] at hy
  have hv (n n' : N) : ℓ.val (j n) (j n') - ℓ.val 1 1 =
      X.ρ (j n') (y.val 1) - X.ρ (j n) (y.val 1) := by
    rw [← hm, ← hy]
    refine (d_zeroCochain_apply y n n').trans ?_
    rw [zeroCochain_apply_eq y n', zeroCochain_apply_eq y n]
    rfl
  -- subtract the coboundary of `v` over `G`
  let ℓ' : (TopRep.homogeneousCochains X).X 1 :=
    ℓ - ((TopRep.homogeneousCochains X).d 0 1).hom (zeroCochain hX (y.val 1))
  have hℓ'v (g h : G) : ℓ'.val g h =
      ℓ.val g h - (X.ρ h (y.val 1) - X.ρ g (y.val 1)) := by
    change ℓ.val g h - _ = _
    exact congrArg (ℓ.val g h - ·) (d_zeroCochain_apply (zeroCochain hX (y.val 1)) g h)
  have hval' (g h l : G) : ℓ'.val h l - (ℓ'.val g l - ℓ'.val g h) =
      ((F.val (f g) (f h) (f l) : (invQ f hf X).V) : X.V) := by
    rw [← hval, hℓ'v, hℓ'v, hℓ'v]
    abel
  have hdiag' (g : G) : ℓ'.val g g = ((F.val (f g) (f g) (f g) : (invQ f hf X).V) : X.V) := by
    rw [← hval', sub_self, sub_zero]
  have hN' (n n' : N) : ℓ'.val (j n) (j n') = ℓ'.val 1 1 := by
    rw [hℓ'v, hℓ'v, ← hv, sub_sub_cancel, sub_self, sub_zero]
  -- `ℓ'` is constant on the classes of `N`
  have hfib (g g' : G) (h : f g = f g') : ℓ'.val g g' = ℓ'.val g' g' := by
    have hs : g'⁻¹ * g ∈ (f : G →* Q).ker := by simp [MonoidHom.mem_ker, h]
    rw [← hjf] at hs
    obtain ⟨n, hn⟩ := hs
    have hn' : g = g' * j n := by
      rw [show j n = g'⁻¹ * g from hn, mul_inv_cancel_left]
    have h1 := hN' n 1
    rw [map_one j] at h1
    have h2 := oneCochain_smul ℓ' g' (j n) 1
    have h3 := oneCochain_smul ℓ' g' 1 1
    rw [mul_one] at h2 h3
    rw [hn', h2, h1, ← h3]
  have hfib' (g g' : G) (h : f g = f g') : ℓ'.val g g' = ℓ'.val g g := by
    rw [hfib g g' h, hdiag', hdiag', h]
  obtain ⟨L, hL⟩ := exists_descent f hf ℓ' (fun g g' h h' hg hh ↦ by
    -- `ℓ' g h = ℓ' g h'` from the triple `(g, h, h')`, `ℓ' g h' = ℓ' g' h'` from `(g, g', h')`
    have h1 : ℓ'.val g h = ℓ'.val g h' := by
      have e := hval' g h h'
      have e₀ := hval' g h h
      rw [← hh, ← e₀, hfib' h h' hh, sub_self, sub_zero, sub_eq_self, sub_eq_zero] at e
      exact e.symm
    have h2 : ℓ'.val g h' = ℓ'.val g' h' := by
      have e := hval' g g' h'
      have e₀ := hval' g g h'
      rw [← hg, ← e₀, hfib' g g' hg, sub_sub_cancel, sub_sub_eq_add_sub, sub_eq_iff_eq_add,
        add_comm, add_left_cancel_iff] at e
      exact e.symm
    rw [h1, h2])
  refine π_eq_zero_of_d_eq_iCycles c L ?_
  apply TauCeti.ContinuousCohomology.cochainsMap_f_injective f (invQι f hf X) hf
    Subtype.val_injective 2
  rw [← d_cochainsMap, hL, ← hF, ← hℓ]
  change ((TopRep.homogeneousCochains X).d 1 2).hom (ℓ - _) = _
  rw [map_sub, cochain_d_d, sub_zero]

end SectionConjecture.Foundations
