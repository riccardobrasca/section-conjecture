import SectionConjecture.PartI.GeometricCover
import SectionConjecture.PartI.MetroIndex
import SectionConjecture.Standard.TruncatedEuler
import SectionConjecture.Standard.TrivialH1Count
import SectionConjecture.PartI.ArithmeticGroups
import SectionConjecture.Standard.PermutationModule
import SectionConjecture.Standard.PadicCohomologyLimit
import SectionConjecture.Standard.CyclicLimit
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Topology.Instances.ZMod

/-!
# The geometric cohomology with permutation coefficients (eq:metrogeo)

Step G2 of the plan for the proof of Theorem 5.1 (#557, #703), with the standard result SG
(#702). In §5 of the draft (`splitglobal.tex` l.132–154): "Send a group element in `Λ` to the
basis vector at its translate of `0` in `ℤ_p[T_n]`, using the affine action. This gives the
permutation module of the cover `C_n`. The geometric cohomology in degrees `0, 1, 2` with these
coefficients twisted by `(1)` is `ℤ_p(1)`, `T_pJ_n`, `ℤ_p`. Here we use Shapiro on the geometric
group and Kummer theory on the curve."

Setting: `Δ = GeomProP K F p` with an outer action `ρ : G →* Out Δ`, the descended group
`Π = OuterPullback ρ` and a splitting `s : AbelianSplitting ρ` (#666). Coefficients are `ℤ_p`.
The twist `(1)` is left out: `Δ` acts trivially on it, so `Hⁱ(Δ, M(1)) = Hⁱ(Δ, M)(1)` and the
twist only changes the Galois action on the answers.

* `geomAction ρ M n x`: the arithmetic action of `x ∈ Π` on `Hⁿ(Δ, M)` for a `Π`-module `M`,
  `c ↦ (d ↦ x • c (x⁻¹ d x))`. `autCohomAction` is the action of an automorphism of `Δ` on
  cohomology with trivial coefficients, through which `π₁(X)` acts by `conjAut`.
* `AbelianSplitting.levelSubgroup s n`: the subgroup `s⁻¹(T^{p^n} ⋊ G)` of `Π` fixing the origin
  of `T_n = T/p^n`, the fundamental group of the pointed cover `C_n`. Its permutation module is
  `ℤ_p[T_n]` with the affine action. Its intersection with `Δ` is the preimage of `T^{p^n}`
  (`mem_comap_incl_levelSubgroup`), the pro-`p` geometric group of `C_n`, and `Δ` meets every
  coset (`exists_incl_inv_mul_mem_levelSubgroup`).
* `permRepResIso`: for `H ≤ Π` with `Δ H = Π`, the `Δ`-module `ℤ_p[Π/H]` is `ℤ_p[Δ/U]` with
  `U = Δ ∩ H`. So the geometric cohomology of the `Π`-modules is that of permutation modules of
  `Δ`, for `T_n` here and for `T_{b,n}` and `Π_v` in the local form (l.174–183).

The statements, for an open subgroup `U ≤ Δ`:
* (G2.0) `mem_invariants_permRep_iff`: `H⁰(Δ, ℤ_p[Δ/U]) = ℤ_p`, the constants (with
  `ContinuousCohomology.zeroIso`);
* (G2.1) Shapiro, `Standard.bijective_shapiroMap`: `Hⁿ(Δ, ℤ_p[Δ/U]) ≅ Hⁿ(U, ℤ_p)`. In degree
  one this is `Hom(U, ℤ_p)`, the dual of `U^{ab} ⊗ ℤ_p`. Its comparison with `T_pJ_n` is Kummer
  theory on `C_n` (#623 for each cover) and is not stated here;
* (G2.2, SG) `bijective_sum_two`: the pushforward `ℤ_p[Δ/U] → ℤ_p` is an isomorphism on `H²`
  (l.157–159, "pushforward to level zero is an isomorphism, by geometric trace"), and
  `exists_H2_equiv`: `H²(Δ, ℤ_p) ≅ ℤ_p(−1)` as a `π₁(X)`-module. The forms with coefficients
  `ℤ/p^m` are `bijective_sum_two_zmod` and `exists_H2_equiv_zmod`.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Standard ContRepresentation

section Action

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]

/-- **The action of an automorphism `α` of `D` on cohomology with trivial coefficients**:
`c ↦ c ∘ α⁻¹`. For `α = conjAut K F p y` it is the action of `y ∈ π₁(X)` on `Hⁿ(Δ, A)`. -/
def autCohomAction (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (A : Type) [AddCommGroup A] [Module R A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [ContinuousSMul R A] (α : ContinuousAut D) (n : ℕ) :
    continuousCohomology n (trivialRep R A D) ⟶ continuousCohomology n (trivialRep R A D) :=
  ContinuousCohomology.map (ContinuousMonoidHom.toContinuousMonoidHom α⁻¹)
    (TopRep.ofHom
      { toContinuousLinearMap := ContinuousLinearMap.id R A
        isIntertwining' := fun _ ↦ rfl }) n

variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
variable {G : Type} [Group G] [TopologicalSpace G] (ρ : G →* ContinuousOut D)

/-- The inclusion `Δ → Π` as a continuous homomorphism. -/
abbrev OuterPullback.inclHom : D →ₜ* OuterPullback ρ :=
  ⟨OuterPullback.incl ρ, OuterPullback.continuous_incl ρ⟩

/-- `x` acts on the restriction of a `Π`-module to `Δ`, intertwining the action twisted by
`act ρ x⁻¹` with the given one. -/
def geomActionHom (M : TopRep R (OuterPullback ρ)) (x : OuterPullback ρ) :
    TopRep.res (ContinuousMonoidHom.toContinuousMonoidHom (OuterPullback.act ρ x⁻¹) : D →* D)
        (TopRep.res (OuterPullback.incl ρ) M) ⟶ TopRep.res (OuterPullback.incl ρ) M :=
  TopRep.ofHom
    { toContinuousLinearMap := M.ρ x
      isIntertwining' := fun d ↦ by
        have h : OuterPullback.incl ρ (OuterPullback.act ρ x⁻¹ d) =
            x⁻¹ * OuterPullback.incl ρ d * x := by
          rw [← OuterPullback.mul_incl_mul_inv, inv_inv]
        change M.ρ x ∘L M.ρ (OuterPullback.incl ρ (OuterPullback.act ρ x⁻¹ d)) =
          M.ρ (OuterPullback.incl ρ d) ∘L M.ρ x
        rw [h, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, ← map_mul,
          ← map_mul]
        congr 1
        group }

/-- **The arithmetic action** of `x ∈ Π` on the geometric cohomology `Hⁿ(Δ, M)` of a `Π`-module
`M`: `c ↦ (d ↦ x • c (x⁻¹ d x))` (draft §5, splitglobal.tex l.151–152, "The induced arithmetic
action"). -/
def geomAction (M : TopRep R (OuterPullback ρ)) (n : ℕ) (x : OuterPullback ρ) :
    continuousCohomology n (TopRep.res (OuterPullback.incl ρ) M) ⟶
      continuousCohomology n (TopRep.res (OuterPullback.incl ρ) M) :=
  ContinuousCohomology.map (ContinuousMonoidHom.toContinuousMonoidHom (OuterPullback.act ρ x⁻¹))
    (geomActionHom ρ M x) n

/-- The bijection `Δ ⧸ (Δ ∩ H) ≃ Π ⧸ H`, `d ↦ d H`, when `Δ H = Π`. -/
def quotientCompEquiv (H : Subgroup (OuterPullback ρ))
    (hH : ∀ x, ∃ d, (OuterPullback.incl ρ d)⁻¹ * x ∈ H) :
    D ⧸ H.comap (OuterPullback.incl ρ) ≃ OuterPullback ρ ⧸ H :=
  Equiv.ofBijective
    (Quotient.map' (OuterPullback.incl ρ) fun d d' h ↦ by
      rw [QuotientGroup.leftRel_apply] at h ⊢
      simpa using h)
    ⟨by
      rintro ⟨d⟩ ⟨d'⟩ h
      change (OuterPullback.incl ρ d : OuterPullback ρ ⧸ H) = OuterPullback.incl ρ d' at h
      refine QuotientGroup.eq.mpr ?_
      rw [QuotientGroup.eq] at h
      simpa using h,
    by
      rintro ⟨x⟩
      obtain ⟨d, hd⟩ := hH x
      exact ⟨(d : D ⧸ H.comap (OuterPullback.incl ρ)), QuotientGroup.eq.mpr hd⟩⟩

omit [TopologicalSpace G] in
theorem quotientCompEquiv_mk (H : Subgroup (OuterPullback ρ))
    (hH : ∀ x, ∃ d, (OuterPullback.incl ρ d)⁻¹ * x ∈ H) (d : D) :
    quotientCompEquiv ρ H hH d = (OuterPullback.incl ρ d : OuterPullback ρ ⧸ H) :=
  rfl

omit [TopologicalSpace G] in
theorem quotientCompEquiv_smul (H : Subgroup (OuterPullback ρ))
    (hH : ∀ x, ∃ d, (OuterPullback.incl ρ d)⁻¹ * x ∈ H) (d : D)
    (y : D ⧸ H.comap (OuterPullback.incl ρ)) :
    quotientCompEquiv ρ H hH (d • y) = OuterPullback.incl ρ d • quotientCompEquiv ρ H hH y := by
  induction y using QuotientGroup.induction_on with
  | H y => simp [quotientCompEquiv_mk]

variable (R) in
/-- **The permutation module of `Π/H` restricted to `Δ`** is that of `Δ/(Δ ∩ H)`, when
`Δ H = Π`: precomposition with `quotientCompEquiv`. -/
def permRepResIso (A : Type) [AddCommGroup A] [Module R A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [ContinuousSMul R A] (H : Subgroup (OuterPullback ρ))
    (hH : ∀ x, ∃ d, (OuterPullback.incl ρ d)⁻¹ * x ∈ H) :
    TopRep.res (OuterPullback.incl ρ) (permRep R A H) ≅
      permRep R A (H.comap (OuterPullback.incl ρ)) where
  hom := TopRep.ofHom
    { toContinuousLinearMap :=
        ContinuousLinearMap.pi fun y ↦ ContinuousLinearMap.proj (quotientCompEquiv ρ H hH y)
      isIntertwining' := fun d ↦ by
        ext φ y
        change φ ((OuterPullback.incl ρ d)⁻¹ • quotientCompEquiv ρ H hH y) =
          φ (quotientCompEquiv ρ H hH (d⁻¹ • y))
        rw [quotientCompEquiv_smul, map_inv] }
  inv := TopRep.ofHom
    { toContinuousLinearMap :=
        ContinuousLinearMap.pi fun x ↦ ContinuousLinearMap.proj ((quotientCompEquiv ρ H hH).symm x)
      isIntertwining' := fun d ↦ by
        ext φ x
        change φ (d⁻¹ • (quotientCompEquiv ρ H hH).symm x) =
          φ ((quotientCompEquiv ρ H hH).symm ((OuterPullback.incl ρ d)⁻¹ • x))
        congr 1
        rw [eq_comm, Equiv.symm_apply_eq, quotientCompEquiv_smul, Equiv.apply_symm_apply,
          map_inv] }
  hom_inv_id := by
    ext φ x
    change φ (quotientCompEquiv ρ H hH ((quotientCompEquiv ρ H hH).symm x)) = φ x
    rw [Equiv.apply_symm_apply]
  inv_hom_id := by
    ext φ y
    change φ ((quotientCompEquiv ρ H hH).symm (quotientCompEquiv ρ H hH y)) = φ y
    rw [Equiv.symm_apply_apply]

omit [TopologicalSpace D] [IsTopologicalGroup D] [IsTopologicalRing R] in
/-- **The invariants of a permutation module are the constants** (G2.0): `D` acts transitively
on `D ⧸ U`. With `ContinuousCohomology.zeroIso` this is `H⁰(Δ, ℤ_p[Δ/U]) = ℤ_p`, the first term
of (eq:metrogeo) before the twist (draft §5, splitglobal.tex l.137–140). -/
theorem mem_invariants_permRep_iff (A : Type) [AddCommGroup A] [Module R A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [ContinuousSMul R A] (U : Subgroup D) (φ : D ⧸ U → A) :
    φ ∈ (permRep R A U).ρ.invariants ↔ ∃ a : A, φ = fun _ ↦ a := by
  constructor
  · intro h
    refine ⟨φ ((1 : D) : D ⧸ U), funext fun x ↦ ?_⟩
    induction x using QuotientGroup.induction_on with
    | H d =>
      have := congrFun (h d⁻¹) ((1 : D) : D ⧸ U)
      change φ (d⁻¹⁻¹ • ((1 : D) : D ⧸ U)) = φ ((1 : D) : D ⧸ U) at this
      simpa using this
  · rintro ⟨a, rfl⟩ g
    rfl

end Action

section Level

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] {ρ : G →* ContinuousOut D}

/-- The subgroup of `T` generated by the `p^n`-th powers. In `T = Δ^{ab}` it is the set of
`p^n`-th powers, and it is closed when `Δ` is compact. -/
def powSubgroup (T : Type) [Group T] (q : ℕ) : Subgroup T :=
  Subgroup.closure {t | ∃ u : T, u ^ q = t}

theorem map_mem_powSubgroup {T : Type} [Group T] (q : ℕ) (α : MulAut T) {t : T}
    (ht : t ∈ powSubgroup T q) : α t ∈ powSubgroup T q := by
  induction ht using Subgroup.closure_induction with
  | mem t h =>
    obtain ⟨u, rfl⟩ := h
    exact Subgroup.subset_closure ⟨α u, (map_pow α u q).symm⟩
  | one => simp
  | mul a b _ _ ha hb => simpa using mul_mem ha hb
  | inv a _ ha => simpa using inv_mem ha

/-- **The subgroup of `Π` fixing the origin of `T_n`** (draft §5, splitglobal.tex l.132–134):
`s⁻¹(T^{p^n} ⋊ G)`, the fundamental group of the pointed cover `C_n`. Its permutation module
`ℤ_p[Π/levelSubgroup s n]` is `ℤ_p[T_n]` with the affine action. -/
def AbelianSplitting.levelSubgroup (s : AbelianSplitting ρ) (q : ℕ) :
    Subgroup (OuterPullback ρ) where
  carrier := {x | (s.toHom x).left ∈ powSubgroup (TopologicalAbelianization D) q}
  one_mem' := by
    simp only [Set.mem_ofPred_eq, map_one, SemidirectProduct.one_left]
    exact one_mem _
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_mul, SemidirectProduct.mul_left] at hx hy ⊢
    exact mul_mem hx (map_mem_powSubgroup q _ hy)
  inv_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq, map_inv, SemidirectProduct.inv_left] at hx ⊢
    exact inv_mem (map_mem_powSubgroup q _ hx)

/-- `Δ ∩ s⁻¹(T^q ⋊ G)` is the preimage of `T^q` in `Δ`: the geometric fundamental group of the
cover `C_n` for `q = p^n`, with `Δ/(Δ ∩ levelSubgroup) = T_n`. -/
theorem AbelianSplitting.mem_comap_incl_levelSubgroup (s : AbelianSplitting ρ) (q : ℕ) (d : D) :
    d ∈ (s.levelSubgroup q).comap (OuterPullback.incl ρ) ↔
      (d : TopologicalAbelianization D) ∈ powSubgroup (TopologicalAbelianization D) q := by
  change (s.toHom (OuterPullback.incl ρ d)).left ∈
    powSubgroup (TopologicalAbelianization D) q ↔ _
  rw [show s.toHom (OuterPullback.incl ρ d) = SemidirectProduct.inl (QuotientGroup.mk' _ d) from
    DFunLike.congr_fun s.comp_incl d]
  rfl

/-- `Δ · s⁻¹(T^q ⋊ G) = Π`, so `permRepResIso` applies to `levelSubgroup`. -/
theorem AbelianSplitting.exists_incl_inv_mul_mem_levelSubgroup (s : AbelianSplitting ρ) (q : ℕ)
    (x : OuterPullback ρ) : ∃ d, (OuterPullback.incl ρ d)⁻¹ * x ∈ s.levelSubgroup q := by
  obtain ⟨d, hd⟩ := QuotientGroup.mk'_surjective _ (s.toHom x).left
  refine ⟨d, ?_⟩
  change (s.toHom ((OuterPullback.incl ρ d)⁻¹ * x)).left ∈
    powSubgroup (TopologicalAbelianization D) q
  rw [map_mul, map_inv, show s.toHom (OuterPullback.incl ρ d) =
    SemidirectProduct.inl (QuotientGroup.mk' _ d) from DFunLike.congr_fun s.comp_incl d, hd]
  simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left, SemidirectProduct.left_inl,
    SemidirectProduct.right_inl, inv_one, map_one, MulAut.one_apply]
  convert one_mem (powSubgroup (TopologicalAbelianization D) q) using 1
  rw [SemidirectProduct.inv_right, SemidirectProduct.right_inl, inv_one, map_one,
    MulAut.one_apply, inv_mul_cancel]

end Level

section Curve

variable {K F : Type} [Field K] [Field F] [Algebra K F] (p : ℕ) [Fact p.Prime]

/-- **`H²` of a pro-`p` surface group modulo `p^m` is `ℤ/p^m(−1)`**: `exists_H2_equiv` with
coefficients `ℤ/p^m`; `y ∈ π₁(X)` acts by the inverse of the cyclotomic character modulo
`p^m` (SG, #702).

**Standard result**, with the references of `exists_H2_equiv`. -/
theorem exists_H2_equiv_zmod [CharZero F] (hF : IsCurveFunctionField K F) (hg : 1 ≤ genus K F)
    (m : ℕ) :
    ∃ e : continuousCohomology 2 (trivialRep ℤ (ZMod (p ^ m)) (GeomProP K F p)) ≃ₗ[ℤ]
        ZMod (p ^ m),
      ∀ (y : Pi1 K F)
        (c : continuousCohomology 2 (trivialRep ℤ (ZMod (p ^ m)) (GeomProP K F p))),
        e ((autCohomAction ℤ (ZMod (p ^ m)) (conjAut K F p y) 2).hom c) =
          PadicInt.toZModPow m (((cyclotomicCharacter (Kbar K F) p
            ((pi1Res K F y : Kbar K F ≃ₐ[K] Kbar K F) : Kbar K F ≃+* Kbar K F))⁻¹ : ℤ_[p]ˣ) :
              ℤ_[p]) * e c := by
  sorry

private theorem card_H2_zmod [CharZero F] (hF : IsCurveFunctionField K F) (hg : 1 ≤ genus K F)
    (n : ℕ) :
    Nat.card (continuousCohomology 2 (trivialRep ℤ (ZMod (p ^ n)) (GeomProP K F p))) =
      p ^ n := by
  obtain ⟨e, -⟩ := exists_H2_equiv_zmod p hF hg n
  exact (Nat.card_congr e.toEquiv).trans (Nat.card_zmod _)

private theorem card_H1_zmod [CharZero K] [CharZero F] (hF : IsCurveFunctionField K F) (n : ℕ) :
    Nat.card (continuousCohomology 1 (trivialRep ℤ (ZMod (p ^ n)) (GeomProP K F p))) =
      p ^ (2 * genus K F * n) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have h := PartI.index_powRange_geomTate K F hF p n
  exact (Standard.card_H1_trivial_zmod (G := GeomProP K F p) (p ^ n)
    (h.trans_ne (pow_ne_zero _ hp.ne_zero))).trans h

/-- **The trace on `H²` of a pro-`p` surface group, modulo `p^m`**: `bijective_sum_two` with
coefficients `ℤ/p^m` (SG, #702).

**Standard result**, with the references of `bijective_sum_two`. -/
theorem bijective_sum_two_zmod [CharZero F] (hF : IsCurveFunctionField K F)
    (hg : 1 ≤ genus K F) (m : ℕ) (U : Subgroup (GeomProP K F p))
    (hU : IsOpen (U : Set (GeomProP K F p))) [U.FiniteIndex] :
    Function.Bijective (ContinuousCohomology.map (ContinuousMonoidHom.id _)
      (X := permRep ℤ (ZMod (p ^ m)) U) (permRep.sum U) 2) := by
  have hp : p.Prime := Fact.out
  have : CharZero K := ((algebraMap K F).charZero_iff (algebraMap K F).injective).mpr ‹_›
  have : CompactSpace U :=
    isCompact_iff_compactSpace.mp (U.isClosed_of_isOpen hU).isCompact
  obtain ⟨d, hd⟩ : ∃ d, 2 * genus K F = d + 2 := ⟨2 * genus K F - 2, by omega⟩
  obtain ⟨C, E, _, _, _, _, hE, hgE, ⟨e⟩⟩ := PartI.exists_curve_geomProP_equiv hF p U hU
  have : CharZero C := ((algebraMap C E).charZero_iff (algebraMap C E).injective).mpr ‹_›
  have hgE' : 2 * genus C E = U.index * d + 2 := by
    rw [show 2 * (genus K F : ℤ) - 2 = d by omega] at hgE
    have h : 2 * (genus C E : ℤ) = U.index * d + 2 := by linarith
    exact_mod_cast h
  have hgE₁ : 1 ≤ genus C E := by omega
  -- Shapiro, then transport along `e`
  have hperm (n : ℕ) : Nat.card (continuousCohomology n (permRep ℤ (ZMod (p ^ m)) U)) =
      Nat.card (continuousCohomology n (trivialRep ℤ (ZMod (p ^ m)) (GeomProP C E p))) :=
    (Nat.card_congr (Equiv.ofBijective _
      (bijective_shapiroMap ℤ (ZMod (p ^ m)) U hU n))).trans
        (Standard.card_trivial_of_continuousMulEquiv e (p ^ m) n)
  -- `ℤ/p` is `ℤ/p^1`
  have hone (n : ℕ) : Nat.card (continuousCohomology n (trivialRep ℤ (ZMod p) (GeomProP K F p))) =
      Nat.card (continuousCohomology n (trivialRep ℤ (ZMod (p ^ 1)) (GeomProP K F p))) :=
    congrArg (fun N : ℕ ↦ Nat.card (continuousCohomology n
      (trivialRep ℤ (ZMod N) (GeomProP K F p)))) (pow_one p).symm
  have h₀ : Nat.card (continuousCohomology 0 (trivialRep ℤ (ZMod p) (GeomProP K F p))) = p :=
    Standard.card_H0_trivial_zmod p
  have h₁ : Nat.card (continuousCohomology 1 (trivialRep ℤ (ZMod p) (GeomProP K F p))) =
      p ^ (d + 2) := by rw [hone, card_H1_zmod p hF 1, mul_one, hd]
  have h₂ : Nat.card (continuousCohomology 2 (trivialRep ℤ (ZMod p) (GeomProP K F p))) = p := by
    rw [hone, card_H2_zmod p hF hg 1, pow_one]
  have key := Standard.bijective_sum_two_of_counts (isProP_geomProP K F p) d
    (fun n hn ↦ by
      interval_cases n
      · exact Nat.finite_of_card_ne_zero (h₀.trans_ne hp.ne_zero)
      · exact Nat.finite_of_card_ne_zero (h₁.trans_ne (pow_ne_zero _ hp.ne_zero))
      · exact Nat.finite_of_card_ne_zero (h₂.trans_ne hp.ne_zero))
    (by rw [h₀, h₁, h₂]; exact (show p * p * p ^ d = p ^ (d + 2) by ring).le)
    m U hU
    (by
      rw [hperm 0, hperm 1, hperm 2, Standard.card_H0_trivial_zmod, card_H1_zmod p hE m,
        card_H2_zmod p hE hgE₁ m, hgE']
      exact (show p ^ ((U.index * d + 2) * m) =
        p ^ m * p ^ m * ((p ^ m) ^ U.index) ^ d by ring).le)
    (by rw [hperm 2, card_H2_zmod p hE hgE₁ m, card_H2_zmod p hF hg m])
  exact key

/-- Reduction of a class with trivial coefficients commutes with the pullback by
an automorphism (draft §5, `splitglobal.tex` lines 137–154). -/
private theorem reduce_autCohomAction {D : Type} [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] (α : ContinuousAut D) (n : ℕ)
    (x : continuousCohomology 2 (trivialRep ℤ_[p] ℤ_[p] D)) :
    autCohomAction ℤ (ZMod (p ^ n)) α 2 (reduceCohomology (trivialReduction D p n) 2 x) =
      reduceCohomology (trivialReduction D p n) 2 (autCohomAction ℤ_[p] ℤ_[p] α 2 x) := by
  let φ : D →ₜ* D := ContinuousMonoidHom.toContinuousMonoidHom α⁻¹
  let f : TopRep.res (φ : D →* D) (trivialRep ℤ_[p] ℤ_[p] D) ⟶
      trivialRep ℤ_[p] ℤ_[p] D :=
    TopRep.ofHom
      { toContinuousLinearMap := ContinuousLinearMap.id ℤ_[p] ℤ_[p]
        isIntertwining' := fun _ ↦ rfl }
  let g : TopRep.res (φ : D →* D) (trivialRep ℤ (ZMod (p ^ n)) D) ⟶
      trivialRep ℤ (ZMod (p ^ n)) D :=
    TopRep.ofHom
      { toContinuousLinearMap := ContinuousLinearMap.id ℤ (ZMod (p ^ n))
        isIntertwining' := fun _ ↦ rfl }
  exact reduceCohomology_natural (trivialReduction D p n) (trivialReduction D p n)
    φ f g (Shapiro.hom_ext' fun _ ↦ rfl) 2 x

/-- **The trace on `H²` of a pro-`p` surface group**: for an open subgroup `U` of
`Δ = GeomProP K F p`, the pushforward `ℤ_p[Δ/U] → ℤ_p` induces an isomorphism on `H²`.
Under Shapiro it is corestriction `H²(U, ℤ_p) → H²(Δ, ℤ_p)` (draft §5, splitglobal.tex
l.157–159, "on the last term of (eq:metrogeo) pushforward to level zero is an isomorphism, by
geometric trace").

**Standard result** (SG, #702). `Δ` is the pro-`p` completion of the fundamental group of a
compact surface of genus `g ≥ 1`, a Poincaré duality group of dimension `2`, and so is `U`. In
the top degree corestriction is dual to restriction on `H⁰` with dualizing coefficients, which
is an isomorphism. Geometrically it is the trace `H²(C_{n,K̄}, ℤ_p) → H²(X_{K̄}, ℤ_p)` for the
cover of degree `[Δ:U]`. J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*,
2nd ed., Springer, 2008, Proposition 3.7.6 and Theorem 3.9.4 (Demuškin groups); J. S. Milne,
*Étale Cohomology*, Princeton, 1980, Chapter VI, Theorem 11.1 and Lemma 11.4. -/
theorem bijective_sum_two [CharZero F] (hF : IsCurveFunctionField K F) (hg : 1 ≤ genus K F)
    (U : Subgroup (GeomProP K F p)) (hU : IsOpen (U : Set (GeomProP K F p))) [U.FiniteIndex] :
    Function.Bijective (ContinuousCohomology.map (ContinuousMonoidHom.id _)
      (X := permRep ℤ_[p] ℤ_[p] U) (permRep.sum U) 2) := by
  exact bijective_sum_two_of_finite U hU (card_H2_zmod p hF hg)
    (fun n ↦ bijective_sum_two_zmod p hF hg n U hU)

/-- **`H²` of a pro-`p` surface group is `ℤ_p(−1)`**: for the curve `X` with function field `F`,
`H²(Δ, ℤ_p) ≅ ℤ_p`, and `y ∈ π₁(X)` acts by `χ(y)⁻¹`, where `χ` is the `p`-adic cyclotomic
character of `K̄ = Kbar K F` (draft §5, splitglobal.tex l.137–140, the last term of
(eq:metrogeo) before the twist).

**Standard result** (SG, #702). By the comparison of the cohomology of `Δ` with étale
cohomology for `p`-primary coefficients, `H²(Δ, ℤ/p^m) = H²(X_{K̄}, ℤ/p^m)`, and
`H²(X_{K̄}, μ_{p^m}) = ℤ/p^m` by the degree, compatibly with the Galois action. J. S. Milne,
*Étale Cohomology*, Princeton, 1980, Chapter V, Corollary 2.2 and Chapter VI, Theorem 11.1;
A. Grothendieck, SGA 1, Exposé X, Corollaire 3.10 (the fundamental group of a curve is the
completion of a surface group); for the comparison with `p`-primary coefficients, curves are
`K(π, 1)` spaces (M. Artin, SGA 4, Exposé XI, §4). -/
theorem exists_H2_equiv [CharZero F] (hF : IsCurveFunctionField K F) (hg : 1 ≤ genus K F) :
    ∃ e : continuousCohomology 2 (trivialRep ℤ_[p] ℤ_[p] (GeomProP K F p)) ≃ₗ[ℤ_[p]] ℤ_[p],
      ∀ (y : Pi1 K F) (c : continuousCohomology 2 (trivialRep ℤ_[p] ℤ_[p] (GeomProP K F p))),
        e ((autCohomAction ℤ_[p] ℤ_[p] (conjAut K F p y) 2).hom c) =
          ((cyclotomicCharacter (Kbar K F) p
            ((pi1Res K F y : Kbar K F ≃ₐ[K] Kbar K F) : Kbar K F ≃+* Kbar K F))⁻¹ : ℤ_[p]ˣ) *
            e c := by
  let D := GeomProP K F p
  let π := fun n ↦ reduceCohomology (trivialReduction D p n) 2
  let t := fun n ↦ (TauCeti.ContinuousCohomology.coeffMap
    (zmodTrivialTransition D p n) 2).hom.toLinearMap.toAddMonoidHom
  have hc := card_H2_zmod p hF hg
  have hlim := isCohomologyLimit_trivial hc
  choose e he using exists_H2_equiv_zmod p hF hg
  obtain ⟨E⟩ := nonempty_linearEquiv_padicInt_of_tower π t hlim.compatible hlim.joint
    hlim.lift (fun n ↦ (zmodTrivialTransition_surjective_one_two p
      (Fact.out : p.Prime).ne_zero hc n).2) e
  refine ⟨E, fun y c ↦ ?_⟩
  let a : ℤ_[p] := ((cyclotomicCharacter (Kbar K F) p
    ((pi1Res K F y : Kbar K F ≃ₐ[K] Kbar K F) : Kbar K F ≃+* Kbar K F))⁻¹ : ℤ_[p]ˣ)
  change E _ = a * E c
  rw [← smul_eq_mul, ← map_smul]
  apply congrArg E
  apply hlim.joint
  funext n
  apply (e n).injective
  change e n (π n (autCohomAction ℤ_[p] ℤ_[p] (conjAut K F p y) 2 c)) = e n (π n (a • c))
  rw [zmodPow_reduce_smul]
  exact (congrArg (e n) (reduce_autCohomAction p (conjAut K F p y) n c).symm).trans
    (he n y (π n c))

end Curve

end SectionConjecture

end
