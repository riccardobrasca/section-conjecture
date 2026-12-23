import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import SectionConjecture.PartI.OmissionLevel
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension

/-!
# Scheme geometry for omission levels

The finite projection of the product of covers in draft Theorem 7.5 gives
closedness, discrete fibers, and the required dimension bounds. A closed
map to the abelian factor bounds the dimension of each image locus.
-/

namespace SectionConjecture.PartI

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order Set Topology TopologicalSpace SAV AV

private theorem topologicalKrullDim_eq_krullDim_scheme (X : Scheme) :
    topologicalKrullDim X = Order.krullDim X :=
  Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints

/-- A locally quasi-finite morphism cannot increase the dimension of its source
beyond that of its target. Its discrete fibers separate distinct specializations. -/
theorem topologicalKrullDim_le_of_locallyQuasiFinite {X Y : Scheme} (π : Y ⟶ X)
    [LocallyQuasiFinite π] : topologicalKrullDim Y ≤ topologicalKrullDim X := by
  have hπ : StrictMono π := by
    intro a b hab
    have hab' : π a ≤ π b := π.continuous.specialization_monotone hab.le
    refine lt_of_le_not_ge hab' fun hba ↦ ?_
    have he : π a = π b := (Specializes.antisymm hba hab').eq
    let S := π ⁻¹' ({π b} : Set X)
    let : DiscreteTopology S :=
      isDiscrete_iff_discreteTopology.mp (π.isDiscrete_preimage_singleton (π b))
    let a' : S := ⟨a, he⟩
    let b' : S := ⟨b, rfl⟩
    have hs : b' ⤳ a' := (subtype_specializes_iff b' a').mpr hab.le
    exact hab.ne (congrArg Subtype.val hs.eq.symm)
  rw [topologicalKrullDim_eq_krullDim_scheme, topologicalKrullDim_eq_krullDim_scheme]
  exact Order.krullDim_le_of_strictMono π hπ

private theorem length_le_height_of_lift_specialization {α β : Type*} [Preorder α] [Preorder β]
    (f : α → β) (hm : Monotone f) (hf : ∀ a b, b ≤ f a → ∃ a', a' ≤ a ∧ f a' = b)
    (p : LTSeries β) (a : α) (ha : p.last = f a) :
    p.length ≤ Order.height a := by
  generalize hn : p.length = n
  induction n using Nat.strong_induction_on generalizing p a with
  | h n ih =>
    by_cases h0 : p.length = 0
    · have hzero : n = 0 := hn.symm.trans h0
      simp [hzero]
    have hp : p.eraseLast.last < p.last := p.eraseLast_last_rel_last h0
    obtain ⟨z, hza, hz⟩ := hf a p.eraseLast.last (ha ▸ hp.le)
    have hlt : z < a := lt_of_le_not_ge hza fun haz ↦ by
      have h := hm haz
      rw [← ha, hz] at h
      exact hp.not_ge h
    have hs : p.eraseLast.length < n := by
      change p.length - 1 < n
      omega
    have htail := ih p.eraseLast.length hs p.eraseLast z hz.symm rfl
    have hlen : n = p.eraseLast.length + 1 := by
      change n = p.length - 1 + 1
      omega
    rw [hlen, Nat.cast_add, Nat.cast_one]
    exact (add_le_add_left htail 1).trans (Order.height_add_one_le hlt)

private theorem topologicalKrullDim_closure_singleton_eq_height {X : Scheme} (x : X) :
    topologicalKrullDim (closure ({x} : Set X)) = (Order.height x : WithBot ℕ∞) := by
  let S := closure ({x} : Set X)
  let : QuasiSober S := (show IsClosed S from isClosed_closure).isClosedEmbedding_subtypeVal.quasiSober
  let e : @OrderIso S (Set.Iic x) (specializationOrder S).toLE inferInstance :=
    { toFun := fun z ↦ ⟨z, specializes_iff_mem_closure.mpr z.property⟩
      invFun := fun z ↦ ⟨z, specializes_iff_mem_closure.mp z.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro a b
        change b.val ⤳ a.val ↔ b ⤳ a
        exact (subtype_specializes_iff b a).symm }
  let e' : IrreducibleCloseds S ≃o Set.Iic x :=
    { toEquiv := (irreducibleSetEquivPoints (α := S)).toEquiv.trans e.toEquiv
      map_rel_iff' := by
        intro a b
        exact e.map_rel_iff.trans (irreducibleSetEquivPoints (α := S)).map_rel_iff }
  exact (Order.krullDim_eq_of_orderIso e').trans (Order.height_eq_krullDim_Iic x).symm

/-- A closed map of schemes bounds the dimension of the closure of a point's
image by the dimension of the source. -/
theorem topologicalKrullDim_closure_singleton_le_of_closed {Y X : Scheme} (f : Y ⟶ X)
    (hf : IsClosedMap f) (y : Y) :
    topologicalKrullDim (closure ({f y} : Set X)) ≤ topologicalKrullDim Y := by
  rw [topologicalKrullDim_closure_singleton_eq_height, topologicalKrullDim_eq_krullDim_scheme]
  refine (WithBot.coe_le_coe.mpr (Order.height_le fun p hp ↦ ?_)).trans
    (Order.height_le_krullDim y)
  refine length_le_height_of_lift_specialization f f.continuous.specialization_monotone
    (fun a b hab ↦ ?_) p y hp
  obtain ⟨z, hz, he⟩ := hf.specializingMap.closure_singleton_subset a
    (specializes_iff_mem_closure.mp hab)
  exact ⟨z, specializes_iff_mem_closure.mpr hz, he⟩

private theorem exists_dim_eq_natCast_of_nonempty_le (S : Type*) [TopologicalSpace S] [Nonempty S]
    {d : ℕ} (h : topologicalKrullDim S ≤ d) :
    ∃ e : ℕ, topologicalKrullDim S = (e : WithBot ℕ∞) ∧ e ≤ d := by
  have hn : Nonempty (IrreducibleCloseds S) := by
    obtain ⟨s⟩ := ‹Nonempty S›
    exact ⟨⟨closure {s}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  have h0 : topologicalKrullDim S ≠ ⊥ := Order.krullDim_ne_bot_iff.mpr hn
  obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp h0
  rw [← he] at h ⊢
  have he' : e ≤ d := WithBot.coe_le_coe.mp h
  obtain ⟨n, hn'⟩ := ENat.ne_top_iff_exists.mp (he'.trans_lt (ENat.natCast_lt_top d)).ne
  rw [← hn'] at he' ⊢
  exact ⟨n, rfl, ENat.natCast_le_natCast.mp he'⟩

/-- The dimension of a product of two schemes locally of finite type over a
field is bounded by the sum of their dimension bounds. -/
theorem topologicalKrullDim_prod_over_field_le {k : Type} [Field k]
    (X Y : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    {d e : ℕ} (hX : topologicalKrullDim X.left ≤ d) (hY : topologicalKrullDim Y.left ≤ e) :
    topologicalKrullDim (X ⨯ Y).left ≤ ((d + e : ℕ) : WithBot ℕ∞) := by
  let : TauCeti.AlgebraicGeometry.RelativeDimensionLE d X.hom :=
    (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field X.hom).mpr hX
  let : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  let : IsLocallyNoetherian (pullback X.hom Y.hom) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd X.hom Y.hom)
  rw [(Over.prodLeftIsoPullback X Y).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq,
    Nat.cast_add, add_comm (d : WithBot ℕ∞)]
  refine (TauCeti.AlgebraicGeometry.topologicalKrullDim_le_add_of_relativeDimensionLE
    (d := d) (pullback.snd X.hom Y.hom)).trans ?_
  gcongr

/-- The product of `n` schemes of dimension at most one locally of finite
type over a field is locally of finite type and has dimension at most `n`. -/
theorem locallyOfFiniteType_and_topologicalKrullDim_finProduct_le {k : Type} [Field k]
    {n : ℕ} (X : Fin n → Over (Spec (.of k)))
    (hft : ∀ i, LocallyOfFiniteType (X i).hom)
    (hd : ∀ i, topologicalKrullDim (X i).left ≤ 1) :
    LocallyOfFiniteType (∏ᶜ X).hom ∧ topologicalKrullDim (∏ᶜ X).left ≤ n := by
  induction n with
  | zero =>
    have hT : IsTerminal (∏ᶜ X) :=
      IsTerminal.ofUniqueHom (fun _ ↦ Pi.lift fun i ↦ Fin.elim0 i) fun _ _ ↦
        Pi.hom_ext _ _ fun i ↦ Fin.elim0 i
    let i := hT.uniqueUpToIso (Over.mkIdTerminal (X := Spec (.of k)))
    let e : (∏ᶜ X).left ≅ Spec (.of k) := (Over.forget _).mapIso i
    constructor
    · have h : e.hom = (∏ᶜ X).hom := Over.mkIdTerminal_from_left _
      rw [← h]
      infer_instance
    · rw [e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
      change topologicalKrullDim (PrimeSpectrum k) ≤ (0 : ℕ)
      rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field,
        Nat.cast_zero]
  | succ n ih =>
    let T : Fin n → Over (Spec (.of k)) := fun i ↦ X i.succ
    obtain ⟨hftT, hdT⟩ := ih T (fun i ↦ hft i.succ) fun i ↦ hd i.succ
    let : LocallyOfFiniteType (∏ᶜ T).hom := hftT
    let : LocallyOfFiniteType (X 0).hom := hft 0
    let i : ∏ᶜ X ≅ X 0 ⨯ ∏ᶜ T :=
      (productIsProduct X).conePointUniqueUpToIso <|
        extendFanIsLimit X (productIsProduct T) (prodIsProd _ _)
    let e : (∏ᶜ X).left ≅ (X 0 ⨯ ∏ᶜ T).left := (Over.forget _).mapIso i
    constructor
    · let j := Over.prodLeftIsoPullback (X 0) (∏ᶜ T)
      have hcomp : j.hom ≫ pullback.snd _ _ ≫ (∏ᶜ T).hom = (X 0 ⨯ ∏ᶜ T).hom := by
        rw [← Category.assoc, Over.prodLeftIsoPullback_hom_snd, Over.w]
      have h : e.hom ≫ (X 0 ⨯ ∏ᶜ T).hom = (∏ᶜ X).hom := Over.w i.hom
      rw [← h, ← hcomp]
      infer_instance
    · rw [e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
      have hn := topologicalKrullDim_prod_over_field_le _ _ (hd 0) hdT
      exact hn.trans_eq (congrArg (fun m : ℕ ↦ (m : WithBot ℕ∞)) (Nat.add_comm 1 n))

/-- The product of a finite family of schemes of dimension at most one
locally of finite type over a field has dimension at most the size of the family. -/
theorem topologicalKrullDim_pi_over_field_le {k ι : Type} [Field k] [Fintype ι]
    (X : ι → Over (Spec (.of k))) (hft : ∀ i, LocallyOfFiniteType (X i).hom)
    (hd : ∀ i, topologicalKrullDim (X i).left ≤ 1) :
    topologicalKrullDim (∏ᶜ X).left ≤ Fintype.card ι := by
  let e := (Fintype.equivFin ι).symm
  let i : (∏ᶜ (X ∘ e)).left ≅ (∏ᶜ X).left := (Over.forget _).mapIso (Pi.reindex e X)
  rw [← i.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
  exact (locallyOfFiniteType_and_topologicalKrullDim_finProduct_le (X ∘ e)
    (fun j ↦ hft (e j)) (fun j ↦ hd (e j))).2

/-- A map from a proper scheme over a base to a separated scheme over the
same base is closed. -/
theorem isClosedMap_of_proper_source_over {S : Scheme} {Y Z : Over S}
    [IsProper Y.hom] [IsSeparated Z.hom] (f : Y ⟶ Z) : IsClosedMap f.left := by
  let : IsProper (f.left ≫ Z.hom) := by
    rw [Over.w]
    infer_instance
  let : IsProper f.left := IsProper.of_comp f.left Z.hom
  exact f.left.isClosedMap

/-- A finite cover and a closed map to the abelian factor supply the geometric
fields of an omission level. The defect bound used on each image is implied
by the single inequality for `d`, a dimension bound on the base. -/
theorem OmissionLevel.of_finite_cover {X Y : Scheme} [IsNoetherian X]
    (π : Y ⟶ X) [IsFinite π] {x₀ : X} {Bad : ℕ → Set X} (b : ℕ)
    (B : AbVar (AlgebraicClosure ℚ)) (f : Y ⟶ B.sch.left) (hf : IsClosedMap f)
    {s : ℕ} (P : Fin s → B.Point (AlgebraicClosure ℚ)) (p : ℕ) [Fact p.Prime]
    [Algebra (AlgebraicClosure ℚ) (PadicAlgCl p)] (ho : Odd p) {r d : ℕ}
    (hrank : LogRankLE p P r) (hdim : topologicalKrullDim X ≤ d)
    (hdefect : ((r + 2 * d : ℕ) : WithBot ℕ∞) < B.dim)
    (hgen : ∀ y, π y = x₀ → DifferencesGenerate B (closure {f y}))
    (hpasses : ∀ n ≥ b, ∀ x ∈ Bad n ∩ closure {x₀}, ∃ y, π y = x ∧
      ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (_ : Algebra (AlgebraicClosure ℚ) (PadicAlgCl ℓ))
        (Q : B.Point (PadicAlgCl ℓ)), Odd ℓ ∧ f y = image Q ∧ LogInSpan P Q) :
    Nonempty (OmissionLevel Bad x₀) := by
  let : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace π
  let : IsNoetherian Y := { __ := LocallyOfFiniteType.isLocallyNoetherian π }
  refine ⟨{
    b := b
    Y := Y
    π := π
    continuous := π.continuous
    closedMap := π.isClosedMap
    discrete := π.isDiscrete_preimage_singleton x₀
    B := B
    f := f
    continuous_f := f.continuous
    s := s
    P := P
    p := p
    odd := ho
    r := r
    rank := hrank
    generates := hgen
    defect := ?_
    passes := hpasses }⟩
  intro y _
  have hy : Nonempty (closure ({f y} : Set B.sch.left)) := ⟨⟨f y, subset_closure (by simp)⟩⟩
  have hd := (topologicalKrullDim_closure_singleton_le_of_closed f hf y).trans
    ((topologicalKrullDim_le_of_locallyQuasiFinite π).trans hdim)
  obtain ⟨e, he, hed⟩ := exists_dim_eq_natCast_of_nonempty_le _ hd
  refine ⟨e, he, lt_of_le_of_lt ?_ hdefect⟩
  exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_left 2 hed) r

end SectionConjecture.PartI
