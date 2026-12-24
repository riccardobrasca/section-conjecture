import SectionConjecture.Standard.EulerSequence
import SectionConjecture.Standard.PrimePowerTransitions
import SectionConjecture.Ported.TauCeti.LocalCohomology.Transport
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.TrivialFp
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Devissage

/-! # The truncated Euler inequality over a pro-`p` group
Used for the geometric trace in draft §5, splitglobal.tex l.137–159. -/

noncomputable section
namespace SectionConjecture.Standard
open CategoryTheory ContRepresentation TauCeti TauCeti.ContCohomology TauCeti.ContinuousCohomology

-- The same trivial action as in the coefficient transitions.
attribute [local instance] instDistribMulActionZMod_sectionConjecture
  instContinuousSMulZMod_sectionConjecture

private theorem euler_le_of_ends (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ r mA mC : ℕ)
    (ha : a₀ * a₂ * mA ≤ a₁) (hc : c₀ * c₂ * mC ≤ c₁) (hr : r ≤ c₂)
    (hseq : a₀ * c₀ * b₁ * a₂ * r = b₀ * a₁ * c₁ * b₂) (hpos : 0 < a₀ * a₂ * (c₀ * c₂)) :
    b₀ * b₂ * (mA * mC) ≤ b₁ := by
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc a₀ * a₂ * (c₀ * c₂) * (b₀ * b₂ * (mA * mC))
      = b₀ * b₂ * ((a₀ * a₂ * mA) * (c₀ * c₂ * mC)) := by ring
    _ ≤ b₀ * b₂ * (a₁ * c₁) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hc)
    _ = a₀ * c₀ * b₁ * a₂ * r := by rw [hseq]; ring
    _ ≤ a₀ * c₀ * b₁ * a₂ * c₂ := Nat.mul_le_mul_left _ hr
    _ = a₀ * a₂ * (c₀ * c₂) * b₁ := by ring

private theorem last_card_le_of_euler_le (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ r mA mC : ℕ)
    (ha : a₀ * a₂ * mA ≤ a₁) (hc : c₀ * c₂ * mC ≤ c₁) (hb : b₁ ≤ b₀ * b₂ * (mA * mC))
    (hseq : a₀ * c₀ * b₁ * a₂ * r = b₀ * a₁ * c₁ * b₂) (hpos : 0 < a₀ * c₀ * b₁ * a₂) :
    c₂ ≤ r := by
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc a₀ * c₀ * b₁ * a₂ * c₂ = b₁ * (a₀ * a₂ * (c₀ * c₂)) := by ring
    _ ≤ b₀ * b₂ * (mA * mC) * (a₀ * a₂ * (c₀ * c₂)) := Nat.mul_le_mul_right _ hb
    _ = b₀ * b₂ * ((a₀ * a₂ * mA) * (c₀ * c₂ * mC)) := by ring
    _ ≤ b₀ * b₂ * (a₁ * c₁) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hc)
    _ = a₀ * c₀ * b₁ * a₂ * r := by rw [hseq]; ring

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

local notation "H[" n "," X "]" => continuousCohomology n (ofDiscreteModule ℤ G X)

/-- The cohomology of `ℤ/p` is that of any trivial module of order `p`. -/
theorem nonempty_addEquiv_trivial {p : ℕ} [Fact p.Prime] {A : Type} [AddCommGroup A]
    [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A] (hA : Nat.card A = p)
    (htriv : ∀ (g : G) (a : A), g • a = a) (n : ℕ) :
    Nonempty (continuousCohomology n (trivialRep ℤ (ZMod p) G) ≃+ H[n,A]) := by
  obtain ⟨e₁⟩ := nonempty_cohomFp_addEquiv_of_natCard_eq (p := p) (G := G) (ZMod p)
    (Nat.card_zmod p) (fun _ _ ↦ rfl) n
  obtain ⟨e₂⟩ := nonempty_cohomFp_addEquiv_of_natCard_eq (p := p) (G := G) A hA htriv n
  exact ⟨e₁.symm.trans e₂⟩

/-- Trivial-coefficient cohomology has the same order for isomorphic topological groups. -/
theorem card_trivial_of_continuousMulEquiv {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (e : H ≃ₜ* G) (N n : ℕ) :
    Nat.card (continuousCohomology n (trivialRep ℤ (ZMod N) G)) =
      Nat.card (continuousCohomology n (trivialRep ℤ (ZMod N) H)) :=
  Nat.card_congr (Equiv.ofBijective _
    (map_ofDiscreteModulePair_bijective_of_continuousMulEquiv (R := ℤ) e
      (LinearEquiv.refl ℤ (ZMod N)) (fun _ _ ↦ rfl) n))

/-- `H⁰(G, ℤ/N)` has order `N`. -/
theorem card_H0_trivial_zmod (N : ℕ) :
    Nat.card (continuousCohomology 0 (trivialRep ℤ (ZMod N) G)) = N :=
  (Nat.card_congr ((_root_.ContinuousCohomology.zeroIso
    (trivialRep ℤ (ZMod N) G)).toContinuousLinearEquiv.toEquiv.trans
      (Equiv.subtypeUnivEquiv fun _ _ ↦ rfl))).trans (Nat.card_zmod N)

variable [CompactSpace G]

/-- **The truncated Euler inequality**: if it holds for `𝔽_p`, it holds for every finite discrete
module of `p`-power order over the pro-`p` group `G`. -/
theorem truncated_euler_le {p : ℕ} [Fact p.Prime] (hG : TauCeti.IsProP p G) (d : ℕ)
    (hfin : ∀ n ≤ 2, Finite (continuousCohomology n (trivialRep ℤ (ZMod p) G)))
    (hbase : Nat.card (continuousCohomology 0 (trivialRep ℤ (ZMod p) G)) *
        Nat.card (continuousCohomology 2 (trivialRep ℤ (ZMod p) G)) * p ^ d ≤
      Nat.card (continuousCohomology 1 (trivialRep ℤ (ZMod p) G)))
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
    [ContinuousSMul G M] [Finite M] (hM : ∃ k, Nat.card M = p ^ k) :
    (∀ n ≤ 2, Finite H[n,M]) ∧
      Nat.card H[0,M] * Nat.card H[2,M] * Nat.card M ^ d ≤ Nat.card H[1,M] := by
  obtain ⟨k, hk⟩ := hM
  refine hG.finite_pPrimary_induction
    (motive := fun M _ _ _ _ _ ↦ (∀ n ≤ 2, Finite H[n,M]) ∧
      Nat.card H[0,M] * Nat.card H[2,M] * Nat.card M ^ d ≤ Nat.card H[1,M])
    ?_ ?_ ?_ M (isPPrimaryTorsion_of_natCard_eq_pow hk)
  · intro A _ _ _ _ _ _
    have (n : ℕ) : Subsingleton H[n,A] :=
      subsingleton_continuousCohomology_ofDiscreteModule_of_subsingleton A n
    refine ⟨fun n _ ↦ inferInstance, ?_⟩
    simp only [Nat.card_unique, one_pow, mul_one, le_refl]
  · intro A _ _ _ _ _ _ hA htriv
    let e (n : ℕ) := (nonempty_addEquiv_trivial hA htriv n).some
    have hcA (n : ℕ) : Nat.card H[n,A] =
        Nat.card (continuousCohomology n (trivialRep ℤ (ZMod p) G)) :=
      (Nat.card_congr (e n).toEquiv).symm
    have hfinA : ∀ n ≤ 2, Finite H[n,A] := fun n hn ↦ by
      have := hfin n hn
      exact Finite.of_equiv _ (e n).toEquiv
    have hleA : Nat.card H[0,A] * Nat.card H[2,A] * Nat.card A ^ d ≤ Nat.card H[1,A] := by
      rw [hcA 0, hcA 1, hcA 2, hA]; exact hbase
    exact ⟨hfinA, hleA⟩
  · intro A B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E _ _ _ _ _ hA hC
    obtain ⟨hfinA, hleA⟩ := hA
    obtain ⟨hfinC, hleC⟩ := hC
    let fi (n : ℕ) := (coeffMap (ofDiscreteModuleMap E.incl.toIntLinearMap
      E.incl_equivariant) n).hom.toLinearMap.toAddMonoidHom
    let fp (n : ℕ) := (coeffMap (ofDiscreteModuleMap E.proj.toIntLinearMap
      E.proj_equivariant) n).hom.toLinearMap.toAddMonoidHom
    have hfinB : ∀ n ≤ 2, Finite H[n,B] := fun n hn ↦ by
      have := hfinA n hn
      have := hfinC n hn
      have he : Function.Exact (fi n) (fp n) := E.longExact_exact₂ n
      apply (AddMonoidHom.finite_iff_finite_ker_range (fp n)).mpr
      rw [he.addMonoidHom_ker_eq]
      exact ⟨Finite.of_surjective _ (AddMonoidHom.rangeRestrict_surjective (fi n)), inferInstance⟩
    have := hfinA 0 (by decide)
    have := hfinA 2 (by decide)
    have := hfinC 0 (by decide)
    have := hfinC 2 (by decide)
    refine ⟨hfinB, ?_⟩
    rw [card_of_discreteShortExact E, mul_pow]
    exact euler_le_of_ends _ _ _ _ _ _ _ _ _ _ _ _ hleA hleC
      (Nat.card_le_card_of_injective (fp 2).range.subtype Subtype.val_injective)
      (card_sequence_two_image E)
      (Nat.mul_pos (Nat.mul_pos Nat.card_pos Nat.card_pos)
        (Nat.mul_pos Nat.card_pos Nat.card_pos))

/-- If the middle term satisfies the opposite inequality, the sequence is right exact on `H²`. -/
theorem surjective_coeffMap_two_of_euler_le {p : ℕ} [Fact p.Prime] (hG : TauCeti.IsProP p G)
    (d : ℕ) (hfin : ∀ n ≤ 2, Finite (continuousCohomology n (trivialRep ℤ (ZMod p) G)))
    (hbase : Nat.card (continuousCohomology 0 (trivialRep ℤ (ZMod p) G)) *
        Nat.card (continuousCohomology 2 (trivialRep ℤ (ZMod p) G)) * p ^ d ≤
      Nat.card (continuousCohomology 1 (trivialRep ℤ (ZMod p) G)))
    {A B C : Type}
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
    [ContinuousSMul G A] [Finite A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
    [ContinuousSMul G B] [Finite B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
    [ContinuousSMul G C] [Finite C]
    (S : DiscreteShortExact G A B C) (hB : ∃ k, Nat.card B = p ^ k)
    (hle : Nat.card H[1,B] ≤ Nat.card H[0,B] * Nat.card H[2,B] * Nat.card B ^ d) :
    Function.Surjective
      (coeffMap (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant) 2) := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, hk⟩ := hB
  have hmul := card_of_discreteShortExact S
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hp).mp
    (show Nat.card A ∣ p ^ k from ⟨Nat.card C, by rw [← hk, hmul]⟩)
  obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow hp).mp
    (show Nat.card C ∣ p ^ k from ⟨Nat.card A, by rw [← hk, hmul, mul_comm]⟩)
  obtain ⟨hfA, hA⟩ := truncated_euler_le hG d hfin hbase A ⟨a, ha⟩
  obtain ⟨hfB, -⟩ := truncated_euler_le hG d hfin hbase B ⟨k, hk⟩
  obtain ⟨hfC, hC⟩ := truncated_euler_le hG d hfin hbase C ⟨c, hc⟩
  let fp := (coeffMap (ofDiscreteModuleMap S.proj.toIntLinearMap
    S.proj_equivariant) 2).hom.toLinearMap.toAddMonoidHom
  have := hfA 0 (by decide)
  have := hfA 2 (by decide)
  have := hfB 1 (by decide)
  have := hfC 0 (by decide)
  have := hfC 2 (by decide)
  rw [hmul, mul_pow] at hle
  have hr : Nat.card H[2,C] ≤ Nat.card fp.range :=
    last_card_le_of_euler_le _ _ _ _ _ _ _ _ _ _ _ _ hA hC hle (card_sequence_two_image S)
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos Nat.card_pos Nat.card_pos) Nat.card_pos)
        Nat.card_pos)
  have hcard : Nat.card fp.range = Nat.card H[2,C] :=
    le_antisymm (Nat.card_le_card_of_injective fp.range.subtype Subtype.val_injective) hr
  have hsurj : Function.Surjective (fp.range.subtype : fp.range → H[2,C]) :=
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, hcard⟩).surjective
  have h := hsurj.comp (AddMonoidHom.rangeRestrict_surjective fp)
  exact h

omit [CompactSpace G]

/-- The module of `permRep ℤ (ZMod N) U`, as a synonym, so that instance search does not find
the pointwise action on functions. -/
def PermMod (U : Subgroup G) (N : ℕ) : Type := G ⧸ U → ZMod N

namespace PermMod
variable (U : Subgroup G) (N : ℕ)

instance : AddCommGroup (PermMod U N) := inferInstanceAs (AddCommGroup (G ⧸ U → ZMod N))
instance : TopologicalSpace (PermMod U N) := inferInstanceAs (TopologicalSpace (G ⧸ U → ZMod N))
instance [U.FiniteIndex] : DiscreteTopology (PermMod U N) :=
  inferInstanceAs (DiscreteTopology (G ⧸ U → ZMod N))
instance [U.FiniteIndex] [NeZero N] : Finite (PermMod U N) :=
  inferInstanceAs (Finite (G ⧸ U → ZMod N))
instance : DistribMulAction G (PermMod U N) where
  smul g φ := fun x ↦ φ (g⁻¹ • x)
  one_smul φ := funext fun x ↦ by
    change φ ((1 : G)⁻¹ • x) = φ x
    rw [inv_one, one_smul]
  mul_smul g h φ := funext fun x ↦ by
    change φ ((g * h)⁻¹ • x) = φ (h⁻¹ • g⁻¹ • x)
    rw [mul_inv_rev, mul_smul]
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

end PermMod

variable [CompactSpace G]

/-- **The trace on `H²` from the counts** (draft §5, splitglobal.tex l.157–159). -/
theorem bijective_sum_two_of_counts {p : ℕ} [Fact p.Prime] (hG : TauCeti.IsProP p G) (d : ℕ)
    (hfin : ∀ n ≤ 2, Finite (continuousCohomology n (trivialRep ℤ (ZMod p) G)))
    (hbase : Nat.card (continuousCohomology 0 (trivialRep ℤ (ZMod p) G)) *
        Nat.card (continuousCohomology 2 (trivialRep ℤ (ZMod p) G)) * p ^ d ≤
      Nat.card (continuousCohomology 1 (trivialRep ℤ (ZMod p) G)))
    (m : ℕ) (U : Subgroup G) [U.FiniteIndex] (hU : IsOpen (U : Set G))
    (hle : Nat.card (continuousCohomology 1 (permRep ℤ (ZMod (p ^ m)) U)) ≤
      Nat.card (continuousCohomology 0 (permRep ℤ (ZMod (p ^ m)) U)) *
        Nat.card (continuousCohomology 2 (permRep ℤ (ZMod (p ^ m)) U)) *
          ((p ^ m) ^ U.index) ^ d)
    (h2 : Nat.card (continuousCohomology 2 (permRep ℤ (ZMod (p ^ m)) U)) =
      Nat.card (continuousCohomology 2 (trivialRep ℤ (ZMod (p ^ m)) G))) :
    Function.Bijective (coeffMap (permRep.sum (R := ℤ) (A := ZMod (p ^ m)) U) 2) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have : ContinuousSMul G (PermMod U (p ^ m)) := ⟨continuous_zmodPerm_action U hU p m⟩
  let σ : PermMod U (p ^ m) →+ ZMod (p ^ m) :=
    (permRep.sum (R := ℤ) (A := ZMod (p ^ m)) U).hom.toContinuousLinearMap.toLinearMap.toAddMonoidHom
  have hσ (g : G) (φ : PermMod U (p ^ m)) : σ (g • φ) = g • σ φ :=
    TopRep.hom_comm_apply (permRep.sum (R := ℤ) (A := ZMod (p ^ m)) U) g φ
  have hsurj : Function.Surjective σ := fun a ↦ by
    classical
    let := Fintype.ofFinite (G ⧸ U)
    refine ⟨(Pi.single ((1 : G) : G ⧸ U) a : G ⧸ U → ZMod (p ^ m)), ?_⟩
    change (∑ x : G ⧸ U, ContinuousLinearMap.proj (R := ℤ)
      (φ := fun _ : G ⧸ U ↦ ZMod (p ^ m)) x)
        (Pi.single ((1 : G) : G ⧸ U) a : G ⧸ U → ZMod (p ^ m)) = a
    simp [sum_apply, Pi.single_apply]
  let N : AddSubgroup (PermMod U (p ^ m)) := σ.ker
  have hN : ∀ g : G, ∀ x ∈ N, g • x ∈ N := fun g x hx ↦ by
    change σ (g • x) = 0
    rw [hσ, show σ x = 0 from hx, smul_zero]
  let := N.restrictDistribMulAction hN
  have : ContinuousSMul G N := N.restrictDistribMulAction_continuousSMul hN
  let S : DiscreteShortExact G N (PermMod U (p ^ m)) (ZMod (p ^ m)) :=
    { incl := N.subtype
      proj := σ
      incl_equivariant := N.restrictDistribMulAction_coe_smul hN
      proj_equivariant := hσ
      incl_injective := N.subtype_injective
      proj_surjective := hsurj
      exact := fun x ↦ ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩ }
  have hcardB : Nat.card (PermMod U (p ^ m)) = (p ^ m) ^ U.index := by
    change Nat.card (G ⧸ U → ZMod (p ^ m)) = _
    rw [Nat.card_fun, Nat.card_zmod]
    rfl
  have hB : ∃ k, Nat.card (PermMod U (p ^ m)) = p ^ k :=
    ⟨m * U.index, by rw [hcardB, pow_mul]⟩
  have hs := surjective_coeffMap_two_of_euler_le hG d hfin hbase S hB
    (by rw [hcardB]; exact hle)
  have ht : ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant =
      permRep.sum (R := ℤ) (A := ZMod (p ^ m)) U := by
    apply TopRep.hom_ext
    apply DFunLike.ext
    intro φ
    rfl
  have hs' : Function.Surjective
      (coeffMap (permRep.sum (R := ℤ) (A := ZMod (p ^ m)) U) 2) := by
    rw [← ht]; exact hs
  have : Finite (continuousCohomology 2 (permRep ℤ (ZMod (p ^ m)) U)) :=
    (truncated_euler_le hG d hfin hbase (PermMod U (p ^ m)) hB).1 2 le_rfl
  have : Finite (continuousCohomology 2 (trivialRep ℤ (ZMod (p ^ m)) G)) :=
    (truncated_euler_le hG d hfin hbase (ZMod (p ^ m)) ⟨m, Nat.card_zmod _⟩).1 2 le_rfl
  exact (Nat.bijective_iff_surjective_and_card _).mpr ⟨hs', h2⟩

end SectionConjecture.Standard
end
