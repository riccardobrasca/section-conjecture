import TauCeti.GroupTheory.Index.Exact
import TauCeti.RepresentationTheory.Homological.ContCohomology.ContinuousCohomologyIso
import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence

/-!
# The Euler formula and exactness in degree two

For §5 (`lem:approx`), count the terms of the long exact cohomology sequence ending
in the image of the projection in degree two. Multiplicativity of the fixed-point
terms and the Euler identities imply that this image fills the target.
-/

namespace SectionConjecture.Standard

open CategoryTheory TauCeti TauCeti.ContCohomology TauCeti.ContinuousCohomology
open scoped BigOperators

variable {G A B C : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  [Finite A]
  [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  [ContinuousSMul G B]
  [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  [Finite C]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Finite A]
    [ContinuousSMul G B] [Finite C] in
/-- In a short exact sequence of discrete modules, orders multiply. -/
theorem card_of_discreteShortExact (S : DiscreteShortExact G A B C) :
    Nat.card B = Nat.card A * Nat.card C := by
  let eIncl : A ≃ S.incl.range := Equiv.ofBijective S.incl.rangeRestrict
    ⟨fun _ _ h ↦ S.incl_injective (congrArg Subtype.val h), AddMonoidHom.rangeRestrict_surjective _⟩
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup S.proj.ker,
    Nat.card_congr
      (QuotientAddGroup.quotientKerEquivOfSurjective S.proj S.proj_surjective).toEquiv,
    S.exact.addMonoidHom_ker_eq,
    Nat.card_congr eIncl.symm, mul_comm]

local notation "H[" n "," X "]" => continuousCohomology n (ofDiscreteModule ℤ G X)
local notation "FP[" c "," X "]" => (∏ v, Nat.card {m : X // c v • m = m})

omit [CompactSpace G] [Finite A] [ContinuousSMul G B] [Finite C] in
private theorem coeffMap_incl_zero_injective (S : DiscreteShortExact G A B C) :
    Function.Injective
      (coeffMap (ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant) 0) := by
  let eA := explicitH0IsoContinuousCohomology G A
  let eB := explicitH0IsoContinuousCohomology G B
  intro x y h
  obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso eA.hom).surjective x
  obtain ⟨b, rfl⟩ := (ConcreteCategory.bijective_of_isIso eA.hom).surjective y
  have hAB : eB.hom (explicitCoeff0 G A S.inclDistribMulActionHom a) =
      eB.hom (explicitCoeff0 G A S.inclDistribMulActionHom b) :=
    (explicitH0Iso_coeffMap G A B S.inclDistribMulActionHom a).symm.trans
      (h.trans (explicitH0Iso_coeffMap G A B S.inclDistribMulActionHom b))
  apply congrArg (fun z : H0 G A ↦ eA.hom z)
  exact Subtype.ext (S.incl_injective (congrArg Subtype.val
    ((ConcreteCategory.bijective_of_isIso eB.hom).injective hAB)))

omit [Finite A] [Finite C] in
private theorem card_sequence_two (S : DiscreteShortExact G A B C) :
    Nat.card H[0,A] * Nat.card H[0,C] * Nat.card H[1,B] * Nat.card H[2,A] *
      Nat.card (coeffMap (ofDiscreteModuleMap S.proj.toIntLinearMap
        S.proj_equivariant) 2).hom.toLinearMap.toAddMonoidHom.range =
    Nat.card H[0,B] * Nat.card H[1,A] * Nat.card H[1,C] * Nat.card H[2,B] := by
  let i := ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant
  let p := ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant
  let fi (n : ℕ) := (coeffMap i n).hom.toLinearMap.toAddMonoidHom
  let fp (n : ℕ) := (coeffMap p n).hom.toLinearMap.toAddMonoidHom
  let δ (n : ℕ) := (S.delta n).hom.toLinearMap.toAddMonoidHom
  have hi (n : ℕ) : Function.Exact (fi n) (fp n) := S.longExact_exact₂ n
  have hp (n : ℕ) : Function.Exact (fp n) (δ n) := S.longExact_exact₃ n
  have hd (n : ℕ) : Function.Exact (δ n) (fi (n + 1)) := S.longExact_exact₁ n
  have hlast : (fi 2).range = (fp 2).rangeRestrict.ker := by
    rw [AddMonoidHom.ker_rangeRestrict]
    exact (hi 2).addMonoidHom_ker_eq.symm
  exact AddMonoidHom.card_mul_card_mul_card_mul_card_mul_card_of_exact
    (fi 0) (fp 0) (δ 0) (fi 1) (fp 1) (δ 1) (fi 2) (fp 2).rangeRestrict
    (coeffMap_incl_zero_injective S)
    (hi 0).addMonoidHom_ker_eq.symm (hp 0).addMonoidHom_ker_eq.symm
    (hd 0).addMonoidHom_ker_eq.symm (hi 1).addMonoidHom_ker_eq.symm
    (hp 1).addMonoidHom_ker_eq.symm (hd 1).addMonoidHom_ker_eq.symm hlast
    (AddMonoidHom.rangeRestrict_surjective _)

omit [Finite A] [Finite C] in
/-- The order identity for the long exact sequence through the image in degree two.
The last map need not be surjective. -/
theorem card_sequence_two_image (S : DiscreteShortExact G A B C) :
    Nat.card H[0,A] * Nat.card H[0,C] * Nat.card H[1,B] * Nat.card H[2,A] *
      Nat.card (coeffMap (ofDiscreteModuleMap S.proj.toIntLinearMap
        S.proj_equivariant) 2).hom.toLinearMap.toAddMonoidHom.range =
    Nat.card H[0,B] * Nat.card H[1,A] * Nat.card H[1,C] * Nat.card H[2,B] :=
  card_sequence_two S

private theorem last_card_eq_of_euler (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ r fA fC mA mC : ℕ)
    (ha : a₁ * fA = a₀ * a₂ * mA) (hb : b₁ * (fA * fC) = b₀ * b₂ * (mA * mC))
    (hc : c₁ * fC = c₀ * c₂ * mC) (hseq : a₀ * c₀ * b₁ * a₂ * r = b₀ * a₁ * c₁ * b₂)
    (hpos : 0 < (a₀ * c₀ * b₁ * a₂) * (mA * mC)) : r = c₂ := by
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc
    (a₀ * c₀ * b₁ * a₂) * (mA * mC) * r = (a₀ * c₀ * b₁ * a₂ * r) * (mA * mC) := by ring
    _ = (b₀ * a₁ * c₁ * b₂) * (mA * mC) := by rw [hseq]
    _ = (b₀ * b₂ * (mA * mC)) * (a₁ * c₁) := by ring
    _ = (b₁ * (fA * fC)) * (a₁ * c₁) := by rw [hb]
    _ = b₁ * (a₁ * fA) * (c₁ * fC) := by ring
    _ = b₁ * (a₀ * a₂ * mA) * (c₀ * c₂ * mC) := by rw [ha, hc]
    _ = (a₀ * c₀ * b₁ * a₂) * (mA * mC) * c₂ := by ring

/-- The three-term Euler formula for each member of a short exact sequence, with
multiplicative fixed-point orders, forces the sequence to be right exact on `H²`.
Compare the degree-zero to degree-two part of the long exact sequence with the
three Euler identities, ending the alternating product at the image in `H²(G, C)`. -/
theorem surjective_continuousCohomology_two_of_euler (S : DiscreteShortExact G A B C)
    {ι : Type*} [Fintype ι] (c : ι → G) (d : ℕ)
    (hfinA : ∀ n ≤ 2, Finite H[n,A]) (hfinB : ∀ n ≤ 2, Finite H[n,B])
    (hfinC : ∀ n ≤ 2, Finite H[n,C])
    (hEulerA : Nat.card H[1,A] * FP[c,A] = Nat.card H[0,A] * Nat.card H[2,A] * Nat.card A ^ d)
    (hEulerB : Nat.card H[1,B] * FP[c,B] = Nat.card H[0,B] * Nat.card H[2,B] * Nat.card B ^ d)
    (hEulerC : Nat.card H[1,C] * FP[c,C] = Nat.card H[0,C] * Nat.card H[2,C] * Nat.card C ^ d)
    (hfixed : ∀ v, Nat.card {m : B // c v • m = m} =
      Nat.card {m : A // c v • m = m} * Nat.card {m : C // c v • m = m}) :
    Function.Surjective
      (coeffMap (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant) 2) := by
  let fp (n : ℕ) := (coeffMap (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant)
    n).hom.toLinearMap.toAddMonoidHom
  have hseq := card_sequence_two S
  have hfp : FP[c,B] = FP[c,A] * FP[c,C] := by
    simp only [hfixed, Finset.prod_mul_distrib]
  rw [card_of_discreteShortExact S, mul_pow, hfp] at hEulerB
  let : Finite H[0,A] := hfinA 0 (by decide)
  let : Finite H[0,C] := hfinC 0 (by decide)
  let : Finite H[1,B] := hfinB 1 (by decide)
  let : Finite H[2,A] := hfinA 2 (by decide)
  let : Finite H[2,C] := hfinC 2 (by decide)
  have hcard : Nat.card (fp 2).range = Nat.card H[2,C] :=
    last_card_eq_of_euler _ _ _ _ _ _ _ _ _ _ _ _ _ _ hEulerA hEulerB hEulerC hseq
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos Nat.card_pos Nat.card_pos)
        Nat.card_pos) Nat.card_pos) (Nat.mul_pos (pow_pos Nat.card_pos _) (pow_pos Nat.card_pos _)))
  have hsurj : Function.Surjective ((fp 2).range.subtype : (fp 2).range → H[2,C]) :=
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, hcard⟩).surjective
  have h := hsurj.comp (AddMonoidHom.rangeRestrict_surjective (fp 2))
  exact h

private theorem boundary_card_of_order_identities
    (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ r q fA fB fC mA mC : ℕ)
    (ha : a₁ * fA = a₀ * a₂ * mA) (hc : c₁ * fC = c₀ * c₂ * mC)
    (hseq : a₀ * c₀ * b₁ * a₂ * r = b₀ * a₁ * c₁ * b₂) (hr : c₂ = q * r)
    (hpos : 0 < a₀ * c₀ * a₂ * r) (hposB : 0 < b₁) (hposQ : 0 < q) :
    b₁ * fB = b₀ * b₂ * (mA * mC) ↔ q * fB = fA * fC := by
  have hprod : b₁ * (fA * fC) = q * (b₀ * b₂ * (mA * mC)) := by
    apply Nat.eq_of_mul_eq_mul_left hpos
    calc
      (a₀ * c₀ * a₂ * r) * (b₁ * (fA * fC)) =
          (a₀ * c₀ * b₁ * a₂ * r) * (fA * fC) := by ring
      _ = (b₀ * a₁ * c₁ * b₂) * (fA * fC) := by rw [hseq]
      _ = b₀ * b₂ * (a₁ * fA) * (c₁ * fC) := by ring
      _ = b₀ * b₂ * (a₀ * a₂ * mA) * (c₀ * (q * r) * mC) := by rw [ha, hc, hr]
      _ = (a₀ * c₀ * a₂ * r) * (q * (b₀ * b₂ * (mA * mC))) := by ring
  constructor
  · intro hb
    apply Nat.eq_of_mul_eq_mul_left hposB
    rw [hprod, mul_left_comm b₁ q, hb]
  · intro h
    apply Nat.eq_of_mul_eq_mul_left hposQ
    rw [← hprod, mul_left_comm q b₁, h]

omit [Finite A] [Finite C] in
/-- Given the endpoint Euler formulas, the middle Euler formula is equivalent to an
order identity measuring the image of the degree-two connecting map. -/
theorem euler_two_iff_boundary_card (S : DiscreteShortExact G A B C)
    {ι : Type*} [Fintype ι] (c : ι → G) (d : ℕ)
    (hfinA : ∀ n ≤ 2, Finite H[n,A]) (hfinB : ∀ n ≤ 2, Finite H[n,B])
    (hfinC : ∀ n ≤ 2, Finite H[n,C])
    (hEulerA : Nat.card H[1,A] * FP[c,A] = Nat.card H[0,A] * Nat.card H[2,A] * Nat.card A ^ d)
    (hEulerC : Nat.card H[1,C] * FP[c,C] = Nat.card H[0,C] * Nat.card H[2,C] * Nat.card C ^ d) :
    (Nat.card H[1,B] * FP[c,B] = Nat.card H[0,B] * Nat.card H[2,B] * Nat.card B ^ d) ↔
      Nat.card (S.delta 2).hom.toLinearMap.toAddMonoidHom.range * FP[c,B] =
        FP[c,A] * FP[c,C] := by
  let fp (n : ℕ) := (coeffMap (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant)
    n).hom.toLinearMap.toAddMonoidHom
  let δ (n : ℕ) := (S.delta n).hom.toLinearMap.toAddMonoidHom
  have hp (n : ℕ) : Function.Exact (fp n) (δ n) := S.longExact_exact₃ n
  have hseq := card_sequence_two S
  let : Finite H[0,A] := hfinA 0 (by decide)
  let : Finite H[0,C] := hfinC 0 (by decide)
  let : Finite H[1,B] := hfinB 1 (by decide)
  let : Finite H[2,A] := hfinA 2 (by decide)
  let : Finite H[2,C] := hfinC 2 (by decide)
  have heq : Nat.card (H[2,C] ⧸ (fp 2).range) = Nat.card (δ 2).range := by
    rw [(hp 2).addMonoidHom_ker_eq.symm]
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (δ 2)).toEquiv
  have hr := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (fp 2).range
  rw [heq] at hr
  have : Finite (δ 2).range := Finite.of_surjective _ (AddMonoidHom.rangeRestrict_surjective _)
  rw [card_of_discreteShortExact S, mul_pow]
  exact boundary_card_of_order_identities _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hEulerA hEulerC hseq hr
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos Nat.card_pos Nat.card_pos) Nat.card_pos) Nat.card_pos)
    Nat.card_pos Nat.card_pos

/-- The Euler formulas and multiplicativity of fixed-point orders force the
inclusion in degree three to be injective. -/
theorem injective_continuousCohomology_three_of_euler (S : DiscreteShortExact G A B C)
    {ι : Type*} [Fintype ι] (c : ι → G) (d : ℕ)
    (hfinA : ∀ n ≤ 2, Finite H[n,A]) (hfinB : ∀ n ≤ 2, Finite H[n,B])
    (hfinC : ∀ n ≤ 2, Finite H[n,C])
    (hEulerA : Nat.card H[1,A] * FP[c,A] = Nat.card H[0,A] * Nat.card H[2,A] * Nat.card A ^ d)
    (hEulerB : Nat.card H[1,B] * FP[c,B] = Nat.card H[0,B] * Nat.card H[2,B] * Nat.card B ^ d)
    (hEulerC : Nat.card H[1,C] * FP[c,C] = Nat.card H[0,C] * Nat.card H[2,C] * Nat.card C ^ d)
    (hfixed : ∀ v, Nat.card {m : B // c v • m = m} =
      Nat.card {m : A // c v • m = m} * Nat.card {m : C // c v • m = m}) :
    Function.Injective
      (coeffMap (ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant) 3) := by
  let fi := (coeffMap (ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant)
    3).hom.toLinearMap.toAddMonoidHom
  change Function.Injective fi
  refine (AddMonoidHom.ker_eq_bot_iff _).mp ?_
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨z, rfl⟩ := (S.longExact_exact₁ 2 x).mp hx
  obtain ⟨w, rfl⟩ := surjective_continuousCohomology_two_of_euler S c d
    hfinA hfinB hfinC hEulerA hEulerB hEulerC hfixed z
  exact (S.longExact_exact₃ 2 _).mpr ⟨w, rfl⟩

end SectionConjecture.Standard
