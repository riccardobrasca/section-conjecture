/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Mathlib.RepresentationTheory.Invariants
import SectionConjecture.Ported.TauCeti.Euler.H1Descent
import TauCeti.Algebra.Module.ZMod.SMulCommClass
import TauCeti.Data.ZMod.TrivialAction

/-! # Tensor comparison for first cohomology

Adapted from `TauCeti/RepresentationTheory/Homological/ContCohomology/H1/Tensor.lean`
at commit `60d20a3f9e61779462285003ca03dae654693043`.
-/

noncomputable section

namespace TauCeti

open ContCohomology
open scoped TensorProduct

attribute [local instance] trivialZModAction

local instance continuousSMulTrivialZMod {n : ℕ} {H : Type*} [Monoid H]
    [TopologicalSpace H] : ContinuousSMul H (ZMod n) := ⟨continuous_snd⟩

section Trivial

variable {p : ℕ} {H M A : Type*} [Group H] [TopologicalSpace H]
  [AddCommGroup M] [Module (ZMod p) M] [TopologicalSpace M] [DiscreteTopology M]
  [IsTopologicalAddGroup M] [DistribMulAction H M] [ContinuousSMul H M]
  [AddCommGroup A] [Module (ZMod p) A] [TopologicalSpace A] [DiscreteTopology A]
  [IsTopologicalAddGroup A] [DistribMulAction H A] [ContinuousSMul H A]

/-- Evaluation of a first-cohomology class with trivial action at a group element. -/
def h1Value (h : ∀ (g : H) (m : M), g • m = m) (g : H) : H1 H M →ₗ[ZMod p] M :=
  AddMonoidHom.toZModLinearMap p
    { toFun := fun x ↦ Multiplicative.toAdd (Additive.toMul (H1EquivOfSmulEqSelf h x) g)
      map_zero' := by rw [map_zero]; rfl
      map_add' x y := by rw [map_add]; rfl }

omit [DiscreteTopology M] in
/-- Evaluation of the class of a cocycle is the evaluation of the cocycle. -/
@[simp]
theorem h1Value_mk (h : ∀ (g : H) (m : M), g • m = m) (c : Z1 H M) (g : H) :
    h1Value (p := p) h g (c : H1 H M) = c.val g := by
  change Multiplicative.toAdd (Additive.toMul (H1EquivOfSmulEqSelf h (c : H1 H M)) g) = c.val g
  rw [H1EquivOfSmulEqSelf_mk, Z1EquivOfSmulEqSelf_apply]
  rfl

omit [DiscreteTopology M] in
/-- The evaluations determine the class when the action is trivial. -/
theorem h1Value_ext (h : ∀ (g : H) (m : M), g • m = m) {x y : H1 H M}
    (hxy : ∀ g, h1Value (p := p) h g x = h1Value (p := p) h g y) : x = y := by
  apply (H1EquivOfSmulEqSelf h).injective
  apply Additive.toMul.injective
  ext g
  exact hxy g

private def h1Coeff (hM : ∀ (g : H) (m : M), g • m = m) (hA : ∀ (g : H) (a : A), g • a = a)
    (f : M →ₗ[ZMod p] A) : H1 H M →ₗ[ZMod p] H1 H A :=
  AddMonoidHom.toZModLinearMap p (explicitCoeff1 H M
    { f.toAddMonoidHom with map_smul' g m := by rw [hM, hA] }
    continuous_of_discreteTopology)

omit [DiscreteTopology A] in
private theorem h1Value_coeff (hM : ∀ (g : H) (m : M), g • m = m)
    (hA : ∀ (g : H) (a : A), g • a = a)
    (f : M →ₗ[ZMod p] A) (x : H1 H M) (g : H) :
    h1Value (p := p) hA g (h1Coeff hM hA f x) = f (h1Value (p := p) hM g x) := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    simp only [h1Coeff, AddMonoidHom.coe_toZModLinearMap, explicitCoeff1_mk, h1Value_mk]
    rfl

private def h1TensorMap (hA : ∀ (g : H) (a : A), g • a = a) :
    H1 H (ZMod p) ⊗[ZMod p] A →ₗ[ZMod p] H1 H A :=
  TensorProduct.lift <| LinearMap.mk₂ (ZMod p)
    (fun x a ↦ h1Coeff (fun _ _ ↦ rfl) hA ((LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p).smulRight a) x)
    (fun x y a ↦ map_add (h1Coeff _ _ _) x y)
    (fun r x a ↦ map_smul (h1Coeff _ _ _) r x)
    (fun x a b ↦ h1Value_ext (p := p) hA fun g ↦ by
      simp only [h1Value_coeff, map_add, LinearMap.smulRight_apply, LinearMap.id_apply, smul_add])
    (fun r x a ↦ h1Value_ext (p := p) hA fun g ↦ by
      simp only [h1Value_coeff, map_smul, LinearMap.smulRight_apply, LinearMap.id_apply]
      exact smul_comm _ _ _)

omit [DiscreteTopology A] in
private theorem h1Value_tensorMap_tmul (hA : ∀ (g : H) (a : A), g • a = a)
    (x : H1 H (ZMod p)) (a : A) (g : H) :
    h1Value (p := p) hA g (h1TensorMap hA (x ⊗ₜ a)) = h1Value (p := p) (fun _ _ ↦ rfl) g x • a := by
  rw [h1TensorMap, TensorProduct.lift.tmul]
  exact h1Value_coeff (fun _ _ ↦ rfl) hA _ x g

/-- For a finite free discrete module with trivial action, the first cohomology
of the module identifies with the tensor product of the scalar first cohomology with the module. -/
def h1TensorEquiv (hA : ∀ (g : H) (a : A), g • a = a)
    [Module.Free (ZMod p) A] [Module.Finite (ZMod p) A] :
    H1 H (ZMod p) ⊗[ZMod p] A ≃ₗ[ZMod p] H1 H A := by
  classical
  let b := Module.Free.chooseBasis (ZMod p) A
  letI : Fintype (Module.Free.ChooseBasisIndex (ZMod p) A) := Fintype.ofFinite _
  let c i := h1Coeff hA (fun _ _ ↦ rfl) (b.coord i)
  let inv : H1 H A →ₗ[ZMod p] H1 H (ZMod p) ⊗[ZMod p] A :=
    ∑ i, (TensorProduct.mk (ZMod p) _ _).flip (b i) ∘ₗ c i
  have inv_apply (y : H1 H A) : inv y = ∑ i, c i y ⊗ₜ b i := by
    simp [inv]
  refine LinearEquiv.ofBijective (h1TensorMap hA) ⟨?_, ?_⟩
  · have hh (z) : inv (h1TensorMap hA z) = z := by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x a =>
        rw [inv_apply]
        conv_rhs => rw [← b.sum_repr a, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← TensorProduct.smul_tmul]
        apply congrArg (fun y : H1 H (ZMod p) ↦ y ⊗ₜ[ZMod p] b i)
        apply h1Value_ext (p := p) (fun _ _ ↦ rfl)
        intro g
        simp only [c, h1Value_coeff, h1Value_tensorMap_tmul, map_smul]
        exact mul_comm _ _
    exact Function.LeftInverse.injective hh
  · intro y
    refine ⟨inv y, h1Value_ext (p := p) hA fun g ↦ ?_⟩
    rw [inv_apply, map_sum, map_sum]
    simp only [c, h1Value_tensorMap_tmul, h1Value_coeff]
    exact b.sum_repr _

/-- The tensor comparison evaluates pure tensors by scalar multiplication. -/
theorem h1TensorEquiv_tmul_apply (hA : ∀ (g : H) (a : A), g • a = a)
    [Module.Free (ZMod p) A] [Module.Finite (ZMod p) A]
    (x : H1 H (ZMod p)) (a : A) (g : H) :
    h1Value (p := p) hA g (h1TensorEquiv hA (x ⊗ₜ a)) = h1Value (p := p) (fun _ _ ↦ rfl) g x • a :=
  h1Value_tensorMap_tmul hA x a g

end Trivial
universe uG uA

section TensorComparison

variable {p : ℕ} {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {N : Subgroup G} [N.Normal]
  {A : Type uA} [AddCommGroup A] [Module (ZMod p) A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [DistribMulAction G A] [ContinuousSMul G A]
  [DiscreteTopology A]

omit [DiscreteTopology A] in
/-- On evaluations, conjugation acts on the argument by inverse conjugation. -/
theorem h1Value_explicitConj1 (hN : ∀ (n : N) (a : A), (n : G) • a = a)
    (g : G) (x : H1 N A) (n : N) :
    h1Value (p := p) hN n (explicitConj1 N g x) =
      g • h1Value (p := p) hN (Subgroup.inverseConjugationHom N g n) x := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [explicitConj1_apply_eq_smul, smul_mk, h1Value_mk, h1Value_mk, cocyclesMap1_apply,
      DistribSMul.toAddMonoidHom_apply]

/-- The diagonal action on `H¹(N, ZMod p) ⊗ A`: conjugation on the character factor and the
given action on the coefficient factor. -/
noncomputable def h1TensorConj (g : G) :
    H1 N (ZMod p) ⊗[ZMod p] A →ₗ[ZMod p] H1 N (ZMod p) ⊗[ZMod p] A :=
  TensorProduct.map
    (AddMonoidHom.toZModLinearMap p (explicitConj1 (M := ZMod p) N g))
    (AddMonoidHom.toZModLinearMap p (DistribSMul.toAddMonoidHom A g))

omit [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul G A]
    [DiscreteTopology A] in
/-- The diagonal conjugation map acts on a pure tensor by conjugating the first factor and
applying the coefficient action to the second. -/
@[simp]
theorem h1TensorConj_tmul (g : G) (x : H1 N (ZMod p)) (a : A) :
    h1TensorConj g (x ⊗ₜ a) = explicitConj1 N g x ⊗ₜ (g • a) := by
  rw [h1TensorConj, TensorProduct.map_tmul, AddMonoidHom.coe_toZModLinearMap,
    AddMonoidHom.coe_toZModLinearMap, DistribSMul.toAddMonoidHom_apply]

/-- Equivariance of `h1TensorEquiv` on pure tensors. -/
theorem h1TensorEquiv_conj_tmul
    (hN : ∀ (n : N) (a : A), (n : G) • a = a) [Module.Free (ZMod p) A]
    [Module.Finite (ZMod p) A] (g : G) (x : H1 N (ZMod p)) (a : A) :
    h1TensorEquiv hN (explicitConj1 N g x ⊗ₜ (g • a)) =
      explicitConj1 N g (h1TensorEquiv hN (x ⊗ₜ a)) := by
  apply h1Value_ext (p := p) hN
  intro n
  rw [h1TensorEquiv_tmul_apply, h1Value_explicitConj1, h1Value_explicitConj1,
    h1TensorEquiv_tmul_apply]
  exact smul_comm _ _ _

/-- **The first-cohomology tensor comparison is equivariant** for the diagonal conjugation and
coefficient action. -/
theorem h1TensorEquiv_conj
    (hN : ∀ (n : N) (a : A), (n : G) • a = a) [Module.Free (ZMod p) A]
    [Module.Finite (ZMod p) A] (g : G) (z : H1 N (ZMod p) ⊗[ZMod p] A) :
    h1TensorEquiv hN (h1TensorConj g z) = explicitConj1 N g (h1TensorEquiv hN z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x a => simpa only [h1TensorConj_tmul] using h1TensorEquiv_conj_tmul hN g x a

/-- The subspace fixed by every diagonal conjugation map on `H¹(N, ZMod p) ⊗ A`. When `N`
acts trivially on `A`, the diagonal action factors through `G/N`, and this is the invariant
subspace of the induced quotient representation. -/
def h1TensorConjInvariants : Submodule (ZMod p) (H1 N (ZMod p) ⊗[ZMod p] A) where
  carrier := {z | ∀ g : G, h1TensorConj g z = z}
  zero_mem' g := map_zero _
  add_mem' hx hy g := by rw [map_add, hx g, hy g]
  smul_mem' c z hz g := by rw [map_smul, hz g]

omit [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul G A]
    [DiscreteTopology A] in
/-- Membership in `h1TensorConjInvariants` means being fixed by every diagonal conjugation map. -/
@[simp]
theorem mem_h1TensorConjInvariants_iff {z : H1 N (ZMod p) ⊗[ZMod p] A} :
    z ∈ h1TensorConjInvariants (p := p) (G := G) (N := N) (A := A) ↔
      ∀ g : G, h1TensorConj g z = z :=
  Iff.rfl

/-- Equivariance restricts `h1TensorEquiv` to the invariant subspaces. -/
noncomputable def h1TensorInvariantsEquiv
    (hN : ∀ (n : N) (a : A), (n : G) • a = a) [Module.Free (ZMod p) A]
    [Module.Finite (ZMod p) A] :
    h1TensorConjInvariants (p := p) (G := G) (N := N) (A := A) ≃ₗ[ZMod p]
      AddSubgroup.toZModSubmodule p (H1ConjInvariants G A N) where
  toFun z := ⟨h1TensorEquiv (p := p) hN z,
    (mem_H1ConjInvariants_iff G A N).2 fun g ↦ by
      rw [← h1TensorEquiv_conj (p := p) hN]
      exact congrArg (h1TensorEquiv (p := p) hN) (z.property g)⟩
  invFun x := ⟨(h1TensorEquiv (p := p) hN).symm x, fun g ↦ by
    apply (h1TensorEquiv (p := p) hN).injective
    rw [h1TensorEquiv_conj (p := p), LinearEquiv.apply_symm_apply]
    exact (mem_H1ConjInvariants_iff G A N).1 x.property g⟩
  left_inv z := Subtype.ext ((h1TensorEquiv (p := p) hN).symm_apply_apply z)
  right_inv x := Subtype.ext ((h1TensorEquiv (p := p) hN).apply_symm_apply x)
  map_add' x y := Subtype.ext (map_add (h1TensorEquiv (p := p) hN) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (h1TensorEquiv (p := p) hN) c x.val)

/-- The forward map of `h1TensorInvariantsEquiv` is `h1TensorEquiv` on underlying elements. -/
@[simp]
theorem h1TensorInvariantsEquiv_apply
    (hN : ∀ (n : N) (a : A), (n : G) • a = a) [Module.Free (ZMod p) A]
    [Module.Finite (ZMod p) A]
    (z : h1TensorConjInvariants (p := p) (G := G) (N := N) (A := A)) :
    (h1TensorInvariantsEquiv hN z : H1 N A) =
      h1TensorEquiv hN (z : H1 N (ZMod p) ⊗[ZMod p] A) := by
  unfold h1TensorInvariantsEquiv
  rfl

/-- The inverse of `h1TensorInvariantsEquiv` is the inverse of `h1TensorEquiv` on underlying
elements. -/
@[simp]
theorem h1TensorInvariantsEquiv_symm_apply
    (hN : ∀ (n : N) (a : A), (n : G) • a = a) [Module.Free (ZMod p) A]
    [Module.Finite (ZMod p) A]
    (x : AddSubgroup.toZModSubmodule p (H1ConjInvariants G A N)) :
    ((h1TensorInvariantsEquiv hN).symm x : H1 N (ZMod p) ⊗[ZMod p] A) =
      (h1TensorEquiv hN).symm x := by
  unfold h1TensorInvariantsEquiv
  rfl

/-- **Coprime descent followed by the tensor comparison.** -/
noncomputable def h1CoprimeTensorInvariantsEquiv
    (hN : ∀ (n : N) (a : A), (n : G) • a = a) [Fact p.Prime]
    [Module.Finite (ZMod p) A] (hopen : IsOpen (N : Set G)) (hcop : N.index.Coprime p) :
    H1 G A ≃ₗ[ZMod p]
      h1TensorConjInvariants (p := p) (G := G) (N := N) (A := A) :=
  haveI : N.FiniteIndex := ⟨fun h ↦ (Fact.out : p.Prime).ne_one (by simpa [h] using hcop)⟩
  h1CoprimeDescentEquiv hopen hcop ≪≫ₗ (h1TensorInvariantsEquiv hN).symm

/-- The forward map of `h1CoprimeTensorInvariantsEquiv` is restriction to `N` followed by the
inverse tensor comparison. -/
@[simp]
theorem h1CoprimeTensorInvariantsEquiv_apply
    (hN : ∀ (n : N) (a : A), (n : G) • a = a) [Fact p.Prime]
    [Module.Finite (ZMod p) A] (hopen : IsOpen (N : Set G)) (hcop : N.index.Coprime p)
    (x : H1 G A) :
    (h1CoprimeTensorInvariantsEquiv hN hopen hcop x : H1 N (ZMod p) ⊗[ZMod p] A) =
      (h1TensorEquiv hN).symm (explicitResConj1 G A N x : H1 N A) := by
  have : N.FiniteIndex := ⟨fun h ↦ (Fact.out : p.Prime).ne_one (by simpa [h] using hcop)⟩
  rw [h1CoprimeTensorInvariantsEquiv, LinearEquiv.trans_apply,
    h1TensorInvariantsEquiv_symm_apply, h1CoprimeDescentEquiv_apply]

/-- **The first-cohomology tensor-invariant dimension formula.** For an open normal subgroup of
index prime to `p` acting trivially on `A`, the dimension of `H¹(G, A)` is the dimension of the
invariants in `H¹(N, ZMod p) ⊗ A`. -/
theorem finrank_H1_eq_finrank_tensorInvariants
    (hN : ∀ (n : N) (a : A), (n : G) • a = a) [Fact p.Prime]
    [Module.Finite (ZMod p) A] (hopen : IsOpen (N : Set G)) (hcop : N.index.Coprime p) :
    Module.finrank (ZMod p) (H1 G A) =
      Module.finrank (ZMod p)
        (h1TensorConjInvariants (p := p) (G := G) (N := N) (A := A)) :=
  (h1CoprimeTensorInvariantsEquiv hN hopen hcop).finrank_eq

end TensorComparison

section RepresentationInvariants

variable {p : ℕ} {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {N : Subgroup G} [N.Normal]
  {A : Type uA} [AddCommGroup A] [Module (ZMod p) A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [DistribMulAction G A] [ContinuousSMul G A]
  [DiscreteTopology A]

omit [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul G A]
    [DiscreteTopology A] in
/-- The fixed subspace defined through `h1TensorConj` is the usual invariant subspace of the
tensor product of the quotient representations. -/
theorem h1TensorConjInvariants_eq_representationInvariants
    (ρ : Representation (ZMod p) (G ⧸ N) A)
    (hρ : ∀ (g : G) (a : A), ρ (g : G ⧸ N) a = g • a) :
    h1TensorConjInvariants (p := p) (G := G) (N := N) (A := A) =
      Representation.invariants
        ((h1ConjRepresentation (n := p) (A := ZMod p) (G := G) (N := N)).tprod ρ) := by
  have hop (g : G) :
      (h1ConjRepresentation (n := p) (A := ZMod p) (G := G) (N := N)).tprod ρ (g : G ⧸ N) =
        h1TensorConj (p := p) (N := N) (A := A) g := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x a =>
        rw [Representation.tprod_apply, TensorProduct.map_tmul, h1TensorConj,
          TensorProduct.map_tmul, AddMonoidHom.coe_toZModLinearMap,
          AddMonoidHom.coe_toZModLinearMap, h1ConjRepresentation_quotient_mk_apply, hρ]
        rfl
  ext z
  rw [mem_h1TensorConjInvariants_iff, Representation.mem_invariants]
  constructor
  · intro hz q
    induction q using QuotientGroup.induction_on with
    | H g => rw [hop g, hz g]
  · intro hz g
    rw [← hop g, hz (g : G ⧸ N)]

/-- **The representation-theoretic first-cohomology dimension formula.** This is the form
consumed by `finrankTensorInvariantsK0`: the right side is the invariant dimension of the tensor
of the quotient representation `H¹(N, ZMod p)` with `A`. -/
theorem finrank_H1_eq_finrank_representationInvariants
    (hN : ∀ (n : N) (a : A), (n : G) • a = a) [Fact p.Prime]
    [Module.Finite (ZMod p) A] (hopen : IsOpen (N : Set G)) (hcop : N.index.Coprime p)
    (ρ : Representation (ZMod p) (G ⧸ N) A)
    (hρ : ∀ (g : G) (a : A), ρ (g : G ⧸ N) a = g • a) :
    Module.finrank (ZMod p) (H1 G A) =
      Module.finrank (ZMod p) (Representation.invariants
        ((h1ConjRepresentation (n := p) (A := ZMod p) (G := G) (N := N)).tprod ρ)) := by
  rw [finrank_H1_eq_finrank_tensorInvariants hN hopen hcop,
    h1TensorConjInvariants_eq_representationInvariants ρ hρ]

end RepresentationInvariants

end TauCeti
