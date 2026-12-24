/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

import Mathlib.RepresentationTheory.Continuous.TopRep
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import TauCeti.RepresentationTheory.Continuous.Subrepresentation

/-!
# Kernels and cokernels in `TopRep k G`

Adapted from `TauCeti/RepresentationTheory/Continuous/TopRep/KernelCokernel.lean`
and `TauCeti/RepresentationTheory/Continuous/Subrepresentation.lean`
at `60d20a3f9e61779462285003ca03dae654693043`.

For a morphism `f : A ⟶ B` of continuous representations, the kernel of the underlying linear
map is an invariant submodule of `A` and the range is an invariant submodule of `B`. With the
subspace and quotient topologies they carry continuous representations
(`ContRepresentation.subrepresentation`, `ContRepresentation.quotient`), and they are the kernel
and the cokernel of `f` in `TopRep k G`, as for `TopModuleCat.ker` and `TopModuleCat.coker` in
the category of topological modules.

## Main definitions

* `TopRep.ker`, `TopRep.kerι`: the kernel of a morphism, with its inclusion.
* `TopRep.coker`, `TopRep.cokerπ`: the cokernel of a morphism, with its projection.

The additive orders of the kernel and cokernel give a strict induction measure
for the prime coefficient reduction.
-/

section

namespace ContRepresentation

variable {R G V : Type*} [Ring R] [Monoid G] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [Module R V]

/-- A continuous representation descended to the quotient by an invariant submodule, which
carries the quotient topology. This is the continuous counterpart of `Representation.quotient`. -/
def quotient (π : ContRepresentation R G V) (W : Submodule R V)
    (hW : ∀ g, ∀ v ∈ W, π g v ∈ W) : ContRepresentation R G (V ⧸ W) :=
  .ofMonoidHom
    { toFun g := W.liftQL (W.mkQL ∘L π g) fun v hv ↦ by simpa using hW g v hv
      map_one' := by
        ext v
        obtain ⟨v, rfl⟩ := W.mkQ_surjective v
        simp
      map_mul' g h := by
        ext v
        obtain ⟨v, rfl⟩ := W.mkQ_surjective v
        simp }

variable {π : ContRepresentation R G V} {W : Submodule R V} {hW : ∀ g, ∀ v ∈ W, π g v ∈ W}

/-- The descended action on the class of `v` is the class of the ambient action on `v`. -/
@[simp]
theorem quotient_apply_mk (g : G) (v : V) :
    quotient π W hW g (Submodule.Quotient.mk v) = Submodule.Quotient.mk (π g v) :=
  (rfl)

end ContRepresentation

namespace ContIntertwiningMap

variable {R G V W : Type*} [Ring R] [Monoid G] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [Module R V] [AddCommGroup W] [TopologicalSpace W]
  [IsTopologicalAddGroup W] [Module R W]
  {π : ContRepresentation R G V} {ρ : ContRepresentation R G W}
  (T : ContIntertwiningMap π ρ)

/-- The action of `G` on the kernel of an intertwining map `T : π →ⁱL ρ`: the restriction of `π`
to the invariant submodule `ker T`, as in Mathlib's `Representation.IntertwiningMap.ker`. -/
def kerRepresentation : ContRepresentation R G T.toContinuousLinearMap.ker :=
  TauCeti.ContRepresentation.subrepresentation π _ fun g v hv ↦ by
    change T (π g v) = 0
    rw [T.isIntertwining, show T v = 0 from hv, map_zero]

/-- The kernel representation acts as `π` on the underlying vectors. -/
@[simp]
theorem coe_kerRepresentation_apply (g : G) (v : T.toContinuousLinearMap.ker) :
    ((T.kerRepresentation g v : T.toContinuousLinearMap.ker) : V) = π g v :=
  rfl

/-- The action of `G` on the cokernel of an intertwining map `T : π →ⁱL ρ`: the descent of `ρ` to
the quotient by the invariant submodule `range T`, as in Mathlib's
`Representation.IntertwiningMap.range`. -/
def cokerRepresentation : ContRepresentation R G (W ⧸ T.toContinuousLinearMap.range) :=
  ρ.quotient _ fun g _ hw ↦ by
    obtain ⟨v, rfl⟩ := hw
    exact ⟨π g v, T.isIntertwining g v⟩

/-- The cokernel representation acts on the class of `w` as `ρ` acts on `w`. -/
@[simp]
theorem cokerRepresentation_apply_mk (g : G) (w : W) :
    T.cokerRepresentation g (Submodule.Quotient.mk w) = Submodule.Quotient.mk (ρ g w) :=
  ContRepresentation.quotient_apply_mk g w

end ContIntertwiningMap

namespace TopRep

open CategoryTheory Limits

variable {k G : Type*} [Ring k] [TopologicalSpace k] [Monoid G] {A B : TopRep k G} (f : A ⟶ B)

/-- The kernel of a morphism of continuous representations: the kernel of the underlying linear
map with the subspace topology and the restricted action. -/
abbrev ker : TopRep k G :=
  .of f.hom.kerRepresentation

/-- The inclusion of the kernel of a morphism. -/
def kerι : ker f ⟶ A :=
  ofHom
    { toContinuousLinearMap := (f.hom.ker).subtypeL
      isIntertwining' _ := by ext; rfl }

-- `simp` reduces the `abbrev` carriers `(ker f).V` and `(coker f).V` in implicit type arguments
-- before it looks a term up, so the evaluation lemmas below state their left-hand sides through
-- `dsimp% only`, as in #8315.
/-- The inclusion of the kernel sends a vector to the same vector of `A`. -/
@[simp]
theorem kerι_apply (a : ker f) : dsimp% only ((kerι f).hom a) = a.val :=
  (rfl)

/-- The inclusion of the kernel is injective. -/
theorem kerι_injective : Function.Injective (kerι f).hom :=
  Subtype.val_injective

/-- The cokernel of a morphism of continuous representations: the quotient by the range of the
underlying linear map, with the quotient topology and the descended action. -/
abbrev coker : TopRep k G :=
  .of f.hom.cokerRepresentation

/-- The projection onto the cokernel of a morphism. -/
def cokerπ : B ⟶ coker f :=
  ofHom
    { toContinuousLinearMap := (f.hom.range).mkQL
      isIntertwining' _ := by ext; rfl }

/-- The projection onto the cokernel sends a vector to its class. -/
@[simp]
theorem cokerπ_apply (b : B) : dsimp% only ((cokerπ f).hom b) = Submodule.Quotient.mk b :=
  (rfl)

/-- The projection onto the cokernel is surjective. -/
theorem cokerπ_surjective : Function.Surjective (cokerπ f).hom :=
  Submodule.mkQ_surjective _

/-- `f` is exact at `B` with the projection onto its cokernel. -/
theorem exact_cokerπ : Function.Exact f.hom (cokerπ f).hom :=
  LinearMap.exact_map_mkQ_range (f.hom : A →ₗ[k] B)

section NatCastSMul

variable {k G : Type*} [CommRing k] [TopologicalSpace k] [Monoid G] (A : TopRep k G) (ℓ : ℕ)

/-- Multiplication by the natural number `ℓ` on a continuous representation acts on the carrier as
`a ↦ ℓ • a`. -/
@[simp]
theorem natCast_smul_id_apply (a : A.V) : ((ℓ : k) • 𝟙 A : A ⟶ A).hom a = ℓ • a := by
  rw [hom_smul]
  change (ℓ : k) • a = ℓ • a
  exact Nat.cast_smul_eq_nsmul k ℓ a

/-- The `ℓ`-torsion of a finite representation is strictly smaller than the representation when `ℓ`
does not kill it. -/
theorem card_ker_natCast_smul_id_lt [Finite A.V] (x : A.V) (hx : ℓ • x ≠ 0) :
    Nat.card (ker ((ℓ : k) • 𝟙 A)).V < Nat.card A.V := by
  set f : A ⟶ A := (ℓ : k) • 𝟙 A
  exact Finite.card_subtype_lt (p := (· ∈ f.hom.ker)) (x := x) fun hmem ↦ hx <| by
    rw [LinearMap.mem_ker] at hmem
    exact (natCast_smul_id_apply A ℓ x).symm.trans hmem

/-- The quotient of a finite representation by its `ℓ`-torsion is strictly smaller than the
representation when a nonzero vector is killed by `ℓ`. -/
theorem card_coker_kerι_natCast_smul_id_lt [Finite A.V] (y : A.V) (hy0 : y ≠ 0) (hy : ℓ • y = 0) :
    Nat.card (coker (kerι ((ℓ : k) • 𝟙 A))).V < Nat.card A.V := by
  have : Fintype A.V := Fintype.ofFinite _
  set f : A ⟶ A := (ℓ : k) • 𝟙 A
  set ι := kerι f
  have hπ : Function.Surjective (cokerπ ι).hom := cokerπ_surjective ι
  have hιπ : Function.Exact ι.hom (cokerπ ι).hom := exact_cokerπ ι
  have : Finite (coker ι).V := .of_surjective _ hπ
  have : Fintype (coker ι).V := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_surjective_not_injective _ hπ fun hinj ↦ ?_
  have hyker : y ∈ LinearMap.ker (f.hom : A.V →ₗ[k] A.V) := by
    rw [LinearMap.mem_ker]
    exact (natCast_smul_id_apply A ℓ y).trans hy
  have hyι : (cokerπ ι).hom y = (cokerπ ι).hom 0 := by
    rw [map_zero]
    exact (hιπ y).2 ⟨⟨y, hyker⟩, kerι_apply f _⟩
  exact hy0 (hinj hyι)

end NatCastSMul

end TopRep
