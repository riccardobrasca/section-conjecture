import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RepresentationTheory.Maschke
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Induction.TrivialSubgroup

/-!
# Evaluation of linear functors using summands of the regular representation

This proof was developed in SectionConjecture using Maschke's theorem and the coinduction API.

If the order of a finite group is invertible in the coefficient field, each finite-dimensional
representation is a summand of a finite direct sum of regular representations. Let `M` be a line
and `F` an additive linear functor taking `M` and the regular representation to one-dimensional
spaces. For each finite-dimensional representation `A`, evaluation at a chosen nonzero vector
in `F.obj M` gives a linear equivalence from `Hom(M, A)` to `F.obj A`.
-/

open CategoryTheory Module
open scoped MonoidAlgebra

namespace TauCeti

universe u

variable {k G : Type u} [Field k] [Group G] [Finite G]

private theorem exists_rep_retraction (hG : IsUnit (Nat.card G : k))
    {A B : Rep k G} (e : A ⟶ B) (he : Function.Injective e.hom) :
    ∃ r : B ⟶ A, e ≫ r = 𝟙 A := by
  have : NeZero (Nat.card G : k) := ⟨hG.ne_zero⟩
  let e' := Representation.IntertwiningMap.equivLinearMapAsModule A.ρ B.ρ e.hom
  obtain ⟨r', hr'⟩ := MonoidAlgebra.exists_leftInverse_of_injective e'
    (LinearMap.ker_eq_bot.mpr he)
  let r : B ⟶ A := Rep.ofHom
    ((Representation.IntertwiningMap.equivLinearMapAsModule B.ρ A.ρ).symm r')
  refine ⟨r, ?_⟩
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro a
  exact DFunLike.congr_fun hr' a

private noncomputable def evalCoindBot (A : Rep k G) (f : A ⟶ Rep.coindBot k G k) : A →ₗ[k] k where
  toFun a := (f.hom a).1 1
  map_add' a b := by rw [map_add]; rfl
  map_smul' c a := by rw [map_smul]; rfl

private noncomputable def homCoindBotEquiv (A : Rep k G) :
    (A ⟶ Rep.coindBot k G k) ≃ₗ[k] (A →ₗ[k] k) where
  toFun := evalCoindBot A
  invFun r := Rep.toCoindBot A r
  left_inv f := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext g
    change ((Rep.toCoindBot A (evalCoindBot A f)).hom a).1 g = (f.hom a).1 g
    rw [Rep.toCoindBot_hom_apply_coe]
    change (f.hom (A.ρ g a)).1 1 = (f.hom a).1 g
    rw [Rep.hom_comm_apply, Rep.coindBot_ρ_apply_coe, one_mul]
  right_inv r := by
    ext a
    change ((Rep.toCoindBot A r).hom a).1 1 = r a
    rw [Rep.toCoindBot_hom_apply_coe, map_one, Module.End.one_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem exists_regular_factorization (hG : IsUnit (Nat.card G : k))
    (A : Rep k G) [FiniteDimensional k A] :
    ∃ (b : Fin (finrank k A) → (A ⟶ Rep.coindBot k G k))
      (a : Fin (finrank k A) → (Rep.coindBot k G k ⟶ A)), ∑ i, b i ≫ a i = 𝟙 A := by
  let β := Module.finBasis k A
  let p (i : Fin (finrank k A)) : ModuleCat.of k A ⟶ ModuleCat.of k k :=
    ModuleCat.ofHom (β.coord i)
  let j (i : Fin (finrank k A)) : ModuleCat.of k k ⟶ ModuleCat.of k A :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k A (β i))
  have hj : ∑ i, p i ≫ j i = 𝟙 (ModuleCat.of k A) := by
    ext x
    simp [p, j, ModuleCat.hom_sum, LinearMap.sum_apply]
  let R := Rep.coindBotFunctor k G
  have : R.Additive := by
    constructor
    intro X Y f g
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext t
    rfl
  let e : A ⟶ R.obj (ModuleCat.of k A) := Rep.coindBotUnit A
  obtain ⟨r, hr⟩ := exists_rep_retraction hG e (Rep.leftInverse_coindBotUnit A).injective
  refine ⟨fun i ↦ e ≫ R.map (p i), fun i ↦ R.map (j i) ≫ r, ?_⟩
  calc
    ∑ i, (e ≫ R.map (p i)) ≫ R.map (j i) ≫ r =
        e ≫ (∑ i, R.map (p i ≫ j i)) ≫ r := by
          rw [Preadditive.sum_comp, Preadditive.comp_sum]
          simp only [Functor.map_comp, Category.assoc]
    _ = 𝟙 A := by rw [← R.map_sum, hj, R.map_id, Category.id_comp, hr]

variable (F : Rep.{u} k G ⥤ ModuleCat k) [F.Additive] [F.Linear k] {M : Rep.{u} k G}

private def functorEvaluation (α : F.obj M) (A : Rep k G) : (M ⟶ A) →ₗ[k] F.obj A where
  toFun f := F.map f α
  map_add' f g := by simp
  map_smul' c f := by simp

omit [Finite G] in
private theorem functorEvaluation_comp (α : F.obj M) {A B : Rep k G}
    (f : M ⟶ A) (g : A ⟶ B) :
    functorEvaluation F α B (f ≫ g) = F.map g (functorEvaluation F α A f) := by
  change F.map (f ≫ g) α = F.map g (F.map f α)
  rw [F.map_comp]
  rfl

/-- Let `F` be an additive linear functor on representations of a finite group whose order is
invertible in the coefficient field. If `M` is a line and `F` takes `M` and the regular
representation to one-dimensional spaces, then `Hom(M, A)` is linearly equivalent to `F.obj A`
for each finite-dimensional representation `A`. -/
theorem nonempty_linearEquiv_hom_of_finrank_coindBot (hG : IsUnit (Nat.card G : k))
    (M : Rep k G) (hM : finrank k M = 1) (hFM : finrank k (F.obj M) = 1)
    (hFW : finrank k (F.obj (Rep.coindBot k G k)) = 1)
    (A : Rep k G) [FiniteDimensional k A] : Nonempty ((M ⟶ A) ≃ₗ[k] F.obj A) := by
  classical
  let W := Rep.coindBot k G k
  have : Nontrivial (F.obj M) := Module.nontrivial_of_finrank_pos (by rw [hFM]; exact zero_lt_one)
  obtain ⟨α, hα⟩ := exists_ne (0 : F.obj M)
  let η (B : Rep k G) := functorEvaluation F α B
  have hη {B C : Rep k G} (f : M ⟶ B) (g : B ⟶ C) : η C (f ≫ g) = F.map g (η B f) :=
    functorEvaluation_comp F α f g
  have hW : Function.Bijective (η W) := by
    have : FiniteDimensional k M := Module.finite_of_finrank_pos (by rw [hM]; exact zero_lt_one)
    let l : M ≃ₗ[k] k := LinearEquiv.ofFinrankEq _ _ (by simpa using hM)
    let i : M ⟶ W := Rep.toCoindBot M l.toLinearMap
    have hi : Function.Injective i.hom := by
      intro x y heq
      apply l.injective
      have heval (a : M) : (i.hom a).1 1 = l a := by
        change ((Rep.toCoindBot M l.toLinearMap).hom a).1 1 = l a
        rw [Rep.toCoindBot_hom_apply_coe, map_one, Module.End.one_apply]
        rfl
      exact (heval x).symm.trans ((congrArg (fun z : W ↦ z.1 1) heq).trans (heval y))
    obtain ⟨r, hr⟩ := exists_rep_retraction hG i hi
    have hne : η W ≠ 0 := by
      intro hz
      have h := hη i r
      rw [hr, hz] at h
      have hid : η M (𝟙 M) = α := by
        change F.map (𝟙 M) α = α
        rw [F.map_id]
        rfl
      rw [hid] at h
      exact hα (by simpa using h)
    have hsurj := surjective_of_nonzero_of_finrank_eq_one hFW hne
    have hhom : finrank k (M ⟶ W) = 1 := by
      rw [(homCoindBotEquiv M).finrank_eq, Module.finrank_linearMap_self, hM]
    have : FiniteDimensional k (M ⟶ W) :=
      Module.finite_of_finrank_pos (by rw [hhom]; exact zero_lt_one)
    have : FiniteDimensional k (F.obj W) :=
      Module.finite_of_finrank_pos (by rw [hFW]; exact zero_lt_one)
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hhom.trans hFW.symm)).mpr
      hsurj, hsurj⟩
  obtain ⟨b, a, hba⟩ := exists_regular_factorization hG A
  refine ⟨LinearEquiv.ofBijective (η A) ⟨?_, ?_⟩⟩
  · intro f g heq
    have ht (i : Fin (finrank k A)) : f ≫ b i = g ≫ b i := by
      apply hW.injective
      rw [hη, hη, heq]
    calc
      f = ∑ i, (f ≫ b i) ≫ a i := by
        simp only [Category.assoc, ← Preadditive.comp_sum, hba, Category.comp_id]
      _ = ∑ i, (g ≫ b i) ≫ a i := Finset.sum_congr rfl fun i _ ↦ by rw [ht i]
      _ = g := by simp only [Category.assoc, ← Preadditive.comp_sum, hba, Category.comp_id]
  · intro x
    choose z hz using fun i ↦ hW.surjective (F.map (b i) x)
    refine ⟨∑ i, z i ≫ a i, ?_⟩
    calc
      η A (∑ i, z i ≫ a i) = ∑ i, F.map (a i) (F.map (b i) x) := by
        simp only [map_sum, hη, hz]
      _ = F.map (∑ i, b i ≫ a i) x := by
        simp only [F.map_sum, ModuleCat.hom_sum, LinearMap.sum_apply, F.map_comp,
          ModuleCat.comp_apply]
      _ = x := by rw [hba, F.map_id]; rfl

end TauCeti
