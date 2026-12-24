import TauCeti.Topology.Algebra.Group.Profinite.MaximalProP

/-!
# Maximal pro-`p` quotients of subgroups

In §5 (splitglobal.tex, l.96–98 and l.142–154), an open subgroup of the geometric
pro-`p` group comes from the geometric group of the corresponding cover.
The group-theoretic step uses that the pro-`p` kernel itself has no pro-`p` quotient.
-/

namespace SectionConjecture.Standard

open TauCeti

variable {p : ℕ}
  {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
  [TotallyDisconnectedSpace D]
  {D' : Type} [Group D'] [TopologicalSpace D'] [CompactSpace D']

/-- If a subgroup of a compact Hausdorff totally disconnected group contains its pro-`p`
kernel, then taking its maximal pro-`p` quotient identifies that quotient with the image. -/
theorem nonempty_maximalProPQuotient_equiv_of_range_eq_comap (f : D' →ₜ* D)
    (hf : Function.Injective f) (U : Subgroup (maximalProPQuotient p D))
    (hr : f.toMonoidHom.range = U.comap (maximalProPQuotient.mk p D)) :
    Nonempty (maximalProPQuotient p D' ≃ₜ* U) := by
  let R := f.toMonoidHom.range
  let r := f.toMonoidHom.rangeRestrict
  let e : D' ≃* R := MulEquiv.ofBijective r
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), MonoidHom.rangeRestrict_surjective _⟩
  have hec : Continuous e.toEquiv := f.continuous_toFun.subtype_mk _
  have hei : Continuous e.symm := hec.continuous_symm_of_equiv_compact_to_t2
  let N := proPKernel p D
  have hNR : N ≤ R := by
    change N ≤ f.toMonoidHom.range
    rw [hr]
    intro x hx
    change maximalProPQuotient.mk p D x ∈ U
    rw [show maximalProPQuotient.mk p D x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
    exact U.one_mem
  let j : N →* R := N.subtype.codRestrict R fun x ↦ hNR x.property
  let g : N →* D' := e.symm.toMonoidHom.comp j
  have hgc : Continuous g := hei.comp (continuous_subtype_val.subtype_mk _)
  have hker (x : D') : f x ∈ N ↔ x ∈ proPKernel p D' := by
    refine ⟨fun hx ↦ ?_, fun hx ↦ proPKernel_le_comap f.toMonoidHom f.continuous_toFun hx⟩
    let y : N := ⟨f x, hx⟩
    have hy : y ∈ proPKernel p N := by
      change y ∈ proPKernel p (proPKernel p D)
      rw [proPKernel_proPKernel_eq_top]
      exact Subgroup.mem_top y
    have hgy : g y = x := e.symm_apply_apply x
    exact hgy ▸ proPKernel_le_comap g hgc hy
  have hmem (x : D') : maximalProPQuotient.mk p D (f x) ∈ U := by
    have hx : f.toMonoidHom x ∈ f.toMonoidHom.range := ⟨x, rfl⟩
    rw [hr] at hx
    exact hx
  let h : D' →* U := ((maximalProPQuotient.mk p D).comp f.toMonoidHom).codRestrict U hmem
  have hc : Continuous h :=
    ((maximalProPQuotient.continuous_mk p D).comp f.continuous_toFun).subtype_mk _
  have hkerh (x : D') : h x = 1 ↔ x ∈ proPKernel p D' := by
    rw [← hker, ← QuotientGroup.eq_one_iff (N := proPKernel p D) (f x)]
    exact Subtype.ext_iff
  let q : maximalProPQuotient p D' →* U :=
    QuotientGroup.lift (proPKernel p D') h fun x hx ↦ (hkerh x).mpr hx
  have hqc : Continuous q :=
    (QuotientGroup.isQuotientMap_mk (proPKernel p D')).continuous_iff.mpr hc
  have hqi : Function.Injective q := (injective_iff_map_eq_one q).mpr fun y hy ↦ by
    obtain ⟨x, rfl⟩ := maximalProPQuotient.mk_surjective p D' y
    exact (QuotientGroup.eq_one_iff x).mpr ((hkerh x).mp hy)
  have hqs : Function.Surjective q := by
    rintro ⟨t, ht⟩
    obtain ⟨y, rfl⟩ := maximalProPQuotient.mk_surjective p D t
    have hy : y ∈ f.toMonoidHom.range := by rw [hr]; exact ht
    obtain ⟨x, rfl⟩ := hy
    exact ⟨maximalProPQuotient.mk p D' x, rfl⟩
  let eQ := MulEquiv.ofBijective q ⟨hqi, hqs⟩
  have heQc : Continuous eQ.toEquiv := hqc
  exact ⟨{ eQ with
    continuous_toFun := hqc
    continuous_invFun := heQc.continuous_symm_of_equiv_compact_to_t2 }⟩
