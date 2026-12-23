import SectionConjecture.LogBound.Flags.Experiment

/-!
# Private phases in a conditional arithmetic experiment

Lemma 23.2 (`lem:orbit`). The starting phase can be sampled
together with the original parameter. At every index the auxiliary
data have the prescribed conditional distribution given that
parameter. The private phase stays independent of this pair.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SectionConjecture.LogBound.Sampling

noncomputable section

variable {Ω X T : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace T]
  {μ : Measure Ω} {κ : Kernel Ω X}

/-- A transformation of the parameter that keeps the conditional
law fixed also preserves the law of the pair. -/
theorem lift_preserving [SFinite μ] [IsSFiniteKernel κ] {f : Ω → Ω}
    (hf : MeasurePreserving f μ μ) (hk : ∀ a, κ (f a) = κ a) :
    MeasurePreserving (Prod.map f (id : X → X)) (μ ⊗ₘ κ) (μ ⊗ₘ κ) := by
  have hm : Measurable (Prod.map f (id : X → X)) := hf.measurable.prodMap measurable_id
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hs.preimage hm),
    Measure.compProd_apply hs, ← hf.lintegral_comp (Kernel.measurable_kernel_prodMk_left hs)]
  simp_rw [hk]
  rfl

/-- Regroup the data and expose the private angle as the final
coordinate. -/
def group : (Ω × T) × X → (Ω × X) × T :=
  fun z => ((z.1.1, z.2), z.1.2)

/-- The law with auxiliary data sampled last is the product law
of the arithmetic data and an independent uniform starting phase. -/
theorem group_preserving (μ : Measure Ω) [IsFiniteMeasure μ]
    (κ : Kernel Ω X) [IsMarkovKernel κ] (m : Measure T) [IsFiniteMeasure m] :
    MeasurePreserving group (μ.prod m ⊗ₘ Kernel.prodMkRight T κ) ((μ ⊗ₘ κ).prod m) := by
  have hm : Measurable (group : (Ω × T) × X → (Ω × X) × T) := by
    unfold group
    fun_prop
  refine ⟨hm, Measure.ext_prod₃_iff'.mpr ?_⟩
  intro s u t hs hu ht
  have h : group ⁻¹' ((s ×ˢ u) ×ˢ t) = (s ×ˢ t) ×ˢ u := by
    ext z
    simp only [mem_preimage, group, mem_prod, and_assoc, and_left_comm, and_comm]
  rw [Measure.map_apply hm ((hs.prod hu).prod ht), h,
    Measure.compProd_apply_prod (hs.prod ht) hu, Measure.prod_prod,
    Measure.compProd_apply_prod hs hu, ← Measure.prod_restrict]
  simp_rw [Kernel.prodMkRight_apply]
  rw [lintegral_prod (fun z : Ω × T => κ z.1 u)
    ((Kernel.measurable_coe κ hu).comp measurable_fst).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ]
  exact lintegral_mul_const _ (Kernel.measurable_coe κ hu)

end
end SectionConjecture.LogBound.Sampling
