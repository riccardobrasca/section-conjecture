import SectionConjecture.LogBound.Trace.Lines
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Holomorphic

/-!
# The hub volume on a marked branch

Lemma 22.4 (`lem:fixed5`), using the actual presentation volume
of [S]. The layout and the thermal data stay fixed on the chart.
Every matrix entry is holomorphic there.
-/

open Filter Topology MeasureTheory Set

namespace SectionConjecture.LogBound.Trace

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Tensor Metric

variable {g : ℕ} {V : Set (Space g)}

/-- A local family of surjective matrices. Outside the chart only
surjectivity is required, so the matrix there may be constant. -/
structure Generator (g : ℕ) (V : Set (Space g)) where
  X : Type
  [rows : Fintype X]
  data : VolumeData
  m : PortLayout
  A : Space g → Matrix X m.port ℂ
  surj : ∀ z, Surj (A z)
  regular : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) V

attribute [local instance] Generator.rows

namespace Generator

variable (F : Generator g V)

/-- The presentation on this branch at the specified base point. -/
def gen (z : Space g) : Gen F.X := Gen.mk F.m (F.A z) (F.surj z)

/-- Volume per row, with the convention of [S] for no rows. -/
def value (z : Space g) : ℝ := (F.gen z).vol F.data

/-- At finite height the cost is continuous jointly in the base
coordinates. -/
theorem fee_continuous (h : ℝ) :
    ContinuousOn (fun z => (F.gen z).fee F.data h) V := by
  rcases isEmpty_or_nonempty F.X with he | hn
  · simp only [Gen.fee_empty]
    exact continuousOn_const
  have hm : ContinuousOn (fun z => ThermalPrice.vec (F.A z)) V :=
    continuousOn_pi.mpr fun t => (F.regular t.1 t.2).continuousOn
  have hf : ContinuousOn (fun z => (F.gen z).face F.data h) V := by
    simp only [Gen.face_eq, gen]
    exact (F.data.price.continuous _).comp_continuousOn hm
  exact (hf.log fun z _ => ((F.gen z).face_pos F.data h).ne').sub continuousOn_const

/-- Upper semicontinuity from the infimum of the finite fees,
and the one-variable decreasing limits from [S]. -/
theorem lines : Lines F.value V := by
  refine ⟨upperSemicontinuousOn_ciInf (f := fun h z => (F.gen z).fee F.data h)
    (fun z _ => (F.gen z).fee_bdd F.data)
    (fun h => (F.fee_continuous h).upperSemicontinuousOn), ?_⟩
  intro x v r hs
  have d (i : F.X) (j : F.m.port) :
      DifferentiableOn ℂ (fun z : ℂ => F.A (x + z • v) i j) (closedBall 0 r) :=
    (F.regular i j).comp (show DifferentiableOn ℂ (fun z : ℂ => x + z • v)
      (closedBall 0 r) by fun_prop) hs
  exact Gen.dsh_vol F.data F.m (M := fun z => F.A (x + z • v)) (fun _ => F.surj _)
    (fun i j => (d i j).continuousOn) (fun i j => (d i j).mono interior_subset)

end Generator

end
end SectionConjecture.LogBound.Trace
