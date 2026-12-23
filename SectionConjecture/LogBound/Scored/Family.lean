import SectionConjecture.LogBound.Scored.Control
import SectionConjecture.LogBound.Trace.Generator

/-!
# Holomorphic scored rows on a marked open set

Lemma 22.4 (`lem:fixed5`). The flags of [S] implement a
fixed linear arrangement of the entries of (22.3). The pivot
positions are used to prove surjectivity only.
-/

open Filter Topology MeasureTheory Set

namespace SectionConjecture.LogBound.Scored

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice
open scoped Matrix Classical

variable {X I J : Type} [Fintype X]

variable {B : Bank X}

open Trace

variable {g : ℕ} {V : Set (Space g)}

/-- One marked branch of the program on the open set V. -/
structure Family (B : Bank X) (I J : Type) (V : Set (Space g)) where
  P : Space g → Program B I J
  regular : ∀ i j x p, DifferentiableOn ℂ (fun z => (P z).A i j x p) V

namespace Family

variable (F : Family B I J V)

/-- Holomorphicity is checked entry by entry, including on the
columns with incompatible flags. -/
theorem flat_regular (r : I × X) (p : B.Port J) :
    DifferentiableOn ℂ (fun z => B.flat (F.P z).A r p) V := by
  simp only [Bank.flat, Matrix.of_apply]
  by_cases h : p.2 = (fun _ => p.2 B.anchor)
  · simp only [ite_eq_left h]
    exact F.regular _ _ _ _
  · simp only [ite_eq_right h]
    exact differentiableOn_const _

variable [Fintype I] [Fintype J] [Nonempty J]

/-- Realize an actual branch of the volume in the trace calculation. -/
def sheet (b : VolumeData) : Trace.Generator g V where
  X := I × X
  data := b
  m := B.layout J
  A z := B.flat (F.P z).A
  surj z := (F.P z).surj
  regular := F.flat_regular

/-- At each argument this is precisely the hub limit of the compact
presentation of the given row. -/
theorem value (b : VolumeData) (z : Space g) :
    (F.sheet b).value z = (F.P z).gen.vol b := rfl

/-- The raw matrices can agree even if the certificates use
different choices of pivot columns. -/
theorem same {V' : Set (Space g)} {G : Family B I J V'} {z z' : Space g} (b : VolumeData)
    (he : (F.P z).A = (G.P z').A) : (F.sheet b).value z = (G.sheet b).value z' := by
  have h : (F.P z).gen = (G.P z').gen := by
    simp only [Program.gen, he]
  rw [F.value, G.value, h]

end Family

end
end SectionConjecture.LogBound.Scored
