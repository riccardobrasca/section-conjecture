import SectionConjecture.LogBound.Scored.Blocks
import SectionConjecture.LogBound.Scored.Sectors

/-!
# Size of the registers in the internal volume estimate

Lemma 22.4 (`lem:fixed5`), upper bound. Separate the terms
for the original identity product from those for the flag registers.
-/

open Filter Topology MeasureTheory Set

namespace SectionConjecture.LogBound.Scored

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice
open scoped Matrix Classical

variable {X I J : Type} [Fintype X]

variable {B : Bank X}

namespace Program

variable (F : Program B I J) [Fintype I] [Nonempty I]
variable [Nonempty X] [Fintype J] [Nonempty J]

omit [Nonempty I] in
/-- Count the flags even on the inputs on which the operator vanishes. -/
theorem log_ports :
    Real.log (Fintype.card F.gen.portLayout.port) =
      Real.log (Fintype.card X) + B.sites.card * Real.log (Fintype.card J) := by
  change Real.log (Fintype.card (B.layout J).port) = _
  rw [B.size, B.W.card, Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_pow]

/-- At worst the original column dimension cancels the whole
contribution from the wire product. -/
theorem ratio :
    Real.log (Fintype.card F.gen.portLayout.port) ≤
      Real.log (Fintype.card (I × X)) + B.sites.card * Real.log (Fintype.card J) := by
  rw [F.log_ports, Fintype.card_prod, Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity)]
  exact add_le_add (le_add_of_nonneg_left (Real.log_natCast_nonneg _)) le_rfl

omit [Nonempty I] [Nonempty X] in
/-- Bound the radius using only the heights on the selected sites. -/
theorem radius {Y : ℝ} (hy : ∀ y ∈ B.sites, |y| ≤ Y) : F.gen.portLayout.rad ≤ Y := by
  rw [PortLayout.rad_le_iff]
  intro y h
  rcases (PortLayout.mem_sites _ _).mp h with rfl | h
  · rw [abs_zero]
    exact (abs_nonneg _).trans (hy B.anchor B.anchor.2)
  exact hy y (B.support h)

omit [Nonempty X] in
/-- A block norm estimate applies simultaneously to the full matrix. -/
theorem op {N : ℝ} (h : ∀ i j, Op (F.A i j) (Real.exp N)) :
    Op F.gen.mat (Real.exp (Real.log (Fintype.card I * (Fintype.card J : ℝ)) + N)) := by
  rw [Real.exp_add, Real.exp_log (by positivity)]
  exact B.flat_op h

end Program

end
end SectionConjecture.LogBound.Scored
