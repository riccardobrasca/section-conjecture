import SectionConjecture.LogBound.Scored.Dimensions
import SectionConjecture.LogBound.Scored.Upper

/-!
# Uniform bound for the entire scored matrix

Lemma 22.4 (`lem:fixed5`), lower and upper bounds. Keep one
common constant for all fixed-count factors. The bound after dividing
by the signal radius depends on this constant alone.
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

/-- Explicit constants for the hypotheses of Lemma 22.4.
The powers of the signal scale include the factor k in the port
heights. The scores and block norms use the temperature of the price. -/
structure Control (b : VolumeData) (k R E : ℝ) : Prop where
  scale : 1 ≤ k
  size : 0 ≤ E
  small : b.t * k ≤ R
  dim : (b.t * k) ^ 2 * Real.log (Fintype.card X) ≤ R ^ 2 * E
  height : ∀ y ∈ B.sites, |y| ≤ E * (b.t * k)
  flags : B.sites.card * Real.log (Fintype.card J) ≤ E
  blocks : Real.log (Fintype.card I * (Fintype.card J : ℝ)) ≤ E
  norm : ∀ i j, Op (F.A i j) (Real.exp (R * E / b.t))
  least : ∀ i, -(R * E) ≤ b.t * Real.log ‖F.score i‖

variable {F} {b : VolumeData} {k R E : ℝ} (h : F.Control b k R E)

namespace Control

include h

omit [Nonempty I] [Nonempty X] [Nonempty J] in
/-- The temperature itself is no larger than the signal radius. -/
theorem temperature : b.t ≤ R :=
  (le_mul_of_one_le_right b.tpos.le h.scale).trans h.small

omit [Nonempty I] [Nonempty X] [Nonempty J] in
/-- True even for one-dimensional registers. -/
theorem pos : 0 < R := b.tpos.trans_le h.temperature

omit [Nonempty I] in
/-- The complete port dimension in the quadratic motion term,
including all flags, is harmless. -/
theorem correction :
    (E * (b.t * k)) ^ 2 * Real.log (Fintype.card F.gen.portLayout.port) ≤
      R ^ 2 * (2 * E ^ 3) := by
  have hq := pow_le_pow_left₀
    (mul_nonneg b.tpos.le (zero_le_one.trans h.scale)) h.small 2
  have hf := (mul_le_mul_of_nonneg_left h.flags (sq_nonneg (b.t * k))).trans
    (mul_le_mul_of_nonneg_right hq h.size)
  rw [F.log_ports, mul_pow, mul_assoc, mul_add ((b.t * k) ^ 2)]
  refine (mul_le_mul_of_nonneg_left (add_le_add h.dim hf) (sq_nonneg E)).trans_eq ?_
  ring

omit [Nonempty I] [Nonempty X] [Nonempty J] in
/-- The two logarithms of the block counts are paid only once. -/
theorem cost :
    b.t * (Real.log (Fintype.card I * (Fintype.card J : ℝ)) + R * E / b.t) ≤
      R * (2 * E) := by
  rw [mul_add, mul_div_cancel₀ _ b.tpos.ne']
  linarith only [mul_le_mul_of_nonneg_left h.blocks b.tpos.le,
    mul_le_mul_of_nonneg_right h.temperature h.size]

/-- Uniform two-sided bound for an entire internal row, including
the score multipliers, all sites and every pivot. -/
theorem volume : |F.gen.vol b| ≤ R * (3 * E + E ^ 3) := by
  have hup := upper F.gen b h.pos (F.radius h.height) (F.op h.norm) h.cost
    (F.ratio.trans (add_le_add le_rfl h.flags)) h.correction
  rw [abs_le]
  have hE := h.size
  have hR := h.pos
  refine ⟨le_trans ?_ (F.volume_lower b h.least), hup.trans_eq (by ring)⟩
  rw [neg_le_neg_iff]
  gcongr
  linarith [show 0 ≤ E ^ 3 by positivity]

end Control

end Program

end
end SectionConjecture.LogBound.Scored
