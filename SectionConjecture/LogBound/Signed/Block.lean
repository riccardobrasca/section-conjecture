import SectionConjecture.LogBound.Signed.Means
import SectionConjecture.LogBound.Volume.Pivots

/-!
# The arithmetic test of two scored tensors

Equations (22.2), (23.1)–(23.3) and §23.7. Before the unit
tuple is selected, the matched receiver entries are hub suprema.
For H the positive input can be an upper bound on the specialized
value. The negative input is the matched internal test.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Signed

noncomputable section

open Flags Volume

variable {n : ℕ} {Rp Rc : ℝ}

/-- One calculation at one cloud index, for the whole population
of lifts, markings and windows. Targets are means in signal units.
The extra complex list is used on H. -/
structure Block (n : ℕ) where
  receiver : Terms n
  source : Terms n
  internal : Fin n → ℝ
  E : ℝ
  F : ℝ

namespace Block

variable (x : Block n)

/-- Substitute a positive receiver row and form all four means. -/
def read (Rp Rc : ℝ) (v : Fin n → ℝ) : Means where
  pPlus := score Rp v
  pMinus := score Rp x.receiver.minus
  cPlus := score Rc x.source.plus
  cMinus := score Rc x.source.minus

/-- Error before the restoring factor of (22.2). In particular
the third term of the arc is formed after the full mean. -/
def error (Rp Rc : ℝ) (j : Test) : ℝ :=
  let y := x.read Rp Rc x.receiver.plus
  if j = .H then y.arc x.E x.F (score Rc x.internal) else y.common x.E x.F

/-- The cost used in a first-moment estimate is nonnegative. -/
theorem nonneg (Rp Rc : ℝ) (j : Test) : 0 ≤ x.error Rp Rc j := by
  simp only [error, Means.arc, Means.common]
  split <;> positivity

/-- The pointwise upper estimate for specialized evaluations can
be used before choosing the ordinary tuple at p. -/
theorem arc_le {v : Fin n → ℝ} (hR : 0 < Rp) (h : ∀ i, v i ≤ x.receiver.plus i) :
    (x.read Rp Rc v).arc x.E x.F (score Rc x.internal) ≤ x.error Rp Rc .H := by
  simp only [error, ite_true, Means.arc, read]
  have hv : score Rp v ≤ score Rp x.receiver.plus :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (h i) hR.le) (by positivity)
  gcongr

/-- At the common centre all four means are read without change. -/
theorem common {j : Test} (hj : j ≠ .H) :
    (x.read Rp Rc x.receiver.plus).common x.E x.F = x.error Rp Rc j := by
  simp only [error, ite_eq_right hj]

end Block

end
end SectionConjecture.LogBound.Signed
