import SectionConjecture.LogBound.Signed.Block
import SectionConjecture.LogBound.Signed.Hub
import SectionConjecture.LogBound.Signed.Limits

/-!
# From arithmetic blocks to actual scores at the two places

Section 23.7, Lemma 22.2 (`lem:pivot`) and Corollary 23.5
(`cor:orduse`). The comparisons on H are upper bounds on the
positive specialized row at p. Its negative specialized row is
identified with the matched internal test at the chosen units.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Signed

noncomputable section

open Flags Volume

variable {n : ℕ}

open Hubs UnitGrid

variable {p h d j : ℕ} [Fact p.Prime] {U : Ultrafilter ℕ} {ok : ℕ → ℕ → Prop}
  {L : Lists p h d U ok} {u : ∀ i ν, Torus p (L.dim i ν)} {ν : Request h d}

variable {z : ℕ → Block n} {a : Test} {w η : ℝ}

/-- One actual evaluation at the prescribed tuple. The source
rows do not change with this choice. All limits use the same
ultrafilter as the list of unit tests. -/
structure Evaluation (L : Lists p h d U ok) (j : ℕ) (u : ∀ i ν, Torus p (L.dim i ν))
    (ν : Request h d) (a : Test) (z : ℕ → Block n) where
  actual : ℕ → Terms n
  ordinary : a ≠ .H → ∀ t, Matched L j u ν
    (fun i => (z i).receiver.plus t) (fun i => (actual i).plus t)
  upper : a = .H → ∀ᶠ i in U, ok i j → ∀ t, (actual i).plus t ≤ (z i).receiver.plus t
  negative : ∀ t, Matched L j u ν
    (fun i => (z i).receiver.minus t) (fun i => (actual i).minus t)
  finite : Terms n
  infinite : Terms n
  fp : ∀ t, Tendsto (fun i => (actual i).plus t) U.toFilter (𝓝 (finite.plus t))
  fm : ∀ t, Tendsto (fun i => (actual i).minus t) U.toFilter (𝓝 (finite.minus t))
  cp : ∀ t, Tendsto (fun i => (z i).source.plus t) U.toFilter (𝓝 (infinite.plus t))
  cm : ∀ t, Tendsto (fun i => (z i).source.minus t) U.toFilter (𝓝 (infinite.minus t))

namespace Evaluation

variable (b : Evaluation L j u ν a z)

/-- Use an actual value for a specialized positive row and a
supremum for every matched positive row. -/
def positive (i : ℕ) : Fin n → ℝ :=
  if a = .H then (b.actual i).plus else (z i).receiver.plus

/-- The suprema in the matched tests have exactly the limiting
volumes of the actual evaluation at the receiver. -/
theorem reads (hs : L.Chosen j u) (p c : Operands n) (hw : 0 ≤ w) :
    Reads U (fun i => (z i).read p.R c.R (b.positive i))
      (b.finite.pair b.infinite p c hw) := by
  refine ⟨?_, matched_score b.negative hs b.fm p.R,
    tendsto_score b.cp c.R, tendsto_score b.cm c.R⟩
  by_cases ha : a = .H
  · simp only [Block.read, positive, ite_eq_left ha]
    exact tendsto_score b.fp p.R
  · simp only [Block.read, positive, ite_eq_right ha]
    exact matched_score (b.ordinary ha) hs b.fp p.R

/-- At an arithmetic success the estimate of the sampled block
gives the required signed estimate for the actual cloud limits. -/
theorem estimates (hs : L.Chosen j u) (p c : Operands n) (hw : 0 < w)
    (h : ∀ᶠ i in U, ok i j → w * (z i).error p.R c.R a ≤ η) :
    (a = .H → (b.finite.pair b.infinite p c hw.le).Arc η) ∧
    (a ≠ .H → (b.finite.pair b.infinite p c hw.le).Common η) := by
  have hr := b.reads hs p c hw.le
  constructor
  · intro ha
    apply hr.arc (E := fun i => (z i).E) (F := fun i => (z i).F)
      (b := fun i => score c.R (z i).internal) hw
    filter_upwards [hs, b.upper ha, h] with i hi hu he
    rw [positive, ite_eq_left ha]
    rw [ha] at he
    exact (mul_le_mul_of_nonneg_left
      ((z i).arc_le p.positive (hu hi.1)) hw.le).trans (he hi.1)
  · intro ha
    apply hr.common (E := fun i => (z i).E) (F := fun i => (z i).F)
    filter_upwards [hs, h] with i hi he
    rw [positive, ite_eq_right ha, Block.common _ ha]
    exact he hi.1

end Evaluation

end
end SectionConjecture.LogBound.Signed
