import SectionConjecture.LogBound.Scored.Bank

/-!
# Pivot columns imply full row rank

Lemma 22.4 (`lem:fixed5`) and (22.3). The value of a pivot
column is fixed by its score and the original identity block. Lift a
vector through those columns one row block at a time.
-/

open Filter Topology MeasureTheory Set

namespace SectionConjecture.LogBound.Scored

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice
open scoped Matrix Classical

variable {X I J : Type} [Fintype X]

variable {B : Bank X}

/-- A scored row on the fixed bank, with a designated pivot column
for every row block. The scalar multiplier is already included in A. -/
structure Program (B : Bank X) (I J : Type) where
  A : I → J → Matrix X B.Leg ℂ
  pivot : I ↪ J
  score : I → ℂ
  ne : ∀ i, score i ≠ 0
  diag : ∀ i, A i (pivot i) = score i • B.W.gen.mat
  off : ∀ i j, i ≠ j → A i (pivot j) = 0

namespace Program

variable (F : Program B I J)

/-- Isolate the pivot columns with the same flag at every site. -/
def pivots : Program B I I where
  A i j := F.A i (F.pivot j)
  pivot := Function.Embedding.refl _
  score := F.score
  ne := F.ne
  diag := F.diag
  off := F.off

variable [Fintype I] [Fintype J]

/-- Full row rank holds without any restriction on the nonpivot
entries. -/
theorem surj : Surj (B.flat F.A) := by
  intro v
  choose u hu using fun i => B.W.gen.surj ((F.score i)⁻¹ • fun x => v (i, x))
  refine ⟨∑ i, (probe (B.pin (F.pivot i)))ᵀ *ᵥ u i, ?_⟩
  rw [Matrix.mulVec_sum]
  funext ⟨i, x⟩
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · rw [B.action, F.diag, Matrix.smul_mulVec, hu i, smul_inv_smul₀ (F.ne i)]
  · intro j _ hj
    rw [B.action, F.off i j (Ne.symm hj), Matrix.zero_mulVec]
    rfl
  · simp

/-- The actual presentation used in the hub volume. -/
def gen [Nonempty J] : Gen (I × X) :=
  Gen.mk (B.layout J) (B.flat F.A) F.surj

end Program

end
end SectionConjecture.LogBound.Scored
