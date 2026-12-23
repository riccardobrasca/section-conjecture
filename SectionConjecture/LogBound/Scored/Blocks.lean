import SectionConjecture.LogBound.Scored.Bank

/-!
# Norm of the compact labelled row

Lemma 22.4 (`lem:fixed5`) and [S, lines 6321–6345]. Each
block is included by a pair of contractions. Thus the norm loss
can be taken to be the number of blocks alone.
-/

open Filter Topology MeasureTheory Set

namespace SectionConjecture.LogBound.Scored

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice
open scoped Matrix Classical

variable {X I J : Type} [Fintype X]

namespace Bank

variable (B : Bank X)

/-- Include one matrix block into its row and column label. -/
def block (i : I) (j : J) (M : Matrix X B.Leg ℂ) : Matrix (I × X) (B.Port J) ℂ :=
  (probe (Prod.mk i))ᵀ * M * probe (B.pin j)

private theorem block_apply (i i' : I) (j : J) (M : Matrix X B.Leg ℂ)
    (x : X) (p : B.Port J) :
    B.block i j M (i', x) p = if i = i' ∧ B.pin j p.1 = p then M x p.1 else 0 := by
  rcases p with ⟨p,t⟩
  by_cases hi : i = i'
  · subst i'
    by_cases ht : (fun _ : B.sites => j) = t
    · subst t
      simp [block, Matrix.mul_apply, probe_apply, pin]
    · simp [block, Matrix.mul_apply, probe_apply, pin, ht]
  · simp [block, Matrix.mul_apply, probe_apply, pin, hi]

variable [Fintype I] [Fintype J]

/-- Every off-diagonal flag tuple vanishes. A synchronized tuple
selects its unique block. -/
theorem blocks (A : I → J → Matrix X B.Leg ℂ) :
    B.flat A = ∑ p : I × J, B.block p.1 p.2 (A p.1 p.2) := by
  ext ⟨i,x⟩ p
  rw [Matrix.sum_apply, Finset.sum_eq_single (i, p.2 B.anchor)]
  · rw [block_apply]
    simp [flat, pin, Prod.ext_iff, eq_comm]
  · rintro ⟨i',j⟩ _ h
    rw [block_apply]
    apply ite_eq_right
    rintro ⟨hi, hj⟩
    exact h (Prod.ext hi (congrArg (fun z : B.Port J => z.2 B.anchor) hj))
  · simp

/-- A uniform block bound gives a bound independent of both the port
dimension and the number of flag tuples. -/
theorem flat_op {A : I → J → Matrix X B.Leg ℂ} {a : ℝ} (h : ∀ i j, Op (A i j) a) :
    Op (B.flat A) (Fintype.card I * Fintype.card J * a) := by
  have hb (p : I × J) : Op (B.block p.1 p.2 (A p.1 p.2)) a := by
    have hi : Function.Injective (Prod.mk p.1 : X → I × X) := fun _ _ he => congrArg Prod.snd he
    simpa only [block, one_mul, mul_one] using
      (((probe_op hi).transpose.mul (h p.1 p.2)).mul (probe_op (B.pin_injective p.2)))
  rw [B.blocks]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, nsmul_eq_mul]
    using Op.sum Finset.univ (fun p _ => hb p)

end Bank

end
end SectionConjecture.LogBound.Scored
