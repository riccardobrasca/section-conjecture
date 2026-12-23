import SectionConjecture.LogBound.Scored.Program

/-!
# Sectors of the reduced row matrix

Lemma 22.4 (`lem:fixed5`). Select exactly the pivot labels at
all sites. The nonzero entries in the result determine the hub
sector at every site of the bank.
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

/-- Read the pivot columns by relabelling all flags, including
those off the support. This is a local isometric inclusion. -/
def pick [Fintype J] [Nonempty J] : Columns F.pivots.gen F.gen where
  f := Prod.map id (fun t => F.pivot ∘ t)
  loc := by
    rintro y _ _ ⟨h, h'⟩
    exact ⟨h, fun t he => congrArg F.pivot (h' t he)⟩
  inj := Function.injective_id.prodMap F.pivot.injective.comp_left
  score := 1
  nonzero := one_ne_zero
  eqn := by
    rintro ⟨i, x⟩ ⟨p, t⟩
    have he : F.pivot ∘ t = (fun _ => F.pivot (t B.anchor)) ↔
        t = (fun _ => t B.anchor) :=
      F.pivot.injective.comp_left.eq_iff
    simp only [gen, Bank.flat, pivots, Matrix.of_apply, Prod.map_apply, id_eq,
      Function.comp_apply, he, one_mul]

omit [Fintype I] [Nonempty I] in
/-- A nonzero pivot entry forces the row label onto every flag. -/
theorem label (x : I × X) (p : B.Port I) (h : B.flat F.pivots.A x p ≠ 0) :
    p.2 = fun _ => x.1 := by
  simp only [Bank.flat, Matrix.of_apply, pivots] at h
  split at h
  · rename_i he
    have hi : x.1 = p.2 B.anchor := by
      by_contra hn
      rw [F.off _ _ hn] at h
      exact h rfl
    rw [hi]
    exact he
  · exact (h rfl).elim

/-- The exact support test of [S] for the direct sum formula. -/
theorem tagged : F.pivots.gen.Tagged B.sites Prod.fst := by
  refine ⟨⟨_, B.anchor.2⟩, B.support, ?_⟩
  intro y hy x x' p q hp h h'
  have he : (p : B.Port I).2 ⟨y, hy⟩ = (q : B.Port I).2 ⟨y, hy⟩ := hp.2 ⟨y, hy⟩ rfl
  rw [F.label x p h, F.label x' q h'] at he
  exact he

/-- The slice at a pivot contains its scored identity product. -/
def slice (i : I) :
    Columns B.W.gen (F.pivots.gen.slice (Equiv.sigmaEquivProd I X) i) where
  f := B.pin i
  loc := by
    intro y p q h
    exact ⟨h, fun _ _ => rfl⟩
  inj := B.pin_injective i
  score := F.score i
  nonzero := F.ne i
  eqn := by
    intro x p
    change B.flat F.pivots.A (i, x) (B.pin i p) = _
    rw [B.flat_pin]
    exact congrArg (fun M : Matrix X B.Leg ℂ => M x p) (F.diag i)

/-- Lemma 22.4. The least pivot score is a global lower bound
on the volume of the full scored matrix. -/
theorem volume_lower [Nonempty X] [Fintype J] [Nonempty J] (b : VolumeData)
    {r : ℝ} (hs : ∀ i, r ≤ b.t * Real.log ‖F.score i‖) : r ≤ F.gen.vol b :=
  lower F.gen F.pivots.gen b F.pick rfl (Equiv.sigmaEquivProd I X) F.tagged
    (fun _ => B.W) F.slice hs

end Program

end
end SectionConjecture.LogBound.Scored
