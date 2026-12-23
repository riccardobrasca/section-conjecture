import SectionConjecture.LogBound.Scored.Family
import SectionConjecture.LogBound.Trace.Internal

/-!
# A trace experiment built from scored rows

Lemma 22.4 (`lem:fixed5`). Transition permutations act on the
list of all lifts, markings and windows. The input bound concerns
only block norms, scores, sizes and site heights.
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

variable {ι : Type} {Λ : Trace.Basis g} {S : Set (Space g)}

/-- Local formulas for the scored blocks. Each index records one
lift, its marking and the window. -/
structure Sheets (B : Bank X) (I J ι : Type) (Λ : Trace.Basis g)
    (S : Set (Space g)) where
  V : S → Set (Space g)
  nhds : ∀ x : S, V x ∈ 𝓝 x.val
  sub : ∀ x, V x ⊆ S
  F : ∀ a, ι → Family B I J (V a)
  perm : ∀ (a b : S) (x : Space g) (n : Fin (2 * g) → ℤ), x ∈ V a →
    x + period Λ n ∈ V b → ∃ e : Equiv.Perm ι, ∀ i,
      ((F a i).P x).A = ((F b (e i)).P (x + period Λ n)).A

namespace Sheets

variable [Fintype I] [Fintype J] [Nonempty J] [Fintype ι] [Nonempty ι]

/-- The atlas supplied to the trace theorem, for one fixed local price. -/
def atlas (T : Sheets B I J ι Λ S) (b : VolumeData) : Trace.Atlas Λ S where
  chart a :=
    { domain := T.V a
      I := ι
      sheet i := (T.F a i).sheet b }
  nhds := T.nhds
  sub := T.sub
  overlap a a' x n hx hy := by
    obtain ⟨e, he⟩ := T.perm a a' x n hx hy
    exact ⟨e, fun i => (T.F a i).same b (he i)⟩

/-- Every evaluation is the normalized average over exactly the
original list. No new exception set is needed for the transition. -/
theorem mean (T : Sheets B I J ι Λ S) (b : VolumeData) (R : ℝ) (a : S)
    {x : Space g} (hx : x ∈ T.V a) :
    (T.atlas b).value R x = (Fintype.card ι : ℝ)⁻¹ *
      ∑ i, R⁻¹ * ((T.F a i).P x).gen.vol b := by
  exact (T.atlas b).formula R a hx

variable [Nonempty X] [Nonempty I]
  {U D : Set (Space g)} {β : Space g → ℝ} {k R E L : ℝ} {m : ℕ}

/-- Supply the experiment of Lemma 22.4 without assuming a volume
bound or a submean inequality. The block estimates are needed only
at the center of each chart. -/
def internal (T : Sheets B I J ι Λ {x | x ∈ U ∧ β x < L}) (b : VolumeData)
    (hR : 0 < R) (ctrl : ∀ x, ∀ i, ((T.F x i).P x).Control b k R E)
    (a : Space g) (good : Set (Index g m))
    (hd : ∀ i ∈ good, ∃ n, lift Λ m a i + period Λ n ∈ D) :
    Internal Λ D U β L (3 * E + E ^ 3) m where
  F := T.atlas b
  R := R
  pos := hR
  bound x i := (ctrl x i).volume
  a := a
  good := good
  compact := hd

end Sheets

end
end SectionConjecture.LogBound.Scored
