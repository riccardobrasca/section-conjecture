import SectionConjecture.LogBound.Signed.Evaluation
import SectionConjecture.LogBound.Volume.Comparison

/-!
# The signed tests on a fixed finite mesh

Sections 23.7–23.8. A single arithmetic success controls the
means at each of the prescribed thresholds. Take both cloud
limits at the chosen phase and units before using the two pivot
identities from Lemma 22.2 (`lem:pivot`).
-/

open Filter Topology

namespace SectionConjecture.LogBound.Signed

noncomputable section

open Flags Volume

variable {n : ℕ}

open Hubs UnitGrid

variable {p h d j : ℕ} [Fact p.Prime] {U : Ultrafilter ℕ} {ok : ℕ → ℕ → Prop}
  {L : Lists p h d U ok} {u : ∀ i ν, Torus p (L.dim i ν)} {ν : Request h d}

variable {ι : Type*} {A : ι → Decay} {σ : ℝ} {τ : Thresholds A σ} {a : Test}

/-- The list at fixed scale, replica and orbit position, in one
order of the operands. The list itself requires no units. -/
structure Trials (n : ℕ) (τ : Thresholds A σ) where
  weight : τ.mesh.Q → ℝ
  positive : ∀ q, 0 < weight q
  block : τ.mesh.Q → ℕ → Block n

namespace Trials

variable (T : Trials n τ)

/-- Cost in units of the mesh allowance. The factor restores
the difference of the pivot volumes as a directed increment. -/
def cost (a : Test) (Rp Rc : ℝ) (q : τ.mesh.Q) (i : ℕ) :=
  T.weight q * (T.block q i).error Rp Rc a / τ.allowance

/-- At each threshold both pivot identities use the same factor.
The match to the arithmetic list can be verified after choosing
the tuple. -/
def Realized (L : Lists p h d U ok) (j : ℕ) (u : ∀ i ν, Torus p (L.dim i ν))
    (ν : Request h d) (a : Test) (P C : Operands n) : Prop :=
  ∀ q : τ.mesh.Q, ∃ b : Evaluation L j u ν a (T.block q),
    b.finite.Pivots P (T.weight q) q ∧ b.infinite.Pivots C (T.weight q) q

/-- The same tuple is used for all the thresholds. Only the
joint event at the current rotation is used in each estimate. -/
theorem tests {P C : Operands n} (hs : L.Chosen j u) (e : T.Realized L j u ν a P C)
    (h : ∀ᶠ i in U, ok i j → ∀ q, T.cost a P.R C.R q i ≤ 1) :
    τ.Tests P C a := by
  intro x hx
  let q : τ.mesh.Q := ⟨x, hx⟩
  obtain ⟨b, hp, hc⟩ := e q
  refine ⟨T.weight q, (T.positive q).le, b.finite, b.infinite, hp, hc,
    b.estimates hs P C (T.positive q) ?_⟩
  filter_upwards [h] with i hi ho
  exact (div_le_one τ.allowance_pos).mp (hi ho q)

end Trials

end
end SectionConjecture.LogBound.Signed
