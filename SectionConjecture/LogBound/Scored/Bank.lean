import SectionConjecture.LogBound.Scored.Lower
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ColumnCost

/-!
# The column label at the cloud sites

Lemma 22.4 (`lem:fixed5`), (22.3) and [S, lines 6321–6345].
Use the port space of the same identity product for every column.
There is one label at every site. The dimension cost of these extra
labels is independent of the size of the identity product.
-/

open Filter Topology MeasureTheory Set

namespace SectionConjecture.LogBound.Scored

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice
open scoped Matrix Classical

variable {X I J : Type} [Fintype X]

/-- The fixed wire product and the nonempty set of cloud sites.
The anchor is used only to read the label when the copies agree. -/
structure Bank (X : Type) [Fintype X] where
  W : Wire X
  sites : Finset ℝ
  anchor : sites
  cover : W.gen.portLayout.net.supp ⊆ (sites : Set ℝ)

namespace Bank

variable (B : Bank X)

/-- Original column coordinates of a single block. -/
abbrev Leg := B.W.gen.portLayout.port

/-- Full column coordinates with possibly different flags at distinct sites. -/
abbrev Port (J : Type) := B.Leg × (B.sites → J)

/-- Compact layout using the original ports once. -/
def layout (J : Type) [Fintype J] [Nonempty J] : PortLayout where
  port := B.Port J
  net := B.W.gen.portLayout.net.prod (Layout.shared (fun t : B.sites => (t : ℝ)) J)

/-- Column inclusion with a constant flag. -/
def pin (j : J) (p : B.Leg) : B.Port J := (p, fun _ => j)

/-- Projecting back to the original ports recovers the input. -/
theorem pin_injective (j : J) : Function.Injective (B.pin j) :=
  fun _ _ h => congrArg Prod.fst h

/-- The labelled row operator, zero on all unsynchronized columns. -/
def flat (A : I → J → Matrix X B.Leg ℂ) : Matrix (I × X) (B.Port J) ℂ :=
  Matrix.of fun i p => if p.2 = (fun _ => p.2 B.anchor)
    then A i.1 (p.2 B.anchor) i.2 p.1 else 0

/-- Read one block using its synchronized label. -/
theorem flat_pin (A : I → J → Matrix X B.Leg ℂ) (i : I) (j : J) (x : X) (p : B.Leg) :
    B.flat A (i, x) (B.pin j p) = A i j x p := by
  simp [flat, pin]

variable [Fintype J] [Nonempty J]

/-- Only the fixed cloud sites occur. -/
theorem support : (B.layout J).net.supp ⊆ (B.sites : Set ℝ) := by
  intro y hy
  rcases Layout.supp_prod _ _ hy with h | h
  · exact B.cover h
  obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (Layout.supp_pi _ h)
  have he : y = t.1 := Layout.supp_atom _ _ ht
  exact he.symm ▸ t.2

/-- The cost of all flag registers is multiplicative in the
number of sites. -/
theorem size : Fintype.card (B.layout J).port =
    Fintype.card B.Leg * Fintype.card J ^ B.sites.card := by
  change Fintype.card (B.Port J) = _
  simp [Port]

omit [Nonempty J] in
/-- A synchronized input to the row operator is exactly the
corresponding block column. -/
theorem action (A : I → J → Matrix X B.Leg ℂ) (i : I) (j : J)
    (x : X) (v : B.Leg → ℂ) :
    (B.flat A *ᵥ ((probe (B.pin j))ᵀ *ᵥ v)) (i, x) = (A i j *ᵥ v) x := by
  rw [Matrix.mulVec_mulVec, mul_probe]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, flat_pin]

end Bank

end
end SectionConjecture.LogBound.Scored
