import SectionConjecture.LogBound.TapChanges.Witness

/-!
# Transport between two families of tapped flags

Lemma 21.5 (`lem:fixD`). Use the same sequence of hub
permutations on the common and arc registers for any number
of extra modes.
-/

namespace SectionConjecture.LogBound.TapChanges

noncomputable section
open Matrix
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open Schanuel.ShiftedLattice Filter
open scoped Classical Kronecker ValuedScan
open Taps


variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι}
    {R S : Reg ι} {F G : Family W R} {g : ∀ i, Equiv.Perm (R i)}

/-- A relabelling at almost every index. -/
def Along (F G : Family W R) (g : ∀ i, Equiv.Perm (R i)) : Prop :=
  ∀ᶠ i in W.U, Link (F.flag i) (G.flag i) (g i)

/-- Reverse the relabelling on the same indices. -/
theorem Along.symm (h : Along F G g) : Along G F (fun i => (g i).symm) :=
  h.mono fun _ hi => hi.symm

/-- The permutation on the hub is independent of the modes. -/
def move (W : ValuedEnvironment ι) (S : Reg ι) (g : ∀ i, Equiv.Perm (R i)) :
    ValuedAction.Gate W (R.prod S) :=
  ValuedAction.Gate.perm W _ fun i => (g i).prodCongr (Equiv.refl (S i))

/-- Give the literal solution operator between the two tapped
lattices on a common register. -/
theorem Along.literal (h : Along F G g) (S : Reg ι) :
    (F.tapped S).Lit (G.tapped S) (move W S g).mat := by
  refine ⟨fun _ => 0, by simpa using W.mild_const 0, ?_⟩
  filter_upwards [h] with i hi
  exact hi.witness ((g i).prodCongr (Equiv.refl (S i))) (fun _ => rfl) (W.t i)

variable [ValuedLatticeLaws]

/-- Relabel the unshifted tapped lattice exactly. -/
theorem Along.push (h : Along F G g) (S : Reg ι) :
    (F.tapped S).lat.push (R.prod S).toFrame (move W S g).mat (move W S g).onto =
      (G.tapped S).lat := by
  refine ValuedLattice.push_eq_of_inverse (move W S g).right (h.literal S).lat_arrow ?_
  exact (h.symm.literal S).lat_arrow

variable {x y : ValuedOriginComponent W (R.prod S)} {a : ℝ}

/-- Equal shifts of the two tapped readings are transported
by the same isometry. -/
theorem Along.transfers (h : Along F G g)
    (hx : x.val = shift (F.tapped S).lat a) (hy : y.val = shift (G.tapped S).lat a) :
    (move W S g).act x = y := by
  apply Component.ext
  rw [ValuedAction.Gate.value, hx, hy, ValuedLattice.push_shift, h.push]

/-- The distance comparison holds for any tested point, with
the same passive registers on the two lists. -/
theorem Along.distance (h : Along F G g)
    (hx : x.val = shift (F.tapped S).lat a) (hy : y.val = shift (G.tapped S).lat a)
    (z : ValuedOriginComponent W (R.prod S)) :
    dist ((move W S g).act z) y = dist z x := by
  simpa only [h.transfers hx hy] using (move W S g).dist_eq z x

end
end SectionConjecture.LogBound.TapChanges
