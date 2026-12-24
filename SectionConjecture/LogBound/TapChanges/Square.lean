import SectionConjecture.LogBound.TapChanges.Family

/-!
# Comparing the two ordered transports

Theorem 19.1 (`thm:pair5`), part (2), at the receiving
place. Use one square on the original matrices and a second
change only at the final reference.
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

variable [ValuedLatticeLaws]

/-- Commutativity of the literal matrices almost everywhere
implies exact commutativity on the whole origin component. -/
theorem square {P Q M N : ValuedAction.Gate W R}
    (e : ∀ᶠ i in W.U, P.mat i * M.mat i = N.mat i * Q.mat i)
    (x : ValuedOriginComponent W R) :
    P.act (M.act x) = N.act (Q.act x) := by
  apply Component.ext
  simp only [ValuedAction.Gate.value, ValuedLattice.push_push]
  exact ValuedLattice.push_congr _ e

variable {x y : ValuedOriginComponent W (R.prod S)} {a : ℝ}
    {P Q M D : ValuedAction.Gate W (R.prod S)}

/-- The first coordinate of the arc is obtained by applying M
to the common input. P and Q are the two transports along the
shared steps. Strip the terminal correction D at the arc reading. -/
theorem Along.compare (h : Along F G g)
    (e : ∀ᶠ i in W.U, P.mat i * M.mat i = (move W S g).mat i * Q.mat i)
    (hx : x.val = shift (F.tapped S).lat a)
    (hy : y.val = shift (G.tapped S).lat a)
    (hd : D.act y = y) (z : ValuedOriginComponent W (R.prod S)) :
    dist (D.act (P.act (M.act z))) y = dist (Q.act z) x := by
  rw [square e]
  apply Eq.trans _ (h.distance hx hy (Q.act z))
  simpa only [hd] using D.dist_eq ((move W S g).act (Q.act z)) y

end
end SectionConjecture.LogBound.TapChanges
