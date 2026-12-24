import SectionConjecture.LogBound.TapChanges.Link

/-!
# Cost of the relabelling on the two clouds

Lemmas 21.4–21.5 (`lem:permfix`, `lem:fixD`). Use
the inverse bijection on the ports in the solution operator.
The bound is independent of all representation sizes.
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

variable {X : Type} [Fintype X] [Nonempty X]
    {F G : Flag X} {g : Equiv.Perm X}

/-- The same move of the hub, with independent additional modes.
More generally the mode permutation can depend on the hub label. -/
theorem Link.witness [HasFullValueGroup] {Z : Type} [Fintype Z] [Nonempty Z]
    [DecidableEq (X × Z)] (h : Link F G g) (p : Equiv.Perm (X × Z))
    (hp : ∀ u, (p u).1 = g u.1) (t : ℝ) :
    ∃ B, ValuedColumnCost t (cloud (X × Z) F.layout) (cloud (X × Z) G.layout) B 0 ∧
      (gen (F.label Z)).pp.Action (gen (G.label Z)).pp (p.pmat ℂ) B := by
  obtain ⟨q, _, hq, he⟩ := h
  let f := p.symm.prodCongr q.symm
  have hl : (cloud (X × Z) G.layout).net.Local (cloud (X × Z) F.layout).net f := by
    intro s u v huv
    exact ⟨fun k => congrArg p.symm (huv.1 k), hq s huv.2⟩
  refine ⟨_, ValuedColumnCost.probe t hl, ?_⟩
  intro v x hx
  have hm : p.pmat ℂ = probe p.symm := by
    ext u w
    rw [Equiv.pmat_apply, probe_apply]
  rw [PP.sol_pp] at hx ⊢
  change probe (fun u => (u, F.label Z u)) *ᵥ v = x at hx
  change probe (fun u => (u, G.label Z u)) *ᵥ (probe f *ᵥ v) = _
  rw [← hx, hm, probe_mulVec, probe_mulVec, probe_mulVec, probe_mulVec]
  funext u
  change v (p.symm u, q.symm (hub G u.1)) = v (p.symm u, hub F (p.symm u).1)
  have hz : q.symm (hub G u.1) = hub F (p.symm u).1 := by
    apply q.symm_apply_eq.mpr
    rw [he, ← hp, Equiv.apply_symm_apply]
  rw [hz]

end
end SectionConjecture.LogBound.TapChanges
