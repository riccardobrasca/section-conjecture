import SectionConjecture.LogBound.Taps.Family

/-!
# Changing the quotient labels on a tapped flag

Lemmas 21.4–21.5 (`lem:permfix`, `lem:fixD`). The two
markings can give genuinely different partitions. Use the
bijections on their quotients at the corresponding sites.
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

/-- All labels apart from the independent zero-site coordinate. -/
def hub (F : Flag X) (x : X) : F.layout.port :=
  (x, fun j => F.π j x)

/-- A simultaneous relabelling of the hub and its heated ports. -/
def Link (F G : Flag X) (g : Equiv.Perm X) : Prop :=
  ∃ q : F.layout.port ≃ G.layout.port,
    F.layout.net.Local G.layout.net q ∧ G.layout.net.Local F.layout.net q.symm ∧
    ∀ x, q (hub F x) = hub G (g x)

/-- Reverse the change of marking. -/
theorem Link.symm (h : Link F G g) : Link G F g.symm := by
  obtain ⟨q, a, b, c⟩ := h
  refine ⟨q.symm, b, a, fun x => q.symm_apply_eq.mpr ?_⟩
  simp only [c, Equiv.apply_symm_apply]

/-- A bijection on each quotient is sufficient. No surjectivity
of the maps to the product of the quotients is needed. -/
theorem levels {J : Type} [Fintype J] {Q R : J → Type}
    [∀ j, Fintype (Q j)] [∀ j, Fintype (R j)]
    [∀ j, Nonempty (Q j)] [∀ j, Nonempty (R j)]
    (π : ∀ j, X → Q j) (ρ : ∀ j, X → R j) (a : ℝ) (t : J → ℝ)
    (h : ∀ j, ∃ e : Q j ≃ R j, ∀ x, e (π j x) = ρ j (g x)) :
    Link (.mk J Q π a t) (.mk J R ρ a t) g := by
  choose e he using h
  refine ⟨g.prodCongr (Equiv.piCongrRight e), ?_, ?_, ?_⟩
  · intro s x y hxy
    exact ⟨fun k => congrArg g (hxy.1 k), fun j k => congrArg (e j) (hxy.2 j k)⟩
  · intro s x y hxy
    exact ⟨fun k => congrArg g.symm (hxy.1 k), fun j k => congrArg (e j).symm (hxy.2 j k)⟩
  · intro x
    exact Prod.ext rfl (funext fun j => he j x)

end
end SectionConjecture.LogBound.TapChanges
