import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Algebraic.Cardinality
import OAI.AlgebraicGeometry.ZilberPink.AG.SchemeCountable
import OAI.NumberTheory.ShaAV.Statement.AbVar

/-!
# Countability for the Zariski avoidance sequence

At the start of `prop:sequence-implies-nondensity`, a sequence in a dense
subset of an irreducible variety over the algebraic numbers must eventually
avoid every proper closed subset. The closed subsets form a countable family.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory TopologicalSpace

/-- In a second-countable Noetherian space there are only countably many closed subsets. -/
theorem countable_isClosed_of_secondCountable (X : Type*) [TopologicalSpace X]
    [NoetherianSpace X] [SecondCountableTopology X] : {Z : Set X | IsClosed Z}.Countable := by
  have ho := OAI.AlgebraicGeometry.ZilberPink.AG.countable_isOpen X
  refine (ho.image fun U ↦ Uᶜ).mono ?_
  intro Z hZ
  exact ⟨Zᶜ, (show IsClosed Z from hZ).isOpen_compl, compl_compl Z⟩

/-- The underlying space of a finite-type scheme over a countable field has
only countably many closed subsets. -/
theorem countable_isClosed_of_finiteType {k : Type} [Field k] [Countable k]
    {X : Scheme} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [CompactSpace X] :
    {Z : Set X | IsClosed Z}.Countable := by
  let : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian f }
  let : SecondCountableTopology X := OAI.AlgebraicGeometry.ZilberPink.AG.second_scheme f
  exact countable_isClosed_of_secondCountable X

private theorem countable_algebraic_rat (k : Type) [Field k] [Algebra ℚ k]
    [Algebra.IsAlgebraic ℚ k] : Countable k :=
  Cardinal.mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ k).trans (by simp))

/-- The Zariski topology of an abelian variety over an algebraic extension of
the rationals is second countable. -/
theorem secondCountableTopology_abVar {k : Type} [Field k] [Algebra ℚ k]
    [Algebra.IsAlgebraic ℚ k] (G : SAV.AbVar k) : SecondCountableTopology G.sch.left := by
  let : Countable k := countable_algebraic_rat k
  let : CompactSpace G.sch.left := QuasiCompact.compactSpace_of_compactSpace G.sch.hom
  exact OAI.AlgebraicGeometry.ZilberPink.AG.second_scheme G.sch.hom

/-- The closed subsets of an abelian variety over an algebraic extension of
the rationals form a countable family. -/
theorem countable_isClosed_abVar {k : Type} [Field k] [Algebra ℚ k]
    [Algebra.IsAlgebraic ℚ k] (G : SAV.AbVar k) : {Z : Set G.sch.left | IsClosed Z}.Countable := by
  let : Countable k := countable_algebraic_rat k
  let : CompactSpace G.sch.left := QuasiCompact.compactSpace_of_compactSpace G.sch.hom
  exact countable_isClosed_of_finiteType G.sch.hom

end SectionConjecture.Standard
