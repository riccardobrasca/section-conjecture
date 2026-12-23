import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Filter.Cofinite
import Mathlib.Topology.Bases
import Mathlib.Topology.Irreducible

namespace SectionConjecture.Phase2

open Filter Set

/-- In a second-countable space, points of a set whose closure contains an
irreducible set can be chosen to eventually avoid every closed set that fails
to contain the irreducible set. This is the initial sequence choice in the
proof of the sequence-implies-nondensity proposition of the Zilber–Pink preprint. -/
theorem exists_sequence_avoiding_closed {α : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] {X S : Set α} (hX : IsIrreducible X) (hS : X ⊆ closure S) :
    ∃ f : ℕ → α, (∀ n, f n ∈ S) ∧
      ∀ Z : Set α, IsClosed Z → ¬ X ⊆ Z → ∀ᶠ n in atTop, f n ∉ Z := by
  classical
  obtain ⟨b, hb⟩ := TopologicalSpace.exists_seq_basis (α := α)
  -- Basis opens missing X impose no condition on the finite intersection.
  let U (n : ℕ) : Set α := if (X ∩ b n).Nonempty then b n else univ
  have hU (n : ℕ) : IsOpen (U n) ∧ (X ∩ U n).Nonempty := by
    dsimp only [U]
    split_ifs with h
    · exact ⟨hb.isOpen (mem_range_self n), h⟩
    · exact ⟨isOpen_univ, by simpa only [inter_univ] using hX.nonempty⟩
  let V : ℕ → Set α := Nat.rec univ (fun n Vn ↦ Vn ∩ U n)
  have hV (n : ℕ) : IsOpen (V n) ∧ (X ∩ V n).Nonempty := by
    induction n with
    | zero =>
      change IsOpen (univ : Set α) ∧ (X ∩ univ).Nonempty
      exact ⟨isOpen_univ, by simpa only [inter_univ] using hX.nonempty⟩
    | succ n ih =>
      exact ⟨ih.1.inter (hU n).1, hX.isPreirreducible (V n) (U n) ih.1 (hU n).1 ih.2 (hU n).2⟩
  have hVsub (j n : ℕ) (hj : j < n) : V n ⊆ U j := by
    induction n with
    | zero => omega
    | succ n ih =>
      change V n ∩ U n ⊆ U j
      by_cases hj' : j < n
      · exact inter_subset_left.trans (ih hj')
      · have : j = n := by omega
        subst j
        exact inter_subset_right
  have hVS (n : ℕ) : ∃ a : α, a ∈ V n ∧ a ∈ S := by
    obtain ⟨a, haX, haV⟩ := (hV n).2
    exact mem_closure_iff.mp (hS haX) (V n) (hV n).1 haV
  choose f hfv hfs using hVS
  refine ⟨f, hfs, fun Z hZ hXZ ↦ ?_⟩
  obtain ⟨a, haX, haZ⟩ := not_subset.mp hXZ
  obtain ⟨W, ⟨j, rfl⟩, haW, hW⟩ :=
    hb.exists_subset_of_mem_open (show a ∈ Zᶜ from haZ) hZ.isOpen_compl
  have hUb : U j = b j := ite_eq_left ⟨a, haX, haW⟩
  filter_upwards [eventually_ge_atTop (j + 1)] with n hn
  exact hW (hUb ▸ hVsub j n hn (hfv n))

/-- A finite-valued labeling of a sequence admits a constant subsequence.
The subsequence retains membership in the original set and eventual avoidance
of each closed set in the original avoidance condition. -/
theorem exists_constant_subsequence_avoiding_closed {α β : Type*} [TopologicalSpace α]
    [Finite β] {X S : Set α} {f : ℕ → α} (hmem : ∀ n, f n ∈ S)
    (havoid : ∀ Z : Set α, IsClosed Z → ¬ X ⊆ Z → ∀ᶠ n in atTop, f n ∉ Z)
    (label : ℕ → β) :
    ∃ (j : ℕ → ℕ) (b : β), StrictMono j ∧ (∀ n, label (j n) = b) ∧
      (∀ n, f (j n) ∈ S) ∧ ∀ Z : Set α, IsClosed Z → ¬ X ⊆ Z → ∀ᶠ n in atTop, f (j n) ∉ Z := by
  obtain ⟨b, hb⟩ := Finite.exists_infinite_fiber label
  have hb' : ∃ᶠ n in atTop, label n = b :=
    Nat.frequently_atTop_iff_infinite.mpr (infinite_coe_iff.mp hb)
  obtain ⟨j, hj, hjb⟩ := extraction_of_frequently_atTop hb'
  exact ⟨j, b, hj, hjb, fun n ↦ hmem (j n), fun Z hZ hXZ ↦
    hj.tendsto_atTop.eventually (havoid Z hZ hXZ)⟩

end SectionConjecture.Phase2
