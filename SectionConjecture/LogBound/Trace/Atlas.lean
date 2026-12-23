import SectionConjecture.LogBound.Trace.Chart

/-!
# Descent of the marked mean to the torus

Lemma 22.4 (`lem:fixed5`). Use the permutations on translated
overlaps to define a periodic function upstairs. Prove its
plurisubharmonicity by local disk tests.
-/

open Filter Topology MeasureTheory Set

namespace SectionConjecture.LogBound.Trace

noncomputable section

variable {g : ℕ} {S : Set (Space g)} {B : Basis g} {R M : ℝ}

attribute [local instance] Chart.fin Chart.ne

/-- Trivializing neighborhoods with the continuation rule for
the list of internal generators. -/
structure Atlas (B : Basis g) (S : Set (Space g)) where
  chart : S → Chart g
  nhds : ∀ x : S, (chart x).domain ∈ 𝓝 x.val
  sub : ∀ x : S, (chart x).domain ⊆ S
  overlap : ∀ (a b : S) (x : Space g) (n : Fin (2 * g) → ℤ), x ∈ (chart a).domain →
    x + period B n ∈ (chart b).domain →
    ∃ e : (chart a).I ≃ (chart b).I,
      ∀ i, ((chart a).sheet i).value x = ((chart b).sheet (e i)).value (x + period B n)

namespace Atlas

variable (A : Atlas B S)

/-- Single function for all points of the fibre. The zero extension
only serves to specify a periodic function outside the open set. -/
def value (R : ℝ) (x : Space g) : ℝ := by
  classical
  exact if h : x ∈ S then (A.chart ⟨x, h⟩).mean R x else 0

/-- Every chart computes the same function on its whole domain. -/
theorem formula (R : ℝ) (a : S) : EqOn (A.value R) ((A.chart a).mean R) (A.chart a).domain := by
  classical
  intro x hx
  have hs := A.sub a hx
  let b : S := ⟨x, hs⟩
  have hb : x ∈ (A.chart b).domain := mem_of_mem_nhds (A.nhds b)
  have hz : x + period B 0 = x := by
    simp [period]
    rfl
  obtain ⟨e, he⟩ := A.overlap b a x 0 hb (hz.symm ▸ hx)
  rw [value, dite_eq_left hs]
  exact Chart.mean_eq _ R e (by simpa only [hz] using he)

/-- The transition on translated charts gives exact periodicity. -/
theorem periodic (R : ℝ) (hS : ∀ n x, x + period B n ∈ S ↔ x ∈ S) :
    Periodic B (A.value R) := by
  classical
  intro n x
  by_cases hx : x ∈ S
  · let a : S := ⟨x, hx⟩
    let b : S := ⟨x + period B n, (hS n x).mpr hx⟩
    have ha : x ∈ (A.chart a).domain := mem_of_mem_nhds (A.nhds a)
    have hb : x + period B n ∈ (A.chart b).domain := mem_of_mem_nhds (A.nhds b)
    obtain ⟨e, he⟩ := A.overlap a b x n ha hb
    rw [A.formula R a ha, A.formula R b hb]
    exact (Chart.mean_eq _ R e he).symm
  · simp only [value, dite_eq_right (mt (hS n x).mp hx), dite_eq_right hx]

/-- The unnormalized estimate is required only on the charts.
The average satisfies the same normalized estimate. -/
theorem bound (hR : 0 < R) (h : ∀ a : S, ∀ i, |((A.chart a).sheet i).value a| ≤ R * M) :
    ∀ x ∈ S, |A.value R x| ≤ M := by
  intro x hx
  rw [value, dite_eq_left hx]
  exact Chart.bound _ hR (h ⟨x, hx⟩)

/-- The mean passes the local submean tests with only a lower
bound on its limiting values. -/
theorem psh (hR : 0 < R) (h : ∀ x ∈ S, -M ≤ A.value R x) : PshOn (A.value R) S := by
  refine Lines.psh_of_locally ?_ h
  intro x hx
  let a : S := ⟨x, hx⟩
  exact ⟨_, A.nhds a, A.sub a, ((A.chart a).lines hR).congr (A.formula R a)⟩

end Atlas

/-- A measured moving endpoint can be evaluated in the descended function.
Only upper semicontinuity on the domain and the zero extension are used. -/
theorem Atlas.measurable {A : Atlas B S} (hf : PshOn (A.value R) S) :
    Measurable (A.value R) := by
  have hs : IsOpen S := isOpen_iff_mem_nhds.mpr fun x hx =>
    mem_of_superset (A.nhds ⟨x, hx⟩) (A.sub ⟨x, hx⟩)
  refine measurable_of_restrict_of_restrict_compl hs.measurableSet ?_ ?_
  · exact (upperSemicontinuousOn_univ_iff.mp
      (hf.1.comp continuous_subtype_val.continuousOn (fun x _ => x.property))).measurable
  · have he : Sᶜ.domRestrict (A.value R) = fun _ => (0 : ℝ) := by
      funext x
      exact dite_eq_right x.property
    rw [he]
    exact measurable_const

end
end SectionConjecture.LogBound.Trace
