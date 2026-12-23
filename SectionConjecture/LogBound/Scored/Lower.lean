import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ColumnCost
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Sector

/-!
# Lower bound from the scored pivot columns

Lemma 22.4 (`lem:fixed5`). Select the pivot blocks by a local
injection, apply the [S] formula for tagged sectors and read off
the price of the score in each sector. There is no cardinality loss.
-/

open Filter Topology MeasureTheory Set

namespace SectionConjecture.LogBound.Scored

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice

variable {X : Type} [Fintype X] [Nonempty X]

/-- A presentation of zero volume for every choice of the
temperature, price and side. -/
structure Wire (X : Type) [Fintype X] where
  gen : Gen X
  zero : ∀ b, gen.vol b = 0
  card : Fintype.card gen.portLayout.port = Fintype.card X
  op : Op gen.mat 1

namespace Wire

/-- The one-leg identity. -/
def atom (y : ℝ) (X : Type) [Fintype X] [Nonempty X] : Wire X :=
  ⟨Gen.wire y X, fun b => Gen.vol_wire b y, rfl, by
    classical
    rw [Gen.wire_mat]
    exact Op.one⟩

/-- Combine the identity wires for all the slots. -/
def prod {Y : Type} [Fintype Y] [Nonempty Y] (P : Wire X) (Q : Wire Y) : Wire (X × Y) :=
  ⟨P.gen.prod Q.gen, fun b => by rw [Gen.vol_prod, P.zero, Q.zero, add_zero],
    by
      change Fintype.card (P.gen.portLayout.port × Q.gen.portLayout.port) = _
      rw [Fintype.card_prod, P.card, Q.card, Fintype.card_prod],
    by
      have h := P.op.kronecker Q.op
      rw [one_mul] at h
      exact h⟩

/-- The specified row order of a pivot block can be arbitrary. -/
def reindex {Y : Type} [Fintype Y] (P : Wire X) (e : Y ≃ X) : Wire Y :=
  ⟨P.gen.rows e e.injective, fun b => by rw [Gen.vol_reindex, P.zero],
    P.card.trans (Fintype.card_congr e.symm), by
      have h := (probe_op e.injective).mul P.op
      rw [probe_mul, one_mul] at h
      exact h⟩

end Wire

/-- Restricting columns by a local injection and dividing a score out
of those columns costs at most the negative of its logarithmic price.
The discarded columns can be nonzero. -/
theorem pull (P F : Gen X) (b : VolumeData) (f : P.portLayout.port → F.portLayout.port)
    (hf : P.portLayout.net.Local F.portLayout.net f) (hi : Function.Injective f)
    {c : ℂ} (hc : c ≠ 0) (he : ∀ i j, F.mat i (f j) = c * P.mat i j) :
    P.vol b + b.t * Real.log ‖c‖ ≤ F.vol b := by
  refine le_of_tendsto_of_tendsto' ((P.tends_fee b).add_const _) (F.tends_fee b) fun h => ?_
  have hl : (P.portLayout.scene (b.hub h) X).Local (F.portLayout.scene (b.hub h) X)
      (Prod.map id f) := by
    rintro z _ _ ⟨ha, hz⟩
    exact ⟨ha, hf.map wall z hz⟩
  have hu := b.price.pull_le hl (Function.injective_id.prodMap hi) (vec F.mat)
  have hvec : vec F.mat ∘ Prod.map id f = c • vec P.mat :=
    funext fun p => he p.1 p.2
  rw [hvec, b.price.smul] at hu
  have hρ := P.face_pos b h
  rw [Gen.face_eq] at hρ
  have hu' := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hc) _) hρ) hu
  rw [Real.log_mul (by positivity) hρ.ne', Real.log_rpow (norm_pos_iff.mpr hc)] at hu'
  rw [Gen.fee, Gen.fee, Gen.face_eq, Gen.face_eq]
  linarith only [hu']

variable {I : Type} [Fintype I] {D : I → Type} [∀ i, Fintype (D i)]

/-- A lower bound on every pivot sector suffices for the full
pivot presentation since the direct sum correction is nonnegative. -/
theorem tagged_min (P : Gen X) (b : VolumeData) {s : Finset ℝ} (e : Sigma D ≃ X)
    (ht : P.Tagged s (fun x => (e.symm x).1)) {r : ℝ}
    (hs : ∀ i, r ≤ (P.slice e i).vol b) : r ≤ P.vol b := by
  have hu : (Fintype.card X : ℝ) * r ≤ ∑ i, (P.slice e i).total b := by
    have hc : (Fintype.card X : ℝ) = ∑ i, (Fintype.card (D i) : ℝ) := by
      rw [← Fintype.card_congr e, Fintype.card_sigma, Nat.cast_sum]
    rw [hc, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card X : ℝ) by positivity)
  change _ ≤ P.total b
  rw [Gen.Tagged.total (e := e) ht b]
  exact hu.trans (le_add_of_nonneg_right (mul_nonneg
    (div_nonneg width_wall_nonneg (by norm_num))
    (SumAsymptotics.income_nonneg (fun _ => Nat.cast_nonneg _))))

/-- A locally indexed scaled copy of one presentation inside another.
A local column map acts independently on ports at each site. -/
structure Columns (P F : Gen X) where
  f : P.portLayout.port → F.portLayout.port
  loc : P.portLayout.net.Local F.portLayout.net f
  inj : Function.Injective f
  score : ℂ
  nonzero : score ≠ 0
  eqn : ∀ i j, F.mat i (f j) = score * P.mat i j

/-- Lower bound from the scored identity blocks. The pivot sector
labels are detected only where the pivot entries are nonzero. -/
theorem lower [∀ i, Nonempty (D i)] (F P : Gen X) (b : VolumeData)
    (cols : Columns P F) (hc : cols.score = 1)
    {s : Finset ℝ} (e : Sigma D ≃ X) (ht : P.Tagged s (fun x => (e.symm x).1))
    (W : ∀ i, Wire (D i)) (pivot : ∀ i, Columns (W i).gen (P.slice e i))
    {r : ℝ} (hs : ∀ i, r ≤ b.t * Real.log ‖(pivot i).score‖) :
    r ≤ F.vol b := by
  have h := pull P F b cols.f cols.loc cols.inj cols.nonzero cols.eqn
  simp only [hc, norm_one, Real.log_one, mul_zero, add_zero] at h
  refine le_trans (tagged_min P b e ht ?_) h
  intro i
  have hi := pull _ _ b (pivot i).f (pivot i).loc (pivot i).inj
    (pivot i).nonzero (pivot i).eqn
  rw [(W i).zero, zero_add] at hi
  exact (hs i).trans hi

end
end SectionConjecture.LogBound.Scored
