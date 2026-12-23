import OAI.NumberTheory.Transcendence.Schanuel.Presentation.VolumeLimit
import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Motion

/-!
# An upper bound at a single hub height

Lemma 22.4 (`lem:fixed5`). Evaluate the infimum at the signal
radius R and move every port to that hub. This uses the pure tensor
formula at a single site. The Frobenius norm is bounded by the
operator norm times the square root of the row count.
-/

open Filter Topology MeasureTheory Set

namespace SectionConjecture.LogBound.Scored

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice

variable {X : Type} [Fintype X] [Nonempty X]

/-- Evaluate at the radius of the signal, moving every port directly
to the hub. The logarithmic dimension cost uses only the ports. -/
theorem together (F : Gen X) (b : VolumeData) (R d : ℝ)
    (hd : ∀ y ∈ F.portLayout.net.supp, dist (wall y) (b.hub R) ≤ d) :
    F.vol b ≤ b.t * Real.log (eu (vec F.mat)) +
      d * Real.log (Fintype.card F.portLayout.port) -
        (R + b.t / 2) * Real.log (Fintype.card X) := by
  classical
  have ht := tp_motion_le F.portLayout.net wall (fun _ => b.hub R) hd
  let L := (Layout.atom (b.hub R) X).prod (F.portLayout.net.map (fun _ => b.hub R))
  have hp : L.At (b.hub R) (vec F.mat) := by
    intro x y h
    exact congrArg _ (Prod.ext (h.1 rfl) (F.portLayout.net.separate fun s => h.2 s rfl))
  have he : b.price.log L (vec F.mat) = b.t * Real.log (eu (vec F.mat)) := by
    rw [Thermal.log, b.price.pure hp.pure, Real.log_rpow (eu_pos F.vec_ne)]
  have hu := (abs_le.mp (b.price.log_shift_right ht (Layout.atom (b.hub R) X) F.vec_ne)).2
  have hb : d * bits F.portLayout.port * Real.log 2 =
      d * Real.log (Fintype.card F.portLayout.port) := by
    rw [mul_assoc, bits, Nat.card_eq_fintype_card, Real.logb, div_mul_cancel₀ _
      (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  refine (F.vol_le b R).trans ?_
  rw [Gen.fee_eq, ← he, ← hb]
  exact sub_le_sub (sub_le_iff_le_add'.mp hu) le_rfl

omit [Nonempty X] in
/-- Sum over rows after testing the adjoint on the standard
basis. The dimension factor counts rows even for a very wide matrix. -/
theorem eu_sq_bound {Y : Type} [Fintype Y] {A : Matrix X Y ℂ} {a : ℝ} (h : Op A a) :
    eu (vec A) ^ 2 ≤ Fintype.card X * a ^ 2 := by
  classical
  have hr (i : X) : ∑ j, ‖A i j‖ ^ 2 ≤ a ^ 2 := by
    have he := h.conjTranspose.sq (Pi.single i (1 : ℂ))
    rw [eu_single, eu_sq] at he
    simpa [Matrix.mulVec_single] using he
  rw [eu_sq, Fintype.sum_prod_type]
  exact (Finset.sum_le_sum (fun i _ => hr i)).trans_eq (by simp)

/-- After moving to the hub at the signal radius, the dimension
term in the Euclidean bound cancels the temperature-dependent term
in the fee. The only dimension terms left come from moving the ports
and from the radius itself. -/
theorem op_upper (F : Gen X) (b : VolumeData) {R d N : ℝ}
    (hd : ∀ y ∈ F.portLayout.net.supp, dist (wall y) (b.hub R) ≤ d)
    (hop : Op F.mat (Real.exp N)) :
    F.vol b ≤ b.t * N + d * Real.log (Fintype.card F.portLayout.port) -
      R * Real.log (Fintype.card X) := by
  have hp : 0 < eu (vec F.mat) := eu_pos F.vec_ne
  have hu := Real.log_le_log (pow_pos hp 2) (eu_sq_bound hop)
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_exp] at hu
  norm_num only [Nat.cast_ofNat] at hu
  refine (together F b R d hd).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hu b.tpos.le]

/-- The horizontal motion to the chosen hub has a quadratic correction
in the height of the ports. -/
theorem travel (m : PortLayout) (b : VolumeData) {R Y : ℝ}
    (hR : 0 < R) (hY : m.rad ≤ Y) (y) (hy : y ∈ m.net.supp) :
    dist (wall y) (b.hub R) ≤ R + Y ^ 2 / (2 * R) := by
  have h := (m.le_rad ((m.mem_sites y).mpr (.inr hy))).trans hY
  have he : y ^ 2 ≤ Y ^ 2 := (sq_abs _).symm.trans_le
    (pow_le_pow_left₀ (abs_nonneg _) h 2)
  rw [dist_comm, VolumeData.hub, Side.dist_hub_wall, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hm := mul_div_cancel₀ (Y ^ 2) (show 2 * R ≠ 0 by positivity)
  nlinarith only [he, hm, sq_nonneg (Y ^ 2 / (2 * R))]

/-- Lemma 22.4. The row dimension cancels from the leading term.
Only the logarithm of the ratio and a quadratic error have to be
controlled uniformly. -/
theorem upper (F : Gen X) (b : VolumeData) {R Y N A B C : ℝ}
    (hR : 0 < R) (hY : F.portLayout.rad ≤ Y)
    (hop : Op F.mat (Real.exp N)) (hn : b.t * N ≤ R * A)
    (hc : Real.log (Fintype.card F.portLayout.port) ≤ Real.log (Fintype.card X) + B)
    (hw : Y ^ 2 * Real.log (Fintype.card F.portLayout.port) ≤ R ^ 2 * C) :
    F.vol b ≤ R * (A + B + C / 2) := by
  have hq : Y ^ 2 / (2 * R) * Real.log (Fintype.card F.portLayout.port) ≤ R * (C / 2) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * R)]
    linarith only [hw]
  refine (op_upper F b (travel _ _ hR hY) hop).trans ?_
  linarith only [hn, hq, mul_le_mul_of_nonneg_left hc hR.le]

end
end SectionConjecture.LogBound.Scored
