import SectionConjecture.LogBound.Flags.Schedule

/-!
# Numerical cost of the complex internal row

Lemma 22.4 (`lem:fixed5`) and §23.5. Use the reduced division
order in the angular trace estimate. The constant in the bound is
independent of the loss in its exponent.
-/

open Filter Topology MeasureTheory Set

namespace SectionConjecture.LogBound.Trace

noncomputable section

variable {M A c C s K L k l ε : ℝ} {m : ℕ}

/-- The depth term and the mesh term fit in the last row of (23.5).
The cost of the Kummer loss enters twice. -/
theorem rate (hM : 0 ≤ M) (hA : 0 ≤ A) (hc : 0 < c) (hC : 0 ≤ C)
    (hk : 1 ≤ k) (hl : 2 * l ≤ 1) (hε : 0 ≤ ε)
    (hK : K ≤ C * k) (hL : c * k ^ s ≤ L)
    (hm : 1 ≤ m) (hd : k ^ (l - ε) ≤ (m : ℝ)) :
    M * (A / L * (1 + max (K - Real.log m) 0 / (m : ℝ) ^ 2)) ≤
      M * (A / c * (1 + C)) * k ^ (1 - s - 2 * l + 2 * ε) := by
  have hk' : 0 < k := zero_lt_one.trans_le hk
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hl' : 0 ≤ Real.log m := Real.log_nonneg hm'
  have h₁ : max (K - Real.log m) 0 / (m : ℝ) ^ 2 ≤ C * k ^ (1 - 2 * (l - ε)) := by
    rw [Real.rpow_sub hk', Real.rpow_one, mul_div_assoc']
    have h₂ : k ^ (2 * (l - ε)) ≤ (m : ℝ) ^ 2 := by
      rw [two_mul, Real.rpow_add hk']
      exact (mul_self_le_mul_self (by positivity) hd).trans_eq (sq _).symm
    have h₀ : max (K - Real.log m) 0 ≤ C * k := max_le (by linarith) (by positivity)
    gcongr
  have h₃ : 1 + max (K - Real.log m) 0 / (m : ℝ) ^ 2 ≤ (1 + C) * k ^ (1 - 2 * (l - ε)) := by
    rw [add_mul, one_mul]
    exact add_le_add (Real.one_le_rpow hk (by linarith)) h₁
  have h₄ : 0 < c * k ^ s := by positivity
  calc
    _ ≤ M * (A / (c * k ^ s) * ((1 + C) * k ^ (1 - 2 * (l - ε)))) := by
      gcongr
    _ = _ := by
      rw [show 1 - s - 2 * l + 2 * ε = (1 - 2 * (l - ε)) - s by ring,
        Real.rpow_sub hk' (1 - 2 * (l - ε)) s]
      ring

open Flags

/-- Lemma 22.4 and §23.5 with scale-dependent exponents. At each
scale the same row works for every eligible reduced order and every
admissible depth, including across all cloud replicas. -/
theorem row {B : Scales.Band} {k a s P : ℕ → ℝ} {eligible : ℕ → ℕ → Prop} {Z : ℝ}
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hc : 0 < c) (hC : 0 ≤ C) (hZ : 0 ≤ Z)
    (hk : Tendsto k atTop atTop) (ha : ∀ᶠ i in atTop, B.admits (a i) (s i))
    (hw : ∃ W, ∀ᶠ i in atTop, |P i| ≤ W * k i ^ B.δ)
    (hd : ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ m, eligible i m →
      k i ^ (B.lambda₀ - ε) ≤ (m : ℝ)) :
    ∃ r : Row B k, ∀ᶠ i in atTop, ∀ m, eligible i m → 1 ≤ m →
      ∀ K L : ℝ, K ≤ C * k i → c * k i ^ s i ≤ L →
      Z * P i ^ 2 * (M * (A / L * (1 + max (K - Real.log m) 0 / (m : ℝ) ^ 2))) ≤ r.bound i := by
  have hε (n) : 0 < Amplitude.dyadic n := by unfold Amplitude.dyadic; positivity
  obtain ⟨d, _, ht, hd'⟩ := Amplitude.diagonal
    (show Tendsto (fun i : ℕ => i) atTop atTop from tendsto_id)
    (P := fun i n => ∀ m, eligible i m →
      k i ^ (B.lambda₀ - Amplitude.dyadic n) ≤ (m : ℝ))
    (fun n => hd _ (hε n))
  have hu : Tendsto (fun i => Amplitude.dyadic (d i)) atTop (𝓝 0) :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      ht).inv_tendsto_atTop
  let r : Row B k :=
    { a := a, s := s, x := fun i => 1 - s i - 2 * B.lambda₀
      u := fun i => 2 * Amplitude.dyadic (d i)
      P := P, coeff := Z * (M * (A / c * (1 + C)))
      small := by simpa using hu.const_mul 2
      windows := hw
      range := ha.mono fun i h => ⟨h, by simp [Scales.Band.rowExponents]⟩ }
  refine ⟨r, ?_⟩
  filter_upwards [hk.eventually_ge_atTop 1, hd'] with i hi he
  intro m hm hm' K L hK hL
  have hl : 2 * B.lambda₀ ≤ 1 := by linarith [B.gamma.2, B.small]
  have h := rate hM hA hc hC hi hl (hε (d i)).le hK hL hm' (he m hm)
  refine (mul_le_mul_of_nonneg_left h (show 0 ≤ Z * P i ^ 2 by positivity)).trans_eq ?_
  simp only [Row.bound, r]
  ring

end
end SectionConjecture.LogBound.Trace
