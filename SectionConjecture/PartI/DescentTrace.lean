import SectionConjecture.PartI.JointLogs

set_option autoImplicit false

open IsDedekindDomain NumberField SAV

namespace SectionConjecture.PartI

open AV

local notation "Comp[" w "]" => SAV.Place.Completion (SAV.Place.finite w)
local notation "Places[" K ", " ℓ "]" =>
  {w : HeightOneSpectrum (𝓞 K) // ‖(ℓ : Comp[w])‖ < 1}

/-- In the trace step of draft Lemma 8.2 (`lem:graph`), sum the transported upper
logarithms over the places above each lower place. If these sums are compatible with
trace on global points and multiplication by the degree on local marks, the same
joint logarithm test holds downstairs. The chart and coordinate comparison are
chosen once for each lower chart. -/
theorem JointLogTest.of_trace {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    (A : SAV.AbVar F) (B : SAV.AbVar K)
    (x : ∀ v : HeightOneSpectrum (𝓞 F), A.Point Comp[v])
    (y : ∀ w : HeightOneSpectrum (𝓞 K), B.Point Comp[w])
    (ℓ : ℕ) [Fact ℓ.Prime] (d : ℕ) (hd : d ≠ 0)
    (tr : B.Point K → A.Point F)
    (up : Places[F, ℓ] → Fin d → Places[K, ℓ])
    (e : ∀ v i, Comp[(up v i).val] →+* Comp[v.val])
    (he : ∀ v i, Continuous (e v i))
    (htrace : ∀ O : OriginChart A, ∃ (O' : OriginChart B) (κ : O.R → O'.R),
      ∀ (v : Places[F, ℓ]) (u : O.Logarithm Comp[v.val]),
        ∃ U : ∀ i, O'.Logarithm Comp[(up v i).val],
          (∀ r : O.R, ∑ i, e v i ((U i).log (y (up v i).val) (κ r)) =
            (d : Comp[v.val]) * u.log (x v.val) r) ∧
          (∀ (P : B.Point K) (r : O.R),
            ∑ i, e v i ((U i).log (B.map (Algebra.ofId K _) P) (κ r)) =
              u.log (A.map (Algebra.ofId F _) (tr P)) r))
    (h : JointLogTest B y ℓ) : JointLogTest A x ℓ := by
  classical
  intro O
  obtain ⟨O', κ, ht⟩ := htrace O
  obtain ⟨ιK, hιK, c, hc⟩ := h O'
  choose ιF hιF _ using fun v : Places[F, ℓ] => exists_padic_of_norm_lt_one ℓ v.val v.property
  refine ⟨ιF, hιF, (d : ℚ_[ℓ])⁻¹ • c.mapDomain tr, fun v u => ?_⟩
  obtain ⟨U, hmark, hpoint⟩ := ht v u
  have hι (i : Fin d) (a : ℚ_[ℓ]) : e v i (ιK (up v i) a) = ιF v a := by
    refine congrFun ((Padic.denseRange_ratCast ℓ).equalizer ((he v i).comp (hιK (up v i)))
      (hιF v) ?_) a
    funext q
    change e v i (ιK (up v i) (q : ℚ_[ℓ])) = ιF v (q : ℚ_[ℓ])
    simp only [map_ratCast]
  have hupper (i : Fin d) (r : O.R) :
      e v i ((U i).log (y (up v i).val) (κ r)) = c.sum fun P a =>
        ιF v a * e v i ((U i).log (B.map (Algebra.ofId K _) P) (κ r)) := by
    have hu := congrArg (fun z : O'.R → Comp[(up v i).val] => e v i (z (κ r)))
      (hc (up v i) (U i))
    simpa only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum,
      map_mul, hι] using hu
  have hsum (r : O.R) : (d : Comp[v.val]) * u.log (x v.val) r = c.sum fun P a =>
      ιF v a * u.log (A.map (Algebra.ofId F _) (tr P)) r := by
    rw [← hmark r]
    simp only [hupper, Finsupp.sum, Finset.sum_comm (s := (Finset.univ : Finset (Fin d)))
      (t := c.support), ← Finset.mul_sum, hpoint]
  funext r
  rw [Finsupp.sum_smul_index (fun _ => by simp),
    Finsupp.sum_mapDomain_index (fun _ => by simp)
      (fun _ a b => by simp only [mul_add, map_add, add_smul])]
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀,
    map_natCast, mul_assoc, ← Finset.mul_sum]
  simp only [Finsupp.sum] at hsum
  rw [← hsum r, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hd)]

end SectionConjecture.PartI
