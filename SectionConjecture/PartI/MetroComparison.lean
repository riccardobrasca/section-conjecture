import SectionConjecture.PartI.MetroClassesEdge
import SectionConjecture.PartI.CoverTransition
import SectionConjecture.Foundations.JacobianPushforward

/-!
# The comparison of `H¹(Δ, ℤ/p^m[T_n](1))` with `J_n[p^m]`

Draft §5, `eq:metrogeo` in degree one (splitglobal.tex l.132–154), for step G3 (#704). The
classes `c_{n,m}` of `MetroClassesEdge.lean` take values in
`V_{n,m} = H¹(incl(Δ), ℤ/p^m[T/p^n](1))`. The draft identifies this group with `J_n[p^m]`: "The
geometric cohomology in degrees `0,1,2` with these coefficients twisted by `(1)` is `ℤ_p(1)`,
`T_pJ_n`, `ℤ_p`. Here we use Shapiro on the geometric group and Kummer theory on the curve."
That turns `c_n` into a class in `H¹(G_{K,S}, T_pJ_n)` (l.166). The classes are compatible under
Jacobian norm "since the permutation pushforward on geometric degree one is precisely the Kummer
norm" (l.169–171).

**Why a structure.** The identification of `Δ^ab` with `T_pJ` is available only as an existence
statement (`Standard.exists_geometricAbelianization_tateModule`, #739). A choice from a sorried
theorem must not become data, and separate choices by the consumers of `c_n` (P3, K1, L5) would
not be comparable. So the comparison is bundled as `LevelComparison`, which statements take as a
parameter, as they take `CoverTower`. `LevelComparison.nonempty` (`sorry`) provides one for the
data of a splitting `f`.

* `LevelComparison`: isomorphisms `e n m : V_{n,m} ≃ J_n[p^m](K̄)` that are
  * equivariant for `π₁(X)`, acting on `V_{n,m}` through `r : π₁(X) → Π` and on the points of
    `J_n` through `π₁(X) → G_K` and an identification `ι` of `Kbar K F` with
    `AlgebraicClosure K`;
  * compatible with the reductions `ℤ/p^{m'} → ℤ/p^m`, which become multiplication by
    `p^{m'-m}`;
  * compatible with the pushforwards `ℤ/p^m[T/p^{n'}] → ℤ/p^m[T/p^n]`, which become the Jacobian
    norm `π_*` of #764 along the transition maps `C_{n'} → C_n`.
* `LevelComparison.nonempty` (`sorry`): such a comparison exists for the descended outer action,
  the splitting and the cyclotomic character of `f`.

The compatibility with the deck action ("up to inversion", l.150), which K1 needs, comes
separately, together with the identification `T ≅ T_pJ_X`.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Foundations.HochschildSerre

open scoped Semidirect

variable {K F : Type} [Field K] [Field F] [Algebra K F]

local notation "K̄" => AlgebraicClosure K

section Comparison

variable [CharZero K] [CharZero F] {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime]
  (𝒞 : CoverTower f p)
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  [∀ n : ℕ, Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))]
  (hρ : Continuous ρ) (hχ : Continuous χ)
  (hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ)))

/-- **The comparison of `H¹(incl(Δ), ℤ/p^m[T/p^n](1))` with `J_n[p^m]`** (draft §5,
`eq:metrogeo`, splitglobal.tex l.132–154 and l.169–171), as data for the statements about the
classes `c_n`. `e n m` identifies the coefficients `V_{n,m}` of the edge classes `metroClassMod`
at level `(p^n, m)` with the `p^m`-torsion of `J_n` over `AlgebraicClosure K`:
* `galois`: `π₁(X)` acts on `V_{n,m}` through `r : π₁(X) → Π`, and on the points of `J_n`
  through `G_K` and `ι`, as `ι ∘ σ ∘ ι⁻¹` (`AlgEquiv.autCongr`);
* `cast`: the reduction `ℤ/p^{m'} → ℤ/p^m` is multiplication by `p^{m'-m}` on points (Kummer
  theory);
* `push`: the pushforward `ℤ/p^m[T/p^{n'}] → ℤ/p^m[T/p^n]` is the Jacobian norm `π_*` (#764)
  along the transition map `C_{n'} → C_n` ("the permutation pushforward on geometric degree one
  is precisely the Kummer norm", l.170–171). -/
structure LevelComparison (r : Pi1 K F →* OuterPullback ρ) (ι : Kbar K F ≃ₐ[K] K̄) where
  /-- The comparison `V_{n,m} ≃ J_n[p^m](K̄)`. -/
  e : ∀ n m : ℕ, (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ (hq n)).V ≃+
    TateModuleLevel p ((ofTC (𝒞.𝒥 n).J).Point K̄) m
  /-- Equivariance for `π₁(X)`. -/
  galois : ∀ (n m : ℕ) (y : Pi1 K F)
      (v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ (hq n)).V),
    e n m ((QuotientGroup.mk (r y) : OuterPullback ρ ⧸ geomKernel ρ) • v) =
      TateModule.levelMap ((ofTC (𝒞.𝒥 n).J).map
        (ι.autCongr (pi1Res K F y)).toAlgHom) m (e n m v)
  /-- The reduction `ℤ/p^{m'} → ℤ/p^m` is multiplication by `p^{m'-m}`. -/
  cast : ∀ (n : ℕ) {m m' : ℕ} (h : m ≤ m')
      (v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m' hρ hχ (hq n)).V),
    (e n m ((levelEdgeCoeffsCast p s χ (gammaLevel ρ (p ^ n)) hρ hχ (hq n) h).u v) :
        (ofTC (𝒞.𝒥 n).J).Point K̄) =
      p ^ (m' - m) • (e n m' v : (ofTC (𝒞.𝒥 n).J).Point K̄)
  /-- The pushforward between levels is the Jacobian norm. -/
  push : ∀ {n n' : ℕ} (h : n ≤ n') (m : ℕ)
      (v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n')) m hρ hχ (hq n')).V),
    e n m ((levelEdgeCoeffsPush p s χ m (gammaLevel_le_of_dvd (pow_dvd_pow p h)) hρ hχ (hq n')
      (hq n)).u v) =
      TateModule.levelMap (AbelianVariety.pointHom
        ((𝒞.𝒥 n').pushforward (𝒞.𝒥 n) (𝒞.transition h)) K̄) m (e n' m v)

/-- **The comparison exists** (draft §5, `eq:metrogeo`, splitglobal.tex l.132–154 and
l.169–171). Let `F/K` be a curve function field in characteristic zero, `f` a splitting of the
geometrically pro-`p` abelian quotient of `π₁(X)` with tower `𝒞`, and `π : G_K → G` a
homomorphism through which the outer action of `π₁(X)` on `Δ` descends to `ρ`. Suppose the
splitting `s` of `Π` is the one of `f` (the `T`-part of `s ∘ r ∘ f` is trivial, for
`r = toDescended`), and `χ ∘ π` is the cyclotomic character. Then for every identification `ι`
of `Kbar K F` with `AlgebraicClosure K` there is a `LevelComparison` for `r = toDescended`.

Proof sketch. `Π = Δ · H_n` for the stabilizer `H_n` of the origin of `T/p^n`. Shapiro identifies
`V_{n,m}` with `H¹(Δ ∩ H_n, ℤ/p^m(χ))`. The group `Δ ∩ H_n` is the geometric pro-`p` fundamental
group of `C_n` (l.143–145), and `ℤ/p^m(χ) = μ_{p^m}`. Kummer theory on `C_{n,K̄}` gives
`H¹(Δ ∩ H_n, μ_{p^m}) = Pic(C_{n,K̄})[p^m] = J_n[p^m]` (J. S. Milne, *Étale cohomology*,
Princeton, 1980, III.4.11). Kummer theory is compatible with `x ↦ x^{p^{m'-m}}` and with norms.
Under Shapiro, these are the reduction and the corestriction, which is the sum over the fibres.
The arithmetic action is that of the pointed cover (l.149–150), since `r (f g)` fixes the
origin. -/
theorem LevelComparison.nonempty (hF : IsCurveFunctionField K F) (hcont : Continuous f)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (π : GK K F →* G) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hs : ∀ g, s.toHom (toDescended ρ (π.comp (pi1Res K F)) hπ (f g)) =
      SemidirectProduct.inr (π g))
    (hcyc : ∀ g, χ (π g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (ι : Kbar K F ≃ₐ[K] K̄) :
    Nonempty (LevelComparison 𝒞 s χ hρ hχ hq (toDescended ρ (π.comp (pi1Res K F)) hπ) ι) := by
  sorry

end Comparison

end SectionConjecture

end
