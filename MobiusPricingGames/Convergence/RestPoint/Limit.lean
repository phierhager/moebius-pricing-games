/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Convergence.Rates.Envelope
import MobiusPricingGames.Convergence.RestPoint.Continuity

/-!
# Convergence of approximating rest points

Paper: Lemma B.2.

For the special approximation `(A_k, ν_k)` by floor solutions, the rest points
`restOf A_k B ν_k` converge uniformly to the rest point of the game: the anchor error is
controlled by the `1`-Lipschitz dependence on the anchor (`restOf_stability`), and the coefficient
error by the stability of rest points in the direct effect (`IsRestPoint.tendstoUniformlyOn`).
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology MeasureTheory

/-- The weighted-average rest point is a rest point in the sense of `IsRestPoint`. -/
theorem restOf_isRestPoint {A' B ν : ℝ → ℝ}
    (hAc : ContinuousOn A' (Icc 0 1)) (hApos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < A' c)
    (hBc : ContinuousOn B (Icc 0 1)) (hBpos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < B c)
    (hνc : ContinuousOn ν (Icc 0 1)) (hν : MonotoneOn ν (Icc 0 1)) :
    IsRestPoint A' B ν (restOf A' B ν) := by
  refine ⟨(restOf_continuous hAc hApos hBc hBpos hνc hν).continuousOn, restOf_one, ?_⟩
  intro c hc
  refine ⟨B c / A' c * (restOf A' B ν c - ν c),
    (restOf_hasDerivAt hAc hApos hBc hBpos hνc hc).hasDerivWithinAt, ?_⟩
  field_simp [(hApos c hc).ne']

/-- **Continuity in the direct effect.**  Rest points are continuous in the direct effect. -/
theorem restOf_tendstoUniformlyOn {Ak : ℕ → ℝ → ℝ} {A B ν : ℝ → ℝ}
    (hAk : TendstoUniformlyOn Ak A atTop (Icc 0 1))
    (hAkc : ∀ k, ContinuousOn (Ak k) (Icc 0 1)) (hAkpos : ∀ k, ∀ c ∈ Ico (0 : ℝ) 1, 0 < Ak k c)
    (hAc : ContinuousOn A (Icc 0 1)) (hApos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < A c)
    (hBc : ContinuousOn B (Icc 0 1)) (hBpos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < B c)
    (hνc : ContinuousOn ν (Icc 0 1)) (hν : MonotoneOn ν (Icc 0 1)) :
    TendstoUniformlyOn (fun k ↦ restOf (Ak k) B ν) (restOf A B ν) atTop (Icc 0 1) :=
  IsRestPoint.tendstoUniformlyOn hAk hAc hApos hBc (fun c hc ↦ (hBpos c hc).le) hνc hν
    (fun k ↦ restOf_isRestPoint (hAkc k) (hAkpos k) hBc hBpos hνc hν)
    (restOf_isRestPoint hAc hApos hBc hBpos hνc hν)
    (fun k _ hc ↦ restOf_bounds (hAkc k) (hAkpos k) hBc hBpos hνc hν hc)
    (fun _ hc ↦ restOf_bounds hAc hApos hBc hBpos hνc hν hc)

namespace SpecialApprox

variable {G : PricingGame} {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ} {Ak νk : ℕ → ℝ → ℝ} {ℓ r : ℕ → ℝ}
  {βk : ℕ → ℝ → ℝ → ℝ}

/-- The approximating rest points converge uniformly to the rest point of the game. -/
theorem rest_tendsto (hS : SpecialApprox G b β Ak νk ℓ r βk) :
    TendstoUniformlyOn (fun k ↦ restOf (Ak k) G.B (νk k)) G.rest atTop (Icc 0 1) := by
  have h1 := restOf_tendstoUniformlyOn hS.A_lim (fun k ↦ (hS.pair k).hAc) hS.Apos G.hAc
    G.hApos G.hBc G.hBpos G.hμc G.hμ
  rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
  intro ε hε
  have e1 := h1 (ε / 2) (half_pos hε)
  have e2 := Metric.tendstoUniformlyOn_iff.mp hS.ν_lim (ε / 4) (by positivity)
  filter_upwards [e1, e2] with k hk1 hk2 c hc
  have hstab := restOf_stability (hS.pair k).hAc (hS.Apos k) G.hBc G.hBpos (hS.pair k).hνc
    G.hμc (δ := ε / 4) (fun x hx ↦ by
      have a := hk2 x hx
      rw [Real.dist_eq, abs_sub_comm] at a
      exact a.le) c hc
  have a := hk1 c hc
  rw [Real.dist_eq] at a ⊢
  show |restOf G.A G.B G.μ c - restOf (Ak k) G.B (νk k) c| < ε
  calc |restOf G.A G.B G.μ c - restOf (Ak k) G.B (νk k) c|
      ≤ |restOf G.A G.B G.μ c - restOf (Ak k) G.B G.μ c|
        + |restOf (Ak k) G.B G.μ c - restOf (Ak k) G.B (νk k) c| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := by
        apply add_lt_add_of_lt_of_le a
        rw [abs_sub_comm]
        linarith
    _ = ε := by ring

end SpecialApprox

end MobiusPricingGames
