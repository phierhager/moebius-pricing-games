/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import MobiusPricingGames.Grid.Mirror.Stochastic

/-!
# Theorem 5(c): high-probability rates

Paper: Theorem 5(c).

* **Theorem 5(c) in a separable geometry** (`gridIterM_highProb_of_det`,
  `gridIterM_rate_linear_highProb`, `gridIterM_rate_rpow_highProb`): constant step `h`, horizon
  `K`, and noise with `P {|ξ m k| > η} ≤ p₀` for all rounds `m < K` and types `k < N` (e.g.
  mini-batch averages, for which `p₀` is small).  Then the probability that some metric iterate
  `β^m`, `m ≤ K`, violates the deterministic bound of `gridIterM_rate_linear` (resp.
  `gridIterM_rate_rpow`) at some type `k ≤ N` is at most `N K p₀`.

Proof: a union bound over the `N K` events `{|ξ m k| > η}`, as for `gridIterP_highProb_of_det`.
Off their union the deterministic theorem applies pathwise to the truncated noise (`ξ` for the
rounds `m < K`, `0` afterwards), whose metric iterates coincide with the original ones up to
round `K` (`gridIterM_congr`).  On the good event the noise is bounded by `η`, so the metric CFL
condition `MetricCFL … η` keeps the full noisy update monotone (`gridStepM_mono`).  No
measurability of the noise or of the iterates is needed: the bad event is bounded by the outer
measure of a superset.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology MeasureTheory

open scoped ENNReal

section HighProb

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {A Δ μ : ℕ → ℝ} {φ : ℕ → ℝ → ℝ} {ℓ h η : ℝ}

/-- **Theorem 5(c) in a separable geometry (union bound).**  If a deterministic bound `bound m` holds for
the metric iterates and every noise sequence with `|ζ m k| ≤ η` (`k < N`), and
`P {|ξ m k| > η} ≤ p₀` for all `m < K`, `k < N`, then the probability that some metric iterate
`m ≤ K` violates the bound at some `k ≤ N` is at most `N K p₀`. -/
theorem gridIterM_highProb_of_det (P : Measure Ω) {b₀ : ℕ → ℝ} {bound : ℕ → ℝ} (hη : 0 ≤ η)
    (hdet : ∀ ζ : ℕ → ℕ → ℝ, (∀ m, ∀ k < N, |ζ m k| ≤ η) →
      ∀ m, ∀ k ≤ N, |gridIterM N A Δ μ φ ℓ h ζ b₀ m k - gridRestP N A Δ μ ℓ k| ≤ bound m)
    {ξ : ℕ → ℕ → Ω → ℝ} {K : ℕ} {p₀ : ℝ≥0∞}
    (htail : ∀ m < K, ∀ k < N, P {ω | η < |ξ m k ω|} ≤ p₀) :
    P {ω | ∃ m ≤ K, ∃ k ≤ N,
        bound m < |gridIterM N A Δ μ φ ℓ h (fun j i => ξ j i ω) b₀ m k - gridRestP N A Δ μ ℓ k|}
      ≤ N * K * p₀ := by
  classical
  have hsub : {ω | ∃ m ≤ K, ∃ k ≤ N,
        bound m < |gridIterM N A Δ μ φ ℓ h (fun j i => ξ j i ω) b₀ m k - gridRestP N A Δ μ ℓ k|}
      ⊆ ⋃ m ∈ Finset.range K, ⋃ k ∈ Finset.range N, {ω | η < |ξ m k ω|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_range, not_exists, not_lt] at hnot
    obtain ⟨m, hm, k, hk, hgt⟩ := hω
    -- the truncated noise
    obtain ⟨ζ, hζdef⟩ : ∃ ζ : ℕ → ℕ → ℝ, ζ = fun j i => if j < K then ξ j i ω else 0 :=
      ⟨_, rfl⟩
    have hζ : ∀ j, ∀ i < N, |ζ j i| ≤ η := fun j i hi => by
      rw [hζdef]
      by_cases hj : j < K
      · simp only [ite_eq_left hj]
        exact hnot j hj i hi
      · simp only [ite_eq_right hj, abs_zero]
        exact hη
    have heq : gridIterM N A Δ μ φ ℓ h (fun j i => ξ j i ω) b₀ m
        = gridIterM N A Δ μ φ ℓ h ζ b₀ m :=
      gridIterM_congr fun j hj => by
        funext i
        rw [hζdef]
        simp only [ite_eq_left (show j < K by omega)]
    have := hdet ζ hζ m k hk
    rw [← heq] at this
    linarith
  calc P {ω | ∃ m ≤ K, ∃ k ≤ N,
        bound m < |gridIterM N A Δ μ φ ℓ h (fun j i => ξ j i ω) b₀ m k - gridRestP N A Δ μ ℓ k|}
      ≤ P (⋃ m ∈ Finset.range K, ⋃ k ∈ Finset.range N, {ω | η < |ξ m k ω|}) :=
        measure_mono hsub
    _ ≤ ∑ m ∈ Finset.range K, P (⋃ k ∈ Finset.range N, {ω | η < |ξ m k ω|}) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ m ∈ Finset.range K, ∑ k ∈ Finset.range N, P {ω | η < |ξ m k ω|} :=
        Finset.sum_le_sum fun _ _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ _m ∈ Finset.range K, ∑ _k ∈ Finset.range N, p₀ :=
        Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun k hk =>
          htail m (Finset.mem_range.1 hm) k (Finset.mem_range.1 hk)
    _ = N * K * p₀ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- **Theorem 5(c) in a separable geometry, `p = 1`.**  Under the hypotheses of `gridIterM_rate_linear`
(with the noise bound `|ξ| ≤ η` replaced by `P {|ξ m k| > η} ≤ p₀` for `m < K`, `k < N`), with
probability at least `1 − N K p₀` every metric iterate `m ≤ K` satisfies
`|β^m_k − r_k| ≤ (1 − h φmin a)^m R + φmax η/(φmin a)`. -/
theorem gridIterM_rate_linear_highProb (P : Measure Ω) (hA : ∀ k ≤ N, 0 ≤ A k)
    (hΔ : ∀ k < N, 0 < Δ k) (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ) (hh : 0 ≤ h)
    {R φmin φmax L Abar : ℝ} (hR : μ N - μ 0 ≤ R) (hφ : GridMetric N μ φ φmin φmax L)
    (hφφ : φmin ≤ φmax) (hcfl : MetricCFL N Δ ℓ h R φmax L Abar η)
    (hAbar : ∀ k < N, A k ≤ Abar) (hη : 0 ≤ η)
    {a : ℝ} (ha : 0 < a) (hAa : ∀ k < N, a * (μ N - μ k) ≤ A k) (hℓa : ℓ * a ≤ 1)
    (hha : h * φmin * a ≤ 1) {b₀ : ℕ → ℝ} (hb₀ : ∀ k ≤ N, μ k ≤ b₀ k ∧ b₀ k ≤ μ N)
    {ξ : ℕ → ℕ → Ω → ℝ} {K : ℕ} {p₀ : ℝ≥0∞}
    (htail : ∀ m < K, ∀ k < N, P {ω | η < |ξ m k ω|} ≤ p₀) :
    P {ω | ∃ m ≤ K, ∃ k ≤ N, (1 - h * φmin * a) ^ m * R + φmax * η / (φmin * a)
        < |gridIterM N A Δ μ φ ℓ h (fun j i => ξ j i ω) b₀ m k - gridRestP N A Δ μ ℓ k|}
      ≤ N * K * p₀ :=
  gridIterM_highProb_of_det P
    (bound := fun m => (1 - h * φmin * a) ^ m * R + φmax * η / (φmin * a)) hη
    (fun _ hζ => gridIterM_rate_linear hA hΔ hμ hℓ hh hR hφ hφφ hcfl hAbar hζ hη ha hAa hℓa
      hha hb₀)
    htail

/-- **Theorem 5(c) in a separable geometry, `p > 1`.**  Under the hypotheses of `gridIterM_rate_rpow`
(with the noise bound `|ξ| ≤ η` replaced by `P {|ξ m k| > η} ≤ p₀` for `m < K`, `k < N`), with
probability at least `1 − N K p₀` every metric iterate `m ≤ K` satisfies `|β^m_k − r_k| ≤`
`max ((2 φmax η/(φmin a))^(1/p)) (R (1 + (p−1)(φmin a/2) R^(p−1) m h)^(−1/(p−1)))`. -/
theorem gridIterM_rate_rpow_highProb (P : Measure Ω) (hA : ∀ k ≤ N, 0 ≤ A k)
    (hΔ : ∀ k < N, 0 < Δ k) (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ) (hh : 0 ≤ h)
    {R φmin φmax L Abar : ℝ} (hR : μ N - μ 0 ≤ R) (hφ : GridMetric N μ φ φmin φmax L)
    (hφφ : φmin ≤ φmax) (hcfl : MetricCFL N Δ ℓ h R φmax L Abar η)
    (hAbar : ∀ k < N, A k ≤ Abar) (hη : 0 ≤ η)
    {a p : ℝ} (ha : 0 < a) (hp : 1 < p) (hAa : ∀ k < N, a * (μ N - μ k) ^ p ≤ A k)
    (hℓa : ℓ * a * R ^ (p - 1) ≤ 1) (hha : h * φmin * a * p * R ^ (p - 1) ≤ 1)
    {b₀ : ℕ → ℝ} (hb₀ : ∀ k ≤ N, μ k ≤ b₀ k ∧ b₀ k ≤ μ N)
    {ξ : ℕ → ℕ → Ω → ℝ} {K : ℕ} {p₀ : ℝ≥0∞}
    (htail : ∀ m < K, ∀ k < N, P {ω | η < |ξ m k ω|} ≤ p₀) :
    P {ω | ∃ m ≤ K, ∃ k ≤ N,
        max ((2 * φmax * η / (φmin * a)) ^ (1 / p))
            (R * (1 + (p - 1) * (φmin * a / 2) * R ^ (p - 1) * (m * h)) ^ (-1 / (p - 1)))
          < |gridIterM N A Δ μ φ ℓ h (fun j i => ξ j i ω) b₀ m k - gridRestP N A Δ μ ℓ k|}
      ≤ N * K * p₀ :=
  gridIterM_highProb_of_det P (bound := fun m : ℕ => max ((2 * φmax * η / (φmin * a)) ^ (1 / p))
      (R * (1 + (p - 1) * (φmin * a / 2) * R ^ (p - 1) * (m * h)) ^ (-1 / (p - 1)))) hη
    (fun _ hζ => gridIterM_rate_rpow hA hΔ hμ hℓ hh hR hφ hφφ hcfl hAbar hζ hη ha hp hAa hℓa
      hha hb₀)
    htail

end HighProb

end MobiusPricingGames
