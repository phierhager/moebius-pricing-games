/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Convergence.Mirror.Main
import MobiusPricingGames.Grid.Mirror.Limit

/-!
# Theorem 1(i) and Theorem 4 for every mirror map

Paper: Theorem 1(i), Lemma B.3, Theorem 4.

* `PricingGame.metric_wellposed` — **Theorem 1(i)**: for every game satisfying Assumption 1, every
  separable geometry (Assumption 2) and every feasible strategy `b` there is a solution of
  `(GF_φ)` from `b`; any two solutions agree; the solution lies between the anchor and the cap,
  equals the cap at the top type, and is nondecreasing in the type.
* `PricingGame.metric_scheme_converges` — **Theorem 4**: on every sequence of grids whose mesh
  tends to zero, with floors `ℓ_N → 0`, steps satisfying the metric CFL condition and errors
  `|ξ| ≤ η_N → 0`, the iterates of Algorithm 1 in the geometry `φ` converge to the solution,
  uniformly on the grid points of every finite horizon.
* `PricingGame.metric_comparison_principle` — the comparison statement of Theorem 1(i).

Existence is the convergence of the scheme (`PricingGame.exists_metricSolution`), whose proof
uses the comparison principle (`PricingGame.metricComparison`) but not Theorem 1.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology

namespace PricingGame

variable {G : PricingGame} {φ : ℝ → ℝ → ℝ} {φmin φmax L : ℝ}

/-- **Theorem 1(i), comparison.** -/
theorem metric_comparison_principle (G : PricingGame)
    (hφ : SeparableMetric G.μ φ φmin φmax L) : G.MetricComparison φ :=
  G.metricComparison hφ

/-- **Theorem 1(i), well-posedness, in every separable geometry.** -/
theorem metric_wellposed (G : PricingGame) (hφ : SeparableMetric G.μ φ φmin φmax L)
    {b : ℝ → ℝ} (hb : G.Feasible b) :
    ∃ β : ℝ → ℝ → ℝ, G.IsMetricSolution φ b β ∧
      (∀ γ : ℝ → ℝ → ℝ, G.IsMetricSolution φ b γ →
        ∀ t ≥ (0 : ℝ), ∀ c ∈ Icc (0 : ℝ) 1, γ t c = β t c) ∧
      (∀ t ≥ (0 : ℝ), ∀ c ∈ Icc (0 : ℝ) 1, G.μ c ≤ β t c ∧ β t c ≤ G.μ 1) ∧
      (∀ t ≥ (0 : ℝ), β t 1 = G.μ 1) ∧
      (∀ t ≥ (0 : ℝ), MonotoneOn (β t) (Icc 0 1)) := by
  obtain ⟨β, hβ⟩ := G.exists_metricSolution hφ (G.metricComparison hφ) hb
  refine ⟨β, hβ, fun γ hγ ↦ PricingGame.IsMetricSolution.unique G hφ hγ hβ,
    fun t ht c hc ↦ (hβ.2 t ht).2.2.1 t ⟨ht, le_rfl⟩ c hc,
    fun t ht ↦ (hβ.2 t ht).2.1 t ⟨ht, le_rfl⟩,
    fun t ht ↦ IsMetricSolution.monotone hb hβ ht⟩

/-- **Theorem 4 (convergence of the scheme), in every separable geometry and on every sequence
of grids.**  The iterates of Algorithm 1 converge to the solution `β` from `b`. -/
theorem metric_scheme_converges (G : PricingGame) (hφ : SeparableMetric G.μ φ φmin φmax L)
    {Abar : ℝ} (hAbar : ∀ c ∈ Icc (0 : ℝ) 1, G.A c ≤ Abar) {b : ℝ → ℝ} (hb : G.Feasible b)
    {β : ℝ → ℝ → ℝ} (hβ : G.IsMetricSolution φ b β)
    {c : ℕ → ℕ → ℝ} (hc0 : ∀ N ≥ 1, c N 0 = 0) (hcN : ∀ N ≥ 1, c N N = 1)
    (hc : ∀ N ≥ 1, ∀ k < N, c N k < c N (k + 1))
    (hmesh : ∀ θ > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k < N, c N (k + 1) - c N k ≤ θ)
    {ℓ h η : ℕ → ℝ} (hℓ : ∀ N ≥ 1, 0 < ℓ N) (hh : ∀ N ≥ 1, 0 < h N)
    (hcfl : ∀ N ≥ 1, MetricCFL N (G.gridΔ (c N)) (ℓ N) (h N) G.R φmax L Abar (η N))
    (hℓlim : Tendsto ℓ atTop (𝓝 0)) (hηlim : Tendsto η atTop (𝓝 0))
    {ξ : ℕ → ℕ → ℕ → ℝ} (hξ : ∀ N m k, |ξ N m k| ≤ η N) :
    ∀ T ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ m k : ℕ, (m : ℝ) * h N ≤ T → k ≤ N →
      |gridIterM N (G.gridA (c N)) (G.gridΔ (c N)) (G.gridμ (c N)) (gridφ φ (c N)) (ℓ N) (h N)
          (ξ N) (fun k ↦ b (c N k)) m k - β (m * h N) (c N k)| ≤ ε := by
  obtain ⟨β', hβ', hconv⟩ := G.metric_grid_converges hφ (G.metricComparison hφ) hAbar hb hc0
    hcN hc hmesh hℓ hh hcfl hℓlim hηlim hξ
  intro T hT ε hε
  obtain ⟨N₀, hN₀⟩ := hconv T hT ε hε
  refine ⟨max N₀ 1, fun N hN m k hm hk ↦ ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have hmh : 0 ≤ (m : ℝ) * h N := mul_nonneg (Nat.cast_nonneg m) (hh N hN1).le
  have hck : c N k ∈ Icc (0 : ℝ) 1 := grid_mem_Icc (hc0 N hN1) (hcN N hN1) (hc N hN1) hk
  rw [PricingGame.IsMetricSolution.unique G hφ hβ hβ' _ hmh _ hck]
  exact hN₀ N (le_of_max_le_left hN) m k hm hk

/-- Search name for finite-horizon tracking of the continuous flow by Algorithm 1. -/
alias mobiusPricing_grid_flow_tracking := metric_scheme_converges

end PricingGame

end MobiusPricingGames
