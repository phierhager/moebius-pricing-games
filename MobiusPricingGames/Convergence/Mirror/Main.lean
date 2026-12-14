/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import OptimizationDynamics.Convergence.Game.MobiusPricing.LastIterate
import MobiusPricingGames.Convergence.Mirror.Comparison
import MobiusPricingGames.Convergence.Mirror.Tools
import MobiusPricingGames.Convergence.Rates.Power
import MobiusPricingGames.Convergence.Singular.Solution

/-!
# Theorem 1 for every mirror map: restart, envelopes, rates, lower barriers

Paper: Theorem 1(i), Theorem 1(ii), Theorem 1(iii), Lemma B.4(c), Lemma B.7.

Throughout, `G` is a game satisfying Assumption 1 and `φ` a separable geometry
(`SeparableMetric G.μ φ φmin φmax L`), and `β` is a solution of `(GF_φ)` from `b`
(`PricingGame.IsMetricSolution`).  The proofs compare `β` with barriers built from the rest
point `β*` (which does not depend on `φ`) by the comparison principle
`PricingGame.metricComparison`.

* `PricingGame.rest_envelope_super`, `PricingGame.rest_envelope_sub` — under the envelope
  criterion `−e' w ≤ φmin A e` (whenever `e ≤ w`), `min (μ 1) (β* + e)` is a supersolution and
  `max μ (β* − e)` a subsolution.
* `PricingGame.IsMetricSolution.envelope` — **Theorem 1(ii)**: `|β − β*| ≤ e`.
* `PricingGame.IsMetricSolution.restart` — **Theorem 1(ii)**: a uniform error bound persists.
* `PricingGame.IsMetricSolution.cutoff`, `.converges`, `.eq_rest_of_R_eq_zero` — Theorem 1(ii).
* `PricingGame.IsMetricSolution.power_rate` — the power rates with `a` replaced by `φmin a`.
* `PricingGame.IsMetricSolution.lowerBarrier` — **Lemma B.7**.
* `PricingGame.IsMetricSolution.monotone` — `β(t, ·)` is nondecreasing.
* `PricingGame.isMetricSolution_one_iff_isSolution` — in the Euclidean geometry, and when
  `A 1 = 0`, the solution is the solution of Definition 3.1 (limit of floor solutions); with it
  the Euclidean results (optimality, Corollary 1) apply.  None of the other statements of this
  file needs `A 1 = 0`.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology

namespace PricingGame

export OptimizationDynamics.Game.MobiusPricing.PricingGame
  (w_pos_of_lt singularH_rest_add singularH_rest_sub rest_sub_le_w w_le_R' mu_le_top
   rest_envelope_super rest_envelope_sub)

namespace IsMetricSolution
export OptimizationDynamics.Game.MobiusPricing.PricingGame.IsMetricSolution
  (envelope restart cutoff eq_rest_of_R_eq_zero power_rate lowerBarrier monotone)
alias converges := OptimizationDynamics.Game.MobiusPricing.PricingGame.IsMetricSolution.last_iterate_convergence
end IsMetricSolution

variable {G : PricingGame}

/-! ### The Euclidean geometry -/

/-- **In the Euclidean geometry the solution is the solution of Definition 3.1**, for games with
`A 1 = 0`, the only ones for which that limit notion has solutions (`IsSolution.A_one`). -/
theorem isMetricSolution_one_iff_isSolution (hA1 : G.A 1 = 0) {b : ℝ → ℝ} (hb : G.Feasible b)
    {β : ℝ → ℝ → ℝ} : G.IsMetricSolution (fun _ _ ↦ 1) b β ↔ G.IsSolution b β := by
  rw [G.isMetricSolution_one_iff, ← G.isSolution_iff_intrinsic hA1 hb]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun t ht c hc ↦ h.le_cap ht hc⟩⟩

end PricingGame

end MobiusPricingGames
