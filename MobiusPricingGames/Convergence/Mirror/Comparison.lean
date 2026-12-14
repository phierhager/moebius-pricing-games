/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Model.MirrorMap.Defs
import OptimizationDynamics.Dynamics.MobiusPricing.MetricComparison

/-!
# Comparison and uniqueness for the singular pricing equation

Paper: Theorem 1(i), Lemma B.3. The comparison proof lives in OptimizationDynamics.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set

/-- **Comparison in a separable geometry.**  Let `A, B, μ` be continuous on `[0,1]` with
`B > 0` on `[0,1)` and let `φ` be a separable metric for `μ` (neither the sign of `A`, the
monotonicity of `μ` nor the bounds `φmin`, `φmax` are used).  If `u ≤ μ(1)` is an upper
semicontinuous metric subsolution and `μ ≤ v ≤ μ(1)` a lower semicontinuous metric
supersolution, and `u ≤ v` at `t = 0` and at `c = 1`, then `u ≤ v` on `[0,T] × [0,1]`. -/
theorem metric_comparison {A B μ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {φmin φmax L T : ℝ}
    {u v : ℝ → ℝ → ℝ}
    (hA : ContinuousOn A (Icc 0 1)) (hB : ContinuousOn B (Icc 0 1))
    (hμ : ContinuousOn μ (Icc 0 1)) (hBpos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < B c)
    (hφ : SeparableMetric μ φ φmin φmax L)
    (hu : UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (parabolicBox T))
    (hv : LowerSemicontinuousOn (fun q : ℝ × ℝ ↦ v q.1 q.2) (parabolicBox T))
    (hucap : ∀ q ∈ parabolicBox T, u q.1 q.2 ≤ μ 1)
    (hvμ : ∀ q ∈ parabolicBox T, μ q.2 ≤ v q.1 q.2 ∧ v q.1 q.2 ≤ μ 1)
    (hsub : IsMetricSub φ A B μ T u) (hsuper : IsMetricSuper φ A B μ T v)
    (hinit : ∀ c ∈ Icc (0 : ℝ) 1, u 0 c ≤ v 0 c)
    (hright : ∀ t ∈ Icc (0 : ℝ) T, u t 1 ≤ v t 1) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ c ∈ Icc (0 : ℝ) 1, u t c ≤ v t c :=
  OptimizationDynamics.Game.MobiusPricing.metric_comparison hA hB hμ hBpos
    hφ hu hv hucap hvμ hsub hsuper hinit hright

/-- **The comparison principle for `(GF_φ)`** in every separable geometry. -/
theorem PricingGame.metricComparison (G : PricingGame) {φ : ℝ → ℝ → ℝ} {φmin φmax L : ℝ}
    (hφ : SeparableMetric G.μ φ φmin φmax L) : G.MetricComparison φ :=
  OptimizationDynamics.Game.MobiusPricing.PricingGame.metricComparison
    G hφ

/-- **Uniqueness of the solution of `(GF_φ)`** in a separable geometry: two solutions from the
same strategy `b` agree on `[0, ∞) × [0,1]`. -/
theorem PricingGame.IsMetricSolution.unique (G : PricingGame) {φ : ℝ → ℝ → ℝ}
    {φmin φmax L : ℝ} (hφ : SeparableMetric G.μ φ φmin φmax L) {b : ℝ → ℝ}
    {β γ : ℝ → ℝ → ℝ} (hβ : G.IsMetricSolution φ b β) (hγ : G.IsMetricSolution φ b γ) :
    ∀ t ≥ (0 : ℝ), ∀ c ∈ Icc (0 : ℝ) 1, β t c = γ t c :=
  OptimizationDynamics.Game.MobiusPricing.PricingGame.IsMetricSolution.unique
    G hφ hβ hγ

end MobiusPricingGames
