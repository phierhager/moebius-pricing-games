/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import OptimizationDynamics.Convergence.Game.MobiusPricing.Lyapunov
import MobiusPricingGames.Convergence.Mirror.Main
import MobiusPricingGames.Model.Obstructions.Minty

/-!
# The uniform distance to the rest point is a Lyapunov functional

Paper: Proposition 2.5, Theorem 1(ii), Lemma B.5.

Throughout, `G` is a game satisfying Assumption 1, `φ` a separable geometry
(`SeparableMetric G.μ φ φmin φmax L`) and `β` the solution of `(GF_φ)` from `b`
(`PricingGame.IsMetricSolution`).  The comparison bounds of `MobiusPricingGames.Convergence.Mirror.Main` hold from every
initial strategy and the dynamics is time-invariant, so the uniform error
`V(t) = sup_{c ∈ [0,1]} |β(t, c) − β*(c)|` (`PricingGame.supError`) is a Lyapunov functional
with an explicit dissipation inequality.

* `PricingGame.IsMetricSolution.timeShift` — the solution restarted at `S ≥ 0` is the solution
  from `β(S, ·)`.
* `PricingGame.IsMetricSolution.envelope_of_init` — the envelope criterion with `e 0` bounding
  the initial error (instead of `e 0 ≥ R`).
* `PricingGame.IsMetricSolution.envelope_from` — **(1)** the envelope criterion from any time
  `t₀ ≥ 0`: `|β(t₀, ·) − β*| ≤ e 0` gives `|β(t₀ + s, ·) − β*| ≤ e s`.
  `PricingGame.IsMetricSolution.supError_le_of_envelope` is the same in terms of `V`, and
  `PricingGame.IsMetricSolution.supError_antitone` says `V` is nonincreasing.
* `PricingGame.IsMetricSolution.supError_power` — **(2)** for `A ≥ a w^p`:
  `V(t + s) ≤ powerDecay p (φmin a) (V t) s`; explicitly `V(t+s) ≤ V(t) e^{−φmin a s}`
  (`supError_power_one`) and `V(t+s) ≤ (V(t)^{1−p} + (p−1) φmin a s)^{−1/(p−1)}`
  (`supError_power_gt_one`).  `PricingGame.IsMetricSolution.supError_dini`: the upper right
  Dini derivative of `V` is at most `−φmin a V^p`.
* `PricingGame.dissipationRate` (`Ψ(v) = inf {A(c)/w(c) : c ∈ [0,1), w(c) ≥ v}`),
  `PricingGame.dissipationRate_pos` (`Ψ > 0` on `(0, R]`) and
  `PricingGame.IsMetricSolution.supError_general` — **(3)** every positive `e` with
  `e 0 ≥ V(t₀)` and `−e' ≤ φmin Ψ(e) e` bounds `V(t₀ + ·)`.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology MeasureTheory Interval

namespace PricingGame

export OptimizationDynamics.Game.MobiusPricing.PricingGame
  (supError supError_le supError_nonneg powerDecay_eq_rpow dissipationRate dissipationRate_le
   dissipationRate_pos envelope_criterion_of_dissipationRate)

namespace IsMetricSolution
export OptimizationDynamics.Game.MobiusPricing.PricingGame.IsMetricSolution
  (timeShift envelope_of_init envelope_from abs_sub_le_R abs_sub_le_supError supError_nonneg
   supError_le_R supError_le_of_envelope supError_antitone supError_power supError_power_one
   supError_power_gt_one supError_dini supError_general)
end IsMetricSolution

end PricingGame

/-! ### (4) The `L²` distance is not a Lyapunov functional -/

/-- **(4) The `L²` distance increases at the Minty witness.**  Let `β(τ, c)` be a classical
Euclidean flow `∂_τ β = G[β]` of the uniform duopoly (`A = 1 − c`, `B = 1`, `μ(c) = c`, rest
point `β*(c) = (1 + c)/2`) on a time interval around `t₀`, passing through the Minty witness at
`t₀` (with bounded, measurable time slices and bounded time derivative).  Then
`½ ‖β − β*‖²_{L²}` has derivative `⟨β − β*, G[β]⟩ = 3/320 > 0` at `t₀`
(`MobiusPricingGames.Foundations.minty_failure`). -/
theorem l2_distance_hasDerivAt_minty {β βt : ℝ → ℝ → ℝ} {t₀ ε K : ℝ} (hε : 0 < ε)
    (hmeas : ∀ τ, Measurable (β τ))
    (hderiv : ∀ τ ∈ Metric.ball t₀ ε, ∀ c ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun σ ↦ β σ c) (βt τ c) τ)
    (hbd : ∀ τ ∈ Metric.ball t₀ ε, ∀ c ∈ Icc (0 : ℝ) 1, |β τ c| ≤ K ∧ |βt τ c| ≤ K)
    (hinit : ∀ c ∈ Icc (0 : ℝ) 1, β t₀ c = mintyWitness c)
    (hflow : ∀ c ∈ Icc (0 : ℝ) 1,
      βt t₀ c = (1 - c) - (β t₀ c - c) / mintyWitnessSlope c) :
    HasDerivAt (fun τ ↦ ∫ c in (0 : ℝ)..1, (β τ c - (1 + c) / 2) ^ 2 / 2) (3 / 320) t₀ := by
  have hI : ∀ c ∈ Ι (0 : ℝ) 1, c ∈ Icc (0 : ℝ) 1 := fun c hc ↦ by
    rw [uIoc_of_le zero_le_one] at hc
    exact Ioc_subset_Icc_self hc
  have ht₀ : t₀ ∈ Metric.ball t₀ ε := Metric.mem_ball_self hε
  have hK : 0 ≤ K := (abs_nonneg _).trans (hbd t₀ ht₀ 0 ⟨le_rfl, zero_le_one⟩).1
  -- the Minty integrand, which is the derivative at `t₀`
  set f : ℝ → ℝ := fun c ↦ (mintyWitness c - (1 + c) / 2) *
    ((1 - c) - (mintyWitness c - c) / mintyWitnessSlope c) with hf
  have hslope : Measurable mintyWitnessSlope := by
    unfold mintyWitnessSlope
    exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hfm : Measurable f := by
    have := mintyWitness_continuous.measurable
    rw [hf]
    fun_prop
  have hEq : EqOn (fun c ↦ (β t₀ c - (1 + c) / 2) * βt t₀ c) f (Icc 0 1) := by
    intro c hc
    simp only [hf, hflow c hc, hinit c hc]
  have hdiff := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1)
    (F := fun τ c ↦ (β τ c - (1 + c) / 2) ^ 2 / 2)
    (F' := fun τ c ↦ (β τ c - (1 + c) / 2) * βt τ c) (x₀ := t₀)
    (bound := fun _ ↦ (K + 1) * K) (Metric.ball_mem_nhds t₀ hε)
    (Eventually.of_forall fun τ ↦ (by fun_prop : Measurable
      (fun c ↦ (β τ c - (1 + c) / 2) ^ 2 / 2)).aestronglyMeasurable)
    (by
      refine (Continuous.intervalIntegrable (μ := volume)
        (u := fun c ↦ (mintyWitness c - (1 + c) / 2) ^ 2 / 2)
        (by have := mintyWitness_continuous; fun_prop) 0 1).congr ?_
      intro c hc
      simp only [hinit c (hI c hc)])
    (by
      refine hfm.aestronglyMeasurable.congr ?_
      exact (ae_restrict_mem measurableSet_uIoc).mono fun c hc ↦ (hEq (hI c hc)).symm)
    (Eventually.of_forall fun c hc τ hτ ↦ by
      obtain ⟨h1, h2⟩ := hbd τ hτ c (hI c hc)
      have hc' := hI c hc
      have h3 : |β τ c - (1 + c) / 2| ≤ K + 1 := by
        rw [abs_le] at h1 ⊢
        constructor <;> linarith [hc'.1, hc'.2]
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul h3 h2 (abs_nonneg _) (by linarith))
    intervalIntegrable_const
    (Eventually.of_forall fun c hc τ hτ ↦ by
      have h := ((hderiv τ hτ c (hI c hc)).sub_const ((1 + c) / 2))
      have e : (fun σ ↦ (β σ c - (1 + c) / 2) ^ 2 / 2)
          = fun σ ↦ (β σ c - (1 + c) / 2) * (β σ c - (1 + c) / 2) / 2 := by
        funext σ; ring
      show HasDerivAt (fun σ ↦ (β σ c - (1 + c) / 2) ^ 2 / 2)
        ((β τ c - (1 + c) / 2) * βt τ c) τ
      rw [e]
      exact ((h.fun_mul h).div_const 2).congr_deriv (by ring))
  have hval : ∫ c in (0 : ℝ)..1, (β t₀ c - (1 + c) / 2) * βt t₀ c = 3 / 320 := by
    rw [intervalIntegral.integral_congr (g := f) (by rwa [uIcc_of_le zero_le_one]),
      minty_failure]
  rw [← hval]
  exact hdiff.2

/-! ### (5) The discrete Lyapunov inequality for Algorithm 1 -/

end MobiusPricingGames
