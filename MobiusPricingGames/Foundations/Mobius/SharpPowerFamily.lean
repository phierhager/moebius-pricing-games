/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import OptimizationDynamics.Dynamics.MobiusPricing.SharpBarrier
import MobiusPricingGames.Foundations.Mobius.WeakCostExample

/-!
# Sharp rate families with fixed direct-return and damping coefficients

The coefficients are always A=1-c, B=1. Varying only the monetary
anchor 1-(1-c)^α gives matching algebraic lower barriers. Floors belong
to the barrier alone and are not imposed on the limiting trajectory.
-/

namespace MobiusPricingGames.Foundations

open Set Filter Topology

export OptimizationDynamics.Game.MobiusPricing
  (powerCost powerCostStationary powerCostSlope powerCost_continuous powerCost_monotone
   powerCostStationary_continuous powerCostStationary_hasDerivAt powerCost_balance powerSharpInitial
   powerSharpInitial_strictMono powerSharpBarrier powerSharpTime powerSharpCost
   powerSharpBarrier_continuous powerSharpBarrier_time powerSharpBarrier_cost sharpFamilyK
   sharpFamilyC sharpFamily_constants)

noncomputable def powerCostMobius (α : ℝ) (hα : 0 < α) : WeakCostMobiusData :=
  { quadraticCostMobius with
    μ := powerCost α
    hμc := powerCost_continuous hα
    hcost := powerCost_monotone hα }

theorem powerSharpInitial_feasible {α k : ℝ} (hα : 0 < α) (hk : 0 ≤ k)
    (hk1 : k ≤ 1 / (1 + α)) :
    (powerCostMobius α hα).FeasibleDatum (powerSharpInitial α k) := by
  have hκ : 0 < 1 / (1 + α) := by positivity
  have hκ1 : 1 / (1 + α) ≤ 1 := by
    apply (div_le_one (by linarith : 0 < 1 + α)).mpr
    linarith
  have hform : ∀ c, powerSharpInitial α k c = 1 - (1 / (1 + α) - k) * (1 - c) ^ α := by
    intro c
    dsimp [powerSharpInitial, powerCostStationary]
    ring
  refine ⟨?_, ?_, ?_⟩
  · exact ((powerCostStationary_continuous hα).add (continuous_const.mul
      ((continuous_const.sub continuous_id).rpow_const (fun _ ↦ Or.inr hα.le)))).continuousOn
  · intro a _ b hb hab
    rw [hform a, hform b]
    have hp := Real.rpow_le_rpow (sub_nonneg.mpr hb.2) (sub_le_sub_left hab 1) hα.le
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hk1)) 1
  · intro c hc
    have hp := Real.rpow_nonneg (sub_nonneg.mpr hc.2) α
    change powerCost α c ≤ powerSharpInitial α k c ∧ powerSharpInitial α k c ≤ powerCost α 1
    rw [hform c]
    simp only [powerCost, sub_self, Real.zero_rpow hα.ne', sub_zero]
    constructor
    · nlinarith
    · nlinarith

end MobiusPricingGames.Foundations
