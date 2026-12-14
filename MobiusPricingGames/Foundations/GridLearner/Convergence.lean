/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.GridLearner.Basic
import MobiusPricingGames.Foundations.Viscosity.Basic
import OptimizationDynamics.Dynamics.GridApproximation.HalfRelaxedLimit

/-!
# Refining grids on the normalized type interval

The geometric arguments and half-relaxed limits are provided by OptimizationDynamics.
The companion uses their specialization to the type interval `[0,1]`.
-/

namespace MobiusPricingGames.Foundations

/-- Refining grids on the type interval `[0,1]`. -/
abbrev IsRefiningGrid := OptimizationDynamics.GridApproximation.IsRefiningGrid 0 1

export OptimizationDynamics.GridApproximation
  (relaxedUpperSet relaxedUpper
   relaxedLower relaxedUpperSet_nonempty
   relaxedUpperSet_bddBelow relaxedUpper_le
   relaxedUpper_lt exists_lt_of_lt_relaxedUpper
   relaxedUpper_le_of_le relaxedLower_le_relaxedUpper
   relaxedUpper_upperSemicontinuousOn relaxedUpper_uniform
   relaxedLower_lowerSemicontinuousOn exists_relaxedUpper_argmax
   tendsto_of_abs_sub_lt_one_div testFun_add_penalty
   dist_sq_le_penalty exists_grid_argmax
   dist_pair_lt abs_lt_of_dist_pair_lt)

end MobiusPricingGames.Foundations
