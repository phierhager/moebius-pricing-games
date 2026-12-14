/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Model.MirrorMap.Defs
import OptimizationDynamics.Dynamics.MobiusPricing.MetricTools

/-!
# Metric viscosity tools

Paper: Lemmas B.4–B.6. Classical tests, clipped barriers, time shifts, and
monotonicity in the type are shared with OptimizationDynamics.
-/

namespace MobiusPricingGames

export OptimizationDynamics.Game.MobiusPricing
  (mul_singularH_le_of_slope_le hasDerivAt_max_sub_zero_sq
   isMetricSub_of_classical isMetricSuper_of_classical isMetricSolution_of_classical
   isMetricSuper_min_cap isMetricSub_max_anchor)

namespace IsMetricSub
export OptimizationDynamics.Game.MobiusPricing.IsMetricSub (shift monotoneOn)
end IsMetricSub

namespace IsMetricSuper
export OptimizationDynamics.Game.MobiusPricing.IsMetricSuper (shift)
end IsMetricSuper

namespace IsMetricSolution
export OptimizationDynamics.Game.MobiusPricing.IsMetricSolution (shift monotoneOn)
end IsMetricSolution

end MobiusPricingGames
