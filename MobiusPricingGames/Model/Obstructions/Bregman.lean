/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.MirrorFlow.MintyBregman

/-! Reusable weighted Minty and Bregman calculus is supplied by OptimizationDynamics. -/

namespace MobiusPricingGames

export OptimizationDynamics (minty_density_sigmaFinite mintyIntegralMap mintyIntegralMap_apply WeightedMinty
  StrictWeightedMinty mintyIntegralMap_hasDerivAt mintyIntegralMap_hasDerivAt_of_ae_remainder typewise_minty_density_deriv
  bregmanDivergence bregman_pos bregman_nonneg_and_eq_zero bregman_hasDerivAt
  minty_bregman_descent_of_dual weightedMinty_bregman_descent)

namespace StrictWeightedMinty
export OptimizationDynamics.StrictWeightedMinty (weightedMinty)
end StrictWeightedMinty

end MobiusPricingGames
