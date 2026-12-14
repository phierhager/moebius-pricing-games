/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Model.Membership.CutoffLeibniz
import OptimizationDynamics.Game.MobiusPricing.PayoffField

/-! # The cutoff payoff with two outcomes -/

namespace MobiusPricingGames.Foundations

export OptimizationDynamics.Game.MobiusPricing
  (twoOutcomePayoff twoOutcomeSensitivity
   twoOutcomePayoff_eq_outcome_integrals twoOutcomePayoff_hasDerivAt)

end MobiusPricingGames.Foundations
