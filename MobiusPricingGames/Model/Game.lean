/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Model.Membership.Characterization
import MobiusPricingGames.Model.Membership.Economic
import OptimizationDynamics.Game.MobiusPricing.PayoffField

/-!
# Interim payoff and Möbius membership

The general payoff derivative and the two membership tests are provided by
OptimizationDynamics. The legacy names support the exact declarations
listed in the paper companion's audit.
-/

namespace MobiusPricingGames

export OptimizationDynamics.Game.MobiusPricing
  (impliedType impliedType_of_le
   impliedType_of_ge impliedType_mem_Icc
   impliedType_apply impliedType_right_inv
   impliedType_monotoneOn impliedType_continuousAt
   impliedType_hasDerivAt interimPayoff
   priceChannel allocationChannel
   IsMobiusPricingGame PayoffRegular
   PayoffRegular.of_hasDerivAt CoefficientAssumptions
   CoefficientAssumptions.const_mul interimPayoff_hasDerivAt
   affineJet_strictMonoOn affineJet_continuousOn
   IsMobiusPricingGame.channels isMobiusPricingGame_iff
   isMobiusPricingGame_iff_affine tendsto_mul_slope_of_hasDerivAt_mul
   winnerOnly_marginal_relation)

end MobiusPricingGames
