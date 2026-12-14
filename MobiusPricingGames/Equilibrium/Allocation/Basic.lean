/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import OptimizationDynamics.Game.MobiusPricing.Allocation.Basic
import MobiusPricingGames.Equilibrium.Selection

/-!
# Allocation games

Paper: Proposition 2.3, Table 1, Theorem 2(b).
-/

namespace MobiusPricingGames


export OptimizationDynamics.Game.MobiusPricing
  (AllocationData allocationPayoff allocationPayoff_isMobius allocRest allocRest_of_lt
   allocRest_one intervalIntegrable_of_continuousOn_Icc01)

namespace AllocationData

export OptimizationDynamics.Game.MobiusPricing.AllocationData
  (continuousOn_qm intervalIntegrable_q intervalIntegrable_qm intervalIntegrable_q_mul Q_eq_integral
   Q_sub Q_antitoneOn integral_q_mul_sub mul_allocRest mul_allocRest_sub Q_mul_allocRest_sub
   m_le_of_le lt_allocRest le_allocRest allocRest_lt allocRest_le allocRest_monotoneOn
   allocRest_continuousOn allocRest_hasDerivAt allocRest_identity allocRest_strictMonoOn_iff
   Q_eq_of_allocRest_eq mimic_le allocationPayoff_le allocRest_isSymmetricBNE)

end AllocationData

end MobiusPricingGames
