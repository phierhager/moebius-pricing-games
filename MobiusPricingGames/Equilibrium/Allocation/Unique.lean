/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import OptimizationDynamics.Game.MobiusPricing.Allocation.Ties
import MobiusPricingGames.Equilibrium.Allocation.Basic

/-!
# Allocation games: uniqueness beyond the regular class

Paper: Theorem 2(b).
-/

namespace MobiusPricingGames


export OptimizationDynamics.Game.MobiusPricing
  (revealed_increment_le eq_of_revealed tieLower tieUpper IsAllocTieRule tiePayoff le_tieLower
   tieUpper_le tieLower_le le_tieUpper tieLower_mem tieUpper_mem tieUpper_le_tieLower tieLower_apply
   tieUpper_eq_tieLower isTieRule_of_strictMonoOn tieLower_eq_impliedType)

namespace IsAllocTieRule
export OptimizationDynamics.Game.MobiusPricing.IsAllocTieRule (eq_of_strictMonoOn)
end IsAllocTieRule

namespace AllocationData
export OptimizationDynamics.Game.MobiusPricing.AllocationData
  (Q_nonneg_tie eqOn_allocRest_of_revealed bne_eq_allocRest_of_strictMonoOn strictMonoOn_of_tie
   bne_eq_allocRest_of_tie allocRest_isSymmetricBNE_tie existsUnique_bne_of_tie)
end AllocationData

end MobiusPricingGames
