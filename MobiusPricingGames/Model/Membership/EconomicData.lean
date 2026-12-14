/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib

/-!
# Economic conditions checked from the game coefficients

The break-even action increases at a positive rate with private cost. The
aggregate direct price sensitivity cannot fall arbitrarily fast with cost,
and the marginal allocation loss has bounded density times net sensitivity.
These conditions give a coefficient certificate, not a restriction on profits
away from the symmetric diagonal, and require no slope bound on initial bids.
-/

namespace MobiusPricingGames.Foundations

open Set

/-- Primitives extracted from the actual game's symmetric gradient. Bounds
are on aggregate marginal returns and break-even prices, not on a preselected
payoff representation. The `A`-bound allows corners and increasing segments.
-/
structure EconomicMobiusData where
  A : ℝ → ℝ
  B : ℝ → ℝ
  μ : ℝ → ℝ
  X : ℝ → ℝ
  m : ℝ
  K : ℝ
  M : ℝ
  hm : 0 < m
  hK : 0 ≤ K
  hM : 0 ≤ M
  hAc : ContinuousOn A (Icc 0 1)
  hBc : Continuous B
  hμc : Continuous μ
  hX : ∀ c : ℝ, HasDerivAt X (B c) c
  hBpos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < B c
  hBbound : ∀ c ∈ Ioo (0 : ℝ) 1, B c ≤ M
  hAnonneg : ∀ c ∈ Ico (0 : ℝ) 1, 0 ≤ A c
  hA1 : A 1 = 0
  hcost : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → m * (b - a) ≤ μ b - μ a
  hreturn : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → -K * (b - a) ≤ A b - A a

end MobiusPricingGames.Foundations
