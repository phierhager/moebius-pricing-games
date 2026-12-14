/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Convergence.Solution

/-!
# Grids uniform in the loss coordinate
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set

namespace PricingGame

variable (G : PricingGame)

/-! ### The loss coordinate and its inverse -/

theorem X_zero : G.X 0 = 0 := by
  show lossCoord G.B 0 = 0
  simp [lossCoord]

theorem X_strictMonoOn : StrictMonoOn G.X (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) G.X_continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  show 0 < deriv (lossCoord G.B) x
  rw [(lossCoord_hasDerivAt G.hBc x).deriv, ext01_eq G.B ⟨hx.1.le, hx.2.le⟩]
  exact G.hBpos x ⟨hx.1.le, hx.2⟩

theorem X_one_pos : 0 < G.X 1 := by
  have := G.X_strictMonoOn ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  rwa [X_zero] at this

theorem X_nonneg {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : 0 ≤ G.X c := by
  have := G.X_monotoneOn ⟨le_rfl, zero_le_one⟩ hc hc.1
  rwa [X_zero] at this

/-! ### The `X`-uniform grid -/

/-! ### The `X`-uniform grid as a grid -/

end PricingGame

end MobiusPricingGames
