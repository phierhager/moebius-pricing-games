/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.Floor.AuctionInstance

/-!
# The limit of gradient learning is the Bayes–Nash equilibrium
-/

namespace MobiusPricingGames.Foundations

open Set Classical

/-- **`auctionEq` is the classical equilibrium formula on `[0,1]`.** -/
theorem auctionEq_eq_generalEquilibrium {f : ℝ → ℝ} {n : ℕ} {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) :
    auctionEq f n c = generalEquilibrium (primitiveA f n) c := by
  unfold auctionEq generalEquilibrium
  congr 2
  · refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hc.2] at hx
    exact auctionA_eq_primitiveA ⟨hc.1.trans hx.1, hx.2⟩
  · exact auctionA_eq_primitiveA hc

end MobiusPricingGames.Foundations
