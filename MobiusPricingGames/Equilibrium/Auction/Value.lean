/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Equilibrium.Auction.Basic
import MobiusPricingGames.Model.Members.Basic

/-!
# Corollary 1 in value coordinates (selling auctions)

Paper: Corollary 1.

A selling bid function `α₀` with `0 ≤ α₀(v) ≤ v` corresponds to the procurement strategy
`β₀(c) = 1 − α₀(1 − c)`; the selling dynamics is the reflection `α(t,v) = 1 − β(t, 1 − v)`.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology MeasureTheory

namespace AuctionHyp

variable {f : ℝ → ℝ} {n : ℕ} {fm fp : ℝ} (h : AuctionHyp f n fm fp)
include h

omit h in
/-- The selling-auction equilibrium `α*(v) = v − F_V(v)^{1−n} ∫₀^v F_V^{n−1}`, with
`F_V(v) = S(1 − v)`, is the reflection of the procurement equilibrium. -/
theorem sellingEq_formula {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    1 - auctionEq f n (1 - v) =
      v - (∫ s in (0 : ℝ)..v, costSurvival f (1 - s) ^ (n - 1)) /
        costSurvival f (1 - v) ^ (n - 1) := by
  have h1v : 1 - v ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  rw [AuctionHyp.auctionEq_eq_generalEquilibrium h1v]
  exact reflect_generalEquilibrium f n v

end AuctionHyp

end MobiusPricingGames
