/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import MobiusPricingGames.Model.Obstructions.WeightedMintyCore
import MobiusPricingGames.Equilibrium.Auction.Basic
import MobiusPricingGames.Equilibrium.Interdependent
import MobiusPricingGames.Model.Obstructions.Bregman
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.Order.ProjIcc

/-! The local weighted Minty obstruction. A narrow downward bump keeps a small,
fixed slope amplitude. Rescaling its support gives a positive limiting pairing. -/

namespace MobiusPricingGames

open Set Filter MeasureTheory intervalIntegral Metric
open scoped Topology

/-- The paper's local weighted Minty failure proposition for first-price procurement,
for all bidder counts and all continuous strictly positive cost densities. -/
theorem AuctionHyp.local_weighted_minty_failure {f : ℝ → ℝ} {n : ℕ} {fm fp : ℝ}
    (h : AuctionHyp f n fm fp) {ω : ℝ × ℝ → ℝ} (hω : ContinuousOn ω mintyWeightDomain)
    (hωpos : ∀ p ∈ mintyWeightDomain, 0 < ω p) {ε : ℝ} (hε : 0 < ε) :
    LocalWeightedMintyWitness (auctionGame h).A (auctionGame h).B (auctionGame h).rest ω ε := by
  let G := auctionGame h
  let s : ℝ → ℝ := fun c ↦ G.B c / G.A c * (G.rest c - c)
  have hcap (c : ℝ) (hc : c ∈ Ico 0 1) : G.μ c < G.μ 1 := hc.2
  have hgap (c : ℝ) (hc : c ∈ Ioo 0 1) : c < G.rest c :=
    G.lt_rest_of_lt_cap hcap (Ioo_subset_Ico_self hc)
  have hs : ContinuousOn s (Ioo 0 1) :=
    ((G.hBc.mono Ioo_subset_Icc_self).div (G.hAc.mono Ioo_subset_Icc_self)
      (fun c hc ↦ (G.hApos c (Ioo_subset_Ico_self hc)).ne')).mul
      ((G.rest_continuous.sub continuous_id).continuousOn)
  refine MobiusPricingGames.local_weighted_minty_failure (s := s)
    (G.hAc.mono Ioo_subset_Icc_self) (G.hBc.mono Ioo_subset_Icc_self)
    G.rest_continuous.continuousOn hs (fun c hc ↦ G.rest_hasDerivAt (Ioo_subset_Ico_self hc))
    ?_ (fun c hc ↦ G.hApos c (Ioo_subset_Ico_self hc)) ?_ (fun _ hc ↦ G.rest_bounds hc) ?_
    hω hωpos hε
  · intro c hc
    have hc' := Ioo_subset_Ico_self hc
    exact mul_pos (div_pos (G.hBpos c hc') (G.hApos c hc')) (sub_pos.mpr (hgap c hc))
  · intro c hc
    have hlt := G.rest_strictMonoOn_of_lt_cap hcap (Ioo_subset_Icc_self hc)
      (right_mem_Icc.mpr zero_le_one) hc.2
    rw [G.rest_one] at hlt
    exact ⟨hgap c hc, hlt⟩
  · intro c hc
    dsimp [s]
    field_simp [(G.hApos c (Ioo_subset_Ico_self hc)).ne']

end MobiusPricingGames
