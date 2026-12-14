/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Equilibrium.Allocation.Basic
import MobiusPricingGames.Equilibrium.Auction.Basic

/-!
# A reserve price: a positive direct effect at the top type

Paper: Remark 2.4.

In the first-price procurement auction with `n ≥ 2` bidders and a reserve price `r ∈ (0,1)`,
the types with cost above `r` abstain.  Write the participating types as `c ∈ [0,1]`, with cost
`r c`.  A bidder wins when every rival has a higher cost, abstaining rivals included, so the
price of type `x` wins with probability `S(r x)^{n−1}`.  This is the allocation payoff with
`Q c = S(r c)^{n−1}`, `q c = r B(r c)` and cost `m c = r c` (`reservePayoff`).  It is a Möbius
pricing game (`reserve_isMobius`) whose coefficients satisfy Assumption 1 (`reserveGame`).  The
cap is the reserve, `C = μ 1 = r` (`reserveGame_cap`), and the direct effect of the top type is
`S(r)^{n−1} > 0`, the probability that all rivals abstain (`reserveGame_A_one_pos`).  So
Assumption 1 without `A 1 = 0` covers reserve prices.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set

variable {f : ℝ → ℝ} {n : ℕ} {fm fp : ℝ}

/-- A participating type `c ∈ [0,1]` has cost `r c ∈ [0,1]`. -/
theorem reserve_mem {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    r * c ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hr.le hc.1, (mul_le_of_le_one_right hr.le hc.2).trans hr1⟩

theorem reserve_mem_Ico {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) :
    r * c ∈ Ico (0 : ℝ) 1 :=
  ⟨mul_nonneg hr.le hc.1, (mul_lt_of_lt_one_right hr hc.2).trans_le hr1⟩

/-- **The first-price procurement auction with reserve price `r`**, in the participating types:
`A c = S(r c)^{n−1}`, `B c = r B(r c)`, `μ c = r c`. -/
noncomputable def reserveGame (h : AuctionHyp f n fm fp) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    PricingGame where
  A := fun c ↦ primitiveA f n (r * c)
  B := fun c ↦ r * primitiveB f n (r * c)
  μ := fun c ↦ r * c
  hAc := (primitiveA_continuousOn (by have := h.hn; omega) h.hf).comp
    (continuous_const_mul r).continuousOn fun _ hc ↦ reserve_mem hr hr1 hc
  hBc := continuousOn_const.mul ((primitiveB_continuousOn h.hf).comp
    (continuous_const_mul r).continuousOn fun _ hc ↦ reserve_mem hr hr1 hc)
  hμc := (continuous_const_mul r).continuousOn
  hApos := fun _ hc ↦ primitiveA_pos h.hf h.hF1 h.hfm h.hlo (reserve_mem_Ico hr hr1 hc)
  hBpos := fun _ hc ↦
    mul_pos hr (primitiveB_pos h.hn h.hf h.hF1 h.hfm h.hlo (reserve_mem_Ico hr hr1 hc))
  hμ := fun _ _ _ _ hxy ↦ mul_le_mul_of_nonneg_left hxy hr.le

/-- The cap of the reserve-price game is the reserve. -/
theorem reserveGame_cap (h : AuctionHyp f n fm fp) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (reserveGame h hr hr1).μ 1 = r :=
  mul_one r

/-- **The top participating type wins with positive probability**: `A 1 = S(r)^{n−1} > 0`, the
probability that all rivals abstain. -/
theorem reserveGame_A_one_pos (h : AuctionHyp f n fm fp) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    0 < (reserveGame h hr hr1.le).A 1 := by
  show 0 < primitiveA f n (r * 1)
  rw [mul_one]
  exact primitiveA_pos h.hf h.hF1 h.hfm h.hlo ⟨hr.le, hr1⟩

/-- The reserve-price payoff: a price `z` of participating type `c` earns `z − r c` when every
rival has a higher cost, abstaining rivals included. -/
noncomputable def reservePayoff (f : ℝ → ℝ) (n : ℕ) (r : ℝ) : ℝ → (ℝ → ℝ) → ℝ → ℝ :=
  allocationPayoff 1 (fun c ↦ r * c) (fun c ↦ primitiveA f n (r * c))

/-- **The reserve-price auction is a Möbius pricing game** with the coefficients of
`reserveGame`. -/
theorem reserve_isMobius (h : AuctionHyp f n fm fp) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    IsMobiusPricingGame (reservePayoff f n r) (reserveGame h hr hr1).A (reserveGame h hr hr1).B
      (reserveGame h hr hr1).μ := by
  have hM := allocationPayoff_isMobius (κ := 1) (m := fun c ↦ r * c)
    (Q := fun c ↦ primitiveA f n (r * c)) (q := fun c ↦ r * primitiveB f n (r * c))
    fun c hc ↦ by
      have hrc : r * c ∈ Ioo (0 : ℝ) 1 :=
        ⟨mul_pos hr hc.1, (mul_lt_of_lt_one_right hr hc.2).trans_le hr1⟩
      show HasDerivAt (fun c ↦ primitiveA f n (r * c)) (-(r * primitiveB f n (r * c))) c
      exact ((primitiveA_hasDerivAt (by have := h.hn; omega) h.hf hrc).comp c
        ((hasDerivAt_id' c).const_mul r)).congr_deriv (by ring)
  show IsMobiusPricingGame (allocationPayoff 1 (fun c ↦ r * c) (fun c ↦ primitiveA f n (r * c)))
    (fun c ↦ primitiveA f n (r * c)) (fun c ↦ r * primitiveB f n (r * c)) (fun c ↦ r * c)
  simpa only [one_mul] using hM

end MobiusPricingGames
