/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import OptimizationDynamics.Game.MobiusPricing.Allocation.Approximate
import MobiusPricingGames.Convergence.Rates.Power
import MobiusPricingGames.Model.Members.Allocation

/-!
# Approximate equilibria near the rest point, under every tie rule

Paper: Theorem 2(b), Corollary 1.

A strategy `β` close to the rest point `β*` need not be continuous or strictly increasing, so
the implied type of a price is no longer well defined: prices may be tied with an interval of
rival types.  We bracket it by the two *generalized inverses*

  `lowerImplied β z = sup ({s ∈ [0,1] | β s < z} ∪ {0})`,
  `upperImplied β z = inf ({s ∈ [0,1] | z < β s} ∪ {1})`:

a rival type below `lowerImplied β z` surely undercuts `z`, and one above `upperImplied β z`
surely does not.  A *tie rule* is any winning probability between "lose all ties" and "win all
ties".

## Main results

* `lowerImplied_mem_Icc`, `upperImplied_mem_Icc`, `impliedType_sub_le_lowerImplied`,
  `upperImplied_le_impliedType_add` (and the two outer bounds): **the sandwich**.  If `β*` is
  continuous and strictly increasing on `[0,1]` and `|β − β*| ≤ δ` there, both generalized
  inverses of `β` at `z` lie in `[x*(z − δ), x*(z + δ)]`, `x* = impliedType β*`.  No
  monotonicity of `β` is needed.
* `AllocationData.approxEquilibrium` (allocation games): if `β*` has slope at least `u₋ > 0`,
  `Q` is `q₊`-Lipschitz, `|β − β*| ≤ δ` and `m ≤ β` on `[0,1]`, then under every tie rule no type
  gains more than `2 δ κ Q 0 + 2 δ κ q₊ (β* c − m c) / u₋` by deviating to any price.
* `AuctionHyp.approxEquilibrium`, `AuctionHyp.solution_approxEquilibrium_two`,
  `AuctionHyp.solution_approxEquilibrium_many` (first-price auctions): the loss bound
  `2 δ (1 + n f₊² / f₋)`, and the solution `β(t,·)` of the auction game is an
  `ε(t)`-equilibrium against every price under every tie rule, with `ε(t) = 2 (1 + n f₊²/f₋)
  e^{−f₋ t}` for `n = 2` and `2 (1 + n f₊²/f₋) (1 + (n − 2) f₋^{n−1} t)^{−1/(n−2)}` for `n ≥ 3`.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology MeasureTheory

/-! ### Generalized inverses and the sandwich -/

export OptimizationDynamics.Game.MobiusPricing
  (lowerImplied upperImplied le_lowerImplied upperImplied_le lowerImplied_le le_upperImplied
   lowerImplied_mem_Icc upperImplied_mem_Icc lt_of_lt_impliedType lt_of_impliedType_lt
   impliedType_monotone impliedType_continuous le_of_impliedType impliedType_sub_le_lowerImplied
   upperImplied_le_impliedType_add lowerImplied_le_impliedType_add impliedType_sub_le_upperImplied
   uIcc_implied_subset)

namespace AllocationData
export OptimizationDynamics.Game.MobiusPricing.AllocationData (Q_nonneg approxEquilibrium)
end AllocationData

/-! ### Application to the first-price auction -/

namespace AuctionHyp

variable {f : ℝ → ℝ} {n : ℕ} {fm fp : ℝ} (h : AuctionHyp f n fm fp)
include h

theorem costDensity : CostDensity f fm fp := ⟨h.hf, h.hF1, h.hfm, h.hlo, h.hhi⟩

/-- The first-price auction is the allocation game `Q = S^{n−1}`, `q = −Q'`, `m = id`. -/
theorem allocationData : AllocationData (primitiveA f n) (primitiveB f n) (fun c ↦ c) :=
  firstPriceAlloc_data h.costDensity h.hn (m := fun c ↦ c) continuousOn_id strictMonoOn_id

/-- The closed-form rest point of the allocation game is the auction equilibrium. -/
theorem allocRest_eq : EqOn (allocRest (primitiveA f n) (primitiveB f n) (fun c ↦ c))
    (auctionEq f n) (Icc 0 1) := fun c hc ↦ by
  rw [auctionEq_eq_generalEquilibrium hc]
  exact firstPrice_allocRest_eq h.costDensity h.hn hc

/-- The chord bound of the rest point, with `u₋ = (n−1) f₋ / (n f₊)`. -/
theorem allocRest_chord : ∀ c x : ℝ, 0 ≤ c → c ≤ x → x ≤ 1 →
    h.slopeConst * (x - c) ≤ allocRest (primitiveA f n) (primitiveB f n) (fun c ↦ c) x -
      allocRest (primitiveA f n) (primitiveB f n) (fun c ↦ c) c := fun c x hc hcx hx ↦ by
  rw [h.allocRest_eq ⟨hc, hcx.trans hx⟩, h.allocRest_eq ⟨hc.trans hcx, hx⟩]
  exact h.chord_ge hc hcx hx

/-- The allocation `S^{n−1}` is Lipschitz with constant `q₊ = (n−1) f₊`. -/
theorem primitiveA_lip : ∀ c x : ℝ, 0 ≤ c → c ≤ x → x ≤ 1 →
    primitiveA f n c - primitiveA f n x ≤ ((n : ℝ) - 1) * fp * (x - c) := fun c x hc hcx hx ↦ by
  have hD := h.allocationData
  have hcI : c ∈ Icc (0:ℝ) 1 := ⟨hc, hcx.trans hx⟩
  have hxI : x ∈ Icc (0:ℝ) 1 := ⟨hc.trans hcx, hx⟩
  rw [hD.Q_sub hcI hxI]
  have hle := intervalIntegral.integral_mono_on hcx (hD.intervalIntegrable_q hcI hxI)
    (intervalIntegrable_const (c := ((n : ℝ) - 1) * fp)) fun t ht ↦ by
      have htI : t ∈ Icc (0:ℝ) 1 := ⟨hc.trans ht.1, ht.2.trans hx⟩
      have hB := auctionB_le (n := n) (by have := h.hn; omega) h.hf h.hF1 h.hfm h.hlo h.hhi htI
      rwa [auctionB_eq_primitiveB htI] at hB
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith

/-- **First-price auctions: every tie rule gives a `2 δ (1 + n f₊²/f₋)`-equilibrium.**  If
`|β − β*| ≤ δ` and `c ≤ β c` on `[0,1]`, and `P` is a winning probability between losing and
winning all ties, then no type `c ∈ [0,1]` gains more than `2 δ (1 + n f₊² / f₋)` by posting any
price `z` instead of `β c`. -/
theorem approxEquilibrium {δ : ℝ} (hδ0 : 0 ≤ δ) {β : ℝ → ℝ}
    (hδ : ∀ c ∈ Icc (0:ℝ) 1, |β c - auctionEq f n c| ≤ δ)
    (hcβ : ∀ c ∈ Icc (0:ℝ) 1, c ≤ β c) {P : ℝ → ℝ}
    (hP : ∀ z, primitiveA f n (upperImplied β z) ≤ P z ∧ P z ≤ primitiveA f n (lowerImplied β z))
    {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) (z : ℝ) :
    (z - c) * P z - (β c - c) * P (β c) ≤ 2 * δ * (1 + n * fp ^ 2 / fm) := by
  have hD := h.allocationData
  have hδ' : ∀ c ∈ Icc (0:ℝ) 1,
      |β c - allocRest (primitiveA f n) (primitiveB f n) (fun c ↦ c) c| ≤ δ :=
    fun c hc ↦ by rw [h.allocRest_eq hc]; exact hδ c hc
  have hmain := hD.approxEquilibrium one_pos h.slopeConst_pos h.allocRest_chord h.primitiveA_lip
    hδ0 hδ' hcβ hP hc z
  simp only [one_mul, mul_one, primitiveA_zero] at hmain
  set D := allocRest (primitiveA f n) (primitiveB f n) (fun c ↦ c) c - c
  have hD1 : D ≤ 1 := by
    have := hD.allocRest_le hc
    linarith [hc.1]
  have hD0 : 0 ≤ D := sub_nonneg.2 (hD.le_allocRest hc)
  have hn1 : (0:ℝ) < (n : ℝ) - 1 := by
    have : (2:ℝ) ≤ n := by exact_mod_cast h.hn
    linarith
  have hfp := h.fp_pos
  have hfm := h.hfm
  have e : 2 * δ * (((n : ℝ) - 1) * fp) * D / h.slopeConst = D * (2 * δ * (n * fp ^ 2 / fm)) := by
    unfold slopeConst
    field_simp
  have hK : 0 ≤ 2 * δ * (n * fp ^ 2 / fm) := by positivity
  nlinarith

/-- **First-price auctions with two bidders: the solution is an `ε(t)`-equilibrium** against
every price under every tie rule, with `ε(t) = 2 (1 + n f₊²/f₋) e^{−f₋ t}`. -/
theorem solution_approxEquilibrium_two (h2 : n = 2) {b : ℝ → ℝ}
    (hb : (auctionGame h).Feasible b) {β : ℝ → ℝ → ℝ} (hβ : (auctionGame h).IsSolution b β)
    {t : ℝ} (ht : 0 ≤ t) {P : ℝ → ℝ}
    (hP : ∀ z, primitiveA f n (upperImplied (β t) z) ≤ P z ∧
      P z ≤ primitiveA f n (lowerImplied (β t) z))
    {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) (z : ℝ) :
    (z - c) * P z - (β t c - c) * P (β t c) ≤
      2 * (1 + n * fp ^ 2 / fm) * Real.exp (-(fm * t)) := by
  have := h.approxEquilibrium (Real.exp_pos _).le (h.upper_bound_two h2 hb hβ t ht)
    (fun c hc ↦ hβ.anchor_le ht hc) hP hc z
  linarith

/-- **First-price auctions with `n ≥ 3` bidders: the solution is an `ε(t)`-equilibrium**
against every price under every tie rule, with
`ε(t) = 2 (1 + n f₊²/f₋) (1 + (n − 2) f₋^{n−1} t)^{−1/(n−2)}`. -/
theorem solution_approxEquilibrium_many (h3 : 3 ≤ n) {b : ℝ → ℝ}
    (hb : (auctionGame h).Feasible b) {β : ℝ → ℝ → ℝ} (hβ : (auctionGame h).IsSolution b β)
    {t : ℝ} (ht : 0 ≤ t) {P : ℝ → ℝ}
    (hP : ∀ z, primitiveA f n (upperImplied (β t) z) ≤ P z ∧
      P z ≤ primitiveA f n (lowerImplied (β t) z))
    {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) (z : ℝ) :
    (z - c) * P z - (β t c - c) * P (β t c) ≤
      2 * (1 + n * fp ^ 2 / fm) * (1 + ((n : ℝ) - 2) * fm ^ (n - 1) * t) ^ (-1 / ((n : ℝ) - 2)) := by
  have hbase : 0 ≤ 1 + ((n : ℝ) - 2) * fm ^ (n - 1) * t := by
    have h3' : (3:ℝ) ≤ n := by exact_mod_cast h3
    have := pow_pos h.hfm (n - 1)
    have := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ (n : ℝ) - 2) this.le) ht
    linarith
  have := h.approxEquilibrium (Real.rpow_nonneg hbase _) (h.upper_bound_many h3 hb hβ t ht)
    (fun c hc ↦ hβ.anchor_le ht hc) hP hc z
  linarith

end AuctionHyp

end MobiusPricingGames
