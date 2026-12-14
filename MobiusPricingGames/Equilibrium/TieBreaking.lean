/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Equilibrium.Approximate.General

/-!
# Tie-breaking rules

Paper: Theorem 2(e).

Section 4 of the paper defines the payoff under a tie-breaking rule: against a feasible
(nondecreasing) strategy `β`, the price `z` loses against the rival statistics below
`x⁻ = lowerImplied β z`, wins against those above `x⁺ = upperImplied β z`, and against a tied
statistic `s ∈ (x⁻, x⁺)` earns a convex combination `θ W + (1 − θ) V` of the winning and the
losing profit.

* `lowerImplied_le_upperImplied`: for a nondecreasing strategy `x⁻ ≤ x⁺`.
* `convexTiePayoff`: the payoff of the paper's tie-breaking rule.
* `convexTiePayoff_isInterimTieRule`: this payoff is an interim tie rule
  (`IsInterimTieRule`), so `interim_tieRule_approxBNE` and `interim_tieRule_strictGain`
  (Theorem 2(e)) apply to every tie-breaking rule of the paper.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set MeasureTheory

variable {W V : ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ} {zlo zhi : ℝ} {β : ℝ → ℝ}

/-- For a nondecreasing strategy the lower generalized inverse lies below the upper one. -/
theorem lowerImplied_le_upperImplied (hβ : MonotoneOn β (Icc 0 1)) (z : ℝ) :
    lowerImplied β z ≤ upperImplied β z :=
  lowerImplied_le (upperImplied_mem_Icc β z).1 fun s hs hβs ↦
    le_upperImplied hs.2 fun s' hs' hzs' ↦ not_lt.1 fun h ↦ by
      have := hβ hs' hs h.le
      linarith

/-- **The payoff under a tie-breaking rule of the paper**: losing below `x⁻ = lowerImplied β z`,
winning above `x⁺ = upperImplied β z`, and against a tied statistic `s ∈ (x⁻, x⁺)` the convex
combination `θ c z s · W + (1 − θ c z s) · V` of the winning and the losing profit. -/
noncomputable def convexTiePayoff (W V : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (θ : ℝ → ℝ → ℝ → ℝ) (β : ℝ → ℝ) (c z : ℝ) : ℝ :=
  (∫ s in (0:ℝ)..lowerImplied β z, V c z s * g c s)
    + (∫ s in lowerImplied β z..upperImplied β z,
        (θ c z s * W c z s + (1 - θ c z s) * V c z s) * g c s)
    + ∫ s in upperImplied β z..1, W c z s * g c s

/-- **Tie-breaking rules of the paper are interim tie rules.**  If `β` is nondecreasing on
`[0,1]`, `W g` and `V g` are jointly continuous on `[0,1] × [zlo, zhi] × [0,1]`, `g ≥ 0` there,
and the tie weights lie in `[0,1]`, then the payoff `convexTiePayoff` is within
`∫_{x⁻}^{x⁺} (|W| + |V|) g` of the payoff (2.1) with implied type `x⁻`. -/
theorem convexTiePayoff_isInterimTieRule (hβ : MonotoneOn β (Icc 0 1))
    (hW : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ W p.1 p.2.1 p.2.2 * g p.1 p.2.2)
      (Icc 0 1 ×ˢ Icc zlo zhi ×ˢ Icc 0 1))
    (hV : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ V p.1 p.2.1 p.2.2 * g p.1 p.2.2)
      (Icc 0 1 ×ˢ Icc zlo zhi ×ˢ Icc 0 1))
    (hg : ∀ c ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ g c s)
    {θ : ℝ → ℝ → ℝ → ℝ} (hθ : ∀ c z s, θ c z s ∈ Icc (0:ℝ) 1) :
    IsInterimTieRule W V g zlo zhi β (convexTiePayoff W V g θ β) := by
  intro c hc z hz
  have ha : lowerImplied β z ∈ Icc (0:ℝ) 1 := lowerImplied_mem_Icc β z
  have hb : upperImplied β z ∈ Icc (0:ℝ) 1 := upperImplied_mem_Icc β z
  have hab : lowerImplied β z ≤ upperImplied β z := lowerImplied_le_upperImplied hβ z
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hmap : MapsTo (fun s : ℝ ↦ ((c, z, s) : ℝ × ℝ × ℝ)) (Icc 0 1)
      (Icc 0 1 ×ˢ Icc zlo zhi ×ˢ Icc 0 1) := fun s hs ↦ ⟨hc, hz, hs⟩
  have hcont : ContinuousOn (fun s : ℝ ↦ ((c, z, s) : ℝ × ℝ × ℝ)) (Icc 0 1) := by fun_prop
  have hWs : ContinuousOn (fun s ↦ W c z s * g c s) (Icc 0 1) := hW.comp hcont hmap
  have hVs : ContinuousOn (fun s ↦ V c z s * g c s) (Icc 0 1) := hV.comp hcont hmap
  have hWab : IntervalIntegrable (fun s ↦ W c z s * g c s) volume (lowerImplied β z)
      (upperImplied β z) := (hWs.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hWb1 : IntervalIntegrable (fun s ↦ W c z s * g c s) volume (upperImplied β z) 1 :=
    (hWs.mono (uIcc_subset_Icc hb h1)).intervalIntegrable
  have hMcont : ContinuousOn (fun s ↦ (|W c z s| + |V c z s|) * g c s) (Icc 0 1) := by
    refine (hWs.abs.add hVs.abs).congr fun s hs ↦ ?_
    have hgs := hg c hc s hs
    simp only [Pi.add_apply, add_mul, abs_mul, abs_of_nonneg hgs]
  have hMab : IntervalIntegrable (fun s ↦ (|W c z s| + |V c z s|) * g c s) volume
      (lowerImplied β z) (upperImplied β z) :=
    (hMcont.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  -- the payoff (2.1) at the implied type `x⁻`, split at `x⁺`
  have hsplit : payoffAt W V g c z (lowerImplied β z)
      = (∫ s in (0:ℝ)..lowerImplied β z, V c z s * g c s)
        + (∫ s in lowerImplied β z..upperImplied β z, W c z s * g c s)
        + ∫ s in upperImplied β z..1, W c z s * g c s := by
    rw [payoffAt, add_assoc, intervalIntegral.integral_add_adjacent_intervals hWab hWb1]
  have hdiff : convexTiePayoff W V g θ β c z - payoffAt W V g c z (lowerImplied β z)
      = (∫ s in lowerImplied β z..upperImplied β z,
          (θ c z s * W c z s + (1 - θ c z s) * V c z s) * g c s)
        - ∫ s in lowerImplied β z..upperImplied β z, W c z s * g c s := by
    rw [hsplit, convexTiePayoff]
    ring
  -- pointwise bounds on the tie interval
  have hpt : ∀ s ∈ Icc (0:ℝ) 1, |W c z s * g c s| ≤ (|W c z s| + |V c z s|) * g c s ∧
      |(θ c z s * W c z s + (1 - θ c z s) * V c z s) * g c s - W c z s * g c s|
        ≤ (|W c z s| + |V c z s|) * g c s := by
    intro s hs
    have hgs := hg c hc s hs
    obtain ⟨hθ0, hθ1⟩ := hθ c z s
    constructor
    · rw [abs_mul, abs_of_nonneg hgs]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) hgs
    · have heq : (θ c z s * W c z s + (1 - θ c z s) * V c z s) * g c s - W c z s * g c s
          = (1 - θ c z s) * (V c z s - W c z s) * g c s := by ring
      have hvw : |V c z s - W c z s| ≤ |W c z s| + |V c z s| := by
        rw [abs_le]
        constructor <;> linarith [le_abs_self (V c z s), neg_abs_le (V c z s),
          le_abs_self (W c z s), neg_abs_le (W c z s)]
      rw [heq, abs_mul, abs_mul, abs_of_nonneg hgs,
        abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - θ c z s)]
      have hprod : (1 - θ c z s) * |V c z s - W c z s| ≤ |W c z s| + |V c z s| := by
        calc (1 - θ c z s) * |V c z s - W c z s| ≤ 1 * (|W c z s| + |V c z s|) :=
              mul_le_mul (by linarith) hvw (abs_nonneg _) zero_le_one
          _ = |W c z s| + |V c z s| := one_mul _
      exact mul_le_mul_of_nonneg_right hprod hgs
  have hIoc : ∀ s ∈ Ioc (lowerImplied β z) (upperImplied β z), s ∈ Icc (0:ℝ) 1 :=
    fun s hs ↦ ⟨ha.1.trans hs.1.le, hs.2.trans hb.2⟩
  refine ⟨lowerImplied β z, left_mem_uIcc, ?_⟩
  rw [hdiff]
  by_cases hT : IntervalIntegrable
      (fun s ↦ (θ c z s * W c z s + (1 - θ c z s) * V c z s) * g c s) volume
      (lowerImplied β z) (upperImplied β z)
  · rw [← intervalIntegral.integral_sub hT hWab]
    have := intervalIntegral.norm_integral_le_of_norm_le hab
      (ae_of_all _ fun s hs ↦ by rw [Real.norm_eq_abs]; exact (hpt s (hIoc s hs)).2) hMab
    simpa only [Real.norm_eq_abs] using this
  · rw [intervalIntegral.integral_undef hT, zero_sub, abs_neg]
    have := intervalIntegral.norm_integral_le_of_norm_le hab
      (ae_of_all _ fun s hs ↦ by rw [Real.norm_eq_abs]; exact (hpt s (hIoc s hs)).1) hMab
    simpa only [Real.norm_eq_abs] using this

end MobiusPricingGames
