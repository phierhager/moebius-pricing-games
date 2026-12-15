/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import MobiusPricingGames.FinitePopulation.RandomMatching
import Mathlib.Analysis.Normed.Group.Real

/-! # Convergence and deviation bounds for finite random matching -/

namespace MobiusPricingGames.FinitePopulation

open Finset Set

variable {N r : ℕ}

/-- The maximum absolute error of a finite profile relative to the stationary quotes. -/
noncomputable def quoteError (m : Market N) (p : Fin N → ℝ) : ℝ :=
  ‖p - rest m‖

theorem abs_quote_sub_rest_le (m : Market N) (p : Fin N → ℝ) (i : Fin N) :
    |p i - rest m i| ≤ quoteError m p := by
  simpa only [quoteError, Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (p - rest m) i

/-- The matching game inherits a geometric contraction with the exact minimum loss mass. -/
theorem quoteError_le (hN : 0 < N) (hr : 0 < r) {anchor : Fin N → ℝ}
    (ha : Monotone anchor) {h : ℝ} (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) (p : Fin N → ℝ) (k : ℕ) :
    let m := sampledMarket hN hr anchor ha
    quoteError m (quotes m h p k) ≤ (1 - h * ((1 : ℝ) / N) ^ r) ^ k * quoteError m p := by
  dsimp only
  let m := sampledMarket hN hr anchor ha
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hd : ((1 : ℝ) / N) ^ r ≤ 1 := pow_le_one₀ (by positivity) (div_le_one (by positivity) |>.mpr hn)
  have hc : 0 ≤ 1 - h * ((1 : ℝ) / N) ^ r := by
    linarith [mul_le_mul_of_nonneg_left hd hh₀]
  have hD : 0 ≤ quoteError m p := norm_nonneg _
  change ‖quotes m h p k - rest m‖ ≤ _ * quoteError m p
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (pow_nonneg hc k) hD)).mpr
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact quotes_error m hh₀ hh₁ hc (norm_nonneg _) (sampled_gap_lower hN hr ha)
    (abs_quote_sub_rest_le m p) k i

namespace TieRule

variable (T : TieRule N r)

/-- At any feasible and strictly ordered quote profile, each deviation is bounded by the
self-draw correction and twice its maximum distance from the stationary profile. -/
theorem deviation_gain_le (hN : 0 < N) (hr : 0 < r)
    {anchor p : Fin N → ℝ} (ha : Monotone anchor) {cap : ℝ}
    (hp : StrictMono p) (hfeas : ∀ i, anchor i ≤ p i ∧ p i ≤ cap)
    (i : Fin N) {z : ℝ} (hz : z ∈ Set.Icc (anchor i) cap) :
    T.payoff anchor p i z - T.payoff anchor p i (p i) ≤
      (cap - anchor ⟨0, hN⟩) * (r : ℝ) / N +
        2 * quoteError (sampledMarket hN hr anchor ha) p := by
  classical
  let m := sampledMarket hN hr anchor ha
  let E := quoteError m p
  let R := cap - anchor ⟨0, hN⟩
  let γ : ℝ := (r : ℝ) / N
  have hE : 0 ≤ E := norm_nonneg _
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  have hmargin : 0 ≤ z - anchor i := sub_nonneg.mpr hz.1
  have hR : z - anchor i ≤ R := sub_le_sub hz.2 (ha (by exact Nat.zero_le _))
  have hcurrent : surplus (m.weight i) (anchor i) (rest m i) - E ≤ T.payoff anchor p i (p i) := by
    rw [payoff, T.allocationProb_current hN hp]
    change surplus (m.weight i) (anchor i) (rest m i) - E ≤ surplus (m.weight i) (anchor i) (p i)
    unfold surplus
    have hlo := (abs_le.mp (abs_quote_sub_rest_le m p i)).1
    have he := mul_le_mul_of_nonneg_left hlo (m.weight_nonneg i i.isLt.le)
    have hWE := mul_le_mul_of_nonneg_right (m.weight_le_one i) hE
    change -E ≤ p i - rest m i at hlo
    change m.weight i * -E ≤ m.weight i * (p i - rest m i) at he
    linear_combination he + hWE
  rw [mul_div_assoc]
  change T.payoff anchor p i z - T.payoff anchor p i (p i) ≤ R * γ + 2 * E
  let after := univ.filter (fun j : Fin N ↦ z ≤ p j)
  by_cases hafter : after.Nonempty
  · obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image after Fin.val hafter
    have hzj := (mem_filter.mp hj).2
    have hbefore (k : Fin N) (hk : k < j) : p k < z := by
      by_contra! h
      exact (not_le_of_gt hk) (hjmin k (mem_filter.mpr ⟨mem_univ _, h⟩))
    have hP : T.allocationProb p i z ≤ m.weight j + γ :=
      T.allocationProb_le_first_rank hN i j hbefore
    have hW := m.weight_nonneg j j.isLt.le
    have hclose : p j - rest m j ≤ E := (abs_le.mp (abs_quote_sub_rest_le m p j)).2
    have hWE : m.weight j * E ≤ E := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (m.weight_le_one j) hE
    have hdev : T.payoff anchor p i z ≤ surplus (m.weight i) (anchor i) (rest m i) +
        E + R * γ := calc
      _ ≤ (m.weight j + γ) * (z - anchor i) := mul_le_mul_of_nonneg_right hP hmargin
      _ ≤ surplus (m.weight j) (anchor i) (p j) + R * γ := by
        unfold surplus
        linear_combination mul_le_mul_of_nonneg_left (sub_le_sub_right hzj _) hW +
          mul_le_mul_of_nonneg_left hR hγ
      _ ≤ surplus (m.weight j) (anchor i) (rest m j) + E + R * γ := by
        unfold surplus
        linear_combination mul_le_mul_of_nonneg_left hclose hW + hWE
      _ ≤ _ := by
        exact add_le_add (add_le_add (rest_mimic_best m i j) le_rfl) le_rfl
    linarith
  · have hlast (k : Fin N) : p k < z := by
      by_contra! h
      exact hafter ⟨k, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    have hP : T.allocationProb p i z ≤ γ := by
      have hh := sampleWeight_gap_le (r := r) hN (j := N - 1) (by omega)
      rw [show N - 1 + 1 = N by omega] at hh
      change m.weight (N - 1) - m.weight N ≤ γ at hh
      rw [m.exit_weight, sub_zero] at hh
      have hlastWeight : m.weight (N - 1) = ((1 : ℝ) / N) ^ r := by
        change sampleWeight N r (N - 1) = _
        unfold sampleWeight
        congr 1
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        field_simp
        ring
      rw [T.allocationProb_above_all hN i hlast, ← hlastWeight]
      exact hh
    have hdev : T.payoff anchor p i z ≤ R * γ := calc
      _ ≤ γ * (z - anchor i) := mul_le_mul_of_nonneg_right hP hmargin
      _ ≤ R * γ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hR hγ
    have hnow : 0 ≤ T.payoff anchor p i (p i) := by
      rw [payoff, T.allocationProb_current hN hp, surplus]
      exact mul_nonneg (m.weight_nonneg i i.isLt.le) (sub_nonneg.mpr (hfeas i).1)
    linarith

end TieRule

/-- The finite random-matching theorem. The affine revisions preserve strict order and
feasibility, have the stated stationary tail average, contract the maximum quote error,
and satisfy the deviation bound under every tie rule. -/
theorem randomMatching_convergence (T : TieRule N r) (hN : 0 < N) (hr : 0 < r)
    {anchor p₀ : Fin N → ℝ} (ha : StrictMono anchor)
    {cap h : ℝ} (hcap : ∀ i, anchor i < cap) (hh₀ : 0 < h) (hh₁ : h ≤ 1)
    (hp₀ : StrictMono p₀) (hfeas : ∀ i, anchor i ≤ p₀ i ∧ p₀ i < cap) :
    let m := sampledMarket hN hr anchor ha.monotone
    let p := quotes m h p₀
    (∀ k, StrictMono (p k) ∧ ∀ i, anchor i ≤ p k i ∧ p k i < cap) ∧
    (StrictMono (rest m) ∧ ∀ i, anchor i ≤ rest m i ∧ rest m i < cap) ∧
    (∀ q, revise m h q = q ↔ q = rest m) ∧
    (∀ i, rest m i = (∑ j ∈ Finset.Ico i.val N, gap m j * m.anchorAt j) / m.weight i) ∧
    (∀ k, quoteError m (p k) ≤ (1 - h * ((1 : ℝ) / N) ^ r) ^ k * quoteError m p₀) ∧
    ∀ k i z, z ∈ Set.Icc (anchor i) cap →
      T.payoff anchor (p k) i z - T.payoff anchor (p k) i (p k i) ≤
        (cap - anchor ⟨0, hN⟩) * (r : ℝ) / N + 2 * quoteError m (p k) := by
  dsimp only
  let m := sampledMarket hN hr anchor ha.monotone
  have hinit : Feasible m cap p₀ :=
    ⟨fun i ↦ ⟨(hfeas i).1, (hfeas i).2.le⟩, fun i _ ↦ hp₀.monotone (Nat.le_succ i.val)⟩
  have hall (k : ℕ) : Feasible m cap (quotes m h p₀ k) :=
    quotes_feasible m hh₀.le hh₁ hinit k
  have hstrict (k : ℕ) :
      StrictMono (quotes m h p₀ k) ∧ ∀ i, quotes m h p₀ k i < cap := by
    cases k with
    | zero => exact ⟨hp₀, fun i ↦ (hfeas i).2⟩
    | succ k =>
      exact ⟨revise_strictMono m hh₀ hh₁ (hall k) ha,
        fun i ↦ revise_lt_cap m hh₀ hh₁ (hall k) hcap i⟩
  have hrest := rest_feasible m hN (fun i ↦ (hcap i).le)
  have hrestMono := revise_strictMono m zero_lt_one le_rfl hrest ha
  rw [revise_rest] at hrestMono
  have hrestCap (i : Fin N) := revise_lt_cap m zero_lt_one le_rfl hrest hcap i
  simp only [revise_rest] at hrestCap
  refine ⟨fun k ↦ ⟨(hstrict k).1, fun i ↦ ⟨((hall k).1 i).1, (hstrict k).2 i⟩⟩,
    ⟨hrestMono, fun i ↦ ⟨(hrest.1 i).1, hrestCap i⟩⟩,
    fixed_iff_rest m hN hh₀ hh₁, rest_eq_sum m, quoteError_le hN hr ha.monotone hh₀.le hh₁ p₀, ?_⟩
  intro k i z hz
  exact T.deviation_gain_le hN hr ha.monotone (hstrict k).1 (hall k).1 i hz

end MobiusPricingGames.FinitePopulation
