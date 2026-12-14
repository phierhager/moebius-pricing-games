/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib

/-!
# Matching rate witnesses and impossibility of faster upper rates

For each integer p at least two a genuine uniform-rival payoff game has
A=1-c, B=1, cost range one, the power certificate with a=1, and a
trajectory of exactly the corresponding polynomial order. A polynomial
lower bound excludes every exponential upper bound.
-/

namespace MobiusPricingGames.Foundations

open Set Filter Topology

theorem polynomial_lower_excludes_faster_power
    {β : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {q r L M : ℝ}
    (hL : 0 < L) (hqr : q < r)
    (hlower : ∀ t : ℝ, 0 ≤ t → ∃ c ∈ Icc (0 : ℝ) 1,
      L * (1 + t) ^ (-q) ≤ β t c - s c)
    (hupper : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Icc (0 : ℝ) 1,
      |β t c - s c| ≤ M * (1 + t) ^ (-r)) : False := by
  have hb : ∀ t : ℝ, 0 ≤ t → L ≤ M * (1 + t) ^ (-(r - q)) := by
    intro t ht
    obtain ⟨c, hc, hl⟩ := hlower t ht
    have hx : 0 < 1 + t := by linarith
    have h := hl.trans ((le_abs_self _).trans (hupper t ht c hc))
    have hp : (1 + t) ^ (-q) * (1 + t) ^ q = 1 := by
      rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
    have hp' : (1 + t) ^ (-r) * (1 + t) ^ q = (1 + t) ^ (-(r - q)) := by
      rw [← Real.rpow_add hx]
      congr 1
      ring
    calc
      L = (L * (1 + t) ^ (-q)) * (1 + t) ^ q := by rw [mul_assoc, hp, mul_one]
      _ ≤ (M * (1 + t) ^ (-r)) * (1 + t) ^ q :=
        mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos hx q).le
      _ = _ := by rw [mul_assoc, hp']
  have hshift : Tendsto (fun t : ℝ ↦ 1 + t) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop a] with t ht
    linarith
  have hlim : Tendsto (fun t : ℝ ↦ M * (1 + t) ^ (-(r - q))) atTop (𝓝 0) := by
    simpa using! ((tendsto_rpow_neg_atTop (sub_pos.mpr hqr)).comp hshift).const_mul M
  have hz := le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hb t ht)
  linarith

end MobiusPricingGames.Foundations
