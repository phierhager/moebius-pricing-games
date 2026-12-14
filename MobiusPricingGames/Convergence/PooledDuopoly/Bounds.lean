/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Convergence.PooledDuopoly.Solution

/-!
# Elementary bounds for the pooled duopoly

Paper: Example 3.2.

* `poolSlope_ge` — Example 3.2: the slope from complete pooling satisfies
  `f(t) ≥ min (√(t/2)) (1/4)`; with `poolSlope_le_sqrt` the order `√t` is exact.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set

/-- `−log(1 − y) ≤ y + 2y²` for `y ≤ 1/2`. -/
theorem neg_log_one_sub_le {y : ℝ} (hy1 : y ≤ 1 / 2) :
    -Real.log (1 - y) ≤ y + 2 * y ^ 2 := by
  have hpos : 0 < 1 - y := by linarith
  have h1 : -Real.log (1 - y) = Real.log ((1 - y)⁻¹) := by rw [Real.log_inv]
  have h2 : Real.log ((1 - y)⁻¹) ≤ (1 - y)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
  have h3 : (1 - y)⁻¹ - 1 ≤ y + 2 * y ^ 2 := by
    have : (1 - y)⁻¹ ≤ 1 + y + 2 * y ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      nlinarith
    linarith
  linarith

/-- **Example 3.2, lower bound of the slope from complete pooling.** -/
theorem poolSlope_ge {t : ℝ} (ht : 0 ≤ t) : min (Real.sqrt (t / 2)) (1 / 4) ≤ poolSlope t := by
  have hmem := poolSlope_mem ht
  have hF := poolTime_poolSlope ht
  set f := poolSlope t with hfdef
  rcases le_total (1 / 4) f with hf | hf
  · exact (min_le_right _ _).trans hf
  · refine (min_le_left _ _).trans ?_
    -- `t = F(f) ≤ 2 f²`
    have hlog := neg_log_one_sub_le (y := 2 * f) (by linarith)
    have htf : t ≤ 2 * f ^ 2 := by
      rw [← hF, poolTime]
      nlinarith
    have : t / 2 ≤ f ^ 2 := by linarith
    calc Real.sqrt (t / 2) ≤ Real.sqrt (f ^ 2) := Real.sqrt_le_sqrt this
      _ = f := Real.sqrt_sq hmem.1

end MobiusPricingGames
