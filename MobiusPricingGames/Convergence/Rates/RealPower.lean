/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import OptimizationDynamics.Dynamics.TransportDamping.PowerDecay
import MobiusPricingGames.Foundations.Mobius.RateOptimality

/-!
# Power rates with a real exponent
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology

export OptimizationDynamics.TransportDamping
  (powerDecay powerDecay_one powerDecay_of_one_lt powerDecay_zero powerDecay_base_pos
   powerDecay_nonneg powerDecay_hasDerivAt powerDecay_continuousOn rpow_mul_le_rpow_mul
   power_envelope_ineq power_envelope_criterion)

/-! ### Rate obstructions for real exponents -/

/-- **Rate obstructions (i).** A lower bound `L (1+t)^(-q)` with `L > 0` excludes every upper bound
`M (1+t)^(-r)` with `r > q`. -/
theorem rpow_lower_excludes_faster_rpow {f : ℝ → ℝ} {q L : ℝ} (hL : 0 < L)
    (hlower : ∀ t : ℝ, 0 ≤ t → L * (1 + t) ^ (-q) ≤ f t) {r : ℝ} (hqr : q < r) :
    ¬ ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → f t ≤ M * (1 + t) ^ (-r) := by
  rintro ⟨M, hM⟩
  have hpos : ∀ t : ℝ, 0 ≤ t → 0 < f t := fun t ht ↦
    (mul_pos hL (Real.rpow_pos_of_pos (by linarith) _)).trans_le (hlower t ht)
  exact polynomial_lower_excludes_faster_power (β := fun t _ ↦ f t) (s := fun _ ↦ 0)
    (M := M) hL hqr
    (fun t ht ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using hlower t ht⟩)
    (fun t ht _ _ ↦ by
      simpa [abs_of_pos (hpos t ht)] using hM t ht)

end MobiusPricingGames
