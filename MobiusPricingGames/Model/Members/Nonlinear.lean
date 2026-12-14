/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.Transport.Field
import MobiusPricingGames.Model.Membership.Test

/-!
# A winner-only Möbius game with nonlinear winning profit

This example keeps a deterministic allocation cutoff and zero loser payoff.
The winning profit is quadratic in the own action away from a tie. The
nonlinear term cancels from the aggregate direct derivative, and vanishes at
the marginal type, so the field is exactly the usual uniform-auction field.
It is an example obtained after the intrinsic criterion, not a restriction
used to define the class.
-/

namespace MobiusPricingGames.Foundations

/-- A generally nonlinear winning profit with a freely chosen coefficient. -/
def nonlinearWinningSurplus (k c z s : ℝ) : ℝ :=
  z - c + k * z ^ 2 * (s - c) * (3 * s - c - 2)

def nonlinearWinningSurplusZ (k c z s : ℝ) : ℝ :=
  1 + 2 * k * z * (s - c) * (3 * s - c - 2)

private theorem cancellationPrimitive_hasDerivAt (c s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x - c) ^ 2 * (x - 1))
      ((s - c) * (3 * s - c - 2)) s := by
  convert! (((hasDerivAt_id s).sub_const c).pow 2).mul
    ((hasDerivAt_id s).sub_const 1) using 1
  dsimp
  ring

theorem nonlinearWinningSurplus_hasDerivAt (k c z s : ℝ) :
    HasDerivAt (fun w ↦ nonlinearWinningSurplus k c w s)
      (nonlinearWinningSurplusZ k c z s) z := by
  have h := ((hasDerivAt_id z).sub_const c).add
    ((((hasDerivAt_id z).pow 2).const_mul k).mul_const ((s - c) * (3 * s - c - 2)))
  convert! h using 1
  · funext w
    dsimp [nonlinearWinningSurplus]
    ring
  · dsimp [nonlinearWinningSurplusZ]
    ring

/-- The aggregate direct sensitivity is constant in action even though the
pointwise direct sensitivity is not. -/
theorem winSensitivity_nonlinearWinningSurplus (k c z : ℝ) :
    winSensitivity (nonlinearWinningSurplusZ k c) (fun _ ↦ 1) c z = 1 - c := by
  have hder : ∀ s : ℝ, HasDerivAt
      (fun x : ℝ ↦ x + (2 * k * z) * ((x - c) ^ 2 * (x - 1)))
      (nonlinearWinningSurplusZ k c z s) s := by
    intro s
    convert! (hasDerivAt_id s).add
      ((cancellationPrimitive_hasDerivAt c s).const_mul (2 * k * z)) using 1
    dsimp [nonlinearWinningSurplusZ]
    ring
  have hint : IntervalIntegrable (nonlinearWinningSurplusZ k c z) MeasureTheory.volume c 1 :=
    (show Continuous (nonlinearWinningSurplusZ k c z) by
      unfold nonlinearWinningSurplusZ; fun_prop).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hder s) hint
  simpa [winSensitivity] using h

/-- A concrete nonlinear winning-profit family is Möbius for every action
and positive slope. No pointwise affinity of winning profit is needed. -/
theorem nonlinearWinningSurplus_field (k c z u : ℝ) :
    cutoffField (nonlinearWinningSurplus k c) (nonlinearWinningSurplusZ k c)
      (fun _ ↦ 1) c z u = generalPayoffField (1 - c) 1 c z u := by
  rw [cutoffField, winSensitivity_nonlinearWinningSurplus]
  simp [nonlinearWinningSurplus, generalPayoffField, OptimizationDynamics.TransportDamping.drift]

end MobiusPricingGames.Foundations
