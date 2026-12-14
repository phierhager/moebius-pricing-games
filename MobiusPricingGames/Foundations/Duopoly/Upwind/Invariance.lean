/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.Duopoly.Upwind.Scheme

/-!
# The upwind learning rule propagates the slope window (uniform duopoly)
-/

namespace MobiusPricingGames.Foundations

open Set Filter

/-! ### The scalar slope update -/

/-! ### The scaled markup -/

/-- The scaled markup recursion `a_j = a_{j+1} + 1 − v_j`, with `a_j = N(β_j − c_j)`. -/
theorem upwind_markup_succ {N : ℕ} (hN : 0 < N) (β : ℕ → ℝ) (j : ℕ) :
    N * (β j - gridCost N j) = N * (β (j + 1) - gridCost N (j + 1)) + 1 - upwindSlope N β j := by
  have hd := gridCost_succ_sub hN j
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have : (N : ℝ) * (gridCost N (j + 1) - gridCost N j) = 1 := by
    rw [hd]
    field_simp
  simp only [upwindSlope]
  linear_combination this

/-! ### The slope update of one learning step -/

/-- The discrete field of the uniform duopoly times `N h`:
`N h G_i = h(N − i) − h a_i/v_i`. -/
theorem upwindField_uniformDuopoly {N : ℕ} (hN : 0 < N) (β : ℕ → ℝ) (h : ℝ) (i : ℕ) :
    N * (h * upwindField (fun c ↦ 1 - c) (fun _ ↦ 1) N β i) =
      h * (N - i) - h * (N * (β i - gridCost N i)) / upwindSlope N β i := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [upwindField, generalPayoffField, OptimizationDynamics.TransportDamping.drift, gridCost]
  field_simp

/-- **The slope update of the top cell** (`i + 1 = N`, anchored `β_N = 1`):
`v_{N−1}′ = v_{N−1} − h + h a_{N−1}/v_{N−1}`. -/
theorem upwindStep_slope_top_uniformDuopoly {N : ℕ} (hN : 0 < N) {β : ℕ → ℝ}
    (htop : β N = 1) (h : ℝ) {i : ℕ} (hi : i + 1 = N) :
    upwindSlope N (upwindStep (fun c ↦ 1 - c) (fun _ ↦ 1) N h β) i =
      upwindSlope N β i - h + h * (N * (β i - gridCost N i)) / upwindSlope N β i := by
  have hi' : i < N := by omega
  have e0 := upwindField_uniformDuopoly hN β h i
  have hNi : (N : ℝ) - i = 1 := by
    rw [← hi]
    push_cast
    ring
  rw [hNi] at e0
  have htop' : β (i + 1) = 1 := by rw [hi]; exact htop
  have hs : upwindStep (fun c ↦ 1 - c) (fun _ ↦ 1) N h β (i + 1) = 1 := by
    simp [upwindStep, hi]
  have hs0 : upwindStep (fun c ↦ 1 - c) (fun _ ↦ 1) N h β i =
      β i + h * upwindField (fun c ↦ 1 - c) (fun _ ↦ 1) N β i := by
    simp [upwindStep, hi']
  have hv : upwindSlope N β i = N * (β (i + 1) - β i) := rfl
  rw [upwindSlope, hs, hs0]
  linear_combination -e0 - hv - (N : ℝ) * htop'

/-! ### Propagation of the window -/

/-! ### Unconditional last-iterate convergence -/

end MobiusPricingGames.Foundations
