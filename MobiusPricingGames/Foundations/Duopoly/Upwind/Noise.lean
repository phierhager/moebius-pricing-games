/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.Duopoly.Upwind.Invariance

/-!
# The noisy upwind learning rule propagates the slope window (uniform duopoly)
-/

namespace MobiusPricingGames.Foundations

open Set Filter

/-! ### Explicit margins of the scalar slope update -/

/-! ### The slope update of one noisy learning step -/

/-- **The noisy slope update of the top cell** (`i + 1 = N`, general `A`, `B`): if
`β′_j = β_j + h(G_j(β) + ξ_j)` for `j < N` and `β′_N = 1`, the slope of `β′` is that of the
noise-free step minus `hNξ_{N−1}`. -/
theorem upwindSlope_noisyStep_top {A B : ℝ → ℝ} {N : ℕ} {h : ℝ} {β β' ξ : ℕ → ℝ}
    (hstep : ∀ j < N, β' j = β j + h * (upwindField A B N β j + ξ j)) (htop' : β' N = 1)
    {i : ℕ} (hi : i + 1 = N) :
    upwindSlope N β' i = upwindSlope N (upwindStep A B N h β) i - h * N * ξ i := by
  have hi' : i < N := by omega
  have hs : upwindStep A B N h β (i + 1) = 1 := by simp [upwindStep, hi]
  have hs0 : upwindStep A B N h β i = β i + h * upwindField A B N β i := by
    simp [upwindStep, hi']
  have htop'' : β' (i + 1) = 1 := by rw [hi]; exact htop'
  simp only [upwindSlope, hs, hs0, htop'', hstep i hi']
  ring

/-- **The noisy slope update of the top cell, uniform duopoly** (`i + 1 = N`, `β_N = β′_N = 1`):
`v_{N−1}′ = v_{N−1} − h + h a_{N−1}/v_{N−1} − hNξ_{N−1}`. -/
theorem upwindNoisyStep_slope_top_uniformDuopoly {N : ℕ} (hN : 0 < N) {h : ℝ}
    {β β' ξ : ℕ → ℝ} (htop : β N = 1)
    (hstep : ∀ j < N,
      β' j = β j + h * (upwindField (fun c ↦ 1 - c) (fun _ ↦ 1) N β j + ξ j))
    (htop' : β' N = 1) {i : ℕ} (hi : i + 1 = N) :
    upwindSlope N β' i =
      upwindSlope N β i - h + h * (N * (β i - gridCost N i)) / upwindSlope N β i -
        h * N * ξ i := by
  rw [upwindSlope_noisyStep_top hstep htop' hi, upwindStep_slope_top_uniformDuopoly hN htop h hi]

/-! ### Propagation of the window under noise -/

/-! ### Last-iterate convergence to the noise neighbourhood -/

end MobiusPricingGames.Foundations
