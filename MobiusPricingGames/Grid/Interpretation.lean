/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Equilibrium.Nonlinear
import MobiusPricingGames.Grid.Rounds.AuctionGrid

/-!
# Interpretation of the grid field and the role of the price space

Paper: Theorem 2(d), Algorithm 1, (9), (10).

Two statements that the paper uses to interpret its objects.

* `standard_gridField_payoff`: in a standard game (`Δ_i = A_i − A_{i+1}`) with an inactive
  floor, the grid field of type `i` is the marginal profit at its own price `β_i` of the
  profit `(z − μ_i) 𝒲(z)`, where `𝒲` interpolates the direct effects `A_i`, `A_{i+1}` linearly
  between the prices `β_i < β_{i+1}`.
* `nonlinear_not_bestResponse_unrestricted`: in the nonlinear family with `k > 0`, every type
  `c ∈ (0,1]` gains against the rest point by a sufficiently negative price.  The equilibrium
  property of `nonlinear_isSymmetricBNE_iff` therefore depends on the price space `[μ(c), C]`.
-/

namespace MobiusPricingGames

open Set

/-- **The grid field of a standard game is a marginal profit.**  If `Δ k = A k − A (k+1)`,
`b k < b (k+1)` and the floor is inactive, the grid field at `k` is the derivative at `z = b k`
of `(z − μ k) 𝒲(z)` with `𝒲` the linear interpolation of `A k`, `A (k+1)` at `b k`, `b (k+1)`. -/
theorem standard_gridField_payoff {A Δ μ b : ℕ → ℝ} {ℓ : ℝ} {k : ℕ}
    (hΔ : Δ k = A k - A (k + 1)) (hb : b k < b (k + 1)) (hfl : ℓ * Δ k ≤ b (k + 1) - b k) :
    HasDerivAt (fun z => (z - μ k) * (A k + (A (k + 1) - A k) * (z - b k) / (b (k + 1) - b k)))
      (gridField A Δ μ ℓ b k) (b k) := by
  have h := grid_payoff_linear_hasDerivAt (W₀ := A k) (W₁ := A (k + 1)) (c₀ := μ k) hb
  have hmax : max (b (k + 1) - b k) (ℓ * Δ k) = b (k + 1) - b k := max_eq_left hfl
  unfold gridField
  rw [hmax, hΔ]
  exact h

variable {f : ℝ → ℝ}

/-- **With unrestricted prices the rest point of the nonlinear family is never an
equilibrium** (`k > 0`): every type `c ∈ (0,1]` earns more with some price below `1/2` than
with its own price `(1 + c)/2`. -/
theorem nonlinear_not_bestResponse_unrestricted (hf1 : ∀ s ∈ Icc (0:ℝ) 1, f s = 1) {k : ℝ}
    (hk : 0 < k) {c : ℝ} (hc : c ∈ Ioc (0:ℝ) 1) :
    ∃ z, nonlinearPayoff f k c nonlinearRest (nonlinearRest c) <
      nonlinearPayoff f k c nonlinearRest z := by
  obtain ⟨hc0, hc1⟩ := hc
  have hkc : 0 < k * c ^ 2 := by positivity
  set t : ℝ := 3 / (k * c ^ 2) + 3 with ht
  have ht3 : 3 ≤ t := by
    have : 0 ≤ 3 / (k * c ^ 2) := by positivity
    linarith
  have hkt : k * c ^ 2 * t ≥ 3 := by
    have : k * c ^ 2 * (3 / (k * c ^ 2)) = 3 := by field_simp
    nlinarith
  refine ⟨-t, ?_⟩
  rw [nonlinearPayoff_mimic hf1 k c ⟨hc0.le, hc1⟩,
    nonlinearPayoff_below hf1 k c (by linarith)]
  unfold nonlinearRest
  have hown : (1 - c) * ((1 + c) / 2 - c + k * ((1 + c) / 2) ^ 2 * (c - c) ^ 2) ≤ 1 / 2 := by
    have : (1 - c) * ((1 + c) / 2 - c + k * ((1 + c) / 2) ^ 2 * (c - c) ^ 2)
        = (1 - c) ^ 2 / 2 := by ring
    rw [this]
    nlinarith
  have hdev : 1 / 2 < -t - c + k * (-t) ^ 2 * c ^ 2 := by
    have : k * (-t) ^ 2 * c ^ 2 = (k * c ^ 2 * t) * t := by ring
    rw [this]
    nlinarith
  linarith

end MobiusPricingGames
