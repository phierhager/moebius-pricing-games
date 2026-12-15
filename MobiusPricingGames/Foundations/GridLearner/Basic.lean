/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib

/-!
# The grid learner: floor invariance, comparison, rest point, monotone error
-/

namespace MobiusPricingGames.Foundations

/-! ### Definitions -/

/-- The rest point of the learner, by backward recursion: `b*_N = μ_N` and
`(A_k + Δx_k) b*_k = A_k b*_{k+1} + Δx_k μ_k` for `k < N` (`A_k = 1 − x k`); the value `μ N` is
also used for `k > N`. -/
noncomputable def gridEq (N : ℕ) (x μ : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k < N then
    ((1 - x k) * gridEq N x μ (k + 1) + (x (k + 1) - x k) * μ k) /
      ((1 - x k) + (x (k + 1) - x k))
  else μ N
termination_by N - k

variable {N : ℕ} {x μ : ℕ → ℝ} {κ Γ ℓ h : ℝ}

/-! ### Elementary grid facts -/

/-- Backward induction on `0 ≤ k ≤ N`. -/
theorem grid_down_induction {P : ℕ → Prop} (htop : P N) (hstep : ∀ k < N, P (k + 1) → P k) :
    ∀ k ≤ N, P k := fun _ hk =>
  Nat.decreasingInduction (motive := fun k _ => P k) (fun k hk ih => hstep k hk ih) htop hk

/-- Telescoping: increments of `f` below those of `g` on `[j, k)` give `f k − f j ≤ g k − g j`. -/
theorem grid_telescope_le {f g : ℕ → ℝ} {j k : ℕ}
    (hfg : ∀ i, j ≤ i → i < k → f (i + 1) - f i ≤ g (i + 1) - g i) (hjk : j ≤ k) :
    f k - f j ≤ g k - g j := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ n hjn ih =>
    have h1 := hfg n hjn (Nat.lt_succ_self n)
    have h2 := ih (fun i hi hin => hfg i hi (Nat.lt_succ_of_lt hin))
    linarith

/-- The grid values stay below `x N = 1`. -/
theorem grid_x_le_one (hx : ∀ k < N, x k < x (k+1)) (hxN : x N = 1) {k : ℕ} (hk : k ≤ N) :
    x k ≤ 1 := by
  have := grid_telescope_le (f := fun _ => (0 : ℝ)) (g := x) (j := k) (k := N)
    (fun i _ hi => by have := hx i hi; simp only [sub_self]; linarith) hk
  simp only [sub_self, hxN] at this
  linarith

/-- Win probabilities `A_k = 1 − x k` are positive below the top index. -/
theorem grid_A_pos (hx : ∀ k < N, x k < x (k+1)) (hxN : x N = 1) {k : ℕ} (hk : k < N) :
    0 < 1 - x k := by
  have := grid_x_le_one hx hxN (Nat.succ_le_of_lt hk)
  have := hx k hk
  linarith

/-- A lower bound `c` on the discrete slopes integrates: `c (x k − x j) ≤ f k − f j`. -/
theorem grid_chord_le {f : ℕ → ℝ} {c : ℝ}
    (hf : ∀ k < N, c * (x (k+1) - x k) ≤ f (k+1) - f k) {j k : ℕ} (hjk : j ≤ k) (hkN : k ≤ N) :
    c * (x k - x j) ≤ f k - f j := by
  have := grid_telescope_le (f := fun i => c * x i) (g := f) (j := j) (k := k)
    (fun i _ hi => by have := hf i (by omega); simp only [← mul_sub]; exact this) hjk
  simpa [← mul_sub] using this

/-! ### The clamp is inactive above the floor -/

/-! ### Floor invariance -/

/-! ### Iterates -/

/-! ### The monotone step and discrete comparison -/

/-! ### The rest point -/

/-- Unfolding the rest point below the top index. -/
theorem gridEq_of_lt {k : ℕ} (hk : k < N) :
    gridEq N x μ k = ((1 - x k) * gridEq N x μ (k + 1) + (x (k + 1) - x k) * μ k) /
      ((1 - x k) + (x (k + 1) - x k)) := by
  rw [gridEq, ite_eq_left hk]

/-- The rest point at and beyond the top index. -/
theorem gridEq_of_ge {k : ℕ} (hk : N ≤ k) : gridEq N x μ k = μ N := by
  rw [gridEq, ite_eq_right (not_lt.2 hk)]

/-- The rest point is anchored at the top. -/
theorem gridEq_top : gridEq N x μ N = μ N := gridEq_of_ge le_rfl

/-- **The rest-point recursion** `A_k (b*_{k+1} − b*_k) = Δx_k (b*_k − μ_k)`, i.e.
`A_k s*_k = b*_k − μ_k`. -/
theorem gridEq_rec (hx : ∀ k < N, x k < x (k+1)) (hxN : x N = 1) {k : ℕ} (hk : k < N) :
    (1 - x k) * (gridEq N x μ (k + 1) - gridEq N x μ k)
      = (x (k + 1) - x k) * (gridEq N x μ k - μ k) := by
  have hA := grid_A_pos hx hxN hk
  have hΔ := sub_pos.2 (hx k hk)
  have h1 := gridEq_of_lt (x := x) (μ := μ) hk
  rw [eq_div_iff (by linarith)] at h1
  linear_combination -h1

/-! ### The discrete error identity -/

/-! ### Monotone error -/

/-! ### Non-vacuity -/

end MobiusPricingGames.Foundations
