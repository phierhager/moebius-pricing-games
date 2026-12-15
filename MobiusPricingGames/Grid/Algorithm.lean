/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import MobiusPricingGames.Foundations.GridLearner.Basic
import OptimizationDynamics.Dynamics.TransportDamping.DiscreteStationary

/-!
# Algorithm 1: projected, floored, noisy gradient play on a grid

Paper: Algorithm 1, (9), (10).
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set

/-! ### Definitions -/

/-- The floored finite-difference payoff gradient of type `k`. -/
noncomputable def gridField (A Δ μ : ℕ → ℝ) (ℓ : ℝ) (b : ℕ → ℝ) (k : ℕ) : ℝ :=
  A k - Δ k * (b k - μ k) / max (b (k + 1) - b k) (ℓ * Δ k)

/-- Projection onto `[lo, hi]`. -/
noncomputable def clip (lo hi x : ℝ) : ℝ := max lo (min hi x)

/-- One step of projected, floored, noisy gradient play on the grid. -/
noncomputable def gridStepP (N : ℕ) (A Δ μ : ℕ → ℝ) (ℓ h : ℝ) (ζ : ℕ → ℝ) (b : ℕ → ℝ)
    (k : ℕ) : ℝ :=
  if k < N then clip (μ k) (μ N) (b k + h * (gridField A Δ μ ℓ b k + ζ k)) else μ N

/-- The iterates of `gridStepP` with the noise sequence `ξ`. -/
noncomputable def gridIterP (N : ℕ) (A Δ μ : ℕ → ℝ) (ℓ h : ℝ) (ξ : ℕ → ℕ → ℝ)
    (b₀ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => b₀
  | m + 1 => gridStepP N A Δ μ ℓ h (ξ m) (gridIterP N A Δ μ ℓ h ξ b₀ m)

/-- The companion's stationary recursion is the slope-clamped transport–damping recursion. -/
noncomputable abbrev gridRestP := OptimizationDynamics.TransportDamping.flooredGridRest

/-! ### The projection -/

section Clip

variable {lo hi x y : ℝ}

theorem lo_le_clip : lo ≤ clip lo hi x := le_max_left _ _

theorem clip_le_hi (h : lo ≤ hi) : clip lo hi x ≤ hi := max_le h (min_le_left _ _)

theorem clip_le_max : clip lo hi x ≤ max lo x := max_le_max le_rfl (min_le_right _ _)

theorem clip_mono (hxy : x ≤ y) : clip lo hi x ≤ clip lo hi y :=
  max_le_max le_rfl (min_le_min le_rfl hxy)

theorem clip_eq_self (h1 : lo ≤ x) (h2 : x ≤ hi) : clip lo hi x = x := by
  rw [clip, min_eq_right h2, max_eq_right h1]

theorem le_clip (hy : y ≤ hi) (hyx : y ≤ x) : y ≤ clip lo hi x :=
  le_max_of_le_right (le_min hy hyx)

end Clip

/-! ### Unfolding lemmas and elementary facts -/

section Basic

variable {N : ℕ} {A Δ μ : ℕ → ℝ} {ℓ h : ℝ}

theorem gridStepP_of_lt {ζ b : ℕ → ℝ} {k : ℕ} (hk : k < N) :
    gridStepP N A Δ μ ℓ h ζ b k
      = clip (μ k) (μ N) (b k + h * (gridField A Δ μ ℓ b k + ζ k)) := by
  rw [gridStepP, ite_eq_left hk]

theorem gridStepP_of_ge {ζ b : ℕ → ℝ} {k : ℕ} (hk : N ≤ k) :
    gridStepP N A Δ μ ℓ h ζ b k = μ N := by
  rw [gridStepP, ite_eq_right (not_lt.2 hk)]

@[simp] theorem gridIterP_zero (ξ : ℕ → ℕ → ℝ) (b₀ : ℕ → ℝ) :
    gridIterP N A Δ μ ℓ h ξ b₀ 0 = b₀ := rfl

theorem gridIterP_succ (ξ : ℕ → ℕ → ℝ) (b₀ : ℕ → ℝ) (m : ℕ) :
    gridIterP N A Δ μ ℓ h ξ b₀ (m + 1)
      = gridStepP N A Δ μ ℓ h (ξ m) (gridIterP N A Δ μ ℓ h ξ b₀ m) := rfl

theorem gridRestP_of_lt {k : ℕ} (hk : k < N) :
    gridRestP N A Δ μ ℓ k
      = max ((A k * gridRestP N A Δ μ ℓ (k + 1) + Δ k * μ k) / (A k + Δ k))
          (min (μ k + ℓ * A k) (μ N)) :=
  OptimizationDynamics.TransportDamping.flooredGridRest_of_lt hk

theorem gridRestP_of_ge {k : ℕ} (hk : N ≤ k) : gridRestP N A Δ μ ℓ k = μ N :=
  OptimizationDynamics.TransportDamping.flooredGridRest_of_ge hk

theorem gridRestP_top : gridRestP N A Δ μ ℓ N = μ N := gridRestP_of_ge le_rfl

/-- The anchors are non-decreasing on `[0, N]`. -/
theorem grid_mu_le (hμ : ∀ k < N, μ k ≤ μ (k + 1)) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ N) :
    μ j ≤ μ k := by
  have := grid_telescope_le (f := fun _ => (0 : ℝ)) (g := μ) (j := j) (k := k)
    (fun i _ hi => by have := hμ i (by omega); simp only [sub_self]; linarith) hjk
  simp only [sub_self] at this
  linarith

/-- The field of a profile sitting on the anchor is the win weight. -/
theorem gridField_of_anchor {b : ℕ → ℝ} {k : ℕ} (hbk : b k = μ k) :
    gridField A Δ μ ℓ b k = A k := by
  unfold gridField
  rw [hbk, sub_self, mul_zero, zero_div, sub_zero]

/-- The field when the floor is inactive. -/
theorem gridField_of_floor_le {b : ℕ → ℝ} {k : ℕ} (hfl : ℓ * Δ k ≤ b (k + 1) - b k) :
    gridField A Δ μ ℓ b k = A k - Δ k * (b k - μ k) / (b (k + 1) - b k) := by
  unfold gridField
  rw [max_eq_left hfl]

end Basic

/-! ### The rest point -/

section RestPoint

variable {N : ℕ} {A Δ μ : ℕ → ℝ} {ℓ h : ℝ}

/-- **The rest point: range.** `μ k ≤ r k ≤ μ N`. -/
theorem gridRestP_mem (hA : ∀ k ≤ N, 0 ≤ A k) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 ≤ ℓ) :
    ∀ k ≤ N, μ k ≤ gridRestP N A Δ μ ℓ k ∧ gridRestP N A Δ μ ℓ k ≤ μ N :=
  fun _ hk => OptimizationDynamics.TransportDamping.flooredGridRest_bounds
    (fun k hk => hA k hk.le) hΔ (fun _ hk => grid_mu_le hμ hk le_rfl) hℓ hk

/-- **The rest point: rest identity.** Below the cap,
`A k · max (r (k+1) − r k) (ℓ Δ k) = Δ k (r k − μ k)` and `ℓ A k ≤ r k − μ k`. -/
theorem gridRestP_identity (hA : ∀ k ≤ N, 0 ≤ A k) (hΔ : ∀ k < N, 0 < Δ k) {k : ℕ}
    (hk : k < N) (hlt : gridRestP N A Δ μ ℓ k < μ N) :
    A k * max (gridRestP N A Δ μ ℓ (k + 1) - gridRestP N A Δ μ ℓ k) (ℓ * Δ k)
        = Δ k * (gridRestP N A Δ μ ℓ k - μ k) ∧
      ℓ * A k ≤ gridRestP N A Δ μ ℓ k - μ k :=
  OptimizationDynamics.TransportDamping.flooredGridRest_equation_of_lt_cap
    (fun k hk => hA k hk.le) hΔ hk hlt

/-- **The rest point: cap.** At the cap, `w k = μ N − μ k ≤ ℓ A k`. -/
theorem gridRestP_top_floor (hA : ∀ k ≤ N, 0 ≤ A k) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 ≤ ℓ) {k : ℕ} (hk : k ≤ N)
    (heq : gridRestP N A Δ μ ℓ k = μ N) : μ N - μ k ≤ ℓ * A k :=
  OptimizationDynamics.TransportDamping.flooredGridRest_cap_gap_le hA hΔ
    (fun _ hk => grid_mu_le hμ hk le_rfl) hℓ hk heq

/-- **The rest point: field at the rest point.** Below the cap the field vanishes; at the cap it is
`≥ 0`. -/
theorem gridField_gridRestP (hA : ∀ k ≤ N, 0 ≤ A k) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ) {k : ℕ} (hk : k < N) :
    (gridRestP N A Δ μ ℓ k < μ N → gridField A Δ μ ℓ (gridRestP N A Δ μ ℓ) k = 0) ∧
    (gridRestP N A Δ μ ℓ k = μ N → 0 ≤ gridField A Δ μ ℓ (gridRestP N A Δ μ ℓ) k) := by
  have hΔk := hΔ k hk
  have hℓΔ : 0 < ℓ * Δ k := mul_pos hℓ hΔk
  constructor
  · intro hlt
    have hid := (gridRestP_identity hA hΔ hk hlt).1
    unfold gridField
    have hD : 0 < max (gridRestP N A Δ μ ℓ (k + 1) - gridRestP N A Δ μ ℓ k) (ℓ * Δ k) :=
      lt_of_lt_of_le hℓΔ (le_max_right _ _)
    rw [← hid, mul_div_cancel_right₀ _ hD.ne', sub_self]
  · intro heq
    have htop := gridRestP_top_floor hA hΔ hμ hℓ.le hk.le heq
    have hk1 := (gridRestP_mem hA hΔ hμ hℓ.le (k + 1) hk).2
    unfold gridField
    rw [max_eq_right (by rw [heq]; linarith), heq]
    rw [mul_comm ℓ (Δ k), ← div_div, mul_div_cancel_left₀ _ hΔk.ne', sub_nonneg,
      div_le_iff₀ hℓ]
    linarith

/-- The floored field is strictly decreasing in the own bid above the anchor. -/
theorem gridField_scalar_strictAnti {a d m s ℓ u₁ u₂ : ℝ} (hd : 0 < d) (hℓ : 0 < ℓ)
    (hmu : m ≤ u₁) (hu : u₁ < u₂) :
    a - d * (u₂ - m) / max (s - u₂) (ℓ * d) < a - d * (u₁ - m) / max (s - u₁) (ℓ * d) := by
  have hℓd : 0 < ℓ * d := mul_pos hℓ hd
  have hM2 : 0 < max (s - u₂) (ℓ * d) := lt_of_lt_of_le hℓd (le_max_right _ _)
  have hM : max (s - u₂) (ℓ * d) ≤ max (s - u₁) (ℓ * d) := max_le_max (by linarith) le_rfl
  have h1 : d * (u₁ - m) / max (s - u₁) (ℓ * d) ≤ d * (u₁ - m) / max (s - u₂) (ℓ * d) :=
    div_le_div_of_nonneg_left (mul_nonneg hd.le (by linarith)) hM2 hM
  have h2 : d * (u₁ - m) / max (s - u₂) (ℓ * d) < d * (u₂ - m) / max (s - u₂) (ℓ * d) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hd) hM2
  linarith

/-- **The rest point: uniqueness.**  For every step `h > 0`, the rest point is the only feasible profile
(`μ ≤ b ≤ μ N` on `[0, N]`) that is a fixed point of the noise-free step on `[0, N)`: the
floored field is strictly decreasing in the own bid, so the projected equation has at most one
solution in `[μ k, μ N]` once `b (k+1)` is fixed (backward induction). -/
theorem gridRestP_unique (hA : ∀ k ≤ N, 0 ≤ A k) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ) (hh : 0 < h) {b : ℕ → ℝ}
    (hb : ∀ k ≤ N, μ k ≤ b k ∧ b k ≤ μ N)
    (hfix : ∀ k < N, gridStepP N A Δ μ ℓ h (fun _ => 0) b k = b k) :
    ∀ k ≤ N, b k = gridRestP N A Δ μ ℓ k := by
  refine grid_down_induction ?_ fun k hk ih => ?_
  · rw [gridRestP_top]
    exact le_antisymm (hb N le_rfl).2 (hb N le_rfl).1
  have hΔk := hΔ k hk
  have hmem := gridRestP_mem hA hΔ hμ hℓ.le k hk.le
  have hbk := hb k hk.le
  have hμkN := grid_mu_le hμ hk.le le_rfl
  have hfr := gridField_gridRestP hA hΔ hμ hℓ hk
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, ∀ x,
      φ x = A k - Δ k * (x - μ k) / max (gridRestP N A Δ μ ℓ (k + 1) - x) (ℓ * Δ k) :=
    ⟨_, fun _ => rfl⟩
  have hφb : gridField A Δ μ ℓ b k = φ (b k) := by
    rw [hφ]
    unfold gridField
    rw [ih]
  have hφr : gridField A Δ μ ℓ (gridRestP N A Δ μ ℓ) k = φ (gridRestP N A Δ μ ℓ k) := by
    rw [hφ]
    rfl
  have hstrict : ∀ x y, μ k ≤ x → x < y → φ y < φ x := fun x y hx hxy => by
    rw [hφ, hφ]
    exact gridField_scalar_strictAnti hΔk hℓ hx hxy
  have hfk := hfix k hk
  rw [gridStepP_of_lt hk, add_zero, hφb] at hfk
  -- the three regimes of a fixed point of the projected step
  have hF1 : μ k < b k → b k < μ N → φ (b k) = 0 := by
    intro h1 h2
    have hx : b k + h * φ (b k) = b k := by
      unfold clip at hfk
      rcases le_total (b k + h * φ (b k)) (μ N) with hc | hc
      · rw [min_eq_right hc] at hfk
        rcases le_total (μ k) (b k + h * φ (b k)) with hc' | hc'
        · rwa [max_eq_right hc'] at hfk
        · rw [max_eq_left hc'] at hfk
          linarith
      · rw [min_eq_left hc, max_eq_right hμkN] at hfk
        linarith
    have h3 : h * φ (b k) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h0 | h0
    · linarith
    · exact h0
  have hF2 : b k = μ k → μ k < μ N → φ (b k) ≤ 0 := by
    intro h1 h2
    by_contra hpos
    have hpos' : 0 < φ (b k) := not_le.mp hpos
    have h3 : μ k < clip (μ k) (μ N) (b k + h * φ (b k)) := by
      unfold clip
      refine lt_max_of_lt_right (lt_min h2 ?_)
      have := mul_pos hh hpos'
      linarith
    linarith
  have hF3 : b k = μ N → μ k < μ N → 0 ≤ φ (b k) := by
    intro h1 h2
    by_contra hneg
    have hneg' : φ (b k) < 0 := not_le.mp hneg
    have h3 : clip (μ k) (μ N) (b k + h * φ (b k)) < μ N := by
      unfold clip
      refine max_lt h2 (min_lt_of_right_lt ?_)
      have := mul_neg_of_pos_of_neg hh hneg'
      linarith
    linarith
  have hr0 : 0 ≤ φ (gridRestP N A Δ μ ℓ k) := by
    rcases hmem.2.lt_or_eq with hlt | heq
    · rw [← hφr, hfr.1 hlt]
    · rw [← hφr]
      exact hfr.2 heq
  rcases lt_trichotomy (b k) (gridRestP N A Δ μ ℓ k) with hlt | heq | hgt
  · exfalso
    have h1 := hstrict _ _ hbk.1 hlt
    have hbC : b k < μ N := lt_of_lt_of_le hlt hmem.2
    rcases hbk.1.lt_or_eq with hbμ | hbμ
    · have := hF1 hbμ hbC
      linarith
    · have := hF2 hbμ.symm (by linarith)
      linarith
  · exact heq
  · exfalso
    have h1 := hstrict _ _ hmem.1 hgt
    have hrC : gridRestP N A Δ μ ℓ k < μ N := lt_of_lt_of_le hgt hbk.2
    have hr0' : φ (gridRestP N A Δ μ ℓ k) = 0 := by
      rw [← hφr]
      exact hfr.1 hrC
    have hbμ : μ k < b k := lt_of_le_of_lt hmem.1 hgt
    rcases hbk.2.lt_or_eq with hbC | hbC
    · have := hF1 hbμ hbC
      linarith
    · have := hF3 hbC (by linarith)
      linarith

end RestPoint

/-! ### Grid sortedness makes the floor inactive at the rest point -/

section Sorted

variable {N : ℕ} {A Δ μ : ℕ → ℝ} {ℓ : ℝ}

/-- One backward step of floor inactivity at the rest point. -/
theorem gridRestP_sorted_step (hA : ∀ k ≤ N, 0 ≤ A k) (hΔ : ∀ k < N, 0 < Δ k)
    (hsort : ∀ k < N, ℓ * Δ k ≤ (μ (k + 1) - μ k) + ℓ * (A (k + 1) - A k)) {k : ℕ}
    (hk : k < N) (ih : ℓ * A (k + 1) ≤ gridRestP N A Δ μ ℓ (k + 1) - μ (k + 1)) :
    gridRestP N A Δ μ ℓ k
        = (A k * gridRestP N A Δ μ ℓ (k + 1) + Δ k * μ k) / (A k + Δ k) ∧
      ℓ * A k ≤ gridRestP N A Δ μ ℓ k - μ k ∧
      ℓ * Δ k ≤ gridRestP N A Δ μ ℓ (k + 1) - gridRestP N A Δ μ ℓ k := by
  have hAk := hA k hk.le
  have hΔk := hΔ k hk
  have hpos : 0 < A k + Δ k := by linarith
  have hsk := hsort k hk
  have hr := gridRestP_of_lt (A := A) (Δ := Δ) (μ := μ) (ℓ := ℓ) hk
  generalize gridRestP N A Δ μ ℓ (k + 1) = s at ih hr ⊢
  generalize gridRestP N A Δ μ ℓ k = r at hr ⊢
  have hkey : ℓ * (A k + Δ k) ≤ s - μ k := by linarith
  have hb1 : ℓ * A k ≤ (A k * s + Δ k * μ k) / (A k + Δ k) - μ k := by
    rw [le_sub_iff_add_le, le_div_iff₀ hpos]
    nlinarith [mul_le_mul_of_nonneg_left hkey hAk]
  have hr' : r = (A k * s + Δ k * μ k) / (A k + Δ k) := by
    rw [hr]
    exact max_eq_left ((min_le_left _ _).trans (by linarith))
  refine ⟨hr', hr' ▸ hb1, ?_⟩
  rw [hr']
  have hid : s - (A k * s + Δ k * μ k) / (A k + Δ k) = Δ k * (s - μ k) / (A k + Δ k) := by
    field_simp
    ring
  rw [hid, le_div_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_left hkey hΔk.le]

/-- **Floor inactivity at the rest point: floor inactive at the rest point.**  Under grid sortedness
`ℓ Δ k ≤ (μ (k+1) − μ k) + ℓ (A (k+1) − A k)`, the rest point has markup `≥ ℓ A k`, follows the
unfloored recursion, has slopes `r (k+1) − r k ≥ ℓ Δ k` and is the zero of the unfloored field:
`A k (r (k+1) − r k) = Δ k (r k − μ k)`. -/
theorem gridRestP_sorted (hA : ∀ k ≤ N, 0 ≤ A k) (hAN : A N = 0) (hΔ : ∀ k < N, 0 < Δ k)
    (hsort : ∀ k < N, ℓ * Δ k ≤ (μ (k + 1) - μ k) + ℓ * (A (k + 1) - A k)) :
    (∀ k ≤ N, ℓ * A k ≤ gridRestP N A Δ μ ℓ k - μ k) ∧
    ∀ k < N, gridRestP N A Δ μ ℓ k
        = (A k * gridRestP N A Δ μ ℓ (k + 1) + Δ k * μ k) / (A k + Δ k) ∧
      ℓ * Δ k ≤ gridRestP N A Δ μ ℓ (k + 1) - gridRestP N A Δ μ ℓ k ∧
      A k * (gridRestP N A Δ μ ℓ (k + 1) - gridRestP N A Δ μ ℓ k)
        = Δ k * (gridRestP N A Δ μ ℓ k - μ k) := by
  have hinv : ∀ k ≤ N, ℓ * A k ≤ gridRestP N A Δ μ ℓ k - μ k := by
    refine grid_down_induction ?_ fun k hk ih => (gridRestP_sorted_step hA hΔ hsort hk ih).2.1
    rw [gridRestP_top, hAN, mul_zero, sub_self]
  refine ⟨hinv, fun k hk => ?_⟩
  obtain ⟨hr, -, hsl⟩ := gridRestP_sorted_step hA hΔ hsort hk (hinv (k + 1) hk)
  refine ⟨hr, hsl, ?_⟩
  have hpos : 0 < A k + Δ k := by linarith [hA k hk.le, hΔ k hk]
  rw [hr]
  field_simp
  ring

end Sorted

/-! ### The step is monotone -/

section Monotone

/-- **Scalar core of the monotone step in the feasible box.**  The map
`u ↦ u − h d (u − m)/max (v − u) (ℓ d)` is non-decreasing on `u ≥ m` as soon as `h ≤ ℓ` and
`h (v − m) ≤ ℓ² d` (two regimes — floor active, slope `1 − h/ℓ`; floor inactive, slope
`≥ 1 − h (v − m)/(ℓ² d)` — glued at the kink `v − u = ℓ d`). -/
theorem grid_mono_u_box {d m v ℓ h u₁ u₂ : ℝ} (hd : 0 < d) (hℓ : 0 < ℓ) (hhℓ : h ≤ ℓ)
    (hcfl : h * (v - m) ≤ ℓ ^ 2 * d) (hmu : m ≤ u₁) (hu : u₁ ≤ u₂) :
    u₁ - h * (d * (u₁ - m) / max (v - u₁) (ℓ * d))
      ≤ u₂ - h * (d * (u₂ - m) / max (v - u₂) (ℓ * d)) := by
  have hℓd : 0 < ℓ * d := mul_pos hℓ hd
  -- the floor is active on `[x, y]`
  have hfl : ∀ x y, x ≤ y → v - x ≤ ℓ * d →
      x - h * (d * (x - m) / max (v - x) (ℓ * d))
        ≤ y - h * (d * (y - m) / max (v - y) (ℓ * d)) := by
    intro x y hxy hx
    have hy : v - y ≤ ℓ * d := by linarith
    rw [max_eq_right hx, max_eq_right hy]
    have e : ∀ z, d * (z - m) / (ℓ * d) = (z - m) / ℓ := fun z => by field_simp
    rw [e, e]
    have h1 : h * ((y - m) / ℓ - (x - m) / ℓ) ≤ y - x := by
      rw [← sub_div, show y - m - (x - m) = y - x by ring, mul_div_assoc', div_le_iff₀ hℓ]
      nlinarith [mul_le_mul_of_nonneg_right hhℓ (sub_nonneg.2 hxy)]
    have h2 : h * ((y - m) / ℓ - (x - m) / ℓ) = h * ((y - m) / ℓ) - h * ((x - m) / ℓ) := by
      ring
    linarith
  -- the floor is inactive on `[x, y]`
  have hunfl : ∀ x y, m ≤ x → x ≤ y → ℓ * d ≤ v - y →
      x - h * (d * (x - m) / max (v - x) (ℓ * d))
        ≤ y - h * (d * (y - m) / max (v - y) (ℓ * d)) := by
    intro x y hmx hxy hy
    have hx : ℓ * d ≤ v - x := by linarith
    rw [max_eq_left hx, max_eq_left hy]
    have hvx : 0 < v - x := lt_of_lt_of_le hℓd hx
    have hvy : 0 < v - y := lt_of_lt_of_le hℓd hy
    have hid : d * (y - m) / (v - y) - d * (x - m) / (v - x)
        = d * (y - x) * (v - m) / ((v - x) * (v - y)) := by
      field_simp
      ring
    have hprod : (ℓ * d) ^ 2 ≤ (v - x) * (v - y) := by
      rw [sq]
      exact mul_le_mul hx hy hℓd.le hvx.le
    have hA : h * d * (v - m) ≤ (v - x) * (v - y) := by
      calc h * d * (v - m) = d * (h * (v - m)) := by ring
        _ ≤ d * (ℓ ^ 2 * d) := mul_le_mul_of_nonneg_left hcfl hd.le
        _ = (ℓ * d) ^ 2 := by ring
        _ ≤ (v - x) * (v - y) := hprod
    have h1 : h * (d * (y - x) * (v - m)) ≤ (y - x) * ((v - x) * (v - y)) := by
      have := mul_le_mul_of_nonneg_left hA (sub_nonneg.2 hxy)
      calc h * (d * (y - x) * (v - m)) = (y - x) * (h * d * (v - m)) := by ring
        _ ≤ (y - x) * ((v - x) * (v - y)) := this
    have h2 : h * (d * (y - m) / (v - y) - d * (x - m) / (v - x)) ≤ y - x := by
      rw [hid, mul_div_assoc', div_le_iff₀ (mul_pos hvx hvy)]
      exact h1
    have h3 : h * (d * (y - m) / (v - y) - d * (x - m) / (v - x))
        = h * (d * (y - m) / (v - y)) - h * (d * (x - m) / (v - x)) := by ring
    linarith
  rcases le_total (v - u₁) (ℓ * d) with h1 | h1
  · exact hfl u₁ u₂ hu h1
  · rcases le_total (ℓ * d) (v - u₂) with h2 | h2
    · exact hunfl u₁ u₂ hmu hu h2
    · -- glue at the kink `u* = v − ℓ d`
      exact (hunfl u₁ (v - ℓ * d) hmu (by linarith) (by linarith)).trans
        (hfl (v - ℓ * d) u₂ (by linarith) (by linarith))

/-- **Scalar core of the monotone step in the feasible box**: `φ(u, v) = u + h (A − d (u − m)/max (v − u) (ℓ d))`
satisfies `φ(u₁, v₁) ≤ φ(u₂, v₂)` for `m ≤ u₁ ≤ u₂`, `v₁ ≤ v₂`, if `h ≤ ℓ` and
`h (v₁ − m) ≤ ℓ² d`. -/
theorem grid_mono_core_box {d A m u₁ u₂ v₁ v₂ ℓ h : ℝ} (hd : 0 < d) (hℓ : 0 < ℓ) (hh : 0 ≤ h)
    (hhℓ : h ≤ ℓ) (hcfl : h * (v₁ - m) ≤ ℓ ^ 2 * d) (hmu : m ≤ u₁) (hu : u₁ ≤ u₂)
    (hv : v₁ ≤ v₂) :
    u₁ + h * (A - d * (u₁ - m) / max (v₁ - u₁) (ℓ * d))
      ≤ u₂ + h * (A - d * (u₂ - m) / max (v₂ - u₂) (ℓ * d)) := by
  have h1 := grid_mono_u_box hd hℓ hhℓ hcfl hmu hu
  have hℓd : 0 < ℓ * d := mul_pos hℓ hd
  have h2 : d * (u₂ - m) / max (v₂ - u₂) (ℓ * d) ≤ d * (u₂ - m) / max (v₁ - u₂) (ℓ * d) :=
    div_le_div_of_nonneg_left (mul_nonneg hd.le (by linarith))
      (lt_of_lt_of_le hℓd (le_max_right _ _)) (max_le_max (by linarith) le_rfl)
  have h3 := mul_le_mul_of_nonneg_left h2 hh
  linarith

variable {N : ℕ} {A Δ μ : ℕ → ℝ} {ℓ h : ℝ}

/-- **The monotone step: monotone step, feasible box.**  Under the CFL condition `h ≤ ℓ`,
`h D ≤ ℓ² Δ k` (`k < N`), for every fixed noise vector `ζ`: if `b ≤ b'` on `[0, N]` and the
smaller profile satisfies `μ k ≤ b k` and `b (k+1) − μ k ≤ D` for `k < N` (e.g. `b` feasible,
`μ ≤ b ≤ μ N`, and `D ≥ μ N − μ 0`), then `gridStepP ζ b ≤ gridStepP ζ b'` everywhere.  The
larger profile `b'` is arbitrary. -/
theorem gridStepP_mono_box (hΔ : ∀ k < N, 0 < Δ k) (hℓ : 0 < ℓ) (hh : 0 ≤ h) (hhℓ : h ≤ ℓ)
    {D : ℝ} (hcfl : ∀ k < N, h * D ≤ ℓ ^ 2 * Δ k) (ζ : ℕ → ℝ) {b b' : ℕ → ℝ}
    (hbb : ∀ k ≤ N, b k ≤ b' k) (hb : ∀ k < N, μ k ≤ b k ∧ b (k + 1) - μ k ≤ D) (k : ℕ) :
    gridStepP N A Δ μ ℓ h ζ b k ≤ gridStepP N A Δ μ ℓ h ζ b' k := by
  rcases lt_or_ge k N with hk | hk
  · rw [gridStepP_of_lt hk, gridStepP_of_lt hk]
    apply clip_mono
    have hcfl' : h * (b (k + 1) - μ k) ≤ ℓ ^ 2 * Δ k :=
      (mul_le_mul_of_nonneg_left (hb k hk).2 hh).trans (hcfl k hk)
    have key := grid_mono_core_box (A := A k + ζ k) (hΔ k hk) hℓ hh hhℓ hcfl' (hb k hk).1
      (hbb k hk.le) (hbb (k + 1) hk)
    unfold gridField
    linarith
  · rw [gridStepP_of_ge hk, gridStepP_of_ge hk]

/-- **The monotone step, for feasible profiles.**  If `b ≤ b'` on `[0, N]`, `b` is feasible
(`μ ≤ b ≤ μ N` on `[0, N]`), `R ≥ μ N − μ 0`, `μ` is non-decreasing and `h ≤ ℓ`,
`h R ≤ ℓ² Δ k`, then `gridStepP ζ b ≤ gridStepP ζ b'`. -/
theorem gridStepP_mono_feasible (hΔ : ∀ k < N, 0 < Δ k) (hμ : ∀ k < N, μ k ≤ μ (k + 1))
    (hℓ : 0 < ℓ) (hh : 0 ≤ h) (hhℓ : h ≤ ℓ) {R : ℝ} (hR : μ N - μ 0 ≤ R)
    (hcfl : ∀ k < N, h * R ≤ ℓ ^ 2 * Δ k) (ζ : ℕ → ℝ) {b b' : ℕ → ℝ}
    (hbb : ∀ k ≤ N, b k ≤ b' k) (hb : ∀ k ≤ N, μ k ≤ b k ∧ b k ≤ μ N) (k : ℕ) :
    gridStepP N A Δ μ ℓ h ζ b k ≤ gridStepP N A Δ μ ℓ h ζ b' k :=
  gridStepP_mono_box hΔ hℓ hh hhℓ hcfl ζ hbb (fun j hj => ⟨(hb j hj.le).1,
    by linarith [(hb (j + 1) hj).2, grid_mu_le hμ (Nat.zero_le j) hj.le]⟩) k

end Monotone

/-! ### The envelope theorem -/

section Envelope

variable {N : ℕ} {A Δ μ : ℕ → ℝ} {ℓ h η : ℝ}

/-- The envelope map `E ↦ E − h g E + h η` is nonnegative when `ℓ g E ≤ E`, `h ≤ ℓ`. -/
theorem grid_envelope_nonneg {g : ℝ → ℝ} {E : ℝ} (hh : 0 ≤ h) (hhℓ : h ≤ ℓ)
    (hη : 0 ≤ η) (hgℓ : ℓ * g E ≤ E) (hE : 0 ≤ E) : 0 ≤ E - h * g E + h * η := by
  have h1 : h * g E ≤ E := by
    rcases le_total (g E) 0 with hg | hg
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_right hhℓ hg]
  have := mul_nonneg hh hη
  linarith

/-- Scalar core of the barrier steps: from the rest identity `a D = d (r − m)`, `r − m ≤ w`
and `g E w ≤ E a`, the damping `d E / D` dominates `g E`. -/
theorem grid_g_le_of_identity {a d D E w r m gE : ℝ} (hd : 0 < d) (hD0 : 0 < D)
    (hid : a * D = d * (r - m)) (hrw : r - m ≤ w) (hw : 0 < w) (hE : 0 ≤ E)
    (hg : gE * w ≤ E * a) : gE ≤ d * E / D := by
  rw [le_div_iff₀ hD0]
  have e1 : gE * w * D ≤ E * a * D := mul_le_mul_of_nonneg_right hg hD0.le
  have e2 : E * (a * D) ≤ E * (d * w) := by
    rw [hid]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrw hd.le) hE
  have e3 : w * (gE * D) ≤ w * (d * E) := by nlinarith
  exact le_of_mul_le_mul_left e3 hw

/-- **Field bound, upper barrier, active case** (case (i)). -/
theorem gridField_le_of_upper {b r : ℕ → ℝ} {k : ℕ} {E w : ℝ} {g : ℝ → ℝ}
    (hΔk : 0 < Δ k) (hℓ : 0 < ℓ)
    (hid : A k * max (r (k + 1) - r k) (ℓ * Δ k) = Δ k * (r k - μ k))
    (hrk : μ k ≤ r k) (hrw : r k - μ k ≤ w) (hw : 0 < w) (hE : 0 ≤ E)
    (hg : g E * w ≤ E * A k) (hbk : b k = r k + E) (hbk1 : b (k + 1) ≤ r (k + 1) + E) :
    gridField A Δ μ ℓ b k ≤ -g E := by
  unfold gridField
  rw [hbk]
  have hℓΔ : 0 < ℓ * Δ k := mul_pos hℓ hΔk
  generalize hD : max (r (k + 1) - r k) (ℓ * Δ k) = D at hid
  have hD0 : 0 < D := by rw [← hD]; exact lt_of_lt_of_le hℓΔ (le_max_right _ _)
  have hD' : max (b (k + 1) - (r k + E)) (ℓ * Δ k) ≤ D := by
    rw [← hD]; exact max_le_max (by linarith) le_rfl
  have hD'0 : 0 < max (b (k + 1) - (r k + E)) (ℓ * Δ k) :=
    lt_of_lt_of_le hℓΔ (le_max_right _ _)
  have hnum : 0 ≤ Δ k * (r k + E - μ k) := mul_nonneg hΔk.le (by linarith)
  have h1 : Δ k * (r k + E - μ k) / D
      ≤ Δ k * (r k + E - μ k) / max (b (k + 1) - (r k + E)) (ℓ * Δ k) :=
    div_le_div_of_nonneg_left hnum hD'0 hD'
  have h2 : Δ k * (r k + E - μ k) / D = A k + Δ k * E / D := by
    rw [show Δ k * (r k + E - μ k) = Δ k * (r k - μ k) + Δ k * E by ring, ← hid]
    field_simp
  have h3 := grid_g_le_of_identity hΔk hD0 hid hrw hw hE hg
  linarith

/-- **Field at the cap** (case (ii)): if `b k = C ≥ b (k+1)`, the floor is active. -/
theorem gridField_eq_of_cap {b : ℕ → ℝ} {k : ℕ} {C : ℝ} (hΔk : 0 < Δ k) (hℓ : 0 < ℓ)
    (hbk : b k = C) (hbk1 : b (k + 1) ≤ C) :
    gridField A Δ μ ℓ b k = A k - (C - μ k) / ℓ := by
  unfold gridField
  have hℓΔ : 0 < ℓ * Δ k := mul_pos hℓ hΔk
  rw [hbk, max_eq_right (by linarith : b (k + 1) - C ≤ ℓ * Δ k)]
  rw [mul_comm ℓ (Δ k), ← div_div, mul_div_cancel_left₀ _ hΔk.ne']

/-- **Field bound, lower barrier, active case below the cap** (case (iii)). -/
theorem gridField_ge_of_lower {b r : ℕ → ℝ} {k : ℕ} {E w : ℝ} {g : ℝ → ℝ}
    (hΔk : 0 < Δ k) (hℓ : 0 < ℓ)
    (hid : A k * max (r (k + 1) - r k) (ℓ * Δ k) = Δ k * (r k - μ k))
    (hrw : r k - μ k ≤ w) (hw : 0 < w) (hE : 0 ≤ E) (hg : g E * w ≤ E * A k)
    (hbk : b k = r k - E) (hbμ : μ k ≤ b k) (hbk1 : r (k + 1) - E ≤ b (k + 1)) :
    g E ≤ gridField A Δ μ ℓ b k := by
  unfold gridField
  rw [hbk] at hbμ ⊢
  have hℓΔ : 0 < ℓ * Δ k := mul_pos hℓ hΔk
  generalize hD : max (r (k + 1) - r k) (ℓ * Δ k) = D at hid
  have hD0 : 0 < D := by rw [← hD]; exact lt_of_lt_of_le hℓΔ (le_max_right _ _)
  have hD' : D ≤ max (b (k + 1) - (r k - E)) (ℓ * Δ k) := by
    rw [← hD]; exact max_le_max (by linarith) le_rfl
  have hnum : 0 ≤ Δ k * (r k - E - μ k) := mul_nonneg hΔk.le (by linarith)
  have h1 : Δ k * (r k - E - μ k) / max (b (k + 1) - (r k - E)) (ℓ * Δ k)
      ≤ Δ k * (r k - E - μ k) / D :=
    div_le_div_of_nonneg_left hnum hD0 hD'
  have h2 : Δ k * (r k - E - μ k) / D = A k - Δ k * E / D := by
    rw [show Δ k * (r k - E - μ k) = Δ k * (r k - μ k) - Δ k * E by ring, ← hid]
    field_simp
  have h3 := grid_g_le_of_identity hΔk hD0 hid hrw hw hE hg
  linarith

/-- **Field bound, lower barrier, active case at the cap** (case (iii), `r k = C`). -/
theorem gridField_ge_of_lower_cap {b : ℕ → ℝ} {k : ℕ} {E C : ℝ} (hΔk : 0 < Δ k) (hℓ : 0 < ℓ)
    (htop : C - μ k ≤ ℓ * A k) (hbk : b k = C - E) (hbμ : μ k ≤ b k) :
    E / ℓ ≤ gridField A Δ μ ℓ b k := by
  unfold gridField
  have hℓΔ : 0 < ℓ * Δ k := mul_pos hℓ hΔk
  have hnum : 0 ≤ Δ k * (b k - μ k) := mul_nonneg hΔk.le (by linarith)
  have h1 : Δ k * (b k - μ k) / max (b (k + 1) - b k) (ℓ * Δ k)
      ≤ Δ k * (b k - μ k) / (ℓ * Δ k) :=
    div_le_div_of_nonneg_left hnum hℓΔ (le_max_right _ _)
  have h2 : Δ k * (b k - μ k) / (ℓ * Δ k) = (b k - μ k) / ℓ := by
    rw [mul_comm ℓ (Δ k), ← div_div, mul_div_cancel_left₀ _ hΔk.ne']
  have h3 : (b k - μ k) / ℓ ≤ A k - E / ℓ := by
    rw [hbk, div_le_iff₀ hℓ, sub_mul, div_mul_cancel₀ _ hℓ.ne']
    linarith
  linarith

/-- **Upper barrier.**  For `E ∈ [0, R]` and noise `ζ k ≤ η`, the step of the barrier
`U = min (μ N) (r + E)` lies below `r k + (E − h g E + h η)` at every `k < N`. -/
theorem gridStepP_upper_barrier (hA : ∀ k ≤ N, 0 ≤ A k) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ) (hh : 0 ≤ h) (hhℓ : h ≤ ℓ) (hη : 0 ≤ η)
    {R : ℝ} (hR : μ N - μ 0 ≤ R) {g : ℝ → ℝ} (hgℓ : ∀ E ∈ Icc 0 R, ℓ * g E ≤ E)
    (hgA : ∀ k < N, ∀ E, 0 ≤ E → E ≤ μ N - μ k → g E * (μ N - μ k) ≤ E * A k)
    (hgmono : MonotoneOn (fun E => E - h * g E) (Icc 0 R)) {E : ℝ} (hE : E ∈ Icc 0 R)
    {ζ : ℕ → ℝ} {k : ℕ} (hk : k < N) (hζ : ζ k ≤ η) :
    gridStepP N A Δ μ ℓ h ζ (fun j => min (μ N) (gridRestP N A Δ μ ℓ j + E)) k
      ≤ gridRestP N A Δ μ ℓ k + (E - h * g E + h * η) := by
  have hmem := gridRestP_mem hA hΔ hμ hℓ.le
  obtain ⟨hrk0, hrkC⟩ := hmem k hk.le
  have hΨ0 : 0 ≤ E - h * g E + h * η := grid_envelope_nonneg hh hhℓ hη (hgℓ E hE) hE.1
  have hμ0k := grid_mu_le hμ (Nat.zero_le k) hk.le
  have hΔk := hΔ k hk
  rw [gridStepP_of_lt hk]
  set U : ℕ → ℝ := fun j => min (μ N) (gridRestP N A Δ μ ℓ j + E) with hU
  set r := gridRestP N A Δ μ ℓ with hr
  rcases hrkC.lt_or_eq with hlt | heq
  · obtain ⟨hid, hfl⟩ := gridRestP_identity hA hΔ hk hlt
    have hw : 0 < μ N - μ k := by linarith
    refine clip_le_max.trans ((max_le_max le_rfl ?_).trans (max_eq_right (by linarith)).le)
    rcases le_total (r k + E) (μ N) with hcase | hcase
    · -- case (i): the barrier is active at `k`
      have hUk : U k = r k + E := min_eq_right hcase
      have hUk1 : U (k + 1) ≤ r (k + 1) + E := min_le_right _ _
      have hf := gridField_le_of_upper hΔk hℓ hid hrk0 (by linarith : r k - μ k ≤ μ N - μ k)
        hw hE.1 (hgA k hk E hE.1 (by linarith)) hUk hUk1
      rw [min_eq_right hcase]
      have := mul_le_mul_of_nonneg_left (add_le_add hf hζ) hh
      linarith
    · -- case (ii): the barrier sits at the cap
      have hUk : U k = μ N := min_eq_left hcase
      have hUk1 : U (k + 1) ≤ μ N := min_le_left _ _
      rw [min_eq_left hcase, gridField_eq_of_cap hΔk hℓ hUk hUk1]
      have hE' : μ N - r k ∈ Icc 0 R := ⟨by linarith, by linarith⟩
      have hmono : (μ N - r k) - h * g (μ N - r k) ≤ E - h * g E :=
        hgmono hE' hE (by linarith)
      have hg' : g (μ N - r k) ≤ (μ N - r k) / ℓ := by
        rw [le_div_iff₀ hℓ]; linarith [hgℓ _ hE']
      have hA' : A k ≤ (r k - μ k) / ℓ := by rw [le_div_iff₀ hℓ]; linarith
      have hsplit : (μ N - μ k) / ℓ = (r k - μ k) / ℓ + (μ N - r k) / ℓ := by
        rw [← add_div]; ring_nf
      have h1 : h * (A k - (μ N - μ k) / ℓ + ζ k) ≤ h * (-((μ N - r k) / ℓ) + η) :=
        mul_le_mul_of_nonneg_left (by linarith) hh
      have h2 : h * (-((μ N - r k) / ℓ)) ≤ h * (-g (μ N - r k)) :=
        mul_le_mul_of_nonneg_left (by linarith) hh
      linarith
  · calc clip (μ k) (μ N) (U k + h * (gridField A Δ μ ℓ U k + ζ k)) ≤ μ N :=
          clip_le_hi (grid_mu_le hμ hk.le le_rfl)
      _ = r k := heq.symm
      _ ≤ r k + (E - h * g E + h * η) := by linarith

/-- **Lower barrier.**  For `E ∈ [0, R]` and noise `ζ k ≥ −η`, the step of the barrier
`L = max μ (r − E)` lies above `r k − (E − h g E + h η)` at every `k < N`. -/
theorem gridStepP_lower_barrier (hA : ∀ k ≤ N, 0 ≤ A k) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ) (hh : 0 ≤ h) (hhℓ : h ≤ ℓ) (hη : 0 ≤ η)
    {R : ℝ} (hR : μ N - μ 0 ≤ R) {g : ℝ → ℝ} (hgℓ : ∀ E ∈ Icc 0 R, ℓ * g E ≤ E)
    (hgA : ∀ k < N, ∀ E, 0 ≤ E → E ≤ μ N - μ k → g E * (μ N - μ k) ≤ E * A k)
    (hgmono : MonotoneOn (fun E => E - h * g E) (Icc 0 R)) {E : ℝ} (hE : E ∈ Icc 0 R)
    {ζ : ℕ → ℝ} {k : ℕ} (hk : k < N) (hζ : -η ≤ ζ k) :
    gridRestP N A Δ μ ℓ k - (E - h * g E + h * η)
      ≤ gridStepP N A Δ μ ℓ h ζ (fun j => max (μ j) (gridRestP N A Δ μ ℓ j - E)) k := by
  have hmem := gridRestP_mem hA hΔ hμ hℓ.le
  obtain ⟨hrk0, hrkC⟩ := hmem k hk.le
  have hΨ0 : 0 ≤ E - h * g E + h * η := grid_envelope_nonneg hh hhℓ hη (hgℓ E hE) hE.1
  have hμ0k := grid_mu_le hμ (Nat.zero_le k) hk.le
  have hμkN := grid_mu_le hμ hk.le le_rfl
  have hR0 : 0 ≤ R := by linarith [grid_mu_le hμ (Nat.zero_le N) le_rfl]
  have hΔk := hΔ k hk
  rw [gridStepP_of_lt hk]
  set L : ℕ → ℝ := fun j => max (μ j) (gridRestP N A Δ μ ℓ j - E) with hL
  set r := gridRestP N A Δ μ ℓ with hr
  refine le_clip (by linarith) ?_
  rcases lt_or_ge (μ k) (r k - E) with hcase | hcase
  · -- case (iii): the barrier is active at `k`
    have hLk : L k = r k - E := max_eq_right hcase.le
    have hLμ : μ k ≤ L k := le_max_left _ _
    have hLk1 : r (k + 1) - E ≤ L (k + 1) := le_max_right _ _
    have hgf : g E ≤ gridField A Δ μ ℓ L k := by
      rcases hrkC.lt_or_eq with hlt | heq
      · obtain ⟨hid, -⟩ := gridRestP_identity hA hΔ hk hlt
        exact gridField_ge_of_lower hΔk hℓ hid (by linarith : r k - μ k ≤ μ N - μ k)
          (by linarith) hE.1 (hgA k hk E hE.1 (by linarith)) hLk hLμ hLk1
      · have htop := gridRestP_top_floor hA hΔ hμ hℓ.le hk.le heq
        have h1 := gridField_ge_of_lower_cap (b := L) hΔk hℓ htop (by rw [hLk, heq]) hLμ
        have h2 : g E ≤ E / ℓ := by rw [le_div_iff₀ hℓ]; linarith [hgℓ E hE]
        linarith
    rw [max_eq_right hcase.le]
    have := mul_le_mul_of_nonneg_left (add_le_add hgf hζ) hh
    linarith
  · -- case (iv): the barrier sits on the anchor
    have hLk : L k = μ k := max_eq_left hcase
    rw [max_eq_left hcase, gridField_of_anchor hLk]
    have hE'' : r k - μ k ∈ Icc 0 R := ⟨by linarith, by linarith⟩
    have hmono : (r k - μ k) - h * g (r k - μ k) ≤ E - h * g E :=
      hgmono hE'' hE (by linarith)
    have hgA' : g (r k - μ k) ≤ A k := by
      rcases (sub_nonneg.2 hμkN).lt_or_eq with hw | hw
      · have h1 := hgA k hk (r k - μ k) (by linarith) (by linarith)
        have h2 : (r k - μ k) * A k ≤ (μ N - μ k) * A k :=
          mul_le_mul_of_nonneg_right (by linarith) (hA k hk.le)
        exact le_of_mul_le_mul_right (by linarith : g (r k - μ k) * (μ N - μ k)
          ≤ A k * (μ N - μ k)) hw
      · have h0 : r k - μ k = 0 := by linarith
        rw [h0]
        have h1 := hgℓ 0 ⟨le_rfl, hR0⟩
        have h2 : g 0 ≤ 0 := by nlinarith
        linarith [hA k hk.le]
    have := mul_le_mul_of_nonneg_left (add_le_add hgA' hζ) hh
    linarith

/-- The iterates stay in the feasible box `μ k ≤ b k ≤ μ N`. -/
theorem gridIterP_mem (hμ : ∀ k < N, μ k ≤ μ (k + 1)) {ξ : ℕ → ℕ → ℝ} {b₀ : ℕ → ℝ}
    (hb₀ : ∀ k ≤ N, μ k ≤ b₀ k ∧ b₀ k ≤ μ N) (m : ℕ) :
    ∀ k ≤ N, μ k ≤ gridIterP N A Δ μ ℓ h ξ b₀ m k ∧ gridIterP N A Δ μ ℓ h ξ b₀ m k ≤ μ N := by
  cases m with
  | zero => exact hb₀
  | succ m =>
    intro k hk
    rw [gridIterP_succ]
    rcases lt_or_ge k N with hkN | hkN
    · rw [gridStepP_of_lt hkN]
      exact ⟨lo_le_clip, clip_le_hi (grid_mu_le hμ hkN.le le_rfl)⟩
    · obtain rfl : k = N := le_antisymm hk hkN
      rw [gridStepP_of_ge le_rfl]
      exact ⟨le_rfl, le_rfl⟩

/-- **The envelope theorem: envelope theorem.**  Let `A ≥ 0`, `Δ > 0`, `μ` non-decreasing,
`R ≥ μ N − μ 0`, floor `ℓ > 0`, step `h ≥ 0` with the CFL condition `h ≤ ℓ`,
`h R ≤ ℓ² Δ k` (`k < N`), and noise `|ξ m k| ≤ η` (`η ≥ 0`).  Let `g` satisfy on `[0, R]`:
`ℓ g E ≤ E`, `g E · w k ≤ E · A k` for `0 ≤ E ≤ w k = μ N − μ k`, and `E ↦ E − h g E` is
monotone.  Let the envelope `e` satisfy `e 0 ≥ R` and
`min R (E − h g E + h η) ≤ e (m+1)` for every `E ∈ [0, R]` with `E ≤ e m`.  Then for every
feasible start `μ ≤ b₀ ≤ μ N` and every round `m`, `|b^m_k − r_k| ≤ e m` on `[0, N]`. -/
theorem gridIterP_envelope (hA : ∀ k ≤ N, 0 ≤ A k) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ) (hh : 0 ≤ h) {R : ℝ} (hR : μ N - μ 0 ≤ R)
    (hhℓ : h ≤ ℓ) (hcfl : ∀ k < N, h * R ≤ ℓ ^ 2 * Δ k)
    {ξ : ℕ → ℕ → ℝ} (hξ : ∀ m, ∀ k < N, |ξ m k| ≤ η) (hη : 0 ≤ η)
    {g : ℝ → ℝ} (hgℓ : ∀ E ∈ Icc 0 R, ℓ * g E ≤ E)
    (hgA : ∀ k < N, ∀ E, 0 ≤ E → E ≤ μ N - μ k → g E * (μ N - μ k) ≤ E * A k)
    (hgmono : MonotoneOn (fun E => E - h * g E) (Icc 0 R))
    {e : ℕ → ℝ} (he0 : R ≤ e 0)
    (hrec : ∀ m, ∀ E ∈ Icc 0 R, E ≤ e m → min R (E - h * g E + h * η) ≤ e (m + 1))
    {b₀ : ℕ → ℝ} (hb₀ : ∀ k ≤ N, μ k ≤ b₀ k ∧ b₀ k ≤ μ N) :
    ∀ m, ∀ k ≤ N, |gridIterP N A Δ μ ℓ h ξ b₀ m k - gridRestP N A Δ μ ℓ k| ≤ e m := by
  have hμ0N : μ 0 ≤ μ N := grid_mu_le hμ (Nat.zero_le N) le_rfl
  have hR0 : 0 ≤ R := by linarith
  have hmem := gridRestP_mem hA hΔ hμ hℓ.le
  have hfeas := gridIterP_mem (A := A) (Δ := Δ) (ℓ := ℓ) (h := h) (ξ := ξ) hμ hb₀
  have hwR : ∀ k ≤ N, μ N - μ k ≤ R := fun k hk => by
    linarith [grid_mu_le hμ (Nat.zero_le k) hk]
  intro m
  induction m with
  | zero =>
    intro k hk
    have h1 := hb₀ k hk
    have h2 := hmem k hk
    have h3 := hwR k hk
    rw [gridIterP_zero, abs_le]
    constructor <;> linarith
  | succ m ih =>
    intro k hk
    have hem : 0 ≤ e m := (abs_nonneg _).trans (ih 0 (Nat.zero_le _))
    have hE : min (e m) R ∈ Icc (0 : ℝ) R := ⟨le_min hem hR0, min_le_right _ _⟩
    have hrec' := hrec m (min (e m) R) hE (min_le_left _ _)
    have hΨ := grid_envelope_nonneg hh hhℓ hη (hgℓ _ hE) hE.1
    have he1 : 0 ≤ e (m + 1) := le_trans (le_min hR0 hΨ) hrec'
    -- the iterate is sandwiched between the two barriers
    have hbU : ∀ j ≤ N, gridIterP N A Δ μ ℓ h ξ b₀ m j
        ≤ min (μ N) (gridRestP N A Δ μ ℓ j + min (e m) R) := by
      intro j hj
      refine le_min (hfeas m j hj).2 ?_
      rcases le_total (e m) R with hle | hle
      · rw [min_eq_left hle]
        linarith [(abs_le.1 (ih j hj)).2]
      · rw [min_eq_right hle]
        linarith [(hfeas m j hj).2, (hmem j hj).1, hwR j hj]
    have hLb : ∀ j ≤ N, max (μ j) (gridRestP N A Δ μ ℓ j - min (e m) R)
        ≤ gridIterP N A Δ μ ℓ h ξ b₀ m j := by
      intro j hj
      refine max_le (hfeas m j hj).1 ?_
      rcases le_total (e m) R with hle | hle
      · rw [min_eq_left hle]
        linarith [(abs_le.1 (ih j hj)).1]
      · rw [min_eq_right hle]
        linarith [(hfeas m j hj).1, (hmem j hj).2, hwR j hj]
    rw [gridIterP_succ]
    rcases lt_or_ge k N with hkN | hkN
    · have hstepU := gridStepP_mono_feasible (A := A) hΔ hμ hℓ hh hhℓ hR hcfl (ξ m) hbU
        (hfeas m) k
      have hstepL := gridStepP_mono_feasible (A := A) hΔ hμ hℓ hh hhℓ hR hcfl (ξ m) hLb
        (fun j hj => ⟨le_max_left _ _, max_le (grid_mu_le hμ hj le_rfl)
          (by linarith [(hmem j hj).2, hE.1])⟩) k
      have hup := gridStepP_upper_barrier hA hΔ hμ hℓ hh hhℓ hη hR hgℓ hgA hgmono hE hkN
        (abs_le.1 (hξ m k hkN)).2
      have hlo := gridStepP_lower_barrier hA hΔ hμ hℓ hh hhℓ hη hR hgℓ hgA hgmono hE hkN
        (abs_le.1 (hξ m k hkN)).1
      have hnew := hfeas (m + 1) k hk
      rw [gridIterP_succ] at hnew
      have hrk := hmem k hk
      have hwk := hwR k hk
      rw [abs_le]
      rcases le_total (min (e m) R - h * g (min (e m) R) + h * η) R with hc | hc
      · have he : min (e m) R - h * g (min (e m) R) + h * η ≤ e (m + 1) := by
          rwa [min_eq_right hc] at hrec'
        constructor <;> linarith
      · have he : R ≤ e (m + 1) := by rwa [min_eq_left hc] at hrec'
        constructor <;> linarith
    · obtain rfl : k = N := le_antisymm hk hkN
      rw [gridStepP_of_ge le_rfl, gridRestP_top, sub_self, abs_zero]
      exact he1

end Envelope

/-! ### Explicit rates -/

section RpowFacts

/-- `E^p = E^(p−1) E` for `E ≥ 0`, `p ≥ 1`. -/
theorem grid_rpow_eq_rpow_sub_one_mul {E p : ℝ} (hE : 0 ≤ E) (hp : 1 ≤ p) :
    E ^ p = E ^ (p - 1) * E := by
  rcases hE.eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow (by linarith), mul_zero]
  · rw [Real.rpow_sub_one hpos.ne', div_mul_cancel₀ _ hpos.ne']

/-- Tangent bound for the convex power: `y^p − x^p ≤ p y^(p−1) (y − x)` (`0 ≤ x ≤ y`,
`p ≥ 1`), from Bernoulli's inequality. -/
theorem grid_rpow_sub_rpow_le_tangent {x y p : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hp : 1 ≤ p) :
    y ^ p - x ^ p ≤ p * y ^ (p - 1) * (y - x) := by
  rcases hxy.eq_or_lt with heq | hlt
  · rw [heq, sub_self, sub_self, mul_zero]
  have hy : 0 < y := lt_of_le_of_lt hx hlt
  have hs : -1 ≤ x / y - 1 := by have := div_nonneg hx hy.le; linarith
  have hb := one_add_mul_self_le_rpow_one_add hs hp
  rw [show 1 + (x / y - 1) = x / y by ring, Real.div_rpow hx hy.le] at hb
  have hyp : 0 < y ^ p := Real.rpow_pos_of_pos hy p
  rw [le_div_iff₀ hyp] at hb
  have hid : p * y ^ (p - 1) * (y - x) = -(p * (x / y - 1)) * y ^ p := by
    rw [Real.rpow_sub_one hy.ne']
    field_simp
    ring
  rw [hid]
  linear_combination hb

/-- `E ↦ E − K E^p` is monotone on `[0, R]` when `K p R^(p−1) ≤ 1`. -/
theorem grid_sub_mul_rpow_monotoneOn {K p R : ℝ} (hK : 0 ≤ K) (hp : 1 ≤ p)
    (hKR : K * p * R ^ (p - 1) ≤ 1) : MonotoneOn (fun E => E - K * E ^ p) (Icc 0 R) := by
  intro x hx y hy hxy
  simp only
  have h1 := grid_rpow_sub_rpow_le_tangent hx.1 hxy hp
  have h2 : y ^ (p - 1) ≤ R ^ (p - 1) :=
    Real.rpow_le_rpow (hx.1.trans hxy) hy.2 (by linarith)
  have hp0 : 0 ≤ p := by linarith
  have h3 : p * y ^ (p - 1) * (y - x) ≤ p * R ^ (p - 1) * (y - x) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hp0) (by linarith)
  have h4 : K * (y ^ p - x ^ p) ≤ K * (p * R ^ (p - 1) * (y - x)) :=
    mul_le_mul_of_nonneg_left (h1.trans h3) hK
  have h5 : K * p * R ^ (p - 1) * (y - x) ≤ 1 * (y - x) :=
    mul_le_mul_of_nonneg_right hKR (by linarith)
  have h6 : K * (p * R ^ (p - 1) * (y - x)) = K * p * R ^ (p - 1) * (y - x) := by ring
  linarith

/-- Bernoulli's inequality for a negative exponent: `1 − q s ≤ (1 + s)^(−q)` (`s, q ≥ 0`). -/
theorem grid_one_sub_mul_le_rpow_neg {s q : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ q) :
    1 - q * s ≤ (1 + s) ^ (-q) := by
  have h1s : 0 < 1 + s := by linarith
  rcases le_total q 1 with hq1 | hq1
  · have hb := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ s) hq hq1
    have hpos : 0 < (1 + s) ^ q := Real.rpow_pos_of_pos h1s q
    rw [Real.rpow_neg h1s.le]
    rcases le_or_gt (1 - q * s) 0 with hneg | hpos'
    · exact hneg.trans (inv_nonneg.2 hpos.le)
    · rw [← one_div, le_div_iff₀ hpos]
      calc (1 - q * s) * (1 + s) ^ q ≤ (1 - q * s) * (1 + q * s) :=
            mul_le_mul_of_nonneg_left hb hpos'.le
        _ ≤ 1 := by nlinarith [sq_nonneg (q * s)]
  · have hy : -1 ≤ (1 + s)⁻¹ - 1 := by have := inv_nonneg.2 h1s.le; linarith
    have hb := one_add_mul_self_le_rpow_one_add hy hq1
    rw [show 1 + ((1 + s)⁻¹ - 1) = (1 + s)⁻¹ by ring, Real.inv_rpow h1s.le,
      ← Real.rpow_neg h1s.le] at hb
    have h2 : -s ≤ (1 + s)⁻¹ - 1 := by
      rw [show (1 + s)⁻¹ - 1 = -s / (1 + s) by field_simp; ring, le_div_iff₀ h1s]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hq]

/-- The decay profile `Φ(t) = R (1 + (p−1)(a/2) R^(p−1) t)^(−1/(p−1))` lies in `[0, R]`. -/
theorem grid_rpow_profile_mem {R a p t : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a) (hp : 1 < p) (ht : 0 ≤ t) :
    0 ≤ R * (1 + (p - 1) * (a / 2) * R ^ (p - 1) * t) ^ (-1 / (p - 1)) ∧
      R * (1 + (p - 1) * (a / 2) * R ^ (p - 1) * t) ^ (-1 / (p - 1)) ≤ R := by
  have hc : 0 ≤ (p - 1) * (a / 2) * R ^ (p - 1) * t :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (Real.rpow_nonneg hR _)) ht
  have hX : 1 ≤ 1 + (p - 1) * (a / 2) * R ^ (p - 1) * t := by linarith
  have hexp : -1 / (p - 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)
  have h1 := Real.rpow_le_one_of_one_le_of_nonpos hX hexp
  have h0 := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 1 + (p - 1) * (a / 2) * R ^ (p - 1) * t)
    (-1 / (p - 1))
  exact ⟨mul_nonneg hR h0, by nlinarith [mul_le_mul_of_nonneg_left h1 hR]⟩

/-- **Convexity of the decay profile**: `Φ(t) − h (a/2) Φ(t)^p ≤ Φ(t + h)` (`Φ` solves
`Φ′ = −(a/2) Φ^p` and is convex). -/
theorem grid_rpow_profile_step {R a p t h : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a) (hp : 1 < p) (ht : 0 ≤ t)
    (hh : 0 ≤ h) :
    R * (1 + (p - 1) * (a / 2) * R ^ (p - 1) * t) ^ (-1 / (p - 1))
      - h * (a / 2) * (R * (1 + (p - 1) * (a / 2) * R ^ (p - 1) * t) ^ (-1 / (p - 1))) ^ p
      ≤ R * (1 + (p - 1) * (a / 2) * R ^ (p - 1) * (t + h)) ^ (-1 / (p - 1)) := by
  have hp0 : p ≠ 0 := by linarith
  rcases hR.eq_or_lt with hR0 | hRpos
  · rw [← hR0, zero_mul, zero_mul, Real.zero_rpow hp0, mul_zero, sub_zero]
  have hc0 : 0 ≤ (p - 1) * (a / 2) * R ^ (p - 1) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg hR _)
  have hp1 : p - 1 ≠ 0 := (by linarith : (0 : ℝ) < p - 1).ne'
  have hqc : 1 / (p - 1) * ((p - 1) * (a / 2) * R ^ (p - 1)) = a / 2 * R ^ (p - 1) := by
    field_simp
  have hexp : -1 / (p - 1) = -(1 / (p - 1)) := by ring
  have hq0 : 0 < 1 / (p - 1) := by apply div_pos one_pos; linarith
  have hqp : -(1 / (p - 1)) * p = -(1 / (p - 1)) - 1 := by field_simp; ring
  rw [hexp]
  generalize hc : (p - 1) * (a / 2) * R ^ (p - 1) = c at hc0 hqc
  generalize hq : 1 / (p - 1) = q at hq0 hqc hqp
  have hX1 : 1 ≤ 1 + c * t := by have := mul_nonneg hc0 ht; linarith
  have hXpos : 0 < 1 + c * t := by linarith
  generalize hX : 1 + c * t = X at hX1 hXpos
  have hY : 1 + c * (t + h) = X * (1 + c * h / X) := by
    rw [← hX]; field_simp; ring
  have hs : 0 ≤ c * h / X := div_nonneg (mul_nonneg hc0 hh) hXpos.le
  rw [hY, Real.mul_rpow hXpos.le (by linarith)]
  have hB := grid_one_sub_mul_le_rpow_neg hs hq0.le
  have hXq : 0 ≤ X ^ (-q) := Real.rpow_nonneg hXpos.le _
  have hpow : (R * X ^ (-q)) ^ p = R ^ (p - 1) * R * (X ^ (-q) / X) := by
    rw [Real.mul_rpow hR hXq, ← Real.rpow_mul hXpos.le, hqp, Real.rpow_sub_one hXpos.ne',
      Real.rpow_sub_one hRpos.ne']
    field_simp
  rw [hpow]
  have hZ : 0 ≤ R * X ^ (-q) := mul_nonneg hR hXq
  have h1 : R * X ^ (-q) * (1 - q * (c * h / X)) ≤ R * X ^ (-q) * (1 + c * h / X) ^ (-q) :=
    mul_le_mul_of_nonneg_left hB hZ
  have h2 : R * X ^ (-q) * (1 - q * (c * h / X))
      = R * X ^ (-q) - h * (a / 2) * (R ^ (p - 1) * R * (X ^ (-q) / X)) := by
    rw [show q * (c * h / X) = q * c * h / X by ring, hqc]
    field_simp
  calc R * X ^ (-q) - h * (a / 2) * (R ^ (p - 1) * R * (X ^ (-q) / X))
      = R * X ^ (-q) * (1 - q * (c * h / X)) := h2.symm
    _ ≤ R * X ^ (-q) * (1 + c * h / X) ^ (-q) := h1
    _ = R * (X ^ (-q) * (1 + c * h / X) ^ (-q)) := by ring

/-- **The envelope recursion for `g(E) = a E^p`, `p > 1`.**  With
`ρ = (2η/a)^(1/p)` and the decay profile `Φ`, every `E ∈ [0, R]` with
`E ≤ max ρ (Φ t)` satisfies `min R (E − h a E^p + h η) ≤ max ρ (Φ (t + h))`. -/
theorem grid_rpow_envelope_rec {R a p h η E t : ℝ} (hR : 0 ≤ R) (ha : 0 < a) (hp : 1 < p)
    (hh : 0 ≤ h) (hη : 0 ≤ η) (ht : 0 ≤ t) (hha : h * a * p * R ^ (p - 1) ≤ 1)
    (hE : E ∈ Icc 0 R)
    (hEe : E ≤ max ((2 * η / a) ^ (1 / p))
      (R * (1 + (p - 1) * (a / 2) * R ^ (p - 1) * t) ^ (-1 / (p - 1)))) :
    min R (E - h * (a * E ^ p) + h * η)
      ≤ max ((2 * η / a) ^ (1 / p))
          (R * (1 + (p - 1) * (a / 2) * R ^ (p - 1) * (t + h)) ^ (-1 / (p - 1))) := by
  have hp0 : 0 < p := by linarith
  have hρ0 : 0 ≤ (2 * η / a) ^ (1 / p) := Real.rpow_nonneg (by positivity) _
  have hρp : ((2 * η / a) ^ (1 / p)) ^ p = 2 * η / a := by
    rw [one_div, Real.rpow_inv_rpow (by positivity) hp0.ne']
  have hΦ := grid_rpow_profile_mem hR ha.le hp ht
  have hstep := grid_rpow_profile_step hR ha.le hp ht hh
  have hha0 : 0 ≤ h * a := mul_nonneg hh ha.le
  have hmono1 := grid_sub_mul_rpow_monotoneOn (K := h * a) (R := R) hha0 hp.le hha
  have hmono2 := grid_sub_mul_rpow_monotoneOn (K := h * a / 2) (R := R) (by positivity) hp.le
    (by nlinarith [mul_nonneg (mul_nonneg hha0 hp0.le) (Real.rpow_nonneg hR (p - 1))])
  generalize (2 * η / a) ^ (1 / p) = ρ at hρ0 hρp hEe ⊢
  generalize R * (1 + (p - 1) * (a / 2) * R ^ (p - 1) * t) ^ (-1 / (p - 1)) = Φt
    at hΦ hstep hEe
  generalize R * (1 + (p - 1) * (a / 2) * R ^ (p - 1) * (t + h)) ^ (-1 / (p - 1)) = Φt'
    at hstep ⊢
  have hEp0 : 0 ≤ E ^ p := Real.rpow_nonneg hE.1 p
  rcases le_total ρ E with hρE | hEρ
  · have hEp : ρ ^ p ≤ E ^ p := Real.rpow_le_rpow hρ0 hρE hp0.le
    rw [hρp, div_le_iff₀ ha] at hEp
    have h2 : E - h * (a * E ^ p) + h * η ≤ E - h * a / 2 * E ^ p := by
      nlinarith [mul_le_mul_of_nonneg_left hEp hh]
    rcases le_or_gt E Φt with hEΦ | hΦE
    · have h3 : E - h * a / 2 * E ^ p ≤ Φt - h * a / 2 * Φt ^ p :=
        hmono2 hE ⟨hΦ.1, hΦ.2⟩ hEΦ
      have h4 : Φt - h * a / 2 * Φt ^ p ≤ Φt' := by
        have : h * (a / 2) * Φt ^ p = h * a / 2 * Φt ^ p := by ring
        linarith
      exact (min_le_right _ _).trans (by linarith [le_max_right ρ Φt'])
    · have hEρ' : E ≤ ρ := by
        by_contra hc
        have := max_lt (not_le.mp hc) hΦE
        linarith
      have h5 : E - h * a / 2 * E ^ p ≤ E := by
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ h * a / 2) hEp0]
      exact (min_le_right _ _).trans (by linarith [le_max_left ρ Φt'])
  · rcases le_total ρ R with hρR | hRρ
    · have h3 : E - h * a * E ^ p ≤ ρ - h * a * ρ ^ p := hmono1 hE ⟨hρ0, hρR⟩ hEρ
      rw [hρp] at h3
      have h4 : h * a * (2 * η / a) = 2 * (h * η) := by field_simp
      have h5 : h * (a * E ^ p) = h * a * E ^ p := by ring
      exact (min_le_right _ _).trans (by nlinarith [le_max_left ρ Φt', mul_nonneg hh hη])
    · exact (min_le_left _ _).trans (hRρ.trans (le_max_left _ _))

end RpowFacts

section Rates

variable {N : ℕ} {A Δ μ : ℕ → ℝ} {ℓ h η : ℝ}

/-- **Explicit rates, `p = 1`.**  If `A k ≥ a (μ N − μ k)` with `a > 0`, `ℓ a ≤ 1`, `h a ≤ 1` and the CFL
condition of the envelope theorem holds, then `|b^m_k − r_k| ≤ (1 − h a)^m R + η/a`. -/
theorem gridIterP_rate_linear (hA : ∀ k ≤ N, 0 ≤ A k) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ) (hh : 0 ≤ h) {R : ℝ} (hR : μ N - μ 0 ≤ R)
    (hhℓ : h ≤ ℓ) (hcfl : ∀ k < N, h * R ≤ ℓ ^ 2 * Δ k)
    {ξ : ℕ → ℕ → ℝ} (hξ : ∀ m, ∀ k < N, |ξ m k| ≤ η) (hη : 0 ≤ η)
    {a : ℝ} (ha : 0 < a) (hAa : ∀ k < N, a * (μ N - μ k) ≤ A k) (hℓa : ℓ * a ≤ 1)
    (hha : h * a ≤ 1) {b₀ : ℕ → ℝ} (hb₀ : ∀ k ≤ N, μ k ≤ b₀ k ∧ b₀ k ≤ μ N) :
    ∀ m, ∀ k ≤ N, |gridIterP N A Δ μ ℓ h ξ b₀ m k - gridRestP N A Δ μ ℓ k|
      ≤ (1 - h * a) ^ m * R + η / a := by
  have h1 : 0 ≤ 1 - h * a := by linarith
  refine gridIterP_envelope (g := fun E => a * E) (e := fun m => (1 - h * a) ^ m * R + η / a)
    hA hΔ hμ hℓ hh hR hhℓ hcfl hξ hη ?_ ?_ ?_ ?_ ?_ hb₀
  · intro E hE
    have := mul_le_mul_of_nonneg_right hℓa hE.1
    linarith
  · intro k hk E hE0 _
    have := mul_le_mul_of_nonneg_left (hAa k hk) hE0
    linarith
  · intro x _ y _ hxy
    simp only
    nlinarith [mul_le_mul_of_nonneg_left hxy h1]
  · have : 0 ≤ η / a := div_nonneg hη ha.le
    simp only [pow_zero, one_mul]
    linarith
  · intro m E _ hEe
    refine (min_le_right _ _).trans ?_
    have h2 : (1 - h * a) * E ≤ (1 - h * a) * ((1 - h * a) ^ m * R + η / a) :=
      mul_le_mul_of_nonneg_left hEe h1
    have h3 : (1 - h * a) * (η / a) + h * η = η / a := by field_simp; ring
    simp only [pow_succ]
    nlinarith

/-- **Explicit rates, `p > 1`.**  If `A k ≥ a (μ N − μ k)^p` with `a > 0`, real `p > 1`,
`ℓ a R^(p−1) ≤ 1`, `h a p R^(p−1) ≤ 1` and the CFL condition of the envelope theorem holds, then
`|b^m_k − r_k| ≤ max ((2η/a)^(1/p)) (R (1 + (p−1)(a/2) R^(p−1) m h)^(−1/(p−1)))`. -/
theorem gridIterP_rate_rpow (hA : ∀ k ≤ N, 0 ≤ A k) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ) (hh : 0 ≤ h) {R : ℝ} (hR : μ N - μ 0 ≤ R)
    (hhℓ : h ≤ ℓ) (hcfl : ∀ k < N, h * R ≤ ℓ ^ 2 * Δ k)
    {ξ : ℕ → ℕ → ℝ} (hξ : ∀ m, ∀ k < N, |ξ m k| ≤ η) (hη : 0 ≤ η)
    {a p : ℝ} (ha : 0 < a) (hp : 1 < p) (hAa : ∀ k < N, a * (μ N - μ k) ^ p ≤ A k)
    (hℓa : ℓ * a * R ^ (p - 1) ≤ 1) (hha : h * a * p * R ^ (p - 1) ≤ 1)
    {b₀ : ℕ → ℝ} (hb₀ : ∀ k ≤ N, μ k ≤ b₀ k ∧ b₀ k ≤ μ N) :
    ∀ m : ℕ, ∀ k ≤ N, |gridIterP N A Δ μ ℓ h ξ b₀ m k - gridRestP N A Δ μ ℓ k|
      ≤ max ((2 * η / a) ^ (1 / p))
          (R * (1 + (p - 1) * (a / 2) * R ^ (p - 1) * (m * h)) ^ (-1 / (p - 1))) := by
  have hμ0N : μ 0 ≤ μ N := grid_mu_le hμ (Nat.zero_le N) le_rfl
  have hR0 : 0 ≤ R := by linarith
  refine gridIterP_envelope (g := fun E => a * E ^ p)
    (e := fun m : ℕ => max ((2 * η / a) ^ (1 / p))
      (R * (1 + (p - 1) * (a / 2) * R ^ (p - 1) * (m * h)) ^ (-1 / (p - 1))))
    hA hΔ hμ hℓ hh hR hhℓ hcfl hξ hη ?_ ?_ ?_ ?_ ?_ hb₀
  · intro E hE
    rw [grid_rpow_eq_rpow_sub_one_mul hE.1 hp.le]
    have h1 : E ^ (p - 1) ≤ R ^ (p - 1) := Real.rpow_le_rpow hE.1 hE.2 (by linarith)
    have h2 : ℓ * a * E ^ (p - 1) ≤ ℓ * a * R ^ (p - 1) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hℓ.le ha.le)
    have h3 : ℓ * a * E ^ (p - 1) * E ≤ 1 * E :=
      mul_le_mul_of_nonneg_right (h2.trans hℓa) hE.1
    have h4 : ℓ * (a * (E ^ (p - 1) * E)) = ℓ * a * E ^ (p - 1) * E := by ring
    linarith
  · intro k hk E hE0 hEw
    have hw0 : 0 ≤ μ N - μ k := hE0.trans hEw
    have h1 : E ^ (p - 1) ≤ (μ N - μ k) ^ (p - 1) := Real.rpow_le_rpow hE0 hEw (by linarith)
    have h2 : a * E ^ p * (μ N - μ k) ≤ E * (a * (μ N - μ k) ^ p) := by
      rw [grid_rpow_eq_rpow_sub_one_mul hE0 hp.le, grid_rpow_eq_rpow_sub_one_mul hw0 hp.le]
      have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg ha.le hE0) hw0)
      nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_left (hAa k hk) hE0)
  · intro x hx y hy hxy
    have := grid_sub_mul_rpow_monotoneOn (K := h * a) (R := R) (mul_nonneg hh ha.le) hp.le hha hx hy
      hxy
    simp only at this ⊢
    have e1 : h * (a * x ^ p) = h * a * x ^ p := by ring
    have e2 : h * (a * y ^ p) = h * a * y ^ p := by ring
    linarith
  · simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Real.one_rpow, mul_one]
    exact le_max_right _ _
  · intro m E hE hEe
    have hcast : ((m + 1 : ℕ) : ℝ) * h = (m : ℝ) * h + h := by push_cast; ring
    simp only [hcast]
    exact grid_rpow_envelope_rec hR0 ha hp hh hη (mul_nonneg (Nat.cast_nonneg m) hh) hha hE hEe

end Rates

/-! ### Noise-free invariance of the slope floor -/

section Floor

/-- **Scalar core of the slope-floor invariance**, generalizing `grid_floor_core` (`α = 1`) to an arbitrary normalized
weight increment `α = (A k − A (k+1))/Δ k`: for slopes `s, t ≥ ℓ`, normalized markups
`E' ≥ 0`, `E + s ≤ Γ` (the next bid is below the cap), `E' + ℓ (1 + α) ≤ E + s`
(sortedness) and `h Γ ≤ ℓ²`, the new slope `s − h α + h (E/s − E'/t)` is `≥ ℓ`. -/
theorem grid_floor_core_gen {ℓ h s t E E' α Γ : ℝ} (hℓ : 0 < ℓ) (hh : 0 ≤ h) (hs : ℓ ≤ s)
    (ht : ℓ ≤ t) (hEsΓ : E + s ≤ Γ) (hE' : 0 ≤ E')
    (hd : E' + ℓ * (1 + α) ≤ E + s) (hcfl : h * Γ ≤ ℓ ^ 2) :
    ℓ ≤ s - h * α + h * (E / s - E' / t) := by
  have hs0 : 0 < s := lt_of_lt_of_le hℓ hs
  have h1 : E' / t ≤ E' / ℓ := div_le_div_of_nonneg_left hE' hℓ ht
  have h2 : E' / ℓ ≤ (E + s - ℓ * (1 + α)) / ℓ :=
    div_le_div_of_nonneg_right (by linarith) hℓ.le
  have hkey : 0 ≤ (s - ℓ) * (s * ℓ - h * s - h * E) := by
    apply mul_nonneg (by linarith)
    have e1 : h * (E + s) ≤ h * Γ := mul_le_mul_of_nonneg_left hEsΓ hh
    have e2 : ℓ * ℓ ≤ s * ℓ := mul_le_mul_of_nonneg_right hs hℓ.le
    nlinarith
  have hid : s - h * α + h * (E / s - (E + s - ℓ * (1 + α)) / ℓ) - ℓ
      = (s - ℓ) * (s * ℓ - h * s - h * E) / (s * ℓ) := by
    field_simp
    ring
  have h3 := div_nonneg hkey (mul_pos hs0 hℓ).le
  have h4 : h * (E' / t) ≤ h * ((E + s - ℓ * (1 + α)) / ℓ) :=
    mul_le_mul_of_nonneg_left (h1.trans h2) hh
  have h5 : h * (E / s - E' / t) = h * (E / s) - h * (E' / t) := by ring
  have h6 : h * (E / s - (E + s - ℓ * (1 + α)) / ℓ)
      = h * (E / s) - h * ((E + s - ℓ * (1 + α)) / ℓ) := by ring
  linarith

variable {N : ℕ} {A Δ μ : ℕ → ℝ} {ℓ h : ℝ}

/-- **Slope-floor invariance, one step.**  Under grid sortedness and the CFL condition of the envelope theorem, if the feasible
profile `b` (`μ ≤ b ≤ μ N` on `[0, N]`) satisfies the slope floor
`b (k+1) − b k ≥ ℓ Δ k`, then the noise-free step is the unprojected, unfloored learner
`b k + h (A k − Δ k (b k − μ k)/(b (k+1) − b k))` (neither the floor nor the projection is
active), it is feasible, and it satisfies the slope floor again. -/
theorem gridStepP_floor (hA : ∀ k ≤ N, 0 ≤ A k) (hAN : A N = 0) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ) (hh : 0 ≤ h) {R : ℝ} (hR : μ N - μ 0 ≤ R)
    (hhℓ : h ≤ ℓ) (hcfl : ∀ k < N, h * R ≤ ℓ ^ 2 * Δ k)
    (hsort : ∀ k < N, ℓ * Δ k ≤ (μ (k + 1) - μ k) + ℓ * (A (k + 1) - A k))
    {b : ℕ → ℝ} (hb : ∀ k ≤ N, μ k ≤ b k ∧ b k ≤ μ N)
    (hfl : ∀ k < N, ℓ * Δ k ≤ b (k + 1) - b k) :
    (∀ k < N, gridStepP N A Δ μ ℓ h (fun _ => 0) b k
        = b k + h * (A k - Δ k * (b k - μ k) / (b (k + 1) - b k))) ∧
    (∀ k ≤ N, μ k ≤ gridStepP N A Δ μ ℓ h (fun _ => 0) b k ∧
        gridStepP N A Δ μ ℓ h (fun _ => 0) b k ≤ μ N) ∧
    ∀ k < N, ℓ * Δ k ≤ gridStepP N A Δ μ ℓ h (fun _ => 0) b (k + 1)
        - gridStepP N A Δ μ ℓ h (fun _ => 0) b k := by
  have hbN : b N = μ N := le_antisymm (hb N le_rfl).2 (hb N le_rfl).1
  have hwR : ∀ k ≤ N, μ N - μ k ≤ R := fun k hk => by
    linarith [grid_mu_le hμ (Nat.zero_le k) hk]
  -- the unprojected update
  set u : ℕ → ℝ := fun k =>
    if k < N then b k + h * (A k - Δ k * (b k - μ k) / (b (k + 1) - b k)) else μ N with hu
  -- anchor: `u k ≥ μ k`
  have hanc : ∀ k < N, μ k ≤ u k := by
    intro k hk
    have hΔk := hΔ k hk
    have hD0 : 0 < b (k + 1) - b k := lt_of_lt_of_le (mul_pos hℓ hΔk) (hfl k hk)
    have he := sub_nonneg.2 (hb k hk.le).1
    have h1 : h * (Δ k * (b k - μ k) / (b (k + 1) - b k)) ≤ b k - μ k := by
      rw [mul_div_assoc', div_le_iff₀ hD0]
      have h2 : h * Δ k ≤ b (k + 1) - b k :=
        le_trans (mul_le_mul_of_nonneg_right hhℓ hΔk.le) (hfl k hk)
      have h3 := mul_le_mul_of_nonneg_right h2 he
      nlinarith
    have h4 := mul_nonneg hh (hA k hk.le)
    simp only [hu, ite_eq_left hk]
    nlinarith
  -- floor: `u (k+1) − u k ≥ ℓ Δ k`
  have hflu : ∀ k < N, ℓ * Δ k ≤ u (k + 1) - u k := by
    intro k hk
    have hΔk := hΔ k hk
    obtain ⟨s, hsdef⟩ : ∃ s, s = (b (k + 1) - b k) / Δ k := ⟨_, rfl⟩
    have hs : ℓ ≤ s := by rw [hsdef]; exact (le_div_iff₀ hΔk).2 (hfl k hk)
    have hs0 : 0 < s := lt_of_lt_of_le hℓ hs
    have hb1 : b (k + 1) = b k + s * Δ k := by
      rw [hsdef, div_mul_cancel₀ _ hΔk.ne']; ring
    have huk : u k = b k + h * (A k - (b k - μ k) / s) := by
      simp only [hu, ite_eq_left hk]
      rw [hb1, show b k + s * Δ k - b k = s * Δ k by ring, mul_comm s (Δ k),
        mul_div_mul_left _ _ hΔk.ne']
    obtain ⟨t, ht, huk1⟩ : ∃ t, ℓ ≤ t ∧
        u (k + 1) = b (k + 1) + h * (A (k + 1) - (b (k + 1) - μ (k + 1)) / t) := by
      by_cases hk1 : k + 1 < N
      · have hΔk1 := hΔ (k + 1) hk1
        refine ⟨(b (k + 1 + 1) - b (k + 1)) / Δ (k + 1),
          (le_div_iff₀ hΔk1).2 (hfl (k + 1) hk1), ?_⟩
        have hD1 : 0 < b (k + 1 + 1) - b (k + 1) := lt_of_lt_of_le (mul_pos hℓ hΔk1) (hfl _ hk1)
        simp only [hu, ite_eq_left hk1]
        field_simp
      · have hN : k + 1 = N := by omega
        refine ⟨ℓ, le_rfl, ?_⟩
        simp only [hu, ite_eq_right hk1]
        rw [hN, hAN, hbN, sub_self, zero_div, sub_zero, mul_zero, add_zero]
    have hEsΓ : (b k - μ k) / Δ k + s ≤ R / Δ k := by
      rw [hsdef, ← add_div]
      exact div_le_div_of_nonneg_right
        (by linarith [(hb (k + 1) hk).2, hwR k hk.le]) hΔk.le
    have hE'0 : 0 ≤ (b (k + 1) - μ (k + 1)) / Δ k :=
      div_nonneg (sub_nonneg.2 (hb (k + 1) hk).1) hΔk.le
    have hd : (b (k + 1) - μ (k + 1)) / Δ k + ℓ * (1 + (A k - A (k + 1)) / Δ k)
        ≤ (b k - μ k) / Δ k + s := by
      have hdiff : (b k - μ k) / Δ k + s
          - ((b (k + 1) - μ (k + 1)) / Δ k + ℓ * (1 + (A k - A (k + 1)) / Δ k))
          = ((μ (k + 1) - μ k) + ℓ * (A (k + 1) - A k) - ℓ * Δ k) / Δ k := by
        rw [hb1]
        field_simp
        ring
      have := div_nonneg (sub_nonneg.2 (hsort k hk)) hΔk.le
      linarith
    have hcfl' : h * (R / Δ k) ≤ ℓ ^ 2 := by
      rw [mul_div_assoc', div_le_iff₀ hΔk]
      exact hcfl k hk
    have hcore := grid_floor_core_gen hℓ hh hs ht hEsΓ hE'0 hd hcfl'
    have hid : u (k + 1) - u k = Δ k * (s - h * ((A k - A (k + 1)) / Δ k)
        + h * ((b k - μ k) / Δ k / s - (b (k + 1) - μ (k + 1)) / Δ k / t)) := by
      rw [huk, huk1, hb1]
      have ht0 : 0 < t := lt_of_lt_of_le hℓ ht
      field_simp
      ring
    rw [hid]
    have := mul_le_mul_of_nonneg_left hcore hΔk.le
    linarith
  -- cap: `u k ≤ μ N`
  have hcap : ∀ k ≤ N, u k ≤ μ N := by
    refine grid_down_induction ?_ fun k hk ih => ?_
    · simp only [hu, lt_irrefl, ite_false, le_refl]
    · have := hflu k hk
      have := mul_pos hℓ (hΔ k hk)
      linarith
  -- the step is the unprojected update
  have hstep : ∀ k, gridStepP N A Δ μ ℓ h (fun _ => 0) b k = u k := by
    intro k
    rcases lt_or_ge k N with hk | hk
    · rw [gridStepP_of_lt hk, gridField_of_floor_le (hfl k hk), add_zero]
      have huk : u k = b k + h * (A k - Δ k * (b k - μ k) / (b (k + 1) - b k)) := by
        simp only [hu, ite_eq_left hk]
      rw [← huk]
      exact clip_eq_self (hanc k hk) (hcap k hk.le)
    · rw [gridStepP_of_ge hk]
      simp only [hu, ite_eq_right (not_lt.2 hk)]
  refine ⟨fun k hk => by rw [hstep]; simp only [hu, ite_eq_left hk], fun k hk => ?_,
    fun k hk => by rw [hstep, hstep]; exact hflu k hk⟩
  rw [hstep]
  rcases hk.lt_or_eq with hk | rfl
  · exact ⟨hanc k hk, hcap k hk.le⟩
  · simp only [hu, lt_irrefl, ite_false]
    exact ⟨le_rfl, le_rfl⟩

/-- **Slope-floor invariance, iterates.**  Under the hypotheses of `gridStepP_floor`, noise-free play started at a
feasible profile with the slope floor keeps the floor and feasibility forever, and every
step is the unprojected, unfloored learner. -/
theorem gridIterP_floor (hA : ∀ k ≤ N, 0 ≤ A k) (hAN : A N = 0) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ) (hh : 0 ≤ h) {R : ℝ} (hR : μ N - μ 0 ≤ R)
    (hhℓ : h ≤ ℓ) (hcfl : ∀ k < N, h * R ≤ ℓ ^ 2 * Δ k)
    (hsort : ∀ k < N, ℓ * Δ k ≤ (μ (k + 1) - μ k) + ℓ * (A (k + 1) - A k))
    {b₀ : ℕ → ℝ} (hb₀ : ∀ k ≤ N, μ k ≤ b₀ k ∧ b₀ k ≤ μ N)
    (hfl₀ : ∀ k < N, ℓ * Δ k ≤ b₀ (k + 1) - b₀ k) (m : ℕ) :
    (∀ k ≤ N, μ k ≤ gridIterP N A Δ μ ℓ h (fun _ _ => 0) b₀ m k ∧
        gridIterP N A Δ μ ℓ h (fun _ _ => 0) b₀ m k ≤ μ N) ∧
    (∀ k < N, ℓ * Δ k ≤ gridIterP N A Δ μ ℓ h (fun _ _ => 0) b₀ m (k + 1)
        - gridIterP N A Δ μ ℓ h (fun _ _ => 0) b₀ m k) ∧
    ∀ k < N, gridIterP N A Δ μ ℓ h (fun _ _ => 0) b₀ (m + 1) k
      = gridIterP N A Δ μ ℓ h (fun _ _ => 0) b₀ m k
        + h * (A k - Δ k * (gridIterP N A Δ μ ℓ h (fun _ _ => 0) b₀ m k - μ k)
          / (gridIterP N A Δ μ ℓ h (fun _ _ => 0) b₀ m (k + 1)
            - gridIterP N A Δ μ ℓ h (fun _ _ => 0) b₀ m k)) := by
  have key : ∀ m, (∀ k ≤ N, μ k ≤ gridIterP N A Δ μ ℓ h (fun _ _ => 0) b₀ m k ∧
        gridIterP N A Δ μ ℓ h (fun _ _ => 0) b₀ m k ≤ μ N) ∧
      ∀ k < N, ℓ * Δ k ≤ gridIterP N A Δ μ ℓ h (fun _ _ => 0) b₀ m (k + 1)
        - gridIterP N A Δ μ ℓ h (fun _ _ => 0) b₀ m k := by
    intro m
    induction m with
    | zero => exact ⟨hb₀, hfl₀⟩
    | succ m ih =>
      obtain ⟨-, h2, h3⟩ := gridStepP_floor hA hAN hΔ hμ hℓ hh hR hhℓ hcfl hsort ih.1 ih.2
      exact ⟨h2, h3⟩
  obtain ⟨h1, -, -⟩ := gridStepP_floor hA hAN hΔ hμ hℓ hh hR hhℓ hcfl hsort (key m).1
    (key m).2
  exact ⟨(key m).1, (key m).2, h1⟩

end Floor

end MobiusPricingGames
