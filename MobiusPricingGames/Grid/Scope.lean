/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import MobiusPricingGames.Equilibrium.Affiliated
import MobiusPricingGames.Equilibrium.Auction.Basic
import MobiusPricingGames.Grid.Mirror.Monotone

/-!
# The scope of Algorithm 1

Paper: Proposition 2.3, Table 1, Remark 2.4, Theorem 3(a), Theorem 3(b).
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology MeasureTheory

/-! ### (1) Arbitrary initial prices -/

section ArbitraryStart

variable {N : ℕ} {A Δ μ : ℕ → ℝ} {φ : ℕ → ℝ → ℝ} {ℓ h η : ℝ}

/-- **One round makes every price vector feasible.**  For an arbitrary `b₀` (no feasibility, no
monotonicity), `μ k ≤ β¹_k ≤ μ N` on `[0, N]` and `β¹_N = μ N`. -/
theorem gridIterM_one_mem (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (ξ : ℕ → ℕ → ℝ) (b₀ : ℕ → ℝ) :
    (∀ k ≤ N, μ k ≤ gridIterM N A Δ μ φ ℓ h ξ b₀ 1 k ∧
        gridIterM N A Δ μ φ ℓ h ξ b₀ 1 k ≤ μ N) ∧
      gridIterM N A Δ μ φ ℓ h ξ b₀ 1 N = μ N :=
  ⟨gridStepM_mem hμ _ _, gridStepM_of_ge le_rfl⟩

end ArbitraryStart

/-! ### (2) Plain gradient play without safeguards -/

/-- One step of **plain upwind gradient play**: no floor, no projection.  Type `k < N` moves by
`h (A k − Δ k (b k − μ k)/(b (k+1) − b k))`; the top type keeps its price. -/
noncomputable def gridStepPlain (N : ℕ) (A Δ μ : ℕ → ℝ) (h : ℝ) (b : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k < N then b k + h * (A k - Δ k * (b k - μ k) / (b (k + 1) - b k)) else b k

/-- The iterates of plain gradient play. -/
noncomputable def gridIterPlain (N : ℕ) (A Δ μ : ℕ → ℝ) (h : ℝ) (b₀ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => b₀
  | m + 1 => gridStepPlain N A Δ μ h (gridIterPlain N A Δ μ h b₀ m)

section Plain

variable {N : ℕ} {A Δ μ : ℕ → ℝ} {ℓ h : ℝ}

/-- **Plain gradient play is Algorithm 1.**  In the Euclidean geometry, without noise, on an
`ℓ`-sorted grid, under the CFL condition `h ≤ ℓ`, `h R ≤ ℓ² Δ k`, from a feasible profile with
slopes `β⁰_{k+1} − β⁰_k ≥ ℓ Δ k`, the iterates of the floored projected update coincide on
`[0, N]` with those of plain gradient play. -/
theorem gridIterP_eq_gridIterPlain (hA : ∀ k ≤ N, 0 ≤ A k) (hAN : A N = 0)
    (hΔ : ∀ k < N, 0 < Δ k) (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ) (hh : 0 ≤ h) {R : ℝ}
    (hR : μ N - μ 0 ≤ R) (hhℓ : h ≤ ℓ) (hcfl : ∀ k < N, h * R ≤ ℓ ^ 2 * Δ k)
    (hsort : ∀ k < N, ℓ * Δ k ≤ (μ (k + 1) - μ k) + ℓ * (A (k + 1) - A k))
    {b₀ : ℕ → ℝ} (hb₀ : ∀ k ≤ N, μ k ≤ b₀ k ∧ b₀ k ≤ μ N)
    (hfl₀ : ∀ k < N, ℓ * Δ k ≤ b₀ (k + 1) - b₀ k) :
    ∀ m, ∀ k ≤ N, gridIterP N A Δ μ ℓ h (fun _ _ => 0) b₀ m k = gridIterPlain N A Δ μ h b₀ m k := by
  intro m
  induction m with
  | zero => intro k _; rfl
  | succ m ih =>
    intro k hk
    obtain ⟨hmem, -, hstep⟩ := gridIterP_floor hA hAN hΔ hμ hℓ hh hR hhℓ hcfl hsort hb₀ hfl₀ m
    show _ = gridStepPlain N A Δ μ h (gridIterPlain N A Δ μ h b₀ m) k
    rcases hk.lt_or_eq with hk | rfl
    · rw [hstep k hk, gridStepPlain, ite_eq_left hk, ih k hk.le, ih (k + 1) hk]
    · rw [gridStepPlain, ite_eq_right (lt_irrefl _), ← ih k le_rfl, gridIterP_succ,
        gridStepP_of_ge le_rfl]
      exact le_antisymm (hmem k le_rfl).1 (hmem k le_rfl).2

/-- **No floor bias under sortedness.**  On an `ℓ`-sorted grid the floored rest point is the
unfloored one. -/
theorem gridRestP_eq_unfloored_of_sorted (hA : ∀ k ≤ N, 0 ≤ A k) (hAN : A N = 0)
    (hΔ : ∀ k < N, 0 < Δ k) (hμ : ∀ k < N, μ k ≤ μ (k + 1))
    (hsort : ∀ k < N, ℓ * Δ k ≤ (μ (k + 1) - μ k) + ℓ * (A (k + 1) - A k)) :
    ∀ k ≤ N, gridRestP N A Δ μ ℓ k = gridRestP N A Δ μ 0 k := by
  have hrec := (gridRestP_sorted hA hAN hΔ hsort).2
  refine grid_down_induction ?_ fun k hk ih => ?_
  · rw [gridRestP_top, gridRestP_top]
  · rw [(hrec k hk).1, gridRestP_zero_of_lt hA hΔ hμ hk, ih]

end Plain

/-! ### Theorem 3(a) when the top type has a positive direct effect

Algorithm 1 never reads the direct effect `A N` of the top type, whose price is held at the cap.
The statements above that assume `A N = 0` therefore hold for every `A` once the side condition
reads `A N` as `0` (`topZero`); without that reading they fail when `A N > 0`. -/

section TopZero

variable {N : ℕ} {A Δ μ : ℕ → ℝ} {ℓ h : ℝ}

/-- The direct effects with the value of the top type read as `0`. -/
def topZero (N : ℕ) (A : ℕ → ℝ) (k : ℕ) : ℝ := if k < N then A k else 0

theorem topZero_of_lt {k : ℕ} (hk : k < N) : topZero N A k = A k := ite_eq_left hk

theorem topZero_top : topZero N A N = 0 := ite_eq_right (lt_irrefl N)

theorem topZero_nonneg (hA : ∀ k < N, 0 ≤ A k) : ∀ k ≤ N, 0 ≤ topZero N A k := by
  intro k hk
  rcases hk.lt_or_eq with hk | rfl
  · rw [topZero_of_lt hk]
    exact hA k hk
  · rw [topZero_top]

/-- The grid rest point does not read `A N`. -/
theorem gridRestP_topZero (k : ℕ) :
    gridRestP N (topZero N A) Δ μ ℓ k = gridRestP N A Δ μ ℓ k := by
  rcases le_or_gt N k with hk | hk
  · rw [gridRestP_of_ge hk, gridRestP_of_ge hk]
  · refine grid_down_induction
      (P := fun k ↦ gridRestP N (topZero N A) Δ μ ℓ k = gridRestP N A Δ μ ℓ k)
      (by rw [gridRestP_top, gridRestP_top]) (fun j hj ih ↦ ?_) k hk.le
    rw [gridRestP_of_lt hj, gridRestP_of_lt hj, ih, topZero_of_lt hj]

/-- Algorithm 1 does not read `A N`. -/
theorem gridIterP_topZero (ξ : ℕ → ℕ → ℝ) (b₀ : ℕ → ℝ) :
    gridIterP N (topZero N A) Δ μ ℓ h ξ b₀ = gridIterP N A Δ μ ℓ h ξ b₀ := by
  funext m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [gridIterP_succ, gridIterP_succ, ih]
    funext k
    rcases lt_or_ge k N with hk | hk
    · rw [gridStepP_of_lt hk, gridStepP_of_lt hk]
      simp only [gridField, topZero_of_lt hk]
    · rw [gridStepP_of_ge hk, gridStepP_of_ge hk]

/-- Plain gradient play does not read `A N`. -/
theorem gridIterPlain_topZero (b₀ : ℕ → ℝ) :
    gridIterPlain N (topZero N A) Δ μ h b₀ = gridIterPlain N A Δ μ h b₀ := by
  funext m
  induction m with
  | zero => rfl
  | succ m ih =>
    show gridStepPlain N (topZero N A) Δ μ h (gridIterPlain N (topZero N A) Δ μ h b₀ m)
      = gridStepPlain N A Δ μ h (gridIterPlain N A Δ μ h b₀ m)
    rw [ih]
    funext k
    unfold gridStepPlain
    split_ifs with hk
    · rw [topZero_of_lt hk]
    · rfl

/-- **Theorem 3(a), sorted grids, for every `A N`**: `gridRestP_sorted` with the side condition
reading `A N` as `0`. -/
theorem gridRestP_sorted_topZero (hA : ∀ k < N, 0 ≤ A k) (hΔ : ∀ k < N, 0 < Δ k)
    (hsort : ∀ k < N, ℓ * Δ k ≤ (μ (k + 1) - μ k) + ℓ * (topZero N A (k + 1) - A k)) :
    (∀ k < N, ℓ * A k ≤ gridRestP N A Δ μ ℓ k - μ k) ∧
    ∀ k < N, gridRestP N A Δ μ ℓ k
        = (A k * gridRestP N A Δ μ ℓ (k + 1) + Δ k * μ k) / (A k + Δ k) ∧
      ℓ * Δ k ≤ gridRestP N A Δ μ ℓ (k + 1) - gridRestP N A Δ μ ℓ k ∧
      A k * (gridRestP N A Δ μ ℓ (k + 1) - gridRestP N A Δ μ ℓ k)
        = Δ k * (gridRestP N A Δ μ ℓ k - μ k) := by
  obtain ⟨h1, h2⟩ := gridRestP_sorted (topZero_nonneg hA) topZero_top hΔ
    (fun k hk ↦ by rw [topZero_of_lt hk]; exact hsort k hk)
  simp only [gridRestP_topZero] at h1 h2
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have h := h1 k hk.le
    rwa [topZero_of_lt hk] at h
  · have h := h2 k hk
    rwa [topZero_of_lt hk] at h

/-- **Theorem 3(a), no floor bias, for every `A N`.** -/
theorem gridRestP_eq_unfloored_of_sorted_topZero (hA : ∀ k < N, 0 ≤ A k)
    (hΔ : ∀ k < N, 0 < Δ k) (hμ : ∀ k < N, μ k ≤ μ (k + 1))
    (hsort : ∀ k < N, ℓ * Δ k ≤ (μ (k + 1) - μ k) + ℓ * (topZero N A (k + 1) - A k)) :
    ∀ k ≤ N, gridRestP N A Δ μ ℓ k = gridRestP N A Δ μ 0 k := by
  intro k hk
  have e1 := gridRestP_topZero (N := N) (A := A) (Δ := Δ) (μ := μ) (ℓ := ℓ) k
  have e0 := gridRestP_topZero (N := N) (A := A) (Δ := Δ) (μ := μ) (ℓ := 0) k
  rw [← e1, ← e0]
  exact gridRestP_eq_unfloored_of_sorted (topZero_nonneg hA) topZero_top hΔ hμ
    (fun j hj ↦ by rw [topZero_of_lt hj]; exact hsort j hj) k hk

/-- **Reading `A N` as `0` is needed.**  One cell, `A ≡ 1` (so `A N = 1`), `Δ ≡ 1`, `μ k = k`,
`ℓ = 3/5`: the side condition with the actual value `A 1 = 1` holds, but the floored grid rest
point `3/5` differs from the unfloored one `1/2`. -/
theorem gridRestP_floor_bias_of_top_pos :
    (3 / 5 : ℝ) * 1 ≤ (((0 + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) + 3 / 5 * (1 - 1) ∧
      gridRestP 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun k ↦ (k : ℝ)) (3 / 5) 0 = 3 / 5 ∧
      gridRestP 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun k ↦ (k : ℝ)) 0 0 = 1 / 2 := by
  refine ⟨by norm_num, ?_, ?_⟩ <;>
  · rw [gridRestP_of_lt (by norm_num : 0 < 1), gridRestP_of_ge (by norm_num : 1 ≤ 0 + 1)]
    norm_num [max_def, min_def]

/-- **Theorem 3(a), the floor is never active, for every `A N`**: `gridIterP_floor` with the side
condition reading `A N` as `0`. -/
theorem gridIterP_floor_topZero (hA : ∀ k < N, 0 ≤ A k) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ) (hh : 0 ≤ h) {R : ℝ} (hR : μ N - μ 0 ≤ R)
    (hhℓ : h ≤ ℓ) (hcfl : ∀ k < N, h * R ≤ ℓ ^ 2 * Δ k)
    (hsort : ∀ k < N, ℓ * Δ k ≤ (μ (k + 1) - μ k) + ℓ * (topZero N A (k + 1) - A k))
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
  have h0 := gridIterP_floor (topZero_nonneg hA) topZero_top hΔ hμ hℓ hh hR hhℓ hcfl
    (fun k hk ↦ by rw [topZero_of_lt hk]; exact hsort k hk) hb₀ hfl₀ m
  rw [gridIterP_topZero] at h0
  obtain ⟨h1, h2, h3⟩ := h0
  exact ⟨h1, h2, fun k hk ↦ by rw [h3 k hk, topZero_of_lt hk]⟩

/-- **Theorem 3(a), plain gradient play, for every `A N`**: `gridIterP_eq_gridIterPlain` with
the side condition reading `A N` as `0`. -/
theorem gridIterP_eq_gridIterPlain_topZero (hA : ∀ k < N, 0 ≤ A k)
    (hΔ : ∀ k < N, 0 < Δ k) (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ) (hh : 0 ≤ h) {R : ℝ}
    (hR : μ N - μ 0 ≤ R) (hhℓ : h ≤ ℓ) (hcfl : ∀ k < N, h * R ≤ ℓ ^ 2 * Δ k)
    (hsort : ∀ k < N, ℓ * Δ k ≤ (μ (k + 1) - μ k) + ℓ * (topZero N A (k + 1) - A k))
    {b₀ : ℕ → ℝ} (hb₀ : ∀ k ≤ N, μ k ≤ b₀ k ∧ b₀ k ≤ μ N)
    (hfl₀ : ∀ k < N, ℓ * Δ k ≤ b₀ (k + 1) - b₀ k) :
    ∀ m, ∀ k ≤ N, gridIterP N A Δ μ ℓ h (fun _ _ => 0) b₀ m k = gridIterPlain N A Δ μ h b₀ m k := by
  rw [← gridIterP_topZero (A := A) (Δ := Δ) (μ := μ) (ℓ := ℓ) (h := h) (fun _ _ => 0) b₀,
    ← gridIterPlain_topZero (A := A) (Δ := Δ) (μ := μ) (h := h) b₀]
  exact gridIterP_eq_gridIterPlain (topZero_nonneg hA) topZero_top hΔ hμ hℓ hh hR hhℓ hcfl
    (fun k hk ↦ by rw [topZero_of_lt hk]; exact hsort k hk) hb₀ hfl₀

end TopZero

/-! ### (3) Quantitative consistency for every game -/

/-! ### (4) The affiliated row -/

/-- **The tail mass is at least `g_min (1 − x)`** when `g c ≥ g_min` on `[0, 1]`. -/
theorem tailMass_ge {g : ℝ → ℝ → ℝ} {c x gMin : ℝ} (hgc : ContinuousOn (g c) (Icc 0 1))
    (hgl : ∀ s ∈ Icc (0 : ℝ) 1, gMin ≤ g c s) (hx : x ∈ Icc (0 : ℝ) 1) :
    gMin * (1 - x) ≤ tailMass g c x := by
  have hsub : uIcc x 1 ⊆ Icc (0 : ℝ) 1 := by
    rw [uIcc_of_le hx.2]
    exact Icc_subset_Icc hx.1 le_rfl
  have h := intervalIntegral.integral_mono_on (μ := volume) hx.2 intervalIntegrable_const
    ((hgc.mono hsub).intervalIntegrable) (fun s hs => hgl s ⟨hx.1.trans hs.1, hs.2⟩)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  unfold tailMass
  linarith

/-- **The affiliated coefficient bound**: for a game with `A c = G_c(c)` and `μ = id` on
`[0, 1]`, `g ≥ g_min` gives `A c ≥ g_min w(c)` (`w(c) = 1 − c`). -/
theorem PricingGame.affiliated_A_ge (G : PricingGame) {g : ℝ → ℝ → ℝ}
    (hgc : ∀ c ∈ Icc (0 : ℝ) 1, ContinuousOn (g c) (Icc 0 1)) {gMin : ℝ}
    (hgl : ∀ c ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, gMin ≤ g c s)
    (hA : ∀ c ∈ Icc (0 : ℝ) 1, G.A c = tailMass g c c) (hμ : ∀ c ∈ Icc (0 : ℝ) 1, G.μ c = c)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : gMin * G.w c ≤ G.A c := by
  have hw : G.w c = 1 - c := by
    simp only [PricingGame.w, OptimizationDynamics.Game.MobiusPricing.PricingGame.w]
    rw [hμ c hc, hμ 1 ⟨zero_le_one, le_rfl⟩]
  rw [hw, hA c hc]
  exact tailMass_ge (hgc c hc) (hgl c hc) hc

/-! ### (6) The cap is necessary -/

/-- **The field of a type with `A = B = 0` vanishes** for every price, anchor and slope. -/
theorem generalPayoffField_zero_zero (m z u : ℝ) : generalPayoffField 0 0 m z u = 0 := by
  simp [generalPayoffField, OptimizationDynamics.TransportDamping.drift]

/-- **A classical price path of the top type is frozen.**  If `A 1 = B 1 = 0`, every price path
`p` of type `1` that is continuous on `[0, ∞)` and follows the field weighted by any metric
weight `ψ t` on `(0, ∞)` (whatever the slopes `u t`) is constant: `p t = p 0`. -/
theorem top_path_const {A₁ B₁ m : ℝ} (hA₁ : A₁ = 0) (hB₁ : B₁ = 0) {p ψ u : ℝ → ℝ}
    (hpc : ContinuousOn p (Ici 0))
    (hp : ∀ t : ℝ, 0 < t → HasDerivAt p (ψ t * generalPayoffField A₁ B₁ m (p t) (u t)) t) :
    ∀ t : ℝ, 0 ≤ t → p t = p 0 := by
  intro t ht
  rcases ht.eq_or_lt with rfl | ht
  · rfl
  obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope p
    (fun s => ψ s * generalPayoffField A₁ B₁ m (p s) (u s)) ht
    (hpc.mono Icc_subset_Ici_self) (fun s hs => hp s hs.1)
  rw [hA₁, hB₁, generalPayoffField_zero_zero, mul_zero, eq_div_iff (by linarith)] at hslope
  linarith

/-- **The first-price auction with `n ≥ 3` has `B 1 = 0`** (and `A 1 = 0`), so the hypotheses of
`top_path_const` hold at the top type. -/
theorem auctionGame_B_one {f : ℝ → ℝ} {n : ℕ} {fm fp : ℝ} (h : AuctionHyp f n fm fp)
    (hn : 3 ≤ n) : (auctionGame h).A 1 = 0 ∧ (auctionGame h).B 1 = 0 := by
  refine ⟨auctionGame_A_one h, ?_⟩
  show primitiveB f n 1 = 0
  have hS : costSurvival f 1 = 0 := by simp [costSurvival, h.hF1]
  rw [primitiveB, hS, zero_pow (by omega)]
  ring

/-! ### (5) Pathwise Robbins–Monro rates -/

end MobiusPricingGames
