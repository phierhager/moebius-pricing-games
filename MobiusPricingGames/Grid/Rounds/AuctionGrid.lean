/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.GridLearner.Rates
import MobiusPricingGames.Foundations.Transport.EquilibriumBridge
import MobiusPricingGames.Grid.Algorithm

/-!
# Gradient play on a cost grid in the first-price procurement auction

Paper: Corollary 3(a).
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set

/-- Win weight of grid type `k`: `A k = A (c k) = S (c k)^(n−1)`. -/
noncomputable def aucGridA (f : ℝ → ℝ) (n : ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ := primitiveA f n (c k)

/-- Cell weight of grid type `k`: `Δ k = A k − A (k+1)`. -/
noncomputable def aucGridΔ (f : ℝ → ℝ) (n : ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  primitiveA f n (c k) - primitiveA f n (c (k + 1))

/-- `gridEq` only reads the grid `x` on `[0, N]`. -/
theorem gridEq_congr_x {N : ℕ} {x₁ x₂ μ : ℕ → ℝ} (hx : ∀ k ≤ N, x₁ k = x₂ k) :
    ∀ k ≤ N, gridEq N x₁ μ k = gridEq N x₂ μ k :=
  grid_down_induction (by rw [gridEq_top, gridEq_top]) fun k hk ih => by
    rw [gridEq_of_lt hk, gridEq_of_lt hk, ih, hx k hk.le, hx (k + 1) hk]

/-- **Payoff with a linearly interpolated win probability.**  If `z₀ < z₁` and
`W(z) = W₀ + (W₁ − W₀)(z − z₀)/(z₁ − z₀)` is the line through `(z₀, W₀)` and `(z₁, W₁)`, the
derivative of `z ↦ (z − c₀) W(z)` at `z₀` is `W₀ − (W₀ − W₁)(z₀ − c₀)/(z₁ − z₀)`. -/
theorem grid_payoff_linear_hasDerivAt {z₀ z₁ W₀ W₁ c₀ : ℝ} (hz : z₀ < z₁) :
    HasDerivAt (fun z => (z - c₀) * (W₀ + (W₁ - W₀) * (z - z₀) / (z₁ - z₀)))
      (W₀ - (W₀ - W₁) * (z₀ - c₀) / (z₁ - z₀)) z₀ := by
  have hd1 : HasDerivAt (fun z : ℝ => z - c₀) 1 z₀ := (hasDerivAt_id' z₀).sub_const c₀
  have hd2 : HasDerivAt (fun z : ℝ => W₀ + (W₁ - W₀) * (z - z₀) / (z₁ - z₀))
      ((W₁ - W₀) * 1 / (z₁ - z₀)) z₀ :=
    ((((hasDerivAt_id' z₀).sub_const z₀).const_mul (W₁ - W₀)).div_const (z₁ - z₀)).const_add W₀
  refine (hd1.fun_mul hd2).congr_deriv ?_
  have hne : z₁ - z₀ ≠ 0 := (sub_pos.2 hz).ne'
  field_simp
  ring

section Auction

variable {f : ℝ → ℝ} {fm fp : ℝ} {n N : ℕ} {c : ℕ → ℝ}

/-- `fm ≤ 1 ≤ fp` for a probability density on `[0,1]` with `fm ≤ f ≤ fp`. -/
theorem aucGrid_density_bounds_one (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1)
    (hlo : ∀ y ∈ Icc (0 : ℝ) 1, fm ≤ f y) (hhi : ∀ y ∈ Icc (0 : ℝ) 1, f y ≤ fp) :
    fm ≤ 1 ∧ 1 ≤ fp := by
  have hint : IntervalIntegrable f MeasureTheory.volume 0 1 :=
    hf.intervalIntegrable_of_Icc zero_le_one
  have h1 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (f := fun _ => fm)
    (g := f) zero_le_one intervalIntegrable_const hint hlo
  have h2 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (f := f)
    (g := fun _ => fp) zero_le_one hint intervalIntegrable_const hhi
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, hF1] at h1 h2
  exact ⟨h1, h2⟩

/-- A grid from `0` to `1` has at least one cell. -/
theorem aucGrid_pos (hc0 : c 0 = 0) (hcN : c N = 1) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with rfl | h
  · rw [hc0] at hcN
    exact absurd hcN zero_ne_one
  · exact h

/-- **(a) The standing hypotheses on the auction grid.**  `N ≥ 1`; `A k ≥ 0`, `A N = 0`;
`Δ k > 0`; the anchors `c` increase with range `c N − c 0 = 1`; the Lipschitz bound
`Δ k ≤ (n−1) fp (c (k+1) − c k)`; the growth bound `A k ≥ fm^(n−1) (c N − c k)^(n−1)`. -/
theorem aucGrid_hyps (hn : 2 ≤ n) (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hfm : 0 < fm) (hlo : ∀ y ∈ Icc (0 : ℝ) 1, fm ≤ f y)
    (hhi : ∀ y ∈ Icc (0 : ℝ) 1, f y ≤ fp) (hc0 : c 0 = 0) (hcN : c N = 1)
    (hc : ∀ k < N, c k < c (k + 1)) :
    0 < N ∧ (∀ k ≤ N, 0 ≤ aucGridA f n c k) ∧ aucGridA f n c N = 0 ∧
      (∀ k < N, 0 < aucGridΔ f n c k) ∧ (∀ k < N, c k ≤ c (k + 1)) ∧ c N - c 0 = 1 ∧
      (∀ k < N, aucGridΔ f n c k ≤ ((n : ℝ) - 1) * fp * (c (k + 1) - c k)) ∧
      (∀ k < N, fm ^ (n - 1) * (c N - c k) ^ (n - 1) ≤ aucGridA f n c k) := by
  have hmem : ∀ k ≤ N, c k ∈ Icc (0 : ℝ) 1 := fun k hk => quantGrid_mem hc0 hcN hc hk
  refine ⟨aucGrid_pos hc0 hcN, fun k hk => ?_, ?_, fun k hk => ?_, fun k hk => (hc k hk).le,
    by rw [hcN, hc0]; ring, fun k hk => ?_, fun k hk => ?_⟩
  · exact pow_nonneg (costSurvival_nonneg hf hF1 hfm hlo (hmem k hk)) _
  · rw [aucGridA, hcN]
    exact primitiveA_one hn hF1
  · have h0 := hmem k hk.le
    have h1 := hmem (k + 1) hk
    have hch := cdf_extDensity_chord hf hlo hhi (hc k hk).le
    rw [costSurvival_extDensity h0, costSurvival_extDensity h1] at hch
    have hS : costSurvival f (c (k + 1)) < costSurvival f (c k) := by
      have := mul_pos hfm (sub_pos.2 (hc k hk))
      linarith [hch.1]
    have hS0 := costSurvival_nonneg hf hF1 hfm hlo h1
    simp only [aucGridΔ, primitiveA]
    exact sub_pos.2 (pow_lt_pow_left₀ hS hS0 (by omega))
  · have h0 := hmem k hk.le
    have h1 := hmem (k + 1) hk
    have hX := auctionX_sub_le (by omega : 1 ≤ n) hf hF1 hfm hlo hhi h0.1 (hc k hk).le h1.2
    simp only [auctionX, auctionA_eq_primitiveA h0, auctionA_eq_primitiveA h1] at hX
    simp only [aucGridΔ]
    linarith
  · rw [hcN]
    exact primitiveA_lower hf hF1 hfm hlo (hmem k hk.le)

/-- **(a) Grid sortedness** for `0 ≤ ℓ ≤ 1/(2 (n−1) fp)`:
`ℓ Δ k ≤ (c (k+1) − c k) + ℓ (A (k+1) − A k)`, i.e. `2 ℓ Δ k ≤ c (k+1) − c k`. -/
theorem aucGrid_sorted (hn : 2 ≤ n) (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hfm : 0 < fm) (hlo : ∀ y ∈ Icc (0 : ℝ) 1, fm ≤ f y)
    (hhi : ∀ y ∈ Icc (0 : ℝ) 1, f y ≤ fp) (hc0 : c 0 = 0) (hcN : c N = 1)
    (hc : ∀ k < N, c k < c (k + 1)) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ)
    (hℓf : ℓ ≤ 1 / (2 * ((n : ℝ) - 1) * fp)) :
    ∀ k < N, ℓ * aucGridΔ f n c k
      ≤ (c (k + 1) - c k) + ℓ * (aucGridA f n c (k + 1) - aucGridA f n c k) := by
  obtain ⟨-, -, -, -, -, -, hlip, -⟩ := aucGrid_hyps hn hf hF1 hfm hlo hhi hc0 hcN hc
  have hK : 0 < ((n : ℝ) - 1) * fp := auction_Bbar_pos hn hfm hlo hhi
  have hK2 : 0 < 2 * ((n : ℝ) - 1) * fp := by
    have : 2 * ((n : ℝ) - 1) * fp = 2 * (((n : ℝ) - 1) * fp) := by ring
    rw [this]
    positivity
  have h2ℓ : ℓ * (2 * ((n : ℝ) - 1) * fp) ≤ 1 := (le_div_iff₀ hK2).1 hℓf
  intro k hk
  have hΔ := hlip k hk
  have hdc : 0 < c (k + 1) - c k := sub_pos.2 (hc k hk)
  have hAA : aucGridA f n c (k + 1) - aucGridA f n c k = -aucGridΔ f n c k := by
    simp only [aucGridA, aucGridΔ]
    ring
  rw [hAA]
  have h3 : 2 * ℓ * aucGridΔ f n c k ≤ 2 * ℓ * (((n : ℝ) - 1) * fp * (c (k + 1) - c k)) :=
    mul_le_mul_of_nonneg_left hΔ (by positivity)
  have h4 : ℓ * (2 * ((n : ℝ) - 1) * fp) * (c (k + 1) - c k) ≤ 1 * (c (k + 1) - c k) :=
    mul_le_mul_of_nonneg_right h2ℓ hdc.le
  have h5 : 2 * ℓ * (((n : ℝ) - 1) * fp * (c (k + 1) - c k))
      = ℓ * (2 * ((n : ℝ) - 1) * fp) * (c (k + 1) - c k) := by ring
  linarith

/-- **(b) The rest point is `gridEq`.**  For `0 ≤ ℓ ≤ 1/(2 (n−1) fp)` the rest point of the
floored, projected game coincides with the rest point `gridEq N x c` of the grid learner of
`MobiusPricingGames.Foundations.GridLearner.Basic` for `x k = 1 − A k`. -/
theorem aucGrid_rest_eq_gridEq (hn : 2 ≤ n) (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hfm : 0 < fm) (hlo : ∀ y ∈ Icc (0 : ℝ) 1, fm ≤ f y)
    (hhi : ∀ y ∈ Icc (0 : ℝ) 1, f y ≤ fp) (hc0 : c 0 = 0) (hcN : c N = 1)
    (hc : ∀ k < N, c k < c (k + 1)) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ)
    (hℓf : ℓ ≤ 1 / (2 * ((n : ℝ) - 1) * fp)) :
    ∀ k ≤ N, gridRestP N (aucGridA f n c) (aucGridΔ f n c) c ℓ k
      = gridEq N (fun k => 1 - aucGridA f n c k) c k := by
  obtain ⟨-, hA, hAN, hΔ, -, -, -, -⟩ := aucGrid_hyps hn hf hF1 hfm hlo hhi hc0 hcN hc
  have hsort := aucGrid_sorted hn hf hF1 hfm hlo hhi hc0 hcN hc hℓ0 hℓf
  have hrec := (gridRestP_sorted hA hAN hΔ hsort).2
  refine grid_down_induction ?_ fun k hk ih => ?_
  · rw [gridRestP_top, gridEq_top]
  · rw [(hrec k hk).1, gridEq_of_lt hk, ih]
    have e1 : 1 - (1 - aucGridA f n c k) = aucGridA f n c k := by ring
    have e2 : 1 - aucGridA f n c (k + 1) - (1 - aucGridA f n c k) = aucGridΔ f n c k := by
      simp only [aucGridΔ, aucGridA]
      ring
    rw [e1, e2]

/-- **(b) Accuracy of `gridEq` on the cost grid**: on a grid of mesh `δ`,
`|gridEq_k − β*(c k)| ≤ (fp/fm) δ`, where `β* = generalEquilibrium (primitiveA f n)` is the
Bayes–Nash equilibrium.  (Quantile grid `F (c k)` of mesh `≤ fp δ`, quantile function with
Lipschitz constant `1/fm`, `grid_eq_accuracy`.) -/
theorem aucGrid_gridEq_accuracy (hn : 2 ≤ n) (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hfm : 0 < fm) (hlo : ∀ y ∈ Icc (0 : ℝ) 1, fm ≤ f y)
    (hhi : ∀ y ∈ Icc (0 : ℝ) 1, f y ≤ fp) (hc0 : c 0 = 0) (hcN : c N = 1)
    (hc : ∀ k < N, c k < c (k + 1)) {δ : ℝ} (hδ : ∀ k < N, c (k + 1) - c k ≤ δ) :
    ∀ k ≤ N, |gridEq N (fun k => 1 - aucGridA f n c k) c k
      - generalEquilibrium (primitiveA f n) (c k)| ≤ fp / fm * δ := by
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ → ℝ, ∀ y, F y = 1 - costSurvival (extDensity f) y :=
    ⟨_, fun _ => rfl⟩
  have hF : ∀ y ∈ Icc (0 : ℝ) 1, F y = 1 - costSurvival (extDensity f) y := fun y _ => hFdef y
  obtain ⟨hF0, hF1', hFsm, hfp, hμc, hμF, hμm, hμM⟩ :=
    cdf_extDensity_quantile hf hF1 hfm hlo hhi hF
  have hmem : ∀ k ≤ N, c k ∈ Icc (0 : ℝ) 1 := fun k hk => quantGrid_mem hc0 hcN hc hk
  have hq0 : F (c 0) = 0 := by rw [hc0, hF0]
  have hqN : F (c N) = 1 := by rw [hcN, hF1']
  have hq : ∀ k < N, F (c k) < F (c (k + 1)) := fun k hk =>
    hFsm (hmem k hk.le) (hmem (k + 1) hk) (hc k hk)
  have hη : ∀ k < N, F (c (k + 1)) - F (c k) ≤ fp * δ := fun k hk => by
    have h1 := (cdf_extDensity_chord hf hlo hhi (hc k hk).le).2
    have h2 := mul_le_mul_of_nonneg_left (hδ k hk) hfp.le
    rw [hFdef, hFdef]
    linarith
  have hacc := grid_eq_accuracy (p := n - 1) (q := fun k => F (c k)) (μ := costQuantile F)
    (by omega) hq0 hqN hq hμc (by positivity : (0 : ℝ) ≤ 1 / fp) hμm hμM hη
  have hx : ∀ k ≤ N, quantX (n - 1) (F (c k)) = 1 - aucGridA f n c k := fun k hk => by
    rw [quantX, hFdef, sub_sub_cancel, costSurvival_extDensity (hmem k hk), aucGridA,
      primitiveA]
  have hEqx := gridEq_congr_x (μ := fun k => costQuantile F (F (c k))) hx
  have hEqμ := gridEq_congr (x := fun k => 1 - aucGridA f n c k)
    (μ₁ := fun k => costQuantile F (F (c k))) (μ₂ := c) (fun k hk => hμF (c k) (hmem k hk))
  intro k hk
  have h1 := hacc k hk
  rw [hEqx k hk, hEqμ k hk, quantEq_cdf_eq_auctionEq hn hf hF1 hfm hlo hhi hF (c k) (hmem k hk),
    auctionEq_eq_generalEquilibrium (hmem k hk)] at h1
  calc _ ≤ 1 / fm * (fp * δ) := h1
    _ = fp / fm * δ := by ring

/-- **(b) Accuracy of the rest point**: `|r_k − β*(c k)| ≤ (fp/fm) δ` on a grid of mesh `δ`,
for `0 ≤ ℓ ≤ 1/(2 (n−1) fp)`. -/
theorem aucGrid_rest_accuracy (hn : 2 ≤ n) (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hfm : 0 < fm) (hlo : ∀ y ∈ Icc (0 : ℝ) 1, fm ≤ f y)
    (hhi : ∀ y ∈ Icc (0 : ℝ) 1, f y ≤ fp) (hc0 : c 0 = 0) (hcN : c N = 1)
    (hc : ∀ k < N, c k < c (k + 1)) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ)
    (hℓf : ℓ ≤ 1 / (2 * ((n : ℝ) - 1) * fp)) {δ : ℝ} (hδ : ∀ k < N, c (k + 1) - c k ≤ δ) :
    ∀ k ≤ N, |gridRestP N (aucGridA f n c) (aucGridΔ f n c) c ℓ k
      - generalEquilibrium (primitiveA f n) (c k)| ≤ fp / fm * δ := fun k hk => by
  rw [aucGrid_rest_eq_gridEq hn hf hF1 hfm hlo hhi hc0 hcN hc hℓ0 hℓf k hk]
  exact aucGrid_gridEq_accuracy hn hf hF1 hfm hlo hhi hc0 hcN hc hδ k hk

/-- **(c) Last iterate for two firms** (`n = 2`, `p = 1`).  For `0 < ℓ ≤ 1/(2 fp)`, `h ≥ 0`
with the CFL condition `h ≤ ℓ`, `h ≤ ℓ² Δ k`, noise `|ξ m k| ≤ η` and a feasible start
`c k ≤ b₀ k ≤ 1`, on a grid of mesh `δ`:
`|b^m_k − β*(c k)| ≤ (1 − h fm)^m + η/fm + (fp/fm) δ`. -/
theorem aucGrid_lastIterate_two (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hfm : 0 < fm) (hlo : ∀ y ∈ Icc (0 : ℝ) 1, fm ≤ f y)
    (hhi : ∀ y ∈ Icc (0 : ℝ) 1, f y ≤ fp) (hc0 : c 0 = 0) (hcN : c N = 1)
    (hc : ∀ k < N, c k < c (k + 1)) {δ : ℝ} (hδ : ∀ k < N, c (k + 1) - c k ≤ δ)
    {ℓ h η : ℝ} (hℓ : 0 < ℓ) (hℓf : ℓ ≤ 1 / (2 * fp)) (hh : 0 ≤ h) (hhℓ : h ≤ ℓ)
    (hcfl : ∀ k < N, h ≤ ℓ ^ 2 * aucGridΔ f 2 c k)
    {ξ : ℕ → ℕ → ℝ} (hξ : ∀ m, ∀ k < N, |ξ m k| ≤ η)
    {b₀ : ℕ → ℝ} (hb₀ : ∀ k ≤ N, c k ≤ b₀ k ∧ b₀ k ≤ 1) :
    ∀ m : ℕ, ∀ k ≤ N,
      |gridIterP N (aucGridA f 2 c) (aucGridΔ f 2 c) c ℓ h ξ b₀ m k
          - generalEquilibrium (primitiveA f 2) (c k)|
        ≤ (1 - h * fm) ^ m + η / fm + fp / fm * δ := by
  obtain ⟨hN, hA, -, hΔ, hμ, hR, -, hAlow⟩ :=
    aucGrid_hyps (le_refl 2) hf hF1 hfm hlo hhi hc0 hcN hc
  obtain ⟨hfm1, hfp1⟩ := aucGrid_density_bounds_one hf hF1 hlo hhi
  have hfp : 0 < fp := lt_of_lt_of_le one_pos hfp1
  have hη : 0 ≤ η := (abs_nonneg _).trans (hξ 0 0 hN)
  have hcfl' : ∀ k < N, h * 1 ≤ ℓ ^ 2 * aucGridΔ f 2 c k := fun k hk => by
    rw [mul_one]; exact hcfl k hk
  have hℓ1 : ℓ * (2 * fp) ≤ 1 := (le_div_iff₀ (by positivity)).1 hℓf
  have hℓfm : ℓ * fm ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hfm1 hℓ.le]
  have hhfm : h * fm ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hhℓ hfm.le]
  have hAa : ∀ k < N, fm * (c N - c k) ≤ aucGridA f 2 c k := fun k hk => by
    have := hAlow k hk
    simpa using this
  have hb₀' : ∀ k ≤ N, c k ≤ b₀ k ∧ b₀ k ≤ c N := fun k hk => by rw [hcN]; exact hb₀ k hk
  have hrate := gridIterP_rate_linear hA hΔ hμ hℓ hh (R := 1) hR.le hhℓ hcfl' hξ hη hfm hAa
    hℓfm hhfm hb₀'
  have hℓf' : ℓ ≤ 1 / (2 * (((2 : ℕ) : ℝ) - 1) * fp) := by
    rw [show (((2 : ℕ) : ℝ) - 1) = 1 by norm_num, mul_one]
    exact hℓf
  have hacc := aucGrid_rest_accuracy (le_refl 2) hf hF1 hfm hlo hhi hc0 hcN hc hℓ.le hℓf' hδ
  intro m k hk
  have h1 := hrate m k hk
  have h2 := hacc k hk
  calc |gridIterP N (aucGridA f 2 c) (aucGridΔ f 2 c) c ℓ h ξ b₀ m k
        - generalEquilibrium (primitiveA f 2) (c k)|
      ≤ |gridIterP N (aucGridA f 2 c) (aucGridΔ f 2 c) c ℓ h ξ b₀ m k
          - gridRestP N (aucGridA f 2 c) (aucGridΔ f 2 c) c ℓ k|
        + |gridRestP N (aucGridA f 2 c) (aucGridΔ f 2 c) c ℓ k
          - generalEquilibrium (primitiveA f 2) (c k)| := abs_sub_le _ _ _
    _ ≤ ((1 - h * fm) ^ m * 1 + η / fm) + fp / fm * δ := add_le_add h1 h2
    _ = (1 - h * fm) ^ m + η / fm + fp / fm * δ := by ring

/-- **(c) Last iterate for `n ≥ 3` firms** (`p = n − 1 ≥ 2`, `a = fm^(n−1)`, `R = 1`).  For
`0 < ℓ ≤ 1/(2 (n−1) fp)`, `h ≥ 0` with the CFL condition `h ≤ ℓ`, `h ≤ ℓ² Δ k`, noise
`|ξ m k| ≤ η` and a feasible start `c k ≤ b₀ k ≤ 1`, on a grid of mesh `δ`:
`|b^m_k − β*(c k)| ≤ max ((2η/fm^(n−1))^(1/(n−1))) ((1 + (n−2)(fm^(n−1)/2) m h)^(−1/(n−2)))
  + (fp/fm) δ`. -/
theorem aucGrid_lastIterate_rpow (hn : 3 ≤ n) (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hfm : 0 < fm) (hlo : ∀ y ∈ Icc (0 : ℝ) 1, fm ≤ f y)
    (hhi : ∀ y ∈ Icc (0 : ℝ) 1, f y ≤ fp) (hc0 : c 0 = 0) (hcN : c N = 1)
    (hc : ∀ k < N, c k < c (k + 1)) {δ : ℝ} (hδ : ∀ k < N, c (k + 1) - c k ≤ δ)
    {ℓ h η : ℝ} (hℓ : 0 < ℓ) (hℓf : ℓ ≤ 1 / (2 * ((n : ℝ) - 1) * fp)) (hh : 0 ≤ h)
    (hhℓ : h ≤ ℓ) (hcfl : ∀ k < N, h ≤ ℓ ^ 2 * aucGridΔ f n c k)
    {ξ : ℕ → ℕ → ℝ} (hξ : ∀ m, ∀ k < N, |ξ m k| ≤ η)
    {b₀ : ℕ → ℝ} (hb₀ : ∀ k ≤ N, c k ≤ b₀ k ∧ b₀ k ≤ 1) :
    ∀ m : ℕ, ∀ k ≤ N,
      |gridIterP N (aucGridA f n c) (aucGridΔ f n c) c ℓ h ξ b₀ m k
          - generalEquilibrium (primitiveA f n) (c k)|
        ≤ max ((2 * η / fm ^ (n - 1)) ^ (1 / ((n : ℝ) - 1)))
            ((1 + ((n : ℝ) - 2) * (fm ^ (n - 1) / 2) * (m * h)) ^ (-1 / ((n : ℝ) - 2)))
          + fp / fm * δ := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨hN, hA, -, hΔ, hμ, hR, -, hAlow⟩ := aucGrid_hyps hn2 hf hF1 hfm hlo hhi hc0 hcN hc
  obtain ⟨hfm1, hfp1⟩ := aucGrid_density_bounds_one hf hF1 hlo hhi
  have hfp : 0 < fp := lt_of_lt_of_le one_pos hfp1
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hη : 0 ≤ η := (abs_nonneg _).trans (hξ 0 0 hN)
  have hcfl' : ∀ k < N, h * 1 ≤ ℓ ^ 2 * aucGridΔ f n c k := fun k hk => by
    rw [mul_one]; exact hcfl k hk
  have hK2 : 0 < 2 * ((n : ℝ) - 1) * fp := by
    have : 0 < (n : ℝ) - 1 := by linarith
    positivity
  have hℓ1 : ℓ * (2 * ((n : ℝ) - 1) * fp) ≤ 1 := (le_div_iff₀ hK2).1 hℓf
  have ha : 0 < fm ^ (n - 1) := pow_pos hfm _
  have ha1 : fm ^ (n - 1) ≤ 1 := pow_le_one₀ hfm.le hfm1
  have hp : (1 : ℝ) < (n : ℝ) - 1 := by linarith
  have hcast : ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    simp
  have hAa : ∀ k < N, fm ^ (n - 1) * (c N - c k) ^ ((n : ℝ) - 1) ≤ aucGridA f n c k :=
    fun k hk => by
      rw [hcast, Real.rpow_natCast]
      exact hAlow k hk
  have hℓa : ℓ * fm ^ (n - 1) * (1 : ℝ) ^ ((n : ℝ) - 1 - 1) ≤ 1 := by
    rw [Real.one_rpow, mul_one]
    have h1 : ℓ ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left ha1 hℓ.le]
  have hha : h * fm ^ (n - 1) * ((n : ℝ) - 1) * (1 : ℝ) ^ ((n : ℝ) - 1 - 1) ≤ 1 := by
    rw [Real.one_rpow, mul_one]
    have h1 : h * ((n : ℝ) - 1) * (2 * fp) ≤ 1 := by
      have : h * (2 * ((n : ℝ) - 1) * fp) ≤ ℓ * (2 * ((n : ℝ) - 1) * fp) :=
        mul_le_mul_of_nonneg_right hhℓ hK2.le
      nlinarith
    have h2 : h * ((n : ℝ) - 1) ≤ 1 := by nlinarith
    have h3 : 0 ≤ h * ((n : ℝ) - 1) := mul_nonneg hh (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left ha1 h3]
  have hb₀' : ∀ k ≤ N, c k ≤ b₀ k ∧ b₀ k ≤ c N := fun k hk => by rw [hcN]; exact hb₀ k hk
  have hrate := gridIterP_rate_rpow hA hΔ hμ hℓ hh (R := 1) hR.le hhℓ hcfl' hξ hη ha hp hAa hℓa
    hha hb₀'
  have hacc := aucGrid_rest_accuracy hn2 hf hF1 hfm hlo hhi hc0 hcN hc hℓ.le hℓf hδ
  have e1 : (n : ℝ) - 1 - 1 = (n : ℝ) - 2 := by ring
  intro m k hk
  have h1 := hrate m k hk
  rw [one_mul, Real.one_rpow, mul_one, e1] at h1
  have h2 := hacc k hk
  calc |gridIterP N (aucGridA f n c) (aucGridΔ f n c) c ℓ h ξ b₀ m k
        - generalEquilibrium (primitiveA f n) (c k)|
      ≤ |gridIterP N (aucGridA f n c) (aucGridΔ f n c) c ℓ h ξ b₀ m k
          - gridRestP N (aucGridA f n c) (aucGridΔ f n c) c ℓ k|
        + |gridRestP N (aucGridA f n c) (aucGridΔ f n c) c ℓ k
          - generalEquilibrium (primitiveA f n) (c k)| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add h1 h2

end Auction

/-! ### Non-vacuity -/

end MobiusPricingGames
