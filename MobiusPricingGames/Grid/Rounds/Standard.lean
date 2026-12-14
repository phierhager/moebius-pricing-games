/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Grid.Rounds.StandardGame

/-!
# Round complexity of projected grid learning in standard games
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set

/-! ### explicit rates for every `p ≥ 1` -/

/-- The bound of `gridIterP_rate_linear` (`p = 1`) and `gridIterP_rate_rpow` (`p > 1`) after
`m` rounds of step `h`. -/
noncomputable def gridRateBound (a p R η h : ℝ) (m : ℕ) : ℝ :=
  if p = 1 then (1 - h * a) ^ m * R + η / a
  else max ((2 * η / a) ^ (1 / p))
    (R * (1 + (p - 1) * (a / 2) * R ^ (p - 1) * (m * h)) ^ (-1 / (p - 1)))

section Rate

variable {N : ℕ} {A Δ μ : ℕ → ℝ} {ℓ h η : ℝ}

/-- **Explicit rates, for real `p ≥ 1`.**  If `A k ≥ a (μ N − μ k)^p` (`a > 0`, real `p ≥ 1`),
`ℓ a R^(p−1) ≤ 1`, `h a p R^(p−1) ≤ 1` and the CFL condition of the envelope theorem holds, then
`|b^m_k − r_k| ≤ gridRateBound a p R η h m`. -/
theorem gridIterP_rate (hA : ∀ k ≤ N, 0 ≤ A k) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ) (hh : 0 ≤ h) {R : ℝ} (hR : μ N - μ 0 ≤ R)
    (hhℓ : h ≤ ℓ) (hcfl : ∀ k < N, h * R ≤ ℓ ^ 2 * Δ k)
    {ξ : ℕ → ℕ → ℝ} (hξ : ∀ m, ∀ k < N, |ξ m k| ≤ η) (hη : 0 ≤ η)
    {a p : ℝ} (ha : 0 < a) (hp : 1 ≤ p) (hAa : ∀ k < N, a * (μ N - μ k) ^ p ≤ A k)
    (hℓa : ℓ * a * R ^ (p - 1) ≤ 1) (hha : h * a * p * R ^ (p - 1) ≤ 1)
    {b₀ : ℕ → ℝ} (hb₀ : ∀ k ≤ N, μ k ≤ b₀ k ∧ b₀ k ≤ μ N) :
    ∀ m : ℕ, ∀ k ≤ N, |gridIterP N A Δ μ ℓ h ξ b₀ m k - gridRestP N A Δ μ ℓ k|
      ≤ gridRateBound a p R η h m := by
  intro m k hk
  unfold gridRateBound
  split_ifs with hp1
  · subst hp1
    simp only [sub_self, Real.rpow_zero, mul_one, Real.rpow_one] at hℓa hha hAa
    exact gridIterP_rate_linear hA hΔ hμ hℓ hh hR hhℓ hcfl hξ hη ha hAa hℓa hha hb₀ m k hk
  · exact gridIterP_rate_rpow hA hΔ hμ hℓ hh hR hhℓ hcfl hξ hη ha (lt_of_le_of_ne hp (Ne.symm hp1))
      hAa hℓa hha hb₀ m k hk

end Rate

/-! ### The CFL step -/

/-- **The CFL step.**  If every cell weight is at least `d > 0`, the step
`h = min ℓ₀ (ℓ₀² d/R)` (`R > 0`) is positive and satisfies `h ≤ ℓ₀` and `h R ≤ ℓ₀² Δ k`. -/
theorem cfl_min_step {N : ℕ} {Δ : ℕ → ℝ} {ℓ₀ d R : ℝ} (hℓ₀ : 0 < ℓ₀) (hd : 0 < d) (hR : 0 < R)
    (hdΔ : ∀ k < N, d ≤ Δ k) :
    0 < min ℓ₀ (ℓ₀ ^ 2 * d / R) ∧ min ℓ₀ (ℓ₀ ^ 2 * d / R) ≤ ℓ₀ ∧
      ∀ k < N, min ℓ₀ (ℓ₀ ^ 2 * d / R) * R ≤ ℓ₀ ^ 2 * Δ k := by
  refine ⟨lt_min hℓ₀ (by positivity), min_le_left _ _, fun k hk => ?_⟩
  calc min ℓ₀ (ℓ₀ ^ 2 * d / R) * R ≤ ℓ₀ ^ 2 * d / R * R :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le
    _ = ℓ₀ ^ 2 * d := by field_simp
    _ ≤ ℓ₀ ^ 2 * Δ k := mul_le_mul_of_nonneg_left (hdΔ k hk) (sq_nonneg _)

/-- `1 / min x y = max (1/x) (1/y)` for `x, y > 0`. -/
theorem one_div_min_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 / min x y = max (1 / x) (1 / y) := by
  rcases le_total x y with hxy | hxy
  · rw [min_eq_left hxy, max_eq_left (one_div_le_one_div_of_le hx hxy)]
  · rw [min_eq_right hxy, max_eq_right (one_div_le_one_div_of_le hy hxy)]

/-! ### The complexity theorem -/

/-- **Round complexity in standard games.**  Let `G` be standard, with an `L`-Lipschitz
anchor, `B c ∫_c^1 A ≤ K A(c)²` on `[0,1)`, `μ − 2ℓ₀X` nondecreasing (`ℓ₀ > 0`) and
`A ≥ a w^p` on `[0,1)` (`a > 0`, real `p ≥ 1`), and let `R ≥ R_G`.  Run projected, floored,
noisy gradient play with floor `ℓ₀` on a grid of mesh `≤ δ`, with a step `h` satisfying the CFL
condition `h ≤ ℓ₀`, `h R ≤ ℓ₀² Δ k`, the side conditions `ℓ₀ a R^(p−1) ≤ 1`,
`h a p R^(p−1) ≤ 1`, noise `|ξ| ≤ η` and a feasible start.  Then for every round `m`,
`|β^m_i − β*(c i)| ≤ L max 1 K δ + gridRateBound a p R η h m` at every grid point. -/
theorem standard_rounds (G : PricingGame) (hG : G.IsStandard) {L K : ℝ} (hL : 0 ≤ L)
    (hμL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |G.μ x - G.μ y| ≤ L * |x - y|)
    (hBK : ∀ x ∈ Ico (0 : ℝ) 1, G.B x * ∫ t in x..1, G.A t ≤ K * G.A x ^ 2)
    {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) (hsort : MonotoneOn (fun x ↦ G.μ x - 2 * ℓ₀ * G.X x) (Icc 0 1))
    {a p R : ℝ} (ha : 0 < a) (hp : 1 ≤ p) (hAa : ∀ x ∈ Ico (0 : ℝ) 1, a * G.w x ^ p ≤ G.A x)
    (hR : G.R ≤ R) (hℓa : ℓ₀ * a * R ^ (p - 1) ≤ 1)
    {N : ℕ} {c : ℕ → ℝ} (hc0 : c 0 = 0) (hcN : c N = 1) (hc : ∀ k < N, c k < c (k + 1))
    {δ : ℝ} (hmesh : ∀ k < N, c (k + 1) - c k ≤ δ)
    {h : ℝ} (hh : 0 ≤ h) (hhℓ : h ≤ ℓ₀) (hcfl : ∀ k < N, h * R ≤ ℓ₀ ^ 2 * G.gridΔ c k)
    (hha : h * a * p * R ^ (p - 1) ≤ 1)
    {η : ℝ} {ξ : ℕ → ℕ → ℝ} (hξ : ∀ m, ∀ k < N, |ξ m k| ≤ η)
    {b₀ : ℕ → ℝ} (hb₀ : ∀ k ≤ N, G.μ (c k) ≤ b₀ k ∧ b₀ k ≤ G.μ 1) :
    ∀ m : ℕ, ∀ i ≤ N,
      |gridIterP N (G.gridA c) (G.gridΔ c) (G.gridμ c) ℓ₀ h ξ b₀ m i - G.rest (c i)|
        ≤ L * max 1 K * δ + gridRateBound a p R η h m := by
  have hA := G.gridA_nonneg hc0 hcN hc
  have hΔ := G.gridΔ_pos hc0 hcN hc
  have hμ := G.gridμ_mono hc0 hcN hc
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [hc0] at hcN
      exact absurd hcN zero_ne_one
    · exact hN
  have hη : 0 ≤ η := (abs_nonneg _).trans (hξ 0 0 hN)
  have hb₀' : ∀ k ≤ N, G.gridμ c k ≤ b₀ k ∧ b₀ k ≤ G.gridμ c N := by
    rw [G.gridμ_top hcN]
    exact hb₀
  have hAa' : ∀ k < N, a * (G.gridμ c N - G.gridμ c k) ^ p ≤ G.gridA c k := by
    intro k hk
    rw [G.gridμ_top hcN]
    exact hAa (c k) (grid_mem_Ico hc0 hcN hc hk)
  have hrate := gridIterP_rate hA hΔ hμ hℓ₀ hh ((G.gridμ_range hc0 hcN).le.trans hR) hhℓ hcfl
    hξ hη ha hp hAa' hℓa hha hb₀'
  have hfloor := standard_gridRestP_floor_eq G hG hsort hc0 hcN hc
  have hcons := G.gridRest_error_lipschitz hG hL hμL hBK hc0 hcN hc hmesh
  intro m i hi
  have h1 := hrate m i hi
  rw [hfloor i hi] at h1
  have h2 := hcons i hi
  calc |gridIterP N (G.gridA c) (G.gridΔ c) (G.gridμ c) ℓ₀ h ξ b₀ m i - G.rest (c i)|
      ≤ |gridIterP N (G.gridA c) (G.gridΔ c) (G.gridμ c) ℓ₀ h ξ b₀ m i
          - gridRestP N (G.gridA c) (G.gridΔ c) (G.gridμ c) 0 i|
        + |gridRestP N (G.gridA c) (G.gridΔ c) (G.gridμ c) 0 i - G.rest (c i)| :=
        abs_sub_le _ _ _
    _ ≤ gridRateBound a p R η h m + L * max 1 K * δ := add_le_add h1 h2
    _ = L * max 1 K * δ + gridRateBound a p R η h m := add_comm _ _

/-! ### Target accuracy -/

/-- The learning time `T(ε)` after which the transient is at most `ε/3`:
`((3R/ε)^(p−1) − 1)/((p−1)(a/2)R^(p−1))` for `p > 1` and `log(3R/ε)/a` for `p = 1`. -/
noncomputable def targetTime (a p R ε : ℝ) : ℝ :=
  if p = 1 then Real.log (3 * R / ε) / a
  else ((3 * R / ε) ^ (p - 1) - 1) / ((p - 1) * (a / 2) * R ^ (p - 1))

/-- The admissible noise level: `(a/2)(ε/3)^p` for `p > 1` and `aε/3` for `p = 1`. -/
noncomputable def targetNoise (a p ε : ℝ) : ℝ :=
  if p = 1 then a * ε / 3 else a / 2 * (ε / 3) ^ p

/-- **Target accuracy of the learning error.**  If `η ≤ targetNoise a p ε` and
`m h ≥ targetTime a p R ε`, then `gridRateBound a p R η h m ≤ 2ε/3` (for `p = 1` each of the
two terms is at most `ε/3`; for `p > 1` both entries of the maximum are). -/
theorem gridRateBound_le_target {a p R ε η h : ℝ} {m : ℕ} (ha : 0 < a) (hp : 1 ≤ p)
    (hR : 0 ≤ R) (hε : 0 < ε) (hη : 0 ≤ η) (hηε : η ≤ targetNoise a p ε)
    (hha : h * a * p * R ^ (p - 1) ≤ 1) (hT : targetTime a p R ε ≤ m * h) :
    gridRateBound a p R η h m ≤ 2 * ε / 3 := by
  unfold gridRateBound
  unfold targetTime at hT
  unfold targetNoise at hηε
  split_ifs at hT hηε ⊢ with hp1
  · -- `p = 1`
    subst hp1
    simp only [sub_self, Real.rpow_zero, mul_one] at hha
    have hq0 : 0 ≤ 1 - h * a := by linarith
    have hnoise : η / a ≤ ε / 3 := by
      rw [div_le_iff₀ ha]
      linarith
    have htrans : (1 - h * a) ^ m * R ≤ ε / 3 := by
      rcases hR.eq_or_lt with hR0 | hRpos
      · rw [← hR0, mul_zero]
        positivity
      have h1 : (1 - h * a) ^ m ≤ Real.exp (m * -(h * a)) := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ hq0 (by linarith [Real.add_one_le_exp (-(h * a))]) m
      have h2 : Real.log (3 * R / ε) ≤ m * (h * a) := by
        rw [div_le_iff₀ ha] at hT
        linarith
      have h3 : Real.exp (m * -(h * a)) ≤ ε / (3 * R) := by
        rw [show (m : ℝ) * -(h * a) = -(m * (h * a)) by ring]
        calc Real.exp (-(m * (h * a))) ≤ Real.exp (-Real.log (3 * R / ε)) :=
              Real.exp_le_exp.2 (by linarith)
          _ = ε / (3 * R) := by
              rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      have h4 := mul_le_mul_of_nonneg_right (h1.trans h3) hRpos.le
      rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hRpos.ne'] at h4
    linarith
  · -- `p > 1`
    have hp' : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
    have hp0 : 0 < p := by linarith
    have hnoise : (2 * η / a) ^ (1 / p) ≤ ε / 3 := by
      have h1 : 2 * η / a ≤ (ε / 3) ^ p := by
        rw [div_le_iff₀ ha]
        linarith
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / p)
      rw [one_div, Real.rpow_rpow_inv (by positivity) hp0.ne'] at h2
      rwa [one_div]
    have htrans : R * (1 + (p - 1) * (a / 2) * R ^ (p - 1) * (m * h)) ^ (-1 / (p - 1))
        ≤ ε / 3 := by
      rcases hR.eq_or_lt with hR0 | hRpos
      · rw [← hR0, zero_mul]
        positivity
      have hRp : 0 < R ^ (p - 1) := Real.rpow_pos_of_pos hRpos _
      have hden : 0 < (p - 1) * (a / 2) * R ^ (p - 1) := by
        have : 0 < p - 1 := by linarith
        positivity
      have hZ : 0 < (3 * R / ε) ^ (p - 1) := Real.rpow_pos_of_pos (by positivity) _
      have hY : (3 * R / ε) ^ (p - 1) ≤ 1 + (p - 1) * (a / 2) * R ^ (p - 1) * (m * h) := by
        rw [div_le_iff₀ hden] at hT
        linarith
      have hexp : -1 / (p - 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)
      have h1 := Real.rpow_le_rpow_of_nonpos hZ hY hexp
      have h2 : ((3 * R / ε) ^ (p - 1)) ^ (-1 / (p - 1)) = ε / (3 * R) := by
        rw [← Real.rpow_mul (by positivity)]
        have : (p - 1) * (-1 / (p - 1)) = -1 := by
          field_simp
        rw [this, Real.rpow_neg_one, inv_div]
      rw [h2] at h1
      calc R * (1 + (p - 1) * (a / 2) * R ^ (p - 1) * (m * h)) ^ (-1 / (p - 1))
          ≤ R * (ε / (3 * R)) := mul_le_mul_of_nonneg_left h1 hRpos.le
        _ = ε / 3 := by field_simp
    have := max_le hnoise htrans
    linarith

/-- **Target accuracy.**  Under the hypotheses of `standard_rounds`, with a step `h > 0`, if
`L max 1 K δ ≤ ε/3` and `η ≤ targetNoise a p ε`, then after `⌈targetTime a p R ε / h⌉₊`
rounds the error is at most `ε` at every grid point. -/
theorem standard_rounds_target (G : PricingGame) (hG : G.IsStandard) {L K : ℝ} (hL : 0 ≤ L)
    (hμL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |G.μ x - G.μ y| ≤ L * |x - y|)
    (hBK : ∀ x ∈ Ico (0 : ℝ) 1, G.B x * ∫ t in x..1, G.A t ≤ K * G.A x ^ 2)
    {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) (hsort : MonotoneOn (fun x ↦ G.μ x - 2 * ℓ₀ * G.X x) (Icc 0 1))
    {a p R : ℝ} (ha : 0 < a) (hp : 1 ≤ p) (hAa : ∀ x ∈ Ico (0 : ℝ) 1, a * G.w x ^ p ≤ G.A x)
    (hR : G.R ≤ R) (hℓa : ℓ₀ * a * R ^ (p - 1) ≤ 1)
    {N : ℕ} {c : ℕ → ℝ} (hc0 : c 0 = 0) (hcN : c N = 1) (hc : ∀ k < N, c k < c (k + 1))
    {δ : ℝ} (hmesh : ∀ k < N, c (k + 1) - c k ≤ δ)
    {h : ℝ} (hh : 0 < h) (hhℓ : h ≤ ℓ₀) (hcfl : ∀ k < N, h * R ≤ ℓ₀ ^ 2 * G.gridΔ c k)
    (hha : h * a * p * R ^ (p - 1) ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (hdisc : L * max 1 K * δ ≤ ε / 3)
    {η : ℝ} (hηε : η ≤ targetNoise a p ε) {ξ : ℕ → ℕ → ℝ} (hξ : ∀ m, ∀ k < N, |ξ m k| ≤ η)
    {b₀ : ℕ → ℝ} (hb₀ : ∀ k ≤ N, G.μ (c k) ≤ b₀ k ∧ b₀ k ≤ G.μ 1) :
    ∀ m : ℕ, ⌈targetTime a p R ε / h⌉₊ ≤ m → ∀ i ≤ N,
      |gridIterP N (G.gridA c) (G.gridΔ c) (G.gridμ c) ℓ₀ h ξ b₀ m i - G.rest (c i)| ≤ ε := by
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [hc0] at hcN
      exact absurd hcN zero_ne_one
    · exact hN
  have hη : 0 ≤ η := (abs_nonneg _).trans (hξ 0 0 hN)
  have hR0 : 0 ≤ R := G.R_nonneg.trans hR
  intro m hm i hi
  have hT : targetTime a p R ε ≤ m * h := by
    have := (Nat.ceil_le.1 hm)
    rwa [div_le_iff₀ hh] at this
  have h1 := standard_rounds G hG hL hμL hBK hℓ₀ hsort ha hp hAa hR hℓa hc0 hcN hc hmesh hh.le
    hhℓ hcfl hha hξ hb₀ m i hi
  have h2 := gridRateBound_le_target ha hp hR0 hε hη hηε hha hT
  linarith

end MobiusPricingGames
