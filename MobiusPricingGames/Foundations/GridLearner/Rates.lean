/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.GridLearner.Basic
import MobiusPricingGames.Foundations.Quantile.Rates

/-!
# The grid learner: rates uniform in the grid, accuracy of the rest point
-/

namespace MobiusPricingGames.Foundations

open Set

/-! ### The quantile grid -/

section QuantGrid

variable {p N : ℕ} {q : ℕ → ℝ}

/-- `1 − X(y) = (1 − y)^p`: the win probability of a type at quantile `y`. -/
theorem one_sub_quantX (p : ℕ) (y : ℝ) : 1 - quantX p y = (1 - y) ^ p := by
  unfold quantX
  ring

/-- The grid values lie in `[0,1]`. -/
theorem quantGrid_mem (hq0 : q 0 = 0) (hqN : q N = 1) (hq : ∀ k < N, q k < q (k+1)) {k : ℕ}
    (hk : k ≤ N) : q k ∈ Icc (0:ℝ) 1 := by
  refine ⟨?_, grid_x_le_one hq hqN hk⟩
  have := grid_telescope_le (f := fun _ => (0:ℝ)) (g := q) (j := 0) (k := k)
    (fun i _ hi => by have := hq i (by omega); simp only [sub_self]; linarith) (Nat.zero_le k)
  simp only [sub_self, hq0] at this
  linarith

/-- The top grid value is `x N = X(1) = 1`. -/
theorem quantGrid_xN (hp : 1 ≤ p) (hqN : q N = 1) : quantX p (q N) = 1 := by
  rw [hqN]
  exact quantX_one hp

/-- The loss-probability grid is strictly increasing: `x (k+1) − x k > 0`. -/
theorem quantGrid_dx_pos (hp : 1 ≤ p) (hq0 : q 0 = 0) (hqN : q N = 1)
    (hq : ∀ k < N, q k < q (k+1)) {k : ℕ} (hk : k < N) :
    0 < quantX p (q (k+1)) - quantX p (q k) := by
  have h1 := quantGrid_mem hq0 hqN hq (Nat.succ_le_of_lt hk)
  have h2 := hq k hk
  have : (1 - q (k+1)) ^ p < (1 - q k) ^ p :=
    pow_lt_pow_left₀ (by linarith) (by linarith [h1.2]) (by omega)
  unfold quantX
  linarith

end QuantGrid

/-! ### Convexity of the rate barrier in time, concavity in the cost -/

/-! ### The rest point on the quantile grid -/

/-! ### Grid congruence in the anchor -/

section Congr

variable {N : ℕ} {x μ₁ μ₂ : ℕ → ℝ} {ℓ h : ℝ}

/-- The rest point only reads the anchor on `[0, N]`. -/
theorem gridEq_congr (hμ : ∀ k ≤ N, μ₁ k = μ₂ k) : ∀ k ≤ N, gridEq N x μ₁ k = gridEq N x μ₂ k :=
  grid_down_induction (by rw [gridEq_top, gridEq_top, hμ N le_rfl]) fun k hk ih ↦ by
    rw [gridEq_of_lt hk, gridEq_of_lt hk, ih, hμ k hk.le]

end Congr

/-! ### Rate barriers -/

/-! ### Rates on the quantile grid -/

section QuantDecay

variable {p N : ℕ} {q : ℕ → ℝ} {μ : ℝ → ℝ} {m M Γ ℓ h K : ℝ} {b₀ : ℕ → ℝ}

/-- `m ≤ M` for two-sided chord bounds of `μ` on `[0,1]`. -/
theorem chord_lower_le_upper
    (hμm : ∀ s' s : ℝ, 0 ≤ s' → s' ≤ s → s ≤ 1 → m * (s - s') ≤ μ s - μ s')
    (hμM : ∀ s' s : ℝ, 0 ≤ s' → s' ≤ s → s ≤ 1 → μ s - μ s' ≤ M * (s - s')) : m ≤ M := by
  have h1 := hμm 0 1 le_rfl zero_le_one le_rfl
  have h2 := hμM 0 1 le_rfl zero_le_one le_rfl
  linarith

end QuantDecay

/-! ### Accuracy of the rest point -/

section Accuracy

variable {p N : ℕ} {q : ℕ → ℝ} {μ : ℝ → ℝ} {m M η : ℝ}

/-- `A(y) b*(y) = ∫_y^1 B μ` on `y ≤ 1` (both sides vanish at `y = 1`). -/
theorem quantA_mul_quantEq (hp : 1 ≤ p) {y : ℝ} (hy : y ≤ 1) :
    quantA p y * quantEq p μ y = ∫ s in y..1, quantB p s * μ (costClamp s) := by
  rcases hy.lt_or_eq with hy1 | rfl
  · rw [quantEq_of_lt hy1, mul_div_cancel₀ _ (quantA_pos hy1).ne']
  · rw [intervalIntegral.integral_same, quantA, sub_self, zero_pow (by omega), zero_mul]

/-- **Accuracy of the rest point**: on a quantile grid of mesh `η`, the rest point
of the learner is within `M η` of the continuous quantile equilibrium,
`|b*_k − b*(q k)| ≤ M η` for every `k ≤ N` (first order in the mesh).  Only the chord bounds
`0 ≤ m ≤ μ′ ≤ M` and continuity of `μ` are used. -/
theorem grid_eq_accuracy (hp : 1 ≤ p) (hq0 : q 0 = 0) (hqN : q N = 1)
    (hq : ∀ k < N, q k < q (k+1)) (hμc : ContinuousOn μ (Icc 0 1)) (hm : 0 ≤ m)
    (hμm : ∀ s' s : ℝ, 0 ≤ s' → s' ≤ s → s ≤ 1 → m * (s - s') ≤ μ s - μ s')
    (hμM : ∀ s' s : ℝ, 0 ≤ s' → s' ≤ s → s ≤ 1 → μ s - μ s' ≤ M * (s - s'))
    (hη : ∀ k < N, q (k+1) - q k ≤ η) :
    ∀ k ≤ N, |gridEq N (fun k ↦ quantX p (q k)) (fun k ↦ μ (q k)) k - quantEq p μ (q k)|
      ≤ M * η := by
  have hM0 : 0 ≤ M := hm.trans (chord_lower_le_upper hμm hμM)
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [hq0] at hqN
      exact absurd hqN zero_ne_one
    · exact hN
  have hη0 : 0 ≤ η := by linarith [hq 0 hN, hη 0 hN]
  have hx : ∀ k < N, quantX p (q k) < quantX p (q (k+1)) := fun k hk ↦
    sub_pos.1 (quantGrid_dx_pos hp hq0 hqN hq hk)
  have hxN := quantGrid_xN hp hqN
  refine grid_down_induction ?_ fun k hk ih ↦ ?_
  · rw [gridEq_top, hqN, quantEq_one, sub_self, abs_zero]
    exact mul_nonneg hM0 hη0
  have hqk := quantGrid_mem hq0 hqN hq hk.le
  have hqk1 := quantGrid_mem hq0 hqN hq (Nat.succ_le_of_lt hk)
  have hlt := hq k hk
  have hg : Continuous fun s ↦ quantB p s * μ (costClamp s) := continuous_quantEq_integrand hμc
  -- the continuous equilibrium satisfies the cell balance with the integral `I`
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := MeasureTheory.volume) (q k) (q (k+1)))
    (hg.intervalIntegrable (μ := MeasureTheory.volume) (q (k+1)) 1)
  have hβk := quantA_mul_quantEq (μ := μ) hp hqk.2
  have hβk1 := quantA_mul_quantEq (μ := μ) hp hqk1.2
  have hB : ∫ s in q k..q (k+1), quantB p s = quantX p (q (k+1)) - quantX p (q k) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_quantX p s)
      ((continuous_quantB p).intervalIntegrable _ _)
  have hmemS : ∀ s ∈ Icc (q k) (q (k+1)), s ∈ Icc (0:ℝ) 1 := fun s hs ↦
    ⟨hqk.1.trans hs.1, hs.2.trans hqk1.2⟩
  have hIlo : (∫ s in q k..q (k+1), quantB p s) * μ (q k)
      ≤ ∫ s in q k..q (k+1), quantB p s * μ (costClamp s) := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on hlt.le
      (((continuous_quantB p).mul continuous_const).intervalIntegrable _ _)
      (hg.intervalIntegrable _ _) fun s hs ↦ ?_
    rw [costClamp_eq_self (hmemS s hs)]
    have h1 := hμm (q k) s hqk.1 hs.1 (hmemS s hs).2
    have h2 : 0 ≤ m * (s - q k) := mul_nonneg hm (sub_nonneg.2 hs.1)
    exact mul_le_mul_of_nonneg_left (by linarith) (quantB_nonneg (hmemS s hs).2)
  have hIhi : ∫ s in q k..q (k+1), quantB p s * μ (costClamp s)
      ≤ (∫ s in q k..q (k+1), quantB p s) * (μ (q k) + M * (q (k+1) - q k)) := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on hlt.le (hg.intervalIntegrable _ _)
      (((continuous_quantB p).mul continuous_const).intervalIntegrable _ _) fun s hs ↦ ?_
    rw [costClamp_eq_self (hmemS s hs)]
    have h1 := hμM (q k) s hqk.1 hs.1 (hmemS s hs).2
    have h2 : M * (s - q k) ≤ M * (q (k+1) - q k) :=
      mul_le_mul_of_nonneg_left (by linarith [hs.2]) hM0
    exact mul_le_mul_of_nonneg_left (by linarith) (quantB_nonneg (hmemS s hs).2)
  -- the continuous equilibrium is non-decreasing with slope at most `M` (mean value theorem)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (quantEq p μ) (quantEqSlope p μ) hlt
    ((quantEq_continuousOn hp hμc).mono (Icc_subset_Icc hqk.1 hqk1.2))
    (fun s hs ↦ quantEq_hasDerivAt hp hμc ⟨hqk.1.trans hs.1.le, hs.2.trans_le hqk1.2⟩)
  have hsm := quantEqSlope_mem hp hμc hμm hμM ξ
    ⟨hqk.1.trans hξ.1.le, hξ.2.trans_le hqk1.2⟩
  have hp1 : (0:ℝ) < (p : ℝ) + 1 := by positivity
  have hs0 : 0 ≤ quantEqSlope p μ ξ :=
    le_trans (div_nonneg (mul_nonneg (Nat.cast_nonneg p) hm) hp1.le) hsm.1
  have hsM : quantEqSlope p μ ξ ≤ M := by
    refine hsm.2.trans ?_
    rw [div_le_iff₀ hp1]
    nlinarith
  rw [eq_div_iff (by linarith)] at hslope
  -- the discrete recursion
  have hrec := gridEq_rec (x := fun k ↦ quantX p (q k)) (μ := fun k ↦ μ (q k)) hx hxN hk
  have hA0 : quantA p (q k) = 1 - quantX p (q k) := by rw [one_sub_quantX]; rfl
  have hA1 : quantA p (q (k+1)) = 1 - quantX p (q (k+1)) := by rw [one_sub_quantX]; rfl
  have hApos : 0 < 1 - quantX p (q k) := grid_A_pos hx hxN hk
  have hΔ := quantGrid_dx_pos hp hq0 hqN hq hk
  have hηk := hη k hk
  have hA1' : 1 - quantX p (q (k+1))
      = (1 - quantX p (q k)) - (quantX p (q (k+1)) - quantX p (q k)) := by ring
  rw [hA0] at hβk
  rw [hA1, hA1'] at hβk1
  rw [hB] at hIlo hIhi
  generalize ∫ s in q k..q (k+1), quantB p s * μ (costClamp s) = I at *
  generalize ∫ s in q (k+1)..1, quantB p s * μ (costClamp s) = I1 at *
  generalize ∫ s in q k..1, quantB p s * μ (costClamp s) = I0 at *
  generalize quantEq p μ (q k) = β0 at *
  generalize quantEq p μ (q (k+1)) = β1 at *
  generalize gridEq N (fun k ↦ quantX p (q k)) (fun k ↦ μ (q k)) k = e0 at *
  generalize gridEq N (fun k ↦ quantX p (q k)) (fun k ↦ μ (q k)) (k+1) = e1 at *
  generalize 1 - quantX p (q k) = A at *
  generalize quantX p (q (k+1)) - quantX p (q k) = Δ at *
  -- the error recursion `(A + Δ) ε_k = A ε_{k+1} − τ_k`
  have hkey : (A + Δ) * (e0 - β0)
      = A * (e1 - β1) - (I - Δ * μ (q k) - Δ * (β1 - β0)) := by
    linear_combination (-1) * hrec - hβk + hβk1 + hadj
  have hdq : 0 ≤ q (k+1) - q k := by linarith
  have hβ0 : 0 ≤ β1 - β0 := by rw [← hslope]; exact mul_nonneg hs0 hdq
  have hβM : β1 - β0 ≤ M * (q (k+1) - q k) := by
    rw [← hslope]; exact mul_le_mul_of_nonneg_right hsM hdq
  have hΔβ : Δ * (β1 - β0) ≤ Δ * (M * (q (k+1) - q k)) := mul_le_mul_of_nonneg_left hβM hΔ.le
  have hΔβ0 : 0 ≤ Δ * (β1 - β0) := mul_nonneg hΔ.le hβ0
  have hMη : Δ * (M * (q (k+1) - q k)) ≤ Δ * (M * η) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hηk hM0) hΔ.le
  obtain ⟨ih1, ih2⟩ := abs_le.1 ih
  have hA1 := mul_le_mul_of_nonneg_left ih2 hApos.le
  have hA2 := mul_le_mul_of_nonneg_left ih1 hApos.le
  have hpos : 0 < A + Δ := by linarith
  rw [abs_le]
  constructor
  · refine le_of_mul_le_mul_left ?_ hpos
    nlinarith
  · refine le_of_mul_le_mul_left ?_ hpos
    nlinarith

end Accuracy

/-! ### The discrete main theorem -/

/-! ### The discrete main theorem for a cost distribution -/

section CDF

variable {p N : ℕ} {c : ℕ → ℝ} {f F : ℝ → ℝ} {fm fp Γ ℓ h K η : ℝ} {b₀ : ℕ → ℝ}

/-- **The quantile function of a cost distribution with a density in `[fm, fp]`.**  For a
continuous density `f` on `[0,1]` with `∫₀¹ f = 1` and `0 < fm ≤ f ≤ fp`, and `F = 1 − S` on
`[0,1]`: `F(0) = 0`, `F(1) = 1`, `F` is strictly increasing on `[0,1]`, and `μ = F⁻¹` is
continuous on `[0,1]`, inverts `F` there and satisfies the chord bounds
`(s − s′)/fp ≤ μ s − μ s′ ≤ (s − s′)/fm`. -/
theorem cdf_extDensity_quantile (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0:ℝ)..1, f x = 1) (hfm : 0 < fm) (hlo : ∀ y ∈ Icc (0:ℝ) 1, fm ≤ f y)
    (hhi : ∀ y ∈ Icc (0:ℝ) 1, f y ≤ fp)
    (hF : ∀ y ∈ Icc (0:ℝ) 1, F y = 1 - costSurvival (extDensity f) y) :
    F 0 = 0 ∧ F 1 = 1 ∧ StrictMonoOn F (Icc 0 1) ∧ 0 < fp ∧
      ContinuousOn (costQuantile F) (Icc 0 1) ∧
      (∀ y ∈ Icc (0:ℝ) 1, costQuantile F (F y) = y) ∧
      (∀ s' s : ℝ, 0 ≤ s' → s' ≤ s → s ≤ 1 →
        1 / fp * (s - s') ≤ costQuantile F s - costQuantile F s') ∧
      (∀ s' s : ℝ, 0 ≤ s' → s' ≤ s → s ≤ 1 →
        costQuantile F s - costQuantile F s' ≤ 1 / fm * (s - s')) := by
  have hS0 : costSurvival (extDensity f) 0 = 1 := by simp [costSurvival]
  have hS1 : costSurvival (extDensity f) 1 = 0 := by
    rw [costSurvival, integral_extDensity hF1, sub_self]
  have hF0 : F 0 = 0 := by rw [hF 0 ⟨le_rfl, zero_le_one⟩, hS0, sub_self]
  have hF1' : F 1 = 1 := by rw [hF 1 ⟨zero_le_one, le_rfl⟩, hS1, sub_zero]
  have hchord : ∀ c' c : ℝ, 0 ≤ c' → c' ≤ c → c ≤ 1 →
      fm * (c - c') ≤ F c - F c' ∧ F c - F c' ≤ fp * (c - c') := by
    intro c' c h0 h h1
    rw [hF c ⟨h0.trans h, h1⟩, hF c' ⟨h0, h.trans h1⟩]
    exact cdf_extDensity_chord hf hlo hhi h
  have hFsm : StrictMonoOn F (Icc 0 1) := by
    intro a ha b hb hab
    have := (hchord a b ha.1 hab.le hb.2).1
    have := mul_pos hfm (sub_pos.mpr hab)
    linarith
  have hFlip : ∀ c' c : ℝ, 0 ≤ c' → c' ≤ c → c ≤ 1 → F c - F c' ≤ fp * (c - c') :=
    fun c' c h0 h h1 ↦ (hchord c' c h0 h h1).2
  have hfp : 0 < fp := lt_of_lt_of_le one_pos (one_le_of_cdf_lipschitz hF0 hF1' hFlip)
  obtain ⟨hμc, hFμ, hμF, hμmem, hμchord⟩ := costQuantile_spec hFsm hF0 hF1' hFlip
  refine ⟨hF0, hF1', hFsm, hfp, hμc, hμF, fun s' s h0 h h1 ↦ ?_, fun s' s h0 h h1 ↦ ?_⟩
  · rw [one_div_mul_eq_div]
    exact hμchord s' s h0 h h1
  · have hs' : s' ∈ Icc (0:ℝ) 1 := ⟨h0, h.trans h1⟩
    have hs : s ∈ Icc (0:ℝ) 1 := ⟨h0.trans h, h1⟩
    have hle : costQuantile F s' ≤ costQuantile F s := by
      have := hμchord s' s h0 h h1
      have : 0 ≤ (s - s') / fp := div_nonneg (sub_nonneg.mpr h) hfp.le
      linarith
    have hlow := (hchord _ _ (hμmem s' hs').1 hle (hμmem s hs).2).1
    rw [hFμ s hs, hFμ s' hs'] at hlow
    rw [one_div_mul_eq_div, le_div_iff₀ hfm]
    linarith

end CDF

/-! ### Non-vacuity: uniform costs on the quantile-uniform grid -/

end MobiusPricingGames.Foundations
