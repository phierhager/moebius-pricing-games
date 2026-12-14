/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib

/-!
# The decay profile, the rate barrier and the sharpness barrier
-/

namespace MobiusPricingGames.Foundations

open Real Set

/-- The sharpness sub-barrier `ψ(t,c) = k (1−c) exp(−C t (1−c)^{p−1})`. -/
noncomputable def sharpBarrier (p : ℕ) (k C t c : ℝ) : ℝ :=
  k * (1 - c) * Real.exp (-(C * t * (1 - c) ^ (p - 1)))

/-! ### Auxiliary algebra -/

private theorem pred_cast_nonneg {p : ℕ} (hp : 1 ≤ p) : (0:ℝ) ≤ (p : ℝ) - 1 := by
  have : (1:ℝ) ≤ p := by exact_mod_cast hp
  linarith

private theorem pred_cast_pos {p : ℕ} (hp : 2 ≤ p) : (0:ℝ) < (p : ℝ) - 1 := by
  have : (2:ℝ) ≤ p := by exact_mod_cast hp
  linarith

private theorem cast_pred_eq {p : ℕ} (hp : 1 ≤ p) : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
  rw [Nat.cast_sub hp, Nat.cast_one]

/-- `x · ((p−1) x^{p−2}) = (p−1) x^{p−1}` (with natural-number subtraction, `p ≥ 1`): the factor
produced by differentiating `(1−c)^{p−1}`. -/
private theorem mul_pred_mul_pow {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    x * (((p - 1 : ℕ) : ℝ) * x ^ (p - 1 - 1)) = ((p : ℝ) - 1) * x ^ (p - 1) := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · simp
  · rw [cast_pred_eq hp, mul_left_comm, mul_pow_sub_one (by omega)]

private theorem decayArg_nonneg (p : ℕ) {lam t c : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    (hc : c ≤ 1) : 0 ≤ lam * t * (1 - c) ^ (p - 1) := by
  have := sub_nonneg.mpr hc
  positivity

/-! ### The decay profile -/

/-! ### The rate barrier -/

/-! ### The sharpness sub-barrier -/

/-- **Time derivative of the sharpness barrier**: `∂ₜψ = −kC(1−c)^p e^{−τ}`. -/
theorem hasDerivAt_sharpBarrier_time {p : ℕ} (hp : 1 ≤ p) (k C t c : ℝ) :
    HasDerivAt (fun s ↦ sharpBarrier p k C s c)
      (-(k * C * (1 - c) ^ p * Real.exp (-(C * t * (1 - c) ^ (p - 1))))) t := by
  have hin : HasDerivAt (fun s ↦ -(C * s * (1 - c) ^ (p - 1))) (-(C * (1 - c) ^ (p - 1))) t := by
    simpa using (((hasDerivAt_id t).const_mul C).mul_const ((1 - c) ^ (p - 1))).fun_neg
  have h := hin.exp.const_mul (k * (1 - c))
  refine h.congr_deriv ?_
  rw [← mul_pow_sub_one (by omega : p ≠ 0) (1 - c)]
  ring

/-- **Cost derivative of the sharpness barrier**: `∂_cψ = k(−1 + (p−1)τ)e^{−τ}`,
`τ = Ct(1−c)^{p−1}`. -/
theorem hasDerivAt_sharpBarrier_cost {p : ℕ} (hp : 1 ≤ p) (k C t c : ℝ) :
    HasDerivAt (fun x ↦ sharpBarrier p k C t x)
      (k * (-1 + ((p : ℝ) - 1) * (C * t * (1 - c) ^ (p - 1)))
        * Real.exp (-(C * t * (1 - c) ^ (p - 1)))) c := by
  have h1 : HasDerivAt (fun x : ℝ ↦ k * (1 - x)) (-k) c := by
    simpa using ((hasDerivAt_id c).const_sub 1).const_mul k
  have h2 : HasDerivAt (fun x : ℝ ↦ -(C * t * (1 - x) ^ (p - 1)))
      (-(C * t * (((p - 1 : ℕ) : ℝ) * (1 - c) ^ (p - 1 - 1) * -1))) c := by
    simpa using ((((hasDerivAt_id c).const_sub 1).pow (p - 1)).const_mul (C * t)).fun_neg
  have h3 := h1.mul h2.exp
  refine h3.congr_deriv ?_
  have key := mul_pred_mul_pow hp (1 - c)
  linear_combination k * C * t * Real.exp (-(C * t * (1 - c) ^ (p - 1))) * key

@[simp] theorem sharpBarrier_at_one (p : ℕ) (k C t : ℝ) : sharpBarrier p k C t 1 = 0 := by
  simp [sharpBarrier]

theorem continuous_sharpBarrier (p : ℕ) (k C : ℝ) :
    Continuous (fun x : ℝ × ℝ ↦ sharpBarrier p k C x.1 x.2) := by
  unfold sharpBarrier
  fun_prop

theorem sharpBarrier_nonneg (p : ℕ) {k C t c : ℝ} (hk : 0 ≤ k) (hc : c ≤ 1) :
    0 ≤ sharpBarrier p k C t c :=
  mul_nonneg (mul_nonneg hk (sub_nonneg.mpr hc)) (exp_pos _).le

/-- `−k e^{−τ} ≤ ∂_cψ` (for `τ = Ct(1−c)^{p−1} ≥ 0`). -/
theorem sharpBarrier_costDeriv_ge_neg_exp {p : ℕ} (hp : 1 ≤ p) {k C t c : ℝ} (hk : 0 ≤ k)
    (hC : 0 ≤ C) (ht : 0 ≤ t) (hc : c ≤ 1) :
    -(k * Real.exp (-(C * t * (1 - c) ^ (p - 1))))
      ≤ k * (-1 + ((p : ℝ) - 1) * (C * t * (1 - c) ^ (p - 1)))
        * Real.exp (-(C * t * (1 - c) ^ (p - 1))) := by
  have hτ := mul_nonneg (pred_cast_nonneg hp) (decayArg_nonneg p hC ht hc)
  have he := (exp_pos (-(C * t * (1 - c) ^ (p - 1)))).le
  have := mul_nonneg (mul_nonneg hk hτ) he
  linarith

/-- `−k ≤ ∂_cψ`. -/
theorem sharpBarrier_costDeriv_ge {p : ℕ} (hp : 1 ≤ p) {k C t c : ℝ} (hk : 0 ≤ k)
    (hC : 0 ≤ C) (ht : 0 ≤ t) (hc : c ≤ 1) :
    -k ≤ k * (-1 + ((p : ℝ) - 1) * (C * t * (1 - c) ^ (p - 1)))
        * Real.exp (-(C * t * (1 - c) ^ (p - 1))) := by
  refine le_trans ?_ (sharpBarrier_costDeriv_ge_neg_exp hp hk hC ht hc)
  have hτ := decayArg_nonneg p hC ht hc
  have := mul_le_of_le_one_right hk (exp_le_one_iff.mpr (by linarith :
    -(C * t * (1 - c) ^ (p - 1)) ≤ 0))
  linarith

/-- **Value at the peak.** For `p ≥ 2` and `(p−1)Ct > 0`, at `1 − c = ((p−1)Ct)^{−1/(p−1)}`
(where `τ = 1/(p−1)`): `ψ = k((p−1)Ct)^{−1/(p−1)} e^{−1/(p−1)}`. -/
theorem sharpBarrier_peak {p : ℕ} (hp : 2 ≤ p) (k : ℝ) {C t : ℝ}
    (h : 0 < ((p : ℝ) - 1) * C * t) :
    sharpBarrier p k C t (1 - (((p : ℝ) - 1) * C * t) ^ (-1 / ((p : ℝ) - 1)))
      = k * (((p : ℝ) - 1) * C * t) ^ (-1 / ((p : ℝ) - 1)) * Real.exp (-1 / ((p : ℝ) - 1)) := by
  have hq := pred_cast_pos hp
  have hCt : C * t ≠ 0 := by
    intro h0
    rw [mul_assoc, h0, mul_zero] at h
    exact lt_irrefl _ h
  unfold sharpBarrier
  rw [sub_sub_cancel, ← rpow_mul_natCast h.le, cast_pred_eq (by omega),
    div_mul_cancel₀ _ hq.ne', rpow_neg_one]
  congr 2
  have hC : C ≠ 0 := left_ne_zero_of_mul hCt
  have ht : t ≠ 0 := right_ne_zero_of_mul hCt
  field_simp

/-- **Lower bound for the supremum of the sharpness barrier** (`p ≥ 2`): if `(p−1)Ct ≥ 1` some
`c ∈ [0,1]` has `ψ(t,c) ≥ k((p−1)Ct)^{−1/(p−1)} e^{−1/(p−1)}` (with equality). -/
theorem sharpBarrier_sup_ge {p : ℕ} (hp : 2 ≤ p) (k : ℝ) {C t : ℝ}
    (h : 1 ≤ ((p : ℝ) - 1) * C * t) :
    ∃ c ∈ Icc (0:ℝ) 1,
      k * (((p : ℝ) - 1) * C * t) ^ (-1 / ((p : ℝ) - 1)) * Real.exp (-1 / ((p : ℝ) - 1))
        ≤ sharpBarrier p k C t c := by
  have hq := pred_cast_pos hp
  have hpos : 0 < ((p : ℝ) - 1) * C * t := by linarith
  refine ⟨1 - (((p : ℝ) - 1) * C * t) ^ (-1 / ((p : ℝ) - 1)), ⟨?_, ?_⟩,
    (sharpBarrier_peak hp k hpos).ge⟩
  · have : (((p : ℝ) - 1) * C * t) ^ (-1 / ((p : ℝ) - 1)) ≤ 1 :=
      rpow_le_one_of_one_le_of_nonpos h (div_nonpos_of_nonpos_of_nonneg (by norm_num) hq.le)
    linarith
  · have := rpow_nonneg hpos.le (-1 / ((p : ℝ) - 1))
    linarith

/-- **The sub-barrier inequality**: if `a + b(1−c) ≤ Cs₀(1−c)^p`, `a ≥ 0` and
`s ≥ s₀`, then `s∂ₜψ ≤ a∂_cψ − bψ`. -/
theorem sharpBarrier_flux_ineq {p : ℕ} (hp : 1 ≤ p) {k C t c s s₀ a b : ℝ} (hk : 0 ≤ k)
    (hC : 0 ≤ C) (ht : 0 ≤ t) (hc : c ≤ 1) (ha : 0 ≤ a) (hs : s₀ ≤ s)
    (hCs : a + b * (1 - c) ≤ C * s₀ * (1 - c) ^ p) :
    s * (-(k * C * (1 - c) ^ p * Real.exp (-(C * t * (1 - c) ^ (p - 1)))))
      ≤ a * (k * (-1 + ((p : ℝ) - 1) * (C * t * (1 - c) ^ (p - 1)))
          * Real.exp (-(C * t * (1 - c) ^ (p - 1))))
        - b * sharpBarrier p k C t c := by
  have hD := sharpBarrier_costDeriv_ge_neg_exp hp hk hC ht hc
  unfold sharpBarrier
  set e := Real.exp (-(C * t * (1 - c) ^ (p - 1)))
  set D := k * (-1 + ((p : ℝ) - 1) * (C * t * (1 - c) ^ (p - 1))) * e
  have he : 0 ≤ e := (exp_pos _).le
  have hX : 0 ≤ k * C * (1 - c) ^ p * e := by
    have := sub_nonneg.mpr hc
    positivity
  -- `s∂ₜψ ≤ s₀∂ₜψ`
  have h1 : 0 ≤ (s - s₀) * (k * C * (1 - c) ^ p * e) := mul_nonneg (by linarith) hX
  -- `s₀∂ₜψ ≤ −(a + b(1−c)) k e^{−τ}`
  have h2 : 0 ≤ k * e * (C * s₀ * (1 - c) ^ p - (a + b * (1 - c))) :=
    mul_nonneg (mul_nonneg hk he) (by linarith)
  -- `−a k e^{−τ} ≤ a∂_cψ`
  have h3 : 0 ≤ a * (D + k * e) := mul_nonneg ha (by linarith)
  linear_combination h1 + h2 + h3

/-- The sub-barrier inequality in divided form: `∂ₜψ ≤ (a∂_cψ − bψ)/s` for `s ≥ s₀ > 0`. -/
theorem sharpBarrier_flux_ineq_div {p : ℕ} (hp : 1 ≤ p) {k C t c s s₀ a b : ℝ} (hk : 0 ≤ k)
    (hC : 0 ≤ C) (ht : 0 ≤ t) (hc : c ≤ 1) (ha : 0 ≤ a) (hs₀ : 0 < s₀) (hs : s₀ ≤ s)
    (hCs : a + b * (1 - c) ≤ C * s₀ * (1 - c) ^ p) :
    -(k * C * (1 - c) ^ p * Real.exp (-(C * t * (1 - c) ^ (p - 1))))
      ≤ (a * (k * (-1 + ((p : ℝ) - 1) * (C * t * (1 - c) ^ (p - 1)))
          * Real.exp (-(C * t * (1 - c) ^ (p - 1))))
        - b * sharpBarrier p k C t c) / s := by
  rw [le_div_iff₀ (hs₀.trans_le hs), mul_comm _ s]
  exact sharpBarrier_flux_ineq hp hk hC ht hc ha hs hCs

end MobiusPricingGames.Foundations
