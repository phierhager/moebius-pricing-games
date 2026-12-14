/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Equilibrium.Selection
import MobiusPricingGames.Model.Members.Basic

/-!
# The nonlinear family: same dynamics, different equilibrium status

Paper: Theorem 2(d).

Uniform duopoly (`n = 2`, `f = 1` on `[0,1]`, so the lowest-rival density is `1`), losing pays
nothing, and the winning profit is `W c z s = z − c + k z² (s − c)(3s − c − 2)` with `k ≥ 0`.
For every `k` the game is a Möbius pricing game with coefficients `(1 − c, 1, c)`
(`nonlinearWinning_isMobius`, `nonlinearWinning_coefficients`), so the learning dynamics and the
rest point `β*(c) = (1 + c)/2` (`nonlinearGame_rest`) do not depend on `k`.  The equilibrium
status does:

* `nonlinear_isSymmetricBNE_iff`: `β*` is a symmetric Bayes–Nash equilibrium iff `k ≤ 27/16`.

The computation: `∫_x^1 (s − c)(3s − c − 2) ds = (x − c)² (1 − x)` (`integral_nonlinear`), so
mimicking `x` earns `Π_c(x) = (1 − x)[β*(x) − c + k β*(x)² (x − c)²]` and
`Π_c(c) − Π_c(x) = (x − c)² [1/2 − k (1 − x)(1 + x)²/4]` (`nonlinear_gap`); the maximum of
`(1 − x)(1 + x)²` on `[0,1]` is `32/27`, at `x = 1/3` (`one_sub_mul_one_add_sq_le`).  Prices
below `β*(0) = 1/2` earn `z − c + k z² c²`, nondecreasing in `z ≥ 0`.  For `k > 27/16` type `0`
gains by imitating type `1/3` (`nonlinear_deviation`).
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology MeasureTheory intervalIntegral

/-- The interim payoff of the nonlinear family. -/
noncomputable def nonlinearPayoff (f : ℝ → ℝ) (k : ℝ) : ℝ → (ℝ → ℝ) → ℝ → ℝ :=
  interimPayoff (fun c z s ↦ z - c + k * z ^ 2 * (s - c) * (3 * s - c - 2)) (fun _ _ _ ↦ 0)
    (lowestRivalDensity f 2)

/-- The rest point `β*(c) = (1 + c)/2`. -/
noncomputable def nonlinearRest (c : ℝ) : ℝ := (1 + c) / 2

theorem nonlinearRest_strictMonoOn : StrictMonoOn nonlinearRest (Icc 0 1) :=
  fun a _ b _ hab ↦ by unfold nonlinearRest; linarith

theorem nonlinearRest_continuous : Continuous nonlinearRest := by
  unfold nonlinearRest
  fun_prop

/-- `∫_x^1 (s − c)(3s − c − 2) ds = (x − c)² (1 − x)`. -/
theorem integral_nonlinear (c x : ℝ) :
    ∫ s in x..1, (s - c) * (3 * s - c - 2) = (x - c) ^ 2 * (1 - x) := by
  have hd : ∀ s ∈ uIcc x 1, HasDerivAt (fun s ↦ -((s - c) ^ 2 * (1 - s)))
      ((s - c) * (3 * s - c - 2)) s := by
    intro s _
    have h := ((((hasDerivAt_id' s).sub_const c).fun_pow 2).fun_mul
      ((hasDerivAt_const s (1:ℝ)).fun_sub (hasDerivAt_id' s))).fun_neg
    refine h.congr_deriv ?_
    push_cast
    ring
  rw [integral_eq_sub_of_hasDerivAt hd ((by fun_prop :
    Continuous fun s : ℝ ↦ (s - c) * (3 * s - c - 2)).intervalIntegrable x 1)]
  ring

variable {f : ℝ → ℝ}

/-- **The payoff of the nonlinear family**: with `x = x(z)`,
`π c β z = (1 − x)(z − c) + k z² (x − c)² (1 − x)`. -/
theorem nonlinearPayoff_eq (hf1 : ∀ s ∈ Icc (0:ℝ) 1, f s = 1) (k : ℝ) {β : ℝ → ℝ}
    (hβc : ContinuousOn β (Icc 0 1)) (c z : ℝ) :
    nonlinearPayoff f k c β z = (1 - impliedType β z) * (z - c) +
      k * z ^ 2 * (impliedType β z - c) ^ 2 * (1 - impliedType β z) := by
  have hx := impliedType_mem_Icc hβc z
  set x := impliedType β z with hxdef
  have hcongr : ∫ s in x..1, (z - c + k * z ^ 2 * (s - c) * (3 * s - c - 2)) *
      lowestRivalDensity f 2 c s = ∫ s in x..1, ((z - c) + k * z ^ 2 * ((s - c) * (3 * s - c - 2))) := by
    refine integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hx.2] at hs
    rw [lowestRivalDensity, primitiveB_two, hf1 s ⟨hx.1.trans hs.1, hs.2⟩]
    ring
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ z - c) volume x 1 := intervalIntegrable_const
  have hi2 : IntervalIntegrable (fun s : ℝ ↦ k * z ^ 2 * ((s - c) * (3 * s - c - 2))) volume x 1 :=
    (by fun_prop : Continuous fun s : ℝ ↦ k * z ^ 2 * ((s - c) * (3 * s - c - 2))).intervalIntegrable x 1
  simp only [nonlinearPayoff, interimPayoff, zero_mul, intervalIntegral.integral_zero, zero_add]
  rw [← hxdef, hcongr, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_nonlinear, smul_eq_mul]
  ring

/-- Mimicking type `x ∈ [0,1]`: `Π_c(x) = (1 − x)[β*(x) − c + k β*(x)² (x − c)²]`. -/
theorem nonlinearPayoff_mimic (hf1 : ∀ s ∈ Icc (0:ℝ) 1, f s = 1) (k c : ℝ) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) :
    nonlinearPayoff f k c nonlinearRest (nonlinearRest x) =
      (1 - x) * (nonlinearRest x - c + k * nonlinearRest x ^ 2 * (x - c) ^ 2) := by
  rw [nonlinearPayoff_eq hf1 k nonlinearRest_continuous.continuousOn,
    impliedType_apply nonlinearRest_strictMonoOn hx]
  ring

/-- Prices below `β*(0) = 1/2` win against every rival type: `π c β* z = z − c + k z² c²`. -/
theorem nonlinearPayoff_below (hf1 : ∀ s ∈ Icc (0:ℝ) 1, f s = 1) (k c : ℝ) {z : ℝ}
    (hz : z ≤ 1 / 2) : nonlinearPayoff f k c nonlinearRest z = z - c + k * z ^ 2 * c ^ 2 := by
  have h0 : impliedType nonlinearRest z = 0 :=
    impliedType_of_le (by unfold nonlinearRest; linarith)
  rw [nonlinearPayoff_eq hf1 k nonlinearRest_continuous.continuousOn, h0]
  ring

/-- **The gap**: `Π_c(c) − Π_c(x) = (x − c)² [1/2 − k (1 − x)(1 + x)²/4]`. -/
theorem nonlinear_gap (k c x : ℝ) :
    (1 - c) * (nonlinearRest c - c + k * nonlinearRest c ^ 2 * (c - c) ^ 2) -
        (1 - x) * (nonlinearRest x - c + k * nonlinearRest x ^ 2 * (x - c) ^ 2) =
      (x - c) ^ 2 * (1 / 2 - k * ((1 - x) * (1 + x) ^ 2) / 4) := by
  unfold nonlinearRest
  ring

/-- **The maximum of `(1 − x)(1 + x)²` on `[0,1]` is `32/27`**: indeed
`32/27 − (1 − x)(1 + x)² = (x − 1/3)² (x + 5/3)`. -/
theorem one_sub_mul_one_add_sq_le {x : ℝ} (hx : 0 ≤ x) : (1 - x) * (1 + x) ^ 2 ≤ 32 / 27 := by
  have h : 32 / 27 - (1 - x) * (1 + x) ^ 2 = (x - 1 / 3) ^ 2 * (x + 5 / 3) := by ring
  nlinarith [mul_nonneg (sq_nonneg (x - 1 / 3)) (show (0:ℝ) ≤ x + 5 / 3 by linarith)]

/-- **Sufficiency**: for `0 ≤ k ≤ 27/16`, `β*` is a symmetric Bayes–Nash equilibrium. -/
theorem nonlinear_isSymmetricBNE_of_le (hf1 : ∀ s ∈ Icc (0:ℝ) 1, f s = 1) {k : ℝ}
    (hk0 : 0 ≤ k) (hk : k ≤ 27 / 16) : IsSymmetricBNE (nonlinearPayoff f k) id nonlinearRest := by
  intro c hc z hz
  simp only [id] at hz
  have hβc := nonlinearRest_continuous.continuousOn (s := Icc (0:ℝ) 1)
  have hon := nonlinearPayoff_mimic hf1 k c hc
  rw [hon]
  rcases lt_or_ge z (nonlinearRest 0) with hlo | hlo
  · -- below `β*(0) = 1/2`: the implied type is `0`
    have h0 : impliedType nonlinearRest z = 0 := impliedType_of_le hlo.le
    rw [nonlinearPayoff_eq hf1 k hβc, h0]
    have hz2 : z < 1 / 2 := by simpa [nonlinearRest] using hlo
    have hc0 := hc.1
    have hzc := hz.1
    have hz0 : 0 ≤ z := hc0.trans hzc
    -- `z − c + k z² c² ≤ 1/2 − c + k c²/4 ≤ (1 − c)²/2`
    have h1 : z - c + k * z ^ 2 * c ^ 2 ≤ 1 / 2 - c + k * (1 / 2) ^ 2 * c ^ 2 := by
      have : z ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hk0 (sq_nonneg c))]
    have h2 : 1 / 2 - c + k * (1 / 2) ^ 2 * c ^ 2 ≤
        (1 - c) * (nonlinearRest c - c + k * nonlinearRest c ^ 2 * (c - c) ^ 2) := by
      unfold nonlinearRest
      nlinarith [mul_nonneg (sq_nonneg c) (show (0:ℝ) ≤ 2 - k by linarith)]
    have h3 : (1 - 0) * (z - c) + k * z ^ 2 * (0 - c) ^ 2 * (1 - 0) =
        z - c + k * z ^ 2 * c ^ 2 := by ring
    linarith
  · -- in the range: the price of the type `x = 2 z − 1`
    have hx : 2 * z - 1 ∈ Icc (0:ℝ) 1 := by
      constructor
      · have : (1:ℝ) / 2 ≤ z := by simpa [nonlinearRest] using hlo
        linarith
      · linarith [hz.2]
    have hzx : z = nonlinearRest (2 * z - 1) := by unfold nonlinearRest; ring
    rw [hzx, nonlinearPayoff_mimic hf1 k c hx]
    have hgap := nonlinear_gap k c (2 * z - 1)
    have hb := one_sub_mul_one_add_sq_le hx.1
    have hpos : 0 ≤ 1 / 2 - k * ((1 - (2 * z - 1)) * (1 + (2 * z - 1)) ^ 2) / 4 := by
      have : k * ((1 - (2 * z - 1)) * (1 + (2 * z - 1)) ^ 2) ≤ 27 / 16 * (32 / 27) :=
        mul_le_mul hk hb (mul_nonneg (by linarith [hx.2]) (sq_nonneg _)) (by norm_num)
      linarith
    nlinarith [mul_nonneg (sq_nonneg (2 * z - 1 - c)) hpos]

/-- **The profitable deviation for `k > 27/16`**: type `0` gains by imitating type `1/3`, i.e.
by posting `β*(1/3) = 2/3` instead of `β*(0) = 1/2`. -/
theorem nonlinear_deviation (hf1 : ∀ s ∈ Icc (0:ℝ) 1, f s = 1) {k : ℝ} (hk : 27 / 16 < k) :
    nonlinearPayoff f k 0 nonlinearRest (nonlinearRest 0) <
      nonlinearPayoff f k 0 nonlinearRest (2 / 3) := by
  have h13 : (1 / 3 : ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have e : (2 / 3 : ℝ) = nonlinearRest (1 / 3) := by unfold nonlinearRest; norm_num
  rw [e, nonlinearPayoff_mimic hf1 k 0 (left_mem_Icc.2 zero_le_one),
    nonlinearPayoff_mimic hf1 k 0 h13]
  unfold nonlinearRest
  nlinarith

/-- **Necessity**: if `β*` is a symmetric equilibrium, then `k ≤ 27/16`. -/
theorem nonlinear_le_of_isSymmetricBNE (hf1 : ∀ s ∈ Icc (0:ℝ) 1, f s = 1) {k : ℝ}
    (h : IsSymmetricBNE (nonlinearPayoff f k) id nonlinearRest) : k ≤ 27 / 16 := by
  by_contra hk
  have hdev := nonlinear_deviation hf1 (lt_of_not_ge hk)
  have := h 0 (left_mem_Icc.2 zero_le_one) (2 / 3) (by simp only [id]; constructor <;> norm_num)
  linarith

/-- **Theorem 2(d): same dynamics, different equilibrium status.**  For `k ≥ 0`, the rest point
`β*(c) = (1 + c)/2` is a symmetric Bayes–Nash equilibrium iff `k ≤ 27/16`. -/
theorem nonlinear_isSymmetricBNE_iff (hf1 : ∀ s ∈ Icc (0:ℝ) 1, f s = 1) {k : ℝ} (hk0 : 0 ≤ k) :
    IsSymmetricBNE (nonlinearPayoff f k) id (fun c ↦ (1 + c) / 2) ↔ k ≤ 27 / 16 :=
  ⟨nonlinear_le_of_isSymmetricBNE hf1, nonlinear_isSymmetricBNE_of_le hf1 hk0⟩

/-! ### No equilibrium for `k > 27/16` -/

/-- The game `(A, B, μ) = (1 − c, 1, c)` of the nonlinear family. -/
noncomputable def nonlinearGame : PricingGame where
  A := fun c ↦ 1 - c
  B := fun _ ↦ 1
  μ := id
  hAc := nonlinearWinning_coefficients.continuousOn_A
  hBc := nonlinearWinning_coefficients.continuousOn_B
  hμc := nonlinearWinning_coefficients.continuousOn_μ
  hApos := nonlinearWinning_coefficients.A_pos
  hBpos := nonlinearWinning_coefficients.B_pos
  hμ := nonlinearWinning_coefficients.monotoneOn_μ

/-- **The rest point of the nonlinear family is `(1 + c)/2`** (for every `k`). -/
theorem nonlinearGame_rest : EqOn nonlinearGame.rest nonlinearRest (Icc 0 1) :=
  eqOn_of_rest_identity (A := nonlinearGame.A) (B := nonlinearGame.B) (μ := nonlinearGame.μ)
    (s₂' := fun _ ↦ 1 / 2)
    (fun c hc ↦ nonlinearGame.hApos c (Ioo_subset_Ico_self hc))
    (fun c hc ↦ (nonlinearGame.hBpos c (Ioo_subset_Ico_self hc)).le)
    nonlinearGame.rest_continuous.continuousOn nonlinearRest_continuous.continuousOn
    (fun c hc ↦ nonlinearGame.rest_hasDerivAt (Ioo_subset_Ico_self hc))
    (fun c _ ↦ by
      unfold nonlinearRest
      simpa using ((hasDerivAt_id c).const_add 1).div_const 2)
    (fun c hc ↦ nonlinearGame.rest_identity hc)
    (fun c _ ↦ by
      show (1 - c) * (1 / 2) = 1 * ((1 + c) / 2 - c)
      ring)
    (by rw [nonlinearGame.rest_one]; unfold nonlinearRest; norm_num; rfl)

end MobiusPricingGames
