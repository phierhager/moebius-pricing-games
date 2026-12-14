/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.Duopoly.Upwind.Noise

/-!
# Safeguards: the noise threshold of the projection

Paper: Proposition D.3(a).
-/

namespace MobiusPricingGames.Foundations

open Set Filter

/-! ### Scalar dynamics with a uniform drift -/

/-- **A sequence with a uniform increase leaves every upper bound.**  If `d > 0` and
`u_{k+1} ≥ u_k + d` whenever `u_0 ≤ u_k ≤ M`, then for every `n` with `M − u_0 < n d`
some `u_k`, `k ≤ n`, exceeds `M`. -/
theorem exists_le_gt_of_uniform_increase {u : ℕ → ℝ} {M d : ℝ} (hd : 0 < d)
    (hinc : ∀ k, u 0 ≤ u k → u k ≤ M → u k + d ≤ u (k + 1)) {n : ℕ}
    (hn : M - u 0 < n * d) : ∃ k ≤ n, M < u k := by
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  have key : ∀ k ≤ n, u 0 + k * d ≤ u k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : k ≤ n := by omega
      have h1 := ih hk'
      have h2 : u 0 ≤ u k := by
        have : (0 : ℝ) ≤ k * d := mul_nonneg (Nat.cast_nonneg k) hd.le
        linarith
      have h3 := hinc k h2 (hcon k hk')
      push_cast
      linarith
  have := key n le_rfl
  linarith [hcon n le_rfl]

/-- **A sequence with a uniform decrease leaves every lower bound.**  If `d > 0` and
`u_{k+1} ≤ u_k − d` whenever `u_k ≥ m`, then for every `n` with `u_0 − m < n d` some `u_k`,
`k ≤ n`, is below `m`. -/
theorem exists_le_lt_of_uniform_decrease {u : ℕ → ℝ} {m d : ℝ} (hd : 0 < d)
    (hdec : ∀ k, m ≤ u k → u (k + 1) ≤ u k - d) {n : ℕ} (hn : u 0 - m < n * d) :
    ∃ k ≤ n, u k < m := by
  obtain ⟨k, hk, hlt⟩ := exists_le_gt_of_uniform_increase (u := fun k ↦ -u k) (M := -m) hd
    (fun k _ hk ↦ by linarith [hdec k (by linarith)]) (n := n) (by linarith)
  exact ⟨k, hk, by linarith⟩

/-- There is a step count `n` with `x < n d`, for `d > 0`. -/
theorem exists_nat_lt_mul {x d : ℝ} (hd : 0 < d) : ∃ n : ℕ, x < n * d := by
  obtain ⟨n, hn⟩ := exists_nat_gt (x / d)
  exact ⟨n, (div_lt_iff₀ hd).1 hn⟩

/-- The reaction `(1 − 2u)/u = 1/u − 2` of the top slope is antitone on `u > 0`. -/
theorem one_sub_two_mul_div_anti {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    (1 - 2 * v) / v ≤ (1 - 2 * u) / u := by
  have hv : 0 < v := hu.trans_le huv
  rw [sub_div, sub_div, mul_div_assoc, mul_div_assoc, div_self hu.ne', div_self hv.ne']
  linarith [one_div_le_one_div_of_le hu huv]

/-! ### The top slope evolves autonomously -/

/-- **The top markup.**  If `β_N = 1`, the scaled markup of the top cell `i = N − 1` is
`N(β_i − c_i) = 1 − u_i`. -/
theorem upwind_topMarkup_uniformDuopoly {N : ℕ} (hN : 0 < N) {β : ℕ → ℝ} (htop : β N = 1)
    {i : ℕ} (hi : i + 1 = N) :
    (N : ℝ) * (β i - gridCost N i) = 1 - upwindSlope N β i := by
  have hrec := upwind_markup_succ hN β i
  rw [hi, htop, gridCost_self hN, sub_self, mul_zero, zero_add] at hrec
  exact hrec

/-- **The noisy top slope update** (uniform duopoly, `i + 1 = N`, `β_N = β′_N = 1`,
`u_i ≠ 0`): `u_i′ = u_i + h((1 − 2u_i)/u_i − Nξ_i)`.  It involves the top slope only. -/
theorem upwindNoisyStep_topSlope_uniformDuopoly {N : ℕ} (hN : 0 < N) {h : ℝ}
    {β β' ξ : ℕ → ℝ} (htop : β N = 1)
    (hstep : ∀ j < N,
      β' j = β j + h * (upwindField (fun c ↦ 1 - c) (fun _ ↦ 1) N β j + ξ j))
    (htop' : β' N = 1) {i : ℕ} (hi : i + 1 = N) (hu : upwindSlope N β i ≠ 0) :
    upwindSlope N β' i =
      upwindSlope N β i +
        h * ((1 - 2 * upwindSlope N β i) / upwindSlope N β i - N * ξ i) := by
  rw [upwindNoisyStep_slope_top_uniformDuopoly hN htop hstep htop' hi,
    upwind_topMarkup_uniformDuopoly hN htop hi]
  field_simp
  ring

/-- **The top slope along a noisy orbit** (uniform duopoly): if
`β^{k+1}_i = β^k_i + h(G_i(β^k) + ξ^k_i)` for `i < N` and `β^k_N = 1`, then the top slope
`u^k = u^k_{N−1}` obeys `u^{k+1} = u^k + h((1 − 2u^k)/u^k − Nξ^k_{N−1})` whenever
`u^k ≠ 0`. -/
theorem upwind_top_slope_step_uniformDuopoly {N : ℕ} (hN : 0 < N) {h : ℝ}
    {β ξ : ℕ → ℕ → ℝ}
    (hstep : ∀ k, ∀ i < N,
      β (k + 1) i = β k i + h * (upwindField (fun c ↦ 1 - c) (fun _ ↦ 1) N (β k) i + ξ k i))
    (htop : ∀ k, β k N = 1) (k : ℕ) (hu : upwindSlope N (β k) (N - 1) ≠ 0) :
    upwindSlope N (β (k + 1)) (N - 1) =
      upwindSlope N (β k) (N - 1) +
        h * ((1 - 2 * upwindSlope N (β k) (N - 1)) / upwindSlope N (β k) (N - 1) -
          N * ξ k (N - 1)) :=
  upwindNoisyStep_topSlope_uniformDuopoly hN (htop k) (hstep k) (htop (k + 1))
    (Nat.sub_add_cancel hN) hu

/-! ### A top-cell noise beyond the threshold leaves the window -/

/-- **The ceiling is left** (uniform duopoly).  Let `h > 0`, let the iterates obey the noisy
upwind step with `β^k_N = 1`, and let the top-cell noise be `ξ^k_{N−1} = −η` for all `k`
(the noise at the other cells is arbitrary).  If the initial top slope is positive and
`Nη > (2M − 1)/M`, then some iterate has top slope `> M`. -/
theorem upwind_noise_leaves_ceiling {N : ℕ} (hN : 0 < N) {M h η : ℝ} (hh : 0 < h)
    (hηM : (2 * M - 1) / M < N * η) {β ξ : ℕ → ℕ → ℝ}
    (hstep : ∀ k, ∀ i < N,
      β (k + 1) i = β k i + h * (upwindField (fun c ↦ 1 - c) (fun _ ↦ 1) N (β k) i + ξ k i))
    (htop : ∀ k, β k N = 1) (hξ : ∀ k, ξ k (N - 1) = -η)
    (hu0 : 0 < upwindSlope N (β 0) (N - 1)) :
    ∃ k, M < upwindSlope N (β k) (N - 1) := by
  set u : ℕ → ℝ := fun k ↦ upwindSlope N (β k) (N - 1) with hu_def
  have hδ : 0 < h * ((1 - 2 * M) / M + N * η) := by
    have : (1 - 2 * M) / M = -((2 * M - 1) / M) := by rw [← neg_div]; ring_nf
    rw [this]
    exact mul_pos hh (by linarith)
  have hinc : ∀ k, u 0 ≤ u k → u k ≤ M →
      u k + h * ((1 - 2 * M) / M + N * η) ≤ u (k + 1) := by
    intro k h0k hkM
    have hpos : 0 < u k := hu0.trans_le h0k
    have hrec := upwind_top_slope_step_uniformDuopoly hN hstep htop k hpos.ne'
    rw [hξ k] at hrec
    have hr := one_sub_two_mul_div_anti hpos hkM
    simp only [hu_def]
    rw [hrec]
    have : h * ((1 - 2 * M) / M + N * η) ≤
        h * ((1 - 2 * u k) / u k - N * -η) :=
      mul_le_mul_of_nonneg_left (by linarith) hh.le
    linarith
  obtain ⟨n, hn⟩ := exists_nat_lt_mul (x := M - u 0) hδ
  obtain ⟨k, -, hk⟩ := exists_le_gt_of_uniform_increase hδ hinc hn
  exact ⟨k, hk⟩

/-- **The floor is left** (uniform duopoly).  Let `h > 0`, `m > 0`, let the iterates obey the
noisy upwind step with `β^k_N = 1`, and let the top-cell noise be `ξ^k_{N−1} = η` for all `k`
(the noise at the other cells is arbitrary).  If `Nη > (1 − 2m)/m`, then some iterate has top
slope `< m`, whatever the initial rule. -/
theorem upwind_noise_leaves_floor {N : ℕ} (hN : 0 < N) {m h η : ℝ} (hm : 0 < m) (hh : 0 < h)
    (hηm : (1 - 2 * m) / m < N * η) {β ξ : ℕ → ℕ → ℝ}
    (hstep : ∀ k, ∀ i < N,
      β (k + 1) i = β k i + h * (upwindField (fun c ↦ 1 - c) (fun _ ↦ 1) N (β k) i + ξ k i))
    (htop : ∀ k, β k N = 1) (hξ : ∀ k, ξ k (N - 1) = η) :
    ∃ k, upwindSlope N (β k) (N - 1) < m := by
  set u : ℕ → ℝ := fun k ↦ upwindSlope N (β k) (N - 1) with hu_def
  have hδ : 0 < h * (N * η - (1 - 2 * m) / m) := mul_pos hh (by linarith)
  have hdec : ∀ k, m ≤ u k → u (k + 1) ≤ u k - h * (N * η - (1 - 2 * m) / m) := by
    intro k hmk
    have hpos : 0 < u k := hm.trans_le hmk
    have hrec := upwind_top_slope_step_uniformDuopoly hN hstep htop k hpos.ne'
    rw [hξ k] at hrec
    have hr := one_sub_two_mul_div_anti hm hmk
    simp only [hu_def]
    rw [hrec]
    have : h * ((1 - 2 * u k) / u k - N * η) ≤ h * ((1 - 2 * m) / m - N * η) :=
      mul_le_mul_of_nonneg_left (by linarith) hh.le
    linarith
  obtain ⟨n, hn⟩ := exists_nat_lt_mul (x := u 0 - m) hδ
  obtain ⟨k, -, hk⟩ := exists_le_lt_of_uniform_decrease hδ hdec hn
  exact ⟨k, hk⟩

/-! ### The noisy orbits exist -/

/-! ### Sharpness up to a factor 2 -/

end MobiusPricingGames.Foundations
