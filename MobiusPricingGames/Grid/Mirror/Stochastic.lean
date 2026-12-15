/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import MobiusPricingGames.Grid.Euclidean.Stochastic
import MobiusPricingGames.Grid.Mirror.Learning

/-!
# Theorem 5(a): variable steps and convergent noise series

Paper: Theorem 5(a).
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology MeasureTheory

/-! ### Variable steps and the additive effective noise -/

/-- One step of Algorithm 1 in the geometry `φ` with **additive** noise `ζ`: type `k < N` moves
by `h φ_k(b_k) gridField + h ζ_k`, then the price is projected onto `[μ k, μ N]`. -/
noncomputable def gridStepMA (N : ℕ) (A Δ μ : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (ℓ h : ℝ) (ζ : ℕ → ℝ)
    (b : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k < N then clip (μ k) (μ N) (b k + h * φ k (b k) * gridField A Δ μ ℓ b k + h * ζ k)
  else μ N

/-- The iterates of the metric step `gridStepM` with variable steps `h m` and noise `ξ m`. -/
noncomputable def gridIterVM (N : ℕ) (A Δ μ : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (ℓ : ℝ) (h : ℕ → ℝ)
    (ξ : ℕ → ℕ → ℝ) (b₀ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => b₀
  | m + 1 => gridStepM N A Δ μ φ ℓ (h m) (ξ m) (gridIterVM N A Δ μ φ ℓ h ξ b₀ m)

/-- The iterates of the additive-noise metric step `gridStepMA` with variable steps `h m` and
additive noise `ζ m`. -/
noncomputable def gridIterVMA (N : ℕ) (A Δ μ : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (ℓ : ℝ) (h : ℕ → ℝ)
    (ζ : ℕ → ℕ → ℝ) (b₀ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => b₀
  | m + 1 => gridStepMA N A Δ μ φ ℓ (h m) (ζ m) (gridIterVMA N A Δ μ φ ℓ h ζ b₀ m)

section Basic

variable {N : ℕ} {A Δ μ : ℕ → ℝ} {φ : ℕ → ℝ → ℝ} {ℓ : ℝ}

theorem gridStepMA_of_lt {h : ℝ} {ζ b : ℕ → ℝ} {k : ℕ} (hk : k < N) :
    gridStepMA N A Δ μ φ ℓ h ζ b k
      = clip (μ k) (μ N) (b k + h * φ k (b k) * gridField A Δ μ ℓ b k + h * ζ k) := by
  rw [gridStepMA, ite_eq_left hk]

theorem gridStepMA_of_ge {h : ℝ} {ζ b : ℕ → ℝ} {k : ℕ} (hk : N ≤ k) :
    gridStepMA N A Δ μ φ ℓ h ζ b k = μ N := by
  rw [gridStepMA, ite_eq_right (not_lt.2 hk)]

theorem gridIterVM_succ (h : ℕ → ℝ) (ξ : ℕ → ℕ → ℝ) (b₀ : ℕ → ℝ) (m : ℕ) :
    gridIterVM N A Δ μ φ ℓ h ξ b₀ (m + 1)
      = gridStepM N A Δ μ φ ℓ (h m) (ξ m) (gridIterVM N A Δ μ φ ℓ h ξ b₀ m) := rfl

@[simp] theorem gridIterVMA_zero (h : ℕ → ℝ) (ζ : ℕ → ℕ → ℝ) (b₀ : ℕ → ℝ) :
    gridIterVMA N A Δ μ φ ℓ h ζ b₀ 0 = b₀ := rfl

theorem gridIterVMA_succ (h : ℕ → ℝ) (ζ : ℕ → ℕ → ℝ) (b₀ : ℕ → ℝ) (m : ℕ) :
    gridIterVMA N A Δ μ φ ℓ h ζ b₀ (m + 1)
      = gridStepMA N A Δ μ φ ℓ (h m) (ζ m) (gridIterVMA N A Δ μ φ ℓ h ζ b₀ m) := rfl

/-- **The additive effective noise.**  The metric step with noise `ξ` is the additive-noise
step with the effective noise `ζ_k = φ_k(b_k) ξ_k`. -/
theorem gridStepM_eq_gridStepMA (h : ℝ) (ξ b : ℕ → ℝ) :
    gridStepM N A Δ μ φ ℓ h ξ b = gridStepMA N A Δ μ φ ℓ h (fun k => φ k (b k) * ξ k) b := by
  funext k
  rcases lt_or_ge k N with hk | hk
  · rw [gridStepM_of_lt hk, gridStepMA_of_lt hk]
    congr 1
    ring
  · rw [gridStepM_of_ge hk, gridStepMA_of_ge hk]

/-- The metric iterates are the additive-noise iterates driven by the effective noise
`ζ m k = φ_k(β^m_k) ξ m k` along their own trajectory. -/
theorem gridIterVM_eq_gridIterVMA (h : ℕ → ℝ) (ξ : ℕ → ℕ → ℝ) (b₀ : ℕ → ℝ) :
    gridIterVM N A Δ μ φ ℓ h ξ b₀ = gridIterVMA N A Δ μ φ ℓ h
      (fun m k => φ k (gridIterVM N A Δ μ φ ℓ h ξ b₀ m k) * ξ m k) b₀ := by
  funext m
  induction m with
  | zero => rfl
  | succ m ih => rw [gridIterVM_succ, gridIterVMA_succ, ← ih, gridStepM_eq_gridStepMA]

/-- With a constant step, `gridIterVM` is `gridIterM`. -/
theorem gridIterVM_const (h : ℝ) (ξ : ℕ → ℕ → ℝ) (b₀ : ℕ → ℝ) :
    gridIterVM N A Δ μ φ ℓ (fun _ => h) ξ b₀ = gridIterM N A Δ μ φ ℓ h ξ b₀ := by
  funext m
  induction m with
  | zero => rfl
  | succ m ih => rw [gridIterVM_succ, gridIterM_succ, ih]

/-- The additive-noise step of any profile is feasible. -/
theorem gridStepMA_mem (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (h : ℝ) (ζ b : ℕ → ℝ) :
    ∀ k ≤ N, μ k ≤ gridStepMA N A Δ μ φ ℓ h ζ b k ∧ gridStepMA N A Δ μ φ ℓ h ζ b k ≤ μ N := by
  intro k hk
  rcases lt_or_ge k N with hkN | hkN
  · rw [gridStepMA_of_lt hkN]
    exact ⟨lo_le_clip, clip_le_hi (grid_mu_le hμ hkN.le le_rfl)⟩
  · obtain rfl : k = N := le_antisymm hk hkN
    rw [gridStepMA_of_ge le_rfl]
    exact ⟨le_rfl, le_rfl⟩

/-- The variable-step metric iterates stay in the feasible box `μ k ≤ b k ≤ μ N`. -/
theorem gridIterVM_mem (hμ : ∀ k < N, μ k ≤ μ (k + 1)) {h : ℕ → ℝ} {ξ : ℕ → ℕ → ℝ}
    {b₀ : ℕ → ℝ} (hb₀ : ∀ k ≤ N, μ k ≤ b₀ k ∧ b₀ k ≤ μ N) (m : ℕ) :
    ∀ k ≤ N, μ k ≤ gridIterVM N A Δ μ φ ℓ h ξ b₀ m k ∧
      gridIterVM N A Δ μ φ ℓ h ξ b₀ m k ≤ μ N := by
  cases m with
  | zero => exact hb₀
  | succ m =>
    rw [gridIterVM_succ]
    exact gridStepM_mem hμ _ _

/-- The additive-noise iterates stay in the feasible box `μ k ≤ b k ≤ μ N`. -/
theorem gridIterVMA_mem (hμ : ∀ k < N, μ k ≤ μ (k + 1)) {h : ℕ → ℝ} {ζ : ℕ → ℕ → ℝ}
    {b₀ : ℕ → ℝ} (hb₀ : ∀ k ≤ N, μ k ≤ b₀ k ∧ b₀ k ≤ μ N) (m : ℕ) :
    ∀ k ≤ N, μ k ≤ gridIterVMA N A Δ μ φ ℓ h ζ b₀ m k ∧
      gridIterVMA N A Δ μ φ ℓ h ζ b₀ m k ≤ μ N := by
  cases m with
  | zero => exact hb₀
  | succ m =>
    rw [gridIterVMA_succ]
    exact gridStepMA_mem hμ _ _ _

/-- The variable-step metric iterates up to round `m` only depend on the noise of the rounds
`j < m`. -/
theorem gridIterVM_congr {h : ℕ → ℝ} {ξ ξ' : ℕ → ℕ → ℝ} {b₀ : ℕ → ℝ} {m : ℕ}
    (hξ : ∀ j < m, ξ j = ξ' j) :
    gridIterVM N A Δ μ φ ℓ h ξ b₀ m = gridIterVM N A Δ μ φ ℓ h ξ' b₀ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [gridIterVM_succ, gridIterVM_succ, ih (fun j hj => hξ j (Nat.lt_succ_of_lt hj)),
      hξ m (Nat.lt_succ_self m)]

/-- The constant-step metric iterates up to round `m` only depend on the noise of the rounds
`j < m`. -/
theorem gridIterM_congr {h : ℝ} {ξ ξ' : ℕ → ℕ → ℝ} {b₀ : ℕ → ℝ} {m : ℕ}
    (hξ : ∀ j < m, ξ j = ξ' j) :
    gridIterM N A Δ μ φ ℓ h ξ b₀ m = gridIterM N A Δ μ φ ℓ h ξ' b₀ m := by
  rw [← gridIterVM_const, ← gridIterVM_const]
  exact gridIterVM_congr hξ

end Basic

/-! ### The metric field on the feasible prices -/

section Field

variable {N : ℕ} {A Δ μ : ℕ → ℝ} {φ : ℕ → ℝ → ℝ} {ℓ : ℝ}

/-- The weights of a grid metric are `L`-Lipschitz on the feasible prices. -/
theorem GridMetric.abs_sub_le {φmin φmax L : ℝ} (hφ : GridMetric N μ φ φmin φmax L) {k : ℕ}
    (hk : k < N) {z z' : ℝ} (hz : μ k ≤ z ∧ z ≤ μ N) (hz' : μ k ≤ z' ∧ z' ≤ μ N) :
    |φ k z - φ k z'| ≤ L * |z - z'| := by
  rcases le_total z' z with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact hφ.lip k hk z' z hz'.1 h hz.2
  · rw [abs_sub_comm (φ k z), abs_sub_comm z, abs_of_nonneg (sub_nonneg.2 h)]
    exact hφ.lip k hk z z' hz.1 h hz'.2

/-- The weights of a grid metric are bounded by `φmax` on the feasible prices. -/
theorem GridMetric.abs_le {φmin φmax L : ℝ} (hφ : GridMetric N μ φ φmin φmax L) {k : ℕ}
    (hk : k < N) {z : ℝ} (hz : μ k ≤ z ∧ z ≤ μ N) : |φ k z| ≤ φmax := by
  rw [abs_of_pos (hφ.min_pos.trans_le (hφ.lower k hk z hz.1 hz.2))]
  exact hφ.upper k hk z hz.1 hz.2

/-- **The floored field is bounded on the feasible prices**: `|G_k(b)| ≤ A k + (μ N − μ k)/ℓ`
when `μ k ≤ b k ≤ μ N` (the floor keeps the denominator `≥ ℓ Δ k`). -/
theorem gridField_abs_le {b : ℕ → ℝ} {k : ℕ} (hΔk : 0 < Δ k) (hℓ : 0 < ℓ) (hAk : 0 ≤ A k)
    (hb : μ k ≤ b k ∧ b k ≤ μ N) : |gridField A Δ μ ℓ b k| ≤ A k + (μ N - μ k) / ℓ := by
  unfold gridField
  have hℓΔ : 0 < ℓ * Δ k := mul_pos hℓ hΔk
  have hD : ℓ * Δ k ≤ max (b (k + 1) - b k) (ℓ * Δ k) := le_max_right _ _
  have hD0 : 0 < max (b (k + 1) - b k) (ℓ * Δ k) := lt_of_lt_of_le hℓΔ hD
  have hnum : 0 ≤ Δ k * (b k - μ k) := mul_nonneg hΔk.le (by linarith)
  have h1 : 0 ≤ Δ k * (b k - μ k) / max (b (k + 1) - b k) (ℓ * Δ k) := div_nonneg hnum hD0.le
  have h2 : Δ k * (b k - μ k) / max (b (k + 1) - b k) (ℓ * Δ k)
      ≤ Δ k * (b k - μ k) / (ℓ * Δ k) := div_le_div_of_nonneg_left hnum hℓΔ hD
  have h3 : Δ k * (b k - μ k) / (ℓ * Δ k) = (b k - μ k) / ℓ := by
    rw [mul_comm ℓ (Δ k), mul_div_mul_left _ _ hΔk.ne']
  have h4 : (b k - μ k) / ℓ ≤ (μ N - μ k) / ℓ := div_le_div_of_nonneg_right (by linarith) hℓ.le
  have h5 : 0 ≤ (μ N - μ k) / ℓ := div_nonneg (by linarith) hℓ.le
  rw [abs_le]
  constructor <;> linarith

/-- **Lipschitz bound for the metric field** `b ↦ φ_k(b_k) G_k(b)` on the feasible prices: if
`b` and `b'` are feasible at `k` and differ by at most `δ` at `k` and `k + 1`, the metric
fields differ by at most `(φmax (1/ℓ + 2 (μ N − μ 0)/(ℓ² Δ k)) + L (A k + (μ N − μ 0)/ℓ)) δ`. -/
theorem metricField_lip {φmin φmax L : ℝ} (hφ : GridMetric N μ φ φmin φmax L) {b b' : ℕ → ℝ}
    {k : ℕ} {δ : ℝ} (hk : k < N) (hΔk : 0 < Δ k) (hℓ : 0 < ℓ) (hAk : 0 ≤ A k)
    (hμ0k : μ 0 ≤ μ k) (hb : μ k ≤ b k ∧ b k ≤ μ N) (hb' : μ k ≤ b' k ∧ b' k ≤ μ N)
    (h0 : |b k - b' k| ≤ δ) (h1 : |b (k + 1) - b' (k + 1)| ≤ δ) :
    |φ k (b k) * gridField A Δ μ ℓ b k - φ k (b' k) * gridField A Δ μ ℓ b' k|
      ≤ (φmax * (1 / ℓ + 2 * (μ N - μ 0) / (ℓ ^ 2 * Δ k)) + L * (A k + (μ N - μ 0) / ℓ))
        * δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h0
  have hM : |b k - μ k| ≤ μ N - μ 0 := by
    rw [abs_le]
    constructor <;> linarith [hb.1, hb.2]
  have hG := gridField_lip (A := A) hΔk hℓ hM h0 h1
  have hG' : |gridField A Δ μ ℓ b' k| ≤ A k + (μ N - μ 0) / ℓ :=
    (gridField_abs_le hΔk hℓ hAk hb').trans
      (by linarith [div_le_div_of_nonneg_right (by linarith : μ N - μ k ≤ μ N - μ 0) hℓ.le])
  have hφb := hφ.abs_le hk hb
  have hφmax : 0 ≤ φmax := (abs_nonneg _).trans hφb
  have hφd := hφ.abs_sub_le hk hb hb'
  have hL := hφ.lip_nonneg
  have hc1 : 0 ≤ 1 / ℓ + 2 * (μ N - μ 0) / (ℓ ^ 2 * Δ k) := by
    have : 0 ≤ μ N - μ 0 := by linarith [hb.2]
    positivity
  have hc2 : 0 ≤ A k + (μ N - μ 0) / ℓ := by
    have : 0 ≤ μ N - μ 0 := by linarith [hb.2]
    positivity
  have e : φ k (b k) * gridField A Δ μ ℓ b k - φ k (b' k) * gridField A Δ μ ℓ b' k
      = φ k (b k) * (gridField A Δ μ ℓ b k - gridField A Δ μ ℓ b' k)
        + (φ k (b k) - φ k (b' k)) * gridField A Δ μ ℓ b' k := by ring
  rw [e]
  calc |φ k (b k) * (gridField A Δ μ ℓ b k - gridField A Δ μ ℓ b' k)
        + (φ k (b k) - φ k (b' k)) * gridField A Δ μ ℓ b' k|
      ≤ |φ k (b k) * (gridField A Δ μ ℓ b k - gridField A Δ μ ℓ b' k)|
        + |(φ k (b k) - φ k (b' k)) * gridField A Δ μ ℓ b' k| := abs_add_le _ _
    _ = |φ k (b k)| * |gridField A Δ μ ℓ b k - gridField A Δ μ ℓ b' k|
        + |φ k (b k) - φ k (b' k)| * |gridField A Δ μ ℓ b' k| := by rw [abs_mul, abs_mul]
    _ ≤ φmax * ((1 / ℓ + 2 * (μ N - μ 0) / (ℓ ^ 2 * Δ k)) * δ)
        + (L * δ) * (A k + (μ N - μ 0) / ℓ) :=
        add_le_add (mul_le_mul hφb hG (abs_nonneg _) hφmax)
          (mul_le_mul (hφd.trans (mul_le_mul_of_nonneg_left h0 hL)) hG' (abs_nonneg _)
            (mul_nonneg hL hδ))
    _ = (φmax * (1 / ℓ + 2 * (μ N - μ 0) / (ℓ ^ 2 * Δ k)) + L * (A k + (μ N - μ 0) / ℓ))
        * δ := by ring

end Field

/-! ### The shifted barriers -/

section Shifted

variable {N : ℕ} {A Δ μ : ℕ → ℝ} {φ : ℕ → ℝ → ℝ} {ℓ : ℝ}

/-- The metric CFL condition without noise gives `h φmin a ≤ 1` for a rate `a` with
`ℓ a ≤ 1`. -/
theorem metricCFL_rate_le {R φmin φmax L Abar hm a : ℝ} (hφ : GridMetric N μ φ φmin φmax L)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hN : 0 < N) (hR0 : 0 ≤ R) (hAbar0 : 0 ≤ Abar)
    (hℓ : 0 < ℓ) (hh : 0 ≤ hm) {Δ : ℕ → ℝ} (hcfl : MetricCFL N Δ ℓ hm R φmax L Abar 0)
    (ha : 0 ≤ a) (hℓa : ℓ * a ≤ 1) : hm * (φmin * a) ≤ 1 := by
  have h1 : hm * φmin ≤ ℓ := (mul_le_mul_of_nonneg_left (hφ.min_le_max hμ hN) hh).trans
    (hcfl.step_le hℓ hh hφ.lip_nonneg (by linarith) hR0)
  have h2 := mul_le_mul_of_nonneg_right h1 ha
  linarith [show hm * (φmin * a) = hm * φmin * a by ring]

/-- **Shifted upper barrier (unclipped metric update).**  Let `b` be feasible and `T` a shift
with `|T j| ≤ ε` and `b + T ≤ r + E` on `[0, N]`.  Below the cap (`r k < μ N`) the unclipped
noise-free metric update satisfies
`b k + T k + h φ_k(b_k) G_k(b) ≤ r k + (1 − h φmin a) E + h (K + φmax/ℓ) ε`.  Proof: compare `b`
with the feasible larger profile `U = min (μ N) (r + E − T)` (monotonicity), `U` with the
deterministic barrier `Q = min (μ N) (r + E)` (Lipschitz bound of the metric field, error
`h K ε`), and bound the metric field of `Q` as in `gridStepM_upper_barrier`. -/
theorem metricField_shift_upper (hA : ∀ k ≤ N, 0 ≤ A k) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ) {R φmin φmax L Abar : ℝ}
    (hR : μ N - μ 0 ≤ R) (hφ : GridMetric N μ φ φmin φmax L) (hAbar : ∀ k < N, A k ≤ Abar)
    {hm : ℝ} (hh : 0 ≤ hm) (hcfl : MetricCFL N Δ ℓ hm R φmax L Abar 0)
    {a : ℝ} (ha : 0 ≤ a) (hℓa : ℓ * a ≤ 1) (hAa : ∀ k < N, a * (μ N - μ k) ≤ A k)
    {K : ℝ} (hK : ∀ k < N, φmax * (1 / ℓ + 2 * (μ N - μ 0) / (ℓ ^ 2 * Δ k))
      + L * (A k + (μ N - μ 0) / ℓ) ≤ K)
    {b T : ℕ → ℝ} {E ε : ℝ} (hE : 0 ≤ E) (hε : 0 ≤ ε)
    (hb : ∀ j ≤ N, μ j ≤ b j ∧ b j ≤ μ N) (hT : ∀ j ≤ N, |T j| ≤ ε)
    (hup : ∀ j ≤ N, b j + T j ≤ gridRestP N A Δ μ ℓ j + E) {k : ℕ} (hk : k < N)
    (hrk : gridRestP N A Δ μ ℓ k < μ N) :
    b k + T k + hm * φ k (b k) * gridField A Δ μ ℓ b k
      ≤ gridRestP N A Δ μ ℓ k + ((1 - hm * (φmin * a)) * E + hm * ((K + φmax / ℓ) * ε)) := by
  have hmem := gridRestP_mem hA hΔ hμ hℓ.le
  have hΔk := hΔ k hk
  have hAk := hA k hk.le
  have hμ0k := grid_mu_le hμ (Nat.zero_le k) hk.le
  have hμkN := grid_mu_le hμ hk.le le_rfl
  have hR0 : 0 ≤ R := by linarith [grid_mu_le hμ (Nat.zero_le N) le_rfl]
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le k) hk
  obtain ⟨hrk0, -⟩ := hmem k hk.le
  obtain ⟨hid, -⟩ := gridRestP_identity hA hΔ hk hrk
  have hφmin := hφ.min_pos
  have hφmax : 0 ≤ φmax := hφmin.le.trans (hφ.min_le_max hμ hN)
  have hha := metricCFL_rate_le hφ hμ hN hR0 (hAk.trans (hAbar k hk)) hℓ hh hcfl ha hℓa
  have h1a : 0 ≤ 1 - hm * (φmin * a) := by linarith
  set r := gridRestP N A Δ μ ℓ with hr
  set U : ℕ → ℝ := fun j => min (μ N) (r j + E - T j) with hU
  set Q : ℕ → ℝ := fun j => min (μ N) (r j + E) with hQ
  -- `b ≤ U`, both `U` and `Q` are feasible
  have hbU : ∀ j ≤ N, b j ≤ U j := fun j hj => le_min (hb j hj).2 (by linarith [hup j hj])
  have hUf : ∀ j ≤ N, μ j ≤ U j ∧ U j ≤ μ N := fun j hj =>
    ⟨(hb j hj).1.trans (hbU j hj), min_le_left _ _⟩
  have hQf : ∀ j ≤ N, μ j ≤ Q j ∧ Q j ≤ μ N := fun j hj =>
    ⟨le_min (grid_mu_le hμ hj le_rfl) (by linarith [(hmem j hj).1]), min_le_left _ _⟩
  -- monotonicity: from `b` to `U`
  have hmono : b k + hm * φ k (b k) * gridField A Δ μ ℓ b k
      ≤ U k + hm * φ k (U k) * gridField A Δ μ ℓ U k := by
    have hAk' : |A k| ≤ Abar + 0 := by
      rw [add_zero, abs_of_nonneg hAk]
      exact hAbar k hk
    have key := metric_mono_core (μk := μ k) (C := μ N) (φ := φ k) (a := A k) hΔk hℓ hh hAk'
      (by linarith : μ N - μ k ≤ R) hφmin (hφ.lower k hk) (hφ.upper k hk) hφ.lip_nonneg
      (hφ.lip k hk) hcfl.1 (hcfl.2 k hk) (hb k hk.le).1 (hbU k hk.le) (hUf k hk.le).2
      (hb (k + 1) hk).2 (hbU (k + 1) hk)
    unfold gridField
    exact key
  -- Lipschitz: `U` is within `ε` of `Q`
  have hQU : ∀ j ≤ N, |Q j - U j| ≤ ε := fun j hj => by
    have := abs_min_sub_min_le_max (μ N) (r j + E) (μ N) (r j + E - T j)
    rw [sub_self, abs_zero, show r j + E - (r j + E - T j) = T j by ring] at this
    exact this.trans (max_le hε (hT j hj))
  have hlip := metricField_lip (A := A) hφ hk hΔk hℓ hAk hμ0k (hQf k hk.le) (hUf k hk.le)
    (hQU k hk.le) (hQU (k + 1) hk)
  have hlipK : φ k (U k) * gridField A Δ μ ℓ U k
      ≤ φ k (Q k) * gridField A Δ μ ℓ Q k + K * ε := by
    have h1 := (abs_le.1 hlip).1
    have h2 := mul_le_mul_of_nonneg_right (hK k hk) hε
    linarith
  have hUT : U k + T k ≤ r k + E := by
    have := min_le_right (μ N) (r k + E - T k)
    linarith
  -- the metric field of the deterministic barrier `Q`
  have hφQ0 : 0 ≤ φ k (Q k) := hφmin.le.trans (hφ.lower k hk _ (hQf k hk.le).1 (hQf k hk.le).2)
  have hφQlo := hφ.lower k hk _ (hQf k hk.le).1 (hQf k hk.le).2
  have hφQup := hφ.upper k hk _ (hQf k hk.le).1 (hQf k hk.le).2
  have hmain : U k + T k + hm * φ k (Q k) * gridField A Δ μ ℓ Q k
      ≤ r k + ((1 - hm * (φmin * a)) * E + hm * (φmax * (ε / ℓ))) := by
    have hεℓ : 0 ≤ hm * (φmax * (ε / ℓ)) :=
      mul_nonneg hh (mul_nonneg hφmax (div_nonneg hε hℓ.le))
    rcases le_total (r k + E) (μ N) with hcase | hcase
    · -- case (i): the barrier is below the cap at `k`
      have hQk' : Q k = r k + E := min_eq_right hcase
      have hQk1 : Q (k + 1) ≤ r (k + 1) + E := min_le_right _ _
      have hg : (fun E => a * E) E * (μ N - μ k) ≤ E * A k := by
        have := mul_le_mul_of_nonneg_left (hAa k hk) hE
        simp only
        linarith
      have hf : gridField A Δ μ ℓ Q k ≤ -(a * E) + 0 := by
        have := gridField_le_of_upper (g := fun E => a * E) hΔk hℓ hid hrk0
          (by linarith : r k - μ k ≤ μ N - μ k) (by linarith : 0 < μ N - μ k) hE hg hQk' hQk1
        linarith
      have hφf := metric_weight_mul_le hφQlo hφQup hφQ0 (mul_nonneg ha hE) le_rfl hf
      have h2 := mul_le_mul_of_nonneg_left hφf hh
      have e1 : hm * φ k (Q k) * gridField A Δ μ ℓ Q k
          = hm * (φ k (Q k) * gridField A Δ μ ℓ Q k) := by ring
      have e2 : hm * (-(φmin * (a * E)) + φmax * 0) = -(hm * (φmin * a) * E) := by ring
      have e3 : (1 - hm * (φmin * a)) * E = E - hm * (φmin * a) * E := by ring
      linarith
    · -- case (iii): the barrier sits at the cap at `k`; the floor is active
      have hQk' : Q k = μ N := min_eq_left hcase
      have hQk1 : Q (k + 1) ≤ μ N := min_le_left _ _
      rw [gridField_eq_of_cap hΔk hℓ hQk' hQk1]
      obtain ⟨F, hFdef⟩ : ∃ F, F = min (μ N - r k + ε) E := ⟨_, rfl⟩
      have hF0 : 0 ≤ F := by rw [hFdef]; exact le_min (by linarith) hE
      have hFE : F ≤ E := by rw [hFdef]; exact min_le_right _ _
      have hFε : F ≤ μ N - r k + ε := by rw [hFdef]; exact min_le_left _ _
      have hUTF : U k + T k ≤ r k + F := by
        rw [hFdef]
        have hUT' : U k + T k ≤ μ N + ε := by
          have := min_le_left (μ N) (r k + E - T k)
          linarith [(abs_le.1 (hT k hk.le)).2]
        have := le_min (by linarith : U k + T k - r k ≤ μ N - r k + ε)
          (by linarith : U k + T k - r k ≤ E)
        linarith
      have hG : A k - (μ N - μ k) / ℓ ≤ -(a * F) + ε / ℓ := by
        have h1 : A k ≤ (r k - μ k) / ℓ := by
          rw [le_div_iff₀ hℓ]
          linarith [(gridRestP_identity hA hΔ hk hrk).2]
        have h2 : a * F ≤ F / ℓ := by
          rw [le_div_iff₀ hℓ]
          nlinarith
        have h3 : F / ℓ ≤ (μ N - r k + ε) / ℓ := div_le_div_of_nonneg_right hFε hℓ.le
        have h4 : (μ N - r k + ε) / ℓ = (μ N - μ k) / ℓ - (r k - μ k) / ℓ + ε / ℓ := by ring
        linarith
      have hφf := metric_weight_mul_le hφQlo hφQup hφQ0 (mul_nonneg ha hF0)
        (div_nonneg hε hℓ.le) hG
      have h5 := mul_le_mul_of_nonneg_left hφf hh
      have h6 := mul_le_mul_of_nonneg_left hFE h1a
      have e1 : hm * φ k (Q k) * (A k - (μ N - μ k) / ℓ)
          = hm * (φ k (Q k) * (A k - (μ N - μ k) / ℓ)) := by ring
      have e2 : hm * (-(φmin * (a * F)) + φmax * (ε / ℓ))
          = -(hm * (φmin * a) * F) + hm * (φmax * (ε / ℓ)) := by ring
      have e3 : (1 - hm * (φmin * a)) * F = F - hm * (φmin * a) * F := by ring
      linarith
  have h7 := mul_le_mul_of_nonneg_left hlipK hh
  have e4 : hm * ((K + φmax / ℓ) * ε) = hm * (K * ε) + hm * (φmax * (ε / ℓ)) := by ring
  have e5 : hm * φ k (U k) * gridField A Δ μ ℓ U k
      = hm * (φ k (U k) * gridField A Δ μ ℓ U k) := by ring
  have e6 : hm * φ k (Q k) * gridField A Δ μ ℓ Q k
      = hm * (φ k (Q k) * gridField A Δ μ ℓ Q k) := by ring
  have e7 : hm * (φ k (Q k) * gridField A Δ μ ℓ Q k + K * ε)
      = hm * (φ k (Q k) * gridField A Δ μ ℓ Q k) + hm * (K * ε) := by ring
  linarith

/-- **Shifted lower barrier (unclipped metric update).**  Let `b` be feasible and `T` a shift
with `|T j| ≤ ε` and `r − E ≤ b + T` on `[0, N]`.  Then
`r k − (1 − h φmin a) E − h (K + φmin a) ε ≤ b k + T k + h φ_k(b_k) G_k(b)`.  Proof: compare the
feasible smaller profile `L = max μ (r − E − T)` with `b` (monotonicity), `L` with the
deterministic barrier `P = max μ (r − E)` (Lipschitz bound, error `h K ε`), and bound the metric
field of `P` as in `gridStepM_lower_barrier`; on the anchor the value part is
`≥ max (μ k − ε) (r k − E)`, which costs only `h φmin a ε`. -/
theorem metricField_shift_lower (hA : ∀ k ≤ N, 0 ≤ A k) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ) {R φmin φmax L Abar : ℝ}
    (hR : μ N - μ 0 ≤ R) (hφ : GridMetric N μ φ φmin φmax L) (hAbar : ∀ k < N, A k ≤ Abar)
    {hm : ℝ} (hh : 0 ≤ hm) (hcfl : MetricCFL N Δ ℓ hm R φmax L Abar 0)
    {a : ℝ} (ha : 0 ≤ a) (hℓa : ℓ * a ≤ 1) (hAa : ∀ k < N, a * (μ N - μ k) ≤ A k)
    {K : ℝ} (hK : ∀ k < N, φmax * (1 / ℓ + 2 * (μ N - μ 0) / (ℓ ^ 2 * Δ k))
      + L * (A k + (μ N - μ 0) / ℓ) ≤ K)
    {b T : ℕ → ℝ} {E ε : ℝ} (hE : 0 ≤ E) (hε : 0 ≤ ε)
    (hb : ∀ j ≤ N, μ j ≤ b j ∧ b j ≤ μ N) (hT : ∀ j ≤ N, |T j| ≤ ε)
    (hlo : ∀ j ≤ N, gridRestP N A Δ μ ℓ j - E ≤ b j + T j) {k : ℕ} (hk : k < N) :
    gridRestP N A Δ μ ℓ k - ((1 - hm * (φmin * a)) * E + hm * ((K + φmin * a) * ε))
      ≤ b k + T k + hm * φ k (b k) * gridField A Δ μ ℓ b k := by
  have hmem := gridRestP_mem hA hΔ hμ hℓ.le
  have hΔk := hΔ k hk
  have hAk := hA k hk.le
  have hμ0k := grid_mu_le hμ (Nat.zero_le k) hk.le
  have hμkN := grid_mu_le hμ hk.le le_rfl
  have hR0 : 0 ≤ R := by linarith [grid_mu_le hμ (Nat.zero_le N) le_rfl]
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le k) hk
  obtain ⟨hrk0, hrkC⟩ := hmem k hk.le
  have hφmin := hφ.min_pos
  have hφmax : 0 ≤ φmax := hφmin.le.trans (hφ.min_le_max hμ hN)
  have hha := metricCFL_rate_le hφ hμ hN hR0 (hAk.trans (hAbar k hk)) hℓ hh hcfl ha hℓa
  have h1a : 0 ≤ 1 - hm * (φmin * a) := by linarith
  set r := gridRestP N A Δ μ ℓ with hr
  set Lb : ℕ → ℝ := fun j => max (μ j) (r j - E - T j) with hLb
  set P : ℕ → ℝ := fun j => max (μ j) (r j - E) with hP
  -- `Lb ≤ b`, both `Lb` and `P` are feasible
  have hLbb : ∀ j ≤ N, Lb j ≤ b j := fun j hj => max_le (hb j hj).1 (by linarith [hlo j hj])
  have hLf : ∀ j ≤ N, μ j ≤ Lb j ∧ Lb j ≤ μ N := fun j hj =>
    ⟨le_max_left _ _, (hLbb j hj).trans (hb j hj).2⟩
  have hPf : ∀ j ≤ N, μ j ≤ P j ∧ P j ≤ μ N := fun j hj =>
    ⟨le_max_left _ _, max_le (grid_mu_le hμ hj le_rfl) (by linarith [(hmem j hj).2])⟩
  -- monotonicity: from `Lb` to `b`
  have hmono : Lb k + hm * φ k (Lb k) * gridField A Δ μ ℓ Lb k
      ≤ b k + hm * φ k (b k) * gridField A Δ μ ℓ b k := by
    have hAk' : |A k| ≤ Abar + 0 := by
      rw [add_zero, abs_of_nonneg hAk]
      exact hAbar k hk
    have key := metric_mono_core (μk := μ k) (C := μ N) (φ := φ k) (a := A k) hΔk hℓ hh hAk'
      (by linarith : μ N - μ k ≤ R) hφmin (hφ.lower k hk) (hφ.upper k hk) hφ.lip_nonneg
      (hφ.lip k hk) hcfl.1 (hcfl.2 k hk) (hLf k hk.le).1 (hLbb k hk.le) (hb k hk.le).2
      (hLf (k + 1) hk).2 (hLbb (k + 1) hk)
    unfold gridField
    exact key
  -- Lipschitz: `Lb` is within `ε` of `P`
  have hPL : ∀ j ≤ N, |P j - Lb j| ≤ ε := fun j hj => by
    have := abs_max_sub_max_le_max (μ j) (r j - E) (μ j) (r j - E - T j)
    rw [sub_self, abs_zero, show r j - E - (r j - E - T j) = T j by ring] at this
    exact this.trans (max_le hε (hT j hj))
  have hlip := metricField_lip (A := A) hφ hk hΔk hℓ hAk hμ0k (hPf k hk.le) (hLf k hk.le)
    (hPL k hk.le) (hPL (k + 1) hk)
  have hlipK : φ k (P k) * gridField A Δ μ ℓ P k - K * ε
      ≤ φ k (Lb k) * gridField A Δ μ ℓ Lb k := by
    have h1 := (abs_le.1 hlip).2
    have h2 := mul_le_mul_of_nonneg_right (hK k hk) hε
    linarith
  have hLT1 : r k - E ≤ Lb k + T k := by
    have := le_max_right (μ k) (r k - E - T k)
    linarith
  have hLT2 : μ k - ε ≤ Lb k + T k := by
    have := le_max_left (μ k) (r k - E - T k)
    linarith [(abs_le.1 (hT k hk.le)).1]
  -- the metric field of the deterministic barrier `P`
  have hφP0 : 0 ≤ φ k (P k) := hφmin.le.trans (hφ.lower k hk _ (hPf k hk.le).1 (hPf k hk.le).2)
  have hφPlo := hφ.lower k hk _ (hPf k hk.le).1 (hPf k hk.le).2
  have hφPup := hφ.upper k hk _ (hPf k hk.le).1 (hPf k hk.le).2
  have hmain : r k - ((1 - hm * (φmin * a)) * E + hm * (φmin * a * ε))
      ≤ Lb k + T k + hm * φ k (P k) * gridField A Δ μ ℓ P k := by
    have haε : 0 ≤ hm * (φmin * a * ε) := mul_nonneg hh (mul_nonneg (mul_nonneg hφmin.le ha) hε)
    rcases le_total (μ k) (r k - E) with hcase | hcase
    · -- case (iii): the barrier is active at `k`
      have hPk' : P k = r k - E := max_eq_right hcase
      have hPμ : μ k ≤ P k := le_max_left _ _
      have hPk1 : r (k + 1) - E ≤ P (k + 1) := le_max_right _ _
      have hgf : a * E ≤ gridField A Δ μ ℓ P k := by
        rcases hrkC.lt_or_eq with hlt | heq
        · obtain ⟨hid, -⟩ := gridRestP_identity hA hΔ hk hlt
          have hg : (fun E => a * E) E * (μ N - μ k) ≤ E * A k := by
            have := mul_le_mul_of_nonneg_left (hAa k hk) hE
            simp only
            linarith
          exact gridField_ge_of_lower (g := fun E => a * E) hΔk hℓ hid
            (by linarith : r k - μ k ≤ μ N - μ k) (by linarith : 0 < μ N - μ k) hE hg hPk' hPμ
            hPk1
        · have htop := gridRestP_top_floor hA hΔ hμ hℓ.le hk.le heq
          have h1 := gridField_ge_of_lower_cap (b := P) hΔk hℓ htop (by rw [hPk', heq]) hPμ
          have h2 : a * E ≤ E / ℓ := by
            rw [le_div_iff₀ hℓ]
            nlinarith
          linarith
      have hφf := metric_weight_mul_ge hφPlo hφPup hφP0 (mul_nonneg ha hE) le_rfl
        (by linarith : a * E - 0 ≤ gridField A Δ μ ℓ P k)
      have h3 := mul_le_mul_of_nonneg_left hφf hh
      have e1 : hm * φ k (P k) * gridField A Δ μ ℓ P k
          = hm * (φ k (P k) * gridField A Δ μ ℓ P k) := by ring
      have e2 : hm * (φmin * (a * E) - φmax * 0) = hm * (φmin * a) * E := by ring
      have e3 : (1 - hm * (φmin * a)) * E = E - hm * (φmin * a) * E := by ring
      linarith
    · -- case (iv): the barrier sits on the anchor at `k`
      have hPk' : P k = μ k := max_eq_left hcase
      rw [gridField_of_anchor hPk']
      have hAd : a * (r k - μ k) ≤ A k :=
        (mul_le_mul_of_nonneg_left (by linarith : r k - μ k ≤ μ N - μ k) ha).trans (hAa k hk)
      -- the weight on the anchor is at least `φmin`
      have hφA : φmin * (a * (r k - μ k)) ≤ φ k (P k) * A k :=
        (mul_le_mul_of_nonneg_left hAd hφmin.le).trans
          (mul_le_mul_of_nonneg_right hφPlo hAk)
      have h3 := mul_le_mul_of_nonneg_left hφA hh
      have e1 : hm * φ k (P k) * A k = hm * (φ k (P k) * A k) := by ring
      rcases le_total (r k - μ k + ε) E with hF | hF
      · have h4 := mul_le_mul_of_nonneg_left hF h1a
        have e2 : hm * (φmin * (a * (r k - μ k))) = hm * (φmin * a) * (r k - μ k) := by ring
        have e3 : (1 - hm * (φmin * a)) * (r k - μ k + ε)
            = (r k - μ k + ε) - hm * (φmin * a) * (r k - μ k) - hm * (φmin * a * ε) := by ring
        linarith
      · have h4 : hm * (φmin * a) * (E - ε) ≤ hm * (φmin * a) * (r k - μ k) :=
          mul_le_mul_of_nonneg_left (by linarith)
            (mul_nonneg hh (mul_nonneg hφmin.le ha))
        have e2 : hm * (φmin * (a * (r k - μ k))) = hm * (φmin * a) * (r k - μ k) := by ring
        have e3 : (1 - hm * (φmin * a)) * E = E - hm * (φmin * a) * E := by ring
        have e4 : hm * (φmin * a) * (E - ε) = hm * (φmin * a) * E - hm * (φmin * a * ε) := by
          ring
        linarith
  have h7 := mul_le_mul_of_nonneg_left hlipK hh
  have e5 : hm * ((K + φmin * a) * ε) = hm * (K * ε) + hm * (φmin * a * ε) := by ring
  have e6 : hm * φ k (Lb k) * gridField A Δ μ ℓ Lb k
      = hm * (φ k (Lb k) * gridField A Δ μ ℓ Lb k) := by ring
  have e7 : hm * φ k (P k) * gridField A Δ μ ℓ P k
      = hm * (φ k (P k) * gridField A Δ μ ℓ P k) := by ring
  have e8 : hm * (φ k (P k) * gridField A Δ μ ℓ P k - K * ε)
      = hm * (φ k (P k) * gridField A Δ μ ℓ P k) - hm * (K * ε) := by ring
  linarith

end Shifted

/-! ### Theorem 5(a) in a separable geometry -/

section Convergence

variable {N : ℕ} {A Δ μ : ℕ → ℝ} {φ : ℕ → ℝ → ℝ} {ℓ : ℝ}

/-- **One step of the shifted envelope.**  If the shifted profile `b + T` is within `E` of the
rest point on `[0, N]`, `|T j| ≤ ε`, and the shift moves by the additive noise,
`T k = h ζ k + T'` with `|T'| ≤ ε'`, then the new shifted price `gridStepMA h ζ b k + T'` is
within `max ε' ((1 − h φmin a) E + h (K + φmin a + φmax/ℓ) ε)` of `r k`. -/
theorem gridStepMA_shift_env (hA : ∀ k ≤ N, 0 ≤ A k) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ) {R φmin φmax L Abar : ℝ}
    (hR : μ N - μ 0 ≤ R) (hφ : GridMetric N μ φ φmin φmax L) (hAbar : ∀ k < N, A k ≤ Abar)
    {hm : ℝ} (hh : 0 ≤ hm) (hcfl : MetricCFL N Δ ℓ hm R φmax L Abar 0)
    {a : ℝ} (ha : 0 ≤ a) (hℓa : ℓ * a ≤ 1) (hAa : ∀ k < N, a * (μ N - μ k) ≤ A k)
    {K : ℝ} (hK : ∀ k < N, φmax * (1 / ℓ + 2 * (μ N - μ 0) / (ℓ ^ 2 * Δ k))
      + L * (A k + (μ N - μ 0) / ℓ) ≤ K)
    {b T : ℕ → ℝ} {E ε ε' T' : ℝ} {ζ : ℕ → ℝ} (hE : 0 ≤ E) (hε : 0 ≤ ε)
    (hb : ∀ j ≤ N, μ j ≤ b j ∧ b j ≤ μ N) (hT : ∀ j ≤ N, |T j| ≤ ε)
    (henv : ∀ j ≤ N, |b j + T j - gridRestP N A Δ μ ℓ j| ≤ E) {k : ℕ} (hk : k < N)
    (hT' : |T'| ≤ ε') (hTk : T k = hm * ζ k + T') :
    |gridStepMA N A Δ μ φ ℓ hm ζ b k + T' - gridRestP N A Δ μ ℓ k|
      ≤ max ε' ((1 - hm * (φmin * a)) * E + hm * ((K + φmin * a + φmax / ℓ) * ε)) := by
  have hmem := gridRestP_mem hA hΔ hμ hℓ.le
  obtain ⟨hrk0, hrkC⟩ := hmem k hk.le
  have hμkN := grid_mu_le hμ hk.le le_rfl
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le k) hk
  have hφmin := hφ.min_pos
  have hφmax : 0 ≤ φmax := hφmin.le.trans (hφ.min_le_max hμ hN)
  have hup : ∀ j ≤ N, b j + T j ≤ gridRestP N A Δ μ ℓ j + E := fun j hj => by
    linarith [(abs_le.1 (henv j hj)).2]
  have hlo : ∀ j ≤ N, gridRestP N A Δ μ ℓ j - E ≤ b j + T j := fun j hj => by
    linarith [(abs_le.1 (henv j hj)).1]
  have hlow := metricField_shift_lower hA hΔ hμ hℓ hR hφ hAbar hh hcfl ha hℓa hAa hK hE hε hb
    hT hlo hk
  rw [gridStepMA_of_lt hk]
  set r := gridRestP N A Δ μ ℓ with hr
  set x := b k + hm * φ k (b k) * gridField A Δ μ ℓ b k + hm * ζ k with hx
  have hxT : x + T' = b k + T k + hm * φ k (b k) * gridField A Δ μ ℓ b k := by
    rw [hx, hTk]
    ring
  have hT'' := abs_le.1 hT'
  have hεℓ : 0 ≤ hm * (φmax * (ε / ℓ)) := mul_nonneg hh (mul_nonneg hφmax (div_nonneg hε hℓ.le))
  have haε : 0 ≤ hm * (φmin * a * ε) := mul_nonneg hh (mul_nonneg (mul_nonneg hφmin.le ha) hε)
  have e1 : hm * ((K + φmin * a + φmax / ℓ) * ε)
      = hm * ((K + φmax / ℓ) * ε) + hm * (φmin * a * ε) := by ring
  have e2 : hm * ((K + φmin * a + φmax / ℓ) * ε)
      = hm * ((K + φmin * a) * ε) + hm * (φmax * (ε / ℓ)) := by ring
  set Ψ := (1 - hm * (φmin * a)) * E + hm * ((K + φmin * a + φmax / ℓ) * ε) with hΨ
  have hΨ1 := le_max_left ε' Ψ
  have hΨ2 := le_max_right ε' Ψ
  rw [abs_le]
  constructor
  · -- lower bound: `clip ≥ min (μ N) x`
    have hc : min (μ N) x ≤ clip (μ k) (μ N) x := le_clip (min_le_left _ _) (min_le_right _ _)
    rcases le_total (μ N) x with hcx | hcx
    · rw [min_eq_left hcx] at hc
      linarith
    · rw [min_eq_right hcx] at hc
      linarith
  · -- upper bound
    rcases hrkC.lt_or_eq with hlt | heq
    · have hupp := metricField_shift_upper hA hΔ hμ hℓ hR hφ hAbar hh hcfl ha hℓa hAa hK hE hε
        hb hT hup hk hlt
      have hc : clip (μ k) (μ N) x ≤ max (μ k) x := clip_le_max
      rcases le_total (μ k) x with hcx | hcx
      · rw [max_eq_right hcx] at hc
        linarith
      · rw [max_eq_left hcx] at hc
        linarith
    · have hc : clip (μ k) (μ N) x ≤ μ N := clip_le_hi hμkN
      linarith

/-- **Theorem 5(a) in a separable geometry, additive noise.**  Let `A ≥ 0` on `[0, N]` with `A k > 0`
below the top, `A k ≤ Ā`, `Δ > 0`, `μ` non-decreasing, `ℓ > 0`, `R ≥ μ N − μ 0`, weights with the
grid metric bounds, steps `h m ≥ 0` with the metric CFL condition
`MetricCFL N Δ ℓ (h m) R φmax L Ā 0` and `∑ h = ∞`, and additive noise whose weighted partial
sums `∑_{m<n} h m ζ m k` converge (conditionally) for every `k < N`.  Then from every feasible
start the additive-noise metric iterates converge to the rest point. -/
theorem gridIterVMA_tendsto (hA : ∀ k ≤ N, 0 ≤ A k) (hApos : ∀ k < N, 0 < A k)
    (hΔ : ∀ k < N, 0 < Δ k) (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ)
    {R φmin φmax L Abar : ℝ} (hR : μ N - μ 0 ≤ R) (hφ : GridMetric N μ φ φmin φmax L)
    (hAbar : ∀ k < N, A k ≤ Abar) {h : ℕ → ℝ} (hh : ∀ m, 0 ≤ h m)
    (hcfl : ∀ m, MetricCFL N Δ ℓ (h m) R φmax L Abar 0) (hsum : ¬ Summable h)
    {ζ : ℕ → ℕ → ℝ}
    (hζ : ∀ k < N, ∃ S, Tendsto (fun n => ∑ m ∈ Finset.range n, h m * ζ m k) atTop (𝓝 S))
    {b₀ : ℕ → ℝ} (hb₀ : ∀ k ≤ N, μ k ≤ b₀ k ∧ b₀ k ≤ μ N) :
    ∀ k ≤ N, Tendsto (fun m => gridIterVMA N A Δ μ φ ℓ h ζ b₀ m k) atTop
      (𝓝 (gridRestP N A Δ μ ℓ k)) := by
  classical
  rcases Nat.eq_zero_or_pos N with hN0 | hN
  · -- the degenerate grid: the only type sits at the cap
    subst hN0
    intro k hk
    obtain rfl : k = 0 := Nat.le_zero.1 hk
    have hconst : ∀ m, gridIterVMA 0 A Δ μ φ ℓ h ζ b₀ m 0 = gridRestP 0 A Δ μ ℓ 0 := by
      intro m
      rw [gridRestP_top]
      cases m with
      | zero => exact le_antisymm (hb₀ 0 le_rfl).2 (hb₀ 0 le_rfl).1
      | succ m =>
        rw [gridIterVMA_succ]
        exact gridStepMA_of_ge le_rfl
    exact tendsto_const_nhds.congr fun m => (hconst m).symm
  choose! S hS using hζ
  have hmem := gridRestP_mem hA hΔ hμ hℓ.le
  have hμ0N : μ 0 ≤ μ N := grid_mu_le hμ (Nat.zero_le N) le_rfl
  have hR0 : 0 ≤ R := by linarith
  have hφmin := hφ.min_pos
  have hφmax : 0 ≤ φmax := hφmin.le.trans (hφ.min_le_max hμ hN)
  have hAbar0 : 0 ≤ Abar := (hA 0 (Nat.zero_le N)).trans (hAbar 0 hN)
  -- the tail sums `T m k = ∑_{j ≥ m} h j ζ j k`
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ → ℕ → ℝ, ∀ m k,
      T m k = if k < N then S k - ∑ j ∈ Finset.range m, h j * ζ j k else 0 :=
    ⟨_, fun _ _ => rfl⟩
  have hTN : ∀ m, T m N = 0 := fun m => by rw [hTdef, ite_eq_right (lt_irrefl N)]
  have hTsucc : ∀ m, ∀ k < N, T m k = h m * ζ m k + T (m + 1) k := by
    intro m k hk
    rw [hTdef, hTdef, ite_eq_left hk, ite_eq_left hk, Finset.sum_range_succ]
    ring
  have hTlim : ∀ k < N, Tendsto (fun m => T m k) atTop (𝓝 0) := by
    intro k hk
    have := (tendsto_const_nhds (x := S k)).sub (hS k hk)
    rw [sub_self] at this
    refine this.congr (fun m => ?_)
    rw [hTdef, ite_eq_left hk]
  -- their size `ε m = ∑_k |T m k|`
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℕ → ℝ, ∀ m, ε m = ∑ k ∈ Finset.range N, |T m k| :=
    ⟨_, fun _ => rfl⟩
  have hε0 : ∀ m, 0 ≤ ε m := fun m => by
    rw [hεdef]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hεT : ∀ m, ∀ k ≤ N, |T m k| ≤ ε m := by
    intro m k hk
    rcases hk.lt_or_eq with hk | rfl
    · rw [hεdef]
      exact Finset.single_le_sum (f := fun j => |T m j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hk)
    · rw [hTN, abs_zero]
      exact hε0 m
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.range N)
      (fun k hk => (hTlim k (Finset.mem_range.1 hk)).abs)
    simp only [abs_zero, Finset.sum_const_zero] at this
    exact this.congr (fun m => (hεdef m).symm)
  -- the constants
  obtain ⟨a, ha, hℓa, hAa⟩ := grid_exists_rate (μ := μ) hApos hℓ
  obtain ⟨K, hK0, hK⟩ := grid_exists_bound (fun k => φmax * (1 / ℓ + 2 * (μ N - μ 0)
    / (ℓ ^ 2 * Δ k)) + L * (A k + (μ N - μ 0) / ℓ)) N
  have hK₂ : 0 ≤ K + φmin * a + φmax / ℓ := by
    have := mul_pos hφmin ha
    have := div_nonneg hφmax hℓ.le
    linarith
  set E := gridEnvV (μ N - μ 0 + ε 0) (φmin * a) (K + φmin * a + φmax / ℓ) h ε with hE
  have hE0 : ∀ m, 0 ≤ E m := gridEnvV_nonneg (by linarith [hε0 0]) hε0
  set β := gridIterVMA N A Δ μ φ ℓ h ζ b₀ with hβ
  have hfeas : ∀ m, ∀ k ≤ N, μ k ≤ β m k ∧ β m k ≤ μ N := gridIterVMA_mem hμ hb₀
  -- the envelope theorem for the shifted iterates `β + T`
  have henv : ∀ m, ∀ k ≤ N, |β m k + T m k - gridRestP N A Δ μ ℓ k| ≤ E m := by
    intro m
    induction m with
    | zero =>
      intro k hk
      have h1 := hb₀ k hk
      have h2 := hmem k hk
      have h3 := abs_le.1 (hεT 0 k hk)
      have h4 := grid_mu_le hμ (Nat.zero_le k) hk
      have h5 : E 0 = μ N - μ 0 + ε 0 := rfl
      rw [abs_le, h5]
      simp only [hβ, gridIterVMA_zero]
      constructor <;> linarith
    | succ m ih =>
      intro k hk
      rcases hk.lt_or_eq with hk | hkN
      · have hstep := gridStepMA_shift_env hA hΔ hμ hℓ hR hφ hAbar (hh m) (hcfl m) ha.le hℓa hAa
          hK (hE0 m) (hε0 m) (hfeas m) (hεT m) ih hk (hεT (m + 1) k hk.le) (hTsucc m k hk)
        have h5 : E (m + 1) = max (ε (m + 1))
            ((1 - h m * (φmin * a)) * E m + h m * ((K + φmin * a + φmax / ℓ) * ε m)) := rfl
        rw [h5]
        exact hstep
      · have h1 : β (m + 1) N = μ N := by
          simp only [hβ, gridIterVMA_succ]
          exact gridStepMA_of_ge le_rfl
        rw [hkN, h1, hTN, gridRestP_top, add_zero, sub_self, abs_zero]
        exact hE0 _
  -- conclusion
  have hElim : Tendsto E atTop (𝓝 0) :=
    grid_env_tendsto_zero (mul_pos hφmin ha) hK₂ hh
      (fun m => metricCFL_rate_le hφ hμ hN hR0 hAbar0 hℓ (hh m) (hcfl m) ha.le hℓa) hsum hεlim
      hE0 (fun m => le_rfl)
  intro k hk
  have hbound : ∀ m, |β m k - gridRestP N A Δ μ ℓ k| ≤ E m + ε m := fun m => by
    have h1 := henv m k hk
    have h2 := hεT m k hk
    calc |β m k - gridRestP N A Δ μ ℓ k|
        = |(β m k + T m k - gridRestP N A Δ μ ℓ k) - T m k| := by ring_nf
      _ ≤ |β m k + T m k - gridRestP N A Δ μ ℓ k| + |T m k| := abs_sub _ _
      _ ≤ E m + ε m := add_le_add h1 h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) (by simpa using hElim.add hεlim)
  rw [Real.norm_eq_abs]
  exact hbound m

/-- **Theorem 5(a) in a separable geometry.**  Under the hypotheses of
`gridIterVMA_tendsto`, if the series of the effective noise `ζ m k = φ_k(β^m_k) ξ m k` along
the trajectory, `∑_m h m φ_k(β^m_k) ξ m k`, converge (conditionally) for every `k < N`, then
from every feasible start the metric iterates `β^m` converge to the rest point. -/
theorem gridIterVM_tendsto (hA : ∀ k ≤ N, 0 ≤ A k) (hApos : ∀ k < N, 0 < A k)
    (hΔ : ∀ k < N, 0 < Δ k) (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ)
    {R φmin φmax L Abar : ℝ} (hR : μ N - μ 0 ≤ R) (hφ : GridMetric N μ φ φmin φmax L)
    (hAbar : ∀ k < N, A k ≤ Abar) {h : ℕ → ℝ} (hh : ∀ m, 0 ≤ h m)
    (hcfl : ∀ m, MetricCFL N Δ ℓ (h m) R φmax L Abar 0) (hsum : ¬ Summable h)
    {ξ : ℕ → ℕ → ℝ} {b₀ : ℕ → ℝ}
    (hξ : ∀ k < N, ∃ S, Tendsto (fun n => ∑ m ∈ Finset.range n,
      h m * (φ k (gridIterVM N A Δ μ φ ℓ h ξ b₀ m k) * ξ m k)) atTop (𝓝 S))
    (hb₀ : ∀ k ≤ N, μ k ≤ b₀ k ∧ b₀ k ≤ μ N) :
    ∀ k ≤ N, Tendsto (fun m => gridIterVM N A Δ μ φ ℓ h ξ b₀ m k) atTop
      (𝓝 (gridRestP N A Δ μ ℓ k)) := by
  intro k hk
  have := gridIterVMA_tendsto hA hApos hΔ hμ hℓ hR hφ hAbar hh hcfl hsum
    (ζ := fun m k => φ k (gridIterVM N A Δ μ φ ℓ h ξ b₀ m k) * ξ m k) hξ hb₀ k hk
  rw [← gridIterVM_eq_gridIterVMA] at this
  exact this

/-- **Absolutely summable noise.**  The hypothesis of `gridIterVM_tendsto` on the effective
noise holds as soon as `∑_m h m |ξ m k| < ∞` for every `k < N`: the iterates are feasible and
the weights are bounded by `φmax` there, so the effective series converge absolutely. -/
theorem gridIterVM_tendsto_of_summable (hA : ∀ k ≤ N, 0 ≤ A k) (hApos : ∀ k < N, 0 < A k)
    (hΔ : ∀ k < N, 0 < Δ k) (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ)
    {R φmin φmax L Abar : ℝ} (hR : μ N - μ 0 ≤ R) (hφ : GridMetric N μ φ φmin φmax L)
    (hAbar : ∀ k < N, A k ≤ Abar) {h : ℕ → ℝ} (hh : ∀ m, 0 ≤ h m)
    (hcfl : ∀ m, MetricCFL N Δ ℓ (h m) R φmax L Abar 0) (hsum : ¬ Summable h)
    {ξ : ℕ → ℕ → ℝ} (hξ : ∀ k < N, Summable (fun m => h m * |ξ m k|))
    {b₀ : ℕ → ℝ} (hb₀ : ∀ k ≤ N, μ k ≤ b₀ k ∧ b₀ k ≤ μ N) :
    ∀ k ≤ N, Tendsto (fun m => gridIterVM N A Δ μ φ ℓ h ξ b₀ m k) atTop
      (𝓝 (gridRestP N A Δ μ ℓ k)) := by
  refine gridIterVM_tendsto hA hApos hΔ hμ hℓ hR hφ hAbar hh hcfl hsum (fun k hk => ?_) hb₀
  have hfeas := gridIterVM_mem (A := A) (Δ := Δ) (φ := φ) (ℓ := ℓ) (h := h) (ξ := ξ) hμ hb₀
  have hs : Summable (fun m => h m * (φ k (gridIterVM N A Δ μ φ ℓ h ξ b₀ m k) * ξ m k)) := by
    refine Summable.of_norm_bounded ((hξ k hk).mul_left φmax) (fun m => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hh m)]
    have h1 := hφ.abs_le hk (hfeas m k hk.le)
    calc h m * (|φ k (gridIterVM N A Δ μ φ ℓ h ξ b₀ m k)| * |ξ m k|)
        ≤ h m * (φmax * |ξ m k|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (hh m)
      _ = φmax * (h m * |ξ m k|) := by ring
  exact ⟨_, hs.hasSum.tendsto_sum_nat⟩

end Convergence

end MobiusPricingGames
