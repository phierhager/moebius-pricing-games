/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Convergence.Mirror.Theorem
import MobiusPricingGames.Grid.Mirror.Learning

/-!
# Learning from non-monotone initial strategies

Paper: Corollary 2, Theorem 4.

The theorems of the paper start from a feasible strategy: continuous, nondecreasing, between
the anchor and the cap.  Here the initial strategy `b` is only continuous with
`μ ≤ b ≤ μ(1)`; it need not be monotone.  A type priced above some higher type sees a
nonpositive slope, where the singular Hamiltonian is `−∞`, so it drops instantly: the learning
limit from `b` is the solution from the **lower monotone envelope**
`b♭(c) = inf_{s ∈ [c,1]} b(s)` (`lowerEnv`).

## Results

* **The envelope** (`lowerEnv_spec`, `lowerEnv_le`, `lowerEnv_mono`, `lowerEnv_uniform`,
  `PricingGame.feasible_lowerEnv`): `b♭` is attained, lies below `b`, is nondecreasing, has the
  modulus of continuity of `b`, and is a feasible strategy (`μ ≤ b♭ ≤ b ≤ μ(1)`).
* **Drift and suffix barrier on a grid** (`gridIterM_le_drift`, `gridIterM_le_suffix`): under
  the grid metric bounds and the metric CFL condition, from every feasible (not necessarily
  monotone) start, `b^m_k ≤ b^0_j + m h φmax (Ā + η) + 2 ℓ (Ā + η) + (1 − h φmin/ℓ)^m R` for
  all `k ≤ j ≤ N`.  The barrier `U = b^0_j + …` is flat in `k`, so at the barrier the floor is
  active and the type relaxes at rate `h φmin/ℓ`; monotonicity of the update in the own price
  and in the neighbour (`metric_mono_core`) handles all prices below the barrier at once.
* **Stability of the step under upward shifts** (`gridStepM_le_add`, `gridIterM_le_add`): if
  the damping `z ↦ φ_k(z)(z − μ_k)` is nondecreasing, `Y ≤ Z + δ` gives
  `S(Y) ≤ S(Z) + δ (1 + h L (Ā + η))`; for `φ ≡ 1` the factor is `1`.
* **Comparison and time shift** (`gridIterM_mono`, `gridIterM_add`).
* **Theorem 4 from non-monotone data** (`PricingGame.metric_scheme_converges_lowerEnv`): on
  every sequence of grids and in every separable geometry, under the hypotheses of
  `PricingGame.metric_scheme_converges`, Algorithm 1 started at `b(c^N_k)` converges to the
  solution `β` from `b♭`, uniformly on the grid points with `τ ≤ m h_N ≤ T`, for every `τ > 0`.
  The lower half holds down to `τ = 0` (`PricingGame.metric_scheme_lower_lowerEnv`).
* **Grid learning** (`PricingGame.metric_grid_learning_nonmonotone`): Theorem 3(b)
  (`gridIterM_envelope`) and `PricingGame.metric_grid_learning` only require feasibility
  `μ_k ≤ b^0_k ≤ μ_N` of the start, so they already apply to non-monotone starts; the corollary
  records this for samples of a continuous `b`.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology

/-! ### The lower monotone envelope -/

section Envelope

/-- **The lower monotone envelope** `b♭(c) = inf_{s ∈ [c, 1]} b(s)`. -/
noncomputable def lowerEnv (b : ℝ → ℝ) (c : ℝ) : ℝ := sInf (b '' Icc c 1)

variable {b : ℝ → ℝ}

/-- The infimum defining `b♭(c)` is attained. -/
theorem lowerEnv_spec (hb : ContinuousOn b (Icc 0 1)) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ∃ s ∈ Icc c 1, lowerEnv b c = b s ∧ ∀ x ∈ Icc c 1, b s ≤ b x := by
  have hsub : Icc c 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hc.1
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hc.2) (hb.mono hsub)
  have hmin' : ∀ x ∈ Icc c 1, b s ≤ b x := fun x hx => isMinOn_iff.1 hmin x hx
  refine ⟨s, hs, ?_, hmin'⟩
  apply IsLeast.csInf_eq
  exact ⟨mem_image_of_mem b hs, by rintro _ ⟨x, hx, rfl⟩; exact hmin' x hx⟩

theorem lowerEnv_le (hb : ContinuousOn b (Icc 0 1)) {c x : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc c 1) : lowerEnv b c ≤ b x := by
  obtain ⟨s, -, hs, hmin⟩ := lowerEnv_spec hb hc
  rw [hs]
  exact hmin x hx

theorem le_lowerEnv (hb : ContinuousOn b (Icc 0 1)) {c y : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hy : ∀ x ∈ Icc c 1, y ≤ b x) : y ≤ lowerEnv b c := by
  obtain ⟨s, hs, hs', -⟩ := lowerEnv_spec hb hc
  rw [hs']
  exact hy s hs

theorem lowerEnv_mono (hb : ContinuousOn b (Icc 0 1)) {c c' : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hc' : c' ∈ Icc (0 : ℝ) 1) (hcc : c ≤ c') : lowerEnv b c ≤ lowerEnv b c' := by
  obtain ⟨s, hs, hs', -⟩ := lowerEnv_spec hb hc'
  rw [hs']
  exact lowerEnv_le hb hc ⟨hcc.trans hs.1, hs.2⟩

/-- The envelope inherits the modulus of continuity of `b`. -/
theorem lowerEnv_uniform (hb : ContinuousOn b (Icc 0 1)) {ε δ : ℝ}
    (hδ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |x - y| < δ → |b x - b y| < ε)
    {c c' : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hc' : c' ∈ Icc (0 : ℝ) 1) (hcc : |c - c'| < δ) :
    |lowerEnv b c - lowerEnv b c'| < ε := by
  have hε : 0 < ε :=
    (abs_nonneg _).trans_lt (hδ c hc c hc (by simpa using (abs_nonneg _).trans_lt hcc))
  -- the one-sided estimate for `x ≤ y`
  have key : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≤ y → |x - y| < δ →
      lowerEnv b y - ε < lowerEnv b x := by
    intro x hx y hy hxy hxyδ
    obtain ⟨s, hs, hs', -⟩ := lowerEnv_spec hb hx
    rw [hs']
    rcases le_total y s with hys | hsy
    · linarith [lowerEnv_le hb hy ⟨hys, hs.2⟩]
    · have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans hs.1, hs.2⟩
      have h1 : |s - y| < δ := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hxyδ
        linarith [hs.1]
      have h2 := (abs_lt.1 (hδ s hs01 y hy h1)).1
      linarith [lowerEnv_le hb hy ⟨le_rfl, hy.2⟩]
  rw [abs_lt]
  rcases le_total c c' with h | h
  · exact ⟨by linarith [key c hc c' hc' h hcc], by linarith [lowerEnv_mono hb hc hc' h]⟩
  · have := key c' hc' c hc h (by rwa [abs_sub_comm])
    exact ⟨by linarith [lowerEnv_mono hb hc' hc h], by linarith⟩

theorem lowerEnv_continuousOn (hb : ContinuousOn b (Icc 0 1)) :
    ContinuousOn (lowerEnv b) (Icc 0 1) := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous hb
  rw [Metric.uniformContinuousOn_iff] at hu
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  obtain ⟨δ, hδ, hδb⟩ := hu ε hε
  refine ⟨δ, hδ, fun y hy hyx => ?_⟩
  rw [Real.dist_eq] at hyx ⊢
  exact lowerEnv_uniform hb (fun u hu v hv huv => by
    have := hδb u hu v hv (by rwa [Real.dist_eq]); rwa [Real.dist_eq] at this) hy hx hyx

/-- **The lower monotone envelope of an admissible strategy is feasible**, and lies below it. -/
theorem PricingGame.feasible_lowerEnv (G : PricingGame) (hb : ContinuousOn b (Icc 0 1))
    (hbμ : ∀ c ∈ Icc (0 : ℝ) 1, G.μ c ≤ b c ∧ b c ≤ G.μ 1) :
    G.Feasible (lowerEnv b) ∧ ∀ c ∈ Icc (0 : ℝ) 1, lowerEnv b c ≤ b c := by
  have hle : ∀ c ∈ Icc (0 : ℝ) 1, lowerEnv b c ≤ b c := fun c hc =>
    lowerEnv_le hb hc ⟨le_rfl, hc.2⟩
  refine ⟨⟨lowerEnv_continuousOn hb, fun c hc c' hc' hcc => lowerEnv_mono hb hc hc' hcc,
    fun c hc => ⟨le_lowerEnv hb hc fun x hx => ?_, (hle c hc).trans (hbμ c hc).2⟩⟩, hle⟩
  have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨hc.1.trans hx.1, hx.2⟩
  exact (G.hμ hc hx01 hx.1).trans (hbμ x hx01).1

end Envelope

/-! ### Algorithm 1 from a non-monotone start -/

section Grid

variable {N : ℕ} {A Δ μ : ℕ → ℝ} {φ : ℕ → ℝ → ℝ} {ℓ h : ℝ}

/-- A clipped value moves by at most an upward shift. -/
theorem clip_add_le {lo hi x t : ℝ} (ht : 0 ≤ t) : clip lo hi (x + t) ≤ clip lo hi x + t := by
  unfold clip
  apply max_le
  · linarith [le_max_left lo (min hi x)]
  · have h1 : min hi (x + t) ≤ min hi x + t := by
      rcases le_total hi x with h | h
      · rw [min_eq_left h]; linarith [min_le_left hi (x + t)]
      · rw [min_eq_right h]; linarith [min_le_right hi (x + t)]
    linarith [le_max_right lo (min hi x)]

/-- **Comparison for the iterates**: feasible starts `b₀ ≤ b₀'` give ordered iterates. -/
theorem gridIterM_mono {R φmin φmax L Abar η : ℝ}
    (hA : ∀ k ≤ N, 0 ≤ A k) (hAbar : ∀ k < N, A k ≤ Abar) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ) (hh : 0 ≤ h) (hR : μ N - μ 0 ≤ R)
    (hφ : GridMetric N μ φ φmin φmax L) (hcfl : MetricCFL N Δ ℓ h R φmax L Abar η)
    {ξ : ℕ → ℕ → ℝ} (hξ : ∀ m, ∀ k < N, |ξ m k| ≤ η) {b₀ b₀' : ℕ → ℝ}
    (hb₀ : ∀ k ≤ N, μ k ≤ b₀ k ∧ b₀ k ≤ μ N) (hb₀' : ∀ k ≤ N, μ k ≤ b₀' k ∧ b₀' k ≤ μ N)
    (hbb : ∀ k ≤ N, b₀ k ≤ b₀' k) (m : ℕ) :
    ∀ k ≤ N, gridIterM N A Δ μ φ ℓ h ξ b₀ m k ≤ gridIterM N A Δ μ φ ℓ h ξ b₀' m k := by
  induction m with
  | zero => exact hbb
  | succ m ih =>
    intro k _
    rw [gridIterM_succ, gridIterM_succ]
    exact gridStepM_mono hA hAbar hΔ hμ hℓ hh hR hφ hcfl (hξ m) ih (gridIterM_mem hμ hb₀ m)
      (gridIterM_mem hμ hb₀' m) k

/-- **Time shift**: the iterates from round `j` on are the iterates of the shifted noise started
at round `j`. -/
theorem gridIterM_add (ξ : ℕ → ℕ → ℝ) (b₀ : ℕ → ℝ) (m j : ℕ) :
    gridIterM N A Δ μ φ ℓ h ξ b₀ (m + j)
      = gridIterM N A Δ μ φ ℓ h (fun m' => ξ (m' + j)) (gridIterM N A Δ μ φ ℓ h ξ b₀ j) m := by
  induction m with
  | zero => rw [Nat.zero_add, gridIterM_zero]
  | succ m ih =>
    rw [show m + 1 + j = m + j + 1 by omega, gridIterM_succ, gridIterM_succ, ih]

/-- **Upward drift of one step**: a type rises by at most `h φmax (Ā + η)` per round. -/
theorem gridStepM_le_drift {φmin φmax L Abar η : ℝ} (hAbar : ∀ k < N, A k ≤ Abar)
    (hΔ : ∀ k < N, 0 < Δ k) (hℓ : 0 < ℓ) (hh : 0 ≤ h) (hφ : GridMetric N μ φ φmin φmax L)
    (hAη : 0 ≤ Abar + η) {ζ : ℕ → ℝ} (hζ : ∀ k < N, |ζ k| ≤ η) {b : ℕ → ℝ}
    (hb : ∀ k ≤ N, μ k ≤ b k ∧ b k ≤ μ N) {k : ℕ} (hk : k < N) :
    gridStepM N A Δ μ φ ℓ h ζ b k ≤ b k + h * φmax * (Abar + η) := by
  rw [gridStepM_of_lt hk]
  have hbk := hb k hk.le
  have hφk0 : 0 ≤ φ k (b k) := hφ.min_pos.le.trans (hφ.lower k hk _ hbk.1 hbk.2)
  have hφk1 : φ k (b k) ≤ φmax := hφ.upper k hk _ hbk.1 hbk.2
  have hM : 0 < max (b (k + 1) - b k) (ℓ * Δ k) :=
    lt_of_lt_of_le (mul_pos hℓ (hΔ k hk)) (le_max_right _ _)
  have hD : 0 ≤ Δ k * (b k - μ k) / max (b (k + 1) - b k) (ℓ * Δ k) :=
    div_nonneg (mul_nonneg (hΔ k hk).le (by linarith)) hM.le
  have hF : gridField A Δ μ ℓ b k + ζ k ≤ Abar + η := by
    unfold gridField
    linarith [hAbar k hk, (abs_le.1 (hζ k hk)).2]
  have h1 : h * φ k (b k) * (gridField A Δ μ ℓ b k + ζ k) ≤ h * φmax * (Abar + η) :=
    calc h * φ k (b k) * (gridField A Δ μ ℓ b k + ζ k) ≤ h * φ k (b k) * (Abar + η) :=
          mul_le_mul_of_nonneg_left hF (mul_nonneg hh hφk0)
      _ ≤ h * φmax * (Abar + η) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφk1 hh) hAη
  refine clip_le_max.trans (max_le ?_ (by linarith))
  have : 0 ≤ h * φmax * (Abar + η) := mul_nonneg (mul_nonneg hh (hφk0.trans hφk1)) hAη
  linarith [mul_nonneg (mul_nonneg hh hφk0) hD]

/-- **Drift bound**: from a feasible start, `b^m_k ≤ b^0_k + m h φmax (Ā + η)` on `[0, N]`. -/
theorem gridIterM_le_drift {φmin φmax L Abar η : ℝ} (hAbar : ∀ k < N, A k ≤ Abar)
    (hΔ : ∀ k < N, 0 < Δ k) (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ) (hh : 0 ≤ h)
    (hφ : GridMetric N μ φ φmin φmax L) (hAη : 0 ≤ Abar + η) (hφmax : 0 ≤ φmax)
    {ξ : ℕ → ℕ → ℝ} (hξ : ∀ m, ∀ k < N, |ξ m k| ≤ η) {b₀ : ℕ → ℝ}
    (hb₀ : ∀ k ≤ N, μ k ≤ b₀ k ∧ b₀ k ≤ μ N) (m : ℕ) :
    ∀ k ≤ N, gridIterM N A Δ μ φ ℓ h ξ b₀ m k ≤ b₀ k + m * (h * φmax * (Abar + η)) := by
  have hd : 0 ≤ h * φmax * (Abar + η) := mul_nonneg (mul_nonneg hh hφmax) hAη
  induction m with
  | zero => intro k _; simp
  | succ m ih =>
    intro k hk
    rw [gridIterM_succ]
    rcases lt_or_ge k N with hkN | hkN
    · have := gridStepM_le_drift hAbar hΔ hℓ hh hφ hAη (hξ m)
        (gridIterM_mem (A := A) (Δ := Δ) (φ := φ) (ℓ := ℓ) (h := h) (ξ := ξ) hμ hb₀ m) hkN
      have := ih k hk
      push_cast
      linarith
    · rw [gridStepM_of_ge hkN]
      obtain rfl : k = N := le_antisymm hk hkN
      have := (hb₀ k hk).2
      have := (hb₀ k hk).1
      have : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (h * φmax * (Abar + η)) :=
        mul_nonneg (Nat.cast_nonneg _) hd
      linarith

/-- The update at a flat neighbour `y = x` with the floor active. -/
theorem metric_update_flat {μk d ℓ h a x : ℝ} {φ : ℝ → ℝ} (hd : 0 < d) (hℓ : 0 < ℓ) :
    x + h * φ x * (a - d * (x - μk) / max (x - x) (ℓ * d))
      = x + h * φ x * (a - (x - μk) / ℓ) := by
  rw [sub_self, max_eq_right (mul_pos hℓ hd).le]
  congr 3
  field_simp

/-- **Suffix barrier.**  Under the grid metric bounds and the metric CFL condition, from every
feasible start (monotone or not), for all `k ≤ j ≤ N` and every round `m`,
`b^m_k ≤ b^0_j + m h φmax (Ā + η) + 2 ℓ (Ā + η) + (1 − h φmin/ℓ)^m R`.  A type priced above a
higher type relaxes towards it at rate `h φmin/ℓ`, up to the drift of the higher type. -/
theorem gridIterM_le_suffix {R φmin φmax L Abar η : ℝ}
    (hA : ∀ k ≤ N, 0 ≤ A k) (hAbar : ∀ k < N, A k ≤ Abar) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ) (hh : 0 ≤ h) (hR : μ N - μ 0 ≤ R)
    (hφ : GridMetric N μ φ φmin φmax L) (hφφ : φmin ≤ φmax)
    (hcfl : MetricCFL N Δ ℓ h R φmax L Abar η) (hAη : 0 ≤ Abar + η)
    {ξ : ℕ → ℕ → ℝ} (hξ : ∀ m, ∀ k < N, |ξ m k| ≤ η) {b₀ : ℕ → ℝ}
    (hb₀ : ∀ k ≤ N, μ k ≤ b₀ k ∧ b₀ k ≤ μ N) (m : ℕ) :
    ∀ j ≤ N, ∀ k ≤ j, gridIterM N A Δ μ φ ℓ h ξ b₀ m k
      ≤ b₀ j + m * (h * φmax * (Abar + η)) + 2 * ℓ * (Abar + η)
        + (1 - h * φmin / ℓ) ^ m * R := by
  have hφmin := hφ.min_pos
  have hφmax : 0 ≤ φmax := hφmin.le.trans hφφ
  have hμ0N : μ 0 ≤ μ N := grid_mu_le hμ (Nat.zero_le N) le_rfl
  have hR0 : 0 ≤ R := by linarith
  have hstep : h * φmax ≤ ℓ := hcfl.step_le hℓ hh hφ.lip_nonneg hAη hR0
  have hhφmin : h * φmin ≤ ℓ := (mul_le_mul_of_nonneg_left hφφ hh).trans hstep
  set p := h * φmin / ℓ with hp
  have hp0 : 0 ≤ p := div_nonneg (mul_nonneg hh hφmin.le) hℓ.le
  have hp1 : p ≤ 1 := (div_le_one hℓ).2 hhφmin
  have hq0 : 0 ≤ 1 - p := by linarith
  have hd : 0 ≤ h * φmax * (Abar + η) := mul_nonneg (mul_nonneg hh hφmax) hAη
  have hℓa : 0 ≤ 2 * ℓ * (Abar + η) := mul_nonneg (mul_nonneg two_pos.le hℓ.le) hAη
  have hfeas := gridIterM_mem (A := A) (Δ := Δ) (φ := φ) (ℓ := ℓ) (h := h) (ξ := ξ) hμ hb₀
  have hdrift := gridIterM_le_drift hAbar hΔ hμ hℓ hh hφ hAη hφmax hξ hb₀
  induction m with
  | zero =>
    intro j hj k hkj
    have h1 := (hb₀ k (hkj.trans hj)).2
    have h2 := (hb₀ j hj).1
    have h3 := grid_mu_le hμ (Nat.zero_le j) hj
    simp only [gridIterM_zero, CharP.cast_eq_zero, zero_mul, add_zero, pow_zero, one_mul]
    linarith
  | succ m ih =>
    intro j hj k hkj
    have hqm : 0 ≤ (1 - p) ^ m := pow_nonneg hq0 m
    have hqm1 : 0 ≤ (1 - p) ^ (m + 1) := pow_nonneg hq0 (m + 1)
    have hcast : ((m + 1 : ℕ) : ℝ) = m + 1 := by push_cast; ring
    rw [hcast]
    have hmd : 0 ≤ (m : ℝ) * (h * φmax * (Abar + η)) := mul_nonneg (Nat.cast_nonneg m) hd
    rcases hkj.lt_or_eq with hkj | rfl
    · -- `k < j`: compare with the flat barrier `X = min (μ N) U`
      have hkN : k < N := hkj.trans_le hj
      set U := b₀ j + m * (h * φmax * (Abar + η)) + 2 * ℓ * (Abar + η) + (1 - p) ^ m * R
        with hU
      set X := min (μ N) U with hX
      have hμkj : μ k ≤ μ j := grid_mu_le hμ hkj.le hj
      have hμjb : μ j ≤ b₀ j := (hb₀ j hj).1
      have hUμ : 2 * ℓ * (Abar + η) + (1 - p) ^ m * R ≤ U - μ k := by
        rw [hU]; linarith
      have hqR : 0 ≤ (1 - p) ^ m * R := mul_nonneg hqm hR0
      have hXlo : μ k ≤ X := le_min (grid_mu_le hμ hkN.le le_rfl) (by linarith)
      have hexp : ((m : ℝ) + 1) * (h * φmax * (Abar + η))
          = m * (h * φmax * (Abar + η)) + h * φmax * (Abar + η) := by ring
      have hXhi : X ≤ μ N := min_le_left _ _
      have hbk := hfeas m k hkN.le
      have hbk1 := hfeas m (k + 1) hkN
      have hbkX : gridIterM N A Δ μ φ ℓ h ξ b₀ m k ≤ X :=
        le_min hbk.2 (ih j hj k hkj.le)
      have hbk1X : gridIterM N A Δ μ φ ℓ h ξ b₀ m (k + 1) ≤ X :=
        le_min hbk1.2 (ih j hj (k + 1) hkj)
      have ha : |A k + ξ m k| ≤ Abar + η := by
        calc |A k + ξ m k| ≤ |A k| + |ξ m k| := abs_add_le _ _
          _ ≤ Abar + η := by
            rw [abs_of_nonneg (hA k hkN.le)]
            linarith [hAbar k hkN, hξ m k hkN]
      have hRk : μ N - μ k ≤ R := by linarith [grid_mu_le hμ (Nat.zero_le k) hkN.le]
      have key := metric_mono_core (μk := μ k) (C := μ N) (φ := φ k) (a := A k + ξ m k)
        (hΔ k hkN) hℓ hh ha hRk hφmin (hφ.lower k hkN) (hφ.upper k hkN) hφ.lip_nonneg
        (hφ.lip k hkN) hcfl.1 (hcfl.2 k hkN) hbk.1 hbkX hXhi hbk1.2 hbk1X
      rw [metric_update_flat (hΔ k hkN) hℓ] at key
      -- the flat update is below the new barrier
      have hφX := hφ.lower k hkN X hXlo hXhi
      have hφX' := hφ.upper k hkN X hXlo hXhi
      have hflat : X + h * φ k X * (A k + ξ m k - (X - μ k) / ℓ)
          ≤ b₀ j + (m + 1) * (h * φmax * (Abar + η)) + 2 * ℓ * (Abar + η)
            + (1 - p) ^ (m + 1) * R := by
        have haa : A k + ξ m k ≤ Abar + η := (le_abs_self _).trans ha
        rcases le_total (ℓ * (Abar + η)) (X - μ k) with hy | hy
        · -- relaxation at rate `p`
          have hneg : A k + ξ m k - (X - μ k) / ℓ ≤ Abar + η - (X - μ k) / ℓ := by linarith
          have hneg' : Abar + η - (X - μ k) / ℓ ≤ 0 := by
            rw [sub_nonpos, le_div_iff₀ hℓ]; linarith
          have e1 : h * φ k X * (A k + ξ m k - (X - μ k) / ℓ)
              ≤ h * φmin * (Abar + η - (X - μ k) / ℓ) :=
            calc h * φ k X * (A k + ξ m k - (X - μ k) / ℓ)
                ≤ h * φ k X * (Abar + η - (X - μ k) / ℓ) :=
                  mul_le_mul_of_nonneg_left hneg (mul_nonneg hh (hφmin.le.trans hφX))
              _ ≤ h * φmin * (Abar + η - (X - μ k) / ℓ) :=
                  mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hφX hh) hneg'
          have e2 : h * φmin * ((X - μ k) / ℓ) = p * (X - μ k) := by
            rw [hp]; field_simp
          have e3 : p * (2 * ℓ * (Abar + η)) = 2 * (h * φmin * (Abar + η)) := by
            rw [hp]; field_simp
          have e4 : p * (X - μ k) ≥ p * (U - μ k) - (U - X) := by
            have : p * (U - X) ≤ 1 * (U - X) :=
              mul_le_mul_of_nonneg_right hp1 (by rw [hX]; linarith [min_le_right (μ N) U])
            have e : p * (X - μ k) = p * (U - μ k) - p * (U - X) := by ring
            linarith
          have e5 : p * (U - μ k) ≥ p * (2 * ℓ * (Abar + η)) + p * ((1 - p) ^ m * R) := by
            rw [← mul_add]; exact mul_le_mul_of_nonneg_left hUμ hp0
          have e9 : h * φmin * (Abar + η - (X - μ k) / ℓ)
              = h * φmin * (Abar + η) - h * φmin * ((X - μ k) / ℓ) := by ring
          have e6 : (1 - p) ^ (m + 1) * R = (1 - p) ^ m * R - p * ((1 - p) ^ m * R) := by
            rw [pow_succ]; ring
          have e7 : 0 ≤ h * φmin * (Abar + η) := mul_nonneg (mul_nonneg hh hφmin.le) hAη
          have e8 : X ≤ U := min_le_right _ _
          linarith
        · -- near the anchor the barrier is not reached
          have e1 : h * φ k X * (A k + ξ m k - (X - μ k) / ℓ) ≤ h * φmax * (Abar + η) := by
            have hle : A k + ξ m k - (X - μ k) / ℓ ≤ Abar + η := by
              have : 0 ≤ (X - μ k) / ℓ := div_nonneg (by linarith) hℓ.le
              linarith
            calc h * φ k X * (A k + ξ m k - (X - μ k) / ℓ) ≤ h * φ k X * (Abar + η) :=
                  mul_le_mul_of_nonneg_left hle (mul_nonneg hh (hφmin.le.trans hφX))
              _ ≤ h * φmax * (Abar + η) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφX' hh) hAη
          have e2 : h * φmax * (Abar + η) ≤ ℓ * (Abar + η) :=
            mul_le_mul_of_nonneg_right hstep hAη
          have e3 : 0 ≤ (1 - p) ^ (m + 1) * R := mul_nonneg hqm1 hR0
          linarith
      rw [gridIterM_succ, gridStepM_of_lt hkN]
      refine clip_le_max.trans (max_le ?_ ?_)
      · have e3 : 0 ≤ (1 - p) ^ (m + 1) * R := mul_nonneg hqm1 hR0
        linarith
      · have e : gridField A Δ μ ℓ (gridIterM N A Δ μ φ ℓ h ξ b₀ m) k + ξ m k
            = A k + ξ m k - Δ k * (gridIterM N A Δ μ φ ℓ h ξ b₀ m k - μ k)
              / max (gridIterM N A Δ μ φ ℓ h ξ b₀ m (k + 1) - gridIterM N A Δ μ φ ℓ h ξ b₀ m k)
                (ℓ * Δ k) := by
          unfold gridField; ring
        rw [e]
        exact key.trans hflat
    · -- `k = j`: the drift bound
      have h1 := hdrift (m + 1) k hj
      have e3 : 0 ≤ (1 - p) ^ (m + 1) * R := mul_nonneg hqm1 hR0
      rw [hcast] at h1
      linarith

/-- **Stability of the metric step under upward shifts.**  If the damping
`z ↦ φ_k(z) (z − μ_k)` is nondecreasing on the feasible prices, then for feasible `Y, Z` with
`Y ≤ Z + δ` (`δ ≥ 0`) the step satisfies `S(Y) ≤ S(Z) + δ (1 + h L (Ā + η))`.  (For `φ ≡ 1`,
`L = 0` and the step is non-expansive under upward shifts.) -/
theorem gridStepM_le_add {R φmin φmax L Abar η : ℝ}
    (hA : ∀ k ≤ N, 0 ≤ A k) (hAbar : ∀ k < N, A k ≤ Abar) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ) (hh : 0 ≤ h) (hR : μ N - μ 0 ≤ R)
    (hφ : GridMetric N μ φ φmin φmax L) (hcfl : MetricCFL N Δ ℓ h R φmax L Abar η)
    (hdamp : ∀ k < N, ∀ z' z, μ k ≤ z' → z' ≤ z → z ≤ μ N →
      φ k z' * (z' - μ k) ≤ φ k z * (z - μ k))
    (hAη : 0 ≤ Abar + η) {ζ : ℕ → ℝ} (hζ : ∀ k < N, |ζ k| ≤ η) {Y Z : ℕ → ℝ}
    (hY : ∀ k ≤ N, μ k ≤ Y k ∧ Y k ≤ μ N) (hZ : ∀ k ≤ N, μ k ≤ Z k ∧ Z k ≤ μ N)
    {δ : ℝ} (hδ : 0 ≤ δ) (hYZ : ∀ k ≤ N, Y k ≤ Z k + δ) :
    ∀ k ≤ N, gridStepM N A Δ μ φ ℓ h ζ Y k
      ≤ gridStepM N A Δ μ φ ℓ h ζ Z k + δ * (1 + h * L * (Abar + η)) := by
  have hL := hφ.lip_nonneg
  have hfac : 0 ≤ δ * (h * L * (Abar + η)) := mul_nonneg hδ (mul_nonneg (mul_nonneg hh hL) hAη)
  intro k hk
  rcases lt_or_ge k N with hkN | hkN
  swap
  · rw [gridStepM_of_ge hkN, gridStepM_of_ge hkN]
    nlinarith
  -- the capped shift `Y' = min (μ N) (Z + δ)`
  set Y' : ℕ → ℝ := fun i => min (μ N) (Z i + δ) with hY'def
  have hY' : ∀ i ≤ N, μ i ≤ Y' i ∧ Y' i ≤ μ N := fun i hi =>
    ⟨le_min (grid_mu_le hμ hi le_rfl) (by linarith [(hZ i hi).1]), min_le_left _ _⟩
  have hYY' : ∀ i ≤ N, Y i ≤ Y' i := fun i hi => le_min (hY i hi).2 (hYZ i hi)
  have step1 := gridStepM_mono hA hAbar hΔ hμ hℓ hh hR hφ hcfl hζ hYY' hY hY' k
  refine step1.trans ?_
  rw [gridStepM_of_lt hkN, gridStepM_of_lt hkN]
  set x := Z k with hx
  set x' := Y' k with hx'
  have hxx' : x ≤ x' := le_min (hZ k hk).2 (by linarith)
  have hx'δ : x' ≤ x + δ := min_le_right _ _
  have hxlo := (hZ k hk).1
  have hx'hi : x' ≤ μ N := min_le_left _ _
  have hΔk := hΔ k hkN
  have hℓΔ : 0 < ℓ * Δ k := mul_pos hℓ hΔk
  set M := max (Z (k + 1) - x) (ℓ * Δ k) with hM
  set M' := max (Y' (k + 1) - x') (ℓ * Δ k) with hM'
  have hMpos : 0 < M' := lt_of_lt_of_le hℓΔ (le_max_right _ _)
  have hMM : M' ≤ M := by
    refine max_le ?_ (le_max_right _ _)
    rcases le_total (μ N) (Z k + δ) with hc | hc
    · have e1 : x' = μ N := min_eq_left hc
      have e2 : Y' (k + 1) ≤ μ N := min_le_left _ _
      linarith [le_max_right (Z (k + 1) - x) (ℓ * Δ k)]
    · have e1 : x' = Z k + δ := min_eq_right hc
      have e2 : Y' (k + 1) ≤ Z (k + 1) + δ := min_le_right _ _
      linarith [le_max_left (Z (k + 1) - x) (ℓ * Δ k)]
  -- the damping increases, the weight is Lipschitz
  have hP := hdamp k hkN x x' hxlo hxx' hx'hi
  have hφx : 0 ≤ φ k x := hφ.min_pos.le.trans (hφ.lower k hkN x hxlo (hxx'.trans hx'hi))
  have hP0 : 0 ≤ φ k x * (x - μ k) := mul_nonneg hφx (by linarith)
  have hPM : φ k x * (x - μ k) / M ≤ φ k x' * (x' - μ k) / M' :=
    (div_le_div_of_nonneg_left hP0 hMpos hMM).trans (div_le_div_of_nonneg_right hP hMpos.le)
  have ha : |A k + ζ k| ≤ Abar + η := by
    calc |A k + ζ k| ≤ |A k| + |ζ k| := abs_add_le _ _
      _ ≤ Abar + η := by
        rw [abs_of_nonneg (hA k hkN.le)]
        linarith [hAbar k hkN, hζ k hkN]
  have hlip := hφ.lip k hkN x x' hxlo hxx' hx'hi
  have hw : (A k + ζ k) * (φ k x' - φ k x) ≤ (Abar + η) * (L * δ) := by
    calc (A k + ζ k) * (φ k x' - φ k x) ≤ |(A k + ζ k) * (φ k x' - φ k x)| := le_abs_self _
      _ = |A k + ζ k| * |φ k x' - φ k x| := abs_mul _ _
      _ ≤ (Abar + η) * (L * δ) :=
          mul_le_mul ha (hlip.trans (mul_le_mul_of_nonneg_left (by linarith) hL))
            (abs_nonneg _) hAη
  have e : ∀ (c : ℕ → ℝ) (z D : ℝ), D = max (c (k + 1) - c k) (ℓ * Δ k) → z = c k →
      c k + h * φ k (c k) * (gridField A Δ μ ℓ c k + ζ k)
        = z + h * ((A k + ζ k) * φ k z) - h * Δ k * (φ k z * (z - μ k) / D) := by
    intro c z D hD hz
    unfold gridField
    rw [← hD, ← hz]
    ring
  rw [e Y' x' M' rfl rfl, e Z x M rfl rfl]
  have i1 := mul_le_mul_of_nonneg_left hw hh
  have i2 := mul_le_mul_of_nonneg_left hPM (mul_nonneg hh hΔk.le)
  have hgoal : x' + h * ((A k + ζ k) * φ k x') - h * Δ k * (φ k x' * (x' - μ k) / M')
      ≤ (x + h * ((A k + ζ k) * φ k x) - h * Δ k * (φ k x * (x - μ k) / M))
        + δ * (1 + h * L * (Abar + η)) := by
    have e2 : h * ((A k + ζ k) * φ k x') - h * ((A k + ζ k) * φ k x)
        = h * ((A k + ζ k) * (φ k x' - φ k x)) := by ring
    have e3 : h * ((Abar + η) * (L * δ)) = δ * (h * L * (Abar + η)) := by ring
    nlinarith
  exact (clip_mono hgoal).trans (clip_add_le (by nlinarith))

/-- **Stability of the iterates under upward shifts**: feasible starts with `Y ≤ Z + δ` give
`Y^m ≤ Z^m + δ (1 + h L (Ā + η))^m` for the same noise. -/
theorem gridIterM_le_add {R φmin φmax L Abar η : ℝ}
    (hA : ∀ k ≤ N, 0 ≤ A k) (hAbar : ∀ k < N, A k ≤ Abar) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ) (hh : 0 ≤ h) (hR : μ N - μ 0 ≤ R)
    (hφ : GridMetric N μ φ φmin φmax L) (hcfl : MetricCFL N Δ ℓ h R φmax L Abar η)
    (hdamp : ∀ k < N, ∀ z' z, μ k ≤ z' → z' ≤ z → z ≤ μ N →
      φ k z' * (z' - μ k) ≤ φ k z * (z - μ k))
    (hAη : 0 ≤ Abar + η) {ξ : ℕ → ℕ → ℝ} (hξ : ∀ m, ∀ k < N, |ξ m k| ≤ η) {Y Z : ℕ → ℝ}
    (hY : ∀ k ≤ N, μ k ≤ Y k ∧ Y k ≤ μ N) (hZ : ∀ k ≤ N, μ k ≤ Z k ∧ Z k ≤ μ N)
    {δ : ℝ} (hδ : 0 ≤ δ) (hYZ : ∀ k ≤ N, Y k ≤ Z k + δ) (m : ℕ) :
    ∀ k ≤ N, gridIterM N A Δ μ φ ℓ h ξ Y m k
      ≤ gridIterM N A Δ μ φ ℓ h ξ Z m k + δ * (1 + h * L * (Abar + η)) ^ m := by
  have hq : 0 ≤ 1 + h * L * (Abar + η) := by
    have := mul_nonneg (mul_nonneg hh hφ.lip_nonneg) hAη
    linarith
  induction m with
  | zero => simpa using hYZ
  | succ m ih =>
    intro k hk
    rw [gridIterM_succ, gridIterM_succ, pow_succ, ← mul_assoc]
    exact gridStepM_le_add hA hAbar hΔ hμ hℓ hh hR hφ hcfl hdamp hAη (hξ m)
      (gridIterM_mem hμ hY m) (gridIterM_mem hμ hZ m)
      (mul_nonneg hδ (pow_nonneg hq m)) ih k hk

end Grid

/-! ### Theorem 4 from non-monotone data -/

section Scheme

/-- Every point of `[c k, 1]` is within one mesh of a grid point `c j` with `k ≤ j ≤ N`. -/
theorem exists_grid_index_ge_near {N : ℕ} {c : ℕ → ℝ} {θ : ℝ} (h0 : c 0 = 0) (hN : c N = 1)
    (hlt : ∀ k < N, c k < c (k + 1)) (hθ : ∀ k < N, c (k + 1) - c k ≤ θ) {k : ℕ} (hk : k ≤ N)
    {s : ℝ} (hs : s ∈ Icc (c k) 1) : ∃ j, k ≤ j ∧ j ≤ N ∧ |c j - s| ≤ θ := by
  classical
  set j₀ := Nat.findGreatest (fun j ↦ c j ≤ s) N with hj₀
  have hspec : c j₀ ≤ s := Nat.findGreatest_spec (P := fun j ↦ c j ≤ s) hk hs.1
  have hkj : k ≤ j₀ := Nat.le_findGreatest (P := fun j ↦ c j ≤ s) hk hs.1
  have hle : j₀ ≤ N := Nat.findGreatest_le N
  refine ⟨j₀, hkj, hle, ?_⟩
  rcases lt_or_eq_of_le hle with hlt' | heq
  · have hnot : ¬ c (j₀ + 1) ≤ s :=
      Nat.findGreatest_is_greatest (P := fun j ↦ c j ≤ s) (Nat.lt_succ_self j₀) hlt'
    have h1 := hθ j₀ hlt'
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have hN0 : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · rw [h, h0] at hN; norm_num at hN
      · exact h
    have hθ0 : 0 ≤ θ := by
      have := hlt 0 hN0
      have := hθ 0 hN0
      linarith
    rw [heq, hN] at hspec ⊢
    rw [show s = 1 by linarith [hs.2], sub_self, abs_zero]
    exact hθ0

/-- `(1 − p)^K (1 + p K) ≤ 1` for `0 ≤ p ≤ 1`. -/
theorem one_sub_pow_mul_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : ℕ) :
    (1 - p) ^ K * (1 + p * K) ≤ 1 := by
  have h1 : (1 - p) ^ K ≤ Real.exp (K * -p) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) K
  have h2 : 1 + p * K ≤ Real.exp (K * p) := by linarith [Real.add_one_le_exp (K * p)]
  have h3 : Real.exp (K * -p) * Real.exp (K * p) = 1 := by
    rw [← Real.exp_add]; simp
  have h4 : 0 ≤ 1 + p * K := by positivity
  calc (1 - p) ^ K * (1 + p * K) ≤ Real.exp (K * -p) * Real.exp (K * p) :=
        mul_le_mul h1 h2 h4 (Real.exp_pos _).le
    _ = 1 := h3

namespace PricingGame

variable {φ : ℝ → ℝ → ℝ} {φmin φmax L : ℝ}

/-- **Lower half of Theorem 4 from non-monotone data.**  Under the hypotheses of
`PricingGame.metric_scheme_converges`, for every continuous `b` with `μ ≤ b ≤ μ(1)` (not
necessarily monotone), Algorithm 1 started at `b(c^N_k)` stays above the solution `β` from the
lower monotone envelope `b♭`, up to `ε`, on every finite horizon — including `t = 0`. -/
theorem metric_scheme_lower_lowerEnv (G : PricingGame)
    (hφ : SeparableMetric G.μ φ φmin φmax L) {Abar : ℝ}
    (hAbar : ∀ c ∈ Icc (0 : ℝ) 1, G.A c ≤ Abar) {b : ℝ → ℝ} (hbc : ContinuousOn b (Icc 0 1))
    (hbμ : ∀ c ∈ Icc (0 : ℝ) 1, G.μ c ≤ b c ∧ b c ≤ G.μ 1)
    {β : ℝ → ℝ → ℝ} (hβ : G.IsMetricSolution φ (lowerEnv b) β)
    {c : ℕ → ℕ → ℝ} (hc0 : ∀ N ≥ 1, c N 0 = 0) (hcN : ∀ N ≥ 1, c N N = 1)
    (hc : ∀ N ≥ 1, ∀ k < N, c N k < c N (k + 1))
    (hmesh : ∀ θ > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k < N, c N (k + 1) - c N k ≤ θ)
    {ℓ h η : ℕ → ℝ} (hℓ : ∀ N ≥ 1, 0 < ℓ N) (hh : ∀ N ≥ 1, 0 < h N)
    (hcfl : ∀ N ≥ 1, MetricCFL N (G.gridΔ (c N)) (ℓ N) (h N) G.R φmax L Abar (η N))
    (hℓlim : Tendsto ℓ atTop (𝓝 0)) (hηlim : Tendsto η atTop (𝓝 0))
    {ξ : ℕ → ℕ → ℕ → ℝ} (hξ : ∀ N m k, |ξ N m k| ≤ η N) :
    ∀ T ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ m k : ℕ, (m : ℝ) * h N ≤ T → k ≤ N →
      β (m * h N) (c N k) - ε ≤
        gridIterM N (G.gridA (c N)) (G.gridΔ (c N)) (G.gridμ (c N)) (gridφ φ (c N)) (ℓ N) (h N)
          (ξ N) (fun k ↦ b (c N k)) m k := by
  obtain ⟨hfeas, hle⟩ := G.feasible_lowerEnv hbc hbμ
  intro T hT ε hε
  obtain ⟨N₀, hN₀⟩ := G.metric_scheme_converges hφ hAbar hfeas hβ hc0 hcN hc hmesh hℓ hh hcfl
    hℓlim hηlim hξ T hT ε hε
  refine ⟨max N₀ 1, fun N hN m k hm hk ↦ ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have hc0' := hc0 N hN1
  have hcN' := hcN N hN1
  have hc' := hc N hN1
  have hck : ∀ i ≤ N, c N i ∈ Icc (0 : ℝ) 1 := fun i hi ↦ grid_mem_Icc hc0' hcN' hc' hi
  have hstart : ∀ (f : ℝ → ℝ), (∀ x ∈ Icc (0 : ℝ) 1, G.μ x ≤ f x ∧ f x ≤ G.μ 1) →
      ∀ i ≤ N, G.gridμ (c N) i ≤ f (c N i) ∧ f (c N i) ≤ G.gridμ (c N) N := by
    intro f hf i hi
    rw [G.gridμ_top hcN']
    exact hf _ (hck i hi)
  have hmono := gridIterM_mono (G.gridA_nonneg hc0' hcN' hc')
    (fun i hi ↦ hAbar _ (hck i hi.le)) (G.gridΔ_pos hc0' hcN' hc') (G.gridμ_mono hc0' hcN' hc')
    (hℓ N hN1) (hh N hN1).le (G.gridμ_range hc0' hcN').le (hφ.gridMetric hc0' hcN' hc')
    (hcfl N hN1) (fun m i _ ↦ hξ N m i)
    (hstart (lowerEnv b) fun x hx ↦ hfeas.2.2 x hx) (hstart b hbμ)
    (fun i hi ↦ hle _ (hck i hi)) m k hk
  have h1 := (abs_le.1 (hN₀ N (le_of_max_le_left hN) m k hm hk)).1
  linarith

/-- **Theorem 4 from non-monotone data, in every separable geometry.**  Under the hypotheses of
`PricingGame.metric_scheme_converges`, let `b` be continuous on `[0,1]` with `μ ≤ b ≤ μ(1)`,
not necessarily monotone, and let `β` be the solution of `(GF_φ)` from the lower monotone
envelope `b♭ = lowerEnv b` (which is feasible, `PricingGame.feasible_lowerEnv`).  Then the
iterates of Algorithm 1 started at `b(c^N_k)` converge to `β`, uniformly on the grid points of
`[τ, T] × [0, 1]` for every `τ > 0`.

Proof: after `K_N = ⌊σ/h_N⌋` rounds the suffix barrier (`gridIterM_le_suffix`) puts the
iterates within `O(σ + ℓ_N + ℓ_N/σ + mesh-modulus)` above `b♭`; from then on the shift
stability (`gridIterM_le_add`) and Theorem 4 for `b♭` (with the noise shifted by `K_N`) bound
them from above by `β(· − K_N h_N) + ε`, and `K_N h_N ≤ σ` is absorbed by the uniform
continuity of `β`.  The lower half is `PricingGame.metric_scheme_lower_lowerEnv`. -/
theorem metric_scheme_converges_lowerEnv (G : PricingGame)
    (hφ : SeparableMetric G.μ φ φmin φmax L) {Abar : ℝ}
    (hAbar : ∀ c ∈ Icc (0 : ℝ) 1, G.A c ≤ Abar) {b : ℝ → ℝ} (hbc : ContinuousOn b (Icc 0 1))
    (hbμ : ∀ c ∈ Icc (0 : ℝ) 1, G.μ c ≤ b c ∧ b c ≤ G.μ 1)
    {β : ℝ → ℝ → ℝ} (hβ : G.IsMetricSolution φ (lowerEnv b) β)
    {c : ℕ → ℕ → ℝ} (hc0 : ∀ N ≥ 1, c N 0 = 0) (hcN : ∀ N ≥ 1, c N N = 1)
    (hc : ∀ N ≥ 1, ∀ k < N, c N k < c N (k + 1))
    (hmesh : ∀ θ > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k < N, c N (k + 1) - c N k ≤ θ)
    {ℓ h η : ℕ → ℝ} (hℓ : ∀ N ≥ 1, 0 < ℓ N) (hh : ∀ N ≥ 1, 0 < h N)
    (hcfl : ∀ N ≥ 1, MetricCFL N (G.gridΔ (c N)) (ℓ N) (h N) G.R φmax L Abar (η N))
    (hℓlim : Tendsto ℓ atTop (𝓝 0)) (hηlim : Tendsto η atTop (𝓝 0))
    {ξ : ℕ → ℕ → ℕ → ℝ} (hξ : ∀ N m k, |ξ N m k| ≤ η N) :
    ∀ τ > (0 : ℝ), ∀ T : ℝ, ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ m k : ℕ,
      τ ≤ (m : ℝ) * h N → (m : ℝ) * h N ≤ T → k ≤ N →
      |gridIterM N (G.gridA (c N)) (G.gridΔ (c N)) (G.gridμ (c N)) (gridφ φ (c N)) (ℓ N) (h N)
          (ξ N) (fun k ↦ b (c N k)) m k - β (m * h N) (c N k)| ≤ ε := by
  intro τ hτ T ε hε
  rcases lt_or_ge T 0 with hT | hT
  · exact ⟨0, fun N _ m k h1 h2 _ ↦ absurd (hτ.trans_le (h1.trans h2)) (not_lt.2 hT.le)⟩
  obtain ⟨hfeas, hle⟩ := G.feasible_lowerEnv hbc hbμ
  -- constants
  have hφmin := hφ.min_pos
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hφφ : φmin ≤ φmax :=
    (hφ.lower 1 h1mem (G.μ 1) le_rfl le_rfl).trans (hφ.upper 1 h1mem (G.μ 1) le_rfl le_rfl)
  have hφmax : 0 < φmax := hφmin.trans_le hφφ
  have hL := hφ.lip_nonneg
  have hA0 : 0 < Abar :=
    (G.hApos 0 ⟨le_rfl, zero_lt_one⟩).trans_le (hAbar 0 ⟨le_rfl, zero_le_one⟩)
  have hR0 := G.R_nonneg
  set E := Real.exp (L * (Abar + 1) * T) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  set ε₁ := ε / (8 * E) with hε₁def
  have hε₁ : 0 < ε₁ := by positivity
  have hε₁E : 4 * ε₁ * E = ε / 2 := by rw [hε₁def]; field_simp; ring
  -- uniform continuity of `β` on the box and of `b` on `[0, 1]`
  have hβu := (isCompact_parabolicBox T).uniformContinuousOn_of_continuous (hβ.2 T hT).1
  rw [Metric.uniformContinuousOn_iff] at hβu
  obtain ⟨δt, hδt, hβδ⟩ := hβu (ε / 4) (by positivity)
  have hbu := isCompact_Icc.uniformContinuousOn_of_continuous hbc
  rw [Metric.uniformContinuousOn_iff] at hbu
  obtain ⟨δb, hδb, hbδ⟩ := hbu ε₁ hε₁
  -- the length `σ` of the initial layer
  set σ := min (min τ (δt / 2)) (ε₁ / (φmax * (Abar + 1))) with hσdef
  have hσ : 0 < σ := lt_min (lt_min hτ (by positivity)) (by positivity)
  have hστ : σ ≤ τ := (min_le_left _ _).trans (min_le_left _ _)
  have hσδ : σ < δt := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hσd : σ * (φmax * (Abar + 1)) ≤ ε₁ :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  -- the floor threshold
  set ℓ₀ := min (min (ε₁ / (2 * (Abar + 1))) (ε₁ * φmin * σ / (2 * (G.R + 1)))) (σ * φmax / 2)
    with hℓ₀def
  have hℓ₀ : 0 < ℓ₀ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hℓ₀a : ℓ₀ * (2 * (Abar + 1)) ≤ ε₁ :=
    (le_div_iff₀ (by positivity)).1 ((min_le_left _ _).trans (min_le_left _ _))
  have hℓ₀b : ℓ₀ * (2 * (G.R + 1)) ≤ ε₁ * φmin * σ :=
    (le_div_iff₀ (by positivity)).1 ((min_le_left _ _).trans (min_le_right _ _))
  have hℓ₀c : ℓ₀ ≤ σ * φmax / 2 := min_le_right _ _
  -- the thresholds on `N`
  obtain ⟨N₁, hN₁⟩ := hmesh (δb / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hℓlim.eventually (gt_mem_nhds hℓ₀))
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.1 (hηlim.eventually (gt_mem_nhds one_pos))
  set K : ℕ → ℕ := fun N ↦ ⌊σ / h N⌋₊ with hKdef
  obtain ⟨N₄, hN₄⟩ := G.metric_scheme_converges hφ hAbar hfeas hβ hc0 hcN hc hmesh hℓ hh hcfl
    hℓlim hηlim (ξ := fun N n ↦ ξ N (n + K N)) (fun N n k ↦ hξ N (n + K N) k) T hT
    (ε / 4) (by positivity)
  obtain ⟨N₅, hN₅⟩ := G.metric_scheme_lower_lowerEnv hφ hAbar hbc hbμ hβ hc0 hcN hc hmesh hℓ hh
    hcfl hℓlim hηlim hξ T hT ε hε
  refine ⟨max (max (max N₁ N₂) (max N₃ N₄)) (max N₅ 1), fun N hN m k hτm hmT hk ↦ ?_⟩
  simp only [ge_iff_le, max_le_iff] at hN
  obtain ⟨⟨⟨hN₁N, hN₂N⟩, ⟨hN₃N, hN₄N⟩⟩, ⟨hN₅N, hN1⟩⟩ := hN
  rw [abs_le]
  refine ⟨by linarith [hN₅ N hN₅N m k hmT hk], ?_⟩
  -- the grid
  have hc0' := hc0 N hN1
  have hcN' := hcN N hN1
  have hc' := hc N hN1
  have hck : ∀ i ≤ N, c N i ∈ Icc (0 : ℝ) 1 := fun i hi ↦ grid_mem_Icc hc0' hcN' hc' hi
  have hhN := hh N hN1
  have hℓN := hℓ N hN1
  have hℓN0 : ℓ N < ℓ₀ := hN₂ N hN₂N
  have hηN1 : η N < 1 := hN₃ N hN₃N
  have hηN0 : 0 ≤ η N := (abs_nonneg _).trans (hξ N 0 0)
  have hAη : 0 ≤ Abar + η N := by linarith
  have hstart : ∀ (f : ℝ → ℝ), (∀ x ∈ Icc (0 : ℝ) 1, G.μ x ≤ f x ∧ f x ≤ G.μ 1) →
      ∀ i ≤ N, G.gridμ (c N) i ≤ f (c N i) ∧ f (c N i) ≤ G.gridμ (c N) N := by
    intro f hf i hi
    rw [G.gridμ_top hcN']
    exact hf _ (hck i hi)
  have hb₀ := hstart b hbμ
  have hZ₀ := hstart (lowerEnv b) fun x hx ↦ hfeas.2.2 x hx
  have hA := G.gridA_nonneg hc0' hcN' hc'
  have hAbar' : ∀ i < N, G.gridA (c N) i ≤ Abar := fun i hi ↦ hAbar _ (hck i hi.le)
  have hΔ := G.gridΔ_pos hc0' hcN' hc'
  have hμ := G.gridμ_mono hc0' hcN' hc'
  have hR := (G.gridμ_range hc0' hcN').le
  have hgφ := hφ.gridMetric hc0' hcN' hc'
  have hcflN := hcfl N hN1
  have hξN : ∀ m, ∀ i < N, |ξ N m i| ≤ η N := fun m i _ ↦ hξ N m i
  have hdamp : ∀ i < N, ∀ z' z, G.gridμ (c N) i ≤ z' → z' ≤ z → z ≤ G.gridμ (c N) N →
      gridφ φ (c N) i z' * (z' - G.gridμ (c N) i) ≤ gridφ φ (c N) i z * (z - G.gridμ (c N) i) := by
    intro i hi z' z h1 h2 h3
    rw [G.gridμ_top hcN'] at h3
    have := hφ.damp_le (hck i hi.le) h1 h2 h3
    show φ (c N i) z' * (z' - G.μ (c N i)) ≤ φ (c N i) z * (z - G.μ (c N i))
    linarith
  -- the restart round `K`
  have hhφ : h N * φmax ≤ ℓ N := hcflN.step_le hℓN hhN.le hL hAη hR0
  have hhσ : h N ≤ σ / 2 := by
    have : h N * φmax ≤ σ / 2 * φmax := by linarith
    exact le_of_mul_le_mul_right this hφmax
  have hK1 : (K N : ℝ) * h N ≤ σ := by
    have := Nat.floor_le (div_nonneg hσ.le hhN.le) (a := σ / h N)
    rwa [le_div_iff₀ hhN] at this
  have hK2 : σ / 2 ≤ (K N : ℝ) * h N := by
    have := Nat.lt_floor_add_one (σ / h N)
    rw [div_lt_iff₀ hhN] at this
    linarith
  have hKm : K N ≤ m := by
    have : (K N : ℝ) ≤ m := le_of_mul_le_mul_right (hK1.trans (hστ.trans hτm)) hhN
    exact_mod_cast this
  obtain ⟨n, rfl⟩ : ∃ n, m = n + K N := ⟨m - K N, by omega⟩
  have hcast : ((n + K N : ℕ) : ℝ) * h N = n * h N + K N * h N := by push_cast; ring
  rw [hcast] at hτm hmT ⊢
  have hKh0 : 0 ≤ (K N : ℝ) * h N := mul_nonneg (Nat.cast_nonneg _) hhN.le
  have hnT : (n : ℝ) * h N ≤ T := by linarith
  -- phase 1: after `K` rounds the iterates are within `4 ε₁` above `b♭`
  set p := h N * φmin / ℓ N with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one hℓN).2 ((mul_le_mul_of_nonneg_left hφφ hhN.le).trans hhφ)
  have hbar := gridIterM_le_suffix hA hAbar' hΔ hμ hℓN hhN.le hR hgφ hφφ hcflN hAη hξN hb₀ (K N)
  have hpow := one_sub_pow_mul_le hp0 hp1 (K N)
  have hpK : G.R + 1 ≤ ε₁ * (p * K N) := by
    have e : ε₁ * (p * K N) = ε₁ * φmin * ((K N : ℝ) * h N) / ℓ N := by
      rw [hp]; field_simp
    rw [e, le_div_iff₀ hℓN]
    have i1 : (G.R + 1) * ℓ N ≤ (G.R + 1) * ℓ₀ := mul_le_mul_of_nonneg_left hℓN0.le (by linarith)
    have i2 : ε₁ * φmin * (σ / 2) ≤ ε₁ * φmin * ((K N : ℝ) * h N) :=
      mul_le_mul_of_nonneg_left hK2 (by positivity)
    have i3 : (G.R + 1) * ℓ₀ = ℓ₀ * (2 * (G.R + 1)) / 2 := by ring
    have i4 : ε₁ * φmin * (σ / 2) = ε₁ * φmin * σ / 2 := by ring
    linarith
  have hlam : (1 - p) ^ K N * G.R ≤ ε₁ := by
    have hq : 0 ≤ (1 - p) ^ K N := pow_nonneg (by linarith) _
    have i0 : ε₁ * (1 + p * K N) = ε₁ + ε₁ * (p * K N) := by ring
    have i1 : (1 - p) ^ K N * G.R ≤ (1 - p) ^ K N * (ε₁ * (1 + p * K N)) :=
      mul_le_mul_of_nonneg_left (by linarith) hq
    have i2 : (1 - p) ^ K N * (ε₁ * (1 + p * K N)) = ε₁ * ((1 - p) ^ K N * (1 + p * K N)) := by
      ring
    have i3 := mul_le_mul_of_nonneg_left hpow hε₁.le
    linarith
  have hdrift : (K N : ℝ) * (h N * φmax * (Abar + η N)) ≤ ε₁ := by
    have i1 : (K N : ℝ) * (h N * φmax * (Abar + η N)) = (K N * h N) * (φmax * (Abar + η N)) := by
      ring
    have i2 : (K N * h N) * (φmax * (Abar + η N)) ≤ σ * (φmax * (Abar + 1)) :=
      mul_le_mul hK1 (mul_le_mul_of_nonneg_left (by linarith) hφmax.le) (by positivity) hσ.le
    linarith
  have hfloor : 2 * ℓ N * (Abar + η N) ≤ ε₁ := by
    have : 2 * ℓ N * (Abar + η N) ≤ ℓ₀ * (2 * (Abar + 1)) := by
      have := mul_le_mul hℓN0.le (by linarith : Abar + η N ≤ Abar + 1) hAη hℓ₀.le
      linarith
    linarith
  have hphase1 : ∀ i ≤ N, gridIterM N (G.gridA (c N)) (G.gridΔ (c N)) (G.gridμ (c N))
      (gridφ φ (c N)) (ℓ N) (h N) (ξ N) (fun k ↦ b (c N k)) (K N) i
        ≤ lowerEnv b (c N i) + 4 * ε₁ := by
    intro i hi
    obtain ⟨s, hs, hs', -⟩ := lowerEnv_spec hbc (hck i hi)
    obtain ⟨j, hij, hjN, hjs⟩ := exists_grid_index_ge_near hc0' hcN' hc'
      (fun k hk ↦ hN₁ N hN₁N k hk) hi hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨(hck i hi).1.trans hs.1, hs.2⟩
    have hbj : b (c N j) < b s + ε₁ := by
      have := hbδ (c N j) (hck j hjN) s hs01 (by rw [Real.dist_eq]; linarith)
      rw [Real.dist_eq] at this
      linarith [(abs_lt.1 this).2]
    have := hbar j hjN i hij
    rw [hs']
    linarith
  -- phase 2: shift stability and Theorem 4 for `b♭` with the shifted noise
  rw [gridIterM_add]
  have hYfeas := gridIterM_mem (A := G.gridA (c N)) (Δ := G.gridΔ (c N)) (φ := gridφ φ (c N))
    (ℓ := ℓ N) (h := h N) (ξ := ξ N) hμ hb₀ (K N)
  have hstab := gridIterM_le_add hA hAbar' hΔ hμ hℓN hhN.le hR hgφ hcflN hdamp hAη
    (fun m i hi ↦ hξN (m + K N) i hi) hYfeas hZ₀ (by positivity : (0 : ℝ) ≤ 4 * ε₁) hphase1 n k hk
  have hgrow : (1 + h N * L * (Abar + η N)) ^ n ≤ E := by
    have i1 : (1 + h N * L * (Abar + η N)) ^ n ≤ Real.exp (n * (h N * L * (Abar + η N))) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp (h N * L * (Abar + η N))]) n
    refine i1.trans (Real.exp_le_exp.2 ?_)
    have i2 : (n : ℝ) * (h N * L * (Abar + η N)) = (n * h N) * (L * (Abar + η N)) := by ring
    rw [i2, show L * (Abar + 1) * T = T * (L * (Abar + 1)) by ring]
    exact mul_le_mul hnT (mul_le_mul_of_nonneg_left (by linarith) hL) (by positivity) hT
  have hZ := (abs_le.1 (hN₄ N hN₄N n k hnT hk)).2
  have hβt : |β (n * h N) (c N k) - β (n * h N + K N * h N) (c N k)| < ε / 4 := by
    have hmem1 : ((n : ℝ) * h N, c N k) ∈ parabolicBox T :=
      ⟨⟨by positivity, hnT⟩, hck k hk⟩
    have hmem2 : ((n : ℝ) * h N + K N * h N, c N k) ∈ parabolicBox T :=
      ⟨⟨by positivity, hmT⟩, hck k hk⟩
    have := hβδ _ hmem1 _ hmem2 (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
        max_eq_left (abs_nonneg _), abs_sub_comm, add_sub_cancel_left,
        abs_of_nonneg hKh0]
      linarith)
    rwa [Real.dist_eq] at this
  have h4 : 4 * ε₁ * (1 + h N * L * (Abar + η N)) ^ n ≤ ε / 2 := by
    rw [← hε₁E]
    exact mul_le_mul_of_nonneg_left hgrow (by positivity)
  have h5 := (abs_lt.1 hβt).2
  linarith

/-- **Grid learning from non-monotone data** (Theorem 3(b) / `PricingGame.metric_grid_learning`
needs only feasibility of the start).  For every continuous `b` with `μ ≤ b ≤ μ(1)`, monotone
or not, Algorithm 1 in a separable geometry started at `b(c k)` is `ε`-close to the rest point
`β*` once `m h ≥ T`, with the floor, mesh, noise level and time of
`PricingGame.metric_grid_learning`. -/
theorem metric_grid_learning_nonmonotone (G : PricingGame)
    (hφ : SeparableMetric G.μ φ φmin φmax L) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ > 0, ∃ δ > 0, ∃ η₀ > 0, ∃ T : ℝ, ∀ (N : ℕ) (c : ℕ → ℝ), c 0 = 0 → c N = 1 →
      (∀ k < N, c k < c (k + 1)) → (∀ k < N, c (k + 1) - c k ≤ δ) →
      ∀ Abar : ℝ, (∀ k < N, G.gridA c k ≤ Abar) →
      ∀ h η : ℝ, 0 < h → 0 ≤ η → η ≤ η₀ → MetricCFL N (G.gridΔ c) ℓ h G.R φmax L Abar η →
      ∀ ξ : ℕ → ℕ → ℝ, (∀ m, ∀ k < N, |ξ m k| ≤ η) →
      ∀ b : ℝ → ℝ, (∀ x ∈ Icc (0 : ℝ) 1, G.μ x ≤ b x ∧ b x ≤ G.μ 1) →
      ∀ m : ℕ, T ≤ m * h → ∀ k ≤ N,
        |gridIterM N (G.gridA c) (G.gridΔ c) (G.gridμ c) (gridφ φ c) ℓ h ξ (fun k ↦ b (c k)) m k
          - G.rest (c k)| ≤ ε := by
  obtain ⟨ℓ, hℓ, δ, hδ, η₀, hη₀, T, hT⟩ := G.metric_grid_learning hφ hε
  refine ⟨ℓ, hℓ, δ, hδ, η₀, hη₀, T, fun N c hc0 hcN hc hmesh Abar hAbar h η hh hη hηη₀ hcfl ξ hξ
    b hb m hm k hk ↦ hT N c hc0 hcN hc hmesh Abar hAbar h η hh hη hηη₀ hcfl ξ hξ _
    (fun i hi ↦ hb _ (grid_mem_Icc hc0 hcN hc hi)) m hm k hk⟩

end PricingGame

end Scheme

end MobiusPricingGames
