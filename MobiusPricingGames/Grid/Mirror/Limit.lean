/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import OptimizationDynamics.PDE.Viscosity.GridStability
import MobiusPricingGames.Grid.Mirror.LimitRelaxed

/-!
# Theorem 4: convergence of the scheme to the solution, for every mirror map

Paper: Theorem 1(i), Theorem 4.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology

/-! ### Horizons and congruence -/

section Horizon

variable {N : ℕ → ℕ} {q : ℕ → ℕ → ℝ} {h : ℕ → ℝ} {R : ℝ} {V : ℕ → ℕ → ℕ → ℝ}

/-- **`u⁺` is monotone in the horizon**: a longer horizon has fewer eventual upper bounds. -/
theorem relaxedUpper_le_of_horizon_le (hg : IsRefiningGrid N q h)
    (hV : ∀ j n k : ℕ, k ≤ N j → |V j n k| ≤ R) {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) {t c : ℝ}
    (ht : t ∈ Icc (0:ℝ) T₁) (hc : c ∈ Icc (0:ℝ) 1) :
    relaxedUpper N q h T₁ V t c ≤ relaxedUpper N q h T₂ V t c := by
  unfold relaxedUpper
  refine csInf_le_csInf (relaxedUpperSet_bddBelow hg (fun j n k _ hk ↦ hV j n k hk) ht hc)
    (relaxedUpperSet_nonempty (fun j n k _ hk ↦ hV j n k hk) t c) ?_
  rintro y ⟨J, δ, hδ, hJ⟩
  exact ⟨J, δ, hδ, fun j n k hj hn hk h1 h2 ↦ hJ j n k hj (hn.trans hT) hk h1 h2⟩

/-- **`u⁻` is antitone in the horizon.** -/
theorem relaxedLower_le_of_horizon_le (hg : IsRefiningGrid N q h)
    (hV : ∀ j n k : ℕ, k ≤ N j → |V j n k| ≤ R) {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) {t c : ℝ}
    (ht : t ∈ Icc (0:ℝ) T₁) (hc : c ∈ Icc (0:ℝ) 1) :
    relaxedLower N q h T₂ V t c ≤ relaxedLower N q h T₁ V t c := by
  have := relaxedUpper_le_of_horizon_le (V := fun j n k ↦ -V j n k) hg
    (fun j n k hk ↦ by rw [abs_neg]; exact hV j n k hk) hT ht hc
  unfold relaxedLower
  linarith

end Horizon

section Congruence

variable {φ : ℝ → ℝ → ℝ} {A B μ : ℝ → ℝ} {T : ℝ} {v v' : ℝ → ℝ → ℝ}

/-- Metric subsolutions only see their values on the box. -/
theorem isMetricSub_congr (hv : IsMetricSub φ A B μ T v)
    (heq : ∀ z ∈ parabolicBox T, v z.1 z.2 = v' z.1 z.2) : IsMetricSub φ A B μ T v' := by
  intro ψ ψt ψc t c ht hc h1 h2 h3 h4 hmax
  have hz : ((t, c) : ℝ × ℝ) ∈ parabolicBox T := ⟨⟨ht.1.le, ht.2⟩, ⟨hc.1, hc.2.le⟩⟩
  have e : v t c = v' t c := heq (t, c) hz
  have hmax' : IsMaxOn (fun q : ℝ × ℝ ↦ v q.1 q.2 - ψ q.1 q.2) (parabolicBox T) (t, c) := by
    rw [isMaxOn_iff] at hmax ⊢
    intro z hz'
    have := hmax z hz'
    simp only at this ⊢
    rw [heq z hz', e]
    exact this
  have := hv ψ ψt ψc t c ht hc h1 h2 h3 h4 hmax'
  rw [e] at this
  exact this

/-- Metric supersolutions only see their values on the box. -/
theorem isMetricSuper_congr (hv : IsMetricSuper φ A B μ T v)
    (heq : ∀ z ∈ parabolicBox T, v z.1 z.2 = v' z.1 z.2) : IsMetricSuper φ A B μ T v' := by
  intro ψ ψt ψc t c ht hc h1 h2 h3 h4 hmin hψc
  have hz : ((t, c) : ℝ × ℝ) ∈ parabolicBox T := ⟨⟨ht.1.le, ht.2⟩, ⟨hc.1, hc.2.le⟩⟩
  have e : v t c = v' t c := heq (t, c) hz
  have hmin' : IsMinOn (fun q : ℝ × ℝ ↦ v q.1 q.2 - ψ q.1 q.2) (parabolicBox T) (t, c) := by
    rw [isMinOn_iff] at hmin ⊢
    intro z hz'
    have := hmin z hz'
    simp only at this ⊢
    rw [heq z hz', e]
    exact this
  have := hv ψ ψt ψc t c ht hc h1 h2 h3 h4 hmin' hψc
  rw [e] at this
  exact this

end Congruence

/-! ### The limit -/

/-- **The grid limit**: at time `t`, the upper half-relaxed limit of horizon `t`. -/
noncomputable def metricGridLimit (q : ℕ → ℕ → ℝ) (h : ℕ → ℝ) (V : ℕ → ℕ → ℕ → ℝ)
    (t c : ℝ) : ℝ :=
  relaxedUpper (fun j ↦ j + 1) q h t V t c

namespace MetricGridSetting

variable {G : PricingGame} {φ : ℝ → ℝ → ℝ} {φmin φmax L Abar : ℝ} {b : ℝ → ℝ}
  {q : ℕ → ℕ → ℝ} {ℓ h η : ℕ → ℝ} {ξ : ℕ → ℕ → ℕ → ℝ} {V : ℕ → ℕ → ℕ → ℝ}

section Convergence

variable (S : MetricGridSetting G φ φmin φmax L Abar b q ℓ h η ξ V)
  (hcomp : G.MetricComparison φ)
include S hcomp

/-- **Comparison of the relaxed limits** (hypothesis `G.MetricComparison φ`): `u⁺ ≤ u⁻` on
`[0,T] × [0,1]`. -/
theorem relaxed_le {T : ℝ} (hT : 0 ≤ T) :
    ∀ t ∈ Icc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1,
      relaxedUpper (fun j ↦ j + 1) q h T V t c ≤ relaxedLower (fun j ↦ j + 1) q h T V t c :=
  hcomp T hT _ _ (relaxedUpper_upperSemicontinuousOn S.grid (S.bound T))
    (relaxedLower_lowerSemicontinuousOn S.grid (S.bound T))
    (fun _ hz ↦ S.relaxedUpper_le_top hz.1 hz.2)
    (fun _ hz ↦ ⟨S.anchor_le_relaxedLower hz.1 hz.2, S.relaxedLower_le_top hz.1 hz.2⟩)
    (S.isMetricSub T) (S.isMetricSuper T)
    (fun _ hc ↦ (S.relaxedUpper_initial_le hT hc).trans (S.le_relaxedLower_initial hT hc))
    (fun _ ht ↦ (S.relaxedUpper_le_top ht ⟨zero_le_one, le_rfl⟩).trans
      (S.anchor_le_relaxedLower ht ⟨zero_le_one, le_rfl⟩))

/-- `u⁺ = u⁻` on `[0,T] × [0,1]`. -/
theorem relaxed_eq {T : ℝ} (hT : 0 ≤ T) {t c : ℝ} (ht : t ∈ Icc (0:ℝ) T)
    (hc : c ∈ Icc (0:ℝ) 1) :
    relaxedUpper (fun j ↦ j + 1) q h T V t c = relaxedLower (fun j ↦ j + 1) q h T V t c :=
  le_antisymm (S.relaxed_le hcomp hT t ht c hc)
    (relaxedLower_le_relaxedUpper S.grid (S.bound T) ht hc)

/-- **The relaxed limits do not depend on the horizon**: on `[0,T] × [0,1]` the grid limit is
the relaxed limit of horizon `T`. -/
theorem limit_eq {T : ℝ} (hT : 0 ≤ T) {t c : ℝ} (ht : t ∈ Icc (0:ℝ) T)
    (hc : c ∈ Icc (0:ℝ) 1) :
    metricGridLimit q h V t c = relaxedUpper (fun j ↦ j + 1) q h T V t c := by
  have htt : t ∈ Icc (0:ℝ) t := ⟨ht.1, le_rfl⟩
  have h1 := relaxedUpper_le_of_horizon_le S.grid S.bound' ht.2 htt hc
  have h2 := relaxedLower_le_of_horizon_le S.grid S.bound' ht.2 htt hc
  have h3 := S.relaxed_eq hcomp hT ht hc
  have h4 := S.relaxed_eq hcomp ht.1 htt hc
  unfold metricGridLimit
  linarith

theorem limit_eq_lower {T : ℝ} (hT : 0 ≤ T) {t c : ℝ} (ht : t ∈ Icc (0:ℝ) T)
    (hc : c ∈ Icc (0:ℝ) 1) :
    metricGridLimit q h V t c = relaxedLower (fun j ↦ j + 1) q h T V t c :=
  (S.limit_eq hcomp hT ht hc).trans (S.relaxed_eq hcomp hT ht hc)

/-- The grid limit is continuous on every box: it is the upper relaxed limit there (upper
semicontinuous), and also the lower one (lower semicontinuous). -/
theorem limit_continuousOn {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (fun z : ℝ × ℝ ↦ metricGridLimit q h V z.1 z.2) (parabolicBox T) := by
  have hU : ContinuousOn (fun z : ℝ × ℝ ↦ relaxedUpper (fun j ↦ j + 1) q h T V z.1 z.2)
      (parabolicBox T) := by
    rw [continuousOn_iff_lower_upperSemicontinuousOn]
    refine ⟨fun z hz ↦ ?_, relaxedUpper_upperSemicontinuousOn S.grid (S.bound T)⟩
    exact LowerSemicontinuousWithinAt.congr_of_eventuallyEq
      ((relaxedLower_lowerSemicontinuousOn S.grid (S.bound T)) z hz) hz
      (eventually_nhdsWithin_of_forall fun z' hz' ↦ (S.relaxed_eq hcomp hT hz'.1 hz'.2).symm)
  exact hU.congr fun z hz ↦ S.limit_eq hcomp hT hz.1 hz.2

/-- **The grid limit is the solution of `(GF_φ)` from `b`.** -/
theorem isMetricSolution : G.IsMetricSolution φ b (metricGridLimit q h V) := by
  have h1I : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨fun c hc ↦ ?_, fun T hT ↦ ⟨S.limit_continuousOn hcomp hT, fun t ht ↦ ?_,
    fun t ht c hc ↦ ?_, ?_, ?_⟩⟩
  · have h0 : (0:ℝ) ∈ Icc (0:ℝ) 0 := ⟨le_rfl, le_rfl⟩
    have e1 := S.relaxedUpper_initial_le le_rfl hc
    have e2 := S.le_relaxedLower_initial le_rfl hc
    have e3 := relaxedLower_le_relaxedUpper S.grid (S.bound 0) h0 hc
    show relaxedUpper (fun j ↦ j + 1) q h 0 V 0 c = b c
    linarith
  · have e1 := S.relaxedUpper_le_top ht h1I
    have e2 := S.anchor_le_relaxedLower ht h1I
    have e3 := S.relaxed_eq hcomp hT ht h1I
    rw [S.limit_eq hcomp hT ht h1I]
    linarith
  · rw [S.limit_eq hcomp hT ht hc]
    exact ⟨(S.anchor_le_relaxedLower ht hc).trans (S.relaxed_eq hcomp hT ht hc).ge,
      S.relaxedUpper_le_top ht hc⟩
  · exact isMetricSub_congr (S.isMetricSub T) fun z hz ↦ (S.limit_eq hcomp hT hz.1 hz.2).symm
  · exact isMetricSuper_congr (S.isMetricSuper T) fun z hz ↦
      (S.limit_eq_lower hcomp hT hz.1 hz.2).symm

/-- **Uniform convergence on the grid points** of every horizon. -/
theorem converges {T : ℝ} (hT : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∀ n k : ℕ, (n : ℝ) * h j ≤ T → k ≤ j + 1 →
      |V j n k - metricGridLimit q h V (n * h j) (q j k)| < ε := by
  have hcompare : ∀ z ∈ parabolicBox T,
      relaxedUpper (fun j ↦ j + 1) q h T V z.1 z.2 ≤
        relaxedLower (fun j ↦ j + 1) q h T V z.1 z.2 :=
    fun z hz ↦ S.relaxed_le hcomp hT z.1 hz.1 z.2 hz.2
  obtain ⟨_, herr⟩ :=
    OptimizationDynamics.GridApproximation.tendstoUniformlyOn_grid_of_relaxed_comparison
      S.grid ⟨_, S.bound T⟩ hcompare
  obtain ⟨J, hJ⟩ := herr ε hε
  refine ⟨J, fun j hj n k hn hk ↦ ?_⟩
  have hz := S.grid.mem_box hn hk
  rw [S.limit_eq hcomp hT hz.1 hz.2]
  exact hJ j hj n k hn hk

end Convergence

end MetricGridSetting

/-! ### Algorithm 1 in a separable geometry -/

/-- Algorithm 1 in the geometry `φ`, re-indexed by levels `j ↦ N = j + 1`, satisfies the
standing hypotheses `MetricGridSetting`. -/
theorem PricingGame.metricGridSetting_of (G : PricingGame) {φ : ℝ → ℝ → ℝ}
    {φmin φmax L Abar : ℝ} (hφ : SeparableMetric G.μ φ φmin φmax L)
    (hAbar : ∀ c ∈ Icc (0:ℝ) 1, G.A c ≤ Abar) {b : ℝ → ℝ} (hb : G.Feasible b)
    {c : ℕ → ℕ → ℝ} (hc0 : ∀ N ≥ 1, c N 0 = 0) (hcN : ∀ N ≥ 1, c N N = 1)
    (hc : ∀ N ≥ 1, ∀ k < N, c N k < c N (k + 1))
    (hmesh : ∀ θ > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k < N, c N (k + 1) - c N k ≤ θ)
    {ℓ h η : ℕ → ℝ} (hℓ : ∀ N ≥ 1, 0 < ℓ N) (hh : ∀ N ≥ 1, 0 < h N)
    (hcfl : ∀ N ≥ 1, MetricCFL N (G.gridΔ (c N)) (ℓ N) (h N) G.R φmax L Abar (η N))
    (hℓlim : Tendsto ℓ atTop (𝓝 0)) (hηlim : Tendsto η atTop (𝓝 0))
    {ξ : ℕ → ℕ → ℕ → ℝ} (hξ : ∀ N m k, |ξ N m k| ≤ η N) :
    MetricGridSetting G φ φmin φmax L Abar b (fun j ↦ c (j + 1)) (fun j ↦ ℓ (j + 1))
      (fun j ↦ h (j + 1)) (fun j ↦ η (j + 1)) (fun j ↦ ξ (j + 1))
      (fun j n k ↦ gridIterM (j + 1) (G.gridA (c (j + 1))) (G.gridΔ (c (j + 1)))
        (G.gridμ (c (j + 1))) (gridφ φ (c (j + 1))) (ℓ (j + 1)) (h (j + 1)) (ξ (j + 1))
        (fun k ↦ b (c (j + 1) k)) n k) := by
  have h1 : ∀ j : ℕ, j + 1 ≥ 1 := fun j ↦ Nat.succ_pos j
  have htop : ∀ j : ℕ, c (j + 1) (j + 1) = 1 := fun j ↦ hcN (j + 1) (h1 j)
  have hzero : ∀ j : ℕ, c (j + 1) 0 = 0 := fun j ↦ hc0 (j + 1) (h1 j)
  have hlt : ∀ j : ℕ, ∀ k < j + 1, c (j + 1) k < c (j + 1) (k + 1) :=
    fun j ↦ hc (j + 1) (h1 j)
  -- the constants of the CFL condition
  have hI0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h01 : G.μ 0 ≤ G.μ 1 := G.hμ hI0 ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hφmax : 0 < φmax := hφ.min_pos.trans_le ((hφ.lower 0 hI0 (G.μ 0) le_rfl h01).trans
    (hφ.upper 0 hI0 (G.μ 0) le_rfl h01))
  have hAbar0 : 0 ≤ Abar := G.A_one_nonneg.trans (hAbar 1 ⟨zero_le_one, le_rfl⟩)
  have hη0 : ∀ N, 0 ≤ η N := fun N ↦ (abs_nonneg _).trans (hξ N 0 0)
  have hK : 0 < φmax + L * G.R := by
    have := mul_nonneg hφ.lip_nonneg G.R_nonneg
    linarith
  -- the time steps tend to zero
  have hhℓ : ∀ N ≥ 1, h N ≤ ℓ N / (φmax + L * G.R) := by
    intro N hN
    rw [le_div_iff₀ hK]
    have e1 := (hcfl N hN).1
    have e2 : 0 ≤ h N * (L * (Abar + η N) * ℓ N) := mul_nonneg (hh N hN).le
      (mul_nonneg (mul_nonneg hφ.lip_nonneg (add_nonneg hAbar0 (hη0 N))) (hℓ N hN).le)
    nlinarith
  have hgrid : IsRefiningGrid (fun j ↦ j + 1) (fun j ↦ c (j + 1)) (fun j ↦ h (j + 1)) := by
    refine ⟨hzero, htop, hlt, fun j ↦ hh (j + 1) (h1 j), ?_, ?_⟩
    · have hl : Tendsto (fun j : ℕ ↦ ℓ (j + 1) / (φmax + L * G.R)) atTop (𝓝 0) := by
        have := (hℓlim.comp (tendsto_add_atTop_nat 1)).div_const (φmax + L * G.R)
        rwa [zero_div] at this
      exact squeeze_zero (fun j ↦ (hh (j + 1) (h1 j)).le) (fun j ↦ hhℓ (j + 1) (h1 j)) hl
    · refine ⟨fun j ↦ (Finset.range (j + 1)).sup' Finset.nonempty_range_add_one
          (fun k ↦ c (j + 1) (k + 1) - c (j + 1) k), ?_,
        fun j k hk ↦ Finset.le_sup' (fun k ↦ c (j + 1) (k + 1) - c (j + 1) k)
          (Finset.mem_range.2 hk)⟩
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := hmesh (ε / 2) (half_pos hε)
      refine ⟨N₀, fun j hj ↦ ?_⟩
      have hle : (Finset.range (j + 1)).sup' Finset.nonempty_range_add_one
          (fun k ↦ c (j + 1) (k + 1) - c (j + 1) k) ≤ ε / 2 :=
        Finset.sup'_le _ _ fun k hk ↦ hN₀ (j + 1) (by omega) k (Finset.mem_range.1 hk)
      have hge : 0 ≤ (Finset.range (j + 1)).sup' Finset.nonempty_range_add_one
          (fun k ↦ c (j + 1) (k + 1) - c (j + 1) k) :=
        (sub_pos.2 (hlt j 0 (by omega))).le.trans
          (Finset.le_sup' (fun k ↦ c (j + 1) (k + 1) - c (j + 1) k)
            (Finset.mem_range.2 (by omega)))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hge]
      linarith
  refine ⟨hφ, hAbar, hb, hgrid, fun j ↦ hℓ (j + 1) (h1 j), fun j ↦ hcfl (j + 1) (h1 j),
    fun j m k ↦ hξ (j + 1) m k, hℓlim.comp (tendsto_add_atTop_nat 1),
    hηlim.comp (tendsto_add_atTop_nat 1), ?_, ?_, ?_⟩
  · intro j n k hk
    have hμ := G.gridμ_mono (hzero j) (htop j) (hlt j)
    have hb₀ : ∀ k ≤ j + 1, G.gridμ (c (j + 1)) k ≤ b (c (j + 1) k) ∧
        b (c (j + 1) k) ≤ G.gridμ (c (j + 1)) (j + 1) := by
      intro k hk
      rw [G.gridμ_top (htop j)]
      exact hb.2.2 _ (grid_mem_Icc (hzero j) (htop j) (hlt j) hk)
    have := gridIterM_mem (A := G.gridA (c (j + 1))) (Δ := G.gridΔ (c (j + 1)))
      (φ := gridφ φ (c (j + 1))) (ℓ := ℓ (j + 1)) (h := h (j + 1)) (ξ := ξ (j + 1)) hμ hb₀ n
      k hk
    rw [G.gridμ_top (htop j)] at this
    exact this
  · intro j k
    rfl
  · intro j n k hk
    show gridIterM (j + 1) _ _ _ _ _ _ _ _ (n + 1) k = _
    rw [gridIterM_succ, gridStepM_of_lt hk, G.gridμ_top (htop j)]
    rfl

/-- **Barles–Souganidis for Algorithm 1 in a separable geometry: existence and convergence.**
Let `G` be a game, `φ` a separable geometry with the comparison principle, `Ā` a bound of the
direct effects and `b` a feasible strategy.  Run Algorithm 1 in the geometry `φ` on any grids
`0 = c N 0 < ⋯ < c N N = 1` (`N ≥ 1`) whose mesh tends to `0`, with floors `ℓ N → 0`, steps
`h N > 0` satisfying the metric CFL condition, and noise `|ξ N m k| ≤ η N → 0`.  Then there is a
solution `β` of `(GF_φ)` from `b`, and the iterates converge to `β` uniformly on the grid points
of every horizon.  (No equicontinuity is assumed: the initial layer is controlled by explicit
barriers, and `h N → 0` follows from the CFL condition.) -/
theorem PricingGame.metric_grid_converges (G : PricingGame) {φ : ℝ → ℝ → ℝ}
    {φmin φmax L Abar : ℝ}
    (hφ : SeparableMetric G.μ φ φmin φmax L) (hcomp : G.MetricComparison φ)
    (hAbar : ∀ c ∈ Set.Icc (0:ℝ) 1, G.A c ≤ Abar) {b : ℝ → ℝ} (hb : G.Feasible b)
    {c : ℕ → ℕ → ℝ} (hc0 : ∀ N ≥ 1, c N 0 = 0) (hcN : ∀ N ≥ 1, c N N = 1)
    (hc : ∀ N ≥ 1, ∀ k < N, c N k < c N (k + 1))
    (hmesh : ∀ θ > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k < N, c N (k + 1) - c N k ≤ θ)
    {ℓ h η : ℕ → ℝ} (hℓ : ∀ N ≥ 1, 0 < ℓ N) (hh : ∀ N ≥ 1, 0 < h N)
    (hcfl : ∀ N ≥ 1, MetricCFL N (G.gridΔ (c N)) (ℓ N) (h N) G.R φmax L Abar (η N))
    (hℓlim : Filter.Tendsto ℓ Filter.atTop (nhds 0))
    (hηlim : Filter.Tendsto η Filter.atTop (nhds 0))
    {ξ : ℕ → ℕ → ℕ → ℝ} (hξ : ∀ N m k, |ξ N m k| ≤ η N) :
    ∃ β : ℝ → ℝ → ℝ, G.IsMetricSolution φ b β ∧
      ∀ T ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ m k : ℕ, (m : ℝ) * h N ≤ T → k ≤ N →
        |gridIterM N (G.gridA (c N)) (G.gridΔ (c N)) (G.gridμ (c N)) (gridφ φ (c N)) (ℓ N) (h N)
            (ξ N) (fun k ↦ b (c N k)) m k - β (m * h N) (c N k)| ≤ ε := by
  have S := G.metricGridSetting_of hφ hAbar hb hc0 hcN hc hmesh hℓ hh hcfl hℓlim hηlim hξ
  refine ⟨_, S.isMetricSolution hcomp, fun T hT ε hε ↦ ?_⟩
  obtain ⟨J, hJ⟩ := S.converges hcomp hT hε
  refine ⟨J + 1, fun N hN m k hm hk ↦ ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
  exact (hJ j (by omega) m k hm hk).le

/-! ### Existence of the solution -/

/-- If `s ≤ s₀`, `s ≥ 0`, `s₀ a ≤ b` and `b ≥ 0`, then `s a ≤ b`. -/
theorem mul_le_of_le_of_mul_le {s s₀ a b : ℝ} (hs : 0 ≤ s) (hss : s ≤ s₀) (h : s₀ * a ≤ b)
    (hb : 0 ≤ b) : s * a ≤ b := by
  rcases le_total 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hss ha).trans h
  · exact (mul_nonpos_of_nonneg_of_nonpos hs ha).trans hb

/-- Finitely many constraints `s a_k ≤ b_k` with `b_k > 0` have a common positive solution. -/
theorem exists_pos_mul_le {N : ℕ} {a b : ℕ → ℝ} (hb : ∀ k < N, 0 < b k) :
    ∃ s > 0, ∀ k < N, s * a k ≤ b k := by
  induction N with
  | zero => exact ⟨1, one_pos, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
  | succ N ih =>
    obtain ⟨s₀, hs₀, hk₀⟩ := ih (fun k hk ↦ hb k (by omega))
    have hbN := hb N (by omega)
    have hden : 0 < |a N| + 1 := by positivity
    have hs : 0 < min s₀ (b N / (|a N| + 1)) := lt_min hs₀ (div_pos hbN hden)
    refine ⟨min s₀ (b N / (|a N| + 1)), hs, fun k hk ↦ ?_⟩
    rcases (Nat.lt_succ_iff.1 hk).lt_or_eq with hk' | rfl
    · exact mul_le_of_le_of_mul_le hs.le (min_le_left _ _) (hk₀ k hk') (hb k hk).le
    · refine mul_le_of_le_of_mul_le hs.le (min_le_right _ _) ?_ hbN.le
      calc b k / (|a k| + 1) * a k ≤ b k / (|a k| + 1) * (|a k| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [le_abs_self (a k)]) (div_pos hbN hden).le
        _ = b k := div_mul_cancel₀ _ hden.ne'

/-- **Non-vacuity of the metric CFL condition**: every grid admits a positive step. -/
theorem exists_metricCFL {N : ℕ} {Δ : ℕ → ℝ} (hΔ : ∀ k < N, 0 < Δ k) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (R φmax L Abar η : ℝ) : ∃ s > 0, MetricCFL N Δ ℓ s R φmax L Abar η := by
  obtain ⟨s₁, hs₁, h₁⟩ := exists_pos_mul_le (N := N)
    (a := fun k ↦ L * (Abar + η) * (ℓ ^ 2 * Δ k) + (φmax + L * R) * R)
    (b := fun k ↦ ℓ ^ 2 * Δ k) (fun k hk ↦ by have := hΔ k hk; positivity)
  obtain ⟨s₂, hs₂, h₂⟩ := exists_pos_mul_le (N := 1)
    (a := fun _ ↦ L * (Abar + η) * ℓ + (φmax + L * R)) (b := fun _ ↦ ℓ) (fun _ _ ↦ hℓ)
  have hs : 0 < min s₁ s₂ := lt_min hs₁ hs₂
  refine ⟨min s₁ s₂, hs, mul_le_of_le_of_mul_le hs.le (min_le_right _ _) (h₂ 0 one_pos) hℓ.le,
    fun k hk ↦ mul_le_of_le_of_mul_le hs.le (min_le_left _ _) (h₁ k hk) ?_⟩
  have := hΔ k hk
  positivity

/-- **Existence of the solution of `(GF_φ)`** from every feasible strategy, in every separable
geometry with the comparison principle: the limit of Algorithm 1 on the uniform grids
`c N k = k/N` with floors `1/(N + 1)`, no noise, and steps satisfying the metric CFL
condition (`exists_metricCFL`). -/
theorem PricingGame.exists_metricSolution (G : PricingGame) {φ : ℝ → ℝ → ℝ}
    {φmin φmax L : ℝ}
    (hφ : SeparableMetric G.μ φ φmin φmax L) (hcomp : G.MetricComparison φ)
    {b : ℝ → ℝ} (hb : G.Feasible b) : ∃ β, G.IsMetricSolution φ b β := by
  obtain ⟨Abar, -, hAbar⟩ := G.exists_A_bound
  have hc0 : ∀ N ≥ 1, (fun N k : ℕ ↦ (k : ℝ) / N) N 0 = 0 := fun N _ ↦ by simp
  have hcN : ∀ N ≥ 1, (fun N k : ℕ ↦ (k : ℝ) / N) N N = 1 := fun N hN ↦ by
    have : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    simp [this]
  have hc : ∀ N ≥ 1, ∀ k < N,
      (fun N k : ℕ ↦ (k : ℝ) / N) N k < (fun N k : ℕ ↦ (k : ℝ) / N) N (k + 1) := by
    intro N hN k _
    have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    show (k : ℝ) / N < ((k + 1 : ℕ) : ℝ) / N
    apply div_lt_div_of_pos_right _ hNpos
    push_cast
    linarith
  have hmesh : ∀ θ > (0:ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k < N,
      (fun N k : ℕ ↦ (k : ℝ) / N) N (k + 1) - (fun N k : ℕ ↦ (k : ℝ) / N) N k ≤ θ := by
    intro θ hθ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hθ
    refine ⟨n + 1, fun N hN k _ ↦ ?_⟩
    have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have e : (((k + 1 : ℕ) : ℝ) / N) - (k : ℝ) / N = 1 / N := by
      push_cast
      field_simp
      ring
    show ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N ≤ θ
    rw [e]
    have hle : (n : ℝ) + 1 ≤ N := by exact_mod_cast hN
    exact (one_div_le_one_div_of_le (by positivity) hle).trans hn.le
  have hΔ : ∀ N, ∀ k < N, 0 < G.gridΔ ((fun N k : ℕ ↦ (k : ℝ) / N) N) k :=
    fun N k hk ↦ G.gridΔ_pos (hc0 N (by omega)) (hcN N (by omega)) (hc N (by omega)) k hk
  have hℓ : ∀ N : ℕ, (0:ℝ) < 1 / ((N : ℝ) + 1) := fun N ↦ by positivity
  choose hs hs_pos hs_cfl using fun N ↦ exists_metricCFL (hΔ N) (hℓ N) G.R φmax L Abar 0
  obtain ⟨β, hβ, -⟩ := G.metric_grid_converges hφ hcomp hAbar hb hc0 hcN hc hmesh
    (ℓ := fun N ↦ 1 / ((N : ℝ) + 1)) (h := hs) (η := fun _ ↦ 0) (fun N _ ↦ hℓ N)
    (fun N _ ↦ hs_pos N) (fun N _ ↦ hs_cfl N) tendsto_one_div_add_atTop_nhds_zero_nat
    tendsto_const_nhds (ξ := fun _ _ _ ↦ 0) (fun _ _ _ ↦ by simp)
  exact ⟨β, hβ⟩

end MobiusPricingGames
