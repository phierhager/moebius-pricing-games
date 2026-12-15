/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import MobiusPricingGames.Foundations.GridLearner.Convergence
import MobiusPricingGames.Grid.Euclidean.UniformGrid
import MobiusPricingGames.Grid.Mirror.LimitConsistency

/-!
# Convergence of the scheme for a mirror map, part 2: the half-relaxed limits

Paper: Theorem 4.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology

/-! ### The setting, indexed by levels `j` with `j + 1` cells -/

/-- **Standing hypotheses of the metric grid limit**, at levels `j` (grid `q j` with `j + 1`
cells): a separable geometry `φ`, a bound `Ā` of the direct effects, a feasible strategy `b`,
refining grids with steps `h j → 0`, floors `ℓ j → 0`, the metric CFL condition, noise
`|ξ j m k| ≤ η j → 0`, and grid values `V j n k` that are feasible, start at the sampled
strategy and follow Algorithm 1 in the geometry `φ`. -/
structure MetricGridSetting (G : PricingGame) (φ : ℝ → ℝ → ℝ) (φmin φmax L Abar : ℝ)
    (b : ℝ → ℝ) (q : ℕ → ℕ → ℝ) (ℓ h η : ℕ → ℝ) (ξ : ℕ → ℕ → ℕ → ℝ)
    (V : ℕ → ℕ → ℕ → ℝ) : Prop where
  metric : SeparableMetric G.μ φ φmin φmax L
  effect_le : ∀ c ∈ Icc (0 : ℝ) 1, G.A c ≤ Abar
  feasible : G.Feasible b
  grid : IsRefiningGrid (fun j ↦ j + 1) q h
  floor_pos : ∀ j, 0 < ℓ j
  cfl : ∀ j, MetricCFL (j + 1) (G.gridΔ (q j)) (ℓ j) (h j) G.R φmax L Abar (η j)
  noise : ∀ j m k, |ξ j m k| ≤ η j
  floor_tendsto : Tendsto ℓ atTop (𝓝 0)
  noise_tendsto : Tendsto η atTop (𝓝 0)
  mem : ∀ j n k, k ≤ j + 1 → G.μ (q j k) ≤ V j n k ∧ V j n k ≤ G.μ 1
  init : ∀ j k, V j 0 k = b (q j k)
  step : ∀ j n k, k < j + 1 → V j (n + 1) k = clip (G.μ (q j k)) (G.μ 1)
    (V j n k + h j * φ (q j k) (V j n k) * (G.A (q j k)
      - G.gridΔ (q j) k * (V j n k - G.μ (q j k)) /
        max (V j n (k + 1) - V j n k) (ℓ j * G.gridΔ (q j) k) + ξ j n k))

namespace MetricGridSetting

variable {G : PricingGame} {φ : ℝ → ℝ → ℝ} {φmin φmax L Abar : ℝ} {b : ℝ → ℝ}
  {q : ℕ → ℕ → ℝ} {ℓ h η : ℕ → ℝ} {ξ : ℕ → ℕ → ℕ → ℝ} {V : ℕ → ℕ → ℕ → ℝ}

section Basic

variable (S : MetricGridSetting G φ φmin φmax L Abar b q ℓ h η ξ V)
include S

theorem zero (j : ℕ) : q j 0 = 0 := S.grid.zero j

theorem top (j : ℕ) : q j (j + 1) = 1 := S.grid.top j

theorem lt_succ (j : ℕ) : ∀ k < j + 1, q j k < q j (k + 1) := S.grid.lt_succ j

theorem mem_Icc {j k : ℕ} (hk : k ≤ j + 1) : q j k ∈ Icc (0:ℝ) 1 :=
  grid_mem_Icc (S.zero j) (S.top j) (S.lt_succ j) hk

theorem mem_Ico {j k : ℕ} (hk : k < j + 1) : q j k ∈ Ico (0:ℝ) 1 :=
  grid_mem_Ico (S.zero j) (S.top j) (S.lt_succ j) hk

theorem cell_pos {j k : ℕ} (hk : k < j + 1) : 0 < G.gridΔ (q j) k :=
  G.gridΔ_pos (S.zero j) (S.top j) (S.lt_succ j) k hk

/-- The anchors lie below the cap. -/
theorem anchor_le_top {j k : ℕ} (hk : k ≤ j + 1) : G.μ (q j k) ≤ G.μ 1 :=
  G.hμ (S.mem_Icc hk) ⟨zero_le_one, le_rfl⟩ (S.mem_Icc hk).2

/-- The range of the feasible prices of a type is at most `R`. -/
theorem range_le {j k : ℕ} (hk : k ≤ j + 1) : G.μ 1 - G.μ (q j k) ≤ G.R := by
  have := G.hμ ⟨le_rfl, zero_le_one⟩ (S.mem_Icc hk) (S.mem_Icc hk).1
  simp only [PricingGame.R, OptimizationDynamics.Game.MobiusPricing.PricingGame.R]
  linarith

/-- At the top type the grid values are the cap. -/
theorem value_top (j n : ℕ) : V j n (j + 1) = G.μ 1 := by
  have hm := S.mem j n (j + 1) le_rfl
  rw [S.top j] at hm
  exact le_antisymm hm.2 hm.1

theorem noise_nonneg (j : ℕ) : 0 ≤ η j := (abs_nonneg _).trans (S.noise j 0 0)

theorem effect_nonneg : 0 ≤ Abar := G.A_one_nonneg.trans (S.effect_le 1 ⟨zero_le_one, le_rfl⟩)

theorem weightMax_pos : 0 < φmax := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h01 : G.μ 0 ≤ G.μ 1 := G.hμ h0 ⟨zero_le_one, le_rfl⟩ zero_le_one
  exact S.metric.min_pos.trans_le ((S.metric.lower 0 h0 (G.μ 0) le_rfl h01).trans
    (S.metric.upper 0 h0 (G.μ 0) le_rfl h01))

/-- The weights of the feasible prices lie in `[0, φmax]`. -/
theorem weight_mem {j k : ℕ} (hk : k ≤ j + 1) {z : ℝ} (h1 : G.μ (q j k) ≤ z)
    (h2 : z ≤ G.μ 1) : 0 ≤ φ (q j k) z ∧ φ (q j k) z ≤ φmax :=
  ⟨(S.metric.min_pos.trans_le (S.metric.lower _ (S.mem_Icc hk) z h1 h2)).le,
    S.metric.upper _ (S.mem_Icc hk) z h1 h2⟩

/-- The effective direct effect `A + ξ` is bounded by `Ā + η`. -/
theorem effect_abs {j k : ℕ} (hk : k < j + 1) (m : ℕ) :
    |G.A (q j k) + ξ j m k| ≤ Abar + η j := by
  have hA : 0 ≤ G.A (q j k) := (G.hApos _ (S.mem_Ico hk)).le
  have := abs_add_le (G.A (q j k)) (ξ j m k)
  rw [abs_of_nonneg hA] at this
  linarith [S.effect_le _ (S.mem_Icc hk.le), S.noise j m k]

theorem effect_pos {j k : ℕ} (hk : k < j + 1) : 0 ≤ G.A (q j k) :=
  (G.hApos _ (S.mem_Ico hk)).le

/-- **The cell hypotheses** of the metric monotonicity core at every type below the top. -/
theorem cell {j k : ℕ} (hk : k < j + 1) :
    MetricCell (φ (q j k)) (G.μ (q j k)) (G.μ 1) G.R (G.gridΔ (q j) k) (ℓ j) (h j)
      (Abar + η j) L φmin φmax where
  d_pos := S.cell_pos hk
  ℓ_pos := S.floor_pos j
  h_nonneg := (S.grid.step_pos j).le
  range := S.range_le hk.le
  φmin_pos := S.metric.min_pos
  lower := fun z h1 h2 ↦ S.metric.lower _ (S.mem_Icc hk.le) z h1 h2
  upper := fun z h1 h2 ↦ S.metric.upper _ (S.mem_Icc hk.le) z h1 h2
  L_nonneg := S.metric.lip_nonneg
  lip := fun z' z h1 h2 h3 ↦ S.metric.lip _ (S.mem_Icc hk.le) z' z h1 h2 h3
  cfl1 := (S.cfl j).1
  cfl2 := (S.cfl j).2 k hk

/-- The grid values are bounded by `|μ 0| + |μ 1|`. -/
theorem bound' : ∀ j n k : ℕ, k ≤ j + 1 → |V j n k| ≤ |G.μ 0| + |G.μ 1| := by
  intro j n k hk
  have hm := S.mem j n k hk
  have hq := S.mem_Icc hk
  have h0 : G.μ 0 ≤ G.μ (q j k) := G.hμ ⟨le_rfl, zero_le_one⟩ hq hq.1
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (G.μ 0), abs_nonneg (G.μ 1)]
  · linarith [le_abs_self (G.μ 1), abs_nonneg (G.μ 0)]

/-- The grid values are bounded by `|μ 0| + |μ 1|` on every horizon. -/
theorem bound (T : ℝ) :
    ∀ j n k : ℕ, (n : ℝ) * h j ≤ T → k ≤ j + 1 → |V j n k| ≤ |G.μ 0| + |G.μ 1| :=
  fun j n k _ hk ↦ S.bound' j n k hk

theorem negBound (T : ℝ) :
    ∀ j n k : ℕ, (n : ℝ) * h j ≤ T → k ≤ j + 1 → |-V j n k| ≤ |G.μ 0| + |G.μ 1| :=
  fun j n k hn hk ↦ by rw [abs_neg]; exact S.bound T j n k hn hk

/-- The next grid point tends to the same limit. -/
theorem tendsto_succ {jm km : ℕ → ℕ} (hj : Tendsto jm atTop atTop) (hkm : ∀ i, km i < jm i + 1)
    {c₀ : ℝ} (hQ : Tendsto (fun i ↦ q (jm i) (km i)) atTop (𝓝 c₀)) :
    Tendsto (fun i ↦ q (jm i) (km i + 1)) atTop (𝓝 c₀) := by
  obtain ⟨μm, hμm, hmesh⟩ := S.grid.mesh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (h := fun i ↦ q (jm i) (km i) + μm (jm i)) hQ ?_ (fun i ↦ (S.lt_succ _ _ (hkm i)).le)
    (fun i ↦ ?_)
  · simpa using hQ.add (hμm.comp hj)
  · have := hmesh (jm i) (km i) (hkm i)
    show q (jm i) (km i + 1) ≤ q (jm i) (km i) + μm (jm i)
    linarith

/-- `u⁺ ≤ μ(1)`. -/
theorem relaxedUpper_le_top {T t c : ℝ} (ht : t ∈ Icc (0:ℝ) T) (hc : c ∈ Icc (0:ℝ) 1) :
    relaxedUpper (fun j ↦ j + 1) q h T V t c ≤ G.μ 1 :=
  relaxedUpper_le_of_le S.grid (S.bound T) ht hc (g := fun _ ↦ G.μ 1) continuousWithinAt_const
    (fun j n k _ hk ↦ (S.mem j n k hk).2)

/-- `μ ≤ u⁻`. -/
theorem anchor_le_relaxedLower {T t c : ℝ} (ht : t ∈ Icc (0:ℝ) T) (hc : c ∈ Icc (0:ℝ) 1) :
    G.μ c ≤ relaxedLower (fun j ↦ j + 1) q h T V t c := by
  have := relaxedUpper_le_of_le S.grid (S.negBound T) ht hc (g := fun z ↦ -G.μ z.2)
    ((G.hμc c hc).comp continuous_snd.continuousWithinAt (fun _ hz ↦ hz.2)).neg
    (fun j n k _ hk ↦ neg_le_neg (S.mem j n k hk).1)
  simp only at this
  unfold relaxedLower
  linarith

/-- `u⁻ ≤ u⁺ ≤ μ(1)`. -/
theorem relaxedLower_le_top {T t c : ℝ} (ht : t ∈ Icc (0:ℝ) T) (hc : c ∈ Icc (0:ℝ) 1) :
    relaxedLower (fun j ↦ j + 1) q h T V t c ≤ G.μ 1 :=
  (relaxedLower_le_relaxedUpper S.grid (S.bound T) ht hc).trans (S.relaxedUpper_le_top ht hc)

end Basic

/-! ### The initial layer -/

section InitialLayer

variable (S : MetricGridSetting G φ φmin φmax L Abar b q ℓ h η ξ V)
include S

/-- **Upper barrier**: every step raises a price by at most `h φmax (Ā + η)`, so
`V^n_k ≤ b(c_k) + n h φmax (Ā + η)`. -/
theorem le_upper_barrier (j : ℕ) :
    ∀ n k : ℕ, k ≤ j + 1 → V j n k ≤ b (q j k) + n * (h j * (φmax * (Abar + η j))) := by
  have hK : 0 ≤ h j * (φmax * (Abar + η j)) := mul_nonneg (S.grid.step_pos j).le
    (mul_nonneg S.weightMax_pos.le (add_nonneg S.effect_nonneg (S.noise_nonneg j)))
  intro n
  induction n with
  | zero => intro k _; rw [S.init]; simp
  | succ n ih =>
    intro k hk
    rcases lt_or_eq_of_le hk with hk' | rfl
    · rw [S.step j n k hk']
      have hm := S.mem j n k hk
      have hw := S.weight_mem hk hm.1 hm.2
      have h1 := metric_update_le (C := G.μ 1) (v := V j n (k + 1)) (S.cell_pos hk')
        (S.floor_pos j) (S.grid.step_pos j).le hm.1 hw.1 hw.2 (S.effect_le _ (S.mem_Icc hk))
        (S.noise j n k) (add_nonneg S.effect_nonneg (S.noise_nonneg j))
      have h2 := ih k hk
      push_cast
      linarith
    · rw [S.value_top, S.top, S.feasible.top]
      have : 0 ≤ ((n + 1 : ℕ) : ℝ) * (h j * (φmax * (Abar + η j))) :=
        mul_nonneg (Nat.cast_nonneg _) hK
      linarith

/-- **Lower barrier**: if `ℓ ≤ m₀` and the profile `b̃ ≤ b ∘ c` has increments
`b̃_{k+1} − b̃_k ≥ m₀ Δ_k`, then `b̃_k − Λ n h ≤ V^n_k` with `Λ = φmax (R/m₀ + η)`.  The profile
`p^n_k = max(μ_k, b̃_k − Λ n h)` is a subsolution of the scheme (`metric_update_ge`), and the
monotonicity of the step (`MetricCell.mono_noise`) keeps it below the iterates. -/
theorem lower_barrier {j : ℕ} {m₀ : ℝ} (hm₀ : 0 < m₀) (hℓm : ℓ j ≤ m₀) {bt : ℕ → ℝ}
    (hbt : ∀ k ≤ j + 1, bt k ≤ b (q j k))
    (hinc : ∀ k < j + 1, m₀ * G.gridΔ (q j) k ≤ bt (k + 1) - bt k) :
    ∀ n k : ℕ, k ≤ j + 1 → bt k - n * (h j * (φmax * (G.R / m₀ + η j))) ≤ V j n k := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = h j * (φmax * (G.R / m₀ + η j)) := ⟨_, rfl⟩
  rw [← hΛ]
  have hΛ0 : 0 ≤ Λ := hΛ ▸ mul_nonneg (S.grid.step_pos j).le (mul_nonneg S.weightMax_pos.le
    (add_nonneg (div_nonneg G.R_nonneg hm₀.le) (S.noise_nonneg j)))
  have hbt1 : ∀ k ≤ j + 1, bt k ≤ G.μ 1 :=
    fun k hk ↦ (hbt k hk).trans (S.feasible.2.2 _ (S.mem_Icc hk)).2
  -- the barrier profile stays feasible
  have hp1 : ∀ (n k : ℕ), k ≤ j + 1 →
      (if k < j + 1 then max (G.μ (q j k)) (bt k - n * Λ) else G.μ 1) ≤ G.μ 1 := by
    intro n k hk
    split_ifs
    · refine max_le (S.anchor_le_top hk) ?_
      have := hbt1 k hk
      have : 0 ≤ (n : ℝ) * Λ := mul_nonneg (Nat.cast_nonneg _) hΛ0
      linarith
    · exact le_rfl
  have claim : ∀ (n k : ℕ), k ≤ j + 1 →
      (if k < j + 1 then max (G.μ (q j k)) (bt k - n * Λ) else G.μ 1) ≤ V j n k := by
    intro n
    induction n with
    | zero =>
      intro k hk
      rcases lt_or_eq_of_le hk with hk' | rfl
      · rw [ite_eq_left hk', S.init]
        exact max_le (S.feasible.2.2 _ (S.mem_Icc hk)).1 (by simpa using hbt k hk)
      · rw [ite_eq_right (lt_irrefl _), S.value_top]
    | succ n ih =>
      intro k hk
      rcases lt_or_eq_of_le hk with hk' | rfl
      · rw [ite_eq_left hk']
        have hpk : max (G.μ (q j k)) (bt k - n * Λ) ≤ V j n k := by
          have := ih k hk
          rwa [ite_eq_left hk'] at this
        have hpk1 := ih (k + 1) hk'
        have hpk1C := hp1 n (k + 1) hk'
        have hpkC : max (G.μ (q j k)) (bt k - n * Λ) ≤ G.μ 1 := by
          have := hp1 n k hk
          rwa [ite_eq_left hk'] at this
        have hpk1ge : bt (k + 1) - n * Λ
            ≤ (if k + 1 < j + 1 then max (G.μ (q j (k + 1))) (bt (k + 1) - n * Λ) else G.μ 1) := by
          split_ifs with h'
          · exact le_max_right _ _
          · have := hbt1 (k + 1) hk'
            have : 0 ≤ (n : ℝ) * Λ := mul_nonneg (Nat.cast_nonneg _) hΛ0
            linarith
        have hlo : G.μ (q j k) ≤ max (G.μ (q j k)) (bt k - n * Λ) := le_max_left _ _
        have hm := S.mem j n k hk
        have hmono := (S.cell hk').mono_noise (S.effect_abs hk' n) hlo hpk hm.2 hpk1C hpk1
        rw [S.step j n k hk']
        refine le_trans ?_ (clip_mono hmono)
        rcases le_or_gt (bt k - ((n + 1 : ℕ) : ℝ) * Λ) (G.μ (q j k)) with hcase | hcase
        · rw [max_eq_left hcase]
          exact lo_le_clip
        · rw [max_eq_right hcase.le]
          have hcast : ((n + 1 : ℕ) : ℝ) * Λ = (n : ℝ) * Λ + Λ := by push_cast; ring
          have hpk_eq : max (G.μ (q j k)) (bt k - n * Λ) = bt k - n * Λ :=
            max_eq_right (by rw [hcast] at hcase; linarith)
          have hgap : m₀ * G.gridΔ (q j) k
              ≤ (if k + 1 < j + 1 then max (G.μ (q j (k + 1))) (bt (k + 1) - n * Λ)
                  else G.μ 1) - max (G.μ (q j k)) (bt k - n * Λ) := by
            rw [hpk_eq]
            linarith [hinc k hk']
          have hw := S.weight_mem hk hlo hpkC
          have := metric_update_ge (C := G.μ 1) (R := G.R) (S.cell_pos hk') hm₀ hℓm
            (S.grid.step_pos j).le
            hlo hpkC (by linarith [S.range_le hk]) hw.1 hw.2 (S.effect_pos hk') (S.noise j n k)
            hgap
          rw [← hΛ] at this
          rw [hcast]
          linarith
      · rw [ite_eq_right (lt_irrefl _), S.value_top]
  intro n k hk
  rcases lt_or_eq_of_le hk with hk' | rfl
  · have := claim n k hk
    rw [ite_eq_left hk'] at this
    exact (le_max_right _ _).trans this
  · rw [S.value_top]
    have := hbt1 (j + 1) le_rfl
    have : 0 ≤ (n : ℝ) * Λ := mul_nonneg (Nat.cast_nonneg _) hΛ0
    linarith

/-- **Initial values of `u⁺`**: `u⁺(0, ·) ≤ b` (upper barrier and continuity of `b`). -/
theorem relaxedUpper_initial_le {T c : ℝ} (hT : 0 ≤ T) (hc : c ∈ Icc (0:ℝ) 1) :
    relaxedUpper (fun j ↦ j + 1) q h T V 0 c ≤ b c := by
  refine le_of_forall_pos_le_add fun γ hγ ↦ ?_
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (S.noise_tendsto.eventually (gt_mem_nhds one_pos))
  obtain ⟨δ₁, hδ₁, hδb⟩ := Metric.continuousWithinAt_iff.1 (S.feasible.1 c hc) (γ / 2)
    (half_pos hγ)
  obtain ⟨K, hK⟩ : ∃ K, K = φmax * (Abar + 1) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ mul_nonneg S.weightMax_pos.le (by linarith [S.effect_nonneg])
  have hδ₂ : 0 < γ / 2 / (K + 1) := div_pos (half_pos hγ) (by linarith)
  refine relaxedUpper_le S.grid (S.bound T) ⟨le_rfl, hT⟩ hc J (lt_min hδ₁ hδ₂)
    (fun j n k hj hn hk h1 h2 ↦ ?_)
  have hηj : η j < 1 := hJ j hj
  have hbar := S.le_upper_barrier j n k hk
  have hb := hδb (S.mem_Icc hk) (by rw [Real.dist_eq]; exact h2.trans_le (min_le_left _ _))
  rw [Real.dist_eq] at hb
  have hnh0 : 0 ≤ (n : ℝ) * h j := mul_nonneg (Nat.cast_nonneg _) (S.grid.step_pos j).le
  have hnh : (n : ℝ) * h j < γ / 2 / (K + 1) := by
    have := h1.trans_le (min_le_right _ _)
    rwa [sub_zero, abs_of_nonneg hnh0] at this
  have hφK : φmax * (Abar + η j) ≤ K :=
    hK ▸ mul_le_mul_of_nonneg_left (by linarith) S.weightMax_pos.le
  have e1 : (n : ℝ) * (h j * (φmax * (Abar + η j))) ≤ (n : ℝ) * h j * K := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hφK hnh0
  have e2 : (n : ℝ) * h j * K ≤ γ / 2 / (K + 1) * K :=
    mul_le_mul_of_nonneg_right hnh.le hK0
  have e3 : γ / 2 / (K + 1) * K ≤ γ / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith [(abs_lt.1 hb).2]

/-- **Initial values of `u⁻`**: `b ≤ u⁻(0, ·)` (lower barrier with `m₀ = ε/X(1)` and
`b̃_k = b(c_k) − ε − m₀ (X(1) − X(c_k))`, and continuity of `b`). -/
theorem le_relaxedLower_initial {T c : ℝ} (hT : 0 ≤ T) (hc : c ∈ Icc (0:ℝ) 1) :
    b c ≤ relaxedLower (fun j ↦ j + 1) q h T V 0 c := by
  have key : ∀ γ : ℝ, 0 < γ →
      relaxedUpper (fun j ↦ j + 1) q h T (fun j n k ↦ -V j n k) 0 c ≤ -b c + γ := by
    intro γ hγ
    obtain ⟨ε, hε⟩ : ∃ ε, ε = γ / 4 := ⟨_, rfl⟩
    have hε0 : 0 < ε := hε ▸ by positivity
    have hX1 := G.X_one_pos
    obtain ⟨m₀, hm₀⟩ : ∃ m₀, m₀ = ε / G.X 1 := ⟨_, rfl⟩
    have hm₀0 : 0 < m₀ := hm₀ ▸ div_pos hε0 hX1
    have hm₀X : m₀ * G.X 1 = ε := by rw [hm₀, div_mul_cancel₀ _ hX1.ne']
    obtain ⟨J, hJ⟩ := eventually_atTop.1 ((S.floor_tendsto.eventually (gt_mem_nhds hm₀0)).and
      (S.noise_tendsto.eventually (gt_mem_nhds one_pos)))
    obtain ⟨Λ₀, hΛ₀⟩ : ∃ Λ₀, Λ₀ = φmax * (G.R / m₀ + 1) := ⟨_, rfl⟩
    have hΛ₀0 : 0 ≤ Λ₀ := hΛ₀ ▸ mul_nonneg S.weightMax_pos.le
      (add_nonneg (div_nonneg G.R_nonneg hm₀0.le) zero_le_one)
    obtain ⟨δ₁, hδ₁, hδb⟩ := Metric.continuousWithinAt_iff.1 (S.feasible.1 c hc) ε hε0
    have hδ₂ : 0 < ε / (Λ₀ + 1) := div_pos hε0 (by linarith)
    refine relaxedUpper_le S.grid (S.negBound T) ⟨le_rfl, hT⟩ hc J (lt_min hδ₁ hδ₂)
      (fun j n k hj hn hk h1 h2 ↦ ?_)
    obtain ⟨hℓj, hηj⟩ := hJ j hj
    have hbar := S.lower_barrier hm₀0 hℓj.le
      (bt := fun k ↦ b (q j k) - ε - m₀ * (G.X 1 - G.X (q j k)))
      (fun k hk ↦ by
        have := G.X_monotoneOn (S.mem_Icc hk) ⟨zero_le_one, le_rfl⟩ (S.mem_Icc hk).2
        have := mul_nonneg hm₀0.le (sub_nonneg.2 this)
        show b (q j k) - ε - m₀ * (G.X 1 - G.X (q j k)) ≤ b (q j k)
        linarith)
      (fun k hk ↦ by
        have hb := S.feasible.2.1 (S.mem_Icc hk.le) (S.mem_Icc hk) (S.lt_succ j k hk).le
        show m₀ * (G.X (q j (k + 1)) - G.X (q j k))
          ≤ b (q j (k + 1)) - ε - m₀ * (G.X 1 - G.X (q j (k + 1)))
            - (b (q j k) - ε - m₀ * (G.X 1 - G.X (q j k)))
        nlinarith)
      n k hk
    have hb := hδb (S.mem_Icc hk) (by rw [Real.dist_eq]; exact h2.trans_le (min_le_left _ _))
    rw [Real.dist_eq] at hb
    have hXq : 0 ≤ G.X (q j k) := G.X_nonneg (S.mem_Icc hk)
    have hmX : m₀ * (G.X 1 - G.X (q j k)) ≤ ε := by nlinarith
    have hnh0 : 0 ≤ (n : ℝ) * h j := mul_nonneg (Nat.cast_nonneg _) (S.grid.step_pos j).le
    have hnh : (n : ℝ) * h j < ε / (Λ₀ + 1) := by
      have := h1.trans_le (min_le_right _ _)
      rwa [sub_zero, abs_of_nonneg hnh0] at this
    have hφΛ : φmax * (G.R / m₀ + η j) ≤ Λ₀ :=
      hΛ₀ ▸ mul_le_mul_of_nonneg_left (by linarith) S.weightMax_pos.le
    have e1 : (n : ℝ) * (h j * (φmax * (G.R / m₀ + η j))) ≤ (n : ℝ) * h j * Λ₀ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hφΛ hnh0
    have e2 : (n : ℝ) * h j * Λ₀ ≤ ε / (Λ₀ + 1) * Λ₀ :=
      mul_le_mul_of_nonneg_right hnh.le hΛ₀0
    have e3 : ε / (Λ₀ + 1) * Λ₀ ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith [(abs_lt.1 hb).1]
  have := le_of_forall_pos_le_add key
  unfold relaxedLower
  linarith

end InitialLayer

/-! ### Consistency: the relaxed limits are metric sub- and supersolutions -/

section Consistency

variable (S : MetricGridSetting G φ φmin φmax L Abar b q ℓ h η ξ V)
include S

/-- **`u⁺` at a strict maximum of `u⁺ − ψ`** (consistency, sub side).  Discrete maximisers of
`V − ψ` near `(t₀, c₀)` (`exists_relaxedUpper_argmax`) satisfy `metric_sub_step`, whose limit is
`PricingGame.metric_sub_limit`. -/
theorem sub_of_strictMax (T : ℝ) {ψ ψt ψc : ℝ → ℝ → ℝ}
    (hψt : ∀ s x : ℝ, HasDerivAt (fun σ ↦ ψ σ x) (ψt s x) s)
    (hψc : ∀ s x : ℝ, HasDerivAt (fun y ↦ ψ s y) (ψc s x) x)
    (hψtc : Continuous (fun z : ℝ × ℝ ↦ ψt z.1 z.2))
    (hψcc : Continuous (fun z : ℝ × ℝ ↦ ψc z.1 z.2))
    {t₀ c₀ : ℝ} (ht : t₀ ∈ Ioc (0:ℝ) T) (hc : c₀ ∈ Ico (0:ℝ) 1)
    (hstrict : ∀ z ∈ parabolicBox T, relaxedUpper (fun j ↦ j + 1) q h T V z.1 z.2 - ψ z.1 z.2
      + dist z (t₀, c₀) ^ 2 ≤ relaxedUpper (fun j ↦ j + 1) q h T V t₀ c₀ - ψ t₀ c₀) :
    (G.μ c₀ < relaxedUpper (fun j ↦ j + 1) q h T V t₀ c₀ →
      0 < ψc t₀ c₀ ∧ ψt t₀ c₀ + φ c₀ (relaxedUpper (fun j ↦ j + 1) q h T V t₀ c₀) *
        singularH G.A G.B G.μ c₀ (relaxedUpper (fun j ↦ j + 1) q h T V t₀ c₀) (ψc t₀ c₀) ≤ 0) ∧
    (relaxedUpper (fun j ↦ j + 1) q h T V t₀ c₀ ≤ G.μ c₀ →
      ψt t₀ c₀ ≤ φ c₀ (G.μ c₀) * G.A c₀) := by
  have hz₀ : ((t₀, c₀) : ℝ × ℝ) ∈ parabolicBox T := ⟨⟨ht.1.le, ht.2⟩, ⟨hc.1, hc.2.le⟩⟩
  have hψcont : Continuous (fun z : ℝ × ℝ ↦ ψ z.1 z.2) :=
    testFun_continuous hψt hψc hψtc hψcc
  have hδ₀ : 0 < min t₀ (1 - c₀) := lt_min ht.1 (by linarith [hc.2])
  have key : ∀ i : ℕ, ∃ j n k : ℕ, i ≤ j ∧ k < j + 1 ∧
      |(n : ℝ) * h j + h j - t₀| < 1 / ((i : ℝ) + 1) ∧ |q j k - c₀| < 1 / ((i : ℝ) + 1) ∧
      |V j (n + 1) k - relaxedUpper (fun j ↦ j + 1) q h T V t₀ c₀| < 1 / ((i : ℝ) + 1) ∧
      G.μ (q j k) ≤ min (V j (n + 1) k - ψ ((n : ℝ) * h j + h j) (q j k)
        + ψ ((n : ℝ) * h j) (q j k)) (G.μ 1) ∧
      (ψ ((n : ℝ) * h j + h j) (q j k) - ψ ((n : ℝ) * h j) (q j k)) / h j
        ≤ φ (q j k) (min (V j (n + 1) k - ψ ((n : ℝ) * h j + h j) (q j k)
          + ψ ((n : ℝ) * h j) (q j k)) (G.μ 1)) * (G.A (q j k) + η j) ∧
      (G.μ (q j k) < V j (n + 1) k →
        (ψ ((n : ℝ) * h j + h j) (q j k) - ψ ((n : ℝ) * h j) (q j k)) / h j
          ≤ φ (q j k) (min (V j (n + 1) k - ψ ((n : ℝ) * h j + h j) (q j k)
            + ψ ((n : ℝ) * h j) (q j k)) (G.μ 1)) *
            (G.A (q j k) + η j - (min (V j (n + 1) k - ψ ((n : ℝ) * h j + h j) (q j k)
              + ψ ((n : ℝ) * h j) (q j k)) (G.μ 1) - G.μ (q j k)) /
              max ((ψ ((n : ℝ) * h j) (q j (k + 1)) - ψ ((n : ℝ) * h j) (q j k)) /
                G.gridΔ (q j) k) (ℓ j))) := by
    intro i
    have hδ : 0 < min (1 / ((i : ℝ) + 1)) (min t₀ (1 - c₀)) := lt_min (by positivity) hδ₀
    obtain ⟨j, n, k, hij, hnT, hkN, hnt, hkc, hval, hmaxd⟩ :=
      exists_relaxedUpper_argmax S.grid (S.bound T) hψcont hz₀ hstrict hδ i
    have hδ1 := min_le_left (1 / ((i : ℝ) + 1)) (min t₀ (1 - c₀))
    have hδ2 := (min_le_right (1 / ((i : ℝ) + 1)) (min t₀ (1 - c₀))).trans (min_le_left _ _)
    have hδ3 := (min_le_right (1 / ((i : ℝ) + 1)) (min t₀ (1 - c₀))).trans (min_le_right _ _)
    have hkN₁ : k ≤ j + 1 := hkN
    have hn0 : n ≠ 0 := by
      rintro rfl
      have := (abs_lt.1 hnt).1
      simp only [Nat.cast_zero, zero_mul] at this
      linarith
    have hkN' : k < j + 1 := by
      rcases lt_or_eq_of_le hkN₁ with hlt | heq
      · exact hlt
      · rw [heq, S.top j] at hkc
        have := (abs_lt.1 hkc).2
        linarith
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hcast : ((n' + 1 : ℕ) : ℝ) * h j = (n' : ℝ) * h j + h j := by push_cast; ring
    rw [hcast] at hnT hnt hmaxd
    have hn'T : (n' : ℝ) * h j ≤ T := by linarith [S.grid.step_pos j]
    have hu : V j n' k - ψ ((n' : ℝ) * h j) (q j k)
        ≤ V j (n' + 1) k - ψ ((n' : ℝ) * h j + h j) (q j k) := hmaxd n' k hn'T hkN
    have hv : V j n' (k + 1) - ψ ((n' : ℝ) * h j) (q j (k + 1))
        ≤ V j (n' + 1) k - ψ ((n' : ℝ) * h j + h j) (q j k) := hmaxd n' (k + 1) hn'T hkN'
    have hmk := S.mem j n' k hkN₁
    have hmk1 := S.mem j n' (k + 1) hkN'
    obtain ⟨h1, h2, h3⟩ := metric_sub_step (S.cell hkN') (S.grid.step_pos j)
      (S.effect_abs hkN' n') (S.effect_pos hkN') (S.noise j n' k) hmk.1 hmk.2 hmk1.2
      (S.step j n' k hkN') hu hv
    exact ⟨j, n', k, hij, hkN', hnt.trans_le hδ1, hkc.trans_le hδ1, hval.trans_le hδ1, h1, h2,
      h3⟩
  choose jm nm km hjm hkm htime hcost hval hmem hineq1 hineq2 using key
  have hj : Tendsto jm atTop atTop := tendsto_atTop_mono hjm tendsto_id
  have hH : Tendsto (fun i ↦ h (jm i)) atTop (𝓝 0) := S.grid.step_tendsto.comp hj
  have hT1 : Tendsto (fun i ↦ (nm i : ℝ) * h (jm i) + h (jm i)) atTop (𝓝 t₀) :=
    tendsto_of_abs_sub_lt_one_div htime
  have hT0 : Tendsto (fun i ↦ (nm i : ℝ) * h (jm i)) atTop (𝓝 t₀) := by
    have := hT1.sub hH
    rw [sub_zero] at this
    exact this.congr fun i ↦ by ring
  have hQ : Tendsto (fun i ↦ q (jm i) (km i)) atTop (𝓝 c₀) :=
    tendsto_of_abs_sub_lt_one_div hcost
  exact G.metric_sub_limit S.metric hψt hψc hψtc hψcc hc
    (S.relaxedUpper_le_top ⟨ht.1.le, ht.2⟩ ⟨hc.1, hc.2.le⟩) (fun i ↦ S.grid.step_pos _) hH hT0
    hQ (S.tendsto_succ hj hkm hQ) (fun i ↦ S.lt_succ _ _ (hkm i))
    (fun i ↦ S.mem_Icc (hkm i).le) (tendsto_of_abs_sub_lt_one_div hval)
    (fun i ↦ S.floor_pos _) (S.floor_tendsto.comp hj) (S.noise_tendsto.comp hj) hmem hineq1
    hineq2

/-- **`u⁺` is a metric subsolution.** -/
theorem isMetricSub (T : ℝ) :
    IsMetricSub φ G.A G.B G.μ T (relaxedUpper (fun j ↦ j + 1) q h T V) := by
  intro ψ ψt ψc t₀ c₀ ht hc hψt hψc hψtc hψcc hmax
  obtain ⟨h1, h2, h3, h4⟩ := testFun_add_penalty hψt hψc hψtc hψcc 1 t₀ c₀
  have hstrict : ∀ z ∈ parabolicBox T,
      relaxedUpper (fun j ↦ j + 1) q h T V z.1 z.2
        - (ψ z.1 z.2 + 1 * ((z.1 - t₀) ^ 2 + (z.2 - c₀) ^ 2)) + dist z (t₀, c₀) ^ 2
      ≤ relaxedUpper (fun j ↦ j + 1) q h T V t₀ c₀
        - (ψ t₀ c₀ + 1 * ((t₀ - t₀) ^ 2 + (c₀ - c₀) ^ 2)) := by
    intro z hz
    have e1 : relaxedUpper (fun j ↦ j + 1) q h T V z.1 z.2 - ψ z.1 z.2
        ≤ relaxedUpper (fun j ↦ j + 1) q h T V t₀ c₀ - ψ t₀ c₀ := hmax hz
    have e2 := dist_sq_le_penalty z t₀ c₀
    simp only [sub_self]
    nlinarith
  obtain ⟨e1, e2⟩ := S.sub_of_strictMax T h1 h2 h3 h4 ht hc hstrict
  simp only [sub_self, mul_zero, add_zero] at e1 e2
  exact ⟨e1, e2⟩

/-- **`u⁻` at a strict minimum of `u⁻ − ψ` with positive test slope** (consistency, super
side).  Discrete minimisers of `V − ψ` satisfy `metric_super_step` once the cap is inactive, and
`PricingGame.metric_super_limit` takes the limit. -/
theorem super_of_strictMin (T : ℝ) {ψ ψt ψc : ℝ → ℝ → ℝ}
    (hψt : ∀ s x : ℝ, HasDerivAt (fun σ ↦ ψ σ x) (ψt s x) s)
    (hψc : ∀ s x : ℝ, HasDerivAt (fun y ↦ ψ s y) (ψc s x) x)
    (hψtc : Continuous (fun z : ℝ × ℝ ↦ ψt z.1 z.2))
    (hψcc : Continuous (fun z : ℝ × ℝ ↦ ψc z.1 z.2))
    {t₀ c₀ : ℝ} (ht : t₀ ∈ Ioc (0:ℝ) T) (hc : c₀ ∈ Ico (0:ℝ) 1)
    (hstrict : ∀ z ∈ parabolicBox T,
      relaxedUpper (fun j ↦ j + 1) q h T (fun j n k ↦ -V j n k) z.1 z.2 - -ψ z.1 z.2
        + dist z (t₀, c₀) ^ 2
      ≤ relaxedUpper (fun j ↦ j + 1) q h T (fun j n k ↦ -V j n k) t₀ c₀ - -ψ t₀ c₀)
    (hψc₀ : 0 < ψc t₀ c₀) :
    0 ≤ ψt t₀ c₀ + φ c₀ (relaxedLower (fun j ↦ j + 1) q h T V t₀ c₀) *
      singularH G.A G.B G.μ c₀ (relaxedLower (fun j ↦ j + 1) q h T V t₀ c₀) (ψc t₀ c₀) := by
  have hz₀ : ((t₀, c₀) : ℝ × ℝ) ∈ parabolicBox T := ⟨⟨ht.1.le, ht.2⟩, ⟨hc.1, hc.2.le⟩⟩
  have hψcont : Continuous (fun z : ℝ × ℝ ↦ -ψ z.1 z.2) :=
    (testFun_continuous hψt hψc hψtc hψcc).neg
  have hδ₀ : 0 < min t₀ (1 - c₀) := lt_min ht.1 (by linarith [hc.2])
  have key : ∀ i : ℕ, ∃ j n k : ℕ, i ≤ j ∧ k < j + 1 ∧
      |(n : ℝ) * h j + h j - t₀| < 1 / ((i : ℝ) + 1) ∧ |q j k - c₀| < 1 / ((i : ℝ) + 1) ∧
      |V j (n + 1) k - relaxedLower (fun j ↦ j + 1) q h T V t₀ c₀| < 1 / ((i : ℝ) + 1) ∧
      max (V j (n + 1) k - ψ ((n : ℝ) * h j + h j) (q j k) + ψ ((n : ℝ) * h j) (q j k))
        (G.μ (q j k)) ≤ G.μ 1 ∧
      (0 < ψ ((n : ℝ) * h j + h j) (q j (k + 1)) - ψ ((n : ℝ) * h j + h j) (q j k) →
        φ (q j k) (max (V j (n + 1) k - ψ ((n : ℝ) * h j + h j) (q j k)
            + ψ ((n : ℝ) * h j) (q j k)) (G.μ (q j k))) *
          (G.A (q j k) - η j - (max (V j (n + 1) k - ψ ((n : ℝ) * h j + h j) (q j k)
              + ψ ((n : ℝ) * h j) (q j k)) (G.μ (q j k)) - G.μ (q j k)) /
            max ((ψ ((n : ℝ) * h j) (q j (k + 1)) - ψ ((n : ℝ) * h j) (q j k)) /
              G.gridΔ (q j) k) (ℓ j))
          ≤ (ψ ((n : ℝ) * h j + h j) (q j k) - ψ ((n : ℝ) * h j) (q j k)) / h j) := by
    intro i
    have hδ : 0 < min (1 / ((i : ℝ) + 1)) (min t₀ (1 - c₀)) := lt_min (by positivity) hδ₀
    obtain ⟨j, n, k, hij, hnT, hkN, hnt, hkc, hval, hmaxd⟩ :=
      exists_relaxedUpper_argmax S.grid (S.negBound T) hψcont hz₀ hstrict hδ i
    have hδ1 := min_le_left (1 / ((i : ℝ) + 1)) (min t₀ (1 - c₀))
    have hδ2 := (min_le_right (1 / ((i : ℝ) + 1)) (min t₀ (1 - c₀))).trans (min_le_left _ _)
    have hδ3 := (min_le_right (1 / ((i : ℝ) + 1)) (min t₀ (1 - c₀))).trans (min_le_right _ _)
    have hkN₁ : k ≤ j + 1 := hkN
    have hn0 : n ≠ 0 := by
      rintro rfl
      have := (abs_lt.1 hnt).1
      simp only [Nat.cast_zero, zero_mul] at this
      linarith
    have hkN' : k < j + 1 := by
      rcases lt_or_eq_of_le hkN₁ with hlt | heq
      · exact hlt
      · rw [heq, S.top j] at hkc
        have := (abs_lt.1 hkc).2
        linarith
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hcast : ((n' + 1 : ℕ) : ℝ) * h j = (n' : ℝ) * h j + h j := by push_cast; ring
    rw [hcast] at hnT hnt hmaxd
    have hn'T : (n' : ℝ) * h j ≤ T := by linarith [S.grid.step_pos j]
    have hu : -V j n' k - -ψ ((n' : ℝ) * h j) (q j k)
        ≤ -V j (n' + 1) k - -ψ ((n' : ℝ) * h j + h j) (q j k) := hmaxd n' k hn'T hkN
    have hv : -V j n' (k + 1) - -ψ ((n' : ℝ) * h j) (q j (k + 1))
        ≤ -V j (n' + 1) k - -ψ ((n' : ℝ) * h j + h j) (q j k) := hmaxd n' (k + 1) hn'T hkN'
    have hcap : -V j (n' + 1) (k + 1) - -ψ ((n' : ℝ) * h j + h j) (q j (k + 1))
        ≤ -V j (n' + 1) k - -ψ ((n' : ℝ) * h j + h j) (q j k) := by
      have := hmaxd (n' + 1) (k + 1) (by rw [hcast]; exact hnT) hkN'
      rw [hcast] at this
      exact this
    have hval' : |V j (n' + 1) k - relaxedLower (fun j ↦ j + 1) q h T V t₀ c₀|
        < 1 / ((i : ℝ) + 1) := by
      have e : V j (n' + 1) k - relaxedLower (fun j ↦ j + 1) q h T V t₀ c₀
          = -(-V j (n' + 1) k
            - relaxedUpper (fun j ↦ j + 1) q h T (fun j n k ↦ -V j n k) t₀ c₀) := by
        unfold relaxedLower
        ring
      rw [e, abs_neg]
      exact hval.trans_le hδ1
    have hmk := S.mem j n' k hkN₁
    have hmk1 := S.mem j n' (k + 1) hkN'
    have hmk1' := S.mem j (n' + 1) (k + 1) hkN'
    have hmemk : max (V j (n' + 1) k - ψ ((n' : ℝ) * h j + h j) (q j k)
        + ψ ((n' : ℝ) * h j) (q j k)) (G.μ (q j k)) ≤ G.μ 1 :=
      max_le (by linarith [hmk.2]) (S.anchor_le_top hkN₁)
    refine ⟨j, n', k, hij, hkN', hnt.trans_le hδ1, hkc.trans_le hδ1, hval', hmemk,
      fun hpos ↦ ?_⟩
    have hwC : V j (n' + 1) k < G.μ 1 := by linarith [hmk1'.2]
    exact metric_super_step (S.cell hkN') (S.grid.step_pos j) (S.effect_abs hkN' n')
      (S.noise j n' k) hmk.1 hmk.2 hmk1.2 (S.step j n' k hkN') (by linarith) (by linarith) hwC
  choose jm nm km hjm hkm htime hcost hval hmem hineq using key
  have hj : Tendsto jm atTop atTop := tendsto_atTop_mono hjm tendsto_id
  have hH : Tendsto (fun i ↦ h (jm i)) atTop (𝓝 0) := S.grid.step_tendsto.comp hj
  have hT1 : Tendsto (fun i ↦ (nm i : ℝ) * h (jm i) + h (jm i)) atTop (𝓝 t₀) :=
    tendsto_of_abs_sub_lt_one_div htime
  have hT0 : Tendsto (fun i ↦ (nm i : ℝ) * h (jm i)) atTop (𝓝 t₀) := by
    have := hT1.sub hH
    rw [sub_zero] at this
    exact this.congr fun i ↦ by ring
  have hQ : Tendsto (fun i ↦ q (jm i) (km i)) atTop (𝓝 c₀) :=
    tendsto_of_abs_sub_lt_one_div hcost
  have hzT : t₀ ∈ Icc (0:ℝ) T := ⟨ht.1.le, ht.2⟩
  have hzc : c₀ ∈ Icc (0:ℝ) 1 := ⟨hc.1, hc.2.le⟩
  exact G.metric_super_limit S.metric hψt hψc hψtc hψcc hc
    (S.anchor_le_relaxedLower hzT hzc) (S.relaxedLower_le_top hzT hzc) hψc₀
    (fun i ↦ S.grid.step_pos _) hH hT0 hQ (S.tendsto_succ hj hkm hQ)
    (fun i ↦ S.lt_succ _ _ (hkm i)) (fun i ↦ S.mem_Icc (hkm i).le)
    (tendsto_of_abs_sub_lt_one_div hval) (S.floor_tendsto.comp hj) (S.noise_tendsto.comp hj)
    hmem hineq

/-- **`u⁻` is a metric supersolution.** -/
theorem isMetricSuper (T : ℝ) :
    IsMetricSuper φ G.A G.B G.μ T (relaxedLower (fun j ↦ j + 1) q h T V) := by
  intro ψ ψt ψc t₀ c₀ ht hc hψt hψc hψtc hψcc hmin hψc₀
  obtain ⟨h1, h2, h3, h4⟩ := testFun_add_penalty hψt hψc hψtc hψcc (-1) t₀ c₀
  have hstrict : ∀ z ∈ parabolicBox T,
      relaxedUpper (fun j ↦ j + 1) q h T (fun j n k ↦ -V j n k) z.1 z.2
        - -(ψ z.1 z.2 + -1 * ((z.1 - t₀) ^ 2 + (z.2 - c₀) ^ 2)) + dist z (t₀, c₀) ^ 2
      ≤ relaxedUpper (fun j ↦ j + 1) q h T (fun j n k ↦ -V j n k) t₀ c₀
        - -(ψ t₀ c₀ + -1 * ((t₀ - t₀) ^ 2 + (c₀ - c₀) ^ 2)) := by
    intro z hz
    have e1 : relaxedLower (fun j ↦ j + 1) q h T V t₀ c₀ - ψ t₀ c₀
        ≤ relaxedLower (fun j ↦ j + 1) q h T V z.1 z.2 - ψ z.1 z.2 := hmin hz
    have e2 := dist_sq_le_penalty z t₀ c₀
    unfold relaxedLower at e1
    simp only [sub_self]
    nlinarith
  have hψc₀' : 0 < ψc t₀ c₀ + -1 * (2 * (c₀ - c₀)) := by
    simp only [sub_self, mul_zero, add_zero]
    exact hψc₀
  have := S.super_of_strictMin T h1 h2 h3 h4 ht hc hstrict hψc₀'
  simp only [sub_self, mul_zero, add_zero] at this
  exact this

end Consistency

end MetricGridSetting

end MobiusPricingGames
