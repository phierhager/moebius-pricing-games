/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Grid.Euclidean.StochasticMartingale
import MobiusPricingGames.Grid.Mirror.Stochastic

/-!
# Theorem 5(b): martingale noise, almost sure convergence

Paper: Theorem 5(b).

* **Adaptedness** (`GridMetric.continuous_clip`, `measurable_gridStepM`,
  `gridIterVM_measurable`): if the noise `ξ m k` (`k < N`) is `𝓕 (m+1)`-measurable, the metric
  iterate `β^m` is `𝓕 m`-measurable in every coordinate.  No measurability hypothesis on the
  weights is needed: a grid metric weight is Lipschitz on the feasible prices, so
  `z ↦ φ_k(clip (μ k) (μ N) z)` is continuous on `ℝ`, and the iterates are feasible, so
  `φ_k(β^m_k) = φ_k(clip (β^m_k))`.
* **The effective noise is a martingale difference sequence**
  (`ae_effective_noise_converges`): `ζ m k = φ_k(β^m_k) ξ m k` is `𝓕 (m+1)`-measurable, square
  integrable (`|φ_k| ≤ φmax` on the feasible prices), `P[ζ m k | 𝓕 m] = φ_k(β^m_k) P[ξ m k | 𝓕 m]
  = 0` (pull-out property for the bounded `𝓕 m`-measurable factor) and
  `E[ζ m k²] ≤ φmax² σ²`; so with `∑ h² < ∞` the effective noise series converge almost surely
  (`ae_martingale_series_converges`).
* **Theorem 5 in a separable geometry** (`ae_gridIterVM_tendsto`): with Robbins–Monro steps
  (`∑ h = ∞`, `∑ h² < ∞`) and the metric CFL condition without noise term, almost surely the
  metric iterates converge to `gridRestP` (`gridIterVM_tendsto` pathwise).
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology MeasureTheory

section Measurability

variable {N : ℕ} {A Δ μ : ℕ → ℝ} {φ : ℕ → ℝ → ℝ} {ℓ : ℝ}

/-- A grid metric weight read through the projection onto the feasible prices,
`z ↦ φ_k(clip (μ k) (μ N) z)`, is continuous on `ℝ`: the weight is Lipschitz on `[μ k, μ N]`. -/
theorem GridMetric.continuous_clip {φmin φmax L : ℝ} (hφ : GridMetric N μ φ φmin φmax L)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) {k : ℕ} (hk : k < N) :
    Continuous (fun z => φ k (clip (μ k) (μ N) z)) := by
  have hμkN := grid_mu_le hμ hk.le le_rfl
  have hlip : LipschitzOnWith (Real.toNNReal L) (φ k) (Icc (μ k) (μ N)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hφ.lip_nonneg]
    exact hφ.abs_sub_le hk ⟨hx.1, hx.2⟩ ⟨hy.1, hy.2⟩
  have hclip : Continuous (clip (μ k) (μ N)) := by
    show Continuous (fun z => max (μ k) (min (μ N) z))
    exact continuous_const.max (continuous_const.min continuous_id)
  exact hlip.continuousOn.comp_continuous hclip fun z => ⟨lo_le_clip, clip_le_hi hμkN⟩

/-- One coordinate of the metric step is measurable in the previous profile and the noise. -/
theorem measurable_gridStepM {Ω : Type*} {mΩ : MeasurableSpace Ω} {hm : ℝ}
    {b ζ : Ω → ℕ → ℝ} {k : ℕ} (hbk : Measurable fun ω => b ω k)
    (hbk1 : Measurable fun ω => b ω (k + 1)) (hφb : Measurable fun ω => φ k (b ω k))
    (hζk : Measurable fun ω => ζ ω k) :
    Measurable fun ω => gridStepM N A Δ μ φ ℓ hm (ζ ω) (b ω) k := by
  rcases lt_or_ge k N with hk | hk
  · simp only [gridStepM_of_lt hk, clip, gridField]
    have hden : Measurable fun ω => max (b ω (k + 1) - b ω k) (ℓ * Δ k) :=
      (hbk1.sub hbk).max measurable_const
    have hfrac : Measurable fun ω => Δ k * (b ω k - μ k) / max (b ω (k + 1) - b ω k) (ℓ * Δ k) :=
      ((hbk.sub_const (μ k)).const_mul (Δ k)).div hden
    have hfield : Measurable fun ω =>
        A k - Δ k * (b ω k - μ k) / max (b ω (k + 1) - b ω k) (ℓ * Δ k) + ζ ω k :=
      (hfrac.const_sub (A k)).add hζk
    exact measurable_const.max (measurable_const.min (hbk.add ((hφb.const_mul hm).mul hfield)))
  · simp only [gridStepM_of_ge hk]
    exact measurable_const

/-- **The metric iterates are adapted.**  If the noise `ξ m k` (`k < N`) is
`𝓕 (m+1)`-measurable, every coordinate of the metric iterate `β^m` is `𝓕 m`-measurable. -/
theorem gridIterVM_measurable {Ω : Type*} {m0 : MeasurableSpace Ω} {𝓕 : Filtration ℕ m0}
    {φmin φmax L : ℝ} (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hφ : GridMetric N μ φ φmin φmax L)
    {h : ℕ → ℝ} {ξ : ℕ → ℕ → Ω → ℝ} (hmeas : ∀ m, ∀ k < N, Measurable[𝓕 (m + 1)] (ξ m k))
    {b₀ : ℕ → ℝ} (hb₀ : ∀ k ≤ N, μ k ≤ b₀ k ∧ b₀ k ≤ μ N) :
    ∀ m k, Measurable[𝓕 m] fun ω => gridIterVM N A Δ μ φ ℓ h (fun j i => ξ j i ω) b₀ m k := by
  intro m
  induction m with
  | zero =>
    intro k
    exact measurable_const
  | succ m ih =>
    intro k
    have hprev : ∀ j, Measurable[𝓕 (m + 1)]
        fun ω => gridIterVM N A Δ μ φ ℓ h (fun j i => ξ j i ω) b₀ m j :=
      fun j => (ih j).mono (𝓕.mono (Nat.le_succ m)) le_rfl
    rcases lt_or_ge k N with hk | hk
    · have hφβ : Measurable[𝓕 (m + 1)]
          fun ω => φ k (gridIterVM N A Δ μ φ ℓ h (fun j i => ξ j i ω) b₀ m k) := by
        have e : (fun ω => φ k (gridIterVM N A Δ μ φ ℓ h (fun j i => ξ j i ω) b₀ m k))
            = (fun z => φ k (clip (μ k) (μ N) z))
              ∘ (fun ω => gridIterVM N A Δ μ φ ℓ h (fun j i => ξ j i ω) b₀ m k) := by
          funext ω
          have hf := gridIterVM_mem (A := A) (Δ := Δ) (φ := φ) (ℓ := ℓ) (h := h)
            (ξ := fun j i => ξ j i ω) hμ hb₀ m k hk.le
          simp only [Function.comp, clip_eq_self hf.1 hf.2]
        rw [e]
        exact (hφ.continuous_clip hμ hk).measurable.comp (hprev k)
      show Measurable[𝓕 (m + 1)] fun ω => gridStepM N A Δ μ φ ℓ (h m) (fun i => ξ m i ω)
        (gridIterVM N A Δ μ φ ℓ h (fun j i => ξ j i ω) b₀ m) k
      exact measurable_gridStepM (b := fun ω => gridIterVM N A Δ μ φ ℓ h (fun j i => ξ j i ω) b₀ m)
        (ζ := fun ω i => ξ m i ω) (hprev k) (hprev (k + 1)) hφβ (hmeas m k hk)
    · have e : (fun ω => gridIterVM N A Δ μ φ ℓ h (fun j i => ξ j i ω) b₀ (m + 1) k)
          = fun _ => μ N := by
        funext ω
        rw [gridIterVM_succ, gridStepM_of_ge hk]
      rw [e]
      exact measurable_const

end Measurability

section AlmostSure

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℕ m0} {N : ℕ} {A Δ μ : ℕ → ℝ} {φ : ℕ → ℝ → ℝ} {ℓ : ℝ}

/-- **The effective noise series converge almost surely.**  If every `ξ m k` (`k < N`) is
`𝓕 (m+1)`-measurable, square integrable, with `P[ξ m k | 𝓕 m] = 0` and `E[ξ m k²] ≤ σ²`, and the
deterministic steps satisfy `∑ h m² < ∞`, then for almost every `ω` and every `k < N` the series
of the effective noise `∑_m h m φ_k(β^m_k(ω)) ξ m k ω` along the trajectory converges: the
effective noise is again a martingale difference sequence, with `E[ζ m k²] ≤ φmax² σ²`. -/
theorem ae_effective_noise_converges {φmin φmax L : ℝ} (hμ : ∀ k < N, μ k ≤ μ (k + 1))
    (hφ : GridMetric N μ φ φmin φmax L) {h : ℕ → ℝ} (hh2 : Summable (fun m => h m ^ 2))
    {ξ : ℕ → ℕ → Ω → ℝ} {σ : ℝ}
    (hmeas : ∀ m, ∀ k < N, StronglyMeasurable[𝓕 (m + 1)] (ξ m k))
    (hL2 : ∀ m, ∀ k < N, MemLp (ξ m k) 2 P) (hcond : ∀ m, ∀ k < N, P[ξ m k | 𝓕 m] =ᵐ[P] 0)
    (hvar : ∀ m, ∀ k < N, ∫ ω, ξ m k ω ^ 2 ∂P ≤ σ ^ 2)
    {b₀ : ℕ → ℝ} (hb₀ : ∀ k ≤ N, μ k ≤ b₀ k ∧ b₀ k ≤ μ N) :
    ∀ᵐ ω ∂P, ∀ k < N, ∃ S, Tendsto (fun n => ∑ m ∈ Finset.range n,
      h m * (φ k (gridIterVM N A Δ μ φ ℓ h (fun j i => ξ j i ω) b₀ m k) * ξ m k ω))
        atTop (𝓝 S) := by
  have hβ := gridIterVM_measurable (A := A) (Δ := Δ) (ℓ := ℓ) (𝓕 := 𝓕) (h := h) hμ hφ
    (fun m k hk => (hmeas m k hk).measurable) hb₀
  rw [ae_all_iff]
  intro k
  by_cases hk : k < N
  · have hφmax : 0 ≤ φmax :=
      hφ.min_pos.le.trans (hφ.min_le_max hμ (lt_of_le_of_lt (Nat.zero_le k) hk))
    -- the weight along the trajectory
    set f : ℕ → Ω → ℝ :=
      fun m ω => φ k (gridIterVM N A Δ μ φ ℓ h (fun j i => ξ j i ω) b₀ m k) with hf
    have hfmeas : ∀ m, StronglyMeasurable[𝓕 m] (f m) := fun m => by
      have e : f m = (fun z => φ k (clip (μ k) (μ N) z))
          ∘ (fun ω => gridIterVM N A Δ μ φ ℓ h (fun j i => ξ j i ω) b₀ m k) := by
        funext ω
        have hfe := gridIterVM_mem (A := A) (Δ := Δ) (φ := φ) (ℓ := ℓ) (h := h)
          (ξ := fun j i => ξ j i ω) hμ hb₀ m k hk.le
        simp only [hf, Function.comp, clip_eq_self hfe.1 hfe.2]
      rw [e]
      exact ((hφ.continuous_clip hμ hk).measurable.comp (hβ m k)).stronglyMeasurable
    have hfle : ∀ m ω, |f m ω| ≤ φmax := fun m ω =>
      hφ.abs_le hk (gridIterVM_mem hμ hb₀ m k hk.le)
    -- the effective noise `ζ m k = f m · ξ m k` is a martingale difference sequence
    have hX : ∀ m, StronglyMeasurable[𝓕 (m + 1)] (f m * ξ m k) := fun m =>
      ((hfmeas m).mono (𝓕.mono (Nat.le_succ m))).mul (hmeas m k hk)
    have hXL2 : ∀ m, MemLp (f m * ξ m k) 2 P := fun m => by
      refine MemLp.of_le ((hL2 m k hk).const_mul φmax)
        ((hX m).mono (𝓕.le (m + 1))).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hφmax]
      exact mul_le_mul_of_nonneg_right (hfle m ω) (abs_nonneg _)
    have hXcond : ∀ m, P[f m * ξ m k | 𝓕 m] =ᵐ[P] 0 := fun m => by
      have h1 := condExp_mul_of_stronglyMeasurable_left (hfmeas m)
        ((hXL2 m).integrable one_le_two) ((hL2 m k hk).integrable one_le_two)
      filter_upwards [h1, hcond m k hk] with ω h1ω h2ω
      rw [h1ω, Pi.mul_apply, h2ω]
      simp
    have hXvar : ∀ m, ∫ ω, (f m * ξ m k) ω ^ 2 ∂P ≤ φmax ^ 2 * σ ^ 2 := fun m => by
      have hle : ∀ ω, (f m * ξ m k) ω ^ 2 ≤ φmax ^ 2 * ξ m k ω ^ 2 := fun ω => by
        rw [Pi.mul_apply, mul_pow]
        have h2 : f m ω ^ 2 ≤ φmax ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hfle m ω) 2
        exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      calc ∫ ω, (f m * ξ m k) ω ^ 2 ∂P ≤ ∫ ω, φmax ^ 2 * ξ m k ω ^ 2 ∂P :=
            integral_mono (hXL2 m).integrable_sq ((hL2 m k hk).integrable_sq.const_mul _) hle
        _ = φmax ^ 2 * ∫ ω, ξ m k ω ^ 2 ∂P := integral_const_mul _ _
        _ ≤ φmax ^ 2 * σ ^ 2 := mul_le_mul_of_nonneg_left (hvar m k hk) (sq_nonneg _)
    filter_upwards [ae_martingale_series_converges hX hXL2 hXcond hXvar hh2] with ω hω _
    exact hω
  · exact Eventually.of_forall fun _ hk' => absurd hk' hk

/-- **Theorem 5 in a separable geometry (almost sure convergence).**  Let `A ≥ 0` on `[0, N]`
with `A k > 0` below the top, `A k ≤ Ā`, `Δ > 0`, `μ` non-decreasing, `ℓ > 0`,
`R ≥ μ N − μ 0`, weights with the grid metric bounds, Robbins–Monro steps `h m ≥ 0` with
`∑ h = ∞`, `∑ h² < ∞` and the metric CFL condition `MetricCFL N Δ ℓ (h m) R φmax L Ā 0`, and
martingale-difference noise: `ξ m k` is `𝓕 (m+1)`-measurable, square integrable,
`P[ξ m k | 𝓕 m] = 0` and `E[ξ m k²] ≤ σ²` (for the coordinates `k < N`; the others are never
used).  Then almost surely the metric iterates converge to the rest point from every feasible
start. -/
theorem ae_gridIterVM_tendsto (hA : ∀ k ≤ N, 0 ≤ A k) (hApos : ∀ k < N, 0 < A k)
    (hΔ : ∀ k < N, 0 < Δ k) (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ)
    {R φmin φmax L Abar : ℝ} (hR : μ N - μ 0 ≤ R) (hφ : GridMetric N μ φ φmin φmax L)
    (hAbar : ∀ k < N, A k ≤ Abar) {h : ℕ → ℝ} (hh : ∀ m, 0 ≤ h m)
    (hcfl : ∀ m, MetricCFL N Δ ℓ (h m) R φmax L Abar 0) (hsum : ¬ Summable h)
    (hh2 : Summable (fun m => h m ^ 2)) {ξ : ℕ → ℕ → Ω → ℝ} {σ : ℝ}
    (hmeas : ∀ m, ∀ k < N, StronglyMeasurable[𝓕 (m + 1)] (ξ m k))
    (hL2 : ∀ m, ∀ k < N, MemLp (ξ m k) 2 P) (hcond : ∀ m, ∀ k < N, P[ξ m k | 𝓕 m] =ᵐ[P] 0)
    (hvar : ∀ m, ∀ k < N, ∫ ω, ξ m k ω ^ 2 ∂P ≤ σ ^ 2)
    {b₀ : ℕ → ℝ} (hb₀ : ∀ k ≤ N, μ k ≤ b₀ k ∧ b₀ k ≤ μ N) :
    ∀ᵐ ω ∂P, ∀ k ≤ N, Tendsto (fun m => gridIterVM N A Δ μ φ ℓ h (fun j i => ξ j i ω) b₀ m k)
      atTop (𝓝 (gridRestP N A Δ μ ℓ k)) := by
  filter_upwards [ae_effective_noise_converges (A := A) (Δ := Δ) (ℓ := ℓ) hμ hφ hh2 hmeas hL2
    hcond hvar hb₀] with ω hω
  exact gridIterVM_tendsto hA hApos hΔ hμ hℓ hR hφ hAbar hh hcfl hsum hω hb₀

/-- Search name for almost-sure convergence of the fixed-grid stochastic algorithm. -/
alias mobiusPricing_grid_almost_sure_convergence := ae_gridIterVM_tendsto

end AlmostSure

end MobiusPricingGames
