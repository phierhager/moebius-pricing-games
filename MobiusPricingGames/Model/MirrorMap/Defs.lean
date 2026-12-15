/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.MobiusPricing.MetricFlow
import MobiusPricingGames.Convergence.Singular.Defs
import MobiusPricingGames.Grid.Consistency

/-!
# Mirror maps (separable geometries): definitions

Paper: Assumption 2, Definition 3.1, Algorithm 1, (9), (10).
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set

/-! ### Shared metric geometry and viscosity solution predicates -/

abbrev feasibleRegion := OptimizationDynamics.Game.MobiusPricing.feasibleRegion
abbrev SeparableMetric := OptimizationDynamics.Game.MobiusPricing.SeparableMetric

theorem SeparableMetric.damp_le {μ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {φmin φmax L : ℝ}
    (hφ : SeparableMetric μ φ φmin φmax L) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {z' z : ℝ}
    (h1 : μ c ≤ z') (h2 : z' ≤ z) (h3 : z ≤ μ 1) :
    φ c z' * (z' - μ c) ≤ φ c z * (z - μ c) :=
  OptimizationDynamics.Game.MobiusPricing.SeparableMetric.damp_le hφ hc h1 h2 h3

alias damp_of_rate := OptimizationDynamics.Game.MobiusPricing.damp_of_rate
alias separableMetric_one := OptimizationDynamics.Game.MobiusPricing.separableMetric_one

abbrev IsMetricSub := OptimizationDynamics.Game.MobiusPricing.IsMetricSub
abbrev IsMetricSuper := OptimizationDynamics.Game.MobiusPricing.IsMetricSuper
abbrev IsMetricSolution := OptimizationDynamics.Game.MobiusPricing.IsMetricSolution
abbrev PricingGame.IsMetricSolution (G : PricingGame) :=
  OptimizationDynamics.Game.MobiusPricing.PricingGame.IsMetricSolution G

abbrev PricingGame.MetricComparison (G : PricingGame) :=
  OptimizationDynamics.Game.MobiusPricing.PricingGame.MetricComparison G

/-! ### The Euclidean geometry -/

theorem isMetricSub_one_iff {A B μ : ℝ → ℝ} {T : ℝ} {v : ℝ → ℝ → ℝ} :
    IsMetricSub (fun _ _ ↦ 1) A B μ T v ↔ IsSingularSub A B μ T v := by
  simp only [IsMetricSub, IsSingularSub, OptimizationDynamics.Game.MobiusPricing.IsMetricSub,
    OptimizationDynamics.TransportDamping.IsSingularSub, one_mul]

theorem isMetricSuper_one_iff {A B μ : ℝ → ℝ} {T : ℝ} {v : ℝ → ℝ → ℝ} :
    IsMetricSuper (fun _ _ ↦ 1) A B μ T v ↔ IsSingularSuper A B μ T v := by
  simp only [IsMetricSuper, IsSingularSuper, OptimizationDynamics.Game.MobiusPricing.IsMetricSuper,
    OptimizationDynamics.TransportDamping.IsSingularSuper, one_mul]

/-- In the Euclidean geometry the metric solution is the intrinsic solution (which lies below
the cap automatically, see `PricingGame.IsMetricSolution` for general geometries). -/
theorem PricingGame.isMetricSolution_one_iff (G : PricingGame) {b : ℝ → ℝ}
    {β : ℝ → ℝ → ℝ} :
    G.IsMetricSolution (fun _ _ ↦ 1) b β ↔
      G.IsIntrinsicSolution b β ∧
        ∀ t ≥ (0 : ℝ), ∀ c ∈ Icc (0 : ℝ) 1, β t c ≤ G.μ 1 := by
  constructor
  · rintro ⟨h0, hT⟩
    refine ⟨⟨h0, fun T hT0 ↦ ?_⟩, fun t ht c hc ↦ ((hT t ht).2.2.1 t ⟨ht, le_rfl⟩ c hc).2⟩
    obtain ⟨hc, htop, hmem, hsub, hsup⟩ := hT T hT0
    exact ⟨hc, htop, fun t ht c hc ↦ (hmem t ht c hc).1, isMetricSub_one_iff.1 hsub,
      isMetricSuper_one_iff.1 hsup⟩
  · rintro ⟨⟨h0, hT⟩, hle⟩
    refine ⟨h0, fun T hT0 ↦ ?_⟩
    obtain ⟨hc, htop, hmem, hsub, hsup⟩ := hT T hT0
    exact ⟨hc, htop, fun t ht c hc ↦ ⟨hmem t ht c hc, hle t ht.1 c hc⟩,
      isMetricSub_one_iff.2 hsub, isMetricSuper_one_iff.2 hsup⟩

/-! ### Algorithm 1 in a separable geometry -/

/-- One step of Algorithm 1 in the geometry `φ` (`φ k z` is the weight of grid type `k` at
price `z`). -/
noncomputable def gridStepM (N : ℕ) (A Δ μ : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (ℓ h : ℝ) (ζ : ℕ → ℝ)
    (b : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k < N then clip (μ k) (μ N) (b k + h * φ k (b k) * (gridField A Δ μ ℓ b k + ζ k))
  else μ N

/-- The iterates of `gridStepM` with the noise sequence `ξ`. -/
noncomputable def gridIterM (N : ℕ) (A Δ μ : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (ℓ h : ℝ)
    (ξ : ℕ → ℕ → ℝ) (b₀ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => b₀
  | m + 1 => gridStepM N A Δ μ φ ℓ h (ξ m) (gridIterM N A Δ μ φ ℓ h ξ b₀ m)

section GridBasic

variable {N : ℕ} {A Δ μ : ℕ → ℝ} {φ : ℕ → ℝ → ℝ} {ℓ h : ℝ}

theorem gridStepM_of_lt {ζ b : ℕ → ℝ} {k : ℕ} (hk : k < N) :
    gridStepM N A Δ μ φ ℓ h ζ b k
      = clip (μ k) (μ N) (b k + h * φ k (b k) * (gridField A Δ μ ℓ b k + ζ k)) := by
  rw [gridStepM, ite_eq_left hk]

theorem gridStepM_of_ge {ζ b : ℕ → ℝ} {k : ℕ} (hk : N ≤ k) :
    gridStepM N A Δ μ φ ℓ h ζ b k = μ N := by
  rw [gridStepM, ite_eq_right (not_lt.2 hk)]

@[simp] theorem gridIterM_zero (ξ : ℕ → ℕ → ℝ) (b₀ : ℕ → ℝ) :
    gridIterM N A Δ μ φ ℓ h ξ b₀ 0 = b₀ := rfl

theorem gridIterM_succ (ξ : ℕ → ℕ → ℝ) (b₀ : ℕ → ℝ) (m : ℕ) :
    gridIterM N A Δ μ φ ℓ h ξ b₀ (m + 1)
      = gridStepM N A Δ μ φ ℓ h (ξ m) (gridIterM N A Δ μ φ ℓ h ξ b₀ m) := rfl

end GridBasic

/-- The metric weight sampled on the grid `c`. -/
def gridφ (φ : ℝ → ℝ → ℝ) (c : ℕ → ℝ) (k : ℕ) (z : ℝ) : ℝ := φ (c k) z

/-- **Assumption 2 on a grid**: the sampled weights `φ k` of the types `k < N` are bounded by
`0 < φmin ≤ φ k ≤ φmax` and `L`-Lipschitz on the feasible prices `[μ k, μ N]`. -/
structure GridMetric (N : ℕ) (μ : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (φmin φmax L : ℝ) : Prop where
  min_pos : 0 < φmin
  lower : ∀ k < N, ∀ z, μ k ≤ z → z ≤ μ N → φmin ≤ φ k z
  upper : ∀ k < N, ∀ z, μ k ≤ z → z ≤ μ N → φ k z ≤ φmax
  lip_nonneg : 0 ≤ L
  lip : ∀ k < N, ∀ z' z, μ k ≤ z' → z' ≤ z → z ≤ μ N → |φ k z - φ k z'| ≤ L * (z - z')

/-- **The CFL condition of Algorithm 1 in a separable geometry**: with the damping constant
`Φ̄ = φmax + L R`, `h (L (Ā + η) + Φ̄/ℓ) ≤ 1` and `h (L (Ā + η) + Φ̄ R/(ℓ² Δ k)) ≤ 1` for `k < N`,
written without divisions.  Here `Ā` bounds the direct effects and `η` the noise.  For `φ ≡ 1`
(`φmax = 1`, `L = 0`) it is the Euclidean condition `h ≤ ℓ`, `h R ≤ ℓ² Δ k`. -/
def MetricCFL (N : ℕ) (Δ : ℕ → ℝ) (ℓ h R φmax L Abar η : ℝ) : Prop :=
  h * (L * (Abar + η) * ℓ + (φmax + L * R)) ≤ ℓ ∧
    ∀ k < N, h * (L * (Abar + η) * (ℓ ^ 2 * Δ k) + (φmax + L * R) * R) ≤ ℓ ^ 2 * Δ k

/-- In the Euclidean geometry the metric CFL condition is the CFL condition of Algorithm 1. -/
theorem metricCFL_one_iff {N : ℕ} {Δ : ℕ → ℝ} {ℓ h R Abar η : ℝ} :
    MetricCFL N Δ ℓ h R 1 0 Abar η ↔ h ≤ ℓ ∧ ∀ k < N, h * R ≤ ℓ ^ 2 * Δ k := by
  unfold MetricCFL
  simp

/-- A separable geometry, sampled on a grid `0 = c 0 < ⋯ < c N = 1`, is a grid metric. -/
theorem SeparableMetric.gridMetric {G : PricingGame} {φ : ℝ → ℝ → ℝ} {φmin φmax L : ℝ}
    (hφ : SeparableMetric G.μ φ φmin φmax L) {N : ℕ} {c : ℕ → ℝ} (hc0 : c 0 = 0)
    (hcN : c N = 1) (hc : ∀ k < N, c k < c (k + 1)) :
    GridMetric N (G.gridμ c) (gridφ φ c) φmin φmax L where
  min_pos := hφ.min_pos
  lower := fun k hk z h1 h2 ↦ hφ.lower (c k) (grid_mem_Icc hc0 hcN hc hk.le) z h1
    (by rwa [G.gridμ_top hcN] at h2)
  upper := fun k hk z h1 h2 ↦ hφ.upper (c k) (grid_mem_Icc hc0 hcN hc hk.le) z h1
    (by rwa [G.gridμ_top hcN] at h2)
  lip_nonneg := hφ.lip_nonneg
  lip := fun k hk z' z h1 h2 h3 ↦ hφ.lip (c k) (grid_mem_Icc hc0 hcN hc hk.le) z' z h1 h2
    (by rwa [G.gridμ_top hcN] at h3)

end MobiusPricingGames
