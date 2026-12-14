/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import OptimizationDynamics.PDE.TransportDamping.Singular
import MobiusPricingGames.Model.Basic

/-!
# Intrinsic (singular) viscosity solutions of the learning dynamics — definitions

Paper: Definition 3.1.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set

export OptimizationDynamics.TransportDamping (singularH)

/-- Singular viscosity subsolution on the normalized type interval. -/
abbrev IsSingularSub (A B μ : ℝ → ℝ) (T : ℝ) (v : ℝ → ℝ → ℝ) :=
  OptimizationDynamics.TransportDamping.IsSingularSub A B μ T 0 1 v

/-- Singular viscosity supersolution on the normalized type interval. -/
abbrev IsSingularSuper (A B μ : ℝ → ℝ) (T : ℝ) (v : ℝ → ℝ → ℝ) :=
  OptimizationDynamics.TransportDamping.IsSingularSuper A B μ T 0 1 v

/-- Singular viscosity solution on the normalized type interval. -/
abbrev IsSingularSolution (A B μ : ℝ → ℝ) (T : ℝ) (v : ℝ → ℝ → ℝ) :=
  OptimizationDynamics.TransportDamping.IsSingularSolution A B μ T 0 1 v

/-- **Intrinsic solution** of `(GF)` from the strategy `b`. -/
def PricingGame.IsIntrinsicSolution (G : PricingGame) (b : ℝ → ℝ) (β : ℝ → ℝ → ℝ) : Prop :=
  (∀ c ∈ Icc (0 : ℝ) 1, β 0 c = b c) ∧
  ∀ T : ℝ, 0 ≤ T →
    ContinuousOn (fun q : ℝ × ℝ ↦ β q.1 q.2) (parabolicBox T) ∧
    (∀ t ∈ Icc (0 : ℝ) T, β t 1 = G.μ 1) ∧
    (∀ t ∈ Icc (0 : ℝ) T, ∀ c ∈ Icc (0 : ℝ) 1, G.μ c ≤ β t c) ∧
    IsSingularSolution G.A G.B G.μ T β

end MobiusPricingGames
