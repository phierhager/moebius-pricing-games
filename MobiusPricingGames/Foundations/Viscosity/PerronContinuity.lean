/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.Viscosity.Existence

/-!
# Continuity of the Perron supremum
-/

namespace MobiusPricingGames.Foundations

open Set Filter Topology

/-- The lower semicontinuous envelope relative to the pricing strip. -/
noncomputable abbrev lscEnv (T : ℝ) (u : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  OptimizationDynamics.PDE.Viscosity.lscEnv (parabolicBox T) u

/-- Lower semicontinuous envelope relative to the pricing strip. -/
abbrev IsLscEnvelope (T : ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  OptimizationDynamics.PDE.Viscosity.IsLscEnvelope (parabolicBox T) u v

theorem isLscEnvelope_lscEnv (T : ℝ) (u : ℝ → ℝ → ℝ) (A _B : ℝ)
    (hlb : ∀ q ∈ parabolicBox T, A ≤ u q.1 q.2)
    (_hub : ∀ q ∈ parabolicBox T, u q.1 q.2 ≤ _B) :
    IsLscEnvelope T u (lscEnv T u) :=
  OptimizationDynamics.PDE.Viscosity.isLscEnvelope_lscEnv (parabolicBox T) u A hlb

end MobiusPricingGames.Foundations
