/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import OptimizationDynamics.PDE.Viscosity.Perron
import OptimizationDynamics.PDE.Viscosity.Stability
import MobiusPricingGames.Foundations.Viscosity.Basic

/-!
# Existence of viscosity solutions for the pricing equation
-/

namespace MobiusPricingGames.Foundations

open Set Filter Topology

section MinSupersolution

/-- The minimum of two viscosity supersolutions is a viscosity supersolution. -/
theorem min_isViscositySupersolution (H : ℝ → ℝ → ℝ → ℝ) (T : ℝ) (u v : ℝ → ℝ → ℝ)
    (hu : IsViscositySupersolution H T u) (hv : IsViscositySupersolution H T v) :
    IsViscositySupersolution H T (fun t c ↦ min (u t c) (v t c)) :=
  OptimizationDynamics.PDE.Viscosity.min_isViscositySupersolution
    H (parabolicBox T) (Ioc 0 T) (Ico 0 1) u v hu hv

end MinSupersolution

/-! ### The usc envelope of a supremum -/

section Envelope

/-- Upper semicontinuous envelope relative to the pricing strip. -/
abbrev IsUscEnvelope (T : ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  OptimizationDynamics.PDE.Viscosity.IsUscEnvelope (parabolicBox T) u v

/-- Construction of the upper semicontinuous envelope on the pricing strip. -/
noncomputable abbrev uscEnv (T : ℝ) (u : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  OptimizationDynamics.PDE.Viscosity.uscEnv (parabolicBox T) u

theorem isUscEnvelope_uscEnv (T : ℝ) (u : ℝ → ℝ → ℝ) (_A B : ℝ)
    (_hlb : ∀ q ∈ parabolicBox T, _A ≤ u q.1 q.2)
    (hub : ∀ q ∈ parabolicBox T, u q.1 q.2 ≤ B) :
    IsUscEnvelope T u (uscEnv T u) :=
  OptimizationDynamics.PDE.Viscosity.isUscEnvelope_uscEnv (parabolicBox T) u B hub

end Envelope

end MobiusPricingGames.Foundations
