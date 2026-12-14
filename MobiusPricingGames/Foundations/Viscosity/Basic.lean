/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import OptimizationDynamics.PDE.Viscosity.Comparison
import OptimizationDynamics.PDE.Viscosity.Strip
import Mathlib

/-!
# Viscosity solutions of the pricing Hamilton–Jacobi equation
-/

namespace MobiusPricingGames.Foundations

open Set Filter Topology

/-! ### The definitions -/

section Definitions

open OptimizationDynamics.PDE.Viscosity

/-- The parabolic box `[0,T] × [0,1]` on which the pricing problem is posed. -/
abbrev parabolicBox (T : ℝ) : Set (ℝ × ℝ) := strip T 0 1

theorem isCompact_parabolicBox (T : ℝ) : IsCompact (parabolicBox T) :=
  isCompact_strip T 0 1

/-- Global-contact subsolution on the pricing strip. -/
abbrev IsViscositySubsolution (H : ℝ → ℝ → ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  IsStripSubsolution H T 0 1 u

/-- Global-contact supersolution on the pricing strip. -/
abbrev IsViscositySupersolution (H : ℝ → ℝ → ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  IsStripSupersolution H T 0 1 u

/-- Relative-local subsolution on the pricing strip. -/
abbrev IsViscositySubsolutionLoc (H : ℝ → ℝ → ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  IsLocalSubsolutionOn H (parabolicBox T) (Ioc 0 T) (Ico 0 1) u

/-- Relative-local supersolution on the pricing strip. -/
abbrev IsViscositySupersolutionLoc (H : ℝ → ℝ → ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  IsLocalSupersolutionOn H (parabolicBox T) (Ioc 0 T) (Ico 0 1) u

/-- Global-contact viscosity solution on the pricing strip. -/
abbrev IsViscositySolution (H : ℝ → ℝ → ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  IsStripSolution H T 0 1 u

/-- Relative-local viscosity solution on the pricing strip. -/
abbrev IsViscositySolutionLoc (H : ℝ → ℝ → ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  IsLocalSolutionOn H (parabolicBox T) (Ioc 0 T) (Ico 0 1) u

theorem IsViscositySubsolutionLoc.isViscositySubsolution {H : ℝ → ℝ → ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (h : IsViscositySubsolutionLoc H T u) : IsViscositySubsolution H T u :=
  IsLocalSubsolutionOn.isSubsolutionOn h

theorem IsViscositySupersolutionLoc.isViscositySupersolution {H : ℝ → ℝ → ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (h : IsViscositySupersolutionLoc H T u) : IsViscositySupersolution H T u :=
  IsLocalSupersolutionOn.isSupersolutionOn h

theorem IsViscositySolutionLoc.isViscositySolution {H : ℝ → ℝ → ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (h : IsViscositySolutionLoc H T u) : IsViscositySolution H T u :=
  IsLocalSolutionOn.isSolutionOn h

end Definitions

/-! ### Quadratic tests for comparison -/

export OptimizationDynamics.PDE.Viscosity
  (hasDerivAt_sq_sub hasDerivAt_quadPos hasDerivAt_quadPos2 hasDerivAt_quadNeg hasDerivAt_quadNeg2)

theorem hasDerivAt_sq_const_sub (a s : ℝ) :
    HasDerivAt (fun σ' : ℝ ↦ (a - σ') ^ 2) (-(2 * (a - s))) s := by
  have h0 : HasDerivAt (fun σ' : ℝ ↦ a - σ') (-1) s := by
    simpa using (hasDerivAt_id s).const_sub a
  have h1 : HasDerivAt (fun σ' : ℝ ↦ (a - σ') * (a - σ'))
      (-1 * (a - s) + (a - s) * -1) s := h0.fun_mul h0
  have hval : -1 * (a - s) + (a - s) * -1 = -(2 * (a - s)) := by ring
  rw [hval] at h1
  have hfun : (fun σ' : ℝ ↦ (a - σ') ^ 2) = fun σ' : ℝ ↦ (a - σ') * (a - σ') := by
    funext σ'; ring
  rw [hfun]
  exact h1

end MobiusPricingGames.Foundations
