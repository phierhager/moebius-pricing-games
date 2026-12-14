/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import OptimizationDynamics.PDE.Viscosity.Perron
import MobiusPricingGames.Foundations.Viscosity.Basic

/-!
# Perron's method for the pricing equation
-/

namespace MobiusPricingGames.Foundations

open Set Filter Topology

section Max

/-- The maximum of two viscosity subsolutions is a viscosity subsolution. -/
theorem max_isViscositySubsolution (H : ℝ → ℝ → ℝ → ℝ) (T : ℝ) (u v : ℝ → ℝ → ℝ)
    (hu : IsViscositySubsolution H T u) (hv : IsViscositySubsolution H T v) :
    IsViscositySubsolution H T (fun t c ↦ max (u t c) (v t c)) :=
  OptimizationDynamics.PDE.Viscosity.max_isViscositySubsolution
    H (parabolicBox T) (Ioc 0 T) (Ico 0 1) u v hu hv

end Max

/-! ### The Perron scheme for the pricing equation -/

/-! ### The collapse: envelope subsolution + supersolution ⇒ the solution -/

section Collapse

/-- A function that is both upper and lower semicontinuous is continuous: in an
order topology the two halves of `tendsto_order` are exactly the two
semicontinuity conditions. -/
theorem continuousOn_of_usc_of_lsc {f : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (h1 : UpperSemicontinuousOn f s) (h2 : LowerSemicontinuousOn f s) :
    ContinuousOn f s := by
  intro x hx
  rw [ContinuousWithinAt, tendsto_order]
  exact ⟨fun a' ha' ↦ h2 x hx a' ha', fun a' ha' ↦ h1 x hx a' ha'⟩

/-- The subsolution property only sees the values on the box. -/
theorem IsViscositySubsolution.congr {H : ℝ → ℝ → ℝ → ℝ} {T : ℝ} {u u' : ℝ → ℝ → ℝ}
    (h : IsViscositySubsolution H T u)
    (heq : ∀ q ∈ parabolicBox T, u q.1 q.2 = u' q.1 q.2) :
    IsViscositySubsolution H T u' := by
  intro φ φt φc t c ht hc hφt hφc hφtc hφcc hmax
  have htc : ((t, c) : ℝ × ℝ) ∈ parabolicBox T := ⟨⟨ht.1.le, ht.2⟩, ⟨hc.1, hc.2.le⟩⟩
  rw [← heq _ htc]
  refine h φ φt φc t c ht hc hφt hφc hφtc hφcc ?_
  intro q hq
  show u q.1 q.2 - φ q.1 q.2 ≤ u t c - φ t c
  rw [heq q hq, heq _ htc]
  exact hmax hq

end Collapse

end MobiusPricingGames.Foundations
