/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import OptimizationDynamics.Dynamics.MirrorFlow.ScalarMetric

/-!
# The scalar mirror-flow and Hessian-metric bridge

Paper: Assumption 2.
-/

namespace MobiusPricingGames.Foundations

/-- The mirror derivative equals the driving field precisely when the primal
velocity is the field divided by the Hessian. -/
theorem mirror_iff_metric {hz hzz β : ℝ → ℝ} {t Φ : ℝ}
    (hd : ∀ z, HasDerivAt hz (hzz z) z) (hpos : ∀ z, 0 < hzz z)
    (hβ : ContinuousAt β t) :
    HasDerivAt (fun τ ↦ hz (β τ)) Φ t ↔ HasDerivAt β (Φ / hzz (β t)) t :=
  OptimizationDynamics.mirrorFlow_iff_hessianMetricFlow hd hpos hβ

end MobiusPricingGames.Foundations
