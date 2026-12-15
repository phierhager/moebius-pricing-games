/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Viscosity.Strip
import Mathlib

/-!
# Maximum principle, uniqueness, and invariance for the duopoly transport dynamics
-/

namespace MobiusPricingGames.Foundations

open Set

section EndpointDerivativeSigns

export OptimizationDynamics.PDE.Viscosity
  (deriv_nonpos_of_isMaxOn_Icc_left deriv_nonneg_of_isMaxOn_Icc_right)

/-- **Within-derivative version of `deriv_nonneg_of_isMaxOn_Icc_right`.**  Only the
one-sided derivative at the endpoint is needed — which is all a solution on a
closed cost interval can have there. -/
theorem deriv_nonneg_of_isMaxOn_Icc_right_within {f : ℝ → ℝ} {f' a b : ℝ} (hab : a < b)
    (hmax : IsMaxOn f (Icc a b) b) (hf : HasDerivWithinAt f f' (Icc a b) b) : 0 ≤ f' := by
  have hcone : a - b ∈ posTangentConeAt (Icc a b) b :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc a b).segment_subset (right_mem_Icc.2 hab.le) (left_mem_Icc.2 hab.le))
  have h := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos hf.hasFDerivWithinAt hcone
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h
  nlinarith

/-- **Within-derivative version of `deriv_nonpos_of_isMaxOn_Icc_left`.** -/
theorem deriv_nonpos_of_isMaxOn_Icc_left_within {f : ℝ → ℝ} {f' a b : ℝ} (hab : a < b)
    (hmax : IsMaxOn f (Icc a b) a) (hf : HasDerivWithinAt f f' (Icc a b) a) : f' ≤ 0 := by
  have hcone : b - a ∈ posTangentConeAt (Icc a b) a :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc a b).segment_subset (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le))
  have h := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos hf.hasFDerivWithinAt hcone
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h
  nlinarith

end EndpointDerivativeSigns

end MobiusPricingGames.Foundations
