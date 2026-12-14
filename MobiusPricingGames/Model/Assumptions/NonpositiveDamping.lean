/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.Transport.Field

/-!
# Nonpositive damping excludes bounded flows

Paper: Remark 2.4.

The statements concern the unprojected learning law at positive slopes.
The first obstruction uses differentiability at an initial boundary contact;
the second excludes globally bounded feasible positive-slope trajectories.
Neither claims necessity for arbitrary projected or singular continuations.
-/

namespace MobiusPricingGames.Foundations

open Set

/-- Positive direct gain and nonpositive damping force exit from any finite
feasible price ceiling. This is a dynamical obstruction, independent of any
constant normalized-slope certificate.
-/
theorem mobius_no_bounded_flow_of_nonpositive_damping {w p : ℝ → ℝ}
    {A B μ ceiling : ℝ} (hA : 0 < A) (hB : B ≤ 0)
    (hp : ∀ t : ℝ, 0 ≤ t → 0 < p t)
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt w
      (generalPayoffField A B μ (w t) (p t)) t)
    (hfeasible : ∀ t : ℝ, 0 ≤ t → μ ≤ w t ∧ w t ≤ ceiling) : False := by
  have hfield : ∀ t : ℝ, 0 ≤ t → A ≤ generalPayoffField A B μ (w t) (p t) := by
    intro t ht
    have hnum : B * (w t - μ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hB (sub_nonneg.mpr (hfeasible t ht).1)
    have hdiv := div_nonpos_of_nonpos_of_nonneg hnum (hp t ht).le
    dsimp [generalPayoffField, OptimizationDynamics.TransportDamping.drift]
    linarith
  let T := (ceiling - w 0 + 1) / A
  have hT : 0 < T := div_pos (by linarith [(hfeasible 0 le_rfl).2]) hA
  have hwc : ContinuousOn w (Icc 0 T) :=
    fun t ht ↦ (hd t ht.1).continuousAt.continuousWithinAt
  have hmono : MonotoneOn (fun t ↦ w t - A * t) (Icc 0 T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t ↦ generalPayoffField A B μ (w t) (p t) - A)
      (convex_Icc 0 T) (hwc.sub (continuous_const.mul continuous_id).continuousOn)
    · intro t ht
      rw [interior_Icc] at ht
      simpa using! ((hd t ht.1.le).sub ((hasDerivAt_id t).const_mul A)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact sub_nonneg.mpr (hfield t ht.1.le)
  have h := hmono ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT.le
  change w 0 - A * 0 ≤ w T - A * T at h
  have hAT : A * T = ceiling - w 0 + 1 := by
    dsimp [T]
    field_simp
  rw [hAT] at h
  linarith [(hfeasible T hT.le).2]

end MobiusPricingGames.Foundations
