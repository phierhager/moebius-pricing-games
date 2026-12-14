/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Model.Obstructions.Blowup
import MobiusPricingGames.Convergence.Singular.Solution
import MobiusPricingGames.Convergence.MainTheorem

/-!
# Loss of actual C¹ regularity in the uniform duopoly

The datum is the same smooth feasible `paperBlowupDatum` as in `Blowup.lean`.
The argument uses three affine-in-cost upper barriers, rather than derivatives
of the PDE. In particular, the final viscosity-solution result does not assume
that the solution has positive slope: C¹ regularity itself is impossible.

## Statements

* `paper_blowup_c1_example` strengthens the old classical nonexistence theorem
  from `ContDiff ℝ 3` to `ContDiff ℝ 1`, with horizon `1/200`.
* `paper_blowup_c1_singularity` proves that every continuous singular viscosity
  solution from this datum, above cost and with the prescribed top boundary,
  has an interior point `(t,c)`, `0 < t < 1/200`, `0 < c < 1`, where it is not
  locally C¹. `paper_blowup_not_c1On` states this using mathlib's `ContDiffOn`.
* `paper_blowup_continuous_c1_singularity` supplies such a global continuous
  solution using the existing existence theorem. The datum is certified smooth
  by `paperBlowupDatum_contDiff` and feasible by `paperBlowupDatum_feasible`.

## Proof

The central affine solution is `M(t,c) = (1+c)/2 + a exp(-2t)`, with
`a = (sqrt 40001 - 1)/1600`. It supports the initial datum with equality at
`c = 1/2`. Two explicit affine supersolutions `left` and `right` also dominate
the datum. Singular comparison bounds the continuous solution by all three.
At time `1/200`, the convex combination `(36 left + 37 right)/73` lies more
than `3/20000` below `M`, uniformly in cost. The side boundaries likewise lie
strictly below the middle support.

If the solution were locally C¹ throughout the open strip, maximize
`beta - M + t/100` on a compact box starting at a sufficiently small positive
time. Initial continuity gives a value greater than `-1/40000`, so this maximum
cannot lie on either spatial boundary or at the final time. Spatial stationarity
forces `beta_c = 1/2`; the supersolution inequality then gives
`beta_t - M_t >= -2 (beta - M) >= 0`. The positive time tilt contradicts the
one-sided time derivative sign at the maximum.

The cutoff lemma `c1At_singularSuper_pointwise` recovers the required inequality
from local C¹ regularity alone. Thus the singular point is genuinely inside the
box, independent of values assigned outside the PDE domain. The proof uses
neither differentiated PDEs, characteristic attachment, nor curvature blowup.

The regularity conclusion here concerns joint time/cost C¹. The stronger spatial
nondifferentiability result is proved in `SpatialBlowup.lean`.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology
open scoped ContDiff

namespace C1Blowup
export OptimizationDynamics.Game.MobiusPricing.C1Blowup
  (amplitude middle left right sqrt_bounds amplitude_bounds middle_time middle_cost left_time
   left_cost right_time right_cost datum_upper datum_contact middle_lower barriers_above_cost
   left_super right_super middle_super terminal_gap upper_barriers contact_obstruction)
end C1Blowup

export OptimizationDynamics.Game.MobiusPricing
  (c1At_singularSuper_pointwise c1_singularSuper_pointwise paper_blowup_not_c1
   paper_blowup_c1_singularity paper_blowup_not_c1On paper_blowup_no_c1_extension)

alias paper_blowup_c1_example := OptimizationDynamics.Game.MobiusPricing.no_classical_solution_uniform_duopoly

/-- The uniform-duopoly instance used in the C¹ breakdown counterexample. -/
def c1BlowupGame : PricingGame where
  A := fun c ↦ 1-c
  B := fun _ ↦ 1
  μ := id
  hAc := by fun_prop
  hBc := continuousOn_const
  hμc := continuousOn_id
  hApos := fun _ hc ↦ sub_pos.mpr hc.2
  hBpos := fun _ _ ↦ zero_lt_one
  hμ := monotone_id.monotoneOn _

theorem paperBlowupDatum_feasible : c1BlowupGame.Feasible paperBlowupDatum := by
  refine ⟨paperBlowupDatum_contDiff.continuous.continuousOn, ?_, paperBlowupDatum_mem⟩
  apply Monotone.monotoneOn
  exact monotone_of_deriv_nonneg (paperBlowupDatum_contDiff.differentiable (by simp))
    (fun c ↦ by linarith [(paperBlowupDatum_deriv_bounds c).1])

/-- **A continuous evolution with genuine loss of C¹ extendibility.** The same
smooth feasible datum has a global continuous solution, but its restriction to
`[0,1/200] × [0,1]` admits no C¹ extension. Thus the result is not merely
nonexistence in an overrestricted classical solution class. -/
theorem paper_blowup_continuous_not_c1 :
    ∃ β : ℝ → ℝ → ℝ, c1BlowupGame.IsSolution paperBlowupDatum β ∧
      (∀ T : ℝ, 0 ≤ T → ContinuousOn (Function.uncurry β) (parabolicBox T)) ∧
      ¬ ∃ F : ℝ × ℝ → ℝ, ContDiff ℝ 1 F ∧
        EqOn F (Function.uncurry β) (parabolicBox (1/200)) := by
  obtain ⟨β, hβ⟩ := c1BlowupGame.exists_solution (by norm_num [c1BlowupGame])
    paperBlowupDatum_feasible
  refine ⟨β, hβ, fun _ hT ↦ hβ.continuousOn hT, ?_⟩
  have hi := hβ.isIntrinsicSolution.2 (1/200) (by norm_num)
  exact paper_blowup_no_c1_extension hi.2.2.2 hβ.1 hi.2.1

/-- A global continuous solution from a smooth feasible datum whose local C¹
regularity fails at some `(t,c)` with `0 < t < 1/200` and `0 < c < 1`. -/
theorem paper_blowup_continuous_c1_singularity :
    ∃ β : ℝ → ℝ → ℝ, c1BlowupGame.IsSolution paperBlowupDatum β ∧
      (∀ T : ℝ, 0 ≤ T → ContinuousOn (Function.uncurry β) (parabolicBox T)) ∧
      ∃ t ∈ Ioo (0 : ℝ) (1/200), ∃ c ∈ Ioo (0 : ℝ) 1,
        ¬ ContDiffAt ℝ 1 (Function.uncurry β) (t,c) := by
  obtain ⟨β, hβ, hcont, _⟩ := paper_blowup_continuous_not_c1
  refine ⟨β, hβ, hcont, ?_⟩
  have hi := hβ.isIntrinsicSolution.2 (1/200) (by norm_num)
  exact paper_blowup_c1_singularity hi.1 hi.2.2.2 hβ.1 hi.2.1 hi.2.2.1

end MobiusPricingGames
