/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Convergence.Lyapunov

/-!
# The uniform error is a strict Lyapunov functional

Paper: Theorem 1(ii).

A Lyapunov function `V` for a fixed point `x̄` satisfies `V(x̄) = 0`, `V > 0` elsewhere, and
`V̇ < 0` away from `x̄` (Wiggins, *Introduction to Applied Nonlinear Dynamical Systems and Chaos*,
Theorem 2.0.1(iii)).  The uniform error `V(t) = ‖β(t,·) − β*‖_∞` need not be differentiable in
time, so its derivative along a solution is the upper right Dini derivative.

* `IsMetricSolution.supError_pos_iff`: `V(t) > 0` exactly when `β(t,·) ≠ β*` on `[0,1]`.
* `dissipationRate_mono`: the rate `Ψ` is nondecreasing on `(0, R]`.
* `IsMetricSolution.supError_dini_strict`: wherever `V(t) > 0`, for every `ε > 0` and all small
  `s > 0`, `V(t + s) ≤ V(t) − s (φmin Ψ(V(t)/2) V(t)/2 − ε)`.  Hence the upper right Dini
  derivative of `V` is at most `−φmin Ψ(V/2) V/2`, which is negative because `Ψ > 0` on `(0, R]`.
  The comparison function is `e(s) = V/2 + (V/2) e^{−φmin Ψ(V/2) s}`.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology

namespace PricingGame

export OptimizationDynamics.Game.MobiusPricing.PricingGame (dissipationRate_mono)

namespace IsMetricSolution
export OptimizationDynamics.Game.MobiusPricing.PricingGame.IsMetricSolution (supError_pos_iff supError_dini_fraction)
alias supError_dini_strict := OptimizationDynamics.Game.MobiusPricing.PricingGame.IsMetricSolution.strict_lyapunov
end IsMetricSolution

end PricingGame

end MobiusPricingGames
