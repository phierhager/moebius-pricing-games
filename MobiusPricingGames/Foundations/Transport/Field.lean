/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib
import OptimizationDynamics.Dynamics.TransportDamping.Basic

/-!
# The transport–damping class of Bayesian pricing games
-/

namespace MobiusPricingGames.Foundations

open Set

section GeneralTransportDamping

variable {A B mu beta betaStar y betaC betaStarC yC : ℝ}

/-- The diagonal payoff field of the transport–damping class, with its
denominator (the cost-slope of the pricing rule) supplied explicitly.  The
anchor `mu` generalizes the cost `c` of the first-price auction
(`payoffField_eq_generalPayoffField`). -/
noncomputable abbrev generalPayoffField (A B mu beta betaC : ℝ) : ℝ :=
  OptimizationDynamics.TransportDamping.drift A B mu beta betaC

end GeneralTransportDamping

end MobiusPricingGames.Foundations
