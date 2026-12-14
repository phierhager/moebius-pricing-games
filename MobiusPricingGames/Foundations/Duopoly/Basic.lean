/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib

/-!
# The equilibrium identity

This file formalizes the algebraic transport--damping core of the Bayesian
Bertrand learning dynamics.  Analytic existence and convergence statements
are split into subsequent files so their hypotheses remain visible.
-/

namespace MobiusPricingGames.Foundations

section TransportDamping

variable {A B beta betaStar y betaC betaStarC yC : ℝ}

/-- The equilibrium first-order identity. -/
def EquilibriumIdentity (A B betaStar betaStarC c : ℝ) : Prop :=
  A * betaStarC = B * (betaStar - c)

end TransportDamping

end MobiusPricingGames.Foundations
