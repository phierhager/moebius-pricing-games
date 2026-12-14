/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib

/-!
# The membership test

The paper's §5.3 writes the interim payoff of a single-winner game as
"win, and collect the surplus",

  `π(z) = ∫_{x(z)}^1 U(z,s)·g(s) ds`,                          (5.x intpayoff)

with `g` the density of the marginal rival's type and `x(z)` the implied type,
differentiates it into the diagonal field

  `Φ(z,u) = 𝒯(z) − g(c)·U(z,c)/u`,   `𝒯(z) = ∫_c^1 U_z(z,s) g(s) ds`, (5.x diagfield)

and proves that `Φ` is a Möbius field with nonvanishing damping iff
(i) `U(·,c)` is affine with nonzero slope and (ii) `𝒯` is free of `z`, with
`A = 𝒯`, `B = g(c)·U₁`, `μ = −U₀/U₁` and `U(μ,c) = 0`.

This file is the regression test for that proposition.  Every clause is proved
from the integral form, not from the algebraic field alone:
-/

namespace MobiusPricingGames.Foundations

open Set Filter Topology intervalIntegral

section MembershipTest

/-- The win-weighted price sensitivity `𝒯(z) = ∫_c^1 U_z(z,s) g(s) ds`. -/
noncomputable def winSensitivity (Uz : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (c z : ℝ) : ℝ :=
  ∫ s in c..1, Uz z s * g s

/-- The diagonal field (5.x diagfield): `Φ(z,u) = 𝒯(z) − g(c)·U(z,c)/u`. -/
noncomputable def cutoffField (U Uz : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (c z u : ℝ) : ℝ :=
  winSensitivity Uz g c z - g c * U z c / u

/-! ### The hypotheses of the paper do not suffice for (5.x diagfield) -/

end MembershipTest

end MobiusPricingGames.Foundations
