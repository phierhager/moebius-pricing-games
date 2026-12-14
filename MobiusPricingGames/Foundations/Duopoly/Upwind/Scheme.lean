/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.Transport.Field

/-!
# An implementable learning rule: the upwind scheme on a finite type grid

Paper, §Scope, open problem (a) ("implementable learning").  This file studies a fully
discrete, explicit learning rule for the full quasilinear pricing equation
`β_t = A(c) − B(c)(β − c)/β_c` on a finite grid of cost types, with no restriction to
the invariant affine family.

**The scheme.**  Types sit on the grid `c_i = i/N`, `i = 0, …, N` (`gridCost`).  A rule is
a vector `(β_i)` (here a function `ℕ → ℝ`; only `i ≤ N` matters).  The slope is the
upwind (forward) difference `u_i = N(β_{i+1} − β_i)` (`upwindSlope`), matching the
direction of the characteristics, which run from high to low cost.  The discrete field is
`G_i = A(c_i) − B(c_i)(β_i − c_i)/u_i` for `i < N` (`upwindField`, the continuous field
`generalPayoffField` evaluated at the grid data), and one learning step is
`β_i ← β_i + h·G_i` for `i < N` with the top type anchored, `β_N ← 1` (`upwindStep`).
Type `i` uses only its own price and that of type `i + 1`.

**Results.**
-/

namespace MobiusPricingGames.Foundations

open Set Filter

/-! ### The grid, the scheme and its consistency error -/

/-- The grid cost `c_i = i/N`. -/
noncomputable def gridCost (N i : ℕ) : ℝ := (i : ℝ) / N

/-- The upwind (forward) discrete slope `u_i = N (β_{i+1} − β_i)`. -/
noncomputable def upwindSlope (N : ℕ) (β : ℕ → ℝ) (i : ℕ) : ℝ := N * (β (i + 1) - β i)

/-- The discrete payoff field `G_i = A(c_i) − B(c_i)(β_i − c_i)/u_i`: the continuous field
`generalPayoffField` (anchor `μ = c`) at the grid data. -/
noncomputable def upwindField (A B : ℝ → ℝ) (N : ℕ) (β : ℕ → ℝ) (i : ℕ) : ℝ :=
  generalPayoffField (A (gridCost N i)) (B (gridCost N i)) (gridCost N i) (β i)
    (upwindSlope N β i)

/-- One explicit Euler learning step of size `h`: `β_i ← β_i + h G_i` for `i < N`, and the
top type is anchored at its equilibrium price, `β_N ← 1`. -/
noncomputable def upwindStep (A B : ℝ → ℝ) (N : ℕ) (h : ℝ) (β : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i < N then β i + h * upwindField A B N β i else 1

theorem gridCost_self {N : ℕ} (hN : 0 < N) : gridCost N N = 1 := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [gridCost, this]

theorem gridCost_succ_sub {N : ℕ} (hN : 0 < N) (i : ℕ) :
    gridCost N (i + 1) - gridCost N i = 1 / N := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [gridCost, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-! ### The discrete centred identity and the error recursion -/

/-! ### The one-step sup-norm estimate -/

/-! ### Conditional last-iterate convergence -/

/-! ### Consistency of the forward difference -/

/-! ### The `O(1/N)` neighbourhood and its eventual attainment -/

end MobiusPricingGames.Foundations
