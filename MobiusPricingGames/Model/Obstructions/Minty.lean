/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib

/-!
# Failure of the Minty condition

Paper: Proposition 2.5.
-/

namespace MobiusPricingGames.Foundations

open Set MeasureTheory intervalIntegral

/-! ## The witness (the `k = 0` member of the counterexample family) and its
admissibility -/

/-- The Minty-failure witness: the `k = 0` member of the counterexample
family, `β(c) = 1/2 + c/5` for `c < 1/2` and `β(c) = 1/5 + 4c/5`
for `c ≥ 1/2`.  The two branches agree at the kink: both equal `3/5`. -/
noncomputable def mintyWitness (c : ℝ) : ℝ :=
  if c < 1/2 then 1/2 + c/5 else 1/5 + 4*c/5

/-- The slope field of `mintyWitness`: `1/5` on the first branch, `4/5` on
the second.  Both values lie strictly inside `(0,1)`. -/
noncomputable def mintyWitnessSlope (c : ℝ) : ℝ :=
  if c < 1/2 then (1:ℝ)/5 else 4/5

/-- The witness is (globally) continuous: the branch values match at the
kink `c = 1/2`, where both equal `3/5`. -/
theorem mintyWitness_continuous : Continuous mintyWitness := by
  have h : Continuous fun c : ℝ => if c ≤ 1/2 then 1/2 + c/5 else 1/5 + 4*c/5 :=
    Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
      (by intro x hx; rw [hx]; norm_num)
  apply h.congr
  intro c
  unfold mintyWitness
  rcases lt_trichotomy c (1/2) with hc | hc | hc
  · rw [ite_eq_left hc.le, ite_eq_left hc]
  · subst hc; norm_num
  · rw [ite_eq_right (not_le.mpr hc), ite_eq_right (not_lt.mpr hc.le)]

/-! ## Integral toolbox: exact evaluation of piecewise-quadratic integrands

The Minty pairing and the squared field norm are integrals of functions that
agree with quadratics off a single point.  We evaluate each half exactly via
congruence on the open interval (a point is null) plus FTC-2 with an explicit
cubic antiderivative. -/

/-- Derivative of an explicit cubic; the workhorse for FTC-2 below. -/
theorem minty_cubic_hasDerivAt (a3 a2 a1 x : ℝ) :
    HasDerivAt (fun c : ℝ => a3*c^3 + a2*c^2 + a1*c) (3*a3*x^2 + 2*a2*x + a1) x := by
  have h3 : HasDerivAt (fun c : ℝ => c^3) (3*x^2) x := by simpa using hasDerivAt_pow 3 x
  have h2 : HasDerivAt (fun c : ℝ => c^2) (2*x) x := by simpa using hasDerivAt_pow 2 x
  have h1 : HasDerivAt (fun c : ℝ => c) 1 x := hasDerivAt_id x
  have h := ((h3.const_mul a3).add (h2.const_mul a2)).add (h1.const_mul a1)
  have heq : a3*(3*x^2) + a2*(2*x) + a1*1 = 3*a3*x^2 + 2*a2*x + a1 := by ring
  rwa [heq] at h

/-- If `f` agrees with the quadratic `3a₃c² + 2a₂c + a₁` on the *open*
interval `(a,b)` (the endpoints may disagree — exactly what happens at the
kink of a piecewise witness), then `f` is interval-integrable on `[a,b]` and
its integral is the increment of the cubic antiderivative. -/
theorem minty_piece_eval {f : ℝ → ℝ} {a b : ℝ} (a3 a2 a1 v : ℝ) (hab : a ≤ b)
    (hfp : ∀ c ∈ Set.Ioo a b, f c = 3*a3*c^2 + 2*a2*c + a1)
    (hv : (a3*b^3 + a2*b^2 + a1*b) - (a3*a^3 + a2*a^2 + a1*a) = v) :
    IntervalIntegrable f volume a b ∧ ∫ c in a..b, f c = v := by
  have hp : Continuous (fun c : ℝ => 3*a3*c^2 + 2*a2*c + a1) := by fun_prop
  have hEq : Set.EqOn f (fun c : ℝ => 3*a3*c^2 + 2*a2*c + a1) (Set.Ioo a b) :=
    fun c hc => hfp c hc
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    exact (integrableOn_congr_fun hEq measurableSet_Ioo).mpr
      (hp.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
  · rw [intervalIntegral.integral_congr_Ioo_of_le hab hEq,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun c : ℝ => a3*c^3 + a2*c^2 + a1*c)
        (fun x _ => minty_cubic_hasDerivAt a3 a2 a1 x)
        (hp.intervalIntegrable a b)]
    exact hv

/-! ## Failure of the Minty condition -/

/-- **Minty failure, exact value.**  The Minty pairing at the admissible
witness evaluates exactly to `3/320`, matching the closed form
`3(9k+4)/(160(k+2)³)` of the counterexample family at `k = 0`:

piecewise, the integrand equals `-(9/10)(c² - c/2)` on `(0,1/2)`
(integral `3/160`) and `-(9/40)(1-c)²` on `(1/2,1)` (integral `-3/320`). -/
theorem minty_failure :
    ∫ c in (0:ℝ)..1, (mintyWitness c - (1+c)/2) *
      ((1-c) - (mintyWitness c - c) / (mintyWitnessSlope c)) = 3/320 := by
  have h1 := minty_piece_eval
    (f := fun c : ℝ => (mintyWitness c - (1+c)/2) *
      ((1-c) - (mintyWitness c - c) / (mintyWitnessSlope c)))
    (-(3/10)) (9/40) 0 (3/160) (by norm_num : (0:ℝ) ≤ 1/2)
    (fun c hc => by
      simp only [mintyWitness, mintyWitnessSlope, ite_eq_left hc.2]
      ring)
    (by norm_num)
  have h2 := minty_piece_eval
    (f := fun c : ℝ => (mintyWitness c - (1+c)/2) *
      ((1-c) - (mintyWitness c - c) / (mintyWitnessSlope c)))
    (-(3/40)) (9/40) (-(9/40)) (-(3/320)) (by norm_num : (1/2:ℝ) ≤ 1)
    (fun c hc => by
      simp only [mintyWitness, mintyWitnessSlope, ite_eq_right (not_lt.mpr hc.1.le)]
      ring)
    (by norm_num)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1, h1.2, h2.2]
  norm_num

/-! ## The linearization at equilibrium is strictly dissipative

Linearizing the diagonal field `G(β)(c) = (1-c) - (β(c)-c)/β′(c)` at the
equilibrium `β*(c) = (1+c)/2` (slope `1/2`) in the direction `y` gives

`L y = 2(1-c)·y′(c) - 2·y(c)`,

using `∂G/∂β = -1/β′ = -2` and `∂G/∂β′ = (β-c)/β′² = 2(1-c)` at `β*`. -/

/-! ## The witness cannot refute the weak-Minty condition -/

end MobiusPricingGames.Foundations
