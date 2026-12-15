/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import MobiusPricingGames.FinitePopulation.Continuum
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Local consistency of the finite payoff comparison -/

namespace MobiusPricingGames.FinitePopulation

open Filter Set
open scoped Topology

private theorem tendsto_mesh_slope {size index : ℕ → ℕ} (hsize : ∀ n, 0 < size n)
    (hsizeLim : Tendsto size atTop atTop) {q : ℝ}
    (hindex : Tendsto (fun n ↦ rankQuantile (size n) (index n)) atTop (𝓝 q))
    {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hcont : ContinuousAt f' q) :
    Tendsto (fun n ↦ (size n : ℝ) *
      (f (rankQuantile (size n) (index n + 1)) - f (rankQuantile (size n) (index n)))) atTop
      (𝓝 (f' q)) := by
  let a n := rankQuantile (size n) (index n)
  let b n := rankQuantile (size n) (index n + 1)
  have hb (n : ℕ) : b n = a n + 1 / (size n : ℝ) := rankQuantile_succ _ _
  have hab (n : ℕ) : a n < b n := by
    rw [hb]
    exact lt_add_of_pos_right _ (one_div_pos.mpr (by exact_mod_cast hsize n))
  have hstep : Tendsto (fun n ↦ (1 : ℝ) / size n) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hsizeLim
  have hblim : Tendsto b atTop (𝓝 q) := by
    simpa only [add_zero] using (hindex.add hstep).congr (fun n ↦ (hb n).symm)
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hf x).continuousAt
  have hmvt (n : ℕ) := exists_hasDerivAt_eq_slope f f' (hab n) hfc.continuousOn (fun x _ ↦ hf x)
  choose c hc hvalue using hmvt
  have hclim : Tendsto c atTop (𝓝 q) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hindex hblim
      (fun n ↦ (hc n).1.le) (fun n ↦ (hc n).2.le)
  refine (hcont.tendsto.comp hclim).congr (fun n ↦ ?_)
  change f' (c n) = (size n : ℝ) * (f (b n) - f (a n))
  rw [hvalue n, show b n - a n = 1 / (size n : ℝ) by rw [hb]; ring,
    div_div_eq_mul_div, div_one, mul_comm]

/-- The rescaled finite comparison tends to the derivative of the interim payoff times
the population profile's type slope. -/
theorem rescaled_payoff_comparison_tendsto {size index : ℕ → ℕ}
    (hsize : ∀ n, 0 < size n) (hsizeLim : Tendsto size atTop atTop) {q : ℝ}
    (hindex : Tendsto (fun n ↦ rankQuantile (size n) (index n)) atTop (𝓝 q))
    (r : ℕ) {μ b : ℝ → ℝ} (hμ : ContinuousAt μ q) (hb : ContDiff ℝ 1 b)
    (hslope : 0 < deriv b q) :
    let a n := rankQuantile (size n) (index n)
    let next n := rankQuantile (size n) (index n + 1)
    Tendsto (fun n ↦ (size n : ℝ) *
      (quantileSurvival r (next n) * (b (next n) - μ (a n)) -
        quantileSurvival r (a n) * (b (a n) - μ (a n)))) atTop
      (𝓝 (deriv b q * (quantileSurvival r q -
        quantileDensity r q * (b q - μ q) / deriv b q))) := by
  dsimp only
  let a n := rankQuantile (size n) (index n)
  let next n := rankQuantile (size n) (index n + 1)
  let A := quantileSurvival r
  let B := quantileDensity r
  have hA := tendsto_mesh_slope hsize hsizeLim hindex (quantileSurvival_hasDerivAt r)
    (continuous_quantileDensity r).neg.continuousAt
  have hAb := tendsto_mesh_slope hsize hsizeLim hindex
    (f := fun x ↦ A x * b x) (f' := fun x ↦ -B x * b x + A x * deriv b x)
    (fun x ↦ (quantileSurvival_hasDerivAt r x).fun_mul
      ((hb.differentiable (by norm_num) x).hasDerivAt))
    (((continuous_quantileDensity r).neg.mul hb.continuous).add
      ((continuous_quantileSurvival r).mul hb.continuous_deriv_one)).continuousAt
  have hlim := hAb.sub ((hμ.tendsto.comp hindex).mul hA)
  convert hlim using 1
  · funext n
    change (size n : ℝ) * (A (next n) * (b (next n) - μ (a n)) -
      A (a n) * (b (a n) - μ (a n))) =
      (size n : ℝ) * (A (next n) * b (next n) - A (a n) * b (a n)) -
        μ (a n) * ((size n : ℝ) * (A (next n) - A (a n)))
    ring
  · congr 1
    change deriv b q * (A q - B q * (b q - μ q) / deriv b q) =
      -B q * b q + A q * deriv b q - μ q * -B q
    field_simp [hslope.ne']
    ring

end MobiusPricingGames.FinitePopulation
