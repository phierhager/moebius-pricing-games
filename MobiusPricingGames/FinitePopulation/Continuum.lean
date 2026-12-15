/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import MobiusPricingGames.FinitePopulation.Convergence
import OptimizationDynamics.Game.MobiusPricing.Allocation.Basic
import OptimizationDynamics.Game.MobiusPricing.Equilibrium
import OptimizationDynamics.Dynamics.MobiusPricing.Stationary
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # The finite stationary profiles and their continuum limit

The minimum of the uniform draws has survival function (1 - q)^r. Its density
provides the common integral in the coupling of the grid and continuum averages.
-/

namespace MobiusPricingGames.FinitePopulation

open Filter MeasureTheory Set intervalIntegral OptimizationDynamics.Game.MobiusPricing
open scoped BigOperators Topology

/-- Survival function of the minimum of the rival quantiles on the unit interval. -/
noncomputable def quantileSurvival (r : ℕ) (q : ℝ) : ℝ := (1 - q) ^ r

/-- Density of the minimum of the rival quantiles on the unit interval. -/
noncomputable def quantileDensity (r : ℕ) (q : ℝ) : ℝ := (r : ℝ) * (1 - q) ^ (r - 1)

theorem quantileSurvival_hasDerivAt (r : ℕ) (q : ℝ) :
    HasDerivAt (quantileSurvival r) (-quantileDensity r q) q := by
  have h : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) q := by
    simpa only [zero_sub] using (hasDerivAt_const q (1 : ℝ)).fun_sub (hasDerivAt_id' q)
  unfold quantileSurvival quantileDensity
  simpa only [mul_neg_one] using h.fun_pow r

theorem continuous_quantileSurvival (r : ℕ) : Continuous (quantileSurvival r) := by
  unfold quantileSurvival
  fun_prop

theorem continuous_quantileDensity (r : ℕ) : Continuous (quantileDensity r) := by
  unfold quantileDensity
  fun_prop

theorem quantileSurvival_pos (r : ℕ) {q : ℝ} (hq : q < 1) : 0 < quantileSurvival r q :=
  pow_pos (sub_pos.mpr hq) _

theorem quantileDensity_nonneg (r : ℕ) {q : ℝ} (hq : q ≤ 1) : 0 ≤ quantileDensity r q :=
  mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hq) _)

/-- The density gives the survival difference on any interval. -/
theorem integral_quantileDensity (r : ℕ) (a b : ℝ) :
    (∫ u in a..b, quantileDensity r u) = quantileSurvival r a - quantileSurvival r b := by
  calc
    _ = -quantileSurvival r b - (-quantileSurvival r a) :=
      integral_eq_sub_of_hasDerivAt (f := fun x ↦ -quantileSurvival r x)
        (f' := quantileDensity r) (fun x _ ↦ by
          simpa only [neg_neg] using (quantileSurvival_hasDerivAt r x).fun_neg)
          ((continuous_quantileDensity r).intervalIntegrable a b)
    _ = _ := by ring

/-- The allocation probability and its derivative for quantile-coordinate matching. -/
theorem quantileAllocation {r : ℕ} (hr : 0 < r) {μ : ℝ → ℝ}
    (hμ : ContinuousOn μ (Icc 0 1)) (hmono : StrictMonoOn μ (Icc 0 1)) :
    AllocationData (quantileSurvival r) (quantileDensity r) μ where
  continuousOn_Q := (continuous_quantileSurvival r).continuousOn
  hasDerivAt_Q q _ := quantileSurvival_hasDerivAt r q
  continuousOn_q := (continuous_quantileDensity r).continuousOn
  q_nonneg _ hq := quantileDensity_nonneg r hq.2
  Q_one := by simp [quantileSurvival, hr.ne']
  Q_pos _ hq := quantileSurvival_pos r hq.2
  continuousOn_m := hμ
  strictMonoOn_m := hmono

/-- The continuum stationary quote in quantile coordinates. -/
noncomputable def continuumRest (r : ℕ) (μ : ℝ → ℝ) : ℝ → ℝ :=
  allocRest (quantileSurvival r) (quantileDensity r) μ

/-- The continuum pricing game with survival and damping induced by quantile matching. -/
noncomputable def quantilePricingGame {r : ℕ} (hr : 0 < r) {μ : ℝ → ℝ}
    (hμ : ContinuousOn μ (Icc 0 1)) (hmono : MonotoneOn μ (Icc 0 1)) : PricingGame where
  A := quantileSurvival r
  B := quantileDensity r
  μ := μ
  hAc := (continuous_quantileSurvival r).continuousOn
  hBc := (continuous_quantileDensity r).continuousOn
  hμc := hμ
  hApos _ h := quantileSurvival_pos r h.2
  hBpos _ h := mul_pos (by exact_mod_cast hr) (pow_pos (sub_pos.mpr h.2) _)
  hμ := hmono

/-- The conditional average is the canonical stationary point of the continuum game. -/
theorem continuumRest_eq_pricingRest {r : ℕ} (hr : 0 < r) {μ : ℝ → ℝ}
    (hμ : ContinuousOn μ (Icc 0 1)) (hm : StrictMonoOn μ (Icc 0 1)) :
    EqOn (continuumRest r μ) (quantilePricingGame hr hμ hm.monotoneOn).rest (Icc 0 1) := by
  let G := quantilePricingGame hr hμ hm.monotoneOn
  have hD := quantileAllocation hr hμ hm
  refine eqOn_of_rest_identity (A := G.A) (B := G.B) (μ := μ)
    (fun c hc ↦ G.hApos c (Ioo_subset_Ico_self hc))
    (fun c hc ↦ (G.hBpos c (Ioo_subset_Ico_self hc)).le)
    hD.allocRest_continuousOn G.rest_continuous.continuousOn
    (fun c hc ↦ hD.allocRest_hasDerivAt hc)
    (fun c hc ↦ G.rest_hasDerivAt (Ioo_subset_Ico_self hc))
    (fun c hc ↦ hD.allocRest_identity hc)
    (fun c hc ↦ G.rest_identity hc) ?_
  rw [G.rest_one, continuumRest, allocRest_one]
  rfl

/-- Given the lower quantile q, the next minimum is the same affine transformation of a
standard minimum used for every other lower quantile. -/
def conditionalQuantile (q u : ℝ) : ℝ := q + (1 - q) * u

private theorem conditionalQuantile_mem {q u : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) : conditionalQuantile q u ∈ Icc (0 : ℝ) 1 := by
  unfold conditionalQuantile
  constructor
  · exact add_nonneg hq.1 (mul_nonneg (sub_nonneg.mpr hq.2) hu.1)
  · nlinarith [mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr hq.2)]

/-- The stationary quote is the expected anchor at the conditional minimum. -/
theorem continuumRest_average {r : ℕ} (hr : 0 < r) (μ : ℝ → ℝ) {q : ℝ} (hq : q < 1) :
    continuumRest r μ q =
      ∫ u in (0 : ℝ)..1, quantileDensity r u * μ (conditionalQuantile q u) := by
  rw [continuumRest, allocRest_of_lt hq]
  have hchange := intervalIntegral.smul_integral_comp_add_mul
    (f := fun x ↦ quantileDensity r x * μ x) (a := (0 : ℝ)) (b := 1) (1 - q) q
  simp only [smul_eq_mul, mul_zero, add_zero, mul_one, show q + (1 - q) = 1 by ring] at hchange
  rw [← hchange]
  have hscale : (fun u ↦ quantileDensity r (conditionalQuantile q u) *
      μ (conditionalQuantile q u)) = fun u ↦ (1 - q) ^ (r - 1) *
        (quantileDensity r u * μ (conditionalQuantile q u)) := by
    funext u
    unfold quantileDensity
    rw [show 1 - conditionalQuantile q u = (1 - q) * (1 - u) by
      unfold conditionalQuantile
      ring, mul_pow]
    ring
  change ((1 - q) * (∫ u in (0 : ℝ)..1, quantileDensity r (conditionalQuantile q u) *
    μ (conditionalQuantile q u))) / quantileSurvival r q = _
  rw [hscale, intervalIntegral.integral_const_mul, ← mul_assoc, ← pow_succ',
    Nat.sub_add_cancel hr, quantileSurvival,
    mul_div_cancel_left₀ _ (pow_pos (sub_pos.mpr hq) r).ne']

/-- The evenly spaced rank grid. -/
noncomputable def rankQuantile (N j : ℕ) : ℝ := (j : ℝ) / N

private theorem rankQuantile_mem {N j : ℕ} (hN : 0 < N) (hj : j ≤ N) :
    rankQuantile N j ∈ Icc (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  exact ⟨by unfold rankQuantile; positivity, (div_le_one hn).2 (by exact_mod_cast hj)⟩

private theorem rankQuantile_lt_one {N j : ℕ} (hj : j < N) : rankQuantile N j < 1 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  exact (div_lt_one hn).2 (by exact_mod_cast hj)

private theorem rankQuantile_mono (N : ℕ) : Monotone (rankQuantile N) := fun _ _ h ↦
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem rankQuantile_succ (N j : ℕ) :
    rankQuantile N (j + 1) = rankQuantile N j + 1 / (N : ℝ) := by
  unfold rankQuantile
  push_cast
  ring

/-- Endpoints of the intervals in the conditional minimum with lower rank i. -/
noncomputable def conditionalNode (N i j : ℕ) : ℝ :=
  (rankQuantile N j - rankQuantile N i) / (1 - rankQuantile N i)

private theorem conditionalNode_self (N i : ℕ) : conditionalNode N i i = 0 := by
  simp [conditionalNode]

private theorem conditionalNode_last {N i : ℕ} (hi : i < N) : conditionalNode N i N = 1 := by
  have hN : 0 < N := by omega
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hone : rankQuantile N N = 1 := div_self hn
  rw [conditionalNode, hone, div_self (sub_pos.mpr (rankQuantile_lt_one hi)).ne']

private theorem conditionalNode_mono {N i : ℕ} (hi : i < N) :
    Monotone (conditionalNode N i) := fun _ _ h ↦
  div_le_div_of_nonneg_right (sub_le_sub_right (rankQuantile_mono N h) _)
    (sub_nonneg.mpr (rankQuantile_lt_one hi).le)

private theorem conditionalNode_mem {N i j : ℕ} (hi : i < N) (hij : i ≤ j) (hj : j ≤ N) :
    conditionalNode N i j ∈ Icc (0 : ℝ) 1 := by
  exact ⟨(conditionalNode_self N i).symm.le.trans (conditionalNode_mono hi hij),
    (conditionalNode_mono hi hj).trans (conditionalNode_last hi).le⟩

private theorem conditionalQuantile_node {N i : ℕ} (hi : i < N) (j : ℕ) :
    conditionalQuantile (rankQuantile N i) (conditionalNode N i j) = rankQuantile N j := by
  unfold conditionalQuantile conditionalNode
  rw [mul_div_cancel₀ _ (sub_pos.mpr (rankQuantile_lt_one hi)).ne']
  ring

private theorem quantileSurvival_node {N i : ℕ} (hi : i < N) (r j : ℕ) :
    quantileSurvival r (conditionalNode N i j) =
      quantileSurvival r (rankQuantile N j) / quantileSurvival r (rankQuantile N i) := by
  unfold quantileSurvival conditionalNode
  rw [← div_pow]
  congr 1
  field_simp [(sub_pos.mpr (rankQuantile_lt_one hi)).ne']
  ring

private theorem conditionalQuantile_mono {q : ℝ} (hq : q ≤ 1) :
    Monotone (conditionalQuantile q) := fun _ _ h ↦
  add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hq))

/-- On each cell in the coupled minimum, rounding and shifting the lower quantile
each contribute at most one mesh width. -/
theorem conditionalQuantile_dist_le {N i j : ℕ} (hi : i < N) {q u : ℝ}
    (hq : q ∈ Icc (rankQuantile N i) (rankQuantile N (i + 1)))
    (hu : u ∈ Icc (conditionalNode N i j) (conditionalNode N i (j + 1)))
    (hu01 : u ∈ Icc (0 : ℝ) 1) :
    |rankQuantile N j - conditionalQuantile q u| ≤ 2 / (N : ℝ) := by
  let qi := rankQuantile N i
  have hm := conditionalQuantile_mono (rankQuantile_lt_one hi).le
  have hj₀ := hm hu.1
  have hj₁ := hm hu.2
  rw [conditionalQuantile_node hi] at hj₀ hj₁
  have hround : |rankQuantile N j - conditionalQuantile qi u| ≤ 1 / (N : ℝ) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hj₀), neg_sub]
    linarith [rankQuantile_succ N j]
  have hstep : q - qi ≤ 1 / (N : ℝ) := by
    dsimp [qi]
    linarith [hq.2, rankQuantile_succ N i]
  have hshift : |conditionalQuantile qi u - conditionalQuantile q u| ≤ 1 / (N : ℝ) := by
    rw [show conditionalQuantile qi u - conditionalQuantile q u = -((q - qi) * (1 - u)) by
      unfold conditionalQuantile
      ring, abs_neg, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hq.1) (sub_nonneg.mpr hu01.2))]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hq.1) (sub_le_self _ hu01.1)).trans hstep
  exact (abs_sub_le (rankQuantile N j) (conditionalQuantile qi u) (conditionalQuantile q u)).trans
    ((add_le_add hround hshift).trans_eq (by ring))

private theorem rest_eq_cell_integrals {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    {anchor : Fin N → ℝ} (ha : Monotone anchor) (i : Fin N) :
    let m := sampledMarket hN hr anchor ha
    rest m i = ∑ j ∈ Finset.Ico i.val N,
      ∫ u in conditionalNode N i j..conditionalNode N i (j + 1),
        quantileDensity r u * m.anchorAt j := by
  dsimp only
  let m := sampledMarket hN hr anchor ha
  rw [rest_eq_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_mul_const, integral_quantileDensity,
    quantileSurvival_node i.isLt, quantileSurvival_node i.isLt]
  change ((quantileSurvival r (rankQuantile N j) - quantileSurvival r (rankQuantile N (j + 1))) *
    m.anchorAt j) / quantileSurvival r (rankQuantile N i) = _
  ring

/-- The uniform stationary error on one mesh cell. The modulus bound is needed only for
type pairs within two mesh widths. -/
theorem stationary_cell_error_le {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    {anchor : Fin N → ℝ} (ha : Monotone anchor) {μ : ℝ → ℝ}
    (hμ : ContinuousOn μ (Icc 0 1)) {ε δ : ℝ}
    (hε : ∀ j : Fin N, |anchor j - μ (rankQuantile N j)| ≤ ε)
    (hδ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |x - y| ≤ 2 / (N : ℝ) → |μ x - μ y| ≤ δ)
    (i : Fin N) {q : ℝ} (hq : q ∈ Icc (rankQuantile N i) (rankQuantile N (i.val + 1)))
    (hq₁ : q < 1) :
    |rest (sampledMarket hN hr anchor ha) i - continuumRest r μ q| ≤ ε + δ := by
  let m := sampledMarket hN hr anchor ha
  let v := conditionalNode N i.val
  let f (u : ℝ) := quantileDensity r u * μ (conditionalQuantile q u)
  have hq01 : q ∈ Icc (0 : ℝ) 1 := ⟨(rankQuantile_mem hN i.isLt.le).1.trans hq.1, hq₁.le⟩
  have hc : Continuous (conditionalQuantile q) := by unfold conditionalQuantile; fun_prop
  have hfcont : ContinuousOn f (Icc 0 1) :=
    (continuous_quantileDensity r).continuousOn.mul
      (hμ.comp hc.continuousOn (fun _ hu ↦ conditionalQuantile_mem hq01 hu))
  have hva (j : ℕ) (hj : j ∈ Finset.Ico i.val N) :
      v j ∈ Icc (0 : ℝ) 1 ∧ v (j + 1) ∈ Icc (0 : ℝ) 1 := by
    have hj' := Finset.mem_Ico.mp hj
    exact ⟨conditionalNode_mem i.isLt hj'.1 hj'.2.le,
      conditionalNode_mem i.isLt (hj'.1.trans (Nat.le_succ j)) hj'.2⟩
  have hfint : ∀ j ∈ Finset.Ico i.val N, IntervalIntegrable f volume (v j) (v (j + 1)) :=
    fun j hj ↦ intervalIntegrable_of_continuousOn_Icc01 hfcont (hva j hj).1 (hva j hj).2
  have hsumf := sum_integral_adjacent_intervals_Ico (f := f) (μ := volume) (a := v) i.isLt.le
    (fun j hj ↦ hfint j (by simpa only [Set.mem_Ico, Finset.mem_Ico] using hj))
  rw [show v i.val = 0 from conditionalNode_self N i.val, show v N = 1 from conditionalNode_last i.isLt] at hsumf
  have hdint : ∀ j ∈ Finset.Ico i.val N,
      IntervalIntegrable (quantileDensity r) volume (v j) (v (j + 1)) :=
    fun _ _ ↦ (continuous_quantileDensity r).intervalIntegrable _ _
  have hsumd := sum_integral_adjacent_intervals_Ico (f := quantileDensity r)
    (μ := volume) (a := v) i.isLt.le
      (fun j hj ↦ hdint j (by simpa only [Set.mem_Ico, Finset.mem_Ico] using hj))
  rw [show v i.val = 0 from conditionalNode_self N i.val, show v N = 1 from conditionalNode_last i.isLt,
    integral_quantileDensity] at hsumd
  have hone : (∑ j ∈ Finset.Ico i.val N, ∫ u in v j..v (j + 1), quantileDensity r u) = 1 := by
    simpa [quantileSurvival, hr.ne'] using hsumd
  rw [rest_eq_cell_integrals hN hr ha i, continuumRest_average hr μ hq₁]
  change |(∑ j ∈ Finset.Ico i.val N, ∫ u in v j..v (j + 1), quantileDensity r u * m.anchorAt j)
    - ∫ u in (0 : ℝ)..1, f u| ≤ ε + δ
  rw [← hsumf, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.Ico i.val N, |(∫ u in v j..v (j + 1), quantileDensity r u * m.anchorAt j) -
        ∫ u in v j..v (j + 1), f u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.Ico i.val N,
        (ε + δ) * ∫ u in v j..v (j + 1), quantileDensity r u := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_Ico.mp hj
      let g (u : ℝ) := quantileDensity r u * m.anchorAt j
      have hgcont : Continuous g := (continuous_quantileDensity r).mul continuous_const
      have hab : v j ≤ v (j + 1) := conditionalNode_mono i.isLt j.le_succ
      have hdom : Icc (v j) (v (j + 1)) ⊆ Icc (0 : ℝ) 1 :=
        Icc_subset_Icc (hva j hj).1.1 (hva j hj).2.2
      have hdiff : ContinuousOn (fun u ↦ |g u - f u|) (Icc (v j) (v (j + 1))) :=
        (hgcont.continuousOn.sub (hfcont.mono hdom)).abs
      change |(∫ u in v j..v (j + 1), g u) - ∫ u in v j..v (j + 1), f u| ≤ _
      rw [← intervalIntegral.integral_sub (hgcont.intervalIntegrable _ _) (hfint j hj)]
      calc
        _ ≤ ∫ u in v j..v (j + 1), |g u - f u| := abs_integral_le_integral_abs hab
        _ ≤ ∫ u in v j..v (j + 1), (ε + δ) * quantileDensity r u := by
          apply integral_mono_on hab
            ((hdiff.mono (by rw [uIcc_of_le hab])).intervalIntegrable)
            ((continuous_const.mul (continuous_quantileDensity r)).intervalIntegrable _ _)
          intro u hu
          have hu01 := hdom hu
          have hclose := hδ (rankQuantile N j) (rankQuantile_mem hN hj'.2.le)
            (conditionalQuantile q u) (conditionalQuantile_mem hq01 hu01)
            (conditionalQuantile_dist_le i.isLt hq hu hu01)
          have hanchor : |m.anchorAt j - μ (rankQuantile N j)| ≤ ε := by
            simpa [m, Market.anchorAt, hj'.2, sampledMarket] using hε ⟨j, hj'.2⟩
          have hdiff' : |m.anchorAt j - μ (conditionalQuantile q u)| ≤ ε + δ :=
            (abs_sub_le _ (μ (rankQuantile N j)) _).trans (add_le_add hanchor hclose)
          change |quantileDensity r u * m.anchorAt j -
            quantileDensity r u * μ (conditionalQuantile q u)| ≤ _
          rw [← mul_sub, abs_mul, abs_of_nonneg (quantileDensity_nonneg r hu01.2)]
          change quantileDensity r u * _ ≤ (ε + δ) * quantileDensity r u
          rw [mul_comm (ε + δ)]
          exact mul_le_mul_of_nonneg_left hdiff' (quantileDensity_nonneg r hu01.2)
        _ = _ := intervalIntegral.integral_const_mul _ _
    _ = _ := by rw [← Finset.mul_sum, hone, mul_one]

/-- The quotes are constant on the left-closed, right-open mesh cells. The terminal
value is the continuum anchor at type one. -/
noncomputable def stepProfile {N : ℕ} (p : Fin N → ℝ) (terminal q : ℝ) : ℝ :=
  if h : ⌊(N : ℝ) * q⌋₊ < N then p ⟨⌊(N : ℝ) * q⌋₊, h⟩ else terminal

@[simp] theorem stepProfile_one {N : ℕ} (p : Fin N → ℝ) (terminal : ℝ) :
    stepProfile p terminal 1 = terminal := by
  simp [stepProfile]

private theorem meshIndex_lt {N : ℕ} (hN : 0 < N) {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q < 1) :
    ⌊(N : ℝ) * q⌋₊ < N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  apply (Nat.floor_lt (mul_nonneg hn.le h₀)).mpr
  simpa only [mul_one] using mul_lt_mul_of_pos_left h₁ hn

private theorem meshIndex_mem {N : ℕ} (hN : 0 < N) {q : ℝ} (h₀ : 0 ≤ q) :
    q ∈ Icc (rankQuantile N ⌊(N : ℝ) * q⌋₊) (rankQuantile N (⌊(N : ℝ) * q⌋₊ + 1)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · rw [rankQuantile, div_le_iff₀ hn, mul_comm q]
    exact Nat.floor_le (mul_nonneg hn.le h₀)
  · rw [rankQuantile, le_div_iff₀ hn, mul_comm q, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one ((N : ℝ) * q)).le

/-- Uniform comparison between the stationary steps and the continuum rest point. -/
theorem stationaryStepProfile_error_le {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    {anchor : Fin N → ℝ} (ha : Monotone anchor) {μ : ℝ → ℝ}
    (hμ : ContinuousOn μ (Icc 0 1)) {ε δ : ℝ}
    (hε : ∀ j : Fin N, |anchor j - μ (rankQuantile N j)| ≤ ε)
    (hδ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |x - y| ≤ 2 / (N : ℝ) → |μ x - μ y| ≤ δ)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    |stepProfile (rest (sampledMarket hN hr anchor ha)) (μ 1) q - continuumRest r μ q| ≤ ε + δ := by
  rcases hq.2.eq_or_lt with rfl | hq₁
  · have hε₀ := (abs_nonneg _).trans (hε ⟨0, hN⟩)
    have hδ₀ := (abs_nonneg _).trans (hδ 0 (by norm_num) 0 (by norm_num) (by simpa using (by positivity : 0 ≤ (2 : ℝ) / N)))
    simpa [continuumRest, allocRest_one] using add_nonneg hε₀ hδ₀
  · have hi := meshIndex_lt hN hq.1 hq₁
    rw [stepProfile, dite_eq_left hi]
    exact stationary_cell_error_le hN hr ha hμ hε hδ ⟨_, hi⟩ (meshIndex_mem hN hq.1) hq₁

private theorem abs_stepProfile_sub_le {N : ℕ} (p p' : Fin N → ℝ) (terminal q D : ℝ)
    (hD : 0 ≤ D) (hp : ∀ i, |p i - p' i| ≤ D) :
    |stepProfile p terminal q - stepProfile p' terminal q| ≤ D := by
  unfold stepProfile
  split
  · exact hp _
  · simpa only [sub_self, abs_zero] using hD

/-- Every finite-round step profile obeys the continuum approximation bound from the
manuscript, including the geometric transient and the two mesh-width modulus. -/
theorem stepProfile_error_le {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    {anchor : Fin N → ℝ} (ha : Monotone anchor) {μ : ℝ → ℝ}
    (hμ : ContinuousOn μ (Icc 0 1)) {ε δ h : ℝ}
    (hε : ∀ j : Fin N, |anchor j - μ (rankQuantile N j)| ≤ ε)
    (hδ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |x - y| ≤ 2 / (N : ℝ) → |μ x - μ y| ≤ δ)
    (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) (p : Fin N → ℝ) (k : ℕ)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    let m := sampledMarket hN hr anchor ha
    |stepProfile (quotes m h p k) (μ 1) q - continuumRest r μ q| ≤
      (1 - h * ((1 : ℝ) / N) ^ r) ^ k * quoteError m p + ε + δ := by
  dsimp only
  let m := sampledMarket hN hr anchor ha
  have hb : quoteError m (quotes m h p k) ≤ (1 - h * ((1 : ℝ) / N) ^ r) ^ k * quoteError m p :=
    quoteError_le hN hr ha hh₀ hh₁ p k
  have hx := abs_stepProfile_sub_le (quotes m h p k) (rest m) (μ 1) q (quoteError m (quotes m h p k))
    (norm_nonneg _) (abs_quote_sub_rest_le m (quotes m h p k))
  have hy : |stepProfile (rest m) (μ 1) q - continuumRest r μ q| ≤ ε + δ :=
    stationaryStepProfile_error_le hN hr ha hμ hε hδ hq
  have htri := abs_sub_le (stepProfile (quotes m h p k) (μ 1) q)
    (stepProfile (rest m) (μ 1) q) (continuumRest r μ q)
  change |stepProfile (quotes m h p k) (μ 1) q - continuumRest r μ q| ≤
    (1 - h * ((1 : ℝ) / N) ^ r) ^ k * quoteError m p + ε + δ
  exact htri.trans ((add_le_add (hx.trans hb) hy).trans_eq (by ring))

/-- With vanishing anchor error and growing population, the stationary step profiles
converge uniformly to the continuum stationary profile. -/
theorem stationaryStepProfile_tendstoUniformlyOn {r : ℕ} (hr : 0 < r)
    {size : ℕ → ℕ} (hsize : ∀ n, 0 < size n) (hsizeLim : Tendsto size atTop atTop)
    {anchor : ∀ n, Fin (size n) → ℝ} (ha : ∀ n, Monotone (anchor n))
    {μ : ℝ → ℝ} (hμ : ContinuousOn μ (Icc 0 1)) {ε : ℕ → ℝ}
    (hε : ∀ n (j : Fin (size n)), |anchor n j - μ (rankQuantile (size n) j)| ≤ ε n)
    (hεLim : Tendsto ε atTop (𝓝 0)) :
    TendstoUniformlyOn (fun n ↦
      stepProfile (rest (sampledMarket (hsize n) hr (anchor n) (ha n))) (μ 1))
      (continuumRest r μ) atTop (Icc (0 : ℝ) 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hμ
  obtain ⟨δ, hδ, huc'⟩ := Metric.uniformContinuousOn_iff.mp huc (η / 3) (by positivity)
  have hmesh : Tendsto (fun n ↦ (2 : ℝ) / size n) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp hsizeLim
  filter_upwards [(tendsto_order.mp hεLim).2 (η / 3) (by positivity),
    (tendsto_order.mp hmesh).2 δ hδ] with n he hn
  intro q hq
  have hmod (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1)
      (hxy : |x - y| ≤ 2 / (size n : ℝ)) : |μ x - μ y| ≤ η / 3 := by
    have := huc' x hx y hy (by rw [Real.dist_eq]; exact hxy.trans_lt hn)
    rw [Real.dist_eq] at this
    exact this.le
  have hb := stationaryStepProfile_error_le (hsize n) hr (ha n) hμ (hε n) hmod hq
  rw [dist_comm, Real.dist_eq]
  linarith

end MobiusPricingGames.FinitePopulation
