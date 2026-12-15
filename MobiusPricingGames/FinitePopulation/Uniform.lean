/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import MobiusPricingGames.FinitePopulation.Continuum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The uniform one-draw example -/

namespace MobiusPricingGames.FinitePopulation

open Set intervalIntegral

theorem strictMono_rankQuantile {N : ℕ} (hN : 0 < N) : StrictMono (rankQuantile N) := by
  intro i j hij
  exact div_lt_div_of_pos_right (by exact_mod_cast hij) (by exact_mod_cast hN)

variable {N : ℕ}

/-- The stationary finite profile for uniform anchors and one draw. -/
theorem uniform_one_draw_rest (hN : 0 < N) (i : Fin N) :
    rest (sampledMarket hN (r := 1) Nat.one_pos
        (fun j : Fin N ↦ rankQuantile N j)
        (fun j k h ↦ (strictMono_rankQuantile hN).monotone (show j.val ≤ k.val from h))) i =
      ((i.val : ℝ) + N - 1) / (2 * N) := by
  let a : Fin N → ℝ := fun i ↦ rankQuantile N i
  have ha : StrictMono a := fun _ _ h ↦ strictMono_rankQuantile hN (show _ < _ from h)
  let m := sampledMarket hN (r := 1) Nat.one_pos a ha.monotone
  let p : Fin N → ℝ := fun j ↦ ((j.val : ℝ) + N - 1) / (2 * N)
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hfix : revise m 1 p = p := by
    funext j
    rw [revise_eq]
    by_cases hj : j.val + 1 < N
    · simp [m, a, p, sampledMarket, sampleWeight, rankQuantile, nextQuote, hj, gap]
      field_simp
      ring
    · have he : j.val + 1 = N := by have := j.isLt; omega
      have he' : (j.val : ℝ) = N - 1 := by
        have hcast : (j.val : ℝ) + 1 = N := by exact_mod_cast he
        linarith
      simp [m, a, p, sampledMarket, sampleWeight, rankQuantile, nextQuote, gap, he, he', hn]
      field_simp
      ring
  exact congrFun ((fixed_iff_rest m hN zero_lt_one le_rfl p).mp hfix).symm i

/-- The matching continuum stationary profile for one draw and the identity anchor. -/
theorem uniform_one_draw_continuum_rest {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    continuumRest 1 id q = (1 + q) / 2 := by
  rcases hq.2.eq_or_lt with rfl | hq'
  · norm_num [continuumRest, OptimizationDynamics.Game.MobiusPricing.allocRest_one]
  · rw [continuumRest_average (r := 1) Nat.one_pos id hq']
    simp only [quantileDensity, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, id_eq, conditionalQuantile]
    rw [intervalIntegral.integral_add (f := fun _ : ℝ ↦ q) (g := fun u ↦ (1 - q) * u)
      (continuous_const.intervalIntegrable _ _)
      ((continuous_const.mul continuous_id).intervalIntegrable _ _)]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    norm_num
    ring

/-- The first participant can gain arbitrarily close to 1/(2N) in the stationary uniform
example, by bidding just below the second participant. -/
theorem uniform_one_draw_deviation_sharp (hN : 2 ≤ N) (T : TieRule N 1)
    {ε : ℝ} (hε : 0 < ε) :
    let a : Fin N → ℝ := fun i ↦ rankQuantile N i
    let m := sampledMarket (show 0 < N by omega) (r := 1) Nat.one_pos a
      (fun j k h ↦ (strictMono_rankQuantile (show 0 < N by omega)).monotone
        (show j.val ≤ k.val from h))
    let i : Fin N := ⟨0, by omega⟩
    ∃ z ∈ Icc (0 : ℝ) 1,
      1 / (2 * N : ℝ) - ε < T.payoff a (rest m) i z - T.payoff a (rest m) i (rest m i) ∧
        T.payoff a (rest m) i z - T.payoff a (rest m) i (rest m i) < 1 / (2 * N : ℝ) := by
  dsimp only
  let a : Fin N → ℝ := fun i ↦ rankQuantile N i
  have hN₀ : 0 < N := by omega
  have hn : (0 : ℝ) < N := by exact_mod_cast hN₀
  let m := sampledMarket hN₀ (r := 1) Nat.one_pos a
    (fun j k h ↦ (strictMono_rankQuantile hN₀).monotone (show j.val ≤ k.val from h))
  let p := rest m
  let i : Fin N := ⟨0, by omega⟩
  let j : Fin N := ⟨1, by omega⟩
  have hp (k : Fin N) : p k = ((k.val : ℝ) + N - 1) / (2 * N) :=
    uniform_one_draw_rest hN₀ k
  have hmono : StrictMono p := by
    intro k l hkl
    rw [hp, hp]
    exact div_lt_div_of_pos_right (by
      have h : (k.val : ℝ) < l.val := by exact_mod_cast hkl
      linarith) (by positivity)
  have hgap : p j - p i = 1 / (2 * N : ℝ) := by
    rw [hp, hp]
    simp only [i, j, Nat.cast_one, Nat.cast_zero]
    ring
  have hpi : 0 ≤ p i := by
    rw [hp]
    exact div_nonneg (by simp only [i, Nat.cast_zero, zero_add]; linarith [show (2 : ℝ) ≤ N by exact_mod_cast hN])
      (by positivity)
  have hpj : p j ≤ 1 := by
    rw [hp]
    simp only [j, Nat.cast_one]
    apply (div_le_one (by positivity)).mpr
    linarith
  let δ := min (ε / 2) (1 / (4 * (N : ℝ)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hδstep : δ < 1 / (2 * N : ℝ) := by
    refine (min_le_right _ _).trans_lt ?_
    have ht : 0 < 1 / (4 * (N : ℝ)) := by positivity
    linarith [show 1 / (2 * (N : ℝ)) = 2 * (1 / (4 * (N : ℝ))) by ring]
  let z := p j - δ
  have hz : z ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
  have hwin : T.allocationProb p i z = 1 := by
    have hu := T.allocationProb_eq_avoidance hN₀ (s := ∅) (p := p) (i := i) (z := z)
      (by simp) (by
        intro k _
        by_cases hk : k = i
        · exact Or.inl hk
        · have hjk : j ≤ k := by
            change 1 ≤ k.val
            by_contra! h
            exact hk (Fin.ext (by dsimp [i]; omega))
          exact Or.inr ((sub_lt_self _ hδ).trans_le (hmono.monotone hjk)))
    simpa [sampleWeight] using hu
  have hcurrent : T.allocationProb p i (p i) = 1 := by
    simpa [sampleWeight, i] using T.allocationProb_current hN₀ hmono i
  refine ⟨z, hz, ?_⟩
  change _ < T.payoff a p i z - T.payoff a p i (p i) ∧
    T.payoff a p i z - T.payoff a p i (p i) < _
  rw [TieRule.payoff, TieRule.payoff, hwin, hcurrent]
  unfold surplus z
  constructor <;> linarith

end MobiusPricingGames.FinitePopulation
