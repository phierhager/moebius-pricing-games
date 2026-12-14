/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import OptimizationDynamics.Dynamics.MobiusPricing.Stationary
import MobiusPricingGames.Foundations.Mobius.StationaryOrder
import MobiusPricingGames.Model.Basic

/-!
# Rest points

Paper: Theorem 1, Lemma B.2.

`restOf A' B ν` is the rest point of the pair `(A', ν)` with damping `B`, given by the weighted
average formula (`mobiusAverage`).  We record continuity, the value at the top, the derivative
identity `A' s' = B (s − ν)`, the bounds `ν ≤ s ≤ ν(1)`, monotonicity, order and stability in
the anchor, and (for a regular pair) the agreement with the stationary profile of the cone,
whose slope is at least `ℓ B`.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology MeasureTheory

export OptimizationDynamics.Game.MobiusPricing
  (restOf clamp01_lt_one ext01_pos_of_lt ext01_pos_Ico ext01_monotoneOn
   restOf_continuous restOf_one restOf_hasDerivAt restOf_bounds restOf_monotoneOn restOf_stability)

/-- For a regular pair, the stationary profile of its cone is the rest point. -/
theorem RegularPair.stationary_eq_restOf {B A' ν : ℝ → ℝ} {ℓ : ℝ}
    (hP : RegularPair B A' ν ℓ) (hBc : ContinuousOn B (Icc 0 1))
    (hBpos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < B c) (hApos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < A' c) :
    EqOn (hP.cone hBc hBpos).continuousStationary (restOf A' B ν) (Icc 0 1) := by
  have hs := (hP.cone hBc hBpos).continuousStationary_constructed hApos
  apply MobiusStationaryODE.unique (A := A') (B := B) (μ := ν) hApos
    (fun c hc ↦ (hBpos c hc).le)
  · refine ⟨hs.1.continuousOn, ?_, ?_⟩
    · rw [hs.2.2.1]
      exact ext01_eq ν ⟨zero_le_one, le_rfl⟩
    · intro c hc
      have hd := hs.2.2.2.1 c hc
      have he := hs.2.2.2.2.1 c hc
      have hc' := Ico_subset_Icc_self hc
      have hA := (hApos c hc).ne'
      convert hd using 1
      change A' c * _ = ext01 B c * (_ - ext01 ν c) at he
      rw [ext01_eq B hc', ext01_eq ν hc'] at he
      field_simp
      linarith [he]
  · exact ⟨(restOf_continuous hP.hAc hApos hBc hBpos hP.hνc hP.hν).continuousOn, restOf_one,
      fun c hc ↦ restOf_hasDerivAt hP.hAc hApos hBc hBpos hP.hνc hc⟩

namespace PricingGame

variable (G : PricingGame)

/-- The rest point `β*` of the game. -/
noncomputable abbrev rest : ℝ → ℝ := OptimizationDynamics.Game.MobiusPricing.PricingGame.rest G

theorem rest_continuous : Continuous G.rest :=
  restOf_continuous G.hAc G.hApos G.hBc G.hBpos G.hμc G.hμ

theorem rest_one : G.rest 1 = G.μ 1 := restOf_one

theorem rest_hasDerivAt {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) :
    HasDerivAt G.rest (G.B c / G.A c * (G.rest c - G.μ c)) c :=
  restOf_hasDerivAt G.hAc G.hApos G.hBc G.hBpos G.hμc hc

theorem rest_bounds {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : G.μ c ≤ G.rest c ∧ G.rest c ≤ G.μ 1 :=
  restOf_bounds G.hAc G.hApos G.hBc G.hBpos G.hμc G.hμ hc

theorem rest_monotoneOn : MonotoneOn G.rest (Icc 0 1) :=
  restOf_monotoneOn G.hAc G.hApos G.hBc G.hBpos G.hμc G.hμ

end PricingGame

end MobiusPricingGames
