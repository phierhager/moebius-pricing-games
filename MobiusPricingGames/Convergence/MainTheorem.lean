/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Convergence.Barrier
import MobiusPricingGames.Convergence.Regularization
import MobiusPricingGames.Convergence.RestPoint.Limit

/-!
# Theorem 1: global last-iterate convergence

Paper: Theorem 1.

Every statement below concerns an arbitrary solution `β` (Definition 3.1) of a game satisfying
Assumption 1 (`PricingGame`), from an arbitrary feasible strategy `b`.  The proofs transfer the
estimates of the special approximation by floor solutions through uniqueness.  This limit notion of
solution needs `A 1 = 0` (`PricingGame.IsSolution.A_one`): existence takes it as a hypothesis,
and the other statements obtain it from the given solution.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology MeasureTheory

namespace PricingGame

variable (G : PricingGame)

/-- Regularization from above for a game with `A 1 = 0`. -/
theorem regularization (hA1 : G.A 1 = 0) : ∃ Ak, RegularizesFromAbove G.A Ak :=
  exists_regularization G.hAc G.hApos hA1

/-! ### The rest point -/

/-- `β*` is a rest point. -/
theorem rest_isRestPoint : IsRestPoint G.A G.B G.μ G.rest :=
  restOf_isRestPoint G.hAc G.hApos G.hBc G.hBpos G.hμc G.hμ

/-- **Theorem 1, rest point.**  The rest point is unique. -/
theorem restPoint_unique {s : ℝ → ℝ} (hs : IsRestPoint G.A G.B G.μ s) :
    EqOn s G.rest (Icc 0 1) :=
  IsRestPoint.unique G.hApos (fun c hc ↦ (G.hBpos c hc).le) hs G.rest_isRestPoint

/-! ### (i) Well-posedness -/

/-- **Theorem 1(i), existence** (for this limit notion of solution, which needs `A 1 = 0`). -/
theorem exists_solution (hA1 : G.A 1 = 0) {b : ℝ → ℝ} (hb : G.Feasible b) :
    ∃ β, G.IsSolution b β := by
  obtain ⟨β, Ak, νk, ℓ, r, βk, hS⟩ := G.exists_special (G.regularization hA1) hb
  exact ⟨β, hS.isSolution⟩

variable {G}

/-! ### (ii) Convergence -/

/-- **Theorem 1(ii), envelope criterion.** -/
theorem IsSolution.envelope {b : ℝ → ℝ} (hb : G.Feasible b) {β : ℝ → ℝ → ℝ}
    (hβ : G.IsSolution b β) {e ed : ℝ → ℝ} (hec : ContinuousOn e (Ici 0))
    (hed : ∀ t : ℝ, 0 ≤ t → HasDerivAt e (ed t) t) (hepos : ∀ t : ℝ, 0 ≤ t → 0 < e t)
    (hinit : G.R ≤ e 0)
    (hcrit : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Ico (0 : ℝ) 1,
      e t ≤ G.w c → -(ed t) * G.w c ≤ G.A c * e t) :
    ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Icc (0 : ℝ) 1, |β t c - G.rest c| ≤ e t := by
  obtain ⟨β', Ak, νk, ℓ, r, βk, hS⟩ := G.exists_special (G.regularization hβ.A_one) hb
  intro t ht c hc
  rw [hβ.eq hS.isSolution ht hc]
  exact hS.envelope_of hS.rest_tendsto hec hed hepos hinit hcrit t ht c hc

/-- **Theorem 1(ii), the case `R = 0`.** -/
theorem IsSolution.eq_rest_of_R_eq_zero {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : G.IsSolution b β) (hR : G.R = 0) :
    ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Icc (0 : ℝ) 1, β t c = G.rest c := by
  intro t ht c hc
  have h1 := hβ.anchor_le ht hc
  have h2 := hβ.le_cap ht hc
  have h3 := G.rest_bounds hc
  have hμc : G.μ c = G.μ 1 := by
    have := G.hμ ⟨le_rfl, zero_le_one⟩ hc hc.1
    have h4 := G.hμ hc ⟨zero_le_one, le_rfl⟩ hc.2
    simp only [PricingGame.R, OptimizationDynamics.Game.MobiusPricing.PricingGame.R] at hR
    linarith
  linarith

/-! ### (v) Lower barriers -/

/-- **Lemma B.7.** -/
theorem IsSolution.lowerBarrier {b : ℝ → ℝ} (hb : G.Feasible b) {β : ℝ → ℝ → ℝ}
    (hβ : G.IsSolution b β) {W Wt Wc : ℝ → ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hWcont : ∀ T : ℝ, 0 ≤ T → ContinuousOn (fun q : ℝ × ℝ ↦ W q.1 q.2) (parabolicBox T))
    (hWt : ∀ t : ℝ, 0 < t → ∀ c ∈ Ico (0 : ℝ) 1, HasDerivAt (fun s ↦ W s c) (Wt t c) t)
    (hWc : ∀ t : ℝ, 0 < t → ∀ c ∈ Ico (0 : ℝ) 1, HasDerivAt (fun y ↦ W t y) (Wc t c) c)
    (hWμ : ∀ t : ℝ, 0 < t → ∀ c ∈ Ico (0 : ℝ) 1, G.μ c ≤ W t c)
    (hslope : ∀ t : ℝ, 0 < t → ∀ c ∈ Ico (0 : ℝ) 1, ρ * G.B c ≤ Wc t c)
    (hsub : ∀ t : ℝ, 0 < t → ∀ c ∈ Ico (0 : ℝ) 1,
      Wt t c ≤ G.A c - G.B c * (W t c - G.μ c) / Wc t c)
    (hW0 : ∀ c ∈ Icc (0 : ℝ) 1, W 0 c ≤ b c) (hW1 : ∀ t : ℝ, 0 ≤ t → W t 1 ≤ G.μ 1) :
    ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Icc (0 : ℝ) 1, W t c ≤ β t c :=
  hβ.lower_barrier (G.regularization hβ.A_one) hb hρ hWcont hWt hWc hWμ hslope hsub hW0 hW1

/-- **Lemma B.7, viscosity form.** -/
theorem IsSolution.lowerBarrier_visc {b : ℝ → ℝ} (hb : G.Feasible b) {β : ℝ → ℝ → ℝ}
    (hβ : G.IsSolution b β) {W : ℝ → ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hWcont : ∀ T : ℝ, 0 ≤ T → ContinuousOn (fun q : ℝ × ℝ ↦ W q.1 q.2) (parabolicBox T))
    (hWsub : ∀ T : ℝ, 0 ≤ T → ∀ r' : ℝ, 0 < r' → r' ≤ ρ →
      IsViscositySubsolution (floorHamiltonian r' G.A G.B G.μ) T W)
    (hW0 : ∀ c ∈ Icc (0 : ℝ) 1, W 0 c ≤ b c) (hW1 : ∀ t : ℝ, 0 ≤ t → W t 1 ≤ G.μ 1) :
    ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Icc (0 : ℝ) 1, W t c ≤ β t c :=
  hβ.lower_barrier_visc (G.regularization hβ.A_one) hb hρ hWcont hWsub hW0 hW1

end PricingGame

end MobiusPricingGames
