/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Convergence.RestPoint.Basic
import MobiusPricingGames.Model.Game

/-!
# Equilibrium selection: symmetric Bayes–Nash equilibria and the rest point

Paper: Theorem 2, Theorem 2(a).
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology

/-! ### The shared equilibrium concepts and selection criterion -/

export OptimizationDynamics.Game.MobiusPricing
  (IsSymmetricBNE IsRegularStrategy isSymmetricBNE_of_forall impliedType_spec eqOn_of_rest_identity)

namespace IsMobiusPricingGame
export OptimizationDynamics.Game.MobiusPricing.IsMobiusPricingGame (congr_coeff)
end IsMobiusPricingGame

namespace IsSymmetricBNE
export OptimizationDynamics.Game.MobiusPricing.IsSymmetricBNE (congr_anchor rest_identity eqOn_rest)
end IsSymmetricBNE

/-! ### Theorem 2(a) for games satisfying Assumption 1 -/

namespace PricingGame

variable (G : PricingGame)

/-- The rest point solves the rest identity on `(0,1)`. -/
theorem rest_identity {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) :
    G.A c * (G.B c / G.A c * (G.rest c - G.μ c)) = G.B c * (G.rest c - G.μ c) :=
  OptimizationDynamics.Game.MobiusPricing.PricingGame.rest_identity G hc

/-- **Theorem 2(a): every equilibrium in the regular class is the rest point.**  Let `π` be a Möbius
pricing game with the coefficients of `G`, and let `β` be continuous and strictly increasing
on `[0,1]`, feasible (`G.μ ≤ β ≤ G.μ 1` on `[0,1]`, so `β 1 = G.μ 1`), with derivative
`β' > 0` on `(0,1)`.  If `β` is a symmetric Bayes–Nash equilibrium with feasible deviations,
then `β = G.rest` on `[0,1]`. -/
theorem bne_eq_rest {π : ℝ → (ℝ → ℝ) → ℝ → ℝ} (hπ : IsMobiusPricingGame π G.A G.B G.μ)
    {β β' : ℝ → ℝ} (hβc : ContinuousOn β (Icc 0 1)) (hβm : StrictMonoOn β (Icc 0 1))
    (hfeas : ∀ c ∈ Icc (0:ℝ) 1, G.μ c ≤ β c ∧ β c ≤ G.μ 1)
    (hβd : ∀ c ∈ Ioo (0:ℝ) 1, HasDerivAt β (β' c) c)
    (hβ' : ∀ c ∈ Ioo (0:ℝ) 1, 0 < β' c) (hNE : IsSymmetricBNE π G.μ β) :
    EqOn β G.rest (Icc 0 1) :=
  OptimizationDynamics.Game.MobiusPricing.PricingGame.bne_eq_rest G hπ hβc hβm hfeas hβd hβ' hNE

/-- Theorem 2(a) for the class `IsRegularStrategy`. -/
theorem bne_eq_rest_of_regular {π : ℝ → (ℝ → ℝ) → ℝ → ℝ}
    (hπ : IsMobiusPricingGame π G.A G.B G.μ) {β : ℝ → ℝ} (hβ : IsRegularStrategy G.μ β)
    (hNE : IsSymmetricBNE π G.μ β) : EqOn β G.rest (Icc 0 1) :=
  OptimizationDynamics.Game.MobiusPricing.PricingGame.bne_eq_rest_of_regular G hπ hβ hNE

end PricingGame

/-! ### A sufficiency tool: single-peaked deviation payoffs -/

/-- **Single-peaked on `[0,1]`.**  If `P` is continuous on `[0,1]` and has derivative `D` on
`(0,1)` with `D ≥ 0` left of `c` and `D ≤ 0` right of `c`, then `P` is maximised at `c`. -/
theorem le_of_hasDerivAt_sign {P D : ℝ → ℝ} {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1)
    (hcont : ContinuousOn P (Icc 0 1)) (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt P (D x) x)
    (hleft : ∀ x ∈ Ioo (0:ℝ) 1, x < c → 0 ≤ D x)
    (hright : ∀ x ∈ Ioo (0:ℝ) 1, c < x → D x ≤ 0) :
    ∀ x ∈ Icc (0:ℝ) 1, P x ≤ P c := by
  intro x hx
  rcases le_total x c with hxc | hxc
  · have hmono : MonotoneOn P (Icc x c) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (hcont.mono (Icc_subset_Icc hx.1 hc.2)) ?_ ?_
      · intro y hy
        rw [interior_Icc] at hy
        exact (hd y ⟨hx.1.trans_lt hy.1, hy.2.trans_le hc.2⟩).differentiableAt
          |>.differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        have hy01 : y ∈ Ioo (0:ℝ) 1 := ⟨hx.1.trans_lt hy.1, hy.2.trans_le hc.2⟩
        rw [(hd y hy01).deriv]
        exact hleft y hy01 hy.2
    exact hmono (left_mem_Icc.2 hxc) (right_mem_Icc.2 hxc) hxc
  · have hanti : AntitoneOn P (Icc c x) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (hcont.mono (Icc_subset_Icc hc.1 hx.2)) ?_ ?_
      · intro y hy
        rw [interior_Icc] at hy
        exact (hd y ⟨hc.1.trans_lt hy.1, hy.2.trans_le hx.2⟩).differentiableAt
          |>.differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        have hy01 : y ∈ Ioo (0:ℝ) 1 := ⟨hc.1.trans_lt hy.1, hy.2.trans_le hx.2⟩
        rw [(hd y hy01).deriv]
        exact hright y hy01 hy.1
    exact hanti (left_mem_Icc.2 hxc) (right_mem_Icc.2 hxc) hxc

end MobiusPricingGames
