/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib

/-!
# Global convergence without uniform cost sensitivity or a compatible floor

Strictly sorted anchor approximations have flows uniformly close for all
times, by anchor stability. Their limit extends the previous viscosity flow
to nondecreasing continuous anchors. No long-time convergence is assumed in
the definition, and no floor certificate is required for the limiting game.
-/

namespace MobiusPricingGames.Foundations

open Set Filter Topology

structure WeakCostMobiusData where
  A : ℝ → ℝ
  B : ℝ → ℝ
  μ : ℝ → ℝ
  X : ℝ → ℝ
  K : ℝ
  M : ℝ
  hK : 0 ≤ K
  hM : 0 ≤ M
  hAc : ContinuousOn A (Icc 0 1)
  hBc : Continuous B
  hμc : Continuous μ
  hX : ∀ c : ℝ, HasDerivAt X (B c) c
  hBpos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < B c
  hBbound : ∀ c ∈ Ioo (0 : ℝ) 1, B c ≤ M
  hApos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < A c
  hA1 : A 1 = 0
  hcost : MonotoneOn μ (Icc 0 1)
  hreturn : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → -K * (b - a) ≤ A b - A a

namespace WeakCostMobiusData

variable (E : WeakCostMobiusData)

def FeasibleDatum (b : ℝ → ℝ) : Prop :=
  ContinuousOn b (Icc 0 1) ∧ MonotoneOn b (Icc 0 1) ∧
    ∀ c ∈ Icc (0 : ℝ) 1, E.μ c ≤ b c ∧ b c ≤ E.μ 1

end WeakCostMobiusData

end MobiusPricingGames.Foundations
