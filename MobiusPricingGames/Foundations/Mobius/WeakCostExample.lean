/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.Mobius.WeakCostSorting

/-!
# A globally convergent game with no compatible positive constant floor

Uniform rival indices and monetary cost `c²` give `A=1-c`, `B=1`, `μ=c²`.
The anchor-stable extension converges from every continuous increasing
feasible datum, although every old floor certificate fails at cost zero.
-/

namespace MobiusPricingGames.Foundations

open Set

noncomputable def quadraticCostMobius : WeakCostMobiusData where
  A := fun c ↦ 1 - c
  B := fun _ ↦ 1
  μ := fun c ↦ c ^ 2
  X := id
  K := 1
  M := 1
  hK := zero_le_one
  hM := zero_le_one
  hAc := by fun_prop
  hBc := continuous_const
  hμc := by fun_prop
  hX := hasDerivAt_id
  hBpos := fun _ _ ↦ zero_lt_one
  hBbound := fun _ _ ↦ le_rfl
  hApos := fun _ hc ↦ sub_pos.mpr hc.2
  hA1 := by norm_num
  hcost := fun _ ha _ _ hab ↦ pow_le_pow_left₀ ha.1 hab 2
  hreturn := by intro a b _ _ _; linarith

end MobiusPricingGames.Foundations
