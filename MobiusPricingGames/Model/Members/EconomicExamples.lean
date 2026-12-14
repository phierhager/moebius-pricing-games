/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Model.Members.Nonlinear
import MobiusPricingGames.Model.Membership.EconomicData

/-!
# Economic certificates without restrictions on initial slopes

All nonlinear winning-profit perturbations in `NonlinearSurplus` have the
same gradient as this certified field. No Nash assertion is made or needed.
-/

namespace MobiusPricingGames.Foundations

open Set

noncomputable def uniformEconomicMobius : EconomicMobiusData where
  A := fun c ↦ 1 - c
  B := fun _ ↦ 1
  μ := id
  X := id
  m := 1
  K := 1
  M := 1
  hm := zero_lt_one
  hK := zero_le_one
  hM := zero_le_one
  hAc := by fun_prop
  hBc := continuous_const
  hμc := continuous_id
  hX := hasDerivAt_id
  hBpos := fun _ _ ↦ zero_lt_one
  hBbound := fun _ _ ↦ le_rfl
  hAnonneg := fun _ hc ↦ (sub_pos.mpr hc.2).le
  hA1 := by norm_num
  hcost := by intro a b _ _ _; dsimp; linarith
  hreturn := by intro a b _ _ _; linarith

/-- Primitive differentiation proves that every value of the nonlinear
profit parameter has this same certified learning field. -/
theorem nonlinearWinningSurplus_economic_field (k c z u : ℝ) :
    cutoffField (nonlinearWinningSurplus k c) (nonlinearWinningSurplusZ k c)
      (fun _ ↦ 1) c z u = generalPayoffField
        (uniformEconomicMobius.A c) (uniformEconomicMobius.B c)
          (uniformEconomicMobius.μ c) z u :=
  nonlinearWinningSurplus_field k c z u

end MobiusPricingGames.Foundations
