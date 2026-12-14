/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.Mobius.SharpGlobal
import MobiusPricingGames.Foundations.Mobius.StationaryConstruction

/-!
# Stationary construction with continuous coefficients

The exact cone condition makes `S = μ + ℓ A - ℓ X` nondecreasing.
An integrating-factor average of `S` constructs the stationary strategy
without derivatives of `A` or `μ`, and without an endpoint integrability
assumption on `B/A`.
-/

namespace MobiusPricingGames.Foundations

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable abbrev mobiusKernel := OptimizationDynamics.TransportDamping.stationaryKernel
noncomputable abbrev mobiusDeficit := OptimizationDynamics.TransportDamping.stationaryDeficitIntegral
noncomputable abbrev mobiusAverage := OptimizationDynamics.TransportDamping.stationaryAverage

alias mobiusKernel_eq_deriv := OptimizationDynamics.TransportDamping.stationaryKernel_eq_deriv
alias mobiusKernel_continuousOn := OptimizationDynamics.TransportDamping.stationaryKernel_continuousOn
alias mobiusKernel_nonneg := OptimizationDynamics.TransportDamping.stationaryKernel_nonneg
alias mobiusKernel_integrable := OptimizationDynamics.TransportDamping.stationaryKernel_integrable
alias mobiusKernel_mass_le := OptimizationDynamics.TransportDamping.stationaryKernel_mass_le
alias mobiusDeficit_integrable := OptimizationDynamics.TransportDamping.stationaryDeficitIntegral_integrable
alias mobiusDeficit_hasDerivAt := OptimizationDynamics.TransportDamping.stationaryDeficitIntegral_hasDerivAt
alias mobiusAverage_hasDerivAt := OptimizationDynamics.TransportDamping.stationaryAverage_hasDerivAt
alias mobiusAverage_bounds := OptimizationDynamics.TransportDamping.stationaryAverage_bounds
alias mobiusAverage_continuous := OptimizationDynamics.TransportDamping.stationaryAverage_continuous

namespace MobiusConeData

variable (D : MobiusConeData)

/-- A canonical continuous extension; it imposes no off-domain restriction
on the original game coefficients. -/
noncomputable def transportExtension (c : ℝ) : ℝ := D.A (max 0 (min 1 c))

theorem transportExtension_eq {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    D.transportExtension c = D.A c := by
  simp [transportExtension, min_eq_right hc.2, max_eq_right hc.1]

theorem transportExtension_continuous : Continuous D.transportExtension := by
  apply continuousOn_univ.mp
  apply D.hAc.comp (show ContinuousOn (fun c : ℝ ↦ max 0 (min 1 c)) univ by fun_prop)
  intro c _
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem transportExtension_pos (hApos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < D.A c)
    {c : ℝ} (hc : c < 1) : 0 < D.transportExtension c :=
  hApos _ ⟨le_max_left _ _, max_lt zero_lt_one ((min_le_right _ _).trans_lt hc)⟩

noncomputable def coneSource (c : ℝ) : ℝ :=
  D.μ c + D.ℓ * D.transportExtension c - D.ℓ * D.X c

theorem coneSource_continuous : Continuous D.coneSource :=
  (D.hμc.add (continuous_const.mul D.transportExtension_continuous)).sub
    (continuous_const.mul D.X_continuous)

theorem coneSource_monotone : MonotoneOn D.coneSource (Icc 0 1) := by
  intro a ha b hb hab
  have h := (mobiusFloorCompatible_iff_monotone D.A D.μ D.X D.ℓ).mp D.hcompat ha hb hab
  simpa only [coneSource, D.transportExtension_eq ha, D.transportExtension_eq hb] using h

/-- The stationary strategy constructed using continuous coefficients only. -/
noncomputable def continuousStationary (c : ℝ) : ℝ :=
  D.ℓ * D.X c + mobiusAverage D.transportExtension D.B D.coneSource c

noncomputable def continuousStationarySlope (c : ℝ) : ℝ :=
  D.ℓ * D.B c + D.B c / D.transportExtension c *
    (mobiusAverage D.transportExtension D.B D.coneSource c - D.coneSource c)

theorem continuousStationary_constructed
    (hApos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < D.A c) :
    D.Stationary D.continuousStationary D.continuousStationarySlope := by
  have hE := D.transportExtension_continuous
  have hEp : ∀ c < (1 : ℝ), 0 < D.transportExtension c := fun c hc ↦
    D.transportExtension_pos hApos hc
  have hS := D.coneSource_continuous
  have hV := mobiusAverage_continuous hE D.hBc hEp D.hB hS D.coneSource_monotone
  refine ⟨(continuous_const.mul D.X_continuous).add hV, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_const.mul D.hBc).continuousOn.add
      ((D.hBc.continuousOn.div hE.continuousOn (fun c hc ↦ (hEp c hc.2).ne')).mul
        (hV.sub hS).continuousOn)
  · simp [continuousStationary, mobiusAverage,
      OptimizationDynamics.TransportDamping.stationaryAverage, coneSource,
      D.transportExtension_eq ⟨zero_le_one, le_rfl⟩, D.hA1]
  · intro c hc
    have hv := mobiusAverage_hasDerivAt hE D.hBc hEp D.hB hS hc.2
    simpa only [continuousStationary, continuousStationarySlope] using!
      ((D.hX c).const_mul D.ℓ).add hv
  · intro c hc
    have hne := (hEp c hc.2).ne'
    change D.A c * (D.ℓ * D.B c + D.B c / D.transportExtension c *
      (mobiusAverage D.transportExtension D.B D.coneSource c - D.coneSource c)) =
        D.B c * (D.ℓ * D.X c + mobiusAverage D.transportExtension D.B D.coneSource c - D.μ c)
    rw [← D.transportExtension_eq ⟨hc.1, hc.2.le⟩]
    dsimp [coneSource]
    field_simp [hne]
    ring
  · intro c hc
    have hv := (mobiusAverage_bounds hE D.hBc hEp D.hB hS D.coneSource_monotone hc).1
    have hp := mul_nonneg (div_pos (D.hB c hc) (hEp c hc.2)).le (sub_nonneg.mpr hv)
    dsimp [continuousStationarySlope]
    linarith

end MobiusConeData

end MobiusPricingGames.Foundations
