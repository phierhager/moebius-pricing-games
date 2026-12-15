/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import MobiusPricingGames.FinitePopulation.Continuum
import Mathlib.MeasureTheory.Constructions.Pi

/-! # The uniform minimum used in the mesh comparison -/

namespace MobiusPricingGames.FinitePopulation

open MeasureTheory Set intervalIntegral

/-- Independent uniform quantiles on the unit interval. -/
noncomputable def uniformQuantileDraws (r : ℕ) : Measure (Fin r → ℝ) :=
  Measure.pi (fun _ ↦ volume.restrict (Icc (0 : ℝ) 1))

/-- The probability that every draw is at least q is the integral of the claimed
minimum density from q to the top type. -/
theorem uniformMinimum_survival {r : ℕ} (hr : 0 < r) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    (uniformQuantileDraws r {z | ∀ k, q ≤ z k}).toReal =
      ∫ x in q..1, quantileDensity r x := by
  have he : {z : Fin r → ℝ | ∀ k, q ≤ z k} = Set.pi univ (fun _ ↦ Ici q) := by
    ext z
    change (∀ k, q ≤ z k) ↔ ∀ k ∈ (Set.univ : Set (Fin r)), q ≤ z k
    simp
  have hinter : Ici q ∩ Icc (0 : ℝ) 1 = Icc q 1 := by
    ext x
    simp only [mem_inter_iff, mem_Ici, mem_Icc]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hq.1.trans h.1, h.2⟩⟩
  rw [he, uniformQuantileDraws, Measure.pi_pi, integral_quantileDensity]
  simp [Measure.restrict_apply measurableSet_Ici, hinter, Real.volume_Icc, quantileSurvival,
    hr.ne', ENNReal.toReal_ofReal (sub_nonneg.mpr hq.2)]

end MobiusPricingGames.FinitePopulation
