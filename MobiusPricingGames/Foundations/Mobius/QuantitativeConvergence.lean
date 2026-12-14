/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.Mobius.AllIncreasing
import MobiusPricingGames.Foundations.Mobius.RateBarriers

/-!
# Quantitative envelopes without initial slopes or strong cost sorting

The scalar envelope conditions involve only the direct return and the
remaining monetary anchor gap. They pass through both continuous closures:
initial-strategy approximation and monetary-anchor approximation.
-/

namespace MobiusPricingGames.Foundations

open Set Filter Topology

namespace MobiusConeData

variable (D : MobiusConeData)

theorem Stationary.bounds {s Ds : ℝ → ℝ} (hs : D.Stationary s Ds) :
    ∀ c ∈ Icc (0 : ℝ) 1, D.μ c ≤ s c ∧ s c ≤ D.μ 1 := by
  have hmono : MonotoneOn s (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := Ds) (convex_Icc 0 1) hs.1.continuousOn
    · intro c hc
      rw [interior_Icc] at hc
      exact (hs.2.2.2.1 c ⟨hc.1.le, hc.2⟩).hasDerivWithinAt
    · intro c hc
      rw [interior_Icc] at hc
      exact ((mul_pos D.hℓ (D.hB c ⟨hc.1.le, hc.2⟩)).le.trans
        (hs.2.2.2.2.2 c ⟨hc.1.le, hc.2⟩))
  intro c hc
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hc.2 with h1 | hlt
    · simp [h1, hs.2.2.1]
    · exact anchor_le_equilibrium (D.hB c ⟨hc.1, hlt⟩) (D.hA c ⟨hc.1, hlt⟩)
        ((mul_pos D.hℓ (D.hB c ⟨hc.1, hlt⟩)).le.trans (hs.2.2.2.2.2 c ⟨hc.1, hlt⟩))
        (hs.2.2.2.2.1 c ⟨hc.1, hlt⟩)
  · simpa only [hs.2.2.1] using hmono hc ⟨zero_le_one, le_rfl⟩ hc.2

theorem top_le_cap {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : D.top c ≤ D.μ 1 := by
  have hx := D.X_monotone hc ⟨zero_le_one, le_rfl⟩ hc.2
  dsimp [top]
  nlinarith [D.hℓ]

theorem IsSolution.envelope_bound
    {s Ds e ed : ℝ → ℝ} (hs : D.Stationary s Ds)
    (hμ : MonotoneOn D.μ (Icc 0 1))
    (hec : ContinuousOn e (Ici 0))
    (hed : ∀ t : ℝ, 0 ≤ t → HasDerivAt e (ed t) t)
    (he0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ e t)
    (hinit : D.μ 1 - D.μ 0 ≤ e 0)
    (hdamp : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Ico (0 : ℝ) 1,
      e t ≤ D.μ 1 - D.μ c → -(ed t) * Ds c ≤ D.B c * e t)
    {β : ℝ → ℝ → ℝ} (hβ : ∀ T : ℝ, 0 ≤ T → D.IsSolution T β) :
    ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Icc (0 : ℝ) 1, |β t c - s c| ≤ e t := by
  intro t ht c hc
  apply mobius_floor_envelope_bound D.hAc D.hBc D.hμc D.top_continuous hs.1
    D.hB D.hℓ D.hA hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2 (D.top_supersolution t)
    (by simp [top]) hs.2.2.1 (hec.mono fun _ hx ↦ hx.1)
    (fun u hu ↦ hed u hu.1.le) (fun u hu ↦ he0 u hu.1) ?_
    (hβ t ht).1 (hβ t ht).2.1 (hβ t ht).2.2.1
    ((hβ t ht).2.2.2.1 0 ⟨le_rfl, ht⟩) ?_ t ⟨ht, le_rfl⟩ c hc
  · intro u hu x hx hactive
    have hb := hs.bounds D x ⟨hx.1, hx.2.le⟩
    apply hdamp u hu.1.le x hx
    exact hactive.trans (max_le (by linarith [D.top_le_cap ⟨hx.1, hx.2.le⟩])
      (by linarith))
  · intro x hx
    have hb := ((hβ t ht).2.2.2.1 0 ⟨le_rfl, ht⟩ x hx)
    have hsb := hs.bounds D x hx
    have hmon := hμ ⟨le_rfl, zero_le_one⟩ hx hx.1
    exact abs_le.mpr ⟨by linarith [D.top_le_cap hx], by linarith [D.top_le_cap hx]⟩

theorem SlopeFlow.envelope_bound
    {s Ds e ed : ℝ → ℝ} (hs : D.Stationary s Ds)
    (hμ : MonotoneOn D.μ (Icc 0 1))
    (hec : ContinuousOn e (Ici 0))
    (hed : ∀ t : ℝ, 0 ≤ t → HasDerivAt e (ed t) t)
    (he0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ e t)
    (hinit : D.μ 1 - D.μ 0 ≤ e 0)
    (hdamp : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Ico (0 : ℝ) 1,
      e t ≤ D.μ 1 - D.μ c → -(ed t) * Ds c ≤ D.B c * e t)
    {r : ℝ} {β : ℝ → ℝ → ℝ} (hβ : D.SlopeFlow r β) :
    ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Icc (0 : ℝ) 1, |β t c - s c| ≤ e t := by
  let f := min r D.ℓ
  have hf : 0 < f := lt_min hβ.1 D.hℓ
  let E := D.smaller hμ f hf (min_le_right _ _)
  have hstat : E.Stationary s Ds := by
    refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, ?_⟩
    intro c hc
    exact (mul_le_mul_of_nonneg_right (min_le_right r D.ℓ) (D.hB c hc).le).trans
      (hs.2.2.2.2.2 c hc)
  exact IsSolution.envelope_bound E hstat hμ hec hed he0 hinit hdamp
    (hβ.solution_smaller D hμ hf (min_le_left _ _) (min_le_right _ _))

end MobiusConeData

end MobiusPricingGames.Foundations
