/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.Mobius.SharpGlobal

/-!
# Extending the learning flow to every increasing initial strategy

The solution concept is the canonical uniform closure of positive-floor
viscosity flows. It is a unique continuous extension, not a definition that
assumes long-time convergence. Contractivity gives uniform approximation for
all nonnegative times. No lower slope bound is imposed on the limiting datum.
-/

namespace MobiusPricingGames.Foundations

open Set Filter Topology

namespace MobiusConeData

variable (D : MobiusConeData)

theorem X_monotone : MonotoneOn D.X (Icc 0 1) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := D.B) (convex_Icc 0 1)
    D.X_continuous.continuousOn
  · intro c hc
    exact (D.hX c).hasDerivWithinAt
  · intro c hc
    rw [interior_Icc] at hc
    exact (D.hB c ⟨hc.1.le, hc.2⟩).le

theorem compatible_smaller (hμ : MonotoneOn D.μ (Icc 0 1))
    {r : ℝ} (hr : 0 < r) (hle : r ≤ D.ℓ) : MobiusFloorCompatible D.A D.μ D.X r := by
  intro a b ha hab hb
  have h := D.hcompat a b ha hab hb
  have hm := hμ ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab
  have hs := mul_le_mul_of_nonneg_left h (div_nonneg hr.le D.hℓ.le)
  have hcancel : (r / D.ℓ) * D.ℓ = r := div_mul_cancel₀ r D.hℓ.ne'
  have hratio : r / D.ℓ ≤ 1 := (div_le_one D.hℓ).mpr hle
  have hmu := mul_le_mul_of_nonneg_right hratio (sub_nonneg.mpr hm)
  have hs' : r * (D.X b - D.X a) ≤
      (r / D.ℓ) * (D.μ b - D.μ a) + r * (D.A b - D.A a) := by
    simpa only [mul_add, ← mul_assoc, hcancel] using hs
  linarith only [hs', hmu]

noncomputable def smaller (hμ : MonotoneOn D.μ (Icc 0 1))
    (r : ℝ) (hr : 0 < r) (hle : r ≤ D.ℓ) : MobiusConeData :=
  { D with ℓ := r, hℓ := hr, hcompat := D.compatible_smaller hμ hr hle }

/-- The economically natural initial class: continuous, ordered by type,
above the break-even anchor, and compatible with the fixed endpoint. -/
def IncreasingDatum (b : ℝ → ℝ) : Prop :=
  ContinuousOn b (Icc 0 1) ∧ b 1 = D.μ 1 ∧
    (∀ c ∈ Icc (0 : ℝ) 1, D.μ c ≤ b c) ∧ MonotoneOn b (Icc 0 1)

/-- A regular member of the canonical flow family, with its own positive
floor. No compatibility or long-time convergence is assumed in this definition.
-/
def SlopeFlow (r : ℝ) (β : ℝ → ℝ → ℝ) : Prop :=
  0 < r ∧ ∀ T : ℝ, 0 ≤ T →
    ContinuousOn (fun q : ℝ × ℝ ↦ β q.1 q.2) (parabolicBox T) ∧
    IsViscositySolution (floorHamiltonian r D.A D.B D.μ) T β ∧
    (∀ t ∈ Icc (0 : ℝ) T, β t 1 = D.μ 1) ∧
    (∀ t ∈ Icc (0 : ℝ) T, ∀ c ∈ Icc (0 : ℝ) 1, D.μ c ≤ β t c) ∧
    ∀ t ∈ Icc (0 : ℝ) T, XChordBound D.X r (β t)

theorem slopeFlow_of_solution {β : ℝ → ℝ → ℝ}
    (hβ : ∀ T : ℝ, 0 ≤ T → D.IsSolution T β) : D.SlopeFlow D.ℓ β :=
  ⟨D.hℓ, fun T hT ↦ ⟨(hβ T hT).1, (hβ T hT).2.1, (hβ T hT).2.2.1,
    (fun t ht c hc ↦ ((hβ T hT).2.2.2.1 t ht c hc).1), (hβ T hT).2.2.2.2⟩⟩

theorem SlopeFlow.lower {r s : ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : D.SlopeFlow r β) (hs : 0 < s) (hsr : s ≤ r) {T : ℝ} (hT : 0 ≤ T) :
    IsViscositySolution (floorHamiltonian s D.A D.B D.μ) T β :=
  isViscositySolution_floor_mono (fun c _ ↦ D.hX c) D.hB hs hsr (hβ.2 T hT).2.1
    (hβ.2 T hT).2.2.2.2
    (fun t ht ↦ (hβ.2 T hT).2.2.2.1 t ⟨ht.1.le, ht.2⟩ 0 ⟨le_rfl, zero_le_one⟩)

theorem SlopeFlow.solution_smaller (hμ : MonotoneOn D.μ (Icc 0 1))
    {r : ℝ} {β : ℝ → ℝ → ℝ} (hβ : D.SlopeFlow r β)
    {s : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hsD : s ≤ D.ℓ) :
    ∀ T : ℝ, 0 ≤ T → (D.smaller hμ s hs hsD).IsSolution T β := by
  intro T hT
  have h := hβ.2 T hT
  have hch : ∀ t ∈ Icc (0 : ℝ) T, XChordBound D.X s (β t) := by
    intro t ht a b ha hab hb
    have hx := D.X_monotone ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab
    exact (mul_le_mul_of_nonneg_right hsr (sub_nonneg.mpr hx)).trans (h.2.2.2.2 t ht a b ha hab hb)
  refine ⟨h.1, hβ.lower D hs hsr hT, h.2.2.1, ?_, hch⟩
  intro t ht c hc
  refine ⟨h.2.2.2.1 t ht c hc, ?_⟩
  have hb := hch t ht c 1 hc.1 hc.2 le_rfl
  rw [h.2.2.1 t ht] at hb
  dsimp [smaller, top]
  linarith

noncomputable def mixedDatum (b : ℝ → ℝ) (θ c : ℝ) : ℝ :=
  (1 - θ) * b c + θ * D.top c

theorem mixedDatum_admissible (hμ : MonotoneOn D.μ (Icc 0 1))
    {b : ℝ → ℝ} (hb : D.IncreasingDatum b) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    (D.smaller hμ (θ * D.ℓ) (mul_pos hθ D.hℓ)
      (mul_le_of_le_one_left D.hℓ.le hθ1)).AdmissibleDatum (D.mixedDatum b θ) := by
  refine ⟨(continuousOn_const.mul hb.1).add
    (continuousOn_const.mul D.top_continuous.continuousOn), ?_, ?_, ?_⟩
  · dsimp [mixedDatum, top, smaller]
    rw [hb.2.1]
    ring
  · intro c hc
    have h0 := mul_le_mul_of_nonneg_left (hb.2.2.1 c hc) (sub_nonneg.mpr hθ1)
    have h1 := mul_le_mul_of_nonneg_left (D.top_admissible.2.2.1 c hc) hθ.le
    dsimp [mixedDatum, smaller]
    nlinarith only [h0, h1]
  · intro a b' ha hab hb'
    have hmon := hb.2.2.2 ⟨ha, hab.trans hb'⟩ ⟨ha.trans hab, hb'⟩ hab
    have hp := mul_nonneg (sub_nonneg.mpr hθ1) (sub_nonneg.mpr hmon)
    dsimp [mixedDatum, smaller, top]
    nlinarith only [hp]

end MobiusConeData

end MobiusPricingGames.Foundations
