/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.Mobius.SharpCone
import MobiusPricingGames.Foundations.Mobius.SharpExistence

/-!
# Symmetric global convergence under exact cone compatibility

No power lower bound, initial upper slope bound, closeness to equilibrium, or
global equilibrium slope ceiling is assumed. The stationary reference is
continuous at the top and `C¹` locally below it. A separate construction can
supply that reference from primitives; its existence is explicit here.
-/

namespace MobiusPricingGames.Foundations

open Set Filter Topology

/-- Coefficients of the anchored positive-slope problem. All restrictions are
on the gradient coefficients, not on a representation of profit. -/
structure MobiusConeData where
  A : ℝ → ℝ
  B : ℝ → ℝ
  μ : ℝ → ℝ
  X : ℝ → ℝ
  ℓ : ℝ
  hAc : ContinuousOn A (Icc 0 1)
  hBc : Continuous B
  hμc : Continuous μ
  hX : ∀ c : ℝ, HasDerivAt X (B c) c
  hB : ∀ c ∈ Ico (0 : ℝ) 1, 0 < B c
  hℓ : 0 < ℓ
  hA : ∀ c ∈ Ico (0 : ℝ) 1, 0 ≤ A c
  hA1 : A 1 = 0
  hcompat : MobiusFloorCompatible A μ X ℓ

namespace MobiusConeData

variable (D : MobiusConeData)

noncomputable def top (c : ℝ) : ℝ := D.μ 1 - D.ℓ * (D.X 1 - D.X c)

theorem X_continuous : Continuous D.X :=
  continuous_iff_continuousAt.mpr fun c ↦ (D.hX c).continuousAt

theorem top_continuous : Continuous D.top := by
  unfold top
  exact continuous_const.sub (continuous_const.mul (continuous_const.sub D.X_continuous))

theorem top_gap {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) :
    D.ℓ * D.A c ≤ D.top c - D.μ c := by
  have h := D.hcompat c 1 hc.1 hc.2.le le_rfl
  rw [D.hA1] at h
  dsimp [top]
  nlinarith

theorem top_supersolution (T : ℝ) :
    IsViscositySupersolution (floorHamiltonian D.ℓ D.A D.B D.μ) T (fun _ c ↦ D.top c) :=
  floorTop_isViscositySupersolution_of_gap (fun c _ ↦ D.hX c) D.hB D.hℓ
    (fun _ hc ↦ D.top_gap hc)

/-- The initial-data class is a whole invariant cone, with no closeness or
upper derivative requirement. -/
def AdmissibleDatum (β₀ : ℝ → ℝ) : Prop :=
  ContinuousOn β₀ (Icc 0 1) ∧ β₀ 1 = D.μ 1 ∧
    (∀ c ∈ Icc (0 : ℝ) 1, D.μ c ≤ β₀ c) ∧ XChordBound D.X D.ℓ β₀

theorem datum_below_top {β₀ : ℝ → ℝ} (hβ₀ : D.AdmissibleDatum β₀)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : β₀ c ≤ D.top c := by
  have h := hβ₀.2.2.2 c 1 hc.1 hc.2 le_rfl
  rw [hβ₀.2.1] at h
  dsimp [top]
  linarith

/-- The largest profile in the invariant cone is itself admissible, so the
data class is nonempty without assuming a stationary strategy exists. -/
theorem top_admissible : D.AdmissibleDatum D.top := by
  refine ⟨D.top_continuous.continuousOn, ?_, ?_, ?_⟩
  · simp [top]
  · intro c hc
    rcases eq_or_lt_of_le hc.2 with h1 | hc1
    · subst c
      simp [top]
    · have hgap := D.top_gap ⟨hc.1, hc1⟩
      have hA := mul_nonneg D.hℓ.le (D.hA c ⟨hc.1, hc1⟩)
      linarith
  · intro c' c _ _ _
    dsimp [top]
    linarith

/-- A solution with the invariant positive slope cone and the actual state
bounds. The floor can be lowered arbitrarily as in `floor_mono` below. -/
def IsSolution (T : ℝ) (β : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun q : ℝ × ℝ ↦ β q.1 q.2) (parabolicBox T) ∧
    IsViscositySolution (floorHamiltonian D.ℓ D.A D.B D.μ) T β ∧
    (∀ t ∈ Icc (0 : ℝ) T, β t 1 = D.μ 1) ∧
    (∀ t ∈ Icc (0 : ℝ) T, ∀ c ∈ Icc (0 : ℝ) 1, D.μ c ≤ β t c ∧ β t c ≤ D.top c) ∧
    ∀ t ∈ Icc (0 : ℝ) T, XChordBound D.X D.ℓ (β t)

theorem global_exists {β₀ : ℝ → ℝ} (hβ₀ : D.AdmissibleDatum β₀) :
    ∃ β : ℝ → ℝ → ℝ, (∀ T : ℝ, 0 ≤ T → D.IsSolution T β) ∧
      ∀ c ∈ Icc (0 : ℝ) 1, β 0 c = β₀ c := by
  obtain ⟨β, hβ, h0, h1, henv⟩ := floor_global_solution_of_gap D.hAc D.hBc.continuousOn
    D.hμc.continuousOn D.X_continuous.continuousOn hβ₀.1 (fun c _ ↦ D.hX c)
    D.hB D.hℓ D.hA (fun c hc ↦ D.top_gap hc)
    (fun c hc ↦ ⟨hβ₀.2.2.1 c hc, D.datum_below_top hβ₀ hc⟩)
  refine ⟨β, ?_, h0⟩
  intro T hT
  refine ⟨(hβ T hT).1, (hβ T hT).2, (fun t ht ↦ h1 t ht.1),
    (fun t ht c hc ↦ henv t ht.1 c hc), ?_⟩
  apply xChord_floor_invariant_compatible D.hX D.hBc D.hB D.hℓ D.hcompat
    (hβ T hT).1 (hβ T hT).2
  · intro c' c hc' hcc hc1
    rw [h0 c ⟨hc'.trans hcc, hc1⟩, h0 c' ⟨hc', hcc.trans hc1⟩]
    exact hβ₀.2.2.2 c' c hc' hcc hc1
  · intro t ht c hc
    rw [h1 t ht.1]
    exact (henv t ht.1 c hc).2

/-- A regular stationary reference, with only local regularity below the top.
It need not have a global slope bound. -/
def Stationary (βs Ds : ℝ → ℝ) : Prop :=
  Continuous βs ∧ ContinuousOn Ds (Ico (0 : ℝ) 1) ∧ βs 1 = D.μ 1 ∧
    (∀ c ∈ Ico (0 : ℝ) 1, HasDerivAt βs (Ds c) c) ∧
    (∀ c ∈ Ico (0 : ℝ) 1, D.A c * Ds c = D.B c * (βs c - D.μ c)) ∧
    ∀ c ∈ Ico (0 : ℝ) 1, D.ℓ * D.B c ≤ Ds c

end MobiusConeData

end MobiusPricingGames.Foundations
