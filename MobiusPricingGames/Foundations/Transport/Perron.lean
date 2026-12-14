/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.Viscosity.Basic

/-!
# Perron's method for an arbitrary Hamiltonian
-/

namespace MobiusPricingGames.Foundations

open Set

section GeneralPerron

variable (H : ℝ → ℝ → ℝ → ℝ) (T : ℝ) (Φlow Φup : ℝ → ℝ → ℝ)

/-- The Perron family for a general Hamiltonian: upper semicontinuous subsolutions
squeezed between the two barriers. -/
def perronFamilyGen : Set (ℝ → ℝ → ℝ) :=
  {w | UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ w q.1 q.2) (parabolicBox T) ∧
    IsViscositySubsolution H T w ∧
    (∀ q ∈ parabolicBox T, Φlow q.1 q.2 ≤ w q.1 q.2) ∧
    (∀ q ∈ parabolicBox T, w q.1 q.2 ≤ Φup q.1 q.2)}

/-- The Perron supremum for a general Hamiltonian. -/
noncomputable def perronSupGen : ℝ → ℝ → ℝ :=
  fun t c ↦ sSup ((fun w : ℝ → ℝ → ℝ ↦ w t c) '' perronFamilyGen H T Φlow Φup)

variable {H T Φlow Φup}

theorem perronFamilyGen_bddAbove {q : ℝ × ℝ} (hq : q ∈ parabolicBox T) :
    BddAbove ((fun w : ℝ → ℝ → ℝ ↦ w q.1 q.2) '' perronFamilyGen H T Φlow Φup) := by
  refine ⟨Φup q.1 q.2, ?_⟩
  rintro y ⟨w, hw, rfl⟩
  exact hw.2.2.2 q hq

theorem perronSupGen_ge (w : ℝ → ℝ → ℝ) (hw : w ∈ perronFamilyGen H T Φlow Φup) :
    ∀ q ∈ parabolicBox T, w q.1 q.2 ≤ perronSupGen H T Φlow Φup q.1 q.2 := by
  intro q hq
  exact le_csSup (perronFamilyGen_bddAbove hq) ⟨w, hw, rfl⟩

theorem perronSupGen_le_of_mem_nonempty
    (hne : (perronFamilyGen H T Φlow Φup).Nonempty) :
    ∀ q ∈ parabolicBox T, perronSupGen H T Φlow Φup q.1 q.2 ≤ Φup q.1 q.2 := by
  intro q hq
  refine csSup_le (hne.image (fun w : ℝ → ℝ → ℝ ↦ w q.1 q.2)) ?_
  rintro y ⟨w, hw, rfl⟩
  exact hw.2.2.2 q hq

theorem perronSupGen_approx (hne : (perronFamilyGen H T Φlow Φup).Nonempty) :
    ∀ q ∈ parabolicBox T, ∀ ε > 0, ∃ w ∈ perronFamilyGen H T Φlow Φup,
      perronSupGen H T Φlow Φup q.1 q.2 - ε < w q.1 q.2 := by
  intro q hq ε hε
  have hlt : perronSupGen H T Φlow Φup q.1 q.2 - ε < perronSupGen H T Φlow Φup q.1 q.2 := by
    linarith
  obtain ⟨y, ⟨w, hw, rfl⟩, hy⟩ :=
    exists_lt_of_lt_csSup (hne.image (fun w : ℝ → ℝ → ℝ ↦ w q.1 q.2)) hlt
  exact ⟨w, hw, hy⟩

end GeneralPerron

/-! ### Existence for the transport–damping class -/

/-! ### The uniform duopoly is an instance: the general machinery is not vacuous -/

end MobiusPricingGames.Foundations
