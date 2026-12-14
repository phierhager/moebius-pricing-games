/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Grid.NonmonotoneData
import MobiusPricingGames.Convergence.PooledDuopoly.Solution

/-! The two-bidder example distinguishing nonmonotone initialization from pooling. -/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter MeasureTheory
open scoped Topology

/-- The suffix minimum is the greatest weakly increasing minorant. -/
theorem lowerEnv_greatest {b g : ℝ → ℝ} (hb : ContinuousOn b (Icc 0 1))
    (hg : MonotoneOn g (Icc 0 1)) (hgb : ∀ c ∈ Icc (0 : ℝ) 1, g c ≤ b c) :
    ∀ c ∈ Icc (0 : ℝ) 1, g c ≤ lowerEnv b c := by
  intro c hc
  apply le_lowerEnv hb hc
  intro x hx
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hc.1.trans hx.1, hx.2⟩
  exact (hg hc hx' hx.1).trans (hgb x hx')

/-- The nonmonotone profile in the uniform procurement example. -/
def foldedProcurementProfile (c : ℝ) : ℝ := max c (1 - c)

theorem foldedProcurementProfile_continuous : Continuous foldedProcurementProfile := by
  unfold foldedProcurementProfile
  fun_prop

theorem foldedProcurementProfile_bounds {c : ℝ} (hc : c ∈ Icc 0 1) :
    c ≤ foldedProcurementProfile c ∧ foldedProcurementProfile c ≤ 1 :=
  ⟨le_max_left _ _, max_le hc.2 (by linarith [hc.1])⟩

/-- A level set contains at most the two displayed types, so no interval pools. -/
theorem foldedProcurementProfile_fiber {c z : ℝ} (h : foldedProcurementProfile c = z) :
    c = z ∨ c = 1 - z := by
  unfold foldedProcurementProfile at h
  rcases le_total c (1 - c) with hc | hc
  · rw [max_eq_right hc] at h
    right
    linarith
  · exact Or.inl (h ▸ max_eq_left hc).symm

theorem foldedProcurementProfile_lowerEnv {c : ℝ} (hc : c ∈ Icc 0 1) :
    lowerEnv foldedProcurementProfile c = max (1 / 2) c := by
  let x := max (1 / 2) c
  have hx : x ∈ Icc c 1 := ⟨le_max_right _ _, max_le (by norm_num) hc.2⟩
  have h₁ : foldedProcurementProfile x = x := by
    have hl : (1 / 2 : ℝ) ≤ x := le_max_left _ _
    exact max_eq_left (by linarith)
  apply le_antisymm ((lowerEnv_le foldedProcurementProfile_continuous.continuousOn hc hx).trans_eq h₁)
  apply le_lowerEnv foldedProcurementProfile_continuous.continuousOn hc
  intro s hs
  have hd : (1 / 2 : ℝ) ≤ foldedProcurementProfile s := by
    unfold foldedProcurementProfile
    linarith [le_max_left s (1-s), le_max_right s (1-s)]
  exact max_le hd (hs.1.trans (le_max_left _ _))

/-- For an interior bid above the fold, the winning set is the union of the two
end intervals. This models a procurement win against a single uniform rival. -/
theorem foldedProcurementProfile_winningSet {z : ℝ} (hz : z ∈ Ioo (1 / 2 : ℝ) 1) :
    Icc 0 1 ∩ {s | z < foldedProcurementProfile s} = Ico 0 (1 - z) ∪ Ioc z 1 := by
  ext s
  change (0 ≤ s ∧ s ≤ 1) ∧ z < max s (1 - s) ↔
    (0 ≤ s ∧ s < 1-z) ∨ (z < s ∧ s ≤ 1)
  rw [lt_max_iff]
  constructor
  · rintro ⟨⟨hs₀, hs₁⟩, hs | hs⟩
    · exact Or.inr ⟨hs, hs₁⟩
    · exact Or.inl ⟨hs₀, by linarith⟩
  · rintro (⟨hs₀, hs₁⟩ | ⟨hs₀, hs₁⟩)
    · exact ⟨⟨hs₀, by linarith [hz.1]⟩, Or.inr (by linarith)⟩
    · exact ⟨⟨by linarith [hz.1], hs₁⟩, Or.inl hs₀⟩

theorem foldedProcurementProfile_winProb {z : ℝ} (hz : z ∈ Ioo (1 / 2 : ℝ) 1) :
    (volume (Icc 0 1 ∩ {s | z < foldedProcurementProfile s})).toReal = 2 * (1 - z) := by
  rw [foldedProcurementProfile_winningSet hz, measure_union _ measurableSet_Ioc,
    Real.volume_Ico, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_add (by linarith [hz.2])
    (by linarith [hz.2]), ENNReal.toReal_ofReal (by linarith [hz.2])]
  · ring
  · refine disjoint_left.2 (fun x hx hy ↦ ?_)
    linarith [hx.2, hy.1, hz.1]

/-- The true payoff derivative is finite at the bid used by type `1/4`. -/
theorem foldedProcurementProfile_payoff_deriv {c z : ℝ} (hz : z ∈ Ioo (1 / 2 : ℝ) 1) :
    HasDerivAt (fun y ↦ (y - c) * (volume (Icc 0 1 ∩ {s | y < foldedProcurementProfile s})).toReal)
      (2 * (1 - 2 * z + c)) z := by
  refine ((((hasDerivAt_id z).sub_const c).mul
    (((hasDerivAt_id z).const_sub 1).const_mul 2)).congr_deriv (by simp only [id_eq]; ring)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy
  rw [foldedProcurementProfile_winProb hy]
  rfl

theorem foldedProcurementProfile_quarter :
    foldedProcurementProfile (1 / 4) = 3 / 4 ∧
      lowerEnv foldedProcurementProfile (1 / 4) = 1 / 2 ∧
      HasDerivAt (fun y ↦ (y - 1 / 4) *
        (volume (Icc 0 1 ∩ {s | y < foldedProcurementProfile s})).toReal) (-1 / 2)
        (foldedProcurementProfile (1 / 4)) := by
  have hb : foldedProcurementProfile (1 / 4) = 3 / 4 := by
    unfold foldedProcurementProfile
    rw [max_eq_right (by norm_num)]
    norm_num
  refine ⟨hb, ?_, ?_⟩
  · rw [foldedProcurementProfile_lowerEnv (by constructor <;> norm_num), max_eq_left (by norm_num)]
  · rw [hb]
    convert foldedProcurementProfile_payoff_deriv (c := 1 / 4) (z := 3 / 4)
      (by constructor <;> norm_num) using 1
    norm_num

/-- The viscosity solution selected by the scheme has right initial trace `1/2`
at this type, whereas the unadjusted action is `3/4`. -/
theorem foldedProcurementProfile_initial_trace {β : ℝ → ℝ → ℝ}
    (hβ : duopolyGame.IsMetricSolution (fun _ _ ↦ 1) (lowerEnv foldedProcurementProfile) β) :
    Tendsto (fun t ↦ β t (1 / 4)) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) := by
  have hq : (1 / 4 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have hc : ContinuousOn (fun t ↦ β t (1 / 4)) (Icc 0 1) :=
    ((hβ.2 1 zero_le_one).1.comp (f := fun t : ℝ ↦ (t, 1 / 4)) (by fun_prop)
      (fun t ht ↦ ⟨ht, hq⟩))
  have hinit := (hβ.1 _ hq).trans foldedProcurementProfile_quarter.2.1
  have h := (hc 0 ⟨le_rfl, zero_le_one⟩).tendsto
  rw [hinit] at h
  have hn : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hev := hn.mono (fun _ ht ↦ Ioo_subset_Icc_self ht)
  exact h.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hev))

end MobiusPricingGames
