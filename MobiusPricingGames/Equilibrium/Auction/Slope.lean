/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.Floor.AuctionInstance

/-!
# The equilibrium slope of the first-price auction

Paper: Corollary 1.

`β*′(c) ≥ (n − 1) f₋ / (n f₊)` on `[0,1)`: with `S = 1 − F`,
`β*′ = (n−1) S^{n−2} f ∫_c^1 S^{n−1} / S^{2(n−1)}` and `∫_c^1 S^{n−1} ≥ ∫_c^1 S^{n−1} f / f₊
= S(c)^n / (n f₊)`.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set MeasureTheory

variable {f : ℝ → ℝ} {n : ℕ} {fm fp : ℝ}

theorem costSurvival_ext_one (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) :
    costSurvival (extDensity f) 1 = 0 := by
  rw [costSurvival, integral_extDensity hF1, sub_self]

/-- `∫_c^1 S^p f = S(c)^{p+1}/(p+1)` for the extended survival function. -/
theorem integral_survival_pow_mul (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (p : ℕ) (c : ℝ) :
    ∫ s in c..1, costSurvival (extDensity f) s ^ p * extDensity f s =
      costSurvival (extDensity f) c ^ (p + 1) / (p + 1) := by
  set S := costSurvival (extDensity f) with hS
  have hderiv : ∀ s ∈ uIcc c 1, HasDerivAt (fun s ↦ -(S s ^ (p + 1)) / (p + 1))
      (S s ^ p * extDensity f s) s := by
    intro s _
    have h := ((costSurvival_extDensity_hasDerivAt hf s).pow (p + 1)).neg.div_const
      ((p : ℝ) + 1)
    have hv : -(((p + 1 : ℕ) : ℝ) * S s ^ (p + 1 - 1) * -extDensity f s) / ((p : ℝ) + 1) =
        S s ^ p * extDensity f s := by
      rw [Nat.add_sub_cancel]
      have : ((p : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
    rw [hv] at h
    exact h
  have hint : IntervalIntegrable (fun s ↦ S s ^ p * extDensity f s) volume c 1 := by
    apply Continuous.intervalIntegrable
    have hSc : Continuous S := continuous_iff_continuousAt.mpr fun s ↦
      (costSurvival_extDensity_hasDerivAt hf s).continuousAt
    exact (hSc.pow p).mul (continuous_extDensity hf)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    show S 1 = 0 from costSurvival_ext_one hF1]
  have : ((p : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- **The equilibrium slope bound** `β*′ ≥ (n − 1) f₋ / (n f₊)` on `[0,1)`. -/
theorem auctionEq_slope_ge_sharp (hn : 2 ≤ n) (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hfm : 0 < fm) (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c)
    (hhi : ∀ c ∈ Icc (0 : ℝ) 1, f c ≤ fp) {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) :
    ((n : ℝ) - 1) * fm / (n * fp) ≤
      generalEquilibriumSlope (auctionA f n) (auctionB f n) c := by
  have hcI := Ico_subset_Icc_self hc
  have hfp : 0 < fp := hfm.trans_le ((hlo 0 ⟨le_rfl, zero_le_one⟩).trans
    (hhi 0 ⟨le_rfl, zero_le_one⟩))
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  set S := costSurvival (extDensity f) with hSdef
  have hSc : S c = costSurvival f c := costSurvival_extDensity hcI
  have hSpos : 0 < S c := by rw [hSc]; exact costSurvival_pos hf hF1 hfm hlo hc
  have hSnn : ∀ s ∈ Icc c 1, 0 ≤ S s := fun s hs ↦ by
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hc.1.trans hs.1, hs.2⟩
    rw [hSdef, costSurvival_extDensity hs']
    exact costSurvival_nonneg hf hF1 hfm hlo hs'
  have hfext : ∀ s, fm ≤ extDensity f s ∧ extDensity f s ≤ fp := fun s ↦
    extDensity_mem_Icc hlo hhi s
  have hA : ∀ s, auctionA f (j + 2) s = S s ^ (j + 1) := fun s ↦ by
    simp [auctionA, primitiveA, hSdef]
  have hB : auctionB f (j + 2) c = ((j : ℝ) + 1) * S c ^ j * extDensity f c := by
    simp only [auctionB, primitiveB, hSdef]
    push_cast
    ring_nf
  -- the integral bound
  have hI : S c ^ (j + 2) / (((j : ℝ) + 2) * fp) ≤ ∫ s in c..1, auctionA f (j + 2) s := by
    have hcomp : ∫ s in c..1, S s ^ (j + 1) * extDensity f s / fp ≤
        ∫ s in c..1, auctionA f (j + 2) s := by
      apply intervalIntegral.integral_mono_on hc.2.le
      · apply Continuous.intervalIntegrable
        have hSc' : Continuous S := continuous_iff_continuousAt.mpr fun s ↦
          (costSurvival_extDensity_hasDerivAt hf s).continuousAt
        exact ((hSc'.pow _).mul (continuous_extDensity hf)).div_const _
      · exact (auctionA_continuous (by omega) hf).intervalIntegrable _ _
      · intro s hs
        rw [hA s]
        have h1 := (hfext s).2
        have h2 : 0 ≤ S s ^ (j + 1) := pow_nonneg (hSnn s hs) _
        rw [div_le_iff₀ hfp]
        exact mul_le_mul_of_nonneg_left h1 h2
    have heq : ∫ s in c..1, S s ^ (j + 1) * extDensity f s / fp =
        S c ^ (j + 2) / (((j : ℝ) + 2) * fp) := by
      rw [intervalIntegral.integral_div, integral_survival_pow_mul hf hF1 (j + 1) c]
      push_cast
      field_simp
      ring
    linarith
  -- assemble
  unfold generalEquilibriumSlope
  rw [hB, hA c]
  set I := ∫ s in c..1, auctionA f (j + 2) s with hIdef
  have hfc : fm ≤ extDensity f c := (hfext c).1
  have hSj : 0 < S c ^ j := pow_pos hSpos j
  have hS2 : 0 < (S c ^ (j + 1)) ^ 2 := by positivity
  rw [le_div_iff₀ hS2]
  push_cast
  have hpow : (S c ^ (j + 1)) ^ 2 = S c ^ j * S c ^ (j + 2) := by ring
  rw [hpow]
  have hIpos : 0 ≤ I := le_trans (by positivity) hI
  -- (j+1) fm / ((j+2) fp) * (S^j S^(j+2)) ≤ (j+1) S^j f I
  have key : S c ^ (j + 2) ≤ ((j : ℝ) + 2) * fp * I := by
    rw [div_le_iff₀ (by positivity)] at hI
    linarith
  have hj : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have e1 : ((j : ℝ) + 2 - 1) = (j : ℝ) + 1 := by ring
  rw [e1]
  have h3 : ((j : ℝ) + 1) * fm * (S c ^ j * S c ^ (j + 2)) ≤
      ((j : ℝ) + 1) * fm * (S c ^ j * (((j : ℝ) + 2) * fp * I)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left key hSj.le
  have h4 : ((j : ℝ) + 1) * fm * (S c ^ j * (((j : ℝ) + 2) * fp * I)) ≤
      ((j : ℝ) + 1) * S c ^ j * extDensity f c * I * (((j : ℝ) + 2) * fp) := by
    have : ((j : ℝ) + 1) * fm * (S c ^ j * (((j : ℝ) + 2) * fp * I)) =
        ((j : ℝ) + 1) * S c ^ j * fm * I * (((j : ℝ) + 2) * fp) := by ring
    rw [this]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hIpos
    exact mul_le_mul_of_nonneg_left hfc (by positivity)
  exact h3.trans h4

end MobiusPricingGames
