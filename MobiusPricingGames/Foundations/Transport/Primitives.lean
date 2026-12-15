/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import MobiusPricingGames.Foundations.Transport.AuctionBayesNash

/-!
# Primitives of the transport–damping class

The rest of the development takes the win-probability weight `A` and its rate
`B = -A'` as abstract functions carrying the consequences of the primitive
assumptions as hypotheses.  This file derives those
consequences once, from the cost distribution itself.

## Setup

* `f : ℝ → ℝ` is a density, continuous on `[0,1]`, with `0 < fm ≤ f c ≤ fp` on
  `[0,1]`.
* `F c = ∫ x in 0..c, f x`, normalised by `F 1 = 1` (the hypothesis
  `∫ x in 0..1, f x = 1`).
* `S = 1 - F` (`costSurvival f`), and for `n ≥ 2` firms
  `A = S ^ (n-1)` (`primitiveA f n`), `B = (n-1) S ^ (n-2) f` (`primitiveB f n`).

## Main results

* `primitiveA_hasDerivWithinAt`: `A' = -B` within `[0,1]` at every point of
  `[0,1]` (one-sided at the endpoints).
* `primitiveA_zero`, `primitiveA_one`, `primitiveA_pos`: `A 0 = 1`, `A 1 = 0`,
  `A > 0` on `[0,1)`.
* `primitiveB_nonneg`, `primitiveB_pos`: `B ≥ 0` on `[0,1]`, `B > 0` on `[0,1)`.
* `costSurvival_lower`, `costSurvival_upper`: `fm (1-c) ≤ S c ≤ fp (1-c)`.
* `primitiveA_lower`, `primitiveA_upper`:
  `fm^(n-1) (1-c)^(n-1) ≤ A c ≤ fp^(n-1) (1-c)^(n-1)`.
* `primitives_bayesNash_existsUnique`: `generalEquilibrium_bayesNash_existsUnique`
  for this concrete `A`.
-/

namespace MobiusPricingGames.Foundations

open Set MeasureTheory Topology

section Primitives

/-- The survival function `S c = 1 - F c = 1 - ∫₀ᶜ f` of the cost distribution
with density `f`. -/
noncomputable def costSurvival (f : ℝ → ℝ) (c : ℝ) : ℝ :=
  1 - ∫ x in (0 : ℝ)..c, f x

/-- The win-probability weight `A = S ^ (n-1)`: the probability that all `n - 1`
rivals have costs above `c`. -/
noncomputable def primitiveA (f : ℝ → ℝ) (n : ℕ) (c : ℝ) : ℝ :=
  costSurvival f c ^ (n - 1)

/-- The rate `B = (n-1) S ^ (n-2) f`, which equals `-A'` (see
`primitiveA_hasDerivWithinAt`). -/
noncomputable def primitiveB (f : ℝ → ℝ) (n : ℕ) (c : ℝ) : ℝ :=
  ((n : ℝ) - 1) * costSurvival f c ^ (n - 2) * f c

variable {f : ℝ → ℝ} {fm fp : ℝ} {n : ℕ}

/-! ### Derivatives -/

/-- `S' = -f` within `[0,1]` at every point of `[0,1]`. -/
theorem costSurvival_hasDerivWithinAt (hf : ContinuousOn f (Icc 0 1)) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (costSurvival f) (-f c) (Icc 0 1) c := by
  have : Fact (c ∈ Icc (0 : ℝ) 1) := ⟨hc⟩
  have hint : IntervalIntegrable f volume 0 c :=
    (hf.mono (Icc_subset_Icc_right hc.2)).intervalIntegrable_of_Icc hc.1
  have hF : HasDerivWithinAt (fun u ↦ ∫ x in (0 : ℝ)..u, f x) (f c) (Icc 0 1) c :=
    intervalIntegral.integral_hasDerivWithinAt_right hint
      (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc c) (hf c hc)
  exact hF.const_sub 1

/-- `S` is continuous on `[0,1]`. -/
theorem costSurvival_continuousOn (hf : ContinuousOn f (Icc 0 1)) :
    ContinuousOn (costSurvival f) (Icc 0 1) :=
  fun _ hc ↦ (costSurvival_hasDerivWithinAt hf hc).continuousWithinAt

/-- **`A' = -B`** within `[0,1]` at every point of `[0,1]`. -/
theorem primitiveA_hasDerivWithinAt (hn : 1 ≤ n) (hf : ContinuousOn f (Icc 0 1)) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (primitiveA f n) (-primitiveB f n c) (Icc 0 1) c := by
  have h := (costSurvival_hasDerivWithinAt hf hc).pow (n - 1)
  have hsub : n - 1 - 1 = n - 2 := by omega
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by push_cast [Nat.cast_sub hn]; ring
  have hB : -primitiveB f n c = ((n - 1 : ℕ) : ℝ) * costSurvival f c ^ (n - 1 - 1) * -f c := by
    simp only [primitiveB, hsub, hcast]
    ring
  rw [hB]
  exact h

/-- `A` is continuous on `[0,1]`. -/
theorem primitiveA_continuousOn (hn : 1 ≤ n) (hf : ContinuousOn f (Icc 0 1)) :
    ContinuousOn (primitiveA f n) (Icc 0 1) :=
  fun _ hc ↦ (primitiveA_hasDerivWithinAt hn hf hc).continuousWithinAt

/-- `A' = -B` (two-sided) at every point of `(0,1)`. -/
theorem primitiveA_hasDerivAt (hn : 1 ≤ n) (hf : ContinuousOn f (Icc 0 1)) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (primitiveA f n) (-primitiveB f n c) c :=
  (primitiveA_hasDerivWithinAt hn hf (Ioo_subset_Icc_self hc)).hasDerivAt
    (Icc_mem_nhds hc.1 hc.2)

/-- `B` is continuous on `[0,1]`. -/
theorem primitiveB_continuousOn (hf : ContinuousOn f (Icc 0 1)) :
    ContinuousOn (primitiveB f n) (Icc 0 1) :=
  (continuousOn_const.mul ((costSurvival_continuousOn hf).pow _)).mul hf

/-! ### Bounds on the survival function -/

/-- `S c = ∫ₓ₌꜀¹ f` for `c ∈ [0,1]`, using `F 1 = 1`. -/
theorem costSurvival_eq_integral (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    costSurvival f c = ∫ x in c..1, f x := by
  have h := intervalIntegral.integral_interval_sub_left
    (hf.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    ((hf.mono (Icc_subset_Icc_right hc.2)).intervalIntegrable_of_Icc (μ := volume) hc.1)
  rw [hF1] at h
  exact h

/-- **`fm (1-c) ≤ S c`** on `[0,1]`. -/
theorem costSurvival_lower (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) : fm * (1 - c) ≤ costSurvival f c := by
  rw [costSurvival_eq_integral hf hF1 hc]
  have h := intervalIntegral.integral_mono_on (μ := volume) hc.2 intervalIntegrable_const
    ((hf.mono (Icc_subset_Icc_left hc.1)).intervalIntegrable_of_Icc hc.2)
    (fun x hx ↦ hlo x ⟨hc.1.trans hx.1, hx.2⟩)
  simpa [mul_comm] using h

/-- **`S c ≤ fp (1-c)`** on `[0,1]`. -/
theorem costSurvival_upper (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hhi : ∀ c ∈ Icc (0 : ℝ) 1, f c ≤ fp) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) : costSurvival f c ≤ fp * (1 - c) := by
  rw [costSurvival_eq_integral hf hF1 hc]
  have h := intervalIntegral.integral_mono_on (μ := volume) hc.2
    ((hf.mono (Icc_subset_Icc_left hc.1)).intervalIntegrable_of_Icc hc.2)
    intervalIntegrable_const (fun x hx ↦ hhi x ⟨hc.1.trans hx.1, hx.2⟩)
  simpa [mul_comm] using h

/-- `S ≥ 0` on `[0,1]`. -/
theorem costSurvival_nonneg (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hfm : 0 < fm) (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : 0 ≤ costSurvival f c :=
  (mul_nonneg hfm.le (sub_nonneg.2 hc.2)).trans (costSurvival_lower hf hF1 hlo hc)

/-- `S > 0` on `[0,1)`. -/
theorem costSurvival_pos (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hfm : 0 < fm) (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c)
    {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) : 0 < costSurvival f c :=
  (mul_pos hfm (sub_pos.2 hc.2)).trans_le
    (costSurvival_lower hf hF1 hlo (Ico_subset_Icc_self hc))

/-! ### Values and signs of `A` and `B` -/

/-- **`A 0 = 1`.** -/
theorem primitiveA_zero : primitiveA f n 0 = 1 := by
  simp [primitiveA, costSurvival]

/-- **`A 1 = 0`**, from `F 1 = 1`. -/
theorem primitiveA_one (hn : 2 ≤ n) (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) :
    primitiveA f n 1 = 0 := by
  rw [primitiveA, costSurvival, hF1, sub_self]
  exact zero_pow (by omega)

/-- **`A > 0` on `[0,1)`.** -/
theorem primitiveA_pos (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hfm : 0 < fm) (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c)
    {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) : 0 < primitiveA f n c :=
  pow_pos (costSurvival_pos hf hF1 hfm hlo hc) _

/-- **`B ≥ 0` on `[0,1]`.** -/
theorem primitiveB_nonneg (hn : 1 ≤ n) (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hfm : 0 < fm) (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : 0 ≤ primitiveB f n c := by
  have hn' : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hn)
  exact mul_nonneg (mul_nonneg hn' (pow_nonneg (costSurvival_nonneg hf hF1 hfm hlo hc) _))
    (hfm.le.trans (hlo c hc))

/-- **`B > 0` on `[0,1)`.** -/
theorem primitiveB_pos (hn : 2 ≤ n) (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hfm : 0 < fm) (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c)
    {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) : 0 < primitiveB f n c := by
  have hn' : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact mul_pos (mul_pos hn' (pow_pos (costSurvival_pos hf hF1 hfm hlo hc) _))
    (hfm.trans_le (hlo c (Ico_subset_Icc_self hc)))

/-! ### Power bounds on `A` -/

/-- **`fm^(n-1) (1-c)^(n-1) ≤ A c`** on `[0,1]`. -/
theorem primitiveA_lower (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hfm : 0 < fm) (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    fm ^ (n - 1) * (1 - c) ^ (n - 1) ≤ primitiveA f n c := by
  rw [← mul_pow, primitiveA]
  exact pow_le_pow_left₀ (mul_nonneg hfm.le (sub_nonneg.2 hc.2))
    (costSurvival_lower hf hF1 hlo hc) _

/-- **`A c ≤ fp^(n-1) (1-c)^(n-1)`** on `[0,1]`. -/
theorem primitiveA_upper (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hfm : 0 < fm) (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c)
    (hhi : ∀ c ∈ Icc (0 : ℝ) 1, f c ≤ fp) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    primitiveA f n c ≤ fp ^ (n - 1) * (1 - c) ^ (n - 1) := by
  rw [← mul_pow, primitiveA]
  exact pow_le_pow_left₀ (costSurvival_nonneg hf hF1 hfm hlo hc)
    (costSurvival_upper hf hF1 hhi hc) _

/-! ### Plugging into the Bayes–Nash API -/

/-- **Bayes–Nash equilibrium for the concrete primitives.**  Under the primitive
assumptions, `β* = generalEquilibrium A` with `A = (1 - F)^(n-1)` is
continuous, strictly increasing on `[0,1]`, differentiable on `(0,1)`, a
symmetric Bayes–Nash equilibrium, and the only one in that class.  The power
bounds are fed to `generalEquilibrium_bayesNash_existsUnique` with
`p = n - 1` as a real exponent. -/
theorem primitives_bayesNash_existsUnique (hn : 2 ≤ n) (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hfm : 0 < fm) (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c)
    (hhi : ∀ c ∈ Icc (0 : ℝ) 1, f c ≤ fp) :
    (ContinuousOn (generalEquilibrium (primitiveA f n)) (Icc 0 1) ∧
      StrictMonoOn (generalEquilibrium (primitiveA f n)) (Icc 0 1) ∧
      DifferentiableOn ℝ (generalEquilibrium (primitiveA f n)) (Ioo 0 1) ∧
      IsAuctionBayesNash (primitiveA f n) (generalEquilibrium (primitiveA f n))) ∧
    ∀ β : ℝ → ℝ, ContinuousOn β (Icc 0 1) → StrictMonoOn β (Icc 0 1) →
      DifferentiableOn ℝ β (Ioo 0 1) → IsAuctionBayesNash (primitiveA f n) β →
      EqOn β (generalEquilibrium (primitiveA f n)) (Icc 0 1) := by
  have hn1 : 1 ≤ n := by omega
  have hrpow : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) ^ ((n - 1 : ℕ) : ℝ) = (1 - s) ^ (n - 1) :=
    fun s _ ↦ Real.rpow_natCast _ _
  exact generalEquilibrium_bayesNash_existsUnique (fm := fm ^ (n - 1)) (fp := fp ^ (n - 1))
    (p := ((n - 1 : ℕ) : ℝ)) (B := primitiveB f n) (pow_pos hfm _) (Nat.cast_nonneg _)
    (primitiveA_continuousOn hn1 hf) (fun _ hx ↦ primitiveA_hasDerivAt hn1 hf hx)
    (primitiveA_one hn hF1)
    (fun _ hx ↦ primitiveB_pos hn hf hF1 hfm hlo (Ioo_subset_Ico_self hx))
    (fun s hs ↦ (hrpow s hs).symm ▸ primitiveA_lower hf hF1 hfm hlo hs)
    (fun s hs ↦ (hrpow s hs).symm ▸ primitiveA_upper hf hF1 hfm hlo hhi hs)

end Primitives

end MobiusPricingGames.Foundations
