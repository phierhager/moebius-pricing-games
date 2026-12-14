/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib

/-!
# Well-posedness for every cost distribution with a bounded density (quantile coordinates)
-/

namespace MobiusPricingGames.Foundations

open Set Filter Topology

/-! ### The universal coefficients -/

section Coefficients

/-- **Loss weight in quantile coordinates**: `A(q) = (1 − q)^p`. -/
noncomputable def quantA (p : ℕ) (q : ℝ) : ℝ := (1 - q) ^ p

/-- **Damping in quantile coordinates**: `B(q) = p (1 − q)^(p − 1)`. -/
noncomputable def quantB (p : ℕ) (q : ℝ) : ℝ := p * (1 - q) ^ (p - 1)

/-- **Loss probability in quantile coordinates**: `X(q) = 1 − (1 − q)^p`, so `X' = B`. -/
noncomputable def quantX (p : ℕ) (q : ℝ) : ℝ := 1 - (1 - q) ^ p

variable {p : ℕ}

/-- `X' = B` everywhere. -/
theorem hasDerivAt_quantX (p : ℕ) (q : ℝ) : HasDerivAt (quantX p) (quantB p q) q := by
  have h := ((hasDerivAt_id q).const_sub 1).pow p
  refine (h.const_sub 1).congr_deriv ?_
  simp only [quantB, id]
  ring

theorem continuous_quantB (p : ℕ) : Continuous (quantB p) := by
  unfold quantB
  fun_prop

/-- The top value `X(1) = 1`. -/
theorem quantX_one (hp : 1 ≤ p) : quantX p 1 = 1 := by
  unfold quantX
  rw [sub_self, zero_pow (by omega), sub_zero]

/-- **Top form of (i)**: `A(q) = X(1) − X(q)`. -/
theorem quantA_eq_top (hp : 1 ≤ p) (q : ℝ) : quantA p q = quantX p 1 - quantX p q := by
  rw [quantX_one hp]
  unfold quantA quantX
  ring

end Coefficients

/-! ### Floor transfer, stability and uniqueness -/

/-! ### Global well-posedness -/

/-! ### The quantile function of a distribution function with a bounded density -/

section Quantile

/-- **The cost quantile function** `F⁻¹` of a distribution function `F` on `[0,1]`: the inverse
of `F` on `[0,1]` (`Function.invFunOn`, classical choice; junk outside `F '' [0,1]`). -/
noncomputable def costQuantile (F : ℝ → ℝ) : ℝ → ℝ :=
  Function.invFunOn F (Icc 0 1)

variable {F : ℝ → ℝ} {fp : ℝ}

/-- A distribution function on `[0,1]` with `F(c) − F(c′) ≤ fp (c − c′)` has `fp ≥ 1`. -/
theorem one_le_of_cdf_lipschitz (hF0 : F 0 = 0) (hF1 : F 1 = 1)
    (hFlip : ∀ c' c : ℝ, 0 ≤ c' → c' ≤ c → c ≤ 1 → F c - F c' ≤ fp * (c - c')) : 1 ≤ fp := by
  have h := hFlip 0 1 le_rfl zero_le_one le_rfl
  rw [hF0, hF1] at h
  linarith

/-- A non-decreasing `F` with `F(c) − F(c′) ≤ fp (c − c′)` on `[0,1]` is `fp`-Lipschitz there,
in particular continuous. -/
theorem continuousOn_of_cdf_lipschitz (hF : MonotoneOn F (Icc 0 1)) (hfp : 0 < fp)
    (hFlip : ∀ c' c : ℝ, 0 ≤ c' → c' ≤ c → c ≤ 1 → F c - F c' ≤ fp * (c - c')) :
    ContinuousOn F (Icc 0 1) := by
  have habs : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |F x - F y| ≤ fp * |x - y| := by
    intro x hx y hy
    rcases le_total x y with hxy | hxy
    · rw [abs_of_nonpos (sub_nonpos.mpr (hF hx hy hxy)), abs_of_nonpos (sub_nonpos.mpr hxy)]
      linarith [hFlip x y hx.1 hxy hy.2]
    · rw [abs_of_nonneg (sub_nonneg.mpr (hF hy hx hxy)), abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hFlip y x hy.1 hxy hx.2
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  refine ⟨ε / fp, div_pos hε hfp, fun a ha hab ↦ ?_⟩
  rw [Real.dist_eq] at hab ⊢
  calc |F a - F b| ≤ fp * |a - b| := habs a ha b hb
    _ < fp * (ε / fp) := mul_lt_mul_of_pos_left hab hfp
    _ = ε := by field_simp

/-- A non-decreasing `F` on `[0,1]` with `F(0) = 0`, `F(1) = 1` maps `[0,1]` into `[0,1]`. -/
theorem cdf_mem_Icc (hF : MonotoneOn F (Icc 0 1)) (hF0 : F 0 = 0) (hF1 : F 1 = 1) :
    ∀ c ∈ Icc (0:ℝ) 1, F c ∈ Icc (0:ℝ) 1 := by
  intro c hc
  have h0 := hF ⟨le_rfl, zero_le_one⟩ hc hc.1
  have h1 := hF hc ⟨zero_le_one, le_rfl⟩ hc.2
  rw [hF0] at h0
  rw [hF1] at h1
  exact ⟨h0, h1⟩

/-- **Properties of the cost quantile function.**  Let `F` be strictly increasing on `[0,1]`
with `F(0) = 0`, `F(1) = 1` and `F(c) − F(c′) ≤ fp (c − c′)` for `0 ≤ c′ ≤ c ≤ 1` (density
bounded by `fp`).  Then `μ = costQuantile F` maps `[0,1]` into `[0,1]`, inverts `F` on both
sides there, is continuous on `[0,1]` (a monotone map of `[0,1]` onto `[0,1]`), and rises at
rate `≥ 1/fp`: `μ(q) − μ(q′) ≥ (q − q′)/fp`.  (Continuity of `F` is not assumed: it follows
from the one-sided Lipschitz bound.) -/
theorem costQuantile_spec (hF : StrictMonoOn F (Icc 0 1)) (hF0 : F 0 = 0) (hF1 : F 1 = 1)
    (hFlip : ∀ c' c : ℝ, 0 ≤ c' → c' ≤ c → c ≤ 1 → F c - F c' ≤ fp * (c - c')) :
    ContinuousOn (costQuantile F) (Icc 0 1) ∧
      (∀ q ∈ Icc (0:ℝ) 1, F (costQuantile F q) = q) ∧
      (∀ c ∈ Icc (0:ℝ) 1, costQuantile F (F c) = c) ∧
      (∀ q ∈ Icc (0:ℝ) 1, costQuantile F q ∈ Icc (0:ℝ) 1) ∧
      ∀ q' q : ℝ, 0 ≤ q' → q' ≤ q → q ≤ 1 →
        (q - q') / fp ≤ costQuantile F q - costQuantile F q' := by
  set μ := costQuantile F with hμdef
  have hfp : 0 < fp := lt_of_lt_of_le one_pos (one_le_of_cdf_lipschitz hF0 hF1 hFlip)
  have hFc := continuousOn_of_cdf_lipschitz hF.monotoneOn hfp hFlip
  have hsurj : ∀ q ∈ Icc (0:ℝ) 1, ∃ c ∈ Icc (0:ℝ) 1, F c = q := by
    intro q hq
    have h := intermediate_value_Icc zero_le_one hFc
    rw [hF0, hF1] at h
    exact h hq
  have hmem : ∀ q ∈ Icc (0:ℝ) 1, μ q ∈ Icc (0:ℝ) 1 := fun q hq ↦
    Function.invFunOn_mem (hsurj q hq)
  have hright : ∀ q ∈ Icc (0:ℝ) 1, F (μ q) = q := fun q hq ↦
    Function.invFunOn_eq (hsurj q hq)
  have hleft : ∀ c ∈ Icc (0:ℝ) 1, μ (F c) = c := fun c hc ↦
    hF.injOn.leftInvOn_invFunOn hc
  have hFmem := cdf_mem_Icc hF.monotoneOn hF0 hF1
  have hmono : MonotoneOn μ (Icc 0 1) := by
    intro q' hq' q hq hle
    by_contra hlt
    rw [not_le] at hlt
    have h := hF (hmem q hq) (hmem q' hq') hlt
    rw [hright q hq, hright q' hq'] at h
    linarith
  have himg : μ '' Icc 0 1 = Icc 0 1 := by
    refine Subset.antisymm (fun _ ⟨q, hq, hμq⟩ ↦ hμq ▸ hmem q hq) fun c hc ↦ ?_
    exact ⟨F c, hFmem c hc, hleft c hc⟩
  have hμ0 : μ 0 = 0 := by
    have h := hleft 0 ⟨le_rfl, zero_le_one⟩
    rwa [hF0] at h
  have hμ1 : μ 1 = 1 := by
    have h := hleft 1 ⟨zero_le_one, le_rfl⟩
    rwa [hF1] at h
  -- one-sided continuity from monotonicity and surjectivity onto `[0,1]`
  have hR : ∀ a ∈ Icc (0:ℝ) 1, a < 1 → ContinuousWithinAt μ (Ici a) a := by
    intro a ha ha1
    have hμa : μ a < 1 := by
      rcases lt_or_eq_of_le (hmem a ha).2 with h | h
      · exact h
      · exfalso
        have := hright a ha
        rw [h, hF1] at this
        linarith
    refine continuousWithinAt_right_of_monotoneOn_of_image_mem_nhdsWithin hmono
      (Icc_mem_nhdsGE_of_mem ⟨ha.1, ha1⟩) ?_
    rw [himg]
    exact Icc_mem_nhdsGE_of_mem ⟨(hmem a ha).1, hμa⟩
  have hL : ∀ a ∈ Icc (0:ℝ) 1, 0 < a → ContinuousWithinAt μ (Iic a) a := by
    intro a ha ha0
    have hμa : 0 < μ a := by
      rcases lt_or_eq_of_le (hmem a ha).1 with h | h
      · exact h
      · exfalso
        have := hright a ha
        rw [← h, hF0] at this
        linarith
    refine continuousWithinAt_left_of_monotoneOn_of_image_mem_nhdsWithin hmono
      (Icc_mem_nhdsLE_of_mem ⟨ha0, ha.2⟩) ?_
    rw [himg]
    exact Icc_mem_nhdsLE_of_mem ⟨hμa, (hmem a ha).2⟩
  have hcont : ContinuousOn μ (Icc 0 1) := by
    intro a ha
    rcases eq_or_lt_of_le ha.1 with h0 | h0
    · subst h0
      exact (hR 0 ha zero_lt_one).mono fun x hx ↦ hx.1
    rcases eq_or_lt_of_le ha.2 with h1 | h1
    · subst h1
      exact (hL 1 ha zero_lt_one).mono fun x hx ↦ hx.2
    exact ((hL a ha h0).union (hR a ha h1)).mono fun x _ ↦ le_total x a
  refine ⟨hcont, hright, hleft, hmem, fun q' q h0 h h1 ↦ ?_⟩
  have hq' : q' ∈ Icc (0:ℝ) 1 := ⟨h0, h.trans h1⟩
  have hq : q ∈ Icc (0:ℝ) 1 := ⟨h0.trans h, h1⟩
  have hle := hmono hq' hq h
  have hlip := hFlip (μ q') (μ q) (hmem q' hq').1 hle (hmem q hq).2
  rw [hright q hq, hright q' hq'] at hlip
  rw [div_le_iff₀ hfp]
  linarith

end Quantile

/-! ### Well-posedness stated for the cost distribution -/

/-! ### Non-vacuity -/

end MobiusPricingGames.Foundations
