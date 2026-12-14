/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.Transport.Primitives
import MobiusPricingGames.Foundations.Transport.Viscosity

/-!
# The first-price auction as an instance of the transport–damping class
-/

namespace MobiusPricingGames.Foundations

open Set MeasureTheory

/-! ### The extended density and the coefficients -/

/-- The density extended constantly outside `[0,1]`; continuous on `ℝ`. -/
noncomputable def extDensity (f : ℝ → ℝ) (c : ℝ) : ℝ := f (costClamp c)

/-- The auction weight `A = (1 − F)^(n−1)` built from the extended density. -/
noncomputable def auctionA (f : ℝ → ℝ) (n : ℕ) (c : ℝ) : ℝ := primitiveA (extDensity f) n c

/-- The auction rate `B = (n−1)(1 − F)^(n−2) f = −A′` built from the extended density. -/
noncomputable def auctionB (f : ℝ → ℝ) (n : ℕ) (c : ℝ) : ℝ := primitiveB (extDensity f) n c

/-- The loss probability `X = 1 − A`; `X′ = B`. -/
noncomputable def auctionX (f : ℝ → ℝ) (n : ℕ) (c : ℝ) : ℝ := 1 - auctionA f n c

/-- The symmetric equilibrium `β* = c + (∫_c^1 A)/A(c)` of the auction. -/
noncomputable def auctionEq (f : ℝ → ℝ) (n : ℕ) (c : ℝ) : ℝ :=
  generalEquilibrium (auctionA f n) c

variable {f : ℝ → ℝ} {fm fp : ℝ} {n : ℕ}

/-- `costClamp` is continuous. -/
theorem continuous_costClamp : Continuous costClamp := by
  unfold costClamp
  fun_prop

/-- The extended density is continuous on `ℝ`. -/
theorem continuous_extDensity (hf : ContinuousOn f (Icc 0 1)) : Continuous (extDensity f) :=
  hf.comp_continuous continuous_costClamp costClamp_mem

theorem extDensity_eq {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : extDensity f c = f c := by
  rw [extDensity, costClamp_eq_self hc]

/-- The density bounds hold for the extension on all of `ℝ`. -/
theorem extDensity_mem_Icc (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c)
    (hhi : ∀ c ∈ Icc (0 : ℝ) 1, f c ≤ fp) (c : ℝ) :
    fm ≤ extDensity f c ∧ extDensity f c ≤ fp :=
  ⟨hlo _ (costClamp_mem c), hhi _ (costClamp_mem c)⟩

/-- The survival function only sees `[0,1]`. -/
theorem costSurvival_extDensity {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    costSurvival (extDensity f) c = costSurvival f c := by
  have h : EqOn (extDensity f) f (uIcc 0 c) := fun x hx ↦ by
    rw [uIcc_of_le hc.1] at hx
    exact extDensity_eq ⟨hx.1, hx.2.trans hc.2⟩
  rw [costSurvival, costSurvival, intervalIntegral.integral_congr h]

theorem integral_extDensity (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) :
    ∫ x in (0 : ℝ)..1, extDensity f x = 1 := by
  have h : EqOn (extDensity f) f (uIcc 0 1) := fun x hx ↦ by
    rw [uIcc_of_le zero_le_one] at hx
    exact extDensity_eq hx
  rw [intervalIntegral.integral_congr h, hF1]

theorem auctionA_eq_primitiveA {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    auctionA f n c = primitiveA f n c := by
  rw [auctionA, primitiveA, primitiveA, costSurvival_extDensity hc]

theorem auctionB_eq_primitiveB {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    auctionB f n c = primitiveB f n c := by
  rw [auctionB, primitiveB, primitiveB, costSurvival_extDensity hc, extDensity_eq hc]

/-! ### Two-sided derivatives everywhere -/

/-- `S′ = −f̃` at every `c : ℝ` for the extended density `f̃`. -/
theorem costSurvival_extDensity_hasDerivAt (hf : ContinuousOn f (Icc 0 1)) (c : ℝ) :
    HasDerivAt (costSurvival (extDensity f)) (-extDensity f c) c :=
  ((continuous_extDensity hf).integral_hasStrictDerivAt 0 c).hasDerivAt.const_sub 1

/-- **`A′ = −B` at every `c : ℝ`.** -/
theorem auctionA_hasDerivAt (hn : 1 ≤ n) (hf : ContinuousOn f (Icc 0 1)) (c : ℝ) :
    HasDerivAt (auctionA f n) (-auctionB f n c) c := by
  have h := (costSurvival_extDensity_hasDerivAt hf c).pow (n - 1)
  have hsub : n - 1 - 1 = n - 2 := by omega
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by push_cast [Nat.cast_sub hn]; ring
  have hB : -auctionB f n c =
      ((n - 1 : ℕ) : ℝ) * costSurvival (extDensity f) c ^ (n - 1 - 1) * -extDensity f c := by
    simp only [auctionB, primitiveB, hsub, hcast]
    ring
  rw [hB]
  exact h

/-- **`X′ = B` at every `c : ℝ`.** -/
theorem auctionX_hasDerivAt (hn : 1 ≤ n) (hf : ContinuousOn f (Icc 0 1)) (c : ℝ) :
    HasDerivAt (auctionX f n) (auctionB f n c) c := by
  have h := (auctionA_hasDerivAt hn hf c).const_sub 1
  rw [neg_neg] at h
  exact h

theorem auctionA_continuous (hn : 1 ≤ n) (hf : ContinuousOn f (Icc 0 1)) :
    Continuous (auctionA f n) :=
  continuous_iff_continuousAt.2 fun c ↦ (auctionA_hasDerivAt hn hf c).continuousAt

theorem auctionX_continuous (hn : 1 ≤ n) (hf : ContinuousOn f (Icc 0 1)) :
    Continuous (auctionX f n) :=
  continuous_iff_continuousAt.2 fun c ↦ (auctionX_hasDerivAt hn hf c).continuousAt

/-! ### Values and signs -/

/-- `S ≤ 1` on `[0,1]`. -/
theorem costSurvival_le_one (hfm : 0 < fm) (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) : costSurvival f c ≤ 1 := by
  have h : 0 ≤ ∫ x in (0 : ℝ)..c, f x :=
    intervalIntegral.integral_nonneg hc.1 fun x hx ↦
      hfm.le.trans (hlo x ⟨hx.1, hx.2.trans hc.2⟩)
  rw [costSurvival]
  linarith

theorem auctionA_pos (hf : ContinuousOn f (Icc 0 1)) (hF1 : ∫ x in (0 : ℝ)..1, f x = 1)
    (hfm : 0 < fm) (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c) {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) :
    0 < auctionA f n c := by
  rw [auctionA_eq_primitiveA (Ico_subset_Icc_self hc)]
  exact primitiveA_pos hf hF1 hfm hlo hc

theorem auctionA_nonneg (hf : ContinuousOn f (Icc 0 1)) (hF1 : ∫ x in (0 : ℝ)..1, f x = 1)
    (hfm : 0 < fm) (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    0 ≤ auctionA f n c := by
  rw [auctionA_eq_primitiveA hc, primitiveA]
  exact pow_nonneg (costSurvival_nonneg hf hF1 hfm hlo hc) _

/-- **`B ≤ p fp` on `[0,1]`** (so `B_max ≤ p fp`), from `0 ≤ S ≤ 1`. -/
theorem auctionB_le (hn : 1 ≤ n) (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hfm : 0 < fm) (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c)
    (hhi : ∀ c ∈ Icc (0 : ℝ) 1, f c ≤ fp) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    auctionB f n c ≤ ((n : ℝ) - 1) * fp := by
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hn)
  have hS0 := costSurvival_nonneg hf hF1 hfm hlo hc
  have hS1 : costSurvival f c ^ (n - 2) ≤ 1 :=
    pow_le_one₀ hS0 (costSurvival_le_one hfm hlo hc)
  rw [auctionB_eq_primitiveB hc, primitiveB]
  calc ((n : ℝ) - 1) * costSurvival f c ^ (n - 2) * f c
      ≤ ((n : ℝ) - 1) * 1 * fp :=
        mul_le_mul (mul_le_mul_of_nonneg_left hS1 hn1) (hhi c hc)
          (hfm.le.trans (hlo c hc)) (mul_nonneg hn1 zero_le_one)
    _ = ((n : ℝ) - 1) * fp := by ring

/-- `fm ≤ fp` (evaluate the density bounds at `0`). -/
theorem fm_le_fp_of_bounds (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c)
    (hhi : ∀ c ∈ Icc (0 : ℝ) 1, f c ≤ fp) : fm ≤ fp :=
  (hlo 0 (left_mem_Icc.2 zero_le_one)).trans (hhi 0 (left_mem_Icc.2 zero_le_one))

/-- The damping bound `B̄ = p fp` is positive. -/
theorem auction_Bbar_pos (hn : 2 ≤ n) (hfm : 0 < fm) (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c)
    (hhi : ∀ c ∈ Icc (0 : ℝ) 1, f c ≤ fp) : 0 < ((n : ℝ) - 1) * fp := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_pos (by linarith) (hfm.trans_le (fm_le_fp_of_bounds hlo hhi))

/-! ### Growth bounds -/

/-- **`fm^p (1−c)^p ≤ A`** on `[0,1]`. -/
theorem auctionA_lower (hf : ContinuousOn f (Icc 0 1)) (hF1 : ∫ x in (0 : ℝ)..1, f x = 1)
    (hfm : 0 < fm) (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    fm ^ (n - 1) * (1 - c) ^ (n - 1) ≤ auctionA f n c := by
  rw [auctionA_eq_primitiveA hc]
  exact primitiveA_lower hf hF1 hfm hlo hc

/-- **`A ≤ fp^p (1−c)^p`** on `[0,1]`. -/
theorem auctionA_upper (hf : ContinuousOn f (Icc 0 1)) (hF1 : ∫ x in (0 : ℝ)..1, f x = 1)
    (hfm : 0 < fm) (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c) (hhi : ∀ c ∈ Icc (0 : ℝ) 1, f c ≤ fp)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    auctionA f n c ≤ fp ^ (n - 1) * (1 - c) ^ (n - 1) := by
  rw [auctionA_eq_primitiveA hc]
  exact primitiveA_upper hf hF1 hfm hlo hhi hc

/-- **`B ≤ p fp^p (1−c)^(p−1)`** on `[0,1]`. -/
theorem auctionB_upper (hn : 2 ≤ n) (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hfm : 0 < fm) (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c)
    (hhi : ∀ c ∈ Icc (0 : ℝ) 1, f c ≤ fp) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    auctionB f n c ≤ ((n : ℝ) - 1) * fp ^ (n - 1) * (1 - c) ^ (n - 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  have hn1 : (0 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
  have hfp : 0 ≤ fp := hfm.le.trans (fm_le_fp_of_bounds hlo hhi)
  have hS0 := costSurvival_nonneg hf hF1 hfm hlo hc
  have h1 : costSurvival f c ^ j ≤ (fp * (1 - c)) ^ j :=
    pow_le_pow_left₀ hS0 (costSurvival_upper hf hF1 hhi hc) _
  have h2 : costSurvival f c ^ j * f c ≤ (fp * (1 - c)) ^ j * fp :=
    mul_le_mul h1 (hhi c hc) (hfm.le.trans (hlo c hc))
      (pow_nonneg (mul_nonneg hfp (sub_nonneg.2 hc.2)) _)
  rw [mul_pow] at h2
  rw [auctionB_eq_primitiveB hc, primitiveB, show j + 2 - 2 = j by omega,
    show j + 2 - 1 = j + 1 by omega]
  calc (((j + 2 : ℕ) : ℝ) - 1) * costSurvival f c ^ j * f c
      = (((j + 2 : ℕ) : ℝ) - 1) * (costSurvival f c ^ j * f c) := by ring
    _ ≤ (((j + 2 : ℕ) : ℝ) - 1) * (fp ^ j * (1 - c) ^ j * fp) :=
        mul_le_mul_of_nonneg_left h2 hn1
    _ = (((j + 2 : ℕ) : ℝ) - 1) * fp ^ (j + 1) * (1 - c) ^ j := by ring

/-- **`A + B (1−c) ≤ (1+p) fp^p (1−c)^p`** on `[0,1]` (here `1 + p = n`). -/
theorem auctionAB_upper (hn : 2 ≤ n) (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hfm : 0 < fm) (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c)
    (hhi : ∀ c ∈ Icc (0 : ℝ) 1, f c ≤ fp) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    auctionA f n c + auctionB f n c * (1 - c) ≤ (n : ℝ) * fp ^ (n - 1) * (1 - c) ^ (n - 1) := by
  have hA := auctionA_upper (n := n) hf hF1 hfm hlo hhi hc
  have hB := mul_le_mul_of_nonneg_right (auctionB_upper hn hf hF1 hfm hlo hhi hc)
    (sub_nonneg.2 hc.2)
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  rw [show j + 2 - 2 = j by omega] at hB
  rw [show j + 2 - 1 = j + 1 by omega] at hA hB ⊢
  calc auctionA f (j + 2) c + auctionB f (j + 2) c * (1 - c)
      ≤ fp ^ (j + 1) * (1 - c) ^ (j + 1) +
          (((j + 2 : ℕ) : ℝ) - 1) * fp ^ (j + 1) * (1 - c) ^ j * (1 - c) := add_le_add hA hB
    _ = ((j + 2 : ℕ) : ℝ) * fp ^ (j + 1) * (1 - c) ^ (j + 1) := by ring

/-! ### Mean-value helpers -/

/-- An upper derivative bound on `(a,b)` bounds the chord over `[a,b]`. -/
private theorem sub_le_mul_of_hasDerivAt {g g' : ℝ → ℝ} {C a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hle : ∀ x ∈ Ioo a b, g' x ≤ C) : g b - g a ≤ C * (b - a) := by
  refine (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hg ?_ ?_ a (left_mem_Icc.2 hab)
    b (right_mem_Icc.2 hab) hab
  · intro x hx
    rw [interior_Icc] at hx
    exact (hd x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hd x hx).deriv]
    exact hle x hx

/-! ### The class hypotheses of the transport–damping class (`α = 1`, `μ = id`, `κ = 1/(p fp)`) -/

/-- **The `X`-chords are at most `B̄ = p fp`:** `X c − X c' ≤ p fp (c − c')` for
`0 ≤ c' ≤ c ≤ 1`. -/
theorem auctionX_sub_le (hn : 1 ≤ n) (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hfm : 0 < fm) (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c)
    (hhi : ∀ c ∈ Icc (0 : ℝ) 1, f c ≤ fp) {c' c : ℝ} (h0 : 0 ≤ c') (hcc : c' ≤ c)
    (h1 : c ≤ 1) :
    auctionX f n c - auctionX f n c' ≤ ((n : ℝ) - 1) * fp * (c - c') :=
  sub_le_mul_of_hasDerivAt hcc (auctionX_continuous hn hf).continuousOn
    (fun x _ ↦ auctionX_hasDerivAt hn hf x)
    (fun _ hx ↦ auctionB_le hn hf hF1 hfm hlo hhi ⟨h0.trans hx.1.le, hx.2.le.trans h1⟩)

/-! ### The equilibrium -/

/-- `β*` is continuous on `[0,1]`, including the degenerate point `c = 1`. -/
theorem auctionEq_continuousOn (hn : 2 ≤ n) (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hfm : 0 < fm) (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c)
    (hhi : ∀ c ∈ Icc (0 : ℝ) 1, f c ≤ fp) :
    ContinuousOn (auctionEq f n) (Icc 0 1) := by
  have hrpow : ∀ s : ℝ, (1 - s) ^ ((n - 1 : ℕ) : ℝ) = (1 - s) ^ (n - 1) :=
    fun s ↦ Real.rpow_natCast _ _
  exact generalEquilibrium_continuousOn (fm := fm ^ (n - 1)) (fp := fp ^ (n - 1))
    (p := ((n - 1 : ℕ) : ℝ)) (pow_pos hfm _) (Nat.cast_nonneg _)
    (auctionA_continuous (by omega) hf).continuousOn
    (fun s hs ↦ by rw [hrpow]; exact auctionA_lower hf hF1 hfm hlo hs)
    (fun s hs ↦ by rw [hrpow]; exact auctionA_upper hf hF1 hfm hlo hhi hs)

/-- `β*(1) = 1`. -/
@[simp] theorem auctionEq_one : auctionEq f n 1 = 1 := generalEquilibrium_at_one _

/-- **Bids above cost:** `c ≤ β*(c)` on `[0,1]`. -/
theorem le_auctionEq (hf : ContinuousOn f (Icc 0 1)) (hF1 : ∫ x in (0 : ℝ)..1, f x = 1)
    (hfm : 0 < fm) (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    c ≤ auctionEq f n c := by
  rcases hc.2.eq_or_lt with h1 | h1
  · rw [h1, auctionEq_one]
  · exact le_generalEquilibrium hc.2 (auctionA_pos hf hF1 hfm hlo ⟨hc.1, h1⟩)
      fun s hs ↦ auctionA_nonneg hf hF1 hfm hlo ⟨hc.1.trans hs.1, hs.2⟩

/-- `β*′ = B ∫_c^1 A / A²` at every `c ∈ [0,1)` (two-sided, also at `c = 0`). -/
theorem auctionEq_hasDerivAt (hn : 2 ≤ n) (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hfm : 0 < fm) (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c)
    {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) :
    HasDerivAt (auctionEq f n) (generalEquilibriumSlope (auctionA f n) (auctionB f n) c) c :=
  generalEquilibrium_hasDerivAt _ _ (auctionA_continuous (by omega) hf)
    (auctionA_pos hf hF1 hfm hlo hc).ne' (auctionA_hasDerivAt (by omega) hf c)

/-- **The equilibrium identity** `A β*′ = B (β* − c)` on `[0,1)`. -/
theorem auctionEq_identity (hf : ContinuousOn f (Icc 0 1)) (hF1 : ∫ x in (0 : ℝ)..1, f x = 1)
    (hfm : 0 < fm) (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c) {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) :
    auctionA f n c * generalEquilibriumSlope (auctionA f n) (auctionB f n) c =
      auctionB f n c * (auctionEq f n c - c) :=
  generalEquilibrium_identity (auctionA f n) (auctionB f n) (auctionA_pos hf hF1 hfm hlo hc).ne'

/-! ### Slope bounds -/

/-! ### Floor compatibility -/

/-! ### Initial data: from bi-Lipschitz chords to the weighted chord bounds -/

/-! ### Non-vacuity: the uniform density -/

end MobiusPricingGames.Foundations
