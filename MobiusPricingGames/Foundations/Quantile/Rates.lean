/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import MobiusPricingGames.Foundations.Floor.AuctionInstance
import MobiusPricingGames.Foundations.Quantile.WellPosed

/-!
# Rates, sharpness and the monotone error in the quantile coordinate
-/

namespace MobiusPricingGames.Foundations

open Set Filter Topology MeasureTheory

/-! ### The equilibrium in the quantile coordinate -/

section Definitions

/-- **The equilibrium in the quantile coordinate**:
`b*(q) = (1/A(q)) ∫_q^1 B(s) μ(s) ds` for `q < 1` and `b*(1) = μ(1)`, the mean of the cost
quantile `μ` at the lowest rival quantile, given that it exceeds `q`.  (The cost clamp makes
the integrand continuous on `ℝ`; on `[0,1]` it changes nothing.) -/
noncomputable def quantEq (p : ℕ) (μ : ℝ → ℝ) (q : ℝ) : ℝ :=
  if q < 1 then (∫ s in q..1, quantB p s * μ (costClamp s)) / quantA p q else μ 1

/-- The slope `p (b* − μ)/(1 − q)` of the quantile equilibrium. -/
noncomputable def quantEqSlope (p : ℕ) (μ : ℝ → ℝ) (q : ℝ) : ℝ :=
  p * (quantEq p μ q - μ q) / (1 - q)

end Definitions

section Coefficients

variable {p : ℕ}

/-- `A > 0` below the top quantile. -/
theorem quantA_pos {q : ℝ} (hq : q < 1) : 0 < quantA p q :=
  pow_pos (by linarith) p

/-- `B ≥ 0` up to the top quantile. -/
theorem quantB_nonneg {q : ℝ} (hq : q ≤ 1) : 0 ≤ quantB p q := by
  unfold quantB
  have h1 : 0 ≤ 1 - q := by linarith
  positivity

/-- `A′ = −B` everywhere. -/
theorem hasDerivAt_quantA (p : ℕ) (q : ℝ) : HasDerivAt (quantA p) (-quantB p q) q := by
  have h : quantA p = fun x ↦ 1 - quantX p x := by
    funext x
    unfold quantA quantX
    ring
  rw [h]
  exact (hasDerivAt_quantX p q).const_sub 1

/-- `∫_q^1 B = A(q)`. -/
theorem integral_quantB (hp : 1 ≤ p) (q : ℝ) : ∫ s in q..1, quantB p s = quantA p q := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_quantX p x)
    ((continuous_quantB p).intervalIntegrable q 1), quantA_eq_top hp]

/-- `∫_q^1 B(s)(s − q) ds = A(q)(1 − q)/(p + 1)`, i.e. `(1 − q)^{p+1}/(p + 1)`. -/
theorem integral_quantB_mul_sub (hp : 1 ≤ p) (q : ℝ) :
    ∫ s in q..1, quantB p s * (s - q) = quantA p q * (1 - q) / ((p : ℝ) + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have hk : ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  have hderiv : ∀ x : ℝ, HasDerivAt
      (fun s : ℝ ↦ -(1 - s) ^ (k + 1) * (s - q) - (1 - s) ^ (k + 1 + 1) / (((k + 1 : ℕ) : ℝ) + 1))
      (quantB (k + 1) x * (x - q)) x := by
    intro x
    have h1 := ((hasDerivAt_id x).const_sub 1).pow (k + 1)
    have h2 := ((hasDerivAt_id x).const_sub 1).pow (k + 1 + 1)
    have h3 := (h1.neg.mul ((hasDerivAt_id x).sub_const q)).sub
      (h2.div_const (((k + 1 : ℕ) : ℝ) + 1))
    refine h3.congr_deriv ?_
    unfold quantB
    simp only [id, Nat.add_sub_cancel, Pi.neg_apply, Pi.pow_apply]
    field_simp
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
    (((continuous_quantB (k + 1)).mul (continuous_id.sub continuous_const)).intervalIntegrable
      q 1)]
  unfold quantA
  field_simp
  ring

end Coefficients

/-! ### The quantile equilibrium as a weighted average -/

section Equilibrium

variable {p : ℕ} {μ : ℝ → ℝ}

/-- The integrand `B(s) μ(clamp s)` is continuous on `ℝ`. -/
theorem continuous_quantEq_integrand (hμc : ContinuousOn μ (Icc 0 1)) :
    Continuous fun s ↦ quantB p s * μ (costClamp s) :=
  (continuous_quantB p).mul (hμc.comp_continuous continuous_costClamp costClamp_mem)

theorem continuous_quantEq_integrand_sub (hμc : ContinuousOn μ (Icc 0 1)) (κ : ℝ) :
    Continuous fun s ↦ quantB p s * (μ (costClamp s) - κ) :=
  (continuous_quantB p).mul
    ((hμc.comp_continuous continuous_costClamp costClamp_mem).sub continuous_const)

theorem quantEq_of_lt {q : ℝ} (hq : q < 1) :
    quantEq p μ q = (∫ s in q..1, quantB p s * μ (costClamp s)) / quantA p q :=
  ite_eq_left hq

/-- **The top value** `b*(1) = μ(1)`. -/
@[simp] theorem quantEq_one : quantEq p μ 1 = μ 1 :=
  ite_eq_right (lt_irrefl 1)

/-- **Shifted representation**: for `q < 1` and every constant `κ`,
`b*(q) − κ = (1/A(q)) ∫_q^1 B(s)(μ(s) − κ) ds` (since `∫_q^1 B = A(q)`). -/
theorem quantEq_sub_eq (hp : 1 ≤ p) (hμc : ContinuousOn μ (Icc 0 1)) {q : ℝ} (hq : q < 1)
    (κ : ℝ) :
    quantEq p μ q - κ = (∫ s in q..1, quantB p s * (μ (costClamp s) - κ)) / quantA p q := by
  have hA := (quantA_pos (p := p) hq).ne'
  have hsplit : (∫ s in q..1, quantB p s * (μ (costClamp s) - κ)) =
      (∫ s in q..1, quantB p s * μ (costClamp s)) - κ * ∫ s in q..1, quantB p s := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((continuous_quantEq_integrand hμc).intervalIntegrable q 1)
      (((continuous_quantB p).const_mul κ).intervalIntegrable q 1)]
    congr 1
    funext s
    ring
  rw [hsplit, integral_quantB hp, quantEq_of_lt hq]
  field_simp

/-- **Weighted-average upper bound**: if `μ(s) − κ ≤ φ(s)` on `[q,1]` (`0 ≤ q < 1`, `φ`
continuous), then `b*(q) − κ ≤ (1/A(q)) ∫_q^1 B φ`. -/
theorem quantEq_sub_le_integral (hp : 1 ≤ p) (hμc : ContinuousOn μ (Icc 0 1)) {q κ : ℝ}
    (hq : q ∈ Ico (0:ℝ) 1) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (h : ∀ s ∈ Icc q 1, μ s - κ ≤ φ s) :
    quantEq p μ q - κ ≤ (∫ s in q..1, quantB p s * φ s) / quantA p q := by
  rw [quantEq_sub_eq hp hμc hq.2 κ]
  refine div_le_div_of_nonneg_right ?_ (quantA_pos hq.2).le
  refine intervalIntegral.integral_mono_on hq.2.le
    ((continuous_quantEq_integrand_sub hμc κ).intervalIntegrable q 1)
    (((continuous_quantB p).mul hφ).intervalIntegrable q 1) fun s hs ↦ ?_
  rw [costClamp_eq_self ⟨hq.1.trans hs.1, hs.2⟩]
  exact mul_le_mul_of_nonneg_left (h s hs) (quantB_nonneg hs.2)

/-- **Weighted-average lower bound**: if `φ(s) ≤ μ(s) − κ` on `[q,1]` (`0 ≤ q < 1`, `φ`
continuous), then `(1/A(q)) ∫_q^1 B φ ≤ b*(q) − κ`. -/
theorem integral_le_quantEq_sub (hp : 1 ≤ p) (hμc : ContinuousOn μ (Icc 0 1)) {q κ : ℝ}
    (hq : q ∈ Ico (0:ℝ) 1) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (h : ∀ s ∈ Icc q 1, φ s ≤ μ s - κ) :
    (∫ s in q..1, quantB p s * φ s) / quantA p q ≤ quantEq p μ q - κ := by
  rw [quantEq_sub_eq hp hμc hq.2 κ]
  refine div_le_div_of_nonneg_right ?_ (quantA_pos hq.2).le
  refine intervalIntegral.integral_mono_on hq.2.le
    (((continuous_quantB p).mul hφ).intervalIntegrable q 1)
    ((continuous_quantEq_integrand_sub hμc κ).intervalIntegrable q 1) fun s hs ↦ ?_
  rw [costClamp_eq_self ⟨hq.1.trans hs.1, hs.2⟩]
  exact mul_le_mul_of_nonneg_left (h s hs) (quantB_nonneg hs.2)

/-- **Constant upper bound**: `μ − κ ≤ ε` on `[q,1]` gives `b*(q) − κ ≤ ε` (`q ∈ [0,1]`). -/
theorem quantEq_sub_le_of_forall (hp : 1 ≤ p) (hμc : ContinuousOn μ (Icc 0 1)) {q κ ε : ℝ}
    (hq : q ∈ Icc (0:ℝ) 1) (h : ∀ s ∈ Icc q 1, μ s - κ ≤ ε) : quantEq p μ q - κ ≤ ε := by
  rcases hq.2.lt_or_eq with hq1 | rfl
  · have h' := quantEq_sub_le_integral hp hμc ⟨hq.1, hq1⟩ continuous_const h
    rwa [intervalIntegral.integral_mul_const, integral_quantB hp, mul_div_cancel_left₀ _
      (quantA_pos hq1).ne'] at h'
  · rw [quantEq_one]
    exact h 1 ⟨le_rfl, le_rfl⟩

/-- **Constant lower bound**: `ε ≤ μ − κ` on `[q,1]` gives `ε ≤ b*(q) − κ` (`q ∈ [0,1]`). -/
theorem le_quantEq_sub_of_forall (hp : 1 ≤ p) (hμc : ContinuousOn μ (Icc 0 1)) {q κ ε : ℝ}
    (hq : q ∈ Icc (0:ℝ) 1) (h : ∀ s ∈ Icc q 1, ε ≤ μ s - κ) : ε ≤ quantEq p μ q - κ := by
  rcases hq.2.lt_or_eq with hq1 | rfl
  · have h' := integral_le_quantEq_sub hp hμc ⟨hq.1, hq1⟩ continuous_const h
    rwa [intervalIntegral.integral_mul_const, integral_quantB hp, mul_div_cancel_left₀ _
      (quantA_pos hq1).ne'] at h'
  · rw [quantEq_one]
    exact h 1 ⟨le_rfl, le_rfl⟩

/-- **Linear upper bound on the markup**: `μ(s) − μ(q) ≤ M (s − q)` on `[q,1]` gives
`b*(q) − μ(q) ≤ M (1 − q)/(p + 1)`. -/
theorem quantEq_markup_le_of_chord (hp : 1 ≤ p) (hμc : ContinuousOn μ (Icc 0 1)) {q M : ℝ}
    (hq : q ∈ Icc (0:ℝ) 1) (h : ∀ s ∈ Icc q 1, μ s - μ q ≤ M * (s - q)) :
    quantEq p μ q - μ q ≤ M * (1 - q) / ((p : ℝ) + 1) := by
  rcases hq.2.lt_or_eq with hq1 | rfl
  · have h' := quantEq_sub_le_integral hp hμc ⟨hq.1, hq1⟩ (φ := fun s ↦ M * (s - q))
      (by fun_prop) h
    have hI : ∫ s in q..1, quantB p s * (M * (s - q)) =
        M * ∫ s in q..1, quantB p s * (s - q) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      funext s
      ring
    have hA := (quantA_pos (p := p) hq1).ne'
    rw [hI, integral_quantB_mul_sub hp] at h'
    refine h'.trans_eq ?_
    field_simp
  · simp

/-- **Linear lower bound on the markup**: `m (s − q) ≤ μ(s) − μ(q)` on `[q,1]` gives
`m (1 − q)/(p + 1) ≤ b*(q) − μ(q)`. -/
theorem le_quantEq_markup_of_chord (hp : 1 ≤ p) (hμc : ContinuousOn μ (Icc 0 1)) {q m : ℝ}
    (hq : q ∈ Icc (0:ℝ) 1) (h : ∀ s ∈ Icc q 1, m * (s - q) ≤ μ s - μ q) :
    m * (1 - q) / ((p : ℝ) + 1) ≤ quantEq p μ q - μ q := by
  rcases hq.2.lt_or_eq with hq1 | rfl
  · have h' := integral_le_quantEq_sub hp hμc ⟨hq.1, hq1⟩ (φ := fun s ↦ m * (s - q))
      (by fun_prop) h
    have hI : ∫ s in q..1, quantB p s * (m * (s - q)) =
        m * ∫ s in q..1, quantB p s * (s - q) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      funext s
      ring
    have hA := (quantA_pos (p := p) hq1).ne'
    rw [hI, integral_quantB_mul_sub hp] at h'
    refine le_of_eq_of_le ?_ h'
    field_simp
  · simp

/-- **The quantile equilibrium is differentiable below the top quantile**, with
`b*′(q) = p (b*(q) − μ(q))/(1 − q)` at every `q ∈ [0,1)` (two-sided, also at `q = 0`). -/
theorem quantEq_hasDerivAt (hp : 1 ≤ p) (hμc : ContinuousOn μ (Icc 0 1)) {q : ℝ}
    (hq : q ∈ Ico (0:ℝ) 1) : HasDerivAt (quantEq p μ) (quantEqSlope p μ q) q := by
  set g : ℝ → ℝ := fun s ↦ quantB p s * μ (costClamp s) with hg
  have hgc : Continuous g := continuous_quantEq_integrand hμc
  have hI : HasDerivAt (fun x ↦ ∫ s in x..1, g s) (-g q) q := by
    have h1 : HasDerivAt (fun x ↦ ∫ s in (1:ℝ)..x, g s) (g q) q :=
      (hgc.integral_hasStrictDerivAt 1 q).hasDerivAt
    simpa only [intervalIntegral.integral_symm (1:ℝ)] using h1.fun_neg
  have hA := (quantA_pos (p := p) hq.2).ne'
  have hQ := hI.fun_div (hasDerivAt_quantA p q) hA
  have hev : quantEq p μ =ᶠ[𝓝 q] fun x ↦ (∫ s in x..1, g s) / quantA p x := by
    filter_upwards [Iio_mem_nhds hq.2] with x hx
    exact quantEq_of_lt hx
  refine (hQ.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [quantEqSlope, quantEq_of_lt hq.2]
  simp only [hg, costClamp_eq_self (Ico_subset_Icc_self hq)]
  have h1q : (1 - q) ≠ 0 := by linarith [hq.2]
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  unfold quantA quantB at *
  rw [Nat.add_sub_cancel]
  field_simp
  ring

/-- **Continuity of the quantile equilibrium on `[0,1]`**, including the top quantile, where
`|b*(q) − μ(1)| ≤ sup_{[q,1]} |μ − μ(1)|`. -/
theorem quantEq_continuousOn (hp : 1 ≤ p) (hμc : ContinuousOn μ (Icc 0 1)) :
    ContinuousOn (quantEq p μ) (Icc 0 1) := by
  intro q hq
  rcases hq.2.lt_or_eq with hq1 | rfl
  · exact (quantEq_hasDerivAt hp hμc ⟨hq.1, hq1⟩).continuousAt.continuousWithinAt
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hμδ⟩ := Metric.continuousWithinAt_iff.mp (hμc 1 hq) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun x hx hxd ↦ ?_⟩
  rw [Real.dist_eq] at hxd ⊢
  rw [quantEq_one]
  have hclose : ∀ s ∈ Icc x 1, |μ s - μ 1| ≤ ε / 2 := by
    intro s hs
    have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hx.1.trans hs.1, hs.2⟩
    have hsd : dist s 1 < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.2])] at hxd
      linarith [hs.1]
    have := hμδ hs' hsd
    rw [Real.dist_eq] at this
    exact this.le
  have hup := quantEq_sub_le_of_forall hp hμc (p := p) hx (κ := μ 1)
    fun s hs ↦ (abs_le.mp (hclose s hs)).2
  have hlo := le_quantEq_sub_of_forall hp hμc (p := p) hx (κ := μ 1)
    fun s hs ↦ (abs_le.mp (hclose s hs)).1
  rw [abs_lt]
  constructor <;> linarith

/-- **Lower slope bound**: a lower chord bound `m` for `μ` gives `p m/(p + 1) ≤ b*′`
on `[0,1)`. -/
theorem quantEqSlope_ge (hp : 1 ≤ p) (hμc : ContinuousOn μ (Icc 0 1)) {m : ℝ}
    (hμm : ∀ q' q : ℝ, 0 ≤ q' → q' ≤ q → q ≤ 1 → m * (q - q') ≤ μ q - μ q') :
    ∀ q ∈ Ico (0:ℝ) 1, (p : ℝ) * m / ((p : ℝ) + 1) ≤ quantEqSlope p μ q := by
  intro q hq
  have h := le_quantEq_markup_of_chord (p := p) hp hμc (Ico_subset_Icc_self hq)
    fun s hs ↦ hμm q s hq.1 hs.1 hs.2
  have h1q : 0 < 1 - q := by linarith [hq.2]
  have hp1 : (0:ℝ) < (p : ℝ) + 1 := by positivity
  rw [quantEqSlope, le_div_iff₀ h1q]
  have hp0 : (0:ℝ) ≤ p := Nat.cast_nonneg p
  have := mul_le_mul_of_nonneg_left h hp0
  calc (p : ℝ) * m / ((p : ℝ) + 1) * (1 - q) = p * (m * (1 - q) / ((p : ℝ) + 1)) := by ring
    _ ≤ _ := this

/-- **Upper slope bound at one quantile**: if `μ(s) − μ(q) ≤ M (s − q)` on `[q,1]`, then
`b*′(q) ≤ p M/(p + 1)`. -/
theorem quantEqSlope_le_of_chord (hp : 1 ≤ p) (hμc : ContinuousOn μ (Icc 0 1)) {q M : ℝ}
    (hq : q ∈ Ico (0:ℝ) 1) (h : ∀ s ∈ Icc q 1, μ s - μ q ≤ M * (s - q)) :
    quantEqSlope p μ q ≤ (p : ℝ) * M / ((p : ℝ) + 1) := by
  have h' := quantEq_markup_le_of_chord (p := p) hp hμc (Ico_subset_Icc_self hq) h
  have h1q : 0 < 1 - q := by linarith [hq.2]
  rw [quantEqSlope, div_le_iff₀ h1q]
  have hp0 : (0:ℝ) ≤ p := Nat.cast_nonneg p
  have := mul_le_mul_of_nonneg_left h' hp0
  calc (p : ℝ) * (quantEq p μ q - μ q) ≤ p * (M * (1 - q) / ((p : ℝ) + 1)) := this
    _ = _ := by ring

/-- **Slope bounds**: chord bounds `m, M` for `μ` give
`p m/(p + 1) ≤ b*′ ≤ p M/(p + 1)` on `[0,1)`. -/
theorem quantEqSlope_mem (hp : 1 ≤ p) (hμc : ContinuousOn μ (Icc 0 1)) {m M : ℝ}
    (hμm : ∀ q' q : ℝ, 0 ≤ q' → q' ≤ q → q ≤ 1 → m * (q - q') ≤ μ q - μ q')
    (hμM : ∀ q' q : ℝ, 0 ≤ q' → q' ≤ q → q ≤ 1 → μ q - μ q' ≤ M * (q - q')) :
    ∀ q ∈ Ico (0:ℝ) 1, quantEqSlope p μ q ∈
      Icc ((p : ℝ) * m / ((p : ℝ) + 1)) ((p : ℝ) * M / ((p : ℝ) + 1)) := fun q hq ↦
  ⟨quantEqSlope_ge hp hμc hμm q hq,
    quantEqSlope_le_of_chord hp hμc hq fun s hs ↦ hμM q s hq.1 hs.1 hs.2⟩

end Equilibrium

/-! ### Floor compatibility -/

/-! ### Two-sided rates in the quantile coordinate -/

/-! ### Sharpness in the quantile coordinate -/

/-! ### The monotone error -/

/-! ### The general Theorem 1 -/

/-! ### Identification with the classical equilibrium -/

section Identification

variable {f F : ℝ → ℝ} {fm fp : ℝ} {n : ℕ}

/-- The distribution function `1 − S` of the extended density has derivative `f̃` everywhere. -/
theorem cdf_extDensity_hasDerivAt (hf : ContinuousOn f (Icc 0 1)) (x : ℝ) :
    HasDerivAt (fun c ↦ 1 - costSurvival (extDensity f) c) (extDensity f x) x := by
  simpa using (costSurvival_extDensity_hasDerivAt hf x).const_sub 1

/-- **Chord bounds for the distribution function**: `fm (c − c′) ≤ F(c) − F(c′) ≤ fp (c − c′)`
for `F = 1 − S`, with the density bounds `fm ≤ f ≤ fp` on `[0,1]`. -/
theorem cdf_extDensity_chord (hf : ContinuousOn f (Icc 0 1))
    (hlo : ∀ c ∈ Icc (0:ℝ) 1, fm ≤ f c) (hhi : ∀ c ∈ Icc (0:ℝ) 1, f c ≤ fp) {c' c : ℝ}
    (h : c' ≤ c) :
    fm * (c - c') ≤ (1 - costSurvival (extDensity f) c) - (1 - costSurvival (extDensity f) c')
      ∧ (1 - costSurvival (extDensity f) c) - (1 - costSurvival (extDensity f) c')
        ≤ fp * (c - c') := by
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := c') (b := c)
    (fun x _ ↦ cdf_extDensity_hasDerivAt hf x)
    ((continuous_extDensity hf).intervalIntegrable c' c)
  rw [← hI]
  have hlo' := intervalIntegral.integral_mono_on (μ := volume) h intervalIntegrable_const
    ((continuous_extDensity hf).intervalIntegrable c' c)
    (fun x _ ↦ (extDensity_mem_Icc hlo hhi x).1)
  have hhi' := intervalIntegral.integral_mono_on (μ := volume) h
    ((continuous_extDensity hf).intervalIntegrable c' c) intervalIntegrable_const
    (fun x _ ↦ (extDensity_mem_Icc hlo hhi x).2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlo' hhi'
  constructor <;> linarith

/-- **The quantile equilibrium is the classical equilibrium**.  For `n ≥ 2` firms
and a continuous cost density `f` on `[0,1]` with `∫₀¹ f = 1` and `0 < fm ≤ f ≤ fp`, let
`F = 1 − S` on `[0,1]` be the distribution function.  Then the quantile equilibrium of the
quantile function `μ = F⁻¹`, evaluated at the quantile `F(c)` of the cost `c`, is the
equilibrium bid `β*(c) = c + ∫_c^1 S^p / S(c)^p`:
`(1/A(F c)) ∫_{F c}^1 B μ = auctionEq f n c` (substitution `s = F(x)`, then integration by
parts). -/
theorem quantEq_cdf_eq_auctionEq (hn : 2 ≤ n) (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0:ℝ)..1, f x = 1) (hfm : 0 < fm) (hlo : ∀ c ∈ Icc (0:ℝ) 1, fm ≤ f c)
    (hhi : ∀ c ∈ Icc (0:ℝ) 1, f c ≤ fp)
    (hF : ∀ c ∈ Icc (0:ℝ) 1, F c = 1 - costSurvival (extDensity f) c) :
    ∀ c ∈ Icc (0:ℝ) 1, quantEq (n - 1) (costQuantile F) (F c) = auctionEq f n c := by
  set S : ℝ → ℝ := costSurvival (extDensity f) with hSdef
  set G : ℝ → ℝ := fun c ↦ 1 - S c with hGdef
  set p : ℕ := n - 1 with hpdef
  have hp : 1 ≤ p := by omega
  have hS0 : S 0 = 1 := by simp [hSdef, costSurvival]
  have hS1 : S 1 = 0 := by
    rw [hSdef, costSurvival, integral_extDensity hF1, sub_self]
  -- the distribution function on `[0,1]`
  have hFG : ∀ c ∈ Icc (0:ℝ) 1, F c = G c := hF
  have hF0 : F 0 = 0 := by rw [hFG 0 ⟨le_rfl, zero_le_one⟩, hGdef]; simp [hS0]
  have hF1' : F 1 = 1 := by rw [hFG 1 ⟨zero_le_one, le_rfl⟩, hGdef]; simp [hS1]
  have hchord : ∀ c' c : ℝ, 0 ≤ c' → c' ≤ c → c ≤ 1 →
      fm * (c - c') ≤ F c - F c' ∧ F c - F c' ≤ fp * (c - c') := by
    intro c' c h0 h h1
    rw [hFG c ⟨h0.trans h, h1⟩, hFG c' ⟨h0, h.trans h1⟩]
    exact cdf_extDensity_chord hf hlo hhi h
  have hFsm : StrictMonoOn F (Icc 0 1) := by
    intro a ha b hb hab
    have := (hchord a b ha.1 hab.le hb.2).1
    have := mul_pos hfm (sub_pos.mpr hab)
    linarith
  obtain ⟨hμc, -, hμF, -, -⟩ := costQuantile_spec hFsm hF0 hF1'
    (fun c' c h0 h h1 ↦ (hchord c' c h0 h h1).2)
  set μ : ℝ → ℝ := costQuantile F with hμdef
  have hFmem : ∀ c ∈ Icc (0:ℝ) 1, F c ∈ Icc (0:ℝ) 1 := cdf_mem_Icc hFsm.monotoneOn hF0 hF1'
  intro c hc
  rcases hc.2.lt_or_eq with hc1 | rfl
  swap
  · rw [hF1', quantEq_one, auctionEq_one]
    have h := hμF 1 ⟨zero_le_one, le_rfl⟩
    rwa [hF1'] at h
  have hSc : 0 < S c := by
    rw [hSdef, costSurvival_extDensity hc]
    exact costSurvival_pos hf hF1 hfm hlo ⟨hc.1, hc1⟩
  have hFc : F c = 1 - S c := hFG c hc
  have hFc1 : F c < 1 := by linarith
  -- the substitution `s = G(x)`
  set g : ℝ → ℝ := fun s ↦ quantB p s * μ (costClamp s) with hgdef
  have hsubst : ∫ s in F c..1, g s = ∫ x in c..1, (g ∘ G) x * extDensity f x := by
    rw [intervalIntegral.integral_comp_mul_deriv (fun x _ ↦ cdf_extDensity_hasDerivAt hf x)
      (continuous_extDensity hf).continuousOn (continuous_quantEq_integrand hμc), hFc]
    show _ = ∫ s in 1 - S c..1 - S 1, g s
    rw [hS1, sub_zero]
  have hcongr : ∫ x in c..1, (g ∘ G) x * extDensity f x =
      ∫ x in c..1, x * ((p : ℝ) * S x ^ (p - 1) * extDensity f x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hc.2] at hx
    have hx01 : x ∈ Icc (0:ℝ) 1 := ⟨hc.1.trans hx.1, hx.2⟩
    have hGx : G x = F x := (hFG x hx01).symm
    simp only [Function.comp_apply, hgdef]
    rw [hGx, costClamp_eq_self (hFmem x hx01), hμF x hx01, ← hGx]
    simp only [quantB, hGdef, sub_sub_cancel]
    ring
  -- integration by parts with `v = −S^p`
  have hScont : Continuous S :=
    continuous_iff_continuousAt.2 fun x ↦ (costSurvival_extDensity_hasDerivAt hf x).continuousAt
  have hv : ∀ x ∈ uIcc c 1, HasDerivAt (fun x ↦ -(S x ^ p))
      ((p : ℝ) * S x ^ (p - 1) * extDensity f x) x := by
    intro x _
    have h := ((costSurvival_extDensity_hasDerivAt hf x).pow p).neg
    refine h.congr_deriv ?_
    ring
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := c) (b := 1)
    (u := fun x ↦ x) (u' := fun _ ↦ (1:ℝ)) (fun x _ ↦ hasDerivAt_id' x) hv
    intervalIntegrable_const
    ((((continuous_const.mul (hScont.pow (p - 1))).mul
      (continuous_extDensity hf))).intervalIntegrable c 1)
  rw [hS1, zero_pow (by omega), neg_zero, mul_zero, zero_sub] at hparts
  simp only [one_mul, intervalIntegral.integral_neg] at hparts
  rw [quantEq_of_lt hFc1]
  change (∫ s in F c..1, g s) / quantA p (F c) = auctionEq f n c
  rw [hsubst, hcongr, hparts]
  simp only [auctionEq, generalEquilibrium, auctionA, primitiveA, quantA, hFc]
  rw [← hpdef, ← hSdef, sub_sub_cancel]
  have hScp : S c ^ p ≠ 0 := pow_ne_zero p hSc.ne'
  field_simp
  ring

end Identification

/-! ### The general Theorem 1 for a cost distribution -/

/-! ### Non-vacuity -/

end MobiusPricingGames.Foundations
