/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib

/-!
# Rest points: uniqueness and stability in the coefficient `A`

Paper: Lemma B.2.

A rest point for coefficients `(A, B)` and anchor `ν` is a function `s`, continuous on `[0,1]`,
with `s 1 = ν 1` and `A c * s' c = B c * (s c - ν c)` on `[0,1)`, where `s'` is a derivative
within `[0,1]` (`IsRestPoint`).

* `IsRestPoint.unique` — if `A > 0` and `B ≥ 0` on `[0,1)`, two rest points agree on `[0,1]`.
* `backward_le_of_hasDerivAt` — backward comparison: if `h' ≥ -K` wherever `h ≥ 0` on `(c,d]`,
  then `h c ≤ m + K (d - c)` for every `m ≥ max (h d) 0`.
* `IsRestPoint.sub_le_backward` — the one-sided estimate on `[0,d]`: the difference
  `h = s₁ - s₂` of rest points for `(A₁, B, ν)` and `(A₂, B, ν)` solves
  `h' = (B / A₂) h + B (s₁ - ν) (1 / A₁ - 1 / A₂)`, where `B / A₂ ≥ 0` and the forcing is at most
  `K = (ν 1 - ν 0) MB δ / a²` in absolute value, so `h c ≤ |h d| + K (d - c)`.
* `IsRestPoint.stability` — **stability in `A`**:
  `|s₁ c - s₂ c| ≤ (ν 1 - ν d) + (ν 1 - ν 0) MB δ / a²` on `[0,1]`.
* `IsRestPoint.tendstoUniformlyOn` — if `Ak → A` uniformly on `[0,1]`, the rest points for
  `(Ak k, B, ν)` converge uniformly on `[0,1]` to the rest point for `(A, B, ν)`.
-/

namespace MobiusPricingGames

open Set Filter Topology

/-- Rest point of the terminal balance equation: `s` is continuous on `[0,1]`, `s 1 = ν 1`, and
`A c * s' = B c * (s c - ν c)` on `[0,1)`, with `s'` a derivative of `s` within `[0,1]` at `c`. -/
def IsRestPoint (A B ν s : ℝ → ℝ) : Prop :=
  ContinuousOn s (Set.Icc 0 1) ∧ s 1 = ν 1 ∧
    ∀ c ∈ Set.Ico (0:ℝ) 1, ∃ s' : ℝ, HasDerivWithinAt s s' (Set.Icc 0 1) c ∧
      A c * s' = B c * (s c - ν c)

namespace IsRestPoint

variable {A B ν s : ℝ → ℝ}

/-- Where `A c > 0`, the derivative of a rest point within `[0,1]` is `B c / A c * (s c - ν c)`. -/
theorem hasDerivWithinAt (hs : IsRestPoint A B ν s) {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1)
    (hAc : 0 < A c) : HasDerivWithinAt s (B c / A c * (s c - ν c)) (Icc 0 1) c := by
  obtain ⟨s', hs', heq⟩ := hs.2.2 c hc
  convert hs' using 1
  rw [div_mul_eq_mul_div, div_eq_iff hAc.ne', ← heq]
  ring

/-- At interior points of `[0,1]` the derivative of a rest point is two-sided. -/
theorem hasDerivAt (hs : IsRestPoint A B ν s) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (hAc : 0 < A c) : HasDerivAt s (B c / A c * (s c - ν c)) c :=
  (hs.hasDerivWithinAt ⟨hc.1.le, hc.2⟩ hAc).hasDerivAt (Icc_mem_nhds hc.1 hc.2)

end IsRestPoint

/-! ### (a) Uniqueness -/

/-- **Uniqueness of rest points.** If `A > 0` and `B ≥ 0` on `[0,1)`, any two rest points for
`(A, B, ν)` agree on `[0,1]`: `(s₁ - s₂)²` is nondecreasing on `[0,1]` and vanishes at `1`. -/
theorem IsRestPoint.unique {A B ν s₁ s₂ : ℝ → ℝ}
    (hA : ∀ c ∈ Ico (0 : ℝ) 1, 0 < A c) (hB : ∀ c ∈ Ico (0 : ℝ) 1, 0 ≤ B c)
    (h₁ : IsRestPoint A B ν s₁) (h₂ : IsRestPoint A B ν s₂) :
    EqOn s₁ s₂ (Icc 0 1) := by
  have hmono : MonotoneOn (fun c ↦ (s₁ c - s₂ c) ^ 2) (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun c ↦ 2 * (B c / A c) * (s₁ c - s₂ c) ^ 2)
      (convex_Icc 0 1) ((h₁.1.sub h₂.1).pow 2)
    · intro c hc
      rw [interior_Icc] at hc
      have hA' := hA c ⟨hc.1.le, hc.2⟩
      have hd : HasDerivAt (fun x ↦ (s₁ x - s₂ x) ^ 2) (2 * (B c / A c) * (s₁ c - s₂ c) ^ 2) c :=
        (((h₁.hasDerivAt hc hA').fun_sub (h₂.hasDerivAt hc hA')).fun_pow 2).congr_deriv
          (by ring)
      exact hd.hasDerivWithinAt
    · intro c hc
      rw [interior_Icc] at hc
      exact mul_nonneg (mul_nonneg (by norm_num)
        (div_nonneg (hB c ⟨hc.1.le, hc.2⟩) (hA c ⟨hc.1.le, hc.2⟩).le)) (sq_nonneg _)
  intro c hc
  have h := hmono hc ⟨zero_le_one, le_rfl⟩ hc.2
  have h' : (s₁ c - s₂ c) ^ 2 ≤ 0 := by simpa [h₁.2.1, h₂.2.1] using h
  have hz : (s₁ c - s₂ c) ^ 2 = 0 := le_antisymm h' (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)

/-! ### (b) Stability in `A` -/

/-- **Backward comparison.** Let `h` be continuous on `[c,d]` and differentiable on `(c,d]`, with
`h' x ≥ -K` wherever `h x ≥ 0`. If `0 ≤ m` and `h d ≤ m`, then `h c ≤ m + K (d - c)`. -/
theorem backward_le_of_hasDerivAt {h h' : ℝ → ℝ} {c d K m : ℝ} (hcd : c ≤ d) (hm : 0 ≤ m)
    (hK : 0 ≤ K) (hcont : ContinuousOn h (Icc c d))
    (hder : ∀ x ∈ Ioc c d, HasDerivAt h (h' x) x) (hhd : h d ≤ m)
    (hbound : ∀ x ∈ Ioc c d, 0 ≤ h x → -K ≤ h' x) :
    h c ≤ m + K * (d - c) := by
  -- fencing in reversed time `t = d - x`, with a slightly steeper barrier `m + (K + ε) t`
  have key : ∀ ε > 0, h c ≤ m + (K + ε) * (d - c) := by
    intro ε hε
    have hfence : ∀ ⦃t⦄, t ∈ Icc (0 : ℝ) (d - c) → h (d - t) ≤ m + (K + ε) * t := by
      apply image_le_of_deriv_right_lt_deriv_boundary (f := fun t ↦ h (d - t))
        (f' := fun t ↦ -h' (d - t)) (B := fun t ↦ m + (K + ε) * t) (B' := fun _ ↦ K + ε)
      · exact hcont.comp (continuousOn_const.sub continuousOn_id)
          (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      · intro t ht
        exact ((hder (d - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp_const_sub
          d t).hasDerivWithinAt
      · simpa using hhd
      · intro t
        simpa using ((hasDerivAt_id t).const_mul (K + ε)).const_add m
      · intro t ht heq
        have hnn : 0 ≤ h (d - t) := by
          rw [heq]
          have := mul_nonneg (add_nonneg hK hε.le) ht.1
          linarith
        have := hbound (d - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ hnn
        linarith
    simpa using hfence ⟨sub_nonneg.mpr hcd, le_rfl⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  have hpos : 0 < d - c + 1 := by linarith
  have h1 := key (ε / (d - c + 1)) (div_pos hε hpos)
  have h2 : ε / (d - c + 1) * (d - c) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    nlinarith
  nlinarith

/-- One-sided stability estimate on `[0,d]`: for rest points `s₁` of `(A₁, B, ν)` and `s₂` of
`(A₂, B, ν)` with `ν ≤ s₁ ≤ ν 1`, and `|A₁ - A₂| ≤ δ`, `A₁, A₂ ≥ a > 0`, `0 ≤ B ≤ MB` on `[0,d]`,
`s₁ c - s₂ c ≤ |s₁ d - s₂ d| + (ν 1 - ν 0) MB δ / a² · (d - c)` for `c ∈ [0,d]`. -/
theorem IsRestPoint.sub_le_backward {A₁ A₂ B ν s₁ s₂ : ℝ → ℝ}
    (hB : ∀ c ∈ Ico (0 : ℝ) 1, 0 ≤ B c) (hν : MonotoneOn ν (Icc 0 1))
    (h₁ : IsRestPoint A₁ B ν s₁) (h₂ : IsRestPoint A₂ B ν s₂)
    (hs₁ : ∀ c ∈ Icc (0 : ℝ) 1, ν c ≤ s₁ c ∧ s₁ c ≤ ν 1)
    {d δ a MB : ℝ} (hd : d ∈ Ico (0 : ℝ) 1) (hδ : 0 ≤ δ) (ha : 0 < a) (hMB : 0 ≤ MB)
    (hA : ∀ c ∈ Icc 0 d, |A₁ c - A₂ c| ≤ δ)
    (ha₁ : ∀ c ∈ Icc 0 d, a ≤ A₁ c) (ha₂ : ∀ c ∈ Icc 0 d, a ≤ A₂ c)
    (hBM : ∀ c ∈ Icc 0 d, B c ≤ MB) {c : ℝ} (hc : c ∈ Icc 0 d) :
    s₁ c - s₂ c ≤ |s₁ d - s₂ d| + (ν 1 - ν 0) * MB * δ / a ^ 2 * (d - c) := by
  set K := (ν 1 - ν 0) * MB * δ / a ^ 2 with hK_def
  have hν01 : ν 0 ≤ ν 1 := hν ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hK : 0 ≤ K :=
    div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hν01) hMB) hδ) (sq_nonneg a)
  apply backward_le_of_hasDerivAt (h := fun x ↦ s₁ x - s₂ x)
    (h' := fun x ↦ B x / A₁ x * (s₁ x - ν x) - B x / A₂ x * (s₂ x - ν x))
    hc.2 (abs_nonneg _) hK
  · exact (h₁.1.sub h₂.1).mono (Icc_subset_Icc hc.1 hd.2.le)
  · intro x hx
    have hx0 : x ∈ Ioo (0 : ℝ) 1 := ⟨hc.1.trans_lt hx.1, hx.2.trans_lt hd.2⟩
    have hxd : x ∈ Icc (0 : ℝ) d := ⟨hx0.1.le, hx.2⟩
    exact (h₁.hasDerivAt hx0 (ha.trans_le (ha₁ x hxd))).sub
      (h₂.hasDerivAt hx0 (ha.trans_le (ha₂ x hxd)))
  · exact le_abs_self _
  · intro x hx hh
    have hx0 : x ∈ Ioo (0 : ℝ) 1 := ⟨hc.1.trans_lt hx.1, hx.2.trans_lt hd.2⟩
    have hxd : x ∈ Icc (0 : ℝ) d := ⟨hx0.1.le, hx.2⟩
    have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨hx0.1.le, hx0.2.le⟩
    have hb0 : 0 ≤ B x := hB x ⟨hx0.1.le, hx0.2⟩
    have hbM : B x ≤ MB := hBM x hxd
    have ha₁x : a ≤ A₁ x := ha₁ x hxd
    have ha₂x : a ≤ A₂ x := ha₂ x hxd
    have hA₁ : 0 < A₁ x := ha.trans_le ha₁x
    have hA₂ : 0 < A₂ x := ha.trans_le ha₂x
    have hAx := abs_le.mp (hA x hxd)
    have hu0 : 0 ≤ s₁ x - ν x := sub_nonneg.mpr (hs₁ x hx01).1
    have huN : s₁ x - ν x ≤ ν 1 - ν 0 := by
      have := (hs₁ x hx01).2
      have := hν ⟨le_rfl, zero_le_one⟩ hx01 hx01.1
      linarith
    -- the coefficient perturbation `1 / A₁ - 1 / A₂ ≥ -δ / a²`
    have hq : -(δ / a ^ 2) ≤ 1 / A₁ x - 1 / A₂ x := by
      have hden : a ^ 2 ≤ A₁ x * A₂ x := by nlinarith
      have e1 : 1 / A₁ x - 1 / A₂ x = (A₂ x - A₁ x) / (A₁ x * A₂ x) := by
        field_simp
      rw [e1]
      calc -(δ / a ^ 2) ≤ -(δ / (A₁ x * A₂ x)) :=
            neg_le_neg (div_le_div_of_nonneg_left hδ (by positivity) hden)
        _ = -δ / (A₁ x * A₂ x) := by ring
        _ ≤ (A₂ x - A₁ x) / (A₁ x * A₂ x) :=
            div_le_div_of_nonneg_right (by linarith [hAx.2]) (by positivity)
    -- the forcing `B (s₁ - ν) (1 / A₁ - 1 / A₂) ≥ -K`
    have hP0 : 0 ≤ B x * (s₁ x - ν x) := mul_nonneg hb0 hu0
    have hPM : B x * (s₁ x - ν x) ≤ MB * (ν 1 - ν 0) := mul_le_mul hbM huN hu0 hMB
    have hPq : MB * (ν 1 - ν 0) * (-(δ / a ^ 2)) ≤
        B x * (s₁ x - ν x) * (1 / A₁ x - 1 / A₂ x) :=
      calc MB * (ν 1 - ν 0) * (-(δ / a ^ 2)) ≤ B x * (s₁ x - ν x) * (-(δ / a ^ 2)) :=
            mul_le_mul_of_nonpos_right hPM (neg_nonpos.mpr (div_nonneg hδ (sq_nonneg a)))
        _ ≤ B x * (s₁ x - ν x) * (1 / A₁ x - 1 / A₂ x) := mul_le_mul_of_nonneg_left hq hP0
    -- the damping term `(B / A₂) h ≥ 0` where `h ≥ 0`
    have hrest : 0 ≤ B x / A₂ x * ((s₁ x - ν x) - (s₂ x - ν x)) :=
      mul_nonneg (div_nonneg hb0 hA₂.le) (by linarith)
    have hsplit : B x / A₁ x * (s₁ x - ν x) - B x / A₂ x * (s₂ x - ν x) =
        B x * (s₁ x - ν x) * (1 / A₁ x - 1 / A₂ x) +
          B x / A₂ x * ((s₁ x - ν x) - (s₂ x - ν x)) := by
      ring
    have hKe : -K = MB * (ν 1 - ν 0) * (-(δ / a ^ 2)) := by
      rw [hK_def]
      ring
    rw [hsplit]
    linarith

/-- **Stability of rest points in `A`.** Let `B ≥ 0` on `[0,1)` and `ν` be nondecreasing on
`[0,1]`; let `s₁, s₂` be rest points for `(A₁, B, ν)` and `(A₂, B, ν)` with values in
`[ν c, ν 1]`. If on `[0,d]` (`0 ≤ d < 1`) we have `|A₁ - A₂| ≤ δ`, `a ≤ A₁`, `a ≤ A₂` (`a > 0`)
and `B ≤ MB`, then `|s₁ c - s₂ c| ≤ (ν 1 - ν d) + (ν 1 - ν 0) MB δ / a²` on `[0,1]`. -/
theorem IsRestPoint.stability {A₁ A₂ B ν s₁ s₂ : ℝ → ℝ}
    (hB : ∀ c ∈ Ico (0 : ℝ) 1, 0 ≤ B c) (hν : MonotoneOn ν (Icc 0 1))
    (h₁ : IsRestPoint A₁ B ν s₁) (h₂ : IsRestPoint A₂ B ν s₂)
    (hs₁ : ∀ c ∈ Icc (0 : ℝ) 1, ν c ≤ s₁ c ∧ s₁ c ≤ ν 1)
    (hs₂ : ∀ c ∈ Icc (0 : ℝ) 1, ν c ≤ s₂ c ∧ s₂ c ≤ ν 1)
    {d δ a MB : ℝ} (hd : d ∈ Ico (0 : ℝ) 1) (hδ : 0 ≤ δ) (ha : 0 < a) (hMB : 0 ≤ MB)
    (hA : ∀ c ∈ Icc 0 d, |A₁ c - A₂ c| ≤ δ)
    (ha₁ : ∀ c ∈ Icc 0 d, a ≤ A₁ c) (ha₂ : ∀ c ∈ Icc 0 d, a ≤ A₂ c)
    (hBM : ∀ c ∈ Icc 0 d, B c ≤ MB) :
    ∀ c ∈ Icc (0 : ℝ) 1, |s₁ c - s₂ c| ≤ (ν 1 - ν d) + (ν 1 - ν 0) * MB * δ / a ^ 2 := by
  intro c hc
  have hd01 : d ∈ Icc (0 : ℝ) 1 := ⟨hd.1, hd.2.le⟩
  have hν01 : ν 0 ≤ ν 1 := hν ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hK : 0 ≤ (ν 1 - ν 0) * MB * δ / a ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hν01) hMB) hδ) (sq_nonneg a)
  rcases le_or_gt c d with hcd | hdc
  · have hcd' : c ∈ Icc 0 d := ⟨hc.1, hcd⟩
    have hup := IsRestPoint.sub_le_backward hB hν h₁ h₂ hs₁ hd hδ ha hMB hA ha₁ ha₂ hBM hcd'
    have hdown := IsRestPoint.sub_le_backward hB hν h₂ h₁ hs₂ hd hδ ha hMB
      (fun x hx ↦ by rw [abs_sub_comm]; exact hA x hx) ha₂ ha₁ hBM hcd'
    have hdd : |s₁ d - s₂ d| ≤ ν 1 - ν d := by
      have h1 := hs₁ d hd01
      have h2 := hs₂ d hd01
      rw [abs_le]
      constructor <;> linarith
    rw [abs_sub_comm (s₂ d)] at hdown
    have hKd : (ν 1 - ν 0) * MB * δ / a ^ 2 * (d - c) ≤ (ν 1 - ν 0) * MB * δ / a ^ 2 :=
      mul_le_of_le_one_right hK (by linarith [hc.1, hd.2])
    rw [abs_le]
    constructor <;> linarith
  · have h1 := hs₁ c hc
    have h2 := hs₂ c hc
    have hνdc : ν d ≤ ν c := hν hd01 hc hdc.le
    rw [abs_le]
    constructor <;> linarith

/-! ### (c) Continuity of rest points in `A` -/

/-- **Rest points depend continuously on `A`.** If `Ak → A` uniformly on `[0,1]`, `A` is
continuous on `[0,1]` and positive on `[0,1)`, `B` is continuous on `[0,1]` and nonnegative on
`[0,1)`, `ν` is continuous and nondecreasing on `[0,1]`, and `sk k`, `s` are rest points for
`(Ak k, B, ν)`, `(A, B, ν)` with values in `[ν c, ν 1]`, then `sk → s` uniformly on `[0,1]`. -/
theorem IsRestPoint.tendstoUniformlyOn {Ak sk : ℕ → ℝ → ℝ} {A B ν s : ℝ → ℝ}
    (hAk : TendstoUniformlyOn Ak A atTop (Icc 0 1))
    (hAc : ContinuousOn A (Icc 0 1)) (hApos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < A c)
    (hBc : ContinuousOn B (Icc 0 1)) (hB : ∀ c ∈ Ico (0 : ℝ) 1, 0 ≤ B c)
    (hνc : ContinuousOn ν (Icc 0 1)) (hν : MonotoneOn ν (Icc 0 1))
    (hsk : ∀ k, IsRestPoint (Ak k) B ν (sk k)) (hs : IsRestPoint A B ν s)
    (hskb : ∀ k, ∀ c ∈ Icc (0 : ℝ) 1, ν c ≤ sk k c ∧ sk k c ≤ ν 1)
    (hsb : ∀ c ∈ Icc (0 : ℝ) 1, ν c ≤ s c ∧ s c ≤ ν 1) :
    TendstoUniformlyOn sk s atTop (Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  -- a cut-off `d < 1` with `ν 1 - ν d < ε / 2`
  obtain ⟨η, hη, hνη⟩ := Metric.continuousWithinAt_iff.mp
    (hνc 1 ⟨zero_le_one, le_rfl⟩) (ε / 2) (half_pos hε)
  set d : ℝ := max 0 (1 - η / 2)
  have hd : d ∈ Ico (0 : ℝ) 1 := ⟨le_max_left _ _, max_lt one_pos (by linarith)⟩
  have hd01 : d ∈ Icc (0 : ℝ) 1 := ⟨hd.1, hd.2.le⟩
  have hνd : ν 1 - ν d < ε / 2 := by
    have hdist : dist d 1 < η := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · linarith [le_max_right 0 (1 - η / 2)]
      · linarith [hd.2]
    have := hνη hd01 hdist
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).1]
  -- a positive lower bound for `A` on `[0,d]`
  obtain ⟨a₀, ha₀, hAa₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := d)).exists_forall_le'
    (hAc.mono (Icc_subset_Icc le_rfl hd.2.le)) (fun c hc ↦ hApos c ⟨hc.1, hc.2.trans_lt hd.2⟩)
  -- an upper bound for `B` on `[0,1]`
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hBc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have ha : 0 < a₀ / 2 := half_pos ha₀
  have hN : 0 ≤ ν 1 - ν 0 :=
    sub_nonneg.mpr (hν ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one)
  have hNM : 0 < (ν 1 - ν 0) * M + 1 := by positivity
  -- the admissible coefficient error `δ`
  set δ : ℝ := min (a₀ / 2) (ε * (a₀ / 2) ^ 2 / (2 * ((ν 1 - ν 0) * M + 1)))
  have hδpos : 0 < δ := lt_min ha (by positivity)
  have hKε : (ν 1 - ν 0) * M * δ / (a₀ / 2) ^ 2 ≤ ε / 2 := by
    have h1 : δ ≤ ε * (a₀ / 2) ^ 2 / (2 * ((ν 1 - ν 0) * M + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hAk δ hδpos] with k hk c hc
  have hclose : ∀ x ∈ Icc 0 d, |Ak k x - A x| ≤ δ := fun x hx ↦ by
    have := hk x ⟨hx.1, hx.2.trans hd.2.le⟩
    rw [Real.dist_eq, abs_sub_comm] at this
    exact this.le
  have hlow₂ : ∀ x ∈ Icc 0 d, a₀ / 2 ≤ A x := fun x hx ↦ by linarith [hAa₀ x hx]
  have hlow₁ : ∀ x ∈ Icc 0 d, a₀ / 2 ≤ Ak k x := fun x hx ↦ by
    have h1 := (abs_le.mp (hclose x hx)).1
    have h2 := hAa₀ x hx
    have h3 : δ ≤ a₀ / 2 := min_le_left _ _
    linarith
  have hBM : ∀ x ∈ Icc 0 d, B x ≤ M := fun x hx ↦
    (le_abs_self _).trans (hM x ⟨hx.1, hx.2.trans hd.2.le⟩)
  have hstab := IsRestPoint.stability hB hν (hsk k) hs (hskb k) hsb hd hδpos.le ha hM0
    hclose hlow₁ hlow₂ hBM c hc
  rw [dist_comm, Real.dist_eq]
  linarith

end MobiusPricingGames
