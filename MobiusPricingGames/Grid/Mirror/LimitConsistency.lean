/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Grid.Euclidean.Limit
import MobiusPricingGames.Grid.Mirror.Monotone

/-!
# Convergence of the scheme for a mirror map, part 1: one step

Paper: Theorem 4.

Ingredients of `MobiusPricingGames.Grid.Mirror.LimitRelaxed` and `MobiusPricingGames.Grid.Mirror.Limit` that concern one step of
Algorithm 1 in a separable geometry `φ`, and the passage to the limit in its difference
quotients.  The price of type `k` moves to
`clip μ_k μ_N (u + h φ_k(u) (A_k − Δ_k (u − μ_k)/max (v − u) (ℓ Δ_k) + ζ))`, where `u, v` are the
prices of types `k` and `k + 1`.

* **The cell hypotheses** (`MetricCell`): Assumption 2 on the feasible prices `[lo, C]` of one
  cell together with the two inequalities of the metric CFL condition; `MetricCell.mono` is the
  monotonicity of the unprojected update (`metric_mono_core`).
* **One-step barriers** (`metric_update_le`, `metric_update_ge`): the step raises a price by at
  most `h φmax (Ā + η)`; on a profile whose increment is at least `m₀ Δ_k ≥ ℓ Δ_k` it lowers the
  price by at most `h φmax (R/m₀ + η)`.  These give the initial layer of
  `MobiusPricingGames.Grid.Mirror.LimitRelaxed` without any equicontinuity.
* **Discrete consistency** (`metric_sub_step`, `metric_super_step`): if a test profile touches
  the iterates from above (below) at the new point, its time quotient is bounded by the metric
  weight times the floored field of the test profile.  On the sub side the test value is first
  capped at `C` (`x̂ = min (ψ₀ + M) C`) and the right neighbour is raised so that the floored
  denominator is exactly that of the test profile; on the super side the test value is first
  raised to the anchor.
* **Limits** (`metric_sub_ineq_of_tendsto`, `metric_super_ineq_of_tendsto`): the Euclidean
  limits `sub_ineq_of_tendsto`, `super_ineq_of_tendsto` after division by the weights, which
  stay above `φmin > 0`.
* **Limits along discrete extremisers** (`PricingGame.metric_sub_limit`,
  `PricingGame.metric_super_limit`): along grid points tending to `(t₀, c₀)`, `c₀ < 1`, with
  values tending to `U`, the discrete inequalities of `metric_sub_step` give the anchor clause
  `ψ_t ≤ φ(c₀, μ(c₀)) A(c₀)` and, above the anchor, `ψ_c > 0` and
  `ψ_t + φ(c₀, U) H(c₀, U, ψ_c) ≤ 0`; those of `metric_super_step` give
  `ψ_t + φ(c₀, U) H(c₀, U, ψ_c) ≥ 0` at positive test slopes.  The capped (raised) test values
  converge to `U`, and the weights converge by continuity of `φ` on the feasible region.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology

/-! ### The cell hypotheses -/

/-- **The hypotheses of the metric monotonicity core on one cell**: a cell of weight `d > 0`,
floor `ℓ > 0` and step `h ≥ 0`, feasible prices `[lo, C]` of range `C − lo ≤ R`, a weight `f`
with `0 < φmin ≤ f ≤ φmax` and Lipschitz constant `L` there, and the two inequalities of the
metric CFL condition with the bound `Ā` of the effective direct effect. -/
structure MetricCell (f : ℝ → ℝ) (lo C R d ℓ h Abar L φmin φmax : ℝ) : Prop where
  d_pos : 0 < d
  ℓ_pos : 0 < ℓ
  h_nonneg : 0 ≤ h
  range : C - lo ≤ R
  φmin_pos : 0 < φmin
  lower : ∀ z, lo ≤ z → z ≤ C → φmin ≤ f z
  upper : ∀ z, lo ≤ z → z ≤ C → f z ≤ φmax
  L_nonneg : 0 ≤ L
  lip : ∀ z' z, lo ≤ z' → z' ≤ z → z ≤ C → |f z - f z'| ≤ L * (z - z')
  cfl1 : h * (L * Abar * ℓ + (φmax + L * R)) ≤ ℓ
  cfl2 : h * (L * Abar * (ℓ ^ 2 * d) + (φmax + L * R) * R) ≤ ℓ ^ 2 * d

namespace MetricCell

variable {f : ℝ → ℝ} {lo C R d ℓ h Abar L φmin φmax : ℝ}

/-- **Monotonicity of the unprojected metric update** on a cell (`metric_mono_core`). -/
theorem mono (hc : MetricCell f lo C R d ℓ h Abar L φmin φmax) {a : ℝ} (ha : |a| ≤ Abar)
    {x x' y y' : ℝ} (hx : lo ≤ x) (hxx : x ≤ x') (hx' : x' ≤ C) (hy : y ≤ C) (hyy : y ≤ y') :
    x + h * f x * (a - d * (x - lo) / max (y - x) (ℓ * d))
      ≤ x' + h * f x' * (a - d * (x' - lo) / max (y' - x') (ℓ * d)) :=
  metric_mono_core hc.d_pos hc.ℓ_pos hc.h_nonneg ha hc.range hc.φmin_pos hc.lower hc.upper
    hc.L_nonneg hc.lip hc.cfl1 hc.cfl2 hx hxx hx' hy hyy

/-- The weight is nonnegative on the feasible prices. -/
theorem nonneg (hc : MetricCell f lo C R d ℓ h Abar L φmin φmax) {z : ℝ} (h1 : lo ≤ z)
    (h2 : z ≤ C) : 0 ≤ f z :=
  (hc.φmin_pos.trans_le (hc.lower z h1 h2)).le

end MetricCell

/-- The metric update with the noise inside the field, written with the effective direct
effect `A + ζ`. -/
theorem metric_update_eq (f : ℝ → ℝ) (lo d ℓ h A ζ u v : ℝ) :
    u + h * f u * (A - d * (u - lo) / max (v - u) (ℓ * d) + ζ)
      = u + h * f u * ((A + ζ) - d * (u - lo) / max (v - u) (ℓ * d)) := by
  ring

/-- **Monotonicity of the unprojected metric update**, with the noise inside the field. -/
theorem MetricCell.mono_noise {f : ℝ → ℝ} {lo C R d ℓ h Abar L φmin φmax : ℝ}
    (hc : MetricCell f lo C R d ℓ h Abar L φmin φmax) {A ζ : ℝ} (ha : |A + ζ| ≤ Abar)
    {x x' y y' : ℝ} (hx : lo ≤ x) (hxx : x ≤ x') (hx' : x' ≤ C) (hy : y ≤ C) (hyy : y ≤ y') :
    x + h * f x * (A - d * (x - lo) / max (y - x) (ℓ * d) + ζ)
      ≤ x' + h * f x' * (A - d * (x' - lo) / max (y' - x') (ℓ * d) + ζ) := by
  rw [metric_update_eq, metric_update_eq]
  exact hc.mono ha hx hxx hx' hy hyy

/-- Above the anchor the projection is at most the identity:
`lo < clip lo C x → clip lo C x ≤ x`. -/
theorem clip_le_of_lo_lt {lo C x : ℝ} (h : lo < clip lo C x) : clip lo C x ≤ x := by
  unfold clip at h ⊢
  rcases le_total lo (min C x) with h1 | h1
  · rw [max_eq_right h1]
    exact min_le_right _ _
  · rw [max_eq_left h1] at h
    exact absurd h (lt_irrefl _)

/-- Below the cap the projection is at least the identity:
`clip lo C x < C → x ≤ clip lo C x`. -/
theorem le_clip_of_lt_hi {lo C x : ℝ} (h : clip lo C x < C) : x ≤ clip lo C x := by
  unfold clip at h ⊢
  rcases le_total C x with h1 | h1
  · rw [min_eq_left h1] at h
    exact absurd (le_max_right lo C) (not_le.2 h)
  · rw [min_eq_right h1]
    exact le_max_right _ _

/-! ### One-step barriers -/

section Barriers

/-- **Upper one-step barrier**: from a price above the anchor, with weight `0 ≤ φ_k(u) ≤ φmax`,
direct effect `A ≤ Ā` and noise `|ζ| ≤ η`, the projected step raises the price by at most
`h φmax (Ā + η)`. -/
theorem metric_update_le {lo C A Abar d ℓ h ζ η u v φmax : ℝ} {f : ℝ → ℝ}
    (hd : 0 < d) (hℓ : 0 < ℓ) (hh : 0 ≤ h) (hlo : lo ≤ u) (hf0 : 0 ≤ f u) (hfu : f u ≤ φmax)
    (hA : A ≤ Abar) (hζ : |ζ| ≤ η) (hAη : 0 ≤ Abar + η) :
    clip lo C (u + h * f u * (A - d * (u - lo) / max (v - u) (ℓ * d) + ζ))
      ≤ u + h * (φmax * (Abar + η)) := by
  have hden : 0 < max (v - u) (ℓ * d) := lt_max_of_lt_right (mul_pos hℓ hd)
  have hq : 0 ≤ d * (u - lo) / max (v - u) (ℓ * d) :=
    div_nonneg (mul_nonneg hd.le (by linarith)) hden.le
  have hζη : ζ ≤ η := (le_abs_self ζ).trans hζ
  have hF : A - d * (u - lo) / max (v - u) (ℓ * d) + ζ ≤ Abar + η := by linarith
  have h1 : f u * (A - d * (u - lo) / max (v - u) (ℓ * d) + ζ) ≤ φmax * (Abar + η) :=
    (mul_le_mul_of_nonneg_left hF hf0).trans (mul_le_mul_of_nonneg_right hfu hAη)
  have h2 : h * f u * (A - d * (u - lo) / max (v - u) (ℓ * d) + ζ) ≤ h * (φmax * (Abar + η)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hh
  have h3 : 0 ≤ h * (φmax * (Abar + η)) := mul_nonneg hh (mul_nonneg (hf0.trans hfu) hAη)
  exact clip_le_max.trans (max_le (by linarith) (by linarith))

/-- **Lower one-step barrier**: if the increment of the profile is at least `m₀ d` with
`ℓ ≤ m₀`, the floor is inactive and the field is at least `−(u − lo)/m₀ ≥ −R/m₀`, so the
projected step lowers the price by at most `h φmax (R/m₀ + η)`. -/
theorem metric_update_ge {lo C A d ℓ h ζ η u v φmax m₀ R : ℝ} {f : ℝ → ℝ}
    (hd : 0 < d) (hm₀ : 0 < m₀) (hℓm : ℓ ≤ m₀) (hh : 0 ≤ h) (hlo : lo ≤ u) (huC : u ≤ C)
    (hR : u - lo ≤ R) (hf0 : 0 ≤ f u) (hfu : f u ≤ φmax) (hA : 0 ≤ A) (hζ : |ζ| ≤ η)
    (hgap : m₀ * d ≤ v - u) :
    u - h * (φmax * (R / m₀ + η))
      ≤ clip lo C (u + h * f u * (A - d * (u - lo) / max (v - u) (ℓ * d) + ζ)) := by
  have hm₀d : 0 < m₀ * d := mul_pos hm₀ hd
  have hmax : max (v - u) (ℓ * d) = v - u :=
    max_eq_left ((mul_le_mul_of_nonneg_right hℓm hd.le).trans hgap)
  have hvu : 0 < v - u := hm₀d.trans_le hgap
  have hq : d * (u - lo) / (v - u) ≤ R / m₀ := by
    rw [div_le_div_iff₀ hvu hm₀]
    have h1 : d * (u - lo) * m₀ ≤ d * R * m₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR hd.le) hm₀.le
    have h2 : R * (m₀ * d) ≤ R * (v - u) :=
      mul_le_mul_of_nonneg_left hgap ((sub_nonneg.2 hlo).trans hR)
    nlinarith
  have hζη : -η ≤ ζ := by have := neg_abs_le ζ; linarith
  have hR0 : 0 ≤ R := (sub_nonneg.2 hlo).trans hR
  have hη0 : 0 ≤ η := (abs_nonneg ζ).trans hζ
  have hΛ0 : 0 ≤ R / m₀ + η := add_nonneg (div_nonneg hR0 hm₀.le) hη0
  have hF : -(R / m₀ + η) ≤ A - d * (u - lo) / max (v - u) (ℓ * d) + ζ := by
    rw [hmax]
    linarith
  have h1 : -(φmax * (R / m₀ + η)) ≤ f u * (A - d * (u - lo) / max (v - u) (ℓ * d) + ζ) := by
    have e1 : -(φmax * (R / m₀ + η)) ≤ -(f u * (R / m₀ + η)) :=
      neg_le_neg (mul_le_mul_of_nonneg_right hfu hΛ0)
    have e2 : f u * -(R / m₀ + η) ≤ f u * (A - d * (u - lo) / max (v - u) (ℓ * d) + ζ) :=
      mul_le_mul_of_nonneg_left hF hf0
    linarith
  have h2 : -(h * (φmax * (R / m₀ + η)))
      ≤ h * f u * (A - d * (u - lo) / max (v - u) (ℓ * d) + ζ) := by
    rw [mul_assoc, ← mul_neg]
    exact mul_le_mul_of_nonneg_left h1 hh
  have h3 : 0 ≤ h * (φmax * (R / m₀ + η)) :=
    mul_nonneg hh (mul_nonneg (hf0.trans hfu) hΛ0)
  exact le_clip (by linarith) (by linarith)

end Barriers

/-! ### Discrete consistency -/

section DiscreteConsistency

variable {f : ℝ → ℝ} {lo C R d ℓ h Abar L φmin φmax : ℝ}

/-- **Discrete consistency, sub side.**  One projected metric step
`w = clip lo C (u + h f(u) (A − d (u − lo)/max (v − u) (ℓ d) + ζ))` from feasible prices
`lo ≤ u ≤ C`, `v ≤ C`, on a cell satisfying `MetricCell`, with `0 ≤ A`, `|A + ζ| ≤ Ā` and
`|ζ| ≤ η`.  If the test values `ψ₀, ψ₁` (old time, at `k` and `k + 1`) and `ψ₁'` (new time, at
`k`) touch from above at the new point (`u − ψ₀ ≤ w − ψ₁'`, `v − ψ₁ ≤ w − ψ₁'`), then with the
capped test value `x̂ = min (w − ψ₁' + ψ₀) C ≥ lo`:
`(ψ₁' − ψ₀)/h ≤ f(x̂) (A + η)`, and above the anchor (`lo < w`)
`(ψ₁' − ψ₀)/h ≤ f(x̂) (A + η − (x̂ − lo)/max ((ψ₁ − ψ₀)/d) ℓ)`. -/
theorem metric_sub_step (hc : MetricCell f lo C R d ℓ h Abar L φmin φmax) (hh : 0 < h)
    {A ζ η u v w ψ₀ ψ₁ ψ₁' : ℝ} (ha : |A + ζ| ≤ Abar) (hA : 0 ≤ A) (hζ : |ζ| ≤ η)
    (hlo : lo ≤ u) (huC : u ≤ C) (hvC : v ≤ C)
    (hw : w = clip lo C (u + h * f u * (A - d * (u - lo) / max (v - u) (ℓ * d) + ζ)))
    (hu : u - ψ₀ ≤ w - ψ₁') (hv : v - ψ₁ ≤ w - ψ₁') :
    lo ≤ min (w - ψ₁' + ψ₀) C ∧
      (ψ₁' - ψ₀) / h ≤ f (min (w - ψ₁' + ψ₀) C) * (A + η) ∧
      (lo < w → (ψ₁' - ψ₀) / h ≤ f (min (w - ψ₁' + ψ₀) C) *
        (A + η - (min (w - ψ₁' + ψ₀) C - lo) / max ((ψ₁ - ψ₀) / d) ℓ)) := by
  obtain ⟨x, hx⟩ : ∃ x, x = min (w - ψ₁' + ψ₀) C := ⟨_, rfl⟩
  rw [← hx]
  have hd := hc.d_pos
  have hℓd : 0 < ℓ * d := mul_pos hc.ℓ_pos hd
  have hux : u ≤ x := hx ▸ le_min (by linarith) huC
  have hxC : x ≤ C := hx ▸ min_le_right _ _
  have hxM : x ≤ w - ψ₁' + ψ₀ := hx ▸ min_le_left _ _
  have hlox : lo ≤ x := hlo.trans hux
  have hfx0 : 0 ≤ f x := hc.nonneg hlox hxC
  -- the raised right neighbour `ỹ = x̂ + max (v − x̂) (ψ₁ − ψ₀) ≥ v`
  have hvy : v ≤ x + max (v - x) (ψ₁ - ψ₀) := by
    have := le_max_left (v - x) (ψ₁ - ψ₀)
    linarith
  -- its floored denominator is that of the test profile
  have hgap : v - x ≤ max (ψ₁ - ψ₀) (ℓ * d) := by
    rcases le_total (w - ψ₁' + ψ₀) C with h1 | h1
    · rw [hx, min_eq_left h1]
      exact le_max_of_le_left (by linarith)
    · rw [hx, min_eq_right h1]
      exact le_max_of_le_right (by linarith)
  have hden : max (x + max (v - x) (ψ₁ - ψ₀) - x) (ℓ * d) = max (ψ₁ - ψ₀) (ℓ * d) := by
    rw [add_sub_cancel_left, max_assoc, max_eq_right hgap]
  have hmono := hc.mono ha hlo hux hxC hvC hvy
  rw [hden, floor_quot_eq (x := x - lo) hd] at hmono
  rw [← metric_update_eq] at hmono
  -- notation for the floored quotient of the test profile
  obtain ⟨F, hF⟩ : ∃ F, F = (x - lo) / max ((ψ₁ - ψ₀) / d) ℓ := ⟨_, rfl⟩
  rw [← hF] at hmono ⊢
  have hF0 : 0 ≤ F := hF ▸ div_nonneg (by linarith) (lt_max_of_lt_right hc.ℓ_pos).le
  have hζη : ζ ≤ η := (le_abs_self ζ).trans hζ
  have key : lo < w → ψ₁' - ψ₀ ≤ h * (f x * (A + ζ - F)) := by
    intro hlw
    have hw1 : w ≤ u + h * f u * (A - d * (u - lo) / max (v - u) (ℓ * d) + ζ) := by
      rw [hw] at hlw ⊢
      exact clip_le_of_lo_lt hlw
    have e : x + h * f x * (A + ζ - F) = x + h * (f x * (A + ζ - F)) := by ring
    linarith
  have hη' : f x * (A + ζ - F) ≤ f x * (A + η - F) :=
    mul_le_mul_of_nonneg_left (by linarith) hfx0
  have hη'' : f x * (A + η - F) ≤ f x * (A + η) :=
    mul_le_mul_of_nonneg_left (by linarith) hfx0
  refine ⟨hlox, ?_, fun hlw ↦ ?_⟩
  · rcases lt_or_ge lo w with hlw | hlw
    · rw [div_le_iff₀ hh]
      have := key hlw
      nlinarith
    · -- the projection is at the anchor: the test profile does not increase in time
      have hwlo : w = lo := le_antisymm hlw (hw ▸ lo_le_clip)
      have h1 : ψ₁' - ψ₀ ≤ 0 := by linarith
      have h2 : (ψ₁' - ψ₀) / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 hh.le
      have h3 : 0 ≤ f x * (A + η) := mul_nonneg hfx0 (by linarith [(abs_nonneg ζ).trans hζ])
      linarith
  · rw [div_le_iff₀ hh]
    have := key hlw
    nlinarith

/-- **Discrete consistency, super side.**  One projected metric step as in `metric_sub_step`,
now with the test values touching from below at the new point (`w − ψ₁' ≤ u − ψ₀`,
`w − ψ₁' ≤ v − ψ₁`) and the cap inactive (`w < C`).  The test value at `k` is raised to the
anchor, `p = max (w − ψ₁' + ψ₀) lo`; it lies below the iterate, so
`f(p) (A − η − (p − lo)/max ((ψ₁ − ψ₀)/d) ℓ) ≤ (ψ₁' − ψ₀)/h`. -/
theorem metric_super_step (hc : MetricCell f lo C R d ℓ h Abar L φmin φmax) (hh : 0 < h)
    {A ζ η u v w ψ₀ ψ₁ ψ₁' : ℝ} (ha : |A + ζ| ≤ Abar) (hζ : |ζ| ≤ η)
    (hlo : lo ≤ u) (huC : u ≤ C) (hvC : v ≤ C)
    (hw : w = clip lo C (u + h * f u * (A - d * (u - lo) / max (v - u) (ℓ * d) + ζ)))
    (hu : w - ψ₁' ≤ u - ψ₀) (hv : w - ψ₁' ≤ v - ψ₁) (hwC : w < C) :
    f (max (w - ψ₁' + ψ₀) lo) *
        (A - η - (max (w - ψ₁' + ψ₀) lo - lo) / max ((ψ₁ - ψ₀) / d) ℓ)
      ≤ (ψ₁' - ψ₀) / h := by
  obtain ⟨p, hp⟩ : ∃ p, p = max (w - ψ₁' + ψ₀) lo := ⟨_, rfl⟩
  rw [← hp]
  have hd := hc.d_pos
  have hpu : p ≤ u := hp ▸ max_le (by linarith) hlo
  have hlop : lo ≤ p := hp ▸ le_max_right _ _
  have hpM : w - ψ₁' + ψ₀ ≤ p := hp ▸ le_max_left _ _
  have hpC : p ≤ C := hpu.trans huC
  have hfp0 : 0 ≤ f p := hc.nonneg hlop hpC
  have hyv : ψ₁ + (w - ψ₁') ≤ v := by linarith
  have hyC : ψ₁ + (w - ψ₁') ≤ C := hyv.trans hvC
  have hmono := hc.mono ha hlop hpu huC hyC hyv
  -- the floored quotient of the raised test value is that of the test profile
  have hnum : d * (p - lo) / max (ψ₁ + (w - ψ₁') - p) (ℓ * d)
      = d * (p - lo) / max (ψ₁ - ψ₀) (ℓ * d) := by
    rcases le_total lo (w - ψ₁' + ψ₀) with h1 | h1
    · have e : p = w - ψ₁' + ψ₀ := hp.trans (max_eq_left h1)
      congr 2
      rw [e]
      ring
    · have e : p = lo := hp.trans (max_eq_right h1)
      rw [e, sub_self, mul_zero, zero_div, zero_div]
  rw [hnum, floor_quot_eq (x := p - lo) hd] at hmono
  rw [← metric_update_eq] at hmono
  obtain ⟨F, hF⟩ : ∃ F, F = (p - lo) / max ((ψ₁ - ψ₀) / d) ℓ := ⟨_, rfl⟩
  rw [← hF] at hmono ⊢
  -- the cap is inactive, so the step is not below the unprojected update
  have hwge : u + h * f u * (A - d * (u - lo) / max (v - u) (ℓ * d) + ζ) ≤ w := by
    rw [hw] at hwC ⊢
    exact le_clip_of_lt_hi hwC
  have hζη : -η ≤ ζ := by have := neg_abs_le ζ; linarith
  have key : h * (f p * (A + ζ - F)) ≤ ψ₁' - ψ₀ := by
    have e : p + h * f p * (A + ζ - F) = p + h * (f p * (A + ζ - F)) := by ring
    linarith
  have hη' : f p * (A - η - F) ≤ f p * (A + ζ - F) :=
    mul_le_mul_of_nonneg_left (by linarith) hfp0
  rw [le_div_iff₀ hh]
  nlinarith

end DiscreteConsistency

/-! ### Limits of the discrete inequalities -/

section Limits

/-- **Limit of the metric sub-side inequality.**  If eventually
`D_t ≤ f (A + η − (Z − μ)/max(D_c, ℓ))` with weights `f > 0`, `f → f₀ > 0`, and the other
data converge as in `sub_ineq_of_tendsto` with `μ₀ < U`, then `d > 0` and
`a ≤ f₀ (A₀ − (U − μ₀)/d)`. -/
theorem metric_sub_ineq_of_tendsto {Dt Dc Z μs As ηs ℓs fs : ℕ → ℝ} {a d U μ₀ A₀ f₀ : ℝ}
    (hDt : Tendsto Dt atTop (𝓝 a)) (hDc : Tendsto Dc atTop (𝓝 d)) (hZ : Tendsto Z atTop (𝓝 U))
    (hμ : Tendsto μs atTop (𝓝 μ₀)) (hA : Tendsto As atTop (𝓝 A₀))
    (hη : Tendsto ηs atTop (𝓝 0)) (hℓ : Tendsto ℓs atTop (𝓝 0)) (hℓpos : ∀ i, 0 < ℓs i)
    (hf : Tendsto fs atTop (𝓝 f₀)) (hf₀ : 0 < f₀) (hfpos : ∀ i, 0 < fs i) (hU : μ₀ < U)
    (hineq : ∀ᶠ i in atTop, Dt i ≤ fs i * (As i + ηs i - (Z i - μs i) / max (Dc i) (ℓs i))) :
    0 < d ∧ a ≤ f₀ * (A₀ - (U - μ₀) / d) := by
  have hDt' : Tendsto (fun i ↦ Dt i / fs i) atTop (𝓝 (a / f₀)) := hDt.div hf hf₀.ne'
  obtain ⟨hd, hle⟩ := sub_ineq_of_tendsto hDt' hDc hZ hμ hA hη hℓ hℓpos hU
    (hineq.mono fun i hi ↦ (div_le_iff₀' (hfpos i)).2 hi)
  exact ⟨hd, (div_le_iff₀' hf₀).1 hle⟩

/-- **Limit of the metric super-side inequality.**  If eventually
`f (A − η − (max(Z, μ) − μ)/max(D_c, ℓ)) ≤ D_t` with weights `f > 0`, `f → f₀ > 0`, and the
other data converge as in `super_ineq_of_tendsto`, then `f₀ (A₀ − (L − μ₀)/d) ≤ a`. -/
theorem metric_super_ineq_of_tendsto {Dt Dc Z μs As ηs ℓs fs : ℕ → ℝ} {a d L μ₀ A₀ f₀ : ℝ}
    (hDt : Tendsto Dt atTop (𝓝 a)) (hDc : Tendsto Dc atTop (𝓝 d)) (hZ : Tendsto Z atTop (𝓝 L))
    (hμ : Tendsto μs atTop (𝓝 μ₀)) (hA : Tendsto As atTop (𝓝 A₀))
    (hη : Tendsto ηs atTop (𝓝 0)) (hℓ : Tendsto ℓs atTop (𝓝 0)) (hd : 0 < d) (hL : μ₀ ≤ L)
    (hf : Tendsto fs atTop (𝓝 f₀)) (hf₀ : 0 < f₀) (hfpos : ∀ i, 0 < fs i)
    (hineq : ∀ᶠ i in atTop,
      fs i * (As i - ηs i - (max (Z i) (μs i) - μs i) / max (Dc i) (ℓs i)) ≤ Dt i) :
    f₀ * (A₀ - (L - μ₀) / d) ≤ a := by
  have hDt' : Tendsto (fun i ↦ Dt i / fs i) atTop (𝓝 (a / f₀)) := hDt.div hf hf₀.ne'
  have hle := super_ineq_of_tendsto hDt' hDc hZ hμ hA hη hℓ hd hL
    (hineq.mono fun i hi ↦ (le_div_iff₀' (hfpos i)).2 hi)
  exact (le_div_iff₀' hf₀).1 hle

end Limits

/-! ### Limits along discrete extremisers -/

section SequenceLimits

/-- **The metric sub-side limit.**  Along old times `s → t₀`, steps `H → 0`, costs
`x < x'` with `x, x' → c₀ < 1` and values `w → U ≤ μ(1)`, the discrete inequalities of
`metric_sub_step` pass to the limit: the anchor clause `ψ_t ≤ φ(c₀, μ(c₀)) A(c₀)` if
`U ≤ μ(c₀)`, and if `U > μ(c₀)` the test slope is positive and
`ψ_t + φ(c₀, U) H(c₀, U, ψ_c) ≤ 0`. -/
theorem PricingGame.metric_sub_limit (G : PricingGame) {φ : ℝ → ℝ → ℝ} {φmin φmax L : ℝ}
    (hφ : SeparableMetric G.μ φ φmin φmax L) {ψ ψt ψc : ℝ → ℝ → ℝ}
    (hψt : ∀ s x : ℝ, HasDerivAt (fun σ ↦ ψ σ x) (ψt s x) s)
    (hψc : ∀ s x : ℝ, HasDerivAt (fun y ↦ ψ s y) (ψc s x) x)
    (hψtc : Continuous (fun z : ℝ × ℝ ↦ ψt z.1 z.2))
    (hψcc : Continuous (fun z : ℝ × ℝ ↦ ψc z.1 z.2))
    {t₀ c₀ U : ℝ} (hc : c₀ ∈ Ico (0:ℝ) 1) (hU1 : U ≤ G.μ 1)
    {s H x x' w ℓs ηs : ℕ → ℝ} (hH : ∀ i, 0 < H i) (hHt : Tendsto H atTop (𝓝 0))
    (hs : Tendsto s atTop (𝓝 t₀)) (hx : Tendsto x atTop (𝓝 c₀))
    (hx' : Tendsto x' atTop (𝓝 c₀)) (hxx : ∀ i, x i < x' i) (hxI : ∀ i, x i ∈ Icc (0:ℝ) 1)
    (hw : Tendsto w atTop (𝓝 U)) (hℓpos : ∀ i, 0 < ℓs i) (hℓ : Tendsto ℓs atTop (𝓝 0))
    (hη : Tendsto ηs atTop (𝓝 0))
    (hmem : ∀ i, G.μ (x i) ≤ min (w i - ψ (s i + H i) (x i) + ψ (s i) (x i)) (G.μ 1))
    (hineq1 : ∀ i, (ψ (s i + H i) (x i) - ψ (s i) (x i)) / H i
      ≤ φ (x i) (min (w i - ψ (s i + H i) (x i) + ψ (s i) (x i)) (G.μ 1)) * (G.A (x i) + ηs i))
    (hineq2 : ∀ i, G.μ (x i) < w i → (ψ (s i + H i) (x i) - ψ (s i) (x i)) / H i
      ≤ φ (x i) (min (w i - ψ (s i + H i) (x i) + ψ (s i) (x i)) (G.μ 1)) *
        (G.A (x i) + ηs i - (min (w i - ψ (s i + H i) (x i) + ψ (s i) (x i)) (G.μ 1)
            - G.μ (x i)) /
          max ((ψ (s i) (x' i) - ψ (s i) (x i)) / (G.X (x' i) - G.X (x i))) (ℓs i))) :
    (G.μ c₀ < U →
      0 < ψc t₀ c₀ ∧ ψt t₀ c₀ + φ c₀ U * singularH G.A G.B G.μ c₀ U (ψc t₀ c₀) ≤ 0) ∧
    (U ≤ G.μ c₀ → ψt t₀ c₀ ≤ φ c₀ (G.μ c₀) * G.A c₀) := by
  have hs1 : Tendsto (fun i ↦ s i + H i) atTop (𝓝 t₀) := by simpa using hs.add hHt
  have hDt := gridLimit_tendsto_time (b := fun i ↦ s i + H i) hψt hψtc hH (fun i ↦ by ring) hs
    hs1 hx
  have hDc := G.gridLimit_tendsto_space hψc hψcc hxx hs hx hx' hc
  have hψcont := testFun_continuous hψt hψc hψtc hψcc
  have hψ1 : Tendsto (fun i ↦ ψ (s i + H i) (x i)) atTop (𝓝 (ψ t₀ c₀)) :=
    (hψcont.tendsto (t₀, c₀)).comp (hs1.prodMk_nhds hx)
  have hψ0 : Tendsto (fun i ↦ ψ (s i) (x i)) atTop (𝓝 (ψ t₀ c₀)) :=
    (hψcont.tendsto (t₀, c₀)).comp (hs.prodMk_nhds hx)
  have hZ : Tendsto (fun i ↦ w i - ψ (s i + H i) (x i) + ψ (s i) (x i)) atTop (𝓝 U) := by
    have := (hw.sub hψ1).add hψ0
    rwa [sub_add_cancel] at this
  have hX : Tendsto (fun i ↦ min (w i - ψ (s i + H i) (x i) + ψ (s i) (x i)) (G.μ 1)) atTop
      (𝓝 U) := by
    have := hZ.min (tendsto_const_nhds (x := G.μ 1))
    rwa [min_eq_left hU1] at this
  have hμt : Tendsto (fun i ↦ G.μ (x i)) atTop (𝓝 (G.μ c₀)) :=
    (G.hμc c₀ (Ico_subset_Icc_self hc)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx (Eventually.of_forall hxI))
  have hAt : Tendsto (fun i ↦ G.A (x i)) atTop (𝓝 (G.A c₀)) :=
    (G.hAc c₀ (Ico_subset_Icc_self hc)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx (Eventually.of_forall hxI))
  have hUμ : G.μ c₀ ≤ U := le_of_tendsto_of_tendsto' hμt hX hmem
  have hK : ∀ i, (x i, min (w i - ψ (s i + H i) (x i) + ψ (s i) (x i)) (G.μ 1))
      ∈ feasibleRegion G.μ := fun i ↦ ⟨hxI i, hmem i, min_le_right _ _⟩
  have hK₀ : ((c₀, U) : ℝ × ℝ) ∈ feasibleRegion G.μ := ⟨Ico_subset_Icc_self hc, hUμ, hU1⟩
  have hφt : Tendsto (fun i ↦ φ (x i) (min (w i - ψ (s i + H i) (x i) + ψ (s i) (x i)) (G.μ 1)))
      atTop (𝓝 (φ c₀ U)) :=
    (hφ.cont (c₀, U) hK₀).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hx.prodMk_nhds hX)
        (Eventually.of_forall hK))
  have hφpos : ∀ i, 0 < φ (x i) (min (w i - ψ (s i + H i) (x i) + ψ (s i) (x i)) (G.μ 1)) :=
    fun i ↦ hφ.min_pos.trans_le (hφ.lower _ (hxI i) _ (hmem i) (min_le_right _ _))
  have hφ₀ : 0 < φ c₀ U := hφ.min_pos.trans_le (hφ.lower c₀ (Ico_subset_Icc_self hc) U hUμ hU1)
  refine ⟨fun hU ↦ ?_, fun hU ↦ ?_⟩
  · have hev : ∀ᶠ i in atTop, G.μ (x i) < w i := by
      have := (hw.sub hμt).eventually (lt_mem_nhds (sub_pos.2 hU))
      filter_upwards [this] with i hi
      linarith
    obtain ⟨hd, hle⟩ := metric_sub_ineq_of_tendsto hDt hDc hX hμt hAt hη hℓ hℓpos hφt hφ₀
      hφpos hU (hev.mono fun i hi ↦ hineq2 i hi)
    have hBpos : 0 < G.B c₀ := G.hBpos c₀ hc
    have hψc0 : 0 < ψc t₀ c₀ := by
      have := mul_pos hd hBpos
      rwa [div_mul_cancel₀ _ hBpos.ne'] at this
    refine ⟨hψc0, ?_⟩
    have e : (U - G.μ c₀) / (ψc t₀ c₀ / G.B c₀) = G.B c₀ * (U - G.μ c₀) / ψc t₀ c₀ := by
      rw [div_div_eq_mul_div, mul_comm (U - G.μ c₀) (G.B c₀)]
    rw [e] at hle
    unfold singularH
    have e2 : φ c₀ U * (-G.A c₀ + G.B c₀ * (U - G.μ c₀) / ψc t₀ c₀)
        = -(φ c₀ U * (G.A c₀ - G.B c₀ * (U - G.μ c₀) / ψc t₀ c₀)) := by ring
    linarith
  · have hUeq : U = G.μ c₀ := le_antisymm hU hUμ
    have := le_of_tendsto_of_tendsto' hDt (hφt.mul (hAt.add hη)) hineq1
    rw [add_zero, hUeq] at this
    exact this

/-- **The metric super-side limit.**  Along old times `s → t₀`, steps `H → 0`, costs
`x < x'` with `x, x' → c₀ < 1` and values `w → U ∈ [μ(c₀), μ(1)]`, with positive test slope,
the cap is eventually inactive and the inequalities of `metric_super_step` pass to the limit
`ψ_t + φ(c₀, U) H(c₀, U, ψ_c) ≥ 0`. -/
theorem PricingGame.metric_super_limit (G : PricingGame) {φ : ℝ → ℝ → ℝ} {φmin φmax L : ℝ}
    (hφ : SeparableMetric G.μ φ φmin φmax L) {ψ ψt ψc : ℝ → ℝ → ℝ}
    (hψt : ∀ s x : ℝ, HasDerivAt (fun σ ↦ ψ σ x) (ψt s x) s)
    (hψc : ∀ s x : ℝ, HasDerivAt (fun y ↦ ψ s y) (ψc s x) x)
    (hψtc : Continuous (fun z : ℝ × ℝ ↦ ψt z.1 z.2))
    (hψcc : Continuous (fun z : ℝ × ℝ ↦ ψc z.1 z.2))
    {t₀ c₀ U : ℝ} (hc : c₀ ∈ Ico (0:ℝ) 1) (hUμ : G.μ c₀ ≤ U) (hU1 : U ≤ G.μ 1)
    (hψc₀ : 0 < ψc t₀ c₀)
    {s H x x' w ℓs ηs : ℕ → ℝ} (hH : ∀ i, 0 < H i) (hHt : Tendsto H atTop (𝓝 0))
    (hs : Tendsto s atTop (𝓝 t₀)) (hx : Tendsto x atTop (𝓝 c₀))
    (hx' : Tendsto x' atTop (𝓝 c₀)) (hxx : ∀ i, x i < x' i) (hxI : ∀ i, x i ∈ Icc (0:ℝ) 1)
    (hw : Tendsto w atTop (𝓝 U)) (hℓ : Tendsto ℓs atTop (𝓝 0)) (hη : Tendsto ηs atTop (𝓝 0))
    (hmem : ∀ i, max (w i - ψ (s i + H i) (x i) + ψ (s i) (x i)) (G.μ (x i)) ≤ G.μ 1)
    (hineq : ∀ i, 0 < ψ (s i + H i) (x' i) - ψ (s i + H i) (x i) →
      φ (x i) (max (w i - ψ (s i + H i) (x i) + ψ (s i) (x i)) (G.μ (x i))) *
          (G.A (x i) - ηs i - (max (w i - ψ (s i + H i) (x i) + ψ (s i) (x i)) (G.μ (x i))
              - G.μ (x i)) /
            max ((ψ (s i) (x' i) - ψ (s i) (x i)) / (G.X (x' i) - G.X (x i))) (ℓs i))
        ≤ (ψ (s i + H i) (x i) - ψ (s i) (x i)) / H i) :
    0 ≤ ψt t₀ c₀ + φ c₀ U * singularH G.A G.B G.μ c₀ U (ψc t₀ c₀) := by
  have hs1 : Tendsto (fun i ↦ s i + H i) atTop (𝓝 t₀) := by simpa using hs.add hHt
  have hDt := gridLimit_tendsto_time (b := fun i ↦ s i + H i) hψt hψtc hH (fun i ↦ by ring) hs
    hs1 hx
  have hDc := G.gridLimit_tendsto_space hψc hψcc hxx hs hx hx' hc
  have hψcont := testFun_continuous hψt hψc hψtc hψcc
  have hψ1 : Tendsto (fun i ↦ ψ (s i + H i) (x i)) atTop (𝓝 (ψ t₀ c₀)) :=
    (hψcont.tendsto (t₀, c₀)).comp (hs1.prodMk_nhds hx)
  have hψ0 : Tendsto (fun i ↦ ψ (s i) (x i)) atTop (𝓝 (ψ t₀ c₀)) :=
    (hψcont.tendsto (t₀, c₀)).comp (hs.prodMk_nhds hx)
  have hZ : Tendsto (fun i ↦ w i - ψ (s i + H i) (x i) + ψ (s i) (x i)) atTop (𝓝 U) := by
    have := (hw.sub hψ1).add hψ0
    rwa [sub_add_cancel] at this
  have hμt : Tendsto (fun i ↦ G.μ (x i)) atTop (𝓝 (G.μ c₀)) :=
    (G.hμc c₀ (Ico_subset_Icc_self hc)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx (Eventually.of_forall hxI))
  have hAt : Tendsto (fun i ↦ G.A (x i)) atTop (𝓝 (G.A c₀)) :=
    (G.hAc c₀ (Ico_subset_Icc_self hc)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx (Eventually.of_forall hxI))
  have hP : Tendsto (fun i ↦ max (w i - ψ (s i + H i) (x i) + ψ (s i) (x i)) (G.μ (x i)))
      atTop (𝓝 U) := by
    have := hZ.max hμt
    rwa [max_eq_left hUμ] at this
  have hK : ∀ i, (x i, max (w i - ψ (s i + H i) (x i) + ψ (s i) (x i)) (G.μ (x i)))
      ∈ feasibleRegion G.μ := fun i ↦ ⟨hxI i, le_max_right _ _, hmem i⟩
  have hK₀ : ((c₀, U) : ℝ × ℝ) ∈ feasibleRegion G.μ := ⟨Ico_subset_Icc_self hc, hUμ, hU1⟩
  have hφt : Tendsto (fun i ↦ φ (x i) (max (w i - ψ (s i + H i) (x i) + ψ (s i) (x i))
      (G.μ (x i)))) atTop (𝓝 (φ c₀ U)) :=
    (hφ.cont (c₀, U) hK₀).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hx.prodMk_nhds hP)
        (Eventually.of_forall hK))
  have hφpos : ∀ i, 0 < φ (x i) (max (w i - ψ (s i + H i) (x i) + ψ (s i) (x i))
      (G.μ (x i))) :=
    fun i ↦ hφ.min_pos.trans_le (hφ.lower _ (hxI i) _ (le_max_right _ _) (hmem i))
  have hφ₀ : 0 < φ c₀ U := hφ.min_pos.trans_le (hφ.lower c₀ (Ico_subset_Icc_self hc) U hUμ hU1)
  have hBpos : 0 < G.B c₀ := G.hBpos c₀ hc
  -- the cap is eventually inactive: the test slope at the new time is positive
  have hcapq := tendsto_slope_snd hψc hψcc hxx hs1 hx hx'
  have hev : ∀ᶠ i in atTop, 0 < ψ (s i + H i) (x' i) - ψ (s i + H i) (x i) := by
    filter_upwards [hcapq.eventually (lt_mem_nhds hψc₀)] with i hi
    exact (div_pos_iff_of_pos_right (sub_pos.2 (hxx i))).1 hi
  have hle := metric_super_ineq_of_tendsto hDt hDc hZ hμt hAt hη hℓ (div_pos hψc₀ hBpos) hUμ
    hφt hφ₀ hφpos (hev.mono fun i hi ↦ hineq i hi)
  have e : (U - G.μ c₀) / (ψc t₀ c₀ / G.B c₀) = G.B c₀ * (U - G.μ c₀) / ψc t₀ c₀ := by
    rw [div_div_eq_mul_div, mul_comm (U - G.μ c₀) (G.B c₀)]
  rw [e] at hle
  unfold singularH
  have e2 : φ c₀ U * (-G.A c₀ + G.B c₀ * (U - G.μ c₀) / ψc t₀ c₀)
      = -(φ c₀ U * (G.A c₀ - G.B c₀ * (U - G.μ c₀) / ψc t₀ c₀)) := by ring
  linarith

end SequenceLimits

end MobiusPricingGames
