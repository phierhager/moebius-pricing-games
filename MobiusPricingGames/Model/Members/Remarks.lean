/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib

/-!
# Remarks on the coefficients

Paper: Proposition 2.3, Table 1, Theorem 1(iii).

* `lossCoordinate_family` — for an integer `p ≥ 1`, the change of type `c = 1 − (1 − x)^{1/p}`
  maps the coefficients of the uniform first-price auction with `p + 1` bidders,
  `A = (1−c)^p`, `B = p (1−c)^{p−1}`, `μ(c) = c`, to `A = 1 − x`, `B · dc/dx = 1` and
  `μ = 1 − (1 − x)^{1/p}`: the coefficients of the optimality family of Theorem 1(ii).
* `power_class_of_lipschitz_gap` — if `A ≥ f₋^p (1−c)^p` and the cost gap satisfies
  `w(c) ≤ L (1−c)`, then `A ≥ (f₋/L)^p w^p`.
-/

namespace MobiusPricingGames

open Set

/-- **The optimality family is the uniform first-price auction in the loss coordinate.** -/
theorem lossCoordinate_family {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    let c : ℝ := 1 - (1 - x) ^ (1 / (p : ℝ))
    (1 - c) ^ p = 1 - x ∧
    HasDerivAt (fun y : ℝ ↦ 1 - (1 - y) ^ (1 / (p : ℝ)))
      ((1 / (p : ℝ)) * (1 - x) ^ (1 / (p : ℝ) - 1)) x ∧
    (p : ℝ) * (1 - c) ^ (p - 1) * ((1 / (p : ℝ)) * (1 - x) ^ (1 / (p : ℝ) - 1)) = 1 := by
  intro c
  have h1x : 0 < 1 - x := by linarith [hx.2]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hc : 1 - c = (1 - x) ^ (1 / (p : ℝ)) := by simp [c]
  refine ⟨?_, ?_, ?_⟩
  · rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul h1x.le]
    field_simp
    simp
  · have h := ((hasDerivAt_id' x).const_sub 1).rpow_const (p := 1 / (p : ℝ)) (Or.inl h1x.ne')
    have h2 := h.const_sub 1
    exact h2.congr_deriv (by ring)
  · rw [hc]
    have e1 : ((1 - x) ^ (1 / (p : ℝ))) ^ (p - 1) = (1 - x) ^ ((1 / (p : ℝ)) * ((p - 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1x.le]
    rw [e1]
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp]
      simp
    rw [hcast]
    have e2 : (1 - x) ^ ((1 / (p : ℝ)) * ((p : ℝ) - 1)) * (1 - x) ^ (1 / (p : ℝ) - 1) =
        (1 - x) ^ ((0 : ℝ)) := by
      rw [← Real.rpow_add h1x]
      congr 1
      field_simp
      ring
    calc (p : ℝ) * (1 - x) ^ (1 / (p : ℝ) * ((p : ℝ) - 1)) *
          (1 / (p : ℝ) * (1 - x) ^ (1 / (p : ℝ) - 1))
        = ((p : ℝ) * (1 / (p : ℝ))) * ((1 - x) ^ (1 / (p : ℝ) * ((p : ℝ) - 1)) *
            (1 - x) ^ (1 / (p : ℝ) - 1)) := by ring
      _ = 1 := by rw [e2, Real.rpow_zero]; field_simp

/-- **Power class of a cost-Lipschitz anchor.** -/
theorem power_class_of_lipschitz_gap {p : ℕ} {fm L A w c : ℝ} (hfm : 0 ≤ fm) (hL : 0 < L)
    (hw0 : 0 ≤ w) (hA : fm ^ p * (1 - c) ^ p ≤ A) (hw : w ≤ L * (1 - c)) :
    (fm / L) ^ p * w ^ p ≤ A := by
  have h1 : w / L ≤ 1 - c := by rw [div_le_iff₀ hL]; linarith
  have h2 : (w / L) ^ p ≤ (1 - c) ^ p := pow_le_pow_left₀ (div_nonneg hw0 hL.le) h1 p
  have h3 : (fm / L) ^ p * w ^ p = fm ^ p * (w / L) ^ p := by rw [div_pow, div_pow]; ring
  rw [h3]
  exact (mul_le_mul_of_nonneg_left h2 (pow_nonneg hfm p)).trans hA

end MobiusPricingGames
