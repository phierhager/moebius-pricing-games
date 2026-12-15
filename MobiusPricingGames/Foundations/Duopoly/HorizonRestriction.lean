/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import MobiusPricingGames.Foundations.Viscosity.Basic

/-!
# Restriction to shorter horizons, and the global-in-time solution
-/

namespace MobiusPricingGames.Foundations

open Set Filter Topology

/-! ### The one-sided quadratic penalty -/

section Penalty

/-- `x ↦ (x₊)²`: continuously differentiable, nondecreasing, vanishing on the
nonpositive axis. -/
noncomputable def posPartSq (x : ℝ) : ℝ := if 0 ≤ x then x ^ 2 else 0

theorem posPartSq_nonneg (x : ℝ) : 0 ≤ posPartSq x := by
  unfold posPartSq
  split <;> positivity

theorem posPartSq_eq_zero {x : ℝ} (hx : x ≤ 0) : posPartSq x = 0 := by
  unfold posPartSq
  rcases eq_or_lt_of_le hx with h | h
  · rw [ite_eq_left (by linarith : (0:ℝ) ≤ x), h]; ring
  · rw [ite_eq_right (by linarith)]

theorem posPartSq_ge {x : ℝ} (hx : 0 ≤ x) : posPartSq x = x ^ 2 := by
  unfold posPartSq; rw [ite_eq_left hx]

theorem hasDerivAt_posPartSq (x : ℝ) : HasDerivAt posPartSq (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have heq : posPartSq =ᶠ[nhds x] fun _ ↦ (0:ℝ) := by
      filter_upwards [Iio_mem_nhds h] with y hy
      exact posPartSq_eq_zero (le_of_lt hy)
    have h0 : HasDerivAt (fun _ : ℝ ↦ (0:ℝ)) 0 x := hasDerivAt_const x 0
    have hval : 2 * max x 0 = 0 := by rw [max_eq_right (le_of_lt h)]; ring
    rw [hval]
    exact h0.congr_of_eventuallyEq heq
  · -- at the origin the difference quotient is squeezed by `|h|`
    subst h
    have hval : 2 * max (0:ℝ) 0 = 0 := by simp
    rw [hval, hasDerivAt_iff_isLittleO]
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hε] with y hy
    have hy' : |y| < ε := by rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    have h1 : posPartSq y ≤ |y| * |y| := by
      rw [abs_mul_abs_self]
      unfold posPartSq
      split
      · nlinarith
      · nlinarith [sq_nonneg y]
    have h2 : (0:ℝ) ≤ posPartSq y := posPartSq_nonneg y
    have hrw : posPartSq y - posPartSq 0 - (y - 0) • (0:ℝ) = posPartSq y := by
      rw [posPartSq_eq_zero le_rfl]; simp
    rw [hrw, Real.norm_eq_abs, abs_of_nonneg h2, Real.norm_eq_abs, sub_zero]
    calc posPartSq y ≤ |y| * |y| := h1
      _ ≤ ε * |y| := by
          refine mul_le_mul_of_nonneg_right hy'.le (abs_nonneg y)
  · have heq : posPartSq =ᶠ[nhds x] fun y ↦ y ^ 2 := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      exact posPartSq_ge (le_of_lt hy)
    have h0 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hval : 2 * max x 0 = 2 * x := by rw [max_eq_left (le_of_lt h)]
    rw [hval]
    exact h0.congr_of_eventuallyEq heq

theorem hasDerivAt_penalty (A a : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ A * posPartSq (s - a)) (A * (2 * max (t - a) 0)) t := by
  have h := (hasDerivAt_posPartSq (t - a)).comp t ((hasDerivAt_id t).sub_const a)
  simp only [mul_one] at h
  exact h.const_mul A

theorem penalty_deriv_nonneg {A a t : ℝ} (hA : 0 ≤ A) : 0 ≤ A * (2 * max (t - a) 0) :=
  mul_nonneg hA (by positivity)

end Penalty

/-! ### Restriction of the local notions to a shorter horizon -/

section Restriction

/-- Reflection duality at the level of the local (standard) notions. -/
theorem isViscositySupersolutionLoc_iff_neg (H : ℝ → ℝ → ℝ → ℝ) (T : ℝ)
    (v : ℝ → ℝ → ℝ) :
    IsViscositySupersolutionLoc H T v ↔
      IsViscositySubsolutionLoc (fun c z p ↦ -H c (-z) (-p)) T (fun t c ↦ -v t c) := by
  constructor
  · intro hsuper φ φt φc t c ht hc hφt hφc hφtc hφcc hmax
    obtain ⟨r, hr, hmax⟩ := hmax
    have hmin : IsMinOn (fun q : ℝ × ℝ ↦ v q.1 q.2 - (fun s x ↦ -φ s x) q.1 q.2)
        (parabolicBox T ∩ Metric.ball ((t, c) : ℝ × ℝ) r) (t, c) := by
      intro q hq
      have h : -v q.1 q.2 - φ q.1 q.2 ≤ -v t c - φ t c := hmax hq
      show v t c - -φ t c ≤ v q.1 q.2 - -φ q.1 q.2
      linarith
    have h := hsuper (fun s x ↦ -φ s x) (fun s x ↦ -φt s x) (fun s x ↦ -φc s x) t c ht hc
      (fun s x ↦ (hφt s x).neg) (fun s x ↦ (hφc s x).neg) hφtc.neg hφcc.neg ⟨r, hr, hmin⟩
    show φt t c + -H c (-(-v t c)) (-(φc t c)) ≤ 0
    simp only [neg_neg] at h ⊢
    linarith
  · intro hsub φ φt φc t c ht hc hφt hφc hφtc hφcc hmin
    obtain ⟨r, hr, hmin⟩ := hmin
    have hmax : IsMaxOn
        (fun q : ℝ × ℝ ↦ (fun s x ↦ -v s x) q.1 q.2 - (fun s x ↦ -φ s x) q.1 q.2)
        (parabolicBox T ∩ Metric.ball ((t, c) : ℝ × ℝ) r) (t, c) := by
      intro q hq
      have h : v t c - φ t c ≤ v q.1 q.2 - φ q.1 q.2 := hmin hq
      show -v q.1 q.2 - -φ q.1 q.2 ≤ -v t c - -φ t c
      linarith
    have h := hsub (fun s x ↦ -φ s x) (fun s x ↦ -φt s x) (fun s x ↦ -φc s x) t c ht hc
      (fun s x ↦ (hφt s x).neg) (fun s x ↦ (hφc s x).neg) hφtc.neg hφcc.neg ⟨r, hr, hmax⟩
    simp only [neg_neg] at h
    show 0 ≤ φt t c + H c (v t c) (φc t c)
    linarith

/-- The supersolution property also transfers along equality on the box. -/
theorem IsViscositySupersolution.congr {H : ℝ → ℝ → ℝ → ℝ} {T : ℝ} {v v' : ℝ → ℝ → ℝ}
    (h : IsViscositySupersolution H T v)
    (heq : ∀ q ∈ parabolicBox T, v q.1 q.2 = v' q.1 q.2) :
    IsViscositySupersolution H T v' := by
  intro φ φt φc t c ht hc hφt hφc hφtc hφcc hmin
  have hq : ((t, c) : ℝ × ℝ) ∈ parabolicBox T :=
    ⟨⟨ht.1.le, ht.2⟩, ⟨hc.1, hc.2.le⟩⟩
  have hmin' : IsMinOn (fun q : ℝ × ℝ ↦ v q.1 q.2 - φ q.1 q.2) (parabolicBox T) (t, c) := by
    intro q hqQ
    have h1 : v' t c - φ t c ≤ v' q.1 q.2 - φ q.1 q.2 := hmin hqQ
    show v t c - φ t c ≤ v q.1 q.2 - φ q.1 q.2
    rw [heq _ hq, heq _ hqQ]
    exact h1
  have h2 := h φ φt φc t c ht hc hφt hφc hφtc hφcc hmin'
  rwa [heq _ hq] at h2

end Restriction

/-! ### The global-in-time solution -/

/-! ### The classical solution is the viscosity solution -/

end MobiusPricingGames.Foundations
