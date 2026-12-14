/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.Viscosity.Basic

/-!
# Invariance of the slope floor in the loss-probability coordinate
-/

namespace MobiusPricingGames.Foundations

open Set Filter Topology

/-! ### A `C¹` step -/

section SmoothStep

/-- **A `C¹` step.**  For `a < b` there is a `C¹` function `g` with values in `[0,1]`, equal
to `0` on `(−∞, a]` and to `1` on `[b, ∞)`; its derivative `g'` is continuous and vanishes
on `(−∞, a)` and on `(b, ∞)`.  (`g(y) = smoothTransition((y − a)/(b − a))`.) -/
theorem exists_smoothStep {a b : ℝ} (hab : a < b) :
    ∃ g g' : ℝ → ℝ, (∀ y, HasDerivAt g (g' y) y) ∧ Continuous g' ∧ (∀ y, 0 ≤ g y) ∧
      (∀ y, g y ≤ 1) ∧ (∀ y ≤ a, g y = 0) ∧ (∀ y, b ≤ y → g y = 1) ∧
      (∀ y < a, g' y = 0) ∧ (∀ y, b < y → g' y = 0) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set g : ℝ → ℝ := fun y ↦ Real.smoothTransition ((y - a) / (b - a)) with hgdef
  have hg : ContDiff ℝ 1 g :=
    (Real.smoothTransition.contDiff (n := 1)).comp
      ((contDiff_id.sub contDiff_const).div_const _)
  have hzero : ∀ y ≤ a, g y = 0 := fun y hy ↦
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le)
  have hone : ∀ y, b ≤ y → g y = 1 := fun y hy ↦
    Real.smoothTransition.one_of_one_le ((one_le_div hba).mpr (by linarith))
  refine ⟨g, deriv g, fun y ↦ (hg.differentiable one_ne_zero y).hasDerivAt,
    hg.continuous_deriv le_rfl, fun y ↦ Real.smoothTransition.nonneg _,
    fun y ↦ Real.smoothTransition.le_one _, hzero, hone, ?_, ?_⟩
  · intro y hy
    have h : g =ᶠ[𝓝 y] fun _ ↦ (0:ℝ) :=
      (eventually_lt_nhds hy).mono fun x hx ↦ hzero x hx.le
    rw [h.deriv_eq, deriv_const]
  · intro y hy
    have h : g =ᶠ[𝓝 y] fun _ ↦ (1:ℝ) :=
      (eventually_gt_nhds hy).mono fun x hx ↦ hone x hx.le
    rw [h.deriv_eq, deriv_const]

end SmoothStep

/-! ### Separable test functions -/

section SeparableTests

variable {H : ℝ → ℝ → ℝ → ℝ} {T : ℝ} {P P' Q Q' : ℝ → ℝ} {t c : ℝ}

/-- **Subsolution test with a separable test function** `P(t) + Q(c)`. -/
theorem IsViscositySubsolution.test_add {u : ℝ → ℝ → ℝ} (hsub : IsViscositySubsolution H T u)
    (ht : t ∈ Ioc (0:ℝ) T) (hc : c ∈ Ico (0:ℝ) 1)
    (hP : ∀ s, HasDerivAt P (P' s) s) (hQ : ∀ x, HasDerivAt Q (Q' x) x)
    (hP' : Continuous P') (hQ' : Continuous Q')
    (hmax : ∀ s x, ((s, x) : ℝ × ℝ) ∈ parabolicBox T →
      u s x - (P s + Q x) ≤ u t c - (P t + Q c)) :
    P' t + H c (u t c) (Q' c) ≤ 0 :=
  hsub (fun s x ↦ P s + Q x) (fun s _ ↦ P' s) (fun _ x ↦ Q' x) t c ht hc
    (fun s x ↦ (hP s).add_const (Q x)) (fun s x ↦ (hQ x).const_add (P s))
    (hP'.comp continuous_fst) (hQ'.comp continuous_snd) (fun q hq ↦ hmax q.1 q.2 hq)

/-- **Supersolution test with a separable test function** `P(t) + Q(c)`. -/
theorem IsViscositySupersolution.test_add {v : ℝ → ℝ → ℝ}
    (hsuper : IsViscositySupersolution H T v)
    (ht : t ∈ Ioc (0:ℝ) T) (hc : c ∈ Ico (0:ℝ) 1)
    (hP : ∀ s, HasDerivAt P (P' s) s) (hQ : ∀ x, HasDerivAt Q (Q' x) x)
    (hP' : Continuous P') (hQ' : Continuous Q')
    (hmin : ∀ s x, ((s, x) : ℝ × ℝ) ∈ parabolicBox T →
      v t c - (P t + Q c) ≤ v s x - (P s + Q x)) :
    0 ≤ P' t + H c (v t c) (Q' c) :=
  hsuper (fun s x ↦ P s + Q x) (fun s _ ↦ P' s) (fun _ x ↦ Q' x) t c ht hc
    (fun s x ↦ (hP s).add_const (Q x)) (fun s x ↦ (hQ x).const_add (P s))
    (hP'.comp continuous_fst) (hQ'.comp continuous_snd) (fun q hq ↦ hmin q.1 q.2 hq)

end SeparableTests

/-! ### The ordered doubling -/

section Doubling

/-- The time penalty `(t − a)²/(2ε)` and its derivative. -/
private theorem hasDerivAt_timePen (a ε : ℝ) (hε : ε ≠ 0) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t - a) ^ 2 / (2 * ε)) ((s - a) / ε) s :=
  ((hasDerivAt_sq_sub a s).div_const (2 * ε)).congr_deriv (by field_simp)

/-- The negative time penalty `−(a − t)²/(2ε)` and its derivative. -/
private theorem hasDerivAt_negTimePen (a ε : ℝ) (hε : ε ≠ 0) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -((a - t) ^ 2 / (2 * ε))) ((a - s) / ε) s :=
  ((hasDerivAt_sq_const_sub a s).div_const (2 * ε)).neg.congr_deriv (by field_simp)

/-- **The doubled inequality for ordered cost pairs.**  Let `u` be a viscosity subsolution
and `v` a viscosity supersolution of `w_t + H(c, w, w_c) = 0`, `W` a `C¹` cost weight.
Suppose the doubled functional

`Θ(t,c′,s,c) = u(t,c′) − v(s,c) + (W(c) − W(c′)) − (t − s)²/(2ε)`

attains its maximum over the ordered pairs `{(t,c′) ∈ Q, (s,c) ∈ Q, c′ ≤ c}` at a point
with `t̄, s̄ ∈ (0,T]`, `0 ≤ c̄′ < c̄ < 1`, that this maximum is positive, and that
`u − v + (W(c) − W(c′))` is bounded by `K` on `Q × Q`.  Then the cost slopes `W'` of the
weight are admissible test slopes on both sides and

`H(c̄′, u(t̄,c̄′), W'(c̄′)) ≤ H(c̄, v(s̄,c̄), W'(c̄))`.

The test functions are `v(s̄,c̄) − W(c̄) + W(c) + (t − s̄)²/(2ε) + K g(c)` and
`u(t̄,c̄′) − W(c̄′) − K + W(c) − (t̄ − s)²/(2ε) + K g₂(c)` with `C¹` steps `g` (from `0` at
the midpoint `m` to `1` at `c̄`) and `g₂` (from `0` at `c̄′` to `1` at `m`): the steps do not
move the slopes at the touching points and make the touching global over the box. -/
theorem viscosity_doubling_ordered {H : ℝ → ℝ → ℝ → ℝ} {T ε K : ℝ} {u v : ℝ → ℝ → ℝ}
    {W W' : ℝ → ℝ} (hsub : IsViscositySubsolution H T u)
    (hsuper : IsViscositySupersolution H T v) (hW : ∀ y, HasDerivAt W (W' y) y)
    (hW' : Continuous W') (hε : 0 < ε) {tb cb' sb cb : ℝ} (htb : tb ∈ Ioc (0:ℝ) T)
    (hsb : sb ∈ Ioc (0:ℝ) T) (hcb' : 0 ≤ cb') (hlt : cb' < cb) (hcb : cb < 1)
    (hmax : ∀ t c' s c : ℝ, ((t, c') : ℝ × ℝ) ∈ parabolicBox T →
      ((s, c) : ℝ × ℝ) ∈ parabolicBox T → c' ≤ c →
      u t c' - v s c + (W c - W c') - (t - s) ^ 2 / (2 * ε)
        ≤ u tb cb' - v sb cb + (W cb - W cb') - (tb - sb) ^ 2 / (2 * ε))
    (hpos : 0 < u tb cb' - v sb cb + (W cb - W cb') - (tb - sb) ^ 2 / (2 * ε))
    (hK : ∀ a y b x : ℝ, ((a, y) : ℝ × ℝ) ∈ parabolicBox T →
      ((b, x) : ℝ × ℝ) ∈ parabolicBox T → u a y - v b x + (W x - W y) ≤ K) :
    H cb' (u tb cb') (W' cb') ≤ H cb (v sb cb) (W' cb) := by
  have hεne : ε ≠ 0 := hε.ne'
  have htbQ : ((tb, cb') : ℝ × ℝ) ∈ parabolicBox T :=
    ⟨⟨htb.1.le, htb.2⟩, ⟨hcb', (hlt.trans hcb).le⟩⟩
  have hsbQ : ((sb, cb) : ℝ × ℝ) ∈ parabolicBox T :=
    ⟨⟨hsb.1.le, hsb.2⟩, ⟨hcb'.trans hlt.le, hcb.le⟩⟩
  have hpen : ∀ a b : ℝ, 0 ≤ (a - b) ^ 2 / (2 * ε) := fun a b ↦ by positivity
  have hK0 : 0 ≤ K := by
    have h := hK tb cb' sb cb htbQ hsbQ
    linarith [hpen tb sb]
  set m : ℝ := (cb' + cb) / 2 with hm
  have hm1 : cb' < m := by rw [hm]; linarith
  have hm2 : m < cb := by rw [hm]; linarith
  obtain ⟨g, g', hg, hg'c, hg0, -, hgz, hgo, hg'z, -⟩ := exists_smoothStep hm2
  obtain ⟨g₂, g₂', hg₂, hg₂'c, -, hg₂1, hg₂z, hg₂o, -, hg₂'o⟩ := exists_smoothStep hm1
  -- the subsolution test at `(t̄, c̄′)`
  have hsubineq : (tb - sb) / ε + H cb' (u tb cb') (W' cb' + K * g' cb') ≤ 0 := by
    refine hsub.test_add (P := fun t ↦ (t - sb) ^ 2 / (2 * ε)) (P' := fun t ↦ (t - sb) / ε)
      (Q := fun y ↦ v sb cb - W cb + (W y + K * g y)) (Q' := fun y ↦ W' y + K * g' y)
      htb ⟨hcb', hlt.trans hcb⟩ (hasDerivAt_timePen sb ε hεne)
      (fun y ↦ ((hW y).add ((hg y).const_mul K)).const_add _)
      ((continuous_id.sub continuous_const).div_const ε)
      (hW'.add (continuous_const.mul hg'c)) ?_
    intro s x hsx
    have hgcb' : g cb' = 0 := hgz cb' hm1.le
    simp only [hgcb', mul_zero, add_zero]
    rcases le_or_gt x cb with hx | hx
    · have h := hmax s x sb cb hsx hsbQ hx
      have hKg : 0 ≤ K * g x := mul_nonneg hK0 (hg0 x)
      linarith
    · have h := hK s x sb cb hsx hsbQ
      rw [hgo x hx.le, mul_one]
      linarith [hpen s sb]
  -- the supersolution test at `(s̄, c̄)`
  have hsuperineq : 0 ≤ (tb - sb) / ε + H cb (v sb cb) (W' cb + K * g₂' cb) := by
    refine hsuper.test_add (P := fun s ↦ -((tb - s) ^ 2 / (2 * ε)))
      (P' := fun s ↦ (tb - s) / ε)
      (Q := fun y ↦ u tb cb' - W cb' - K + (W y + K * g₂ y)) (Q' := fun y ↦ W' y + K * g₂' y)
      hsb ⟨hcb'.trans hlt.le, hcb⟩ (hasDerivAt_negTimePen tb ε hεne)
      (fun y ↦ ((hW y).add ((hg₂ y).const_mul K)).const_add _)
      ((continuous_const.sub continuous_id).div_const ε)
      (hW'.add (continuous_const.mul hg₂'c)) ?_
    intro s x hsx
    have hg₂cb : g₂ cb = 1 := hg₂o cb hm2.le
    simp only [hg₂cb, mul_one]
    rcases le_or_gt cb' x with hx | hx
    · have h := hmax tb cb' s x htbQ hsx hx
      have hKg : K * g₂ x ≤ K := by
        have := mul_le_mul_of_nonneg_left (hg₂1 x) hK0
        linarith
      linarith
    · have h := hK tb cb' s x htbQ hsx
      rw [hg₂z x hx.le, mul_zero]
      linarith [hpen tb s]
  rw [hg'z cb' hm1, mul_zero, add_zero] at hsubineq
  rw [hg₂'o cb hm2, mul_zero, add_zero] at hsuperineq
  linarith

end Doubling

/-! ### The floor-slope algebra -/

/-! ### Invariance of the slope floor -/

/-! ### Non-vacuity: the uniform duopoly -/

end MobiusPricingGames.Foundations
