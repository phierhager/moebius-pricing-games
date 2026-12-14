/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Equilibrium.Allocation.Basic
import MobiusPricingGames.Foundations.Transport.Primitives

/-!
# Allocation games with an integrable allocation density

Paper: Remark 5.1, Theorem 2(b).
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology MeasureTheory intervalIntegral

/-! ### The hypotheses -/

/-- The hypotheses of the derivative-free version of Theorem 2(b): `q` interval integrable and `≥ 0` on
`[0,1]`, `Q c = ∫_c^1 q`, `∫_a^b q > 0` for `0 ≤ a < b ≤ 1`, and `m` continuous and strictly
increasing on `[0,1]`. -/
structure AllocationDataGen (Q q m : ℝ → ℝ) : Prop where
  intervalIntegrable_q : IntervalIntegrable q volume 0 1
  q_nonneg : ∀ c ∈ Icc (0:ℝ) 1, 0 ≤ q c
  Q_eq_integral : ∀ c ∈ Icc (0:ℝ) 1, Q c = ∫ t in c..1, q t
  integral_pos : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → 0 < ∫ t in a..b, q t
  continuousOn_m : ContinuousOn m (Icc 0 1)
  strictMonoOn_m : StrictMonoOn m (Icc 0 1)

private theorem one_mem' : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.2 zero_le_one

private theorem zero_mem' : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.2 zero_le_one

namespace AllocationDataGen

variable {Q q m : ℝ → ℝ} (hD : AllocationDataGen Q q m)
include hD

theorem intervalIntegrable_q' {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable q volume a b :=
  hD.intervalIntegrable_q.mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ha hb)

theorem intervalIntegrable_q_mul {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) {a b : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun t ↦ q t * g t) volume a b :=
  (hD.intervalIntegrable_q' ha hb).mul_continuousOn (hg.mono (uIcc_subset_Icc ha hb))

theorem intervalIntegrable_qm {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun t ↦ q t * m t) volume a b :=
  hD.intervalIntegrable_q_mul hD.continuousOn_m ha hb

theorem Q_one : Q 1 = 0 := by rw [hD.Q_eq_integral 1 one_mem', integral_same]

theorem Q_pos {c : ℝ} (hc : c ∈ Ico (0:ℝ) 1) : 0 < Q c := by
  rw [hD.Q_eq_integral c (Ico_subset_Icc_self hc)]
  exact hD.integral_pos c 1 hc.1 hc.2 le_rfl

/-- `Q x − Q y = ∫_x^y q`. -/
theorem Q_sub {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    Q x - Q y = ∫ t in x..y, q t := by
  rw [hD.Q_eq_integral x hx, hD.Q_eq_integral y hy]
  have := integral_add_adjacent_intervals (hD.intervalIntegrable_q' hx hy)
    (hD.intervalIntegrable_q' hy one_mem')
  linarith

/-- `Q` is strictly decreasing on `[0,1]`. -/
theorem Q_strictAntiOn : StrictAntiOn Q (Icc 0 1) := fun x hx y hy hxy ↦ by
  have h := hD.Q_sub hx hy
  have := hD.integral_pos x y hx.1 hxy hy.2
  linarith

theorem continuousOn_Q : ContinuousOn Q (Icc 0 1) := by
  have h := intervalIntegral.continuousOn_primitive_interval_left (a := (0:ℝ)) (b := 1)
    (f := q) (μ := volume)
    (by
      rw [uIcc_of_le zero_le_one]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 hD.intervalIntegrable_q)
  rw [uIcc_of_le zero_le_one] at h
  exact h.congr fun c hc ↦ hD.Q_eq_integral c hc

theorem m_le_of_le {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hxy : x ≤ y) :
    m x ≤ m y :=
  hD.strictMonoOn_m.monotoneOn hx hy hxy

/-- `∫_x^y q (f − a) = ∫_x^y q f − a ∫_x^y q`. -/
theorem integral_q_mul_sub {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (a : ℝ) {x y : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    ∫ t in x..y, q t * (f t - a) = (∫ t in x..y, q t * f t) - a * ∫ t in x..y, q t := by
  have e : (fun t ↦ q t * (f t - a)) = fun t ↦ q t * f t - a * q t := by
    funext t
    ring
  rw [e, intervalIntegral.integral_sub (hD.intervalIntegrable_q_mul hf hx hy)
    ((hD.intervalIntegrable_q' hx hy).const_mul a), intervalIntegral.integral_const_mul]

/-- `Q x · allocRest x = ∫_x^1 q m`. -/
theorem mul_allocRest {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    Q x * allocRest Q q m x = ∫ t in x..1, q t * m t := by
  rcases hx.2.lt_or_eq with hlt | rfl
  · rw [allocRest_of_lt hlt]
    have := (hD.Q_pos ⟨hx.1, hlt⟩).ne'
    field_simp
  · rw [hD.Q_one, zero_mul, integral_same]

/-- `Q x · (allocRest x − a) = ∫_x^1 q (m − a)`. -/
theorem mul_allocRest_sub (a : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    Q x * (allocRest Q q m x - a) = ∫ t in x..1, q t * (m t - a) := by
  rw [hD.integral_q_mul_sub hD.continuousOn_m a hx one_mem', ← hD.mul_allocRest hx,
    ← hD.Q_eq_integral x hx]
  ring

/-- **The key identity.**  `Q x · (allocRest y − allocRest x) = ∫_x^y q (allocRest y − m)`. -/
theorem Q_mul_allocRest_sub {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    Q x * (allocRest Q q m y - allocRest Q q m x) =
      ∫ t in x..y, q t * (allocRest Q q m y - m t) := by
  have hA := hD.mul_allocRest hx
  have hB := hD.mul_allocRest hy
  have hC := hD.Q_sub hx hy
  have hDd := integral_add_adjacent_intervals (hD.intervalIntegrable_qm hx hy)
    (hD.intervalIntegrable_qm hy one_mem')
  have hE : ∫ t in x..y, q t * (allocRest Q q m y - m t) =
      allocRest Q q m y * (∫ t in x..y, q t) - ∫ t in x..y, q t * m t := by
    have e : (fun t ↦ q t * (allocRest Q q m y - m t)) =
        fun t ↦ allocRest Q q m y * q t - q t * m t := by
      funext t
      ring
    rw [e, intervalIntegral.integral_sub ((hD.intervalIntegrable_q' hx hy).const_mul _)
      (hD.intervalIntegrable_qm hx hy), intervalIntegral.integral_const_mul]
  rw [hE]
  linear_combination hB - hA + allocRest Q q m y * hC + hDd

/-- **`m < allocRest` on `[0,1)`.** -/
theorem lt_allocRest {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : m x < allocRest Q q m x := by
  have hxI : x ∈ Icc (0:ℝ) 1 := Ico_subset_Icc_self hx
  set d := (x + 1) / 2 with hd
  have hxd : x < d := by rw [hd]; linarith [hx.2]
  have hd1 : d < 1 := by rw [hd]; linarith [hx.2]
  have hdI : d ∈ Icc (0:ℝ) 1 := ⟨hx.1.trans hxd.le, hd1.le⟩
  have hcont : ContinuousOn (fun t ↦ m t - m x) (Icc 0 1) :=
    hD.continuousOn_m.sub continuousOn_const
  have hpos : 0 < Q x * (allocRest Q q m x - m x) := by
    rw [hD.mul_allocRest_sub (m x) hxI,
      ← integral_add_adjacent_intervals (hD.intervalIntegrable_q_mul hcont hxI hdI)
        (hD.intervalIntegrable_q_mul hcont hdI one_mem')]
    have h1 : 0 ≤ ∫ t in x..d, q t * (m t - m x) :=
      integral_nonneg hxd.le fun t ht ↦
        have htI : t ∈ Icc (0:ℝ) 1 := ⟨hx.1.trans ht.1, ht.2.trans hd1.le⟩
        mul_nonneg (hD.q_nonneg t htI) (sub_nonneg.2 (hD.m_le_of_le hxI htI ht.1))
    have h2 : (m d - m x) * Q d ≤ ∫ t in d..1, q t * (m t - m x) := by
      rw [hD.Q_eq_integral d hdI, ← intervalIntegral.integral_const_mul]
      refine integral_mono_on hd1.le ((hD.intervalIntegrable_q' hdI one_mem').const_mul _)
        (hD.intervalIntegrable_q_mul hcont hdI one_mem') fun t ht ↦ ?_
      have htI : t ∈ Icc (0:ℝ) 1 := ⟨hdI.1.trans ht.1, ht.2⟩
      have := hD.m_le_of_le hdI htI ht.1
      nlinarith [hD.q_nonneg t htI]
    have h3 : 0 < (m d - m x) * Q d :=
      mul_pos (sub_pos.2 (hD.strictMonoOn_m hxI hdI hxd)) (hD.Q_pos ⟨hdI.1, hd1⟩)
    linarith
  exact sub_pos.1 (pos_of_mul_pos_right hpos (hD.Q_pos hx).le)

theorem le_allocRest {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : m x ≤ allocRest Q q m x := by
  rcases hx.2.lt_or_eq with hlt | rfl
  · exact (hD.lt_allocRest ⟨hx.1, hlt⟩).le
  · rw [allocRest_one]

/-- **`allocRest < m 1` on `[0,1)`.** -/
theorem allocRest_lt {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : allocRest Q q m x < m 1 := by
  have hxI : x ∈ Icc (0:ℝ) 1 := Ico_subset_Icc_self hx
  have hQx := hD.Q_pos hx
  -- a point `d ∈ (x,1)` with `Q d = Q x / 2`
  obtain ⟨d, hd, hQd⟩ := intermediate_value_Ioo' hx.2.le
    (hD.continuousOn_Q.mono (Icc_subset_Icc hx.1 le_rfl))
    (show Q x / 2 ∈ Ioo (Q 1) (Q x) from ⟨by rw [hD.Q_one]; positivity, by linarith⟩)
  have hdI : d ∈ Icc (0:ℝ) 1 := ⟨hx.1.trans hd.1.le, hd.2.le⟩
  have hcont : ContinuousOn (fun t ↦ m t - m 1) (Icc 0 1) :=
    hD.continuousOn_m.sub continuousOn_const
  have hkey := hD.mul_allocRest_sub (m 1) hxI
  rw [← integral_add_adjacent_intervals (hD.intervalIntegrable_q_mul hcont hxI hdI)
    (hD.intervalIntegrable_q_mul hcont hdI one_mem')] at hkey
  have h1 : ∫ t in x..d, q t * (m t - m 1) ≤ (m d - m 1) * (Q x - Q d) := by
    rw [hD.Q_sub hxI hdI, ← intervalIntegral.integral_const_mul]
    refine integral_mono_on hd.1.le (hD.intervalIntegrable_q_mul hcont hxI hdI)
      ((hD.intervalIntegrable_q' hxI hdI).const_mul _) fun t ht ↦ ?_
    have htI : t ∈ Icc (0:ℝ) 1 := ⟨hx.1.trans ht.1, ht.2.trans hdI.2⟩
    have := hD.m_le_of_le htI hdI ht.2
    nlinarith [hD.q_nonneg t htI]
  have h2 : ∫ t in d..1, q t * (m t - m 1) ≤ 0 := by
    have := integral_mono_on (f := fun t ↦ q t * (m t - m 1)) (g := fun _ ↦ (0:ℝ)) hd.2.le
      (hD.intervalIntegrable_q_mul hcont hdI one_mem') intervalIntegrable_const
      fun t ht ↦ by
        have htI : t ∈ Icc (0:ℝ) 1 := ⟨hdI.1.trans ht.1, ht.2⟩
        exact mul_nonpos_of_nonneg_of_nonpos (hD.q_nonneg t htI)
          (sub_nonpos.2 (hD.m_le_of_le htI one_mem' ht.2))
    simpa using this
  have h3 : (m d - m 1) * (Q x - Q d) < 0 := by
    rw [hQd]
    exact mul_neg_of_neg_of_pos (sub_neg.2 (hD.strictMonoOn_m hdI one_mem' hd.2)) (by linarith)
  have h4 : Q x * (allocRest Q q m x - m 1) < 0 := by linarith
  have h5 := neg_of_mul_neg_right h4 hQx.le
  linarith

theorem allocRest_le {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : allocRest Q q m x ≤ m 1 := by
  rcases hx.2.lt_or_eq with hlt | rfl
  · exact (hD.allocRest_lt ⟨hx.1, hlt⟩).le
  · rw [allocRest_one]

/-- **The rest point is strictly increasing on `[0,1]`.** -/
theorem allocRest_strictMonoOn : StrictMonoOn (allocRest Q q m) (Icc 0 1) := by
  intro x hx y hy hxy
  have hx1 : x < 1 := hxy.trans_le hy.2
  rcases hy.2.lt_or_eq with hy1 | rfl
  · have hk := hD.Q_mul_allocRest_sub hx hy
    have hcont : ContinuousOn (fun t ↦ allocRest Q q m y - m t) (Icc 0 1) :=
      continuousOn_const.sub hD.continuousOn_m
    have hlow : (allocRest Q q m y - m y) * (Q x - Q y) ≤
        ∫ t in x..y, q t * (allocRest Q q m y - m t) := by
      rw [hD.Q_sub hx hy, ← intervalIntegral.integral_const_mul]
      refine integral_mono_on hxy.le ((hD.intervalIntegrable_q' hx hy).const_mul _)
        (hD.intervalIntegrable_q_mul hcont hx hy) fun t ht ↦ ?_
      have htI : t ∈ Icc (0:ℝ) 1 := ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
      have := hD.m_le_of_le htI hy ht.2
      nlinarith [hD.q_nonneg t htI]
    have hpos : 0 < (allocRest Q q m y - m y) * (Q x - Q y) :=
      mul_pos (sub_pos.2 (hD.lt_allocRest ⟨hy.1, hy1⟩)) (sub_pos.2 (hD.Q_strictAntiOn hx hy hxy))
    have h1 : 0 < Q x * (allocRest Q q m y - allocRest Q q m x) := by linarith
    exact sub_pos.1 (pos_of_mul_pos_right h1 (hD.Q_pos ⟨hx.1, hx1⟩).le)
  · rw [allocRest_one]
    exact hD.allocRest_lt ⟨hx.1, hx1⟩

/-- **The rest point is continuous on `[0,1]`.**  At `1` it is squeezed between `m` and
`m 1`. -/
theorem allocRest_continuousOn : ContinuousOn (allocRest Q q m) (Icc 0 1) := by
  intro x hx
  rcases hx.2.lt_or_eq with hx1 | rfl
  · -- below the top: a quotient of continuous functions
    have hI : ContinuousOn (fun y ↦ ∫ t in y..1, q t * m t) (Icc 0 1) := by
      have h := intervalIntegral.continuousOn_primitive_interval_left (a := (0:ℝ)) (b := 1)
        (f := fun t ↦ q t * m t) (μ := volume)
        (by
          rw [uIcc_of_le zero_le_one]
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1
            (hD.intervalIntegrable_qm zero_mem' one_mem'))
      rwa [uIcc_of_le zero_le_one] at h
    have hq : ContinuousWithinAt (fun y ↦ (∫ t in y..1, q t * m t) / Q y) (Icc 0 1) x :=
      (hI x hx).div (hD.continuousOn_Q x hx) (hD.Q_pos ⟨hx.1, hx1⟩).ne'
    refine hq.congr_of_eventuallyEq ?_ (allocRest_of_lt hx1)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx1)] with y hy
    exact allocRest_of_lt hy
  · -- at the top: `m y ≤ allocRest y ≤ m 1`
    show Tendsto (allocRest Q q m) (𝓝[Icc 0 1] 1) (𝓝 (allocRest Q q m 1))
    rw [allocRest_one]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hD.continuousOn_m 1 hx)
      tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact hD.le_allocRest hy
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact hD.allocRest_le hy

/-- **The deviation payoff.**  Type `c` mimicking type `x ∈ [0,1]` earns
`κ (β* x − m c) Q x = κ ∫_x^1 (m − m c) q`; for `x = 1` both sides vanish. -/
theorem deviationPayoff_eq (κ c : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    κ * (allocRest Q q m x - m c) * Q x = κ * ∫ t in x..1, (m t - m c) * q t := by
  have h := hD.mul_allocRest_sub (m c) hx
  simp_rw [mul_comm _ (q _)]
  rw [← h]
  ring

/-- **The mimicking payoff is single-peaked.**  For `c, x ∈ [0,1]`,
`(allocRest x − m c) Q x ≤ (allocRest c − m c) Q c`.  The difference is
`∫_c^x (m − m c) q ≥ 0` for `x ≥ c` and `∫_x^c (m c − m) q ≥ 0` for `x ≤ c`. -/
theorem mimic_le {c x : ℝ} (hc : c ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    (allocRest Q q m x - m c) * Q x ≤ (allocRest Q q m c - m c) * Q c := by
  have hcont : ContinuousOn (fun t ↦ m t - m c) (Icc 0 1) :=
    hD.continuousOn_m.sub continuousOn_const
  rw [mul_comm, mul_comm _ (Q c), hD.mul_allocRest_sub (m c) hx, hD.mul_allocRest_sub (m c) hc]
  rcases le_total c x with hcx | hxc
  · rw [← integral_add_adjacent_intervals (hD.intervalIntegrable_q_mul hcont hc hx)
      (hD.intervalIntegrable_q_mul hcont hx one_mem')]
    have : 0 ≤ ∫ t in c..x, q t * (m t - m c) :=
      integral_nonneg hcx fun t ht ↦ by
        have htI : t ∈ Icc (0:ℝ) 1 := ⟨hc.1.trans ht.1, ht.2.trans hx.2⟩
        exact mul_nonneg (hD.q_nonneg t htI) (sub_nonneg.2 (hD.m_le_of_le hc htI ht.1))
    linarith
  · rw [← integral_add_adjacent_intervals (hD.intervalIntegrable_q_mul hcont hx hc)
      (hD.intervalIntegrable_q_mul hcont hc one_mem')]
    have := integral_mono_on (f := fun t ↦ q t * (m t - m c)) (g := fun _ ↦ (0:ℝ)) hxc
      (hD.intervalIntegrable_q_mul hcont hx hc) intervalIntegrable_const
      fun t ht ↦ by
        have htI : t ∈ Icc (0:ℝ) 1 := ⟨hx.1.trans ht.1, ht.2.trans hc.2⟩
        exact mul_nonpos_of_nonneg_of_nonpos (hD.q_nonneg t htI)
          (sub_nonpos.2 (hD.m_le_of_le htI hc ht.2))
    simp only [intervalIntegral.integral_zero] at this
    linarith

/-- **The rest point is a best response against every price** (`κ ≥ 0`), by a derivative-free
argument: prices below `β* 0` are dominated by `β* 0`, prices at least `β* 1 = m 1` are never
allocated, and every other price is the price of some type `x`, whose mimicking payoff is at most
that of `c` (`mimic_le`). -/
theorem allocationPayoff_le {κ : ℝ} (hκ : 0 ≤ κ) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) (z : ℝ) :
    allocationPayoff κ m Q c (allocRest Q q m) z ≤
      allocationPayoff κ m Q c (allocRest Q q m) (allocRest Q q m c) := by
  set β := allocRest Q q m with hβdef
  have hβc : ContinuousOn β (Icc 0 1) := hD.allocRest_continuousOn
  have hβm : StrictMonoOn β (Icc 0 1) := hD.allocRest_strictMonoOn
  have hmim : ∀ x ∈ Icc (0:ℝ) 1, κ * (β x - m c) * Q x ≤ κ * (β c - m c) * Q c :=
    fun x hx ↦ by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hD.mimic_le hc hx) hκ
  have hon : allocationPayoff κ m Q c β (β c) = κ * (β c - m c) * Q c := by
    rw [allocationPayoff, impliedType_apply hβm hc]
  rw [hon]
  rcases lt_or_ge z (β 0) with hlo | hlo
  · -- undercutting the whole range: dominated by mimicking type `0`
    rw [allocationPayoff, impliedType_of_le hlo.le]
    calc κ * (z - m c) * Q 0 ≤ κ * (β 0 - m c) * Q 0 := by
          have hQ0 : 0 ≤ Q 0 := (hD.Q_pos ⟨le_rfl, zero_lt_one⟩).le
          have : κ * (z - m c) ≤ κ * (β 0 - m c) :=
            mul_le_mul_of_nonneg_left (by linarith) hκ
          exact mul_le_mul_of_nonneg_right this hQ0
      _ ≤ κ * (β c - m c) * Q c := hmim 0 zero_mem'
  rcases lt_or_ge z (β 1) with hhi | hhi
  · -- a price in the range: the price of some type `x`
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc zero_le_one hβc ⟨hlo, hhi.le⟩
    rw [allocationPayoff, impliedType_apply hβm hx]
    exact hmim x hx
  · -- pricing at or above `β* 1 = m 1`: never allocated
    rw [allocationPayoff, impliedType_of_ge hβm hhi, hD.Q_one, mul_zero]
    have := hmim 1 one_mem'
    rwa [hD.Q_one, mul_zero] at this

/-- **The rest point is a symmetric Bayes–Nash equilibrium** of the allocation game
(`κ ≥ 0`), with an interval-integrable allocation density. -/
theorem allocRest_isSymmetricBNE {κ : ℝ} (hκ : 0 ≤ κ) :
    IsSymmetricBNE (allocationPayoff κ m Q) m (allocRest Q q m) :=
  isSymmetricBNE_of_forall fun _ hc z ↦ hD.allocationPayoff_le hκ hc z

end AllocationDataGen

/-! ### First price with a discontinuous density -/

/-- A cost density that is only interval integrable: `f ≥ 0` on `[0,1]`, `∫₀¹ f = 1`, and
`∫_a^b f > 0` for `0 ≤ a < b ≤ 1` (full support). -/
structure GenCostDensity (f : ℝ → ℝ) : Prop where
  intervalIntegrable : IntervalIntegrable f volume 0 1
  integral_one : ∫ x in (0:ℝ)..1, f x = 1
  nonneg : ∀ c ∈ Icc (0:ℝ) 1, 0 ≤ f c
  integral_pos : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → 0 < ∫ x in a..b, f x

/-- **The chain rule for the absolutely continuous survival function.**  For `f` interval
integrable on `[0,1]` and `c ∈ [0,1]`,
`S c^(k+1) − S 1^(k+1) = ∫_c^1 (k+1) S^k f`, where `S = costSurvival f`. -/
theorem costSurvival_pow_sub_eq_integral {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (k : ℕ) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) :
    costSurvival f c ^ (k + 1) - costSurvival f 1 ^ (k + 1) =
      ∫ t in c..1, ((k:ℝ) + 1) * costSurvival f t ^ k * f t := by
  have hsub : uIcc c 1 ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le hc.2, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hc.1 le_rfl
  have hI : AbsolutelyContinuousOnInterval (fun x ↦ ∫ v in (0:ℝ)..x, f v) c 1 :=
    (hf.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc).mono hsub
  have h1 : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (1:ℝ)) c 1 :=
    (LipschitzWith.const (1:ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hS : AbsolutelyContinuousOnInterval (costSurvival f) c 1 := h1.fun_sub hI
  have hpow : ∀ j : ℕ, AbsolutelyContinuousOnInterval (fun x ↦ costSurvival f x ^ j) c 1 := by
    intro j
    induction j with
    | zero => simpa using h1
    | succ j ih => simpa [pow_succ] using ih.fun_mul hS
  have hFTC := (hpow (k + 1)).integral_deriv_eq_sub
  have hae : ∀ᵐ t, t ∈ uIoc c 1 → deriv (fun x ↦ costSurvival f x ^ (k + 1)) t =
      -(((k:ℝ) + 1) * costSurvival f t ^ k * f t) := by
    filter_upwards [hf.ae_hasDerivAt_integral] with t ht htc
    have htI : t ∈ uIcc (0:ℝ) 1 := hsub (uIoc_subset_uIcc htc)
    have hd : HasDerivAt (costSurvival f) (-f t) t :=
      (ht htI 0 left_mem_uIcc).const_sub 1
    rw [(hd.fun_pow (k + 1)).deriv]
    push_cast
    ring
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_neg] at hFTC
  linarith

namespace GenCostDensity

variable {f : ℝ → ℝ} (hd : GenCostDensity f)
include hd

theorem costSurvival_one : costSurvival f 1 = 0 := by
  rw [costSurvival, hd.integral_one, sub_self]

/-- `S c = ∫_c^1 f`. -/
theorem costSurvival_eq_integral {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) :
    costSurvival f c = ∫ x in c..1, f x := by
  have hI := hd.intervalIntegrable
  have h0c : IntervalIntegrable f volume 0 c :=
    hI.mono_set (by rw [uIcc_of_le hc.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hc.2)
  have hc1 : IntervalIntegrable f volume c 1 :=
    hI.mono_set (by rw [uIcc_of_le hc.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hc.1 le_rfl)
  have := integral_add_adjacent_intervals h0c hc1
  rw [costSurvival]
  linarith [hd.integral_one]

theorem costSurvival_nonneg {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) : 0 ≤ costSurvival f c := by
  rw [hd.costSurvival_eq_integral hc]
  exact integral_nonneg hc.2 fun t ht ↦ hd.nonneg t ⟨hc.1.trans ht.1, ht.2⟩

/-- `S` is strictly decreasing on `[0,1]`. -/
theorem costSurvival_strictAntiOn : StrictAntiOn (costSurvival f) (Icc 0 1) := by
  intro a ha b hb hab
  have hI := hd.intervalIntegrable
  have hab' : IntervalIntegrable f volume a b :=
    hI.mono_set (by rw [uIcc_of_le hab.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha.1 hb.2)
  have hb1 : IntervalIntegrable f volume b 1 :=
    hI.mono_set (by rw [uIcc_of_le hb.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hb.1 le_rfl)
  have := integral_add_adjacent_intervals hab' hb1
  have hpos := hd.integral_pos a b ha.1 hab hb.2
  rw [hd.costSurvival_eq_integral ha, hd.costSurvival_eq_integral hb]
  linarith

/-- **`Q c = ∫_c^1 q`** for the first-price allocation `Q = S^(n−1)`, `q = (n−1) S^(n−2) f`. -/
theorem primitiveA_eq_integral {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) :
    primitiveA f n c = ∫ t in c..1, primitiveB f n t := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h := costSurvival_pow_sub_eq_integral hd.intervalIntegrable k hc
  rw [hd.costSurvival_one, zero_pow (Nat.succ_ne_zero k), sub_zero] at h
  have e1 : k + 2 - 1 = k + 1 := by omega
  have e2 : k + 2 - 2 = k := by omega
  simp only [primitiveA, primitiveB, e1, e2]
  rw [h]
  push_cast
  ring_nf

theorem continuousOn_costSurvival : ContinuousOn (costSurvival f) (Icc 0 1) := by
  have h := (hd.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
    (c := 0) left_mem_uIcc).continuousOn
  rw [uIcc_of_le zero_le_one] at h
  exact continuousOn_const.sub h

/-- `q = (n−1) S^(n−2) f` is interval integrable on `[0,1]`. -/
theorem intervalIntegrable_primitiveB (n : ℕ) :
    IntervalIntegrable (primitiveB f n) volume 0 1 :=
  hd.intervalIntegrable.continuousOn_mul (g := fun x ↦ ((n:ℝ) - 1) * costSurvival f x ^ (n - 2))
    (by
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_const.mul (hd.continuousOn_costSurvival.pow _))

/-- **The first-price allocation with a discontinuous density satisfies the general
hypotheses** (`n ≥ 2`, any continuous strictly increasing anchor `m`). -/
theorem firstPriceAlloc_dataGen {n : ℕ} (hn : 2 ≤ n) {m : ℝ → ℝ}
    (hmc : ContinuousOn m (Icc 0 1)) (hmm : StrictMonoOn m (Icc 0 1)) :
    AllocationDataGen (primitiveA f n) (primitiveB f n) m where
  intervalIntegrable_q := hd.intervalIntegrable_primitiveB n
  q_nonneg := fun c hc ↦ by
    have hn' : (0:ℝ) ≤ (n:ℝ) - 1 := by
      have : (2:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact mul_nonneg (mul_nonneg hn' (pow_nonneg (hd.costSurvival_nonneg hc) _)) (hd.nonneg c hc)
  Q_eq_integral := fun _ hc ↦ hd.primitiveA_eq_integral hn hc
  integral_pos := fun a b ha hab hb ↦ by
    have haI : a ∈ Icc (0:ℝ) 1 := ⟨ha, hab.le.trans hb⟩
    have hbI : b ∈ Icc (0:ℝ) 1 := ⟨ha.trans hab.le, hb⟩
    have hqi : ∀ {x y : ℝ}, x ∈ Icc (0:ℝ) 1 → y ∈ Icc (0:ℝ) 1 →
        IntervalIntegrable (primitiveB f n) volume x y := fun hx hy ↦
      (hd.intervalIntegrable_primitiveB n).mono_set
        (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc hx hy)
    have := integral_add_adjacent_intervals (hqi haI hbI) (hqi hbI one_mem')
    rw [← hd.primitiveA_eq_integral hn haI, ← hd.primitiveA_eq_integral hn hbI] at this
    have hlt : primitiveA f n b < primitiveA f n a :=
      pow_lt_pow_left₀ (hd.costSurvival_strictAntiOn haI hbI hab) (hd.costSurvival_nonneg hbI)
        (by omega)
    linarith
  continuousOn_m := hmc
  strictMonoOn_m := hmm

/-- **First price, procurement: the rest point is a symmetric Bayes–Nash equilibrium** with an
interval-integrable density. -/
theorem firstPrice_isSymmetricBNE {n : ℕ} (hn : 2 ≤ n) :
    IsSymmetricBNE (allocationPayoff 1 id (primitiveA f n)) id
      (allocRest (primitiveA f n) (primitiveB f n) id) :=
  (hd.firstPriceAlloc_dataGen hn continuousOn_id strictMonoOn_id).allocRest_isSymmetricBNE
    zero_le_one

end GenCostDensity

end MobiusPricingGames
