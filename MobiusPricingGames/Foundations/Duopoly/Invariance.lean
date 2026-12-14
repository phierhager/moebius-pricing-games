/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.Duopoly.MaximumPrinciple

/-!
# Invariant slope bounds for the uniform duopoly

# gradient-catastrophe mechanism
-/

namespace MobiusPricingGames.Foundations

open Set Filter Topology

section ReactionMaximumPrinciple

/-- **Barrier/reaction maximum principle with a degenerate boundary.**

Let `v` be continuous on the box `[0,T] × [0,1]` and classically
differentiable on `(0,T] × [0,1]` (up to and including `c = 1`), and suppose
that wherever `v > 0` it satisfies the differential inequality
`v_t ≤ a·v_c`, with a transport coefficient `a` that is nonnegative in the
interior and nonpositive at the boundary `c = 1`.  If `v ≤ 0` initially, then
`v ≤ 0` on the whole box.

No boundary-value hypothesis is needed: the classical `ε`-tilting argument
applies, and at a hypothetical positive tilted maximum `(t̄, c̄)` the
one-sided derivative signs give `v_t ≥ ε > 0` while

* if `c̄ < 1`: the cost slice has a *left*-endpoint maximum on `[c̄, 1]`, so
  `v_c ≤ 0` and `a·v_c ≤ 0` since `a ≥ 0`;
* if `c̄ = 1`: the cost slice has a *right*-endpoint maximum on `[0, 1]`, so
  `v_c ≥ 0` and `a·v_c ≤ 0` since `a(t̄,1) ≤ 0`;

either way `v_t ≤ a·v_c ≤ 0 < ε`, a contradiction.  Letting `ε → 0`
concludes.  This is the maximum principle behind the slope invariance
theorems below, where `a = r/u²` vanishes at `c = 1` because the markup
`r = β − c` does. -/
theorem reaction_maximum_principle
    (v vt vc a : ℝ → ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦ v p.1 p.2) (Icc 0 T ×ˢ Icc 0 1))
    (hvt : ∀ t ∈ Ioc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun s ↦ v s c) (vt t c) t)
    (hvc : ∀ t ∈ Ioc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (fun x ↦ v t x) (vc t c) (Icc 0 1) c)
    (ha : ∀ t ∈ Ioc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1, 0 ≤ a t c)
    (ha1 : ∀ t ∈ Ioc (0:ℝ) T, a t 1 ≤ 0)
    (hreact : ∀ t ∈ Ioc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1,
      0 < v t c → vt t c ≤ a t c * vc t c)
    (hinit : ∀ c ∈ Icc (0:ℝ) 1, v 0 c ≤ 0) :
    ∀ t ∈ Icc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1, v t c ≤ 0 := by
  -- Step 1: for every `ε > 0` the tilted function `v - ε·t` is nonpositive.
  have key : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Icc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1,
      v t c - ε * t ≤ 0 := by
    intro ε hε
    obtain ⟨⟨tm, cm⟩, hmem, hmax⟩ :=
      (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
        (Set.Nonempty.prod ⟨0, left_mem_Icc.2 hT⟩ ⟨0, left_mem_Icc.2 zero_le_one⟩)
        (hcont.sub ((continuous_const.mul continuous_fst).continuousOn))
    have htm : tm ∈ Icc (0:ℝ) T := hmem.1
    have hcm : cm ∈ Icc (0:ℝ) 1 := hmem.2
    have hmax' : ∀ s ∈ Icc (0:ℝ) T, ∀ x ∈ Icc (0:ℝ) 1,
        v s x - ε * s ≤ v tm cm - ε * tm :=
      fun s hs x hx ↦ hmax (Set.mk_mem_prod hs hx)
    -- Step 2: the tilted maximum value is nonpositive.
    have hclaim : v tm cm - ε * tm ≤ 0 := by
      by_contra hgt
      rw [not_le] at hgt
      rcases eq_or_lt_of_le htm.1 with h0 | htm_pos
      -- Case `t̄ = 0`: contradicts the initial bound.
      · rw [← h0] at hgt
        linarith [hinit cm hcm]
      have htmIoc : tm ∈ Ioc (0:ℝ) T := ⟨htm_pos, htm.2⟩
      -- The solution is strictly positive at the tilted maximum.
      have hv_pos : 0 < v tm cm := by
        have hεt : 0 < ε * tm := mul_pos hε htm_pos
        linarith
      -- Time direction: right-endpoint maximum on `[0, t̄]` forces `v_t ≥ ε`.
      have hft : HasDerivAt (fun s ↦ v s cm - ε * s) (vt tm cm - ε) tm := by
        simpa using (hvt tm htmIoc cm hcm).fun_sub ((hasDerivAt_id tm).const_mul ε)
      have hmax_t : IsMaxOn (fun s ↦ v s cm - ε * s) (Icc 0 tm) tm :=
        isMaxOn_iff.mpr fun s hs ↦ hmax' s ⟨hs.1, hs.2.trans htm.2⟩ cm hcm
      have ht_sign : 0 ≤ vt tm cm - ε :=
        deriv_nonneg_of_isMaxOn_Icc_right htm_pos hmax_t hft
      -- Cost direction: `a·v_c ≤ 0` whether `c̄ < 1` or `c̄ = 1`.
      have hfc : HasDerivWithinAt (fun x ↦ v tm x - ε * tm) (vc tm cm) (Icc 0 1) cm :=
        (hvc tm htmIoc cm hcm).sub_const (ε * tm)
      have hac : a tm cm * vc tm cm ≤ 0 := by
        rcases eq_or_lt_of_le hcm.2 with h1 | hcm_lt
        -- Case `c̄ = 1`: right-endpoint maximum on `[0,1]` gives `v_c ≥ 0`,
        -- and the boundary sign `a(t̄,1) ≤ 0` closes.
        · subst h1
          have hmax_c : IsMaxOn (fun x ↦ v tm x - ε * tm) (Icc 0 1) 1 :=
            isMaxOn_iff.mpr fun x hx ↦ hmax' tm htm x hx
          have hc_sign : 0 ≤ vc tm 1 :=
            deriv_nonneg_of_isMaxOn_Icc_right_within one_pos hmax_c hfc
          exact mul_nonpos_iff.mpr (Or.inr ⟨ha1 tm htmIoc, hc_sign⟩)
        -- Case `c̄ < 1`: left-endpoint maximum on `[c̄,1]` gives `v_c ≤ 0`,
        -- and the interior sign `a ≥ 0` closes.
        · have hmax_c : IsMaxOn (fun x ↦ v tm x - ε * tm) (Icc cm 1) cm :=
            isMaxOn_iff.mpr fun x hx ↦ hmax' tm htm x ⟨hcm.1.trans hx.1, hx.2⟩
          have hsub : Icc cm 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hcm.1 le_rfl
          have hc_sign : vc tm cm ≤ 0 :=
            deriv_nonpos_of_isMaxOn_Icc_left_within hcm_lt hmax_c (hfc.mono hsub)
          exact mul_nonpos_iff.mpr (Or.inl ⟨ha tm htmIoc cm hcm, hc_sign⟩)
      -- The reaction inequality forbids `v_t > 0` at such a point.
      have hineq := hreact tm htmIoc cm hcm hv_pos
      linarith
    intro t ht c hc
    linarith [hmax' t ht c hc]
  -- Step 3: let `ε → 0`.
  intro t ht c hc
  by_contra hlt
  rw [not_le] at hlt
  have hT1 : (0:ℝ) < T + 1 := by linarith
  set ε := v t c / (2 * (T + 1)) with hε_def
  have hε : 0 < ε := by
    rw [hε_def]
    exact div_pos hlt (by linarith)
  have h1 := key ε hε t ht c hc
  have h2 : ε * t ≤ v t c / 2 := by
    have ht' : t ≤ T + 1 := by linarith [ht.2]
    have hne : T + 1 ≠ 0 := hT1.ne'
    calc ε * t ≤ ε * (T + 1) := mul_le_mul_of_nonneg_left ht' hε.le
      _ = v t c / 2 := by rw [hε_def]; field_simp
  linarith

end ReactionMaximumPrinciple

section SlopeInvariance

/-- **Upper slope bound: forward invariance of the slope ceiling.**

Let `u` be a classical solution on `[0,T] × [0,1]` of the differentiated
slope equation `u_t = (r/u²)·u_c + (1 − 2u)/u`, with `u > 0`,
nonnegative markup `r ≥ 0`, and the boundary markup `r(t,1) = 0` (from
`β(t,1) = 1`).  If `u(0,·) ≤ M` with `M ≥ 1/2`, then `u ≤ M` on the whole
box.

Proof: apply `reaction_maximum_principle` to `v = u − M` with transport
coefficient `a = r/u² ≥ 0`, which vanishes at `c = 1`.  Where `v > 0` we have
`u > M ≥ 1/2`, so the reaction `(1 − 2u)/u` is negative and
`u_t = a·u_c + (1 − 2u)/u ≤ a·u_c = a·v_c`. -/
theorem slope_upper_invariance
    (u ut uc r : ℝ → ℝ → ℝ) (T M : ℝ) (hT : 0 ≤ T) (hM : 1 / 2 ≤ M)
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc 0 T ×ˢ Icc 0 1))
    (hut : ∀ t ∈ Ioc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun s ↦ u s c) (ut t c) t)
    (huc : ∀ t ∈ Ioc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (fun x ↦ u t x) (uc t c) (Icc 0 1) c)
    (hpos : ∀ t ∈ Ioc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1, 0 < u t c)
    (hr : ∀ t ∈ Ioc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1, 0 ≤ r t c)
    (hr1 : ∀ t ∈ Ioc (0:ℝ) T, r t 1 = 0)
    (hpde : ∀ t ∈ Ioc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1,
      ut t c = r t c / u t c ^ 2 * uc t c + (1 - 2 * u t c) / u t c)
    (hinit : ∀ c ∈ Icc (0:ℝ) 1, u 0 c ≤ M) :
    ∀ t ∈ Icc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1, u t c ≤ M := by
  intro t ht c hc
  have h : u t c - M ≤ 0 :=
    reaction_maximum_principle (fun t c ↦ u t c - M) ut uc
      (fun t c ↦ r t c / u t c ^ 2) T hT
      (hcont.sub continuousOn_const)
      (fun t ht c hc ↦ (hut t ht c hc).sub_const M)
      (fun t ht c hc ↦ (huc t ht c hc).sub_const M)
      (fun t ht c hc ↦ div_nonneg (hr t ht c hc) (sq_nonneg _))
      (fun t ht ↦ by simp [hr1 t ht])
      (fun t ht c hc hv ↦ by
        have hu := hpos t ht c hc
        have hv' : 0 < u t c - M := hv
        have h2u : (1 - 2 * u t c) / u t c < 0 :=
          div_neg_of_neg_of_pos (by linarith) hu
        have hpde' := hpde t ht c hc
        show ut t c ≤ r t c / u t c ^ 2 * uc t c
        linarith)
      (fun c hc ↦ sub_nonpos.mpr (hinit c hc))
      t ht c hc
  linarith

/-- **Lower slope bound: forward invariance of the slope floor.**

Mirror of `slope_upper_invariance`: if `u(0,·) ≥ m` with `m ≤ 1/2`, then
`u ≥ m` on the whole box.  Apply `reaction_maximum_principle` to
`v = m − u` with the same transport coefficient `a = r/u²`: where `v > 0` we
have `u < m ≤ 1/2`, so the reaction `(1 − 2u)/u` is positive and
`v_t = −a·u_c − (1 − 2u)/u ≤ a·v_c`. -/
theorem slope_lower_invariance
    (u ut uc r : ℝ → ℝ → ℝ) (T m : ℝ) (hT : 0 ≤ T) (hm : m ≤ 1 / 2)
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc 0 T ×ˢ Icc 0 1))
    (hut : ∀ t ∈ Ioc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun s ↦ u s c) (ut t c) t)
    (huc : ∀ t ∈ Ioc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (fun x ↦ u t x) (uc t c) (Icc 0 1) c)
    (hpos : ∀ t ∈ Ioc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1, 0 < u t c)
    (hr : ∀ t ∈ Ioc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1, 0 ≤ r t c)
    (hr1 : ∀ t ∈ Ioc (0:ℝ) T, r t 1 = 0)
    (hpde : ∀ t ∈ Ioc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1,
      ut t c = r t c / u t c ^ 2 * uc t c + (1 - 2 * u t c) / u t c)
    (hinit : ∀ c ∈ Icc (0:ℝ) 1, m ≤ u 0 c) :
    ∀ t ∈ Icc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1, m ≤ u t c := by
  intro t ht c hc
  have h : m - u t c ≤ 0 :=
    reaction_maximum_principle (fun t c ↦ m - u t c)
      (fun t c ↦ -ut t c) (fun t c ↦ -uc t c)
      (fun t c ↦ r t c / u t c ^ 2) T hT
      (continuousOn_const.sub hcont)
      (fun t ht c hc ↦ (hut t ht c hc).const_sub m)
      (fun t ht c hc ↦ (huc t ht c hc).const_sub m)
      (fun t ht c hc ↦ div_nonneg (hr t ht c hc) (sq_nonneg _))
      (fun t ht ↦ by simp [hr1 t ht])
      (fun t ht c hc hv ↦ by
        have hu := hpos t ht c hc
        have hv' : 0 < m - u t c := hv
        have h2u : 0 < (1 - 2 * u t c) / u t c :=
          div_pos (by linarith) hu
        have hpde' := hpde t ht c hc
        show -ut t c ≤ r t c / u t c ^ 2 * -uc t c
        have hflip : r t c / u t c ^ 2 * -uc t c
            = -(r t c / u t c ^ 2 * uc t c) := by ring
        rw [hflip]
        linarith)
      (fun c hc ↦ sub_nonpos.mpr (hinit c hc))
      t ht c hc
  linarith

/-- **Forward invariance of the slope interval, proved.**

For classical solutions of the differentiated slope equation with
positive slope, nonnegative markup `r ≥ 0` (discharged for classical
solutions by `markup_nonneg_invariance` in `MobiusPricingGames.Foundations.Duopoly.MaximumPrinciple`), and
boundary markup `r(t,1) = 0`, initial data in `[m₀, M₀]` stay in
`[min(m₀, 1/2), max(M₀, 1/2)]` forever: both endpoint conditions
`min(m₀,1/2) ≤ 1/2` and `max(M₀,1/2) ≥ 1/2` hold automatically, so there are
no side conditions.

The differentiated slope equation is what any C² classical solution of the
mean dynamics (GF) `β_t = (1−c) − (β−c)/β_c` satisfies after differentiating
in `c` (with `r = β − c`, `u = β_c`); it is taken as the hypothesis here. -/
theorem slope_interval_invariance
    (u ut uc r : ℝ → ℝ → ℝ) (T m₀ M₀ : ℝ) (hT : 0 ≤ T)
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc 0 T ×ˢ Icc 0 1))
    (hut : ∀ t ∈ Ioc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun s ↦ u s c) (ut t c) t)
    (huc : ∀ t ∈ Ioc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (fun x ↦ u t x) (uc t c) (Icc 0 1) c)
    (hpos : ∀ t ∈ Ioc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1, 0 < u t c)
    (hr : ∀ t ∈ Ioc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1, 0 ≤ r t c)
    (hr1 : ∀ t ∈ Ioc (0:ℝ) T, r t 1 = 0)
    (hpde : ∀ t ∈ Ioc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1,
      ut t c = r t c / u t c ^ 2 * uc t c + (1 - 2 * u t c) / u t c)
    (hinit : ∀ c ∈ Icc (0:ℝ) 1, m₀ ≤ u 0 c ∧ u 0 c ≤ M₀) :
    ∀ t ∈ Icc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1,
      min m₀ (1 / 2) ≤ u t c ∧ u t c ≤ max M₀ (1 / 2) := by
  intro t ht c hc
  constructor
  · exact slope_lower_invariance u ut uc r T (min m₀ (1 / 2)) hT
      (min_le_right _ _) hcont hut huc hpos hr hr1 hpde
      (fun c hc ↦ (min_le_left _ _).trans (hinit c hc).1) t ht c hc
  · exact slope_upper_invariance u ut uc r T (max M₀ (1 / 2)) hT
      (le_max_right _ _) hcont hut huc hpos hr hr1 hpde
      (fun c hc ↦ (hinit c hc).2.trans (le_max_left _ _)) t ht c hc

end SlopeInvariance

section GradientCatastrophe

/-- The blow-up time `t* = log((B/A)/(w₀ + B/A))/A` at which the explicit
solution `riccatiLinearSolution` of `ẇ = A·w + B` reaches `0`. -/
noncomputable def riccatiBlowupTime (A B w0 : ℝ) : ℝ :=
  Real.log (B / A / (w0 + B / A)) / A

/-- The explicit solution `w(t) = (w₀ + B/A)·e^{At} − B/A` of the linear
equation `ẇ = A·w + B` with `w(0) = w₀`. -/
noncomputable def riccatiLinearSolution (A B w0 : ℝ) (t : ℝ) : ℝ :=
  (w0 + B / A) * Real.exp (A * t) - B / A

/-- The explicit solution takes the prescribed initial value. -/
theorem riccati_solution_apply_zero (A B w0 : ℝ) :
    riccatiLinearSolution A B w0 0 = w0 := by
  simp [riccatiLinearSolution]

/-- The explicit solution solves `ẇ = A·w + B` everywhere. -/
theorem riccati_solution_hasDerivAt (A B w0 : ℝ) (hA : A ≠ 0) (t : ℝ) :
    HasDerivAt (riccatiLinearSolution A B w0)
      (A * riccatiLinearSolution A B w0 t + B) t := by
  unfold riccatiLinearSolution
  have h : HasDerivAt (fun s ↦ (w0 + B / A) * Real.exp (A * s) - B / A)
      ((w0 + B / A) * (Real.exp (A * t) * A)) t := by
    have h0 : HasDerivAt (fun s : ℝ ↦ Real.exp (A * s)) (Real.exp (A * t) * A) t := by
      simpa using ((hasDerivAt_id t).const_mul A).exp
    simpa using (h0.const_mul (w0 + B / A)).sub_const (B / A)
  have heq : A * ((w0 + B / A) * Real.exp (A * t) - B / A) + B
      = (w0 + B / A) * (Real.exp (A * t) * A) := by
    field_simp
    ring
  rw [heq]
  exact h

/-- Unfolding `A · t*` to the logarithm. -/
theorem riccati_blowupTime_mul (A B w0 : ℝ) (hA : A ≠ 0) :
    A * riccatiBlowupTime A B w0 = Real.log (B / A / (w0 + B / A)) := by
  unfold riccatiBlowupTime
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hA]

/-- The blow-up time is strictly positive for data `w₀ ∈ (−B/A, 0)`. -/
theorem riccati_blowupTime_pos (A B w0 : ℝ) (hA : 0 < A) (_hB : 0 < B)
    (hw0 : -(B / A) < w0) (hw0' : w0 < 0) :
    0 < riccatiBlowupTime A B w0 := by
  have hs : 0 < w0 + B / A := by linarith
  have hratio : 1 < B / A / (w0 + B / A) := (one_lt_div hs).mpr (by linarith)
  exact div_pos (Real.log_pos hratio) hA

/-- The explicit solution vanishes exactly at the blow-up time. -/
theorem riccati_solution_blowupTime (A B w0 : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hw0 : -(B / A) < w0) :
    riccatiLinearSolution A B w0 (riccatiBlowupTime A B w0) = 0 := by
  have hs : 0 < w0 + B / A := by linarith
  have hX : 0 < B / A / (w0 + B / A) := div_pos (div_pos hB hA) hs
  unfold riccatiLinearSolution
  rw [riccati_blowupTime_mul A B w0 hA.ne', Real.exp_log hX,
    mul_comm, div_mul_cancel₀ _ hs.ne', sub_self]

/-- The explicit solution is strictly negative strictly before the blow-up
time. -/
theorem riccati_solution_neg_of_lt (A B w0 : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hw0 : -(B / A) < w0) {t : ℝ} (ht : t < riccatiBlowupTime A B w0) :
    riccatiLinearSolution A B w0 t < 0 := by
  have hs : 0 < w0 + B / A := by linarith
  have hX : 0 < B / A / (w0 + B / A) := div_pos (div_pos hB hA) hs
  have hAt : A * t < Real.log (B / A / (w0 + B / A)) := by
    have h := mul_lt_mul_of_pos_left ht hA
    rwa [riccati_blowupTime_mul A B w0 hA.ne'] at h
  have hexp : Real.exp (A * t) < B / A / (w0 + B / A) :=
    calc Real.exp (A * t)
        < Real.exp (Real.log (B / A / (w0 + B / A))) := Real.exp_lt_exp.mpr hAt
      _ = B / A / (w0 + B / A) := Real.exp_log hX
  have h2 : Real.exp (A * t) * (w0 + B / A) < B / A := (lt_div_iff₀ hs).mp hexp
  unfold riccatiLinearSolution
  nlinarith [h2]

end GradientCatastrophe

end MobiusPricingGames.Foundations
