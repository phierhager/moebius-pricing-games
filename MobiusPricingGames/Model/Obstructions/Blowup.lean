/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import OptimizationDynamics.Dynamics.MobiusPricing.ClassicalBreakdown
import MobiusPricingGames.Foundations.Duopoly.Characteristics

/-!
# Breakdown of classical solutions

Paper: Proposition 2.6.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology Metric
open scoped NNReal ContDiff

/-! ### Partial derivatives on the plane -/

section Partials

noncomputable abbrev partialTime := Real.partialFst
noncomputable abbrev partialCost := Real.partialSnd

alias hasDerivAt_partialTime := Real.hasDerivAt_partialFst
alias hasDerivAt_partialCost := Real.hasDerivAt_partialSnd
alias contDiff_partialTime := Real.contDiff_partialFst
alias contDiff_partialCost := Real.contDiff_partialSnd

/-- **Symmetry of mixed partials (Schwarz).**  For a `C²` function on the plane,
`∂_c ∂_t F = ∂_t ∂_c F` (mathlib's `ContDiffAt.isSymmSndFDerivAt`). -/
theorem partialCost_partialTime_comm {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (p : ℝ × ℝ) :
    partialCost (partialTime F) p = partialTime (partialCost F) p := by
  have hD : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) p) p :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero p).hasFDerivAt
  have happ : ∀ v : ℝ × ℝ, HasFDerivAt (fun p ↦ fderiv ℝ F p v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ F) p)) p :=
    fun v ↦ (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p hD
  have e1 : partialCost (partialTime F) p = fderiv ℝ (fderiv ℝ F) p (0, 1) (1, 0) := by
    change (fderiv ℝ (fun x ↦ fderiv ℝ F x (1, 0)) p) (0, 1) = _
    rw [(happ (1, 0)).fderiv]
    rfl
  have e2 : partialTime (partialCost F) p = fderiv ℝ (fderiv ℝ F) p (1, 0) (0, 1) := by
    change (fderiv ℝ (fun x ↦ fderiv ℝ F x (0, 1)) p) (1, 0) = _
    rw [(happ (0, 1)).fderiv]
    rfl
  rw [e1, e2]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

end Partials

/-! ### Differentiating the PDE: the slope and curvature equations -/

section DifferentiatedEquations

/-- **The slope equation.**  If a `C²` function `F` solves the PDE
`F_t = 1 − c − (F − c)/F_c` on the time slice `{t} × [0,1]` with `F_c > 0` there, then
differentiating in `c` within `[0,1]` gives, with `u = F_c`, `r = F − c`,

`u_t = (r/u²)·u_c + (1 − 2u)/u`

at every `c ∈ [0,1]` (endpoints included, through one-sided derivatives within `[0,1]`). -/
theorem paperBlowup_slope_equation {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) {t : ℝ}
    (hpos : ∀ c ∈ Icc (0:ℝ) 1, 0 < partialCost F (t, c))
    (hpde : ∀ c ∈ Icc (0:ℝ) 1,
      partialTime F (t, c) = 1 - c - (F (t, c) - c) / partialCost F (t, c))
    {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) :
    partialTime (partialCost F) (t, c)
      = (F (t, c) - c) / partialCost F (t, c) ^ 2 * partialCost (partialCost F) (t, c)
        + (1 - 2 * partialCost F (t, c)) / partialCost F (t, c) := by
  have hu0 : partialCost F (t, c) ≠ 0 := (hpos c hc).ne'
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hud : Differentiable ℝ (partialCost F) :=
    (contDiff_partialCost hF (m := 1) (by norm_num)).differentiable (by norm_num)
  have hβtd : Differentiable ℝ (partialTime F) :=
    (contDiff_partialTime hF (m := 1) (by norm_num)).differentiable (by norm_num)
  -- the cost derivative of the left side
  have hL : HasDerivAt (fun x ↦ partialTime F (t, x)) (partialCost (partialTime F) (t, c)) c :=
    hasDerivAt_partialCost (hβtd (t, c))
  -- the cost derivative of the right side
  have h1 : HasDerivAt (fun x ↦ F (t, x)) (partialCost F (t, c)) c :=
    hasDerivAt_partialCost (hFd (t, c))
  have h2 : HasDerivAt (fun x ↦ partialCost F (t, x)) (partialCost (partialCost F) (t, c)) c :=
    hasDerivAt_partialCost (hud (t, c))
  have hR : HasDerivAt (fun x ↦ 1 - x - (F (t, x) - x) / partialCost F (t, x))
      (-1 - ((partialCost F (t, c) - 1) * partialCost F (t, c)
        - (F (t, c) - c) * partialCost (partialCost F) (t, c)) / partialCost F (t, c) ^ 2) c := by
    have := ((hasDerivAt_const c (1:ℝ)).fun_sub (hasDerivAt_id' c)).fun_sub
      ((h1.fun_sub (hasDerivAt_id' c)).fun_div h2 hu0)
    exact this.congr_deriv (by ring)
  -- both sides agree on `[0,1]`, so their derivatives within `[0,1]` agree
  have h3 : HasDerivWithinAt (fun x ↦ partialTime F (t, x))
      (-1 - ((partialCost F (t, c) - 1) * partialCost F (t, c)
        - (F (t, c) - c) * partialCost (partialCost F) (t, c)) / partialCost F (t, c) ^ 2)
      (Icc 0 1) c :=
    hR.hasDerivWithinAt.congr_of_mem (fun x hx ↦ hpde x hx) hc
  have h4 := (uniqueDiffOn_Icc zero_lt_one c hc).eq_deriv _ hL.hasDerivWithinAt h3
  rw [← partialCost_partialTime_comm hF (t, c), h4]
  field_simp
  ring

/-- **The curvature equation.**  If a `C³` function `F` satisfies the slope equation of
`paperBlowup_slope_equation` on the time slice `{t} × [0,1]`, then at every interior cost
`c ∈ (0,1)` with `u(t,c) ≠ 0`, the curvature `q = F_cc` satisfies

`q_t = (r/u²)·q_c + ((u − 2)/u²)·q − (2r/u³)·q²`   (`u = F_c`, `r = F − c`),

the hypothesis `hq_pde` of `quasilinearLifespan_bound_of_lipschitz`. -/
theorem paperBlowup_curvature_equation {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 3 F) {t : ℝ}
    (hslope : ∀ c ∈ Icc (0:ℝ) 1, partialTime (partialCost F) (t, c)
      = (F (t, c) - c) / partialCost F (t, c) ^ 2 * partialCost (partialCost F) (t, c)
        + (1 - 2 * partialCost F (t, c)) / partialCost F (t, c))
    {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) (hu0 : partialCost F (t, c) ≠ 0) :
    partialTime (partialCost (partialCost F)) (t, c)
      = (F (t, c) - c) / partialCost F (t, c) ^ 2
          * partialCost (partialCost (partialCost F)) (t, c)
        + (partialCost F (t, c) - 2) / partialCost F (t, c) ^ 2
          * partialCost (partialCost F) (t, c)
        - 2 * (F (t, c) - c) / partialCost F (t, c) ^ 3
          * partialCost (partialCost F) (t, c) ^ 2 := by
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hu2 : ContDiff ℝ 2 (partialCost F) := contDiff_partialCost hF (by norm_num)
  have hud : Differentiable ℝ (partialCost F) := hu2.differentiable (by norm_num)
  have hqd : Differentiable ℝ (partialCost (partialCost F)) :=
    (contDiff_partialCost hu2 (m := 1) (by norm_num)).differentiable (by norm_num)
  have hutd : Differentiable ℝ (partialTime (partialCost F)) :=
    (contDiff_partialTime hu2 (m := 1) (by norm_num)).differentiable (by norm_num)
  set u := partialCost F with hu
  set q := partialCost u with hq
  -- the cost derivative of the left side
  have hL : HasDerivAt (fun x ↦ partialTime u (t, x)) (partialCost (partialTime u) (t, c)) c :=
    hasDerivAt_partialCost (hutd (t, c))
  -- the cost derivative of the right side
  have h1 : HasDerivAt (fun x ↦ F (t, x)) (u (t, c)) c := hasDerivAt_partialCost (hFd (t, c))
  have h2 : HasDerivAt (fun x ↦ u (t, x)) (q (t, c)) c := hasDerivAt_partialCost (hud (t, c))
  have h3 : HasDerivAt (fun x ↦ q (t, x)) (partialCost q (t, c)) c :=
    hasDerivAt_partialCost (hqd (t, c))
  have hR : HasDerivAt
      (fun x ↦ (F (t, x) - x) / u (t, x) ^ 2 * q (t, x) + (1 - 2 * u (t, x)) / u (t, x))
      ((F (t, c) - c) / u (t, c) ^ 2 * partialCost q (t, c)
        + (u (t, c) - 2) / u (t, c) ^ 2 * q (t, c)
        - 2 * (F (t, c) - c) / u (t, c) ^ 3 * q (t, c) ^ 2) c := by
    have := (((h1.fun_sub (hasDerivAt_id' c)).fun_div (h2.fun_pow 2)
      (pow_ne_zero 2 hu0)).fun_mul h3).fun_add
      (((hasDerivAt_const c (1:ℝ)).fun_sub (h2.const_mul 2)).fun_div h2 hu0)
    refine this.congr_deriv ?_
    field_simp
    ring
  -- both sides agree near the interior point `c`
  have hev : (fun x ↦ partialTime u (t, x)) =ᶠ[𝓝 c]
      (fun x ↦ (F (t, x) - x) / u (t, x) ^ 2 * q (t, x) + (1 - 2 * u (t, x)) / u (t, x)) := by
    filter_upwards [Icc_mem_nhds hc.1 hc.2] with x hx
    exact hslope x hx
  have h4 := hL.unique (hR.congr_of_eventuallyEq hev)
  rw [← partialCost_partialTime_comm hu2 (t, c), h4]

end DifferentiatedEquations

/-! ### Lipschitz data of the characteristic velocity -/

section Lipschitz

/-- **Uniform Lipschitz bound for the characteristic velocity.**  For a `C²` function `F`
with `F_c > 0` on the compact box `[0,T] × [0,1]`, the characteristic velocity
`V(s, x) = −(F(s,x) − x)/F_c(s,x)²` is Lipschitz in `x ∈ [0,1]` with one constant for all
`s ∈ [0,T]`: its cost derivative `(1 − u)/u² + 2(F − x)·u_c/u³` is continuous on the compact
box, hence bounded, and the mean value inequality applies on the convex set `[0,1]`. -/
theorem paperBlowup_velocity_lipschitz {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) {T : ℝ}
    (hpos : ∀ t ∈ Icc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1, 0 < partialCost F (t, c)) :
    ∃ K : ℝ≥0, ∀ s ∈ Icc (0:ℝ) T,
      LipschitzOnWith K (fun x ↦ -(F (s, x) - x) / partialCost F (s, x) ^ 2) (Icc 0 1) := by
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hu1 : ContDiff ℝ 1 (partialCost F) := contDiff_partialCost hF (by norm_num)
  have hud : Differentiable ℝ (partialCost F) := hu1.differentiable (by norm_num)
  have hqc : Continuous (partialCost (partialCost F)) :=
    (contDiff_partialCost hu1 (m := 0) (by norm_num)).continuous
  have huc : Continuous (partialCost F) := hu1.continuous
  have hFc : Continuous F := hF.continuous
  -- the cost derivative of the velocity
  have hWderiv : ∀ s x, partialCost F (s, x) ≠ 0 →
      HasDerivAt (fun y ↦ -(F (s, y) - y) / partialCost F (s, y) ^ 2)
        ((1 - partialCost F (s, x)) / partialCost F (s, x) ^ 2
          + 2 * (F (s, x) - x) * partialCost (partialCost F) (s, x)
            / partialCost F (s, x) ^ 3) x := by
    intro s x hx
    have h1 : HasDerivAt (fun y ↦ F (s, y)) (partialCost F (s, x)) x :=
      hasDerivAt_partialCost (hFd (s, x))
    have h2 : HasDerivAt (fun y ↦ partialCost F (s, y)) (partialCost (partialCost F) (s, x)) x :=
      hasDerivAt_partialCost (hud (s, x))
    have := ((h1.fun_sub (hasDerivAt_id' x)).fun_neg).fun_div (h2.fun_pow 2) (pow_ne_zero 2 hx)
    refine this.congr_deriv ?_
    field_simp
    ring
  -- it is continuous, hence bounded, on the compact box
  have hbox : IsCompact (Icc (0:ℝ) T ×ˢ Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hWcont : ContinuousOn (fun p : ℝ × ℝ ↦ (1 - partialCost F p) / partialCost F p ^ 2
      + 2 * (F p - p.2) * partialCost (partialCost F) p / partialCost F p ^ 3)
      (Icc (0:ℝ) T ×ˢ Icc (0:ℝ) 1) := by
    refine ContinuousOn.add ?_ ?_
    · exact (continuousOn_const.sub huc.continuousOn).div (huc.continuousOn.pow 2)
        (fun p hp ↦ pow_ne_zero 2 (hpos p.1 hp.1 p.2 hp.2).ne')
    · exact ((continuousOn_const.mul (hFc.continuousOn.sub continuous_snd.continuousOn)).mul
        hqc.continuousOn).div (huc.continuousOn.pow 3)
        (fun p hp ↦ pow_ne_zero 3 (hpos p.1 hp.1 p.2 hp.2).ne')
  obtain ⟨C, hC⟩ := hbox.exists_bound_of_continuousOn hWcont
  -- the mean value inequality on `[0,1]`
  refine ⟨C.toNNReal, fun s hs ↦ ?_⟩
  refine (convex_Icc (0:ℝ) 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun x hx ↦ (hWderiv s x (hpos s hs x hx).ne').hasDerivWithinAt) ?_
  intro x hx
  have := hC (s, x) ⟨hs, hx⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
  exact le_max_of_le_left this

end Lipschitz

/-! ### Numerics: the lifespan for the window `[1/4, 3/4]` at `c₀ = 1/2` -/

section Numerics

/-- **Steepness threshold.**  With `m = 1/4`, `M = 3/4`, `c₀ = 1/2` one has `A = 28`,
`B = 16/27`, `B/A = 4/189`, and every `q₀ ≤ −100` satisfies `−B/A < 1/q₀`. -/
theorem paperBlowup_threshold {q₀ : ℝ} (hq : q₀ ≤ -100) :
    -(quasilinearLifespanB (3/4) (1/2) / quasilinearLifespanA (1/4)) < 1/q₀ := by
  have hA : quasilinearLifespanA (1/4) = 28 := by unfold quasilinearLifespanA; norm_num
  have hB : quasilinearLifespanB (3/4) (1/2) = 16/27 := by unfold quasilinearLifespanB; norm_num
  have hq0 : q₀ < 0 := by linarith
  have hw : -1/100 ≤ 1/q₀ := by rw [le_div_iff_of_neg hq0]; linarith
  rw [hA, hB]
  linarith

/-- **The lifespan is below `1/40`.**  For `q₀ ≤ −100`,
`t* = log((B/A)/(1/q₀ + B/A))/A ≤ log(400/211)/28 < 0.7/28 = 1/40`, using
`e^{0.7} ≥ 1 + 0.7 + 0.7²/2 = 1.945 > 400/211`. -/
theorem paperBlowup_lifespan_lt {q₀ : ℝ} (hq : q₀ ≤ -100) :
    quasilinearLifespan (1/4) (3/4) (1/2) q₀ < 1/40 := by
  have hA : quasilinearLifespanA (1/4) = 28 := by unfold quasilinearLifespanA; norm_num
  have hB : quasilinearLifespanB (3/4) (1/2) = 16/27 := by unfold quasilinearLifespanB; norm_num
  have hq0 : q₀ < 0 := by linarith
  have hw : -1/100 ≤ 1/q₀ := by rw [le_div_iff_of_neg hq0]; linarith
  unfold quasilinearLifespan riccatiBlowupTime
  rw [hA, hB]
  have hdpos : (0:ℝ) < 1/q₀ + 16/27/28 := by linarith
  have hXpos : (0:ℝ) < 16/27/28/(1/q₀ + 16/27/28) := div_pos (by norm_num) hdpos
  have hX : 16/27/28/(1/q₀ + 16/27/28) ≤ (400:ℝ)/211 := by
    rw [div_le_iff₀ hdpos]
    nlinarith
  have hlog : Real.log (16/27/28/(1/q₀ + 16/27/28)) < 7/10 := by
    rw [Real.log_lt_iff_lt_exp hXpos]
    have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 7/10)
    calc 16/27/28/(1/q₀ + 16/27/28) ≤ (400:ℝ)/211 := hX
      _ < 1 + 7/10 + (7/10)^2/2 := by norm_num
      _ ≤ Real.exp (7/10) := this
  rw [div_lt_iff₀ (by norm_num)]
  linarith

end Numerics

/-! ### The proposition: finite-time breakdown of classical solutions -/

section Breakdown

/-- **Classical solutions break down in finite time (paper proposition).**

Let the datum `b` have `b(1) = 1`, slopes `1/4 ≤ b′ ≤ 3/4` on `[0,1]` and curvature
`b″(1/2) ≤ −100`.  Then for every horizon `T ≥ 1/40` there is **no** `C³` function `β` on
`ℝ²` with `β(0,·) = b` on `[0,1]`, `β(t,1) = 1`, and, at every point of the box
`[0,T] × [0,1]`, `β_c > 0`, `c ≤ β ≤ 1` and the PDE `β_t = 1 − c − (β − c)/β_c`.

Proof: the slope `u = β_c` satisfies the differentiated equation and stays in `[1/4, 3/4]`
(`paperBlowup_slope_equation`, `slope_interval_invariance`); the curvature `q = β_cc`
satisfies the Riccati-type equation (`paperBlowup_curvature_equation`); with the Lipschitz
data of the characteristic velocity (`paperBlowup_velocity_lipschitz`),
`quasilinearLifespan_bound_of_lipschitz` gives `T < t*`, and `t* < 1/40`
(`paperBlowup_lifespan_lt`).  The corner compatibility `b 1 = 1` is implied by any
solution and is not used. -/
theorem paper_blowup (b : ℝ → ℝ) (_hb1 : b 1 = 1)
    (hbd : ∀ c ∈ Icc (0:ℝ) 1, 1/4 ≤ deriv b c ∧ deriv b c ≤ 3/4)
    (hbdd : deriv (deriv b) (1/2) ≤ -100) {T : ℝ} (hT : 1/40 ≤ T) :
    ¬ ∃ β : ℝ → ℝ → ℝ, ContDiff ℝ 3 (Function.uncurry β) ∧
      (∀ c ∈ Icc (0:ℝ) 1, β 0 c = b c) ∧ (∀ t ∈ Icc (0:ℝ) T, β t 1 = 1) ∧
      ∀ t ∈ Icc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1, 0 < deriv (β t) c ∧ c ≤ β t c ∧ β t c ≤ 1 ∧
        deriv (fun s ↦ β s c) t = 1 - c - (β t c - c) / deriv (β t) c := by
  rintro ⟨β, hβ, hinit, hbdry, hsol⟩
  have hT0 : 0 ≤ T := by linarith
  set F : ℝ × ℝ → ℝ := Function.uncurry β with hFdef
  -- regularity of the solution and of its partial-derivative fields
  have hFd : Differentiable ℝ F := hβ.differentiable (by norm_num)
  have hu2 : ContDiff ℝ 2 (partialCost F) := contDiff_partialCost hβ (by norm_num)
  have hud : Differentiable ℝ (partialCost F) := hu2.differentiable (by norm_num)
  have huc : Continuous (partialCost F) := hu2.continuous
  have hq1 : ContDiff ℝ 1 (partialCost (partialCost F)) := contDiff_partialCost hu2 (by norm_num)
  have hqd : Differentiable ℝ (partialCost (partialCost F)) := hq1.differentiable (by norm_num)
  have hqc : Continuous (partialCost (partialCost F)) := hq1.continuous
  have hqtc : Continuous (partialTime (partialCost (partialCost F))) :=
    (contDiff_partialTime hq1 (m := 0) (by norm_num)).continuous
  have hqcc : Continuous (partialCost (partialCost (partialCost F))) :=
    (contDiff_partialCost hq1 (m := 0) (by norm_num)).continuous
  -- the one-variable derivatives of the statement are the partial derivatives
  have hβc : ∀ t x, HasDerivAt (β t) (partialCost F (t, x)) x :=
    fun t x ↦ hasDerivAt_partialCost (hFd (t, x))
  have hβs : ∀ t x, HasDerivAt (fun s ↦ β s x) (partialTime F (t, x)) t :=
    fun t x ↦ hasDerivAt_partialTime (hFd (t, x))
  have hdc : ∀ t x, deriv (β t) x = partialCost F (t, x) := fun t x ↦ (hβc t x).deriv
  have hds : ∀ t x, deriv (fun s ↦ β s x) t = partialTime F (t, x) :=
    fun t x ↦ (hβs t x).deriv
  have hpos : ∀ t ∈ Icc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1, 0 < partialCost F (t, c) :=
    fun t ht c hc ↦ by rw [← hdc]; exact (hsol t ht c hc).1
  have hpde : ∀ t ∈ Icc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1,
      partialTime F (t, c) = 1 - c - (F (t, c) - c) / partialCost F (t, c) :=
    fun t ht c hc ↦ by rw [← hds, ← hdc]; exact (hsol t ht c hc).2.2.2
  -- Step 1: the slope equation on the closed box
  have hslopePDE : ∀ t ∈ Icc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1, partialTime (partialCost F) (t, c)
      = (F (t, c) - c) / partialCost F (t, c) ^ 2 * partialCost (partialCost F) (t, c)
        + (1 - 2 * partialCost F (t, c)) / partialCost F (t, c) :=
    fun t ht c hc ↦
      paperBlowup_slope_equation (hβ.of_le (by norm_num)) (hpos t ht) (hpde t ht) hc
  -- the initial slope is the slope of the datum, in `[1/4, 3/4]`
  have hu0b : ∀ c ∈ Ioo (0:ℝ) 1, partialCost F (0, c) = deriv b c := by
    intro c hc
    rw [← hdc]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds hc.1 hc.2] with x hx
    exact hinit x (Ioo_subset_Icc_self hx)
  have hinit_slope : ∀ c ∈ Icc (0:ℝ) 1,
      1/4 ≤ partialCost F (0, c) ∧ partialCost F (0, c) ≤ 3/4 := by
    have hcont0 : Continuous (fun x ↦ partialCost F (0, x)) :=
      huc.comp (continuous_const.prodMk continuous_id)
    have hclosed : IsClosed {x : ℝ | 1/4 ≤ partialCost F (0, x) ∧ partialCost F (0, x) ≤ 3/4} :=
      (isClosed_le continuous_const hcont0).inter (isClosed_le hcont0 continuous_const)
    have hsub : Ioo (0:ℝ) 1
        ⊆ {x : ℝ | 1/4 ≤ partialCost F (0, x) ∧ partialCost F (0, x) ≤ 3/4} := by
      intro x hx
      rw [Set.mem_ofPred_eq, hu0b x hx]
      exact hbd x (Ioo_subset_Icc_self hx)
    intro c hc
    rw [← closure_Ioo (zero_ne_one' ℝ)] at hc
    exact hclosed.closure_subset_iff.mpr hsub hc
  -- Step 2: the slope window `[1/4, 3/4]`, by the invariance principle
  have hwin := slope_interval_invariance (fun t c ↦ partialCost F (t, c))
    (fun t c ↦ partialTime (partialCost F) (t, c))
    (fun t c ↦ partialCost (partialCost F) (t, c)) (fun t c ↦ β t c - c)
    T (1/4) (3/4) hT0 huc.continuousOn
    (fun t _ c _ ↦ hasDerivAt_partialTime (hud (t, c)))
    (fun t _ c _ ↦ (hasDerivAt_partialCost (hud (t, c))).hasDerivWithinAt)
    (fun t ht c hc ↦ hpos t (Ioc_subset_Icc_self ht) c hc)
    (fun t ht c hc ↦ sub_nonneg.mpr (hsol t (Ioc_subset_Icc_self ht) c hc).2.1)
    (fun t ht ↦ by simp [hbdry t (Ioc_subset_Icc_self ht)])
    (fun t ht c hc ↦ hslopePDE t (Ioc_subset_Icc_self ht) c hc)
    hinit_slope
  have hslope : ∀ t ∈ Icc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1,
      partialCost F (t, c) ∈ Icc (1/4 : ℝ) (3/4) := by
    intro t ht c hc
    have h := hwin t ht c hc
    rw [min_eq_left (by norm_num), max_eq_left (by norm_num)] at h
    exact h
  -- Step 3: the curvature equation in the open box
  have hqPDE : ∀ t ∈ Ioo (0:ℝ) T, ∀ c ∈ Ioo (0:ℝ) 1,
      partialTime (partialCost (partialCost F)) (t, c)
        = (β t c - c) / partialCost F (t, c) ^ 2
            * partialCost (partialCost (partialCost F)) (t, c)
          + (partialCost F (t, c) - 2) / partialCost F (t, c) ^ 2
            * partialCost (partialCost F) (t, c)
          - 2 * (β t c - c) / partialCost F (t, c) ^ 3
            * partialCost (partialCost F) (t, c) ^ 2 :=
    fun t ht c hc ↦ paperBlowup_curvature_equation hβ (hslopePDE t (Ioo_subset_Icc_self ht)) hc
      (hpos t (Ioo_subset_Icc_self ht) c (Ioo_subset_Icc_self hc)).ne'
  -- the initial curvature at the foot `c₀ = 1/2` is `b″(1/2) ≤ −100`
  have hq₀ : partialCost (partialCost F) (0, 1/2) = deriv (deriv b) (1/2) := by
    have h1 : HasDerivAt (fun x ↦ partialCost F (0, x))
        (partialCost (partialCost F) (0, 1/2)) (1/2) :=
      hasDerivAt_partialCost (hud (0, 1/2))
    rw [← h1.deriv]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ) < 1)]
      with x hx
    exact hu0b x hx
  have hq₀le : partialCost (partialCost F) (0, 1/2) ≤ -100 := hq₀ ▸ hbdd
  have hlife := paperBlowup_lifespan_lt hq₀le
  -- Step 4: Picard–Lindelöf data for the characteristic velocity on `closedBall (1/2) (1/2)`
  obtain ⟨K, hK⟩ := paperBlowup_velocity_lipschitz (hβ.of_le (by norm_num)) hpos
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (a : ℝ) = 1/2 := ⟨⟨1/2, by norm_num⟩, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0, (L : ℝ) = 16 := ⟨⟨16, by norm_num⟩, rfl⟩
  have hball : closedBall (1/2 : ℝ) a = Icc 0 1 := by
    rw [Real.closedBall_eq_Icc, ha]
    norm_num
  -- the explicit lifespan bound of the quasilinear characteristics
  have hmain := quasilinearLifespan_bound_of_lipschitz β (fun t c ↦ partialCost F (t, c))
    (fun t c ↦ partialCost (partialCost F) (t, c))
    (fun t c ↦ partialTime (partialCost (partialCost F)) (t, c))
    (fun t c ↦ partialCost (partialCost (partialCost F)) (t, c))
    T (1/4) (3/4) (1/2) (partialCost (partialCost F) (0, 1/2))
    a L K hT0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hslope (fun t _ c _ ↦ hβc t c)
    (fun t _ ↦ (huc.comp (continuous_const.prodMk continuous_id)).continuousOn)
    hbdry hqc.continuousOn
    (fun t _ c _ ↦ hasDerivAt_partialTime (hqd (t, c)))
    (fun t _ c _ ↦ hasDerivAt_partialCost (hqd (t, c)))
    hqtc.continuousOn hqcc.continuousOn hqPDE hball.le
    (fun s hs ↦ by rw [hball]; exact hK s hs)
    (fun x hx ↦ by
      rw [hball] at hx
      have h1 : Continuous (fun s ↦ β s x) :=
        hβ.continuous.comp (continuous_id.prodMk continuous_const)
      have h2 : Continuous (fun s ↦ partialCost F (s, x)) :=
        huc.comp (continuous_id.prodMk continuous_const)
      exact ((h1.sub continuous_const).neg.continuousOn).div (h2.pow 2).continuousOn
        (fun s hs ↦ pow_ne_zero 2 (hpos s hs x hx).ne'))
    (fun s hs x hx ↦ by
      rw [hball] at hx
      have hr0 : 0 ≤ β s x - x := sub_nonneg.mpr (hsol s hs x hx).2.1
      have hr1 : β s x - x ≤ 1 := by linarith [(hsol s hs x hx).2.2.1, hx.1]
      have hu : 1/4 ≤ partialCost F (s, x) := (hslope s hs x hx).1
      have hu2 : 1/16 ≤ partialCost F (s, x) ^ 2 := by nlinarith
      rw [hL, neg_div, abs_neg, abs_of_nonneg (div_nonneg hr0 (sq_nonneg _)),
        div_le_iff₀ (by positivity)]
      nlinarith)
    (by
      rw [hL, ha]
      have := min_le_right T
        (quasilinearLifespan (1/4) (3/4) (1/2) (partialCost (partialCost F) (0, 1/2)))
      linarith)
    rfl (by linarith) (paperBlowup_threshold hq₀le) (by linarith)
  -- `T < t* < 1/40 ≤ T`
  linarith

end Breakdown

/-! ### The explicit steep datum -/

section Datum

noncomputable abbrev paperBlowupDatum := OptimizationDynamics.Game.MobiusPricing.uniformDuopolySmoothDatum

alias paperBlowupDatum_contDiff := OptimizationDynamics.Game.MobiusPricing.uniformDuopolySmoothDatum_contDiff
alias paperBlowupDatum_one := OptimizationDynamics.Game.MobiusPricing.uniformDuopolySmoothDatum_one
alias paperBlowupDatum_hasDerivAt := OptimizationDynamics.Game.MobiusPricing.uniformDuopolySmoothDatum_hasDerivAt
alias deriv_paperBlowupDatum := OptimizationDynamics.Game.MobiusPricing.deriv_uniformDuopolySmoothDatum
alias paperBlowupDatum_deriv_bounds := OptimizationDynamics.Game.MobiusPricing.uniformDuopolySmoothDatum_deriv_bounds
alias paperBlowupDatum_deriv_deriv_half := OptimizationDynamics.Game.MobiusPricing.uniformDuopolySmoothDatum_deriv_deriv_half
alias paperBlowupDatum_mem := OptimizationDynamics.Game.MobiusPricing.uniformDuopolySmoothDatum_mem
alias paperBlowupDatum_spec := OptimizationDynamics.Game.MobiusPricing.uniformDuopolySmoothDatum_spec

/-- **Breakdown for the explicit datum.**  No `C³` classical solution with datum
`paperBlowupDatum` exists on `[0,T]` for any `T ≥ 1/40`. -/
theorem paper_blowup_example {T : ℝ} (hT : 1/40 ≤ T) :
    ¬ ∃ β : ℝ → ℝ → ℝ, ContDiff ℝ 3 (Function.uncurry β) ∧
      (∀ c ∈ Icc (0:ℝ) 1, β 0 c = paperBlowupDatum c) ∧ (∀ t ∈ Icc (0:ℝ) T, β t 1 = 1) ∧
      ∀ t ∈ Icc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1, 0 < deriv (β t) c ∧ c ≤ β t c ∧ β t c ≤ 1 ∧
        deriv (fun s ↦ β s c) t = 1 - c - (β t c - c) / deriv (β t) c :=
  paper_blowup paperBlowupDatum paperBlowupDatum_spec.2.1 paperBlowupDatum_spec.2.2.1
    paperBlowupDatum_spec.2.2.2.1.le hT

end Datum

end MobiusPricingGames
