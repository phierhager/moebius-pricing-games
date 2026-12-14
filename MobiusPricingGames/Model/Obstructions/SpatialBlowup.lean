/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Model.Obstructions.C1Blowup

/-!
# Spatial nondifferentiability at positive time

This strengthens the joint C¹ obstruction to failure of `DifferentiableAt ℝ (β t) c`.
The lower-test argument uses spatial differentiability only, with no time
derivative or continuity of spatial derivatives assumed for the solution.

* `paper_blowup_spatial_nondifferentiable`: every solution from the same smooth
  `paperBlowupDatum` has `0<t<1/200` and `0<c<1` with
  `¬ DifferentiableAt ℝ (β t) c`.
* `paper_blowup_smooth_to_nondifferentiable`: packages smoothness and feasibility
  of the datum, existence of a global continuous solution, and a continuous but
  nondifferentiable spatial slice at a positive time.

## Proof

Use the three upper barriers of `C1Blowup.lean`. Continuity and their strict
boundary/final-time gaps give an interior right-sided maximum `(t₀,c₀)` of
`β(t,c) - middle(t,c) + t/100`. If `β(t₀,·)` were differentiable at `c₀`, its
derivative would equal `1/2`, and differentiability would provide the local
lower cone with slope error `1/200000`.

Let `k` be the tilted maximum value, `η=1/100000`, and consider the smooth test

`W(s,x) = middle(s,x) + k - s/100 + (s-t₀)/200 - η sqrt((x-c₀)²+δ²)`.

On a sufficiently short future rectangle, `W` lies below `β` initially and on
both spatial sides. At its final center, the tilted maximum bound puts `W`
strictly above `β`: choose `δ=250h`, with `h` the rectangle's duration, so the
smoothing error is `h/400`, less than the time gain `h/200`. Thus `β-W` has a
negative minimum at a time after `t₀` and an interior cost. Shifting `W` by that
minimum gives a lower test. Its cost derivative lies in
`[1/2-η,1/2+η]`, and its time derivative is `middle_t-1/200`. Since `β≤middle`,
its supersolution residual is strictly negative, a contradiction.

`local_super_test` uses a cutoff to turn this local test into a global admissible
test. Applying the supersolution property at the rectangle's final horizon
allows the minimum to lie at that horizon; no time differentiability of `β`
is introduced at this step.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology
open scoped ContDiff

namespace SpatialBlowup

open C1Blowup

/-- A local lower test can be made global without changing its first derivative.
The nonnegative solution allows multiplication by a cutoff taking values in `[0,1]`. -/
lemma local_super_test {β : ℝ → ℝ → ℝ} {T t c : ℝ} {F : ℝ × ℝ → ℝ}
    (hβ0 : ∀ q ∈ parabolicBox T, 0 ≤ β q.1 q.2)
    (hsol : IsSingularSuper (fun c ↦ 1-c) (fun _ ↦ 1) id T β)
    (hF : ContDiff ℝ 1 F) (ht : t ∈ Ioc (0 : ℝ) T) (hc : c ∈ Ico (0 : ℝ) 1)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hpU : (t,c) ∈ U)
    (heq : F (t,c) = β t c)
    (hbelow : ∀ q ∈ parabolicBox T, q ∈ U → F q ≤ β q.1 q.2)
    (hpos : 0 < partialCost F (t,c)) :
    0 ≤ partialTime F (t,c) + singularH (fun c ↦ 1-c) (fun _ ↦ 1) id c (β t c)
      (partialCost F (t,c)) := by
  obtain ⟨χ, hsupp, _, hχ, hrange, hone⟩ :=
    exists_contDiff_tsupport_subset (n := 1) (hU.mem_nhds hpU)
  let P : ℝ × ℝ → ℝ := fun q ↦ χ q * F q
  have hP : ContDiff ℝ 1 P := hχ.mul hF
  have hχmax : IsLocalMax χ (t,c) := by
    apply Filter.Eventually.of_forall
    intro q
    rw [hone]
    exact (hrange (mem_range_self q)).2
  have hPD : fderiv ℝ P (t,c) = fderiv ℝ F (t,c) := by
    dsimp [P]
    rw [fderiv_fun_mul (hχ.differentiable (by norm_num) (t,c))
      (hF.differentiable (by norm_num) (t,c))]
    simp only [hone, hχmax.fderiv_eq_zero, one_smul, smul_zero, add_zero]
  have hpt : partialTime P (t,c) = partialTime F (t,c) := by
    simp only [partialTime, Real.partialFst]
    rw [hPD]
  have hpc : partialCost P (t,c) = partialCost F (t,c) := by
    simp only [partialCost, Real.partialSnd]
    rw [hPD]
  have hmin : IsMinOn (fun q : ℝ × ℝ ↦ β q.1 q.2 - P q) (parabolicBox T) (t,c) := by
    intro q hq
    change β t c - χ (t,c) * F (t,c) ≤ β q.1 q.2 - χ q * F q
    rw [hone, one_mul, heq, sub_self]
    have hχq := hrange (mem_range_self q)
    by_cases hqU : q ∈ U
    · have h1 := mul_le_mul_of_nonneg_left (hbelow q hq hqU) hχq.1
      have h2 := mul_le_of_le_one_left (hβ0 q hq) hχq.2
      linarith
    · have hn : q ∉ tsupport χ := fun h ↦ hqU (hsupp h)
      rw [image_eq_zero_of_notMem_tsupport hn, zero_mul, sub_zero]
      exact hβ0 q hq
  have h := hsol (Function.curry P) (fun s x ↦ partialTime P (s,x))
    (fun s x ↦ partialCost P (s,x)) t c ht hc
    (fun s x ↦ hasDerivAt_partialTime (hP.differentiable (by norm_num) (s,x)))
    (fun s x ↦ hasDerivAt_partialCost (hP.differentiable (by norm_num) (s,x)))
    (contDiff_partialTime hP (m := 0) (by norm_num)).continuous
    (contDiff_partialCost hP (m := 0) (by norm_num)).continuous hmin
    (by rw [hpc]; exact hpos)
  rwa [hpt, hpc] at h

noncomputable def softAbs (δ x : ℝ) : ℝ := Real.sqrt (x^2 + δ^2)

lemma softAbs_pos {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : 0 < softAbs δ x := by
  unfold softAbs
  apply Real.sqrt_pos.mpr
  nlinarith [sq_nonneg x, sq_pos_of_pos hδ]

lemma abs_le_softAbs (δ x : ℝ) : |x| ≤ softAbs δ x := by
  unfold softAbs
  apply (Real.le_sqrt (abs_nonneg x) (sq_nonneg x |>.trans (le_add_of_nonneg_right (sq_nonneg δ)))).mpr
  nlinarith [sq_abs x, sq_nonneg δ]

lemma softAbs_zero {δ : ℝ} (hδ : 0 < δ) : softAbs δ 0 = δ := by
  simp only [softAbs, zero_pow (by decide : 2 ≠ 0), zero_add, Real.sqrt_sq hδ.le]

lemma softAbs_contDiff {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 1 (softAbs δ) := by
  apply ContDiff.sqrt (by fun_prop)
  intro x
  have := softAbs_pos hδ x
  dsimp [softAbs] at this
  exact (Real.sqrt_pos.mp this).ne'

lemma softAbs_hasDerivAt {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (softAbs δ) (x / softAbs δ x) x := by
  have hp : 0 < x^2 + δ^2 := by nlinarith [sq_nonneg x, sq_pos_of_pos hδ]
  have h := (((hasDerivAt_id' x).fun_pow 2).add_const (δ^2)).sqrt hp.ne'
  exact h.congr_deriv (by dsimp [softAbs]; field_simp)

lemma softAbs_ratio_bounds {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    -1 ≤ x / softAbs δ x ∧ x / softAbs δ x ≤ 1 := by
  have hp := softAbs_pos hδ x
  have h := abs_le.mp (abs_le_softAbs δ x)
  constructor
  · apply (le_div_iff₀ hp).mpr
    linarith
  · apply (div_le_iff₀ hp).mpr
    linarith

noncomputable def probe (δ c₀ k t₀ s x : ℝ) : ℝ :=
  C1Blowup.middle s x + k - s/100 + (s-t₀)/200 - (1/100000) * softAbs δ (x-c₀)

lemma probe_contDiff {δ : ℝ} (hδ : 0 < δ) (c₀ k t₀ : ℝ) :
    ContDiff ℝ 1 (Function.uncurry (probe δ c₀ k t₀)) := by
  have hs : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ softAbs δ (q.2-c₀)) :=
    (softAbs_contDiff hδ).comp (by fun_prop)
  change ContDiff ℝ 1 (fun q : ℝ × ℝ ↦
    (1+q.2)/2 + C1Blowup.amplitude*Real.exp (-2*q.1) + k - q.1/100 +
      (q.1-t₀)/200 - (1/100000)*softAbs δ (q.2-c₀))
  fun_prop

lemma probe_time (δ c₀ k t₀ s x : ℝ) :
    HasDerivAt (fun t ↦ probe δ c₀ k t₀ t x)
      (-2*C1Blowup.amplitude*Real.exp (-2*s) - 1/200) s := by
  have h := ((((C1Blowup.middle_time s x).add_const k).sub
    ((hasDerivAt_id' s).div_const 100)).add
    (((hasDerivAt_id' s).sub_const t₀).div_const 200)).sub_const
    ((1/100000)*softAbs δ (x-c₀))
  exact h.congr_deriv (by ring)

lemma probe_cost {δ : ℝ} (hδ : 0 < δ) (c₀ k t₀ s x : ℝ) :
    HasDerivAt (probe δ c₀ k t₀ s)
      (1/2 - (1/100000) * ((x-c₀) / softAbs δ (x-c₀))) x := by
  have hs := (softAbs_hasDerivAt hδ (x-c₀)).comp x ((hasDerivAt_id' x).sub_const c₀)
  have h := ((((C1Blowup.middle_cost s x).add_const k).sub_const (s/100)).add_const
    ((s-t₀)/200)).sub (hs.const_mul (1/100000))
  exact h.congr_deriv (by ring)

lemma probe_slope_bounds {δ : ℝ} (hδ : 0 < δ) (c₀ x : ℝ) :
    (49999/100000 : ℝ) ≤ 1/2 - (1/100000) * ((x-c₀) / softAbs δ (x-c₀)) ∧
    1/2 - (1/100000) * ((x-c₀) / softAbs δ (x-c₀)) ≤ (50001/100000 : ℝ) := by
  constructor <;> linarith [(softAbs_ratio_bounds hδ (x-c₀)).1,
    (softAbs_ratio_bounds hδ (x-c₀)).2]

lemma probe_strict_sub {s x z p : ℝ} (hs : 0 ≤ s) (hx : x ∈ Icc (0 : ℝ) 1)
    (hz : z ≤ C1Blowup.middle s x) (hp : (49999/100000 : ℝ) ≤ p) :
    (-2*C1Blowup.amplitude*Real.exp (-2*s) - 1/200) +
      singularH (fun c ↦ 1-c) (fun _ ↦ 1) id x z p < 0 := by
  have hp0 : 0 < p := by linarith
  have he : Real.exp (-2*s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have ha := C1Blowup.amplitude_bounds
  have hae : 0 ≤ C1Blowup.amplitude * Real.exp (-2*s) :=
    mul_nonneg (by linarith [ha.1]) (Real.exp_pos _).le
  have hae' : C1Blowup.amplitude * Real.exp (-2*s) ≤ 1/8 := by
    have h := mul_le_of_le_one_right (by linarith [ha.1] : 0 ≤ C1Blowup.amplitude) he
    linarith [ha.2]
  have hr0 : 0 ≤ (1-x)/2 + C1Blowup.amplitude * Real.exp (-2*s) := by linarith [hx.2]
  have hr1 : (1-x)/2 + C1Blowup.amplitude * Real.exp (-2*s) ≤ 1 := by linarith [hx.1]
  dsimp [singularH]
  simp only [one_mul]
  have hnum : (z-x) < (1-x+2*C1Blowup.amplitude*Real.exp (-2*s)+1/200)*p := by
    dsimp [C1Blowup.middle] at hz
    have hmul := mul_nonneg (by linarith : 0 ≤ 1-x+2*C1Blowup.amplitude*Real.exp (-2*s)+1/200)
      (sub_nonneg.mpr hp)
    nlinarith
  have h := (div_lt_iff₀ hp0).mpr hnum
  linarith

/-- The barriers force a right-sided tilted maximum at a positive time and an
interior cost. This construction needs only continuity of the solution. -/
lemma exists_tilted_max {β : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry β) (parabolicBox (1/200)))
    (hcontact : β 0 (1/2) = middle 0 (1/2))
    (hupper : ∀ t ∈ Icc (0 : ℝ) (1/200), ∀ c ∈ Icc (0 : ℝ) 1,
      β t c ≤ left t c ∧ β t c ≤ right t c ∧ β t c ≤ middle t c)
    (htop : ∀ t ∈ Icc (0 : ℝ) (1/200), β t 1 = 1) :
    ∃ t ∈ Ioo (0 : ℝ) (1/200), ∃ c ∈ Ioo (0 : ℝ) 1,
      ∀ s ∈ Icc t (1/200), ∀ x ∈ Icc (0 : ℝ) 1,
        β s x - middle s x + s/100 ≤ β t c - middle t c + t/100 := by
  let f : ℝ → ℝ → ℝ := fun t c ↦ β t c - middle t c + t/100
  have hf : ContinuousOn (Function.uncurry f) (parabolicBox (1/200)) :=
    (hcont.sub (by dsimp [middle]; fun_prop)).add (by fun_prop)
  have hslice : ContinuousOn (fun t ↦ f t (1/2)) (Icc (0 : ℝ) (1/200)) :=
    hf.comp (f := fun t : ℝ ↦ (t, (1/2 : ℝ))) (by fun_prop)
      (fun t ht ↦ ⟨ht, by norm_num⟩)
  have hzero : f 0 (1/2) = 0 := by dsimp [f]; rw [hcontact]; ring
  have hlim : Tendsto (fun t ↦ f t (1/2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (hslice 0 (by norm_num)).tendsto
    rw [hzero, nhdsWithin_Icc_eq_nhdsGE (by norm_num : (0 : ℝ) < 1/200)] at h
    exact h.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), -(1/40000 : ℝ) < f t (1/2) :=
    hlim.eventually (Ioi_mem_nhds (by norm_num))
  obtain ⟨τ, hnearτ, hτ⟩ :=
    (hnear.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/200))).exists
  have hτT : τ ≤ (1/200 : ℝ) := hτ.2.le
  have hsubset : Icc τ (1/200) ×ˢ Icc (0 : ℝ) 1 ⊆ parabolicBox (1/200) :=
    fun q hq ↦ ⟨⟨hτ.1.le.trans hq.1.1, hq.1.2⟩, hq.2⟩
  obtain ⟨⟨tm, cm⟩, hmem, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(τ, 1/2), ⟨⟨le_rfl, hτT⟩, by norm_num⟩⟩ (hf.mono hsubset)
  have htm : tm ∈ Icc (0 : ℝ) (1/200) := (hsubset hmem).1
  have hcm : cm ∈ Icc (0 : ℝ) 1 := hmem.2
  have hmax' : ∀ t ∈ Icc τ (1/200), ∀ c ∈ Icc (0 : ℝ) 1,
      f t c ≤ f tm cm := fun t ht c hc ↦
        hmax (show (t, c) ∈ Icc τ (1/200) ×ˢ Icc (0 : ℝ) 1 from ⟨ht, hc⟩)
  have hnonneg : -(1/40000 : ℝ) < f tm cm :=
    hnearτ.trans_le (hmax' τ ⟨le_rfl, hτT⟩ (1/2) (by norm_num))
  have hleft : cm ≠ 0 := by
    intro heq
    subst cm
    have h := (hupper tm htm 0 (by norm_num)).1
    have hm := middle_lower (c := 0) htm
    dsimp [f, left] at hnonneg h
    linarith [htm.2]
  have hright : cm ≠ 1 := by
    intro heq
    subst cm
    have hm := middle_lower (c := 1) htm
    dsimp [f] at hnonneg
    rw [htop tm htm] at hnonneg
    linarith [htm.2]
  have hlast : tm ≠ 1/200 := by
    intro heq
    subst tm
    have h := hupper (1/200) (by norm_num) cm hcm
    have hL := mul_le_mul_of_nonneg_left h.1 (by norm_num : (0 : ℝ) ≤ 36/73)
    have hR := mul_le_mul_of_nonneg_left h.2.1 (by norm_num : (0 : ℝ) ≤ 37/73)
    have hg := terminal_gap cm
    dsimp [f] at hnonneg
    linarith
  have hci : cm ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hcm.1 (Ne.symm hleft),
    lt_of_le_of_ne hcm.2 hright⟩
  have hti : tm ∈ Ioo (0 : ℝ) (1/200) :=
    ⟨hτ.1.trans_le hmem.1.1, lt_of_le_of_ne htm.2 hlast⟩
  refine ⟨tm, hti, cm, hci, ?_⟩
  intro s hs x hx
  exact hmax' s ⟨hmem.1.1.trans hs.1, hs.2⟩ x hx

/-- Differentiability gives a lower cone with arbitrarily small slope error on
a closed interval strictly inside the cost domain. -/
lemma lower_cone_of_hasDerivAt {f : ℝ → ℝ} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) (hf : HasDerivAt f (1/2) c) :
    ∃ r : ℝ, 0 < r ∧ 0 < c-r ∧ c+r < 1 ∧
      ∀ x ∈ Icc (c-r) (c+r),
        f c + (1/2)*(x-c) - (1/200000)*|x-c| ≤ f x := by
  have hev : ∀ᶠ x in 𝓝 c,
      |f x - f c - (x-c)*(1/2)| ≤ (1/200000)*|x-c| := by
    simpa only [Real.norm_eq_abs, smul_eq_mul] using
      hf.isLittleO.def (by norm_num : (0 : ℝ) < 1/200000)
  obtain ⟨d, hd, hbound⟩ := Metric.eventually_nhds_iff.mp hev
  let r := min (d/2) (min (c/2) ((1-c)/2))
  have hr : 0 < r := lt_min (half_pos hd) (lt_min (half_pos hc.1) (half_pos (by linarith [hc.2])))
  have hrd : r < d := (min_le_left _ _).trans_lt (half_lt_self hd)
  have hrc : r ≤ c/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr1 : r ≤ (1-c)/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r, hr, by linarith, by linarith, ?_⟩
  intro x hx
  have hdist : dist x c < d := by
    rw [Real.dist_eq]
    have : |x-c| ≤ r := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact this.trans_lt hrd
  have hb := (abs_le.mp (hbound hdist)).1
  linarith

/-- A right-sided tilted maximum cannot occur at a spatially differentiable
point of a viscosity supersolution. No time derivative of `β` is used. -/
lemma not_differentiable_of_tilted_max {β : ℝ → ℝ → ℝ} {t₀ c₀ : ℝ}
    (hcont : ContinuousOn (Function.uncurry β) (parabolicBox (1/200)))
    (hβ0 : ∀ q ∈ parabolicBox (1/200), 0 ≤ β q.1 q.2)
    (hsuper : ∀ S ∈ Icc (0 : ℝ) (1/200),
      IsSingularSuper (fun c ↦ 1-c) (fun _ ↦ 1) id S β)
    (hupper : ∀ s ∈ Icc (0 : ℝ) (1/200), ∀ x ∈ Icc (0 : ℝ) 1,
      β s x ≤ middle s x)
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) (1/200)) (hc₀ : c₀ ∈ Ioo (0 : ℝ) 1)
    (hmax : ∀ s ∈ Icc t₀ (1/200), ∀ x ∈ Icc (0 : ℝ) 1,
      β s x - middle s x + s/100 ≤ β t₀ c₀ - middle t₀ c₀ + t₀/100) :
    ¬ DifferentiableAt ℝ (β t₀) c₀ := by
  intro hdiff
  have hder : HasDerivAt (fun x ↦ β t₀ x - middle t₀ x + t₀/100)
      (deriv (β t₀) c₀ - 1/2) c₀ :=
    (hdiff.hasDerivAt.sub (middle_cost t₀ c₀)).add_const (t₀/100)
  have hcostmax : ∀ x ∈ Icc (0 : ℝ) 1,
      β t₀ x - middle t₀ x + t₀/100 ≤ β t₀ c₀ - middle t₀ c₀ + t₀/100 :=
    fun x hx ↦ hmax t₀ ⟨le_rfl, ht₀.2.le⟩ x hx
  have hdpos := deriv_nonneg_of_isMaxOn_Icc_right hc₀.1
    (isMaxOn_iff.mpr (fun x hx ↦ hcostmax x ⟨hx.1, hx.2.trans hc₀.2.le⟩)) hder
  have hdneg := deriv_nonpos_of_isMaxOn_Icc_left hc₀.2
    (isMaxOn_iff.mpr (fun x hx ↦ hcostmax x ⟨hc₀.1.le.trans hx.1, hx.2⟩)) hder
  have hslope : deriv (β t₀) c₀ = 1/2 := by linarith
  obtain ⟨r, hr, ha, hb, hcone⟩ :=
    lower_cone_of_hasDerivAt hc₀ (hdiff.hasDerivAt.congr_deriv hslope)
  let k : ℝ := β t₀ c₀ - middle t₀ c₀ + t₀/100
  let gap : ℝ → ℝ → ℝ := fun s x ↦
    β s x - middle s x - k + s/100 - (s-t₀)/200 + (1/100000)*|x-c₀|
  have hgap0 : ∀ x ∈ Icc (c₀-r) (c₀+r), (1/200000)*|x-c₀| ≤ gap t₀ x := by
    intro x hx
    have h := hcone x hx
    dsimp [gap, k, middle]
    linarith
  have hleft0 : 0 < gap t₀ (c₀-r) := by
    have h := hgap0 (c₀-r) (left_mem_Icc.mpr (by linarith))
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos hr] at h
    linarith
  have hright0 : 0 < gap t₀ (c₀+r) := by
    have h := hgap0 (c₀+r) (right_mem_Icc.mpr (by linarith))
    rw [add_sub_cancel_left, abs_of_pos hr] at h
    linarith
  have hgapcont (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      ContinuousAt (fun s ↦ gap s x) t₀ := by
    have hsl : ContinuousOn (fun s ↦ β s x) (Icc (0 : ℝ) (1/200)) :=
      hcont.comp (f := fun s : ℝ ↦ (s,x)) (by fun_prop) (fun s hs ↦ ⟨hs,hx⟩)
    have hs := hsl.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
    dsimp [gap, middle]
    fun_prop
  have hev : ∀ᶠ s in 𝓝 t₀, 0 < gap s (c₀-r) ∧ 0 < gap s (c₀+r) :=
    ((hgapcont (c₀-r) ⟨ha.le, by linarith⟩).eventually (Ioi_mem_nhds hleft0)).and
      ((hgapcont (c₀+r) ⟨by linarith, hb.le⟩).eventually (Ioi_mem_nhds hright0))
  obtain ⟨d, hd, hbound⟩ := Metric.eventually_nhds_iff.mp hev
  let h : ℝ := min (d/2) ((1/200-t₀)/2)
  have hh : 0 < h := lt_min (half_pos hd) (half_pos (by linarith [ht₀.2]))
  have hhd : h < d := (min_le_left _ _).trans_lt (half_lt_self hd)
  have hhT : t₀+h < 1/200 := by
    have := min_le_right (d/2) ((1/200-t₀)/2)
    linarith [ht₀.2]
  have hbdy : ∀ s ∈ Icc t₀ (t₀+h), 0 < gap s (c₀-r) ∧ 0 < gap s (c₀+r) := by
    intro s hs
    apply hbound
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1] : 0 ≤ s-t₀)]
    linarith [hs.2]
  let δ : ℝ := 250*h
  have hδ : 0 < δ := mul_pos (by norm_num) hh
  let W : ℝ → ℝ → ℝ := probe δ c₀ k t₀
  have hW : ContDiff ℝ 1 (Function.uncurry W) := probe_contDiff hδ c₀ k t₀
  have hgap_le : ∀ s x, gap s x ≤ β s x - W s x := by
    intro s x
    have hs := abs_le_softAbs δ (x-c₀)
    dsimp [gap, W, probe]
    linarith
  let R : Set (ℝ × ℝ) := Icc t₀ (t₀+h) ×ˢ Icc (c₀-r) (c₀+r)
  have hRsub : R ⊆ parabolicBox (1/200) := by
    intro q hq
    exact ⟨⟨by linarith [hq.1.1, ht₀.1], by linarith [hq.1.2]⟩,
      ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
  have hRcont : ContinuousOn (fun q : ℝ × ℝ ↦ β q.1 q.2 - W q.1 q.2) R :=
    (hcont.mono hRsub).sub hW.continuous.continuousOn
  obtain ⟨⟨sm, xm⟩, hmR, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    (s := R) ⟨(t₀,c₀), ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩ hRcont
  have hfinalneg : β (t₀+h) c₀ - W (t₀+h) c₀ < 0 := by
    have hm := hmax (t₀+h) ⟨by linarith, hhT.le⟩ c₀ ⟨hc₀.1.le, hc₀.2.le⟩
    dsimp [W, probe, k, δ]
    rw [sub_self, softAbs_zero hδ]
    dsimp [δ]
    linarith
  have hminneg : β sm xm - W sm xm < 0 := by
    have hm := hmin (show (t₀+h,c₀) ∈ R from
      ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, by linarith⟩⟩)
    exact hm.trans_lt hfinalneg
  have hsm : t₀ < sm := by
    apply lt_of_le_of_ne hmR.1.1
    intro heq
    change t₀ = sm at heq
    subst sm
    have h0 := hgap0 xm hmR.2
    have h1 := hgap_le t₀ xm
    have h2 : 0 ≤ (1/200000 : ℝ)*|xm-c₀| := by positivity
    linarith
  have hxleft : c₀-r < xm := by
    apply lt_of_le_of_ne hmR.2.1
    intro heq
    change c₀-r = xm at heq
    rw [← heq] at hminneg
    have h1 := (hbdy sm hmR.1).1
    have h2 := hgap_le sm (c₀-r)
    linarith
  have hxright : xm < c₀+r := by
    apply lt_of_le_of_ne hmR.2.2
    intro heq
    change xm = c₀+r at heq
    rw [heq] at hminneg
    have h1 := (hbdy sm hmR.1).2
    have h2 := hgap_le sm (c₀+r)
    linarith
  let m : ℝ := β sm xm - W sm xm
  let F : ℝ × ℝ → ℝ := fun q ↦ W q.1 q.2 + m
  have hF : ContDiff ℝ 1 F := hW.add contDiff_const
  have hFt : partialTime F (sm,xm) = -2*amplitude*Real.exp (-2*sm)-1/200 := by
    exact (hasDerivAt_partialTime (hF.differentiable (by norm_num) (sm,xm))).unique
      ((probe_time δ c₀ k t₀ sm xm).add_const m)
  have hFc : partialCost F (sm,xm) = 1/2 - (1/100000)*((xm-c₀)/softAbs δ (xm-c₀)) := by
    exact (hasDerivAt_partialCost (hF.differentiable (by norm_num) (sm,xm))).unique
      ((probe_cost hδ c₀ k t₀ sm xm).add_const m)
  have hsmS : sm ∈ Ioc (0 : ℝ) (t₀+h) := ⟨ht₀.1.trans hsm, hmR.1.2⟩
  have hxm : xm ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hS : t₀+h ∈ Icc (0 : ℝ) (1/200) := ⟨by linarith [ht₀.1], hhT.le⟩
  have hp := (probe_slope_bounds hδ c₀ xm).1
  have hineq := local_super_test (β := β) (F := F)
    (fun q hq ↦ hβ0 q ⟨⟨hq.1.1, hq.1.2.trans hS.2⟩, hq.2⟩)
    (hsuper (t₀+h) hS) hF hsmS hxm
    (U := Ioi t₀ ×ˢ Ioo (c₀-r) (c₀+r)) (isOpen_Ioi.prod isOpen_Ioo)
    ⟨hsm, hxleft, hxright⟩ (by dsimp [F,m]; ring)
    (by
      intro q hq hqU
      have hqR : q ∈ R := ⟨⟨hqU.1.le, hq.1.2⟩, ⟨hqU.2.1.le, hqU.2.2.le⟩⟩
      have hm := hmin hqR
      change β sm xm - W sm xm ≤ β q.1 q.2 - W q.1 q.2 at hm
      dsimp [F,m]
      linarith)
    (by rw [hFc]; linarith)
  rw [hFt, hFc] at hineq
  have hstrict := probe_strict_sub (hsmS.1.le) ⟨hxm.1, hxm.2.le⟩
    (hupper sm ⟨hsmS.1.le, hmR.1.2.trans hS.2⟩ xm ⟨hxm.1,hxm.2.le⟩) hp
  linarith

end SpatialBlowup

/-- Every intrinsic viscosity solution from the paper's smooth datum develops
a spatially nondifferentiable slice before time `1/200`, at an interior cost. -/
theorem paper_blowup_intrinsic_spatial_nondifferentiable {β : ℝ → ℝ → ℝ}
    (hβ : c1BlowupGame.IsIntrinsicSolution paperBlowupDatum β) :
    ∃ t ∈ Ioo (0 : ℝ) (1/200), ∃ c ∈ Ioo (0 : ℝ) 1,
      ¬ DifferentiableAt ℝ (β t) c := by
  have hi := hβ.2 (1/200) (by norm_num)
  have hupper := C1Blowup.upper_barriers hi.1 hi.2.2.2.1 hβ.1 hi.2.1
  have hcontact : β 0 (1/2) = C1Blowup.middle 0 (1/2) := by
    rw [hβ.1 (1/2) (by norm_num)]
    exact C1Blowup.datum_contact
  obtain ⟨t, ht, c, hc, hm⟩ := SpatialBlowup.exists_tilted_max hi.1 hcontact hupper hi.2.1
  refine ⟨t, ht, c, hc, ?_⟩
  apply SpatialBlowup.not_differentiable_of_tilted_max hi.1
    (fun q hq ↦ hq.2.1.trans (hi.2.2.1 q.1 hq.1 q.2 hq.2))
    (fun S hS ↦ (hβ.2 S hS.1).2.2.2.2)
    (fun s hs x hx ↦ (hupper s hs x hx).2.2) ht hc hm

/-- **Actual spatial nondifferentiability of the paper's continuous solution.**
This concludes `¬ DifferentiableAt ℝ (β t) c`, with `0<t<1/200` and `0<c<1`,
without any differentiability or slope assumptions on `β`. -/
theorem paper_blowup_spatial_nondifferentiable {β : ℝ → ℝ → ℝ}
    (hβ : c1BlowupGame.IsSolution paperBlowupDatum β) :
    ∃ t ∈ Ioo (0 : ℝ) (1/200), ∃ c ∈ Ioo (0 : ℝ) 1,
      ¬ DifferentiableAt ℝ (β t) c :=
  paper_blowup_intrinsic_spatial_nondifferentiable hβ.isIntrinsicSolution

/-- **Smooth initial strategy, continuous evolution, nondifferentiable spatial
slice at a positive time.** This packages the initial regularity and feasibility,
global existence and continuity, and the spatial nondifferentiability conclusion. -/
theorem paper_blowup_smooth_to_nondifferentiable :
    ContDiff ℝ ⊤ paperBlowupDatum ∧ c1BlowupGame.Feasible paperBlowupDatum ∧
      ∃ β : ℝ → ℝ → ℝ, c1BlowupGame.IsSolution paperBlowupDatum β ∧
        (∀ T : ℝ, 0 ≤ T → ContinuousOn (Function.uncurry β) (parabolicBox T)) ∧
        ∃ t ∈ Ioo (0 : ℝ) (1/200), ContinuousOn (β t) (Icc (0 : ℝ) 1) ∧
          ∃ c ∈ Ioo (0 : ℝ) 1, ¬ DifferentiableAt ℝ (β t) c := by
  obtain ⟨β, hβ⟩ := c1BlowupGame.exists_solution (by norm_num [c1BlowupGame])
    paperBlowupDatum_feasible
  obtain ⟨t, ht, c, hc, hbad⟩ := paper_blowup_spatial_nondifferentiable hβ
  refine ⟨paperBlowupDatum_contDiff, paperBlowupDatum_feasible, β, hβ,
    fun T hT ↦ hβ.continuousOn hT, t, ht, ?_, c, hc, hbad⟩
  exact (hβ.continuousOn (T := (1/200 : ℝ)) (by norm_num)).comp
    (f := fun x : ℝ ↦ (t,x)) (by fun_prop) (fun x hx ↦ ⟨⟨ht.1.le, ht.2.le⟩,hx⟩)

end MobiusPricingGames
