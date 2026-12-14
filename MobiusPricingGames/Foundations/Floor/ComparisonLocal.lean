/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.Transport.Viscosity
import MobiusPricingGames.Foundations.Viscosity.Comparison

/-!
# Comparison with a local modulus of continuity in the cost

The comparison theorems of `MobiusPricingGames.Foundations.Transport.Viscosity` assume a
*global* cost-Lipschitz bound `H c z p − H x z p ≤ L |c − x|`.  The floor-clamped
Hamiltonian of the general-`n`, general-`F` dynamics (the quantitative cost estimate)
is not Lipschitz in the cost near the choke price `c = 1`: its cost dependence is only
uniformly continuous on every strip `[0, 1 − δ]`, uniformly in the slope and in bounded
values.  This file replaces the Lipschitz bound by such a *local modulus*
(`LocalCostModulus`) and re-proves the comparison principle.

The doubling-of-variables argument is unchanged.  The one point where the Lipschitz bound
entered is the final step, where the cost-slot difference
`H(x̄, v̄, p̄) − H(c̄, v̄, p̄)` at the doubled maximiser has to be made smaller than the
strictness defect `θ`.  The limit point of the doubled maximisers has cost coordinate
`c* < 1` (the boundary `c = 1` is excluded by the boundary order and semicontinuity), so
with `δ := (1 − c*)/2` both doubled cost points eventually lie in `[0, 1 − δ]` and are
`ρ`-close; the modulus with `η := θ/2` then bounds the cost-slot difference by `θ/2 < θ`.

Main results.
* `viscosity_comparison_sc_strict_local`: usc strict subsolution vs lsc supersolution,
  `H` globally monotone in the value and with a local cost modulus valid for all values.
* `viscosity_comparison_sc_degenerate_local`: plain usc subsolution vs lsc supersolution,
  both bounded by `R`, monotonicity and `LocalCostModulus H R` only on the range `|z| ≤ R`
  (value clamp `valClamp R`, time tilt `u − e t`, `e ↓ 0`).
* `viscosity_comparison_degenerate_local`, `viscosity_uniqueness_degenerate_local`:
  continuous versions.
-/

namespace MobiusPricingGames.Foundations

open Set Filter Topology

/-- **Local cost modulus.** On every strip `[0, 1 − δ]` the cost dependence of `H` is
uniformly continuous, uniformly in the slope and in values `|z| ≤ R`. -/
def LocalCostModulus (H : ℝ → ℝ → ℝ → ℝ) (R : ℝ) : Prop :=
  ∀ δ > 0, ∀ η > 0, ∃ ρ > 0, ∀ c x : ℝ, c ∈ Icc (0:ℝ) (1 - δ) → x ∈ Icc (0:ℝ) (1 - δ) →
    |c - x| < ρ → ∀ z p : ℝ, |z| ≤ R → H c z p - H x z p ≤ η

section StrictSCLocal

/-- **Semicontinuous comparison against a strict subsolution, local cost modulus.**  The
analogue of `viscosity_comparison_semicontinuous_strict` with the global cost-Lipschitz
bound replaced by uniform continuity in the cost on every strip `[0, 1 − δ]` (uniformly in
the value and the slope).  A bounded usc `θ`-strict subsolution and an lsc supersolution
ordered at `t = 0` and at `c = 1` are ordered on the whole box. -/
theorem viscosity_comparison_sc_strict_local (H : ℝ → ℝ → ℝ → ℝ) (T θ Cu : ℝ)
    (hθ : 0 < θ)
    (hmono : ∀ c z z' p : ℝ, z' ≤ z → H c z' p ≤ H c z p)
    (hmod : ∀ δ > 0, ∀ η > 0, ∃ ρ > 0, ∀ c x : ℝ, c ∈ Icc (0:ℝ) (1 - δ) →
      x ∈ Icc (0:ℝ) (1 - δ) → |c - x| < ρ → ∀ z p : ℝ, H c z p - H x z p ≤ η)
    (u v : ℝ → ℝ → ℝ)
    (hu : UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (parabolicBox T))
    (hv : LowerSemicontinuousOn (fun q : ℝ × ℝ ↦ v q.1 q.2) (parabolicBox T))
    (hubdd : ∀ q ∈ parabolicBox T, |u q.1 q.2| ≤ Cu)
    (hsub : IsStrictViscositySubsolution H T θ u) (hsuper : IsViscositySupersolution H T v)
    (hinit : ∀ c ∈ Icc (0:ℝ) 1, u 0 c ≤ v 0 c)
    (hright : ∀ t ∈ Icc (0:ℝ) T, u t 1 ≤ v t 1) :
    ∀ t ∈ Icc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1, u t c ≤ v t c := by
  by_contra hcon
  simp only [not_forall, not_le] at hcon
  obtain ⟨t₀, ht₀, c₀, hc₀, hlt⟩ := hcon
  have hQc : IsCompact (parabolicBox T) := isCompact_parabolicBox T
  have ht₀Q : ((t₀, c₀) : ℝ × ℝ) ∈ parabolicBox T := ⟨ht₀, hc₀⟩
  -- the maximum of `u − v`, attained by upper semicontinuity
  have hvneg : UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ -v q.1 q.2) (parabolicBox T) :=
    hv.neg
  have huv : UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - v q.1 q.2)
      (parabolicBox T) := by
    have h := hu.add hvneg
    intro q hq y hy
    exact h q hq y (by linarith)
  obtain ⟨P, hPQ, hPmax⟩ := huv.exists_isMaxOn ⟨(t₀, c₀), ht₀Q⟩ hQc
  set σ : ℝ := u P.1 P.2 - v P.1 P.2 with hσdef
  have hσ : 0 < σ := lt_of_lt_of_le (by linarith) (hPmax ht₀Q)
  -- the doubled functionals and their maximisers
  set ε : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ) with hεdef
  have hεpos : ∀ n, 0 < ε n := fun n ↦ by rw [hεdef]; positivity
  have hεtend : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set Φ : ℕ → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun n w ↦
    u w.1.1 w.1.2 - v w.2.1 w.2.2
      - ((w.1.1 - w.2.1) ^ 2 + (w.1.2 - w.2.2) ^ 2) / (2 * ε n) with hΦdef
  have hΦusc : ∀ n, UpperSemicontinuousOn (Φ n) (parabolicBox T ×ˢ parabolicBox T) := by
    intro n
    have h1 : UpperSemicontinuousOn
        (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ u w.1.1 w.1.2) (parabolicBox T ×ˢ parabolicBox T) :=
      usc_comp_fst hu
    have h2 : UpperSemicontinuousOn
        (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ -v w.2.1 w.2.2) (parabolicBox T ×ˢ parabolicBox T) :=
      usc_comp_snd (f := fun q : ℝ × ℝ ↦ -v q.1 q.2) (Q := parabolicBox T) hvneg
    have h3 : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦
        -(((w.1.1 - w.2.1) ^ 2 + (w.1.2 - w.2.2) ^ 2) / (2 * ε n)))
        (parabolicBox T ×ˢ parabolicBox T) := by fun_prop
    have h4 := (h1.add h2).add h3.upperSemicontinuousOn
    have hfun : Φ n = fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (u w.1.1 w.1.2 + -v w.2.1 w.2.2)
          + -(((w.1.1 - w.2.1) ^ 2 + (w.1.2 - w.2.2) ^ 2) / (2 * ε n)) := by
      funext w; simp only [hΦdef]; ring
    rw [hfun]
    exact h4
  have hprodc : IsCompact (parabolicBox T ×ˢ parabolicBox T) := hQc.prod hQc
  have hprodne : (parabolicBox T ×ˢ parabolicBox T).Nonempty := ⟨((t₀, c₀), (t₀, c₀)), ⟨ht₀Q, ht₀Q⟩⟩
  have hmaxex : ∀ n : ℕ, ∃ w ∈ parabolicBox T ×ˢ parabolicBox T,
      IsMaxOn (Φ n) (parabolicBox T ×ˢ parabolicBox T) w :=
    fun n ↦ (hΦusc n).exists_isMaxOn hprodne hprodc
  choose W hWQ hWmax using hmaxex
  have hWmax' : ∀ n, ∀ z ∈ parabolicBox T ×ˢ parabolicBox T, Φ n z ≤ Φ n (W n) :=
    fun n z hz ↦ hWmax n hz
  -- the penalisation is bounded, so the two points collapse
  have hpen : ∀ n, ((W n).1.1 - (W n).2.1) ^ 2 + ((W n).1.2 - (W n).2.2) ^ 2
      ≤ 4 * Cu * ε n := by
    intro n
    have h := hWmax' n ((W n).2, (W n).2) ⟨(hWQ n).2, (hWQ n).2⟩
    simp only [hΦdef] at h
    have hz : (((W n).2.1 - (W n).2.1) ^ 2 + ((W n).2.2 - (W n).2.2) ^ 2) / (2 * ε n) = 0 := by
      simp
    rw [hz] at h
    have h1 := abs_le.mp (hubdd (W n).1 (hWQ n).1)
    have h2 := abs_le.mp (hubdd (W n).2 (hWQ n).2)
    have hεn : 0 < 2 * ε n := by linarith [hεpos n]
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add'] at h
    have hle : (((W n).1.1 - (W n).2.1) ^ 2 + ((W n).1.2 - (W n).2.2) ^ 2) / (2 * ε n)
        ≤ 2 * Cu := by linarith
    rw [div_le_iff₀ hεn] at hle
    linarith
  have hdtend : Tendsto
      (fun n ↦ ((W n).1.1 - (W n).2.1) ^ 2 + ((W n).1.2 - (W n).2.2) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ by positivity) hpen ?_
    have := hεtend.const_mul (4 * Cu)
    simpa using this
  -- a convergent subsequence of maximisers
  obtain ⟨A, hAQ, ρ, hρmono, hρtend⟩ := hprodc.tendsto_subseq hWQ
  have hA1 : Tendsto (fun n ↦ (W (ρ n)).1) atTop (𝓝 A.1) :=
    (continuous_fst.tendsto _).comp hρtend
  have hA2 : Tendsto (fun n ↦ (W (ρ n)).2) atTop (𝓝 A.2) :=
    (continuous_snd.tendsto _).comp hρtend
  -- the two limit points coincide
  have hd0 : Tendsto (fun n ↦ ((W (ρ n)).1.1 - (W (ρ n)).2.1) ^ 2
      + ((W (ρ n)).1.2 - (W (ρ n)).2.2) ^ 2) atTop (𝓝 0) :=
    hdtend.comp hρmono.tendsto_atTop
  have hcomp : ∀ (g : ℝ × ℝ → ℝ), Continuous g →
      Tendsto (fun n ↦ (g (W (ρ n)).1 - g (W (ρ n)).2) ^ 2) atTop (𝓝 0) →
      g A.1 = g A.2 := by
    intro g hg hsq
    have habs : Tendsto (fun n ↦ |g (W (ρ n)).1 - g (W (ρ n)).2|) atTop (𝓝 0) := by
      have h := hsq.sqrt
      simpa [Real.sqrt_sq_eq_abs] using h
    have hzero : Tendsto (fun n ↦ g (W (ρ n)).1 - g (W (ρ n)).2) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa using habs
    have hlim : Tendsto (fun n ↦ g (W (ρ n)).1 - g (W (ρ n)).2) atTop
        (𝓝 (g A.1 - g A.2)) := ((hg.tendsto _).comp hA1).sub ((hg.tendsto _).comp hA2)
    have := tendsto_nhds_unique hlim hzero
    linarith [sub_eq_zero.mp this]
  have hAeq : A.1 = A.2 := by
    have h1 : (A.1).1 = (A.2).1 := by
      refine hcomp (fun q ↦ q.1) continuous_fst ?_
      refine squeeze_zero (fun n ↦ sq_nonneg _) (fun n ↦ ?_) hd0
      nlinarith [sq_nonneg ((W (ρ n)).1.2 - (W (ρ n)).2.2)]
    have h2 : (A.1).2 = (A.2).2 := by
      refine hcomp (fun q ↦ q.2) continuous_snd ?_
      refine squeeze_zero (fun n ↦ sq_nonneg _) (fun n ↦ ?_) hd0
      nlinarith [sq_nonneg ((W (ρ n)).1.1 - (W (ρ n)).2.1)]
    exact Prod.ext h1 h2
  -- the limit realises the maximum gap
  have hgap : σ ≤ u A.1.1 A.1.2 - v A.1.1 A.1.2 := by
    by_contra hcon2
    push Not at hcon2
    set δ : ℝ := (σ - (u A.1.1 A.1.2 - v A.1.1 A.1.2)) / 2 with hδdef
    have hδ : 0 < δ := by rw [hδdef]; linarith
    have hev1 : ∀ᶠ n in atTop, u (W (ρ n)).1.1 (W (ρ n)).1.2 < u A.1.1 A.1.2 + δ := by
      have := usc_eventually_lt hu hAQ.1 (fun n ↦ (hWQ (ρ n)).1) hA1
        (y := u A.1.1 A.1.2 + δ) (by linarith)
      exact this
    have hev2 : ∀ᶠ n in atTop, v A.1.1 A.1.2 - δ < v (W (ρ n)).2.1 (W (ρ n)).2.2 := by
      have hAeq2 : A.2 = A.1 := hAeq.symm
      have h := usc_eventually_lt hvneg hAQ.1 (fun n ↦ (hWQ (ρ n)).2)
        (hAeq2 ▸ hA2) (y := -v A.1.1 A.1.2 + δ) (by linarith)
      filter_upwards [h] with n hn
      linarith
    obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
    have hM : σ ≤ Φ (ρ n) (W (ρ n)) := by
      have h := hWmax' (ρ n) (P, P) ⟨hPQ, hPQ⟩
      simp only [hΦdef] at h
      have hz : ((P.1 - P.1) ^ 2 + (P.2 - P.2) ^ 2) / (2 * ε (ρ n)) = 0 := by simp
      rw [hz] at h
      simp only [hσdef]
      linarith
    have hpn : 0 ≤ (((W (ρ n)).1.1 - (W (ρ n)).2.1) ^ 2
        + ((W (ρ n)).1.2 - (W (ρ n)).2.2) ^ 2) / (2 * ε (ρ n)) := by
      have := hεpos (ρ n); positivity
    simp only [hΦdef] at hM
    linarith
  -- hence the limit is interior in the parabolic sense
  have hAmem : A.1 ∈ parabolicBox T := hAQ.1
  have hA1pos : 0 < A.1.1 := by
    rcases eq_or_lt_of_le hAmem.1.1 with h | h
    · exfalso
      have hb : u A.1.1 A.1.2 ≤ v A.1.1 A.1.2 := by
        rw [← h]; exact hinit A.1.2 hAmem.2
      linarith
    · exact h
  have hA2lt : A.1.2 < 1 := by
    rcases eq_or_lt_of_le hAmem.2.2 with h | h
    · exfalso
      have hb : u A.1.1 A.1.2 ≤ v A.1.1 A.1.2 := by
        rw [h]; exact hright A.1.1 hAmem.1
      linarith
    · exact h
  -- the strip `[0, 1 − δ]` around the limit cost, and the modulus radius on it
  set δ : ℝ := (1 - A.1.2) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hAδ : A.1.2 < 1 - δ := by rw [hδdef]; linarith
  obtain ⟨r, hr, hmodr⟩ := hmod δ hδ (θ / 2) (by linarith)
  -- eventually the maximisers are interior, in the strip, and `r`-close in the cost
  have hsmall : ∀ᶠ n in atTop,
      (W (ρ n)).1.1 ∈ Ioc (0:ℝ) T ∧ (W (ρ n)).1.2 ∈ Ico (0:ℝ) 1 ∧
      (W (ρ n)).2.1 ∈ Ioc (0:ℝ) T ∧ (W (ρ n)).2.2 ∈ Ico (0:ℝ) 1 ∧
      (W (ρ n)).1.2 ≤ 1 - δ ∧ (W (ρ n)).2.2 ≤ 1 - δ ∧
      |(W (ρ n)).1.2 - (W (ρ n)).2.2| < r := by
    have hAeq2 : A.2 = A.1 := hAeq.symm
    have h11 : Tendsto (fun n ↦ (W (ρ n)).1.1) atTop (𝓝 A.1.1) :=
      (continuous_fst.tendsto _).comp hA1
    have h12 : Tendsto (fun n ↦ (W (ρ n)).1.2) atTop (𝓝 A.1.2) :=
      (continuous_snd.tendsto _).comp hA1
    have h21 : Tendsto (fun n ↦ (W (ρ n)).2.1) atTop (𝓝 A.1.1) := by
      have := (continuous_fst.tendsto _).comp hA2
      rwa [hAeq2] at this
    have h22 : Tendsto (fun n ↦ (W (ρ n)).2.2) atTop (𝓝 A.1.2) := by
      have := (continuous_snd.tendsto _).comp hA2
      rwa [hAeq2] at this
    have he11 : ∀ᶠ n in atTop, 0 < (W (ρ n)).1.1 := h11.eventually_const_lt hA1pos
    have he21 : ∀ᶠ n in atTop, 0 < (W (ρ n)).2.1 := h21.eventually_const_lt hA1pos
    have he12 : ∀ᶠ n in atTop, (W (ρ n)).1.2 < 1 - δ := h12.eventually_lt_const hAδ
    have he22 : ∀ᶠ n in atTop, (W (ρ n)).2.2 < 1 - δ := h22.eventually_lt_const hAδ
    have hdiff : Tendsto (fun n ↦ |(W (ρ n)).1.2 - (W (ρ n)).2.2|) atTop (𝓝 0) := by
      have hd : Tendsto (fun n ↦ (W (ρ n)).1.2 - (W (ρ n)).2.2) atTop (𝓝 0) := by
        have := h12.sub h22
        simpa using this
      simpa using hd.abs
    have hesmall : ∀ᶠ n in atTop, |(W (ρ n)).1.2 - (W (ρ n)).2.2| < r :=
      hdiff.eventually_lt_const hr
    filter_upwards [he11, he21, he12, he22, hesmall] with n k1 k2 k3 k4 k5
    exact ⟨⟨k1, (hWQ (ρ n)).1.1.2⟩, ⟨(hWQ (ρ n)).1.2.1, by linarith⟩,
      ⟨k2, (hWQ (ρ n)).2.1.2⟩, ⟨(hWQ (ρ n)).2.2.1, by linarith⟩, k3.le, k4.le, k5⟩
  obtain ⟨n, htbmem, hcbmem, hsbmem, hxbmem, hcbδ, hxbδ, hrd⟩ := hsmall.exists
  -- the two viscosity inequalities at the maximiser
  set m : ℕ := ρ n with hmdef
  set tb : ℝ := (W m).1.1
  set cb : ℝ := (W m).1.2
  set sb : ℝ := (W m).2.1
  set xb : ℝ := (W m).2.2
  have hεm : ε m ≠ 0 := ne_of_gt (hεpos m)
  have hmaxpair : ∀ a b s x : ℝ, ((a, b) : ℝ × ℝ) ∈ parabolicBox T →
      ((s, x) : ℝ × ℝ) ∈ parabolicBox T →
      u a b - v s x - ((a - s) ^ 2 + (b - x) ^ 2) / (2 * ε m)
        ≤ u tb cb - v sb xb - ((tb - sb) ^ 2 + (cb - xb) ^ 2) / (2 * ε m) := by
    intro a b s x h1 h2
    exact hWmax' m ((a, b), (s, x)) (Set.mk_mem_prod h1 h2)
  have hsubineq : (tb - sb) / ε m + H cb (u tb cb) ((cb - xb) / ε m) ≤ -θ := by
    refine hsub (fun t c ↦ v sb xb + ((t - sb) ^ 2 + (c - xb) ^ 2) / (2 * ε m))
      (fun s _ ↦ (s - sb) / ε m) (fun _ x ↦ (x - xb) / ε m) tb cb htbmem hcbmem
      (fun s x ↦ hasDerivAt_quadPos sb xb (ε m) (v sb xb) hεm s x)
      (fun s x ↦ hasDerivAt_quadPos2 sb xb (ε m) (v sb xb) hεm s x)
      (by fun_prop) (by fun_prop) ?_
    intro q hq
    have h := hmaxpair q.1 q.2 sb xb hq (hWQ m).2
    show u q.1 q.2 - (v sb xb + ((q.1 - sb) ^ 2 + (q.2 - xb) ^ 2) / (2 * ε m))
      ≤ u tb cb - (v sb xb + ((tb - sb) ^ 2 + (cb - xb) ^ 2) / (2 * ε m))
    linarith
  have hsuperineq : 0 ≤ (tb - sb) / ε m + H xb (v sb xb) ((cb - xb) / ε m) := by
    refine hsuper (fun s x ↦ u tb cb - ((tb - s) ^ 2 + (cb - x) ^ 2) / (2 * ε m))
      (fun s _ ↦ (tb - s) / ε m) (fun _ x ↦ (cb - x) / ε m) sb xb hsbmem hxbmem
      (fun s x ↦ hasDerivAt_quadNeg tb cb (ε m) (u tb cb) hεm s x)
      (fun s x ↦ hasDerivAt_quadNeg2 tb cb (ε m) (u tb cb) hεm s x)
      (by fun_prop) (by fun_prop) ?_
    intro q hq
    have h := hmaxpair tb cb q.1 q.2 (hWQ m).1 hq
    show v sb xb - (u tb cb - ((tb - sb) ^ 2 + (cb - xb) ^ 2) / (2 * ε m))
      ≤ v q.1 q.2 - (u tb cb - ((tb - q.1) ^ 2 + (cb - q.2) ^ 2) / (2 * ε m))
    linarith
  -- the structural contradiction
  have hMσ : σ ≤ u tb cb - v sb xb - ((tb - sb) ^ 2 + (cb - xb) ^ 2) / (2 * ε m) := by
    have h := hmaxpair P.1 P.2 P.1 P.2 hPQ hPQ
    have hz : ((P.1 - P.1) ^ 2 + (P.2 - P.2) ^ 2) / (2 * ε m) = 0 := by simp
    rw [hz] at h
    simp only [hσdef]
    linarith
  have hpenpos : 0 ≤ ((tb - sb) ^ 2 + (cb - xb) ^ 2) / (2 * ε m) := by
    have := hεpos m; positivity
  have hvalgap : σ ≤ u tb cb - v sb xb := by linarith
  have hHle : H cb (u tb cb) ((cb - xb) / ε m) - H xb (v sb xb) ((cb - xb) / ε m) ≤ -θ := by
    linarith
  have hmono' : H cb (v sb xb) ((cb - xb) / ε m)
      ≤ H cb (u tb cb) ((cb - xb) / ε m) :=
    hmono cb (u tb cb) (v sb xb) ((cb - xb) / ε m) (by linarith)
  have hmod' : H xb (v sb xb) ((cb - xb) / ε m) - H cb (v sb xb) ((cb - xb) / ε m)
      ≤ θ / 2 :=
    hmodr xb cb ⟨hxbmem.1, hxbδ⟩ ⟨hcbmem.1, hcbδ⟩ (by rwa [abs_sub_comm])
      (v sb xb) ((cb - xb) / ε m)
  linarith

end StrictSCLocal

section DegenerateSCLocal

/-- **Degenerate semicontinuous comparison, local cost modulus.**  Monotonicity in the value
alone (no strict damping), structure conditions only on the range `|z| ≤ R` that both
functions inhabit, and only a local cost modulus (`LocalCostModulus H R`).  The
value-clamped Hamiltonian `H c (valClamp R z) p` agrees with `H` along both functions, is
globally monotone and satisfies the all-values modulus of
`viscosity_comparison_sc_strict_local`; the tilt `u − e t` is an `e`-strict subsolution of
it; the strict comparison applies; and `e ↓ 0`. -/
theorem viscosity_comparison_sc_degenerate_local (H : ℝ → ℝ → ℝ → ℝ) (T R : ℝ)
    (hR : 0 ≤ R)
    (hmono : ∀ c z z' p : ℝ, |z| ≤ R → |z'| ≤ R → z' ≤ z → H c z' p ≤ H c z p)
    (hmod : LocalCostModulus H R)
    (u v : ℝ → ℝ → ℝ)
    (hu : UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (parabolicBox T))
    (hv : LowerSemicontinuousOn (fun q : ℝ × ℝ ↦ v q.1 q.2) (parabolicBox T))
    (hub : ∀ q ∈ parabolicBox T, |u q.1 q.2| ≤ R)
    (hvb : ∀ q ∈ parabolicBox T, |v q.1 q.2| ≤ R)
    (hsub : IsViscositySubsolution H T u) (hsuper : IsViscositySupersolution H T v)
    (hinit : ∀ c ∈ Icc (0:ℝ) 1, u 0 c ≤ v 0 c)
    (hright : ∀ t ∈ Icc (0:ℝ) T, u t 1 ≤ v t 1) :
    ∀ t ∈ Icc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1, u t c ≤ v t c := by
  -- the value-clamped Hamiltonian, globally monotone, with an all-values cost modulus
  set Ht : ℝ → ℝ → ℝ → ℝ := fun c z p ↦ H c (valClamp R z) p with hHtdef
  have hagree : ∀ c z p : ℝ, |z| ≤ R → Ht c z p = H c z p := by
    intro c z p hz
    simp only [hHtdef, valClamp_eq_self hz]
  have hmono' : ∀ c z z' p : ℝ, z' ≤ z → Ht c z' p ≤ Ht c z p := by
    intro c z z' p hzz
    simp only [hHtdef]
    exact hmono c (valClamp R z) (valClamp R z') p
      (valClamp_mem hR) (valClamp_mem hR) (valClamp_mono hzz)
  have hmod' : ∀ δ > 0, ∀ η > 0, ∃ ρ > 0, ∀ c x : ℝ, c ∈ Icc (0:ℝ) (1 - δ) →
      x ∈ Icc (0:ℝ) (1 - δ) → |c - x| < ρ → ∀ z p : ℝ, Ht c z p - Ht x z p ≤ η := by
    intro δ hδ η hη
    obtain ⟨ρ, hρ, hρmod⟩ := hmod δ hδ η hη
    exact ⟨ρ, hρ, fun c x hc hx hcx z p ↦ hρmod c x hc hx hcx (valClamp R z) p
      (valClamp_mem hR)⟩
  -- the solutions transfer to `Ht`
  have hsub' : IsViscositySubsolution Ht T u := by
    intro φ φt φc t c ht hc hφt hφc hφtc hφcc hmax
    have hq : ((t, c) : ℝ × ℝ) ∈ parabolicBox T := ⟨⟨ht.1.le, ht.2⟩, ⟨hc.1, hc.2.le⟩⟩
    rw [hagree c (u t c) (φc t c) (hub _ hq)]
    exact hsub φ φt φc t c ht hc hφt hφc hφtc hφcc hmax
  have hsuper' : IsViscositySupersolution Ht T v := by
    intro φ φt φc t c ht hc hφt hφc hφtc hφcc hmin
    have hq : ((t, c) : ℝ × ℝ) ∈ parabolicBox T := ⟨⟨ht.1.le, ht.2⟩, ⟨hc.1, hc.2.le⟩⟩
    rw [hagree c (v t c) (φc t c) (hvb _ hq)]
    exact hsuper φ φt φc t c ht hc hφt hφc hφtc hφcc hmin
  -- for every tilt the comparison holds
  intro t ht c hc
  have key : ∀ e : ℝ, 0 < e → u t c - e * t ≤ v t c := by
    intro e he
    have hutilt : UpperSemicontinuousOn
        (fun q : ℝ × ℝ ↦ u q.1 q.2 - e * q.1) (parabolicBox T) := by
      have hcont : LowerSemicontinuousOn (fun q : ℝ × ℝ ↦ e * q.1) (parabolicBox T) :=
        (Continuous.continuousOn (by fun_prop)).lowerSemicontinuousOn
      have h := hu.add hcont.neg
      intro q hq y hy
      have hy' : u q.1 q.2 + -(e * q.1) < y := by
        have : u q.1 q.2 - e * q.1 < y := hy
        linarith
      have hev := h q hq y hy'
      filter_upwards [hev] with z hz
      have hz' : u z.1 z.2 + -(e * z.1) < y := hz
      show u z.1 z.2 - e * z.1 < y
      linarith
    have hbtilt : ∀ q ∈ parabolicBox T, |u q.1 q.2 - e * q.1| ≤ R + e * T := by
      intro q hq
      have h1 := hub q hq
      have h2 : 0 ≤ e * q.1 := mul_nonneg he.le hq.1.1
      have h3 : e * q.1 ≤ e * T := mul_le_mul_of_nonneg_left hq.1.2 he.le
      rw [abs_le] at h1 ⊢
      constructor <;> [linarith [h1.1]; linarith [h1.2]]
    have hstrict := timeShift_isStrictViscositySubsolution hmono' hsub' he
    exact viscosity_comparison_sc_strict_local Ht T e (R + e * T) he
      hmono' hmod' (fun s x ↦ u s x - e * s) v hutilt hv hbtilt hstrict hsuper'
      (fun c hc ↦ by simpa using hinit c hc)
      (fun s hs ↦ by
        have h := hright s hs
        have : 0 ≤ e * s := mul_nonneg he.le hs.1
        show u s 1 - e * s ≤ v s 1
        linarith)
      t ht c hc
  -- and the tilt can be sent to zero
  by_contra hcon
  push Not at hcon
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · have h := key 1 one_pos
    have ht0 : t = 0 := h0.symm
    rw [ht0] at h hcon
    simp at h
    linarith
  · have hpos : 0 < u t c - v t c := by linarith
    have h := key ((u t c - v t c) / (2 * t)) (by positivity)
    rw [div_mul_eq_mul_div, mul_comm] at h
    have hrw : t * (u t c - v t c) / (2 * t) = (u t c - v t c) / 2 := by
      field_simp
    rw [hrw] at h
    linarith

/-- **Degenerate comparison for continuous functions, local cost modulus.**  The continuous
special case of `viscosity_comparison_sc_degenerate_local`. -/
theorem viscosity_comparison_degenerate_local (H : ℝ → ℝ → ℝ → ℝ) (T R : ℝ)
    (hR : 0 ≤ R)
    (hmono : ∀ c z z' p : ℝ, |z| ≤ R → |z'| ≤ R → z' ≤ z → H c z' p ≤ H c z p)
    (hmod : LocalCostModulus H R)
    (u v : ℝ → ℝ → ℝ)
    (hu : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (parabolicBox T))
    (hv : ContinuousOn (fun q : ℝ × ℝ ↦ v q.1 q.2) (parabolicBox T))
    (hub : ∀ q ∈ parabolicBox T, |u q.1 q.2| ≤ R)
    (hvb : ∀ q ∈ parabolicBox T, |v q.1 q.2| ≤ R)
    (hsub : IsViscositySubsolution H T u) (hsuper : IsViscositySupersolution H T v)
    (hinit : ∀ c ∈ Icc (0:ℝ) 1, u 0 c ≤ v 0 c)
    (hright : ∀ t ∈ Icc (0:ℝ) T, u t 1 ≤ v t 1) :
    ∀ t ∈ Icc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1, u t c ≤ v t c :=
  viscosity_comparison_sc_degenerate_local H T R hR hmono hmod u v
    hu.upperSemicontinuousOn hv.lowerSemicontinuousOn hub hvb hsub hsuper hinit hright

/-- **Uniqueness, local cost modulus.**  Two continuous viscosity solutions bounded by `R`,
with equal data at `t = 0` and at `c = 1`, coincide on the box. -/
theorem viscosity_uniqueness_degenerate_local (H : ℝ → ℝ → ℝ → ℝ) (T R : ℝ)
    (hR : 0 ≤ R)
    (hmono : ∀ c z z' p : ℝ, |z| ≤ R → |z'| ≤ R → z' ≤ z → H c z' p ≤ H c z p)
    (hmod : LocalCostModulus H R)
    (u v : ℝ → ℝ → ℝ)
    (hu : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (parabolicBox T))
    (hv : ContinuousOn (fun q : ℝ × ℝ ↦ v q.1 q.2) (parabolicBox T))
    (hub : ∀ q ∈ parabolicBox T, |u q.1 q.2| ≤ R)
    (hvb : ∀ q ∈ parabolicBox T, |v q.1 q.2| ≤ R)
    (hsolu : IsViscositySolution H T u) (hsolv : IsViscositySolution H T v)
    (hinit : ∀ c ∈ Icc (0:ℝ) 1, u 0 c = v 0 c)
    (hright : ∀ t ∈ Icc (0:ℝ) T, u t 1 = v t 1) :
    ∀ t ∈ Icc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1, u t c = v t c := by
  intro t ht c hc
  have h1 := viscosity_comparison_degenerate_local H T R hR hmono hmod u v hu hv hub hvb
    hsolu.1 hsolv.2 (fun c hc ↦ le_of_eq (hinit c hc))
    (fun t ht ↦ le_of_eq (hright t ht)) t ht c hc
  have h2 := viscosity_comparison_degenerate_local H T R hR hmono hmod v u hv hu hvb hub
    hsolv.1 hsolu.2 (fun c hc ↦ le_of_eq (hinit c hc).symm)
    (fun t ht ↦ le_of_eq (hright t ht).symm) t ht c hc
  linarith

end DegenerateSCLocal

end MobiusPricingGames.Foundations
