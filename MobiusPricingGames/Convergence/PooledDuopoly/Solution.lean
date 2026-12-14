/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Convergence.Singular.Solution
import MobiusPricingGames.Equilibrium.Auction.Basic

/-!
# Example 3.2: the exact solution from complete pooling in the uniform duopoly

Paper: Example 3.2.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology MeasureTheory

/-! ### The game -/

/-- Uniform costs on `[0,1]`, two bidders. -/
theorem duopolyHyp : AuctionHyp (fun _ ↦ (1 : ℝ)) 2 1 1 where
  hn := le_rfl
  hf := continuousOn_const
  hF1 := by simp
  hfm := one_pos
  hlo := fun _ _ ↦ le_rfl
  hhi := fun _ _ ↦ le_rfl

/-- **The uniform duopoly**: the auction game with uniform costs and two bidders. -/
noncomputable abbrev duopolyGame : PricingGame := auctionGame duopolyHyp

theorem duopolyGame_A (c : ℝ) : duopolyGame.A c = 1 - c := by
  show primitiveA (fun _ ↦ (1 : ℝ)) 2 c = 1 - c
  simp [primitiveA, costSurvival]

theorem duopolyGame_B (c : ℝ) : duopolyGame.B c = 1 := by
  show primitiveB (fun _ ↦ (1 : ℝ)) 2 c = 1
  norm_num [primitiveB]

theorem duopolyGame_μ (c : ℝ) : duopolyGame.μ c = c := rfl

/-! ### The time to unpool, and its inverse -/

/-- `F(x) = −x/2 − log(1 − 2x)/4`: the time at which the pooled solution has slope `x`. -/
noncomputable def poolTime (x : ℝ) : ℝ := -x / 2 - Real.log (1 - 2 * x) / 4

theorem poolTime_zero : poolTime 0 = 0 := by simp [poolTime]

/-- `F′(x) = x/(1 − 2x)` for `x < 1/2`. -/
theorem poolTime_hasDerivAt {x : ℝ} (hx : x < 1 / 2) :
    HasDerivAt poolTime (x / (1 - 2 * x)) x := by
  have hne : 1 - 2 * x ≠ 0 := by linarith
  have h1 : HasDerivAt (fun y ↦ 1 - 2 * y) (-2) x := by
    simpa using ((hasDerivAt_id' x).const_mul 2).const_sub 1
  have h2 := ((hasDerivAt_id' x).neg.div_const 2).sub ((h1.log hne).div_const 4)
  refine h2.congr_deriv ?_
  field_simp
  ring

theorem poolTime_continuousOn : ContinuousOn poolTime (Iio (1 / 2)) :=
  fun _ hx ↦ (poolTime_hasDerivAt hx).continuousAt.continuousWithinAt

theorem poolTime_strictMonoOn : StrictMonoOn poolTime (Ico 0 (1 / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico 0 (1 / 2))
  · exact poolTime_continuousOn.mono fun x hx ↦ hx.2
  · intro x hx
    rw [interior_Ico] at hx
    rw [(poolTime_hasDerivAt hx.2).deriv]
    exact div_pos hx.1 (by linarith [hx.2])

/-- `F(x) ≥ x²/2` on `[0, 1/2)`. -/
theorem sq_div_two_le_poolTime {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (1 / 2)) :
    x ^ 2 / 2 ≤ poolTime x := by
  have hg : ∀ y < (1 : ℝ) / 2,
      HasDerivAt (fun z ↦ poolTime z - z ^ 2 / 2) (y / (1 - 2 * y) - y) y := fun y hy ↦
    ((poolTime_hasDerivAt hy).sub ((hasDerivAt_pow 2 y).div_const 2)).congr_deriv
      (by norm_num)
  have hmono : MonotoneOn (fun z ↦ poolTime z - z ^ 2 / 2) (Ico 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 (1 / 2))
    · exact fun y hy ↦ (hg y hy.2).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ico] at hy
      exact (hg y hy.2).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ico] at hy
      rw [(hg y hy.2).deriv]
      have hpos : 0 < 1 - 2 * y := by linarith [hy.2]
      have hne : 1 - 2 * y ≠ 0 := hpos.ne'
      have e : y / (1 - 2 * y) - y = 2 * y ^ 2 / (1 - 2 * y) := by
        rw [div_sub' hne, div_left_inj' hne]
        ring
      rw [e]
      positivity
  have h := hmono ⟨le_rfl, by norm_num⟩ hx hx.1
  simp only [poolTime_zero] at h
  linarith

/-- `F` maps `[0, 1/2)` onto `[0, ∞)`. -/
theorem poolTime_surj {t : ℝ} (ht : 0 ≤ t) : ∃ x ∈ Ico (0 : ℝ) (1 / 2), poolTime x = t := by
  set x₁ : ℝ := (1 - Real.exp (-4 * t - 1)) / 2 with hx₁
  have he : 0 < Real.exp (-4 * t - 1) := Real.exp_pos _
  have he1 : Real.exp (-4 * t - 1) < 1 := by
    have h := Real.exp_lt_exp.mpr (show -4 * t - 1 < 0 by linarith)
    rwa [Real.exp_zero] at h
  have hx₁0 : 0 ≤ x₁ := by rw [hx₁]; linarith
  have hx₁h : x₁ < 1 / 2 := by rw [hx₁]; linarith
  have hF : t ≤ poolTime x₁ := by
    have h1 : 1 - 2 * x₁ = Real.exp (-4 * t - 1) := by rw [hx₁]; ring
    unfold poolTime
    rw [h1, Real.log_exp]
    linarith
  have hcont : ContinuousOn poolTime (Icc 0 x₁) :=
    poolTime_continuousOn.mono fun x hx ↦ lt_of_le_of_lt hx.2 hx₁h
  obtain ⟨x, hx, hxt⟩ :=
    intermediate_value_Icc hx₁0 hcont ⟨by rw [poolTime_zero]; exact ht, hF⟩
  exact ⟨x, ⟨hx.1, lt_of_le_of_lt hx.2 hx₁h⟩, hxt⟩

/-- **The slope** `f = F⁻¹ : [0,∞) → [0, 1/2)` of the pooled solution. -/
noncomputable def poolSlope (t : ℝ) : ℝ := Function.invFunOn poolTime (Ico 0 (1 / 2)) t

theorem poolSlope_mem {t : ℝ} (ht : 0 ≤ t) : poolSlope t ∈ Ico (0 : ℝ) (1 / 2) :=
  Function.invFunOn_mem (poolTime_surj ht)

theorem poolTime_poolSlope {t : ℝ} (ht : 0 ≤ t) : poolTime (poolSlope t) = t :=
  Function.invFunOn_eq (poolTime_surj ht)

theorem poolSlope_poolTime {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (1 / 2)) :
    poolSlope (poolTime x) = x := by
  have hF0 : 0 ≤ poolTime x := by
    rw [← poolTime_zero]
    exact poolTime_strictMonoOn.monotoneOn ⟨le_rfl, by norm_num⟩ hx hx.1
  exact poolTime_strictMonoOn.injOn (poolSlope_mem hF0) hx (poolTime_poolSlope hF0)

theorem poolSlope_zero : poolSlope 0 = 0 := by
  have h := poolSlope_poolTime (x := 0) ⟨le_rfl, by norm_num⟩
  rwa [poolTime_zero] at h

theorem poolSlope_pos {t : ℝ} (ht : 0 < t) : 0 < poolSlope t := by
  rcases eq_or_lt_of_le (poolSlope_mem ht.le).1 with h | h
  · exfalso
    have h' := poolTime_poolSlope ht.le
    rw [← h, poolTime_zero] at h'
    linarith
  · exact h

theorem poolSlope_monotoneOn : MonotoneOn poolSlope (Ici 0) := by
  intro s hs t ht hst
  have hs' : (0 : ℝ) ≤ s := hs
  have ht' : (0 : ℝ) ≤ t := ht
  by_contra hlt
  push Not at hlt
  have h := poolTime_strictMonoOn (poolSlope_mem ht') (poolSlope_mem hs') hlt
  rw [poolTime_poolSlope ht', poolTime_poolSlope hs'] at h
  linarith

/-- `f(t) ≤ √(2t)`. -/
theorem poolSlope_le_sqrt {t : ℝ} (ht : 0 ≤ t) : poolSlope t ≤ Real.sqrt (2 * t) := by
  have h := sq_div_two_le_poolTime (poolSlope_mem ht)
  rw [poolTime_poolSlope ht] at h
  exact Real.le_sqrt_of_sq_le (by linarith)

theorem poolSlope_continuousAt {t : ℝ} (ht : 0 < t) : ContinuousAt poolSlope t := by
  have hmono : MonotoneOn poolSlope (Ioi 0) :=
    poolSlope_monotoneOn.mono Ioi_subset_Ici_self
  apply continuousAt_of_monotoneOn_of_image_mem_nhds hmono (Ioi_mem_nhds ht)
  have hsub : Ioo (0 : ℝ) (1 / 2) ⊆ poolSlope '' Ioi 0 := by
    intro x hx
    refine ⟨poolTime x, ?_, poolSlope_poolTime ⟨hx.1.le, hx.2⟩⟩
    show 0 < poolTime x
    rw [← poolTime_zero]
    exact poolTime_strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨hx.1.le, hx.2⟩ hx.1
  exact mem_of_superset (Ioo_mem_nhds (poolSlope_pos ht) (poolSlope_mem ht.le).2) hsub

theorem poolSlope_continuousOn : ContinuousOn poolSlope (Ici 0) := by
  intro t ht
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht) with h | h
  · rw [← h, ContinuousWithinAt, poolSlope_zero]
    have hsq : Tendsto (fun s ↦ Real.sqrt (2 * s)) (𝓝[Ici 0] 0) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ ↦ Real.sqrt (2 * s)) := by fun_prop
      have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[Ici 0] (0 : ℝ) ≤ _)
      simpa using h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs using (poolSlope_mem hs).1
    · filter_upwards [self_mem_nhdsWithin] with s hs using poolSlope_le_sqrt hs
  · exact (poolSlope_continuousAt h).continuousWithinAt

/-- **`f′ = (1 − 2f)/f`** for `t > 0`. -/
theorem poolSlope_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt poolSlope ((1 - 2 * poolSlope t) / poolSlope t) t := by
  have hf := poolSlope_pos ht
  have hf2 := (poolSlope_mem ht.le).2
  have h := HasDerivAt.of_local_left_inverse (poolSlope_continuousAt ht)
    (poolTime_hasDerivAt hf2) (div_pos hf (by linarith)).ne' ?_
  · rwa [inv_div] at h
  · filter_upwards [Ioi_mem_nhds ht] with y hy
    exact poolTime_poolSlope (le_of_lt hy)

/-- **The exact decay**: `1/2 − f(t) = ½ e^{−4t − 2f(t)}`. -/
theorem half_sub_poolSlope {t : ℝ} (ht : 0 ≤ t) :
    1 / 2 - poolSlope t = 1 / 2 * Real.exp (-4 * t - 2 * poolSlope t) := by
  have hm := poolSlope_mem ht
  have hpos : 0 < 1 - 2 * poolSlope t := by linarith [hm.2]
  have hlog : Real.log (1 - 2 * poolSlope t) = -4 * t - 2 * poolSlope t := by
    have h := poolTime_poolSlope ht
    unfold poolTime at h
    linarith
  have h := Real.exp_log hpos
  rw [hlog] at h
  linarith

/-! ### The pooled solution -/

/-- **The solution from complete pooling**: `β(t,c) = 1 − f(t)(1 − c)`. -/
noncomputable def pooledSol (t c : ℝ) : ℝ := 1 - poolSlope t * (1 - c)

/-- For `t > 0` the pooled solution is classical, with slope `f(t) > 0`, and solves `(GF)`. -/
theorem pooledSol_pde {t : ℝ} (ht : 0 < t) (c : ℝ) :
    -((1 - 2 * poolSlope t) / poolSlope t * (1 - c))
      + singularH duopolyGame.A duopolyGame.B duopolyGame.μ c (pooledSol t c) (poolSlope t)
      = 0 := by
  have hf := poolSlope_pos ht
  unfold singularH pooledSol
  rw [duopolyGame_A, duopolyGame_B, duopolyGame_μ]
  field_simp
  ring

theorem pooledSol_isSingularSolution (T : ℝ) :
    IsSingularSolution duopolyGame.A duopolyGame.B duopolyGame.μ T pooledSol := by
  refine isSingularSolution_of_classical (Ut := fun t c ↦ -((1 - 2 * poolSlope t) / poolSlope t
    * (1 - c))) (Uc := fun t _ ↦ poolSlope t) (fun c _ ↦ by rw [duopolyGame_B]; exact zero_le_one)
    (fun t ht c _ ↦ ((poolSlope_hasDerivAt ht.1).mul_const (1 - c)).const_sub 1)
    (fun t _ c _ ↦ ((((hasDerivAt_id' c).const_sub 1).const_mul (poolSlope t)).const_sub
      1).congr_deriv (by ring))
    (fun t ht c hc ↦ ?_) (fun t ht _ _ ↦ poolSlope_pos ht.1)
    (fun t ht c _ ↦ pooledSol_pde ht.1 c)
  rw [duopolyGame_μ]
  have hm := poolSlope_mem ht.1.le
  show c ≤ 1 - poolSlope t * (1 - c)
  nlinarith [hm.2, hc.2]

theorem pooledSol_continuousOn (T : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ pooledSol q.1 q.2) (parabolicBox T) := by
  have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ poolSlope q.1) (parabolicBox T) :=
    poolSlope_continuousOn.comp continuousOn_fst fun q hq ↦ (hq.1.1 : (0 : ℝ) ≤ q.1)
  exact continuousOn_const.sub (h1.mul (continuousOn_const.sub continuousOn_snd))

/-- The pooled solution is the intrinsic solution from `b ≡ 1`. -/
theorem pooledSol_isIntrinsicSolution :
    duopolyGame.IsIntrinsicSolution (fun _ ↦ 1) pooledSol := by
  refine ⟨fun c _ ↦ by simp [pooledSol, poolSlope_zero], fun T _ ↦
    ⟨pooledSol_continuousOn T, fun t _ ↦ ?_, fun t ht c hc ↦ ?_,
      pooledSol_isSingularSolution T⟩⟩
  · simp [pooledSol, duopolyGame_μ]
  · rw [duopolyGame_μ]
    have hm := poolSlope_mem ht.1
    show c ≤ 1 - poolSlope t * (1 - c)
    nlinarith [hm.2, hc.2]

/-- Complete pooling at the cap is a feasible strategy. -/
theorem duopoly_feasible_one : duopolyGame.Feasible (fun _ ↦ 1) :=
  ⟨continuousOn_const, fun _ _ _ _ _ ↦ le_rfl, fun c hc ↦ by
    rw [duopolyGame_μ, duopolyGame_μ]
    exact ⟨hc.2, le_rfl⟩⟩

/-- **The pooled solution is the solution of Theorem 1 from `b ≡ 1`.** -/
theorem pooledSol_isSolution : duopolyGame.IsSolution (fun _ ↦ 1) pooledSol :=
  (PricingGame.isSolution_iff_intrinsic (auctionGame_A_one duopolyHyp)
    duopoly_feasible_one).mpr pooledSol_isIntrinsicSolution

/-! ### The error -/

theorem pooledSol_sub_rest {t : ℝ} (ht : 0 ≤ t) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    |pooledSol t c - (1 + c) / 2| = (1 - c) * (1 / 2 - poolSlope t) := by
  have hm := poolSlope_mem ht
  have e : pooledSol t c - (1 + c) / 2 = (1 - c) * (1 / 2 - poolSlope t) := by
    unfold pooledSol
    ring
  rw [e]
  exact abs_of_nonneg (mul_nonneg (by linarith [hc.2]) (by linarith [hm.2]))

/-- **The error equals `1/2 − f(t)`**: `E(t) = sup_c |β(t,c) − (1 + c)/2| = 1/2 − f(t)`. -/
theorem pooled_error_eq {t : ℝ} (ht : 0 ≤ t) :
    sSup ((fun c ↦ |pooledSol t c - (1 + c) / 2|) '' Icc 0 1) = 1 / 2 - poolSlope t := by
  have hm := poolSlope_mem ht
  apply IsGreatest.csSup_eq
  refine ⟨⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩, ?_⟩
  · show |pooledSol t 0 - (1 + 0) / 2| = 1 / 2 - poolSlope t
    rw [pooledSol_sub_rest ht ⟨le_rfl, zero_le_one⟩]
    ring
  · rintro y ⟨c, hc, rfl⟩
    show |pooledSol t c - (1 + c) / 2| ≤ 1 / 2 - poolSlope t
    rw [pooledSol_sub_rest ht hc]
    have h1 : 0 ≤ 1 / 2 - poolSlope t := by linarith [hm.2]
    nlinarith [hc.1]

/-- **The decay rate**: `½ e^{−1−4t} ≤ E(t) ≤ ½ e^{−4t}`. -/
theorem pooled_error_bounds {t : ℝ} (ht : 0 ≤ t) :
    1 / 2 * Real.exp (-1 - 4 * t) ≤ 1 / 2 - poolSlope t ∧
      1 / 2 - poolSlope t ≤ 1 / 2 * Real.exp (-4 * t) := by
  have hm := poolSlope_mem ht
  rw [half_sub_poolSlope ht]
  constructor
  · have h := Real.exp_le_exp.mpr (show -1 - 4 * t ≤ -4 * t - 2 * poolSlope t by linarith [hm.2])
    linarith
  · have h := Real.exp_le_exp.mpr (show -4 * t - 2 * poolSlope t ≤ -4 * t by linarith [hm.1])
    linarith

end MobiusPricingGames
