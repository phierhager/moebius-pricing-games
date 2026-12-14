/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.Duopoly.MaximumPrinciple
import MobiusPricingGames.Foundations.Transport.Perron
import MobiusPricingGames.Foundations.Viscosity.Existence
import MobiusPricingGames.Foundations.Viscosity.Perron
import MobiusPricingGames.Foundations.Viscosity.TestFunction

/-!
# Perron's method for Hamiltonians continuous only at tested costs
-/

namespace MobiusPricingGames.Foundations

open Set Filter Topology

section Sup

/-- **The analytic core of Perron's method, for Hamiltonians continuous at tested costs.**
If `u` is upper semicontinuous on the box, dominates every member of a family `F` of upper
semicontinuous viscosity subsolutions, and is approximated from below by members of `F` at
nearby points, then `u` is a viscosity subsolution.  As `sup_isViscositySubsolution`, but `H` is only assumed continuous at points
`(c, z, p)` with `c ∈ [0,1)`. -/
theorem sup_isViscositySubsolution_local (H : ℝ → ℝ → ℝ → ℝ) (T : ℝ)
    (hH : ∀ c ∈ Ico (0:ℝ) 1, ∀ z p : ℝ,
      ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2.1 q.2.2) (c, z, p))
    (F : Set (ℝ → ℝ → ℝ)) (u : ℝ → ℝ → ℝ)
    (hFsub : ∀ w ∈ F, IsViscositySubsolution H T w)
    (hFusc : ∀ w ∈ F, UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ w q.1 q.2) (parabolicBox T))
    (hFle : ∀ w ∈ F, ∀ q ∈ parabolicBox T, w q.1 q.2 ≤ u q.1 q.2)
    (hFsup : ∀ q ∈ parabolicBox T, ∀ ε > 0, ∃ w ∈ F, ∃ q' ∈ parabolicBox T,
      dist q' q < ε ∧ u q.1 q.2 - ε < w q'.1 q'.2)
    (huusc : UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (parabolicBox T)) :
    IsViscositySubsolution H T u := by
  intro φ φt φc tb cb htb hcb hφt hφc hφtc hφcc hmax
  have hpbQ : ((tb, cb) : ℝ × ℝ) ∈ parabolicBox T :=
    ⟨⟨htb.1.le, htb.2⟩, ⟨hcb.1, hcb.2.le⟩⟩
  have hQc : IsCompact (parabolicBox T) := isCompact_parabolicBox T
  -- the perturbed test function, with a strict maximum at the touching point
  set ψ : ℝ → ℝ → ℝ := fun t c ↦ φ t c + ((t - tb) ^ 2 + (c - cb) ^ 2) with hψdef
  set ψt : ℝ → ℝ → ℝ := fun t c ↦ φt t c + 2 * (t - tb) with hψtdef
  set ψc : ℝ → ℝ → ℝ := fun t c ↦ φc t c + 2 * (c - cb) with hψcdef
  have hψt : ∀ s x : ℝ, HasDerivAt (fun σ ↦ ψ σ x) (ψt s x) s := by
    intro s x
    have h0 : HasDerivAt (fun σ : ℝ ↦ σ - tb) 1 s := (hasDerivAt_id s).sub_const tb
    have h2 : HasDerivAt (fun σ : ℝ ↦ (σ - tb) * (σ - tb))
        (1 * (s - tb) + (s - tb) * 1) s := h0.fun_mul h0
    have hval : 1 * (s - tb) + (s - tb) * 1 = 2 * (s - tb) := by ring
    rw [hval] at h2
    have hfun : (fun σ : ℝ ↦ ψ σ x)
        = fun σ : ℝ ↦ φ σ x + ((σ - tb) * (σ - tb) + (x - cb) ^ 2) := by
      funext σ; simp only [hψdef]; ring
    rw [hfun]
    exact (hφt s x).add (h2.add_const _)
  have hψc : ∀ s x : ℝ, HasDerivAt (fun y ↦ ψ s y) (ψc s x) x := by
    intro s x
    have h0 : HasDerivAt (fun y : ℝ ↦ y - cb) 1 x := (hasDerivAt_id x).sub_const cb
    have h2 : HasDerivAt (fun y : ℝ ↦ (y - cb) * (y - cb))
        (1 * (x - cb) + (x - cb) * 1) x := h0.fun_mul h0
    have hval : 1 * (x - cb) + (x - cb) * 1 = 2 * (x - cb) := by ring
    rw [hval] at h2
    have hfun : (fun y : ℝ ↦ ψ s y)
        = fun y : ℝ ↦ φ s y + ((s - tb) ^ 2 + (y - cb) * (y - cb)) := by
      funext y; simp only [hψdef]; ring
    rw [hfun]
    exact (hφc s x).add (h2.const_add _)
  have hψtc : Continuous (fun q : ℝ × ℝ ↦ ψt q.1 q.2) := by
    simp only [hψtdef]; exact hφtc.add (by fun_prop)
  have hψcc : Continuous (fun q : ℝ × ℝ ↦ ψc q.1 q.2) := by
    simp only [hψcdef]; exact hφcc.add (by fun_prop)
  have hψcont : Continuous (fun q : ℝ × ℝ ↦ ψ q.1 q.2) :=
    testFun_continuous hψt hψc hψtc hψcc
  have hψt_at : ψt tb cb = φt tb cb := by simp [hψtdef]
  have hψc_at : ψc tb cb = φc tb cb := by simp [hψcdef]
  have hmaxψ : ∀ q ∈ parabolicBox T, u q.1 q.2 - ψ q.1 q.2 ≤ u tb cb - ψ tb cb := by
    intro q hq
    have h : u q.1 q.2 - φ q.1 q.2 ≤ u tb cb - φ tb cb := hmax hq
    have hsq : 0 ≤ (q.1 - tb) ^ 2 + (q.2 - cb) ^ 2 := by positivity
    simp only [hψdef]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    linarith
  have hstrict : ∀ q ∈ parabolicBox T, q ≠ ((tb, cb) : ℝ × ℝ) →
      u q.1 q.2 - ψ q.1 q.2 < u tb cb - ψ tb cb := by
    intro q hq hne
    have h : u q.1 q.2 - φ q.1 q.2 ≤ u tb cb - φ tb cb := hmax hq
    have hsq : 0 < (q.1 - tb) ^ 2 + (q.2 - cb) ^ 2 := by
      rcases eq_or_lt_of_le (sq_nonneg (q.1 - tb)) with h1 | h1
      · rcases eq_or_lt_of_le (sq_nonneg (q.2 - cb)) with h2 | h2
        · exact absurd (Prod.ext (by nlinarith [h1] : q.1 = tb)
            (by nlinarith [h2] : q.2 = cb)) hne
        · nlinarith
      · nlinarith [sq_nonneg (q.2 - cb)]
    simp only [hψdef]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    linarith
  -- an approximating sequence at the touching point
  have hchoice : ∀ n : ℕ, ∃ w ∈ F, ∃ q' ∈ parabolicBox T,
      dist q' ((tb, cb) : ℝ × ℝ) < 1 / (n + 1 : ℝ) ∧
        u tb cb - 1 / (n + 1 : ℝ) < w q'.1 q'.2 := by
    intro n
    exact hFsup (tb, cb) hpbQ (1 / (n + 1 : ℝ)) (by positivity)
  choose w hwF q' hq'Q hq'dist hwgt using hchoice
  -- maximisers of `w n − ψ`
  have hexmax : ∀ n : ℕ, ∃ q ∈ parabolicBox T,
      IsMaxOn (fun z : ℝ × ℝ ↦ w n z.1 z.2 - ψ z.1 z.2) (parabolicBox T) q := by
    intro n
    have husc' : UpperSemicontinuousOn (fun z : ℝ × ℝ ↦ w n z.1 z.2 - ψ z.1 z.2)
        (parabolicBox T) := by
      have hneg : UpperSemicontinuousOn (fun z : ℝ × ℝ ↦ -ψ z.1 z.2) (parabolicBox T) :=
        (hψcont.neg).continuousOn.upperSemicontinuousOn
      have h := (hFusc (w n) (hwF n)).add hneg
      intro z hz y hy
      exact h z hz y (by linarith)
    exact husc'.exists_isMaxOn ⟨(tb, cb), hpbQ⟩ hQc
  choose p hpQ hpmax using hexmax
  have hεtend : Tendsto (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hq'tend : Tendsto q' atTop (𝓝 ((tb, cb) : ℝ × ℝ)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hεtend δ hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 := hq'dist n
    have h2 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : (0:ℝ) < 1 / (n + 1 : ℝ))] at h2
    linarith
  have hψq'tend : Tendsto (fun n ↦ ψ (q' n).1 (q' n).2) atTop (𝓝 (ψ tb cb)) :=
    (hψcont.tendsto _).comp hq'tend
  -- the maximisers converge to the touching point
  have hconv : ∀ ρ > 0, ∀ᶠ n in atTop, dist (p n) ((tb, cb) : ℝ × ℝ) < ρ := by
    intro ρ hρ
    rcases (parabolicBox T ∩ (Metric.ball ((tb, cb) : ℝ × ℝ) ρ)ᶜ).eq_empty_or_nonempty with
      hK | hK
    · filter_upwards with n
      by_contra hcon
      have hmem : p n ∈ parabolicBox T ∩ (Metric.ball ((tb, cb) : ℝ × ℝ) ρ)ᶜ :=
        ⟨hpQ n, by simpa using not_lt.mp hcon⟩
      rw [hK] at hmem
      exact hmem
    · have hKc : IsCompact (parabolicBox T ∩ (Metric.ball ((tb, cb) : ℝ × ℝ) ρ)ᶜ) :=
        hQc.inter_right Metric.isOpen_ball.isClosed_compl
      have huψ : UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - ψ q.1 q.2)
          (parabolicBox T) := by
        have hneg : UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ -ψ q.1 q.2) (parabolicBox T) :=
          (hψcont.neg).continuousOn.upperSemicontinuousOn
        have h := huusc.add hneg
        intro q hq y hy
        exact h q hq y (by linarith)
      obtain ⟨q₀, hq₀K, hq₀max⟩ :=
        (huψ.mono inter_subset_left).exists_isMaxOn hK hKc
      have hne : q₀ ≠ ((tb, cb) : ℝ × ℝ) := by
        intro h
        exact hq₀K.2 (by rw [h]; exact Metric.mem_ball_self hρ)
      have hgap := hstrict q₀ hq₀K.1 hne
      set η : ℝ := (u tb cb - ψ tb cb - (u q₀.1 q₀.2 - ψ q₀.1 q₀.2)) / 2 with hηdef
      have hη : 0 < η := by rw [hηdef]; linarith
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hεtend η hη
      obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hψq'tend η hη
      filter_upwards [eventually_ge_atTop (max N N2)] with n hnN
      by_contra hcon
      have hmem : p n ∈ parabolicBox T ∩ (Metric.ball ((tb, cb) : ℝ × ℝ) ρ)ᶜ :=
        ⟨hpQ n, by simpa using not_lt.mp hcon⟩
      have h1 : w n (q' n).1 (q' n).2 - ψ (q' n).1 (q' n).2
          ≤ w n (p n).1 (p n).2 - ψ (p n).1 (p n).2 := hpmax n (hq'Q n)
      have h2 : w n (p n).1 (p n).2 ≤ u (p n).1 (p n).2 := hFle (w n) (hwF n) (p n) (hpQ n)
      have h3 : u (p n).1 (p n).2 - ψ (p n).1 (p n).2 ≤ u q₀.1 q₀.2 - ψ q₀.1 q₀.2 :=
        hq₀max hmem
      have h4 : 1 / (n + 1 : ℝ) < η := by
        have h := hN n (le_trans (le_max_left _ _) hnN)
        rw [Real.dist_eq, sub_zero,
          abs_of_pos (by positivity : (0:ℝ) < 1 / (n + 1 : ℝ))] at h
        exact h
      have h5 : |ψ (q' n).1 (q' n).2 - ψ tb cb| < η := by
        have h := hN2 n (le_trans (le_max_right _ _) hnN)
        rwa [Real.dist_eq] at h
      have h6 := hwgt n
      have h7 := abs_lt.mp h5
      rw [hηdef] at hη
      linarith

  have hptend : Tendsto p atTop (𝓝 ((tb, cb) : ℝ × ℝ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hconv ε hε)
    exact ⟨N, hN⟩
  -- eventual interiority
  have hρ0 : 0 < min tb (1 - cb) := lt_min htb.1 (by linarith [hcb.2])
  have hint : ∀ᶠ n in atTop, (p n).1 ∈ Ioc (0:ℝ) T ∧ (p n).2 ∈ Ico (0:ℝ) 1 := by
    filter_upwards [hconv _ hρ0] with n hn
    have hd1 : dist (p n).1 tb < min tb (1 - cb) :=
      lt_of_le_of_lt (by rw [Prod.dist_eq] at hn ⊢; exact le_max_left _ _) hn
    have hd2 : dist (p n).2 cb < min tb (1 - cb) :=
      lt_of_le_of_lt (by rw [Prod.dist_eq] at hn ⊢; exact le_max_right _ _) hn
    rw [Real.dist_eq] at hd1 hd2
    have ha1 := abs_lt.mp hd1
    have ha2 := abs_lt.mp hd2
    have hm1 : min tb (1 - cb) ≤ tb := min_le_left _ _
    have hm3 : min tb (1 - cb) ≤ 1 - cb := min_le_right _ _
    exact ⟨⟨by linarith [ha1.1], (hpQ n).1.2⟩, ⟨(hpQ n).2.1, by linarith [ha2.2]⟩⟩
  have hineq : ∀ᶠ n in atTop,
      ψt (p n).1 (p n).2 + H (p n).2 (w n (p n).1 (p n).2) (ψc (p n).1 (p n).2) ≤ 0 := by
    filter_upwards [hint] with n hn
    have heta : ((p n).1, (p n).2) = p n := Prod.mk.eta
    exact hFsub (w n) (hwF n) ψ ψt ψc (p n).1 (p n).2 hn.1 hn.2 hψt hψc hψtc hψcc
      (by rw [heta]; exact hpmax n)
  -- the values converge as well
  have hψtend : Tendsto (fun n ↦ ψ (p n).1 (p n).2) atTop (𝓝 (ψ tb cb)) :=
    (hψcont.tendsto _).comp hptend
  have hwtend : Tendsto (fun n ↦ w n (p n).1 (p n).2) atTop (𝓝 (u tb cb)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hψtend (δ / 3) (by linarith)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hεtend (δ / 3) (by linarith)
    obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hψq'tend (δ / 3) (by linarith)
    refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
    have hn1 := hN₁ n (le_trans (le_max_left _ _) hn)
    have hn2 := hN₂ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    have hn3 := hN₃ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
    have h1 : w n (q' n).1 (q' n).2 - ψ (q' n).1 (q' n).2
        ≤ w n (p n).1 (p n).2 - ψ (p n).1 (p n).2 := hpmax n (hq'Q n)
    have h2 : w n (p n).1 (p n).2 ≤ u (p n).1 (p n).2 := hFle (w n) (hwF n) (p n) (hpQ n)
    have h3 : u (p n).1 (p n).2 - ψ (p n).1 (p n).2 ≤ u tb cb - ψ tb cb :=
      hmaxψ (p n) (hpQ n)
    have h6 := hwgt n
    have h7 : 1 / (n + 1 : ℝ) < δ / 3 := by
      rw [Real.dist_eq, sub_zero,
        abs_of_pos (by positivity : (0:ℝ) < 1 / (n + 1 : ℝ))] at hn2
      exact hn2
    rw [Real.dist_eq] at hn1 hn3 ⊢
    have h8 := abs_lt.mp hn1
    have h9 := abs_lt.mp hn3
    rw [abs_lt]
    constructor <;> linarith

  have hHtend : Tendsto (fun n ↦ ψt (p n).1 (p n).2
      + H (p n).2 (w n (p n).1 (p n).2) (ψc (p n).1 (p n).2)) atTop
      (𝓝 (ψt tb cb + H cb (u tb cb) (ψc tb cb))) := by
    have h1 : Tendsto (fun n ↦ ψt (p n).1 (p n).2) atTop (𝓝 (ψt tb cb)) :=
      (hψtc.tendsto _).comp hptend
    have h2 : Tendsto (fun n ↦ ψc (p n).1 (p n).2) atTop (𝓝 (ψc tb cb)) :=
      (hψcc.tendsto _).comp hptend
    have h3 : Tendsto (fun n ↦ (p n).2) atTop (𝓝 cb) :=
      (continuous_snd.tendsto _).comp hptend
    have h4 : Tendsto (fun n ↦ ((p n).2, w n (p n).1 (p n).2, ψc (p n).1 (p n).2)) atTop
        (𝓝 ((cb, u tb cb, ψc tb cb) : ℝ × ℝ × ℝ)) := by
      rw [nhds_prod_eq, nhds_prod_eq]
      exact h3.prodMk (hwtend.prodMk h2)
    have h5 : Tendsto (fun n ↦ H (p n).2 (w n (p n).1 (p n).2) (ψc (p n).1 (p n).2)) atTop
        (𝓝 (H cb (u tb cb) (ψc tb cb))) :=
      -- continuity of `H` is used only here, at the tested point `(cb, u, ψc)`, `cb ∈ [0,1)`
      (hH cb hcb (u tb cb) (ψc tb cb)).tendsto.comp h4
    exact h1.add h5
  have hle : ψt tb cb + H cb (u tb cb) (ψc tb cb) ≤ 0 := le_of_tendsto hHtend hineq
  rw [hψt_at, hψc_at] at hle
  exact hle

/-- **The usc envelope of a supremum of subsolutions is a subsolution**, for Hamiltonians
continuous at tested costs.  As `uscEnvelope_isViscositySubsolution`, with
`sup_isViscositySubsolution_local` in place of `sup_isViscositySubsolution`. -/
theorem uscEnvelope_isViscositySubsolution_local (H : ℝ → ℝ → ℝ → ℝ) (T : ℝ)
    (hH : ∀ c ∈ Ico (0:ℝ) 1, ∀ z p : ℝ,
      ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2.1 q.2.2) (c, z, p))
    (F : Set (ℝ → ℝ → ℝ)) (u ubar : ℝ → ℝ → ℝ)
    (hFsub : ∀ w ∈ F, IsViscositySubsolution H T w)
    (hFusc : ∀ w ∈ F, UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ w q.1 q.2) (parabolicBox T))
    (hFle : ∀ w ∈ F, ∀ q ∈ parabolicBox T, w q.1 q.2 ≤ u q.1 q.2)
    (hFsup : ∀ q ∈ parabolicBox T, ∀ ε > 0, ∃ w ∈ F, u q.1 q.2 - ε < w q.1 q.2)
    (henv : IsUscEnvelope T u ubar) :
    IsViscositySubsolution H T ubar := by
  obtain ⟨husc, hle, happrox⟩ := henv
  refine sup_isViscositySubsolution_local H T hH F ubar hFsub hFusc
    (fun w hw q hq ↦ le_trans (hFle w hw q hq) (hle q hq)) ?_ husc
  intro q hq ε hε
  obtain ⟨q', hq'Q, hq'dist, hq'gt⟩ := happrox q hq (ε / 2) (by linarith)
  obtain ⟨w, hwF, hwgt⟩ := hFsup q' hq'Q (ε / 2) (by linarith)
  exact ⟨w, hwF, q', hq'Q, by linarith, by linarith⟩

end Sup

/-! ### The bump step -/

section Bump

/-- **Perron's bump step, for Hamiltonians continuous at tested costs.**  A maximal upper
semicontinuous subsolution `u` below a supersolution `Ψ` (continuous on the box), with markup
`anchor ≤ u`, is itself a supersolution.  As `perron_bump_general`, but `H` is only assumed
continuous at points `(c, z, p)` with `c ∈ [0,1)`; the antitonicity in the slope at the
outflow end `c = 0` wherever `z ≥ anchor 0` (`hanti`) is kept. -/
theorem perron_bump_local {H : ℝ → ℝ → ℝ → ℝ} {T : ℝ} (anchor : ℝ → ℝ)
    (hH : ∀ c ∈ Ico (0:ℝ) 1, ∀ z p : ℝ,
      ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2.1 q.2.2) (c, z, p))
    (hanti : ∀ z : ℝ, anchor 0 ≤ z → ∀ p q : ℝ, p ≤ q → H 0 z q ≤ H 0 z p)
    (u Ψ : ℝ → ℝ → ℝ)
    (husc : UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (parabolicBox T))
    (hsub : IsViscositySubsolution H T u)
    (hΨcont : ContinuousOn (fun q : ℝ × ℝ ↦ Ψ q.1 q.2) (parabolicBox T))
    (hΨsuper : IsViscositySupersolution H T Ψ)
    (hle : ∀ q ∈ parabolicBox T, u q.1 q.2 ≤ Ψ q.1 q.2)
    (hmarkup : ∀ q ∈ parabolicBox T, anchor q.2 ≤ u q.1 q.2)
    (hmaximal : ∀ W : ℝ → ℝ → ℝ,
      UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ W q.1 q.2) (parabolicBox T) →
      IsViscositySubsolution H T W →
      (∀ q ∈ parabolicBox T, u q.1 q.2 ≤ W q.1 q.2) →
      (∀ q ∈ parabolicBox T, W q.1 q.2 ≤ Ψ q.1 q.2) →
      ∀ q ∈ parabolicBox T, W q.1 q.2 ≤ u q.1 q.2) :
    IsViscositySupersolution H T u := by
  intro φ φt φc tz cz htz hcz hφt hφc hφtc hφcc hmin
  by_contra hcon
  push Not at hcon
  have hzQ : ((tz, cz) : ℝ × ℝ) ∈ parabolicBox T :=
    ⟨⟨htz.1.le, htz.2⟩, ⟨hcz.1, hcz.2.le⟩⟩
  rcases eq_or_lt_of_le (hle _ hzQ) with hEq | hLt
  · -- the value touches the supersolution barrier: inherit its inequality
    have hminΨ : IsMinOn (fun q : ℝ × ℝ ↦ Ψ q.1 q.2 - φ q.1 q.2)
        (parabolicBox T) (tz, cz) := by
      intro q hq
      have h1 : u tz cz - φ tz cz ≤ u q.1 q.2 - φ q.1 q.2 := hmin hq
      have h2 : u q.1 q.2 ≤ Ψ q.1 q.2 := hle q hq
      show Ψ tz cz - φ tz cz ≤ Ψ q.1 q.2 - φ q.1 q.2
      rw [← hEq]
      linarith
    have h := hΨsuper φ φt φc tz cz htz hcz hφt hφc hφtc hφcc hminΨ
    rw [← hEq] at h
    linarith
  · -- the genuine bump
    set g0 : ℝ → ℝ → ℝ := fun t c ↦
      φ t c + (u tz cz - φ tz cz) - ((t - tz) ^ 2 + (c - cz) ^ 2) with hg0def
    set g0t : ℝ → ℝ → ℝ := fun t c ↦ φt t c - 2 * (t - tz) with hg0tdef
    set g0c : ℝ → ℝ → ℝ := fun t c ↦ φc t c - 2 * (c - cz) with hg0cdef
    have hg0t : ∀ s x : ℝ, HasDerivAt (fun σ ↦ g0 σ x) (g0t s x) s := by
      intro s x
      have h0 : HasDerivAt (fun σ : ℝ ↦ σ - tz) 1 s := (hasDerivAt_id s).sub_const tz
      have h2 : HasDerivAt (fun σ : ℝ ↦ (σ - tz) * (σ - tz))
          (1 * (s - tz) + (s - tz) * 1) s := h0.fun_mul h0
      have hval : 1 * (s - tz) + (s - tz) * 1 = 2 * (s - tz) := by ring
      rw [hval] at h2
      have hfun : (fun σ : ℝ ↦ g0 σ x)
          = fun σ : ℝ ↦ (φ σ x + (u tz cz - φ tz cz))
              - ((σ - tz) * (σ - tz) + (x - cz) ^ 2) := by
        funext σ; simp only [hg0def]; ring
      rw [hfun]
      exact ((hφt s x).add_const _).sub (h2.add_const _)
    have hg0c : ∀ s x : ℝ, HasDerivAt (fun y ↦ g0 s y) (g0c s x) x := by
      intro s x
      have h0 : HasDerivAt (fun y : ℝ ↦ y - cz) 1 x := (hasDerivAt_id x).sub_const cz
      have h2 : HasDerivAt (fun y : ℝ ↦ (y - cz) * (y - cz))
          (1 * (x - cz) + (x - cz) * 1) x := h0.fun_mul h0
      have hval : 1 * (x - cz) + (x - cz) * 1 = 2 * (x - cz) := by ring
      rw [hval] at h2
      have hfun : (fun y : ℝ ↦ g0 s y)
          = fun y : ℝ ↦ (φ s y + (u tz cz - φ tz cz))
              - ((s - tz) ^ 2 + (y - cz) * (y - cz)) := by
        funext y; simp only [hg0def]; ring
      rw [hfun]
      exact ((hφc s x).add_const _).sub (h2.const_add _)
    have hg0tc : Continuous (fun q : ℝ × ℝ ↦ g0t q.1 q.2) := by
      simp only [hg0tdef]; exact hφtc.sub (by fun_prop)
    have hg0cc : Continuous (fun q : ℝ × ℝ ↦ g0c q.1 q.2) := by
      simp only [hg0cdef]; exact hφcc.sub (by fun_prop)
    have hg0cont : Continuous (fun q : ℝ × ℝ ↦ g0 q.1 q.2) := by
      have hφcont : Continuous (fun q : ℝ × ℝ ↦ φ q.1 q.2) :=
        testFun_continuous hφt hφc hφtc hφcc
      simp only [hg0def]
      exact (hφcont.add continuous_const).sub (by fun_prop)
    have hg0at : g0 tz cz = u tz cz := by simp only [hg0def]; ring
    -- `g0` sits below `u` with a quadratic gap
    have hg0le : ∀ q ∈ parabolicBox T,
        g0 q.1 q.2 + ((q.1 - tz) ^ 2 + (q.2 - cz) ^ 2) ≤ u q.1 q.2 := by
      intro q hq
      have h : u tz cz - φ tz cz ≤ u q.1 q.2 - φ q.1 q.2 := hmin hq
      show φ q.1 q.2 + (u tz cz - φ tz cz) - ((q.1 - tz) ^ 2 + (q.2 - cz) ^ 2)
        + ((q.1 - tz) ^ 2 + (q.2 - cz) ^ 2) ≤ u q.1 q.2
      linarith
    -- the defect is continuous and strictly negative at the touching point
    set Θ : (ℝ × ℝ) × ℝ → ℝ := fun p ↦
      g0t p.1.1 p.1.2
        + H p.1.2 (g0 p.1.1 p.1.2 + p.2) (g0c p.1.1 p.1.2) with hΘdef
    -- continuity of `H` is used only here, at the touching point `(cz, u, φc)`, `cz ∈ [0,1)`:
    -- the defect is continuous *at* `((tz, cz), 0)`, which is all the bump needs
    have hΘcont : ContinuousAt Θ (((tz, cz) : ℝ × ℝ), (0:ℝ)) := by
      have hmap : Continuous (fun p : (ℝ × ℝ) × ℝ ↦
          ((p.1.2, g0 p.1.1 p.1.2 + p.2, g0c p.1.1 p.1.2) : ℝ × ℝ × ℝ)) :=
        (continuous_snd.comp continuous_fst).prodMk
          (((hg0cont.comp continuous_fst).add continuous_snd).prodMk
            (hg0cc.comp continuous_fst))
      have hHat : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ H p.1 p.2.1 p.2.2)
          ((cz, g0 tz cz + 0, g0c tz cz) : ℝ × ℝ × ℝ) := hH cz hcz _ _
      have hcomp : ContinuousAt (fun p : (ℝ × ℝ) × ℝ ↦
          H p.1.2 (g0 p.1.1 p.1.2 + p.2) (g0c p.1.1 p.1.2)) (((tz, cz) : ℝ × ℝ), (0:ℝ)) :=
        hHat.comp_of_eq hmap.continuousAt rfl
      simp only [hΘdef]
      exact (hg0tc.comp continuous_fst).continuousAt.add hcomp
    have hΘ0 : Θ (((tz, cz) : ℝ × ℝ), (0:ℝ)) < 0 := by
      have h1 : g0t tz cz = φt tz cz := by simp only [hg0tdef]; ring
      have h2 : g0c tz cz = φc tz cz := by simp only [hg0cdef]; ring
      have h3 : g0 tz cz + (0:ℝ) = u tz cz := by rw [add_zero]; exact hg0at
      show g0t tz cz + H cz (g0 tz cz + 0) (g0c tz cz) < 0
      rw [h1, h2, h3]
      exact hcon
    obtain ⟨r₁, hr₁, hball⟩ := Metric.continuousAt_iff.mp hΘcont
      (-Θ (((tz, cz) : ℝ × ℝ), (0:ℝ))) (by linarith)
    have hΘneg : ∀ p : (ℝ × ℝ) × ℝ,
        dist p (((tz, cz) : ℝ × ℝ), (0:ℝ)) < r₁ → Θ p < 0 := by
      intro p hp
      have h := hball hp
      rw [Real.dist_eq, abs_lt] at h
      linarith [h.2]
    -- lower semicontinuity of `Ψ − u` gives room below the barrier
    set γ : ℝ := (Ψ tz cz - u tz cz) / 2 with hγdef
    have hγ : 0 < γ := by rw [hγdef]; linarith
    have hroom : ∃ r₂ > 0, ∀ q ∈ parabolicBox T,
        dist q ((tz, cz) : ℝ × ℝ) < r₂ → u q.1 q.2 < Ψ q.1 q.2 - γ := by
      have huscΨ : UpperSemicontinuousOn
          (fun q : ℝ × ℝ ↦ u q.1 q.2 - Ψ q.1 q.2 + γ) (parabolicBox T) := by
        have hneg : UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ -Ψ q.1 q.2 + γ)
            (parabolicBox T) :=
          (hΨcont.neg.add continuousOn_const).upperSemicontinuousOn
        have h1 := husc.add hneg
        intro q hq y hy
        have hyq : u q.1 q.2 - Ψ q.1 q.2 + γ < y := hy
        have hy' : u q.1 q.2 + (-Ψ q.1 q.2 + γ) < y := by linarith
        have h := h1 q hq y hy'
        filter_upwards [h] with z hz
        have hz' : u z.1 z.2 + (-Ψ z.1 z.2 + γ) < y := hz
        show u z.1 z.2 - Ψ z.1 z.2 + γ < y
        linarith
      have hval : u tz cz - Ψ tz cz + γ < 0 := by rw [hγdef]; linarith
      have h := huscΨ (tz, cz) hzQ 0 hval
      rw [Filter.eventually_iff] at h
      obtain ⟨r₂, hr₂, hb⟩ := Metric.mem_nhdsWithin_iff.mp h
      refine ⟨r₂, hr₂, fun q hq hd ↦ ?_⟩
      have hmem : q ∈ Metric.ball ((tz, cz) : ℝ × ℝ) r₂ ∩ parabolicBox T :=
        ⟨Metric.mem_ball.mpr hd, hq⟩
      have h2 : u q.1 q.2 - Ψ q.1 q.2 + γ < 0 := hb hmem
      linarith
    obtain ⟨r₂, hr₂, hroom'⟩ := hroom
    -- choose the bump height
    set r : ℝ := min r₁ r₂ with hrdef
    have hr : 0 < r := lt_min hr₁ hr₂
    have hrr₁ : r ≤ r₁ := min_le_left _ _
    have hrr₂ : r ≤ r₂ := min_le_right _ _
    set δ : ℝ := min (min (r / 2) (r ^ 2 / 4)) (γ / 2) with hδdef
    have hδ : 0 < δ := lt_min (lt_min (by linarith) (by positivity)) (by linarith)
    have hδr : δ ≤ r / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hδr2 : δ ≤ r ^ 2 / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hδγ : δ ≤ γ / 2 := min_le_right _ _
    set W : ℝ → ℝ → ℝ := fun t c ↦ max (u t c) (g0 t c + δ) with hWdef
    -- the bump is active only near the touching point
    have hactive : ∀ q ∈ parabolicBox T, u q.1 q.2 < g0 q.1 q.2 + δ →
        dist q ((tz, cz) : ℝ × ℝ) < r := by
      intro q hq hlt'
      have h := hg0le q hq
      have hsq : (q.1 - tz) ^ 2 + (q.2 - cz) ^ 2 < δ := by linarith
      have h1 : |q.1 - tz| < r := by
        nlinarith [abs_nonneg (q.1 - tz), sq_abs (q.1 - tz), sq_nonneg (q.2 - cz), hr]
      have h2 : |q.2 - cz| < r := by
        nlinarith [abs_nonneg (q.2 - cz), sq_abs (q.2 - cz), sq_nonneg (q.1 - tz), hr]
      rw [Prod.dist_eq]
      exact max_lt (by rwa [Real.dist_eq]) (by rwa [Real.dist_eq])
    -- `W` stays below the barrier
    have hWΨ : ∀ q ∈ parabolicBox T, W q.1 q.2 ≤ Ψ q.1 q.2 := by
      intro q hq
      rcases le_or_gt (g0 q.1 q.2 + δ) (u q.1 q.2) with hcase | hcase
      · simp only [hWdef]
        rw [max_eq_left hcase]
        exact hle q hq
      · have hd := hactive q hq hcase
        have hd2 : dist q ((tz, cz) : ℝ × ℝ) < r₂ :=
          lt_of_lt_of_le hd (min_le_right _ _)
        have hroom2 := hroom' q hq hd2
        simp only [hWdef]
        rcases max_cases (u q.1 q.2) (g0 q.1 q.2 + δ) with ⟨he, _⟩ | ⟨he, _⟩
        · rw [he]; exact hle q hq
        · rw [he]
          have h : g0 q.1 q.2 + ((q.1 - tz) ^ 2 + (q.2 - cz) ^ 2) ≤ u q.1 q.2 :=
            hg0le q hq
          have hsq : 0 ≤ (q.1 - tz) ^ 2 + (q.2 - cz) ^ 2 := by positivity
          linarith
    -- `W` is a subsolution
    have hWsub : IsViscositySubsolution (H) T W := by
      intro ϕ ϕt ϕc t c ht' hc' hϕt hϕc hϕtc hϕcc hmaxW
      have hqQ : ((t, c) : ℝ × ℝ) ∈ parabolicBox T :=
        ⟨⟨ht'.1.le, ht'.2⟩, ⟨hc'.1, hc'.2.le⟩⟩
      rcases le_or_gt (g0 t c + δ) (u t c) with hcase | hcase
      · -- the maximum is the incumbent: transfer its viscosity inequality
        have hWval : W t c = u t c := by simp only [hWdef]; exact max_eq_left hcase
        show ϕt t c + H c (W t c) (ϕc t c) ≤ 0
        rw [hWval]
        refine hsub ϕ ϕt ϕc t c ht' hc' hϕt hϕc hϕtc hϕcc ?_
        intro q hq
        have h : W q.1 q.2 - ϕ q.1 q.2 ≤ W t c - ϕ t c := hmaxW hq
        have h1 : u q.1 q.2 ≤ W q.1 q.2 := le_max_left _ _
        show u q.1 q.2 - ϕ q.1 q.2 ≤ u t c - ϕ t c
        rw [← hWval]
        linarith
      · -- the maximum is the bump: use its classical inequality
        have hWval : W t c = g0 t c + δ := by
          simp only [hWdef]; exact max_eq_right hcase.le
        have hd := hactive (t, c) hqQ hcase
        have hd1 : dist ((t, c) : ℝ × ℝ) ((tz, cz) : ℝ × ℝ) < r₁ :=
          lt_of_lt_of_le hd (min_le_left _ _)
        -- the test function touches the bump from above
        have hmaxg : ∀ q ∈ parabolicBox T,
            g0 q.1 q.2 + δ - ϕ q.1 q.2 ≤ g0 t c + δ - ϕ t c := by
          intro q hq
          have h : W q.1 q.2 - ϕ q.1 q.2 ≤ W t c - ϕ t c := hmaxW hq
          have h1 : g0 q.1 q.2 + δ ≤ W q.1 q.2 := le_max_right _ _
          rw [← hWval]
          linarith
        -- one-sided Fermat in time
        have halt : max 0 (t - 1/2) < t := by
          rcases le_or_gt t (1/2) with h | h
          · rw [max_eq_left (by linarith : t - 1/2 ≤ 0)]; exact ht'.1
          · rw [max_eq_right (by linarith : (0:ℝ) ≤ t - 1/2)]; linarith
        have hmaxt : IsMaxOn (fun s ↦ g0 s c + δ - ϕ s c) (Icc (max 0 (t - 1/2)) t) t := by
          intro s hs
          exact hmaxg (s, c) ⟨⟨le_trans (le_max_left _ _) hs.1, le_trans hs.2 ht'.2⟩,
            ⟨hc'.1, hc'.2.le⟩⟩
        have hderivt : HasDerivAt (fun s ↦ g0 s c + δ - ϕ s c) (g0t t c - ϕt t c) t :=
          ((hg0t t c).add_const δ).sub (hϕt t c)
        have hϕtle : ϕt t c ≤ g0t t c := by
          have h := deriv_nonneg_of_isMaxOn_Icc_right halt hmaxt hderivt
          linarith
        -- Fermat in cost, one-sided at the outflow end
        have hHle : H c (g0 t c + δ) (ϕc t c)
            ≤ H c (g0 t c + δ) (g0c t c) := by
          rcases eq_or_lt_of_le hc'.1 with hc0 | hc0
          · -- `c = 0`: only `ϕc ≥ g0c`, converted by monotonicity in the slope
            have hmaxc : IsMaxOn (fun x ↦ g0 t x + δ - ϕ t x) (Icc c 1) c := by
              intro x hx
              exact hmaxg (t, x) ⟨⟨ht'.1.le, ht'.2⟩, ⟨le_trans hc'.1 hx.1, hx.2⟩⟩
            have hcle : g0c t c - ϕc t c ≤ 0 :=
              deriv_nonpos_of_isMaxOn_Icc_left hc'.2 hmaxc
                (((hg0c t c).add_const δ).sub (hϕc t c))
            have hmk : anchor c ≤ g0 t c + δ := by
              have h1 := hmarkup (t, c) hqQ
              have h2 : u t c < g0 t c + δ := hcase
              simp only [] at h1
              linarith
            have hceq0 : c = 0 := hc0.symm
            subst hceq0
            exact hanti (g0 t 0 + δ) hmk (g0c t 0) (ϕc t 0) (by linarith)
          · have hmaxc : IsMaxOn (fun x ↦ g0 t x + δ - ϕ t x) (Icc 0 1) c := by
              intro x hx
              exact hmaxg (t, x) ⟨⟨ht'.1.le, ht'.2⟩, hx⟩
            have hlocc : IsLocalMax (fun x ↦ g0 t x + δ - ϕ t x) c :=
              hmaxc.isLocalMax (Icc_mem_nhds hc0 hc'.2)
            have hceq : g0c t c - ϕc t c = 0 :=
              hlocc.hasDerivAt_eq_zero (((hg0c t c).add_const δ).sub (hϕc t c))
            have : ϕc t c = g0c t c := by linarith
            rw [this]
        -- the classical inequality for the bump
        have hΘlt : Θ (((t, c) : ℝ × ℝ), δ) < 0 := by
          refine hΘneg _ ?_
          rw [Prod.dist_eq]
          refine max_lt hd1 ?_
          rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
          linarith
        have hΘlt' : g0t t c + H c (g0 t c + δ) (g0c t c) < 0 :=
          hΘlt
        show ϕt t c + H c (W t c) (ϕc t c) ≤ 0
        rw [hWval]
        linarith
    -- `W` is usc and dominates `u`, so maximality forces `W ≤ u`
    have hWusc : UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ W q.1 q.2) (parabolicBox T) := by
      have hg0δ : UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ g0 q.1 q.2 + δ)
          (parabolicBox T) := (hg0cont.add continuous_const).continuousOn.upperSemicontinuousOn
      intro q hq y hy
      have h1 : u q.1 q.2 < y := lt_of_le_of_lt (le_max_left _ _) hy
      have h2 : g0 q.1 q.2 + δ < y := lt_of_le_of_lt (le_max_right _ _) hy
      filter_upwards [husc q hq y h1, hg0δ q hq y h2] with z hz1 hz2
      exact max_lt hz1 hz2
    have hWge : ∀ q ∈ parabolicBox T, u q.1 q.2 ≤ W q.1 q.2 :=
      fun q _ ↦ le_max_left _ _
    have hWle := hmaximal W hWusc hWsub hWge hWΨ ((tz, cz) : ℝ × ℝ) hzQ
    have hWz : W tz cz = u tz cz + δ := by
      simp only [hWdef, hg0at]
      exact max_eq_right (by linarith)
    rw [hWz] at hWle
    linarith

end Bump

/-! ### Perron's existence theorem -/

section Existence

variable {H : ℝ → ℝ → ℝ → ℝ} {T : ℝ} {Φlow Φup : ℝ → ℝ → ℝ}

/-- **Perron's method for Hamiltonians continuous at tested costs.**  Between a subsolution
`Φlow` and a supersolution `Φup`, both continuous on the box and ordered, with markup
`anchor ≤ Φlow`, the Perron supremum `perronSupGen` of the family of upper semicontinuous
subsolutions between them is a viscosity solution squeezed between the barriers.  As
`perron_existence_general`, but `H` is only assumed continuous at points `(c, z, p)` with
`c ∈ [0,1)` (and antitone in the slope at `c = 0` above the anchor). -/
theorem perron_existence_local (anchor : ℝ → ℝ)
    (hH : ∀ c ∈ Ico (0:ℝ) 1, ∀ z p : ℝ,
      ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2.1 q.2.2) (c, z, p))
    (hanti : ∀ z : ℝ, anchor 0 ≤ z → ∀ p q : ℝ, p ≤ q → H 0 z q ≤ H 0 z p)
    (hlowcont : ContinuousOn (fun q : ℝ × ℝ ↦ Φlow q.1 q.2) (parabolicBox T))
    (hupcont : ContinuousOn (fun q : ℝ × ℝ ↦ Φup q.1 q.2) (parabolicBox T))
    (hlowsub : IsViscositySubsolution H T Φlow)
    (hupsuper : IsViscositySupersolution H T Φup)
    (horder : ∀ q ∈ parabolicBox T, Φlow q.1 q.2 ≤ Φup q.1 q.2)
    (hmarkup : ∀ q ∈ parabolicBox T, anchor q.2 ≤ Φlow q.1 q.2) :
    IsViscositySolution H T (perronSupGen H T Φlow Φup) ∧
    (∀ q ∈ parabolicBox T, Φlow q.1 q.2 ≤ perronSupGen H T Φlow Φup q.1 q.2) ∧
    (∀ q ∈ parabolicBox T, perronSupGen H T Φlow Φup q.1 q.2 ≤ Φup q.1 q.2) := by
  -- the lower barrier belongs to the family
  have hlowmem : Φlow ∈ perronFamilyGen H T Φlow Φup :=
    ⟨hlowcont.upperSemicontinuousOn, hlowsub, fun q _ ↦ le_rfl, horder⟩
  have hne : (perronFamilyGen H T Φlow Φup).Nonempty := ⟨Φlow, hlowmem⟩
  have hge : ∀ q ∈ parabolicBox T, Φlow q.1 q.2 ≤ perronSupGen H T Φlow Φup q.1 q.2 :=
    perronSupGen_ge Φlow hlowmem
  have hle : ∀ q ∈ parabolicBox T, perronSupGen H T Φlow Φup q.1 q.2 ≤ Φup q.1 q.2 :=
    perronSupGen_le_of_mem_nonempty hne
  have happrox := perronSupGen_approx hne
  -- the supremum is bounded, so its usc envelope is available
  obtain ⟨Cl, hCl⟩ := (isCompact_parabolicBox T).exists_bound_of_continuousOn hlowcont
  obtain ⟨Cu, hCu⟩ := (isCompact_parabolicBox T).exists_bound_of_continuousOn hupcont
  have hbddlow : ∀ q ∈ parabolicBox T, -Cl ≤ perronSupGen H T Φlow Φup q.1 q.2 := by
    intro q hq
    have h1 := hge q hq
    have h2 := hCl q hq
    rw [Real.norm_eq_abs, abs_le] at h2
    linarith [h2.1]
  have hbddhigh : ∀ q ∈ parabolicBox T, perronSupGen H T Φlow Φup q.1 q.2 ≤ Cu := by
    intro q hq
    have h1 := hle q hq
    have h2 := hCu q hq
    rw [Real.norm_eq_abs, abs_le] at h2
    linarith [h2.2]
  set ubar : ℝ → ℝ → ℝ := uscEnv T (perronSupGen H T Φlow Φup) with hubardef
  have hbar : IsUscEnvelope T (perronSupGen H T Φlow Φup) ubar :=
    isUscEnvelope_uscEnv T _ (-Cl) Cu hbddlow hbddhigh
  obtain ⟨husc, hule, happroxbar⟩ := hbar
  -- the envelope is a subsolution
  have hbarsub : IsViscositySubsolution H T ubar :=
    uscEnvelope_isViscositySubsolution_local H T hH (perronFamilyGen H T Φlow Φup)
      (perronSupGen H T Φlow Φup) ubar (fun w hw ↦ hw.2.1) (fun w hw ↦ hw.1)
      (fun w hw ↦ perronSupGen_ge w hw) happrox ⟨husc, hule, happroxbar⟩
  -- and stays below the upper barrier, by continuity of that barrier
  have hbarhigh : ∀ q ∈ parabolicBox T, ubar q.1 q.2 ≤ Φup q.1 q.2 := by
    intro q hq
    by_contra hcon
    push Not at hcon
    set η : ℝ := (ubar q.1 q.2 - Φup q.1 q.2) / 2 with hηdef
    have hη : 0 < η := by rw [hηdef]; linarith
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hupcont q hq) η hη
    obtain ⟨q', hq'Q, hq'dist, hq'gt⟩ := happroxbar q hq (min δ η) (lt_min hδ hη)
    have hd : dist q' q < δ := lt_of_lt_of_le hq'dist (min_le_left _ _)
    have hclose := hball hq'Q hd
    rw [Real.dist_eq, abs_lt] at hclose
    have h1 : perronSupGen H T Φlow Φup q'.1 q'.2 ≤ Φup q'.1 q'.2 := hle q' hq'Q
    have h2 : min δ η ≤ η := min_le_right _ _
    rw [hηdef] at hη
    linarith [hclose.2, hq'gt]
  -- so the envelope is itself in the family, and the supremum is its own envelope
  have hbarle : ∀ q ∈ parabolicBox T, ubar q.1 q.2 ≤ perronSupGen H T Φlow Φup q.1 q.2 :=
    perronSupGen_ge ubar ⟨husc, hbarsub,
      fun q hq ↦ le_trans (hge q hq) (hule q hq), hbarhigh⟩
  have heq : ∀ q ∈ parabolicBox T,
      perronSupGen H T Φlow Φup q.1 q.2 = ubar q.1 q.2 :=
    fun q hq ↦ le_antisymm (hule q hq) (hbarle q hq)
  have huusc : UpperSemicontinuousOn
      (fun q : ℝ × ℝ ↦ perronSupGen H T Φlow Φup q.1 q.2) (parabolicBox T) := by
    intro q hq y hy
    have hy' : ubar q.1 q.2 < y := by rw [← heq q hq]; exact hy
    have h := husc q hq y hy'
    filter_upwards [h, self_mem_nhdsWithin] with z hz hzQ
    have hz' : ubar z.1 z.2 < y := hz
    show perronSupGen H T Φlow Φup z.1 z.2 < y
    rw [heq z hzQ]
    exact hz'
  have husub : IsViscositySubsolution H T (perronSupGen H T Φlow Φup) :=
    hbarsub.congr (fun q hq ↦ (heq q hq).symm)
  -- the bump makes it a supersolution
  have husuper : IsViscositySupersolution H T (perronSupGen H T Φlow Φup) := by
    refine perron_bump_local anchor hH hanti (perronSupGen H T Φlow Φup) Φup
      huusc husub hupcont hupsuper hle
      (fun q hq ↦ le_trans (hmarkup q hq) (hge q hq)) ?_
    intro W hWusc hWsub hWge hWle
    exact perronSupGen_ge W ⟨hWusc, hWsub,
      fun q hq ↦ le_trans (hge q hq) (hWge q hq), hWle⟩
  exact ⟨⟨husub, husuper⟩, hge, hle⟩

end Existence

end MobiusPricingGames.Foundations
