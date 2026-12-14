/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.Floor.ComparisonLocal
import MobiusPricingGames.Foundations.Floor.PerronLocal
import MobiusPricingGames.Foundations.Viscosity.PerronContinuity

/-!
# Continuity and well-posedness of the Perron solution, local hypotheses
-/

namespace MobiusPricingGames.Foundations

open Set Filter Topology

section BumpLscLocal

/-- **Perron's bump step for the lower envelope, Hamiltonians continuous at tested costs.**
If `u` is a maximal usc subsolution below the supersolution barrier `Ψ` (continuous on the
box), with markup `anchor ≤ u`, then its lower semicontinuous envelope `v` is a
supersolution.  As `perron_bump_lsc_general`, but `H` is only assumed continuous at points
`(c, z, p)` with `c ∈ [0,1)`, and `Ψ` only continuous on the box. -/
theorem perron_bump_lsc_local {H : ℝ → ℝ → ℝ → ℝ} {T : ℝ} (anchor : ℝ → ℝ)
    (hH : ∀ c ∈ Ico (0:ℝ) 1, ∀ z p : ℝ,
      ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2.1 q.2.2) (c, z, p))
    (hanti : ∀ z : ℝ, anchor 0 ≤ z → ∀ p q : ℝ, p ≤ q → H 0 z q ≤ H 0 z p)
    (u Ψ v : ℝ → ℝ → ℝ)
    (husc : UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (parabolicBox T))
    (hsub : IsViscositySubsolution H T u)
    (hΨcont : ContinuousOn (fun q : ℝ × ℝ ↦ Ψ q.1 q.2) (parabolicBox T))
    (hΨsuper : IsViscositySupersolution H T Ψ)
    (hle : ∀ q ∈ parabolicBox T, u q.1 q.2 ≤ Ψ q.1 q.2)
    (hmarkup : ∀ q ∈ parabolicBox T, anchor q.2 ≤ u q.1 q.2)
    (henv : IsLscEnvelope T u v)
    (hmaximal : ∀ W : ℝ → ℝ → ℝ,
      UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ W q.1 q.2) (parabolicBox T) →
      IsViscositySubsolution H T W →
      (∀ q ∈ parabolicBox T, u q.1 q.2 ≤ W q.1 q.2) →
      (∀ q ∈ parabolicBox T, W q.1 q.2 ≤ Ψ q.1 q.2) →
      ∀ q ∈ parabolicBox T, W q.1 q.2 ≤ u q.1 q.2) :
    IsViscositySupersolution H T v := by
  obtain ⟨hvlsc, hvle, hvapprox⟩ := henv
  intro φ φt φc tz cz htz hcz hφt hφc hφtc hφcc hmin
  by_contra hcon
  push Not at hcon
  have hzQ : ((tz, cz) : ℝ × ℝ) ∈ parabolicBox T :=
    ⟨⟨htz.1.le, htz.2⟩, ⟨hcz.1, hcz.2.le⟩⟩
  have hvΨ : v tz cz ≤ Ψ tz cz :=
    le_trans (hvle _ hzQ) (hle _ hzQ)
  rcases eq_or_lt_of_le hvΨ with hEq | hLt
  · -- the envelope touches the barrier: inherit the barrier's inequality
    have hminΨ : IsMinOn (fun q : ℝ × ℝ ↦ Ψ q.1 q.2 - φ q.1 q.2)
        (parabolicBox T) (tz, cz) := by
      intro q hq
      have h1 : v tz cz - φ tz cz ≤ v q.1 q.2 - φ q.1 q.2 := hmin hq
      have h2 : v q.1 q.2 ≤ u q.1 q.2 := hvle q hq
      have h3 : u q.1 q.2 ≤ Ψ q.1 q.2 := hle q hq
      show Ψ tz cz - φ tz cz ≤ Ψ q.1 q.2 - φ q.1 q.2
      rw [← hEq]
      linarith
    have h := hΨsuper φ φt φc tz cz htz hcz hφt hφc hφtc hφcc hminΨ
    rw [← hEq] at h
    linarith
  · -- the genuine bump, built from the envelope's value
    set g0 : ℝ → ℝ → ℝ := fun t c ↦
      φ t c + (v tz cz - φ tz cz) - ((t - tz) ^ 2 + (c - cz) ^ 2) with hg0def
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
          = fun σ : ℝ ↦ (φ σ x + (v tz cz - φ tz cz))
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
          = fun y : ℝ ↦ (φ s y + (v tz cz - φ tz cz))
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
    have hg0at : g0 tz cz = v tz cz := by simp only [hg0def]; ring
    -- `g0` sits below `u` with a quadratic gap, through the envelope
    have hg0le : ∀ q ∈ parabolicBox T,
        g0 q.1 q.2 + ((q.1 - tz) ^ 2 + (q.2 - cz) ^ 2) ≤ u q.1 q.2 := by
      intro q hq
      have h : v tz cz - φ tz cz ≤ v q.1 q.2 - φ q.1 q.2 := hmin hq
      have h2 : v q.1 q.2 ≤ u q.1 q.2 := hvle q hq
      show φ q.1 q.2 + (v tz cz - φ tz cz) - ((q.1 - tz) ^ 2 + (q.2 - cz) ^ 2)
        + ((q.1 - tz) ^ 2 + (q.2 - cz) ^ 2) ≤ u q.1 q.2
      linarith
    -- the defect is continuous and strictly negative at the touching point
    set Θ : (ℝ × ℝ) × ℝ → ℝ := fun p ↦
      g0t p.1.1 p.1.2
        + H p.1.2 (g0 p.1.1 p.1.2 + p.2) (g0c p.1.1 p.1.2) with hΘdef
    -- continuity of `H` is used only here, at the touching point `(cz, v, φc)`, `cz ∈ [0,1)`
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
      have h3 : g0 tz cz + (0:ℝ) = v tz cz := by rw [add_zero]; exact hg0at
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
    -- room below the barrier: `g0` is continuous and `Ψ` is continuous on the box
    set γ : ℝ := (Ψ tz cz - v tz cz) / 2 with hγdef
    have hγ : 0 < γ := by rw [hγdef]; linarith
    have hroom : ∃ r₂ > 0, ∀ q ∈ parabolicBox T,
        dist q ((tz, cz) : ℝ × ℝ) < r₂ → g0 q.1 q.2 + γ < Ψ q.1 q.2 := by
      have hdcont : ContinuousOn (fun q : ℝ × ℝ ↦ g0 q.1 q.2 - Ψ q.1 q.2)
          (parabolicBox T) :=
        hg0cont.continuousOn.sub hΨcont
      have hval : g0 tz cz - Ψ tz cz < -γ := by
        rw [hg0at, hγdef]; linarith
      obtain ⟨r₂, hr₂, hb⟩ := Metric.continuousWithinAt_iff.mp (hdcont _ hzQ)
        (-γ - (g0 tz cz - Ψ tz cz)) (by linarith)
      refine ⟨r₂, hr₂, fun q hqQ hq ↦ ?_⟩
      have h := hb hqQ hq
      rw [Real.dist_eq, abs_lt] at h
      have h2 : g0 q.1 q.2 - Ψ q.1 q.2 < -γ := by linarith [h.2]
      linarith
    obtain ⟨r₂, hr₂, hroom'⟩ := hroom
    -- choose the bump height
    set r : ℝ := min r₁ r₂ with hrdef
    have hr : 0 < r := lt_min hr₁ hr₂
    have hrr₁ : r ≤ r₁ := min_le_left _ _
    have hrr₂ : r ≤ r₂ := min_le_right _ _
    set δ : ℝ := min (min (r / 2) (r ^ 2 / 4)) γ with hδdef
    have hδ : 0 < δ := lt_min (lt_min (by linarith) (by positivity)) hγ
    have hδr : δ ≤ r / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hδr2 : δ ≤ r ^ 2 / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hδγ : δ ≤ γ := min_le_right _ _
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
        exact max_le (hle q hq) (by linarith)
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
          · have hmaxc : IsMaxOn (fun x ↦ g0 t x + δ - ϕ t x) (Icc c 1) c := by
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
          (parabolicBox T) :=
        (hg0cont.add continuous_const).continuousOn.upperSemicontinuousOn
      intro q hq y hy
      have h1 : u q.1 q.2 < y := lt_of_le_of_lt (le_max_left _ _) hy
      have h2 : g0 q.1 q.2 + δ < y := lt_of_le_of_lt (le_max_right _ _) hy
      filter_upwards [husc q hq y h1, hg0δ q hq y h2] with z hz1 hz2
      exact max_lt hz1 hz2
    have hWge : ∀ q ∈ parabolicBox T, u q.1 q.2 ≤ W q.1 q.2 :=
      fun q _ ↦ le_max_left _ _
    have hWle := hmaximal W hWusc hWsub hWge hWΨ
    -- the contradiction, along the sequence realising the envelope
    obtain ⟨r₄, hr₄, hb₄⟩ := Metric.continuousAt_iff.mp hg0cont.continuousAt (δ / 4)
      (by linarith)
    obtain ⟨q', hq'Q, hq'dist, hq'lt⟩ :=
      hvapprox ((tz, cz) : ℝ × ℝ) hzQ (min r₄ (δ / 4)) (lt_min hr₄ (by linarith))
    have hd4 : dist q' ((tz, cz) : ℝ × ℝ) < r₄ := lt_of_lt_of_le hq'dist (min_le_left _ _)
    have hg0near := hb₄ hd4
    rw [Real.dist_eq, abs_lt, hg0at] at hg0near
    have hqlt : u q'.1 q'.2 < v tz cz + min r₄ (δ / 4) := hq'lt
    have hmin4 : min r₄ (δ / 4) ≤ δ / 4 := min_le_right _ _
    have hWq : g0 q'.1 q'.2 + δ ≤ W q'.1 q'.2 := le_max_right _ _
    have hle' := hWle q' hq'Q
    linarith [hg0near.1]

end BumpLscLocal

section PerronContinuityLocal

/-- **The lsc envelope dominates continuous minorants, box version.**  As
`le_of_isLscEnvelope`, but `g` need only be continuous on the box. -/
theorem le_of_isLscEnvelope_on {T : ℝ} {u v g : ℝ → ℝ → ℝ} (henv : IsLscEnvelope T u v)
    (hg : ContinuousOn (fun q : ℝ × ℝ ↦ g q.1 q.2) (parabolicBox T))
    (hgu : ∀ q ∈ parabolicBox T, g q.1 q.2 ≤ u q.1 q.2) :
    ∀ q ∈ parabolicBox T, g q.1 q.2 ≤ v q.1 q.2 := by
  obtain ⟨_, _, happrox⟩ := henv
  intro q hq
  by_contra hcon
  push Not at hcon
  set ε : ℝ := (g q.1 q.2 - v q.1 q.2) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hg q hq) ε hε
  obtain ⟨q', hq'Q, hq'dist, hq'lt⟩ := happrox q hq (min δ ε) (lt_min hδ hε)
  have hd : dist q' q < δ := lt_of_lt_of_le hq'dist (min_le_left _ _)
  have hclose := hball hq'Q hd
  rw [Real.dist_eq, abs_lt] at hclose
  have h1 : g q'.1 q'.2 ≤ u q'.1 q'.2 := hgu q' hq'Q
  have h2 : min δ ε ≤ ε := min_le_right _ _
  rw [hεdef] at hε
  linarith [hclose.1]

/-- **The Perron supremum is continuous, local hypotheses.**  Between barriers continuous on
the box, ordered, bounded by `R` and pinching at the data boundaries (`Φup = Φlow` at `t = 0`
and at `c = 1`), the Perron supremum of a Hamiltonian that is continuous at tested costs
`c ∈ [0,1)`, antitone in the slope at `c = 0` above the anchor, monotone in the value on
`|z| ≤ R` and with a local cost modulus `LocalCostModulus H R`, is continuous on the box.
As `perronSupGen_continuousOn`, with `viscosity_comparison_sc_degenerate_local` in place of
the Lipschitz comparison (no auxiliary Hamiltonian `H'`). -/
theorem perronSupGen_continuousOn_local {H : ℝ → ℝ → ℝ → ℝ} {T : ℝ} (anchor : ℝ → ℝ)
    {Φlow Φup : ℝ → ℝ → ℝ} (hT : 0 ≤ T)
    (hH : ∀ c ∈ Ico (0:ℝ) 1, ∀ z p : ℝ,
      ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2.1 q.2.2) (c, z, p))
    (hanti : ∀ z : ℝ, anchor 0 ≤ z → ∀ p q : ℝ, p ≤ q → H 0 z q ≤ H 0 z p)
    (hlowcont : ContinuousOn (fun q : ℝ × ℝ ↦ Φlow q.1 q.2) (parabolicBox T))
    (hupcont : ContinuousOn (fun q : ℝ × ℝ ↦ Φup q.1 q.2) (parabolicBox T))
    (hlowsub : IsViscositySubsolution H T Φlow)
    (hupsuper : IsViscositySupersolution H T Φup)
    (horder : ∀ q ∈ parabolicBox T, Φlow q.1 q.2 ≤ Φup q.1 q.2)
    (hmarkup : ∀ q ∈ parabolicBox T, anchor q.2 ≤ Φlow q.1 q.2)
    {R : ℝ} (hR : 0 ≤ R)
    (hmono : ∀ c z z' p : ℝ, |z| ≤ R → |z'| ≤ R → z' ≤ z → H c z' p ≤ H c z p)
    (hmod : LocalCostModulus H R)
    (hΦR : ∀ q ∈ parabolicBox T, |Φlow q.1 q.2| ≤ R ∧ |Φup q.1 q.2| ≤ R)
    (hpinch0 : ∀ c ∈ Icc (0:ℝ) 1, Φup 0 c ≤ Φlow 0 c)
    (hpinch1 : ∀ t ∈ Icc (0:ℝ) T, Φup t 1 ≤ Φlow t 1) :
    ContinuousOn (fun q : ℝ × ℝ ↦ perronSupGen H T Φlow Φup q.1 q.2)
      (parabolicBox T) := by
  set u : ℝ → ℝ → ℝ := perronSupGen H T Φlow Φup with hudef
  -- Perron facts
  obtain ⟨hsol, hge, hle⟩ := perron_existence_local (H := H) (T := T)
    (Φlow := Φlow) (Φup := Φup) anchor hH hanti
    hlowcont hupcont hlowsub hupsuper horder hmarkup
  have hlowmem : Φlow ∈ perronFamilyGen H T Φlow Φup :=
    ⟨hlowcont.upperSemicontinuousOn, hlowsub, fun q _ ↦ le_rfl, horder⟩
  have hne : (perronFamilyGen H T Φlow Φup).Nonempty := ⟨Φlow, hlowmem⟩
  have happrox := perronSupGen_approx (H := H) (T := T) (Φlow := Φlow) (Φup := Φup) hne
  -- bounds
  have hbddlow : ∀ q ∈ parabolicBox T, -R ≤ u q.1 q.2 := by
    intro q hq
    have h1 := hge q hq
    have h2 := (abs_le.mp (hΦR q hq).1).1
    linarith
  have hbddhigh : ∀ q ∈ parabolicBox T, u q.1 q.2 ≤ R := by
    intro q hq
    have h1 := hle q hq
    have h2 := (abs_le.mp (hΦR q hq).2).2
    linarith
  have hbdd : ∀ q ∈ parabolicBox T, |u q.1 q.2| ≤ R := by
    intro q hq
    rw [abs_le]
    exact ⟨hbddlow q hq, hbddhigh q hq⟩
  -- `u` is usc: it agrees with its own usc envelope
  have husc : UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (parabolicBox T) := by
    have hbar := isUscEnvelope_uscEnv T u (-R) R hbddlow hbddhigh
    obtain ⟨hbusc, hble, _⟩ := hbar
    have hbarsub : IsViscositySubsolution H T (uscEnv T u) :=
      uscEnvelope_isViscositySubsolution_local H T hH (perronFamilyGen H T Φlow Φup)
        u (uscEnv T u)
        (fun w hw ↦ hw.2.1) (fun w hw ↦ hw.1)
        (fun w hw q hq ↦ perronSupGen_ge w hw q hq)
        (fun q hq ε hε ↦ happrox q hq ε hε)
        (isUscEnvelope_uscEnv T u (-R) R hbddlow hbddhigh)
    have hbarhigh : ∀ q ∈ parabolicBox T, uscEnv T u q.1 q.2 ≤ Φup q.1 q.2 := by
      intro q hq
      by_contra hcon
      push Not at hcon
      obtain ⟨_, _, happroxE⟩ := isUscEnvelope_uscEnv T u (-R) R hbddlow hbddhigh
      set η : ℝ := (uscEnv T u q.1 q.2 - Φup q.1 q.2) / 2 with hηdef
      have hη : 0 < η := by rw [hηdef]; linarith
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hupcont q hq) η hη
      obtain ⟨q', hq'Q, hq'dist, hq'gt⟩ := happroxE q hq (min δ η) (lt_min hδ hη)
      have hd : dist q' q < δ := lt_of_lt_of_le hq'dist (min_le_left _ _)
      have hclose := hball hq'Q hd
      rw [Real.dist_eq, abs_lt] at hclose
      have h1 : u q'.1 q'.2 ≤ Φup q'.1 q'.2 := hle q' hq'Q
      have h2 : min δ η ≤ η := min_le_right _ _
      rw [hηdef] at hη
      linarith [hclose.2, hq'gt]
    have hbarle : ∀ q ∈ parabolicBox T, uscEnv T u q.1 q.2 ≤ u q.1 q.2 :=
      perronSupGen_ge _ ⟨hbusc, hbarsub,
        fun q hq ↦ le_trans (hge q hq) (hble q hq), hbarhigh⟩
    have heq : ∀ q ∈ parabolicBox T, u q.1 q.2 = uscEnv T u q.1 q.2 :=
      fun q hq ↦ le_antisymm (hble q hq) (hbarle q hq)
    intro q hq y hy
    have hy' : uscEnv T u q.1 q.2 < y := by rw [← heq q hq]; exact hy
    have h := hbusc q hq y hy'
    filter_upwards [h, self_mem_nhdsWithin] with z hz hzQ
    show u z.1 z.2 < y
    rw [heq z hzQ]
    exact hz
  -- the lower envelope is a supersolution, by the local bump step
  have hlscenv : IsLscEnvelope T u (lscEnv T u) :=
    isLscEnvelope_lscEnv T u (-R) R hbddlow hbddhigh
  have hmarkupu : ∀ q ∈ parabolicBox T, anchor q.2 ≤ u q.1 q.2 :=
    fun q hq ↦ le_trans (hmarkup q hq) (hge q hq)
  have hsuperenv : IsViscositySupersolution H T (lscEnv T u) := by
    refine perron_bump_lsc_local anchor hH hanti u Φup (lscEnv T u) husc hsol.1
      hupcont hupsuper hle hmarkupu hlscenv ?_
    intro W hWusc hWsub hWge hWle
    exact fun q hq ↦ perronSupGen_ge W
      ⟨hWusc, hWsub, fun q hq ↦ le_trans (hge q hq) (hWge q hq), hWle⟩ q hq
  -- squeeze at the data boundaries: the barriers pinch there
  have hlowlsc := le_of_isLscEnvelope_on hlscenv hlowcont hge
  have hinitle : ∀ c ∈ Icc (0:ℝ) 1, u 0 c ≤ lscEnv T u 0 c := by
    intro c hc
    have hq : ((0, c) : ℝ × ℝ) ∈ parabolicBox T := ⟨⟨le_rfl, hT⟩, hc⟩
    have h1 := hle (0, c) hq
    have h2 := hpinch0 c hc
    have h3 := hlowlsc ((0, c) : ℝ × ℝ) hq
    simp only at h1 h3
    linarith
  have hrightle : ∀ t ∈ Icc (0:ℝ) T, u t 1 ≤ lscEnv T u t 1 := by
    intro t ht
    have hq : ((t, 1) : ℝ × ℝ) ∈ parabolicBox T := ⟨ht, ⟨zero_le_one, le_rfl⟩⟩
    have h1 := hle (t, 1) hq
    have h2 := hpinch1 t ht
    have h3 := hlowlsc ((t, 1) : ℝ × ℝ) hq
    simp only at h1 h3
    linarith
  -- the envelope is bounded
  have hvb : ∀ q ∈ parabolicBox T, |lscEnv T u q.1 q.2| ≤ R := by
    intro q hq
    obtain ⟨_, hvle, happroxv⟩ := hlscenv
    have h1 : lscEnv T u q.1 q.2 ≤ R := le_trans (hvle q hq) (hbddhigh q hq)
    have h2 : -R ≤ lscEnv T u q.1 q.2 := by
      by_contra hcon
      push Not at hcon
      set ε : ℝ := (-R - lscEnv T u q.1 q.2) / 2 with hεdef
      have hε : 0 < ε := by rw [hεdef]; linarith
      obtain ⟨q', hq'Q, _, hq'lt⟩ := happroxv q hq ε hε
      have h3 := hbddlow q' hq'Q
      rw [hεdef] at hq'lt
      linarith
    rw [abs_le]
    exact ⟨h2, h1⟩
  -- semicontinuous comparison with a local cost modulus, no strict monotonicity
  have hcomp : ∀ t ∈ Icc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1, u t c ≤ lscEnv T u t c :=
    viscosity_comparison_sc_degenerate_local H T R hR hmono hmod u (lscEnv T u)
      husc hlscenv.1 hbdd hvb hsol.1 hsuperenv hinitle hrightle
  -- so `u` equals its lower envelope, hence is lsc as well
  have heq : ∀ q ∈ parabolicBox T, u q.1 q.2 = lscEnv T u q.1 q.2 := by
    rintro ⟨t, c⟩ hq
    exact le_antisymm (hcomp t hq.1 c hq.2) (hlscenv.2.1 (t, c) hq)
  have hlsc : LowerSemicontinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (parabolicBox T) := by
    intro q hq y hy
    have hy' : y < lscEnv T u q.1 q.2 := by rw [← heq q hq]; exact hy
    have h := hlscenv.1 q hq y hy'
    filter_upwards [h, self_mem_nhdsWithin] with z hz hzQ
    show y < u z.1 z.2
    rw [heq z hzQ]
    exact hz
  exact continuousOn_of_usc_of_lsc husc hlsc

end PerronContinuityLocal

section WellposedLocal

/-- **Well-posedness of the Perron solution, local hypotheses.**  Under the hypotheses of
`perronSupGen_continuousOn_local`, the Perron supremum `u = perronSupGen H T Φlow Φup`
* is continuous on the box,
* is a viscosity solution,
* lies between the barriers, `Φlow ≤ u ≤ Φup` (hence `|u| ≤ R`) on the box,
* takes the common barrier value at `t = 0` and at `c = 1`, and
* is the unique continuous viscosity solution bounded by `R` with these data: every such `w`
  with `w 0 = u 0` on `[0,1]` and `w t 1 = u t 1` on `[0,T]` equals `u` on the box. -/
theorem perron_wellposed_local {H : ℝ → ℝ → ℝ → ℝ} {T : ℝ} (anchor : ℝ → ℝ)
    {Φlow Φup : ℝ → ℝ → ℝ} (hT : 0 ≤ T)
    (hH : ∀ c ∈ Ico (0:ℝ) 1, ∀ z p : ℝ,
      ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2.1 q.2.2) (c, z, p))
    (hanti : ∀ z : ℝ, anchor 0 ≤ z → ∀ p q : ℝ, p ≤ q → H 0 z q ≤ H 0 z p)
    (hlowcont : ContinuousOn (fun q : ℝ × ℝ ↦ Φlow q.1 q.2) (parabolicBox T))
    (hupcont : ContinuousOn (fun q : ℝ × ℝ ↦ Φup q.1 q.2) (parabolicBox T))
    (hlowsub : IsViscositySubsolution H T Φlow)
    (hupsuper : IsViscositySupersolution H T Φup)
    (horder : ∀ q ∈ parabolicBox T, Φlow q.1 q.2 ≤ Φup q.1 q.2)
    (hmarkup : ∀ q ∈ parabolicBox T, anchor q.2 ≤ Φlow q.1 q.2)
    {R : ℝ} (hR : 0 ≤ R)
    (hmono : ∀ c z z' p : ℝ, |z| ≤ R → |z'| ≤ R → z' ≤ z → H c z' p ≤ H c z p)
    (hmod : LocalCostModulus H R)
    (hΦR : ∀ q ∈ parabolicBox T, |Φlow q.1 q.2| ≤ R ∧ |Φup q.1 q.2| ≤ R)
    (hpinch0 : ∀ c ∈ Icc (0:ℝ) 1, Φup 0 c ≤ Φlow 0 c)
    (hpinch1 : ∀ t ∈ Icc (0:ℝ) T, Φup t 1 ≤ Φlow t 1) :
    ContinuousOn (fun q : ℝ × ℝ ↦ perronSupGen H T Φlow Φup q.1 q.2) (parabolicBox T) ∧
    IsViscositySolution H T (perronSupGen H T Φlow Φup) ∧
    (∀ q ∈ parabolicBox T, Φlow q.1 q.2 ≤ perronSupGen H T Φlow Φup q.1 q.2 ∧
      perronSupGen H T Φlow Φup q.1 q.2 ≤ Φup q.1 q.2) ∧
    (∀ q ∈ parabolicBox T, |perronSupGen H T Φlow Φup q.1 q.2| ≤ R) ∧
    (∀ c ∈ Icc (0:ℝ) 1, perronSupGen H T Φlow Φup 0 c = Φlow 0 c) ∧
    (∀ t ∈ Icc (0:ℝ) T, perronSupGen H T Φlow Φup t 1 = Φlow t 1) ∧
    (∀ w : ℝ → ℝ → ℝ, ContinuousOn (fun q : ℝ × ℝ ↦ w q.1 q.2) (parabolicBox T) →
      (∀ q ∈ parabolicBox T, |w q.1 q.2| ≤ R) → IsViscositySolution H T w →
      (∀ c ∈ Icc (0:ℝ) 1, w 0 c = perronSupGen H T Φlow Φup 0 c) →
      (∀ t ∈ Icc (0:ℝ) T, w t 1 = perronSupGen H T Φlow Φup t 1) →
      ∀ q ∈ parabolicBox T, w q.1 q.2 = perronSupGen H T Φlow Φup q.1 q.2) := by
  set u : ℝ → ℝ → ℝ := perronSupGen H T Φlow Φup with hudef
  have hcont : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (parabolicBox T) :=
    perronSupGen_continuousOn_local anchor hT hH hanti hlowcont hupcont hlowsub hupsuper
      horder hmarkup hR hmono hmod hΦR hpinch0 hpinch1
  obtain ⟨hsol, hge, hle⟩ := perron_existence_local (H := H) (T := T)
    (Φlow := Φlow) (Φup := Φup) anchor hH hanti
    hlowcont hupcont hlowsub hupsuper horder hmarkup
  have hbdd : ∀ q ∈ parabolicBox T, |u q.1 q.2| ≤ R := by
    intro q hq
    have h1 := hge q hq
    have h2 := hle q hq
    have h3 := abs_le.mp (hΦR q hq).1
    have h4 := abs_le.mp (hΦR q hq).2
    rw [abs_le]
    constructor <;> linarith [h3.1, h4.2]
  have hinit : ∀ c ∈ Icc (0:ℝ) 1, u 0 c = Φlow 0 c := by
    intro c hc
    have hq : ((0, c) : ℝ × ℝ) ∈ parabolicBox T := ⟨⟨le_rfl, hT⟩, hc⟩
    have h1 := hge (0, c) hq
    have h2 := hle (0, c) hq
    have h3 := hpinch0 c hc
    simp only at h1 h2
    linarith
  have hright : ∀ t ∈ Icc (0:ℝ) T, u t 1 = Φlow t 1 := by
    intro t ht
    have hq : ((t, 1) : ℝ × ℝ) ∈ parabolicBox T := ⟨ht, ⟨zero_le_one, le_rfl⟩⟩
    have h1 := hge (t, 1) hq
    have h2 := hle (t, 1) hq
    have h3 := hpinch1 t ht
    simp only at h1 h2
    linarith
  refine ⟨hcont, hsol, fun q hq ↦ ⟨hge q hq, hle q hq⟩, hbdd, hinit, hright, ?_⟩
  intro w hw hwb hwsol hw0 hw1 q hq
  exact viscosity_uniqueness_degenerate_local H T R hR hmono hmod w u hw hcont hwb hbdd
    hwsol hsol hw0 hw1 q.1 hq.1 q.2 hq.2

end WellposedLocal

end MobiusPricingGames.Foundations
