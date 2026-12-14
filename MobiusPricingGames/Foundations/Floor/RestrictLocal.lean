/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.Duopoly.HorizonRestriction
import MobiusPricingGames.Foundations.Viscosity.Slope

/-!
# Restriction to shorter horizons for Hamiltonians continuous at tested costs
-/

namespace MobiusPricingGames.Foundations

open Set Filter Topology

section RestrictLocal

/-- Membership in the smaller box, for points not later than the new horizon. -/
private theorem mem_box_of_le {T T' : ℝ} {q : ℝ × ℝ}
    (hq : q ∈ parabolicBox T) (h : q.1 ≤ T') : q ∈ parabolicBox T' :=
  ⟨⟨hq.1.1, h⟩, hq.2⟩

/-- **The reflected Hamiltonian inherits continuity at tested costs.**  If `H` is continuous
at every `(c, z, p)` with `c ∈ [0,1)`, so is `(c, z, p) ↦ −H(c, −z, −p)`. -/
theorem continuousAt_reflect_of_Ico {H : ℝ → ℝ → ℝ → ℝ}
    (hH : ∀ c ∈ Ico (0:ℝ) 1, ∀ z p : ℝ,
      ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2.1 q.2.2) (c, z, p)) :
    ∀ c ∈ Ico (0:ℝ) 1, ∀ z p : ℝ,
      ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ (fun c z p ↦ -H c (-z) (-p)) q.1 q.2.1 q.2.2)
        (c, z, p) := by
  intro c hc z p
  have hmap : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ ((q.1, -q.2.1, -q.2.2) : ℝ × ℝ × ℝ))
      (c, z, p) := by
    fun_prop
  have hcomp : ContinuousAt
      ((fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2.1 q.2.2) ∘
        (fun q : ℝ × ℝ × ℝ ↦ ((q.1, -q.2.1, -q.2.2) : ℝ × ℝ × ℝ))) (c, z, p) :=
    ContinuousAt.comp (hH c hc (-z) (-p)) hmap
  exact hcomp.neg

set_option maxHeartbeats 2000000 in
/-- **Restriction to a shorter horizon, local continuity.**  A local subsolution on `[0,T]`,
continuous on `[0,T'] × [0,1]`, is a local subsolution on `[0,T']` for every `T' ≤ T`,
provided `H` is continuous at every point whose cost coordinate lies in `[0,1)`.

The proof is that of `isViscositySubsolutionLoc_restrict`; global continuity of `H` was used
only for the continuity of `ψ_t + H(c, u, ψ_c)` at the contact point `(T', c)`, `c ∈ [0,1)`,
where `ContinuousAt` at `(c, u(T', c), ψ_c(T', c))` suffices. -/
theorem isViscositySubsolutionLoc_restrict_local {H : ℝ → ℝ → ℝ → ℝ} {T T' : ℝ}
    {u : ℝ → ℝ → ℝ} (hT' : 0 ≤ T') (hTT' : T' ≤ T)
    (hH : ∀ c ∈ Ico (0:ℝ) 1, ∀ z p : ℝ,
      ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2.1 q.2.2) (c, z, p))
    (hucont : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (parabolicBox T'))
    (hsub : IsViscositySubsolutionLoc H T u) :
    IsViscositySubsolutionLoc H T' u := by
  intro φ φt φc t c ht hc hφt hφc hφtc hφcc htouch
  obtain ⟨r, hr, hmax⟩ := htouch
  have hq₀ : ((t, c) : ℝ × ℝ) ∈ parabolicBox T' := ⟨⟨ht.1.le, ht.2⟩, ⟨hc.1, hc.2.le⟩⟩
  -- the interior case, also used at the perturbed maximisers below
  have hinterior : ∀ (ψ ψt ψc : ℝ → ℝ → ℝ) (s x : ℝ), s ∈ Ioc (0:ℝ) T' → s < T' →
      x ∈ Ico (0:ℝ) 1 →
      (∀ a y : ℝ, HasDerivAt (fun σ ↦ ψ σ y) (ψt a y) a) →
      (∀ a y : ℝ, HasDerivAt (fun σ ↦ ψ a σ) (ψc a y) y) →
      Continuous (fun q : ℝ × ℝ ↦ ψt q.1 q.2) →
      Continuous (fun q : ℝ × ℝ ↦ ψc q.1 q.2) →
      (∃ ρ > 0, IsMaxOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - ψ q.1 q.2)
        (parabolicBox T' ∩ Metric.ball ((s, x) : ℝ × ℝ) ρ) (s, x)) →
      ψt s x + H x (u s x) (ψc s x) ≤ 0 := by
    rintro ψ ψt ψc s x hs hsT hx hψt hψc hψtc hψcc ⟨ρ, hρ, hmaxψ⟩
    refine hsub ψ ψt ψc s x ⟨hs.1, le_trans hs.2 hTT'⟩ hx hψt hψc hψtc hψcc
      ⟨min ρ (T' - s), lt_min hρ (by linarith), ?_⟩
    intro q hq
    have hball : q ∈ Metric.ball ((s, x) : ℝ × ℝ) (min ρ (T' - s)) := hq.2
    rw [Metric.mem_ball, Prod.dist_eq] at hball
    have hlt := max_lt_iff.mp hball
    rw [Real.dist_eq] at hlt
    have h1 : |q.1 - s| < T' - s := lt_of_lt_of_le hlt.1 (min_le_right _ _)
    have h2 : q.1 ≤ T' := by
      have := (abs_lt.mp h1).2
      linarith
    refine hmaxψ ⟨mem_box_of_le hq.1 h2, ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (lt_of_lt_of_le hlt.1 (min_le_left _ _))
      (lt_of_lt_of_le hlt.2 (min_le_left _ _))
  rcases lt_or_eq_of_le ht.2 with hlt | heq
  · -- interior time: nothing to do
    exact hinterior φ φt φc t c ht hlt hc hφt hφc hφtc hφcc ⟨r, hr, hmax⟩
  · -- terminal time of the smaller box
    subst heq
    -- strictify the contact with a quadratic
    set ψ : ℝ → ℝ → ℝ := fun s x ↦ φ s x + ((s - t) ^ 2 + (x - c) ^ 2) with hψdef
    set ψt : ℝ → ℝ → ℝ := fun s x ↦ φt s x + 2 * (s - t) with hψtdef
    set ψc : ℝ → ℝ → ℝ := fun s x ↦ φc s x + 2 * (x - c) with hψcdef
    have hψtd : ∀ a y : ℝ, HasDerivAt (fun σ ↦ ψ σ y) (ψt a y) a := by
      intro a y
      have h0 : HasDerivAt (fun σ : ℝ ↦ σ - t) 1 a := (hasDerivAt_id a).sub_const t
      have h2 : HasDerivAt (fun σ : ℝ ↦ (σ - t) * (σ - t))
          (1 * (a - t) + (a - t) * 1) a := h0.fun_mul h0
      have hval : 1 * (a - t) + (a - t) * 1 = 2 * (a - t) := by ring
      rw [hval] at h2
      have hfun : (fun σ : ℝ ↦ ψ σ y)
          = fun σ : ℝ ↦ φ σ y + ((σ - t) * (σ - t) + (y - c) ^ 2) := by
        funext σ; simp only [hψdef]; ring
      rw [hfun]
      exact (hφt a y).add (h2.add_const _)
    have hψcd : ∀ a y : ℝ, HasDerivAt (fun σ ↦ ψ a σ) (ψc a y) y := by
      intro a y
      have h0 : HasDerivAt (fun x : ℝ ↦ x - c) 1 y := (hasDerivAt_id y).sub_const c
      have h2 : HasDerivAt (fun x : ℝ ↦ (x - c) * (x - c))
          (1 * (y - c) + (y - c) * 1) y := h0.fun_mul h0
      have hval : 1 * (y - c) + (y - c) * 1 = 2 * (y - c) := by ring
      rw [hval] at h2
      have hfun : (fun x : ℝ ↦ ψ a x)
          = fun x : ℝ ↦ φ a x + ((a - t) ^ 2 + (x - c) * (x - c)) := by
        funext x; simp only [hψdef]; ring
      rw [hfun]
      exact (hφc a y).add (h2.const_add _)
    have hψtc : Continuous (fun q : ℝ × ℝ ↦ ψt q.1 q.2) := by
      simp only [hψtdef]; exact hφtc.add (by fun_prop)
    have hψcc : Continuous (fun q : ℝ × ℝ ↦ ψc q.1 q.2) := by
      simp only [hψcdef]; exact hφcc.add (by fun_prop)
    -- the compact contact region
    set S : Set (ℝ × ℝ) := parabolicBox t ∩ Metric.closedBall ((t, c) : ℝ × ℝ) (r / 2)
      with hSdef
    have hScomp : IsCompact S :=
      (isCompact_parabolicBox t).inter_right Metric.isClosed_closedBall
    have hSsub : S ⊆ parabolicBox t ∩ Metric.ball ((t, c) : ℝ × ℝ) r := by
      rintro q ⟨hq1, hq2⟩
      refine ⟨hq1, ?_⟩
      rw [Metric.mem_ball]
      rw [Metric.mem_closedBall] at hq2
      linarith
    have hq₀S : ((t, c) : ℝ × ℝ) ∈ S := ⟨hq₀, by simp; linarith⟩
    -- `u − ψ` has a strict maximum at the contact point
    have hFcont : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - ψ q.1 q.2) S := by
      have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) S :=
        hucont.mono (fun q hq ↦ hq.1)
      have hφcont : Continuous (fun q : ℝ × ℝ ↦ φ q.1 q.2) :=
        testFun_continuous hφt hφc hφtc hφcc
      have h2 : Continuous (fun q : ℝ × ℝ ↦ ψ q.1 q.2) := by
        simp only [hψdef]; exact hφcont.add (by fun_prop)
      exact h1.sub h2.continuousOn
    have hstrict : ∀ q ∈ S, q ≠ ((t, c) : ℝ × ℝ) →
        u q.1 q.2 - ψ q.1 q.2 < u t c - ψ t c := by
      intro q hqS hqne
      have h := hmax (hSsub hqS)
      have hquad : 0 < (q.1 - t) ^ 2 + (q.2 - c) ^ 2 := by
        rcases eq_or_lt_of_le (sq_nonneg (q.1 - t)) with h1 | h1
        · rcases eq_or_lt_of_le (sq_nonneg (q.2 - c)) with h2 | h2
          · exfalso
            have e1 : q.1 = t := by nlinarith
            have e2 : q.2 = c := by nlinarith
            exact hqne (Prod.ext e1 e2)
          · linarith [sq_nonneg (q.1 - t)]
        · linarith [sq_nonneg (q.2 - c)]
      have hval : u q.1 q.2 - φ q.1 q.2 ≤ u t c - φ t c := h
      show u q.1 q.2 - ψ q.1 q.2 < u t c - ψ t c
      simp only [hψdef]
      have hz : (t - t) ^ 2 + (c - c) ^ 2 = 0 := by ring
      rw [hz]
      linarith
    -- a bound for `u − ψ` on the contact region
    obtain ⟨B, hB⟩ := hScomp.exists_bound_of_continuousOn hFcont
    have hB' : ∀ q ∈ S, |u q.1 q.2 - ψ q.1 q.2| ≤ B := by
      intro q hq
      have h := hB q hq
      rwa [Real.norm_eq_abs] at h
    have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB' _ hq₀S)
    -- the goal, as a continuous function of the contact point
    set Φ : ℝ × ℝ → ℝ := fun q ↦ ψt q.1 q.2 + H q.2 (u q.1 q.2) (ψc q.1 q.2) with hΦdef
    have hΦcont : ContinuousWithinAt Φ (parabolicBox t) ((t, c) : ℝ × ℝ) := by
      have h1 : ContinuousWithinAt (fun q : ℝ × ℝ ↦ u q.1 q.2) (parabolicBox t)
          ((t, c) : ℝ × ℝ) := hucont _ hq₀
      have hmapc : ContinuousWithinAt
          (fun q : ℝ × ℝ ↦ ((q.2, u q.1 q.2, ψc q.1 q.2) : ℝ × ℝ × ℝ))
          (parabolicBox t) ((t, c) : ℝ × ℝ) :=
        (continuous_snd.continuousWithinAt).prodMk
          (h1.prodMk (hψcc.continuousWithinAt))
      -- the only use of the Hamiltonian's continuity: at the contact point, whose cost
      -- coordinate `c` lies in `[0,1)`
      have hHc : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2.1 q.2.2)
          ((c, u t c, ψc t c) : ℝ × ℝ × ℝ) := hH c hc (u t c) (ψc t c)
      exact (hψtc.continuousWithinAt).add
        (ContinuousAt.comp_continuousWithinAt (g := fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2.1 q.2.2)
          (f := fun q : ℝ × ℝ ↦ ((q.2, u q.1 q.2, ψc q.1 q.2) : ℝ × ℝ × ℝ)) (x := (t, c))
          hHc hmapc)
    -- the penalised maximisers sit strictly before `T'`, and converge to the contact
    have hkey : ∀ η > 0, Φ ((t, c) : ℝ × ℝ) ≤ 0 + η := by
      intro η hη
      obtain ⟨ρ₀, hρ₀, hΦball⟩ := Metric.continuousWithinAt_iff.mp hΦcont η hη
      set ρ : ℝ := min (min ρ₀ (r / 4)) (min (t / 2) ((1 - c) / 2)) with hρdef
      have hρ : 0 < ρ :=
        lt_min (lt_min hρ₀ (by linarith))
          (lt_min (by linarith [ht.1]) (by linarith [hc.2]))
      have hρρ₀ : ρ ≤ ρ₀ := le_trans (min_le_left _ _) (min_le_left _ _)
      have hρr : ρ ≤ r / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
      have hρt : ρ ≤ t / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hρc : ρ ≤ (1 - c) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      -- points of `S` far from the contact lose by a definite amount
      set Kρ : Set (ℝ × ℝ) := S \ Metric.ball ((t, c) : ℝ × ℝ) ρ with hKdef
      have hKcomp : IsCompact Kρ :=
        hScomp.diff Metric.isOpen_ball
      have hgap : ∃ μ > 0, ∀ q ∈ Kρ,
          u q.1 q.2 - ψ q.1 q.2 ≤ u t c - ψ t c - μ := by
        rcases Kρ.eq_empty_or_nonempty with hempty | hne
        · exact ⟨1, one_pos, fun q hq ↦ absurd (hempty ▸ hq) (by simp)⟩
        · obtain ⟨p, hpK, hpmax⟩ := hKcomp.exists_isMaxOn hne (hFcont.mono (fun q hq ↦ hq.1))
          have hpne : p ≠ ((t, c) : ℝ × ℝ) := by
            intro hcon
            exact hpK.2 (by rw [hcon]; exact Metric.mem_ball_self hρ)
          have hlt' := hstrict p hpK.1 hpne
          refine ⟨u t c - ψ t c - (u p.1 p.2 - ψ p.1 p.2), by linarith, fun q hq ↦ ?_⟩
          have h : u q.1 q.2 - ψ q.1 q.2 ≤ u p.1 p.2 - ψ p.1 p.2 := hpmax hq
          linarith
      obtain ⟨μ, hμ, hgap'⟩ := hgap
      -- the reference point `(t − δ, c)` recovers the contact value as `δ → 0`
      obtain ⟨δ₁, hδ₁, hb⟩ :=
        Metric.continuousWithinAt_iff.mp (hFcont _ hq₀S) (min μ 1) (lt_min hμ one_pos)
      set δ : ℝ := min (min (δ₁ / 2) (1 / 2)) (min (r / 8) (t / 2)) with hδdef
      have hδ : 0 < δ :=
        lt_min (lt_min (by linarith) (by norm_num))
          (lt_min (by linarith) (by linarith [ht.1]))
      have hδle₁ : δ ≤ δ₁ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      have hδ1 : δ ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
      have hδr : δ ≤ r / 8 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hδt : δ ≤ t / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      -- the reference point lies in `S` and nearly attains the contact value
      have hrefS : ((t - δ, c) : ℝ × ℝ) ∈ S := by
        refine ⟨⟨⟨by linarith, by linarith⟩, ⟨hc.1, hc.2.le⟩⟩, ?_⟩
        rw [Metric.mem_closedBall, Prod.dist_eq]
        refine max_le ?_ ?_
        · rw [Real.dist_eq, abs_le]; constructor <;> linarith
        · simp; linarith
      have hrefd : dist ((t - δ, c) : ℝ × ℝ) ((t, c) : ℝ × ℝ) < δ₁ := by
        rw [Prod.dist_eq]
        refine max_lt ?_ ?_
        · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
        · simp; linarith
      have href : u t c - ψ t c - min μ 1 < u (t - δ) c - ψ (t - δ) c := by
        have h := hb hrefS hrefd
        rw [Real.dist_eq, abs_lt] at h
        linarith [h.1]
      have hrefμ : u t c - ψ t c - μ < u (t - δ) c - ψ (t - δ) c := by
        have := min_le_left μ 1
        linarith
      have href1 : u t c - ψ t c - 1 < u (t - δ) c - ψ (t - δ) c := by
        have := min_le_right μ 1
        linarith
      -- the penalised test function
      set A : ℝ := (2 * B + 1) / δ ^ 3 with hAdef
      have hA : 0 < A := by rw [hAdef]; positivity
      set χ : ℝ → ℝ → ℝ := fun s x ↦ ψ s x + A * posPartSq (s - (t - δ)) with hχdef
      set χt : ℝ → ℝ → ℝ := fun s x ↦ ψt s x + A * (2 * max (s - (t - δ)) 0) with hχtdef
      have hχtd : ∀ a y : ℝ, HasDerivAt (fun σ ↦ χ σ y) (χt a y) a := fun a y ↦
        (hψtd a y).add (hasDerivAt_penalty A (t - δ) a)
      have hχcd : ∀ a y : ℝ, HasDerivAt (fun σ ↦ χ a σ) (ψc a y) y := fun a y ↦
        (hψcd a y).add_const _
      have hχtc : Continuous (fun q : ℝ × ℝ ↦ χt q.1 q.2) := by
        simp only [hχtdef]
        exact hψtc.add (by fun_prop)
      have hχcont : Continuous (fun q : ℝ × ℝ ↦ A * posPartSq (q.1 - (t - δ))) := by
        have hpp : Continuous posPartSq := by
          have h : ∀ x : ℝ, ContinuousAt posPartSq x := fun x ↦
            (hasDerivAt_posPartSq x).continuousAt
          exact continuous_iff_continuousAt.mpr h
        exact (hpp.comp (continuous_fst.sub continuous_const)).const_mul A
      -- the perturbed maximiser
      have hFχcont : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - χ q.1 q.2) S := by
        have : (fun q : ℝ × ℝ ↦ u q.1 q.2 - χ q.1 q.2)
            = fun q : ℝ × ℝ ↦ (u q.1 q.2 - ψ q.1 q.2) - A * posPartSq (q.1 - (t - δ)) := by
          funext q; simp only [hχdef]; ring
        rw [this]
        exact hFcont.sub hχcont.continuousOn
      obtain ⟨p, hpS, hpmax⟩ :=
        hScomp.exists_isMaxOn ⟨_, hq₀S⟩ hFχcont
      have hpge : u (t - δ) c - χ (t - δ) c ≤ u p.1 p.2 - χ p.1 p.2 := hpmax hrefS
      have hχref : χ (t - δ) c = ψ (t - δ) c := by
        simp only [hχdef]
        rw [posPartSq_eq_zero (by linarith : (t - δ) - (t - δ) ≤ 0)]
        ring
      have hpen0 : 0 ≤ A * posPartSq (p.1 - (t - δ)) :=
        mul_nonneg hA.le (posPartSq_nonneg _)
      have hpψ : u p.1 p.2 - χ p.1 p.2
          = (u p.1 p.2 - ψ p.1 p.2) - A * posPartSq (p.1 - (t - δ)) := by
        simp only [hχdef]; ring
      -- the penalty is bounded, hence the maximiser is strictly before `t`
      have hBp := abs_le.mp (hB' p hpS)
      have hB0' := abs_le.mp (hB' _ hq₀S)
      have hpenle : A * posPartSq (p.1 - (t - δ)) ≤ 2 * B + 1 := by
        rw [hχref] at hpge
        rw [hpψ] at hpge
        linarith [hBp.2, hB0'.1]
      have hppos : posPartSq (p.1 - (t - δ)) ≤ δ ^ 3 := by
        rw [hAdef] at hpenle
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ) < δ ^ 3)] at hpenle
        nlinarith [posPartSq_nonneg (p.1 - (t - δ))]
      have hpt : p.1 < t := by
        rcases le_or_gt (p.1 - (t - δ)) 0 with h | h
        · linarith
        · rw [posPartSq_ge h.le] at hppos
          have hlt : (p.1 - (t - δ)) ^ 2 < δ ^ 2 := by nlinarith [sq_nonneg δ]
          have hlt2 : p.1 - (t - δ) < δ := by nlinarith
          linarith
      -- the maximiser is close to the contact point
      have hpclose : dist p ((t, c) : ℝ × ℝ) < ρ := by
        by_contra hcon
        push Not at hcon
        have hpK : p ∈ Kρ := ⟨hpS, by simpa [Metric.mem_ball] using hcon⟩
        have h1 := hgap' p hpK
        rw [hχref] at hpge
        rw [hpψ] at hpge
        linarith
      have hpdist := max_lt_iff.mp (by rwa [Prod.dist_eq] at hpclose)
      rw [Real.dist_eq] at hpdist
      have hp1 := abs_lt.mp hpdist.1
      have hp2 := abs_lt.mp hpdist.2
      -- the interior case applies at the maximiser
      have hpineq : χt p.1 p.2 + H p.2 (u p.1 p.2) (ψc p.1 p.2) ≤ 0 := by
        refine hinterior χ χt ψc p.1 p.2 ⟨by linarith [hp1.1], by linarith⟩ hpt
          ⟨hpS.1.2.1, by linarith [hp2.2]⟩ hχtd hχcd hχtc hψcc ⟨r / 4, by linarith, ?_⟩
        intro q hq
        refine hpmax ⟨hq.1, ?_⟩
        rw [Metric.mem_closedBall]
        have hqp : dist q p < r / 4 := hq.2
        have := dist_triangle q p ((t, c) : ℝ × ℝ)
        linarith
      have hpenderiv : 0 ≤ A * (2 * max (p.1 - (t - δ)) 0) := penalty_deriv_nonneg hA.le
      have hΦp : Φ p ≤ 0 := by
        have hχtval : χt p.1 p.2 = ψt p.1 p.2 + A * (2 * max (p.1 - (t - δ)) 0) := rfl
        rw [hχtval] at hpineq
        show ψt p.1 p.2 + H p.2 (u p.1 p.2) (ψc p.1 p.2) ≤ 0
        linarith
      -- and `Φ` barely moved
      have hclose := hΦball hpS.1 (lt_of_lt_of_le hpclose hρρ₀)
      rw [Real.dist_eq, abs_lt] at hclose
      linarith [hclose.2]
    -- conclude
    have hfinal : Φ ((t, c) : ℝ × ℝ) ≤ 0 := le_of_forall_pos_le_add hkey
    have h1 : ψt t c = φt t c := by simp only [hψtdef]; ring
    have h2 : ψc t c = φc t c := by simp only [hψcdef]; ring
    have hΦval : Φ ((t, c) : ℝ × ℝ) = φt t c + H c (u t c) (φc t c) := by
      show ψt t c + H c (u t c) (ψc t c) = φt t c + H c (u t c) (φc t c)
      rw [h1, h2]
    linarith [hΦval ▸ hfinal]

/-- **Restriction to a shorter horizon, supersolutions.**  The mirror of
`isViscositySubsolutionLoc_restrict_local`, by reflection duality. -/
theorem isViscositySupersolutionLoc_restrict_local {H : ℝ → ℝ → ℝ → ℝ} {T T' : ℝ}
    {v : ℝ → ℝ → ℝ} (hT' : 0 ≤ T') (hTT' : T' ≤ T)
    (hH : ∀ c ∈ Ico (0:ℝ) 1, ∀ z p : ℝ,
      ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2.1 q.2.2) (c, z, p))
    (hvcont : ContinuousOn (fun q : ℝ × ℝ ↦ v q.1 q.2) (parabolicBox T'))
    (hsuper : IsViscositySupersolutionLoc H T v) :
    IsViscositySupersolutionLoc H T' v := by
  rw [isViscositySupersolutionLoc_iff_neg] at hsuper ⊢
  exact isViscositySubsolutionLoc_restrict_local hT' hTT' (continuousAt_reflect_of_Ico hH)
    hvcont.neg hsuper

/-- **Restriction to a shorter horizon, local solutions.** -/
theorem isViscositySolutionLoc_restrict_local {H : ℝ → ℝ → ℝ → ℝ} {T T' : ℝ}
    {u : ℝ → ℝ → ℝ} (hT' : 0 ≤ T') (hTT' : T' ≤ T)
    (hH : ∀ c ∈ Ico (0:ℝ) 1, ∀ z p : ℝ,
      ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2.1 q.2.2) (c, z, p))
    (hucont : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (parabolicBox T'))
    (hsol : IsViscositySolutionLoc H T u) :
    IsViscositySolutionLoc H T' u :=
  ⟨isViscositySubsolutionLoc_restrict_local hT' hTT' hH hucont hsol.1,
    isViscositySupersolutionLoc_restrict_local hT' hTT' hH hucont hsol.2⟩

/-- **Restriction to a shorter horizon, box-touching solutions.**  A bounded viscosity
solution on `[0,T]` (global-box touching) that is continuous on `[0,T'] × [0,1]` is a
viscosity solution on `[0,T']`, for `H` continuous at every point with cost in `[0,1)`.

Boundedness converts box touching into local touching (`isViscositySolutionLoc_of_bounded`),
the local notion restricts (`isViscositySolutionLoc_restrict_local`), and local touching
implies box touching (`IsViscositySolutionLoc.isViscositySolution`). -/
theorem isViscositySolution_restrict_local {H : ℝ → ℝ → ℝ → ℝ} {T T' : ℝ}
    {u : ℝ → ℝ → ℝ} (hT' : 0 ≤ T') (hTT' : T' ≤ T)
    (hH : ∀ c ∈ Ico (0:ℝ) 1, ∀ z p : ℝ,
      ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2.1 q.2.2) (c, z, p))
    (hucont : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (parabolicBox T'))
    (B : ℝ) (hbdd : ∀ q ∈ parabolicBox T, |u q.1 q.2| ≤ B)
    (hsol : IsViscositySolution H T u) :
    IsViscositySolution H T' u :=
  (isViscositySolutionLoc_restrict_local hT' hTT' hH hucont
    (isViscositySolutionLoc_of_bounded B hbdd hsol)).isViscositySolution

end RestrictLocal

end MobiusPricingGames.Foundations
