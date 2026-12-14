/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.Viscosity.Basic
import MobiusPricingGames.Foundations.Viscosity.TestFunction

/-!
# The two touching conventions agree; the slope window; monotonicity
-/

namespace MobiusPricingGames.Foundations

open Set Filter Topology

/-! ### The local and global touching conventions agree on bounded functions -/

section Localisation

/-- Derivative data of the localising quartic `λ(|q − p|²)²`. -/
private theorem hasDerivAt_quartic_fst (lam t c x : ℝ) (s : ℝ) :
    HasDerivAt (fun σ : ℝ ↦ lam * ((σ - t) ^ 2 + (x - c) ^ 2) ^ 2)
      (lam * (4 * ((s - t) ^ 2 + (x - c) ^ 2) * (s - t))) s := by
  have h0 : HasDerivAt (fun σ : ℝ ↦ (σ - t) ^ 2 + (x - c) ^ 2) (2 * (s - t)) s := by
    simpa using (hasDerivAt_sq_sub t s).add_const ((x - c) ^ 2)
  have h1 : HasDerivAt (fun σ : ℝ ↦ ((σ - t) ^ 2 + (x - c) ^ 2)
      * ((σ - t) ^ 2 + (x - c) ^ 2))
      (2 * (s - t) * ((s - t) ^ 2 + (x - c) ^ 2)
        + ((s - t) ^ 2 + (x - c) ^ 2) * (2 * (s - t))) s := h0.fun_mul h0
  have hfun : (fun σ : ℝ ↦ lam * ((σ - t) ^ 2 + (x - c) ^ 2) ^ 2)
      = fun σ : ℝ ↦ lam * (((σ - t) ^ 2 + (x - c) ^ 2) * ((σ - t) ^ 2 + (x - c) ^ 2)) := by
    funext σ; ring
  rw [hfun]
  have h2 := h1.const_mul lam
  have hval : lam * (2 * (s - t) * ((s - t) ^ 2 + (x - c) ^ 2)
      + ((s - t) ^ 2 + (x - c) ^ 2) * (2 * (s - t)))
      = lam * (4 * ((s - t) ^ 2 + (x - c) ^ 2) * (s - t)) := by ring
  rw [hval] at h2
  exact h2

private theorem hasDerivAt_quartic_snd (lam t c s : ℝ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ lam * ((s - t) ^ 2 + (y - c) ^ 2) ^ 2)
      (lam * (4 * ((s - t) ^ 2 + (x - c) ^ 2) * (x - c))) x := by
  have h0 : HasDerivAt (fun y : ℝ ↦ (s - t) ^ 2 + (y - c) ^ 2) (2 * (x - c)) x := by
    simpa using (hasDerivAt_sq_sub c x).const_add ((s - t) ^ 2)
  have h1 : HasDerivAt (fun y : ℝ ↦ ((s - t) ^ 2 + (y - c) ^ 2)
      * ((s - t) ^ 2 + (y - c) ^ 2))
      (2 * (x - c) * ((s - t) ^ 2 + (x - c) ^ 2)
        + ((s - t) ^ 2 + (x - c) ^ 2) * (2 * (x - c))) x := h0.fun_mul h0
  have hfun : (fun y : ℝ ↦ lam * ((s - t) ^ 2 + (y - c) ^ 2) ^ 2)
      = fun y : ℝ ↦ lam * (((s - t) ^ 2 + (y - c) ^ 2) * ((s - t) ^ 2 + (y - c) ^ 2)) := by
    funext y; ring
  rw [hfun]
  have h2 := h1.const_mul lam
  have hval : lam * (2 * (x - c) * ((s - t) ^ 2 + (x - c) ^ 2)
      + ((s - t) ^ 2 + (x - c) ^ 2) * (2 * (x - c)))
      = lam * (4 * ((s - t) ^ 2 + (x - c) ^ 2) * (x - c)) := by ring
  rw [hval] at h2
  exact h2

/-- Outside a sup-ball of radius `r` the quartic is at least `λr⁴`. -/
private theorem quartic_ge {p q : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hq : q ∉ Metric.ball p r) :
    r ^ 4 ≤ ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) ^ 2 := by
  rw [Metric.mem_ball, not_lt, Prod.dist_eq] at hq
  have h := le_max_iff.mp hq
  have hsq : r ^ 2 ≤ (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 := by
    rcases h with h | h
    · rw [Real.dist_eq] at h
      nlinarith [sq_abs (q.1 - p.1), sq_nonneg (q.2 - p.2), abs_nonneg (q.1 - p.1)]
    · rw [Real.dist_eq] at h
      nlinarith [sq_abs (q.2 - p.2), sq_nonneg (q.1 - p.1), abs_nonneg (q.2 - p.2)]
  nlinarith [sq_nonneg r, sq_nonneg ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2)]

/-- **The two touching conventions agree (subsolutions).**  A bounded viscosity
subsolution in the box-touching sense is one in the standard local-touching sense.

Localisation by the smooth quartic `λ(|q−p|²)²`: it vanishes to second order at the
touching point, so the derivative data is unchanged, and for `λ` large it drags the
function down outside the ball, turning the local maximum into a global one. -/
theorem isViscositySubsolutionLoc_of_bounded {H : ℝ → ℝ → ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (B : ℝ) (hbdd : ∀ q ∈ parabolicBox T, |u q.1 q.2| ≤ B)
    (h : IsViscositySubsolution H T u) : IsViscositySubsolutionLoc H T u := by
  intro φ φt φc t c ht hc hφt hφc hφtc hφcc hmaxloc
  obtain ⟨r, hr, hmax1⟩ := hmaxloc
  have hpQ : ((t, c) : ℝ × ℝ) ∈ parabolicBox T :=
    ⟨⟨ht.1.le, ht.2⟩, ⟨hc.1, hc.2.le⟩⟩
  have hφcont : Continuous (fun q : ℝ × ℝ ↦ φ q.1 q.2) :=
    testFun_continuous hφt hφc hφtc hφcc
  obtain ⟨Cφ, hCφ⟩ := (isCompact_parabolicBox T).exists_bound_of_continuousOn
    hφcont.continuousOn
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hbdd _ hpQ)
  have hCφ0 : 0 ≤ Cφ := le_trans (norm_nonneg _) (hCφ _ hpQ)
  have hr4 : (0:ℝ) < r ^ 4 := by positivity
  set lam : ℝ := (2 * B + 2 * Cφ + 1) / r ^ 4 with hlamdef
  have hlam : 0 < lam := by rw [hlamdef]; positivity
  have hlamr : lam * r ^ 4 = 2 * B + 2 * Cφ + 1 := by
    rw [hlamdef]; field_simp
  set ψ : ℝ → ℝ → ℝ := fun s x ↦ φ s x + lam * ((s - t) ^ 2 + (x - c) ^ 2) ^ 2 with hψdef
  set ψt : ℝ → ℝ → ℝ := fun s x ↦
    φt s x + lam * (4 * ((s - t) ^ 2 + (x - c) ^ 2) * (s - t)) with hψtdef
  set ψc : ℝ → ℝ → ℝ := fun s x ↦
    φc s x + lam * (4 * ((s - t) ^ 2 + (x - c) ^ 2) * (x - c)) with hψcdef
  have hψt : ∀ s x : ℝ, HasDerivAt (fun σ ↦ ψ σ x) (ψt s x) s :=
    fun s x ↦ (hφt s x).add (hasDerivAt_quartic_fst lam t c x s)
  have hψc : ∀ s x : ℝ, HasDerivAt (fun y ↦ ψ s y) (ψc s x) x :=
    fun s x ↦ (hφc s x).add (hasDerivAt_quartic_snd lam t c s x)
  have hψtc : Continuous (fun q : ℝ × ℝ ↦ ψt q.1 q.2) := by
    simp only [hψtdef]; exact hφtc.add (by fun_prop)
  have hψcc : Continuous (fun q : ℝ × ℝ ↦ ψc q.1 q.2) := by
    simp only [hψcdef]; exact hφcc.add (by fun_prop)
  have hψat : ψt t c = φt t c := by simp [hψtdef]
  have hψac : ψc t c = φc t c := by simp [hψcdef]
  have hψvalat : ψ t c = φ t c := by simp [hψdef]
  -- the localised test function has a *global* maximum on the box
  have hmaxglob : IsMaxOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - ψ q.1 q.2) (parabolicBox T) (t, c) := by
    intro q hq
    show u q.1 q.2 - ψ q.1 q.2 ≤ u t c - ψ t c
    rw [hψvalat]
    rcases lt_or_ge (dist q ((t, c) : ℝ × ℝ)) r with hin | hout
    · have hball : q ∈ parabolicBox T ∩ Metric.ball ((t, c) : ℝ × ℝ) r :=
        ⟨hq, Metric.mem_ball.mpr hin⟩
      have h1 : u q.1 q.2 - φ q.1 q.2 ≤ u t c - φ t c := hmax1 hball
      have h2 : 0 ≤ lam * ((q.1 - t) ^ 2 + (q.2 - c) ^ 2) ^ 2 := by positivity
      simp only [hψdef]
      linarith
    · have hnb : q ∉ Metric.ball ((t, c) : ℝ × ℝ) r := by
        rw [Metric.mem_ball]; exact not_lt.mpr hout
      have hq4 : r ^ 4 ≤ ((q.1 - t) ^ 2 + (q.2 - c) ^ 2) ^ 2 :=
        quartic_ge hr hnb
      have hu1 := abs_le.mp (hbdd q hq)
      have hu2 := abs_le.mp (hbdd _ hpQ)
      have hφ1 := hCφ q hq
      have hφ2 := hCφ _ hpQ
      rw [Real.norm_eq_abs] at hφ1 hφ2
      have hφ1' := abs_le.mp hφ1
      have hφ2' := abs_le.mp hφ2
      have hbig : 2 * B + 2 * Cφ + 1 ≤ lam * ((q.1 - t) ^ 2 + (q.2 - c) ^ 2) ^ 2 := by
        rw [← hlamr]
        exact mul_le_mul_of_nonneg_left hq4 hlam.le
      simp only [hψdef]
      linarith
  have h' := h ψ ψt ψc t c ht hc hψt hψc hψtc hψcc hmaxglob
  rw [hψat, hψac] at h'
  exact h'

/-- **The two touching conventions agree (supersolutions).** -/
theorem isViscositySupersolutionLoc_of_bounded {H : ℝ → ℝ → ℝ → ℝ} {T : ℝ}
    {v : ℝ → ℝ → ℝ} (B : ℝ) (hbdd : ∀ q ∈ parabolicBox T, |v q.1 q.2| ≤ B)
    (h : IsViscositySupersolution H T v) : IsViscositySupersolutionLoc H T v := by
  intro φ φt φc t c ht hc hφt hφc hφtc hφcc hminloc
  obtain ⟨r, hr, hmin1⟩ := hminloc
  have hpQ : ((t, c) : ℝ × ℝ) ∈ parabolicBox T :=
    ⟨⟨ht.1.le, ht.2⟩, ⟨hc.1, hc.2.le⟩⟩
  have hφcont : Continuous (fun q : ℝ × ℝ ↦ φ q.1 q.2) :=
    testFun_continuous hφt hφc hφtc hφcc
  obtain ⟨Cφ, hCφ⟩ := (isCompact_parabolicBox T).exists_bound_of_continuousOn
    hφcont.continuousOn
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hbdd _ hpQ)
  have hCφ0 : 0 ≤ Cφ := le_trans (norm_nonneg _) (hCφ _ hpQ)
  have hr4 : (0:ℝ) < r ^ 4 := by positivity
  set lam : ℝ := -((2 * B + 2 * Cφ + 1) / r ^ 4) with hlamdef
  have hlam : lam < 0 := by rw [hlamdef]; simp; positivity
  have hlamr : lam * r ^ 4 = -(2 * B + 2 * Cφ + 1) := by
    rw [hlamdef]; field_simp
  set ψ : ℝ → ℝ → ℝ := fun s x ↦ φ s x + lam * ((s - t) ^ 2 + (x - c) ^ 2) ^ 2 with hψdef
  set ψt : ℝ → ℝ → ℝ := fun s x ↦
    φt s x + lam * (4 * ((s - t) ^ 2 + (x - c) ^ 2) * (s - t)) with hψtdef
  set ψc : ℝ → ℝ → ℝ := fun s x ↦
    φc s x + lam * (4 * ((s - t) ^ 2 + (x - c) ^ 2) * (x - c)) with hψcdef
  have hψt : ∀ s x : ℝ, HasDerivAt (fun σ ↦ ψ σ x) (ψt s x) s :=
    fun s x ↦ (hφt s x).add (hasDerivAt_quartic_fst lam t c x s)
  have hψc : ∀ s x : ℝ, HasDerivAt (fun y ↦ ψ s y) (ψc s x) x :=
    fun s x ↦ (hφc s x).add (hasDerivAt_quartic_snd lam t c s x)
  have hψtc : Continuous (fun q : ℝ × ℝ ↦ ψt q.1 q.2) := by
    simp only [hψtdef]; exact hφtc.add (by fun_prop)
  have hψcc : Continuous (fun q : ℝ × ℝ ↦ ψc q.1 q.2) := by
    simp only [hψcdef]; exact hφcc.add (by fun_prop)
  have hψat : ψt t c = φt t c := by simp [hψtdef]
  have hψac : ψc t c = φc t c := by simp [hψcdef]
  have hψvalat : ψ t c = φ t c := by simp [hψdef]
  have hminglob : IsMinOn (fun q : ℝ × ℝ ↦ v q.1 q.2 - ψ q.1 q.2) (parabolicBox T) (t, c) := by
    intro q hq
    show v t c - ψ t c ≤ v q.1 q.2 - ψ q.1 q.2
    rw [hψvalat]
    rcases lt_or_ge (dist q ((t, c) : ℝ × ℝ)) r with hin | hout
    · have hball : q ∈ parabolicBox T ∩ Metric.ball ((t, c) : ℝ × ℝ) r :=
        ⟨hq, Metric.mem_ball.mpr hin⟩
      have h1 : v t c - φ t c ≤ v q.1 q.2 - φ q.1 q.2 := hmin1 hball
      have h2 : lam * ((q.1 - t) ^ 2 + (q.2 - c) ^ 2) ^ 2 ≤ 0 := by
        have : 0 ≤ ((q.1 - t) ^ 2 + (q.2 - c) ^ 2) ^ 2 := by positivity
        nlinarith
      simp only [hψdef]
      linarith
    · have hnb : q ∉ Metric.ball ((t, c) : ℝ × ℝ) r := by
        rw [Metric.mem_ball]; exact not_lt.mpr hout
      have hq4 : r ^ 4 ≤ ((q.1 - t) ^ 2 + (q.2 - c) ^ 2) ^ 2 :=
        quartic_ge hr hnb
      have hu1 := abs_le.mp (hbdd q hq)
      have hu2 := abs_le.mp (hbdd _ hpQ)
      have hφ1 := hCφ q hq
      have hφ2 := hCφ _ hpQ
      rw [Real.norm_eq_abs] at hφ1 hφ2
      have hφ1' := abs_le.mp hφ1
      have hφ2' := abs_le.mp hφ2
      have hbig : lam * ((q.1 - t) ^ 2 + (q.2 - c) ^ 2) ^ 2 ≤ -(2 * B + 2 * Cφ + 1) := by
        rw [← hlamr]
        exact mul_le_mul_of_nonpos_left hq4 hlam.le
      simp only [hψdef]
      linarith
  have h' := h ψ ψt ψc t c ht hc hψt hψc hψtc hψcc hminglob
  rw [hψat, hψac] at h'
  exact h'

/-- **The two solution notions agree on bounded functions.** -/
theorem isViscositySolutionLoc_of_bounded {H : ℝ → ℝ → ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (B : ℝ) (hbdd : ∀ q ∈ parabolicBox T, |u q.1 q.2| ≤ B)
    (h : IsViscositySolution H T u) : IsViscositySolutionLoc H T u :=
  ⟨isViscositySubsolutionLoc_of_bounded B hbdd h.1,
    isViscositySupersolutionLoc_of_bounded B hbdd h.2⟩

end Localisation

/-! ### The envelope hypothesis is the slope window, integrated -/

/-! ### The solution inherits the slope window -/

/-! ### The truncation is inactive, so the equation is the real one -/

/-! ### Strict monotonicity and nonnegative markup -/

/-! ### The capstone: the window, the true equation, monotonicity -/

/-! ### The constructed solution, under its one regularity input -/

end MobiusPricingGames.Foundations
