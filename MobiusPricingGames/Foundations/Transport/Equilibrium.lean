/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.Duopoly.Basic

/-!
# Non-uniform-cost symmetric equilibrium
-/

namespace MobiusPricingGames.Foundations

open Filter Set MeasureTheory Topology

/-- The symmetric-equilibrium pricing rule for a winning-probability weight
`A`: cost plus the informational markup `(∫ s in c..1, A s) / A c`. -/
noncomputable def generalEquilibrium (A : ℝ → ℝ) (c : ℝ) : ℝ :=
  c + (∫ s in c..(1 : ℝ), A s) / A c

/-- The slope of `generalEquilibrium A` at a cost where `A' = -B`; see
`generalEquilibrium_hasDerivAt`. -/
noncomputable def generalEquilibriumSlope (A B : ℝ → ℝ) (c : ℝ) : ℝ :=
  B c * (∫ s in c..(1 : ℝ), A s) / A c ^ 2

/-- The equilibrium formula automatically extends to the boundary with value
`1`: the markup integral vanishes at `c = 1`. -/
@[simp] theorem generalEquilibrium_at_one (A : ℝ → ℝ) :
    generalEquilibrium A 1 = 1 := by
  rw [generalEquilibrium, intervalIntegral.integral_same, zero_div, add_zero]

/-- FTC derivative of the equilibrium formula.  `B c` is the negative of the
derivative of `A` at `c`; the slope is the one appearing in
`EquilibriumIdentity`. -/
theorem generalEquilibrium_hasDerivAt (A B : ℝ → ℝ) {c : ℝ}
    (hA : Continuous A) (hAc : A c ≠ 0) (hB : HasDerivAt A (-B c) c) :
    HasDerivAt (generalEquilibrium A) (generalEquilibriumSlope A B c) c := by
  have hI : HasDerivAt (fun u ↦ ∫ s in u..(1 : ℝ), A s) (-A c) c := by
    have h1 : HasDerivAt (fun u ↦ ∫ s in (1 : ℝ)..u, A s) (A c) c :=
      (hA.integral_hasStrictDerivAt 1 c).hasDerivAt
    simpa only [intervalIntegral.integral_symm (1 : ℝ)] using h1.fun_neg
  have hQ : HasDerivAt (fun u ↦ (∫ s in u..(1 : ℝ), A s) / A u)
      ((-A c * A c - (∫ s in c..(1 : ℝ), A s) * -B c) / A c ^ 2) c :=
    hI.fun_div hB hAc
  have hsum := (hasDerivAt_id c).fun_add hQ
  have heq : 1 + (-A c * A c - (∫ s in c..(1 : ℝ), A s) * -B c) / A c ^ 2 =
      generalEquilibriumSlope A B c := by
    rw [generalEquilibriumSlope]
    field_simp
    ring
  rw [heq] at hsum
  exact hsum

/-- The explicit formula satisfies the first-order equilibrium identity,
`A c * β*' c = B c * (β* c - c)`, with the slope from
`generalEquilibrium_hasDerivAt`. -/
theorem generalEquilibrium_identity (A B : ℝ → ℝ) {c : ℝ} (hAc : A c ≠ 0) :
    EquilibriumIdentity (A c) (B c) (generalEquilibrium A c)
      (generalEquilibriumSlope A B c) c := by
  rw [EquilibriumIdentity, generalEquilibrium, generalEquilibriumSlope]
  field_simp
  ring

/-- The equilibrium markup is nonnegative wherever the weight is positive at
the cost and nonnegative above it. -/
theorem le_generalEquilibrium {A : ℝ → ℝ} {c : ℝ} (hc : c ≤ 1)
    (hAc : 0 < A c) (hAnn : ∀ s ∈ Icc c 1, 0 ≤ A s) :
    c ≤ generalEquilibrium A c := by
  have hI : 0 ≤ ∫ s in c..(1 : ℝ), A s := intervalIntegral.integral_nonneg hc hAnn
  have := div_nonneg hI hAc.le
  rw [generalEquilibrium]
  linarith

/-- Closed form for the boundary-weight integral, real-power version. -/
theorem integral_one_sub_rpow {p : ℝ} (hp : 0 ≤ p) (c : ℝ) :
    ∫ s in c..(1 : ℝ), (1 - s) ^ p = (1 - c) ^ (p + 1) / (p + 1) := by
  have hp1 : (0 : ℝ) < p + 1 := by linarith
  have hF : ∀ x ∈ uIcc c (1 : ℝ),
      HasDerivAt (fun s : ℝ ↦ -((1 - s) ^ (p + 1) / (p + 1))) ((1 - x) ^ p) x := by
    intro x _
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (p + 1))
        (-1 * (p + 1) * (1 - x) ^ (p + 1 - 1)) x :=
      ((hasDerivAt_id x).const_sub 1).rpow_const (Or.inr (by linarith))
    have h2 := (h1.div_const (p + 1)).fun_neg
    have heq : -(-1 * (p + 1) * (1 - x) ^ (p + 1 - 1) / (p + 1)) = (1 - x) ^ p := by
      rw [add_sub_cancel_right]
      field_simp
    rwa [heq] at h2
  have hcont : Continuous fun s : ℝ ↦ (1 - s) ^ p :=
    (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable c 1)]
  rw [sub_self, Real.zero_rpow hp1.ne']
  ring

/-- Quantitative markup bound from the density bounds: if
`fm * (1-s)^p ≤ A s ≤ fp * (1-s)^p` on `[0,1]`, then the markup at
`c ∈ [0,1)` is at most `fp/fm * (1-c)/(p+1)`. -/
theorem generalEquilibrium_sub_le {A : ℝ → ℝ} {fm fp p : ℝ}
    (hfm : 0 < fm) (hp : 0 ≤ p)
    (hAcont : ContinuousOn A (Icc 0 1))
    (hlow : ∀ s ∈ Icc (0 : ℝ) 1, fm * (1 - s) ^ p ≤ A s)
    (hup : ∀ s ∈ Icc (0 : ℝ) 1, A s ≤ fp * (1 - s) ^ p)
    {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) :
    generalEquilibrium A c - c ≤ fp / fm * (1 - c) / (p + 1) := by
  have hc1 : c ≤ 1 := hc.2.le
  have h1c : 0 < 1 - c := by linarith [hc.2]
  have hp1 : (0 : ℝ) < p + 1 := by linarith
  have hpowc : 0 < (1 - c) ^ p := Real.rpow_pos_of_pos h1c p
  have hpowc1 : 0 < (1 - c) ^ (p + 1) := Real.rpow_pos_of_pos h1c (p + 1)
  have hlowc : fm * (1 - c) ^ p ≤ A c := hlow c ⟨hc.1, hc1⟩
  have hfp : 0 < fp := by
    have h0 := (hlow 0 (left_mem_Icc.mpr zero_le_one)).trans
      (hup 0 (left_mem_Icc.mpr zero_le_one))
    have : fm ≤ fp := by simpa [Real.one_rpow] using h0
    linarith
  have hint : IntervalIntegrable A volume c 1 :=
    (hAcont.mono (Icc_subset_Icc hc.1 le_rfl)).intervalIntegrable_of_Icc hc1
  have hcontp : Continuous fun s : ℝ ↦ fp * (1 - s) ^ p :=
    continuous_const.mul
      ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hp)
  have hIle : (∫ s in c..(1 : ℝ), A s) ≤ ∫ s in c..(1 : ℝ), fp * (1 - s) ^ p :=
    intervalIntegral.integral_mono_on hc1 hint (hcontp.intervalIntegrable c 1)
      fun x hx ↦ hup x (Icc_subset_Icc hc.1 le_rfl hx)
  have hIval : (∫ s in c..(1 : ℝ), fp * (1 - s) ^ p) =
      fp * ((1 - c) ^ (p + 1) / (p + 1)) := by
    rw [intervalIntegral.integral_const_mul, integral_one_sub_rpow hp c]
  have key : (∫ s in c..(1 : ℝ), A s) / A c ≤
      fp * ((1 - c) ^ (p + 1) / (p + 1)) / (fm * (1 - c) ^ p) :=
    div_le_div₀ (mul_nonneg hfp.le (div_nonneg hpowc1.le hp1.le))
      (hIval ▸ hIle) (mul_pos hfm hpowc) hlowc
  have hval : fp * ((1 - c) ^ (p + 1) / (p + 1)) / (fm * (1 - c) ^ p) =
      fp / fm * (1 - c) / (p + 1) := by
    rw [Real.rpow_add_one h1c.ne' p]
    field_simp
  calc generalEquilibrium A c - c
      = (∫ s in c..(1 : ℝ), A s) / A c := by rw [generalEquilibrium]; ring
    _ ≤ fp * ((1 - c) ^ (p + 1) / (p + 1)) / (fm * (1 - c) ^ p) := key
    _ = fp / fm * (1 - c) / (p + 1) := hval

/-- Under the density bounds the equilibrium pricing rule is continuous
on all of `[0,1]`, including the degenerate boundary point `c = 1` where the
markup formula becomes `0/0`.  Continuity at `1` is by squeezing the markup
with `generalEquilibrium_sub_le`. -/
theorem generalEquilibrium_continuousOn {A : ℝ → ℝ} {fm fp p : ℝ}
    (hfm : 0 < fm) (hp : 0 ≤ p)
    (hAcont : ContinuousOn A (Icc 0 1))
    (hlow : ∀ s ∈ Icc (0 : ℝ) 1, fm * (1 - s) ^ p ≤ A s)
    (hup : ∀ s ∈ Icc (0 : ℝ) 1, A s ≤ fp * (1 - s) ^ p) :
    ContinuousOn (generalEquilibrium A) (Icc 0 1) := by
  have hAnn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ A s := by
    intro s hs
    have h1s : 0 ≤ 1 - s := by linarith [hs.2]
    exact (mul_nonneg hfm.le (Real.rpow_nonneg h1s p)).trans (hlow s hs)
  have hfp : 0 ≤ fp := by
    have h0 := (hAnn 0 (left_mem_Icc.mpr zero_le_one)).trans
      (hup 0 (left_mem_Icc.mpr zero_le_one))
    simpa [Real.one_rpow] using h0
  have hp1 : (0 : ℝ) < p + 1 := by linarith
  have hEnn : 0 ≤ fp / fm / (p + 1) := div_nonneg (div_nonneg hfp hfm.le) hp1.le
  -- the uniform squeeze `|β*(c) - 1| ≤ (1 + fp/fm/(p+1)) * (1-c)` on `[0,1]`
  have hbound : ∀ x ∈ Icc (0 : ℝ) 1,
      |generalEquilibrium A x - 1| ≤ (1 + fp / fm / (p + 1)) * (1 - x) := by
    intro x hx
    rcases hx.2.eq_or_lt with h1 | hxlt
    · subst h1
      simp
    · have h1x : 0 < 1 - x := by linarith
      have hAx : 0 < A x :=
        lt_of_lt_of_le (mul_pos hfm (Real.rpow_pos_of_pos h1x p)) (hlow x hx)
      have hlo : x ≤ generalEquilibrium A x :=
        le_generalEquilibrium hx.2 hAx fun s hs ↦ hAnn s ⟨hx.1.trans hs.1, hs.2⟩
      have hhi := generalEquilibrium_sub_le hfm hp hAcont hlow hup ⟨hx.1, hxlt⟩
      have hEeq : fp / fm * (1 - x) / (p + 1) = fp / fm / (p + 1) * (1 - x) := by
        ring
      rw [hEeq] at hhi
      have hE1x : 0 ≤ fp / fm / (p + 1) * (1 - x) := mul_nonneg hEnn h1x.le
      rw [abs_le]
      constructor
      · nlinarith [hlo, hE1x]
      · have h2 : generalEquilibrium A x - 1 ≤
            fp / fm / (p + 1) * (1 - x) - (1 - x) := by linarith [hhi]
        have h3 : fp / fm / (p + 1) * (1 - x) - (1 - x) ≤
            (1 + fp / fm / (p + 1)) * (1 - x) := by nlinarith [h1x.le, hE1x]
        linarith
  intro c hc
  rcases hc.2.eq_or_lt with h1 | hlt
  · -- boundary point: squeeze toward the exact value `1`
    subst h1
    have htend : Tendsto (fun x ↦ |generalEquilibrium A x - 1|)
        (𝓝[Icc (0 : ℝ) 1] 1) (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall fun x ↦ abs_nonneg _)
      · filter_upwards [self_mem_nhdsWithin] with x hx using hbound x hx
      · have hmaj : Tendsto (fun x : ℝ ↦ (1 + fp / fm / (p + 1)) * (1 - x))
            (𝓝 (1 : ℝ)) (𝓝 ((1 + fp / fm / (p + 1)) * (1 - 1))) :=
          Continuous.tendsto (by fun_prop) 1
        simpa using hmaj.mono_left nhdsWithin_le_nhds
    have key : Tendsto (generalEquilibrium A) (𝓝[Icc (0 : ℝ) 1] 1) (𝓝 1) := by
      rw [tendsto_iff_dist_tendsto_zero]
      simpa only [Real.dist_eq] using htend
    show Tendsto (generalEquilibrium A) (𝓝[Icc (0 : ℝ) 1] 1)
      (𝓝 (generalEquilibrium A 1))
    rw [generalEquilibrium_at_one]
    exact key
  · -- interior (and left-endpoint) points: quotient of continuous maps
    have hIcont : ContinuousOn (fun u ↦ ∫ s in u..(1 : ℝ), A s) (Icc 0 1) := by
      have hInt : IntegrableOn A (uIcc (0 : ℝ) 1) := by
        rw [uIcc_of_le zero_le_one]
        exact hAcont.integrableOn_Icc
      have := intervalIntegral.continuousOn_primitive_interval_left hInt
      rwa [uIcc_of_le zero_le_one] at this
    have h1c : 0 < 1 - c := by linarith
    have hAc : A c ≠ 0 :=
      (lt_of_lt_of_le (mul_pos hfm (Real.rpow_pos_of_pos h1c p)) (hlow c hc)).ne'
    have hdiv : ContinuousWithinAt (fun u ↦ (∫ s in u..(1 : ℝ), A s) / A u)
        (Icc 0 1) c :=
      (hIcont c hc).div (hAcont c hc) hAc
    exact continuousWithinAt_id.fun_add hdiv

section IncentiveCompatibility

/-!
### The equilibrium rule is an equilibrium

The results above characterise `β*` as the unique zero of the diagonal payoff
field, which is a *first-order* condition: it says that no infinitesimal change
of one's own price pays.  What follows upgrades this to the game-theoretic
statement, that no deviation pays at all.

The mimicking payoff of a firm with cost `c` that prices as if its cost were
`x` is `Π(x) = (β*(x) − c)·A(x)`: it wins with probability `A(x)` and collects
the markup `β*(x) − c`.  The equilibrium identity makes its derivative
collapse to `B(x)·(c − x)` — positive below one's own cost, negative above it —
so the truth is optimal.
-/

/-- **The mimicking payoff has derivative `B(x)(c − x)`.**

The two terms of the product rule are `β*′(x)A(x)` and `−(β*(x) − c)B(x)`; the
equilibrium identity `A β*′ = B(β* − x)` turns the first into
`B(x)(β*(x) − x)`, and the difference is `B(x)(c − x)`.  Everything about
optimality follows from this one line. -/
theorem equilibrium_mimicking_hasDerivAt {A B betaStar betaStarD : ℝ → ℝ} {x c : ℝ}
    (hA : HasDerivAt A (-(B x)) x)
    (hbeta : HasDerivAt betaStar (betaStarD x) x)
    (hident : A x * betaStarD x = B x * (betaStar x - x)) :
    HasDerivAt (fun y ↦ (betaStar y - c) * A y) (B x * (c - x)) x := by
  have h : HasDerivAt (fun y ↦ (betaStar y - c) * A y)
      (betaStarD x * A x + (betaStar x - c) * -(B x)) x :=
    (hbeta.sub_const c).mul hA
  have hval : B x * (c - x) = betaStarD x * A x + (betaStar x - c) * -(B x) := by
    linear_combination -hident
  rw [hval]
  exact h

end IncentiveCompatibility

end MobiusPricingGames.Foundations
