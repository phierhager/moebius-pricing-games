/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Convergence.Existence
import MobiusPricingGames.Convergence.RestPoint.Basic
import MobiusPricingGames.Foundations.Mobius.QuantitativeConvergence

/-!
# Restart, envelopes and the cutoff bound

The estimates are proved for the floor solutions of the special approximation (
via the cone layer) and passed to the limit.  The passage uses the uniform convergence of the
approximating rest points, `hconv`, which is established in `MobiusPricingGames.Convergence.RestPoint.Limit`.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology MeasureTheory

namespace SpecialApprox

variable {G : PricingGame} {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ} {Ak νk : ℕ → ℝ → ℝ} {ℓ r : ℕ → ℝ}
  {βk : ℕ → ℝ → ℝ → ℝ}

theorem Apos (hS : SpecialApprox G b β Ak νk ℓ r βk) (k : ℕ) :
    ∀ c ∈ Ico (0 : ℝ) 1, 0 < Ak k c := fun c hc ↦
  (G.hApos c hc).trans_le (hS.A_le k c (Ico_subset_Icc_self hc))

/-- **Envelope criterion (Theorem 1(ii)).** -/
theorem envelope_of (hS : SpecialApprox G b β Ak νk ℓ r βk)
    (hconv : TendstoUniformlyOn (fun k ↦ restOf (Ak k) G.B (νk k)) G.rest atTop (Icc 0 1))
    {e ed : ℝ → ℝ} (hec : ContinuousOn e (Ici 0))
    (hed : ∀ t : ℝ, 0 ≤ t → HasDerivAt e (ed t) t) (hepos : ∀ t : ℝ, 0 ≤ t → 0 < e t)
    (hinit : G.R ≤ e 0)
    (hcrit : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Ico (0 : ℝ) 1,
      e t ≤ G.w c → -(ed t) * G.w c ≤ G.A c * e t) :
    ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Icc (0 : ℝ) 1, |β t c - G.rest c| ≤ e t := by
  intro t ht c hc
  apply le_of_forall_pos_le_add
  intro η hη
  set ε := η / 3 with hεdef
  have hε : 0 < ε := by positivity
  have e1 := Metric.tendstoUniformlyOn_iff.mp hS.ν_lim ε hε
  have e2 := Metric.tendstoUniformlyOn_iff.mp (hS.β_lim t ht) ε hε
  have e3 := Metric.tendstoUniformlyOn_iff.mp hconv ε hε
  obtain ⟨k, hk1, hk2, hk3⟩ := (e1.and (e2.and e3)).exists
  set D := (hS.pair k).cone G.hBc G.hBpos with hD
  have hAp := hS.Apos k
  have hs := D.continuousStationary_constructed hAp
  have hflow := (hS.pair k).slopeFlow_of_isFloorSolution G.hBc G.hBpos (hS.rpos k) (hS.floor k)
  have heq := (hS.pair k).stationary_eq_restOf G.hBc G.hBpos hAp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hDμ : ∀ x ∈ Icc (0 : ℝ) 1, D.μ x = νk k x := fun x hx ↦ ext01_eq (νk k) hx
  have hDB : ∀ x ∈ Icc (0 : ℝ) 1, D.B x = G.B x := fun x hx ↦ ext01_eq G.B hx
  have hDμ1 : D.μ 1 = G.μ 1 := by rw [hDμ 1 h1, hS.ν_top k]
  have hbound := MobiusConeData.SlopeFlow.envelope_bound D hs ((hS.pair k).cone_μ_monotone _ _)
    (e := fun s ↦ e s + ε) (ed := ed) (hec.add continuousOn_const)
    (fun s hs ↦ (hed s hs).add_const ε) (fun s hs ↦ by linarith [hepos s hs])
    (by
      rw [hDμ1, hDμ 0 ⟨le_rfl, zero_le_one⟩]
      have a := hk1 0 ⟨le_rfl, zero_le_one⟩
      rw [Real.dist_eq] at a
      simp only [PricingGame.R, OptimizationDynamics.Game.MobiusPricing.PricingGame.R] at hinit
      linarith [(abs_lt.mp a).1, (abs_lt.mp a).2])
    (fun s hs0 x hx hact ↦ by
      have hx' := Ico_subset_Icc_self hx
      rw [hDμ1, hDμ x hx'] at hact
      have a := hk1 x hx'
      rw [Real.dist_eq] at a
      have hw : e s ≤ G.w x := by
        simp only [PricingGame.w, OptimizationDynamics.Game.MobiusPricing.PricingGame.w]
        linarith [(abs_lt.mp a).1, (abs_lt.mp a).2]
      have hcr := hcrit s hs0 x hx hw
      have hepos' := hepos s hs0
      have hwpos : 0 < G.w x := hepos'.trans_le hw
      have hAx : 0 ≤ G.A x := (G.hApos x hx).le
      have hBx : 0 < G.B x := G.hBpos x hx
      have hAk : 0 < Ak k x := hAp x hx
      have hAle : G.A x ≤ Ak k x := hS.A_le k x hx'
      have hid := hs.2.2.2.2.1 x hx
      have hsb := hs.bounds D x hx'
      rw [hDμ x hx', hDμ1] at hsb
      change Ak k x * _ = D.B x * (_ - D.μ x) at hid
      rw [hDB x hx', hDμ x hx'] at hid
      rw [hDB x hx']
      -- slope of the stationary profile
      set Ds := D.continuousStationarySlope x with hDsdef
      have hDs0 : 0 ≤ Ds := by
        have := hs.2.2.2.2.2 x hx
        exact (mul_nonneg D.hℓ.le (by rw [hDB x hx']; exact hBx.le)).trans this
      by_cases hsign : 0 ≤ ed s
      · have : -(ed s) * Ds ≤ 0 := by nlinarith
        have : 0 ≤ G.B x * (e s + ε) := mul_nonneg hBx.le (by linarith)
        linarith
      · push Not at hsign
        set g := -(ed s) with hg
        have hg0 : 0 < g := by linarith
        -- g ≤ A
        have hgA : g ≤ G.A x := by
          by_contra hcon
          push Not at hcon
          have : G.A x * e s < g * G.w x := by nlinarith
          linarith
        -- the gap of the stationary profile
        have hgap : D.continuousStationary x - νk k x ≤ G.w x + ε := by
          simp only [PricingGame.w, OptimizationDynamics.Game.MobiusPricing.PricingGame.w]
          linarith [(abs_lt.mp a).1, (abs_lt.mp a).2, hsb.2]
        have hgap0 : 0 ≤ D.continuousStationary x - νk k x := by linarith [hsb.1]
        -- g * Ds * Ak = g * B * gap ≤ g * B * (w + ε) ≤ B * A * (e + ε)
        have hkey : g * Ds * Ak k x ≤ G.B x * (G.A x * (e s + ε)) := by
          have e1 : g * Ds * Ak k x = G.B x * (g * (D.continuousStationary x - νk k x)) := by
            linear_combination g * hid
          rw [e1]
          apply mul_le_mul_of_nonneg_left _ hBx.le
          calc g * (D.continuousStationary x - νk k x) ≤ g * (G.w x + ε) :=
                mul_le_mul_of_nonneg_left hgap hg0.le
            _ = g * G.w x + g * ε := by ring
            _ ≤ G.A x * e s + G.A x * ε := by
                have := mul_le_mul_of_nonneg_right hgA hε.le
                linarith
            _ = G.A x * (e s + ε) := by ring
        have hfin : g * Ds ≤ G.B x * (e s + ε) := by
          have h2 : G.B x * (G.A x * (e s + ε)) ≤ G.B x * (e s + ε) * Ak k x := by
            have := mul_le_mul_of_nonneg_left hAle (mul_nonneg hBx.le (by linarith : 0 ≤ e s + ε))
            nlinarith
          have h3 : g * Ds * Ak k x ≤ G.B x * (e s + ε) * Ak k x := hkey.trans h2
          exact le_of_mul_le_mul_right h3 hAk
        exact hfin)
    hflow t ht c hc
  have a := hk2 _ (show ((t, c) : ℝ × ℝ) ∈ parabolicBox t from ⟨⟨ht, le_rfl⟩, hc⟩)
  have b := hk3 c hc
  simp only [Real.dist_eq] at a b
  rw [heq hc] at hbound
  rw [abs_le] at hbound ⊢
  constructor <;> linarith [(abs_lt.mp a).1, (abs_lt.mp a).2, (abs_lt.mp b).1,
    (abs_lt.mp b).2]

end SpecialApprox

end MobiusPricingGames
