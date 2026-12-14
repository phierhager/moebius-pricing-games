/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Equilibrium.Threshold

/-!
# Interdependent costs: a strictly increasing rest point

Paper: Theorem 2(c).

Theorem 2(c) of the paper needs a strictly increasing rest point, because types that pool at
the cap tie.  It follows from an anchor that stays below the cap before the top type.

* `PricingGame.lt_rest_of_lt_cap`: if `μ c < μ 1` for `c ∈ [0,1)`, then `μ c < β*(c)` there.
  Otherwise `y = β* − μ(c)` vanishes at `c` and satisfies `0 ≤ y' ≤ (B/A) y` on `[c, d]` for
  every `d < 1`, so it vanishes on `[c, 1)` by Grönwall, and `β*(1) = μ(1) > μ(c)` contradicts
  continuity.
* `PricingGame.rest_strictMonoOn_of_lt_cap`: then `β*' = (B/A)(β* − μ) > 0` on `[0,1)`, so `β*`
  is strictly increasing on `[0,1]`.
* `PricingGame.threshold_rest_of_lt_cap`: Theorem 2(c) for interdependent costs under this
  condition on the anchor.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology

/-- **The rest point lies strictly above an anchor that stays below the cap.** -/
theorem PricingGame.lt_rest_of_lt_cap (G : PricingGame)
    (hcap : ∀ c ∈ Ico (0:ℝ) 1, G.μ c < G.μ 1) {c : ℝ} (hc : c ∈ Ico (0:ℝ) 1) :
    G.μ c < G.rest c := by
  have hcI : c ∈ Icc (0:ℝ) 1 := Ico_subset_Icc_self hc
  refine lt_of_le_of_ne (G.rest_bounds hcI).1 fun heq ↦ ?_
  -- `y = β* − μ(c)` vanishes on `[c, d]` for every `d ∈ (c, 1)`
  have hzero : ∀ d ∈ Ioo c 1, ∀ x ∈ Icc c d, G.rest x - G.μ c = 0 := by
    intro d hd
    have hsub : Icc c d ⊆ Icc (0:ℝ) 1 := fun x hx ↦ ⟨hc.1.trans hx.1, hx.2.trans hd.2.le⟩
    have hsubo : ∀ x ∈ Icc c d, x ∈ Ico (0:ℝ) 1 := fun x hx ↦ ⟨hc.1.trans hx.1, hx.2.trans_lt hd.2⟩
    have hcont : ContinuousOn (fun x ↦ G.B x / G.A x) (Icc c d) :=
      (G.hBc.mono hsub).div (G.hAc.mono hsub) fun x hx ↦ (G.hApos x (hsubo x hx)).ne'
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun x ↦ G.rest x - G.μ c)
      (f' := fun x ↦ G.B x / G.A x * (G.rest x - G.μ x)) (δ := 0) (K := K) (ε := 0)
      ((G.rest_continuous.sub continuous_const).continuousOn)
      (fun x hx ↦ ((G.rest_hasDerivAt (hsubo x (Ico_subset_Icc_self hx))).sub_const
        (G.μ c)).hasDerivWithinAt)
      (by simp [heq])
      (fun x hx ↦ by
        have hxI := Ico_subset_Icc_self hx
        have hx01 := hsub hxI
        have hlow := (G.rest_bounds hx01).1
        have hμle : G.μ c ≤ G.μ x := G.hμ hcI hx01 hx.1
        have hq : 0 ≤ G.B x / G.A x :=
          (div_pos (G.hBpos x (hsubo x hxI)) (G.hApos x (hsubo x hxI))).le
        have hKq : G.B x / G.A x ≤ K :=
          (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hK x hxI)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hq (by linarith)),
          abs_of_nonneg (by linarith), add_zero]
        calc G.B x / G.A x * (G.rest x - G.μ x) ≤ G.B x / G.A x * (G.rest x - G.μ c) :=
              mul_le_mul_of_nonneg_left (by linarith) hq
          _ ≤ K * (G.rest x - G.μ c) := mul_le_mul_of_nonneg_right hKq (by linarith))
    intro x hx
    have h := hgr x hx
    rw [gronwallBound_ε0_δ0, norm_le_zero_iff] at h
    exact h
  -- hence `β* = μ(c)` on `(c, 1)`, and continuity at `1` gives `μ(1) = μ(c)`
  have hev : G.rest =ᶠ[𝓝[<] 1] fun _ ↦ G.μ c := by
    filter_upwards [Ioo_mem_nhdsLT hc.2] with x hx
    have := hzero ((x + 1) / 2) ⟨by linarith [hx.1, hc.2], by linarith [hx.2]⟩ x
      ⟨hx.1.le, by linarith [hx.2]⟩
    linarith
  have h1 : Tendsto G.rest (𝓝[<] 1) (𝓝 (G.rest 1)) :=
    G.rest_continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto G.rest (𝓝[<] 1) (𝓝 (G.μ c)) := tendsto_const_nhds.congr' hev.symm
  have h3 : G.rest 1 = G.μ c := tendsto_nhds_unique h1 h2
  have h4 := hcap c hc
  rw [G.rest_one] at h3
  linarith

/-- **A strictly increasing rest point.**  If `μ c < μ 1` for `c ∈ [0,1)`, the rest point is
strictly increasing on `[0,1]`. -/
theorem PricingGame.rest_strictMonoOn_of_lt_cap (G : PricingGame)
    (hcap : ∀ c ∈ Ico (0:ℝ) 1, G.μ c < G.μ 1) : StrictMonoOn G.rest (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1) G.rest_continuous.continuousOn fun x hx ↦ by
    rw [interior_Icc] at hx
    have hx' : x ∈ Ico (0:ℝ) 1 := Ioo_subset_Ico_self hx
    rw [(G.rest_hasDerivAt hx').deriv]
    exact mul_pos (div_pos (G.hBpos x hx') (G.hApos x hx'))
      (sub_pos.2 (G.lt_rest_of_lt_cap hcap hx'))

/-- **Theorem 2(c), interdependent costs.**  Under the hypotheses of
`PricingGame.threshold_rest`, with the strict monotonicity of the rest point replaced by an
anchor that stays below the cap before the top type, the rest point is a symmetric Bayes–Nash
equilibrium, and every regular symmetric equilibrium equals it on `[0,1]`. -/
theorem PricingGame.threshold_rest_of_lt_cap (G : PricingGame) {κ : ℝ} {m : ℝ → ℝ → ℝ}
    {g : ℝ → ℝ} (hκ : 0 < κ) (hg : ContinuousOn g (Icc 0 1)) (hg0 : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ g s)
    (hmc : ∀ c ∈ Icc (0:ℝ) 1, ContinuousOn (m c) (Icc 0 1))
    (hmono : ∀ s ∈ Icc (0:ℝ) 1, MonotoneOn (fun c ↦ m c s) (Icc 0 1))
    (hA : ∀ c ∈ Icc (0:ℝ) 1, G.A c = κ * ∫ s in c..1, g s)
    (hB : ∀ c ∈ Icc (0:ℝ) 1, G.B c = κ * g c) (hμ : ∀ c ∈ Icc (0:ℝ) 1, G.μ c = m c c / κ)
    (hcap : ∀ c ∈ Ico (0:ℝ) 1, G.μ c < G.μ 1) :
    IsSymmetricBNE (thresholdPayoff κ m g) G.μ G.rest ∧
      ∀ β, IsRegularStrategy G.μ β → IsSymmetricBNE (thresholdPayoff κ m g) G.μ β →
        EqOn β G.rest (Icc 0 1) :=
  G.threshold_rest hκ hg hg0 hmc hmono hA hB hμ (G.rest_strictMonoOn_of_lt_cap hcap)

end MobiusPricingGames
