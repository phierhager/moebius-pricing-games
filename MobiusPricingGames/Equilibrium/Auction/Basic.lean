/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Convergence.MainTheorem
import MobiusPricingGames.Equilibrium.Auction.Slope

/-!
# Corollary 1: first-price auctions (procurement coordinates)

Paper: Theorem 1(iii), Corollary 1.

For `n ≥ 2` bidders and a continuous cost density `f` with `0 < f₋ ≤ f ≤ f₊`, the first-price
procurement auction is the game `auctionGame` with `A = (1 − F)^{n−1}`, `B = (n−1)(1 − F)^{n−2} f`,
`μ(c) = c`.  Its rest point is the symmetric Bayes–Nash equilibrium `auctionEq`, and the datum
`β* + (m/2)(1 − c)`, `m = (n−1) f₋/(n f₊)`, produces the lower barrier
`k (1 − c) exp(−D t (1 − c)^{n−2})`, `k = m/2`, `D = 2 n² f₊ⁿ / ((n − 1) f₋)`.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology MeasureTheory

variable {f : ℝ → ℝ} {n : ℕ} {fm fp : ℝ}

/-- The hypotheses of Corollary 1. -/
structure AuctionHyp (f : ℝ → ℝ) (n : ℕ) (fm fp : ℝ) : Prop where
  hn : 2 ≤ n
  hf : ContinuousOn f (Icc 0 1)
  hF1 : ∫ x in (0 : ℝ)..1, f x = 1
  hfm : 0 < fm
  hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c
  hhi : ∀ c ∈ Icc (0 : ℝ) 1, f c ≤ fp

namespace AuctionHyp

variable (h : AuctionHyp f n fm fp)
include h

theorem fp_pos : 0 < fp :=
  h.hfm.trans_le ((h.hlo 0 ⟨le_rfl, zero_le_one⟩).trans (h.hhi 0 ⟨le_rfl, zero_le_one⟩))

theorem fm_le_fp : fm ≤ fp :=
  (h.hlo 0 ⟨le_rfl, zero_le_one⟩).trans (h.hhi 0 ⟨le_rfl, zero_le_one⟩)

end AuctionHyp

/-- The first-price procurement auction as a game satisfying Assumption 1. -/
noncomputable def auctionGame (h : AuctionHyp f n fm fp) : PricingGame where
  A := primitiveA f n
  B := primitiveB f n
  μ := fun c ↦ c
  hAc := primitiveA_continuousOn (by have := h.hn; omega) h.hf
  hBc := primitiveB_continuousOn h.hf
  hμc := continuousOn_id
  hApos := fun _ hc ↦ primitiveA_pos h.hf h.hF1 h.hfm h.hlo hc
  hBpos := fun _ hc ↦ primitiveB_pos h.hn h.hf h.hF1 h.hfm h.hlo hc
  hμ := monotoneOn_id

/-- The top type of the first-price auction never wins: `A 1 = 0`. -/
theorem auctionGame_A_one (h : AuctionHyp f n fm fp) : (auctionGame h).A 1 = 0 :=
  primitiveA_one h.hn h.hF1

namespace AuctionHyp

variable (h : AuctionHyp f n fm fp)
include h

/-- The equilibrium identity in terms of the primitives. -/
theorem identity {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) :
    primitiveA f n c * generalEquilibriumSlope (auctionA f n) (auctionB f n) c =
      primitiveB f n c * (auctionEq f n c - c) := by
  have hcI := Ico_subset_Icc_self hc
  rw [← auctionA_eq_primitiveA hcI, ← auctionB_eq_primitiveB hcI]
  exact auctionEq_identity h.hf h.hF1 h.hfm h.hlo hc

/-- The auction equilibrium is a rest point of the auction game. -/
theorem auctionEq_isRestPoint : IsRestPoint (primitiveA f n) (primitiveB f n) (fun c ↦ c)
    (auctionEq f n) := by
  refine ⟨auctionEq_continuousOn h.hn h.hf h.hF1 h.hfm h.hlo h.hhi, auctionEq_one, ?_⟩
  intro c hc
  exact ⟨_, (auctionEq_hasDerivAt h.hn h.hf h.hF1 h.hfm h.hlo hc).hasDerivWithinAt,
    h.identity hc⟩

/-- **Corollary 1, rest point.**  The rest point of the auction game is `auctionEq`. -/
theorem rest_eq : EqOn (auctionGame h).rest (auctionEq f n) (Icc 0 1) := fun _ hc ↦
  ((auctionGame h).restPoint_unique h.auctionEq_isRestPoint hc).symm

omit h in
/-- `auctionEq` agrees with the equilibrium formula built from the primitives. -/
theorem auctionEq_eq_generalEquilibrium {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    auctionEq f n c = generalEquilibrium (primitiveA f n) c := by
  unfold auctionEq generalEquilibrium
  rw [auctionA_eq_primitiveA hc]
  congr 2
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hc.2] at hx
  exact auctionA_eq_primitiveA ⟨hc.1.trans hx.1, hx.2⟩

/-- **Corollary 1, equilibrium.**  `generalEquilibrium (primitiveA f n)` is a symmetric
Bayes–Nash equilibrium and the only one among continuous, strictly increasing bid functions
differentiable on `(0,1)`. -/
theorem bayesNash :
    (ContinuousOn (generalEquilibrium (primitiveA f n)) (Icc 0 1) ∧
      StrictMonoOn (generalEquilibrium (primitiveA f n)) (Icc 0 1) ∧
      DifferentiableOn ℝ (generalEquilibrium (primitiveA f n)) (Ioo 0 1) ∧
      IsAuctionBayesNash (primitiveA f n) (generalEquilibrium (primitiveA f n))) ∧
    ∀ β : ℝ → ℝ, ContinuousOn β (Icc 0 1) → StrictMonoOn β (Icc 0 1) →
      DifferentiableOn ℝ β (Ioo 0 1) → IsAuctionBayesNash (primitiveA f n) β →
      EqOn β (generalEquilibrium (primitiveA f n)) (Icc 0 1) :=
  primitives_bayesNash_existsUnique h.hn h.hf h.hF1 h.hfm h.hlo h.hhi

/-! ### The attaining datum and the lower bound -/

/-- The slope constant `m = (n−1) f₋/(n f₊)`. -/
noncomputable def slopeConst (_h : AuctionHyp f n fm fp) : ℝ := ((n : ℝ) - 1) * fm / (n * fp)

theorem slopeConst_pos : 0 < h.slopeConst := by
  unfold slopeConst
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast h.hn
  have := h.fp_pos
  have := h.hfm
  apply div_pos (mul_pos (by linarith) h.hfm) (by positivity)

theorem slope_ge {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) :
    h.slopeConst ≤ generalEquilibriumSlope (auctionA f n) (auctionB f n) c :=
  auctionEq_slope_ge_sharp h.hn h.hf h.hF1 h.hfm h.hlo h.hhi hc

/-- The chord form of the slope bound. -/
theorem chord_ge {c' c : ℝ} (hc' : 0 ≤ c') (hcc : c' ≤ c) (hc1 : c ≤ 1) :
    h.slopeConst * (c - c') ≤ auctionEq f n c - auctionEq f n c' := by
  have hcont : ContinuousOn (auctionEq f n) (Icc c' c) :=
    (auctionEq_continuousOn h.hn h.hf h.hF1 h.hfm h.hlo h.hhi).mono
      (Icc_subset_Icc hc' hc1)
  refine (convex_Icc c' c).mul_sub_le_image_sub_of_le_deriv hcont ?_ ?_ c'
    (left_mem_Icc.2 hcc) c (right_mem_Icc.2 hcc) hcc
  · intro x hx
    rw [interior_Icc] at hx
    exact (auctionEq_hasDerivAt h.hn h.hf h.hF1 h.hfm h.hlo
      ⟨hc'.trans hx.1.le, hx.2.trans_le hc1⟩).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx' : x ∈ Ico (0 : ℝ) 1 := ⟨hc'.trans hx.1.le, hx.2.trans_le hc1⟩
    rw [(auctionEq_hasDerivAt h.hn h.hf h.hF1 h.hfm h.hlo hx').deriv]
    exact h.slope_ge hx'

/-- The constant `D = 2 n² f₊ⁿ / ((n − 1) f₋)`, written as `2 n f₊^{n−1} / m`. -/
noncomputable def rateConst (_h : AuctionHyp f n fm fp) : ℝ :=
  2 * n * fp ^ (n - 1) / _h.slopeConst

/-- The attaining initial strategy `β* + (m/2)(1 − c)`. -/
noncomputable def lowerDatum (_h : AuctionHyp f n fm fp) (c : ℝ) : ℝ :=
  auctionEq f n c + _h.slopeConst / 2 * (1 - c)

theorem lowerDatum_feasible : (auctionGame h).Feasible h.lowerDatum := by
  have hm := h.slopeConst_pos
  refine ⟨(auctionEq_continuousOn h.hn h.hf h.hF1 h.hfm h.hlo h.hhi).add
    (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)), ?_, ?_⟩
  · intro a ha c hc hac
    have hch := h.chord_ge ha.1 hac hc.2
    unfold lowerDatum
    nlinarith
  · intro c hc
    have hle := le_auctionEq (n := n) h.hf h.hF1 h.hfm h.hlo hc
    have hch := h.chord_ge hc.1 hc.2 le_rfl
    rw [auctionEq_one] at hch
    constructor
    · show c ≤ _
      unfold lowerDatum
      nlinarith [hc.2]
    · show _ ≤ (1 : ℝ)
      unfold lowerDatum
      nlinarith [hc.2]

/-- **Corollary 1, the lower barrier.** -/
theorem lower_barrier {β : ℝ → ℝ → ℝ} (hβ : (auctionGame h).IsSolution h.lowerDatum β) :
    ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Icc (0 : ℝ) 1,
      sharpBarrier (n - 1) (h.slopeConst / 2) h.rateConst t c ≤ β t c - auctionEq f n c := by
  have hm := h.slopeConst_pos
  have hfp := h.fp_pos
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast h.hn
    linarith
  set ρ := h.slopeConst / (2 * (((n : ℝ) - 1) * fp)) with hρ
  have hρ0 : 0 < ρ := div_pos hm (by positivity)
  have hW := hβ.lowerBarrier_visc h.lowerDatum_feasible (W := fun t c ↦ auctionEq f n c +
      sharpBarrier (n - 1) (h.slopeConst / 2) h.rateConst t c) hρ0 ?_ ?_ ?_ ?_
  · intro t ht c hc
    linarith [hW t ht c hc]
  · intro T _
    exact ((auctionEq_continuousOn h.hn h.hf h.hF1 h.hfm h.hlo h.hhi).comp continuousOn_snd
      (fun q hq ↦ hq.2)).add (continuous_sharpBarrier _ _ _).continuousOn
  · intro T _ r hr hrρ
    apply sharpLower_isViscositySubsolution (p := n - 1) (by have := h.hn; omega) hr
      (fun c hc ↦ primitiveB_pos h.hn h.hf h.hF1 h.hfm h.hlo hc)
      (fun c hc ↦ (primitiveA_pos h.hf h.hF1 h.hfm h.hlo hc).le)
      (fun c hc ↦ auctionEq_hasDerivAt h.hn h.hf h.hF1 h.hfm h.hlo hc)
      (fun c hc ↦ h.identity hc) hm (fun c hc ↦ h.slope_ge hc) (by positivity) le_rfl
    · intro c hc
      have hB := auctionB_le (n := n) (by have := h.hn; omega) h.hf h.hF1 h.hfm h.hlo h.hhi
        (Ico_subset_Icc_self hc)
      rw [auctionB_eq_primitiveB (Ico_subset_Icc_self hc)] at hB
      have hB0 := (primitiveB_pos h.hn h.hf h.hF1 h.hfm h.hlo hc).le
      calc r * primitiveB f n c ≤ ρ * (((n : ℝ) - 1) * fp) :=
            mul_le_mul hrρ hB hB0 hρ0.le
        _ = h.slopeConst / 2 := by rw [hρ]; field_simp
    · unfold rateConst
      positivity
    · intro c hc
      have hg := auctionAB_upper (n := n) h.hn h.hf h.hF1 h.hfm h.hlo h.hhi
        (Ico_subset_Icc_self hc)
      rw [auctionA_eq_primitiveA (Ico_subset_Icc_self hc),
        auctionB_eq_primitiveB (Ico_subset_Icc_self hc)] at hg
      have he : h.rateConst * (h.slopeConst / 2) = (n : ℝ) * fp ^ (n - 1) := by
        unfold rateConst
        field_simp
      rw [he]
      exact hg
  · intro c _
    simp [lowerDatum, sharpBarrier]
  · intro t _
    show auctionEq f n 1 + sharpBarrier (n - 1) (h.slopeConst / 2) h.rateConst t 1 ≤ 1
    simp

/-- **Corollary 1, the lower bound for two bidders.** -/
theorem lower_bound_two (h2 : n = 2) {β : ℝ → ℝ → ℝ}
    (hβ : (auctionGame h).IsSolution h.lowerDatum β) (t : ℝ) (ht : 0 ≤ t) :
    h.slopeConst / 2 * Real.exp (-(h.rateConst * t)) ≤ β t 0 - auctionEq f n 0 := by
  have hb := h.lower_barrier hβ t ht 0 ⟨le_rfl, zero_le_one⟩
  subst h2
  simpa [sharpBarrier] using hb

/-- **Corollary 1, the lower bound for `n ≥ 3` bidders.** -/
theorem lower_bound_many (h3 : 3 ≤ n) {β : ℝ → ℝ → ℝ}
    (hβ : (auctionGame h).IsSolution h.lowerDatum β) {t : ℝ} (ht : 0 ≤ t)
    (hlarge : 1 ≤ (((n - 1 : ℕ) : ℝ) - 1) * h.rateConst * t) :
    ∃ c ∈ Icc (0 : ℝ) 1,
      h.slopeConst / 2 * ((((n - 1 : ℕ) : ℝ) - 1) * h.rateConst * t) ^
        (-1 / (((n - 1 : ℕ) : ℝ) - 1)) * Real.exp (-1 / (((n - 1 : ℕ) : ℝ) - 1)) ≤
        β t c - auctionEq f n c := by
  obtain ⟨c, hc, hle⟩ := sharpBarrier_sup_ge (p := n - 1) (by omega) (h.slopeConst / 2) hlarge
  exact ⟨c, hc, hle.trans (h.lower_barrier hβ t ht c hc)⟩

end AuctionHyp

end MobiusPricingGames
