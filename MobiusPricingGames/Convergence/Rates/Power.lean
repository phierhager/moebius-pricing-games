/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Convergence.Rates.RealPower
import MobiusPricingGames.Convergence.Rates.SharpFamily
import MobiusPricingGames.Equilibrium.Auction.Basic

/-!
# Power rates and the rates of Corollary 1

Paper: Theorem 1(iii), Corollary 1.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology MeasureTheory

export OptimizationDynamics.TransportDamping (powerDecay_pos)

namespace PricingGame

variable {G : PricingGame}

/-- **Theorem 1(ii), power rates.** -/
theorem IsSolution.power {b : ℝ → ℝ} (hb : G.Feasible b) {β : ℝ → ℝ → ℝ}
    (hβ : G.IsSolution b β) {p a : ℝ} (hp : 1 ≤ p) (ha : 0 < a)
    (hgrowth : ∀ c ∈ Ico (0 : ℝ) 1, a * G.w c ^ p ≤ G.A c) :
    ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Icc (0 : ℝ) 1, |β t c - G.rest c| ≤ powerDecay p a G.R t := by
  rcases eq_or_lt_of_le G.R_nonneg with hR0 | hR
  · intro t ht c hc
    rw [hβ.eq_rest_of_R_eq_zero hR0.symm t ht c hc, sub_self, abs_zero]
    exact powerDecay_nonneg hp ha.le G.R_nonneg ht
  · refine hβ.envelope hb (powerDecay_continuousOn hp ha.le G.R_nonneg)
      (fun t ht ↦ powerDecay_hasDerivAt hp ha.le G.R_nonneg ht)
      (fun t ht ↦ powerDecay_pos hp ha.le hR ht) (by simp) ?_
    intro t ht c hc hact
    have h := power_envelope_criterion hp ha.le G.R_nonneg hgrowth t ht c hc hact
    simpa only [neg_neg] using h

end PricingGame

/-! ### The optimality family (Theorem 1(iii)) -/

section Family

variable {p α : ℝ}

noncomputable abbrev familyGame (hp : 1 < p) (hαp : α * p = 1) : PricingGame :=
  OptimizationDynamics.Game.MobiusPricing.familyGame hp hαp

export OptimizationDynamics.Game.MobiusPricing
  (familyGame_A_one familyGame_growth familyGame_datum_feasible)

theorem familyGame_R (hp : 1 < p) (hαp : α * p = 1) : (familyGame hp hαp).R = 1 :=
  OptimizationDynamics.Game.MobiusPricing.familyGame_R hp hαp

theorem familyGame_rest (hp : 1 < p) (hαp : α * p = 1) :
    EqOn (familyGame hp hαp).rest (powerCostStationary α) (Icc 0 1) :=
  OptimizationDynamics.Game.MobiusPricing.familyGame_rest hp hαp

/-- **Theorem 1(iii), upper bound.** -/
theorem familyGame_upper (hp : 1 < p) (hαp : α * p = 1) {b : ℝ → ℝ}
    (hb : (familyGame hp hαp).Feasible b) {β : ℝ → ℝ → ℝ}
    (hβ : (familyGame hp hαp).IsSolution b β) :
    ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Icc (0 : ℝ) 1,
      |β t c - powerCostStationary α c| ≤ (1 + (p - 1) * t) ^ (-1 / (p - 1)) := by
  intro t ht c hc
  have h := hβ.power hb hp.le one_pos (familyGame_growth hp hαp) t ht c hc
  rw [familyGame_rest hp hαp hc, familyGame_R hp hαp, powerDecay_of_one_lt hp] at h
  simpa using h

/-- **Theorem 1(iii), lower bound.** -/
theorem familyGame_lower (hp : 1 < p) (hαp : α * p = 1) {β : ℝ → ℝ → ℝ}
    (hβ : (familyGame hp hαp).IsSolution (powerSharpInitial α (sharpFamilyK α)) β) :
    ∀ t : ℝ, 0 ≤ t → ∃ c ∈ Icc (0 : ℝ) 1,
      sharpFamilyK α * Real.exp (-sharpFamilyC α) * (1 + t) ^ (-1 / (p - 1)) ≤
        β t c - powerCostStationary α c := by
  obtain ⟨hWc, hWd, hρ, hslope, hWμ, hW0, hW1, hsub⟩ := powerFamily_barrier hp hαp
  have hlow := hβ.lowerBarrier (familyGame_datum_feasible hp hαp) hρ
    (W := powerFamilyW α) (Wt := powerFamilyPsiT α) (Wc := powerFamilyWc α)
    (fun T _ ↦ hWc.mono fun q hq ↦ ⟨hq.1.1, hq.2⟩)
    (fun t ht c hc ↦ (hWd t ht.le c hc).1) (fun t ht c hc ↦ (hWd t ht.le c hc).2)
    (fun t ht c hc ↦ (hWμ t ht.le c (Ico_subset_Icc_self hc)).1.trans
      (hWμ t ht.le c (Ico_subset_Icc_self hc)).2)
    (fun t ht c hc ↦ by
      show α * sharpFamilyK α * 1 ≤ _
      rw [mul_one]
      exact hslope t ht.le c hc)
    (fun t ht c hc ↦ hsub t ht.le c hc)
    (fun c _ ↦ (hW0 c).le)
    (fun t _ ↦ by
      rw [hW1 t]
      exact ((powerFamily_anchor hp hαp).2.2.1).ge)
  intro t ht
  obtain ⟨c, hc, hpeak⟩ := powerFamily_peak hp hαp ht
  refine ⟨c, Ico_subset_Icc_self hc, hpeak.trans ?_⟩
  have h := hlow t ht c (Ico_subset_Icc_self hc)
  have hW : powerFamilyW α t c =
      powerCostStationary α c + powerSharpBarrier α (sharpFamilyK α) (sharpFamilyC α) t c := rfl
  linarith

/-- **Theorem 1(iii), no faster power rate.** -/
theorem familyGame_no_faster_rate (hp : 1 < p) (hαp : α * p = 1) {β : ℝ → ℝ → ℝ}
    (hβ : (familyGame hp hαp).IsSolution (powerSharpInitial α (sharpFamilyK α)) β)
    {r : ℝ} (hr : 1 / (p - 1) < r) :
    ¬ ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Icc (0 : ℝ) 1,
      |β t c - powerCostStationary α c| ≤ M * (1 + t) ^ (-r) := by
  rintro ⟨M, hM⟩
  have hL : 0 < sharpFamilyK α * Real.exp (-sharpFamilyC α) :=
    mul_pos (powerFamily_k_pos hp hαp) (Real.exp_pos _)
  apply rpow_lower_excludes_faster_rpow hL (f := fun t ↦
    sharpFamilyK α * Real.exp (-sharpFamilyC α) * (1 + t) ^ (-(1 / (p - 1))))
    (fun t _ ↦ le_rfl) hr
  refine ⟨M, fun t ht ↦ ?_⟩
  obtain ⟨c, hc, hle⟩ := familyGame_lower hp hαp hβ t ht
  have hb := hM t ht c hc
  have e : (-(1 / (p - 1))) = -1 / (p - 1) := by ring
  rw [e]
  exact hle.trans ((le_abs_self _).trans hb)

end Family

/-- **Theorem 1(iii), no uniform power rate.**  For every exponent `q > 0` there is a game
satisfying Assumption 1 and a feasible strategy whose solution admits no bound `M (1+t)^{−q}`. -/
theorem no_uniform_power_rate {q : ℝ} (hq : 0 < q) :
    ∃ (G : PricingGame) (b : ℝ → ℝ) (β : ℝ → ℝ → ℝ), G.Feasible b ∧ G.IsSolution b β ∧
      ¬ ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Icc (0 : ℝ) 1,
        |β t c - G.rest c| ≤ M * (1 + t) ^ (-q) := by
  set p : ℝ := 1 + 2 / q with hpdef
  have hp : 1 < p := by rw [hpdef]; have := div_pos two_pos hq; linarith
  set α : ℝ := 1 / p with hαdef
  have hαp : α * p = 1 := by rw [hαdef]; field_simp
  obtain ⟨β, hβ⟩ := (familyGame hp hαp).exists_solution (familyGame_A_one hp hαp)
    (familyGame_datum_feasible hp hαp)
  refine ⟨familyGame hp hαp, _, β, familyGame_datum_feasible hp hαp, hβ, ?_⟩
  rintro ⟨M, hM⟩
  have hr : 1 / (p - 1) < q := by
    rw [hpdef]
    have : 1 + 2 / q - 1 = 2 / q := by ring
    rw [this, one_div_div]
    linarith
  exact familyGame_no_faster_rate hp hαp hβ hr
    ⟨M, fun t ht c hc ↦ by rw [← familyGame_rest hp hαp hc]; exact hM t ht c hc⟩

/-! ### Rates of Corollary 1 -/

namespace AuctionHyp

variable {f : ℝ → ℝ} {n : ℕ} {fm fp : ℝ} (h : AuctionHyp f n fm fp)
include h

theorem auctionGame_R : (auctionGame h).R = 1 := by
  show (1 : ℝ) - 0 = 1
  ring

theorem auctionGame_growth :
    ∀ c ∈ Ico (0 : ℝ) 1,
      fm ^ (n - 1) * (auctionGame h).w c ^ ((n : ℝ) - 1) ≤ (auctionGame h).A c := by
  intro c hc
  have hl := primitiveA_lower (n := n) h.hf h.hF1 h.hfm h.hlo (Ico_subset_Icc_self hc)
  have hcast : ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by have := h.hn; omega)]
    simp
  show fm ^ (n - 1) * (1 - c) ^ ((n : ℝ) - 1) ≤ primitiveA f n c
  rw [hcast, Real.rpow_natCast]
  exact hl

/-- **Corollary 1, rates.** -/
theorem upper_bound {b : ℝ → ℝ} (hb : (auctionGame h).Feasible b) {β : ℝ → ℝ → ℝ}
    (hβ : (auctionGame h).IsSolution b β) :
    ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Icc (0 : ℝ) 1,
      |β t c - auctionEq f n c| ≤ powerDecay ((n : ℝ) - 1) (fm ^ (n - 1)) 1 t := by
  intro t ht c hc
  have hn : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast h.hn
    linarith
  have hpow := hβ.power hb hn (pow_pos h.hfm _) h.auctionGame_growth t ht c hc
  rw [h.rest_eq hc, h.auctionGame_R] at hpow
  exact hpow

/-- **Corollary 1, rate for two bidders.** -/
theorem upper_bound_two (h2 : n = 2) {b : ℝ → ℝ} (hb : (auctionGame h).Feasible b)
    {β : ℝ → ℝ → ℝ} (hβ : (auctionGame h).IsSolution b β) :
    ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Icc (0 : ℝ) 1, |β t c - auctionEq f n c| ≤ Real.exp (-(fm * t)) := by
  intro t ht c hc
  have hb' := h.upper_bound hb hβ t ht c hc
  subst h2
  norm_num [powerDecay_one] at hb'
  simpa using hb'

/-- **Corollary 1, rate for `n ≥ 3` bidders.** -/
theorem upper_bound_many (h3 : 3 ≤ n) {b : ℝ → ℝ} (hb : (auctionGame h).Feasible b)
    {β : ℝ → ℝ → ℝ} (hβ : (auctionGame h).IsSolution b β) :
    ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Icc (0 : ℝ) 1,
      |β t c - auctionEq f n c| ≤
        (1 + ((n : ℝ) - 2) * fm ^ (n - 1) * t) ^ (-1 / ((n : ℝ) - 2)) := by
  intro t ht c hc
  have hb' := h.upper_bound hb hβ t ht c hc
  have hp : 1 < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast h3
    linarith
  rw [powerDecay_of_one_lt hp] at hb'
  have e1 : (n : ℝ) - 1 - 1 = (n : ℝ) - 2 := by ring
  rw [e1, Real.one_rpow, one_mul, mul_one] at hb'
  exact hb'

end AuctionHyp

end MobiusPricingGames
