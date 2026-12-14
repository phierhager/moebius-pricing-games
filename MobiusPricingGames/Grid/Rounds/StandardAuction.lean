/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Equilibrium.Auction.Basic
import MobiusPricingGames.Grid.Rounds.StandardGame

/-!
# First-price-type standard games: the constant `K` and the cells of the uniform grid

Paper: Corollary 3(b).

* `PricingGame.isStandard_of_hasDerivAt`, `auctionGame_isStandard`: a game with `A 1 = 0` and
  `A' = −B` on `(0,1)` is standard; in particular the first-price procurement auction is.
* `integral_primitiveA_le`, `firstPrice_K`: for `A = κ S^(n−1)`, `B = κ (n−1) S^(n−2) f` with
  `f₋ ≤ f ≤ f₊`, `∫_c^1 S^(n−1) ≤ S(c)^n/(n f₋)` and `B c ∫_c^1 A ≤ ((n−1) f₊/(n f₋)) A(c)²`.
* `uniformCostGrid N i = i/N`; `costSurvival_sub_ge` (`S x − S y ≥ f₋ (y − x)`),
  `sub_pow_le_pow_sub_pow` (`a^q − b^q ≥ (a − b)^q`), `primitiveA_uniformCostGrid_sub_ge`,
  `auction_uniformCostGrid_gridΔ_ge`: on the grid `c i = i/N`, for `A = S^(n−1)` and `f ≥ f₋`,
  `Δ i = A i − A (i+1) ≥ (f₋/N)^(n−1)`.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set MeasureTheory

/-! ### Games with `A' = −B` are standard -/

/-- A game whose `A` vanishes at the top and has derivative `−B` in the interior of `[0,1]` is
standard. -/
theorem PricingGame.isStandard_of_hasDerivAt (G : PricingGame) (hA1 : G.A 1 = 0)
    (hd : ∀ c ∈ Ioo (0 : ℝ) 1, HasDerivAt G.A (-G.B c) c) : G.IsStandard := by
  intro c hc
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun t => -G.A t)
    (f' := G.B) hc.2 (G.hAc.mono (Icc_subset_Icc hc.1 le_rfl)).neg
    (fun t ht => (hd t ⟨hc.1.trans_lt ht.1, ht.2⟩).fun_neg.congr_deriv (neg_neg _))
    (intervalIntegrable_of_continuousOn01 G.hBc hc.1 hc.2 le_rfl)
  rw [G.X_sub_eq_integral hc.1 hc.2 le_rfl, hFTC, hA1]
  ring

variable {f : ℝ → ℝ} {n : ℕ} {fm fp : ℝ}

/-- The first-price procurement auction is a standard game. -/
theorem auctionGame_isStandard (h : AuctionHyp f n fm fp) : (auctionGame h).IsStandard :=
  (auctionGame h).isStandard_of_hasDerivAt (auctionGame_A_one h) fun _ hc =>
    primitiveA_hasDerivAt (by have := h.hn; omega) h.hf hc

/-! ### The constant `K` of first-price-type games -/

/-- `∫_c^1 S^(n−1) ≤ S(c)^n/(n f₋)`. -/
theorem integral_primitiveA_le (hn : 2 ≤ n) (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hfm : 0 < fm) (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ∫ t in c..1, primitiveA f n t ≤ costSurvival f c ^ n / (n * fm) := by
  set S := costSurvival (extDensity f) with hSdef
  have hSc : Continuous S := continuous_iff_continuousAt.mpr fun s ↦
    (costSurvival_extDensity_hasDerivAt hf s).continuousAt
  have h1 : ∫ t in c..1, primitiveA f n t = ∫ t in c..1, S t ^ (n - 1) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hc.2] at ht
    simp only [primitiveA, hSdef, costSurvival_extDensity ⟨hc.1.trans ht.1, ht.2⟩]
  have h2 : ∫ t in c..1, S t ^ (n - 1) ≤ ∫ t in c..1, S t ^ (n - 1) * extDensity f t / fm := by
    apply intervalIntegral.integral_mono_on hc.2
    · exact (hSc.pow _).intervalIntegrable _ _
    · exact (((hSc.pow _).mul (continuous_extDensity hf)).div_const _).intervalIntegrable _ _
    · intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨hc.1.trans ht.1, ht.2⟩
      have hS0 : 0 ≤ S t ^ (n - 1) := by
        apply pow_nonneg
        rw [hSdef, costSurvival_extDensity ht']
        exact costSurvival_nonneg hf hF1 hfm hlo ht'
      have hft : fm ≤ extDensity f t := hlo _ (costClamp_mem t)
      rw [le_div_iff₀ hfm]
      exact mul_le_mul_of_nonneg_left hft hS0
  have h3 : ∫ t in c..1, S t ^ (n - 1) * extDensity f t / fm = S c ^ n / (n * fm) := by
    rw [intervalIntegral.integral_div, integral_survival_pow_mul hf hF1 (n - 1) c]
    have hn1 : n - 1 + 1 = n := by omega
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = n := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast
      ring
    rw [hn1, hcast, hSdef]
    field_simp
  rw [h1, ← costSurvival_extDensity hc]
  linarith

/-- **The constant `K` of first-price-type games.**  For `A = κ S^(n−1)` and
`B = κ (n−1) S^(n−2) f` with `f₋ ≤ f ≤ f₊` (`κ ≥ 0`),
`B c ∫_c^1 A ≤ ((n−1) f₊/(n f₋)) A(c)²` on `[0,1]`. -/
theorem firstPrice_K (hn : 2 ≤ n) (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hfm : 0 < fm) (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c)
    (hhi : ∀ c ∈ Icc (0 : ℝ) 1, f c ≤ fp) {κ : ℝ} {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    κ * primitiveB f n c * ∫ t in c..1, κ * primitiveA f n t
      ≤ ((n : ℝ) - 1) * fp / (n * fm) * (κ * primitiveA f n c) ^ 2 := by
  have hS0 := costSurvival_nonneg hf hF1 hfm hlo hc
  have hI := integral_primitiveA_le hn hf hF1 hfm hlo hc
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hB : primitiveB f n c ≤ ((n : ℝ) - 1) * costSurvival f c ^ (n - 2) * fp :=
    mul_le_mul_of_nonneg_left (hhi c hc) (mul_nonneg hn1 (pow_nonneg hS0 _))
  have hB0 : 0 ≤ primitiveB f n c := primitiveB_nonneg (by omega) hf hF1 hfm hlo hc
  have hI0 : 0 ≤ ∫ t in c..1, primitiveA f n t :=
    intervalIntegral.integral_nonneg hc.2 fun t ht =>
      pow_nonneg (costSurvival_nonneg hf hF1 hfm hlo ⟨hc.1.trans ht.1, ht.2⟩) _
  have hfp : 0 ≤ fp := hfm.le.trans ((hlo c hc).trans (hhi c hc))
  rw [intervalIntegral.integral_const_mul]
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  have e1 : j + 2 - 2 = j := by omega
  have e2 : j + 2 - 1 = j + 1 := by omega
  rw [e1] at hB
  have hpA : primitiveA f (j + 2) c = costSurvival f c ^ (j + 1) := by
    rw [primitiveA, e2]
  rw [hpA]
  have hn0 : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
  calc κ * primitiveB f (j + 2) c * (κ * ∫ t in c..1, primitiveA f (j + 2) t)
      = κ ^ 2 * (primitiveB f (j + 2) c * ∫ t in c..1, primitiveA f (j + 2) t) := by ring
    _ ≤ κ ^ 2 * ((((j + 2 : ℕ) : ℝ) - 1) * costSurvival f c ^ j * fp
          * (costSurvival f c ^ (j + 2) / (((j + 2 : ℕ) : ℝ) * fm))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hB hI hI0 (mul_nonneg (mul_nonneg hn1
          (pow_nonneg hS0 _)) hfp)) (sq_nonneg κ)
    _ = (((j + 2 : ℕ) : ℝ) - 1) * fp / (((j + 2 : ℕ) : ℝ) * fm)
          * (κ * costSurvival f c ^ (j + 1)) ^ 2 := by
        field_simp
        ring

/-! ### Cells of the uniform grid -/

/-- `(a − b)^q ≤ a^q − b^q` for `0 ≤ b ≤ a` and `q ≠ 0`. -/
theorem sub_pow_le_pow_sub_pow {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) {q : ℕ} (hq : q ≠ 0) :
    (a - b) ^ q ≤ a ^ q - b ^ q := by
  have h := pow_add_pow_le (sub_nonneg.2 hab) hb hq
  rw [sub_add_cancel] at h
  linarith

/-- The uniform cost grid `c i = i/N`. -/
noncomputable def uniformCostGrid (N : ℕ) (i : ℕ) : ℝ := (i : ℝ) / N

theorem uniformCostGrid_zero (N : ℕ) : uniformCostGrid N 0 = 0 := by
  simp [uniformCostGrid]

theorem uniformCostGrid_top {N : ℕ} (hN : 0 < N) : uniformCostGrid N N = 1 := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [uniformCostGrid, this]

theorem uniformCostGrid_succ_sub (N i : ℕ) :
    uniformCostGrid N (i + 1) - uniformCostGrid N i = 1 / N := by
  simp only [uniformCostGrid]
  push_cast
  ring

theorem uniformCostGrid_lt {N : ℕ} (hN : 0 < N) (i : ℕ) :
    uniformCostGrid N i < uniformCostGrid N (i + 1) := by
  have h := uniformCostGrid_succ_sub N i
  have : (0 : ℝ) < 1 / N := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  linarith

/-- The survival function decreases at rate at least `f₋`:
`f₋ (y − x) ≤ S x − S y` for `0 ≤ x ≤ y ≤ 1`. -/
theorem costSurvival_sub_ge (hf : ContinuousOn f (Icc 0 1))
    (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    fm * (y - x) ≤ costSurvival f x - costSurvival f y := by
  have h := intervalIntegral.integral_interval_sub_left (μ := volume)
    (intervalIntegrable_of_continuousOn01 hf le_rfl (hx.trans hxy) hy)
    (intervalIntegrable_of_continuousOn01 hf le_rfl hx (hxy.trans hy))
  have hm := intervalIntegral.integral_mono_on (μ := volume) hxy intervalIntegrable_const
    (intervalIntegrable_of_continuousOn01 hf hx hxy hy)
    (fun t ht => hlo t ⟨hx.trans ht.1, ht.2.trans hy⟩)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  simp only [costSurvival]
  linarith

/-- **Cells of the uniform grid.**  For `A = S^(n−1)` (`n ≥ 2`, `f ≥ f₋`) on the grid
`c i = i/N`: `A i − A (i+1) ≥ (f₋/N)^(n−1)`. -/
theorem primitiveA_uniformCostGrid_sub_ge (hn : 2 ≤ n) (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hfm : 0 < fm) (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c)
    {N : ℕ} (hN : 0 < N) {i : ℕ} (hi : i < N) :
    (fm / N) ^ (n - 1)
      ≤ primitiveA f n (uniformCostGrid N i) - primitiveA f n (uniformCostGrid N (i + 1)) := by
  have hc0 := uniformCostGrid_zero N
  have hcN := uniformCostGrid_top hN
  have hc : ∀ k < N, uniformCostGrid N k < uniformCostGrid N (k + 1) :=
    fun k _ => uniformCostGrid_lt hN k
  have hx := grid_mem_Icc hc0 hcN hc hi.le
  have hy := grid_mem_Icc hc0 hcN hc (Nat.succ_le_of_lt hi)
  have hch := costSurvival_sub_ge hf hlo hx.1 (hc i hi).le hy.2
  rw [uniformCostGrid_succ_sub] at hch
  have hSy := costSurvival_nonneg hf hF1 hfm hlo hy
  have hgap : fm / N ≤ costSurvival f (uniformCostGrid N i)
      - costSurvival f (uniformCostGrid N (i + 1)) := by
    rw [div_eq_mul_one_div]
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  calc (fm / N) ^ (n - 1)
      ≤ (costSurvival f (uniformCostGrid N i) - costSurvival f (uniformCostGrid N (i + 1)))
          ^ (n - 1) := pow_le_pow_left₀ (div_nonneg hfm.le hNpos.le) hgap _
    _ ≤ _ := sub_pow_le_pow_sub_pow hSy (by linarith [div_nonneg hfm.le hNpos.le])
          (by omega)

/-- **Cells of the uniform grid in the auction game**: `Δ i ≥ (f₋/N)^(n−1)`. -/
theorem auction_uniformCostGrid_gridΔ_ge (h : AuctionHyp f n fm fp) {N : ℕ} (hN : 0 < N)
    {i : ℕ} (hi : i < N) :
    (fm / N) ^ (n - 1) ≤ (auctionGame h).gridΔ (uniformCostGrid N) i := by
  rw [(auctionGame_isStandard h).gridΔ_eq (uniformCostGrid_zero N) (uniformCostGrid_top hN)
    (fun k _ => uniformCostGrid_lt hN k) hi]
  exact primitiveA_uniformCostGrid_sub_ge h.hn h.hf h.hF1 h.hfm h.hlo hN hi

end MobiusPricingGames
