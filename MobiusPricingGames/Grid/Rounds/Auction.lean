/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import MobiusPricingGames.Grid.Rounds.AuctionGrid
import MobiusPricingGames.Grid.Rounds.Standard
import MobiusPricingGames.Grid.Rounds.StandardAuction

/-!
# Round complexity of grid learning in first-price procurement auctions

Paper: Proposition 2.3, Table 1, Corollary 3(b).
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set MeasureTheory

/-! ### The data of Algorithm 1 -/

/-- The number of grid cells `N(ε) = ⌈3 f₊/(f₋ ε)⌉₊`. -/
noncomputable def fpaCells (fm fp ε : ℝ) : ℕ := ⌈3 * fp / (fm * ε)⌉₊

/-- The floor `ℓ₀ = 1/(2(n−1)f₊)`. -/
noncomputable def fpaFloor (n : ℕ) (fp : ℝ) : ℝ := 1 / (2 * ((n : ℝ) - 1) * fp)

/-- The lower bound `d_N = (f₋/N)^(n−1)` of the cell weights of the uniform grid. -/
noncomputable def fpaMinCell (n : ℕ) (fm fp ε : ℝ) : ℝ := (fm / fpaCells fm fp ε) ^ (n - 1)

/-- The step `h = min ℓ₀ (ℓ₀² d_N)` (the CFL step for `R = 1`). -/
noncomputable def fpaStep (n : ℕ) (fm fp ε : ℝ) : ℝ :=
  min (fpaFloor n fp) (fpaFloor n fp ^ 2 * fpaMinCell n fm fp ε)

/-- The learning time `T(ε)` for `a = f₋^(n−1)`, `p = n − 1`, `R = 1`. -/
noncomputable def fpaTime (n : ℕ) (fm ε : ℝ) : ℝ := targetTime (fm ^ (n - 1)) ((n : ℝ) - 1) 1 ε

/-- The admissible noise level. -/
noncomputable def fpaNoise (n : ℕ) (fm ε : ℝ) : ℝ := targetNoise (fm ^ (n - 1)) ((n : ℝ) - 1) ε

/-- The number of rounds `M(ε) = ⌈T(ε) · max (1/ℓ₀) (1/(ℓ₀² d_N))⌉₊`. -/
noncomputable def fpaRounds (n : ℕ) (fm fp ε : ℝ) : ℕ :=
  ⌈fpaTime n fm ε * max (1 / fpaFloor n fp) (1 / (fpaFloor n fp ^ 2 * fpaMinCell n fm fp ε))⌉₊

/-- `T(ε)` for `n ≥ 3`. -/
theorem fpaTime_of_three_le {n : ℕ} (hn : 3 ≤ n) (fm ε : ℝ) :
    fpaTime n fm ε = ((3 / ε) ^ (n - 2) - 1) / (((n : ℝ) - 2) * (fm ^ (n - 1) / 2)) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : ((n : ℝ) - 1) ≠ 1 := by intro h; linarith
  have e1 : ((n : ℝ) - 1 - 1) = ((n - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]
    push_cast
    ring
  simp only [fpaTime, targetTime, ite_eq_right hp, mul_one, e1, Real.rpow_natCast]
  congr 1
  rw [← e1]
  ring

/-- `T(ε)` for `n = 2`. -/
theorem fpaTime_two (fm ε : ℝ) : fpaTime 2 fm ε = Real.log (3 / ε) / fm := by
  have hp : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  simp only [fpaTime, targetTime, hp, ite_true, mul_one]
  norm_num

/-- The number of rounds is `⌈T(ε)/h⌉₊`. -/
theorem fpaRounds_eq {n : ℕ} {fm fp ε : ℝ} (hℓ : 0 < fpaFloor n fp)
    (hd : 0 < fpaMinCell n fm fp ε) :
    fpaRounds n fm fp ε = ⌈fpaTime n fm ε / fpaStep n fm fp ε⌉₊ := by
  rw [fpaRounds, fpaStep, div_eq_mul_one_div (fpaTime n fm ε), one_div_min_eq hℓ (by positivity)]

/-! ### The constants of the auction game -/

variable {f : ℝ → ℝ} {n : ℕ} {fm fp : ℝ}

/-- `K = f₊/f₋` for the auction game. -/
theorem auctionGame_K (h : AuctionHyp f n fm fp) :
    ∀ x ∈ Ico (0 : ℝ) 1,
      (auctionGame h).B x * ∫ t in x..1, (auctionGame h).A t
        ≤ fp / fm * (auctionGame h).A x ^ 2 := by
  intro x hx
  have hK := firstPrice_K h.hn h.hf h.hF1 h.hfm h.hlo h.hhi (κ := 1) (Ico_subset_Icc_self hx)
  simp only [one_mul] at hK
  have hfp := h.fp_pos
  have hfm := h.hfm
  have hn0 : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast h.hn
    linarith
  have hle : ((n : ℝ) - 1) * fp / (n * fm) ≤ fp / fm := by
    rw [div_le_div_iff₀ (by positivity) hfm]
    nlinarith [mul_pos hfp hfm]
  exact hK.trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))

/-- The cost range of the auction game is `R = 1`. -/
theorem auctionGame_R (h : AuctionHyp f n fm fp) : (auctionGame h).R = 1 := by
  show (1 : ℝ) - 0 = 1
  ring

/-- The growth bound `A ≥ f₋^(n−1) w^(n−1)` of the auction game. -/
theorem auctionGame_growth (h : AuctionHyp f n fm fp) :
    ∀ x ∈ Ico (0 : ℝ) 1,
      fm ^ (n - 1) * (auctionGame h).w x ^ ((n : ℝ) - 1) ≤ (auctionGame h).A x := by
  intro x hx
  have hw : (auctionGame h).w x = 1 - x := rfl
  have e : ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by have := h.hn; omega)]
    simp
  rw [hw, e, Real.rpow_natCast]
  exact primitiveA_lower h.hf h.hF1 h.hfm h.hlo (Ico_subset_Icc_self hx)

/-- **Sortedness of the auction game** for the floor `ℓ₀ = 1/(2(n−1)f₊)`: `μ − 2ℓ₀X` is
nondecreasing on `[0,1]`. -/
theorem auctionGame_sorted (h : AuctionHyp f n fm fp) :
    MonotoneOn (fun x ↦ (auctionGame h).μ x - 2 * fpaFloor n fp * (auctionGame h).X x)
      (Icc 0 1) := by
  intro x hx y hy hxy
  have hX := (auctionGame h).X_sub_eq_integral hx.1 hxy hy.2
  have hK := auction_Bbar_pos h.hn h.hfm h.hlo h.hhi
  have hfp := h.fp_pos
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast h.hn
    linarith
  have hB : ∫ t in x..y, (auctionGame h).B t ≤ ((n : ℝ) - 1) * fp * (y - x) := by
    have := intervalIntegral.integral_mono_on hxy
      (intervalIntegrable_of_continuousOn01 (auctionGame h).hBc hx.1 hxy hy.2)
      (intervalIntegrable_const (c := ((n : ℝ) - 1) * fp))
      (fun t ht => by
        have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
        have := auctionB_le (n := n) (by have := h.hn; omega) h.hf h.hF1 h.hfm h.hlo h.hhi ht'
        rwa [auctionB_eq_primitiveB ht'] at this)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have hℓ : 2 * fpaFloor n fp * (((n : ℝ) - 1) * fp) = 1 := by
    unfold fpaFloor
    field_simp
  have hℓ0 : 0 ≤ 2 * fpaFloor n fp := by
    unfold fpaFloor
    positivity
  have h1 : 2 * fpaFloor n fp * ((auctionGame h).X y - (auctionGame h).X x) ≤ y - x := by
    calc 2 * fpaFloor n fp * ((auctionGame h).X y - (auctionGame h).X x)
        ≤ 2 * fpaFloor n fp * (((n : ℝ) - 1) * fp * (y - x)) :=
          mul_le_mul_of_nonneg_left (hX ▸ hB) hℓ0
      _ = (2 * fpaFloor n fp * (((n : ℝ) - 1) * fp)) * (y - x) := by ring
      _ = y - x := by rw [hℓ, one_mul]
  show x - 2 * fpaFloor n fp * (auctionGame h).X x ≤ y - 2 * fpaFloor n fp * (auctionGame h).X y
  linarith

/-! ### The cell weights of the auction game -/

/-- The cell weights `G.gridΔ` of the auction game are `aucGridΔ`: `Δ i = A i − A (i+1)`. -/
theorem auctionGame_gridΔ_eq (h : AuctionHyp f n fm fp) {N : ℕ} {c : ℕ → ℝ} (hc0 : c 0 = 0)
    (hcN : c N = 1) (hc : ∀ k < N, c k < c (k + 1)) {k : ℕ} (hk : k < N) :
    (auctionGame h).gridΔ c k = aucGridΔ f n c k :=
  (auctionGame_isStandard h).gridΔ_eq hc0 hcN hc hk

/-- The iterates only see the cell weights below `N`. -/
theorem gridIterP_congr_Δ {N : ℕ} {A Δ Δ' μ : ℕ → ℝ} {ℓ h : ℝ} {ξ : ℕ → ℕ → ℝ}
    {b₀ : ℕ → ℝ} (hΔ : ∀ k < N, Δ k = Δ' k) (m : ℕ) :
    gridIterP N A Δ μ ℓ h ξ b₀ m = gridIterP N A Δ' μ ℓ h ξ b₀ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [gridIterP_succ, gridIterP_succ, ih]
    funext k
    rcases lt_or_ge k N with hk | hk
    · rw [gridStepP_of_lt hk, gridStepP_of_lt hk]
      simp only [gridField, hΔ k hk]
    · rw [gridStepP_of_ge hk, gridStepP_of_ge hk]

/-! ### The complexity theorem for first-price auctions -/

/-- **Round complexity in first-price procurement auctions.**  For `n ≥ 2` bidders and a cost
density `f` with `0 < f₋ ≤ f ≤ f₊`, run Algorithm 1 (`gridIterP` with win weights
`A i = S(c i)^(n−1)`, cell weights `Δ i = A i − A (i+1)` and anchors `c i`) on the uniform grid
`c i = i/N(ε)`, `N(ε) = ⌈3f₊/(f₋ε)⌉₊`, with floor `ℓ₀ = 1/(2(n−1)f₊)`, step
`h = min ℓ₀ (ℓ₀² (f₋/N)^(n−1))`, noise `|ξ| ≤ η ≤ fpaNoise n f₋ ε` and a feasible start.  After
`M(ε) = fpaRounds n f₋ f₊ ε` rounds the iterate is within `ε` of the Bayes–Nash equilibrium
`β* = generalEquilibrium (primitiveA f n)` at every grid point. -/
theorem fpa_rounds (h : AuctionHyp f n fm fp) {ε : ℝ} (hε : 0 < ε) {η : ℝ}
    (hηε : η ≤ fpaNoise n fm ε) {ξ : ℕ → ℕ → ℝ}
    (hξ : ∀ m, ∀ k < fpaCells fm fp ε, |ξ m k| ≤ η) {b₀ : ℕ → ℝ}
    (hb₀ : ∀ k ≤ fpaCells fm fp ε, uniformCostGrid (fpaCells fm fp ε) k ≤ b₀ k ∧ b₀ k ≤ 1) :
    ∀ m : ℕ, fpaRounds n fm fp ε ≤ m → ∀ i ≤ fpaCells fm fp ε,
      |gridIterP (fpaCells fm fp ε) (aucGridA f n (uniformCostGrid (fpaCells fm fp ε)))
          (aucGridΔ f n (uniformCostGrid (fpaCells fm fp ε))) (uniformCostGrid (fpaCells fm fp ε))
          (fpaFloor n fp) (fpaStep n fm fp ε) ξ b₀ m i
        - generalEquilibrium (primitiveA f n) (uniformCostGrid (fpaCells fm fp ε) i)| ≤ ε := by
  intro m hm i hi
  set N := fpaCells fm fp ε with hNdef
  set c := uniformCostGrid N with hcdef
  have hfm := h.hfm
  have hfp := h.fp_pos
  obtain ⟨hfm1, hfp1⟩ := aucGrid_density_bounds_one h.hf h.hF1 h.hlo h.hhi
  have hfmfp := h.fm_le_fp
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h.hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hN : 0 < N := Nat.ceil_pos.2 (by positivity)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNge : 3 * fp / (fm * ε) ≤ N := Nat.le_ceil _
  have hc0 : c 0 = 0 := uniformCostGrid_zero N
  have hcN : c N = 1 := uniformCostGrid_top hN
  have hc : ∀ k < N, c k < c (k + 1) := fun k _ => uniformCostGrid_lt hN k
  have hG := auctionGame_isStandard h
  -- the floor, the minimal cell and the step
  have hℓ₀ : 0 < fpaFloor n fp := by
    unfold fpaFloor
    positivity
  have hℓ₀half : fpaFloor n fp * ((n : ℝ) - 1) ≤ 1 / 2 := by
    unfold fpaFloor
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hℓ₀1 : fpaFloor n fp ≤ 1 / 2 := by
    have : fpaFloor n fp * 1 ≤ fpaFloor n fp * ((n : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hℓ₀.le
    linarith
  have hd : 0 < fpaMinCell n fm fp ε := by
    unfold fpaMinCell
    positivity
  have hdΔ : ∀ k < N, fpaMinCell n fm fp ε ≤ (auctionGame h).gridΔ c k :=
    fun k hk => auction_uniformCostGrid_gridΔ_ge h hN hk
  obtain ⟨hhpos, hhℓ, hcfl⟩ := cfl_min_step (R := 1) hℓ₀ hd one_pos hdΔ
  rw [div_one] at hhpos hhℓ hcfl
  have hstep : min (fpaFloor n fp) (fpaFloor n fp ^ 2 * fpaMinCell n fm fp ε)
      = fpaStep n fm fp ε := rfl
  rw [hstep] at hhpos hhℓ hcfl
  -- the side conditions
  have ha : 0 < fm ^ (n - 1) := pow_pos hfm _
  have ha1 : fm ^ (n - 1) ≤ 1 := pow_le_one₀ hfm.le hfm1
  have hp : (1 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  have hℓa : fpaFloor n fp * fm ^ (n - 1) * (1 : ℝ) ^ ((n : ℝ) - 1 - 1) ≤ 1 := by
    rw [Real.one_rpow, mul_one]
    nlinarith [mul_le_mul_of_nonneg_left ha1 hℓ₀.le]
  have hha : fpaStep n fm fp ε * fm ^ (n - 1) * ((n : ℝ) - 1) * (1 : ℝ) ^ ((n : ℝ) - 1 - 1)
      ≤ 1 := by
    rw [Real.one_rpow, mul_one]
    have h1 : fpaStep n fm fp ε * ((n : ℝ) - 1) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right hhℓ hn1.le).trans hℓ₀half
    have h2 : 0 ≤ fpaStep n fm fp ε * ((n : ℝ) - 1) := mul_nonneg hhpos.le hn1.le
    nlinarith [mul_le_mul_of_nonneg_left ha1 h2]
  -- the discretization error
  have hmesh : ∀ k < N, c (k + 1) - c k ≤ 1 / N := fun k _ => (uniformCostGrid_succ_sub N k).le
  have hdisc : 1 * max 1 (fp / fm) * (1 / (N : ℝ)) ≤ ε / 3 := by
    rw [max_eq_right ((one_le_div hfm).2 hfmfp), one_mul, div_mul_div_comm, mul_one,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [div_le_iff₀ (by positivity)] at hNge
    nlinarith
  -- the number of rounds
  have hm' : ⌈targetTime (fm ^ (n - 1)) ((n : ℝ) - 1) 1 ε / fpaStep n fm fp ε⌉₊ ≤ m := by
    rw [← fpaTime, ← fpaRounds_eq hℓ₀ hd]
    exact hm
  have hμL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |(auctionGame h).μ x - (auctionGame h).μ y| ≤ 1 * |x - y| := fun x _ y _ => by
    rw [one_mul]
    exact le_rfl
  have hb₀' : ∀ k ≤ N, (auctionGame h).μ (c k) ≤ b₀ k ∧ b₀ k ≤ (auctionGame h).μ 1 := hb₀
  have key := standard_rounds_target (auctionGame h) hG zero_le_one hμL (auctionGame_K h) hℓ₀
    (auctionGame_sorted h) ha hp (auctionGame_growth h) (auctionGame_R h).le hℓa hc0 hcN hc
    hmesh hhpos hhℓ hcfl hha hε hdisc hηε hξ hb₀' m hm' i hi
  have hci := grid_mem_Icc hc0 hcN hc hi
  rw [gridIterP_congr_Δ (fun k hk => auctionGame_gridΔ_eq h hc0 hcN hc hk)] at key
  rw [h.rest_eq hci, AuctionHyp.auctionEq_eq_generalEquilibrium hci] at key
  exact key

/-! ### The order of the number of rounds -/

/-- The constant of the bound `M(ε) ≤ C ε^(−(2n−3)) + 1` for `n ≥ 3`:
`C = 2 · 3^(n−2) · 4^n (n−1)² f₊^(n+1) / ((n−2) f₋^(3(n−1)))`. -/
noncomputable def fpaRoundsConst (n : ℕ) (fm fp : ℝ) : ℝ :=
  2 * 3 ^ (n - 2) * 4 ^ n * ((n : ℝ) - 1) ^ 2 * fp ^ (n + 1)
    / (((n : ℝ) - 2) * fm ^ (3 * (n - 1)))

/-- The grid size: `N(ε) ≤ 4 f₊/(f₋ ε)` for `ε ≤ 1`. -/
theorem fpaCells_le (h : AuctionHyp f n fm fp) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (fpaCells fm fp ε : ℝ) ≤ 4 * fp * (1 / ε) / fm := by
  have hfm := h.hfm
  have hfmfp := h.fm_le_fp
  have hu1 : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
  have hNlt : (fpaCells fm fp ε : ℝ) < 3 * fp / (fm * ε) + 1 :=
    Nat.ceil_lt_add_one (by have := h.fp_pos; positivity)
  have hfpu : 1 ≤ fp * (1 / ε) / fm := by
    rw [le_div_iff₀ hfm, one_mul]
    nlinarith
  have e : 3 * fp / (fm * ε) = 3 * (fp * (1 / ε) / fm) := by field_simp
  have e2 : 4 * fp * (1 / ε) / fm = 4 * (fp * (1 / ε) / fm) := by ring
  rw [e] at hNlt
  rw [e2]
  linarith

/-- **`M(ε) = O(ε^(−(2n−3)))` for `n ≥ 3`**: for `0 < ε ≤ 1`,
`M(ε) ≤ C ε^(−(2n−3)) + 1` with `C = fpaRoundsConst n f₋ f₊`. -/
theorem fpaRounds_le_of_three_le (h : AuctionHyp f n fm fp) (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    (fpaRounds n fm fp ε : ℝ) ≤ fpaRoundsConst n fm fp * (1 / ε) ^ (2 * n - 3) + 1 := by
  have hfm := h.hfm
  have hfp := h.fp_pos
  obtain ⟨hfm1, hfp1⟩ := aucGrid_density_bounds_one h.hf h.hF1 h.hlo h.hhi
  have hN := fpaCells_le h hε hε1
  have hN0 : (0 : ℝ) < fpaCells fm fp ε := by
    have : 0 < fpaCells fm fp ε := Nat.ceil_pos.2 (by positivity)
    exact_mod_cast this
  set u := 1 / ε with hu
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ hε]; linarith
  have hu0 : 0 < u := by positivity
  set N := fpaCells fm fp ε with hNdef
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
  have e1 : j + 3 - 2 = j + 1 := by omega
  have e2 : j + 3 - 1 = j + 2 := by omega
  have e3 : 2 * (j + 3) - 3 = 2 * j + 3 := by omega
  have hcast1 : ((j + 3 : ℕ) : ℝ) - 2 = (j : ℝ) + 1 := by push_cast; ring
  have hcast2 : ((j + 3 : ℕ) : ℝ) - 1 = (j : ℝ) + 2 := by push_cast; ring
  -- the learning time
  have hT := fpaTime_of_three_le hn fm ε
  rw [e1, e2, hcast1] at hT
  have h3u : (3 / ε) ^ (j + 1) = 3 ^ (j + 1) * u ^ (j + 1) := by
    rw [← mul_pow, hu]
    congr 1
    ring
  have h3u1 : 1 ≤ (3 / ε) ^ (j + 1) := by
    rw [h3u]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hu1)
  have hT0 : 0 ≤ fpaTime (j + 3) fm ε := by
    rw [hT]
    exact div_nonneg (by linarith) (by positivity)
  have hTle : fpaTime (j + 3) fm ε
      ≤ 2 * 3 ^ (j + 1) * u ^ (j + 1) / (((j : ℝ) + 1) * fm ^ (j + 2)) := by
    have hD : 0 < ((j : ℝ) + 1) * fm ^ (j + 2) := by positivity
    rw [hT, h3u, div_le_div_iff₀ (by positivity) hD]
    have h1 : (3 ^ (j + 1) * u ^ (j + 1) - 1) * (((j : ℝ) + 1) * fm ^ (j + 2))
        ≤ 3 ^ (j + 1) * u ^ (j + 1) * (((j : ℝ) + 1) * fm ^ (j + 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) hD.le
    have e : 2 * 3 ^ (j + 1) * u ^ (j + 1) * (((j : ℝ) + 1) * (fm ^ (j + 2) / 2))
        = 3 ^ (j + 1) * u ^ (j + 1) * (((j : ℝ) + 1) * fm ^ (j + 2)) := by ring
    linarith
  -- the inverse step `max (1/ℓ₀) (1/(ℓ₀² d))`
  have hℓinv : 1 / fpaFloor (j + 3) fp = 2 * ((j : ℝ) + 2) * fp := by
    rw [fpaFloor, one_div_one_div, hcast2]
  have hdinv : 1 / (fpaFloor (j + 3) fp ^ 2 * fpaMinCell (j + 3) fm fp ε)
      = 4 * ((j : ℝ) + 2) ^ 2 * fp ^ 2 * ((N : ℝ) / fm) ^ (j + 2) := by
    have hNne : (N : ℝ) ≠ 0 := hN0.ne'
    rw [fpaFloor, fpaMinCell, e2, hcast2, ← hNdef]
    simp only [div_pow]
    field_simp
    norm_num
  have hQ1 : 1 ≤ (4 * fp * u) ^ (j + 2) / (fm ^ 2) ^ (j + 2) := by
    rw [← div_pow]
    apply one_le_pow₀
    rw [le_div_iff₀ (by positivity), one_mul]
    have h1 : fm ^ 2 ≤ 1 := pow_le_one₀ hfm.le hfm1
    nlinarith
  have hjfp : 1 ≤ ((j : ℝ) + 2) * fp := by
    have : (1 : ℝ) ≤ (j : ℝ) + 2 := by have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith
    nlinarith
  have hmax : max (1 / fpaFloor (j + 3) fp)
      (1 / (fpaFloor (j + 3) fp ^ 2 * fpaMinCell (j + 3) fm fp ε))
      ≤ 4 * ((j : ℝ) + 2) ^ 2 * fp ^ 2 * ((4 * fp * u) ^ (j + 2) / (fm ^ 2) ^ (j + 2)) := by
    apply max_le
    · rw [hℓinv]
      have h4 : 0 ≤ 4 * ((j : ℝ) + 2) ^ 2 * fp ^ 2 := by positivity
      calc 2 * ((j : ℝ) + 2) * fp ≤ 4 * ((j : ℝ) + 2) ^ 2 * fp ^ 2 := by nlinarith
        _ = 4 * ((j : ℝ) + 2) ^ 2 * fp ^ 2 * 1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hQ1 h4
    · rw [hdinv, ← div_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      rw [div_le_div_iff₀ hfm (by positivity)]
      have := mul_le_mul_of_nonneg_right hN (by positivity : (0 : ℝ) ≤ fm ^ 2)
      calc (N : ℝ) * fm ^ 2 ≤ 4 * fp * u / fm * fm ^ 2 := this
        _ = 4 * fp * u * fm := by field_simp
  have hmax0 : 0 ≤ max (1 / fpaFloor (j + 3) fp)
      (1 / (fpaFloor (j + 3) fp ^ 2 * fpaMinCell (j + 3) fm fp ε)) :=
    le_trans (by rw [hℓinv]; positivity) (le_max_left _ _)
  have hprod : fpaTime (j + 3) fm ε * max (1 / fpaFloor (j + 3) fp)
      (1 / (fpaFloor (j + 3) fp ^ 2 * fpaMinCell (j + 3) fm fp ε))
      ≤ fpaRoundsConst (j + 3) fm fp * u ^ (2 * j + 3) := by
    calc _ ≤ 2 * 3 ^ (j + 1) * u ^ (j + 1) / (((j : ℝ) + 1) * fm ^ (j + 2))
          * (4 * ((j : ℝ) + 2) ^ 2 * fp ^ 2 * ((4 * fp * u) ^ (j + 2) / (fm ^ 2) ^ (j + 2))) :=
          mul_le_mul hTle hmax hmax0 (by positivity)
      _ = fpaRoundsConst (j + 3) fm fp * u ^ (2 * j + 3) := by
          simp only [fpaRoundsConst, e1, e2]
          rw [hcast1, hcast2, ← pow_mul, mul_div_assoc', div_mul_div_comm, div_mul_eq_mul_div,
            div_eq_div_iff (by positivity) (by positivity)]
          ring
  have hceil := Nat.ceil_lt_add_one (mul_nonneg hT0 hmax0)
  rw [fpaRounds, e3]
  linarith

/-- **`M(ε) = O(ε^(−1) log(1/ε))` for `n = 2`**: for `0 < ε ≤ 1`,
`M(ε) ≤ 16 (f₊/f₋)³ log(3/ε)/ε + 1`. -/
theorem fpaRounds_le_two (h : AuctionHyp f 2 fm fp) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (fpaRounds 2 fm fp ε : ℝ) ≤ 16 * fp ^ 3 / fm ^ 3 * (Real.log (3 / ε) / ε) + 1 := by
  have hfm := h.hfm
  have hfp := h.fp_pos
  obtain ⟨hfm1, hfp1⟩ := aucGrid_density_bounds_one h.hf h.hF1 h.hlo h.hhi
  have hN := fpaCells_le h hε hε1
  set u := 1 / ε with hu
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ hε]; linarith
  have hu0 : 0 < u := by positivity
  set N := fpaCells fm fp ε with hNdef
  have hlog : 0 ≤ Real.log (3 / ε) :=
    Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hT : fpaTime 2 fm ε = Real.log (3 / ε) / fm := fpaTime_two fm ε
  have hT0 : 0 ≤ fpaTime 2 fm ε := by rw [hT]; positivity
  have hcast : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  have hℓinv : 1 / fpaFloor 2 fp = 2 * fp := by
    rw [fpaFloor, one_div_one_div, hcast, mul_one]
  have hdinv : 1 / (fpaFloor 2 fp ^ 2 * fpaMinCell 2 fm fp ε) = 4 * fp ^ 2 * ((N : ℝ) / fm) := by
    rw [fpaFloor, fpaMinCell, hcast, ← hNdef]
    norm_num
    field_simp
    ring
  have hmax : max (1 / fpaFloor 2 fp) (1 / (fpaFloor 2 fp ^ 2 * fpaMinCell 2 fm fp ε))
      ≤ 16 * fp ^ 3 * u / fm ^ 2 := by
    apply max_le
    · rw [hℓinv, le_div_iff₀ (by positivity)]
      have h1 : fm ^ 2 ≤ 1 := pow_le_one₀ hfm.le hfm1
      have h2 : 1 ≤ fp ^ 2 := one_le_pow₀ hfp1
      have h3 : 2 * fp * fm ^ 2 ≤ 2 * fp := by nlinarith
      have h5 : fp ≤ fp ^ 3 := by nlinarith
      have h6 : fp ^ 3 ≤ fp ^ 3 * u := le_mul_of_one_le_right (by positivity) hu1
      linarith
    · rw [hdinv]
      calc 4 * fp ^ 2 * ((N : ℝ) / fm) ≤ 4 * fp ^ 2 * (4 * fp * u / fm / fm) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hN hfm.le) (by positivity)
        _ = 16 * fp ^ 3 * u / fm ^ 2 := by field_simp; ring
  have hmax0 : 0 ≤ max (1 / fpaFloor 2 fp) (1 / (fpaFloor 2 fp ^ 2 * fpaMinCell 2 fm fp ε)) :=
    le_trans (by rw [hℓinv]; positivity) (le_max_left _ _)
  have hprod : fpaTime 2 fm ε * max (1 / fpaFloor 2 fp)
      (1 / (fpaFloor 2 fp ^ 2 * fpaMinCell 2 fm fp ε))
      ≤ 16 * fp ^ 3 / fm ^ 3 * (Real.log (3 / ε) / ε) := by
    calc _ ≤ Real.log (3 / ε) / fm * (16 * fp ^ 3 * u / fm ^ 2) :=
          mul_le_mul (le_of_eq hT) hmax hmax0 (by positivity)
      _ = 16 * fp ^ 3 / fm ^ 3 * (Real.log (3 / ε) / ε) := by
          rw [hu]
          field_simp
  have hceil := Nat.ceil_lt_add_one (mul_nonneg hT0 hmax0)
  rw [fpaRounds]
  linarith

end MobiusPricingGames
