/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Grid.Consistency

/-!
# Standard Möbius pricing games
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set MeasureTheory

/-- A function continuous on `[0,1]` is integrable on every `[x, y] ⊆ [0,1]`. -/
theorem intervalIntegrable_of_continuousOn01 {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : IntervalIntegrable g volume x y :=
  (hg.mono (by rw [uIcc_of_le hxy]; exact Icc_subset_Icc hx hy)).intervalIntegrable

namespace PricingGame

variable (G : PricingGame)

/-- A game is *standard* if `A` is the remaining loss mass: `A c = X 1 − X c` on `[0,1]`. -/
def IsStandard : Prop := ∀ c ∈ Icc (0 : ℝ) 1, G.A c = G.X 1 - G.X c

/-! ### Elementary facts -/

/-- `B ≥ 0` on all of `[0,1]` (at `1` by continuity). -/
theorem B_nonneg_Icc {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : 0 ≤ G.B c := by
  have h := le_on_closure (s := Ico (0 : ℝ) 1) (f := fun _ => (0 : ℝ)) (g := G.B)
    (fun x hx => (G.hBpos x hx).le) continuousOn_const
    (by rw [closure_Ico zero_ne_one]; exact G.hBc)
  rw [closure_Ico zero_ne_one] at h
  exact h hc

/-- Increments of the loss coordinate: `X y − X x = ∫_x^y B` for `0 ≤ x ≤ y ≤ 1`. -/
theorem X_sub_eq_integral {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    G.X y - G.X x = ∫ t in x..y, G.B t := by
  have hc := ext01_continuous G.hBc
  have h := intervalIntegral.integral_interval_sub_left (μ := volume)
    (hc.intervalIntegrable 0 y) (hc.intervalIntegrable 0 x)
  show (∫ t in (0 : ℝ)..y, ext01 G.B t) - ∫ t in (0 : ℝ)..x, ext01 G.B t = _
  rw [h]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hxy] at ht
  exact ext01_eq G.B ⟨hx.trans ht.1, ht.2.trans hy⟩

variable {G}

/-- In a standard game the direct effect vanishes at the top type. -/
theorem IsStandard.A_one (hG : G.IsStandard) : G.A 1 = 0 := by
  rw [hG 1 ⟨zero_le_one, le_rfl⟩, sub_self]

/-- In a standard game `A c = ∫_c^1 B`. -/
theorem IsStandard.A_eq_integral (hG : G.IsStandard) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    G.A c = ∫ t in c..1, G.B t := by
  rw [hG c hc, G.X_sub_eq_integral hc.1 hc.2 le_rfl]

/-- In a standard game `A' = −B` in the interior of `[0,1]`. -/
theorem IsStandard.A_hasDerivAt (hG : G.IsStandard) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt G.A (-G.B c) c := by
  have h1 : HasDerivAt (fun x => G.X 1 - G.X x) (-ext01 G.B c) c :=
    (lossCoord_hasDerivAt G.hBc c).const_sub _
  rw [ext01_eq G.B (Ioo_subset_Icc_self hc)] at h1
  apply h1.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hc.1 hc.2] with x hx
  exact hG x hx

/-! ### The closed form of the rest point -/

/-- **Closed form of the rest point** (product form): in a standard game,
`A c · β*(c) = ∫_c^1 B μ` for `c ∈ [0,1]`. -/
theorem IsStandard.A_mul_rest (hG : G.IsStandard) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    G.A c * G.rest c = ∫ t in c..1, G.B t * G.μ t := by
  set g : ℝ → ℝ := fun t => ext01 G.B t * ext01 G.μ t with hg
  have hgc : Continuous g := (ext01_continuous G.hBc).mul (ext01_continuous G.hμc)
  have hint : ∀ x ∈ Icc (0 : ℝ) 1, ∫ t in x..1, G.B t * G.μ t = ∫ t in x..1, g t := by
    intro x hx
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hx.2] at ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans ht.1, ht.2⟩
    simp only [hg, ext01_eq _ ht']
  have hQ : ∀ x, HasDerivAt (fun x => ∫ t in x..1, g t) (-g x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_left (hgc.intervalIntegrable _ _)
      (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt
  set P : ℝ → ℝ := fun x => G.A x * G.rest x - ∫ t in x..1, g t with hP
  have hPc : ContinuousOn P (Icc 0 1) :=
    (G.hAc.mul G.rest_continuous.continuousOn).sub
      (continuous_iff_continuousAt.2 fun x => (hQ x).continuousAt).continuousOn
  have hPd : ∀ x ∈ interior (Icc (0 : ℝ) 1), HasDerivWithinAt P 0 (interior (Icc 0 1)) x := by
    intro x hx
    rw [interior_Icc] at hx
    have hx' : x ∈ Ico (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    have hApos := G.hApos x hx'
    have h := ((hG.A_hasDerivAt hx).mul (G.rest_hasDerivAt hx')).sub (hQ x)
    have hgx : g x = G.B x * G.μ x := by
      simp only [hg, ext01_eq _ (Ioo_subset_Icc_self hx)]
    refine (h.congr_deriv ?_).hasDerivWithinAt
    rw [hgx]
    field_simp
    ring
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hPc hPd
    (fun _ _ => le_rfl)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hPc hPd
    (fun _ _ => le_rfl)
  have h1 : P 1 = 0 := by simp [hP, hG.A_one]
  have hle := hmono hc ⟨zero_le_one, le_rfl⟩ hc.2
  have hge := hanti hc ⟨zero_le_one, le_rfl⟩ hc.2
  have hP0 : P c = 0 := le_antisymm (h1 ▸ hle) (h1 ▸ hge)
  rw [hint c hc]
  simp only [hP] at hP0
  linarith

/-! ### Grid consistency with an explicit constant -/

/-- In a standard game the cell weights are the decrements of `A`: `Δ k = A k − A (k+1)`. -/
theorem IsStandard.gridΔ_eq (hG : G.IsStandard) {N : ℕ} {c : ℕ → ℝ} (hc0 : c 0 = 0)
    (hcN : c N = 1) (hc : ∀ k < N, c k < c (k + 1)) {k : ℕ} (hk : k < N) :
    G.gridΔ c k = G.gridA c k - G.gridA c (k + 1) := by
  have h0 := grid_mem_Icc hc0 hcN hc hk.le
  have h1 := grid_mem_Icc hc0 hcN hc (Nat.succ_le_of_lt hk)
  simp only [PricingGame.gridΔ, PricingGame.gridA, hG _ h0, hG _ h1]
  ring

/-- The rest-point flux through a cell: `A x β*(x) − A y β*(y) = ∫_x^y B μ`. -/
theorem IsStandard.cell_integral (hG : G.IsStandard) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 1) :
    G.A x * G.rest x - G.A y * G.rest y = ∫ t in x..y, G.B t * G.μ t := by
  rw [hG.A_mul_rest ⟨hx, hxy.trans hy⟩, hG.A_mul_rest ⟨hx.trans hxy, hy⟩]
  have hBμ : ContinuousOn (fun t => G.B t * G.μ t) (Icc 0 1) := G.hBc.mul G.hμc
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_continuousOn01 hBμ hx hxy hy)
    (intervalIntegrable_of_continuousOn01 hBμ (hx.trans hxy) hy le_rfl)]
  ring

variable (G) in
/-- On a cell, `∫ B μ` lies between `μ x ∫ B` and `μ y ∫ B`. -/
theorem cell_integral_bounds {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    G.μ x * ∫ t in x..y, G.B t ≤ ∫ t in x..y, G.B t * G.μ t ∧
      ∫ t in x..y, G.B t * G.μ t ≤ G.μ y * ∫ t in x..y, G.B t := by
  have hB := intervalIntegrable_of_continuousOn01 G.hBc hx hxy hy
  have hBμ := intervalIntegrable_of_continuousOn01 (G.hBc.mul G.hμc) hx hxy hy
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx, hxy.trans hy⟩
  have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hx.trans hxy, hy⟩
  rw [mul_comm (G.μ x), mul_comm (G.μ y), ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_mul_const]
  constructor
  · apply intervalIntegral.integral_mono_on hxy (hB.mul_const _) hBμ
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨hx.trans ht.1, ht.2.trans hy⟩
    exact mul_le_mul_of_nonneg_left (G.hμ hxI ht' ht.1) (G.B_nonneg_Icc ht')
  · apply intervalIntegral.integral_mono_on hxy hBμ (hB.mul_const _)
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨hx.trans ht.1, ht.2.trans hy⟩
    exact mul_le_mul_of_nonneg_left (G.hμ ht' hyI ht.2) (G.B_nonneg_Icc ht')

/-- **Grid consistency with an explicit constant.**  In a standard game, on every grid
`0 = c 0 < ⋯ < c N = 1` on which the increments of the rest point and of the anchor are at
most `M`, the unfloored grid rest point is within `M` of `β*` at every grid point. -/
theorem gridRest_error_standard (hG : G.IsStandard) {N : ℕ} {c : ℕ → ℝ}
    (hc0 : c 0 = 0) (hcN : c N = 1) (hc : ∀ k < N, c k < c (k + 1)) {M : ℝ}
    (hβM : ∀ j < N, G.rest (c (j + 1)) - G.rest (c j) ≤ M)
    (hμM : ∀ j < N, G.μ (c (j + 1)) - G.μ (c j) ≤ M) :
    ∀ i ≤ N, |gridRestP N (G.gridA c) (G.gridΔ c) (G.gridμ c) 0 i - G.rest (c i)| ≤ M := by
  have hA := G.gridA_nonneg hc0 hcN hc
  have hΔ := G.gridΔ_pos hc0 hcN hc
  have hμ := G.gridμ_mono hc0 hcN hc
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · rw [hc0] at hcN
      exact absurd hcN zero_ne_one
    · exact h
  have hM : 0 ≤ M := (sub_nonneg.2 (hμ 0 hN)).trans (hμM 0 hN)
  refine grid_down_induction ?_ fun j hj ih => ?_
  · rw [gridRestP_top, G.gridμ_top hcN, hcN, G.rest_one, sub_self, abs_zero]
    exact hM
  have hcj := grid_mem_Icc hc0 hcN hc hj.le
  have hcj1 := grid_mem_Icc hc0 hcN hc (Nat.succ_le_of_lt hj)
  have hcc := (hc j hj).le
  have hdpos := hΔ j hj
  have hd : G.gridΔ c j = ∫ t in c j..c (j + 1), G.B t :=
    G.X_sub_eq_integral hcj.1 hcc hcj1.2
  have hd' := hG.gridΔ_eq hc0 hcN hc hj
  have hI : G.gridA c j * G.rest (c j) - G.gridA c (j + 1) * G.rest (c (j + 1))
      = ∫ t in c j..c (j + 1), G.B t * G.μ t := hG.cell_integral hcj.1 hcc hcj1.2
  have hIb := G.cell_integral_bounds hcj.1 hcc hcj1.2
  rw [← hd] at hIb
  have hβ0 : G.rest (c j) ≤ G.rest (c (j + 1)) := G.rest_monotoneOn hcj hcj1 hcc
  have hβ1 := hβM j hj
  have hμ1 := hμM j hj
  have hμj : G.gridμ c j = G.μ (c j) := rfl
  have hrec : (G.gridA c j + G.gridΔ c j) * gridRestP N (G.gridA c) (G.gridΔ c) (G.gridμ c) 0 j
      = G.gridA c j * gridRestP N (G.gridA c) (G.gridΔ c) (G.gridμ c) 0 (j + 1)
        + G.gridΔ c j * G.μ (c j) := by
    rw [gridRestP_zero_of_lt hA hΔ hμ hj, hμj]
    have hpos : G.gridA c j + G.gridΔ c j ≠ 0 := by linarith [hA j hj.le]
    field_simp
  set a := G.gridA c j with ha
  set a' := G.gridA c (j + 1) with ha'
  set d := G.gridΔ c j with hd_def
  set I := ∫ t in c j..c (j + 1), G.B t * G.μ t with hI_def
  set β := G.rest (c j) with hβ_def
  set β' := G.rest (c (j + 1)) with hβ'_def
  refine grid_abs_le_of_convex_step (hA j hj.le) hdpos
    (τ := ((a + d) * β - a * β' - d * G.μ (c j)) / d) ?_ ih ?_
  · have hτd : d * (((a + d) * β - a * β' - d * G.μ (c j)) / d)
        = (a + d) * β - a * β' - d * G.μ (c j) := by
      field_simp
    rw [hτd]
    linear_combination hrec
  · have e1 : (a + d) * β - a * β' - d * G.μ (c j) = (I - d * G.μ (c j)) - d * (β' - β) := by
      linear_combination hI + β' * hd'
    have h1 : d * (β' - β) ≤ d * M := mul_le_mul_of_nonneg_left hβ1 hdpos.le
    have h2 : 0 ≤ d * (β' - β) := mul_nonneg hdpos.le (sub_nonneg.2 hβ0)
    have h3 : d * (G.μ (c (j + 1)) - G.μ (c j)) ≤ d * M := mul_le_mul_of_nonneg_left hμ1 hdpos.le
    rw [abs_div, abs_of_pos hdpos, div_le_iff₀ hdpos, abs_le, e1]
    constructor <;> nlinarith [hIb.1, hIb.2]

/-! ### Lipschitz rest point -/

/-- **Integration by parts**: `∫_c^1 B(t)(t − c) dt = ∫_c^1 A` in a standard game. -/
theorem IsStandard.integral_B_mul_sub (hG : G.IsStandard) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ∫ t in c..1, G.B t * (t - c) = ∫ t in c..1, G.A t := by
  have hB : IntervalIntegrable (fun t => G.B t * (t - c)) volume c 1 :=
    intervalIntegrable_of_continuousOn01 (G.hBc.mul (continuousOn_id.sub continuousOn_const))
      hc.1 hc.2 le_rfl
  have hA : IntervalIntegrable G.A volume c 1 :=
    intervalIntegrable_of_continuousOn01 G.hAc hc.1 hc.2 le_rfl
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun t => -(G.A t * (t - c))) (f' := fun t => G.B t * (t - c) - G.A t) hc.2
    ((G.hAc.mono (Icc_subset_Icc hc.1 le_rfl)).mul
      (continuousOn_id.sub continuousOn_const)).neg
    (fun t ht => by
      have h := ((hG.A_hasDerivAt ⟨hc.1.trans_lt ht.1, ht.2⟩).mul
        ((hasDerivAt_id' t).sub_const c)).neg
      show HasDerivAt (fun t => -(G.A t * (t - c))) (G.B t * (t - c) - G.A t) t
      exact h.congr_deriv (by ring))
    (hB.sub hA)
  rw [intervalIntegral.integral_sub hB hA, hG.A_one] at hFTC
  simp only [zero_mul, neg_zero, sub_self, mul_zero] at hFTC
  linarith

/-- The markup bound: `A c (β*(c) − μ(c)) ≤ L ∫_c^1 A` for an `L`-Lipschitz anchor. -/
theorem IsStandard.A_mul_markup_le (hG : G.IsStandard) {L : ℝ}
    (hμL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |G.μ x - G.μ y| ≤ L * |x - y|)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    G.A c * (G.rest c - G.μ c) ≤ L * ∫ t in c..1, G.A t := by
  have hB := intervalIntegrable_of_continuousOn01 G.hBc hc.1 hc.2 le_rfl
  have hBμ : IntervalIntegrable (fun t => G.B t * G.μ t) volume c 1 :=
    intervalIntegrable_of_continuousOn01 (G.hBc.mul G.hμc) hc.1 hc.2 le_rfl
  have h1 : G.A c * (G.rest c - G.μ c) = ∫ t in c..1, G.B t * (G.μ t - G.μ c) := by
    rw [mul_sub, hG.A_mul_rest hc, hG.A_eq_integral hc, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_sub hBμ (hB.mul_const _)]
    congr 1
    ext t
    ring
  rw [h1, ← hG.integral_B_mul_sub hc, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hc.2
  · exact intervalIntegrable_of_continuousOn01 (G.hBc.mul (G.hμc.sub continuousOn_const))
      hc.1 hc.2 le_rfl
  · exact (intervalIntegrable_of_continuousOn01
      (G.hBc.mul (continuousOn_id.sub continuousOn_const)) hc.1 hc.2 le_rfl).const_mul _
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨hc.1.trans ht.1, ht.2⟩
  have hμt := hμL t ht' c hc
  rw [abs_of_nonneg (sub_nonneg.2 ht.1)] at hμt
  calc G.B t * (G.μ t - G.μ c) ≤ G.B t * (L * (t - c)) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hμt) (G.B_nonneg_Icc ht')
    _ = L * (G.B t * (t - c)) := by ring

/-- The slope bound `β*' ≤ L K` on `[0,1)`. -/
theorem IsStandard.rest_deriv_le (hG : G.IsStandard) {L K : ℝ} (hL : 0 ≤ L)
    (hμL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |G.μ x - G.μ y| ≤ L * |x - y|)
    (hBK : ∀ c ∈ Ico (0 : ℝ) 1, G.B c * ∫ t in c..1, G.A t ≤ K * G.A c ^ 2)
    {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) :
    G.B c / G.A c * (G.rest c - G.μ c) ≤ L * K := by
  have hA := G.hApos c hc
  have hB := (G.hBpos c hc).le
  have h1 := hG.A_mul_markup_le hμL (Ico_subset_Icc_self hc)
  have h2 := hBK c hc
  have h3 : G.B c * (G.A c * (G.rest c - G.μ c)) ≤ G.B c * (L * ∫ t in c..1, G.A t) :=
    mul_le_mul_of_nonneg_left h1 hB
  have h4 : G.B c * (L * ∫ t in c..1, G.A t) ≤ L * (K * G.A c ^ 2) := by
    calc G.B c * (L * ∫ t in c..1, G.A t) = L * (G.B c * ∫ t in c..1, G.A t) := by ring
      _ ≤ L * (K * G.A c ^ 2) := mul_le_mul_of_nonneg_left h2 hL
  rw [div_mul_eq_mul_div, div_le_iff₀ hA]
  have h5 : G.A c * (G.B c * (G.rest c - G.μ c)) ≤ G.A c * (L * K * G.A c) := by
    nlinarith
  exact le_of_mul_le_mul_left h5 hA

/-- **Lipschitz rest point.**  In a standard game with an `L`-Lipschitz anchor and
`B c ∫_c^1 A ≤ K A(c)²` on `[0,1)`, `β*(y) − β*(x) ≤ L K (y − x)` for `0 ≤ x ≤ y ≤ 1`. -/
theorem rest_lipschitz_standard (hG : G.IsStandard) {L K : ℝ} (hL : 0 ≤ L)
    (hμL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |G.μ x - G.μ y| ≤ L * |x - y|)
    (hBK : ∀ c ∈ Ico (0 : ℝ) 1, G.B c * ∫ t in c..1, G.A t ≤ K * G.A c ^ 2)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    G.rest y - G.rest x ≤ L * K * (y - x) := by
  apply (convex_Icc x y).image_sub_le_mul_sub_of_deriv_le G.rest_continuous.continuousOn
  · intro t ht
    rw [interior_Icc] at ht
    exact (G.rest_hasDerivAt ⟨hx.trans ht.1.le, ht.2.trans_le hy⟩).differentiableAt
      |>.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨hx.trans ht.1.le, ht.2.trans_le hy⟩
    rw [(G.rest_hasDerivAt ht').deriv]
    exact hG.rest_deriv_le hL hμL hBK ht'
  · exact left_mem_Icc.2 hxy
  · exact right_mem_Icc.2 hxy
  · exact hxy

/-- **Grid error `≤ L max 1 K · mesh`.**  In a standard game with an `L`-Lipschitz anchor and
`B c ∫_c^1 A ≤ K A(c)²`, the unfloored grid rest point on a grid of mesh `≤ δ` is within
`L max 1 K δ` of `β*`. -/
theorem gridRest_error_lipschitz (hG : G.IsStandard) {L K δ : ℝ} (hL : 0 ≤ L)
    (hμL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |G.μ x - G.μ y| ≤ L * |x - y|)
    (hBK : ∀ c ∈ Ico (0 : ℝ) 1, G.B c * ∫ t in c..1, G.A t ≤ K * G.A c ^ 2)
    {N : ℕ} {c : ℕ → ℝ} (hc0 : c 0 = 0) (hcN : c N = 1) (hc : ∀ k < N, c k < c (k + 1))
    (hmesh : ∀ k < N, c (k + 1) - c k ≤ δ) :
    ∀ i ≤ N, |gridRestP N (G.gridA c) (G.gridΔ c) (G.gridμ c) 0 i - G.rest (c i)|
      ≤ L * max 1 K * δ := by
  have hLK : 0 ≤ L * max 1 K := mul_nonneg hL (zero_le_one.trans (le_max_left _ _))
  have hstep : ∀ j < N, L * max 1 K * (c (j + 1) - c j) ≤ L * max 1 K * δ := fun j hj =>
    mul_le_mul_of_nonneg_left (hmesh j hj) hLK
  apply gridRest_error_standard hG hc0 hcN hc
  · intro j hj
    have hcj := grid_mem_Icc hc0 hcN hc hj.le
    have hcj1 := grid_mem_Icc hc0 hcN hc (Nat.succ_le_of_lt hj)
    have hcc := hc j hj
    have h1 := rest_lipschitz_standard hG hL hμL hBK hcj.1 hcc.le hcj1.2
    have h2 : L * K * (c (j + 1) - c j) ≤ L * max 1 K * (c (j + 1) - c j) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hL)
        (sub_nonneg.2 hcc.le)
    linarith [hstep j hj]
  · intro j hj
    have hcj := grid_mem_Icc hc0 hcN hc hj.le
    have hcj1 := grid_mem_Icc hc0 hcN hc (Nat.succ_le_of_lt hj)
    have hcc := hc j hj
    have h1 := hμL _ hcj1 _ hcj
    rw [abs_of_pos (sub_pos.2 hcc)] at h1
    have h2 : L * (c (j + 1) - c j) ≤ L * max 1 K * (c (j + 1) - c j) := by
      have := mul_le_mul_of_nonneg_left (le_max_left 1 K) hL
      rw [mul_one] at this
      exact mul_le_mul_of_nonneg_right this (sub_nonneg.2 hcc.le)
    linarith [(le_abs_self (G.μ (c (j + 1)) - G.μ (c j))).trans h1, hstep j hj]

end PricingGame

/-! ### Power bounds give the constant `K` -/

/-! ### Sortedness -/

/-- **Sortedness.**  In a standard game in which `μ − 2ℓX` is nondecreasing on `[0,1]`, every
grid is `ℓ`-sorted: `ℓ Δ k ≤ (μ (k+1) − μ k) + ℓ (A (k+1) − A k)`. -/
theorem standard_sorted (G : PricingGame) (hG : G.IsStandard) {ℓ : ℝ}
    (hmono : MonotoneOn (fun x ↦ G.μ x - 2 * ℓ * G.X x) (Icc 0 1))
    {N : ℕ} {c : ℕ → ℝ} (hc0 : c 0 = 0) (hcN : c N = 1) (hc : ∀ k < N, c k < c (k + 1)) :
    ∀ k < N, ℓ * G.gridΔ c k
      ≤ (G.gridμ c (k + 1) - G.gridμ c k) + ℓ * (G.gridA c (k + 1) - G.gridA c k) := by
  intro k hk
  have h0 := grid_mem_Icc hc0 hcN hc hk.le
  have h1 := grid_mem_Icc hc0 hcN hc (Nat.succ_le_of_lt hk)
  have hm : G.μ (c k) - 2 * ℓ * G.X (c k) ≤ G.μ (c (k + 1)) - 2 * ℓ * G.X (c (k + 1)) :=
    hmono h0 h1 (hc k hk).le
  have hd := hG.gridΔ_eq hc0 hcN hc hk
  have e1 : ℓ * G.gridΔ c k = ℓ * G.X (c (k + 1)) - ℓ * G.X (c k) := by
    show ℓ * (G.X (c (k + 1)) - G.X (c k)) = _
    ring
  have e2 : ℓ * (G.gridA c (k + 1) - G.gridA c k) = -(ℓ * G.gridΔ c k) := by
    rw [hd]
    ring
  have e3 : G.gridμ c (k + 1) - G.gridμ c k = G.μ (c (k + 1)) - G.μ (c k) := rfl
  rw [e2, e3]
  linarith

/-- **No floor bias.**  Under the hypotheses of `standard_sorted`, the floored grid rest point
equals the unfloored one. -/
theorem standard_gridRestP_floor_eq (G : PricingGame) (hG : G.IsStandard) {ℓ : ℝ}
    (hmono : MonotoneOn (fun x ↦ G.μ x - 2 * ℓ * G.X x) (Icc 0 1))
    {N : ℕ} {c : ℕ → ℝ} (hc0 : c 0 = 0) (hcN : c N = 1) (hc : ∀ k < N, c k < c (k + 1)) :
    ∀ k ≤ N, gridRestP N (G.gridA c) (G.gridΔ c) (G.gridμ c) ℓ k
      = gridRestP N (G.gridA c) (G.gridΔ c) (G.gridμ c) 0 k := by
  have hA := G.gridA_nonneg hc0 hcN hc
  have hΔ := G.gridΔ_pos hc0 hcN hc
  have hμ := G.gridμ_mono hc0 hcN hc
  have hrec := (gridRestP_sorted hA (G.gridA_top hG.A_one hcN) hΔ
    (standard_sorted G hG hmono hc0 hcN hc)).2
  refine grid_down_induction ?_ fun k hk ih => ?_
  · rw [gridRestP_top, gridRestP_top]
  · rw [(hrec k hk).1, gridRestP_zero_of_lt hA hΔ hμ hk, ih]

end MobiusPricingGames
