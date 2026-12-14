/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Convergence.Solution

/-!
# Existence of solutions

Given a regularization `A_k ≥ A` of the direct effect (`RegularizesFromAbove`),
we construct a solution as the uniform limit of floor solutions for the regular pairs
`(A_k, ν_k)`, `ν_k = μ + ℓ_k (Q_k + X − Q_k(1) − X(1))`, started from the mixed data
`b_k = (1 − θ_k) b + θ_k V_k`.  The construction also records the extra properties
`A ≤ A_k`, `ν_k ≤ μ`, `ν_k(1) = μ(1)` used in the proof of Theorem 1 (`SpecialApprox`).
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology MeasureTheory

/-- The conclusion of the regularization lemma: continuous `A_k ≥ A` with `A_k(1) = 0`, each a
difference of continuous nondecreasing functions, converging uniformly to `A` on `[0,1]`. -/
def RegularizesFromAbove (A : ℝ → ℝ) (Ak : ℕ → ℝ → ℝ) : Prop :=
  (∀ k, ContinuousOn (Ak k) (Icc 0 1)) ∧ (∀ k, ∀ c ∈ Icc (0 : ℝ) 1, A c ≤ Ak k c) ∧
    (∀ k, Ak k 1 = 0) ∧
    (∀ k, ∃ P Q : ℝ → ℝ, ContinuousOn P (Icc 0 1) ∧ MonotoneOn P (Icc 0 1) ∧
      ContinuousOn Q (Icc 0 1) ∧ MonotoneOn Q (Icc 0 1) ∧
      ∀ c ∈ Icc (0 : ℝ) 1, Ak k c = P c - Q c) ∧
    TendstoUniformlyOn Ak A atTop (Icc 0 1)

/-- A floor solution from the mixed datum `(1 − θ) b + θ V`, `V = ν(1) − ℓ (X(1) − X)`. -/
theorem RegularPair.exists_floor_mixed {B A' ν : ℝ → ℝ} {ℓ θ : ℝ}
    (hP : RegularPair B A' ν ℓ) (hBc : ContinuousOn B (Icc 0 1))
    (hBpos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < B c) (hθ : 0 < θ) (hθ1 : θ ≤ 1) {b : ℝ → ℝ}
    (hbc : ContinuousOn b (Icc 0 1)) (hbm : MonotoneOn b (Icc 0 1)) (hb1 : b 1 = ν 1)
    (hbν : ∀ c ∈ Icc (0 : ℝ) 1, ν c ≤ b c) :
    ∃ β : ℝ → ℝ → ℝ, IsFloorSolution A' B ν (lossCoord B) (θ * ℓ) β ∧
      ∀ c ∈ Icc (0 : ℝ) 1,
        β 0 c = (1 - θ) * b c + θ * (ν 1 - ℓ * (lossCoord B 1 - lossCoord B c)) := by
  set D := hP.cone hBc hBpos with hD
  have hμ := hP.cone_μ_monotone hBc hBpos
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hinc : D.IncreasingDatum b := by
    refine ⟨hbc, ?_, ?_, hbm⟩
    · show b 1 = ext01 ν 1
      rw [ext01_eq ν h1, hb1]
    · intro c hc
      show ext01 ν c ≤ b c
      rw [ext01_eq ν hc]
      exact hbν c hc
  have hadm := D.mixedDatum_admissible hμ hinc hθ hθ1
  obtain ⟨β, hβ, h0⟩ := (D.smaller hμ (θ * D.ℓ) (mul_pos hθ D.hℓ)
    (mul_le_of_le_one_left D.hℓ.le hθ1)).global_exists hadm
  have hs := MobiusConeData.slopeFlow_of_solution _ hβ
  refine ⟨β, hP.isFloorSolution_of_slopeFlow hBc hBpos hs, ?_⟩
  intro c hc
  rw [h0 c hc]
  simp only [MobiusConeData.mixedDatum, MobiusConeData.top]
  rw [show D.μ 1 = ν 1 from ext01_eq ν h1]
  rfl

/-- The extra structure of the solution constructed from floor solutions. -/
structure SpecialApprox (G : PricingGame) (b : ℝ → ℝ) (β : ℝ → ℝ → ℝ)
    (Ak νk : ℕ → ℝ → ℝ) (ℓ r : ℕ → ℝ) (βk : ℕ → ℝ → ℝ → ℝ) : Prop where
  pair : ∀ k, RegularPair G.B (Ak k) (νk k) (ℓ k)
  rpos : ∀ k, 0 < r k
  floor : ∀ k, IsFloorSolution (Ak k) G.B (νk k) G.X (r k) (βk k)
  A_le : ∀ k, ∀ c ∈ Icc (0 : ℝ) 1, G.A c ≤ Ak k c
  ν_le : ∀ k, ∀ c ∈ Icc (0 : ℝ) 1, νk k c ≤ G.μ c
  ν_top : ∀ k, νk k 1 = G.μ 1
  A_lim : TendstoUniformlyOn Ak G.A atTop (Icc 0 1)
  ν_lim : TendstoUniformlyOn νk G.μ atTop (Icc 0 1)
  β_lim : ∀ T : ℝ, 0 ≤ T → TendstoUniformlyOn (fun k (q : ℝ × ℝ) ↦ βk k q.1 q.2)
    (fun q ↦ β q.1 q.2) atTop (parabolicBox T)
  init : ∀ c ∈ Icc (0 : ℝ) 1, β 0 c = b c

namespace SpecialApprox

variable {G : PricingGame} {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ} {Ak νk : ℕ → ℝ → ℝ} {ℓ r : ℕ → ℝ}
  {βk : ℕ → ℝ → ℝ → ℝ}

theorem isSolution (h : SpecialApprox G b β Ak νk ℓ r βk) : G.IsSolution b β :=
  ⟨h.init, Ak, νk, ℓ, r, βk, h.pair, h.rpos, h.floor, h.A_lim, h.ν_lim, h.β_lim⟩

end SpecialApprox

namespace PricingGame

variable (G : PricingGame)

/-- **Existence.**  Every feasible strategy has a solution, constructed with a
special approximating sequence. -/
theorem exists_special (hreg : ∃ Ak, RegularizesFromAbove G.A Ak) {b : ℝ → ℝ}
    (hb : G.Feasible b) :
    ∃ (β : ℝ → ℝ → ℝ) (Ak νk : ℕ → ℝ → ℝ) (ℓ r : ℕ → ℝ) (βk : ℕ → ℝ → ℝ → ℝ),
      SpecialApprox G b β Ak νk ℓ r βk := by
  obtain ⟨Ak, hAkc, hAkA, hAk1, hdec, hAkU⟩ := hreg
  choose P Q hPc hPm hQc hQm hPQ using hdec
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hX01 : G.X 0 ≤ G.X 1 := G.X_monotoneOn h0 h1 zero_le_one
  have hQ01 : ∀ k, Q k 0 ≤ Q k 1 := fun k ↦ hQm k h0 h1 zero_le_one
  set L : ℕ → ℝ := fun k ↦ 1 + (Q k 1 - Q k 0) + (G.X 1 - G.X 0) with hLdef
  have hL : ∀ k, 1 ≤ L k := fun k ↦ by
    simp only [hLdef]
    linarith [hQ01 k]
  set ℓ : ℕ → ℝ := fun k ↦ 1 / ((k + 1) * L k) with hℓdef
  have hk1 : ∀ k : ℕ, (0 : ℝ) < k + 1 := fun k ↦ by positivity
  have hℓ : ∀ k, 0 < ℓ k := fun k ↦ by
    simp only [hℓdef]
    exact div_pos one_pos (mul_pos (hk1 k) (by linarith [hL k]))
  have hℓL : ∀ k, ℓ k * L k = 1 / (k + 1) := fun k ↦ by
    simp only [hℓdef]
    field_simp [(by linarith [hL k] : (0 : ℝ) < L k).ne', (hk1 k).ne']
  set νk : ℕ → ℝ → ℝ := fun k c ↦ G.μ c + ℓ k * (Q k c + G.X c - (Q k 1 + G.X 1))
    with hνdef
  -- the anchors
  have hν_le : ∀ k, ∀ c ∈ Icc (0 : ℝ) 1, νk k c ≤ G.μ c := by
    intro k c hc
    have hq := hQm k hc h1 hc.2
    have hx := G.X_monotoneOn hc h1 hc.2
    have := mul_nonneg (hℓ k).le (by linarith : 0 ≤ Q k 1 + G.X 1 - (Q k c + G.X c))
    simp only [hνdef]
    nlinarith
  have hν_ge : ∀ k, ∀ c ∈ Icc (0 : ℝ) 1, G.μ c - 1 / (k + 1) ≤ νk k c := by
    intro k c hc
    have hq := hQm k h0 hc hc.1
    have hx := G.X_monotoneOn h0 hc hc.1
    have hgap : Q k 1 + G.X 1 - (Q k c + G.X c) ≤ L k := by
      simp only [hLdef]
      linarith
    have := mul_le_mul_of_nonneg_left hgap (hℓ k).le
    rw [hℓL k] at this
    simp only [hνdef]
    nlinarith
  have hν_top : ∀ k, νk k 1 = G.μ 1 := fun k ↦ by simp [hνdef]
  have hpair : ∀ k, RegularPair G.B (Ak k) (νk k) (ℓ k) := by
    intro k
    refine ⟨hℓ k, hAkc k, fun c hc ↦ (G.hApos c hc).le.trans (hAkA k c (Ico_subset_Icc_self hc)),
      hAk1 k, ?_, ?_, ?_⟩
    · exact G.hμc.add (continuousOn_const.mul
        (((hQc k).add G.X_continuous.continuousOn).sub continuousOn_const))
    · intro a ha c hc hac
      have hq := hQm k ha hc hac
      have hx := G.X_monotoneOn ha hc hac
      have hm := G.hμ ha hc hac
      have := mul_le_mul_of_nonneg_left (by linarith : Q k a + G.X a ≤ Q k c + G.X c)
        (hℓ k).le
      simp only [hνdef]
      nlinarith
    · intro a ha c hc hac
      have hp := hPm k ha hc hac
      have hm := G.hμ ha hc hac
      have ea := hPQ k a ha
      have ec := hPQ k c hc
      have := mul_le_mul_of_nonneg_left hp (hℓ k).le
      simp only [hνdef, ← G.X_def, ea, ec]
      nlinarith
  -- the floor solutions
  set θ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2) with hθdef
  have hθ : ∀ k, 0 < θ k := fun k ↦ by simp only [hθdef]; positivity
  have hθ1 : ∀ k, θ k ≤ 1 := fun k ↦ by
    simp only [hθdef]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hθk : ∀ k, θ k ≤ 1 / (k + 1) := fun k ↦ by
    simp only [hθdef]
    exact one_div_le_one_div_of_le (hk1 k) (by linarith)
  have hex : ∀ k, ∃ β : ℝ → ℝ → ℝ, IsFloorSolution (Ak k) G.B (νk k) G.X (θ k * ℓ k) β ∧
      ∀ c ∈ Icc (0 : ℝ) 1, β 0 c =
        (1 - θ k) * b c + θ k * (νk k 1 - ℓ k * (G.X 1 - G.X c)) := by
    intro k
    exact (hpair k).exists_floor_mixed G.hBc G.hBpos (hθ k) (hθ1 k) hb.1 hb.2.1
      (by rw [hν_top k]; exact hb.top) (fun c hc ↦ (hν_le k c hc).trans (hb.2.2 c hc).1)
  choose βk hβk hβk0 using hex
  -- initial errors
  have hinit : ∀ k, ∀ c ∈ Icc (0 : ℝ) 1, |βk k 0 c - b c| ≤ (G.R + 1) * θ k := by
    intro k c hc
    rw [hβk0 k c hc, hν_top k]
    have hbc := hb.2.2 c hc
    have hμ0 := G.hμ h0 hc hc.1
    have hx := G.X_monotoneOn h0 hc hc.1
    have hx' := G.X_monotoneOn hc h1 hc.2
    have hgap : ℓ k * (G.X 1 - G.X c) ≤ 1 := by
      have : G.X 1 - G.X c ≤ L k := by simp only [hLdef]; linarith [hQ01 k]
      have h2 := mul_le_mul_of_nonneg_left this (hℓ k).le
      rw [hℓL k] at h2
      have h3 : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (hk1 k)]
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      linarith
    have hgap0 : 0 ≤ ℓ k * (G.X 1 - G.X c) := mul_nonneg (hℓ k).le (by linarith)
    have e : (1 - θ k) * b c + θ k * (G.μ 1 - ℓ k * (G.X 1 - G.X c)) - b c =
        θ k * (G.μ 1 - ℓ k * (G.X 1 - G.X c) - b c) := by ring
    rw [e, abs_mul, abs_of_pos (hθ k), mul_comm]
    apply mul_le_mul_of_nonneg_right _ (hθ k).le
    rw [abs_le]
    simp only [PricingGame.R, OptimizationDynamics.Game.MobiusPricing.PricingGame.R]
    constructor <;> nlinarith
  -- uniform Cauchy on every box
  have hcauchy : ∀ T : ℝ, 0 ≤ T →
      UniformCauchySeqOn (fun k (q : ℝ × ℝ) ↦ βk k q.1 q.2) atTop (parabolicBox T) := by
    intro T hT
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    set ε₁ := ε / (4 * (T + 1)) with hε₁def
    have hε₁ : 0 < ε₁ := div_pos hε (by positivity)
    have hε₁T : ε₁ * T ≤ ε / 4 := by
      rw [hε₁def, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hAkU ε₁ hε₁)
    obtain ⟨K₂, hK₂⟩ := exists_nat_gt (8 * (G.R + 2) / ε)
    refine ⟨max K₁ K₂, fun k hk j hj q hq ↦ ?_⟩
    have hkK : K₂ ≤ k := le_of_max_le_right hk
    have hjK : K₂ ≤ j := le_of_max_le_right hj
    have hR := G.R_nonneg
    have hsmall : ∀ i : ℕ, K₂ ≤ i → (G.R + 2) * (1 / ((i : ℝ) + 1)) ≤ ε / 8 := by
      intro i hi
      have hi' : (K₂ : ℝ) ≤ i := Nat.cast_le.mpr hi
      have hpos : 0 < (i : ℝ) + 1 := by positivity
      rw [mul_one_div, div_le_iff₀ hpos]
      have := (div_lt_iff₀ hε).mp hK₂
      nlinarith
    set δ := (G.R + 2) * (1 / ((k : ℝ) + 1) + 1 / ((j : ℝ) + 1)) with hδdef
    have hδ : δ ≤ ε / 4 := by
      have a := hsmall k hkK
      have b := hsmall j hjK
      rw [hδdef, mul_add]
      linarith
    have hAkj : ∀ i i' : ℕ, K₁ ≤ i' → ∀ c ∈ Icc (0 : ℝ) 1, Ak i' c ≤ Ak i c + ε₁ := by
      intro i i' hi' c hc
      have a := hK₁ i' hi' c hc
      rw [Real.dist_eq] at a
      linarith [(abs_lt.mp a).1, hAkA i c hc]
    have hνkj : ∀ i i' : ℕ, ∀ c ∈ Icc (0 : ℝ) 1,
        νk i' c ≤ νk i c + (G.R + 2) * (1 / ((i : ℝ) + 1) + 1 / ((i' : ℝ) + 1)) := by
      intro i i' c hc
      have a := hν_le i' c hc
      have b := hν_ge i c hc
      have hp : 0 ≤ 1 / ((i' : ℝ) + 1) := by positivity
      have hp' : 0 ≤ 1 / ((i : ℝ) + 1) := by positivity
      nlinarith
    have hβkj : ∀ i i' : ℕ, ∀ c ∈ Icc (0 : ℝ) 1,
        βk i' 0 c ≤ βk i 0 c + (G.R + 2) * (1 / ((i : ℝ) + 1) + 1 / ((i' : ℝ) + 1)) := by
      intro i i' c hc
      have a := hinit i' c hc
      have b := hinit i c hc
      have ta := hθk i'
      have tb := hθk i
      have hp : 0 ≤ 1 / ((i' : ℝ) + 1) := by positivity
      have hp' : 0 ≤ 1 / ((i : ℝ) + 1) := by positivity
      rw [abs_le] at a b
      nlinarith [hθ i, hθ i']
    have hcmp := fun (i i' : ℕ) (hi' : K₁ ≤ i') ↦
      IsFloorSolution.coeff_le (hpair i').hAc G.hBc (hpair i').hνc G.hBpos
        (fun c hc ↦ G.X_hasDerivAt' hc) (mul_pos (hθ i') (hℓ i')) (mul_pos (hθ i) (hℓ i))
        hε₁.le (hβk i') (hβk i) (hνkj i i') (hAkj i i' hi') (hβkj i i')
    have hq1 := hq.1
    have a := hcmp k j (le_of_max_le_left hj) q.1 hq1.1 q.2 hq.2
    have b := hcmp j k (le_of_max_le_left hk) q.1 hq1.1 q.2 hq.2
    rw [Real.dist_eq, abs_lt]
    have hδ' : (G.R + 2) * (1 / ((j : ℝ) + 1) + 1 / ((k : ℝ) + 1)) = δ := by
      rw [hδdef, add_comm (1 / ((j : ℝ) + 1))]
    rw [hδ'] at b
    have ht1 : ε₁ * q.1 ≤ ε₁ * T := mul_le_mul_of_nonneg_left hq1.2 hε₁.le
    constructor <;> linarith
  obtain ⟨β, hβ⟩ := exists_limit_of_uniformCauchy hcauchy
  refine ⟨β, Ak, νk, fun k ↦ ℓ k, fun k ↦ θ k * ℓ k, βk, ⟨hpair,
    fun k ↦ mul_pos (hθ k) (hℓ k), hβk, hAkA, hν_le, hν_top, hAkU, ?_, hβ, ?_⟩⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    filter_upwards [eventually_ge_atTop K] with k hk c hc
    rw [Real.dist_eq, abs_lt]
    have hk' : (K : ℝ) ≤ k := Nat.cast_le.mpr hk
    have hinv : 1 / ((k : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (hk1 k)]
      have := (div_lt_iff₀ hε).mp hK
      nlinarith
    constructor <;> linarith [hν_le k c hc, hν_ge k c hc]
  · intro c hc
    have hlim := tendsto_at_box (hβ 0 le_rfl) ⟨le_rfl, le_rfl⟩ hc
    have hlim' : Tendsto (fun k ↦ βk k 0 c) atTop (𝓝 (b c)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_gt ((G.R + 1) / ε)
      refine ⟨K, fun k hk ↦ ?_⟩
      rw [Real.dist_eq]
      have hk' : (K : ℝ) ≤ k := Nat.cast_le.mpr hk
      have a := hinit k c hc
      have hR := G.R_nonneg
      have hθk' : (G.R + 1) * θ k < ε := by
        simp only [hθdef]
        rw [mul_one_div, div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hε).mp hK
        nlinarith
      linarith
    exact tendsto_nhds_unique hlim hlim'

end PricingGame

end MobiusPricingGames
