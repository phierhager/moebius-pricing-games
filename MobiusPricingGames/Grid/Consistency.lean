/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Convergence.RestPoint.Basic
import MobiusPricingGames.Grid.Algorithm

/-!
# Consistency of the grid algorithm

Paper: Theorem 3(a), Theorem 3(c), Corollary 2.

For a game `G` (Assumption 1) and a grid `0 = c 0 < c 1 < ⋯ < c N = 1` the abstract grid
algorithm of `MobiusPricingGames.Grid.Algorithm` is run with the grid data `A k = A (c k)` (`gridA`),
`Δ k = X (c (k+1)) − X (c k)` (`gridΔ`, the loss coordinate `X = ∫ B`) and `μ k = μ (c k)`
(`gridμ`).  The mesh of the grid is `max_k (c (k+1) − c k)`.

## Results

* Grid data (`PricingGame.gridA_nonneg`, `gridA_top`, `gridΔ_pos`, `gridμ_mono`, `gridμ_top`,
  `grid_mem_Icc`): the standing hypotheses of `MobiusPricingGames.Grid.Algorithm` hold on every grid.
* `gridRestP_floor_gap` (abstract): the floor raises the rest point by at most `ℓ M`
  when `A k ≤ M`: `0 ≤ r^ℓ k − r^0 k ≤ ℓ M`.  The unfloored rest point `r^0` follows the
  convex-combination recursion `r k = (A k r (k+1) + Δ k μ k)/(A k + Δ k)`
  (`gridRestP_zero_of_lt`).
* `PricingGame.gridRest_consistency`: the unfloored grid rest point converges to the
  rest point `β*` of the game, uniformly over all grids, as the mesh tends to `0`.  Proof: by
  Cauchy's mean value theorem (`PricingGame.rest_cell`) the grid error `ε k = r k − β*(c k)`
  satisfies `(A k + Δ k) ε k = A k ε (k+1) − Δ k τ k` with a consistency error `τ k` that is
  small below a cutoff `d < 1`, while above the cutoff `|ε k| ≤ μ 1 − μ d`.
* `PricingGame.gridRestP_consistency`: the same for the floored rest point and small
  floors (the floor gap and consistency of the unfloored rest point).
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set

/-! ### The floor gap (abstract) -/

section FloorGap

/-- Scalar core of the floor gap. -/
theorem gridRestP_floor_gap_scalar {a d m s s₀ ℓ C M : ℝ} (ha : 0 ≤ a) (hd : 0 < d)
    (hℓ : 0 ≤ ℓ) (hm : m ≤ s₀) (hs : 0 ≤ s - s₀) (hsM : s - s₀ ≤ ℓ * M) (haM : a ≤ M) :
    0 ≤ max ((a * s + d * m) / (a + d)) (min (m + ℓ * a) C) - (a * s₀ + d * m) / (a + d) ∧
      max ((a * s + d * m) / (a + d)) (min (m + ℓ * a) C) - (a * s₀ + d * m) / (a + d)
        ≤ ℓ * M := by
  have hpos : 0 < a + d := by linarith
  have e1 : (a * s + d * m) / (a + d) - (a * s₀ + d * m) / (a + d) = a * (s - s₀) / (a + d) := by
    rw [← sub_div]
    ring_nf
  have e2 : 0 ≤ a * (s - s₀) / (a + d) := div_nonneg (mul_nonneg ha hs) hpos.le
  have e3 : a * (s - s₀) / (a + d) ≤ s - s₀ := by
    rw [div_le_iff₀ hpos]
    nlinarith [mul_nonneg hd.le hs]
  have e4 : m ≤ (a * s₀ + d * m) / (a + d) := by
    rw [le_div_iff₀ hpos]
    nlinarith [mul_le_mul_of_nonneg_left hm ha]
  have e5 : ℓ * a ≤ ℓ * M := mul_le_mul_of_nonneg_left haM hℓ
  constructor
  · have := le_max_left ((a * s + d * m) / (a + d)) (min (m + ℓ * a) C)
    linarith
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith) ((min_le_left _ _).trans (by linarith))

variable {N : ℕ} {A Δ μ : ℕ → ℝ}

/-- Without floor, the rest point follows the convex-combination recursion: the second term of
the maximum, `min (μ k) (μ N)`, is inactive. -/
theorem gridRestP_zero_of_lt (hA : ∀ k ≤ N, 0 ≤ A k) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) {k : ℕ} (hk : k < N) :
    gridRestP N A Δ μ 0 k
      = (A k * gridRestP N A Δ μ 0 (k + 1) + Δ k * μ k) / (A k + Δ k) := by
  rw [gridRestP_of_lt hk]
  apply max_eq_left
  have h1 := (gridRestP_mem hA hΔ hμ le_rfl (k + 1) hk).1
  have hAk := hA k hk.le
  have hΔk := hΔ k hk
  have hμk := hμ k hk
  rw [zero_mul, add_zero]
  refine (min_le_left _ _).trans ?_
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left (hμk.trans h1) hAk]

/-- **The floor gap: floor gap.**  If `0 ≤ A k ≤ M`, the floored rest point lies above the unfloored one
by at most `ℓ M`. -/
theorem gridRestP_floor_gap (hA : ∀ k ≤ N, 0 ≤ A k) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ k < N, A k ≤ M) :
    ∀ k ≤ N, 0 ≤ gridRestP N A Δ μ ℓ k - gridRestP N A Δ μ 0 k ∧
      gridRestP N A Δ μ ℓ k - gridRestP N A Δ μ 0 k ≤ ℓ * M := by
  refine grid_down_induction ?_ fun k hk ih => ?_
  · rw [gridRestP_top, gridRestP_top, sub_self]
    exact ⟨le_rfl, mul_nonneg hℓ hM0⟩
  have h0 := (gridRestP_mem hA hΔ hμ le_rfl (k + 1) hk).1
  rw [gridRestP_zero_of_lt hA hΔ hμ hk, gridRestP_of_lt hk]
  exact gridRestP_floor_gap_scalar (hA k hk.le) (hΔ k hk) hℓ ((hμ k hk).trans h0) ih.1 ih.2
    (hM k hk)

end FloorGap

/-! ### Grid data of a game -/

/-- Win weights of a game on the grid `c`. -/
noncomputable def PricingGame.gridA (G : PricingGame) (c : ℕ → ℝ) (k : ℕ) : ℝ := G.A (c k)

/-- Cell weights of a game on the grid `c`: increments of the loss coordinate. -/
noncomputable def PricingGame.gridΔ (G : PricingGame) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  G.X (c (k + 1)) - G.X (c k)

/-- Anchors of a game on the grid `c`. -/
noncomputable def PricingGame.gridμ (G : PricingGame) (c : ℕ → ℝ) (k : ℕ) : ℝ := G.μ (c k)

section GridData

variable {N : ℕ} {c : ℕ → ℝ}

/-- The grid points lie in `[0, 1]`. -/
theorem grid_mem_Icc (hc0 : c 0 = 0) (hcN : c N = 1) (hc : ∀ k < N, c k < c (k + 1)) {k : ℕ}
    (hk : k ≤ N) : c k ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, grid_x_le_one hc hcN hk⟩
  have := grid_mu_le (μ := c) (fun j hj => (hc j hj).le) (Nat.zero_le k) hk
  rwa [hc0] at this

/-- The grid points below the top lie in `[0, 1)`. -/
theorem grid_mem_Ico (hc0 : c 0 = 0) (hcN : c N = 1) (hc : ∀ k < N, c k < c (k + 1)) {k : ℕ}
    (hk : k < N) : c k ∈ Ico (0 : ℝ) 1 :=
  ⟨(grid_mem_Icc hc0 hcN hc hk.le).1, (hc k hk).trans_le (grid_x_le_one hc hcN hk)⟩

variable (G : PricingGame)

theorem PricingGame.gridA_nonneg (hc0 : c 0 = 0) (hcN : c N = 1)
    (hc : ∀ k < N, c k < c (k + 1)) : ∀ k ≤ N, 0 ≤ G.gridA c k := by
  intro k hk
  rcases hk.lt_or_eq with hk | rfl
  · exact (G.hApos (c k) (grid_mem_Ico hc0 hcN hc hk)).le
  · show 0 ≤ G.A (c k)
    rw [hcN]
    exact G.A_one_nonneg

theorem PricingGame.gridA_top (hA1 : G.A 1 = 0) (hcN : c N = 1) : G.gridA c N = 0 := by
  show G.A (c N) = 0
  rw [hcN, hA1]

/-- The loss coordinate is strictly increasing along the grid. -/
theorem PricingGame.gridΔ_pos (hc0 : c 0 = 0) (hcN : c N = 1)
    (hc : ∀ k < N, c k < c (k + 1)) : ∀ k < N, 0 < G.gridΔ c k := by
  intro k hk
  have hk0 := grid_mem_Icc hc0 hcN hc hk.le
  have hk1 := grid_mem_Icc hc0 hcN hc (Nat.succ_le_of_lt hk)
  obtain ⟨x, hx, hxd⟩ := exists_hasDerivAt_eq_slope (lossCoord G.B) (ext01 G.B) (hc k hk)
    (lossCoord_continuous G.hBc).continuousOn (fun x _ => lossCoord_hasDerivAt G.hBc x)
  have hx01 : x ∈ Ico (0 : ℝ) 1 := ⟨hk0.1.trans hx.1.le, hx.2.trans_le hk1.2⟩
  have hBx : 0 < ext01 G.B x := by
    rw [ext01_eq G.B (Ico_subset_Icc_self hx01)]
    exact G.hBpos x hx01
  rw [hxd, lt_div_iff₀ (sub_pos.2 (hc k hk)), zero_mul] at hBx
  exact hBx

theorem PricingGame.gridμ_mono (hc0 : c 0 = 0) (hcN : c N = 1)
    (hc : ∀ k < N, c k < c (k + 1)) : ∀ k < N, G.gridμ c k ≤ G.gridμ c (k + 1) := fun k hk =>
  G.hμ (grid_mem_Icc hc0 hcN hc hk.le) (grid_mem_Icc hc0 hcN hc (Nat.succ_le_of_lt hk))
    (hc k hk).le

theorem PricingGame.gridμ_top (hcN : c N = 1) : G.gridμ c N = G.μ 1 := by
  show G.μ (c N) = G.μ 1
  rw [hcN]

theorem PricingGame.gridμ_zero (hc0 : c 0 = 0) : G.gridμ c 0 = G.μ 0 := by
  show G.μ (c 0) = G.μ 0
  rw [hc0]

/-- The range of the grid anchors is the range `R` of the game. -/
theorem PricingGame.gridμ_range (hc0 : c 0 = 0) (hcN : c N = 1) :
    G.gridμ c N - G.gridμ c 0 = G.R := by
  rw [G.gridμ_top hcN, G.gridμ_zero hc0]
  rfl

end GridData

/-! ### Compactness facts and the mean value step -/

section GameFacts

variable (G : PricingGame)

/-- A cutoff `d < 1` above which the cost gap `μ 1 − μ` is at most `ε`. -/
theorem PricingGame.exists_cutoff {ε : ℝ} (hε : 0 < ε) :
    ∃ d ∈ Ico (0 : ℝ) 1, G.μ 1 - G.μ d ≤ ε := by
  have hcont : ContinuousWithinAt G.μ (Icc 0 1) 1 := G.hμc 1 ⟨zero_le_one, le_rfl⟩
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δ, hδ, hδμ⟩ := hcont ε hε
  have hd1 : max 0 (1 - δ / 2) ≤ 1 := max_le zero_le_one (by linarith)
  refine ⟨max 0 (1 - δ / 2), ⟨le_max_left _ _, max_lt one_pos (by linarith)⟩, ?_⟩
  have hdist : dist (max 0 (1 - δ / 2)) 1 < δ := by
    rw [Real.dist_eq, abs_lt]
    have : 1 - δ / 2 ≤ max 0 (1 - δ / 2) := le_max_right _ _
    constructor <;> linarith
  have h := hδμ ⟨le_max_left _ _, hd1⟩ hdist
  rw [Real.dist_eq, abs_lt] at h
  linarith [h.1]

/-- A positive lower bound for `A` on `[0, d]`, `d < 1`. -/
theorem PricingGame.exists_A_lower {d : ℝ} (hd : d ∈ Ico (0 : ℝ) 1) :
    ∃ a > 0, ∀ x ∈ Icc (0 : ℝ) d, a ≤ G.A x := by
  obtain ⟨c₀, hc₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hd.1)
    (G.hAc.mono (Icc_subset_Icc le_rfl hd.2.le))
  exact ⟨G.A c₀, G.hApos c₀ ⟨hc₀.1, hc₀.2.trans_lt hd.2⟩, fun x hx => hmin hx⟩

/-- A positive upper bound for `A` on `[0, 1]`. -/
theorem PricingGame.exists_A_bound : ∃ M > 0, ∀ x ∈ Icc (0 : ℝ) 1, G.A x ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn G.hAc
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun x hx => ?_⟩
  have h := hC x hx
  rw [Real.norm_eq_abs] at h
  exact (le_abs_self _).trans (h.trans (le_max_left _ _))

/-- The markup `β* − μ` of the rest point lies in `[0, R]`. -/
theorem PricingGame.rest_sub_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ G.rest x - G.μ x ∧ G.rest x - G.μ x ≤ G.R := by
  have h1 := G.rest_bounds hx
  have h2 := G.hμ ⟨le_rfl, zero_le_one⟩ hx hx.1
  simp only [PricingGame.R, OptimizationDynamics.Game.MobiusPricing.PricingGame.R]
  constructor <;> linarith [h1.1, h1.2]

/-- **The mean value step** (Cauchy's mean value theorem for `β*` against `X`): on a cell
`[x, y] ⊆ [0, 1]` there is `ξ ∈ (x, y)` with `β*(y) − β*(x) = (X y − X x) (β*(ξ) − μ ξ)/A ξ`. -/
theorem PricingGame.rest_cell {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    ∃ ξ ∈ Ioo x y, G.rest y - G.rest x = (G.X y - G.X x) * (G.rest ξ - G.μ ξ) / G.A ξ := by
  obtain ⟨ξ, hξ, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope G.rest
    (fun t => G.B t / G.A t * (G.rest t - G.μ t)) hxy G.rest_continuous.continuousOn
    (fun t ht => G.rest_hasDerivAt ⟨hx.trans ht.1.le, ht.2.trans_le hy⟩) G.X (ext01 G.B)
    (lossCoord_continuous G.hBc).continuousOn (fun t _ => lossCoord_hasDerivAt G.hBc t)
  have hξ01 : ξ ∈ Ico (0 : ℝ) 1 := ⟨hx.trans hξ.1.le, hξ.2.trans_le hy⟩
  have hB := G.hBpos ξ hξ01
  have hA := G.hApos ξ hξ01
  rw [ext01_eq G.B (Ico_subset_Icc_self hξ01)] at heq
  refine ⟨ξ, hξ, ?_⟩
  have key : (G.rest y - G.rest x) * G.B ξ * G.A ξ
      = (G.X y - G.X x) * (G.rest ξ - G.μ ξ) * G.B ξ := by
    rw [← heq]
    field_simp
  rw [eq_div_iff hA.ne']
  apply mul_right_cancel₀ hB.ne'
  linear_combination key

end GameFacts

/-! ### Consistency of the unfloored grid rest point -/

/-- One step of the grid error recursion: from `(a + d) e = a e' − d τ` with `a ≥ 0`, `d > 0`,
`|e'| ≤ ε` and `|τ| ≤ ε` follows `|e| ≤ ε`. -/
theorem grid_abs_le_of_convex_step {a d e e' τ ε : ℝ} (ha : 0 ≤ a) (hd : 0 < d)
    (heq : (a + d) * e = a * e' - d * τ) (he' : |e'| ≤ ε) (hτ : |τ| ≤ ε) : |e| ≤ ε := by
  rw [abs_le] at he' hτ ⊢
  obtain ⟨h1, h2⟩ := he'
  obtain ⟨h3, h4⟩ := hτ
  have hpos : 0 < a + d := by linarith
  refine ⟨le_of_mul_le_mul_left ?_ hpos, le_of_mul_le_mul_left ?_ hpos⟩
  · rw [heq]
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h4 hd.le]
  · rw [heq]
    nlinarith [mul_le_mul_of_nonneg_left h2 ha, mul_le_mul_of_nonneg_left h3 hd.le]

/-- The consistency error: if `|u − v| < ε/2`, `|A₁ − A₂| < a ε/(2 (R + 1))`, `0 ≤ v ≤ R` and
`A₂ ≥ a > 0`, then `|u − (A₁/A₂) v| ≤ ε`. -/
theorem grid_consistency_error {u v A₁ A₂ a R ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (hR : 0 ≤ R)
    (hv0 : 0 ≤ v) (hvR : v ≤ R) (haA : a ≤ A₂) (huv : |u - v| < ε / 2)
    (hA : |A₁ - A₂| < a * ε / (2 * (R + 1))) : |u - A₁ / A₂ * v| ≤ ε := by
  have hA₂ : 0 < A₂ := lt_of_lt_of_le ha haA
  have hsplit : u - A₁ / A₂ * v = (u - v) + v * (A₂ - A₁) / A₂ := by
    field_simp
    ring
  have hw : |v * (A₂ - A₁) / A₂| ≤ ε / 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg hv0, abs_of_pos hA₂, abs_sub_comm, div_le_iff₀ hA₂]
    have h1 : v * |A₁ - A₂| ≤ R * (a * ε / (2 * (R + 1))) :=
      mul_le_mul hvR hA.le (abs_nonneg _) hR
    have h2 : R * (a * ε / (2 * (R + 1))) ≤ ε / 2 * a := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [mul_pos ha hε]
    have h3 : ε / 2 * a ≤ ε / 2 * A₂ := mul_le_mul_of_nonneg_left haA (by positivity)
    linarith
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

/-- **Consistency of the unfloored rest point: consistency of the unfloored grid rest point.**  For every `ε > 0` there is a mesh
`δ > 0` such that on every grid of mesh `≤ δ` the unfloored grid rest point is within `ε` of
the rest point `β*` of the game at every grid point. -/
theorem PricingGame.gridRest_consistency (G : PricingGame) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (N : ℕ) (c : ℕ → ℝ), c 0 = 0 → c N = 1 → (∀ k < N, c k < c (k + 1)) →
      (∀ k < N, c (k + 1) - c k ≤ δ) →
      ∀ k ≤ N, |gridRestP N (G.gridA c) (G.gridΔ c) (G.gridμ c) 0 k - G.rest (c k)| ≤ ε := by
  -- the cutoff `d` and a lower bound `a` for `A` on `[0, (1 + d)/2]`
  obtain ⟨d, hd, hwd⟩ := G.exists_cutoff hε
  have hd' : (1 + d) / 2 ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hd.1], by linarith [hd.2]⟩
  obtain ⟨a, ha, haA⟩ := G.exists_A_lower hd'
  have hR0 := G.R_nonneg
  -- uniform continuity of the markup `β* − μ` and of `A`
  obtain ⟨δ₁, hδ₁, hF⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (G.rest_continuous.continuousOn.sub G.hμc)) (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hAuc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous G.hAc) (a * ε / (2 * (G.R + 1)))
    (by positivity)
  have hd1 : 0 < (1 - d) / 2 := by linarith [hd.2]
  refine ⟨min (min δ₁ δ₂) ((1 - d) / 2), lt_min (lt_min hδ₁ hδ₂) hd1, ?_⟩
  intro N c hc0 hcN hc hmesh
  have hA := G.gridA_nonneg hc0 hcN hc
  have hΔ := G.gridΔ_pos hc0 hcN hc
  have hμ := G.gridμ_mono hc0 hcN hc
  have hmem := gridRestP_mem hA hΔ hμ le_rfl
  refine grid_down_induction ?_ fun k hk ih => ?_
  · rw [gridRestP_top, G.gridμ_top hcN, hcN, G.rest_one, sub_self, abs_zero]
    exact hε.le
  have hck := grid_mem_Icc hc0 hcN hc hk.le
  have hck1 := grid_mem_Icc hc0 hcN hc (Nat.succ_le_of_lt hk)
  by_cases hdc : d ≤ c k
  · -- above the cutoff both values lie in `[μ (c k), μ 1]`
    have h1 := hmem k hk.le
    rw [G.gridμ_top hcN] at h1
    have h2 := G.rest_bounds hck
    have h3 := G.hμ (Ico_subset_Icc_self hd) hck hdc
    have h4 : G.gridμ c k = G.μ (c k) := rfl
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · -- below the cutoff: the mean value step and the convex-combination recursion
    push Not at hdc
    obtain ⟨ξ, hξ, hcell⟩ := G.rest_cell hck.1 (hc k hk) hck1.2
    have hmk := hmesh k hk
    have hδle : min (min δ₁ δ₂) ((1 - d) / 2) ≤ (1 - d) / 2 := min_le_right _ _
    have hδ₁le : min (min δ₁ δ₂) ((1 - d) / 2) ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hδ₂le : min (min δ₁ δ₂) ((1 - d) / 2) ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hξ01 : ξ ∈ Icc (0 : ℝ) 1 := ⟨hck.1.trans hξ.1.le, hξ.2.le.trans hck1.2⟩
    have hξd : ξ ∈ Icc (0 : ℝ) ((1 + d) / 2) := ⟨hξ01.1, by linarith [hξ.2]⟩
    have hdist : dist (c k) ξ < min (min δ₁ δ₂) ((1 - d) / 2) := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [hξ.1])]
      linarith [hξ.2]
    have hFk : |(G.rest (c k) - G.μ (c k)) - (G.rest ξ - G.μ ξ)| < ε / 2 := by
      have := hF (c k) hck ξ hξ01 (hdist.trans_le hδ₁le)
      rwa [Real.dist_eq] at this
    have hAk : |G.A (c k) - G.A ξ| < a * ε / (2 * (G.R + 1)) := by
      have := hAuc (c k) hck ξ hξ01 (hdist.trans_le hδ₂le)
      rwa [Real.dist_eq] at this
    have hFξ := G.rest_sub_mem hξ01
    have hτ := grid_consistency_error ha hε hR0 hFξ.1 hFξ.2 (haA ξ hξd) hFk hAk
    have hAξ : 0 < G.A ξ := lt_of_lt_of_le ha (haA ξ hξd)
    have hΔk := hΔ k hk
    have hAk0 := hA k hk.le
    refine grid_abs_le_of_convex_step hAk0 hΔk ?_ ih hτ
    rw [gridRestP_zero_of_lt hA hΔ hμ hk]
    have hs1 : G.rest (c (k + 1))
        = G.rest (c k) + G.gridΔ c k * (G.rest ξ - G.μ ξ) / G.A ξ := by
      have h3 : G.gridΔ c k = G.X (c (k + 1)) - G.X (c k) := rfl
      rw [h3, ← hcell]
      ring
    rw [hs1]
    have hpos : G.gridA c k + G.gridΔ c k ≠ 0 := by linarith
    have h4 : G.gridA c k = G.A (c k) := rfl
    have h5 : G.gridμ c k = G.μ (c k) := rfl
    rw [h5, ← h4]
    field_simp
    ring

/-! ### Consistency of the floored grid rest point -/

/-- **Consistency of the floored rest point: consistency of the floored grid rest point.**  For every `ε > 0` there are a floor
bound `ℓ₀ > 0` and a mesh `δ > 0` such that for every floor `0 < ℓ ≤ ℓ₀` and every grid of
mesh `≤ δ` the floored grid rest point is within `ε` of `β*` at every grid point. -/
theorem PricingGame.gridRestP_consistency (G : PricingGame) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ₀ > 0, ∃ δ > 0, ∀ ℓ, 0 < ℓ → ℓ ≤ ℓ₀ → ∀ (N : ℕ) (c : ℕ → ℝ), c 0 = 0 → c N = 1 →
      (∀ k < N, c k < c (k + 1)) → (∀ k < N, c (k + 1) - c k ≤ δ) →
      ∀ k ≤ N, |gridRestP N (G.gridA c) (G.gridΔ c) (G.gridμ c) ℓ k - G.rest (c k)| ≤ ε := by
  obtain ⟨M, hM, hAM⟩ := G.exists_A_bound
  obtain ⟨δ, hδ, hcons⟩ := G.gridRest_consistency (half_pos hε)
  refine ⟨ε / 2 / M, by positivity, δ, hδ, fun ℓ hℓ hℓ₀ N c hc0 hcN hc hmesh k hk => ?_⟩
  have hgap := gridRestP_floor_gap (G.gridA_nonneg hc0 hcN hc) (G.gridΔ_pos hc0 hcN hc)
    (G.gridμ_mono hc0 hcN hc) hℓ.le hM.le
    (fun j hj => hAM _ (grid_mem_Icc hc0 hcN hc hj.le)) k hk
  have h2 := hcons N c hc0 hcN hc hmesh k hk
  have hℓM : ℓ * M ≤ ε / 2 := (le_div_iff₀ hM).1 hℓ₀
  rw [abs_le] at h2 ⊢
  constructor <;> linarith [hgap.1, hgap.2, h2.1, h2.2]

/-! ### The cutoff envelope (abstract) -/

/-! ### Grid learning of the equilibrium of every game -/

end MobiusPricingGames
