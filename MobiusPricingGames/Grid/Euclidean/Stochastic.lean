/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Grid.Algorithm

/-!
# Projected grid learning with stochastic noise: variable steps and convergent noise series
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology MeasureTheory

/-- The iterates of `gridStepP` with variable steps `h m` and noise `ξ m`. -/
noncomputable def gridIterV (N : ℕ) (A Δ μ : ℕ → ℝ) (ℓ : ℝ) (h : ℕ → ℝ) (ξ : ℕ → ℕ → ℝ)
    (b₀ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => b₀
  | m + 1 => gridStepP N A Δ μ ℓ (h m) (ξ m) (gridIterV N A Δ μ ℓ h ξ b₀ m)

/-! ### Scalar facts -/

section Scalar

/-- A finite family of reals has a nonnegative upper bound. -/
theorem grid_exists_bound (f : ℕ → ℝ) (N : ℕ) : ∃ K, 0 ≤ K ∧ ∀ k < N, f k ≤ K :=
  ⟨∑ k ∈ Finset.range N, |f k|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun k hk => (le_abs_self (f k)).trans
      (Finset.single_le_sum (f := fun j => |f j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hk))⟩

variable {N : ℕ} {A Δ μ : ℕ → ℝ} {ℓ : ℝ}

/-- **Linear rate constant.** If `A k > 0` below the top, there is `a > 0` with `ℓ a ≤ 1` and
`a (μ N − μ k) ≤ A k` for `k < N`. -/
theorem grid_exists_rate (hApos : ∀ k < N, 0 < A k) (hℓ : 0 < ℓ) :
    ∃ a > 0, ℓ * a ≤ 1 ∧ ∀ k < N, a * (μ N - μ k) ≤ A k := by
  obtain ⟨K, hK0, hK⟩ := grid_exists_bound (fun k => (μ N - μ k) / A k) N
  have hpos : 0 < ℓ + K := by linarith
  refine ⟨1 / (ℓ + K), by positivity, ?_, fun k hk => ?_⟩
  · rw [mul_one_div, div_le_one hpos]
    linarith
  · have hAk := hApos k hk
    have h1 : (μ N - μ k) / A k ≤ ℓ + K := by linarith [hK k hk]
    rw [div_le_iff₀ hAk] at h1
    rw [one_div_mul_eq_div, div_le_iff₀ hpos]
    linarith

/-- **Lipschitz bound for the floored field.**  If `b` and `b'` differ by at most `δ` at `k` and
`k + 1` and `|b k − μ k| ≤ M`, the fields differ by at most `(1/ℓ + 2 M/(ℓ² Δ k)) δ`: the floor
keeps the denominators `≥ ℓ Δ k`. -/
theorem gridField_lip {b b' : ℕ → ℝ} {k : ℕ} {M δ : ℝ} (hΔk : 0 < Δ k) (hℓ : 0 < ℓ)
    (hM : |b k - μ k| ≤ M) (h0 : |b k - b' k| ≤ δ) (h1 : |b (k + 1) - b' (k + 1)| ≤ δ) :
    |gridField A Δ μ ℓ b k - gridField A Δ μ ℓ b' k| ≤ (1 / ℓ + 2 * M / (ℓ ^ 2 * Δ k)) * δ := by
  unfold gridField
  have hℓΔ : 0 < ℓ * Δ k := mul_pos hℓ hΔk
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h0
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hM
  generalize hD : max (b (k + 1) - b k) (ℓ * Δ k) = D
  generalize hD' : max (b' (k + 1) - b' k) (ℓ * Δ k) = D'
  have hDl : ℓ * Δ k ≤ D := hD ▸ le_max_right _ _
  have hDl' : ℓ * Δ k ≤ D' := hD' ▸ le_max_right _ _
  have hD0 : 0 < D := lt_of_lt_of_le hℓΔ hDl
  have hD0' : 0 < D' := lt_of_lt_of_le hℓΔ hDl'
  have hDD : |D - D'| ≤ 2 * δ := by
    rw [← hD, ← hD']
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [abs_le] at h0 h1 ⊢
    constructor <;> linarith
  have e : A k - Δ k * (b k - μ k) / D - (A k - Δ k * (b' k - μ k) / D')
      = Δ k * (b' k - b k) / D' + Δ k * (b k - μ k) * (D - D') / (D * D') := by
    field_simp
    ring
  rw [e]
  have t1 : |Δ k * (b' k - b k) / D'| ≤ δ / ℓ := by
    rw [abs_div, abs_of_pos hD0', abs_mul, abs_of_pos hΔk, div_le_div_iff₀ hD0' hℓ,
      abs_sub_comm]
    have p1 : Δ k * |b k - b' k| * ℓ ≤ Δ k * δ * ℓ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h0 hΔk.le) hℓ.le
    have p2 : δ * (ℓ * Δ k) ≤ δ * D' := mul_le_mul_of_nonneg_left hDl' hδ
    nlinarith
  have t2 : |Δ k * (b k - μ k) * (D - D') / (D * D')| ≤ 2 * M * δ / (ℓ ^ 2 * Δ k) := by
    have hDD0 : 0 < D * D' := mul_pos hD0 hD0'
    rw [abs_div, abs_of_pos hDD0, abs_mul, abs_mul, abs_of_pos hΔk,
      div_le_div_iff₀ hDD0 (by positivity)]
    have p1 : |b k - μ k| * |D - D'| ≤ M * (2 * δ) :=
      mul_le_mul hM hDD (abs_nonneg _) hM0
    have p2 : (ℓ * Δ k) * (ℓ * Δ k) ≤ D * D' := mul_le_mul hDl hDl' hℓΔ.le hD0.le
    have p3 : Δ k * (ℓ ^ 2 * Δ k) * (|b k - μ k| * |D - D'|)
        ≤ Δ k * (ℓ ^ 2 * Δ k) * (M * (2 * δ)) :=
      mul_le_mul_of_nonneg_left p1 (by positivity)
    have p4 : 2 * M * δ * ((ℓ * Δ k) * (ℓ * Δ k)) ≤ 2 * M * δ * (D * D') :=
      mul_le_mul_of_nonneg_left p2 (by positivity)
    calc Δ k * |b k - μ k| * |D - D'| * (ℓ ^ 2 * Δ k)
        = Δ k * (ℓ ^ 2 * Δ k) * (|b k - μ k| * |D - D'|) := by ring
      _ ≤ Δ k * (ℓ ^ 2 * Δ k) * (M * (2 * δ)) := p3
      _ = 2 * M * δ * ((ℓ * Δ k) * (ℓ * Δ k)) := by ring
      _ ≤ 2 * M * δ * (D * D') := p4
  calc |Δ k * (b' k - b k) / D' + Δ k * (b k - μ k) * (D - D') / (D * D')|
      ≤ |Δ k * (b' k - b k) / D'| + |Δ k * (b k - μ k) * (D - D') / (D * D')| :=
        abs_add_le _ _
    _ ≤ δ / ℓ + 2 * M * δ / (ℓ ^ 2 * Δ k) := add_le_add t1 t2
    _ = (1 / ℓ + 2 * M / (ℓ ^ 2 * Δ k)) * δ := by ring

end Scalar

/-! ### The envelope recursion -/

section Envelope

/-- The envelope `e 0 = e₀`, `e (m+1) = max (ε (m+1)) ((1 − h m a) e m + h m K ε m)`. -/
noncomputable def gridEnvV (e₀ a K : ℝ) (h ε : ℕ → ℝ) : ℕ → ℝ
  | 0 => e₀
  | m + 1 => max (ε (m + 1)) ((1 - h m * a) * gridEnvV e₀ a K h ε m + h m * (K * ε m))

/-- **The envelope tends to zero.**  If `e ≥ 0` satisfies
`e (m+1) ≤ max (ε (m+1)) ((1 − h m a) e m + h m K ε m)` with `ε → 0`, `0 ≤ h m a ≤ 1` and
`∑ h = ∞`, then `e → 0`.  (No condition `h → 0` is needed.) -/
theorem grid_env_tendsto_zero {e ε h : ℕ → ℝ} {a K : ℝ} (ha : 0 < a) (hK : 0 ≤ K)
    (hh : ∀ m, 0 ≤ h m) (hha : ∀ m, h m * a ≤ 1) (hsum : ¬ Summable h)
    (hε : Tendsto ε atTop (𝓝 0)) (he : ∀ m, 0 ≤ e m)
    (hrec : ∀ m, e (m + 1) ≤ max (ε (m + 1)) ((1 - h m * a) * e m + h m * (K * ε m))) :
    Tendsto e atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = η / 3 := ⟨_, rfl⟩
  have hθ : 0 < θ := by rw [hθdef]; positivity
  have hc0 : 0 < min θ (a * θ / (K + 1)) := lt_min hθ (by positivity)
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.1 (hε.eventually (gt_mem_nhds hc0))
  have hεθ : ∀ m ≥ m₁, ε m < θ := fun m hm => lt_of_lt_of_le (hm₁ m hm) (min_le_left _ _)
  have hKε : ∀ m ≥ m₁, K * ε m ≤ a * θ := by
    intro m hm
    have h1 : ε m ≤ a * θ / (K + 1) := (hm₁ m hm).le.trans (min_le_right _ _)
    have h2 : K * ε m ≤ K * (a * θ / (K + 1)) := mul_le_mul_of_nonneg_left h1 hK
    have h3 : K * (a * θ / (K + 1)) ≤ a * θ := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith [mul_pos ha hθ]
    linarith
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℝ, ∀ m, p m = max (e m - θ) 0 := ⟨_, fun _ => rfl⟩
  have hp0 : ∀ m, 0 ≤ p m := fun m => by rw [hp]; exact le_max_right _ _
  have hpe : ∀ m, e m - θ ≤ p m := fun m => by rw [hp]; exact le_max_left _ _
  have hprec : ∀ m ≥ m₁, p (m + 1) ≤ (1 - h m * a) * p m := by
    intro m hm
    have h1a : 0 ≤ 1 - h m * a := by linarith [hha m]
    have hpm := mul_nonneg h1a (hp0 m)
    rcases le_total (e (m + 1)) θ with hle | hlt
    · rw [hp (m + 1)]
      exact max_le (by linarith) hpm
    · have hε1 := hεθ (m + 1) (by omega)
      have hrec' : e (m + 1) ≤ (1 - h m * a) * e m + h m * (K * ε m) := by
        rcases le_max_iff.1 (hrec m) with h2 | h2
        · linarith
        · exact h2
      have h3 : h m * (K * ε m) ≤ h m * (a * θ) := mul_le_mul_of_nonneg_left (hKε m hm) (hh m)
      have h4 : (1 - h m * a) * (e m - θ) ≤ (1 - h m * a) * p m :=
        mul_le_mul_of_nonneg_left (hpe m) h1a
      rw [hp (m + 1)]
      refine max_le ?_ hpm
      nlinarith
  have hpanti : ∀ m ≥ m₁, p (m + 1) ≤ p m := fun m hm => by
    have := mul_nonneg (mul_nonneg (hh m) ha.le) (hp0 m)
    nlinarith [hprec m hm]
  have hpdec : ∀ m ≥ m₁, θ < p m → p (m + 1) ≤ p m - h m * a * θ := fun m hm hθp => by
    have := mul_le_mul_of_nonneg_left hθp.le (mul_nonneg (hh m) ha.le)
    nlinarith [hprec m hm]
  have hfind : ∃ n ≥ m₁, p n ≤ θ := by
    by_contra hcon
    push Not at hcon
    have htel : ∀ n ≥ m₁, p n ≤ p m₁ - a * θ *
        (∑ i ∈ Finset.range n, h i - ∑ i ∈ Finset.range m₁, h i) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [Finset.sum_range_succ]
        have := hpdec n hn (hcon n hn)
        nlinarith
    have hH := (not_summable_iff_tendsto_nat_atTop_of_nonneg hh).1 hsum
    obtain ⟨n, hn1, hn2⟩ := ((hH.eventually_ge_atTop
      (∑ i ∈ Finset.range m₁, h i + p m₁ / (a * θ) + 1)).and (eventually_ge_atTop m₁)).exists
    have h1 := htel n hn2
    have haθ : 0 < a * θ := mul_pos ha hθ
    have h3 : a * θ * (p m₁ / (a * θ) + 1)
        ≤ a * θ * (∑ i ∈ Finset.range n, h i - ∑ i ∈ Finset.range m₁, h i) :=
      mul_le_mul_of_nonneg_left (by linarith) haθ.le
    have h4 : a * θ * (p m₁ / (a * θ) + 1) = p m₁ + a * θ := by field_simp
    linarith [hp0 n]
  obtain ⟨n, hn, hpn⟩ := hfind
  refine ⟨n, fun m hm => ?_⟩
  have hpm : p m ≤ θ := by
    induction m, hm using Nat.le_induction with
    | base => exact hpn
    | succ m hm ih => exact (hpanti m (hn.trans hm)).trans ih
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (he m)]
  linarith [hpe m]

theorem gridEnvV_nonneg {e₀ a K : ℝ} {h ε : ℕ → ℝ} (he₀ : 0 ≤ e₀) (hε : ∀ m, 0 ≤ ε m) :
    ∀ m, 0 ≤ gridEnvV e₀ a K h ε m
  | 0 => he₀
  | m + 1 => (hε (m + 1)).trans (le_max_left _ _)

end Envelope

/-! ### The shifted barriers -/

/-! ### Theorem 5(a): convergent noise series imply convergence -/

end MobiusPricingGames
