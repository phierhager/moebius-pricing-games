/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Model.MirrorMap.Defs

/-!
# Algorithm 1 for a mirror map: the monotone update

Paper: Lemma D.1.

In the geometry `φ`, grid type `k` moves by `h · φ_k(b_k) · (gridField + ζ_k)` and is then
projected onto `[μ k, μ N]` (`gridStepM`).  The weight depends on the own price, so the
Euclidean argument (`grid_mono_core_box`) has to absorb the variation of `φ_k` along the
update.  Write `Φ̄ = φmax + L R` for the *damping constant*: on the feasible prices the damping
`P(x) = φ_k(x) (x − μ_k)` satisfies `0 ≤ P(x) ≤ Φ̄ (x − μ_k)` and
`P(x') − P(x) ≤ Φ̄ (x' − x)`, and the weight satisfies `|φ_k(x') − φ_k(x)| ≤ L (x' − x)`.  The
metric CFL condition `MetricCFL` is exactly what makes the unprojected update non-decreasing in
both regimes of the floor.

## Results

* `metric_mono_core` (scalar core): the update
  `x ↦ x + h φ(x) (a − d (x − μk)/max (y − x) (ℓ d))` is non-decreasing in the own price
  `x ∈ [μk, C]` and in the neighbour `y ≤ C`, provided `|a| ≤ Ā`, `C − μk ≤ R`,
  `h (L Ā ℓ + Φ̄) ≤ ℓ` and `h (L Ā ℓ² d + Φ̄ R) ≤ ℓ² d`.  The neighbour is raised first (the
  damping term is nonnegative); then, with the floor active the slope in `x` is at least
  `1 − h L Ā − h Φ̄/ℓ`, with the floor inactive it is at least `1 − h L Ā − h Φ̄ R/(ℓ² d)`, and
  the two regimes are glued at the kink `y − x = ℓ d` (`metric_mono_core_x`).
* `gridStepM_mono`: under `GridMetric` and `MetricCFL` (with `A k ≤ Ā` and noise `|ζ k| ≤ η`)
  the metric step is monotone on feasible profiles, for every fixed noise vector.
* `gridStepM_mem`, `gridIterM_mem`: the metric step and the metric iterates are feasible.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set

/-! ### The scalar core -/

section Core

/-- **The metric update with a fixed neighbour is non-decreasing on `[μk, C]`.**  Floor active
(`y − x ≤ ℓ d`): slope `≥ 1 − h L Ā − h Φ̄/ℓ`; floor inactive (`y − x' ≥ ℓ d`): slope
`≥ 1 − h L Ā − h Φ̄ R/(ℓ² d)`; mixed: glue at the kink `y − ℓ d`. -/
theorem metric_mono_core_x {μk C R d ℓ h a Abar L φmin φmax : ℝ} {φ : ℝ → ℝ}
    (hd : 0 < d) (hℓ : 0 < ℓ) (hh : 0 ≤ h) (ha : |a| ≤ Abar) (hR : C - μk ≤ R)
    (hφmin : 0 < φmin) (hφlo : ∀ z, μk ≤ z → z ≤ C → φmin ≤ φ z)
    (hφup : ∀ z, μk ≤ z → z ≤ C → φ z ≤ φmax)
    (hL : 0 ≤ L) (hlip : ∀ z' z, μk ≤ z' → z' ≤ z → z ≤ C → |φ z - φ z'| ≤ L * (z - z'))
    (hcfl1 : h * (L * Abar * ℓ + (φmax + L * R)) ≤ ℓ)
    (hcfl2 : h * (L * Abar * (ℓ ^ 2 * d) + (φmax + L * R) * R) ≤ ℓ ^ 2 * d)
    {x x' y : ℝ} (hx : μk ≤ x) (hxx : x ≤ x') (hx' : x' ≤ C) (hy : y ≤ C) :
    x + h * φ x * (a - d * (x - μk) / max (y - x) (ℓ * d))
      ≤ x' + h * φ x' * (a - d * (x' - μk) / max (y - x') (ℓ * d)) := by
  have hR0 : 0 ≤ R := by linarith
  have hℓd : 0 < ℓ * d := mul_pos hℓ hd
  have hAbar : 0 ≤ Abar := (abs_nonneg a).trans ha
  have hφmax : 0 ≤ φmax :=
    hφmin.le.trans ((hφlo x hx (hxx.trans hx')).trans (hφup x hx (hxx.trans hx')))
  have hΦ0 : 0 ≤ φmax + L * R := add_nonneg hφmax (mul_nonneg hL hR0)
  -- increments of the weight and of the damping `φ(z) (z − μk)` on `[u, v]`
  have hinc : ∀ u v, μk ≤ u → u ≤ v → v ≤ C →
      -(Abar * (L * (v - u))) ≤ a * (φ v - φ u) ∧
        φ v * (v - μk) - φ u * (u - μk) ≤ (φmax + L * R) * (v - u) := by
    intro u v hu huv hv
    have hl := hlip u v hu huv hv
    refine ⟨?_, ?_⟩
    · have h1 : |a * (φ v - φ u)| ≤ Abar * (L * (v - u)) := by
        rw [abs_mul]
        exact mul_le_mul ha hl (abs_nonneg _) hAbar
      exact (abs_le.1 h1).1
    · have h1 : φ v * (v - u) ≤ φmax * (v - u) :=
        mul_le_mul_of_nonneg_right (hφup v (hu.trans huv) hv) (by linarith)
      have h2 : (φ v - φ u) * (u - μk) ≤ L * (v - u) * R :=
        calc (φ v - φ u) * (u - μk) ≤ L * (v - u) * (u - μk) :=
              mul_le_mul_of_nonneg_right ((le_abs_self _).trans hl) (by linarith)
          _ ≤ L * (v - u) * R :=
              mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hL (by linarith))
      have e : φ v * (v - μk) - φ u * (u - μk) = φ v * (v - u) + (φ v - φ u) * (u - μk) := by
        ring
      rw [e]
      linarith
  -- the floor is active on `[u, v]`
  have hact : ∀ u v, μk ≤ u → u ≤ v → v ≤ C → y - u ≤ ℓ * d →
      u + h * φ u * (a - d * (u - μk) / max (y - u) (ℓ * d))
        ≤ v + h * φ v * (a - d * (v - μk) / max (y - v) (ℓ * d)) := by
    intro u v hu huv hv hyu
    obtain ⟨h1, h2⟩ := hinc u v hu huv hv
    rw [max_eq_right hyu, max_eq_right (by linarith : y - v ≤ ℓ * d)]
    have key : v + h * φ v * (a - d * (v - μk) / (ℓ * d))
          - (u + h * φ u * (a - d * (u - μk) / (ℓ * d)))
        = ((v - u) * ℓ + h * ℓ * (a * (φ v - φ u))
            - h * (φ v * (v - μk) - φ u * (u - μk))) / ℓ := by
      field_simp
      ring
    have i1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hh hℓ.le)
    have i2 := mul_le_mul_of_nonneg_left h2 hh
    have i3 : 0 ≤ (v - u) * (ℓ - h * (L * Abar * ℓ + (φmax + L * R))) :=
      mul_nonneg (by linarith) (by linarith)
    have hnum : 0 ≤ (v - u) * ℓ + h * ℓ * (a * (φ v - φ u))
        - h * (φ v * (v - μk) - φ u * (u - μk)) := by linarith
    have := div_nonneg hnum hℓ.le
    linarith
  -- the floor is inactive on `[u, v]`
  have hinact : ∀ u v, μk ≤ u → u ≤ v → v ≤ C → ℓ * d ≤ y - v →
      u + h * φ u * (a - d * (u - μk) / max (y - u) (ℓ * d))
        ≤ v + h * φ v * (a - d * (v - μk) / max (y - v) (ℓ * d)) := by
    intro u v hu huv hv hyv
    obtain ⟨h1, h2⟩ := hinc u v hu huv hv
    have hyu : ℓ * d ≤ y - u := by linarith
    rw [max_eq_left hyu, max_eq_left hyv]
    have hpu : 0 < y - u := lt_of_lt_of_le hℓd hyu
    have hpv : 0 < y - v := lt_of_lt_of_le hℓd hyv
    have hQ0 : 0 < (y - u) * (y - v) := mul_pos hpu hpv
    have key : v + h * φ v * (a - d * (v - μk) / (y - v))
          - (u + h * φ u * (a - d * (u - μk) / (y - u)))
        = ((v - u) * ((y - u) * (y - v)) + h * (a * (φ v - φ u)) * ((y - u) * (y - v))
            - h * d * ((φ v * (v - μk) - φ u * (u - μk)) * (y - u)
              + φ u * (u - μk) * (v - u))) / ((y - u) * (y - v)) := by
      field_simp
      ring
    -- `h L Ā ≤ 1` and `h d Φ̄ R ≤ (y − u)(y − v)(1 − h L Ā)`
    have hℓ2d : 0 < ℓ ^ 2 * d := by positivity
    have hc : h * L * Abar ≤ 1 := by
      have hΦR : 0 ≤ h * ((φmax + L * R) * R) := mul_nonneg hh (mul_nonneg hΦ0 hR0)
      have : h * L * Abar * (ℓ ^ 2 * d) ≤ 1 * (ℓ ^ 2 * d) := by linarith
      exact le_of_mul_le_mul_right this hℓ2d
    have hQ : (ℓ * d) ^ 2 ≤ (y - u) * (y - v) := by
      rw [sq]
      exact mul_le_mul hyu hyv hℓd.le hpu.le
    have hQ1 : h * d * (φmax + L * R) * R ≤ (y - u) * (y - v) * (1 - h * L * Abar) := by
      have e1 : (ℓ * d) ^ 2 * (1 - h * L * Abar) ≤ (y - u) * (y - v) * (1 - h * L * Abar) :=
        mul_le_mul_of_nonneg_right hQ (by linarith)
      have e2 := mul_le_mul_of_nonneg_left hcfl2 hd.le
      linarith
    have i1 : h * (-(Abar * (L * (v - u)))) * ((y - u) * (y - v))
        ≤ h * (a * (φ v - φ u)) * ((y - u) * (y - v)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hh) hQ0.le
    have i2 : (φ v * (v - μk) - φ u * (u - μk)) * (y - u) + φ u * (u - μk) * (v - u)
        ≤ (φmax + L * R) * (v - u) * R := by
      have j1 := mul_le_mul_of_nonneg_right h2 hpu.le
      have j2 : φ u * (u - μk) * (v - u) ≤ (φmax + L * R) * (u - μk) * (v - u) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ?_ (by linarith)) (by linarith)
        linarith [hφup u hu (huv.trans hv), mul_nonneg hL hR0]
      have j3 : (φmax + L * R) * (v - u) * (y - μk) ≤ (φmax + L * R) * (v - u) * R :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hΦ0 (by linarith))
      linarith
    have i3 := mul_le_mul_of_nonneg_left i2 (mul_nonneg hh hd.le)
    have i4 : 0 ≤ (v - u) * ((y - u) * (y - v) * (1 - h * L * Abar)
        - h * d * (φmax + L * R) * R) := mul_nonneg (by linarith) (by linarith)
    have hnum : 0 ≤ (v - u) * ((y - u) * (y - v)) + h * (a * (φ v - φ u)) * ((y - u) * (y - v))
        - h * d * ((φ v * (v - μk) - φ u * (u - μk)) * (y - u)
          + φ u * (u - μk) * (v - u)) := by linarith
    have := div_nonneg hnum hQ0.le
    linarith
  rcases le_total (y - x) (ℓ * d) with h1 | h1
  · exact hact x x' hx hxx hx' h1
  · rcases le_total (ℓ * d) (y - x') with h2 | h2
    · exact hinact x x' hx hxx hx' h2
    · -- glue at the kink `y − ℓ d`
      exact (hinact x (y - ℓ * d) hx (by linarith) (by linarith) (by linarith)).trans
        (hact (y - ℓ * d) x' (by linarith) (by linarith) hx' (by linarith))

/-- **Scalar core of the metric monotonicity.**  The metric update
`x + h φ(x) (a − d (x − μk)/max (y − x) (ℓ d))` is non-decreasing in the own price
`x ∈ [μk, C]` and in the neighbour `y ≤ C` (the larger neighbour `y'` is arbitrary), if the
weight satisfies `φmin ≤ φ ≤ φmax` and is `L`-Lipschitz on `[μk, C]`, `|a| ≤ Ā`, `C − μk ≤ R`
and the metric CFL condition `h (L Ā ℓ + Φ̄) ≤ ℓ`, `h (L Ā ℓ² d + Φ̄ R) ≤ ℓ² d` holds
(`Φ̄ = φmax + L R`). -/
theorem metric_mono_core {μk C R d ℓ h a Abar L φmin φmax : ℝ} {φ : ℝ → ℝ}
    (hd : 0 < d) (hℓ : 0 < ℓ) (hh : 0 ≤ h) (ha : |a| ≤ Abar) (hR : C - μk ≤ R)
    (hφmin : 0 < φmin) (hφlo : ∀ z, μk ≤ z → z ≤ C → φmin ≤ φ z)
    (hφup : ∀ z, μk ≤ z → z ≤ C → φ z ≤ φmax)
    (hL : 0 ≤ L) (hlip : ∀ z' z, μk ≤ z' → z' ≤ z → z ≤ C → |φ z - φ z'| ≤ L * (z - z'))
    (hcfl1 : h * (L * Abar * ℓ + (φmax + L * R)) ≤ ℓ)
    (hcfl2 : h * (L * Abar * (ℓ ^ 2 * d) + (φmax + L * R) * R) ≤ ℓ ^ 2 * d)
    {x x' y y' : ℝ} (hx : μk ≤ x) (hxx : x ≤ x') (hx' : x' ≤ C) (hy : y ≤ C) (hyy : y ≤ y') :
    x + h * φ x * (a - d * (x - μk) / max (y - x) (ℓ * d))
      ≤ x' + h * φ x' * (a - d * (x' - μk) / max (y' - x') (ℓ * d)) := by
  have hstep := metric_mono_core_x hd hℓ hh ha hR hφmin hφlo hφup hL hlip hcfl1 hcfl2
    hx hxx hx' hy
  have hℓd : 0 < ℓ * d := mul_pos hℓ hd
  have hφx' : 0 ≤ φ x' := hφmin.le.trans (hφlo x' (hx.trans hxx) hx')
  -- raising the neighbour lowers the damping term
  have h1 : d * (x' - μk) / max (y' - x') (ℓ * d) ≤ d * (x' - μk) / max (y - x') (ℓ * d) :=
    div_le_div_of_nonneg_left (mul_nonneg hd.le (by linarith))
      (lt_of_lt_of_le hℓd (le_max_right _ _)) (max_le_max (by linarith) le_rfl)
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hh hφx')
  generalize d * (x' - μk) / max (y' - x') (ℓ * d) = D' at h1 h2 ⊢
  generalize d * (x' - μk) / max (y - x') (ℓ * d) = D at h1 h2 hstep
  linarith

end Core

/-! ### The monotone metric step -/

section Step

variable {N : ℕ} {A Δ μ : ℕ → ℝ} {φ : ℕ → ℝ → ℝ} {ℓ h : ℝ}

/-- **Monotone metric step.**  Under the grid metric bounds and the metric CFL condition (with
`A k ≤ Ā` and noise `|ζ k| ≤ η` for `k < N`), for every fixed noise vector the metric step is
monotone on feasible profiles: `b ≤ b'` on `[0, N]`, both feasible, gives
`gridStepM ζ b ≤ gridStepM ζ b'` everywhere. -/
theorem gridStepM_mono {R φmin φmax L Abar η : ℝ}
    (hA : ∀ k ≤ N, 0 ≤ A k) (hAbar : ∀ k < N, A k ≤ Abar) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ) (hh : 0 ≤ h) (hR : μ N - μ 0 ≤ R)
    (hφ : GridMetric N μ φ φmin φmax L) (hcfl : MetricCFL N Δ ℓ h R φmax L Abar η)
    {ζ : ℕ → ℝ} (hζ : ∀ k < N, |ζ k| ≤ η) {b b' : ℕ → ℝ}
    (hbb : ∀ k ≤ N, b k ≤ b' k) (hb : ∀ k ≤ N, μ k ≤ b k ∧ b k ≤ μ N)
    (hb' : ∀ k ≤ N, μ k ≤ b' k ∧ b' k ≤ μ N) (k : ℕ) :
    gridStepM N A Δ μ φ ℓ h ζ b k ≤ gridStepM N A Δ μ φ ℓ h ζ b' k := by
  rcases lt_or_ge k N with hk | hk
  · rw [gridStepM_of_lt hk, gridStepM_of_lt hk]
    apply clip_mono
    have ha : |A k + ζ k| ≤ Abar + η := by
      calc |A k + ζ k| ≤ |A k| + |ζ k| := abs_add_le _ _
        _ ≤ Abar + η := by
          rw [abs_of_nonneg (hA k hk.le)]
          linarith [hAbar k hk, hζ k hk]
    have hRk : μ N - μ k ≤ R := by linarith [grid_mu_le hμ (Nat.zero_le k) hk.le]
    have key := metric_mono_core (μk := μ k) (C := μ N) (φ := φ k) (a := A k + ζ k)
      (hΔ k hk) hℓ hh ha hRk hφ.min_pos (hφ.lower k hk) (hφ.upper k hk) hφ.lip_nonneg
      (hφ.lip k hk) hcfl.1 (hcfl.2 k hk) (hb k hk.le).1 (hbb k hk.le) (hb' k hk.le).2
      (hb (k + 1) hk).2 (hbb (k + 1) hk)
    have e : ∀ c : ℕ → ℝ, gridField A Δ μ ℓ c k + ζ k
        = A k + ζ k - Δ k * (c k - μ k) / max (c (k + 1) - c k) (ℓ * Δ k) := fun c => by
      unfold gridField
      ring
    rw [e, e]
    exact key
  · rw [gridStepM_of_ge hk, gridStepM_of_ge hk]

/-- The metric step of any profile is feasible: `μ k ≤ gridStepM ζ b k ≤ μ N` on `[0, N]`. -/
theorem gridStepM_mem (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (ζ b : ℕ → ℝ) :
    ∀ k ≤ N, μ k ≤ gridStepM N A Δ μ φ ℓ h ζ b k ∧ gridStepM N A Δ μ φ ℓ h ζ b k ≤ μ N := by
  intro k hk
  rcases lt_or_ge k N with hkN | hkN
  · rw [gridStepM_of_lt hkN]
    exact ⟨lo_le_clip, clip_le_hi (grid_mu_le hμ hkN.le le_rfl)⟩
  · obtain rfl : k = N := le_antisymm hk hkN
    rw [gridStepM_of_ge le_rfl]
    exact ⟨le_rfl, le_rfl⟩

/-- The metric iterates from a feasible start stay in the feasible box `μ k ≤ b k ≤ μ N`. -/
theorem gridIterM_mem (hμ : ∀ k < N, μ k ≤ μ (k + 1)) {ξ : ℕ → ℕ → ℝ} {b₀ : ℕ → ℝ}
    (hb₀ : ∀ k ≤ N, μ k ≤ b₀ k ∧ b₀ k ≤ μ N) (m : ℕ) :
    ∀ k ≤ N, μ k ≤ gridIterM N A Δ μ φ ℓ h ξ b₀ m k ∧
      gridIterM N A Δ μ φ ℓ h ξ b₀ m k ≤ μ N := by
  cases m with
  | zero => exact hb₀
  | succ m =>
    rw [gridIterM_succ]
    exact gridStepM_mem hμ _ _

end Step

end MobiusPricingGames
