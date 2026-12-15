/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import MobiusPricingGames.Grid.Mirror.Monotone

/-!
# Algorithm 1 for a mirror map: rest point, envelopes, rates, learning

Paper: Algorithm 1, (9), (10), Theorem 3(a), Theorem 3(b), Proposition D.3(b), Corollary 2.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set

/-! ### The rest point -/

section RestPoint

/-- A projected step with a nonnegative step length fixes a feasible point at which the
direction vanishes, or points out of the box. -/
theorem clip_add_mul_eq_self {lo hi x t G : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi) (ht : 0 ≤ t)
    (hG : G = 0 ∨ (x = lo ∧ G ≤ 0) ∨ (x = hi ∧ 0 ≤ G)) : clip lo hi (x + t * G) = x := by
  rcases hG with hG | ⟨hx, hG⟩ | ⟨hx, hG⟩
  · rw [hG, mul_zero, add_zero]
    exact clip_eq_self hlo hhi
  · have h1 : t * G ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hG
    unfold clip
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    exact hx.symm
  · have h1 : 0 ≤ t * G := mul_nonneg ht hG
    unfold clip
    rw [min_eq_left (by linarith), max_eq_right (hlo.trans hhi)]
    exact hx.symm

/-- **Fixed points of a projected step.**  For `lo ≤ x ≤ hi` and `t > 0`,
`clip lo hi (x + t G) = x` iff `G = 0`, or `x = lo` and `G ≤ 0`, or `x = hi` and `G ≥ 0`; in
particular the condition does not depend on the step length `t`. -/
theorem clip_add_mul_eq_self_iff {lo hi x t G : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi) (ht : 0 < t) :
    clip lo hi (x + t * G) = x ↔ G = 0 ∨ (x = lo ∧ G ≤ 0) ∨ (x = hi ∧ 0 ≤ G) := by
  refine ⟨fun hfix => ?_, clip_add_mul_eq_self hlo hhi ht.le⟩
  rcases lt_trichotomy G 0 with hG | hG | hG
  · have h1 : t * G < 0 := mul_neg_of_pos_of_neg ht hG
    unfold clip at hfix
    rw [min_eq_right (by linarith)] at hfix
    rcases le_total lo (x + t * G) with h2 | h2
    · rw [max_eq_right h2] at hfix
      linarith
    · rw [max_eq_left h2] at hfix
      exact Or.inr (Or.inl ⟨hfix.symm, hG.le⟩)
  · exact Or.inl hG
  · have h1 : 0 < t * G := mul_pos ht hG
    unfold clip at hfix
    rcases le_total hi (x + t * G) with h2 | h2
    · rw [min_eq_left h2, max_eq_right (hlo.trans hhi)] at hfix
      exact Or.inr (Or.inr ⟨hfix.symm, hG.le⟩)
    · rw [min_eq_right h2, max_eq_right (by linarith)] at hfix
      linarith

variable {N : ℕ} {A Δ μ : ℕ → ℝ} {φ : ℕ → ℝ → ℝ} {ℓ h : ℝ}

/-- **Same fixed points.**  For `h > 0`, a feasible price `b k` with positive weight is fixed by
the metric step iff it is fixed by the Euclidean step (for every noise vector). -/
theorem gridStepM_eq_self_iff (hh : 0 < h) {ζ b : ℕ → ℝ} {k : ℕ} (hk : k < N)
    (hbk : μ k ≤ b k ∧ b k ≤ μ N) (hφk : 0 < φ k (b k)) :
    gridStepM N A Δ μ φ ℓ h ζ b k = b k ↔ gridStepP N A Δ μ ℓ h ζ b k = b k := by
  rw [gridStepM_of_lt hk, gridStepP_of_lt hk,
    clip_add_mul_eq_self_iff hbk.1 hbk.2 (mul_pos hh hφk), clip_add_mul_eq_self_iff hbk.1 hbk.2 hh]

/-- **Uniqueness of the rest point in a separable geometry.**  For `h > 0` and weights that are
positive on the feasible prices, the rest point is the only feasible profile that is a fixed
point of the noise-free metric step on `[0, N)`. -/
theorem gridRestM_unique (hA : ∀ k ≤ N, 0 ≤ A k) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ) (hh : 0 < h)
    (hφpos : ∀ k < N, ∀ z, μ k ≤ z → z ≤ μ N → 0 < φ k z) {b : ℕ → ℝ}
    (hb : ∀ k ≤ N, μ k ≤ b k ∧ b k ≤ μ N)
    (hfix : ∀ k < N, gridStepM N A Δ μ φ ℓ h (fun _ => 0) b k = b k) :
    ∀ k ≤ N, b k = gridRestP N A Δ μ ℓ k :=
  gridRestP_unique hA hΔ hμ hℓ hh hb fun k hk =>
    (gridStepM_eq_self_iff hh hk (hb k hk.le)
      (hφpos k hk _ (hb k hk.le).1 (hb k hk.le).2)).1 (hfix k hk)

end RestPoint

/-! ### The envelope theorem -/

section Envelope

/-- The weight against a field below `−g + η`: `φ G ≤ −φmin g + φmax η` for
`φmin ≤ φ ≤ φmax`, `φ ≥ 0`, `g ≥ 0`, `η ≥ 0`. -/
theorem metric_weight_mul_le {φ φmin φmax g η G : ℝ} (hlo : φmin ≤ φ) (hup : φ ≤ φmax)
    (hφ0 : 0 ≤ φ) (hg : 0 ≤ g) (hη : 0 ≤ η) (hG : G ≤ -g + η) :
    φ * G ≤ -(φmin * g) + φmax * η := by
  have h1 : φ * G ≤ φ * (-g + η) := mul_le_mul_of_nonneg_left hG hφ0
  have h2 : φmin * g ≤ φ * g := mul_le_mul_of_nonneg_right hlo hg
  have h3 : φ * η ≤ φmax * η := mul_le_mul_of_nonneg_right hup hη
  linarith

/-- The weight against a field above `g − η`: `φ G ≥ φmin g − φmax η` for
`φmin ≤ φ ≤ φmax`, `φ ≥ 0`, `g ≥ 0`, `η ≥ 0`. -/
theorem metric_weight_mul_ge {φ φmin φmax g η G : ℝ} (hlo : φmin ≤ φ) (hup : φ ≤ φmax)
    (hφ0 : 0 ≤ φ) (hg : 0 ≤ g) (hη : 0 ≤ η) (hG : g - η ≤ G) :
    φmin * g - φmax * η ≤ φ * G := by
  have h1 : φ * (g - η) ≤ φ * G := mul_le_mul_of_nonneg_left hG hφ0
  have h2 : φmin * g ≤ φ * g := mul_le_mul_of_nonneg_right hlo hg
  have h3 : φ * η ≤ φmax * η := mul_le_mul_of_nonneg_right hup hη
  linarith

/-- The metric envelope map `E ↦ E − h φmin g E + h φmax η` is nonnegative on `[0, R]`: by
monotonicity it is at least its value at `0`, and `g 0 = 0`. -/
theorem metric_envelope_nonneg {g : ℝ → ℝ} {R ℓ h φmin φmax η E : ℝ} (hℓ : 0 < ℓ) (hh : 0 ≤ h)
    (hφmax : 0 ≤ φmax) (hη : 0 ≤ η) (hg0 : ∀ E ∈ Icc 0 R, 0 ≤ g E)
    (hgℓ : ∀ E ∈ Icc 0 R, ℓ * g E ≤ E)
    (hgmono : MonotoneOn (fun E => E - h * φmin * g E) (Icc 0 R)) (hE : E ∈ Icc 0 R) :
    0 ≤ E - h * φmin * g E + h * φmax * η := by
  have h0 : (0 : ℝ) ∈ Icc 0 R := ⟨le_rfl, hE.1.trans hE.2⟩
  have hg00 : g 0 = 0 :=
    le_antisymm (le_of_mul_le_mul_left (by linarith [hgℓ 0 h0] : ℓ * g 0 ≤ ℓ * 0) hℓ)
      (hg0 0 h0)
  have h1 : 0 - h * φmin * g 0 ≤ E - h * φmin * g E := hgmono h0 hE hE.1
  rw [hg00, mul_zero, sub_zero] at h1
  have := mul_nonneg (mul_nonneg hh hφmax) hη
  linarith

variable {N : ℕ} {A Δ μ : ℕ → ℝ} {φ : ℕ → ℝ → ℝ} {ℓ h η : ℝ}

/-- On a grid with a cell the bounds of a grid metric are ordered, `φmin ≤ φmax`.  (For the
degenerate grid `N = 0` the structure `GridMetric` says nothing about `φmax`.) -/
theorem GridMetric.min_le_max {φmin φmax L : ℝ} (hφ : GridMetric N μ φ φmin φmax L)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hN : 0 < N) : φmin ≤ φmax :=
  (hφ.lower 0 hN (μ N) (grid_mu_le hμ (Nat.zero_le N) le_rfl) le_rfl).trans
    (hφ.upper 0 hN (μ N) (grid_mu_le hμ (Nat.zero_le N) le_rfl) le_rfl)

/-- **Upper barrier in a separable geometry.**  For `E ∈ [0, R]` and noise `ζ k ≤ η`, the
metric step of the barrier `U = min (μ N) (r + E)` lies below
`r k + (E − h φmin g E + h φmax η)` at every `k < N`. -/
theorem gridStepM_upper_barrier (hA : ∀ k ≤ N, 0 ≤ A k) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ) (hh : 0 ≤ h) (hη : 0 ≤ η)
    {R φmin φmax L : ℝ} (hR : μ N - μ 0 ≤ R) (hφ : GridMetric N μ φ φmin φmax L)
    {g : ℝ → ℝ} (hg0 : ∀ E ∈ Icc 0 R, 0 ≤ g E) (hgℓ : ∀ E ∈ Icc 0 R, ℓ * g E ≤ E)
    (hgA : ∀ k < N, ∀ E, 0 ≤ E → E ≤ μ N - μ k → g E * (μ N - μ k) ≤ E * A k)
    (hgmono : MonotoneOn (fun E => E - h * φmin * g E) (Icc 0 R)) {E : ℝ} (hE : E ∈ Icc 0 R)
    {ζ : ℕ → ℝ} {k : ℕ} (hk : k < N) (hζ : ζ k ≤ η) :
    gridStepM N A Δ μ φ ℓ h ζ (fun j => min (μ N) (gridRestP N A Δ μ ℓ j + E)) k
      ≤ gridRestP N A Δ μ ℓ k + (E - h * φmin * g E + h * φmax * η) := by
  have hmem := gridRestP_mem hA hΔ hμ hℓ.le
  obtain ⟨hrk0, hrkC⟩ := hmem k hk.le
  have hμkN := grid_mu_le hμ hk.le le_rfl
  have hφmax : 0 ≤ φmax := hφ.min_pos.le.trans
    ((hφ.lower k hk _ hμkN le_rfl).trans (hφ.upper k hk _ hμkN le_rfl))
  have hΨ0 := metric_envelope_nonneg hℓ hh hφmax hη hg0 hgℓ hgmono hE
  have hμ0k := grid_mu_le hμ (Nat.zero_le k) hk.le
  have hΔk := hΔ k hk
  have hφ0 : ∀ z, μ k ≤ z → z ≤ μ N → 0 ≤ φ k z := fun z h1 h2 =>
    hφ.min_pos.le.trans (hφ.lower k hk z h1 h2)
  rw [gridStepM_of_lt hk]
  set U : ℕ → ℝ := fun j => min (μ N) (gridRestP N A Δ μ ℓ j + E) with hU
  set r := gridRestP N A Δ μ ℓ with hr
  rcases hrkC.lt_or_eq with hlt | heq
  · obtain ⟨hid, hfl⟩ := gridRestP_identity hA hΔ hk hlt
    have hw : 0 < μ N - μ k := by linarith
    refine clip_le_max.trans ((max_le_max le_rfl ?_).trans (max_eq_right (by linarith)).le)
    rcases le_total (r k + E) (μ N) with hcase | hcase
    · -- case (i): the barrier is active at `k`
      have hUk : U k = r k + E := min_eq_right hcase
      have hUk1 : U (k + 1) ≤ r (k + 1) + E := min_le_right _ _
      have hf := gridField_le_of_upper hΔk hℓ hid hrk0 (by linarith : r k - μ k ≤ μ N - μ k)
        hw hE.1 (hgA k hk E hE.1 (by linarith)) hUk hUk1
      rw [min_eq_right hcase]
      have h1 : μ k ≤ r k + E := by linarith [hE.1]
      have hφU := metric_weight_mul_le (hφ.lower k hk _ h1 hcase) (hφ.upper k hk _ h1 hcase)
        (hφ0 _ h1 hcase) (hg0 E hE) hη
        (by linarith : gridField A Δ μ ℓ U k + ζ k ≤ -g E + η)
      have := mul_le_mul_of_nonneg_left hφU hh
      linarith
    · -- case (ii): the barrier sits at the cap
      have hUk : U k = μ N := min_eq_left hcase
      have hUk1 : U (k + 1) ≤ μ N := min_le_left _ _
      rw [min_eq_left hcase, gridField_eq_of_cap hΔk hℓ hUk hUk1]
      have hE' : μ N - r k ∈ Icc 0 R := ⟨by linarith, by linarith⟩
      have hmono : (μ N - r k) - h * φmin * g (μ N - r k) ≤ E - h * φmin * g E :=
        hgmono hE' hE (by linarith)
      have hg' : g (μ N - r k) ≤ (μ N - r k) / ℓ := by
        rw [le_div_iff₀ hℓ]; linarith [hgℓ _ hE']
      have hA' : A k ≤ (r k - μ k) / ℓ := by rw [le_div_iff₀ hℓ]; linarith
      have hsplit : (μ N - μ k) / ℓ = (r k - μ k) / ℓ + (μ N - r k) / ℓ := by
        rw [← add_div]; ring_nf
      have hφN := metric_weight_mul_le (hφ.lower k hk _ hμkN le_rfl)
        (hφ.upper k hk _ hμkN le_rfl) (hφ0 _ hμkN le_rfl) (hg0 _ hE') hη
        (by linarith : A k - (μ N - μ k) / ℓ + ζ k ≤ -g (μ N - r k) + η)
      have := mul_le_mul_of_nonneg_left hφN hh
      linarith
  · calc clip (μ k) (μ N) (U k + h * φ k (U k) * (gridField A Δ μ ℓ U k + ζ k)) ≤ μ N :=
          clip_le_hi hμkN
      _ = r k := heq.symm
      _ ≤ r k + (E - h * φmin * g E + h * φmax * η) := by linarith

/-- **Lower barrier in a separable geometry.**  For `E ∈ [0, R]` and noise `ζ k ≥ −η`, the
metric step of the barrier `L = max μ (r − E)` lies above
`r k − (E − h φmin g E + h φmax η)` at every `k < N`. -/
theorem gridStepM_lower_barrier (hA : ∀ k ≤ N, 0 ≤ A k) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ) (hh : 0 ≤ h) (hη : 0 ≤ η)
    {R φmin φmax L : ℝ} (hR : μ N - μ 0 ≤ R) (hφ : GridMetric N μ φ φmin φmax L)
    {g : ℝ → ℝ} (hg0 : ∀ E ∈ Icc 0 R, 0 ≤ g E) (hgℓ : ∀ E ∈ Icc 0 R, ℓ * g E ≤ E)
    (hgA : ∀ k < N, ∀ E, 0 ≤ E → E ≤ μ N - μ k → g E * (μ N - μ k) ≤ E * A k)
    (hgmono : MonotoneOn (fun E => E - h * φmin * g E) (Icc 0 R)) {E : ℝ} (hE : E ∈ Icc 0 R)
    {ζ : ℕ → ℝ} {k : ℕ} (hk : k < N) (hζ : -η ≤ ζ k) :
    gridRestP N A Δ μ ℓ k - (E - h * φmin * g E + h * φmax * η)
      ≤ gridStepM N A Δ μ φ ℓ h ζ (fun j => max (μ j) (gridRestP N A Δ μ ℓ j - E)) k := by
  have hmem := gridRestP_mem hA hΔ hμ hℓ.le
  obtain ⟨hrk0, hrkC⟩ := hmem k hk.le
  have hμkN := grid_mu_le hμ hk.le le_rfl
  have hφmax : 0 ≤ φmax := hφ.min_pos.le.trans
    ((hφ.lower k hk _ hμkN le_rfl).trans (hφ.upper k hk _ hμkN le_rfl))
  have hΨ0 := metric_envelope_nonneg hℓ hh hφmax hη hg0 hgℓ hgmono hE
  have hμ0k := grid_mu_le hμ (Nat.zero_le k) hk.le
  have hR0 : 0 ≤ R := by linarith [grid_mu_le hμ (Nat.zero_le N) le_rfl]
  have hΔk := hΔ k hk
  have hφ0 : ∀ z, μ k ≤ z → z ≤ μ N → 0 ≤ φ k z := fun z h1 h2 =>
    hφ.min_pos.le.trans (hφ.lower k hk z h1 h2)
  rw [gridStepM_of_lt hk]
  set Lb : ℕ → ℝ := fun j => max (μ j) (gridRestP N A Δ μ ℓ j - E) with hLb
  set r := gridRestP N A Δ μ ℓ with hr
  refine le_clip (by linarith) ?_
  rcases lt_or_ge (μ k) (r k - E) with hcase | hcase
  · -- case (iii): the barrier is active at `k`
    have hLk : Lb k = r k - E := max_eq_right hcase.le
    have hLμ : μ k ≤ Lb k := le_max_left _ _
    have hLk1 : r (k + 1) - E ≤ Lb (k + 1) := le_max_right _ _
    have hgf : g E ≤ gridField A Δ μ ℓ Lb k := by
      rcases hrkC.lt_or_eq with hlt | heq
      · obtain ⟨hid, -⟩ := gridRestP_identity hA hΔ hk hlt
        exact gridField_ge_of_lower hΔk hℓ hid (by linarith : r k - μ k ≤ μ N - μ k)
          (by linarith) hE.1 (hgA k hk E hE.1 (by linarith)) hLk hLμ hLk1
      · have htop := gridRestP_top_floor hA hΔ hμ hℓ.le hk.le heq
        have h1 := gridField_ge_of_lower_cap (b := Lb) hΔk hℓ htop (by rw [hLk, heq]) hLμ
        have h2 : g E ≤ E / ℓ := by rw [le_div_iff₀ hℓ]; linarith [hgℓ E hE]
        linarith
    rw [max_eq_right hcase.le]
    have h1 : r k - E ≤ μ N := by linarith [hE.1]
    have hφL := metric_weight_mul_ge (hφ.lower k hk _ hcase.le h1) (hφ.upper k hk _ hcase.le h1)
      (hφ0 _ hcase.le h1) (hg0 E hE) hη
      (by linarith : g E - η ≤ gridField A Δ μ ℓ Lb k + ζ k)
    have := mul_le_mul_of_nonneg_left hφL hh
    linarith
  · -- case (iv): the barrier sits on the anchor
    have hLk : Lb k = μ k := max_eq_left hcase
    rw [max_eq_left hcase, gridField_of_anchor hLk]
    have hE'' : r k - μ k ∈ Icc 0 R := ⟨by linarith, by linarith⟩
    have hmono : (r k - μ k) - h * φmin * g (r k - μ k) ≤ E - h * φmin * g E :=
      hgmono hE'' hE (by linarith)
    have hgA' : g (r k - μ k) ≤ A k := by
      rcases (sub_nonneg.2 hμkN).lt_or_eq with hw | hw
      · have h1 := hgA k hk (r k - μ k) (by linarith) (by linarith)
        have h2 : (r k - μ k) * A k ≤ (μ N - μ k) * A k :=
          mul_le_mul_of_nonneg_right (by linarith) (hA k hk.le)
        exact le_of_mul_le_mul_right (by linarith : g (r k - μ k) * (μ N - μ k)
          ≤ A k * (μ N - μ k)) hw
      · have h0 : r k - μ k = 0 := by linarith
        rw [h0]
        have h1 := hgℓ 0 ⟨le_rfl, hR0⟩
        have h2 : g 0 ≤ 0 := by nlinarith
        linarith [hA k hk.le]
    have hφμ := metric_weight_mul_ge (hφ.lower k hk _ le_rfl hμkN) (hφ.upper k hk _ le_rfl hμkN)
      (hφ0 _ le_rfl hμkN) (hg0 _ hE'') hη
      (by linarith : g (r k - μ k) - η ≤ A k + ζ k)
    have := mul_le_mul_of_nonneg_left hφμ hh
    linarith

/-- **Envelope theorem in a separable geometry** (Theorem 3(b)).  Let `A ≥ 0`, `Δ > 0`, `μ`
non-decreasing, `R ≥ μ N − μ 0`, floor `ℓ > 0`, step `h ≥ 0`, weights with the grid metric
bounds `0 < φmin ≤ φ ≤ φmax` and Lipschitz constant `L`, `A k ≤ Ā`, noise `|ξ m k| ≤ η`, and the
metric CFL condition.  Let `g ≥ 0` satisfy on `[0, R]`: `ℓ g E ≤ E`, `g E · w k ≤ E · A k` for
`0 ≤ E ≤ w k = μ N − μ k`, and `E ↦ E − h φmin g E` is monotone.  Let the envelope `e` satisfy
`e 0 ≥ R` and `min R (E − h φmin g E + h φmax η) ≤ e (m+1)` for every `E ∈ [0, R]` with
`E ≤ e m`.  Then for every feasible start and every round `m`, `|b^m_k − r_k| ≤ e m` on
`[0, N]`.  (The ordering `φmin ≤ φmax` is automatic when `N ≥ 1`, `GridMetric.min_le_max`; for
`N = 0` it keeps the envelope nonnegative.) -/
theorem gridIterM_envelope (hA : ∀ k ≤ N, 0 ≤ A k) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ) (hh : 0 ≤ h) {R φmin φmax L Abar : ℝ}
    (hR : μ N - μ 0 ≤ R) (hφ : GridMetric N μ φ φmin φmax L) (hφφ : φmin ≤ φmax)
    (hcfl : MetricCFL N Δ ℓ h R φmax L Abar η) (hAbar : ∀ k < N, A k ≤ Abar)
    {ξ : ℕ → ℕ → ℝ} (hξ : ∀ m, ∀ k < N, |ξ m k| ≤ η) (hη : 0 ≤ η)
    {g : ℝ → ℝ} (hg0 : ∀ E ∈ Icc 0 R, 0 ≤ g E) (hgℓ : ∀ E ∈ Icc 0 R, ℓ * g E ≤ E)
    (hgA : ∀ k < N, ∀ E, 0 ≤ E → E ≤ μ N - μ k → g E * (μ N - μ k) ≤ E * A k)
    (hgmono : MonotoneOn (fun E => E - h * φmin * g E) (Icc 0 R))
    {e : ℕ → ℝ} (he0 : R ≤ e 0)
    (hrec : ∀ m, ∀ E ∈ Icc 0 R, E ≤ e m →
      min R (E - h * φmin * g E + h * φmax * η) ≤ e (m + 1))
    {b₀ : ℕ → ℝ} (hb₀ : ∀ k ≤ N, μ k ≤ b₀ k ∧ b₀ k ≤ μ N) :
    ∀ m, ∀ k ≤ N, |gridIterM N A Δ μ φ ℓ h ξ b₀ m k - gridRestP N A Δ μ ℓ k| ≤ e m := by
  have hμ0N : μ 0 ≤ μ N := grid_mu_le hμ (Nat.zero_le N) le_rfl
  have hR0 : 0 ≤ R := by linarith
  have hφmax : 0 ≤ φmax := hφ.min_pos.le.trans hφφ
  have hmem := gridRestP_mem hA hΔ hμ hℓ.le
  have hfeas := gridIterM_mem (A := A) (Δ := Δ) (φ := φ) (ℓ := ℓ) (h := h) (ξ := ξ) hμ hb₀
  have hwR : ∀ k ≤ N, μ N - μ k ≤ R := fun k hk => by
    linarith [grid_mu_le hμ (Nat.zero_le k) hk]
  intro m
  induction m with
  | zero =>
    intro k hk
    have h1 := hb₀ k hk
    have h2 := hmem k hk
    have h3 := hwR k hk
    rw [gridIterM_zero, abs_le]
    constructor <;> linarith
  | succ m ih =>
    intro k hk
    have hem : 0 ≤ e m := (abs_nonneg _).trans (ih 0 (Nat.zero_le _))
    have hE : min (e m) R ∈ Icc (0 : ℝ) R := ⟨le_min hem hR0, min_le_right _ _⟩
    have hrec' := hrec m (min (e m) R) hE (min_le_left _ _)
    have hΨ := metric_envelope_nonneg hℓ hh hφmax hη hg0 hgℓ hgmono hE
    have he1 : 0 ≤ e (m + 1) := le_trans (le_min hR0 hΨ) hrec'
    -- the iterate is sandwiched between the two barriers
    have hbU : ∀ j ≤ N, gridIterM N A Δ μ φ ℓ h ξ b₀ m j
        ≤ min (μ N) (gridRestP N A Δ μ ℓ j + min (e m) R) := by
      intro j hj
      refine le_min (hfeas m j hj).2 ?_
      rcases le_total (e m) R with hle | hle
      · rw [min_eq_left hle]
        linarith [(abs_le.1 (ih j hj)).2]
      · rw [min_eq_right hle]
        linarith [(hfeas m j hj).2, (hmem j hj).1, hwR j hj]
    have hLb : ∀ j ≤ N, max (μ j) (gridRestP N A Δ μ ℓ j - min (e m) R)
        ≤ gridIterM N A Δ μ φ ℓ h ξ b₀ m j := by
      intro j hj
      refine max_le (hfeas m j hj).1 ?_
      rcases le_total (e m) R with hle | hle
      · rw [min_eq_left hle]
        linarith [(abs_le.1 (ih j hj)).1]
      · rw [min_eq_right hle]
        linarith [(hfeas m j hj).1, (hmem j hj).2, hwR j hj]
    have hUfeas : ∀ j ≤ N, μ j ≤ min (μ N) (gridRestP N A Δ μ ℓ j + min (e m) R) ∧
        min (μ N) (gridRestP N A Δ μ ℓ j + min (e m) R) ≤ μ N := fun j hj =>
      ⟨le_min (grid_mu_le hμ hj le_rfl) (by linarith [(hmem j hj).1, hE.1]), min_le_left _ _⟩
    have hLfeas : ∀ j ≤ N, μ j ≤ max (μ j) (gridRestP N A Δ μ ℓ j - min (e m) R) ∧
        max (μ j) (gridRestP N A Δ μ ℓ j - min (e m) R) ≤ μ N := fun j hj =>
      ⟨le_max_left _ _, max_le (grid_mu_le hμ hj le_rfl) (by linarith [(hmem j hj).2, hE.1])⟩
    rw [gridIterM_succ]
    rcases lt_or_ge k N with hkN | hkN
    · have hstepU := gridStepM_mono hA hAbar hΔ hμ hℓ hh hR hφ hcfl (hξ m) hbU (hfeas m)
        hUfeas k
      have hstepL := gridStepM_mono hA hAbar hΔ hμ hℓ hh hR hφ hcfl (hξ m) hLb hLfeas
        (hfeas m) k
      have hup := gridStepM_upper_barrier hA hΔ hμ hℓ hh hη hR hφ hg0 hgℓ hgA hgmono hE hkN
        (abs_le.1 (hξ m k hkN)).2
      have hlo := gridStepM_lower_barrier hA hΔ hμ hℓ hh hη hR hφ hg0 hgℓ hgA hgmono hE hkN
        (abs_le.1 (hξ m k hkN)).1
      have hnew := hfeas (m + 1) k hk
      rw [gridIterM_succ] at hnew
      have hrk := hmem k hk
      have hwk := hwR k hk
      rw [abs_le]
      rcases le_total (min (e m) R - h * φmin * g (min (e m) R) + h * φmax * η) R with hc | hc
      · have he : min (e m) R - h * φmin * g (min (e m) R) + h * φmax * η ≤ e (m + 1) := by
          rwa [min_eq_right hc] at hrec'
        constructor <;> linarith
      · have he : R ≤ e (m + 1) := by rwa [min_eq_left hc] at hrec'
        constructor <;> linarith
    · obtain rfl : k = N := le_antisymm hk hkN
      rw [gridStepM_of_ge le_rfl, gridRestP_top, sub_self, abs_zero]
      exact he1

end Envelope

/-! ### Rates -/

section Rates

/-- **The metric CFL condition bounds the step**: `h φmax ≤ ℓ` (for `L ≥ 0`, `Ā + η ≥ 0`,
`R ≥ 0`). -/
theorem MetricCFL.step_le {N : ℕ} {Δ : ℕ → ℝ} {ℓ h R φmax L Abar η : ℝ}
    (hcfl : MetricCFL N Δ ℓ h R φmax L Abar η) (hℓ : 0 < ℓ) (hh : 0 ≤ h) (hL : 0 ≤ L)
    (hAη : 0 ≤ Abar + η) (hR : 0 ≤ R) : h * φmax ≤ ℓ := by
  have h1 : 0 ≤ L * (Abar + η) * ℓ := mul_nonneg (mul_nonneg hL hAη) hℓ.le
  have h2 : 0 ≤ L * R := mul_nonneg hL hR
  have h3 : h * φmax ≤ h * (L * (Abar + η) * ℓ + (φmax + L * R)) :=
    mul_le_mul_of_nonneg_left (by linarith) hh
  linarith [hcfl.1]

/-- **Non-vacuity of the metric CFL condition**: for every grid, floor `ℓ > 0` and constants
there is a step `h > 0` satisfying it. -/
theorem metricCFL_exists_step {N : ℕ} {Δ : ℕ → ℝ} (hΔ : ∀ k < N, 0 < Δ k) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (R φmax L Abar η : ℝ) : ∃ h > 0, MetricCFL N Δ ℓ h R φmax L Abar η := by
  -- a step in `[0, d/(|c| + 1)]` satisfies `h c ≤ d`
  have key : ∀ c d h : ℝ, 0 < d → 0 ≤ h → h ≤ d / (|c| + 1) → h * c ≤ d := by
    intro c d h hd hh hle
    have h1 : h * c ≤ h * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) hh
    have h2 : h * |c| ≤ d / (|c| + 1) * |c| := mul_le_mul_of_nonneg_right hle (abs_nonneg c)
    have h3 : d / (|c| + 1) * |c| ≤ d := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg c]
    linarith
  -- a smaller step keeps `h c ≤ d` for `d ≥ 0`
  have mono : ∀ c d h h' : ℝ, 0 ≤ h → h ≤ h' → h' * c ≤ d → 0 ≤ d → h * c ≤ d := by
    intro c d h h' hh hhh' hd' hd
    rcases le_total 0 c with hc | hc
    · exact (mul_le_mul_of_nonneg_right hhh' hc).trans hd'
    · exact (mul_nonpos_of_nonneg_of_nonpos hh hc).trans hd
  induction N with
  | zero =>
    exact ⟨ℓ / (|L * (Abar + η) * ℓ + (φmax + L * R)| + 1), by positivity,
      key _ _ _ hℓ (by positivity) le_rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ N ih =>
    obtain ⟨h₀, hh₀, hc₀⟩ := ih (fun k hk => hΔ k (by omega))
    have hΔN := hΔ N (by omega)
    have hd : 0 < ℓ ^ 2 * Δ N := by positivity
    have hpos : 0 < min h₀
        (ℓ ^ 2 * Δ N / (|L * (Abar + η) * (ℓ ^ 2 * Δ N) + (φmax + L * R) * R| + 1)) :=
      lt_min hh₀ (by positivity)
    refine ⟨_, hpos, mono _ _ _ _ hpos.le (min_le_left _ _) hc₀.1 hℓ.le, fun k hk => ?_⟩
    rcases (Nat.lt_succ_iff.1 hk).lt_or_eq with hk' | rfl
    · exact mono _ _ _ _ hpos.le (min_le_left _ _) (hc₀.2 k hk')
        (by have := hΔ k hk; positivity)
    · exact key _ _ _ hd hpos.le (min_le_right _ _)

variable {N : ℕ} {A Δ μ : ℕ → ℝ} {φ : ℕ → ℝ → ℝ} {ℓ h η : ℝ}

/-- **Rates in a separable geometry, `p = 1`.**  If `A k ≥ a (μ N − μ k)` with `a > 0`,
`ℓ a ≤ 1`, `h φmin a ≤ 1` and the hypotheses of the envelope theorem hold, then
`|b^m_k − r_k| ≤ (1 − h φmin a)^m R + φmax η/(φmin a)`. -/
theorem gridIterM_rate_linear (hA : ∀ k ≤ N, 0 ≤ A k) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ) (hh : 0 ≤ h) {R φmin φmax L Abar : ℝ}
    (hR : μ N - μ 0 ≤ R) (hφ : GridMetric N μ φ φmin φmax L) (hφφ : φmin ≤ φmax)
    (hcfl : MetricCFL N Δ ℓ h R φmax L Abar η) (hAbar : ∀ k < N, A k ≤ Abar)
    {ξ : ℕ → ℕ → ℝ} (hξ : ∀ m, ∀ k < N, |ξ m k| ≤ η) (hη : 0 ≤ η)
    {a : ℝ} (ha : 0 < a) (hAa : ∀ k < N, a * (μ N - μ k) ≤ A k) (hℓa : ℓ * a ≤ 1)
    (hha : h * φmin * a ≤ 1) {b₀ : ℕ → ℝ} (hb₀ : ∀ k ≤ N, μ k ≤ b₀ k ∧ b₀ k ≤ μ N) :
    ∀ m, ∀ k ≤ N, |gridIterM N A Δ μ φ ℓ h ξ b₀ m k - gridRestP N A Δ μ ℓ k|
      ≤ (1 - h * φmin * a) ^ m * R + φmax * η / (φmin * a) := by
  have hφmin := hφ.min_pos
  have h1 : 0 ≤ 1 - h * φmin * a := by linarith
  have hφa : 0 < φmin * a := mul_pos hφmin ha
  refine gridIterM_envelope (g := fun E => a * E)
    (e := fun m => (1 - h * φmin * a) ^ m * R + φmax * η / (φmin * a))
    hA hΔ hμ hℓ hh hR hφ hφφ hcfl hAbar hξ hη ?_ ?_ ?_ ?_ ?_ ?_ hb₀
  · intro E hE
    exact mul_nonneg ha.le hE.1
  · intro E hE
    have := mul_le_mul_of_nonneg_right hℓa hE.1
    linarith
  · intro k hk E hE0 _
    have := mul_le_mul_of_nonneg_left (hAa k hk) hE0
    linarith
  · intro x _ y _ hxy
    simp only
    nlinarith [mul_le_mul_of_nonneg_left hxy h1]
  · have : 0 ≤ φmax * η / (φmin * a) :=
      div_nonneg (mul_nonneg (hφmin.le.trans hφφ) hη) hφa.le
    simp only [pow_zero, one_mul]
    linarith
  · intro m E _ hEe
    refine (min_le_right _ _).trans ?_
    have h2 : (1 - h * φmin * a) * E
        ≤ (1 - h * φmin * a) * ((1 - h * φmin * a) ^ m * R + φmax * η / (φmin * a)) :=
      mul_le_mul_of_nonneg_left hEe h1
    have h3 : (1 - h * φmin * a) * (φmax * η / (φmin * a)) + h * φmax * η
        = φmax * η / (φmin * a) := by
      field_simp
      ring
    simp only [pow_succ]
    nlinarith

/-- **Rates in a separable geometry, `p > 1`.**  If `A k ≥ a (μ N − μ k)^p` with `a > 0`, real
`p > 1`, `ℓ a R^(p−1) ≤ 1`, `h φmin a p R^(p−1) ≤ 1` and the hypotheses of
`gridIterM_envelope` hold, then
`|b^m_k − r_k| ≤ max ((2 φmax η/(φmin a))^(1/p)) (R (1 + (p−1)(φmin a/2) R^(p−1) m h)^(−1/(p−1)))`.
This is the Euclidean recursion (`grid_rpow_envelope_rec`) for the win weight `φmin a` and the
noise `φmax η`. -/
theorem gridIterM_rate_rpow (hA : ∀ k ≤ N, 0 ≤ A k) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ) (hh : 0 ≤ h) {R φmin φmax L Abar : ℝ}
    (hR : μ N - μ 0 ≤ R) (hφ : GridMetric N μ φ φmin φmax L) (hφφ : φmin ≤ φmax)
    (hcfl : MetricCFL N Δ ℓ h R φmax L Abar η) (hAbar : ∀ k < N, A k ≤ Abar)
    {ξ : ℕ → ℕ → ℝ} (hξ : ∀ m, ∀ k < N, |ξ m k| ≤ η) (hη : 0 ≤ η)
    {a p : ℝ} (ha : 0 < a) (hp : 1 < p) (hAa : ∀ k < N, a * (μ N - μ k) ^ p ≤ A k)
    (hℓa : ℓ * a * R ^ (p - 1) ≤ 1) (hha : h * φmin * a * p * R ^ (p - 1) ≤ 1)
    {b₀ : ℕ → ℝ} (hb₀ : ∀ k ≤ N, μ k ≤ b₀ k ∧ b₀ k ≤ μ N) :
    ∀ m : ℕ, ∀ k ≤ N, |gridIterM N A Δ μ φ ℓ h ξ b₀ m k - gridRestP N A Δ μ ℓ k|
      ≤ max ((2 * φmax * η / (φmin * a)) ^ (1 / p))
          (R * (1 + (p - 1) * (φmin * a / 2) * R ^ (p - 1) * (m * h)) ^ (-1 / (p - 1))) := by
  have hμ0N : μ 0 ≤ μ N := grid_mu_le hμ (Nat.zero_le N) le_rfl
  have hR0 : 0 ≤ R := by linarith
  have hφmin := hφ.min_pos
  have hφa : 0 < φmin * a := mul_pos hφmin ha
  have hφη : 0 ≤ φmax * η := mul_nonneg (hφmin.le.trans hφφ) hη
  have e2 : (2 : ℝ) * (φmax * η) = 2 * φmax * η := by ring
  refine gridIterM_envelope (g := fun E => a * E ^ p)
    (e := fun m : ℕ => max ((2 * φmax * η / (φmin * a)) ^ (1 / p))
      (R * (1 + (p - 1) * (φmin * a / 2) * R ^ (p - 1) * (m * h)) ^ (-1 / (p - 1))))
    hA hΔ hμ hℓ hh hR hφ hφφ hcfl hAbar hξ hη ?_ ?_ ?_ ?_ ?_ ?_ hb₀
  · intro E hE
    exact mul_nonneg ha.le (Real.rpow_nonneg hE.1 p)
  · intro E hE
    rw [grid_rpow_eq_rpow_sub_one_mul hE.1 hp.le]
    have h1 : E ^ (p - 1) ≤ R ^ (p - 1) := Real.rpow_le_rpow hE.1 hE.2 (by linarith)
    have h2 : ℓ * a * E ^ (p - 1) ≤ ℓ * a * R ^ (p - 1) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hℓ.le ha.le)
    have h3 : ℓ * a * E ^ (p - 1) * E ≤ 1 * E :=
      mul_le_mul_of_nonneg_right (h2.trans hℓa) hE.1
    have h4 : ℓ * (a * (E ^ (p - 1) * E)) = ℓ * a * E ^ (p - 1) * E := by ring
    linarith
  · intro k hk E hE0 hEw
    have hw0 : 0 ≤ μ N - μ k := hE0.trans hEw
    have h1 : E ^ (p - 1) ≤ (μ N - μ k) ^ (p - 1) := Real.rpow_le_rpow hE0 hEw (by linarith)
    have h2 : a * E ^ p * (μ N - μ k) ≤ E * (a * (μ N - μ k) ^ p) := by
      rw [grid_rpow_eq_rpow_sub_one_mul hE0 hp.le, grid_rpow_eq_rpow_sub_one_mul hw0 hp.le]
      have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg ha.le hE0) hw0)
      nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_left (hAa k hk) hE0)
  · intro x hx y hy hxy
    have := grid_sub_mul_rpow_monotoneOn (K := h * φmin * a) (R := R)
      (mul_nonneg (mul_nonneg hh hφmin.le) ha.le) hp.le hha hx hy hxy
    simp only at this ⊢
    have e1 : h * φmin * (a * x ^ p) = h * φmin * a * x ^ p := by ring
    have e3 : h * φmin * (a * y ^ p) = h * φmin * a * y ^ p := by ring
    linarith
  · simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Real.one_rpow, mul_one]
    exact le_max_right _ _
  · intro m E hE hEe
    have hcast : ((m + 1 : ℕ) : ℝ) * h = (m : ℝ) * h + h := by push_cast; ring
    simp only [hcast]
    have key := grid_rpow_envelope_rec (a := φmin * a) (η := φmax * η) hR0 hφa hp hh hφη
      (mul_nonneg (Nat.cast_nonneg m) hh) (by linarith) hE (by rw [e2]; exact hEe)
    rw [e2] at key
    have e1 : E - h * φmin * (a * E ^ p) + h * φmax * η
        = E - h * (φmin * a * E ^ p) + h * (φmax * η) := by ring
    rw [e1]
    exact key

/-- **Cutoff envelope in a separable geometry.**  Under the hypotheses of the envelope theorem
(with `Ā ≥ 0`), if `A k ≥ a > 0` wherever the cost gap `w k = μ N − μ k` exceeds `W ≥ 0`, and
`ℓ a ≤ R`, then `|b^m_k − r_k| ≤ W + (1 − h φmin a/R)^m R + R φmax η/(φmin a)`.  (The metric
CFL condition gives `h φmin ≤ h φmax ≤ ℓ`, hence `h φmin a ≤ R`; `Ā ≥ 0` is automatic when
`N ≥ 1`.) -/
theorem gridIterM_cutoff_envelope (hA : ∀ k ≤ N, 0 ≤ A k) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ) (hh : 0 ≤ h) {R φmin φmax L Abar : ℝ}
    (hR : μ N - μ 0 ≤ R) (hφ : GridMetric N μ φ φmin φmax L) (hφφ : φmin ≤ φmax)
    (hcfl : MetricCFL N Δ ℓ h R φmax L Abar η) (hAbar : ∀ k < N, A k ≤ Abar)
    (hAbar0 : 0 ≤ Abar) {ξ : ℕ → ℕ → ℝ} (hξ : ∀ m, ∀ k < N, |ξ m k| ≤ η) (hη : 0 ≤ η)
    {a W : ℝ} (ha : 0 < a) (hW : 0 ≤ W) (hRpos : 0 < R)
    (haW : ∀ k < N, W < μ N - μ k → a ≤ A k) (hℓa : ℓ * a ≤ R)
    {b₀ : ℕ → ℝ} (hb₀ : ∀ k ≤ N, μ k ≤ b₀ k ∧ b₀ k ≤ μ N) :
    ∀ m, ∀ k ≤ N, |gridIterM N A Δ μ φ ℓ h ξ b₀ m k - gridRestP N A Δ μ ℓ k|
      ≤ W + (1 - h * φmin * a / R) ^ m * R + R * φmax * η / (φmin * a) := by
  have hφmin := hφ.min_pos
  have hφa : 0 < φmin * a := mul_pos hφmin ha
  have hφmax : 0 ≤ φmax := hφmin.le.trans hφφ
  -- the metric CFL condition bounds the step: `h φmin ≤ h φmax ≤ ℓ`
  have hhφ : h * φmin ≤ ℓ :=
    (mul_le_mul_of_nonneg_left hφφ hh).trans
      (hcfl.step_le hℓ hh hφ.lip_nonneg (by linarith) hRpos.le)
  have hha : h * φmin * a ≤ R := (mul_le_mul_of_nonneg_right hhφ ha.le).trans hℓa
  have hq0 : 0 ≤ 1 - h * φmin * a / R := by
    rw [sub_nonneg, div_le_one hRpos]
    exact hha
  have hhaR : h * φmin * (a / R) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hRpos]
    exact hha
  have hRη : 0 ≤ R * φmax * η / (φmin * a) :=
    div_nonneg (mul_nonneg (mul_nonneg hRpos.le hφmax) hη) hφa.le
  -- the map `E ↦ E − h φmin g E` is non-decreasing on all of `ℝ`
  have hmono : ∀ x y : ℝ, x ≤ y →
      x - h * φmin * (a / R * max (x - W) 0) ≤ y - h * φmin * (a / R * max (y - W) 0) := by
    intro x y hxy
    have h1 : max (y - W) 0 - max (x - W) 0 ≤ y - x := by
      rcases le_total (y - W) 0 with hy | hy
      · rw [max_eq_right hy, max_eq_right (by linarith : x - W ≤ 0)]
        linarith
      · rw [max_eq_left hy]
        linarith [le_max_left (x - W) 0]
    have h2 : 0 ≤ max (y - W) 0 - max (x - W) 0 :=
      sub_nonneg.2 (max_le_max (by linarith) le_rfl)
    have h3 : h * φmin * (a / R) * (max (y - W) 0 - max (x - W) 0) ≤ 1 * (y - x) :=
      mul_le_mul hhaR h1 h2 zero_le_one
    nlinarith
  refine gridIterM_envelope (g := fun E => a / R * max (E - W) 0)
    (e := fun m => W + (1 - h * φmin * a / R) ^ m * R + R * φmax * η / (φmin * a))
    hA hΔ hμ hℓ hh hR hφ hφφ hcfl hAbar hξ hη ?_ ?_ ?_ ?_ ?_ ?_ hb₀
  · -- `g ≥ 0`
    intro E _
    exact mul_nonneg (div_nonneg ha.le hRpos.le) (le_max_right _ _)
  · -- `ℓ g E ≤ E`
    intro E hE
    have h1 : ℓ * (a / R) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hRpos]
      exact hℓa
    have h2 : max (E - W) 0 ≤ E := max_le (by linarith) hE.1
    have h3 : 0 ≤ max (E - W) 0 := le_max_right _ _
    calc ℓ * (a / R * max (E - W) 0) = ℓ * (a / R) * max (E - W) 0 := by ring
      _ ≤ 1 * max (E - W) 0 := mul_le_mul_of_nonneg_right h1 h3
      _ ≤ E := by linarith
  · -- `g E · w k ≤ E · A k`
    intro k hk E hE0 hEw
    rcases le_or_gt E W with hEW | hEW
    · rw [max_eq_right (by linarith : E - W ≤ 0), mul_zero, zero_mul]
      exact mul_nonneg hE0 (hA k hk.le)
    · rw [max_eq_left (by linarith : 0 ≤ E - W)]
      have hwR : μ N - μ k ≤ R := by linarith [grid_mu_le hμ (Nat.zero_le k) hk.le]
      have hAk := haW k hk (by linarith)
      have h1 : (E - W) * (μ N - μ k) ≤ E * R := mul_le_mul (by linarith) hwR (by linarith) hE0
      calc a / R * (E - W) * (μ N - μ k) = a / R * ((E - W) * (μ N - μ k)) := by ring
        _ ≤ a / R * (E * R) := mul_le_mul_of_nonneg_left h1 (div_nonneg ha.le hRpos.le)
        _ = E * a := by field_simp
        _ ≤ E * A k := mul_le_mul_of_nonneg_left hAk hE0
  · -- monotonicity of `E ↦ E − h φmin g E`
    intro x _ y _ hxy
    exact hmono x y hxy
  · -- `e 0 ≥ R`
    simp only [pow_zero, one_mul]
    linarith
  · -- the envelope recursion
    intro m E _ hEe
    refine (min_le_right _ _).trans ?_
    have h1 := hmono E _ hEe
    have hp : 0 ≤ (1 - h * φmin * a / R) ^ m := pow_nonneg hq0 m
    have hmax : max (W + (1 - h * φmin * a / R) ^ m * R + R * φmax * η / (φmin * a) - W) 0
        = (1 - h * φmin * a / R) ^ m * R + R * φmax * η / (φmin * a) := by
      rw [max_eq_left (by nlinarith)]
      ring
    have key : W + (1 - h * φmin * a / R) ^ m * R + R * φmax * η / (φmin * a)
        - h * φmin * (a / R
          * max (W + (1 - h * φmin * a / R) ^ m * R + R * φmax * η / (φmin * a) - W) 0)
        + h * φmax * η
        = W + (1 - h * φmin * a / R) ^ (m + 1) * R + R * φmax * η / (φmin * a) := by
      rw [hmax, pow_succ]
      generalize (1 - h * φmin * a / R) ^ m = q
      field_simp
      ring
    linarith

end Rates

/-! ### Frozen barrier geometries -/

section Frozen

variable {N : ℕ} {A Δ μ : ℕ → ℝ} {φ : ℕ → ℝ → ℝ} {ℓ h : ℝ}

/-- **Frozen cap.**  If every weight vanishes at the cap, `φ k (μ N) = 0` for `k < N`, the
pooled profile `b ≡ μ N` is a fixed point of the metric step for every noise vector. -/
theorem gridStepM_frozen_cap (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hφN : ∀ k < N, φ k (μ N) = 0)
    (ζ : ℕ → ℝ) : gridStepM N A Δ μ φ ℓ h ζ (fun _ => μ N) = fun _ => μ N := by
  funext k
  rcases lt_or_ge k N with hk | hk
  · rw [gridStepM_of_lt hk]
    simp only [hφN k hk, mul_zero, zero_mul, add_zero]
    exact clip_eq_self (grid_mu_le hμ hk.le le_rfl) le_rfl
  · exact gridStepM_of_ge hk

/-- At a frozen cap the metric iterates from the pooled profile stay there, for every noise
sequence. -/
theorem gridIterM_frozen_cap (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hφN : ∀ k < N, φ k (μ N) = 0)
    (ξ : ℕ → ℕ → ℝ) (m : ℕ) : gridIterM N A Δ μ φ ℓ h ξ (fun _ => μ N) m = fun _ => μ N := by
  induction m with
  | zero => rfl
  | succ m ih => rw [gridIterM_succ, ih, gridStepM_frozen_cap hμ hφN]

/-- **Frozen anchor.**  If every weight vanishes on the anchor, `φ k (μ k) = 0` for `k < N`,
the anchor profile (`μ k` below the top, `μ N` at the top) is a fixed point of the metric step
for every noise vector. -/
theorem gridStepM_frozen_anchor (hμ : ∀ k < N, μ k ≤ μ (k + 1))
    (hφμ : ∀ k < N, φ k (μ k) = 0) (ζ : ℕ → ℝ) :
    gridStepM N A Δ μ φ ℓ h ζ (fun k => if k < N then μ k else μ N)
      = fun k => if k < N then μ k else μ N := by
  funext k
  rcases lt_or_ge k N with hk | hk
  · rw [gridStepM_of_lt hk]
    simp only [ite_eq_left hk, hφμ k hk, mul_zero, zero_mul, add_zero]
    exact clip_eq_self le_rfl (grid_mu_le hμ hk.le le_rfl)
  · rw [gridStepM_of_ge hk, ite_eq_right (not_lt.2 hk)]

/-- At a frozen anchor the metric iterates from the anchor profile stay there, for every noise
sequence. -/
theorem gridIterM_frozen_anchor (hμ : ∀ k < N, μ k ≤ μ (k + 1))
    (hφμ : ∀ k < N, φ k (μ k) = 0) (ξ : ℕ → ℕ → ℝ) (m : ℕ) :
    gridIterM N A Δ μ φ ℓ h ξ (fun k => if k < N then μ k else μ N) m
      = fun k => if k < N then μ k else μ N := by
  induction m with
  | zero => rfl
  | succ m ih => rw [gridIterM_succ, ih, gridStepM_frozen_anchor hμ hφμ]

/-- The rest point lies below the cap at `k < N` iff the floor target does:
`r k < μ N ↔ μ k + ℓ A k < μ N`.  (So the pooled profile is the rest point iff every floor
target reaches the cap.) -/
theorem gridRestP_lt_top_iff (hA : ∀ k ≤ N, 0 ≤ A k) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 ≤ ℓ) {k : ℕ} (hk : k < N) :
    gridRestP N A Δ μ ℓ k < μ N ↔ μ k + ℓ * A k < μ N := by
  have h1 := (gridRestP_mem hA hΔ hμ hℓ (k + 1) hk).2
  have hAk := hA k hk.le
  have hΔk := hΔ k hk
  rw [gridRestP_of_lt hk]
  constructor
  · intro hlt
    exact (min_lt_iff.1 ((le_max_right _ _).trans_lt hlt)).resolve_right (lt_irrefl _)
  · intro hlt
    have hμk : μ k < μ N := by linarith [mul_nonneg hℓ hAk]
    refine max_lt ?_ ((min_le_left _ _).trans_lt hlt)
    rw [div_lt_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_left h1 hAk, mul_lt_mul_of_pos_left hμk hΔk]

/-- The rest point lies strictly above the anchor at `k < N` when `A k > 0` and `μ k < μ N`. -/
theorem gridRestP_anchor_lt (hℓ : 0 < ℓ) {k : ℕ} (hk : k < N) (hAk : 0 < A k)
    (hμk : μ k < μ N) : μ k < gridRestP N A Δ μ ℓ k := by
  rw [gridRestP_of_lt hk]
  exact lt_max_of_lt_right (lt_min (by linarith [mul_pos hℓ hAk]) hμk)

/-- **A frozen cap traps the pooled profile.**  If every weight vanishes at the cap and some
floor target lies below the cap, `μ k + ℓ A k < μ N`, then the rest point lies strictly below
the cap at `k`, while the metric iterates from the pooled profile `b ≡ μ N` stay at `μ N` for
every noise sequence: they never converge to the rest point. -/
theorem gridIterM_frozen_cap_not_tendsto (hA : ∀ k ≤ N, 0 ≤ A k) (hΔ : ∀ k < N, 0 < Δ k)
    (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 ≤ ℓ) (hφN : ∀ k < N, φ k (μ N) = 0)
    (ξ : ℕ → ℕ → ℝ) {k : ℕ} (hk : k < N) (htarget : μ k + ℓ * A k < μ N) :
    (∀ m, gridIterM N A Δ μ φ ℓ h ξ (fun _ => μ N) m k = μ N) ∧
      gridRestP N A Δ μ ℓ k < μ N ∧
      ¬ Filter.Tendsto (fun m => gridIterM N A Δ μ φ ℓ h ξ (fun _ => μ N) m k) Filter.atTop
        (nhds (gridRestP N A Δ μ ℓ k)) := by
  have hiter : ∀ m, gridIterM N A Δ μ φ ℓ h ξ (fun _ => μ N) m k = μ N := fun m => by
    rw [gridIterM_frozen_cap hμ hφN ξ m]
  have hlt := (gridRestP_lt_top_iff hA hΔ hμ hℓ hk).2 htarget
  refine ⟨hiter, hlt, fun hT => ?_⟩
  simp only [hiter] at hT
  exact hlt.ne' (tendsto_nhds_unique tendsto_const_nhds hT)

/-- **A frozen anchor traps the anchor profile.**  If every weight vanishes on the anchor and
some `k < N` has `A k > 0` and `μ k < μ N`, then the rest point lies strictly above the anchor
at `k`, while the metric iterates from the anchor profile stay at `μ k` for every noise
sequence: they never converge to the rest point. -/
theorem gridIterM_frozen_anchor_not_tendsto (hμ : ∀ k < N, μ k ≤ μ (k + 1)) (hℓ : 0 < ℓ)
    (hφμ : ∀ k < N, φ k (μ k) = 0) (ξ : ℕ → ℕ → ℝ) {k : ℕ} (hk : k < N) (hAk : 0 < A k)
    (hμk : μ k < μ N) :
    (∀ m, gridIterM N A Δ μ φ ℓ h ξ (fun j => if j < N then μ j else μ N) m k = μ k) ∧
      μ k < gridRestP N A Δ μ ℓ k ∧
      ¬ Filter.Tendsto
        (fun m => gridIterM N A Δ μ φ ℓ h ξ (fun j => if j < N then μ j else μ N) m k)
        Filter.atTop (nhds (gridRestP N A Δ μ ℓ k)) := by
  have hiter : ∀ m,
      gridIterM N A Δ μ φ ℓ h ξ (fun j => if j < N then μ j else μ N) m k = μ k := fun m => by
    rw [gridIterM_frozen_anchor hμ hφμ ξ m]
    exact ite_eq_left hk
  have hlt := gridRestP_anchor_lt (Δ := Δ) hℓ hk hAk hμk
  refine ⟨hiter, hlt, fun hT => ?_⟩
  simp only [hiter] at hT
  exact hlt.ne (tendsto_nhds_unique tendsto_const_nhds hT)

end Frozen

/-! ### Learning the equilibrium in a separable geometry -/

/-- **Grid learning in a separable geometry** (the metric form of `PricingGame.grid_learning`).
For every game `G`, every separable geometry `φ` (Assumption 2) and every `ε > 0` there are a
floor `ℓ > 0`, a mesh `δ > 0`, a noise level `η₀ > 0` and a time `T` such that, on every grid
of mesh `≤ δ`, for every bound `Ā` of the win weights on the grid, every step `h > 0` and noise
level `0 ≤ η ≤ η₀` satisfying the metric CFL condition, every noise `|ξ m k| ≤ η` and every
feasible start `μ (c k) ≤ b₀ k ≤ μ 1`, Algorithm 1 in the geometry `φ` is within `ε` of the
rest point `β*` at every grid point once `m h ≥ T`. -/
theorem PricingGame.metric_grid_learning (G : PricingGame) {φ : ℝ → ℝ → ℝ}
    {φmin φmax L : ℝ} (hφ : SeparableMetric G.μ φ φmin φmax L) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ > 0, ∃ δ > 0, ∃ η₀ > 0, ∃ T : ℝ, ∀ (N : ℕ) (c : ℕ → ℝ), c 0 = 0 → c N = 1 →
      (∀ k < N, c k < c (k + 1)) → (∀ k < N, c (k + 1) - c k ≤ δ) →
      ∀ Abar : ℝ, (∀ k < N, G.gridA c k ≤ Abar) →
      ∀ h η : ℝ, 0 < h → 0 ≤ η → η ≤ η₀ → MetricCFL N (G.gridΔ c) ℓ h G.R φmax L Abar η →
      ∀ ξ : ℕ → ℕ → ℝ, (∀ m, ∀ k < N, |ξ m k| ≤ η) →
      ∀ b₀ : ℕ → ℝ, (∀ k ≤ N, G.μ (c k) ≤ b₀ k ∧ b₀ k ≤ G.μ 1) →
      ∀ m : ℕ, T ≤ m * h → ∀ k ≤ N,
        |gridIterM N (G.gridA c) (G.gridΔ c) (G.gridμ c) (gridφ φ c) ℓ h ξ b₀ m k
          - G.rest (c k)| ≤ ε := by
  have hφmin := hφ.min_pos
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hφφ : φmin ≤ φmax :=
    (hφ.lower 1 h1mem (G.μ 1) le_rfl le_rfl).trans (hφ.upper 1 h1mem (G.μ 1) le_rfl le_rfl)
  have hφmax : 0 < φmax := hφmin.trans_le hφφ
  rcases le_or_gt G.R ε with hRε | hRpos
  · -- small range: every feasible value is within `R` of `β*`
    refine ⟨1, one_pos, 1, one_pos, 1, one_pos, 0, ?_⟩
    intro N c hc0 hcN hc _ Abar _ h η _ _ _ _ ξ _ b₀ hb₀ m _ k hk
    have hb₀' : ∀ k ≤ N, G.gridμ c k ≤ b₀ k ∧ b₀ k ≤ G.gridμ c N := by
      rw [G.gridμ_top hcN]
      exact hb₀
    have hfeas := gridIterM_mem (A := G.gridA c) (Δ := G.gridΔ c) (φ := gridφ φ c) (ℓ := 1)
      (h := h) (ξ := ξ) (G.gridμ_mono hc0 hcN hc) hb₀' m k hk
    rw [G.gridμ_top hcN] at hfeas
    have hck := grid_mem_Icc hc0 hcN hc hk
    have hs := G.rest_bounds hck
    have hμ0 : G.μ 0 ≤ G.μ (c k) := G.hμ ⟨le_rfl, zero_le_one⟩ hck hck.1
    have h4 : G.gridμ c k = G.μ (c k) := rfl
    have hR : G.R = G.μ 1 - G.μ 0 := rfl
    rw [abs_le]
    constructor <;> linarith [hfeas.1, hfeas.2, hs.1, hs.2]
  · have hε5 : 0 < ε / 5 := by positivity
    -- the cutoff `d`, the lower bound `a` of `A` below it, and an upper bound `M` of `A`
    obtain ⟨d, hd, hwd⟩ := G.exists_cutoff hε5
    obtain ⟨a, ha, haA⟩ := G.exists_A_lower hd
    obtain ⟨M, hM, hAM⟩ := G.exists_A_bound
    obtain ⟨δ, hδ, hcons⟩ := G.gridRest_consistency hε5
    have hRpos' : 0 < G.R := hε.trans hRpos
    have hφa : 0 < φmin * a := mul_pos hφmin ha
    have hℓpos : 0 < min (G.R / a) (ε / (5 * M)) := lt_min (div_pos hRpos' ha) (by positivity)
    refine ⟨min (G.R / a) (ε / (5 * M)), hℓpos, δ, hδ, φmin * a * ε / (5 * G.R * φmax),
      by positivity, G.R / (φmin * a) * max 0 (Real.log (5 * G.R / ε)), ?_⟩
    intro N c hc0 hcN hc hmesh Abar hAbar h η hh hη hηη₀ hcfl ξ hξ b₀ hb₀ m hT k hk
    set ℓ := min (G.R / a) (ε / (5 * M))
    have hA := G.gridA_nonneg hc0 hcN hc
    have hΔ := G.gridΔ_pos hc0 hcN hc
    have hμ := G.gridμ_mono hc0 hcN hc
    have hb₀' : ∀ k ≤ N, G.gridμ c k ≤ b₀ k ∧ b₀ k ≤ G.gridμ c N := by
      rw [G.gridμ_top hcN]
      exact hb₀
    have hW : 0 ≤ G.μ 1 - G.μ d :=
      sub_nonneg.2 (G.hμ (Ico_subset_Icc_self hd) ⟨zero_le_one, le_rfl⟩ hd.2.le)
    -- above the cost gap `W = μ 1 − μ d` the type lies below the cutoff, so `A ≥ a`
    have haW : ∀ j < N, G.μ 1 - G.μ d < G.gridμ c N - G.gridμ c j → a ≤ G.gridA c j := by
      intro j hj hjW
      rw [G.gridμ_top hcN] at hjW
      have hcj := grid_mem_Icc hc0 hcN hc hj.le
      have hjd : c j ≤ d := by
        by_contra hcon
        push Not at hcon
        have := G.hμ (Ico_subset_Icc_self hd) hcj hcon.le
        have h4 : G.gridμ c j = G.μ (c j) := rfl
        linarith
      exact haA (c j) ⟨hcj.1, hjd⟩
    have hℓa : ℓ * a ≤ G.R := (le_div_iff₀ ha).1 (min_le_left _ _)
    have hℓM : ℓ * M ≤ ε / 5 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 5 * M)).1
        (min_le_right (G.R / a) (ε / (5 * M)))
      linarith
    -- the grid has a cell, so `Ā ≥ A (c 0) ≥ 0`
    have hN : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0
        rw [hc0] at hcN
        exact absurd hcN zero_ne_one
      · exact h0
    have hAbar0 : 0 ≤ Abar := (hA 0 (Nat.zero_le N)).trans (hAbar 0 hN)
    have hgφ := hφ.gridMetric hc0 hcN hc
    -- the metric cutoff envelope, the floor gap and the consistency of the rest point
    have hC4 := gridIterM_cutoff_envelope hA hΔ hμ hℓpos hh.le (G.gridμ_range hc0 hcN).le hgφ
      hφφ hcfl hAbar hAbar0 hξ hη ha hW hRpos' haW hℓa hb₀' m k hk
    have hC1 := gridRestP_floor_gap hA hΔ hμ hℓpos.le hM.le
      (fun j hj => hAM _ (grid_mem_Icc hc0 hcN hc hj.le)) k hk
    have hC2 := hcons N c hc0 hcN hc hmesh k hk
    -- the transient
    have hhφ : h * φmin ≤ ℓ :=
      (mul_le_mul_of_nonneg_left hφφ hh.le).trans
        (hcfl.step_le hℓpos hh.le hφ.lip_nonneg (by linarith) hRpos'.le)
    have hha : h * φmin * a ≤ G.R := (mul_le_mul_of_nonneg_right hhφ ha.le).trans hℓa
    have hq0 : 0 ≤ 1 - h * φmin * a / G.R := by
      rw [sub_nonneg, div_le_one hRpos']
      exact hha
    have h1 : (1 - h * φmin * a / G.R) ^ m ≤ Real.exp (m * -(h * φmin * a / G.R)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ hq0
        (by linarith [Real.add_one_le_exp (-(h * φmin * a / G.R))]) m
    have h2 : Real.log (5 * G.R / ε) ≤ m * (h * φmin * a / G.R) := by
      have h3 : max 0 (Real.log (5 * G.R / ε)) ≤ m * h * (φmin * a) / G.R := by
        rw [le_div_iff₀ hRpos']
        calc max 0 (Real.log (5 * G.R / ε)) * G.R
            = G.R / (φmin * a) * max 0 (Real.log (5 * G.R / ε)) * (φmin * a) := by
              field_simp
          _ ≤ m * h * (φmin * a) := mul_le_mul_of_nonneg_right hT hφa.le
      calc Real.log (5 * G.R / ε) ≤ max 0 (Real.log (5 * G.R / ε)) := le_max_right _ _
        _ ≤ m * h * (φmin * a) / G.R := h3
        _ = m * (h * φmin * a / G.R) := by ring
    have h4 : Real.exp (m * -(h * φmin * a / G.R)) ≤ ε / (5 * G.R) := by
      rw [show (m : ℝ) * -(h * φmin * a / G.R) = -(m * (h * φmin * a / G.R)) by ring]
      calc Real.exp (-(m * (h * φmin * a / G.R))) ≤ Real.exp (-Real.log (5 * G.R / ε)) :=
            Real.exp_le_exp.2 (by linarith)
        _ = ε / (5 * G.R) := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have htrans : (1 - h * φmin * a / G.R) ^ m * G.R ≤ ε / 5 := by
      have := mul_le_mul_of_nonneg_right (h1.trans h4) hRpos'.le
      rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hRpos'.ne'] at this
    -- the noise
    have hnoise : G.R * φmax * η / (φmin * a) ≤ ε / 5 := by
      rw [div_le_iff₀ hφa]
      calc G.R * φmax * η ≤ G.R * φmax * (φmin * a * ε / (5 * G.R * φmax)) :=
            mul_le_mul_of_nonneg_left hηη₀ (mul_nonneg hRpos'.le hφmax.le)
        _ = ε / 5 * (φmin * a) := by field_simp
    rw [abs_le] at hC2 hC4 ⊢
    constructor <;> linarith [hC1.1, hC1.2, hC2.1, hC2.2, hC4.1, hC4.2]

end MobiusPricingGames
