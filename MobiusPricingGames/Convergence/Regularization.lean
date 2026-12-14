/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib

/-!
# Regularization from above

Let `A` be continuous on `[0,1]`, positive on `[0,1)`, with `A 1 = 0`. For `k : ℕ` put

`regularization A k c = k c + sup_{x ∈ [c,1]} (A x - k x) = sup_{x ∈ [c,1]} (A x - k (x - c))`.

* `regularization A k` is continuous on `[0,1]`, lies above `A` there and vanishes at `1`
  (`regularization_continuousOn`, `le_regularization`, `regularization_one`);
* on `[0,1]`, `regularization A k = P - Q` with `P c = k c` and
  `Q c = - sup_{x ∈ [c,1]} (A x - k x)`, both continuous and nondecreasing: `Q` is minus a
  running supremum over the shrinking interval `[c,1]` (`regularization_eq_sub`);
* `regularization A k → A` uniformly on `[0,1]`, by uniform continuity of `A` on `[0,1]`
  (`regularization_tendstoUniformlyOn`);
* consequently `regularization A k > 0` on `[0,1)` (`regularization_pos`).

This is a one-sided variant of the Lipschitz-sup regularization `sup_{x ∈ [0,1]} (A x - k |c - x|)`:
taking the supremum only over `[c,1]` builds the vanishing at the top and the splitting into
monotone parts into the construction, so no additional cap `min (·) U` is needed.

The main statement is `exists_regularization`; `exists_regularization_pos` adds positivity on
`[0,1)`.
-/

namespace MobiusPricingGames

open Set Filter Topology

/-! ### The running supremum `c ↦ sup_{x ∈ [c,1]} g x` -/

/-- The affine parametrization `θ ↦ (1 - θ) c + θ` maps `[0,1]` onto `[c,1]`. -/
theorem image_affine_Icc_zero_one_eq {c : ℝ} (hc : c ≤ 1) :
    (fun θ : ℝ ↦ (1 - θ) * c + θ) '' Icc 0 1 = Icc c 1 := by
  rw [← segment_eq_Icc hc, segment_eq_image]
  simp [smul_eq_mul]

/-- The running supremum of a function continuous on `[0,1]` is continuous on `[0,1]`. -/
theorem continuousOn_sSup_image_Icc_one {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    ContinuousOn (fun c ↦ sSup (g '' Icc c 1)) (Icc 0 1) := by
  set G : ℝ → ℝ := fun x ↦ g (max 0 (min x 1)) with hG
  have hGc : Continuous G :=
    hg.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
      (fun x ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩)
  have hGeq : ∀ x ∈ Icc (0 : ℝ) 1, G x = g x := fun x hx ↦ by
    simp only [hG, min_eq_left hx.2, max_eq_right hx.1]
  have hF : Continuous (fun c ↦ sSup ((fun θ ↦ G ((1 - θ) * c + θ)) '' Icc 0 1)) :=
    isCompact_Icc.continuous_sSup (f := fun c θ ↦ G ((1 - θ) * c + θ)) (by fun_prop)
  refine hF.continuousOn.congr ?_
  intro c hc
  change sSup (g '' Icc c 1) = sSup ((fun θ ↦ G ((1 - θ) * c + θ)) '' Icc 0 1)
  rw [← image_image G (fun θ ↦ (1 - θ) * c + θ), image_affine_Icc_zero_one_eq hc.2]
  exact congrArg sSup (image_congr fun x hx ↦ (hGeq x ⟨hc.1.trans hx.1, hx.2⟩).symm)

/-- The running supremum is nonincreasing on `[0,1]`. -/
theorem antitoneOn_sSup_image_Icc_one {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    AntitoneOn (fun c ↦ sSup (g '' Icc c 1)) (Icc 0 1) := by
  intro a ha b hb hab
  exact csSup_le_csSup (isCompact_Icc.bddAbove_image (hg.mono (Icc_subset_Icc ha.1 le_rfl)))
    ((nonempty_Icc.mpr hb.2).image g) (image_mono (Icc_subset_Icc_left hab))

/-- The running supremum dominates the function on `[0,1]`. -/
theorem le_sSup_image_Icc_one {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) : g c ≤ sSup (g '' Icc c 1) :=
  le_csSup (isCompact_Icc.bddAbove_image (hg.mono (Icc_subset_Icc hc.1 le_rfl)))
    (mem_image_of_mem g ⟨le_rfl, hc.2⟩)

/-! ### The regularization -/

/-- Regularization from above: `regularization A k c = k c + sup_{x ∈ [c,1]} (A x - k x)`. -/
noncomputable def regularization (A : ℝ → ℝ) (k : ℕ) (c : ℝ) : ℝ :=
  (k : ℝ) * c + sSup ((fun x ↦ A x - (k : ℝ) * x) '' Icc c 1)

theorem regularization_tilt_continuousOn {A : ℝ → ℝ} (hAc : ContinuousOn A (Icc 0 1)) (k : ℕ) :
    ContinuousOn (fun x ↦ A x - (k : ℝ) * x) (Icc 0 1) :=
  hAc.sub (continuousOn_const.mul continuousOn_id)

theorem regularization_continuousOn {A : ℝ → ℝ} (hAc : ContinuousOn A (Icc 0 1)) (k : ℕ) :
    ContinuousOn (regularization A k) (Icc 0 1) :=
  (continuousOn_const.mul continuousOn_id).add
    (continuousOn_sSup_image_Icc_one (regularization_tilt_continuousOn hAc k))

theorem le_regularization {A : ℝ → ℝ} (hAc : ContinuousOn A (Icc 0 1)) (k : ℕ) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) : A c ≤ regularization A k c := by
  have h := le_sSup_image_Icc_one (regularization_tilt_continuousOn hAc k) hc
  unfold regularization
  linarith

theorem regularization_one (A : ℝ → ℝ) (k : ℕ) : regularization A k 1 = A 1 := by
  rw [regularization, Icc_self, image_singleton, csSup_singleton]
  ring

/-- The splitting of `regularization A k` into a difference of continuous nondecreasing
functions on `[0,1]`. -/
theorem regularization_eq_sub {A : ℝ → ℝ} (hAc : ContinuousOn A (Icc 0 1)) (k : ℕ) :
    ∃ P Q : ℝ → ℝ, ContinuousOn P (Icc 0 1) ∧ MonotoneOn P (Icc 0 1) ∧
      ContinuousOn Q (Icc 0 1) ∧ MonotoneOn Q (Icc 0 1) ∧
      ∀ c ∈ Icc (0 : ℝ) 1, regularization A k c = P c - Q c := by
  have hg := regularization_tilt_continuousOn hAc k
  refine ⟨fun c ↦ (k : ℝ) * c, fun c ↦ -sSup ((fun x ↦ A x - (k : ℝ) * x) '' Icc c 1),
    (continuousOn_const.mul continuousOn_id),
    fun x _ y _ hxy ↦ mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg k),
    (continuousOn_sSup_image_Icc_one hg).neg, (antitoneOn_sSup_image_Icc_one hg).neg, ?_⟩
  intro c _
  simp only [regularization, sub_neg_eq_add]

/-- `regularization A k → A` uniformly on `[0,1]`. -/
theorem regularization_tendstoUniformlyOn {A : ℝ → ℝ} (hAc : ContinuousOn A (Icc 0 1)) :
    TendstoUniformlyOn (regularization A) A atTop (Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨η, hη, hηA⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hAc) (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hAc
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * M / η)
  filter_upwards [eventually_ge_atTop N] with k hk c hc
  have hkη : 2 * M ≤ (k : ℝ) * η := by
    have h1 : 2 * M / η ≤ k := hN.trans (Nat.cast_le.mpr hk)
    rwa [div_le_iff₀ hη] at h1
  have hlow := le_regularization hAc k hc
  have hup : regularization A k c ≤ A c + ε / 2 := by
    have hsup : sSup ((fun x ↦ A x - (k : ℝ) * x) '' Icc c 1) ≤ A c - k * c + ε / 2 := by
      apply csSup_le ((nonempty_Icc.mpr hc.2).image _)
      rintro _ ⟨x, hx, rfl⟩
      have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨hc.1.trans hx.1, hx.2⟩
      have hkx : 0 ≤ (k : ℝ) * (x - c) := mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hx.1)
      by_cases hxc : x - c < η
      · have hd := hηA x hx01 c hc (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
          exact hxc)
        rw [Real.dist_eq] at hd
        have h2 := (abs_lt.mp hd).2
        simp only
        linarith
      · push Not at hxc
        have hAx := (abs_le.mp (hM x hx01)).2
        have hAc' := (abs_le.mp (hM c hc)).1
        have hk2 : (k : ℝ) * η ≤ k * (x - c) := mul_le_mul_of_nonneg_left hxc (Nat.cast_nonneg k)
        simp only
        linarith
    unfold regularization
    linarith
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

/-- Positivity on `[0,1)` is inherited from `A`. -/
theorem regularization_pos {A : ℝ → ℝ} (hAc : ContinuousOn A (Icc 0 1))
    (hApos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < A c) (k : ℕ) {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) :
    0 < regularization A k c :=
  (hApos c hc).trans_le (le_regularization hAc k ⟨hc.1, hc.2.le⟩)

/-- Regularization from above, with positivity of the approximants on `[0,1)`. -/
theorem exists_regularization_pos {A : ℝ → ℝ} (hAc : ContinuousOn A (Set.Icc 0 1))
    (hApos : ∀ c ∈ Set.Ico (0:ℝ) 1, 0 < A c) (hA1 : A 1 = 0) :
    ∃ Ak : ℕ → ℝ → ℝ, (∀ k, ContinuousOn (Ak k) (Set.Icc 0 1)) ∧
      (∀ k, ∀ c ∈ Set.Icc (0:ℝ) 1, A c ≤ Ak k c) ∧ (∀ k, Ak k 1 = 0) ∧
      (∀ k, ∃ P Q : ℝ → ℝ, ContinuousOn P (Set.Icc 0 1) ∧ MonotoneOn P (Set.Icc 0 1) ∧
        ContinuousOn Q (Set.Icc 0 1) ∧ MonotoneOn Q (Set.Icc 0 1) ∧
        ∀ c ∈ Set.Icc (0:ℝ) 1, Ak k c = P c - Q c) ∧
      TendstoUniformlyOn Ak A Filter.atTop (Set.Icc 0 1) ∧
      (∀ k, ∀ c ∈ Set.Ico (0:ℝ) 1, 0 < Ak k c) :=
  ⟨regularization A, regularization_continuousOn hAc, fun k _ hc ↦ le_regularization hAc k hc,
    fun k ↦ (regularization_one A k).trans hA1, regularization_eq_sub hAc,
    regularization_tendstoUniformlyOn hAc, fun k _ hc ↦ regularization_pos hAc hApos k hc⟩

/-- **Regularization from above.** A coefficient `A`, continuous on `[0,1]`, positive on `[0,1)`
and vanishing at `1`, is the uniform limit on `[0,1]` of continuous coefficients `Ak k ≥ A`
vanishing at `1`, each a difference of two continuous nondecreasing functions on `[0,1]`. -/
theorem exists_regularization {A : ℝ → ℝ} (hAc : ContinuousOn A (Set.Icc 0 1))
    (hApos : ∀ c ∈ Set.Ico (0:ℝ) 1, 0 < A c) (hA1 : A 1 = 0) :
    ∃ Ak : ℕ → ℝ → ℝ, (∀ k, ContinuousOn (Ak k) (Set.Icc 0 1)) ∧
      (∀ k, ∀ c ∈ Set.Icc (0:ℝ) 1, A c ≤ Ak k c) ∧ (∀ k, Ak k 1 = 0) ∧
      (∀ k, ∃ P Q : ℝ → ℝ, ContinuousOn P (Set.Icc 0 1) ∧ MonotoneOn P (Set.Icc 0 1) ∧
        ContinuousOn Q (Set.Icc 0 1) ∧ MonotoneOn Q (Set.Icc 0 1) ∧
        ∀ c ∈ Set.Icc (0:ℝ) 1, Ak k c = P c - Q c) ∧
      TendstoUniformlyOn Ak A Filter.atTop (Set.Icc 0 1) := by
  obtain ⟨Ak, h1, h2, h3, h4, h5, -⟩ := exists_regularization_pos hAc hApos hA1
  exact ⟨Ak, h1, h2, h3, h4, h5⟩

end MobiusPricingGames
