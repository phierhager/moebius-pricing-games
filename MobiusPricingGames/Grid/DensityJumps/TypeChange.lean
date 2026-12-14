/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Model.Members.Allocation

/-!
# Densities with jumps: normalizing the damping by a change of type

Paper: Remark 5.1.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology MeasureTheory

/-! ### The grid iterates only depend on the grid data -/

/-! ### The hypotheses and the normalized type -/

/-- The hypotheses of the change of type (Remark 5.1): `B` may vanish at `0`.  (`B ≥ 0` on `[0,1]` follows from continuity
and `B > 0` on `(0,1)`, so it is not listed.) -/
structure NormalizationData (A B μ : ℝ → ℝ) : Prop where
  continuousOn_A : ContinuousOn A (Icc 0 1)
  continuousOn_B : ContinuousOn B (Icc 0 1)
  continuousOn_μ : ContinuousOn μ (Icc 0 1)
  B_pos : ∀ c ∈ Ioo (0:ℝ) 1, 0 < B c
  A_pos : ∀ c ∈ Ico (0:ℝ) 1, 0 < A c
  monotoneOn_μ : MonotoneOn μ (Icc 0 1)

/-- The normalized type `φ c = X c / X₁`. -/
noncomputable def normType (B : ℝ → ℝ) (c : ℝ) : ℝ := lossCoord B c / lossCoord B 1

/-- Its inverse `Y x = X⁻¹(X₁ x)`: the clamped inverse of `normType B`. -/
noncomputable def normInv (B : ℝ → ℝ) (x : ℝ) : ℝ := impliedType (normType B) x

theorem lossCoord_zero' (B : ℝ → ℝ) : lossCoord B 0 = 0 := intervalIntegral.integral_same

/-- The loss coordinate of a constant damping. -/
theorem lossCoord_const (b t : ℝ) : lossCoord (fun _ ↦ b) t = t * b := by
  simp [lossCoord, ext01]

private theorem mem01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.2 zero_le_one
private theorem mem11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.2 zero_le_one

theorem normType_zero (B : ℝ → ℝ) : normType B 0 = 0 := by
  rw [normType, lossCoord_zero', zero_div]

namespace NormalizationData

variable {A B μ : ℝ → ℝ} (h : NormalizationData A B μ)
include h

theorem lossCoord_hasDerivAt' {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) :
    HasDerivAt (lossCoord B) (B c) c := by
  have := lossCoord_hasDerivAt h.continuousOn_B c
  rwa [ext01_eq B hc] at this

/-- `X₁ = ∫₀¹ B > 0`. -/
theorem lossTotal_pos : 0 < lossCoord B 1 := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((ext01_continuous h.continuousOn_B).intervalIntegrable 0 1) (fun x hx ↦ ?_) zero_lt_one
  rw [ext01_eq B (Ioo_subset_Icc_self hx)]
  exact h.B_pos x hx

theorem lossCoord_strictMonoOn : StrictMonoOn (lossCoord B) (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1) (lossCoord_continuous h.continuousOn_B).continuousOn
    fun x hx ↦ by
      rw [interior_Icc] at hx
      rw [(h.lossCoord_hasDerivAt' (Ioo_subset_Icc_self hx)).deriv]
      exact h.B_pos x hx

theorem normType_continuous : Continuous (normType B) :=
  (lossCoord_continuous h.continuousOn_B).div_const _

theorem normType_strictMonoOn : StrictMonoOn (normType B) (Icc 0 1) := fun _ ha _ hb hab ↦
  div_lt_div_of_pos_right (h.lossCoord_strictMonoOn ha hb hab) h.lossTotal_pos

theorem normType_one : normType B 1 = 1 := div_self h.lossTotal_pos.ne'

theorem normType_mem {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) : normType B c ∈ Icc (0:ℝ) 1 := by
  have h0 := h.normType_strictMonoOn.monotoneOn mem01 hc hc.1
  have h1 := h.normType_strictMonoOn.monotoneOn hc mem11 hc.2
  rw [normType_zero B] at h0
  rw [h.normType_one] at h1
  exact ⟨h0, h1⟩

theorem normType_hasDerivAt {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) :
    HasDerivAt (normType B) (B c / lossCoord B 1) c :=
  (h.lossCoord_hasDerivAt' hc).div_const _

theorem normInv_mem (x : ℝ) : normInv B x ∈ Icc (0:ℝ) 1 :=
  impliedType_mem_Icc h.normType_continuous.continuousOn x

theorem normType_normInv {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : normType B (normInv B x) = x :=
  impliedType_spec h.normType_continuous.continuousOn (by rwa [normType_zero B, h.normType_one])

theorem normInv_normType {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) : normInv B (normType B c) = c :=
  impliedType_apply h.normType_strictMonoOn hc

theorem normInv_zero : normInv B 0 = 0 := by
  simpa [normType_zero B] using h.normInv_normType mem01

theorem normInv_one : normInv B 1 = 1 := by
  simpa [h.normType_one] using h.normInv_normType mem11

theorem normInv_strictMonoOn : StrictMonoOn (normInv B) (Icc 0 1) := by
  intro x hx y hy hxy
  by_contra hle
  have := h.normType_strictMonoOn.monotoneOn (h.normInv_mem y) (h.normInv_mem x) (not_lt.1 hle)
  rw [h.normType_normInv hx, h.normType_normInv hy] at this
  linarith

theorem normInv_lt_one {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : normInv B x < 1 := by
  have := h.normInv_strictMonoOn (Ico_subset_Icc_self hx) mem11 hx.2
  rwa [h.normInv_one] at this

theorem normInv_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : normInv B x ∈ Ioo (0:ℝ) 1 := by
  have h0 := h.normInv_strictMonoOn mem01 (Ioo_subset_Icc_self hx) hx.1
  rw [h.normInv_zero] at h0
  exact ⟨h0, h.normInv_lt_one ⟨hx.1.le, hx.2⟩⟩

theorem normType_mem_Ioo {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) : normType B c ∈ Ioo (0:ℝ) 1 := by
  have h0 := h.normType_strictMonoOn mem01 (Ioo_subset_Icc_self hc) hc.1
  have h1 := h.normType_strictMonoOn (Ioo_subset_Icc_self hc) mem11 hc.2
  rw [normType_zero B] at h0
  rw [h.normType_one] at h1
  exact ⟨h0, h1⟩

theorem normInv_image : normInv B '' Icc 0 1 = Icc 0 1 := by
  refine Subset.antisymm (fun _ ⟨x, _, hx⟩ ↦ hx ▸ h.normInv_mem x) fun c hc ↦ ?_
  exact ⟨normType B c, h.normType_mem hc, h.normInv_normType hc⟩

/-- `Y` is continuous on `[0,1]`: monotone with image `[0,1]`. -/
theorem normInv_continuousOn : ContinuousOn (normInv B) (Icc 0 1) := by
  intro x hx
  have hmono := h.normInv_strictMonoOn.monotoneOn
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · refine (continuousWithinAt_right_of_monotoneOn_of_image_mem_nhdsWithin hmono
      (Icc_mem_nhdsGE zero_lt_one) ?_).mono Icc_subset_Ici_self
    rw [h.normInv_image, h.normInv_zero]
    exact Icc_mem_nhdsGE zero_lt_one
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · refine (continuousWithinAt_left_of_monotoneOn_of_image_mem_nhdsWithin hmono
      (Icc_mem_nhdsLE zero_lt_one) ?_).mono Icc_subset_Iic_self
    rw [h.normInv_image, h.normInv_one]
    exact Icc_mem_nhdsLE zero_lt_one
  · have hc := h.normInv_mem_Ioo ⟨hx0, hx1⟩
    have hca := impliedType_continuousAt h.normType_strictMonoOn
      h.normType_continuous.continuousOn hc
    rw [show normType B (normInv B x) = x from h.normType_normInv hx] at hca
    exact hca.continuousWithinAt

/-- `Y'(x) = X₁ / B (Y x)` at interior `x`. -/
theorem normInv_hasDerivAt {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (normInv B) (lossCoord B 1 / B (normInv B x)) x := by
  have hc := h.normInv_mem_Ioo hx
  have hB := h.B_pos _ hc
  have hd := impliedType_hasDerivAt h.normType_strictMonoOn h.normType_continuous.continuousOn hc
    (div_pos hB h.lossTotal_pos).ne' (h.normType_hasDerivAt (Ioo_subset_Icc_self hc))
  rw [h.normType_normInv (Ioo_subset_Icc_self hx), inv_div] at hd
  exact hd

/-! ### The normalized game -/

/-- **The normalized game (Remark 5.1).**  `A ∘ Y`, the constant `X₁` and `μ ∘ Y` satisfy Assumption 1;
in particular the damping is positive at `0` even if `B 0 = 0`. -/
noncomputable def game : PricingGame where
  A := fun x ↦ A (normInv B x)
  B := fun _ ↦ lossCoord B 1
  μ := fun x ↦ μ (normInv B x)
  hAc := h.continuousOn_A.comp h.normInv_continuousOn fun x _ ↦ h.normInv_mem x
  hBc := continuousOn_const
  hμc := h.continuousOn_μ.comp h.normInv_continuousOn fun x _ ↦ h.normInv_mem x
  hApos := fun x hx ↦ h.A_pos _ ⟨(h.normInv_mem x).1, h.normInv_lt_one hx⟩
  hBpos := fun _ _ ↦ h.lossTotal_pos
  hμ := fun _ hx _ hy hxy ↦ h.monotoneOn_μ (h.normInv_mem _) (h.normInv_mem _)
    (h.normInv_strictMonoOn.monotoneOn hx hy hxy)

theorem game_A (x : ℝ) : h.game.A x = A (normInv B x) := rfl
theorem game_B (x : ℝ) : h.game.B x = lossCoord B 1 := rfl
theorem game_μ (x : ℝ) : h.game.μ x = μ (normInv B x) := rfl

/-- **The payoff field transforms correctly**: `(β ∘ Y)'(φ c) = β'(c) X₁ / B(c)`. -/
theorem hasDerivAt_comp_normInv {β : ℝ → ℝ} {c u : ℝ} (hc : c ∈ Ioo (0:ℝ) 1)
    (hβ : HasDerivAt β u c) :
    HasDerivAt (β ∘ normInv B) (u * lossCoord B 1 / B c) (normType B c) := by
  have hcI := Ioo_subset_Icc_self hc
  have hY := h.normInv_hasDerivAt (h.normType_mem_Ioo hc)
  rw [h.normInv_normType hcI] at hY
  have hβ' : HasDerivAt β u (normInv B (normType B c)) := by rwa [h.normInv_normType hcI]
  have := hβ'.comp (normType B c) hY
  rwa [mul_div_assoc]

/-- **The fields agree**: at `x = φ c`, with `β̃ = β ∘ Y`, `β̃'(x) = u X₁ / B c`,
`A c − B c (β c − μ c)/u = (A∘Y) x − X₁ (β̃ x − (μ∘Y) x)/β̃'(x)`. -/
theorem field_eq {β : ℝ → ℝ} {c u : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) (hu : u ≠ 0) :
    h.game.A (normType B c) -
        h.game.B (normType B c) * ((β ∘ normInv B) (normType B c) - h.game.μ (normType B c)) /
          (u * lossCoord B 1 / B c) =
      A c - B c * (β c - μ c) / u := by
  have hcI := Ioo_subset_Icc_self hc
  have hB := (h.B_pos c hc).ne'
  have hX := h.lossTotal_pos.ne'
  simp only [game_A, game_B, game_μ, Function.comp_apply, h.normInv_normType hcI]
  field_simp

/-- **Rest points correspond**: if `s` is continuous on `[0,1]`, solves `A s' = B (s − μ)` on
`(0,1)` and `s 1 = μ 1`, then the rest point of the normalized game is `s ∘ Y` on `[0,1]`. -/
theorem rest_eq {s s' : ℝ → ℝ} (hsc : ContinuousOn s (Icc 0 1))
    (hsd : ∀ c ∈ Ioo (0:ℝ) 1, HasDerivAt s (s' c) c)
    (hse : ∀ c ∈ Ioo (0:ℝ) 1, A c * s' c = B c * (s c - μ c)) (hs1 : s 1 = μ 1) :
    EqOn h.game.rest (s ∘ normInv B) (Icc 0 1) := by
  refine eqOn_of_rest_identity (A := h.game.A) (B := h.game.B) (μ := h.game.μ)
    (s₂' := fun x ↦ s' (normInv B x) * lossCoord B 1 / B (normInv B x))
    (fun x hx ↦ h.game.hApos x (Ioo_subset_Ico_self hx))
    (fun x hx ↦ (h.game.hBpos x (Ioo_subset_Ico_self hx)).le)
    h.game.rest_continuous.continuousOn
    (hsc.comp h.normInv_continuousOn fun x _ ↦ h.normInv_mem x)
    (fun x hx ↦ h.game.rest_hasDerivAt (Ioo_subset_Ico_self hx)) (fun x hx ↦ ?_)
    (fun x hx ↦ h.game.rest_identity hx) (fun x hx ↦ ?_) ?_
  · have hc := h.normInv_mem_Ioo hx
    have hd := h.hasDerivAt_comp_normInv hc (hsd _ hc)
    rwa [h.normType_normInv (Ioo_subset_Icc_self hx)] at hd
  · have hc := h.normInv_mem_Ioo hx
    have hB := (h.B_pos _ hc).ne'
    have he := hse _ hc
    simp only [game_A, game_B, game_μ, Function.comp_apply]
    field_simp
    linear_combination lossCoord B 1 * he
  · rw [h.game.rest_one, Function.comp_apply, game_μ, h.normInv_one, hs1]

/-! ### Grid data are invariant -/

end NormalizationData

/-! ### Games satisfying Assumption 1, and pay-as-bid -/

/-- A game satisfying Assumption 1 satisfies the hypotheses of the change of type (Remark 5.1). -/
theorem PricingGame.normalizationData (G : PricingGame) : NormalizationData G.A G.B G.μ where
  continuousOn_A := G.hAc
  continuousOn_B := G.hBc
  continuousOn_μ := G.hμc
  B_pos := fun c hc ↦ G.hBpos c (Ioo_subset_Ico_self hc)
  A_pos := G.hApos
  monotoneOn_μ := G.hμ

/-- An allocation game with `κ > 0` and `q > 0` on `(0,1)` satisfies the hypotheses of the change of type (Remark 5.1) (no
positivity at `0` needed). -/
theorem AllocationData.normalizationData {Q q m : ℝ → ℝ} (hD : AllocationData Q q m) {κ : ℝ}
    (hκ : 0 < κ) (hq : ∀ c ∈ Ioo (0:ℝ) 1, 0 < q c) :
    NormalizationData (fun c ↦ κ * Q c) (fun c ↦ κ * q c) m where
  continuousOn_A := continuousOn_const.mul hD.continuousOn_Q
  continuousOn_B := continuousOn_const.mul hD.continuousOn_q
  continuousOn_μ := hD.continuousOn_m
  B_pos := fun c hc ↦ mul_pos hκ (hq c hc)
  A_pos := fun c hc ↦ mul_pos hκ (hD.Q_pos c hc)
  monotoneOn_μ := hD.strictMonoOn_m.monotoneOn

/-- **Pay-as-bid with `K` units satisfies the hypotheses of the change of type (Remark 5.1)**, also for `K ≥ 2` where
`B 0 = κ q_K 0 = 0` (`payAsBidq_zero`); its normalized game is a `PricingGame`. -/
theorem payAsBid_normalizationData {f : ℝ → ℝ} {fm fp : ℝ} (hd : CostDensity f fm fp)
    {n K : ℕ} (hK1 : 1 ≤ K) (hKn : K ≤ n - 1) {m : ℝ → ℝ} (hmc : ContinuousOn m (Icc 0 1))
    (hmm : StrictMonoOn m (Icc 0 1)) {κ : ℝ} (hκ : 0 < κ) :
    NormalizationData (fun c ↦ κ * payAsBidQ f n K c) (fun c ↦ κ * payAsBidq f n K c) m :=
  AllocationData.normalizationData (payAsBid_data hd hK1 hKn hmc hmm) hκ
    fun _ hc ↦ payAsBidq_pos hd hK1 hKn hc

end MobiusPricingGames
