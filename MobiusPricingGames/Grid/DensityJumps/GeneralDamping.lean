/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Convergence.Mirror.Theorem
import MobiusPricingGames.Grid.DensityJumps.TypeChange

/-!
# Densities with jumps: discontinuous damping and the loss coordinate

Paper: Remark 5.1.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology MeasureTheory

/-! ### The hypotheses -/

/-- **General damping**: `B` is only integrable, with a strictly increasing loss coordinate. -/
structure GeneralDamping (A B μ : ℝ → ℝ) : Prop where
  continuousOn_A : ContinuousOn A (Icc 0 1)
  continuousOn_μ : ContinuousOn μ (Icc 0 1)
  intervalIntegrable_B : IntervalIntegrable B volume 0 1
  integral_pos : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → 0 < ∫ s in a..b, B s
  A_pos : ∀ c ∈ Ico (0:ℝ) 1, 0 < A c
  monotoneOn_μ : MonotoneOn μ (Icc 0 1)

/-- **Continuous damping `B > 0` on `(0,1)` is a special case.** -/
theorem NormalizationData.generalDamping {A B μ : ℝ → ℝ} (h : NormalizationData A B μ) :
    GeneralDamping A B μ where
  continuousOn_A := h.continuousOn_A
  continuousOn_μ := h.continuousOn_μ
  intervalIntegrable_B := h.continuousOn_B.intervalIntegrable_of_Icc zero_le_one
  integral_pos := fun _ _ ha hab hb ↦ intervalIntegral.intervalIntegral_pos_of_pos_on
    ((h.continuousOn_B.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab.le)
    (fun x hx ↦ h.B_pos x ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩) hab
  A_pos := h.A_pos
  monotoneOn_μ := h.monotoneOn_μ

/-- A game satisfying Assumption 1 has general damping. -/
theorem PricingGame.generalDamping (G : PricingGame) : GeneralDamping G.A G.B G.μ :=
  G.normalizationData.generalDamping

/-- The normalized geometry: type `x` measures prices with the metric of the original type
`Y x`. -/
noncomputable def normMetric (B : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (x z : ℝ) : ℝ := φ (normInv B x) z

/-- A feasible strategy for the anchor `μ`: continuous, nondecreasing, between the anchor and the
cap on `[0,1]`. -/
def GeneralDamping.Feasible (μ b : ℝ → ℝ) : Prop :=
  ContinuousOn b (Icc 0 1) ∧ MonotoneOn b (Icc 0 1) ∧
    ∀ c ∈ Icc (0 : ℝ) 1, μ c ≤ b c ∧ b c ≤ μ 1

private theorem mem01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.2 zero_le_one
private theorem mem11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.2 zero_le_one

namespace GeneralDamping

variable {A B μ : ℝ → ℝ} (h : GeneralDamping A B μ)
include h

/-! ### The loss coordinate -/

theorem intervalIntegrable_ext01 : IntervalIntegrable (ext01 B) volume 0 1 := by
  refine IntervalIntegrable.congr (fun x hx ↦ ?_) h.intervalIntegrable_B
  rw [uIoc_of_le zero_le_one] at hx
  exact (ext01_eq B (Ioc_subset_Icc_self hx)).symm

theorem intervalIntegrable_ext01_of_mem {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (ext01 B) volume a b :=
  h.intervalIntegrable_ext01.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le zero_le_one])
    (by rwa [uIcc_of_le zero_le_one]))

omit h in
theorem integral_ext01 {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ s in a..b, ext01 B s = ∫ s in a..b, B s := by
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le hab] at hx
  exact ext01_eq B ⟨ha.trans hx.1, hx.2.trans hb⟩

/-- Increments of the loss coordinate are integrals of `B`. -/
theorem lossCoord_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    lossCoord B b - lossCoord B a = ∫ s in a..b, B s := by
  rw [lossCoord, lossCoord, intervalIntegral.integral_interval_sub_left
    (h.intervalIntegrable_ext01_of_mem mem01 ⟨ha.trans hab, hb⟩)
    (h.intervalIntegrable_ext01_of_mem mem01 ⟨ha, hab.trans hb⟩), integral_ext01 ha hab hb]

/-- `X₁ = ∫₀¹ B > 0`. -/
theorem lossTotal_pos : 0 < lossCoord B 1 := by
  have := h.lossCoord_sub le_rfl zero_le_one le_rfl
  rw [lossCoord_zero', sub_zero] at this
  rw [this]
  exact h.integral_pos 0 1 le_rfl zero_lt_one le_rfl

theorem lossCoord_strictMonoOn : StrictMonoOn (lossCoord B) (Icc 0 1) := fun a ha b hb hab ↦ by
  have := h.lossCoord_sub ha.1 hab.le hb.2
  have hpos := h.integral_pos a b ha.1 hab hb.2
  linarith

theorem lossCoord_continuousOn : ContinuousOn (lossCoord B) (Icc 0 1) := by
  have := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := 1) (μ := volume)
    (f := ext01 B) (by
      rw [uIcc_of_le zero_le_one]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1
        h.intervalIntegrable_ext01)
  rwa [uIcc_of_le zero_le_one] at this

/-! ### The normalized type -/

theorem normType_continuousOn : ContinuousOn (normType B) (Icc 0 1) :=
  h.lossCoord_continuousOn.div_const _

theorem normType_strictMonoOn : StrictMonoOn (normType B) (Icc 0 1) := fun _ ha _ hb hab ↦
  div_lt_div_of_pos_right (h.lossCoord_strictMonoOn ha hb hab) h.lossTotal_pos

theorem normType_monotoneOn : MonotoneOn (normType B) (Icc 0 1) :=
  h.normType_strictMonoOn.monotoneOn

theorem normType_one : normType B 1 = 1 := div_self h.lossTotal_pos.ne'

theorem normType_mem {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) : normType B c ∈ Icc (0:ℝ) 1 := by
  have h0 := h.normType_strictMonoOn.monotoneOn mem01 hc hc.1
  have h1 := h.normType_strictMonoOn.monotoneOn hc mem11 hc.2
  rw [normType_zero B] at h0
  rw [h.normType_one] at h1
  exact ⟨h0, h1⟩

theorem normInv_mem (x : ℝ) : normInv B x ∈ Icc (0:ℝ) 1 :=
  impliedType_mem_Icc h.normType_continuousOn x

theorem normType_normInv {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : normType B (normInv B x) = x :=
  impliedType_spec h.normType_continuousOn (by rwa [normType_zero B, h.normType_one])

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

theorem normInv_monotoneOn : MonotoneOn (normInv B) (Icc 0 1) :=
  h.normInv_strictMonoOn.monotoneOn

theorem normInv_lt_one {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : normInv B x < 1 := by
  have := h.normInv_strictMonoOn (Ico_subset_Icc_self hx) mem11 hx.2
  rwa [h.normInv_one] at this

theorem normInv_mem_Ico {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : normInv B x ∈ Ico (0:ℝ) 1 :=
  ⟨(h.normInv_mem x).1, h.normInv_lt_one hx⟩

theorem normInv_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : normInv B x ∈ Ioo (0:ℝ) 1 := by
  have h0 := h.normInv_strictMonoOn mem01 (Ioo_subset_Icc_self hx) hx.1
  rw [h.normInv_zero] at h0
  exact ⟨h0, h.normInv_lt_one ⟨hx.1.le, hx.2⟩⟩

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
    have hca := impliedType_continuousAt h.normType_strictMonoOn h.normType_continuousOn hc
    rw [show normType B (normInv B x) = x from h.normType_normInv hx] at hca
    exact hca.continuousWithinAt

/-- `φ` is uniformly continuous on `[0,1]`. -/
theorem normType_uniformContinuousOn : UniformContinuousOn (normType B) (Icc 0 1) :=
  isCompact_Icc.uniformContinuousOn_of_continuous h.normType_continuousOn

/-! ### The normalized game and the normalized geometry -/

/-- **The normalized game**: `A ∘ Y`, the constant `X₁` and `μ ∘ Y` satisfy Assumption 1. -/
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

theorem game_μ_one : h.game.μ 1 = μ 1 := by rw [game_μ, h.normInv_one]

theorem game_μ_normType {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) : h.game.μ (normType B c) = μ c := by
  rw [game_μ, h.normInv_normType hc]

/-- The cost range is invariant: `R = μ 1 − μ 0`. -/
theorem game_R : h.game.R = μ 1 - μ 0 := by
  simp only [PricingGame.R, OptimizationDynamics.Game.MobiusPricing.PricingGame.R, game_μ, h.normInv_one, h.normInv_zero]

/-- The cost gap of the normalized game. -/
theorem game_w (x : ℝ) : h.game.w x = μ 1 - μ (normInv B x) := by
  simp only [PricingGame.w, OptimizationDynamics.Game.MobiusPricing.PricingGame.w, game_μ, h.normInv_one]

/-- **A separable geometry for `(A, B, μ)` is a separable geometry of the normalized game**,
with the same constants. -/
theorem separableMetric {φ : ℝ → ℝ → ℝ} {φmin φmax L : ℝ}
    (hφ : SeparableMetric μ φ φmin φmax L) :
    SeparableMetric h.game.μ (normMetric B φ) φmin φmax L where
  cont := by
    refine hφ.cont.comp ((h.normInv_continuousOn.comp continuousOn_fst fun q hq ↦ hq.1).prodMk
      continuousOn_snd) fun q hq ↦ ⟨h.normInv_mem _, hq.2.1, ?_⟩
    have := hq.2.2
    rwa [h.game_μ_one] at this
  min_pos := hφ.min_pos
  lower := fun x _ z h1 h2 ↦ hφ.lower _ (h.normInv_mem x) z h1 (by rwa [h.game_μ_one] at h2)
  upper := fun x _ z h1 h2 ↦ hφ.upper _ (h.normInv_mem x) z h1 (by rwa [h.game_μ_one] at h2)
  lip_nonneg := hφ.lip_nonneg
  lip := fun x _ z' z h1 h2 h3 ↦ hφ.lip _ (h.normInv_mem x) z' z h1 h2
    (by rwa [h.game_μ_one] at h3)
  damp := fun x _ z' z h1 h2 h3 ↦ hφ.damp _ (h.normInv_mem x) z' z h1 h2
    (by rwa [h.game_μ_one] at h3)

/-- A feasible strategy in the original type is feasible in the normalized type. -/
theorem feasible_comp {b : ℝ → ℝ} (hb : Feasible μ b) : h.game.Feasible (b ∘ normInv B) := by
  refine ⟨hb.1.comp h.normInv_continuousOn fun x _ ↦ h.normInv_mem x,
    fun x hx y hy hxy ↦ hb.2.1 (h.normInv_mem x) (h.normInv_mem y)
      (h.normInv_monotoneOn hx hy hxy), fun x _ ↦ ?_⟩
  rw [game_μ, h.game_μ_one]
  exact hb.2.2 _ (h.normInv_mem x)

/-! ### The rest point -/

/-- **The rest point** for general damping: the rest point of the normalized game, in the
original type. -/
noncomputable def rest (c : ℝ) : ℝ := h.game.rest (normType B c)

theorem game_rest {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : h.game.rest x = h.rest (normInv B x) := by
  rw [rest, h.normType_normInv hx]

/-! ### The solution -/

/-- **The solution for general damping** from `b` in the geometry `φ`: `β(t, c) = β̃(t, φ c)`
on `[0, ∞) × [0,1]` for the solution `β̃` of the normalized game in the geometry
`normMetric B φ` from `b ∘ Y`. -/
def IsSolution (φ : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (β : ℝ → ℝ → ℝ) : Prop :=
  ∃ β' : ℝ → ℝ → ℝ, h.game.IsMetricSolution (normMetric B φ) (b ∘ normInv B) β' ∧
    ∀ t ≥ (0:ℝ), ∀ c ∈ Icc (0:ℝ) 1, β t c = β' t (normType B c)

variable {φ : ℝ → ℝ → ℝ} {φmin φmax L : ℝ} {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ}

/-- The normalized solution is the solution in the normalized type. -/
theorem normalized_eq {β' : ℝ → ℝ → ℝ}
    (hspec : ∀ t ≥ (0:ℝ), ∀ c ∈ Icc (0:ℝ) 1, β t c = β' t (normType B c)) {t x : ℝ}
    (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) : β' t x = β t (normInv B x) := by
  rw [hspec t ht _ (h.normInv_mem x), h.normType_normInv hx]

/-- Transport of an error bound from the normalized type. -/
theorem rest_bound_of_normalized {β' : ℝ → ℝ → ℝ}
    (hspec : ∀ t ≥ (0:ℝ), ∀ c ∈ Icc (0:ℝ) 1, β t c = β' t (normType B c)) {t e : ℝ}
    (ht : 0 ≤ t) (he : ∀ x ∈ Icc (0:ℝ) 1, |β' t x - h.game.rest x| ≤ e) :
    ∀ c ∈ Icc (0:ℝ) 1, |β t c - h.rest c| ≤ e := fun c hc ↦ by
  rw [hspec t ht c hc, rest]
  exact he _ (h.normType_mem hc)

/-- Transport of an error bound to the normalized type. -/
theorem normalized_bound_of_rest {β' : ℝ → ℝ → ℝ}
    (hspec : ∀ t ≥ (0:ℝ), ∀ c ∈ Icc (0:ℝ) 1, β t c = β' t (normType B c)) {t e : ℝ}
    (ht : 0 ≤ t) (he : ∀ c ∈ Icc (0:ℝ) 1, |β t c - h.rest c| ≤ e) :
    ∀ x ∈ Icc (0:ℝ) 1, |β' t x - h.game.rest x| ≤ e := fun x hx ↦ by
  rw [h.normalized_eq hspec ht hx, h.game_rest hx]
  exact he _ (h.normInv_mem x)

/-- **Existence.** -/
theorem exists_solution (hφ : SeparableMetric μ φ φmin φmax L) (hb : Feasible μ b) :
    ∃ β : ℝ → ℝ → ℝ, h.IsSolution φ b β := by
  obtain ⟨β', hβ', -⟩ := h.game.metric_wellposed (h.separableMetric hφ) (h.feasible_comp hb)
  exact ⟨fun t c ↦ β' t (normType B c), β', hβ', fun _ _ _ _ ↦ rfl⟩

variable {h}

/-- **Uniqueness.** -/
theorem IsSolution.unique (hφ : SeparableMetric μ φ φmin φmax L) {γ : ℝ → ℝ → ℝ}
    (hβ : h.IsSolution φ b β) (hγ : h.IsSolution φ b γ) :
    ∀ t ≥ (0:ℝ), ∀ c ∈ Icc (0:ℝ) 1, β t c = γ t c := by
  obtain ⟨β', hβ', hβs⟩ := hβ
  obtain ⟨γ', hγ', hγs⟩ := hγ
  intro t ht c hc
  rw [hβs t ht c hc, hγs t ht c hc]
  exact PricingGame.IsMetricSolution.unique _ (h.separableMetric hφ) hβ' hγ' t ht _
    (h.normType_mem hc)

/-- The solution lies between the anchor and the cap. -/
theorem IsSolution.bounds (hβ : h.IsSolution φ b β) :
    ∀ t ≥ (0:ℝ), ∀ c ∈ Icc (0:ℝ) 1, μ c ≤ β t c ∧ β t c ≤ μ 1 := by
  obtain ⟨β', hβ', hβs⟩ := hβ
  intro t ht c hc
  have := (hβ'.2 t ht).2.2.1 t ⟨ht, le_rfl⟩ _ (h.normType_mem hc)
  rwa [h.game_μ_normType hc, h.game_μ_one, ← hβs t ht c hc] at this

/-- The solution equals the cap at the top type. -/
theorem IsSolution.top (hβ : h.IsSolution φ b β) : ∀ t ≥ (0:ℝ), β t 1 = μ 1 := by
  obtain ⟨β', hβ', hβs⟩ := hβ
  intro t ht
  rw [hβs t ht 1 mem11, h.normType_one, (hβ'.2 t ht).2.1 t ⟨ht, le_rfl⟩, h.game_μ_one]

/-- The solution is nondecreasing in the type. -/
theorem IsSolution.monotone (hb : Feasible μ b) (hβ : h.IsSolution φ b β) {t : ℝ} (ht : 0 ≤ t) :
    MonotoneOn (β t) (Icc 0 1) := by
  obtain ⟨β', hβ', hβs⟩ := hβ
  intro x hx y hy hxy
  rw [hβs t ht x hx, hβs t ht y hy]
  exact PricingGame.IsMetricSolution.monotone (h.feasible_comp hb) hβ' ht
    (h.normType_mem hx) (h.normType_mem hy)
    (h.normType_monotoneOn hx hy hxy)

variable (h) in
/-- **Theorem 1(i) for general damping**: existence, uniqueness, bounds, top value and
monotonicity. -/
theorem wellposed (hφ : SeparableMetric μ φ φmin φmax L) (hb : Feasible μ b) :
    ∃ β : ℝ → ℝ → ℝ, h.IsSolution φ b β ∧
      (∀ γ : ℝ → ℝ → ℝ, h.IsSolution φ b γ →
        ∀ t ≥ (0 : ℝ), ∀ c ∈ Icc (0 : ℝ) 1, γ t c = β t c) ∧
      (∀ t ≥ (0 : ℝ), ∀ c ∈ Icc (0 : ℝ) 1, μ c ≤ β t c ∧ β t c ≤ μ 1) ∧
      (∀ t ≥ (0 : ℝ), β t 1 = μ 1) ∧
      (∀ t ≥ (0 : ℝ), MonotoneOn (β t) (Icc 0 1)) := by
  obtain ⟨β, hβ⟩ := h.exists_solution hφ hb
  exact ⟨β, hβ, fun γ hγ ↦ hγ.unique hφ hβ, hβ.bounds, hβ.top, fun t ht ↦ hβ.monotone hb ht⟩

/-! ### Convergence and rates -/

/-- **Theorem 1(ii), restart, for general damping.** -/
theorem IsSolution.restart (hφ : SeparableMetric μ φ φmin φmax L) (hβ : h.IsSolution φ b β)
    {S t δ : ℝ} (hS : 0 ≤ S) (hSt : S ≤ t) (herr : ∀ c ∈ Icc (0 : ℝ) 1, |β S c - h.rest c| ≤ δ) :
    ∀ c ∈ Icc (0 : ℝ) 1, |β t c - h.rest c| ≤ δ := by
  obtain ⟨β', hβ', hβs⟩ := hβ
  exact h.rest_bound_of_normalized hβs (hS.trans hSt)
    (PricingGame.IsMetricSolution.restart (h.separableMetric hφ) hβ' hS hSt
      (h.normalized_bound_of_rest hβs hS herr))

/-- **Theorem 1(ii), uniform convergence, for general damping.** -/
theorem IsSolution.converges (hφ : SeparableMetric μ φ φmin φmax L) (hβ : h.IsSolution φ b β)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → ∀ c ∈ Icc (0 : ℝ) 1, |β t c - h.rest c| ≤ ε := by
  obtain ⟨β', hβ', hβs⟩ := hβ
  obtain ⟨T, hT, hconv⟩ := PricingGame.IsMetricSolution.converges (h.separableMetric hφ) hβ' hε
  exact ⟨T, hT, fun t ht ↦ h.rest_bound_of_normalized hβs (hT.trans ht) (hconv t ht)⟩

/-- **Theorem 1(ii), power rates, for general damping.**  If `A ≥ a (μ 1 − μ)^p` on `[0,1)`
with `a > 0` and real `p ≥ 1`, the error is at most `powerDecay p (φmin a) (μ 1 − μ 0) t`. -/
theorem IsSolution.power_rate (hφ : SeparableMetric μ φ φmin φmax L) (hβ : h.IsSolution φ b β)
    {p a : ℝ} (hp : 1 ≤ p) (ha : 0 < a) (hgrowth : ∀ c ∈ Ico (0 : ℝ) 1, a * (μ 1 - μ c) ^ p ≤ A c) :
    ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Icc (0 : ℝ) 1,
      |β t c - h.rest c| ≤ powerDecay p (φmin * a) (μ 1 - μ 0) t := by
  obtain ⟨β', hβ', hβs⟩ := hβ
  have hc := PricingGame.IsMetricSolution.power_rate (h.separableMetric hφ) hβ' hp ha (fun x hx ↦ by
    change a * h.game.w x ^ p ≤ h.game.A x
    rw [h.game_w, h.game_A]
    exact hgrowth _ (h.normInv_mem_Ico hx))
  have hR : OptimizationDynamics.Game.MobiusPricing.PricingGame.R h.game = μ 1 - μ 0 := h.game_R
  rw [hR] at hc
  intro t ht
  exact h.rest_bound_of_normalized hβs ht (hc t ht)

end GeneralDamping

/-! ### Algorithm 1: the grid data are invariant -/

/-- At the grid points `k ≤ N` the metric iterates only depend on `A_k`, `Δ_k`, `φ_k` for
`k < N`, on `μ_k` for `k ≤ N` and on the initial values `b₀ k` for `k ≤ N`. -/
theorem gridIterM_congr_grid_le {N : ℕ} {A₁ A₂ Δ₁ Δ₂ μ₁ μ₂ : ℕ → ℝ} {φ₁ φ₂ : ℕ → ℝ → ℝ}
    (hA : ∀ k < N, A₁ k = A₂ k) (hΔ : ∀ k < N, Δ₁ k = Δ₂ k) (hμ : ∀ k ≤ N, μ₁ k = μ₂ k)
    (hφ : ∀ k < N, φ₁ k = φ₂ k) (ℓ step : ℝ) (ξ : ℕ → ℕ → ℝ) {b₁ b₂ : ℕ → ℝ}
    (hb : ∀ k ≤ N, b₁ k = b₂ k) (m : ℕ) :
    ∀ k ≤ N, gridIterM N A₁ Δ₁ μ₁ φ₁ ℓ step ξ b₁ m k =
      gridIterM N A₂ Δ₂ μ₂ φ₂ ℓ step ξ b₂ m k := by
  induction m with
  | zero => exact hb
  | succ m ih =>
    intro k hk
    rw [gridIterM_succ, gridIterM_succ]
    rcases lt_or_eq_of_le hk with hk | rfl
    · rw [gridStepM_of_lt hk, gridStepM_of_lt hk]
      simp only [gridField, ih k hk.le, ih (k + 1) hk, hA k hk, hΔ k hk, hμ k hk.le, hμ N le_rfl,
        hφ k hk]
    · rw [gridStepM_of_ge le_rfl, gridStepM_of_ge le_rfl, hμ k le_rfl]

/-- **The metric iterates only depend on the grid data**: `A_k`, `Δ_k`, `φ_k` for `k < N` and
`μ_k` for `k ≤ N`. -/
theorem gridIterM_congr_grid_data {N : ℕ} {A₁ A₂ Δ₁ Δ₂ μ₁ μ₂ : ℕ → ℝ} {φ₁ φ₂ : ℕ → ℝ → ℝ}
    (hA : ∀ k < N, A₁ k = A₂ k) (hΔ : ∀ k < N, Δ₁ k = Δ₂ k) (hμ : ∀ k ≤ N, μ₁ k = μ₂ k)
    (hφ : ∀ k < N, φ₁ k = φ₂ k) (ℓ step : ℝ) (ξ : ℕ → ℕ → ℝ) (b₀ : ℕ → ℝ) :
    gridIterM N A₁ Δ₁ μ₁ φ₁ ℓ step ξ b₀ = gridIterM N A₂ Δ₂ μ₂ φ₂ ℓ step ξ b₀ := by
  funext m k
  rcases m with _ | m
  · rfl
  by_cases hk : k ≤ N
  · exact gridIterM_congr_grid_le hA hΔ hμ hφ ℓ step ξ (fun _ _ ↦ rfl) (m + 1) k hk
  · rw [gridIterM_succ, gridIterM_succ, gridStepM_of_ge (by omega), gridStepM_of_ge (by omega),
      hμ N le_rfl]

namespace GeneralDamping

variable {A B μ : ℝ → ℝ} (h : GeneralDamping A B μ)
include h

/-- On the normalized grid `x k = φ (c k)`, the win weights are `A (c k)`. -/
theorem game_gridA {c : ℕ → ℝ} {k : ℕ} (hk : c k ∈ Icc (0:ℝ) 1) :
    h.game.gridA (normType B ∘ c) k = A (c k) := by
  simp only [PricingGame.gridA, game_A, Function.comp_apply, h.normInv_normType hk]

/-- On the normalized grid, the cell weights are `Δ_k = X (c (k+1)) − X (c k)`. -/
theorem game_gridΔ {c : ℕ → ℝ} (k : ℕ) :
    h.game.gridΔ (normType B ∘ c) k = lossCoord B (c (k + 1)) - lossCoord B (c k) := by
  have hX := h.lossTotal_pos.ne'
  have hB : h.game.B = fun _ ↦ lossCoord B 1 := rfl
  simp only [PricingGame.gridΔ, PricingGame.X, OptimizationDynamics.Game.MobiusPricing.PricingGame.X,
    hB, lossCoord_const, Function.comp_apply, normType]
  field_simp

/-- On the normalized grid, the anchors are `μ (c k)`. -/
theorem game_gridμ {c : ℕ → ℝ} {k : ℕ} (hk : c k ∈ Icc (0:ℝ) 1) :
    h.game.gridμ (normType B ∘ c) k = μ (c k) := by
  simp only [PricingGame.gridμ, game_μ, Function.comp_apply, h.normInv_normType hk]

/-- On the normalized grid, the metric weights are `φ (c k)`. -/
theorem game_gridφ (φ : ℝ → ℝ → ℝ) {c : ℕ → ℝ} {k : ℕ} (hk : c k ∈ Icc (0:ℝ) 1) :
    gridφ (normMetric B φ) (normType B ∘ c) k = gridφ φ c k := by
  funext z
  simp only [gridφ, normMetric, Function.comp_apply, h.normInv_normType hk]

/-- **Grid data are invariant**: on the grid `x k = φ (c k)` the metric iterates of the
normalized game are those of the original data `A (c k)`, `X (c (k+1)) − X (c k)`, `μ (c k)`,
`φ (c k)`. -/
theorem gridIterM_eq (φ : ℝ → ℝ → ℝ) {N : ℕ} {c : ℕ → ℝ} (hc : ∀ k ≤ N, c k ∈ Icc (0:ℝ) 1)
    (ℓ step : ℝ) (ξ : ℕ → ℕ → ℝ) (b₀ : ℕ → ℝ) :
    gridIterM N (h.game.gridA (normType B ∘ c)) (h.game.gridΔ (normType B ∘ c))
        (h.game.gridμ (normType B ∘ c)) (gridφ (normMetric B φ) (normType B ∘ c)) ℓ step ξ b₀ =
      gridIterM N (fun k ↦ A (c k)) (fun k ↦ lossCoord B (c (k + 1)) - lossCoord B (c k))
        (fun k ↦ μ (c k)) (gridφ φ c) ℓ step ξ b₀ :=
  gridIterM_congr_grid_data (fun k hk ↦ h.game_gridA (hc k hk.le)) (fun k _ ↦ h.game_gridΔ k)
    (fun k hk ↦ h.game_gridμ (hc k hk)) (fun k hk ↦ h.game_gridφ φ (hc k hk.le)) ℓ step ξ b₀

/-- The normalized grid of a grid is a grid. -/
theorem normGrid {N : ℕ} {c : ℕ → ℝ} (hc0 : c 0 = 0) (hcN : c N = 1)
    (hc : ∀ k < N, c k < c (k + 1)) :
    (normType B ∘ c) 0 = 0 ∧ (normType B ∘ c) N = 1 ∧
      ∀ k < N, (normType B ∘ c) k < (normType B ∘ c) (k + 1) := by
  refine ⟨by simp [hc0, normType_zero B], by simp [hcN, h.normType_one], fun k hk ↦ ?_⟩
  exact h.normType_strictMonoOn (grid_mem_Icc hc0 hcN hc hk.le)
    (grid_mem_Icc hc0 hcN hc (Nat.succ_le_of_lt hk)) (hc k hk)

/-- The mesh of the normalized grids tends to zero with the mesh of the grids. -/
theorem normGrid_mesh {c : ℕ → ℕ → ℝ} (hc0 : ∀ N ≥ 1, c N 0 = 0) (hcN : ∀ N ≥ 1, c N N = 1)
    (hc : ∀ N ≥ 1, ∀ k < N, c N k < c N (k + 1))
    (hmesh : ∀ θ > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k < N, c N (k + 1) - c N k ≤ θ) :
    ∀ θ > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k < N,
      (normType B ∘ c N) (k + 1) - (normType B ∘ c N) k ≤ θ := by
  intro θ hθ
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff_le.1 h.normType_uniformContinuousOn θ hθ
  obtain ⟨N₀, hN₀⟩ := hmesh δ hδ
  refine ⟨N₀, fun N hN k hk ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hd := hU _ (grid_mem_Icc (hc0 N hN1) (hcN N hN1) (hc N hN1) (Nat.succ_le_of_lt hk)) _
    (grid_mem_Icc (hc0 N hN1) (hcN N hN1) (hc N hN1) hk.le) (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 (hc N hN1 k hk))]
      exact hN₀ N hN k hk)
  rw [Real.dist_eq] at hd
  exact (le_abs_self _).trans hd

variable {φ : ℝ → ℝ → ℝ} {φmin φmax L : ℝ}

/-- **Theorem 4 for general damping.**  On every sequence of grids whose mesh tends to zero,
with floors `ℓ_N → 0`, steps satisfying the metric CFL condition (for the cell weights
`Δ_k = X (c (k+1)) − X (c k)` and `R = μ 1 − μ 0`) and errors `|ξ| ≤ η_N → 0`, the iterates of
Algorithm 1 in the geometry `φ` with the original grid data converge to the solution, uniformly
on the grid points of every finite horizon. -/
theorem scheme_converges (hφ : SeparableMetric μ φ φmin φmax L) {Abar : ℝ}
    (hAbar : ∀ c ∈ Icc (0 : ℝ) 1, A c ≤ Abar) {b : ℝ → ℝ} (hb : Feasible μ b)
    {β : ℝ → ℝ → ℝ} (hβ : h.IsSolution φ b β)
    {c : ℕ → ℕ → ℝ} (hc0 : ∀ N ≥ 1, c N 0 = 0) (hcN : ∀ N ≥ 1, c N N = 1)
    (hc : ∀ N ≥ 1, ∀ k < N, c N k < c N (k + 1))
    (hmesh : ∀ θ > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k < N, c N (k + 1) - c N k ≤ θ)
    {ℓ step η : ℕ → ℝ} (hℓ : ∀ N ≥ 1, 0 < ℓ N) (hh : ∀ N ≥ 1, 0 < step N)
    (hcfl : ∀ N ≥ 1, MetricCFL N (fun k ↦ lossCoord B (c N (k + 1)) - lossCoord B (c N k))
      (ℓ N) (step N) (μ 1 - μ 0) φmax L Abar (η N))
    (hℓlim : Tendsto ℓ atTop (𝓝 0)) (hηlim : Tendsto η atTop (𝓝 0))
    {ξ : ℕ → ℕ → ℕ → ℝ} (hξ : ∀ N m k, |ξ N m k| ≤ η N) :
    ∀ T ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ m k : ℕ, (m : ℝ) * step N ≤ T →
      k ≤ N →
      |gridIterM N (fun k ↦ A (c N k)) (fun k ↦ lossCoord B (c N (k + 1)) - lossCoord B (c N k))
          (fun k ↦ μ (c N k)) (gridφ φ (c N)) (ℓ N) (step N) (ξ N) (fun k ↦ b (c N k)) m k -
        β (m * step N) (c N k)| ≤ ε := by
  obtain ⟨β', hβ', hβs⟩ := hβ
  have hmem : ∀ N ≥ 1, ∀ k ≤ N, c N k ∈ Icc (0:ℝ) 1 := fun N hN k hk ↦
    grid_mem_Icc (hc0 N hN) (hcN N hN) (hc N hN) hk
  have hcfl' : ∀ N ≥ 1, MetricCFL N (h.game.gridΔ (normType B ∘ c N)) (ℓ N) (step N) h.game.R
      φmax L Abar (η N) := by
    intro N hN
    have hΔ : h.game.gridΔ (normType B ∘ c N) =
        fun k ↦ lossCoord B (c N (k + 1)) - lossCoord B (c N k) := funext fun k ↦ h.game_gridΔ k
    rw [hΔ, h.game_R]
    exact hcfl N hN
  have hconv := h.game.metric_scheme_converges (h.separableMetric hφ)
    (fun x _ ↦ hAbar _ (h.normInv_mem x)) (h.feasible_comp hb) hβ'
    (c := fun N ↦ normType B ∘ c N) (fun N hN ↦ (h.normGrid (hc0 N hN) (hcN N hN) (hc N hN)).1)
    (fun N hN ↦ (h.normGrid (hc0 N hN) (hcN N hN) (hc N hN)).2.1)
    (fun N hN ↦ (h.normGrid (hc0 N hN) (hcN N hN) (hc N hN)).2.2)
    (h.normGrid_mesh hc0 hcN hc hmesh) hℓ hh hcfl' hℓlim hηlim hξ
  intro T hT ε hε
  obtain ⟨N₀, hN₀⟩ := hconv T hT ε hε
  refine ⟨max N₀ 1, fun N hN m k hm hk ↦ ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have hmh : 0 ≤ (m : ℝ) * step N := mul_nonneg (Nat.cast_nonneg m) (hh N hN1).le
  have h1 := hN₀ N (le_of_max_le_left hN) m k hm hk
  rw [gridIterM_congr_grid_le (A₂ := fun k ↦ A (c N k))
    (Δ₂ := fun k ↦ lossCoord B (c N (k + 1)) - lossCoord B (c N k)) (μ₂ := fun k ↦ μ (c N k))
    (φ₂ := gridφ φ (c N)) (b₂ := fun k ↦ b (c N k))
    (fun j hj ↦ h.game_gridA (hmem N hN1 j hj.le)) (fun j _ ↦ h.game_gridΔ j)
    (fun j hj ↦ h.game_gridμ (hmem N hN1 j hj)) (fun j hj ↦ h.game_gridφ φ (hmem N hN1 j hj.le))
    _ _ _ (fun j hj ↦ by simp only [Function.comp_apply, h.normInv_normType (hmem N hN1 j hj)])
    m k hk] at h1
  rw [hβs _ hmh _ (hmem N hN1 k hk)]
  exact h1

end GeneralDamping

/-! ### Consistency with the continuous theory -/

namespace PricingGame

variable (G : PricingGame)

/-- For continuous `B`, `φ' = B / X₁` everywhere (with the constant extension of `B`). -/
theorem normType_hasDerivAt' (y : ℝ) :
    HasDerivAt (normType G.B) (ext01 G.B y / lossCoord G.B 1) y :=
  (lossCoord_hasDerivAt G.hBc y).div_const _

/-- The Hamiltonians agree under the type change: at `c = Y x`, a slope `p` in the normalized
type is the slope `p B(c) / X₁` in the original type. -/
theorem singularH_normalized {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (z p : ℝ) :
    singularH G.A G.B G.μ (normInv G.B x) z (p * (G.B (normInv G.B x) / lossCoord G.B 1)) =
      singularH G.generalDamping.game.A G.generalDamping.game.B G.generalDamping.game.μ x z p := by
  have hX := G.generalDamping.lossTotal_pos.ne'
  have hB := (G.hBpos _ (G.generalDamping.normInv_mem_Ico hx)).ne'
  simp only [singularH, GeneralDamping.game_A, GeneralDamping.game_B, GeneralDamping.game_μ]
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · field_simp

variable {G}

/-- The test functions of the normalized type, in the original type. -/
private theorem test_comp {ψ ψt ψc : ℝ → ℝ → ℝ}
    (hψt : ∀ s x : ℝ, HasDerivAt (fun σ ↦ ψ σ x) (ψt s x) s)
    (hψc : ∀ s x : ℝ, HasDerivAt (fun y ↦ ψ s y) (ψc s x) x)
    (hψtc : Continuous (fun q : ℝ × ℝ ↦ ψt q.1 q.2))
    (hψcc : Continuous (fun q : ℝ × ℝ ↦ ψc q.1 q.2)) :
    (∀ s y : ℝ, HasDerivAt (fun σ ↦ ψ σ (normType G.B y)) (ψt s (normType G.B y)) s) ∧
    (∀ s y : ℝ, HasDerivAt (fun y ↦ ψ s (normType G.B y))
      (ψc s (normType G.B y) * (ext01 G.B y / lossCoord G.B 1)) y) ∧
    Continuous (fun q : ℝ × ℝ ↦ ψt q.1 (normType G.B q.2)) ∧
    Continuous (fun q : ℝ × ℝ ↦ ψc q.1 (normType G.B q.2) * (ext01 G.B q.2 / lossCoord G.B 1)) := by
  have hφc : Continuous (normType G.B) := G.normalizationData.normType_continuous
  refine ⟨fun s y ↦ hψt s _, fun s y ↦ (hψc s _).comp y (G.normType_hasDerivAt' y), ?_, ?_⟩
  · exact hψtc.comp (continuous_fst.prodMk (hφc.comp continuous_snd))
  · exact (hψcc.comp (continuous_fst.prodMk (hφc.comp continuous_snd))).mul
      (((ext01_continuous G.hBc).comp continuous_snd).div_const _)

/-- Maxima and minima are preserved by the type change. -/
private theorem isMaxOn_comp {v : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℝ} {T t x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1)
    (hmax : IsMaxOn (fun q : ℝ × ℝ ↦ v q.1 (normInv G.B q.2) - ψ q.1 q.2) (parabolicBox T)
      (t, x)) :
    IsMaxOn (fun q : ℝ × ℝ ↦ v q.1 q.2 - ψ q.1 (normType G.B q.2)) (parabolicBox T)
      (t, normInv G.B x) := by
  refine isMaxOn_iff.2 fun q hq ↦ ?_
  have := isMaxOn_iff.1 hmax (q.1, normType G.B q.2) ⟨hq.1, G.generalDamping.normType_mem hq.2⟩
  simp only [G.generalDamping.normInv_normType hq.2] at this
  simpa only [G.generalDamping.normType_normInv hx] using this

private theorem isMinOn_comp {v : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℝ} {T t x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1)
    (hmin : IsMinOn (fun q : ℝ × ℝ ↦ v q.1 (normInv G.B q.2) - ψ q.1 q.2) (parabolicBox T)
      (t, x)) :
    IsMinOn (fun q : ℝ × ℝ ↦ v q.1 q.2 - ψ q.1 (normType G.B q.2)) (parabolicBox T)
      (t, normInv G.B x) := by
  refine isMinOn_iff.2 fun q hq ↦ ?_
  have := isMinOn_iff.1 hmin (q.1, normType G.B q.2) ⟨hq.1, G.generalDamping.normType_mem hq.2⟩
  simp only [G.generalDamping.normInv_normType hq.2] at this
  simpa only [G.generalDamping.normType_normInv hx] using this

/-- **Subsolutions transfer to the normalized type.** -/
theorem isMetricSub_normalized {φ : ℝ → ℝ → ℝ} {T : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : IsMetricSub φ G.A G.B G.μ T v) :
    IsMetricSub (normMetric G.B φ) G.generalDamping.game.A G.generalDamping.game.B
      G.generalDamping.game.μ T (fun t x ↦ v t (normInv G.B x)) := by
  intro ψ ψt ψc t x ht hx hψt hψc hψtc hψcc hmax
  have hD := G.generalDamping
  have hc := hD.normInv_mem_Ico hx
  have hxI := Ico_subset_Icc_self hx
  have hpos : 0 < G.B (normInv G.B x) / lossCoord G.B 1 :=
    div_pos (G.hBpos _ hc) hD.lossTotal_pos
  obtain ⟨d1, d2, d3, d4⟩ := test_comp (G := G) hψt hψc hψtc hψcc
  have key := hv _ _ _ t _ ht hc d1 d2 d3 d4 (isMaxOn_comp hxI hmax)
  simp only [hD.normType_normInv hxI, ext01_eq G.B (Ico_subset_Icc_self hc),
    G.singularH_normalized hx] at key
  obtain ⟨k1, k2⟩ := key
  simp only [normMetric, GeneralDamping.game_A, GeneralDamping.game_μ]
  refine ⟨fun hlt ↦ ?_, k2⟩
  obtain ⟨p1, p2⟩ := k1 hlt
  exact ⟨(mul_pos_iff_of_pos_right hpos).1 p1, p2⟩

/-- **Supersolutions transfer to the normalized type.** -/
theorem isMetricSuper_normalized {φ : ℝ → ℝ → ℝ} {T : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : IsMetricSuper φ G.A G.B G.μ T v) :
    IsMetricSuper (normMetric G.B φ) G.generalDamping.game.A G.generalDamping.game.B
      G.generalDamping.game.μ T (fun t x ↦ v t (normInv G.B x)) := by
  intro ψ ψt ψc t x ht hx hψt hψc hψtc hψcc hmin hp
  have hD := G.generalDamping
  have hc := hD.normInv_mem_Ico hx
  have hxI := Ico_subset_Icc_self hx
  have hpos : 0 < G.B (normInv G.B x) / lossCoord G.B 1 :=
    div_pos (G.hBpos _ hc) hD.lossTotal_pos
  obtain ⟨d1, d2, d3, d4⟩ := test_comp (G := G) hψt hψc hψtc hψcc
  have key := hv _ _ _ t _ ht hc d1 d2 d3 d4 (isMinOn_comp hxI hmin)
  simp only [hD.normType_normInv hxI, ext01_eq G.B (Ico_subset_Icc_self hc),
    G.singularH_normalized hx] at key
  exact key (mul_pos hp hpos)

/-- **The solution of the continuous theory, in the normalized type, is the solution of the
normalized game.** -/
theorem IsMetricSolution.normalized {φ : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : G.IsMetricSolution φ b β) :
    G.generalDamping.game.IsMetricSolution (normMetric G.B φ) (b ∘ normInv G.B)
      (fun t x ↦ β t (normInv G.B x)) := by
  have hD := G.generalDamping
  refine ⟨fun x _ ↦ hβ.1 _ (hD.normInv_mem x), fun T hT ↦ ?_⟩
  obtain ⟨hc, htop, hmem, hsub, hsup⟩ := hβ.2 T hT
  refine ⟨?_, fun t ht ↦ ?_, fun t ht x _ ↦ ?_, isMetricSub_normalized hsub,
    isMetricSuper_normalized hsup⟩
  · exact hc.comp (continuousOn_fst.prodMk (hD.normInv_continuousOn.comp continuousOn_snd
      fun (q : ℝ × ℝ) (hq : q ∈ parabolicBox T) ↦ hq.2))
      fun (q : ℝ × ℝ) (hq : q ∈ parabolicBox T) ↦ ⟨hq.1, hD.normInv_mem _⟩
  · simp only [hD.normInv_one, hD.game_μ_one]
    exact htop t ht
  · rw [hD.game_μ_one, GeneralDamping.game_μ]
    exact hmem t ht _ (hD.normInv_mem x)

/-- **Consistency of solutions**: for a game satisfying Assumption 1, the solution of `(GF_φ)`
is a solution for general damping. -/
theorem generalDamping_isSolution {φ : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : G.IsMetricSolution φ b β) : G.generalDamping.IsSolution φ b β :=
  ⟨_, hβ.normalized, fun _ _ c hc ↦ by rw [G.generalDamping.normInv_normType hc]⟩

/-- **Consistency of solutions**: for a game satisfying Assumption 1, every solution for general
damping is the solution of `(GF_φ)`. -/
theorem generalDamping_solution_eq {φ : ℝ → ℝ → ℝ} {φmin φmax L : ℝ}
    (hφ : SeparableMetric G.μ φ φmin φmax L) {b : ℝ → ℝ} {β γ : ℝ → ℝ → ℝ}
    (hβ : G.IsMetricSolution φ b β) (hγ : G.generalDamping.IsSolution φ b γ) :
    ∀ t ≥ (0 : ℝ), ∀ c ∈ Icc (0 : ℝ) 1, γ t c = β t c :=
  hγ.unique hφ (G.generalDamping_isSolution hβ)

/-- **Consistency of rest points**: for a game satisfying Assumption 1, the rest point for
general damping is the rest point. -/
theorem generalDamping_rest_eq : EqOn G.generalDamping.rest G.rest (Icc 0 1) := by
  intro c hc
  have hN := G.normalizationData
  have he := hN.rest_eq (s := G.rest) (s' := fun c ↦ G.B c / G.A c * (G.rest c - G.μ c))
    G.rest_continuous.continuousOn (fun c hc ↦ G.rest_hasDerivAt (Ioo_subset_Ico_self hc))
    (fun c hc ↦ G.rest_identity hc) G.rest_one (G.generalDamping.normType_mem hc)
  rw [Function.comp_apply, G.generalDamping.normInv_normType hc] at he
  exact he

end PricingGame

/-! ### First-price auctions with a discontinuous density -/

end MobiusPricingGames
