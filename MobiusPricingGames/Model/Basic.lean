/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import OptimizationDynamics.Game.MobiusPricing.Basic
import MobiusPricingGames.Foundations.Mobius.AllIncreasing

/-!
# Pricing games and the coefficient assumptions

Paper: Assumption 1.

This file fixes the objects of Section 2 of the paper *Last-Iterate Convergence in Möbius
Pricing Games*, and the regular pairs and floor solutions used in the existence proof.

* `PricingGame` — coefficients `(A, B, μ)` satisfying Assumption 1: continuity on `[0,1]`,
  `A > 0` and `B > 0` below the top type, and a nondecreasing anchor `μ`.  The direct effect
  of the top type is not restricted: `(GF)` is not imposed at `c = 1`, where the top price is
  held at the cap; `A 1 ≥ 0` follows from continuity (`PricingGame.A_one_nonneg`).
* `lossCoord B` — the loss coordinate `X(c) = ∫₀ᶜ B`.
* `RegularPair B A' ν ℓ` — an `ℓ`-regular pair: `A' ≥ 0`, `A' 1 = 0`, `ν` nondecreasing and
  `ν + ℓ A' − ℓ X` nondecreasing.
* `IsFloorSolution A' B ν X r β` — an `r`-floor solution for the pair `(A', ν)`.
* `IsFloorSolution.coeff_le` — the comparison of floor solutions of two different regular pairs
  : `β₁ ≤ β₂ + δ + κ t` when the anchors and initial values differ by at most `δ`
  and the direct effects by at most `κ`.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology MeasureTheory

/-! ### The shared pricing model and normalized type interval -/

/-- The bundled pricing coefficients and Assumption 1. -/
abbrev PricingGame := OptimizationDynamics.Game.MobiusPricing.PricingGame

export OptimizationDynamics.Game.MobiusPricing
  (clamp01 clamp01_mem clamp01_eq continuous_clamp01 ext01 ext01_eq ext01_continuous
   lossCoord lossCoord_hasDerivAt lossCoord_continuous lossCoord_monotoneOn)

namespace PricingGame

noncomputable abbrev X (G : PricingGame) := OptimizationDynamics.Game.MobiusPricing.PricingGame.X G
abbrev w (G : PricingGame) := OptimizationDynamics.Game.MobiusPricing.PricingGame.w G
abbrev R (G : PricingGame) := OptimizationDynamics.Game.MobiusPricing.PricingGame.R G
abbrev Feasible (G : PricingGame) := OptimizationDynamics.Game.MobiusPricing.PricingGame.Feasible G

theorem w_nonneg (G : PricingGame) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : 0 ≤ G.w c :=
  OptimizationDynamics.Game.MobiusPricing.PricingGame.w_nonneg G hc

theorem w_le_R (G : PricingGame) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : G.w c ≤ G.R :=
  OptimizationDynamics.Game.MobiusPricing.PricingGame.w_le_R G hc

theorem R_nonneg (G : PricingGame) : 0 ≤ G.R :=
  OptimizationDynamics.Game.MobiusPricing.PricingGame.R_nonneg G

theorem A_one_nonneg (G : PricingGame) : 0 ≤ G.A 1 :=
  OptimizationDynamics.Game.MobiusPricing.PricingGame.A_one_nonneg G

theorem Feasible.top (G : PricingGame) {b : ℝ → ℝ} (hb : G.Feasible b) : b 1 = G.μ 1 :=
  OptimizationDynamics.Game.MobiusPricing.PricingGame.Feasible.top G hb

end PricingGame

/-! ### Regular pairs and floor solutions -/

/-- An `ℓ`-regular pair `(A', ν)` for the damping coefficient `B`. -/
structure RegularPair (B A' ν : ℝ → ℝ) (ℓ : ℝ) : Prop where
  hℓ : 0 < ℓ
  hAc : ContinuousOn A' (Icc 0 1)
  hA0 : ∀ c ∈ Ico (0 : ℝ) 1, 0 ≤ A' c
  hA1 : A' 1 = 0
  hνc : ContinuousOn ν (Icc 0 1)
  hν : MonotoneOn ν (Icc 0 1)
  hsort : MonotoneOn (fun c ↦ ν c + ℓ * A' c - ℓ * lossCoord B c) (Icc 0 1)

/-- An `r`-floor solution for the pair `(A', ν)`: on every horizon it is
continuous, a viscosity solution of `β_t + H^ν_r = 0`, pinned at the top, above the anchor,
and has `X`-chords at least `r`. -/
def IsFloorSolution (A' B ν X : ℝ → ℝ) (r : ℝ) (β : ℝ → ℝ → ℝ) : Prop :=
  ∀ T : ℝ, 0 ≤ T →
    ContinuousOn (fun q : ℝ × ℝ ↦ β q.1 q.2) (parabolicBox T) ∧
    IsViscositySolution (floorHamiltonian r A' B ν) T β ∧
    (∀ t ∈ Icc (0 : ℝ) T, β t 1 = ν 1) ∧
    (∀ t ∈ Icc (0 : ℝ) T, ∀ c ∈ Icc (0 : ℝ) 1, ν c ≤ β t c) ∧
    ∀ t ∈ Icc (0 : ℝ) T, XChordBound X r (β t)

/-! ### Congruence of viscosity notions -/

theorem isViscositySubsolution_congr {H H' : ℝ → ℝ → ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hH : ∀ c ∈ Ico (0 : ℝ) 1, ∀ z p : ℝ, H c z p = H' c z p)
    (hu : IsViscositySubsolution H T u) : IsViscositySubsolution H' T u := by
  intro φ φt φc t c ht hc hφt hφc hφtc hφcc hmax
  rw [← hH c hc]
  exact hu φ φt φc t c ht hc hφt hφc hφtc hφcc hmax

theorem isViscositySupersolution_congr {H H' : ℝ → ℝ → ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hH : ∀ c ∈ Ico (0 : ℝ) 1, ∀ z p : ℝ, H c z p = H' c z p)
    (hu : IsViscositySupersolution H T u) : IsViscositySupersolution H' T u := by
  intro φ φt φc t c ht hc hφt hφc hφtc hφcc hmin
  rw [← hH c hc]
  exact hu φ φt φc t c ht hc hφt hφc hφtc hφcc hmin

theorem isViscositySolution_congr {H H' : ℝ → ℝ → ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hH : ∀ c ∈ Ico (0 : ℝ) 1, ∀ z p : ℝ, H c z p = H' c z p)
    (hu : IsViscositySolution H T u) : IsViscositySolution H' T u :=
  ⟨isViscositySubsolution_congr hH hu.1, isViscositySupersolution_congr hH hu.2⟩

theorem floorHamiltonian_ext01 (r : ℝ) (A B ν : ℝ → ℝ) {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1)
    (z p : ℝ) :
    floorHamiltonian r A (ext01 B) (ext01 ν) c z p = floorHamiltonian r A B ν c z p := by
  simp [floorHamiltonian, ext01_eq _ (Ico_subset_Icc_self hc)]

/-! ### The cone of a regular pair -/

namespace RegularPair

variable {B A' ν : ℝ → ℝ} {ℓ : ℝ}

/-- The `MobiusConeData` of a regular pair (coefficients extended constantly outside `[0,1]`). -/
noncomputable def cone (hP : RegularPair B A' ν ℓ) (hBc : ContinuousOn B (Icc 0 1))
    (hBpos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < B c) : MobiusConeData where
  A := A'
  B := ext01 B
  μ := ext01 ν
  X := lossCoord B
  ℓ := ℓ
  hAc := hP.hAc
  hBc := ext01_continuous hBc
  hμc := ext01_continuous hP.hνc
  hX := lossCoord_hasDerivAt hBc
  hB := fun c hc ↦ by rw [ext01_eq B (Ico_subset_Icc_self hc)]; exact hBpos c hc
  hℓ := hP.hℓ
  hA := hP.hA0
  hA1 := hP.hA1
  hcompat := by
    intro c' c hc' hcc hc1
    have h := hP.hsort ⟨hc', hcc.trans hc1⟩ ⟨hc'.trans hcc, hc1⟩ hcc
    simp only at h
    rw [ext01_eq ν ⟨hc'.trans hcc, hc1⟩, ext01_eq ν ⟨hc', hcc.trans hc1⟩]
    linarith

variable (hP : RegularPair B A' ν ℓ) (hBc : ContinuousOn B (Icc 0 1))
  (hBpos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < B c)

theorem cone_μ_monotone : MonotoneOn (hP.cone hBc hBpos).μ (Icc 0 1) := by
  intro a ha b hb hab
  simp only [cone, ext01_eq ν ha, ext01_eq ν hb]
  exact hP.hν ha hb hab

/-- A slope flow of the cone (with any floor) is a floor solution of the pair. -/
theorem isFloorSolution_of_slopeFlow {r : ℝ} {β : ℝ → ℝ → ℝ}
    (hβ : (hP.cone hBc hBpos).SlopeFlow r β) : IsFloorSolution A' B ν (lossCoord B) r β := by
  intro T hT
  obtain ⟨hc, hsol, htop, hanc, hch⟩ := hβ.2 T hT
  refine ⟨hc, ?_, ?_, ?_, hch⟩
  · exact isViscositySolution_congr (fun c hc z p ↦ floorHamiltonian_ext01 r A' B ν hc z p) hsol
  · intro t ht
    rw [htop t ht]
    exact ext01_eq ν ⟨zero_le_one, le_rfl⟩
  · intro t ht c hc
    have h := hanc t ht c hc
    rwa [show (hP.cone hBc hBpos).μ c = ν c from ext01_eq ν hc] at h

/-- A floor solution of the pair is a slope flow of its cone. -/
theorem slopeFlow_of_isFloorSolution {r : ℝ} (hr : 0 < r) {β : ℝ → ℝ → ℝ}
    (hβ : IsFloorSolution A' B ν (lossCoord B) r β) : (hP.cone hBc hBpos).SlopeFlow r β := by
  refine ⟨hr, fun T hT ↦ ?_⟩
  obtain ⟨hc, hsol, htop, hanc, hch⟩ := hβ T hT
  refine ⟨hc, ?_, ?_, ?_, hch⟩
  · exact isViscositySolution_congr
      (fun c hc z p ↦ (floorHamiltonian_ext01 r A' B ν hc z p).symm) hsol
  · intro t ht
    rw [htop t ht]
    exact (ext01_eq ν ⟨zero_le_one, le_rfl⟩).symm
  · intro t ht c hc
    show ext01 ν c ≤ β t c
    rw [ext01_eq ν hc]
    exact hanc t ht c hc

end RegularPair

/-! ### Comparison of floor solutions of different pairs -/

/-- Shifting a supersolution by `δ + κ t` absorbs a decrease of the anchor by `δ` and an
increase of the direct effect by `κ`. -/
theorem floor_supersolution_shift_coeff {A₁ A₂ B ν₁ ν₂ : ℝ → ℝ} {r T δ κ : ℝ}
    (hr : 0 < r) (hB : ∀ c ∈ Ico (0 : ℝ) 1, 0 < B c) (hκ : 0 ≤ κ)
    (hν : ∀ c ∈ Ico (0 : ℝ) 1, ν₁ c ≤ ν₂ c + δ)
    (hA : ∀ c ∈ Ico (0 : ℝ) 1, A₁ c ≤ A₂ c + κ)
    {v : ℝ → ℝ → ℝ} (hv : IsViscositySupersolution (floorHamiltonian r A₂ B ν₂) T v) :
    IsViscositySupersolution (floorHamiltonian r A₁ B ν₁) T
      (fun t c ↦ v t c + δ + κ * t) := by
  intro φ φt φc t c ht hc hφt hφc hφtc hφcc hmin
  have h := hv (fun s x ↦ φ s x - δ - κ * s) (fun s x ↦ φt s x - κ) φc t c ht hc
    (fun s x ↦ by
      have h1 : HasDerivAt (fun σ : ℝ ↦ κ * σ) κ s := by
        simpa using (hasDerivAt_id' s).const_mul κ
      exact ((hφt s x).sub_const δ).sub h1)
    (fun s x ↦ (hφc s x).sub_const δ |>.sub_const (κ * s))
    (hφtc.sub continuous_const) hφcc
    (fun q hq ↦ by
      have h := hmin hq
      dsimp at h ⊢
      linarith)
  have hden : 0 < max (φc t c) (r * B c) :=
    (mul_pos hr (hB c hc)).trans_le (le_max_right _ _)
  have hκt : 0 ≤ κ * t := mul_nonneg hκ ht.1.le
  have hH : floorHamiltonian r A₂ B ν₂ c (v t c) (φc t c) - κ ≤
      floorHamiltonian r A₁ B ν₁ c (v t c + δ + κ * t) (φc t c) := by
    unfold floorHamiltonian
    have hnum : B c * (v t c - ν₂ c) ≤ B c * (v t c + δ + κ * t - ν₁ c) :=
      mul_le_mul_of_nonneg_left (by linarith [hν c hc]) (hB c hc).le
    have hdiv := div_le_div_of_nonneg_right hnum hden.le
    linarith [hA c hc]
  have h' : 0 ≤ φt t c - κ + floorHamiltonian r A₂ B ν₂ c (v t c) (φc t c) := h
  show 0 ≤ φt t c + floorHamiltonian r A₁ B ν₁ c (v t c + δ + κ * t) (φc t c)
  linarith

/-- **Comparison of floor solutions of different pairs.** -/
theorem IsFloorSolution.coeff_le {A₁ A₂ B ν₁ ν₂ X : ℝ → ℝ} {r₁ r₂ δ κ : ℝ}
    {β₁ β₂ : ℝ → ℝ → ℝ}
    (hA₁c : ContinuousOn A₁ (Icc 0 1)) (hBc : ContinuousOn B (Icc 0 1))
    (hν₁c : ContinuousOn ν₁ (Icc 0 1))
    (hB : ∀ c ∈ Ico (0 : ℝ) 1, 0 < B c) (hX : ∀ c ∈ Ico (0 : ℝ) 1, HasDerivAt X (B c) c)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hκ : 0 ≤ κ)
    (h₁ : IsFloorSolution A₁ B ν₁ X r₁ β₁) (h₂ : IsFloorSolution A₂ B ν₂ X r₂ β₂)
    (hν : ∀ c ∈ Icc (0 : ℝ) 1, ν₁ c ≤ ν₂ c + δ)
    (hA : ∀ c ∈ Icc (0 : ℝ) 1, A₁ c ≤ A₂ c + κ)
    (h0 : ∀ c ∈ Icc (0 : ℝ) 1, β₁ 0 c ≤ β₂ 0 c + δ) :
    ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Icc (0 : ℝ) 1, β₁ t c ≤ β₂ t c + δ + κ * t := by
  intro t ht c hc
  set r := min r₁ r₂ with hrdef
  have hr : 0 < r := lt_min hr₁ hr₂
  obtain ⟨hc₁, hs₁, ht₁, ha₁, hch₁⟩ := h₁ t ht
  obtain ⟨hc₂, hs₂, ht₂, ha₂, hch₂⟩ := h₂ t ht
  have hs₁' : IsViscositySolution (floorHamiltonian r A₁ B ν₁) t β₁ :=
    isViscositySolution_floor_mono hX hB hr (min_le_left _ _) hs₁ hch₁
      (fun s hs ↦ ha₁ s ⟨hs.1.le, hs.2⟩ 0 ⟨le_rfl, zero_le_one⟩)
  have hs₂' : IsViscositySolution (floorHamiltonian r A₂ B ν₂) t β₂ :=
    isViscositySolution_floor_mono hX hB hr (min_le_right _ _) hs₂ hch₂
      (fun s hs ↦ ha₂ s ⟨hs.1.le, hs.2⟩ 0 ⟨le_rfl, zero_le_one⟩)
  have hsup := floor_supersolution_shift_coeff (δ := δ) hr hB hκ
    (fun c hc ↦ hν c (Ico_subset_Icc_self hc)) (fun c hc ↦ hA c (Ico_subset_Icc_self hc))
    hs₂'.2
  have hvc : ContinuousOn (fun q : ℝ × ℝ ↦ β₂ q.1 q.2 + δ + κ * q.1) (parabolicBox t) :=
    (hc₂.add continuousOn_const).add (continuousOn_const.mul continuousOn_fst)
  have := floor_comparison hA₁c hBc hν₁c hB hr hc₁ hvc hs₁'.1 hsup
    (fun x hx ↦ by
      simp only [mul_zero, add_zero]
      linarith [h0 x hx])
    (fun s hs ↦ by
      rw [ht₁ s hs, ht₂ s hs]
      have := hν 1 ⟨zero_le_one, le_rfl⟩
      nlinarith [mul_nonneg hκ hs.1])
    t ⟨ht, le_rfl⟩ c hc
  simpa using this

end MobiusPricingGames
