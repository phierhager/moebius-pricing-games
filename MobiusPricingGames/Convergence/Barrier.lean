/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Convergence.Existence
import MobiusPricingGames.Foundations.Floor.DecayRates

/-!
# Lower barriers

A classical lower barrier `W` (continuous, differentiable below the top, above the anchor,
with `W_c ≥ ρ B` and `W_t ≤ A − B (W − μ)/W_c`) that lies below the initial strategy and the
cap stays below the solution.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology MeasureTheory

/-- Lowering a subsolution by `δ` absorbs an increase of the direct effect and a decrease of the
anchor by at most `δ`. -/
theorem floor_subsolution_shift_coeff {A₁ A₂ B μ ν : ℝ → ℝ} {r T δ : ℝ}
    (hr : 0 < r) (hB : ∀ c ∈ Ico (0 : ℝ) 1, 0 < B c)
    (hν : ∀ c ∈ Ico (0 : ℝ) 1, μ c ≤ ν c + δ) (hA : ∀ c ∈ Ico (0 : ℝ) 1, A₁ c ≤ A₂ c)
    {u : ℝ → ℝ → ℝ} (hu : IsViscositySubsolution (floorHamiltonian r A₁ B μ) T u) :
    IsViscositySubsolution (floorHamiltonian r A₂ B ν) T (fun t c ↦ u t c - δ) := by
  intro φ φt φc t c ht hc hφt hφc hφtc hφcc hmax
  have h := hu (fun s x ↦ φ s x + δ) φt φc t c ht hc
    (fun s x ↦ (hφt s x).add_const δ) (fun s x ↦ (hφc s x).add_const δ) hφtc hφcc
    (fun q hq ↦ by
      have h := hmax hq
      dsimp at h ⊢
      linarith)
  have hden : 0 < max (φc t c) (r * B c) :=
    (mul_pos hr (hB c hc)).trans_le (le_max_right _ _)
  have hH : floorHamiltonian r A₂ B ν c (u t c - δ) (φc t c) ≤
      floorHamiltonian r A₁ B μ c (u t c) (φc t c) := by
    unfold floorHamiltonian
    have hnum : B c * (u t c - δ - ν c) ≤ B c * (u t c - μ c) :=
      mul_le_mul_of_nonneg_left (by linarith [hν c hc]) (hB c hc).le
    have hdiv := div_le_div_of_nonneg_right hnum hden.le
    linarith [hA c hc]
  show φt t c + floorHamiltonian r A₂ B ν c (u t c - δ) (φc t c) ≤ 0
  linarith

namespace PricingGame

variable {G : PricingGame}

/-- **Lemma B.7, viscosity form.**  A continuous `W` that is a viscosity subsolution for
every floor `r' ≤ ρ`, below the initial strategy and the cap, stays below the solution. -/
theorem IsSolution.lower_barrier_visc (hreg : ∃ Ak, RegularizesFromAbove G.A Ak) {b : ℝ → ℝ}
    (hb : G.Feasible b) {β : ℝ → ℝ → ℝ} (hβ : G.IsSolution b β)
    {W : ℝ → ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hWcont : ∀ T : ℝ, 0 ≤ T → ContinuousOn (fun q : ℝ × ℝ ↦ W q.1 q.2) (parabolicBox T))
    (hWsub : ∀ T : ℝ, 0 ≤ T → ∀ r' : ℝ, 0 < r' → r' ≤ ρ →
      IsViscositySubsolution (floorHamiltonian r' G.A G.B G.μ) T W)
    (hW0 : ∀ c ∈ Icc (0 : ℝ) 1, W 0 c ≤ b c) (hW1 : ∀ t : ℝ, 0 ≤ t → W t 1 ≤ G.μ 1) :
    ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Icc (0 : ℝ) 1, W t c ≤ β t c := by
  obtain ⟨β', Ak, νk, ℓ, r, βk, hS⟩ := G.exists_special hreg hb
  intro t ht c hc
  rw [hβ.eq hS.isSolution ht hc]
  apply le_of_forall_pos_le_add
  intro ε hε
  have e1 := Metric.tendstoUniformlyOn_iff.mp hS.ν_lim (ε / 2) (half_pos hε)
  have e2 := Metric.tendstoUniformlyOn_iff.mp (hS.β_lim t ht) (ε / 2) (half_pos hε)
  obtain ⟨k, hk1, hk2⟩ := (e1.and e2).exists
  set rr := min (r k) ρ with hrr
  have hrr0 : 0 < rr := lt_min (hS.rpos k) hρ
  obtain ⟨hcont, hsol, htop, hanc, hch⟩ := hS.floor k t ht
  have hsol' := isViscositySolution_floor_mono (fun c hc ↦ G.X_hasDerivAt' hc) G.hBpos hrr0
    (min_le_left _ _) hsol hch (fun s hs ↦ hanc s ⟨hs.1.le, hs.2⟩ 0 ⟨le_rfl, zero_le_one⟩)
  have hsub' := floor_subsolution_shift_coeff (δ := ε / 2) (A₂ := Ak k) (ν := νk k) hrr0
    G.hBpos
    (fun x hx ↦ by
      have a := hk1 x (Ico_subset_Icc_self hx)
      rw [Real.dist_eq] at a
      linarith [(abs_lt.mp a).2])
    (fun x hx ↦ hS.A_le k x (Ico_subset_Icc_self hx))
    (hWsub t ht rr hrr0 (min_le_right _ _))
  have hcmp := floor_comparison (hS.pair k).hAc G.hBc (hS.pair k).hνc G.hBpos hrr0
    ((hWcont t ht).sub continuousOn_const) hcont hsub' hsol'.2
    (fun x hx ↦ by
      have a := hk2 _ (show ((0 : ℝ), x) ∈ parabolicBox t from ⟨⟨le_rfl, ht⟩, hx⟩)
      simp only [Real.dist_eq] at a
      have e := hS.init x hx
      linarith [(abs_lt.mp a).1, (abs_lt.mp a).2, hW0 x hx])
    (fun s hs ↦ by
      rw [htop s hs, hS.ν_top k]
      linarith [hW1 s hs.1])
    t ⟨ht, le_rfl⟩ c hc
  have a := hk2 _ (show ((t, c) : ℝ × ℝ) ∈ parabolicBox t from ⟨⟨ht, le_rfl⟩, hc⟩)
  simp only [Real.dist_eq] at a
  linarith [(abs_lt.mp a).1, (abs_lt.mp a).2]

/-- **Lemma B.7 (lower barriers).** -/
theorem IsSolution.lower_barrier (hreg : ∃ Ak, RegularizesFromAbove G.A Ak) {b : ℝ → ℝ}
    (hb : G.Feasible b) {β : ℝ → ℝ → ℝ} (hβ : G.IsSolution b β)
    {W Wt Wc : ℝ → ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hWcont : ∀ T : ℝ, 0 ≤ T → ContinuousOn (fun q : ℝ × ℝ ↦ W q.1 q.2) (parabolicBox T))
    (hWt : ∀ t : ℝ, 0 < t → ∀ c ∈ Ico (0 : ℝ) 1, HasDerivAt (fun s ↦ W s c) (Wt t c) t)
    (hWc : ∀ t : ℝ, 0 < t → ∀ c ∈ Ico (0 : ℝ) 1, HasDerivAt (fun y ↦ W t y) (Wc t c) c)
    (hWμ : ∀ t : ℝ, 0 < t → ∀ c ∈ Ico (0 : ℝ) 1, G.μ c ≤ W t c)
    (hslope : ∀ t : ℝ, 0 < t → ∀ c ∈ Ico (0 : ℝ) 1, ρ * G.B c ≤ Wc t c)
    (hsub : ∀ t : ℝ, 0 < t → ∀ c ∈ Ico (0 : ℝ) 1,
      Wt t c ≤ G.A c - G.B c * (W t c - G.μ c) / Wc t c)
    (hW0 : ∀ c ∈ Icc (0 : ℝ) 1, W 0 c ≤ b c) (hW1 : ∀ t : ℝ, 0 ≤ t → W t 1 ≤ G.μ 1) :
    ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Icc (0 : ℝ) 1, W t c ≤ β t c := by
  obtain ⟨β', Ak, νk, ℓ, r, βk, hS⟩ := G.exists_special hreg hb
  intro t ht c hc
  rw [hβ.eq hS.isSolution ht hc]
  -- W is a viscosity subsolution for every floor `r' ≤ ρ`
  have hWsub : ∀ r' : ℝ, 0 < r' → r' ≤ ρ →
      IsViscositySubsolution (floorHamiltonian r' G.A G.B G.μ) t W := by
    intro r' hr' hr'ρ
    apply isViscositySubsolution_floor_of_classical hr' G.hBpos
      (fun s hs c hc ↦ hWt s hs.1 c hc) (fun s hs c hc ↦ hWc s hs.1 c hc)
      (fun s hs c hc ↦ hWμ s hs.1 c hc)
    intro s hs x hx
    have hfl : r' * G.B x ≤ Wc s x :=
      (mul_le_mul_of_nonneg_right hr'ρ (G.hBpos x hx).le).trans (hslope s hs.1 x hx)
    have hmax : max (Wc s x) (r' * G.B x) = Wc s x := max_eq_left hfl
    unfold floorHamiltonian
    rw [hmax]
    linarith [hsub s hs.1 x hx]
  apply le_of_forall_pos_le_add
  intro ε hε
  have e1 := Metric.tendstoUniformlyOn_iff.mp hS.ν_lim (ε / 2) (half_pos hε)
  have e2 := Metric.tendstoUniformlyOn_iff.mp (hS.β_lim t ht) (ε / 2) (half_pos hε)
  obtain ⟨k, hk1, hk2⟩ := (e1.and e2).exists
  set rr := min (r k) ρ with hrr
  have hrr0 : 0 < rr := lt_min (hS.rpos k) hρ
  obtain ⟨hcont, hsol, htop, hanc, hch⟩ := hS.floor k t ht
  have hsol' := isViscositySolution_floor_mono (fun c hc ↦ G.X_hasDerivAt' hc) G.hBpos hrr0
    (min_le_left _ _) hsol hch (fun s hs ↦ hanc s ⟨hs.1.le, hs.2⟩ 0 ⟨le_rfl, zero_le_one⟩)
  have hsub' := floor_subsolution_shift_coeff (δ := ε / 2) (A₂ := Ak k) (ν := νk k) hrr0 G.hBpos
    (fun x hx ↦ by
      have a := hk1 x (Ico_subset_Icc_self hx)
      rw [Real.dist_eq] at a
      linarith [(abs_lt.mp a).2])
    (fun x hx ↦ hS.A_le k x (Ico_subset_Icc_self hx))
    (hWsub rr hrr0 (min_le_right _ _))
  have hcmp := floor_comparison (hS.pair k).hAc G.hBc (hS.pair k).hνc G.hBpos hrr0
    ((hWcont t ht).sub continuousOn_const) hcont hsub' hsol'.2
    (fun x hx ↦ by
      have a := hk2 _ (show ((0 : ℝ), x) ∈ parabolicBox t from ⟨⟨le_rfl, ht⟩, hx⟩)
      simp only [Real.dist_eq] at a
      have e := hS.init x hx
      linarith [(abs_lt.mp a).1, (abs_lt.mp a).2, hW0 x hx])
    (fun s hs ↦ by
      rw [htop s hs, hS.ν_top k]
      linarith [hW1 s hs.1])
    t ⟨ht, le_rfl⟩ c hc
  have a := hk2 _ (show ((t, c) : ℝ × ℝ) ∈ parabolicBox t from ⟨⟨ht, le_rfl⟩, hc⟩)
  simp only [Real.dist_eq] at a
  linarith [(abs_lt.mp a).1, (abs_lt.mp a).2]

end PricingGame

end MobiusPricingGames
