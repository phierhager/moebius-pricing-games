/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Model.Basic

/-!
# Solutions: uniqueness and existence

A *solution* from a feasible strategy `b` is a function `β` with `β(0,·) = b` that is the
uniform limit, on every box `[0,T] × [0,1]`, of `r_k`-floor solutions for `ℓ_k`-regular pairs
`(A_k, ν_k)` with `A_k → A` and `ν_k → μ` uniformly on `[0,1]`.

* `PricingGame.IsSolution` — the definition.
* `PricingGame.IsSolution.eq` — uniqueness (any two solutions from the same strategy agree).
* `PricingGame.IsSolution.top`, `.anchor_le`, `.le_cap`, `.monotoneOn`, `.continuousOn` —
  the qualitative properties of Theorem 1(i).
* `PricingGame.IsSolution.A_one` — this limit notion needs `A 1 = 0`: the direct effects of
  regular pairs vanish at the top and converge uniformly to `A`.  (The metric solutions of
  `MetricDefs` need no such condition.)
* `PricingGame.exists_special` — existence of a solution together with an approximating
  sequence with `A ≤ A_k`, `ν_k ≤ μ`, `ν_k(1) = μ(1)` (the construction by floor solutions).
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology MeasureTheory

namespace PricingGame

variable (G : PricingGame)

theorem X_def : G.X = lossCoord G.B := rfl

theorem X_hasDerivAt' {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) : HasDerivAt G.X (G.B c) c := by
  have h := lossCoord_hasDerivAt G.hBc c
  rwa [ext01_eq G.B (Ico_subset_Icc_self hc)] at h

theorem X_monotoneOn : MonotoneOn G.X (Icc 0 1) := lossCoord_monotoneOn G.hBc G.hBpos

theorem X_continuous : Continuous G.X := lossCoord_continuous G.hBc

/-- **Definition 3.1 (solution).** -/
def IsSolution (b : ℝ → ℝ) (β : ℝ → ℝ → ℝ) : Prop :=
  (∀ c ∈ Icc (0 : ℝ) 1, β 0 c = b c) ∧
  ∃ (Ak νk : ℕ → ℝ → ℝ) (ℓ r : ℕ → ℝ) (βk : ℕ → ℝ → ℝ → ℝ),
    (∀ k, RegularPair G.B (Ak k) (νk k) (ℓ k)) ∧ (∀ k, 0 < r k) ∧
    (∀ k, IsFloorSolution (Ak k) G.B (νk k) G.X (r k) (βk k)) ∧
    TendstoUniformlyOn Ak G.A atTop (Icc 0 1) ∧
    TendstoUniformlyOn νk G.μ atTop (Icc 0 1) ∧
    ∀ T : ℝ, 0 ≤ T → TendstoUniformlyOn (fun k (q : ℝ × ℝ) ↦ βk k q.1 q.2)
      (fun q ↦ β q.1 q.2) atTop (parabolicBox T)

/-! ### Elementary limit facts -/

theorem mem_box {T t c : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hc : c ∈ Icc (0 : ℝ) 1) :
    ((t, c) : ℝ × ℝ) ∈ parabolicBox T := ⟨ht, hc⟩

theorem tendsto_at_box {F : ℕ → ℝ → ℝ → ℝ} {β : ℝ → ℝ → ℝ} {T : ℝ}
    (hU : TendstoUniformlyOn (fun k (q : ℝ × ℝ) ↦ F k q.1 q.2) (fun q ↦ β q.1 q.2) atTop
      (parabolicBox T)) {t c : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hc : c ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun k ↦ F k t c) atTop (𝓝 (β t c)) :=
  hU.tendsto_at (x := (t, c)) ⟨ht, hc⟩

/-! ### Qualitative properties of every solution (Theorem 1(i)) -/

variable {G}

theorem IsSolution.continuousOn {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ} (hβ : G.IsSolution b β)
    {T : ℝ} (hT : 0 ≤ T) : ContinuousOn (fun q : ℝ × ℝ ↦ β q.1 q.2) (parabolicBox T) := by
  obtain ⟨_, Ak, νk, ℓ, r, βk, hP, hr, hF, hA, hν, hU⟩ := hβ
  exact (hU T hT).continuousOn (Eventually.of_forall fun k ↦ (hF k T hT).1).frequently

theorem IsSolution.top {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ} (hβ : G.IsSolution b β)
    {t : ℝ} (ht : 0 ≤ t) : β t 1 = G.μ 1 := by
  obtain ⟨_, Ak, νk, ℓ, r, βk, hP, hr, hF, hA, hν, hU⟩ := hβ
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hlim := tendsto_at_box (hU t ht) ⟨ht, le_rfl⟩ h1
  have hlim' : Tendsto (fun k ↦ βk k t 1) atTop (𝓝 (G.μ 1)) := by
    have := hν.tendsto_at h1
    refine this.congr (fun k ↦ ?_)
    exact ((hF k t ht).2.2.1 t ⟨ht, le_rfl⟩).symm
  exact tendsto_nhds_unique hlim hlim'

theorem IsSolution.anchor_le {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ} (hβ : G.IsSolution b β)
    {t : ℝ} (ht : 0 ≤ t) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : G.μ c ≤ β t c := by
  obtain ⟨_, Ak, νk, ℓ, r, βk, hP, hr, hF, hA, hν, hU⟩ := hβ
  exact le_of_tendsto_of_tendsto (hν.tendsto_at hc) (tendsto_at_box (hU t ht) ⟨ht, le_rfl⟩ hc)
    (Eventually.of_forall fun k ↦ (hF k t ht).2.2.2.1 t ⟨ht, le_rfl⟩ c hc)

theorem IsSolution.chord {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ} (hβ : G.IsSolution b β)
    {t : ℝ} (ht : 0 ≤ t) {c' c : ℝ} (hc' : 0 ≤ c') (hcc : c' ≤ c) (hc1 : c ≤ 1) :
    β t c' ≤ β t c := by
  obtain ⟨_, Ak, νk, ℓ, r, βk, hP, hr, hF, hA, hν, hU⟩ := hβ
  refine le_of_tendsto_of_tendsto (tendsto_at_box (hU t ht) ⟨ht, le_rfl⟩ ⟨hc', hcc.trans hc1⟩)
    (tendsto_at_box (hU t ht) ⟨ht, le_rfl⟩ ⟨hc'.trans hcc, hc1⟩)
    (Eventually.of_forall fun k ↦ ?_)
  have hch := (hF k t ht).2.2.2.2 t ⟨ht, le_rfl⟩ c' c hc' hcc hc1
  have hX := G.X_monotoneOn ⟨hc', hcc.trans hc1⟩ ⟨hc'.trans hcc, hc1⟩ hcc
  nlinarith [(hr k).le]

theorem IsSolution.le_cap {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ} (hβ : G.IsSolution b β)
    {t : ℝ} (ht : 0 ≤ t) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : β t c ≤ G.μ 1 := by
  rw [← hβ.top ht]
  exact hβ.chord ht hc.1 hc.2 le_rfl

/-- A game that has a solution in the sense of this file has `A 1 = 0`: the approximating
regular pairs vanish at the top type and converge uniformly to `A`. -/
theorem IsSolution.A_one {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ} (hβ : G.IsSolution b β) : G.A 1 = 0 := by
  obtain ⟨_, Ak, νk, ℓ, r, βk, hP, hr, hF, hA, hν, hU⟩ := hβ
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hlim : Tendsto (fun k ↦ Ak k 1) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun k ↦ ((hP k).hA1).symm
  exact tendsto_nhds_unique (hA.tendsto_at h1) hlim

/-! ### Uniqueness -/

theorem IsSolution.le {b : ℝ → ℝ} {β γ : ℝ → ℝ → ℝ} (hβ : G.IsSolution b β)
    (hγ : G.IsSolution b γ) {t : ℝ} (ht : 0 ≤ t) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    β t c ≤ γ t c := by
  obtain ⟨hβ0, Ak, νk, ℓ, r, βk, hP, hr, hF, hA, hν, hU⟩ := hβ
  obtain ⟨hγ0, Ak', νk', ℓ', r', γk, hP', hr', hF', hA', hν', hU'⟩ := hγ
  apply le_of_forall_pos_le_add
  intro η hη
  set ε := η / (4 + 2 * t) with hεdef
  have hden : 0 < 4 + 2 * t := by linarith
  have hε : 0 < ε := div_pos hη hden
  have hεη : ε * (4 + 2 * t) = η := by rw [hεdef]; field_simp
  have e1 := Metric.tendstoUniformlyOn_iff.mp hA ε hε
  have e2 := Metric.tendstoUniformlyOn_iff.mp hν ε hε
  have e3 := Metric.tendstoUniformlyOn_iff.mp (hU t ht) ε hε
  have e1' := Metric.tendstoUniformlyOn_iff.mp hA' ε hε
  have e2' := Metric.tendstoUniformlyOn_iff.mp hν' ε hε
  have e3' := Metric.tendstoUniformlyOn_iff.mp (hU' t ht) ε hε
  obtain ⟨k, hk1, hk2, hk3⟩ := (e1.and (e2.and e3)).exists
  obtain ⟨j, hj1, hj2, hj3⟩ := (e1'.and (e2'.and e3')).exists
  have hbox0 : ∀ x ∈ Icc (0 : ℝ) 1, ((0 : ℝ), x) ∈ parabolicBox t :=
    fun x hx ↦ ⟨⟨le_rfl, ht⟩, hx⟩
  have hcmp := IsFloorSolution.coeff_le (hP k).hAc G.hBc (hP k).hνc G.hBpos
    (fun c hc ↦ G.X_hasDerivAt' hc) (hr k) (hr' j) (by positivity : (0 : ℝ) ≤ 2 * ε)
    (hF k) (hF' j) (δ := 2 * ε)
    (fun x hx ↦ by
      have a := hk2 x hx
      have b := hj2 x hx
      rw [Real.dist_eq] at a b
      linarith [(abs_lt.mp a).1, (abs_lt.mp b).2])
    (fun x hx ↦ by
      have a := hk1 x hx
      have b := hj1 x hx
      rw [Real.dist_eq] at a b
      linarith [(abs_lt.mp a).1, (abs_lt.mp b).2])
    (fun x hx ↦ by
      have a := hk3 _ (hbox0 x hx)
      have b := hj3 _ (hbox0 x hx)
      simp only [Real.dist_eq] at a b
      have e := hβ0 x hx
      have e' := hγ0 x hx
      linarith [(abs_lt.mp a).1, (abs_lt.mp b).2])
    t ht c hc
  have a := hk3 _ (mem_box ⟨ht, le_rfl⟩ hc)
  have b := hj3 _ (mem_box ⟨ht, le_rfl⟩ hc)
  simp only [Real.dist_eq] at a b
  nlinarith [(abs_lt.mp a).2, (abs_lt.mp b).1]

/-- **Uniqueness of solutions.** -/
theorem IsSolution.eq {b : ℝ → ℝ} {β γ : ℝ → ℝ → ℝ} (hβ : G.IsSolution b β)
    (hγ : G.IsSolution b γ) {t : ℝ} (ht : 0 ≤ t) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    β t c = γ t c :=
  le_antisymm (hβ.le hγ ht hc) (hγ.le hβ ht hc)

/-! ### A limit lemma -/

theorem exists_limit_of_uniformCauchy {F : ℕ → ℝ → ℝ → ℝ}
    (hC : ∀ T : ℝ, 0 ≤ T →
      UniformCauchySeqOn (fun k (q : ℝ × ℝ) ↦ F k q.1 q.2) atTop (parabolicBox T)) :
    ∃ β : ℝ → ℝ → ℝ, ∀ T : ℝ, 0 ≤ T →
      TendstoUniformlyOn (fun k (q : ℝ × ℝ) ↦ F k q.1 q.2) (fun q ↦ β q.1 q.2) atTop
        (parabolicBox T) := by
  have hpoint : ∀ q : ℝ × ℝ, ∃ v : ℝ, q ∈ parabolicBox q.1 →
      Tendsto (fun k ↦ F k q.1 q.2) atTop (𝓝 v) := by
    intro q
    by_cases hq : q ∈ parabolicBox q.1
    · obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete ((hC q.1 hq.1.1).cauchySeq hq)
      exact ⟨v, fun _ ↦ hv⟩
    · exact ⟨0, fun h ↦ (hq h).elim⟩
  choose f hf using hpoint
  refine ⟨fun t c ↦ f (t, c), fun T hT ↦ (hC T hT).tendstoUniformlyOn_of_tendsto ?_⟩
  intro q hq
  exact hf q ⟨⟨hq.1.1, le_rfl⟩, hq.2⟩

end PricingGame

end MobiusPricingGames
