/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Convergence.MainTheorem
import MobiusPricingGames.Convergence.Singular.Comparison

/-!
# The intrinsic characterization of solutions

* `isSingularSolution_of_floor_limit` — **stability**: a uniform limit of `r_k`-floor solutions
  for pairs `(A_k, ν_k)` with `A_k → A`, `ν_k → μ` uniformly is a singular viscosity solution of
  `(GF)`.  No condition on `r_k` (such as `r_k → 0`) and no regularity of `A_k`, `ν_k` is needed.
* `PricingGame.IsSolution.isIntrinsicSolution` — every solution (Definition 3.1) is intrinsic.
* `PricingGame.intrinsic_unique` — intrinsic solutions from the same strategy coincide.
* `PricingGame.isSolution_iff_intrinsic` — **characterization**: for a feasible strategy, the
  solutions are exactly the intrinsic solutions.

## Stability

At a maximum point `(t₀,c₀)` of `β − φ` the maximum is made strict by adding
`(t − t₀)⁴ + (c − c₀)⁴` to `φ` (same derivatives at the point); the maximisers `(t_k,c_k)` of
`β_k − φ` then converge to `(t₀,c₀)` (`tendsto_of_quartic_max`).  At these points the chord bound
of the floor solutions makes the floor inactive (`slope_ge_of_isMaxOn_chord`), so
`φ_t − A_k + B(β_k − ν_k)/φ_c ≤ 0` with `φ_c ≥ r_k B > 0` and `β_k ≥ ν_k`.  In product form,
`φ_c (A_k − φ_t) ≥ B(β_k − ν_k) ≥ 0`, which passes to the limit; above the anchor the limit
forces `φ_c(t₀,c₀) > 0`.  At a minimum point with positive test slope the clamped quotient is at
most the unclamped one because the numerator `B(β_k − ν_k)` is nonnegative, so the floor never
matters there either.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology

/-! ### Two auxiliary facts -/

/-- The quartic penalty `(s − a)⁴` and its derivative. -/
theorem hasDerivAt_quartic (a s : ℝ) :
    HasDerivAt (fun σ : ℝ ↦ (σ - a) ^ 4) (4 * (s - a) ^ 3) s := by
  have h := ((hasDerivAt_id s).sub_const a).fun_pow 4
  simpa using h

/-- **Maximisers converge to a quartically strict maximum.**  If `F_k → F` uniformly on `K`,
`F(q) ≤ F(p₀) − ((q₁ − p₀₁)⁴ + (q₂ − p₀₂)⁴)` on `K`, and `q_k` maximises `F_k` over `K`, then
`q_k → p₀`. -/
theorem tendsto_of_quartic_max {K : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ} {Fk : ℕ → ℝ × ℝ → ℝ}
    {p₀ : ℝ × ℝ} {qk : ℕ → ℝ × ℝ}
    (hU : ∀ δ > 0, ∀ᶠ k in atTop, ∀ q ∈ K, |Fk k q - F q| < δ) (hp₀ : p₀ ∈ K)
    (hstrict : ∀ q ∈ K, F q ≤ F p₀ - ((q.1 - p₀.1) ^ 4 + (q.2 - p₀.2) ^ 4))
    (hqK : ∀ k, qk k ∈ K) (hqmax : ∀ k, ∀ q ∈ K, Fk k q ≤ Fk k (qk k)) :
    Tendsto qk atTop (𝓝 p₀) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hδ4 : 0 < δ ^ 4 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hU (δ ^ 4 / 4) (by positivity))
  refine ⟨N, fun k hk ↦ ?_⟩
  by_contra hfar
  push Not at hfar
  have hq := hqK k
  have h4 : δ ^ 4 ≤ ((qk k).1 - p₀.1) ^ 4 + ((qk k).2 - p₀.2) ^ 4 := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hfar
    have e1 : |(qk k).1 - p₀.1| ^ 4 = ((qk k).1 - p₀.1) ^ 4 := Even.pow_abs ⟨2, rfl⟩ _
    have e2 : |(qk k).2 - p₀.2| ^ 4 = ((qk k).2 - p₀.2) ^ 4 := Even.pow_abs ⟨2, rfl⟩ _
    have n1 : 0 ≤ ((qk k).1 - p₀.1) ^ 4 := by positivity
    have n2 : 0 ≤ ((qk k).2 - p₀.2) ^ 4 := by positivity
    rcases le_max_iff.mp hfar with h | h
    · have := pow_le_pow_left₀ hδ.le h 4
      linarith
    · have := pow_le_pow_left₀ hδ.le h 4
      linarith
  have e1 := hN k hk (qk k) hq
  have e2 := hN k hk p₀ hp₀
  have e3 := hstrict (qk k) hq
  have e4 := hqmax k p₀ hp₀
  rw [abs_lt] at e1 e2
  linarith [e1.1, e1.2, e2.1, e2.2]

/-! ### Stability -/

set_option maxHeartbeats 2000000 in
/-- **Stability (the limit of floor solutions is a singular solution).**  Let `β_k` be
`r_k`-floor solutions for `(A_k, ν_k)` with `A_k → A`, `ν_k → μ` uniformly on `[0,1]`, and
`β_k → β` uniformly on the box `[0,T] × [0,1]`.  Then `β` is a singular viscosity solution of
`(GF)` on that box. -/
theorem isSingularSolution_of_floor_limit (G : PricingGame) {T : ℝ} (hT : 0 ≤ T)
    {Ak νk : ℕ → ℝ → ℝ} {r : ℕ → ℝ} {βk : ℕ → ℝ → ℝ → ℝ} {β : ℝ → ℝ → ℝ}
    (hr : ∀ k, 0 < r k)
    (hF : ∀ k, IsFloorSolution (Ak k) G.B (νk k) G.X (r k) (βk k))
    (hA : TendstoUniformlyOn Ak G.A atTop (Icc 0 1))
    (hν : TendstoUniformlyOn νk G.μ atTop (Icc 0 1))
    (hU : TendstoUniformlyOn (fun k (q : ℝ × ℝ) ↦ βk k q.1 q.2) (fun q ↦ β q.1 q.2) atTop
      (parabolicBox T)) :
    IsSingularSolution G.A G.B G.μ T β := by
  set Q : Set (ℝ × ℝ) := parabolicBox T with hQdef
  have hQc : IsCompact Q := isCompact_parabolicBox T
  have hβkc : ∀ k, ContinuousOn (fun q : ℝ × ℝ ↦ βk k q.1 q.2) Q := fun k ↦ (hF k T hT).1
  have hβc : ContinuousOn (fun q : ℝ × ℝ ↦ β q.1 q.2) Q :=
    hU.continuousOn (Eventually.of_forall hβkc).frequently
  have hUabs : ∀ δ > 0, ∀ᶠ k in atTop, ∀ q ∈ Q, |βk k q.1 q.2 - β q.1 q.2| < δ := by
    intro δ hδ
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU δ hδ] with k hk q hq
    have h := hk q hq
    rwa [Real.dist_eq, abs_sub_comm] at h
  -- limits along convergent sequences
  have hlimβ : ∀ {qk : ℕ → ℝ × ℝ} {p : ℝ × ℝ}, p ∈ Q → (∀ k, qk k ∈ Q) →
      Tendsto qk atTop (𝓝 p) →
      Tendsto (fun k ↦ βk k (qk k).1 (qk k).2) atTop (𝓝 (β p.1 p.2)) :=
    fun hp hqQ hq ↦ hU.tendsto_comp (hβc _ hp)
      (tendsto_nhdsWithin_iff.mpr ⟨hq, Eventually.of_forall hqQ⟩)
  have hlimA : ∀ {ck : ℕ → ℝ} {c : ℝ}, c ∈ Icc (0 : ℝ) 1 → (∀ k, ck k ∈ Icc (0 : ℝ) 1) →
      Tendsto ck atTop (𝓝 c) → Tendsto (fun k ↦ Ak k (ck k)) atTop (𝓝 (G.A c)) :=
    fun hc hck h ↦ hA.tendsto_comp (G.hAc _ hc)
      (tendsto_nhdsWithin_iff.mpr ⟨h, Eventually.of_forall hck⟩)
  have hlimν : ∀ {ck : ℕ → ℝ} {c : ℝ}, c ∈ Icc (0 : ℝ) 1 → (∀ k, ck k ∈ Icc (0 : ℝ) 1) →
      Tendsto ck atTop (𝓝 c) → Tendsto (fun k ↦ νk k (ck k)) atTop (𝓝 (G.μ c)) :=
    fun hc hck h ↦ hν.tendsto_comp (G.hμc _ hc)
      (tendsto_nhdsWithin_iff.mpr ⟨h, Eventually.of_forall hck⟩)
  have hlimB : ∀ {ck : ℕ → ℝ} {c : ℝ}, c ∈ Icc (0 : ℝ) 1 → (∀ k, ck k ∈ Icc (0 : ℝ) 1) →
      Tendsto ck atTop (𝓝 c) → Tendsto (fun k ↦ G.B (ck k)) atTop (𝓝 (G.B c)) :=
    fun hc hck h ↦ (G.hBc _ hc).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨h, Eventually.of_forall hck⟩)
  constructor
  · -- the subsolution property
    intro φ φt φc t₀ c₀ ht₀ hc₀ hφt hφc hφtc hφcc hmax
    have hp₀Q : ((t₀, c₀) : ℝ × ℝ) ∈ Q := ⟨⟨ht₀.1.le, ht₀.2⟩, ⟨hc₀.1, hc₀.2.le⟩⟩
    have hc₀I : c₀ ∈ Icc (0 : ℝ) 1 := ⟨hc₀.1, hc₀.2.le⟩
    -- the quartic perturbation makes the maximum strict
    set ψ : ℝ → ℝ → ℝ := fun s x ↦ φ s x + ((s - t₀) ^ 4 + (x - c₀) ^ 4) with hψdef
    set ψt : ℝ → ℝ → ℝ := fun s x ↦ φt s x + 4 * (s - t₀) ^ 3 with hψtdef
    set ψc : ℝ → ℝ → ℝ := fun s x ↦ φc s x + 4 * (x - c₀) ^ 3 with hψcdef
    have hψt : ∀ s x, HasDerivAt (fun σ ↦ ψ σ x) (ψt s x) s := fun s x ↦
      (hφt s x).add ((hasDerivAt_quartic t₀ s).add_const ((x - c₀) ^ 4))
    have hψc : ∀ s x, HasDerivAt (fun y ↦ ψ s y) (ψc s x) x := fun s x ↦
      (hφc s x).add ((hasDerivAt_quartic c₀ x).const_add ((s - t₀) ^ 4))
    have hψtc : Continuous (fun q : ℝ × ℝ ↦ ψt q.1 q.2) := hφtc.add (by fun_prop)
    have hψcc : Continuous (fun q : ℝ × ℝ ↦ ψc q.1 q.2) := hφcc.add (by fun_prop)
    have hψcont : Continuous (fun q : ℝ × ℝ ↦ ψ q.1 q.2) := testFun_continuous hψt hψc hψtc hψcc
    have hstrict : ∀ q ∈ Q, β q.1 q.2 - ψ q.1 q.2
        ≤ (β t₀ c₀ - ψ t₀ c₀) - ((q.1 - t₀) ^ 4 + (q.2 - c₀) ^ 4) := by
      intro q hq
      have h : β q.1 q.2 - φ q.1 q.2 ≤ β t₀ c₀ - φ t₀ c₀ := hmax hq
      have e : ψ t₀ c₀ = φ t₀ c₀ := by simp [hψdef]
      have e' : ψ q.1 q.2 = φ q.1 q.2 + ((q.1 - t₀) ^ 4 + (q.2 - c₀) ^ 4) := rfl
      rw [e, e']
      linarith
    -- the maximisers of the approximations converge to `(t₀, c₀)`
    have hex : ∀ k, ∃ q ∈ Q, IsMaxOn (fun q : ℝ × ℝ ↦ βk k q.1 q.2 - ψ q.1 q.2) Q q :=
      fun k ↦ hQc.exists_isMaxOn ⟨_, hp₀Q⟩ ((hβkc k).sub hψcont.continuousOn)
    choose qk hqkQ hqkmax using hex
    have hqk : Tendsto qk atTop (𝓝 (t₀, c₀)) := by
      refine tendsto_of_quartic_max (K := Q) (F := fun q ↦ β q.1 q.2 - ψ q.1 q.2)
        (Fk := fun k q ↦ βk k q.1 q.2 - ψ q.1 q.2) ?_ hp₀Q hstrict hqkQ
        (fun k q hq ↦ hqkmax k hq)
      intro δ hδ
      filter_upwards [hUabs δ hδ] with k hk q hq
      rw [show βk k q.1 q.2 - ψ q.1 q.2 - (β q.1 q.2 - ψ q.1 q.2)
        = βk k q.1 q.2 - β q.1 q.2 by ring]
      exact hk q hq
    have htk : Tendsto (fun k ↦ (qk k).1) atTop (𝓝 t₀) := (continuous_fst.tendsto _).comp hqk
    have hck : Tendsto (fun k ↦ (qk k).2) atTop (𝓝 c₀) := (continuous_snd.tendsto _).comp hqk
    have hckI : ∀ k, (qk k).2 ∈ Icc (0 : ℝ) 1 := fun k ↦ (hqkQ k).2
    have L_ψt : Tendsto (fun k ↦ ψt (qk k).1 (qk k).2) atTop (𝓝 (φt t₀ c₀)) := by
      have h := (hψtc.tendsto (t₀, c₀)).comp hqk
      have e : ψt t₀ c₀ = φt t₀ c₀ := by simp [hψtdef]
      rw [← e]
      exact h
    have L_ψc : Tendsto (fun k ↦ ψc (qk k).1 (qk k).2) atTop (𝓝 (φc t₀ c₀)) := by
      have h := (hψcc.tendsto (t₀, c₀)).comp hqk
      have e : ψc t₀ c₀ = φc t₀ c₀ := by simp [hψcdef]
      rw [← e]
      exact h
    have L_A := hlimA hc₀I hckI hck
    have L_ν := hlimν hc₀I hckI hck
    have L_B := hlimB hc₀I hckI hck
    have L_β := hlimβ hp₀Q hqkQ hqk
    -- the floor inequalities at the maximisers, with the floor inactive
    have ev : ∀ᶠ k in atTop, 0 < (qk k).1 ∧ (qk k).2 < 1 :=
      (htk.eventually_const_lt ht₀.1).and (hck.eventually_lt_const hc₀.2)
    have hineq : ∀ᶠ k in atTop, ψt (qk k).1 (qk k).2 - Ak k (qk k).2 ≤ 0 ∧
        0 ≤ ψc (qk k).1 (qk k).2 * (Ak k (qk k).2 - ψt (qk k).1 (qk k).2)
          - G.B (qk k).2 * (βk k (qk k).1 (qk k).2 - νk k (qk k).2) ∧
        0 < ψc (qk k).1 (qk k).2 := by
      filter_upwards [ev] with k hk
      obtain ⟨-, hsol, -, hanc, hch⟩ := hF k T hT
      have htk' : (qk k).1 ∈ Ioc (0 : ℝ) T := ⟨hk.1, (hqkQ k).1.2⟩
      have hck' : (qk k).2 ∈ Ico (0 : ℝ) 1 := ⟨(hqkQ k).2.1, hk.2⟩
      have hvisc := hsol.1 ψ ψt ψc (qk k).1 (qk k).2 htk' hck' hψt hψc hψtc hψcc (hqkmax k)
      have hslice : ∀ y ∈ Icc (0 : ℝ) 1, βk k (qk k).1 y - ψ (qk k).1 y
          ≤ βk k (qk k).1 (qk k).2 - ψ (qk k).1 (qk k).2 := fun y hy ↦
        hqkmax k (show ((qk k).1, y) ∈ Q from ⟨(hqkQ k).1, hy⟩)
      have hslope : r k * G.B (qk k).2 ≤ ψc (qk k).1 (qk k).2 :=
        slope_ge_of_isMaxOn_chord (hch (qk k).1 (hqkQ k).1) hck' (G.X_hasDerivAt' hck')
          (hψc (qk k).1 (qk k).2) hslice
      have hBk : 0 < G.B (qk k).2 := G.hBpos _ hck'
      have hD : 0 < ψc (qk k).1 (qk k).2 := (mul_pos (hr k) hBk).trans_le hslope
      rw [floorHamiltonian_of_floor_le hslope] at hvisc
      have hN : 0 ≤ G.B (qk k).2 * (βk k (qk k).1 (qk k).2 - νk k (qk k).2) :=
        mul_nonneg hBk.le (by linarith [hanc (qk k).1 (hqkQ k).1 (qk k).2 (hckI k)])
      have hq : 0 ≤ G.B (qk k).2 * (βk k (qk k).1 (qk k).2 - νk k (qk k).2)
          / ψc (qk k).1 (qk k).2 := div_nonneg hN hD.le
      refine ⟨by linarith, ?_, hD⟩
      have h1 : G.B (qk k).2 * (βk k (qk k).1 (qk k).2 - νk k (qk k).2) / ψc (qk k).1 (qk k).2
          ≤ Ak k (qk k).2 - ψt (qk k).1 (qk k).2 := by linarith
      have h2 := (div_le_iff₀ hD).mp h1
      have e : ψc (qk k).1 (qk k).2 * (Ak k (qk k).2 - ψt (qk k).1 (qk k).2)
          = (Ak k (qk k).2 - ψt (qk k).1 (qk k).2) * ψc (qk k).1 (qk k).2 := mul_comm _ _
      linarith
    -- pass to the limit
    have L1 : φt t₀ c₀ - G.A c₀ ≤ 0 :=
      le_of_tendsto (L_ψt.sub L_A) (hineq.mono fun k hk ↦ hk.1)
    have L2 : 0 ≤ φc t₀ c₀ * (G.A c₀ - φt t₀ c₀) - G.B c₀ * (β t₀ c₀ - G.μ c₀) :=
      ge_of_tendsto ((L_ψc.mul (L_A.sub L_ψt)).sub (L_B.mul (L_β.sub L_ν)))
        (hineq.mono fun k hk ↦ hk.2.1)
    have L3 : 0 ≤ φc t₀ c₀ := ge_of_tendsto L_ψc (hineq.mono fun k hk ↦ hk.2.2.le)
    refine ⟨fun hlt ↦ ?_, fun _ ↦ by linarith⟩
    have hN : 0 < G.B c₀ * (β t₀ c₀ - G.μ c₀) := mul_pos (G.hBpos c₀ hc₀) (by linarith)
    have hD : 0 < φc t₀ c₀ := by
      rcases eq_or_lt_of_le L3 with h | h
      · rw [← h, zero_mul, zero_sub] at L2
        linarith
      · exact h
    refine ⟨hD, ?_⟩
    unfold singularH
    have h : G.B c₀ * (β t₀ c₀ - G.μ c₀) / φc t₀ c₀ ≤ G.A c₀ - φt t₀ c₀ := by
      rw [div_le_iff₀ hD]
      linarith
    linarith
  · -- the supersolution property
    intro φ φt φc t₀ c₀ ht₀ hc₀ hφt hφc hφtc hφcc hmin hφpos
    have hp₀Q : ((t₀, c₀) : ℝ × ℝ) ∈ Q := ⟨⟨ht₀.1.le, ht₀.2⟩, ⟨hc₀.1, hc₀.2.le⟩⟩
    have hc₀I : c₀ ∈ Icc (0 : ℝ) 1 := ⟨hc₀.1, hc₀.2.le⟩
    set ψ : ℝ → ℝ → ℝ := fun s x ↦ φ s x - ((s - t₀) ^ 4 + (x - c₀) ^ 4) with hψdef
    set ψt : ℝ → ℝ → ℝ := fun s x ↦ φt s x - 4 * (s - t₀) ^ 3 with hψtdef
    set ψc : ℝ → ℝ → ℝ := fun s x ↦ φc s x - 4 * (x - c₀) ^ 3 with hψcdef
    have hψt : ∀ s x, HasDerivAt (fun σ ↦ ψ σ x) (ψt s x) s := fun s x ↦
      (hφt s x).sub ((hasDerivAt_quartic t₀ s).add_const ((x - c₀) ^ 4))
    have hψc : ∀ s x, HasDerivAt (fun y ↦ ψ s y) (ψc s x) x := fun s x ↦
      (hφc s x).sub ((hasDerivAt_quartic c₀ x).const_add ((s - t₀) ^ 4))
    have hψtc : Continuous (fun q : ℝ × ℝ ↦ ψt q.1 q.2) := hφtc.sub (by fun_prop)
    have hψcc : Continuous (fun q : ℝ × ℝ ↦ ψc q.1 q.2) := hφcc.sub (by fun_prop)
    have hψcont : Continuous (fun q : ℝ × ℝ ↦ ψ q.1 q.2) := testFun_continuous hψt hψc hψtc hψcc
    have hstrict : ∀ q ∈ Q, ψ q.1 q.2 - β q.1 q.2
        ≤ (ψ t₀ c₀ - β t₀ c₀) - ((q.1 - t₀) ^ 4 + (q.2 - c₀) ^ 4) := by
      intro q hq
      have h : β t₀ c₀ - φ t₀ c₀ ≤ β q.1 q.2 - φ q.1 q.2 := hmin hq
      have e : ψ t₀ c₀ = φ t₀ c₀ := by simp [hψdef]
      have e' : ψ q.1 q.2 = φ q.1 q.2 - ((q.1 - t₀) ^ 4 + (q.2 - c₀) ^ 4) := rfl
      rw [e, e']
      linarith
    have hex : ∀ k, ∃ q ∈ Q, IsMinOn (fun q : ℝ × ℝ ↦ βk k q.1 q.2 - ψ q.1 q.2) Q q :=
      fun k ↦ hQc.exists_isMinOn ⟨_, hp₀Q⟩ ((hβkc k).sub hψcont.continuousOn)
    choose qk hqkQ hqkmin using hex
    have hqk : Tendsto qk atTop (𝓝 (t₀, c₀)) := by
      refine tendsto_of_quartic_max (K := Q) (F := fun q ↦ ψ q.1 q.2 - β q.1 q.2)
        (Fk := fun k q ↦ ψ q.1 q.2 - βk k q.1 q.2) ?_ hp₀Q hstrict hqkQ ?_
      · intro δ hδ
        filter_upwards [hUabs δ hδ] with k hk q hq
        rw [show ψ q.1 q.2 - βk k q.1 q.2 - (ψ q.1 q.2 - β q.1 q.2)
          = -(βk k q.1 q.2 - β q.1 q.2) by ring, abs_neg]
        exact hk q hq
      · intro k q hq
        have h : βk k (qk k).1 (qk k).2 - ψ (qk k).1 (qk k).2 ≤ βk k q.1 q.2 - ψ q.1 q.2 :=
          hqkmin k hq
        show ψ q.1 q.2 - βk k q.1 q.2 ≤ ψ (qk k).1 (qk k).2 - βk k (qk k).1 (qk k).2
        linarith
    have htk : Tendsto (fun k ↦ (qk k).1) atTop (𝓝 t₀) := (continuous_fst.tendsto _).comp hqk
    have hck : Tendsto (fun k ↦ (qk k).2) atTop (𝓝 c₀) := (continuous_snd.tendsto _).comp hqk
    have hckI : ∀ k, (qk k).2 ∈ Icc (0 : ℝ) 1 := fun k ↦ (hqkQ k).2
    have L_ψt : Tendsto (fun k ↦ ψt (qk k).1 (qk k).2) atTop (𝓝 (φt t₀ c₀)) := by
      have h := (hψtc.tendsto (t₀, c₀)).comp hqk
      have e : ψt t₀ c₀ = φt t₀ c₀ := by simp [hψtdef]
      rw [← e]
      exact h
    have L_ψc : Tendsto (fun k ↦ ψc (qk k).1 (qk k).2) atTop (𝓝 (φc t₀ c₀)) := by
      have h := (hψcc.tendsto (t₀, c₀)).comp hqk
      have e : ψc t₀ c₀ = φc t₀ c₀ := by simp [hψcdef]
      rw [← e]
      exact h
    have L_A := hlimA hc₀I hckI hck
    have L_ν := hlimν hc₀I hckI hck
    have L_B := hlimB hc₀I hckI hck
    have L_β := hlimβ hp₀Q hqkQ hqk
    have ev : ∀ᶠ k in atTop, 0 < (qk k).1 ∧ (qk k).2 < 1 ∧ 0 < ψc (qk k).1 (qk k).2 :=
      (htk.eventually_const_lt ht₀.1).and
        ((hck.eventually_lt_const hc₀.2).and (L_ψc.eventually_const_lt hφpos))
    have hineq : ∀ᶠ k in atTop, 0 ≤ ψt (qk k).1 (qk k).2 - Ak k (qk k).2
        + G.B (qk k).2 * (βk k (qk k).1 (qk k).2 - νk k (qk k).2) / ψc (qk k).1 (qk k).2 := by
      filter_upwards [ev] with k hk
      obtain ⟨-, hsol, -, hanc, -⟩ := hF k T hT
      have htk' : (qk k).1 ∈ Ioc (0 : ℝ) T := ⟨hk.1, (hqkQ k).1.2⟩
      have hck' : (qk k).2 ∈ Ico (0 : ℝ) 1 := ⟨(hqkQ k).2.1, hk.2.1⟩
      have hvisc := hsol.2 ψ ψt ψc (qk k).1 (qk k).2 htk' hck' hψt hψc hψtc hψcc (hqkmin k)
      have hBk : 0 < G.B (qk k).2 := G.hBpos _ hck'
      have hN : 0 ≤ G.B (qk k).2 * (βk k (qk k).1 (qk k).2 - νk k (qk k).2) :=
        mul_nonneg hBk.le (by linarith [hanc (qk k).1 (hqkQ k).1 (qk k).2 (hckI k)])
      have hle := div_le_div_of_nonneg_left hN hk.2.2
        (le_max_left (ψc (qk k).1 (qk k).2) (r k * G.B (qk k).2))
      unfold floorHamiltonian at hvisc
      linarith
    have L := ge_of_tendsto ((L_ψt.sub L_A).add ((L_B.mul (L_β.sub L_ν)).div L_ψc hφpos.ne'))
      hineq
    unfold singularH
    linarith

/-! ### Solutions are intrinsic; the characterization -/

namespace PricingGame

variable {G : PricingGame}

/-- **Every solution is an intrinsic solution.** -/
theorem IsSolution.isIntrinsicSolution {b : ℝ → ℝ} {β : ℝ → ℝ → ℝ} (hβ : G.IsSolution b β) :
    G.IsIntrinsicSolution b β := by
  refine ⟨hβ.1, fun T hT ↦ ⟨hβ.continuousOn hT, fun t ht ↦ hβ.top ht.1,
    fun t ht c hc ↦ hβ.anchor_le ht.1 hc, ?_⟩⟩
  obtain ⟨_, Ak, νk, ℓ, r, βk, hP, hr, hF, hA, hν, hU⟩ := hβ
  exact isSingularSolution_of_floor_limit G hT hr hF hA hν (hU T hT)

/-- **Uniqueness of intrinsic solutions.**  Two intrinsic solutions from the same strategy agree
on `[0,∞) × [0,1]` (no feasibility of the strategy is needed). -/
theorem intrinsic_unique {b : ℝ → ℝ} {β γ : ℝ → ℝ → ℝ} (hβ : G.IsIntrinsicSolution b β)
    (hγ : G.IsIntrinsicSolution b γ) {t : ℝ} (ht : 0 ≤ t) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    β t c = γ t c := by
  obtain ⟨hβ0, hβT⟩ := hβ
  obtain ⟨hγ0, hγT⟩ := hγ
  obtain ⟨hβc, hβtop, hβμ, hβsol⟩ := hβT t ht
  obtain ⟨hγc, hγtop, hγμ, hγsol⟩ := hγT t ht
  have h1 := singular_comparison G.hAc G.hBc G.hμc G.hBpos hβc hγc hγμ hβsol.1 hγsol.2
    (fun x hx ↦ by rw [hβ0 x hx, hγ0 x hx]) (fun s hs ↦ by rw [hβtop s hs, hγtop s hs])
    t ⟨ht, le_rfl⟩ c hc
  have h2 := singular_comparison G.hAc G.hBc G.hμc G.hBpos hγc hβc hβμ hγsol.1 hβsol.2
    (fun x hx ↦ by rw [hβ0 x hx, hγ0 x hx]) (fun s hs ↦ by rw [hβtop s hs, hγtop s hs])
    t ⟨ht, le_rfl⟩ c hc
  exact le_antisymm h1 h2

/-- **Characterization of solutions.**  For a feasible strategy `b`, a function is a solution of
`(GF)` from `b` (Definition 3.1) if and only if it is an intrinsic solution: `β(0,·) = b`, and on
every box it is continuous, pinned at the cap, above the anchor, and a singular viscosity
solution.  The limit notion needs `A 1 = 0` (`IsSolution.A_one`); the intrinsic one does not. -/
theorem isSolution_iff_intrinsic (hA1 : G.A 1 = 0) {b : ℝ → ℝ} (hb : G.Feasible b)
    {β : ℝ → ℝ → ℝ} : G.IsSolution b β ↔ G.IsIntrinsicSolution b β := by
  refine ⟨IsSolution.isIntrinsicSolution, fun hβ ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := G.exists_solution hA1 hb
  have heq : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Icc (0 : ℝ) 1, γ t c = β t c :=
    fun t ht c hc ↦ intrinsic_unique hγ.isIntrinsicSolution hβ ht hc
  obtain ⟨-, Ak, νk, ℓ, r, γk, hP, hr, hF, hA, hν, hU⟩ := hγ
  exact ⟨hβ.1, Ak, νk, ℓ, r, γk, hP, hr, hF, hA, hν,
    fun T hT ↦ (hU T hT).congr_right fun q hq ↦ heq q.1 hq.1.1 q.2 hq.2⟩

end PricingGame

end MobiusPricingGames
