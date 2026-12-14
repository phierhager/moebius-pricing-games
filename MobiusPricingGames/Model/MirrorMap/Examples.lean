/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Model.MirrorMap.Defs

/-!
# Mirror maps: constants and examples

Paper: Assumption 2.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set

/-- The feasible region of a game is compact. -/
theorem PricingGame.isCompact_feasibleRegion (G : PricingGame) :
    IsCompact (feasibleRegion G.μ) := by
  have hbox : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (G.μ 0) (G.μ 1)) :=
    isCompact_Icc.prod isCompact_Icc
  refine hbox.of_isClosed_subset ?_ ?_
  · -- `K = {q ∈ [0,1] × ℝ : μ q.1 ≤ q.2} ∩ {q.2 ≤ μ 1}`
    have h1 : IsClosed {q : ℝ × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧ G.μ q.1 ≤ q.2} := by
      have hc : ContinuousOn (fun q : ℝ × ℝ ↦ G.μ q.1 - q.2) (Icc (0 : ℝ) 1 ×ˢ univ) :=
        (G.hμc.comp continuousOn_fst fun q hq ↦ hq.1).sub continuousOn_snd
      have hcl := hc.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_univ)
        (isClosed_Iic (a := (0 : ℝ)))
      convert hcl using 1
      ext q
      simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true, mem_preimage,
        mem_Iic, sub_nonpos]
    have h2 : IsClosed {q : ℝ × ℝ | q.2 ≤ G.μ 1} := isClosed_le continuous_snd continuous_const
    convert h1.inter h2 using 1
    ext q
    simp only [feasibleRegion, OptimizationDynamics.Game.MobiusPricing.feasibleRegion,
      Set.mem_ofPred_eq, mem_inter_iff]
    tauto
  · rintro q ⟨hq1, hq2, hq3⟩
    exact ⟨hq1, (G.hμ ⟨le_rfl, zero_le_one⟩ hq1 hq1.1).trans hq2, hq3⟩

/-- **The constants of Assumption 2.**  A weight that is continuous and positive on the feasible
region is bounded there by `0 < φmin ≤ φ ≤ φmax`. -/
theorem PricingGame.exists_metric_bounds (G : PricingGame) {φ : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (fun q : ℝ × ℝ ↦ φ q.1 q.2) (feasibleRegion G.μ))
    (hpos : ∀ q ∈ feasibleRegion G.μ, 0 < φ q.1 q.2) :
    ∃ φmin φmax : ℝ, 0 < φmin ∧
      ∀ c ∈ Icc (0 : ℝ) 1, ∀ z, G.μ c ≤ z → z ≤ G.μ 1 → φmin ≤ φ c z ∧ φ c z ≤ φmax := by
  have hK := G.isCompact_feasibleRegion
  have hne : (feasibleRegion G.μ).Nonempty :=
    ⟨(1, G.μ 1), ⟨⟨zero_le_one, le_rfl⟩, le_rfl, le_rfl⟩⟩
  obtain ⟨qmin, hqmin, hmin⟩ := hK.exists_isMinOn hne hc
  obtain ⟨qmax, hqmax, hmax⟩ := hK.exists_isMaxOn hne hc
  refine ⟨φ qmin.1 qmin.2, φ qmax.1 qmax.2, hpos qmin hqmin, fun c hc z h1 h2 ↦ ?_⟩
  have hq : ((c, z) : ℝ × ℝ) ∈ feasibleRegion G.μ := ⟨hc, h1, h2⟩
  exact ⟨hmin hq, hmax hq⟩

/-- **Weights that are nondecreasing in the price** satisfy Assumption 2 (the restoring term grows at
rate at least `φmin`). -/
theorem separableMetric_of_monotone {μ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {φmin φmax L : ℝ}
    (hc : ContinuousOn (fun q : ℝ × ℝ ↦ φ q.1 q.2) (feasibleRegion μ)) (hmin : 0 < φmin)
    (hlo : ∀ c ∈ Icc (0 : ℝ) 1, ∀ z, μ c ≤ z → z ≤ μ 1 → φmin ≤ φ c z)
    (hup : ∀ c ∈ Icc (0 : ℝ) 1, ∀ z, μ c ≤ z → z ≤ μ 1 → φ c z ≤ φmax) (hL : 0 ≤ L)
    (hlip : ∀ c ∈ Icc (0 : ℝ) 1, ∀ z' z, μ c ≤ z' → z' ≤ z → z ≤ μ 1 →
      |φ c z - φ c z'| ≤ L * (z - z'))
    (hmono : ∀ c ∈ Icc (0 : ℝ) 1, ∀ z' z, μ c ≤ z' → z' ≤ z → z ≤ μ 1 → φ c z' ≤ φ c z) :
    SeparableMetric μ φ φmin φmax L where
  cont := hc
  min_pos := hmin
  lower := hlo
  upper := hup
  lip_nonneg := hL
  lip := hlip
  damp := damp_of_rate hmin <| by
    intro c hc z' z h1 h2 h3
    have hφz := hlo c hc z (h1.trans h2) h3
    have hm := hmono c hc z' z h1 h2 h3
    have e : φ c z * (z - μ c) - φ c z' * (z' - μ c)
        = φ c z * (z - z') + (φ c z - φ c z') * (z' - μ c) := by ring
    rw [e]
    have : 0 ≤ (φ c z - φ c z') * (z' - μ c) := mul_nonneg (by linarith) (by linarith)
    nlinarith

/-- **Type-dependent step sizes** `φ(c, z) = ω(c)` satisfy Assumption 2 with `L = 0`. -/
theorem separableMetric_typeOnly {μ ω : ℝ → ℝ} {ωmin ωmax : ℝ}
    (hω : ContinuousOn ω (Icc 0 1)) (hmin : 0 < ωmin)
    (hlo : ∀ c ∈ Icc (0 : ℝ) 1, ωmin ≤ ω c) (hup : ∀ c ∈ Icc (0 : ℝ) 1, ω c ≤ ωmax) :
    SeparableMetric μ (fun c _ ↦ ω c) ωmin ωmax 0 :=
  separableMetric_of_monotone (hω.comp continuousOn_fst fun q hq ↦ hq.1) hmin
    (fun c hc _ _ _ ↦ hlo c hc) (fun c hc _ _ _ ↦ hup c hc) le_rfl
    (fun c _ z' z _ _ _ ↦ by simp) (fun c _ _ _ _ _ _ ↦ le_rfl)

/-- **Mirror descent with the shifted entropy** `h(z) = (z + a) log(z + a)`: the weight
`1/h''(z) = z + a` satisfies Assumption 2 when `a + μ(0) > 0`, with `φmin = a + μ(0)`,
`φmax = a + μ(1)` and `L = 1`. -/
theorem separableMetric_shiftedEntropy {μ : ℝ → ℝ} (hμ : MonotoneOn μ (Icc 0 1)) {a : ℝ}
    (ha : 0 < a + μ 0) :
    SeparableMetric μ (fun _ z ↦ z + a) (a + μ 0) (a + μ 1) 1 :=
  separableMetric_of_monotone (by fun_prop) ha
    (fun c hc z h1 _ ↦ by linarith [hμ ⟨le_rfl, zero_le_one⟩ hc hc.1])
    (fun c _ z _ h2 ↦ by linarith) zero_le_one
    (fun c _ z' z _ h2 _ ↦ by
      rw [show z + a - (z' + a) = z - z' by ring, abs_of_nonneg (by linarith)]
      linarith)
    (fun c _ z' z _ h2 _ ↦ by linarith)

/-- The shifted-entropy weight is the inverse second derivative of `(z + a) log (z + a)`. -/
theorem shiftedEntropy_deriv2 {a z : ℝ} (hz : 0 < z + a) :
    HasDerivAt (fun y ↦ Real.log (y + a) + 1) (1 / (z + a)) z := by
  have h := ((hasDerivAt_id z).add_const a).log hz.ne'
  simpa using h.add_const 1

end MobiusPricingGames
