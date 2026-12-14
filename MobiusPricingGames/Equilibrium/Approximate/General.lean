/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Equilibrium.Approximate.Basic

/-!
# Approximate equilibria in general Möbius pricing games: the qualitative dichotomy

Paper: Theorem 2(e).

For general interim payoffs (2.1) we cannot hope for explicit constants, but uniform continuity
on compacts gives the qualitative statement: near the rest point `β*`, under every tie rule, the
deviation gains are uniformly close to those against `β*` itself.  Hence either `β*` is an
equilibrium, and every nearby strategy is an `η`-equilibrium under every tie rule, or some type
has a strictly profitable feasible deviation against `β*`, and then it keeps a gain of at least
half of it against every nearby strategy, under every tie rule.

The payoff of type `c` at price `z` when the rival types below `x` undercut is a function
`I c z x`; for (2.1) it is `payoffAt W V g c z x = ∫_0^x V c z s g c s ds + ∫_x^1 W c z s g c s ds`,
so that `interimPayoff W V g c β z = payoffAt W V g c z (impliedType β z)`.

## Main results

* `IsTieRule I M zlo zhi β P`: at every type `c ∈ [0,1]` and price `z ∈ [zlo, zhi]` the payoff
  `P c z` is within `M |upperImplied β z − lowerImplied β z|` of `I c z x` for some `x` between
  the two generalized inverses.
* `tieRule_uniform`: for `I` jointly continuous on `[0,1] × [zlo, zhi] × [0,1]` and `β*`
  continuous, strictly increasing with values in `[zlo, zhi]`: for every `η > 0` there is
  `δ > 0` such that for every `β` with `|β − β*| ≤ δ` and values in `[zlo, zhi]` on `[0,1]`,
  every tie rule `P`, every type and every price in `[zlo, zhi]`, the deviation gain under `P`
  against `β` is within `η` of the deviation gain against `β*`.
* `tieRule_approxBNE` (dichotomy, first branch): if `β*` is a symmetric equilibrium, every
  such `β` is an `η`-equilibrium under every tie rule.
* `tieRule_strictGain` (second branch): a gain `γ > 0` against `β*` survives as a gain
  `≥ γ/2` against every such `β` under every tie rule.
* `IsInterimTieRule`, `payoffAt_continuousOn`, `exists_isTieRule_of_interim`: the interim
  payoffs (2.1), with `W g` and `V g` jointly continuous and `g ≥ 0`, fit this frame; a tie
  rule may err by at most `∫_{lowerImplied}^{upperImplied} (|W| + |V|) g`.
  `interim_tieRule_uniform`, `interim_tieRule_approxBNE`, `interim_tieRule_strictGain` are the
  three statements for (2.1).
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology MeasureTheory

/-! ### The abstract frame -/

section Abstract

/-- **Tie rules** for a payoff `I c z x` (type `c`, price `z`, implied type `x`) against a
possibly discontinuous strategy `β`: at every type in `[0,1]` and price in `[zlo, zhi]`, the
payoff `P c z` is within `M · |upperImplied β z − lowerImplied β z|` of `I c z x` for some `x`
between the two generalized inverses. -/
def IsTieRule (I : ℝ → ℝ → ℝ → ℝ) (M zlo zhi : ℝ) (β : ℝ → ℝ) (P : ℝ → ℝ → ℝ) : Prop :=
  ∀ c ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc zlo zhi,
    ∃ x ∈ uIcc (lowerImplied β z) (upperImplied β z),
      |P c z - I c z x| ≤ M * |upperImplied β z - lowerImplied β z|

private theorem dist_triple_lt {a b c a' b' c' r : ℝ} (h1 : |a - a'| < r) (h2 : |b - b'| < r)
    (h3 : |c - c'| < r) : dist ((a, b, c) : ℝ × ℝ × ℝ) (a', b', c') < r := by
  simp only [Prod.dist_eq, Real.dist_eq]
  exact max_lt h1 (max_lt h2 h3)

variable {I : ℝ → ℝ → ℝ → ℝ} {βs : ℝ → ℝ} {M zlo zhi : ℝ}

/-- **Uniform closeness of deviation gains.**  Let `I` be jointly continuous on
`[0,1] × [zlo, zhi] × [0,1]` and `β*` continuous and strictly increasing on `[0,1]` with values
in `[zlo, zhi]`, and `M ≥ 0`.  For every `η > 0` there is `δ > 0` such that for every `β` with
`|β − β*| ≤ δ` and values in `[zlo, zhi]` on `[0,1]`, every tie rule `P`, every `c ∈ [0,1]` and
every price `z ∈ [zlo, zhi]`,

  `|(P c z − P c (β c)) − (I c z (x* z) − I c (β* c) c)| ≤ η`,  `x* = impliedType β*`.

(Note `c = x*(β* c)`, so the second bracket is the deviation gain against `β*`.) -/
theorem tieRule_uniform (hm : StrictMonoOn βs (Icc 0 1)) (hc : ContinuousOn βs (Icc 0 1))
    (hM : 0 ≤ M)
    (hI : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ I p.1 p.2.1 p.2.2) (Icc 0 1 ×ˢ Icc zlo zhi ×ˢ Icc 0 1))
    (hrange : ∀ c ∈ Icc (0:ℝ) 1, βs c ∈ Icc zlo zhi) :
    ∀ η > 0, ∃ δ > 0, ∀ β : ℝ → ℝ, (∀ c ∈ Icc (0:ℝ) 1, |β c - βs c| ≤ δ) →
      (∀ c ∈ Icc (0:ℝ) 1, β c ∈ Icc zlo zhi) → ∀ P : ℝ → ℝ → ℝ, IsTieRule I M zlo zhi β P →
        ∀ c ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc zlo zhi,
          |(P c z - P c (β c)) - (I c z (impliedType βs z) - I c (βs c) c)| ≤ η := by
  intro η hη
  have hxc := impliedType_continuous hm hc
  -- the payoff against `β*` as a function of type, price and the price defining the implied type
  set K : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ Icc zlo zhi ×ˢ Icc (zlo - 1) (zhi + 1)
  set G : ℝ × ℝ × ℝ → ℝ := fun p ↦ I p.1 p.2.1 (impliedType βs p.2.2)
  have hG : ContinuousOn G K :=
    hI.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd |>.prodMk
      (hxc.comp (continuous_snd.comp continuous_snd)))).continuousOn
      fun p hp ↦ ⟨hp.1, hp.2.1, impliedType_mem_Icc hc _⟩
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨δ₁, hδ₁, hG'⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hG) (η / 6) (by positivity)
  obtain ⟨δ₂, hδ₂, hx'⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (zlo - 1) (zhi + 1))
      hxc.continuousOn) (η / (6 * (M + 1))) (by positivity)
  set δ := min 1 (min δ₁ δ₂) / 4 with hδdef
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 4 := by rw [hδdef]; linarith [min_le_left 1 (min δ₁ δ₂)]
  have hδδ₁ : δ < δ₁ := by
    rw [hδdef]; linarith [min_le_right 1 (min δ₁ δ₂), min_le_left δ₁ δ₂, lt_min one_pos (lt_min hδ₁ hδ₂)]
  have hδδ₂ : 2 * δ < δ₂ := by
    rw [hδdef]; linarith [min_le_right 1 (min δ₁ δ₂), min_le_right δ₁ δ₂, lt_min one_pos (lt_min hδ₁ hδ₂)]
  have hMε : M * (η / (6 * (M + 1))) ≤ η / 6 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine ⟨δ, hδ0, fun β hδ hβr P hP c hcI z hz ↦ ?_⟩
  have hmemK : ∀ {a w : ℝ}, a ∈ Icc zlo zhi → w ∈ Icc (zlo - 1) (zhi + 1) → (c, a, w) ∈ K :=
    fun ha hw ↦ ⟨hcI, ha, hw⟩
  have hwide : ∀ {a : ℝ}, a ∈ Icc zlo zhi → a ∈ Icc (zlo - 1) (zhi + 1) :=
    fun ha ↦ ⟨by linarith [ha.1], by linarith [ha.2]⟩
  -- the key estimate: `P c a` is within `η/3` of the payoff against `β*` at every price
  have key : ∀ a ∈ Icc zlo zhi, |P c a - G (c, a, a)| ≤ η / 3 := by
    intro a ha
    obtain ⟨x, hx, hPx⟩ := hP c hcI a ha
    have hsand := uIcc_implied_subset hm hc hδ a
    have hlo : a - δ ∈ Icc (zlo - 1) (zhi + 1) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have hhi : a + δ ∈ Icc (zlo - 1) (zhi + 1) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
    -- the width of the bracket
    have hwidth : impliedType βs (a + δ) - impliedType βs (a - δ) < η / (6 * (M + 1)) := by
      have := hx' _ hhi _ hlo (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
      exact (le_abs_self _).trans_lt (by rwa [Real.dist_eq] at this)
    have hUL : |upperImplied β a - lowerImplied β a| ≤
        impliedType βs (a + δ) - impliedType βs (a - δ) := by
      have hL := hsand left_mem_uIcc
      have hU := hsand right_mem_uIcc
      rw [abs_le]; constructor <;> linarith [hL.1, hL.2, hU.1, hU.2]
    have h1 : |P c a - I c a x| ≤ η / 6 :=
      hPx.trans ((mul_le_mul_of_nonneg_left (hUL.trans hwidth.le) hM).trans hMε)
    -- the bracket point is the implied type of a nearby price
    obtain ⟨w, hw, hwx⟩ := intermediate_value_Icc (by linarith : a - δ ≤ a + δ)
      hxc.continuousOn (hsand hx)
    have hwK : w ∈ Icc (zlo - 1) (zhi + 1) := ⟨by linarith [hw.1, ha.1], by linarith [hw.2, ha.2]⟩
    have h2 := hG' _ (hmemK ha hwK) _ (hmemK ha (hwide ha)) (dist_triple_lt (by simpa using hδ₁)
      (by simpa using hδ₁)
      (abs_sub_lt_iff.2 ⟨by linarith [hw.2], by linarith [hw.1]⟩))
    rw [Real.dist_eq] at h2
    replace h2 := h2.le
    have h2' : I c a x = G (c, a, w) := by simp only [G, hwx]
    rw [abs_le] at h1 h2 ⊢
    rw [h2'] at h1
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  -- the own price moves the payoff against `β*` by little
  have hβc := hβr c hcI
  have hβsc := hrange c hcI
  have h3 := hG' _ (hmemK hβc (hwide hβc)) _ (hmemK hβsc (hwide hβsc))
    (dist_triple_lt (by simpa using hδ₁) ((hδ c hcI).trans_lt hδδ₁) ((hδ c hcI).trans_lt hδδ₁))
  rw [Real.dist_eq] at h3
  replace h3 := h3.le
  have hGs : G (c, βs c, βs c) = I c (βs c) c := by simp only [G, impliedType_apply hm hcI]
  have k1 := key z hz
  have k2 := key (β c) hβc
  simp only [G] at k1
  rw [hGs] at h3
  rw [abs_le] at k1 k2 h3 ⊢
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, h3.1, h3.2]

/-- **Dichotomy, first branch: equilibria are robust.**  If `β*` is a symmetric equilibrium of
the payoff `I c z (x_β z)` with feasible deviations `[μ c, μ 1] ⊆ [zlo, zhi]`, then for every
`η > 0` there is `δ > 0` such that every `β` with `|β − β*| ≤ δ` and values in `[zlo, zhi]` on
`[0,1]` is an `η`-equilibrium under every tie rule: `P c z ≤ P c (β c) + η` for `c ∈ [0,1]`,
`z ∈ [μ c, μ 1]`. -/
theorem tieRule_approxBNE (hm : StrictMonoOn βs (Icc 0 1)) (hc : ContinuousOn βs (Icc 0 1))
    (hM : 0 ≤ M)
    (hI : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ I p.1 p.2.1 p.2.2) (Icc 0 1 ×ˢ Icc zlo zhi ×ˢ Icc 0 1))
    (hrange : ∀ c ∈ Icc (0:ℝ) 1, βs c ∈ Icc zlo zhi) {μ : ℝ → ℝ}
    (hμ : ∀ c ∈ Icc (0:ℝ) 1, zlo ≤ μ c) (hμ1 : μ 1 ≤ zhi)
    (hNE : IsSymmetricBNE (fun c β z ↦ I c z (impliedType β z)) μ βs) :
    ∀ η > 0, ∃ δ > 0, ∀ β : ℝ → ℝ, (∀ c ∈ Icc (0:ℝ) 1, |β c - βs c| ≤ δ) →
      (∀ c ∈ Icc (0:ℝ) 1, β c ∈ Icc zlo zhi) → ∀ P : ℝ → ℝ → ℝ, IsTieRule I M zlo zhi β P →
        ∀ c ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (μ c) (μ 1), P c z ≤ P c (β c) + η := by
  intro η hη
  obtain ⟨δ, hδ, h⟩ := tieRule_uniform hm hc hM hI hrange η hη
  refine ⟨δ, hδ, fun β hβ hβr P hP c hcI z hz ↦ ?_⟩
  have hne := hNE c hcI z hz
  simp only [impliedType_apply hm hcI] at hne
  have := (abs_le.1 (h β hβ hβr P hP c hcI z ⟨(hμ c hcI).trans hz.1, hz.2.trans hμ1⟩)).2
  linarith

/-- **Dichotomy, second branch: profitable deviations are robust.**  If type `c₀ ∈ [0,1]` gains
`γ = I c₀ z₀ (x* z₀) − I c₀ (β* c₀) c₀ > 0` against `β*` by posting `z₀ ∈ [zlo, zhi]`, then
there is `δ > 0` such that against every `β` with `|β − β*| ≤ δ` and values in `[zlo, zhi]`
on `[0,1]`, under every tie rule, the same deviation gains at least `γ / 2`. -/
theorem tieRule_strictGain (hm : StrictMonoOn βs (Icc 0 1)) (hc : ContinuousOn βs (Icc 0 1))
    (hM : 0 ≤ M)
    (hI : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ I p.1 p.2.1 p.2.2) (Icc 0 1 ×ˢ Icc zlo zhi ×ˢ Icc 0 1))
    (hrange : ∀ c ∈ Icc (0:ℝ) 1, βs c ∈ Icc zlo zhi) {c₀ z₀ : ℝ} (hc₀ : c₀ ∈ Icc (0:ℝ) 1)
    (hz₀ : z₀ ∈ Icc zlo zhi) (hγ : 0 < I c₀ z₀ (impliedType βs z₀) - I c₀ (βs c₀) c₀) :
    ∃ δ > 0, ∀ β : ℝ → ℝ, (∀ c ∈ Icc (0:ℝ) 1, |β c - βs c| ≤ δ) →
      (∀ c ∈ Icc (0:ℝ) 1, β c ∈ Icc zlo zhi) → ∀ P : ℝ → ℝ → ℝ, IsTieRule I M zlo zhi β P →
        (I c₀ z₀ (impliedType βs z₀) - I c₀ (βs c₀) c₀) / 2 ≤ P c₀ z₀ - P c₀ (β c₀) := by
  obtain ⟨δ, hδ, h⟩ := tieRule_uniform hm hc hM hI hrange _ (half_pos hγ)
  refine ⟨δ, hδ, fun β hβ hβr P hP ↦ ?_⟩
  have := (abs_le.1 (h β hβ hβr P hP c₀ hc₀ z₀ hz₀)).1
  linarith

end Abstract

/-! ### The interim payoffs (2.1) -/

section Interim

/-- The interim payoff of type `c` at price `z` when the rival types below `x` undercut:
`∫_0^x V c z s g c s ds + ∫_x^1 W c z s g c s ds` (`V` the losing, `W` the winning profit). -/
noncomputable def payoffAt (W V : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ) (c z x : ℝ) : ℝ :=
  (∫ s in (0:ℝ)..x, V c z s * g c s) + ∫ s in x..1, W c z s * g c s

theorem interimPayoff_eq_payoffAt (W V : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ) (c : ℝ) (β : ℝ → ℝ)
    (z : ℝ) : interimPayoff W V g c β z = payoffAt W V g c z (impliedType β z) := rfl

/-- **Tie rules for the interim payoff (2.1)**: at every type in `[0,1]` and price in
`[zlo, zhi]`, `P c z` is within `∫_{lowerImplied}^{upperImplied} (|W c z s| + |V c z s|) g c s ds`
of the payoff `payoffAt W V g c z x` for some `x` between the two generalized inverses. -/
def IsInterimTieRule (W V : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ) (zlo zhi : ℝ) (β : ℝ → ℝ)
    (P : ℝ → ℝ → ℝ) : Prop :=
  ∀ c ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc zlo zhi, ∃ x ∈ uIcc (lowerImplied β z) (upperImplied β z),
    |P c z - payoffAt W V g c z x| ≤
      ∫ s in lowerImplied β z..upperImplied β z, (|W c z s| + |V c z s|) * g c s

private noncomputable def clampTo (a b t : ℝ) : ℝ := max a (min t b)

private theorem continuous_clampTo (a b : ℝ) : Continuous (clampTo a b) := by
  unfold clampTo
  fun_prop

private theorem clampTo_mem {a b : ℝ} (hab : a ≤ b) (t : ℝ) : clampTo a b t ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

private theorem clampTo_of_mem {a b t : ℝ} (ht : t ∈ Icc a b) : clampTo a b t = t := by
  rw [clampTo, min_eq_left ht.2, max_eq_right ht.1]

variable {W V : ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ} {zlo zhi : ℝ}

/-- An integral `x ↦ ∫_a^x F c z s ds` (`a ∈ [0,1]`) of a function jointly continuous on the box
is jointly continuous in `(c, z, x)` on the box. -/
private theorem integral_continuousOn {F : ℝ → ℝ → ℝ → ℝ} (hz : zlo ≤ zhi) {a : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1)
    (hF : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (Icc 0 1 ×ˢ Icc zlo zhi ×ˢ Icc 0 1)) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ ∫ s in a..p.2.2, F p.1 p.2.1 s)
      (Icc 0 1 ×ˢ Icc zlo zhi ×ˢ Icc 0 1) := by
  set F' : ℝ × ℝ × ℝ → ℝ → ℝ := fun p s ↦
    F (clampTo 0 1 p.1) (clampTo zlo zhi p.2.1) (clampTo 0 1 s)
  have hmap : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ ↦
      ((clampTo 0 1 q.1.1, clampTo zlo zhi q.1.2.1, clampTo 0 1 q.2) : ℝ × ℝ × ℝ) :=
    ((continuous_clampTo 0 1).comp (continuous_fst.comp continuous_fst)).prodMk
      (((continuous_clampTo zlo zhi).comp ((continuous_fst.comp continuous_snd).comp
        continuous_fst)).prodMk ((continuous_clampTo 0 1).comp continuous_snd))
  have hF' : Continuous (Function.uncurry F') :=
    hF.comp_continuous hmap fun q ↦ ⟨clampTo_mem zero_le_one _, clampTo_mem hz _,
      clampTo_mem zero_le_one _⟩
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume) (a₀ := a) hF'
    (continuous_snd.comp continuous_snd)).continuousOn.congr fun p hp ↦ ?_
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hsI : s ∈ Icc (0:ℝ) 1 := uIcc_subset_Icc ha hp.2.2 hs
  simp only [F', clampTo_of_mem hp.1, clampTo_of_mem hp.2.1,
    clampTo_of_mem hsI]

/-- **The interim payoff is jointly continuous** in type, price and implied type, when `W g` and
`V g` are jointly continuous on `[0,1] × [zlo, zhi] × [0,1]`. -/
theorem payoffAt_continuousOn (hz : zlo ≤ zhi)
    (hW : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ W p.1 p.2.1 p.2.2 * g p.1 p.2.2)
      (Icc 0 1 ×ˢ Icc zlo zhi ×ˢ Icc 0 1))
    (hV : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ V p.1 p.2.1 p.2.2 * g p.1 p.2.2)
      (Icc 0 1 ×ˢ Icc zlo zhi ×ˢ Icc 0 1)) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ payoffAt W V g p.1 p.2.1 p.2.2)
      (Icc 0 1 ×ˢ Icc zlo zhi ×ˢ Icc 0 1) := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hVi := integral_continuousOn (F := fun c z s ↦ V c z s * g c s) hz h0 hV
  have hWi := (integral_continuousOn (F := fun c z s ↦ W c z s * g c s) hz h1 hW).neg
  refine (hVi.add hWi).congr fun p _ ↦ ?_
  simp only [payoffAt, Pi.add_apply, Pi.neg_apply, intervalIntegral.integral_symm 1]

/-- **Interim tie rules are tie rules.**  If `W g` and `V g` are jointly continuous on
`[0,1] × [zlo, zhi] × [0,1]` and `g ≥ 0` there, there is a constant `M ≥ 0` such that every
interim tie rule (`IsInterimTieRule`) is a tie rule (`IsTieRule`) for `payoffAt W V g` with
constant `M`. -/
theorem exists_isTieRule_of_interim
    (hW : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ W p.1 p.2.1 p.2.2 * g p.1 p.2.2)
      (Icc 0 1 ×ˢ Icc zlo zhi ×ˢ Icc 0 1))
    (hV : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ V p.1 p.2.1 p.2.2 * g p.1 p.2.2)
      (Icc 0 1 ×ˢ Icc zlo zhi ×ˢ Icc 0 1))
    (hg : ∀ c ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ g c s) :
    ∃ M, 0 ≤ M ∧ ∀ β P, IsInterimTieRule W V g zlo zhi β P →
      IsTieRule (payoffAt W V g) M zlo zhi β P := by
  have hK : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc zlo zhi ×ˢ Icc (0:ℝ) 1) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun p : ℝ × ℝ × ℝ ↦
    |W p.1 p.2.1 p.2.2 * g p.1 p.2.2| + |V p.1 p.2.1 p.2.2 * g p.1 p.2.2|) (hW.abs.add hV.abs)
  refine ⟨max C 0, le_max_right _ _, fun β P hP c hc z hz ↦ ?_⟩
  obtain ⟨x, hx, hPx⟩ := hP c hc z hz
  refine ⟨x, hx, hPx.trans ((le_abs_self _).trans ?_)⟩
  have key : ∀ s ∈ uIoc (lowerImplied β z) (upperImplied β z),
      ‖(|W c z s| + |V c z s|) * g c s‖ ≤ max C 0 := by
    intro s hs
    have hsI : s ∈ Icc (0:ℝ) 1 := uIcc_subset_Icc (lowerImplied_mem_Icc β z)
      (upperImplied_mem_Icc β z) (uIoc_subset_uIcc hs)
    have hgs := hg c hc s hsI
    have hb := hC (c, z, s) ⟨hc, hz, hsI⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hb
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hgs),
      add_mul, ← abs_of_nonneg hgs, ← abs_mul, ← abs_mul]
    exact hb.trans (le_max_left _ _)
  exact intervalIntegral.norm_integral_le_of_norm_le_const key

variable {βs : ℝ → ℝ}

/-- **Uniform closeness of deviation gains for (2.1).**  Let `W g` and `V g` be jointly
continuous on `[0,1] × [zlo, zhi] × [0,1]`, `g ≥ 0` there, and let `β*` be continuous and
strictly increasing on `[0,1]` with values in `[zlo, zhi]`.  For every `η > 0` there is `δ > 0`
such that for every `β` with `|β − β*| ≤ δ` and values in `[zlo, zhi]` on `[0,1]`, every interim
tie rule `P`, every `c ∈ [0,1]` and every `z ∈ [zlo, zhi]`,

  `|(P c z − P c (β c)) − (π c β* z − π c β* (β* c))| ≤ η`,  `π = interimPayoff W V g`. -/
theorem interim_tieRule_uniform (hm : StrictMonoOn βs (Icc 0 1))
    (hc : ContinuousOn βs (Icc 0 1))
    (hW : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ W p.1 p.2.1 p.2.2 * g p.1 p.2.2)
      (Icc 0 1 ×ˢ Icc zlo zhi ×ˢ Icc 0 1))
    (hV : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ V p.1 p.2.1 p.2.2 * g p.1 p.2.2)
      (Icc 0 1 ×ˢ Icc zlo zhi ×ˢ Icc 0 1))
    (hg : ∀ c ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ g c s)
    (hrange : ∀ c ∈ Icc (0:ℝ) 1, βs c ∈ Icc zlo zhi) :
    ∀ η > 0, ∃ δ > 0, ∀ β : ℝ → ℝ, (∀ c ∈ Icc (0:ℝ) 1, |β c - βs c| ≤ δ) →
      (∀ c ∈ Icc (0:ℝ) 1, β c ∈ Icc zlo zhi) → ∀ P : ℝ → ℝ → ℝ,
        IsInterimTieRule W V g zlo zhi β P → ∀ c ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc zlo zhi,
          |(P c z - P c (β c)) -
            (interimPayoff W V g c βs z - interimPayoff W V g c βs (βs c))| ≤ η := by
  intro η hη
  have hz : zlo ≤ zhi := (hrange 0 (left_mem_Icc.2 zero_le_one)).1.trans
    (hrange 0 (left_mem_Icc.2 zero_le_one)).2
  obtain ⟨M, hM, hT⟩ := exists_isTieRule_of_interim hW hV hg
  obtain ⟨δ, hδ, h⟩ := tieRule_uniform hm hc hM (payoffAt_continuousOn hz hW hV) hrange η hη
  refine ⟨δ, hδ, fun β hβ hβr P hP c hcI z hzI ↦ ?_⟩
  rw [interimPayoff_eq_payoffAt, interimPayoff_eq_payoffAt, impliedType_apply hm hcI]
  exact h β hβ hβr P (hT β P hP) c hcI z hzI

/-- **Dichotomy for (2.1), first branch.**  Under the hypotheses of `interim_tieRule_uniform`,
if `β*` is a symmetric equilibrium of `interimPayoff W V g` with feasible deviations
`[μ c, μ 1] ⊆ [zlo, zhi]`, then for every `η > 0` there is `δ > 0` such that every `β` with
`|β − β*| ≤ δ` and values in `[zlo, zhi]` on `[0,1]` is an `η`-equilibrium under every interim
tie rule: `P c z ≤ P c (β c) + η` for `c ∈ [0,1]`, `z ∈ [μ c, μ 1]`. -/
theorem interim_tieRule_approxBNE (hm : StrictMonoOn βs (Icc 0 1))
    (hc : ContinuousOn βs (Icc 0 1))
    (hW : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ W p.1 p.2.1 p.2.2 * g p.1 p.2.2)
      (Icc 0 1 ×ˢ Icc zlo zhi ×ˢ Icc 0 1))
    (hV : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ V p.1 p.2.1 p.2.2 * g p.1 p.2.2)
      (Icc 0 1 ×ˢ Icc zlo zhi ×ˢ Icc 0 1))
    (hg : ∀ c ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ g c s)
    (hrange : ∀ c ∈ Icc (0:ℝ) 1, βs c ∈ Icc zlo zhi) {μ : ℝ → ℝ}
    (hμ : ∀ c ∈ Icc (0:ℝ) 1, zlo ≤ μ c) (hμ1 : μ 1 ≤ zhi)
    (hNE : IsSymmetricBNE (interimPayoff W V g) μ βs) :
    ∀ η > 0, ∃ δ > 0, ∀ β : ℝ → ℝ, (∀ c ∈ Icc (0:ℝ) 1, |β c - βs c| ≤ δ) →
      (∀ c ∈ Icc (0:ℝ) 1, β c ∈ Icc zlo zhi) → ∀ P : ℝ → ℝ → ℝ,
        IsInterimTieRule W V g zlo zhi β P →
          ∀ c ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (μ c) (μ 1), P c z ≤ P c (β c) + η := by
  intro η hη
  have hz : zlo ≤ zhi := (hrange 0 (left_mem_Icc.2 zero_le_one)).1.trans
    (hrange 0 (left_mem_Icc.2 zero_le_one)).2
  obtain ⟨M, hM, hT⟩ := exists_isTieRule_of_interim hW hV hg
  obtain ⟨δ, hδ, h⟩ := tieRule_approxBNE hm hc hM (payoffAt_continuousOn hz hW hV) hrange hμ hμ1
    hNE η hη
  exact ⟨δ, hδ, fun β hβ hβr P hP ↦ h β hβ hβr P (hT β P hP)⟩

/-- **Dichotomy for (2.1), second branch.**  Under the hypotheses of `interim_tieRule_uniform`,
if type `c₀ ∈ [0,1]` gains `γ = π c₀ β* z₀ − π c₀ β* (β* c₀) > 0` by posting `z₀ ∈ [zlo, zhi]`
against `β*`, then there is `δ > 0` such that against every `β` with `|β − β*| ≤ δ` and values
in `[zlo, zhi]` on `[0,1]`, under every interim tie rule, the same deviation gains at least
`γ / 2`. -/
theorem interim_tieRule_strictGain (hm : StrictMonoOn βs (Icc 0 1))
    (hc : ContinuousOn βs (Icc 0 1))
    (hW : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ W p.1 p.2.1 p.2.2 * g p.1 p.2.2)
      (Icc 0 1 ×ˢ Icc zlo zhi ×ˢ Icc 0 1))
    (hV : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ V p.1 p.2.1 p.2.2 * g p.1 p.2.2)
      (Icc 0 1 ×ˢ Icc zlo zhi ×ˢ Icc 0 1))
    (hg : ∀ c ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ g c s)
    (hrange : ∀ c ∈ Icc (0:ℝ) 1, βs c ∈ Icc zlo zhi) {c₀ z₀ : ℝ} (hc₀ : c₀ ∈ Icc (0:ℝ) 1)
    (hz₀ : z₀ ∈ Icc zlo zhi)
    (hγ : 0 < interimPayoff W V g c₀ βs z₀ - interimPayoff W V g c₀ βs (βs c₀)) :
    ∃ δ > 0, ∀ β : ℝ → ℝ, (∀ c ∈ Icc (0:ℝ) 1, |β c - βs c| ≤ δ) →
      (∀ c ∈ Icc (0:ℝ) 1, β c ∈ Icc zlo zhi) → ∀ P : ℝ → ℝ → ℝ,
        IsInterimTieRule W V g zlo zhi β P →
          (interimPayoff W V g c₀ βs z₀ - interimPayoff W V g c₀ βs (βs c₀)) / 2 ≤
            P c₀ z₀ - P c₀ (β c₀) := by
  have hz : zlo ≤ zhi := (hrange 0 (left_mem_Icc.2 zero_le_one)).1.trans
    (hrange 0 (left_mem_Icc.2 zero_le_one)).2
  obtain ⟨M, hM, hT⟩ := exists_isTieRule_of_interim hW hV hg
  rw [interimPayoff_eq_payoffAt, interimPayoff_eq_payoffAt, impliedType_apply hm hc₀] at hγ ⊢
  obtain ⟨δ, hδ, h⟩ := tieRule_strictGain hm hc hM (payoffAt_continuousOn hz hW hV) hrange hc₀ hz₀
    hγ
  exact ⟨δ, hδ, fun β hβ hβr P hP ↦ h β hβ hβr P (hT β P hP)⟩

end Interim

end MobiusPricingGames
