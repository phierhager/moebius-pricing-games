/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib

/-!
# The grid limit principle, part 1: local monotonicity and discrete consistency
-/

namespace MobiusPricingGames

open Set Filter Topology

/-! ### Local monotonicity of the step -/

/-! ### Discrete consistency -/

section DiscreteConsistency

/-- The floored quotient in slope form: `d x / max y (ℓ d) = x / max (y/d) ℓ` for `d > 0`. -/
theorem floor_quot_eq {d ℓ x y : ℝ} (hd : 0 < d) :
    d * x / max y (ℓ * d) = x / max (y / d) ℓ := by
  have hmax : max y (ℓ * d) = d * max (y / d) ℓ := by
    rw [mul_max_of_nonneg _ _ hd.le, mul_div_cancel₀ _ hd.ne', mul_comm]
  rw [hmax, mul_div_mul_left _ _ hd.ne']

end DiscreteConsistency

/-! ### Slopes of test functions -/

section Slopes

/-- **Time quotients of a `C¹` test function**: along `a i < b i` with `a, b → t₀` and
`x → c₀`, `(ψ(b, x) − ψ(a, x))/(b − a) → ψ_t(t₀, c₀)` (mean value theorem). -/
theorem tendsto_slope_fst {ψ ψt : ℝ → ℝ → ℝ}
    (hψt : ∀ s x : ℝ, HasDerivAt (fun σ ↦ ψ σ x) (ψt s x) s)
    (hψtc : Continuous (fun z : ℝ × ℝ ↦ ψt z.1 z.2))
    {a b x : ℕ → ℝ} {t₀ c₀ : ℝ} (hab : ∀ i, a i < b i)
    (ha : Tendsto a atTop (𝓝 t₀)) (hb : Tendsto b atTop (𝓝 t₀)) (hx : Tendsto x atTop (𝓝 c₀)) :
    Tendsto (fun i ↦ (ψ (b i) (x i) - ψ (a i) (x i)) / (b i - a i)) atTop (𝓝 (ψt t₀ c₀)) := by
  have hmvt : ∀ i, ∃ τ ∈ Ioo (a i) (b i),
      ψt τ (x i) = (ψ (b i) (x i) - ψ (a i) (x i)) / (b i - a i) := fun i ↦
    exists_hasDerivAt_eq_slope (fun σ ↦ ψ σ (x i)) (fun σ ↦ ψt σ (x i)) (hab i)
      (fun σ _ ↦ (hψt σ (x i)).continuousAt.continuousWithinAt) (fun σ _ ↦ hψt σ (x i))
  choose τ hτ hτeq using hmvt
  have hτt : Tendsto τ atTop (𝓝 t₀) := tendsto_of_tendsto_of_tendsto_of_le_of_le ha hb
    (fun i ↦ (hτ i).1.le) (fun i ↦ (hτ i).2.le)
  exact ((hψtc.tendsto (t₀, c₀)).comp (hτt.prodMk_nhds hx)).congr fun i ↦ hτeq i

/-- **Space quotients of a `C¹` test function**: along `x i < y i` with `x, y → c₀` and
`s → t₀`, `(ψ(s, y) − ψ(s, x))/(y − x) → ψ_c(t₀, c₀)` (mean value theorem). -/
theorem tendsto_slope_snd {ψ ψc : ℝ → ℝ → ℝ}
    (hψc : ∀ s x : ℝ, HasDerivAt (fun y ↦ ψ s y) (ψc s x) x)
    (hψcc : Continuous (fun z : ℝ × ℝ ↦ ψc z.1 z.2))
    {s x y : ℕ → ℝ} {t₀ c₀ : ℝ} (hxy : ∀ i, x i < y i)
    (hs : Tendsto s atTop (𝓝 t₀)) (hx : Tendsto x atTop (𝓝 c₀)) (hy : Tendsto y atTop (𝓝 c₀)) :
    Tendsto (fun i ↦ (ψ (s i) (y i) - ψ (s i) (x i)) / (y i - x i)) atTop (𝓝 (ψc t₀ c₀)) := by
  have hmvt : ∀ i, ∃ ζ ∈ Ioo (x i) (y i),
      ψc (s i) ζ = (ψ (s i) (y i) - ψ (s i) (x i)) / (y i - x i) := fun i ↦
    exists_hasDerivAt_eq_slope (fun z ↦ ψ (s i) z) (fun z ↦ ψc (s i) z) (hxy i)
      (fun z _ ↦ (hψc (s i) z).continuousAt.continuousWithinAt) (fun z _ ↦ hψc (s i) z)
  choose ζ hζ hζeq using hmvt
  have hζt : Tendsto ζ atTop (𝓝 c₀) := tendsto_of_tendsto_of_tendsto_of_le_of_le hx hy
    (fun i ↦ (hζ i).1.le) (fun i ↦ (hζ i).2.le)
  exact ((hψcc.tendsto (t₀, c₀)).comp (hs.prodMk_nhds hζt)).congr fun i ↦ hζeq i

end Slopes

/-! ### Limits of the discrete inequalities -/

section Limits

/-- **Limit of the sub-side inequality.**  If eventually
`D_t ≤ A + η − (Z − μ)/max(D_c, ℓ)` with `ℓ > 0`, and `D_t → a`, `D_c → d`, `Z → U`, `μ → μ₀`,
`A → A₀`, `η → 0`, `ℓ → 0`, where `μ₀ < U`, then `d > 0` (for `d ≤ 0` the right side tends to
`−∞`) and `a ≤ A₀ − (U − μ₀)/d`. -/
theorem sub_ineq_of_tendsto {Dt Dc Z μs As ηs ℓs : ℕ → ℝ} {a d U μ₀ A₀ : ℝ}
    (hDt : Tendsto Dt atTop (𝓝 a)) (hDc : Tendsto Dc atTop (𝓝 d)) (hZ : Tendsto Z atTop (𝓝 U))
    (hμ : Tendsto μs atTop (𝓝 μ₀)) (hA : Tendsto As atTop (𝓝 A₀))
    (hη : Tendsto ηs atTop (𝓝 0)) (hℓ : Tendsto ℓs atTop (𝓝 0)) (hℓpos : ∀ i, 0 < ℓs i)
    (hU : μ₀ < U)
    (hineq : ∀ᶠ i in atTop, Dt i ≤ As i + ηs i - (Z i - μs i) / max (Dc i) (ℓs i)) :
    0 < d ∧ a ≤ A₀ - (U - μ₀) / d := by
  have hd : 0 < d := by
    by_contra hd
    push Not at hd
    have hm : Tendsto (fun i ↦ max (Dc i) (ℓs i)) atTop (𝓝 0) := by
      have := hDc.max hℓ
      rwa [max_eq_right hd] at this
    have hprod : Tendsto (fun i ↦ (Dt i - As i - ηs i) * max (Dc i) (ℓs i)) atTop (𝓝 0) := by
      have := ((hDt.sub hA).sub hη).mul hm
      simpa using this
    have hrhs : Tendsto (fun i ↦ -(Z i - μs i)) atTop (𝓝 (-(U - μ₀))) := (hZ.sub hμ).neg
    have hle : ∀ᶠ i in atTop,
        (Dt i - As i - ηs i) * max (Dc i) (ℓs i) ≤ -(Z i - μs i) := by
      filter_upwards [hineq] with i hi
      have hpos : 0 < max (Dc i) (ℓs i) := lt_max_of_lt_right (hℓpos i)
      have h2 : Dt i - As i - ηs i ≤ -((Z i - μs i) / max (Dc i) (ℓs i)) := by linarith
      calc (Dt i - As i - ηs i) * max (Dc i) (ℓs i)
          ≤ -((Z i - μs i) / max (Dc i) (ℓs i)) * max (Dc i) (ℓs i) :=
            mul_le_mul_of_nonneg_right h2 hpos.le
        _ = -(Z i - μs i) := by rw [neg_mul, div_mul_cancel₀ _ hpos.ne']
    have := le_of_tendsto_of_tendsto hprod hrhs hle
    linarith
  refine ⟨hd, ?_⟩
  have hm : Tendsto (fun i ↦ max (Dc i) (ℓs i)) atTop (𝓝 d) := by
    have := hDc.max hℓ
    rwa [max_eq_left hd.le] at this
  have hrhs : Tendsto (fun i ↦ As i + ηs i - (Z i - μs i) / max (Dc i) (ℓs i)) atTop
      (𝓝 (A₀ + 0 - (U - μ₀) / d)) :=
    (hA.add hη).sub ((hZ.sub hμ).div hm hd.ne')
  have := le_of_tendsto_of_tendsto hDt hrhs hineq
  simpa using this

/-- **Limit of the super-side inequality.**  If eventually
`A − η − (max(Z, μ) − μ)/max(D_c, ℓ) ≤ D_t`, and `D_t → a`, `D_c → d > 0`, `Z → L ≥ μ₀`,
`μ → μ₀`, `A → A₀`, `η → 0`, `ℓ → 0`, then `A₀ − (L − μ₀)/d ≤ a`. -/
theorem super_ineq_of_tendsto {Dt Dc Z μs As ηs ℓs : ℕ → ℝ} {a d L μ₀ A₀ : ℝ}
    (hDt : Tendsto Dt atTop (𝓝 a)) (hDc : Tendsto Dc atTop (𝓝 d)) (hZ : Tendsto Z atTop (𝓝 L))
    (hμ : Tendsto μs atTop (𝓝 μ₀)) (hA : Tendsto As atTop (𝓝 A₀))
    (hη : Tendsto ηs atTop (𝓝 0)) (hℓ : Tendsto ℓs atTop (𝓝 0)) (hd : 0 < d) (hL : μ₀ ≤ L)
    (hineq : ∀ᶠ i in atTop,
      As i - ηs i - (max (Z i) (μs i) - μs i) / max (Dc i) (ℓs i) ≤ Dt i) :
    A₀ - (L - μ₀) / d ≤ a := by
  have hm : Tendsto (fun i ↦ max (Dc i) (ℓs i)) atTop (𝓝 d) := by
    have := hDc.max hℓ
    rwa [max_eq_left hd.le] at this
  have hmax : Tendsto (fun i ↦ max (Z i) (μs i) - μs i) atTop (𝓝 (L - μ₀)) := by
    have := (hZ.max hμ).sub hμ
    rwa [max_eq_left hL] at this
  have hlhs : Tendsto (fun i ↦ As i - ηs i - (max (Z i) (μs i) - μs i) / max (Dc i) (ℓs i))
      atTop (𝓝 (A₀ - 0 - (L - μ₀) / d)) :=
    (hA.sub hη).sub (hmax.div hm hd.ne')
  have := le_of_tendsto_of_tendsto hlhs hDt hineq
  simpa using this

end Limits

end MobiusPricingGames
