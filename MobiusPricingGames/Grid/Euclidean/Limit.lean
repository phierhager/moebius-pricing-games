/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Grid.Euclidean.LimitConsistency
import MobiusPricingGames.Model.Basic

/-!
# The grid limit principle (Barles–Souganidis for the singular equation)
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology

/-! ### Equicontinuous grid values and their half-relaxed limits -/

/-! ### The setting, indexed by levels `j` with `j + 1` cells -/

/-! ### Consistency: the relaxed limits are singular sub- and supersolutions -/

/-- Time quotients over one step: `(ψ(b, x) − ψ(a, x))/H → ψ_t(t₀, c₀)` when `b − a = H > 0`. -/
theorem gridLimit_tendsto_time {ψ ψt : ℝ → ℝ → ℝ}
    (hψt : ∀ s x : ℝ, HasDerivAt (fun σ ↦ ψ σ x) (ψt s x) s)
    (hψtc : Continuous (fun z : ℝ × ℝ ↦ ψt z.1 z.2))
    {a b H x : ℕ → ℝ} {t₀ c₀ : ℝ} (hH : ∀ i, 0 < H i) (hab : ∀ i, b i - a i = H i)
    (ha : Tendsto a atTop (𝓝 t₀)) (hb : Tendsto b atTop (𝓝 t₀))
    (hx : Tendsto x atTop (𝓝 c₀)) :
    Tendsto (fun i ↦ (ψ (b i) (x i) - ψ (a i) (x i)) / H i) atTop (𝓝 (ψt t₀ c₀)) := by
  refine (tendsto_slope_fst hψt hψtc (fun i ↦ by linarith [hab i, hH i]) ha hb hx).congr
    fun i ↦ ?_
  rw [hab i]

/-- Space quotients against the loss coordinate:
`(ψ(s, y) − ψ(s, x))/(X y − X x) → ψ_c(t₀, c₀)/B(c₀)` for `c₀ < 1` (`X' = B > 0`). -/
theorem PricingGame.gridLimit_tendsto_space (G : PricingGame) {ψ ψc : ℝ → ℝ → ℝ}
    (hψc : ∀ s x : ℝ, HasDerivAt (fun y ↦ ψ s y) (ψc s x) x)
    (hψcc : Continuous (fun z : ℝ × ℝ ↦ ψc z.1 z.2))
    {s x y : ℕ → ℝ} {t₀ c₀ : ℝ} (hxy : ∀ i, x i < y i) (hs : Tendsto s atTop (𝓝 t₀))
    (hx : Tendsto x atTop (𝓝 c₀)) (hy : Tendsto y atTop (𝓝 c₀)) (hc₀ : c₀ ∈ Ico (0:ℝ) 1) :
    Tendsto (fun i ↦ (ψ (s i) (y i) - ψ (s i) (x i)) / (G.X (y i) - G.X (x i))) atTop
      (𝓝 (ψc t₀ c₀ / G.B c₀)) := by
  have h1 := tendsto_slope_snd hψc hψcc hxy hs hx hy
  have hB : ext01 G.B c₀ = G.B c₀ := ext01_eq G.B (Ico_subset_Icc_self hc₀)
  have h2 : Tendsto (fun i ↦ (G.X (y i) - G.X (x i)) / (y i - x i)) atTop (𝓝 (G.B c₀)) := by
    rw [← hB]
    exact tendsto_slope_snd (ψ := fun _ y ↦ G.X y) (ψc := fun _ y ↦ ext01 G.B y)
      (fun _ y ↦ lossCoord_hasDerivAt G.hBc y) ((ext01_continuous G.hBc).comp continuous_snd)
      hxy hs hx hy
  have hBpos : 0 < G.B c₀ := G.hBpos c₀ hc₀
  refine (h1.div h2 hBpos.ne').congr fun i ↦ ?_
  have hne : y i - x i ≠ 0 := (sub_pos.2 (hxy i)).ne'
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hne]

/-! ### The grid limit principle -/

end MobiusPricingGames
