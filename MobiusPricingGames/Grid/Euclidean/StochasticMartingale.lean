/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib
import OptimizationDynamics.ForMathlib.Probability.Martingale.Convergence

/-!
# Projected grid learning with martingale noise: almost sure convergence

Paper: Theorem 5(b).
-/

namespace MobiusPricingGames

open Set Filter Topology MeasureTheory

section Martingale

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℕ m0}

/-- **Martingale noise series converge a.s. (one coordinate).**  If `X m` is
`𝓕 (m+1)`-measurable, square integrable with `P[X m | 𝓕 m] = 0` and `E[X m²] ≤ σ2`, and
`∑ h m² < ∞`, then the series `∑_m h m X m` converges almost surely.  The partial sums form a
martingale; orthogonality of the increments gives `E[M_n²] = ∑_{m<n} h m² E[X m²] ≤ σ2 ∑ h²`, so
the martingale is bounded in `L²`, hence in `L¹`, and it converges a.s. -/
theorem ae_martingale_series_converges {X : ℕ → Ω → ℝ} {h : ℕ → ℝ} {σ2 : ℝ}
    (hmeas : ∀ m, StronglyMeasurable[𝓕 (m + 1)] (X m)) (hL2 : ∀ m, MemLp (X m) 2 P)
    (hcond : ∀ m, P[X m | 𝓕 m] =ᵐ[P] 0) (hvar : ∀ m, ∫ ω, X m ω ^ 2 ∂P ≤ σ2)
    (hh2 : Summable (fun m => h m ^ 2)) :
    ∀ᵐ ω ∂P, ∃ S, Tendsto (fun n => ∑ m ∈ Finset.range n, h m * X m ω) atTop (𝓝 S) := by
  refine ae_tendsto_sum_range_of_summable_integral_sq (ℱ := 𝓕)
    (d := fun m ω => h m * X m ω) (fun m => (hmeas m).const_mul (h m))
    (fun m => (hL2 m).const_mul (h m)) ?_ ?_
  · intro m
    have e : (fun ω => h m * X m ω) = h m • X m := by
      funext ω
      simp
    rw [e]
    refine (condExp_smul (h m) (X m) (𝓕 m)).trans ?_
    filter_upwards [hcond m] with ω hω
    simp [hω]
  · refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun ω => sq_nonneg _) ?_
      (hh2.mul_right σ2)
    intro m
    simp_rw [mul_pow, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hvar m) (sq_nonneg _)

/-- **Theorem 5(b) (martingale noise ⇒ the noise series converge a.s.).**  If every `ξ m k` is
`𝓕 (m+1)`-measurable, square integrable, with `P[ξ m k | 𝓕 m] = 0` and `E[ξ m k²] ≤ σ²`, and
the deterministic steps satisfy `∑ h m² < ∞`, then for almost every `ω` and every `k` the series
`∑_m h m ξ m k ω` converges. -/
theorem ae_noise_series_converges {ξ : ℕ → ℕ → Ω → ℝ} {h : ℕ → ℝ} {σ : ℝ}
    (hmeas : ∀ m k, StronglyMeasurable[𝓕 (m + 1)] (ξ m k)) (hL2 : ∀ m k, MemLp (ξ m k) 2 P)
    (hcond : ∀ m k, P[ξ m k | 𝓕 m] =ᵐ[P] 0) (hvar : ∀ m k, ∫ ω, ξ m k ω ^ 2 ∂P ≤ σ ^ 2)
    (hh2 : Summable (fun m => h m ^ 2)) :
    ∀ᵐ ω ∂P, ∀ k, ∃ S, Tendsto (fun n => ∑ m ∈ Finset.range n, h m * ξ m k ω) atTop (𝓝 S) :=
  ae_all_iff.2 fun k => ae_martingale_series_converges (fun m => hmeas m k) (fun m => hL2 m k)
    (fun m => hcond m k) (fun m => hvar m k) hh2

end Martingale

end MobiusPricingGames
