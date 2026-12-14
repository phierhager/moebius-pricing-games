/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.Viscosity.Basic

/-!
# The general transport–damping class in the viscosity framework
-/

namespace MobiusPricingGames.Foundations

open Set

/-! ### Comparison under structure conditions on a bounded range of values -/

section RangeComparison

/-- Truncation of the *value* to `[−R, R]`. -/
noncomputable def valClamp (R z : ℝ) : ℝ := max (-R) (min R z)

theorem valClamp_mem {R z : ℝ} (hR : 0 ≤ R) : |valClamp R z| ≤ R := by
  rw [abs_le, valClamp]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

theorem valClamp_mono {R : ℝ} {z z' : ℝ} (h : z' ≤ z) : valClamp R z' ≤ valClamp R z := by
  unfold valClamp
  exact max_le_max le_rfl (min_le_min le_rfl h)

theorem valClamp_eq_self {R z : ℝ} (hz : |z| ≤ R) : valClamp R z = z := by
  rw [abs_le] at hz
  unfold valClamp
  rw [min_eq_right hz.2, max_eq_right hz.1]

end RangeComparison

/-! ### The Hamiltonian of the general transport–damping class -/

/-! ### Uniqueness for the class -/

section GeneralUniqueness

/-! ### Cost clamping: the Hamiltonian only matters on `[0,1]` -/

/-- Projection of the cost onto the unit interval. -/
noncomputable def costClamp (c : ℝ) : ℝ := max 0 (min 1 c)

theorem costClamp_mem (c : ℝ) : costClamp c ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem costClamp_eq_self {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) : costClamp c = c := by
  rw [costClamp, min_eq_right hc.2, max_eq_right hc.1]

/-- The viscosity property only sees the Hamiltonian on `c ∈ [0,1)`. -/
theorem IsViscositySubsolution.congr_hamiltonian {H H' : ℝ → ℝ → ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hHH : ∀ c ∈ Ico (0:ℝ) 1, ∀ z p : ℝ, H c z p = H' c z p)
    (h : IsViscositySubsolution H T u) : IsViscositySubsolution H' T u := by
  intro φ φt φc t c ht hc hφt hφc hφtc hφcc hmax
  rw [← hHH c hc (u t c) (φc t c)]
  exact h φ φt φc t c ht hc hφt hφc hφtc hφcc hmax

theorem IsViscositySupersolution.congr_hamiltonian {H H' : ℝ → ℝ → ℝ → ℝ} {T : ℝ}
    {v : ℝ → ℝ → ℝ} (hHH : ∀ c ∈ Ico (0:ℝ) 1, ∀ z p : ℝ, H c z p = H' c z p)
    (h : IsViscositySupersolution H T v) : IsViscositySupersolution H' T v := by
  intro φ φt φc t c ht hc hφt hφc hφtc hφcc hmin
  rw [← hHH c hc (v t c) (φc t c)]
  exact h φ φt φc t c ht hc hφt hφc hφtc hφcc hmin

end GeneralUniqueness

/-! ### The degenerate case: no strict monotonicity -/

section Degenerate

/-- A **strict** subsolution: the viscosity inequality holds with a definite
defect `θ > 0`. -/
def IsStrictViscositySubsolution (H : ℝ → ℝ → ℝ → ℝ) (T θ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ φ φt φc : ℝ → ℝ → ℝ, ∀ t c : ℝ, t ∈ Ioc (0:ℝ) T → c ∈ Ico (0:ℝ) 1 →
    (∀ s x : ℝ, HasDerivAt (fun σ ↦ φ σ x) (φt s x) s) →
    (∀ s x : ℝ, HasDerivAt (fun y ↦ φ s y) (φc s x) x) →
    Continuous (fun q : ℝ × ℝ ↦ φt q.1 q.2) →
    Continuous (fun q : ℝ × ℝ ↦ φc q.1 q.2) →
    IsMaxOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - φ q.1 q.2) (parabolicBox T) (t, c) →
    φt t c + H c (u t c) (φc t c) ≤ -θ

/-- **Tilting in time makes a subsolution strict.**  If the Hamiltonian is
nondecreasing in the value, `u − e·t` is an `e`-strict subsolution: the time
derivative of the test function picks up `+e`, and lowering the value can only
lower `H`. -/
theorem timeShift_isStrictViscositySubsolution {H : ℝ → ℝ → ℝ → ℝ} {T : ℝ}
    (hmono : ∀ c z z' p : ℝ, z' ≤ z → H c z' p ≤ H c z p)
    {u : ℝ → ℝ → ℝ} (hsub : IsViscositySubsolution H T u) {e : ℝ} (he : 0 < e) :
    IsStrictViscositySubsolution H T e (fun t c ↦ u t c - e * t) := by
  intro φ φt φc t c ht hc hφt hφc hφtc hφcc hmax
  have hψt : ∀ s x : ℝ, HasDerivAt (fun σ ↦ φ σ x + e * σ) (φt s x + e) s := by
    intro s x
    have h : HasDerivAt (fun σ : ℝ ↦ e * σ) e s := by
      simpa using (hasDerivAt_id s).const_mul e
    exact (hφt s x).add h
  have hψc : ∀ s x : ℝ, HasDerivAt (fun y ↦ φ s y + e * s) (φc s x) x := fun s x ↦
    (hφc s x).add_const _
  have hmax' : IsMaxOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - (φ q.1 q.2 + e * q.1))
      (parabolicBox T) (t, c) := by
    intro q hq
    have h : u q.1 q.2 - e * q.1 - φ q.1 q.2 ≤ u t c - e * t - φ t c := hmax hq
    show u q.1 q.2 - (φ q.1 q.2 + e * q.1) ≤ u t c - (φ t c + e * t)
    linarith
  have h := hsub (fun s x ↦ φ s x + e * s) (fun s x ↦ φt s x + e) φc t c ht hc
    hψt hψc (by fun_prop) hφcc hmax'
  have hlow : H c (u t c - e * t) (φc t c) ≤ H c (u t c) (φc t c) := by
    refine hmono c (u t c) (u t c - e * t) (φc t c) ?_
    have : 0 ≤ e * t := mul_nonneg he.le ht.1.le
    linarith
  show φt t c + H c (u t c - e * t) (φc t c) ≤ -e
  linarith

end Degenerate

/-! ### The uniform-cost oligopoly -/

/-! ### Linear-in-time barriers for the class, carrying arbitrary data -/

end MobiusPricingGames.Foundations
