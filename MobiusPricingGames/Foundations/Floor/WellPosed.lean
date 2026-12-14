/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.Floor.Comparison
import MobiusPricingGames.Foundations.Floor.RestrictLocal
import MobiusPricingGames.Foundations.Transport.Perron

/-!
# The Cauchy problem for the floor equation: existence, continuity, uniqueness, global solution
-/

namespace MobiusPricingGames.Foundations

open Set Filter Topology

/-! ### The barriers and the Perron solution -/

section Definitions

/-- **The lower Perron barrier** `Φ⁻(t, c) = max(β₀(c) − C t, μ(c))`. -/
noncomputable def floorBarrierLow (μ β₀ : ℝ → ℝ) (C t c : ℝ) : ℝ :=
  max (β₀ c - C * t) (μ c)

/-- **The upper Perron barrier** `Φ⁺(t, c) = min(β₀(c) + C t, μ(1) − ℓ (X(1) − X(c)))`. -/
noncomputable def floorBarrierUp (ℓ : ℝ) (μ X β₀ : ℝ → ℝ) (C t c : ℝ) : ℝ :=
  min (β₀ c + C * t) (μ 1 - ℓ * (X 1 - X c))

/-- **The Perron solution on `[0,T]`** of the floor Cauchy problem: the Perron supremum for
the cost-clamped floor Hamiltonian between `floorBarrierLow` and `floorBarrierUp`. -/
noncomputable def floorPerron (ℓ : ℝ) (A B μ X β₀ : ℝ → ℝ) (C T : ℝ) : ℝ → ℝ → ℝ :=
  perronSupGen (floorHamiltonianC ℓ A B μ) T (floorBarrierLow μ β₀ C) (floorBarrierUp ℓ μ X β₀ C)

/-- **The global solution**: at time `t` take the Perron solution on `[0,t]`. -/
noncomputable def floorGlobal (ℓ : ℝ) (A B μ X β₀ : ℝ → ℝ) (C : ℝ) (t c : ℝ) : ℝ :=
  floorPerron ℓ A B μ X β₀ C t t c

end Definitions

/-! ### Continuity of the clamped Hamiltonian at tested costs -/

section Continuity

variable {ℓ : ℝ} {A B μ : ℝ → ℝ}

/-- **Continuity, for the clamped Hamiltonian.**  If `A, B, μ` are continuous on `[0,1]` and
`B > 0` on `[0,1)`, then `floorHamiltonianC ℓ A B μ` is continuous at every `(c, z, p)` with
`c ∈ [0,1)`: it is `floorHamiltonian` for the globally continuous coefficients `A ∘ costClamp`,
`B ∘ costClamp`, `μ ∘ costClamp`. -/
theorem floorHamiltonianC_continuousAt (hA : ContinuousOn A (Icc 0 1))
    (hB : ContinuousOn B (Icc 0 1)) (hμ : ContinuousOn μ (Icc 0 1))
    (hBpos : ∀ c ∈ Ico (0:ℝ) 1, 0 < B c) (hℓ : 0 < ℓ) :
    ∀ c ∈ Ico (0:ℝ) 1, ∀ z p : ℝ,
      ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ floorHamiltonianC ℓ A B μ q.1 q.2.1 q.2.2) (c, z, p) := by
  intro c hc z p
  have hcl : Continuous costClamp := by
    unfold costClamp
    fun_prop
  have hA' : Continuous (A ∘ costClamp) := hA.comp_continuous hcl costClamp_mem
  have hB' : Continuous (B ∘ costClamp) := hB.comp_continuous hcl costClamp_mem
  have hμ' : Continuous (μ ∘ costClamp) := hμ.comp_continuous hcl costClamp_mem
  have hBc : 0 < (B ∘ costClamp) c := by
    rw [Function.comp_apply, costClamp_eq_self ⟨hc.1, hc.2.le⟩]
    exact hBpos c hc
  exact floorHamiltonian_continuousAt (z := z) (u := p) hA'.continuousAt hB'.continuousAt
    hμ'.continuousAt hBc hℓ

end Continuity

/-! ### The Perron barriers -/

section Barriers

variable {ℓ α κ C T : ℝ} {A B μ X β₀ : ℝ → ℝ}

/-- **The lower datum line is a subsolution.**  If `A ≥ 0` on `[0,1)`, `C ≥ 0` and
`β₀ − μ ≤ C ℓ` on `[0,1)`, then `β₀(c) − C t` is a viscosity subsolution of `H_ℓ`: below the
anchor `H_ℓ ≤ −A ≤ 0 ≤ C`, above it `H_ℓ ≤ −A + (β₀ − C t − μ)/ℓ ≤ (β₀ − μ)/ℓ ≤ C`. -/
theorem floorDatumLower_isViscositySubsolution (hℓ : 0 < ℓ)
    (hBpos : ∀ c ∈ Ico (0:ℝ) 1, 0 < B c) (hA0 : ∀ c ∈ Ico (0:ℝ) 1, 0 ≤ A c) (hC : 0 ≤ C)
    (hCβ : ∀ c ∈ Ico (0:ℝ) 1, β₀ c - μ c ≤ C * ℓ) :
    IsViscositySubsolution (floorHamiltonian ℓ A B μ) T (fun t c ↦ β₀ c - C * t) := by
  refine datumLower_isViscositySubsolution fun c hc t ht p ↦ ?_
  have hA := hA0 c hc
  have hCt : 0 ≤ C * t := mul_nonneg hC ht.1.le
  rcases le_total (β₀ c - C * t) (μ c) with h | h
  · have := floorHamiltonian_le_of_le_anchor (A := A) (u := p) hℓ (hBpos c hc) h
    linarith
  · have h1 := floorHamiltonian_le (A := A) (u := p) hℓ (hBpos c hc) h
    have h2 : (β₀ c - C * t - μ c) / ℓ ≤ C := by
      rw [div_le_iff₀ hℓ]
      linarith [hCβ c hc]
    linarith

/-- **The upper datum line is a supersolution.**  If `μ ≤ β₀` and `A ≤ C` on `[0,1)` and
`C ≥ 0`, then `β₀(c) + C t` is a viscosity supersolution of `H_ℓ`: it lies above the anchor,
so `H_ℓ ≥ −A ≥ −C`. -/
theorem floorDatumUpper_isViscositySupersolution (hℓ : 0 < ℓ)
    (hBpos : ∀ c ∈ Ico (0:ℝ) 1, 0 < B c) (hC : 0 ≤ C) (hCA : ∀ c ∈ Ico (0:ℝ) 1, A c ≤ C)
    (hμβ : ∀ c ∈ Ico (0:ℝ) 1, μ c ≤ β₀ c) :
    IsViscositySupersolution (floorHamiltonian ℓ A B μ) T (fun t c ↦ β₀ c + C * t) := by
  refine datumUpper_isViscositySupersolution fun c hc t ht p ↦ ?_
  have hCt : 0 ≤ C * t := mul_nonneg hC ht.1.le
  have h := floorHamiltonian_ge (A := A) (u := p) hℓ (hBpos c hc)
    (show μ c ≤ β₀ c + C * t by linarith [hμβ c hc])
  linarith [hCA c hc]

/-- **A barrier constant exists** (by compactness): for `A, μ, β₀` continuous on `[0,1]` and
`ℓ > 0` there is `C ≥ 0` with `A ≤ C` and `β₀ − μ ≤ C ℓ` on `[0,1]`. -/
theorem exists_floorBarrierConst (hA : ContinuousOn A (Icc 0 1))
    (hμ : ContinuousOn μ (Icc 0 1)) (hβ₀ : ContinuousOn β₀ (Icc 0 1)) (hℓ : 0 < ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ c ∈ Icc (0:ℝ) 1, A c ≤ C) ∧
      ∀ c ∈ Icc (0:ℝ) 1, β₀ c - μ c ≤ C * ℓ := by
  obtain ⟨MA, hMA⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hβ₀.sub hμ)
  refine ⟨max 0 (max MA (M / ℓ)), le_max_left _ _, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · have h1 : A c ≤ MA := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hMA c hc))
    exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
  · have h1 : β₀ c - μ c ≤ M :=
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hM c hc))
    have h2 : M / ℓ ≤ max 0 (max MA (M / ℓ)) := (le_max_right _ _).trans (le_max_right _ _)
    have h3 : M ≤ max 0 (max MA (M / ℓ)) * ℓ := by
      rwa [div_le_iff₀ hℓ] at h2
    linarith

end Barriers

/-! ### Existence and continuity on a fixed horizon -/

/-! ### Uniqueness and restriction to shorter horizons -/

section Uniqueness

variable {ℓ T : ℝ} {A B μ : ℝ → ℝ}

/-- **Restriction to a shorter horizon**.  Let `0 ≤ T' ≤ T`.  A continuous
viscosity solution `u` of `H_ℓ` on `[0,T]` is a viscosity solution on `[0,T']`, and it agrees
on `[0,T'] × [0,1]` with every continuous viscosity solution `v` on `[0,T']` having the same
data at `t = 0` and at `c = 1`.  (The terminal time `T'` of the smaller box is a new tested
time; `isViscositySolution_restrict_local` handles it, using that `floorHamiltonianC` is
continuous at tested costs.) -/
theorem floor_cauchy_restrict (hAc : ContinuousOn A (Icc 0 1))
    (hBc : ContinuousOn B (Icc 0 1)) (hμc : ContinuousOn μ (Icc 0 1))
    (hBpos : ∀ c ∈ Ico (0:ℝ) 1, 0 < B c) (hℓ : 0 < ℓ) {T' : ℝ} (hT' : 0 ≤ T') (hTT' : T' ≤ T)
    {u v : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (parabolicBox T))
    (hsolu : IsViscositySolution (floorHamiltonian ℓ A B μ) T u)
    (hv : ContinuousOn (fun q : ℝ × ℝ ↦ v q.1 q.2) (parabolicBox T'))
    (hsolv : IsViscositySolution (floorHamiltonian ℓ A B μ) T' v)
    (hinit : ∀ c ∈ Icc (0:ℝ) 1, u 0 c = v 0 c) (hright : ∀ t ∈ Icc (0:ℝ) T', u t 1 = v t 1) :
    IsViscositySolution (floorHamiltonian ℓ A B μ) T' u ∧
      ∀ t ∈ Icc (0:ℝ) T', ∀ c ∈ Icc (0:ℝ) 1, u t c = v t c := by
  have hsub : parabolicBox T' ⊆ parabolicBox T :=
    fun q hq ↦ ⟨⟨hq.1.1, hq.1.2.trans hTT'⟩, hq.2⟩
  have hu' := hu.mono hsub
  obtain ⟨R, hR⟩ := exists_abs_le_of_continuousOn_parabolicBox hu
  have hsol' : IsViscositySolution (floorHamiltonian ℓ A B μ) T' u :=
    isViscositySolution_floorC_iff.mp (isViscositySolution_restrict_local hT' hTT'
      (floorHamiltonianC_continuousAt hAc hBc hμc hBpos hℓ) hu' R hR
      (isViscositySolution_floorC_iff.mpr hsolu))
  exact ⟨hsol', floor_uniqueness hAc hBc hμc hBpos hℓ hu' hv hsol' hsolv hinit hright⟩

end Uniqueness

/-! ### Consistency across horizons and the global solution -/

/-! ### Non-vacuity: the uniform duopoly -/

end MobiusPricingGames.Foundations
