/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.Floor.ComparisonLocal
import MobiusPricingGames.Foundations.Floor.Hamiltonian

/-!
# Comparison, uniqueness, barrier bounds and stability for the floor equation

This file specialises the local-modulus comparison principle of `MobiusPricingGames.Foundations.Floor.ComparisonLocal`
to the floor-clamped Hamiltonian
`H_ℓ(c, z, u) = −A(c) + B(c) (z − μ(c)) / max(u, ℓ B(c))` of `MobiusPricingGames.Foundations.Floor.Hamiltonian`,
under the standing class hypotheses
`A, B, μ` continuous on `[0,1]`, `B > 0` on `[0,1)`, `ℓ > 0`.

## The cost clamp

The generic comparison theorems ask monotonicity in the value for *all* costs `c : ℝ`, but
`H_ℓ` is non-decreasing in the value only where `B(c) ≥ 0`; outside `[0,1]` nothing is
assumed on `B` (for the auction, `B` can be negative for `c > 1`).  Viscosity notions only
ever evaluate the Hamiltonian at costs `c ∈ [0,1)`, so we compare instead with
`floorHamiltonianC ℓ A B μ c = floorHamiltonian ℓ A B μ (costClamp c)`, which

* agrees with `H_ℓ` on `[0,1]` (`floorHamiltonianC_eq`) and therefore has exactly the same
  viscosity sub- and supersolutions (`isViscositySubsolution_floorC_iff`, …);
* is non-decreasing in the value at every cost (`floorHamiltonianC_mono`), because
  `B ≥ 0` on `[0,1]` — which follows from continuity and `B > 0` on `[0,1)`
  (`nonneg_on_Icc_of_pos_on_Ico`);
* has the local cost modulus of `H_ℓ` for every value range (`floorHamiltonianC_localCostModulus`,
  from `floorHamiltonian_localModulus`).

## Main results

* `floor_comparison_sc` — usc viscosity subsolution vs lsc viscosity supersolution, both
  bounded, ordered at `t = 0` and `c = 1`, are ordered on the box (needed for Perron
  continuity).
* `floor_comparison` — the continuous version; boundedness is automatic on the compact box.
* `floor_uniqueness` — continuous viscosity solutions are determined by their data at
  `t = 0` and `c = 1`.
-/

namespace MobiusPricingGames.Foundations

open Set Filter Topology

/-! ### The cost-clamped floor Hamiltonian -/

section CostClamp

/-- The floor Hamiltonian with the cost clamped to `[0,1]`; it has the same viscosity sub- and
supersolutions as `floorHamiltonian` and is monotone in the value for every cost. -/
noncomputable def floorHamiltonianC (ℓ : ℝ) (A B μ : ℝ → ℝ) (c z u : ℝ) : ℝ :=
  floorHamiltonian ℓ A B μ (costClamp c) z u

variable {ℓ : ℝ} {A B μ : ℝ → ℝ}

/-- **The clamp is invisible on `[0,1]`.** -/
theorem floorHamiltonianC_eq {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) (z u : ℝ) :
    floorHamiltonianC ℓ A B μ c z u = floorHamiltonian ℓ A B μ c z u := by
  rw [floorHamiltonianC, costClamp_eq_self hc]

/-- **Same subsolutions** for the clamped and the unclamped floor Hamiltonian. -/
theorem isViscositySubsolution_floorC_iff {T : ℝ} {u : ℝ → ℝ → ℝ} :
    IsViscositySubsolution (floorHamiltonianC ℓ A B μ) T u ↔
      IsViscositySubsolution (floorHamiltonian ℓ A B μ) T u :=
  ⟨IsViscositySubsolution.congr_hamiltonian fun _ hc z p ↦
      floorHamiltonianC_eq ⟨hc.1, hc.2.le⟩ z p,
    IsViscositySubsolution.congr_hamiltonian fun _ hc z p ↦
      (floorHamiltonianC_eq ⟨hc.1, hc.2.le⟩ z p).symm⟩

/-- **Same supersolutions** for the clamped and the unclamped floor Hamiltonian. -/
theorem isViscositySupersolution_floorC_iff {T : ℝ} {v : ℝ → ℝ → ℝ} :
    IsViscositySupersolution (floorHamiltonianC ℓ A B μ) T v ↔
      IsViscositySupersolution (floorHamiltonian ℓ A B μ) T v :=
  ⟨IsViscositySupersolution.congr_hamiltonian fun _ hc z p ↦
      floorHamiltonianC_eq ⟨hc.1, hc.2.le⟩ z p,
    IsViscositySupersolution.congr_hamiltonian fun _ hc z p ↦
      (floorHamiltonianC_eq ⟨hc.1, hc.2.le⟩ z p).symm⟩

/-- **Same solutions** for the clamped and the unclamped floor Hamiltonian. -/
theorem isViscositySolution_floorC_iff {T : ℝ} {u : ℝ → ℝ → ℝ} :
    IsViscositySolution (floorHamiltonianC ℓ A B μ) T u ↔
      IsViscositySolution (floorHamiltonian ℓ A B μ) T u :=
  and_congr isViscositySubsolution_floorC_iff isViscositySupersolution_floorC_iff

/-- A function continuous on `[0,1]` and positive on `[0,1)` is nonnegative on `[0,1]`
(at `c = 1` by passing to the limit). -/
theorem nonneg_on_Icc_of_pos_on_Ico {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hpos : ∀ c ∈ Ico (0:ℝ) 1, 0 < f c) : ∀ c ∈ Icc (0:ℝ) 1, 0 ≤ f c := by
  have hcl : closure (Ico (0:ℝ) 1) = Icc 0 1 := closure_Ico zero_ne_one
  intro c hc
  rw [← hcl] at hf hc
  exact le_on_closure (fun x hx ↦ (hpos x hx).le) continuousOn_const hf hc

/-- **Monotonicity in the value, for the clamped Hamiltonian, at every cost.**  Non-decreasing in the value for
all `c : ℝ`, since the clamped cost lies in `[0,1]` where `B ≥ 0`. -/
theorem floorHamiltonianC_mono (hℓ : 0 < ℓ) (hB0 : ∀ c ∈ Icc (0:ℝ) 1, 0 ≤ B c) :
    ∀ c z z' p : ℝ, z' ≤ z → floorHamiltonianC ℓ A B μ c z' p ≤ floorHamiltonianC ℓ A B μ c z p :=
  fun c _ _ _ hz ↦ floorHamiltonian_mono hℓ (hB0 _ (costClamp_mem c)) hz

/-- **The local uniform cost modulus, for the clamped Hamiltonian.**  `LocalCostModulus (floorHamiltonianC ℓ A B μ) R`
for every `R` (vacuously for `R < 0`), from `floorHamiltonian_localModulus`: on the strips
`[0, 1 − δ]` the clamp is inactive. -/
theorem floorHamiltonianC_localCostModulus (hA : ContinuousOn A (Icc 0 1))
    (hB : ContinuousOn B (Icc 0 1)) (hμ : ContinuousOn μ (Icc 0 1))
    (hBpos : ∀ c ∈ Ico (0:ℝ) 1, 0 < B c) (hℓ : 0 < ℓ) (R : ℝ) :
    LocalCostModulus (floorHamiltonianC ℓ A B μ) R := by
  rcases lt_or_ge R 0 with hR | hR
  · intro _ _ _ _
    exact ⟨1, one_pos, fun _ _ _ _ _ z _ hz ↦ absurd (lt_of_le_of_lt hz hR) (abs_nonneg z).not_gt⟩
  intro δ hδ η hη
  obtain ⟨ρ, hρ, h⟩ := floorHamiltonian_localModulus (μ := μ) hA hB hμ hBpos hℓ hR δ hδ η hη
  refine ⟨ρ, hρ, fun c x hc hx hcx z p hz ↦ ?_⟩
  have hsub : Icc (0:ℝ) (1 - δ) ⊆ Icc 0 1 := Icc_subset_Icc_right (by linarith)
  rw [floorHamiltonianC_eq (hsub hc), floorHamiltonianC_eq (hsub hx)]
  exact h c x hc hx hcx z p hz

end CostClamp

/-! ### Constant shifts of sub- and supersolutions -/

/-! ### Comparison and uniqueness -/

section Comparison

variable {ℓ T : ℝ} {A B μ : ℝ → ℝ}

/-- **Semicontinuous comparison for the floor equation.**  Under the standing class
hypotheses (`A, B, μ` continuous on `[0,1]`, `B > 0` on `[0,1)`, `ℓ > 0`), a bounded usc
viscosity subsolution and a bounded lsc viscosity supersolution of `H_ℓ`, ordered at `t = 0`
and at `c = 1`, are ordered on the whole box. -/
theorem floor_comparison_sc (hA : ContinuousOn A (Icc 0 1)) (hB : ContinuousOn B (Icc 0 1))
    (hμ : ContinuousOn μ (Icc 0 1)) (hBpos : ∀ c ∈ Ico (0:ℝ) 1, 0 < B c) (hℓ : 0 < ℓ)
    {R : ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (parabolicBox T))
    (hv : LowerSemicontinuousOn (fun q : ℝ × ℝ ↦ v q.1 q.2) (parabolicBox T))
    (hub : ∀ q ∈ parabolicBox T, |u q.1 q.2| ≤ R)
    (hvb : ∀ q ∈ parabolicBox T, |v q.1 q.2| ≤ R)
    (hsub : IsViscositySubsolution (floorHamiltonian ℓ A B μ) T u)
    (hsuper : IsViscositySupersolution (floorHamiltonian ℓ A B μ) T v)
    (hinit : ∀ c ∈ Icc (0:ℝ) 1, u 0 c ≤ v 0 c)
    (hright : ∀ t ∈ Icc (0:ℝ) T, u t 1 ≤ v t 1) :
    ∀ t ∈ Icc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1, u t c ≤ v t c := by
  intro t ht c hc
  have hR : 0 ≤ R :=
    (abs_nonneg _).trans (hub (0, 0) ⟨⟨le_rfl, ht.1.trans ht.2⟩, ⟨le_rfl, zero_le_one⟩⟩)
  have hmono := floorHamiltonianC_mono (A := A) (μ := μ) hℓ (nonneg_on_Icc_of_pos_on_Ico hB hBpos)
  exact viscosity_comparison_sc_degenerate_local (floorHamiltonianC ℓ A B μ) T R hR
    (fun c z z' p _ _ h ↦ hmono c z z' p h)
    (floorHamiltonianC_localCostModulus hA hB hμ hBpos hℓ R) u v hu hv hub hvb
    (isViscositySubsolution_floorC_iff.mpr hsub) (isViscositySupersolution_floorC_iff.mpr hsuper)
    hinit hright t ht c hc

/-- A function continuous on the (compact) box is bounded there. -/
theorem exists_abs_le_of_continuousOn_parabolicBox {u : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (parabolicBox T)) :
    ∃ R, ∀ q ∈ parabolicBox T, |u q.1 q.2| ≤ R := by
  obtain ⟨R, hR⟩ := (isCompact_parabolicBox T).exists_bound_of_continuousOn hu
  exact ⟨R, fun q hq ↦ (Real.norm_eq_abs _).symm.trans_le (hR q hq)⟩

/-- **Comparison for the floor equation.**  Under the standing class
hypotheses, a continuous viscosity subsolution and a continuous viscosity supersolution of
`H_ℓ`, ordered at `t = 0` and at `c = 1`, are ordered on the whole box.  (Boundedness is
automatic on the compact box.) -/
theorem floor_comparison (hA : ContinuousOn A (Icc 0 1)) (hB : ContinuousOn B (Icc 0 1))
    (hμ : ContinuousOn μ (Icc 0 1)) (hBpos : ∀ c ∈ Ico (0:ℝ) 1, 0 < B c) (hℓ : 0 < ℓ)
    {u v : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (parabolicBox T))
    (hv : ContinuousOn (fun q : ℝ × ℝ ↦ v q.1 q.2) (parabolicBox T))
    (hsub : IsViscositySubsolution (floorHamiltonian ℓ A B μ) T u)
    (hsuper : IsViscositySupersolution (floorHamiltonian ℓ A B μ) T v)
    (hinit : ∀ c ∈ Icc (0:ℝ) 1, u 0 c ≤ v 0 c)
    (hright : ∀ t ∈ Icc (0:ℝ) T, u t 1 ≤ v t 1) :
    ∀ t ∈ Icc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1, u t c ≤ v t c := by
  obtain ⟨Ru, hRu⟩ := exists_abs_le_of_continuousOn_parabolicBox hu
  obtain ⟨Rv, hRv⟩ := exists_abs_le_of_continuousOn_parabolicBox hv
  exact floor_comparison_sc hA hB hμ hBpos hℓ hu.upperSemicontinuousOn
    hv.lowerSemicontinuousOn (R := max Ru Rv)
    (fun q hq ↦ le_max_of_le_left (hRu q hq)) (fun q hq ↦ le_max_of_le_right (hRv q hq))
    hsub hsuper hinit hright

/-- **Uniqueness for the floor equation.**  Two continuous viscosity solutions of `H_ℓ` with
equal data at `t = 0` and at `c = 1` agree on the box. -/
theorem floor_uniqueness (hA : ContinuousOn A (Icc 0 1)) (hB : ContinuousOn B (Icc 0 1))
    (hμ : ContinuousOn μ (Icc 0 1)) (hBpos : ∀ c ∈ Ico (0:ℝ) 1, 0 < B c) (hℓ : 0 < ℓ)
    {u v : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (parabolicBox T))
    (hv : ContinuousOn (fun q : ℝ × ℝ ↦ v q.1 q.2) (parabolicBox T))
    (hsolu : IsViscositySolution (floorHamiltonian ℓ A B μ) T u)
    (hsolv : IsViscositySolution (floorHamiltonian ℓ A B μ) T v)
    (hinit : ∀ c ∈ Icc (0:ℝ) 1, u 0 c = v 0 c)
    (hright : ∀ t ∈ Icc (0:ℝ) T, u t 1 = v t 1) :
    ∀ t ∈ Icc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1, u t c = v t c := by
  intro t ht c hc
  have h1 := floor_comparison hA hB hμ hBpos hℓ hu hv hsolu.1 hsolv.2
    (fun c hc ↦ (hinit c hc).le) (fun t ht ↦ (hright t ht).le) t ht c hc
  have h2 := floor_comparison hA hB hμ hBpos hℓ hv hu hsolv.1 hsolu.2
    (fun c hc ↦ (hinit c hc).ge) (fun t ht ↦ (hright t ht).ge) t ht c hc
  exact le_antisymm h1 h2

end Comparison

/-! ### Stability -/

/-! ### Barrier bounds -/

/-! ### Non-vacuity: the uniform duopoly -/

end MobiusPricingGames.Foundations
