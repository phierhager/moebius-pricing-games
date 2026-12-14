/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.Floor.DecayProfile
import MobiusPricingGames.Foundations.Floor.Hamiltonian

/-!
# Two-sided last-iterate rates and sharpness for the floor equation (class level)
-/

namespace MobiusPricingGames.Foundations

open Set Filter Topology

/-! ### Pointwise algebra along a shifted equilibrium -/

section Pointwise

variable {ℓ : ℝ} {A B μ βs Ds : ℝ → ℝ} {c : ℝ}

/-- **The anchor gap of the equilibrium.**  From `A Ds = B (βs − μ)`, `B > 0`, `A ≥ 0` and the
floor compatibility `ℓ B ≤ Ds`: `ℓ A ≤ βs − μ`. -/
theorem equilibrium_anchor_gap (hB : 0 < B c) (hA : 0 ≤ A c)
    (hid : A c * Ds c = B c * (βs c - μ c)) (hfl : ℓ * B c ≤ Ds c) :
    ℓ * A c ≤ βs c - μ c := by
  have h : B c * (ℓ * A c) ≤ B c * (βs c - μ c) := by
    rw [← hid]
    nlinarith
  exact le_of_mul_le_mul_left h hB

/-- **The equilibrium lies above the anchor** where its slope is nonnegative. -/
theorem anchor_le_equilibrium (hB : 0 < B c) (hA : 0 ≤ A c) (hD : 0 ≤ Ds c)
    (hid : A c * Ds c = B c * (βs c - μ c)) : μ c ≤ βs c := by
  have h := equilibrium_anchor_gap (ℓ := 0) hB hA hid (by rw [zero_mul]; exact hD)
  linarith

/-- **The floor Hamiltonian along a shifted equilibrium**, above the floor:
`H_ℓ(c, βs + θ, s) = (A (Ds − s) + B θ)/s` for `s ≥ ℓ B`, `s > 0`. -/
theorem floorHamiltonian_equilibrium_shift {θ s : ℝ} (hfl : ℓ * B c ≤ s) (hs : 0 < s)
    (hid : A c * Ds c = B c * (βs c - μ c)) :
    floorHamiltonian ℓ A B μ c (βs c + θ) s = (A c * (Ds c - s) + B c * θ) / s := by
  rw [floorHamiltonian_of_floor_le hfl]
  field_simp
  linear_combination -hid

/-- **The sharpness barrier is a classical subsolution**.  Along `βs + ψ`,
`ψ = k(1−c)e^{−τ}`, the slope `Ds + ∂_cψ ≥ m* − k ≥ m*/2 ≥ ℓB` is above the floor,
`H_ℓ = (−A ∂_cψ + B ψ)/(Ds + ∂_cψ)`, and the sub-barrier inequality with `s₀ = m*/2` gives
`∂ₜψ + H_ℓ ≤ 0`. -/
theorem sharpLower_classical {p : ℕ} (hp : 1 ≤ p) {k C t mstar : ℝ} (hA : 0 ≤ A c)
    (hid : A c * Ds c = B c * (βs c - μ c))
    (hmstar : 0 < mstar) (hDm : mstar ≤ Ds c) (hk0 : 0 ≤ k) (hk : k ≤ mstar / 2)
    (hfl : ℓ * B c ≤ mstar / 2) (hC : 0 ≤ C)
    (hgrowth : A c + B c * (1 - c) ≤ C * (mstar / 2) * (1 - c) ^ p) (ht : 0 ≤ t)
    (hc1 : c ≤ 1) :
    -(k * C * (1 - c) ^ p * Real.exp (-(C * t * (1 - c) ^ (p - 1))))
      + floorHamiltonian ℓ A B μ c (βs c + sharpBarrier p k C t c)
        (Ds c + k * (-1 + ((p : ℝ) - 1) * (C * t * (1 - c) ^ (p - 1)))
          * Real.exp (-(C * t * (1 - c) ^ (p - 1)))) ≤ 0 := by
  have hψc := sharpBarrier_costDeriv_ge hp hk0 hC ht hc1
  have hs₀ : 0 < mstar / 2 := by linarith
  have hs : mstar / 2 ≤ Ds c + k * (-1 + ((p : ℝ) - 1) * (C * t * (1 - c) ^ (p - 1)))
      * Real.exp (-(C * t * (1 - c) ^ (p - 1))) := by linarith
  have hspos := lt_of_lt_of_le hs₀ hs
  have hflux := sharpBarrier_flux_ineq_div hp hk0 hC ht hc1 hA hs₀ hs hgrowth
  rw [floorHamiltonian_equilibrium_shift (hfl.trans hs) hspos hid]
  have heq : (A c * (Ds c - (Ds c + k * (-1 + ((p : ℝ) - 1) * (C * t * (1 - c) ^ (p - 1)))
          * Real.exp (-(C * t * (1 - c) ^ (p - 1))))) + B c * sharpBarrier p k C t c)
        / (Ds c + k * (-1 + ((p : ℝ) - 1) * (C * t * (1 - c) ^ (p - 1)))
          * Real.exp (-(C * t * (1 - c) ^ (p - 1))))
      = -((A c * (k * (-1 + ((p : ℝ) - 1) * (C * t * (1 - c) ^ (p - 1)))
          * Real.exp (-(C * t * (1 - c) ^ (p - 1)))) - B c * sharpBarrier p k C t c)
        / (Ds c + k * (-1 + ((p : ℝ) - 1) * (C * t * (1 - c) ^ (p - 1)))
          * Real.exp (-(C * t * (1 - c) ^ (p - 1))))) := by
    ring
  rw [heq]
  linarith

end Pointwise

/-! ### Classical barriers are viscosity barriers

At a tested point a box extremum yields only one-sided information: the time test from the
left (`time_le_of_isMaxOn_box`, …) and the cost test from the right
(`cost_le_of_isMaxOn_box`, …).  The cost test has the right sign for the floor Hamiltonian as
soon as the barrier lies above the anchor, where `H_ℓ` is antitone in the slope
(`floorHamiltonian_antitone_slope`); this handles the outflow end `c = 0` and the interior
alike. -/

section ClassicalBarriers

variable {ℓ T : ℝ} {A B μ : ℝ → ℝ}

/-- **The subsolution test at one point.**  If `W − φ` has a box maximum at a tested point
`(t,c)` where `W ≥ μ` and `W` is differentiable with `W_t + H_ℓ(c, W, W_c) ≤ 0`, then
`φ_t + H_ℓ(c, W, φ_c) ≤ 0`. -/
theorem floor_subsolution_test {W φ : ℝ → ℝ → ℝ} {t c wt wc d e : ℝ} (hℓ : 0 < ℓ)
    (hB : 0 < B c) (ht : t ∈ Ioc (0:ℝ) T) (hc : c ∈ Ico (0:ℝ) 1)
    (hWt : HasDerivAt (fun s ↦ W s c) wt t) (hWc : HasDerivAt (fun y ↦ W t y) wc c)
    (hφt : HasDerivAt (fun s ↦ φ s c) d t) (hφc : HasDerivAt (fun y ↦ φ t y) e c)
    (hmax : IsMaxOn (fun q : ℝ × ℝ ↦ W q.1 q.2 - φ q.1 q.2) (parabolicBox T) (t, c))
    (hμ : μ c ≤ W t c) (hcl : wt + floorHamiltonian ℓ A B μ c (W t c) wc ≤ 0) :
    d + floorHamiltonian ℓ A B μ c (W t c) e ≤ 0 := by
  have h1 := time_le_of_isMaxOn_box ht ⟨hc.1, hc.2.le⟩ hWt hφt hmax
  have h2 := cost_le_of_isMaxOn_box ⟨ht.1.le, ht.2⟩ hc hWc hφc hmax
  have h3 := floorHamiltonian_antitone_slope (A := A) hℓ hB hμ h2
  linarith

/-- **The supersolution test at one point**, the mirror of `floor_subsolution_test`. -/
theorem floor_supersolution_test {V φ : ℝ → ℝ → ℝ} {t c vt vc d e : ℝ} (hℓ : 0 < ℓ)
    (hB : 0 < B c) (ht : t ∈ Ioc (0:ℝ) T) (hc : c ∈ Ico (0:ℝ) 1)
    (hVt : HasDerivAt (fun s ↦ V s c) vt t) (hVc : HasDerivAt (fun y ↦ V t y) vc c)
    (hφt : HasDerivAt (fun s ↦ φ s c) d t) (hφc : HasDerivAt (fun y ↦ φ t y) e c)
    (hmin : IsMinOn (fun q : ℝ × ℝ ↦ V q.1 q.2 - φ q.1 q.2) (parabolicBox T) (t, c))
    (hμ : μ c ≤ V t c) (hcl : 0 ≤ vt + floorHamiltonian ℓ A B μ c (V t c) vc) :
    0 ≤ d + floorHamiltonian ℓ A B μ c (V t c) e := by
  have h1 := le_time_of_isMinOn_box ht ⟨hc.1, hc.2.le⟩ hVt hφt hmin
  have h2 := le_cost_of_isMinOn_box ⟨ht.1.le, ht.2⟩ hc hVc hφc hmin
  have h3 := floorHamiltonian_antitone_slope (A := A) hℓ hB hμ h2
  linarith

/-- **Classical subsolutions above the anchor are viscosity subsolutions** of `H_ℓ`. -/
theorem isViscositySubsolution_floor_of_classical {W Wt Wc : ℝ → ℝ → ℝ} (hℓ : 0 < ℓ)
    (hB : ∀ c ∈ Ico (0:ℝ) 1, 0 < B c)
    (hWt : ∀ t ∈ Ioc (0:ℝ) T, ∀ c ∈ Ico (0:ℝ) 1, HasDerivAt (fun s ↦ W s c) (Wt t c) t)
    (hWc : ∀ t ∈ Ioc (0:ℝ) T, ∀ c ∈ Ico (0:ℝ) 1, HasDerivAt (fun y ↦ W t y) (Wc t c) c)
    (hμ : ∀ t ∈ Ioc (0:ℝ) T, ∀ c ∈ Ico (0:ℝ) 1, μ c ≤ W t c)
    (hcl : ∀ t ∈ Ioc (0:ℝ) T, ∀ c ∈ Ico (0:ℝ) 1,
      Wt t c + floorHamiltonian ℓ A B μ c (W t c) (Wc t c) ≤ 0) :
    IsViscositySubsolution (floorHamiltonian ℓ A B μ) T W := by
  intro φ φt φc t c ht hc hφt hφc _ _ hmax
  exact floor_subsolution_test hℓ (hB c hc) ht hc (hWt t ht c hc) (hWc t ht c hc) (hφt t c)
    (hφc t c) hmax (hμ t ht c hc) (hcl t ht c hc)

end ClassicalBarriers

/-! ### The rate and sharpness barriers as viscosity barriers -/

section Barriers

variable {ℓ T : ℝ} {A B μ βs Ds : ℝ → ℝ}

/-- **The sharpness barrier** `βs + ψ` is a viscosity subsolution of `H_ℓ`, when
`m* ≤ Ds`, `0 ≤ k ≤ m*/2`, `ℓB ≤ m*/2` and `A + B(1−c) ≤ C(m*/2)(1−c)^p` on `[0,1)`. -/
theorem sharpLower_isViscositySubsolution {p : ℕ} (hp : 1 ≤ p) {k C mstar : ℝ} (hℓ : 0 < ℓ)
    (hB : ∀ c ∈ Ico (0:ℝ) 1, 0 < B c) (hA : ∀ c ∈ Ico (0:ℝ) 1, 0 ≤ A c)
    (hDs : ∀ c ∈ Ico (0:ℝ) 1, HasDerivAt βs (Ds c) c)
    (hid : ∀ c ∈ Ico (0:ℝ) 1, A c * Ds c = B c * (βs c - μ c)) (hmstar : 0 < mstar)
    (hDm : ∀ c ∈ Ico (0:ℝ) 1, mstar ≤ Ds c) (hk0 : 0 ≤ k) (hk : k ≤ mstar / 2)
    (hfl : ∀ c ∈ Ico (0:ℝ) 1, ℓ * B c ≤ mstar / 2) (hC : 0 ≤ C)
    (hgrowth : ∀ c ∈ Ico (0:ℝ) 1, A c + B c * (1 - c) ≤ C * (mstar / 2) * (1 - c) ^ p) :
    IsViscositySubsolution (floorHamiltonian ℓ A B μ) T
      (fun t c ↦ βs c + sharpBarrier p k C t c) := by
  refine isViscositySubsolution_floor_of_classical hℓ hB
    (Wt := fun t c ↦ -(k * C * (1 - c) ^ p * Real.exp (-(C * t * (1 - c) ^ (p - 1)))))
    (Wc := fun t c ↦ Ds c + k * (-1 + ((p : ℝ) - 1) * (C * t * (1 - c) ^ (p - 1)))
      * Real.exp (-(C * t * (1 - c) ^ (p - 1))))
    (fun t ht c hc ↦ ?_) (fun t ht c hc ↦ ?_) (fun t ht c hc ↦ ?_) (fun t ht c hc ↦ ?_)
  · exact (hasDerivAt_sharpBarrier_time hp k C t c).const_add (βs c)
  · exact (hDs c hc).add (hasDerivAt_sharpBarrier_cost hp k C t c)
  · have h1 := anchor_le_equilibrium (hB c hc) (hA c hc) (hmstar.le.trans (hDm c hc))
      (hid c hc)
    have h2 := sharpBarrier_nonneg p (C := C) (t := t) hk0 hc.2.le
    linarith
  · exact sharpLower_classical hp (hA c hc) (hid c hc) hmstar (hDm c hc) hk0 hk (hfl c hc) hC
      (hgrowth c hc) ht.1.le hc.2.le

end Barriers

/-! ### Two-sided rates -/

/-! ### Sharpness -/

/-! ### Non-vacuity: the uniform duopoly -/

end MobiusPricingGames.Foundations
