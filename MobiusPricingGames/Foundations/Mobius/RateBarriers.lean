/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import OptimizationDynamics.PDE.TransportDamping.Barriers
import MobiusPricingGames.Foundations.Floor.Comparison
import MobiusPricingGames.Foundations.Floor.DecayRates

/-!
# Scalar error envelopes for the whole continuous extension

Clipped shifts of the stationary strategy allow arbitrary differentiable
scalar envelopes. The damping condition is imposed only where a shifted
branch can be active. No derivative of the evolving strategy is bounded.
-/

namespace MobiusPricingGames.Foundations

open Set Filter Topology

theorem mobius_floor_envelope_bound
    {A B μ V s Ds e ed : ℝ → ℝ} {ℓ T : ℝ}
    (hAc : ContinuousOn A (Icc 0 1)) (hBc : Continuous B) (hμc : Continuous μ)
    (hVc : Continuous V) (hsc : Continuous s)
    (hB : ∀ c ∈ Ico (0 : ℝ) 1, 0 < B c) (hℓ : 0 < ℓ)
    (hA : ∀ c ∈ Ico (0 : ℝ) 1, 0 ≤ A c)
    (hs : ∀ c ∈ Ico (0 : ℝ) 1, HasDerivAt s (Ds c) c)
    (heq : ∀ c ∈ Ico (0 : ℝ) 1, A c * Ds c = B c * (s c - μ c))
    (hfl : ∀ c ∈ Ico (0 : ℝ) 1, ℓ * B c ≤ Ds c)
    (hV : IsViscositySupersolution (floorHamiltonian ℓ A B μ) T (fun _ c ↦ V c))
    (hV1 : V 1 = μ 1) (hs1 : s 1 = μ 1)
    (hec : ContinuousOn e (Icc 0 T))
    (hed : ∀ t ∈ Ioc (0 : ℝ) T, HasDerivAt e (ed t) t)
    (he0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ e t)
    (hdamp : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico (0 : ℝ) 1,
      e t ≤ max (V c - s c) (s c - μ c) → -(ed t) * Ds c ≤ B c * e t)
    {β : ℝ → ℝ → ℝ}
    (hβc : ContinuousOn (fun q : ℝ × ℝ ↦ β q.1 q.2) (parabolicBox T))
    (hsol : IsViscositySolution (floorHamiltonian ℓ A B μ) T β)
    (hβ1 : ∀ t ∈ Icc (0 : ℝ) T, β t 1 = μ 1)
    (hβ0 : ∀ c ∈ Icc (0 : ℝ) 1, μ c ≤ β 0 c ∧ β 0 c ≤ V c)
    (herr0 : ∀ c ∈ Icc (0 : ℝ) 1, |β 0 c - s c| ≤ e 0) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ c ∈ Icc (0 : ℝ) 1,
      |β t c - s c| ≤ e t :=
  OptimizationDynamics.TransportDamping.uniform_error_le_of_decay_envelope
    hAc hBc hμc hVc hsc hB hℓ hA hs heq hfl hV hV1 hs1 hec hed he0 hdamp hβc hsol hβ1 hβ0 herr0

end MobiusPricingGames.Foundations
