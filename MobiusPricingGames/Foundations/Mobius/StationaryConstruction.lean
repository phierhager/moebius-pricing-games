/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import OptimizationDynamics.Dynamics.TransportDamping.StationaryAverage
import Mathlib

/-!
# Integrating factor for the stationary strategy

The manuscript notation `mobiusWeight` denotes the integrating factor for the terminal
stationary equation. Its properties are shared with OptimizationDynamics.
-/

namespace MobiusPricingGames.Foundations

noncomputable abbrev mobiusWeight := OptimizationDynamics.TransportDamping.integratingFactor

alias mobiusWeight_nonneg := OptimizationDynamics.TransportDamping.integratingFactor_nonneg
alias mobiusWeight_pos := OptimizationDynamics.TransportDamping.integratingFactor_pos
alias mobiusWeight_one := OptimizationDynamics.TransportDamping.integratingFactor_one
alias mobiusWeight_hasDerivAt := OptimizationDynamics.TransportDamping.integratingFactor_hasDerivAt
alias mobiusWeight_antitoneOn := OptimizationDynamics.TransportDamping.integratingFactor_antitoneOn
alias mobiusWeight_continuousOn := OptimizationDynamics.TransportDamping.integratingFactor_continuousOn

end MobiusPricingGames.Foundations
