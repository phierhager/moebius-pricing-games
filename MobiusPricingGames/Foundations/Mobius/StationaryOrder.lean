/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.Mobius.ContinuousStationary

/-!
# Stationary uniqueness and order without a slope-cone certificate

The terminal equation and the order properties of its averaging operator are shared with
OptimizationDynamics.
-/

namespace MobiusPricingGames.Foundations

abbrev MobiusStationaryODE := OptimizationDynamics.TransportDamping.IsTerminalStationaryProfile

alias MobiusStationaryODE.unique := OptimizationDynamics.TransportDamping.IsTerminalStationaryProfile.unique
alias mobiusAverage_add_const := OptimizationDynamics.TransportDamping.stationaryAverage_add_const
alias mobiusAverage_mono := OptimizationDynamics.TransportDamping.stationaryAverage_mono
alias mobiusAverage_stability := OptimizationDynamics.TransportDamping.stationaryAverage_stability

end MobiusPricingGames.Foundations
