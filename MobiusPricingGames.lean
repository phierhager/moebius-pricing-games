/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
-- Section 2: Möbius pricing games
import MobiusPricingGames.Model.Assumptions.NonpositiveDamping
import MobiusPricingGames.Model.Assumptions.ReservePrice
import MobiusPricingGames.Model.Basic
import MobiusPricingGames.Model.Game
import MobiusPricingGames.Model.Members.Allocation
import MobiusPricingGames.Model.Members.Basic
import MobiusPricingGames.Model.Members.EconomicExamples
import MobiusPricingGames.Model.Members.Growth
import MobiusPricingGames.Model.Members.Nonlinear
import MobiusPricingGames.Model.Members.Remarks
import MobiusPricingGames.Model.Membership.Characterization
import MobiusPricingGames.Model.Membership.CutoffLeibniz
import MobiusPricingGames.Model.Membership.Economic
import MobiusPricingGames.Model.Membership.EconomicData
import MobiusPricingGames.Model.Membership.Test
import MobiusPricingGames.Model.MirrorMap.Defs
import MobiusPricingGames.Model.MirrorMap.Examples
import MobiusPricingGames.Model.MirrorMap.MirrorDescent
import MobiusPricingGames.Model.Obstructions.Blowup
import MobiusPricingGames.Model.Obstructions.SpatialBlowup
import MobiusPricingGames.Model.Obstructions.Minty

-- Section 3 and Appendix B: global convergence
import MobiusPricingGames.Convergence.Barrier
import MobiusPricingGames.Convergence.Existence
import MobiusPricingGames.Convergence.Lyapunov
import MobiusPricingGames.Convergence.MainTheorem
import MobiusPricingGames.Convergence.Mirror.Comparison
import MobiusPricingGames.Convergence.Mirror.Main
import MobiusPricingGames.Convergence.Mirror.Theorem
import MobiusPricingGames.Convergence.Mirror.Tools
import MobiusPricingGames.Convergence.PooledDuopoly.Bounds
import MobiusPricingGames.Convergence.PooledDuopoly.Solution
import MobiusPricingGames.Convergence.Rates.Envelope
import MobiusPricingGames.Convergence.Rates.Power
import MobiusPricingGames.Convergence.Rates.RealPower
import MobiusPricingGames.Convergence.Rates.SharpFamily
import MobiusPricingGames.Convergence.Regularization
import MobiusPricingGames.Convergence.RestPoint.Basic
import MobiusPricingGames.Convergence.RestPoint.Continuity
import MobiusPricingGames.Convergence.RestPoint.Limit
import MobiusPricingGames.Convergence.Singular.Comparison
import MobiusPricingGames.Convergence.Singular.Defs
import MobiusPricingGames.Convergence.Singular.Solution
import MobiusPricingGames.Convergence.Solution
import MobiusPricingGames.Convergence.StrictLyapunov

-- Section 4 and Appendix C: the limit is the equilibrium
import MobiusPricingGames.Equilibrium.Affiliated
import MobiusPricingGames.Equilibrium.Allocation.Basic
import MobiusPricingGames.Equilibrium.Allocation.Integrable
import MobiusPricingGames.Equilibrium.Allocation.Unique
import MobiusPricingGames.Equilibrium.Approximate.Basic
import MobiusPricingGames.Equilibrium.Approximate.General
import MobiusPricingGames.Equilibrium.Auction.Basic
import MobiusPricingGames.Equilibrium.Auction.Slope
import MobiusPricingGames.Equilibrium.Auction.Value
import MobiusPricingGames.Equilibrium.Interdependent
import MobiusPricingGames.Equilibrium.Nonlinear
import MobiusPricingGames.Equilibrium.Selection
import MobiusPricingGames.Equilibrium.Threshold
import MobiusPricingGames.Equilibrium.TieBreaking

-- Section 5 and Appendix D: learning on a grid
import MobiusPricingGames.Grid.Algorithm
import MobiusPricingGames.Grid.Consistency
import MobiusPricingGames.Grid.DensityJumps.GeneralDamping
import MobiusPricingGames.Grid.DensityJumps.TypeChange
import MobiusPricingGames.Grid.Euclidean.Limit
import MobiusPricingGames.Grid.Euclidean.LimitConsistency
import MobiusPricingGames.Grid.Euclidean.Stochastic
import MobiusPricingGames.Grid.Euclidean.StochasticMartingale
import MobiusPricingGames.Grid.Euclidean.UniformGrid
import MobiusPricingGames.Grid.Interpretation
import MobiusPricingGames.Grid.Mirror.Learning
import MobiusPricingGames.Grid.Mirror.Limit
import MobiusPricingGames.Grid.Mirror.LimitConsistency
import MobiusPricingGames.Grid.Mirror.LimitRelaxed
import MobiusPricingGames.Grid.Mirror.Monotone
import MobiusPricingGames.Grid.Mirror.Stochastic
import MobiusPricingGames.Grid.Mirror.StochasticHighProb
import MobiusPricingGames.Grid.Mirror.StochasticMartingale
import MobiusPricingGames.Grid.NonmonotoneData
import MobiusPricingGames.Grid.NonmonotoneExample
import MobiusPricingGames.Grid.Rounds.Auction
import MobiusPricingGames.Grid.Rounds.AuctionGrid
import MobiusPricingGames.Grid.Rounds.Standard
import MobiusPricingGames.Grid.Rounds.StandardAuction
import MobiusPricingGames.Grid.Rounds.StandardGame
import MobiusPricingGames.Grid.Safeguards
import MobiusPricingGames.Grid.Scope
