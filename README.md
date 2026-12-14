# Möbius Pricing Games in Lean 4

This repository formalizes *Last-Iterate Convergence of Payoff-Gradient Learning in Möbius Pricing Games*
by Martin Bichler, Philip Hierhager, and Jan-Sebastian Höhener. [arXiv preprint](https://arxiv.org/abs/2611.28897v1)

The development follows the payoff-gradient dynamics of a common, type-dependent strategy.
It proves convergence to the stationary profile from every feasible initial strategy, including
pooled profiles, and establishes when that limit is a Bayes–Nash equilibrium. The grid analysis
covers deterministic errors and stochastic gradients.

## Formalized results

| Result | Lean declarations |
| --- | --- |
| Möbius membership | [`isMobiusPricingGame_iff`](https://github.com/phierhager/OptimizationDynamics/blob/v0.1.0/OptimizationDynamics/Game/MobiusPricing/PayoffField.lean) |
| Minty failure and loss of spatial differentiability | [`minty_failure`](MobiusPricingGames/Model/Obstructions/Minty.lean), [`paper_blowup_smooth_to_nondifferentiable`](MobiusPricingGames/Model/Obstructions/SpatialBlowup.lean) |
| Theorem 1(i), viscosity well-posedness | [`PricingGame.metric_wellposed`](MobiusPricingGames/Convergence/Mirror/Theorem.lean) |
| Theorem 1(ii), last-iterate convergence and rates | [`IsMetricSolution.last_iterate_convergence`](https://github.com/phierhager/OptimizationDynamics/blob/v0.1.0/OptimizationDynamics/Convergence/Game/MobiusPricing/LastIterate.lean), [`IsMetricSolution.supError_power`](https://github.com/phierhager/OptimizationDynamics/blob/v0.1.0/OptimizationDynamics/Dynamics/MobiusPricing/SupError.lean) |
| Theorem 1(iii), sharp rates | [`AuctionHyp.lower_bound_two`](MobiusPricingGames/Equilibrium/Auction/Basic.lean), [`familyGame_lower`](MobiusPricingGames/Convergence/Rates/Power.lean) |
| Theorem 2, equilibrium | [`PricingGame.bne_eq_rest`](https://github.com/phierhager/OptimizationDynamics/blob/v0.1.0/OptimizationDynamics/Dynamics/MobiusPricing/Stationary.lean), [`AllocationData.existsUnique_bne_of_tie`](https://github.com/phierhager/OptimizationDynamics/blob/v0.1.0/OptimizationDynamics/Game/MobiusPricing/Allocation/Ties.lean), [`nonlinear_isSymmetricBNE_iff`](MobiusPricingGames/Equilibrium/Nonlinear.lean) |
| Corollary 1, first-price selling auctions | [`selling_equilibrium_isBayesNash`](MobiusPricingGames/Model/Members/Basic.lean), [`AuctionHyp.sellingEq_formula`](MobiusPricingGames/Equilibrium/Auction/Value.lean) |
| Theorems 3–4, grid rates and continuum approximation | [`gridIterM_rate_rpow`](MobiusPricingGames/Grid/Mirror/Learning.lean), [`PricingGame.metric_grid_converges`](MobiusPricingGames/Grid/Mirror/Limit.lean), [`PricingGame.metric_scheme_converges_lowerEnv`](MobiusPricingGames/Grid/NonmonotoneData.lean) |
| Theorem 5, stochastic gradients | [`ae_gridIterVM_tendsto`](MobiusPricingGames/Grid/Mirror/StochasticMartingale.lean), [`gridIterM_highProb_of_det`](MobiusPricingGames/Grid/Mirror/StochasticHighProb.lean) |
| Corollaries 2–3, learning the equilibrium and round complexity | [`PricingGame.metric_grid_learning`](MobiusPricingGames/Grid/Mirror/Learning.lean), [`fpa_rounds`](MobiusPricingGames/Grid/Rounds/Auction.lean) |

## Build and explore

Install [Elan](https://github.com/leanprover/elan), then run these commands from the repository root.
The project uses Lean 4.34.1 and OptimizationDynamics `v0.1.0`, with the Mathlib revision
recorded in the Lake manifest.

```sh
lake exe cache get
lake build --wfail
python3 scripts/check_axioms.py
```

Start with `import MobiusPricingGames` to explore the full development in Lean.
The axiom audit verifies that the declarations in [Audit.lean](Audit.lean) depend only on
`propext`, `Classical.choice`, and `Quot.sound`.

The numerical scripts reproduce the six data tables used in the paper’s figures.
[Figure reproduction instructions](figures/README.md)

The code is licensed under Apache 2.0. [License](LICENSE)
