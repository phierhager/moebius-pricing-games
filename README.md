# Möbius Pricing Games in Lean 4

This repository formalizes *Global Last-Iterate Convergence of Symmetric Gradient Play in
Möbius Pricing Games* by Martin Bichler, Philip Hierhager, and Jan-Sebastian Höhener.
[Preprint](https://arxiv.org/abs/2611.28897)

## Build and audit

Install [Elan](https://github.com/leanprover/elan) and run these commands from the repository root.

```sh
lake exe cache get
lake build
python3 scripts/check_axioms.py
```

Release `v0.2.0` uses Lean 4.34.1 and OptimizationDynamics commit
`519862cf7c87`, pinned exactly in `lake-manifest.json`. The axiom audit checks
303 declarations using `propext`, `Classical.choice`, and `Quot.sound` as its allowed axioms.

## Reusable library results

The Lp integral pairing, Bregman calculus and descent theorem, endpoint-duality
obstruction, and coefficient-level local weighted Minty construction live in
[OptimizationDynamics](https://github.com/phierhager/OptimizationDynamics/tree/519862cf7c871031d3bf812d7d06c5a50321f453).
The companion keeps compatibility imports and the auction specialization. The
finite-population model and its full convergence theorem remain here.

## Library layout

Import `MobiusPricingGames` for the whole development. The finite-population results are
available through `import MobiusPricingGames.FinitePopulation`.

| Modules | Contents |
| --- | --- |
| `Model` | Pricing games, payoff gradients, learning metrics, and the Minty and regularity obstructions |
| `Convergence` | Stationary profiles, viscosity solutions, and last-iterate rates |
| `Equilibrium` | Bayes–Nash equilibria, deviations, and auction specializations |
| `Grid` | Deterministic and stochastic grid learning and its continuum approximation |
| `FinitePopulation` | Random matching, payoff-comparison learning, finite deviations, and the uniform step-profile limit |
| `Foundations` | Supporting arguments and specializations used in the proofs |

The six tables for the paper's figures can be regenerated from the simulation code.
[Figure reproduction](figures/README.md)

## Main results

| Manuscript result | Lean statements |
| --- | --- |
| Membership | `OptimizationDynamics.Game.MobiusPricing.isMobiusPricingGame_iff` |
| Weighted Minty and Bregman descent | `OptimizationDynamics.weightedMinty_bregman_descent` |
| Weighted Minty failure | `MobiusPricingGames.AuctionHyp.local_weighted_minty_failure`, `OptimizationDynamics.Game.MobiusPricing.LocalWeightedMintyWitness.positive_lp_pairing` |
| Loss of spatial differentiability | `MobiusPricingGames.paper_blowup_smooth_to_nondifferentiable` |
| Theorem 1, stationary point | `OptimizationDynamics.Game.MobiusPricing.PricingGame.rest_is_stationary`, `MobiusPricingGames.PricingGame.restPoint_unique` |
| Theorem 1(i), well-posedness | `MobiusPricingGames.PricingGame.metric_wellposed` |
| Theorem 1(ii), Lyapunov decay and rates | `OptimizationDynamics.Game.MobiusPricing.PricingGame.IsMetricSolution.strict_lyapunov`, `OptimizationDynamics.Game.MobiusPricing.PricingGame.IsMetricSolution.last_iterate_convergence`, `OptimizationDynamics.Game.MobiusPricing.PricingGame.IsMetricSolution.supError_dini`, `OptimizationDynamics.Game.MobiusPricing.PricingGame.IsMetricSolution.supError_power` |
| Theorem 1(iii), sharpness | `MobiusPricingGames.AuctionHyp.lower_bound_two`, `MobiusPricingGames.familyGame_lower`, `MobiusPricingGames.no_uniform_power_rate` |
| Theorem 2(a), regular equilibrium | `OptimizationDynamics.Game.MobiusPricing.PricingGame.bne_eq_rest` |
| Theorem 2(b), allocation equilibria and deviation bounds | `OptimizationDynamics.Game.MobiusPricing.AllocationData.allocationPayoff_le`, `OptimizationDynamics.Game.MobiusPricing.AllocationData.existsUnique_bne_of_tie`, `OptimizationDynamics.Game.MobiusPricing.AllocationData.approxEquilibrium` |
| Corollary 1, interdependent and affiliated costs | `MobiusPricingGames.threshold_isSymmetricBNE`, `MobiusPricingGames.affiliated_isSymmetricBNE` |
| Equilibrium threshold in the nonlinear game | `MobiusPricingGames.nonlinear_isSymmetricBNE_iff` |
| Local equilibrium robustness | `MobiusPricingGames.interim_tieRule_approxBNE`, `MobiusPricingGames.interim_tieRule_strictGain` |
| Corollary 2, selling equilibrium | `MobiusPricingGames.selling_equilibrium_isBayesNash`, `MobiusPricingGames.AuctionHyp.sellingEq_formula` |
| Corollary 2, rates and deviations | `MobiusPricingGames.AuctionHyp.upper_bound_two`, `MobiusPricingGames.AuctionHyp.upper_bound_many`, `MobiusPricingGames.AuctionHyp.approxEquilibrium` |
| Theorem 3(a), grid stationary point and floor | `MobiusPricingGames.gridRestM_unique`, `MobiusPricingGames.gridRestP_floor_gap`, `MobiusPricingGames.gridRestP_eq_unfloored_of_sorted_topZero`, `MobiusPricingGames.gridIterP_eq_gridIterPlain_topZero` |
| Theorem 3(b), grid rates | `MobiusPricingGames.gridIterM_cutoff_envelope`, `MobiusPricingGames.gridIterM_rate_linear`, `MobiusPricingGames.gridIterM_rate_rpow` |
| Theorem 3(c), stationary grid consistency | `MobiusPricingGames.PricingGame.gridRest_consistency` |
| Theorem 4, continuum approximation | `MobiusPricingGames.PricingGame.metric_grid_converges` |
| Theorem 5(a)–(b), pathwise and almost-sure convergence | `MobiusPricingGames.gridIterVM_tendsto`, `MobiusPricingGames.ae_gridIterVM_tendsto` |
| Theorem 5(c), high-probability bounds | `MobiusPricingGames.gridIterM_highProb_of_det`, `MobiusPricingGames.gridIterM_rate_linear_highProb`, `MobiusPricingGames.gridIterM_rate_rpow_highProb` |
| Theorem 6, finite random matching | `MobiusPricingGames.FinitePopulation.randomMatching_convergence` |
| Corollary 3, step profiles and the continuum limit | `MobiusPricingGames.FinitePopulation.stepProfile_error_le`, `MobiusPricingGames.FinitePopulation.stationaryStepProfile_tendstoUniformlyOn` |
