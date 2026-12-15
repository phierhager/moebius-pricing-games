/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import MobiusPricingGames

/-!
# Axiom audit

Declarations cited in the MOR manuscript, grouped by result. Run
`python3 scripts/check_axioms.py` to check that each dependency list is a subset of
`propext`, `Classical.choice`, and `Quot.sound`.
The numbered comments refer to the December 7 manuscript, as explained in the
companion README. The grid-learning, scheme-convergence, and stochastic results
are Theorems 4–6 in the December 8 revision.
-/

-- Definition 2.1, Proposition 2.2
#print axioms OptimizationDynamics.Game.MobiusPricing.IsMobiusPricingGame
#print axioms OptimizationDynamics.Game.MobiusPricing.interimPayoff
#print axioms OptimizationDynamics.Game.MobiusPricing.interimPayoff_hasDerivAt
#print axioms OptimizationDynamics.Game.MobiusPricing.isMobiusPricingGame_iff
#print axioms OptimizationDynamics.Game.MobiusPricing.isMobiusPricingGame_iff_affine

-- Proposition 2.3, Table 1
#print axioms MobiusPricingGames.firstPrice_isMobius
#print axioms MobiusPricingGames.firstPrice_coefficients
#print axioms MobiusPricingGames.costSharing_isMobius
#print axioms MobiusPricingGames.costSharing_coefficients
#print axioms MobiusPricingGames.adValorem_isMobius
#print axioms MobiusPricingGames.adValorem_coefficients
#print axioms MobiusPricingGames.interdependent_isMobius
#print axioms MobiusPricingGames.interdependent_coefficients
#print axioms MobiusPricingGames.nonlinearWinning_isMobius
#print axioms MobiusPricingGames.nonlinearWinning_coefficients
#print axioms OptimizationDynamics.Game.MobiusPricing.allocationPayoff_isMobius
#print axioms MobiusPricingGames.firstPriceAlloc_data
#print axioms MobiusPricingGames.payAsBidQ
#print axioms MobiusPricingGames.payAsBidQ_hasDerivAt
#print axioms MobiusPricingGames.payAsBid_data
#print axioms MobiusPricingGames.gfpQ
#print axioms MobiusPricingGames.gfp_data
#print axioms MobiusPricingGames.gfpq_zero_pos_iff
#print axioms MobiusPricingGames.rivals_data
#print axioms MobiusPricingGames.platformFee_payoff_eq
#print axioms MobiusPricingGames.thresholdPayoff_isMobius
#print axioms MobiusPricingGames.affiliated_isMobius
#print axioms MobiusPricingGames.auctionGame_growth
#print axioms MobiusPricingGames.payAsBid_table_growth
#print axioms MobiusPricingGames.gfp_table_growth
#print axioms MobiusPricingGames.rivals_table_growth_min
#print axioms MobiusPricingGames.platformFee_table_growth
#print axioms MobiusPricingGames.costSharing_table_growth
#print axioms MobiusPricingGames.nonlinear_table_growth
#print axioms MobiusPricingGames.power_class_of_lipschitz_gap
#print axioms MobiusPricingGames.tailMass_ge
#print axioms MobiusPricingGames.PricingGame.affiliated_A_ge

-- Proposition A.1
#print axioms MobiusPricingGames.elasticDemand_const
#print axioms MobiusPricingGames.riskAversion_B_eq_zero
#print axioms MobiusPricingGames.allPay_B_eq_zero

-- Assumption 1
#print axioms MobiusPricingGames.PricingGame
#print axioms MobiusPricingGames.PricingGame.A_one_nonneg

-- Remark 2.4
#print axioms MobiusPricingGames.Foundations.mobius_no_bounded_flow_of_nonpositive_damping
#print axioms MobiusPricingGames.top_path_const
#print axioms MobiusPricingGames.auctionGame_B_one
#print axioms MobiusPricingGames.reserveGame
#print axioms MobiusPricingGames.reserveGame_cap
#print axioms MobiusPricingGames.reserveGame_A_one_pos
#print axioms MobiusPricingGames.reservePayoff
#print axioms MobiusPricingGames.reserve_isMobius

-- Remark 5.1
#print axioms MobiusPricingGames.NormalizationData.game
#print axioms MobiusPricingGames.NormalizationData.field_eq
#print axioms MobiusPricingGames.NormalizationData.rest_eq
#print axioms MobiusPricingGames.payAsBid_normalizationData
#print axioms MobiusPricingGames.GeneralDamping
#print axioms MobiusPricingGames.GeneralDamping.separableMetric
#print axioms MobiusPricingGames.GeneralDamping.wellposed
#print axioms MobiusPricingGames.GeneralDamping.IsSolution.restart
#print axioms MobiusPricingGames.GeneralDamping.IsSolution.converges
#print axioms MobiusPricingGames.GeneralDamping.IsSolution.power_rate
#print axioms MobiusPricingGames.GeneralDamping.gridIterM_eq
#print axioms MobiusPricingGames.GeneralDamping.scheme_converges
#print axioms MobiusPricingGames.PricingGame.generalDamping_solution_eq
#print axioms MobiusPricingGames.PricingGame.generalDamping_rest_eq
#print axioms MobiusPricingGames.AllocationDataGen.allocationPayoff_le
#print axioms MobiusPricingGames.GenCostDensity.firstPrice_isSymmetricBNE

-- Assumption 2
#print axioms MobiusPricingGames.feasibleRegion
#print axioms MobiusPricingGames.SeparableMetric
#print axioms MobiusPricingGames.PricingGame.isCompact_feasibleRegion
#print axioms MobiusPricingGames.PricingGame.exists_metric_bounds
#print axioms MobiusPricingGames.separableMetric_one
#print axioms MobiusPricingGames.separableMetric_of_monotone
#print axioms MobiusPricingGames.separableMetric_typeOnly
#print axioms MobiusPricingGames.separableMetric_shiftedEntropy
#print axioms MobiusPricingGames.shiftedEntropy_deriv2
#print axioms MobiusPricingGames.Foundations.mirror_iff_metric

-- Weighted Minty and Bregman descent
#print axioms OptimizationDynamics.mintyIntegralMap
#print axioms OptimizationDynamics.mintyIntegralMap_apply
#print axioms OptimizationDynamics.minty_density_sigmaFinite
#print axioms OptimizationDynamics.WeightedMinty
#print axioms OptimizationDynamics.StrictWeightedMinty
#print axioms OptimizationDynamics.StrictWeightedMinty.weightedMinty
#print axioms OptimizationDynamics.mintyIntegralMap_top_not_surjective_gaussian
#print axioms OptimizationDynamics.typewise_minty_density_deriv
#print axioms OptimizationDynamics.mintyIntegralMap_hasDerivAt_of_ae_remainder
#print axioms OptimizationDynamics.bregmanDivergence
#print axioms OptimizationDynamics.bregman_nonneg_and_eq_zero
#print axioms OptimizationDynamics.bregman_hasDerivAt
#print axioms OptimizationDynamics.weightedMinty_bregman_descent

-- Local weighted Minty failure
#print axioms OptimizationDynamics.Game.MobiusPricing.LocalWeightedMintyWitness
#print axioms MobiusPricingGames.AuctionHyp.local_weighted_minty_failure
#print axioms OptimizationDynamics.Game.MobiusPricing.LocalWeightedMintyWitness.positive_lp_pairing

-- Breakdown of classical solutions
#print axioms MobiusPricingGames.paperBlowupDatum_spec
#print axioms MobiusPricingGames.paperBlowupDatum_deriv_bounds
#print axioms MobiusPricingGames.paper_blowup_smooth_to_nondifferentiable
#print axioms MobiusPricingGames.paper_blowup_spatial_nondifferentiable
#print axioms MobiusPricingGames.paper_blowup_c1_example

-- Definition 3.1
#print axioms OptimizationDynamics.TransportDamping.singularH
#print axioms MobiusPricingGames.IsMetricSub
#print axioms MobiusPricingGames.IsMetricSuper
#print axioms MobiusPricingGames.IsMetricSolution
#print axioms MobiusPricingGames.PricingGame.IsMetricSolution
#print axioms OptimizationDynamics.Game.MobiusPricing.isMetricSub_of_classical
#print axioms OptimizationDynamics.Game.MobiusPricing.isMetricSuper_of_classical
#print axioms OptimizationDynamics.Game.MobiusPricing.isMetricSolution_of_classical

-- Theorem 1, rest point
#print axioms MobiusPricingGames.PricingGame.rest_isRestPoint
#print axioms MobiusPricingGames.PricingGame.restPoint_unique
#print axioms MobiusPricingGames.PricingGame.rest_bounds
#print axioms MobiusPricingGames.PricingGame.rest_monotoneOn

-- Theorem 1(i)
#print axioms MobiusPricingGames.PricingGame.metric_wellposed
#print axioms MobiusPricingGames.PricingGame.exists_metricSolution
#print axioms MobiusPricingGames.PricingGame.IsMetricSolution.unique
#print axioms OptimizationDynamics.Game.MobiusPricing.PricingGame.IsMetricSolution.monotone

-- Theorem 1(ii)
#print axioms OptimizationDynamics.Game.MobiusPricing.PricingGame.IsMetricSolution.supError_pos_iff
#print axioms OptimizationDynamics.Game.MobiusPricing.PricingGame.dissipationRate_mono
#print axioms MobiusPricingGames.PricingGame.IsMetricSolution.supError_dini_strict
#print axioms OptimizationDynamics.Game.MobiusPricing.PricingGame.IsMetricSolution.supError_dini_fraction
#print axioms OptimizationDynamics.Game.MobiusPricing.PricingGame.IsMetricSolution.envelope_from
#print axioms OptimizationDynamics.Game.MobiusPricing.PricingGame.IsMetricSolution.supError_antitone
#print axioms MobiusPricingGames.PricingGame.IsMetricSolution.converges
#print axioms OptimizationDynamics.Game.MobiusPricing.PricingGame.dissipationRate_pos
#print axioms OptimizationDynamics.Game.MobiusPricing.PricingGame.IsMetricSolution.supError_general
#print axioms OptimizationDynamics.Game.MobiusPricing.PricingGame.IsMetricSolution.supError_power_one
#print axioms OptimizationDynamics.Game.MobiusPricing.PricingGame.IsMetricSolution.supError_power_gt_one
#print axioms OptimizationDynamics.Game.MobiusPricing.PricingGame.IsMetricSolution.supError_dini

-- Theorem 1(iii)
#print axioms OptimizationDynamics.Game.MobiusPricing.familyGame
#print axioms MobiusPricingGames.familyGame_upper
#print axioms MobiusPricingGames.familyGame_lower
#print axioms MobiusPricingGames.lossCoordinate_family
#print axioms MobiusPricingGames.familyGame_no_faster_rate
#print axioms MobiusPricingGames.no_uniform_power_rate
#print axioms MobiusPricingGames.PricingGame.isMetricSolution_one_iff_isSolution
#print axioms MobiusPricingGames.AuctionHyp.lower_bound_two

-- Example 3.2
#print axioms MobiusPricingGames.duopolyGame
#print axioms MobiusPricingGames.pooledSol
#print axioms MobiusPricingGames.pooledSol_isSolution
#print axioms MobiusPricingGames.poolSlope_ge
#print axioms MobiusPricingGames.half_sub_poolSlope
#print axioms MobiusPricingGames.pooled_error_eq
#print axioms MobiusPricingGames.pooled_error_bounds

-- Theorem 2
#print axioms OptimizationDynamics.Game.MobiusPricing.IsSymmetricBNE
#print axioms OptimizationDynamics.Game.MobiusPricing.IsRegularStrategy
#print axioms MobiusPricingGames.PricingGame.bne_eq_rest
#print axioms OptimizationDynamics.Game.MobiusPricing.IsSymmetricBNE.rest_identity
#print axioms OptimizationDynamics.Game.MobiusPricing.eqOn_of_rest_identity
#print axioms OptimizationDynamics.Game.MobiusPricing.allocationPayoff
#print axioms OptimizationDynamics.Game.MobiusPricing.allocRest
#print axioms OptimizationDynamics.Game.MobiusPricing.AllocationData.allocationPayoff_le
#print axioms OptimizationDynamics.Game.MobiusPricing.AllocationData.allocRest_isSymmetricBNE
#print axioms MobiusPricingGames.AllocationDataGen.deviationPayoff_eq
#print axioms OptimizationDynamics.Game.MobiusPricing.eq_of_revealed
#print axioms OptimizationDynamics.Game.MobiusPricing.AllocationData.bne_eq_allocRest_of_strictMonoOn
#print axioms OptimizationDynamics.Game.MobiusPricing.AllocationData.bne_eq_allocRest_of_tie
#print axioms OptimizationDynamics.Game.MobiusPricing.AllocationData.existsUnique_bne_of_tie
#print axioms OptimizationDynamics.Game.MobiusPricing.impliedType_sub_le_lowerImplied
#print axioms OptimizationDynamics.Game.MobiusPricing.upperImplied_le_impliedType_add
#print axioms OptimizationDynamics.Game.MobiusPricing.AllocationData.approxEquilibrium
#print axioms MobiusPricingGames.threshold_isSymmetricBNE
#print axioms MobiusPricingGames.PricingGame.threshold_rest
#print axioms MobiusPricingGames.PricingGame.lt_rest_of_lt_cap
#print axioms MobiusPricingGames.PricingGame.rest_strictMonoOn_of_lt_cap
#print axioms MobiusPricingGames.PricingGame.threshold_rest_of_lt_cap
#print axioms MobiusPricingGames.affiliated_isSymmetricBNE
#print axioms MobiusPricingGames.PricingGame.affiliated_rest
#print axioms MobiusPricingGames.nonlinear_isSymmetricBNE_iff
#print axioms MobiusPricingGames.nonlinear_gap
#print axioms MobiusPricingGames.nonlinear_deviation
#print axioms MobiusPricingGames.nonlinearGame_rest
#print axioms MobiusPricingGames.nonlinear_not_bestResponse_unrestricted
#print axioms MobiusPricingGames.exists_isTieRule_of_interim
#print axioms MobiusPricingGames.tieRule_uniform
#print axioms MobiusPricingGames.interim_tieRule_uniform
#print axioms MobiusPricingGames.interim_tieRule_approxBNE
#print axioms MobiusPricingGames.interim_tieRule_strictGain
#print axioms MobiusPricingGames.convexTiePayoff
#print axioms MobiusPricingGames.lowerImplied_le_upperImplied
#print axioms MobiusPricingGames.convexTiePayoff_isInterimTieRule

-- Corollary 1
#print axioms MobiusPricingGames.auctionGame
#print axioms MobiusPricingGames.AuctionHyp.rest_eq
#print axioms MobiusPricingGames.AuctionHyp.bayesNash
#print axioms MobiusPricingGames.selling_equilibrium_isBayesNash
#print axioms MobiusPricingGames.AuctionHyp.sellingEq_formula
#print axioms MobiusPricingGames.AuctionHyp.allocationData
#print axioms MobiusPricingGames.AuctionHyp.upper_bound_two
#print axioms MobiusPricingGames.AuctionHyp.upper_bound_many
#print axioms MobiusPricingGames.AuctionHyp.approxEquilibrium
#print axioms MobiusPricingGames.AuctionHyp.solution_approxEquilibrium_two
#print axioms MobiusPricingGames.AuctionHyp.solution_approxEquilibrium_many
#print axioms MobiusPricingGames.AuctionHyp.lowerDatum_feasible
#print axioms MobiusPricingGames.AuctionHyp.lower_bound_two
#print axioms MobiusPricingGames.AuctionHyp.lower_bound_many
#print axioms MobiusPricingGames.auctionEq_slope_ge_sharp

-- Lemma B.1
#print axioms OptimizationDynamics.Game.MobiusPricing.subsolution_identity

-- Lemma B.2
#print axioms OptimizationDynamics.Game.MobiusPricing.restOf
#print axioms MobiusPricingGames.restOf_isRestPoint
#print axioms MobiusPricingGames.IsRestPoint.unique
#print axioms OptimizationDynamics.Game.MobiusPricing.restOf_bounds
#print axioms OptimizationDynamics.Game.MobiusPricing.restOf_monotoneOn

-- Lemma B.3
#print axioms MobiusPricingGames.metric_comparison
#print axioms MobiusPricingGames.PricingGame.metricComparison
#print axioms MobiusPricingGames.PricingGame.metric_comparison_principle

-- Lemma B.4
#print axioms OptimizationDynamics.Game.MobiusPricing.isMetricSub_of_classical
#print axioms OptimizationDynamics.Game.MobiusPricing.isMetricSuper_of_classical
#print axioms OptimizationDynamics.Game.MobiusPricing.isMetricSuper_min_cap
#print axioms OptimizationDynamics.Game.MobiusPricing.isMetricSub_max_anchor
#print axioms OptimizationDynamics.Game.MobiusPricing.PricingGame.rest_envelope_super
#print axioms OptimizationDynamics.Game.MobiusPricing.PricingGame.rest_envelope_sub

-- Lemma B.5
#print axioms OptimizationDynamics.Game.MobiusPricing.IsMetricSub.shift
#print axioms OptimizationDynamics.Game.MobiusPricing.IsMetricSuper.shift
#print axioms OptimizationDynamics.Game.MobiusPricing.PricingGame.IsMetricSolution.timeShift

-- Lemma B.6
#print axioms OptimizationDynamics.Game.MobiusPricing.IsMetricSub.monotoneOn
#print axioms OptimizationDynamics.Game.MobiusPricing.IsMetricSolution.monotoneOn

-- Lemma B.7
#print axioms OptimizationDynamics.Game.MobiusPricing.PricingGame.IsMetricSolution.lowerBarrier

-- Algorithm 1, (9), (10)
#print axioms MobiusPricingGames.gridField
#print axioms MobiusPricingGames.gridStepM
#print axioms MobiusPricingGames.gridIterM
#print axioms MobiusPricingGames.gridRestP
#print axioms MobiusPricingGames.standard_gridField_payoff
#print axioms MobiusPricingGames.MetricCFL
#print axioms MobiusPricingGames.metricCFL_one_iff
#print axioms MobiusPricingGames.metricCFL_exists_step

-- Lemma D.1
#print axioms MobiusPricingGames.metric_mono_core
#print axioms MobiusPricingGames.gridStepM_mono
#print axioms MobiusPricingGames.gridIterM_mem

-- Theorem 3
#print axioms MobiusPricingGames.gridStepM_eq_self_iff
#print axioms MobiusPricingGames.gridRestM_unique
#print axioms MobiusPricingGames.gridRestP_floor_gap
#print axioms MobiusPricingGames.topZero
#print axioms MobiusPricingGames.gridRestP_topZero
#print axioms MobiusPricingGames.gridIterP_topZero
#print axioms MobiusPricingGames.gridIterPlain_topZero
#print axioms MobiusPricingGames.gridRestP_sorted_topZero
#print axioms MobiusPricingGames.gridRestP_eq_unfloored_of_sorted_topZero
#print axioms MobiusPricingGames.gridIterP_floor_topZero
#print axioms MobiusPricingGames.gridIterP_eq_gridIterPlain_topZero
#print axioms MobiusPricingGames.gridRestP_floor_bias_of_top_pos
#print axioms MobiusPricingGames.gridIterM_one_mem
#print axioms MobiusPricingGames.gridIterM_envelope
#print axioms MobiusPricingGames.gridStepM_upper_barrier
#print axioms MobiusPricingGames.gridStepM_lower_barrier
#print axioms MobiusPricingGames.gridIterM_cutoff_envelope
#print axioms MobiusPricingGames.gridIterM_rate_linear
#print axioms MobiusPricingGames.gridIterM_rate_rpow
#print axioms MobiusPricingGames.PricingGame.gridRest_consistency

-- Proposition D.3
#print axioms MobiusPricingGames.Foundations.upwind_noise_leaves_ceiling
#print axioms MobiusPricingGames.Foundations.upwind_noise_leaves_floor
#print axioms MobiusPricingGames.gridStepM_frozen_cap
#print axioms MobiusPricingGames.gridStepM_frozen_anchor
#print axioms MobiusPricingGames.gridIterM_frozen_cap_not_tendsto
#print axioms MobiusPricingGames.gridIterM_frozen_anchor_not_tendsto

-- Corollary 2
#print axioms MobiusPricingGames.PricingGame.metric_grid_learning
#print axioms MobiusPricingGames.PricingGame.gridRestP_consistency
#print axioms MobiusPricingGames.PricingGame.metric_grid_learning_nonmonotone

-- Lemma D.2 and Theorem 4
#print axioms MobiusPricingGames.PricingGame.metric_grid_converges
#print axioms MobiusPricingGames.lowerEnv_greatest
#print axioms MobiusPricingGames.PricingGame.metric_scheme_converges
#print axioms MobiusPricingGames.PricingGame.mobiusPricing_grid_flow_tracking
#print axioms MobiusPricingGames.MetricGridSetting.relaxedUpper_initial_le
#print axioms MobiusPricingGames.MetricGridSetting.le_relaxedLower_initial
#print axioms MobiusPricingGames.PricingGame.metric_sub_limit
#print axioms MobiusPricingGames.PricingGame.metric_super_limit
#print axioms MobiusPricingGames.MetricGridSetting.relaxed_eq
#print axioms MobiusPricingGames.MetricGridSetting.converges
#print axioms MobiusPricingGames.PricingGame.feasible_lowerEnv
#print axioms MobiusPricingGames.gridIterM_le_suffix
#print axioms MobiusPricingGames.gridIterM_le_add
#print axioms MobiusPricingGames.PricingGame.metric_scheme_converges_lowerEnv

-- Nonmonotone procurement example
#print axioms MobiusPricingGames.foldedProcurementProfile_bounds
#print axioms MobiusPricingGames.foldedProcurementProfile_fiber
#print axioms MobiusPricingGames.foldedProcurementProfile_winProb
#print axioms MobiusPricingGames.foldedProcurementProfile_payoff_deriv
#print axioms MobiusPricingGames.foldedProcurementProfile_lowerEnv
#print axioms MobiusPricingGames.foldedProcurementProfile_quarter
#print axioms MobiusPricingGames.foldedProcurementProfile_initial_trace

-- Theorem 5
#print axioms MobiusPricingGames.gridIterVM_tendsto
#print axioms MobiusPricingGames.gridIterVM_tendsto_of_summable
#print axioms MobiusPricingGames.ae_gridIterVM_tendsto
#print axioms MobiusPricingGames.mobiusPricing_grid_almost_sure_convergence
#print axioms MobiusPricingGames.ae_noise_series_converges
#print axioms MobiusPricingGames.gridIterM_highProb_of_det
#print axioms MobiusPricingGames.gridIterM_rate_linear_highProb
#print axioms MobiusPricingGames.gridIterM_rate_rpow_highProb

-- Corollary 3
#print axioms MobiusPricingGames.aucGrid_sorted
#print axioms MobiusPricingGames.aucGrid_rest_eq_gridEq
#print axioms MobiusPricingGames.aucGrid_rest_accuracy
#print axioms MobiusPricingGames.aucGrid_lastIterate_two
#print axioms MobiusPricingGames.aucGrid_lastIterate_rpow
#print axioms MobiusPricingGames.fpa_rounds
#print axioms MobiusPricingGames.fpaRounds_le_two
#print axioms MobiusPricingGames.fpaRounds_le_of_three_le
#print axioms MobiusPricingGames.primitiveA_uniformCostGrid_sub_ge

-- Headline statements for the current manuscript and the finite random-matching proofs
#print axioms MobiusPricingGames.FinitePopulation.randomMatching_convergence
#print axioms MobiusPricingGames.FinitePopulation.stationaryStepProfile_tendstoUniformlyOn
#print axioms MobiusPricingGames.FinitePopulation.stepProfile_error_le
#print axioms OptimizationDynamics.Game.MobiusPricing.PricingGame.IsMetricSolution.last_iterate_convergence
#print axioms OptimizationDynamics.Game.MobiusPricing.PricingGame.IsMetricSolution.strict_lyapunov
#print axioms OptimizationDynamics.Game.MobiusPricing.PricingGame.IsMetricSolution.supError_power
#print axioms OptimizationDynamics.Game.MobiusPricing.PricingGame.bne_eq_rest
#print axioms OptimizationDynamics.Game.MobiusPricing.PricingGame.rest_is_stationary
#print axioms MobiusPricingGames.FinitePopulation.uniformMinimum_survival
#print axioms MobiusPricingGames.FinitePopulation.TieRule.payoff_right_limit
#print axioms MobiusPricingGames.FinitePopulation.continuumRest_eq_pricingRest
#print axioms MobiusPricingGames.FinitePopulation.uniform_one_draw_rest
#print axioms MobiusPricingGames.FinitePopulation.uniform_one_draw_continuum_rest
#print axioms MobiusPricingGames.FinitePopulation.uniform_one_draw_deviation_sharp
#print axioms MobiusPricingGames.FinitePopulation.rescaled_payoff_comparison_tendsto
