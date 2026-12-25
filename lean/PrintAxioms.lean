-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import RegistrySolution

#check @SimplexGauge.setup_normalized
#print axioms SimplexGauge.setup_normalized
#check @SimplexGauge.setup_projection
#print axioms SimplexGauge.setup_projection
#check @SimplexGauge.thm_2_1_phi_bijective
#print axioms SimplexGauge.thm_2_1_phi_bijective
#check @SimplexGauge.thm_2_1_identity
#print axioms SimplexGauge.thm_2_1_identity
#check @SimplexGauge.thm_2_1_normalized
#print axioms SimplexGauge.thm_2_1_normalized
#check @SimplexGauge.thm_2_1_equilibrium_map
#print axioms SimplexGauge.thm_2_1_equilibrium_map
#check @SimplexGauge.thm_2_1_bijection_iff
#print axioms SimplexGauge.thm_2_1_bijection_iff
#check @SimplexGauge.thm_2_2_1_positive
#print axioms SimplexGauge.thm_2_2_1_positive
#check @SimplexGauge.thm_2_2_1_admissible
#print axioms SimplexGauge.thm_2_2_1_admissible
#check @SimplexGauge.thm_2_2_1_global_stability
#print axioms SimplexGauge.thm_2_2_1_global_stability
#check @SimplexGauge.thm_2_2_2_twins
#print axioms SimplexGauge.thm_2_2_2_twins
#check @SimplexGauge.thm_2_2_3_lmi_cone
#print axioms SimplexGauge.thm_2_2_3_lmi_cone
#check @SimplexGauge.thm_2_3_1_converse
#print axioms SimplexGauge.thm_2_3_1_converse
#check @SimplexGauge.thm_2_3_unique
#print axioms SimplexGauge.thm_2_3_unique
#check @SimplexGauge.thm_2_3_2a_sign
#print axioms SimplexGauge.thm_2_3_2a_sign
#check @SimplexGauge.thm_2_3_2b_even
#print axioms SimplexGauge.thm_2_3_2b_even
#check @SimplexGauge.rem_2_4_rank_one
#print axioms SimplexGauge.rem_2_4_rank_one
#check @SimplexGauge.rem_2_4_odd_example
#print axioms SimplexGauge.rem_2_4_odd_example
#check @SimplexGauge.sec2_rational_check_n6
#print axioms SimplexGauge.sec2_rational_check_n6
#check @SimplexGauge.thm_3_1_ray
#print axioms SimplexGauge.thm_3_1_ray
#check @SimplexGauge.thm_3_1_1_right
#print axioms SimplexGauge.thm_3_1_1_right
#check @SimplexGauge.thm_3_1_1_two_sided
#print axioms SimplexGauge.thm_3_1_1_two_sided
#check @SimplexGauge.thm_3_1_singular_example
#print axioms SimplexGauge.thm_3_1_singular_example
#check @SimplexGauge.thm_3_1_2_competitive
#print axioms SimplexGauge.thm_3_1_2_competitive
#check @SimplexGauge.thm_3_1_noflip_example
#print axioms SimplexGauge.thm_3_1_noflip_example
#check @SimplexGauge.thm_3_1_singleton_example
#print axioms SimplexGauge.thm_3_1_singleton_example
#check @SimplexGauge.thm_3_2_spikein_measurement
#print axioms SimplexGauge.thm_3_2_spikein_measurement
#check @SimplexGauge.thm_3_2_1_calibration
#print axioms SimplexGauge.thm_3_2_1_calibration
#check @SimplexGauge.thm_3_2_1_rates
#print axioms SimplexGauge.thm_3_2_1_rates
#check @SimplexGauge.thm_3_2_2_rank
#print axioms SimplexGauge.thm_3_2_2_rank
#check @SimplexGauge.thm_3_2_2_sign_ambiguity
#print axioms SimplexGauge.thm_3_2_2_sign_ambiguity
#check @SimplexGauge.thm_3_2_2_comp_example
#print axioms SimplexGauge.thm_3_2_2_comp_example
#check @SimplexGauge.thm_3_2_3_worst_case
#print axioms SimplexGauge.thm_3_2_3_worst_case
#check @SimplexGauge.thm_3_2_3_gauss_markov
#print axioms SimplexGauge.thm_3_2_3_gauss_markov
#check @SimplexGauge.thm_3_2_3_entrywise
#print axioms SimplexGauge.thm_3_2_3_entrywise
#check @SimplexGauge.rem_3_3_obligate_sign
#print axioms SimplexGauge.rem_3_3_obligate_sign
#check @SimplexGauge.cor_3_4_maxvol
#print axioms SimplexGauge.cor_3_4_maxvol
#check @SimplexGauge.cor_3_4_ceiling
#print axioms SimplexGauge.cor_3_4_ceiling
#check @SimplexGauge.cor_3_4_bias_collapse
#print axioms SimplexGauge.cor_3_4_bias_collapse
#check @SimplexGauge.thm_4_1_residual
#print axioms SimplexGauge.thm_4_1_residual
#check @SimplexGauge.thm_4_1_diagonal
#print axioms SimplexGauge.thm_4_1_diagonal
#check @SimplexGauge.thm_4_1_generic
#print axioms SimplexGauge.thm_4_1_generic
#check @SimplexGauge.thm_4_2_1_invariance
#print axioms SimplexGauge.thm_4_2_1_invariance
#check @SimplexGauge.thm_4_2_2_prediction
#print axioms SimplexGauge.thm_4_2_2_prediction
#check @SimplexGauge.thm_4_2_3_signs
#print axioms SimplexGauge.thm_4_2_3_signs
#check @SimplexGauge.contrastAdjoint_spec
#print axioms SimplexGauge.contrastAdjoint_spec
#check @SimplexGauge.thm_4_3_certificate
#print axioms SimplexGauge.thm_4_3_certificate
#check @SimplexGauge.thm_4_3_feasible
#print axioms SimplexGauge.thm_4_3_feasible
#check @SimplexGauge.thm_4_3_strong_duality
#print axioms SimplexGauge.thm_4_3_strong_duality
#check @SimplexGauge.thm_4_3_holder_margin
#print axioms SimplexGauge.thm_4_3_holder_margin
#check @SimplexGauge.thm_4_3_cmd_independence
#print axioms SimplexGauge.thm_4_3_cmd_independence
#check @SimplexGauge.thm_4_3_box_not_invariant
#print axioms SimplexGauge.thm_4_3_box_not_invariant
#check @SimplexGauge.thm_4_4_1_rayleigh
#print axioms SimplexGauge.thm_4_4_1_rayleigh
