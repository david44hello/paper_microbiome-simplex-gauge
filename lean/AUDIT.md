# Kernel axiom audit

Lean reported dependencies for 53 distinct declarations in 53 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 9.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `SimplexGauge.contrastAdjoint_spec` | 57 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.cor_3_4_bias_collapse` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.cor_3_4_ceiling` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.cor_3_4_maxvol` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.rem_2_4_odd_example` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.rem_2_4_rank_one` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.rem_3_3_obligate_sign` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.sec2_rational_check_n6` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.setup_normalized` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.setup_projection` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_2_1_bijection_iff` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_2_1_equilibrium_map` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_2_1_identity` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_2_1_normalized` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_2_1_phi_bijective` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_2_2_1_admissible` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_2_2_1_global_stability` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_2_2_1_positive` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_2_2_2_twins` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_2_2_3_lmi_cone` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_2_3_1_converse` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_2_3_2a_sign` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_2_3_2b_even` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_2_3_unique` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_3_1_1_right` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_3_1_1_two_sided` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_3_1_2_competitive` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_3_1_noflip_example` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_3_1_ray` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_3_1_singleton_example` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_3_1_singular_example` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_3_2_1_calibration` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_3_2_1_rates` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_3_2_2_comp_example` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_3_2_2_rank` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_3_2_2_sign_ambiguity` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_3_2_3_entrywise` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_3_2_3_gauss_markov` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_3_2_3_worst_case` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_3_2_spikein_measurement` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_4_1_diagonal` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_4_1_generic` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_4_1_residual` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_4_2_1_invariance` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_4_2_2_prediction` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_4_2_3_signs` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_4_3_box_not_invariant` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_4_3_certificate` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_4_3_cmd_independence` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_4_3_feasible` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_4_3_holder_margin` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_4_3_strong_duality` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `SimplexGauge.thm_4_4_1_rayleigh` | 58 | `Classical.choice`, `Quot.sound`, `propext` |
