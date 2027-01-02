# Kernel axiom audit

Lean reported dependencies for 43 distinct declarations in 28 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 1.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `GenericLengthSpectrum.close_part_a` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.close_part_b_absorption` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.close_part_b_zero` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.connected_subset_single_of_finite_disjoint_closed_dense` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.dense_of_isResidualSet` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.dyadic_cauchy_limit` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.equiv_rel_union_univ` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.exhaustion_single_piece` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.existsUnique_length_preserving_map` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.focal_time_constant_of_complement_connected` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.hd_Ltwo_iteration` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.hd_choice_pressure_selection` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.hd_dichotomy_case_r_eq_1` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.hd_dichotomy_case_r_ge_2` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.hd_equi_shift_eq_zero` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.hd_gLam_kind2_cancel` | 19 | `propext` |
| `GenericLengthSpectrum.hd_single_slope_ge_one` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.hd_stay_oscillation_transfer` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.hd_zeros_asymptotic_contradiction` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.high_degree_decay` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.hullLadder_termination_and_contraction` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.kappa_pow` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.leading_exponential_match` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.map_theorem_isomorphism` | 15, 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.norm_le_norm_sub_of_inner_eq_zero` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.operator_linear_of_solenoidal_injective` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.partner_survival_unique` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.pliss_exists_good_time` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.points_one_form_eq_zero` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.primitive_of_kappa_primitive` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.sameLengthSet_limit` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.solenoidal_norm_le_of_orthog` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.spherical_jacobian_ae_eq_one` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.spherical_jacobian_eq_one_everywhere` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.stability_interpolation` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.subgroup_eq_top_of_finiteIndex_meets_conjugacy` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.surface_dichotomy_r_eq_one` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.surface_excursion_unique` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.surface_first_or_second_kind` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.surface_two_arc_glue` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.theorem_main_from_core` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.theorem_smooth_from_core` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `GenericLengthSpectrum.zpow_tendsto_one_implies_eventually_zero` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
