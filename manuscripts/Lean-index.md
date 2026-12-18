# 论文补充定理与引理索引

行号指向 Lean-review.zip 内 audit 下的文件。原有扩展由 AuditExtensions 核对，Paper 系列及其依赖按模块独立核对。每条定理的范围以完整类型和假设为准。

## HyperBudget.lean

- L19  `budget_exists`
- L28  `quotient_bound`
- L41  `family_exact`
- L51  `family_iso`
- L72  `family_inj`
- L83  `isolated`
- L95  `trapped`
- L103  `family_size`
- L110  `universal_lower`
- L132  `budget_lower`
- L136  `bit_count`
- L138  `many_isolates`

## HyperCancellation.lean

- L23  `forced_support`
- L56  `links_C`
- L67  `zero_sub_all`
- L69  `link_net`
- L85  `balanced_iff`
- L106  `mass_both`
- L123  `mult_exact`
- L129  `cancellation_orders`

## HyperConsequences.lean

- L10  `codeg_formula`
- L30  `codegree_change`
- L35  `single_cost`
- L45  `single_path`
- L58  `single_failure`
- L75  `subset_failure`

## HyperCube.lean

- L14  `choiceA`
- L18  `choiceInj`
- L24  `matching_sub`
- L32  `matching_degree`
- L59  `graph_valid`
- L62  `graph_degree`
- L66  `graph_distinct_degrees`
- L72  `select_R`
- L83  `select_S`
- L106  `graph_inj`
- L114  `classify_zero`
- L139  `fiber_iff`
- L172  `fiber_card`
- L178  `vertex_card`
- L182  `choice_other`
- L187  `difference`
- L203  `exact_cost`

## HyperCycles.lean

- L38  `y_strict`
- L41  `y_step`
- L44  `y_pos`
- L48  `sidon_ordered`
- L68  `sidon`
- L91  `idx_lt`
- L92  `idx_inj`
- L104  `succ_inj`
- L107  `not_fixed`
- L151  `rem_bounds`
- L160  `offset_zero`
- L163  `distinct_colors`
- L186  `mixed_weight`
- L192  `reorder`
- L210  `edgeWeight_triple`
- L214  `zero_classification`
- L251  `R_ne_S`
- L259  `R_inj`
- L264  `S_inj`
- L275  `R_card`
- L279  `S_card`
- L283  `R_weight`
- L287  `S_weight`
- L291  `red_mem`
- L294  `blue_mem`
- L297  `zero_mem`
- L306  `links_A`
- L317  `links_B`
- L329  `degree_eq_pair`
- L344  `cyclic_constant`
- L360  `degree_image_single`
- L374  `index_eq`
- L379  `red_degree`
- L386  `blue_degree`
- L395  `allEdges_iff_card`
- L398  `zero_exact`
- L412  `pos_valid`
- L414  `red_zero_sub`
- L415  `blue_zero_sub`
- L417  `zero_sound`
- L421  `red_valid`
- L424  `blue_valid`
- L427  `pos_zero_disj`
- L432  `red_pos_disj`
- L436  `blue_pos_disj`
- L440  `red_not_blue`
- L449  `total_eq_weighted_degree`
- L465  `total_eq_of_degree_eq`
- L469  `red_zero`
- L472  `degree_union`
- L479  `red_blue_same_degree`
- L483  `pos_forced`
- L636  `degree_strict_of_weight_lt`
- L719  `distinct_degrees`

## HyperForce.lean

- L36  `total_eq_weighted_degree`
- L53  `degree_union`
- L62  `sep`
- L67  `forcing`

## HyperIsolates.lean

- L10  `embed_inj`
- L16  `extra_left`
- L22  `extra_right`
- L25  `extra_uniform`
- L30  `extra_difference`
- L35  `extra_inj`
- L42  `extra_fiber`
- L75  `extra_isomorphism`

## HyperMain.lean

- L14  `index_bijective`
- L25  `realization_count`
- L30  `number_of_vertices`
- L34  `two_realizations`
- L58  `all_steps`

## HyperPadding.lean

- L63  `pad_strip`
- L70  `padEdge_injective`
- L89  `pad_uniform`
- L95  `pad_degree_left`
- L108  `pad_degree_right`
- L114  `sum_degrees`
- L129  `card_of_degrees`
- L141  `universal_of_degree`
- L148  `pad_strip_hyper`
- L168  `pad_difference`
- L173  `padded_fiber`
- L205  `mem_renameEdge`
- L214  `renameEdge_inj`
- L218  `renameEdge_comp`
- L233  `mem_rename`
- L245  `rename_comp`
- L258  `degree_rename`
- L269  `strip_permuted_pad`
- L297  `base_uniform`
- L301  `lifted_uniform`
- L304  `lifted_same_degree`
- L314  `lifted_fiber_iff`
- L327  `lifted_exact_cost`
- L331  `degree_lt`
- L349  `lifted_degree_identifies`
- L361  `lifted_iso`
- L381  `isoStep_eq`
- L401  `lifted_component_criterion`

## HyperParts.lean

- L12  `legal_zero`
- L17  `full`
- L24  `miss_disj`
- L27  `tri_legal`
- L29  `tri_degree`
- L35  `tri_fiber`
- L56  `tri_inj`
- L61  `tri_difference`
- L68  `tri_cost`
- L71  `tri_step`
- L79  `swap_triple`
- L87  `swap_parts`

## HyperPaths.lean

- L14  `cost_coordinate`
- L20  `step_heavy`
- L27  `path_iff`
- L79  `count_components`

## HyperPatterns.lean

- L7  `diff_degree`
- L15  `exchange`
- L34  `size_realized`
- L40  `all_patterns`
- L55  `countable_suffices`
- L61  `finite_impossible`

## HyperStrict.lean

- L128  `swap_legal`
- L149  `positive_tri`
- L153  `tri_strict`
- L220  `distinct_within`
- L235  `tri_iso`

## HyperTable.lean

- L5  `positive_counts`
- L8  `degree_table`
- L10  `small_costs`

## HyperTrades.lean

- L23  `total_sign`
- L36  `padAllowed`
- L41  `in_lifted`
- L48  `support_pad`
- L81  `sum_lift`
- L88  `trade_lift_iff`
- L146  `all_cancellation_orders`

## HyperWeights.lean

- L41  `weight_inj_full`
- L93  `unique_at`
- L101  `zero_linear`
- L116  `largeM`
- L120  `residue_bound`
- L129  `sign_test`
- L140  `weight_order_aux`
- L149  `arbitrary_order`
- L153  `arbitrary_inj`
- L159  `triple_test`
- L170  `arbitrary_sign`
- L182  `matching_bijection`

## PaperAttain.lean

- L11  `expand_cost`
- L56  `direct_method`

## PaperBoundary.lean

- L28  `reciprocal`
- L41  `radial_eq`
- L79  `endpoint`
- L110  `boundary_value`
- L119  `actual_threshold`
- L132  `explicit_q`

## PaperCompact.lean

- L13  `joint_lsc`
- L32  `extract`

## PaperCuts.lean

- L11  `planar`
- L23  `three`
- L26  `four`

## PaperExamples.lean

- L9  `components`
- L16  `opposite`
- L22  `distinct_orders`
- L36  `repeated`
- L43  `table_sum`
- L44  `second_column`

## PaperFigures.lean

- L9  `pendants`
- L12  `nine_edges`
- L18  `axes`

## PaperFour.lean

- L7  `overlap`
- L28  `strict_comparison`

## PaperInterval.lean

- L6  `mean_interval`
- L32  `unit_mean`

## PaperLine.lean

- L7  `quantile_identity`
- L31  `moment_bound`
- L94  `variance_controls_moment`

## PaperRegions.lean

- L11  `representative`
- L19  `open_region`
- L44  `open_ball_region`
- L49  `zero_average`

## PaperSharp.lean

- L12  `positive_variance`
- L17  `sharp_constant`

## PaperSphere.lean

- L11  `sphere_height_monomial`
- L49  `normalized_sphere_four_continuous_integrable`
- L57  `sphere_height_polynomial`
- L80  `sphere_four_height_integral`
- L146  `exact_mean`

## PaperThree.lean

- L8  `annulus_bound`
- L78  `sharp_three`
- L115  `strict_comparison`

## PaperTrees.lean

- L8  `real_lower`
- L21  `both_bounds`
- L28  `order_bounds`

## PaperTwo.lean

- L11  `estimates`
- L68  `strict_comparison`

## PaperVariation.lean

- L10  `any_competitor`
- L71  `rest_energy`
- L109  `rest_unique`

## TreesCoefficients.lean

- L23  `lower_coefficient`
- L62  `upper_coefficient`

## TreesExtremal.lean

- L13  `extremal_meaning`
- L24  `f_spec`
- L34  `lower_eventually`
- L40  `upper_eventually`

## TreesLimits.lean

- L11  `ratio_cube`
- L16  `lo_cube`
- L23  `hi_eq`
- L29  `comparison`
- L44  `asymptotic_coefficients`

## TreesLower.lean

- L108  `reflection_plus_one`
- L136  `half_mono`
- L145  `bound_at`
- L201  `strong_lower_bound`

## TreesPrimes.lean

- L7  `prime_interval`
- L36  `cube_root`
- L39  `positive_root`
- L40  `root_top`
- L43  `prime_for_ruler`

## TreesReal.lean

- L7  `real_structure`

## TreesRuzsa.lean

- L8  `ruzsa`

## TreesStructure.lean

- L17  `pair_multiplicity`
- L39  `heavy_mass`

## TreesUpper.lean

- L93  `ruler_branch`
- L225  `ruler_upper`
- L309  `distribute_on_ruler`

## VarianceComparison.lean

- L13  `pi_lower`
- L16  `pi_upper`
- L25  `two_means`
- L38  `four_means`
- L54  `small`
- L60  `large`
- L66  `small_sign`
- L75  `large_sign`
- L85  `dimension_two`
- L99  `dimension_three`
- L114  `corrected_to_linear`
- L137  `dimension_four`

## VarianceEndpoint.lean

- L9  `exact_cut`
- L86  `radial_contact`
- L129  `endpoint`

## VarianceFill.lean

- L14  `fill`

## VarianceGamma.lean

- L7  `boundary_threshold`

## VarianceNumerics.lean

- L27  `two`
- L36  `three`
- L41  `four`
- L53  `bridge`
- L67  `odd_even_bases`

## VariancePolar.lean

- L11  `volume_coords`
- L25  `angular_average`
- L32  `open_representative`

## VarianceRadius.lean

- L14  `radii`
- L25  `unique_radii`
- L40  `region`
- L46  `volume_identity`
- L62  `normalized_shell`
- L71  `ball_second`
- L81  `shell_second`

## VarianceScalar.lean

- L26  `feasible_ratio`
- L31  `scalar_identity`
- L43  `minimizer_ratio`
- L67  `scalar_minimum`
- L81  `contact_equation`

## VarianceScale.lean

- L12  `dilated_minimum`
- L30  `cap_to_region`
- L61  `sharp_at_volume`

## VarianceThreshold.lean

- L17  `R_gt`
- L22  `step`
- L55  `threshold`
