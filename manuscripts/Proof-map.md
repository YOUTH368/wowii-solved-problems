# 三稿证明对照表

固定范围为 24 条具名结果与 15 组辅助推导。每行给出 TeX 入口及 Lean 声明起点，@ 后为行号。文件名省略 .lean，见 Lean-review.zip 中 audit 目录。TeX 见各篇 Preprint-source.zip。标号相同的结果按稿件区分。

程序核对具名环境无遗漏、声明存在、源码版本。数学对应由助手阅读比对，Lean 检查的是形式命题。各组包含若干步骤，入口数量不能充当逐句语义覆盖率。旧稿已替换的证明、文献史、排版和研究展望不计入。

## 阅读约定

- 超图用长度减三作参数，布尔坐标指示两种匹配。两种重标号规则分别处理。
- 树的大小按边计。反射证明内部先证顶点像不交，再得边不交。图例验算叶数、边数及存在性。实数界从整数截断平方界推出。
- 距离方差中分别使用实线、复平面及指定的欧氏模型。半径平方与半径、闭壳与开壳按体积零的边界换算。有限二阶矩的实数积分与无穷值情形分别处理。五维、七维和至少三十三维的唯一性组属于对独立引用的复核。

## 具名结果

**1. 两实现与最小预算**  ‘hyper/body.tex’ L54 thm:two

- HyperMain → two_realizations@34
- HyperConsequences → single_cost@35, single_path@45

**2. 多圈与重标号**  ‘hyper/body.tex’ L75 thm:cube

- HyperMain → index_bijective@14, realization_count@25, number_of_vertices@30, all_steps@58
- HyperPadding → lifted_iso@361, lifted_exact_cost@327, isoStep_eq@381
- HyperPaths → path_iff@27, count_components@79

**3. 权重强制**  ‘hyper/body.tex’ L131 lem:force

- HyperForce → total_eq_weighted_degree@36, forcing@67

**4. 零权三元组**  ‘hyper/body.tex’ L174 lem:zero

- HyperCycles → zero_classification@214, zero_exact@398
- HyperWeights → arbitrary_order@149, arbitrary_sign@170, zero_linear@101

**5. 零权匹配**  ‘hyper/body.tex’ L204 lem:matchings

- HyperCube → classify_zero@114
- HyperWeights → matching_bijection@182

**6. 严格度序**  ‘hyper/body.tex’ L224 lem:strict

- HyperCycles → degree_strict_of_weight_lt@636, distinct_degrees@719
- HyperWeights → arbitrary_inj@153

**7. 预算与孤立实现**  ‘hyper/body.tex’ L309 cor:budget

- HyperBudget → budget_exists@19, quotient_bound@28, budget_lower@132, many_isolates@138

**8. 抵消阶数**  ‘hyper/body.tex’ L353 cor:cancel

- HyperCancellation → forced_support@23, balanced_iff@85, cancellation_orders@129
- HyperTrades → trade_lift_iff@88, all_cancellation_orders@146
- HyperConsequences → subset_failure@75, single_failure@58

**9. 极限上下界与紧阶**  ‘trees/body.tex’ L38 thm:main

- TreesExtremal → extremal_meaning@13, f_spec@24
- TreesLimits → asymptotic_coefficients@44
- PaperTrees → order_bounds@28

**10. 有限阈值**  ‘trees/body.tex’ L65 thm:finite

- REGSCaterpillarTwins → universal_lower_threshold@1224, existential_upper_threshold@1242

**11. 反射构造与负载**  ‘trees/body.tex’ L95 lem:reflection

- TreesLower → reflected_with_spine@30, reflect_card_formula@61, reflection_plus_one@108, half_mono@136, bound_at@145

**12. 去掉最大叶束后的界**  ‘trees/body.tex’ L148 prop:lower

- TreesLower → sum_diag@152, truncate_load@160, strong_lower_bound@201
- PaperTrees → real_lower@8

**13. 分支顶点与双上界**  ‘trees/body.tex’ L196 lem:ruler

- TreesUpper → ruler_branch@93, ruler_upper@225
- PaperTrees → both_bounds@21

**14. 重叶位置分布**  ‘trees/body.tex’ L305 cor:structure

- TreesStructure → heavy_mass@39, pair_multiplicity@17
- TreesReal → real_structure@7

**15. 分维最优性与等号**  ‘variance/body.tex’ L24 thm:main

- Steinerberger28LineExtended → line_uniform_extendedVariance_sharp_iff@828
- Steinerberger28Planar → planar_area_evariance_sharp_iff@5545
- Steinerberger28Dim3 → three_finite_volume_set_sharp_evariance@4667
- Steinerberger28Dim4 → explicit_sharp_evariance_four@8429
- Positive → prescribed_volume_dim_ge_five_positive_hole_evariance_minimizer_and_all_optima@2619, optimizer_dim_ge_five_no_convex_representative@2580
- PaperSharp → positive_variance@12, sharp_constant@17

**16. 均值强制界**  ‘variance/shell.tex’ L31 lem:equidistant

- Steinerberger28Shell → uniform_distance_variance@3341, uniform_centered_mean_coercivity@3800

**17. 严格负型**  ‘variance/shell.tex’ L52 lem:negative

- Steinerberger28Shell → real_distance_negative_type@1358, inner_gaussian_integral@1585, innerSpace_projection@1609, inner_space_distance_negative_type@1646, projected_eq_imp_map_eq@1746, inner_space_distance_eq_iff@1766

**18. 紧性、极小值、对称性**  ‘variance/shell.tex’ L79 prop:attain

- PaperCompact → extract@32, joint_lsc@13
- PaperAttain → expand_cost@11, direct_method@56
- Steinerberger28Shell → pair_variance_minimizer_rotation_invariant@2143

**19. 任意竞争分布**  ‘variance/shell.tex’ L131 lem:firstvariation

- Steinerberger28Shell → pair_variance_minimizer_first_variation@2254
- PaperVariation → any_competitor@10

**20. 严格凹性与径向微分**  ‘variance/shell.tex’ L162 lem:concavity

- Steinerberger28Shell → laplacian_squared_regularized_norm_exact@252, bilaplacian_regularized_norm_average_negative@1076, concave_sqrt_composition_of_radial_equations@641, concave_with_quadratic_correction@754, strictConcaveOn_kernelAverage_norm_squared_radius@1154

**21. 阈值选取与球壳恢复**  ‘variance/shell.tex’ L208 thm:shell

- Steinerberger28Shell → radial_strictConvex_levels_null@2643, radial_coercive_unit_threshold@2661, minimizing_law_eq_shell_of_radial_sublevel@2473, pair_variance_minimizer_shell_dim_ge_four_pos_width@2879, exists_fixed_volume_shell_minimizer@4004
- VariancePolar → open_representative@32

**22. 分位数、一维最优性与均值**  ‘variance/shell.tex’ L257 prop:line

- Steinerberger28LineExtended → rankQuantile_le_iff@213, rankQuantile_pushforward@250, map_rankAffine@585, lineVariance_cap_interval_rigid@610, line_uniform_interval@670
- PaperLine → quantile_identity@7, variance_controls_moment@94, moment_bound@31
- PaperInterval → mean_interval@6, unit_mean@32

**23. 四维过渡估计**  ‘variance/ball.tex’ L181 lem:overlap

- Steinerberger28Dim4 → short_inward_ray_mem_unit_ball@6346, sphere_integral_rayLengthLower_axis@7439, normalized_ball_four_regularized_bilaplacian@7921, inward_corrected_secant@5697, outward_corrected_secant@5708
- PaperFour → overlap@7

**24. 高维阈值**  ‘variance/hole.tex’ L18 lem:threshold

- PaperBoundary → actual_threshold@119
- VarianceGamma → boundary_threshold@7
- Positive → convex_not_ae_eq_positive_hole_shell@2424

## 辅助推导与引用

**25. 双圈图与抵消算例**  ‘hyper/budgets.tex’ L22 

- PaperExamples → components@9, opposite@16, distinct_orders@22, repeated@36
- PaperFigures → axes@18

**26. 十二点表和列和**  ‘hyper/body.tex’ L282 

- HyperTable → positive_counts@5, degree_table@8
- PaperExamples → table_sum@43, second_column@44

**27. 固定模式的数量**  ‘hyper/body.tex’ L332 

- HyperPatterns → exchange@15, countable_suffices@55, finite_impossible@61

**28. 固定分部与共度**  ‘hyper/body.tex’ L395 

- HyperParts → tri_fiber@35, tri_cost@68, tri_step@71, swap_parts@87
- HyperStrict → distinct_within@220, tri_iso@235
- HyperConsequences → codegree_change@30

**29. 反射插图与有序对下界**  ‘trees/reflection.tex’ L26 

- PaperFigures → pendants@9, nine_edges@12
- REGSCaterpillarTwins → load_decomposition@31, sum_load_eq@83, quadratic_load_bound@92, reflection_cubic_bound@144, caterpillar_lower@569

**30. 有限标尺和叶分配**  ‘trees/body.tex’ L229 

- REGSCaterpillarTwins → rulerMark_sidon@744, rulerMark_diff_unique@782, caterpillar_upper_family@1114, caterpillar_upper_all_sizes@1168

**31. 模标尺和素数区间**  ‘trees/body.tex’ L263 

- TreesRuzsa → ruzsa@8
- TreesPrimes → prime_interval@7, prime_for_ruler@43

**32. 两侧极限比较**  ‘trees/body.tex’ L176 

- TreesCoefficients → lower_coefficient@23
- TreesExtremal → lower_eventually@34, upper_eventually@40
- TreesLimits → comparison@29, asymptotic_coefficients@44

**33. 可测代表、连通性与最优原长**  ‘variance/body.tex’ L15 

- PaperRegions → representative@11, open_region@19, open_ball_region@44
- Positive → second_iff_pair_second@2309, pairEvariance_eq@2491
- PaperVariation → rest_energy@71, rest_unique@109

**34. 球内与边界均值**  ‘variance/ball.tex’ L17 

- Positive → unit_ball_mean_gamma@1130
- PaperBoundary → reciprocal@28, radial_eq@41, endpoint@79, boundary_value@110, explicit_q@132
- VarianceRadius → ball_second@71

**35. 二维严格比较**  ‘variance/ball.tex’ L62 

- PaperTwo → estimates@11, strict_comparison@68
- VarianceComparison → dimension_two@85
- PaperCuts → planar@11

**36. 三维严格比较**  ‘variance/ball.tex’ L75 

- PaperThree → annulus_bound@8, sharp_three@78, strict_comparison@115
- VarianceComparison → dimension_three@99
- PaperCuts → three@23

**37. 四维高度律、精确均值与比较表**  ‘variance/ball.tex’ L135 

- PaperSphere → sphere_height_monomial@11, sphere_height_polynomial@57, sphere_four_height_integral@80, exact_mean@146
- PaperFour → strict_comparison@28
- VarianceComparison → dimension_four@137
- PaperCuts → four@26

**38. 标量最小值、缩放、接触与零端点**  ‘variance/hole.tex’ L57 

- VarianceRadius → radii@14, unique_radii@25, volume_identity@46, shell_second@81
- VariancePolar → volume_coords@11, angular_average@25
- PaperRegions → zero_average@49
- VarianceEndpoint → exact_cut@9, radial_contact@86, endpoint@129
- VarianceScalar → scalar_identity@31, scalar_minimum@67, contact_equation@81
- VarianceScale → sharp_at_volume@61

**39. 独立引用的维数与半径区间**  ‘variance/hole.tex’ L93 

- ExactFive → optimalRatioFive_bracket@6850, sharp_evariance_five_unique_ratio@6919
- Dim7Normalized → optimalRatioSeven_bracket@202
- Dim7Borel → prescribed_volume_dim_seven_canonical_shell_evariance@317
- UniqueDGe33Borel → prescribed_volume_dim_ge33_canonical_shell_evariance@183

## 对应正文 SHA-256

- hyper/body.tex  6cbabfabe3fad9da2b4ee21e25a2cb7c442f13543bee1b00794d644ca331444e
- trees/body.tex  a2cfd8466b7e1315bf78cb452f036a4414de98809dacf601fe83c6197336c9d7
- variance/body.tex  40b7210febb79eedf459a5335560730f190a865fcf06d933255445512b50ea9c
- variance/shell.tex  d2d82040f2b7d59dff6cda2792f7958509c30b5e35193bb85dfef750d8396349
- variance/ball.tex  9b9b228a7d660c1d1c0ec5aaf4aea70f4b0c8658d6de75de60ba6298c26ba761
- variance/hole.tex  29bb6d80ff5948e36cd815e424e83249ad1399cda7b13dc10809b2ae0f1567a4
- trees/reflection.tex  6342c777598156658a3bd7c718ab01b310cd49febc31aa73f4f542c6439d0063
- hyper/budgets.tex  cce840ea661bbfcded82246e683309971a182d27fcb887b53655acf0d45c401b
- hyper/abstract.tex  7eded3a0a928c330b86d85ccecf5bf4cef88a39c15bb0bb9b9b9112cd7847d43
- trees/abstract.tex  4c86a9bee74d962a273eb803b48b02da951fe33cbd01dfb8fe0e1e419e6b5b07
- variance/abstract.tex  474ef840b8c8b0f204af7299fb63786bc04335f65cf6992f0efd576a21737b3f
