# Audited declarations

`proofs/Audit.lean` runs `#print axioms` on each of the **1250** declarations below. `verify.sh` fails if any of them depends on an axiom outside `propext`, `Classical.choice`, `Quot.sound`. The list is grouped by namespace, which usually matches the module. It is generated from `Audit.lean`; do not edit it by hand.

## `(other)` (1)

- `Emergence.rt_purification`

## `Emergence.Active` (7)

- `Emergence.Active.shift`
- `Emergence.Active.times`
- `Emergence.Active.retreat`
- `Emergence.Active.repair`
- `Emergence.Active.differences`
- `Emergence.Active.exact_set`
- `Emergence.Active.height`

## `Emergence.ActiveEdges` (6)

- `Emergence.ActiveEdges.compressed`
- `Emergence.ActiveEdges.paths`
- `Emergence.ActiveEdges.edge_equiv`
- `Emergence.ActiveEdges.active_signs`
- `Emergence.ActiveEdges.edge_row`
- `Emergence.ActiveEdges.pair`

## `Emergence.AdmissibleMovement` (12)

- `Emergence.AdmissibleMovement.pinball_displacement_linear`
- `Emergence.AdmissibleMovement.pinball_null_preserves_all_pins`
- `Emergence.AdmissibleMovement.pinball_null_sum_zero_of_purifier`
- `Emergence.AdmissibleMovement.pinball_null_even_l1_of_purifier`
- `Emergence.AdmissibleMovement.no_pinball_null_l1_le_three_of_injective_purifier`
- `Emergence.AdmissibleMovement.pinball_null_shift_submodular`
- `Emergence.AdmissibleMovement.f7_R_injective`
- `Emergence.AdmissibleMovement.f7_purifier_absent`
- `Emergence.AdmissibleMovement.f7_no_pinball_null_l1_le_three`
- `Emergence.AdmissibleMovement.f7_equatorial7_pinball_rigid`
- `Emergence.AdmissibleMovement.f7_aceg_zero_in_all_l1_4_null_circuits`
- `Emergence.AdmissibleMovement.f7_l1_6_aceg_circuit_exists`

## `Emergence.B7` (16)

- `Emergence.B7.table_bounds`
- `Emergence.B7.table_pins`
- `Emergence.B7.table_edges`
- `Emergence.B7.doubled`
- `Emergence.B7.inequality`
- `Emergence.B7.local_half`
- `Emergence.B7.forced_half`
- `Emergence.B7.no_unscaled`
- `Emergence.B7.seven_infeasible`
- `Emergence.B7.each_deletion_feasible`
- `Emergence.B7.full_spectrum`
- `Emergence.B7.z_realizable`
- `Emergence.B7.domain_spectrum`
- `Emergence.B7.realizable_spectrum`
- `Emergence.B7.no_fully_expanded`
- `Emergence.B7.presentation_even`

## `Emergence.BendersCutSound` (3)

- `Emergence.BendersCutSound.benders_seam_cut_sound`
- `Emergence.BendersCutSound.benders_seam_cut_refutes_point`
- `Emergence.BendersCutSound.benders_unrestricted_infeasible`

## `Emergence.Blocks` (14)

- `Emergence.Blocks.disjoint`
- `Emergence.Blocks.mono`
- `Emergence.Blocks.binary`
- `Emergence.Blocks.inc`
- `Emergence.Blocks.meetJoin`
- `Emergence.Blocks.growth`
- `Emergence.Blocks.proper`
- `Emergence.Blocks.complete`
- `Emergence.Blocks.finiteMeet`
- `Emergence.Blocks.classify`
- `Emergence.Blocks.termDen`
- `Emergence.Blocks.rapidTerm`
- `Emergence.Blocks.simultaneous`
- `Emergence.Blocks.product`

## `Emergence.Calibration` (6)

- `Emergence.Calibration.weighted`
- `Emergence.Calibration.ambiguity`
- `Emergence.Calibration.snowflake`
- `Emergence.Calibration.symmetries`
- `Emergence.Calibration.nonscalar`
- `Emergence.Calibration.geodesic`

## `Emergence.ChvatalFlow` (17)

- `Emergence.ChvatalFlow.cgStep_sound`
- `Emergence.ChvatalFlow.cgDerivation_sound`
- `Emergence.ChvatalFlow.cgRefutation_sound`
- `Emergence.ChvatalFlow.runDerivation_append`
- `Emergence.ChvatalFlow.cgDerivation_append`
- `Emergence.ChvatalFlow.cgRefutation_of_append`
- `Emergence.ChvatalFlow.countsCert_satisfies_base`
- `Emergence.ChvatalFlow.chvatalFlow_refutes_countsCert`
- `Emergence.ChvatalFlow.chvatalFlow_refutes_mod2Balanced_of_checkerboard`
- `Emergence.ChvatalFlow.cf_pos1_parity_refutes`
- `Emergence.ChvatalFlow.cf_pos2_real_strictly_feasible`
- `Emergence.ChvatalFlow.cf_pos2_daff1_refutes`
- `Emergence.ChvatalFlow.cf_pos3_real_strictly_feasible`
- `Emergence.ChvatalFlow.cf_pos3_rank2_daff1_refutes`
- `Emergence.ChvatalFlow.cf_neg1a_negative_mult_rejected`
- `Emergence.ChvatalFlow.cf_neg1b_nonint_lhs_rejected`
- `Emergence.ChvatalFlow.cf_neg2_feasible_cannot_refute`

## `Emergence.Classes` (7)

- `Emergence.Classes.criterion`
- `Emergence.Classes.interior`
- `Emergence.Classes.compose`
- `Emergence.Classes.exact`
- `Emergence.Classes.membership`
- `Emergence.Classes.obstruction`
- `Emergence.Classes.full`

## `Emergence.CoinWeighingStar` (12)

- `Emergence.CoinWeighingStar.weighted_coin_weighing_full_spectrum`
- `Emergence.CoinWeighingStar.weighted_coin_weighing_realizable_spectrum`
- `Emergence.CoinWeighingStar.balanced_star_polytope_zero`
- `Emergence.CoinWeighingStar.balanced_star_dichotomy`
- `Emergence.CoinWeighingStar.z7_rhs_injective`
- `Emergence.CoinWeighingStar.z7_rhs_card_bounds`
- `Emergence.CoinWeighingStar.z7_no_complementary_pair`
- `Emergence.CoinWeighingStar.z7_full_spectrum`
- `Emergence.CoinWeighingStar.z7_realizable_spectrum`
- `Emergence.CoinWeighingStar.z7_valid`
- `Emergence.CoinWeighingStar.weighing_matrix_star_spectrum`
- `Emergence.CoinWeighingStar.weighing_matrix_star_valid`

## `Emergence.Compound01Recombination` (21)

- `Emergence.Compound01Recombination.collapseSpec_add_mem`
- `Emergence.Compound01Recombination.collapseSpec_antitone`
- `Emergence.Compound01Recombination.delta_subadditive`
- `Emergence.Compound01Recombination.subsemigroup_eventually_periodic_pair`
- `Emergence.Compound01Recombination.capacity_decrement_fh02_transfer`
- `Emergence.Compound01Recombination.coprime_collapseSpec_2_3_realizable`
- `Emergence.Compound01Recombination.collapseSpec_joint_strict_subset_witness`
- `Emergence.Compound01Recombination.n6_line14_odd_no_collapse`
- `Emergence.Compound01Recombination.n6_line14_delta_e_eq_mod_two`
- `Emergence.Compound01Recombination.n6_line14_collapseSpec_eq_even`
- `Emergence.Compound01Recombination.pin_quota_binary_bound`
- `Emergence.Compound01Recombination.pin_quota_weighted_aggregate_sound`
- `Emergence.Compound01Recombination.unary_threshold_expansion_sound_general`
- `Emergence.Compound01Recombination.qr_spectrum_eq_ge_two`
- `Emergence.Compound01Recombination.q4_pin_quota_rank1_survives`
- `Emergence.Compound01Recombination.cmp12_q3_times_cm_unbounded_symmetry_gap`
- `Emergence.Compound01Recombination.hadamard_d3_l1_eq_linf`
- `Emergence.Compound01Recombination.delta_17v_d3_locally_sat_globally_kmin2`
- `Emergence.Compound01Recombination.monotone_deflationary_common_fixed_point_unique`
- `Emergence.Compound01Recombination.monotone_deflationary_seq_preserves_lower_fp`
- `Emergence.Compound01Recombination.order_sensitive_repair_counterexample`

## `Emergence.Consolidation01Closures` (15)

- `Emergence.Consolidation01Closures.c3_active_dir_iff_single_bit_edges`
- `Emergence.Consolidation01Closures.f7_c3_single_bit_active_height_end_to_end`
- `Emergence.Consolidation01Closures.fh01_torsion_free_s3_global_obstruction_complete`
- `Emergence.Consolidation01Closures.graph_entropy_satisfies_purified_sa`
- `Emergence.Consolidation01Closures.r5Graph5_entropy_eq_r5Vec`
- `Emergence.Consolidation01Closures.r5_matches_hc2019_ray9`
- `Emergence.Consolidation01Closures.r5Graph7_entropy_eq_proj`
- `Emergence.Consolidation01Closures.r5Graph7_zero_parties`
- `Emergence.Consolidation01Closures.r5_extreme_in_sac7`
- `Emergence.Consolidation01Closures.r5_extreme_in_rt_graphs7`
- `Emergence.Consolidation01Closures.r5Graph7_saturates_f7`
- `Emergence.Consolidation01Closures.rtGraph_entropy_satisfies_purified_sa`
- `Emergence.Consolidation01Closures.r5RTGraph7_entropy_eq`
- `Emergence.Consolidation01Closures.r5_extreme_in_sac7_real`
- `Emergence.Consolidation01Closures.r5_extreme_in_rt_graphs7_nnreal`

## `Emergence.Contraction` (2)

- `Emergence.Contraction.sum_cutWeight`
- `Emergence.Contraction.sound`

## `Emergence.Counts` (27)

- `Emergence.Counts.Cert.scale`
- `Emergence.Counts.unary_distance`
- `Emergence.Counts.diagonal_distance`
- `Emergence.Counts.compress_contracts`
- `Emergence.Counts.of_expanded`
- `Emergence.Counts.Cert.sound`
- `Emergence.Counts.edges_suffice`
- `Emergence.Counts.of_presentation`
- `Emergence.Counts.Cert.add`
- `Emergence.Counts.Cert.add_equivariant`
- `Emergence.Counts.scales_add`
- `Emergence.Counts.equivariant_scales_add`
- `Emergence.Counts.den_dvd_of_mul_eq_int`
- `Emergence.Counts.den_dvd_of_unique`
- `Emergence.Counts.isometric_edges_suffice`
- `Emergence.Counts.realizable_isometric`
- `Emergence.Counts.realizable_edges_suffice`
- `Emergence.Counts.Cert.transport`
- `Emergence.Counts.Cert.orbitSum`
- `Emergence.Counts.Cert.orbitSum_equivariant`
- `Emergence.Counts.Cert.card_mul_orbitUniqueSum`
- `Emergence.Counts.orbit_sum_den_dvd`
- `Emergence.Counts.orbit_sum_linear_den_dvd`
- `Emergence.Counts.ViolatingPairs.suffix_or_star`
- `Emergence.Counts.ViolatingPairs.detected_iff`
- `Emergence.Counts.ViolatingPairs.cover_iff_contracts`
- `Emergence.Counts.patch_extension_iff`

## `Emergence.CrossingWidth` (18)

- `Emergence.CrossingWidth.exists_step`
- `Emergence.CrossingWidth.foldRow_med`
- `Emergence.CrossingWidth.exists_common_step`
- `Emergence.CrossingWidth.exists_common_of_no_triangle`
- `Emergence.CrossingWidth.descent`
- `Emergence.CrossingWidth.descent_of_noFreePair`
- `Emergence.CrossingWidth.exists_common_row`
- `Emergence.CrossingWidth.partial_extension`
- `Emergence.CrossingWidth.partial_extension_of_noFreePair`
- `Emergence.CrossingWidth.full_cert_of_pinLipschitz`
- `Emergence.CrossingWidth.full_cert_of_noFreePair`
- `Emergence.CrossingWidth.cert_iff_full`
- `Emergence.CrossingWidth.cert_iff_full_of_noFreePair`
- `Emergence.CrossingWidth.normal_even_cert_extends`
- `Emergence.CrossingWidth.scale_one_of_crossing_width_two`
- `Emergence.CrossingWidth.noFreeTriple_of_card_le_two`
- `Emergence.CrossingWidth.not_extensionProperty`
- `Emergence.CrossingWidth.extension_iff_noFreeTriple`

## `Emergence.DirectFarkasCompleteness` (9)

- `Emergence.DirectFarkasCompleteness.real_contracts_of_hypercube_edges`
- `Emergence.DirectFarkasCompleteness.exists_rat_of_exists_real_linIneq`
- `Emergence.DirectFarkasCompleteness.ratCert_of_realCert`
- `Emergence.DirectFarkasCompleteness.countsCert_of_ratCert`
- `Emergence.DirectFarkasCompleteness.graphValid_iff_exists_pos_countsCert`
- `Emergence.DirectFarkasCompleteness.realizable_spectrum_nonempty_iff_full_spectrum_nonempty`
- `Emergence.DirectFarkasCompleteness.add_closed_cofinite_of_pair`
- `Emergence.DirectFarkasCompleteness.affine_hull_period_obstruction`
- `Emergence.DirectFarkasCompleteness.affine_period_two_blocks_odd_scales`

## `Emergence.Directional` (21)

- `Emergence.Directional.detect`
- `Emergence.Directional.middle`
- `Emergence.Directional.boxes`
- `Emergence.Directional.realHull`
- `Emergence.Directional.minTest`
- `Emergence.Directional.hull_contains`
- `Emergence.Directional.forced`
- `Emergence.Directional.represent`
- `Emergence.Directional.tube_laws`
- `Emergence.Directional.round_err`
- `Emergence.Directional.tube_order`
- `Emergence.Directional.classification`
- `Emergence.Directional.full`
- `Emergence.Directional.proper_iff`
- `Emergence.Directional.regular`
- `Emergence.Directional.meets`
- `Emergence.Directional.joins`
- `Emergence.Directional.transport`
- `Emergence.Directional.rigidity`
- `Emergence.Directional.pointwise_regular`
- `Emergence.Directional.infinite_failure`

## `Emergence.Displacements` (7)

- `Emergence.Displacements.displacement`
- `Emergence.Displacements.action`
- `Emergence.Displacements.recovery`
- `Emergence.Displacements.compose`
- `Emergence.Displacements.half`
- `Emergence.Displacements.transport`
- `Emergence.Displacements.directions`

## `Emergence.DonorSlack` (4)

- `Emergence.DonorSlack.cancel_nonneg`
- `Emergence.DonorSlack.identity`
- `Emergence.DonorSlack.fail_sum`
- `Emergence.DonorSlack.feasible_add`

## `Emergence.Dyadic` (15)

- `Emergence.Dyadic.arch_basis`
- `Emergence.Dyadic.grid`
- `Emergence.Dyadic.basic_balls`
- `Emergence.Dyadic.least`
- `Emergence.Dyadic.balls`
- `Emergence.Dyadic.half`
- `Emergence.Dyadic.cover`
- `Emergence.Dyadic.proper`
- `Emergence.Dyadic.regular_of_group`
- `Emergence.Dyadic.intrinsic`
- `Emergence.Dyadic.uniqueness`
- `Emergence.Dyadic.classify`
- `Emergence.Dyadic.derived_maps`
- `Emergence.Dyadic.derived_real`
- `Emergence.Dyadic.finite_fails`

## `Emergence.ExactBinaryFusion` (14)

- `Emergence.ExactBinaryFusion.submodular_cut_decomp`
- `Emergence.ExactBinaryFusion.submodular_cut_cap_nonneg`
- `Emergence.ExactBinaryFusion.foldTerm_eval_eq`
- `Emergence.ExactBinaryFusion.foldEdges_eval_eq`
- `Emergence.ExactBinaryFusion.restrictEnergy_eval_eq`
- `Emergence.ExactBinaryFusion.restrictEnergy_all_submodular`
- `Emergence.ExactBinaryFusion.exact_mvc_branch_optimality`
- `Emergence.ExactBinaryFusion.contraction_fusion_preserves_feas`
- `Emergence.ExactBinaryFusion.restrictEnergy_eq_of_agree_on_cover`
- `Emergence.ExactBinaryFusion.applySwitch_involutive`
- `Emergence.ExactBinaryFusion.switchTerm_eval_eq`
- `Emergence.ExactBinaryFusion.switchTerm_delta_flip`
- `Emergence.ExactBinaryFusion.switchEnergy_eval_eq`
- `Emergence.ExactBinaryFusion.switchEnergy_all_submodular_of_balanced`

## `Emergence.ExtensionFailure` (10)

- `Emergence.ExtensionFailure.realizableCert4`
- `Emergence.ExtensionFailure.no_full_cert3`
- `Emergence.ExtensionFailure.no_full_cert4`
- `Emergence.ExtensionFailure.fullCert4`
- `Emergence.ExtensionFailure.parity_balanced`
- `Emergence.ExtensionFailure.outputs_cross`
- `Emergence.ExtensionFailure.same_scale_extension_fails`
- `Emergence.ExtensionFailure.same_scale_extension_fails_parity_balanced`
- `Emergence.ExtensionFailure.six_rows_no_integer_choice`
- `Emergence.ExtensionFailure.six_rows_half_integer_choice`

## `Emergence.ExtensionTheory` (9)

- `Emergence.ExtensionTheory.pin_mem_realizable`
- `Emergence.ExtensionTheory.realizable_median_closed`
- `Emergence.ExtensionTheory.certPullback`
- `Emergence.ExtensionTheory.realizable_hamming_retract`
- `Emergence.ExtensionTheory.uniform_weight_full_cube_iff_realizable`
- `Emergence.ExtensionTheory.superterm_lemma`
- `Emergence.ExtensionTheory.f7_no_realizable_retraction`
- `Emergence.ExtensionTheory.affine_lattice_obstruction`
- `Emergence.ExtensionTheory.parity_unique_sign_blind_modulus`

## `Emergence.F7` (56)

- `Emergence.F7.rotation_symmetry`
- `Emergence.F7.rot_ustar`
- `Emergence.F7.three_dvd_of_rotation_invariant`
- `Emergence.F7.three_dvd_of_equivariant`
- `Emergence.F7.involution_symmetry`
- `Emergence.F7.two_dvd_of_local`
- `Emergence.F7.two_dvd_of_equivariant`
- `Emergence.F7.six_dvd_of_equivariant`
- `Emergence.F7.scale6_equivariant`
- `Emergence.F7.equivariant_scale_iff`
- `Emergence.F7.FrozenStar.certificate`
- `Emergence.F7.FrozenStar.certificate_labels`
- `Emergence.F7.FrozenStar.center_budgets`
- `Emergence.F7.FrozenStar.center_lower`
- `Emergence.F7.FrozenStar.no_center_value`
- `Emergence.F7.FrozenStar.no_agree_on_star`
- `Emergence.F7.FrozenStar.certificate_nonextendible`
- `Emergence.F7.fullCubeReal`
- `Emergence.F7.Native872.distinctWords`
- `Emergence.F7.Native872.certificate`
- `Emergence.F7.Native872.certificate_labels`
- `Emergence.F7.Native872.extension_lower`
- `Emergence.F7.Native872.extension_radii`
- `Emergence.F7.Native872.center_outside`
- `Emergence.F7.Native872.certificate_nonextendible`
- `Emergence.F7.Native872.auxiliary_labels`
- `Emergence.F7.Native872.forced_edits`
- `Emergence.F7.Native872.full_forced_edits`
- `Emergence.F7.Native872.Repair.certificate`
- `Emergence.F7.Native872.Repair.certificate_extra`
- `Emergence.F7.Native872.Repair.certificate_retained`
- `Emergence.F7.Native872.Repair.certificate_changes`
- `Emergence.F7.Table.pair_of_row`
- `Emergence.F7.Table.certificate`
- `Emergence.F7.Table.certificate_labels`
- `Emergence.F7.Table.injective_of_orderMask`
- `Emergence.F7.Collar.distinctWords`
- `Emergence.F7.Collar.certificate`
- `Emergence.F7.Collar.certificate_labels`
- `Emergence.F7.Collar.rows`
- `Emergence.F7.Joint.val_word`
- `Emergence.F7.Joint.separate`
- `Emergence.F7.Joint.lower`
- `Emergence.F7.Joint.forced`
- `Emergence.F7.Joint.no_joint`
- `Emergence.F7.Joint.two_word_obstruction`
- `Emergence.F7.Stage7.realize`
- `Emergence.F7.Stage7.repair`
- `Emergence.F7.Stage7.rescue`
- `Emergence.F7.Stage7.exclusion`
- `Emergence.F7.Stage7.restriction`
- `Emergence.F7.Stage7.deletions`
- `Emergence.F7.Stage7.doubled`
- `Emergence.F7.Stage7.rigidity`
- `Emergence.F7.Stage7.spectrum`
- `Emergence.F7.Stage7.nativeExtension`

## `Emergence.F7Coupled3Word` (9)

- `Emergence.F7Coupled3Word.coupled_min8_le`
- `Emergence.F7Coupled3Word.coupled3RayLowerBound_le`
- `Emergence.F7Coupled3Word.coupled3_farkas_ray_forces_parity_zero`
- `Emergence.F7Coupled3Word.f7_coupled3_ray_forces_parity_zero`
- `Emergence.F7Coupled3Word.f7Coupled3Rays9_sound`
- `Emergence.F7Coupled3Word.f7_coupled3_parity_zero_of_fired`
- `Emergence.F7Coupled3Word.f7_coupled3_control_139780_fires`
- `Emergence.F7Coupled3Word.f7_coupled3_control_139780_unconditional`
- `Emergence.F7Coupled3Word.f7_coupled3_control_neg65537_safe`

## `Emergence.F7CoupledParity` (9)

- `Emergence.F7CoupledParity.coupled_min4_le`
- `Emergence.F7CoupledParity.coupledRayLowerBound_le`
- `Emergence.F7CoupledParity.coupled_farkas_ray_forces_parity_zero`
- `Emergence.F7CoupledParity.f7_coupled_ray_forces_parity_zero`
- `Emergence.F7CoupledParity.f7CoupledRays57_sound`
- `Emergence.F7CoupledParity.f7_coupled_parity_zero_of_fired`
- `Emergence.F7CoupledParity.f7_coupled_control_398336_fires`
- `Emergence.F7CoupledParity.f7_coupled_control_398336_unconditional`
- `Emergence.F7CoupledParity.f7_coupled_control_neg65537_safe`

## `Emergence.F7Packed` (20)

- `Emergence.F7Packed.lane_pack`
- `Emergence.F7Packed.clean_eq`
- `Emergence.F7Packed.absDiff_eq`
- `Emergence.F7Packed.cost_eq`
- `Emergence.F7Packed.flags_eq`
- `Emergence.F7Packed.passes_sound`
- `Emergence.F7Packed.selected_sound`
- `Emergence.F7Packed.shift_decode`
- `Emergence.F7Packed.box_sound`
- `Emergence.F7Packed.Layout.cert`
- `Emergence.F7Packed.Sample.edges`
- `Emergence.F7Packed.Sample.bounds`
- `Emergence.F7Packed.threshold_eq`
- `Emergence.F7Packed.common_divisor`
- `Emergence.F7Packed.window`
- `Emergence.F7Packed.tail`
- `Emergence.F7Packed.thresholdCompact_eq`
- `Emergence.F7Packed.common_divisor_compact`
- `Emergence.F7Packed.window_compact`
- `Emergence.F7Packed.tail_compact`

## `Emergence.F7PackedGen` (5)

- `Emergence.F7PackedGen.passes_sound`
- `Emergence.F7PackedGen.selected_sound`
- `Emergence.F7PackedGen.box_sound`
- `Emergence.F7PackedGen.internalMaskFast_eq`
- `Emergence.F7PackedGen.cubeCert`

## `Emergence.F7Projection` (4)

- `Emergence.F7Projection.cancellation`
- `Emergence.F7Projection.even_of_vanishing`
- `Emergence.F7Projection.odd_of_span`
- `Emergence.F7Projection.projected_veto`

## `Emergence.F7ShrunkBall` (10)

- `Emergence.F7ShrunkBall.rayLowerBound_le`
- `Emergence.F7ShrunkBall.farkas_ray_forces_parity_zero`
- `Emergence.F7ShrunkBall.f7_cert_corner`
- `Emergence.F7ShrunkBall.f7_cert_pin_parity_zero`
- `Emergence.F7ShrunkBall.f7_ray_forces_parity_zero`
- `Emergence.F7ShrunkBall.f7Rays79_sound`
- `Emergence.F7ShrunkBall.f7_parity_zero_of_fired`
- `Emergence.F7ShrunkBall.f7_control_ext1035_forced`
- `Emergence.F7ShrunkBall.f7_control_tail3086_forced`
- `Emergence.F7ShrunkBall.f7_control_neg65537_safe`

## `Emergence.F7Spectrum` (14)

- `Emergence.F7Spectrum.periods`
- `Emergence.F7Spectrum.coupled_of_one`
- `Emergence.F7Spectrum.no_one`
- `Emergence.F7Spectrum.from_two`
- `Emergence.F7Spectrum.tail_of_coupled`
- `Emergence.F7Spectrum.from_six`
- `Emergence.F7Spectrum.from_three`
- `Emergence.F7Spectrum.apery`
- `Emergence.F7Spectrum.bounds`
- `Emergence.F7Spectrum.progression`
- `Emergence.F7Spectrum.membership`
- `Emergence.F7Spectrum.conductor_iff`
- `Emergence.F7Spectrum.minimum_spec`
- `Emergence.F7Spectrum.eventual_subgroups`

## `Emergence.FoldingNormalForm` (8)

- `Emergence.FoldingNormalForm.cancelCert`
- `Emergence.FoldingNormalForm.fillCert`
- `Emergence.FoldingNormalForm.cancelCert_potential_lt`
- `Emergence.FoldingNormalForm.fillCert_potential_lt`
- `Emergence.FoldingNormalForm.exists_normal`
- `Emergence.FoldingNormalForm.exists_normal_even`
- `Emergence.FoldingNormalForm.exists_cert_iff_exists_normal`
- `Emergence.FoldingNormalForm.exists_cert_iff_exists_normal_even`

## `Emergence.Fractional` (4)

- `Emergence.Fractional.finite_domination`
- `Emergence.Fractional.priced_cuts`
- `Emergence.Fractional.common_cuts`
- `Emergence.Fractional.graph_valid_real`

## `Emergence.FreeBridge` (8)

- `Emergence.FreeBridge.outside`
- `Emergence.FreeBridge.tight`
- `Emergence.FreeBridge.coupled`
- `Emergence.FreeBridge.compatible`
- `Emergence.FreeBridge.cutoff`
- `Emergence.FreeBridge.second`
- `Emergence.FreeBridge.second_one`
- `Emergence.FreeBridge.relation`

## `Emergence.Generative` (8)

- `Emergence.Generative.mixed`
- `Emergence.Generative.realizes`
- `Emergence.Generative.split_signs`
- `Emergence.Generative.change`
- `Emergence.Generative.distinct`
- `Emergence.Generative.probe`
- `Emergence.Generative.recover`
- `Emergence.Generative.classify`

## `Emergence.Graph` (6)

- `Emergence.Graph.costs_nonempty`
- `Emergence.Graph.entropy_le_cut`
- `Emergence.Graph.exists_min_cut`
- `Emergence.Graph.side_compl`
- `Emergence.Graph.cutWeight_compl`
- `Emergence.Graph.entropy_compl`

## `Emergence.HalfCore` (5)

- `Emergence.HalfCore.metric`
- `Emergence.HalfCore.choices`
- `Emergence.HalfCore.reduce`
- `Emergence.HalfCore.step`
- `Emergence.HalfCore.impossible`

## `Emergence.IshikawaRepair` (7)

- `Emergence.IshikawaRepair.intShiftExcess_convex`
- `Emergence.IshikawaRepair.box_feasible_between`
- `Emergence.IshikawaRepair.l1Ball_feasible_between`
- `Emergence.IshikawaRepair.ishikawa5EdgeOffset_zero_of_clean`
- `Emergence.IshikawaRepair.ishikawa5EdgeCut_caps_nonneg`
- `Emergence.IshikawaRepair.ishikawa5EdgeCut_exact`
- `Emergence.IshikawaRepair.ishikawa5GraphEnergy_exact`

## `Emergence.LaminarAndSemigroup` (18)

- `Emergence.LaminarAndSemigroup.laminar_full_cube_extension`
- `Emergence.LaminarAndSemigroup.laminar_full_cube_extension_agrees`
- `Emergence.LaminarAndSemigroup.laminar_full_cube_iff_realizable`
- `Emergence.LaminarAndSemigroup.qHypR_no_purifier`
- `Emergence.LaminarAndSemigroup.qHypR_injective`
- `Emergence.LaminarAndSemigroup.qHypR_card`
- `Emergence.LaminarAndSemigroup.qHyp_full_spectrum`
- `Emergence.LaminarAndSemigroup.qHyp_realizable_spectrum`
- `Emergence.LaminarAndSemigroup.qHyp_valid`
- `Emergence.LaminarAndSemigroup.q4_full_spectrum`
- `Emergence.LaminarAndSemigroup.q4_realizable_spectrum`
- `Emergence.LaminarAndSemigroup.q4_valid`
- `Emergence.LaminarAndSemigroup.intervalM6_real_polytope_iff`
- `Emergence.LaminarAndSemigroup.intervalM6_kmin_lt_dvert`
- `Emergence.LaminarAndSemigroup.r2_scale2_full_cube_of_real`
- `Emergence.LaminarAndSemigroup.r2_even_full_cube_of_any_pos`
- `Emergence.LaminarAndSemigroup.r2_even_full_cube_iff_realizable`
- `Emergence.LaminarAndSemigroup.star_m2_spectrum_principal`

## `Emergence.LevelSetDecomposition` (5)

- `Emergence.LevelSetDecomposition.convex_pos_step_le`
- `Emergence.LevelSetDecomposition.convex_neg_step_le`
- `Emergence.LevelSetDecomposition.levelSet_edge_bound`
- `Emergence.LevelSetDecomposition.graph_levelSet_decomp`
- `Emergence.LevelSetDecomposition.binary_local_min_implies_multilabel_local_min`

## `Emergence.Local95` (4)

- `Emergence.Local95.metricIn`
- `Emergence.Local95.certify`
- `Emergence.Local95.size`
- `Emergence.Local95.local_one`

## `Emergence.MMI` (3)

- `Emergence.MMI.table_contracts`
- `Emergence.MMI.table_boundary`
- `Emergence.MMI.inequality`

## `Emergence.Marked` (10)

- `Emergence.Marked.rigid`
- `Emergence.Marked.lift`
- `Emergence.Marked.scalar`
- `Emergence.Marked.integers`
- `Emergence.Marked.emb_inj`
- `Emergence.Marked.endo`
- `Emergence.Marked.localized`
- `Emergence.Marked.no_inverse`
- `Emergence.Marked.has_inverse`
- `Emergence.Marked.collision`

## `Emergence.MetricHorizon` (5)

- `Emergence.MetricHorizon.cubical_2face_slack_exclusion`
- `Emergence.MetricHorizon.unit_2face_forces_all3_tight`
- `Emergence.MetricHorizon.unit_2face_coordinate_monotone`
- `Emergence.MetricHorizon.walk_excess_lower_bound`
- `Emergence.MetricHorizon.metric_violation_vertex_cover_necessity`

## `Emergence.Minor` (4)

- `Emergence.Minor.square`
- `Emergence.Minor.vertex`
- `Emergence.Minor.denom`
- `Emergence.Minor.strict`

## `Emergence.MonotoneRounding` (8)

- `Emergence.MonotoneRounding.nearestRounding_shift_iff`
- `Emergence.MonotoneRounding.cert_rounding_shift`
- `Emergence.MonotoneRounding.edgeExcess_nonincreasing`
- `Emergence.MonotoneRounding.edgeExcess_ge_asympIntercept`
- `Emergence.MonotoneRounding.edgeExcess_permanent`
- `Emergence.MonotoneRounding.counterexample_positive_slack`
- `Emergence.MonotoneRounding.counterexample_nonpositive_intercept`
- `Emergence.MonotoneRounding.f7_submillion_conductor`

## `Emergence.NativeActive` (2)

- `Emergence.NativeActive.classify`
- `Emergence.NativeActive.four`

## `Emergence.NativeFacial` (1)

- `Emergence.NativeFacial.period_one`

## `Emergence.NativeMinor` (9)

- `Emergence.NativeMinor.combine`
- `Emergence.NativeMinor.single`
- `Emergence.NativeMinor.small`
- `Emergence.NativeMinor.box`
- `Emergence.NativeMinor.norm_eq`
- `Emergence.NativeMinor.convertStrict`
- `Emergence.NativeMinor.tight`
- `Emergence.NativeMinor.shrink`
- `Emergence.NativeMinor.tight_all`

## `Emergence.NativeTail` (6)

- `Emergence.NativeTail.projection`
- `Emergence.NativeTail.nn`
- `Emergence.NativeTail.decode`
- `Emergence.NativeTail.shifted`
- `Emergence.NativeTail.classification`
- `Emergence.NativeTail.f7`

## `Emergence.NetworkSaturation` (9)

- `Emergence.NetworkSaturation.geodesic_edge_tight`
- `Emergence.NetworkSaturation.geodesic_coord_between`
- `Emergence.NetworkSaturation.median4_lower_bound`
- `Emergence.NetworkSaturation.steiner_star_4pin_lower_bound`
- `Emergence.NetworkSaturation.steiner_star_4pin_arm_tight`
- `Emergence.NetworkSaturation.network_saturation_edge_tight`
- `Emergence.NetworkSaturation.weighted_median_arm_tight`
- `Emergence.NetworkSaturation.support_exclusion_of_pos_slack`
- `Emergence.NetworkSaturation.network_saturation_iff_holographic_saturation`

## `Emergence.OmegaBalanceBridge` (19)

- `Emergence.OmegaBalanceBridge.ultrametric_spec_sub_closed`
- `Emergence.OmegaBalanceBridge.ultrametric_no_frobenius_gap`
- `Emergence.OmegaBalanceBridge.archimedean_escape_gen23`
- `Emergence.OmegaBalanceBridge.subtractiveClosure_isSubtractive`
- `Emergence.OmegaBalanceBridge.subtractiveClosure_minimal`
- `Emergence.OmegaBalanceBridge.natSubmonoid_subtractive_iff`
- `Emergence.OmegaBalanceBridge.hyperfield_subtractive_implies_deterministic`
- `Emergence.OmegaBalanceBridge.hyperfield_nonsubtractive_zero_one_collapse`
- `Emergence.OmegaBalanceBridge.v6Tract_swap_inv`
- `Emergence.OmegaBalanceBridge.v6_additiveTract_strictly_intermediate`
- `Emergence.OmegaBalanceBridge.isUltrametric_of_nat_le_one`
- `Emergence.OmegaBalanceBridge.isUltrametric_iff_abs12`
- `Emergence.OmegaBalanceBridge.charP_implies_isUltrametric`
- `Emergence.OmegaBalanceBridge.zmod2_bare_abs2_counterexample`
- `Emergence.OmegaBalanceBridge.noSingleTarget_tier2_nogo`
- `Emergence.OmegaBalanceBridge.signPlus_iso_bool`
- `Emergence.OmegaBalanceBridge.p3_valid_nontransitive_no_negation`
- `Emergence.OmegaBalanceBridge.v4_f2_refutes_open_qtri3_k1`
- `Emergence.OmegaBalanceBridge.v4_rat_satisfies_open_qtri3_k1`

## `Emergence.OmegaCollective` (23)

- `Emergence.OmegaCollective.local_scalar`
- `Emergence.OmegaCollective.scalar_unique`
- `Emergence.OmegaCollective.local_rep`
- `Emergence.OmegaCollective.simultaneous`
- `Emergence.OmegaCollective.support_iff`
- `Emergence.OmegaCollective.cofinite_born`
- `Emergence.OmegaCollective.equivalent`
- `Emergence.OmegaCollective.onto`
- `Emergence.OmegaCollective.kernel`
- `Emergence.OmegaCollective.reconstruction`
- `Emergence.OmegaCollective.finite_support_reconstruction`
- `Emergence.OmegaCollective.same`
- `Emergence.OmegaCollective.bit_eq`
- `Emergence.OmegaCollective.bit_inter`
- `Emergence.OmegaCollective.bit_compl`
- `Emergence.OmegaCollective.idempotents`
- `Emergence.OmegaCollective.rational_injective`
- `Emergence.OmegaCollective.saturated`
- `Emergence.OmegaCollective.recover`
- `Emergence.OmegaCollective.order`
- `Emergence.OmegaCollective.commutes`
- `Emergence.OmegaCollective.reduced`
- `Emergence.OmegaCollective.units`

## `Emergence.OmegaStage3Tomography` (20)

- `Emergence.OmegaStage3Tomography.isotropicCHSHMat_psd_iff`
- `Emergence.OmegaStage3Tomography.isotropicCHSHSpec_iff_ge3_ne4`
- `Emergence.OmegaStage3Tomography.isotropicCHSHSpec_eq_closure_357`
- `Emergence.OmegaStage3Tomography.isotropicCHSHSpec_gaps`
- `Emergence.OmegaStage3Tomography.krasner_terminal_collapse`
- `Emergence.OmegaStage3Tomography.piBal_universal_assembly`
- `Emergence.OmegaStage3Tomography.vNonArch_mul`
- `Emergence.OmegaStage3Tomography.vNonArch_add_le`
- `Emergence.OmegaStage3Tomography.nonArchimedean_abs12_not_ultrametric`
- `Emergence.OmegaStage3Tomography.isUltrametric_iff_abs12_div`
- `Emergence.OmegaStage3Tomography.subtractive_implies_mTop`
- `Emergence.OmegaStage3Tomography.natSubmonoid_mTop_iff`
- `Emergence.OmegaStage3Tomography.mTop_not_implies_mLeft`
- `Emergence.OmegaStage3Tomography.mLeft_not_implies_mTop`
- `Emergence.OmegaStage3Tomography.tas_spec_add_closed`
- `Emergence.OmegaStage3Tomography.tas_transitive_subtractive`
- `Emergence.OmegaStage3Tomography.tas_boolean_dichotomy_iff_transitive`
- `Emergence.OmegaStage3Tomography.tas_closure_transformation_collapse`
- `Emergence.OmegaStage3Tomography.universal_non_monge_all_m_ge_3`
- `Emergence.OmegaStage3Tomography.m2_swap_is_monge`

## `Emergence.OmegaStage4Generative` (19)

- `Emergence.OmegaStage4Generative.BQEnd.bqEnd_natCast_eq_zero_iff`
- `Emergence.OmegaStage4Generative.BQEnd.bqEnd_subsingleton_iff`
- `Emergence.OmegaStage4Generative.torsionFree_covering_char_prime`
- `Emergence.OmegaStage4Generative.aut_not_bornologous_breaks_congruence`
- `Emergence.OmegaStage4Generative.bqEnd_Z2_noncomm`
- `Emergence.OmegaStage4Generative.pointwise_closure_descent_iff`
- `Emergence.OmegaStage4Generative.edge_lifting_alone_insufficient`
- `Emergence.OmegaStage4Generative.tolBornology_closure_comm`
- `Emergence.OmegaStage4Generative.c4_reconstruct_tcl_ne_bool_reconstruct`
- `Emergence.OmegaStage4Generative.finBorn_ZInvP_eq_inter`
- `Emergence.OmegaStage4Generative.bqEnd_Z_fin_ringEquiv_real`
- `Emergence.OmegaStage4Generative.bqEnd_ZInvP_arch_ringEquiv_real`
- `Emergence.OmegaStage4Generative.bqEnd_ZInvP_padic_ringEquiv_Qp`
- `Emergence.OmegaStage4Generative.bqEnd_ZInvP_fin_ringEquiv_prod`
- `Emergence.OmegaStage4Generative.subgroupClosure_ZInvP_trinity`
- `Emergence.OmegaStage4Generative.dynamic_tomography_bornology`
- `Emergence.OmegaStage4Generative.p4star_level2_positivstellensatz_identity`
- `Emergence.OmegaStage4Generative.p4star_lp_barycenter_feasible`
- `Emergence.OmegaStage4Generative.p4star_k1_integer_unsat`

## `Emergence.OmegaStage5StructuralInformation` (20)

- `Emergence.OmegaStage5StructuralInformation.primeBorn_saturated`
- `Emergence.OmegaStage5StructuralInformation.finite_prime_saturated_classification`
- `Emergence.OmegaStage5StructuralInformation.bqEnd_ZInvPSet_ringEquiv_prod`
- `Emergence.OmegaStage5StructuralInformation.primeBorn_inclusion_induces_ringHom`
- `Emergence.OmegaStage5StructuralInformation.infinite_prime_classification_counterexample`
- `Emergence.OmegaStage5StructuralInformation.pGPlusFinBorn_saturated`
- `Emergence.OmegaStage5StructuralInformation.char_m_for_all_m_ge_2`
- `Emergence.OmegaStage5StructuralInformation.bqEnd_free_Bm_ringEquiv_calkin`
- `Emergence.OmegaStage5StructuralInformation.calkinRing_noncomm_and_nilpotent`
- `Emergence.OmegaStage5StructuralInformation.covBornGen_minimal`
- `Emergence.OmegaStage5StructuralInformation.joint_info_rapid_growth_b1`
- `Emergence.OmegaStage5StructuralInformation.multiway_joint_information_threshold`
- `Emergence.OmegaStage5StructuralInformation.global_exactification_ringEquiv`
- `Emergence.OmegaStage5StructuralInformation.exactifiable_iff_defect_subgroup_bounded`
- `Emergence.OmegaStage5StructuralInformation.archimedean_half_not_exactifiable`
- `Emergence.OmegaStage5StructuralInformation.subgroupInterior_le_self_le_closure`
- `Emergence.OmegaStage5StructuralInformation.subgroupInterior_eq_self_iff_saturated`
- `Emergence.OmegaStage5StructuralInformation.inverse_tomography_indistinguishable_distinct_bornologies`
- `Emergence.OmegaStage5StructuralInformation.universal_open_slab_level2_positivstellensatz`
- `Emergence.OmegaStage5StructuralInformation.universal_open_slab_bool_unsat_and_lp_feasible`

## `Emergence.OmegaStage6` (15)

- `Emergence.OmegaStage6.survives_mono`
- `Emergence.OmegaStage6.empty_fails`
- `Emergence.OmegaStage6.regroup_meet`
- `Emergence.OmegaStage6.realize_clauses`
- `Emergence.OmegaStage6.universal_survival`
- `Emergence.OmegaStage6.bounded_mod`
- `Emergence.OmegaStage6.strict_of_sat`
- `Emergence.OmegaStage6.sat_iff_bounded_strict`
- `Emergence.OmegaStage6.strict_separation`
- `Emergence.OmegaStage6.generators_mem`
- `Emergence.OmegaStage6.generators_span`
- `Emergence.OmegaStage6.finite_vanish`
- `Emergence.OmegaStage6.infinite_survival`
- `Emergence.OmegaStage6.mandatory_clause`
- `Emergence.OmegaStage6.sat_iff_all_strict`

## `Emergence.ParityKirszbraun` (6)

- `Emergence.ParityKirszbraun.r2_parity_kirszbraun_step`
- `Emergence.ParityKirszbraun.r2_fin2_extend_to_full_cube`
- `Emergence.ParityKirszbraun.r2_mod2Balanced_full_cube_of_pinLipschitz`
- `Emergence.ParityKirszbraun.r2_mod2Balanced_xa_iff`
- `Emergence.ParityKirszbraun.r2_mod2Balanced_pinLipschitz_k1`
- `Emergence.ParityKirszbraun.unbalanced_r2_k1_extension_fails`

## `Emergence.ParityLocking` (18)

- `Emergence.ParityLocking.tauM_le`
- `Emergence.ParityLocking.tauM_dist_self`
- `Emergence.ParityLocking.tauM_parity_flip`
- `Emergence.ParityLocking.tauM_lipschitz`
- `Emergence.ParityLocking.tauM_not_involution_of_ge_two`
- `Emergence.ParityLocking.l1_add_kdist_mod_two`
- `Emergence.ParityLocking.strict_slack_of_opposite_parity`
- `Emergence.ParityLocking.pin_parity_zero_of_mod2Balanced`
- `Emergence.ParityLocking.pin_parity_zero_of_even_scale`
- `Emergence.ParityLocking.parityLockCert_locked`
- `Emergence.ParityLocking.exists_cert_iff_exists_checkerboard_cert`
- `Emergence.ParityLocking.exists_cert_iff_exists_checkerboard_cert_even`
- `Emergence.ParityLocking.checkerboard_spectrum_eq`
- `Emergence.ParityLocking.box_corner_pinball_linear`
- `Emergence.ParityLocking.box_corner_pinball_linear_int`
- `Emergence.ParityLocking.unit_edge_tight_of_checkerboard`
- `Emergence.ParityLocking.parityLockCert_equivariant`
- `Emergence.ParityLocking.parity_not_universal_witness`

## `Emergence.ParityStructure` (14)

- `Emergence.ParityStructure.l1Dist_mod_two`
- `Emergence.ParityStructure.edge_l1Dist_parity`
- `Emergence.ParityStructure.tight_edge_preserves_parity`
- `Emergence.ParityStructure.same_parity_excess_even`
- `Emergence.ParityStructure.unit_edge_tight_of_same_parity`
- `Emergence.ParityStructure.odd_slack_forces_parity_flip`
- `Emergence.ParityStructure.even_shift_preserves_parity`
- `Emergence.ParityStructure.pin_parity_zero_of_origin_tight`
- `Emergence.ParityStructure.pair_slack_parity`
- `Emergence.ParityStructure.shrunk_ball_forces_parity_zero`
- `Emergence.ParityStructure.coupled_pair_forces_parity_zero`
- `Emergence.ParityStructure.coupled_triple_forces_parity_zero`
- `Emergence.ParityStructure.pin_sign_forces_monotone`
- `Emergence.ParityStructure.two_pin_signs_force_coord_eq`

## `Emergence.Phase49Backlog` (14)

- `Emergence.Phase49Backlog.inSemigroup34_add`
- `Emergence.Phase49Backlog.one_not_in_semigroup34`
- `Emergence.Phase49Backlog.two_not_in_semigroup34`
- `Emergence.Phase49Backlog.corrected_min_scale_range`
- `Emergence.Phase49Backlog.U_not_in_C2_plus_C2`
- `Emergence.Phase49Backlog.U_not_in_C1_plus_C3`
- `Emergence.Phase49Backlog.odd_mem_spec_iff`
- `Emergence.Phase49Backlog.even_mem_spec_iff`
- `Emergence.Phase49Backlog.inMonoid_add`
- `Emergence.Phase49Backlog.defect_one_mem_monoid`
- `Emergence.Phase49Backlog.defect_one_irreducible`
- `Emergence.Phase49Backlog.c2AverageCert_equivariant`
- `Emergence.Phase49Backlog.c3CosetSumCert_equivariant_rot`
- `Emergence.Phase49Backlog.f7_two_dvd_of_z2_equivariant`

## `Emergence.Phase50CoupledRigidity` (12)

- `Emergence.Phase50CoupledRigidity.f7_coupled_orbit_sum_compat`
- `Emergence.Phase50CoupledRigidity.f7_full_orbit_sum_s3_equivariant`
- `Emergence.Phase50CoupledRigidity.size1_preimage_unique`
- `Emergence.Phase50CoupledRigidity.size3_preimage_boxed`
- `Emergence.Phase50CoupledRigidity.size6_transport_integral_preimage_iff`
- `Emergence.Phase50CoupledRigidity.size2_torsion_no_int_preimage`
- `Emergence.Phase50CoupledRigidity.abs_add_add_abs_sub`
- `Emergence.Phase50CoupledRigidity.reflection_max_bound`
- `Emergence.Phase50CoupledRigidity.reflection_box_bound`
- `Emergence.Phase50CoupledRigidity.joint_network_saturation_edge_tight`
- `Emergence.Phase50CoupledRigidity.tangent_step_slack_iff`
- `Emergence.Phase50CoupledRigidity.convex_every_small_step_strict_slack`

## `Emergence.Phase51ArithmeticCompletion` (11)

- `Emergence.Phase51ArithmeticCompletion.coprime_subgroup_period_transfer`
- `Emergence.Phase51ArithmeticCompletion.f7_c3_period_eq_three_mul`
- `Emergence.Phase51ArithmeticCompletion.height_3_6_period_decision`
- `Emergence.Phase51ArithmeticCompletion.period_four_implies_kmin_four`
- `Emergence.Phase51ArithmeticCompletion.modular_obstruction_divisibility`
- `Emergence.Phase51ArithmeticCompletion.quantitative_slack_avg_lower_bound`
- `Emergence.Phase51ArithmeticCompletion.convex_group_avg_tight_iff`
- `Emergence.Phase51ArithmeticCompletion.joint_sum_slack_zero_iff_all_tight`
- `Emergence.Phase51ArithmeticCompletion.joint_min_slack_pos_of_each_pos`
- `Emergence.Phase51ArithmeticCompletion.polyhedral_linearized_tangent_cone_iff`
- `Emergence.Phase51ArithmeticCompletion.full_hypercube4_scale1_tight_scale2_slack`

## `Emergence.Phase52IntegralLifting` (15)

- `Emergence.Phase52IntegralLifting.exists_relint_lattice_point`
- `Emergence.Phase52IntegralLifting.mem_span_cone_iff_implicit_eq`
- `Emergence.Phase52IntegralLifting.lattice_inter_span_eq_diff`
- `Emergence.Phase52IntegralLifting.span_to_active_dir_shift`
- `Emergence.Phase52IntegralLifting.lattice_incompat_counterexample`
- `Emergence.Phase52IntegralLifting.c3_decode`
- `Emergence.Phase52IntegralLifting.c3_dir_edge_l1_iff`
- `Emergence.Phase52IntegralLifting.f7_c3_ref_exists_from_h4`
- `Emergence.Phase52IntegralLifting.f7_c3_active_height_end_to_end`
- `Emergence.Phase52IntegralLifting.nonunit_pivot_elim_sound`
- `Emergence.Phase52IntegralLifting.outer_lattice_divisibility_transfer`
- `Emergence.Phase52IntegralLifting.fh01_torsion_free_s3_global_obstruction`
- `Emergence.Phase52IntegralLifting.fh02_balanced_purifier_pinned_hei_integer_rigidity`
- `Emergence.Phase52IntegralLifting.r5_extreme_in_sac5`
- `Emergence.Phase52IntegralLifting.purified_sa_zero_party_decouples`

## `Emergence.Phase53GlobalCompatibility` (8)

- `Emergence.Phase53GlobalCompatibility.universal_eq_transfers_to_active_dir`
- `Emergence.Phase53GlobalCompatibility.universal_le_active_transfers_to_active_dir`
- `Emergence.Phase53GlobalCompatibility.tree_gluing_three_regions`
- `Emergence.Phase53GlobalCompatibility.cyclic_three_region_pairwise_compatible_globally_empty`
- `Emergence.Phase53GlobalCompatibility.depth_L_chain_no_uniform_local_bound`
- `Emergence.Phase53GlobalCompatibility.realized_4_5_contraction_spectrum`
- `Emergence.Phase53GlobalCompatibility.realized_4_5_gaps_and_tail`
- `Emergence.Phase53GlobalCompatibility.matched_pair_claw4_vs_tet4_separation`

## `Emergence.Phase54ArbitraryN` (5)

- `Emergence.Phase54ArbitraryN.tree_gluing_arbitrary_tree`
- `Emergence.Phase54ArbitraryN.octahedron_Q_full_dim_kmin2`
- `Emergence.Phase54ArbitraryN.weighted_cube_Cm_unbounded_period_gap`
- `Emergence.Phase54ArbitraryN.cyclic_I2k1_c2k1_allones_forced`
- `Emergence.Phase54ArbitraryN.cyclic_I2k1_superbalanced`

## `Emergence.Phase55ArithmeticResidues` (19)

- `Emergence.Phase55ArithmeticResidues.reference_splitting_active_rows`
- `Emergence.Phase55ArithmeticResidues.l1_tie_splitting_at_sum`
- `Emergence.Phase55ArithmeticResidues.height0_residue_iff_active_dir`
- `Emergence.Phase55ArithmeticResidues.weakened_reference_splitting_counterexample`
- `Emergence.Phase55ArithmeticResidues.f7_c3_height0_residue_end_to_end`
- `Emergence.Phase55ArithmeticResidues.exists_relint_cone_lattice_point`
- `Emergence.Phase55ArithmeticResidues.residue_image_closed_neg_mod`
- `Emergence.Phase55ArithmeticResidues.modular_residue_image_eq_span_lattice`
- `Emergence.Phase55ArithmeticResidues.uf_identification_quotient_lifting_sound`
- `Emergence.Phase55ArithmeticResidues.bao_odd_cyclic_contraction_isometry`
- `Emergence.Phase55ArithmeticResidues.n6_line14_superbalanced_fh02_witness`
- `Emergence.Phase55ArithmeticResidues.checkN6Superbalanced_sound`
- `Emergence.Phase55ArithmeticResidues.checkN6F1_sound`
- `Emergence.Phase55ArithmeticResidues.checkN6F2_sound`
- `Emergence.Phase55ArithmeticResidues.n6_line14_rt_graph_valid`
- `Emergence.Phase55ArithmeticResidues.n6_line14_superbalanced_fh02_witness_complete`
- `Emergence.Phase55ArithmeticResidues.tree_gluing_modular_separator_obstruction`
- `Emergence.Phase55ArithmeticResidues.syn_two_region_local_k1_global_k2`
- `Emergence.Phase55ArithmeticResidues.syn_l1_contraction_local_k1_global_k2`

## `Emergence.Phase56LocalAffineSpectra` (13)

- `Emergence.Phase56LocalAffineSpectra.exists_finset_gcd_of_nonempty_pos`
- `Emergence.Phase56LocalAffineSpectra.subsemigroup_eventually_all_multiples_of_gcd`
- `Emergence.Phase56LocalAffineSpectra.subadditive_deficit_eventually_periodic_of_mem_Sopt`
- `Emergence.Phase56LocalAffineSpectra.marked_deficit_sharp_period_iff_gcd_dvd`
- `Emergence.Phase56LocalAffineSpectra.weightedEdgeDist_add_le`
- `Emergence.Phase56LocalAffineSpectra.missing_scale_period_shrinkage_pinnedSystem`
- `Emergence.Phase56LocalAffineSpectra.minimal_scale2_joint_collapse_V7_R2`
- `Emergence.Phase56LocalAffineSpectra.implicitEq_reference_invariant`
- `Emergence.Phase56LocalAffineSpectra.active_dir_nonempty_iff_mem_height_image`
- `Emergence.Phase56LocalAffineSpectra.dual_divisibility_cert_sound`
- `Emergence.Phase56LocalAffineSpectra.uf_zero_obstruction_barrier`
- `Emergence.Phase56LocalAffineSpectra.d56_08_integer_dual_D1_insufficient`
- `Emergence.Phase56LocalAffineSpectra.f7_c3_subsystem_divisibility_period_bridge`

## `Emergence.Phase57HigherOrderCompatibility` (16)

- `Emergence.Phase57HigherOrderCompatibility.marked_complex_downward_closed`
- `Emergence.Phase57HigherOrderCompatibility.marked_complex_cross_scale_inter`
- `Emergence.Phase57HigherOrderCompatibility.collapseSpec_gcd_dvd_of_subset`
- `Emergence.Phase57HigherOrderCompatibility.marked_complex_sharp_period_iff_lcm_dvd`
- `Emergence.Phase57HigherOrderCompatibility.marked_complex_lcm_eq_lcm_maximal`
- `Emergence.Phase57HigherOrderCompatibility.star_family_P_full_collapse_iff_even`
- `Emergence.Phase57HigherOrderCompatibility.star_family_proper_subset_all_scales`
- `Emergence.Phase57HigherOrderCompatibility.star_family_P_prime_full_collapse_all_scales`
- `Emergence.Phase57HigherOrderCompatibility.odd_cyclic_I2k1_universal_edge_isometry`
- `Emergence.Phase57HigherOrderCompatibility.i5_edge_isometric_nonunique_witness`
- `Emergence.Phase57HigherOrderCompatibility.cube_edge_displacement_zero_curl_iff_potential`
- `Emergence.Phase57HigherOrderCompatibility.punctured_q3_zero_curl_nonintegrable`
- `Emergence.Phase57HigherOrderCompatibility.universal_edge_isometry_dual_sound`
- `Emergence.Phase57HigherOrderCompatibility.hypercube_even_pins_minus_one_d_ge_4_unique_id`
- `Emergence.Phase57HigherOrderCompatibility.hypercube_even_pins_minus_one_d_ge_4_full_cube_unique_and_isometric`
- `Emergence.Phase57HigherOrderCompatibility.n6_line14_complete_facet_certificate`

## `Emergence.Phase57Line14Cert` (1)

- `Emergence.Phase57Line14Cert.n6_line14_facet_63_linearIndependent_and_saturated`

## `Emergence.Profile` (10)

- `Emergence.Profile.compress`
- `Emergence.Profile.saturation`
- `Emergence.Profile.loss`
- `Emergence.Profile.countable`
- `Emergence.Profile.native`
- `Emergence.Profile.union_iff`
- `Emergence.Profile.signs`
- `Emergence.Profile.preserve`
- `Emergence.Profile.detection`
- `Emergence.Profile.unbounded`

## `Emergence.Progression` (9)

- `Emergence.Progression.addition`
- `Emergence.Progression.walks`
- `Emergence.Progression.cancelQ`
- `Emergence.Progression.radial`
- `Emergence.Progression.arch`
- `Emergence.Progression.automatic`
- `Emergence.Progression.error_iff`
- `Emergence.Progression.recover`
- `Emergence.Progression.arch_maps`

## `Emergence.QubitPath` (11)

- `Emergence.QubitPath.evolve_unitary`
- `Emergence.QubitPath.evolve_commutes_energy`
- `Emergence.QubitPath.energy_expectation`
- `Emergence.QubitPath.disagreement_pseudometric`
- `Emergence.QubitPath.bell_distance`
- `Emergence.QubitPath.step_pure`
- `Emergence.QubitPath.marginal_step`
- `Emergence.QubitPath.one_tick_indistinguishable`
- `Emergence.QubitPath.traceA_local`
- `Emergence.QubitPath.no_signal_one_tick`
- `Emergence.QubitPath.two_tick_transfer`

## `Emergence.R3GlobalObstruction` (22)

- `Emergence.R3GlobalObstruction.hadamardA3_sum_zero`
- `Emergence.R3GlobalObstruction.hadamardA3_parity_congruence`
- `Emergence.R3GlobalObstruction.hadamardA3_l1_eq_linf`
- `Emergence.R3GlobalObstruction.qDom_injective`
- `Emergence.R3GlobalObstruction.qDom_mod2Balanced`
- `Emergence.R3GlobalObstruction.qDom_valid`
- `Emergence.R3GlobalObstruction.qDom_realCert`
- `Emergence.R3GlobalObstruction.qDom_even_of_realizable_cert`
- `Emergence.R3GlobalObstruction.qDom_even_of_full_cert`
- `Emergence.R3GlobalObstruction.qDom_no_scale1_realizable`
- `Emergence.R3GlobalObstruction.qDom_spectrum_eq_even`
- `Emergence.R3GlobalObstruction.qDom_realizable_spectrum_eq_even`
- `Emergence.R3GlobalObstruction.bonusR4_mod2Balanced`
- `Emergence.R3GlobalObstruction.bonusR4_valid`
- `Emergence.R3GlobalObstruction.bonusR4_even_of_realizable_cert`
- `Emergence.R3GlobalObstruction.bonusR4_no_scale1_realizable`
- `Emergence.R3GlobalObstruction.bonusR4_spectrum_eq_even`
- `Emergence.R3GlobalObstruction.bonusR4_realizable_spectrum_eq_even`
- `Emergence.R3GlobalObstruction.reynoldsAvg_dot_eq`
- `Emergence.R3GlobalObstruction.reynoldsAvg_mem_polytope`
- `Emergence.R3GlobalObstruction.reynolds_orbit_empty_slab_sound`
- `Emergence.R3GlobalObstruction.reynolds_orbit_singleton_slab_sound`

## `Emergence.R3ParityBarrier` (7)

- `Emergence.R3ParityBarrier.r3_parity_corner_dist_lt_two`
- `Emergence.R3ParityBarrier.r3_parity_real_to_int_step`
- `Emergence.R3ParityBarrier.r3_mod2Balanced_one_step_real_to_counts`
- `Emergence.R3ParityBarrier.revMMI_superbalanced`
- `Emergence.R3ParityBarrier.revMMI_mod2Balanced`
- `Emergence.R3ParityBarrier.r3_pinLipschitz_not_sufficient_for_realCert`
- `Emergence.R3ParityBarrier.r4_one_point_real_to_int_fails`

## `Emergence.R3Tri3Obstruction` (12)

- `Emergence.R3Tri3Obstruction.qTri3_injective`
- `Emergence.R3Tri3Obstruction.qTri3_mod2Balanced`
- `Emergence.R3Tri3Obstruction.qTri3_scale2_cert`
- `Emergence.R3Tri3Obstruction.qTri3_scale3_cert`
- `Emergence.R3Tri3Obstruction.qTri3_valid`
- `Emergence.R3Tri3Obstruction.qTri3_realCert`
- `Emergence.R3Tri3Obstruction.qTri3_band_of_realizable_cert`
- `Emergence.R3Tri3Obstruction.qTri3_no_scale1_realizable`
- `Emergence.R3Tri3Obstruction.qTri3_no_scale1_full`
- `Emergence.R3Tri3Obstruction.qTri3_spectrum_eq_gen23`
- `Emergence.R3Tri3Obstruction.qTri3_realizable_spectrum_eq_gen23`
- `Emergence.R3Tri3Obstruction.qTri3_daff_eq_one`

## `Emergence.RationalRepair` (1)

- `Emergence.RationalRepair.hull`

## `Emergence.Reconstruction` (236)

- `Emergence.Reconstruction.entropy_eq_of_sim`
- `Emergence.Reconstruction.perm_equiv`
- `Emergence.Reconstruction.zero_equiv`
- `Emergence.Reconstruction.parallel_equiv`
- `Emergence.Reconstruction.pendant_equiv`
- `Emergence.Reconstruction.series_equiv`
- `Emergence.Reconstruction.delta_equiv`
- `Emergence.Reconstruction.lift_equiv`
- `Emergence.Reconstruction.relabel_equiv`
- `Emergence.Reconstruction.triangle_star`
- `Emergence.Reconstruction.quartet_equiv`
- `Emergence.Reconstruction.quartet_equiv'`
- `Emergence.Reconstruction.star_quartet_tie`
- `Emergence.Reconstruction.flip_equiv`
- `Emergence.Reconstruction.entropy_le_of_sim`
- `Emergence.Reconstruction.quartet_le_star`
- `Emergence.Reconstruction.quartet_mono`
- `Emergence.Reconstruction.star_quartet_iff`
- `Emergence.Reconstruction.tie_needed`
- `Emergence.Reconstruction.heavy_equiv`
- `Emergence.Reconstruction.Among.avoids`
- `Emergence.Reconstruction.y_elim`
- `Emergence.Reconstruction.cutWeight_cast`
- `Emergence.Reconstruction.entropy_cast`
- `Emergence.Reconstruction.equiv_of_nat`
- `Emergence.Reconstruction.NonConfluent.vectors`
- `Emergence.Reconstruction.NonConfluent.nat_equal`
- `Emergence.Reconstruction.NonConfluent.equiv`
- `Emergence.Reconstruction.NonConfluent.control`
- `Emergence.Reconstruction.NonConfluent.deletion_at_A`
- `Emergence.Reconstruction.OneVertex.entropy_one`
- `Emergence.Reconstruction.OneVertex.core`
- `Emergence.Reconstruction.OneVertex.unique_in_chamber`
- `Emergence.Reconstruction.OneVertex.Boundary.nat_equal`
- `Emergence.Reconstruction.OneVertex.Boundary.equiv`
- `Emergence.Reconstruction.OneVertex.Boundary.strict_needed`
- `Emergence.Reconstruction.OneVertex.chamber_nonempty`
- `Emergence.Reconstruction.Q2.nat_equal`
- `Emergence.Reconstruction.Q2.equiv`
- `Emergence.Reconstruction.Q2.star_in_chamber`
- `Emergence.Reconstruction.Q2.control`
- `Emergence.Reconstruction.entropy_bulkfree`
- `Emergence.Reconstruction.term_mmi`
- `Emergence.Reconstruction.mmi_bulkfree`
- `Emergence.Reconstruction.no_bulkfree`
- `Emergence.Reconstruction.Q2.shape`
- `Emergence.Reconstruction.Q2.H_eq`
- `Emergence.Reconstruction.Q2.chamber`
- `Emergence.Reconstruction.Q2.not_unique_reduced`
- `Emergence.Reconstruction.Q2.canonical`
- `Emergence.Reconstruction.PairLight.unique_pair_light`
- `Emergence.Reconstruction.PairLight.absorb`
- `Emergence.Reconstruction.PairLight.absorb_second`
- `Emergence.Reconstruction.PairLight.bridge`
- `Emergence.Reconstruction.PairLight.unique_in_chamber'`
- `Emergence.Reconstruction.ChamberKernel.ent_sub`
- `Emergence.Reconstruction.ChamberKernel.elim`
- `Emergence.Reconstruction.ChamberKernel.suff`
- `Emergence.Reconstruction.ChamberKernel.kernel_iff`
- `Emergence.Reconstruction.ChamberKernel.kernel_of_family`
- `Emergence.Reconstruction.ChamberKernel.transfer_mem`
- `Emergence.Reconstruction.ChamberKernel.kernel_iff_dominant`
- `Emergence.Reconstruction.ChamberKernel.heavy_inter`
- `Emergence.Reconstruction.ChamberKernel.star_or_triangle`
- `Emergence.Reconstruction.ChamberKernel.heavy_star_or_triangle`
- `Emergence.Reconstruction.OneVertexN.entropy_eq`
- `Emergence.Reconstruction.OneVertexN.fibre_iff`
- `Emergence.Reconstruction.ChamberDim.param_mem`
- `Emergence.Reconstruction.ChamberDim.param_inj`
- `Emergence.Reconstruction.ChamberDim.param_surj`
- `Emergence.Reconstruction.ChamberDim.muL_eq_sum`
- `Emergence.Reconstruction.ChamberDim.sigL_eq_sum`
- `Emergence.Reconstruction.ChamberDim.paramD_mem`
- `Emergence.Reconstruction.ChamberDim.paramD_inj`
- `Emergence.Reconstruction.ChamberDim.paramD_surj`
- `Emergence.Reconstruction.ChamberDim.card_heavy_le`
- `Emergence.Reconstruction.ChamberDim.singleton_needed`
- `Emergence.Reconstruction.ChamberDim.pair_needed`
- `Emergence.Reconstruction.ChamberRank.card_le_of_witnesses`
- `Emergence.Reconstruction.ChamberRank.family_card`
- `Emergence.Reconstruction.ChamberRank.family_sufficient`
- `Emergence.Reconstruction.ChamberRank.card_le_of_sufficient`
- `Emergence.Reconstruction.ChamberRank.family_smallest`
- `Emergence.Reconstruction.ChamberRank.familyD_sufficient`
- `Emergence.Reconstruction.ChamberRank.singletonD_needed`
- `Emergence.Reconstruction.ChamberRank.pairD_needed`
- `Emergence.Reconstruction.ChamberRank.card_le_of_sufficientD`
- `Emergence.Reconstruction.ChamberRank.finrank_K`
- `Emergence.Reconstruction.ChamberRank.finrank_K_dominant`
- `Emergence.Reconstruction.Q4b.checkNode_sound`
- `Emergence.Reconstruction.Q4b.unique_of_check`
- `Emergence.Reconstruction.Q4b.infeasible_of_check`
- `Emergence.Reconstruction.Q4b.checkTop_sound`
- `Emergence.Reconstruction.Q4b.unique_of_top`
- `Emergence.Reconstruction.Q4b.infeasible_of_top`
- `Emergence.Reconstruction.Q4b.realizes_segment`
- `Emergence.Reconstruction.Q4b.Ray9NU.ray9_family`
- `Emergence.Reconstruction.Q4b.Ray9NU.ray9_injective`
- `Emergence.Reconstruction.Q4b.Ray16NU.nonunique`
- `Emergence.Reconstruction.Q4b.Ray17NU.nonunique`
- `Emergence.Reconstruction.Q4b.Ray18NU.nonunique`
- `Emergence.Reconstruction.Q4b.Ray2.unique`
- `Emergence.Reconstruction.Q4b.Ray3.unique`
- `Emergence.Reconstruction.Q4b.Ray4.unique`
- `Emergence.Reconstruction.Q4b.Ray5.unique`
- `Emergence.Reconstruction.Q4b.Ray6.unique`
- `Emergence.Reconstruction.Q4b.Ray7.unique`
- `Emergence.Reconstruction.Q4b.Ray8.unique`
- `Emergence.Reconstruction.Q4b.Ray11.unique`
- `Emergence.Reconstruction.Q4b.Ray13.unique`
- `Emergence.Reconstruction.Q4b.Ray14.unique`
- `Emergence.Reconstruction.Q4b.Ray15.unique`
- `Emergence.Reconstruction.Q4b.Ray2Lower.infeasible`
- `Emergence.Reconstruction.Q4b.Ray3Lower.infeasible`
- `Emergence.Reconstruction.Q4b.Ray4Lower.infeasible`
- `Emergence.Reconstruction.Q4b.Ray5Lower.infeasible`
- `Emergence.Reconstruction.Q4b.Ray6Lower.infeasible`
- `Emergence.Reconstruction.Q4b.Ray7Lower.infeasible`
- `Emergence.Reconstruction.Q4b.Ray8Lower.infeasible`
- `Emergence.Reconstruction.Q4b.Ray9Lower.infeasible`
- `Emergence.Reconstruction.Q4b.Ray10Lower.infeasible`
- `Emergence.Reconstruction.Q4b.Ray11Lower.infeasible`
- `Emergence.Reconstruction.Q4b.Ray12Lower.infeasible`
- `Emergence.Reconstruction.Q4b.Ray13Lower.infeasible`
- `Emergence.Reconstruction.Q4b.Ray14Lower.infeasible`
- `Emergence.Reconstruction.Q4b.Ray15Lower.infeasible`
- `Emergence.Reconstruction.Q4b.Ray16Lower.infeasible`
- `Emergence.Reconstruction.Q4b.Ray17Lower.infeasible`
- `Emergence.Reconstruction.Q4b.Ray18Lower.infeasible`
- `Emergence.Reconstruction.Q4b.Ray19Lower.infeasible`
- `Emergence.Reconstruction.EI021.main`
- `Emergence.Reconstruction.EI021.min_Psi`
- `Emergence.Reconstruction.EI021Model.EI021_model`
- `Emergence.Reconstruction.EI021Model.EI021_completeness`
- `Emergence.Reconstruction.EI029.EI029_part1_slack`
- `Emergence.Reconstruction.EI029.EI029_part2`
- `Emergence.Reconstruction.EI029.Bn_c`
- `Emergence.Reconstruction.EI029H.hierarchy`
- `Emergence.Reconstruction.EI029H.hierarchy_sharp`
- `Emergence.Reconstruction.EI029H.rArity_eq`
- `Emergence.Reconstruction.EI029H.NC_eps_sharp`
- `Emergence.Reconstruction.EI029H.NC_agreeUpTo_two`
- `Emergence.Reconstruction.EI055CheckerSound.farkas_leaf`
- `Emergence.Reconstruction.EI055CheckerSound.symm_transport`
- `Emergence.Reconstruction.EI055CheckerSound.symm_infeasible`
- `Emergence.Reconstruction.EI055CheckerSound.valid_sound`
- `Emergence.Reconstruction.EI059Closure.cut_submodular`
- `Emergence.Reconstruction.EI059Closure.cut_compl`
- `Emergence.Reconstruction.EI059Closure.lattice_closure`
- `Emergence.Reconstruction.EI059Closure.sa_edge_zero`
- `Emergence.Reconstruction.EI042Anchor.M1_eq_M_iff`
- `Emergence.Reconstruction.EI042Anchor.anchor_iff`
- `Emergence.Reconstruction.EI042Anchor.M1_eq_M_iff₂`
- `Emergence.Reconstruction.EI042Anchor.anchor_iff₂`
- `Emergence.Reconstruction.EI049Witness.one_vertex_data`
- `Emergence.Reconstruction.EI049Witness.not_collapsed`
- `Emergence.Reconstruction.EI049Witness.control_ne`
- `Emergence.Reconstruction.Q4b.Ray10NU.nonunique`
- `Emergence.Reconstruction.Q4b.Ray19NU.nonunique`
- `Emergence.Reconstruction.Q4b.Ray12NU.nonunique`
- `Emergence.Reconstruction.EI065Cert.cut_submod`
- `Emergence.Reconstruction.EI065Cert.closure_step`
- `Emergence.Reconstruction.EI065Cert.sa_zero`
- `Emergence.Reconstruction.EI065Cert.leaf_sound`
- `Emergence.Reconstruction.EI065Cert.run_sound`
- `Emergence.Reconstruction.EI065Cert.no_realization`
- `Emergence.Reconstruction.EI065Cert.no_realization_of_accept`
- `Emergence.Reconstruction.EI065Cert.control_bad_leaf_rejected`
- `Emergence.Reconstruction.EI065Cert.control_empty_cert_rejected`
- `Emergence.Reconstruction.EI065Cert.control_sa_violation_accepted`
- `Emergence.Reconstruction.EI065Cert.control_sa_violation_corrupted_rejected`
- `Emergence.Reconstruction.EI065Cert.contract_singleton`
- `Emergence.Reconstruction.EI065Cert.icnf_exists`
- `Emergence.Reconstruction.EI065Cert.realizes_pullback_perm`
- `Emergence.Reconstruction.EI065Cert.no_realization_icnf`
- `Emergence.Reconstruction.EI065Cert.no_realization_icnf_of_accept`
- `Emergence.Reconstruction.EI065Cert.control_icnf_symm_accepted`
- `Emergence.Reconstruction.EI065Cert.control_symm_bad_pT_rejected`
- `Emergence.Reconstruction.EI065Cert.control_symm_nonbij_pI_rejected`
- `Emergence.Reconstruction.EI065Cert.control_icnf_missing_root_rejected`
- `Emergence.Reconstruction.EI065Cert.control_icnf_corrupted_rT_rejected`
- `Emergence.Reconstruction.Q4b.EI065Bridge.q4b_realizes_to_ei065`
- `Emergence.Reconstruction.Q4b.EI065Bridge.q4b_no_realization_of_acceptICNF`
- `Emergence.Reconstruction.Q4b.EI065Bridge.q4b_realizes_mono`
- `Emergence.Reconstruction.Q4b.EI065Bridge.q4b_no_realization_le_of_acceptICNF`
- `Emergence.Reconstruction.Q4b.Ray19LowerK3.no_realization_k3`
- `Emergence.Reconstruction.Q4b.Ray19LowerK3.no_realization_le_3`
- `Emergence.Reconstruction.Q4b.Ray12LowerK4.no_realization_k4`
- `Emergence.Reconstruction.Q4b.Ray12LowerK4.no_realization_le_4`
- `Emergence.Reconstruction.Q4b.K3RankDeficit.cut_add_smul`
- `Emergence.Reconstruction.Q4b.K3RankDeficit.pairs3_length`
- `Emergence.Reconstruction.Q4b.K3RankDeficit.pairs3_nodup`
- `Emergence.Reconstruction.Q4b.K3RankDeficit.nonunique_of_strict_cut_ker`
- `Emergence.Reconstruction.Q4b.K3RankDeficit.k3_tie_free_open_support_nonunique`
- `Emergence.Reconstruction.SubmodularCrossing.ind_submod_eq`
- `Emergence.Reconstruction.SubmodularCrossing.cut_submod_eq`
- `Emergence.Reconstruction.SubmodularCrossing.ei065_r5_crossing_zero`
- `Emergence.Reconstruction.SubmodularCrossing.cut_crossing_row_identity`
- `Emergence.Reconstruction.SubmodularCrossing.q4b_xor_submod_eq`
- `Emergence.Reconstruction.SubmodularCrossing.q4b_submod_sat_row_identity`
- `Emergence.Reconstruction.SubmodularCrossing.q4b_zero_mi_row_identity`
- `Emergence.Reconstruction.SubmodularCrossing.q4b_zero_mi_row_identity_compl`
- `Emergence.Reconstruction.SubmodularCrossing.q4b_rank_deficit_nonunique_of_row_deps`
- `Emergence.Reconstruction.SubmodularCrossing.q4b_zero_mi_rank_deficit_nonunique`
- `Emergence.Reconstruction.SubmodularCrossing.q4b_support_unlock_nonunique`
- `Emergence.Reconstruction.SubmodularCrossing.contraction_tight_forces_level_cut_tight`
- `Emergence.Reconstruction.SubmodularCrossing.contraction_interior_value_forces_cut_tie`
- `Emergence.Reconstruction.BipolarPQStiemke.rt_cut_submod_eq`
- `Emergence.Reconstruction.BipolarPQStiemke.rt_cut_submod`
- `Emergence.Reconstruction.BipolarPQStiemke.minCut_mem_interval`
- `Emergence.Reconstruction.BipolarPQStiemke.bipolar_r1_monotone`
- `Emergence.Reconstruction.BipolarPQStiemke.bipolar_compl_swap`
- `Emergence.Reconstruction.BipolarPQStiemke.bipolar_strong_disjoint`
- `Emergence.Reconstruction.BipolarPQStiemke.bipolar_r3_submod_sat`
- `Emergence.Reconstruction.BipolarPQStiemke.counterexample_w3111_refutes_naive_meet_and_compl`
- `Emergence.Reconstruction.BipolarPQStiemke.counterexample_purifier_tie_refutes_pure_sigma_minus`
- `Emergence.Reconstruction.BipolarPQStiemke.bipolar_pq_real_level_cut_min`
- `Emergence.Reconstruction.BipolarPQStiemke.bipolar_pq_freeze_minCutInf`
- `Emergence.Reconstruction.BipolarPQStiemke.bipolar_pq_freeze_outside_minCutSup`
- `Emergence.Reconstruction.BipolarPQStiemke.bipolar_pq_freeze_poset_mono`
- `Emergence.Reconstruction.BipolarPQStiemke.bipolar_pq_freeze_pq_block`
- `Emergence.Reconstruction.BipolarPQStiemke.bipolar_pq_freeze_counts_cert`
- `Emergence.Reconstruction.BipolarPQStiemke.r5_forced_cut_modularity_on_supp`
- `Emergence.Reconstruction.BipolarPQStiemke.bipolar_pq_stiemke_nonunique`
- `Emergence.Reconstruction.BipolarPQStiemke.bipolar_pq_stiemke_requires_rank_deficit`
- `Emergence.Reconstruction.BirkhoffLinearization.rt_pos_edge_birkhoff_comparable`
- `Emergence.Reconstruction.BirkhoffLinearization.vertex_pq_monotone_real`
- `Emergence.Reconstruction.BirkhoffLinearization.tight_graph_pos_edge_contraction_eq`
- `Emergence.Reconstruction.BirkhoffLinearization.birkhoff_edge_linearization_real`
- `Emergence.Reconstruction.BirkhoffLinearization.birkhoff_edge_linearization_counts`
- `Emergence.Reconstruction.BirkhoffQuotient.multiPQLe_monotone_real`
- `Emergence.Reconstruction.BirkhoffQuotient.multiPQSCC_eq_real`
- `Emergence.Reconstruction.BirkhoffQuotient.multiPQLe_monotone_counts`
- `Emergence.Reconstruction.BirkhoffQuotient.multiPQSCC_eq_counts`
- `Emergence.Reconstruction.BirkhoffQuotient.countsCert_satisfies_birkhoffQuotientBase`
- `Emergence.Reconstruction.BirkhoffQuotient.birkhoffQuotient_chvatalFlow_refutes_counts`

## `Emergence.RelationalMaps` (3)

- `Emergence.RelationalMaps.ext`
- `Emergence.RelationalMaps.extend`
- `Emergence.RelationalMaps.covariance`

## `Emergence.Residue` (5)

- `Emergence.Residue.saturated`
- `Emergence.Residue.uniform`
- `Emergence.Residue.reduction`
- `Emergence.Residue.residue`
- `Emergence.Residue.quantitative`

## `Emergence.RoundingStar` (7)

- `Emergence.RoundingStar.scale`
- `Emergence.RoundingStar.twice`
- `Emergence.RoundingStar.parity`
- `Emergence.RoundingStar.no_round`
- `Emergence.RoundingStar.no_offset`
- `Emergence.RoundingStar.twiceX`
- `Emergence.RoundingStar.release`

## `Emergence.SignedStar` (6)

- `Emergence.SignedStar.expand`
- `Emergence.SignedStar.atPin`
- `Emergence.SignedStar.balance`
- `Emergence.SignedStar.outside`
- `Emergence.SignedStar.forced`
- `Emergence.SignedStar.four_only`

## `Emergence.Slack` (7)

- `Emergence.Slack.add`
- `Emergence.Slack.move`
- `Emergence.Slack.difference`
- `Emergence.Slack.kernel`
- `Emergence.Slack.conductor`
- `Emergence.Slack.tail`
- `Emergence.Slack.infinite_failure`

## `Emergence.SpectrumBound` (2)

- `Emergence.SpectrumBound.bounded`
- `Emergence.SpectrumBound.f7_bound`

## `Emergence.SplitSix` (6)

- `Emergence.SplitSix.bound`
- `Emergence.SplitSix.tight`
- `Emergence.SplitSix.tie`
- `Emergence.SplitSix.wall`
- `Emergence.SplitSix.impossible`
- `Emergence.SplitSix.no_four`

## `Emergence.Star` (2)

- `Emergence.Star.entropy_vector`
- `Emergence.Star.mmi_slack_two`

## `Emergence.StarSpectrum` (14)

- `Emergence.StarSpectrum.starZ_realizable`
- `Emergence.StarSpectrum.distance_starZ_pin`
- `Emergence.StarSpectrum.star_full_cube_iff_polytope`
- `Emergence.StarSpectrum.star_realizable_iff_polytope`
- `Emergence.StarSpectrum.star_full_cube_iff_realizable`
- `Emergence.StarSpectrum.star_valid_of_polytope`
- `Emergence.StarSpectrum.paired_coin_weighing_spectrum`
- `Emergence.StarSpectrum.djN_eq`
- `Emergence.StarSpectrum.dj_full_spectrum`
- `Emergence.StarSpectrum.dj_realizable_spectrum`
- `Emergence.StarSpectrum.dj_valid`
- `Emergence.StarSpectrum.dj_rhs_card_bounds`
- `Emergence.StarSpectrum.dj_rhs_injective`
- `Emergence.StarSpectrum.unbounded_kmin_star`

## `Emergence.SubmodularRepair` (7)

- `Emergence.SubmodularRepair.shiftEdgeEnergy_submodular`
- `Emergence.SubmodularRepair.submodularEdgeCut_caps_nonneg`
- `Emergence.SubmodularRepair.submodularEdgeCut_exact`
- `Emergence.SubmodularRepair.shiftGraphEnergy_submodular_cut`
- `Emergence.SubmodularRepair.fusion_non_submodular_counterexample`
- `Emergence.SubmodularRepair.qpboEdgeCut_caps_nonneg`
- `Emergence.SubmodularRepair.qpboEdgeCut_exact`

## `Emergence.SuperbalancedR3Rigidity` (11)

- `Emergence.SuperbalancedR3Rigidity.balanced_geodesic_support_counts`
- `Emergence.SuperbalancedR3Rigidity.balanced_geodesic_support_real`
- `Emergence.SuperbalancedR3Rigidity.balanced_inclusion_capacity_counts`
- `Emergence.SuperbalancedR3Rigidity.balanced_inclusion_capacity_real`
- `Emergence.SuperbalancedR3Rigidity.balanced_overlap_law_counts`
- `Emergence.SuperbalancedR3Rigidity.balanced_overlap_law_real`
- `Emergence.SuperbalancedR3Rigidity.balanced_antipodal_disjoint_counts`
- `Emergence.SuperbalancedR3Rigidity.superbalanced_r3_trivial_of_realCert`
- `Emergence.SuperbalancedR3Rigidity.superbalanced_r3_trivial`
- `Emergence.SuperbalancedR3Rigidity.superbalanced_r3_requires_valid`
- `Emergence.SuperbalancedR3Rigidity.superbalanced_r4_nontrivial_mmi`

## `Emergence.SuperbalancedScaling` (20)

- `Emergence.SuperbalancedScaling.eS_step_le_one`
- `Emergence.SuperbalancedScaling.eS_full_cube_cert`
- `Emergence.SuperbalancedScaling.eS_valid`
- `Emergence.SuperbalancedScaling.sb_lhs_weights_pos`
- `Emergence.SuperbalancedScaling.sb_primitive_coeff_one`
- `Emergence.SuperbalancedScaling.sbJ_injective`
- `Emergence.SuperbalancedScaling.sb_rhs_injective`
- `Emergence.SuperbalancedScaling.sb_superbalanced`
- `Emergence.SuperbalancedScaling.sb_zPrime_realizable`
- `Emergence.SuperbalancedScaling.sb_lower_bound`
- `Emergence.SuperbalancedScaling.sb_upper_bound_full_cube`
- `Emergence.SuperbalancedScaling.sb_full_spectrum`
- `Emergence.SuperbalancedScaling.sb_realizable_spectrum`
- `Emergence.SuperbalancedScaling.sb_valid`
- `Emergence.SuperbalancedScaling.djHat_full_spectrum`
- `Emergence.SuperbalancedScaling.djHat_realizable_spectrum`
- `Emergence.SuperbalancedScaling.djHat_superbalanced`
- `Emergence.SuperbalancedScaling.djHat_valid`
- `Emergence.SuperbalancedScaling.weighing_matrix_superbalanced_spectrum`
- `Emergence.SuperbalancedScaling.weighing_matrix_superbalanced_valid`

## `Emergence.SymFlatTreeAndStarHadamard` (10)

- `Emergence.SymFlatTreeAndStarHadamard.starHadamard_spans_sign_rows`
- `Emergence.SymFlatTreeAndStarHadamard.starHadamard_integral_iff_half_DR`
- `Emergence.SymFlatTreeAndStarHadamard.l1_torsion_radius_parity_upper`
- `Emergence.SymFlatTreeAndStarHadamard.l1_torsion_radius_sharp`
- `Emergence.SymFlatTreeAndStarHadamard.symFlatTree_sound`
- `Emergence.SymFlatTreeAndStarHadamard.reynolds_emptySlab_leaf`
- `Emergence.SymFlatTreeAndStarHadamard.f7_ustar_exact_values`
- `Emergence.SymFlatTreeAndStarHadamard.f7_ustar_sum_678_eq_4k`
- `Emergence.SymFlatTreeAndStarHadamard.f7_scale1_wlog_x8_eq_two`
- `Emergence.SymFlatTreeAndStarHadamard.f7_scale1_wlog_x8_eq_two_and_x7_le_x6`

## `Emergence.TargetedFacialReduction` (5)

- `Emergence.TargetedFacialReduction.active_add`
- `Emergence.TargetedFacialReduction.refine`
- `Emergence.TargetedFacialReduction.combine`
- `Emergence.TargetedFacialReduction.consecutive`
- `Emergence.TargetedFacialReduction.period_one`

## `Emergence.U6` (9)

- `Emergence.U6.L_injective`
- `Emergence.U6.bell_zero`
- `Emergence.U6.z_realizable`
- `Emergence.U6.even_of_cert`
- `Emergence.U6.u6_realizable_2`
- `Emergence.U6.u6_full_2`
- `Emergence.U6.u6_full_spectrum`
- `Emergence.U6.u6_realizable_spectrum`
- `Emergence.U6.u6_inequality`

## `Emergence.UniversalSemigroupSpectrum` (19)

- `Emergence.UniversalSemigroupSpectrum.inSubmonoid_iff_mem_closure`
- `Emergence.UniversalSemigroupSpectrum.cert_of_inSubmonoid`
- `Emergence.UniversalSemigroupSpectrum.qHat_lhs_weights_pos`
- `Emergence.UniversalSemigroupSpectrum.qHat_rhs_weights_pos`
- `Emergence.UniversalSemigroupSpectrum.qHat_primitive_coeff_one`
- `Emergence.UniversalSemigroupSpectrum.qHat_lhs_injective`
- `Emergence.UniversalSemigroupSpectrum.qHat_rhs_injective`
- `Emergence.UniversalSemigroupSpectrum.qHat_lhs_rhs_disjoint`
- `Emergence.UniversalSemigroupSpectrum.qHat_connected_nonpadded`
- `Emergence.UniversalSemigroupSpectrum.qHat_superbalanced`
- `Emergence.UniversalSemigroupSpectrum.qHat_zPrime_realizable`
- `Emergence.UniversalSemigroupSpectrum.qHat_lower_bound`
- `Emergence.UniversalSemigroupSpectrum.qHat_full_spectrum`
- `Emergence.UniversalSemigroupSpectrum.qHat_realizable_spectrum`
- `Emergence.UniversalSemigroupSpectrum.qHat_full_eq_realizable_spectrum`
- `Emergence.UniversalSemigroupSpectrum.qHat_valid`
- `Emergence.UniversalSemigroupSpectrum.qHat_2_3_spectrum`
- `Emergence.UniversalSemigroupSpectrum.qHat_2_3_realizable_spectrum`
- `Emergence.UniversalSemigroupSpectrum.c2sp_valid`

## `Emergence.Weighted` (11)

- `Emergence.Weighted.cut_identity`
- `Emergence.Weighted.full_covered`
- `Emergence.Weighted.sound_on`
- `Emergence.Weighted.sound`
- `Emergence.Weighted.scale_iff`
- `Emergence.Weighted.rational_scale_iff`
- `Emergence.Weighted.signed_rational_sound`
- `Emergence.Weighted.integer_scale_iff`
- `Emergence.Weighted.cut_submodular`
- `Emergence.Weighted.realizable_covered`
- `Emergence.Weighted.boolean_scale_iff`
