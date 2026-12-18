import BtcQuantum.Main

/-!
# BtcQuantum.Audit

Machine-checked `#print axioms` audit across all 232 core theorems in
`crypto-bitcoin-quantum-lean4` (`v1.2.1`). Every theorem MUST depend strictly
on standard Lean 4.37.0 axioms (`propext`, `Classical.choice`, `Quot.sound`) or none.
-/

-- 1. Linear32 (14 theorems)
#print axioms BtcQuantum.rotr32_xor
#print axioms BtcQuantum.shr32_xor
#print axioms BtcQuantum.bigSigma0_xor
#print axioms BtcQuantum.bigSigma1_xor
#print axioms BtcQuantum.smallSigma0_xor
#print axioms BtcQuantum.smallSigma1_xor
#print axioms BtcQuantum.applyCnot_xor
#print axioms BtcQuantum.applyCnotList_xor
#print axioms BtcQuantum.applyPerm_xor
#print axioms BtcQuantum.evalLinearCircuit_xor
#print axioms BtcQuantum.linear32_eq_of_basis
#print axioms BtcQuantum.linear32_comp_id_of_basis
#print axioms BtcQuantum.linear32_eq_of_checkBasis32
#print axioms BtcQuantum.linear32_comp_id_of_checkBasis32

-- 2. Records.BigSigma0 (23 theorems)
#print axioms BtcQuantum.Records.BigSigma0.minCnot_cnot_count
#print axioms BtcQuantum.Records.BigSigma0.minCnot_quantum_depth
#print axioms BtcQuantum.Records.BigSigma0.minCnot_valid_wires
#print axioms BtcQuantum.Records.BigSigma0.minCnot_valid_perm
#print axioms BtcQuantum.Records.BigSigma0.minCnot_correct
#print axioms BtcQuantum.Records.BigSigma0.minDepth_cnot_count
#print axioms BtcQuantum.Records.BigSigma0.minDepth_quantum_depth
#print axioms BtcQuantum.Records.BigSigma0.minDepth_valid_wires
#print axioms BtcQuantum.Records.BigSigma0.minDepth_valid_perm
#print axioms BtcQuantum.Records.BigSigma0.minDepth_correct
#print axioms BtcQuantum.Records.BigSigma0.strictIdMinCnot_cnot_count
#print axioms BtcQuantum.Records.BigSigma0.strictIdMinCnot_quantum_depth
#print axioms BtcQuantum.Records.BigSigma0.strictIdMinCnot_valid_wires
#print axioms BtcQuantum.Records.BigSigma0.strictIdMinCnot_correct
#print axioms BtcQuantum.Records.BigSigma0.strictIdMinDepth_cnot_count
#print axioms BtcQuantum.Records.BigSigma0.strictIdMinDepth_quantum_depth
#print axioms BtcQuantum.Records.BigSigma0.strictIdMinDepth_valid_wires
#print axioms BtcQuantum.Records.BigSigma0.strictIdMinDepth_correct
#print axioms BtcQuantum.Records.BigSigma0.invStrictId_cnot_count
#print axioms BtcQuantum.Records.BigSigma0.invStrictId_quantum_depth
#print axioms BtcQuantum.Records.BigSigma0.invStrictId_valid_wires
#print axioms BtcQuantum.Records.BigSigma0.invStrictId_left_inv
#print axioms BtcQuantum.Records.BigSigma0.invStrictId_right_inv

-- 3. Records.BigSigma1 (23 theorems)
#print axioms BtcQuantum.Records.BigSigma1.minCnot_cnot_count
#print axioms BtcQuantum.Records.BigSigma1.minCnot_quantum_depth
#print axioms BtcQuantum.Records.BigSigma1.minCnot_valid_wires
#print axioms BtcQuantum.Records.BigSigma1.minCnot_valid_perm
#print axioms BtcQuantum.Records.BigSigma1.minCnot_correct
#print axioms BtcQuantum.Records.BigSigma1.minDepth_cnot_count
#print axioms BtcQuantum.Records.BigSigma1.minDepth_quantum_depth
#print axioms BtcQuantum.Records.BigSigma1.minDepth_valid_wires
#print axioms BtcQuantum.Records.BigSigma1.minDepth_valid_perm
#print axioms BtcQuantum.Records.BigSigma1.minDepth_correct
#print axioms BtcQuantum.Records.BigSigma1.strictIdMinCnot_cnot_count
#print axioms BtcQuantum.Records.BigSigma1.strictIdMinCnot_quantum_depth
#print axioms BtcQuantum.Records.BigSigma1.strictIdMinCnot_valid_wires
#print axioms BtcQuantum.Records.BigSigma1.strictIdMinCnot_correct
#print axioms BtcQuantum.Records.BigSigma1.strictIdMinDepth_cnot_count
#print axioms BtcQuantum.Records.BigSigma1.strictIdMinDepth_quantum_depth
#print axioms BtcQuantum.Records.BigSigma1.strictIdMinDepth_valid_wires
#print axioms BtcQuantum.Records.BigSigma1.strictIdMinDepth_correct
#print axioms BtcQuantum.Records.BigSigma1.invStrictId_cnot_count
#print axioms BtcQuantum.Records.BigSigma1.invStrictId_quantum_depth
#print axioms BtcQuantum.Records.BigSigma1.invStrictId_valid_wires
#print axioms BtcQuantum.Records.BigSigma1.invStrictId_left_inv
#print axioms BtcQuantum.Records.BigSigma1.invStrictId_right_inv

-- 4. Records.SmallSigma0 (23 theorems)
#print axioms BtcQuantum.Records.SmallSigma0.minCnot_cnot_count
#print axioms BtcQuantum.Records.SmallSigma0.minCnot_quantum_depth
#print axioms BtcQuantum.Records.SmallSigma0.minCnot_valid_wires
#print axioms BtcQuantum.Records.SmallSigma0.minCnot_valid_perm
#print axioms BtcQuantum.Records.SmallSigma0.minCnot_correct
#print axioms BtcQuantum.Records.SmallSigma0.minDepth_cnot_count
#print axioms BtcQuantum.Records.SmallSigma0.minDepth_quantum_depth
#print axioms BtcQuantum.Records.SmallSigma0.minDepth_valid_wires
#print axioms BtcQuantum.Records.SmallSigma0.minDepth_valid_perm
#print axioms BtcQuantum.Records.SmallSigma0.minDepth_correct
#print axioms BtcQuantum.Records.SmallSigma0.strictIdMinCnot_cnot_count
#print axioms BtcQuantum.Records.SmallSigma0.strictIdMinCnot_quantum_depth
#print axioms BtcQuantum.Records.SmallSigma0.strictIdMinCnot_valid_wires
#print axioms BtcQuantum.Records.SmallSigma0.strictIdMinCnot_correct
#print axioms BtcQuantum.Records.SmallSigma0.strictIdMinDepth_cnot_count
#print axioms BtcQuantum.Records.SmallSigma0.strictIdMinDepth_quantum_depth
#print axioms BtcQuantum.Records.SmallSigma0.strictIdMinDepth_valid_wires
#print axioms BtcQuantum.Records.SmallSigma0.strictIdMinDepth_correct
#print axioms BtcQuantum.Records.SmallSigma0.invStrictId_cnot_count
#print axioms BtcQuantum.Records.SmallSigma0.invStrictId_quantum_depth
#print axioms BtcQuantum.Records.SmallSigma0.invStrictId_valid_wires
#print axioms BtcQuantum.Records.SmallSigma0.invStrictId_left_inv
#print axioms BtcQuantum.Records.SmallSigma0.invStrictId_right_inv

-- 5. Records.SmallSigma1 (23 theorems)
#print axioms BtcQuantum.Records.SmallSigma1.minCnot_cnot_count
#print axioms BtcQuantum.Records.SmallSigma1.minCnot_quantum_depth
#print axioms BtcQuantum.Records.SmallSigma1.minCnot_valid_wires
#print axioms BtcQuantum.Records.SmallSigma1.minCnot_valid_perm
#print axioms BtcQuantum.Records.SmallSigma1.minCnot_correct
#print axioms BtcQuantum.Records.SmallSigma1.minDepth_cnot_count
#print axioms BtcQuantum.Records.SmallSigma1.minDepth_quantum_depth
#print axioms BtcQuantum.Records.SmallSigma1.minDepth_valid_wires
#print axioms BtcQuantum.Records.SmallSigma1.minDepth_valid_perm
#print axioms BtcQuantum.Records.SmallSigma1.minDepth_correct
#print axioms BtcQuantum.Records.SmallSigma1.strictIdMinCnot_cnot_count
#print axioms BtcQuantum.Records.SmallSigma1.strictIdMinCnot_quantum_depth
#print axioms BtcQuantum.Records.SmallSigma1.strictIdMinCnot_valid_wires
#print axioms BtcQuantum.Records.SmallSigma1.strictIdMinCnot_correct
#print axioms BtcQuantum.Records.SmallSigma1.strictIdMinDepth_cnot_count
#print axioms BtcQuantum.Records.SmallSigma1.strictIdMinDepth_quantum_depth
#print axioms BtcQuantum.Records.SmallSigma1.strictIdMinDepth_valid_wires
#print axioms BtcQuantum.Records.SmallSigma1.strictIdMinDepth_correct
#print axioms BtcQuantum.Records.SmallSigma1.invStrictId_cnot_count
#print axioms BtcQuantum.Records.SmallSigma1.invStrictId_quantum_depth
#print axioms BtcQuantum.Records.SmallSigma1.invStrictId_valid_wires
#print axioms BtcQuantum.Records.SmallSigma1.invStrictId_left_inv
#print axioms BtcQuantum.Records.SmallSigma1.invStrictId_right_inv

-- 6. Sha256LinearRecords (9 theorems)
#print axioms BtcQuantum.sha256_linear_sum4_min_cnot
#print axioms BtcQuantum.sha256_linear_sum4_min_depth_cnot
#print axioms BtcQuantum.sha256_linear_sum4_strict_id_min_cnot
#print axioms BtcQuantum.sha256_linear_sum4_strict_id_min_depth_cnot
#print axioms BtcQuantum.sha256_block_min_cnot_eq
#print axioms BtcQuantum.sha256_block_min_cnot_dominates_oop_and_plu
#print axioms BtcQuantum.sha256_block_strict_id_dominates_plu
#print axioms BtcQuantum.sha256d_linear_cnot_rollups
#print axioms BtcQuantum.sha256_linear_quantum_depth_speedups

-- 7. QuantumSemantics (17 theorems)
#print axioms BtcQuantum.gidney_and_td1_correct
#print axioms BtcQuantum.gidney_and_compact_correct
#print axioms BtcQuantum.gidney_and_uncompute_born_half_both_branches
#print axioms BtcQuantum.sha256_ch_1bit_td1_correct
#print axioms BtcQuantum.sha256_ch_1bit_uncompute_correct
#print axioms BtcQuantum.sha256_maj_1bit_td1_correct
#print axioms BtcQuantum.sha256_maj_1bit_uncompute_correct
#print axioms BtcQuantum.ripemd160_f0_1bit_correct
#print axioms BtcQuantum.ripemd160_f1_1bit_correct
#print axioms BtcQuantum.ripemd160_f2_1bit_correct
#print axioms BtcQuantum.ripemd160_f3_1bit_correct
#print axioms BtcQuantum.ripemd160_f4_1bit_correct
#print axioms BtcQuantum.gidney_mod4_adder_td1_exhaustive_256x8
#print axioms BtcQuantum.mod32_adder_compact_vs_td1
#print axioms BtcQuantum.sha256_round_csa_exact_composition
#print axioms BtcQuantum.sha256_1block_csa_rollup_and_baselines
#print axioms BtcQuantum.bitcoin_hash_primitives_rollups

-- 8. LargeCircuitFunctional (21 theorems)
#print axioms BtcQuantum.exact_gidneyAndTd1_sound
#print axioms BtcQuantum.exact_gidneyAndCompact_sound
#print axioms BtcQuantum.exact_gidneyAndUncomp_sound
#print axioms BtcQuantum.gidney_compositional_soundness_general
#print axioms BtcQuantum.gidney_compositional_soundness
#print axioms BtcQuantum.gidney_carry_step_eq
#print axioms BtcQuantum.nat_add_testBit_eq
#print axioms BtcQuantum.gidney_ripple_adder_universal
#print axioms BtcQuantum.gidney_mod32_adders_universal_all_2pow64
#print axioms BtcQuantum.sha256_ch32_gidney_universal
#print axioms BtcQuantum.sha256_maj32_gidney_universal
#print axioms BtcQuantum.csa32_universal
#print axioms BtcQuantum.sha256_t1_csa_5term_universal
#print axioms BtcQuantum.sha256_round_csa_algebraic_universal
#print axioms BtcQuantum.runBitmask_flatten
#print axioms BtcQuantum.sha256_round_csa_td1_uncomp_count
#print axioms BtcQuantum.gidney_mod32_adders_concrete_samples
#print axioms BtcQuantum.sha256_round_csa_td1_nist_abc_round0
#print axioms BtcQuantum.sha256_round_csa_td1_genesis_round0
#print axioms BtcQuantum.sha256_round_csa_td1_quantum_abc_all_2pow62_branches
#print axioms BtcQuantum.sha256_round_csa_td1_quantum_genesis_all_2pow62_branches

-- 8b. UniversalSha256Oracle (38 theorems: concrete 926-q ∀ 2^320 × 2^62, 256-bit Bitcoin Core PoW ≤ comparator & Grover oracles)
#print axioms BtcQuantum.stepBitmask_frame
#print axioms BtcQuantum.runBitmask_frame
#print axioms BtcQuantum.stepBitmask_embed
#print axioms BtcQuantum.runBitmask_embed
#print axioms BtcQuantum.concrete_ch32_gates_universal
#print axioms BtcQuantum.concrete_maj32_gates_universal
#print axioms BtcQuantum.concrete_csa32_gates_universal
#print axioms BtcQuantum.applyCnotList_reverse_inv
#print axioms BtcQuantum.applyPerm_getLsbD
#print axioms BtcQuantum.runBitmask_shiftedCnotList
#print axioms BtcQuantum.emitCpa32_eq_mapWires
#print axioms BtcQuantum.concrete_gidney_mod32_adder_universal
#print axioms BtcQuantum.runBitmask_emitCpa32_universal
#print axioms BtcQuantum.sha256_round_csa_td1_concrete_universal
#print axioms BtcQuantum.sha256_round_csa_td1_quantum_universal_all_2pow320_x_2pow62
#print axioms BtcQuantum.pow_valid_lt
#print axioms BtcQuantum.pow_valid_eq
#print axioms BtcQuantum.pow_valid_gt
#print axioms BtcQuantum.pow_valid_iff_not_gt
#print axioms BtcQuantum.btcHashToPoWNat_lt_pow256
#print axioms BtcQuantum.btcHashLeTarget_three_cases
#print axioms BtcQuantum.gidney_comparator_le_zero_t_overhead
#print axioms BtcQuantum.gidney_comparator_le_universal
#print axioms BtcQuantum.gidney_comparator_le_256_bitcoin_pow_universal
#print axioms BtcQuantum.gidney_comparator_le_256_quantum_universal
#print axioms BtcQuantum.bennett_mirror_exact_cancel
#print axioms BtcQuantum.bennett_mirror_exact_cancel_right
#print axioms BtcQuantum.QSuperpos.bennett_grover_phase_oracle_universal
#print axioms BtcQuantum.sha256RoundConcreteWorkMask_universal
#print axioms BtcQuantum.sha256RevForward64_universal
#print axioms BtcQuantum.sha256RevUncompute64_restores_all_zeros
#print axioms BtcQuantum.grover_sha256_phase_oracle_universal
#print axioms BtcQuantum.grover_bitcoin_sha256d_midstate_oracle_universal
#print axioms BtcQuantum.grover_bitcoin_sha256d_oracle_universal
#print axioms BtcQuantum.grover_bitcoin_sha256d_oracle_boundary_cases
#print axioms BtcQuantum.sha256CompressBVFast_eq
#print axioms BtcQuantum.sha256_bv_nist_abc_and_genesis_certified
#print axioms BtcQuantum.grover_oracle_resource_rollups

-- 9. BitcoinHashes (7 theorems)
#print axioms BtcQuantum.sha256_nist_empty
#print axioms BtcQuantum.sha256_nist_abc
#print axioms BtcQuantum.sha256_nist_448bit
#print axioms BtcQuantum.ripemd160_empty
#print axioms BtcQuantum.ripemd160_abc
#print axioms BtcQuantum.bitcoin_genesis_header_sha256d
#print axioms BtcQuantum.satoshi_genesis_pubkey_hash160

-- 10. Secp256k1NAF (17 theorems)
#print axioms BtcQuantum.p_secp_pos
#print axioms BtcQuantum.p_secp_hex_eq
#print axioms BtcQuantum.c_secp_eq_decimal
#print axioms BtcQuantum.c_secp_pos_binary_eq
#print axioms BtcQuantum.c_secp_canonical_naf_eq
#print axioms BtcQuantum.two256_eq_p_plus_c
#print axioms BtcQuantum.secp256k1_fold_mod_eq
#print axioms BtcQuantum.secp256k1_two_stage_reduction_exact
#print axioms BtcQuantum.secp256k1_two_stage_reduction_lt
#print axioms BtcQuantum.secp256k1_add_mod_exact
#print axioms BtcQuantum.secp256k1_double_mod_exact
#print axioms BtcQuantum.secp256k1_G_on_curve
#print axioms BtcQuantum.secp256k1_2G_on_curve
#print axioms BtcQuantum.secp256k1_2G_doubling_verified
#print axioms BtcQuantum.secp256k1_naf_fold_t_saving
#print axioms BtcQuantum.secp256k1_reduce512_tdepth_speedup
#print axioms BtcQuantum.secp256k1_doublemodp_savings

-- 11. BitcoinQLDPCModel (12 theorems)
#print axioms BtcQuantum.qldpc_phys_per_logical_exact
#print axioms BtcQuantum.qldpc_memory_compression_ratios
#print axioms BtcQuantum.qldpc_kd2_over_n_frontier
#print axioms BtcQuantum.bzg2026_low_gate_24h_footprints
#print axioms BtcQuantum.bzg2026_low_gate_24h_speedups
#print axioms BtcQuantum.bzg2026_low_gate_10min_factory_dominance
#print axioms BtcQuantum.bzg2026_low_qubit_footprints
#print axioms BtcQuantum.machinPiOver4_interval_valid
#print axioms BtcQuantum.machinPiOver4_bracket_pow40
#print axioms BtcQuantum.machinPiOver4_bracket_pow80
#print axioms BtcQuantum.grover_bitcoin_pow_resilience
#print axioms BtcQuantum.grover_bitcoin_hash160_resilience

-- 12. Main (5 master theorems)
#print axioms BtcQuantum.master_sha256_linear_records
#print axioms BtcQuantum.master_quantum_gadgets_and_genesis_hashes
#print axioms BtcQuantum.master_secp256k1_naf_modular
#print axioms BtcQuantum.master_bitcoin_qldpc_and_grover
#print axioms BtcQuantum.master_universal_concrete_926q_and_grover_oracles
