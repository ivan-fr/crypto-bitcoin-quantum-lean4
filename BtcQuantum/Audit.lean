import BtcQuantum.Main

/-!
# BtcQuantum.Audit

Machine-checked `#print axioms` audit across all 169 core theorems in
`crypto-bitcoin-quantum-lean4` (`v1.0.0`). Every theorem MUST depend strictly
on standard Lean 4.37.0 axioms (`propext`, `Classical.choice`, `Quot.sound`) or none.
-/

-- 1. Linear32 (11 theorems)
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

-- 8. BitcoinHashes (7 theorems)
#print axioms BtcQuantum.sha256_nist_empty
#print axioms BtcQuantum.sha256_nist_abc
#print axioms BtcQuantum.sha256_nist_448bit
#print axioms BtcQuantum.ripemd160_empty
#print axioms BtcQuantum.ripemd160_abc
#print axioms BtcQuantum.bitcoin_genesis_header_sha256d
#print axioms BtcQuantum.satoshi_genesis_pubkey_hash160

-- 9. Secp256k1NAF (17 theorems)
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

-- 10. BitcoinQLDPCModel (9 theorems)
#print axioms BtcQuantum.qldpc_phys_per_logical_exact
#print axioms BtcQuantum.qldpc_memory_compression_ratios
#print axioms BtcQuantum.qldpc_kd2_over_n_frontier
#print axioms BtcQuantum.bzg2026_low_gate_24h_footprints
#print axioms BtcQuantum.bzg2026_low_gate_24h_speedups
#print axioms BtcQuantum.bzg2026_low_gate_10min_factory_dominance
#print axioms BtcQuantum.bzg2026_low_qubit_footprints
#print axioms BtcQuantum.grover_bitcoin_pow_resilience
#print axioms BtcQuantum.grover_bitcoin_hash160_resilience

-- 11. Main (4 master theorems)
#print axioms BtcQuantum.master_sha256_linear_records
#print axioms BtcQuantum.master_quantum_gadgets_and_genesis_hashes
#print axioms BtcQuantum.master_secp256k1_naf_modular
#print axioms BtcQuantum.master_bitcoin_qldpc_and_grover
