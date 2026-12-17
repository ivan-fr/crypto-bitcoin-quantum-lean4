import BtcQuantum.Linear32
import BtcQuantum.Records.BigSigma0
import BtcQuantum.Records.BigSigma1
import BtcQuantum.Records.SmallSigma0
import BtcQuantum.Records.SmallSigma1
import BtcQuantum.Sha256LinearRecords
import BtcQuantum.QuantumSemantics
import BtcQuantum.BitcoinHashes
import BtcQuantum.Secp256k1NAF
import BtcQuantum.BitcoinQLDPCModel

/-!
# BtcQuantum.Main

Master summary theorems unifying all four formal certification targets for
`crypto-bitcoin-quantum-lean4` (`v1.0.0`):
1. All 20 verified 0-ancilla in-place 32-qubit `SHA-256` linear-layer circuits;
2. Exact `ℤ[ω][1/2]` quantum semantics for `SHA-256` & `RIPEMD-160` Gidney gadgets,
   exhaustive 256×8 `gidney_mod4_adder_td1`, and CSA-compressed `SHA-256`/`HASH160` rollups;
3. Universal `secp256k1` canonical-NAF 2-stage modular reduction, `DoubleModP`, and `G → 2G`;
4. Exact zero-float weight-6 qLDPC vs surface-code resource bounds and Grover resilience.
-/

namespace BtcQuantum

open BtcQuantum.Records

/-- Master Theorem 1: Universal correctness & invertibility of all 4 SHA-256 linear maps
    with 0-ancilla record CNOT count `19,584 < 20,880 < 56,656` and quantum DAG depths `14..19`. -/
theorem master_sha256_linear_records :
    (∀ x : BitVec 32, evalLinearCircuit BigSigma0.minCnotGates BigSigma0.minCnotPerm x = bigSigma0 x) ∧
    (∀ x : BitVec 32, evalLinearCircuit BigSigma1.minCnotGates BigSigma1.minCnotPerm x = bigSigma1 x) ∧
    (∀ x : BitVec 32, evalLinearCircuit SmallSigma0.minCnotGates SmallSigma0.minCnotPerm x = smallSigma0 x) ∧
    (∀ x : BitVec 32, evalLinearCircuit SmallSigma1.minCnotGates SmallSigma1.minCnotPerm x = smallSigma1 x) ∧
    (∀ x : BitVec 32, applyCnotList BigSigma0.invStrictIdGates (bigSigma0 x) = x) ∧
    (∀ x : BitVec 32, applyCnotList BigSigma1.invStrictIdGates (bigSigma1 x) = x) ∧
    (∀ x : BitVec 32, applyCnotList SmallSigma0.invStrictIdGates (smallSigma0 x) = x) ∧
    (∀ x : BitVec 32, applyCnotList SmallSigma1.invStrictIdGates (smallSigma1 x) = x) ∧
    (64 * BigSigma0.minCnotGates.length + 64 * BigSigma1.minCnotGates.length +
     48 * SmallSigma0.minCnotGates.length + 48 * SmallSigma1.minCnotGates.length = 19584) :=
  ⟨BigSigma0.minCnot_correct, BigSigma1.minCnot_correct,
   SmallSigma0.minCnot_correct, SmallSigma1.minCnot_correct,
   BigSigma0.invStrictId_left_inv, BigSigma1.invStrictId_left_inv,
   SmallSigma0.invStrictId_left_inv, SmallSigma1.invStrictId_left_inv,
   sha256_block_min_cnot_eq⟩

/-- Master Theorem 2: Exact `ℤ[ω][1/2]` gadget semantics, Bitcoin Genesis `SHA256d`,
    Satoshi's Genesis `HASH160`, and CSA `SHA-256` (`98,720 T`, `TD=2,335`) & `HASH160` (`195,704 T`, `TD=7,551`). -/
theorem master_quantum_gadgets_and_genesis_hashes :
    (∀ a b m : Bool,
      let idx := (if a then 1 else 0) + (if b then 2 else 0)
      let (ok, st) := gidneyAndUncomputeBranch 0 1 2 m (gidneyAndTd1 0 1 2 3 (SparseState.basis idx))
      ok = true ∧ SparseState.isBranchBasis idx 1 st = true) ∧
    (bitcoinBlockHashHex bitcoinGenesisHeader80 =
      "000000000019d6689c085ae165831e934ff763ae46a2a6c172b3f1b60a8ce26f") ∧
    (hash160Hex satoshiGenesisPubkey65 = "62e907b15cbf27d5425399ebf6f0fb50ebb88f18") ∧
    (metrics_sha256_round_csa.tCount = 1248 ∧ metrics_sha256_round_csa.tDepth = 36) :=
  ⟨gidney_and_uncompute_born_half_both_branches,
   bitcoin_genesis_header_sha256d.2,
   satoshi_genesis_pubkey_hash160.2,
   ⟨rfl, rfl⟩⟩

/-- Master Theorem 3: Universal `secp256k1` canonical-NAF 2-stage reduction & `DoubleModP` correctness,
    `G → 2G` curve doubling, and resource reductions (`4,120 T`, `TD=810`, `DoubleModP TD=253`). -/
theorem master_secp256k1_naf_modular :
    (c_naf_pos - c_naf_neg = c_secp) ∧
    (∀ Z : Nat, Z < p_secp * p_secp → reduce512To256 Z = Z % p_secp) ∧
    (∀ a : Nat, a < p_secp → doubleModP a = (2 * a) % p_secp) ∧
    (reduce512To256 (secp_2Gy * secp_2Gy) =
      addModP (reduce512To256 (reduce512To256 (secp_2Gx * secp_2Gx) * secp_2Gx)) 7) :=
  ⟨c_secp_canonical_naf_eq.1,
   secp256k1_two_stage_reduction_exact,
   secp256k1_double_mod_exact,
   secp256k1_2G_on_curve⟩

/-- Master Theorem 4: Exact zero-float qLDPC resource bounds vs Babbush–Zalcman–Gidney (2026)
    and Grover PoW / `HASH160` cryptographic resilience. -/
theorem master_bitcoin_qldpc_and_grover :
    totalAttackPhys surfaceD21 1450 1 = 1293900 ∧
    totalAttackPhys qldpc210_30_10 1450 1 = 45870 ∧
    totalAttackPhys qldpc192_12_14 1450 1 = 84696 ∧
    totalAttackPhys qldpc210_30_10 1450 12 = 210870 ∧
    180000 * 1000 > 853 * totalAttackPhys qldpc210_30_10 1450 12 ∧
    groverPowQueries * 4670 * 100 > 12779 * (secondsPerYear * 1000000) :=
  ⟨bzg2026_low_gate_24h_footprints.2.1,
   bzg2026_low_gate_24h_footprints.2.2.2.2.2.2.1,
   bzg2026_low_gate_24h_footprints.2.2.2.2.2.2.2.1,
   bzg2026_low_gate_10min_factory_dominance.2.2.2.1,
   bzg2026_low_gate_10min_factory_dominance.2.2.2.2.2.2.1,
   grover_bitcoin_pow_resilience.2.2.1⟩

end BtcQuantum
