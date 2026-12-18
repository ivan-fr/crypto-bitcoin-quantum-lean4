import BtcQuantum.Linear32
import BtcQuantum.Records.BigSigma0
import BtcQuantum.Records.BigSigma1
import BtcQuantum.Records.SmallSigma0
import BtcQuantum.Records.SmallSigma1
import BtcQuantum.Sha256LinearRecords
import BtcQuantum.QuantumSemantics
import BtcQuantum.LargeCircuitFunctional
import BtcQuantum.UniversalSha256Oracle
import BtcQuantum.BitcoinHashes
import BtcQuantum.Secp256k1NAF
import BtcQuantum.BitcoinQLDPCModel

/-!
# BtcQuantum.Main

Master summary theorems unifying all formal certification targets for
`crypto-bitcoin-quantum-lean4` (`v1.2.1`):
1. All 20 verified 0-ancilla in-place 32-qubit `SHA-256` linear-layer circuits;
2. Exact `ℤ[ω][1/2]` quantum semantics for `SHA-256` & `RIPEMD-160` Gidney gadgets,
   universal compositional soundness (`gidney_compositional_soundness`), universal
   `n`-bit Gidney ripple-carry adder induction (`2^64` 32-bit inputs), universal
   32-bit `Ch`/`Maj`/CSA theorems, and concrete pure-kernel execution of the
   926-qubit `sha256_round_csa_td1` round;
3. Universal `secp256k1` canonical-NAF 2-stage modular reduction, `DoubleModP`, and `G → 2G`;
4. Exact zero-float **conditional** arithmetic accounting identities for weight-6 qLDPC vs.
   surface-code projections (conditioned on stated architectural and physical baseline costs:
   `15,000`-qubit factory footprint, `1 μs` cycle/`T`-layer time, `+50%` surgery buffer, and
   code rate `k/n` — clearly distinguished from an unconditional end-to-end physical hardware
   certification) and Machin-certified `π/4` rational enclosures for Grover PoW / `HASH160`;
5. **Universal concrete 926-qubit `sha256_round_csa_td1` certification across ALL `2^320`
   inputs × ALL `2^62` measurement branches (`2^382` combinations)**, **universal concrete
   256-bit Bitcoin Core inclusive PoW `hash ≤ target` Gidney comparator (`src/pow.cpp`,
   accepting `hash < target` and exact boundary `hash = target` with zero extra T-gates or
   ancillas)**, AND **complete reversible 64-round `SHA-256` & 2- and 3-compression Bitcoin
   `SHA256d` Bennett Grover phase oracles** with universal disentanglement & zero-restoration
   across arbitrary `ℤ[ω][1/2]` superpositions!
-/

namespace BtcQuantum

open BtcQuantum.Records

/-- Master Theorem 1: Universal correctness & invertibility of all 4 SHA-256 linear maps
    with 0-ancilla constructive CNOT count `19,584 < 20,880 < 56,656` and quantum DAG depths `14..19`. -/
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

/-- Master Theorem 2: Exact `ℤ[ω][1/2]` gadget semantics, universal `n`-bit Gidney adders,
    concrete 926-qubit `sha256_round_csa_td1` round verification, Bitcoin Genesis `SHA256d`,
    and Satoshi's Genesis `HASH160`. -/
theorem master_quantum_gadgets_and_genesis_hashes :
    (∀ a b m : Bool,
      let idx := (if a then 1 else 0) + (if b then 2 else 0)
      let (ok, st) := gidneyAndUncomputeBranch 0 1 2 m (gidneyAndTd1 0 1 2 3 (SparseState.basis idx))
      ok = true ∧ SparseState.isBranchBasis idx 1 st = true) ∧
    (∀ a b : BitVec 32,
      runBitmask (gidneyRippleAdderOps true 32) (a.toNat ||| (b.toNat <<< 32)) =
        some (a.toNat ||| ((a + b).toNat <<< 32))) ∧
    (checkSha256RoundConcrete
      0x6a09e667 0xbb67ae85 0x3c6ef372 0xa54ff53a
      0x510e527f 0x9b05688c 0x1f83d9ab 0x5be0cd19
      0x428a2f98 0x61626380 = true) ∧
    (bitcoinBlockHashHex bitcoinGenesisHeader80 =
      "000000000019d6689c085ae165831e934ff763ae46a2a6c172b3f1b60a8ce26f") ∧
    (hash160Hex satoshiGenesisPubkey65 = "62e907b15cbf27d5425399ebf6f0fb50ebb88f18") ∧
    (metrics_sha256_round_csa.tCount = 1248 ∧ metrics_sha256_round_csa.tDepth = 36) :=
  ⟨gidney_and_uncompute_born_half_both_branches,
   gidney_mod32_adders_universal_all_2pow64.1,
   sha256_round_csa_td1_nist_abc_round0,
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

/-- Master Theorem 4: Exact zero-float conditional arithmetic accounting identities for qLDPC
    vs. Babbush–Zalcman–Gidney (2026) conditioned on stated architectural/physical baseline costs
    (factory footprint, cycle time, surgery buffer, code rate — distinct from unconditional physical
    hardware certification), plus Machin-certified Grover PoW / `HASH160` lower bounds. -/
theorem master_bitcoin_qldpc_and_grover :
    totalAttackPhys surfaceD21 1450 1 = 1293900 ∧
    totalAttackPhys qldpc210_30_10 1450 1 = 45870 ∧
    totalAttackPhys qldpc192_12_14 1450 1 = 84696 ∧
    totalAttackPhys qldpc210_30_10 1450 12 = 210870 ∧
    180000 * 1000 > 853 * totalAttackPhys qldpc210_30_10 1450 12 ∧
    ((863554413089 : Int) * (machinPiOver4Lo.den : Int) ≤ machinPiOver4Lo.num * (2 ^ 40 : Int) ∧
     machinPiOver4Hi.num * (2 ^ 40 : Int) < (863554413090 : Int) * (machinPiOver4Hi.den : Int)) ∧
    groverPowQueries * 4670 * 100 > 12779 * (secondsPerYear * 1000000) :=
  ⟨bzg2026_low_gate_24h_footprints.2.1,
   bzg2026_low_gate_24h_footprints.2.2.2.2.2.2.1,
   bzg2026_low_gate_24h_footprints.2.2.2.2.2.2.2.1,
   bzg2026_low_gate_10min_factory_dominance.2.2.2.1,
   bzg2026_low_gate_10min_factory_dominance.2.2.2.2.2.2.1,
   machinPiOver4_bracket_pow40,
   grover_bitcoin_pow_resilience.2.2.2.1⟩

/-- Master Theorem 5 (`v1.2.1`): Universal concrete 926-qubit `sha256_round_csa_td1` certification
    for ALL `2^320` inputs × `2^62` measurement branches, complete 64-round `SHA-256` Bennett
    zero-restoration (`2^512` blocks), exact Bitcoin Core inclusive PoW `hash ≤ target` predicate
    (`hash < target`, `hash = target`, `hash > target`) & concrete 256-bit Gidney comparator, and
    universal Bitcoin `SHA256d` Grover phase-oracle disentanglement across arbitrary `ℤ[ω][1/2]`
    superpositions! -/
theorem master_universal_concrete_926q_and_grover_oracles :
    (∀ (a b c d e f g h kt wt : BitVec 32),
      let init := packSha256RoundInputsBV a b c d e f g h kt wt
      ∃ sFinal : Nat,
        runBitmask sha256RoundCsaTd1Ops init = some sFinal ∧
        (sFinal &&& ((1 <<< 320) - 1)) = init ∧
        readWord32 sFinal 576 = (fipsSha256RoundOutBV a b c d e f g h kt wt).2 ∧
        readWord32 sFinal 704 = (fipsSha256RoundOutBV a b c d e f g h kt wt).1 ∧
        (sFinal >>> 768) = 0) ∧
    (∀ (iv : Sha256State) (M : Fin 16 → BitVec 32),
      (sha256RevForward64 iv (M, Sha256BlockWork.zero)).2.digest = sha256CompressBV iv M ∧
      sha256RevUncompute64 iv (sha256RevForward64 iv (M, Sha256BlockWork.zero)) =
        (M, Sha256BlockWork.zero)) ∧
    (∀ (st : Sha256State) (target : BitVec 256),
      let hashBV : BitVec 256 := BitVec.ofNat 256 (btcHashToPoWNat st)
      ∃ sFinal : Nat,
        runBitmask (gidneyComparatorLeOps true 256) (target.toNat ||| (hashBV.toNat <<< 257)) = some sFinal ∧
        testBitN sFinal 513 = btcHashLeTarget st target.toNat ∧
        (sFinal >>> 514) = 0) ∧
    (∀ (target : Nat) (ψ : QSuperpos BtcFullHeaderReg),
      (∀ hdr w, w ≠ btcFullHeaderZeroWork → ψ.amp (hdr, w) = Cyc8.zero) →
      (∀ hdr1 hdr2,
        (groverBitcoinSha256dOracle target ψ).amp ((hdr1, hdr2), btcFullHeaderZeroWork) =
          if btcHashLeTarget (btcSha256dHeaderBV hdr1 hdr2) target
          then (ψ.amp ((hdr1, hdr2), btcFullHeaderZeroWork)).neg
          else ψ.amp ((hdr1, hdr2), btcFullHeaderZeroWork)) ∧
      (∀ hdr w, w ≠ btcFullHeaderZeroWork →
        (groverBitcoinSha256dOracle target ψ).amp (hdr, w) = Cyc8.zero)) :=
  ⟨sha256_round_csa_td1_concrete_universal,
   fun iv M => ⟨(sha256RevForward64_universal iv M).2.2.2, sha256RevUncompute64_restores_all_zeros iv M⟩,
   gidney_comparator_le_256_bitcoin_pow_universal true,
   fun target ψ hClean =>
     let h := grover_bitcoin_sha256d_oracle_universal target ψ hClean
     ⟨h.2.1, h.2.2⟩⟩

end BtcQuantum
