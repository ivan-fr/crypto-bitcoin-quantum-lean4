import BtcQuantum.Records.BigSigma0
import BtcQuantum.Records.BigSigma1
import BtcQuantum.Records.SmallSigma0
import BtcQuantum.Records.SmallSigma1

/-!
# BtcQuantum.Sha256LinearRecords

Master rollup theorems for all 20 verified 0-ancilla in-place 32-qubit CNOT
circuits of FIPS 180-4 SHA-256 (`Σ₀`, `Σ₁`, `σ₀`, `σ₁` and their exact inverses),
certifying the 64-round SHA-256 and 2-block Bitcoin `SHA256d` CNOT counts and
true quantum CNOT DAG depth reductions against PLU and 32-ancilla out-of-place XOR.
-/

namespace BtcQuantum

open BtcQuantum.Records

/-- Sum of 4-map Min-CNOT counts: `87 + 99 + 90 + 70 = 346`. -/
theorem sha256_linear_sum4_min_cnot :
    BigSigma0.minCnotGates.length + BigSigma1.minCnotGates.length +
    SmallSigma0.minCnotGates.length + SmallSigma1.minCnotGates.length = 346 := by
  rw [BigSigma0.minCnot_cnot_count, BigSigma1.minCnot_cnot_count,
      SmallSigma0.minCnot_cnot_count, SmallSigma1.minCnot_cnot_count]

/-- Sum of 4-map Min-Depth CNOT counts: `101 + 104 + 97 + 101 = 403`. -/
theorem sha256_linear_sum4_min_depth_cnot :
    BigSigma0.minDepthGates.length + BigSigma1.minDepthGates.length +
    SmallSigma0.minDepthGates.length + SmallSigma1.minDepthGates.length = 403 := by
  rw [BigSigma0.minDepth_cnot_count, BigSigma1.minDepth_cnot_count,
      SmallSigma0.minDepth_cnot_count, SmallSigma1.minDepth_cnot_count]

/-- Sum of 4-map Strict-ID Min-CNOT counts: `166 + 166 + 141 + 140 = 613`. -/
theorem sha256_linear_sum4_strict_id_min_cnot :
    BigSigma0.strictIdMinCnotGates.length + BigSigma1.strictIdMinCnotGates.length +
    SmallSigma0.strictIdMinCnotGates.length + SmallSigma1.strictIdMinCnotGates.length = 613 := by
  rw [BigSigma0.strictIdMinCnot_cnot_count, BigSigma1.strictIdMinCnot_cnot_count,
      SmallSigma0.strictIdMinCnot_cnot_count, SmallSigma1.strictIdMinCnot_cnot_count]

/-- Sum of 4-map Strict-ID Min-Depth CNOT counts: `226 + 244 + 194 + 186 = 850`. -/
theorem sha256_linear_sum4_strict_id_min_depth_cnot :
    BigSigma0.strictIdMinDepthGates.length + BigSigma1.strictIdMinDepthGates.length +
    SmallSigma0.strictIdMinDepthGates.length + SmallSigma1.strictIdMinDepthGates.length = 850 := by
  rw [BigSigma0.strictIdMinDepth_cnot_count, BigSigma1.strictIdMinDepth_cnot_count,
      SmallSigma0.strictIdMinDepth_cnot_count, SmallSigma1.strictIdMinDepth_cnot_count]

/-- Full 64-round 1-block SHA-256 linear CNOT count (`64·Σ₀ + 64·Σ₁ + 48·σ₀ + 48·σ₁`): `19,584`. -/
theorem sha256_block_min_cnot_eq :
    64 * BigSigma0.minCnotGates.length + 64 * BigSigma1.minCnotGates.length +
    48 * SmallSigma0.minCnotGates.length + 48 * SmallSigma1.minCnotGates.length = 19584 := by
  rw [BigSigma0.minCnot_cnot_count, BigSigma1.minCnot_cnot_count,
      SmallSigma0.minCnot_cnot_count, SmallSigma1.minCnot_cnot_count]

/-- Naive 32-ancilla out-of-place XOR CNOT count (`64·96 + 64·96 + 48·93 + 48·86 = 20,880`). -/
def sha256BlockOutOfPlaceCnot : Nat := 64 * 96 + 64 * 96 + 48 * 93 + 48 * 86

/-- Baseline PLU free-permutation CNOT count (`64·294 + 64·220 + 48·247 + 48·248 = 56,656`). -/
def sha256BlockPluFreeCnot : Nat := 64 * 294 + 64 * 220 + 48 * 247 + 48 * 248

/-- Baseline PLU Strict-ID CNOT count (`64·345 + 64·286 + 48·307 + 48·320 = 70,480`). -/
def sha256BlockPluStrictIdCnot : Nat := 64 * 345 + 64 * 286 + 48 * 307 + 48 * 320

/-- Surprise record: 0-ancilla in-place Min-CNOT (`19,584`) beats even 32-ancilla out-of-place (`20,880`) by `1,296` CNOTs and beats PLU (`56,656`) by `37,072` CNOTs (`> 65.4%`). -/
theorem sha256_block_min_cnot_dominates_oop_and_plu :
    19584 + 1296 = sha256BlockOutOfPlaceCnot ∧
    19584 < sha256BlockOutOfPlaceCnot ∧
    sha256BlockOutOfPlaceCnot < sha256BlockPluFreeCnot ∧
    19584 + 37072 = sha256BlockPluFreeCnot ∧
    37072 * 10000 > 6543 * sha256BlockPluFreeCnot := by
  decide

/-- Full 64-round 1-block SHA-256 Strict-ID (`P = I`, zero wire relabeling) CNOT count: `34,736` vs PLU `70,480` (`-50.72%`). -/
theorem sha256_block_strict_id_dominates_plu :
    64 * BigSigma0.strictIdMinCnotGates.length + 64 * BigSigma1.strictIdMinCnotGates.length +
    48 * SmallSigma0.strictIdMinCnotGates.length + 48 * SmallSigma1.strictIdMinCnotGates.length = 34736 ∧
    34736 + 35744 = sha256BlockPluStrictIdCnot ∧
    35744 * 10000 > 5071 * sha256BlockPluStrictIdCnot := by
  rw [BigSigma0.strictIdMinCnot_cnot_count, BigSigma1.strictIdMinCnot_cnot_count,
      SmallSigma0.strictIdMinCnot_cnot_count, SmallSigma1.strictIdMinCnot_cnot_count]
  decide

/-- Bitcoin 2-block `SHA256d` linear CNOT rollups: `39,168` vs `113,312` (`-74,144` CNOTs), Strict-ID `69,472` vs `140,960` (`-71,488` CNOTs). -/
theorem sha256d_linear_cnot_rollups :
    2 * 19584 = 39168 ∧
    39168 + 74144 = 2 * sha256BlockPluFreeCnot ∧
    2 * 34736 = 69472 ∧
    69472 + 71488 = 2 * sha256BlockPluStrictIdCnot := by
  decide

/-- True quantum CNOT DAG depth speedups (`7.50×` to `9.40×` shallower than PLU):
    `Σ₀: 19 vs 161` (`8.47×`), `Σ₁: 14 vs 105` (`7.50×`),
    `σ₀: 17 vs 138` (`8.12×`), `σ₁: 15 vs 141` (`9.40×`). -/
theorem sha256_linear_quantum_depth_speedups :
    quantumCnotDepth BigSigma0.minDepthGates = 19 ∧
    quantumCnotDepth BigSigma1.minDepthGates = 14 ∧
    quantumCnotDepth SmallSigma0.minDepthGates = 17 ∧
    quantumCnotDepth SmallSigma1.minDepthGates = 15 ∧
    161 * 100 ≥ 847 * 19 ∧
    105 * 100 = 750 * 14 ∧
    138 * 100 ≥ 811 * 17 ∧
    141 * 100 = 940 * 15 := by
  rw [BigSigma0.minDepth_quantum_depth, BigSigma1.minDepth_quantum_depth,
      SmallSigma0.minDepth_quantum_depth, SmallSigma1.minDepth_quantum_depth]
  decide

end BtcQuantum
