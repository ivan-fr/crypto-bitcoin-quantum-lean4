/-!
# BtcQuantum.BitcoinQLDPCModel

Exact zero-float integer and cross-multiplied rational resource bounds comparing
Babbush–Zalcman–Gidney (March 2026, `arXiv:2603.28846`) low-gate `secp256k1`
Shor attacks (`1,450` logical qubits, `70M` Toffolis) across rotated surface
codes (`d = 17, 21, 25, 27`), IBM Gross `[[144,12,12]]`, and weight-6 qLDPC
codes (`[[154,22,9]]`, `[[210,30,10]]`, `[[192,12,14]]`, `[[210,10,16]]`),
together with exact Grover PoW (`D = 2^80`) and unspent `HASH160` bounds.
-/

namespace BtcQuantum

/-- Ceiling division `⌈a / b⌉` for `b > 0`. -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- QECC block parameters `(n_data, k, d, w, total_phys_per_block)`. -/
structure QeccCode where
  nData : Nat
  k : Nat
  d : Nat
  w : Nat
  totalPhysPerBlock : Nat
  isQldpc : Bool
  deriving Repr, DecidableEq

def surfaceD17     : QeccCode := ⟨289, 1, 17, 4, 578, false⟩
def surfaceD21     : QeccCode := ⟨441, 1, 21, 4, 882, false⟩
def surfaceD25     : QeccCode := ⟨625, 1, 25, 4, 1250, false⟩
def surfaceD27     : QeccCode := ⟨729, 1, 27, 4, 1458, false⟩
def ibmGross       : QeccCode := ⟨144, 12, 12, 6, 288, true⟩
def qldpc154_22_9  : QeccCode := ⟨154, 22, 9, 6, 308, true⟩
def qldpc210_30_10 : QeccCode := ⟨210, 30, 10, 6, 420, true⟩
def qldpc192_12_14 : QeccCode := ⟨192, 12, 14, 6, 384, true⟩
def qldpc210_10_16 : QeccCode := ⟨210, 10, 16, 6, 420, true⟩

/-- Total physical qubits required for logical memory (data + check ancillas). -/
def memTotalPhys (c : QeccCode) (logicalQubits : Nat) : Nat :=
  ceilDiv logicalQubits c.k * c.totalPhysPerBlock

/-- Conservative `+50%` ancilla-bridge/surgery overhead for multi-`k` qLDPC codes. -/
def qldpcSurgeryBuffer (c : QeccCode) (logicalQubits : Nat) : Nat :=
  if c.isQldpc then memTotalPhys c logicalQubits / 2 else 0

/-- Total attack footprint = memory + qLDPC surgery buffer + magic-state factories (`15,000` phys/factory). -/
def totalAttackPhys (c : QeccCode) (logicalQubits factories : Nat) : Nat :=
  memTotalPhys c logicalQubits + qldpcSurgeryBuffer c logicalQubits + factories * 15000

/-- Exact physical-to-logical ratio `2n / k` (`totalPhysPerBlock / k`). -/
theorem qldpc_phys_per_logical_exact :
    surfaceD21.totalPhysPerBlock / surfaceD21.k = 882 ∧
    ibmGross.totalPhysPerBlock / ibmGross.k = 24 ∧
    qldpc154_22_9.totalPhysPerBlock / qldpc154_22_9.k = 14 ∧
    qldpc210_30_10.totalPhysPerBlock / qldpc210_30_10.k = 14 ∧
    qldpc192_12_14.totalPhysPerBlock / qldpc192_12_14.k = 32 ∧
    qldpc210_10_16.totalPhysPerBlock / qldpc210_10_16.k = 42 := by
  decide

/-- Exact logical-memory compression ratios vs rotated Surface Code `d = 21` (`882` phys/log)
    and vs IBM Gross `[[144,12,12]]` (`24` phys/log):
    `63.00×` (`[[154,22,9]]`, `[[210,30,10]]`), `27.5625×` (`[[192,12,14]]`), `21.00×` (`[[210,10,16]]`),
    and `1.714×` (`12/7`) vs IBM Gross. -/
theorem qldpc_memory_compression_ratios :
    882 = 63 * 14 ∧
    882 * 16 = 441 * 32 ∧
    882 * 100 = 2756 * 32 + 8 ∧
    882 = 21 * 42 ∧
    24 * 100 ≥ 171 * 14 ∧
    24 * 7 = 12 * 14 := by
  decide

/-- Exact encoding efficiency `k * d^2 / n` (`100/7` for `[[210,30,10]]` beats IBM Gross `12`). -/
theorem qldpc_kd2_over_n_frontier :
    qldpc210_30_10.k * qldpc210_30_10.d ^ 2 * 7 = 100 * qldpc210_30_10.nData ∧
    qldpc192_12_14.k * qldpc192_12_14.d ^ 2 * 4 = 49 * qldpc192_12_14.nData ∧
    qldpc192_12_14.k * qldpc192_12_14.d ^ 2 * ibmGross.nData >
      ibmGross.k * ibmGross.d ^ 2 * qldpc192_12_14.nData ∧
    qldpc210_10_16.k * qldpc210_10_16.d ^ 2 * ibmGross.nData >
      ibmGross.k * ibmGross.d ^ 2 * qldpc210_10_16.nData := by
  decide

/-- Babbush–Zalcman–Gidney (2026) low-gate (`1,450` logical qubits, `70M` Toffolis)
    24-hour offline attack (`1` factory = `15,000` phys qubits) exact footprints. -/
theorem bzg2026_low_gate_24h_footprints :
    totalAttackPhys surfaceD17 1450 1 = 853100 ∧
    totalAttackPhys surfaceD21 1450 1 = 1293900 ∧
    totalAttackPhys surfaceD25 1450 1 = 1827500 ∧
    totalAttackPhys surfaceD27 1450 1 = 2129100 ∧
    totalAttackPhys ibmGross 1450 1 = 67272 ∧
    totalAttackPhys qldpc154_22_9 1450 1 = 45492 ∧
    totalAttackPhys qldpc210_30_10 1450 1 = 45870 ∧
    totalAttackPhys qldpc192_12_14 1450 1 = 84696 ∧
    totalAttackPhys qldpc210_10_16 1450 1 = 106350 := by
  decide

/-- 24-hour offline compression ratios vs uniform Surface `d = 21` (`1,293,900`):
    `[[210,30,10]]` is `28.2×` lower (`45,870`) and `[[192,12,14]]` is `15.3×` lower (`84,696`). -/
theorem bzg2026_low_gate_24h_speedups :
    1293900 * 10 ≥ 282 * 45870 ∧
    1293900 * 10 ≥ 152 * 84696 ∧
    1293900 * 10 ≥ 121 * 106350 := by
  decide

/-- Babbush–Zalcman–Gidney (2026) low-gate 10-minute mempool attack (`12` parallel factories = `180,000` phys qubits)
    exact footprints and factory-dominance theorem (`180,000 / 210,870 > 85.3%`, exact `85.36%`). -/
theorem bzg2026_low_gate_10min_factory_dominance :
    totalAttackPhys surfaceD21 1450 12 = 1458900 ∧
    totalAttackPhys ibmGross 1450 12 = 232272 ∧
    totalAttackPhys qldpc154_22_9 1450 12 = 210492 ∧
    totalAttackPhys qldpc210_30_10 1450 12 = 210870 ∧
    totalAttackPhys qldpc192_12_14 1450 12 = 249696 ∧
    totalAttackPhys qldpc210_10_16 1450 12 = 271350 ∧
    180000 * 1000 > 853 * totalAttackPhys qldpc210_30_10 1450 12 ∧
    180000 * 1000 < 854 * totalAttackPhys qldpc210_30_10 1450 12 := by
  decide

/-- Babbush–Zalcman–Gidney (2026) low-qubit (`1,200` logical qubits, `90M` Toffolis, `15` factories for 10-min) exact footprints. -/
theorem bzg2026_low_qubit_footprints :
    totalAttackPhys surfaceD21 1200 1 = 1073400 ∧
    totalAttackPhys qldpc210_30_10 1200 1 = 40200 ∧
    totalAttackPhys qldpc192_12_14 1200 1 = 72600 ∧
    totalAttackPhys surfaceD21 1200 15 = 1283400 ∧
    totalAttackPhys qldpc210_30_10 1200 15 = 250200 ∧
    225000 * 1000 > 899 * totalAttackPhys qldpc210_30_10 1200 15 := by
  decide

/-! ### Exact Grover PoW (`D = 2^80`) and Unspent `HASH160` Resilience Theorems -/

/-- Exact Grover query count `⌊(π/4)·2^40⌋ = 863,554,413,064` for Bitcoin PoW difficulty `D = 2^80`. -/
def groverPowQueries : Nat := 863554413064

/-- Seconds per Julian year (`365.25 * 86400 = 31,557,600`). -/
def secondsPerYear : Nat := 31557600

/-- Exact CSA-Gidney 2-block `SHA256d` Grover PoW bounds (`T_oracle = 197,440`, `TD_oracle = 4,670`):
    - Total `T-gates` (0-T uncompute): `170,500,183,315,356,160`
    - Total `T-depth` (0-T uncompute): `4,032,799,109,008,880`
    - Serial runtime at `1 μs / T-layer`: `> 127.79` years per block
    - Required serial speedup for `600 s` block: `6,721,332`
    - Parallel quantum miners required (Grover `S^2` penalty): `45,176,303,854,224 > 4.5 × 10^13`. -/
theorem grover_bitcoin_pow_resilience :
    let totalT := groverPowQueries * 197440
    let totalTD := groverPowQueries * 4670
    let speedup600s := ceilDiv totalTD 600000000
    let parallelMiners := speedup600s * speedup600s
    totalT = 170500183315356160 ∧
    totalTD = 4032799109008880 ∧
    totalTD * 100 > 12779 * (secondsPerYear * 1000000) ∧
    totalTD * 100 < 12780 * (secondsPerYear * 1000000) ∧
    speedup600s = 6721332 ∧
    parallelMiners = 45176303854224 ∧
    parallelMiners > 45 * 10 ^ 12 := by
  decide

/-- Exact unspent Bitcoin `HASH160` (`RIPEMD-160(SHA-256(pk))`) Grover preimage bounds
    (`Q = 949,488,118,381,946,304,095,922`, `T_oracle = 195,704`, `TD_oracle = 7,551`):
    Total `T-gates > 2^97` and serial runtime at `1 μs / T-layer > 2 × 10^14` years. -/
theorem grover_bitcoin_hash160_resilience :
    let q := 949488118381946304095922
    let totalT := q * 195704
    let totalTD := q * 7551
    totalT > 2 ^ 97 ∧
    totalTD > 2 ^ 92 ∧
    totalTD > 2 * 10 ^ 14 * (secondsPerYear * 1000000) := by
  decide

end BtcQuantum
