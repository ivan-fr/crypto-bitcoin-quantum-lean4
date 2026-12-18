# Pure-Kernel Lean 4 Certification of Bitcoin Quantum Circuits (`v1.2.1`)

**Author:** Ivan Bešević (Independent Researcher, ORCID: [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465))  
**Contact:** `b.ivan.fr@gmail.com`  
**Toolchain:** Pure-Kernel Lean 4.37.0 (**zero Mathlib**, **232/232 audited theorems**, strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`)

---

## Overview

`crypto-bitcoin-quantum-lean4` provides a self-contained, pure-kernel Lean 4.37.0 formalization synchronized three-way with **42 executable OpenQASM 2.0 circuits** (zero stubbed gates — **all 42/42 functionally verified**), structured JSON certificates (`data/SHA256SUMS`), and **three independent zero-float external verifiers** (strict C99, pure-stdlib Julia, and AST-verified integer/rational Python) plus an **18/18 automated negative tamper test suite**, certifying four core areas of quantum cryptanalysis against Bitcoin:

1. **Target A — Constructive 0-Ancilla In-Place `SHA-256` Linear Circuits (`BtcQuantum/Linear32.lean`, `BtcQuantum/Records/*.lean`, `BtcQuantum/Sha256LinearRecords.lean`):**
   - All **20** 0-ancilla 32-qubit CNOT circuits for FIPS 180-4 $\Sigma_0, \Sigma_1, \sigma_0, \sigma_1$ (Min-CNOT free, Min-Depth free, Strict $P=I$ Min-CNOT, Strict $P=I$ Min-Depth, and Strict $P=I$ exact inverses) are universally proved correct over all $2^{32} = 4{,}294{,}967{,}296$ `BitVec 32` inputs via $\mathbb{F}_2$-linearity and basis extensionality.
   - **64-round 1-block `SHA-256` linear total (Min-CNOT variants):** **`19,584` CNOTs (0 ancillas)** — beating PLU Gaussian elimination (`56,656` CNOTs, **−65.43%**) and beating the naive **+32-ancilla** out-of-place XOR baseline (`20,880` CNOTs) by **`1,296` fewer CNOTs with zero ancillas**.
   - **Strict identity wire ordering ($P=I$):** **`34,736` CNOTs/block** vs. PLU `70,480` (**−50.72%**).
   - **True quantum CNOT DAG depth (distinct Min-Depth variants):** compressed down to **`14`–`19`** (**`7.50×` to `9.40×` shallower** than PLU's `105`–`161`), matching OpenQASM 2.0 / Qiskit `QuantumCircuit.depth()` bit-for-bit.
   - **Bitcoin `SHA256d` (2 blocks):** **`39,168` CNOTs** vs. `113,312` for PLU (**−74,144 CNOTs saved**).
   - *Scope note:* Min-CNOT and Min-Depth are distinct Pareto circuit variants; global optimality over $\mathrm{GL}(32, \mathbb{F}_2)$ is not proved, and 2026 synthesis tools such as **LOWER** (Dec 10, 2026, `opencryptology.org`) remain open comparative benchmarks.

2. **Target B — Universal $\mathbb{Z}[\omega][1/2]$ Concrete 926-Qubit `SHA-256` Round & Complete 64-Round / `SHA256d` Grover Phase Oracles (`BtcQuantum/QuantumSemantics.lean`, `BtcQuantum/LargeCircuitFunctional.lean`, `BtcQuantum/UniversalSha256Oracle.lean`, `BtcQuantum/BitcoinHashes.lean`):**
   - Exact cyclotomic ring $\mathbb{Z}[\omega][1/2]$ ($\omega = e^{i\pi/4}$, $1/\sqrt{2} = (\omega - \omega^3)/2$, zero floats) certifying Gidney's `4 T` logical-AND and explicit measurement-based `0 T` uncomputation (exact Born probability $P(0) = P(1) = 1/2$ and phase-free restoration on both measurement branches) for `SHA-256` `Ch` & `Maj`, `RIPEMD-160` `F0..F4`, and **all `256 × 8 = 2,048` dynamic branches** of 12-qubit `gidney_mod4_adder_td1`.
   - **Universal Compositional $\mathbb{Z}[\omega][1/2]$ Soundness (`gidney_compositional_soundness`) & Wire-Embedded Concrete Gate-List Proofs (`runBitmask_frame`, `runBitmask_embed`):** universally certify 96-qubit `gidney_mod32_adder_td1` and 95-qubit `gidney_mod32_adder_compact` across all $2^{64}$ 32-bit input pairs, plus concrete 32-bit `Ch`, `Maj`, and `CSA` gate lists at arbitrary disjoint wire offsets.
   - **Universal Certification of the Concrete 926-Qubit `sha256_round_csa_td1` Circuit (`sha256_round_csa_td1_concrete_universal`, `sha256_round_csa_td1_quantum_universal_all_2pow320_x_2pow62`):** embeds our certified 0-ancilla Min-Depth $\Sigma_0$/$\Sigma_1$ circuits + reversed-CNOT inverses (`W = 926`, `T = 1,248`, `TD = 36`, `CNOT = 5,658`, `Meas = 62`, DAG depths `594 / 834 / 897`), synced gate-for-gate across all 2,912 `GidneyOp`s with `qasm/gadgets/sha256_round_csa_td1.qasm`, and **universally proved in Lean 4's kernel for ALL $2^{320}$ inputs $\times$ ALL $2^{62}$ measurement branches (`2^382` pairs)** with exact Born probability $2^{-62}$ per branch, exact $+1$ phase, exact FIPS 180-4 `new_a`/`new_e`, and zero leaked ancillas!
   - **Universal Reversible 64-Round `SHA-256`, Bitcoin Core Inclusive `hash ≤ target` Comparator, & `SHA256d` Grover Phase Oracles (`grover_sha256_phase_oracle_universal`, `gidney_comparator_le_256_bitcoin_pow_universal`, `gidney_comparator_le_256_quantum_universal`, `grover_bitcoin_sha256d_midstate_oracle_universal`, `grover_bitcoin_sha256d_oracle_universal`, `grover_bitcoin_sha256d_oracle_boundary_cases`):**
     - Chains 0-ancilla `σ₀`/`σ₁` message-schedule expansion, 64/192 concrete 926-qubit `sha256RoundCsaTd1Ops` rounds, Davies–Meyer feedforward, and exact LIFO Bennett mirror uncomputation to prove exact phase kickback and **100% disentanglement & zero-restoration of EVERY intermediate register** over $\mathbb{Z}[\omega][1/2]$ superpositions for all $2^{512}$ blocks and all $2^{640}$ 80-byte Bitcoin headers (re-verified live in C99, Julia, and Python on NIST `"abc"` and Bitcoin Genesis `SHA256d`).
     - **`v1.2.0 (<) → v1.2.1 (≤)` Bitcoin Core PoW Target-Equality Alignment:** While `v1.2.0` formalized a strict exclusive threshold (`btcHashLtTarget`: `hash < targetThreshold`), Bitcoin Core (`CheckProofOfWorkImpl` in `src/pow.cpp`: `if (UintToArith256(hash) > bnTarget) return false;`) uses an **inclusive** target check (`hash ≤ target`, accepting `hash == target`). In `v1.2.1`, we formalize `powValid` / `btcHashLeTarget` (`hash ≤ target`), prove all three cases (`pow_valid_lt`, `pow_valid_eq`, `pow_valid_gt`), prove the exact swapped-input comparator realization `hash ≤ target ↔ ¬(target < hash)` on a concrete 256-bit Gidney comparator `gidneyComparatorLeOps` (certified over all $2^{512}$ `(digest, target)` pairs and lifted to $\mathbb{Z}[\omega][1/2]$ across all $2^{256}$ measurement branches with **zero extra $T$-gates, $T$-depth, or ancillas** over strict `<`), align both Bitcoin `SHA256d` Grover phase oracles to inclusive `hash ≤ target`, and verify all three boundary cases (`<`, `=`, `>`) on the Genesis hash across Lean 4, C99, Julia, and zero-float Python.
   - Conditional multi-block `SHA-256` / `SHA256d` / `HASH160` resource rollups (exact arithmetic scaling identities conditioned on the stated 1-block CSA-Gidney baseline `98,720 T`, `T-depth = 2,335`, distinct from the functional verification of published circuits and from an end-to-end compiled multi-block netlist): 1-block `SHA-256` = **`98,720 T`, `T-depth = 2,335`** (`30.1×` shallower than Amy et al. 2016 `70,400`, `6.90×` shallower than Lee et al. 2021 `16,121` — trading higher CSA ancilla width vs. Lee et al.'s `768`-qubit layout; `197,440 T` / `4,670` under `2×` Bennett mirror uncompute); 2-compression fixed-midstate `SHA256d`: `197,440 T` / `4,670` (`0-T` uncompute) or **`394,880 T` / `9,340`** (`2×` Bennett mirror); Bitcoin `HASH160` = **`195,704 T`, `T-depth = 7,551`**.
   - Pure-kernel verification of NIST FIPS 180-4 vectors, **Bitcoin Genesis Block `SHA256d`** (`000000000019d6689c085ae165831e934ff763ae46a2a6c172b3f1b60a8ce26f`), and **Satoshi's Genesis Pubkey `HASH160`** (`62e907b15cbf27d5425399ebf6f0fb50ebb88f18`).

3. **Target C — Canonical-NAF `secp256k1` Modular Arithmetic (`BtcQuantum/Secp256k1NAF.lean`):**
   - Exploiting $p = 2^{256} - c$ with exact canonical NAF $c = 2^{32} + 2^{10} - 2^6 + 2^4 + 1$ (weight 5 vs. 7 positive binary bits), we prove universal 2-stage reduction `reduce512To256 Z = Z % p_secp` for all $Z < p^2$, exact `AddModP` and `DoubleModP`, and exact curve doubling $G \to 2G$.
   - Constant folding $y \cdot c$: **`4,120 T`** vs. `6,144 T` (**−32.94%**); Wallace-CSA $512 \to 256$ reduction: **`T-depth = 810`** vs. `2,791` (**`3.45×` shallower**); `DoubleModP`: **`2,032 T`**, **`T-depth = 253`** (**`3.04×` shallower**, **−33.85% T**).

4. **Target D — Conditional Zero-Float Weight-6 qLDPC Accounting Model & Machin-Certified Grover Bounds (`BtcQuantum/BitcoinQLDPCModel.lean`):**
   - *Conditional accounting vs. physical hardware certification:* The qLDPC and physical resource theorems in `BtcQuantum/BitcoinQLDPCModel.lean` and `grover_oracle_resource_rollups` in `BtcQuantum/UniversalSha256Oracle.lean` certify **exact zero-float arithmetic identities conditioned on stated architectural and physical baseline costs** (magic-state factory footprint `15,000` physical qubits, `1 μs` cycle/`T`-layer time, `+50%` surgery buffer, code rate `k/n`, and stated 1-block `SHA-256` baseline cost) together with the exact **Machin alternating-series rational enclosure** of $\pi/4$ ($>30$ decimal digits). These arithmetic identities are clearly distinguished from functional circuit verification and from an unconditional end-to-end physical hardware certification; Lean 4 does **not** prove physical feasibility of building a fault-tolerant quantum computer or executing an attack. **Bitcoin is not at near-term physical risk.**
   - Conditional architectural projections for Babbush–Zalcman–Gidney (March 2026, `arXiv:2603.28846`) low-gate `secp256k1` Shor (`1,450` logical qubits, `70M` Toffolis):
     - Logical memory compression: **`63.00×`** (`[[154,22,9]]`, `[[210,30,10]]`), **`27.56×`** (`[[192,12,14]]`), **`21.00×`** (`[[210,10,16]]`) vs. uniform Surface `d=21`.
     - Conditional 24-hour offline projection (`1` factory + `+50%` surgery buffer): `1,293,900` → **`45,870`** (`[[210,30,10]]`, `28.2×`) or **`84,696`** (`[[192,12,14]]`, `15.3×`), strictly contingent on unproven physical error rates $p_{\mathrm{phys}} \le 10^{-4}$ (or scaling $w=6$ families to $d \ge 21\text{--}25$), non-planar connectivity, microsecond real-time BP-OSD decoding, and magic-state routing.
     - Conditional 10-minute mempool projection (`12` factories = `180,000` qubits): **85.4% factory-dominated** (`180,000 / 210,870`).
   - Exact Machin-certified Grover bounds: $\lfloor(\pi/4)2^{40}\rfloor = 863{,}554{,}413{,}089$ (**`127.79` serial years/block**, `170,500,183,320,292,160 T`, `4.52 × 10^{13}` parallel quantum miners for 600 s); $\lfloor(\pi/4)2^{80}\rfloor = 949{,}488{,}118{,}409{,}084{,}645{,}196{,}998$ (`> 2^{97}` T-gates, `> 2 × 10^{14}` serial years for unspent `HASH160`).

---

## Quick Verification Commands

```bash
# 1. Pure-Kernel Lean 4.37.0 build & 232-theorem axiom audit
lake build
lake env lean BtcQuantum/Audit.lean

# 2. Strict C99 verifier (42/42 OpenQASM 2.0 circuits functionally verified) + 9-case negative tamper suite
cc -std=c99 -O2 -Wall -Wextra -Werror -o c99/verify_btc_quantum_qasm c99/verify_btc_quantum_qasm.c
./c99/verify_btc_quantum_qasm
python3 python/test_c99_negative.py

# 3. Pure-stdlib Julia verifier (zero JSON, parses Lean 4 & OpenQASM 2.0 directly)
julia --startup-file=no julia/verify_btc_quantum_lean.jl

# 4. Strictly zero-float Python verifier (AST-audited, SHA256SUMS, 3-way sync, --check-paper) + 9-case negative suite
python3 python/verify_btc_quantum_json.py --check-paper
python3 python/test_python_negative.py
```

---

## Repository Structure

```text
├── BtcQuantum/                   # Pure-kernel Lean 4.37.0 library (zero Mathlib, 232 audited theorems)
│   ├── Linear32.lean             # BitVec 32 CNOT semantics, true quantum DAG depth, basis extensionality
│   ├── Records/                  # All 20 certified 0-ancilla SHA-256 linear circuits (Σ0, Σ1, σ0, σ1 + inv)
│   ├── Sha256LinearRecords.lean  # 64-round SHA-256 & SHA256d CNOT/depth dominance theorems
│   ├── QuantumSemantics.lean     # Exact Z[omega][1/2] semantics, Born-1/2 proofs, 256×8 mod-4 adder, rollups
│   ├── LargeCircuitFunctional.lean # Compositional Z[omega][1/2] soundness, ∀ n-bit adder, ∀ CSA, 926-q round
│   ├── UniversalSha256Oracle.lean  # Concrete 926-q ∀ 2^320 × 2^62, 256-bit PoW ≤ comparator & Grover oracles
│   ├── BitcoinHashes.lean        # Pure-kernel FIPS 180-4 SHA-256, RIPEMD-160, Genesis SHA256d & Satoshi HASH160
│   ├── Secp256k1NAF.lean         # Universal 2-stage NAF modular reduction, DoubleModP, and G → 2G
│   ├── BitcoinQLDPCModel.lean    # Exact conditional qLDPC accounting & Machin-certified π/4 Grover bounds
│   ├── Main.lean                 # Five unified master theorems
│   └── Audit.lean                # 232-theorem #print axioms audit
├── qasm/                         # 42 executable OpenQASM 2.0 circuits (zero stubs, all 42 functionally verified)
│   ├── linear/                   # 20 zero-ancilla SHA-256 linear-layer circuits
│   └── gadgets/                  # 22 Clifford+T / dynamic measurement-uncompute gadgets + full 926-q SHA-256 round
├── data/                         # 4 self-contained JSON certificates + data/SHA256SUMS (46 entries)
├── c99/                          # Strict C99 OpenQASM 2.0 parser, Z[omega][1/2] & 926-q functional simulator
├── julia/                        # Pure-stdlib Julia verifier (Lean records, BigInt, Rational{BigInt}, 64-rnd QASM)
├── python/                       # Zero-float Python verifier + 18/18 C99 & Python negative tamper suites
├── paper/                        # AMS LaTeX manuscript, 3 quantitative vector PDF figures, compiled PDF
└── .github/workflows/ci.yml      # 5-job GitHub Actions CI (Lean 4.37.0, C99, Julia, Python, LaTeX)
```

---

## License

MIT License — see [`LICENSE`](LICENSE).
