#!/usr/bin/env python3
"""
Automated 9-case C99 OpenQASM 2.0 negative tamper test suite.
Verifies that c99/verify_btc_quantum_qasm strictly rejects every malformed,
stubbed, out-of-bounds, or functionally corrupted OpenQASM 2.0 circuit
(including the 926-qubit sha256_round_csa_td1.qasm full SHA-256 round).
"""

import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
BIN = ROOT / "c99" / "verify_btc_quantum_qasm"


def run_expect_fail(label: str, args: list[str]) -> None:
    proc = subprocess.run(
        [str(BIN)] + args,
        cwd=str(ROOT),
        capture_output=True,
        text=True,
    )
    if proc.returncode == 0:
        raise AssertionError(f"Negative test FAILED (unexpectedly accepted): {label}")
    print(f"  [PASS] Rejected tamper: {label}")


def main() -> int:
    if not BIN.exists():
        print(f"[ERROR] Missing compiled C99 binary: {BIN}", file=sys.stderr)
        return 1

    print("=== Automated 9-Case C99 OpenQASM 2.0 Negative Tamper Suite ===")
    with tempfile.TemporaryDirectory() as tmp:
        tdir = pathlib.Path(tmp)

        # 1. Invalid creg index (m[1] when creg m[1])
        src = (ROOT / "qasm/gadgets/sha256_ch_1bit_uncomp.qasm").read_text(encoding="utf-8")
        p1 = tdir / "bad_creg.qasm"
        p1.write_text(src.replace("-> m[0];", "-> m[1];", 1), encoding="utf-8")
        run_expect_fail("1. Out-of-bounds creg index m[1]",
                        ["--check-1bit", str(p1), "ch", "1", "5", "4", "1", "1", "19", "20", "21"])

        # 2. Invalid qreg index (q[32] when qreg q[32])
        lin_src = (ROOT / "qasm/linear/sha256_big_sigma0_min_cnot.qasm").read_text(encoding="utf-8")
        p2 = tdir / "bad_qreg.qasm"
        p2.write_text(lin_src.replace("cx q[8],q[19];", "cx q[8],q[32];", 1), encoding="utf-8")
        run_expect_fail("2. Out-of-bounds qreg index q[32]",
                        ["--check-linear", str(p2), "Sigma0", "0", "87", "37"])

        # 3. Stubbed gate gidney_and_dg a,b,t { h t; }
        p3 = tdir / "stub_dg.qasm"
        p3.write_text(
            src.replace(
                "qreg q[5];",
                "gate gidney_and_dg a,b,t { h t; }\nqreg q[5];",
                1,
            ),
            encoding="utf-8",
        )
        run_expect_fail("3. Stubbed gate gidney_and_dg definition",
                        ["--check-1bit", str(p3), "ch", "1", "5", "4", "1", "1", "19", "20", "21"])

        # 4. Flipped CNOT wire in sha256_big_sigma0_min_cnot.qasm
        p4 = tdir / "flipped_cnot.qasm"
        p4.write_text(lin_src.replace("cx q[8],q[19];", "cx q[19],q[8];", 1), encoding="utf-8")
        run_expect_fail("4. Flipped CNOT wire in Sigma0 linear circuit",
                        ["--check-linear", str(p4), "Sigma0", "0", "87", "37"])

        # 5. Dropped T gate in gidney_and_td1 inside sha256_ch_1bit_td1.qasm
        ch_src = (ROOT / "qasm/gadgets/sha256_ch_1bit_td1.qasm").read_text(encoding="utf-8")
        p5 = tdir / "dropped_t.qasm"
        p5.write_text(ch_src.replace("t aux; ", "", 1), encoding="utf-8")
        run_expect_fail("5. Dropped T-gate in gidney_and_td1",
                        ["--check-1bit", str(p5), "ch", "0", "5", "4", "1", "0", "15", "15", "15"])

        # 6. Corrupted measurement fixup (deleted if (m == 1) cz) in sha256_ch_1bit_uncomp.qasm
        p6 = tdir / "corrupt_fixup.qasm"
        p6.write_text(src.replace("if (m == 1) cz q[0],q[1];\n", "", 1), encoding="utf-8")
        run_expect_fail("6. Deleted classical feedforward CZ fixup",
                        ["--check-1bit", str(p6), "ch", "1", "5", "4", "1", "1", "19", "20", "21"])

        # 7. Corrupted output wire permutation in sha256_small_sigma1_min_cnot.qasm
        s1_src = (ROOT / "qasm/linear/sha256_small_sigma1_min_cnot.qasm").read_text(encoding="utf-8")
        p7 = tdir / "corrupt_perm.qasm"
        p7.write_text(s1_src.replace("[1, 20,", "[20, 1,", 1), encoding="utf-8")
        run_expect_fail("7. Corrupted wire permutation perm[r] in sigma1",
                        ["--check-linear", str(p7), "sigma1", "0", "70", "31"])

        # 8. Corrupted carry propagation in gidney_mod4_adder_td1.qasm
        m4_src = (ROOT / "qasm/gadgets/gidney_mod4_adder_td1.qasm").read_text(encoding="utf-8")
        p8 = tdir / "corrupt_mod4.qasm"
        p8.write_text(m4_src.replace("cx q[8],q[1];", "cx q[8],q[2];", 1), encoding="utf-8")
        run_expect_fail("8. Corrupted carry wire in gidney_mod4_adder_td1",
                        ["--check-mod4", str(p8)])

        # 9. Mutated gate inside 926-qubit sha256_round_csa_td1.qasm (preserves AST metrics, breaks 64-round SHA-256!)
        r_src = (ROOT / "qasm/gadgets/sha256_round_csa_td1.qasm").read_text(encoding="utf-8")
        p9 = tdir / "corrupt_sha256_round.qasm"
        p9.write_text(r_src.replace("cx q[192],q[320];", "cx q[193],q[320];", 1), encoding="utf-8")
        run_expect_fail("9. Mutated gate wire in 926-qubit sha256_round_csa_td1.qasm",
                        ["--check-round", str(p9)])

    print("[PASS] ALL 9/9 C99 OpenQASM 2.0 negative tamper tests passed!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
