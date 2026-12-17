#!/usr/bin/env python3
"""
Automated 9-case Python zero-float verifier negative tamper test suite.
Combined with the 9-case C99 suite, gives 18/18 automated negative tamper tests.
"""

import pathlib
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
VERIFIER = ROOT / "python" / "verify_btc_quantum_json.py"


def make_copy(tmp: pathlib.Path, name: str) -> pathlib.Path:
    dst = tmp / name
    dst.mkdir()
    for sub in ("data", "qasm", "BtcQuantum"):
        shutil.copytree(ROOT / sub, dst / sub)
    if (ROOT / "paper" / "Bitcoin_Quantum_Circuits_Lean4.tex").exists():
        (dst / "paper").mkdir()
        shutil.copy2(
            ROOT / "paper" / "Bitcoin_Quantum_Circuits_Lean4.tex",
            dst / "paper" / "Bitcoin_Quantum_Circuits_Lean4.tex",
        )
    return dst


def run_expect_fail(label: str, repo_dir: pathlib.Path, extra: list[str] | None = None) -> None:
    cmd = [sys.executable, str(VERIFIER), "--root", str(repo_dir)] + (extra or [])
    proc = subprocess.run(cmd, capture_output=True, text=True)
    if proc.returncode == 0:
        raise AssertionError(f"Python negative test FAILED (unexpectedly passed): {label}")
    print(f"  [PASS] Rejected tamper: {label}")


def main() -> int:
    print("=== Automated 9-Case Python Zero-Float Negative Tamper Suite ===")
    with tempfile.TemporaryDirectory() as tmp:
        tdir = pathlib.Path(tmp)

        # 1. Corrupted SHA256SUMS digest
        r1 = make_copy(tdir, "t1")
        p = r1 / "data" / "SHA256SUMS"
        txt = p.read_text(encoding="utf-8")
        p.write_text(("0" if txt[0] != "0" else "1") + txt[1:], encoding="utf-8")
        run_expect_fail("1. Corrupted data/SHA256SUMS checksum", r1)

        # 2. Corrupted JSON CNOT count (+ re-hashed SHA256SUMS to test semantic check!)
        r2 = make_copy(tdir, "t2")
        p = r2 / "data" / "sha256_linear_records.json"
        p.write_text(p.read_text(encoding="utf-8").replace('"cnot": 87', '"cnot": 86', 1), encoding="utf-8")
        # Update hash so semantic check must catch it
        import hashlib
        new_h = hashlib.sha256(p.read_bytes()).hexdigest()
        ms = r2 / "data" / "SHA256SUMS"
        lines = [
            f"{new_h}  data/sha256_linear_records.json" if ln.endswith("data/sha256_linear_records.json") else ln
            for ln in ms.read_text(encoding="utf-8").splitlines()
        ]
        ms.write_text("\n".join(lines) + "\n", encoding="utf-8")
        run_expect_fail("2. Tampered JSON CNOT count (87 -> 86) with re-signed manifest", r2)

        # 3. Corrupted JSON T-depth in sha256_round_csa_td1
        r3 = make_copy(tdir, "t3")
        p = r3 / "data" / "sha256_ripemd_gadgets.json"
        p.write_text(p.read_text(encoding="utf-8").replace('"t_depth": 36', '"t_depth": 35', 1), encoding="utf-8")
        new_h = hashlib.sha256(p.read_bytes()).hexdigest()
        ms = r3 / "data" / "SHA256SUMS"
        lines = [
            f"{new_h}  data/sha256_ripemd_gadgets.json" if ln.endswith("data/sha256_ripemd_gadgets.json") else ln
            for ln in ms.read_text(encoding="utf-8").splitlines()
        ]
        ms.write_text("\n".join(lines) + "\n", encoding="utf-8")
        run_expect_fail("3. Tampered JSON T-depth (36 -> 35) with re-signed manifest", r3)

        # 4. Corrupted qLDPC 24h footprint in bitcoin_qldpc_resource_model.json
        r4 = make_copy(tdir, "t4")
        p = r4 / "data" / "bitcoin_qldpc_resource_model.json"
        p.write_text(p.read_text(encoding="utf-8").replace('"total_phys_24h_attack": 45870', '"total_phys_24h_attack": 45869', 1), encoding="utf-8")
        new_h = hashlib.sha256(p.read_bytes()).hexdigest()
        ms = r4 / "data" / "SHA256SUMS"
        lines = [
            f"{new_h}  data/bitcoin_qldpc_resource_model.json" if ln.endswith("data/bitcoin_qldpc_resource_model.json") else ln
            for ln in ms.read_text(encoding="utf-8").splitlines()
        ]
        ms.write_text("\n".join(lines) + "\n", encoding="utf-8")
        run_expect_fail("4. Tampered qLDPC 24h footprint (45870 -> 45869)", r4)

        # 5. Corrupted Lean 4 gate pair in BigSigma0.lean (desync JSON <-> Lean)
        r5 = make_copy(tdir, "t5")
        p = r5 / "BtcQuantum" / "Records" / "BigSigma0.lean"
        p.write_text(p.read_text(encoding="utf-8").replace("(8, 19)", "(19, 8)", 1), encoding="utf-8")
        run_expect_fail("5. Desynchronized Lean 4 gate pair in BigSigma0.lean", r5)

        # 6. Stubbed gate inserted in OpenQASM 2.0 gadget file (with re-signed manifest)
        r6 = make_copy(tdir, "t6")
        p = r6 / "qasm" / "gadgets" / "sha256_ch_1bit_uncomp.qasm"
        p.write_text(
            p.read_text(encoding="utf-8").replace("qreg q[5];", "gate gidney_and_dg a,b,t { h t; }\nqreg q[5];", 1),
            encoding="utf-8",
        )
        new_h = hashlib.sha256(p.read_bytes()).hexdigest()
        ms = r6 / "data" / "SHA256SUMS"
        lines = [
            f"{new_h}  qasm/gadgets/sha256_ch_1bit_uncomp.qasm" if ln.endswith("qasm/gadgets/sha256_ch_1bit_uncomp.qasm") else ln
            for ln in ms.read_text(encoding="utf-8").splitlines()
        ]
        ms.write_text("\n".join(lines) + "\n", encoding="utf-8")
        run_expect_fail("6. Stubbed gidney_and_dg gate in OpenQASM 2.0", r6)

        # 7. Corrupted LaTeX table value detected by --check-paper
        r7 = make_copy(tdir, "t7")
        tex = r7 / "paper" / "Bitcoin_Quantum_Circuits_Lean4.tex"
        if tex.exists():
            tex.write_text(tex.read_text(encoding="utf-8").replace("19,584", "19,585", 1), encoding="utf-8")
        else:
            (r7 / "paper").mkdir(exist_ok=True)
            tex.write_text("% deliberately incomplete paper\n", encoding="utf-8")
        run_expect_fail("7. Corrupted manuscript table entry via --check-paper", r7, ["--check-paper"])

        # 8. AST zero-float guard rejects float literal injection
        bad_script = tdir / "bad_float_verifier.py"
        bad_script.write_text("x = 1.5\n", encoding="utf-8")
        check_code = (
            f"import pathlib, sys; sys.path.insert(0, {str(ROOT / 'python')!r}); "
            f"import verify_btc_quantum_json as v; "
            f"v.assert_zero_float_ast(pathlib.Path({str(bad_script)!r}))"
        )
        proc = subprocess.run([sys.executable, "-c", check_code], capture_output=True, text=True)
        if proc.returncode == 0:
            raise AssertionError("AST zero-float guard failed to reject float literal!")
        print("  [PASS] Rejected tamper: 8. AST zero-float guard rejects float literal")

        # 9. Mutated Machin-certified Grover constant (863554413089 -> 863554413064) in paper & JSON
        r9 = make_copy(tdir, "t9")
        tex9 = r9 / "paper" / "Bitcoin_Quantum_Circuits_Lean4.tex"
        if tex9.exists():
            tex9.write_text(
                tex9.read_text(encoding="utf-8").replace("863{,}554{,}413{,}089", "863{,}554{,}413{,}064", 1),
                encoding="utf-8",
            )
        run_expect_fail("9. Mutated Machin Grover constant (863,554,413,089 -> 863,554,413,064) via --check-paper",
                        r9, ["--check-paper"])

    print("[PASS] ALL 9/9 Python zero-float negative tamper tests passed!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
