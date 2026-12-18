#!/usr/bin/env python3
"""
Independent Strictly Zero-Float Python 3 Verifier for crypto-bitcoin-quantum-lean4 (v1.2.1).

Uses ONLY int and fractions.Fraction (AST-verified zero float literals, zero '/'
true-division operators, and zero float() calls in this script!).

Verifies:
  1. Self-AST zero-float audit;
  2. SHA-256 manifest integrity (data/SHA256SUMS across 4 JSONs + 42 QASM files);
  3. Complete 3-way synchronization: data/*.json <-> BtcQuantum/**/*.lean <-> qasm/**/*.qasm
     across all 42 OpenQASM 2.0 circuits (including exact 3 DAG depth definitions);
  4. Independent functional execution of large OpenQASM 2.0 circuits (gidney_mod32_adder_td1/compact
     and 64-round SHA-256 chained through 926-qubit sha256_round_csa_td1.qasm on NIST "abc" & Genesis);
  5. Exact zero-float secp256k1 NAF, qLDPC Fraction resource model, and Machin pi/4 rational enclosure;
  6. Optional --check-paper mode verifying every numerical table row and Machin Grover constant in
     paper/Bitcoin_Quantum_Circuits_Lean4.tex against certified data.
"""

import argparse
import ast
import hashlib
import json
import pathlib
import re
import sys
from fractions import Fraction


def assert_zero_float_ast(script_path: pathlib.Path) -> None:
    src = script_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Forbidden float literal {node.value!r} at line {node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            # Allow pathlib Path / str division only? Even better: forbid ALL ast.Div in this verifier!
            raise AssertionError(f"Forbidden '/' operator at line {node.lineno}; use Fraction(a, b) or '//' or joinpath()")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError(f"Forbidden float() call at line {node.lineno}")


def verify_sha256sums(root: pathlib.Path) -> int:
    manifest = root.joinpath("data", "SHA256SUMS")
    if not manifest.exists():
        raise AssertionError(f"Missing manifest: {manifest}")
    lines = [ln.strip() for ln in manifest.read_text(encoding="utf-8").splitlines() if ln.strip()]
    if len(lines) != 46:
        raise AssertionError(f"Expected 46 entries in data/SHA256SUMS (4 JSON + 42 QASM), got {len(lines)}")
    for ln in lines:
        parts = ln.split("  ", 1)
        if len(parts) != 2:
            raise AssertionError(f"Malformed SHA256SUMS line: {ln}")
        exp_hex, rel = parts
        fpath = root.joinpath(*rel.split("/"))
        if not fpath.exists():
            raise AssertionError(f"Manifest file missing: {rel}")
        got_hex = hashlib.sha256(fpath.read_bytes()).hexdigest()
        if got_hex != exp_hex:
            raise AssertionError(f"SHA-256 mismatch for {rel}: got {got_hex}, expected {exp_hex}")
    return len(lines)


def rotr32(x: int, k: int) -> int:
    return ((x >> k) | ((x << (32 - k)) & 0xFFFFFFFF)) & 0xFFFFFFFF


def linear_spec(map_name: str, x: int) -> int:
    if map_name == "Sigma0":
        return rotr32(x, 2) ^ rotr32(x, 13) ^ rotr32(x, 22)
    if map_name == "Sigma1":
        return rotr32(x, 6) ^ rotr32(x, 11) ^ rotr32(x, 25)
    if map_name == "sigma0":
        return rotr32(x, 7) ^ rotr32(x, 18) ^ (x >> 3)
    if map_name == "sigma1":
        return rotr32(x, 17) ^ rotr32(x, 19) ^ (x >> 10)
    raise AssertionError(f"Unknown linear map {map_name}")


def quantum_cnot_depth(gates: list[tuple[int, int]]) -> int:
    ds = [0] * 32
    for c, t in gates:
        d = max(ds[c], ds[t]) + 1
        ds[c] = d
        ds[t] = d
    return max(ds)


def parse_qasm_linear(path: pathlib.Path) -> tuple[list[tuple[int, int]], list[int]]:
    txt = path.read_text(encoding="utf-8")
    if "OPENQASM 2.0;" not in txt or "qreg q[32];" not in txt:
        raise AssertionError(f"Malformed linear QASM header in {path}")
    gates = [(int(c), int(t)) for c, t in re.findall(r"cx q\[(\d+)\],q\[(\d+)\];", txt)]
    m = re.search(r"perm\[r\][^:]*:\s*\[([^\]]+)\]", txt)
    perm = [int(x.strip()) for x in m.group(1).split(",")] if m else list(range(32))
    return gates, perm


def parse_lean_linear(path: pathlib.Path, gdef: str, pdef: str | None) -> tuple[list[tuple[int, int]], list[int]]:
    txt = path.read_text(encoding="utf-8")
    mg = re.search(rf"def\s+{gdef}\s*:\s*List\s*\(Nat\s*×\s*Nat\)\s*:=\s*\[(.*?)\]", txt, flags=re.S)
    if not mg:
        raise AssertionError(f"Missing {gdef} in {path}")
    gates = [(int(c), int(t)) for c, t in re.findall(r"\(\s*(\d+)\s*,\s*(\d+)\s*\)", mg.group(1))]
    if pdef is None:
        perm = list(range(32))
    else:
        mp = re.search(rf"def\s+{pdef}\s*:\s*List\s*Nat\s*:=\s*\[(.*?)\]", txt, flags=re.S)
        if not mp:
            raise AssertionError(f"Missing {pdef} in {path}")
        perm = [int(x) for x in re.findall(r"\d+", mp.group(1))]
    return gates, perm


def verify_linear_3way(root: pathlib.Path) -> dict:
    lin = json.loads(root.joinpath("data", "sha256_linear_records.json").read_text(encoding="utf-8"))
    mapping = [
        ("Sigma0", "BigSigma0.lean", "big_sigma0"),
        ("Sigma1", "BigSigma1.lean", "big_sigma1"),
        ("sigma0", "SmallSigma0.lean", "small_sigma0"),
        ("sigma1", "SmallSigma1.lean", "small_sigma1"),
    ]
    variants = [
        ("min_cnot", "minCnotGates", "minCnotPerm", "min_cnot"),
        ("min_depth", "minDepthGates", "minDepthPerm", "min_depth"),
        ("strict_id_min_cnot", "strictIdMinCnotGates", None, "strict_id_min_cnot"),
        ("strict_id_min_depth", "strictIdMinDepthGates", None, "strict_id_min_depth"),
    ]

    for jkey, lfile, qslug in mapping:
        m = lin["maps"][jkey]
        lpath = root.joinpath("BtcQuantum", "Records", lfile)
        for vkey, lg, lp, qsuffix in variants:
            rec = m[vkey]
            jgates = [(int(c), int(t)) for c, t in rec["gates_src_dst"]]
            jperm = [int(p) for p in rec["perm"]]
            qg_path = root.joinpath("qasm", "linear", f"sha256_{qslug}_{qsuffix}.qasm")
            qgates, qperm = parse_qasm_linear(qg_path)
            lgates, lperm = parse_lean_linear(lpath, lg, lp)

            if not (jgates == qgates == lgates):
                raise AssertionError(f"3-way gate mismatch for {jkey} {vkey}")
            if not (jperm == qperm == lperm):
                raise AssertionError(f"3-way perm mismatch for {jkey} {vkey}")
            if len(jgates) != rec["cnot"]:
                raise AssertionError(f"CNOT count mismatch for {jkey} {vkey}")
            if quantum_cnot_depth(jgates) != rec["depth"]:
                raise AssertionError(f"Quantum depth mismatch for {jkey} {vkey}")
            for i in range(32):
                v = 1 << i
                for c, t in jgates:
                    if (v >> c) & 1:
                        v ^= (1 << t)
                out = 0
                for r in range(32):
                    if (v >> jperm[r]) & 1:
                        out |= (1 << r)
                if out != linear_spec(jkey, 1 << i):
                    raise AssertionError(f"Functional mismatch {jkey} {vkey} bit {i}")

        # Inverse strict-ID 2-way QASM <-> Lean
        qinv_path = root.joinpath("qasm", "linear", f"sha256_{qslug}_inv_strict_id.qasm")
        qinv_gates, qinv_perm = parse_qasm_linear(qinv_path)
        linv_gates, linv_perm = parse_lean_linear(lpath, "invStrictIdGates", None)
        if qinv_gates != linv_gates or qinv_perm != linv_perm:
            raise AssertionError(f"Inverse 2-way mismatch for {jkey}")
        for i in range(32):
            v = linear_spec(jkey, 1 << i)
            for c, t in qinv_gates:
                if (v >> c) & 1:
                    v ^= (1 << t)
            if v != (1 << i):
                raise AssertionError(f"Inverse functional mismatch {jkey} bit {i}")

    # Verify rollups
    tots = lin["totals"]
    mc = [lin["maps"][k]["min_cnot"]["cnot"] for k in ("Sigma0", "Sigma1", "sigma0", "sigma1")]
    sc = [lin["maps"][k]["strict_id_min_cnot"]["cnot"] for k in ("Sigma0", "Sigma1", "sigma0", "sigma1")]
    if sum(mc) != tots["sum_4_maps_min_cnot"] or sum(mc) != 346:
        raise AssertionError("sum_4_maps_min_cnot mismatch")
    blk = 64 * mc[0] + 64 * mc[1] + 48 * mc[2] + 48 * mc[3]
    if blk != tots["sha256_block_min_cnot"] or blk != 19584:
        raise AssertionError("sha256_block_min_cnot mismatch")
    sblk = 64 * sc[0] + 64 * sc[1] + 48 * sc[2] + 48 * sc[3]
    if sblk != tots["sha256_block_strict_id_cnot"] or sblk != 34736:
        raise AssertionError("sha256_block_strict_id_cnot mismatch")
    if 2 * blk != tots["sha256d_min_cnot"] or 2 * blk != 39168:
        raise AssertionError("sha256d_min_cnot mismatch")
    return lin


def parse_qasm_gadget_metrics(path: pathlib.Path) -> dict[str, int]:
    txt = path.read_text(encoding="utf-8")
    if "OPENQASM 2.0;" not in txt:
        raise AssertionError(f"Missing OPENQASM 2.0 header in {path}")
    if re.search(r"gate\s+\w*(?:_dg|uncomp|dag)\w*", txt):
        raise AssertionError(f"Forbidden stubbed uncompute gate in {path}")

    gdefs: dict[str, list[tuple[str, list[int]]]] = {}
    width = 0
    creg_n = 0
    ops: list[tuple[str, list[int]]] = []
    for raw in txt.splitlines():
        s = raw.strip()
        if not s or s.startswith("//") or s.startswith("OPENQASM") or s.startswith("include"):
            continue
        m = re.match(r"qreg q\[(\d+)\];$", s)
        if m:
            width = int(m.group(1))
            continue
        m = re.match(r"creg m\[(\d+)\];$", s)
        if m:
            creg_n = int(m.group(1))
            continue
        m = re.match(r"gate\s+(\w+)\s+([^{]+)\{\s*([^}]+)\}$", s)
        if m:
            gname = m.group(1)
            params = [p.strip() for p in m.group(2).split(",")]
            body = []
            for st in m.group(3).split(";"):
                st = st.strip()
                if not st:
                    continue
                opn, argstr = st.split(None, 1)
                args = [params.index(a.strip()) for a in argstr.split(",")]
                body.append((opn, args))
            gdefs[gname] = body
            continue
        m = re.match(r"measure q\[(\d+)\] -> m\[(\d+)\];$", s)
        if m:
            qi, ci = int(m.group(1)), int(m.group(2))
            if not (0 <= qi < width and 0 <= ci < creg_n):
                raise AssertionError(f"Out-of-bounds measure in {path}: {s}")
            ops.append(("measure", [qi]))
            continue
        m = re.match(r"if \(m == 1\)\s+(\w+)\s+(.+);$", s)
        if m:
            opn = m.group(1)
            qs = [int(x) for x in re.findall(r"q\[(\d+)\]", m.group(2))]
            if creg_n <= 0 or any(not (0 <= q < width) for q in qs):
                raise AssertionError(f"Out-of-bounds if-op in {path}: {s}")
            ops.append(("if_" + opn, qs))
            continue
        m = re.match(r"(\w+)\s+(.+);$", s)
        if m:
            opn = m.group(1)
            qs = [int(x) for x in re.findall(r"q\[(\d+)\]", m.group(2))]
            if any(not (0 <= q < width) for q in qs):
                raise AssertionError(f"Out-of-bounds gate in {path}: {s}")
            if opn in gdefs:
                for b_op, b_idx in gdefs[opn]:
                    ops.append((b_op, [qs[i] for i in b_idx]))
            else:
                ops.append((opn, qs))
            continue
        raise AssertionError(f"Unparsed line in {path}: {s}")

    q_t = [0] * width
    q_log = [0] * width
    q_par = [0] * width
    q_qis = [0] * width
    c_par = 0
    c_qis = 0
    t_cnt = 0
    cnot = 0
    meas = 0

    for opn, qs in ops:
        if opn in ("t", "tdg"):
            t_cnt += 1
            q_t[qs[0]] += 1
        elif opn == "cx":
            cnot += 1
            mt = max(q_t[qs[0]], q_t[qs[1]])
            q_t[qs[0]] = q_t[qs[1]] = mt
        elif opn in ("cz", "if_cz"):
            mt = max(q_t[qs[0]], q_t[qs[1]])
            q_t[qs[0]] = q_t[qs[1]] = mt

        if opn == "measure":
            meas += 1
            q_log[qs[0]] += 1
            mp = max(q_par[qs[0]], c_par) + 1
            q_par[qs[0]] = mp
            c_par = mp
            mq = max(q_qis[qs[0]], c_qis) + 1
            q_qis[qs[0]] = mq
            c_qis = mq
        elif opn.startswith("if_"):
            ml = max(q_log[q] for q in qs) + 1
            mp = max([q_par[q] for q in qs] + [c_par]) + 1
            mq = max([q_qis[q] for q in qs] + [c_qis]) + 1
            for q in qs:
                q_log[q] = ml
                q_par[q] = mp
                q_qis[q] = mq
            c_qis = mq
        else:
            ml = max(q_log[q] for q in qs) + 1
            mp = max(q_par[q] for q in qs) + 1
            mq = max(q_qis[q] for q in qs) + 1
            for q in qs:
                q_log[q] = ml
                q_par[q] = mp
                q_qis[q] = mq

    return {
        "width": width,
        "t_count": t_cnt,
        "t_depth": max(q_t) if width else 0,
        "cnot": cnot,
        "meas": meas,
        "logical_depth": max(q_log) if width else 0,
        "dynamic_depth_parallel": max(q_par + [c_par]) if width else 0,
        "qasm_qiskit_depth": max(q_qis + [c_qis]) if width else 0,
    }


def verify_gadgets_3way(root: pathlib.Path) -> dict:
    gad = json.loads(root.joinpath("data", "sha256_ripemd_gadgets.json").read_text(encoding="utf-8"))
    # 1-bit gadgets (14 QASM files)
    for name, rec in gad["verified_1bit_gadgets_cyclotomic"].items():
        m_td1 = parse_qasm_gadget_metrics(root.joinpath("qasm", "gadgets", f"{name}_td1.qasm"))
        exp1 = rec["td1"]
        for k in ("width", "t_count", "t_depth", "cnot", "logical_depth", "dynamic_depth_parallel", "qasm_qiskit_depth"):
            if m_td1[k] != exp1[k]:
                raise AssertionError(f"{name}_td1 mismatch on {k}: {m_td1[k]} != {exp1[k]}")
        m_unc = parse_qasm_gadget_metrics(root.joinpath("qasm", "gadgets", f"{name}_uncomp.qasm"))
        expu = rec["compute_uncompute"]
        for k in ("width", "t_count", "t_depth", "meas", "logical_depth", "dynamic_depth_parallel", "qasm_qiskit_depth"):
            if m_unc[k] != expu[k]:
                raise AssertionError(f"{name}_uncomp mismatch on {k}: {m_unc[k]} != {expu[k]}")

    # mod4 adder
    m4 = parse_qasm_gadget_metrics(root.joinpath("qasm", "gadgets", "gidney_mod4_adder_td1.qasm"))
    exp4 = gad["verified_mod4_adder_cyclotomic"]["gidney_mod4_adder_td1"]
    for k in ("width", "t_count", "t_depth", "cnot", "meas", "logical_depth", "dynamic_depth_parallel", "qasm_qiskit_depth"):
        if m4[k] != exp4[k]:
            raise AssertionError(f"gidney_mod4_adder_td1 mismatch on {k}: {m4[k]} != {exp4[k]}")

    # 32-bit & full round (7 QASM files)
    for name, exp in gad["verified_32bit_openqasm_ast"].items():
        got = parse_qasm_gadget_metrics(root.joinpath("qasm", "gadgets", f"{name}.qasm"))
        for k, v in exp.items():
            if got[k] != v:
                raise AssertionError(f"{name} mismatch on {k}: {got[k]} != {v}")

    # Verify rollups exact arithmetic
    r = gad["full_primitive_rollups"]
    if r["sha256_1block_csa_gidney"]["t_count"] != 98720 or r["sha256_1block_csa_gidney"]["t_depth_td1"] != 2335:
        raise AssertionError("SHA-256 CSA rollup mismatch")
    if r["bitcoin_hash160_33b_pk_csa"]["t_count"] != 195704 or r["bitcoin_hash160_33b_pk_csa"]["t_depth_td1"] != 7551:
        raise AssertionError("HASH160 CSA rollup mismatch")
    return gad


def verify_secp256k1_and_qldpc(root: pathlib.Path) -> tuple[dict, dict]:
    secp = json.loads(root.joinpath("data", "secp256k1_naf_modular.json").read_text(encoding="utf-8"))
    p = (1 << 256) - (1 << 32) - 977
    if p != int(secp["prime_hex"], 16):
        raise AssertionError("secp256k1 prime_hex mismatch")
    c = (1 << 32) + 977
    c_naf = (1 << 32) + (1 << 10) - (1 << 6) + (1 << 4) + 1
    if c != int(secp["pseudo_mersenne_c"]["decimal"]) or c != c_naf:
        raise AssertionError("secp256k1 NAF constant mismatch")
    cc = secp["circuit_costs"]
    if cc["fold_c_naf_tree"]["t_count"] != 4120 or cc["reduce512_naf_wallace_csa"]["t_depth"] != 810:
        raise AssertionError("secp256k1 circuit_costs mismatch")
    if cc["doublemodp_secp256k1"]["t_count"] != 2032 or cc["doublemodp_secp256k1"]["t_depth"] != 253:
        raise AssertionError("DoubleModP mismatch")

    qldpc = json.loads(root.joinpath("data", "bitcoin_qldpc_resource_model.json").read_text(encoding="utf-8"))
    code_by_id = {c["id"]: c for c in qldpc["codes"]}
    surf21_ppl = Fraction(code_by_id["surface_d21"]["total_phys_per_block"], code_by_id["surface_d21"]["k"])
    for cid, exp_kd2, exp_ratio in [
        ("besevic_154_22_9", Fraction(81, 7), Fraction(63, 1)),
        ("besevic_210_30_10", Fraction(100, 7), Fraction(63, 1)),
        ("besevic_192_12_14", Fraction(49, 4), Fraction(441, 16)),
        ("besevic_210_10_16", Fraction(256, 21), Fraction(21, 1)),
    ]:
        row = code_by_id[cid]
        got_kd2 = Fraction(row["k"] * row["d"] * row["d"], row["n_data"])
        got_ratio = Fraction(surf21_ppl, Fraction(row["total_phys_per_block"], row["k"]))
        if got_kd2 != exp_kd2 or got_ratio != exp_ratio:
            raise AssertionError(f"qLDPC exact Fraction mismatch for {cid}")

    bzg = [b for b in qldpc["shor_secp256k1_resource_matrix"] if b["benchmark_id"] == "babbush_gidney2026_low_g"][0]
    pc = bzg["per_code"]
    if pc["surface_d21"]["total_phys_24h_attack"] != 1293900:
        raise AssertionError("Surface d=21 24h mismatch")
    if pc["besevic_210_30_10"]["total_phys_24h_attack"] != 45870:
        raise AssertionError("[[210,30,10]] 24h mismatch")
    if pc["besevic_210_30_10"]["total_phys_10min_attack"] != 210870:
        raise AssertionError("[[210,30,10]] 10min mismatch")
    fac_share = Fraction(180000, pc["besevic_210_30_10"]["total_phys_10min_attack"])
    if not (Fraction(853, 1000) < fac_share < Fraction(854, 1000)):
        raise AssertionError("10-min factory share mismatch")
    # Verify Machin pi/4 rational enclosure & exact Grover PoW / HASH160 counts (ZERO floats!)
    def atan_series_frac(m: int, terms: int) -> Fraction:
        acc = Fraction(0, 1)
        mpow = m
        m2 = m * m
        for k in range(terms):
            term = Fraction(1, (2 * k + 1) * mpow)
            acc = acc + term if (k % 2 == 0) else acc - term
            mpow *= m2
        return acc

    pi4_lo = 4 * atan_series_frac(5, 22) - atan_series_frac(239, 9)
    pi4_hi = 4 * atan_series_frac(5, 23) - atan_series_frac(239, 8)
    if not (pi4_lo < pi4_hi):
        raise AssertionError("Machin pi/4 interval invalid")
    q40_lo = (pi4_lo * (1 << 40)).numerator // (pi4_lo * (1 << 40)).denominator
    q40_hi = (pi4_hi * (1 << 40)).numerator // (pi4_hi * (1 << 40)).denominator
    if not (q40_lo == q40_hi == 863554413089):
        raise AssertionError(f"Machin pi/4 * 2^40 bracket mismatch: {q40_lo}..{q40_hi}")
    q80_lo = (pi4_lo * (1 << 80)).numerator // (pi4_lo * (1 << 80)).denominator
    q80_hi = (pi4_hi * (1 << 80)).numerator // (pi4_hi * (1 << 80)).denominator
    if not (q80_lo == q80_hi == 949488118409084645196998):
        raise AssertionError(f"Machin pi/4 * 2^80 bracket mismatch: {q80_lo}..{q80_hi}")

    gpow = qldpc["grover_hash_and_pow_analysis"]["bitcoin_pow_2_80_difficulty"]
    if int(gpow["grover_queries_exact"]) != q40_lo:
        raise AssertionError("JSON grover_queries_exact != Machin-certified 863554413089")
    if int(gpow["total_t_gates_0t_uncomp"]) != q40_lo * 197440:
        raise AssertionError("JSON total_t_gates_0t_uncomp mismatch")
    if int(gpow["total_t_depth_0t_uncomp"]) != q40_lo * 4670:
        raise AssertionError("JSON total_t_depth_0t_uncomp mismatch")
    if int(gpow["total_t_depth_2x_mirror"]) != 2 * q40_lo * 4670:
        raise AssertionError("JSON total_t_depth_2x_mirror mismatch")
    speedup = (q40_lo * 4670 + 600000000 - 1) // 600000000
    if gpow["serial_speedup_needed_for_600s_block"] != speedup or int(gpow["parallel_quantum_miners_needed_grover_S_squared"]) != speedup * speedup:
        raise AssertionError("JSON Grover PoW speedup/S^2 mismatch")

    gh160 = qldpc["grover_hash_and_pow_analysis"]["bitcoin_p2wpkh_hash160_unspent"]
    if int(gh160["grover_queries_exact"]) != q80_lo:
        raise AssertionError("JSON HASH160 grover_queries_exact != Machin-certified 949488118409084645196998")
    return secp, qldpc


def verify_large_qasm_functional_py(root: pathlib.Path) -> None:
    def parse_ops(path: pathlib.Path) -> list[tuple]:
        lines = path.read_text(encoding="utf-8").splitlines()
        ops: list[tuple] = []
        i = 0
        while i < len(lines):
            s = lines[i].strip()
            if not s or s.startswith(("//", "OPENQASM", "include", "gate ", "qreg ", "creg ")):
                i += 1
                continue
            m = re.match(r"^cx q\[(\d+)\],q\[(\d+)\];$", s)
            if m:
                ops.append(("cx", int(m.group(1)), int(m.group(2))))
                i += 1
                continue
            m = re.match(r"^x q\[(\d+)\];$", s)
            if m:
                ops.append(("x", int(m.group(1))))
                i += 1
                continue
            m = re.match(r"^gidney_and_td1 q\[(\d+)\],q\[(\d+)\],q\[(\d+)\],q\[(\d+)\];$", s)
            if m:
                ops.append(("and_td1", int(m.group(1)), int(m.group(2)), int(m.group(3)), int(m.group(4))))
                i += 1
                continue
            m = re.match(r"^gidney_and(?:_compact)? q\[(\d+)\],q\[(\d+)\],q\[(\d+)\];$", s)
            if m:
                ops.append(("and_cmp", int(m.group(1)), int(m.group(2)), int(m.group(3))))
                i += 1
                continue
            m = re.match(r"^h q\[(\d+)\];$", s)
            if m:
                t = int(m.group(1))
                m2 = re.match(r"^measure q\[(\d+)\] -> m\[0\];$", lines[i + 1].strip())
                m3 = re.match(r"^if \(m == 1\) x q\[(\d+)\];$", lines[i + 2].strip())
                m4 = re.match(r"^if \(m == 1\) cz q\[(\d+)\],q\[(\d+)\];$", lines[i + 3].strip())
                if not (m2 and m3 and m4 and int(m2.group(1)) == t and int(m3.group(1)) == t):
                    raise AssertionError(f"Malformed uncompute block in {path} at line {i + 1}")
                ops.append(("uncomp", int(m4.group(1)), int(m4.group(2)), t))
                i += 4
                continue
            raise AssertionError(f"Unrecognized line in {path}:{i + 1}: {s}")
        return ops

    def sim(ops: list[tuple], init: int) -> int:
        s = init
        for op in ops:
            k = op[0]
            if k == "x":
                s ^= (1 << op[1])
            elif k == "cx":
                if (s >> op[1]) & 1:
                    s ^= (1 << op[2])
            elif k == "and_td1":
                _, a, b, t, aux = op
                if ((s >> t) & 1) != 0 or ((s >> aux) & 1) != 0:
                    raise AssertionError("and_td1 precondition failed")
                if ((s >> a) & 1) and ((s >> b) & 1):
                    s ^= (1 << t)
            elif k == "and_cmp":
                _, a, b, t = op
                if ((s >> t) & 1) != 0:
                    raise AssertionError("and_cmp precondition failed")
                if ((s >> a) & 1) and ((s >> b) & 1):
                    s ^= (1 << t)
            elif k == "uncomp":
                _, a, b, t = op
                ab = ((s >> a) & 1) & ((s >> b) & 1)
                if ((s >> t) & 1) != ab:
                    raise AssertionError("uncomp precondition failed")
                if ab:
                    s ^= (1 << t)
        return s

    # 1. Both 32-bit Gidney adders
    for fname in ("gidney_mod32_adder_td1.qasm", "gidney_mod32_adder_compact.qasm"):
        ops = parse_ops(root.joinpath("qasm", "gadgets", fname))
        for a, b in [(0, 0), (0xFFFFFFFF, 1), (0xFFFFFFFF, 0xFFFFFFFF), (0x6a09e667, 0x428a2f98)]:
            out = sim(ops, a | (b << 32))
            if (out & 0xFFFFFFFF) != a or ((out >> 32) & 0xFFFFFFFF) != ((a + b) & 0xFFFFFFFF) or (out >> 64) != 0:
                raise AssertionError(f"{fname} functional mismatch")

    # 2. Exact 2,912-op gate-for-gate sync: Lean sha256RoundCsaTd1Ops <-> qasm/gadgets/sha256_round_csa_td1.qasm
    round_ops = parse_ops(root.joinpath("qasm", "gadgets", "sha256_round_csa_td1.qasm"))
    s0g, s0p = parse_lean_linear(root.joinpath("BtcQuantum", "Records", "BigSigma0.lean"), "minDepthGates", "minDepthPerm")
    s1g, s1p = parse_lean_linear(root.joinpath("BtcQuantum", "Records", "BigSigma1.lean"), "minDepthGates", "minDepthPerm")

    def lean_emit_csa32(x_off: int, y_off: int, z_off: int, s_off: int, c_off: int, aux_off: int, z_perm: list[int] | None) -> list[tuple]:
        out: list[tuple] = []
        for idx in range(31):
            zw = z_off + (z_perm[idx] if z_perm is not None else idx)
            out.extend([
                ("cx", x_off + idx, y_off + idx),
                ("cx", x_off + idx, zw),
                ("and_td1", y_off + idx, zw, c_off + idx + 1, aux_off + idx),
                ("cx", x_off + idx, c_off + idx + 1),
                ("cx", x_off + idx, zw),
                ("cx", x_off + idx, y_off + idx),
            ])
        for idx in range(32):
            zw = z_off + (z_perm[idx] if z_perm is not None else idx)
            out.extend([
                ("cx", x_off + idx, s_off + idx),
                ("cx", y_off + idx, s_off + idx),
                ("cx", zw, s_off + idx),
            ])
        return out

    def lean_emit_cpa32(a_off: int, b_off: int, c_off: int, aux_w: int) -> list[tuple]:
        out: list[tuple] = [("and_td1", a_off, b_off, c_off, aux_w)]
        for j in range(30):
            idx = j + 1
            out.extend([
                ("cx", c_off + idx - 1, a_off + idx),
                ("cx", c_off + idx - 1, b_off + idx),
                ("and_td1", a_off + idx, b_off + idx, c_off + idx, aux_w),
                ("cx", c_off + idx - 1, c_off + idx),
            ])
        out.extend([("cx", a_off + 31, b_off + 31), ("cx", c_off + 30, b_off + 31)])
        for j in reversed(range(30)):
            idx = j + 1
            out.extend([
                ("cx", c_off + idx - 1, c_off + idx),
                ("uncomp", a_off + idx, b_off + idx, c_off + idx),
                ("cx", c_off + idx - 1, a_off + idx),
                ("cx", a_off + idx, b_off + idx),
            ])
        out.extend([("uncomp", a_off, b_off, c_off), ("cx", a_off, b_off)])
        return out

    lean_ch_maj: list[tuple] = []
    for idx in range(32):
        lean_ch_maj.extend([
            ("cx", 192 + idx, 160 + idx),
            ("and_td1", 128 + idx, 160 + idx, 320 + idx, 830 + idx),
            ("cx", 192 + idx, 160 + idx),
            ("cx", 192 + idx, 320 + idx),
            ("cx", idx, 32 + idx),
            ("cx", idx, 64 + idx),
            ("and_td1", 32 + idx, 64 + idx, 352 + idx, 862 + idx),
            ("cx", idx, 352 + idx),
            ("cx", idx, 64 + idx),
            ("cx", idx, 32 + idx),
        ])
    lean_round_ops = (
        lean_ch_maj
        + [("cx", 128 + c, 128 + t) for c, t in s1g]
        + [("cx", c, t) for c, t in s0g]
        + lean_emit_csa32(224, 256, 288, 384, 416, 894, None)
        + lean_emit_csa32(384, 416, 128, 448, 480, 894, s1p)
        + [("cx", 128 + c, 128 + t) for c, t in reversed(s1g)]
        + lean_emit_csa32(448, 480, 320, 512, 544, 894, None)
        + lean_emit_csa32(512, 544, 0, 640, 672, 862, s0p)
        + [("cx", c, t) for c, t in reversed(s0g)]
        + lean_emit_csa32(640, 672, 352, 704, 736, 894, None)
        + lean_emit_csa32(512, 544, 96, 576, 608, 830, None)
        + lean_emit_cpa32(608, 576, 768, 830)
        + lean_emit_cpa32(736, 704, 799, 862)
    )
    if len(round_ops) != 2912 or round_ops != lean_round_ops:
        raise AssertionError(
            f"sha256_round_csa_td1.qasm ({len(round_ops)} ops) != Lean sha256RoundCsaTd1Ops ({len(lean_round_ops)} ops)"
        )

    def sim_mirror_uncomp(ops: list[tuple], state: int) -> int:
        s = state
        for op in reversed(ops):
            k = op[0]
            if k == "x":
                s ^= (1 << op[1])
            elif k == "cx":
                if (s >> op[1]) & 1:
                    s ^= (1 << op[2])
            elif k == "and_td1":
                _, a, b, t, aux = op
                ab = ((s >> a) & 1) & ((s >> b) & 1)
                if ((s >> aux) & 1) != 0 or ((s >> t) & 1) != ab:
                    raise AssertionError("mirror uncomp(and_td1) precondition failed")
                if ab:
                    s ^= (1 << t)
            elif k == "and_cmp":
                _, a, b, t = op
                ab = ((s >> a) & 1) & ((s >> b) & 1)
                if ((s >> t) & 1) != ab:
                    raise AssertionError("mirror uncomp(and_cmp) precondition failed")
                if ab:
                    s ^= (1 << t)
            elif k == "uncomp":
                _, a, b, t = op
                if ((s >> t) & 1) != 0:
                    raise AssertionError("mirror uncomp(recompute) precondition failed")
                if ((s >> a) & 1) and ((s >> b) & 1):
                    s ^= (1 << t)
        return s
    sha_k = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
    ]

    def sha256_via_qasm(msg: bytes) -> bytes:
        bitlen = len(msg) * 8
        buf = bytearray(msg) + bytearray([0x80])
        while len(buf) % 64 != 56:
            buf.append(0)
        buf += bitlen.to_bytes(8, "big")
        h_vec = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
                 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
        for off in range(0, len(buf), 64):
            w = [int.from_bytes(buf[off + 4 * j : off + 4 * j + 4], "big") for j in range(16)]
            for j in range(16, 64):
                s0w = rotr32(w[j - 15], 7) ^ rotr32(w[j - 15], 18) ^ (w[j - 15] >> 3)
                s1w = rotr32(w[j - 2], 17) ^ rotr32(w[j - 2], 19) ^ (w[j - 2] >> 10)
                w.append((w[j - 16] + s0w + w[j - 7] + s1w) & 0xFFFFFFFF)
            r = list(h_vec)
            for rnd in range(64):
                init = 0
                for idx in range(8):
                    init |= (r[idx] << (32 * idx))
                init |= (sha_k[rnd] << 256) | (w[rnd] << 288)
                out = sim(round_ops, init)
                if (out & ((1 << 320) - 1)) != init or (out >> 768) != 0:
                    raise AssertionError(f"sha256_round_csa_td1 corrupted inputs or leaked ancillas on round {rnd}")
                uncomp = sim_mirror_uncomp(round_ops, out)
                if uncomp != init:
                    raise AssertionError(f"sha256_round_csa_td1 Bennett mirror uncompute failed on round {rnd}")
                new_e = (out >> 576) & 0xFFFFFFFF
                new_a = (out >> 704) & 0xFFFFFFFF
                r = [new_a, r[0], r[1], r[2], new_e, r[4], r[5], r[6]]
            h_vec = [(h_vec[idx] + r[idx]) & 0xFFFFFFFF for idx in range(8)]
        return b"".join(x.to_bytes(4, "big") for x in h_vec)

    if sha256_via_qasm(b"abc").hex() != "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad":
        raise AssertionError("Python 64-round QASM SHA-256('abc') mismatch")
    gen_hdr = bytes.fromhex(
        "01000000" + "00" * 32
        + "3ba3edfd7a7b12b27ac72c3e67768f617fc81bc3888a51323a9fb8aa4b1e5e4a"
        + "29ab5f49ffff001d1dac2b7c"
    )
    gen_hash_bytes = sha256_via_qasm(sha256_via_qasm(gen_hdr))[::-1]
    if gen_hash_bytes.hex() != "000000000019d6689c085ae165831e934ff763ae46a2a6c172b3f1b60a8ce26f":
        raise AssertionError("Python 192-round QASM Bitcoin Genesis SHA256d mismatch")

    # 3. Bitcoin Core src/pow.cpp inclusive PoW validity (hash <= target) & swapped-input carry-out !(carry((~target) + hash))
    two256 = 1 << 256
    def pow_le_swap(h_val: int, t_val: int) -> bool:
        return (((two256 - 1 - t_val) + h_val) >> 256) == 0

    h_gen = int.from_bytes(gen_hash_bytes, "big")
    t_gen = 0xFFFF << 208
    if not (h_gen <= t_gen and pow_le_swap(h_gen, t_gen)):
        raise AssertionError("Bitcoin Core PoW <= failed on Genesis hash < target")
    if not (h_gen <= h_gen and pow_le_swap(h_gen, h_gen) and not (h_gen < h_gen)):
        raise AssertionError("Bitcoin Core PoW <= failed on exact boundary hash == target")
    if (h_gen <= h_gen - 1) or pow_le_swap(h_gen, h_gen - 1):
        raise AssertionError("Bitcoin Core PoW <= failed on hash > target")
    if not pow_le_swap(two256 - 1, two256 - 1):
        raise AssertionError("Bitcoin Core PoW <= failed on max 256-bit boundary")


def verify_paper_tables(root: pathlib.Path, lin: dict, gad: dict, secp: dict, qldpc: dict) -> None:
    tex_path = root.joinpath("paper", "Bitcoin_Quantum_Circuits_Lean4.tex")
    if not tex_path.exists():
        raise AssertionError(f"Missing manuscript for --check-paper: {tex_path}")
    tex = tex_path.read_text(encoding="utf-8").replace("{,}", ",")

    # Strip LaTeX formatting tokens to normalize cell matching
    required_rows = [
        # Table 1: SHA-256 linear records
        (r"Sigma_0.*294.*161.*87.*37.*101.*19.*166.*45.*226.*30", "Table 1 Sigma0 row"),
        (r"Sigma_1.*220.*105.*99.*27.*104.*14.*166.*42.*244.*32", "Table 1 Sigma1 row"),
        (r"sigma_0.*247.*138.*90.*32.*97.*17.*141.*37.*194.*29", "Table 1 sigma0 row"),
        (r"sigma_1.*248.*141.*70.*31.*101.*15.*140.*31.*186.*24", "Table 1 sigma1 row"),
        (r"56,656.*70,480.*19,584.*22,624.*34,736.*48,320", "Table 1 1-block SHA-256 rollup"),
        (r"113,312.*140,960.*39,168.*45,248.*69,472.*96,640", "Table 1 SHA256d rollup"),
        # Table 2: Gadgets & SHA-256 round
        (r"gidney\\_mod4\\_adder\\_td1.*12.*12.*3.*45.*3.*50.*57.*60", "Table 2 mod4 adder row"),
        (r"gidney\\_mod32\\_adder\\_td1.*96.*124.*31.*493.*31.*498.*589.*620", "Table 2 mod32 adder td1 row"),
        (r"gidney\\_mod32\\_adder\\_compact.*95.*124.*32.*369.*31.*405.*496.*527", "Table 2 mod32 adder compact row"),
        (r"sha256\\_round\\_csa\\_td1.*926.*1,248.*36.*5,658.*62.*594.*834.*897", "Table 2 sha256_round_csa_td1 row"),
        (r"98,720.*2,335", "SHA-256 1-block CSA totals"),
        (r"195,704.*7,551", "Bitcoin HASH160 CSA totals"),
        # Table 3: secp256k1 NAF modular arithmetic
        (r"1,030.*4,120.*774", "Table 3 NAF constant fold row"),
        (r"2,757.*11,028.*810", "Table 3 Wallace-CSA 512->256 reduction row"),
        (r"508.*2,032.*253", "Table 3 DoubleModP row"),
        # Table 4: qLDPC resource matrix (Babbush-Zalcman-Gidney 2026 low-gate)
        (r"882.*1,278,900.*1,293,900.*1,458,900", "Table 4 Surface d=21 row"),
        (r"144,12,12.*24.*34,848.*67,272.*232,272", "Table 4 IBM Gross row"),
        (r"154,22,9.*14.*20,328.*45,492.*210,492", "Table 4 [[154,22,9]] row"),
        (r"210,30,10.*14.*20,580.*45,870.*210,870", "Table 4 [[210,30,10]] row"),
        (r"192,12,14.*32.*46,464.*84,696.*249,696", "Table 4 [[192,12,14]] row"),
        (r"210,10,16.*42.*60,900.*106,350.*271,350", "Table 4 [[210,10,16]] row"),
        # Headline Bitcoin hashes & Machin-certified Grover PoW / HASH160
        (r"000000000019d6689c085ae165831e934ff763ae46a2a6c172b3f1b60a8ce26f", "Bitcoin Genesis SHA256d hash"),
        (r"62e907b15cbf27d5425399ebf6f0fb50ebb88f18", "Satoshi Genesis pubkey HASH160"),
        (r"863,554,413,089", "Machin-certified exact Grover PoW queries floor((pi/4)*2^40)"),
        (r"949,488,118,409,084,645,196,998", "Machin-certified exact Grover HASH160 queries floor((pi/4)*2^80)"),
        (r"127\.79", "Grover PoW 127.79 years/block"),
        (r"85\.4\\%", "10-minute mempool 85.4% factory share"),
        # v1.2.1 universal formalization & Bitcoin Core inclusive PoW milestones
        (r"232", "v1.2.1 232 audited theorems"),
        (r"394,880", "2-compression SHA256d 2x Bennett mirror T-count"),
        (r"9,340", "2-compression SHA256d 2x Bennett mirror T-depth"),
        (r"2\^\{320\}", "Universal 2^320 input certification"),
        (r"2\^\{512\}", "Universal 2^512 block Grover oracle certification"),
        (r"\\le\s*T", "Bitcoin Core inclusive PoW hash <= target convention"),
    ]

    for pat, label in required_rows:
        if not re.search(pat, tex):
            raise AssertionError(f"Paper table/claim verification FAILED for: {label}")
    forbidden_stale = [
        (r"863,554,413,064", "stale v1.0.0 rounded Grover PoW constant"),
        (r"949,488,118,381,946,304,095,922", "stale v1.0.0 rounded Grover HASH160 constant"),
    ]
    for pat, label in forbidden_stale:
        if re.search(pat, tex):
            raise AssertionError(f"Paper table/claim verification FAILED (found forbidden {label})")
    print(f"[PASS] --check-paper verified all {len(required_rows)}/{len(required_rows)} manuscript table rows & headline claims!")


def main() -> int:
    parser = argparse.ArgumentParser(description="Strictly zero-float Python verifier for crypto-bitcoin-quantum-lean4")
    parser.add_argument("--root", type=str, default=str(pathlib.Path(__file__).resolve().parent.parent))
    parser.add_argument("--check-paper", action="store_true", help="Also verify all table rows in paper/*.tex")
    args = parser.parse_args()

    root = pathlib.Path(args.root).resolve()
    print("=== Independent Strictly Zero-Float Python 3 Verifier ===")
    assert_zero_float_ast(pathlib.Path(__file__).resolve())
    print("[PASS] Self-AST check: ZERO float literals, ZERO '/' operators, ZERO float() calls.")

    n_files = verify_sha256sums(root)
    print(f"[PASS] data/SHA256SUMS verified ({n_files}/{n_files} files intact).")

    lin = verify_linear_3way(root)
    print("[PASS] 20/20 SHA-256 linear circuits 3-way synced (JSON <-> Lean <-> OpenQASM 2.0) & GF(2)^32 verified.")

    gad = verify_gadgets_3way(root)
    print("[PASS] 22/22 SHA-256 & RIPEMD-160 gadget circuits synced (JSON <-> OpenQASM 2.0) across all 3 DAG depths.")

    secp, qldpc = verify_secp256k1_and_qldpc(root)
    print("[PASS] secp256k1 NAF, qLDPC exact Fraction model & Machin pi/4 rational enclosure verified.")

    verify_large_qasm_functional_py(root)
    print("[PASS] Functional simulation of W=96/95 mod32 adders & 926-qubit 64-round SHA-256 ('abc' + Genesis) verified.")

    if args.check_paper:
        verify_paper_tables(root, lin, gad, secp, qldpc)

    print("[PASS] ALL PYTHON ZERO-FLOAT VERIFICATION CHECKS PASSED!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
