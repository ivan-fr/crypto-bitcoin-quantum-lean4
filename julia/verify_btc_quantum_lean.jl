#!/usr/bin/env julia
# Independent Pure-Stdlib Julia Verifier for crypto-bitcoin-quantum-lean4 (v1.2.1)
# Zero external packages, zero JSON dependencies: parses BtcQuantum/Records/*.lean
# and large OpenQASM 2.0 circuits directly.

using Printf

const ROOT = abspath(joinpath(@__DIR__, ".."))

# ---------------- 1. Parse & Verify All 20 Linear Circuits Directly from Lean 4 ----------------

rotr32(x::UInt32, k::Int) = (x >> k) | (x << (32 - k))
rotl32(x::UInt32, k::Int) = (x << k) | (x >> (32 - k))

big_sigma0(x::UInt32) = rotr32(x, 2) ⊻ rotr32(x, 13) ⊻ rotr32(x, 22)
big_sigma1(x::UInt32) = rotr32(x, 6) ⊻ rotr32(x, 11) ⊻ rotr32(x, 25)
small_sigma0(x::UInt32) = rotr32(x, 7) ⊻ rotr32(x, 18) ⊻ (x >> 3)
small_sigma1(x::UInt32) = rotr32(x, 17) ⊻ rotr32(x, 19) ⊻ (x >> 10)

function parse_lean_gates(src::String, defname::String)
    re = Regex("def\\s+" * defname * "\\s*:\\s*List\\s*\\(Nat\\s*×\\s*Nat\\)\\s*:=\\s*\\[(.*?)\\]", "s")
    m = match(re, src)
    m === nothing && error("Could not find $defname in Lean source")
    gates = Tuple{Int,Int}[]
    for pm in eachmatch(r"\(\s*(\d+)\s*,\s*(\d+)\s*\)", m.captures[1])
        push!(gates, (parse(Int, pm.captures[1]), parse(Int, pm.captures[2])))
    end
    return gates
end

function parse_lean_perm(src::String, defname::String)
    re = Regex("def\\s+" * defname * "\\s*:\\s*List\\s*Nat\\s*:=\\s*\\[(.*?)\\]", "s")
    m = match(re, src)
    m === nothing && error("Could not find $defname in Lean source")
    return [parse(Int, x.match) for x in eachmatch(r"\d+", m.captures[1])]
end

function quantum_cnot_depth(gates::Vector{Tuple{Int,Int}})
    ds = zeros(Int, 32)
    for (c, t) in gates
        d = max(ds[c + 1], ds[t + 1]) + 1
        ds[c + 1] = d
        ds[t + 1] = d
    end
    return maximum(ds)
end

function verify_linear_lean_records()
    specs = [
        ("BigSigma0.lean", big_sigma0, (87, 37), (101, 19), (166, 45), (226, 30), (166, 45)),
        ("BigSigma1.lean", big_sigma1, (99, 27), (104, 14), (166, 42), (244, 32), (166, 42)),
        ("SmallSigma0.lean", small_sigma0, (90, 32), (97, 17), (141, 37), (194, 29), (141, 37)),
        ("SmallSigma1.lean", small_sigma1, (70, 31), (101, 15), (140, 31), (186, 24), (140, 31)),
    ]

    total_checked = 0
    for (fname, fn, mc, md, sc, sd, inv_exp) in specs
        src = read(joinpath(ROOT, "BtcQuantum", "Records", fname), String)
        variants = [
            ("minCnotGates", "minCnotPerm", mc, false),
            ("minDepthGates", "minDepthPerm", md, false),
            ("strictIdMinCnotGates", nothing, sc, false),
            ("strictIdMinDepthGates", nothing, sd, false),
            ("invStrictIdGates", nothing, inv_exp, true),
        ]
        for (gdef, pdef, (exp_cnot, exp_d), is_inv) in variants
            gates = parse_lean_gates(src, gdef)
            perm = pdef === nothing ? collect(0:31) : parse_lean_perm(src, pdef)
            length(gates) == exp_cnot || error("$fname $gdef CNOT count $(length(gates)) != $exp_cnot")
            qd = quantum_cnot_depth(gates)
            qd == exp_d || error("$fname $gdef depth $qd != $exp_d")
            sort(perm) == collect(0:31) || error("$fname $gdef invalid permutation")
            for i in 0:31
                x = UInt32(1) << i
                v = is_inv ? fn(x) : x
                for (c, t) in gates
                    if ((v >> c) & UInt32(1)) == UInt32(1)
                        v ⊻= (UInt32(1) << t)
                    end
                end
                out = UInt32(0)
                for r in 0:31
                    if ((v >> perm[r + 1]) & UInt32(1)) == UInt32(1)
                        out |= (UInt32(1) << r)
                    end
                end
                expected = is_inv ? x : fn(x)
                out == expected || error("$fname $gdef basis e_$i mismatch")
            end
            total_checked += 1
        end
    end
    @assert total_checked == 20
    println("[PASS] 20/20 Lean 4 SHA-256 linear circuits parsed directly and verified over GF(2)^32.")
end

# ---------------- 2. Independent Pure-Julia FIPS 180-4 SHA-256 & RIPEMD-160 ----------------

const SHA256_K = UInt32[
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

function sha256_bytes(msg::Vector{UInt8})
    bitlen = UInt64(length(msg)) * UInt64(8)
    buf = copy(msg)
    push!(buf, 0x80)
    while length(buf) % 64 != 56
        push!(buf, 0x00)
    end
    for sh in 56:-8:0
        push!(buf, UInt8((bitlen >> sh) & 0xff))
    end
    H = UInt32[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
               0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
    w = zeros(UInt32, 64)
    for off in 1:64:length(buf)
        for i in 0:15
            b0 = UInt32(buf[off + 4i]); b1 = UInt32(buf[off + 4i + 1])
            b2 = UInt32(buf[off + 4i + 2]); b3 = UInt32(buf[off + 4i + 3])
            w[i + 1] = (b0 << 24) | (b1 << 16) | (b2 << 8) | b3
        end
        for i in 17:64
            w[i] = w[i - 16] + small_sigma0(w[i - 15]) + w[i - 7] + small_sigma1(w[i - 2])
        end
        a, b, c, d, e, f, g, h = H
        for i in 1:64
            ch = (e & f) ⊻ ((~e) & g)
            maj = (a & b) ⊻ (a & c) ⊻ (b & c)
            t1 = h + big_sigma1(e) + ch + SHA256_K[i] + w[i]
            t2 = big_sigma0(a) + maj
            h = g; g = f; f = e; e = d + t1; d = c; c = b; b = a; a = t1 + t2
        end
        H[1] += a; H[2] += b; H[3] += c; H[4] += d
        H[5] += e; H[6] += f; H[7] += g; H[8] += h
    end
    out = UInt8[]
    for x in H
        push!(out, UInt8((x >> 24) & 0xff), UInt8((x >> 16) & 0xff), UInt8((x >> 8) & 0xff), UInt8(x & 0xff))
    end
    return out
end

function rmd_f(j::Int, x::UInt32, y::UInt32, z::UInt32)
    j < 16 && return x ⊻ y ⊻ z
    j < 32 && return (x & y) | ((~x) & z)
    j < 48 && return (x | (~y)) ⊻ z
    j < 64 && return (x & z) | (y & (~z))
    return x ⊻ (y | (~z))
end

function ripemd160_bytes(msg::Vector{UInt8})
    rl = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15, 7,4,13,1,10,6,15,3,12,0,9,5,2,14,11,8,
          3,10,14,4,9,15,8,1,2,7,0,6,13,11,5,12, 1,9,11,10,0,8,12,4,13,3,7,15,14,5,6,2,
          4,0,5,9,7,12,2,10,14,1,3,8,11,6,15,13]
    rr = [5,14,7,0,9,2,11,4,13,6,15,8,1,10,3,12, 6,11,3,7,0,13,5,10,14,15,8,12,4,9,1,2,
          15,5,1,3,7,14,6,9,11,8,12,2,10,0,4,13, 8,6,4,1,3,11,15,0,5,12,2,13,9,7,10,14,
          12,15,10,4,1,5,8,7,6,2,13,14,0,3,9,11]
    sl = [11,14,15,12,5,8,7,9,11,13,14,15,6,7,9,8, 7,6,8,13,11,9,7,15,7,12,15,9,11,7,13,12,
          11,13,6,7,14,9,13,15,14,8,13,6,5,12,7,5, 11,12,14,15,14,15,9,8,9,14,5,6,8,6,5,12,
          9,15,5,11,6,8,13,12,5,12,13,14,11,8,5,6]
    sr = [8,9,9,11,13,15,15,5,7,7,8,11,14,14,12,6, 9,13,15,7,12,8,9,11,7,7,12,7,6,15,13,11,
          9,7,15,11,8,6,6,14,12,13,5,14,13,13,7,5, 15,5,8,11,14,14,6,14,6,9,12,9,12,5,15,8,
          8,5,12,9,12,5,14,6,8,13,6,5,15,13,11,11]
    kl = UInt32[0x00000000, 0x5a827999, 0x6ed9eba1, 0x8f1bbcdc, 0xa953fd4e]
    kr = UInt32[0x50a28be6, 0x5c4dd124, 0x6d703ef3, 0x7a6d76e9, 0x00000000]

    bitlen = UInt64(length(msg)) * UInt64(8)
    buf = copy(msg)
    push!(buf, 0x80)
    while length(buf) % 64 != 56
        push!(buf, 0x00)
    end
    for sh in 0:8:56
        push!(buf, UInt8((bitlen >> sh) & 0xff))
    end
    H = UInt32[0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0]
    X = zeros(UInt32, 16)
    for off in 1:64:length(buf)
        for i in 0:15
            X[i + 1] = UInt32(buf[off + 4i]) | (UInt32(buf[off + 4i + 1]) << 8) |
                       (UInt32(buf[off + 4i + 2]) << 16) | (UInt32(buf[off + 4i + 3]) << 24)
        end
        al, bl, cl, dl, el = H
        ar, br, cr, dr, er = H
        for j in 0:79
            grp = div(j, 16) + 1
            tl = rotl32(al + rmd_f(j, bl, cl, dl) + X[rl[j + 1] + 1] + kl[grp], sl[j + 1]) + el
            al = el; el = dl; dl = rotl32(cl, 10); cl = bl; bl = tl
            tr = rotl32(ar + rmd_f(79 - j, br, cr, dr) + X[rr[j + 1] + 1] + kr[grp], sr[j + 1]) + er
            ar = er; er = dr; dr = rotl32(cr, 10); cr = br; br = tr
        end
        t = H[2] + cl + dr
        H[2] = H[3] + dl + er
        H[3] = H[4] + el + ar
        H[4] = H[5] + al + br
        H[5] = H[1] + bl + cr
        H[1] = t
    end
    out = UInt8[]
    for x in H
        push!(out, UInt8(x & 0xff), UInt8((x >> 8) & 0xff), UInt8((x >> 16) & 0xff), UInt8((x >> 24) & 0xff))
    end
    return out
end

hex_to_bytes(s::String) = [parse(UInt8, s[i:i+1]; base=16) for i in 1:2:length(s)]
bytes_to_hex(bs::Vector{UInt8}) = join([@sprintf("%02x", b) for b in bs])

function verify_bitcoin_hashes()
    @assert bytes_to_hex(sha256_bytes(UInt8[])) == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    @assert bytes_to_hex(sha256_bytes(Vector{UInt8}(codeunits("abc")))) == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    hdr = hex_to_bytes("01000000" * "00"^32 * "3ba3edfd7a7b12b27ac72c3e67768f617fc81bc3888a51323a9fb8aa4b1e5e4a" * "29ab5f49ffff001d1dac2b7c")
    @assert bytes_to_hex(reverse(sha256_bytes(sha256_bytes(hdr)))) == "000000000019d6689c085ae165831e934ff763ae46a2a6c172b3f1b60a8ce26f"
    pk = hex_to_bytes("04678afdb0fe5548271967f1a67130b7105cd6a828e03909a67962e0ea1f61deb649f6bc3f4cef38c4f35504e51ec112de5c384df7ba0b8d578a4c702b6bf11d5f")
    @assert bytes_to_hex(ripemd160_bytes(sha256_bytes(pk))) == "62e907b15cbf27d5425399ebf6f0fb50ebb88f18"
    println("[PASS] Pure-Julia SHA-256, RIPEMD-160, Bitcoin Genesis SHA256d, and Satoshi HASH160 verified.")
end

# ---------------- 3. Independent BigInt secp256k1 NAF & 10,000+ Randomized Checks ----------------

function verify_secp256k1_naf()
    two256 = BigInt(1) << 256
    c = (BigInt(1) << 32) + BigInt(977)
    p = two256 - c
    c_naf = (BigInt(1) << 32) + (BigInt(1) << 10) - (BigInt(1) << 6) + (BigInt(1) << 4) + BigInt(1)
    @assert c_naf == c
    @assert p == parse(BigInt, "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F"; base=16)

    function reduce512(Z::BigInt)
        s1 = (Z & (two256 - 1)) + (Z >> 256) * c
        s2 = (s1 & (two256 - 1)) + (s1 >> 256) * c
        return s2 >= p ? s2 - p : s2
    end
    addmodp(a::BigInt, b::BigInt) = (s = a + b; s >= p ? s - p : s)
    dblmodp(a::BigInt) = (s = a << 1; s >= p ? s - p : s)

    # Verify G -> 2G
    Gx = parse(BigInt, "79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798"; base=16)
    Gy = parse(BigInt, "483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8"; base=16)
    x2_exp = parse(BigInt, "C6047F9441ED7D6D3045406E95C07CD85C778E4B8CEF3CA7ABAC09B95C709EE5"; base=16)
    y2_exp = parse(BigInt, "1AE168FEA63DC339A3C58419466CEAEEF7F632653266D0E1236431A950CFE52A"; base=16)
    @assert reduce512(Gy * Gy) == addmodp(reduce512(reduce512(Gx * Gx) * Gx), BigInt(7))
    lam = reduce512(addmodp(dblmodp(reduce512(Gx * Gx)), reduce512(Gx * Gx)) * powermod(dblmodp(Gy), p - 2, p))
    x2 = addmodp(reduce512(lam * lam), p - dblmodp(Gx))
    y2 = addmodp(reduce512(lam * addmodp(Gx, p - x2)), p - Gy)
    @assert x2 == x2_exp && y2 == y2_exp

    # Deterministic xorshift64* PRNG for 10,000 exact 512-bit reductions
    state = UInt64(0x9E3779B97F4A7C15)
    function next_u64()
        state ⊻= state >> 12
        state ⊻= state << 25
        state ⊻= state >> 27
        return state * UInt64(0x2545F4914F6CDD1D)
    end
    function rand_field()
        v = BigInt(0)
        for _ in 1:4
            v = (v << 64) | BigInt(next_u64())
        end
        return mod(v, p)
    end

    # Edge cases + 10,000 products
    edges = [BigInt(0), BigInt(1), p - 1, p, two256 - 1, (p - 1) * (p - 1), p * p - 1]
    for z in edges
        @assert reduce512(z) == mod(z, p)
    end
    for _ in 1:10_000
        a = rand_field()
        b = rand_field()
        @assert reduce512(a * b) == mod(a * b, p)
        @assert addmodp(a, b) == mod(a + b, p)
        @assert dblmodp(a) == mod(2a, p)
    end
    println("[PASS] Pure-Julia BigInt secp256k1 NAF, G->2G, and 10,000 randomized 512-bit reductions verified.")
end

# ---------------- 4. Independent Exact Rational{BigInt} qLDPC Resource Model ----------------

function verify_qldpc_rational_model()
    ceildiv(a::BigInt, b::BigInt) = div(a + b - 1, b)
    codes = [
        ("surface_d21", BigInt(441), BigInt(1), BigInt(21), BigInt(882), false, BigInt(1293900), BigInt(1458900)),
        ("ibm_gross", BigInt(144), BigInt(12), BigInt(12), BigInt(288), true, BigInt(67272), BigInt(232272)),
        ("besevic_154_22_9", BigInt(154), BigInt(22), BigInt(9), BigInt(308), true, BigInt(45492), BigInt(210492)),
        ("besevic_210_30_10", BigInt(210), BigInt(30), BigInt(10), BigInt(420), true, BigInt(45870), BigInt(210870)),
        ("besevic_192_12_14", BigInt(192), BigInt(12), BigInt(14), BigInt(384), true, BigInt(84696), BigInt(249696)),
        ("besevic_210_10_16", BigInt(210), BigInt(10), BigInt(16), BigInt(420), true, BigInt(106350), BigInt(271350)),
    ]
    L = BigInt(1450)
    surf_ppl = BigInt(882) // BigInt(1)
    for (name, nd, k, d, tpb, is_q, exp24, exp10) in codes
        mem = ceildiv(L, k) * tpb
        surg = is_q ? div(mem, 2) : BigInt(0)
        tot24 = mem + surg + BigInt(15_000)
        tot10 = mem + surg + BigInt(12) * BigInt(15_000)
        @assert tot24 == exp24 "$name 24h mismatch"
        @assert tot10 == exp10 "$name 10min mismatch"
        if name == "besevic_210_30_10"
            @assert (k * d^2) // nd == BigInt(100) // BigInt(7)
            @assert surf_ppl // (tpb // k) == BigInt(63) // BigInt(1)
            @assert (BigInt(180_000) // tot10) > (BigInt(853) // BigInt(1000))
        elseif name == "besevic_192_12_14"
            @assert (k * d^2) // nd == BigInt(49) // BigInt(4)
            @assert surf_ppl // (tpb // k) == BigInt(441) // BigInt(16)
        elseif name == "besevic_210_10_16"
            @assert surf_ppl // (tpb // k) == BigInt(21) // BigInt(1)
        end
    end

    # Exact Machin rational enclosure of pi/4 = 4*atan(1/5) - atan(1/239) in Rational{BigInt}
    function atan_series_rat(m::Int, terms::Int)
        acc = BigInt(0) // BigInt(1)
        mpow = BigInt(m)
        m2 = BigInt(m) * BigInt(m)
        for k in 0:(terms - 1)
            term = BigInt(1) // (BigInt(2k + 1) * mpow)
            acc = iseven(k) ? (acc + term) : (acc - term)
            mpow *= m2
        end
        return acc
    end
    pi4_lo = BigInt(4) * atan_series_rat(5, 22) - atan_series_rat(239, 9)
    pi4_hi = BigInt(4) * atan_series_rat(5, 23) - atan_series_rat(239, 8)
    @assert pi4_lo < pi4_hi
    q_pow_lo = floor(BigInt, pi4_lo * (BigInt(1) << 40))
    q_pow_hi = floor(BigInt, pi4_hi * (BigInt(1) << 40))
    @assert q_pow_lo == q_pow_hi == BigInt(863554413089)
    q_h160_lo = floor(BigInt, pi4_lo * (BigInt(1) << 80))
    q_h160_hi = floor(BigInt, pi4_hi * (BigInt(1) << 80))
    @assert q_h160_lo == q_h160_hi == parse(BigInt, "949488118409084645196998")

    # Grover PoW & HASH160 exact Rational{BigInt} using Machin-certified counts
    q_pow = q_pow_lo
    td_pow = q_pow * BigInt(4670)
    @assert q_pow * BigInt(197440) == BigInt(170500183320292160)
    @assert td_pow == BigInt(4032799109125630)
    sec_yr = BigInt(31_557_600)
    yrs = td_pow // (sec_yr * BigInt(1_000_000))
    @assert yrs > BigInt(12779) // BigInt(100) && yrs < BigInt(12780) // BigInt(100)
    S = ceildiv(td_pow, BigInt(600_000_000))
    @assert S == BigInt(6721332)
    @assert S * S == BigInt(45176303854224)

    q_h160 = q_h160_lo
    @assert q_h160 * BigInt(195704) > (BigInt(1) << 97)
    @assert (q_h160 * BigInt(7551)) // (sec_yr * BigInt(1_000_000)) > BigInt(2) * BigInt(10)^14
    println("[PASS] Pure-Julia Rational{BigInt} Machin pi/4 enclosure, qLDPC model & Grover PoW/HASH160 bounds verified.")
end

# ---------------- 5. Independent Functional Execution of Large OpenQASM 2.0 Circuits ----------------

function parse_gidney_qasm_ops(path::String)
    lines = readlines(path)
    ops = Tuple{Symbol,Int,Int,Int,Int}[]
    i = 1
    while i <= length(lines)
        s = strip(lines[i])
        if isempty(s) || startswith(s, "//") || startswith(s, "OPENQASM") ||
           startswith(s, "include") || startswith(s, "gate ") || startswith(s, "qreg ") || startswith(s, "creg ")
            i += 1
            continue
        end
        m = match(r"^cx q\[(\d+)\],q\[(\d+)\];$", s)
        if m !== nothing
            push!(ops, (:cx, parse(Int, m.captures[1]), parse(Int, m.captures[2]), -1, -1))
            i += 1; continue
        end
        m = match(r"^x q\[(\d+)\];$", s)
        if m !== nothing
            push!(ops, (:x, parse(Int, m.captures[1]), -1, -1, -1))
            i += 1; continue
        end
        m = match(r"^gidney_and_td1 q\[(\d+)\],q\[(\d+)\],q\[(\d+)\],q\[(\d+)\];$", s)
        if m !== nothing
            push!(ops, (:and_td1, parse(Int, m.captures[1]), parse(Int, m.captures[2]),
                        parse(Int, m.captures[3]), parse(Int, m.captures[4])))
            i += 1; continue
        end
        m = match(r"^gidney_and(?:_compact)? q\[(\d+)\],q\[(\d+)\],q\[(\d+)\];$", s)
        if m !== nothing
            push!(ops, (:and_cmp, parse(Int, m.captures[1]), parse(Int, m.captures[2]),
                        parse(Int, m.captures[3]), -1))
            i += 1; continue
        end
        m = match(r"^h q\[(\d+)\];$", s)
        if m !== nothing
            t = parse(Int, m.captures[1])
            m2 = match(r"^measure q\[(\d+)\] -> m\[0\];$", strip(lines[i + 1]))
            m3 = match(r"^if \(m == 1\) x q\[(\d+)\];$", strip(lines[i + 2]))
            m4 = match(r"^if \(m == 1\) cz q\[(\d+)\],q\[(\d+)\];$", strip(lines[i + 3]))
            (m2 !== nothing && m3 !== nothing && m4 !== nothing &&
             parse(Int, m2.captures[1]) == t && parse(Int, m3.captures[1]) == t) ||
                error("Malformed uncompute block in $path at line $i")
            push!(ops, (:uncomp, parse(Int, m4.captures[1]), parse(Int, m4.captures[2]), t, -1))
            i += 4; continue
        end
        error("Unrecognized QASM line in $path:$i: $s")
    end
    return ops
end

function run_gidney_ops(ops::Vector{Tuple{Symbol,Int,Int,Int,Int}}, width::Int, init::BigInt)
    bits = falses(width)
    for q in 0:(width - 1)
        bits[q + 1] = ((init >> q) & BigInt(1)) == BigInt(1)
    end
    for (kind, q0, q1, q2, q3) in ops
        if kind === :x
            bits[q0 + 1] = !bits[q0 + 1]
        elseif kind === :cx
            if bits[q0 + 1]
                bits[q1 + 1] = !bits[q1 + 1]
            end
        elseif kind === :and_td1
            (!bits[q2 + 1] && !bits[q3 + 1]) || error("and_td1 precondition failed")
            if bits[q0 + 1] && bits[q1 + 1]
                bits[q2 + 1] = true
            end
        elseif kind === :and_cmp
            !bits[q2 + 1] || error("and_cmp precondition failed")
            if bits[q0 + 1] && bits[q1 + 1]
                bits[q2 + 1] = true
            end
        elseif kind === :uncomp
            ab = bits[q0 + 1] && bits[q1 + 1]
            bits[q2 + 1] == ab || error("uncomp precondition failed")
            bits[q2 + 1] = false
        end
    end
    return bits
end

function run_gidney_ops_mirror_uncomp(ops, width::Int, state::BitVector)
    bits = copy(state)
    for idx in length(ops):-1:1
        (kind, q0, q1, q2, q3) = ops[idx]
        if kind === :x
            bits[q0 + 1] = !bits[q0 + 1]
        elseif kind === :cx
            if bits[q0 + 1]
                bits[q1 + 1] = !bits[q1 + 1]
            end
        elseif kind === :and_td1
            ab = bits[q0 + 1] && bits[q1 + 1]
            (!bits[q3 + 1] && bits[q2 + 1] == ab) || error("mirror uncomp(and_td1) failed")
            bits[q2 + 1] = false
        elseif kind === :and_cmp
            ab = bits[q0 + 1] && bits[q1 + 1]
            (bits[q2 + 1] == ab) || error("mirror uncomp(and_cmp) failed")
            bits[q2 + 1] = false
        elseif kind === :uncomp
            !bits[q2 + 1] || error("mirror uncomp(recompute) failed")
            if bits[q0 + 1] && bits[q1 + 1]
                bits[q2 + 1] = true
            end
        end
    end
    return bits
end

function read_u32_bits(bits::BitVector, base::Int)
    v = UInt32(0)
    for i in 0:31
        if bits[base + i + 1]
            v |= (UInt32(1) << i)
        end
    end
    return v
end

function verify_large_qasm_functional()
    # 1. Both 32-bit Gidney adders (W=96 td1 & W=95 compact)
    pairs = [
        (UInt32(0), UInt32(0)), (UInt32(0xFFFFFFFF), UInt32(1)),
        (UInt32(0xFFFFFFFF), UInt32(0xFFFFFFFF)), (UInt32(0x55555555), UInt32(0xAAAAAAAA)),
        (UInt32(0x6a09e667), UInt32(0x428a2f98)), (UInt32(0x5be0cd19), UInt32(0x61626380))
    ]
    for (fname, w) in [("gidney_mod32_adder_td1.qasm", 96), ("gidney_mod32_adder_compact.qasm", 95)]
        ops = parse_gidney_qasm_ops(joinpath(ROOT, "qasm", "gadgets", fname))
        for (a, b) in pairs
            init = BigInt(a) | (BigInt(b) << 32)
            bits = run_gidney_ops(ops, w, init)
            @assert read_u32_bits(bits, 0) == a
            @assert read_u32_bits(bits, 32) == (a + b)
            @assert !any(@view bits[65:w])
        end
    end

    # 2. Full 64-round SHA-256 through actual 926-qubit sha256_round_csa_td1.qasm
    round_ops = parse_gidney_qasm_ops(joinpath(ROOT, "qasm", "gadgets", "sha256_round_csa_td1.qasm"))
    function sha256_via_qasm(msg::Vector{UInt8})
        bitlen = UInt64(length(msg)) * UInt64(8)
        buf = copy(msg)
        push!(buf, 0x80)
        while length(buf) % 64 != 56; push!(buf, 0x00); end
        for sh in 56:-8:0; push!(buf, UInt8((bitlen >> sh) & 0xff)); end
        H = UInt32[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
                   0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
        w = zeros(UInt32, 64)
        for off in 1:64:length(buf)
            for i in 0:15
                w[i + 1] = (UInt32(buf[off + 4i]) << 24) | (UInt32(buf[off + 4i + 1]) << 16) |
                           (UInt32(buf[off + 4i + 2]) << 8) | UInt32(buf[off + 4i + 3])
            end
            for i in 17:64
                w[i] = w[i - 16] + small_sigma0(w[i - 15]) + w[i - 7] + small_sigma1(w[i - 2])
            end
            r = copy(H)
            for rnd in 1:64
                init = BigInt(0)
                for idx in 1:8; init |= (BigInt(r[idx]) << (32 * (idx - 1))); end
                init |= (BigInt(SHA256_K[rnd]) << 256) | (BigInt(w[rnd]) << 288)
                bits = run_gidney_ops(round_ops, 926, init)
                for idx in 1:8; @assert read_u32_bits(bits, 32 * (idx - 1)) == r[idx]; end
                @assert read_u32_bits(bits, 256) == SHA256_K[rnd]
                @assert read_u32_bits(bits, 288) == w[rnd]
                @assert !any(@view bits[769:926])
                uncomp = run_gidney_ops_mirror_uncomp(round_ops, 926, bits)
                @assert !any(@view uncomp[321:926])
                for idx in 1:8; @assert read_u32_bits(uncomp, 32 * (idx - 1)) == r[idx]; end
                @assert read_u32_bits(uncomp, 256) == SHA256_K[rnd]
                @assert read_u32_bits(uncomp, 288) == w[rnd]
                new_e = read_u32_bits(bits, 576)
                new_a = read_u32_bits(bits, 704)
                r = UInt32[new_a, r[1], r[2], r[3], new_e, r[5], r[6], r[7]]
            end
            for idx in 1:8; H[idx] += r[idx]; end
        end
        out = UInt8[]
        for x in H
            push!(out, UInt8((x >> 24) & 0xff), UInt8((x >> 16) & 0xff), UInt8((x >> 8) & 0xff), UInt8(x & 0xff))
        end
        return out
    end

    @assert bytes_to_hex(sha256_via_qasm(Vector{UInt8}(codeunits("abc")))) ==
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    hdr = hex_to_bytes("01000000" * "00"^32 * "3ba3edfd7a7b12b27ac72c3e67768f617fc81bc3888a51323a9fb8aa4b1e5e4a" * "29ab5f49ffff001d1dac2b7c")
    gen_hash_be = bytes_to_hex(reverse(sha256_via_qasm(sha256_via_qasm(hdr))))
    @assert gen_hash_be == "000000000019d6689c085ae165831e934ff763ae46a2a6c172b3f1b60a8ce26f"
    # Bitcoin Core src/pow.cpp inclusive PoW validity (hash <= target) & swapped-input carry-out !(carry((~target) + hash))
    two256 = BigInt(1) << 256
    pow_le_swap(h::BigInt, t::BigInt) = (((two256 - 1 - t) + h) >> 256) == 0
    h_gen = parse(BigInt, gen_hash_be; base=16)
    t_gen = BigInt(0xffff) << 208
    @assert (h_gen <= t_gen) == true && pow_le_swap(h_gen, t_gen) == true
    @assert (h_gen <= h_gen) == true && pow_le_swap(h_gen, h_gen) == true && (h_gen < h_gen) == false
    @assert (h_gen <= h_gen - 1) == false && pow_le_swap(h_gen, h_gen - 1) == false
    @assert pow_le_swap(two256 - 1, two256 - 1) == true
    println("[PASS] Pure-Julia functional simulation of W=96/95 mod32 adders, 926-qubit 64-round SHA-256 ('abc' + Genesis + Bennett mirror), and Bitcoin Core inclusive PoW (<=) verified.")
end

function main()
    println("=== Independent Pure-Stdlib Julia Verifier (v1.2.1, Zero JSON, Zero External Packages) ===")
    verify_linear_lean_records()
    verify_bitcoin_hashes()
    verify_secp256k1_naf()
    verify_qldpc_rational_model()
    verify_large_qasm_functional()
    println("[PASS] ALL JULIA VERIFICATION CHECKS PASSED!")
    flush(stdout)
end

main()
