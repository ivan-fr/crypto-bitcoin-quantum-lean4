/-!
# BtcQuantum.BitcoinHashes

Pure-kernel Lean 4.37.0 implementations of FIPS 180-4 `SHA-256` and `RIPEMD-160`,
certifying by kernel reduction:
1. Official NIST FIPS 180-4 test vectors (`""`, `"abc"`, 448-bit);
2. Official `RIPEMD-160` test vectors (`""`, `"abc"`);
3. Bitcoin Genesis Block Header `SHA256d` (`000000000019d6689c085ae165831e934ff763ae46a2a6c172b3f1b60a8ce26f`);
4. Satoshi's Genesis Pubkey `HASH160` (`62e907b15cbf27d5425399ebf6f0fb50ebb88f18`).
-/

namespace BtcQuantum

@[inline] private def rotrU32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

@[inline] private def rotlU32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x <<< n) ||| (x >>> (32 - n))

private def hexDigit (n : UInt8) : Char :=
  let v := n.toNat
  if v < 10 then Char.ofNat ('0'.toNat + v)
  else Char.ofNat ('a'.toNat + (v - 10))

def bytesToHex (bs : List UInt8) : String :=
  String.ofList (bs.foldr (fun b acc => hexDigit (b >>> (4 : UInt8)) :: hexDigit (b &&& (0x0F : UInt8)) :: acc) [])

private def u32ToBytesBE (w : UInt32) : List UInt8 :=
  [(w >>> 24).toUInt8, (w >>> 16).toUInt8, (w >>> 8).toUInt8, w.toUInt8]

private def u32ToBytesLE (w : UInt32) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8]

private def bytesToU32BE (b0 b1 b2 b3 : UInt8) : UInt32 :=
  (b0.toUInt32 <<< 24) ||| (b1.toUInt32 <<< 16) ||| (b2.toUInt32 <<< 8) ||| b3.toUInt32

private def bytesToU32LE (b0 b1 b2 b3 : UInt8) : UInt32 :=
  b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)

private def parseWordsBE : List UInt8 → Array UInt32
  | b0 :: b1 :: b2 :: b3 :: rest => #[bytesToU32BE b0 b1 b2 b3] ++ parseWordsBE rest
  | _ => #[]

private def parseWordsLE : List UInt8 → Array UInt32
  | b0 :: b1 :: b2 :: b3 :: rest => #[bytesToU32LE b0 b1 b2 b3] ++ parseWordsLE rest
  | _ => #[]

private def splitBlocks64 : List UInt8 → List (List UInt8)
  | [] => []
  | b :: bs =>
    let all := b :: bs
    all.take 64 :: splitBlocks64 (all.drop 64)
termination_by xs => xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-! ### FIPS 180-4 SHA-256 -/

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def sha256IV : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
]

private def sha256Expand (w0 : Array UInt32) : Array UInt32 :=
  let rec go (i : Nat) (w : Array UInt32) : Array UInt32 :=
    if i < 64 then
      let s0 := rotrU32 (w.getD (i - 15) 0) 7 ^^^ rotrU32 (w.getD (i - 15) 0) 18 ^^^ (w.getD (i - 15) 0 >>> 3)
      let s1 := rotrU32 (w.getD (i - 2) 0) 17 ^^^ rotrU32 (w.getD (i - 2) 0) 19 ^^^ (w.getD (i - 2) 0 >>> 10)
      let wi := w.getD (i - 16) 0 + s0 + w.getD (i - 7) 0 + s1
      go (i + 1) (w.push wi)
    else w
  termination_by 64 - i
  go 16 w0

private def sha256Compress (h : Array UInt32) (blk : List UInt8) : Array UInt32 :=
  let w := sha256Expand (parseWordsBE blk)
  let rec go (i : Nat) (a b c d e f g hh : UInt32) : Array UInt32 :=
    if i < 64 then
      let S1 := rotrU32 e 6 ^^^ rotrU32 e 11 ^^^ rotrU32 e 25
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let t1 := hh + S1 + ch + sha256K.getD i 0 + w.getD i 0
      let S0 := rotrU32 a 2 ^^^ rotrU32 a 13 ^^^ rotrU32 a 22
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let t2 := S0 + maj
      go (i + 1) (t1 + t2) a b c (d + t1) e f g
    else
      #[h.getD 0 0 + a, h.getD 1 0 + b, h.getD 2 0 + c, h.getD 3 0 + d,
        h.getD 4 0 + e, h.getD 5 0 + f, h.getD 6 0 + g, h.getD 7 0 + hh]
  termination_by 64 - i
  go 0 (h.getD 0 0) (h.getD 1 0) (h.getD 2 0) (h.getD 3 0)
       (h.getD 4 0) (h.getD 5 0) (h.getD 6 0) (h.getD 7 0)

def sha256Bytes (msg : List UInt8) : List UInt8 :=
  let bitLen : UInt64 := (msg.length * 8).toUInt64
  let rem := (msg.length + 1) % 64
  let padZeros := if rem ≤ 56 then 56 - rem else 120 - rem
  let lenBytes : List UInt8 := [
    (bitLen >>> 56).toUInt8, (bitLen >>> 48).toUInt8, (bitLen >>> 40).toUInt8, (bitLen >>> 32).toUInt8,
    (bitLen >>> 24).toUInt8, (bitLen >>> 16).toUInt8, (bitLen >>> 8).toUInt8, bitLen.toUInt8
  ]
  let padded := msg ++ [0x80] ++ List.replicate padZeros (0 : UInt8) ++ lenBytes
  let finalH := (splitBlocks64 padded).foldl sha256Compress sha256IV
  (finalH.toList.map u32ToBytesBE).flatten

def sha256Hex (msg : List UInt8) : String :=
  bytesToHex (sha256Bytes msg)

/-- Bitcoin `SHA256d` displayed in big-endian reversed byte order (Bitcoin block-hash convention). -/
def bitcoinBlockHashHex (header80 : List UInt8) : String :=
  bytesToHex (sha256Bytes (sha256Bytes header80)).reverse

/-! ### RIPEMD-160 (Dobbertin, Bosselaers, Preneel 1996) -/

private def rmdF (j : Nat) (x y z : UInt32) : UInt32 :=
  if j < 16 then x ^^^ y ^^^ z
  else if j < 32 then (x &&& y) ||| ((~~~x) &&& z)
  else if j < 48 then (x ||| (~~~y)) ^^^ z
  else if j < 64 then (x &&& z) ||| (y &&& (~~~z))
  else x ^^^ (y ||| (~~~z))

private def rmdKL (j : Nat) : UInt32 :=
  if j < 16 then 0x00000000
  else if j < 32 then 0x5a827999
  else if j < 48 then 0x6ed9eba1
  else if j < 64 then 0x8f1bbcdc
  else 0xa953fd4e

private def rmdKR (j : Nat) : UInt32 :=
  if j < 16 then 0x50a28be6
  else if j < 32 then 0x5c4dd124
  else if j < 48 then 0x6d703ef3
  else if j < 64 then 0x7a6d76e9
  else 0x00000000

private def rmdRL : Array Nat := #[
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
  7, 4, 13, 1, 10, 6, 15, 3, 12, 0, 9, 5, 2, 14, 11, 8,
  3, 10, 14, 4, 9, 15, 8, 1, 2, 7, 0, 6, 13, 11, 5, 12,
  1, 9, 11, 10, 0, 8, 12, 4, 13, 3, 7, 15, 14, 5, 6, 2,
  4, 0, 5, 9, 7, 12, 2, 10, 14, 1, 3, 8, 11, 6, 15, 13
]

private def rmdRR : Array Nat := #[
  5, 14, 7, 0, 9, 2, 11, 4, 13, 6, 15, 8, 1, 10, 3, 12,
  6, 11, 3, 7, 0, 13, 5, 10, 14, 15, 8, 12, 4, 9, 1, 2,
  15, 5, 1, 3, 7, 14, 6, 9, 11, 8, 12, 2, 10, 0, 4, 13,
  8, 6, 4, 1, 3, 11, 15, 0, 5, 12, 2, 13, 9, 7, 10, 14,
  12, 15, 10, 4, 1, 5, 8, 7, 6, 2, 13, 14, 0, 3, 9, 11
]

private def rmdSL : Array UInt32 := #[
  11, 14, 15, 12, 5, 8, 7, 9, 11, 13, 14, 15, 6, 7, 9, 8,
  7, 6, 8, 13, 11, 9, 7, 15, 7, 12, 15, 9, 11, 7, 13, 12,
  11, 13, 6, 7, 14, 9, 13, 15, 14, 8, 13, 6, 5, 12, 7, 5,
  11, 12, 14, 15, 14, 15, 9, 8, 9, 14, 5, 6, 8, 6, 5, 12,
  9, 15, 5, 11, 6, 8, 13, 12, 5, 12, 13, 14, 11, 8, 5, 6
]

private def rmdSR : Array UInt32 := #[
  8, 9, 9, 11, 13, 15, 15, 5, 7, 7, 8, 11, 14, 14, 12, 6,
  9, 13, 15, 7, 12, 8, 9, 11, 7, 7, 12, 7, 6, 15, 13, 11,
  9, 7, 15, 11, 8, 6, 6, 14, 12, 13, 5, 14, 13, 13, 7, 5,
  15, 5, 8, 11, 14, 14, 6, 14, 6, 9, 12, 9, 12, 5, 15, 8,
  8, 5, 12, 9, 12, 5, 14, 6, 8, 13, 6, 5, 15, 13, 11, 11
]

private def rmdIV : Array UInt32 := #[
  0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0
]

private def ripemd160Compress (h : Array UInt32) (blk : List UInt8) : Array UInt32 :=
  let x := parseWordsLE blk
  let rec go (j : Nat) (al bl cl dl el ar br cr dr er : UInt32) : Array UInt32 :=
    if j < 80 then
      let tl := rotlU32 (al + rmdF j bl cl dl + x.getD (rmdRL.getD j 0) 0 + rmdKL j) (rmdSL.getD j 0) + el
      let al' := el
      let el' := dl
      let dl' := rotlU32 cl 10
      let cl' := bl
      let bl' := tl
      let tr := rotlU32 (ar + rmdF (79 - j) br cr dr + x.getD (rmdRR.getD j 0) 0 + rmdKR j) (rmdSR.getD j 0) + er
      let ar' := er
      let er' := dr
      let dr' := rotlU32 cr 10
      let cr' := br
      let br' := tr
      go (j + 1) al' bl' cl' dl' el' ar' br' cr' dr' er'
    else
      let t := h.getD 1 0 + cl + dr
      #[t,
        h.getD 2 0 + dl + er,
        h.getD 3 0 + el + ar,
        h.getD 4 0 + al + br,
        h.getD 0 0 + bl + cr]
  termination_by 80 - j
  go 0 (h.getD 0 0) (h.getD 1 0) (h.getD 2 0) (h.getD 3 0) (h.getD 4 0)
       (h.getD 0 0) (h.getD 1 0) (h.getD 2 0) (h.getD 3 0) (h.getD 4 0)

def ripemd160Bytes (msg : List UInt8) : List UInt8 :=
  let bitLen : UInt64 := (msg.length * 8).toUInt64
  let rem := (msg.length + 1) % 64
  let padZeros := if rem ≤ 56 then 56 - rem else 120 - rem
  let lenBytes : List UInt8 := [
    bitLen.toUInt8, (bitLen >>> 8).toUInt8, (bitLen >>> 16).toUInt8, (bitLen >>> 24).toUInt8,
    (bitLen >>> 32).toUInt8, (bitLen >>> 40).toUInt8, (bitLen >>> 48).toUInt8, (bitLen >>> 56).toUInt8
  ]
  let padded := msg ++ [0x80] ++ List.replicate padZeros (0 : UInt8) ++ lenBytes
  let finalH := (splitBlocks64 padded).foldl ripemd160Compress rmdIV
  (finalH.toList.map u32ToBytesLE).flatten

def ripemd160Hex (msg : List UInt8) : String :=
  bytesToHex (ripemd160Bytes msg)

/-- Bitcoin `HASH160(x) = RIPEMD-160(SHA-256(x))`. -/
def hash160Hex (msg : List UInt8) : String :=
  ripemd160Hex (sha256Bytes msg)

/-! ### Official NIST & Bitcoin Genesis Kernel-Verified Test Vectors -/

private def strBytes (s : String) : List UInt8 :=
  s.toUTF8.toList

/-- NIST FIPS 180-4 vector `SHA-256("")`. -/
theorem sha256_nist_empty :
    sha256Hex [] =
    "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" := by
  decide +kernel

/-- NIST FIPS 180-4 vector `SHA-256("abc")`. -/
theorem sha256_nist_abc :
    sha256Hex (strBytes "abc") =
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" := by
  decide +kernel

/-- NIST FIPS 180-4 448-bit vector `SHA-256("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")`. -/
theorem sha256_nist_448bit :
    sha256Hex (strBytes "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq") =
    "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1" := by
  decide +kernel

/-- Official `RIPEMD-160("")` vector. -/
theorem ripemd160_empty :
    ripemd160Hex [] = "9c1185a5c5e9fc54612808977ee8f548b2258d31" := by
  decide +kernel

/-- Official `RIPEMD-160("abc")` vector. -/
theorem ripemd160_abc :
    ripemd160Hex (strBytes "abc") = "8eb208f7e05d987a9b044a8e98c6b087f15a0bfc" := by
  decide +kernel

/-- Bitcoin Genesis Block 80-byte header (2009-01-03, nonce `2083236893`). -/
def bitcoinGenesisHeader80 : List UInt8 := [
  0x01, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x3b, 0xa3, 0xed, 0xfd, 0x7a, 0x7b, 0x12, 0xb2, 0x7a, 0xc7, 0x2c, 0x3e,
  0x67, 0x76, 0x8f, 0x61, 0x7f, 0xc8, 0x1b, 0xc3, 0x88, 0x8a, 0x51, 0x32,
  0x3a, 0x9f, 0xb8, 0xaa, 0x4b, 0x1e, 0x5e, 0x4a,
  0x29, 0xab, 0x5f, 0x49,
  0xff, 0xff, 0x00, 0x1d,
  0x1d, 0xac, 0x2b, 0x7c
]

/-- Pure-kernel verification of Bitcoin's Genesis Block `SHA256d` hash. -/
theorem bitcoin_genesis_header_sha256d :
    bitcoinGenesisHeader80.length = 80 ∧
    bitcoinBlockHashHex bitcoinGenesisHeader80 =
      "000000000019d6689c085ae165831e934ff763ae46a2a6c172b3f1b60a8ce26f" := by
  decide +kernel

/-- Satoshi Nakamoto's Genesis coinbase 65-byte uncompressed `secp256k1` public key. -/
def satoshiGenesisPubkey65 : List UInt8 := [
  0x04,
  0x67, 0x8a, 0xfd, 0xb0, 0xfe, 0x55, 0x48, 0x27, 0x19, 0x67, 0xf1, 0xa6, 0x71, 0x30, 0xb7, 0x10,
  0x5c, 0xd6, 0xa8, 0x28, 0xe0, 0x39, 0x09, 0xa6, 0x79, 0x62, 0xe0, 0xea, 0x1f, 0x61, 0xde, 0xb6,
  0x49, 0xf6, 0xbc, 0x3f, 0x4c, 0xef, 0x38, 0xc4, 0xf3, 0x55, 0x04, 0xe5, 0x1e, 0xc1, 0x12, 0xde,
  0x5c, 0x38, 0x4d, 0xf7, 0xba, 0x0b, 0x8d, 0x57, 0x8a, 0x4c, 0x70, 0x2b, 0x6b, 0xf1, 0x1d, 0x5f
]

/-- Pure-kernel verification of Satoshi's Genesis Pubkey `HASH160` (`1A1zP1eP5QGefi2DMPTfTL5SLmv7DivfNa`). -/
theorem satoshi_genesis_pubkey_hash160 :
    satoshiGenesisPubkey65.length = 65 ∧
    hash160Hex satoshiGenesisPubkey65 = "62e907b15cbf27d5425399ebf6f0fb50ebb88f18" := by
  decide +kernel

end BtcQuantum
