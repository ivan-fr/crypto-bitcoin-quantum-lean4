import BtcQuantum.Linear32

/-!
# BtcQuantum.Records.BigSigma0

All 5 verified 0-ancilla in-place 32-qubit CNOT circuits for FIPS 180-4 `Σ₀`
(Min-CNOT free, Min-Depth free, Strict-ID Min-CNOT, Strict-ID Min-Depth, and
Strict-ID exact inverse `Σ₀⁻¹`), universally certified over all `2³²` states.
-/

namespace BtcQuantum.Records.BigSigma0

open BtcQuantum

def minCnotGates : List (Nat × Nat) :=
  [
    (8, 19), (21, 30), (29, 9), (2, 13), (22, 1), (26, 6), (12, 23), (14, 24), (27, 18), (31, 8),
    (22, 29), (15, 26), (28, 19), (20, 9), (17, 6), (21, 31), (7, 29), (22, 21), (7, 31), (13, 22),
    (11, 21), (15, 13), (4, 15), (5, 4), (14, 15), (16, 5), (26, 4), (28, 16), (8, 28), (7, 16),
    (20, 8), (10, 28), (11, 20), (19, 28), (12, 11), (3, 12), (26, 3), (14, 12), (27, 26), (2, 14),
    (30, 27), (11, 2), (17, 26), (10, 30), (1, 11), (0, 27), (23, 2), (1, 10), (21, 11), (18, 27),
    (14, 1), (29, 21), (7, 18), (25, 14), (24, 1), (5, 25), (22, 1), (17, 5), (20, 17), (21, 17),
    (0, 20), (7, 21), (23, 0), (31, 17), (5, 7), (12, 23), (8, 17), (4, 5), (24, 12), (16, 7),
    (15, 4), (26, 5), (15, 24), (6, 26), (13, 15), (29, 13), (14, 15), (21, 29), (22, 13), (31, 29),
    (20, 21), (26, 13), (9, 21), (28, 31), (18, 13), (21, 27), (30, 31)
  ]

def minCnotPerm : List Nat :=
  [22, 23, 24, 25, 6, 18, 19, 9, 30, 29, 0, 1, 14, 3, 5, 7, 13, 31, 8, 21, 10, 2, 12, 15, 4, 26, 16, 17, 27, 28, 20, 11]

theorem minCnot_cnot_count : minCnotGates.length = 87 := by decide +kernel
theorem minCnot_quantum_depth : quantumCnotDepth minCnotGates = 37 := by decide +kernel
theorem minCnot_valid_wires : validCnotList minCnotGates = true := by decide +kernel
theorem minCnot_valid_perm : isPerm32 minCnotPerm = true := by decide +kernel
theorem minCnot_correct : ∀ x : BitVec 32, evalLinearCircuit minCnotGates minCnotPerm x = bigSigma0 x :=
  linear32_eq_of_checkBasis32 (evalLinearCircuit_xor minCnotGates minCnotPerm) bigSigma0_xor (by decide +kernel)

def minDepthGates : List (Nat × Nat) :=
  [
    (22, 1), (14, 5), (2, 13), (29, 17), (11, 31), (18, 9), (30, 21), (4, 27), (16, 7), (8, 19),
    (24, 3), (0, 23), (1, 21), (2, 25), (20, 11), (18, 29), (5, 26), (4, 15), (30, 9), (22, 13),
    (16, 27), (8, 17), (12, 3), (28, 7), (1, 10), (20, 2), (4, 5), (6, 29), (22, 30), (14, 25),
    (24, 15), (0, 16), (28, 19), (12, 23), (20, 1), (4, 18), (14, 6), (22, 31), (0, 11), (4, 20),
    (22, 4), (14, 4), (8, 22), (24, 14), (0, 22), (5, 8), (0, 14), (18, 8), (1, 24), (12, 5),
    (2, 24), (20, 0), (28, 1), (29, 8), (28, 18), (12, 2), (6, 20), (17, 8), (13, 24), (30, 20),
    (6, 28), (21, 12), (30, 12), (16, 6), (4, 20), (8, 28), (16, 30), (14, 6), (25, 4), (9, 20),
    (26, 8), (0, 16), (22, 30), (3, 14), (15, 6), (13, 4), (29, 20), (1, 0), (5, 16), (11, 22),
    (19, 30), (23, 14), (27, 6), (18, 0), (2, 16), (31, 22), (10, 1), (3, 5), (7, 30), (21, 0),
    (23, 2), (15, 5), (22, 1), (7, 18), (25, 16), (11, 2), (19, 1), (27, 18), (9, 0), (10, 21),
    (26, 5)
  ]

def minDepthPerm : List Nat :=
  [13, 14, 15, 16, 8, 18, 19, 20, 21, 31, 23, 24, 25, 5, 27, 28, 29, 30, 22, 0, 10, 2, 3, 4, 26, 6, 7, 17, 9, 1, 11, 12]

theorem minDepth_cnot_count : minDepthGates.length = 101 := by decide +kernel
theorem minDepth_quantum_depth : quantumCnotDepth minDepthGates = 19 := by decide +kernel
theorem minDepth_valid_wires : validCnotList minDepthGates = true := by decide +kernel
theorem minDepth_valid_perm : isPerm32 minDepthPerm = true := by decide +kernel
theorem minDepth_correct : ∀ x : BitVec 32, evalLinearCircuit minDepthGates minDepthPerm x = bigSigma0 x :=
  linear32_eq_of_checkBasis32 (evalLinearCircuit_xor minDepthGates minDepthPerm) bigSigma0_xor (by decide +kernel)

def strictIdMinCnotGates : List (Nat × Nat) :=
  [
    (8, 17), (28, 4), (27, 29), (16, 6), (20, 3), (7, 26), (30, 14), (31, 24), (10, 23), (17, 29),
    (8, 28), (18, 4), (25, 3), (14, 23), (29, 27), (18, 8), (17, 6), (28, 15), (31, 3), (13, 23),
    (18, 29), (9, 17), (6, 16), (28, 26), (8, 3), (18, 16), (5, 29), (6, 26), (31, 28), (20, 18),
    (7, 5), (29, 9), (8, 6), (10, 28), (25, 20), (19, 7), (9, 23), (29, 15), (8, 18), (20, 25),
    (7, 17), (29, 5), (31, 18), (25, 17), (7, 6), (8, 29), (9, 25), (17, 7), (10, 29), (8, 20),
    (30, 25), (11, 9), (1, 10), (19, 8), (30, 17), (11, 8), (9, 30), (14, 9), (0, 30), (31, 14),
    (29, 14), (11, 31), (13, 11), (19, 29), (31, 1), (2, 19), (10, 13), (1, 11), (13, 2), (0, 1),
    (19, 9), (12, 10), (20, 13), (9, 0), (19, 2), (22, 20), (21, 0), (3, 13), (12, 22), (31, 21),
    (0, 1), (9, 12), (23, 21), (0, 19), (22, 9), (12, 31), (20, 22), (31, 9), (8, 12), (10, 20),
    (1, 31), (22, 12), (21, 10), (22, 20), (25, 12), (1, 21), (11, 10), (24, 22), (13, 1), (24, 11),
    (2, 21), (19, 10), (3, 22), (0, 1), (2, 13), (14, 24), (2, 0), (23, 1), (28, 14), (6, 13),
    (11, 2), (19, 0), (28, 23), (30, 1), (2, 24), (3, 23), (8, 19), (29, 28), (20, 0), (24, 14),
    (13, 3), (29, 2), (4, 23), (30, 8), (14, 28), (29, 8), (24, 19), (4, 2), (16, 3), (25, 23),
    (15, 13), (6, 14), (28, 13), (27, 4), (25, 30), (15, 2), (17, 24), (5, 3), (1, 23), (19, 8),
    (28, 29), (14, 24), (26, 13), (14, 6), (18, 28), (5, 24), (16, 14), (28, 3), (7, 24), (25, 28),
    (4, 14), (27, 16), (26, 24), (17, 25), (14, 4), (16, 15), (5, 25), (26, 4), (7, 17), (15, 25),
    (5, 14), (27, 7), (4, 26), (6, 25), (27, 5), (25, 15)
  ]

theorem strictIdMinCnot_cnot_count : strictIdMinCnotGates.length = 166 := by decide +kernel
theorem strictIdMinCnot_quantum_depth : quantumCnotDepth strictIdMinCnotGates = 45 := by decide +kernel
theorem strictIdMinCnot_valid_wires : validCnotList strictIdMinCnotGates = true := by decide +kernel
theorem strictIdMinCnot_correct : ∀ x : BitVec 32, applyCnotList strictIdMinCnotGates x = bigSigma0 x :=
  linear32_eq_of_checkBasis32 (applyCnotList_xor strictIdMinCnotGates) bigSigma0_xor (by decide +kernel)

def strictIdMinDepthGates : List (Nat × Nat) :=
  [
    (30, 20), (19, 9), (17, 29), (13, 22), (12, 23), (11, 1), (15, 5), (31, 8), (16, 18), (26, 3),
    (4, 6), (20, 30), (23, 0), (9, 19), (24, 22), (25, 11), (12, 14), (5, 15), (17, 7), (3, 26),
    (31, 10), (16, 27), (4, 13), (20, 10), (29, 9), (25, 5), (18, 30), (2, 12), (23, 21), (7, 15),
    (26, 16), (4, 27), (3, 6), (31, 17), (1, 11), (1, 20), (22, 2), (9, 28), (31, 23), (7, 6),
    (16, 5), (14, 27), (29, 15), (8, 30), (21, 19), (20, 0), (24, 2), (1, 22), (12, 23), (7, 13),
    (27, 14), (26, 6), (11, 9), (31, 15), (30, 8), (28, 17), (0, 10), (20, 9), (25, 27), (7, 4),
    (30, 23), (3, 2), (12, 8), (26, 5), (16, 15), (11, 1), (21, 0), (23, 25), (10, 20), (22, 27),
    (31, 4), (26, 1), (5, 3), (11, 16), (9, 15), (8, 30), (0, 20), (24, 21), (22, 12), (29, 27),
    (6, 4), (5, 11), (23, 0), (20, 24), (22, 21), (29, 26), (25, 12), (28, 4), (7, 23), (31, 24),
    (20, 16), (9, 22), (18, 29), (0, 8), (25, 28), (18, 7), (2, 20), (0, 12), (22, 26), (6, 24),
    (25, 23), (7, 2), (0, 18), (22, 31), (5, 20), (24, 6), (22, 7), (29, 5), (0, 22), (29, 7),
    (5, 0), (25, 29), (7, 22), (24, 5), (28, 25), (2, 22), (9, 7), (29, 12), (0, 5), (9, 24),
    (6, 2), (29, 28), (26, 7), (18, 5), (22, 0), (31, 9), (20, 24), (30, 28), (25, 20), (29, 31),
    (5, 2), (12, 22), (7, 24), (18, 12), (6, 5), (0, 20), (2, 25), (26, 31), (22, 24), (23, 29),
    (1, 7), (18, 29), (20, 6), (16, 25), (11, 0), (15, 26), (27, 12), (23, 24), (1, 31), (4, 2),
    (14, 5), (8, 18), (6, 2), (0, 25), (3, 11), (17, 4), (16, 15), (9, 26), (30, 27), (10, 29),
    (1, 22), (18, 28), (23, 25), (21, 6), (0, 22), (17, 15), (20, 16), (9, 27), (10, 8), (4, 5),
    (30, 18), (13, 23), (11, 0), (20, 25), (9, 6), (7, 17), (12, 27), (29, 15), (4, 16), (25, 24),
    (26, 13), (18, 31), (11, 16), (6, 20), (0, 2), (27, 17), (19, 29), (14, 12), (23, 13), (18, 28),
    (9, 24), (31, 1), (0, 21), (26, 25), (2, 11), (19, 6), (20, 10), (7, 29), (31, 30), (3, 13),
    (18, 17), (23, 11), (28, 16), (12, 24), (0, 22), (15, 26), (14, 25), (10, 19), (6, 17), (11, 9),
    (21, 31), (3, 25), (13, 2), (22, 24), (18, 30), (26, 28), (12, 1), (13, 24), (17, 28), (10, 30),
    (9, 20), (27, 6), (31, 21), (18, 8), (17, 7), (13, 3)
  ]

theorem strictIdMinDepth_cnot_count : strictIdMinDepthGates.length = 226 := by decide +kernel
theorem strictIdMinDepth_quantum_depth : quantumCnotDepth strictIdMinDepthGates = 30 := by decide +kernel
theorem strictIdMinDepth_valid_wires : validCnotList strictIdMinDepthGates = true := by decide +kernel
theorem strictIdMinDepth_correct : ∀ x : BitVec 32, applyCnotList strictIdMinDepthGates x = bigSigma0 x :=
  linear32_eq_of_checkBasis32 (applyCnotList_xor strictIdMinDepthGates) bigSigma0_xor (by decide +kernel)

def invStrictIdGates : List (Nat × Nat) :=
  [
    (25, 15), (27, 5), (6, 25), (4, 26), (27, 7), (5, 14), (15, 25), (7, 17), (26, 4), (5, 25),
    (16, 15), (14, 4), (17, 25), (26, 24), (27, 16), (4, 14), (25, 28), (7, 24), (28, 3), (16, 14),
    (5, 24), (18, 28), (14, 6), (26, 13), (14, 24), (28, 29), (19, 8), (1, 23), (5, 3), (17, 24),
    (15, 2), (25, 30), (27, 4), (28, 13), (6, 14), (15, 13), (25, 23), (16, 3), (4, 2), (24, 19),
    (29, 8), (14, 28), (30, 8), (4, 23), (29, 2), (13, 3), (24, 14), (20, 0), (29, 28), (8, 19),
    (3, 23), (2, 24), (30, 1), (28, 23), (19, 0), (11, 2), (6, 13), (28, 14), (23, 1), (2, 0),
    (14, 24), (2, 13), (0, 1), (3, 22), (19, 10), (2, 21), (24, 11), (13, 1), (24, 22), (11, 10),
    (1, 21), (25, 12), (22, 20), (21, 10), (22, 12), (1, 31), (10, 20), (8, 12), (31, 9), (20, 22),
    (12, 31), (22, 9), (0, 19), (23, 21), (9, 12), (0, 1), (31, 21), (12, 22), (3, 13), (21, 0),
    (22, 20), (19, 2), (9, 0), (20, 13), (12, 10), (19, 9), (0, 1), (13, 2), (1, 11), (10, 13),
    (2, 19), (31, 1), (19, 29), (13, 11), (11, 31), (29, 14), (31, 14), (0, 30), (14, 9), (9, 30),
    (11, 8), (30, 17), (19, 8), (1, 10), (11, 9), (30, 25), (8, 20), (10, 29), (17, 7), (9, 25),
    (8, 29), (7, 6), (25, 17), (31, 18), (29, 5), (7, 17), (20, 25), (8, 18), (29, 15), (9, 23),
    (19, 7), (25, 20), (10, 28), (8, 6), (29, 9), (7, 5), (20, 18), (31, 28), (6, 26), (5, 29),
    (18, 16), (8, 3), (28, 26), (6, 16), (9, 17), (18, 29), (13, 23), (31, 3), (28, 15), (17, 6),
    (18, 8), (29, 27), (14, 23), (25, 3), (18, 4), (8, 28), (17, 29), (10, 23), (31, 24), (30, 14),
    (7, 26), (20, 3), (16, 6), (27, 29), (28, 4), (8, 17)
  ]

theorem invStrictId_cnot_count : invStrictIdGates.length = 166 := by decide +kernel
theorem invStrictId_quantum_depth : quantumCnotDepth invStrictIdGates = 45 := by decide +kernel
theorem invStrictId_valid_wires : validCnotList invStrictIdGates = true := by decide +kernel
theorem invStrictId_left_inv : ∀ x : BitVec 32, applyCnotList invStrictIdGates (bigSigma0 x) = x :=
  linear32_comp_id_of_checkBasis32 bigSigma0_xor (applyCnotList_xor invStrictIdGates) (by decide +kernel)
theorem invStrictId_right_inv : ∀ x : BitVec 32, bigSigma0 (applyCnotList invStrictIdGates x) = x :=
  linear32_comp_id_of_checkBasis32 (applyCnotList_xor invStrictIdGates) bigSigma0_xor (by decide +kernel)

end BtcQuantum.Records.BigSigma0
