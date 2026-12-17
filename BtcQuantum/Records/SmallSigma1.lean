import BtcQuantum.Linear32

/-!
# BtcQuantum.Records.SmallSigma1

All 5 verified 0-ancilla in-place 32-qubit CNOT circuits for FIPS 180-4 `σ₁`
(Min-CNOT free, Min-Depth free, Strict-ID Min-CNOT, Strict-ID Min-Depth, and
Strict-ID exact inverse `σ₁⁻¹`), universally certified over all `2³²` states.
-/

namespace BtcQuantum.Records.SmallSigma1

open BtcQuantum

def minCnotGates : List (Nat × Nat) :=
  [
    (0, 25), (26, 19), (10, 8), (16, 18), (14, 20), (3, 5), (29, 6), (23, 0), (2, 25), (1, 26),
    (12, 10), (14, 31), (27, 23), (14, 1), (30, 0), (27, 2), (14, 22), (14, 27), (14, 12), (14, 16),
    (24, 14), (1, 24), (26, 1), (31, 24), (3, 26), (29, 31), (17, 1), (7, 3), (27, 29), (30, 3),
    (9, 7), (20, 29), (21, 27), (21, 30), (11, 9), (13, 20), (5, 3), (13, 11), (17, 21), (28, 5),
    (15, 13), (15, 17), (14, 15), (1, 14), (22, 15), (19, 1), (28, 19), (12, 1), (30, 28), (1, 21),
    (2, 30), (10, 1), (4, 2), (27, 30), (6, 4), (16, 30), (23, 27), (31, 6), (0, 30), (18, 23),
    (22, 31), (25, 30), (12, 6), (20, 22), (10, 6), (30, 23), (11, 20), (8, 6), (16, 20), (18, 20)
  ]

def minCnotPerm : List Nat :=
  [1, 20, 21, 22, 27, 15, 30, 14, 23, 19, 29, 28, 31, 0, 24, 25, 26, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18]

theorem minCnot_cnot_count : minCnotGates.length = 70 := by decide +kernel
theorem minCnot_quantum_depth : quantumCnotDepth minCnotGates = 31 := by decide +kernel
theorem minCnot_valid_wires : validCnotList minCnotGates = true := by decide +kernel
theorem minCnot_valid_perm : isPerm32 minCnotPerm = true := by decide +kernel
theorem minCnot_correct : ∀ x : BitVec 32, evalLinearCircuit minCnotGates minCnotPerm x = smallSigma1 x :=
  linear32_eq_of_checkBasis32 (evalLinearCircuit_xor minCnotGates minCnotPerm) smallSigma1_xor (by decide +kernel)

def minDepthGates : List (Nat × Nat) :=
  [
    (24, 1), (3, 5), (19, 12), (21, 30), (31, 6), (4, 2), (18, 27), (16, 23), (15, 13), (11, 9),
    (25, 0), (10, 14), (19, 26), (17, 24), (29, 31), (30, 28), (2, 0), (1, 3), (16, 18), (7, 15),
    (10, 8), (27, 23), (4, 6), (5, 26), (24, 19), (20, 29), (16, 2), (22, 31), (7, 11), (3, 1),
    (27, 25), (0, 4), (30, 5), (24, 6), (22, 20), (10, 16), (3, 17), (1, 29), (2, 27), (19, 30),
    (22, 24), (7, 20), (12, 3), (21, 19), (10, 22), (7, 21), (1, 10), (0, 19), (12, 7), (2, 10),
    (21, 1), (22, 0), (2, 12), (7, 21), (24, 0), (20, 22), (29, 10), (5, 1), (19, 2), (3, 7),
    (23, 12), (16, 22), (15, 20), (31, 29), (0, 19), (30, 2), (15, 7), (27, 12), (17, 3), (16, 10),
    (11, 22), (20, 29), (25, 23), (5, 30), (6, 0), (7, 17), (21, 19), (18, 27), (14, 16), (11, 15),
    (13, 20), (23, 2), (7, 29), (26, 30), (24, 6), (28, 5), (21, 12), (4, 0), (19, 3), (27, 10),
    (18, 22), (13, 15), (9, 11), (17, 7), (16, 12), (5, 26), (19, 14), (8, 0), (31, 6), (17, 24),
    (30, 7)
  ]

def minDepthPerm : List Nat :=
  [3, 22, 21, 20, 12, 24, 23, 30, 25, 26, 10, 28, 31, 2, 29, 4, 7, 27, 5, 6, 1, 0, 11, 8, 9, 19, 15, 14, 13, 16, 17, 18]

theorem minDepth_cnot_count : minDepthGates.length = 101 := by decide +kernel
theorem minDepth_quantum_depth : quantumCnotDepth minDepthGates = 15 := by decide +kernel
theorem minDepth_valid_wires : validCnotList minDepthGates = true := by decide +kernel
theorem minDepth_valid_perm : isPerm32 minDepthPerm = true := by decide +kernel
theorem minDepth_correct : ∀ x : BitVec 32, evalLinearCircuit minDepthGates minDepthPerm x = smallSigma1 x :=
  linear32_eq_of_checkBasis32 (evalLinearCircuit_xor minDepthGates minDepthPerm) smallSigma1_xor (by decide +kernel)

def strictIdMinCnotGates : List (Nat × Nat) :=
  [
    (26, 9), (28, 19), (24, 1), (4, 27), (23, 8), (0, 2), (20, 7), (25, 21), (22, 18), (29, 31),
    (16, 14), (24, 26), (19, 9), (28, 15), (10, 4), (8, 6), (0, 30), (23, 2), (16, 1), (19, 24),
    (27, 10), (23, 30), (11, 9), (25, 6), (7, 8), (16, 31), (28, 19), (27, 8), (25, 11), (29, 6),
    (26, 24), (15, 28), (0, 27), (17, 25), (1, 29), (3, 11), (5, 15), (19, 0), (13, 28), (3, 1),
    (19, 5), (22, 15), (10, 0), (17, 13), (23, 19), (5, 20), (27, 17), (7, 22), (30, 13), (10, 23),
    (15, 5), (12, 19), (26, 27), (13, 30), (15, 10), (7, 12), (17, 27), (5, 3), (30, 13), (2, 15),
    (7, 27), (26, 5), (14, 12), (23, 15), (19, 2), (29, 14), (10, 15), (7, 23), (4, 19), (25, 2),
    (14, 29), (4, 10), (27, 7), (26, 15), (29, 14), (16, 4), (7, 15), (1, 10), (12, 27), (16, 27),
    (15, 2), (22, 12), (21, 4), (26, 16), (2, 19), (18, 22), (31, 12), (7, 27), (3, 26), (19, 4),
    (1, 16), (27, 12), (20, 3), (11, 1), (25, 26), (23, 20), (3, 10), (11, 26), (8, 23), (0, 20),
    (10, 1), (5, 26), (21, 11), (28, 3), (23, 19), (17, 0), (14, 10), (24, 5), (30, 26), (13, 20),
    (19, 8), (15, 17), (31, 14), (9, 24), (20, 11), (28, 30), (8, 1), (6, 19), (25, 15), (24, 9),
    (1, 11), (31, 6), (2, 25), (22, 8), (18, 31), (22, 1), (21, 2), (0, 25), (3, 18), (6, 21),
    (1, 22), (12, 31), (26, 18), (4, 21), (24, 22), (1, 18), (29, 4), (21, 6), (18, 11), (18, 3)
  ]

theorem strictIdMinCnot_cnot_count : strictIdMinCnotGates.length = 140 := by decide +kernel
theorem strictIdMinCnot_quantum_depth : quantumCnotDepth strictIdMinCnotGates = 31 := by decide +kernel
theorem strictIdMinCnot_valid_wires : validCnotList strictIdMinCnotGates = true := by decide +kernel
theorem strictIdMinCnot_correct : ∀ x : BitVec 32, applyCnotList strictIdMinCnotGates x = smallSigma1 x :=
  linear32_eq_of_checkBasis32 (applyCnotList_xor strictIdMinCnotGates) smallSigma1_xor (by decide +kernel)

def strictIdMinDepthGates : List (Nat × Nat) :=
  [
    (27, 2), (29, 6), (10, 8), (30, 5), (23, 0), (18, 25), (13, 15), (22, 31), (11, 9), (17, 4),
    (21, 12), (24, 1), (19, 28), (20, 7), (2, 4), (6, 8), (0, 15), (31, 1), (20, 11), (10, 27),
    (9, 7), (21, 28), (16, 29), (26, 24), (12, 19), (17, 13), (25, 23), (18, 2), (8, 6), (0, 30),
    (15, 28), (31, 29), (22, 4), (11, 13), (17, 10), (16, 21), (26, 9), (14, 27), (3, 18), (22, 8),
    (15, 0), (16, 1), (4, 24), (10, 11), (17, 12), (7, 13), (27, 25), (14, 2), (17, 18), (8, 15),
    (16, 2), (4, 11), (24, 26), (10, 21), (29, 12), (1, 31), (13, 5), (18, 3), (16, 8), (17, 5),
    (22, 2), (11, 4), (26, 9), (10, 28), (25, 15), (18, 31), (17, 16), (7, 4), (3, 10), (9, 24),
    (8, 21), (28, 0), (20, 18), (7, 22), (4, 3), (17, 20), (9, 7), (4, 16), (8, 18), (11, 17),
    (14, 20), (7, 9), (29, 11), (4, 17), (7, 26), (12, 11), (14, 29), (27, 4), (17, 7), (9, 14),
    (16, 12), (8, 27), (17, 11), (25, 4), (15, 9), (3, 16), (11, 12), (14, 20), (29, 8), (22, 17),
    (23, 4), (27, 15), (10, 3), (26, 9), (22, 14), (11, 4), (12, 8), (18, 27), (16, 10), (2, 15),
    (20, 26), (12, 29), (3, 11), (21, 9), (1, 27), (10, 18), (13, 20), (8, 2), (31, 16), (14, 15),
    (25, 9), (7, 26), (31, 27), (21, 18), (29, 10), (5, 20), (25, 8), (3, 13), (1, 14), (28, 9),
    (19, 2), (23, 15), (24, 7), (27, 10), (11, 21), (16, 31), (20, 5), (6, 2), (29, 1), (13, 30),
    (22, 3), (8, 25), (0, 28), (24, 9), (10, 27), (19, 11), (21, 25), (31, 1), (26, 5), (23, 6),
    (30, 13), (20, 18), (28, 15), (7, 16), (0, 11), (14, 1), (27, 25), (2, 19), (5, 26), (6, 23),
    (28, 30), (12, 10), (24, 20), (1, 22), (25, 21), (11, 0), (3, 5), (19, 2), (31, 6), (13, 30),
    (29, 14), (21, 8), (22, 18), (3, 1), (13, 11), (25, 27), (17, 19), (28, 5), (23, 6), (31, 19),
    (11, 18), (12, 21), (27, 4), (8, 15), (26, 3), (1, 22)
  ]

theorem strictIdMinDepth_cnot_count : strictIdMinDepthGates.length = 186 := by decide +kernel
theorem strictIdMinDepth_quantum_depth : quantumCnotDepth strictIdMinDepthGates = 24 := by decide +kernel
theorem strictIdMinDepth_valid_wires : validCnotList strictIdMinDepthGates = true := by decide +kernel
theorem strictIdMinDepth_correct : ∀ x : BitVec 32, applyCnotList strictIdMinDepthGates x = smallSigma1 x :=
  linear32_eq_of_checkBasis32 (applyCnotList_xor strictIdMinDepthGates) smallSigma1_xor (by decide +kernel)

def invStrictIdGates : List (Nat × Nat) :=
  [
    (18, 3), (18, 11), (21, 6), (29, 4), (1, 18), (24, 22), (4, 21), (26, 18), (12, 31), (1, 22),
    (6, 21), (3, 18), (0, 25), (21, 2), (22, 1), (18, 31), (22, 8), (2, 25), (31, 6), (1, 11),
    (24, 9), (25, 15), (6, 19), (8, 1), (28, 30), (20, 11), (9, 24), (31, 14), (15, 17), (19, 8),
    (13, 20), (30, 26), (24, 5), (14, 10), (17, 0), (23, 19), (28, 3), (21, 11), (5, 26), (10, 1),
    (0, 20), (8, 23), (11, 26), (3, 10), (23, 20), (25, 26), (11, 1), (20, 3), (27, 12), (1, 16),
    (19, 4), (3, 26), (7, 27), (31, 12), (18, 22), (2, 19), (26, 16), (21, 4), (22, 12), (15, 2),
    (16, 27), (12, 27), (1, 10), (7, 15), (16, 4), (29, 14), (26, 15), (27, 7), (4, 10), (14, 29),
    (25, 2), (4, 19), (7, 23), (10, 15), (29, 14), (19, 2), (23, 15), (14, 12), (26, 5), (7, 27),
    (2, 15), (30, 13), (5, 3), (17, 27), (7, 12), (15, 10), (13, 30), (26, 27), (12, 19), (15, 5),
    (10, 23), (30, 13), (7, 22), (27, 17), (5, 20), (23, 19), (17, 13), (10, 0), (22, 15), (19, 5),
    (3, 1), (13, 28), (19, 0), (5, 15), (3, 11), (1, 29), (17, 25), (0, 27), (15, 28), (26, 24),
    (29, 6), (25, 11), (27, 8), (28, 19), (16, 31), (7, 8), (25, 6), (11, 9), (23, 30), (27, 10),
    (19, 24), (16, 1), (23, 2), (0, 30), (8, 6), (10, 4), (28, 15), (19, 9), (24, 26), (16, 14),
    (29, 31), (22, 18), (25, 21), (20, 7), (0, 2), (23, 8), (4, 27), (24, 1), (28, 19), (26, 9)
  ]

theorem invStrictId_cnot_count : invStrictIdGates.length = 140 := by decide +kernel
theorem invStrictId_quantum_depth : quantumCnotDepth invStrictIdGates = 31 := by decide +kernel
theorem invStrictId_valid_wires : validCnotList invStrictIdGates = true := by decide +kernel
theorem invStrictId_left_inv : ∀ x : BitVec 32, applyCnotList invStrictIdGates (smallSigma1 x) = x :=
  linear32_comp_id_of_checkBasis32 smallSigma1_xor (applyCnotList_xor invStrictIdGates) (by decide +kernel)
theorem invStrictId_right_inv : ∀ x : BitVec 32, smallSigma1 (applyCnotList invStrictIdGates x) = x :=
  linear32_comp_id_of_checkBasis32 (applyCnotList_xor invStrictIdGates) smallSigma1_xor (by decide +kernel)

end BtcQuantum.Records.SmallSigma1
