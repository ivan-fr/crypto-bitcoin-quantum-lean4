import BtcQuantum.Linear32

/-!
# BtcQuantum.Records.SmallSigma0

All 5 verified 0-ancilla in-place 32-qubit CNOT circuits for FIPS 180-4 `σ₀`
(Min-CNOT free, Min-Depth free, Strict-ID Min-CNOT, Strict-ID Min-Depth, and
Strict-ID exact inverse `σ₀⁻¹`), universally certified over all `2³²` states.
-/

namespace BtcQuantum.Records.SmallSigma0

open BtcQuantum

def minCnotGates : List (Nat × Nat) :=
  [
    (24, 20), (16, 22), (11, 0), (9, 7), (12, 23), (29, 18), (15, 19), (30, 2), (16, 5), (9, 24),
    (3, 20), (28, 0), (12, 1), (15, 4), (30, 19), (22, 16), (9, 11), (24, 28), (29, 1), (18, 3),
    (8, 30), (9, 3), (24, 13), (17, 28), (6, 29), (9, 22), (24, 2), (6, 17), (9, 27), (12, 24),
    (9, 31), (9, 26), (12, 9), (16, 12), (21, 9), (7, 16), (25, 21), (23, 9), (6, 7), (11, 16),
    (25, 6), (14, 25), (18, 14), (10, 25), (12, 18), (27, 12), (10, 27), (22, 12), (21, 10), (15, 21),
    (6, 10), (11, 15), (8, 6), (4, 21), (24, 11), (29, 6), (23, 11), (22, 24), (3, 29), (8, 23),
    (26, 22), (24, 18), (7, 29), (26, 8), (18, 24), (28, 7), (5, 22), (15, 26), (3, 18), (30, 8),
    (1, 24), (17, 7), (11, 15), (31, 3), (20, 18), (19, 30), (9, 11), (2, 15), (14, 3), (4, 30),
    (27, 9), (28, 11), (13, 2), (19, 15), (31, 27), (10, 9), (13, 28), (0, 11), (18, 31), (5, 18)
  ]

def minCnotPerm : List Nat :=
  [29, 30, 18, 10, 16, 23, 13, 25, 26, 12, 28, 14, 19, 31, 11, 24, 15, 20, 21, 22, 9, 7, 6, 8, 27, 0, 1, 2, 3, 4, 5, 17]

theorem minCnot_cnot_count : minCnotGates.length = 90 := by decide +kernel
theorem minCnot_quantum_depth : quantumCnotDepth minCnotGates = 32 := by decide +kernel
theorem minCnot_valid_wires : validCnotList minCnotGates = true := by decide +kernel
theorem minCnot_valid_perm : isPerm32 minCnotPerm = true := by decide +kernel
theorem minCnot_correct : ∀ x : BitVec 32, evalLinearCircuit minCnotGates minCnotPerm x = smallSigma0 x :=
  linear32_eq_of_checkBasis32 (evalLinearCircuit_xor minCnotGates minCnotPerm) smallSigma0_xor (by decide +kernel)

def minDepthGates : List (Nat × Nat) :=
  [
    (11, 0), (18, 1), (4, 19), (27, 23), (30, 2), (14, 3), (17, 6), (31, 20), (5, 12), (9, 24),
    (25, 21), (4, 11), (27, 12), (30, 19), (29, 18), (28, 0), (14, 10), (17, 23), (31, 3), (22, 1),
    (5, 20), (13, 24), (4, 15), (14, 27), (17, 28), (8, 30), (9, 31), (5, 22), (25, 29), (26, 11),
    (13, 2), (4, 21), (14, 18), (8, 29), (5, 16), (25, 10), (26, 22), (13, 28), (14, 4), (9, 8),
    (17, 4), (9, 14), (9, 17), (5, 14), (25, 9), (17, 5), (8, 5), (26, 25), (7, 17), (27, 9),
    (26, 8), (25, 7), (31, 9), (23, 5), (27, 26), (13, 25), (8, 7), (12, 5), (10, 9), (13, 27),
    (31, 7), (30, 8), (11, 25), (12, 26), (14, 13), (4, 27), (20, 31), (19, 30), (21, 25), (22, 26),
    (18, 7), (16, 12), (4, 14), (23, 27), (20, 13), (28, 25), (3, 7), (18, 26), (17, 14), (19, 27),
    (6, 4), (24, 13), (29, 7), (1, 26), (0, 25), (16, 20), (11, 14), (10, 4), (24, 17), (15, 19),
    (3, 13), (2, 27), (6, 23), (21, 4), (22, 14), (28, 17), (15, 11)
  ]

def minDepthPerm : List Nat :=
  [7, 30, 31, 4, 14, 5, 24, 10, 11, 12, 28, 18, 19, 20, 25, 1, 27, 13, 21, 22, 23, 17, 29, 8, 9, 0, 26, 2, 3, 15, 16, 6]

theorem minDepth_cnot_count : minDepthGates.length = 97 := by decide +kernel
theorem minDepth_quantum_depth : quantumCnotDepth minDepthGates = 17 := by decide +kernel
theorem minDepth_valid_wires : validCnotList minDepthGates = true := by decide +kernel
theorem minDepth_valid_perm : isPerm32 minDepthPerm = true := by decide +kernel
theorem minDepth_correct : ∀ x : BitVec 32, evalLinearCircuit minDepthGates minDepthPerm x = smallSigma0 x :=
  linear32_eq_of_checkBasis32 (evalLinearCircuit_xor minDepthGates minDepthPerm) smallSigma0_xor (by decide +kernel)

def strictIdMinCnotGates : List (Nat × Nat) :=
  [
    (4, 11), (17, 3), (7, 18), (29, 1), (13, 31), (21, 0), (19, 15), (5, 23), (30, 2), (9, 26),
    (27, 20), (14, 3), (22, 4), (11, 25), (10, 21), (7, 1), (26, 30), (9, 27), (5, 20), (3, 17),
    (29, 22), (18, 14), (9, 24), (12, 26), (27, 2), (13, 25), (3, 0), (11, 29), (14, 18), (19, 22),
    (2, 27), (31, 3), (7, 11), (14, 0), (23, 19), (9, 18), (15, 29), (27, 2), (3, 6), (17, 14),
    (11, 4), (7, 22), (15, 19), (3, 28), (17, 31), (9, 11), (7, 23), (21, 3), (9, 17), (23, 30),
    (7, 21), (30, 5), (6, 3), (9, 21), (11, 7), (30, 23), (12, 9), (15, 11), (5, 30), (3, 21),
    (15, 12), (16, 9), (23, 5), (1, 15), (2, 9), (8, 1), (7, 8), (15, 1), (18, 7), (11, 15),
    (12, 8), (10, 7), (30, 18), (26, 12), (2, 10), (16, 30), (13, 7), (23, 12), (19, 16), (20, 2),
    (31, 10), (25, 7), (5, 19), (17, 10), (6, 31), (27, 16), (21, 20), (5, 20), (24, 6), (13, 27),
    (30, 16), (11, 5), (2, 20), (12, 16), (17, 11), (8, 5), (29, 11), (24, 17), (26, 8), (10, 24),
    (22, 29), (2, 17), (15, 26), (1, 8), (14, 11), (13, 10), (29, 19), (25, 22), (0, 14), (8, 26),
    (11, 15), (13, 22), (24, 10), (14, 25), (17, 13), (29, 22), (14, 0), (18, 17), (6, 13), (4, 29),
    (1, 22), (19, 18), (28, 6), (31, 13), (29, 1), (18, 15), (6, 10), (8, 19), (30, 13), (21, 18),
    (29, 8), (6, 21), (3, 18), (10, 6), (7, 18), (31, 10), (4, 18), (6, 24), (10, 25), (18, 25),
    (10, 28)
  ]

theorem strictIdMinCnot_cnot_count : strictIdMinCnotGates.length = 141 := by decide +kernel
theorem strictIdMinCnot_quantum_depth : quantumCnotDepth strictIdMinCnotGates = 37 := by decide +kernel
theorem strictIdMinCnot_valid_wires : validCnotList strictIdMinCnotGates = true := by decide +kernel
theorem strictIdMinCnot_correct : ∀ x : BitVec 32, applyCnotList strictIdMinCnotGates x = smallSigma0 x :=
  linear32_eq_of_checkBasis32 (applyCnotList_xor strictIdMinCnotGates) smallSigma0_xor (by decide +kernel)

def strictIdMinDepthGates : List (Nat × Nat) :=
  [
    (17, 13), (23, 2), (25, 4), (29, 18), (12, 1), (22, 5), (6, 27), (16, 20), (10, 28), (21, 0),
    (8, 15), (30, 31), (14, 3), (13, 24), (12, 23), (30, 17), (18, 25), (2, 19), (20, 3), (6, 10),
    (21, 31), (26, 1), (15, 0), (4, 11), (29, 8), (22, 12), (24, 7), (17, 27), (20, 2), (16, 23),
    (6, 0), (13, 28), (4, 21), (1, 8), (26, 5), (14, 18), (25, 7), (9, 22), (27, 31), (12, 0),
    (6, 28), (15, 2), (4, 20), (30, 16), (8, 1), (11, 18), (9, 24), (7, 25), (14, 0), (13, 27),
    (23, 16), (6, 4), (19, 2), (26, 22), (11, 8), (18, 21), (30, 9), (15, 27), (10, 7), (0, 13),
    (6, 8), (12, 14), (21, 25), (5, 19), (17, 13), (28, 30), (0, 15), (9, 23), (6, 29), (16, 5),
    (28, 10), (4, 0), (26, 9), (6, 7), (24, 17), (12, 30), (20, 13), (2, 28), (4, 17), (1, 26),
    (6, 31), (22, 12), (22, 2), (1, 4), (20, 28), (2, 1), (22, 4), (28, 3), (6, 1), (26, 2),
    (24, 6), (11, 26), (22, 24), (18, 11), (23, 22), (21, 18), (8, 24), (1, 23), (25, 21), (22, 30),
    (2, 23), (20, 1), (8, 22), (7, 25), (24, 2), (20, 25), (30, 22), (11, 7), (12, 20), (17, 24),
    (22, 30), (9, 2), (6, 25), (1, 12), (0, 17), (4, 24), (8, 30), (16, 20), (23, 9), (6, 2),
    (10, 25), (13, 17), (22, 12), (4, 1), (15, 0), (29, 8), (5, 16), (31, 24), (9, 23), (28, 12),
    (17, 25), (26, 4), (0, 29), (14, 22), (15, 13), (1, 2), (19, 16), (12, 22), (30, 17), (27, 13),
    (8, 26), (3, 28), (29, 0), (21, 4), (16, 19), (12, 24), (20, 17), (5, 30), (21, 22), (1, 3),
    (28, 0), (6, 4), (16, 27), (12, 2), (14, 17), (13, 20), (7, 22), (10, 3), (21, 0), (24, 31),
    (1, 27), (19, 5), (8, 12), (15, 14), (10, 22), (28, 3), (24, 13), (2, 0), (21, 7), (23, 20),
    (29, 8), (12, 5), (14, 15), (18, 3), (6, 0), (28, 17), (20, 9), (7, 25), (30, 2), (10, 21),
    (18, 13), (1, 12), (22, 29), (14, 25), (11, 15), (26, 8), (31, 6), (3, 24), (20, 27), (13, 28),
    (29, 1), (26, 15), (31, 14), (11, 0)
  ]

theorem strictIdMinDepth_cnot_count : strictIdMinDepthGates.length = 194 := by decide +kernel
theorem strictIdMinDepth_quantum_depth : quantumCnotDepth strictIdMinDepthGates = 29 := by decide +kernel
theorem strictIdMinDepth_valid_wires : validCnotList strictIdMinDepthGates = true := by decide +kernel
theorem strictIdMinDepth_correct : ∀ x : BitVec 32, applyCnotList strictIdMinDepthGates x = smallSigma0 x :=
  linear32_eq_of_checkBasis32 (applyCnotList_xor strictIdMinDepthGates) smallSigma0_xor (by decide +kernel)

def invStrictIdGates : List (Nat × Nat) :=
  [
    (10, 28), (18, 25), (10, 25), (6, 24), (4, 18), (31, 10), (7, 18), (10, 6), (3, 18), (6, 21),
    (29, 8), (21, 18), (30, 13), (8, 19), (6, 10), (18, 15), (29, 1), (31, 13), (28, 6), (19, 18),
    (1, 22), (4, 29), (6, 13), (18, 17), (14, 0), (29, 22), (17, 13), (14, 25), (24, 10), (13, 22),
    (11, 15), (8, 26), (0, 14), (25, 22), (29, 19), (13, 10), (14, 11), (1, 8), (15, 26), (2, 17),
    (22, 29), (10, 24), (26, 8), (24, 17), (29, 11), (8, 5), (17, 11), (12, 16), (2, 20), (11, 5),
    (30, 16), (13, 27), (24, 6), (5, 20), (21, 20), (27, 16), (6, 31), (17, 10), (5, 19), (25, 7),
    (31, 10), (20, 2), (19, 16), (23, 12), (13, 7), (16, 30), (2, 10), (26, 12), (30, 18), (10, 7),
    (12, 8), (11, 15), (18, 7), (15, 1), (7, 8), (8, 1), (2, 9), (1, 15), (23, 5), (16, 9),
    (15, 12), (3, 21), (5, 30), (15, 11), (12, 9), (30, 23), (11, 7), (9, 21), (6, 3), (30, 5),
    (7, 21), (23, 30), (9, 17), (21, 3), (7, 23), (9, 11), (17, 31), (3, 28), (15, 19), (7, 22),
    (11, 4), (17, 14), (3, 6), (27, 2), (15, 29), (9, 18), (23, 19), (14, 0), (7, 11), (31, 3),
    (2, 27), (19, 22), (14, 18), (11, 29), (3, 0), (13, 25), (27, 2), (12, 26), (9, 24), (18, 14),
    (29, 22), (3, 17), (5, 20), (9, 27), (26, 30), (7, 1), (10, 21), (11, 25), (22, 4), (14, 3),
    (27, 20), (9, 26), (30, 2), (5, 23), (19, 15), (21, 0), (13, 31), (29, 1), (7, 18), (17, 3),
    (4, 11)
  ]

theorem invStrictId_cnot_count : invStrictIdGates.length = 141 := by decide +kernel
theorem invStrictId_quantum_depth : quantumCnotDepth invStrictIdGates = 37 := by decide +kernel
theorem invStrictId_valid_wires : validCnotList invStrictIdGates = true := by decide +kernel
theorem invStrictId_left_inv : ∀ x : BitVec 32, applyCnotList invStrictIdGates (smallSigma0 x) = x :=
  linear32_comp_id_of_checkBasis32 smallSigma0_xor (applyCnotList_xor invStrictIdGates) (by decide +kernel)
theorem invStrictId_right_inv : ∀ x : BitVec 32, smallSigma0 (applyCnotList invStrictIdGates x) = x :=
  linear32_comp_id_of_checkBasis32 (applyCnotList_xor invStrictIdGates) smallSigma0_xor (by decide +kernel)

end BtcQuantum.Records.SmallSigma0
