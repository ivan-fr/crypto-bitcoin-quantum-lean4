/-!
# BtcQuantum.Linear32

Exact pure-kernel Lean 4.37.0 semantics for 0-ancilla 32-qubit CNOT circuits,
wire permutations, true quantum CNOT DAG depth, and the four FIPS 180-4
SHA-256 linear diffusion maps (`Σ₀`, `Σ₁`, `σ₀`, `σ₁`).

The key theorem `linear32_eq_of_basis` proves that two `𝔽₂`-linear functions
`BitVec 32 → BitVec 32` agree on all `2³² = 4,294,967,296` inputs whenever
they agree on the 32 standard basis vectors `1 <<< i` (`i : Fin 32`).
-/

namespace BtcQuantum

/-- Rotate a 32-bit vector right by `k` bits (FIPS 180-4 `ROTR^k`). -/
@[inline] def rotr32 (x : BitVec 32) (k : Nat) : BitVec 32 :=
  (x >>> k) ||| (x <<< (32 - k))

/-- Logical shift right of a 32-bit vector by `k` bits (FIPS 180-4 `SHR^k`). -/
@[inline] def shr32 (x : BitVec 32) (k : Nat) : BitVec 32 :=
  x >>> k

/-- FIPS 180-4 `Σ₀(x) = ROTR²(x) ⊕ ROTR¹³(x) ⊕ ROTR²²(x)`. -/
def bigSigma0 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

/-- FIPS 180-4 `Σ₁(x) = ROTR⁶(x) ⊕ ROTR¹¹(x) ⊕ ROTR²⁵(x)`. -/
def bigSigma1 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

/-- FIPS 180-4 `σ₀(x) = ROTR⁷(x) ⊕ ROTR¹⁸(x) ⊕ SHR³(x)`. -/
def smallSigma0 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ shr32 x 3

/-- FIPS 180-4 `σ₁(x) = ROTR¹⁷(x) ⊕ ROTR¹⁹(x) ⊕ SHR¹⁰(x)`. -/
def smallSigma1 (x : BitVec 32) : BitVec 32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ shr32 x 10

/-- Single CNOT gate `(ctrl, tgt)` acting on a 32-qubit basis state `x`. -/
@[inline] def applyCnot (g : Nat × Nat) (x : BitVec 32) : BitVec 32 :=
  if x.getLsbD g.1 then x ^^^ (1#32 <<< g.2) else x

/-- Sequential execution of a list of CNOT gates `(ctrl, tgt)`. -/
def applyCnotList (gates : List (Nat × Nat)) (x : BitVec 32) : BitVec 32 :=
  gates.foldl (fun acc g => applyCnot g acc) x

/-- Apply output wire relabeling `perm` where `perm[r]` is the qubit holding output bit `r`. -/
def applyPerm (perm : List Nat) (x : BitVec 32) : BitVec 32 :=
  let rec go (idx : Nat) (ps : List Nat) (acc : BitVec 32) : BitVec 32 :=
    match ps with
    | [] => acc
    | q :: rest =>
      let acc' := if x.getLsbD q then acc ^^^ (1#32 <<< idx) else acc
      go (idx + 1) rest acc'
  go 0 perm 0#32

/-- Evaluate a 0-ancilla linear circuit `(gates, perm)` on `x : BitVec 32`. -/
def evalLinearCircuit (gates : List (Nat × Nat)) (perm : List Nat) (x : BitVec 32) : BitVec 32 :=
  applyPerm perm (applyCnotList gates x)

/-- Verify that all CNOT wires are distinct and strictly in `[0, 31]`. -/
def validCnotList (gates : List (Nat × Nat)) : Bool :=
  gates.all (fun g => g.1 < 32 && g.2 < 32 && g.1 != g.2)

/-- Verify that `perm` is a bijection on `{0, ..., 31}`. -/
def isPerm32 (perm : List Nat) : Bool :=
  perm.length == 32 &&
  (List.range 32).all (fun r => perm.contains r)

/-- Update entry `i` of a list of natural numbers. -/
private def setNatAt : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: setNatAt xs n v

/-- True quantum CNOT DAG depth: BOTH control and target qubits advance to `max(d[c], d[t]) + 1`. -/
def quantumCnotDepth (gates : List (Nat × Nat)) : Nat :=
  let finalDepths := gates.foldl (fun (ds : List Nat) (g : Nat × Nat) =>
    let dc := ds.getD g.1 0
    let dt := ds.getD g.2 0
    let d := max dc dt + 1
    setNatAt (setNatAt ds g.1 d) g.2 d) (List.replicate 32 0)
  finalDepths.foldl max 0

/-! ### Exact `𝔽₂`-linearity theorems -/

private theorem bv_xor_getLsbD (x y : BitVec 32) (i : Nat) :
    (x ^^^ y).getLsbD i = xor (x.getLsbD i) (y.getLsbD i) := by
  simp [BitVec.getLsbD_xor]

theorem rotr32_xor (x y : BitVec 32) (k : Nat) (hk : k ≤ 32) :
    rotr32 (x ^^^ y) k = rotr32 x k ^^^ rotr32 y k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [rotr32, BitVec.getLsbD_or, BitVec.getLsbD_xor,
             BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases h1 : i + k < 32
  · have h2 : i < 32 - k := by omega
    simp [h2]
  · have h2 : ¬(i < 32 - k) := by omega
    have hge : 32 ≤ k + i := by omega
    have hx : x.getLsbD (k + i) = false := BitVec.getLsbD_of_ge x (k + i) hge
    have hy : y.getLsbD (k + i) = false := BitVec.getLsbD_of_ge y (k + i) hge
    simp [h2, hx, hy, hi]

theorem shr32_xor (x y : BitVec 32) (k : Nat) :
    shr32 (x ^^^ y) k = shr32 x k ^^^ shr32 y k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [shr32, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]

theorem bigSigma0_xor (x y : BitVec 32) :
    bigSigma0 (x ^^^ y) = bigSigma0 x ^^^ bigSigma0 y := by
  unfold bigSigma0
  rw [rotr32_xor x y 2 (by omega), rotr32_xor x y 13 (by omega), rotr32_xor x y 22 (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor]
  cases (rotr32 x 2).getLsbD i <;> cases (rotr32 y 2).getLsbD i <;>
  cases (rotr32 x 13).getLsbD i <;> cases (rotr32 y 13).getLsbD i <;>
  cases (rotr32 x 22).getLsbD i <;> cases (rotr32 y 22).getLsbD i <;> rfl

theorem bigSigma1_xor (x y : BitVec 32) :
    bigSigma1 (x ^^^ y) = bigSigma1 x ^^^ bigSigma1 y := by
  unfold bigSigma1
  rw [rotr32_xor x y 6 (by omega), rotr32_xor x y 11 (by omega), rotr32_xor x y 25 (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor]
  cases (rotr32 x 6).getLsbD i <;> cases (rotr32 y 6).getLsbD i <;>
  cases (rotr32 x 11).getLsbD i <;> cases (rotr32 y 11).getLsbD i <;>
  cases (rotr32 x 25).getLsbD i <;> cases (rotr32 y 25).getLsbD i <;> rfl

theorem smallSigma0_xor (x y : BitVec 32) :
    smallSigma0 (x ^^^ y) = smallSigma0 x ^^^ smallSigma0 y := by
  unfold smallSigma0
  rw [rotr32_xor x y 7 (by omega), rotr32_xor x y 18 (by omega), shr32_xor x y 3]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor]
  cases (rotr32 x 7).getLsbD i <;> cases (rotr32 y 7).getLsbD i <;>
  cases (rotr32 x 18).getLsbD i <;> cases (rotr32 y 18).getLsbD i <;>
  cases (shr32 x 3).getLsbD i <;> cases (shr32 y 3).getLsbD i <;> rfl

theorem smallSigma1_xor (x y : BitVec 32) :
    smallSigma1 (x ^^^ y) = smallSigma1 x ^^^ smallSigma1 y := by
  unfold smallSigma1
  rw [rotr32_xor x y 17 (by omega), rotr32_xor x y 19 (by omega), shr32_xor x y 10]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor]
  cases (rotr32 x 17).getLsbD i <;> cases (rotr32 y 17).getLsbD i <;>
  cases (rotr32 x 19).getLsbD i <;> cases (rotr32 y 19).getLsbD i <;>
  cases (shr32 x 10).getLsbD i <;> cases (shr32 y 10).getLsbD i <;> rfl

theorem applyCnot_xor (g : Nat × Nat) (x y : BitVec 32) :
    applyCnot g (x ^^^ y) = applyCnot g x ^^^ applyCnot g y := by
  unfold applyCnot
  rw [bv_xor_getLsbD]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases hx : x.getLsbD g.1 <;> cases hy : y.getLsbD g.1 <;>
    simp only [Bool.xor_true, Bool.xor_false, Bool.not_false, Bool.not_true,
               Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_xor] <;>
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases (1#32 <<< g.2).getLsbD i <;> rfl

theorem applyCnotList_xor (gates : List (Nat × Nat)) (x y : BitVec 32) :
    applyCnotList gates (x ^^^ y) = applyCnotList gates x ^^^ applyCnotList gates y := by
  unfold applyCnotList
  induction gates generalizing x y with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [applyCnot_xor]
    exact ih (applyCnot g x) (applyCnot g y)

private theorem applyPerm_go_xor (idx : Nat) (ps : List Nat) (x y a b : BitVec 32) :
    applyPerm.go (x ^^^ y) idx ps (a ^^^ b) =
    applyPerm.go x idx ps a ^^^ applyPerm.go y idx ps b := by
  induction ps generalizing idx a b with
  | nil => rfl
  | cons q rest ih =>
    simp only [applyPerm.go]
    rw [bv_xor_getLsbD]
    have hstep :
        (if xor (x.getLsbD q) (y.getLsbD q) then (a ^^^ b) ^^^ (1#32 <<< idx) else a ^^^ b) =
        (if x.getLsbD q then a ^^^ (1#32 <<< idx) else a) ^^^
        (if y.getLsbD q then b ^^^ (1#32 <<< idx) else b) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      cases x.getLsbD q <;> cases y.getLsbD q <;>
        simp only [Bool.xor_true, Bool.xor_false, Bool.not_false, Bool.not_true,
                   Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_xor] <;>
        cases a.getLsbD i <;> cases b.getLsbD i <;> cases (1#32 <<< idx).getLsbD i <;> rfl
    rw [hstep]
    exact ih (idx + 1) _ _

theorem applyPerm_xor (perm : List Nat) (x y : BitVec 32) :
    applyPerm perm (x ^^^ y) = applyPerm perm x ^^^ applyPerm perm y := by
  unfold applyPerm
  have h := applyPerm_go_xor 0 perm x y 0#32 0#32
  have h0 : (0#32 : BitVec 32) ^^^ 0#32 = 0#32 := by decide
  rw [h0] at h
  exact h

theorem evalLinearCircuit_xor (gates : List (Nat × Nat)) (perm : List Nat) (x y : BitVec 32) :
    evalLinearCircuit gates perm (x ^^^ y) =
    evalLinearCircuit gates perm x ^^^ evalLinearCircuit gates perm y := by
  unfold evalLinearCircuit
  rw [applyCnotList_xor, applyPerm_xor]

/-! ### Basis-extensionality theorem over all `2³²` states -/

private theorem bv_xor_self (x : BitVec 32) : x ^^^ x = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp

private theorem linear_zero {f : BitVec 32 → BitVec 32}
    (hf : ∀ x y, f (x ^^^ y) = f x ^^^ f y) : f 0#32 = 0#32 := by
  have h := hf 0#32 0#32
  have h0 : (0#32 : BitVec 32) ^^^ 0#32 = 0#32 := by decide
  rw [h0, bv_xor_self] at h
  exact h

/-- Build the low `n` bits of `x` as an XOR of standard basis vectors. -/
private def lowBits (x : BitVec 32) : Nat → BitVec 32
  | 0 => 0#32
  | n + 1 =>
    if x.getLsbD n then lowBits x n ^^^ (1#32 <<< n) else lowBits x n

private theorem lowBits_getLsbD (x : BitVec 32) (n i : Nat) (hi : i < 32) :
    (lowBits x n).getLsbD i = (decide (i < n) && x.getLsbD i) := by
  induction n with
  | zero =>
    simp [lowBits]
  | succ k ih =>
    simp only [lowBits]
    by_cases hxk : x.getLsbD k
    · simp only [hxk, ↓reduceIte, BitVec.getLsbD_xor, ih]
      have hshift : (1#32 <<< k).getLsbD i = decide (i = k) := by
        simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
        by_cases hki : i < k
        · have hne : i ≠ k := by omega
          simp [hki, hne]
        · by_cases heq : i = k
          · subst heq; simp
          · have hsub : i - k ≠ 0 := by omega
            have h1 : (1#32).getLsbD (i - k) = false := by
              rw [BitVec.getLsbD]
              simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.testBit,
                         Nat.shiftRight_eq_div_pow]
              have hge : 2 ≤ 2 ^ (i - k) := by
                have hpos : 1 ≤ i - k := by omega
                calc 2 = 2 ^ 1 := by decide
                  _ ≤ 2 ^ (i - k) := Nat.pow_le_pow_right (by omega) hpos
              have hdiv : 1 / 2 ^ (i - k) = 0 := Nat.div_eq_of_lt (by omega)
              simp [hdiv]
            simp [hki, heq, h1]
      rw [hshift]
      by_cases hilt : i < k
      · have hne : i ≠ k := by omega
        have hlt2 : i < k + 1 := by omega
        simp [hilt, hne, hlt2]
      · by_cases heq : i = k
        · subst heq
          have hlt2 : i < i + 1 := by omega
          simp [hilt, hlt2, hxk]
        · have hlt2 : ¬(i < k + 1) := by omega
          simp [hilt, heq, hlt2]
    · simp only [hxk, Bool.false_eq_true, ↓reduceIte, ih]
      by_cases hilt : i < k
      · have hlt2 : i < k + 1 := by omega
        simp [hilt, hlt2]
      · by_cases heq : i = k
        · subst heq
          have hlt2 : i < i + 1 := by omega
          simp [hilt, hlt2, hxk]
        · have hlt2 : ¬(i < k + 1) := by omega
          simp [hilt, hlt2]

private theorem lowBits_32_eq (x : BitVec 32) : lowBits x 32 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [lowBits_getLsbD x 32 i hi]
  simp [hi]

private theorem linear32_eq_lowBits {f g : BitVec 32 → BitVec 32}
    (hf : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (hg : ∀ x y, g (x ^^^ y) = g x ^^^ g y)
    (hbasis : ∀ i : Fin 32, f (1#32 <<< i.val) = g (1#32 <<< i.val))
    (x : BitVec 32) (n : Nat) (hn : n ≤ 32) :
    f (lowBits x n) = g (lowBits x n) := by
  induction n with
  | zero =>
    simp [lowBits, linear_zero hf, linear_zero hg]
  | succ k ih =>
    have hk : k < 32 := by omega
    simp only [lowBits]
    split
    · rw [hf, hg, ih (by omega), hbasis ⟨k, hk⟩]
    · exact ih (by omega)

/-- Universal extensionality for `𝔽₂`-linear maps on `BitVec 32`:
    agreement on the 32 standard basis vectors implies agreement on all `2³²` inputs. -/
theorem linear32_eq_of_basis {f g : BitVec 32 → BitVec 32}
    (hf : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (hg : ∀ x y, g (x ^^^ y) = g x ^^^ g y)
    (hbasis : ∀ i : Fin 32, f (1#32 <<< i.val) = g (1#32 <<< i.val)) :
    ∀ x : BitVec 32, f x = g x := by
  intro x
  rw [← lowBits_32_eq x]
  exact linear32_eq_lowBits hf hg hbasis x 32 (Nat.le_refl 32)

/-- Universal left-inverse theorem for `𝔽₂`-linear maps on `BitVec 32`. -/
theorem linear32_comp_id_of_basis {f g : BitVec 32 → BitVec 32}
    (hf : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (hg : ∀ x y, g (x ^^^ y) = g x ^^^ g y)
    (hbasis : ∀ i : Fin 32, g (f (1#32 <<< i.val)) = 1#32 <<< i.val) :
    ∀ x : BitVec 32, g (f x) = x := by
  have hcomp : ∀ x y, g (f (x ^^^ y)) = g (f x) ^^^ g (f y) := by
    intro x y; rw [hf, hg]
  exact linear32_eq_of_basis hcomp (fun _ _ => rfl) hbasis

/-- Decidable Boolean checker verifying agreement on all 32 standard basis vectors `1 <<< i`. -/
def checkBasis32 (f g : BitVec 32 → BitVec 32) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | n + 1 => (f (1#32 <<< n) == g (1#32 <<< n)) && go n
  go 32

private theorem checkBasis32_go_sound (f g : BitVec 32 → BitVec 32) :
    ∀ n : Nat, checkBasis32.go f g n = true → ∀ i : Nat, i < n → f (1#32 <<< i) = g (1#32 <<< i)
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    simp only [checkBasis32.go, Bool.and_eq_true, beq_iff_eq] at h
    by_cases heq : i = n
    · subst heq; exact h.1
    · exact checkBasis32_go_sound f g n h.2 i (by omega)

/-- Pure-kernel reflection wrapper: `rfl` on `checkBasis32 f g = true` certifies `∀ x : BitVec 32, f x = g x`. -/
theorem linear32_eq_of_checkBasis32 {f g : BitVec 32 → BitVec 32}
    (hf : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (hg : ∀ x y, g (x ^^^ y) = g x ^^^ g y)
    (hchk : checkBasis32 f g = true) :
    ∀ x : BitVec 32, f x = g x :=
  linear32_eq_of_basis hf hg (fun i => checkBasis32_go_sound f g 32 hchk i.val i.isLt)

/-- Pure-kernel reflection wrapper for universal left/right invertibility over `BitVec 32`. -/
theorem linear32_comp_id_of_checkBasis32 {f g : BitVec 32 → BitVec 32}
    (hf : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (hg : ∀ x y, g (x ^^^ y) = g x ^^^ g y)
    (hchk : checkBasis32 (fun x => g (f x)) id = true) :
    ∀ x : BitVec 32, g (f x) = x :=
  linear32_comp_id_of_basis hf hg (fun i => checkBasis32_go_sound (fun x => g (f x)) id 32 hchk i.val i.isLt)

end BtcQuantum
