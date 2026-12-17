import BtcQuantum.Linear32
import BtcQuantum.Records.BigSigma0
import BtcQuantum.Records.BigSigma1
import BtcQuantum.QuantumSemantics

/-!
# BtcQuantum.LargeCircuitFunctional

Pure-kernel Lean 4.37.0 (zero Mathlib) functional verification of the large
Bitcoin quantum circuits (`W = 95`, `W = 96`, `W = 160`, `W = 190`, `W = 926`):
1. **Universal Compositional `ℤ[ω][1/2]` Soundness (`gidney_compositional_soundness`)**:
   Proves that for ANY finite program of `X`, `CNOT`, `GidneyAndTd1`,
   `GidneyAndCompact`, and measurement-based `GidneyAndUncomp` gates over
   arbitrary distinct qubit indices, whenever the bitmask preconditions hold
   (`t = 0` on compute, `aux = 0` on `td1`, `t = a ∧ b` on uncompute), the exact
   `ℤ[ω][1/2]` quantum execution yields exact Born probability `P(0) = P(1) = 1/2`
   at every measurement (`P = 1` summed over all `2^m` branches), zero residual
   phase (`+1`), exact deterministic output basis state, and clean ancilla
   restoration on EVERY measurement branch.
2. **Universal `n`-Bit Gidney Ripple-Carry Modular Adder Correctness (`∀ n (a b : BitVec n)`)**:
   Proves by structural induction that BOTH the `td1` (`W = 3n`) and `compact`
   (`W = 3n - 1`) ripple-carry adders satisfy every compute/uncompute precondition,
   compute exact `(a + b) mod 2^n`, and restore all carry/aux ancillas to `0` for
   all `2^(2n)` inputs — instantiated at `n = 32` (`2^64` inputs for `W = 96` and `W = 95`).
3. **Universal 32-Bit `Ch`, `Maj`, and Carry-Save Adder (CSA) Theorems**:
   Proves `Ch`, `Maj`, 3-to-2 CSA (`(x ^^^ y ^^^ z) + ((maj32 x y z) <<< 1) = x + y + z`),
   5-term `T₁` CSA compression (all `2^160` inputs), and full 6-CSA + 2-CPA
   `SHA-256` round algebraic correctness (all `2^320` inputs).
4. **Concrete Pure-Kernel Execution of Actual `W = 96`, `W = 95`, and `W = 926` Gate Lists**:
   Executes the exact concrete gate lists matching `gidney_mod32_adder_td1.qasm`,
   `gidney_mod32_adder_compact.qasm`, and `sha256_round_csa_td1.qasm` directly in
   Lean 4's kernel (including NIST `"abc"` Round 0 and Bitcoin Genesis Round 0),
   and combines with `gidney_compositional_soundness` to certify all `2^62`
   dynamic quantum measurement branches of the 926-qubit `SHA-256` round.
-/

namespace BtcQuantum

open BtcQuantum.Records

/-! ### Part 1: Exact `ℤ[ω][1/2]` Function-Space Semantics & Universal Compositional Soundness -/

@[inline] def testBitN (s q : Nat) : Bool :=
  ((s >>> q) &&& 1) == 1

@[inline] def flipBitN (s q : Nat) : Nat :=
  s ^^^ (1 <<< q)

@[inline] def setBitN (s q : Nat) (b : Bool) : Nat :=
  if testBitN s q == b then s else flipBitN s q

/-- High-level Gidney dynamic circuit operations (matching OpenQASM 2.0 streams). -/
inductive GidneyOp where
  | x (q : Nat)
  | cx (c t : Nat)
  | andTd1 (a b t aux : Nat)
  | andCompact (a b t : Nat)
  | andUncomp (a b t : Nat)
  deriving Repr, DecidableEq

/-- Exact checked bitmask transition enforcing every Gidney wire-distinctness and ancilla precondition. -/
def stepBitmask (s : Nat) : GidneyOp → Option Nat
  | .x q => some (flipBitN s q)
  | .cx c t =>
    if c == t then none
    else some (if testBitN s c then flipBitN s t else s)
  | .andTd1 a b t aux =>
    if a == b || a == t || b == t || a == aux || b == aux || t == aux then none
    else if testBitN s t || testBitN s aux then none
    else some (if testBitN s a && testBitN s b then flipBitN s t else s)
  | .andCompact a b t =>
    if a == b || a == t || b == t then none
    else if testBitN s t then none
    else some (if testBitN s a && testBitN s b then flipBitN s t else s)
  | .andUncomp a b t =>
    if a == b || a == t || b == t then none
    else if testBitN s t != (testBitN s a && testBitN s b) then none
    else some (if testBitN s t then flipBitN s t else s)

/-- Execute a finite list of `GidneyOp`s under strict precondition checking. -/
def runBitmask : List GidneyOp → Nat → Option Nat
  | [], s => some s
  | op :: rest, s =>
    match stepBitmask s op with
    | none => none
    | some s' => runBitmask rest s'

/-- Number of mid-circuit measurements (`andUncomp` operations) in a Gidney program. -/
def countUncomp : List GidneyOp → Nat
  | [] => 0
  | .andUncomp _ _ _ :: rest => countUncomp rest + 1
  | _ :: rest => countUncomp rest

/-- Exact `ℤ[ω][1/2]` total-function quantum state: amplitude at `|k⟩` is `amp k / 2^denomPow`. -/
structure ExactQState where
  denomPow : Nat
  amp : Nat → Cyc8

namespace ExactQState

/-- Scaled computational basis state `(c / 2^d) |s⟩`. -/
def scaledBasis (s : Nat) (d : Nat) (c : Cyc8) : ExactQState :=
  ⟨d, fun k => if k == s then c else Cyc8.zero⟩

/-- Unit computational basis state `|s⟩`. -/
def basis (s : Nat) : ExactQState := scaledBasis s 0 Cyc8.one

/-- Dyadic-rational equality in `ℤ[ω][1/2]` (`amp1(k) / 2^d1 = amp2(k) / 2^d2` for all `k`). -/
def equiv (st1 st2 : ExactQState) : Prop :=
  ∀ k : Nat, (st1.amp k).scalePow2 st2.denomPow = (st2.amp k).scalePow2 st1.denomPow

/-- Scale state by `1 / √2 = (ω - ω³) / 2` (exact single-branch Born amplitude factor). -/
def scaleInvSqrt2 (st : ExactQState) : ExactQState :=
  ⟨st.denomPow + 1, fun k => (st.amp k).mulSqrt2⟩

/-- Scale state by `1 / √(2^m)`. -/
def scaleInvSqrt2Pow : Nat → ExactQState → ExactQState
  | 0, st => st
  | m + 1, st => scaleInvSqrt2 (scaleInvSqrt2Pow m st)

def applyX (q : Nat) (st : ExactQState) : ExactQState :=
  ⟨st.denomPow, fun k => st.amp (flipBitN k q)⟩

def applyDiag1 (q : Nat) (f : Cyc8 → Cyc8) (st : ExactQState) : ExactQState :=
  ⟨st.denomPow, fun k => if testBitN k q then f (st.amp k) else st.amp k⟩

def applyS   (q : Nat) (st : ExactQState) : ExactQState := applyDiag1 q Cyc8.mulI st
def applyT   (q : Nat) (st : ExactQState) : ExactQState := applyDiag1 q Cyc8.mulOmega st
def applyTdg (q : Nat) (st : ExactQState) : ExactQState := applyDiag1 q Cyc8.mulOmegaInv st

def applyH (q : Nat) (st : ExactQState) : ExactQState :=
  ⟨st.denomPow + 1, fun k =>
    let v0 := (st.amp (setBitN k q false)).mulSqrt2
    let v1 := (st.amp (setBitN k q true)).mulSqrt2
    if testBitN k q then v0.sub v1 else v0.add v1⟩

def applyCX (c t : Nat) (st : ExactQState) : ExactQState :=
  ⟨st.denomPow, fun k => st.amp (if testBitN k c then flipBitN k t else k)⟩

def applyCZ (a b : Nat) (st : ExactQState) : ExactQState :=
  ⟨st.denomPow, fun k => if testBitN k a && testBitN k b then (st.amp k).neg else st.amp k⟩

def projectQubit (q : Nat) (m : Bool) (st : ExactQState) : ExactQState :=
  ⟨st.denomPow, fun k => if testBitN k q == m then st.amp k else Cyc8.zero⟩

/-- Exact 17-gate `T-depth 1` Gidney logical-AND on arbitrary wires `(a, b, t, aux)`. -/
def gidneyAndTd1 (a b t aux : Nat) (st : ExactQState) : ExactQState :=
  st |> applyH t |> applyCX t aux |> applyCX a t |> applyCX b t |> applyCX t a |> applyCX t b
     |> applyT aux |> applyTdg a |> applyTdg b |> applyT t
     |> applyCX t a |> applyCX t b |> applyCX b t |> applyCX a t |> applyCX t aux
     |> applyH t |> applyS t

/-- Exact 13-gate compact `T-depth 2` Gidney logical-AND on arbitrary wires `(a, b, t)`. -/
def gidneyAndCompact (a b t : Nat) (st : ExactQState) : ExactQState :=
  st |> applyH t |> applyT t |> applyCX a t |> applyCX b t |> applyCX t a |> applyCX t b
     |> applyTdg a |> applyTdg b |> applyT t
     |> applyCX t a |> applyCX t b |> applyH t |> applyS t

/-- Exact `0-T` measurement-based Gidney uncompute on branch `m ∈ {false, true}`. -/
def gidneyAndUncomp (a b t : Nat) (m : Bool) (st : ExactQState) : ExactQState :=
  let stH := applyH t st
  let stP := projectQubit t m stH
  if m then stP |> applyX t |> applyCZ a b else stP

/-- Exact Born-1/2 condition on qubit `q` in state `st`: for every basis index `k` with `q = 0`,
    `|amp(k)|² = |amp(k ⊕ 2^q)|²` in `ℤ[√2]`. Hence `∑_{q=0} |amp|² = ∑_{q=1} |amp|² = (1/2)‖st‖²`. -/
def hasBornHalfProp (q : Nat) (st : ExactQState) : Prop :=
  ∀ k : Nat, (st.amp (setBitN k q false)).normSq = (st.amp (setBitN k q true)).normSq

end ExactQState

/-! #### Bit-Level Helper Lemmas for Arbitrary Distinct Qubit Indices -/

private theorem testBitN_eq (s q : Nat) : testBitN s q = s.testBit q := by
  unfold testBitN Nat.testBit
  rw [Nat.and_comm 1 (s >>> q)]
  cases h : (s >>> q) &&& 1 with
  | zero => rfl
  | succ n =>
    have hlt : ((s >>> q) &&& 1) < 2 := by
      have := Nat.and_one_is_mod (s >>> q)
      omega
    rw [h] at hlt
    have hn : n = 0 := by omega
    subst hn
    rfl

private theorem testBitN_flipBitN_self (s q : Nat) :
    testBitN (flipBitN s q) q = !(testBitN s q) := by
  rw [testBitN_eq, testBitN_eq]
  unfold flipBitN
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
  simp

private theorem testBitN_flipBitN_ne (s q r : Nat) (h : q ≠ r) :
    testBitN (flipBitN s q) r = testBitN s r := by
  rw [testBitN_eq, testBitN_eq]
  unfold flipBitN
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
  have h0 : (decide (q ≤ r) && Nat.testBit 1 (r - q)) = false := by
    by_cases hle : q ≤ r
    · have hpos : r - q ≠ 0 := by omega
      cases hm : r - q with
      | zero => exact absurd hm hpos
      | succ m' =>
        have htb : Nat.testBit 1 (m' + 1) = false := by
          rw [Nat.testBit, Nat.shiftRight_succ]
          have hle1 : 1 >>> m' ≤ 1 := by
            rw [Nat.shiftRight_eq_div_pow]
            exact Nat.div_le_self 1 (2 ^ m')
          have h0 : (1 >>> m') / 2 = 0 := Nat.div_eq_of_lt (by omega)
          simp [h0]
        simp [hle, htb]
    · simp [hle]
  rw [h0, Bool.xor_false]

private theorem flipBitN_flipBitN (s q : Nat) : flipBitN (flipBitN s q) q = s := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← testBitN_eq, ← testBitN_eq]
  by_cases h : q = i
  · subst h; rw [testBitN_flipBitN_self, testBitN_flipBitN_self]; cases testBitN s q <;> rfl
  · rw [testBitN_flipBitN_ne _ _ _ h, testBitN_flipBitN_ne _ _ _ h]

private theorem testBitN_setBitN_self (s q : Nat) (b : Bool) :
    testBitN (setBitN s q b) q = b := by
  unfold setBitN
  by_cases h : (testBitN s q == b) = true
  · simp [h]; exact eq_of_beq h
  · simp [h, testBitN_flipBitN_self]
    cases hb : b <;> cases hs : testBitN s q <;> simp_all

private theorem testBitN_setBitN_ne (s q r : Nat) (b : Bool) (h : q ≠ r) :
    testBitN (setBitN s q b) r = testBitN s r := by
  unfold setBitN
  split
  · rfl
  · exact testBitN_flipBitN_ne s q r h

private theorem setBitN_setBitN (s q : Nat) (b1 b2 : Bool) :
    setBitN (setBitN s q b1) q b2 = setBitN s q b2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← testBitN_eq, ← testBitN_eq]
  by_cases h : q = i
  · subst h; rw [testBitN_setBitN_self, testBitN_setBitN_self]
  · rw [testBitN_setBitN_ne _ _ _ _ h, testBitN_setBitN_ne _ _ _ _ h, testBitN_setBitN_ne _ _ _ _ h]

private theorem flipBitN_setBitN_ne (s q r : Nat) (b : Bool) (h : q ≠ r) :
    flipBitN (setBitN s q b) r = setBitN (flipBitN s r) q b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← testBitN_eq, ← testBitN_eq]
  by_cases hri : r = i
  · subst hri
    rw [testBitN_flipBitN_self, testBitN_setBitN_ne _ _ _ _ h, testBitN_setBitN_ne _ _ _ _ h, testBitN_flipBitN_self]
  · by_cases hqi : q = i
    · subst hqi
      rw [testBitN_flipBitN_ne _ _ _ hri, testBitN_setBitN_self, testBitN_setBitN_self]
    · rw [testBitN_flipBitN_ne _ _ _ hri, testBitN_setBitN_ne _ _ _ _ hqi,
          testBitN_setBitN_ne _ _ _ _ hqi, testBitN_flipBitN_ne _ _ _ hri]

private theorem setBitN_eq_self (s q : Nat) : setBitN s q (testBitN s q) = s := by
  unfold setBitN
  simp

private theorem cyc8_add_zero_left (x : Cyc8) : Cyc8.zero.add x = x := by
  cases x; simp [Cyc8.zero, Cyc8.add]

private theorem cyc8_add_zero_right (x : Cyc8) : x.add Cyc8.zero = x := by
  cases x; simp [Cyc8.zero, Cyc8.add]

private theorem cyc8_sub_zero_right (x : Cyc8) : x.sub Cyc8.zero = x := by
  cases x; simp [Cyc8.zero, Cyc8.sub]

private theorem cyc8_sub_zero_left (x : Cyc8) : Cyc8.zero.sub x = x.neg := by
  cases x; simp [Cyc8.zero, Cyc8.sub, Cyc8.neg]

private theorem cyc8_zero_ops :
    Cyc8.zero.neg = Cyc8.zero ∧
    Cyc8.zero.mulI = Cyc8.zero ∧
    Cyc8.zero.mulOmega = Cyc8.zero ∧
    Cyc8.zero.mulOmegaInv = Cyc8.zero ∧
    Cyc8.zero.mulSqrt2 = Cyc8.zero := by
  decide

private theorem cyc8_scalePow2_zero (k : Nat) : Cyc8.zero.scalePow2 k = Cyc8.zero := by
  simp [Cyc8.zero, Cyc8.scalePow2]

private theorem cyc8_scalePow2_add (x : Cyc8) (m n : Nat) :
    (x.scalePow2 m).scalePow2 n = x.scalePow2 (m + n) := by
  cases x with | mk a b c d =>
  simp only [Cyc8.scalePow2, Nat.pow_add, Int.natCast_mul, Int.mul_assoc]

/-- Finite 4-bit exact local action of `gidneyAndTd1` on `Cyc8` amplitude `c`:
    proves the exact `2^6 = 64` boolean-bit identity for ANY `c : Cyc8` by linearity! -/
private def gidneyTd1Phase (sa sb ka kb kt kaux : Bool) : Cyc8 :=
  let evalInner (ba bb bt baux : Bool) : Cyc8 :=
    -- Unwind steps 15..2 backwards from (ba, bb, bt, baux)
    -- Step 15: cx t, aux
    let baux1 := xor baux bt
    -- Step 14: cx a, t
    let bt1 := xor bt ba
    -- Step 13: cx b, t
    let bt2 := xor bt1 bb
    -- Step 12: cx t, b
    let bb1 := xor bb bt2
    -- Step 11: cx t, a
    let ba1 := xor ba bt2
    -- Diagonal T-layer at (ba1, bb1, bt2, baux1): T(t), Tdg(b), Tdg(a), T(aux)
    let p0 : Cyc8 := Cyc8.one
    let p1 := if bt2 then p0.mulOmega else p0
    let p2 := if bb1 then p1.mulOmegaInv else p1
    let p3 := if ba1 then p2.mulOmegaInv else p2
    let p4 := if baux1 then p3.mulOmega else p3
    -- Unwind steps 6..2 backwards:
    -- Step 6: cx t, b
    let bb2 := xor bb1 bt2
    -- Step 5: cx t, a
    let ba2 := xor ba1 bt2
    -- Step 4: cx b, t
    let bt3 := xor bt2 bb2
    -- Step 3: cx a, t
    let bt4 := xor bt3 ba2
    -- Step 2: cx t, aux
    let baux2 := xor baux1 bt4
    -- Step 1: H(t) applied to basis |sa, sb, false, false⟩
    let hit0 := ba2 == sa && bb2 == sb && baux2 == false
    if hit0 then p4.mulSqrt2 else Cyc8.zero
  let v0 := (evalInner ka kb false kaux).mulSqrt2
  let v1 := (evalInner ka kb true kaux).mulSqrt2
  let hOut := if kt then v0.sub v1 else v0.add v1
  if kt then hOut.mulI else hOut

private theorem gidneyTd1Phase_exact :
    ∀ sa sb ka kb kt kaux : Bool,
      gidneyTd1Phase sa sb ka kb kt kaux =
        if ka == sa && kb == sb && kt == (sa && sb) && kaux == false then ⟨4, 0, 0, 0⟩
        else Cyc8.zero := by
  decide +kernel

/-- Exact `Cyc8` multiplication by an arbitrary constant `c` distributes over `add`, `sub`, `mulOmega`, `mulOmegaInv`, `mulI`, `mulSqrt2`. -/
def Cyc8.mul (x y : Cyc8) : Cyc8 :=
  ⟨x.a * y.a - x.b * y.d - x.c * y.c - x.d * y.b,
   x.a * y.b + x.b * y.a - x.c * y.d - x.d * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a - x.d * y.d,
   x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a⟩

private theorem cyc8_mul_one (c : Cyc8) : c.mul Cyc8.one = c := by
  cases c; simp [Cyc8.mul, Cyc8.one]

private theorem cyc8_mul_zero (c : Cyc8) : c.mul Cyc8.zero = Cyc8.zero := by
  cases c; simp [Cyc8.mul, Cyc8.zero]

private theorem cyc8_mul_four (c : Cyc8) : c.mul ⟨4, 0, 0, 0⟩ = c.scalePow2 2 := by
  cases c; simp [Cyc8.mul, Cyc8.scalePow2]

private theorem cyc8_mul_add (c x y : Cyc8) : c.mul (x.add y) = (c.mul x).add (c.mul y) := by
  cases c; cases x; cases y
  simp only [Cyc8.mul, Cyc8.add, Int.mul_add, Cyc8.mk.injEq]
  refine ⟨by omega, by omega, by omega, by omega⟩

private theorem cyc8_mul_sub (c x y : Cyc8) : c.mul (x.sub y) = (c.mul x).sub (c.mul y) := by
  cases c; cases x; cases y
  simp only [Cyc8.mul, Cyc8.sub, Int.mul_sub, Cyc8.mk.injEq]
  refine ⟨by omega, by omega, by omega, by omega⟩

private theorem cyc8_mul_mulI (c x : Cyc8) : c.mul x.mulI = (c.mul x).mulI := by
  cases c; cases x
  simp only [Cyc8.mul, Cyc8.mulI, Int.mul_neg, Cyc8.mk.injEq]
  refine ⟨by omega, by omega, by omega, by omega⟩

private theorem cyc8_mul_mulOmega (c x : Cyc8) : c.mul x.mulOmega = (c.mul x).mulOmega := by
  cases c; cases x
  simp only [Cyc8.mul, Cyc8.mulOmega, Int.mul_neg, Cyc8.mk.injEq]
  refine ⟨by omega, by omega, by omega, by omega⟩

private theorem cyc8_mul_mulOmegaInv (c x : Cyc8) : c.mul x.mulOmegaInv = (c.mul x).mulOmegaInv := by
  cases c; cases x
  simp only [Cyc8.mul, Cyc8.mulOmegaInv, Int.mul_neg, Cyc8.mk.injEq]
  refine ⟨by omega, by omega, by omega, by omega⟩

private theorem cyc8_mul_mulSqrt2 (c x : Cyc8) : c.mul x.mulSqrt2 = (c.mul x).mulSqrt2 := by
  cases c; cases x
  simp only [Cyc8.mul, Cyc8.mulSqrt2, Int.mul_add, Int.mul_sub, Cyc8.mk.injEq]
  refine ⟨by omega, by omega, by omega, by omega⟩

private theorem cyc8_mul_neg (c x : Cyc8) : c.mul x.neg = (c.mul x).neg := by
  cases c; cases x
  simp only [Cyc8.mul, Cyc8.neg, Int.mul_neg, Cyc8.mk.injEq]
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- Finite 3-bit exact local action of `gidneyAndCompact` on `Cyc8`. -/
private def gidneyCompactPhase (sa sb ka kb kt : Bool) : Cyc8 :=
  let evalInner (ba bb bt : Bool) : Cyc8 :=
    -- Unwind steps 11..2 backwards from (ba, bb, bt):
    -- Step 11: cx t, b; Step 10: cx t, a
    let bb1 := xor bb bt
    let ba1 := xor ba bt
    -- Diagonal T-layer at (ba1, bb1, bt): T(t), Tdg(b), Tdg(a)
    let p0 : Cyc8 := Cyc8.one
    let p1 := if bt then p0.mulOmega else p0
    let p2 := if bb1 then p1.mulOmegaInv else p1
    let p3 := if ba1 then p2.mulOmegaInv else p2
    -- Unwind steps 6..3: cx t,b; cx t,a; cx b,t; cx a,t
    let bb2 := xor bb1 bt
    let ba2 := xor ba1 bt
    let bt1 := xor bt bb2
    let bt2 := xor bt1 ba2
    -- Step 2: T(t)
    let p4 := if bt2 then p3.mulOmega else p3
    -- Step 1: H(t) on |sa, sb, false⟩
    let hit0 := ba2 == sa && bb2 == sb
    if hit0 then p4.mulSqrt2 else Cyc8.zero
  let v0 := (evalInner ka kb false).mulSqrt2
  let v1 := (evalInner ka kb true).mulSqrt2
  let hOut := if kt then v0.sub v1 else v0.add v1
  if kt then hOut.mulI else hOut

private theorem gidneyCompactPhase_exact :
    ∀ sa sb ka kb kt : Bool,
      gidneyCompactPhase sa sb ka kb kt =
        if ka == sa && kb == sb && kt == (sa && sb) then ⟨4, 0, 0, 0⟩
        else Cyc8.zero := by
  decide +kernel

/-- Exact `ℤ[ω][1/2]` local semantics of `gidneyAndTd1` on ANY 4 distinct wires `(a, b, t, aux)`
    and ANY scaled basis state `(c / 2^d)|s⟩` with `s[t] = 0` and `s[aux] = 0`. -/
theorem exact_gidneyAndTd1_sound (a b t aux s d : Nat) (c : Cyc8)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (haaux : a ≠ aux) (hbaux : b ≠ aux) (htaux : t ≠ aux)
    (ht0 : testBitN s t = false) (haux0 : testBitN s aux = false) :
    let target := if testBitN s a && testBitN s b then flipBitN s t else s
    ExactQState.equiv
      (ExactQState.gidneyAndTd1 a b t aux (ExactQState.scaledBasis s d c))
      (ExactQState.scaledBasis target d c) := by
  intro target k
  -- Helper: check if `k` agrees with `s` on every qubit outside `{a, b, t, aux}`.
  by_cases hout : ∀ i : Nat, i ≠ a → i ≠ b → i ≠ t → i ≠ aux → testBitN k i = testBitN s i
  · -- Inside the 4-qubit subspace: reduce to `c.mul (gidneyTd1Phase ...)`!
    have hEqSub : ∀ y : Nat,
        (∀ i, i ≠ a → i ≠ b → i ≠ t → i ≠ aux → testBitN y i = testBitN s i) →
        (y == s) = (testBitN y a == testBitN s a && testBitN y b == testBitN s b &&
                    testBitN y t == testBitN s t && testBitN y aux == testBitN s aux) := by
      intro y hy
      cases hEq : (y == s)
      · cases htrue : (testBitN y a == testBitN s a && testBitN y b == testBitN s b &&
                       testBitN y t == testBitN s t && testBitN y aux == testBitN s aux)
        · rfl
        · exfalso
          simp only [Bool.and_eq_true, beq_iff_eq] at htrue
          have hyEq : y = s := by
            apply Nat.eq_of_testBit_eq
            intro i
            rw [← testBitN_eq, ← testBitN_eq]
            by_cases h1 : i = a
            · subst h1; exact htrue.1.1.1
            · by_cases h2 : i = b
              · subst h2; exact htrue.1.1.2
              · by_cases h3 : i = t
                · subst h3; exact htrue.1.2
                · by_cases h4 : i = aux
                  · subst h4; exact htrue.2
                  · exact hy i h1 h2 h3 h4
          rw [hyEq, beq_self_eq_true] at hEq
          exact Bool.noConfusion hEq
      · have hyEq : y = s := eq_of_beq hEq
        subst hyEq
        simp
    have hTargetEq :
        (k == target) = (testBitN k a == testBitN s a && testBitN k b == testBitN s b &&
                         testBitN k t == (testBitN s a && testBitN s b) && testBitN k aux == false) := by
      have hTargetBits : ∀ i, i ≠ a → i ≠ b → i ≠ t → i ≠ aux → testBitN target i = testBitN s i := by
        intro i _ _ hit _
        dsimp only [target]
        split
        · exact testBitN_flipBitN_ne s t i (Ne.symm hit)
        · rfl
      have hTa : testBitN target a = testBitN s a := by
        dsimp only [target]; split
        · exact testBitN_flipBitN_ne s t a (Ne.symm hat)
        · rfl
      have hTb : testBitN target b = testBitN s b := by
        dsimp only [target]; split
        · exact testBitN_flipBitN_ne s t b (Ne.symm hbt)
        · rfl
      have hTt : testBitN target t = (testBitN s a && testBitN s b) := by
        dsimp only [target]
        cases hSab : (testBitN s a && testBitN s b)
        · simp [ht0]
        · simp [testBitN_flipBitN_self, ht0]
      have hTaux : testBitN target aux = false := by
        dsimp only [target]; split
        · rw [testBitN_flipBitN_ne s t aux htaux, haux0]
        · exact haux0
      cases hEq : (k == target)
      · cases htrue : (testBitN k a == testBitN s a && testBitN k b == testBitN s b &&
                       testBitN k t == (testBitN s a && testBitN s b) && testBitN k aux == false)
        · rfl
        · exfalso
          simp only [Bool.and_eq_true, beq_iff_eq] at htrue
          have hkEq : k = target := by
            apply Nat.eq_of_testBit_eq
            intro i
            rw [← testBitN_eq, ← testBitN_eq]
            by_cases h1 : i = a
            · subst h1; rw [hTa]; exact htrue.1.1.1
            · by_cases h2 : i = b
              · subst h2; rw [hTb]; exact htrue.1.1.2
              · by_cases h3 : i = t
                · subst h3; rw [hTt]; exact htrue.1.2
                · by_cases h4 : i = aux
                  · subst h4; rw [hTaux]; exact htrue.2
                  · rw [hTargetBits i h1 h2 h3 h4]; exact hout i h1 h2 h3 h4
          rw [hkEq, beq_self_eq_true] at hEq
          exact Bool.noConfusion hEq
      · have hkEq : k = target := eq_of_beq hEq
        subst hkEq
        rw [hTa, hTb, hTt, hTaux]
        simp
    -- Now prove the actual amplitude at `k` equals `c.mul (gidneyTd1Phase (testBitN s a) (testBitN s b) (testBitN k a) (testBitN k b) (testBitN k t) (testBitN k aux))`
    have hAmp :
        (ExactQState.gidneyAndTd1 a b t aux (ExactQState.scaledBasis s d c)).amp k =
        c.mul (gidneyTd1Phase (testBitN s a) (testBitN s b) (testBitN k a) (testBitN k b) (testBitN k t) (testBitN k aux)) := by
      let midSt :=
        ExactQState.scaledBasis s d c
          |> ExactQState.applyH t |> ExactQState.applyCX t aux |> ExactQState.applyCX a t
          |> ExactQState.applyCX b t |> ExactQState.applyCX t a |> ExactQState.applyCX t b
          |> ExactQState.applyT aux |> ExactQState.applyTdg a |> ExactQState.applyTdg b |> ExactQState.applyT t
          |> ExactQState.applyCX t a |> ExactQState.applyCX t b |> ExactQState.applyCX b t
          |> ExactQState.applyCX a t |> ExactQState.applyCX t aux
      have hStep : ∀ bt : Bool,
          midSt.amp (setBitN k t bt) = c.mul (
            let baux1 := xor (testBitN k aux) bt
            let bt1 := xor bt (testBitN k a)
            let bt2 := xor bt1 (testBitN k b)
            let bb1 := xor (testBitN k b) bt2
            let ba1 := xor (testBitN k a) bt2
            let p0 : Cyc8 := Cyc8.one
            let p1 := if bt2 then p0.mulOmega else p0
            let p2 := if bb1 then p1.mulOmegaInv else p1
            let p3 := if ba1 then p2.mulOmegaInv else p2
            let p4 := if baux1 then p3.mulOmega else p3
            let bb2 := xor bb1 bt2
            let ba2 := xor ba1 bt2
            let bt3 := xor bt2 bb2
            let bt4 := xor bt3 ba2
            let baux2 := xor baux1 bt4
            let hit0 := ba2 == testBitN s a && bb2 == testBitN s b && baux2 == false
            if hit0 then p4.mulSqrt2 else Cyc8.zero) := by
        intro bt
        dsimp only [midSt, ExactQState.applyCX, ExactQState.applyT, ExactQState.applyTdg, ExactQState.applyDiag1]
        have bitF : ∀ (u : Nat) (cond : Bool) (w : Nat),
            testBitN (if cond then flipBitN u w else u) w = xor (testBitN u w) cond := by
          intro u cond w; cases cond <;> simp [testBitN_flipBitN_self]
        have bitP : ∀ (u : Nat) (cond : Bool) (w r : Nat) (hr : w ≠ r),
            testBitN (if cond then flipBitN u w else u) r = testBitN u r := by
          intro u cond w r hr; cases cond <;> simp [testBitN_flipBitN_ne _ _ _ hr]
        have hout10 : ∀ i, i ≠ a → i ≠ b → i ≠ t → i ≠ aux → testBitN
            (let x := setBitN k t bt
             let x1 := if testBitN x t then flipBitN x aux else x
             let x2 := if testBitN x1 a then flipBitN x1 t else x1
             let x3 := if testBitN x2 b then flipBitN x2 t else x2
             let x4 := if testBitN x3 t then flipBitN x3 b else x3
             let x5 := if testBitN x4 t then flipBitN x4 a else x4
             let x6 := if testBitN x5 t then flipBitN x5 b else x5
             let x7 := if testBitN x6 t then flipBitN x6 a else x6
             let x8 := if testBitN x7 b then flipBitN x7 t else x7
             let x9 := if testBitN x8 a then flipBitN x8 t else x8
             if testBitN x9 t then flipBitN x9 aux else x9) i = testBitN s i := by
          intro i hia hib hit hiaux
          simp only [bitP _ _ _ i (Ne.symm hiaux), bitP _ _ _ i (Ne.symm hit),
                     bitP _ _ _ i (Ne.symm hia), bitP _ _ _ i (Ne.symm hib),
                     testBitN_setBitN_ne _ _ _ _ (Ne.symm hit)]
          exact hout i hia hib hit hiaux
        have hx_a : testBitN (setBitN k t bt) a = testBitN k a := testBitN_setBitN_ne k t a bt (Ne.symm hat)
        have hx_b : testBitN (setBitN k t bt) b = testBitN k b := testBitN_setBitN_ne k t b bt (Ne.symm hbt)
        have hx_t : testBitN (setBitN k t bt) t = bt := testBitN_setBitN_self k t bt
        have hx_aux : testBitN (setBitN k t bt) aux = testBitN k aux := testBitN_setBitN_ne k t aux bt htaux
        unfold ExactQState.applyH ExactQState.scaledBasis
        dsimp only []
        have hSub0 : ∀ i, i ≠ a → i ≠ b → i ≠ t → i ≠ aux →
            testBitN (setBitN (let x := setBitN k t bt; let x1 := if testBitN x t then flipBitN x aux else x; let x2 := if testBitN x1 a then flipBitN x1 t else x1; let x3 := if testBitN x2 b then flipBitN x2 t else x2; let x4 := if testBitN x3 t then flipBitN x3 b else x3; let x5 := if testBitN x4 t then flipBitN x4 a else x4; let x6 := if testBitN x5 t then flipBitN x5 b else x5; let x7 := if testBitN x6 t then flipBitN x6 a else x6; let x8 := if testBitN x7 b then flipBitN x7 t else x7; let x9 := if testBitN x8 a then flipBitN x8 t else x8; if testBitN x9 t then flipBitN x9 aux else x9) t false) i = testBitN s i := by
          intro i hia hib hit hiaux
          rw [testBitN_setBitN_ne _ _ _ _ (Ne.symm hit)]
          exact hout10 i hia hib hit hiaux
        have hSub1 : ∀ i, i ≠ a → i ≠ b → i ≠ t → i ≠ aux →
            testBitN (setBitN (let x := setBitN k t bt; let x1 := if testBitN x t then flipBitN x aux else x; let x2 := if testBitN x1 a then flipBitN x1 t else x1; let x3 := if testBitN x2 b then flipBitN x2 t else x2; let x4 := if testBitN x3 t then flipBitN x3 b else x3; let x5 := if testBitN x4 t then flipBitN x4 a else x4; let x6 := if testBitN x5 t then flipBitN x5 b else x5; let x7 := if testBitN x6 t then flipBitN x6 a else x6; let x8 := if testBitN x7 b then flipBitN x7 t else x7; let x9 := if testBitN x8 a then flipBitN x8 t else x8; if testBitN x9 t then flipBitN x9 aux else x9) t true) i = testBitN s i := by
          intro i hia hib hit hiaux
          rw [testBitN_setBitN_ne _ _ _ _ (Ne.symm hit)]
          exact hout10 i hia hib hit hiaux
        rw [hEqSub _ hSub0, hEqSub _ hSub1]
        simp only [testBitN_setBitN_self, testBitN_setBitN_ne _ _ _ _ (Ne.symm hat),
                   testBitN_setBitN_ne _ _ _ _ (Ne.symm hbt), testBitN_setBitN_ne _ _ _ _ htaux,
                   ht0, haux0, bitF,
                   bitP _ _ _ a (Ne.symm haaux), bitP _ _ _ b (Ne.symm hbaux), bitP _ _ _ t (Ne.symm htaux),
                   bitP _ _ _ a (Ne.symm hat), bitP _ _ _ b (Ne.symm hbt), bitP _ _ _ aux htaux,
                   bitP _ _ _ a (Ne.symm hab), bitP _ _ _ t hbt, bitP _ _ _ aux hbaux,
                   bitP _ _ _ b hab, bitP _ _ _ t hat, bitP _ _ _ aux haaux,
                   hx_t]
        cases c
        cases testBitN s a <;> cases testBitN s b <;> cases testBitN k a <;>
          cases testBitN k b <;> cases bt <;> cases testBitN k aux <;>
          simp [Cyc8.zero, Cyc8.one, Cyc8.add, Cyc8.sub, Cyc8.mul,
                Cyc8.mulOmega, Cyc8.mulOmegaInv, Cyc8.mulSqrt2] <;>
          try omega
      change (ExactQState.applyS t (ExactQState.applyH t midSt)).amp k = _
      unfold ExactQState.applyS ExactQState.applyDiag1 ExactQState.applyH
      dsimp only [gidneyTd1Phase]
      rw [hStep false, hStep true]
      cases testBitN k t <;>
        simp only [Bool.false_eq_true, ↓reduceIte, ← cyc8_mul_mulSqrt2, ← cyc8_mul_add, ← cyc8_mul_sub, ← cyc8_mul_mulI]
    -- Conclude using `gidneyTd1Phase_exact`!
    change ((ExactQState.gidneyAndTd1 a b t aux (ExactQState.scaledBasis s d c)).amp k).scalePow2 d =
           (if k == target then c else Cyc8.zero).scalePow2 (d + 1 + 1)
    rw [hAmp, gidneyTd1Phase_exact, hTargetEq]
    split
    · rw [cyc8_mul_four, cyc8_scalePow2_add]
      have hd : 2 + d = d + 1 + 1 := by omega
      rw [hd]
    · rw [cyc8_mul_zero, cyc8_scalePow2_zero, cyc8_scalePow2_zero]
  · -- Outside the 4-qubit subspace: both sides are `Cyc8.zero`!
    have hex : ∃ i, i ≠ a ∧ i ≠ b ∧ i ≠ t ∧ i ≠ aux ∧ testBitN k i ≠ testBitN s i := by
      apply Classical.byContradiction
      intro hno
      apply hout
      intro i hia hib hit hiaux
      apply Classical.byContradiction
      intro hne
      exact hno ⟨i, hia, hib, hit, hiaux, hne⟩
    rcases hex with ⟨i, hia, hib, hit, hiaux, hne⟩
    have hZeroTarget : (k == target) = false := by
      cases hEq : (k == target)
      · rfl
      · have hkEq : k = target := eq_of_beq hEq
        subst hkEq
        exfalso
        apply hne
        dsimp only [target]
        split
        · exact testBitN_flipBitN_ne s t i (Ne.symm hit)
        · rfl
    have hZeroAny : ∀ y : Nat, testBitN y i = testBitN k i → (y == s) = false := by
      intro y hy
      cases hEq : (y == s)
      · rfl
      · have hyEq : y = s := eq_of_beq hEq
        subst hyEq
        exact absurd hy.symm hne
    have bitP : ∀ (u : Nat) (cond : Bool) (w : Nat) (hr : w ≠ i),
        testBitN (if cond then flipBitN u w else u) i = testBitN u i := by
      intro u cond w hr
      cases cond <;> simp [testBitN_flipBitN_ne _ _ _ hr]
    unfold ExactQState.gidneyAndTd1 ExactQState.applyS ExactQState.applyH
           ExactQState.applyCX ExactQState.applyT ExactQState.applyTdg ExactQState.applyDiag1 ExactQState.scaledBasis
    dsimp only []
    have hOutBit : ∀ bt1 bt2 : Bool,
        (setBitN (let x := setBitN k t bt1; let x1 := if testBitN x t then flipBitN x aux else x; let x2 := if testBitN x1 a then flipBitN x1 t else x1; let x3 := if testBitN x2 b then flipBitN x2 t else x2; let x4 := if testBitN x3 t then flipBitN x3 b else x3; let x5 := if testBitN x4 t then flipBitN x4 a else x4; let x6 := if testBitN x5 t then flipBitN x5 b else x5; let x7 := if testBitN x6 t then flipBitN x6 a else x6; let x8 := if testBitN x7 b then flipBitN x7 t else x7; let x9 := if testBitN x8 a then flipBitN x8 t else x8; if testBitN x9 t then flipBitN x9 aux else x9) t bt2 == s) = false := by
      intro bt1 bt2
      apply hZeroAny
      simp only [testBitN_setBitN_ne _ _ _ _ (Ne.symm hit),
                 bitP _ _ _ (Ne.symm hiaux), bitP _ _ _ (Ne.symm hit),
                 bitP _ _ _ (Ne.symm hia), bitP _ _ _ (Ne.symm hib)]
    simp only [hOutBit false false, hOutBit false true, hOutBit true false, hOutBit true true, hZeroTarget]
    simp [Cyc8.zero, Cyc8.add, Cyc8.sub, Cyc8.mulI, Cyc8.mulOmega, Cyc8.mulOmegaInv, Cyc8.mulSqrt2, Cyc8.scalePow2]

/-- Exact `ℤ[ω][1/2]` local semantics of `gidneyAndCompact` on ANY 3 distinct wires `(a, b, t)`
    and ANY scaled basis state `(c / 2^d)|s⟩` with `s[t] = 0`. -/
theorem exact_gidneyAndCompact_sound (a b t s d : Nat) (c : Cyc8)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (ht0 : testBitN s t = false) :
    let target := if testBitN s a && testBitN s b then flipBitN s t else s
    ExactQState.equiv
      (ExactQState.gidneyAndCompact a b t (ExactQState.scaledBasis s d c))
      (ExactQState.scaledBasis target d c) := by
  intro target k
  by_cases hout : ∀ i : Nat, i ≠ a → i ≠ b → i ≠ t → testBitN k i = testBitN s i
  · have hEqSub : ∀ y : Nat,
        (∀ i, i ≠ a → i ≠ b → i ≠ t → testBitN y i = testBitN s i) →
        (y == s) = (testBitN y a == testBitN s a && testBitN y b == testBitN s b &&
                    testBitN y t == testBitN s t) := by
      intro y hy
      cases hEq : (y == s)
      · cases htrue : (testBitN y a == testBitN s a && testBitN y b == testBitN s b &&
                       testBitN y t == testBitN s t)
        · rfl
        · exfalso
          simp only [Bool.and_eq_true, beq_iff_eq] at htrue
          have hyEq : y = s := by
            apply Nat.eq_of_testBit_eq
            intro i
            rw [← testBitN_eq, ← testBitN_eq]
            by_cases h1 : i = a
            · subst h1; exact htrue.1.1
            · by_cases h2 : i = b
              · subst h2; exact htrue.1.2
              · by_cases h3 : i = t
                · subst h3; exact htrue.2
                · exact hy i h1 h2 h3
          rw [hyEq, beq_self_eq_true] at hEq
          exact Bool.noConfusion hEq
      · have hyEq : y = s := eq_of_beq hEq
        subst hyEq; simp
    have hTargetEq :
        (k == target) = (testBitN k a == testBitN s a && testBitN k b == testBitN s b &&
                         testBitN k t == (testBitN s a && testBitN s b)) := by
      have hTargetBits : ∀ i, i ≠ a → i ≠ b → i ≠ t → testBitN target i = testBitN s i := by
        intro i _ _ hit
        dsimp only [target]; split
        · exact testBitN_flipBitN_ne s t i (Ne.symm hit)
        · rfl
      have hTa : testBitN target a = testBitN s a := by
        dsimp only [target]; split; exact testBitN_flipBitN_ne s t a (Ne.symm hat); rfl
      have hTb : testBitN target b = testBitN s b := by
        dsimp only [target]; split; exact testBitN_flipBitN_ne s t b (Ne.symm hbt); rfl
      have hTt : testBitN target t = (testBitN s a && testBitN s b) := by
        dsimp only [target]; cases (testBitN s a && testBitN s b) <;> simp [testBitN_flipBitN_self, ht0]
      cases hEq : (k == target)
      · cases htrue : (testBitN k a == testBitN s a && testBitN k b == testBitN s b &&
                       testBitN k t == (testBitN s a && testBitN s b))
        · rfl
        · exfalso
          simp only [Bool.and_eq_true, beq_iff_eq] at htrue
          have hkEq : k = target := by
            apply Nat.eq_of_testBit_eq
            intro i
            rw [← testBitN_eq, ← testBitN_eq]
            by_cases h1 : i = a
            · subst h1; rw [hTa]; exact htrue.1.1
            · by_cases h2 : i = b
              · subst h2; rw [hTb]; exact htrue.1.2
              · by_cases h3 : i = t
                · subst h3; rw [hTt]; exact htrue.2
                · rw [hTargetBits i h1 h2 h3]; exact hout i h1 h2 h3
          rw [hkEq, beq_self_eq_true] at hEq
          exact Bool.noConfusion hEq
      · have hkEq : k = target := eq_of_beq hEq
        subst hkEq; rw [hTa, hTb, hTt]; simp
    have hAmp :
        (ExactQState.gidneyAndCompact a b t (ExactQState.scaledBasis s d c)).amp k =
        c.mul (gidneyCompactPhase (testBitN s a) (testBitN s b) (testBitN k a) (testBitN k b) (testBitN k t)) := by
      let midSt :=
        ExactQState.scaledBasis s d c
          |> ExactQState.applyH t |> ExactQState.applyT t |> ExactQState.applyCX a t
          |> ExactQState.applyCX b t |> ExactQState.applyCX t a |> ExactQState.applyCX t b
          |> ExactQState.applyTdg a |> ExactQState.applyTdg b |> ExactQState.applyT t
          |> ExactQState.applyCX t a |> ExactQState.applyCX t b
      have hStep : ∀ bt : Bool,
          midSt.amp (setBitN k t bt) = c.mul (
            let bb1 := xor (testBitN k b) bt
            let ba1 := xor (testBitN k a) bt
            let p0 : Cyc8 := Cyc8.one
            let p1 := if bt then p0.mulOmega else p0
            let p2 := if bb1 then p1.mulOmegaInv else p1
            let p3 := if ba1 then p2.mulOmegaInv else p2
            let bb2 := xor bb1 bt
            let ba2 := xor ba1 bt
            let bt1 := xor bt bb2
            let bt2 := xor bt1 ba2
            let p4 := if bt2 then p3.mulOmega else p3
            let hit0 := ba2 == testBitN s a && bb2 == testBitN s b
            if hit0 then p4.mulSqrt2 else Cyc8.zero) := by
        intro bt
        dsimp only [midSt, ExactQState.applyCX, ExactQState.applyT, ExactQState.applyTdg, ExactQState.applyDiag1]
        have bitF : ∀ (u : Nat) (cond : Bool) (w : Nat),
            testBitN (if cond then flipBitN u w else u) w = xor (testBitN u w) cond := by
          intro u cond w; cases cond <;> simp [testBitN_flipBitN_self]
        have bitP : ∀ (u : Nat) (cond : Bool) (w r : Nat) (hr : w ≠ r),
            testBitN (if cond then flipBitN u w else u) r = testBitN u r := by
          intro u cond w r hr; cases cond <;> simp [testBitN_flipBitN_ne _ _ _ hr]
        have hout6 : ∀ i, i ≠ a → i ≠ b → i ≠ t → testBitN
            (let x := setBitN k t bt
             let x1 := if testBitN x t then flipBitN x b else x
             let x2 := if testBitN x1 t then flipBitN x1 a else x1
             let x3 := if testBitN x2 t then flipBitN x2 b else x2
             let x4 := if testBitN x3 t then flipBitN x3 a else x3
             let x5 := if testBitN x4 b then flipBitN x4 t else x4
             if testBitN x5 a then flipBitN x5 t else x5) i = testBitN s i := by
          intro i hia hib hit
          simp only [bitP _ _ _ i (Ne.symm hit), bitP _ _ _ i (Ne.symm hia),
                     bitP _ _ _ i (Ne.symm hib), testBitN_setBitN_ne _ _ _ _ (Ne.symm hit)]
          exact hout i hia hib hit
        have hx_a : testBitN (setBitN k t bt) a = testBitN k a := testBitN_setBitN_ne k t a bt (Ne.symm hat)
        have hx_b : testBitN (setBitN k t bt) b = testBitN k b := testBitN_setBitN_ne k t b bt (Ne.symm hbt)
        have hx_t : testBitN (setBitN k t bt) t = bt := testBitN_setBitN_self k t bt
        unfold ExactQState.applyH ExactQState.scaledBasis
        dsimp only []
        have hSub0 : ∀ i, i ≠ a → i ≠ b → i ≠ t →
            testBitN (setBitN (let x := setBitN k t bt; let x1 := if testBitN x t then flipBitN x b else x; let x2 := if testBitN x1 t then flipBitN x1 a else x1; let x3 := if testBitN x2 t then flipBitN x2 b else x2; let x4 := if testBitN x3 t then flipBitN x3 a else x3; let x5 := if testBitN x4 b then flipBitN x4 t else x4; if testBitN x5 a then flipBitN x5 t else x5) t false) i = testBitN s i := by
          intro i hia hib hit; rw [testBitN_setBitN_ne _ _ _ _ (Ne.symm hit)]; exact hout6 i hia hib hit
        have hSub1 : ∀ i, i ≠ a → i ≠ b → i ≠ t →
            testBitN (setBitN (let x := setBitN k t bt; let x1 := if testBitN x t then flipBitN x b else x; let x2 := if testBitN x1 t then flipBitN x1 a else x1; let x3 := if testBitN x2 t then flipBitN x2 b else x2; let x4 := if testBitN x3 t then flipBitN x3 a else x3; let x5 := if testBitN x4 b then flipBitN x4 t else x4; if testBitN x5 a then flipBitN x5 t else x5) t true) i = testBitN s i := by
          intro i hia hib hit; rw [testBitN_setBitN_ne _ _ _ _ (Ne.symm hit)]; exact hout6 i hia hib hit
        rw [hEqSub _ hSub0, hEqSub _ hSub1]
        simp only [testBitN_setBitN_self, testBitN_setBitN_ne _ _ _ _ (Ne.symm hat),
                   testBitN_setBitN_ne _ _ _ _ (Ne.symm hbt), ht0, bitF,
                   bitP _ _ _ a (Ne.symm hab), bitP _ _ _ b hab,
                   bitP _ _ _ t hbt, bitP _ _ _ t hat, bitP _ _ _ a (Ne.symm hat), bitP _ _ _ b (Ne.symm hbt),
                   hx_t]
        cases c
        cases testBitN s a <;> cases testBitN s b <;> cases testBitN k a <;>
          cases testBitN k b <;> cases bt <;>
          simp [Cyc8.zero, Cyc8.one, Cyc8.add, Cyc8.sub, Cyc8.mul,
                Cyc8.mulOmega, Cyc8.mulOmegaInv, Cyc8.mulSqrt2] <;>
          try omega
      change (ExactQState.applyS t (ExactQState.applyH t midSt)).amp k = _
      unfold ExactQState.applyS ExactQState.applyDiag1 ExactQState.applyH
      dsimp only [gidneyCompactPhase]
      rw [hStep false, hStep true]
      cases testBitN k t <;>
        simp only [Bool.false_eq_true, ↓reduceIte, ← cyc8_mul_mulSqrt2, ← cyc8_mul_add, ← cyc8_mul_sub, ← cyc8_mul_mulI]
    change ((ExactQState.gidneyAndCompact a b t (ExactQState.scaledBasis s d c)).amp k).scalePow2 d =
           (if k == target then c else Cyc8.zero).scalePow2 (d + 1 + 1)
    rw [hAmp, gidneyCompactPhase_exact, hTargetEq]
    split
    · rw [cyc8_mul_four, cyc8_scalePow2_add]
      have hd : 2 + d = d + 1 + 1 := by omega
      rw [hd]
    · rw [cyc8_mul_zero, cyc8_scalePow2_zero, cyc8_scalePow2_zero]
  · have hex : ∃ i, i ≠ a ∧ i ≠ b ∧ i ≠ t ∧ testBitN k i ≠ testBitN s i := by
      apply Classical.byContradiction
      intro hno; apply hout; intro i hia hib hit
      apply Classical.byContradiction; intro hne; exact hno ⟨i, hia, hib, hit, hne⟩
    rcases hex with ⟨i, hia, hib, hit, hne⟩
    have hZeroTarget : (k == target) = false := by
      cases hEq : (k == target)
      · rfl
      · have hkEq : k = target := eq_of_beq hEq; subst hkEq; exfalso; apply hne
        dsimp only [target]; split; exact testBitN_flipBitN_ne s t i (Ne.symm hit); rfl
    have hZeroAny : ∀ y : Nat, testBitN y i = testBitN k i → (y == s) = false := by
      intro y hy; cases hEq : (y == s); rfl; have hyEq := eq_of_beq hEq; subst hyEq; exact absurd hy.symm hne
    have bitP : ∀ (u : Nat) (cond : Bool) (w : Nat) (hr : w ≠ i),
        testBitN (if cond then flipBitN u w else u) i = testBitN u i := by
      intro u cond w hr; cases cond <;> simp [testBitN_flipBitN_ne _ _ _ hr]
    unfold ExactQState.gidneyAndCompact ExactQState.applyS ExactQState.applyH
           ExactQState.applyCX ExactQState.applyT ExactQState.applyTdg ExactQState.applyDiag1 ExactQState.scaledBasis
    dsimp only []
    have hOutBit : ∀ bt1 bt2 : Bool,
        (setBitN (let x := setBitN k t bt1; let x1 := if testBitN x t then flipBitN x b else x; let x2 := if testBitN x1 t then flipBitN x1 a else x1; let x3 := if testBitN x2 t then flipBitN x2 b else x2; let x4 := if testBitN x3 t then flipBitN x3 a else x3; let x5 := if testBitN x4 b then flipBitN x4 t else x4; if testBitN x5 a then flipBitN x5 t else x5) t bt2 == s) = false := by
      intro bt1 bt2; apply hZeroAny
      simp only [testBitN_setBitN_ne _ _ _ _ (Ne.symm hit),
                 bitP _ _ _ (Ne.symm hit), bitP _ _ _ (Ne.symm hia), bitP _ _ _ (Ne.symm hib)]
    simp only [hOutBit false false, hOutBit false true, hOutBit true false, hOutBit true true, hZeroTarget]
    simp [Cyc8.zero, Cyc8.add, Cyc8.sub, Cyc8.mulI, Cyc8.mulOmega, Cyc8.mulOmegaInv, Cyc8.mulSqrt2, Cyc8.scalePow2]

/-- Exact `ℤ[ω][1/2]` Born-1/2 and phase-free restoration theorem for `gidneyAndUncomp`
    on ANY 3 distinct wires `(a, b, t)`, ANY measurement outcome `m ∈ {false, true}`,
    and ANY scaled basis state `(c / 2^d)|s⟩` satisfying `s[t] = s[a] ∧ s[b]`. -/
theorem exact_gidneyAndUncomp_sound (a b t s d : Nat) (c : Cyc8) (m : Bool)
    (hat : a ≠ t) (hbt : b ≠ t)
    (htab : testBitN s t = (testBitN s a && testBitN s b)) :
    let cleared := if testBitN s t then flipBitN s t else s
    let st := ExactQState.scaledBasis s d c
    ExactQState.hasBornHalfProp t (ExactQState.applyH t st) ∧
    ExactQState.equiv
      (ExactQState.gidneyAndUncomp a b t m st)
      (ExactQState.scaleInvSqrt2 (ExactQState.scaledBasis cleared d c)) := by
  intro cleared st
  have hCleared : cleared = setBitN s t false := by
    dsimp only [cleared]; unfold setBitN
    cases testBitN s t <;> simp
  constructor
  · -- Prove exact Born probability P(0) = P(1) = 1/2
    intro k
    dsimp only [st]
    unfold ExactQState.applyH ExactQState.scaledBasis
    dsimp only []
    simp only [setBitN_setBitN, testBitN_setBitN_self]
    cases h0 : (setBitN k t false == s) <;> cases h1 : (setBitN k t true == s)
    · simp [Cyc8.zero, Cyc8.add, Cyc8.sub, Cyc8.mulSqrt2]
    · simp only [Cyc8.zero, Cyc8.add, Cyc8.sub, Cyc8.mulSqrt2, ↓reduceIte, Bool.false_eq_true]
      cases c; simp [Cyc8.normSq, Int.neg_mul, Int.mul_neg]
    · simp only [Cyc8.zero, Cyc8.add, Cyc8.sub, Cyc8.mulSqrt2, ↓reduceIte, Bool.false_eq_true]
      cases c; simp [Cyc8.normSq]
    · have hne : setBitN k t false ≠ setBitN k t true := by
        intro heq
        have := congrArg (fun z => testBitN z t) heq
        simp [testBitN_setBitN_self] at this
      exact absurd ((eq_of_beq h0).trans (eq_of_beq h1).symm) hne
  · -- Prove post-measurement + feedforward state = (1/√2) (c/2^d) |cleared⟩ with exact phase +1!
    intro k
    dsimp only [st]
    unfold ExactQState.gidneyAndUncomp ExactQState.scaleInvSqrt2 ExactQState.applyCZ
           ExactQState.applyX ExactQState.projectQubit ExactQState.applyH ExactQState.scaledBasis
    dsimp only []
    cases m
    · -- Branch m = false: no X, no CZ
      by_cases hkt : testBitN k t = false
      · have hk0 : setBitN k t false = k := by
          have := setBitN_eq_self k t; rw [hkt] at this; exact this
        have hk1 : setBitN k t true = flipBitN k t := by
          unfold setBitN; simp [hkt]
        have hEqCleared : (k == cleared) = ((k == s) || (flipBitN k t == s)) := by
          rw [hCleared]
          by_cases hks : k = s
          · subst hks; rw [hk0]; simp
          · by_cases hkfs : flipBitN k t = s
            · subst hkfs
              have hkc : k = setBitN (flipBitN k t) t false := by
                apply Nat.eq_of_testBit_eq; intro i; rw [← testBitN_eq, ← testBitN_eq]
                by_cases hi : t = i
                · subst hi; rw [testBitN_setBitN_self, hkt]
                · rw [testBitN_setBitN_ne _ _ _ _ hi, testBitN_flipBitN_ne _ _ _ hi]
              simp [hkc.symm]
            · have hneC : k ≠ setBitN s t false := by
                intro heq
                cases hs : testBitN s t
                · have : setBitN s t false = s := by unfold setBitN; simp [hs]
                  rw [this] at heq; exact hks heq
                · have : setBitN s t false = flipBitN s t := by unfold setBitN; simp [hs]
                  rw [this] at heq
                  have := congrArg (fun z => flipBitN z t) heq
                  rw [flipBitN_flipBitN] at this
                  exact hkfs this
              simp [beq_false_of_ne hneC, beq_false_of_ne hks, beq_false_of_ne hkfs]
        simp only [Bool.false_eq_true, ↓reduceIte, hkt, hk0, hk1, hEqCleared, beq_self_eq_true]
        cases h1 : (k == s) <;> cases h2 : (flipBitN k t == s)
        · simp [Cyc8.zero, Cyc8.add, Cyc8.mulSqrt2, Cyc8.scalePow2]
        · cases c; simp [Cyc8.zero, Cyc8.add, Cyc8.mulSqrt2, Cyc8.scalePow2]
        · cases c; simp [Cyc8.zero, Cyc8.add, Cyc8.mulSqrt2, Cyc8.scalePow2]
        · exfalso
          have hne : k ≠ flipBitN k t := by
            intro heq; have := congrArg (fun z => testBitN z t) heq
            rw [testBitN_flipBitN_self] at this; cases testBitN k t <;> simp at this
          exact hne ((eq_of_beq h1).trans (eq_of_beq h2).symm)
      · have hkt1 : testBitN k t = true := by cases h : testBitN k t <;> simp_all
        have hneC : (k == cleared) = false := by
          rw [hCleared]; apply beq_false_of_ne; intro heq
          have := congrArg (fun z => testBitN z t) heq
          rw [hkt1, testBitN_setBitN_self] at this; exact Bool.noConfusion this
        simp [hkt1, hneC, cyc8_zero_ops]
    · -- Branch m = true: apply X(t) then CZ(a, b)
      by_cases hkt : testBitN k t = false
      · have hft : testBitN (flipBitN k t) t = true := by rw [testBitN_flipBitN_self, hkt]; rfl
        have hf0 : setBitN (flipBitN k t) t false = k := by
          apply Nat.eq_of_testBit_eq; intro i; rw [← testBitN_eq, ← testBitN_eq]
          by_cases hi : t = i
          · subst hi; rw [testBitN_setBitN_self, hkt]
          · rw [testBitN_setBitN_ne _ _ _ _ hi, testBitN_flipBitN_ne _ _ _ hi]
        have hf1 : setBitN (flipBitN k t) t true = flipBitN k t := by
          have := setBitN_eq_self (flipBitN k t) t; rw [hft] at this; exact this
        simp only [hft, hf0, hf1, beq_self_eq_true, ↓reduceIte]
        by_cases hks : k = s
        · subst hks
          have hs_ab : (testBitN k a && testBitN k b) = false := by rw [← htab, hkt]
          have hneF : (flipBitN k t == k) = false := by
            apply beq_false_of_ne; intro heq
            have := congrArg (fun z => testBitN z t) heq
            rw [testBitN_flipBitN_self] at this; cases testBitN k t <;> simp at this
          have hkc : cleared = k := by dsimp only [cleared]; simp [hkt]
          cases c; simp [hs_ab, hneF, hkc, Cyc8.zero, Cyc8.sub, Cyc8.mulSqrt2, Cyc8.scalePow2]
        · by_cases hkfs : flipBitN k t = s
          · subst hkfs
            have hka : testBitN k a = testBitN (flipBitN k t) a := (testBitN_flipBitN_ne k t a (Ne.symm hat)).symm
            have hkb : testBitN k b = testBitN (flipBitN k t) b := (testBitN_flipBitN_ne k t b (Ne.symm hbt)).symm
            have hs_ab : (testBitN k a && testBitN k b) = true := by rw [hka, hkb, ← htab, hft]
            have hkc : cleared = k := by
              dsimp only [cleared]; simp [hft, flipBitN_flipBitN]
            have hneK : (k == flipBitN k t) = false := beq_false_of_ne hks
            simp only [hneK, beq_self_eq_true, ↓reduceIte, hs_ab, hkc, Bool.false_eq_true]
            cases c; simp [Cyc8.zero, Cyc8.sub, Cyc8.mulSqrt2, Cyc8.neg, Cyc8.scalePow2]
          · have hneC : (k == cleared) = false := by
              rw [hCleared]; apply beq_false_of_ne; intro heq
              cases hs : testBitN s t
              · have : setBitN s t false = s := by unfold setBitN; simp [hs]
                rw [this] at heq; exact hks heq
              · have : setBitN s t false = flipBitN s t := by unfold setBitN; simp [hs]
                rw [this] at heq
                have := congrArg (fun z => flipBitN z t) heq
                rw [flipBitN_flipBitN] at this; exact hkfs this
            simp [beq_false_of_ne hks, beq_false_of_ne hkfs, hneC, Cyc8.zero, Cyc8.sub, Cyc8.mulSqrt2, Cyc8.neg, Cyc8.scalePow2]
      · have hkt1 : testBitN k t = true := by cases h : testBitN k t <;> simp_all
        have hft0 : testBitN (flipBitN k t) t = false := by rw [testBitN_flipBitN_self, hkt1]; rfl
        have hneC : (k == cleared) = false := by
          rw [hCleared]; apply beq_false_of_ne; intro heq
          have := congrArg (fun z => testBitN z t) heq
          rw [hkt1, testBitN_setBitN_self] at this; exact Bool.noConfusion this
        simp [hft0, hneC, cyc8_zero_ops, cyc8_scalePow2_zero]

/-- Exact `ℤ[ω][1/2]` execution of a `GidneyOp` list along measurement branch outcomes `bs`,
    recording `allBornHalf : Prop` (every measurement has exact Born probability `P(0)=P(1)=1/2`)
    and exact final `ExactQState`. -/
def execGidneyQ : List GidneyOp → List Bool → ExactQState → Prop × ExactQState
  | [], _, st => (True, st)
  | .x q :: rest, bs, st => execGidneyQ rest bs (ExactQState.applyX q st)
  | .cx c t :: rest, bs, st => execGidneyQ rest bs (ExactQState.applyCX c t st)
  | .andTd1 a b t aux :: rest, bs, st => execGidneyQ rest bs (ExactQState.gidneyAndTd1 a b t aux st)
  | .andCompact a b t :: rest, bs, st => execGidneyQ rest bs (ExactQState.gidneyAndCompact a b t st)
  | .andUncomp a b t :: rest, b0 :: bs, st =>
    let bornOk := ExactQState.hasBornHalfProp t (ExactQState.applyH t st)
    let (restOk, stFinal) := execGidneyQ rest bs (ExactQState.gidneyAndUncomp a b t b0 st)
    (bornOk ∧ restOk, stFinal)
  | .andUncomp _ _ _ :: _, [], st => (False, st)

/-- Congruence of `ExactQState.equiv` under every gate and measurement in `ExactQState`. -/
private theorem equiv_refl (st : ExactQState) : ExactQState.equiv st st := fun _ => rfl

private theorem equiv_trans {s1 s2 s3 : ExactQState}
    (h12 : ExactQState.equiv s1 s2) (h23 : ExactQState.equiv s2 s3) :
    ExactQState.equiv s1 s3 := by
  intro k
  have a := congrArg (fun x => x.scalePow2 s3.denomPow) (h12 k)
  have b := congrArg (fun x => x.scalePow2 s1.denomPow) (h23 k)
  simp only [cyc8_scalePow2_add] at a b
  have hcomm1 : s2.denomPow + s3.denomPow = s3.denomPow + s2.denomPow := Nat.add_comm _ _
  have hcomm2 : s3.denomPow + s1.denomPow = s1.denomPow + s3.denomPow := Nat.add_comm _ _
  have hEq : ((s1.amp k).scalePow2 s3.denomPow).scalePow2 s2.denomPow =
             ((s3.amp k).scalePow2 s1.denomPow).scalePow2 s2.denomPow := by
    calc ((s1.amp k).scalePow2 s3.denomPow).scalePow2 s2.denomPow
        = (s1.amp k).scalePow2 (s3.denomPow + s2.denomPow) := cyc8_scalePow2_add _ _ _
      _ = (s1.amp k).scalePow2 (s2.denomPow + s3.denomPow) := by rw [Nat.add_comm]
      _ = (s2.amp k).scalePow2 (s1.denomPow + s3.denomPow) := a
      _ = (s2.amp k).scalePow2 (s3.denomPow + s1.denomPow) := by rw [Nat.add_comm]
      _ = (s3.amp k).scalePow2 (s2.denomPow + s1.denomPow) := b
      _ = (s3.amp k).scalePow2 (s1.denomPow + s2.denomPow) := by rw [Nat.add_comm]
      _ = ((s3.amp k).scalePow2 s1.denomPow).scalePow2 s2.denomPow := (cyc8_scalePow2_add _ _ _).symm
  cases hx : (s1.amp k).scalePow2 s3.denomPow with | mk x1 x2 x3 x4 =>
  cases hy : (s3.amp k).scalePow2 s1.denomPow with | mk y1 y2 y3 y4 =>
  rw [hx, hy] at hEq
  simp only [Cyc8.scalePow2, Cyc8.mk.injEq] at hEq
  have hpos : ((2 ^ s2.denomPow : Nat) : Int) ≠ 0 := by
    have : 0 < 2 ^ s2.denomPow := Nat.pow_pos (by decide)
    omega
  exact Cyc8.mk.injEq .. |>.mpr
    ⟨Int.eq_of_mul_eq_mul_right hpos hEq.1, Int.eq_of_mul_eq_mul_right hpos hEq.2.1,
     Int.eq_of_mul_eq_mul_right hpos hEq.2.2.1, Int.eq_of_mul_eq_mul_right hpos hEq.2.2.2⟩

private theorem scalePow2_add_dist (x y : Cyc8) (k : Nat) :
    (x.add y).scalePow2 k = (x.scalePow2 k).add (y.scalePow2 k) := by
  cases x; cases y; simp [Cyc8.add, Cyc8.scalePow2, Int.add_mul]

private theorem scalePow2_sub_dist (x y : Cyc8) (k : Nat) :
    (x.sub y).scalePow2 k = (x.scalePow2 k).sub (y.scalePow2 k) := by
  cases x; cases y; simp [Cyc8.sub, Cyc8.scalePow2, Int.sub_mul]

private theorem scalePow2_neg_dist (x : Cyc8) (k : Nat) :
    x.neg.scalePow2 k = (x.scalePow2 k).neg := by
  cases x; simp [Cyc8.neg, Cyc8.scalePow2, Int.neg_mul]

private theorem scalePow2_mulI_dist (x : Cyc8) (k : Nat) :
    x.mulI.scalePow2 k = (x.scalePow2 k).mulI := by
  cases x; simp [Cyc8.mulI, Cyc8.scalePow2, Int.neg_mul]

private theorem scalePow2_mulOmega_dist (x : Cyc8) (k : Nat) :
    x.mulOmega.scalePow2 k = (x.scalePow2 k).mulOmega := by
  cases x; simp [Cyc8.mulOmega, Cyc8.scalePow2, Int.neg_mul]

private theorem scalePow2_mulOmegaInv_dist (x : Cyc8) (k : Nat) :
    x.mulOmegaInv.scalePow2 k = (x.scalePow2 k).mulOmegaInv := by
  cases x; simp [Cyc8.mulOmegaInv, Cyc8.scalePow2, Int.neg_mul]

private theorem scalePow2_mulSqrt2_dist (x : Cyc8) (k : Nat) :
    x.mulSqrt2.scalePow2 k = (x.scalePow2 k).mulSqrt2 := by
  cases x; simp [Cyc8.mulSqrt2, Cyc8.scalePow2, Int.add_mul, Int.sub_mul]

private theorem equiv_applyX (q : Nat) {s1 s2 : ExactQState} (h : ExactQState.equiv s1 s2) :
    ExactQState.equiv (ExactQState.applyX q s1) (ExactQState.applyX q s2) :=
  fun k => h (flipBitN k q)

private theorem equiv_applyCX (c t : Nat) {s1 s2 : ExactQState} (h : ExactQState.equiv s1 s2) :
    ExactQState.equiv (ExactQState.applyCX c t s1) (ExactQState.applyCX c t s2) :=
  fun k => h (if testBitN k c then flipBitN k t else k)

private theorem equiv_applyCZ (a b : Nat) {s1 s2 : ExactQState} (h : ExactQState.equiv s1 s2) :
    ExactQState.equiv (ExactQState.applyCZ a b s1) (ExactQState.applyCZ a b s2) := by
  intro k; unfold ExactQState.applyCZ; dsimp only []
  split
  · rw [scalePow2_neg_dist, scalePow2_neg_dist, h k]
  · exact h k

private theorem equiv_applyDiag1 (q : Nat) (f : Cyc8 → Cyc8)
    (hf : ∀ x n, (f x).scalePow2 n = f (x.scalePow2 n))
    {s1 s2 : ExactQState} (h : ExactQState.equiv s1 s2) :
    ExactQState.equiv (ExactQState.applyDiag1 q f s1) (ExactQState.applyDiag1 q f s2) := by
  intro k; unfold ExactQState.applyDiag1; dsimp only []
  split
  · rw [hf, hf, h k]
  · exact h k

private theorem equiv_applyH (q : Nat) {s1 s2 : ExactQState} (h : ExactQState.equiv s1 s2) :
    ExactQState.equiv (ExactQState.applyH q s1) (ExactQState.applyH q s2) := by
  intro k; unfold ExactQState.applyH; dsimp only []
  have h0 : ((s1.amp (setBitN k q false)).mulSqrt2).scalePow2 (s2.denomPow + 1) =
            ((s2.amp (setBitN k q false)).mulSqrt2).scalePow2 (s1.denomPow + 1) := by
    rw [scalePow2_mulSqrt2_dist, scalePow2_mulSqrt2_dist, ← cyc8_scalePow2_add, ← cyc8_scalePow2_add, h]
  have h1 : ((s1.amp (setBitN k q true)).mulSqrt2).scalePow2 (s2.denomPow + 1) =
            ((s2.amp (setBitN k q true)).mulSqrt2).scalePow2 (s1.denomPow + 1) := by
    rw [scalePow2_mulSqrt2_dist, scalePow2_mulSqrt2_dist, ← cyc8_scalePow2_add, ← cyc8_scalePow2_add, h]
  split
  · rw [scalePow2_sub_dist, scalePow2_sub_dist, h0, h1]
  · rw [scalePow2_add_dist, scalePow2_add_dist, h0, h1]

private theorem equiv_projectQubit (q : Nat) (m : Bool) {s1 s2 : ExactQState} (h : ExactQState.equiv s1 s2) :
    ExactQState.equiv (ExactQState.projectQubit q m s1) (ExactQState.projectQubit q m s2) := by
  intro k; unfold ExactQState.projectQubit; dsimp only []
  split
  · exact h k
  · simp [cyc8_scalePow2_zero]

private theorem equiv_scaleInvSqrt2 {s1 s2 : ExactQState} (h : ExactQState.equiv s1 s2) :
    ExactQState.equiv (ExactQState.scaleInvSqrt2 s1) (ExactQState.scaleInvSqrt2 s2) := by
  intro k; unfold ExactQState.scaleInvSqrt2; dsimp only []
  rw [scalePow2_mulSqrt2_dist, scalePow2_mulSqrt2_dist, ← cyc8_scalePow2_add, ← cyc8_scalePow2_add, h]

private theorem equiv_gidneyAndTd1 (a b t aux : Nat) {s1 s2 : ExactQState} (h : ExactQState.equiv s1 s2) :
    ExactQState.equiv (ExactQState.gidneyAndTd1 a b t aux s1) (ExactQState.gidneyAndTd1 a b t aux s2) := by
  unfold ExactQState.gidneyAndTd1 ExactQState.applyS ExactQState.applyT ExactQState.applyTdg
  exact equiv_applyDiag1 _ _ scalePow2_mulI_dist <|
    equiv_applyH _ <| equiv_applyCX _ _ <| equiv_applyCX _ _ <| equiv_applyCX _ _ <|
    equiv_applyCX _ _ <| equiv_applyCX _ _ <|
    equiv_applyDiag1 _ _ scalePow2_mulOmega_dist <|
    equiv_applyDiag1 _ _ scalePow2_mulOmegaInv_dist <|
    equiv_applyDiag1 _ _ scalePow2_mulOmegaInv_dist <|
    equiv_applyDiag1 _ _ scalePow2_mulOmega_dist <|
    equiv_applyCX _ _ <| equiv_applyCX _ _ <| equiv_applyCX _ _ <|
    equiv_applyCX _ _ <| equiv_applyCX _ _ <| equiv_applyH _ h

private theorem equiv_gidneyAndCompact (a b t : Nat) {s1 s2 : ExactQState} (h : ExactQState.equiv s1 s2) :
    ExactQState.equiv (ExactQState.gidneyAndCompact a b t s1) (ExactQState.gidneyAndCompact a b t s2) := by
  unfold ExactQState.gidneyAndCompact ExactQState.applyS ExactQState.applyT ExactQState.applyTdg
  exact equiv_applyDiag1 _ _ scalePow2_mulI_dist <|
    equiv_applyH _ <| equiv_applyCX _ _ <| equiv_applyCX _ _ <|
    equiv_applyDiag1 _ _ scalePow2_mulOmega_dist <|
    equiv_applyDiag1 _ _ scalePow2_mulOmegaInv_dist <|
    equiv_applyDiag1 _ _ scalePow2_mulOmegaInv_dist <|
    equiv_applyCX _ _ <| equiv_applyCX _ _ <| equiv_applyCX _ _ <| equiv_applyCX _ _ <|
    equiv_applyDiag1 _ _ scalePow2_mulOmega_dist <| equiv_applyH _ h

private theorem equiv_gidneyAndUncomp (a b t : Nat) (m : Bool) {s1 s2 : ExactQState} (h : ExactQState.equiv s1 s2) :
    ExactQState.equiv (ExactQState.gidneyAndUncomp a b t m s1) (ExactQState.gidneyAndUncomp a b t m s2) := by
  unfold ExactQState.gidneyAndUncomp
  cases m
  · exact equiv_projectQubit _ _ (equiv_applyH _ h)
  · exact equiv_applyCZ _ _ (equiv_applyX _ (equiv_projectQubit _ _ (equiv_applyH _ h)))

private theorem normSq_scalePow2 (x : Cyc8) (k : Nat) :
    (x.scalePow2 k).normSq =
      (x.normSq.1 * ((2 ^ k : Nat) : Int) * ((2 ^ k : Nat) : Int),
       x.normSq.2 * ((2 ^ k : Nat) : Int) * ((2 ^ k : Nat) : Int)) := by
  cases x with | mk a b c d =>
  simp only [Cyc8.scalePow2, Cyc8.normSq, Prod.mk.injEq]
  constructor
  · have h : ∀ u v : Int, u * v * (u * v) = u * u * v * v := by
      intro u v
      calc u * v * (u * v) = u * v * u * v := (Int.mul_assoc (u * v) u v).symm
        _ = u * (v * u) * v := by rw [Int.mul_assoc u v u]
        _ = u * (u * v) * v := by rw [Int.mul_comm v u]
        _ = u * u * v * v := by rw [← Int.mul_assoc u u v]
    simp only [h, Int.add_mul]
  · have h : ∀ u w v : Int, u * v * (w * v) = u * w * v * v := by
      intro u w v
      calc u * v * (w * v) = u * v * w * v := (Int.mul_assoc (u * v) w v).symm
        _ = u * (v * w) * v := by rw [Int.mul_assoc u v w]
        _ = u * (w * v) * v := by rw [Int.mul_comm v w]
        _ = u * w * v * v := by rw [← Int.mul_assoc u w v]
    simp only [h, Int.add_mul, Int.sub_mul]

private theorem equiv_hasBornHalf (q : Nat) {s1 s2 : ExactQState} (h : ExactQState.equiv s1 s2) :
    ExactQState.hasBornHalfProp q s2 → ExactQState.hasBornHalfProp q s1 := by
  intro hb k
  have h0 := h (setBitN k q false)
  have h1 := h (setBitN k q true)
  have hn0 := congrArg Cyc8.normSq h0
  have hn1 := congrArg Cyc8.normSq h1
  rw [normSq_scalePow2, normSq_scalePow2] at hn0 hn1
  have hbk := hb k
  rw [hbk] at hn0
  have heq := hn0.trans hn1.symm
  simp only [Prod.mk.injEq] at heq
  have hpos : ((2 ^ s2.denomPow : Nat) : Int) ≠ 0 := by
    have : 0 < 2 ^ s2.denomPow := Nat.pow_pos (by decide)
    omega
  exact Prod.ext
    (Int.eq_of_mul_eq_mul_right hpos (Int.eq_of_mul_eq_mul_right hpos heq.1))
    (Int.eq_of_mul_eq_mul_right hpos (Int.eq_of_mul_eq_mul_right hpos heq.2))

private theorem equiv_execGidneyQ (ops : List GidneyOp) (bs : List Bool) {s1 s2 : ExactQState}
    (h : ExactQState.equiv s1 s2) :
    ((execGidneyQ ops bs s2).1 → (execGidneyQ ops bs s1).1) ∧
    ExactQState.equiv (execGidneyQ ops bs s1).2 (execGidneyQ ops bs s2).2 := by
  induction ops generalizing bs s1 s2 with
  | nil => exact ⟨id, h⟩
  | cons op rest ih =>
    cases op with
    | x q => exact ih bs (equiv_applyX q h)
    | cx c t => exact ih bs (equiv_applyCX c t h)
    | andTd1 a b t aux => exact ih bs (equiv_gidneyAndTd1 a b t aux h)
    | andCompact a b t => exact ih bs (equiv_gidneyAndCompact a b t h)
    | andUncomp a b t =>
      cases bs with
      | nil => exact ⟨id, h⟩
      | cons b0 bs' =>
        have hstep := ih bs' (equiv_gidneyAndUncomp a b t b0 h)
        refine ⟨?_, hstep.2⟩
        intro ⟨hb2, hr2⟩
        exact ⟨equiv_hasBornHalf t (equiv_applyH t h) hb2, hstep.1 hr2⟩

private theorem exact_applyX_basis (q s d : Nat) (c : Cyc8) :
    ExactQState.equiv
      (ExactQState.applyX q (ExactQState.scaledBasis s d c))
      (ExactQState.scaledBasis (flipBitN s q) d c) := by
  intro k
  unfold ExactQState.applyX ExactQState.scaledBasis; dsimp only []
  have h : (flipBitN k q == s) = (k == flipBitN s q) := by
    cases h1 : (flipBitN k q == s)
    · symm; apply beq_false_of_ne; intro heq; subst heq
      rw [flipBitN_flipBitN, beq_self_eq_true] at h1; exact Bool.noConfusion h1
    · have hk := eq_of_beq h1; subst hk; rw [flipBitN_flipBitN, beq_self_eq_true]
  rw [h]

private theorem exact_applyCX_basis (ctrl tgt s d : Nat) (c : Cyc8) (hct : ctrl ≠ tgt) :
    ExactQState.equiv
      (ExactQState.applyCX ctrl tgt (ExactQState.scaledBasis s d c))
      (ExactQState.scaledBasis (if testBitN s ctrl then flipBitN s tgt else s) d c) := by
  intro k
  unfold ExactQState.applyCX ExactQState.scaledBasis; dsimp only []
  have h : ((if testBitN k ctrl then flipBitN k tgt else k) == s) =
           (k == if testBitN s ctrl then flipBitN s tgt else s) := by
    cases h1 : ((if testBitN k ctrl then flipBitN k tgt else k) == s)
    · symm; apply beq_false_of_ne; intro heq; subst heq
      cases hs : testBitN s ctrl
      · simp [hs] at h1
      · simp [testBitN_flipBitN_ne s tgt ctrl (Ne.symm hct), hs, flipBitN_flipBitN] at h1
    · have hk := eq_of_beq h1
      cases hkc : testBitN k ctrl
      · simp [hkc] at hk; subst hk; simp [hkc]
      · simp [hkc] at hk; subst hk
        simp [testBitN_flipBitN_ne k tgt ctrl (Ne.symm hct), hkc, flipBitN_flipBitN]
  rw [h]

private theorem scaledBasis_scaleInvSqrt2 (s d : Nat) (c : Cyc8) :
    ExactQState.scaleInvSqrt2 (ExactQState.scaledBasis s d c) =
    ExactQState.scaledBasis s (d + 1) c.mulSqrt2 := by
  unfold ExactQState.scaleInvSqrt2 ExactQState.scaledBasis
  congr 1; funext k; dsimp only []; cases (k == s) <;> simp [cyc8_zero_ops]

private theorem scaleInvSqrt2Pow_succ_comm (m : Nat) (st : ExactQState) :
    ExactQState.scaleInvSqrt2Pow (m + 1) st = ExactQState.scaleInvSqrt2 (ExactQState.scaleInvSqrt2Pow m st) := rfl

private theorem scaleInvSqrt2Pow_basis_step (m s d : Nat) (c : Cyc8) :
    ExactQState.scaleInvSqrt2Pow m (ExactQState.scaledBasis s (d + 1) c.mulSqrt2) =
    ExactQState.scaleInvSqrt2Pow (m + 1) (ExactQState.scaledBasis s d c) := by
  induction m with
  | zero => rw [← scaledBasis_scaleInvSqrt2]; rfl
  | succ m' ih =>
    simp only [scaleInvSqrt2Pow_succ_comm, ih]

/-- **Universal Compositional `ℤ[ω][1/2]` Soundness Theorem** (`gidney_compositional_soundness`):
    For ANY finite Gidney circuit `ops : List GidneyOp`, ANY initial basis state `s : Nat`,
    and ANY measurement branch sequence `bs : List Bool` of length `countUncomp ops`,
    if the checked bitmask execution `runBitmask ops s` succeeds with `some sFinal`, then
    the exact `ℤ[ω][1/2]` Clifford+T+measurement+feedforward execution along branch `bs`:
    1. Satisfies exact Born probability `P(0) = P(1) = 1/2` at every measurement (total `P = 1` over all `2^m` branches);
    2. Produces the exact deterministic basis state `|sFinal⟩` scaled by `1 / √(2^m)` with exact phase `+1`! -/
theorem gidney_compositional_soundness_general
    (ops : List GidneyOp) (bs : List Bool) (s sFinal d : Nat) (c : Cyc8)
    (hLen : bs.length = countUncomp ops)
    (hRun : runBitmask ops s = some sFinal) :
    (execGidneyQ ops bs (ExactQState.scaledBasis s d c)).1 ∧
    ExactQState.equiv (execGidneyQ ops bs (ExactQState.scaledBasis s d c)).2
      (ExactQState.scaleInvSqrt2Pow (countUncomp ops) (ExactQState.scaledBasis sFinal d c)) := by
  induction ops generalizing bs s d c with
  | nil =>
    simp only [runBitmask, Option.some.injEq] at hRun
    subst hRun
    exact ⟨trivial, equiv_refl _⟩
  | cons op rest ih =>
    cases op with
    | x q =>
      simp only [runBitmask, stepBitmask] at hRun
      simp only [countUncomp] at hLen ⊢
      have hSub := ih bs (flipBitN s q) d c hLen hRun
      have hCong := equiv_execGidneyQ rest bs (exact_applyX_basis q s d c)
      exact ⟨hCong.1 hSub.1, equiv_trans hCong.2 hSub.2⟩
    | cx ctrl tgt =>
      simp only [runBitmask, stepBitmask] at hRun
      by_cases hEq : ctrl == tgt
      · simp [hEq] at hRun
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hRun
        simp only [countUncomp] at hLen ⊢
        have hNe : ctrl ≠ tgt := by intro h; subst h; simp at hEq
        have hSub := ih bs (if testBitN s ctrl then flipBitN s tgt else s) d c hLen hRun
        have hCong := equiv_execGidneyQ rest bs (exact_applyCX_basis ctrl tgt s d c hNe)
        exact ⟨hCong.1 hSub.1, equiv_trans hCong.2 hSub.2⟩
    | andTd1 a b t aux =>
      simp only [runBitmask, stepBitmask] at hRun
      by_cases hBad : (a == b || a == t || b == t || a == aux || b == aux || t == aux) = true
      · simp [hBad] at hRun
      · by_cases hAnc : (testBitN s t || testBitN s aux) = true
        · simp [hBad, hAnc] at hRun
        · simp only [hBad, hAnc, Bool.false_eq_true, ↓reduceIte] at hRun
          simp only [countUncomp] at hLen ⊢
          have hab : a ≠ b := by intro h; subst h; simp at hBad
          have hat : a ≠ t := by intro h; subst h; simp at hBad
          have hbt : b ≠ t := by intro h; subst h; simp at hBad
          have haaux : a ≠ aux := by intro h; subst h; simp at hBad
          have hbaux : b ≠ aux := by intro h; subst h; simp at hBad
          have htaux : t ≠ aux := by intro h; subst h; simp at hBad
          have ht0 : testBitN s t = false := by cases h : testBitN s t <;> simp_all
          have haux0 : testBitN s aux = false := by cases h : testBitN s aux <;> simp_all
          have hSub := ih bs (if testBitN s a && testBitN s b then flipBitN s t else s) d c hLen hRun
          have hCong := equiv_execGidneyQ rest bs
            (exact_gidneyAndTd1_sound a b t aux s d c hab hat hbt haaux hbaux htaux ht0 haux0)
          exact ⟨hCong.1 hSub.1, equiv_trans hCong.2 hSub.2⟩
    | andCompact a b t =>
      simp only [runBitmask, stepBitmask] at hRun
      by_cases hBad : (a == b || a == t || b == t) = true
      · simp [hBad] at hRun
      · by_cases hAnc : testBitN s t = true
        · simp [hBad, hAnc] at hRun
        · simp only [hBad, hAnc, Bool.false_eq_true, ↓reduceIte] at hRun
          simp only [countUncomp] at hLen ⊢
          have hab : a ≠ b := by intro h; subst h; simp at hBad
          have hat : a ≠ t := by intro h; subst h; simp at hBad
          have hbt : b ≠ t := by intro h; subst h; simp at hBad
          have ht0 : testBitN s t = false := by cases h : testBitN s t <;> simp_all
          have hSub := ih bs (if testBitN s a && testBitN s b then flipBitN s t else s) d c hLen hRun
          have hCong := equiv_execGidneyQ rest bs
            (exact_gidneyAndCompact_sound a b t s d c hab hat hbt ht0)
          exact ⟨hCong.1 hSub.1, equiv_trans hCong.2 hSub.2⟩
    | andUncomp a b t =>
      simp only [runBitmask, stepBitmask] at hRun
      by_cases hBad : (a == b || a == t || b == t) = true
      · simp [hBad] at hRun
      · by_cases hPre : (testBitN s t != (testBitN s a && testBitN s b)) = true
        · simp [hBad, hPre] at hRun
        · simp only [hBad, hPre, Bool.false_eq_true, ↓reduceIte] at hRun
          cases bs with
          | nil => simp [countUncomp] at hLen
          | cons b0 bs' =>
            simp only [List.length_cons, countUncomp, Nat.add_right_cancel_iff] at hLen
            have hat : a ≠ t := by intro h; subst h; simp at hBad
            have hbt : b ≠ t := by intro h; subst h; simp at hBad
            have htab : testBitN s t = (testBitN s a && testBitN s b) := by
              cases h1 : testBitN s t <;> cases h2 : (testBitN s a && testBitN s b) <;> simp_all
            have hLoc := exact_gidneyAndUncomp_sound a b t s d c b0 hat hbt htab
            dsimp only [] at hLoc
            rw [scaledBasis_scaleInvSqrt2] at hLoc
            have hSub := ih bs' (if testBitN s t then flipBitN s t else s) (d + 1) c.mulSqrt2 hLen hRun
            have hCong := equiv_execGidneyQ rest bs' hLoc.2
            refine ⟨⟨hLoc.1, hCong.1 hSub.1⟩, ?_⟩
            have hFin := equiv_trans hCong.2 hSub.2
            simpa [execGidneyQ, countUncomp, scaleInvSqrt2Pow_basis_step] using hFin

/-- Master specialization of `gidney_compositional_soundness_general` from unit basis `|s⟩`. -/
theorem gidney_compositional_soundness
    (ops : List GidneyOp) (bs : List Bool) (s sFinal : Nat)
    (hLen : bs.length = countUncomp ops)
    (hRun : runBitmask ops s = some sFinal) :
    (execGidneyQ ops bs (ExactQState.basis s)).1 ∧
    ExactQState.equiv (execGidneyQ ops bs (ExactQState.basis s)).2
      (ExactQState.scaleInvSqrt2Pow (countUncomp ops) (ExactQState.basis sFinal)) :=
  gidney_compositional_soundness_general ops bs s sFinal 0 Cyc8.one hLen hRun

/-! ### Part 2: Universal `n`-Bit Gidney Ripple-Carry Modular Adder Proof (`∀ n (a b : BitVec n)`) -/

/-- Exact ripple carry `carry(a, b, i)` into bit position `i` when adding `a + b`. -/
def rippleCarry (a b : Nat) : Nat → Bool
  | 0 => false
  | i + 1 =>
    let ai := testBitN a i
    let bi := testBitN b i
    let ci := rippleCarry a b i
    (ai && bi) || (ai && ci) || (bi && ci)

/-- Gidney's 1-AND majority identity `c ⊕ ((a ⊕ c) ∧ (b ⊕ c)) = maj(a, b, c)`. -/
theorem gidney_carry_step_eq (a b c : Bool) :
    xor c ((xor a c) && (xor b c)) = ((a && b) || (a && c) || (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem nat_div_eq_of_bounds (x d q : Nat) (hd : 0 < d) (h1 : q * d ≤ x) (h2 : x < (q + 1) * d) :
    x / d = q := by
  have hdm := Nat.div_add_mod x d
  have hlt : x % d < d := Nat.mod_lt x hd
  have hge : q ≤ x / d := by
    apply Classical.byContradiction; intro hlt'
    have : x / d + 1 ≤ q := by omega
    have : d * (x / d + 1) ≤ d * q := Nat.mul_le_mul_left d this
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d q] at this
    omega
  have hle : x / d ≤ q := by
    apply Classical.byContradiction; intro hgt'
    have : q + 1 ≤ x / d := by omega
    have : d * (q + 1) ≤ d * (x / d) := Nat.mul_le_mul_left d this
    rw [Nat.mul_comm d (q + 1)] at this
    omega
  omega

/-- Exact bit-addition theorem: bit `i` of `(a + b)` equals `a[i] ⊕ b[i] ⊕ rippleCarry(a, b, i)` for ALL `a, b, i : Nat`. -/
private theorem nat_add_div2_carry (a b : Nat) :
    ∀ k : Nat, (a % 2 ^ k + b % 2 ^ k) / 2 ^ k = if rippleCarry a b k then 1 else 0 := by
  intro k
  induction k with
  | zero => simp [rippleCarry, Nat.mod_one]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by omega
    have hmodA : a % 2 ^ (k + 1) = a % 2 ^ k + (if testBitN a k then 2 ^ k else 0) := by
      rw [testBitN_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : a % 2 ^ (k + 1) = a % 2 ^ k + 2 ^ k * ((a / 2 ^ k) % 2) := by
        rw [Nat.mod_pow_succ]
      rw [hdiv]
      have hlt : (a / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
      cases hm : (a / 2 ^ k) % 2 with
      | zero => simp
      | succ m =>
        have : m = 0 := by omega
        subst this; simp
    have hmodB : b % 2 ^ (k + 1) = b % 2 ^ k + (if testBitN b k then 2 ^ k else 0) := by
      rw [testBitN_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : b % 2 ^ (k + 1) = b % 2 ^ k + 2 ^ k * ((b / 2 ^ k) % 2) := by
        rw [Nat.mod_pow_succ]
      rw [hdiv]
      have hlt : (b / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
      cases hm : (b / 2 ^ k) % 2 with
      | zero => simp
      | succ m =>
        have : m = 0 := by omega
        subst this; simp
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have hpos1 : 0 < 2 ^ (k + 1) := Nat.pow_pos (by decide)
    have hremA : a % 2 ^ k < 2 ^ k := Nat.mod_lt a hpos
    have hremB : b % 2 ^ k < 2 ^ k := Nat.mod_lt b hpos
    have hdm := Nat.div_add_mod (a % 2 ^ k + b % 2 ^ k) (2 ^ k)
    have hmodSum : (a % 2 ^ k + b % 2 ^ k) % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpos
    rw [hmodA, hmodB, rippleCarry]
    cases hc : rippleCarry a b k
    · rw [hc] at ih
      simp only [Bool.false_eq_true, ↓reduceIte] at ih
      have hSumLt : a % 2 ^ k + b % 2 ^ k < 2 ^ k := by rw [ih] at hdm; omega
      cases ha : testBitN a k <;> cases hb : testBitN b k <;>
        simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      · exact nat_div_eq_of_bounds _ _ 0 hpos1 (by omega) (by omega)
      · exact nat_div_eq_of_bounds _ _ 0 hpos1 (by omega) (by omega)
      · exact nat_div_eq_of_bounds _ _ 0 hpos1 (by omega) (by omega)
      · exact nat_div_eq_of_bounds _ _ 1 hpos1 (by omega) (by omega)
    · rw [hc] at ih
      simp only [↓reduceIte] at ih
      have hSumGe : 2 ^ k ≤ a % 2 ^ k + b % 2 ^ k := by rw [ih] at hdm; omega
      cases ha : testBitN a k <;> cases hb : testBitN b k <;>
        simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.or_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
      · exact nat_div_eq_of_bounds _ _ 0 hpos1 (by omega) (by omega)
      · exact nat_div_eq_of_bounds _ _ 1 hpos1 (by omega) (by omega)
      · exact nat_div_eq_of_bounds _ _ 1 hpos1 (by omega) (by omega)
      · exact nat_div_eq_of_bounds _ _ 1 hpos1 (by omega) (by omega)

theorem nat_add_testBit_eq (a b i : Nat) :
    testBitN (a + b) i = xor (xor (testBitN a i) (testBitN b i)) (rippleCarry a b i) := by
  have hcarry := nat_add_div2_carry a b i
  have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
  have hA := Nat.div_add_mod a (2 ^ i)
  have hB := Nat.div_add_mod b (2 ^ i)
  have hdivSum : (a + b) / 2 ^ i = a / 2 ^ i + b / 2 ^ i + (a % 2 ^ i + b % 2 ^ i) / 2 ^ i := by
    have : a + b = 2 ^ i * (a / 2 ^ i + b / 2 ^ i) + (a % 2 ^ i + b % 2 ^ i) := by
      rw [Nat.mul_add]
      omega
    rw [this, Nat.mul_add_div hpos]
  rw [testBitN_eq, testBitN_eq, testBitN_eq,
      Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      hdivSum, hcarry]
  have ha2 : (a / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hb2 : (b / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases hc : rippleCarry a b i
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Bool.xor_false]
    have hma : (a / 2 ^ i) % 2 = 0 ∨ (a / 2 ^ i) % 2 = 1 := by omega
    have hmb : (b / 2 ^ i) % 2 = 0 ∨ (b / 2 ^ i) % 2 = 1 := by omega
    rcases hma with hma | hma <;> rcases hmb with hmb | hmb <;>
      simp [hma, hmb, show (a / 2 ^ i + b / 2 ^ i) % 2 = ((a / 2 ^ i) % 2 + (b / 2 ^ i) % 2) % 2 by omega]
  · simp only [↓reduceIte]
    have hma : (a / 2 ^ i) % 2 = 0 ∨ (a / 2 ^ i) % 2 = 1 := by omega
    have hmb : (b / 2 ^ i) % 2 = 0 ∨ (b / 2 ^ i) % 2 = 1 := by omega
    rcases hma with hma | hma <;> rcases hmb with hmb | hmb <;>
      simp [hma, hmb, show (a / 2 ^ i + b / 2 ^ i + 1) % 2 = ((a / 2 ^ i) % 2 + (b / 2 ^ i) % 2 + 1) % 2 by omega]

/-- Parameterized `n`-bit Gidney ripple-carry modular adder circuit on wires:
    - `a`: `[0 .. n-1]`
    - `b`: `[n .. 2n-1]`
    - carries `c`: `[2n .. 3n-2]`
    - optional `aux = 3n - 1` (when `useTd1 = true`). -/
def gidneyAndOp (useTd1 : Bool) (n a b t : Nat) : GidneyOp :=
  if useTd1 then .andTd1 a b t (3 * n - 1) else .andCompact a b t

/-- Forward carry sweep from bit `1` through `k` (`k ≤ n - 1`). -/
def gidneyRippleFwd (useTd1 : Bool) (n : Nat) : Nat → List GidneyOp
  | 0 => []
  | 1 => [gidneyAndOp useTd1 n 0 n (2 * n)]
  | k + 1 =>
    gidneyRippleFwd useTd1 n k ++
      [.cx (2 * n + k - 1) k,
       .cx (2 * n + k - 1) (n + k),
       gidneyAndOp useTd1 n k (n + k) (2 * n + k),
       .cx (2 * n + k - 1) (2 * n + k)]

/-- Backward uncompute + sum sweep from bit `k - 1` down to `0`. -/
def gidneyRippleBwd (n : Nat) : Nat → List GidneyOp
  | 0 => []
  | 1 => [.andUncomp 0 n (2 * n), .cx 0 n]
  | k + 1 =>
    [.cx (2 * n + k - 1) (2 * n + k),
     .andUncomp k (n + k) (2 * n + k),
     .cx (2 * n + k - 1) k,
     .cx k (n + k)] ++ gidneyRippleBwd n k

/-- Complete `n`-bit Gidney ripple-carry modular adder (`n ≥ 1`), both `td1` (`W = 3n`) and `compact` (`W = 3n - 1`). -/
def gidneyRippleAdderOps (useTd1 : Bool) (n : Nat) : List GidneyOp :=
  if n == 0 then []
  else if n == 1 then [.cx 0 1]
  else
    gidneyRippleFwd useTd1 n (n - 1) ++
    [.cx (n - 1) (2 * n - 1), .cx (3 * n - 2) (2 * n - 1)] ++
    gidneyRippleBwd n (n - 1)

private theorem runBitmask_append (xs ys : List GidneyOp) (s : Nat) :
    runBitmask (xs ++ ys) s =
      match runBitmask xs s with
      | none => none
      | some s' => runBitmask ys s' := by
  induction xs generalizing s with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.cons_append, runBitmask]
    cases stepBitmask s op with
    | none => rfl
    | some s' => exact ih s'

/-- Exact bitmask invariant after `k` steps of the forward carry sweep (`0 ≤ k ≤ n - 1`):
    - `a[0] = a₀[0]`, `a[i] = a₀[i] ⊕ carry(i)` for `1 ≤ i < k`, `a[i] = a₀[i]` for `k ≤ i < n`;
    - `b[0] = b₀[0]`, `b[i] = b₀[i] ⊕ carry(i)` for `1 ≤ i < k`, `b[i] = b₀[i]` for `k ≤ i < n`;
    - `c[i] = carry(i+1)` for `0 ≤ i < k`, `c[i] = 0` for `i ≥ k`;
    - all bits `≥ 2n + k` are `0`. -/
private def fwdStatePred (n a b k s : Nat) : Prop :=
  (∀ i, i < n → testBitN s i = if 0 < i ∧ i < k then xor (testBitN a i) (rippleCarry a b i) else testBitN a i) ∧
  (∀ i, i < n → testBitN s (n + i) = if 0 < i ∧ i < k then xor (testBitN b i) (rippleCarry a b i) else testBitN b i) ∧
  (∀ i, i < k → testBitN s (2 * n + i) = rippleCarry a b (i + 1)) ∧
  (∀ q, 2 * n + k ≤ q → testBitN s q = false)

private theorem gidneyRippleFwd_invariant (useTd1 : Bool) (n a b k : Nat)
    (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hk : k ≤ n - 1) (hn : 2 ≤ n) :
    ∃ s', runBitmask (gidneyRippleFwd useTd1 n k) (a ||| (b <<< n)) = some s' ∧
          fwdStatePred n a b k s' := by
  induction k with
  | zero =>
    refine ⟨a ||| (b <<< n), rfl, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have h0 : ¬ (0 < i ∧ i < 0) := by omega
      simp only [h0, ↓reduceIte, testBitN_eq, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hlt : ¬ (n ≤ i) := by omega
      simp [hlt]
    · intro i hi
      have h0 : ¬ (0 < i ∧ i < 0) := by omega
      simp only [h0, ↓reduceIte, testBitN_eq, Nat.testBit_or, Nat.testBit_shiftLeft]
      have ha0 : a.testBit (n + i) = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
      have hge : n ≤ n + i := by omega
      have hsub : n + i - n = i := by omega
      simp [ha0, hge, hsub]
    · intro i hi; omega
    · intro q hq
      rw [testBitN_eq, Nat.testBit_or, Nat.testBit_shiftLeft]
      have ha0 : a.testBit q = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
      have hb0 : b.testBit (q - n) = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [ha0, hb0]
  | succ k' ih =>
    cases k' with
    | zero =>
      -- Base step k = 1: single AND(0, n, 2n)
      have h0 : 0 < n := by omega
      have hInitA0 : testBitN (a ||| (b <<< n)) 0 = testBitN a 0 := by
        rw [testBitN_eq, testBitN_eq, Nat.testBit_or, Nat.testBit_shiftLeft]
        have : ¬ (n ≤ 0) := by omega
        simp [this]
      have hInitB0 : testBitN (a ||| (b <<< n)) n = testBitN b 0 := by
        rw [testBitN_eq, testBitN_eq, Nat.testBit_or, Nat.testBit_shiftLeft]
        have ha0 : a.testBit n = false := Nat.testBit_lt_two_pow ha
        simp [ha0]
      have hInitHi : ∀ q, 2 * n ≤ q → testBitN (a ||| (b <<< n)) q = false := by
        intro q hq
        rw [testBitN_eq, Nat.testBit_or, Nat.testBit_shiftLeft]
        have ha0 : a.testBit q = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
        have hb0 : b.testBit (q - n) = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [ha0, hb0]
      have hStep : stepBitmask (a ||| (b <<< n)) (gidneyAndOp useTd1 n 0 n (2 * n)) =
          some (if testBitN a 0 && testBitN b 0 then flipBitN (a ||| (b <<< n)) (2 * n) else (a ||| (b <<< n))) := by
        unfold gidneyAndOp stepBitmask
        cases useTd1
        · have h1 : (0 == n || 0 == 2 * n || n == 2 * n) = false := by
            simp [beq_false_of_ne (by omega : 0 ≠ n), beq_false_of_ne (by omega : 0 ≠ 2 * n), beq_false_of_ne (by omega : n ≠ 2 * n)]
          simp [h1, hInitHi (2 * n) (by omega), hInitA0, hInitB0]
        · have h1 : (0 == n || 0 == 2 * n || n == 2 * n || 0 == 3 * n - 1 || n == 3 * n - 1 || 2 * n == 3 * n - 1) = false := by
            simp [beq_false_of_ne (by omega : 0 ≠ n), beq_false_of_ne (by omega : 0 ≠ 2 * n), beq_false_of_ne (by omega : n ≠ 2 * n),
                  beq_false_of_ne (by omega : 0 ≠ 3 * n - 1), beq_false_of_ne (by omega : n ≠ 3 * n - 1), beq_false_of_ne (by omega : 2 * n ≠ 3 * n - 1)]
          simp [h1, hInitHi (2 * n) (by omega), hInitHi (3 * n - 1) (by omega), hInitA0, hInitB0]
      refine ⟨if testBitN a 0 && testBitN b 0 then flipBitN (a ||| (b <<< n)) (2 * n) else (a ||| (b <<< n)), ?_, ?_, ?_, ?_, ?_⟩
      · simp [gidneyRippleFwd, runBitmask, hStep]
      · intro i hi
        have hnot : ¬ (0 < i ∧ i < 1) := by omega
        have hne : 2 * n ≠ i := by omega
        simp only [hnot, ↓reduceIte]
        have hkeep : ∀ c : Bool, testBitN (if c then flipBitN (a ||| (b <<< n)) (2 * n) else (a ||| (b <<< n))) i = testBitN (a ||| (b <<< n)) i := by
          intro c; cases c <;> simp [testBitN_flipBitN_ne _ _ _ hne]
        rw [hkeep, testBitN_eq, testBitN_eq, Nat.testBit_or, Nat.testBit_shiftLeft]
        have : ¬ (n ≤ i) := by omega
        simp [this]
      · intro i hi
        have hnot : ¬ (0 < i ∧ i < 1) := by omega
        have hne : 2 * n ≠ n + i := by omega
        simp only [hnot, ↓reduceIte]
        have hkeep : ∀ c : Bool, testBitN (if c then flipBitN (a ||| (b <<< n)) (2 * n) else (a ||| (b <<< n))) (n + i) = testBitN (a ||| (b <<< n)) (n + i) := by
          intro c; cases c <;> simp [testBitN_flipBitN_ne _ _ _ hne]
        rw [hkeep, testBitN_eq, testBitN_eq, Nat.testBit_or, Nat.testBit_shiftLeft]
        have ha0 : a.testBit (n + i) = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
        have hge : n ≤ n + i := by omega
        have hsub : n + i - n = i := by omega
        simp [ha0, hge, hsub]
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [Nat.add_zero, rippleCarry, Bool.and_false, Bool.or_false]
        cases hab0 : (testBitN a 0 && testBitN b 0)
        · simp [hInitHi (2 * n) (by omega)]
        · simp [testBitN_flipBitN_self, hInitHi (2 * n) (by omega)]
      · intro q hq
        have hne : 2 * n ≠ q := by omega
        cases (testBitN a 0 && testBitN b 0) <;> simp [testBitN_flipBitN_ne _ _ _ hne, hInitHi q (by omega)]
    | succ m =>
      -- Inductive step from k = m + 1 to k + 1 = m + 2
      let k := m + 1
      have hkm : k ≤ n - 1 := by omega
      rcases ih hkm with ⟨s0, hRun0, ⟨hA0, hB0, hC0, hHi0⟩⟩
      have hkLt : k < n := by omega
      have hck : testBitN s0 (2 * n + k - 1) = rippleCarry a b k := by
        have h1 : 2 * n + k - 1 = 2 * n + m := by omega
        rw [h1]; exact hC0 m (by omega)
      have hak : testBitN s0 k = testBitN a k := by
        have := hA0 k hkLt
        have hnot : ¬ (0 < k ∧ k < m + 1) := by omega
        simp only [hnot, ↓reduceIte] at this; exact this
      have hbk : testBitN s0 (n + k) = testBitN b k := by
        have := hB0 k hkLt
        have hnot : ¬ (0 < k ∧ k < m + 1) := by omega
        simp only [hnot, ↓reduceIte] at this; exact this
      have htk0 : testBitN s0 (2 * n + k) = false := hHi0 (2 * n + k) (by omega)
      have haux0 : testBitN s0 (3 * n - 1) = false := hHi0 (3 * n - 1) (by omega)
      -- Apply the 4 gates: cx (2n+m) k; cx (2n+m) (n+k); and k (n+k) (2n+k); cx (2n+m) (2n+k)
      let ck := rippleCarry a b k
      let s1 := if ck then flipBitN s0 k else s0
      let s2 := if ck then flipBitN s1 (n + k) else s1
      let s3 := if (xor (testBitN a k) ck) && (xor (testBitN b k) ck) then flipBitN s2 (2 * n + k) else s2
      let s4 := if ck then flipBitN s3 (2 * n + k) else s3
      have bitIf : ∀ (u : Nat) (cond : Bool) (w r : Nat) (hwr : w ≠ r),
          testBitN (if cond then flipBitN u w else u) r = testBitN u r := by
        intro u cond w r hwr; cases cond <;> simp [testBitN_flipBitN_ne _ _ _ hwr]
      have bitIfSelf : ∀ (u : Nat) (cond : Bool) (w : Nat),
          testBitN (if cond then flipBitN u w else u) w = xor (testBitN u w) cond := by
        intro u cond w; cases cond <;> simp [testBitN_flipBitN_self]
      have hs1_ck : testBitN s1 (2 * n + k - 1) = ck := by
        dsimp only [s1]; rw [bitIf _ _ _ _ (by omega), hck]
      have hs2_a : testBitN s2 k = xor (testBitN a k) ck := by
        dsimp only [s2, s1]; rw [bitIf _ _ _ _ (by omega), bitIfSelf, hak]
      have hs2_b : testBitN s2 (n + k) = xor (testBitN b k) ck := by
        dsimp only [s2, s1]; rw [bitIfSelf, bitIf _ _ _ _ (by omega), hbk]
      have hs2_t : testBitN s2 (2 * n + k) = false := by
        dsimp only [s2, s1]; rw [bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega), htk0]
      have hs2_aux : testBitN s2 (3 * n - 1) = false := by
        dsimp only [s2, s1]; rw [bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega), haux0]
      have hs3_ck : testBitN s3 (2 * n + k - 1) = ck := by
        dsimp only [s3, s2, s1]
        rw [bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega), hck]
      have hStep4 : runBitmask
          [.cx (2 * n + k - 1) k, .cx (2 * n + k - 1) (n + k),
           gidneyAndOp useTd1 n k (n + k) (2 * n + k), .cx (2 * n + k - 1) (2 * n + k)] s0 = some s4 := by
        simp only [runBitmask, stepBitmask]
        have hne1 : (2 * n + k - 1 == k) = false := beq_false_of_ne (by omega)
        have hne2 : (2 * n + k - 1 == n + k) = false := beq_false_of_ne (by omega)
        have hne3 : (2 * n + k - 1 == 2 * n + k) = false := beq_false_of_ne (by omega)
        simp only [hne1, hck, Bool.false_eq_true, ↓reduceIte]
        change (match stepBitmask s1 (.cx (2 * n + k - 1) (n + k)) with | none => none | some s' => _) = some s4
        simp only [stepBitmask, hne2, hs1_ck, Bool.false_eq_true, ↓reduceIte]
        change (match stepBitmask s2 (gidneyAndOp useTd1 n k (n + k) (2 * n + k)) with | none => none | some s' => _) = some s4
        have hAndStep : stepBitmask s2 (gidneyAndOp useTd1 n k (n + k) (2 * n + k)) = some s3 := by
          unfold gidneyAndOp stepBitmask
          cases useTd1
          · have hD : (k == n + k || k == 2 * n + k || n + k == 2 * n + k) = false := by
              simp [beq_false_of_ne (by omega : k ≠ n + k), beq_false_of_ne (by omega : k ≠ 2 * n + k),
                    beq_false_of_ne (by omega : n + k ≠ 2 * n + k)]
            simp [hD, hs2_t, hs2_a, hs2_b, s3]
          · have hD : (k == n + k || k == 2 * n + k || n + k == 2 * n + k ||
                       k == 3 * n - 1 || n + k == 3 * n - 1 || 2 * n + k == 3 * n - 1) = false := by
              simp [beq_false_of_ne (by omega : k ≠ n + k), beq_false_of_ne (by omega : k ≠ 2 * n + k),
                    beq_false_of_ne (by omega : n + k ≠ 2 * n + k), beq_false_of_ne (by omega : k ≠ 3 * n - 1),
                    beq_false_of_ne (by omega : n + k ≠ 3 * n - 1), beq_false_of_ne (by omega : 2 * n + k ≠ 3 * n - 1)]
            simp [hD, hs2_t, hs2_aux, hs2_a, hs2_b, s3]
        rw [hAndStep]
        simp only [hne3, hs3_ck, Bool.false_eq_true, ↓reduceIte]
        rfl
      refine ⟨s4, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [gidneyRippleFwd, runBitmask_append, hRun0]
        exact hStep4
      · intro i hi
        dsimp only [s4, s3, s2, s1]
        rw [bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega)]
        by_cases hik : i = k
        · subst hik
          have hcond : 0 < k ∧ k < m + 1 + 1 := by omega
          simp only [hcond, bitIfSelf, hak]
          rfl
        · rw [bitIf _ _ _ _ (Ne.symm hik), hA0 i hi]
          by_cases hlt : 0 < i ∧ i < m + 1
          · have hlt' : 0 < i ∧ i < m + 1 + 1 := by omega
            simp only [hlt, hlt']
          · have hlt' : ¬ (0 < i ∧ i < m + 1 + 1) := by omega
            simp only [hlt, hlt', ↓reduceIte]
      · intro i hi
        dsimp only [s4, s3, s2, s1]
        rw [bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega)]
        by_cases hik : i = k
        · subst hik
          have hcond : 0 < k ∧ k < m + 1 + 1 := by omega
          simp only [hcond]
          rw [bitIfSelf, bitIf _ _ _ _ (by omega), hbk]
          rfl
        · rw [bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega), hB0 i hi]
          by_cases hlt : 0 < i ∧ i < m + 1
          · have hlt' : 0 < i ∧ i < m + 1 + 1 := by omega
            simp only [hlt, hlt']
          · have hlt' : ¬ (0 < i ∧ i < m + 1 + 1) := by omega
            simp only [hlt, hlt', ↓reduceIte]
      · intro i hi
        dsimp only [s4, s3, s2, s1]
        by_cases hik : i = k
        · subst hik
          rw [bitIfSelf, bitIfSelf, bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega), htk0]
          simp only [Bool.false_xor]
          have hcomm : xor ((xor (testBitN a k) ck) && (xor (testBitN b k) ck)) ck =
                       xor ck ((xor (testBitN a k) ck) && (xor (testBitN b k) ck)) := Bool.xor_comm _ _
          rw [hcomm, gidney_carry_step_eq]
          rfl
        · rw [bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega)]
          exact hC0 i (by omega)
      · intro q hq
        dsimp only [s4, s3, s2, s1]
        rw [bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega)]
        exact hHi0 q (by omega)

/-- Exact bitmask invariant during the backward sweep (`0 ≤ k ≤ n - 1`):
    - `a[i]` is unmodified for `i ≥ k` and `i = 0`, and holds `a₀[i] ⊕ carry(i)` for `1 ≤ i < k`;
    - `b[i]` holds `(a + b)[i]` for `k ≤ i < n`, `b₀[0]` for `i = 0` (when `k ≥ 1`), and `b₀[i] ⊕ carry(i)` for `1 ≤ i < k`;
    - `c[i] = carry(i+1)` for `0 ≤ i < k`, and `0` for all `q ≥ 2n + k`. -/
private def bwdStatePred (n a b k s : Nat) : Prop :=
  (∀ i, i < n → testBitN s i = if 0 < i ∧ i < k then xor (testBitN a i) (rippleCarry a b i) else testBitN a i) ∧
  (∀ i, i < n → testBitN s (n + i) =
    if k ≤ i then testBitN (a + b) i
    else if 0 < i then xor (testBitN b i) (rippleCarry a b i)
    else testBitN b i) ∧
  (∀ i, i < k → testBitN s (2 * n + i) = rippleCarry a b (i + 1)) ∧
  (∀ q, 2 * n + k ≤ q → testBitN s q = false)

private theorem gidneyRippleBwd_invariant (n a b k s : Nat)
    (hk : k ≤ n - 1) (hn : 2 ≤ n) (hInv : bwdStatePred n a b k s) :
    ∃ s', runBitmask (gidneyRippleBwd n k) s = some s' ∧ bwdStatePred n a b 0 s' := by
  induction k generalizing s with
  | zero => exact ⟨s, rfl, hInv⟩
  | succ k' ih =>
    rcases hInv with ⟨hA, hB, hC, hHi⟩
    have bitIf : ∀ (u : Nat) (cond : Bool) (w r : Nat) (hwr : w ≠ r),
        testBitN (if cond then flipBitN u w else u) r = testBitN u r := by
      intro u cond w r hwr; cases cond <;> simp [testBitN_flipBitN_ne _ _ _ hwr]
    have bitIfSelf : ∀ (u : Nat) (cond : Bool) (w : Nat),
        testBitN (if cond then flipBitN u w else u) w = xor (testBitN u w) cond := by
      intro u cond w; cases cond <;> simp [testBitN_flipBitN_self]
    cases k' with
    | zero =>
      -- Final step k = 1: andUncomp 0 n (2n); cx 0 n
      have ha0 : testBitN s 0 = testBitN a 0 := by have := hA 0 (by omega); simp at this; exact this
      have hb0 : testBitN s n = testBitN b 0 := by have := hB 0 (by omega); simp at this; exact this
      have hc0 : testBitN s (2 * n) = (testBitN a 0 && testBitN b 0) := by
        have := hC 0 (by omega); simp [rippleCarry] at this; exact this
      let s1 := if testBitN a 0 && testBitN b 0 then flipBitN s (2 * n) else s
      let s2 := if testBitN a 0 then flipBitN s1 n else s1
      have hs1_a0 : testBitN s1 0 = testBitN a 0 := by dsimp only [s1]; rw [bitIf _ _ _ _ (by omega), ha0]
      have hStep : runBitmask (gidneyRippleBwd n 1) s = some s2 := by
        simp only [gidneyRippleBwd, runBitmask, stepBitmask]
        have hD : (0 == n || 0 == 2 * n || n == 2 * n) = false := by
          simp [beq_false_of_ne (by omega : 0 ≠ n), beq_false_of_ne (by omega : 0 ≠ 2 * n), beq_false_of_ne (by omega : n ≠ 2 * n)]
        have hne : (0 == n) = false := beq_false_of_ne (by omega)
        simp only [hD, ha0, hb0, hc0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        change (match stepBitmask s1 (.cx 0 n) with | none => none | some s' => some s') = some s2
        simp only [stepBitmask, hne, hs1_a0, Bool.false_eq_true, ↓reduceIte, s2]
      refine ⟨s2, hStep, ?_, ?_, ?_, ?_⟩
      · intro i hi
        have hnot : ¬ (0 < i ∧ i < 0) := by omega
        simp only [hnot, ↓reduceIte]
        dsimp only [s2, s1]
        rw [bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega), hA i hi]
        have hnot1 : ¬ (0 < i ∧ i < 1) := by omega
        simp only [hnot1, ↓reduceIte]
      · intro i hi
        simp only [Nat.zero_le, ↓reduceIte]
        dsimp only [s2, s1]
        by_cases hi0 : i = 0
        · subst hi0
          rw [Nat.add_zero, bitIfSelf, bitIf _ _ _ _ (by omega), hb0, nat_add_testBit_eq]
          simp [rippleCarry, Bool.xor_comm]
        · rw [bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega), hB i hi]
          have hge1 : 1 ≤ i := by omega
          simp [hge1]
      · intro i hi; omega
      · intro q hq
        dsimp only [s2, s1]
        by_cases hq0 : q = 2 * n
        · subst hq0
          rw [bitIf _ _ _ _ (by omega), bitIfSelf, hc0]
          cases (testBitN a 0 && testBitN b 0) <;> rfl
        · rw [bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (Ne.symm hq0)]
          exact hHi q (by omega)
    | succ m =>
      -- Step k = m + 2 down to m + 1
      let j := m + 1
      have hjLt : j < n := by omega
      have hcm : testBitN s (2 * n + j - 1) = rippleCarry a b j := by
        have h1 : 2 * n + j - 1 = 2 * n + m := by omega
        rw [h1]; exact hC m (by omega)
      have hcj : testBitN s (2 * n + j) = rippleCarry a b (j + 1) := hC j (by omega)
      have haj : testBitN s j = xor (testBitN a j) (rippleCarry a b j) := by
        have := hA j hjLt
        have hc : 0 < j ∧ j < m + 1 + 1 := by omega
        simp only [hc] at this; exact this
      have hbj : testBitN s (n + j) = xor (testBitN b j) (rippleCarry a b j) := by
        have := hB j hjLt
        have h1 : ¬ (m + 1 + 1 ≤ j) := by omega
        have h2 : 0 < j := by omega
        simp only [h1, h2, ↓reduceIte] at this; exact this
      let cj := rippleCarry a b j
      let s1 := if cj then flipBitN s (2 * n + j) else s
      have hs1_t : testBitN s1 (2 * n + j) = (xor (testBitN a j) cj && xor (testBitN b j) cj) := by
        dsimp only [s1]; rw [bitIfSelf, hcj]
        have hStepEq := gidney_carry_step_eq (testBitN a j) (testBitN b j) cj
        change xor (rippleCarry a b (j + 1)) cj = _
        have hdef : rippleCarry a b (j + 1) = ((testBitN a j && testBitN b j) || (testBitN a j && cj) || (testBitN b j && cj)) := rfl
        rw [hdef, ← hStepEq]
        cases cj <;> cases ((xor (testBitN a j) false) && (xor (testBitN b j) false)) <;>
          cases ((xor (testBitN a j) true) && (xor (testBitN b j) true)) <;> rfl
      have hs1_a : testBitN s1 j = xor (testBitN a j) cj := by dsimp only [s1]; rw [bitIf _ _ _ _ (by omega), haj]
      have hs1_b : testBitN s1 (n + j) = xor (testBitN b j) cj := by dsimp only [s1]; rw [bitIf _ _ _ _ (by omega), hbj]
      let abj := xor (testBitN a j) cj && xor (testBitN b j) cj
      let s2 := if abj then flipBitN s1 (2 * n + j) else s1
      have hs2_cm : testBitN s2 (2 * n + j - 1) = cj := by
        dsimp only [s2, s1]; rw [bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega), hcm]
      let s3 := if cj then flipBitN s2 j else s2
      have hs3_a : testBitN s3 j = testBitN a j := by
        dsimp only [s3, s2, s1]; rw [bitIfSelf, bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega), haj]
        change xor (xor (testBitN a j) cj) cj = testBitN a j
        cases testBitN a j <;> cases cj <;> rfl
      let s4 := if testBitN a j then flipBitN s3 (n + j) else s3
      have hStep4 : runBitmask
          [.cx (2 * n + j - 1) (2 * n + j), .andUncomp j (n + j) (2 * n + j),
           .cx (2 * n + j - 1) j, .cx j (n + j)] s = some s4 := by
        simp only [runBitmask, stepBitmask]
        have hne1 : (2 * n + j - 1 == 2 * n + j) = false := beq_false_of_ne (by omega)
        have hne2 : (2 * n + j - 1 == j) = false := beq_false_of_ne (by omega)
        have hne3 : (j == n + j) = false := beq_false_of_ne (by omega)
        have hD : (j == n + j || j == 2 * n + j || n + j == 2 * n + j) = false := by
          simp [beq_false_of_ne (by omega : j ≠ n + j), beq_false_of_ne (by omega : j ≠ 2 * n + j),
                beq_false_of_ne (by omega : n + j ≠ 2 * n + j)]
        simp only [hne1, hcm, Bool.false_eq_true, ↓reduceIte]
        change (match stepBitmask s1 (.andUncomp j (n + j) (2 * n + j)) with | none => none | some s' => _) = some s4
        simp only [stepBitmask, hD, hs1_t, hs1_a, hs1_b, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        change (match stepBitmask s2 (.cx (2 * n + j - 1) j) with | none => none | some s' => _) = some s4
        simp only [stepBitmask, hne2, hs2_cm, Bool.false_eq_true, ↓reduceIte]
        change (match stepBitmask s3 (.cx j (n + j)) with | none => none | some s' => some s') = some s4
        simp only [stepBitmask, hne3, hs3_a, Bool.false_eq_true, ↓reduceIte]
        rfl
      have hInvNext : bwdStatePred n a b j s4 := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro i hi
          dsimp only [s4, s3, s2, s1]
          rw [bitIf _ _ _ _ (by omega)]
          by_cases hij : i = j
          · subst hij
            have hnot : ¬ (0 < j ∧ j < j) := by omega
            simp only [hnot, ↓reduceIte]
            exact hs3_a
          · rw [bitIf _ _ _ _ (Ne.symm hij), bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega), hA i hi]
            by_cases hlt : 0 < i ∧ i < j
            · have hlt' : 0 < i ∧ i < m + 1 + 1 := by omega
              simp only [hlt, hlt']
            · have hlt' : ¬ (0 < i ∧ i < m + 1 + 1) := by omega
              simp only [hlt, hlt', ↓reduceIte]
        · intro i hi
          dsimp only [s4, s3, s2, s1]
          by_cases hij : i = j
          · subst hij
            simp only [Nat.le_refl, ↓reduceIte]
            rw [bitIfSelf, bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega), hbj, nat_add_testBit_eq]
            change xor (xor (testBitN b j) cj) (testBitN a j) = xor (xor (testBitN a j) (testBitN b j)) cj
            cases testBitN a j <;> cases testBitN b j <;> cases cj <;> rfl
          · rw [bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega), hB i hi]
            by_cases hge : j ≤ i
            · have hge' : m + 1 + 1 ≤ i := by omega
              simp only [hge, hge', ↓reduceIte]
            · have hge' : ¬ (m + 1 + 1 ≤ i) := by omega
              simp only [hge, hge', ↓reduceIte]
        · intro i hi
          dsimp only [s4, s3, s2, s1]
          rw [bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega)]
          exact hC i (by omega)
        · intro q hq
          dsimp only [s4, s3, s2, s1]
          by_cases hqj : q = 2 * n + j
          · subst hqj
            rw [bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega), bitIfSelf]
            change xor (testBitN s1 (2 * n + j)) abj = false
            rw [hs1_t]
            change xor abj abj = false
            cases abj <;> rfl
          · rw [bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (Ne.symm hqj), bitIf _ _ _ _ (Ne.symm hqj)]
            exact hHi q (by omega)
      rcases ih s4 (by omega) hInvNext with ⟨sFin, hRunRest, hFinPred⟩
      refine ⟨sFin, ?_, hFinPred⟩
      simp only [gidneyRippleBwd, runBitmask_append]
      change (match runBitmask [.cx (2 * n + j - 1) (2 * n + j), .andUncomp j (n + j) (2 * n + j),
                                .cx (2 * n + j - 1) j, .cx j (n + j)] s with
              | none => none
              | some s' => runBitmask (gidneyRippleBwd n j) s') = some sFin
      rw [hStep4]
      exact hRunRest

/-- **Universal `n`-Bit Gidney Ripple-Carry Modular Adder Theorem** (`∀ n ≥ 1, ∀ a b : BitVec n`):
    Certifies BOTH `td1` (`W = 3n`) and `compact` (`W = 3n - 1`) Gidney adders for ALL `2^(2n)` inputs:
    every compute/uncompute precondition holds, `a` is preserved, `b` becomes `(a + b) mod 2^n`,
    and ALL carry & `aux` ancillas are restored to `0`! -/
theorem gidney_ripple_adder_universal (useTd1 : Bool) (n : Nat) (hn : 1 ≤ n) (a b : BitVec n) :
    runBitmask (gidneyRippleAdderOps useTd1 n) (a.toNat ||| (b.toNat <<< n)) =
      some (a.toNat ||| ((a + b).toNat <<< n)) := by
  have ha : a.toNat < 2 ^ n := a.isLt
  have hb : b.toNat < 2 ^ n := b.isLt
  have hab : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ n := BitVec.toNat_add a b
  by_cases hn1 : n = 1
  · subst hn1
    rw [hab]
    have ha2 : a.toNat = 0 ∨ a.toNat = 1 := by omega
    have hb2 : b.toNat = 0 ∨ b.toNat = 1 := by omega
    cases useTd1 <;> rcases ha2 with ha0 | ha0 <;> rcases hb2 with hb0 | hb0 <;>
      simp [ha0, hb0, gidneyRippleAdderOps, runBitmask, stepBitmask, testBitN, flipBitN]
  · have hn2 : 2 ≤ n := by omega
    have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
    have hn1f : (n == 1) = false := beq_false_of_ne hn1
    simp only [gidneyRippleAdderOps, hn0, hn1f, Bool.false_eq_true, ↓reduceIte, runBitmask_append]
    rcases gidneyRippleFwd_invariant useTd1 n a.toNat b.toNat (n - 1) ha hb (Nat.le_refl _) hn2 with
      ⟨sFwd, hRunFwd, ⟨hA, hB, hC, hHi⟩⟩
    rw [hRunFwd]
    dsimp only []
    -- Top bit step: cx (n-1) (2n-1); cx (3n-2) (2n-1)
    have haTop : testBitN sFwd (n - 1) = testBitN a.toNat (n - 1) := by
      have := hA (n - 1) (by omega)
      have hnot : ¬ (0 < n - 1 ∧ n - 1 < n - 1) := by omega
      simp only [hnot, ↓reduceIte] at this; exact this
    have hbTop : testBitN sFwd (2 * n - 1) = testBitN b.toNat (n - 1) := by
      have h1 : 2 * n - 1 = n + (n - 1) := by omega
      rw [h1]; have := hB (n - 1) (by omega)
      have hnot : ¬ (0 < n - 1 ∧ n - 1 < n - 1) := by omega
      simp only [hnot, ↓reduceIte] at this; exact this
    have hcTop : testBitN sFwd (3 * n - 2) = rippleCarry a.toNat b.toNat (n - 1) := by
      have h1 : 3 * n - 2 = 2 * n + (n - 2) := by omega
      have h2 : n - 2 + 1 = n - 1 := by omega
      rw [h1, ← h2]; exact hC (n - 2) (by omega)
    let sMid1 := if testBitN a.toNat (n - 1) then flipBitN sFwd (2 * n - 1) else sFwd
    let sMid2 := if rippleCarry a.toNat b.toNat (n - 1) then flipBitN sMid1 (2 * n - 1) else sMid1
    have bitIf : ∀ (u : Nat) (cond : Bool) (w r : Nat) (hwr : w ≠ r),
        testBitN (if cond then flipBitN u w else u) r = testBitN u r := by
      intro u cond w r hwr; cases cond <;> simp [testBitN_flipBitN_ne _ _ _ hwr]
    have bitIfSelf : ∀ (u : Nat) (cond : Bool) (w : Nat),
        testBitN (if cond then flipBitN u w else u) w = xor (testBitN u w) cond := by
      intro u cond w; cases cond <;> simp [testBitN_flipBitN_self]
    have hsMid1_c : testBitN sMid1 (3 * n - 2) = rippleCarry a.toNat b.toNat (n - 1) := by
      dsimp only [sMid1]; rw [bitIf _ _ _ _ (by omega), hcTop]
    have hMidStep : runBitmask [.cx (n - 1) (2 * n - 1), .cx (3 * n - 2) (2 * n - 1)] sFwd = some sMid2 := by
      simp only [runBitmask, stepBitmask]
      have hne1 : (n - 1 == 2 * n - 1) = false := beq_false_of_ne (by omega)
      have hne2 : (3 * n - 2 == 2 * n - 1) = false := beq_false_of_ne (by omega)
      simp only [hne1, haTop, Bool.false_eq_true, ↓reduceIte]
      change (match stepBitmask sMid1 (.cx (3 * n - 2) (2 * n - 1)) with | none => none | some s' => some s') = some sMid2
      simp only [stepBitmask, hne2, hsMid1_c, Bool.false_eq_true, ↓reduceIte]
      rfl
    rw [hMidStep]
    dsimp only []
    have hBwdInv : bwdStatePred n a.toNat b.toNat (n - 1) sMid2 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i hi
        dsimp only [sMid2, sMid1]
        rw [bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega)]
        exact hA i hi
      · intro i hi
        dsimp only [sMid2, sMid1]
        by_cases htop : i = n - 1
        · subst htop
          have h1 : n + (n - 1) = 2 * n - 1 := by omega
          rw [h1, bitIfSelf, bitIfSelf, hbTop, nat_add_testBit_eq]
          simp only [Nat.le_refl, ↓reduceIte]
          cases testBitN a.toNat (n - 1) <;> cases testBitN b.toNat (n - 1) <;> cases rippleCarry a.toNat b.toNat (n - 1) <;> rfl
        · have hne : 2 * n - 1 ≠ n + i := by omega
          have hlt : ¬ (n - 1 ≤ i) := by omega
          rw [bitIf _ _ _ _ hne, bitIf _ _ _ _ hne, hB i hi]
          simp only [hlt, ↓reduceIte]
          by_cases hi0 : 0 < i
          · have hboth : 0 < i ∧ i < n - 1 := by omega
            simp [hi0, hboth]
          · simp [hi0]
      · intro i hi
        dsimp only [sMid2, sMid1]
        rw [bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega)]
        exact hC i hi
      · intro q hq
        dsimp only [sMid2, sMid1]
        rw [bitIf _ _ _ _ (by omega), bitIf _ _ _ _ (by omega)]
        exact hHi q hq
    rcases gidneyRippleBwd_invariant n a.toNat b.toNat (n - 1) sMid2 (Nat.le_refl _) hn2 hBwdInv with
      ⟨sFin, hRunBwd, ⟨hFA, hFB, _, hFHi⟩⟩
    rw [hRunBwd]
    congr 1
    apply Nat.eq_of_testBit_eq
    intro q
    rw [← testBitN_eq, ← testBitN_eq]
    by_cases hq1 : q < n
    · have hA_q := hFA q hq1
      have hnot : ¬ (0 < q ∧ q < 0) := by omega
      simp only [hnot, ↓reduceIte] at hA_q
      rw [hA_q, testBitN_eq, testBitN_eq, Nat.testBit_or, Nat.testBit_shiftLeft]
      have : ¬ (n ≤ q) := by omega
      simp [this]
    · by_cases hq2 : q < 2 * n
      · let i := q - n
        have hi : i < n := by omega
        have hqi : q = n + i := by omega
        rw [hqi]
        have hB_i := hFB i hi
        simp only [Nat.zero_le, ↓reduceIte] at hB_i
        rw [hB_i, testBitN_eq, testBitN_eq, Nat.testBit_or, Nat.testBit_shiftLeft]
        have ha0 : a.toNat.testBit (n + i) = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
        have hge : n ≤ n + i := by omega
        have hsub : n + i - n = i := by omega
        rw [ha0, hab, Nat.testBit_mod_two_pow]
        simp [hge, hsub, hi]
      · have hHi_q := hFHi q (by omega)
        rw [hHi_q, testBitN_eq, Nat.testBit_or, Nat.testBit_shiftLeft]
        have ha0 : a.toNat.testBit q = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
        have hge : n ≤ q := by omega
        have hnotlt : ¬ (q - n < n) := by omega
        simp [ha0, hge, hab, Nat.testBit_mod_two_pow, hnotlt]

/-- Universal 32-bit specialization: BOTH 96-qubit `gidney_mod32_adder_td1` and 95-qubit
    `gidney_mod32_adder_compact` are exact across ALL `2^64` input pairs `(a, b) ∈ (BitVec 32)²`! -/
theorem gidney_mod32_adders_universal_all_2pow64 :
    (∀ a b : BitVec 32,
      runBitmask (gidneyRippleAdderOps true 32) (a.toNat ||| (b.toNat <<< 32)) =
        some (a.toNat ||| ((a + b).toNat <<< 32))) ∧
    (∀ a b : BitVec 32,
      runBitmask (gidneyRippleAdderOps false 32) (a.toNat ||| (b.toNat <<< 32)) =
        some (a.toNat ||| ((a + b).toNat <<< 32))) :=
  ⟨fun a b => gidney_ripple_adder_universal true 32 (by decide) a b,
   fun a b => gidney_ripple_adder_universal false 32 (by decide) a b⟩

/-! ### Part 3: Universal 32-Bit `Ch`, `Maj`, CSA, and 6-CSA + 2-CPA `SHA-256` Round Theorems -/

def ch32 (e f g : BitVec 32) : BitVec 32 := (e &&& f) ^^^ ((~~~e) &&& g)
def maj32 (a b c : BitVec 32) : BitVec 32 := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

/-- Universal 1-AND Gidney `Ch` identity over all `2^96` 32-bit triples. -/
theorem sha256_ch32_gidney_universal (e f g : BitVec 32) :
    g ^^^ (e &&& (f ^^^ g)) = ch32 e f g := by
  unfold ch32
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases e.getLsbD i <;> cases f.getLsbD i <;> cases g.getLsbD i <;> rfl

/-- Universal 1-AND Gidney `Maj` identity over all `2^96` 32-bit triples. -/
theorem sha256_maj32_gidney_universal (a b c : BitVec 32) :
    a ^^^ ((b ^^^ a) &&& (c ^^^ a)) = maj32 a b c := by
  unfold maj32
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

/-- Fundamental arithmetic-bitwise identity `x + y = (x ^^^ y) + 2 * (x &&& y)` for ALL `x, y : Nat`. -/
private theorem nat_add_eq_xor_add_two_and (x y : Nat) :
    x + y = (x ^^^ y) + 2 * (x &&& y) := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp
    · have hx2 : x / 2 < x := Nat.div_lt_self (by omega) (by decide)
      have hrec := ih (x / 2) hx2 (y / 2)
      have hxor : (x ^^^ y) = 2 * ((x / 2) ^^^ (y / 2)) + ((x % 2) ^^^ (y % 2)) := by
        have hlt2 : (x % 2) ^^^ (y % 2) < 2 := by
          have hxm : x % 2 = 0 ∨ x % 2 = 1 := by omega
          have hym : y % 2 = 0 ∨ y % 2 = 1 := by omega
          rcases hxm with hxm | hxm <;> rcases hym with hym | hym <;> rw [hxm, hym] <;> decide
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          simp only [Nat.testBit_zero]
          have hxm : x % 2 = 0 ∨ x % 2 = 1 := by omega
          have hym : y % 2 = 0 ∨ y % 2 = 1 := by omega
          rcases hxm with hxm | hxm <;> rcases hym with hym | hym <;>
            simp [hxm, hym]
        | succ k =>
          have h1 : (2 * ((x / 2) ^^^ (y / 2)) + ((x % 2) ^^^ (y % 2))) / 2 = (x / 2) ^^^ (y / 2) := by omega
          rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, h1, Nat.testBit_xor]
      have hand : (x &&& y) = 2 * ((x / 2) &&& (y / 2)) + ((x % 2) &&& (y % 2)) := by
        have hlt2 : (x % 2) &&& (y % 2) < 2 := by
          have hxm : x % 2 = 0 ∨ x % 2 = 1 := by omega
          have hym : y % 2 = 0 ∨ y % 2 = 1 := by omega
          rcases hxm with hxm | hxm <;> rcases hym with hym | hym <;> rw [hxm, hym] <;> decide
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          simp only [Nat.testBit_zero]
          have hxm : x % 2 = 0 ∨ x % 2 = 1 := by omega
          have hym : y % 2 = 0 ∨ y % 2 = 1 := by omega
          rcases hxm with hxm | hxm <;> rcases hym with hym | hym <;>
            simp [hxm, hym]
        | succ k =>
          have h1 : (2 * ((x / 2) &&& (y / 2)) + ((x % 2) &&& (y % 2))) / 2 = (x / 2) &&& (y / 2) := by omega
          rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, h1, Nat.testBit_and]
      have hbit : x % 2 + y % 2 = ((x % 2) ^^^ (y % 2)) + 2 * ((x % 2) &&& (y % 2)) := by
        have hxm : x % 2 < 2 := Nat.mod_lt x (by decide)
        have hym : y % 2 < 2 := Nat.mod_lt y (by decide)
        match x % 2, hxm, y % 2, hym with
        | 0, _, 0, _ => rfl
        | 0, _, 1, _ => rfl
        | 1, _, 0, _ => rfl
        | 1, _, 1, _ => rfl
        | _ + 2, h, _, _ => omega
        | _, _, _ + 2, h => omega
      omega

/-- Fundamental 3-to-2 carry-save identity over `Nat`: `x + y + z = (x ^^^ y ^^^ z) + 2 * maj(x, y, z)`. -/
private theorem nat_csa_exact (x y z : Nat) :
    x + y + z = (x ^^^ y ^^^ z) + 2 * ((x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)) := by
  have h1 := nat_add_eq_xor_add_two_and x y
  have h2 := nat_add_eq_xor_add_two_and (x ^^^ y) z
  have hdisj : ((x &&& y) &&& ((x ^^^ y) &&& z)) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> rfl
  have hsumAnd : (x &&& y) + ((x ^^^ y) &&& z) = (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z) := by
    rw [nat_add_eq_xor_add_two_and, hdisj, Nat.mul_zero, Nat.add_zero]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> rfl
  omega

/-- **Universal 32-Bit Carry-Save Adder Theorem** (`csa32_universal`, all `2^96` inputs):
    `(x ^^^ y ^^^ z) + ((maj32 x y z) <<< 1) = x + y + z` in `BitVec 32`. -/
theorem csa32_universal (x y z : BitVec 32) :
    (x ^^^ y ^^^ z) + ((maj32 x y z) <<< 1) = x + y + z := by
  apply BitVec.eq_of_toNat_eq
  unfold maj32
  simp only [BitVec.toNat_add, BitVec.toNat_xor, BitVec.toNat_and, BitVec.toNat_shiftLeft]
  have hnat := nat_csa_exact x.toNat y.toNat z.toNat
  have hshl : ((x.toNat &&& y.toNat) ^^^ (x.toNat &&& z.toNat) ^^^ (y.toNat &&& z.toNat)) <<< 1 =
              2 * ((x.toNat &&& y.toNat) ^^^ (x.toNat &&& z.toNat) ^^^ (y.toNat &&& z.toNat)) := by
    rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]
  rw [hshl]
  have hmod : (((x.toNat ^^^ y.toNat ^^^ z.toNat) + (2 * ((x.toNat &&& y.toNat) ^^^ (x.toNat &&& z.toNat) ^^^ (y.toNat &&& z.toNat))) % 2 ^ 32) % 2 ^ 32) =
              ((x.toNat ^^^ y.toNat ^^^ z.toNat) + 2 * ((x.toNat &&& y.toNat) ^^^ (x.toNat &&& z.toNat) ^^^ (y.toNat &&& z.toNat))) % 2 ^ 32 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hmod, ← hnat]
  symm
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- **Universal 5-Term `SHA-256` `T₁` CSA Tree Theorem** (all `2^160` inputs):
    3 chained 3-to-2 carry-save adders compress `h + Σ₁(e) + Ch(e,f,g) + K_t + W_t` into `(s3, c3)` with `s3 + c3 = T₁`. -/
theorem sha256_t1_csa_5term_universal (h sig1 ch kt wt : BitVec 32) :
    let s1 := h ^^^ kt ^^^ wt
    let c1 := (maj32 h kt wt) <<< 1
    let s2 := s1 ^^^ c1 ^^^ sig1
    let c2 := (maj32 s1 c1 sig1) <<< 1
    let s3 := s2 ^^^ c2 ^^^ ch
    let c3 := (maj32 s2 c2 ch) <<< 1
    s3 + c3 = h + sig1 + ch + kt + wt := by
  dsimp only []
  rw [csa32_universal, csa32_universal, csa32_universal]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add]
  have hMod : ∀ u v w : Nat, ((u + v) % 2 ^ 32 + w) % 2 ^ 32 = (u + v + w) % 2 ^ 32 := by
    intro u v w; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  simp only [hMod]
  congr 1
  omega

/-- **Universal Full 6-CSA + 2-CPA `SHA-256` Round Algebraic Theorem** (all `2^320` inputs):
    Certifies that the exact 6-CSA + 2-CPA schedule of `sha256_round_csa_td1` computes
    `new_e = d + T₁` and `new_a = T₁ + T₂` universally for every `(a,b,c,d,e,f,g,h,K_t,W_t) ∈ (BitVec 32)^10`. -/
theorem sha256_round_csa_algebraic_universal
    (a b c d e f g h kt wt : BitVec 32) :
    let ch := ch32 e f g
    let maj := maj32 a b c
    let s1 := h ^^^ kt ^^^ wt
    let c1 := (maj32 h kt wt) <<< 1
    let s2 := s1 ^^^ c1 ^^^ bigSigma1 e
    let c2 := (maj32 s1 c1 (bigSigma1 e)) <<< 1
    let s3 := s2 ^^^ c2 ^^^ ch
    let c3 := (maj32 s2 c2 ch) <<< 1
    let s4 := s3 ^^^ c3 ^^^ bigSigma0 a
    let c4 := (maj32 s3 c3 (bigSigma0 a)) <<< 1
    let s5 := s4 ^^^ c4 ^^^ maj
    let c5 := (maj32 s4 c4 maj) <<< 1
    let s6 := s3 ^^^ c3 ^^^ d
    let c6 := (maj32 s3 c3 d) <<< 1
    let t1 := h + bigSigma1 e + ch + kt + wt
    let t2 := bigSigma0 a + maj
    s6 + c6 = d + t1 ∧ s5 + c5 = t1 + t2 := by
  dsimp only []
  have ht1 : (h ^^^ kt ^^^ wt ^^^ (maj32 h kt wt <<< 1) ^^^ bigSigma1 e ^^^
      (maj32 (h ^^^ kt ^^^ wt) (maj32 h kt wt <<< 1) (bigSigma1 e) <<< 1) ^^^ ch32 e f g) +
      (maj32 (h ^^^ kt ^^^ wt ^^^ (maj32 h kt wt <<< 1) ^^^ bigSigma1 e)
             (maj32 (h ^^^ kt ^^^ wt) (maj32 h kt wt <<< 1) (bigSigma1 e) <<< 1)
             (ch32 e f g) <<< 1) =
      h + bigSigma1 e + ch32 e f g + kt + wt :=
    sha256_t1_csa_5term_universal h (bigSigma1 e) (ch32 e f g) kt wt
  constructor
  · rw [csa32_universal, ht1]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, Nat.add_comm]
  · rw [csa32_universal, csa32_universal, ht1]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add]
    have hMod : ∀ u v w : Nat, ((u + v) % 2 ^ 32 + w) % 2 ^ 32 = (u + v + w) % 2 ^ 32 := by
      intro u v w; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hModR : ∀ u v w : Nat, (u + (v + w) % 2 ^ 32) % 2 ^ 32 = (u + v + w) % 2 ^ 32 := by
      intro u v w; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    simp only [hMod, hModR]

/-! ### Part 4: Concrete Pure-Kernel Execution of Actual `W = 96`, `W = 95`, & `W = 926` Circuits -/

/-- Emit a 32-bit `gidney_mod32_csa_td1` block matching `sha256_round_csa_td1.qasm` gate-for-gate. -/
private def emitCsa32 (xOff yOff zOff sOff cOff auxOff : Nat) (zPerm : Option (List Nat) := none) : List GidneyOp :=
  let zWire (i : Nat) : Nat :=
    match zPerm with
    | none => zOff + i
    | some p => zOff + p.getD i i
  let carryOps := (List.range 31).flatMap fun i =>
    let zw := zWire i
    [.cx (xOff + i) (yOff + i),
     .cx (xOff + i) zw,
     .andTd1 (yOff + i) zw (cOff + i + 1) (auxOff + i),
     .cx (xOff + i) (cOff + i + 1),
     .cx (xOff + i) zw,
     .cx (xOff + i) (yOff + i)]
  let sumOps := (List.range 32).flatMap fun i =>
    [.cx (xOff + i) (sOff + i),
     .cx (yOff + i) (sOff + i),
     .cx (zWire i) (sOff + i)]
  carryOps ++ sumOps

/-- Emit a 32-bit `gidney_mod32_adder_td1` block on arbitrary register offsets matching `sha256_round_csa_td1.qasm`. -/
private def emitCpa32 (aOff bOff cOff auxWire : Nat) : List GidneyOp :=
  let fwd0 : List GidneyOp := [.andTd1 aOff bOff cOff auxWire]
  let fwdRest := (List.range 30).flatMap fun j =>
    let i := j + 1
    [.cx (cOff + i - 1) (aOff + i),
     .cx (cOff + i - 1) (bOff + i),
     .andTd1 (aOff + i) (bOff + i) (cOff + i) auxWire,
     .cx (cOff + i - 1) (cOff + i)]
  let mid : List GidneyOp := [.cx (aOff + 31) (bOff + 31), .cx (cOff + 30) (bOff + 31)]
  let bwdRest := (List.range 30).reverse.flatMap fun j =>
    let i := j + 1
    [.cx (cOff + i - 1) (cOff + i),
     .andUncomp (aOff + i) (bOff + i) (cOff + i),
     .cx (cOff + i - 1) (aOff + i),
     .cx (aOff + i) (bOff + i)]
  let bwd0 : List GidneyOp := [.andUncomp aOff bOff cOff, .cx aOff bOff]
  fwd0 ++ fwdRest ++ mid ++ bwdRest ++ bwd0

/-- Execute a list of circuit stages sequentially (`runBitmaskStages stages = runBitmask stages.flatten`),
    keeping pure-kernel call-stack depth bounded by `max(stage.length) ≤ 340` (zero `maxRecDepth` needed!). -/
def runBitmaskStages : List (List GidneyOp) → Nat → Option Nat
  | [], s => some s
  | st :: rest, s =>
    match runBitmask st s with
    | none => none
    | some s' => runBitmaskStages rest s'

theorem runBitmask_flatten (stages : List (List GidneyOp)) (s : Nat) :
    runBitmask stages.flatten s = runBitmaskStages stages s := by
  induction stages generalizing s with
  | nil => rfl
  | cons st rest ih =>
    simp only [List.flatten_cons, runBitmask_append, runBitmaskStages]
    cases runBitmask st s with
    | none => rfl
    | some s' => exact ih s'

/-- The 13 modular stages of the 926-qubit `sha256_round_csa_td1` circuit (each stage `≤ 340` gates). -/
def sha256RoundCsaTd1Stages : List (List GidneyOp) :=
  let chMaj := (List.range 32).flatMap fun i =>
    [.cx (192 + i) (160 + i),
     .andTd1 (128 + i) (160 + i) (320 + i) (830 + i),
     .cx (192 + i) (160 + i),
     .cx (192 + i) (320 + i),
     .cx i (32 + i),
     .cx i (64 + i),
     .andTd1 (32 + i) (64 + i) (352 + i) (862 + i),
     .cx i (352 + i),
     .cx i (64 + i),
     .cx i (32 + i)]
  let sig1Fwd := BigSigma1.minDepthGates.map fun (c, t) => GidneyOp.cx (128 + c) (128 + t)
  let sig1Inv := BigSigma1.minDepthGates.reverse.map fun (c, t) => GidneyOp.cx (128 + c) (128 + t)
  let sig0Fwd := BigSigma0.minDepthGates.map fun (c, t) => GidneyOp.cx c t
  let sig0Inv := BigSigma0.minDepthGates.reverse.map fun (c, t) => GidneyOp.cx c t
  let csa1 := emitCsa32 224 256 288 384 416 894 none
  let csa2 := emitCsa32 384 416 128 448 480 894 (some BigSigma1.minDepthPerm)
  let csa3 := emitCsa32 448 480 320 512 544 894 none
  let csa4 := emitCsa32 512 544   0 640 672 862 (some BigSigma0.minDepthPerm)
  let csa5 := emitCsa32 640 672 352 704 736 894 none
  let csa6 := emitCsa32 512 544  96 576 608 830 none
  let cpa1 := emitCpa32 608 576 768 830
  let cpa2 := emitCpa32 736 704 799 862
  [chMaj, sig1Fwd, sig0Fwd, csa1, csa2, sig1Inv, csa3, csa4, sig0Inv, csa5, csa6, cpa1, cpa2]

/-- Concrete 926-qubit `sha256_round_csa_td1` gate list matching `qasm/gadgets/sha256_round_csa_td1.qasm`
    gate-for-gate (verified 3-way by `python/verify_btc_quantum_json.py`). -/
def sha256RoundCsaTd1Ops : List GidneyOp := sha256RoundCsaTd1Stages.flatten

private theorem countUncomp_append (xs ys : List GidneyOp) :
    countUncomp (xs ++ ys) = countUncomp xs + countUncomp ys := by
  induction xs with
  | nil => simp [countUncomp]
  | cons op rest ih => cases op <;> simp [countUncomp, ih, Nat.add_assoc, Nat.add_comm]

private theorem countUncomp_flatten (stages : List (List GidneyOp)) :
    countUncomp stages.flatten = (stages.map countUncomp).foldl (· + ·) 0 := by
  have aux : ∀ (acc : Nat) (ss : List (List GidneyOp)),
      (ss.map countUncomp).foldl (· + ·) acc = acc + countUncomp ss.flatten := by
    intro acc ss
    induction ss generalizing acc with
    | nil => simp [countUncomp]
    | cons st rest ih =>
      simp only [List.map_cons, List.foldl_cons, List.flatten_cons, countUncomp_append, ih, Nat.add_assoc]
  rw [aux 0 stages, Nat.zero_add]

/-- Exact count of mid-circuit measurements in `sha256RoundCsaTd1Ops` is `62` (`2 × 31`). -/
theorem sha256_round_csa_td1_uncomp_count :
    countUncomp sha256RoundCsaTd1Ops = 62 := by
  unfold sha256RoundCsaTd1Ops
  rw [countUncomp_flatten]
  decide +kernel

/-- Pack 10 32-bit words `(a,b,c,d,e,f,g,h,K,W)` into the initial 926-qubit bitmask `q[0..319]`. -/
def packSha256RoundInputs (a b c d e f g h kt wt : UInt32) : Nat :=
  a.toNat ||| (b.toNat <<< 32) ||| (c.toNat <<< 64) ||| (d.toNat <<< 96) |||
  (e.toNat <<< 128) ||| (f.toNat <<< 160) ||| (g.toNat <<< 192) ||| (h.toNat <<< 224) |||
  (kt.toNat <<< 256) ||| (wt.toNat <<< 288)

/-- Pure FIPS 180-4 single-round reference `(new_a, new_e)` for `(a,b,c,d,e,f,g,h,K_t,W_t)`. -/
def fipsSha256RoundOut (a b c d e f g h kt wt : UInt32) : UInt32 × UInt32 :=
  let rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))
  let s1 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
  let ch := (e &&& f) ^^^ ((~~~e) &&& g)
  let t1 := h + s1 + ch + kt + wt
  let s0 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
  let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
  let t2 := s0 + maj
  (t1 + t2, d + t1)

/-- Parameterized staged `SHA-256` round checker for any stage list. -/
def checkStagedSha256Round (stages : List (List GidneyOp)) (a b c d e f g h kt wt : UInt32) : Bool :=
  let init := packSha256RoundInputs a b c d e f g h kt wt
  match runBitmaskStages stages init with
  | none => false
  | some out =>
    let (expA, expE) := fipsSha256RoundOut a b c d e f g h kt wt
    let mask32 : Nat := (1 <<< 32) - 1
    let inputsPreserved := (out &&& ((1 <<< 320) - 1)) == init
    let gotE := (out >>> 576) &&& mask32
    let gotA := (out >>> 704) &&& mask32
    let ancillasClean := (out >>> 768) == 0
    inputsPreserved && (gotE == expE.toNat) && (gotA == expA.toNat) && ancillasClean

/-- Check that running `sha256RoundCsaTd1Ops` on `(a..h, kt, wt)` satisfies EVERY Gidney
    precondition, preserves all 10 input registers `q[0..319]`, computes exact FIPS 180-4
    `new_e` in `q[576..607]` and `new_a` in `q[704..735]`, and restores all 158 carry+aux
    ancillas `q[768..925]` to `0`. -/
def checkSha256RoundConcrete (a b c d e f g h kt wt : UInt32) : Bool :=
  checkStagedSha256Round sha256RoundCsaTd1Stages a b c d e f g h kt wt

/-- Concrete pure-kernel execution of 96-qubit `gidney_mod32_adder_td1` and 95-qubit
    `gidney_mod32_adder_compact` on boundary & cryptographic 32-bit pairs. -/
theorem gidney_mod32_adders_concrete_samples :
    let pairs : List (BitVec 32 × BitVec 32) := [
      (0x00000000#32, 0x00000000#32),
      (0xFFFFFFFF#32, 0x00000001#32),
      (0xFFFFFFFF#32, 0xFFFFFFFF#32),
      (0x55555555#32, 0xAAAAAAAA#32),
      (0x6a09e667#32, 0x428a2f98#32),
      (0x5be0cd19#32, 0x61626380#32)
    ]
    pairs.all (fun (a, b) =>
      runBitmask (gidneyRippleAdderOps true 32) (a.toNat ||| (b.toNat <<< 32)) ==
        some (a.toNat ||| ((a + b).toNat <<< 32)) &&
      runBitmask (gidneyRippleAdderOps false 32) (a.toNat ||| (b.toNat <<< 32)) ==
        some (a.toNat ||| ((a + b).toNat <<< 32))) = true := by
  decide +kernel

/-- Concrete pure-kernel execution of the ACTUAL 926-qubit `sha256_round_csa_td1` circuit on
    **NIST FIPS 180-4 `"abc"` Round 0** (`W₀ = 0x61626380`, `K₀ = 0x428a2f98`):
    verifies all 312 `gidney_and_td1` and 62 `andUncomp` preconditions, input preservation,
    bit-for-bit FIPS 180-4 match (`new_a`, `new_e`), and `0` leaked carry/aux ancillas! -/
theorem sha256_round_csa_td1_nist_abc_round0 :
    checkSha256RoundConcrete
      0x6a09e667 0xbb67ae85 0x3c6ef372 0xa54ff53a
      0x510e527f 0x9b05688c 0x1f83d9ab 0x5be0cd19
      0x428a2f98 0x61626380 = true := by
  decide +kernel

/-- Concrete pure-kernel execution of the ACTUAL 926-qubit `sha256_round_csa_td1` circuit on
    **Bitcoin Genesis Block Header Round 0** (`W₀ = 0x01000000`, `K₀ = 0x428a2f98`):
    verifies all 312 `gidney_and_td1` and 62 `andUncomp` preconditions, input preservation,
    bit-for-bit FIPS 180-4 match (`new_a`, `new_e`), and `0` leaked carry/aux ancillas! -/
theorem sha256_round_csa_td1_genesis_round0 :
    checkSha256RoundConcrete
      0x6a09e667 0xbb67ae85 0x3c6ef372 0xa54ff53a
      0x510e527f 0x9b05688c 0x1f83d9ab 0x5be0cd19
      0x428a2f98 0x01000000 = true := by
  decide +kernel

/-- Abstract helper lifting any checked staged circuit execution to exact `ℤ[ω][1/2]` quantum semantics
    without unfolding concrete gate lists during type-checking. -/
private theorem lift_staged_sha256_round_quantum
    (ops : List GidneyOp) (stages : List (List GidneyOp))
    (hFlat : ops = stages.flatten) (hCnt : countUncomp ops = 62)
    (a b c d e f g h kt wt : UInt32) (bs : List Bool) (hLen : bs.length = 62)
    (hCheck : checkStagedSha256Round stages a b c d e f g h kt wt = true) :
    let init := packSha256RoundInputs a b c d e f g h kt wt
    ∃ sFinal : Nat,
      (sFinal &&& ((1 <<< 320) - 1)) = init ∧
      ((sFinal >>> 576) &&& ((1 <<< 32) - 1)) = (fipsSha256RoundOut a b c d e f g h kt wt).2.toNat ∧
      ((sFinal >>> 704) &&& ((1 <<< 32) - 1)) = (fipsSha256RoundOut a b c d e f g h kt wt).1.toNat ∧
      (sFinal >>> 768) = 0 ∧
      (execGidneyQ ops bs (ExactQState.basis init)).1 ∧
      ExactQState.equiv
        (execGidneyQ ops bs (ExactQState.basis init)).2
        (ExactQState.scaleInvSqrt2Pow 62 (ExactQState.basis sFinal)) := by
  intro init
  unfold checkStagedSha256Round at hCheck
  dsimp only [] at hCheck
  cases hRunSt : runBitmaskStages stages init with
  | none => rw [hRunSt] at hCheck; exact Bool.noConfusion hCheck
  | some sFinal =>
    rw [hRunSt] at hCheck
    simp only [Bool.and_eq_true, beq_iff_eq] at hCheck
    have hRun : runBitmask ops init = some sFinal := by
      rw [hFlat, runBitmask_flatten, hRunSt]
    have hSound := gidney_compositional_soundness ops bs init sFinal (by rw [hLen, hCnt]) hRun
    rw [hCnt] at hSound
    exact ⟨sFinal, hCheck.1.1.1, hCheck.1.1.2, hCheck.1.2, hCheck.2, hSound.1, hSound.2⟩

/-- Direct `ℤ[ω][1/2]` quantum semantics corollary for the 926-qubit `sha256_round_csa_td1`
    on NIST `"abc"` Round 0 across ALL `2^62` measurement branch combinations `bs : List Bool`! -/
theorem sha256_round_csa_td1_quantum_abc_all_2pow62_branches (bs : List Bool) (hLen : bs.length = 62) :
    let init := packSha256RoundInputs
      0x6a09e667 0xbb67ae85 0x3c6ef372 0xa54ff53a
      0x510e527f 0x9b05688c 0x1f83d9ab 0x5be0cd19
      0x428a2f98 0x61626380
    ∃ sFinal : Nat,
      (sFinal &&& ((1 <<< 320) - 1)) = init ∧
      ((sFinal >>> 576) &&& ((1 <<< 32) - 1)) =
        (fipsSha256RoundOut 0x6a09e667 0xbb67ae85 0x3c6ef372 0xa54ff53a
          0x510e527f 0x9b05688c 0x1f83d9ab 0x5be0cd19 0x428a2f98 0x61626380).2.toNat ∧
      ((sFinal >>> 704) &&& ((1 <<< 32) - 1)) =
        (fipsSha256RoundOut 0x6a09e667 0xbb67ae85 0x3c6ef372 0xa54ff53a
          0x510e527f 0x9b05688c 0x1f83d9ab 0x5be0cd19 0x428a2f98 0x61626380).1.toNat ∧
      (sFinal >>> 768) = 0 ∧
      (execGidneyQ sha256RoundCsaTd1Ops bs (ExactQState.basis init)).1 ∧
      ExactQState.equiv
        (execGidneyQ sha256RoundCsaTd1Ops bs (ExactQState.basis init)).2
        (ExactQState.scaleInvSqrt2Pow 62 (ExactQState.basis sFinal)) :=
  lift_staged_sha256_round_quantum sha256RoundCsaTd1Ops sha256RoundCsaTd1Stages rfl
    sha256_round_csa_td1_uncomp_count
    0x6a09e667 0xbb67ae85 0x3c6ef372 0xa54ff53a
    0x510e527f 0x9b05688c 0x1f83d9ab 0x5be0cd19
    0x428a2f98 0x61626380 bs hLen sha256_round_csa_td1_nist_abc_round0

/-- Direct `ℤ[ω][1/2]` quantum semantics corollary for the 926-qubit `sha256_round_csa_td1`
    on Bitcoin Genesis Block Header Round 0 across ALL `2^62` measurement branches! -/
theorem sha256_round_csa_td1_quantum_genesis_all_2pow62_branches (bs : List Bool) (hLen : bs.length = 62) :
    let init := packSha256RoundInputs
      0x6a09e667 0xbb67ae85 0x3c6ef372 0xa54ff53a
      0x510e527f 0x9b05688c 0x1f83d9ab 0x5be0cd19
      0x428a2f98 0x01000000
    ∃ sFinal : Nat,
      (sFinal &&& ((1 <<< 320) - 1)) = init ∧
      ((sFinal >>> 576) &&& ((1 <<< 32) - 1)) =
        (fipsSha256RoundOut 0x6a09e667 0xbb67ae85 0x3c6ef372 0xa54ff53a
          0x510e527f 0x9b05688c 0x1f83d9ab 0x5be0cd19 0x428a2f98 0x01000000).2.toNat ∧
      ((sFinal >>> 704) &&& ((1 <<< 32) - 1)) =
        (fipsSha256RoundOut 0x6a09e667 0xbb67ae85 0x3c6ef372 0xa54ff53a
          0x510e527f 0x9b05688c 0x1f83d9ab 0x5be0cd19 0x428a2f98 0x01000000).1.toNat ∧
      (sFinal >>> 768) = 0 ∧
      (execGidneyQ sha256RoundCsaTd1Ops bs (ExactQState.basis init)).1 ∧
      ExactQState.equiv
        (execGidneyQ sha256RoundCsaTd1Ops bs (ExactQState.basis init)).2
        (ExactQState.scaleInvSqrt2Pow 62 (ExactQState.basis sFinal)) :=
  lift_staged_sha256_round_quantum sha256RoundCsaTd1Ops sha256RoundCsaTd1Stages rfl
    sha256_round_csa_td1_uncomp_count
    0x6a09e667 0xbb67ae85 0x3c6ef372 0xa54ff53a
    0x510e527f 0x9b05688c 0x1f83d9ab 0x5be0cd19
    0x428a2f98 0x01000000 bs hLen sha256_round_csa_td1_genesis_round0

end BtcQuantum
