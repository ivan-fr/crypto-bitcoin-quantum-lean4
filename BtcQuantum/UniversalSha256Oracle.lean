import BtcQuantum.Linear32
import BtcQuantum.Records.BigSigma0
import BtcQuantum.Records.BigSigma1
import BtcQuantum.Records.SmallSigma0
import BtcQuantum.Records.SmallSigma1
import BtcQuantum.QuantumSemantics
import BtcQuantum.LargeCircuitFunctional

/-!
# BtcQuantum.UniversalSha256Oracle

Pure-kernel Lean 4.37.0 (zero Mathlib) universal certification of:
1. **Concrete 926-Qubit `sha256_round_csa_td1` Circuit (`∀ a b c d e f g h kt wt : BitVec 32`)**:
   Closes the gap between algebraic identities and the actual 2,912-op concrete
   926-qubit circuit `sha256RoundCsaTd1Ops` (synced gate-for-gate with
   `qasm/gadgets/sha256_round_csa_td1.qasm`), proving universally across ALL
   `2^320` inputs and ALL `2^62` measurement branches (`2^382` total pairs!) that:
   - every Gidney compute (`t = 0, aux = 0`) and uncompute (`t = a ∧ b`) precondition holds;
   - all 10 input registers `q[0..319]` are preserved bit-for-bit;
   - `q[576..607]` holds exact FIPS 180-4 `new_e = d + T₁` and `q[704..735]` holds
     exact FIPS 180-4 `new_a = T₁ + T₂`;
   - all 158 carry & aux ancilla qubits `q[768..925]` are restored to `0`;
   - exact `ℤ[ω][1/2]` quantum execution yields exact Born probability `2^-62` per
     measurement branch (total `1`), exact `+1` relative phase, and zero ancilla leakage.
   Also proves universal wire-embedded theorems for concrete 32-bit `Ch32`, `Maj32`,
   `CSA32`, `gidney_mod32_adder_td1`, and `gidney_mod32_adder_compact` at arbitrary
   disjoint wire offsets.
2. **Complete Reversible 64-Round `SHA-256` & Bitcoin `SHA256d` Grover Phase Oracles**:
   Formalizes the full 64-round reversible `SHA-256` compression pipeline (message
   schedule expansion via certified 0-ancilla `σ₀`/`σ₁` + 64 chained copies of the
   universally proved 926-qubit `sha256RoundCsaTd1Ops` + Davies–Meyer feedforward),
   exact LIFO Bennett mirror uncomputation, a concrete reversible Gidney `n`-bit / 256-bit
   unsigned inclusive `hash ≤ target` comparator matching Bitcoin Core `src/pow.cpp`
   (`CheckProofOfWorkImpl`, accepting `hash < target` and `hash = target` and rejecting
   `hash > target` with zero extra T-gates or ancillas over `<`), and exact `ℤ[ω][1/2]`
   superposition Grover phase oracles for both 1-block `SHA-256` (`∀ M : Fin 16 → BitVec 32`,
   all `2^512` blocks) and Bitcoin `SHA256d` PoW target oracles (both 2-compression
   fixed-midstate and full 3-compression 80-byte header), proving exact phase kickback
   and 100% disentanglement & zero-restoration of EVERY intermediate register.
-/

namespace BtcQuantum

open BtcQuantum.Records

/-! ### Part 1: Frame, Wire-Embedding, and Register-Read Lemmas for `GidneyOp` -/

/-- The unique target wire whose bit can be modified by a `GidneyOp`. -/
def GidneyOp.targetWire : GidneyOp → Nat
  | .x q => q
  | .cx _ t => t
  | .andTd1 _ _ t _ => t
  | .andCompact _ _ t => t
  | .andUncomp _ _ t => t

/-- Wire-renaming homomorphism on `GidneyOp`. -/
def GidneyOp.mapWires (f : Nat → Nat) : GidneyOp → GidneyOp
  | .x q => .x (f q)
  | .cx c t => .cx (f c) (f t)
  | .andTd1 a b t aux => .andTd1 (f a) (f b) (f t) (f aux)
  | .andCompact a b t => .andCompact (f a) (f b) (f t)
  | .andUncomp a b t => .andUncomp (f a) (f b) (f t)

/-- Predicate stating that all qubit indices referenced by `op` are strictly below `bound`. -/
def GidneyOp.wiresLt (bound : Nat) : GidneyOp → Prop
  | .x q => q < bound
  | .cx c t => c < bound ∧ t < bound
  | .andTd1 a b t aux => a < bound ∧ b < bound ∧ t < bound ∧ aux < bound
  | .andCompact a b t => a < bound ∧ b < bound ∧ t < bound
  | .andUncomp a b t => a < bound ∧ b < bound ∧ t < bound

/-- Extract a 32-bit word from bitmask `s` starting at qubit offset `off`. -/
def readWord32 (s off : Nat) : BitVec 32 :=
  BitVec.ofNat 32 ((s >>> off) &&& ((1 <<< 32) - 1))

/-- Predicate asserting that qubits `[off .. off+31]` of bitmask `s` equal `w : BitVec 32`. -/
def wordAt (s off : Nat) (w : BitVec 32) : Prop :=
  ∀ i : Nat, i < 32 → testBitN s (off + i) = w.getLsbD i

private theorem bitIf_ne (u : Nat) (cond : Bool) (w r : Nat) (hwr : w ≠ r) :
    testBitN (if cond then flipBitN u w else u) r = testBitN u r := by
  cases cond <;> simp [testBitN_flipBitN_ne _ _ _ hwr]

private theorem bitIf_self (u : Nat) (cond : Bool) (w : Nat) :
    testBitN (if cond then flipBitN u w else u) w = xor (testBitN u w) cond := by
  cases cond <;> simp [testBitN_flipBitN_self]

theorem readWord32_getLsbD (s off i : Nat) (hi : i < 32) :
    (readWord32 s off).getLsbD i = testBitN s (off + i) := by
  unfold readWord32
  rw [testBitN_eq, BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and, Nat.testBit_and, Nat.testBit_shiftRight]
  have hmask : ((1 <<< 32) - 1).testBit i = true := by
    have h1 : (1 <<< 32) - 1 = 2 ^ 32 - 1 := by decide
    rw [h1, Nat.testBit_two_pow_sub_one]
    simp [hi]
  rw [hmask, Bool.and_true]

theorem readWord32_eq_of_wordAt {s off : Nat} {w : BitVec 32} (h : wordAt s off w) :
    readWord32 s off = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [readWord32_getLsbD s off i hi, h i hi]

theorem wordAt_readWord32 (s off : Nat) : wordAt s off (readWord32 s off) :=
  fun i hi => (readWord32_getLsbD s off i hi).symm

/-- **Single-Gate Frame Lemma**: if `stepBitmask s op = some s'`, any wire `q ≠ op.targetWire`
    is bit-for-bit unchanged. -/
theorem stepBitmask_frame (op : GidneyOp) (s s' q : Nat)
    (hStep : stepBitmask s op = some s') (hne : op.targetWire ≠ q) :
    testBitN s' q = testBitN s q := by
  cases op with
  | x w =>
    simp only [stepBitmask, Option.some.injEq] at hStep
    subst hStep
    exact testBitN_flipBitN_ne s w q hne
  | cx c t =>
    simp only [stepBitmask] at hStep
    split at hStep
    · cases hStep
    · simp only [Option.some.injEq] at hStep
      subst hStep
      exact bitIf_ne s (testBitN s c) t q hne
  | andTd1 a b t aux =>
    simp only [stepBitmask] at hStep
    split at hStep
    · cases hStep
    · split at hStep
      · cases hStep
      · simp only [Option.some.injEq] at hStep
        subst hStep
        exact bitIf_ne s (testBitN s a && testBitN s b) t q hne
  | andCompact a b t =>
    simp only [stepBitmask] at hStep
    split at hStep
    · cases hStep
    · split at hStep
      · cases hStep
      · simp only [Option.some.injEq] at hStep
        subst hStep
        exact bitIf_ne s (testBitN s a && testBitN s b) t q hne
  | andUncomp a b t =>
    simp only [stepBitmask] at hStep
    split at hStep
    · cases hStep
    · split at hStep
      · cases hStep
      · simp only [Option.some.injEq] at hStep
        subst hStep
        exact bitIf_ne s (testBitN s t) t q hne

/-- **Universal Program Frame Lemma (`runBitmask_frame`)**:
    for any Gidney program `ops`, any wire `q` that is not a target of any gate in `ops`
    is left bit-for-bit unchanged by `runBitmask ops`. -/
theorem runBitmask_frame (ops : List GidneyOp) (s s' q : Nat)
    (hRun : runBitmask ops s = some s')
    (hNot : ∀ op ∈ ops, op.targetWire ≠ q) :
    testBitN s' q = testBitN s q := by
  induction ops generalizing s with
  | nil =>
    simp only [runBitmask, Option.some.injEq] at hRun
    subst hRun; rfl
  | cons op rest ih =>
    simp only [runBitmask] at hRun
    cases hSt : stepBitmask s op with
    | none => rw [hSt] at hRun; cases hRun
    | some s1 =>
      rw [hSt] at hRun
      have hRest := ih s1 hRun (fun g hg => hNot g (List.mem_cons_of_mem op hg))
      have hHead := stepBitmask_frame op s s1 q hSt (hNot op (List.mem_cons_self ..))
      exact hRest.trans hHead

/-- **Single-Gate Wire-Embedding Lemma**: if `f` is injective on `{0..W-1}`, `op.wiresLt W`,
    and `sBig` agrees with `sSmall` along `f`, then executing `op.mapWires f` on `sBig`
    succeeds whenever `op` succeeds on `sSmall`, preserves agreement along `f`, and leaves
    all wires outside `f([0..W-1])` untouched. -/
theorem stepBitmask_embed (W : Nat) (f : Nat → Nat)
    (hfInj : ∀ i j, i < W → j < W → f i = f j → i = j)
    (op : GidneyOp) (hLt : op.wiresLt W) (sSmall sSmall' sBig : Nat)
    (hAgree : ∀ i, i < W → testBitN sBig (f i) = testBitN sSmall i)
    (hStep : stepBitmask sSmall op = some sSmall') :
    ∃ sBig', stepBitmask sBig (op.mapWires f) = some sBig' ∧
      (∀ i, i < W → testBitN sBig' (f i) = testBitN sSmall' i) ∧
      (∀ q, (∀ i, i < W → f i ≠ q) → testBitN sBig' q = testBitN sBig q) := by
  have beqMap : ∀ i j, i < W → j < W → (f i == f j) = (i == j) := by
    intro i j hi hj
    cases h : (i == j)
    · apply beq_false_of_ne
      intro heq
      have := hfInj i j hi hj heq
      rw [this, beq_self_eq_true] at h
      exact Bool.noConfusion h
    · rw [eq_of_beq h, beq_self_eq_true]
  cases op with
  | x q =>
    simp only [stepBitmask, Option.some.injEq] at hStep
    subst hStep
    refine ⟨flipBitN sBig (f q), rfl, ?_, ?_⟩
    · intro i hi
      by_cases hiq : i = q
      · subst hiq; rw [testBitN_flipBitN_self, testBitN_flipBitN_self, hAgree i hi]
      · have hne : f q ≠ f i := fun heq => hiq (hfInj i q hi hLt heq.symm)
        rw [testBitN_flipBitN_ne _ _ _ hne, testBitN_flipBitN_ne _ _ _ (Ne.symm hiq), hAgree i hi]
    · intro r hr
      exact testBitN_flipBitN_ne sBig (f q) r (hr q hLt)
  | cx c t =>
    rcases hLt with ⟨hc, ht⟩
    simp only [stepBitmask] at hStep
    by_cases hct : (c == t) = true
    · simp [hct] at hStep
    · simp only [hct, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStep
      subst hStep
      have hctF : (c == t) = false := by cases h : (c == t) <;> simp_all
      refine ⟨if testBitN sBig (f c) then flipBitN sBig (f t) else sBig, ?_, ?_, ?_⟩
      · simp [GidneyOp.mapWires, stepBitmask, beqMap c t hc ht, hctF]
      · intro i hi
        rw [hAgree c hc]
        by_cases hit : i = t
        · subst hit; rw [bitIf_self, bitIf_self, hAgree i hi]
        · have hne : f t ≠ f i := fun heq => hit (hfInj i t hi ht heq.symm)
          rw [bitIf_ne _ _ _ _ hne, bitIf_ne _ _ _ _ (Ne.symm hit), hAgree i hi]
      · intro r hr
        exact bitIf_ne _ _ _ _ (hr t ht)
  | andTd1 a b t aux =>
    rcases hLt with ⟨ha, hb, ht, haux⟩
    simp only [stepBitmask] at hStep
    by_cases hBad : (a == b || a == t || b == t || a == aux || b == aux || t == aux) = true
    · simp [hBad] at hStep
    · by_cases hAnc : (testBitN sSmall t || testBitN sSmall aux) = true
      · simp [hBad, hAnc] at hStep
      · simp only [hBad, hAnc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStep
        subst hStep
        have hBadF : (a == b || a == t || b == t || a == aux || b == aux || t == aux) = false := by
          cases h : (a == b || a == t || b == t || a == aux || b == aux || t == aux) <;> simp_all
        have hAncF : (testBitN sSmall t || testBitN sSmall aux) = false := by
          cases h : (testBitN sSmall t || testBitN sSmall aux) <;> simp_all
        refine ⟨if testBitN sBig (f a) && testBitN sBig (f b) then flipBitN sBig (f t) else sBig, ?_, ?_, ?_⟩
        · simp only [GidneyOp.mapWires, stepBitmask,
                     beqMap a b ha hb, beqMap a t ha ht, beqMap b t hb ht,
                     beqMap a aux ha haux, beqMap b aux hb haux, beqMap t aux ht haux,
                     hBadF, hAgree t ht, hAgree aux haux, hAncF, Bool.false_eq_true, ↓reduceIte]
        · intro i hi
          rw [hAgree a ha, hAgree b hb]
          by_cases hit : i = t
          · subst hit; rw [bitIf_self, bitIf_self, hAgree i hi]
          · have hne : f t ≠ f i := fun heq => hit (hfInj i t hi ht heq.symm)
            rw [bitIf_ne _ _ _ _ hne, bitIf_ne _ _ _ _ (Ne.symm hit), hAgree i hi]
        · intro r hr
          exact bitIf_ne _ _ _ _ (hr t ht)
  | andCompact a b t =>
    rcases hLt with ⟨ha, hb, ht⟩
    simp only [stepBitmask] at hStep
    by_cases hBad : (a == b || a == t || b == t) = true
    · simp [hBad] at hStep
    · by_cases hAnc : testBitN sSmall t = true
      · simp [hBad, hAnc] at hStep
      · simp only [hBad, hAnc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStep
        subst hStep
        have hBadF : (a == b || a == t || b == t) = false := by
          cases h : (a == b || a == t || b == t) <;> simp_all
        have hAncF : testBitN sSmall t = false := by
          cases h : testBitN sSmall t <;> simp_all
        refine ⟨if testBitN sBig (f a) && testBitN sBig (f b) then flipBitN sBig (f t) else sBig, ?_, ?_, ?_⟩
        · simp only [GidneyOp.mapWires, stepBitmask,
                     beqMap a b ha hb, beqMap a t ha ht, beqMap b t hb ht,
                     hBadF, hAgree t ht, hAncF, Bool.false_eq_true, ↓reduceIte]
        · intro i hi
          rw [hAgree a ha, hAgree b hb]
          by_cases hit : i = t
          · subst hit; rw [bitIf_self, bitIf_self, hAgree i hi]
          · have hne : f t ≠ f i := fun heq => hit (hfInj i t hi ht heq.symm)
            rw [bitIf_ne _ _ _ _ hne, bitIf_ne _ _ _ _ (Ne.symm hit), hAgree i hi]
        · intro r hr
          exact bitIf_ne _ _ _ _ (hr t ht)
  | andUncomp a b t =>
    rcases hLt with ⟨ha, hb, ht⟩
    simp only [stepBitmask] at hStep
    by_cases hBad : (a == b || a == t || b == t) = true
    · simp [hBad] at hStep
    · by_cases hPre : (testBitN sSmall t != (testBitN sSmall a && testBitN sSmall b)) = true
      · simp [hBad, hPre] at hStep
      · simp only [hBad, hPre, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStep
        subst hStep
        have hBadF : (a == b || a == t || b == t) = false := by
          cases h : (a == b || a == t || b == t) <;> simp_all
        have hPreF : (testBitN sSmall t != (testBitN sSmall a && testBitN sSmall b)) = false := by
          cases h : (testBitN sSmall t != (testBitN sSmall a && testBitN sSmall b)) <;> simp_all
        refine ⟨if testBitN sBig (f t) then flipBitN sBig (f t) else sBig, ?_, ?_, ?_⟩
        · simp only [GidneyOp.mapWires, stepBitmask,
                     beqMap a b ha hb, beqMap a t ha ht, beqMap b t hb ht,
                     hBadF, hAgree t ht, hAgree a ha, hAgree b hb, hPreF, Bool.false_eq_true, ↓reduceIte]
        · intro i hi
          rw [hAgree t ht]
          by_cases hit : i = t
          · subst hit; rw [bitIf_self, bitIf_self, hAgree i hi]
          · have hne : f t ≠ f i := fun heq => hit (hfInj i t hi ht heq.symm)
            rw [bitIf_ne _ _ _ _ hne, bitIf_ne _ _ _ _ (Ne.symm hit), hAgree i hi]
        · intro r hr
          exact bitIf_ne _ _ _ _ (hr t ht)

/-- **Universal Program Wire-Embedding Theorem (`runBitmask_embed`)**:
    lifts any verified Gidney program `ops` on `{0..W-1}` to an arbitrary injective wire map `f`
    inside a larger circuit state `sBig`, preserving every external wire untouched. -/
theorem runBitmask_embed (W : Nat) (f : Nat → Nat)
    (hfInj : ∀ i j, i < W → j < W → f i = f j → i = j)
    (ops : List GidneyOp) (hLt : ∀ op ∈ ops, op.wiresLt W)
    (sSmall sSmall' sBig : Nat)
    (hAgree : ∀ i, i < W → testBitN sBig (f i) = testBitN sSmall i)
    (hRun : runBitmask ops sSmall = some sSmall') :
    ∃ sBig', runBitmask (ops.map (GidneyOp.mapWires f)) sBig = some sBig' ∧
      (∀ i, i < W → testBitN sBig' (f i) = testBitN sSmall' i) ∧
      (∀ q, (∀ i, i < W → f i ≠ q) → testBitN sBig' q = testBitN sBig q) := by
  induction ops generalizing sSmall sBig with
  | nil =>
    simp only [runBitmask, Option.some.injEq] at hRun
    subst hRun
    exact ⟨sBig, rfl, hAgree, fun _ _ => rfl⟩
  | cons op rest ih =>
    simp only [runBitmask] at hRun
    cases hSt : stepBitmask sSmall op with
    | none => rw [hSt] at hRun; cases hRun
    | some sSmall1 =>
      rw [hSt] at hRun
      rcases stepBitmask_embed W f hfInj op (hLt op (List.mem_cons_self ..)) sSmall sSmall1 sBig hAgree hSt with
        ⟨sBig1, hStepBig, hAgree1, hFrame1⟩
      rcases ih (fun g hg => hLt g (List.mem_cons_of_mem op hg)) sSmall1 sBig1 hAgree1 hRun with
        ⟨sBig', hRunRest, hAgreeFin, hFrameRest⟩
      refine ⟨sBig', ?_, hAgreeFin, ?_⟩
      · simp only [List.map_cons, runBitmask, hStepBig]
        exact hRunRest
      · intro q hq
        exact (hFrameRest q hq).trans (hFrame1 q hq)

/-! ### Part 2: Universal Concrete Sub-Circuit Theorems (`Ch32`, `Maj32`, `CSA32`, `CPA32`, `BigSigma0/1`) -/

/-- Concrete 32-bit `Ch` gate list on offsets `(eOff, fOff, gOff, outOff, auxOff)`. -/
def emitCh32 (eOff fOff gOff outOff auxOff : Nat) : List GidneyOp :=
  (List.range 32).flatMap fun i =>
    [.cx (gOff + i) (fOff + i),
     .andTd1 (eOff + i) (fOff + i) (outOff + i) (auxOff + i),
     .cx (gOff + i) (fOff + i),
     .cx (gOff + i) (outOff + i)]

/-- Concrete 32-bit `Maj` gate list on offsets `(aOff, bOff, cOff, outOff, auxOff)`. -/
def emitMaj32 (aOff bOff cOff outOff auxOff : Nat) : List GidneyOp :=
  (List.range 32).flatMap fun i =>
    [.cx (aOff + i) (bOff + i),
     .cx (aOff + i) (cOff + i),
     .andTd1 (bOff + i) (cOff + i) (outOff + i) (auxOff + i),
     .cx (aOff + i) (outOff + i),
     .cx (aOff + i) (cOff + i),
     .cx (aOff + i) (bOff + i)]

/-- Single-bit `Ch` execution lemma. -/
private theorem runBitmask_ch1 (e f g out aux s : Nat)
    (hef : e ≠ f) (_heg : e ≠ g) (heo : e ≠ out) (hea : e ≠ aux)
    (hfg : f ≠ g) (hfo : f ≠ out) (hfa : f ≠ aux)
    (hgo : g ≠ out) (_hga : g ≠ aux) (hoa : out ≠ aux)
    (ho0 : testBitN s out = false) (ha0 : testBitN s aux = false) :
    ∃ s', runBitmask [.cx g f, .andTd1 e f out aux, .cx g f, .cx g out] s = some s' ∧
      testBitN s' out = xor (testBitN s g) (testBitN s e && xor (testBitN s f) (testBitN s g)) ∧
      (∀ q, q ≠ out → testBitN s' q = testBitN s q) := by
  let sg := testBitN s g
  let se := testBitN s e
  let sf := testBitN s f
  let s1 := if sg then flipBitN s f else s
  let s2 := if se && xor sf sg then flipBitN s1 out else s1
  let s3 := if sg then flipBitN s2 f else s2
  let s4 := if sg then flipBitN s3 out else s3
  have hs1_e : testBitN s1 e = se := bitIf_ne _ _ _ _ (Ne.symm hef)
  have hs1_f : testBitN s1 f = xor sf sg := bitIf_self _ _ _
  have hs1_o : testBitN s1 out = false := by rw [bitIf_ne _ _ _ _ hfo, ho0]
  have hs1_a : testBitN s1 aux = false := by rw [bitIf_ne _ _ _ _ hfa, ha0]
  have hs2_g : testBitN s2 g = sg := by
    dsimp only [s2, s1]; rw [bitIf_ne _ _ _ _ (Ne.symm hgo), bitIf_ne _ _ _ _ hfg]
  have hs3_g : testBitN s3 g = sg := by
    dsimp only [s3]; rw [bitIf_ne _ _ _ _ hfg, hs2_g]
  have hD : (e == f || e == out || f == out || e == aux || f == aux || out == aux) = false := by
    simp [beq_false_of_ne hef, beq_false_of_ne heo, beq_false_of_ne hfo,
          beq_false_of_ne hea, beq_false_of_ne hfa, beq_false_of_ne hoa]
  refine ⟨s4, ?_, ?_, ?_⟩
  · have h1 : stepBitmask s (.cx g f) = some s1 := by
      simp [stepBitmask, beq_false_of_ne (Ne.symm hfg), s1, sg]
    have h2 : stepBitmask s1 (.andTd1 e f out aux) = some s2 := by
      simp [stepBitmask, hD, hs1_o, hs1_a, hs1_e, hs1_f, s2]
    have h3 : stepBitmask s2 (.cx g f) = some s3 := by
      simp [stepBitmask, beq_false_of_ne (Ne.symm hfg), hs2_g, s3]
    have h4 : stepBitmask s3 (.cx g out) = some s4 := by
      simp [stepBitmask, beq_false_of_ne hgo, hs3_g, s4]
    simp only [runBitmask, h1, h2, h3, h4]
  · dsimp only [s4, s3, s2, s1]
    rw [bitIf_self, bitIf_ne _ _ _ _ hfo, bitIf_self, bitIf_ne _ _ _ _ hfo, ho0, Bool.false_xor, Bool.xor_comm]
  · intro q hq
    dsimp only [s4, s3, s2, s1]
    by_cases hqf : q = f
    · subst hqf
      rw [bitIf_ne _ _ _ _ (Ne.symm hq), bitIf_self, bitIf_ne _ _ _ _ (Ne.symm hq), bitIf_self]
      cases testBitN s q <;> cases sg <;> rfl
    · rw [bitIf_ne _ _ _ _ (Ne.symm hq), bitIf_ne _ _ _ _ (Ne.symm hqf),
          bitIf_ne _ _ _ _ (Ne.symm hq), bitIf_ne _ _ _ _ (Ne.symm hqf)]

/-- Single-bit `Maj` execution lemma. -/
private theorem runBitmask_maj1 (a b c out aux s : Nat)
    (hab : a ≠ b) (hac : a ≠ c) (hao : a ≠ out) (_haa : a ≠ aux)
    (hbc : b ≠ c) (hbo : b ≠ out) (hba : b ≠ aux)
    (hco : c ≠ out) (hca : c ≠ aux) (hoa : out ≠ aux)
    (ho0 : testBitN s out = false) (ha0 : testBitN s aux = false) :
    ∃ s', runBitmask [.cx a b, .cx a c, .andTd1 b c out aux, .cx a out, .cx a c, .cx a b] s = some s' ∧
      testBitN s' out = xor (testBitN s a) (xor (testBitN s b) (testBitN s a) && xor (testBitN s c) (testBitN s a)) ∧
      (∀ q, q ≠ out → testBitN s' q = testBitN s q) := by
  let sa := testBitN s a
  let sb := testBitN s b
  let sc := testBitN s c
  let s1 := if sa then flipBitN s b else s
  let s2 := if sa then flipBitN s1 c else s1
  let s3 := if xor sb sa && xor sc sa then flipBitN s2 out else s2
  let s4 := if sa then flipBitN s3 out else s3
  let s5 := if sa then flipBitN s4 c else s4
  let s6 := if sa then flipBitN s5 b else s5
  have hs1_a : testBitN s1 a = sa := bitIf_ne _ _ _ _ (Ne.symm hab)
  have hs2_a : testBitN s2 a = sa := by rw [bitIf_ne _ _ _ _ (Ne.symm hac), hs1_a]
  have hs2_b : testBitN s2 b = xor sb sa := by rw [bitIf_ne _ _ _ _ (Ne.symm hbc), bitIf_self]
  have hs2_c : testBitN s2 c = xor sc sa := by
    dsimp only [s2, s1]; rw [bitIf_self, bitIf_ne _ _ _ _ hbc]
  have hs2_o : testBitN s2 out = false := by rw [bitIf_ne _ _ _ _ hco, bitIf_ne _ _ _ _ hbo, ho0]
  have hs2_aux : testBitN s2 aux = false := by rw [bitIf_ne _ _ _ _ hca, bitIf_ne _ _ _ _ hba, ha0]
  have hs3_a : testBitN s3 a = sa := by rw [bitIf_ne _ _ _ _ (Ne.symm hao), hs2_a]
  have hs4_a : testBitN s4 a = sa := by rw [bitIf_ne _ _ _ _ (Ne.symm hao), hs3_a]
  have hs5_a : testBitN s5 a = sa := by rw [bitIf_ne _ _ _ _ (Ne.symm hac), hs4_a]
  have hD : (b == c || b == out || c == out || b == aux || c == aux || out == aux) = false := by
    simp [beq_false_of_ne hbc, beq_false_of_ne hbo, beq_false_of_ne hco,
          beq_false_of_ne hba, beq_false_of_ne hca, beq_false_of_ne hoa]
  refine ⟨s6, ?_, ?_, ?_⟩
  · have h1 : stepBitmask s (.cx a b) = some s1 := by simp [stepBitmask, beq_false_of_ne hab, s1, sa]
    have h2 : stepBitmask s1 (.cx a c) = some s2 := by simp [stepBitmask, beq_false_of_ne hac, hs1_a, s2]
    have h3 : stepBitmask s2 (.andTd1 b c out aux) = some s3 := by
      simp [stepBitmask, hD, hs2_o, hs2_aux, hs2_b, hs2_c, s3]
    have h4 : stepBitmask s3 (.cx a out) = some s4 := by simp [stepBitmask, beq_false_of_ne hao, hs3_a, s4]
    have h5 : stepBitmask s4 (.cx a c) = some s5 := by simp [stepBitmask, beq_false_of_ne hac, hs4_a, s5]
    have h6 : stepBitmask s5 (.cx a b) = some s6 := by simp [stepBitmask, beq_false_of_ne hab, hs5_a, s6]
    simp only [runBitmask, h1, h2, h3, h4, h5, h6]
  · dsimp only [s6, s5, s4, s3, s2, s1]
    rw [bitIf_ne _ _ _ _ hbo, bitIf_ne _ _ _ _ hco, bitIf_self, bitIf_self,
        bitIf_ne _ _ _ _ hco, bitIf_ne _ _ _ _ hbo, ho0, Bool.false_xor, Bool.xor_comm]
  · intro q hq
    dsimp only [s6, s5, s4, s3, s2, s1]
    by_cases hqb : q = b
    · subst hqb
      rw [bitIf_self, bitIf_ne _ _ _ _ (Ne.symm hbc), bitIf_ne _ _ _ _ (Ne.symm hq),
          bitIf_ne _ _ _ _ (Ne.symm hq), bitIf_ne _ _ _ _ (Ne.symm hbc), bitIf_self]
      cases testBitN s q <;> cases sa <;> rfl
    · by_cases hqc : q = c
      · subst hqc
        rw [bitIf_ne _ _ _ _ (Ne.symm hqb), bitIf_self, bitIf_ne _ _ _ _ (Ne.symm hq),
            bitIf_ne _ _ _ _ (Ne.symm hq), bitIf_self, bitIf_ne _ _ _ _ (Ne.symm hqb)]
        cases testBitN s q <;> cases sa <;> rfl
      · rw [bitIf_ne _ _ _ _ (Ne.symm hqb), bitIf_ne _ _ _ _ (Ne.symm hqc),
            bitIf_ne _ _ _ _ (Ne.symm hq), bitIf_ne _ _ _ _ (Ne.symm hq),
            bitIf_ne _ _ _ _ (Ne.symm hqc), bitIf_ne _ _ _ _ (Ne.symm hqb)]

/-- Two 32-qubit blocks `[a, a+32)` and `[b, b+32)` are disjoint. -/
def blkDisj (a b : Nat) : Prop := a + 32 ≤ b ∨ b + 32 ≤ a

private theorem blkDisj_ne {a b i j : Nat} (h : blkDisj a b) (hi : i < 32) (hj : j < 32) :
    a + i ≠ b + j := by
  rcases h with h | h <;> omega

/-- **Universal Concrete 32-bit `Ch` Gate-List Theorem** (all `2^96` triples at arbitrary disjoint offsets). -/
theorem concrete_ch32_gates_universal (eOff fOff gOff outOff auxOff s : Nat) (e f g : BitVec 32)
    (hef : blkDisj eOff fOff) (heg : blkDisj eOff gOff) (heo : blkDisj eOff outOff) (hea : blkDisj eOff auxOff)
    (hfg : blkDisj fOff gOff) (hfo : blkDisj fOff outOff) (hfa : blkDisj fOff auxOff)
    (hgo : blkDisj gOff outOff) (hga : blkDisj gOff auxOff) (hoa : blkDisj outOff auxOff)
    (he : wordAt s eOff e) (hf : wordAt s fOff f) (hg : wordAt s gOff g)
    (ho0 : ∀ i, i < 32 → testBitN s (outOff + i) = false)
    (ha0 : ∀ i, i < 32 → testBitN s (auxOff + i) = false) :
    ∃ s', runBitmask (emitCh32 eOff fOff gOff outOff auxOff) s = some s' ∧
      wordAt s' outOff (ch32 e f g) ∧
      (∀ q, ¬(outOff ≤ q ∧ q < outOff + 32) → testBitN s' q = testBitN s q) := by
  have hLoop : ∀ k : Nat, k ≤ 32 →
      ∃ s', runBitmask ((List.range k).flatMap fun i =>
        [.cx (gOff + i) (fOff + i), .andTd1 (eOff + i) (fOff + i) (outOff + i) (auxOff + i),
         .cx (gOff + i) (fOff + i), .cx (gOff + i) (outOff + i)]) s = some s' ∧
        (∀ i, i < k → testBitN s' (outOff + i) = (ch32 e f g).getLsbD i) ∧
        (∀ q, ¬(outOff ≤ q ∧ q < outOff + k) → testBitN s' q = testBitN s q) := by
    intro k hk
    induction k with
    | zero => exact ⟨s, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
    | succ k ih =>
      rcases ih (by omega) with ⟨s1, hRun1, hOut1, hFr1⟩
      have hk32 : k < 32 := by omega
      have hNotOut : ∀ x, blkDisj x outOff → ¬(outOff ≤ x + k ∧ x + k < outOff + k) := by
        intro x hx; rcases hx with h | h <;> omega
      have hNotAux : ¬(outOff ≤ auxOff + k ∧ auxOff + k < outOff + k) := by
        rcases hoa with h | h <;> omega
      have hNotSelf : ¬(outOff ≤ outOff + k ∧ outOff + k < outOff + k) := by omega
      rcases runBitmask_ch1 (eOff + k) (fOff + k) (gOff + k) (outOff + k) (auxOff + k) s1
        (blkDisj_ne hef hk32 hk32) (blkDisj_ne heg hk32 hk32) (blkDisj_ne heo hk32 hk32) (blkDisj_ne hea hk32 hk32)
        (blkDisj_ne hfg hk32 hk32) (blkDisj_ne hfo hk32 hk32) (blkDisj_ne hfa hk32 hk32)
        (blkDisj_ne hgo hk32 hk32) (blkDisj_ne hga hk32 hk32) (blkDisj_ne hoa hk32 hk32)
        (by rw [hFr1 _ hNotSelf, ho0 k hk32]) (by rw [hFr1 _ hNotAux, ha0 k hk32]) with
        ⟨s2, hStep, hOutK, hFrK⟩
      refine ⟨s2, ?_, ?_, ?_⟩
      · rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            runBitmask_append, hRun1]
        exact hStep
      · intro i hi
        by_cases hik : i = k
        · rcases hik with rfl
          rw [hOutK, hFr1 _ (hNotOut gOff hgo), hFr1 _ (hNotOut eOff heo), hFr1 _ (hNotOut fOff hfo),
              hg i hk32, he i hk32, hf i hk32, ← sha256_ch32_gidney_universal]
          simp [BitVec.getLsbD_xor, BitVec.getLsbD_and]
        · rw [hFrK (outOff + i) (by omega), hOut1 i (by omega)]
      · intro q hq
        rw [hFrK q (by omega), hFr1 q (by omega)]
  rcases hLoop 32 (Nat.le_refl 32) with ⟨s', hRun, hOut, hFr⟩
  exact ⟨s', hRun, hOut, hFr⟩

/-- **Universal Concrete 32-bit `Maj` Gate-List Theorem** (all `2^96` triples at arbitrary disjoint offsets). -/
theorem concrete_maj32_gates_universal (aOff bOff cOff outOff auxOff s : Nat) (a b c : BitVec 32)
    (hab : blkDisj aOff bOff) (hac : blkDisj aOff cOff) (hao : blkDisj aOff outOff) (haa : blkDisj aOff auxOff)
    (hbc : blkDisj bOff cOff) (hbo : blkDisj bOff outOff) (hba : blkDisj bOff auxOff)
    (hco : blkDisj cOff outOff) (hca : blkDisj cOff auxOff) (hoa : blkDisj outOff auxOff)
    (ha : wordAt s aOff a) (hb : wordAt s bOff b) (hc : wordAt s cOff c)
    (ho0 : ∀ i, i < 32 → testBitN s (outOff + i) = false)
    (ha0 : ∀ i, i < 32 → testBitN s (auxOff + i) = false) :
    ∃ s', runBitmask (emitMaj32 aOff bOff cOff outOff auxOff) s = some s' ∧
      wordAt s' outOff (maj32 a b c) ∧
      (∀ q, ¬(outOff ≤ q ∧ q < outOff + 32) → testBitN s' q = testBitN s q) := by
  have hLoop : ∀ k : Nat, k ≤ 32 →
      ∃ s', runBitmask ((List.range k).flatMap fun i =>
        [.cx (aOff + i) (bOff + i), .cx (aOff + i) (cOff + i),
         .andTd1 (bOff + i) (cOff + i) (outOff + i) (auxOff + i),
         .cx (aOff + i) (outOff + i), .cx (aOff + i) (cOff + i), .cx (aOff + i) (bOff + i)]) s = some s' ∧
        (∀ i, i < k → testBitN s' (outOff + i) = (maj32 a b c).getLsbD i) ∧
        (∀ q, ¬(outOff ≤ q ∧ q < outOff + k) → testBitN s' q = testBitN s q) := by
    intro k hk
    induction k with
    | zero => exact ⟨s, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
    | succ k ih =>
      rcases ih (by omega) with ⟨s1, hRun1, hOut1, hFr1⟩
      have hk32 : k < 32 := by omega
      have hNotOut : ∀ x, blkDisj x outOff → ¬(outOff ≤ x + k ∧ x + k < outOff + k) := by
        intro x hx; rcases hx with h | h <;> omega
      have hNotAux : ¬(outOff ≤ auxOff + k ∧ auxOff + k < outOff + k) := by
        rcases hoa with h | h <;> omega
      have hNotSelf : ¬(outOff ≤ outOff + k ∧ outOff + k < outOff + k) := by omega
      rcases runBitmask_maj1 (aOff + k) (bOff + k) (cOff + k) (outOff + k) (auxOff + k) s1
        (blkDisj_ne hab hk32 hk32) (blkDisj_ne hac hk32 hk32) (blkDisj_ne hao hk32 hk32) (blkDisj_ne haa hk32 hk32)
        (blkDisj_ne hbc hk32 hk32) (blkDisj_ne hbo hk32 hk32) (blkDisj_ne hba hk32 hk32)
        (blkDisj_ne hco hk32 hk32) (blkDisj_ne hca hk32 hk32) (blkDisj_ne hoa hk32 hk32)
        (by rw [hFr1 _ hNotSelf, ho0 k hk32]) (by rw [hFr1 _ hNotAux, ha0 k hk32]) with
        ⟨s2, hStep, hOutK, hFrK⟩
      refine ⟨s2, ?_, ?_, ?_⟩
      · rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            runBitmask_append, hRun1]
        exact hStep
      · intro i hi
        by_cases hik : i = k
        · rcases hik with rfl
          rw [hOutK, hFr1 _ (hNotOut aOff hao), hFr1 _ (hNotOut bOff hbo), hFr1 _ (hNotOut cOff hco),
              ha i hk32, hb i hk32, hc i hk32, ← sha256_maj32_gidney_universal]
          simp [BitVec.getLsbD_xor, BitVec.getLsbD_and]
        · rw [hFrK (outOff + i) (by omega), hOut1 i (by omega)]
      · intro q hq
        rw [hFrK q (by omega), hFr1 q (by omega)]
  rcases hLoop 32 (Nat.le_refl 32) with ⟨s', hRun, hOut, hFr⟩
  exact ⟨s', hRun, hOut, hFr⟩

/-- Helper: wire index for the `z` input of `emitCsa32`. -/
def csaZWire (zOff : Nat) (zPerm : Option (List Nat)) (i : Nat) : Nat :=
  match zPerm with
  | none => zOff + i
  | some p => zOff + p.getD i i

private theorem csaZWire_in (zOff : Nat) (zPerm : Option (List Nat)) (i : Nat) (hi : i < 32)
    (hBound : ∀ p, zPerm = some p → ∀ j, j < 32 → p.getD j j < 32) :
    zOff ≤ csaZWire zOff zPerm i ∧ csaZWire zOff zPerm i < zOff + 32 := by
  cases zPerm with
  | none => simp only [csaZWire]; omega
  | some p =>
    simp only [csaZWire]
    have := hBound p rfl i hi
    omega

private theorem emitCsa32_eq_csaZWire (xOff yOff zOff sOff cOff auxOff : Nat) (zPerm : Option (List Nat)) :
    emitCsa32 xOff yOff zOff sOff cOff auxOff zPerm =
      ((List.range 31).flatMap fun i =>
        [GidneyOp.cx (xOff + i) (yOff + i), .cx (xOff + i) (csaZWire zOff zPerm i),
         .andTd1 (yOff + i) (csaZWire zOff zPerm i) (cOff + i + 1) (auxOff + i),
         .cx (xOff + i) (cOff + i + 1), .cx (xOff + i) (csaZWire zOff zPerm i),
         .cx (xOff + i) (yOff + i)]) ++
      ((List.range 32).flatMap fun i =>
        [GidneyOp.cx (xOff + i) (sOff + i), .cx (yOff + i) (sOff + i),
         .cx (csaZWire zOff zPerm i) (sOff + i)]) := rfl

private theorem testBit_one_shiftLeft_sub_one (n q : Nat) :
    ((1 <<< n) - 1).testBit q = decide (q < n) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

/-- **Universal Concrete 32-bit CSA Gate-List Theorem (`concrete_csa32_gates_universal`)**:
    certifies `emitCsa32 xOff yOff zOff sOff cOff auxOff zPerm` (including arbitrary in-place
    wire permutation `zPerm` of the `z` operand, as used with `BigSigma0.minDepthPerm` and
    `BigSigma1.minDepthPerm` inside `sha256_round_csa_td1`) for ALL `2^96` triples `(x, y, z)`! -/
theorem concrete_csa32_gates_universal (xOff yOff zOff sOff cOff auxOff s : Nat)
    (zPerm : Option (List Nat)) (x y z : BitVec 32)
    (hxy : blkDisj xOff yOff) (hxz : blkDisj xOff zOff) (hxs : blkDisj xOff sOff)
    (hxc : blkDisj xOff cOff) (hxa : blkDisj xOff auxOff)
    (hyz : blkDisj yOff zOff) (hys : blkDisj yOff sOff) (hyc : blkDisj yOff cOff) (hya : blkDisj yOff auxOff)
    (hzs : blkDisj zOff sOff) (hzc : blkDisj zOff cOff) (hza : blkDisj zOff auxOff)
    (hsc : blkDisj sOff cOff) (_hsa : blkDisj sOff auxOff) (hca : blkDisj cOff auxOff)
    (hzPermBound : ∀ p, zPerm = some p → ∀ i, i < 32 → p.getD i i < 32)
    (hx : wordAt s xOff x) (hy : wordAt s yOff y)
    (hz : ∀ i, i < 32 → testBitN s (csaZWire zOff zPerm i) = z.getLsbD i)
    (hs0 : ∀ i, i < 32 → testBitN s (sOff + i) = false)
    (hc0 : ∀ i, i < 32 → testBitN s (cOff + i) = false)
    (ha0 : ∀ i, i < 31 → testBitN s (auxOff + i) = false) :
    ∃ s', runBitmask (emitCsa32 xOff yOff zOff sOff cOff auxOff zPerm) s = some s' ∧
      wordAt s' sOff (x ^^^ y ^^^ z) ∧
      wordAt s' cOff ((maj32 x y z) <<< 1) ∧
      (x ^^^ y ^^^ z) + ((maj32 x y z) <<< 1) = x + y + z ∧
      (∀ q, ¬(sOff ≤ q ∧ q < sOff + 32) → ¬(cOff ≤ q ∧ q < cOff + 32) → testBitN s' q = testBitN s q) := by
  let zWire := csaZWire zOff zPerm
  have hzIn : ∀ i, i < 32 → zOff ≤ zWire i ∧ zWire i < zOff + 32 :=
    fun i hi => csaZWire_in zOff zPerm i hi hzPermBound
  have hzNe : ∀ i j b, i < 32 → j < 32 → blkDisj zOff b → zWire i ≠ b + j := by
    intro i j b hi hj hdisj
    have ⟨hlo, hhi⟩ := hzIn i hi
    rcases hdisj with h | h <;> omega
  -- Phase 1: carryOps (31 lanes)
  have hCarry : ∀ k : Nat, k ≤ 31 →
      ∃ s1, runBitmask ((List.range k).flatMap fun i =>
        [.cx (xOff + i) (yOff + i), .cx (xOff + i) (zWire i),
         .andTd1 (yOff + i) (zWire i) (cOff + i + 1) (auxOff + i),
         .cx (xOff + i) (cOff + i + 1), .cx (xOff + i) (zWire i), .cx (xOff + i) (yOff + i)]) s = some s1 ∧
        testBitN s1 cOff = false ∧
        (∀ i, i < k → testBitN s1 (cOff + i + 1) = (maj32 x y z).getLsbD i) ∧
        (∀ q, ¬(cOff + 1 ≤ q ∧ q < cOff + k + 1) → testBitN s1 q = testBitN s q) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨s, rfl, by simpa using hc0 0 (by omega), fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
    | succ k ih =>
      rcases ih (by omega) with ⟨s1, hRun1, hcBit0, hC1, hFr1⟩
      have hk31 : k < 31 := by omega
      have hk32 : k < 32 := by omega
      have hNotC : ∀ b i, i < 32 → blkDisj b cOff → ¬(cOff + 1 ≤ b + i ∧ b + i < cOff + k + 1) := by
        intro b i hi hd; rcases hd with h | h <;> omega
      have hNotZ : ¬(cOff + 1 ≤ zWire k ∧ zWire k < cOff + k + 1) := by
        have ⟨hlo, hhi⟩ := hzIn k hk32; rcases hzc with h | h <;> omega
      have hNotSelf : ¬(cOff + 1 ≤ cOff + k + 1 ∧ cOff + k + 1 < cOff + k + 1) := by omega
      rcases runBitmask_maj1 (xOff + k) (yOff + k) (zWire k) (cOff + k + 1) (auxOff + k) s1
        (blkDisj_ne hxy hk32 hk32) (Ne.symm (hzNe k k xOff hk32 hk32 (by rcases hxz with h | h; exact Or.inr h; exact Or.inl h)))
        (by rcases hxc with h | h <;> omega) (blkDisj_ne hxa hk32 hk32)
        (Ne.symm (hzNe k k yOff hk32 hk32 (by rcases hyz with h | h; exact Or.inr h; exact Or.inl h)))
        (by rcases hyc with h | h <;> omega) (blkDisj_ne hya hk32 hk32)
        (by have ⟨hlo, hhi⟩ := hzIn k hk32; rcases hzc with h | h <;> omega) (hzNe k k auxOff hk32 hk32 hza)
        (by rcases hca with h | h <;> omega)
        (by rw [hFr1 _ hNotSelf]; simpa [Nat.add_assoc] using hc0 (k + 1) (by omega))
        (by rw [hFr1 _ (hNotC auxOff k hk32 (by rcases hca with h | h; exact Or.inr h; exact Or.inl h)), ha0 k hk31]) with
        ⟨s2, hStep, hOutK, hFrK⟩
      refine ⟨s2, ?_, ?_, ?_, ?_⟩
      · rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            runBitmask_append, hRun1]
        exact hStep
      · rw [hFrK cOff (by omega), hcBit0]
      · intro i hi
        by_cases hik : i = k
        · rcases hik with rfl
          rw [hOutK, hFr1 _ (hNotC xOff i hk32 hxc), hFr1 _ (hNotC yOff i hk32 hyc), hFr1 _ hNotZ,
              hx i hk32, hy i hk32, hz i hk32, ← sha256_maj32_gidney_universal]
          simp [BitVec.getLsbD_xor, BitVec.getLsbD_and]
        · rw [hFrK (cOff + i + 1) (by omega), hC1 i (by omega)]
      · intro q hq
        rw [hFrK q (by omega), hFr1 q (by omega)]
  rcases hCarry 31 (Nat.le_refl 31) with ⟨s1, hRunC, hcBit0, hC31, hFrC⟩
  -- Phase 2: sumOps (32 lanes)
  have hSum : ∀ k : Nat, k ≤ 32 →
      ∃ s2, runBitmask ((List.range k).flatMap fun i =>
        [.cx (xOff + i) (sOff + i), .cx (yOff + i) (sOff + i), .cx (zWire i) (sOff + i)]) s1 = some s2 ∧
        (∀ i, i < k → testBitN s2 (sOff + i) = (x ^^^ y ^^^ z).getLsbD i) ∧
        (∀ q, ¬(sOff ≤ q ∧ q < sOff + k) → testBitN s2 q = testBitN s1 q) := by
    intro k hk
    induction k with
    | zero => exact ⟨s1, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
    | succ k ih =>
      rcases ih (by omega) with ⟨s2, hRun2, hS2, hFr2⟩
      have hk32 : k < 32 := by omega
      have hNotS : ∀ b i, i < 32 → blkDisj b sOff → ¬(sOff ≤ b + i ∧ b + i < sOff + k) := by
        intro b i hi hd; rcases hd with h | h <;> omega
      have hNotZS : ¬(sOff ≤ zWire k ∧ zWire k < sOff + k) := by
        have ⟨hlo, hhi⟩ := hzIn k hk32; rcases hzs with h | h <;> omega
      have hNotSelfS : ¬(sOff ≤ sOff + k ∧ sOff + k < sOff + k) := by omega
      have hNotC_s : ¬(cOff + 1 ≤ sOff + k ∧ sOff + k < cOff + 31 + 1) := by
        rcases hsc with h | h <;> omega
      have hNotC_x : ¬(cOff + 1 ≤ xOff + k ∧ xOff + k < cOff + 31 + 1) := by
        rcases hxc with h | h <;> omega
      have hNotC_y : ¬(cOff + 1 ≤ yOff + k ∧ yOff + k < cOff + 31 + 1) := by
        rcases hyc with h | h <;> omega
      have hNotC_z : ¬(cOff + 1 ≤ zWire k ∧ zWire k < cOff + 31 + 1) := by
        have ⟨hlo, hhi⟩ := hzIn k hk32; rcases hzc with h | h <;> omega
      let bx := testBitN s2 (xOff + k)
      let by_ := testBitN s2 (yOff + k)
      let bz := testBitN s2 (zWire k)
      let u1 := if bx then flipBitN s2 (sOff + k) else s2
      let u2 := if by_ then flipBitN u1 (sOff + k) else u1
      let u3 := if bz then flipBitN u2 (sOff + k) else u2
      have hu1_y : testBitN u1 (yOff + k) = by_ := bitIf_ne _ _ _ _ (blkDisj_ne (by rcases hys with h | h; exact Or.inr h; exact Or.inl h) hk32 hk32)
      have hu2_z : testBitN u2 (zWire k) = bz := by
        dsimp only [u2, u1]
        have hnz : sOff + k ≠ zWire k := Ne.symm (hzNe k k sOff hk32 hk32 hzs)
        rw [bitIf_ne _ _ _ _ hnz, bitIf_ne _ _ _ _ hnz]
      have hStep3 : runBitmask [.cx (xOff + k) (sOff + k), .cx (yOff + k) (sOff + k), .cx (zWire k) (sOff + k)] s2 = some u3 := by
        have h1 : stepBitmask s2 (.cx (xOff + k) (sOff + k)) = some u1 := by
          simp [stepBitmask, beq_false_of_ne (blkDisj_ne hxs hk32 hk32), u1, bx]
        have h2 : stepBitmask u1 (.cx (yOff + k) (sOff + k)) = some u2 := by
          simp [stepBitmask, beq_false_of_ne (blkDisj_ne hys hk32 hk32), hu1_y, u2]
        have h3 : stepBitmask u2 (.cx (zWire k) (sOff + k)) = some u3 := by
          simp [stepBitmask, beq_false_of_ne (hzNe k k sOff hk32 hk32 hzs), hu2_z, u3]
        simp only [runBitmask, h1, h2, h3]
      refine ⟨u3, ?_, ?_, ?_⟩
      · rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            runBitmask_append, hRun2]
        exact hStep3
      · intro i hi
        by_cases hik : i = k
        · rcases hik with rfl
          dsimp only [u3, u2, u1, bx, by_, bz]
          rw [bitIf_self, bitIf_self, bitIf_self,
              hFr2 _ hNotSelfS, hFrC _ hNotC_s, hs0 i hk32,
              hFr2 _ (hNotS xOff i hk32 hxs), hFrC _ hNotC_x, hx i hk32,
              hFr2 _ (hNotS yOff i hk32 hys), hFrC _ hNotC_y, hy i hk32,
              hFr2 _ hNotZS, hFrC _ hNotC_z, hz i hk32]
          simp [BitVec.getLsbD_xor]
        · dsimp only [u3, u2, u1]
          rw [bitIf_ne _ _ _ _ (by omega), bitIf_ne _ _ _ _ (by omega), bitIf_ne _ _ _ _ (by omega), hS2 i (by omega)]
      · intro q hq
        dsimp only [u3, u2, u1]
        rw [bitIf_ne _ _ _ _ (by omega), bitIf_ne _ _ _ _ (by omega), bitIf_ne _ _ _ _ (by omega), hFr2 q (by omega)]
  rcases hSum 32 (Nat.le_refl 32) with ⟨s2, hRunS, hS32, hFrS⟩
  refine ⟨s2, ?_, hS32, ?_, csa32_universal x y z, ?_⟩
  · rw [emitCsa32_eq_csaZWire, runBitmask_append, hRunC]
    exact hRunS
  · intro i hi
    have hNotS_c : ¬(sOff ≤ cOff + i ∧ cOff + i < sOff + 32) := by
      rcases hsc with h | h <;> omega
    rw [hFrS (cOff + i) hNotS_c]
    cases i with
    | zero =>
      simp only [Nat.add_zero, BitVec.getLsbD_shiftLeft]
      exact hcBit0
    | succ j =>
      have hj : j < 31 := by omega
      have h1 : cOff + (j + 1) = cOff + j + 1 := by omega
      rw [h1, hC31 j hj, BitVec.getLsbD_shiftLeft]
      simp [hi]
  · intro q hqS hqC
    rw [hFrS q hqS, hFrC q (by omega)]

/-! #### Shifted 32-Bit CNOT Linear Layers (`BigSigma0`, `BigSigma1`, and Reversed-CNOT Inverses) -/

/-- Reverse of any valid CNOT list is its exact inverse on `BitVec 32`. -/
theorem applyCnotList_reverse_inv (gates : List (Nat × Nat))
    (hValid : validCnotList gates = true) (x : BitVec 32) :
    applyCnotList gates.reverse (applyCnotList gates x) = x := by
  induction gates generalizing x with
  | nil => rfl
  | cons g rest ih =>
    unfold validCnotList at hValid
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at hValid
    rcases hValid with ⟨⟨⟨hg1, hg2⟩, hne⟩, hRest⟩
    simp only [applyCnotList, List.foldl_cons, List.reverse_cons, List.foldl_append, List.foldl_nil]
    have hRec := ih hRest (applyCnot g x)
    unfold applyCnotList at hRec
    rw [hRec]
    unfold applyCnot
    have hbit : (if x.getLsbD g.1 then x ^^^ (1#32 <<< g.2) else x).getLsbD g.1 = x.getLsbD g.1 := by
      cases hx : x.getLsbD g.1
      · simp [hx]
      · simp only [↓reduceIte, BitVec.getLsbD_xor, hx]
        have hsh : (1#32 <<< g.2).getLsbD g.1 = false := by
          simp only [BitVec.getLsbD_shiftLeft]
          by_cases hlt : g.1 < g.2
          · simp [hlt]
          · have hgt : 1 ≤ g.1 - g.2 := by omega
            have h1 : (1#32).getLsbD (g.1 - g.2) = false := by
              rw [BitVec.getLsbD]
              simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.testBit,
                         Nat.shiftRight_eq_div_pow]
              have h2 : 2 ≤ 2 ^ (g.1 - g.2) := by
                calc 2 = 2 ^ 1 := by decide
                  _ ≤ 2 ^ (g.1 - g.2) := Nat.pow_le_pow_right (by omega) hgt
              have hdiv : 1 / 2 ^ (g.1 - g.2) = 0 := Nat.div_eq_of_lt (by omega)
              simp [hdiv]
            simp [h1]
        rw [hsh]; rfl
    rw [hbit]
    cases x.getLsbD g.1
    · rfl
    · simp only [↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [BitVec.getLsbD_xor]

/-- Bit-level characterization of `applyPerm`. -/
theorem applyPerm_getLsbD (perm : List Nat) (x : BitVec 32) (i : Nat) (hi : i < 32) (hLen : perm.length = 32) :
    (applyPerm perm x).getLsbD i = x.getLsbD (perm.getD i i) := by
  have hGo : ∀ (ps : List Nat) (idx : Nat) (acc : BitVec 32),
      idx + ps.length ≤ 32 →
      (applyPerm.go x idx ps acc).getLsbD i =
        if idx ≤ i ∧ i < idx + ps.length then xor (acc.getLsbD i) (x.getLsbD (ps.getD (i - idx) i))
        else acc.getLsbD i := by
    intro ps
    induction ps with
    | nil =>
      intro idx acc _
      have hnot : ¬(idx ≤ i ∧ i < idx + 0) := by omega
      simp only [applyPerm.go, List.length_nil, hnot, ↓reduceIte]
    | cons q rest ih =>
      intro idx acc hle
      simp only [applyPerm.go, List.length_cons] at hle ⊢
      rw [ih (idx + 1) _ (by omega)]
      have hsh : (1#32 <<< idx).getLsbD i = decide (i = idx) := by
        simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
        by_cases hlt : i < idx
        · have hne : i ≠ idx := by omega
          simp [hlt, hne]
        · by_cases heq : i = idx
          · subst heq; simp
          · have hgt : 1 ≤ i - idx := by omega
            have h1 : (1#32).getLsbD (i - idx) = false := by
              rw [BitVec.getLsbD]
              simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.testBit,
                         Nat.shiftRight_eq_div_pow]
              have h2 : 2 ≤ 2 ^ (i - idx) := by
                calc 2 = 2 ^ 1 := by decide
                  _ ≤ 2 ^ (i - idx) := Nat.pow_le_pow_right (by omega) hgt
              have hdiv : 1 / 2 ^ (i - idx) = 0 := Nat.div_eq_of_lt (by omega)
              simp [hdiv]
            simp [hlt, heq, h1]
      have hAcc' : (if x.getLsbD q then acc ^^^ (1#32 <<< idx) else acc).getLsbD i =
          if i = idx then xor (acc.getLsbD i) (x.getLsbD q) else acc.getLsbD i := by
        by_cases heq : i = idx
        · subst heq
          cases x.getLsbD q <;> simp [BitVec.getLsbD_xor, hsh]
        · cases x.getLsbD q <;> simp [BitVec.getLsbD_xor, hsh, heq]
      by_cases heq : i = idx
      · rcases heq with rfl
        have hnot1 : ¬(i + 1 ≤ i ∧ i < i + 1 + rest.length) := by omega
        have hyes : i ≤ i ∧ i < i + (rest.length + 1) := by omega
        simp only [hnot1, hyes, ↓reduceIte, hAcc', Nat.sub_self, List.getD_cons_zero]
        rfl
      · by_cases hin : idx + 1 ≤ i ∧ i < idx + 1 + rest.length
        · have hyes : idx ≤ i ∧ i < idx + (rest.length + 1) := by omega
          have hsub : i - idx = (i - (idx + 1)) + 1 := by omega
          simp only [hin, hyes, ↓reduceIte, hAcc', heq, hsub, List.getD_cons_succ]
        · have hno : ¬(idx ≤ i ∧ i < idx + (rest.length + 1)) := by omega
          simp only [hin, hno, ↓reduceIte, hAcc', heq]
  unfold applyPerm
  have h := hGo perm 0 0#32 (by omega)
  have hin : 0 ≤ i ∧ i < 0 + perm.length := by omega
  simp only [hin, Nat.sub_zero, BitVec.getLsbD_zero, Bool.false_xor] at h
  exact h

/-- **Universal Shifted 32-Bit CNOT List Theorem**:
    executing `gates.map (fun (c, t) => GidneyOp.cx (off + c) (off + t))` applies
    `applyCnotList gates` to `[off..off+31]` and leaves every wire outside `[off..off+31]` untouched. -/
theorem runBitmask_shiftedCnotList (gates : List (Nat × Nat)) (off s : Nat) (x : BitVec 32)
    (hValid : validCnotList gates = true) (hx : wordAt s off x) :
    ∃ s', runBitmask (gates.map fun (c, t) => GidneyOp.cx (off + c) (off + t)) s = some s' ∧
      wordAt s' off (applyCnotList gates x) ∧
      (∀ q, ¬(off ≤ q ∧ q < off + 32) → testBitN s' q = testBitN s q) := by
  induction gates generalizing s x with
  | nil => exact ⟨s, rfl, hx, fun _ _ => rfl⟩
  | cons g rest ih =>
    unfold validCnotList at hValid
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hValid
    rcases hValid with ⟨⟨⟨hg1, hg2⟩, hne⟩, hRest⟩
    let s1 := if testBitN s (off + g.1) then flipBitN s (off + g.2) else s
    have hStep : stepBitmask s (.cx (off + g.1) (off + g.2)) = some s1 := by
      simp [stepBitmask, beq_false_of_ne (by omega : off + g.1 ≠ off + g.2), s1]
    have hx1 : wordAt s1 off (applyCnot g x) := by
      intro i hi
      dsimp only [s1]
      rw [hx g.1 hg1]
      unfold applyCnot
      by_cases hig : i = g.2
      · rw [hig, bitIf_self, hx g.2 hg2]
        cases x.getLsbD g.1
        · simp
        · simp only [↓reduceIte, BitVec.getLsbD_xor]
          have hsh : (1#32 <<< g.2).getLsbD g.2 = true := by
            simp [hg2]
          rw [hsh]
      · rw [bitIf_ne _ _ _ _ (by omega), hx i hi]
        cases x.getLsbD g.1
        · rfl
        · simp only [↓reduceIte, BitVec.getLsbD_xor]
          have hsh : (1#32 <<< g.2).getLsbD i = false := by
            simp only [BitVec.getLsbD_shiftLeft]
            by_cases hlt : i < g.2
            · simp [hlt]
            · have hgt : 1 ≤ i - g.2 := by omega
              have h1 : (1#32).getLsbD (i - g.2) = false := by
                rw [BitVec.getLsbD]
                simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.testBit,
                           Nat.shiftRight_eq_div_pow]
                have h2 : 2 ≤ 2 ^ (i - g.2) := by
                  calc 2 = 2 ^ 1 := by decide
                    _ ≤ 2 ^ (i - g.2) := Nat.pow_le_pow_right (by omega) hgt
                have hdiv : 1 / 2 ^ (i - g.2) = 0 := Nat.div_eq_of_lt (by omega)
                simp [hdiv]
              simp [h1]
          rw [hsh, Bool.xor_false]
    rcases ih s1 (applyCnot g x) hRest hx1 with ⟨s', hRunRest, hOut, hFrRest⟩
    refine ⟨s', ?_, ?_, ?_⟩
    · simp only [List.map_cons, runBitmask, hStep]
      exact hRunRest
    · simpa [applyCnotList] using hOut
    · intro q hq
      rw [hFrRest q hq]
      exact bitIf_ne _ _ _ _ (by omega)

theorem validCnotList_reverse (gates : List (Nat × Nat)) (h : validCnotList gates = true) :
    validCnotList gates.reverse = true := by
  unfold validCnotList at h ⊢
  simp only [List.all_eq_true, List.mem_reverse] at h ⊢
  exact h

/-! #### Universal Wire-Embedded 32-Bit Gidney Adders (`emitCpa32`, `td1`, & `compact`) -/

/-- Wire map embedding the canonical 96-qubit `gidneyRippleAdderOps useTd1 32` into
    arbitrary offsets `(aOff, bOff, cOff, auxWire)`. -/
def cpaWireMap (aOff bOff cOff auxWire : Nat) (q : Nat) : Nat :=
  if q < 32 then aOff + q
  else if q < 64 then bOff + (q - 32)
  else if q < 95 then cOff + (q - 64)
  else auxWire

/-- Every gate in `gidneyRippleAdderOps true 32` uses wires strictly below `96`. -/
private theorem gidneyRippleAdder32_td1_wiresLt :
    ∀ op ∈ gidneyRippleAdderOps true 32, op.wiresLt 96 := by
  intro op hop
  have hAll : (gidneyRippleAdderOps true 32).all (fun o =>
      match o with
      | .x q => decide (q < 96)
      | .cx c t => decide (c < 96) && decide (t < 96)
      | .andTd1 a b t aux => decide (a < 96) && decide (b < 96) && decide (t < 96) && decide (aux < 96)
      | .andCompact a b t => decide (a < 96) && decide (b < 96) && decide (t < 96)
      | .andUncomp a b t => decide (a < 96) && decide (b < 96) && decide (t < 96)) = true := by
    decide +kernel
  have h := List.all_eq_true.mp hAll op hop
  cases op <;> simp_all [GidneyOp.wiresLt]

/-- Every gate in `gidneyRippleAdderOps false 32` uses wires strictly below `95`. -/
private theorem gidneyRippleAdder32_compact_wiresLt :
    ∀ op ∈ gidneyRippleAdderOps false 32, op.wiresLt 95 := by
  intro op hop
  have hAll : (gidneyRippleAdderOps false 32).all (fun o =>
      match o with
      | .x q => decide (q < 95)
      | .cx c t => decide (c < 95) && decide (t < 95)
      | .andTd1 a b t aux => decide (a < 95) && decide (b < 95) && decide (t < 95) && decide (aux < 95)
      | .andCompact a b t => decide (a < 95) && decide (b < 95) && decide (t < 95)
      | .andUncomp a b t => decide (a < 95) && decide (b < 95) && decide (t < 95)) = true := by
    decide +kernel
  have h := List.all_eq_true.mp hAll op hop
  cases op <;> simp_all [GidneyOp.wiresLt]

/-- Exact structural equality: `emitCpa32 aOff bOff cOff auxWire` is gate-for-gate equal to
    `(gidneyRippleAdderOps true 32).map (GidneyOp.mapWires (cpaWireMap aOff bOff cOff auxWire))`
    for ALL offsets `aOff bOff cOff auxWire`! -/
theorem emitCpa32_eq_mapWires (aOff bOff cOff auxWire : Nat) :
    emitCpa32 aOff bOff cOff auxWire =
      (gidneyRippleAdderOps true 32).map (GidneyOp.mapWires (cpaWireMap aOff bOff cOff auxWire)) := by
  unfold emitCpa32
  have hFwd :
      [.andTd1 aOff bOff cOff auxWire] ++
      ((List.range 30).flatMap fun j =>
        let i := j + 1
        [.cx (cOff + i - 1) (aOff + i), .cx (cOff + i - 1) (bOff + i),
         .andTd1 (aOff + i) (bOff + i) (cOff + i) auxWire, .cx (cOff + i - 1) (cOff + i)]) =
      (gidneyRippleFwd true 32 31).map (GidneyOp.mapWires (cpaWireMap aOff bOff cOff auxWire)) := by
    have aux : ∀ k : Nat, k ≤ 30 →
        [.andTd1 aOff bOff cOff auxWire] ++
        ((List.range k).flatMap fun j =>
          let i := j + 1
          [.cx (cOff + i - 1) (aOff + i), .cx (cOff + i - 1) (bOff + i),
           .andTd1 (aOff + i) (bOff + i) (cOff + i) auxWire, .cx (cOff + i - 1) (cOff + i)]) =
        (gidneyRippleFwd true 32 (k + 1)).map (GidneyOp.mapWires (cpaWireMap aOff bOff cOff auxWire)) := by
      intro k hk
      induction k with
      | zero =>
        simp [gidneyRippleFwd, gidneyAndOp, GidneyOp.mapWires, cpaWireMap]
      | succ k ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            ← List.append_assoc, ih (by omega)]
        simp only [gidneyRippleFwd, List.map_append, List.map_cons, List.map_nil,
                   gidneyAndOp, GidneyOp.mapWires, cpaWireMap]
        congr 1
        have h1 : ¬(2 * 32 + (k + 1) - 1 < 32) := by omega
        have h2 : ¬(2 * 32 + (k + 1) - 1 < 64) := by omega
        have h3 : 2 * 32 + (k + 1) - 1 < 95 := by omega
        have h4 : k + 1 < 32 := by omega
        have h5 : ¬(32 + (k + 1) < 32) := by omega
        have h6 : 32 + (k + 1) < 64 := by omega
        have h7 : ¬(2 * 32 + (k + 1) < 32) := by omega
        have h8 : ¬(2 * 32 + (k + 1) < 64) := by omega
        have h9 : 2 * 32 + (k + 1) < 95 := by omega
        have h10 : ¬(3 * 32 - 1 < 32) := by omega
        have h11 : ¬(3 * 32 - 1 < 64) := by omega
        have h12 : ¬(3 * 32 - 1 < 95) := by omega
        simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ↓reduceIte,
                   show 2 * 32 + (k + 1) - 1 - 64 = k by omega,
                   show cOff + (k + 1) - 1 = cOff + k by omega,
                   show 32 + (k + 1) - 32 = k + 1 by omega,
                   show 2 * 32 + (k + 1) - 64 = k + 1 by omega]
    exact aux 30 (Nat.le_refl 30)
  have hBwd :
      ((List.range 30).reverse.flatMap fun j =>
        let i := j + 1
        [.cx (cOff + i - 1) (cOff + i), .andUncomp (aOff + i) (bOff + i) (cOff + i),
         .cx (cOff + i - 1) (aOff + i), .cx (aOff + i) (bOff + i)]) ++
      [.andUncomp aOff bOff cOff, .cx aOff bOff] =
      (gidneyRippleBwd 32 31).map (GidneyOp.mapWires (cpaWireMap aOff bOff cOff auxWire)) := by
    have aux : ∀ k : Nat, k ≤ 30 →
        ((List.range k).reverse.flatMap fun j =>
          let i := j + 1
          [.cx (cOff + i - 1) (cOff + i), .andUncomp (aOff + i) (bOff + i) (cOff + i),
           .cx (cOff + i - 1) (aOff + i), .cx (aOff + i) (bOff + i)]) ++
        [.andUncomp aOff bOff cOff, .cx aOff bOff] =
        (gidneyRippleBwd 32 (k + 1)).map (GidneyOp.mapWires (cpaWireMap aOff bOff cOff auxWire)) := by
      intro k hk
      induction k with
      | zero =>
        simp [gidneyRippleBwd, GidneyOp.mapWires, cpaWireMap]
      | succ k ih =>
        rw [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.singleton_append, List.flatMap_cons, List.append_assoc, ih (by omega)]
        simp only [gidneyRippleBwd, List.map_append, List.map_cons, List.map_nil,
                   GidneyOp.mapWires, cpaWireMap]
        congr 1
        have h1 : ¬(2 * 32 + (k + 1) - 1 < 32) := by omega
        have h2 : ¬(2 * 32 + (k + 1) - 1 < 64) := by omega
        have h3 : 2 * 32 + (k + 1) - 1 < 95 := by omega
        have h4 : k + 1 < 32 := by omega
        have h5 : ¬(32 + (k + 1) < 32) := by omega
        have h6 : 32 + (k + 1) < 64 := by omega
        have h7 : ¬(2 * 32 + (k + 1) < 32) := by omega
        have h8 : ¬(2 * 32 + (k + 1) < 64) := by omega
        have h9 : 2 * 32 + (k + 1) < 95 := by omega
        simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte,
                   show 2 * 32 + (k + 1) - 1 - 64 = k by omega,
                   show cOff + (k + 1) - 1 = cOff + k by omega,
                   show 32 + (k + 1) - 32 = k + 1 by omega,
                   show 2 * 32 + (k + 1) - 64 = k + 1 by omega]
    exact aux 30 (Nat.le_refl 30)
  have hMid :
      [.cx (aOff + 31) (bOff + 31), .cx (cOff + 30) (bOff + 31)] =
      ([GidneyOp.cx (32 - 1) (2 * 32 - 1), .cx (3 * 32 - 2) (2 * 32 - 1)]).map
        (GidneyOp.mapWires (cpaWireMap aOff bOff cOff auxWire)) := by
    simp [GidneyOp.mapWires, cpaWireMap]
  simp only [gidneyRippleAdderOps, show (32 == 0) = false by decide,
             show (32 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
             List.map_append]
  rw [← hFwd, ← hMid, ← hBwd]
  simp only [List.append_assoc]

/-- **Universal Wire-Embedded 32-Bit Gidney Adder Theorem (`concrete_gidney_mod32_adder_universal`)**:
    certifies BOTH `td1` (`W = 96`, equal to `emitCpa32`) and `compact` (`W = 95`) Gidney adders
    placed at ANY disjoint wire offsets `(aOff, bOff, cOff, auxWire)` across ALL `2^64` input pairs! -/
theorem concrete_gidney_mod32_adder_universal (useTd1 : Bool) (aOff bOff cOff auxWire s : Nat)
    (a b : BitVec 32)
    (hab : blkDisj aOff bOff)
    (hac : aOff + 32 ≤ cOff ∨ cOff + 31 ≤ aOff)
    (hbc : bOff + 32 ≤ cOff ∨ cOff + 31 ≤ bOff)
    (haAux : useTd1 = true → ¬(aOff ≤ auxWire ∧ auxWire < aOff + 32))
    (hbAux : useTd1 = true → ¬(bOff ≤ auxWire ∧ auxWire < bOff + 32))
    (hcAux : useTd1 = true → ¬(cOff ≤ auxWire ∧ auxWire < cOff + 31))
    (ha : wordAt s aOff a) (hb : wordAt s bOff b)
    (hc0 : ∀ i, i < 31 → testBitN s (cOff + i) = false)
    (haux0 : useTd1 = true → testBitN s auxWire = false) :
    let W := if useTd1 then 96 else 95
    ∃ s', runBitmask ((gidneyRippleAdderOps useTd1 32).map
            (GidneyOp.mapWires (cpaWireMap aOff bOff cOff auxWire))) s = some s' ∧
      wordAt s' aOff a ∧
      wordAt s' bOff (a + b) ∧
      (∀ i, i < 31 → testBitN s' (cOff + i) = false) ∧
      (useTd1 = true → testBitN s' auxWire = false) ∧
      (∀ q, (∀ i, i < W → cpaWireMap aOff bOff cOff auxWire i ≠ q) → testBitN s' q = testBitN s q) := by
  intro W
  have hSmall := gidney_ripple_adder_universal useTd1 32 (by decide) a b
  have hWires : ∀ op ∈ gidneyRippleAdderOps useTd1 32, op.wiresLt W := by
    cases useTd1
    · exact gidneyRippleAdder32_compact_wiresLt
    · exact gidneyRippleAdder32_td1_wiresLt
  have hInj : ∀ i j, i < W → j < W →
      cpaWireMap aOff bOff cOff auxWire i = cpaWireMap aOff bOff cOff auxWire j → i = j := by
    intro i j hi hj heq
    unfold cpaWireMap at heq
    by_cases hi1 : i < 32 <;> by_cases hj1 : j < 32
    · simp only [hi1, hj1, ↓reduceIte] at heq; omega
    · by_cases hj2 : j < 64
      · simp only [hi1, hj1, hj2, ↓reduceIte] at heq; rcases hab with h | h <;> omega
      · by_cases hj3 : j < 95
        · simp only [hi1, hj1, hj2, hj3, ↓reduceIte] at heq; rcases hac with h | h <;> omega
        · cases hu : useTd1
          · simp [W, hu] at hj; omega
          · simp only [hi1, hj1, hj2, hj3, ↓reduceIte] at heq
            exact absurd ⟨by omega, by omega⟩ (haAux hu)
    · by_cases hi2 : i < 64
      · simp only [hi1, hi2, hj1, ↓reduceIte] at heq; rcases hab with h | h <;> omega
      · by_cases hi3 : i < 95
        · simp only [hi1, hi2, hi3, hj1, ↓reduceIte] at heq; rcases hac with h | h <;> omega
        · cases hu : useTd1
          · simp [W, hu] at hi; omega
          · simp only [hi1, hi2, hi3, hj1, ↓reduceIte] at heq
            exact absurd ⟨by omega, by omega⟩ (haAux hu)
    · by_cases hi2 : i < 64 <;> by_cases hj2 : j < 64
      · simp only [hi1, hi2, hj1, hj2, ↓reduceIte] at heq; omega
      · by_cases hj3 : j < 95
        · simp only [hi1, hi2, hj1, hj2, hj3, ↓reduceIte] at heq; rcases hbc with h | h <;> omega
        · cases hu : useTd1
          · simp [W, hu] at hj; omega
          · simp only [hi1, hi2, hj1, hj2, hj3, ↓reduceIte] at heq
            exact absurd ⟨by omega, by omega⟩ (hbAux hu)
      · by_cases hi3 : i < 95
        · simp only [hi1, hi2, hi3, hj1, hj2, ↓reduceIte] at heq; rcases hbc with h | h <;> omega
        · cases hu : useTd1
          · simp [W, hu] at hi; omega
          · simp only [hi1, hi2, hi3, hj1, hj2, ↓reduceIte] at heq
            exact absurd ⟨by omega, by omega⟩ (hbAux hu)
      · by_cases hi3 : i < 95 <;> by_cases hj3 : j < 95
        · simp only [hi1, hi2, hi3, hj1, hj2, hj3, ↓reduceIte] at heq; omega
        · cases hu : useTd1
          · simp [W, hu] at hj; omega
          · simp only [hi1, hi2, hi3, hj1, hj2, hj3, ↓reduceIte] at heq
            exact absurd ⟨by omega, by omega⟩ (hcAux hu)
        · cases hu : useTd1
          · simp [W, hu] at hi; omega
          · simp only [hi1, hi2, hi3, hj1, hj2, hj3, ↓reduceIte] at heq
            exact absurd ⟨by omega, by omega⟩ (hcAux hu)
        · cases hu : useTd1
          · simp [W, hu] at hi; omega
          · simp [W, hu] at hi hj; omega
  have hAgree : ∀ i, i < W →
      testBitN s (cpaWireMap aOff bOff cOff auxWire i) = testBitN (a.toNat ||| (b.toNat <<< 32)) i := by
    intro i hi
    unfold cpaWireMap
    rw [testBitN_eq (a.toNat ||| (b.toNat <<< 32)) i, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hi1 : i < 32
    · simp only [hi1, ↓reduceIte, show ¬(32 ≤ i) by omega, decide_false, Bool.false_and, Bool.or_false]
      rw [ha i hi1, BitVec.getLsbD]
    · by_cases hi2 : i < 64
      · have ha0 : a.toNat.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        simp only [hi1, hi2, ↓reduceIte, ha0, Bool.false_or, show 32 ≤ i by omega, decide_true, Bool.true_and]
        rw [hb (i - 32) (by omega), BitVec.getLsbD]
      · have ha0 : a.toNat.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        have hb0 : b.toNat.testBit (i - 32) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        simp only [hi1, hi2, ↓reduceIte, ha0, hb0, Bool.and_false, Bool.or_false]
        by_cases hi3 : i < 95
        · simp only [hi3, ↓reduceIte]; exact hc0 (i - 64) (by omega)
        · simp only [hi3, ↓reduceIte]
          cases hu : useTd1
          · simp [W, hu] at hi; omega
          · exact haux0 hu
  rcases runBitmask_embed W (cpaWireMap aOff bOff cOff auxWire) hInj
      (gidneyRippleAdderOps useTd1 32) hWires _ _ s hAgree hSmall with
    ⟨s', hRun', hAgree', hFr'⟩
  refine ⟨s', hRun', ?_, ?_, ?_, ?_, hFr'⟩
  · intro i hi
    have h := hAgree' i (by cases useTd1 <;> simp [W] <;> omega)
    simp only [cpaWireMap, hi, ↓reduceIte] at h
    rw [h, testBitN_eq, Nat.testBit_or, Nat.testBit_shiftLeft]
    simp [show ¬(32 ≤ i) by omega, BitVec.getLsbD]
  · intro i hi
    have h := hAgree' (32 + i) (by cases useTd1 <;> simp [W] <;> omega)
    simp only [cpaWireMap, show ¬(32 + i < 32) by omega, show 32 + i < 64 by omega, ↓reduceIte,
               show 32 + i - 32 = i by omega] at h
    rw [h, testBitN_eq, Nat.testBit_or, Nat.testBit_shiftLeft]
    have ha0 : a.toNat.testBit (32 + i) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [ha0, show 32 ≤ 32 + i by omega, show 32 + i - 32 = i by omega, BitVec.getLsbD]
  · intro i hi
    have h := hAgree' (64 + i) (by cases useTd1 <;> simp [W] <;> omega)
    simp only [cpaWireMap, show ¬(64 + i < 32) by omega, show ¬(64 + i < 64) by omega,
               show 64 + i < 95 by omega, ↓reduceIte, show 64 + i - 64 = i by omega] at h
    rw [h, testBitN_eq, Nat.testBit_or, Nat.testBit_shiftLeft]
    have ha0 : a.toNat.testBit (64 + i) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    have hb0 : (a + b).toNat.testBit (64 + i - 32) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (a + b).isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [ha0, hb0, Bool.and_false, Bool.or_false]
  · intro hu
    have h := hAgree' 95 (by simp [W, hu])
    simp only [cpaWireMap, show ¬(95 < 32) by omega, show ¬(95 < 64) by omega,
               show ¬(95 < 95) by omega, ↓reduceIte] at h
    rw [h, testBitN_eq, Nat.testBit_or, Nat.testBit_shiftLeft]
    have ha0 : a.toNat.testBit 95 = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    have hb0 : (a + b).toNat.testBit (95 - 32) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (a + b).isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [ha0, hb0, Bool.and_false, Bool.or_false]

/-- Direct corollary for `emitCpa32 aOff bOff cOff auxWire`. -/
theorem runBitmask_emitCpa32_universal (aOff bOff cOff auxWire s : Nat) (a b : BitVec 32)
    (hab : blkDisj aOff bOff)
    (hac : aOff + 32 ≤ cOff ∨ cOff + 31 ≤ aOff)
    (hbc : bOff + 32 ≤ cOff ∨ cOff + 31 ≤ bOff)
    (haAux : ¬(aOff ≤ auxWire ∧ auxWire < aOff + 32))
    (hbAux : ¬(bOff ≤ auxWire ∧ auxWire < bOff + 32))
    (hcAux : ¬(cOff ≤ auxWire ∧ auxWire < cOff + 31))
    (ha : wordAt s aOff a) (hb : wordAt s bOff b)
    (hc0 : ∀ i, i < 31 → testBitN s (cOff + i) = false)
    (haux0 : testBitN s auxWire = false) :
    ∃ s', runBitmask (emitCpa32 aOff bOff cOff auxWire) s = some s' ∧
      wordAt s' aOff a ∧
      wordAt s' bOff (a + b) ∧
      (∀ i, i < 31 → testBitN s' (cOff + i) = false) ∧
      testBitN s' auxWire = false ∧
      (∀ q, ¬(aOff ≤ q ∧ q < aOff + 32) → ¬(bOff ≤ q ∧ q < bOff + 32) →
            ¬(cOff ≤ q ∧ q < cOff + 31) → q ≠ auxWire → testBitN s' q = testBitN s q) := by
  rw [emitCpa32_eq_mapWires]
  rcases concrete_gidney_mod32_adder_universal true aOff bOff cOff auxWire s a b
      hab hac hbc (fun _ => haAux) (fun _ => hbAux) (fun _ => hcAux) ha hb hc0 (fun _ => haux0) with
    ⟨s', hRun, hA, hB, hC, hAux, hFr⟩
  refine ⟨s', hRun, hA, hB, hC, hAux rfl, ?_⟩
  intro q hqa hqb hqc hqaux
  apply hFr q
  intro i hi
  unfold cpaWireMap
  by_cases hi1 : i < 32
  · simp only [hi1, ↓reduceIte]; omega
  · by_cases hi2 : i < 64
    · simp only [hi1, hi2, ↓reduceIte]; omega
    · by_cases hi3 : i < 95
      · simp only [hi1, hi2, hi3, ↓reduceIte]; omega
      · simp only [hi1, hi2, hi3, ↓reduceIte]; exact hqaux.symm

/-! ### Part 3: Universal Functional & Quantum Proof of the Concrete 926-Qubit `sha256_round_csa_td1` Circuit -/

/-- Pack 10 `BitVec 32` words `(a,b,c,d,e,f,g,h,K_t,W_t)` into the 926-qubit initial bitmask `q[0..319]`. -/
def packSha256RoundInputsBV (a b c d e f g h kt wt : BitVec 32) : Nat :=
  a.toNat ||| (b.toNat <<< 32) ||| (c.toNat <<< 64) ||| (d.toNat <<< 96) |||
  (e.toNat <<< 128) ||| (f.toNat <<< 160) ||| (g.toNat <<< 192) ||| (h.toNat <<< 224) |||
  (kt.toNat <<< 256) ||| (wt.toNat <<< 288)

/-- Pure FIPS 180-4 single-round `(new_a, new_e)` reference in `BitVec 32`. -/
def fipsSha256RoundOutBV (a b c d e f g h kt wt : BitVec 32) : BitVec 32 × BitVec 32 :=
  let t1 := h + bigSigma1 e + ch32 e f g + kt + wt
  let t2 := bigSigma0 a + maj32 a b c
  (t1 + t2, d + t1)

/-- Helper: extract bit `q` from `packSha256RoundInputsBV`. -/
private theorem packBV_testBit_word (a b c d e f g h kt wt : BitVec 32) :
    let init := packSha256RoundInputsBV a b c d e f g h kt wt
    wordAt init 0 a ∧ wordAt init 32 b ∧ wordAt init 64 c ∧ wordAt init 96 d ∧
    wordAt init 128 e ∧ wordAt init 160 f ∧ wordAt init 192 g ∧ wordAt init 224 h ∧
    wordAt init 256 kt ∧ wordAt init 288 wt ∧
    (∀ q, 320 ≤ q → testBitN init q = false) := by
  intro init
  have hShiftBit : ∀ (w : BitVec 32) (off q : Nat),
      (w.toNat <<< off).testBit q = if off ≤ q ∧ q < off + 32 then w.getLsbD (q - off) else false := by
    intro w off q
    rw [Nat.testBit_shiftLeft]
    by_cases hlo : off ≤ q
    · by_cases hhi : q < off + 32
      · simp [hlo, hhi, BitVec.getLsbD]
      · have h0 : w.toNat.testBit (q - off) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hlo, hhi, h0]
    · simp [hlo]
  have hZeroBit : ∀ (w : BitVec 32) (q : Nat),
      w.toNat.testBit q = if q < 32 then w.getLsbD q else false := by
    intro w q
    by_cases hhi : q < 32
    · simp [hhi, BitVec.getLsbD]
    · have h0 : w.toNat.testBit q = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hhi, h0]
  have hAll : ∀ q : Nat, testBitN init q = (
      (if q < 32 then a.getLsbD q else false) ||
      (if 32 ≤ q ∧ q < 64 then b.getLsbD (q - 32) else false) ||
      (if 64 ≤ q ∧ q < 96 then c.getLsbD (q - 64) else false) ||
      (if 96 ≤ q ∧ q < 128 then d.getLsbD (q - 96) else false) ||
      (if 128 ≤ q ∧ q < 160 then e.getLsbD (q - 128) else false) ||
      (if 160 ≤ q ∧ q < 192 then f.getLsbD (q - 160) else false) ||
      (if 192 ≤ q ∧ q < 224 then g.getLsbD (q - 192) else false) ||
      (if 224 ≤ q ∧ q < 256 then h.getLsbD (q - 224) else false) ||
      (if 256 ≤ q ∧ q < 288 then kt.getLsbD (q - 256) else false) ||
      (if 288 ≤ q ∧ q < 320 then wt.getLsbD (q - 288) else false)) := by
    intro q
    dsimp only [init, packSha256RoundInputsBV]
    rw [testBitN_eq]
    simp only [Nat.testBit_or, hZeroBit, hShiftBit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [hAll]; simp [hi, show ¬(32 ≤ i) by omega, show ¬(64 ≤ i) by omega,
      show ¬(96 ≤ i) by omega, show ¬(128 ≤ i) by omega, show ¬(160 ≤ i) by omega,
      show ¬(192 ≤ i) by omega, show ¬(224 ≤ i) by omega, show ¬(256 ≤ i) by omega, show ¬(288 ≤ i) by omega]
  · intro i hi; rw [hAll]; simp [show ¬(32 + i < 32) by omega, show 32 + i < 64 by omega,
      show ¬(64 ≤ 32 + i) by omega, show ¬(96 ≤ 32 + i) by omega, show ¬(128 ≤ 32 + i) by omega,
      show ¬(160 ≤ 32 + i) by omega, show ¬(192 ≤ 32 + i) by omega, show ¬(224 ≤ 32 + i) by omega,
      show ¬(256 ≤ 32 + i) by omega, show ¬(288 ≤ 32 + i) by omega]
  · intro i hi; rw [hAll]; simp [show ¬(64 + i < 32) by omega, show ¬(64 + i < 64) by omega,
      show 64 + i < 96 by omega, show ¬(96 ≤ 64 + i) by omega, show ¬(128 ≤ 64 + i) by omega,
      show ¬(160 ≤ 64 + i) by omega, show ¬(192 ≤ 64 + i) by omega, show ¬(224 ≤ 64 + i) by omega,
      show ¬(256 ≤ 64 + i) by omega, show ¬(288 ≤ 64 + i) by omega]
  · intro i hi; rw [hAll]; simp [show ¬(96 + i < 32) by omega, show ¬(96 + i < 64) by omega,
      show ¬(96 + i < 96) by omega, show 96 + i < 128 by omega, show ¬(128 ≤ 96 + i) by omega,
      show ¬(160 ≤ 96 + i) by omega, show ¬(192 ≤ 96 + i) by omega, show ¬(224 ≤ 96 + i) by omega,
      show ¬(256 ≤ 96 + i) by omega, show ¬(288 ≤ 96 + i) by omega]
  · intro i hi; rw [hAll]; simp [show ¬(128 + i < 32) by omega, show ¬(128 + i < 64) by omega,
      show ¬(128 + i < 96) by omega, show ¬(128 + i < 128) by omega, show 128 + i < 160 by omega,
      show ¬(160 ≤ 128 + i) by omega, show ¬(192 ≤ 128 + i) by omega, show ¬(224 ≤ 128 + i) by omega,
      show ¬(256 ≤ 128 + i) by omega, show ¬(288 ≤ 128 + i) by omega]
  · intro i hi; rw [hAll]; simp [show ¬(160 + i < 32) by omega, show ¬(160 + i < 64) by omega,
      show ¬(160 + i < 96) by omega, show ¬(160 + i < 128) by omega, show ¬(160 + i < 160) by omega,
      show 160 + i < 192 by omega, show ¬(192 ≤ 160 + i) by omega, show ¬(224 ≤ 160 + i) by omega,
      show ¬(256 ≤ 160 + i) by omega, show ¬(288 ≤ 160 + i) by omega]
  · intro i hi; rw [hAll]; simp [show ¬(192 + i < 32) by omega, show ¬(192 + i < 64) by omega,
      show ¬(192 + i < 96) by omega, show ¬(192 + i < 128) by omega, show ¬(192 + i < 160) by omega,
      show ¬(192 + i < 192) by omega, show 192 + i < 224 by omega, show ¬(224 ≤ 192 + i) by omega,
      show ¬(256 ≤ 192 + i) by omega, show ¬(288 ≤ 192 + i) by omega]
  · intro i hi; rw [hAll]; simp [show ¬(224 + i < 32) by omega, show ¬(224 + i < 64) by omega,
      show ¬(224 + i < 96) by omega, show ¬(224 + i < 128) by omega, show ¬(224 + i < 160) by omega,
      show ¬(224 + i < 192) by omega, show ¬(224 + i < 224) by omega, show 224 + i < 256 by omega,
      show ¬(256 ≤ 224 + i) by omega, show ¬(288 ≤ 224 + i) by omega]
  · intro i hi; rw [hAll]; simp [show ¬(256 + i < 32) by omega, show ¬(256 + i < 64) by omega,
      show ¬(256 + i < 96) by omega, show ¬(256 + i < 128) by omega, show ¬(256 + i < 160) by omega,
      show ¬(256 + i < 192) by omega, show ¬(256 + i < 224) by omega, show ¬(256 + i < 256) by omega,
      show 256 + i < 288 by omega, show ¬(288 ≤ 256 + i) by omega]
  · intro i hi; rw [hAll]; simp [show ¬(288 + i < 32) by omega, show ¬(288 + i < 64) by omega,
      show ¬(288 + i < 96) by omega, show ¬(288 + i < 128) by omega, show ¬(288 + i < 160) by omega,
      show ¬(288 + i < 192) by omega, show ¬(288 + i < 224) by omega, show ¬(288 + i < 256) by omega,
      show ¬(288 + i < 288) by omega, show 288 + i < 320 by omega]
  · intro q hq; rw [hAll]; simp [show ¬(q < 32) by omega, show ¬(q < 64) by omega,
      show ¬(q < 96) by omega, show ¬(q < 128) by omega, show ¬(q < 160) by omega,
      show ¬(q < 192) by omega, show ¬(q < 224) by omega, show ¬(q < 256) by omega,
      show ¬(q < 288) by omega, show ¬(q < 320) by omega]

/-- Helper: stage 0 (`chMaj`, interleaved 32-bit `Ch` + `Maj`) universally computes `ch32` in `[320..351]`
    and `maj32` in `[352..383]` while leaving all other wires unchanged! -/
private theorem runBitmask_stage0_chMaj (s : Nat) (a b c e f g : BitVec 32)
    (ha : wordAt s 0 a) (hb : wordAt s 32 b) (hc : wordAt s 64 c)
    (he : wordAt s 128 e) (hf : wordAt s 160 f) (hg : wordAt s 192 g)
    (hZero : ∀ q, 320 ≤ q → testBitN s q = false) :
    let chMaj := (List.range 32).flatMap fun i =>
      [.cx (192 + i) (160 + i), .andTd1 (128 + i) (160 + i) (320 + i) (830 + i),
       .cx (192 + i) (160 + i), .cx (192 + i) (320 + i),
       .cx i (32 + i), .cx i (64 + i), .andTd1 (32 + i) (64 + i) (352 + i) (862 + i),
       .cx i (352 + i), .cx i (64 + i), .cx i (32 + i)]
    ∃ s', runBitmask chMaj s = some s' ∧
      wordAt s' 320 (ch32 e f g) ∧
      wordAt s' 352 (maj32 a b c) ∧
      (∀ q, ¬(320 ≤ q ∧ q < 384) → testBitN s' q = testBitN s q) := by
  have hLoop : ∀ k : Nat, k ≤ 32 →
      ∃ s', runBitmask ((List.range k).flatMap fun i =>
        [.cx (192 + i) (160 + i), .andTd1 (128 + i) (160 + i) (320 + i) (830 + i),
         .cx (192 + i) (160 + i), .cx (192 + i) (320 + i),
         .cx i (32 + i), .cx i (64 + i), .andTd1 (32 + i) (64 + i) (352 + i) (862 + i),
         .cx i (352 + i), .cx i (64 + i), .cx i (32 + i)]) s = some s' ∧
        (∀ i, i < k → testBitN s' (320 + i) = (ch32 e f g).getLsbD i) ∧
        (∀ i, i < k → testBitN s' (352 + i) = (maj32 a b c).getLsbD i) ∧
        (∀ q, ¬(320 ≤ q ∧ q < 320 + k) → ¬(352 ≤ q ∧ q < 352 + k) → testBitN s' q = testBitN s q) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨s, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    | succ k ih =>
      rcases ih (by omega) with ⟨s1, hRun1, hCh1, hMaj1, hFr1⟩
      have hk32 : k < 32 := by omega
      rcases runBitmask_ch1 (128 + k) (160 + k) (192 + k) (320 + k) (830 + k) s1
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [hFr1 _ (by omega) (by omega), hZero _ (by omega)])
        (by rw [hFr1 _ (by omega) (by omega), hZero _ (by omega)]) with
        ⟨s2, hStepCh, hOutCh, hFrCh⟩
      rcases runBitmask_maj1 k (32 + k) (64 + k) (352 + k) (862 + k) s2
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [hFrCh _ (by omega), hFr1 _ (by omega) (by omega), hZero _ (by omega)])
        (by rw [hFrCh _ (by omega), hFr1 _ (by omega) (by omega), hZero _ (by omega)]) with
        ⟨s3, hStepMaj, hOutMaj, hFrMaj⟩
      refine ⟨s3, ?_, ?_, ?_, ?_⟩
      · rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            runBitmask_append, hRun1]
        dsimp only []
        have hSplit :
            ([GidneyOp.cx (192 + k) (160 + k), .andTd1 (128 + k) (160 + k) (320 + k) (830 + k),
             .cx (192 + k) (160 + k), .cx (192 + k) (320 + k),
             .cx k (32 + k), .cx k (64 + k), .andTd1 (32 + k) (64 + k) (352 + k) (862 + k),
             .cx k (352 + k), .cx k (64 + k), .cx k (32 + k)] : List GidneyOp) =
            [.cx (192 + k) (160 + k), .andTd1 (128 + k) (160 + k) (320 + k) (830 + k),
             .cx (192 + k) (160 + k), .cx (192 + k) (320 + k)] ++
            [.cx k (32 + k), .cx k (64 + k), .andTd1 (32 + k) (64 + k) (352 + k) (862 + k),
             .cx k (352 + k), .cx k (64 + k), .cx k (32 + k)] := rfl
        rw [hSplit, runBitmask_append, hStepCh]
        exact hStepMaj
      · intro i hi
        by_cases hik : i = k
        · rcases hik with rfl
          rw [hFrMaj _ (by omega), hOutCh,
              hFr1 (192 + i) (by omega) (by omega), hFr1 (128 + i) (by omega) (by omega),
              hFr1 (160 + i) (by omega) (by omega),
              hg i hk32, he i hk32, hf i hk32, ← sha256_ch32_gidney_universal]
          simp [BitVec.getLsbD_xor, BitVec.getLsbD_and]
        · rw [hFrMaj _ (by omega), hFrCh _ (by omega), hCh1 i (by omega)]
      · intro i hi
        by_cases hik : i = k
        · rcases hik with rfl
          rw [hOutMaj, hFrCh i (by omega), hFrCh (32 + i) (by omega), hFrCh (64 + i) (by omega),
              hFr1 i (by omega) (by omega), hFr1 (32 + i) (by omega) (by omega), hFr1 (64 + i) (by omega) (by omega),
              show testBitN s i = a.getLsbD i from by simpa using ha i hk32,
              hb i hk32, hc i hk32, ← sha256_maj32_gidney_universal]
          simp [BitVec.getLsbD_xor, BitVec.getLsbD_and]
        · rw [hFrMaj _ (by omega), hFrCh _ (by omega), hMaj1 i (by omega)]
      · intro q hq1 hq2
        rw [hFrMaj q (by omega), hFrCh q (by omega), hFr1 q (by omega) (by omega)]
  rcases hLoop 32 (Nat.le_refl 32) with ⟨s', hRun, hCh, hMaj, hFr⟩
  exact ⟨s', hRun, hCh, hMaj, fun q hq => hFr q (by omega) (by omega)⟩

private theorem bigSigma0_perm_bounds :
    BigSigma0.minDepthPerm.length = 32 ∧
    (∀ i, i < 32 → BigSigma0.minDepthPerm.getD i i < 32) := by
  refine ⟨by decide +kernel, ?_⟩
  intro i hi
  have hAll : (List.range 32).all (fun j => decide (BigSigma0.minDepthPerm.getD j j < 32)) = true := by
    decide +kernel
  have hmem : i ∈ List.range 32 := List.mem_range.mpr hi
  exact of_decide_eq_true (List.all_eq_true.mp hAll i hmem)

private theorem bigSigma1_perm_bounds :
    BigSigma1.minDepthPerm.length = 32 ∧
    (∀ i, i < 32 → BigSigma1.minDepthPerm.getD i i < 32) := by
  refine ⟨by decide +kernel, ?_⟩
  intro i hi
  have hAll : (List.range 32).all (fun j => decide (BigSigma1.minDepthPerm.getD j j < 32)) = true := by
    decide +kernel
  have hmem : i ∈ List.range 32 := List.mem_range.mpr hi
  exact of_decide_eq_true (List.all_eq_true.mp hAll i hmem)

/-- **MILESTONE 1 — Universal Functional Certification of the Concrete 926-Qubit `sha256_round_csa_td1` Circuit**:
    For **ALL** `a b c d e f g h kt wt : BitVec 32` (**all `2^320` inputs!**), executing the
    **EXACT concrete 2,912-op 926-qubit gate list `sha256RoundCsaTd1Ops`** (synced gate-for-gate
    with `qasm/gadgets/sha256_round_csa_td1.qasm`) from clean ancillas:
    1. Satisfies EVERY Gidney compute (`312` `andTd1`) and uncompute (`62` `andUncomp`) precondition;
    2. Preserves ALL 10 input registers `q[0..319]` bit-for-bit (`(sFinal &&& ((1 <<< 320) - 1)) = init`);
    3. Computes exact FIPS 180-4 `new_e = d + T₁` in `q[576..607]` and `new_a = T₁ + T₂` in `q[704..735]`;
    4. Deterministically populates intermediate CSA/Ch/Maj registers `q[320..767]`;
    5. Restores ALL 158 carry & aux ancilla qubits `q[768..925]` cleanly to `0` (`sFinal >>> 768 = 0`)! -/
theorem sha256_round_csa_td1_concrete_universal (a b c d e f g h kt wt : BitVec 32) :
    let init := packSha256RoundInputsBV a b c d e f g h kt wt
    ∃ sFinal : Nat,
      runBitmask sha256RoundCsaTd1Ops init = some sFinal ∧
      (sFinal &&& ((1 <<< 320) - 1)) = init ∧
      readWord32 sFinal 576 = (fipsSha256RoundOutBV a b c d e f g h kt wt).2 ∧
      readWord32 sFinal 704 = (fipsSha256RoundOutBV a b c d e f g h kt wt).1 ∧
      (sFinal >>> 768) = 0 := by
  intro init
  rcases packBV_testBit_word a b c d e f g h kt wt with
    ⟨ha0, hb0, hc0, hd0, he0, hf0, hg0, hh0, hkt0, hwt0, hZero0⟩
  -- Abbreviations for the exact algebraic intermediates (matching `sha256_round_csa_algebraic_universal`)
  let ch := ch32 e f g
  let maj := maj32 a b c
  let s1w := h ^^^ kt ^^^ wt
  let c1w := (maj32 h kt wt) <<< 1
  let s2w := s1w ^^^ c1w ^^^ bigSigma1 e
  let c2w := (maj32 s1w c1w (bigSigma1 e)) <<< 1
  let s3w := s2w ^^^ c2w ^^^ ch
  let c3w := (maj32 s2w c2w ch) <<< 1
  let s4w := s3w ^^^ c3w ^^^ bigSigma0 a
  let c4w := (maj32 s3w c3w (bigSigma0 a)) <<< 1
  let s5w := s4w ^^^ c4w ^^^ maj
  let c5w := (maj32 s4w c4w maj) <<< 1
  let s6w := s3w ^^^ c3w ^^^ d
  let c6w := (maj32 s3w c3w d) <<< 1
  -- Stage 0: chMaj
  rcases runBitmask_stage0_chMaj init a b c e f g ha0 hb0 hc0 he0 hf0 hg0 hZero0 with
    ⟨st0, hSt0, hCh_0, hMaj_0, hFr0⟩
  have hIn0 : ∀ q, q < 320 → testBitN st0 q = testBitN init q := fun q hq => hFr0 q (by omega)
  have hHi0 : ∀ q, 384 ≤ q → testBitN st0 q = false := fun q hq => by rw [hFr0 q (by omega), hZero0 q (by omega)]
  -- Stage 1: sig1Fwd on [128..159]
  rcases runBitmask_shiftedCnotList BigSigma1.minDepthGates 128 st0 e
      BigSigma1.minDepth_valid_wires (fun i hi => by rw [hIn0 _ (by omega), he0 i hi]) with
    ⟨st1, hSt1, hSig1_1, hFr1⟩
  -- Stage 2: sig0Fwd on [0..31]
  rcases runBitmask_shiftedCnotList BigSigma0.minDepthGates 0 st1 a
      BigSigma0.minDepth_valid_wires (fun i hi => by rw [hFr1 _ (by omega), hIn0 _ (by omega), ha0 i hi]) with
    ⟨st2, hSt2, hSig0_2, hFr2⟩
  -- Stage 3: csa1 (224, 256, 288 -> 384, 416, aux 894)
  rcases concrete_csa32_gates_universal 224 256 288 384 416 894 st2 none h kt wt
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (fun _ hp => by cases hp)
      (fun i hi => by rw [hFr2 _ (by omega), hFr1 _ (by omega), hIn0 _ (by omega), hh0 i hi])
      (fun i hi => by rw [hFr2 _ (by omega), hFr1 _ (by omega), hIn0 _ (by omega), hkt0 i hi])
      (fun i hi => by simp only [csaZWire]; rw [hFr2 _ (by omega), hFr1 _ (by omega), hIn0 _ (by omega), hwt0 i hi])
      (fun i hi => by rw [hFr2 _ (by omega), hFr1 _ (by omega), hHi0 _ (by omega)])
      (fun i hi => by rw [hFr2 _ (by omega), hFr1 _ (by omega), hHi0 _ (by omega)])
      (fun i hi => by rw [hFr2 _ (by omega), hFr1 _ (by omega), hHi0 _ (by omega)]) with
    ⟨st3, hSt3, hS1_3, hC1_3, _, hFr3⟩
  -- Stage 4: csa2 (384, 416, 128[BigSigma1.minDepthPerm] -> 448, 480, aux 894)
  have hSig1Read : ∀ i, i < 32 →
      testBitN st3 (128 + BigSigma1.minDepthPerm.getD i i) = (bigSigma1 e).getLsbD i := by
    intro i hi
    have hpb := bigSigma1_perm_bounds.2 i hi
    rw [hFr3 _ (by omega) (by omega), hFr2 _ (by omega), hSig1_1 _ hpb,
        ← applyPerm_getLsbD BigSigma1.minDepthPerm _ i hi bigSigma1_perm_bounds.1]
    exact congrArg (fun v => v.getLsbD i) (BigSigma1.minDepth_correct e)
  rcases concrete_csa32_gates_universal 384 416 128 448 480 894 st3 (some BigSigma1.minDepthPerm) s1w c1w (bigSigma1 e)
      (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (fun p hp => by cases hp; exact bigSigma1_perm_bounds.2)
      hS1_3 hC1_3 hSig1Read
      (fun i hi => by rw [hFr3 _ (by omega) (by omega), hFr2 _ (by omega), hFr1 _ (by omega), hHi0 _ (by omega)])
      (fun i hi => by rw [hFr3 _ (by omega) (by omega), hFr2 _ (by omega), hFr1 _ (by omega), hHi0 _ (by omega)])
      (fun i hi => by rw [hFr3 _ (by omega) (by omega), hFr2 _ (by omega), hFr1 _ (by omega), hHi0 _ (by omega)]) with
    ⟨st4, hSt4, hS2_4, hC2_4, _, hFr4⟩
  -- Stage 5: sig1Inv on [128..159] — restores `e`!
  rcases runBitmask_shiftedCnotList BigSigma1.minDepthGates.reverse 128 st4 (applyCnotList BigSigma1.minDepthGates e)
      (validCnotList_reverse _ BigSigma1.minDepth_valid_wires)
      (fun i hi => by rw [hFr4 _ (by omega) (by omega), hFr3 _ (by omega) (by omega), hFr2 _ (by omega), hSig1_1 i hi]) with
    ⟨st5, hSt5, hE_5_raw, hFr5⟩
  have hE_5 : wordAt st5 128 e := by
    rw [applyCnotList_reverse_inv _ BigSigma1.minDepth_valid_wires] at hE_5_raw
    exact hE_5_raw
  -- Stage 6: csa3 (448, 480, 320 -> 512, 544, aux 894)
  rcases concrete_csa32_gates_universal 448 480 320 512 544 894 st5 none s2w c2w ch
      (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (fun _ hp => by cases hp)
      (fun i hi => by rw [hFr5 _ (by omega), hS2_4 i hi])
      (fun i hi => by rw [hFr5 _ (by omega), hC2_4 i hi])
      (fun i hi => by simp only [csaZWire]; rw [hFr5 _ (by omega), hFr4 _ (by omega) (by omega), hFr3 _ (by omega) (by omega),
                          hFr2 _ (by omega), hFr1 _ (by omega), hCh_0 i hi])
      (fun i hi => by rw [hFr5 _ (by omega), hFr4 _ (by omega) (by omega), hFr3 _ (by omega) (by omega),
                          hFr2 _ (by omega), hFr1 _ (by omega), hHi0 _ (by omega)])
      (fun i hi => by rw [hFr5 _ (by omega), hFr4 _ (by omega) (by omega), hFr3 _ (by omega) (by omega),
                          hFr2 _ (by omega), hFr1 _ (by omega), hHi0 _ (by omega)])
      (fun i hi => by rw [hFr5 _ (by omega), hFr4 _ (by omega) (by omega), hFr3 _ (by omega) (by omega),
                          hFr2 _ (by omega), hFr1 _ (by omega), hHi0 _ (by omega)]) with
    ⟨st6, hSt6, hS3_6, hC3_6, _, hFr6⟩
  -- Stage 7: csa4 (512, 544, 0[BigSigma0.minDepthPerm] -> 640, 672, aux 862)
  have hSig0Read : ∀ i, i < 32 →
      testBitN st6 (0 + BigSigma0.minDepthPerm.getD i i) = (bigSigma0 a).getLsbD i := by
    intro i hi
    have hpb := bigSigma0_perm_bounds.2 i hi
    rw [hFr6 _ (by omega) (by omega), hFr5 _ (by omega), hFr4 _ (by omega) (by omega),
        hFr3 _ (by omega) (by omega), hSig0_2 _ hpb,
        ← applyPerm_getLsbD BigSigma0.minDepthPerm _ i hi bigSigma0_perm_bounds.1]
    exact congrArg (fun v => v.getLsbD i) (BigSigma0.minDepth_correct a)
  rcases concrete_csa32_gates_universal 512 544 0 640 672 862 st6 (some BigSigma0.minDepthPerm) s3w c3w (bigSigma0 a)
      (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (fun p hp => by cases hp; exact bigSigma0_perm_bounds.2)
      hS3_6 hC3_6 hSig0Read
      (fun i hi => by rw [hFr6 _ (by omega) (by omega), hFr5 _ (by omega), hFr4 _ (by omega) (by omega),
                          hFr3 _ (by omega) (by omega), hFr2 _ (by omega), hFr1 _ (by omega), hHi0 _ (by omega)])
      (fun i hi => by rw [hFr6 _ (by omega) (by omega), hFr5 _ (by omega), hFr4 _ (by omega) (by omega),
                          hFr3 _ (by omega) (by omega), hFr2 _ (by omega), hFr1 _ (by omega), hHi0 _ (by omega)])
      (fun i hi => by rw [hFr6 _ (by omega) (by omega), hFr5 _ (by omega), hFr4 _ (by omega) (by omega),
                          hFr3 _ (by omega) (by omega), hFr2 _ (by omega), hFr1 _ (by omega), hHi0 _ (by omega)]) with
    ⟨st7, hSt7, hS4_7, hC4_7, _, hFr7⟩
  -- Stage 8: sig0Inv on [0..31] — restores `a`!
  rcases runBitmask_shiftedCnotList BigSigma0.minDepthGates.reverse 0 st7 (applyCnotList BigSigma0.minDepthGates a)
      (validCnotList_reverse _ BigSigma0.minDepth_valid_wires)
      (fun i hi => by rw [hFr7 _ (by omega) (by omega), hFr6 _ (by omega) (by omega), hFr5 _ (by omega),
                          hFr4 _ (by omega) (by omega), hFr3 _ (by omega) (by omega), hSig0_2 i hi]) with
    ⟨st8, hSt8, hA_8_raw, hFr8⟩
  have hA_8 : wordAt st8 0 a := by
    rw [applyCnotList_reverse_inv _ BigSigma0.minDepth_valid_wires] at hA_8_raw
    exact hA_8_raw
  -- Stage 9: csa5 (640, 672, 352 -> 704, 736, aux 894)
  rcases concrete_csa32_gates_universal 640 672 352 704 736 894 st8 none s4w c4w maj
      (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (fun _ hp => by cases hp)
      (fun i hi => by rw [hFr8 _ (by omega), hS4_7 i hi])
      (fun i hi => by rw [hFr8 _ (by omega), hC4_7 i hi])
      (fun i hi => by simp only [csaZWire]; rw [hFr8 _ (by omega), hFr7 _ (by omega) (by omega), hFr6 _ (by omega) (by omega),
                          hFr5 _ (by omega), hFr4 _ (by omega) (by omega), hFr3 _ (by omega) (by omega),
                          hFr2 _ (by omega), hFr1 _ (by omega), hMaj_0 i hi])
      (fun i hi => by rw [hFr8 _ (by omega), hFr7 _ (by omega) (by omega), hFr6 _ (by omega) (by omega),
                          hFr5 _ (by omega), hFr4 _ (by omega) (by omega), hFr3 _ (by omega) (by omega),
                          hFr2 _ (by omega), hFr1 _ (by omega), hHi0 _ (by omega)])
      (fun i hi => by rw [hFr8 _ (by omega), hFr7 _ (by omega) (by omega), hFr6 _ (by omega) (by omega),
                          hFr5 _ (by omega), hFr4 _ (by omega) (by omega), hFr3 _ (by omega) (by omega),
                          hFr2 _ (by omega), hFr1 _ (by omega), hHi0 _ (by omega)])
      (fun i hi => by rw [hFr8 _ (by omega), hFr7 _ (by omega) (by omega), hFr6 _ (by omega) (by omega),
                          hFr5 _ (by omega), hFr4 _ (by omega) (by omega), hFr3 _ (by omega) (by omega),
                          hFr2 _ (by omega), hFr1 _ (by omega), hHi0 _ (by omega)]) with
    ⟨st9, hSt9, hS5_9, hC5_9, _, hFr9⟩
  -- Stage 10: csa6 (512, 544, 96 -> 576, 608, aux 830)
  rcases concrete_csa32_gates_universal 512 544 96 576 608 830 st9 none s3w c3w d
      (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (fun _ hp => by cases hp)
      (fun i hi => by rw [hFr9 _ (by omega) (by omega), hFr8 _ (by omega), hFr7 _ (by omega) (by omega), hS3_6 i hi])
      (fun i hi => by rw [hFr9 _ (by omega) (by omega), hFr8 _ (by omega), hFr7 _ (by omega) (by omega), hC3_6 i hi])
      (fun i hi => by simp only [csaZWire]; rw [hFr9 _ (by omega) (by omega), hFr8 _ (by omega), hFr7 _ (by omega) (by omega),
                          hFr6 _ (by omega) (by omega), hFr5 _ (by omega), hFr4 _ (by omega) (by omega),
                          hFr3 _ (by omega) (by omega), hFr2 _ (by omega), hFr1 _ (by omega),
                          hIn0 _ (by omega), hd0 i hi])
      (fun i hi => by rw [hFr9 _ (by omega) (by omega), hFr8 _ (by omega), hFr7 _ (by omega) (by omega),
                          hFr6 _ (by omega) (by omega), hFr5 _ (by omega), hFr4 _ (by omega) (by omega),
                          hFr3 _ (by omega) (by omega), hFr2 _ (by omega), hFr1 _ (by omega), hHi0 _ (by omega)])
      (fun i hi => by rw [hFr9 _ (by omega) (by omega), hFr8 _ (by omega), hFr7 _ (by omega) (by omega),
                          hFr6 _ (by omega) (by omega), hFr5 _ (by omega), hFr4 _ (by omega) (by omega),
                          hFr3 _ (by omega) (by omega), hFr2 _ (by omega), hFr1 _ (by omega), hHi0 _ (by omega)])
      (fun i hi => by rw [hFr9 _ (by omega) (by omega), hFr8 _ (by omega), hFr7 _ (by omega) (by omega),
                          hFr6 _ (by omega) (by omega), hFr5 _ (by omega), hFr4 _ (by omega) (by omega),
                          hFr3 _ (by omega) (by omega), hFr2 _ (by omega), hFr1 _ (by omega), hHi0 _ (by omega)]) with
    ⟨st10, hSt10, hS6_10, hC6_10, _, hFr10⟩
  -- Stage 11: cpa1 (608, 576, 768, aux 830) -> [576..607] := c6w + s6w
  have hHi10 : ∀ q, 768 ≤ q → testBitN st10 q = false := by
    intro q hq
    rw [hFr10 q (by omega) (by omega), hFr9 q (by omega) (by omega), hFr8 q (by omega),
        hFr7 q (by omega) (by omega), hFr6 q (by omega) (by omega), hFr5 q (by omega),
        hFr4 q (by omega) (by omega), hFr3 q (by omega) (by omega), hFr2 q (by omega),
        hFr1 q (by omega), hHi0 q (by omega)]
  rcases runBitmask_emitCpa32_universal 608 576 768 830 st10 c6w s6w
      (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (by omega) (by omega) (by omega)
      hC6_10 hS6_10 (fun i _ => hHi10 _ (by omega)) (hHi10 _ (by omega)) with
    ⟨st11, hSt11, _, hNewE_11, hCpa1Clean, hAux1Clean, hFr11⟩
  -- Stage 12: cpa2 (736, 704, 799, aux 862) -> [704..735] := c5w + s5w
  rcases runBitmask_emitCpa32_universal 736 704 799 862 st11 c5w s5w
      (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (by omega) (by omega) (by omega)
      (fun i hi => by rw [hFr11 _ (by omega) (by omega) (by omega) (by omega),
                          hFr10 _ (by omega) (by omega), hC5_9 i hi])
      (fun i hi => by rw [hFr11 _ (by omega) (by omega) (by omega) (by omega),
                          hFr10 _ (by omega) (by omega), hS5_9 i hi])
      (fun i hi => by rw [hFr11 _ (by omega) (by omega) (by omega) (by omega), hHi10 _ (by omega)])
      (by rw [hFr11 _ (by omega) (by omega) (by omega) (by omega), hHi10 _ (by omega)]) with
    ⟨st12, hSt12, _, hNewA_12, hCpa2Clean, hAux2Clean, hFr12⟩
  -- Chain all 13 stages!
  simp only [Nat.zero_add] at hSt2 hSt8
  have hRunAll : runBitmask sha256RoundCsaTd1Ops init = some st12 := by
    unfold sha256RoundCsaTd1Ops
    rw [runBitmask_flatten]
    unfold sha256RoundCsaTd1Stages
    simp only [runBitmaskStages, hSt0, hSt1, hSt2, hSt3, hSt4, hSt5, hSt6, hSt7, hSt8, hSt9, hSt10, hSt11, hSt12]
  have hAlg := sha256_round_csa_algebraic_universal a b c d e f g h kt wt
  refine ⟨st12, hRunAll, ?_, ?_, ?_, ?_⟩
  · -- All 10 input registers q[0..319] preserved bit-for-bit!
    apply Nat.eq_of_testBit_eq
    intro q
    rw [Nat.testBit_and]
    by_cases hq : q < 320
    · have hmask : ((1 <<< 320) - 1).testBit q = true := by
        rw [testBit_one_shiftLeft_sub_one]; exact decide_eq_true hq
      rw [hmask, Bool.and_true, ← testBitN_eq, ← testBitN_eq]
      by_cases hq0 : q < 32
      · rw [hFr12 q (by omega) (by omega) (by omega) (by omega),
            hFr11 q (by omega) (by omega) (by omega) (by omega),
            hFr10 q (by omega) (by omega), hFr9 q (by omega) (by omega),
            show testBitN st8 q = a.getLsbD q from by simpa using hA_8 q hq0,
            show testBitN init q = a.getLsbD q from by simpa using ha0 q hq0]
      · by_cases hqE : 128 ≤ q ∧ q < 160
        · have hidx : q = 128 + (q - 128) := by omega
          rw [hFr12 q (by omega) (by omega) (by omega) (by omega),
              hFr11 q (by omega) (by omega) (by omega) (by omega),
              hFr10 q (by omega) (by omega), hFr9 q (by omega) (by omega),
              hFr8 q (by omega), hFr7 q (by omega) (by omega), hFr6 q (by omega) (by omega),
              hidx, hE_5 (q - 128) (by omega), he0 (q - 128) (by omega)]
        · rw [hFr12 q (by omega) (by omega) (by omega) (by omega),
              hFr11 q (by omega) (by omega) (by omega) (by omega),
              hFr10 q (by omega) (by omega), hFr9 q (by omega) (by omega),
              hFr8 q (by omega), hFr7 q (by omega) (by omega), hFr6 q (by omega) (by omega),
              hFr5 q (by omega), hFr4 q (by omega) (by omega), hFr3 q (by omega) (by omega),
              hFr2 q (by omega), hFr1 q (by omega), hIn0 q hq]
    · have hmask : ((1 <<< 320) - 1).testBit q = false := by
        rw [testBit_one_shiftLeft_sub_one]; exact decide_eq_false hq
      rw [hmask, Bool.and_false, ← testBitN_eq, hZero0 q (by omega)]
  · -- q[576..607] = new_e = d + T₁
    have hEWord : wordAt st12 576 (c6w + s6w) :=
      fun i hi => by rw [hFr12 _ (by omega) (by omega) (by omega) (by omega), hNewE_11 i hi]
    rw [readWord32_eq_of_wordAt hEWord]
    have hComm : c6w + s6w = s6w + c6w := BitVec.add_comm c6w s6w
    rw [hComm]
    exact hAlg.1
  · -- q[704..735] = new_a = T₁ + T₂
    rw [readWord32_eq_of_wordAt hNewA_12]
    have hComm : c5w + s5w = s5w + c5w := BitVec.add_comm c5w s5w
    rw [hComm]
    exact hAlg.2
  · -- All 158 carry & aux ancillas q[768..925] (and all bits ≥ 768) = 0!
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_shiftRight, Nat.zero_testBit, ← testBitN_eq]
    by_cases hj1 : j < 31
    · rw [hFr12 (768 + j) (by omega) (by omega) (by omega) (by omega), hCpa1Clean j hj1]
    · by_cases hj2 : j < 62
      · have h1 : 768 + j = 799 + (j - 31) := by omega
        rw [h1, hCpa2Clean (j - 31) (by omega)]
      · by_cases hjAux1 : 768 + j = 830
        · rw [hFr12 (768 + j) (by omega) (by omega) (by omega) (by omega), hjAux1, hAux1Clean]
        · by_cases hjAux2 : 768 + j = 862
          · rw [hjAux2, hAux2Clean]
          · rw [hFr12 (768 + j) (by omega) (by omega) (by omega) hjAux2,
                hFr11 (768 + j) (by omega) (by omega) (by omega) hjAux1,
                hHi10 (768 + j) (by omega)]

/-- Abstract quantum-lift helper avoiding unfolding concrete 2,912-op lists during typechecking. -/
private theorem lift_universal_round_quantum
    (ops : List GidneyOp) (hCnt : countUncomp ops = 62)
    (a b c d e f g h kt wt : BitVec 32) (bs : List Bool) (hLen : bs.length = 62)
    (hUniv :
      let init := packSha256RoundInputsBV a b c d e f g h kt wt
      ∃ sFinal : Nat,
        runBitmask ops init = some sFinal ∧
        (sFinal &&& ((1 <<< 320) - 1)) = init ∧
        readWord32 sFinal 576 = (fipsSha256RoundOutBV a b c d e f g h kt wt).2 ∧
        readWord32 sFinal 704 = (fipsSha256RoundOutBV a b c d e f g h kt wt).1 ∧
        (sFinal >>> 768) = 0) :
    let init := packSha256RoundInputsBV a b c d e f g h kt wt
    ∃ sFinal : Nat,
      (sFinal &&& ((1 <<< 320) - 1)) = init ∧
      readWord32 sFinal 576 = (fipsSha256RoundOutBV a b c d e f g h kt wt).2 ∧
      readWord32 sFinal 704 = (fipsSha256RoundOutBV a b c d e f g h kt wt).1 ∧
      (sFinal >>> 768) = 0 ∧
      (execGidneyQ ops bs (ExactQState.basis init)).1 ∧
      ExactQState.equiv
        (execGidneyQ ops bs (ExactQState.basis init)).2
        (ExactQState.scaleInvSqrt2Pow 62 (ExactQState.basis sFinal)) := by
  intro init
  rcases hUniv with ⟨sFinal, hRun, hPres, hE, hA, hClean⟩
  have hSound := gidney_compositional_soundness ops bs init sFinal (by rw [hLen, hCnt]) hRun
  rw [hCnt] at hSound
  exact ⟨sFinal, hPres, hE, hA, hClean, hSound.1, hSound.2⟩

/-- **MILESTONE 1 (QUANTUM LIFT) — Universal Exact `ℤ[ω][1/2]` Certification of Concrete 926-Qubit
    `sha256_round_csa_td1` Across ALL `2^320` Inputs × ALL `2^62` Measurement Branches**:
    Combines `sha256_round_csa_td1_concrete_universal` with `gidney_compositional_soundness`
    to prove exact Born probability `2^-62` per branch (total `1`), exact `+1` relative phase,
    exact FIPS 180-4 `new_a` & `new_e`, input preservation, and `0` leaked ancillas across all
    `2^382` input-branch combinations! -/
theorem sha256_round_csa_td1_quantum_universal_all_2pow320_x_2pow62
    (a b c d e f g h kt wt : BitVec 32) (bs : List Bool) (hLen : bs.length = 62) :
    let init := packSha256RoundInputsBV a b c d e f g h kt wt
    ∃ sFinal : Nat,
      (sFinal &&& ((1 <<< 320) - 1)) = init ∧
      readWord32 sFinal 576 = (fipsSha256RoundOutBV a b c d e f g h kt wt).2 ∧
      readWord32 sFinal 704 = (fipsSha256RoundOutBV a b c d e f g h kt wt).1 ∧
      (sFinal >>> 768) = 0 ∧
      (execGidneyQ sha256RoundCsaTd1Ops bs (ExactQState.basis init)).1 ∧
      ExactQState.equiv
        (execGidneyQ sha256RoundCsaTd1Ops bs (ExactQState.basis init)).2
        (ExactQState.scaleInvSqrt2Pow 62 (ExactQState.basis sFinal)) :=
  lift_universal_round_quantum sha256RoundCsaTd1Ops sha256_round_csa_td1_uncomp_count
    a b c d e f g h kt wt bs hLen (sha256_round_csa_td1_concrete_universal a b c d e f g h kt wt)

/-! ### Part 4: Pure FIPS 180-4 `BitVec 32` 64-Round `SHA-256` & Bitcoin `SHA256d` Specification -/

/-- 8-word `SHA-256` working state / 256-bit digest `(a, b, c, d, e, f, g, h)`. -/
structure Sha256State where
  a : BitVec 32
  b : BitVec 32
  c : BitVec 32
  d : BitVec 32
  e : BitVec 32
  f : BitVec 32
  g : BitVec 32
  h : BitVec 32
  deriving Repr, DecidableEq

namespace Sha256State

def zero : Sha256State := ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩

def add (x y : Sha256State) : Sha256State :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d,
   x.e + y.e, x.f + y.f, x.g + y.g, x.h + y.h⟩

def xor (x y : Sha256State) : Sha256State :=
  ⟨x.a ^^^ y.a, x.b ^^^ y.b, x.c ^^^ y.c, x.d ^^^ y.d,
   x.e ^^^ y.e, x.f ^^^ y.f, x.g ^^^ y.g, x.h ^^^ y.h⟩

theorem xor_zero_left (x : Sha256State) : xor zero x = x := by
  cases x
  simp [xor, zero]

theorem xor_self_right (x y : Sha256State) : xor (xor x y) y = x := by
  cases x; cases y
  simp [xor, BitVec.xor_assoc]

end Sha256State

/-- Standard FIPS 180-4 `SHA-256` initial hash values `H^(0)`. -/
def sha256IV_bv : Sha256State :=
  ⟨0x6a09e667#32, 0xbb67ae85#32, 0x3c6ef372#32, 0xa54ff53a#32,
   0x510e527f#32, 0x9b05688c#32, 0x1f83d9ab#32, 0x5be0cd19#32⟩

/-- Standard FIPS 180-4 `SHA-256` 64 round constants `K_0 .. K_63`. -/
def sha256KList_bv : List (BitVec 32) := [
  0x428a2f98#32, 0x71374491#32, 0xb5c0fbcf#32, 0xe9b5dba5#32, 0x3956c25b#32, 0x59f111f1#32, 0x923f82a4#32, 0xab1c5ed5#32,
  0xd807aa98#32, 0x12835b01#32, 0x243185be#32, 0x550c7dc3#32, 0x72be5d74#32, 0x80deb1fe#32, 0x9bdc06a7#32, 0xc19bf174#32,
  0xe49b69c1#32, 0xefbe4786#32, 0x0fc19dc6#32, 0x240ca1cc#32, 0x2de92c6f#32, 0x4a7484aa#32, 0x5cb0a9dc#32, 0x76f988da#32,
  0x983e5152#32, 0xa831c66d#32, 0xb00327c8#32, 0xbf597fc7#32, 0xc6e00bf3#32, 0xd5a79147#32, 0x06ca6351#32, 0x14292967#32,
  0x27b70a85#32, 0x2e1b2138#32, 0x4d2c6dfc#32, 0x53380d13#32, 0x650a7354#32, 0x766a0abb#32, 0x81c2c92e#32, 0x92722c85#32,
  0xa2bfe8a1#32, 0xa81a664b#32, 0xc24b8b70#32, 0xc76c51a3#32, 0xd192e819#32, 0xd6990624#32, 0xf40e3585#32, 0x106aa070#32,
  0x19a4c116#32, 0x1e376c08#32, 0x2748774c#32, 0x34b0bcb5#32, 0x391c0cb3#32, 0x4ed8aa4a#32, 0x5b9cca4f#32, 0x682e6ff3#32,
  0x748f82ee#32, 0x78a5636f#32, 0x84c87814#32, 0x8cc70208#32, 0x90befffa#32, 0xa4506ceb#32, 0xbef9a3f7#32, 0xc67178f2#32
]

def sha256K_bv (t : Nat) : BitVec 32 := sha256KList_bv.getD t 0#32

/-- Pure FIPS 180-4 single compression round in `BitVec 32`. -/
def sha256RoundBV (st : Sha256State) (kt wt : BitVec 32) : Sha256State :=
  let (newA, newE) := fipsSha256RoundOutBV st.a st.b st.c st.d st.e st.f st.g st.h kt wt
  ⟨newA, st.a, st.b, st.c, newE, st.e, st.f, st.g⟩

/-- Pure FIPS 180-4 message schedule `W_t` (`t ≥ 0`) for any 16-word message block `M`. -/
def sha256ScheduleWord (M : Fin 16 → BitVec 32) : Nat → BitVec 32
  | t =>
    if h : t < 16 then M ⟨t, h⟩
    else
      sha256ScheduleWord M (t - 16) +
      smallSigma0 (sha256ScheduleWord M (t - 15)) +
      sha256ScheduleWord M (t - 7) +
      smallSigma1 (sha256ScheduleWord M (t - 2))
termination_by t => t
decreasing_by all_goals omega

/-- Pure FIPS 180-4 `n`-round compression iteration (`0 ≤ n ≤ 64`). -/
def sha256RoundsBV (iv : Sha256State) (W : Nat → BitVec 32) : Nat → Sha256State
  | 0 => iv
  | t + 1 => sha256RoundBV (sha256RoundsBV iv W t) (sha256K_bv t) (W t)

/-- Pure FIPS 180-4 full 64-round `SHA-256` compression function `Compress(iv, M)`. -/
def sha256CompressBV (iv : Sha256State) (M : Fin 16 → BitVec 32) : Sha256State :=
  iv.add (sha256RoundsBV iv (sha256ScheduleWord M) 64)

/-- Standard FIPS 180-4 second padded block for an 80-byte Bitcoin header (remaining 16 bytes + `0x80` + bitlen `640`). -/
def padBitcoinBlock2 (hdr2 : Fin 4 → BitVec 32) : Fin 16 → BitVec 32 := fun i =>
  if h : i.val < 4 then hdr2 ⟨i.val, h⟩
  else if i.val == 4 then 0x80000000#32
  else if i.val == 15 then 0x00000280#32
  else 0#32

/-- Standard FIPS 180-4 padded outer block for `SHA256d` (32-byte inner digest + `0x80` + bitlen `256`). -/
def padSha256OuterBlock (inner : Sha256State) : Fin 16 → BitVec 32 := fun i =>
  match i.val with
  | 0 => inner.a
  | 1 => inner.b
  | 2 => inner.c
  | 3 => inner.d
  | 4 => inner.e
  | 5 => inner.f
  | 6 => inner.g
  | 7 => inner.h
  | 8 => 0x80000000#32
  | 15 => 0x00000100#32
  | _ => 0#32

/-- 2-compression fixed-midstate Bitcoin `SHA256d` compression: Block 2 (with nonce) -> Outer `SHA-256`. -/
def btcSha256dMidstateBV (midstate : Sha256State) (hdr2 : Fin 4 → BitVec 32) : Sha256State :=
  sha256CompressBV sha256IV_bv (padSha256OuterBlock (sha256CompressBV midstate (padBitcoinBlock2 hdr2)))

/-- Full 3-compression 80-byte Bitcoin header `SHA256d`: Block 1 -> Block 2 -> Outer `SHA-256`. -/
def btcSha256dHeaderBV (hdr1 : Fin 16 → BitVec 32) (hdr2 : Fin 4 → BitVec 32) : Sha256State :=
  btcSha256dMidstateBV (sha256CompressBV sha256IV_bv hdr1) hdr2

/-- Byte-swap a 32-bit word (converts SHA-256 big-endian word to Bitcoin little-endian PoW word). -/
def bswap32 (w : BitVec 32) : BitVec 32 :=
  ((w &&& 0x000000FF#32) <<< 24) |||
  ((w &&& 0x0000FF00#32) <<< 8) |||
  ((w &&& 0x00FF0000#32) >>> 8) |||
  ((w &&& 0xFF000000#32) >>> 24)

/-- Bitcoin 256-bit Proof-of-Work integer value of a `SHA256d` digest (reversed byte order). -/
def btcHashToPoWNat (st : Sha256State) : Nat :=
  (bswap32 st.a).toNat +
  (bswap32 st.b).toNat * 2 ^ 32 +
  (bswap32 st.c).toNat * 2 ^ 64 +
  (bswap32 st.d).toNat * 2 ^ 96 +
  (bswap32 st.e).toNat * 2 ^ 128 +
  (bswap32 st.f).toNat * 2 ^ 160 +
  (bswap32 st.g).toNat * 2 ^ 192 +
  (bswap32 st.h).toNat * 2 ^ 224

/-- Exact Bitcoin Core Proof-of-Work target validity predicate `hash ≤ target`
    (matching `CheckProofOfWorkImpl` in `bitcoin/src/pow.cpp`:
    `if (UintToArith256(hash) > bnTarget) return false;`, which accepts
    `hash < target` and exact boundary equality `hash = target`, and rejects `hash > target`). -/
def powValid (hash target : Nat) : Bool :=
  decide (hash ≤ target)

/-- Bitcoin Core inclusive PoW validity predicate `SHA256d(header) ≤ target` (matching `src/pow.cpp`). -/
def btcHashLeTarget (st : Sha256State) (target : Nat) : Bool :=
  powValid (btcHashToPoWNat st) target

/-- Strict exclusive threshold predicate `SHA256d(header) < targetThreshold`
    (retained from `v1.2.0` to explicitly distinguish exclusive `<` from Bitcoin Core's inclusive `≤`). -/
def btcHashLtTarget (st : Sha256State) (targetThreshold : Nat) : Bool :=
  decide (btcHashToPoWNat st < targetThreshold)

/-- Bitcoin Core PoW Case 1 (`hash < target`): strictly below target is valid. -/
theorem pow_valid_lt (hash target : Nat) (h : hash < target) :
    powValid hash target = true := by
  unfold powValid
  simp [Nat.le_of_lt h]

/-- Bitcoin Core PoW Case 2 (`hash = target`): exact boundary equality is VALID (matching `src/pow.cpp`). -/
theorem pow_valid_eq (hash target : Nat) (h : hash = target) :
    powValid hash target = true := by
  subst h
  unfold powValid
  simp

/-- Bitcoin Core PoW Case 3 (`hash > target`): strictly above target is invalid. -/
theorem pow_valid_gt (hash target : Nat) (h : target < hash) :
    powValid hash target = false := by
  unfold powValid
  have hnot : ¬(hash ≤ target) := by omega
  simp [hnot]

/-- Exact zero-overhead comparator-swap identity: `hash ≤ target ↔ ¬(target < hash)`.
    Swapping the two unsigned comparator inputs `(target, hash)` and negating the single
    borrow-out bit realizes Bitcoin Core's inclusive `≤` check with ZERO extra T-gates or ancillas! -/
theorem pow_valid_iff_not_gt (hash target : Nat) :
    powValid hash target = !(decide (target < hash)) := by
  unfold powValid
  by_cases h : hash ≤ target
  · have hgt : ¬(target < hash) := by omega
    simp [h, hgt]
  · have hgt : target < hash := by omega
    simp [h, hgt]

/-- Every 256-bit Bitcoin `SHA256d` PoW integer satisfies `btcHashToPoWNat st < 2^256`. -/
theorem btcHashToPoWNat_lt_pow256 (st : Sha256State) :
    btcHashToPoWNat st < 2 ^ 256 := by
  unfold btcHashToPoWNat
  have ha := (bswap32 st.a).isLt
  have hb := (bswap32 st.b).isLt
  have hc := (bswap32 st.c).isLt
  have hd := (bswap32 st.d).isLt
  have he := (bswap32 st.e).isLt
  have hf := (bswap32 st.f).isLt
  have hg := (bswap32 st.g).isLt
  have hh := (bswap32 st.h).isLt
  omega

/-- Complete three-case Bitcoin Core PoW validity theorem on `Sha256State` digests
    (`hash < target` → `true`, `hash = target` → `true`, `hash > target` → `false`). -/
theorem btcHashLeTarget_three_cases (st : Sha256State) (target : Nat) :
    (btcHashToPoWNat st < target → btcHashLeTarget st target = true) ∧
    (btcHashToPoWNat st = target → btcHashLeTarget st target = true) ∧
    (target < btcHashToPoWNat st → btcHashLeTarget st target = false) :=
  ⟨pow_valid_lt _ _, pow_valid_eq _ _, pow_valid_gt _ _⟩

/-! ### Part 4b: Concrete Reversible Gidney `n`-Bit & 256-Bit Bitcoin Core PoW Inclusive `≤` Comparator -/

/-- Apply Clifford `X` to wires `base, base + 1, ..., base + k - 1` (0 T-gates, 0 ancillas). -/
def flipRangeOps (base : Nat) : Nat → List GidneyOp
  | 0 => []
  | k + 1 => flipRangeOps base k ++ [.x (base + k)]

/-- Concrete `n`-bit unsigned strict-`<` Gidney comparator:
    on `(a, b)` packed at `a ||| (b <<< (n + 1))`, computes `(~~~a) + b` via `(n + 1)`-bit
    `gidneyRippleAdderOps useTd1 (n + 1)`; wire `2 * n + 1` holds `decide (a < b)`. -/
def gidneyComparatorLtOps (useTd1 : Bool) (n : Nat) : List GidneyOp :=
  flipRangeOps 0 n ++ gidneyRippleAdderOps useTd1 (n + 1)

/-- Concrete `n`-bit unsigned inclusive-`≤` Bitcoin Core PoW Gidney comparator `hash ≤ target`:
    swaps inputs to `(target, hash)` inside `gidneyComparatorLtOps` and appends a single
    Clifford `X` gate on carry-out wire `2 * n + 1` — ZERO extra T-gates, T-depth, or ancillas! -/
def gidneyComparatorLeOps (useTd1 : Bool) (n : Nat) : List GidneyOp :=
  gidneyComparatorLtOps useTd1 n ++ [.x (2 * n + 1)]

/-- Count of `4-T` Gidney logical-AND compute gates in a `List GidneyOp`. -/
def countGidneyAndOps : List GidneyOp → Nat
  | [] => 0
  | .andTd1 _ _ _ _ :: rest => 1 + countGidneyAndOps rest
  | .andCompact _ _ _ :: rest => 1 + countGidneyAndOps rest
  | _ :: rest => countGidneyAndOps rest

private theorem countGidneyAndOps_append (p1 p2 : List GidneyOp) :
    countGidneyAndOps (p1 ++ p2) = countGidneyAndOps p1 + countGidneyAndOps p2 := by
  induction p1 with
  | nil => simp [countGidneyAndOps]
  | cons op rest ih =>
    cases op <;> simp [countGidneyAndOps, ih, Nat.add_assoc]

private theorem countUncomp_append (p1 p2 : List GidneyOp) :
    countUncomp (p1 ++ p2) = countUncomp p1 + countUncomp p2 := by
  induction p1 with
  | nil => simp [countUncomp]
  | cons op rest ih =>
    cases op <;> simp [countUncomp, ih] <;> omega

/-- **Zero-T-Overhead Inclusive Comparator Theorem**:
    `gidneyComparatorLeOps useTd1 n` has the EXACT SAME `4-T` Gidney AND count and measurement-uncompute
    count as `gidneyComparatorLtOps useTd1 n` (differing only by swapping `(target, hash)` and 1 Clifford `X`). -/
theorem gidney_comparator_le_zero_t_overhead (useTd1 : Bool) (n : Nat) :
    countGidneyAndOps (gidneyComparatorLeOps useTd1 n) =
      countGidneyAndOps (gidneyComparatorLtOps useTd1 n) ∧
    countUncomp (gidneyComparatorLeOps useTd1 n) =
      countUncomp (gidneyComparatorLtOps useTd1 n) := by
  unfold gidneyComparatorLeOps
  rw [countGidneyAndOps_append, countUncomp_append]
  simp [countGidneyAndOps, countUncomp]

private theorem runBitmask_flipRangeOps (base k s : Nat) :
    ∃ sOut, runBitmask (flipRangeOps base k) s = some sOut ∧
      ∀ i, testBitN sOut i = if base ≤ i ∧ i < base + k then !(testBitN s i) else testBitN s i := by
  induction k with
  | zero =>
    refine ⟨s, rfl, ?_⟩
    intro i
    simp
  | succ k ih =>
    rcases ih with ⟨sMid, hMid, hBits⟩
    refine ⟨flipBitN sMid (base + k), ?_, ?_⟩
    · simp only [flipRangeOps, runBitmask_append, hMid, runBitmask, stepBitmask]
    · intro i
      by_cases hi : i = base + k
      · subst hi
        have hIn : base ≤ base + k ∧ base + k < base + (k + 1) := by omega
        rw [testBitN_flipBitN_self, hBits (base + k)]
        simp [hIn]
      · rw [testBitN_flipBitN_ne sMid (base + k) i (Ne.symm hi), hBits i]
        have hEquiv : (base ≤ i ∧ i < base + k) ↔ (base ≤ i ∧ i < base + (k + 1)) := by omega
        by_cases h1 : base ≤ i ∧ i < base + k
        · have h2 : base ≤ i ∧ i < base + (k + 1) := hEquiv.mp h1
          simp [h1, h2]
        · have h2 : ¬(base ≤ i ∧ i < base + (k + 1)) := fun h => h1 (hEquiv.mpr h)
          simp [h1, h2]

private theorem nat_testBit_top_lt_two_pow_succ (x n : Nat) (hx : x < 2 ^ (n + 1)) :
    x.testBit n = decide (2 ^ n ≤ x) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := by rw [Nat.pow_succ]
  have hdiv : x / 2 ^ n < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
    omega
  by_cases hge : 2 ^ n ≤ x
  · have hq : x / 2 ^ n = 1 := by
      have h1 : 1 ≤ x / 2 ^ n := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (by omega)
      omega
    simp [hge, hq]
  · have hq : x / 2 ^ n = 0 := Nat.div_eq_of_lt (by omega)
    simp [hge, hq]

private theorem countUncomp_flipRangeOps (base k : Nat) :
    countUncomp (flipRangeOps base k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold flipRangeOps
    rw [countUncomp_append, ih]
    rfl

private theorem countUncomp_gidneyRippleFwd (useTd1 : Bool) (n k : Nat) :
    countUncomp (gidneyRippleFwd useTd1 n k) = 0 := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    cases k' with
    | zero =>
      cases useTd1 <;> rfl
    | succ m =>
      simp only [gidneyRippleFwd, countUncomp_append, ih]
      cases useTd1 <;> rfl

private theorem countUncomp_gidneyRippleBwd (n k : Nat) :
    countUncomp (gidneyRippleBwd n k) = k := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    cases k' with
    | zero => rfl
    | succ m =>
      simp only [gidneyRippleBwd, countUncomp_append, ih]
      simp [countUncomp]
      omega

/-- Exact measurement-uncompute count of `gidneyComparatorLeOps useTd1 n` is `n` (so `256` for Bitcoin PoW). -/
private theorem countUncomp_gidneyComparatorLeOps (useTd1 : Bool) (n : Nat) (hn : 1 ≤ n) :
    countUncomp (gidneyComparatorLeOps useTd1 n) = n := by
  have h0 : (n + 1 == 0) = false := beq_false_of_ne (by omega)
  have h1 : (n + 1 == 1) = false := beq_false_of_ne (by omega)
  unfold gidneyComparatorLeOps gidneyComparatorLtOps gidneyRippleAdderOps
  simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, countUncomp_append, countUncomp_flipRangeOps,
             countUncomp_gidneyRippleFwd, countUncomp_gidneyRippleBwd, Nat.add_sub_cancel]
  simp [countUncomp]

/-- **Universal Concrete Reversible `n`-Bit Unsigned Inclusive `≤` Comparator Theorem**
    (`∀ n ≥ 1, ∀ target hash : BitVec n`):
    Running `gidneyComparatorLeOps useTd1 n` on `(target, hash)` packed at `target.toNat ||| (hash.toNat <<< (n + 1))`:
    1. Satisfies EVERY Gidney compute & uncompute precondition;
    2. Computes the exact Bitcoin Core inclusive validity bit `powValid hash.toNat target.toNat`
       (`hash ≤ target`, accepting `<` and `=`, rejecting `>`) on carry-out wire `2 * n + 1`;
    3. Restores ALL carry & auxiliary ancilla qubits `q ≥ 2 * n + 2` to exact `0`! -/
theorem gidney_comparator_le_universal (useTd1 : Bool) (n : Nat) (hn : 1 ≤ n)
    (target hash : BitVec n) :
    let init := target.toNat ||| (hash.toNat <<< (n + 1))
    ∃ sFinal : Nat,
      runBitmask (gidneyComparatorLeOps useTd1 n) init = some sFinal ∧
      testBitN sFinal (2 * n + 1) = powValid hash.toNat target.toNat ∧
      (sFinal >>> (2 * n + 2)) = 0 := by
  intro init
  rcases runBitmask_flipRangeOps 0 n init with ⟨s1, hFlip, hBits1⟩
  let a' : BitVec (n + 1) := BitVec.ofNat (n + 1) (~~~target).toNat
  let b' : BitVec (n + 1) := BitVec.ofNat (n + 1) hash.toNat
  have hPowLe : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have ha'Nat : a'.toNat = (~~~target).toNat := by
    dsimp only [a']
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (~~~target).isLt hPowLe)]
  have hb'Nat : b'.toNat = hash.toNat := by
    dsimp only [b']
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hash.isLt hPowLe)]
  have hs1Eq : s1 = a'.toNat ||| (b'.toNat <<< (n + 1)) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [← testBitN_eq, hBits1 i, ha'Nat, hb'Nat, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hi : i < n
    · have hIn : 0 ≤ i ∧ i < 0 + n := by omega
      have hNotShift : ¬(n + 1 ≤ i) := by omega
      simp only [hIn, and_self, ↓reduceIte, init, testBitN_eq, Nat.testBit_or, Nat.testBit_shiftLeft,
                 hNotShift, decide_false, Bool.false_and, Bool.or_false]
      change (!(target.getLsbD i)) = (~~~target).getLsbD i
      rw [BitVec.getLsbD_not]
      simp [hi]
    · have ht0 : target.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le target.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      have hnt0 : (~~~target).toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (~~~target).isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      have hOut : ¬(0 ≤ i ∧ i < 0 + n) := by omega
      simp only [hOut, ↓reduceIte, init, testBitN_eq, Nat.testBit_or, Nat.testBit_shiftLeft, ht0, hnt0, Bool.false_or]
  have hAdd := gidney_ripple_adder_universal useTd1 (n + 1) (by omega) a' b'
  let s2 := a'.toNat ||| ((a' + b').toNat <<< (n + 1))
  let sFinal := flipBitN s2 (2 * n + 1)
  have hNotNat : (~~~target).toNat = 2 ^ n - 1 - target.toNat := BitVec.toNat_not
  have hSumLt : a'.toNat + b'.toNat < 2 ^ (n + 1) := by
    rw [ha'Nat, hb'Nat, hNotNat]
    have ht := target.isLt
    have hh := hash.isLt
    have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := by rw [Nat.pow_succ]
    omega
  have hSumEq : (a' + b').toNat = (2 ^ n - 1 - target.toNat) + hash.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hSumLt, ha'Nat, hb'Nat, hNotNat]
  refine ⟨sFinal, ?_, ?_, ?_⟩
  · unfold gidneyComparatorLeOps gidneyComparatorLtOps
    rw [runBitmask_append, runBitmask_append, hFlip, hs1Eq]
    dsimp only []
    rw [hAdd]
    rfl
  · dsimp only [sFinal, s2]
    rw [testBitN_flipBitN_self, testBitN_eq, Nat.testBit_or, Nat.testBit_shiftLeft]
    have ha0 : a'.toNat.testBit (2 * n + 1) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a'.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    have hge : n + 1 ≤ 2 * n + 1 := by omega
    have hsub : 2 * n + 1 - (n + 1) = n := by omega
    simp only [ha0, hge, hsub, Bool.false_or, decide_true, Bool.true_and]
    rw [nat_testBit_top_lt_two_pow_succ (a' + b').toNat n (a' + b').isLt, hSumEq, pow_valid_iff_not_gt]
    congr 1
    have ht := target.isLt
    have hEquiv : 2 ^ n ≤ 2 ^ n - 1 - target.toNat + hash.toNat ↔ target.toNat < hash.toNat := by omega
    by_cases h : target.toNat < hash.toNat
    · simp [h, hEquiv.mpr h]
    · have hnot : ¬(2 ^ n ≤ 2 ^ n - 1 - target.toNat + hash.toNat) := fun hp => h (hEquiv.mp hp)
      simp [h, hnot]
  · apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_shiftRight, Nat.zero_testBit, ← testBitN_eq]
    dsimp only [sFinal, s2]
    rw [testBitN_flipBitN_ne _ (2 * n + 1) (2 * n + 2 + k) (by omega),
        testBitN_eq, Nat.testBit_or, Nat.testBit_shiftLeft]
    have ha0 : a'.toNat.testBit (2 * n + 2 + k) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a'.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    have hs0 : (a' + b').toNat.testBit (2 * n + 2 + k - (n + 1)) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (a' + b').isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [ha0, hs0]
    simp

/-- **Universal Concrete 256-Bit Bitcoin Core PoW Comparator Theorem (`∀ st : Sha256State, ∀ target : BitVec 256`)**:
    Instantiates `gidneyComparatorLeOps useTd1 256` directly on `BitVec.ofNat 256 (btcHashToPoWNat st)` and `target`,
    certifying across ALL `2^512` `(digest, target)` pairs that wire `513` holds exact Bitcoin Core
    `btcHashLeTarget st target.toNat` (`hash ≤ target`) with ALL carry/aux ancillas `q ≥ 514` restored to `0`! -/
theorem gidney_comparator_le_256_bitcoin_pow_universal (useTd1 : Bool)
    (st : Sha256State) (target : BitVec 256) :
    let hashBV : BitVec 256 := BitVec.ofNat 256 (btcHashToPoWNat st)
    let init := target.toNat ||| (hashBV.toNat <<< 257)
    ∃ sFinal : Nat,
      runBitmask (gidneyComparatorLeOps useTd1 256) init = some sFinal ∧
      testBitN sFinal 513 = btcHashLeTarget st target.toNat ∧
      (sFinal >>> 514) = 0 := by
  intro hashBV init
  rcases gidney_comparator_le_universal useTd1 256 (by decide) target hashBV with
    ⟨sFinal, hRun, hFlag, hClean⟩
  have hHashNat : hashBV.toNat = btcHashToPoWNat st := by
    simp [hashBV, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (btcHashToPoWNat_lt_pow256 st)]
  refine ⟨sFinal, hRun, ?_, hClean⟩
  rw [hFlag, hHashNat]
  rfl

private theorem lift_universal_cmp_quantum (ops : List GidneyOp)
    (hCnt : countUncomp ops = 256)
    (st : Sha256State) (target : BitVec 256) (bs : List Bool) (hbs : bs.length = 256)
    (hUniv : let hashBV : BitVec 256 := BitVec.ofNat 256 (btcHashToPoWNat st)
             let init := target.toNat ||| (hashBV.toNat <<< 257)
             ∃ sFinal : Nat,
               runBitmask ops init = some sFinal ∧
               testBitN sFinal 513 = btcHashLeTarget st target.toNat ∧
               (sFinal >>> 514) = 0) :
    let hashBV : BitVec 256 := BitVec.ofNat 256 (btcHashToPoWNat st)
    let init := target.toNat ||| (hashBV.toNat <<< 257)
    ∃ sFinal : Nat,
      testBitN sFinal 513 = btcHashLeTarget st target.toNat ∧
      (sFinal >>> 514) = 0 ∧
      (execGidneyQ ops bs (ExactQState.basis init)).1 ∧
      ExactQState.equiv
        (execGidneyQ ops bs (ExactQState.basis init)).2
        (ExactQState.scaleInvSqrt2Pow 256 (ExactQState.basis sFinal)) := by
  intro hashBV init
  rcases hUniv with ⟨sFinal, hRun, hFlag, hClean⟩
  have hQ := gidney_compositional_soundness ops bs init sFinal (by rw [hbs, hCnt]) hRun
  rw [hCnt] at hQ
  exact ⟨sFinal, hFlag, hClean, hQ.1, hQ.2⟩

/-- **Universal `ℤ[ω][1/2]` Quantum Lift of the Concrete 256-Bit Bitcoin Core Inclusive `≤` Comparator**:
    For ALL `2^512` `(st, target)` pairs and ALL `2^256` measurement branch sequences (`2^768` combinations!),
    exact `ℤ[ω][1/2]` execution of `gidneyComparatorLeOps useTd1 256` succeeds with Born probability
    `2^-256` per branch (total `1`), exact `+1` relative phase, wire `513 = btcHashLeTarget st target.toNat`,
    and ZERO leaked ancillas! -/
theorem gidney_comparator_le_256_quantum_universal (useTd1 : Bool)
    (st : Sha256State) (target : BitVec 256) (bs : List Bool) (hbs : bs.length = 256) :
    let hashBV : BitVec 256 := BitVec.ofNat 256 (btcHashToPoWNat st)
    let init := target.toNat ||| (hashBV.toNat <<< 257)
    ∃ sFinal : Nat,
      testBitN sFinal 513 = btcHashLeTarget st target.toNat ∧
      (sFinal >>> 514) = 0 ∧
      (execGidneyQ (gidneyComparatorLeOps useTd1 256) bs (ExactQState.basis init)).1 ∧
      ExactQState.equiv
        (execGidneyQ (gidneyComparatorLeOps useTd1 256) bs (ExactQState.basis init)).2
        (ExactQState.scaleInvSqrt2Pow 256 (ExactQState.basis sFinal)) :=
  lift_universal_cmp_quantum (gidneyComparatorLeOps useTd1 256)
    (countUncomp_gidneyComparatorLeOps useTd1 256 (by decide))
    st target bs hbs (gidney_comparator_le_256_bitcoin_pow_universal useTd1 st target)

/-! ### Part 5: General Reversible Operations, Bennett Mirror Uncomputation, & `ℤ[ω][1/2]` Superpositions -/

/-- An exact reversible transformation `fwd : α → α` with two-sided inverse `inv : α → α`. -/
structure RevOp (α : Type) where
  fwd : α → α
  inv : α → α
  left_inv : ∀ x, inv (fwd x) = x
  right_inv : ∀ x, fwd (inv x) = x

/-- Exact inverse of a reversible operation. -/
def RevOp.symm {α : Type} (op : RevOp α) : RevOp α :=
  ⟨op.inv, op.fwd, op.right_inv, op.left_inv⟩

/-- Execute a list of reversible operations in forward order. -/
def execRevFwd {α : Type} (prog : List (RevOp α)) (x : α) : α :=
  prog.foldl (fun acc op => op.fwd acc) x

/-- Execute the exact LIFO Bennett mirror inverse of a reversible program. -/
def execRevInv {α : Type} (prog : List (RevOp α)) (x : α) : α :=
  execRevFwd (prog.reverse.map RevOp.symm) x

theorem execRevFwd_append {α : Type} (p1 p2 : List (RevOp α)) (x : α) :
    execRevFwd (p1 ++ p2) x = execRevFwd p2 (execRevFwd p1 x) :=
  List.foldl_append

/-- **Exact Bennett Mirror Left-Inverse Theorem**: `execRevInv prog (execRevFwd prog x) = x` for ALL `prog, x`. -/
theorem bennett_mirror_exact_cancel {α : Type} (prog : List (RevOp α)) (x : α) :
    execRevInv prog (execRevFwd prog x) = x := by
  induction prog generalizing x with
  | nil => rfl
  | cons op rest ih =>
    unfold execRevInv execRevFwd at ih ⊢
    simp only [List.foldl_cons, List.reverse_cons, List.map_append, List.map_cons,
               List.map_nil, List.foldl_append, List.foldl_nil, RevOp.symm]
    rw [ih (op.fwd x), op.left_inv]

/-- **Exact Bennett Mirror Right-Inverse Theorem**: `execRevFwd prog (execRevInv prog x) = x` for ALL `prog, x`. -/
theorem bennett_mirror_exact_cancel_right {α : Type} (prog : List (RevOp α)) (x : α) :
    execRevFwd prog (execRevInv prog x) = x := by
  induction prog generalizing x with
  | nil => rfl
  | cons op rest ih =>
    unfold execRevInv execRevFwd at ih ⊢
    simp only [List.foldl_cons, List.reverse_cons, List.map_append, List.map_cons,
               List.map_nil, List.foldl_append, List.foldl_nil, RevOp.symm]
    rw [op.right_inv, ih x]

/-- Exact `ℤ[ω][1/2]` quantum superposition state over an arbitrary computational basis type `α`:
    amplitude of basis vector `|x⟩` is `amp x / 2^denomPow`. -/
structure QSuperpos (α : Type) where
  denomPow : Nat
  amp : α → Cyc8

namespace QSuperpos

/-- Unitary action of a reversible operation `op` on a `ℤ[ω][1/2]` superposition:
    maps `∑ α_x |x⟩ ↦ ∑ α_x |op.fwd x⟩ = ∑ α_{op.inv y} |y⟩`. -/
def applyRev {α : Type} (op : RevOp α) (ψ : QSuperpos α) : QSuperpos α :=
  ⟨ψ.denomPow, fun y => ψ.amp (op.inv y)⟩

/-- Sequential unitary execution of a reversible program on a `ℤ[ω][1/2]` superposition. -/
def applyRevProg {α : Type} (prog : List (RevOp α)) (ψ : QSuperpos α) : QSuperpos α :=
  prog.foldl (fun st op => applyRev op st) ψ

/-- Exact LIFO Bennett mirror uncomputation on a `ℤ[ω][1/2]` superposition. -/
def applyRevProgInv {α : Type} (prog : List (RevOp α)) (ψ : QSuperpos α) : QSuperpos α :=
  applyRevProg (prog.reverse.map RevOp.symm) ψ

/-- Diagonal phase-flip oracle `O_P |x⟩ = (-1)^{P(x)} |x⟩` on a `ℤ[ω][1/2]` superposition. -/
def applyPhaseOracle {α : Type} (P : α → Bool) (ψ : QSuperpos α) : QSuperpos α :=
  ⟨ψ.denomPow, fun x => if P x then (ψ.amp x).neg else ψ.amp x⟩

/-- Complete Bennett Compute–PhaseFlip–Uncompute Grover Phase Oracle `U† · O_P · U`. -/
def bennettPhaseOracle {α : Type} (prog : List (RevOp α)) (P : α → Bool) (ψ : QSuperpos α) : QSuperpos α :=
  ψ |> applyRevProg prog |> applyPhaseOracle P |> applyRevProgInv prog

private theorem applyRevProg_denomPow {α : Type} (prog : List (RevOp α)) (ψ : QSuperpos α) :
    (applyRevProg prog ψ).denomPow = ψ.denomPow := by
  induction prog generalizing ψ with
  | nil => rfl
  | cons op rest ih =>
    simp only [applyRevProg, List.foldl_cons]
    exact ih (applyRev op ψ)

private theorem applyRevProg_amp {α : Type} (prog : List (RevOp α)) (ψ : QSuperpos α) (y : α) :
    (applyRevProg prog ψ).amp y = ψ.amp (execRevInv prog y) := by
  induction prog generalizing ψ y with
  | nil => rfl
  | cons op rest ih =>
    unfold applyRevProg execRevInv execRevFwd at ih ⊢
    simp only [List.foldl_cons, List.reverse_cons, List.map_append, List.map_cons,
               List.map_nil, List.foldl_append, List.foldl_nil, RevOp.symm]
    exact ih (applyRev op ψ) y

private theorem applyRevProgInv_amp {α : Type} (prog : List (RevOp α)) (ψ : QSuperpos α) (y : α) :
    (applyRevProgInv prog ψ).amp y = ψ.amp (execRevFwd prog y) := by
  induction prog generalizing ψ y with
  | nil => rfl
  | cons op rest ih =>
    unfold applyRevProgInv applyRevProg execRevFwd at ih ⊢
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
               List.foldl_append, List.foldl_cons, List.foldl_nil, applyRev, RevOp.symm]
    exact ih ψ (op.fwd y)

/-- **Universal Quantum Bennett Grover Phase-Oracle Theorem (`bennett_grover_phase_oracle_universal`)**:
    For ANY reversible program `prog`, ANY target predicate `P : α → Bool`, and ANY `ℤ[ω][1/2]`
    superposition `ψ = ∑_x α_x |x⟩`:
    `U† · O_P · U` maps `∑_x α_x |x⟩ ↦ ∑_x (-1)^{P(execRevFwd prog x)} α_x |x⟩`
    with exact amplitude conservation and ZERO garbage entanglement! -/
theorem bennett_grover_phase_oracle_universal {α : Type}
    (prog : List (RevOp α)) (P : α → Bool) (ψ : QSuperpos α) :
    (bennettPhaseOracle prog P ψ).denomPow = ψ.denomPow ∧
    ∀ x : α, (bennettPhaseOracle prog P ψ).amp x =
      if P (execRevFwd prog x) then (ψ.amp x).neg else ψ.amp x := by
  refine ⟨?_, ?_⟩
  · unfold bennettPhaseOracle applyRevProgInv
    rw [applyRevProg_denomPow]
    exact applyRevProg_denomPow prog ψ
  · intro x
    unfold bennettPhaseOracle
    rw [applyRevProgInv_amp]
    unfold applyPhaseOracle
    dsimp only []
    rw [applyRevProg_amp, bennett_mirror_exact_cancel]

end QSuperpos

/-! ### Part 6: Concrete Reversible 64-Round `SHA-256` & Bitcoin `SHA256d` Grover Phase Oracles -/

/-- Exact 606-qubit work+ancilla output slice (`q[320..925]`) produced by running the concrete
    926-qubit `sha256RoundCsaTd1Ops` circuit on inputs `(a,b,c,d,e,f,g,h,kt,wt)`. -/
def sha256RoundConcreteWorkMask (a b c d e f g h kt wt : BitVec 32) : Nat :=
  match runBitmask sha256RoundCsaTd1Ops (packSha256RoundInputsBV a b c d e f g h kt wt) with
  | none => 0
  | some sFinal => sFinal >>> 320

/-- Universal soundness of `sha256RoundConcreteWorkMask` directly extracted from
    `sha256_round_csa_td1_concrete_universal` for ALL `2^320` inputs:
    - bits `[256..287]` (`q[576..607]`) = exact FIPS 180-4 `new_e = d + T₁`;
    - bits `[384..415]` (`q[704..735]`) = exact FIPS 180-4 `new_a = T₁ + T₂`;
    - all 158 carry+aux ancilla bits `≥ 448` (`q[768..925]`) = exact `0`! -/
theorem sha256RoundConcreteWorkMask_universal (a b c d e f g h kt wt : BitVec 32) :
    let m := sha256RoundConcreteWorkMask a b c d e f g h kt wt
    readWord32 m 256 = (fipsSha256RoundOutBV a b c d e f g h kt wt).2 ∧
    readWord32 m 384 = (fipsSha256RoundOutBV a b c d e f g h kt wt).1 ∧
    (m >>> 448) = 0 := by
  intro m
  rcases sha256_round_csa_td1_concrete_universal a b c d e f g h kt wt with
    ⟨sFinal, hRun, _, hE, hA, hClean⟩
  have hm : m = sFinal >>> 320 := by
    dsimp only [m, sha256RoundConcreteWorkMask]
    rw [hRun]
  rw [hm]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hE]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [readWord32_getLsbD _ 256 i hi, readWord32_getLsbD _ 576 i hi,
        testBitN_eq, testBitN_eq, Nat.testBit_shiftRight]
    have hadd : 320 + (256 + i) = 576 + i := by omega
    rw [hadd]
  · rw [← hA]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [readWord32_getLsbD _ 384 i hi, readWord32_getLsbD _ 704 i hi,
        testBitN_eq, testBitN_eq, Nat.testBit_shiftRight]
    have hadd : 320 + (384 + i) = 704 + i := by omega
    rw [hadd]
  · rw [← Nat.shiftRight_add, show 320 + 448 = 768 by decide]
    exact hClean

/-- Complete reversible work-register bank for a 1-block 64-round `SHA-256` compression:
    - `wExt`: 48 expanded message-schedule words `W_16..W_63` (`1,536` qubits);
    - `roundWork`: 64 concrete 606-qubit work+ancilla banks from `sha256_round_csa_td1`;
    - `digest`: 256-bit Davies–Meyer feedforward digest register. -/
structure Sha256BlockWork where
  wExt : Fin 48 → BitVec 32
  roundWork : Fin 64 → Nat
  digest : Sha256State

namespace Sha256BlockWork

def zero : Sha256BlockWork := ⟨fun _ => 0#32, fun _ => 0, Sha256State.zero⟩

end Sha256BlockWork

/-- Complete reversible register state for 1-block 64-round `SHA-256`: `(msgBlock, workBank)`. -/
abbrev Sha256BlockReg := (Fin 16 → BitVec 32) × Sha256BlockWork

/-- Read word `W_k` (`0 ≤ k < 64`) from the reversible block register state `(msg, work)`. -/
def readScheduleReg (reg : Sha256BlockReg) (k : Nat) : BitVec 32 :=
  if h1 : k < 16 then reg.1 ⟨k, h1⟩
  else if h2 : k - 16 < 48 then reg.2.wExt ⟨k - 16, h2⟩
  else 0#32

/-- Read the 8-word round state `(a_t..h_t)` entering round `t` (`0 ≤ t ≤ 64`) from `iv` and
    earlier rounds' `roundWork` registers (`newA` at offset `384`, `newE` at offset `256`). -/
def readRoundStateReg (iv : Sha256State) (roundWork : Fin 64 → Nat) : Nat → Sha256State
  | 0 => iv
  | t + 1 =>
    let prev := readRoundStateReg iv roundWork t
    let mask := if h : t < 64 then roundWork ⟨t, h⟩ else 0
    ⟨readWord32 mask 384, prev.a, prev.b, prev.c,
     readWord32 mask 256, prev.e, prev.f, prev.g⟩

private theorem readRoundStateReg_congr (iv : Sha256State) (rw1 rw2 : Fin 64 → Nat) (k : Nat)
    (hAgree : ∀ j : Fin 64, j.val < k → rw1 j = rw2 j) :
    readRoundStateReg iv rw1 k = readRoundStateReg iv rw2 k := by
  induction k with
  | zero => rfl
  | succ t ih =>
    simp only [readRoundStateReg]
    have hPrev := ih (fun j hj => hAgree j (by omega))
    rw [hPrev]
    by_cases ht : t < 64
    · have hlt : (⟨t, ht⟩ : Fin 64).val < t + 1 := Nat.lt_succ_self t
      simp only [ht, ↓reduceDIte, hAgree ⟨t, ht⟩ hlt]
    · simp only [ht, ↓reduceDIte]

/-- Reversible message-schedule expansion step `j ∈ {0..47}` (`t = 16 + j`), using our
    formally certified 0-ancilla `SmallSigma0.minDepthGates/Perm` and `SmallSigma1.minDepthGates/Perm`! -/
def revScheduleStep (j : Fin 48) : RevOp Sha256BlockReg :=
  let computeW (reg : Sha256BlockReg) : BitVec 32 :=
    let t := 16 + j.val
    let w16 := readScheduleReg reg (t - 16)
    let w15 := readScheduleReg reg (t - 15)
    let w7  := readScheduleReg reg (t - 7)
    let w2  := readScheduleReg reg (t - 2)
    let s0 := evalLinearCircuit SmallSigma0.minDepthGates SmallSigma0.minDepthPerm w15
    let s1 := evalLinearCircuit SmallSigma1.minDepthGates SmallSigma1.minDepthPerm w2
    w16 + s0 + w7 + s1
  let toggle (reg : Sha256BlockReg) : Sha256BlockReg :=
    let v := computeW reg
    (reg.1, { reg.2 with wExt := fun idx => if idx = j then reg.2.wExt idx ^^^ v else reg.2.wExt idx })
  have hIndep : ∀ reg : Sha256BlockReg, computeW (toggle reg) = computeW reg := by
    intro reg
    have hReadLt : ∀ k, k < 16 + j.val → readScheduleReg (toggle reg) k = readScheduleReg reg k := by
      intro k hk
      unfold readScheduleReg toggle
      dsimp only []
      by_cases h1 : k < 16
      · simp [h1]
      · by_cases h2 : k - 16 < 48
        · have hne : (⟨k - 16, h2⟩ : Fin 48) ≠ j := by
            intro heq
            have hv := congrArg Fin.val heq
            dsimp only [] at hv
            omega
          simp [h1, h2, hne]
        · simp [h1, h2]
    dsimp only [computeW]
    rw [hReadLt (16 + j.val - 16) (by omega),
        hReadLt (16 + j.val - 15) (by omega),
        hReadLt (16 + j.val - 7) (by omega),
        hReadLt (16 + j.val - 2) (by omega)]
  have hInvol : ∀ reg : Sha256BlockReg, toggle (toggle reg) = reg := by
    intro reg
    have hW := hIndep reg
    dsimp only [toggle]
    rw [hW]
    rcases reg with ⟨m, ⟨we, rw_, dg⟩⟩
    congr 1
    simp only [Sha256BlockWork.mk.injEq, and_true]
    funext idx
    by_cases hidx : idx = j
    · subst hidx; simp [BitVec.xor_assoc]
    · simp [hidx]
  ⟨toggle, toggle, hInvol, hInvol⟩

/-- Reversible concrete 926-qubit `sha256_round_csa_td1` step for round `t ∈ {0..63}`:
    XORs the exact 606-qubit work+ancilla output of `sha256RoundCsaTd1Ops` into `roundWork[t]`! -/
def revConcreteRoundStep (iv : Sha256State) (t : Fin 64) : RevOp Sha256BlockReg :=
  let computeMask (reg : Sha256BlockReg) : Nat :=
    let st := readRoundStateReg iv reg.2.roundWork t.val
    let wt := readScheduleReg reg t.val
    sha256RoundConcreteWorkMask st.a st.b st.c st.d st.e st.f st.g st.h (sha256K_bv t.val) wt
  let toggle (reg : Sha256BlockReg) : Sha256BlockReg :=
    let mask := computeMask reg
    (reg.1, { reg.2 with roundWork := fun idx => if idx = t then reg.2.roundWork idx ^^^ mask else reg.2.roundWork idx })
  have hIndep : ∀ reg : Sha256BlockReg, computeMask (toggle reg) = computeMask reg := by
    intro reg
    dsimp only [computeMask]
    have hSt : readRoundStateReg iv (toggle reg).2.roundWork t.val = readRoundStateReg iv reg.2.roundWork t.val := by
      apply readRoundStateReg_congr
      intro idx hidx
      dsimp only [toggle]
      have hne : idx ≠ t := by intro heq; subst heq; omega
      simp [hne]
    rw [hSt]
    rfl
  have hInvol : ∀ reg : Sha256BlockReg, toggle (toggle reg) = reg := by
    intro reg
    have hM := hIndep reg
    dsimp only [toggle]
    rw [hM]
    rcases reg with ⟨m, ⟨we, rw_, dg⟩⟩
    congr 1
    simp only [Sha256BlockWork.mk.injEq, true_and, and_true]
    funext idx
    by_cases hidx : idx = t
    · subst hidx
      simp only [↓reduceIte]
      apply Nat.eq_of_testBit_eq
      intro b
      simp [Nat.testBit_xor]
    · simp [hidx]
  ⟨toggle, toggle, hInvol, hInvol⟩

/-- Reversible Davies–Meyer feedforward step: XORs `iv + state_64` into `digest`. -/
def revDaviesMeyerStep (iv : Sha256State) : RevOp Sha256BlockReg :=
  let toggle (reg : Sha256BlockReg) : Sha256BlockReg :=
    let outDigest := iv.add (readRoundStateReg iv reg.2.roundWork 64)
    (reg.1, { reg.2 with digest := Sha256State.xor reg.2.digest outDigest })
  have hInvol : ∀ reg : Sha256BlockReg, toggle (toggle reg) = reg := by
    intro reg
    rcases reg with ⟨m, ⟨we, rw_, dg⟩⟩
    dsimp only [toggle]
    congr 1
    simp only [Sha256BlockWork.mk.injEq, true_and]
    exact Sha256State.xor_self_right dg _
  ⟨toggle, toggle, hInvol, hInvol⟩

/-- Complete 113-step reversible 64-round `SHA-256` forward compression program:
    48 schedule steps (`SmallSigma0/1`) + 64 concrete 926-qubit round steps (`sha256_round_csa_td1`)
    + 1 Davies–Meyer feedforward step. -/
def sha256ForwardProg (iv : Sha256State) : List (RevOp Sha256BlockReg) :=
  (List.finRange 48).map revScheduleStep ++
  (List.finRange 64).map (revConcreteRoundStep iv) ++
  [revDaviesMeyerStep iv]

/-- Exact reversible 64-round `SHA-256` forward map on `(msg, work)`. -/
def sha256RevForward64 (iv : Sha256State) (reg : Sha256BlockReg) : Sha256BlockReg :=
  execRevFwd (sha256ForwardProg iv) reg

/-- Exact LIFO Bennett mirror uncomputation of the complete 64-round `SHA-256` pipeline. -/
def sha256RevUncompute64 (iv : Sha256State) (reg : Sha256BlockReg) : Sha256BlockReg :=
  execRevInv (sha256ForwardProg iv) reg

private theorem execRevFwd_cons {α : Type} (op : RevOp α) (rest : List (RevOp α)) (x : α) :
    execRevFwd (op :: rest) x = execRevFwd rest (op.fwd x) := rfl

private theorem execRevFwd_singleton {α : Type} (op : RevOp α) (x : α) :
    execRevFwd [op] x = op.fwd x := rfl

/-- Helper: execute `List.finRange` prefix of schedule steps. -/
private theorem revSchedulePrefix_correct (M : Fin 16 → BitVec 32) :
    ∀ k : Nat, (hk : k ≤ 48) →
      let prog := ((List.range k).pmap (fun i hi => revScheduleStep ⟨i, hi⟩) (fun _ hi => Nat.lt_of_lt_of_le (List.mem_range.mp hi) hk))
      let res := execRevFwd prog (M, Sha256BlockWork.zero)
      res.1 = M ∧
      (∀ j : Fin 48, res.2.wExt j = if j.val < k then sha256ScheduleWord M (16 + j.val) else 0#32) ∧
      res.2.roundWork = (fun _ => 0) ∧
      res.2.digest = Sha256State.zero := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨rfl, ?_, rfl, rfl⟩
    intro j; simp [execRevFwd, Sha256BlockWork.zero]
  | succ k ih =>
    rcases ih (by omega) with ⟨hM, hExt, hRW, hDg⟩
    have hList :
        (List.range (k + 1)).pmap (fun i hi => revScheduleStep ⟨i, hi⟩)
          (fun _ hi => Nat.lt_of_lt_of_le (List.mem_range.mp hi) hk) =
        (List.range k).pmap (fun i hi => revScheduleStep ⟨i, hi⟩)
          (fun _ hi => Nat.lt_of_lt_of_le (List.mem_range.mp hi) (by omega)) ++
        [revScheduleStep ⟨k, by omega⟩] := by
      simp [List.range_succ, List.pmap_append]
    let prev := execRevFwd
      ((List.range k).pmap (fun i hi => revScheduleStep ⟨i, hi⟩)
        (fun _ hi => Nat.lt_of_lt_of_le (List.mem_range.mp hi) (by omega)))
      (M, Sha256BlockWork.zero)
    have hPrevM : prev.1 = M := hM
    have hReadPrev : ∀ t, t < 16 + k → readScheduleReg prev t = sha256ScheduleWord M t := by
      intro t ht
      unfold readScheduleReg
      by_cases h1 : t < 16
      · simp only [h1, ↓reduceDIte, hPrevM]
        unfold sha256ScheduleWord
        simp [h1]
      · have h2 : t - 16 < 48 := by omega
        have hlt : (⟨t - 16, h2⟩ : Fin 48).val < k := by dsimp only []; omega
        have hExtT : prev.2.wExt ⟨t - 16, h2⟩ = if (⟨t - 16, h2⟩ : Fin 48).val < k then sha256ScheduleWord M (16 + (t - 16)) else 0#32 :=
          hExt ⟨t - 16, h2⟩
        simp only [h1, h2, ↓reduceDIte, hExtT, hlt, ↓reduceIte,
                   show 16 + (t - 16) = t by omega]
    have hStepVal :
        readScheduleReg prev (16 + k - 16) +
        evalLinearCircuit SmallSigma0.minDepthGates SmallSigma0.minDepthPerm (readScheduleReg prev (16 + k - 15)) +
        readScheduleReg prev (16 + k - 7) +
        evalLinearCircuit SmallSigma1.minDepthGates SmallSigma1.minDepthPerm (readScheduleReg prev (16 + k - 2)) =
        sha256ScheduleWord M (16 + k) := by
      rw [SmallSigma0.minDepth_correct, SmallSigma1.minDepth_correct,
          hReadPrev (16 + k - 16) (by omega),
          hReadPrev (16 + k - 15) (by omega),
          hReadPrev (16 + k - 7) (by omega),
          hReadPrev (16 + k - 2) (by omega)]
      conv => rhs; unfold sha256ScheduleWord
      simp [show ¬(16 + k < 16) by omega]
    dsimp only []
    rw [hList, execRevFwd_append, execRevFwd_singleton]
    have hStepFwd : (revScheduleStep ⟨k, by omega⟩).fwd prev =
        (prev.1, { prev.2 with wExt := (fun idx =>
          if idx = ⟨k, by omega⟩ then prev.2.wExt idx ^^^ sha256ScheduleWord M (16 + k)
          else prev.2.wExt idx) }) := by
      dsimp only [revScheduleStep]
      rw [hStepVal]
    change ((revScheduleStep ⟨k, by omega⟩).fwd prev).1 = M ∧
      (∀ j : Fin 48, ((revScheduleStep ⟨k, by omega⟩).fwd prev).2.wExt j =
        if j.val < k + 1 then sha256ScheduleWord M (16 + j.val) else 0#32) ∧
      ((revScheduleStep ⟨k, by omega⟩).fwd prev).2.roundWork = (fun _ => 0) ∧
      ((revScheduleStep ⟨k, by omega⟩).fwd prev).2.digest = Sha256State.zero
    rw [hStepFwd]
    refine ⟨hM, ?_, hRW, hDg⟩
    intro j
    by_cases hj : j = ⟨k, by omega⟩
    · rw [hj]
      have hNotLt : ¬((⟨k, by omega⟩ : Fin 48).val < k) := by dsimp only []; omega
      have hLt1 : (⟨k, by omega⟩ : Fin 48).val < k + 1 := by dsimp only []; omega
      have hExtK : prev.2.wExt ⟨k, by omega⟩ = 0#32 := by
        have := hExt ⟨k, by omega⟩; simp only [hNotLt, ↓reduceIte] at this; exact this
      simp only [↓reduceIte, hExtK, BitVec.zero_xor, hLt1]
    · have hjv : j.val ≠ k := fun h => hj (Fin.ext h)
      have hExtJ : prev.2.wExt j = if j.val < k then sha256ScheduleWord M (16 + j.val) else 0#32 := hExt j
      simp only [hj, ↓reduceIte, hExtJ]
      by_cases hlt : j.val < k
      · simp [hlt, show j.val < k + 1 by omega]
      · simp [hlt, show ¬(j.val < k + 1) by omega]

private theorem finRange_map_eq_pmap {n : Nat} {α : Type} (f : Fin n → α) :
    (List.finRange n).map f =
      (List.range n).pmap (fun i hi => f ⟨i, hi⟩) (fun _ hi => Nat.lt_of_lt_of_le (List.mem_range.mp hi) (Nat.le_refl n)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

/-- Helper: execute `List.finRange` prefix of the 64 concrete 926-qubit rounds. -/
private theorem revRoundsPrefix_correct (iv : Sha256State) (M : Fin 16 → BitVec 32)
    (initReg : Sha256BlockReg)
    (hM : initReg.1 = M)
    (hW : ∀ j : Fin 48, initReg.2.wExt j = sha256ScheduleWord M (16 + j.val))
    (hRW0 : initReg.2.roundWork = fun _ => 0)
    (hDg0 : initReg.2.digest = Sha256State.zero) :
    ∀ k : Nat, (hk : k ≤ 64) →
      let prog := (List.range k).pmap (fun i hi => revConcreteRoundStep iv ⟨i, hi⟩)
        (fun _ hi => Nat.lt_of_lt_of_le (List.mem_range.mp hi) hk)
      let res := execRevFwd prog initReg
      res.1 = M ∧
      res.2.wExt = initReg.2.wExt ∧
      res.2.digest = Sha256State.zero ∧
      (∀ t : Fin 64, t.val ≥ k → res.2.roundWork t = 0) ∧
      (∀ t : Fin 64, (res.2.roundWork t) >>> 448 = 0) ∧
      readRoundStateReg iv res.2.roundWork k = sha256RoundsBV iv (sha256ScheduleWord M) k := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨hM, rfl, hDg0, ?_, ?_, rfl⟩
    · intro t _; simp [execRevFwd, hRW0]
    · intro t; simp [execRevFwd, hRW0]
  | succ k ih =>
    rcases ih (by omega) with ⟨hM1, hExt1, hDg1, hZeroHi, hClean1, hSt1⟩
    have hList :
        (List.range (k + 1)).pmap (fun i hi => revConcreteRoundStep iv ⟨i, hi⟩)
          (fun _ hi => Nat.lt_of_lt_of_le (List.mem_range.mp hi) hk) =
        (List.range k).pmap (fun i hi => revConcreteRoundStep iv ⟨i, hi⟩)
          (fun _ hi => Nat.lt_of_lt_of_le (List.mem_range.mp hi) (by omega)) ++
        [revConcreteRoundStep iv ⟨k, by omega⟩] := by
      simp [List.range_succ, List.pmap_append]
    let prev := execRevFwd
      ((List.range k).pmap (fun i hi => revConcreteRoundStep iv ⟨i, hi⟩)
        (fun _ hi => Nat.lt_of_lt_of_le (List.mem_range.mp hi) (by omega)))
      initReg
    have hPrevM1 : prev.1 = M := hM1
    have hWk : readScheduleReg prev k = sha256ScheduleWord M k := by
      unfold readScheduleReg
      by_cases h1 : k < 16
      · simp only [h1, ↓reduceDIte, hPrevM1]
        unfold sha256ScheduleWord
        simp [h1]
      · have h2 : k - 16 < 48 := by omega
        have hExtPrev : prev.2.wExt = initReg.2.wExt := hExt1
        simp only [h1, h2, ↓reduceDIte, hExtPrev, hW ⟨k - 16, h2⟩, show 16 + (k - 16) = k by omega]
    let stK := sha256RoundsBV iv (sha256ScheduleWord M) k
    let maskK := sha256RoundConcreteWorkMask stK.a stK.b stK.c stK.d stK.e stK.f stK.g stK.h (sha256K_bv k) (sha256ScheduleWord M k)
    have hMaskProp := sha256RoundConcreteWorkMask_universal
      stK.a stK.b stK.c stK.d stK.e stK.f stK.g stK.h (sha256K_bv k) (sha256ScheduleWord M k)
    have hZeroK : prev.2.roundWork ⟨k, by omega⟩ = 0 := hZeroHi ⟨k, by omega⟩ (Nat.le_refl k)
    have hStepFwd : (revConcreteRoundStep iv ⟨k, by omega⟩).fwd prev =
        (prev.1, { prev.2 with roundWork := fun idx =>
          if idx = ⟨k, by omega⟩ then prev.2.roundWork idx ^^^ maskK else prev.2.roundWork idx }) := by
      dsimp only [revConcreteRoundStep, maskK, stK]
      rw [hSt1, hWk]
    dsimp only []
    rw [hList, execRevFwd_append, execRevFwd_singleton]
    change ((revConcreteRoundStep iv ⟨k, by omega⟩).fwd prev).1 = M ∧ _
    rw [hStepFwd]
    refine ⟨hM1, hExt1, hDg1, ?_, ?_, ?_⟩
    · intro t ht
      have hne : t ≠ ⟨k, by omega⟩ := fun heq => by have := congrArg Fin.val heq; dsimp only [] at this; omega
      simp only [hne, ↓reduceIte]
      exact hZeroHi t (by omega)
    · intro t
      by_cases ht : t = ⟨k, by omega⟩
      · rw [ht]
        simp only [↓reduceIte, hZeroK, Nat.zero_xor]
        exact hMaskProp.2.2
      · simp only [ht, ↓reduceIte]
        exact hClean1 t
    · simp only [readRoundStateReg, show k < 64 by omega, ↓reduceDIte]
      have hAgreePrev :
          readRoundStateReg iv
            (fun idx => if idx = ⟨k, by omega⟩ then prev.2.roundWork idx ^^^ maskK else prev.2.roundWork idx) k =
          readRoundStateReg iv prev.2.roundWork k := by
        apply readRoundStateReg_congr
        intro j hj
        have hne : j ≠ ⟨k, by omega⟩ := fun heq => by have := congrArg Fin.val heq; dsimp only [] at this; omega
        simp [hne]
      rw [hAgreePrev, hSt1]
      simp only [↓reduceIte, hZeroK, Nat.zero_xor]
      rw [hMaskProp.1, hMaskProp.2.1]
      rfl

/-- **MILESTONE 2A — Universal 64-Round Reversible `SHA-256` Forward Correctness (`∀ M : Fin 16 → BitVec 32`)**:
    For EVERY initial hash state `iv` and EVERY 512-bit message block `M` (**all `2^512` blocks!**),
    running `sha256RevForward64 iv` from clean work registers `(M, 0_work)`:
    1. Preserves the input block `M` identically;
    2. Computes all 48 message-schedule words `W_16..W_63` via certified 0-ancilla `σ₀`/`σ₁`;
    3. Executes all 64 rounds via the universally certified concrete 926-qubit `sha256_round_csa_td1`
       with ALL `64 × 158 = 10,112` carry+aux ancilla qubits cleanly restored to `0`;
    4. Produces the exact FIPS 180-4 256-bit digest `sha256CompressBV iv M`! -/
theorem sha256RevForward64_universal (iv : Sha256State) (M : Fin 16 → BitVec 32) :
    let out := sha256RevForward64 iv (M, Sha256BlockWork.zero)
    out.1 = M ∧
    (∀ j : Fin 48, out.2.wExt j = sha256ScheduleWord M (16 + j.val)) ∧
    (∀ t : Fin 64, (out.2.roundWork t) >>> 448 = 0) ∧
    out.2.digest = sha256CompressBV iv M := by
  intro out
  dsimp only [out, sha256RevForward64, sha256ForwardProg]
  rw [execRevFwd_append, execRevFwd_append,
      finRange_map_eq_pmap revScheduleStep,
      finRange_map_eq_pmap (revConcreteRoundStep iv)]
  rcases revSchedulePrefix_correct M 48 (Nat.le_refl 48) with ⟨hM1, hExt1, hRW1, hDg1⟩
  have hExt1' : ∀ j : Fin 48,
      (execRevFwd ((List.range 48).pmap (fun i hi => revScheduleStep ⟨i, hi⟩)
        (fun _ hi => Nat.lt_of_lt_of_le (List.mem_range.mp hi) (Nat.le_refl 48)))
        (M, Sha256BlockWork.zero)).2.wExt j = sha256ScheduleWord M (16 + j.val) := by
    intro j
    have := hExt1 j
    simp [j.isLt] at this
    exact this
  rcases revRoundsPrefix_correct iv M _ hM1 hExt1' hRW1 hDg1 64 (Nat.le_refl 64) with
    ⟨hM2, hExt2, hDg2, _, hClean2, hSt64⟩
  rw [execRevFwd_singleton]
  dsimp only [revDaviesMeyerStep]
  refine ⟨hM2, ?_, hClean2, ?_⟩
  · intro j
    rw [hExt2]
    exact hExt1' j
  · rw [hDg2, Sha256State.xor_zero_left, hSt64]
    rfl

/-- **MILESTONE 2B — Universal 64-Round Bennett Mirror Zero-Restoration (`∀ iv, ∀ M`)**:
    Running `sha256RevUncompute64` after `sha256RevForward64` deterministically restores EVERY
    expanded schedule word `W_16..W_63`, EVERY round's 606-qubit CSA/Ch/Maj/output/ancilla bank,
    and the 256-bit digest register to exact `0` across all `2^512` blocks! -/
theorem sha256RevUncompute64_restores_all_zeros (iv : Sha256State) (M : Fin 16 → BitVec 32) :
    sha256RevUncompute64 iv (sha256RevForward64 iv (M, Sha256BlockWork.zero)) =
      (M, Sha256BlockWork.zero) :=
  bennett_mirror_exact_cancel (sha256ForwardProg iv) (M, Sha256BlockWork.zero)

/-- Complete 1-block 64-round `SHA-256` Grover Phase Oracle over `ℤ[ω][1/2]` superpositions. -/
def groverSha256PhaseOracle (target : Sha256State) (ψ : QSuperpos Sha256BlockReg) : QSuperpos Sha256BlockReg :=
  QSuperpos.bennettPhaseOracle (sha256ForwardProg sha256IV_bv) (fun reg => reg.2.digest == target) ψ

/-- **MILESTONE 2C — Universal 64-Round `SHA-256` Grover Phase-Oracle Theorem (`grover_sha256_phase_oracle_universal`)**:
    For EVERY target digest `target` and EVERY `ℤ[ω][1/2]` superposition `ψ` supported on clean work
    registers (`∀ M w, w ≠ Sha256BlockWork.zero → ψ.amp (M, w) = Cyc8.zero`):
    1. On ALL `2^512` message blocks `M`, `groverSha256PhaseOracle target` applies the exact phase
       `(-1)^{[SHA256(M) = target]}` with zero denominator loss;
    2. On EVERY non-zero work/schedule/round/ancilla state `w ≠ 0_work`, the output amplitude is
       identically `0` — certifying **100% disentanglement and zero ancilla leakage** across the superposition! -/
theorem grover_sha256_phase_oracle_universal (target : Sha256State) (ψ : QSuperpos Sha256BlockReg)
    (hCleanInit : ∀ M w, w ≠ Sha256BlockWork.zero → ψ.amp (M, w) = Cyc8.zero) :
    (groverSha256PhaseOracle target ψ).denomPow = ψ.denomPow ∧
    (∀ M : Fin 16 → BitVec 32,
      (groverSha256PhaseOracle target ψ).amp (M, Sha256BlockWork.zero) =
        if sha256CompressBV sha256IV_bv M == target
        then (ψ.amp (M, Sha256BlockWork.zero)).neg
        else ψ.amp (M, Sha256BlockWork.zero)) ∧
    (∀ M w, w ≠ Sha256BlockWork.zero →
      (groverSha256PhaseOracle target ψ).amp (M, w) = Cyc8.zero) := by
  have hBen := QSuperpos.bennett_grover_phase_oracle_universal
    (sha256ForwardProg sha256IV_bv) (fun reg => reg.2.digest == target) ψ
  unfold groverSha256PhaseOracle
  refine ⟨hBen.1, ?_, ?_⟩
  · intro M
    rw [hBen.2 (M, Sha256BlockWork.zero)]
    have hFwd := (sha256RevForward64_universal sha256IV_bv M).2.2.2
    change (if (sha256RevForward64 sha256IV_bv (M, Sha256BlockWork.zero)).2.digest == target then _ else _) = _
    rw [hFwd]
  · intro M w hw
    rw [hBen.2 (M, w), hCleanInit M w hw]
    cases ((execRevFwd (sha256ForwardProg sha256IV_bv) (M, w)).2.digest == target) <;>
      simp [Cyc8.zero, Cyc8.neg]

/-! #### Full 2-Block Fixed-Midstate & 3-Block 80-Byte Bitcoin `SHA256d` PoW Grover Oracles -/

/-- Lift a `RevOp Sha256BlockReg` onto any composite register `S` given a read-only message extractor
    and a lens `(getW, setW)` onto its `Sha256BlockWork` component. -/
def liftBlockRevOp {S : Type} (getM : S → Fin 16 → BitVec 32)
    (getW : S → Sha256BlockWork) (setW : S → Sha256BlockWork → S)
    (hGetSet : ∀ s w, getW (setW s w) = w)
    (hSetGet : ∀ s, setW s (getW s) = s)
    (hSetSet : ∀ s w1 w2, setW (setW s w1) w2 = setW s w2)
    (hGetMSet : ∀ s w, getM (setW s w) = getM s)
    (op : RevOp Sha256BlockReg)
    (hPresFwd : ∀ m w, (op.fwd (m, w)).1 = m)
    (hPresInv : ∀ m w, (op.inv (m, w)).1 = m) : RevOp S :=
  let fwdS (s : S) : S := setW s (op.fwd (getM s, getW s)).2
  let invS (s : S) : S := setW s (op.inv (getM s, getW s)).2
  have hL : ∀ s, invS (fwdS s) = s := by
    intro s
    dsimp only [fwdS, invS]
    rw [hGetMSet, hGetSet, hSetSet]
    have hEq : (getM s, (op.fwd (getM s, getW s)).2) = op.fwd (getM s, getW s) := by
      have h1 := hPresFwd (getM s) (getW s)
      cases hp : op.fwd (getM s, getW s)
      rw [hp] at h1; dsimp only [] at h1; subst h1; rfl
    rw [hEq, op.left_inv, hSetGet]
  have hR : ∀ s, fwdS (invS s) = s := by
    intro s
    dsimp only [fwdS, invS]
    rw [hGetMSet, hGetSet, hSetSet]
    have hEq : (getM s, (op.inv (getM s, getW s)).2) = op.inv (getM s, getW s) := by
      have h1 := hPresInv (getM s) (getW s)
      cases hp : op.inv (getM s, getW s)
      rw [hp] at h1; dsimp only [] at h1; subst h1; rfl
    rw [hEq, op.right_inv, hSetGet]
  ⟨fwdS, invS, hL, hR⟩

/-- Every step in `sha256ForwardProg iv` preserves the read-only input block `M`. -/
private theorem sha256ForwardProg_preserves_msg (iv : Sha256State) :
    ∀ op ∈ sha256ForwardProg iv, (∀ m w, (op.fwd (m, w)).1 = m) ∧ (∀ m w, (op.inv (m, w)).1 = m) := by
  intro op hop
  unfold sha256ForwardProg at hop
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hop
  rcases hop with (⟨j, _, rfl⟩ | ⟨t, _, rfl⟩) | rfl
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Lift the entire 113-step `sha256ForwardProg iv` onto a composite state `S`. -/
def liftSha256ForwardProg {S : Type} (iv : Sha256State) (getM : S → Fin 16 → BitVec 32)
    (getW : S → Sha256BlockWork) (setW : S → Sha256BlockWork → S)
    (hGetSet : ∀ s w, getW (setW s w) = w)
    (hSetGet : ∀ s, setW s (getW s) = s)
    (hSetSet : ∀ s w1 w2, setW (setW s w1) w2 = setW s w2)
    (hGetMSet : ∀ s w, getM (setW s w) = getM s) : List (RevOp S) :=
  (sha256ForwardProg iv).pmap
    (fun op hmem =>
      let hP := sha256ForwardProg_preserves_msg iv op hmem
      liftBlockRevOp getM getW setW hGetSet hSetGet hSetSet hGetMSet op hP.1 hP.2)
    (fun _ h => h)

private theorem execRevFwd_liftSha256 {S : Type} (iv : Sha256State) (getM : S → Fin 16 → BitVec 32)
    (getW : S → Sha256BlockWork) (setW : S → Sha256BlockWork → S)
    (hGetSet : ∀ s w, getW (setW s w) = w)
    (hSetGet : ∀ s, setW s (getW s) = s)
    (hSetSet : ∀ s w1 w2, setW (setW s w1) w2 = setW s w2)
    (hGetMSet : ∀ s w, getM (setW s w) = getM s) (s : S) :
    execRevFwd (liftSha256ForwardProg iv getM getW setW hGetSet hSetGet hSetSet hGetMSet) s =
      setW s (sha256RevForward64 iv (getM s, getW s)).2 := by
  have hGen : ∀ (ops : List (RevOp Sha256BlockReg))
      (hPres : ∀ op ∈ ops, (∀ m w, (op.fwd (m, w)).1 = m) ∧ (∀ m w, (op.inv (m, w)).1 = m))
      (s0 : S),
      execRevFwd (ops.pmap
        (fun op hmem => liftBlockRevOp getM getW setW hGetSet hSetGet hSetSet hGetMSet op (hPres op hmem).1 (hPres op hmem).2)
        (fun _ h => h)) s0 =
      setW s0 (execRevFwd ops (getM s0, getW s0)).2 := by
    intro ops
    induction ops with
    | nil =>
      intro _ s0
      exact (hSetGet s0).symm
    | cons op rest ih =>
      intro hPres s0
      rw [List.pmap_cons, execRevFwd_cons, execRevFwd_cons]
      have hFwdS : (liftBlockRevOp getM getW setW hGetSet hSetGet hSetSet hGetMSet op
          (hPres op (List.mem_cons_self ..)).1 (hPres op (List.mem_cons_self ..)).2).fwd s0 =
          setW s0 (op.fwd (getM s0, getW s0)).2 := rfl
      rw [hFwdS]
      have hRest := ih (fun g hg => hPres g (List.mem_cons_of_mem op hg))
        (setW s0 (op.fwd (getM s0, getW s0)).2)
      have hHead := (hPres op (List.mem_cons_self ..)).1 (getM s0) (getW s0)
      have hEq : (getM s0, (op.fwd (getM s0, getW s0)).2) = op.fwd (getM s0, getW s0) := by
        cases hp : op.fwd (getM s0, getW s0)
        rw [hp] at hHead; dsimp only [] at hHead; subst hHead; rfl
      have hPmapEq :
          rest.pmap (fun op_1 hmem => liftBlockRevOp getM getW setW hGetSet hSetGet hSetSet hGetMSet op_1
              (hPres op_1 (List.mem_cons_of_mem op hmem)).1 (hPres op_1 (List.mem_cons_of_mem op hmem)).2)
            (fun _ h => h) =
          rest.pmap (fun op_1 hmem => liftBlockRevOp getM getW setW hGetSet hSetGet hSetSet hGetMSet op_1
              (hPres op_1 hmem).1 (hPres op_1 hmem).2)
            (fun _ h => List.mem_cons_of_mem op h) := by
        apply List.ext_getElem <;> simp
      rw [← hPmapEq]
      refine hRest.trans ?_
      rw [hGetMSet, hGetSet, hSetSet, hEq]
  exact hGen (sha256ForwardProg iv) (sha256ForwardProg_preserves_msg iv) s

/-- Full 2-compression fixed-midstate Bitcoin `SHA256d` register bank:
    `(hdr2, block2Work, outerWork)`. -/
abbrev BtcMidstateReg := (Fin 4 → BitVec 32) × Sha256BlockWork × Sha256BlockWork

def btcMidstateZeroWork : Sha256BlockWork × Sha256BlockWork :=
  (Sha256BlockWork.zero, Sha256BlockWork.zero)

/-- Complete 226-step reversible 2-compression Bitcoin `SHA256d` fixed-midstate forward program
    (128 chained concrete 926-qubit `sha256_round_csa_td1` rounds + 96 message-schedule steps + 2 Davies–Meyer). -/
def btcSha256dMidstateProg (midstate : Sha256State) : List (RevOp BtcMidstateReg) :=
  liftSha256ForwardProg midstate
    (fun s => padBitcoinBlock2 s.1)
    (fun s => s.2.1) (fun s w => (s.1, w, s.2.2))
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) ++
  liftSha256ForwardProg sha256IV_bv
    (fun s => padSha256OuterBlock s.2.1.digest)
    (fun s => s.2.2) (fun s w => (s.1, s.2.1, w))
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)

/-- Complete 2-compression fixed-midstate Bitcoin `SHA256d` Grover PoW Phase Oracle
    using the exact Bitcoin Core inclusive validity predicate `SHA256d(midstate, hdr2) ≤ target` (`src/pow.cpp`). -/
def groverBitcoinMidstateOracle (midstate : Sha256State) (target : Nat)
    (ψ : QSuperpos BtcMidstateReg) : QSuperpos BtcMidstateReg :=
  QSuperpos.bennettPhaseOracle (btcSha256dMidstateProg midstate)
    (fun reg => btcHashLeTarget reg.2.2.digest target) ψ

/-- **MILESTONE 2D — Universal 2-Compression Fixed-Midstate Bitcoin `SHA256d` Grover PoW Oracle Theorem**:
    For EVERY midstate, EVERY Bitcoin PoW target, and EVERY `ℤ[ω][1/2]` superposition `ψ`
    supported on clean work banks (`block2Work = 0, outerWork = 0`):
    1. Applies exact Bitcoin Core inclusive PoW phase kickback
       `(-1)^{[SHA256d(midstate, hdr2) ≤ target]}` on ALL `2^128` `hdr2` inputs
       (accepting `hash < target` and exact boundary `hash = target`, rejecting `hash > target`);
    2. Guarantees **100% disentanglement and zero-restoration** of EVERY Block-2 and Outer-Block
       message-schedule, round, digest, and ancilla register across the entire superposition! -/
theorem grover_bitcoin_sha256d_midstate_oracle_universal
    (midstate : Sha256State) (target : Nat) (ψ : QSuperpos BtcMidstateReg)
    (hCleanInit : ∀ hdr2 w, w ≠ btcMidstateZeroWork → ψ.amp (hdr2, w) = Cyc8.zero) :
    (groverBitcoinMidstateOracle midstate target ψ).denomPow = ψ.denomPow ∧
    (∀ hdr2 : Fin 4 → BitVec 32,
      (groverBitcoinMidstateOracle midstate target ψ).amp (hdr2, btcMidstateZeroWork) =
        if btcHashLeTarget (btcSha256dMidstateBV midstate hdr2) target
        then (ψ.amp (hdr2, btcMidstateZeroWork)).neg
        else ψ.amp (hdr2, btcMidstateZeroWork)) ∧
    (∀ hdr2 w, w ≠ btcMidstateZeroWork →
      (groverBitcoinMidstateOracle midstate target ψ).amp (hdr2, w) = Cyc8.zero) := by
  have hBen := QSuperpos.bennett_grover_phase_oracle_universal
    (btcSha256dMidstateProg midstate) (fun reg => btcHashLeTarget reg.2.2.digest target) ψ
  unfold groverBitcoinMidstateOracle
  refine ⟨hBen.1, ?_, ?_⟩
  · intro hdr2
    rw [hBen.2 (hdr2, btcMidstateZeroWork)]
    have hFwd :
        (execRevFwd (btcSha256dMidstateProg midstate) (hdr2, btcMidstateZeroWork)).2.2.digest =
        btcSha256dMidstateBV midstate hdr2 := by
      unfold btcSha256dMidstateProg btcMidstateZeroWork btcSha256dMidstateBV
      rw [execRevFwd_append, execRevFwd_liftSha256, execRevFwd_liftSha256]
      dsimp only []
      rw [(sha256RevForward64_universal midstate (padBitcoinBlock2 hdr2)).2.2.2,
          (sha256RevForward64_universal sha256IV_bv _).2.2.2]
    rw [hFwd]
  · intro hdr2 w hw
    rw [hBen.2 (hdr2, w), hCleanInit hdr2 w hw]
    cases btcHashLeTarget (execRevFwd (btcSha256dMidstateProg midstate) (hdr2, w)).2.2.digest target <;>
      simp [Cyc8.zero, Cyc8.neg]

/-- Full 3-compression 80-byte Bitcoin header `SHA256d` register bank:
    `((hdr1, hdr2), (blk1Work, blk2Work, outerWork))`. -/
abbrev BtcFullHeaderReg :=
  ((Fin 16 → BitVec 32) × (Fin 4 → BitVec 32)) × (Sha256BlockWork × Sha256BlockWork × Sha256BlockWork)

def btcFullHeaderZeroWork : Sha256BlockWork × Sha256BlockWork × Sha256BlockWork :=
  (Sha256BlockWork.zero, Sha256BlockWork.zero, Sha256BlockWork.zero)

/-- Lift a `RevOp Sha256BlockReg` parameterized dynamically by a state-dependent IV `getIV : S → Sha256State`
    (needed for Block 2 which reads the dynamically computed `midstate = blk1Work.digest` from Block 1!). -/
def liftSha256ForwardProgDynIV {S : Type}
    (getIV : S → Sha256State) (getM : S → Fin 16 → BitVec 32)
    (getW : S → Sha256BlockWork) (setW : S → Sha256BlockWork → S)
    (hGetSet : ∀ s w, getW (setW s w) = w)
    (hSetGet : ∀ s, setW s (getW s) = s)
    (hSetSet : ∀ s w1 w2, setW (setW s w1) w2 = setW s w2)
    (hGetIVSet : ∀ s w, getIV (setW s w) = getIV s)
    (hGetMSet : ∀ s w, getM (setW s w) = getM s) : List (RevOp S) :=
  let liftOp (mkOp : Sha256State → RevOp Sha256BlockReg)
      (hPresFwd : ∀ iv m w, ((mkOp iv).fwd (m, w)).1 = m)
      (hPresInv : ∀ iv m w, ((mkOp iv).inv (m, w)).1 = m) : RevOp S :=
    let fwdS (s : S) : S := setW s ((mkOp (getIV s)).fwd (getM s, getW s)).2
    let invS (s : S) : S := setW s ((mkOp (getIV s)).inv (getM s, getW s)).2
    have hL : ∀ s, invS (fwdS s) = s := by
      intro s; dsimp only [fwdS, invS]
      rw [hGetIVSet, hGetMSet, hGetSet, hSetSet]
      have hEq : (getM s, ((mkOp (getIV s)).fwd (getM s, getW s)).2) = (mkOp (getIV s)).fwd (getM s, getW s) := by
        have h1 := hPresFwd (getIV s) (getM s) (getW s)
        cases hp : (mkOp (getIV s)).fwd (getM s, getW s)
        rw [hp] at h1; dsimp only [] at h1; subst h1; rfl
      rw [hEq, (mkOp (getIV s)).left_inv, hSetGet]
    have hR : ∀ s, fwdS (invS s) = s := by
      intro s; dsimp only [fwdS, invS]
      rw [hGetIVSet, hGetMSet, hGetSet, hSetSet]
      have hEq : (getM s, ((mkOp (getIV s)).inv (getM s, getW s)).2) = (mkOp (getIV s)).inv (getM s, getW s) := by
        have h1 := hPresInv (getIV s) (getM s) (getW s)
        cases hp : (mkOp (getIV s)).inv (getM s, getW s)
        rw [hp] at h1; dsimp only [] at h1; subst h1; rfl
      rw [hEq, (mkOp (getIV s)).right_inv, hSetGet]
    ⟨fwdS, invS, hL, hR⟩
  (List.finRange 48).map (fun j => liftOp (fun _ => revScheduleStep j) (fun _ _ _ => rfl) (fun _ _ _ => rfl)) ++
  (List.finRange 64).map (fun t => liftOp (fun iv => revConcreteRoundStep iv t) (fun _ _ _ => rfl) (fun _ _ _ => rfl)) ++
  [liftOp revDaviesMeyerStep (fun _ _ _ => rfl) (fun _ _ _ => rfl)]

private theorem execRevFwd_liftSha256DynIV {S : Type}
    (getIV : S → Sha256State) (getM : S → Fin 16 → BitVec 32)
    (getW : S → Sha256BlockWork) (setW : S → Sha256BlockWork → S)
    (hGetSet : ∀ s w, getW (setW s w) = w)
    (hSetGet : ∀ s, setW s (getW s) = s)
    (hSetSet : ∀ s w1 w2, setW (setW s w1) w2 = setW s w2)
    (hGetIVSet : ∀ s w, getIV (setW s w) = getIV s)
    (hGetMSet : ∀ s w, getM (setW s w) = getM s) (s : S) :
    execRevFwd (liftSha256ForwardProgDynIV getIV getM getW setW hGetSet hSetGet hSetSet hGetIVSet hGetMSet) s =
      setW s (sha256RevForward64 (getIV s) (getM s, getW s)).2 := by
  have hMapGen : ∀ {ι : Type} (xs : List ι) (mkOp : ι → Sha256State → RevOp Sha256BlockReg)
      (hPF : ∀ i iv m w, ((mkOp i iv).fwd (m, w)).1 = m)
      (hPI : ∀ i iv m w, ((mkOp i iv).inv (m, w)).1 = m)
      (s0 : S),
      execRevFwd (xs.map fun i =>
        ({ fwd := fun s => setW s ((mkOp i (getIV s)).fwd (getM s, getW s)).2
           inv := fun s => setW s ((mkOp i (getIV s)).inv (getM s, getW s)).2
           left_inv := by
             intro s; rw [hGetIVSet, hGetMSet, hGetSet, hSetSet]
             have hEq : (getM s, ((mkOp i (getIV s)).fwd (getM s, getW s)).2) = (mkOp i (getIV s)).fwd (getM s, getW s) := by
               have h1 := hPF i (getIV s) (getM s) (getW s)
               cases hp : (mkOp i (getIV s)).fwd (getM s, getW s)
               rw [hp] at h1; dsimp only [] at h1; subst h1; rfl
             rw [hEq, (mkOp i (getIV s)).left_inv, hSetGet]
           right_inv := by
             intro s; rw [hGetIVSet, hGetMSet, hGetSet, hSetSet]
             have hEq : (getM s, ((mkOp i (getIV s)).inv (getM s, getW s)).2) = (mkOp i (getIV s)).inv (getM s, getW s) := by
               have h1 := hPI i (getIV s) (getM s) (getW s)
               cases hp : (mkOp i (getIV s)).inv (getM s, getW s)
               rw [hp] at h1; dsimp only [] at h1; subst h1; rfl
             rw [hEq, (mkOp i (getIV s)).right_inv, hSetGet] } : RevOp S)) s0 =
      setW s0 (execRevFwd (xs.map fun i => mkOp i (getIV s0)) (getM s0, getW s0)).2 := by
    intro ι xs mkOp hPF hPI
    induction xs with
    | nil => intro s0; exact (hSetGet s0).symm
    | cons x rest ih =>
      intro s0
      simp only [List.map_cons, execRevFwd, List.foldl_cons]
      have hR := ih (setW s0 ((mkOp x (getIV s0)).fwd (getM s0, getW s0)).2)
      unfold execRevFwd at hR
      rw [hR, hGetIVSet, hGetMSet, hGetSet, hSetSet]
      have hHead := hPF x (getIV s0) (getM s0) (getW s0)
      have hEq : (getM s0, ((mkOp x (getIV s0)).fwd (getM s0, getW s0)).2) = (mkOp x (getIV s0)).fwd (getM s0, getW s0) := by
        cases hp : (mkOp x (getIV s0)).fwd (getM s0, getW s0)
        rw [hp] at hHead; dsimp only [] at hHead; subst hHead; rfl
      rw [hEq]
  unfold liftSha256ForwardProgDynIV sha256RevForward64 sha256ForwardProg
  rw [execRevFwd_append, execRevFwd_append, execRevFwd_append, execRevFwd_append]
  have h1 := hMapGen (List.finRange 48) (fun j _ => revScheduleStep j) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) s
  rw [h1]
  have h2 := hMapGen (List.finRange 64) (fun t iv => revConcreteRoundStep iv t) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (setW s (execRevFwd ((List.finRange 48).map revScheduleStep) (getM s, getW s)).2)
  rw [h2, hGetIVSet, hGetMSet, hGetSet, hSetSet]
  have hPres48 : (execRevFwd ((List.finRange 48).map revScheduleStep) (getM s, getW s)).1 = getM s := by
    have aux : ∀ (ops : List (RevOp Sha256BlockReg)) (hP : ∀ op ∈ ops, ∀ m w, (op.fwd (m, w)).1 = m) (m w),
        (execRevFwd ops (m, w)).1 = m := by
      intro ops; induction ops with
      | nil => intro _ _ _; rfl
      | cons op rest ih =>
        intro hP m w
        simp only [execRevFwd, List.foldl_cons]
        have h1 := hP op (List.mem_cons_self ..) m w
        cases hp : op.fwd (m, w)
        rw [hp] at h1; dsimp only [] at h1; subst h1
        exact ih (fun g hg => hP g (List.mem_cons_of_mem op hg)) _ _
    exact aux _ (fun op hop => by
      simp only [List.mem_map] at hop; rcases hop with ⟨_, _, rfl⟩; intro _ _; rfl) _ _
  have hEq48 :
      (getM s, (execRevFwd ((List.finRange 48).map revScheduleStep) (getM s, getW s)).2) =
      execRevFwd ((List.finRange 48).map revScheduleStep) (getM s, getW s) := by
    cases hp : execRevFwd ((List.finRange 48).map revScheduleStep) (getM s, getW s)
    rw [hp] at hPres48; dsimp only [] at hPres48; subst hPres48; rfl
  rw [hEq48, execRevFwd_singleton, execRevFwd_singleton]
  dsimp only []
  rw [hGetIVSet, hGetMSet, hGetSet, hSetSet]
  have hPres64 : ∀ st, (execRevFwd ((List.finRange 64).map (revConcreteRoundStep (getIV s))) st).1 = st.1 := by
    have aux : ∀ (ops : List (RevOp Sha256BlockReg)) (hP : ∀ op ∈ ops, ∀ st, (op.fwd st).1 = st.1) (st),
        (execRevFwd ops st).1 = st.1 := by
      intro ops; induction ops with
      | nil => intro _ _; rfl
      | cons op rest ih =>
        intro hP st
        rw [execRevFwd_cons, ih (fun g hg => hP g (List.mem_cons_of_mem op hg)), hP op (List.mem_cons_self ..)]
    exact aux _ (fun op hop => by
      simp only [List.mem_map] at hop; rcases hop with ⟨_, _, rfl⟩; intro _; rfl)
  have hEq64 :
      (getM s, (execRevFwd ((List.finRange 64).map (revConcreteRoundStep (getIV s)))
        (execRevFwd ((List.finRange 48).map revScheduleStep) (getM s, getW s))).2) =
      execRevFwd ((List.finRange 64).map (revConcreteRoundStep (getIV s)))
        (execRevFwd ((List.finRange 48).map revScheduleStep) (getM s, getW s)) := by
    have hp1 := hPres64 (execRevFwd ((List.finRange 48).map revScheduleStep) (getM s, getW s))
    rw [hPres48] at hp1
    cases hp : execRevFwd ((List.finRange 64).map (revConcreteRoundStep (getIV s)))
      (execRevFwd ((List.finRange 48).map revScheduleStep) (getM s, getW s))
    rw [hp] at hp1; dsimp only [] at hp1; subst hp1; rfl
  have hMapEq : (List.finRange 64).map (fun i => revConcreteRoundStep (getIV s) i) =
      (List.finRange 64).map (revConcreteRoundStep (getIV s)) := rfl
  rw [hMapEq, hEq64]

/-- Complete 339-step reversible 3-compression 80-byte Bitcoin header `SHA256d` forward program
    (192 chained concrete 926-qubit `sha256_round_csa_td1` rounds + 144 message-schedule steps + 3 Davies–Meyer). -/
def btcSha256dFullHeaderProg : List (RevOp BtcFullHeaderReg) :=
  liftSha256ForwardProg sha256IV_bv
    (fun s => s.1.1)
    (fun s => s.2.1) (fun s w => (s.1, w, s.2.2.1, s.2.2.2))
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) ++
  liftSha256ForwardProgDynIV
    (fun s => s.2.1.digest) (fun s => padBitcoinBlock2 s.1.2)
    (fun s => s.2.2.1) (fun s w => (s.1, s.2.1, w, s.2.2.2))
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ++
  liftSha256ForwardProg sha256IV_bv
    (fun s => padSha256OuterBlock s.2.2.1.digest)
    (fun s => s.2.2.2) (fun s w => (s.1, s.2.1, s.2.2.1, w))
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)

/-- Complete 3-compression 80-byte Bitcoin Header `SHA256d` Grover PoW Phase Oracle
    using the exact Bitcoin Core inclusive validity predicate `SHA256d(hdr1, hdr2) ≤ target` (`src/pow.cpp`). -/
def groverBitcoinSha256dOracle (target : Nat)
    (ψ : QSuperpos BtcFullHeaderReg) : QSuperpos BtcFullHeaderReg :=
  QSuperpos.bennettPhaseOracle btcSha256dFullHeaderProg
    (fun reg => btcHashLeTarget reg.2.2.2.digest target) ψ

/-- **MILESTONE 2E — Universal Full 80-Byte Bitcoin `SHA256d` PoW Grover Phase-Oracle Theorem
    (`grover_bitcoin_sha256d_oracle_universal`)**:
    For EVERY Bitcoin PoW target and EVERY `ℤ[ω][1/2]` superposition `ψ` over ALL `2^640`
    80-byte Bitcoin block headers `(hdr1, hdr2)` supported on clean work banks:
    1. Applies exact Bitcoin Core inclusive PoW phase kickback `(-1)^{[SHA256d(hdr1, hdr2) ≤ target]}`
       (matching `src/pow.cpp`: `hash < target` → flip, `hash = target` → flip, `hash > target` → keep);
    2. Certifies **100% disentanglement and zero-restoration** of ALL Block-1, Block-2, and Outer-Block
       message-schedule, round (192 concrete 926-qubit rounds), digest, and ancilla registers! -/
theorem grover_bitcoin_sha256d_oracle_universal
    (target : Nat) (ψ : QSuperpos BtcFullHeaderReg)
    (hCleanInit : ∀ hdr w, w ≠ btcFullHeaderZeroWork → ψ.amp (hdr, w) = Cyc8.zero) :
    (groverBitcoinSha256dOracle target ψ).denomPow = ψ.denomPow ∧
    (∀ hdr1 hdr2,
      (groverBitcoinSha256dOracle target ψ).amp ((hdr1, hdr2), btcFullHeaderZeroWork) =
        if btcHashLeTarget (btcSha256dHeaderBV hdr1 hdr2) target
        then (ψ.amp ((hdr1, hdr2), btcFullHeaderZeroWork)).neg
        else ψ.amp ((hdr1, hdr2), btcFullHeaderZeroWork)) ∧
    (∀ hdr w, w ≠ btcFullHeaderZeroWork →
      (groverBitcoinSha256dOracle target ψ).amp (hdr, w) = Cyc8.zero) := by
  have hBen := QSuperpos.bennett_grover_phase_oracle_universal
    btcSha256dFullHeaderProg (fun reg => btcHashLeTarget reg.2.2.2.digest target) ψ
  unfold groverBitcoinSha256dOracle
  refine ⟨hBen.1, ?_, ?_⟩
  · intro hdr1 hdr2
    rw [hBen.2 ((hdr1, hdr2), btcFullHeaderZeroWork)]
    have hFwd :
        (execRevFwd btcSha256dFullHeaderProg ((hdr1, hdr2), btcFullHeaderZeroWork)).2.2.2.digest =
        btcSha256dHeaderBV hdr1 hdr2 := by
      unfold btcSha256dFullHeaderProg btcFullHeaderZeroWork btcSha256dHeaderBV btcSha256dMidstateBV
      rw [execRevFwd_append, execRevFwd_append,
          execRevFwd_liftSha256, execRevFwd_liftSha256DynIV, execRevFwd_liftSha256]
      dsimp only []
      rw [(sha256RevForward64_universal sha256IV_bv hdr1).2.2.2,
          (sha256RevForward64_universal _ (padBitcoinBlock2 hdr2)).2.2.2,
          (sha256RevForward64_universal sha256IV_bv _).2.2.2]
    rw [hFwd]
  · intro hdr w hw
    rw [hBen.2 (hdr, w), hCleanInit hdr w hw]
    cases btcHashLeTarget (execRevFwd btcSha256dFullHeaderProg (hdr, w)).2.2.2.digest target <;>
      simp [Cyc8.zero, Cyc8.neg]

/-- **Explicit Three-Case Phase-Kickback Boundary Theorem** for `groverBitcoinSha256dOracle`:
    certifies that for EVERY 80-byte header `(hdr1, hdr2)` and target `target`:
    - `hash < target` applies `-1` phase flip;
    - `hash = target` applies `-1` phase flip (matching Bitcoin Core `src/pow.cpp` inclusive `≤`);
    - `hash > target` applies `+1` (unchanged) phase. -/
theorem grover_bitcoin_sha256d_oracle_boundary_cases
    (target : Nat) (ψ : QSuperpos BtcFullHeaderReg)
    (hCleanInit : ∀ hdr w, w ≠ btcFullHeaderZeroWork → ψ.amp (hdr, w) = Cyc8.zero)
    (hdr1 : Fin 16 → BitVec 32) (hdr2 : Fin 4 → BitVec 32) :
    let hNat := btcHashToPoWNat (btcSha256dHeaderBV hdr1 hdr2)
    let outAmp := (groverBitcoinSha256dOracle target ψ).amp ((hdr1, hdr2), btcFullHeaderZeroWork)
    let inAmp := ψ.amp ((hdr1, hdr2), btcFullHeaderZeroWork)
    (hNat < target → outAmp = inAmp.neg) ∧
    (hNat = target → outAmp = inAmp.neg) ∧
    (target < hNat → outAmp = inAmp) := by
  intro hNat outAmp inAmp
  have hOr := (grover_bitcoin_sha256d_oracle_universal target ψ hCleanInit).2.1 hdr1 hdr2
  have hCases := btcHashLeTarget_three_cases (btcSha256dHeaderBV hdr1 hdr2) target
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    change outAmp = inAmp.neg
    dsimp only [outAmp, inAmp]
    rw [hOr, hCases.1 hlt]
    rfl
  · intro heq
    change outAmp = inAmp.neg
    dsimp only [outAmp, inAmp]
    rw [hOr, hCases.2.1 heq]
    rfl
  · intro hgt
    change outAmp = inAmp
    dsimp only [outAmp, inAmp]
    rw [hOr, hCases.2.2 hgt]
    rfl

/-- Exact NIST `"abc"` & Bitcoin Genesis Block Header pure-kernel validation of `sha256CompressBV`
    and `btcSha256dHeaderBV` (including Bitcoin PoW threshold `genesisHash < genesisTarget`). -/
def nistAbcBlockBV : Fin 16 → BitVec 32 := fun i =>
  match i.val with
  | 0 => 0x61626380#32
  | 15 => 0x00000018#32
  | _ => 0#32

def genesisHdr1BV : Fin 16 → BitVec 32 := fun i =>
  match i.val with
  | 0  => 0x01000000#32
  | 9  => 0x3ba3edfd#32
  | 10 => 0x7a7b12b2#32
  | 11 => 0x7ac72c3e#32
  | 12 => 0x67768f61#32
  | 13 => 0x7fc81bc3#32
  | 14 => 0x888a5132#32
  | 15 => 0x3a9fb8aa#32
  | _  => 0#32

def genesisHdr2BV : Fin 4 → BitVec 32 := fun i =>
  match i.val with
  | 0 => 0x4b1e5e4a#32
  | 1 => 0x29ab5f49#32
  | 2 => 0xffff001d#32
  | 3 => 0x1dac2b7c#32
  | _ => 0#32

/-- Difficulty-1 Bitcoin Genesis target `0x00000000ffff0000...` (`0xffff * 2^(8*(0x1d - 3))`). -/
def bitcoinGenesisTarget : Nat := 0xffff * 2 ^ 208

/-- `O(64)` memoized `SHA-256` message-schedule expansion into a `List (BitVec 32)` of length `64`. -/
def sha256ExpandList (M : Fin 16 → BitVec 32) : List (BitVec 32) :=
  let init : List (BitVec 32) := (List.finRange 16).map M
  let rec go (k : Nat) (acc : List (BitVec 32)) : List (BitVec 32) :=
    match k with
    | 0 => acc
    | k' + 1 =>
      let t := acc.length
      let w := acc.getD (t - 16) 0#32 +
               smallSigma0 (acc.getD (t - 15) 0#32) +
               acc.getD (t - 7) 0#32 +
               smallSigma1 (acc.getD (t - 2) 0#32)
      go k' (acc ++ [w])
  go 48 init

/-- `O(64)` fast kernel evaluator for `sha256CompressBV`. -/
def sha256CompressBVFast (iv : Sha256State) (M : Fin 16 → BitVec 32) : Sha256State :=
  let wList := sha256ExpandList M
  iv.add (sha256RoundsBV iv (fun t => wList.getD t 0#32) 64)

private theorem list_getD_append_lt {α : Type} (xs ys : List α) (i : Nat) (d : α) (hi : i < xs.length) :
    (xs ++ ys).getD i d = xs.getD i d := by
  simp [List.getD, List.getElem?_append_left hi]

private theorem list_getD_append_eq {α : Type} (xs : List α) (w d : α) :
    (xs ++ [w]).getD xs.length d = w := by
  simp [List.getD]

private theorem sha256ExpandList_go_spec (M : Fin 16 → BitVec 32) :
    ∀ (k : Nat) (acc : List (BitVec 32)),
      16 ≤ acc.length →
      (∀ i, i < acc.length → acc.getD i 0#32 = sha256ScheduleWord M i) →
      (sha256ExpandList.go k acc).length = acc.length + k ∧
      (∀ i, i < acc.length + k → (sha256ExpandList.go k acc).getD i 0#32 = sha256ScheduleWord M i) := by
  intro k
  induction k with
  | zero =>
    intro acc _ hInv
    exact ⟨by simp [sha256ExpandList.go], fun i hi => hInv i (by omega)⟩
  | succ k ih =>
    intro acc hGe hInv
    simp only [sha256ExpandList.go]
    let t := acc.length
    let w := acc.getD (t - 16) 0#32 +
             smallSigma0 (acc.getD (t - 15) 0#32) +
             acc.getD (t - 7) 0#32 +
             smallSigma1 (acc.getD (t - 2) 0#32)
    have hwEq : w = sha256ScheduleWord M t := by
      dsimp only [w]
      rw [hInv (t - 16) (by omega), hInv (t - 15) (by omega),
          hInv (t - 7) (by omega), hInv (t - 2) (by omega)]
      conv => rhs; rw [sha256ScheduleWord]
      simp [show ¬(t < 16) by omega]
    have hNextInv : ∀ i, i < (acc ++ [w]).length → (acc ++ [w]).getD i 0#32 = sha256ScheduleWord M i := by
      intro i hi
      rw [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < acc.length
      · rw [list_getD_append_lt acc [w] i 0#32 hlt]
        exact hInv i hlt
      · have hieq : i = acc.length := by omega
        subst hieq
        rw [list_getD_append_eq acc w 0#32]
        exact hwEq
    rcases ih (acc ++ [w]) (by simp; omega) hNextInv with ⟨hSz, hAll⟩
    rw [List.length_append, List.length_singleton] at hSz hAll
    refine ⟨?_, ?_⟩
    · change (sha256ExpandList.go k (acc ++ [w])).length = acc.length + (k + 1)
      omega
    · intro i hi
      exact hAll i (by omega)

private theorem sha256RoundsBV_congr (iv : Sha256State) (W1 W2 : Nat → BitVec 32) (n : Nat)
    (h : ∀ t, t < n → W1 t = W2 t) :
    sha256RoundsBV iv W1 n = sha256RoundsBV iv W2 n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sha256RoundsBV, ih (fun t ht => h t (by omega)), h k (by omega)]

/-- Universal equivalence between `O(64)` `sha256CompressBVFast` and recursive `sha256CompressBV`. -/
theorem sha256CompressBVFast_eq (iv : Sha256State) (M : Fin 16 → BitVec 32) :
    sha256CompressBVFast iv M = sha256CompressBV iv M := by
  have hInit : ∀ i, i < ((List.finRange 16).map M).length →
      ((List.finRange 16).map M).getD i 0#32 = sha256ScheduleWord M i := by
    intro i hi
    simp only [List.length_map, List.length_finRange] at hi
    simp only [List.getD, List.getElem?_map, List.getElem?_eq_getElem (by simp; omega : i < (List.finRange 16).length),
               List.getElem_finRange, Option.map_some, Option.getD_some]
    unfold sha256ScheduleWord
    simp [hi]
  have hSpec := sha256ExpandList_go_spec M 48 ((List.finRange 16).map M) (by simp) hInit
  have hW : ∀ t, t < 64 → (sha256ExpandList M).getD t 0#32 = sha256ScheduleWord M t :=
    fun t ht => hSpec.2 t (by simp; omega)
  exact congrArg (Sha256State.add iv) (sha256RoundsBV_congr iv (fun t => (sha256ExpandList M).getD t 0#32) (sha256ScheduleWord M) 64 hW)

theorem sha256_bv_nist_abc_and_genesis_certified :
    let hGen := btcSha256dHeaderBV genesisHdr1BV genesisHdr2BV
    let nGen := btcHashToPoWNat hGen
    sha256CompressBV sha256IV_bv nistAbcBlockBV =
      ⟨0xba7816bf#32, 0x8f01cfea#32, 0x414140de#32, 0x5dae2223#32,
       0xb00361a3#32, 0x96177a9c#32, 0xb410ff61#32, 0xf20015ad#32⟩ ∧
    hGen =
      ⟨0x6fe28c0a#32, 0xb6f1b372#32, 0xc1a6a246#32, 0xae63f74f#32,
       0x931e8365#32, 0xe15a089c#32, 0x68d61900#32, 0x00000000#32⟩ ∧
    btcHashLeTarget hGen bitcoinGenesisTarget = true ∧
    btcHashLeTarget hGen nGen = true ∧
    btcHashLtTarget hGen nGen = false ∧
    btcHashLeTarget hGen (nGen - 1) = false := by
  intro hGen nGen
  have hAbc : sha256CompressBV sha256IV_bv nistAbcBlockBV =
      ⟨0xba7816bf#32, 0x8f01cfea#32, 0x414140de#32, 0x5dae2223#32,
       0xb00361a3#32, 0x96177a9c#32, 0xb410ff61#32, 0xf20015ad#32⟩ := by
    rw [← sha256CompressBVFast_eq]
    decide +kernel
  have hGenEq : hGen =
      ⟨0x6fe28c0a#32, 0xb6f1b372#32, 0xc1a6a246#32, 0xae63f74f#32,
       0x931e8365#32, 0xe15a089c#32, 0x68d61900#32, 0x00000000#32⟩ := by
    dsimp only [hGen]
    unfold btcSha256dHeaderBV btcSha256dMidstateBV
    rw [← sha256CompressBVFast_eq, ← sha256CompressBVFast_eq, ← sha256CompressBVFast_eq]
    decide +kernel
  refine ⟨hAbc, hGenEq, ?_, ?_, ?_, ?_⟩
  · rw [hGenEq]; decide +kernel
  · dsimp only [nGen]; rw [hGenEq]; decide +kernel
  · dsimp only [nGen]; rw [hGenEq]; decide +kernel
  · dsimp only [nGen]; rw [hGenEq]; decide +kernel

/-- **MILESTONE 2F — Exact Conditional Grover Oracle Resource Rollup Identities**:
    Certifies the exact arithmetic scaling identities conditioned on the stated 1-block
    CSA-Gidney `SHA-256` baseline cost (`98,720 T`, `T-depth = 2,335`, from
    `sha256_1block_csa_rollup_and_baselines`), clearly distinguished from the functional
    and quantum verification of the published OpenQASM 2.0 circuits and from an
    unconditional end-to-end compiled multi-block netlist gate count:
    - 1-block `SHA-256` forward: `98,720 T`, `T-depth = 2,335`;
      with `2×` Bennett mirror uncompute: **`197,440 T`, `T-depth = 4,670`**;
    - 2-compression fixed-midstate Bitcoin `SHA256d`:
      - forward (`0-T` uncompute): **`197,440 T`, `T-depth = 4,670`**;
      - full `2×` Bennett mirror uncompute: **`394,880 T`, `T-depth = 9,340`**;
    - Full 3-compression 80-byte header `SHA256d`:
      - forward (`0-T` uncompute): **`296,160 T`, `T-depth = 7,005`**;
      - full `2×` Bennett mirror uncompute: **`592,320 T`, `T-depth = 14,010`**! -/
theorem grover_oracle_resource_rollups :
    let sha1T := 98720
    let sha1TD := 2335
    let sha1MirrorT := 2 * sha1T
    let sha1MirrorTD := 2 * sha1TD
    let sha2dMidFwdT := 2 * sha1T
    let sha2dMidFwdTD := 2 * sha1TD
    let sha2dMidMirrorT := 2 * sha2dMidFwdT
    let sha2dMidMirrorTD := 2 * sha2dMidFwdTD
    let sha2dHdrFwdT := 3 * sha1T
    let sha2dHdrFwdTD := 3 * sha1TD
    let sha2dHdrMirrorT := 2 * sha2dHdrFwdT
    let sha2dHdrMirrorTD := 2 * sha2dHdrFwdTD
    sha1MirrorT = 197440 ∧ sha1MirrorTD = 4670 ∧
    sha2dMidFwdT = 197440 ∧ sha2dMidFwdTD = 4670 ∧
    sha2dMidMirrorT = 394880 ∧ sha2dMidMirrorTD = 9340 ∧
    sha2dHdrFwdT = 296160 ∧ sha2dHdrFwdTD = 7005 ∧
    sha2dHdrMirrorT = 592320 ∧ sha2dHdrMirrorTD = 14010 := by
  decide

end BtcQuantum
