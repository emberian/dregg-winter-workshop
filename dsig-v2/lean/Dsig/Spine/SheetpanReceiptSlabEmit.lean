import Dsig.Compiler.SlabKeccak

/-!
# `Dsig.Spine.SheetpanReceiptSlabEmit` — the receipt-batch step circuit of `dsig-sheetpan`

`sheetpanReceiptBatchCircuit n` is a `SlabCircuit` over `343 * (n + 1)` words that advances a
receipt chain by `n` conservation receipts. A receipt is seven words

    prevCommit  postCommit  nullifier  assetId  amtIn  amtOut  era

and the chain state is a 256-bit rolling digest plus the last nullifier absorbed. For each receipt
the rows check:

* `prevCommit ≠ 0`;
* `nullifier` is strictly above the previous nullifier of the chain (so it is non-zero and the
  whole chain is strictly ascending);
* `assetId` is the batch's public asset;
* `anchorEra ≤ era` for the batch's public anchor era (the receipt's deadline has not passed);
* two 128-bit `(lo, hi)` accumulators, one for `amtIn` and one for `amtOut`, advance by exact
  integer addition with an explicit carry word;
* the next digest is the first four limbs of one-block `TurboSHAKE256` over
  `"sheetpan-rcpt-v1" ‖ digest ‖ receipt`.

The closing rows check `Σ amtIn = Σ amtOut + fee` on the 128-bit totals.

What the circuit does not check: that `prevCommit → postCommit` is a step of any particular
object (`TabEscrowBushel` or otherwise). That is the object's own circuit. Here the two
commitments are only bound into the digest. Nullifier uniqueness is by strict ascent along the
chain, not by insertion into a sorted-gap set. Every receipt in a batch has the same asset.

Main results:

* `sheetpanReceiptBatchCircuit_sat_iff`: `Sat` holds exactly when the public statement is the
  thirteen statement words of the trace and the trace meets `BatchTrace`.
* `sheetpanReceiptBatchCircuit_sound`: a satisfying trace carries `n` receipts with
  `ReceiptStepOk` from the public previous state to the public next state.
* `sheetpanReceiptBatchCircuit_wf`, `emptyBatch_sat`.

Layout. Block `k` is words `343 * k ..< 343 * (k + 1)`. Block `k + 1` holds receipt `k`:
offsets `0..6` the receipt, `7` `prevCommit - 1`, `8` previous nullifier `+ 1`, `9` nullifier
slack, `10` era slack, `11 12 13` the `amtIn` accumulator `(lo, carry, hi)`, `14 15 16` the
`amtOut` accumulator, `17..342` the commitment trace, whose digest limbs sit at `317..320`.
Block `0` holds the statement in the same slots: `2` previous nullifier, `3` asset, `4` fee,
`6` anchor era, `7` the constant `1`, `11 13 14 16` zero accumulators, `12` the carry of the
closing addition, `317..320` the previous digest.
-/

namespace Dsig.Spine.SheetpanReceiptSlabEmit

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabKeccak

set_option autoImplicit false

/-! ## 64-bit addition with an explicit carry word -/

/-- `c` is the carry out of bit `63` of `x + y`, given that `s` is their wrapping sum. -/
def carryOutEq (x y s c : BitVec 64) : Prop :=
  ((y >>> 63 ^^^ s >>> 63) &&& (x >>> 63 ^^^ s >>> 63)) ^^^
    (((x >>> 63 ^^^ y >>> 63) ^^^ s >>> 63) ^^^ c) = 0#64

/-- Row defining the carry word `c` of `a + b = sum`. -/
def carryOutRow (a b sum c : Nat) : SlabAndRow :=
  ⟨(sr63 b).xor (sr63 sum), (sr63 a).xor (sr63 sum),
    (((sr63 a).xor (sr63 b)).xor (sr63 sum)).xor (SlabLin.word c)⟩

theorem carryOutRow_sat_iff (w : Nat → BitVec 64) (a b sum c : Nat) :
    (carryOutRow a b sum c).Sat w ↔ carryOutEq (w a) (w b) (w sum) (w c) := by
  simp only [SlabAndRow.Sat, carryOutRow, eval_xor, eval_sr63, eval_word, carryOutEq]

theorem carry64_true {x y : BitVec 64} (h : 2 ^ 64 ≤ x.toNat + y.toNat) :
    BitVec.carry (63 + 1) x y false = true := by
  show decide (x.toNat % 2 ^ 64 + y.toNat % 2 ^ 64 + false.toNat ≥ 2 ^ 64) = true
  apply decide_eq_true
  have hx := x.isLt
  have hy := y.isLt
  simp only [Bool.toNat_false, Nat.add_zero]
  omega

theorem carry64_false {x y : BitVec 64} (h : x.toNat + y.toNat < 2 ^ 64) :
    BitVec.carry (63 + 1) x y false = false := by
  show decide (x.toNat % 2 ^ 64 + y.toNat % 2 ^ 64 + false.toNat ≥ 2 ^ 64) = false
  apply decide_eq_false
  have hx := x.isLt
  have hy := y.isLt
  simp only [Bool.toNat_false, Nat.add_zero]
  omega

theorem carryOutEq_bit_zero {x y s c : BitVec 64} (h1 : carryEq x y s)
    (h2 : carryOutEq x y s c) : c.getLsbD 0 = BitVec.carry (63 + 1) x y false := by
  have hc63 := carryEq_carry h1 63 (by decide)
  unfold carryOutEq at h2
  have hb := congrArg (fun v => v.getLsbD 0) h2
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shr63_bit_zero, BitVec.getLsbD_zero] at hb
  rw [BitVec.carry_succ, ← hc63]
  revert hb
  cases x.getLsbD 63 <;> cases y.getLsbD 63 <;> cases s.getLsbD 63 <;> cases c.getLsbD 0 <;>
    decide

theorem carryOutEq_bit_succ {x y s c : BitVec 64} (h2 : carryOutEq x y s c) (i : Nat) :
    c.getLsbD (i + 1) = false := by
  unfold carryOutEq at h2
  have hb := congrArg (fun v => v.getLsbD (i + 1)) h2
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shr63_bit_succ, BitVec.getLsbD_zero] at hb
  revert hb
  cases c.getLsbD (i + 1) <;> decide

/-- A word whose bits above bit `0` are all clear is `0` or `1`, according to bit `0`. -/
theorem toNat_of_low_bit {c : BitVec 64} {b : Bool} (h0 : c.getLsbD 0 = b)
    (hs : ∀ i, c.getLsbD (i + 1) = false) : c.toNat = b.toNat := by
  have hlt : c.toNat < 2 ^ 1 := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact hs j
  have h0' : c.toNat.testBit 0 = b := h0
  rw [Nat.testBit_zero] at h0'
  cases b with
  | false =>
    have h := of_decide_eq_false h0'
    show c.toNat = 0
    omega
  | true =>
    have h := of_decide_eq_true h0'
    show c.toNat = 1
    omega

theorem one_bit_succ : ∀ i, i < 63 → (1#64).getLsbD (i + 1) = false := by decide

theorem add_carry_sound {x y s c : BitVec 64} (h1 : carryEq x y s) (h2 : carryOutEq x y s c) :
    x.toNat + y.toNat = s.toNat + 2 ^ 64 * c.toNat ∧ c.toNat ≤ 1 := by
  have hs := carryEq_sum h1
  have hc := toNat_of_low_bit (carryOutEq_bit_zero h1 h2) (carryOutEq_bit_succ h2)
  have hsn : s.toNat = (x.toNat + y.toNat) % 2 ^ 64 := by rw [hs, BitVec.toNat_add]
  have hx := x.isLt
  have hy := y.isLt
  by_cases hov : 2 ^ 64 ≤ x.toNat + y.toNat
  · rw [carry64_true hov] at hc
    have hc1 : c.toNat = 1 := hc
    omega
  · rw [carry64_false (by omega)] at hc
    have hc0 : c.toNat = 0 := hc
    omega

theorem carryEq_add (x y : BitVec 64) : carryEq x y (x + y) := by
  unfold carryEq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases i with
  | zero =>
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shl1_bit_zero, BitVec.getLsbD_zero]
    rw [BitVec.getLsbD_add (by decide), BitVec.carry_zero]
    cases x.getLsbD 0 <;> cases y.getLsbD 0 <;> rfl
  | succ i =>
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shl1_bit_succ _ _ hi,
      BitVec.getLsbD_zero]
    rw [BitVec.getLsbD_add hi, BitVec.getLsbD_add (by omega : i < 64), BitVec.carry_succ]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases BitVec.carry i x y false <;>
      cases x.getLsbD (i + 1) <;> cases y.getLsbD (i + 1) <;> rfl

theorem add_carry_complete {x y s c : BitVec 64}
    (h : x.toNat + y.toNat = s.toNat + 2 ^ 64 * c.toNat) (hc : c.toNat ≤ 1) :
    carryEq x y s ∧ carryOutEq x y s c := by
  have hx := x.isLt
  have hy := y.isLt
  have hsl := s.isLt
  have hs : s = x + y := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add]
    omega
  subst hs
  have hc0 : c.getLsbD 0 = BitVec.carry (63 + 1) x y false := by
    show c.toNat.testBit 0 = _
    rw [Nat.testBit_zero]
    by_cases hov : 2 ^ 64 ≤ x.toNat + y.toNat
    · rw [carry64_true hov]
      exact decide_eq_true (by omega)
    · rw [carry64_false (by omega)]
      exact decide_eq_false (by omega)
  have hcs : ∀ i, i < 63 → c.getLsbD (i + 1) = false := by
    intro i hi
    rcases (by omega : c.toNat = 0 ∨ c.toNat = 1) with h0 | h1
    · have e : c = 0#64 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
      rw [e]
      exact BitVec.getLsbD_zero
    · have e : c = 1#64 := BitVec.eq_of_toNat_eq (by rw [h1]; rfl)
      rw [e]
      exact one_bit_succ i hi
  refine ⟨carryEq_add x y, ?_⟩
  unfold carryOutEq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases i with
  | zero =>
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shr63_bit_zero, BitVec.getLsbD_zero]
    rw [hc0, BitVec.carry_succ, BitVec.getLsbD_add (by decide)]
    cases x.getLsbD 63 <;> cases y.getLsbD 63 <;> cases BitVec.carry 63 x y false <;> rfl
  | succ i =>
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shr63_bit_succ, BitVec.getLsbD_zero]
    rw [hcs i (by omega)]
    rfl

/-! ## A 128-bit `(lo, hi)` accumulator -/

/-- Four rows adding the word `amt` to the accumulator `(lo, hi)`, giving `(lo', hi')`, with the
carry out of the low word in `c`. -/
def acc128AddRows (lo amt lo' c hi hi' : Nat) : List SlabAndRow :=
  [addCarryRow lo amt lo', carryOutRow lo amt lo' c] ++ addNoOverflowRows hi c hi'

/-- The integer meaning of `acc128AddRows`. -/
def Acc128Add (w : Nat → BitVec 64) (lo amt lo' c hi hi' : Nat) : Prop :=
  (w lo).toNat + (w amt).toNat = (w lo').toNat + 2 ^ 64 * (w c).toNat ∧ (w c).toNat ≤ 1 ∧
    (w hi).toNat + (w c).toNat = (w hi').toNat

theorem acc128AddRows_sat_iff (w : Nat → BitVec 64) (lo amt lo' c hi hi' : Nat) :
    (∀ r ∈ acc128AddRows lo amt lo' c hi hi', r.Sat w) ↔ Acc128Add w lo amt lo' c hi hi' := by
  unfold acc128AddRows Acc128Add
  rw [forall_mem_append', forall_mem_cons', forall_mem_singleton', addCarryRow_sat_iff,
    carryOutRow_sat_iff, addNoOverflowRows_sat_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨ha, hb⟩ := add_carry_sound h1 h2
    exact ⟨ha, hb, h3⟩
  · rintro ⟨ha, hb, h3⟩
    exact ⟨add_carry_complete ha hb, h3⟩

/-- The accumulator value `lo + 2^64 * hi` grows by exactly `amt`: nothing wraps. -/
theorem acc128Add_value {w : Nat → BitVec 64} {lo amt lo' c hi hi' : Nat}
    (h : Acc128Add w lo amt lo' c hi hi') :
    (w lo').toNat + 2 ^ 64 * (w hi').toNat =
      (w lo).toNat + 2 ^ 64 * (w hi).toNat + (w amt).toNat := by
  unfold Acc128Add at h
  obtain ⟨h1, _, h3⟩ := h
  omega

theorem eqLin_bounded {n : Nat} {l r : SlabLin} (hl : l.Bounded n) (hr : r.Bounded n) :
    (SlabAndRow.eqLin l r).Bounded n :=
  ⟨bounded_zero n, bounded_zero n, bounded_xor hl hr⟩

theorem carryOutRow_bounded {a b sum c n : Nat} (ha : a < n) (hb : b < n) (hs : sum < n)
    (hc : c < n) : (carryOutRow a b sum c).Bounded n := by
  have ra : (sr63 a).Bounded n := bounded_shift ha _
  have rb : (sr63 b).Bounded n := bounded_shift hb _
  have rs : (sr63 sum).Bounded n := bounded_shift hs _
  exact ⟨bounded_xor rb rs, bounded_xor ra rs,
    bounded_xor (bounded_xor (bounded_xor ra rb) rs) (bounded_word hc)⟩

theorem acc128AddRows_bounded {lo amt lo' c hi hi' n : Nat} (h1 : lo < n) (h2 : amt < n)
    (h3 : lo' < n) (h4 : c < n) (h5 : hi < n) (h6 : hi' < n) :
    ∀ r ∈ acc128AddRows lo amt lo' c hi hi', r.Bounded n := by
  unfold acc128AddRows
  rw [forall_mem_append', forall_mem_cons', forall_mem_singleton']
  exact ⟨⟨addNoOverflowRows_bounded h1 h2 h3 _ (List.Mem.head _),
      carryOutRow_bounded h1 h2 h3 h4⟩,
    addNoOverflowRows_bounded h5 h4 h6⟩

/-! ## Receipts and the chain they extend -/

/-- One conservation receipt of an object transition or settlement. -/
structure BushelReceipt where
  /-- Commitment to the object's state before the transition. -/
  prevCommit : BitVec 64
  /-- Commitment to the object's state after the transition. -/
  postCommit : BitVec 64
  /-- Nullifier of the consumed state. -/
  nullifier : BitVec 64
  assetId : BitVec 64
  /-- Value the transition takes in. -/
  amtIn : BitVec 64
  /-- Value the transition pays out. -/
  amtOut : BitVec 64
  /-- Last era at which the receipt may be ordered. -/
  era : BitVec 64
  deriving DecidableEq, Repr

/-- The seven words of a receipt, in digest order. -/
def BushelReceipt.words (r : BushelReceipt) : List (BitVec 64) :=
  [r.prevCommit, r.postCommit, r.nullifier, r.assetId, r.amtIn, r.amtOut, r.era]

/-- State of a receipt chain: its rolling digest and the last nullifier absorbed. -/
structure ReceiptChainState where
  root : List (BitVec 64)
  lastNullifier : BitVec 64
  deriving DecidableEq, Repr

/-- `"sheetpan-rcpt-v1"`. -/
def receiptTag : List UInt8 :=
  [0x73, 0x68, 0x65, 0x65, 0x74, 0x70, 0x61, 0x6E, 0x2D, 0x72, 0x63, 0x70, 0x74, 0x2D, 0x76, 0x31]

def receiptDomain : UInt8 := 0x1F

/-- The 104 bytes hashed for one receipt: the tag, the previous digest and the receipt. -/
def receiptPreimage (root : List (BitVec 64)) (r : BushelReceipt) : List UInt8 :=
  receiptTag ++ (root ++ r.words).flatMap le8

/-- The next digest: the first 32 bytes of one-block `TurboSHAKE256` of the preimage. -/
def chainDigest (root : List (BitVec 64)) (r : BushelReceipt) : List (BitVec 64) :=
  [turboShakeOut (receiptPreimage root r) receiptDomain 0,
    turboShakeOut (receiptPreimage root r) receiptDomain 1,
    turboShakeOut (receiptPreimage root r) receiptDomain 2,
    turboShakeOut (receiptPreimage root r) receiptDomain 3]

/-- Extend the chain by one receipt. -/
def chainAbsorb (st : ReceiptChainState) (r : BushelReceipt) : ReceiptChainState :=
  ⟨chainDigest st.root r, r.nullifier⟩

/-- The per-receipt checks against the chain state the receipt extends. -/
def ReceiptOk (asset anchorEra : BitVec 64) (st : ReceiptChainState) (r : BushelReceipt) : Prop :=
  r.prevCommit ≠ 0#64 ∧ st.lastNullifier.toNat < r.nullifier.toNat ∧ r.assetId = asset ∧
    anchorEra.toNat ≤ r.era.toNat

/-- Every receipt of the batch passes `ReceiptOk` against the chain as it stands when the
receipt is absorbed. -/
def ReceiptBatchOk (asset anchorEra : BitVec 64) :
    ReceiptChainState → List BushelReceipt → Prop
  | _, [] => True
  | st, r :: rs => ReceiptOk asset anchorEra st r ∧ ReceiptBatchOk asset anchorEra (chainAbsorb st r) rs

def receiptSumIn : List BushelReceipt → Nat
  | [] => 0
  | r :: rs => r.amtIn.toNat + receiptSumIn rs

def receiptSumOut : List BushelReceipt → Nat
  | [] => 0
  | r :: rs => r.amtOut.toNat + receiptSumOut rs

/-- **The receipt step relation.** The batch `rs` is valid from `prev`, absorbing it gives
`post`, and over the integers the value taken in equals the value paid out plus the burned
`fee`. -/
def ReceiptStepOk (asset anchorEra fee : BitVec 64) (prev post : ReceiptChainState)
    (rs : List BushelReceipt) : Prop :=
  ReceiptBatchOk asset anchorEra prev rs ∧ rs.foldl chainAbsorb prev = post ∧
    receiptSumIn rs = receiptSumOut rs + fee.toNat

theorem receiptBatchOk_snoc (asset anchorEra : BitVec 64) :
    ∀ (rs : List BushelReceipt) (st : ReceiptChainState) (r : BushelReceipt),
      ReceiptBatchOk asset anchorEra st (rs ++ [r]) ↔
        ReceiptBatchOk asset anchorEra st rs ∧
          ReceiptOk asset anchorEra (rs.foldl chainAbsorb st) r
  | [], st, r => by
    show ReceiptOk asset anchorEra st r ∧ True ↔ True ∧ ReceiptOk asset anchorEra st r
    constructor
    · intro h
      exact ⟨trivial, h.1⟩
    · intro h
      exact ⟨h.2, trivial⟩
  | x :: rs, st, r => by
    show ReceiptOk asset anchorEra st x ∧
        ReceiptBatchOk asset anchorEra (chainAbsorb st x) (rs ++ [r]) ↔
      (ReceiptOk asset anchorEra st x ∧ ReceiptBatchOk asset anchorEra (chainAbsorb st x) rs) ∧
        ReceiptOk asset anchorEra (rs.foldl chainAbsorb (chainAbsorb st x)) r
    rw [receiptBatchOk_snoc asset anchorEra rs (chainAbsorb st x) r]
    constructor
    · rintro ⟨a, b, c⟩
      exact ⟨⟨a, b⟩, c⟩
    · rintro ⟨⟨a, b⟩, c⟩
      exact ⟨a, b, c⟩

theorem receiptSumIn_snoc :
    ∀ (rs : List BushelReceipt) (r : BushelReceipt),
      receiptSumIn (rs ++ [r]) = receiptSumIn rs + r.amtIn.toNat
  | [], r => by
    show r.amtIn.toNat + 0 = 0 + r.amtIn.toNat
    omega
  | x :: rs, r => by
    show x.amtIn.toNat + receiptSumIn (rs ++ [r]) =
      x.amtIn.toNat + receiptSumIn rs + r.amtIn.toNat
    rw [receiptSumIn_snoc rs r]
    omega

theorem receiptSumOut_snoc :
    ∀ (rs : List BushelReceipt) (r : BushelReceipt),
      receiptSumOut (rs ++ [r]) = receiptSumOut rs + r.amtOut.toNat
  | [], r => by
    show r.amtOut.toNat + 0 = 0 + r.amtOut.toNat
    omega
  | x :: rs, r => by
    show x.amtOut.toNat + receiptSumOut (rs ++ [r]) =
      x.amtOut.toNat + receiptSumOut rs + r.amtOut.toNat
    rw [receiptSumOut_snoc rs r]
    omega

/-! ## The circuit -/

/-- The words hashed for receipt `k`: the digest of block `k`, then the receipt in block `k + 1`. -/
def msgWords (k : Nat) : List Nat :=
  [343 * k + 317, 343 * k + 318, 343 * k + 319, 343 * k + 320,
    343 * (k + 1), 343 * (k + 1) + 1, 343 * (k + 1) + 2, 343 * (k + 1) + 3, 343 * (k + 1) + 4,
    343 * (k + 1) + 5, 343 * (k + 1) + 6]

/-- Rows pinning the constant `1` and the four zero accumulator words of block `0`. -/
def headerRows : List SlabAndRow :=
  [SlabAndRow.eqLin (SlabLin.word 7) (SlabLin.const 1#64),
    SlabAndRow.eqLin (SlabLin.word 11) (SlabLin.const 0#64),
    SlabAndRow.eqLin (SlabLin.word 13) (SlabLin.const 0#64),
    SlabAndRow.eqLin (SlabLin.word 14) (SlabLin.const 0#64),
    SlabAndRow.eqLin (SlabLin.word 16) (SlabLin.const 0#64)]

/-- The 343 rows of receipt `k`. -/
def receiptRows (k : Nat) : List SlabAndRow :=
  [SlabAndRow.eqLin (SlabLin.word (343 * (k + 1) + 3)) (SlabLin.word 3)] ++
    (addNoOverflowRows 7 (343 * (k + 1) + 7) (343 * (k + 1)) ++
      (addNoOverflowRows (343 * k + 2) 7 (343 * (k + 1) + 8) ++
        (addNoOverflowRows (343 * (k + 1) + 8) (343 * (k + 1) + 9) (343 * (k + 1) + 2) ++
          (addNoOverflowRows 6 (343 * (k + 1) + 10) (343 * (k + 1) + 6) ++
            (acc128AddRows (343 * k + 11) (343 * (k + 1) + 4) (343 * (k + 1) + 11)
                (343 * (k + 1) + 12) (343 * k + 13) (343 * (k + 1) + 13) ++
              (acc128AddRows (343 * k + 14) (343 * (k + 1) + 5) (343 * (k + 1) + 14)
                  (343 * (k + 1) + 15) (343 * k + 16) (343 * (k + 1) + 16) ++
                emitTurboShake12Commit (343 * (k + 1) + 17) receiptTag (msgWords k)
                  receiptDomain))))))

/-- The closing rows: `amtOut` total plus `fee` is the `amtIn` total. -/
def closeRows (n : Nat) : List SlabAndRow :=
  acc128AddRows (343 * n + 14) 4 (343 * n + 11) 12 (343 * n + 16) (343 * n + 13)

/-- The thirteen public words: previous digest and nullifier, next digest and nullifier, asset,
anchor era, fee. -/
def pubWords (n : Nat) : List Nat :=
  [317, 318, 319, 320, 2, 343 * n + 317, 343 * n + 318, 343 * n + 319, 343 * n + 320,
    343 * n + 2, 3, 6, 4]

/-- **The receipt-batch step circuit** for `numReceipts` receipts. -/
def sheetpanReceiptBatchCircuit (numReceipts : Nat) : SlabCircuit where
  numWords := 343 * (numReceipts + 1)
  pubIoWords := pubWords numReceipts
  andRows := headerRows ++ ((List.range numReceipts).flatMap receiptRows ++ closeRows numReceipts)

/-! ## What the rows mean on a trace -/

/-- The trace condition of the commitment gadget (`turboShake12Commit_sat_iff`). -/
def CommitTrace (base : Nat) (pfx : List UInt8) (msg : List Nat) (domain : UInt8)
    (w : Nat → BitVec 64) : Prop :=
  (∀ j, j < 25 →
    w (base + j) = limbOfBytes (padBlockByte (pfx ++ (msg.map w).flatMap le8) domain) j) ∧
  (∀ k, k < 12 → ∀ i, i < 25 →
    w (base + 25 * (k + 1) + i) = keccakRoundBV (rc12 k) (fun j => w (base + 25 * k + j)) i) ∧
  w (base + 325) = w (base + 306) &&& 0xFFFF#64

theorem commit_sat_iff (base : Nat) (pfx : List UInt8) (msg : List Nat) (domain : UInt8)
    (w : Nat → BitVec 64) :
    (∀ r ∈ emitTurboShake12Commit base pfx msg domain, r.Sat w) ↔
      CommitTrace base pfx msg domain w :=
  turboShake12Commit_sat_iff base pfx msg domain w

/-- Limb `i` of the last state of a commitment trace is limb `i` of the hash output. -/
theorem commitTrace_out {base : Nat} {pfx : List UInt8} {msg : List Nat} {domain : UInt8}
    {w : Nat → BitVec 64} (h : CommitTrace base pfx msg domain w) (i : Nat) (hi : i < 25)
    (m : Nat) (hm : m = base + 25 * 12 + i) :
    w m = turboShakeOut (pfx ++ (msg.map w).flatMap le8) domain i := by
  unfold CommitTrace at h
  obtain ⟨h0, hr, _⟩ := h
  have h3 := rounds_of_rel base w hr 12 (Nat.le_refl _) i hi
  rw [hm, h3]
  exact keccakRounds_congr h0 12 _ hi

def HeaderTrace (w : Nat → BitVec 64) : Prop :=
  w 7 = 1#64 ∧ w 11 = 0#64 ∧ w 13 = 0#64 ∧ w 14 = 0#64 ∧ w 16 = 0#64

theorem headerRows_sat_iff (w : Nat → BitVec 64) :
    (∀ r ∈ headerRows, r.Sat w) ↔ HeaderTrace w := by
  unfold headerRows HeaderTrace
  rw [forall_mem_cons', forall_mem_cons', forall_mem_cons', forall_mem_cons',
    forall_mem_singleton']
  simp only [eqLin_sat_iff, eval_word, eval_const]

/-- What the rows of receipt `k` say about the trace. -/
def ReceiptTrace (w : Nat → BitVec 64) (k : Nat) : Prop :=
  w (343 * (k + 1) + 3) = w 3 ∧
  (w 7).toNat + (w (343 * (k + 1) + 7)).toNat = (w (343 * (k + 1))).toNat ∧
  (w (343 * k + 2)).toNat + (w 7).toNat = (w (343 * (k + 1) + 8)).toNat ∧
  (w (343 * (k + 1) + 8)).toNat + (w (343 * (k + 1) + 9)).toNat =
    (w (343 * (k + 1) + 2)).toNat ∧
  (w 6).toNat + (w (343 * (k + 1) + 10)).toNat = (w (343 * (k + 1) + 6)).toNat ∧
  Acc128Add w (343 * k + 11) (343 * (k + 1) + 4) (343 * (k + 1) + 11) (343 * (k + 1) + 12)
    (343 * k + 13) (343 * (k + 1) + 13) ∧
  Acc128Add w (343 * k + 14) (343 * (k + 1) + 5) (343 * (k + 1) + 14) (343 * (k + 1) + 15)
    (343 * k + 16) (343 * (k + 1) + 16) ∧
  CommitTrace (343 * (k + 1) + 17) receiptTag (msgWords k) receiptDomain w

theorem receiptRows_sat_iff (w : Nat → BitVec 64) (k : Nat) :
    (∀ r ∈ receiptRows k, r.Sat w) ↔ ReceiptTrace w k := by
  unfold receiptRows ReceiptTrace
  rw [forall_mem_append', forall_mem_append', forall_mem_append', forall_mem_append',
    forall_mem_append', forall_mem_append', forall_mem_append', forall_mem_singleton']
  simp only [eqLin_sat_iff, eval_word, addNoOverflowRows_sat_iff, acc128AddRows_sat_iff,
    commit_sat_iff]

theorem forall_mem_flatMap_range {β : Type} {p : β → Prop} (f : Nat → List β) (n : Nat) :
    (∀ x ∈ (List.range n).flatMap f, p x) ↔ ∀ k, k < n → ∀ x ∈ f k, p x := by
  constructor
  · intro h k hk x hx
    exact h x (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, hx⟩)
  · intro h x hx
    obtain ⟨k, hk, hx⟩ := List.mem_flatMap.1 hx
    exact h k (List.mem_range.1 hk) x hx

/-- What all the rows say about the trace. -/
def BatchTrace (n : Nat) (w : Nat → BitVec 64) : Prop :=
  HeaderTrace w ∧ (∀ k, k < n → ReceiptTrace w k) ∧
    Acc128Add w (343 * n + 14) 4 (343 * n + 11) 12 (343 * n + 16) (343 * n + 13)

/-- **The circuit holds exactly on a trace meeting `BatchTrace` whose thirteen statement words
are the public statement.** -/
theorem sheetpanReceiptBatchCircuit_sat_iff (n : Nat) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) :
    (sheetpanReceiptBatchCircuit n).Sat pubIo w ↔
      pubIo = (pubWords n).map w ∧ BatchTrace n w := by
  rw [sat_iff_pubIo]
  unfold BatchTrace
  show (pubIo = (pubWords n).map w ∧
      (∀ r ∈ headerRows ++ ((List.range n).flatMap receiptRows ++ closeRows n), r.Sat w) ∧
      (∀ r ∈ ([] : List SlabMul64Row), r.Sat w) ∧
      (∀ rd ∈ ([] : List ShoutReadRow), rd.Sat [] w)) ↔ _
  rw [forall_mem_append', forall_mem_append', headerRows_sat_iff, forall_mem_flatMap_range]
  unfold closeRows
  rw [acc128AddRows_sat_iff]
  constructor
  · rintro ⟨hio, ⟨hh, hr, hc⟩, _, _⟩
    exact ⟨hio, hh, fun k hk => (receiptRows_sat_iff w k).1 (hr k hk), hc⟩
  · rintro ⟨hio, hh, hr, hc⟩
    refine ⟨hio, ⟨hh, fun k hk => (receiptRows_sat_iff w k).2 (hr k hk), hc⟩, ?_, ?_⟩
    · intro r hr'
      cases hr'
    · intro rd hrd
      cases hrd

/-! ## Reading the receipts off a trace -/

/-- Receipt `k` of a trace (block `k + 1`). -/
def receiptAt (w : Nat → BitVec 64) (k : Nat) : BushelReceipt :=
  ⟨w (343 * (k + 1)), w (343 * (k + 1) + 1), w (343 * (k + 1) + 2), w (343 * (k + 1) + 3),
    w (343 * (k + 1) + 4), w (343 * (k + 1) + 5), w (343 * (k + 1) + 6)⟩

/-- The chain state after `k` receipts (block `k`). -/
def receiptStateAt (w : Nat → BitVec 64) (k : Nat) : ReceiptChainState :=
  ⟨[w (343 * k + 317), w (343 * k + 318), w (343 * k + 319), w (343 * k + 320)], w (343 * k + 2)⟩

/-- The first `k` receipts of a trace. -/
def receiptsUpTo (w : Nat → BitVec 64) : Nat → List BushelReceipt
  | 0 => []
  | k + 1 => receiptsUpTo w k ++ [receiptAt w k]

theorem receiptsUpTo_length (w : Nat → BitVec 64) : ∀ k, (receiptsUpTo w k).length = k
  | 0 => rfl
  | k + 1 => by
    show (receiptsUpTo w k ++ [receiptAt w k]).length = k + 1
    rw [List.length_append, receiptsUpTo_length w k]
    rfl

/-- The `amtIn` accumulator after `k` receipts. -/
def accIn (w : Nat → BitVec 64) (k : Nat) : Nat :=
  (w (343 * k + 11)).toNat + 2 ^ 64 * (w (343 * k + 13)).toNat

/-- The `amtOut` accumulator after `k` receipts. -/
def accOut (w : Nat → BitVec 64) (k : Nat) : Nat :=
  (w (343 * k + 14)).toNat + 2 ^ 64 * (w (343 * k + 16)).toNat

theorem list4_ext {α : Type} {a b c d a' b' c' d' : α} (h0 : a = a') (h1 : b = b')
    (h2 : c = c') (h3 : d = d') : [a, b, c, d] = [a', b', c', d'] := by
  subst h0 h1 h2 h3
  rfl

theorem chainState_ext {r r' : List (BitVec 64)} {x x' : BitVec 64} (hr : r = r')
    (hx : x = x') : ReceiptChainState.mk r x = ReceiptChainState.mk r' x' := by
  subst hr hx
  rfl

/-- One receipt's rows give its checks, the next chain state and both accumulator steps. -/
theorem receiptTrace_step (w : Nat → BitVec 64) (k : Nat) (h7 : w 7 = 1#64)
    (h : ReceiptTrace w k) :
    ReceiptOk (w 3) (w 6) (receiptStateAt w k) (receiptAt w k) ∧
      chainAbsorb (receiptStateAt w k) (receiptAt w k) = receiptStateAt w (k + 1) ∧
      accIn w (k + 1) = accIn w k + (receiptAt w k).amtIn.toNat ∧
      accOut w (k + 1) = accOut w k + (receiptAt w k).amtOut.toNat := by
  unfold ReceiptTrace at h
  obtain ⟨hasset, hpc, hns, hnl, hera, hin, hout, hcommit⟩ := h
  have h1 : (w 7).toNat = 1 := by
    rw [h7]
    rfl
  refine ⟨⟨?_, ?_, hasset, ?_⟩, ?_, ?_, ?_⟩
  · show w (343 * (k + 1)) ≠ 0#64
    intro h0
    have hz : (w (343 * (k + 1))).toNat = 0 := by
      rw [h0]
      rfl
    omega
  · show (w (343 * k + 2)).toNat < (w (343 * (k + 1) + 2)).toNat
    omega
  · show (w 6).toNat ≤ (w (343 * (k + 1) + 6)).toNat
    omega
  · have e0 := commitTrace_out hcommit 0 (by decide) (343 * (k + 1) + 317) (by omega)
    have e1 := commitTrace_out hcommit 1 (by decide) (343 * (k + 1) + 318) (by omega)
    have e2 := commitTrace_out hcommit 2 (by decide) (343 * (k + 1) + 319) (by omega)
    have e3 := commitTrace_out hcommit 3 (by decide) (343 * (k + 1) + 320) (by omega)
    exact chainState_ext (list4_ext e0.symm e1.symm e2.symm e3.symm) rfl
  · have hv := acc128Add_value hin
    unfold accIn
    exact hv
  · have hv := acc128Add_value hout
    unfold accOut
    exact hv

/-- The invariant carried along the receipts of a trace. -/
theorem batchTrace_inv (n : Nat) (w : Nat → BitVec 64) (h7 : w 7 = 1#64) (h11 : w 11 = 0#64)
    (h13 : w 13 = 0#64) (h14 : w 14 = 0#64) (h16 : w 16 = 0#64)
    (hr : ∀ k, k < n → ReceiptTrace w k) :
    ∀ k, k ≤ n →
      ReceiptBatchOk (w 3) (w 6) (receiptStateAt w 0) (receiptsUpTo w k) ∧
        (receiptsUpTo w k).foldl chainAbsorb (receiptStateAt w 0) = receiptStateAt w k ∧
        accIn w k = receiptSumIn (receiptsUpTo w k) ∧
        accOut w k = receiptSumOut (receiptsUpTo w k)
  | 0, _ => by
    refine ⟨trivial, rfl, ?_, ?_⟩
    · show (w 11).toNat + 2 ^ 64 * (w 13).toNat = 0
      rw [h11, h13]
      rfl
    · show (w 14).toNat + 2 ^ 64 * (w 16).toNat = 0
      rw [h14, h16]
      rfl
  | k + 1, hk => by
    obtain ⟨hb, hf, hi, ho⟩ := batchTrace_inv n w h7 h11 h13 h14 h16 hr k (by omega)
    obtain ⟨hok, habs, hai, hao⟩ := receiptTrace_step w k h7 (hr k (by omega))
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ReceiptBatchOk (w 3) (w 6) (receiptStateAt w 0) (receiptsUpTo w k ++ [receiptAt w k])
      rw [receiptBatchOk_snoc, hf]
      exact ⟨hb, hok⟩
    · show (receiptsUpTo w k ++ [receiptAt w k]).foldl chainAbsorb (receiptStateAt w 0) =
        receiptStateAt w (k + 1)
      rw [List.foldl_append, hf]
      exact habs
    · show accIn w (k + 1) = receiptSumIn (receiptsUpTo w k ++ [receiptAt w k])
      rw [receiptSumIn_snoc, ← hi]
      exact hai
    · show accOut w (k + 1) = receiptSumOut (receiptsUpTo w k ++ [receiptAt w k])
      rw [receiptSumOut_snoc, ← ho]
      exact hao

/-- The thirteen public words of a step. -/
def stmtWords (prev post : ReceiptChainState) (asset anchorEra fee : BitVec 64) :
    List (BitVec 64) :=
  prev.root ++ [prev.lastNullifier] ++ post.root ++ [post.lastNullifier] ++ [asset, anchorEra, fee]

/-- **Soundness of the receipt-batch step circuit.** A satisfying trace carries `n` receipts
that form a valid, deadline-respecting, value-conserving batch from the public previous chain
state to the public next chain state. -/
theorem sheetpanReceiptBatchCircuit_sound (n : Nat) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (h : (sheetpanReceiptBatchCircuit n).Sat pubIo w) :
    pubIo = stmtWords (receiptStateAt w 0) (receiptStateAt w n) (w 3) (w 6) (w 4) ∧
      (receiptsUpTo w n).length = n ∧
      ReceiptStepOk (w 3) (w 6) (w 4) (receiptStateAt w 0) (receiptStateAt w n)
        (receiptsUpTo w n) := by
  obtain ⟨hio, htrace⟩ := (sheetpanReceiptBatchCircuit_sat_iff n pubIo w).1 h
  unfold BatchTrace at htrace
  obtain ⟨hh, hr, hc⟩ := htrace
  unfold HeaderTrace at hh
  obtain ⟨h7, h11, h13, h14, h16⟩ := hh
  obtain ⟨hb, hf, hi, ho⟩ := batchTrace_inv n w h7 h11 h13 h14 h16 hr n (Nat.le_refl n)
  refine ⟨?_, receiptsUpTo_length w n, hb, hf, ?_⟩
  · rw [hio]
    rfl
  · rw [← hi, ← ho]
    have hv := acc128Add_value hc
    unfold accIn accOut
    omega

/-- The public statement and step relation alone, with the trace hidden. -/
theorem sheetpanReceiptBatchCircuit_sound_exists (n : Nat) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (h : (sheetpanReceiptBatchCircuit n).Sat pubIo w) :
    ∃ (prev post : ReceiptChainState) (asset anchorEra fee : BitVec 64)
      (rs : List BushelReceipt),
      pubIo = stmtWords prev post asset anchorEra fee ∧ rs.length = n ∧
        ReceiptStepOk asset anchorEra fee prev post rs :=
  ⟨_, _, _, _, _, _, sheetpanReceiptBatchCircuit_sound n pubIo w h⟩

/-! ## Well-formedness -/

theorem headerRows_bounded {n : Nat} (h : 17 ≤ n) : ∀ r ∈ headerRows, r.Bounded n := by
  unfold headerRows
  rw [forall_mem_cons', forall_mem_cons', forall_mem_cons', forall_mem_cons',
    forall_mem_singleton']
  exact ⟨eqLin_bounded (bounded_word (by omega)) (bounded_const _ _),
    eqLin_bounded (bounded_word (by omega)) (bounded_const _ _),
    eqLin_bounded (bounded_word (by omega)) (bounded_const _ _),
    eqLin_bounded (bounded_word (by omega)) (bounded_const _ _),
    eqLin_bounded (bounded_word (by omega)) (bounded_const _ _)⟩

theorem receiptRows_bounded {k n : Nat} (hk : k < n) :
    ∀ r ∈ receiptRows k, r.Bounded (343 * (n + 1)) := by
  unfold receiptRows
  rw [forall_mem_append', forall_mem_append', forall_mem_append', forall_mem_append',
    forall_mem_append', forall_mem_append', forall_mem_append', forall_mem_singleton']
  refine ⟨eqLin_bounded (bounded_word (by omega)) (bounded_word (by omega)),
    addNoOverflowRows_bounded (by omega) (by omega) (by omega),
    addNoOverflowRows_bounded (by omega) (by omega) (by omega),
    addNoOverflowRows_bounded (by omega) (by omega) (by omega),
    addNoOverflowRows_bounded (by omega) (by omega) (by omega),
    acc128AddRows_bounded (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    acc128AddRows_bounded (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    emitTurboShake12Commit_bounded (by omega) ?_⟩
  intro i hi
  simp [msgWords] at hi
  omega

theorem sheetpanReceiptBatchCircuit_wf (n : Nat) : (sheetpanReceiptBatchCircuit n).WF := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro idx hidx
    show idx < 343 * (n + 1)
    have hidx' : idx ∈ pubWords n := hidx
    simp [pubWords] at hidx'
    omega
  · show ∀ r ∈ headerRows ++ ((List.range n).flatMap receiptRows ++ closeRows n),
      r.Bounded (343 * (n + 1))
    rw [forall_mem_append', forall_mem_append', forall_mem_flatMap_range]
    refine ⟨headerRows_bounded (by omega), fun k hk => receiptRows_bounded hk, ?_⟩
    unfold closeRows
    exact acc128AddRows_bounded (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro r hr
    cases hr
  · intro t ht
    cases ht
  · intro rd hrd
    cases hrd

/-! ## The empty batch is satisfiable -/

/-- The trace of the empty batch from the all-zero chain state: every word `0` but the
constant `1`. -/
def emptyBatchWitness : Nat → BitVec 64 := fun i => if i = 7 then 1#64 else 0#64

theorem emptyBatch_sat :
    (sheetpanReceiptBatchCircuit 0).Sat ((pubWords 0).map emptyBatchWitness) emptyBatchWitness := by
  rw [sheetpanReceiptBatchCircuit_sat_iff]
  unfold BatchTrace HeaderTrace Acc128Add
  refine ⟨rfl, ?_, ?_, ?_⟩
  · decide
  · intro k hk
    exact absurd hk (Nat.not_lt_zero k)
  · decide

/-! ## Pinned descriptor -/

/-- Receipts per step in the pinned descriptor. -/
def pinnedBatchSize : Nat := 4

/-- The pinned step circuit, by file name. -/
def slbcArtifacts : List (String × ByteArray) :=
  [("sheetpan_bushel_receipt_step.slbc",
    encodeSlabCircuitSlbc (sheetpanReceiptBatchCircuit pinnedBatchSize))]

end Dsig.Spine.SheetpanReceiptSlabEmit
