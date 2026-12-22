-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Keccak.Keccak256Slab
import PanZk.Pool.PoolSpendSlabEmit
import Dsig.Tooth

/-!
# A withdrawal screen: a small integer network, and the circuit of its verdict

A `Model` reads a withdrawal (recipient, amount, vault balance, whether the recipient is new) as binary features:

* `drain`: the amount is at least `k / 10` of the balance, for some multipliers `k`;
* `sizes`: the amount is at least some thresholds;
* whether the recipient is new;
* some bits of a multiplicative hash of the recipient (feature hashing: the recipient selects weights without a list).

Amounts are quantized to units of `2^40` wei. One layer of `max(0, w · x + b)` units and one linear output give
the `logit`; the verdict is `suspicious` when it is positive. All weights are integers.

`screenCircuit m` has the weights of `m` as constants, so its verifying key commits to them. Its public words are the
claim's digest (which no row reads: the proof is bound to it), the withdrawal and the verdict. The circuit hashes
nothing: the contract that asks for the proof opens the digest itself, for a Keccak permutation costs it 100 gas and
the circuit 600 rows. Every private word and the verdict is defined by one row from earlier words, so a prover
computes the trace by running the rows in order. `screen_sound`: a satisfied circuit's verdict is the model's.
-/

namespace PanZk.Zkvm.WithdrawalScreen
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Keccak.Keccak256Slab (andRow_sat_iff)
set_option autoImplicit false

/-! ## The model -/

/-- A multiplier as the sum of `± 2^s`; `true` is minus. -/
abbrev Digits := List (Bool × Fin 32)

def Digits.value : Digits → Int
  | [] => 0
  | (n, s) :: l => (if n then -(2 ^ s.val : Int) else 2 ^ s.val) + Digits.value l

structure Model where
  /-- Multipliers `k`: the feature is `k · balance ≤ 10 · amount`. -/
  drain : List (List (Fin 4))
  /-- Thresholds in units of `2^40` wei. -/
  sizes : List Nat
  /-- The hash multiplies by `1 + ∑ 2^s`. -/
  hashMul : List (Fin 63)
  /-- Which bits of the hash are features. -/
  hashBits : List (Fin 64)
  /-- Weights (one for each feature, in order) and bias of each unit. -/
  hidden : List (List Int × Int)
  /-- The output's weight for each unit. -/
  out : List Digits
  bias : Int
  deriving Repr

/-- A withdrawal as public words. -/
structure Withdrawal where
  /-- The last 24 bytes of the address word, as three little-endian words. -/
  r0 : BitVec 64
  r1 : BitVec 64
  r2 : BitVec 64
  /-- Units of `2^40` wei. -/
  amount : BitVec 64
  balance : BitVec 64
  /-- All ones for a recipient not seen before, else zero. -/
  isNew : BitVec 64
  deriving DecidableEq, Repr

def Withdrawal.words (x : Withdrawal) : List (BitVec 64) := [x.r0, x.r1, x.r2, x.amount, x.balance, x.isNew]

def tenths (ks : List (Fin 4)) : Nat := (ks.map fun s => 2 ^ s.val).sum

def hashFrom (x : BitVec 64) : List (Fin 63) → BitVec 64 → BitVec 64
  | [], acc => acc
  | s :: l, acc => hashFrom x l (acc + x <<< s.val)

/-- The recipient's words folded and multiplied. -/
def recipientHash (m : Model) (x : Withdrawal) : BitVec 64 :=
  let y := x.r0 ^^^ x.r1 ^^^ x.r2
  hashFrom y m.hashMul y

def features (m : Model) (x : Withdrawal) : List Bool :=
  (m.drain.map fun ks => decide (x.balance.toNat * tenths ks ≤ x.amount.toNat * 10)) ++
  (m.sizes.map fun t => decide (t ≤ x.amount.toNat)) ++ [x.isNew.getLsbD 63] ++
  (m.hashBits.map fun b => (recipientHash m x).getLsbD b.val)

def dot : List Int → List Bool → Int
  | w :: ws, b :: bs => (if b then w else 0) + dot ws bs
  | _, _ => 0

/-- The hidden layer. -/
def units (m : Model) (x : Withdrawal) : List Int := m.hidden.map fun u => max 0 (dot u.1 (features m x) + u.2)

def outDot : List Digits → List Int → Int
  | d :: ds, h :: hs => d.value * h + outDot ds hs
  | _, _ => 0

def logit (m : Model) (x : Withdrawal) : Int := outDot m.out (units m x) + m.bias

def numbered {α : Type} (f : α → List Int) (l : List α) : List Int := (l.length : Int) :: l.flatMap f

/-- Every number of the model, each list behind its length: what a commitment to the weights hashes. -/
def Model.numbers (m : Model) : List Int :=
  numbered (numbered fun s : Fin 4 => [(s.val : Int)]) m.drain ++ numbered (fun t : Nat => [(t : Int)]) m.sizes ++
    numbered (fun s : Fin 63 => [(s.val : Int)]) m.hashMul ++ numbered (fun b : Fin 64 => [(b.val : Int)]) m.hashBits ++
    numbered (fun u : List Int × Int => numbered (fun z : Int => [z]) u.1 ++ [u.2]) m.hidden ++
    numbered (numbered fun d : Bool × Fin 32 => [(d.1.toNat : Int), (d.2.val : Int)]) m.out ++ [m.bias]

/-- `1` clean (" safe"), `2` suspicious (" fraud"). -/
def verdict (m : Model) (x : Withdrawal) : Nat := if 0 < logit m x then 2 else 1

/-! ## Rows that define a word -/

/-- An operand: a constant and shifted words, summed. -/
structure Opd where
  c : BitVec 64
  ts : List (Nat × Fin 64)

def shOp (n : Nat) : SlabShiftOp := if n = 0 then .id else .sll (UInt8.ofNat n)

theorem eval_shOp (n : Nat) (h : n ≤ 64) (x : BitVec 64) : (shOp n).eval x = x <<< n := by
  unfold shOp
  split
  · next e => subst e; simp [SlabShiftOp.eval]
  · have e : (UInt8.ofNat n).toNat = n := by simp [UInt8.toNat_ofNat']; omega
    simp only [SlabShiftOp.eval, e]
    split
    · next q => rw [BitVec.shiftLeft_eq_zero (by omega)]
    · rfl

/-- The operand shifted left by `k`, as a linear form. -/
def Opd.lin (o : Opd) (k : Fin 2) : SlabLin := ⟨o.c <<< k.val, o.ts.map fun t => (t.1, shOp (t.2.val + k.val))⟩

def Opd.val (o : Opd) (w : Nat → BitVec 64) : BitVec 64 := (o.lin 0).eval w

theorem shl_xor (x y : BitVec 64) (k : Nat) : (x ^^^ y) <<< k = x <<< k ^^^ y <<< k := BitVec.shiftLeft_xor_distrib x y k

theorem Opd.eval_lin (o : Opd) (k : Fin 2) (w : Nat → BitVec 64) : (o.lin k).eval w = o.val w <<< k.val := by
  unfold Opd.val
  rw [eval_eq, eval_eq]
  show o.c <<< k.val ^^^ termsXor w (o.ts.map _) = (o.c <<< 0 ^^^ termsXor w (o.ts.map _)) <<< k.val
  have : ∀ ts : List (Nat × Fin 64), termsXor w (ts.map fun t => (t.1, shOp (t.2.val + k.val))) =
      termsXor w (ts.map fun t => (t.1, shOp (t.2.val + (0 : Fin 2).val))) <<< k.val := by
    intro ts
    induction ts with
    | nil => simp [termsXor_nil]
    | cons t ts ih =>
      simp only [List.map_cons, termsXor_cons, ih, shl_xor]
      rw [eval_shOp _ (by omega), eval_shOp _ (by omega)]
      congr 1
      rw [← BitVec.shiftLeft_add]; simp
  rw [this o.ts, shl_xor]; simp

def Opd.word (x : WWord) (s : Fin 64 := 0) : Opd := ⟨0, [(x.idx, s)]⟩
def Opd.const (c : BitVec 64) : Opd := ⟨c, []⟩
def Opd.not (o : Opd) : Opd := ⟨~~~o.c, o.ts⟩

@[simp] theorem Opd.val_word (x : WWord) (s : Fin 64) (w : Nat → BitVec 64) : (Opd.word x s).val w = x.val w <<< s.val := by
  unfold Opd.val Opd.word Opd.lin
  rw [eval_eq]
  simp [termsXor_cons, termsXor_nil, eval_shOp _ (show s.val ≤ 64 by omega), WWord.val]

@[simp] theorem Opd.val_const (c : BitVec 64) (w : Nat → BitVec 64) : (Opd.const c).val w = c := by
  unfold Opd.val Opd.const Opd.lin
  rw [eval_eq]; simp [termsXor_nil]

@[simp] theorem Opd.val_not (o : Opd) (w : Nat → BitVec 64) : o.not.val w = ~~~(o.val w) := by
  unfold Opd.val Opd.not Opd.lin
  rw [eval_eq, eval_eq]
  simp [BitVec.not_xor_left]

/-- A new word and the one row that defines it. -/
def defW (row : WWord → SlabAndRow) : SlabM WWord := do
  let x ← allocPrivWord
  emitRow (row x)
  return x

@[simp] theorem defW_pubIoRev (row : WWord → SlabAndRow) (s : SlabSt) : ((defW row).run s).2.pubIoRev = s.pubIoRev := rfl

theorem defW_sound (w : Nat → BitVec 64) (row : WWord → SlabAndRow) : SlabSound w (defW row) (fun x => (row x).Sat w) := by
  unfold defW
  apply (allocPrivWord_sound w).step; intro x _
  apply (emitRow_sound w _).step; intro _ h
  exact .pure w _ h

/-- `s = a + b` modulo `2^64`. -/
def addW (a b : Opd) : SlabM WWord := defW fun s =>
  let s := Opd.word s
  ⟨(b.lin 1).xor (s.lin 1), (a.lin 1).xor (s.lin 1),
    (((a.lin 1).xor (b.lin 1)).xor (s.lin 1)).xor (((a.lin 0).xor (b.lin 0)).xor (s.lin 0))⟩

theorem addW_sound (w : Nat → BitVec 64) (a b : Opd) : SlabSound w (addW a b) (fun s => s.val w = a.val w + b.val w) := by
  refine (defW_sound w _).weaken fun s h => ?_
  have h' : carryEq (a.val w) (b.val w) (s.val w) := by
    unfold carryEq
    simpa only [SlabAndRow.Sat, eval_xor, Opd.eval_lin, Opd.val_word, Fin.val_zero, Fin.val_one, BitVec.shiftLeft_zero] using h
  exact carryEq_sum h'

/-- `p = a & b`. -/
def andW (a b : SlabLin) : SlabM WWord := defW fun p => ⟨a, b, p.lin⟩

theorem andW_sound (w : Nat → BitVec 64) (a b : SlabLin) : SlabSound w (andW a b) (fun p => p.val w = a.eval w &&& b.eval w) := by
  refine (defW_sound w _).weaken fun p h => ?_
  have := (andRow_sat_iff w a b p.lin).1 h
  rwa [WWord.eval_lin] at this

/-- `x = l`. -/
def linW (l : SlabLin) : SlabM WWord := defW fun x => SlabAndRow.eqLin x.lin l

theorem linW_sound (w : Nat → BitVec 64) (l : SlabLin) : SlabSound w (linW l) (fun x => x.val w = l.eval w) := by
  refine (defW_sound w _).weaken fun x h => ?_
  have := (eqLin_sat_iff w _ _).1 h
  rwa [WWord.eval_lin] at this

/-! ## Signs -/

/-- `b` as a mask. -/
def maskOf (b : Bool) : BitVec 64 := if b then BitVec.allOnes 64 else 0#64

/-- The sign bit of a word at every bit. -/
def signOf (x : WWord) : SlabLin := x.shift (.sar 63)

theorem sar63 (x : BitVec 64) : (SlabShiftOp.sar 63).eval x = maskOf (x.getLsbD 63) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [SlabShiftOp.getLsbD_eval _ _ _ hi]
  have : SlabShiftOp.src (.sar 63) i = some 63 := by
    simp only [SlabShiftOp.src, show (63 : UInt8).toNat = 63 from rfl]
    split <;> simp <;> omega
  rw [this]
  show x.getLsbD 63 = _
  cases h : x.getLsbD 63
  · simp [maskOf]
  · rw [maskOf, ite_eq_left rfl, BitVec.getLsbD_allOnes]; exact (decide_eq_true hi).symm

theorem eval_signOf (x : WWord) (w : Nat → BitVec 64) : (signOf x).eval w = maskOf ((x.val w).getLsbD 63) := by
  unfold signOf; rw [WWord.eval_shift, sar63]

theorem sign_ofInt {z : Int} (h0 : -(2 ^ 63) ≤ z) (h1 : z < 2 ^ 63) : (BitVec.ofInt 64 z).getLsbD 63 = decide (z < 0) := by
  have e : (BitVec.ofInt 64 z).msb = decide ((BitVec.ofInt 64 z).toInt < 0) := BitVec.msb_eq_toInt
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)] at e
  rw [← e, BitVec.msb_eq_getLsbD_last]

theorem not_ofInt (z : Int) : ~~~(BitVec.ofInt 64 z) = BitVec.ofInt 64 (-z - 1) := by
  have h : BitVec.ofInt 64 (-z - 1) = -(BitVec.ofInt 64 z) + BitVec.ofInt 64 (-1) := by
    rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg]
  rw [h, BitVec.neg_eq_not_add, BitVec.add_assoc, show 1#64 + BitVec.ofInt 64 (-1) = 0#64 from by decide, BitVec.add_zero]

/-! ## Gadgets -/

/-- `x · ∑ 2^s`. -/
def mulFrom (x : WWord) : List (Fin 4) → Opd → SlabM Opd
  | [], acc => pure acc
  | s :: l, acc => do
    let y ← addW acc (.word x ⟨s.val, by omega⟩)
    mulFrom x l (.word y)

def mulW (x : WWord) : List (Fin 4) → SlabM Opd
  | [] => pure (.const 0)
  | s :: l => mulFrom x l (.word x ⟨s.val, by omega⟩)

theorem shl_eq_mul (x : BitVec 64) (s : Nat) : x <<< s = x * BitVec.ofNat 64 (2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_mod_mod]

theorem mulFrom_sound (w : Nat → BitVec 64) (x : WWord) : ∀ (l : List (Fin 4)) (acc : Opd),
    SlabSound w (mulFrom x l acc) (fun o => o.val w = acc.val w + x.val w * BitVec.ofNat 64 (tenths l))
  | [], acc => .pure w _ (by simp [tenths])
  | s :: l, acc => by
    unfold mulFrom
    apply (addW_sound w _ _).step; intro y hy
    refine (mulFrom_sound w x l _).weaken fun o ho => ?_
    rw [ho, Opd.val_word, hy, Opd.val_word]
    show _ = _ + _ * BitVec.ofNat 64 (2 ^ s.val + tenths l)
    rw [BitVec.ofNat_add, BitVec.mul_add, shl_eq_mul, shl_eq_mul, Fin.val_zero, Nat.pow_zero, BitVec.mul_one, BitVec.add_assoc]

theorem mulW_sound (w : Nat → BitVec 64) (x : WWord) (l : List (Fin 4)) :
    SlabSound w (mulW x l) (fun o => o.val w = x.val w * BitVec.ofNat 64 (tenths l)) := by
  cases l with
  | nil => exact .pure w _ (by simp [tenths])
  | cons s l =>
    refine (mulFrom_sound w x l _).weaken fun o ho => ?_
    rw [ho, Opd.val_word]
    show _ = _ * BitVec.ofNat 64 (2 ^ s.val + tenths l)
    rw [BitVec.ofNat_add, BitVec.mul_add, shl_eq_mul]

/-- The mask of `a ≤ b`, for operands below `2^63`: the sign of `a - b - 1`. -/
def leW (a b : Opd) : SlabM SlabLin := do
  let d ← addW a b.not
  return signOf d

theorem leW_sound (w : Nat → BitVec 64) (a b : Opd) (x y : Nat) (ha : a.val w = BitVec.ofNat 64 x) (hb : b.val w = BitVec.ofNat 64 y)
    (hx : x < 2 ^ 63) (hy : y < 2 ^ 63) : SlabSound w (leW a b) (fun m => m.eval w = maskOf (decide (x ≤ y))) := by
  unfold leW
  apply (addW_sound w _ _).step; intro d hd
  refine .pure w _ ?_
  rw [eval_signOf, hd, Opd.val_not, ha, hb]
  have e : ∀ n : Nat, BitVec.ofNat 64 n = BitVec.ofInt 64 (n : Int) := fun n => (BitVec.ofInt_natCast 64 n).symm
  rw [e, e, not_ofInt, ← BitVec.ofInt_add, sign_ofInt (by omega) (by omega)]
  congr 1
  by_cases h : x ≤ y
  · simp only [h, decide_true, decide_eq_true_eq]; omega
  · simp only [h, decide_false, decide_eq_false_iff_not]; omega

def hashW (x : WWord) : List (Fin 63) → Opd → SlabM Opd
  | [], acc => pure acc
  | s :: l, acc => do
    let y ← addW acc (.word x ⟨s.val, by omega⟩)
    hashW x l (.word y)

theorem hashW_sound (w : Nat → BitVec 64) (x : WWord) : ∀ (l : List (Fin 63)) (acc : Opd),
    SlabSound w (hashW x l acc) (fun o => o.val w = hashFrom (x.val w) l (acc.val w))
  | [], acc => .pure w _ rfl
  | s :: l, acc => by
    unfold hashW
    apply (addW_sound w _ _).step; intro y hy
    refine (hashW_sound w x l _).weaken fun o ho => ?_
    rw [ho, Opd.val_word, hy, Opd.val_word]
    simp [hashFrom]

/-- The operand as a word: itself when it is one, else a new one. -/
def Opd.asWord (o : Opd) : SlabM WWord :=
  match o with
  | ⟨0, [(i, 0)]⟩ => pure ⟨i⟩
  | o => linW (o.lin 0)

theorem asWord_sound (w : Nat → BitVec 64) (o : Opd) : SlabSound w o.asWord (fun x => x.val w = o.val w) := by
  unfold Opd.asWord
  split
  · next i => exact .pure w _ (by simpa [Opd.word] using (Opd.val_word ⟨i⟩ 0 w).symm)
  · exact linW_sound w _

/-- The mask of a bit. -/
def bitW (h : WWord) (b : Fin 64) : SlabM SlabLin := do
  let x ← (Opd.word h ⟨63 - b.val, by omega⟩).asWord
  return signOf x

theorem bitW_sound (w : Nat → BitVec 64) (h : WWord) (b : Fin 64) :
    SlabSound w (bitW h b) (fun m => m.eval w = maskOf ((h.val w).getLsbD b.val)) := by
  unfold bitW
  apply (asWord_sound w _).step; intro x hx
  refine .pure w _ ?_
  rw [eval_signOf, hx, Opd.val_word, BitVec.getLsbD_shiftLeft]
  simp only [show (63 : Nat) < 64 by decide, decide_true, Bool.true_and, show ¬ 63 < 63 - b.val by omega, decide_false, Bool.not_false]
  congr 2; omega

/-- `acc + ∑ (mask & weight)`. -/
def dotW : List Int → List SlabLin → Opd → SlabM Opd
  | k :: ks, m :: ms, acc =>
    if k = 0 then dotW ks ms acc
    else do
      let p ← andW m (.const (BitVec.ofInt 64 k))
      let y ← addW acc (.word p)
      dotW ks ms (.word y)
  | _, _, acc => pure acc

/-- The masks are the features. -/
def Masks (w : Nat → BitVec 64) (ms : List SlabLin) (bs : List Bool) : Prop := ms.map (·.eval w) = bs.map maskOf

theorem maskOf_and (b : Bool) (k : Int) : maskOf b &&& BitVec.ofInt 64 k = BitVec.ofInt 64 (if b then k else 0) := by
  cases b
  · simp [maskOf]
  · rw [maskOf, ite_eq_left rfl, ite_eq_left rfl, BitVec.allOnes_and]

theorem dotW_sound (w : Nat → BitVec 64) : ∀ (ks : List Int) (ms : List SlabLin) (bs : List Bool) (acc : Opd) (z : Int),
    Masks w ms bs → acc.val w = BitVec.ofInt 64 z → SlabSound w (dotW ks ms acc) (fun o => o.val w = BitVec.ofInt 64 (dot ks bs + z))
  | [], ms, bs, acc, z, _, hz => .pure w _ (by simp [dot, hz])
  | k :: ks, [], bs, acc, z, hm, hz => by
    have : bs = [] := by simpa [Masks] using hm.symm
    subst this; exact .pure w _ (by simp [dot, hz])
  | k :: ks, m :: ms, [], acc, z, hm, hz => by simp [Masks] at hm
  | k :: ks, m :: ms, b :: bs, acc, z, hm, hz => by
    simp only [Masks, List.map_cons, List.cons.injEq] at hm
    unfold dotW
    split
    · next hk =>
      refine (dotW_sound w ks ms bs acc z hm.2 hz).weaken fun o ho => ?_
      rw [ho]; simp [dot, hk]
    · apply (andW_sound w _ _).step; intro p hp
      apply (addW_sound w _ _).step; intro y hy
      refine (dotW_sound w ks ms bs _ ((if b then k else 0) + z) hm.2 ?_).weaken fun o ho => ?_
      · rw [Opd.val_word, hy, Opd.val_word, hp, hm.1, eval_const, maskOf_and, hz]
        simp only [Fin.val_zero, BitVec.shiftLeft_zero]
        rw [← BitVec.ofInt_add, Int.add_comm]
      · rw [ho]; congr 1; simp only [dot]; omega

/-- `max 0`. -/
def reluW (a : WWord) : SlabM WWord := andW a.lin (signOf a).not

theorem reluW_sound (w : Nat → BitVec 64) (a : WWord) (z : Int) (h : a.val w = BitVec.ofInt 64 z) (h0 : -(2 ^ 63) ≤ z) (h1 : z < 2 ^ 63) :
    SlabSound w (reluW a) (fun r => r.val w = BitVec.ofInt 64 (max 0 z)) := by
  refine (andW_sound w _ _).weaken fun r hr => ?_
  rw [hr, WWord.eval_lin, eval_not, eval_signOf, h, sign_ofInt h0 h1]
  by_cases q : z < 0
  · rw [Int.max_eq_left (by omega), decide_eq_true q, maskOf, ite_eq_left rfl, BitVec.not_allOnes, BitVec.and_zero]; rfl
  · rw [Int.max_eq_right (by omega), decide_eq_false q, maskOf, ite_eq_right (by decide), BitVec.not_zero, BitVec.and_allOnes]

/-- `acc + h · d`, where the `+ 1` of each negated digit was put into the constant. -/
def digitsW (h : WWord) : Digits → Opd → SlabM Opd
  | [], acc => pure acc
  | (n, s) :: l, acc => do
    let t := Opd.word h ⟨s.val, by omega⟩
    let y ← addW acc (if n then t.not else t)
    digitsW h l (.word y)

/-- How many digits are negated. -/
def Digits.negs : Digits → Int
  | [] => 0
  | (n, _) :: l => (if n then 1 else 0) + Digits.negs l

theorem shl_ofInt (z : Int) (s : Nat) : BitVec.ofInt 64 z <<< s = BitVec.ofInt 64 (2 ^ s * z) := by
  rw [shl_eq_mul, Int.mul_comm, BitVec.ofInt_mul]
  congr 1

theorem digitsW_sound (w : Nat → BitVec 64) (h : WWord) (x : Int) (hx : h.val w = BitVec.ofInt 64 x) :
    ∀ (l : Digits) (acc : Opd) (z : Int), acc.val w = BitVec.ofInt 64 z →
      SlabSound w (digitsW h l acc) (fun o => o.val w = BitVec.ofInt 64 (l.value * x - l.negs + z))
  | [], acc, z, hz => .pure w _ (by simp [Digits.value, Digits.negs, hz])
  | (n, s) :: l, acc, z, hz => by
    unfold digitsW
    apply (addW_sound w _ _).step; intro y hy
    refine (digitsW_sound w h x hx l _ (z + if n then -(2 ^ s.val * x) - 1 else 2 ^ s.val * x) ?_).weaken fun o ho => ?_
    · rw [Opd.val_word, hy, hz, BitVec.ofInt_add]
      cases n <;> simp [hx, shl_ofInt, not_ofInt]
    · rw [ho]; congr 1
      cases n <;> simp only [Digits.value, Digits.negs, Int.add_mul, Int.neg_mul, Bool.false_eq_true, ite_false, ite_true] <;> omega

def outW : List Digits → List WWord → Opd → SlabM Opd
  | d :: ds, h :: hs, acc => do
    let acc ← digitsW h d acc
    outW ds hs acc
  | _, _, acc => pure acc

def outNegs : List Digits → List Int → Int
  | d :: ds, _ :: hs => d.negs + outNegs ds hs
  | _, _ => 0

theorem outW_sound (w : Nat → BitVec 64) : ∀ (ds : List Digits) (hs : List WWord) (xs : List Int) (acc : Opd) (z : Int),
    hs.map (·.val w) = xs.map (BitVec.ofInt 64) → acc.val w = BitVec.ofInt 64 z →
      SlabSound w (outW ds hs acc) (fun o => o.val w = BitVec.ofInt 64 (outDot ds xs - outNegs ds xs + z))
  | [], hs, xs, acc, z, _, hz => .pure w _ (by simp [outDot, outNegs, hz])
  | d :: ds, [], xs, acc, z, hm, hz => by
    have : xs = [] := by simpa using hm.symm
    subst this; exact .pure w _ (by simp [outDot, outNegs, hz])
  | d :: ds, h :: hs, [], acc, z, hm, hz => by simp at hm
  | d :: ds, h :: hs, x :: xs, acc, z, hm, hz => by
    simp only [List.map_cons, List.cons.injEq] at hm
    unfold outW
    apply (digitsW_sound w h x hm.1 d acc z hz).step; intro a ha
    refine (outW_sound w ds hs xs a _ hm.2 ha).weaken fun o ho => ?_
    rw [ho]; congr 1; simp only [outDot, outNegs]; omega

/-! ## Lists of gadgets -/

def eachW {α β : Type} (f : α → SlabM β) : List α → SlabM (List β)
  | [] => pure []
  | a :: l => do
    let x ← f a
    let xs ← eachW f l
    return x :: xs

theorem eachW_sound {α β γ : Type} (w : Nat → BitVec 64) (f : α → SlabM β) (e : β → γ) (g : α → γ) : ∀ (l : List α),
    (∀ a ∈ l, SlabSound w (f a) (fun x => e x = g a)) → SlabSound w (eachW f l) (fun xs => xs.map e = l.map g)
  | [], _ => .pure w _ rfl
  | a :: l, h => by
    unfold eachW
    apply (h a List.mem_cons_self).step; intro x hx
    apply (eachW_sound w f e g l fun b hb => h b (List.mem_cons_of_mem _ hb)).step; intro xs hxs
    exact .pure w _ (by simp [hx, hxs])

theorem eachW_pub {α β : Type} (f : α → SlabM β) (h : ∀ a s, ((f a).run s).2.pubIoRev = s.pubIoRev) : ∀ (l : List α) (s : SlabSt),
    ((eachW f l).run s).2.pubIoRev = s.pubIoRev
  | [], _ => rfl
  | a :: l, s => by
    unfold eachW
    simp only [SlabM.run_bind, SlabM.run_pure]
    rw [eachW_pub f h l, h]

/-! ## The circuit -/

structure Pub where
  digest : WVec 4
  r0 : WWord
  r1 : WWord
  r2 : WWord
  amount : WWord
  balance : WWord
  isNew : WWord

/-- The withdrawal of the public words. -/
def Pub.read (p : Pub) (w : Nat → BitVec 64) : Withdrawal :=
  ⟨p.r0.val w, p.r1.val w, p.r2.val w, p.amount.val w, p.balance.val w, p.isNew.val w⟩

def drainW (b ten : WWord) (ks : List (Fin 4)) : SlabM SlabLin := do leW (← mulW b ks) (.word ten)

def featuresW (m : Model) (p : Pub) : SlabM (List SlabLin) := do
  let ten ← addW (.word p.amount 1) (.word p.amount 3)
  let drain ← eachW (drainW p.balance ten) m.drain
  let sizes ← eachW (fun t => leW (.const (BitVec.ofNat 64 t)) (.word p.amount)) m.sizes
  let x ← linW ((p.r0.lin.xor p.r1.lin).xor p.r2.lin)
  let h ← hashW x m.hashMul (.word x)
  let h ← h.asWord
  let bits ← eachW (bitW h) m.hashBits
  return drain ++ sizes ++ [signOf p.isNew] ++ bits

def unitW (ms : List SlabLin) (u : List Int × Int) : SlabM WWord := do
  let s ← dotW u.1 ms (.const (BitVec.ofInt 64 u.2))
  let s ← s.asWord
  reluW s

/-- A word with the sign of `logit - 1`. -/
def logitW (m : Model) (p : Pub) : SlabM WWord := do
  let ms ← featuresW m p
  let hs ← eachW (unitW ms) m.hidden
  let y ← outW m.out hs (.const (BitVec.ofInt 64 (m.bias - 1 + outNegs m.out (m.hidden.map fun _ => 0))))
  y.asWord

/-- The verdict: public, and defined by the sign of `logit - 1`. -/
def verdictW (y : WWord) : SlabM WWord := do
  let v ← allocPubWord
  emitRow ⟨signOf y, .const 3#64, v.lin.xor (.const 2#64)⟩
  return v

def pubW : SlabM Pub := do
  let digest ← allocPubVec 4
  let r0 ← allocPubWord
  let r1 ← allocPubWord
  let r2 ← allocPubWord
  let amount ← allocPubWord
  let balance ← allocPubWord
  let isNew ← allocPubWord
  return ⟨digest, r0, r1, r2, amount, balance, isNew⟩

def screen (m : Model) : SlabM (Pub × WWord) := do
  let p ← pubW
  let y ← logitW m p
  let v ← verdictW y
  return (p, v)

/-- **The circuit.** -/
def screenCircuit (m : Model) : SlabCircuit := SlabM.build (screen m)

/-! ## Bounds: no sum leaves 63 bits -/

def absSum (ws : List Int) : Nat := (ws.map Int.natAbs).sum

def Digits.abs : Digits → Nat
  | [] => 0
  | (_, s) :: l => 2 ^ s.val + Digits.abs l

/-- The model's sums stay small, and it takes amounts below `2^56` units. -/
structure Model.Ok (m : Model) : Prop where
  drain : ∀ ks ∈ m.drain, tenths ks < 2 ^ 6
  sizes : ∀ t ∈ m.sizes, t < 2 ^ 62
  hidden : ∀ u ∈ m.hidden, absSum u.1 + u.2.natAbs < 2 ^ 30
  out : (m.out.map Digits.abs).sum < 2 ^ 30
  bias : m.bias.natAbs < 2 ^ 61

instance (m : Model) : Decidable m.Ok :=
  decidable_of_iff ((∀ ks ∈ m.drain, tenths ks < 2 ^ 6) ∧ (∀ t ∈ m.sizes, t < 2 ^ 62) ∧ (∀ u ∈ m.hidden, absSum u.1 + u.2.natAbs < 2 ^ 30) ∧
    (m.out.map Digits.abs).sum < 2 ^ 30 ∧ m.bias.natAbs < 2 ^ 61) ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

theorem dot_abs : ∀ (ws : List Int) (bs : List Bool), (dot ws bs).natAbs ≤ absSum ws
  | [], bs => by simp [dot, absSum]
  | w :: ws, [] => by simp [dot]
  | w :: ws, b :: bs => by
    have := dot_abs ws bs
    simp only [dot, absSum, List.map_cons, List.sum_cons] at this ⊢
    split <;> omega

theorem value_abs : ∀ d : Digits, d.value.natAbs ≤ d.abs
  | [] => by simp [Digits.value]
  | (n, s) :: l => by
    have := value_abs l
    simp only [Digits.value, Digits.abs]
    have e : (2 ^ s.val : Int) = ((2 ^ s.val : Nat) : Int) := by simp
    rw [e]
    generalize 2 ^ s.val = q
    split <;> omega

theorem outDot_abs (B : Nat) : ∀ (ds : List Digits) (hs : List Int), (∀ h ∈ hs, h.natAbs ≤ B) →
    (outDot ds hs).natAbs ≤ (ds.map Digits.abs).sum * B
  | [], hs, _ => by simp [outDot]
  | d :: ds, [], _ => by simp [outDot]
  | d :: ds, h :: hs, hB => by
    have ih := outDot_abs B ds hs fun x hx => hB x (List.mem_cons_of_mem _ hx)
    have h1 : (d.value * h).natAbs ≤ d.abs * B := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul (value_abs d) (hB h List.mem_cons_self)
    simp only [outDot, List.map_cons, List.sum_cons, Nat.add_mul]
    omega

theorem outNegs_eq : ∀ (ds : List Digits) (xs ys : List Int), xs.length = ys.length → outNegs ds xs = outNegs ds ys
  | [], _, _, _ => rfl
  | d :: ds, [], [], _ => rfl
  | d :: ds, x :: xs, y :: ys, h => by simp only [outNegs]; rw [outNegs_eq ds xs ys (by simpa using h)]

/-! ## Soundness -/

theorem masks_append {w : Nat → BitVec 64} {a b : List SlabLin} {x y : List Bool} (h1 : Masks w a x) (h2 : Masks w b y) :
    Masks w (a ++ b) (x ++ y) := by unfold Masks at *; rw [List.map_append, List.map_append, h1, h2]

theorem featuresW_sound {m : Model} (ok : m.Ok) (w : Nat → BitVec 64) (p : Pub) (ha : (p.amount.val w).toNat < 2 ^ 56)
    (hb : (p.balance.val w).toNat < 2 ^ 56) : SlabSound w (featuresW m p) (fun ms => Masks w ms (features m (p.read w))) := by
  unfold featuresW
  apply (addW_sound w _ _).step; intro ten hten
  have ht : ten.val w = BitVec.ofNat 64 ((p.amount.val w).toNat * 10) := by
    rw [hten, Opd.val_word, Opd.val_word]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    show ((p.amount.val w).toNat * 2 ^ 1 % 2 ^ 64 + (p.amount.val w).toNat * 2 ^ 3 % 2 ^ 64) % 2 ^ 64 = _
    omega
  apply (eachW_sound w _ (·.eval w) (fun ks => maskOf (decide ((p.balance.val w).toNat * tenths ks ≤ (p.amount.val w).toNat * 10))) m.drain ?_).step
  rotate_left
  · intro ks hks
    unfold drainW
    apply (mulW_sound w _ _).step; intro o ho
    have hk := ok.drain ks hks
    refine leW_sound w _ _ _ _ ?_ ?_ ?_ (by omega)
    · rw [ho, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [Opd.val_word, ht]; simp
    · have := Nat.mul_le_mul (Nat.le_of_lt hb) (Nat.le_of_lt hk); omega
  intro drain hdrain
  apply (eachW_sound w _ (·.eval w) (fun t => maskOf (decide (t ≤ (p.amount.val w).toNat))) m.sizes ?_).step
  rotate_left
  · intro t h
    have := ok.sizes t h
    exact leW_sound w _ _ _ _ (Opd.val_const _ _) (by rw [Opd.val_word]; simp) (by omega) (by omega)
  intro sizes hsizes
  apply (linW_sound w _).step; intro x hx
  apply (hashW_sound w x _ _).step; intro h0 hh0
  apply (asWord_sound w _).step; intro h hh
  apply (eachW_sound w _ (·.eval w) (fun b : Fin 64 => maskOf ((h.val w).getLsbD b.val)) m.hashBits fun b _ => bitW_sound w h b).step
  intro bits hbits
  refine .pure w _ ?_
  have eh : h.val w = recipientHash m (p.read w) := by
    rw [hh, hh0, Opd.val_word, hx]
    simp [recipientHash, Pub.read, eval_xor]
  refine masks_append (masks_append (masks_append ?_ ?_) ?_) ?_
  · unfold Masks; rw [hdrain, List.map_map]; rfl
  · unfold Masks; rw [hsizes, List.map_map]; rfl
  · simp [Masks, eval_signOf, Pub.read]
  · unfold Masks; rw [hbits, List.map_map, eh]; rfl

theorem units_le {m : Model} (ok : m.Ok) (x : Withdrawal) : ∀ h ∈ units m x, h.natAbs ≤ 2 ^ 30 := by
  intro h hh
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hh
  have h1 := dot_abs u.1 (features m x)
  have h2 := ok.hidden u hu
  omega

theorem logitW_sound {m : Model} (ok : m.Ok) (w : Nat → BitVec 64) (p : Pub) (ha : (p.amount.val w).toNat < 2 ^ 56)
    (hb : (p.balance.val w).toNat < 2 ^ 56) :
    SlabSound w (logitW m p) (fun y => (y.val w).getLsbD 63 = decide (logit m (p.read w) ≤ 0)) := by
  unfold logitW
  apply (featuresW_sound ok w p ha hb).step; intro ms hms
  apply (eachW_sound w _ (·.val w) (fun u : List Int × Int => BitVec.ofInt 64 (max 0 (dot u.1 (features m (p.read w)) + u.2))) m.hidden ?_).step
  rotate_left
  · intro u hu
    unfold unitW
    apply (dotW_sound w u.1 ms _ _ u.2 hms (Opd.val_const _ _)).step; intro s hs
    apply (asWord_sound w _).step; intro a haa
    have h1 := dot_abs u.1 (features m (p.read w))
    have h2 := ok.hidden u hu
    exact reluW_sound w a _ (haa.trans hs) (by omega) (by omega)
  intro hs hhs
  have hhs' : hs.map (·.val w) = (units m (p.read w)).map (BitVec.ofInt 64) := by rw [hhs, units, List.map_map]; rfl
  apply (outW_sound w m.out hs _ _ _ hhs' (Opd.val_const _ _)).step; intro o ho
  refine (asWord_sound w _).weaken fun y hy => ?_
  have e : outDot m.out (units m (p.read w)) - outNegs m.out (units m (p.read w)) +
      (m.bias - 1 + outNegs m.out (m.hidden.map fun _ => 0)) = logit m (p.read w) - 1 := by
    rw [outNegs_eq m.out (units m (p.read w)) (m.hidden.map fun _ => 0) (by simp [units])]
    unfold logit; omega
  have b := outDot_abs (2 ^ 30) m.out _ (units_le ok (p.read w))
  have b2 := Nat.mul_le_mul_right (2 ^ 30) (Nat.le_of_lt ok.out)
  have b3 := ok.bias
  have hl : logit m (p.read w) = outDot m.out (units m (p.read w)) + m.bias := rfl
  rw [hy, ho, e, sign_ofInt (by omega) (by omega)]
  congr 1
  exact propext (by omega)

theorem verdictW_sound (w : Nat → BitVec 64) (y : WWord) :
    SlabSound w (verdictW y) (fun v => v.val w = if (y.val w).getLsbD 63 then 1#64 else 2#64) := by
  unfold verdictW
  apply (allocPubWord_sound w).step; intro v _
  apply (emitRow_sound w _).step; intro _ h
  refine .pure w _ ?_
  have h := (andRow_sat_iff w _ _ _).1 h
  rw [eval_xor, WWord.eval_lin, eval_const, eval_const, eval_signOf] at h
  have h' : v.val w = (maskOf ((y.val w).getLsbD 63) &&& 3#64) ^^^ 2#64 := by rw [← h, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  rw [h']
  cases (y.val w).getLsbD 63 <;> decide

theorem mulFrom_pub (x : WWord) : ∀ (l : List (Fin 4)) (acc : Opd) (s : SlabSt), ((mulFrom x l acc).run s).2.pubIoRev = s.pubIoRev
  | [], _, _ => rfl
  | a :: l, acc, s => by unfold mulFrom; simp only [SlabM.run_bind]; rw [mulFrom_pub x l]; rfl

theorem mulW_pub (x : WWord) (l : List (Fin 4)) (s : SlabSt) : ((mulW x l).run s).2.pubIoRev = s.pubIoRev := by
  cases l with
  | nil => rfl
  | cons a l => exact mulFrom_pub x l _ s

theorem hashW_pub (x : WWord) : ∀ (l : List (Fin 63)) (acc : Opd) (s : SlabSt), ((hashW x l acc).run s).2.pubIoRev = s.pubIoRev
  | [], _, _ => rfl
  | a :: l, acc, s => by unfold hashW; simp only [SlabM.run_bind]; rw [hashW_pub x l]; rfl

theorem asWord_pub (o : Opd) (s : SlabSt) : (o.asWord.run s).2.pubIoRev = s.pubIoRev := by
  unfold Opd.asWord; split <;> rfl

theorem dotW_pub : ∀ (ks : List Int) (ms : List SlabLin) (acc : Opd) (s : SlabSt), ((dotW ks ms acc).run s).2.pubIoRev = s.pubIoRev
  | [], _, _, _ => by unfold dotW; rfl
  | _ :: _, [], _, _ => by unfold dotW; rfl
  | k :: ks, m :: ms, acc, s => by
    unfold dotW
    split
    · exact dotW_pub ks ms acc s
    · simp only [SlabM.run_bind]; rw [dotW_pub ks ms]; rfl

theorem digitsW_pub (h : WWord) : ∀ (l : Digits) (acc : Opd) (s : SlabSt), ((digitsW h l acc).run s).2.pubIoRev = s.pubIoRev
  | [], _, _ => rfl
  | (n, a) :: l, acc, s => by unfold digitsW; simp only [SlabM.run_bind]; rw [digitsW_pub h l]; rfl

theorem outW_pub : ∀ (ds : List Digits) (hs : List WWord) (acc : Opd) (s : SlabSt), ((outW ds hs acc).run s).2.pubIoRev = s.pubIoRev
  | [], _, _, _ => by unfold outW; rfl
  | _ :: _, [], _, _ => by unfold outW; rfl
  | d :: ds, h :: hs, acc, s => by unfold outW; simp only [SlabM.run_bind]; rw [outW_pub ds hs, digitsW_pub]

theorem logitW_pub (m : Model) (p : Pub) (s : SlabSt) : ((logitW m p).run s).2.pubIoRev = s.pubIoRev := by
  unfold logitW featuresW
  simp only [SlabM.run_bind, SlabM.run_pure]
  rw [asWord_pub, outW_pub, eachW_pub, eachW_pub, asWord_pub, hashW_pub]
  · show ((eachW _ _).run _).2.pubIoRev = _
    rw [eachW_pub, eachW_pub]
    · rfl
    · intro ks s; unfold drainW; simp only [SlabM.run_bind]; show ((mulW _ _).run s).2.pubIoRev = _; exact mulW_pub _ _ _
    · intro t s; rfl
  · intro b s; unfold bitW; simp only [SlabM.run_bind, SlabM.run_pure]; exact asWord_pub _ _
  · intro u s; unfold unitW; simp only [SlabM.run_bind]; show ((Opd.asWord _).run _).2.pubIoRev = _; rw [asWord_pub, dotW_pub]

/-- What a satisfied circuit says: its public words are a digest, a withdrawal and the model's verdict on it. -/
structure Screened (m : Model) (pub : List (BitVec 64)) : Prop where
  ex : ∃ (d : List (BitVec 64)) (x : Withdrawal), d.length = 4 ∧
    pub = d ++ x.words ++ [BitVec.ofNat 64 (verdict m x)]

theorem screen_pub (m : Model) (w : Nat → BitVec 64) (s : SlabSt) : let q := (screen m).run s
    (q.2.pubIoRev.reverse).map w = (s.pubIoRev.reverse).map w ++ (q.1.1.digest.vals w ++ (q.1.1.read w).words ++ [q.1.2.val w]) := by
  unfold screen
  simp only [SlabM.run_bind, SlabM.run_pure]
  show ((((verdictW _).run ((logitW m _).run (pubW.run s).2).2).2.pubIoRev).reverse).map w = _
  have e : ∀ (y : WWord) (t : SlabSt), ((verdictW y).run t).2.pubIoRev = ((verdictW y).run t).1.idx :: t.pubIoRev := fun _ _ => rfl
  rw [e, logitW_pub]
  simp [pubW, allocPubVec, allocPubWord, WVec.indices, WVec.vals, Pub.read, Withdrawal.words, WWord.val, List.map_map, Function.comp_def]

/-- **The circuit's verdict is the model's.** For a model whose sums stay small, whatever trace satisfies the circuit on
a digest, a withdrawal below `2^56` units and a verdict, the verdict is what the model gives on that withdrawal. -/
theorem screen_sound {m : Model} (ok : m.Ok) {d : List (BitVec 64)} (hd : d.length = 4) {x : Withdrawal} {v : BitVec 64}
    (ha : x.amount.toNat < 2 ^ 56) (hb : x.balance.toNat < 2 ^ 56) {w : Nat → BitVec 64}
    (h : (screenCircuit m).Sat (d ++ x.words ++ [v]) w) : v = BitVec.ofNat 64 (verdict m x) := by
  obtain ⟨hio, hand, hmul, -⟩ := (sat_iff_pubIo _ _ w).1 h
  have hrows : ((screen m).run SlabSt.empty).2.RowsSat w := (toCircuit_rows_iff w _).1 ⟨hand, hmul⟩
  have hp := screen_pub m w SlabSt.empty
  simp only [SlabSt.empty, List.reverse_nil, List.map_nil, List.nil_append] at hp
  have hio : d ++ x.words ++ [v] = _ := hio.trans hp
  obtain ⟨h1, h2⟩ := List.append_inj hio (by simp [hd, Withdrawal.words])
  obtain ⟨-, h3⟩ := List.append_inj h1 (by simp [hd])
  have hv : v = ((screen m).run SlabSt.empty).1.2.val w := by simpa [SlabSt.empty] using h2
  have hx : x = ((screen m).run SlabSt.empty).1.1.read w := by
    simp only [Withdrawal.words, List.cons.injEq, and_true] at h3
    obtain ⟨a, b, c, e, f, g⟩ := h3
    cases x
    exact (Withdrawal.mk.injEq ..).mpr ⟨a, b, c, e, f, g⟩
  have key : SlabSound w (screen m) (fun q => q.1.read w = x → q.2.val w = BitVec.ofNat 64 (verdict m x)) := by
    unfold screen
    apply SlabSound.step (P := fun _ => True) ⟨fun _ _ => trivial⟩; intro p _
    by_cases hx : p.read w = x
    · have ea : p.amount.val w = x.amount := by rw [← hx]; rfl
      have eb : p.balance.val w = x.balance := by rw [← hx]; rfl
      apply (logitW_sound ok w p (by rw [ea]; exact ha) (by rw [eb]; exact hb)).step; intro y hy
      apply (verdictW_sound w y).step; intro v hv
      refine .pure w _ fun _ => ?_
      rw [hv, hy, hx]
      unfold verdict
      by_cases q : 0 < logit m x
      · simp [q, show ¬ logit m x ≤ 0 by omega]
      · simp [q, show logit m x ≤ 0 by omega]
    · apply SlabSound.step (P := fun _ => True) ⟨fun _ _ => trivial⟩; intro y _
      apply SlabSound.step (P := fun _ => True) ⟨fun _ _ => trivial⟩; intro v _
      exact .pure w _ fun q => absurd q hx
  rw [hv]
  exact key.hold SlabSt.empty hrows hx.symm

/-! ## A policy -/

/-- Drain at 30, 50, 80 and 90 percent, 10 and 100 ether, a new recipient, four hashed bits; three units. -/
def policy : Model where
  drain := [[0, 1], [0, 2], [3], [0, 3]]
  sizes := [9094948, 90949471]
  hashMul := [2, 3]
  hashBits := [63, 62, 61, 60]
  hidden := [
    ([20, 25, 30, 40, 0, 0, 30, 0, 0, 0, 0], -60),
    ([0, 10, 0, 0, 15, 35, 20, 0, 0, 0, 0], -40),
    ([0, 0, 0, 0, 0, 0, 0, 12, -9, 7, -5], 4)]
  out := [[(false, 0), (false, 1)], [(false, 1)], [(false, 1)]]
  bias := -90

theorem policy_ok : policy.Ok := by decide

/-! ## Teeth -/

/-- Ether as units of `2^40` wei. -/
def ether (n : Nat) : BitVec 64 := BitVec.ofNat 64 (n * 10 ^ 18 / 2 ^ 40)

/-- To an address with these last bytes, never paid before. -/
def ordinary : Withdrawal := ⟨0#64, 0#64, 0xe405000000000000#64, ether 60, ether 500, BitVec.allOnes 64⟩
def drainOf : Withdrawal := { ordinary with amount := ether 450 }

/-- 60 of 500 ether is clean and 450 of 500 is not. -/
#tooth tooth_verdicts : verdict policy ordinary = 1 ∧ verdict policy drainOf = 2 := by decide

/-- **A flipped verdict has no trace**: nothing satisfies the circuit on the drain with the verdict "clean". -/
#tooth tooth_flipped_verdict : ∀ d : List (BitVec 64), d.length = 4 → ∀ w, ¬ (screenCircuit policy).Sat (d ++ drainOf.words ++ [1#64]) w :=
  fun _ hd _ h => absurd (screen_sound policy_ok hd (by decide) (by decide) h) (by decide)

/-- **Nor does another amount**: a verdict of the ordinary withdrawal does not carry over to the drain. -/
#tooth tooth_other_amount : ∀ d : List (BitVec 64), d.length = 4 → ∀ v, (∃ w, (screenCircuit policy).Sat (d ++ ordinary.words ++ [v]) w) →
    ¬ ∃ w, (screenCircuit policy).Sat (d ++ drainOf.words ++ [v]) w :=
  fun _ hd _ ⟨_, h⟩ ⟨_, h'⟩ => absurd ((screen_sound policy_ok hd (by decide) (by decide) h).symm.trans
    (screen_sound policy_ok hd (by decide) (by decide) h')) (by decide)

/-- 120 of 500 ether to a new recipient: the hashed bits of the recipient decide. -/
def borderline (r2 : BitVec 64) : Withdrawal := ⟨0#64, 0#64, r2, ether 120, ether 500, BitVec.allOnes 64⟩

/-- **Other weights are another circuit**: without the drain and size units the drain is clean, and this circuit refuses that verdict. -/
def careless : Model := { policy with hidden := [([], 0), ([], 0), policy.hidden[2]!] }

#tooth tooth_other_weights : careless.Ok ∧ verdict careless drainOf = 1 ∧
    ∀ d : List (BitVec 64), d.length = 4 → ∀ w, ¬ (screenCircuit policy).Sat (d ++ drainOf.words ++ [BitVec.ofNat 64 (verdict careless drainOf)]) w :=
  ⟨by decide, by decide, fun _ hd _ h => absurd (screen_sound policy_ok hd (by decide) (by decide) h) (by decide)⟩

/-- **Another recipient is another statement**: a clean verdict for one address does not carry over to the next. -/
#tooth tooth_other_recipient : verdict policy (borderline 0#64) = 1 ∧ ∀ d : List (BitVec 64), d.length = 4 → ∀ w,
    ¬ (screenCircuit policy).Sat (d ++ (borderline 0x0a00000000000000#64).words ++ [1#64]) w :=
  ⟨by decide, fun _ hd _ h => absurd (screen_sound policy_ok hd (by decide) (by decide) h) (by decide)⟩

#assert_std_axioms screen_sound policy_ok tooth_verdicts tooth_flipped_verdict tooth_other_amount tooth_other_weights
  tooth_other_recipient

end PanZk.Zkvm.WithdrawalScreen
