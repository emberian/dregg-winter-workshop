import SolanaLift.Path.LowerMul
import Trjitt.SbpfSem

/-!
# Shifts by a constant or by a value, logical and arithmetic

`shiftAmtW sh n bk x y` lowers `x` shifted by `y mod 2 ^ n` (`n = 6` for the 64-bit operations,
`5` for the 32-bit ones), where `sh s` is the shift by the constant `s` (`sllSh`, `srlSh`,
`sarSh`: `SlabShiftOp.sll`, `.srl`, `.sar`):

* by a constant (`bk = some c`): one shift `shiftW (sh (c mod 2 ^ n))`, no word and no row on a
  form whose terms are bare words;
* by a value: `n` stages. Stage `j` keeps `x` or replaces it by `x` shifted by `2 ^ j`, as bit `j`
  of the amount says: `x ⊕ (m ∧ (x ⊕ sh (2 ^ j) x))` with `m` bit `j` of the amount copied into
  every bit (`bcastOp j`, one `rsm` term: rotate bit `j` to the top, shift arithmetically by 63).
  Each stage costs one word and one AND row (none when `x` is a constant whose change
  `x ⊕ sh x` is a periodic run, as in the first stage of `1 << r`), and the amount is read as terms, so it costs nothing when its terms take `bcastOp`
  as one operation (`amountW`).

Six AND rows is the cheapest the word circuits offer for a shift by a value: the alternative,
multiplying by `2 ^ s`, needs `2 ^ s` built the same way and then a multiplication row.

`arsh64_val` and `arsh32_val` state that trjitt's arithmetic shifts (`Trjitt.Sbpf.arsh64`,
`arsh32`) are `BitVec.sshiftRight` of the word, and of its low half, by the masked amount; a
32-bit `arsh` is lowered on the low half sign-extended (`sext_sar_lo`).
-/

namespace SolanaLift.Path
open Trjitt Trjitt.Sbpf
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256

set_option autoImplicit false

/-! ## Masked amounts and trjitt's arithmetic shifts -/

theorem and_mask_toNat (c : UInt64) (k : Nat) (m : UInt64)
    (hm : m.toNat = 2 ^ k - 1) : (c &&& m).toNat = c.toNat % 2 ^ k := by
  rw [UInt64.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]

theorem and63_toNat (c : UInt64) : (c &&& 63).toNat = c.toNat % 2 ^ 6 :=
  and_mask_toNat c 6 63 rfl

theorem and31_toNat (c : UInt64) : (c &&& 31).toNat = c.toNat % 2 ^ 5 :=
  and_mask_toNat c 5 31 rfl

theorem toUInt32_and31_toNat (c : UInt64) : (c.toUInt32 &&& 31).toNat = c.toNat % 2 ^ 5 := by
  rw [UInt32.toNat_and, show (31 : UInt32).toNat = 2 ^ 5 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_toUInt32, Nat.mod_mod_of_dvd _ (by decide)]

theorem msb_and64 (x : UInt64) : ((x &&& 0x8000000000000000) != 0) = x.toBitVec.msb := by
  have h8 : (0x8000000000000000 : UInt64).toBitVec = BitVec.twoPow 64 63 := by decide
  have hc : ∀ i, (x &&& 0x8000000000000000).toBitVec.getLsbD i = (decide (i = 63) && x.toBitVec.msb) := by
    intro i
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, BitVec.msb_eq_getLsbD_last, h8, BitVec.getLsbD_twoPow]
    by_cases h : i = 63
    · subst h; cases x.toBitVec.getLsbD 63 <;> simp
    · simp [h, Ne.symm h]
  cases hm : x.toBitVec.msb
  · have : x &&& 0x8000000000000000 = 0 := UInt64.eq_of_toBitVec_eq
      (BitVec.eq_of_getLsbD_eq fun i _ => by rw [hc, hm]; simp)
    simp [this]
  · have : x &&& 0x8000000000000000 ≠ 0 := fun e => by
      have := hc 63; rw [e, hm] at this; simp at this
    simp [this]

theorem ushr_nat (x : UInt64) (s : Nat) (hs : s < 64) : (x >>> s.toUInt64).toBitVec = x.toBitVec >>> s := by
  rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.toNat_umod]
  congr 1
  simp [Nat.mod_eq_of_lt hs]

theorem shl_nat (x : UInt64) (s : Nat) (hs : s < 64) : (x <<< s.toUInt64).toBitVec = x.toBitVec <<< s := by
  rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.toNat_umod]
  congr 1
  simp [Nat.mod_eq_of_lt hs]

theorem arsh64_mask (x sh : UInt64) :
    (arsh64 x sh).toBitVec = x.toBitVec.sshiftRight (sh &&& 63).toNat := by
  have hs : (sh &&& 63).toNat < 64 := by
    rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  generalize hS : (sh &&& 63).toNat = s at hs
  have h1 : (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec = BitVec.allOnes 64 := by decide
  unfold arsh64
  simp only [hS, msb_and64]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  simp only [show ¬ 64 ≤ i by omega, decide_false, Bool.not_false, Bool.true_and]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [UInt64.toBitVec_or, BitVec.getLsbD_or, ushr_nat _ _ hs, BitVec.getLsbD_ushiftRight,
      shl_nat _ _ (by omega), h1, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, hc.1]
    by_cases h : s + i < 64
    · simp [h, hi, show i < 64 - s by omega]
    · simp [h, hi, show ¬ i < 64 - s by omega, BitVec.getLsbD_of_ge x.toBitVec (s + i) (by omega)]; omega
  · rename_i hc
    rw [ushr_nat _ _ hs, BitVec.getLsbD_ushiftRight]
    by_cases h : s + i < 64
    · simp [h]
    · simp only [h, ite_false, BitVec.getLsbD_of_ge x.toBitVec (s + i) (by omega)]
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hc
      cases hm : x.toBitVec.msb
      · rfl
      · have := hc hm; omega

theorem msb_and32 (x : UInt32) : ((x &&& 0x80000000) != 0) = x.toBitVec.msb := by
  have h8 : (0x80000000 : UInt32).toBitVec = BitVec.twoPow 32 31 := by decide
  have hc : ∀ i, (x &&& 0x80000000).toBitVec.getLsbD i = (decide (i = 31) && x.toBitVec.msb) := by
    intro i
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and, BitVec.msb_eq_getLsbD_last, h8, BitVec.getLsbD_twoPow]
    by_cases h : i = 31
    · subst h; cases x.toBitVec.getLsbD 31 <;> simp
    · simp [h, Ne.symm h]
  cases hm : x.toBitVec.msb
  · have : x &&& 0x80000000 = 0 := UInt32.eq_of_toBitVec_eq
      (BitVec.eq_of_getLsbD_eq fun i _ => by rw [hc, hm]; simp)
    simp [this]
  · have : x &&& 0x80000000 ≠ 0 := fun e => by
      have := hc 31; rw [e, hm] at this; simp at this
    simp [this]

theorem ushr32_nat (x : UInt32) (s : Nat) (hs : s < 32) : (x >>> s.toUInt32).toBitVec = x.toBitVec >>> s := by
  rw [UInt32.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.toNat_umod]
  congr 1
  simp [Nat.mod_eq_of_lt hs]

theorem shl32_nat (x : UInt32) (s : Nat) (hs : s < 32) : (x <<< s.toUInt32).toBitVec = x.toBitVec <<< s := by
  rw [UInt32.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.toNat_umod]
  congr 1
  simp [Nat.mod_eq_of_lt hs]

theorem arsh32_mask (x sh : UInt64) :
    (arsh32 x sh).toBitVec = ((x.toBitVec.setWidth 32).sshiftRight (sh &&& 31).toNat).setWidth 64 := by
  have hs : (sh &&& 31).toNat < 32 := by
    rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  generalize hS : (sh &&& 31).toNat = s at hs
  have h1 : (0xFFFFFFFF : UInt32).toBitVec = BitVec.allOnes 32 := by decide
  unfold arsh32
  simp only [hS, msb_and32]
  rw [UInt32.toBitVec_toUInt64, ← UInt64.toBitVec_toUInt32]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  simp only [show ¬ 32 ≤ i by omega, decide_false, Bool.not_false, Bool.true_and]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [UInt32.toBitVec_or, BitVec.getLsbD_or, ushr32_nat _ _ hs, BitVec.getLsbD_ushiftRight,
      shl32_nat _ _ (by omega), h1, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, hc.1]
    by_cases h : s + i < 32
    · simp [h, hi, show i < 32 - s by omega]
    · simp [h, hi, show ¬ i < 32 - s by omega]; omega
  · rename_i hc
    rw [ushr32_nat _ _ hs, BitVec.getLsbD_ushiftRight]
    by_cases h : s + i < 32
    · simp [h]
    · simp only [h, ite_false, BitVec.getLsbD_of_ge x.toUInt32.toBitVec (s + i) (by omega)]
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hc
      cases hm : x.toUInt32.toBitVec.msb
      · rfl
      · have := hc hm; omega

theorem sext_sar_lo (v : BitVec 32) (s : Nat) :
    ((v.signExtend 64).sshiftRight s).setWidth 32 = v.sshiftRight s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_sshiftRight]
  simp only [hi, decide_true, Bool.true_and, show ¬ 64 ≤ i by omega, show ¬ 32 ≤ i by omega,
    decide_false, Bool.not_false]
  have hmsb : (v.signExtend 64).msb = v.msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_signExtend]; simp
  by_cases h : s + i < 32
  · have h64 : s + i < 64 := by omega
    simp only [h, h64, ↓reduceIte, BitVec.getLsbD_signExtend, decide_true, Bool.true_and]
  · by_cases h2 : s + i < 64
    · simp only [h, h2, ↓reduceIte, BitVec.getLsbD_signExtend, decide_true, Bool.true_and]
    · simp only [h, h2, ↓reduceIte, hmsb]

/-- `arsh64 x sh` is the arithmetic shift of `x` by `sh mod 64`. -/
theorem arsh64_val (x sh : UInt64) :
    (arsh64 x sh).toBitVec = x.toBitVec.sshiftRight (sh.toNat % 2 ^ 6) := by
  rw [arsh64_mask, and63_toNat]

/-- `arsh32 x sh` is the arithmetic shift of the low half of `x` by `sh mod 32`, zero-extended. -/
theorem arsh32_val (x sh : UInt64) :
    (arsh32 x sh).toBitVec = ((x.toBitVec.setWidth 32).sshiftRight (sh.toNat % 2 ^ 5)).setWidth 64 := by
  rw [arsh32_mask, and31_toNat]

/-! ## One stage of a shift by a value -/

/-- Bit `k` of a word copied into every bit: rotate it to the top, shift arithmetically by 63. -/
def bcastOp (k : Nat) : SlabShiftOp :=
  .rsm ⟨(k + 1) % 64, Nat.mod_lt _ (by decide)⟩ 63 ⟨0, 0, 0⟩

theorem bcast_eval {k : Nat} (hk : k < 64) (x : BitVec 64) :
    (bcastOp k).eval x = if x.getLsbD k then BitVec.allOnes 64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [SlabShiftOp.getLsbD_eval _ _ _ hi]
  simp only [bcastOp, SlabShiftOp.src, MaskCode.bit, MaskCode.period]
  have h1 : (min (i + (63 : Fin 64).val) 63 + (k + 1) % 64) % 64 = k := by
    simp only [show (63 : Fin 64).val = 63 from rfl]; omega
  simp only [Fin.val_zero, Nat.pow_zero, Nat.mod_one, Nat.zero_le, decide_true, ↓reduceIte,
    Option.elim, h1]
  cases x.getLsbD k
  · simp
  · simp only [↓reduceIte, BitVec.getLsbD_allOnes, hi, decide_true]

/-- `op x` where `m` is all ones, `x` where it is zero: `x ⊕ (m ∧ (x ⊕ op x))`, one word and one
AND row (none with a constant side). -/
def stageW (op : SlabShiftOp) (m x : SlabLin) : SlabM SlabLin := do
  let u ← shiftW op x
  let v ← andL m (x.xor u)
  return x.xor v

theorem stageW_noPub (op : SlabShiftOp) (m x : SlabLin) : NoPub (stageW op m x) :=
  NoPub.bind (shiftW_noPub _ _) fun _ => NoPub.bind (andL_noPub _ _) fun _ => NoPub.pure _

theorem stageW_sound (w : Nat → BitVec 64) (op : SlabShiftOp) (m x : SlabLin) (b : Bool)
    (hm : m.eval w = if b then BitVec.allOnes 64 else 0#64) :
    SlabSound w (stageW op m x) (fun r => r.eval w = if b then op.eval (x.eval w) else x.eval w) := by
  unfold stageW
  apply (shiftW_sound w op (fun a c => op.eval_xor a c) x).step; intro u hu
  apply (andL_sound w _ _).step; intro v hv
  apply SlabSound.pure
  rw [eval_xor, hv, hm, eval_xor, hu]
  cases b
  · simp
  · simp only [↓reduceIte]
    rw [BitVec.allOnes_and, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- Stages `0 .. n - 1`: stage `j` shifts by `2 ^ j` (`sh (2 ^ j)`) where bit `j` of `y` is set. -/
def stagesW (sh : Nat → SlabShiftOp) (y : SlabLin) : Nat → SlabLin → SlabM SlabLin
  | 0, x => pure x
  | n + 1, x => do
    let x' ← stagesW sh y n x
    let m ← shiftW (bcastOp n) y
    stageW (sh (2 ^ n)) m x'

theorem stagesW_noPub (sh : Nat → SlabShiftOp) (y : SlabLin) :
    ∀ (n : Nat) (x : SlabLin), NoPub (stagesW sh y n x)
  | 0, _ => NoPub.pure _
  | n + 1, x => NoPub.bind (stagesW_noPub sh y n x) fun _ =>
      NoPub.bind (shiftW_noPub _ _) fun _ => stageW_noPub _ _ _

theorem stagesW_sound (w : Nat → BitVec 64) (sh : Nat → SlabShiftOp)
    (f : Nat → BitVec 64 → BitVec 64) (hf0 : ∀ v, f 0 v = v)
    (hadd : ∀ a b v, f b (f a v) = f (a + b) v) (hsh : ∀ s < 64, ∀ v, (sh s).eval v = f s v)
    (y x : SlabLin) :
    ∀ n, n ≤ 6 → SlabSound w (stagesW sh y n x)
      (fun r => r.eval w = f ((y.eval w).toNat % 2 ^ n) (x.eval w))
  | 0, _ => SlabSound.pure w _ (by rw [Nat.pow_zero, Nat.mod_one, hf0])
  | n + 1, hn => by
    simp only [stagesW]
    apply (stagesW_sound w sh f hf0 hadd hsh y x n (by omega)).step; intro x' hx'
    apply (shiftW_sound w _ (fun a c => (bcastOp n).eval_xor a c) y).step; intro m hm
    rw [bcast_eval (by omega)] at hm
    refine (stageW_sound w _ m x' _ hm).weaken fun r hr => ?_
    have hp : 2 ^ n < 64 := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : n ≤ 5)) (by decide)
    rw [hr, Nat.mod_pow_succ, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, hx']
    rcases Nat.mod_two_eq_zero_or_one ((y.eval w).toNat / 2 ^ n) with h | h
    · simp [h]
    · simp only [h, decide_true, ↓reduceIte, hsh _ hp, hadd, Nat.mul_one]

/-- The amount as a form whose every bit broadcast is free: `y` itself when its terms take
`bcastOp` as one operation, else `y` committed once. -/
def amountW (y : SlabLin) : SlabM SlabLin :=
  if idTerms y || (List.range 6).all fun j => (y.shift? (bcastOp j)).isSome then pure y
  else bareW y

theorem amountW_noPub (y : SlabLin) : NoPub (amountW y) := by
  unfold amountW; split
  · exact NoPub.pure _
  · exact bareW_noPub y

theorem amountW_sound (w : Nat → BitVec 64) (y : SlabLin) :
    SlabSound w (amountW y) (fun r => r.eval w = y.eval w) := by
  unfold amountW; split
  · exact SlabSound.pure w _ rfl
  · exact bareW_sound w y

/-- `x` shifted by `y mod 2 ^ n` (`sh s` the shift by the constant `s`); `bk` is `y`'s value
when it is a constant. -/
def shiftAmtW (sh : Nat → SlabShiftOp) (n : Nat) (bk : Option UInt64) (x y : SlabLin) :
    SlabM SlabLin :=
  match bk with
  | some c => shiftW (sh (c.toNat % 2 ^ n)) x
  | none => do
    let a ← amountW y
    stagesW sh a n x

theorem shiftAmtW_noPub (sh : Nat → SlabShiftOp) (n : Nat) (bk : Option UInt64) (x y : SlabLin) :
    NoPub (shiftAmtW sh n bk x y) := by
  unfold shiftAmtW; split
  · exact shiftW_noPub _ _
  · exact NoPub.bind (amountW_noPub _) fun _ => stagesW_noPub _ _ _ _

theorem shiftAmtW_sound (w : Nat → BitVec 64) (sh : Nat → SlabShiftOp)
    (f : Nat → BitVec 64 → BitVec 64) (hf0 : ∀ v, f 0 v = v)
    (hadd : ∀ a b v, f b (f a v) = f (a + b) v) (hsh : ∀ s < 64, ∀ v, (sh s).eval v = f s v)
    (n : Nat) (hn : n ≤ 6) (bk : Option UInt64) (x y : SlabLin) (b : UInt64)
    (hy : y.eval w = b.toBitVec) (hbk : ∀ c, bk = some c → b = c) :
    SlabSound w (shiftAmtW sh n bk x y) (fun r => r.eval w = f (b.toNat % 2 ^ n) (x.eval w)) := by
  cases bk with
  | some c =>
    cases hbk c rfl
    have hp : b.toNat % 2 ^ n < 64 :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos n)) (Nat.pow_le_pow_right (by decide) hn)
    exact (shiftW_sound w _ (fun a c => (sh _).eval_xor a c) x).weaken fun r hr => by
      rw [hr, hsh _ hp]

  | none =>
    apply (amountW_sound w y).step; intro a ha
    exact (stagesW_sound w sh f hf0 hadd hsh a x n hn).weaken fun r hr => by
      rw [hr, ha, hy]; rfl

/-! ## The three shifts -/

def sllSh (s : Nat) : SlabShiftOp := .sll (UInt8.ofNat s)
def srlSh (s : Nat) : SlabShiftOp := .srl (UInt8.ofNat s)
def sarSh (s : Nat) : SlabShiftOp := .sar (UInt8.ofNat s)

theorem sllSh_eval : ∀ s < 64, ∀ v : BitVec 64, (sllSh s).eval v = v <<< s :=
  fun _ h v => eval_sll' h v
theorem srlSh_eval : ∀ s < 64, ∀ v : BitVec 64, (srlSh s).eval v = v >>> s :=
  fun _ h v => eval_srl' h v
theorem sarSh_eval : ∀ s < 64, ∀ v : BitVec 64, (sarSh s).eval v = v.sshiftRight s :=
  fun _ h v => eval_sar' h v

theorem sll_add (a b : Nat) (v : BitVec 64) : v <<< a <<< b = v <<< (a + b) :=
  (BitVec.shiftLeft_add v a b).symm
theorem srl_add (a b : Nat) (v : BitVec 64) : v >>> a >>> b = v >>> (a + b) :=
  (BitVec.shiftRight_add v a b).symm
theorem sar_add (a b : Nat) (v : BitVec 64) : (v.sshiftRight a).sshiftRight b = v.sshiftRight (a + b) :=
  BitVec.sshiftRight_add.symm

theorem sllW_sound (w : Nat → BitVec 64) (n : Nat) (hn : n ≤ 6) (bk : Option UInt64)
    (x y : SlabLin) (b : UInt64) (hy : y.eval w = b.toBitVec) (hbk : ∀ c, bk = some c → b = c) :
    SlabSound w (shiftAmtW sllSh n bk x y) (fun r => r.eval w = x.eval w <<< (b.toNat % 2 ^ n)) :=
  shiftAmtW_sound w sllSh (fun s v => v <<< s) BitVec.shiftLeft_zero sll_add sllSh_eval n hn bk x y
    b hy hbk

theorem srlW_sound (w : Nat → BitVec 64) (n : Nat) (hn : n ≤ 6) (bk : Option UInt64)
    (x y : SlabLin) (b : UInt64) (hy : y.eval w = b.toBitVec) (hbk : ∀ c, bk = some c → b = c) :
    SlabSound w (shiftAmtW srlSh n bk x y) (fun r => r.eval w = x.eval w >>> (b.toNat % 2 ^ n)) :=
  shiftAmtW_sound w srlSh (fun s v => v >>> s) BitVec.ushiftRight_zero srl_add srlSh_eval n hn bk x y
    b hy hbk

theorem sarW_sound (w : Nat → BitVec 64) (n : Nat) (hn : n ≤ 6) (bk : Option UInt64)
    (x y : SlabLin) (b : UInt64) (hy : y.eval w = b.toBitVec) (hbk : ∀ c, bk = some c → b = c) :
    SlabSound w (shiftAmtW sarSh n bk x y)
      (fun r => r.eval w = (x.eval w).sshiftRight (b.toNat % 2 ^ n)) :=
  shiftAmtW_sound w sarSh (fun s v => v.sshiftRight s) (fun _ => BitVec.sshiftRight_zero) sar_add
    sarSh_eval n hn bk x y b hy hbk

end SolanaLift.Path
