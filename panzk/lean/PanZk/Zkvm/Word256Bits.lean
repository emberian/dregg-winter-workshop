-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Word256Mul

/-!
# Bit operations on multi-limb values as `SlabM` gadgets

The shifts, byte extraction, sign extension, signed comparison and leading-zero count of the
EVM, over little-endian 64-bit limbs (`linsVal`). Every soundness theorem states the value of the
result limbs as a function of the input values, for every witness that satisfies the rows.

* Bits. `testBit_linsVal` reads bit `i` of a limb list off limb `i / 64`; `linsVal_range_map`
  proves a limb list equal to a number bit by bit. The shift semantics are `shiftNat` (`shl`:
  `V <<< k mod 2 ^ L`, `shr`: `V >>> k`, `sar`: `V >>> k` with the sign bit filled in), all with
  the bit-level description `testBit_shiftNat`.
* Literal shifts (`shiftLitW`) are wiring: each output limb is one or two shifted input words. A
  limb that is neither a constant nor a bare witness word is materialized once (one row).
* Variable shifts (`shiftVarW`) are a barrel shifter: one mask row per bit of the amount, one
  multiplexer row per limb and stage, then the out-of-range case.
-/

namespace PanZk.Zkvm.Word256

open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabDsl

set_option autoImplicit false

/-! ## Bits of a limb list -/

theorem testBit_linsVal (w : Nat → BitVec 64) :
    ∀ (xs : List SlabLin) (i : Nat),
      (linsVal w xs).testBit i = ((xs.getD (i / 64) SlabLin.zero).eval w).getLsbD (i % 64)
  | [], i => by simp [linsVal, eval_zero]
  | x :: xs, i => by
    have hx := (x.eval w).isLt
    show ((x.eval w).toNat + 2 ^ 64 * linsVal w xs).testBit i = _
    rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hx]
    by_cases hi : i < 64
    · rw [ite_eq_left hi, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]; rfl
    · rw [ite_eq_right hi]
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 64 := ⟨i - 64, by omega⟩
      rw [Nat.add_sub_cancel, testBit_linsVal w xs j, Nat.add_div_right _ (by decide),
        Nat.add_mod_right]
      simp

/-- Bit `c` of limb `t`, as a bit of the value. -/
theorem limbBit (w : Nat → BitVec 64) (xs : List SlabLin) (t c : Nat) :
    ((xs.getD t SlabLin.zero).eval w).getLsbD c =
      (decide (c < 64) && (linsVal w xs).testBit (64 * t + c)) := by
  by_cases hc : c < 64
  · rw [testBit_linsVal, show (64 * t + c) / 64 = t by omega, show (64 * t + c) % 64 = c by omega]
    simp [hc]
  · simp [hc, BitVec.getLsbD_of_ge _ _ (by omega : 64 ≤ c)]

theorem getD_of_le {α : Type} {l : List α} {i : Nat} {d : α} (h : l.length ≤ i) :
    l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem getD_range_map (g : Nat → SlabLin) (n j : Nat) :
    ((List.range n).map g).getD j SlabLin.zero = if j < n then g j else SlabLin.zero := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  split
  · rename_i hj; rw [List.getElem?_range hj]; rfl
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl

/-- A limb list equals a number when every bit of every limb is the number's bit. -/
theorem linsVal_range_map (w : Nat → BitVec 64) (n : Nat) (g : Nat → SlabLin) (R : Nat)
    (hR : R < 2 ^ (64 * n))
    (h : ∀ j b, j < n → b < 64 → ((g j).eval w).getLsbD b = R.testBit (64 * j + b)) :
    linsVal w ((List.range n).map g) = R := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_linsVal, getD_range_map]
  split
  · rename_i hj
    rw [h _ _ hj (Nat.mod_lt _ (by decide)), Nat.div_add_mod]
  · rw [eval_zero, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hR
      (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp

theorem length_of_map_eval {w : Nat → BitVec 64} {xs ys : List SlabLin}
    (h : xs.map (·.eval w) = ys.map (·.eval w)) : xs.length = ys.length := by
  simpa using congrArg List.length h

/-! ## Shift operators on a word -/

def shlOp (r : Nat) : SlabShiftOp := .sll (UInt8.ofNat r)
def shrOp (r : Nat) : SlabShiftOp := .srl (UInt8.ofNat r)
def sarOp (r : Nat) : SlabShiftOp := .sar (UInt8.ofNat r)

theorem uint8_ofNat_toNat {r : Nat} (h : r < 256) : (UInt8.ofNat r).toNat = r := by
  simp; omega

theorem bit_shlOp {r : Nat} (hr : r < 64) (x : BitVec 64) (b : Nat) :
    ((shlOp r).eval x).getLsbD b = (decide (b < 64) && !decide (b < r) && x.getLsbD (b - r)) := by
  rw [shlOp, eval_sll _ _ (by rw [uint8_ofNat_toNat (by omega)]; exact hr),
    uint8_ofNat_toNat (by omega), BitVec.getLsbD_shiftLeft]

theorem bit_shrOp {r : Nat} (hr : r < 64) (x : BitVec 64) (b : Nat) :
    ((shrOp r).eval x).getLsbD b = x.getLsbD (r + b) := by
  rw [shrOp, eval_srl _ _ (by rw [uint8_ofNat_toNat (by omega)]; exact hr),
    uint8_ofNat_toNat (by omega), BitVec.getLsbD_ushiftRight]

theorem bit_sarOp {r : Nat} (hr : r < 64) (x : BitVec 64) (b : Nat) :
    ((sarOp r).eval x).getLsbD b =
      (decide (b < 64) && if r + b < 64 then x.getLsbD (r + b) else x.getLsbD 63) := by
  show (x.sshiftRight (min (UInt8.ofNat r).toNat 63)).getLsbD b = _
  rw [uint8_ofNat_toNat (by omega), Nat.min_eq_left (by omega), BitVec.getLsbD_sshiftRight,
    BitVec.msb_eq_getLsbD_last]
  by_cases h : b < 64 <;> simp [h] <;> omega

/-! ## Shiftable limbs: constants and bare witness words -/

/-- A limb a shift operator applies to: a constant or a bare witness word. -/
def Shiftable (l : SlabLin) : Prop := l.terms = [] ∨ ∃ i, l = SlabLin.word i

def isShiftable (l : SlabLin) : Bool :=
  match l with
  | ⟨_, []⟩ => true
  | ⟨c, [(_, .id)]⟩ => c == 0#64
  | _ => false

theorem shiftable_of_isShiftable {l : SlabLin} (h : isShiftable l = true) : Shiftable l := by
  rcases l with ⟨c, ts⟩
  match ts, h with
  | [], _ => exact Or.inl rfl
  | [(i, .id)], h =>
    refine Or.inr ⟨i, ?_⟩
    have hc : c = 0#64 := by simpa [isShiftable] using h
    subst hc; rfl
  | [(_, .sll _)], h => simp [isShiftable] at h
  | [(_, .srl _)], h => simp [isShiftable] at h
  | [(_, .sar _)], h => simp [isShiftable] at h
  | [(_, .rotr32 _)], h => simp [isShiftable] at h
  | [(_, .rotr64 _)], h => simp [isShiftable] at h
  | [(_, .sll32 _)], h => simp [isShiftable] at h
  | [(_, .srl32 _)], h => simp [isShiftable] at h
  | _ :: _ :: _, h => simp [isShiftable] at h

theorem shiftable_zero : Shiftable SlabLin.zero := Or.inl rfl
theorem shiftable_const (c : BitVec 64) : Shiftable (SlabLin.const c) := Or.inl rfl
theorem shiftable_word (i : Nat) : Shiftable (SlabLin.word i) := Or.inr ⟨i, rfl⟩

/-- A shift operator applied to a shiftable limb: a shifted word, or a constant. -/
def shOp (o : SlabShiftOp) (l : SlabLin) : SlabLin :=
  match l.terms with
  | [(i, _)] => SlabLin.shift i o
  | _ => SlabLin.const (o.eval l.constWord)

theorem eval_shOp (w : Nat → BitVec 64) (o : SlabShiftOp) {l : SlabLin} (h : Shiftable l) :
    (shOp o l).eval w = o.eval (l.eval w) := by
  rcases h with h | ⟨i, rfl⟩
  · rcases l with ⟨c, ts⟩
    simp only at h
    subst h
    rfl
  · show (SlabLin.shift i o).eval w = o.eval ((SlabLin.word i).eval w)
    rw [eval_shift, eval_word]

theorem shiftable_getD {ss : List SlabLin} (h : ∀ s ∈ ss, Shiftable s) (t : Nat) :
    Shiftable (ss.getD t SlabLin.zero) := by
  rw [List.getD_eq_getElem?_getD]
  cases hs : ss[t]? with
  | none => exact shiftable_zero
  | some s => exact h s (List.mem_of_getElem? hs)

/-- The limb itself when it is shiftable; otherwise a fresh word equal to it (one row). -/
def asShiftable (l : SlabLin) : SlabM SlabLin :=
  if isShiftable l then pure l else do
    let x ← allocPrivWord
    emitRow (SlabAndRow.eqLin x.lin l)
    pure x.lin

@[simp] theorem asShiftable_pubIoRev (l : SlabLin) (s : SlabSt) :
    ((asShiftable l).run s).2.pubIoRev = s.pubIoRev := by
  unfold asShiftable; split <;> rfl

theorem asShiftable_sound (w : Nat → BitVec 64) (l : SlabLin) :
    SlabSound w (asShiftable l) (fun s => Shiftable s ∧ s.eval w = l.eval w) := by
  unfold asShiftable
  split
  · exact SlabSound.pure w _ ⟨shiftable_of_isShiftable ‹_›, rfl⟩
  · apply (allocPrivWord_sound w).step; intro x _
    apply (emitRow_sound w _).step; intro _ hrow
    apply SlabSound.pure
    rw [eqLin_sat_iff] at hrow
    exact ⟨Or.inr ⟨x.idx, rfl⟩, hrow⟩

def asShiftables : List SlabLin → SlabM (List SlabLin)
  | [] => pure []
  | l :: ls => do
    let s ← asShiftable l
    let r ← asShiftables ls
    pure (s :: r)

@[simp] theorem asShiftables_pubIoRev : ∀ (ls : List SlabLin) (s : SlabSt),
    ((asShiftables ls).run s).2.pubIoRev = s.pubIoRev
  | [], _ => rfl
  | l :: ls, s => by
    simp only [asShiftables, SlabM.run_bind, SlabM.run_pure]
    rw [asShiftables_pubIoRev ls, asShiftable_pubIoRev]

theorem asShiftables_sound (w : Nat → BitVec 64) : ∀ ls : List SlabLin,
    SlabSound w (asShiftables ls)
      (fun r => (∀ s ∈ r, Shiftable s) ∧ r.map (·.eval w) = ls.map (·.eval w))
  | [] => SlabSound.pure w _ ⟨(fun _ h => nomatch h), rfl⟩
  | l :: ls => by
    unfold asShiftables
    apply (asShiftable_sound w l).step; intro s ⟨hs, he⟩
    apply (asShiftables_sound w ls).step; intro r ⟨hr, hre⟩
    apply SlabSound.pure
    refine ⟨?_, by simp only [List.map_cons, he, hre]⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hs
    · exact hr x hx

/-! ## Shift semantics on values -/

inductive ShiftMode where
  | shl
  | shr
  | sar
  deriving DecidableEq, Repr

/-- The shift of an `L`-bit value `V` by `k`: `shl` modulo `2 ^ L`, `shr` logical, `sar` with the
sign bit `L - 1` filled into the vacated high bits. -/
def shiftNat : ShiftMode → (L V k : Nat) → Nat
  | .shl, L, V, k => (V <<< k) % 2 ^ L
  | .shr, _, V, k => V >>> k
  | .sar, L, V, k => V >>> k ||| (if V.testBit (L - 1) then 2 ^ L - 2 ^ (L - k) else 0)

/-- Bit `i < L` of `shiftNat m L V k`. -/
def shiftBit : ShiftMode → (L V k i : Nat) → Bool
  | .shl, _, V, k, i => decide (k ≤ i) && V.testBit (i - k)
  | .shr, _, V, k, i => V.testBit (k + i)
  | .sar, L, V, k, i => if k + i < L then V.testBit (k + i) else V.testBit (L - 1)

theorem testBit_two_pow_sub_two_pow {L m : Nat} (h : m ≤ L) (i : Nat) :
    (2 ^ L - 2 ^ m).testBit i = (decide (m ≤ i) && decide (i < L)) := by
  have he : 2 ^ L - 2 ^ m = (2 ^ (L - m) - 1) <<< m := by
    rw [Nat.shiftLeft_eq, Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.sub_add_cancel h]
  rw [he, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases h1 : m ≤ i <;> by_cases h2 : i < L <;> simp [h1, h2] <;> omega

theorem testBit_ge_of_lt {L V : Nat} (hV : V < 2 ^ L) {j : Nat} (hj : L ≤ j) : V.testBit j = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hV (Nat.pow_le_pow_right (by decide) hj))

theorem testBit_shiftNat (m : ShiftMode) {L V : Nat} (hV : V < 2 ^ L) (k i : Nat) :
    (shiftNat m L V k).testBit i = (decide (i < L) && shiftBit m L V k i) := by
  cases m with
  | shl =>
    simp only [shiftNat, shiftBit, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, ge_iff_le]
  | shr =>
    simp only [shiftNat, shiftBit, Nat.testBit_shiftRight]
    by_cases hi : i < L
    · simp [hi]
    · simp [hi, testBit_ge_of_lt hV (show L ≤ k + i by omega)]
  | sar =>
    simp only [shiftNat, shiftBit, Nat.testBit_or, Nat.testBit_shiftRight]
    by_cases hs : V.testBit (L - 1) = true
    · rw [ite_eq_left hs, testBit_two_pow_sub_two_pow (Nat.sub_le L k)]
      by_cases h1 : k + i < L
      · simp [h1, show i < L by omega, show ¬ (L - k ≤ i) by omega]
      · rw [testBit_ge_of_lt hV (show L ≤ k + i by omega)]
        by_cases h2 : i < L
        · simp [h1, h2, hs, show L - k ≤ i by omega]
        · simp [h2]
    · rw [ite_eq_right hs, Nat.zero_testBit, Bool.or_false]
      by_cases h1 : k + i < L
      · simp [h1, show i < L by omega]
      · rw [testBit_ge_of_lt hV (show L ≤ k + i by omega)]
        simp [h1, Bool.eq_false_iff.mpr hs]

theorem shiftNat_lt (m : ShiftMode) {L V : Nat} (hV : V < 2 ^ L) (k : Nat) :
    shiftNat m L V k < 2 ^ L := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_shiftNat m hV]
  simp [show ¬ i < L by omega]

theorem shiftNat_zero (m : ShiftMode) {L V : Nat} (hV : V < 2 ^ L) : shiftNat m L V 0 = V := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_shiftNat m hV]
  by_cases hi : i < L
  · cases m <;> simp [shiftBit, hi]
  · simp [hi, testBit_ge_of_lt hV (show L ≤ i by omega)]

theorem shiftNat_add (m : ShiftMode) {L V : Nat} (hL : 0 < L) (hV : V < 2 ^ L) (a b : Nat) :
    shiftNat m L (shiftNat m L V a) b = shiftNat m L V (a + b) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_shiftNat m (shiftNat_lt m hV a), testBit_shiftNat m hV]
  by_cases hi : i < L
  · simp only [hi, decide_true, Bool.true_and]
    cases m with
    | shl =>
      simp only [shiftBit]
      rw [testBit_shiftNat _ hV]
      simp only [shiftBit]
      by_cases hb : b ≤ i
      · by_cases ha : a ≤ i - b
        · simp [hb, ha, show i - b < L by omega, show a + b ≤ i by omega,
            show i - b - a = i - (a + b) by omega]
        · simp [hb, ha, show ¬ (a + b ≤ i) by omega]
      · simp [hb, show ¬ (a + b ≤ i) by omega]
    | shr =>
      simp only [shiftBit]
      rw [testBit_shiftNat _ hV]
      simp only [shiftBit]
      by_cases hb : b + i < L
      · simp [hb, show a + (b + i) = a + b + i by omega]
      · simp [hb, testBit_ge_of_lt hV (show L ≤ a + b + i by omega)]
    | sar =>
      simp only [shiftBit]
      have hsign : (shiftNat .sar L V a).testBit (L - 1) = V.testBit (L - 1) := by
        rw [testBit_shiftNat _ hV]
        simp only [shiftBit, show L - 1 < L by omega, decide_true, Bool.true_and]
        split
        · rename_i h; rw [show a + (L - 1) = L - 1 by omega]
        · rfl
      by_cases hb : b + i < L
      · rw [ite_eq_left hb, testBit_shiftNat _ hV]
        simp only [shiftBit, hb, decide_true, Bool.true_and]
        by_cases ha : a + (b + i) < L
        · rw [ite_eq_left ha, ite_eq_left (by omega), show a + (b + i) = a + b + i by omega]
        · rw [ite_eq_right ha, ite_eq_right (by omega)]
      · rw [ite_eq_right hb, hsign, ite_eq_right (by omega)]
  · simp [hi]

/-- The value of a shift by at least `L`: zero, or all ones for `sar` of a negative value. -/
def fillNat (m : ShiftMode) (L V : Nat) : Nat :=
  if m = .sar ∧ V.testBit (L - 1) = true then 2 ^ L - 1 else 0

theorem shiftNat_of_le (m : ShiftMode) {L V : Nat} (hV : V < 2 ^ L) {k : Nat} (hk : L ≤ k) :
    shiftNat m L V k = fillNat m L V := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_shiftNat m hV]
  unfold fillNat
  by_cases hi : i < L
  · cases m with
    | shl => simp [shiftBit, show ¬ k ≤ i by omega]
    | shr => simp [shiftBit, testBit_ge_of_lt hV (show L ≤ k + i by omega)]
    | sar =>
      simp only [shiftBit, ite_eq_right (show ¬ k + i < L by omega)]
      by_cases hs : V.testBit (L - 1) = true
      · simp [hs, hi]
      · simp [Bool.eq_false_iff.mpr hs]
  · simp only [hi, decide_false, Bool.false_and]
    split
    · simp [hi]
    · simp

/-! ## Literal shifts -/

/-- Output limb `j` of the shift of the shiftable limbs `ss` by `64 q + r` (`r < 64`). -/
def outLimb (m : ShiftMode) (ss : List SlabLin) (q r j : Nat) : SlabLin :=
  let at_ := fun i => ss.getD i SlabLin.zero
  match m with
  | .shl =>
    if j < q then SlabLin.zero
    else if r = 0 then at_ (j - q)
    else if j = q then shOp (shlOp r) (at_ (j - q))
    else (shOp (shlOp r) (at_ (j - q))).xor (shOp (shrOp (64 - r)) (at_ (j - q - 1)))
  | .shr =>
    if r = 0 then at_ (j + q)
    else (shOp (shrOp r) (at_ (j + q))).xor (shOp (shlOp (64 - r)) (at_ (j + q + 1)))
  | .sar =>
    if ss.length ≤ j + q then shOp (sarOp 63) (at_ (ss.length - 1))
    else if j + q + 1 = ss.length then
      (if r = 0 then at_ (j + q) else shOp (sarOp r) (at_ (j + q)))
    else if r = 0 then at_ (j + q)
    else (shOp (shrOp r) (at_ (j + q))).xor (shOp (shlOp (64 - r)) (at_ (j + q + 1)))

/-- The limbs of `ss` shifted by `k`: linear forms, no rows. -/
def litShift (m : ShiftMode) (k : Nat) (ss : List SlabLin) : List SlabLin :=
  (List.range ss.length).map (outLimb m ss (k / 64) (k % 64))

theorem litShift_length (m : ShiftMode) (k : Nat) (ss : List SlabLin) :
    (litShift m k ss).length = ss.length := by simp [litShift]

theorem litShift_val (w : Nat → BitVec 64) (m : ShiftMode) (k : Nat) (ss : List SlabLin)
    (hs : k % 64 ≠ 0 ∨ m = .sar → ∀ s ∈ ss, Shiftable s) (hn : 0 < ss.length) :
    linsVal w (litShift m k ss) = shiftNat m (64 * ss.length) (linsVal w ss) k := by
  have hV := linsVal_lt w ss
  apply linsVal_range_map w _ _ _ (shiftNat_lt m hV k)
  intro j b hj hb
  rw [testBit_shiftNat m hV, decide_eq_true (show 64 * j + b < 64 * ss.length by omega),
    Bool.true_and]
  have hsh : k % 64 ≠ 0 ∨ m = .sar → ∀ t, Shiftable (ss.getD t SlabLin.zero) :=
    fun h => shiftable_getD (hs h)
  -- bit `c` of source limb `t`
  have src : ∀ t c, ((ss.getD t SlabLin.zero).eval w).getLsbD c =
      (decide (c < 64) && (linsVal w ss).testBit (64 * t + c)) := limbBit w ss
  have hr := Nat.mod_lt k (show 0 < 64 by decide)
  have hk : k = 64 * (k / 64) + k % 64 := (Nat.div_add_mod k 64).symm
  generalize k / 64 = q at hk
  generalize k % 64 = r at hk hr hsh
  subst hk
  generalize linsVal w ss = V at src hV
  generalize hN : ss.length = n at hj hn hV
  cases m with
  | shl =>
    simp only [outLimb, shiftBit]
    by_cases hjq : j < q
    · rw [ite_eq_left hjq, eval_zero]; simp; omega
    · rw [ite_eq_right hjq]
      by_cases hr0 : r = 0
      · subst hr0
        rw [ite_eq_left rfl, src, decide_eq_true hb, Bool.true_and, decide_eq_true (by omega),
          Bool.true_and]
        congr 1; omega
      · rw [ite_eq_right hr0]
        by_cases hjq' : j = q
        · subst hjq'
          rw [ite_eq_left rfl, eval_shOp _ _ (hsh (Or.inl hr0) _), bit_shlOp (by omega), src]
          by_cases hbr : r ≤ b
          · simp [hb, hbr, show b - r < 64 by omega, show 64 * j + r ≤ 64 * j + b by omega,
              show ¬ b < r by omega]
            congr 1; omega
          · simp [hbr, show ¬ (64 * j + r ≤ 64 * j + b) by omega]
        · rw [ite_eq_right hjq', eval_xor, BitVec.getLsbD_xor, eval_shOp _ _ (hsh (Or.inl hr0) _),
            eval_shOp _ _ (hsh (Or.inl hr0) _), bit_shlOp (by omega), bit_shrOp (by omega), src, src]
          by_cases hbr : r ≤ b
          · simp [hb, show ¬ b < r by omega, show b - r < 64 by omega, show ¬ (64 - r + b < 64) by omega,
              show 64 * q + r ≤ 64 * j + b by omega,
              show 64 * (j - q) + (b - r) = 64 * j + b - (64 * q + r) by omega]
          · simp [show b < r by omega, show 64 - r + b < 64 by omega, show 64 * q + r ≤ 64 * j + b by omega,
              show 64 * (j - q - 1) + (64 - r + b) = 64 * j + b - (64 * q + r) by omega]
  | shr =>
    simp only [outLimb, shiftBit]
    by_cases hr0 : r = 0
    · subst hr0
      rw [ite_eq_left rfl, src, decide_eq_true hb, Bool.true_and]
      congr 1; omega
    · rw [ite_eq_right hr0, eval_xor, BitVec.getLsbD_xor, eval_shOp _ _ (hsh (Or.inl hr0) _),
        eval_shOp _ _ (hsh (Or.inl hr0) _), bit_shrOp (by omega), bit_shlOp (by omega), src, src]
      by_cases hbr : r + b < 64
      · simp [hb, hbr, show b < 64 - r by omega,
          show 64 * (j + q) + (r + b) = 64 * q + r + (64 * j + b) by omega]
      · simp [hb, hbr, show ¬ b < 64 - r by omega, show b - (64 - r) < 64 by omega,
          show 64 * (j + q + 1) + (b - (64 - r)) = 64 * q + r + (64 * j + b) by omega]
  | sar =>
    simp only [outLimb, shiftBit, hN]
    by_cases htop : n ≤ j + q
    · rw [ite_eq_left htop, eval_shOp _ _ (hsh (Or.inr rfl) _), bit_sarOp (by omega), src, src]
      rw [ite_eq_right (show ¬ (64 * q + r + (64 * j + b) < 64 * n) by omega)]
      by_cases hb0 : 63 + b < 64
      · simp [hb, hb0, show 64 * (n - 1) + (63 + b) = 64 * n - 1 by omega]
      · simp [hb, hb0, show 64 * (n - 1) + 63 = 64 * n - 1 by omega]
    · rw [ite_eq_right htop]
      by_cases hlast : j + q + 1 = n
      · rw [ite_eq_left hlast]
        by_cases hr0 : r = 0
        · subst hr0
          rw [ite_eq_left rfl, src, decide_eq_true hb, Bool.true_and,
            ite_eq_left (show 64 * q + 0 + (64 * j + b) < 64 * n by omega)]
          congr 1; omega
        · rw [ite_eq_right hr0, eval_shOp _ _ (hsh (Or.inr rfl) _), bit_sarOp (by omega), src, src]
          by_cases hbr : r + b < 64
          · simp [hb, hbr, show 64 * q + r + (64 * j + b) < 64 * n by omega,
              show 64 * (j + q) + (r + b) = 64 * q + r + (64 * j + b) by omega]
          · simp [hb, hbr, show ¬ (64 * q + r + (64 * j + b) < 64 * n) by omega,
              show 64 * (j + q) + 63 = 64 * n - 1 by omega]
      · rw [ite_eq_right hlast,
          ite_eq_left (show 64 * q + r + (64 * j + b) < 64 * n by omega)]
        by_cases hr0 : r = 0
        · subst hr0
          rw [ite_eq_left rfl, src, decide_eq_true hb, Bool.true_and]
          congr 1; omega
        · rw [ite_eq_right hr0, eval_xor, BitVec.getLsbD_xor, eval_shOp _ _ (hsh (Or.inr rfl) _),
            eval_shOp _ _ (hsh (Or.inr rfl) _), bit_shrOp (by omega), bit_shlOp (by omega), src, src]
          by_cases hbr : r + b < 64
          · simp [hb, hbr, show b < 64 - r by omega,
              show 64 * (j + q) + (r + b) = 64 * q + r + (64 * j + b) by omega]
          · simp [hb, hbr, show ¬ b < 64 - r by omega, show b - (64 - r) < 64 by omega,
              show 64 * (j + q + 1) + (b - (64 - r)) = 64 * q + r + (64 * j + b) by omega]

/-! ## Literal shift gadget -/

/-- Whether a shift by `64 q + r` of `n` limbs reads limb `t`. -/
def needLimb (m : ShiftMode) (n q t : Nat) : Bool :=
  match m with
  | .shl => decide (t + q < n)
  | .shr => decide (q ≤ t)
  | .sar => decide (q ≤ t) || decide (t + 1 = n)

/-- The limbs a shift by `k` reads, the others replaced by zero (so they are never
materialized). -/
def prepLimbs (m : ShiftMode) (k : Nat) (xs : List SlabLin) : List SlabLin :=
  (List.range xs.length).map fun t =>
    if needLimb m xs.length (k / 64) t then xs.getD t SlabLin.zero else SlabLin.zero

theorem prepLimbs_length (m : ShiftMode) (k : Nat) (xs : List SlabLin) :
    (prepLimbs m k xs).length = xs.length := by simp [prepLimbs]

theorem testBit_prepLimbs (w : Nat → BitVec 64) (m : ShiftMode) (k : Nat) (xs : List SlabLin)
    (i : Nat) :
    (linsVal w (prepLimbs m k xs)).testBit i =
      (needLimb m xs.length (k / 64) (i / 64) && (linsVal w xs).testBit i) := by
  rw [testBit_linsVal, testBit_linsVal, prepLimbs, getD_range_map]
  by_cases ht : i / 64 < xs.length
  · rw [ite_eq_left ht]
    cases needLimb m xs.length (k / 64) (i / 64) <;> simp [eval_zero]
  · rw [ite_eq_right ht, getD_of_le (by omega)]
    simp [eval_zero]

/-- A shift by `k` depends only on the limbs `needLimb` names. -/
theorem shiftNat_prep (m : ShiftMode) {n V P : Nat} (hn : 0 < n) (hV : V < 2 ^ (64 * n))
    (hP : P < 2 ^ (64 * n)) (k : Nat)
    (h : ∀ i, P.testBit i = (needLimb m n (k / 64) (i / 64) && V.testBit i)) :
    shiftNat m (64 * n) P k = shiftNat m (64 * n) V k := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_shiftNat m hP, testBit_shiftNat m hV]
  by_cases hi : i < 64 * n
  · simp only [hi, decide_true, Bool.true_and]
    cases m with
    | shl =>
      simp only [shiftBit]
      by_cases hk : k ≤ i
      · rw [h, show needLimb .shl n (k / 64) ((i - k) / 64) = true by
          simp [needLimb]; omega]
        simp
      · simp [hk]
    | shr =>
      simp only [shiftBit]
      rw [h, show needLimb .shr n (k / 64) ((k + i) / 64) = true by simp [needLimb]; omega]
      simp
    | sar =>
      simp only [shiftBit]
      split
      · rw [h, show needLimb .sar n (k / 64) ((k + i) / 64) = true by simp [needLimb]; omega]
        simp
      · rw [h, show needLimb .sar n (k / 64) ((64 * n - 1) / 64) = true by
          simp [needLimb]; omega]
        simp
  · simp [hi]

/-- The limbs `prepLimbs m k xs`, made shiftable where the shift applies an operator to them. -/
def prepShiftablesW (m : ShiftMode) (k : Nat) (xs : List SlabLin) : SlabM (List SlabLin) :=
  if k % 64 = 0 ∧ m ≠ .sar then pure (prepLimbs m k xs) else asShiftables (prepLimbs m k xs)

@[simp] theorem prepShiftablesW_pubIoRev (m : ShiftMode) (k : Nat) (xs : List SlabLin)
    (s : SlabSt) : ((prepShiftablesW m k xs).run s).2.pubIoRev = s.pubIoRev := by
  unfold prepShiftablesW; split <;> simp

theorem prepShiftablesW_sound (w : Nat → BitVec 64) (m : ShiftMode) (k : Nat) (xs : List SlabLin) :
    SlabSound w (prepShiftablesW m k xs) (fun ss => (k % 64 ≠ 0 ∨ m = .sar → ∀ s ∈ ss, Shiftable s) ∧
      ss.map (·.eval w) = (prepLimbs m k xs).map (·.eval w)) := by
  unfold prepShiftablesW
  split
  · rename_i hk
    exact SlabSound.pure w _ ⟨fun h => by cases m <;> simp_all, rfl⟩
  · exact (asShiftables_sound w _).weaken fun ss ⟨hs, he⟩ => ⟨fun _ => hs, he⟩

/-- The limbs of the shift of `xs` by the literal `k`. Wiring: no rows when the limbs read are
constants or bare words, otherwise one row per limb read (a shift by a multiple of `64` of
`shl`/`shr` reads no limb as a word and never adds a row). -/
def shiftLitW (m : ShiftMode) (k : Nat) (xs : List SlabLin) : SlabM (List SlabLin) := do
  let ss ← prepShiftablesW m k xs
  pure (litShift m k ss)

@[simp] theorem shiftLitW_pubIoRev (m : ShiftMode) (k : Nat) (xs : List SlabLin) (s : SlabSt) :
    ((shiftLitW m k xs).run s).2.pubIoRev = s.pubIoRev := by
  simp [shiftLitW]

theorem shiftLitW_sound (w : Nat → BitVec 64) (m : ShiftMode) (k : Nat) (xs : List SlabLin)
    (hn : 0 < xs.length) :
    SlabSound w (shiftLitW m k xs) (fun r => r.length = xs.length ∧
      linsVal w r = shiftNat m (64 * xs.length) (linsVal w xs) k) := by
  have hprep : shiftNat m (64 * xs.length) (linsVal w (prepLimbs m k xs)) k =
      shiftNat m (64 * xs.length) (linsVal w xs) k := by
    apply shiftNat_prep m hn (linsVal_lt w xs)
    · have := linsVal_lt w (prepLimbs m k xs); rwa [prepLimbs_length] at this
    · exact testBit_prepLimbs w m k xs
  unfold shiftLitW
  apply (prepShiftablesW_sound w m k xs).step; intro ss ⟨hs, he⟩
  have hl : ss.length = xs.length := by rw [length_of_map_eval he, prepLimbs_length]
  apply SlabSound.pure
  refine ⟨by rw [litShift_length, hl], ?_⟩
  rw [litShift_val w m k ss hs (by omega), hl, linsVal_congr w he, hprep]

/-! ## Multiplexer rows -/

theorem allOnes_ne_zero : BitVec.allOnes 64 ≠ 0#64 := by decide

theorem mux_val {m t f d : BitVec 64} (h : (m &&& (t ^^^ f)) ^^^ (d ^^^ f) = 0#64)
    (hm : m = BitVec.allOnes 64 ∨ m = 0#64) : d = if m = BitVec.allOnes 64 then t else f := by
  have h' := BitVec.xor_eq_zero_iff.1 h
  rcases hm with rfl | rfl
  · rw [ite_eq_left rfl]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := congrArg (·.getLsbD i) h'
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, hi,
      decide_true, Bool.true_and] at this
    revert this
    cases t.getLsbD i <;> cases f.getLsbD i <;> cases d.getLsbD i <;> simp
  · rw [ite_eq_right (Ne.symm allOnes_ne_zero)]
    apply BitVec.eq_of_getLsbD_eq; intro i _
    have := congrArg (·.getLsbD i) h'
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero, Bool.false_and] at this
    revert this
    cases f.getLsbD i <;> cases d.getLsbD i <;> simp

/-- `t` where the mask `m` is all ones and `f` where it is zero, limb by limb: one row and one
word per limb. -/
def muxW (m : SlabLin) : List SlabLin → List SlabLin → SlabM (List SlabLin)
  | t :: ts, f :: fs => do
    let d ← allocPrivWord
    emitRow ⟨m, t.xor f, d.lin.xor f⟩
    let r ← muxW m ts fs
    pure (d.lin :: r)
  | _, _ => pure []

@[simp] theorem muxW_pubIoRev (m : SlabLin) : ∀ (ts fs : List SlabLin) (s : SlabSt),
    ((muxW m ts fs).run s).2.pubIoRev = s.pubIoRev
  | t :: ts, f :: fs, s => by
    simp only [muxW, SlabM.run_bind, SlabM.run_pure]
    rw [muxW_pubIoRev m ts fs]; rfl
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl

theorem muxW_sound (w : Nat → BitVec 64) (m : SlabLin)
    (hm : m.eval w = BitVec.allOnes 64 ∨ m.eval w = 0#64) :
    ∀ (ts fs : List SlabLin), ts.length = fs.length →
      SlabSound w (muxW m ts fs) (fun r => (∀ s ∈ r, Shiftable s) ∧
        r.map (·.eval w) = if m.eval w = BitVec.allOnes 64 then ts.map (·.eval w)
          else fs.map (·.eval w))
  | [], [], _ => SlabSound.pure w _ ⟨(fun _ h => nomatch h), by split <;> rfl⟩
  | t :: ts, f :: fs, hl => by
    unfold muxW
    apply (allocPrivWord_sound w).step; intro d _
    apply (emitRow_sound w _).step; intro _ hrow
    apply (muxW_sound w m hm ts fs (by simpa using hl)).step; intro r ⟨hs, hr⟩
    apply SlabSound.pure
    simp only [SlabAndRow.Sat, eval_xor, WWord.eval_lin] at hrow
    have hd := mux_val hrow hm
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Or.inr ⟨d.idx, rfl⟩
      · exact hs x hx
    · simp only [List.map_cons, WWord.eval_lin, hd, hr]
      split <;> rfl
  | [], _ :: _, hl => by simp at hl
  | _ :: _, [], hl => by simp at hl

/-! ## Barrel shifter -/

/-- The stages `(mask, amount)` in order: each shifts by its amount where its mask is all ones. -/
def barrelW (m : ShiftMode) : List (SlabLin × Nat) → List SlabLin → SlabM (List SlabLin)
  | [], cur => pure cur
  | (mk, a) :: rest, cur => do
    let nxt ← muxW mk (litShift m a cur) cur
    barrelW m rest nxt

@[simp] theorem barrelW_pubIoRev (m : ShiftMode) : ∀ (st : List (SlabLin × Nat))
    (cur : List SlabLin) (s : SlabSt), ((barrelW m st cur).run s).2.pubIoRev = s.pubIoRev
  | [], _, _ => rfl
  | (mk, a) :: rest, cur, s => by
    simp only [barrelW, SlabM.run_bind]
    rw [barrelW_pubIoRev m rest, muxW_pubIoRev]

/-- The total amount the stages whose mask is all ones shift by. -/
def maskSum (w : Nat → BitVec 64) : List (SlabLin × Nat) → Nat
  | [] => 0
  | (mk, a) :: rest => (if mk.eval w = BitVec.allOnes 64 then a else 0) + maskSum w rest

theorem barrelW_sound (w : Nat → BitVec 64) (m : ShiftMode) :
    ∀ (st : List (SlabLin × Nat)), (∀ p ∈ st, p.1.eval w = BitVec.allOnes 64 ∨ p.1.eval w = 0#64) →
      ∀ (cur : List SlabLin), (∀ s ∈ cur, Shiftable s) → 0 < cur.length →
      SlabSound w (barrelW m st cur) (fun r => (∀ s ∈ r, Shiftable s) ∧ r.length = cur.length ∧
        linsVal w r = shiftNat m (64 * cur.length) (linsVal w cur) (maskSum w st))
  | [], _, cur, hs, hn => SlabSound.pure w _ ⟨hs, rfl, by
      rw [maskSum, shiftNat_zero m (linsVal_lt w cur)]⟩
  | (mk, a) :: rest, hmask, cur, hs, hn => by
    unfold barrelW
    have hm := hmask _ (List.mem_cons_self ..)
    apply (muxW_sound w mk hm _ _ (litShift_length m a cur)).step; intro nxt ⟨hs', he⟩
    have hl : nxt.length = cur.length := by
      have := congrArg List.length he
      split at this <;> simpa [litShift_length] using this
    have hval : linsVal w nxt = shiftNat m (64 * cur.length) (linsVal w cur)
        (if mk.eval w = BitVec.allOnes 64 then a else 0) := by
      split
      · rename_i h
        rw [ite_eq_left h] at he
        rw [linsVal_congr w he, litShift_val w m a cur (fun _ => hs) hn]
      · rename_i h
        rw [ite_eq_right h] at he
        rw [linsVal_congr w he, shiftNat_zero m (linsVal_lt w cur)]
    apply (barrelW_sound w m rest (fun p hp => hmask p (List.mem_cons_of_mem _ hp)) nxt hs'
      (by omega)).weaken
    intro r ⟨hr, hrl, hrv⟩
    refine ⟨hr, by rw [hrl, hl], ?_⟩
    rw [hrv, hl, hval, shiftNat_add m (by omega) (linsVal_lt w cur)]
    rfl

/-! ## Bit masks of a word -/

theorem sarOp63_eval (v : BitVec 64) :
    (sarOp 63).eval v = if v.getLsbD 63 then BitVec.allOnes 64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [bit_sarOp (by decide), decide_eq_true hi, Bool.true_and]
  have h : (if 63 + i < 64 then v.getLsbD (63 + i) else v.getLsbD 63) = v.getLsbD 63 := by
    split
    · rw [show 63 + i = 63 by omega]
    · rfl
  rw [h]
  cases v.getLsbD 63
  · simp
  · rw [ite_eq_left rfl, BitVec.getLsbD_allOnes, decide_eq_true hi]

/-- All ones when bit `k` of the shiftable limb `a` is set, else zero: one row (none for a
constant). -/
def bitMaskW (a : SlabLin) (k : Nat) : SlabM SlabLin :=
  if a.terms = [] then
    pure (SlabLin.const (if a.constWord.getLsbD k then BitVec.allOnes 64 else 0#64))
  else do
    let t ← allocPrivWord
    emitRow (SlabAndRow.eqLin t.lin (shOp (shlOp (63 - k)) a))
    pure (SlabLin.shift t.idx (sarOp 63))

@[simp] theorem bitMaskW_pubIoRev (a : SlabLin) (k : Nat) (s : SlabSt) :
    ((bitMaskW a k).run s).2.pubIoRev = s.pubIoRev := by
  unfold bitMaskW; split <;> rfl

theorem bitMaskW_sound (w : Nat → BitVec 64) {a : SlabLin} (ha : Shiftable a) {k : Nat}
    (hk : k < 64) :
    SlabSound w (bitMaskW a k)
      (fun m => m.eval w = if (a.eval w).getLsbD k then BitVec.allOnes 64 else 0#64) := by
  unfold bitMaskW
  split
  · rename_i h
    apply SlabSound.pure
    rcases a with ⟨c, ts⟩
    simp only at h
    subst h
    rfl
  · apply (allocPrivWord_sound w).step; intro t _
    apply (emitRow_sound w _).step; intro _ hrow
    apply SlabSound.pure
    rw [eqLin_sat_iff, WWord.eval_lin, eval_shOp _ _ ha] at hrow
    rw [eval_shift, sarOp63_eval, show w t.idx = t.val w from rfl, hrow, bit_shlOp (by omega)]
    simp [show ¬ (63 < 63 - k) by omega, show 63 - (63 - k) = k by omega]

/-- Masks for bits `k` of the shiftable limb `a`, complemented when `neg`, paired with amounts. -/
def maskStagesW (a : SlabLin) (neg : Bool) : List (Nat × Nat) → SlabM (List (SlabLin × Nat))
  | [] => pure []
  | (k, amt) :: rest => do
    let mk ← bitMaskW a k
    let r ← maskStagesW a neg rest
    pure ((if neg then mk.xor (SlabLin.const (BitVec.allOnes 64)) else mk, amt) :: r)

@[simp] theorem maskStagesW_pubIoRev (a : SlabLin) (neg : Bool) : ∀ (ks : List (Nat × Nat))
    (s : SlabSt), ((maskStagesW a neg ks).run s).2.pubIoRev = s.pubIoRev
  | [], _ => rfl
  | (k, amt) :: rest, s => by
    simp only [maskStagesW, SlabM.run_bind, SlabM.run_pure]
    rw [maskStagesW_pubIoRev a neg rest, bitMaskW_pubIoRev]

/-- The sum of the amounts whose bit (complemented when `neg`) is set. -/
def bitsSum (v : BitVec 64) (neg : Bool) : List (Nat × Nat) → Nat
  | [] => 0
  | (k, amt) :: rest => (if (v.getLsbD k ^^ neg) = true then amt else 0) + bitsSum v neg rest

theorem maskStagesW_sound (w : Nat → BitVec 64) {a : SlabLin} (ha : Shiftable a) (neg : Bool) :
    ∀ ks : List (Nat × Nat), (∀ p ∈ ks, p.1 < 64) →
      SlabSound w (maskStagesW a neg ks) (fun r =>
        (∀ p ∈ r, p.1.eval w = BitVec.allOnes 64 ∨ p.1.eval w = 0#64) ∧
        maskSum w r = bitsSum (a.eval w) neg ks)
  | [], _ => SlabSound.pure w _ ⟨(fun _ h => nomatch h), rfl⟩
  | (k, amt) :: rest, hk => by
    unfold maskStagesW
    apply (bitMaskW_sound w ha (hk _ (List.mem_cons_self ..))).step; intro mk hmk
    apply (maskStagesW_sound w ha neg rest (fun p hp => hk p (List.mem_cons_of_mem _ hp))).step
    intro r ⟨hr, hsum⟩
    apply SlabSound.pure
    have hev : (if neg then mk.xor (SlabLin.const (BitVec.allOnes 64)) else mk).eval w =
        if (a.eval w).getLsbD k ^^ neg then BitVec.allOnes 64 else 0#64 := by
      cases neg <;> cases hb : (a.eval w).getLsbD k <;>
        simp [hmk, hb, eval_xor, eval_const]
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · rw [hev]; split
        · exact Or.inl rfl
        · exact Or.inr rfl
      · exact hr p hp
    · simp only [maskSum, bitsSum, hev, hsum]
      split
      · rw [ite_eq_left rfl]
      · rw [ite_eq_right (Ne.symm allOnes_ne_zero)]

/-- The stages of a shift by bits `0 .. nb - 1`, amount `c * 2 ^ k` for bit `k`. -/
def powStages (c nb : Nat) : List (Nat × Nat) := (List.range nb).map fun k => (k, c * 2 ^ k)

theorem bitsSum_append (v : BitVec 64) (neg : Bool) (xs ys : List (Nat × Nat)) :
    bitsSum v neg (xs ++ ys) = bitsSum v neg xs + bitsSum v neg ys := by
  induction xs with
  | nil => simp [bitsSum]
  | cons p xs ih => obtain ⟨k, a⟩ := p; simp only [List.cons_append, bitsSum, ih]; omega

theorem bitsSum_scale (v : BitVec 64) (neg : Bool) (c : Nat) : ∀ ks : List Nat,
    bitsSum v neg (ks.map fun k => (k, c * 2 ^ k)) = c * bitsSum v neg (ks.map fun k => (k, 2 ^ k))
  | [] => by simp [bitsSum]
  | k :: ks => by
    simp only [List.map_cons, bitsSum, bitsSum_scale v neg c ks]
    split <;> simp [Nat.mul_add]

theorem bitsSum_pow (v : BitVec 64) (neg : Bool) : ∀ nb : Nat,
    bitsSum v neg ((List.range nb).map fun k => (k, 2 ^ k)) =
      if neg then 2 ^ nb - 1 - v.toNat % 2 ^ nb else v.toNat % 2 ^ nb
  | 0 => by cases neg <;> simp [bitsSum, Nat.mod_one]
  | nb + 1 => by
    rw [List.range_succ, List.map_append, bitsSum_append, bitsSum_pow v neg nb]
    simp only [List.map_cons, List.map_nil, bitsSum, Nat.add_zero]
    have hm := Nat.mod_pow_succ (x := v.toNat) (b := 2) (k := nb)
    have hb : v.getLsbD nb = decide (v.toNat / 2 ^ nb % 2 = 1) := by
      rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    have hlt : v.toNat % 2 ^ nb < 2 ^ nb := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hp : 2 ^ (nb + 1) = 2 ^ nb * 2 := by rw [Nat.pow_succ]
    rw [hb, hm, hp]
    generalize v.toNat % 2 ^ nb = X at *
    generalize 2 ^ nb = P at *
    rcases Nat.mod_two_eq_zero_or_one (v.toNat / P) with h | h <;> rw [h] <;> cases neg <;>
      simp <;> omega

theorem bitsSum_powStages (v : BitVec 64) (neg : Bool) (c nb : Nat) :
    bitsSum v neg (powStages c nb) =
      c * (if neg then 2 ^ nb - 1 - v.toNat % 2 ^ nb else v.toNat % 2 ^ nb) := by
  rw [powStages, bitsSum_scale, bitsSum_pow]

/-! ## Zero tests -/

/-- A linear form that is zero exactly when every limb of `as` is: one AND row per limb after
the first. -/
def orLins : List SlabLin → SlabM SlabLin
  | [] => pure SlabLin.zero
  | [a] => pure a
  | a :: b :: rest => do
    let r ← orLins (b :: rest)
    let u ← allocPrivWord
    emitRow ⟨a, r, u.lin⟩
    pure ((a.xor r).xor u.lin)

@[simp] theorem orLins_pubIoRev : ∀ (as : List SlabLin) (s : SlabSt),
    ((orLins as).run s).2.pubIoRev = s.pubIoRev
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, s => by
    simp only [orLins, SlabM.run_bind, SlabM.run_pure, emitRow_pubIoRev, allocPrivWord_pubIoRev]
    exact orLins_pubIoRev (b :: rest) s

theorem orLins_sound (w : Nat → BitVec 64) : ∀ as : List SlabLin,
    SlabSound w (orLins as) (fun r => (r.eval w = 0#64 ↔ ∀ a ∈ as, a.eval w = 0#64))
  | [] => SlabSound.pure w _ (by simp [eval_zero])
  | [a] => SlabSound.pure w _ (by simp)
  | a :: b :: rest => by
    unfold orLins
    apply (orLins_sound w (b :: rest)).step; intro r hr
    apply (allocPrivWord_sound w).step; intro u _
    apply (emitRow_sound w _).step; intro _ hrow
    apply SlabSound.pure
    have hu : u.val w = a.eval w &&& r.eval w := by
      have := hrow
      simp only [SlabAndRow.Sat, WWord.eval_lin] at this
      exact (BitVec.xor_eq_zero_iff.1 this).symm
    rw [eval_xor, eval_xor, WWord.eval_lin, hu, ← or_eq_xor_and, BitVec.or_eq_zero_iff, hr]
    simp

/-- All ones when the linear form is non-zero, else zero: one carry row. -/
def nzMaskW (l : SlabLin) : SlabM SlabLin := do
  let c ← allocPrivWord
  emitRow (carryRow l (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero c.idx)
  pure (SlabLin.shift c.idx (sarOp 63))

@[simp] theorem nzMaskW_pubIoRev (l : SlabLin) (s : SlabSt) :
    ((nzMaskW l).run s).2.pubIoRev = s.pubIoRev := rfl

theorem nzMaskW_sound (w : Nat → BitVec 64) (l : SlabLin) :
    SlabSound w (nzMaskW l)
      (fun m => m.eval w = if l.eval w = 0#64 then 0#64 else BitVec.allOnes 64) := by
  unfold nzMaskW
  apply (allocPrivWord_sound w).step; intro c _
  apply (emitRow_sound w _).step; intro _ hrow
  apply SlabSound.pure
  have hc := (carryRow_spec (by rw [eval_zero]; exact zero_bits) hrow).1
  rw [eval_const, eval_zero, show ((0#64).getLsbD 0).toNat = 0 from rfl,
    BitVec.toNat_allOnes, Nat.add_zero] at hc
  rw [eval_shift, sarOp63_eval]
  have h63 : (w c.idx).getLsbD 63 = decide (2 ^ 64 ≤ (l.eval w).toNat + (2 ^ 64 - 1)) := by
    have hm : (w c.idx >>> 63).toNat = ((w c.idx).getLsbD 63).toNat := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← BitVec.testBit_toNat,
        Nat.testBit_eq_decide_div_mod_eq]
      have := (w c.idx).isLt
      have : (w c.idx).toNat / 2 ^ 63 < 2 := by omega
      by_cases hh : (w c.idx).toNat / 2 ^ 63 % 2 = 1 <;> simp [hh] <;> omega
    rw [hm] at hc
    split at hc
    · rename_i h; rw [decide_eq_true h]
      cases hb : (w c.idx).getLsbD 63 <;> simp_all
    · rename_i h; rw [decide_eq_false h]
      cases hb : (w c.idx).getLsbD 63 <;> simp_all
  rw [h63]
  by_cases hz : l.eval w = 0#64
  · simp [hz]
  · have hpos : 0 < (l.eval w).toNat := by
      rcases Nat.eq_zero_or_pos (l.eval w).toNat with h0 | h0
      · exact absurd (BitVec.eq_of_toNat_eq h0) hz
      · exact h0
    simp [hz, show 2 ^ 64 ≤ (l.eval w).toNat + (2 ^ 64 - 1) by omega]

theorem linsVal_cons_split (w : Nat → BitVec 64) (as : List SlabLin) :
    linsVal w as = ((as.headD SlabLin.zero).eval w).toNat + 2 ^ 64 * linsVal w as.tail := by
  cases as with
  | nil => simp [linsVal, eval_zero]
  | cons a as => rfl

/-- All ones when the value of `as` is at least `2 ^ nb`, else zero (`a0` the shiftable first
limb of `as`, `nb < 64`): one row per non-constant-zero limb, then one carry row. -/
def geMaskW (a0 : SlabLin) (rest : List SlabLin) (nb : Nat) : SlabM SlabLin := do
  let o ← orLins (shOp (shrOp nb) a0 :: rest.filter fun l => !(l.terms.isEmpty && l.constWord == 0#64))
  nzMaskW o

@[simp] theorem geMaskW_pubIoRev (a0 : SlabLin) (rest : List SlabLin) (nb : Nat) (s : SlabSt) :
    ((geMaskW a0 rest nb).run s).2.pubIoRev = s.pubIoRev := by
  simp [geMaskW]

theorem geMaskW_sound (w : Nat → BitVec 64) {a0 : SlabLin} (ha : Shiftable a0) (rest : List SlabLin)
    {nb : Nat} (hnb : nb < 64) :
    SlabSound w (geMaskW a0 rest nb) (fun m => m.eval w =
      if (a0.eval w).toNat + 2 ^ 64 * linsVal w rest < 2 ^ nb then 0#64 else BitVec.allOnes 64) := by
  unfold geMaskW
  apply (orLins_sound w _).step; intro o ho
  apply (nzMaskW_sound w o).weaken; intro m hm
  rw [hm]
  have hiff : o.eval w = 0#64 ↔ (a0.eval w).toNat + 2 ^ 64 * linsVal w rest < 2 ^ nb := by
    rw [ho, List.forall_mem_cons, eval_shOp _ _ ha]
    have hf : (∀ a ∈ rest.filter (fun l => !(l.terms.isEmpty && l.constWord == 0#64)),
        a.eval w = 0#64) ↔ linsVal w rest = 0 := by
      rw [linsVal_eq_zero]
      constructor
      · intro h a ha'
        by_cases hp : (!(a.terms.isEmpty && a.constWord == 0#64)) = true
        · exact h a (List.mem_filter.2 ⟨ha', hp⟩)
        · rcases a with ⟨c, ts⟩
          simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, List.isEmpty_iff,
            beq_iff_eq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          rfl
      · intro h a ha'
        exact h a (List.mem_filter.1 ha').1
    rw [hf]
    have hs : (shrOp nb).eval (a0.eval w) = 0#64 ↔ (a0.eval w).toNat < 2 ^ nb := by
      rw [shrOp, eval_srl _ _ (by rw [uint8_ofNat_toNat (by omega)]; exact hnb),
        uint8_ofNat_toNat (by omega), ← BitVec.toNat_inj, BitVec.toNat_ushiftRight,
        BitVec.toNat_zero, Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]
    rw [hs]
    have h2 : 2 ^ nb ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    constructor
    · rintro ⟨h1, h2'⟩; rw [h2']; omega
    · intro h
      refine ⟨by omega, ?_⟩
      rcases Nat.eq_zero_or_pos (linsVal w rest) with h0 | h0
      · exact h0
      · have : 2 ^ 64 ≤ 2 ^ 64 * linsVal w rest := Nat.le_mul_of_pos_right _ h0
        omega
  by_cases h : (a0.eval w).toNat + 2 ^ 64 * linsVal w rest < 2 ^ nb
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]

/-! ## Variable shifts -/

/-- The limbs of a shift by at least the width: zero, or the sign of `cur` for `sar`. -/
def fillLins (m : ShiftMode) (cur : List SlabLin) : List SlabLin :=
  match m with
  | .sar => List.replicate cur.length (shOp (sarOp 63) (cur.getD (cur.length - 1) SlabLin.zero))
  | _ => List.replicate cur.length SlabLin.zero

theorem fillLins_length (m : ShiftMode) (cur : List SlabLin) :
    (fillLins m cur).length = cur.length := by
  cases m <;> simp [fillLins]

theorem linsVal_replicate (w : Nat → BitVec 64) (l : SlabLin)
    (hl : l.eval w = BitVec.allOnes 64 ∨ l.eval w = 0#64) : ∀ n,
    linsVal w (List.replicate n l) = if l.eval w = BitVec.allOnes 64 then 2 ^ (64 * n) - 1 else 0
  | 0 => by simp [linsVal]
  | n + 1 => by
    rw [List.replicate_succ]
    show (l.eval w).toNat + 2 ^ 64 * linsVal w (List.replicate n l) = _
    rw [linsVal_replicate w l hl n, pow64_succ]
    rcases hl with h | h
    · rw [h, ite_eq_left rfl, ite_eq_left rfl, BitVec.toNat_allOnes]
      have hp := Nat.two_pow_pos (64 * n)
      generalize 2 ^ (64 * n) = P at *
      have : 2 ^ 64 * (P - 1) = 2 ^ 64 * P - 2 ^ 64 := Nat.mul_sub_one _ _
      have : 2 ^ 64 ≤ 2 ^ 64 * P := Nat.le_mul_of_pos_right _ hp
      omega
    · rw [h, ite_eq_right (Ne.symm allOnes_ne_zero), ite_eq_right (Ne.symm allOnes_ne_zero)]
      rfl

theorem testBit_top {L V : Nat} (hL : 0 < L) (hV : V < 2 ^ L) :
    V.testBit (L - 1) = decide (2 ^ (L - 1) ≤ V) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hp : 2 ^ L = 2 * 2 ^ (L - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hq : V / 2 ^ (L - 1) < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hp]; exact hV)
  by_cases h : 2 ^ (L - 1) ≤ V
  · have : 1 ≤ V / 2 ^ (L - 1) := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (by omega)
    simp [h]; omega
  · have : V / 2 ^ (L - 1) = 0 := Nat.div_eq_of_lt (by omega)
    simp [h, this]

theorem linsVal_fillLins (w : Nat → BitVec 64) (m : ShiftMode) (cur : List SlabLin)
    (hs : ∀ s ∈ cur, Shiftable s) (hn : 0 < cur.length) :
    linsVal w (fillLins m cur) = fillNat m (64 * cur.length) (linsVal w cur) := by
  cases m with
  | sar =>
    have he : (shOp (sarOp 63) (cur.getD (cur.length - 1) SlabLin.zero)).eval w =
        if (linsVal w cur).testBit (64 * cur.length - 1) then BitVec.allOnes 64 else 0#64 := by
      rw [eval_shOp _ _ (shiftable_getD hs _), sarOp63_eval, limbBit,
        show 64 * (cur.length - 1) + 63 = 64 * cur.length - 1 by omega]
      rfl
    have hl : (shOp (sarOp 63) (cur.getD (cur.length - 1) SlabLin.zero)).eval w =
        BitVec.allOnes 64 ∨ (shOp (sarOp 63) (cur.getD (cur.length - 1) SlabLin.zero)).eval w = 0#64 := by
      rw [he]; split
      · exact Or.inl rfl
      · exact Or.inr rfl
    rw [fillLins, linsVal_replicate w _ hl, he, fillNat]
    by_cases h : (linsVal w cur).testBit (64 * cur.length - 1) = true
    · simp [h]
    · simp [h, Ne.symm allOnes_ne_zero]
  | shl => simp [fillLins, fillNat, linsVal_replicate w _ (Or.inr (eval_zero w)), eval_zero,
      Ne.symm allOnes_ne_zero]
  | shr => simp [fillLins, fillNat, linsVal_replicate w _ (Or.inr (eval_zero w)), eval_zero,
      Ne.symm allOnes_ne_zero]

/-- The shift of `xs` by the value of `as`, for `64 * xs.length ≤ 2 ^ nb`. A barrel shifter over
bits `0 .. nb - 1` of the amount, then the zero or sign fill when the amount is `2 ^ nb` or more.
Rows for `n` limbs: `nb` mask rows, `n * nb` multiplexer rows, one OR row per non-constant-zero
limb of `as` after the first, one carry row, `n` multiplexer rows (plus one per limb of `as` or
`xs` that is neither a constant nor a bare word). For EVM words (`n = 4`, `nb = 8`): 48 rows. -/
def shiftVarW (m : ShiftMode) (nb : Nat) (as xs : List SlabLin) : SlabM (List SlabLin) := do
  let a0 ← asShiftable (as.headD SlabLin.zero)
  let stages ← maskStagesW a0 false (powStages 1 nb)
  let cur ← asShiftables xs
  let r ← barrelW m stages cur
  let big ← geMaskW a0 as.tail nb
  muxW big (fillLins m cur) r

@[simp] theorem shiftVarW_pubIoRev (m : ShiftMode) (nb : Nat) (as xs : List SlabLin) (s : SlabSt) :
    ((shiftVarW m nb as xs).run s).2.pubIoRev = s.pubIoRev := by
  simp [shiftVarW]

theorem shiftVarW_sound (w : Nat → BitVec 64) (m : ShiftMode) {nb : Nat} (hnb : nb < 64)
    (as xs : List SlabLin) (hn : 0 < xs.length) (hL : 64 * xs.length ≤ 2 ^ nb) :
    SlabSound w (shiftVarW m nb as xs) (fun r => r.length = xs.length ∧
      linsVal w r = shiftNat m (64 * xs.length) (linsVal w xs) (linsVal w as)) := by
  unfold shiftVarW
  apply (asShiftable_sound w _).step; intro a0 ⟨ha0, he0⟩
  apply (maskStagesW_sound w ha0 false (powStages 1 nb) (by
    intro p hp
    simp only [powStages, List.mem_map, List.mem_range] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    simp only; omega)).step
  intro stages ⟨hmask, hsum⟩
  apply (asShiftables_sound w xs).step; intro cur ⟨hcs, hce⟩
  have hcl : cur.length = xs.length := length_of_map_eval hce
  apply (barrelW_sound w m stages hmask cur hcs (by omega)).step; intro r ⟨_, hrl, hrv⟩
  apply (geMaskW_sound w ha0 as.tail hnb).step; intro big hbig
  have hbm : big.eval w = BitVec.allOnes 64 ∨ big.eval w = 0#64 := by
    rw [hbig]; split
    · exact Or.inr rfl
    · exact Or.inl rfl
  apply (muxW_sound w big hbm _ _ (by rw [fillLins_length, hrl])).weaken
  intro out ⟨_, hout⟩
  have hA : linsVal w as = (a0.eval w).toNat + 2 ^ 64 * linsVal w as.tail := by
    rw [linsVal_cons_split, he0]
  have hV : linsVal w cur = linsVal w xs := linsVal_congr w hce
  have hlen : out.length = xs.length := by
    have h1 := congrArg List.length hout
    split at h1 <;> simp only [List.length_map] at h1
    · rw [h1, fillLins_length, hcl]
    · rw [h1, hrl, hcl]
  refine ⟨hlen, ?_⟩
  rw [hsum, bitsSum_powStages, Nat.one_mul, ite_eq_right Bool.false_ne_true, hcl, hV] at hrv
  by_cases hsmall : (a0.eval w).toNat + 2 ^ 64 * linsVal w as.tail < 2 ^ nb
  · rw [ite_eq_left hsmall] at hbig
    rw [hbig, ite_eq_right allOnes_ne_zero.symm] at hout
    rw [linsVal_congr w hout, hrv, hA]
    have h2 : 2 ^ nb < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hnb
    have ht : linsVal w as.tail = 0 := by
      rcases Nat.eq_zero_or_pos (linsVal w as.tail) with h0 | h0
      · exact h0
      · have : 2 ^ 64 ≤ 2 ^ 64 * linsVal w as.tail := Nat.le_mul_of_pos_right _ h0
        omega
    rw [ht, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right hsmall] at hbig
    rw [hbig, ite_eq_left rfl] at hout
    rw [linsVal_congr w hout, linsVal_fillLins w m cur hcs (by omega), hcl, hV,
      shiftNat_of_le m (linsVal_lt w xs) (by rw [hA]; omega)]

/-! ## Comparisons -/

/-- The carry out of `as + bs + cin`: one carry row per limb, no sum words. -/
def carryOutW : List SlabLin → List SlabLin → SlabLin → SlabM SlabLin
  | a :: as, b :: bs, cin => do
    let c ← allocPrivWord
    emitRow (carryRow a b cin c.idx)
    carryOutW as bs (sr63 c.idx)
  | _, _, cin => pure cin

@[simp] theorem carryOutW_pubIoRev : ∀ (as bs : List SlabLin) (cin : SlabLin) (s : SlabSt),
    ((carryOutW as bs cin).run s).2.pubIoRev = s.pubIoRev
  | a :: as, b :: bs, cin, s => by
    simp only [carryOutW, SlabM.run_bind]
    rw [carryOutW_pubIoRev as bs]; rfl
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl

theorem carryOutW_sound (w : Nat → BitVec 64) :
    ∀ (as bs : List SlabLin) (cin : SlabLin), as.length = bs.length → CarryBit w cin →
      SlabSound w (carryOutW as bs cin) (fun r => CarryBit w r ∧
        bit0 w r = (linsVal w as + linsVal w bs + bit0 w cin) / 2 ^ (64 * as.length))
  | [], [], cin, _, hc => SlabSound.pure w _ ⟨hc, by simp [linsVal]⟩
  | a :: as, b :: bs, cin, hl, hc => by
    unfold carryOutW
    apply (allocPrivWord_sound w).step; intro c _
    apply (emitRow_sound w _).step; intro _ hrow
    obtain ⟨k, _⟩ := carryRow_spec hc hrow
    have hnext : CarryBit w (sr63 c.idx) := by
      intro i hi; rw [eval_sr63]; exact PanZk.Keccak.Keccak256Slab.sr63_bits _ i hi
    apply (carryOutW_sound w as bs (sr63 c.idx) (by simpa using hl) hnext).weaken
    intro r ⟨hr, hv⟩
    refine ⟨hr, ?_⟩
    have hb : bit0 w (sr63 c.idx) = (w c.idx >>> 63).toNat := by
      unfold bit0; rw [eval_sr63, ← PanZk.Keccak.Keccak256Slab.sr63_toNat]
    rw [hv, hb, k]
    simp only [linsVal, List.length_cons]
    rw [pow64_succ, ← Nat.div_div_eq_div_mul]
    congr 1
    have hci := bit0_le w cin
    have ha := (a.eval w).isLt
    have hb' := (b.eval w).isLt
    show _ = _ / _
    have hci' : ((cin.eval w).getLsbD 0).toNat = bit0 w cin := rfl
    rw [hci']
    split <;> omega
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl

/-- The flag `a < b` (worth `0` or `1`): one carry row per limb. -/
def ltFlagW (as bs : List SlabLin) : SlabM SlabLin := do
  let r ← carryOutW as (notLins bs) (SlabLin.const 1#64)
  pure (r.xor (SlabLin.const 1#64))

@[simp] theorem ltFlagW_pubIoRev (as bs : List SlabLin) (s : SlabSt) :
    ((ltFlagW as bs).run s).2.pubIoRev = s.pubIoRev := by
  simp [ltFlagW]

theorem carryBit_toNat {w : Nat → BitVec 64} {c : SlabLin} (h : CarryBit w c) :
    (c.eval w).toNat = bit0 w c := by
  rcases carryBit_cases h with ⟨he, hb⟩ | ⟨he, hb⟩ <;> rw [he, hb] <;> rfl

theorem ltFlagW_sound (w : Nat → BitVec 64) (as bs : List SlabLin) (hl : as.length = bs.length) :
    SlabSound w (ltFlagW as bs) (fun f => CarryBit w f ∧
      (f.eval w).toNat = if linsVal w as < linsVal w bs then 1 else 0) := by
  unfold ltFlagW
  apply (carryOutW_sound w as (notLins bs) _ (by simp [notLins, hl]) (carryBit_one w)).step
  intro r ⟨hr, hv⟩
  apply SlabSound.pure
  rw [bit0_one, linsVal_notLins, ← hl] at hv
  have hA := linsVal_lt w as
  have hB := linsVal_lt w bs
  rw [← hl] at hB
  have hcb : CarryBit w (r.xor (SlabLin.const 1#64)) := by
    intro i hi
    rw [eval_xor, eval_const, BitVec.getLsbD_xor, hr i hi, one_bits i hi]; rfl
  refine ⟨hcb, ?_⟩
  have hx : ((r.xor (SlabLin.const 1#64)).eval w).toNat = 1 - bit0 w r := by
    rw [eval_xor, eval_const]
    rcases carryBit_cases hr with ⟨he, hb⟩ | ⟨he, hb⟩ <;> rw [he, hb] <;> rfl
  rw [hx, hv]
  generalize 2 ^ (64 * as.length) = P at *
  have hP : 0 < P := by omega
  by_cases hab : linsVal w as < linsVal w bs
  · rw [ite_eq_left hab, Nat.div_eq_of_lt (by omega)]
  · rw [ite_eq_right hab]
    have : (linsVal w as + (P - 1 - linsVal w bs) + 1) / P = 1 := by
      rw [Nat.div_eq_iff hP]; constructor <;> omega
    omega

/-- The two's-complement reading of an `L`-bit value. -/
def toIntN (L V : Nat) : Int := if V < 2 ^ (L - 1) then (V : Int) else (V : Int) - 2 ^ L

/-- The flag `a < b` for the two's-complement readings (worth `0` or `1`): the unsigned flag
XOR both sign bits. One carry row per limb (plus a row for a top limb that is neither a
constant nor a bare word). -/
def sltW (as bs : List SlabLin) : SlabM SlabLin := do
  let u ← ltFlagW as bs
  let ta ← asShiftable (as.getD (as.length - 1) SlabLin.zero)
  let tb ← asShiftable (bs.getD (bs.length - 1) SlabLin.zero)
  pure ((u.xor (shOp (shrOp 63) ta)).xor (shOp (shrOp 63) tb))

@[simp] theorem sltW_pubIoRev (as bs : List SlabLin) (s : SlabSt) :
    ((sltW as bs).run s).2.pubIoRev = s.pubIoRev := by
  simp [sltW]

theorem sltW_sound (w : Nat → BitVec 64) (as bs : List SlabLin) (hl : as.length = bs.length)
    (hn : 0 < as.length) :
    SlabSound w (sltW as bs) (fun f => CarryBit w f ∧ (f.eval w).toNat =
      if toIntN (64 * as.length) (linsVal w as) < toIntN (64 * as.length) (linsVal w bs)
      then 1 else 0) := by
  unfold sltW
  apply (ltFlagW_sound w as bs hl).step; intro u ⟨hu, huv⟩
  apply (asShiftable_sound w _).step; intro ta ⟨hta, heta⟩
  apply (asShiftable_sound w _).step; intro tb ⟨htb, hetb⟩
  apply SlabSound.pure
  -- the sign bits
  have hsa : (shOp (shrOp 63) ta).eval w = (as.getD (as.length - 1) SlabLin.zero).eval w >>> 63 := by
    rw [eval_shOp _ _ hta, heta, shrOp, eval_srl _ _ (by decide)]; rfl
  have hsb : (shOp (shrOp 63) tb).eval w = (bs.getD (bs.length - 1) SlabLin.zero).eval w >>> 63 := by
    rw [eval_shOp _ _ htb, hetb, shrOp, eval_srl _ _ (by decide)]; rfl
  have hbits : ∀ i, (((u.xor (shOp (shrOp 63) ta)).xor (shOp (shrOp 63) tb)).eval w).getLsbD i =
      (decide (i = 0) && ((u.eval w).getLsbD 0 ^^
        (linsVal w as).testBit (64 * as.length - 1) ^^ (linsVal w bs).testBit (64 * as.length - 1))) := by
    intro i
    rw [eval_xor, eval_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor, hsa, hsb,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
    by_cases hi : i = 0
    · subst hi
      rw [limbBit, limbBit, ← hl, show 64 * (as.length - 1) + (63 + 0) = 64 * as.length - 1 by omega]
      rfl
    · rw [hu i (by omega), BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]
      simp [hi]
  have hcb : CarryBit w ((u.xor (shOp (shrOp 63) ta)).xor (shOp (shrOp 63) tb)) := by
    intro i hi; rw [hbits]; simp [show i ≠ 0 by omega]
  refine ⟨hcb, ?_⟩
  rw [carryBit_toNat hcb]
  unfold bit0
  rw [hbits, decide_eq_true rfl, Bool.true_and]
  have hu0 : (u.eval w).getLsbD 0 = decide (linsVal w as < linsVal w bs) := by
    have h := carryBit_toNat hu
    unfold bit0 at h
    rw [huv] at h
    split at h <;> rename_i hab
    · rw [decide_eq_true hab]; revert h; cases (u.eval w).getLsbD 0 <;> simp
    · rw [decide_eq_false hab]; revert h; cases (u.eval w).getLsbD 0 <;> simp
  have hA := linsVal_lt w as
  have hB := linsVal_lt w bs
  rw [← hl] at hB
  rw [hu0, testBit_top (by omega) hA, testBit_top (by omega) hB]
  unfold toIntN
  have hp : 2 ^ (64 * as.length) = 2 * 2 ^ (64 * as.length - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  rw [show ((2 : Int) ^ (64 * as.length)) = ((2 ^ (64 * as.length) : Nat) : Int) by simp, hp]
  rw [hp] at hA hB
  generalize 2 ^ (64 * as.length - 1) = P at *
  generalize linsVal w as = A at *
  generalize linsVal w bs = B at *
  by_cases h1 : A < B <;> by_cases h2 : P ≤ A <;> by_cases h3 : P ≤ B <;>
    simp [h1, h2, h3] <;> omega

/-! ## Byte extraction and sign extension by a literal -/

theorem testBit_255_shl (r j : Nat) :
    (255 * 2 ^ r).testBit j = (decide (r ≤ j) && decide (j < r + 8)) := by
  rw [show 255 * 2 ^ r = (2 ^ 8 - 1) <<< r by rw [Nat.shiftLeft_eq],
    Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases h : r ≤ j <;> by_cases h2 : j < r + 8 <;> simp [h, h2] <;> (try omega)

/-- Bits `r .. r + 7` of a limb as a word (`r ≤ 56`): no rows when `r = 56` and the limb is a
constant or bare word, otherwise one AND row. -/
def byteAtW (r : Nat) (x : SlabLin) : SlabM SlabLin :=
  if r = 56 ∧ isShiftable x = true then pure (shOp (shrOp 56) x) else do
    let d ← allocPrivWord
    emitRow ⟨x, SlabLin.const (BitVec.ofNat 64 (255 * 2 ^ r)), d.lin⟩
    pure (shOp (shrOp r) d.lin)

@[simp] theorem byteAtW_pubIoRev (r : Nat) (x : SlabLin) (s : SlabSt) :
    ((byteAtW r x).run s).2.pubIoRev = s.pubIoRev := by
  unfold byteAtW; split <;> rfl

theorem byteAtW_sound (w : Nat → BitVec 64) {r : Nat} (hr : r ≤ 56) (x : SlabLin) :
    SlabSound w (byteAtW r x) (fun l => ∀ b, (l.eval w).getLsbD b =
      (decide (b < 8) && (x.eval w).getLsbD (r + b))) := by
  unfold byteAtW
  split
  · rename_i hc
    apply SlabSound.pure
    intro b
    obtain ⟨rfl, hs⟩ := hc
    rw [eval_shOp _ _ (shiftable_of_isShiftable hs), bit_shrOp (by decide)]
    by_cases hb : b < 8
    · simp [hb]
    · simp [hb, BitVec.getLsbD_of_ge _ _ (show 64 ≤ 56 + b by omega)]
  · apply (allocPrivWord_sound w).step; intro d _
    apply (emitRow_sound w _).step; intro _ hrow
    apply SlabSound.pure
    have hd : d.val w = x.eval w &&& BitVec.ofNat 64 (255 * 2 ^ r) := by
      have := hrow
      simp only [SlabAndRow.Sat, WWord.eval_lin, eval_const] at this
      exact (BitVec.xor_eq_zero_iff.1 this).symm
    intro b
    rw [eval_shOp w _ (l := d.lin) (Or.inr ⟨d.idx, rfl⟩), bit_shrOp (by omega), WWord.eval_lin, hd,
      BitVec.getLsbD_and, BitVec.getLsbD_ofNat, testBit_255_shl]
    by_cases hb : b < 8
    · simp [hb, show r + b < 64 by omega]
    · simp [hb]

/-- Byte `i` of `xs` counted from the most significant end (`0` past the last byte), as limbs:
no rows when the byte is the top byte of a constant or bare-word limb, otherwise one AND row. -/
def byteLitW (i : Nat) (xs : List SlabLin) : SlabM (List SlabLin) :=
  if 8 * xs.length ≤ i then pure (zeros xs.length) else do
    let l ← byteAtW ((64 * xs.length - 8 - 8 * i) % 64)
      (xs.getD ((64 * xs.length - 8 - 8 * i) / 64) SlabLin.zero)
    pure (l :: zeros (xs.length - 1))

@[simp] theorem byteLitW_pubIoRev (i : Nat) (xs : List SlabLin) (s : SlabSt) :
    ((byteLitW i xs).run s).2.pubIoRev = s.pubIoRev := by
  unfold byteLitW; split
  · rfl
  · simp

theorem byteLitW_sound (w : Nat → BitVec 64) (i : Nat) (xs : List SlabLin) (hn : 0 < xs.length) :
    SlabSound w (byteLitW i xs) (fun r => r.length = xs.length ∧ linsVal w r =
      if i < 8 * xs.length then (linsVal w xs >>> (64 * xs.length - 8 - 8 * i)) % 256 else 0) := by
  unfold byteLitW
  split
  · rename_i hi
    apply SlabSound.pure
    rw [linsVal_zeros, ite_eq_right (by omega)]
    exact ⟨zeros_length _, rfl⟩
  · rename_i hi
    rw [ite_eq_left (show i < 8 * xs.length by omega)]
    apply (byteAtW_sound w (by omega) _).step; intro l hl
    apply SlabSound.pure
    refine ⟨by rw [List.length_cons, zeros_length]; omega, ?_⟩
    show (l.eval w).toNat + 2 ^ 64 * linsVal w (zeros (xs.length - 1)) = _
    rw [linsVal_zeros, Nat.mul_zero, Nat.add_zero]
    apply Nat.eq_of_testBit_eq; intro b
    rw [BitVec.testBit_toNat, hl, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, limbBit]
    by_cases hb : b < 8
    · simp [hb, show (64 * xs.length - 8 - 8 * i) % 64 + b < 64 by omega]
      congr 1; omega
    · simp [hb]

/-- `V` with bit `t` copied into every bit above it (`t < L`). -/
def sextNat (L t V : Nat) : Nat := V % 2 ^ (t + 1) ||| (if V.testBit t then 2 ^ L - 2 ^ (t + 1) else 0)

theorem testBit_sextNat {L t V : Nat} (ht : t < L) (hV : V < 2 ^ L) (i : Nat) :
    (sextNat L t V).testBit i = (decide (i < L) && if i ≤ t then V.testBit i else V.testBit t) := by
  unfold sextNat
  rw [Nat.testBit_or, Nat.testBit_mod_two_pow]
  by_cases hs : V.testBit t = true
  · rw [ite_eq_left hs, testBit_two_pow_sub_two_pow (by omega)]
    by_cases hi : i ≤ t
    · simp [hi, show i < t + 1 by omega, show i < L by omega, show ¬ (t + 1 ≤ i) by omega]
    · simp [hi, hs, show ¬ (i < t + 1) by omega, show t + 1 ≤ i by omega]
  · rw [ite_eq_right hs, Nat.zero_testBit, Bool.or_false]
    by_cases hi : i ≤ t
    · simp [hi, show i < t + 1 by omega, show i < L by omega]
    · simp [hi, show ¬ (i < t + 1) by omega, Bool.eq_false_iff.mpr hs]

theorem sextNat_lt {L t V : Nat} (ht : t < L) (hV : V < 2 ^ L) : sextNat L t V < 2 ^ L := by
  apply Nat.lt_pow_two_of_testBit; intro i hi
  rw [testBit_sextNat ht hV]; simp [show ¬ i < L by omega]

/-- Output limb `j` of the sign extension from bit `64 q + r`: the low limbs as they are, limb
`q` from word `y` shifted (`y` holds limb `q` shifted left by `63 - r`), the high limbs the sign
of `y`. -/
def sextLimb (xs : List SlabLin) (q r : Nat) (y : SlabLin) (j : Nat) : SlabLin :=
  if j < q then xs.getD j SlabLin.zero
  else if j = q then (if r = 63 then y else shOp (sarOp (63 - r)) y)
  else shOp (sarOp 63) y

/-- A word holding the shiftable limb `x` shifted left by `u`: `x` itself for `u = 0`, otherwise a
fresh word (one row). -/
def shlWordW (u : Nat) (x : SlabLin) : SlabM SlabLin :=
  if u = 0 then pure x else do
    let d ← allocPrivWord
    emitRow (SlabAndRow.eqLin d.lin (shOp (shlOp u) x))
    pure d.lin

@[simp] theorem shlWordW_pubIoRev (u : Nat) (x : SlabLin) (s : SlabSt) :
    ((shlWordW u x).run s).2.pubIoRev = s.pubIoRev := by
  unfold shlWordW; split <;> rfl

theorem shlWordW_sound (w : Nat → BitVec 64) {u : Nat} (hu : u < 64) {x : SlabLin}
    (hx : Shiftable x) :
    SlabSound w (shlWordW u x) (fun y => Shiftable y ∧
      ∀ c, c < 64 → u ≤ c → (y.eval w).getLsbD c = (x.eval w).getLsbD (c - u)) := by
  unfold shlWordW
  split
  · rename_i h; subst h
    exact SlabSound.pure w _ ⟨hx, fun c _ _ => by rw [Nat.sub_zero]⟩
  · apply (allocPrivWord_sound w).step; intro d _
    apply (emitRow_sound w _).step; intro _ hrow
    apply SlabSound.pure
    refine ⟨Or.inr ⟨d.idx, rfl⟩, ?_⟩
    intro c hc hc'
    rw [eqLin_sat_iff, eval_shOp _ _ hx] at hrow
    rw [hrow, bit_shlOp hu]
    simp [hc, show ¬ c < u by omega]

/-- `SIGNEXTEND` from byte `b` of `xs` (the low byte is `0`); `xs` itself when `b` names the
top byte or beyond. One row (none when bit `8 b + 7` is the top bit of a limb), plus one for a
limb that is neither a constant nor a bare word. -/
def sextLitW (b : Nat) (xs : List SlabLin) : SlabM (List SlabLin) :=
  if 64 * xs.length ≤ 8 * b + 8 then pure xs else do
    let x ← asShiftable (xs.getD ((8 * b + 7) / 64) SlabLin.zero)
    let y ← shlWordW (63 - (8 * b + 7) % 64) x
    pure ((List.range xs.length).map (sextLimb xs ((8 * b + 7) / 64) ((8 * b + 7) % 64) y))

@[simp] theorem sextLitW_pubIoRev (b : Nat) (xs : List SlabLin) (s : SlabSt) :
    ((sextLitW b xs).run s).2.pubIoRev = s.pubIoRev := by
  unfold sextLitW; split
  · rfl
  · simp

theorem sextLitW_sound (w : Nat → BitVec 64) (b : Nat) (xs : List SlabLin) (hn : 0 < xs.length) :
    SlabSound w (sextLitW b xs) (fun r => r.length = xs.length ∧ linsVal w r =
      if 8 * b + 8 < 64 * xs.length then sextNat (64 * xs.length) (8 * b + 7) (linsVal w xs)
      else linsVal w xs) := by
  unfold sextLitW
  split
  · rename_i h
    exact SlabSound.pure w _ ⟨rfl, by rw [ite_eq_right (by omega)]⟩
  · rename_i hb
    rw [ite_eq_left (show 8 * b + 8 < 64 * xs.length by omega)]
    have hV := linsVal_lt w xs
    have ht : 8 * b + 7 < 64 * xs.length := by omega
    have hr := Nat.mod_lt (8 * b + 7) (show 0 < 64 by decide)
    apply (asShiftable_sound w _).step; intro x ⟨hx, hxe⟩
    apply (shlWordW_sound w (by omega) hx).step; intro y ⟨hy, hyb'⟩
    apply SlabSound.pure
    have hyb : ∀ c, c < 64 → 63 - (8 * b + 7) % 64 ≤ c → (y.eval w).getLsbD c =
        (linsVal w xs).testBit (64 * ((8 * b + 7) / 64) + c - (63 - (8 * b + 7) % 64)) := by
      intro c hc hc'
      rw [hyb' c hc hc', hxe, limbBit, decide_eq_true (by omega), Bool.true_and]
      congr 1; omega
    refine ⟨by simp, ?_⟩
    apply linsVal_range_map w _ _ _ (sextNat_lt ht hV)
    intro j c hj hc
    rw [testBit_sextNat ht hV, decide_eq_true (show 64 * j + c < 64 * xs.length by omega),
      Bool.true_and]
    unfold sextLimb
    have htop : (y.eval w).getLsbD 63 = (linsVal w xs).testBit (8 * b + 7) := by
      rw [hyb 63 (by decide) (by omega)]; congr 1; omega
    by_cases hjq : j < (8 * b + 7) / 64
    · rw [ite_eq_left hjq, limbBit, decide_eq_true hc, Bool.true_and,
        ite_eq_left (show 64 * j + c ≤ 8 * b + 7 by omega)]
    · rw [ite_eq_right hjq]
      by_cases hjq' : j = (8 * b + 7) / 64
      · rw [ite_eq_left hjq']
        subst hjq'
        by_cases hr63 : (8 * b + 7) % 64 = 63
        · rw [ite_eq_left hr63, hyb c hc (by omega),
            ite_eq_left (show 64 * ((8 * b + 7) / 64) + c ≤ 8 * b + 7 by omega)]
          congr 1; omega
        · rw [ite_eq_right hr63, eval_shOp _ _ hy, bit_sarOp (by omega), decide_eq_true hc,
            Bool.true_and]
          by_cases hct : 63 - (8 * b + 7) % 64 + c < 64
          · rw [ite_eq_left hct, hyb _ (by omega) (by omega),
              ite_eq_left (show 64 * ((8 * b + 7) / 64) + c ≤ 8 * b + 7 by omega)]
            congr 1; omega
          · rw [ite_eq_right hct, htop,
              ite_eq_right (show ¬ (64 * ((8 * b + 7) / 64) + c ≤ 8 * b + 7) by omega)]
      · rw [ite_eq_right hjq', eval_shOp _ _ hy, bit_sarOp (by decide), decide_eq_true hc,
          Bool.true_and, ite_eq_right (show ¬ (64 * j + c ≤ 8 * b + 7) by omega)]
        split
        · rename_i h; rw [show 63 + c = 63 by omega, htop]
        · exact htop

/-! ## Single-word helpers -/

/-- `t` where the mask `m` is all ones and `f` where it is zero, as a fresh word: one row. -/
def mux1W (m t f : SlabLin) : SlabM SlabLin := do
  let d ← allocPrivWord
  emitRow ⟨m, t.xor f, d.lin.xor f⟩
  pure d.lin

@[simp] theorem mux1W_pubIoRev (m t f : SlabLin) (s : SlabSt) :
    ((mux1W m t f).run s).2.pubIoRev = s.pubIoRev := rfl

theorem mux1W_sound (w : Nat → BitVec 64) {m : SlabLin}
    (hm : m.eval w = BitVec.allOnes 64 ∨ m.eval w = 0#64) (t f : SlabLin) :
    SlabSound w (mux1W m t f) (fun d => Shiftable d ∧
      d.eval w = if m.eval w = BitVec.allOnes 64 then t.eval w else f.eval w) := by
  unfold mux1W
  apply (allocPrivWord_sound w).step; intro d _
  apply (emitRow_sound w _).step; intro _ hrow
  apply SlabSound.pure
  simp only [SlabAndRow.Sat, eval_xor, WWord.eval_lin] at hrow
  exact ⟨Or.inr ⟨d.idx, rfl⟩, by rw [WWord.eval_lin]; exact mux_val hrow hm⟩

/-- `a ∧ c` as a fresh word: one row. -/
def andConstW (a : SlabLin) (c : BitVec 64) : SlabM SlabLin := do
  let d ← allocPrivWord
  emitRow ⟨a, SlabLin.const c, d.lin⟩
  pure d.lin

@[simp] theorem andConstW_pubIoRev (a : SlabLin) (c : BitVec 64) (s : SlabSt) :
    ((andConstW a c).run s).2.pubIoRev = s.pubIoRev := rfl

theorem andConstW_sound (w : Nat → BitVec 64) (a : SlabLin) (c : BitVec 64) :
    SlabSound w (andConstW a c) (fun d => d.eval w = a.eval w &&& c) := by
  unfold andConstW
  apply (allocPrivWord_sound w).step; intro d _
  apply (emitRow_sound w _).step; intro _ hrow
  apply SlabSound.pure
  simp only [SlabAndRow.Sat, WWord.eval_lin, eval_const] at hrow
  rw [WWord.eval_lin]
  exact (BitVec.xor_eq_zero_iff.1 hrow).symm

theorem mask_cases {m : SlabLin} {w : Nat → BitVec 64} {b : Bool}
    (h : m.eval w = if b then BitVec.allOnes 64 else 0#64) :
    m.eval w = BitVec.allOnes 64 ∨ m.eval w = 0#64 := by
  rw [h]; cases b
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem ite_mask_eq (b : Bool) : ((if b then BitVec.allOnes 64 else 0#64) = BitVec.allOnes 64) = (b = true) := by
  cases b <;> simp [Ne.symm allOnes_ne_zero]

/-! ## Variable sign extension -/

theorem shiftNat_shl_sar {L V S : Nat} (hS : S < L) (hV : V < 2 ^ L) :
    shiftNat .sar L (shiftNat .shl L V S) S = sextNat L (L - 1 - S) V := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_shiftNat _ (shiftNat_lt _ hV S), testBit_sextNat (by omega) hV]
  by_cases hi : i < L
  · simp only [hi, decide_true, Bool.true_and, shiftBit]
    split
    · rw [testBit_shiftNat _ hV]
      simp [shiftBit, show S ≤ S + i by omega, show i ≤ L - 1 - S by omega,
        show S + i - S = i by omega]
      omega
    · rw [testBit_shiftNat _ hV]
      simp [shiftBit, show L - 1 < L by omega, show S ≤ L - 1 by omega, show ¬ (i ≤ L - 1 - S) by omega,
        show L - 1 - S = L - 1 - S by rfl]
  · simp [hi]

theorem sextNat_top {L V : Nat} (hL : 0 < L) (hV : V < 2 ^ L) : sextNat L (L - 1) V = V := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_sextNat (by omega) hV]
  by_cases hi : i < L
  · simp [hi, show i ≤ L - 1 by omega]
  · simp [hi, testBit_ge_of_lt hV (show L ≤ i by omega)]

/-- `SIGNEXTEND` of four limbs from the byte named by the value of `bs`. A shift left by
`8 (31 - b)` and an arithmetic shift right by the same amount, over bits `0 .. 4` of `b`, then
`xs` itself when `b ≥ 32`. Rows: 5 mask rows, 40 multiplexer rows, the comparison `b ≥ 32` (one
OR row per non-constant-zero limb of `bs` after the first, one carry row), 4 multiplexer rows:
53, plus one per limb that is neither a constant nor a bare word. -/
def sextVarW (bs xs : List SlabLin) : SlabM (List SlabLin) := do
  let b0 ← asShiftable (bs.headD SlabLin.zero)
  let st ← maskStagesW b0 true (powStages 8 5)
  let cur ← asShiftables xs
  let u ← barrelW .shl st cur
  let v ← barrelW .sar st u
  let big ← geMaskW b0 bs.tail 5
  muxW big cur v

@[simp] theorem sextVarW_pubIoRev (bs xs : List SlabLin) (s : SlabSt) :
    ((sextVarW bs xs).run s).2.pubIoRev = s.pubIoRev := by
  simp [sextVarW]

theorem powStages_lt (c nb : Nat) (h : nb ≤ 64) : ∀ p ∈ powStages c nb, p.1 < 64 := by
  intro p hp
  simp only [powStages, List.mem_map, List.mem_range] at hp
  obtain ⟨k, hk, rfl⟩ := hp
  simp only; omega

theorem sextVarW_sound (w : Nat → BitVec 64) (bs xs : List SlabLin) (hn : xs.length = 4) :
    SlabSound w (sextVarW bs xs) (fun r => r.length = 4 ∧ linsVal w r =
      if 8 * linsVal w bs + 8 < 256 then sextNat 256 (8 * linsVal w bs + 7) (linsVal w xs)
      else linsVal w xs) := by
  unfold sextVarW
  apply (asShiftable_sound w _).step; intro b0 ⟨hb0, he0⟩
  apply (maskStagesW_sound w hb0 true _ (powStages_lt 8 5 (by decide))).step
  intro st ⟨hmask, hsum⟩
  apply (asShiftables_sound w xs).step; intro cur ⟨hcs, hce⟩
  have hcl : cur.length = xs.length := length_of_map_eval hce
  have hV : linsVal w cur = linsVal w xs := linsVal_congr w hce
  apply (barrelW_sound w .shl st hmask cur hcs (by omega)).step; intro u ⟨hus, hul, huv⟩
  apply (barrelW_sound w .sar st hmask u hus (by omega)).step; intro v ⟨_, hvl, hvv⟩
  apply (geMaskW_sound w hb0 bs.tail (by decide)).step; intro big hbig
  apply (muxW_sound w big (mask_cases (b := !decide ((b0.eval w).toNat + 2 ^ 64 * linsVal w bs.tail < 2 ^ 5))
    (by rw [hbig]; split <;> simp_all)) _ _ (by rw [hvl, hul])).weaken
  intro r ⟨_, hr⟩
  have hB : linsVal w bs = (b0.eval w).toNat + 2 ^ 64 * linsVal w bs.tail := by
    rw [linsVal_cons_split, he0]
  have hlen : r.length = 4 := by
    have h1 := congrArg List.length hr
    split at h1 <;> simp only [List.length_map] at h1 <;> omega
  refine ⟨hlen, ?_⟩
  rw [hsum, bitsSum_powStages] at huv hvv
  simp only [ite_true] at huv hvv
  rw [hul, hcl, hn] at hvv
  rw [hcl, hn, hV] at huv
  rw [huv] at hvv
  have hxV := linsVal_lt w xs
  rw [hn] at hxV
  by_cases hsmall : (b0.eval w).toNat + 2 ^ 64 * linsVal w bs.tail < 2 ^ 5
  · rw [ite_eq_left hsmall] at hbig
    rw [hbig, ite_eq_right allOnes_ne_zero.symm] at hr
    have ht : linsVal w bs.tail = 0 := by
      rcases Nat.eq_zero_or_pos (linsVal w bs.tail) with h0 | h0
      · exact h0
      · have : 2 ^ 64 ≤ 2 ^ 64 * linsVal w bs.tail := Nat.le_mul_of_pos_right _ h0
        omega
    rw [ht, Nat.mul_zero, Nat.add_zero] at hB hsmall
    rw [linsVal_congr w hr, hvv, Nat.mod_eq_of_lt (show (b0.eval w).toNat < 2 ^ 5 by omega),
      shiftNat_shl_sar (by omega) hxV, hB]
    by_cases h31 : 8 * (b0.eval w).toNat + 8 < 256
    · rw [ite_eq_left h31]; congr 1; omega
    · rw [ite_eq_right h31, show 64 * 4 - 1 - 8 * (2 ^ 5 - 1 - (b0.eval w).toNat) = 256 - 1 by omega,
        sextNat_top (by decide) hxV]
  · rw [ite_eq_right hsmall] at hbig
    rw [hbig, ite_eq_left rfl] at hr
    rw [linsVal_congr w hr, hV, ite_eq_right (by omega)]

/-! ## Variable byte extraction -/

/-- Byte `i` of four limbs counted from the most significant end, `i` the value of `is`, `0` for
`i ≥ 32`. Limb `3 - (i >> 3) % 4` is chosen by bits 3 and 4 (three multiplexer rows), shifted
left by `8 (i % 8)` (three stages of one word), its top byte read; then zero when `i ≥ 32`.
Rows: 5 mask rows, 3 + 3 multiplexer rows, the comparison `i ≥ 32` (one OR row per
non-constant-zero limb of `is` after the first, one carry row), one multiplexer row: 16 rows, plus
one if the low limb of `is` is neither a constant nor a bare word. -/
def byteVarW (is xs : List SlabLin) : SlabM (List SlabLin) := do
  let i0 ← asShiftable (is.headD SlabLin.zero)
  let m3 ← bitMaskW i0 3
  let m4 ← bitMaskW i0 4
  let u ← mux1W m3 (xs.getD 2 SlabLin.zero) (xs.getD 3 SlabLin.zero)
  let v ← mux1W m3 (xs.getD 0 SlabLin.zero) (xs.getD 1 SlabLin.zero)
  let l ← mux1W m4 v u
  let st ← maskStagesW i0 false (powStages 8 3)
  let cur ← barrelW .shl st [l]
  let big ← geMaskW i0 is.tail 5
  let b ← mux1W big SlabLin.zero (shOp (shrOp 56) (cur.headD SlabLin.zero))
  pure [b, SlabLin.zero, SlabLin.zero, SlabLin.zero]

@[simp] theorem byteVarW_pubIoRev (is xs : List SlabLin) (s : SlabSt) :
    ((byteVarW is xs).run s).2.pubIoRev = s.pubIoRev := by
  simp [byteVarW]

theorem linsVal_single (w : Nat → BitVec 64) (l : SlabLin) : linsVal w [l] = (l.eval w).toNat := by
  show (l.eval w).toNat + 2 ^ 64 * 0 = _; rw [Nat.mul_zero, Nat.add_zero]

theorem linsVal_low (w : Nat → BitVec 64) (l : SlabLin) :
    linsVal w [l, SlabLin.zero, SlabLin.zero, SlabLin.zero] = (l.eval w).toNat := by
  show (l.eval w).toNat + 2 ^ 64 * ((SlabLin.zero.eval w).toNat + 2 ^ 64 * ((SlabLin.zero.eval w).toNat +
    2 ^ 64 * ((SlabLin.zero.eval w).toNat + 2 ^ 64 * 0))) = _
  rw [eval_zero]; simp

theorem byteVarW_sound (w : Nat → BitVec 64) (is xs : List SlabLin) (hn : xs.length = 4) :
    SlabSound w (byteVarW is xs) (fun r => r.length = 4 ∧ linsVal w r =
      if linsVal w is < 32 then (linsVal w xs >>> (248 - 8 * linsVal w is)) % 256 else 0) := by
  unfold byteVarW
  apply (asShiftable_sound w _).step; intro i0 ⟨hi0, he0⟩
  apply (bitMaskW_sound w hi0 (k := 3) (by decide)).step; intro m3 hm3
  apply (bitMaskW_sound w hi0 (k := 4) (by decide)).step; intro m4 hm4
  apply (mux1W_sound w (mask_cases hm3) _ _).step; intro u ⟨_, hu⟩
  apply (mux1W_sound w (mask_cases hm3) _ _).step; intro v ⟨_, hv⟩
  apply (mux1W_sound w (mask_cases hm4) _ _).step; intro l ⟨hl, hle⟩
  apply (maskStagesW_sound w hi0 false _ (powStages_lt 8 3 (by decide))).step
  intro st ⟨hmask, hsum⟩
  apply (barrelW_sound w .shl st hmask [l] (by simpa using hl) (by simp)).step
  intro cur ⟨hcs, hcl, hcv⟩
  apply (geMaskW_sound w hi0 is.tail (by decide)).step; intro big hbig
  apply (mux1W_sound w (mask_cases (b := !decide ((i0.eval w).toNat + 2 ^ 64 * linsVal w is.tail < 2 ^ 5))
    (by rw [hbig]; split <;> simp_all)) _ _).step
  intro b ⟨_, hb⟩
  apply SlabSound.pure
  refine ⟨rfl, ?_⟩
  rw [linsVal_low]
  have hI : linsVal w is = (i0.eval w).toNat + 2 ^ 64 * linsVal w is.tail := by
    rw [linsVal_cons_split, he0]
  -- the chosen limb
  have hlb : ∀ c, c < 64 → (l.eval w).getLsbD c =
      (linsVal w xs).testBit (64 * (3 - (i0.eval w).toNat / 8 % 4) + c) := by
    intro c hc
    rw [hle, hu, hv]
    simp only [hm3, hm4, ite_mask_eq]
    have h3 : (i0.eval w).getLsbD 3 = decide ((i0.eval w).toNat / 2 ^ 3 % 2 = 1) := by
      rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    have h4 : (i0.eval w).getLsbD 4 = decide ((i0.eval w).toNat / 2 ^ 4 % 2 = 1) := by
      rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    rw [h3, h4]
    generalize (i0.eval w).toNat = I
    by_cases b3 : I / 2 ^ 3 % 2 = 1 <;> by_cases b4 : I / 2 ^ 4 % 2 = 1 <;>
      simp only [b3, b4, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;>
      rw [limbBit, decide_eq_true hc, Bool.true_and] <;> congr 1 <;> omega
  by_cases hsmall : (i0.eval w).toNat + 2 ^ 64 * linsVal w is.tail < 2 ^ 5
  · rw [ite_eq_left hsmall] at hbig
    have ht : linsVal w is.tail = 0 := by
      rcases Nat.eq_zero_or_pos (linsVal w is.tail) with h0 | h0
      · exact h0
      · have : 2 ^ 64 ≤ 2 ^ 64 * linsVal w is.tail := Nat.le_mul_of_pos_right _ h0
        omega
    rw [ht, Nat.mul_zero, Nat.add_zero] at hI hsmall
    rw [hI, ite_eq_left (show (i0.eval w).toNat < 32 by omega)]
    rw [hb, hbig, ite_eq_right allOnes_ne_zero.symm]
    rw [hsum, bitsSum_powStages] at hcv
    simp only [Bool.false_eq_true, ite_false] at hcv
    have hc0 : cur = [cur.headD SlabLin.zero] := by
      match cur, hcl with
      | [c], _ => rfl
    have hcs0 : Shiftable (cur.headD SlabLin.zero) := hcs _ (by rw [hc0]; exact List.mem_singleton_self _)
    apply Nat.eq_of_testBit_eq; intro j
    rw [BitVec.testBit_toNat, eval_shOp _ _ hcs0, bit_shrOp (by decide), show (256 : Nat) = 2 ^ 8 from rfl,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    have hcb := limbBit w cur 0 (56 + j)
    rw [show cur.getD 0 SlabLin.zero = cur.headD SlabLin.zero by rw [hc0]; rfl, hcv, Nat.mul_zero,
      Nat.zero_add, linsVal_single,
      testBit_shiftNat _ (by simpa using (l.eval w).isLt)] at hcb
    rw [hcb]
    by_cases hj : j < 8
    · simp only [shiftBit, List.length_singleton, Nat.mul_one, show 56 + j < 64 by omega,
        decide_true, Bool.true_and, hj]
      rw [decide_eq_true (show 8 * ((i0.eval w).toNat % 2 ^ 3) ≤ 56 + j by omega), Bool.true_and,
        BitVec.testBit_toNat, hlb _ (by omega)]
      congr 1; omega
    · simp [hj, List.length_singleton, show ¬ (56 + j < 64) by omega]
  · rw [ite_eq_right hsmall] at hbig
    rw [hb, hbig, ite_eq_left rfl, eval_zero, ite_eq_right (by omega)]
    rfl

/-! ## Leading zeros -/

/-- One stage of the leading-zero search on a word `v`: keep it when its top `2 ^ k` bits are not
all zero, otherwise shift it left by `2 ^ k`. -/
def stepNat (k v : Nat) : Nat := if 2 ^ (64 - 2 ^ k) ≤ v then v else v * 2 ^ (2 ^ k)

theorem stepNat_spec {k v : Nat} (hk : k ≤ 5) (hv : v < 2 ^ 64)
    (hinv : v ≠ 0 → 2 ^ (64 - 2 ^ (k + 1)) ≤ v) :
    stepNat k v = v * 2 ^ (2 ^ k * (!decide (2 ^ (64 - 2 ^ k) ≤ v)).toNat) ∧
      stepNat k v < 2 ^ 64 ∧ (stepNat k v ≠ 0 → 2 ^ (64 - 2 ^ k) ≤ stepNat k v) ∧
      (v = 0 → stepNat k v = 0) := by
  unfold stepNat
  obtain rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
    omega
  all_goals
    simp only [Nat.reducePow, Nat.reduceSub, Nat.reduceAdd] at hinv hv ⊢
    split
    · rename_i h; simp [h]; omega
    · rename_i h; simp [h]; omega

/-- Leading zeros of a 64-bit value (`64` for zero). -/
def lz64 (v : Nat) : Nat := if v = 0 then 64 else 63 - Nat.log2 v

theorem lz64_of_bounds {v S : Nat} (hS : S ≤ 63) (h1 : 2 ^ 63 ≤ v * 2 ^ S) (h2 : v * 2 ^ S < 2 ^ 64) :
    lz64 v = S := by
  have hp := Nat.two_pow_pos S
  have hv : v ≠ 0 := by rintro rfl; simp at h1
  have hlo : 2 ^ (63 - S) ≤ v := by
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [← Nat.pow_add, Nat.sub_add_cancel hS]; exact h1
  have hhi : v < 2 ^ (64 - S) := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ S)
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]; exact h2
  have l1 := (Nat.le_log2 hv).2 hlo
  have l2 := (Nat.log2_lt hv).2 hhi
  unfold lz64; rw [if_neg hv]; omega

/-- The leading-zero search on one word, six stages, as numbers: the flags (top `2 ^ k` bits
zero at stage `k`) count the leading zeros, and the final word has its top bit set unless the word
is zero. -/
theorem clz_core {v v4 v3 v2 v1 v0 vf : Nat} (hv : v < 2 ^ 64) (h4 : v4 = stepNat 5 v)
    (h3 : v3 = stepNat 4 v4) (h2 : v2 = stepNat 3 v3) (h1 : v1 = stepNat 2 v2)
    (h0 : v0 = stepNat 1 v1) (hf : vf = stepNat 0 v0) :
    vf < 2 ^ 64 ∧ (2 ^ 63 ≤ vf ↔ v ≠ 0) ∧ (v = 0 → vf = 0) ∧
      32 * (!decide (2 ^ 32 ≤ v)).toNat + 16 * (!decide (2 ^ 48 ≤ v4)).toNat +
        8 * (!decide (2 ^ 56 ≤ v3)).toNat + 4 * (!decide (2 ^ 60 ≤ v2)).toNat +
        2 * (!decide (2 ^ 62 ≤ v1)).toNat + (!decide (2 ^ 63 ≤ v0)).toNat +
        (if v = 0 then 1 else 0) = lz64 v := by
  obtain ⟨e5, l5, i5, z5⟩ := stepNat_spec (k := 5) (by decide) hv (by intro h; simp; omega)
  rw [← h4] at e5 l5 i5 z5
  obtain ⟨e4, l4, i4, z4⟩ := stepNat_spec (k := 4) (by decide) l5 i5
  rw [← h3] at e4 l4 i4 z4
  obtain ⟨e3, l3, i3, z3⟩ := stepNat_spec (k := 3) (by decide) l4 i4
  rw [← h2] at e3 l3 i3 z3
  obtain ⟨e2, l2, i2, z2⟩ := stepNat_spec (k := 2) (by decide) l3 i3
  rw [← h1] at e2 l2 i2 z2
  obtain ⟨e1, l1, i1, z1⟩ := stepNat_spec (k := 1) (by decide) l2 i2
  rw [← h0] at e1 l1 i1 z1
  obtain ⟨e0, l0, i0, z0⟩ := stepNat_spec (k := 0) (by decide) l1 i1
  rw [← hf] at e0 l0 i0 z0
  simp only [Nat.reducePow, Nat.reduceSub] at e5 e4 e3 e2 e1 e0 i0 ⊢
  have hz : v = 0 → vf = 0 := fun h => z0 (z1 (z2 (z3 (z4 (z5 h)))))
  have q5 : v = 0 → (!decide (4294967296 ≤ v)).toNat = 1 := fun h => by rw [h]; rfl
  have q4 : v = 0 → (!decide (281474976710656 ≤ v4)).toNat = 1 := fun h => by rw [z5 h]; rfl
  have q3 : v = 0 → (!decide (72057594037927936 ≤ v3)).toNat = 1 := fun h => by
    rw [z4 (z5 h)]; rfl
  have q2 : v = 0 → (!decide (1152921504606846976 ≤ v2)).toNat = 1 := fun h => by
    rw [z3 (z4 (z5 h))]; rfl
  have q1 : v = 0 → (!decide (4611686018427387904 ≤ v1)).toNat = 1 := fun h => by
    rw [z2 (z3 (z4 (z5 h)))]; rfl
  have q0 : v = 0 → (!decide (9223372036854775808 ≤ v0)).toNat = 1 := fun h => by
    rw [z1 (z2 (z3 (z4 (z5 h))))]; rfl
  generalize ha5 : (!decide (4294967296 ≤ v)).toNat = a5 at *
  generalize ha4 : (!decide (281474976710656 ≤ v4)).toNat = a4 at *
  generalize ha3 : (!decide (72057594037927936 ≤ v3)).toNat = a3 at *
  generalize ha2 : (!decide (1152921504606846976 ≤ v2)).toNat = a2 at *
  generalize ha1 : (!decide (4611686018427387904 ≤ v1)).toNat = a1 at *
  generalize ha0 : (!decide (9223372036854775808 ≤ v0)).toNat = a0 at *
  have b5 : a5 ≤ 1 := ha5 ▸ Bool.toNat_le _
  have b4 : a4 ≤ 1 := ha4 ▸ Bool.toNat_le _
  have b3 : a3 ≤ 1 := ha3 ▸ Bool.toNat_le _
  have b2 : a2 ≤ 1 := ha2 ▸ Bool.toNat_le _
  have b1 : a1 ≤ 1 := ha1 ▸ Bool.toNat_le _
  have b0 : a0 ≤ 1 := ha0 ▸ Bool.toNat_le _
  have hvf : vf = v * 2 ^ (32 * a5 + 16 * a4 + 8 * a3 + 4 * a2 + 2 * a1 + a0) := by
    rw [e0, e1, e2, e3, e4, e5]
    simp only [Nat.mul_assoc, ← Nat.pow_add]
    congr 2; omega
  refine ⟨l0, ⟨fun h hv0 => ?_, fun h => i0 ?_⟩, hz, ?_⟩
  · rw [hz hv0] at h; simp at h
  · rw [hvf]; exact Nat.mul_ne_zero h (Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos _))
  · by_cases h : v = 0
    · rw [q5 h, q4 h, q3 h, q2 h, q1 h, q0 h, ite_eq_left h, h]
      rfl
    · rw [ite_eq_right h, Nat.add_zero]
      have hne : vf ≠ 0 := by rw [hvf]; exact Nat.mul_ne_zero h (Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos _))
      symm
      apply lz64_of_bounds (by omega)
      · rw [← hvf]; exact i0 hne
      · rw [← hvf]; exact l0


theorem allOnes_mod {i : Nat} (hi : i ≤ 64) : (2 ^ 64 - 1) % 2 ^ i = 2 ^ i - 1 := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  by_cases h : j < i
  · simp [h, show j < 64 by omega]
  · simp [h]

/-- `nz · 2 ^ k` from the carry word `c` of a stage whose tested field is at most `64 - k` bits
wide: bits `63 - k .. 63` of `c` all hold `nz`. No rows. -/
def flagLin (c k : Nat) : SlabLin :=
  if k = 0 then SlabLin.shift c (shrOp 63)
  else (SlabLin.shift c (shrOp (63 - k))).xor (SlabLin.shift c (shrOp (64 - k)))

/-- Stage `k` of the leading-zero search on the shiftable word `t`: one carry row testing the top
`2 ^ k` bits, one multiplexer row choosing `t` or `t <<< 2 ^ k`. Returns the next word and the
flag `nz · 2 ^ k` (`nz`: the top bits are not all zero). -/
def clzStepW (k : Nat) (t : SlabLin) : SlabM (SlabLin × SlabLin) := do
  let c ← allocPrivWord
  emitRow (carryRow (shOp (shrOp (64 - 2 ^ k)) t) (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero
    c.idx)
  let t' ← mux1W (SlabLin.shift c.idx (sarOp 63)) t (shOp (shlOp (2 ^ k)) t)
  pure (t', flagLin c.idx k)

@[simp] theorem clzStepW_pubIoRev (k : Nat) (t : SlabLin) (s : SlabSt) :
    ((clzStepW k t).run s).2.pubIoRev = s.pubIoRev := rfl

theorem clzStepW_sound (w : Nat → BitVec 64) {k : Nat} (hk : 2 ^ k + k < 64) {t : SlabLin}
    (ht : Shiftable t) :
    SlabSound w (clzStepW k t) (fun r => Shiftable r.1 ∧
      (r.1.eval w).toNat = stepNat k (t.eval w).toNat ∧
      ∀ j, (r.2.eval w).getLsbD j =
        (decide (j = k) && decide (2 ^ (64 - 2 ^ k) ≤ (t.eval w).toNat))) := by
  unfold clzStepW
  apply (allocPrivWord_sound w).step; intro c _
  apply (emitRow_sound w _).step; intro _ hrow
  simp only [carryRow, SlabAndRow.Sat, eval_xor, eval_word, eval_sl1] at hrow
  have hcb := carry_bits (by rw [eval_zero]; exact zero_bits) hrow
  have hs1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have htv := (t.eval w).isLt
  generalize hv : (t.eval w).toNat = v at htv
  have hy : ((shOp (shrOp (64 - 2 ^ k)) t).eval w).toNat = v / 2 ^ (64 - 2 ^ k) := by
    rw [eval_shOp _ _ ht, shrOp, eval_srl _ _ (by rw [uint8_ofNat_toNat (by omega)]; omega),
      uint8_ofNat_toNat (by omega), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hv]
  have hylt : v / 2 ^ (64 - 2 ^ k) < 2 ^ (2 ^ k) := by
    apply Nat.div_lt_of_lt_mul
    rw [← Nat.pow_add, show 64 - 2 ^ k + 2 ^ k = 64 by omega]; exact htv
  have hcj : ∀ j, 2 ^ k ≤ j + 1 → (w c.idx).getLsbD j =
      (decide (j < 64) && decide (2 ^ (64 - 2 ^ k) ≤ v)) := by
    intro j hj
    by_cases hj64 : j < 64
    · rw [hcb j hj64, BitVec.carry, hy, eval_const, BitVec.toNat_allOnes, allOnes_mod (by omega),
        eval_zero]
      have hpow : 2 ^ (2 ^ k) ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) hj
      rw [Nat.mod_eq_of_lt (by omega)]
      have hp := Nat.two_pow_pos (j + 1)
      have key := Nat.le_div_iff_mul_le (x := 1) (y := v) (Nat.two_pow_pos (64 - 2 ^ k))
      rw [Nat.one_mul] at key
      simp only [BitVec.getLsbD_zero, Bool.toNat_false, Nat.add_zero, ge_iff_le, hj64,
        decide_true, Bool.true_and]
      apply decide_eq_decide.mpr
      constructor
      · intro h; exact key.1 (by omega)
      · intro h; have := key.2 h; omega
    · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp [hj64]
  have hmask : (SlabLin.shift c.idx (sarOp 63)).eval w =
      if decide (2 ^ (64 - 2 ^ k) ≤ v) then BitVec.allOnes 64 else 0#64 := by
    rw [eval_shift, sarOp63_eval, hcj 63 (by omega)]; rfl
  apply (mux1W_sound w (mask_cases hmask) _ _).step; intro t' ⟨ht', he⟩
  apply SlabSound.pure
  refine ⟨ht', ?_, ?_⟩
  · rw [he]; simp only [hmask, ite_mask_eq]; rw [stepNat]
    by_cases hnz : 2 ^ (64 - 2 ^ k) ≤ v
    · simp [hnz, hv]
    · simp only [hnz, decide_false, Bool.false_eq_true, ite_false]
      rw [eval_shOp _ _ ht, shlOp, eval_sll _ _ (by rw [uint8_ofNat_toNat (by omega)]; omega),
        uint8_ofNat_toNat (by omega), BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hv]
      apply Nat.mod_eq_of_lt
      have : v * 2 ^ (2 ^ k) < 2 ^ (64 - 2 ^ k) * 2 ^ (2 ^ k) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
      rwa [← Nat.pow_add, show 64 - 2 ^ k + 2 ^ k = 64 by omega] at this
  · intro j
    unfold flagLin
    split
    · rename_i hk0
      subst hk0
      rw [eval_shift, bit_shrOp (by decide)]
      by_cases hj : j = 0
      · subst hj; rw [hcj 63 (by omega)]; simp
      · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp [hj]
    · rename_i hk0
      rw [eval_xor, BitVec.getLsbD_xor, eval_shift, eval_shift, bit_shrOp (by omega),
        bit_shrOp (by omega)]
      by_cases hjk : j < k
      · rw [hcj _ (by omega), hcj _ (by omega)]
        simp [show 63 - k + j < 64 by omega, show 64 - k + j < 64 by omega, show j ≠ k by omega]
      · by_cases hjk' : j = k
        · subst hjk'
          rw [hcj _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]
          simp [show 63 - j + j < 64 by omega]
        · rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]
          simp [hjk']

/-- Little-endian bits as a number. -/
def bitsNat : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * bitsNat bs

theorem testBit_bitsNat : ∀ (bs : List Bool) (j : Nat), (bitsNat bs).testBit j = bs.getD j false
  | [], j => by simp [bitsNat]
  | b :: bs, 0 => by
    simp only [bitsNat, Nat.testBit_zero, List.getD_cons_zero]
    cases b <;> simp <;> omega
  | b :: bs, j + 1 => by
    rw [bitsNat, Nat.testBit_succ, List.getD_cons_succ, ← testBit_bitsNat bs j]
    congr 1
    cases b <;> simp <;> omega

theorem bitsNat_lt : ∀ bs : List Bool, bitsNat bs < 2 ^ bs.length
  | [] => by simp [bitsNat]
  | b :: bs => by
    have := bitsNat_lt bs
    have := Bool.toNat_le b
    simp only [bitsNat, List.length_cons, Nat.pow_succ]
    omega

/-- The leading zeros of four limbs, top limb `a` first, as Jaune counts them limb by limb. -/
def clzNat (a b c d : Nat) : Nat :=
  if a ≠ 0 then lz64 a else if b ≠ 0 then 64 + lz64 b else if c ≠ 0 then 128 + lz64 c
  else 192 + lz64 d

theorem bv_eq_zero_iff (x : BitVec 64) : x = 0#64 ↔ x.toNat = 0 := by
  rw [BitVec.toNat_eq]; rfl

/-- The leading zeros of four limbs (`256` for zero), as one limb. One OR row and one carry row
test the top two limbs, two multiplexer rows keep them or move the low two up, one carry row and
one multiplexer row pick the top non-zero limb of those, six stages of two rows search inside the
word, and three AND rows place the limb-level flags and the count of a zero word: 21 rows. -/
def clzW (xs : List SlabLin) : SlabM (List SlabLin) := do
  let o7 ← orLins [xs.getD 3 SlabLin.zero, xs.getD 2 SlabLin.zero]
  let n7 ← nzMaskW o7
  let h1 ← mux1W n7 (xs.getD 3 SlabLin.zero) (xs.getD 1 SlabLin.zero)
  let h0 ← mux1W n7 (xs.getD 2 SlabLin.zero) (xs.getD 0 SlabLin.zero)
  let n6 ← nzMaskW h1
  let t ← mux1W n6 h1 h0
  let s5 ← clzStepW 5 t
  let s4 ← clzStepW 4 s5.1
  let s3 ← clzStepW 3 s4.1
  let s2 ← clzStepW 2 s3.1
  let s1 ← clzStepW 1 s2.1
  let s0 ← clzStepW 0 s1.1
  let g7 ← andConstW n7 (BitVec.ofNat 64 128)
  let g6 ← andConstW n6 (BitVec.ofNat 64 64)
  let gf ← andConstW ((shOp (sarOp 63) s0.1).xor (SlabLin.const (BitVec.allOnes 64)))
    (BitVec.ofNat 64 511)
  pure [(((((((((SlabLin.const (BitVec.ofNat 64 255)).xor s5.2).xor s4.2).xor s3.2).xor s2.2).xor
    s1.2).xor s0.2).xor g7).xor g6).xor gf, SlabLin.zero, SlabLin.zero, SlabLin.zero]

@[simp] theorem clzW_pubIoRev (xs : List SlabLin) (s : SlabSt) :
    ((clzW xs).run s).2.pubIoRev = s.pubIoRev := by
  simp [clzW]

theorem mask_bit (b : Bool) {j : Nat} (hj : j < 64) :
    (if b then BitVec.allOnes 64 else 0#64).getLsbD j = b := by
  cases b
  · simp
  · rw [ite_eq_left rfl, BitVec.getLsbD_allOnes, decide_eq_true hj]

theorem bit_ofNat_pow_sub_one (m j : Nat) (hm : m ≤ 64) :
    (BitVec.ofNat 64 (2 ^ m - 1)).getLsbD j = decide (j < m) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases h : j < m
  · simp [h, show j < 64 by omega]
  · simp [h]

theorem bit_ofNat_pow (m j : Nat) (hm : m < 64) :
    (BitVec.ofNat 64 (2 ^ m)).getLsbD j = decide (j = m) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
  by_cases h : j = m
  · subst h; simp [hm]
  · simp [h, Ne.symm h]

theorem bv_toNat_eq_zero (x : BitVec 64) : x.toNat = 0 ↔ x = 0#64 := (bv_eq_zero_iff x).symm

theorem bit_ofNat_small (n j : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).getLsbD j = n.testBit j := by
  rw [BitVec.getLsbD_ofNat]
  by_cases hj : j < 64
  · simp [hj]
  · simp [hj, testBit_ge_of_lt hn (show 64 ≤ j by omega)]

theorem clzW_sound (w : Nat → BitVec 64) (xs : List SlabLin) :
    SlabSound w (clzW xs) (fun r => r.length = 4 ∧ linsVal w r =
      clzNat ((xs.getD 3 SlabLin.zero).eval w).toNat ((xs.getD 2 SlabLin.zero).eval w).toNat
        ((xs.getD 1 SlabLin.zero).eval w).toNat ((xs.getD 0 SlabLin.zero).eval w).toNat) := by
  unfold clzW
  apply (orLins_sound w _).step; intro o7 ho7
  apply (nzMaskW_sound w o7).step; intro n7 hn7
  have hn7' : n7.eval w = if !decide (o7.eval w = 0#64) then BitVec.allOnes 64 else 0#64 := by
    rw [hn7]; by_cases h : o7.eval w = 0#64 <;> simp [h]
  apply (mux1W_sound w (mask_cases hn7') _ _).step; intro h1 ⟨_, hh1⟩
  apply (mux1W_sound w (mask_cases hn7') _ _).step; intro h0 ⟨_, hh0⟩
  apply (nzMaskW_sound w h1).step; intro n6 hn6
  have hn6' : n6.eval w = if !decide (h1.eval w = 0#64) then BitVec.allOnes 64 else 0#64 := by
    rw [hn6]; by_cases h : h1.eval w = 0#64 <;> simp [h]
  apply (mux1W_sound w (mask_cases hn6') _ _).step; intro t ⟨ht, hte⟩
  apply (clzStepW_sound w (k := 5) (by decide) ht).step; intro s5 ⟨hs5, e5, f5⟩
  apply (clzStepW_sound w (k := 4) (by decide) hs5).step; intro s4 ⟨hs4, e4, f4⟩
  apply (clzStepW_sound w (k := 3) (by decide) hs4).step; intro s3 ⟨hs3, e3, f3⟩
  apply (clzStepW_sound w (k := 2) (by decide) hs3).step; intro s2 ⟨hs2, e2, f2⟩
  apply (clzStepW_sound w (k := 1) (by decide) hs2).step; intro s1 ⟨hs1, e1, f1⟩
  apply (clzStepW_sound w (k := 0) (by decide) hs1).step; intro s0 ⟨hs0, e0, f0⟩
  apply (andConstW_sound w _ _).step; intro g7 hg7
  apply (andConstW_sound w _ _).step; intro g6 hg6
  apply (andConstW_sound w _ _).step; intro gf hgf
  apply SlabSound.pure
  refine ⟨rfl, ?_⟩
  rw [linsVal_low]
  obtain ⟨lf, htop, hz, hcount⟩ := clz_core (t.eval w).isLt e5 e4 e3 e2 e1 e0
  simp only [Nat.reducePow, Nat.reduceSub] at f5 f4 f3 f2 f1 f0 hcount htop lf
  -- the top bit of the final word
  have hsf : (s0.1.eval w).getLsbD 63 = decide (2 ^ 63 ≤ (s0.1.eval w).toNat) := by
    rw [← BitVec.testBit_toNat]; exact testBit_top (L := 64) (by decide) (s0.1.eval w).isLt
  -- the limb-level choice
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at ho7
  generalize hA : (!decide (o7.eval w = 0#64)) = A at hn7'
  generalize hB : (!decide (h1.eval w = 0#64)) = B at hn6'
  have hAiff : A = !decide ((xs.getD 3 SlabLin.zero).eval w = 0#64 ∧
      (xs.getD 2 SlabLin.zero).eval w = 0#64) := by
    rw [← hA]; congr 1; exact decide_eq_decide.mpr ho7
  have hh1' : h1.eval w = if A then (xs.getD 3 SlabLin.zero).eval w
      else (xs.getD 1 SlabLin.zero).eval w := by rw [hh1]; simp only [hn7', ite_mask_eq]
  have hh0' : h0.eval w = if A then (xs.getD 2 SlabLin.zero).eval w
      else (xs.getD 0 SlabLin.zero).eval w := by rw [hh0]; simp only [hn7', ite_mask_eq]
  have hte' : t.eval w = if B then h1.eval w else h0.eval w := by
    rw [hte]; simp only [hn6', ite_mask_eq]
  rw [hh1'] at hB
  generalize (xs.getD 3 SlabLin.zero).eval w = X3 at *
  generalize (xs.getD 2 SlabLin.zero).eval w = X2 at *
  generalize (xs.getD 1 SlabLin.zero).eval w = X1 at *
  generalize (xs.getD 0 SlabLin.zero).eval w = X0 at *
  rw [hh1', hh0'] at hte'
  subst hAiff hB
  have hbase : clzNat X3.toNat X2.toNat X1.toNat X0.toNat =
      128 * (!(!decide (X3 = 0#64 ∧ X2 = 0#64))).toNat +
      64 * (!(!decide ((if (!decide (X3 = 0#64 ∧ X2 = 0#64)) = true then X3 else X1) = 0#64))).toNat +
      lz64 (t.eval w).toNat := by
    rw [hte']
    by_cases a3 : X3 = 0#64 <;> by_cases a2 : X2 = 0#64 <;> by_cases a1 : X1 = 0#64 <;>
      simp [clzNat, a3, a2, a1, bv_toNat_eq_zero] <;> omega
  have hzero : (t.eval w).toNat = 0 → X3 = 0#64 ∧ X2 = 0#64 ∧ X1 = 0#64 := by
    rw [hte', bv_toNat_eq_zero]
    by_cases a3 : X3 = 0#64 <;> by_cases a2 : X2 = 0#64 <;> by_cases a1 : X1 = 0#64 <;>
      simp [a3, a2, a1]
  have htop' : (s0.1.eval w).getLsbD 63 = !decide ((t.eval w).toNat = 0) := by
    rw [hsf]
    by_cases h : (t.eval w).toNat = 0 <;> simp [h, htop]
  rw [hbase]
  have hR : ∀ R : Nat, R < 2 ^ 64 → (∀ j, j < 64 → (decide (j < 8) ^^
      (decide (j = 5) && decide (4294967296 ≤ (t.eval w).toNat)) ^^
      (decide (j = 4) && decide (281474976710656 ≤ (s5.1.eval w).toNat)) ^^
      (decide (j = 3) && decide (72057594037927936 ≤ (s4.1.eval w).toNat)) ^^
      (decide (j = 2) && decide (1152921504606846976 ≤ (s3.1.eval w).toNat)) ^^
      (decide (j = 1) && decide (4611686018427387904 ≤ (s2.1.eval w).toNat)) ^^
      (decide (j = 0) && decide (9223372036854775808 ≤ (s1.1.eval w).toNat)) ^^
      (!decide (X3 = 0#64 ∧ X2 = 0#64) && decide (j = 7)) ^^
      (!decide ((if (!decide (X3 = 0#64 ∧ X2 = 0#64)) = true then X3 else X1) = 0#64) &&
        decide (j = 6)) ^^
      (decide ((t.eval w).toNat = 0) && decide (j < 9))) = R.testBit j) →
      (((((((((((SlabLin.const (BitVec.ofNat 64 255)).xor s5.2).xor s4.2).xor s3.2).xor s2.2).xor
        s1.2).xor s0.2).xor g7).xor g6).xor gf).eval w).toNat = R := by
    intro R hRlt hbits
    apply Nat.eq_of_testBit_eq; intro j
    rw [BitVec.testBit_toNat]
    by_cases hj : j < 64
    · rw [← hbits j hj]
      simp only [eval_xor, BitVec.getLsbD_xor, eval_const, f5, f4, f3, f2, f1, f0, hg7, hg6, hgf,
        BitVec.getLsbD_and, hn7', hn6', mask_bit _ hj, eval_shOp _ _ hs0, sarOp63_eval, htop',
        bit_ofNat_pow 7 j (by decide), bit_ofNat_pow 6 j (by decide),
        show (255 : Nat) = 2 ^ 8 - 1 from rfl, show (511 : Nat) = 2 ^ 9 - 1 from rfl,
        bit_ofNat_pow_sub_one 8 j (by decide), bit_ofNat_pow_sub_one 9 j (by decide),
        BitVec.getLsbD_allOnes, hj, decide_true]
      cases (decide ((t.eval w).toNat = 0)) <;> simp [hj]
    · rw [BitVec.getLsbD_of_ge _ _ (by omega), testBit_ge_of_lt hRlt (by omega)]
  by_cases hZ : (t.eval w).toNat = 0
  · obtain ⟨z3, z2, z1⟩ := hzero hZ
    have v4 : (s5.1.eval w).toNat = 0 := by rw [e5, hZ]; simp [stepNat]
    have v3 : (s4.1.eval w).toNat = 0 := by rw [e4, v4]; simp [stepNat]
    have v2 : (s3.1.eval w).toNat = 0 := by rw [e3, v3]; simp [stepNat]
    have v1 : (s2.1.eval w).toNat = 0 := by rw [e2, v2]; simp [stepNat]
    have v0 : (s1.1.eval w).toNat = 0 := by rw [e1, v1]; simp [stepNat]
    rw [hZ, z3, z2, z1]
    simp only [and_self, decide_true, Bool.not_true, Bool.not_false, ite_false, Bool.false_eq_true,
      Bool.toNat_true]
    rw [show 128 * 1 + 64 * 1 + lz64 0 = 2 ^ 8 by rfl]
    apply hR _ (by decide)
    intro j hj
    rw [hZ, v4, v3, v2, v1, v0, z3, z2, z1, Nat.testBit_two_pow]
    rcases (by omega : j < 8 ∨ j = 8 ∨ 8 < j) with h | h | h
    · simp [h, show j < 9 by omega, show j ≠ 8 by omega, show ¬ (8 = j) by omega]
    · subst h; simp
    · simp [show ¬ j < 8 by omega, show ¬ j < 9 by omega, show j ≠ 5 by omega,
        show j ≠ 4 by omega, show j ≠ 3 by omega, show j ≠ 2 by omega, show j ≠ 1 by omega,
        show j ≠ 0 by omega, show ¬ (8 = j) by omega]
  · rw [ite_eq_right hZ, Nat.add_zero] at hcount
    rw [← hcount]
    simp only [hZ, decide_false, Bool.false_and, Bool.xor_false] at hR
    generalize decide (4294967296 ≤ (t.eval w).toNat) = n5 at hR
    generalize decide (281474976710656 ≤ (s5.1.eval w).toNat) = n4 at hR
    generalize decide (72057594037927936 ≤ (s4.1.eval w).toNat) = n3 at hR
    generalize decide (1152921504606846976 ≤ (s3.1.eval w).toNat) = n2 at hR
    generalize decide (4611686018427387904 ≤ (s2.1.eval w).toNat) = n1 at hR
    generalize decide (9223372036854775808 ≤ (s1.1.eval w).toNat) = n0 at hR
    generalize (!decide (X3 = 0#64 ∧ X2 = 0#64)) = a at hR
    generalize (!decide ((if a = true then X3 else X1) = 0#64)) = b at hR
    have hL : 128 * (!a).toNat + 64 * (!b).toNat + (32 * (!n5).toNat + 16 * (!n4).toNat +
        8 * (!n3).toNat + 4 * (!n2).toNat + 2 * (!n1).toNat + (!n0).toNat) =
        bitsNat [!n0, !n1, !n2, !n3, !n4, !n5, !b, !a] := by
      simp only [bitsNat]; omega
    rw [hL]
    apply hR _ (Nat.lt_of_lt_of_le (bitsNat_lt _) (Nat.pow_le_pow_right (by decide) (by simp)))
    intro j hj
    rw [testBit_bitsNat]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ 8 ≤ j) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · rw [getD_of_le (by simp; omega)]
      simp [show ¬ j < 8 by omega, show j ≠ 5 by omega, show j ≠ 4 by omega, show j ≠ 3 by omega,
        show j ≠ 2 by omega, show j ≠ 1 by omega, show j ≠ 0 by omega, show j ≠ 7 by omega,
        show j ≠ 6 by omega]

end PanZk.Zkvm.Word256
