-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3WideTimes
import Dreggference.Evm.P3NativeOrdinary
import Dreggference.Evm.P3OrdinaryTape

/-!
# The ordinary interpreter, one run at a time

`P3NativeOrdinary.progLayout` runs the tape of `P3OrdinaryTape.encode`. This file proves what
one run of the tape does.

* An instruction is four tape bytes, two big-endian 16-bit register numbers. `decode_hi` and
  `decode_lo` show that `operand` recovers each number (below `2^15`) times 32 from the word
  `MLOAD` reads at the instruction; `val_hdr` reads a run header.
* `step_xor` and `step_mul`: for each of the sixteen slots of the unrolled body,
  `step kind i` writes the `XOR`, or the `P3Wide.times` product, of the two registers the
  instruction names into register `dst + 32 i`, and changes no other memory than that register
  and, for a product, the 96 scratch bytes of `times`.
* `At` is the state after `j` instructions of a run of `len` operations of one kind that start
  at register `m0` (`Seg`: each reads registers below its own), for any input count `n0`:
  registers below `m0 + j` hold the packed words of `den n0`, `pos` and `dst` point at
  instruction and register `j`, and every byte from the tape on (`0x30000`) is still that of the
  tape image `T` the run's instructions are read from.
  `rest_loop` (the one-at-a-time loop) and `wide_loop` (sixteen at a time) keep it;
  `run_spec` composes the header with both loops: `run kind` from `Ready` (`pos` at a header
  holding `4 len`) ends with all `len` instructions done.

Every statement is at any hidden stack depth and allows any exceptional halt; `HaltOk R` and
`∀ e, R (.error e)` are the caller's (the fuel `evalStmt` gives a loop is an internal fault).
-/

namespace Dreggference.Evm.P3OrdinaryRun
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3WideTimes
open Dreggference.Evm.P3WideField (productNat)
open Dreggference.Evm.ViewCall (HaltOk rd upd)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq)
set_option autoImplicit false

/-! ## Words in memory -/

/-- The word `MLOAD` reads at `a`. -/
def val (F : Nat → UInt8) (a : Nat) : Nat := Bytes.toNat (rd F a 32)

theorem rd_length (F : Nat → UInt8) (a n : Nat) : (rd F a n).length = n := by simp [rd]

theorem val_lt (F : Nat → UInt8) (a : Nat) : val F a < 2 ^ 256 := by
  have := Bytes.toNat_lt (rd F a 32)
  rwa [rd_length] at this

theorem val_upd_same (F : Nat → UInt8) (a : Nat) {v : Nat} (hv : v < 2 ^ 256) :
    val (upd F a (word v)) a = v := by
  rw [val, rd_upd_word, toNat_word hv]

theorem val_upd_apart (F : Nat → UInt8) {a b : Nat} (bs : List UInt8) (hb : bs.length = 32)
    (h : b + 32 ≤ a ∨ a + 32 ≤ b) : val (upd F a bs) b = val F b := by
  rw [val, val, rd_upd_apart _ _ _ _ _ (by rw [hb]; exact h)]

/-- The address `add` computes from a word `v` and a constant `k`. -/
def addr (v k : Nat) : Nat := if k = 0 then v else (v + k) % 2 ^ 256

theorem addr_eq {v : Nat} (hv : v < 2 ^ 256) (k : Nat) : addr v k = (v + k) % 2 ^ 256 := by
  unfold addr; split
  · subst k; rw [Nat.add_zero, Nat.mod_eq_of_lt hv]
  · rfl

/-! ## Decoding an instruction -/

/-- A 16-bit number as two big-endian bytes, as `P3OrdinaryTape.pushU16BE` writes it. -/
def u16 (v : Nat) : List UInt8 := [UInt8.ofNat (v / 256 % 256), UInt8.ofNat (v % 256)]

theorem rd_split (F : Nat → UInt8) (a m n : Nat) : rd F a (m + n) = rd F a m ++ rd F (a + m) n := by
  simp only [rd, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp [Function.comp, Nat.add_assoc]

theorem go_append (acc : Nat) (xs ys : Bytes) :
    Bytes.toNat.go acc (xs ++ ys) = Bytes.toNat.go (Bytes.toNat.go acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih => exact ih _

theorem toNat_append (xs ys : Bytes) :
    Bytes.toNat (xs ++ ys) = Bytes.toNat xs * 256 ^ ys.length + Bytes.toNat ys := by
  show Bytes.toNat.go 0 (xs ++ ys) = _
  rw [go_append, toNat_go]; rfl

theorem toNat_u16u16 {A B : Nat} (hA : A < 2 ^ 16) (hB : B < 2 ^ 16) :
    Bytes.toNat (u16 A ++ u16 B) = A * 2 ^ 16 + B := by
  simp only [u16, List.cons_append, List.nil_append, toNat_cons', List.length_cons, List.length_nil,
    UInt8.toNat_ofNat']
  simp [Bytes.toNat, Bytes.toNat.go]
  omega

theorem testBit_mask (j : Nat) : Nat.testBit 0xfffe0 j = decide (5 ≤ j ∧ j < 20) := by
  by_cases h : j < 20
  · have key : ∀ k : Fin 20, Nat.testBit 0xfffe0 k.val = decide (5 ≤ k.val ∧ k.val < 20) := by decide
    exact key ⟨j, h⟩
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (0xfffe0 : Nat) < 2 ^ 20)
      (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp; omega

theorem and_mask (x : Nat) : x &&& 0xfffe0 = (x >>> 5) % 2 ^ 15 * 32 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, testBit_mask, show (32 : Nat) = 2 ^ 5 from rfl, Nat.testBit_mul_two_pow,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h1 : 5 ≤ j
  · rw [show 5 + (j - 5) = j by omega]
    by_cases h2 : j < 20
    · simp [h1, h2, show j - 5 < 15 by omega]
    · simp [h1, h2, show ¬ j - 5 < 15 by omega]
  · simp [h1]

/-- The word `MLOAD` reads at an instruction, from its four bytes. -/
theorem val_instr {F : Nat → UInt8} {p A B : Nat} (h : rd F p 4 = u16 A ++ u16 B) (hA : A < 2 ^ 16)
    (hB : B < 2 ^ 16) : ∃ r, r < 2 ^ 224 ∧ val F p = (A * 2 ^ 16 + B) * 2 ^ 224 + r := by
  refine ⟨Bytes.toNat (rd F (p + 4) 28), ?_, ?_⟩
  · have := Bytes.toNat_lt (rd F (p + 4) 28); rwa [rd_length] at this
  · rw [val, show (32 : Nat) = 4 + 28 from rfl, rd_split, toNat_append, h, toNat_u16u16 hA hB,
      rd_length]

theorem shift_top {T r : Nat} (hr : r < 2 ^ 224) (k : Nat) :
    (T * 2 ^ 224 + r) >>> (224 + k) = T >>> k := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_add, ← Nat.div_div_eq_div_mul,
    Nat.mul_comm T, Nat.mul_add_div (Nat.two_pow_pos 224), Nat.div_eq_of_lt hr, Nat.add_zero]

/-- `operand i 235` reads the first register number. -/
theorem decode_hi {F : Nat → UInt8} {p A B : Nat} (h : rd F p 4 = u16 A ++ u16 B) (hA : A < 2 ^ 16)
    (hB : B < 2 ^ 16) : (val F p >>> 235) &&& 0xfffe0 = A % 2 ^ 15 * 32 := by
  obtain ⟨r, hr, e⟩ := val_instr h hA hB
  rw [and_mask, e, ← Nat.shiftRight_add, show 235 + 5 = 224 + 16 from rfl, shift_top hr,
    Nat.shiftRight_eq_div_pow, Nat.mul_comm A, Nat.mul_add_div (Nat.two_pow_pos 16),
    Nat.div_eq_of_lt hB, Nat.add_zero]

/-- `operand i 219` reads the second. -/
theorem decode_lo {F : Nat → UInt8} {p A B : Nat} (h : rd F p 4 = u16 A ++ u16 B) (hA : A < 2 ^ 16)
    (hB : B < 2 ^ 16) : (val F p >>> 219) &&& 0xfffe0 = B % 2 ^ 15 * 32 := by
  obtain ⟨r, hr, e⟩ := val_instr h hA hB
  rw [and_mask, e, ← Nat.shiftRight_add, show 219 + 5 = 224 + 0 from rfl, shift_top hr,
    Nat.shiftRight_zero, show A * 2 ^ 16 + B = B + (2 * A) * 2 ^ 15 by
      rw [show (2 : Nat) ^ 16 = 2 * 2 ^ 15 from rfl]; rw [Nat.mul_assoc, Nat.mul_comm A]; omega,
    Nat.add_mul_mod_self_right]

/-! ## One step -/

/-- The register address `operand i off` computes from memory `F`. -/
def opnd (F : Nat → UInt8) (i off : Nat) : Nat :=
  (val F (addr (val F 0x400) (4 * i)) >>> off) &&& 0xfffe0

/-- The two operand loads of slot `i`. -/
def ldA (i : Nat) : EvmStmt := EvmDsl.eMload (P3NativeOrdinary.operand i 235)
def ldB (i : Nat) : EvmStmt := EvmDsl.eMload (P3NativeOrdinary.operand i 219)

/-- The statement after the value in `mstore`. -/
def tailOf : EvmStmt → EvmStmt
  | .seq _ t => t
  | s => s

theorem step_mul_eq (i : Nat) :
    P3NativeOrdinary.step true i = .seq (P3Wide.times (ldA i) (ldB i)) (tailOf (P3NativeOrdinary.step true i)) :=
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem step_xor_run (cd : Bytes) (F : Nat → UInt8) (st : List Nat) : ∀ i : Nat, i < 16 →
    prun cd (P3NativeOrdinary.step false i) (F, st) =
      some (upd F (addr (val F 0x420) (32 * i)) (word (val F (opnd F i 235) ^^^ val F (opnd F i 219))), st)
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | _ + 16, h => absurd h (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem ldA_run (cd : Bytes) (F : Nat → UInt8) (st : List Nat) : ∀ i : Nat, i < 16 →
    prun cd (ldA i) (F, st) = some (F, val F (opnd F i 235) :: st)
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | _ + 16, h => absurd h (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem ldB_run (cd : Bytes) (F : Nat → UInt8) (st : List Nat) : ∀ i : Nat, i < 16 →
    prun cd (ldB i) (F, st) = some (F, val F (opnd F i 219) :: st)
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | _ + 16, h => absurd h (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem tail_run (cd : Bytes) (F : Nat → UInt8) (v : Nat) (st : List Nat) : ∀ i : Nat, i < 16 →
    prun cd (tailOf (P3NativeOrdinary.step true i)) (F, v :: st) =
      some (upd F (addr (val F 0x420) (32 * i)) (word v), st)
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | _ + 16, h => absurd h (by omega)

/-- Register `r`'s address, `P3NativeOrdinary.reg r`. -/
def regAt (r : Nat) : Nat := (P3OrdinaryTape.regBase + r) * 32

theorem regAt_eq (r : Nat) : P3NativeOrdinary.reg r = regAt r := by
  simp only [P3NativeOrdinary.reg, P3NativeOrdinary.regs, regAt, P3OrdinaryTape.regBase]; omega

/-- Slot `i` of an instruction run: the instruction at `P + 4 i` names registers `a` and `b`. -/
structure Slot (F : Nat → UInt8) (i a b : Nat) : Prop where
  bound : val F 0x400 + 4 * i < 2 ^ 256
  code : rd F (val F 0x400 + 4 * i) 4 =
    u16 (P3OrdinaryTape.regBase + a) ++ u16 (P3OrdinaryTape.regBase + b)
  ha : P3OrdinaryTape.regBase + a < 2 ^ 15
  hb : P3OrdinaryTape.regBase + b < 2 ^ 15

theorem Slot.opnd_a {F : Nat → UInt8} {i a b : Nat} (h : Slot F i a b) : opnd F i 235 = regAt a := by
  unfold opnd
  rw [addr_eq (val_lt F _), Nat.mod_eq_of_lt h.bound,
    decode_hi h.code (Nat.lt_trans h.ha (by decide)) (Nat.lt_trans h.hb (by decide)),
    Nat.mod_eq_of_lt h.ha]
  rfl

theorem Slot.opnd_b {F : Nat → UInt8} {i a b : Nat} (h : Slot F i a b) : opnd F i 219 = regAt b := by
  unfold opnd
  rw [addr_eq (val_lt F _), Nat.mod_eq_of_lt h.bound,
    decode_lo h.code (Nat.lt_trans h.ha (by decide)) (Nat.lt_trans h.hb (by decide)),
    Nat.mod_eq_of_lt h.hb]
  rfl

variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

/-- **An XOR slot**: register `dst + 32 i` receives the `XOR` of the two named registers. -/
theorem step_xor (hR : HaltOk R) {i : Nat} (hi : i < 16) {F : Nat → UInt8} {a b : Nat}
    (h : Slot F i a b) (st : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F st)
      (Line w (upd F (addr (val F 0x420) (32 * i)) (word (val F (regAt a) ^^^ val F (regAt b)))) st) R
      (P3NativeOrdinary.step false i) := by
  have e := step_xor_run ctx.calldata F st i hi
  rw [h.opnd_a, h.opnd_b] at e
  exact prun_sound hR _ e

theorem val_scratch (F : Nat → UInt8) (x y : Nat) {a : Nat} (ha : 96 ≤ a) :
    val (scratch F x y) a = val F a := by
  unfold val rd
  congr 1
  apply List.map_congr_left
  intro k _
  exact scratch_frame F x y _ (by omega)

/-- **A product slot**: register `dst + 32 i` receives the `P3Wide.times` product of the two
named registers; `times` also writes its 96 scratch bytes. -/
theorem step_mul (hR : HaltOk R) (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank)
    {i : Nat} (hi : i < 16) {F : Nat → UInt8} {a b : Nat} (h : Slot F i a b) (st : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F st)
      (Line w (upd (scratch F (val F (regAt a)) (val F (regAt b))) (addr (val F 0x420) (32 * i))
        (word (productNat (val F (regAt a)) (val F (regAt b))))) st) R
      (P3NativeOrdinary.step true i) := by
  rw [step_mul_eq]
  have ea := ldA_run ctx.calldata F st i hi
  have eb := ldB_run ctx.calldata F (val F (regAt a) :: st) i hi
  rw [h.opnd_a] at ea
  rw [h.opnd_b] at eb
  have et := tail_run ctx.calldata (scratch F (val F (regAt a)) (val F (regAt b)))
    (productNat (val F (regAt a)) (val F (regAt b))) st i hi
  rw [val_scratch _ _ _ (by decide)] at et
  exact hoare_seq (times_words hR hfn hrank (val_lt _ _) (val_lt _ _) (prun_sound hR _ ea)
    (prun_sound hR _ eb)) (prun_sound hR _ et)


/-! ## Memory agreement -/

theorem rd_congr {F G : Nat → UInt8} {q n : Nat} (h : ∀ k, q ≤ k → k < q + n → G k = F k) :
    rd G q n = rd F q n := by
  unfold rd
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  exact h _ (by omega) (by omega)

theorem val_congr {F G : Nat → UInt8} {q : Nat} (h : ∀ k, q ≤ k → k < q + 32 → G k = F k) :
    val G q = val F q := by
  unfold val; rw [rd_congr h]

theorem upd_apart (F : Nat → UInt8) (i : Nat) (bs : List UInt8) {k : Nat}
    (h : k < i ∨ i + bs.length ≤ k) : upd F i bs k = F k := by
  unfold upd; rw [ite_eq_right (by omega)]

theorem val_word (F : Nat → UInt8) (i : Nat) {v : Nat} (hv : v < 2 ^ 256) :
    val (upd F i (word v)) i = v := val_upd_same F i hv

/-! ## Runs -/

open Dreggference.Evm.P3OrdinaryTape (den regBase opVal)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideField (rep rep_add product_rep rep_lt)
open Dsig.Piop CommRingOps

section Runs
variable (ops : Array (Bool × Nat × Nat)) (inp : Nat → F)

theorem den_at {n0 n : Nat} {k : Bool} {a b : Nat} (hn : n0 ≤ n)
    (h : ops[n - n0]? = some (k, a, b)) (ha : a < n) (hb : b < n) :
    den n0 ops inp n = opVal k (den n0 ops inp a) (den n0 ops inp b) := by
  rw [den, ite_eq_right (by omega), h]
  simp only
  rw [ite_eq_left ⟨ha, hb⟩]

/-- Agreement from the tape start on. -/
def Above (F G : Nat → UInt8) : Prop := ∀ k, 0x30000 ≤ k → G k = F k

theorem Above.step {T F G : Nat → UInt8} (h : Above T F) (hG : ∀ k, 0x30000 ≤ k → G k = F k) :
    Above T G := fun k hk => (hG k hk).trans (h k hk)

/-- Updating the two interpreter pointers leaves the fetched tape intact. -/
theorem above_pointers (F : Nat → UInt8) (pos dst : Nat) :
    Above F (upd (upd F 0x400 (word pos)) 0x420 (word dst)) := by
  intro k hk
  rw [upd_apart _ _ _ (by rw [word_length]; omega), upd_apart _ _ _ (by rw [word_length]; omega)]

/-- The `len` operations from register `m0` on are a run of `kind`, each reading registers below
its own, and their instructions are written at `P0` of the tape bytes `T`. -/
structure Seg (n0 : Nat) (kind : Bool) (T : Nat → UInt8) (P0 m0 len : Nat) : Prop where
  base : n0 ≤ m0
  hP : 0x30000 ≤ P0
  ins : ∀ j, j < len → ∃ a b, ops[m0 + j - n0]? = some (kind, a, b) ∧ a < m0 + j ∧
    b < m0 + j ∧ regBase + a < 2 ^ 15 ∧ regBase + b < 2 ^ 15 ∧
    rd T (P0 + 4 * j) 4 = u16 (regBase + a) ++ u16 (regBase + b)

theorem Seg.code {n0 : Nat} {kind : Bool} {T F : Nat → UInt8} {P0 m0 len : Nat}
    (h : Seg ops n0 kind T P0 m0 len) (hF : Above T F) {j : Nat} {bs : List UInt8}
    (hc : rd T (P0 + 4 * j) 4 = bs) : rd F (P0 + 4 * j) 4 = bs := by
  rw [rd_congr (fun k hk _ => hF k (by have := h.hP; omega)), hc]

/-- The interpreter after `j` instructions of a run: registers below `m0 + j` hold their values,
`pos` is at instruction `j`, `dst` at register `m0 + j`, `endRun` at the end of the run, and the
memory from the tape on is still `T`. -/
structure At (n0 : Nat) (kind : Bool) (T F : Nat → UInt8) (P0 m0 len j : Nat) : Prop where
  seg : Seg ops n0 kind T P0 m0 len
  tape : Above T F
  regs : ∀ r, r < m0 + j → val F (regAt r) = rep (den n0 ops inp r)
  pos : val F 0x400 = P0 + 4 * j
  dst : val F 0x420 = regAt (m0 + j)
  endr : val F 0x440 = P0 + 4 * len
  hj : j ≤ len
  top : P0 + 4 * len + 64 < 2 ^ 256
  room : regAt (m0 + len) ≤ 0x30000

/-- What one instruction does to the registers: register `r` set to `v`, nothing else at or
above byte 96 changed. -/
structure Sets (F G : Nat → UInt8) (r v : Nat) : Prop where
  val : val G (regAt r) = v
  rest : ∀ k, 96 ≤ k → (k < regAt r ∨ regAt r + 32 ≤ k) → G k = F k

theorem sets_xor (F : Nat → UInt8) (r x : Nat) (hx : x < 2 ^ 256) :
    Sets F (upd F (regAt r) (word x)) r x :=
  ⟨val_word F _ hx, fun k _ h => upd_apart F _ _ (by rw [word_length]; omega)⟩

theorem sets_mul (F : Nat → UInt8) (r x y : Nat) (_hr : 96 ≤ regAt r) :
    Sets F (upd (scratch F x y) (regAt r) (word (productNat x y))) r (productNat x y) :=
  ⟨val_word _ _ (productNat_lt x y), fun k hk h => by
    rw [upd_apart _ _ _ (by rw [word_length]; omega), scratch_frame _ _ _ _ hk]⟩

theorem regAt_ge (r : Nat) : 8352 ≤ regAt r := by unfold regAt regBase; omega

/-- The value an instruction of `kind` computes from the words of its two registers. -/
def kval (kind : Bool) (x y : Nat) : Nat := if kind then productNat x y else x ^^^ y

theorem kval_rep (kind : Bool) (x y : F) : kval kind (rep x) (rep y) = rep (opVal kind x y) := by
  cases kind
  · show rep x ^^^ rep y = rep (add x y); rw [rep_add]
  · show productNat (rep x) (rep y) = rep (mul x y); rw [product_rep]

/-- One instruction, at the memory level: after `Sets` for the next register, `pos` advanced by
4 and `dst` by 32, the run is one instruction further. -/
theorem At.next {n0 : Nat} {kind : Bool} {T F G : Nat → UInt8} {P0 m0 len j : Nat}
    (h : At ops inp n0 kind T F P0 m0 len j) (hj : j < len) {a b : Nat}
    (hop : ops[m0 + j - n0]? = some (kind, a, b)) (ha : a < m0 + j) (hb : b < m0 + j)
    (hG : Sets F G (m0 + j) (kval kind (val F (regAt a)) (val F (regAt b)))) :
    At ops inp n0 kind T
      (upd (upd G 0x400 (word ((val G 0x400 + 4) % 2 ^ 256))) 0x420
        (word ((val (upd G 0x400 (word ((val G 0x400 + 4) % 2 ^ 256))) 0x420 + 32) % 2 ^ 256)))
      P0 m0 len (j + 1) := by
  have room := h.room
  have rge := regAt_ge (m0 + j)
  have rlt : regAt (m0 + j) + 32 ≤ 0x30000 := by
    have : regAt (m0 + j) + 32 ≤ regAt (m0 + len) := by unfold regAt regBase; omega
    omega
  -- `G` agrees with `F` on the slots and the tape
  have g400 : val G 0x400 = val F 0x400 := val_congr fun k h1 h2 => hG.rest k (by omega) (by omega)
  have g420 : val G 0x420 = val F 0x420 := val_congr fun k h1 h2 => hG.rest k (by omega) (by omega)
  have g440 : val G 0x440 = val F 0x440 := val_congr fun k h1 h2 => hG.rest k (by omega) (by omega)
  have hpos : (val G 0x400 + 4) % 2 ^ 256 = P0 + 4 * (j + 1) := by
    rw [g400, h.pos, Nat.mod_eq_of_lt (by have := h.top; omega)]; omega
  rw [hpos]
  have v420 : val (upd G 0x400 (word (P0 + 4 * (j + 1)))) 0x420 = regAt (m0 + j) := by
    rw [val_upd_apart _ _ (word_length _) (by omega), g420, h.dst]
  rw [v420, show (regAt (m0 + j) + 32) % 2 ^ 256 = regAt (m0 + (j + 1)) by
    rw [Nat.mod_eq_of_lt (by omega)]; unfold regAt regBase; omega]
  have up (H : Nat → UInt8) (a1 : Nat) (v : Nat) (k : Nat) (hk : k < a1 ∨ a1 + 32 ≤ k) :
      upd H a1 (word v) k = H k := upd_apart H a1 (word v) (by rw [word_length]; exact hk)
  refine ⟨h.seg, h.tape.step fun k hk => ?_, ?_, ?_, ?_, ?_, by omega, h.top, h.room⟩
  · rw [up _ _ _ k (by omega), up _ _ _ k (by omega), hG.rest k (by omega) (by omega)]
  · intro r hr
    rw [val_upd_apart _ _ (word_length _) (by unfold regAt regBase; omega),
      val_upd_apart _ _ (word_length _) (by unfold regAt regBase; omega)]
    by_cases e : r = m0 + j
    · subst e
      rw [hG.val, h.regs a ha, h.regs b hb, kval_rep,
        den_at ops inp (by have := h.seg.base; omega) hop ha hb]
    · rw [val_congr fun k h1 h2 => hG.rest k (by unfold regAt regBase at *; omega)
          (by unfold regAt regBase at *; omega), h.regs r (by omega)]
  · rw [val_upd_apart _ _ (word_length _) (by omega), val_word _ _ (by omega)]
  · exact val_word _ _ (by unfold regAt regBase at *; omega)
  · rw [val_upd_apart _ _ (word_length _) (by omega), val_upd_apart _ _ (word_length _) (by omega),
      g440, h.endr]

end Runs

/-! ## The parts of a run -/

/-- Statement `n` of a `seq` spine (the last one for `n` past the end). -/
def part : Nat → EvmStmt → EvmStmt
  | 0, .seq a _ => a
  | n + 1, .seq _ r => part n r
  | _, s => s

def cnd : EvmStmt → EvmStmt
  | .whileNz c _ => c
  | s => s

def bdy : EvmStmt → EvmStmt
  | .whileNz _ b => b
  | s => s

theorem run_eq (kind : Bool) : P3NativeOrdinary.run kind =
    .seq (part 0 (P3NativeOrdinary.run kind)) (.seq (part 1 (P3NativeOrdinary.run kind))
      (.seq (part 2 (P3NativeOrdinary.run kind))
        (.seq (.whileNz (cnd (part 3 (P3NativeOrdinary.run kind))) (bdy (part 3 (P3NativeOrdinary.run kind))))
          (.whileNz (cnd (part 4 (P3NativeOrdinary.run kind))) (bdy (part 4 (P3NativeOrdinary.run kind))))))) :=
  rfl

set_option maxRecDepth 100000 in
theorem rest_cond_run (cd : Bytes) (kind : Bool) (F : Nat → UInt8) (st : List Nat) :
    prun cd (cnd (part 4 (P3NativeOrdinary.run kind))) (F, st) =
      some (F, (if val F 0x400 < val F 0x440 then 1 else 0) :: st) := by
  cases kind <;> rfl

theorem rest_body_eq (kind : Bool) : bdy (part 4 (P3NativeOrdinary.run kind)) =
    .seq (P3NativeOrdinary.step kind 0) (.seq (P3NativeOrdinary.inc P3NativeOrdinary.pos 4)
      (P3NativeOrdinary.inc P3NativeOrdinary.dst 32)) := by
  cases kind <;> rfl

set_option maxRecDepth 100000 in
theorem incs_run (cd : Bytes) (G : Nat → UInt8) (st : List Nat) :
    prun cd (.seq (P3NativeOrdinary.inc P3NativeOrdinary.pos 4) (P3NativeOrdinary.inc P3NativeOrdinary.dst 32))
      (G, st) =
    some (upd (upd G 0x400 (word ((val G 0x400 + 4) % 2 ^ 256))) 0x420
        (word ((val (upd G 0x400 (word ((val G 0x400 + 4) % 2 ^ 256))) 0x420 + 32) % 2 ^ 256)), st) := by
  rfl

theorem hoare_ex {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
    {R : Except Fault Frame.Exit → Prop} {α : Type} {P : α → Frame.State → Prop}
    {Q : Frame.State → Prop} {s : EvmStmt} (h : ∀ x, EvmHoare fns ctx rank hidden (P x) Q R s) :
    EvmHoare fns ctx rank hidden (fun t => ∃ x, P x t) Q R s := fun t ⟨x, hx⟩ => h x t hx

/-- A condition that pushes `c`: `Branch` holds when the facts for each outcome hold. -/
theorem branch_of_line {w : World} {F : Nat → UInt8} {c : Nat} {Ib Q : Frame.State → Prop}
    (hb : c ≠ 0 → ∀ t, Line w F [] t → Ib t) (hq : c = 0 → ∀ t, Line w F [] t → Q t)
    {s : Frame.State} (hs : Line w F [c] s) : Branch Ib Q s := by
  obtain ⟨x, rest, hl, hx, hr⟩ := map_cons1 hs.2.2
  refine ⟨x, rest, hl, fun t k e => ⟨fun hc => hb ?_ t ?_, fun hc => hq ?_ t ?_⟩⟩
  · intro h0; apply hc; apply U256.toNat_inj; rw [hx, h0]; rfl
  · exact ⟨k.1.trans hs.1, k.2.trans hs.2.1, by rw [e, hr]⟩
  · rw [← hx, hc]; rfl
  · exact ⟨k.1.trans hs.1, k.2.trans hs.2.1, by rw [e, hr]⟩

section Loops
variable (ops : Array (Bool × Nat × Nat)) (inp : Nat → F)
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

/-- One instruction of a run with its `pos` and `dst` increments, as a Hoare triple. -/
theorem one_instr (hR : HaltOk R) (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank)
    {n0 : Nat} {kind : Bool} {T F : Nat → UInt8} {P0 m0 len j : Nat}
    (h : At ops inp n0 kind T F P0 m0 len j) (hj : j < len) :
    EvmHoare fns ctx rank hidden (Line w F [])
      (fun s => ∃ G, Line w G [] s ∧ At ops inp n0 kind T G P0 m0 len (j + 1)) R
      (.seq (P3NativeOrdinary.step kind 0) (.seq (P3NativeOrdinary.inc P3NativeOrdinary.pos 4)
        (P3NativeOrdinary.inc P3NativeOrdinary.dst 32))) := by
  obtain ⟨a, b, hop, ha, hb, ha', hb', hc⟩ := h.seg.ins j hj
  have slot : Slot F 0 a b :=
    ⟨by rw [h.pos]; have := h.top; omega,
     by rw [h.pos, Nat.mul_zero, Nat.add_zero]; exact h.seg.code ops h.tape hc, ha', hb'⟩
  have hd : addr (val F 0x420) (32 * 0) = regAt (m0 + j) := by rw [h.dst]; rfl
  have rge := regAt_ge (m0 + j)
  cases kind
  · have st := step_xor (fns := fns) (ctx := ctx) (rank := rank) (hidden := hidden) (w := w) hR
      (i := 0) (by decide) slot []
    rw [hd] at st
    refine hoare_seq st ?_
    have e := incs_run ctx.calldata (upd F (regAt (m0 + j)) (word (val F (regAt a) ^^^ val F (regAt b)))) []
    refine Tactics.hoare_weaken (fun _ h => h) (fun t ht => ⟨_, ht, ?_⟩) (fun _ h => h) (prun_sound hR _ e)
    exact h.next ops inp hj hop ha hb (sets_xor F _ _ (Nat.xor_lt_two_pow (val_lt _ _) (val_lt _ _)))
  · have st := step_mul (fns := fns) (ctx := ctx) (rank := rank) (hidden := hidden) (w := w) hR hfn
      hrank (i := 0) (by decide) slot []
    rw [hd] at st
    refine hoare_seq st ?_
    have e := incs_run ctx.calldata (upd (scratch F (val F (regAt a)) (val F (regAt b))) (regAt (m0 + j))
      (word (productNat (val F (regAt a)) (val F (regAt b))))) []
    refine Tactics.hoare_weaken (fun _ h => h) (fun t ht => ⟨_, ht, ?_⟩) (fun _ h => h) (prun_sound hR _ e)
    exact h.next ops inp hj hop ha hb (sets_mul F _ _ _ (by omega))

/-- **The remainder loop of a run** finishes the run: from any number `j` of instructions done,
`whileDo (pos < endRun) (step 0; pos += 4; dst += 32)` ends with all `len` done. -/
theorem rest_loop (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn)
    (hrank : 0 < rank) (n0 : Nat) (kind : Bool) (T : Nat → UInt8) (P0 m0 len : Nat) :
    EvmHoare fns ctx rank hidden (fun s => ∃ F j, Line w F [] s ∧ At ops inp n0 kind T F P0 m0 len j)
      (fun s => ∃ F, Line w F [] s ∧ At ops inp n0 kind T F P0 m0 len len) R
      (.whileNz (cnd (part 4 (P3NativeOrdinary.run kind))) (bdy (part 4 (P3NativeOrdinary.run kind)))) := by
  refine hoare_while hR hE
    (Ib := fun s => ∃ F j, Line w F [] s ∧ At ops inp n0 kind T F P0 m0 len j ∧ j < len)
    (fun s t ⟨F, j, hs, ha⟩ k e => ⟨F, j, line_stable w F [] s t hs k e, ha⟩) ?_ ?_
  · refine hoare_ex fun F => hoare_ex fun j => ?_
    intro s ⟨hs, ha⟩
    have spec := prun_sound (fns := fns) (rank := rank) (hidden := hidden) (w := w) hR _
      (rest_cond_run ctx.calldata kind F []) s hs
    revert spec
    cases evalStmt fns ctx rank (cnd (part 4 (P3NativeOrdinary.run kind))) hidden s with
    | halt out => exact id
    | cont s' =>
      intro spec
      refine branch_of_line (fun hc t ht => ⟨F, j, ht, ha, ?_⟩) (fun hc t ht => ⟨F, ht, ?_⟩) spec
      · rw [ha.pos, ha.endr] at hc
        by_cases h' : P0 + 4 * j < P0 + 4 * len
        · omega
        · rw [ite_eq_right h'] at hc; exact absurd rfl hc
      · rw [ha.pos, ha.endr] at hc
        have hj : len ≤ j := by
          by_cases h' : P0 + 4 * j < P0 + 4 * len
          · rw [ite_eq_left h'] at hc; exact absurd hc (by decide)
          · omega
        have := ha.hj
        obtain rfl : j = len := by omega
        exact ha
  · rw [rest_body_eq]
    refine hoare_ex fun F => hoare_ex fun j => ?_
    intro s ⟨hs, ha, hj⟩
    exact Tactics.hoare_weaken (fun _ h => h) (fun t ⟨G, ht, hg⟩ => ⟨G, j + 1, ht, hg⟩) (fun _ h => h)
      (one_instr ops inp hR hfn hrank ha hj) s hs

/-- Inside the sixteen-wide body: `j` instructions done before it, `i` of its slots done. -/
structure Mid (n0 : Nat) (kind : Bool) (T F : Nat → UInt8) (P0 m0 len j i : Nat) : Prop where
  seg : Seg ops n0 kind T P0 m0 len
  tape : Above T F
  regs : ∀ r, r < m0 + j + i → val F (regAt r) = rep (den n0 ops inp r)
  pos : val F 0x400 = P0 + 4 * j
  dst : val F 0x420 = regAt (m0 + j)
  endr : val F 0x440 = P0 + 4 * len
  hji : j + 16 ≤ len
  hi : i ≤ 16
  top : P0 + 4 * len + 64 < 2 ^ 256
  room : regAt (m0 + len) ≤ 0x30000

theorem Mid.step {n0 : Nat} {kind : Bool} {T F G : Nat → UInt8} {P0 m0 len j i : Nat}
    (h : Mid ops inp n0 kind T F P0 m0 len j i) (hi : i < 16) {a b : Nat}
    (hop : ops[m0 + j + i - n0]? = some (kind, a, b)) (ha : a < m0 + j + i)
    (hb : b < m0 + j + i)
    (hG : Sets F G (m0 + j + i) (kval kind (val F (regAt a)) (val F (regAt b)))) :
    Mid ops inp n0 kind T G P0 m0 len j (i + 1) := by
  have room := h.room
  have rge := regAt_ge (m0 + j + i)
  have rlt : regAt (m0 + j + i) + 32 ≤ 0x30000 := by
    have : regAt (m0 + j + i) + 32 ≤ regAt (m0 + len) := by
      have := h.hji; unfold regAt regBase; omega
    omega
  have sl (q : Nat) (hq0 : 96 ≤ q) (hq : q + 32 ≤ 8352) : val G q = val F q :=
    val_congr fun k h1 h2 => hG.rest k (by omega) (by omega)
  refine ⟨h.seg, h.tape.step fun k hk => hG.rest k (by omega) (by omega), ?_,
    by rw [sl _ (by decide) (by decide), h.pos], by rw [sl _ (by decide) (by decide), h.dst],
    by rw [sl _ (by decide) (by decide), h.endr], h.hji, by omega, h.top, h.room⟩
  intro r hr
  by_cases e : r = m0 + j + i
  · subst e
    rw [hG.val, h.regs a ha, h.regs b hb, kval_rep,
      den_at ops inp (by have := h.seg.base; omega) hop ha hb]
  · rw [val_congr fun k h1 h2 => hG.rest k (by unfold regAt regBase at *; omega)
        (by unfold regAt regBase at *; omega), h.regs r (by omega)]

theorem dst_addr {F : Nat → UInt8} {D i : Nat} (hD : val F 0x420 = regAt D) (hr : regAt (D + i) < 2 ^ 256) :
    addr (val F 0x420) (32 * i) = regAt (D + i) := by
  rw [hD]; unfold addr
  split
  · rename_i h; have : i = 0 := by omega
    subst this; rfl
  · rw [Nat.mod_eq_of_lt (by unfold regAt regBase at *; omega)]; unfold regAt regBase; omega

/-- Slot `i` of the sixteen-wide body as a Hoare triple. -/
theorem slot_hoare (hR : HaltOk R) (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank)
    (n0 : Nat) (kind : Bool) (T : Nat → UInt8) (P0 m0 len j i : Nat) (hi : i < 16) :
    EvmHoare fns ctx rank hidden (fun s => ∃ F, Line w F [] s ∧ Mid ops inp n0 kind T F P0 m0 len j i)
      (fun s => ∃ G, Line w G [] s ∧ Mid ops inp n0 kind T G P0 m0 len j (i + 1)) R
      (P3NativeOrdinary.step kind i) := by
  refine hoare_ex fun F => ?_
  intro s ⟨hs, h⟩
  have hji := h.hji
  obtain ⟨a, b, hop, ha, hb, ha', hb', hc⟩ := h.seg.ins (j + i) (by omega)
  have slot : Slot F i a b :=
    ⟨by rw [h.pos]; have := h.top; omega,
     by rw [h.pos, show P0 + 4 * j + 4 * i = P0 + 4 * (j + i) by omega]; exact h.seg.code ops h.tape hc,
     ha', hb'⟩
  have hd : addr (val F 0x420) (32 * i) = regAt (m0 + j + i) :=
    dst_addr h.dst (by have := h.room; unfold regAt regBase at *; omega)
  have rge := regAt_ge (m0 + j + i)
  have hop' : ops[m0 + j + i - n0]? = some (kind, a, b) := by rw [Nat.add_assoc]; exact hop
  cases kind
  · have st := step_xor (fns := fns) (ctx := ctx) (rank := rank) (hidden := hidden) (w := w) hR hi slot []
    rw [hd] at st
    exact Tactics.hoare_weaken (fun _ h => h) (fun t ht => ⟨_, ht, h.step ops inp hi hop'
      (by omega) (by omega) (sets_xor F _ _ (Nat.xor_lt_two_pow (val_lt _ _) (val_lt _ _)))⟩)
      (fun _ h => h) st s hs
  · have st := step_mul (fns := fns) (ctx := ctx) (rank := rank) (hidden := hidden) (w := w) hR hfn
      hrank hi slot []
    rw [hd] at st
    exact Tactics.hoare_weaken (fun _ h => h) (fun t ht => ⟨_, ht, h.step ops inp hi hop'
      (by omega) (by omega) (sets_mul F _ _ _ (by omega))⟩) (fun _ h => h) st s hs

theorem chain (hR : HaltOk R) (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank)
    (n0 : Nat) (kind : Bool) (T : Nat → UInt8) (P0 m0 len j : Nat) : ∀ n i, i + n = 16 → 0 < n →
    EvmHoare fns ctx rank hidden (fun s => ∃ F, Line w F [] s ∧ Mid ops inp n0 kind T F P0 m0 len j i)
      (fun s => ∃ G, Line w G [] s ∧ Mid ops inp n0 kind T G P0 m0 len j 16) R
      (EvmDsl.seqList ((List.range' i n).map (P3NativeOrdinary.step kind)))
  | 0, _, _, h => absurd h (by decide)
  | 1, i, h, _ => by
    obtain rfl : i = 15 := by omega
    exact slot_hoare ops inp hR hfn hrank n0 kind T P0 m0 len j 15 (by decide)
  | n + 2, i, h, _ =>
    hoare_seq (slot_hoare ops inp hR hfn hrank n0 kind T P0 m0 len j i (by omega))
      (chain hR hfn hrank n0 kind T P0 m0 len j (n + 1) (i + 1) (by omega) (by omega))

set_option maxRecDepth 100000 in
theorem wide_cond_run (cd : Bytes) (kind : Bool) (F : Nat → UInt8) (st : List Nat) :
    prun cd (cnd (part 3 (P3NativeOrdinary.run kind))) (F, st) =
      some (F, (if (if val F 0x440 < (val F 0x400 + 64) % 2 ^ 256 then 1 else 0) = 0 then 1 else 0) :: st) := by
  cases kind <;> rfl

theorem wide_body_eq (kind : Bool) : bdy (part 3 (P3NativeOrdinary.run kind)) =
    .seq (EvmDsl.seqList ((List.range' 0 16).map (P3NativeOrdinary.step kind)))
      (.seq (P3NativeOrdinary.inc P3NativeOrdinary.pos 64) (P3NativeOrdinary.inc P3NativeOrdinary.dst 512)) := by
  cases kind <;> rfl

set_option maxRecDepth 100000 in
theorem wide_incs_run (cd : Bytes) (G : Nat → UInt8) (st : List Nat) :
    prun cd (.seq (P3NativeOrdinary.inc P3NativeOrdinary.pos 64) (P3NativeOrdinary.inc P3NativeOrdinary.dst 512))
      (G, st) =
    some (upd (upd G 0x400 (word ((val G 0x400 + 64) % 2 ^ 256))) 0x420
        (word ((val (upd G 0x400 (word ((val G 0x400 + 64) % 2 ^ 256))) 0x420 + 512) % 2 ^ 256)), st) := by
  rfl

theorem Mid.of_at {n0 : Nat} {kind : Bool} {T F : Nat → UInt8} {P0 m0 len j : Nat}
    (h : At ops inp n0 kind T F P0 m0 len j) (hj : j + 16 ≤ len) : Mid ops inp n0 kind T F P0 m0 len j 0 :=
  ⟨h.seg, h.tape, fun r hr => h.regs r (by omega), h.pos, h.dst, h.endr, hj, by decide, h.top, h.room⟩

theorem Mid.close {n0 : Nat} {kind : Bool} {T F : Nat → UInt8} {P0 m0 len j : Nat}
    (h : Mid ops inp n0 kind T F P0 m0 len j 16) :
    At ops inp n0 kind T
      (upd (upd F 0x400 (word ((val F 0x400 + 64) % 2 ^ 256))) 0x420
        (word ((val (upd F 0x400 (word ((val F 0x400 + 64) % 2 ^ 256))) 0x420 + 512) % 2 ^ 256)))
      P0 m0 len (j + 16) := by
  have room := h.room
  have hji := h.hji
  have top := h.top
  have hpos : (val F 0x400 + 64) % 2 ^ 256 = P0 + 4 * (j + 16) := by
    rw [h.pos, Nat.mod_eq_of_lt (by omega)]; omega
  rw [hpos]
  have v420 : val (upd F 0x400 (word (P0 + 4 * (j + 16)))) 0x420 = regAt (m0 + j) := by
    rw [val_upd_apart _ _ (word_length _) (by omega), h.dst]
  rw [v420, show (regAt (m0 + j) + 512) % 2 ^ 256 = regAt (m0 + (j + 16)) by
    rw [Nat.mod_eq_of_lt (by unfold regAt regBase at *; omega)]; unfold regAt regBase; omega]
  have up (H : Nat → UInt8) (a1 : Nat) (v : Nat) (k : Nat) (hk : k < a1 ∨ a1 + 32 ≤ k) :
      upd H a1 (word v) k = H k := upd_apart H a1 (word v) (by rw [word_length]; exact hk)
  refine ⟨h.seg, h.tape.step fun k hk => ?_, ?_, ?_, ?_, ?_, by omega, h.top, h.room⟩
  · rw [up _ _ _ k (by omega), up _ _ _ k (by omega)]
  · intro r hr
    have := regAt_ge r
    rw [val_upd_apart _ _ (word_length _) (by omega), val_upd_apart _ _ (word_length _) (by omega),
      h.regs r (by omega)]
  · rw [val_upd_apart _ _ (word_length _) (by omega), val_word _ _ (by omega)]
  · exact val_word _ _ (by unfold regAt regBase at *; omega)
  · rw [val_upd_apart _ _ (word_length _) (by omega), val_upd_apart _ _ (word_length _) (by omega),
      h.endr]

/-- **The sixteen-wide loop of a run**: from `j` instructions done it ends with fewer than
sixteen left. -/
theorem wide_loop (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn)
    (hrank : 0 < rank) (n0 : Nat) (kind : Bool) (T : Nat → UInt8) (P0 m0 len : Nat) :
    EvmHoare fns ctx rank hidden (fun s => ∃ F j, Line w F [] s ∧ At ops inp n0 kind T F P0 m0 len j)
      (fun s => ∃ F j, Line w F [] s ∧ At ops inp n0 kind T F P0 m0 len j) R
      (.whileNz (cnd (part 3 (P3NativeOrdinary.run kind))) (bdy (part 3 (P3NativeOrdinary.run kind)))) := by
  refine hoare_while hR hE
    (Ib := fun s => ∃ F j, Line w F [] s ∧ At ops inp n0 kind T F P0 m0 len j ∧ j + 16 ≤ len)
    (fun s t ⟨F, j, hs, ha⟩ k e => ⟨F, j, line_stable w F [] s t hs k e, ha⟩) ?_ ?_
  · refine hoare_ex fun F => hoare_ex fun j => ?_
    intro s ⟨hs, ha⟩
    have spec := prun_sound (fns := fns) (rank := rank) (hidden := hidden) (w := w) hR _
      (wide_cond_run ctx.calldata kind F []) s hs
    revert spec
    cases evalStmt fns ctx rank (cnd (part 3 (P3NativeOrdinary.run kind))) hidden s with
    | halt out => exact id
    | cont s' =>
      intro spec
      refine branch_of_line (fun hc t ht => ⟨F, j, ht, ha, ?_⟩) (fun _ t ht => ⟨F, j, ht, ha⟩) spec
      rw [ha.pos, ha.endr] at hc
      have top := ha.top
      have hj := ha.hj
      rw [Nat.mod_eq_of_lt (by omega)] at hc
      by_cases h' : P0 + 4 * len < P0 + 4 * j + 64
      · rw [ite_eq_left h', ite_eq_right (by decide)] at hc; exact absurd rfl hc
      · omega
  · rw [wide_body_eq]
    refine hoare_ex fun F => hoare_ex fun j => ?_
    intro s ⟨hs, ha, hj⟩
    refine (hoare_seq (M := fun s => ∃ G, Line w G [] s ∧ Mid ops inp n0 kind T G P0 m0 len j 16) ?_ ?_) s hs
    · exact Tactics.hoare_weaken (fun t ht => ⟨F, ht, Mid.of_at ops inp ha hj⟩) (fun _ h => h)
        (fun _ h => h) (chain ops inp hR hfn hrank n0 kind T P0 m0 len j 16 0 rfl (by decide))
    · refine hoare_ex fun G => ?_
      intro t ⟨ht, hm⟩
      exact Tactics.hoare_weaken (fun _ h => h) (fun u hu => ⟨_, j + 16, hu, hm.close ops inp⟩)
        (fun _ h => h) (prun_sound hR _ (wide_incs_run ctx.calldata G [])) t ht

set_option maxRecDepth 100000 in
theorem head_run (cd : Bytes) (kind : Bool) (F : Nat → UInt8) (st : List Nat) :
    prun cd (part 0 (P3NativeOrdinary.run kind)) (F, st) =
      some (upd F 0x440 (word (val F (val F 0x400) >>> 240)), st) := by
  cases kind <;> rfl

set_option maxRecDepth 100000 in
theorem head1_run (cd : Bytes) (kind : Bool) (F : Nat → UInt8) (st : List Nat) :
    prun cd (part 1 (P3NativeOrdinary.run kind)) (F, st) =
      some (upd F 0x400 (word ((val F 0x400 + 2) % 2 ^ 256)), st) := by
  cases kind <;> rfl

set_option maxRecDepth 100000 in
theorem head2_run (cd : Bytes) (kind : Bool) (F : Nat → UInt8) (st : List Nat) :
    prun cd (part 2 (P3NativeOrdinary.run kind)) (F, st) =
      some (upd F 0x440 (word ((val F 0x440 + val F 0x400) % 2 ^ 256)), st) := by
  cases kind <;> rfl

/-- The run header: two big-endian bytes read as `MLOAD >> 240`. -/
theorem val_hdr {F : Nat → UInt8} {p L : Nat} (h : rd F p 2 = u16 L) (hL : L < 2 ^ 16) :
    val F p >>> 240 = L := by
  have hr := Bytes.toNat_lt (rd F (p + 2) 30)
  rw [rd_length] at hr
  rw [val, show (32 : Nat) = 2 + 30 from rfl, rd_split, toNat_append, h, rd_length,
    Nat.shiftRight_eq_div_pow]
  have hu : Bytes.toNat (u16 L) = L := by
    simp only [u16, toNat_cons', List.length_cons, List.length_nil, UInt8.toNat_ofNat']
    simp [Bytes.toNat, Bytes.toNat.go]; omega
  rw [hu, show (2 : Nat) ^ 240 = 256 ^ 30 by decide, Nat.mul_comm, Nat.mul_add_div (by decide),
    Nat.div_eq_of_lt hr, Nat.add_zero]

/-- What a run needs before its header: `pos` at the header, `dst` at register `m0`, the header
the run length in bytes, the instructions after it, the registers below `m0`. -/
structure Ready (n0 : Nat) (kind : Bool) (T F : Nat → UInt8) (P m0 len : Nat) : Prop where
  pos : val F 0x400 = P
  dst : val F 0x420 = regAt m0
  hP : 0x30000 ≤ P
  hdr : rd T P 2 = u16 (4 * len)
  hlen : 4 * len < 2 ^ 16
  seg : Seg ops n0 kind T (P + 2) m0 len
  tape : Above T F
  regs : ∀ r, r < m0 → val F (regAt r) = rep (den n0 ops inp r)
  top : P + 2 + 4 * len + 64 < 2 ^ 256
  room : regAt (m0 + len) ≤ 0x30000

/-- Read the length from the fetched bytes and account for all three header stores.
The first instruction starts past the header, with the original registers. -/
theorem after_header {n0 : Nat} {kind : Bool} {T F : Nat → UInt8} {P m0 len : Nat}
    (h : Ready ops inp n0 kind T F P m0 len) :
    let F1 := upd F 0x440 (word (val F (val F 0x400) >>> 240))
    let F2 := upd F1 0x400 (word ((val F1 0x400 + 2) % 2 ^ 256))
    let F3 := upd F2 0x440 (word ((val F2 0x440 + val F2 0x400) % 2 ^ 256))
    At ops inp n0 kind T F3 (P + 2) m0 len 0 := by
  dsimp only
  have hseg := h.seg
  have top := h.top
  have room := h.room
  have hL := val_hdr (rd_congr (fun k hk _ => h.tape k (by have := h.hP; omega)) |>.trans h.hdr) h.hlen
  let F1 := upd F 0x440 (word (val F (val F 0x400) >>> 240))
  let F2 := upd F1 0x400 (word ((val F1 0x400 + 2) % 2 ^ 256))
  let F3 := upd F2 0x440 (word ((val F2 0x440 + val F2 0x400) % 2 ^ 256))
  have e1 : val F1 0x400 = P := by
    show val (upd F 0x440 _) 0x400 = P; rw [val_upd_apart _ _ (word_length _) (by omega), h.pos]
  have e2 : val F2 0x400 = P + 2 := by
    show val (upd F1 0x400 _) 0x400 = P + 2
    rw [val_word _ _ (Nat.mod_lt _ (by decide)), e1, Nat.mod_eq_of_lt (by omega)]
  have e2' : val F2 0x440 = 4 * len := by
    show val (upd F1 0x400 _) 0x440 = _
    rw [val_upd_apart _ _ (word_length _) (by omega)]
    show val (upd F 0x440 _) 0x440 = _
    rw [h.pos, hL, val_word _ _ (by omega)]
  have at0 : At ops inp n0 kind T F3 (P + 2) m0 len 0 := by
    have up (H : Nat → UInt8) (a1 : Nat) (v : Nat) (k : Nat) (hk : k < a1 ∨ a1 + 32 ≤ k) :
        upd H a1 (word v) k = H k := upd_apart H a1 (word v) (by rw [word_length]; exact hk)
    refine ⟨hseg, h.tape.step fun k hk => ?_, fun r hr => ?_, ?_, ?_, ?_, by omega, top, by omega⟩
    · show upd F2 0x440 _ k = F k
      rw [up _ _ _ k (by omega)]; show upd F1 0x400 _ k = F k
      rw [up _ _ _ k (by omega)]; show upd F 0x440 _ k = F k
      rw [up _ _ _ k (by omega)]
    · have := regAt_ge r
      show val (upd F2 0x440 _) _ = _
      rw [val_upd_apart _ _ (word_length _) (by omega)]; show val (upd F1 0x400 _) _ = _
      rw [val_upd_apart _ _ (word_length _) (by omega)]; show val (upd F 0x440 _) _ = _
      rw [val_upd_apart _ _ (word_length _) (by omega), h.regs r (by omega)]
    · show val (upd F2 0x440 _) 0x400 = _
      rw [val_upd_apart _ _ (word_length _) (by omega), e2]
    · show val (upd F2 0x440 _) 0x420 = _
      rw [val_upd_apart _ _ (word_length _) (by omega)]; show val (upd F1 0x400 _) 0x420 = _
      rw [val_upd_apart _ _ (word_length _) (by omega)]; show val (upd F 0x440 _) 0x420 = _
      rw [val_upd_apart _ _ (word_length _) (by omega), h.dst, Nat.add_zero]
    · show val (upd F2 0x440 _) 0x440 = _
      rw [e2', e2, val_word _ _ (Nat.mod_lt _ (by decide)), Nat.mod_eq_of_lt (by omega)]
      omega
  exact at0

/-- **One run**: `P3NativeOrdinary.run kind` executes the `len` instructions after its header,
leaving registers below `m0 + len` holding their values and `pos` after the run. -/
theorem run_spec (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn)
    (hrank : 0 < rank) (n0 : Nat) (kind : Bool) (T : Nat → UInt8) (P m0 len : Nat) :
    EvmHoare fns ctx rank hidden (fun s => ∃ F, Line w F [] s ∧ Ready ops inp n0 kind T F P m0 len)
      (fun s => ∃ F, Line w F [] s ∧ At ops inp n0 kind T F (P + 2) m0 len len) R
      (P3NativeOrdinary.run kind) := by
  rw [run_eq]
  refine hoare_ex fun F => ?_
  intro s ⟨hs, h⟩
  let F1 := upd F 0x440 (word (val F (val F 0x400) >>> 240))
  let F2 := upd F1 0x400 (word ((val F1 0x400 + 2) % 2 ^ 256))
  let F3 := upd F2 0x440 (word ((val F2 0x440 + val F2 0x400) % 2 ^ 256))
  have at0 := after_header ops inp h
  refine (hoare_seq (prun_sound hR _ (head_run ctx.calldata kind F []))
    (hoare_seq (prun_sound hR _ (head1_run ctx.calldata kind F1 []))
      (hoare_seq (prun_sound hR _ (head2_run ctx.calldata kind F2 [])) ?_))) s hs
  refine hoare_seq (Tactics.hoare_weaken (fun t ht => ⟨F3, 0, ht, at0⟩) (fun _ h => h) (fun _ h => h)
    (wide_loop ops inp hR hE hfn hrank n0 kind T (P + 2) m0 len)) ?_
  exact rest_loop ops inp hR hE hfn hrank n0 kind T (P + 2) m0 len

end Loops

#assert_std_axioms above_pointers after_header Mid.of_at
#assert_std_axioms decode_hi decode_lo step_xor step_mul rest_loop wide_loop run_spec

end Dreggference.Evm.P3OrdinaryRun
