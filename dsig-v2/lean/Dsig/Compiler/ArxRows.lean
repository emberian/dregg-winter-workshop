import Dsig.Compiler.SlabCallArx
import Dsig.Compiler.SlabGadgets
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Compiler.ArxRows` — add-rotate-xor programs as slab AND rows

`gadget Λ p co …` writes an `Arx.Prog w` as a `SlabCall.Gadget`: a slot of 64-bit words and AND
rows over it that enforce `co`'s relation on the slot's ports. `SlabBlock.lower` turns the calls
of `co` in a circuit into these rows, and `SlabBlock.gather` makes one uniform row block of them,
so `size` is what a recursion step pays per call.

## Lanes

A `Lanes w ι` says how `w`-bit registers sit in a word: `lanes32` puts instance 0 in the low 32
bits and instance 1 in the high 32 bits of every word, and every shift is a per-half one
(`rotr32`, `srl32`, `sll32`), so no bit crosses between halves; `lanes64` is one lane, the word,
with `rotr64`, `srl`, `sll`. A row then holds exactly when it holds in every lane
(`rowL_of_sat`, `sat_of_rowL`), and each lane is an instance of the program. `gadget32` is two
32-bit compressions per slot (coprocessor `arxCo2`), `gadget64` one 64-bit compression per slot
(`arxCo 64`).

## The slot

Inputs at words `0 .. n - 1` (`n = p.inputs`), one advice word per advised op in op order (the
carries of an addition, `r_i ∧ r_j` of an AND-XOR, the register of a copy), one word per
materialised register, and the outputs last (`outBase ..`). Every register is a `SlabLin` over
these words (its form): an input is its word, `x + y` is `x ⊕ y ⊕ L` with `L = c ≪ 1` the shifted
carry word (`sll32 1` per half), `x + k` the same with the constant in every lane, `(x ∧ y) ⊕ z` is
`a ⊕ z`, a `lin` op the constant and its terms. A `SlabLin` term is one word under one shift, so a
register read under a non-identity shift must be one word: the compiler materialises it the first
time a `lin` term reads it shifted (`matReg`, one word and one row `0 ∧ 0 = word ⊕ form`), and the
register's form is that word from then on. Rows: an addition `(x ⊕ L) ∧ (y ⊕ L) = c ⊕ L`
(`carryOk`), an AND-XOR `x ∧ y = a`, a copy and a materialisation `0 ∧ 0 = word ⊕ form`, an output
`0 ∧ 0 = out ⊕ form`. Programs with `mul` or `mulhi` are not written here (`rowable`): the integer
multiplier proves those; nor are `sub`, `ltu`, `andc` and `sar`, which only `ArxCo` proves.

## Theorems

`gadget`'s `sound`: when the rows hold, in every lane the output words are `p.eval` of the input
words (`slot_sound_lane`, by induction over the ops: each form carries its register, `Inv`).
`complete`: when the ports are in the relation and the interior is `fill` (per lane, the honest
advice `Arx.Prog.advice` and the materialised registers' values), every row holds
(`slot_complete_lane`, from `carries_ok`). `sha256Gadget_sound` and `sha512Gadget_sound` restate
`sound` with the programs' `prog_eval`; the BLAKE3 instance is `PanZk.Solana.Blake3ArxRows`.

Sizes (`#guard`): SHA-256 932 words, 908 rows per slot of two compressions; SHA-512 1,172 words,
1,148 rows per compression.
-/

namespace Dsig.Compiler.ArxRows

open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabCall (Coprocessor Slot Gadget arxCo)
open Dsig.Compiler.Arx
open Dsig.Compiler.SlabGadgets (eval_xor eval_word eval_shift eval_const eval_zero)

set_option autoImplicit false

/-! ## Lanes -/

/-- How `w`-bit registers sit in 64-bit words: lane `ℓ` of a word (`lane`), a word from one
value per lane (`join`), and the slab shift that acts on every lane as an `Arx` shift does
(`shOp`). -/
structure Lanes (w : Nat) (ι : Type) where
  lane : ι → BitVec 64 → BitVec w
  join : (ι → BitVec w) → BitVec 64
  shOp : Sh → SlabShiftOp
  one_lt : 1 < w
  lane_xor : ∀ ℓ x y, lane ℓ (x ^^^ y) = lane ℓ x ^^^ lane ℓ y
  lane_and : ∀ ℓ x y, lane ℓ (x &&& y) = lane ℓ x &&& lane ℓ y
  lane_sh : ∀ ℓ (s : Sh) x, s.below w = true → lane ℓ ((shOp s).eval x) = s.eval (lane ℓ x)
  lane_join : ∀ ℓ f, lane ℓ (join f) = f ℓ
  ext : ∀ x y, (∀ ℓ, lane ℓ x = lane ℓ y) → x = y

theorem uint8_ofNat_toNat (k : Nat) (h : k < 256) : (UInt8.ofNat k).toNat = k := by
  simp; omega

/-- Instance 0 in bits `0 .. 31`, instance 1 in bits `32 .. 63`. -/
def lane32 : Bool → BitVec 64 → BitVec 32
  | false, x => x.setWidth 32
  | true, x => x.extractLsb' 32 32

def join32 (f : Bool → BitVec 32) : BitVec 64 := BitVec.append (f true) (f false)

def shOp32 : Sh → SlabShiftOp
  | .id => .id
  | .rotr k => .rotr32 (UInt8.ofNat k)
  | .shr k => .srl32 (UInt8.ofNat k)
  | .shl k => .sll32 (UInt8.ofNat k)

def shOp64 : Sh → SlabShiftOp
  | .id => .id
  | .rotr k => .rotr64 (UInt8.ofNat k)
  | .shr k => .srl (UInt8.ofNat k)
  | .shl k => .sll (UInt8.ofNat k)

theorem setWidth_append (hi lo : BitVec 32) : (BitVec.append hi lo).setWidth 32 = lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  rw [BitVec.append_eq, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  simp [h]

theorem extract_append (hi lo : BitVec 32) : (BitVec.append hi lo).extractLsb' 32 32 = hi := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  rw [BitVec.append_eq, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [h]

theorem extract_zero (x : BitVec 64) : x.extractLsb' 0 32 = x.setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  simp [h]

theorem lane32_sh (ℓ : Bool) (s : Sh) (x : BitVec 64) (hs : s.below 32 = true) :
    lane32 ℓ ((shOp32 s).eval x) = s.eval (lane32 ℓ x) := by
  cases s with
  | id => rfl
  | rotr k =>
    have hk : k < 32 := by simpa [Sh.below] using hs
    have hk' : (UInt8.ofNat k).toNat % 32 = k := by rw [uint8_ofNat_toNat k (by omega)]; omega
    cases ℓ <;> simp only [lane32, shOp32, SlabShiftOp.eval, hk', setWidth_append,
      extract_append, extract_zero, Sh.eval]
  | shr k =>
    have hk : k < 32 := by simpa [Sh.below] using hs
    cases ℓ <;> simp only [lane32, shOp32, SlabShiftOp.eval, show ¬ k ≥ 32 by omega, ↓reduceIte, setWidth_append,
      extract_append, extract_zero, Sh.eval, uint8_ofNat_toNat k (by omega : k < 256)]
  | shl k =>
    have hk : k < 32 := by simpa [Sh.below] using hs
    cases ℓ <;> simp only [lane32, shOp32, SlabShiftOp.eval, show ¬ k ≥ 32 by omega, ↓reduceIte, setWidth_append,
      extract_append, extract_zero, Sh.eval, uint8_ofNat_toNat k (by omega : k < 256)]

theorem lane32_bit (ℓ : Bool) (x : BitVec 64) (i : Nat) (hi : i < 32) :
    (lane32 ℓ x).getLsbD i = x.getLsbD (cond ℓ 32 0 + i) := by
  cases ℓ
  · simp [lane32, hi]
  · simp [lane32, hi]

/-- Two 32-bit lanes: instance 0 in bits `0 .. 31`, instance 1 in bits `32 .. 63`. -/
def lanes32 : Lanes 32 Bool where
  lane := lane32
  join := join32
  shOp := shOp32
  one_lt := by decide
  lane_xor := fun ℓ x y => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [lane32_bit _ _ _ hi]
  lane_and := fun ℓ x y => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [lane32_bit _ _ _ hi]
  lane_sh := lane32_sh
  lane_join := fun ℓ f => by cases ℓ <;> simp only [lane32, join32, setWidth_append, extract_append]
  ext := fun x y h => by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases h32 : i < 32
    · have := congrArg (fun v => v.getLsbD i) (h false)
      simpa [lane32_bit _ _ _ h32] using this
    · have := congrArg (fun v => v.getLsbD (i - 32)) (h true)
      simp only [lane32_bit _ _ _ (show i - 32 < 32 by omega)] at this
      simpa [show 32 + (i - 32) = i by omega] using this

theorem lane64_sh (s : Sh) (x : BitVec 64) (hs : s.below 64 = true) :
    ((shOp64 s).eval x).setWidth 64 = s.eval (x.setWidth 64) := by
  simp only [BitVec.setWidth_eq]
  cases s with
  | id => rfl
  | rotr k =>
    have hk : k < 64 := by simpa [Sh.below] using hs
    have hk' : (UInt8.ofNat k).toNat % 64 = k := by rw [uint8_ofNat_toNat k (by omega)]; omega
    simp only [shOp64, SlabShiftOp.eval, hk', Sh.eval]
  | shr k =>
    have hk : k < 64 := by simpa [Sh.below] using hs
    simp only [shOp64, SlabShiftOp.eval, show ¬ k ≥ 64 by omega, ↓reduceIte, Sh.eval, uint8_ofNat_toNat k (by omega : k < 256)]
  | shl k =>
    have hk : k < 64 := by simpa [Sh.below] using hs
    simp only [shOp64, SlabShiftOp.eval, show ¬ k ≥ 64 by omega, ↓reduceIte, Sh.eval, uint8_ofNat_toNat k (by omega : k < 256)]

/-- One 64-bit lane: the word. The lane is written `setWidth 64` so that `arxCo 64`'s relation
is the lanes' relation as it stands. -/
def lanes64 : Lanes 64 Unit where
  lane := fun _ x => x.setWidth 64
  join := fun f => f ()
  shOp := shOp64
  one_lt := by decide
  lane_xor := fun _ x y => by simp
  lane_and := fun _ x y => by simp
  lane_sh := fun _ => lane64_sh
  lane_join := fun _ f => by simp
  ext := fun x y h => by simpa using h ()

/-! ## Lane arithmetic -/

section lanes
variable {w : Nat} {ι : Type} (Λ : Lanes w ι)

/-- A constant in every lane. -/
def Lanes.pack (c : BitVec w) : BitVec 64 := Λ.join fun _ => c

theorem Lanes.lane_zero (ℓ : ι) : Λ.lane ℓ 0#64 = 0#w := by
  have h := Λ.lane_xor ℓ 0#64 0#64
  rw [BitVec.xor_self, BitVec.xor_self] at h
  exact h

theorem Lanes.lane_zero' (ℓ : ι) : Λ.lane ℓ (0 : BitVec 64) = (0 : BitVec w) := Λ.lane_zero ℓ

theorem Lanes.lane_pack (ℓ : ι) (c : BitVec w) : Λ.lane ℓ (Λ.pack c) = c := Λ.lane_join ℓ _

theorem xor_eq_zero_iff' {n : Nat} (a b : BitVec n) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    have := congrArg (· ^^^ b) h
    simpa [BitVec.xor_assoc] using this
  · rintro rfl
    exact BitVec.xor_self

/-- Row `r` holds in lane `ℓ`. -/
def RowL (ℓ : ι) (v : Nat → BitVec 64) (r : SlabAndRow) : Prop :=
  (Λ.lane ℓ (r.a.eval v) &&& Λ.lane ℓ (r.b.eval v)) ^^^ Λ.lane ℓ (r.c.eval v) = 0

theorem rowL_of_sat (ℓ : ι) (v : Nat → BitVec 64) (r : SlabAndRow) (h : r.Sat v) :
    RowL Λ ℓ v r := by
  have := congrArg (Λ.lane ℓ) h
  rw [Λ.lane_xor, Λ.lane_and, Λ.lane_zero] at this
  exact this

theorem sat_of_rowL (v : Nat → BitVec 64) (r : SlabAndRow) (h : ∀ ℓ, RowL Λ ℓ v r) :
    r.Sat v := by
  apply Λ.ext
  intro ℓ
  rw [Λ.lane_xor, Λ.lane_and, Λ.lane_zero]
  exact h ℓ

theorem lane_xor_eval (ℓ : ι) (v : Nat → BitVec 64) (x y : SlabLin) :
    Λ.lane ℓ ((x.xor y).eval v) = Λ.lane ℓ (x.eval v) ^^^ Λ.lane ℓ (y.eval v) := by
  rw [eval_xor, Λ.lane_xor]

theorem lane_shift_eval (ℓ : ι) (v : Nat → BitVec 64) (k : Nat) (s : Sh) (hs : s.below w = true) :
    Λ.lane ℓ ((SlabLin.shift k (Λ.shOp s)).eval v) = s.eval (Λ.lane ℓ (v k)) := by
  rw [eval_shift, Λ.lane_sh ℓ s _ hs]

/-- A row `0 ∧ 0 = x ⊕ y` holds in a lane exactly when `x` and `y` agree there. -/
theorem rowL_eq_iff (ℓ : ι) (v : Nat → BitVec 64) (x y : SlabLin) :
    RowL Λ ℓ v ⟨SlabLin.zero, SlabLin.zero, x.xor y⟩ ↔ Λ.lane ℓ (x.eval v) = Λ.lane ℓ (y.eval v) := by
  unfold RowL
  rw [eval_zero, Λ.lane_zero, BitVec.zero_and, BitVec.zero_xor, lane_xor_eval]
  exact xor_eq_zero_iff' _ _

end lanes

/-! ## Lists -/

theorem getD_snoc {α : Type} (l : List α) (a d : α) (r : Nat) :
    (l ++ [a]).getD r d = if r < l.length then l.getD r d else if r = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases h : r < l.length
  · simp [h, List.getElem?_append_left h]
  · by_cases h' : r = l.length
    · subst h'; simp
    · simp only [h, h', ↓reduceIte]
      rw [List.getElem?_eq_none (by simp; omega)]
      rfl

theorem getD_set {α : Type} (l : List α) (i : Nat) (a d : α) (r : Nat) (hi : i < l.length) :
    (l.set i a).getD r d = if r = i then a else l.getD r d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : r = i
  · subst h; simp [hi]
  · simp [Ne.symm h, h]

/-! ## The compiler -/

/-- What the compiler has written after a prefix of the ops: each register's form over the
slot's words (`forms`), the word holding the register when one does (`words`), the next advice
word, the registers materialised so far in word order (`regs`), and the rows. -/
structure RowSt where
  forms : List SlabLin
  words : List (Option Nat)
  adv : Nat
  regs : List Nat
  rows : List SlabAndRow

def RowSt.form (s : RowSt) (r : Nat) : SlabLin := s.forms.getD r SlabLin.zero
def RowSt.word (s : RowSt) (r : Nat) : Option Nat := s.words.getD r none

def RowSt.push (s : RowSt) (f : SlabLin) (wd : Option Nat) (adv : Nat) (rs : List SlabAndRow) : RowSt :=
  ⟨s.forms ++ [f], s.words ++ [wd], adv, s.regs, s.rows ++ rs⟩

section compile
variable {w : Nat} {ι : Type} (Λ : Lanes w ι) (mb : Nat)

/-- Register `r` as a word of its own: word `mb + #regs`, tied to its form by one row. Nothing
when it has a word already. -/
def matReg (s : RowSt) (r : Nat) : RowSt :=
  match s.word r with
  | some _ => s
  | none =>
    ⟨s.forms.set r (SlabLin.word (mb + s.regs.length)),
     s.words.set r (some (mb + s.regs.length)), s.adv, s.regs ++ [r],
     s.rows ++ [⟨SlabLin.zero, SlabLin.zero, (SlabLin.word (mb + s.regs.length)).xor (s.form r)⟩]⟩

/-- The word `matReg` leaves register `r` in. -/
def matWord (s : RowSt) (r : Nat) : Nat := (s.word r).getD (mb + s.regs.length)

/-- One term of a `lin` op: an unshifted term adds the register's form, a shifted one the
shifted word of the register, materialised first when it has none. -/
def linTerm (p : RowSt × SlabLin) (t : Nat × Sh) : RowSt × SlabLin :=
  if t.2 = .id then (p.1, p.2.xor (p.1.form t.1))
  else (matReg mb p.1 t.1, p.2.xor (SlabLin.shift (matWord mb p.1 t.1) (Λ.shOp t.2)))

/-- The carry term `L = c ≪ 1` of the addition whose carry word is `a`. -/
def carryLin (a : Nat) : SlabLin := SlabLin.shift a (Λ.shOp (.shl 1))

def rowStep (s : RowSt) : Op w → RowSt
  | .add i j =>
    s.push (((s.form i).xor (s.form j)).xor (carryLin Λ s.adv)) none (s.adv + 1)
      [⟨(s.form i).xor (carryLin Λ s.adv), (s.form j).xor (carryLin Λ s.adv),
        (SlabLin.word s.adv).xor (carryLin Λ s.adv)⟩]
  | .addc i c =>
    s.push (((s.form i).xor (SlabLin.const (Λ.pack c))).xor (carryLin Λ s.adv)) none (s.adv + 1)
      [⟨(s.form i).xor (carryLin Λ s.adv), (SlabLin.const (Λ.pack c)).xor (carryLin Λ s.adv),
        (SlabLin.word s.adv).xor (carryLin Λ s.adv)⟩]
  | .lin c ts =>
    let p := ts.foldl (linTerm Λ mb) (s, SlabLin.const (Λ.pack c))
    p.1.push p.2 none p.1.adv []
  | .andx i j k =>
    s.push ((SlabLin.word s.adv).xor (s.form k)) none (s.adv + 1)
      [⟨s.form i, s.form j, SlabLin.word s.adv⟩]
  | .copy i =>
    s.push (SlabLin.word s.adv) (some s.adv) (s.adv + 1)
      [⟨SlabLin.zero, SlabLin.zero, (SlabLin.word s.adv).xor (s.form i)⟩]
  | .mul .. | .mulhi .. => s.push (SlabLin.word s.adv) (some s.adv) (s.adv + 1) []
  | .sub .. | .ltu .. => s.push (SlabLin.word s.adv) none (s.adv + 1) []
  | .andc .. | .sar .. => s.push SlabLin.zero none s.adv []

def rowRun : RowSt → List (Op w) → RowSt
  | s, [] => s
  | s, op :: ops => rowRun (rowStep Λ mb s op) ops

end compile

/-- Whether an op is written as rows here: the ops of the hash compressions. The integer
products are the multiplier's; subtraction, comparison, the constant mask and the arithmetic shift
(the ops lifted RISC-V code adds) have no rows here. -/
def rowable {w : Nat} : Op w → Bool
  | .mul .. | .mulhi .. | .sub .. | .ltu .. | .andc .. | .sar .. => false
  | _ => true

/-! ## The compiler only appends -/

/-- `s'` extends `s`: its rows and its materialised registers continue those of `s`. -/
def Ext (s s' : RowSt) : Prop := (∃ t, s'.rows = s.rows ++ t) ∧ (∃ t, s'.regs = s.regs ++ t)

theorem Ext.refl (s : RowSt) : Ext s s := ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩

theorem Ext.trans {a b c : RowSt} (h1 : Ext a b) (h2 : Ext b c) : Ext a c := by
  obtain ⟨⟨t1, h1⟩, ⟨u1, g1⟩⟩ := h1
  obtain ⟨⟨t2, h2⟩, ⟨u2, g2⟩⟩ := h2
  exact ⟨⟨t1 ++ t2, by rw [h2, h1, List.append_assoc]⟩, ⟨u1 ++ u2, by rw [g2, g1, List.append_assoc]⟩⟩

section ext
variable {w : Nat} {ι : Type} (Λ : Lanes w ι) (mb : Nat)

theorem ext_matReg (s : RowSt) (r : Nat) : Ext s (matReg mb s r) := by
  unfold matReg
  split
  · exact Ext.refl s
  · exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem ext_linTerm (p : RowSt × SlabLin) (t : Nat × Sh) : Ext p.1 (linTerm Λ mb p t).1 := by
  unfold linTerm
  split
  · exact Ext.refl _
  · exact ext_matReg mb _ _

theorem ext_fold : ∀ (ts : List (Nat × Sh)) (p : RowSt × SlabLin),
    Ext p.1 (ts.foldl (linTerm Λ mb) p).1
  | [], _ => Ext.refl _
  | t :: ts, p => (ext_linTerm Λ mb p t).trans (ext_fold ts _)

theorem matReg_adv (s : RowSt) (r : Nat) : (matReg mb s r).adv = s.adv := by
  unfold matReg; split <;> rfl

theorem fold_adv : ∀ (ts : List (Nat × Sh)) (p : RowSt × SlabLin),
    (ts.foldl (linTerm Λ mb) p).1.adv = p.1.adv
  | [], _ => rfl
  | t :: ts, p => by
    rw [List.foldl_cons, fold_adv ts]
    unfold linTerm
    split
    · rfl
    · exact matReg_adv mb _ _

theorem ext_push (s : RowSt) (f : SlabLin) (wd : Option Nat) (a : Nat) (rs : List SlabAndRow) :
    Ext s (s.push f wd a rs) := ⟨⟨rs, rfl⟩, ⟨[], by simp [RowSt.push]⟩⟩

theorem ext_step (s : RowSt) (op : Op w) : Ext s (rowStep Λ mb s op) := by
  cases op with
  | lin c ts => exact (ext_fold Λ mb ts _).trans (ext_push _ _ _ _ _)
  | _ => exact ext_push _ _ _ _ _

theorem ext_run : ∀ (ops : List (Op w)) (s : RowSt), Ext s (rowRun Λ mb s ops)
  | [], s => Ext.refl s
  | op :: ops, s => (ext_step Λ mb s op).trans (ext_run ops _)

theorem step_adv (s : RowSt) (op : Op w) :
    (rowStep Λ mb s op).adv = s.adv + (if op.advised then 1 else 0) := by
  cases op with
  | lin c ts => simp [rowStep, RowSt.push, Op.advised, fold_adv]
  | _ => simp [rowStep, RowSt.push, Op.advised]

end ext

theorem Ext.rows {s s' : RowSt} (h : Ext s s') {P : SlabAndRow → Prop} (hP : ∀ r ∈ s'.rows, P r) :
    ∀ r ∈ s.rows, P r := by
  obtain ⟨⟨t, ht⟩, _⟩ := h
  intro r hr
  exact hP r (by rw [ht]; exact List.mem_append_left _ hr)

/-! ## The invariant: each form carries its register in every lane -/

section inv
variable {w : Nat} {ι : Type} (Λ : Lanes w ι) (mb : Nat)

/-- In lane `ℓ` of the witness `v`, the forms and words of `s` carry the registers `vs`. -/
structure Inv (ℓ : ι) (v : Nat → BitVec 64) (s : RowSt) (vs : List (BitVec w)) : Prop where
  forms_len : s.forms.length = vs.length
  words_len : s.words.length = vs.length
  form : ∀ r, Λ.lane ℓ ((s.form r).eval v) = vs.getD r 0
  word : ∀ r k, s.word r = some k → Λ.lane ℓ (v k) = vs.getD r 0
  regs : ∀ r ∈ s.regs, r < vs.length

variable {Λ} {ℓ : ι} {v : Nat → BitVec 64}

theorem Inv.push {s : RowSt} {vs : List (BitVec w)} (h : Inv Λ ℓ v s vs) (f : SlabLin)
    (wd : Option Nat) (a : Nat) (rs : List SlabAndRow) (x : BitVec w)
    (hf : Λ.lane ℓ (f.eval v) = x) (hw : ∀ k, wd = some k → Λ.lane ℓ (v k) = x) :
    Inv Λ ℓ v (s.push f wd a rs) (vs ++ [x]) := by
  refine ⟨by simp [RowSt.push, h.forms_len], by simp [RowSt.push, h.words_len], ?_, ?_, ?_⟩
  · intro r
    simp only [RowSt.form, RowSt.push, getD_snoc, h.forms_len]
    split
    · exact h.form r
    · split
      · exact hf
      · rw [eval_zero, Λ.lane_zero]; rfl
  · intro r k hk
    simp only [RowSt.word, RowSt.push, getD_snoc, h.words_len] at hk
    simp only [getD_snoc]
    by_cases h1 : r < vs.length
    · simp only [h1, ↓reduceIte] at hk ⊢; exact h.word r k hk
    · by_cases h2 : r = vs.length
      · subst h2; simp only [Nat.lt_irrefl, ↓reduceIte] at hk ⊢; exact hw k hk
      · simp [h1, h2] at hk
  · intro r hr
    have := h.regs r hr
    simp only [List.length_append, List.length_singleton]
    omega

theorem Inv.mat {s : RowSt} {vs : List (BitVec w)} (h : Inv Λ ℓ v s vs) (r : Nat)
    (hr : r < vs.length) (hm : s.word r = none → Λ.lane ℓ (v (mb + s.regs.length)) = vs.getD r 0) :
    Inv Λ ℓ v (matReg mb s r) vs := by
  unfold matReg
  split
  · exact h
  · rename_i hn
    have hm := hm hn
    refine ⟨by simp [h.forms_len], by simp [h.words_len], ?_, ?_, ?_⟩
    · intro r'
      simp only [RowSt.form]
      rw [getD_set _ _ _ _ _ (by rw [h.forms_len]; exact hr)]
      split
      · subst r'; rw [eval_word]; exact hm
      · exact h.form r'
    · intro r' k hk
      simp only [RowSt.word] at hk
      rw [getD_set _ _ _ _ _ (by rw [h.words_len]; exact hr)] at hk
      split at hk
      · subst r'; cases hk; exact hm
      · exact h.word r' k hk
    · intro r' hr'
      simp only [List.mem_append, List.mem_singleton] at hr'
      rcases hr' with hr' | rfl
      · exact h.regs r' hr'
      · exact hr

/-- The row `matReg` adds holds in a lane exactly when the new word carries the register. -/
theorem matReg_row {s : RowSt} {vs : List (BitVec w)} (h : Inv Λ ℓ v s vs) (r : Nat)
    (hn : s.word r = none) :
    (∀ x ∈ (matReg mb s r).rows, RowL Λ ℓ v x) ↔
      (∀ x ∈ s.rows, RowL Λ ℓ v x) ∧ Λ.lane ℓ (v (mb + s.regs.length)) = vs.getD r 0 := by
  simp only [matReg, hn, List.mem_append, List.mem_singleton]
  constructor
  · intro hx
    refine ⟨fun x hx' => hx x (.inl hx'), ?_⟩
    have := (rowL_eq_iff Λ ℓ v _ _).1 (hx _ (.inr rfl))
    rw [eval_word, h.form r] at this
    exact this
  · rintro ⟨hs, hv⟩ x (hx | rfl)
    · exact hs x hx
    · rw [rowL_eq_iff, eval_word, h.form r]; exact hv

theorem lane_carry (a : Nat) :
    Λ.lane ℓ ((carryLin Λ a).eval v) = Λ.lane ℓ (v a) <<< 1 :=
  lane_shift_eval Λ ℓ v a (.shl 1) (by simp [Sh.below, Λ.one_lt])

theorem lane_const (c : BitVec w) : Λ.lane ℓ ((SlabLin.const (Λ.pack c)).eval v) = c := by
  rw [eval_const, Λ.lane_pack]

/-- The row of an addition holds in a lane exactly when its carry relation does. -/
theorem addRow_iff (fx fy : SlabLin) (a : Nat) :
    RowL Λ ℓ v ⟨fx.xor (carryLin Λ a), fy.xor (carryLin Λ a), (SlabLin.word a).xor (carryLin Λ a)⟩ ↔
      carryOk (Λ.lane ℓ (fx.eval v)) (Λ.lane ℓ (fy.eval v)) (Λ.lane ℓ (v a)) := by
  unfold RowL carryOk
  simp only [lane_xor_eval, lane_carry, eval_word]

theorem andRow_iff (fx fy : SlabLin) (a : Nat) :
    RowL Λ ℓ v ⟨fx, fy, SlabLin.word a⟩ ↔
      Λ.lane ℓ (fx.eval v) &&& Λ.lane ℓ (fy.eval v) = Λ.lane ℓ (v a) := by
  unfold RowL
  rw [eval_word]
  exact xor_eq_zero_iff' _ _

/-! ### One term of a `lin` op -/

theorem linTerm_sound {vs : List (BitVec w)} (p : RowSt × SlabLin) (t : Nat × Sh)
    (h : Inv Λ ℓ v p.1 vs) (ht : t.1 < vs.length ∧ t.2.below w = true)
    (hrows : ∀ x ∈ (linTerm Λ mb p t).1.rows, RowL Λ ℓ v x) :
    Inv Λ ℓ v (linTerm Λ mb p t).1 vs ∧
      Λ.lane ℓ ((linTerm Λ mb p t).2.eval v) = Λ.lane ℓ (p.2.eval v) ^^^ t.2.eval (vs.getD t.1 0) := by
  unfold linTerm at hrows ⊢
  by_cases hid : t.2 = .id
  · simp only [hid, ↓reduceIte] at hrows ⊢
    exact ⟨h, by rw [lane_xor_eval, h.form]; rfl⟩
  · simp only [hid, ↓reduceIte] at hrows ⊢
    cases hw : p.1.word t.1 with
    | some k =>
      have hm : matReg mb p.1 t.1 = p.1 := by simp [matReg, hw]
      have hk : matWord mb p.1 t.1 = k := by simp [matWord, hw]
      rw [hm, hk]
      exact ⟨h, by rw [lane_xor_eval, lane_shift_eval Λ ℓ v k t.2 ht.2, h.word t.1 k hw]⟩
    | none =>
      have hk : matWord mb p.1 t.1 = mb + p.1.regs.length := by simp [matWord, hw]
      rw [hk]
      have hv := ((matReg_row mb h t.1 hw).1 hrows).2
      exact ⟨h.mat mb t.1 ht.1 (fun _ => hv),
        by rw [lane_xor_eval, lane_shift_eval Λ ℓ v _ t.2 ht.2, hv]⟩

theorem linTerm_complete {vs : List (BitVec w)} (p : RowSt × SlabLin) (t : Nat × Sh)
    (h : Inv Λ ℓ v p.1 vs) (hrows : ∀ x ∈ p.1.rows, RowL Λ ℓ v x)
    (ht : t.1 < vs.length ∧ t.2.below w = true)
    (hm : p.1.word t.1 = none → t.2 ≠ .id → Λ.lane ℓ (v (mb + p.1.regs.length)) = vs.getD t.1 0) :
    Inv Λ ℓ v (linTerm Λ mb p t).1 vs ∧ (∀ x ∈ (linTerm Λ mb p t).1.rows, RowL Λ ℓ v x) ∧
      Λ.lane ℓ ((linTerm Λ mb p t).2.eval v) = Λ.lane ℓ (p.2.eval v) ^^^ t.2.eval (vs.getD t.1 0) := by
  unfold linTerm
  by_cases hid : t.2 = .id
  · simp only [hid, ↓reduceIte]
    exact ⟨h, hrows, by rw [lane_xor_eval, h.form]; rfl⟩
  · simp only [hid, ↓reduceIte]
    cases hw : p.1.word t.1 with
    | some k =>
      have hm' : matReg mb p.1 t.1 = p.1 := by simp [matReg, hw]
      have hk : matWord mb p.1 t.1 = k := by simp [matWord, hw]
      rw [hm', hk]
      exact ⟨h, hrows, by rw [lane_xor_eval, lane_shift_eval Λ ℓ v k t.2 ht.2, h.word t.1 k hw]⟩
    | none =>
      have hk : matWord mb p.1 t.1 = mb + p.1.regs.length := by simp [matWord, hw]
      rw [hk]
      have hv := hm hw hid
      exact ⟨h.mat mb t.1 ht.1 (fun _ => hv), (matReg_row mb h t.1 hw).2 ⟨hrows, hv⟩,
        by rw [lane_xor_eval, lane_shift_eval Λ ℓ v _ t.2 ht.2, hv]⟩

/-! ### A `lin` op's terms -/

theorem fold_sound {vs : List (BitVec w)} : ∀ (ts : List (Nat × Sh)) (p : RowSt × SlabLin),
    Inv Λ ℓ v p.1 vs → (∀ t ∈ ts, t.1 < vs.length ∧ t.2.below w = true) →
    (∀ x ∈ (ts.foldl (linTerm Λ mb) p).1.rows, RowL Λ ℓ v x) →
    Inv Λ ℓ v (ts.foldl (linTerm Λ mb) p).1 vs ∧
      Λ.lane ℓ ((ts.foldl (linTerm Λ mb) p).2.eval v) =
        ts.foldl (fun acc t => acc ^^^ t.2.eval (vs.getD t.1 0)) (Λ.lane ℓ (p.2.eval v))
  | [], _, h, _, _ => ⟨h, rfl⟩
  | t :: ts, p, h, hts, hrows => by
    simp only [List.foldl_cons] at hrows ⊢
    have hp := ext_fold Λ mb ts (linTerm Λ mb p t)
    have h1 := linTerm_sound mb p t h (hts t (.head _)) (hp.rows hrows)
    have := fold_sound ts _ h1.1 (fun t' ht' => hts t' (.tail _ ht')) hrows
    rw [h1.2] at this
    exact this

theorem regs_linTerm_mat (p : RowSt × SlabLin) (t : Nat × Sh) (hw : p.1.word t.1 = none)
    (hid : t.2 ≠ .id) : (linTerm Λ mb p t).1.regs = p.1.regs ++ [t.1] := by
  simp [linTerm, hid, matReg, hw]

theorem fold_complete {vs : List (BitVec w)} (F : List Nat) (G : List (BitVec w))
    (hM : ∀ i, i < F.length → Λ.lane ℓ (v (mb + i)) = G.getD (F.getD i 0) 0)
    (hG : ∀ r, r < vs.length → G.getD r 0 = vs.getD r 0) :
    ∀ (ts : List (Nat × Sh)) (p : RowSt × SlabLin),
    Inv Λ ℓ v p.1 vs → (∀ x ∈ p.1.rows, RowL Λ ℓ v x) →
    (∀ t ∈ ts, t.1 < vs.length ∧ t.2.below w = true) →
    (∃ u, F = (ts.foldl (linTerm Λ mb) p).1.regs ++ u) →
    Inv Λ ℓ v (ts.foldl (linTerm Λ mb) p).1 vs ∧
      (∀ x ∈ (ts.foldl (linTerm Λ mb) p).1.rows, RowL Λ ℓ v x) ∧
      Λ.lane ℓ ((ts.foldl (linTerm Λ mb) p).2.eval v) =
        ts.foldl (fun acc t => acc ^^^ t.2.eval (vs.getD t.1 0)) (Λ.lane ℓ (p.2.eval v))
  | [], _, h, hrows, _, _ => ⟨h, hrows, rfl⟩
  | t :: ts, p, h, hrows, hts, hF => by
    simp only [List.foldl_cons] at hF ⊢
    have ht := hts t (.head _)
    have hm : p.1.word t.1 = none → t.2 ≠ .id →
        Λ.lane ℓ (v (mb + p.1.regs.length)) = vs.getD t.1 0 := by
      intro hw hid
      obtain ⟨⟨_, _⟩, ⟨u1, hu1⟩⟩ := ext_fold Λ mb ts (linTerm Λ mb p t)
      obtain ⟨u, hu⟩ := hF
      rw [hu1, regs_linTerm_mat mb p t hw hid] at hu
      have hFi : F.getD p.1.regs.length 0 = t.1 := by
        rw [hu, List.append_assoc, List.append_assoc]
        simp [List.getD_eq_getElem?_getD]
      have hlt : p.1.regs.length < F.length := by rw [hu]; simp
      rw [hM _ hlt, hFi, hG _ ht.1]
    have h1 := linTerm_complete mb p t h hrows ht hm
    have := fold_complete F G hM hG ts _ h1.1 h1.2.1 (fun t' ht' => hts t' (.tail _ ht')) hF
    rw [h1.2.2] at this
    exact this

/-! ### One op -/

theorem step_sound {s : RowSt} {vs : List (BitVec w)} (op : Op w) (h : Inv Λ ℓ v s vs)
    (hwf : op.WF vs.length) (hr : rowable op = true)
    (hrows : ∀ x ∈ (rowStep Λ mb s op).rows, RowL Λ ℓ v x) :
    Inv Λ ℓ v (rowStep Λ mb s op) (vs ++ [evalOp vs op]) := by
  cases op with
  | add i j =>
    have hrow := hrows _ (List.mem_append_right _ (List.mem_singleton_self _))
    rw [addRow_iff, h.form, h.form] at hrow
    refine h.push _ _ _ _ _ ?_ (fun _ hk => by cases hk)
    rw [lane_xor_eval, lane_xor_eval, lane_carry, h.form, h.form]
    exact carryOk_sum hrow
  | addc i c =>
    have hrow := hrows _ (List.mem_append_right _ (List.mem_singleton_self _))
    rw [addRow_iff, h.form, lane_const] at hrow
    refine h.push _ _ _ _ _ ?_ (fun _ hk => by cases hk)
    rw [lane_xor_eval, lane_xor_eval, lane_carry, h.form, lane_const]
    exact carryOk_sum hrow
  | lin c ts =>
    have hf := fold_sound mb ts (s, SlabLin.const (Λ.pack c)) h hwf
      ((ext_push _ _ _ _ _).rows hrows)
    rw [lane_const] at hf
    exact hf.1.push _ _ _ _ _ hf.2 (fun _ hk => by cases hk)
  | andx i j k =>
    have hrow := hrows _ (List.mem_append_right _ (List.mem_singleton_self _))
    rw [andRow_iff, h.form, h.form] at hrow
    refine h.push _ _ _ _ _ ?_ (fun _ hk => by cases hk)
    rw [lane_xor_eval, eval_word, h.form, ← hrow]
    rfl
  | copy i =>
    have hrow := hrows _ (List.mem_append_right _ (List.mem_singleton_self _))
    rw [rowL_eq_iff, eval_word, h.form] at hrow
    refine h.push _ _ _ _ _ ?_ ?_
    · rw [eval_word]; exact hrow
    · intro k hk; cases hk; exact hrow
  | mul i j => cases hr
  | mulhi i j => cases hr
  | sub i j => cases hr
  | ltu i j => cases hr
  | andc i c => cases hr
  | sar i k => cases hr

theorem step_complete {s : RowSt} {vs : List (BitVec w)} (F : List Nat) (G : List (BitVec w))
    (hM : ∀ i, i < F.length → Λ.lane ℓ (v (mb + i)) = G.getD (F.getD i 0) 0)
    (hG : ∀ r, r < vs.length → G.getD r 0 = vs.getD r 0) (op : Op w) (h : Inv Λ ℓ v s vs)
    (hrows : ∀ x ∈ s.rows, RowL Λ ℓ v x) (hwf : op.WF vs.length) (hr : rowable op = true)
    (hF : ∃ u, F = (rowStep Λ mb s op).regs ++ u)
    (hadv : op.advised = true → Λ.lane ℓ (v s.adv) = adviceOp vs op) :
    Inv Λ ℓ v (rowStep Λ mb s op) (vs ++ [evalOp vs op]) ∧
      ∀ x ∈ (rowStep Λ mb s op).rows, RowL Λ ℓ v x := by
  cases op with
  | add i j =>
    have ha := hadv rfl
    have hok : carryOk (vs.getD i 0) (vs.getD j 0) (Λ.lane ℓ (v s.adv)) := by
      rw [ha]; exact carries_ok _ _
    refine ⟨h.push _ _ _ _ _ ?_ (fun _ hk => by cases hk), ?_⟩
    · rw [lane_xor_eval, lane_xor_eval, lane_carry, h.form, h.form]
      exact carryOk_sum hok
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hrows x hx
      · rw [List.mem_singleton] at hx; subst hx
        rw [addRow_iff, h.form, h.form]; exact hok
  | addc i c =>
    have ha := hadv rfl
    have hok : carryOk (vs.getD i 0) c (Λ.lane ℓ (v s.adv)) := by
      rw [ha]; exact carries_ok _ _
    refine ⟨h.push _ _ _ _ _ ?_ (fun _ hk => by cases hk), ?_⟩
    · rw [lane_xor_eval, lane_xor_eval, lane_carry, h.form, lane_const]
      exact carryOk_sum hok
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hrows x hx
      · rw [List.mem_singleton] at hx; subst hx
        rw [addRow_iff, h.form, lane_const]; exact hok
  | lin c ts =>
    have hf := fold_complete mb F G hM hG ts (s, SlabLin.const (Λ.pack c)) h hrows hwf hF
    rw [lane_const] at hf
    refine ⟨hf.1.push _ _ _ _ _ hf.2.2 (fun _ hk => by cases hk), ?_⟩
    intro x hx
    simp only [rowStep, RowSt.push, List.append_nil] at hx
    exact hf.2.1 x hx
  | andx i j k =>
    have ha := hadv rfl
    refine ⟨h.push _ _ _ _ _ ?_ (fun _ hk => by cases hk), ?_⟩
    · rw [lane_xor_eval, eval_word, h.form, ha]; rfl
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hrows x hx
      · rw [List.mem_singleton] at hx; subst hx
        rw [andRow_iff, h.form, h.form, ha]; rfl
  | copy i =>
    have ha := hadv rfl
    refine ⟨h.push _ _ _ _ _ (by rw [eval_word, ha]; rfl) (fun k hk => by cases hk; rw [ha]; rfl), ?_⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hrows x hx
    · rw [List.mem_singleton] at hx; subst hx
      rw [rowL_eq_iff, eval_word, h.form, ha]; rfl
  | mul i j => cases hr
  | mulhi i j => cases hr
  | sub i j => cases hr
  | ltu i j => cases hr
  | andc i c => cases hr
  | sar i k => cases hr

/-! ### The program -/

theorem run_sound : ∀ (ops : List (Op w)) (s : RowSt) (vs : List (BitVec w)),
    Inv Λ ℓ v s vs → OpsWF vs.length ops → (∀ op ∈ ops, rowable op = true) →
    (∀ x ∈ (rowRun Λ mb s ops).rows, RowL Λ ℓ v x) →
    Inv Λ ℓ v (rowRun Λ mb s ops) (evalOps vs ops)
  | [], _, _, h, _, _, _ => h
  | op :: ops, s, vs, h, hwf, hr, hrows => by
    have h1 := step_sound mb op h hwf.1 (hr op (.head _))
      ((ext_run Λ mb ops (rowStep Λ mb s op)).rows hrows)
    exact run_sound ops _ _ h1 (by simpa using hwf.2) (fun o ho => hr o (.tail _ ho)) hrows

theorem run_complete (F : List Nat) (G : List (BitVec w))
    (hM : ∀ i, i < F.length → Λ.lane ℓ (v (mb + i)) = G.getD (F.getD i 0) 0) :
    ∀ (ops : List (Op w)) (s : RowSt) (vs : List (BitVec w)),
    Inv Λ ℓ v s vs → (∀ x ∈ s.rows, RowL Λ ℓ v x) → OpsWF vs.length ops →
    (∀ op ∈ ops, rowable op = true) → G = evalOps vs ops →
    (∃ u, F = (rowRun Λ mb s ops).regs ++ u) →
    (∀ k, k < adviceCount ops → Λ.lane ℓ (v (s.adv + k)) = (adviceOps vs ops).getD k 0) →
    Inv Λ ℓ v (rowRun Λ mb s ops) (evalOps vs ops) ∧ ∀ x ∈ (rowRun Λ mb s ops).rows, RowL Λ ℓ v x
  | [], _, _, h, hrows, _, _, _, _, _ => ⟨h, hrows⟩
  | op :: ops, s, vs, h, hrows, hwf, hr, hG, hF, hA => by
    have hG' : ∀ r, r < vs.length → G.getD r 0 = vs.getD r 0 := by
      intro r hr'
      obtain ⟨t, ht, _⟩ := evalOps_prefix (op :: ops) vs
      rw [hG, ht, getD_append_lt hr']
    have hF' : ∃ u, F = (rowStep Λ mb s op).regs ++ u := by
      obtain ⟨u, hu⟩ := hF
      obtain ⟨_, ⟨u1, hu1⟩⟩ := ext_run Λ mb ops (rowStep Λ mb s op)
      exact ⟨u1 ++ u, by rw [hu, show rowRun Λ mb s (op :: ops) = rowRun Λ mb (rowStep Λ mb s op) ops from rfl,
        hu1, List.append_assoc]⟩
    have hcount : adviceCount (op :: ops) = (if op.advised then 1 else 0) + adviceCount ops := by
      unfold adviceCount
      rw [List.filter_cons]
      split <;> simp_all <;> omega
    have hadv : op.advised = true → Λ.lane ℓ (v s.adv) = adviceOp vs op := by
      intro ha
      have := hA 0 (by rw [hcount, ha]; simp only [↓reduceIte]; omega)
      simpa [adviceOps, ha] using this
    have h1 := step_complete mb F G hM hG' op h hrows hwf.1 (hr op (.head _)) hF' hadv
    refine run_complete F G hM ops _ _ h1.1 h1.2 (by simpa using hwf.2)
      (fun o ho => hr o (.tail _ ho)) hG hF ?_
    intro k hk
    rw [step_adv]
    by_cases ha : op.advised = true
    · have := hA (k + 1) (by rw [hcount, ha]; simp; omega)
      simp only [ha, ↓reduceIte]
      rw [show s.adv + 1 + k = s.adv + (k + 1) by omega, this]
      simp [adviceOps, ha]
    · have hf : op.advised = false := by simpa using ha
      have := hA k (by rw [hcount, hf]; simpa using hk)
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [this]
      simp [adviceOps, hf]

end inv

/-! ## The slot -/

/-- A form over slot words read at base `b`. -/
def linAt (b : Nat) (l : SlabLin) : SlabLin := ⟨l.constWord, l.terms.map fun t => (b + t.1, t.2)⟩

def rowAt (b : Nat) (r : SlabAndRow) : SlabAndRow := ⟨linAt b r.a, linAt b r.b, linAt b r.c⟩

theorem linAt_eval (b : Nat) (l : SlabLin) (v : Nat → BitVec 64) :
    (linAt b l).eval v = l.eval fun j => v (b + j) := by
  simp [linAt, SlabLin.eval, List.foldl_map]

theorem rowAt_sat (b : Nat) (r : SlabAndRow) (v : Nat → BitVec 64) :
    (rowAt b r).Sat v ↔ r.Sat fun j => v (b + j) := by
  simp only [rowAt, SlabAndRow.Sat, linAt_eval]

theorem map_range_getD {α β : Type} (l : List α) (d : α) (f : α → β) :
    (List.range l.length).map (fun q => f (l.getD q d)) = l.map f := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1)]

section slot
variable {w : Nat} {ι : Type} (Λ : Lanes w ι) (p : Prog w)

/-- Registers `0 .. n - 1` are the slot's words `0 .. n - 1`; the first advice word is `n`. -/
def rowInit (n : Nat) : RowSt :=
  ⟨(List.range n).map SlabLin.word, (List.range n).map some, n, [], []⟩

/-- The program's rows at slot base 0: advice words from `inputs`, materialised registers from
`inputs + adviceWords`. -/
def compiled : RowSt := rowRun Λ (p.inputs + p.adviceWords) (rowInit p.inputs) p.ops

/-- The first output word. -/
def outBase : Nat := p.inputs + p.adviceWords + (compiled Λ p).regs.length

/-- Output word `q` equals its register's form. -/
def outRows : List SlabAndRow :=
  let s := compiled Λ p
  let ob := outBase Λ p
  (List.range p.outputs.length).map fun q =>
    ⟨SlabLin.zero, SlabLin.zero, (SlabLin.word (ob + q)).xor (s.form (p.outputs.getD q 0))⟩

def slotRows : List SlabAndRow := (compiled Λ p).rows ++ outRows Λ p

/-- Lane value of interior word `j` for an instance with inputs `inp`: the honest advice
(`Arx.Prog.advice`) and the materialised registers' values. -/
def honest (inp : List (BitVec w)) (j : Nat) : BitVec w :=
  if j < p.inputs + p.adviceWords then (adviceOps inp p.ops).getD (j - p.inputs) 0
  else (evalOps inp p.ops).getD ((compiled Λ p).regs.getD (j - (p.inputs + p.adviceWords)) 0) 0

/-- Lane `ℓ` of the slot's input words at `base`. -/
def laneIns (ℓ : ι) (v : Nat → BitVec 64) (base : Nat) : List (BitVec w) :=
  (List.range p.inputs).map fun i => Λ.lane ℓ (v (base + i))

/-- The slot: inputs `0 .. n - 1`, one advice word per advised op, one word per materialised
register, then the outputs. -/
def slot : Slot where
  size := outBase Λ p + p.outputs.length
  ins := List.range p.inputs
  outs := (List.range p.outputs.length).map (outBase Λ p + ·)
  interior := fun j => decide (p.inputs ≤ j) && decide (j < outBase Λ p)
  rows := fun base => (slotRows Λ p).map (rowAt base)
  fill := fun v base j => Λ.join fun ℓ => honest Λ p (laneIns Λ p ℓ v base) j

variable {Λ}

theorem inv_init (ℓ : ι) (v : Nat → BitVec 64) (n : Nat) (vs : List (BitVec w)) (hl : vs.length = n)
    (hv : ∀ i, i < n → Λ.lane ℓ (v i) = vs.getD i 0) : Inv Λ ℓ v (rowInit n) vs := by
  refine ⟨by simp [rowInit, hl], by simp [rowInit, hl], ?_, ?_, by simp [rowInit]⟩
  · intro r
    by_cases hr : r < n
    · simp only [RowSt.form, rowInit, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hr, Option.map_some, Option.getD_some, eval_word]
      rw [hv r hr, List.getD_eq_getElem?_getD]
    · have h1 : (rowInit n).form r = SlabLin.zero := by
        simp [RowSt.form, rowInit, List.getD_eq_getElem?_getD, hr]
      rw [h1, eval_zero, Λ.lane_zero, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega)]
      rfl
  · intro r k hk
    by_cases hr : r < n
    · simp [RowSt.word, rowInit, List.getD_eq_getElem?_getD, List.getElem?_range hr] at hk
      subst hk; exact hv r hr
    · simp [RowSt.word, rowInit, List.getD_eq_getElem?_getD, hr] at hk

variable (Λ)

/-- **Each lane of a satisfying witness carries the program**: the slot's output words, read in
lane `ℓ`, are `p.eval` of its input words in lane `ℓ`. -/
theorem slot_sound_lane (hwf : p.WF) (hr : ∀ op ∈ p.ops, rowable op = true) (ℓ : ι)
    (v : Nat → BitVec 64) (hrows : ∀ r ∈ slotRows Λ p, r.Sat v) :
    (List.range p.outputs.length).map (fun q => Λ.lane ℓ (v (outBase Λ p + q))) =
      p.eval ((List.range p.inputs).map fun i => Λ.lane ℓ (v i)) := by
  have hL : ∀ r ∈ slotRows Λ p, RowL Λ ℓ v r := fun r hr' => rowL_of_sat Λ ℓ v r (hrows r hr')
  have h0 : Inv Λ ℓ v (rowInit p.inputs) ((List.range p.inputs).map fun i => Λ.lane ℓ (v i)) :=
    inv_init ℓ v _ _ (by simp) (fun i hi => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_range hi])
  have hI := run_sound (p.inputs + p.adviceWords) p.ops _ _ h0 (by simpa using hwf.1) hr
    (fun x hx => hL x (List.mem_append_left _ hx))
  rw [Prog.eval, ← map_range_getD p.outputs 0]
  apply List.map_congr_left
  intro q hq
  have hrow := hL _ (List.mem_append_right _ (List.mem_map.2 ⟨q, hq, rfl⟩))
  rw [rowL_eq_iff, eval_word] at hrow
  rw [hrow]
  exact hI.form _

/-- **Every lane's honest values satisfy the slot's rows.** -/
theorem slot_complete_lane (hwf : p.WF) (hr : ∀ op ∈ p.ops, rowable op = true) (ℓ : ι)
    (v : Nat → BitVec 64) (inp : List (BitVec w)) (hl : inp.length = p.inputs)
    (hin : ∀ i, i < p.inputs → Λ.lane ℓ (v i) = inp.getD i 0)
    (hadv : ∀ k, k < p.adviceWords → Λ.lane ℓ (v (p.inputs + k)) = (adviceOps inp p.ops).getD k 0)
    (hmat : ∀ i, i < (compiled Λ p).regs.length →
      Λ.lane ℓ (v (p.inputs + p.adviceWords + i)) =
        (evalOps inp p.ops).getD ((compiled Λ p).regs.getD i 0) 0)
    (hout : ∀ q, q < p.outputs.length → Λ.lane ℓ (v (outBase Λ p + q)) = (p.eval inp).getD q 0) :
    ∀ r ∈ slotRows Λ p, RowL Λ ℓ v r := by
  have h0 := inv_init ℓ v p.inputs inp hl hin
  have hR := run_complete (p.inputs + p.adviceWords) (compiled Λ p).regs (evalOps inp p.ops) hmat
    p.ops (rowInit p.inputs) inp h0 (by simp [rowInit]) (by rw [hl]; exact hwf.1) hr rfl
    ⟨[], by simp [compiled]⟩
    (fun k hk => hadv k (by rw [Prog.adviceWords_eq]; exact hk))
  intro r hr'
  rcases List.mem_append.1 hr' with hx | hx
  · exact hR.2 r hx
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    have hq' := List.mem_range.1 hq
    have hf : Λ.lane ℓ (((compiled Λ p).form (p.outputs.getD q 0)).eval v) =
        (evalOps inp p.ops).getD (p.outputs.getD q 0) 0 := hR.1.form _
    rw [rowL_eq_iff, eval_word, hout q hq', hf, Prog.eval, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hq']
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq']

/-- **An add-rotate-xor program as slab AND rows.** `co` is any coprocessor whose relation is
"in every lane, the outputs are `p.eval` of the inputs" (`hco`). Who discharges the hypotheses:
`hco` is a definitional unfolding for `arxCo2` and `arxCo 64`; `hwf` is the program's `prog_wf`;
`hr` (no `mul`/`mulhi`, which the integer multiplier proves) is a structural lemma per program. -/
def gadget (co : Coprocessor)
    (hco : ∀ i o, co.Rel i o ↔ ∀ ℓ, o.map (Λ.lane ℓ) = p.eval (i.map (Λ.lane ℓ)))
    (hwf : p.WF) (hr : ∀ op ∈ p.ops, rowable op = true) : Gadget co where
  toSlot := slot Λ p
  interior_lt := fun j hj => by
    simp only [slot, Bool.and_eq_true, decide_eq_true_eq] at hj ⊢
    omega
  sound := by
    intro base v hrows
    rw [hco]
    intro ℓ
    have hs : ∀ r ∈ slotRows Λ p, r.Sat fun j => v (base + j) := fun r hr' =>
      (rowAt_sat base r v).1 (hrows _ (List.mem_map.2 ⟨r, hr', rfl⟩))
    have := slot_sound_lane Λ p hwf hr ℓ _ hs
    simp only [slot, List.map_map, Function.comp_def]
    rw [this]
  complete := by
    intro base v v' hrel hv' r hr'
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr'
    rw [rowAt_sat]
    apply sat_of_rowL Λ
    intro ℓ
    have hrel' := (hco _ _).1 hrel ℓ
    simp only [slot, List.map_map, Function.comp_def] at hrel' hv'
    have hob : p.inputs + p.adviceWords ≤ outBase Λ p := by simp [outBase]
    refine slot_complete_lane Λ p hwf hr ℓ _ (laneIns Λ p ℓ v base) (by simp [laneIns]) ?_ ?_ ?_ ?_ r0 hr0
    · intro i hi
      rw [hv' i (by omega)]
      simp [show ¬ p.inputs ≤ i by omega, laneIns, List.getD_eq_getElem?_getD,
        List.getElem?_range hi]
    · intro k hk
      rw [hv' _ (by omega)]
      simp only [show p.inputs ≤ p.inputs + k by omega, show p.inputs + k < outBase Λ p by omega,
        decide_true, Bool.and_self, ↓reduceIte, Λ.lane_join, honest,
        show p.inputs + k < p.inputs + p.adviceWords by omega, Nat.add_sub_cancel_left]
    · intro i hi
      have hlt : p.inputs + p.adviceWords + i < outBase Λ p := by simp [outBase]; omega
      rw [hv' _ (by omega)]
      simp only [show p.inputs ≤ p.inputs + p.adviceWords + i by omega, hlt,
        decide_true, Bool.and_self, ↓reduceIte, Λ.lane_join, honest,
        show ¬ p.inputs + p.adviceWords + i < p.inputs + p.adviceWords by omega,
        Nat.add_sub_cancel_left]
    · intro q hq
      rw [hv' _ (by omega)]
      simp only [show ¬ outBase Λ p + q < outBase Λ p by omega, decide_false, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
      have := congrArg (fun l => l.getD q 0) hrel'
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hq,
        Option.map_some, Option.getD_some] at this
      rw [List.getD_eq_getElem?_getD, this]
      simp [laneIns]

end slot

/-! ## Coprocessors -/

/-- **Two instances of a 32-bit program per word.** Instance 0 is the low 32 bits of every port
word, instance 1 the high 32 bits: the outputs' low halves are `prog.eval` of the inputs' low
halves (this conjunct is `arxCo 32 prog`'s relation), and the same for the high halves. A
circuit packs two instances' words into one port word per pair (`BitVec.append hi lo`), so one
call, and one slot of `gadget32` rows, is two compressions; a cycle block instance built from
this gadget is one slot of two compressions.

Its tag is `arx-lanes2`, not `arx2`: `arx2` is `SlabCallArx.arxCoPacked` (two values of one
instance per word, half as many ports), the form `dsig_slab::slab_circuit` runs and the bank step
uses. No emitter in `scripts/artifacts.tsv` lifts a circuit to calls of `arxCo2` (`sha256Gadget`,
`PanZk.Solana.Blake3ArxRows.blake3Gadget`), and the Rust registry has no arm for `arx-lanes2`: it
is an unemitted research form. -/
def arxCo2 (prog : Prog 32) : Coprocessor where
  tag := "arx-lanes2"
  params := (encode prog).data.toList
  ins := prog.inputs
  outs := prog.outputs.length
  Rel := fun i o => o.map (lane32 false) = prog.eval (i.map (lane32 false)) ∧
    o.map (lane32 true) = prog.eval (i.map (lane32 true))

theorem arxCo2_low (prog : Prog 32) (i o : List (BitVec 64)) (h : (arxCo2 prog).Rel i o) :
    (arxCo 32 prog).Rel i o := h.1

theorem arxCo2_rel (prog : Prog 32) (i o : List (BitVec 64)) :
    (arxCo2 prog).Rel i o ↔ ∀ ℓ, o.map (lanes32.lane ℓ) = prog.eval (i.map (lanes32.lane ℓ)) :=
  ⟨fun h ℓ => by cases ℓ; exact h.1; exact h.2, fun h => ⟨h false, h true⟩⟩

theorem arxCo64_rel (prog : Prog 64) (i o : List (BitVec 64)) :
    (arxCo 64 prog).Rel i o ↔ ∀ ℓ, o.map (lanes64.lane ℓ) = prog.eval (i.map (lanes64.lane ℓ)) :=
  ⟨fun h _ => h, fun h => h ()⟩

/-- A 32-bit program as rows over two-lane words: two instances per slot. -/
def gadget32 (prog : Prog 32) (hwf : prog.WF) (hr : ∀ op ∈ prog.ops, rowable op = true) :
    Gadget (arxCo2 prog) :=
  gadget lanes32 prog (arxCo2 prog) (arxCo2_rel prog) hwf hr

/-- A 64-bit program as rows over one-lane words. -/
def gadget64 (prog : Prog 64) (hwf : prog.WF) (hr : ∀ op ∈ prog.ops, rowable op = true) :
    Gadget (arxCo 64 prog) :=
  gadget lanes64 prog (arxCo 64 prog) (arxCo64_rel prog) hwf hr

theorem rowable_reloc {w : Nat} (f : Nat → Nat) (op : Op w) : rowable (op.reloc f) = rowable op := by
  cases op <;> rfl

theorem rowable_relocate {w : Nat} (ins : List Nat) (n : Nat) (ops : List (Op w))
    (h : ∀ op ∈ ops, rowable op = true) : ∀ op ∈ relocate ins n ops, rowable op = true := by
  intro op hop
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hop
  rw [rowable_reloc]; exact h o ho

/-! ## SHA-256 and SHA-512 -/

section hashes
open Dsig.Emit.RealCrypto (sha256Compress)

theorem sha256_rowable : ∀ op ∈ Dsig.Curves.Sha256Arx.prog.ops, rowable op = true := by
  have hs : ∀ n, ∀ op ∈ Dsig.Curves.Sha256Arx.schedOps n, rowable op = true := by
    intro n
    induction n with
    | zero => simp [Dsig.Curves.Sha256Arx.schedOps]
    | succ n ih =>
      intro op hop
      simp only [Dsig.Curves.Sha256Arx.schedOps, List.mem_append] at hop
      rcases hop with h | h
      · exact ih op h
      · exact rowable_relocate _ _ _ (by decide) op h
  have hr : ∀ r, ∀ op ∈ Dsig.Curves.Sha256Arx.roundOps r, rowable op = true := by
    intro r
    induction r with
    | zero => simp [Dsig.Curves.Sha256Arx.roundOps]
    | succ r ih =>
      intro op hop
      simp only [Dsig.Curves.Sha256Arx.roundOps, List.mem_append] at hop
      rcases hop with h | h
      · exact ih op h
      · exact rowable_relocate _ _ _
          (fun o ho => by simp only [Dsig.Curves.Sha256Arx.roundBlock, List.mem_cons,
            List.not_mem_nil, or_false] at ho; rcases ho with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> rfl) op h
  intro op hop
  simp only [Dsig.Curves.Sha256Arx.prog, Dsig.Curves.Sha256Arx.compressOps, List.mem_append] at hop
  rcases hop with (h | h) | h
  · exact hs 48 op h
  · exact hr 64 op h
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 h
    rfl

theorem sha512_rowable : ∀ op ∈ Dsig.Curves.Sha512Arx.prog.ops, rowable op = true := by
  intro op hop
  obtain ⟨o, _, rfl⟩ := List.mem_map.1 hop
  cases o <;> rfl

/-- SHA-256's compression as two-lane rows: one slot is two compressions. -/
def sha256Gadget : Gadget (arxCo2 Dsig.Curves.Sha256Arx.prog) :=
  gadget32 _ Dsig.Curves.Sha256Arx.prog_wf sha256_rowable

/-- SHA-512's compression as one-lane rows. -/
def sha512Gadget : Gadget (arxCo 64 Dsig.Curves.Sha512Arx.prog) :=
  gadget64 _ Dsig.Curves.Sha512Arx.prog_wf sha512_rowable

-- 24 inputs, 728 advice words, 172 materialised registers, 8 outputs; 908 rows.
#guard sha256Gadget.size == 932 && (sha256Gadget.rows 0).length == 908 &&
  (compiled lanes32 Dsig.Curves.Sha256Arx.prog).regs.length == 172

-- 24 inputs, 920 advice words, 220 materialised registers, 8 outputs; 1,148 rows.
#guard sha512Gadget.size == 1172 && (sha512Gadget.rows 0).length == 1148 &&
  (compiled lanes64 Dsig.Curves.Sha512Arx.prog).regs.length == 220

/-- **Each lane of a `sha256Gadget` slot is a SHA-256 compression**: when the rows hold and the
lane's input words are a state `H` and a block `M`, its output words are `sha256Compress H M`. -/
theorem sha256Gadget_sound (base : Nat) (v : Nat → BitVec 64)
    (h : ∀ r ∈ sha256Gadget.rows base, r.Sat v) (ℓ : Bool) (H : Vector UInt32 8) (M : Vector UInt32 16)
    (hin : sha256Gadget.ins.map (fun j => lane32 ℓ (v (base + j))) =
      H.toList.map UInt32.toBitVec ++ M.toList.map UInt32.toBitVec) :
    sha256Gadget.outs.map (fun j => lane32 ℓ (v (base + j))) =
      (sha256Compress H M).toList.map UInt32.toBitVec := by
  have := (arxCo2_rel _ _ _).1 (sha256Gadget.sound base v h) ℓ
  simp only [List.map_map, Function.comp_def] at this
  rw [← Dsig.Curves.Sha256Arx.prog_eval, ← hin]
  exact this

/-- **A `sha512Gadget` slot is a SHA-512 compression**: when the rows hold and the input words
are a state `H` and a block `M`, the output words are `Sha512.compress H M`. -/
theorem sha512Gadget_sound (base : Nat) (v : Nat → BitVec 64)
    (h : ∀ r ∈ sha512Gadget.rows base, r.Sat v) (H M : List (BitVec 64)) (hH : H.length = 8)
    (hM : M.length = 16) (hin : sha512Gadget.ins.map (fun j => v (base + j)) = H ++ M) :
    sha512Gadget.outs.map (fun j => v (base + j)) = Dsig.Curves.Sha512.compress H M := by
  have := sha512Gadget.sound base v h
  simp only [arxCo, BitVec.setWidth_eq, List.map_id'] at this
  rw [this, hin, Dsig.Curves.Sha512Arx.prog_eval H M hH hM]

#assert_std_axioms gadget gadget32 gadget64 sha256Gadget sha512Gadget sha256Gadget_sound
  sha512Gadget_sound slot_sound_lane slot_complete_lane

end hashes

end Dsig.Compiler.ArxRows
