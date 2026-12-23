import PanZk.ZkTls.ChaChaPolyEmit
import Dsig.Tactics.StdAxioms

/-! # Byte classes of hidden plaintext, eight bytes to a word

`panzk-zktls` keeps parts of a record's plaintext hidden while the verifier reads the framing
around them, so a hidden byte must be one that cannot change that framing.

* `printable_word.wprog` (`printableProg`): every byte of word 0 is printable ASCII,
  `0x20 ..= 0x7e`. A hidden HTTP header value then holds no CR or LF.
* `json_string_word.wprog` (`jsonStringProg`): every byte of word 0 is at least `0x20` and is
  neither `"` nor `\`. A hidden stretch of a JSON string then neither ends the string nor escapes
  the public quote after it. Bytes from `0x80` up are admitted, since a JSON string carries UTF-8.

`printable_sat_iff` and `jsonString_sat_iff`: a word extends to a satisfying assignment exactly
when all eight of its bytes are in the class.

A condition on one byte is a conjunction of its bits or their complements. The rows compute it at
one bit position of all eight bytes together: `t &&& (t >>> s)` doubles the length of a run of
bits, and an AND with the constant holding that position in each byte says the conjunction is
false. Bits that a shift carries over from the neighbouring byte land on positions no mask reads. -/

namespace PanZk.ZkTls.ByteClassEmit

open PanZk.Zkvm.WordCompile
open PanZk.ZkTls.ChaChaPolyEmit (WordProg encodeCsrWprg)

set_option autoImplicit false

/-- Bit `j` of every byte. -/
def everyByte (j : Nat) : BitVec 64 := 0x0101010101010101#64 <<< j

/-- The byte `b` in every byte. -/
def everyWord (b : Nat) : BitVec 64 := BitVec.ofNat 64 (b * 0x0101010101010101)

private theorem everyWord_bit : ∀ b ∈ [0xff, 0xdd, 0xa3], ∀ k j : Fin 8,
    (everyWord b).getLsbD (j.val + 8 * k.val) = b.testBit j.val := by decide

/-- Byte `k` of a word, little-endian. -/
def byteAt (x : BitVec 64) (k : Nat) : BitVec 8 := x.extractLsb' (8 * k) 8

/-! ## Rows -/

/-- `w c = (w a ^^^ m) &&& ((w b ^^^ m) >>> s)`. -/
def andShift (a b s : Nat) (m : BitVec 64) (c : Nat) : WordAndRow :=
  ⟨(WordLin.word a).xor (WordLin.const m),
    (WordLin.shift b (.srl (UInt8.ofNat s))).xor (WordLin.const (m >>> s)), WordLin.word c⟩

/-- Bit `j` of every byte of `w a` is zero. -/
def clear (a j : Nat) : WordAndRow := ⟨WordLin.word a, WordLin.const (everyByte j), WordLin.zero⟩

private theorem everyByte_bit : ∀ (i : Fin 64) (j : Fin 8),
    (everyByte j.val).getLsbD i.val = decide (i.val % 8 = j.val) := by decide

theorem clear_sat_iff {a j : Nat} (hj : j < 8) (w : Nat → BitVec 64) :
    (clear a j).Sat w ↔ ∀ k, k < 8 → (w a).getLsbD (j + 8 * k) = false := by
  rw [WordAndRow.sat_iff]
  simp only [clear, WordLin.eval_word, WordLin.eval_const, WordLin.eval_zero]
  constructor
  · intro h k hk
    have hb := congrArg (fun v => v.getLsbD (j + 8 * k)) h
    have hm := everyByte_bit ⟨j + 8 * k, by omega⟩ ⟨j, hj⟩
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hb
    rw [hm, decide_eq_true (by show (j + 8 * k) % 8 = j; omega), Bool.and_true] at hb
    exact hb
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hm := everyByte_bit ⟨i, hi⟩ ⟨j, hj⟩
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, hm]
    by_cases hij : i % 8 = j
    · have := h (i / 8) (by omega)
      rw [show j + 8 * (i / 8) = i by omega] at this
      simp [this]
    · simp [hij]

theorem andShift_sat_iff {a b s c : Nat} (hs : s < 64) (m : BitVec 64) (w : Nat → BitVec 64) :
    (andShift a b s m c).Sat w ↔ w c = (w a ^^^ m) &&& ((w b ^^^ m) >>> s) := by
  rw [WordAndRow.sat_iff]
  have h : (UInt8.ofNat s).toNat = s := by simp; omega
  simp only [andShift, WordLin.eval_xor, WordLin.eval_word, WordLin.eval_const, WordLin.eval_shift,
    ShiftOp.eval, h, show ¬ s ≥ 64 by omega, ↓reduceIte, BitVec.ushiftRight_xor_distrib]
  exact eq_comm

private theorem byteAt_bit (x : BitVec 64) (k j : Nat) (hj : j < 8) :
    (byteAt x k).getLsbD j = x.getLsbD (j + 8 * k) := by
  simp [byteAt, hj, Nat.add_comm]

/-! ## Printable ASCII -/

def printable (b : BitVec 8) : Bool := 0x20#8 ≤ b && b ≤ 0x7e#8

/-- Word 0 is the plaintext. Bit 0 of each byte of words 1, 2 and 3 is the conjunction of the
byte's bits `0..=1`, `0..=3` and `0..=6`. Bit 5 of each byte of word 4 says bits 5 and 6 are zero. -/
def printableProg : WordProg :=
  ⟨5, [andShift 0 0 1 0#64 1, andShift 1 1 2 0#64 2, andShift 2 2 3 0#64 3, clear 3 0,
    andShift 0 0 1 (everyWord 0xff) 4, clear 4 5, clear 0 7]⟩

private theorem printable_bits : ∀ b : BitVec 8, printable b =
    (!(b.getLsbD 0 && b.getLsbD 1 && (b.getLsbD 2 && b.getLsbD 3) &&
        (b.getLsbD 3 && b.getLsbD 4 && (b.getLsbD 5 && b.getLsbD 6))) &&
      (!((b.getLsbD 5 ^^ true) && (b.getLsbD 6 ^^ true)) && !b.getLsbD 7)) := by decide

/-- `(a ^^^ m) &&& ((a ^^^ m) >>> s)`, the value `andShift a a s m` gives its word. -/
def runs (a : BitVec 64) (s : Nat) (m : BitVec 64) : BitVec 64 := (a ^^^ m) &&& ((a ^^^ m) >>> s)

private theorem runs_bit (a m : BitVec 64) (s i : Nat) : (runs a s m).getLsbD i =
    ((a.getLsbD i ^^ m.getLsbD i) && (a.getLsbD (s + i) ^^ m.getLsbD (s + i))) := by
  simp only [runs, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]

/-- Every word of a satisfying assignment, given word 0. -/
def printableWords (x : BitVec 64) : Nat → BitVec 64
  | 0 => x
  | 1 => runs x 1 0#64
  | 2 => runs (runs x 1 0#64) 2 0#64
  | 3 => runs (runs (runs x 1 0#64) 2 0#64) 3 0#64
  | _ => runs x 1 (everyWord 0xff)

private theorem printable_masks (x : BitVec 64) (k : Nat) (hk : k < 8) :
    printable (byteAt x k) = true ↔ (printableWords x 3).getLsbD (0 + 8 * k) = false ∧
      (printableWords x 4).getLsbD (5 + 8 * k) = false ∧ x.getLsbD (7 + 8 * k) = false := by
  have e (j : Fin 8) := everyWord_bit 0xff (by decide) ⟨k, hk⟩ j
  have e5 : (everyWord 0xff).getLsbD (5 + 8 * k) = true := e 5
  have e6 : (everyWord 0xff).getLsbD (6 + 8 * k) = true := e 6
  rw [printable_bits]
  simp only [byteAt_bit, printableWords, runs_bit, BitVec.getLsbD_zero, Bool.xor_false,
    ← Nat.add_assoc, Nat.reduceAdd, Nat.reduceLT, e5, e6]
  generalize x.getLsbD (0 + 8 * k) = b0, x.getLsbD (1 + 8 * k) = b1, x.getLsbD (2 + 8 * k) = b2,
    x.getLsbD (3 + 8 * k) = b3, x.getLsbD (4 + 8 * k) = b4, x.getLsbD (5 + 8 * k) = b5,
    x.getLsbD (6 + 8 * k) = b6, x.getLsbD (7 + 8 * k) = b7
  revert b0 b1 b2 b3 b4 b5 b6 b7
  decide

/-- **A word extends to a satisfying assignment of `printableProg` exactly when its eight bytes
are printable.** -/
theorem printable_sat_iff (x : BitVec 64) :
    (∃ w, w 0 = x ∧ printableProg.Sat w) ↔ ∀ k, k < 8 → printable (byteAt x k) = true := by
  have hsat (w : Nat → BitVec 64) : printableProg.Sat w ↔
      w 1 = runs (w 0) 1 0#64 ∧ w 2 = runs (w 1) 2 0#64 ∧ w 3 = runs (w 2) 3 0#64 ∧
        (∀ k, k < 8 → (w 3).getLsbD (0 + 8 * k) = false) ∧ w 4 = runs (w 0) 1 (everyWord 0xff) ∧
          (∀ k, k < 8 → (w 4).getLsbD (5 + 8 * k) = false) ∧
            ∀ k, k < 8 → (w 0).getLsbD (7 + 8 * k) = false := by
    simp only [WordProg.Sat, printableProg, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true, andShift_sat_iff (show 1 < 64 by decide),
      andShift_sat_iff (show 2 < 64 by decide), andShift_sat_iff (show 3 < 64 by decide),
      clear_sat_iff (show 0 < 8 by decide), clear_sat_iff (show 5 < 8 by decide),
      clear_sat_iff (show 7 < 8 by decide), runs]
  constructor
  · rintro ⟨w, rfl, hw⟩ k hk
    obtain ⟨h1, h2, h3, c3, h4, c4, c0⟩ := (hsat w).mp hw
    refine (printable_masks _ k hk).mpr ⟨?_, ?_, c0 k hk⟩
    · have := c3 k hk; rwa [h3, h2, h1] at this
    · have := c4 k hk; rwa [h4] at this
  · intro h
    have m k hk := (printable_masks x k hk).mp (h k hk)
    exact ⟨printableWords x, rfl, (hsat _).mpr ⟨rfl, rfl, rfl, fun k hk => (m k hk).1, rfl,
      fun k hk => (m k hk).2.1, fun k hk => (m k hk).2.2⟩⟩

/-! ## JSON string content -/

/-- Neither a control byte, `"` nor `\`. -/
def jsonString (b : BitVec 8) : Bool := 0x20#8 ≤ b && b != 0x22#8 && b != 0x5c#8

/-- Word 0 is the plaintext. Bit 5 of each byte of word 2 says bits `5..=7` are zero. Bit 0 of each
byte of words 5 and 8 says the byte is `0x22` and `0x5c`: words 3 and 6 start the run from the
byte's agreement with those values, whose complements are `0xdd` and `0xa3`. -/
def jsonStringProg : WordProg :=
  ⟨9, [andShift 0 0 1 (everyWord 0xff) 1, andShift 1 1 1 0#64 2, clear 2 5,
    andShift 0 0 1 (everyWord 0xdd) 3, andShift 3 3 2 0#64 4, andShift 4 4 4 0#64 5, clear 5 0,
    andShift 0 0 1 (everyWord 0xa3) 6, andShift 6 6 2 0#64 7, andShift 7 7 4 0#64 8, clear 8 0]⟩

private theorem jsonString_bits : ∀ b : BitVec 8, jsonString b =
    ((b.getLsbD 5 || b.getLsbD 6 || b.getLsbD 7) &&
      !(!b.getLsbD 0 && b.getLsbD 1 && !b.getLsbD 2 && !b.getLsbD 3 && !b.getLsbD 4 && b.getLsbD 5 &&
        !b.getLsbD 6 && !b.getLsbD 7) &&
      !(!b.getLsbD 0 && !b.getLsbD 1 && b.getLsbD 2 && b.getLsbD 3 && b.getLsbD 4 && !b.getLsbD 5 &&
        b.getLsbD 6 && !b.getLsbD 7)) := by decide

/-- Bit 0 of each byte says the byte's complement is `m`. -/
def isByte (x : BitVec 64) (m : Nat) : BitVec 64 := runs (runs (runs x 1 (everyWord m)) 2 0#64) 4 0#64

/-- Every word of a satisfying assignment, given word 0. -/
def jsonStringWords (x : BitVec 64) : Nat → BitVec 64
  | 0 => x
  | 1 => runs x 1 (everyWord 0xff)
  | 2 => runs (runs x 1 (everyWord 0xff)) 1 0#64
  | 3 => runs x 1 (everyWord 0xdd)
  | 4 => runs (runs x 1 (everyWord 0xdd)) 2 0#64
  | 5 => isByte x 0xdd
  | 6 => runs x 1 (everyWord 0xa3)
  | 7 => runs (runs x 1 (everyWord 0xa3)) 2 0#64
  | _ => isByte x 0xa3

private theorem jsonString_masks (x : BitVec 64) (k : Nat) (hk : k < 8) :
    jsonString (byteAt x k) = true ↔ (jsonStringWords x 2).getLsbD (5 + 8 * k) = false ∧
      (isByte x 0xdd).getLsbD (0 + 8 * k) = false ∧ (isByte x 0xa3).getLsbD (0 + 8 * k) = false := by
  have e (b : Nat) (hb : b ∈ [0xff, 0xdd, 0xa3]) (j : Nat) (hj : j < 8) :
      (everyWord b).getLsbD (j + 8 * k) = b.testBit j := everyWord_bit b hb ⟨k, hk⟩ ⟨j, hj⟩
  rw [jsonString_bits]
  simp only [byteAt_bit, jsonStringWords, isByte, runs_bit, BitVec.getLsbD_zero, Bool.xor_false,
    ← Nat.add_assoc, Nat.reduceAdd, Nat.reduceLT,
    fun j hj => e 0xff (by decide) j hj, fun j hj => e 0xdd (by decide) j hj, fun j hj => e 0xa3 (by decide) j hj]
  generalize x.getLsbD (0 + 8 * k) = b0, x.getLsbD (1 + 8 * k) = b1, x.getLsbD (2 + 8 * k) = b2,
    x.getLsbD (3 + 8 * k) = b3, x.getLsbD (4 + 8 * k) = b4, x.getLsbD (5 + 8 * k) = b5,
    x.getLsbD (6 + 8 * k) = b6, x.getLsbD (7 + 8 * k) = b7
  revert b0 b1 b2 b3 b4 b5 b6 b7
  decide

/-- **A word extends to a satisfying assignment of `jsonStringProg` exactly when none of its eight
bytes is a control byte, `"` or `\`.** -/
theorem jsonString_sat_iff (x : BitVec 64) :
    (∃ w, w 0 = x ∧ jsonStringProg.Sat w) ↔ ∀ k, k < 8 → jsonString (byteAt x k) = true := by
  have hsat (w : Nat → BitVec 64) : jsonStringProg.Sat w ↔
      w 1 = runs (w 0) 1 (everyWord 0xff) ∧ w 2 = runs (w 1) 1 0#64 ∧
      (∀ k, k < 8 → (w 2).getLsbD (5 + 8 * k) = false) ∧
      w 3 = runs (w 0) 1 (everyWord 0xdd) ∧ w 4 = runs (w 3) 2 0#64 ∧ w 5 = runs (w 4) 4 0#64 ∧
      (∀ k, k < 8 → (w 5).getLsbD (0 + 8 * k) = false) ∧
      w 6 = runs (w 0) 1 (everyWord 0xa3) ∧ w 7 = runs (w 6) 2 0#64 ∧ w 8 = runs (w 7) 4 0#64 ∧
      ∀ k, k < 8 → (w 8).getLsbD (0 + 8 * k) = false := by
    simp only [WordProg.Sat, jsonStringProg, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true, andShift_sat_iff (show 1 < 64 by decide),
      andShift_sat_iff (show 2 < 64 by decide), andShift_sat_iff (show 4 < 64 by decide),
      clear_sat_iff (show 0 < 8 by decide), clear_sat_iff (show 5 < 8 by decide), runs]
  constructor
  · rintro ⟨w, rfl, hw⟩ k hk
    obtain ⟨h1, h2, c2, h3, h4, h5, c5, h6, h7, h8, c8⟩ := (hsat w).mp hw
    refine (jsonString_masks _ k hk).mpr ⟨?_, ?_, ?_⟩
    · have := c2 k hk; rwa [h2, h1] at this
    · have := c5 k hk; rwa [h5, h4, h3] at this
    · have := c8 k hk; rwa [h8, h7, h6] at this
  · intro h
    have m k hk := (jsonString_masks x k hk).mp (h k hk)
    exact ⟨jsonStringWords x, rfl, (hsat _).mpr ⟨rfl, rfl, fun k hk => (m k hk).1, rfl, rfl, rfl,
      fun k hk => (m k hk).2.1, rfl, rfl, rfl, fun k hk => (m k hk).2.2⟩⟩

/-! ## Emission -/

def artifacts : List (String × WordProg) :=
  [("printable_word.wprog", printableProg), ("json_string_word.wprog", jsonStringProg)]

theorem artifacts_wf : ∀ a ∈ artifacts, a.2.wfB = true := by decide

/-- Write both gadgets into `dir`. -/
def emit (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  for (name, prog) in artifacts do
    let bytes := encodeCsrWprg prog
    IO.FS.writeBinFile (dir / name) bytes
    IO.println s!"WPRG {dir / name} (words={prog.wordCount}, rows={prog.rows.length}, bytes={bytes.size})"

end PanZk.ZkTls.ByteClassEmit

#assert_std_axioms PanZk.ZkTls.ByteClassEmit.printable_sat_iff
  PanZk.ZkTls.ByteClassEmit.jsonString_sat_iff
