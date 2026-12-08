import PanZk.ZkTls.ChaChaPolyEmit

/-! # `PanZk.ZkTls.JsonStringByteEmit` — a hidden JSON byte cannot change the document's structure

`panzk-zktls` lets a response body keep string contents hidden while the verifier parses the rest
of the JSON document itself. That is only sound if a hidden byte cannot end the string it sits in
or start an escape that would swallow the public quote after it. This gadget proves, for one
hidden byte given as eight Boolean witnesses, that it is

* not a control byte (`0x20 ≤ byte`),
* not the quote `"` (`0x22`), and
* not the backslash `\` (`0x5c`).

Bytes `0x80` and above are admitted: a JSON string carries UTF-8. An escape sequence inside an
otherwise hidden string therefore has to be public.

Words 0–7 are the bits. Words 8–9 chain `¬b5 ∧ ¬b6 ∧ ¬b7`, which must be zero. Words 10–16 chain
the eight literals of `byte = 0x22` and words 17–23 those of `byte = 0x5c`; both chains must end in
zero. The emitted artifact is canonical CSR `WPRG` v1. -/

namespace PanZk.ZkTls.JsonStringByteEmit

open PanZk.ZkTls.ChaChaPolyEmit

set_option autoImplicit false

private theorem bool_word_of_and_not1 {x : BitVec 64} (h : x &&& ~~~1#64 = 0#64) :
    x = 0#64 ∨ x = 1#64 := by
  have hhi : ∀ j : Nat, x.getLsbD (j + 1) = false := by
    intro j
    have h' := congrArg (fun v => v.getLsbD (j + 1)) h
    have h1 : (1#64 : BitVec 64).getLsbD (j + 1) = false := by
      simp only [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : 1 / 2 ^ (j + 1) = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
      simp [hdiv]
    by_cases hj : j + 1 < 64
    · simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hj, decide_true, h1,
        Bool.not_false, Bool.and_true, BitVec.getLsbD_zero] at h'
      exact h'
    · exact BitVec.getLsbD_of_ge x (j + 1) (by omega)
  cases hb0 : x.getLsbD 0
  · left
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    cases i with
    | zero => simpa using hb0
    | succ j => rw [hhi j, BitVec.getLsbD_zero]
  · right
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    cases i with
    | zero => simpa using hb0
    | succ j =>
      have h1 : (1#64 : BitVec 64).getLsbD (j + 1) = false := by
        simp only [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : 1 / 2 ^ (j + 1) = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
        simp [hdiv]
      rw [hhi j, h1]

/-- Bit `i`. -/
def bitL (i : Nat) : WordLin := WordLin.word i

/-- The complement of bit `i`, for a Boolean word. -/
def nbitL (i : Nat) : WordLin := (WordLin.word i).xorC (WordLin.const 1#64)

theorem bitL_eval (i : Nat) (w : Nat → BitVec 64) : (bitL i).eval w = w i :=
  WordLin.eval_word i w

theorem nbitL_eval (i : Nat) (w : Nat → BitVec 64) : (nbitL i).eval w = w i ^^^ 1#64 := by
  rw [nbitL, WordLin.eval_xorC, WordLin.eval_word, WordLin.eval_const]

/-- Word `i` is `0` or `1`. -/
def boolRow (i : Nat) : WordAndRow := ⟨WordLin.word i, WordLin.const (~~~1#64), WordLin.zero⟩

/-- Word `c` is `x ∧ y`. -/
def andRow (x y : WordLin) (c : Nat) : WordAndRow := ⟨x, y, WordLin.word c⟩

/-- Word `i` is zero. -/
def zeroRow (i : Nat) : WordAndRow := WordAndRow.linearZero (WordLin.word i)

theorem boolRow_sound {i : Nat} {w : Nat → BitVec 64} (h : (boolRow i).Sat w) :
    w i = 0#64 ∨ w i = 1#64 := by
  have h' := (WordAndRow.sat_iff _ w).1 h
  simp only [boolRow, WordLin.eval_word, WordLin.eval_const, WordLin.eval_zero] at h'
  exact bool_word_of_and_not1 h'

theorem andRow_sound {x y : WordLin} {c : Nat} {w : Nat → BitVec 64} (h : (andRow x y c).Sat w) :
    x.eval w &&& y.eval w = w c := by
  have h' := (WordAndRow.sat_iff _ w).1 h
  simpa only [andRow, WordLin.eval_word] using h'

theorem zeroRow_sound {i : Nat} {w : Nat → BitVec 64} (h : (zeroRow i).Sat w) : w i = 0#64 := by
  have h' := (WordAndRow.sat_linearZero_iff _ w).1 h
  simpa only [WordLin.eval_word] using h'

/-- The 27 rows of the gadget. -/
def jsonStringByteRows : List WordAndRow :=
  [ boolRow 0, boolRow 1, boolRow 2, boolRow 3, boolRow 4, boolRow 5, boolRow 6, boolRow 7,
    andRow (nbitL 5) (nbitL 6) 8, andRow (bitL 8) (nbitL 7) 9, zeroRow 9,
    andRow (bitL 1) (bitL 5) 10, andRow (bitL 10) (nbitL 0) 11, andRow (bitL 11) (nbitL 2) 12,
    andRow (bitL 12) (nbitL 3) 13, andRow (bitL 13) (nbitL 4) 14, andRow (bitL 14) (nbitL 6) 15,
    andRow (bitL 15) (nbitL 7) 16, zeroRow 16,
    andRow (bitL 2) (bitL 3) 17, andRow (bitL 17) (bitL 4) 18, andRow (bitL 18) (bitL 6) 19,
    andRow (bitL 19) (nbitL 0) 20, andRow (bitL 20) (nbitL 1) 21, andRow (bitL 21) (nbitL 5) 22,
    andRow (bitL 22) (nbitL 7) 23, zeroRow 23 ]

/-- **`json_string_byte.wprog`**: 24 words, 27 rows. -/
def jsonStringByteProg : WordProg := ⟨24, jsonStringByteRows⟩

theorem jsonStringByteProg_shape :
    jsonStringByteProg.wordCount = 24 ∧ jsonStringByteProg.rows.length = 27 := ⟨rfl, rfl⟩

theorem jsonStringByteProg_wf : jsonStringByteProg.wfB = true := by decide

/-- The byte assembled from the gadget's eight Boolean witnesses. -/
def jsonStringByte (w : Nat → BitVec 64) : BitVec 64 :=
  w 0 ^^^ (w 1 <<< 1) ^^^ (w 2 <<< 2) ^^^ (w 3 <<< 3) ^^^
    (w 4 <<< 4) ^^^ (w 5 <<< 5) ^^^ (w 6 <<< 6) ^^^ (w 7 <<< 7)

/-- **Soundness.** A satisfying assignment assembles to a byte that is not a control byte, not
`"` and not `\`. -/
theorem jsonStringByte_sound (w : Nat → BitVec 64) (hsat : jsonStringByteProg.Sat w) :
    32 ≤ (jsonStringByte w).toNat ∧ (jsonStringByte w).toNat ≤ 255 ∧
      (jsonStringByte w).toNat ≠ 34 ∧ (jsonStringByte w).toNat ≠ 92 := by
  have m : ∀ r, r ∈ jsonStringByteRows → r.Sat w := hsat
  have b0 := boolRow_sound (m (boolRow 0) (by decide))
  have b1 := boolRow_sound (m (boolRow 1) (by decide))
  have b2 := boolRow_sound (m (boolRow 2) (by decide))
  have b3 := boolRow_sound (m (boolRow 3) (by decide))
  have b4 := boolRow_sound (m (boolRow 4) (by decide))
  have b5 := boolRow_sound (m (boolRow 5) (by decide))
  have b6 := boolRow_sound (m (boolRow 6) (by decide))
  have b7 := boolRow_sound (m (boolRow 7) (by decide))
  have c8 := andRow_sound (m (andRow (nbitL 5) (nbitL 6) 8) (by decide))
  have c9 := andRow_sound (m (andRow (bitL 8) (nbitL 7) 9) (by decide))
  have z9 := zeroRow_sound (m (zeroRow 9) (by decide))
  have q10 := andRow_sound (m (andRow (bitL 1) (bitL 5) 10) (by decide))
  have q11 := andRow_sound (m (andRow (bitL 10) (nbitL 0) 11) (by decide))
  have q12 := andRow_sound (m (andRow (bitL 11) (nbitL 2) 12) (by decide))
  have q13 := andRow_sound (m (andRow (bitL 12) (nbitL 3) 13) (by decide))
  have q14 := andRow_sound (m (andRow (bitL 13) (nbitL 4) 14) (by decide))
  have q15 := andRow_sound (m (andRow (bitL 14) (nbitL 6) 15) (by decide))
  have q16 := andRow_sound (m (andRow (bitL 15) (nbitL 7) 16) (by decide))
  have z16 := zeroRow_sound (m (zeroRow 16) (by decide))
  have s17 := andRow_sound (m (andRow (bitL 2) (bitL 3) 17) (by decide))
  have s18 := andRow_sound (m (andRow (bitL 17) (bitL 4) 18) (by decide))
  have s19 := andRow_sound (m (andRow (bitL 18) (bitL 6) 19) (by decide))
  have s20 := andRow_sound (m (andRow (bitL 19) (nbitL 0) 20) (by decide))
  have s21 := andRow_sound (m (andRow (bitL 20) (nbitL 1) 21) (by decide))
  have s22 := andRow_sound (m (andRow (bitL 21) (nbitL 5) 22) (by decide))
  have s23 := andRow_sound (m (andRow (bitL 22) (nbitL 7) 23) (by decide))
  have z23 := zeroRow_sound (m (zeroRow 23) (by decide))
  simp only [bitL_eval, nbitL_eval] at c8 c9 q10 q11 q12 q13 q14 q15 q16 s17 s18 s19 s20 s21 s22 s23
  rw [z9, ← c8] at c9
  rw [z16, ← q15, ← q14, ← q13, ← q12, ← q11, ← q10] at q16
  rw [z23, ← s22, ← s21, ← s20, ← s19, ← s18, ← s17] at s23
  unfold jsonStringByte
  revert c9 q16 s23
  rcases b0 with h0 | h0 <;> rcases b1 with h1 | h1 <;> rcases b2 with h2 | h2 <;>
    rcases b3 with h3 | h3 <;> rcases b4 with h4 | h4 <;> rcases b5 with h5 | h5 <;>
    rcases b6 with h6 | h6 <;> rcases b7 with h7 | h7 <;>
    rw [h0, h1, h2, h3, h4, h5, h6, h7] <;> decide

/-- No satisfying hidden byte is a quote or a backslash. -/
theorem tooth_hidden_byte_cannot_close_or_escape (w : Nat → BitVec 64)
    (hsat : jsonStringByteProg.Sat w) :
    jsonStringByte w ≠ 0x22#64 ∧ jsonStringByte w ≠ 0x5c#64 := by
  have h := jsonStringByte_sound w hsat
  constructor
  · intro heq
    rw [heq] at h
    exact h.2.2.1 (by decide)
  · intro heq
    rw [heq] at h
    exact h.2.2.2 (by decide)

/-- Emit `json_string_byte.wprog` into the directory named by the sole argument. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [outDir] =>
    let dir : System.FilePath := outDir
    IO.FS.createDirAll dir
    let path := dir / "json_string_byte.wprog"
    let bytes := encodeCsrWprg jsonStringByteProg
    IO.FS.writeBinFile path bytes
    IO.println s!"WPRG {path} (words=24, rows=27, bytes={bytes.size})"
    return 0
  | _ =>
    IO.eprintln "usage: lean --run JsonStringByteEmit.lean OUT_DIR"
    return 2

end PanZk.ZkTls.JsonStringByteEmit

/--
info: 'PanZk.ZkTls.JsonStringByteEmit.jsonStringByte_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.ZkTls.JsonStringByteEmit.jsonStringByte_sound
