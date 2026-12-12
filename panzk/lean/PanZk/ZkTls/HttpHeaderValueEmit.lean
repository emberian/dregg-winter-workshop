import PanZk.ZkTls.ChaChaPolyEmit
import Std.Tactic.BVDecide

/-! # `PanZk.ZkTls.HttpHeaderValueEmit` — hidden HTTP credential bytes cannot hide framing

This Lean-authored gadget proves that each unrevealed request-header value byte is printable ASCII
`0x20..=0x7e`. Eight Boolean witnesses represent the byte. Bit 7 is zero, bits 5 and 6 are not both
zero (ruling out control bytes), and bits 0 through 6 are not all one (ruling out DEL). In particular,
neither CR (`0x0d`) nor LF (`0x0a`) can occur in a redacted value span, so hidden credentials cannot
conceal a header boundary or a second HTTP request. The emitted artifact is canonical CSR `WPRG` v1.
-/

namespace PanZk.ZkTls.HttpHeaderValueEmit

open PanZk.Zkvm.WordCompile
open PanZk.ZkTls.ChaChaPolyEmit

set_option autoImplicit false
set_option maxRecDepth 65536

private def boolRow (i : Nat) : WordAndRow :=
  ⟨WordLin.word i, WordLin.const (~~~1#64), WordLin.zero⟩

private def andRow (a b c : Nat) : WordAndRow :=
  ⟨WordLin.word a, WordLin.word b, WordLin.word c⟩

private def zeroRow (x : WordLin) : WordAndRow := WordAndRow.linearZero x

/-- Words 0–7 are the byte's bits, words 8–9 are the bits-5-or-6 witnesses, and words 10–15 are
an AND chain over bits 0–6. The 18 rows pin bit 7 to zero, bits 5 OR 6 to one, and the final AND to
zero. -/
def http11HeaderValueByteRows : List WordAndRow :=
  [ boolRow 0, boolRow 1, boolRow 2, boolRow 3, boolRow 4, boolRow 5, boolRow 6,
    zeroRow (WordLin.word 7),
    andRow 5 6 8,
    zeroRow ((((WordLin.word 5).xorC (WordLin.word 6)).xorC (WordLin.word 8)).xorC (WordLin.word 9)),
    zeroRow ((WordLin.word 9).xorC (WordLin.const 1#64)),
    andRow 0 1 10, andRow 10 2 11, andRow 11 3 12,
    andRow 12 4 13, andRow 13 5 14, andRow 14 6 15,
    zeroRow (WordLin.word 15) ]

/-- The 16-word, 18-row printable-ASCII byte gadget. -/
def http11HeaderValueByteProg : WordProg := ⟨16, http11HeaderValueByteRows⟩

/-- The byte assembled from the gadget's eight Boolean witnesses. -/
def http11HeaderValueByte (w : Nat → BitVec 64) : BitVec 64 :=
  w 0 ^^^ (w 1 <<< 1) ^^^ (w 2 <<< 2) ^^^ (w 3 <<< 3) ^^^
    (w 4 <<< 4) ^^^ (w 5 <<< 5) ^^^ (w 6 <<< 6) ^^^ (w 7 <<< 7)

/-- Soundness: a satisfying assignment assembles to one printable ASCII byte. -/
theorem http11HeaderValueByte_sound (w : Nat → BitVec 64)
    (hsat : http11HeaderValueByteProg.Sat w) :
    32#64 ≤ http11HeaderValueByte w ∧ http11HeaderValueByte w ≤ 126#64 := by
  simp [http11HeaderValueByteProg, http11HeaderValueByteRows, WordProg.Sat,
    boolRow, andRow, zeroRow, WordAndRow.Sat, WordAndRow.linearZero,
    WordLin.eval_xorC, WordLin.eval_zero, WordLin.eval_const, WordLin.eval_word] at hsat
  unfold http11HeaderValueByte
  generalize w 0 = b0 at *
  generalize w 1 = b1 at *
  generalize w 2 = b2 at *
  generalize w 3 = b3 at *
  generalize w 4 = b4 at *
  generalize w 5 = b5 at *
  generalize w 6 = b6 at *
  generalize w 7 = b7 at *
  generalize w 8 = b8 at *
  generalize w 9 = b9 at *
  generalize w 10 = b10 at *
  generalize w 11 = b11 at *
  generalize w 12 = b12 at *
  generalize w 13 = b13 at *
  generalize w 14 = b14 at *
  generalize w 15 = b15 at *
  bv_decide

/-- Negative teeth: no satisfying hidden byte is CR or LF (nor any other control byte). -/
theorem tooth_hidden_byte_is_not_crlf (w : Nat → BitVec 64)
    (hsat : http11HeaderValueByteProg.Sat w) :
    http11HeaderValueByte w ≠ 10#64 ∧ http11HeaderValueByte w ≠ 13#64 := by
  have h := http11HeaderValueByte_sound w hsat
  bv_decide

theorem http11HeaderValueByte_shape :
    http11HeaderValueByteProg.wordCount = 16 ∧ http11HeaderValueByteProg.rows.length = 18 := by
  decide

theorem http11HeaderValueByte_wf : http11HeaderValueByteProg.wfB = true := by decide

/-- Emit `http11_header_value_byte.wprog` into the directory named by the sole argument. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [outDir] =>
    let dir : System.FilePath := outDir
    IO.FS.createDirAll dir
    let path := dir / "http11_header_value_byte.wprog"
    let bytes := encodeCsrWprg http11HeaderValueByteProg
    IO.FS.writeBinFile path bytes
    IO.println s!"WPRG {path} (words=16, rows=18, bytes={bytes.size})"
    return 0
  | _ =>
    IO.eprintln "usage: lean --run HttpHeaderValueEmit.lean OUT_DIR"
    return 2

end PanZk.ZkTls.HttpHeaderValueEmit

def main (args : List String) : IO UInt32 :=
  PanZk.ZkTls.HttpHeaderValueEmit.main args
