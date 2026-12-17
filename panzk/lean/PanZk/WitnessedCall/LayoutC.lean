/-! # A call template's request layout, as scalar code

`PanZk.WitnessedCall.esc`, `requestPieces` (`RequestLayout`) and `Text.layoutBlocks`
(`RequestRegions`) written so that `lean -c` turns them into C that needs no Lean runtime: every
value is a `UInt64` or a `Bool`, every list is words the caller holds, every loop a tail call.
`dregg-toolcall` compiles this module with `lean-c-link` and supplies the two operations over a
per-call buffer whose address every call passes as `cx`: `tl_word cx i` is word `i` of the input
(zero past its end) and `tl_push cx t w` appends `w` to the output, whose length is the token `t`,
and returns the new length. A broker builds a live call's request, and a prover and a receiver its
layout blocks, from these exports; `PanZk.WitnessedCall.LayoutCSound` proves each export equal to
the Lean definition for every input.

The module imports nothing beyond the prelude. The operations are a type class specialised at
each use and `never_extract`, as in `Dsig.Verifier.WiringC`; the token threads every `push`, so
the compiled code appends in the order written.

## The exports

* `tl_esc cx t`: input `[len, b0, …]`; pushes `esc` of the bytes.
* `tl_pieces cx t`: input the encoded template (below); pushes the encoded pieces of
  `requestPieces method target host headers skel views bodyLens credLens`.
* `tl_layout cx t`: input encoded pieces; pushes the words of `layoutBlocks views ps`, block after
  block.

Each returns the token after its last push.

## The encoded template

A string is its length, then one byte a word. In order: `method`, `target`, `host`; the number of
headers, then each header: its name, then `0` and the shown value, or `1`, the credential's index
and its length (`credLens`); the number of skeleton pieces, then each: `0` and a literal string,
or `1`, the hole's index and its view: `0` and the shown value, `1` and the length of its run
(`bodyLens`), or `2`, that length and the four words of the commitment (`leWords4`).

## The encoded pieces

The number of pieces, then each: `[0, len, b0, …]` a literal, `[1, i, len, kind, c0, c1, c2, c3]`
the run of body hole `i` (`kindOf`, `commitOf`), `[2, i, len]` the run of credential `i`.
`tl_pieces` writes this form and `tl_layout` reads it.
-/

namespace PanZk.WitnessedCall.LayoutC

set_option autoImplicit false
set_option linter.unusedVariables false

@[extern "tl_word", never_extract] opaque cWord : UInt64 → UInt64 → UInt64
@[extern "tl_push", never_extract] opaque cPush : UInt64 → UInt64 → UInt64 → UInt64

/-- The operations the code is written over: the input's words and an output that only grows,
reached through tokens `T`. -/
class Ops (T : Type) where
  word : UInt64 → UInt64
  push : T → UInt64 → T

/-- An output token of the evaluation whose buffer the caller passes as `cx`: the output's
length. -/
def Tk (_ : UInt64) : Type := UInt64

instance instTk (cx : UInt64) : Ops (Tk cx) := ⟨cWord cx, cPush cx⟩

theorem sub_one_lt {n : UInt64} (h : ¬ n = 0) : (n - 1).toNat < n.toNat := by
  have h0 : n.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.1 (by simpa using e))
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]
  simp; omega

section ops

variable (T : Type) [Ops T]

/-- Word `p` of the input. -/
@[inline] def rd (p : UInt64) : UInt64 := Ops.word (T := T) p

variable {T}

@[inline] def push (t : T) (w : UInt64) : T := Ops.push t w

/-! ## Copying and escaping -/

/-- Push words `p .. p + n` of the input. -/
def copy (n p : UInt64) (t : T) : T :=
  if h : n = 0 then t else copy (n - 1) (p + 1) (push t (rd T p))
termination_by n.toNat
decreasing_by exact sub_one_lt h

/-- `hexDigit`. -/
@[inline] def hexD (n : UInt64) : UInt64 := if n < 10 then 48 + n else 87 + n

/-- Push `escByte b`. -/
def pushEscByte (t : T) (b : UInt64) : T :=
  if b = 34 then push (push t 92) 34
  else if b = 92 then push (push t 92) 92
  else if b = 8 then push (push t 92) 98
  else if b = 9 then push (push t 92) 116
  else if b = 10 then push (push t 92) 110
  else if b = 12 then push (push t 92) 102
  else if b = 13 then push (push t 92) 114
  else if b < 32 then
    push (push (push (push (push (push t 92) 117) 48) 48) (hexD (b / 16))) (hexD (b % 16))
  else push t b

/-- The length of `escByte b`. -/
@[inline] def escLenByte (b : UInt64) : UInt64 :=
  if b = 34 then 2 else if b = 92 then 2 else if b = 8 then 2 else if b = 9 then 2
  else if b = 10 then 2 else if b = 12 then 2 else if b = 13 then 2
  else if b < 32 then 6 else 1

/-- Push `esc` of words `p .. p + n`. -/
def pushEsc (n p : UInt64) (t : T) : T :=
  if h : n = 0 then t else pushEsc (n - 1) (p + 1) (pushEscByte t (rd T p))
termination_by n.toNat
decreasing_by exact sub_one_lt h

variable (T)

/-- `acc` plus the length of `esc` of words `p .. p + n`. -/
def escLen (n p acc : UInt64) : UInt64 :=
  if h : n = 0 then acc else escLen (n - 1) (p + 1) (acc + escLenByte (rd T p))
termination_by n.toNat
decreasing_by exact sub_one_lt h

variable {T}

/-! ## Constants and numbers -/

/-- Push `ascii " HTTP/1.1" ++ [13, 10] ++ ascii "Host" ++ ascii ": "`. -/
@[inline] def pushHttpHost (t : T) : T :=
  push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (push
    (push t 32) 72) 84) 84) 80) 47) 49) 46) 49) 13) 10) 72) 111) 115) 116) 58) 32

/-- Push `ascii "Content-Length" ++ ascii ": "`. -/
@[inline] def pushContentLength (t : T) : T :=
  push (push (push (push (push (push (push (push (push (push (push (push (push (push (push (push
    t 67) 111) 110) 116) 101) 110) 116) 45) 76) 101) 110) 103) 116) 104) 58) 32

/-- The number of decimal digits of `n`. -/
def decLen (n : UInt64) : UInt64 :=
  if h : n < 10 then 1 else decLen (n / 10) + 1
termination_by n.toNat
decreasing_by
  have : 10 ≤ n.toNat := by
    have := mt UInt64.lt_iff_toNat_lt.2 h; simp at this; omega
  rw [UInt64.toNat_div]; simp; omega

/-- Push the decimal digits of `n`, the most significant first (`decimal`). -/
def pushDec (n : UInt64) (t : T) : T :=
  if h : n < 10 then push t (48 + n) else push (pushDec (n / 10) t) (48 + n % 10)
termination_by n.toNat
decreasing_by
  have : 10 ≤ n.toNat := by
    have := mt UInt64.lt_iff_toNat_lt.2 h; simp at this; omega
  rw [UInt64.toNat_div]; simp; omega

/-! ## The pieces of a request (`requestPieces`) -/

variable (T)

/-- The position after the header at `p`. -/
@[inline] def hdrNext (p : UInt64) : UInt64 :=
  let q := p + 1 + rd T p
  if rd T q = 0 then q + 2 + rd T (q + 1) else q + 3

/-- The position after `n` headers from `p`. -/
def hdrEnd (n p : UInt64) : UInt64 :=
  if h : n = 0 then p else hdrEnd (n - 1) (hdrNext T p)
termination_by n.toNat
decreasing_by exact sub_one_lt h

/-- `acc` plus the number of pieces of `n` headers from `p`: one for a shown value, three
around a credential. -/
def hdrCount (n p acc : UInt64) : UInt64 :=
  if h : n = 0 then acc
  else hdrCount (n - 1) (hdrNext T p) (acc + if rd T (p + 1 + rd T p) = 0 then 1 else 3)
termination_by n.toNat
decreasing_by exact sub_one_lt h

/-- The position after the skeleton piece at `p`. -/
@[inline] def skelNext (p : UInt64) : UInt64 :=
  if rd T p = 0 then p + 2 + rd T (p + 1)
  else if rd T (p + 2) = 0 then p + 4 + rd T (p + 3)
  else if rd T (p + 2) = 1 then p + 4
  else p + 8

/-- The length of the skeleton piece at `p` in the body: a literal's bytes, a shown hole's
escaped value, a run's length. -/
@[inline] def skelLen (p : UInt64) : UInt64 :=
  if rd T p = 0 then rd T (p + 1)
  else if rd T (p + 2) = 0 then escLen T (rd T (p + 3)) (p + 4) 0
  else rd T (p + 3)

/-- `acc` plus the body length of `n` skeleton pieces from `p`. -/
def bodyLen (n p acc : UInt64) : UInt64 :=
  if h : n = 0 then acc else bodyLen (n - 1) (skelNext T p) (acc + skelLen T p)
termination_by n.toNat
decreasing_by exact sub_one_lt h

variable {T}

/-- Push the pieces of `n` headers from `p` (`headerPieces`). -/
def pushHeaders (n p : UInt64) (t : T) : T :=
  if h : n = 0 then t
  else
    let nl := rd T p
    let q := p + 1 + nl
    let t :=
      if rd T q = 0 then
        let vl := rd T (q + 1)
        let t := push (push t 0) (nl + 2 + vl + 2)
        let t := push (push (copy nl (p + 1) t) 58) 32
        push (push (copy vl (q + 2) t) 13) 10
      else
        let t := push (push t 0) (nl + 2)
        let t := push (push (copy nl (p + 1) t) 58) 32
        let t := push (push (push t 2) (rd T (q + 1))) (rd T (q + 2))
        push (push (push (push t 0) 2) 13) 10
    pushHeaders (n - 1) (hdrNext T p) t
termination_by n.toNat
decreasing_by exact sub_one_lt h

/-- Push the pieces of `n` skeleton pieces from `p` (`bodyPieces`). -/
def pushSkel (n p : UInt64) (t : T) : T :=
  if h : n = 0 then t
  else
    let t :=
      if rd T p = 0 then copy (rd T (p + 1)) (p + 2) (push (push t 0) (rd T (p + 1)))
      else if rd T (p + 2) = 0 then
        pushEsc (rd T (p + 3)) (p + 4) (push (push t 0) (escLen T (rd T (p + 3)) (p + 4) 0))
      else
        let t := push (push (push (push t 1) (rd T (p + 1))) (rd T (p + 3)))
          (if rd T (p + 2) = 1 then 0 else 1)
        if rd T (p + 2) = 1 then push (push (push (push t 0) 0) 0) 0
        else push (push (push (push t (rd T (p + 4))) (rd T (p + 5))) (rd T (p + 6))) (rd T (p + 7))
    pushSkel (n - 1) (skelNext T p) t
termination_by n.toNat
decreasing_by exact sub_one_lt h

/-- Push the encoded pieces of the encoded template. -/
def pieces (t : T) : T :=
  let pT := 1 + rd T 0
  let pH := pT + 1 + rd T pT
  let pHd := pH + 1 + rd T pH
  let nh := rd T pHd
  let pS := hdrEnd T nh (pHd + 1)
  let ns := rd T pS
  let L := bodyLen T ns (pS + 1) 0
  let t := push t (1 + hdrCount T nh (pHd + 1) 0 + 1 + ns)
  let t := push (push t 0) (rd T 0 + 1 + rd T pT + 17 + rd T pH + 2)
  let t := push (copy (rd T 0) 1 t) 32
  let t := pushHttpHost (copy (rd T pT) (pT + 1) t)
  let t := push (push (copy (rd T pH) (pH + 1) t) 13) 10
  let t := pushHeaders nh (pHd + 1) t
  let t := pushContentLength (push (push t 0) (16 + decLen L + 4))
  let t := push (push (push (push (pushDec L t) 13) 10) 13) 10
  pushSkel ns (pS + 1) t

/-! ## The layout of encoded pieces (`layoutBlocks`) -/

variable (T)

/-- The length of the piece at `p`. -/
@[inline] def recLen (p : UInt64) : UInt64 := if rd T p = 0 then rd T (p + 1) else rd T (p + 2)

/-- The position after the piece at `p`. -/
@[inline] def recNext (p : UInt64) : UInt64 :=
  if rd T p = 0 then p + 2 + rd T (p + 1) else if rd T p = 1 then p + 8 else p + 3

/-- `acc` plus the lengths of `n` pieces from `p` (`piecesLen`). -/
def totLen (n p acc : UInt64) : UInt64 :=
  if h : n = 0 then acc else totLen (n - 1) (recNext T p) (acc + recLen T p)
termination_by n.toNat
decreasing_by exact sub_one_lt h

/-- `acc` plus the number of runs among `n` pieces from `p`. -/
def runCount (n p acc : UInt64) : UInt64 :=
  if h : n = 0 then acc else runCount (n - 1) (recNext T p) (if rd T p = 0 then acc else acc + 1)
termination_by n.toNat
decreasing_by exact sub_one_lt h

/-- Whether a literal piece of `n` pieces from `p`, the first at position `o`, holds position
`x`. -/
def litIs (x n p o : UInt64) : Bool :=
  if h : n = 0 then false
  else if rd T p = 0 && o ≤ x && x < o + rd T (p + 1) then true
  else litIs x (n - 1) (recNext T p) (o + recLen T p)
termination_by n.toNat
decreasing_by exact sub_one_lt h

/-- The byte of the literal piece that holds position `x`, zero when none does. -/
def litByte (x n p o : UInt64) : UInt64 :=
  if h : n = 0 then 0
  else if rd T p = 0 && o ≤ x && x < o + rd T (p + 1) then rd T (p + 2 + (x - o))
  else litByte x (n - 1) (recNext T p) (o + recLen T p)
termination_by n.toNat
decreasing_by exact sub_one_lt h

/-- Byte `j` of cell `c` (`litRow`'s `e`). -/
@[inline] def cellByte (n c j : UInt64) : UInt64 := litByte T (16 * c + j) n 1 0

/-- Bit `j` of cell `c`'s mask. -/
@[inline] def cellBit (n c j : UInt64) : UInt64 := if litIs T (16 * c + j) n 1 0 then 1 else 0

/-- Bytes `b .. b + 8` of cell `c`, little-endian (`packW`). -/
@[inline] def cellWord (n c b : UInt64) : UInt64 :=
  cellByte T n c b + 256 * (cellByte T n c (b + 1) + 256 * (cellByte T n c (b + 2) +
    256 * (cellByte T n c (b + 3) + 256 * (cellByte T n c (b + 4) + 256 * (cellByte T n c (b + 5) +
    256 * (cellByte T n c (b + 6) + 256 * cellByte T n c (b + 7)))))))

/-- The literal mask of cell `c` (`bitsOf`). -/
@[inline] def cellMask (n c : UInt64) : UInt64 :=
  cellBit T n c 0 + 2 * (cellBit T n c 1 + 2 * (cellBit T n c 2 + 2 * (cellBit T n c 3 +
    2 * (cellBit T n c 4 + 2 * (cellBit T n c 5 + 2 * (cellBit T n c 6 + 2 * (cellBit T n c 7 +
    2 * (cellBit T n c 8 + 2 * (cellBit T n c 9 + 2 * (cellBit T n c 10 + 2 * (cellBit T n c 11 +
    2 * (cellBit T n c 12 + 2 * (cellBit T n c 13 + 2 * (cellBit T n c 14 +
    2 * cellBit T n c 15))))))))))))))

/-- `acc` plus the number of cells `c .. c + k` with a literal byte. -/
def rowCount (n k c acc : UInt64) : UInt64 :=
  if h : k = 0 then acc else rowCount n (k - 1) (c + 1) (if cellMask T n c = 0 then acc else acc + 1)
termination_by k.toNat
decreasing_by exact sub_one_lt h

variable {T}

/-- Push the literal row of each of the cells `c .. c + k` with a literal byte (`litRow`). -/
def pushRows (n k c : UInt64) (t : T) : T :=
  if h : k = 0 then t
  else
    let m := cellMask T n c
    let t := if m = 0 then t
      else push (push (push (push t c) (cellWord T n c 0)) (cellWord T n c 8)) m
    pushRows n (k - 1) (c + 1) t
termination_by k.toNat
decreasing_by exact sub_one_lt h

/-- Push the two blocks of each run among `n` pieces from `p`, the first at position `o`
(`runPairs`). -/
def pushRuns (n p o : UInt64) (t : T) : T :=
  if h : n = 0 then t
  else
    let t :=
      if rd T p = 0 then t
      else if rd T p = 1 then
        let t := push (push (push (push t o) (rd T (p + 2))) 0) (rd T (p + 3))
        push (push (push (push t (rd T (p + 4))) (rd T (p + 5))) (rd T (p + 6))) (rd T (p + 7))
      else push (push (push (push (push (push (push (push t o) (rd T (p + 2))) 14) 0) 0) 0) 0) 0
    pushRuns (n - 1) (recNext T p) (o + recLen T p) t
termination_by n.toNat
decreasing_by exact sub_one_lt h

/-- `layoutTag`, the little-endian word of `wc/req/1`. -/
def tag : UInt64 := 0x312f7165722f6377

/-- Push the layout blocks of the encoded pieces. -/
def layout (t : T) : T :=
  let n := rd T 0
  let N := totLen T n 1 0
  let k := (N + 15) / 16
  let t := push (push (push (push t tag) N) (rowCount T n k 0 0)) (runCount T n 1 0)
  pushRuns n 1 0 (pushRows n k 0 t)

end ops

/-! ## Exports -/

/-- `esc` of the input string, after the token `t`. -/
@[export tl_esc] def escC (cx t : UInt64) : UInt64 := pushEsc (T := Tk cx) (rd (Tk cx) 0) 1 t

/-- The encoded pieces of the input template, after the token `t`. -/
@[export tl_pieces] def piecesC (cx t : UInt64) : UInt64 := pieces (T := Tk cx) t

/-- The layout blocks of the input pieces, after the token `t`. -/
@[export tl_layout] def layoutC (cx t : UInt64) : UInt64 := layout (T := Tk cx) t

end PanZk.WitnessedCall.LayoutC
