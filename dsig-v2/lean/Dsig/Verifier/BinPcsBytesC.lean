/-! # The parser of a `BinPcs` opening's bytes, as scalar code

`Dsig.Spine.BinPcsVerify.decodeProof` (`BinPcsProof::from_bytes` of `crates/dsig-binfield/src/pcs.rs`)
written so that `lean -c` turns it into C that needs no Lean runtime, in the form of
`Dsig.Verifier.BinPcsC`: every value is a `UInt64`, every loop a direct recursion, every effect goes
through a token. `dsig-binfield` compiles this module with `lean-c-link` (its `build.rs`) and supplies
the four operations (`bpb_*`, `src/lean_bytes.rs`). `Dsig.Verifier.BinPcsBytesCSound` proves that
`parse` accepts exactly the bytes `decodeProof` decodes and that the readers here
(`pwordAt`, `valAt`, `baseAt`, `rootAt`, `sibAt`) name the places of the decoded proof's words, field
elements and digests.

The module imports nothing beyond the prelude (`lean-c-link` compiles it on its own).

## The bytes

An opening is whole little-endian words: a count one word, a `GF(2^64)` symbol one, a `GF(2^320)`
element five, a digest `dw` (`4`, `5` or `6`: `32`, `40` or `48` bytes). In order: the claims' lanes (`320`
words each), the sum-check's rounds (`10` each), the fold terms (`10` each), the inner roots, the final
coefficients, the openings (each its base symbols, extension symbols and siblings), the nonce, the
canopies (each a list of digests that is not empty). Every list is its count, then its items. A
count is refused above its protocol limit or when its items do not fit in the words left, before
anything is multiplied by it, so no position wraps. Positions are word positions; `bad` is no
position, and every step from it gives `bad`.

## The table

`parse` writes the place of each list's count: slot `1` the sum-check's, `2` the fold terms', `3` the
roots', `4` the final coefficients', `5` the openings', `6` the nonce's place, `7` the digests' words, and
for opening `s < 64` slots `8 + 3 s`, `9 + 3 s`, `10 + 3 s` its base symbols', extension symbols' and
siblings'. Slot `0` is `1` when the bytes are a proof and `0` when they are not; the other slots
mean nothing then. The lanes' count is word `0`. No slot is past `199`.
-/

namespace Dsig.Verifier.BinPcsBytesC

set_option autoImplicit false

@[extern "bpb_len", never_extract] opaque cLen : UInt64 → UInt64
@[extern "bpb_word", never_extract] opaque cWord : UInt64 → UInt64 → UInt64
@[extern "bpb_out", never_extract] opaque cOut : UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "bpb_tab", never_extract] opaque cTab : UInt64 → UInt64 → UInt64 → UInt64

/-- The operations the code is written over, on tokens `T`: `len` the number of bytes, `word w` the
little-endian word of bytes `8 w .. 8 w + 8` (read as zero past the end), `out t s v` writes `v` to
slot `s` of the table, `tab t s` reads slot `s`. -/
class Ops (T : Type) where
  len : UInt64
  word : UInt64 → UInt64
  out : T → UInt64 → UInt64 → T
  tab : T → UInt64 → UInt64

/-- A token of the evaluation whose state the caller passes as `cx`. -/
def Tk (_ : UInt64) : Type := UInt64

instance instTk (cx : UInt64) : Ops (Tk cx) := ⟨cLen cx, cWord cx, cOut cx, cTab cx⟩

theorem sub_one_lt {n : UInt64} (h : ¬ n = 0) : (n - 1).toNat < n.toNat := by
  have h0 : n.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.1 (by simpa using e))
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]
  simp; omega

/-- No position. -/
@[inline] def bad : UInt64 := 0xffffffffffffffff

section ops

variable (T : Type) [Ops T]

/-- The list whose count is word `w` has at most `lim` items, and they, of `n` words each, fit the words
left of `L`. -/
@[inline] def fits (L lim n w : UInt64) : Bool :=
  w < L && Ops.word T w ≤ lim && Ops.word T w ≤ (L - w - 1) / n

/-- The position after the list whose count is word `w`. -/
@[inline] def step (L lim n w : UInt64) : UInt64 :=
  if fits T L lim n w then w + 1 + Ops.word T w * n else bad

/-- The position after the count at `w` of a list whose items have lengths of their own, at least
`n` words. -/
@[inline] def enter (L lim n w : UInt64) : UInt64 := if fits T L lim n w then w + 1 else bad

/-- That count, zero when it is refused. -/
@[inline] def count (L lim n w : UInt64) : UInt64 := if fits T L lim n w then Ops.word T w else 0

/-- The position after `n` canopies from `w`. -/
def canopies (L dw n w : UInt64) : UInt64 :=
  if h : n = 0 then w
  else canopies L dw (n - 1) (if Ops.word T w = 0 then bad else step T L 0x100000 dw w)
termination_by n.toNat
decreasing_by exact sub_one_lt h

variable {T}

/-- Write the places of `n` openings from `w`, the first being opening `s`, then the position after
them to slot `6`. -/
def openings (L dw n s w : UInt64) (t : T) : T :=
  if h : n = 0 then Ops.out t 6 w
  else
    let x := step T L 0x100000 1 w
    let y := step T L 0x100000 5 x
    openings L dw (n - 1) (s + 1) (step T L 0x100000 dw y)
      (Ops.out (Ops.out (Ops.out t (8 + 3 * s) w) (9 + 3 * s) x) (10 + 3 * s) y)
termination_by n.toNat
decreasing_by exact sub_one_lt h

/-- Parse the bytes as an opening whose digests are `dw` words: the module's table. -/
def parse (dw : UInt64) (t : T) : T :=
  let L := Ops.len T / 8
  let s := step T L 1024 320 0
  let f := step T L 64 10 s
  let r := step T L 64 10 f
  let c := step T L 64 dw r
  let o := step T L 4097 5 c
  let t := openings L dw (count T L 64 3 o) 0 (enter T L 64 3 o)
    (Ops.out (Ops.out (Ops.out (Ops.out (Ops.out (Ops.out t 1 s) 2 f) 3 r) 4 c) 5 o) 7 dw)
  let q := if Ops.tab t 6 < L then Ops.tab t 6 + 1 else bad
  let e := canopies T L dw (count T L 64 (1 + dw) q) (enter T L 64 (1 + dw) q)
  Ops.out t 0 (if Ops.len T % 8 = 0 then (if e = L then 1 else 0) else 0)

/-! ## The readers, on the table of accepted bytes -/

/-- The count of the list slot `s` places. -/
@[inline] def cnt (t : T) (s : UInt64) : UInt64 := Ops.word T (Ops.tab t s)

/-- The place of word `i n + j` of the items of the list slot `s` places, item `i` there. -/
@[inline] def item (t : T) (s n i j : UInt64) : UInt64 :=
  if i < cnt t s then Ops.tab t s + 1 + n * i + j else bad

/-- The place of base symbol `i` of opening `s`, `bad` past them. -/
@[inline] def baseAt (t : T) (s i : UInt64) : UInt64 := if s < cnt t 5 then item t (8 + 3 * s) 1 i 0 else bad

/-- The place of inner root `i`, `bad` past them. -/
@[inline] def rootAt (t : T) (i : UInt64) : UInt64 := item t 3 (Ops.tab t 7) i 0

/-- The place of sibling `j` of opening `s`, `bad` past them. -/
@[inline] def sibAt (t : T) (s j : UInt64) : UInt64 :=
  if s < cnt t 5 then item t (10 + 3 * s) (Ops.tab t 7) j 0 else bad

/-- The place of `BinPcsC`'s `pext k i`: of a base symbol, one word, at `k = 4`, of an element, five
words, at any other kind; `bad` past what the proof holds. -/
@[inline] def valAt (t : T) (k i : UInt64) : UInt64 :=
  if k = 0 then (if i / 64 < Ops.word T 0 then 1 + 5 * i else bad)
  else if k = 1 then item t 1 10 (i / 2) (5 * (i % 2))
  else if k = 2 then item t 2 10 (i / 2) (5 * (i % 2))
  else if k = 3 then item t 4 5 i 0
  else if k = 4 then baseAt t 0 i
  else if k - 4 < cnt t 5 then item t (9 + 3 * (k - 4)) 5 i 0 else bad

/-- `BinPcsC`'s `pword k i`. -/
@[inline] def pwordAt (t : T) (k i : UInt64) : UInt64 :=
  if k = 0 then
    if i = 0 then Ops.word T 0
    else if i ≤ 5 then cnt t i
    else if i = 6 then Ops.word T (Ops.tab t 6 + 1)
    else 0
  else if k = 1 then cnt t 6
  else if k = 2 then
    if i % 8 < Ops.tab t 7 then
      let p := item t 3 (Ops.tab t 7) (i / 8) (i % 8)
      if p = bad then 0 else Ops.word T p
    else 0
  else if i < cnt t 5 then
    if k = 3 then cnt t (10 + 3 * i)
    else if k = 4 then cnt t (8 + 3 * i)
    else if k = 5 then cnt t (9 + 3 * i)
    else 0
  else 0

end ops

@[export bpb_parse] def parseE (cx dw t : UInt64) : UInt64 := parse (T := Tk cx) dw t
@[export bpb_pword_at] def pwordAtE (cx t k i : UInt64) : UInt64 := pwordAt (T := Tk cx) t k i
@[export bpb_val_at] def valAtE (cx t k i : UInt64) : UInt64 := valAt (T := Tk cx) t k i
@[export bpb_base_at] def baseAtE (cx t s i : UInt64) : UInt64 := baseAt (T := Tk cx) t s i
@[export bpb_root_at] def rootAtE (cx t i : UInt64) : UInt64 := rootAt (T := Tk cx) t i
@[export bpb_sib_at] def sibAtE (cx t s j : UInt64) : UInt64 := sibAt (T := Tk cx) t s j

end Dsig.Verifier.BinPcsBytesC
