/-! # The wiring verifier's strided sums, as scalar code

The sums of `Dsig.Verifier.WiringSums` written so that `lean -c` turns them
into C that needs no Lean runtime: every value is a `UInt64`, every loop a
tail call, field elements are handles that the operations of `Ops` combine,
and the rows of the carry automaton live in a scratch list that only grows.
`dsig-slab` compiles this module with `lean-c-link` and supplies the
operations (`sw_mul`, ..., `sw_get`); `Dsig.Verifier.WiringCSound` proves each
kernel equal to its sum at the model instance, whose operations are the
field's own.

The module imports nothing beyond the prelude (`lean-c-link` compiles it on
its own). Operations are a type class specialised at each use and are
`never_extract`, as in `Dsig.Sheetpan.KeyWeightC`.

## The operations

* `mul`, `add`, `zero`, `one`: the field.
* `addEqMul a h b n i`: `a + h · eq b n i`, one value where `a ⊞ h ⊠ eq b n i` makes three
  (an implementation returns `a` without reading `eq` when `h` is zero, and reads `eq`'s high
  coordinates first).
* `isZero h`: true only if `h` is zero (it may answer false for a zero). A
  kernel skips a product whose first factor it says is zero (`mulz`): at a
  block's point the selector coordinates are 0 or 1, so the factors of most
  positions outside the block are exactly zero.
* `coord i`: coordinate `i` of the point. The caller lays the point out (for
  wiring: the constraint point `r`, then the table point `ρ`); a kernel is
  given the first coordinate of each vector it reads.
* `eq b n i`: `eq(coordinates b .. b + n, i)`, which reads the low `n` bits of
  `i`. An implementation serves it from tables.
* `word i`: word `i` of the encoded statement.
* `push t h`, `get t i`, `len t`: the scratch list. `push` appends `h` and
  returns the list's new token; `get t i` is entry `i`, for `i` below `len t`.
  In the compiled code a token is the list's length, so `len` is the
  identity. The list is never shortened or overwritten: an entry read through
  any token is the entry that was pushed there. An implementation refuses a
  `push` whose token is not the current length and a `get` at or past its
  token (it marks the evaluation as failed), so an evaluation that was not
  marked computed what this module means as pure functions.

## Conventions

A kernel takes a token and returns one; its result is the last entry
(`top`). `strideSum`, `bitRun` and `stridedSide` take vectors as a first
coordinate and a length.

## The automaton

`run` reads `K` bits of an instance index `k` (weights `z`) against the low
`K` bits of `base + k s` (weights `w`). A row holds, per comparison class and
carry `c < s + 2`, the sum over the instance prefixes with that carry: the
class `true` holds the prefixes at or past the count's prefix, `false` those
below it. Cell `nc` of the next row is pulled from the cells `2 nc + e - bb -
u s` of the current row, `u` the instance bit, `e` the position bit and `bb`
the base bit (`next`). `Dsig.Compiler.UniformRowBlockSound.affineRun` is the
same automaton as a function; `Dsig.Verifier.WiringCSound.run_cells` relates
the two.
-/

namespace Dsig.Verifier.WiringC

set_option autoImplicit false

@[extern "sw_mul", never_extract] opaque cMul : UInt64 → UInt64 → UInt64 → UInt64
@[extern "sw_add", never_extract] opaque cAdd : UInt64 → UInt64 → UInt64 → UInt64
@[extern "sw_zero", never_extract] opaque cZero : UInt64 → UInt64
@[extern "sw_one", never_extract] opaque cOne : UInt64 → UInt64
@[extern "sw_coord", never_extract] opaque cCoord : UInt64 → UInt64 → UInt64
@[extern "sw_eq", never_extract] opaque cEq : UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "sw_word", never_extract] opaque cWord : UInt64 → UInt64 → UInt64
@[extern "sw_push", never_extract] opaque cPush : UInt64 → UInt64 → UInt64 → UInt64
@[extern "sw_get", never_extract] opaque cGet : UInt64 → UInt64 → UInt64 → UInt64
@[extern "sw_is_zero", never_extract] opaque cIsZero : UInt64 → UInt64 → Bool
@[extern "sw_add_eq_mul", never_extract]
opaque cAddEqMul : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "sw_recv", never_extract] opaque cRecv : UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "sw_draw", never_extract] opaque cDraw : UInt64 → UInt64 → UInt64
@[extern "sw_assert_zero", never_extract] opaque cAssertZero : UInt64 → UInt64 → UInt64 → UInt64

/-- The operations the kernels are written over: handles `H`, scratch tokens `T`. -/
class Ops (H : Type) (T : outParam Type) where
  mul : H → H → H
  add : H → H → H
  zero : H
  one : H
  coord : UInt64 → H
  eq : UInt64 → UInt64 → UInt64 → H
  word : UInt64 → UInt64
  push : T → H → T
  get : T → UInt64 → H
  len : T → UInt64
  isZero : H → Bool
  addEqMul : H → H → UInt64 → UInt64 → UInt64 → H

/-- A handle of the evaluation whose state the caller passes as `cx`. -/
def Hd (_ : UInt64) : Type := UInt64

/-- A scratch token of that evaluation: the scratch list's length. -/
def Tk (_ : UInt64) : Type := UInt64

instance instHd (cx : UInt64) : Ops (Hd cx) (Tk cx) :=
  ⟨cMul cx, cAdd cx, cZero cx, cOne cx, cCoord cx, cEq cx, cWord cx, cPush cx, cGet cx, fun t => t,
    cIsZero cx, cAddEqMul cx⟩

/-- The receiver's operations on the transcript, beside the evaluator's (`ClaimBatchC.RecvOps`'s
members of the same names and meanings): `recv t tag k` absorbs the next `k` values the prover sent
as the message `tag` and pushes them; `draw t` draws the next challenge, pushes it and appends it
to the point; `assertZero t h` marks the evaluation failed unless `h` is zero, the token
unchanged. -/
class RecvOps (H : Type) (T : outParam Type) extends Ops H T where
  recv : T → UInt64 → UInt64 → T
  draw : T → T
  assertZero : T → H → T

instance instRecv (cx : UInt64) : RecvOps (Hd cx) (Tk cx) :=
  { instHd cx with recv := cRecv cx, draw := cDraw cx, assertZero := cAssertZero cx }

theorem sub_succ_lt {i n : UInt64} (h : i < n) : (n - (i + 1)).toNat < (n - i).toNat := by
  have h' : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.1 h
  have hn : n.toNat < 2 ^ 64 := n.toNat_lt
  have hi : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add]; simp; omega
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)),
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), hi]
  omega

/-- `f (… (f acc i) …) (n - 1)`. -/
@[specialize] def loop {α : Type} (n : UInt64) (f : α → UInt64 → α) (i : UInt64) (acc : α) : α :=
  if h : i < n then loop n f (i + 1) (f acc i) else acc
termination_by (n - i).toNat
decreasing_by exact sub_succ_lt h

/-- Bit `u` of `x`. -/
@[inline] def bit (x u : UInt64) : Bool := u < 64 && (x >>> u) &&& 1 == 1

/-- `2 ^ l` for `l < 64`. -/
@[inline] def pow2 (l : UInt64) : UInt64 := 1 <<< l

/-- The low `l` bits of `x`, for `l < 64`. -/
@[inline] def low (x l : UInt64) : UInt64 := x &&& (pow2 l - 1)

@[inline] def b2u (b : Bool) : UInt64 := if b then 1 else 0

section ops

variable {H T : Type} [Ops H T]

local infixl:65 " ⊞ " => Ops.add
local infixl:70 " ⊠ " => Ops.mul

@[inline] def zero : H := Ops.zero
@[inline] def one : H := Ops.one

/-- `a ⊠ b`, skipping the product, and `b`, when `a` is zero. -/
@[inline] def mulz (a b : H) : H := if Ops.isZero a then zero else a ⊠ b

/-- The last entry of the scratch list: a kernel's result. -/
@[inline] def top (t : T) : H := Ops.get t (Ops.len (H := H) t - 1)

/-- `x` for a set bit, `1 + x` for a clear one. -/
@[inline] def eqBit (x : H) (b : Bool) : H := if b then x else one ⊞ x

/-- `Σ_{i < n} f i`. -/
@[inline] def sum (n : UInt64) (f : UInt64 → H) : H := loop n (fun acc i => acc ⊞ f i) 0 zero

/-- `Σ_{k < n} g k · eq(bV .. bV + kV, k)`. -/
@[inline] def sumEq (n bV kV : UInt64) (g : UInt64 → H) : H :=
  loop n (fun acc k => Ops.addEqMul acc (g k) bV kV k) 0 zero

/-! ## The automaton -/

/-- Cell `c` of class `cmp` in the row of `2 L` entries at `row`. -/
@[inline] def cell (t : T) (row L : UInt64) (cmp : Bool) (c : UInt64) : H :=
  Ops.get t (if cmp then row + c else row + L + c)

/-- The cells of carry `c` that reach class `ncmp` when the instance bit is `u`
and the count's bit is `cb`: the same class when the bits agree, both classes
when they differ and `ncmp` is the instance bit, none otherwise. -/
@[inline] def src (t : T) (row L : UInt64) (cb u ncmp : Bool) (c : UInt64) : H :=
  if u == cb then cell t row L ncmp c
  else if ncmp == u then cell t row L true c ⊞ cell t row L false c
  else zero

/-- The term of instance bit `u` and position bit `e` in cell `nc` of the next
row: `p` times the cells of carry `2 nc + e - bb - u s`, when that is a carry
of the row. -/
@[inline] def term (t : T) (row L s : UInt64) (bb cb ncmp : Bool) (nc : UInt64) (u e : Bool) (p : H) : H :=
  let tt := 2 * nc + b2u e
  let m := b2u bb + (if u then s else 0)
  if m ≤ tt && tt - m < L then mulz p (src t row L cb u ncmp (tt - m)) else zero

/-- Cell `nc` of class `ncmp` in the next row; `p u e` is the weight of
instance bit `u` and position bit `e`. -/
@[inline] def next (t : T) (row L s : UInt64) (bb cb ncmp : Bool) (p00 p01 p10 p11 : H) (nc : UInt64) : H :=
  term t row L s bb cb ncmp nc false false p00 ⊞ term t row L s bb cb ncmp nc false true p01
    ⊞ term t row L s bb cb ncmp nc true false p10 ⊞ term t row L s bb cb ncmp nc true true p11

/-- Push the row after one more bit: the `L` cells of class `true`, then the
`L` of class `false` (zeros when `full`: no instance is below a count of zero). -/
@[specialize] def step (t : T) (row L s : UInt64) (bb cb full : Bool) (zk wk : H) : T :=
  let p00 := eqBit zk false ⊠ eqBit wk false
  let p01 := eqBit zk false ⊠ eqBit wk true
  let p10 := eqBit zk true ⊠ eqBit wk false
  let p11 := eqBit zk true ⊠ eqBit wk true
  let t1 := loop L (fun (t' : T) nc => Ops.push t' (next t' row L s bb cb true p00 p01 p10 p11 nc)) 0 t
  loop L (fun (t' : T) nc =>
    Ops.push t' (if full then zero else next t' row L s bb cb false p00 p01 p10 p11 nc)) 0 t1

/-- Push the first row (carry zero, class `true`), then one row per bit of the
`K` instance bits: weights `coord (zb + j)` for the instance and `coord (wb + j)`
for the position `base + k s`, `cnt` the count's bits. The last `2 L` entries
are the row after `K` bits. -/
@[specialize] def run (t : T) (zb wb K L s base cnt : UInt64) (full : Bool) : T :=
  let t0 := loop L (fun (t' : T) c => Ops.push t' (if c == 0 then (one : H) else zero)) 0 t
  let t0 := loop L (fun (t' : T) _ => Ops.push t' (zero : H)) 0 t0
  loop K (fun (t' : T) j =>
    step t' (Ops.len (H := H) t' - 2 * L) L s (bit base j) (bit cnt j) full
      (Ops.coord (zb + j) : H) (Ops.coord (wb + j))) 0 t0

/-- `Σ_{k < count} eq(z, k) · eq(w, base + k s)` by the automaton, pushed: `z`
the `K` coordinates from `zb`, `w` the `n` from `wb`, for `K ≤ n`, `K < 64`,
`count ≤ 2^K` and `s`, `base` below `2^62`. -/
@[specialize] def affine (t : T) (zb K wb n base s count : UInt64) : T :=
  let full := count == pow2 K
  let L := s + 2
  let t1 := run (H := H) t zb wb K L s base (if full then 0 else count) full
  let row := Ops.len (H := H) t1 - 2 * L
  Ops.push t1 (sum L fun c => mulz (cell t1 row L full c) (Ops.eq (wb + K) (n - K) ((base >>> K) + c) : H))

/-- The first set bit of `x` from bit `k` on, at most 63. -/
def tzFrom (x k : UInt64) : UInt64 :=
  if h : k < 63 then (if bit x k then k else tzFrom x (k + 1)) else 63
termination_by (63 - k).toNat
decreasing_by exact sub_succ_lt h

/-- The number of low zero bits of `x`, at most 63 (63 for zero). -/
@[inline] def tzOf (x : UInt64) : UInt64 := tzFrom x 0

/-- `Σ_{k < count} eq(z, k) · eq(w, base + k · stride)`, pushed
(`WiringSums.strideSum`): `z` the `K` coordinates from `zb`, `w` the `n` from
`wb`. The stride's low zero bits are factored out and the automaton runs on
the rest; where its conditions fail, or the stride's odd part is wide and
the count small, the sum is taken term by term. -/
@[specialize] def strideSum (t : T) (zb K wb n base stride count : UInt64) : T :=
  let tz := if stride == 0 then 0 else tzOf stride
  let s := stride >>> tz
  if K < 64 && n ≤ 64 && tz ≤ n && K ≤ n - tz && s <<< tz == stride && count ≤ pow2 K
      && base < pow2 62 && s < pow2 32 && !(s > 256 && s > count / 4) then
    let t1 := affine (H := H) t zb K (wb + tz) (n - tz) (base >>> tz) s count
    Ops.push t1 ((Ops.eq wb tz base : H) ⊠ top t1)
  else
    Ops.push t (sum count fun k => mulz (Ops.eq wb n (base + k * stride) : H) (Ops.eq zb K k))

/-- The rows of a run of `width` bits from bit `lo` of a block of `2^B` positions
(`WiringSums.bitRun`), for `lo < 2^B`, `1 ≤ width ≤ 2^B`, `B < 64`: bit weights the
`B` coordinates from `rbb`, position weights the `B` from `wb`. In the last
row (of `6` entries) cell `c` of class `width == 2^B` is the part of the run
in block `c`. -/
@[specialize] def bitRun (t : T) (rbb wb B lo width : UInt64) : T :=
  let full := width == pow2 B
  run (H := H) t rbb wb B 3 1 lo (if full then 0 else width) full

/-- `Σ_{k < count} Σ_{b < width} eq(rk, k) · eq(rb, b) · eq(w, start + k · stride + b)`,
pushed (`WiringSums.stridedSide`): `rk` the `K` coordinates from `rkb`, `rb` the
`B` from `rbb`, `w` the `n` from `wb`. When the stride is a multiple of `2^B`
the run splits into its part in the block of `start` and its part in the next
(`bitRun`), each times a `strideSum` over the instances (the second is skipped
when the run stays in its block); otherwise the sum is taken term by term. -/
@[specialize] def stridedSideCore (t : T) (rkb K rbb B wb n start stride count width : UInt64) : T :=
  if B < 64 && B ≤ n && n ≤ 64 && low stride B == 0 && 1 ≤ width && width ≤ pow2 B
      && start < pow2 62 then
    let lo := low start B
    let full := width == pow2 B
    let t1 := bitRun (H := H) t rbb wb B lo width
    let row := Ops.len (H := H) t1 - 6
    let d0 : H := cell t1 row 3 full 0
    let d1 : H := cell t1 row 3 full 1
    let t2 := strideSum (H := H) t1 rkb K (wb + B) (n - B) (start >>> B) (stride >>> B) count
    let t3 := if lo + width ≤ pow2 B then Ops.push t2 (zero : H)
      else strideSum (H := H) t2 rkb K (wb + B) (n - B) ((start >>> B) + 1) (stride >>> B) count
    Ops.push t3 (d0 ⊠ top t2 ⊞ d1 ⊠ top t3)
  else
    Ops.push t (sum count fun k => sum width fun b =>
      mulz (Ops.eq wb n (start + k * stride + b) : H) ((Ops.eq rkb K k : H) ⊠ Ops.eq rbb B b))

/-- The number of significant bits of `x`, zero for zero. -/
@[inline] def bitLen (x : UInt64) : UInt64 := if x == 0 then 0 else UInt64.log2 x + 1

/-- `stridedSideCore`, or zero without it when every position `start + k · stride + b` has the
same bits from bit `h` on as `start` and `eq(w_{≥ h}, start / 2^h)` is zero: then each term has
that factor (`WiringSumsSplit.eqVec_split`). At a block's point the coordinates from `h` on are
mostly selector bits, so a side away from the block costs one test. -/
@[specialize] def stridedSide (t : T) (rkb K rbb B wb n start stride count width : UInt64) : T :=
  let last := start + (count - 1) * stride + (width - 1)
  let h := bitLen (start ^^^ last)
  if count != 0 && width != 0 && start < pow2 62 && stride < pow2 30 && count ≤ pow2 30
      && width ≤ pow2 30 && h < 64 && h ≤ n && start >>> h == last >>> h
      && Ops.isZero (Ops.eq (wb + h) (n - h) (start >>> h) : H) then
    Ops.push t (zero : H)
  else stridedSideCore (H := H) t rkb K rbb B wb n start stride count width

/-! ## A key's wiring: the statement's words

The nine lists and the families of `dsig_slab::wiring::Wiring` as words (`Ops.word`), which
`Dsig.Verifier.WiringSpec` reads back as a `Wiring`:

| word | field |
|---|---|
| 0 | `bitVars` |
| 1 .. 9 | the counts: `equal`, `fixed`, `wordCopies`, `fixedWords`, `subwordCopies`, `subwordFixed`, `stridedCopies`, `stridedZeros`, `slices` |
| 10 .. | the records, list after list in that order |
| `oFm` | the number of families, after the slices' records |
| `oFm + 1` | the number of family tables `nT` |
| `oFm + 2 ..` | `nT` table pairs `(zb, xo)` |
| `oFr = oFm + 2 + 2 nT ..` | the family records |

Records: `equal` `(p, q)`; `fixed` `(p, c)`, `c` nonzero for a one; `wordCopies`
`(srcWord, dstWord)`; `fixedWords` `(word, value)`; `subwordCopies` `(p, q, len)`;
`subwordFixed` `(p, value, len)`; `stridedCopies` `(src, srcStride, dst, dstStride,
count, width)`; `stridedZeros` `(start, stride, count, width)`; `slices` `(start,
strideWords, count, at)`, the slice's values being words `at .. at + count`; families
`(n, w, gs, gd, d0, pq, P, at)`, port `p`'s `(off, stride)` being words `at + 2 p` and
`at + 2 p + 1`. A table pair asks for the diagonal table of the coordinates `zb .. zb + 6`
against `μ + xo .. μ + xo + 6`; it is a hint, which no value depends on (`famAt` checks a
table's pair before it reads it).

An item is a block of the constraint index space (`WiringSpec.Wiring.items`):
items `0 .. 5` are the six lists, then one per strided copy, strided zero,
slice and family. The point is the constraint point `r` (coordinates `0 .. mu`) followed by
the table point `ρ` (`n` coordinates from `mu`). -/

/-- `ceil_log2`. -/
@[inline] def clog (x : UInt64) : UInt64 := if x ≤ 1 then 0 else UInt64.log2 (x - 1) + 1

theorem pred_lt {v lo : UInt64} (h : lo < v) : (v - 1).toNat < v.toNat := by
  have h' : lo.toNat < v.toNat := UInt64.lt_iff_toNat_lt.1 h
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]
  simp; omega

/-- Word `i` of the statement. -/
@[inline] def rd (H : Type) {T : Type} [Ops H T] (i : UInt64) : UInt64 := Ops.word H i

/-- Count `k` of the nine. -/
@[inline] def cnt (H : Type) {T : Type} [Ops H T] (k : UInt64) : UInt64 := rd H (1 + k)

@[inline] def oFx (H : Type) {T : Type} [Ops H T] : UInt64 := 10 + 2 * cnt H 0
@[inline] def oWc (H : Type) {T : Type} [Ops H T] : UInt64 := oFx H + 2 * cnt H 1
@[inline] def oFw (H : Type) {T : Type} [Ops H T] : UInt64 := oWc H + 2 * cnt H 2
@[inline] def oSc (H : Type) {T : Type} [Ops H T] : UInt64 := oFw H + 2 * cnt H 3
@[inline] def oSf (H : Type) {T : Type} [Ops H T] : UInt64 := oSc H + 3 * cnt H 4
@[inline] def oSt (H : Type) {T : Type} [Ops H T] : UInt64 := oSf H + 3 * cnt H 5
@[inline] def oSz (H : Type) {T : Type} [Ops H T] : UInt64 := oSt H + 6 * cnt H 6
@[inline] def oSl (H : Type) {T : Type} [Ops H T] : UInt64 := oSz H + 4 * cnt H 7

/-- The word of the family count, after the slices' records. -/
@[inline] def oFm (H : Type) {T : Type} [Ops H T] : UInt64 := oSl H + 4 * cnt H 8

/-- The number of families. -/
@[inline] def famCount (H : Type) {T : Type} [Ops H T] : UInt64 := rd H (oFm H)

/-- The number of family tables. -/
@[inline] def nTab (H : Type) {T : Type} [Ops H T] : UInt64 := rd H (oFm H + 1)

/-- The offset of the family records, after the table pairs. -/
@[inline] def oFr (H : Type) {T : Type} [Ops H T] : UInt64 := oFm H + 2 + 2 * nTab H

/-- The number of items. -/
@[inline] def nItems (H : Type) {T : Type} [Ops H T] : UInt64 :=
  6 + cnt H 6 + cnt H 7 + cnt H 8 + famCount H

/-- `Wiring::is_legacy_flat`: only `equal` and `fixed` are populated. -/
@[inline] def legacyFlat (H : Type) {T : Type} [Ops H T] : Bool :=
  cnt H 2 == 0 && cnt H 3 == 0 && cnt H 4 == 0 && cnt H 5 == 0 && cnt H 6 == 0 && cnt H 7 == 0
    && cnt H 8 == 0 && famCount H == 0

/-- From slice `k` of `c`, records at `o`: each slice's values `at .. at + count` lie inside the
first `2^63` words. -/
def slicesOk (H : Type) {T : Type} [Ops H T] (o c k : UInt64) : Bool :=
  if _h : k < c then
    let ap := rd H (o + 4 * k + 3)
    let m := rd H (o + 4 * k + 2)
    if ap < 0x8000000000000000 && m < 0x8000000000000000 && ap + m < 0x8000000000000000 then
      slicesOk H o c (k + 1)
    else false
  else true
termination_by (c - k).toNat
decreasing_by exact sub_succ_lt _h

/-- From family `k` of `c`, records at `o`: each family's instances and ports below `2^32`, its
ports' words `at .. at + 2 P` inside the first `2^63` words. -/
def famsOk (H : Type) {T : Type} [Ops H T] (o c k : UInt64) : Bool :=
  if _h : k < c then
    let n := rd H (o + 8 * k)
    let P := rd H (o + 8 * k + 6)
    let ap := rd H (o + 8 * k + 7)
    if n < 0x100000000 && P < 0x100000000 && ap < 0x8000000000000000 && ap + 2 * P < 0x8000000000000000 then
      famsOk H o c (k + 1)
    else false
  else true
termination_by (c - k).toNat
decreasing_by exact sub_succ_lt _h

/-- The words are ones the code's index arithmetic reads exactly (`WiringCWords.WordsOk`, proved
equal by `WiringCWordsOk.wordsOk_iff`): `bitVars ≤ 64`, the six lists below `2^32` entries, the
strided copies, strided zeros, slices and families together below `2^16`, fewer than `2^10`
family tables, every slice's values and every family's ports inside the first `2^63` words, each
family's instances and ports below `2^32`. -/
def wordsOk (H : Type) {T : Type} [Ops H T] : Bool :=
  rd H 0 ≤ 64 && cnt H 0 < 0x100000000 && cnt H 1 < 0x100000000 && cnt H 2 < 0x100000000
    && cnt H 3 < 0x100000000 && cnt H 4 < 0x100000000 && cnt H 5 < 0x100000000
    && cnt H 6 < 0x10000 && cnt H 7 < 0x10000 && cnt H 8 < 0x10000 && famCount H < 0x10000
    && cnt H 6 + cnt H 7 + cnt H 8 + famCount H < 0x10000 && nTab H < 0x400
    && slicesOk H (oSl H) (cnt H 8) 0 && famsOk H (oFr H) (famCount H) 0

/-! The functions over the items take the statement's header as seven numbers the caller reads
once: `c6 = cnt H 6`, `c7 = cnt H 7`, `c8 = cnt H 8` and the offsets `o6 = oSt H`, `o7 = oSz H`,
`o8 = oSl H`, `o9 = oFr H` of the strided copies, strided zeros, slices and families. -/

/-- The records a family's block indexes: `n · 2^pv` (`pv = clog P`), none without a port. -/
@[inline] def famRecs (H : Type) {T : Type} [Ops H T] (o : UInt64) : UInt64 :=
  if rd H (o + 6) == 0 then 0 else rd H o <<< clog (rd H (o + 6))

/-- The instance count of item `j` (for a family, its records). -/
@[inline] def itemCountAt (H : Type) {T : Type} [Ops H T] (c6 c7 c8 o6 o7 o8 o9 j : UInt64) : UInt64 :=
  if j < 6 then cnt H j
  else if j < 6 + c6 then rd H (o6 + 6 * (j - 6) + 4)
  else if j < 6 + c6 + c7 then rd H (o7 + 4 * (j - 6 - c6) + 2)
  else if j < 6 + c6 + c7 + c8 then rd H (o8 + 4 * (j - 6 - c6 - c7) + 2)
  else famRecs H (o9 + 8 * (j - 6 - c6 - c7 - c8))

/-- The run width of item `j`: 1, 64, or a strided descriptor's; a family's records have six bit
variables when its runs have bits. -/
@[inline] def itemWidthAt (H : Type) {T : Type} [Ops H T] (c6 c7 c8 o6 o7 _o8 o9 j : UInt64) : UInt64 :=
  if j < 2 then 1
  else if j < 6 then 64
  else if j < 6 + c6 then rd H (o6 + 6 * (j - 6) + 5)
  else if j < 6 + c6 + c7 then rd H (o7 + 4 * (j - 6 - c6) + 3)
  else if j < 6 + c6 + c7 + c8 then 64
  else if rd H (o9 + 8 * (j - 6 - c6 - c7 - c8) + 1) == 0 then 0 else 64

/-- The variables of item `j`; 255 when it is not a block (no instances or no bits). -/
@[inline] def itemVarsAt (H : Type) {T : Type} [Ops H T] (c6 c7 c8 o6 o7 o8 o9 j : UInt64) : UInt64 :=
  let c := itemCountAt H c6 c7 c8 o6 o7 o8 o9 j
  let w := itemWidthAt H c6 c7 c8 o6 o7 o8 o9 j
  if c != 0 && w != 0 then clog w + clog c else 255

/-- `itemCountAt` with the header read from the words. -/
@[inline] def itemCount (H : Type) {T : Type} [Ops H T] (j : UInt64) : UInt64 :=
  itemCountAt H (cnt H 6) (cnt H 7) (cnt H 8) (oSt H) (oSz H) (oSl H) (oFr H) j

/-- `itemWidthAt` with the header read from the words. -/
@[inline] def itemWidth (H : Type) {T : Type} [Ops H T] (j : UInt64) : UInt64 :=
  itemWidthAt H (cnt H 6) (cnt H 7) (cnt H 8) (oSt H) (oSz H) (oSl H) (oFr H) j

/-- `itemVarsAt` with the header read from the words. -/
@[inline] def itemVars (H : Type) {T : Type} [Ops H T] (j : UInt64) : UInt64 :=
  itemVarsAt H (cnt H 6) (cnt H 7) (cnt H 8) (oSt H) (oSz H) (oSl H) (oFr H) j

/-- The index space the blocks take from item `j` on, added to `acc`; `2^64 - 1` when a block has
more than 62 variables or the sum passes `2^63` (`place_compact_blocks` refuses those). -/
def sizeFrom (H : Type) {T : Type} [Ops H T] (nI j acc : UInt64) : UInt64 :=
  if _hj : j < nI then
    let v := itemVars H j
    sizeFrom H nI (j + 1)
      (if v == 255 then acc
       else if acc == 0xFFFFFFFFFFFFFFFF || v > 62 || acc + pow2 v > pow2 63 then 0xFFFFFFFFFFFFFFFF
       else acc + pow2 v)
  else acc
termination_by (nI - j).toNat
decreasing_by exact sub_succ_lt _hj

/-- The largest block variables from item `j` on, at least `acc`. -/
def maxFrom (H : Type) {T : Type} [Ops H T] (c6 c7 c8 o6 o7 o8 o9 nI j acc : UInt64) : UInt64 :=
  if h : j < nI then
    let v := itemVarsAt H c6 c7 c8 o6 o7 o8 o9 j
    maxFrom H c6 c7 c8 o6 o7 o8 o9 nI (j + 1) (if v != 255 && v > acc then v else acc)
  else acc
termination_by (nI - j).toNat
decreasing_by exact sub_succ_lt h

/-- The variables `μ` of the constraint index space (`WiringSpec.Wiring.mu`): the number of
challenges the wiring draws. 255 when the blocks cannot be placed. -/
def muOf (H : Type) {T : Type} [Ops H T] : UInt64 :=
  if legacyFlat H then clog (cnt H 0 + cnt H 1)
  else
    let size := sizeFrom H (nItems H) 0 0
    if size == 0xFFFFFFFFFFFFFFFF then 255 else clog (if size == 0 then 1 else size)

/-- `Σ_{i < n, p i} f i`. -/
@[inline] def sumIf (n : UInt64) (p : UInt64 → Bool) (f : UInt64 → H) : H :=
  loop n (fun acc i => if p i then acc ⊞ f i else acc) 0 zero

/-- Push the run table of the word and subword kinds: for every offset `off < 64` and `b < 64`,
`A = Σ_{b' ≤ b, off + b' < 64} eq(r_<6, b') eq(ρ_<6, off + b')` and
`C = Σ_{b' ≤ b, off + b' ≥ 64} eq(r_<6, b') eq(ρ_<6, off + b' - 64)`, at entries
`2 (64 off + b)` and `2 (64 off + b) + 1` from the list's length before the call. A run of `len`
bits from offset `off` of its word has `A` at `b = len - 1` in its word and `C` in the next
(`WiringSums.bitRun` at blocks 0 and 1). -/
@[specialize] def runTable (t : T) (wb : UInt64) : T :=
  let tb := Ops.len (H := H) t
  loop 4096 (fun (t' : T) i =>
    let off := i >>> 6
    let b := i &&& 63
    let term : H := Ops.eq 0 6 b ⊠ Ops.eq wb 6 ((off + b) &&& 63)
    let pa : H := if b == 0 then zero else Ops.get t' (tb + 2 * (i - 1))
    let pc : H := if b == 0 then zero else Ops.get t' (tb + 2 * (i - 1) + 1)
    let t1 := Ops.push t' (if off + b < 64 then pa ⊞ term else pa)
    Ops.push t1 (if off + b < 64 then pc else pc ⊞ term)) 0 t

/-- `acc + Σ_{b < len} eq(r_<6, b) eq(ρ, p + b)` for `1 ≤ len ≤ 64`, from the run table at `tb`: the
part of the run in the word of `p` and the part in the next. -/
@[inline] def runAt (acc : H) (t : T) (tb wb n p len : UInt64) : H :=
  let off := p &&& 63
  let i := tb + 2 * (64 * off + (len - 1))
  let a : H := Ops.addEqMul acc (Ops.get t i) (wb + 6) (n - 6) (p >>> 6)
  if off + len ≤ 64 then a
  else Ops.addEqMul a (Ops.get t (i + 1)) (wb + 6) (n - 6) ((p >>> 6) + 1)

/-- `Σ_{b < len, bit b of v} eq(r_<6, b)`. -/
@[inline] def bitsAt (v len : UInt64) : H := sumIf len (fun b => bit v b) fun b => Ops.eq 0 6 b

/-! ## Runs of records

The ports of one instance are consecutive words on both sides, in consecutive records. A
*stretch* is `m` records `k .. k + m` inside one group of 64 indices whose positions step by one
unit `d` (32 or 64 bits) a record on each side, each a run of `len` bits inside its unit. Its sum
is, per side, the run's bit weight times `Σ_j eq(K, k + j) · eq(ρ_{≥ g}, x + j)`, `x` the first
unit, `d = 2^g`; the second factor comes from a table of diagonal prefix sums of the six low index
bits against the six low unit bits, one product per group of 64 units the stretch meets (the
difference of two prefix sums is their sum in characteristic two). `Dsig.Verifier.WiringCRuns`
proves these sums equal to the records' runs. -/

theorem sub_lt_of_le {m s : UInt64} (h1 : 1 ≤ s) (h2 : s ≤ m) : (m - s).toNat < m.toNat := by
  have a : (1 : UInt64).toNat ≤ s.toNat := UInt64.le_iff_toNat_le.1 h1
  rw [UInt64.toNat_sub_of_le _ _ h2]
  have b : s.toNat ≤ m.toNat := UInt64.le_iff_toNat_le.1 h2
  simp at a; omega

theorem sub_add_lt {k kend m : UInt64} (h : k < kend) (h1 : 1 ≤ m) (h2 : m ≤ kend - k) :
    (kend - (k + m)).toNat < (kend - k).toNat := by
  have hk : k.toNat < kend.toNat := UInt64.lt_iff_toNat_lt.1 h
  have a : (1 : UInt64).toNat ≤ m.toNat := UInt64.le_iff_toNat_le.1 h1
  have b : m.toNat ≤ (kend - k).toNat := UInt64.le_iff_toNat_le.1 h2
  have hke : (kend - k).toNat = kend.toNat - k.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))
  rw [hke] at b
  have hn : kend.toNat < 2 ^ 64 := kend.toNat_lt
  have hkm : (k + m).toNat = k.toNat + m.toNat := by
    rw [UInt64.toNat_add]; simp; omega
  rw [hke, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), hkm]
  simp at a; omega

/-- Push the diagonal table of the six coordinates from `rb` against the six from `xb`: for
`d < 64` and `m ≤ 64`, entry `65 d + m` from the list's length before the call is
`Σ_{y < m} eq(rb .. rb + 6, y) · eq(xb .. xb + 6, (y + d) mod 64)`. -/
@[specialize] def diagTable (t : T) (rb xb : UInt64) : T :=
  loop 4160 (fun (t' : T) i =>
    let m := i % 65
    Ops.push t' (if m == 0 then (zero : H)
      else top (H := H) t' ⊞ (Ops.eq rb 6 (m - 1) : H) ⊠ Ops.eq xb 6 ((m - 1 + i / 65) &&& 63))) 0 t

/-- `acc + Σ_{j < m} eq(K, ok + j) · eq(xb .. xb + nx, x + j)` for `ok + m ≤ 64`, `K` the six
coordinates the table at `td` was made for against `xb .. xb + 6` (`diagTable _ _ xb`): per group
of 64 units the run meets, one `eq` of the high coordinates and one product. -/
def band (t : T) (td xb nx ok x m : UInt64) (acc : H) : H :=
  if _h : 0 < m then
    let ox := x &&& 63
    let s := if m ≤ 64 - ox then m else 64 - ox
    if hs : 1 ≤ s ∧ s ≤ m then
      let d := (ox - ok) &&& 63
      let e : H := Ops.eq (xb + 6) (nx - 6) (x >>> 6)
      band t td xb nx (ok + s) (x + s) (m - s)
        (if Ops.isZero e then acc
         else acc ⊞ (Ops.get t (td + 65 * d + ok + s) ⊞ Ops.get t (td + 65 * d + ok)) ⊠ e)
    else acc
  else acc
termination_by m.toNat
decreasing_by exact sub_lt_of_le hs.1 hs.2

/-- The bit position of side `e` (0, 1) of record `k` of the list at `o` with records of `rs`
words: a word copy (`rs = 2`) names words. -/
@[inline] def recPos (H : Type) {T : Type} [Ops H T] (o rs k e : UInt64) : UInt64 :=
  if rs == 2 then rd H (o + rs * k + e) <<< 6 else rd H (o + rs * k + e)

/-- The run length of record `k`: 64 for a word copy. -/
@[inline] def recLen (H : Type) {T : Type} [Ops H T] (o rs k : UInt64) : UInt64 :=
  if rs == 2 then 64 else rd H (o + rs * k + 2)

/-- How many records from `k` (the `j`-th of the stretch) up to `kend` continue the stretch of
`(p0, q0, len)` with steps `dp`, `dq`: `j` plus those. -/
def stretchN (H : Type) {T : Type} [Ops H T] (o rs kend p0 q0 len dp dq k j : UInt64) : UInt64 :=
  if h : k < kend then
    if recPos H o rs k 0 == p0 + j * dp && recPos H o rs k 1 == q0 + j * dq && recLen H o rs k == len then
      stretchN H o rs kend p0 q0 len dp dq (k + 1) (j + 1)
    else j
  else j
termination_by (kend - k).toNat
decreasing_by exact sub_succ_lt h

/-- A step of 32 or 64 bits whose unit holds the run of `len` bits from `p`. -/
@[inline] def unitOk (d p len : UInt64) : Bool := (d == 64 || d == 32) && (p &&& (d - 1)) + len ≤ d

/-- One side of a stretch of `m` records from index bits `ok`: positions `p + j d`, `d` 32 or
64, each a run of `len` bits inside its unit. The tables: runs at `tb`, diagonals of 64-bit units at
`tb + 8192`, of 32-bit units at `tb + 12352`. -/
@[inline] def sideAt (t : T) (tb wb n d p len ok m : UInt64) : H :=
  if d == 64 then
    mulz (band (H := H) t (tb + 8192) (wb + 6) (n - 6) ok (p >>> 6) m zero)
      (Ops.get t (tb + 2 * (64 * (p &&& 63) + (len - 1))))
  else
    mulz (band (H := H) t (tb + 12352) (wb + 5) (n - 5) ok (p >>> 5) m zero)
      (Ops.get t (tb + 2 * (64 * (p &&& 31) + (len - 1))) ⊞ Ops.get t (tb + 2 * (64 * ((p &&& 31) + 32) + (len - 1))))

/-- `acc + Σ_{k ≤ k' < kend} eq(K, k' mod 64) · G(k')` over records of one group of 64 indices,
`G` a record's two runs at `ρ`: stretch by stretch (the steps read off the next record, which the
count then skips), and a record whose runs leave their units by `runAt`. -/
def grp (t : T) (tb wb n o rs k kend : UInt64) (acc : H) : H :=
  if h : k < kend then
    let p := recPos H o rs k 0
    let q := recPos H o rs k 1
    let len := recLen H o rs k
    let ok := k &&& 63
    let more := k + 1 < kend && recLen H o rs (k + 1) == len
    let dp := if more then recPos H o rs (k + 1) 0 - p else 64
    let dq := if more then recPos H o rs (k + 1) 1 - q else 64
    if 1 ≤ len && p < pow2 62 && q < pow2 62 && unitOk dp p len && unitOk dq q len then
      let m := if more then stretchN H o rs kend p q len dp dq (k + 2) 2 else 1
      if _hm : 1 ≤ m ∧ m ≤ kend - k then
        let sp : H := sideAt (H := H) t tb wb n dp p len ok m
        let acc1 : H := if Ops.isZero sp then acc else acc ⊞ sp
        let sq : H := sideAt (H := H) t tb wb n dq q len ok m
        grp t tb wb n o rs (k + m) kend (if Ops.isZero sq then acc1 else acc1 ⊞ sq)
      else acc
    else
      grp t tb wb n o rs (k + 1) kend
        (Ops.addEqMul acc (runAt (runAt (zero : H) t tb wb n p len) t tb wb n q len) 6 6 ok)
  else acc
termination_by (kend - k).toNat
decreasing_by
  · exact sub_add_lt h _hm.1 _hm.2
  · exact sub_succ_lt h

/-- `Σ_{k < c} eq(6 .. 6 + kV, k) · G(k)` over the `c` records at `o`, for `kV ≥ 6`: group by
group of 64 indices, `eq` of the index's six low bits at coordinates `6 .. 12` from the tables. -/
@[inline] def sumRuns (t : T) (tb wb n o rs c kV : UInt64) : H :=
  sumEq ((c + 63) >>> 6) 12 (kV - 6) fun g =>
    let k := g <<< 6
    grp (H := H) t tb wb n o rs k (if c - k < 64 then c else k + 64) zero

/-! ## Families

Port `p` of instance `i` of a family is record `p + 2^pv i` of its block (`pv = clog P`,
`iv = clog n`), so at a block placed at `base` it is the absolute index `p + 2^pv (B + i)` of the
index coordinates `6 .. μ`, `B = 2^iv (base / 2^(6 + pv + iv))`: its `eq` with the block's high
coordinates is one `eq` of `6 .. μ`, and `famAt` sums the block's share of the weight (`hiScale`
times its sum) without a separate `hiScale`. With both units 32 or 64 bits, each run a unit's low bits, and the tables
(a table point and an index space of 12 coordinates or more):

* the slot side, per instance, is one band of its `P` consecutive records against its `P`
  consecutive slot units (`bandAbs` on a unit diagonal table);
* the witness side is, per port, `eq` of the port's index bits times a sum over the instances:
  for a broadcast (stride 0) `eq` of the port's word times the instances' range sum (once per
  family); for a stride `2^e` a band of the instances' index coordinates against the position
  coordinates above `e` (a family table, `tabFind`); for any other stride term by term;
* each side times the run's bit weight from the run table (`unitBits`).

Otherwise each copy's two runs from the run table (`runAt`). `Dsig.Verifier.WiringCFam` proves
the value the family's runs' sum. -/

/-- `acc + Σ_{j < m} eq(zb .. zb + nz, k + j) · eq(xb .. xb + nx, x + j)` for `nz ≥ 6`, from the
diagonal table at `td` of `zb .. zb + 6` against `xb .. xb + 6`: per group of 64 indices the
indices meet, a band times the `eq` of the group's high index coordinates. -/
def bandAbs (t : T) (td zb nz xb nx k x m : UInt64) (acc : H) : H :=
  if _h : 0 < m then
    let ok := k &&& 63
    let s := if m ≤ 64 - ok then m else 64 - ok
    if _hs : 1 ≤ s ∧ s ≤ m then
      let b : H := band t td xb nx ok x s zero
      bandAbs t td zb nz xb nx (k + s) (x + s) (m - s)
        (if Ops.isZero b then acc else Ops.addEqMul acc b (zb + 6) (nz - 6) (k >>> 6))
    else acc
  else acc
termination_by m.toNat
decreasing_by exact sub_lt_of_le _hs.1 _hs.2

/-- `acc + pre · Σ_{x < c mod 2^u} eq(b .. b + u, x)`, from bit `u - 1` of `c` down. -/
def eqPreGo (b c u : UInt64) (acc pre : H) : H :=
  if h : 0 < u then
    let z : H := Ops.coord (b + (u - 1))
    if bit c (u - 1) then eqPreGo b c (u - 1) (acc ⊞ pre ⊠ (one ⊞ z)) (pre ⊠ z)
    else eqPreGo b c (u - 1) acc (pre ⊠ (one ⊞ z))
  else acc
termination_by u.toNat
decreasing_by all_goals exact pred_lt h

/-- `Σ_{x < c} eq(b .. b + K, x)` for `c ≤ 2^K`, `K < 64`. -/
@[inline] def eqPre (b K c : UInt64) : H :=
  if c == pow2 K then one else eqPreGo b c K zero one

/-- The table `k ≥ k0`, `k < nT`, whose pair at `od` is `(zb, xo)`; `nT` for none. -/
def tabFind (H : Type) {T : Type} [Ops H T] (od nT zb xo k : UInt64) : UInt64 :=
  if h : k < nT then
    if rd H (od + 2 * k) == zb && rd H (od + 2 * k + 1) == xo then k
    else tabFind H od nT zb xo (k + 1)
  else nT
termination_by (nT - k).toNat
decreasing_by exact sub_succ_lt h

/-- `Σ_{b < w} eq(r_<6, b) eq(ρ_<g, b)` from the run table at `tb`, for a unit of `2^g` bits, `g`
5 or 6: the run of `w` bits from offset 0 of its word, and for `g = 5` also from offset 32. -/
@[inline] def unitBits (t : T) (tb g w : UInt64) : H :=
  if g == 6 then Ops.get t (tb + 2 * (64 * 0 + (w - 1)))
  else Ops.get t (tb + 2 * (64 * 0 + (w - 1))) ⊞ Ops.get t (tb + 2 * (64 * 32 + (w - 1)))

/-- One witness port: `Σ_{i < nI} eq(zb .. μ, B + i) · eq(ρ_≥gs, off + i · st)`, `q` the
instances' range sum `Σ_{i < nI} eq(zb .. μ, B + i)`, the family tables at `tb + 16512` with their
pairs at `od`. -/
@[inline] def famPort (t : T) (tb mu n gs zb nI B : UInt64) (q : H) (od nT off st : UInt64) : H :=
  if st == 0 then mulz (Ops.eq (mu + gs) (n - gs) off : H) q
  else
    let e := tzOf st
    let k := if st == pow2 e then tabFind H od nT zb (gs + e) 0 else nT
    if k < nT && zb + 6 ≤ mu && gs + e + 6 ≤ n then
      mulz (bandAbs (H := H) t (tb + 16512 + 4160 * k) zb (mu - zb) (mu + gs + e) (n - gs - e) B
        (off >>> e) nI zero) (Ops.eq (mu + gs) e off)
    else sum nI fun i => mulz (Ops.eq (mu + gs) (n - gs) (off + i * st) : H) (Ops.eq zb (mu - zb) (B + i))

/-- The weight of the family whose record is at `o`, its block placed at `base`: its block's
`hiScale` times `Σ_{i, p} eq(r_k, p + 2^pv i) (run of src + run of dst)` (`WiringCFam.famAt_eq`),
read with the run table at `tb`, the unit diagonals after it and the family tables after them. -/
@[specialize] def famAt (t : T) (tb mu n o base : UInt64) : H :=
  let nI := rd H o
  let w := rd H (o + 1)
  let gs := rd H (o + 2)
  let gd := rd H (o + 3)
  let d0 := rd H (o + 4)
  let pq := rd H (o + 5)
  let P := rd H (o + 6)
  let ap := rd H (o + 7)
  let pv := clog P
  let zb := 6 + pv
  let iv := clog nI
  let B := (base >>> (zb + iv)) <<< iv
  if n ≥ 12 && mu ≥ 12 && (gs == 5 || gs == 6) && (gd == 5 || gd == 6) && 1 ≤ w && w ≤ pow2 gs
      && w ≤ pow2 gd && zb + iv ≤ mu then
    let q : H := mulz (Ops.eq (zb + iv) (mu - zb - iv) (B >>> iv) : H) (eqPre zb iv nI)
    let wit : H := sumEq P 6 pv fun p =>
      famPort (H := H) t tb mu n gs zb nI B q (oFm H + 2) (nTab H) (rd H (ap + 2 * p)) (rd H (ap + 2 * p + 1))
    let td := if gd == 6 then tb + 8192 else tb + 12352
    let slot : H := loop nI (fun acc i =>
      bandAbs (H := H) t td 6 (mu - 6) (mu + gd) (n - gd) ((B + i) <<< pv) (d0 + (i <<< pq)) P acc) 0 zero
    unitBits t tb gs w ⊠ wit ⊞ unitBits t tb gd w ⊠ slot
  else
    sum nI fun i => sum P fun p =>
      mulz (runAt (runAt zero t tb mu n ((rd H (ap + 2 * p) + i * rd H (ap + 2 * p + 1)) <<< gs) w)
        t tb mu n ((d0 + (i <<< pq) + p) <<< gd) w) (Ops.eq 6 (mu - 6) (p + ((B + i) <<< pv)))

/-- Push the family tables: per pair `(zb, xo)` at `od`, the diagonal table of `zb .. zb + 6`
against `wb + xo .. wb + xo + 6`. -/
@[specialize] def famTables (t : T) (od nT wb : UInt64) : T :=
  loop nT (fun (t' : T) k => diagTable (H := H) t' (rd H (od + 2 * k)) (wb + rd H (od + 2 * k + 1))) 0 t

/-- The sum of list item `j < 6` at `ρ` (`tgt = false`: `WiringSpec.Wiring.contrib`) or its share
of the target (`tgt = true`: `targetContrib`), with `kV` instance variables above `bV` bit
variables. -/
@[specialize] def listAt (tgt : Bool) (t : T) (tb wb n j bV kV : UInt64) : H :=
  let e (k : UInt64) : H := Ops.eq bV kV k
  let w (x : UInt64) : H := Ops.eq (wb + 6) (n - 6) x
  if j == 0 then
    if tgt then zero
    else sumEq (cnt H 0) bV kV fun k => Ops.eq wb n (rd H (10 + 2 * k)) ⊞ Ops.eq wb n (rd H (10 + 2 * k + 1))
  else if j == 1 then
    let o := oFx H
    if tgt then sumIf (cnt H 1) (fun k => rd H (o + 2 * k + 1) != 0) e
    else sumEq (cnt H 1) bV kV fun k => Ops.eq wb n (rd H (o + 2 * k))
  else if j == 2 then
    let o := oWc H
    if tgt then zero
    else if kV ≥ 6 && n ≥ 12 then sumRuns (H := H) t tb wb n o 2 (cnt H 2) kV
    else Ops.get t (tb + 2 * 63) ⊠ sumEq (cnt H 2) bV kV fun k => w (rd H (o + 2 * k)) ⊞ w (rd H (o + 2 * k + 1))
  else if j == 3 then
    let o := oFw H
    if tgt then sum (cnt H 3) fun k => e k ⊠ bitsAt (rd H (o + 2 * k + 1)) 64
    else Ops.get t (tb + 2 * 63) ⊠ sumEq (cnt H 3) bV kV fun k => w (rd H (o + 2 * k))
  else if j == 4 then
    let o := oSc H
    if tgt then zero
    else if kV ≥ 6 && n ≥ 12 then sumRuns (H := H) t tb wb n o 3 (cnt H 4) kV
    else sumEq (cnt H 4) bV kV fun k =>
      let len := rd H (o + 3 * k + 2)
      runAt (runAt zero t tb wb n (rd H (o + 3 * k)) len) t tb wb n (rd H (o + 3 * k + 1)) len
  else
    let o := oSf H
    if tgt then sum (cnt H 5) fun k => e k ⊠ bitsAt (rd H (o + 3 * k + 1)) (rd H (o + 3 * k + 2))
    else sumEq (cnt H 5) bV kV fun k => runAt zero t tb wb n (rd H (o + 3 * k)) (rd H (o + 3 * k + 2))

/-- Push `hiScale ·` the sum (or target share) of item `j` placed at `base`. -/
@[specialize] def blockAt (tgt : Bool) (t : T) (mu n tb c6 c7 c8 o6 o7 o8 o9 j base : UInt64) : T :=
  let wb := mu
  let bV := clog (itemWidthAt H c6 c7 c8 o6 o7 o8 o9 j)
  let kV := clog (itemCountAt H c6 c7 c8 o6 o7 o8 o9 j)
  let hi : H := Ops.eq (bV + kV) (mu - (bV + kV)) (base >>> (bV + kV))
  if j < 6 then Ops.push t (hi ⊠ listAt tgt t tb wb n j bV kV)
  else if j < 6 + c6 then
    if tgt then Ops.push t (zero : H)
    else
      let o := o6 + 6 * (j - 6)
      let t1 := stridedSide (H := H) t bV kV 0 bV wb n (rd H o) (rd H (o + 1)) (rd H (o + 4)) (rd H (o + 5))
      let t2 := stridedSide (H := H) t1 bV kV 0 bV wb n (rd H (o + 2)) (rd H (o + 3)) (rd H (o + 4)) (rd H (o + 5))
      Ops.push t2 (hi ⊠ (top t1 ⊞ top t2))
  else if j < 6 + c6 + c7 then
    if tgt then Ops.push t (zero : H)
    else
      let o := o7 + 4 * (j - 6 - c6)
      let t1 := stridedSide (H := H) t bV kV 0 bV wb n (rd H o) (rd H (o + 1)) (rd H (o + 2)) (rd H (o + 3))
      Ops.push t1 (hi ⊠ top t1)
  else if j < 6 + c6 + c7 + c8 then
    let o := o8 + 4 * (j - 6 - c6 - c7)
    if tgt then
      Ops.push t (hi ⊠ sum (rd H (o + 2)) fun k => (Ops.eq bV kV k : H) ⊠ bitsAt (rd H (rd H (o + 3) + k)) 64)
    else
      let t1 := stridedSide (H := H) t bV kV 0 bV wb n ((rd H o >>> 6) <<< 6) (rd H (o + 1) * 64) (rd H (o + 2)) 64
      Ops.push t1 (hi ⊠ top t1)
  else if tgt then Ops.push t (zero : H)
  else Ops.push t (famAt (H := H) t tb mu n (o9 + 8 * (j - 6 - c6 - c7 - c8)) base)

/-- The next level below `v` after item `j` of variables `x`: `nxt` holds the largest
variables below `v` seen so far, or `v` for none. -/
@[inline] def nextLevel (v x nxt : UInt64) : UInt64 :=
  if x < v && (nxt == v || nxt < x) then x else nxt

/-- Walk the blocks in placement order (variables descending, items in order within a level,
as `WiringSpec.Wiring.plan`), each at the running `cursor`, adding their pushed values to `acc`;
push the total. Each pass over the items visits level `v` and finds the next level present
below it (`nextLevel`), so the walk passes over the items once per level that has a block. -/
@[specialize] def walk (tgt : Bool) (mu n nI tb c6 c7 c8 o6 o7 o8 o9 : UInt64) (t : T) (v j nxt cursor : UInt64)
    (acc : H) : T :=
  if h : j < nI then
    let x := itemVarsAt H c6 c7 c8 o6 o7 o8 o9 j
    if x == v then
      let t' := blockAt (H := H) tgt t mu n tb c6 c7 c8 o6 o7 o8 o9 j cursor
      walk tgt mu n nI tb c6 c7 c8 o6 o7 o8 o9 t' v (j + 1) nxt (cursor + pow2 v) (acc ⊞ top t')
    else walk tgt mu n nI tb c6 c7 c8 o6 o7 o8 o9 t v (j + 1) (nextLevel v x nxt) cursor acc
  else if _hv : nxt < v then walk tgt mu n nI tb c6 c7 c8 o6 o7 o8 o9 t nxt 0 nxt cursor acc
  else Ops.push t acc
termination_by v.toNat * (nI.toNat + 1) + (nI - j).toNat -- a number, so that the kernel evaluates it
decreasing_by
  · have := sub_succ_lt h; omega
  · have := sub_succ_lt h; omega
  · have h1 : nxt.toNat + 1 ≤ v.toNat := UInt64.lt_iff_toNat_lt.1 _hv
    have h2 := Nat.mul_le_mul_right (nI.toNat + 1) h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    have h3 : (nI - 0).toNat = nI.toNat := by simp
    omega

/-- `W~(ρ)` (`tgt = false`, `WiringSpec.Wiring.weightAt`) or the target (`tgt = true`,
`WiringSpec.Wiring.target`) of the statement's wiring, pushed: `mu` its `muOf`, the point `r`
then `ρ` of `n` coordinates. -/
@[specialize] def evalAt (tgt : Bool) (t : T) (mu n : UInt64) : T :=
  let wb := mu
  if legacyFlat H then
    let nE := cnt H 0
    if tgt then
      Ops.push t (sumIf (cnt H 1) (fun k => rd H (oFx H + 2 * k + 1) != 0) fun k => (Ops.eq 0 mu (nE + k) : H))
    else
      Ops.push t
        ((sum nE fun k => (Ops.eq 0 mu k : H) ⊠ (Ops.eq wb n (rd H (10 + 2 * k)) ⊞ Ops.eq wb n (rd H (10 + 2 * k + 1))))
          ⊞ sum (cnt H 1) fun k => (Ops.eq 0 mu (nE + k) : H) ⊠ Ops.eq wb n (rd H (oFx H + 2 * k)))
  else
    let nI := nItems H
    let c6 := cnt H 6
    let c7 := cnt H 7
    let c8 := cnt H 8
    let o6 := oSt H
    let o7 := oSz H
    let o8 := oSl H
    let o9 := oFr H
    let tb := Ops.len (H := H) t
    let words := cnt H 2 != 0 || cnt H 3 != 0 || cnt H 4 != 0 || cnt H 5 != 0 || famCount H != 0
    let t0 := if words && !tgt then runTable (H := H) t wb else t
    let t0 := if words && !tgt && n ≥ 12 && mu ≥ 12 then
      famTables (H := H) (diagTable (H := H) (diagTable (H := H) t0 6 (wb + 6)) 6 (wb + 5)) (oFm H + 2) (nTab H) wb
      else t0
    let v := maxFrom H c6 c7 c8 o6 o7 o8 o9 nI 0 0
    walk (H := H) tgt mu n nI tb c6 c7 c8 o6 o7 o8 o9 t0 v 0 v 0 zero

end ops

/-! ## The receiver

`receive t bw nB` is the whole verifier of the wiring after its header (`wiring.rs`,
`Wiring::verify_bound`, runs it). The statement's words (above) are followed, from word `bw`, by
the `nB` blocks the prover sends a share for (`Wiring::touched_blocks` of the layout's `cover`),
each as its offset and its variables `v` (a block is the positions `off .. off + 2^v`). The words
are bound to the transcript before the call (`Wiring::challenges_in` absorbs
`Wiring::bind_explicit`'s bytes, or the generated statement's key): that the absorbed bytes and
the evaluated words are one statement is a precondition of the Rust caller, not a check made
here.

It draws the `μ` challenges `r` (`muOf`), receives the shares (message `0`, one per block) and
checks `target(r) + Σ_B s_B = 0` (`evalAt true`). Then per block in order: from its share, `v`
degree-two rounds (message `1`, each `[c0, c2]`, the next claim `roundNext`), and the value
`m~(ρ_B ‖ sel_B)` (message `2`), `sel_B = off >> v`. Only after every block has been received
does it check, block by block, that the last claim is `value · W~(ρ_B ‖ sel_B)`, the weight
evaluated by `evalAt false` at the block's point (`Focus`): the checks read the transcript no
more, so the order of draws is the Rust verifier's. It ends by pushing each block's value; the
block's claim is `(ρ_B ‖ sel_B, value)`, `ρ_B` its `v` challenges, which follow `r` on the point
block after block.

Words or blocks the code does not evaluate exactly (`recvOk`: `μ < 64`, a table of at most 63
variables, each block of at most the table's variables) fail the evaluation at once. -/

/-- The point the weight of a block is evaluated at: `r` (coordinates `0 .. μ` of the run's
point), then the block's challenges (coordinates `pb .. pb + v`), then the bits of `sel`. -/
def Focus (H : Type) (_mu _pb _v _sel : UInt64) : Type := H

/-- The low `l` bits of `a` and `b` agree. -/
@[inline] def lowEq (a b l : UInt64) : Bool := if l ≥ 64 then a == b else low a l == low b l

/-- `x >>> s`, zero for `s ≥ 64`. -/
@[inline] def shr (x s : UInt64) : UInt64 := if s ≥ 64 then 0 else x >>> s

section focus

variable {H T : Type} [Ops H T]

local infixl:65 " ⊞ " => Ops.add
local infixl:70 " ⊠ " => Ops.mul

/-- Coordinate `i` of the focused point. -/
@[inline] def focusCoord (mu pb v sel i : UInt64) : H :=
  if i < mu then Ops.coord i
  else if i < mu + v then Ops.coord (pb + (i - mu))
  else if bit sel (i - (mu + v)) then one else zero

/-- `acc · Π_{u ≤ j < n} eq(focused coordinate b + j, bit j of i)`, one coordinate at a time: the
meaning of `eq` on the focused point, which `focusEq` computes this way only for a run it does not
split (the evaluator reads none). -/
def focusProd (mu pb v sel b n i u : UInt64) (acc : H) : H :=
  if _h : u < n then
    focusProd mu pb v sel b n i (u + 1) (acc ⊠ eqBit (focusCoord (H := H) mu pb v sel (b + u)) (bit i u))
  else acc
termination_by (n - u).toNat
decreasing_by exact sub_succ_lt _h

/-- The coordinates `b .. b + n` from `b ≥ μ`: how many lie in the block's challenges
`μ .. μ + v`. -/
@[inline] def nInB (mu v b n : UInt64) : UInt64 := if b < mu + v then (if b + n ≤ mu + v then n else mu + v - b) else 0

/-- For a run from `b ≥ μ`: whether `i`'s bits past the block's challenges are those of `sel`. -/
@[inline] def selMatch (mu v sel b n i : UInt64) : Bool :=
  let k := nInB mu v b n
  lowEq (shr i k) (shr sel (b + k - (mu + v))) (n - k)

/-- A run of at most 64 coordinates whose end does not pass `2^64`. -/
@[inline] def plainRun (b n : UInt64) : Bool := n ≤ 64 && b ≤ b + n

/-- `eq` of the focused coordinates `b .. b + n` at `i`: the run's `eq` for a run inside `r`; for a
run past `r`, its part in the block's challenges as the run's `eq` when `i`'s bits on the rest are
`sel`'s, else zero; any other run coordinate by coordinate. -/
@[inline] def focusEq (mu pb v sel b n i : UInt64) : H :=
  if plainRun b n && b + n ≤ mu then Ops.eq b n i
  else if plainRun b n && mu ≤ b then
    if !selMatch mu v sel b n i then zero
    else
      let nB := nInB mu v b n
      if nB == 0 then one else Ops.eq (pb + (b - mu)) nB i
  else focusProd (H := H) mu pb v sel b n i 0 one

/-- `a + h · eq(focused b .. b + n, i)`, by the run's fused `addEqMul` where `focusEq` reads the
run's `eq`. -/
@[inline] def focusAddEqMul (mu pb v sel : UInt64) (a h : H) (b n i : UInt64) : H :=
  if plainRun b n && b + n ≤ mu then Ops.addEqMul a h b n i
  else if plainRun b n && mu ≤ b then
    if !selMatch mu v sel b n i then a
    else
      let nB := nInB mu v b n
      if nB == 0 then a ⊞ h else Ops.addEqMul a h (pb + (b - mu)) nB i
  else a ⊞ h ⊠ focusProd (H := H) mu pb v sel b n i 0 one

/-- The operations at the focused point: the run's, with `coord`, `eq` and `addEqMul` reading
`r ‖ ρ_B ‖ sel`. -/
instance instFocus (mu pb v sel : UInt64) : Ops (Focus H mu pb v sel) T where
  mul a b := (Ops.mul (H := H) a b : H)
  add a b := (Ops.add (H := H) a b : H)
  zero := (Ops.zero : H)
  one := (Ops.one : H)
  coord i := (focusCoord (H := H) mu pb v sel i : H)
  eq b n i := (focusEq (H := H) mu pb v sel b n i : H)
  word i := Ops.word H i
  push t h := Ops.push (H := H) t h
  get t i := (Ops.get (H := H) t i : H)
  len t := Ops.len (H := H) t
  isZero h := Ops.isZero (H := H) h
  addEqMul a h b n i := (focusAddEqMul (H := H) mu pb v sel a h b n i : H)

end focus

section recv

variable {H T : Type} [RecvOps H T]

local infixl:65 " ⊞ " => Ops.add
local infixl:70 " ⊠ " => Ops.mul

/-- Draw `k` challenges. -/
def drawN (k : UInt64) (t : T) : T :=
  if h : 0 < k then drawN (k - 1) (RecvOps.draw (H := H) t) else t
termination_by k.toNat
decreasing_by exact pred_lt h

/-- `p(r)` for the round `p = c0 + (claim + c2) X + c2 X^2`, `p(0) + p(1) = claim` in
characteristic two (`ClaimBatchC.roundNext`). -/
@[inline] def roundNext (claim c0 c2 r : H) : H := c0 ⊞ r ⊠ ((claim ⊞ c2) ⊞ r ⊠ c2)

/-- `k` degree-two rounds of message `1` from the claim on top of `t`: per round `c0 c2 r` and
the next claim, pushed (`ClaimBatchC.rounds`). -/
def rounds (k : UInt64) (t : T) : T :=
  if h : 0 < k then
    let t3 := RecvOps.draw (H := H) (RecvOps.recv (H := H) t 1 2)
    let L := Ops.len (H := H) t3
    rounds (k - 1) (Ops.push t3 (roundNext (top (H := H) t) (Ops.get t3 (L - 3)) (Ops.get t3 (L - 2)) (Ops.get t3 (L - 1))))
  else t
termination_by k.toNat
decreasing_by exact pred_lt h

/-- Block `i`'s offset and variables. -/
@[inline] def blkOff (bw i : UInt64) : UInt64 := rd H (bw + 2 * i)
@[inline] def blkVars (bw i : UInt64) : UInt64 := rd H (bw + 2 * i + 1)

/-- Every block from `i` has at most `n` variables. -/
def blocksOk (n bw nB i : UInt64) : Bool :=
  if _h : i < nB then blkVars (H := H) bw i ≤ n && blocksOk n bw nB (i + 1) else true
termination_by (nB - i).toNat
decreasing_by exact sub_succ_lt _h

/-- The words and blocks are ones the code evaluates exactly. -/
@[inline] def recvOk (bw nB : UInt64) : Bool :=
  muOf H < 64 && rd H 0 < 64 && nB < pow2 32 && blocksOk (H := H) (rd H 0) bw nB 0

/-- `acc + Σ_{i ≤ j < nB} x_(sb + j)`, `x` the scratch entries below `t`. -/
def sumFrom (t : T) (sb nB i : UInt64) (acc : H) : H :=
  if _h : i < nB then sumFrom t sb nB (i + 1) (acc ⊞ Ops.get t (sb + i)) else acc
termination_by (nB - i).toNat
decreasing_by exact sub_succ_lt _h

/-- From block `i`: push its share (entry `sb + i`), run its rounds and receive its value. Block
`i` takes `4 v + 2` entries: the share, four per round, the value. -/
def recvBlocks (sb bw nB i : UInt64) (t : T) : T :=
  if _h : i < nB then
    let t1 := Ops.push t (Ops.get (H := H) t (sb + i))
    recvBlocks sb bw nB (i + 1) (RecvOps.recv (H := H) (rounds (H := H) (blkVars (H := H) bw i) t1) 2 1)
  else t
termination_by (nB - i).toNat
decreasing_by exact sub_succ_lt _h

/-- From block `i`, whose entries start at `p` and whose challenges at coordinate `pb`: check that
its last claim is its value times `W~(ρ_B ‖ sel_B)`. A scratch list of `2^58` entries or more fails
the evaluation before a weight is evaluated, which keeps every token exact: one evaluation pushes
fewer than `2^61` entries (`WiringCEval.evalAt_weight_eq`). -/
def checkBlocks (mu n bw nB i p pb : UInt64) (t : T) : T :=
  if _h : i < nB then
    if Ops.len (H := H) t < pow2 58 then
      let v := blkVars (H := H) bw i
      let sel := shr (blkOff (H := H) bw i) v
      let claim : H := Ops.get t (p + 4 * v)
      let value : H := Ops.get t (p + 4 * v + 1)
      let t1 := evalAt (H := Focus H mu pb v sel) false t mu n
      let w : H := top (H := Focus H mu pb v sel) t1
      checkBlocks mu n bw nB (i + 1) (p + 4 * v + 2) (pb + v) (RecvOps.assertZero t1 (claim ⊞ value ⊠ w))
    else RecvOps.assertZero t (one : H)
  else t
termination_by (nB - i).toNat
decreasing_by exact sub_succ_lt _h

/-- From block `i`, whose entries start at `p`: push its value. -/
def pushValues (bw nB i p : UInt64) (t : T) : T :=
  if _h : i < nB then
    let v := blkVars (H := H) bw i
    pushValues bw nB (i + 1) (p + 4 * v + 2) (Ops.push t (Ops.get (H := H) t (p + 4 * v + 1)))
  else t
termination_by (nB - i).toNat
decreasing_by exact sub_succ_lt _h

/-- The wiring's receiver (above). -/
def receive (t : T) (bw nB : UInt64) : T :=
  if !recvOk (H := H) bw nB then RecvOps.assertZero t (one : H) else
  let mu := muOf H
  let n := rd H 0
  let t1 := drawN (H := H) mu t
  let sb := Ops.len (H := H) t1
  let t2 := RecvOps.recv (H := H) t1 0 nB
  let t3 := evalAt (H := H) true t2 mu 0
  let t4 := RecvOps.assertZero t3 (sumFrom t3 sb nB 0 (top (H := H) t3))
  let p := Ops.len (H := H) t4
  let t5 := recvBlocks (H := H) sb bw nB 0 t4
  pushValues (H := H) bw nB 0 p (checkBlocks (H := H) mu n bw nB 0 p mu t5)

end recv

/-! ## Exports -/

/-- `strideSum` for the evaluation `cx`: the token after it; the result is the last entry. -/
@[export sw_stride_sum] def strideSumC (cx t zb K wb n base stride count : UInt64) : UInt64 :=
  strideSum (H := Hd cx) (T := Tk cx) t zb K wb n base stride count

/-- `bitRun` for the evaluation `cx`. -/
@[export sw_bit_run] def bitRunC (cx t rbb wb B lo width : UInt64) : UInt64 :=
  bitRun (H := Hd cx) (T := Tk cx) t rbb wb B lo width

/-- `stridedSide` for the evaluation `cx`. -/
@[export sw_strided_side] def stridedSideC (cx t rkb K rbb B wb n start stride count width : UInt64) : UInt64 :=
  stridedSide (H := Hd cx) (T := Tk cx) t rkb K rbb B wb n start stride count width

/-- The number of challenges the statement's wiring draws (`muOf`); 255 when its blocks cannot
be placed. `cx` supplies the statement's words. -/
@[export sw_wiring_mu] def wiringMuC (cx : UInt64) : UInt64 := muOf (Hd cx)

/-- Whether the statement's words are ones the code reads exactly (`wordsOk`). `cx` supplies the
words. -/
@[export sw_words_ok] def wordsOkC (cx : UInt64) : Bool := wordsOk (Hd cx)

/-- `W~(ρ)` of the statement's wiring for the evaluation `cx`: the token after it; the result is
the last entry. -/
@[export sw_wiring_weight] def wiringWeightC (cx t mu n : UInt64) : UInt64 :=
  evalAt (H := Hd cx) (T := Tk cx) false t mu n

/-- The target of the statement's wiring for the evaluation `cx`. -/
@[export sw_wiring_target] def wiringTargetC (cx t mu : UInt64) : UInt64 :=
  evalAt (H := Hd cx) (T := Tk cx) true t mu 0

/-- The wiring's receiver for the evaluation `cx` (`receive`): the blocks from word `bw`, `nB` of
them; the token after it. -/
@[export sw_wiring_receive] def wiringReceiveC (cx t bw nB : UInt64) : UInt64 :=
  receive (H := Hd cx) (T := Tk cx) t bw nB

end Dsig.Verifier.WiringC
