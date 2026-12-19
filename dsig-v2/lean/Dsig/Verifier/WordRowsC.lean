/-! # The slab word rows' public weights, as scalar code

The step weight and the constant offset of a word system (`Dsig.Verifier.WordRowsSpec`,
`WordSys.weight` and `WordSys.constSum`) in the closed forms of
`Dsig.Verifier.WordRowsBlocks` (`flatAt`, `Block.weightAt`, `flatConstAt`, `Block.constAt`),
written so that `lean -c` turns them into C that needs no Lean runtime, as
`Dsig.Verifier.WiringC` is: every value a `UInt64`, every loop a tail call, field elements
handles that the operations of `Ops` combine, results pushed on a scratch list that only grows.
`dsig-slab` compiles this module with `lean-c-link` (`build.rs`) and supplies the operations
(`wr_mul`, ..., `wr_get`, `src/word_rows_lean.rs`).

The module imports nothing beyond the prelude. The operations are `WiringC`'s, with the same
names and meanings, and one more: `strideSum t zb K wb n base stride count` pushes
`Σ_{k < count} eq(z, k) · eq(w, base + k · stride)` (`WiringSums.strideSum`). Its
implementation is the compiled `WiringC.strideSum` on the same arena (`sw_stride_sum`), which
`Dsig.Verifier.WiringCSound.strideSum_eq` proves equal to that sum; so the carry automaton over
a block's instances has one definition. `blockRefs` takes it at every count: the sum term by term
would cost fewer arena operations in the native run but never records fewer products in the
recording instance (measured in `WordRowsCRows`' last section), so no count is cheaper in both.

## The statement's words

| word | field |
|---|---|
| 0 | `wordCount` |
| 1 | `nOps`: the distinct packed shifts |
| 2 | `f`: the flat rows |
| 3 | `nB`: the blocks |
| 4, 5, 6 | the offsets of the shifts, the flat rows' table and the block records |
| 7 | `lanes`: the lane variables of the receiver (`0` for `WordAndCo`; `SimdWordAndCo`'s `lane_vars`) |
| 8 | where the linear rows' statement starts, `0` when there is none: a second system over the same words, laid out as this one with its offsets its own (`Shifted`) |

* shifts: `nOps` packed `ShiftOp`s; a term names its shift by its index here.
* the flat rows' table at `a`: `[n, oC, oO, oT]`, then side `s` of row `i` has the constant
  `w[oC + 3 i + s]` and the terms `oO[3 i + s] ≤ k < oO[3 i + s + 1]`, term `k` being
  `(w[oT + 2 k], w[oT + 2 k + 1])`: a word and a shift index.
* a block's template at `a`: `[n, oC, oG, oE]`, the constants as above, then its terms grouped by
  code: code `c`'s are the entries `oG[c] ≤ e < oG[c + 1]`, entry `e` being three words at
  `oE + 3 e`: its row, its side and its shift index (`WordRowsSpec.Entry`, the instance left out).
* block `b`: five words at `oBlocks + 5 b`: `count`, `idxBase`, `nRefs`, `oRefs`, and the address of
  its template; ref `c` is three words at `oRefs + 3 c`: kind (`0` affine, `1` index), `off`,
  `stride`. The `.index` refs come first: kinds do not increase with `c` (`wordsOk` checks it), so
  the constant offset's scan of the `.index` codes (`indexWAt`) stops at the first affine one. The
  writer numbers a block's codes so (`word_rows_lean::words` renames them consistently in the refs
  and the template, which leaves every weight unchanged).

A template is stored by code, not by row, because the step weight needs each code's coefficient
`Σ_{entries of code c} eq(r_t, row) · side · kernel(shift)` (`refCoeff`), and the constant offset the
`.index` codes' entries (`indexWAt`): grouped, each is one pass over its own entries, so a block
costs its terms once; stored by row, each code's coefficient was a pass over the whole template, a
block's cost its terms times its codes (6.3 s of a block-state EVM circuit's 6.6 s verification).
The grouping is the layout itself, so nothing about it needs checking beyond bounds, and the
scratch list stays append-only (an accumulator table per code would need a writable operation
and its model). `WordRowsCWords.decode` reads a template's row `i`, side `s` as the entries of that
row and side, code by code.

## The point

For the step weight: `r_j` (coordinates `0 .. 6`), `r_i` (`6 .. 6 + rv`), `ρ_j` (`6 + rv ..
12 + rv`), `ρ_w` (`wv` coordinates from `12 + rv`), then the three side weights. For the constant
offset: `r_j`, `r_i`, then the side weights (from `6 + rv`). For the row weight (`rowDotAt`,
`WordSys.rowDot`): `τ_i` (`0 .. rv`), then `r_i` (`rv .. 2 rv`).

## The placement

Item `0` is the flat rows (`ceil_log2 f` variables, when `f > 0`), item `1 + b` block `b`
(`ceil_log2 T + ceil_log2 count`, when both are nonzero); `walk` (one definition for the three
values, each item's value pushed by a function the entry point passes) visits them by variables
descending and in order within a level, each at the running cursor, which is
`WordRowsSpec.WordSys.placed` (`List.mergeSort` is stable).
-/

namespace Dsig.Verifier.WordRowsC

set_option autoImplicit false

@[extern "wr_mul", never_extract] opaque cMul : UInt64 → UInt64 → UInt64 → UInt64
@[extern "wr_add", never_extract] opaque cAdd : UInt64 → UInt64 → UInt64 → UInt64
@[extern "wr_zero", never_extract] opaque cZero : UInt64 → UInt64
@[extern "wr_one", never_extract] opaque cOne : UInt64 → UInt64
@[extern "wr_coord", never_extract] opaque cCoord : UInt64 → UInt64 → UInt64
@[extern "wr_eq", never_extract] opaque cEq : UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "wr_word", never_extract] opaque cWord : UInt64 → UInt64 → UInt64
@[extern "wr_push", never_extract] opaque cPush : UInt64 → UInt64 → UInt64 → UInt64
@[extern "wr_get", never_extract] opaque cGet : UInt64 → UInt64 → UInt64 → UInt64
@[extern "wr_is_zero", never_extract] opaque cIsZero : UInt64 → UInt64 → Bool
@[extern "wr_add_eq_mul", never_extract]
opaque cAddEqMul : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "wr_stride_sum", never_extract]
opaque cStrideSum : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
  UInt64 → UInt64

/-- The operations the code is written over: handles `H`, scratch tokens `T`. -/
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
  strideSum : T → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → T

/-- A handle of the evaluation whose state the caller passes as `cx`. -/
def Hd (_ : UInt64) : Type := UInt64

/-- A scratch token of that evaluation: the scratch list's length. -/
def Tk (_ : UInt64) : Type := UInt64

instance instHd (cx : UInt64) : Ops (Hd cx) (Tk cx) :=
  ⟨cMul cx, cAdd cx, cZero cx, cOne cx, cCoord cx, cEq cx, cWord cx, cPush cx, cGet cx, fun t => t,
    cIsZero cx, cAddEqMul cx, cStrideSum cx⟩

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

/-- `loop` over the indices from `i` up to the first `j` with `p j` false. -/
@[specialize] def loopWhile {α : Type} (n : UInt64) (p : UInt64 → Bool) (f : α → UInt64 → α) (i : UInt64)
    (acc : α) : α :=
  if h : i < n then (if p i then loopWhile n p f (i + 1) (f acc i) else acc) else acc
termination_by (n - i).toNat
decreasing_by exact sub_succ_lt h

/-- Bit `u` of `x`. -/
@[inline] def bit (x u : UInt64) : Bool := u < 64 && (x >>> u) &&& 1 == 1

/-- `2 ^ l` for `l < 64`. -/
@[inline] def pow2 (l : UInt64) : UInt64 := 1 <<< l

/-- `ceil_log2`. -/
@[inline] def clog (x : UInt64) : UInt64 := if x ≤ 1 then 0 else UInt64.log2 (x - 1) + 1

/-- `Dsig.Sheetpan.rsmSrc` with `64` for `none`. -/
@[inline] def rsmSrc (op dst period : UInt64) : UInt64 :=
  if (dst + 64 - op / 1048576 % 64) % period ≤ op / 67108864 % 64 then
    (min (dst + op / 16384 % 64) 63 + op / 256 % 64) % 64
  else 64

/-- `ShiftOp::unpack` then `ShiftOp::src_bit` (`Dsig.Sheetpan.srcBit`), `64` for none. -/
@[inline] def srcBit (op dst : UInt64) : UInt64 :=
  let tag := op % 256
  let s := (op / 256) % 256
  let hi := op / 65536
  if tag == 0 then (if op == 0 then dst else 64)
  else if tag == 1 then (if hi == 0 && dst ≥ s then dst - s else 64)
  else if tag == 2 then (if hi == 0 && dst + s < 64 then dst + s else 64)
  else if tag == 3 then (if hi == 0 then min (dst + min s 63) 63 else 64)
  else if tag == 4 then (if hi == 0 then dst / 32 * 32 + (dst % 32 + s % 32) % 32 else 64)
  else if tag == 5 then (if hi == 0 then (dst + s % 64) % 64 else 64)
  else if tag == 6 then (if hi == 0 && dst % 32 ≥ s then dst / 32 * 32 + dst % 32 - s else 64)
  else if tag == 7 then (if hi == 0 && dst % 32 + s < 32 then dst / 32 * 32 + dst % 32 + s else 64)
  else if tag == 8 then
    if hi ≥ 8 || (dst ≥ 32) != bit hi 1 then 64
    else
      let lane := dst % 32
      if bit hi 2 && lane == 0 then 64
      else
        let lane := if bit hi 2 then lane - 1 else lane
        (lane + s % 32) % 32 + (if bit hi 0 then 32 else 0)
  else if 128 ≤ tag && tag ≤ 134 && op < 4294967296 then rsmSrc op dst (1 <<< (tag - 128))
  else 64

section ops

variable {H T : Type} [Ops H T]

local infixl:65 " ⊞ " => Ops.add
local infixl:70 " ⊠ " => Ops.mul

@[inline] def zero : H := Ops.zero
@[inline] def one : H := Ops.one

/-- `a ⊠ b`, skipping the product, and `b`, when `a` is zero. -/
@[inline] def mulz (a b : H) : H := if Ops.isZero a then zero else a ⊠ b

/-- The last entry of the scratch list. -/
@[inline] def top (t : T) : H := Ops.get t (Ops.len (H := H) t - 1)

/-- `Σ_{i < n} f i`. -/
@[inline] def sum (n : UInt64) (f : UInt64 → H) : H := loop n (fun acc i => acc ⊞ f i) 0 zero

/-- `Σ_{i < n, p i} f i`. -/
@[inline] def sumIf (n : UInt64) (p : UInt64 → Bool) (f : UInt64 → H) : H :=
  loop n (fun acc i => if p i then acc ⊞ f i else acc) 0 zero

/-- `Σ_{k < n} g k · eq(bV .. bV + kV, k)`. -/
@[inline] def sumEq (n bV kV : UInt64) (g : UInt64 → H) : H :=
  loop n (fun acc k => Ops.addEqMul acc (g k) bV kV k) 0 zero

/-- Word `i` of the statement. -/
@[inline] def rd (H : Type) {T : Type} [Ops H T] (i : UInt64) : UInt64 := Ops.word H i

/-! ## Rows -/

/-- `Σ_{bit j of v} eq(r_j, j)`: the bits of a constant word (`WordRowsSpec.opBits 0`). -/
@[inline] def bitsOf (v : UInt64) : H := sumIf 64 (fun j => bit v j) fun j => Ops.eq 0 6 j

/-- `shift_bilinear`: `Σ_{dst} eq(r_j, dst) · eq(ρ_j, srcBit op dst)` (`WordRowsSpec.kernel`). -/
@[inline] def kernelAt (op hb : UInt64) : H :=
  sumIf 64 (fun dst => srcBit op dst < 64) fun dst => Ops.eq 0 6 dst ⊠ Ops.eq hb 6 (srcBit op dst)

/-- The bit profile of a shift at `src`: `Σ_{srcBit op dst = src} eq(r_j, dst)`
(`WordRowsBlocks.srcW`). -/
@[inline] def srcWAt (op src : UInt64) : H :=
  sumIf 64 (fun dst => srcBit op dst == src) fun dst => Ops.eq 0 6 dst

/-- Fold `step` over the terms of side `s` of row `i` of the row table at `a`. -/
@[specialize] def sideFold (a i s : UInt64) (step : H → UInt64 → H) : H :=
  let oO := rd H (a + 2)
  let lo := rd H (oO + 3 * i + s)
  loop (rd H (oO + 3 * i + s + 1) - lo) (fun acc k => step acc (lo + k)) 0 zero

/-- `Σ_s side_s · (side s's fold)`, the side weights at coordinates `sb ..` (`rowSum`). -/
@[specialize] def rowFold (sb a i : UInt64) (step : H → UInt64 → H) : H :=
  sum 3 fun s => mulz (Ops.coord (sb + s)) (sideFold a i s step)

/-- `Σ_s side_s · bitsOf (constant of side s)` (`rowConst`). -/
@[inline] def rowConstAt (sb a i : UInt64) : H :=
  sum 3 fun s => mulz (Ops.coord (sb + s)) (bitsOf (rd H (rd H (a + 1) + 3 * i + s)))

/-- The word of term `k` of the flat rows' table at `a`. -/
@[inline] def termWord (H : Type) {T : Type} [Ops H T] (a k : UInt64) : UInt64 := rd H (rd H (a + 3) + 2 * k)

/-- The shift index of term `k`. -/
@[inline] def termOp (H : Type) {T : Type} [Ops H T] (a k : UInt64) : UInt64 := rd H (rd H (a + 3) + 2 * k + 1)

/-! ## The placement -/

/-- The variables of item `j`; 255 when it is not placed. -/
@[inline] def itemVars (H : Type) {T : Type} [Ops H T] (j : UInt64) : UInt64 :=
  if j == 0 then (let f := rd H 2; if f == 0 then 255 else clog f)
  else
    let r := rd H 6 + 5 * (j - 1)
    let count := rd H r
    let n := rd H (rd H (r + 4))
    if count != 0 && n != 0 then clog n + clog count else 255

/-- The row space the items take from `j` on, added to `acc`; `2^64 - 1` when an item has more
than 56 variables or the sum passes `2^56` (`RowLayout` refuses those). -/
def sizeFrom (H : Type) {T : Type} [Ops H T] (nI j acc : UInt64) : UInt64 :=
  if _hj : j < nI then
    let v := itemVars H j
    sizeFrom H nI (j + 1)
      (if v == 255 then acc
       else if acc == 0xFFFFFFFFFFFFFFFF || v > 56 || acc + pow2 v > pow2 56 then 0xFFFFFFFFFFFFFFFF
       else acc + pow2 v)
  else acc
termination_by (nI - j).toNat
decreasing_by exact sub_succ_lt _hj

/-- The row variables `rv` (`WordRowsSpec.WordSys.rowVars`); 255 when the items cannot be placed. -/
def rowVarsOf (H : Type) {T : Type} [Ops H T] : UInt64 :=
  let size := sizeFrom H (1 + rd H 3) 0 0
  if size == 0xFFFFFFFFFFFFFFFF then 255 else clog size

/-- The largest item variables from `j` on, at least `acc`. -/
def maxFrom (H : Type) {T : Type} [Ops H T] (nI j acc : UInt64) : UInt64 :=
  if h : j < nI then
    let v := itemVars H j
    maxFrom H nI (j + 1) (if v != 255 && v > acc then v else acc)
  else acc
termination_by (nI - j).toNat
decreasing_by exact sub_succ_lt h

/-- The next level below `v` after an item of variables `x`. -/
@[inline] def nextLevel (v x nxt : UInt64) : UInt64 :=
  if x < v && (nxt == v || nxt < x) then x else nxt

/-! ## The step weight -/

/-- Push the kernel of every listed shift at the inner point's bits `hb ..`. -/
@[specialize] def kernels (t : T) (hb : UInt64) : T :=
  loop (rd H 1) (fun (t' : T) o => Ops.push t' (kernelAt (rd H (rd H 4 + o)) hb : H)) 0 t

/-- The flat rows' step weight (`flatAt`), kernels from `kb`. -/
@[specialize] def flatWeight (t : T) (kb rv wb wv sb base : UInt64) : H :=
  let a := rd H 5
  let tv := clog (rd H 2)
  let hi : H := Ops.eq (6 + tv) (rv - tv) (base >>> tv)
  mulz hi (sumEq (rd H 2) 6 tv fun i => rowFold sb a i fun acc k =>
    Ops.addEqMul acc (Ops.get t (kb + termOp H a k)) wb wv (termWord H a k))

/-- Fold `step` from `acc` over the entries of code `c` of the template at `a`, each given by its
address. -/
@[specialize] def groupFold (a c : UInt64) (step : H → UInt64 → H) (acc : H) : H :=
  let oG := rd H (a + 2)
  let lo := rd H (oG + c)
  loop (rd H (oG + c + 1) - lo) (fun acc k => step acc (rd H (a + 3) + 3 * (lo + k))) 0 acc

/-- `acc + side · v · eq(r_t, row)` for the entry at `e`, the side weights at `sb ..`, `r_t` the
`tv` coordinates from `6`. -/
@[inline] def entryAdd (sb tv e : UInt64) (acc v : H) : H :=
  Ops.addEqMul acc (Ops.coord (sb + rd H (e + 1)) ⊠ v) 6 tv (rd H e)

/-- `refCoeff c`: the template's entries of code `c`, each its kernel weighted by row and side. -/
@[specialize] def refCoeff (t : T) (kb sb a tv c : UInt64) : H :=
  groupFold a c (fun acc e => entryAdd sb tv e acc (Ops.get t (kb + rd H (e + 2)))) zero

/-- `Σ_{c ≥ c0} refSum c · refCoeff c` over the block's affine codes, added to `acc`; push it. A
scratch list of `2 ^ 58` entries or more stops the sum before its next strided sum (one strided
sum pushes fewer than `2 ^ 40` entries, `WordRowsCSound.strideSum_ext`), so the scratch list stays
below `2 ^ 59` entries and every token is exact; `receive` refuses such a run. -/
def blockRefs (t : T) (kb wb wv sb r a tv iv count nRefs oRefs c : UInt64) (acc : H) : T :=
  if h : c < nRefs then
    if rd H (oRefs + 3 * c) == 0 then
      if Ops.len (H := H) t < pow2 58 then
        let t1 := Ops.strideSum (H := H) t (6 + tv) iv wb wv (rd H (oRefs + 3 * c + 1))
          (rd H (oRefs + 3 * c + 2)) count
        blockRefs t1 kb wb wv sb r a tv iv count nRefs oRefs (c + 1)
          (acc ⊞ mulz (top t1) (refCoeff t1 kb sb a tv c))
      else Ops.push t acc
    else blockRefs t kb wb wv sb r a tv iv count nRefs oRefs (c + 1) acc
  else Ops.push t acc
termination_by (nRefs - c).toNat
decreasing_by all_goals exact sub_succ_lt h

/-- Push block `b`'s step weight (`Block.weightAt`), placed at `base`. -/
@[specialize] def blockWeight (t : T) (kb rv wb wv sb b base : UInt64) : T :=
  let r := rd H 6 + 5 * b
  let a := rd H (r + 4)
  let tv := clog (rd H a)
  let iv := clog (rd H r)
  let hi : H := Ops.eq (6 + tv + iv) (rv - (tv + iv)) (base >>> (tv + iv))
  if Ops.isZero hi then Ops.push t (zero : H)
  else
    let t1 := blockRefs (H := H) t kb wb wv sb r a tv iv (rd H r) (rd H (r + 2)) (rd H (r + 3)) 0 zero
    Ops.push t1 (hi ⊠ top t1)

/-! ## The constant offset -/

/-- Push `P[o][src]` for every listed shift `o` and bit `src < 64`. -/
@[specialize] def profiles (t : T) : T :=
  loop (64 * rd H 1) (fun (t' : T) i => Ops.push t' (srcWAt (rd H (rd H 4 + i / 64)) (i % 64) : H)) 0 t

/-- The flat rows' constant offset (`flatConstAt`). -/
@[inline] def flatConst (rv sb base : UInt64) : H :=
  let a := rd H 5
  let tv := clog (rd H 2)
  let hi : H := Ops.eq (6 + tv) (rv - tv) (base >>> tv)
  mulz hi (sumEq (rd H 2) 6 tv fun i => rowConstAt sb a i)

/-- `Σ_{x < count} eq(z, x)` with `z` the `iv` coordinates from `zb` (`eqPrefixSum`): the strict
prefix below `count < 2^iv`, high bits first, as `eqPrefixRun`. -/
def prefRun (zb count k : UInt64) (pre acc : H) : H :=
  if h : 0 < k then
    let z : H := Ops.coord (zb + (k - 1))
    if bit count (k - 1) then prefRun zb count (k - 1) (pre ⊠ z) (acc ⊞ pre ⊠ (one ⊞ z))
    else prefRun zb count (k - 1) (pre ⊠ (one ⊞ z)) acc
  else acc
termination_by k.toNat
decreasing_by all_goals exact (by
  have := UInt64.lt_iff_toNat_lt.1 h
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp at this ⊢; omega))]
  simp; omega)

@[inline] def eqPrefix (zb iv count : UInt64) : H :=
  if count == 0 then zero else if count == pow2 iv then one else prefRun zb count iv one zero

/-- The carry `s >>> 1` and the emitted bit `s &&& 1` of a bit sum `s`. -/
@[inline] def emit (s : UInt64) (a w bw : H) : H := if s &&& 1 == 1 then a ⊞ w ⊠ bw else a

/-- One cell of the full-cube index automaton's next row: carry `nc`, the weights (`wantW`) or
the sums; `r0`, `r1` the instance bit's weights (`one`, `zero` past the instance bits). -/
@[inline] def fullCell (nc bk : UInt64) (r0 r1 w0 w1 a0 a1 bw : H) (wantW : Bool) : H :=
  let cell (c u : UInt64) (ru w a : H) : H :=
    let s := bk + c + u
    if s >>> 1 == nc then (if wantW then ru ⊠ w else ru ⊠ emit s a w bw) else zero
  cell 0 0 r0 w0 a0 ⊞ cell 0 1 r1 w0 a0 ⊞ cell 1 0 r0 w1 a1 ⊞ cell 1 1 r1 w1 a1

/-- `evalIndexBitSumWeighted` at `count = 2^iv`: the two-carry automaton over the 64 bits of
`base + x`, instance bits `z` from `zb`, bit weights from scratch entry `pb`. -/
def indexFullRun (t : T) (zb iv base pb k : UInt64) (w0 w1 a0 a1 : H) : H :=
  if h : k < 64 then
    let bk := if bit base k then 1 else 0
    let bw : H := Ops.get t (pb + k)
    let r1 : H := if k < iv then Ops.coord (zb + k) else zero
    let r0 : H := if k < iv then one ⊞ r1 else one
    indexFullRun t zb iv base pb (k + 1)
      (fullCell 0 bk r0 r1 w0 w1 a0 a1 bw true) (fullCell 1 bk r0 r1 w0 w1 a0 a1 bw true)
      (fullCell 0 bk r0 r1 w0 w1 a0 a1 bw false) (fullCell 1 bk r0 r1 w0 w1 a0 a1 bw false)
  else a0 ⊞ a1
termination_by (64 - k).toNat
decreasing_by exact sub_succ_lt h

/-- The comparison class after an instance bit `u` against the count's bit `cb`: below (`false`)
when `u < cb`, at or past (`true`) when `u > cb`, unchanged otherwise. -/
@[inline] def cmpNext (u cb : UInt64) (cmp : Bool) : Bool := if u < cb then false else if u > cb then true else cmp

/-- One cell `(nc, ncmp)` of the general index automaton's next row. -/
@[inline] def genCell (nc : UInt64) (ncmp : Bool) (bk cb : UInt64) (r0 r1 : H)
    (wl0 wl1 wg0 wg1 al0 al1 ag0 ag1 bw : H) (wantW : Bool) (past : Bool) : H :=
  let cell (c u : UInt64) (cmp : Bool) (ru w a : H) : H :=
    let s := bk + c + u
    if s >>> 1 == nc && (if past then cmp == ncmp else cmpNext u cb cmp == ncmp) then
      (if wantW then ru ⊠ w else ru ⊠ emit s a w bw)
    else zero
  cell 0 0 false r0 wl0 al0 ⊞ cell 0 1 false r1 wl0 al0 ⊞ cell 1 0 false r0 wl1 al1 ⊞
    cell 1 1 false r1 wl1 al1 ⊞ cell 0 0 true r0 wg0 ag0 ⊞ cell 0 1 true r1 wg0 ag0 ⊞
    cell 1 0 true r0 wg1 ag1 ⊞ cell 1 1 true r1 wg1 ag1

/-- `evalIndexBitSumWeighted` at `count < 2^iv`: carry and comparison class (`l` below the count's
prefix, `g` at or past it). -/
def indexGenRun (t : T) (zb iv base count pb k : UInt64)
    (wl0 wl1 wg0 wg1 al0 al1 ag0 ag1 : H) : H :=
  if h : k < 64 then
    let bk := if bit base k then 1 else 0
    let cb := if bit count k then 1 else 0
    let bw : H := Ops.get t (pb + k)
    let past := !(k < iv)
    let r1 : H := if k < iv then Ops.coord (zb + k) else zero
    let r0 : H := if k < iv then one ⊞ r1 else one
    let g (nc : UInt64) (ncmp wantW : Bool) : H :=
      genCell nc ncmp bk cb r0 r1 wl0 wl1 wg0 wg1 al0 al1 ag0 ag1 bw wantW past
    indexGenRun t zb iv base count pb (k + 1)
      (g 0 false true) (g 1 false true) (g 0 true true) (g 1 true true)
      (g 0 false false) (g 1 false false) (g 0 true false) (g 1 true false)
  else al0 ⊞ al1
termination_by (64 - k).toNat
decreasing_by exact sub_succ_lt h

@[inline] def indexAuto (t : T) (zb iv base count pb : UInt64) : H :=
  if count == 0 then zero
  else if count == pow2 iv then indexFullRun t zb iv base pb 0 one zero zero zero
  else indexGenRun t zb iv base count pb 0 zero zero one zero zero zero zero zero

/-- `indexW[src]`: the template's `.index` terms' profile at bit `src`, profiles from `pb`. The
`.index` codes come first (`wordsOk`), so the scan stops at the first affine code. -/
@[specialize] def indexWAt (t : T) (pb sb a tv nRefs oRefs src : UInt64) : H :=
  loopWhile nRefs (fun c => rd H (oRefs + 3 * c) == 1) (fun acc c =>
    groupFold a c (fun acc e => entryAdd sb tv e acc (Ops.get t (pb + 64 * rd H (e + 2) + src))) acc) 0 zero

/-- Whether a code of `c ≥ c0` is an `.index` ref. -/
def hasIndex (H : Type) {T : Type} [Ops H T] (oRefs nRefs c : UInt64) : Bool :=
  if h : c < nRefs then rd H (oRefs + 3 * c) == 1 || hasIndex H oRefs nRefs (c + 1) else false
termination_by (nRefs - c).toNat
decreasing_by exact sub_succ_lt h

/-- Push block `b`'s constant offset (`Block.constAt`), profiles from `pb`. -/
@[specialize] def blockConst (t : T) (pb rv sb b base : UInt64) : T :=
  let r := rd H 6 + 5 * b
  let a := rd H (r + 4)
  let count := rd H r
  let tv := clog (rd H a)
  let iv := clog count
  let hi : H := Ops.eq (6 + tv + iv) (rv - (tv + iv)) (base >>> (tv + iv))
  if Ops.isZero hi then Ops.push t (zero : H)
  else
    let base0 : H := sumEq (rd H a) 6 tv fun tr => rowConstAt sb a tr
    let own : H := mulz base0 (eqPrefix (6 + tv) iv count)
    let nRefs := rd H (r + 2)
    let oRefs := rd H (r + 3)
    if hasIndex H oRefs nRefs 0 then
      let wb0 := Ops.len (H := H) t
      let t1 := loop 64 (fun (t' : T) src => Ops.push t' (indexWAt t pb sb a tv nRefs oRefs src : H)) 0 t
      Ops.push t1 (hi ⊠ (own ⊞ indexAuto t1 (6 + tv) iv (rd H (r + 1)) count wb0))
    else Ops.push t (hi ⊠ own)

/-! ## The row weight -/

/-- `Σ_{x < count} eq(a, x) · eq(b, x)`, `a` the `n` coordinates from `ab`, `b` from `bb`, low bit
first (`WordRowsSpec.innerRun`): `s` the sum below `count mod 2^k`, `f` over all `2^k`. -/
def innerRun (ab bb n count k : UInt64) (s f : H) : H :=
  if h : k < n then
    let a : H := Ops.coord (ab + k)
    let b : H := Ops.coord (bb + k)
    let w0 := (one ⊞ a) ⊠ (one ⊞ b)
    let w1 := a ⊠ b
    innerRun ab bb n count (k + 1) (if bit count k then w0 ⊠ f ⊞ w1 ⊠ s else w0 ⊠ s) ((w0 ⊞ w1) ⊠ f)
  else if count == pow2 n then f else s
termination_by (n - k).toNat
decreasing_by exact sub_succ_lt h

/-- `eqInnerPrefix`. -/
@[inline] def innerPrefix (ab bb n count : UInt64) : H := innerRun ab bb n count 0 zero one

/-- Item `j`'s row weight (`WordSys.itemDotAt`) placed at `base`: `τ_i` the `rv` coordinates from
`0`, `r_i` the `rv` from `rv`. -/
@[inline] def itemDot (rv j base : UInt64) : H :=
  if j == 0 then
    let f := rd H 2
    let tv := clog f
    let hi : H := Ops.eq tv (rv - tv) (base >>> tv) ⊠ Ops.eq (rv + tv) (rv - tv) (base >>> tv)
    mulz hi (innerPrefix 0 rv tv f)
  else
    let r := rd H 6 + 5 * (j - 1)
    let count := rd H r
    let n := rd H (rd H (r + 4))
    let tv := clog n
    let iv := clog count
    let v := tv + iv
    let hi : H := Ops.eq v (rv - v) (base >>> v) ⊠ Ops.eq (rv + v) (rv - v) (base >>> v)
    mulz hi (innerPrefix 0 rv tv n ⊠ innerPrefix tv (rv + tv) iv count)

/-! ## What the receiver checks of the words -/

/-- `2 ^ 40`, the bound `WordRowsCWords.WordsOk` puts on every count and offset. -/
@[inline] def big : UInt64 := (1 : UInt64) <<< 40

/-- `p i` for every `i < n`. -/
@[inline] def allBelow (n : UInt64) (p : UInt64 → Bool) : Bool := loop n (fun acc i => acc && p i) 0 true

/-- Side `s` of row `i` of the flat rows' table at `a`: its term range ordered and below `2 ^ 40`,
each term's shift index below `nOps` and its word below `nW`. -/
@[inline] def sideOk (H : Type) {T : Type} [Ops H T] (nOps nW a i s : UInt64) : Bool :=
  let oO := rd H (a + 2)
  let lo := rd H (oO + 3 * i + s)
  let hi := rd H (oO + 3 * i + s + 1)
  lo ≤ hi && hi < big && allBelow (hi - lo) fun k =>
    rd H (rd H (a + 3) + 2 * (lo + k) + 1) < nOps && rd H (rd H (a + 3) + 2 * (lo + k)) < nW

/-- The first `n` rows of the table at `a` (`WordRowsCWords.TableOk`). -/
@[inline] def tableOk (H : Type) {T : Type} [Ops H T] (nOps nW a n : UInt64) : Bool :=
  a < big && n < big && rd H (a + 1) < big && rd H (a + 2) < big && rd H (a + 3) < big &&
    allBelow n fun i => allBelow 3 fun s => sideOk H nOps nW a i s

/-- The template at `a` of `n` rows and `nRefs` codes (`WordRowsCWords.TemplOk`): its header below
`2 ^ 40`, each code's entry range ordered and below `2 ^ 40`, each entry's row below `n`, side below
`3` and shift index below `nOps`. -/
@[inline] def templOk (H : Type) {T : Type} [Ops H T] (nOps nRefs a n : UInt64) : Bool :=
  a < big && n < big && rd H (a + 1) < big && rd H (a + 2) < big && rd H (a + 3) < big &&
    allBelow nRefs fun c =>
      rd H (rd H (a + 2) + c) ≤ rd H (rd H (a + 2) + c + 1) && rd H (rd H (a + 2) + c + 1) < big &&
        allBelow (rd H (rd H (a + 2) + c + 1) - rd H (rd H (a + 2) + c)) fun k =>
          rd H (rd H (a + 3) + 3 * (rd H (rd H (a + 2) + c) + k)) < n &&
            rd H (rd H (a + 3) + 3 * (rd H (rd H (a + 2) + c) + k) + 1) < 3 &&
            rd H (rd H (a + 3) + 3 * (rd H (rd H (a + 2) + c) + k) + 2) < nOps

/-- An `.affine off stride` reference of a block of `count ≥ 1` instances reads words below `wc`:
`off + (count - 1) · stride < wc`, decided without overflow. -/
@[inline] def affineOk (off stride count wc : UInt64) : Bool :=
  off < wc && (count ≤ 1 || stride ≤ (wc - 1 - off) / (count - 1))

/-- `WordRowsCWords.WordsOk`: what makes the index arithmetic over the words exact, what
`WordSystem::validate` requires of word and code bounds (`WordRowsSpec.WordSys.ok`), and a block's
`.index` refs before its affine ones. -/
def wordsOk (H : Type) {T : Type} [Ops H T] : Bool :=
  rd H 1 < big && rd H 3 < big && rd H 4 < big && rd H 6 < big &&
    tableOk H (rd H 1) (rd H 0) (rd H 5) (rd H 2) &&
    allBelow (rd H 3) fun b =>
      rd H (rd H 6 + 5 * b) < big && rd H (rd H 6 + 5 * b + 2) < big && rd H (rd H 6 + 5 * b + 3) < big &&
        rd H (rd H 6 + 5 * b + 4) < big &&
        templOk H (rd H 1) (rd H (rd H 6 + 5 * b + 2)) (rd H (rd H 6 + 5 * b + 4))
          (rd H (rd H (rd H 6 + 5 * b + 4))) &&
        allBelow (rd H (rd H 6 + 5 * b + 2)) fun c =>
          rd H (rd H (rd H 6 + 5 * b + 3) + 3 * c) ≤ 1 &&
            (rd H (rd H (rd H 6 + 5 * b + 3) + 3 * c) == 1 || rd H (rd H 6 + 5 * b) == 0 ||
              affineOk (rd H (rd H (rd H 6 + 5 * b + 3) + 3 * c + 1)) (rd H (rd H (rd H 6 + 5 * b + 3) + 3 * c + 2))
                (rd H (rd H 6 + 5 * b)) (rd H 0)) &&
            (rd H (rd H 6 + 5 * b + 2) ≤ c + 1 ||
              rd H (rd H (rd H 6 + 5 * b + 3) + 3 * c + 3) ≤ rd H (rd H (rd H 6 + 5 * b + 3) + 3 * c))

/-- The word variables `WordSys.wordVars` (`transparent_word_vars`): `ceil_log2` of the word
count. -/
@[inline] def wordVarsOf (H : Type) {T : Type} [Ops H T] : UInt64 := clog (rd H 0)

/-! ## The walk -/

/-- Walk the items in placement order (variables descending, items in order within a level, as
`WordRowsSpec.WordSys.placed`), each at the running `cursor`; `item t j cursor` pushes item `j`'s
value, which is added to `acc`; push the total. -/
@[specialize] def walk (nI : UInt64) (item : T → UInt64 → UInt64 → T) (t : T) (v j nxt cursor : UInt64)
    (acc : H) : T :=
  if h : j < nI then
    let x := itemVars H j
    if x == v then
      let t' := item t j cursor
      walk nI item t' v (j + 1) nxt (cursor + pow2 v) (acc ⊞ top t')
    else walk nI item t v (j + 1) (nextLevel v x nxt) cursor acc
  else if _hv : nxt < v then walk nI item t nxt 0 nxt cursor acc
  else Ops.push t acc
termination_by (v.toNat, (nI - j).toNat)
decreasing_by
  · exact Prod.Lex.right _ (sub_succ_lt h)
  · exact Prod.Lex.right _ (sub_succ_lt h)
  · exact Prod.Lex.left _ _ (UInt64.lt_iff_toNat_lt.1 _hv)

/-- `walk` from the largest level. -/
@[inline] def walkAll (H : Type) {T : Type} [Ops H T] (t : T) (item : T → UInt64 → UInt64 → T) : T :=
  let nI := 1 + rd H 3
  let v := maxFrom H nI 0 0
  walk (H := H) nI item t v 0 v 0 zero

/-- Push the step weight `WordSys.weight` at the point laid out as the module doc says, `rv` the
row variables, `wv` the word variables. -/
@[specialize] def weightAt (t : T) (rv wv : UInt64) : T :=
  let kb := Ops.len (H := H) t
  let wb := 12 + rv
  let sb := 12 + rv + wv
  walkAll H (kernels (H := H) t (6 + rv)) fun t' j c =>
    if j == 0 then Ops.push t' (flatWeight t' kb rv wb wv sb c : H)
    else blockWeight (H := H) t' kb rv wb wv sb (j - 1) c

/-- Push the constant offset `WordSys.constSum` at `r_j`, `r_i` (`rv` coordinates) and the side
weights. -/
@[specialize] def constAt (t : T) (rv : UInt64) : T :=
  let pb := Ops.len (H := H) t
  walkAll H (profiles (H := H) t) fun t' j c =>
    if j == 0 then Ops.push t' (flatConst rv (6 + rv) c : H)
    else blockConst (H := H) t' pb rv (6 + rv) (j - 1) c

/-- Push the row weight `WordSys.rowDot` at `τ_i` (coordinates `0 .. rv`) and `r_i` (`rv .. 2 rv`). -/
@[specialize] def rowDotAt (t : T) (rv : UInt64) : T :=
  walkAll H t fun t' j c => Ops.push t' (itemDot rv j c : H)

end ops

/-! ## The receiver

`receive t` is the whole verifier of the word coprocessors over one system after their header:
`WordAndCo::verify_in` (`lanes = 0`) and `SimdWordAndCo::verify_in` (`2^lanes` lanes of the
system in one segment, word `7`) run it in both modes. The header is the caller's: it absorbs
the system's digest (or nothing, for a system the statement already binds), for the lanes their
count, and the segment's index. That those absorbed bytes and the words evaluated here are one system is a
precondition of the Rust caller, as for `WiringC.receive`; the words are `word_rows_lean::words_lin`
of the system the digest names, split by `WordSystem::split_linear` (`WordRowsSplit.splitLin`,
which loses no false row): the product rows' words, then, when there are any, the linear rows'.

With `n = 6 + rv` (`rv` the row variables, `wv` the word variables, `lv` the lane variables) and
`N = n + lv`, it

* draws `τ` (`N` coordinates: `τ_j`, `τ_i`, then `τ_l`);
* runs the outer zero-check from the claim `0`: `N` rounds of degree three (message `0`, each the
  values at the nodes `0, a, a + 1` with `a = node 2`; the value at `1` is the claim less the value
  at `0`, `sumcheck::decode_round_evals`), the next claim the interpolant at the round's challenge
  (`cubicNext`); the challenges are `r = (r_j, r_i, r_l)`;
* receives the finals `A B C` (message `1`);
* draws the linear rows' point `τ'`, `nL = 6 + rv'` coordinates over their row variables `rv'`
  (none without a linear statement, `linVars`), then `γ`;
* checks `f_outer + (A B + C) · eq(τ_j, r_j) · eq(τ_i, r_i) · eq(τ_l, r_l) = 0`, every row of the
  row space weighed (a row no item places has zero sides), `eq(x, y) = Π (1 + x + y)` in
  characteristic two (`eqJ`, `eqRun`);
* from the target `A + γ B + γ² C + C(r) + γ³ C'(τ')`, the constant offsets `constAt` of the
  product rows at `r` and of the linear rows at `τ'` (the linear statement read through `Shifted`,
  its point through `Focus`), the sides `1, γ, γ²`, runs `6 + wv` rounds of degree two (message
  `2`, each `[c0, c2]`, `roundNext`), whose challenges are `ρ = (ρ_j, ρ_w)`;
* receives the segment's value `v` (message `3`) and checks
  `f_inner + v · (W(r, ρ) + γ³ W'(τ', ρ)) = 0`, the step weights `weightAt` of both statements at
  the sides `1, γ, γ²`; a scratch list of `2 ^ 58` entries or more after them (whose strided sums
  stop there, `blockRefs`) fails the evaluation.

A linear row says `C = 0` (its `A` or `B` side is zero, so its product is): its `C` side's
multilinear extension at the random point `τ'`, with the lanes folded at `r_l`, must be zero, so
the linear rows cost no outer round and the zero-check runs over the product rows alone.

It ends by pushing `v`; the segment's claim is `(ρ ‖ r_l, v)`: the lanes are folded at the outer
point (`Σ_l eq(r_l, l) = 1`, so the inner rounds and the weights are those of one lane). The
point is the challenges in the order drawn: `τ` (coordinates `0 .. N`), `r` (`N .. 2 N`, its lane
part from `N + n`), `τ'` (`2 N .. 2 N + nL`), `γ` (`2 N + nL`), `ρ` (from `2 N + nL + 1`).
Words the evaluator refuses (`wordsOk`, `linOk`), rows that cannot be placed, more than 63 row
variables or more than 64 lane variables fail the evaluation at once. -/

@[extern "wr_recv", never_extract] opaque cRecv : UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "wr_draw", never_extract] opaque cDraw : UInt64 → UInt64 → UInt64
@[extern "wr_assert_zero", never_extract] opaque cAssertZero : UInt64 → UInt64 → UInt64 → UInt64
@[extern "wr_node", never_extract] opaque cNode : UInt64 → UInt64 → UInt64
@[extern "wr_inv", never_extract] opaque cInv : UInt64 → UInt64 → UInt64

/-- The receiver's operations on the transcript, beside the evaluator's (`ClaimBatchC.RecvOps`'s
members of the same names): `recv t tag k` absorbs the next `k` values the prover sent as the
message `tag` and pushes them; `draw t` draws the next challenge, pushes it and appends it to the
point; `assertZero t h` marks the evaluation failed unless `h` is zero, the token unchanged;
`node i` is `Field::domain_node(i)`; `inv h` the inverse of a value the receiver holds in the
clear. -/
class RecvOps (H : Type) (T : outParam Type) extends Ops H T where
  recv : T → UInt64 → UInt64 → T
  draw : T → T
  assertZero : T → H → T
  node : UInt64 → H
  inv : H → H

instance instRecv (cx : UInt64) : RecvOps (Hd cx) (Tk cx) :=
  { instHd cx with
    recv := cRecv cx, draw := cDraw cx, assertZero := cAssertZero cx, node := cNode cx, inv := cInv cx }

theorem pred_lt {k : UInt64} (h : 0 < k) : (k - 1).toNat < k.toNat := by
  have h' : 0 < k.toNat := UInt64.lt_iff_toNat_lt.1 h
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]
  simp; omega

/-- The point a weight is evaluated at inside `receive`, as the evaluator's coordinates: below
`n1` the run's coordinates from `a1`, below `n2` those from `a2`, then `ns ≤ 3` side weights
`1, γ, γ²` (`γ` the run's coordinate `g`), zero past. -/
def Focus (H : Type) (_a1 _n1 _a2 _n2 _g _ns : UInt64) : Type := H

section focus

variable {H T : Type} [Ops H T]

local infixl:65 " ⊞ " => Ops.add
local infixl:70 " ⊠ " => Ops.mul

/-- `x` for a set bit, `1 + x` for a clear one. -/
@[inline] def eqBit (x : H) (b : Bool) : H := if b then x else one ⊞ x

/-- Coordinate `i` of the focused point. -/
@[inline] def focusCoord (a1 n1 a2 n2 g ns i : UInt64) : H :=
  if i < n1 then Ops.coord (a1 + i)
  else if i < n2 then Ops.coord (a2 + (i - n1))
  else if i - n2 < ns then
    (if i - n2 == 0 then one else if i - n2 == 1 then Ops.coord g else Ops.coord g ⊠ Ops.coord g)
  else zero

/-- `acc · Π_{u ≤ j < n} eq(focused coordinate b + j, bit j of i)`, one coordinate at a time. -/
def focusProd (a1 n1 a2 n2 g ns b n i u : UInt64) (acc : H) : H :=
  if _h : u < n then
    focusProd a1 n1 a2 n2 g ns b n i (u + 1)
      (acc ⊠ eqBit (focusCoord (H := H) a1 n1 a2 n2 g ns (b + u)) (bit i u))
  else acc
termination_by (n - u).toNat
decreasing_by exact sub_succ_lt _h

/-- The coordinates `b .. b + n` lie below `n1`. -/
@[inline] def inLow (n1 b n : UInt64) : Bool := n ≤ n1 && b ≤ n1 - n

/-- The coordinates `b .. b + n` lie in `n1 .. n2`. -/
@[inline] def inHigh (n1 n2 b n : UInt64) : Bool := n1 ≤ b && b ≤ n2 && n ≤ n2 - b

/-- `eq` of the focused coordinates `b .. b + n` at `i`: the run's `eq` for a run inside one piece,
else coordinate by coordinate. -/
@[inline] def focusEq (a1 n1 a2 n2 g ns b n i : UInt64) : H :=
  if inLow n1 b n then Ops.eq (a1 + b) n i
  else if inHigh n1 n2 b n then Ops.eq (a2 + (b - n1)) n i
  else focusProd (H := H) a1 n1 a2 n2 g ns b n i 0 one

/-- `a + h · eq(focused b .. b + n, i)`, by the run's fused `addEqMul` inside one piece. -/
@[inline] def focusAddEqMul (a1 n1 a2 n2 g ns : UInt64) (a h : H) (b n i : UInt64) : H :=
  if inLow n1 b n then Ops.addEqMul a h (a1 + b) n i
  else if inHigh n1 n2 b n then Ops.addEqMul a h (a2 + (b - n1)) n i
  else a ⊞ h ⊠ focusProd (H := H) a1 n1 a2 n2 g ns b n i 0 one

/-- `strideSum` at the focused point: the run's (the compiled `WiringC.strideSum`) when the
instance bits lie in the first piece and the position bits in the second, as the step weight
reads them; any other call term by term. -/
@[inline] def focusStrideSum (a1 n1 a2 n2 g ns : UInt64) (t : T) (zb K wb n base stride count : UInt64) : T :=
  if inLow n1 zb K && inHigh n1 n2 wb n then
    Ops.strideSum (H := H) t (a1 + zb) K (a2 + (wb - n1)) n base stride count
  else
    Ops.push t (sum count fun k =>
      mulz (focusEq (H := H) a1 n1 a2 n2 g ns wb n (base + k * stride)) (focusEq a1 n1 a2 n2 g ns zb K k))

/-- The operations at the focused point: the run's, with `coord`, `eq`, `addEqMul` and
`strideSum` reading the focused coordinates. -/
instance instFocus (a1 n1 a2 n2 g ns : UInt64) : Ops (Focus H a1 n1 a2 n2 g ns) T where
  mul a b := (Ops.mul (H := H) a b : H)
  add a b := (Ops.add (H := H) a b : H)
  zero := (Ops.zero : H)
  one := (Ops.one : H)
  coord i := (focusCoord (H := H) a1 n1 a2 n2 g ns i : H)
  eq b n i := (focusEq (H := H) a1 n1 a2 n2 g ns b n i : H)
  word i := Ops.word H i
  push t h := Ops.push (H := H) t h
  get t i := (Ops.get (H := H) t i : H)
  len t := Ops.len (H := H) t
  isZero h := Ops.isZero (H := H) h
  addEqMul a h b n i := (focusAddEqMul (H := H) a1 n1 a2 n2 g ns a h b n i : H)
  strideSum t zb K wb n base stride count := focusStrideSum (H := H) a1 n1 a2 n2 g ns t zb K wb n base stride count

end focus

/-- The statement read from word `b` on: word `i` is word `b + i`. The linear rows' statement
(word `8`) is a word system in the same layout from there, its offsets its own. -/
def Shifted (H : Type) (_b : UInt64) : Type := H

section shifted

variable {H T : Type} [Ops H T]

/-- The operations of `H` with every word read `b` further on. -/
instance instShifted (b : UInt64) : Ops (Shifted H b) T where
  mul a c := (Ops.mul (H := H) a c : H)
  add a c := (Ops.add (H := H) a c : H)
  zero := (Ops.zero : H)
  one := (Ops.one : H)
  coord i := (Ops.coord i : H)
  eq c n i := (Ops.eq c n i : H)
  word i := Ops.word H (b + i)
  push t h := Ops.push (H := H) t h
  get t i := (Ops.get (H := H) t i : H)
  len t := Ops.len (H := H) t
  isZero h := Ops.isZero (H := H) h
  addEqMul a h c n i := (Ops.addEqMul a h c n i : H)
  strideSum t zb K wb n base stride count := Ops.strideSum (H := H) t zb K wb n base stride count

end shifted

section recv

variable {H T : Type} [RecvOps H T]

local infixl:65 " ⊞ " => Ops.add
local infixl:70 " ⊠ " => Ops.mul

/-- Draw `k` challenges. -/
def drawN (k : UInt64) (t : T) : T :=
  if h : 0 < k then drawN (k - 1) (RecvOps.draw (H := H) t) else t
termination_by k.toNat
decreasing_by exact pred_lt h

/-- `p(r)` for the round of degree three whose values at the nodes `0, 1, a, a + 1` are `m0`,
`claim + m0`, `m1`, `m2` (`poly::interpolate_at`): in characteristic two every Lagrange
denominator is `a (a + 1)`, whose inverse is `c`. -/
@[inline] def cubicNext (c a claim m0 m1 m2 r : H) : H :=
  let r1 := r ⊞ one
  let ra := r ⊞ a
  let ra1 := ra ⊞ one
  c ⊠ (m0 ⊠ (r1 ⊠ (ra ⊠ ra1)) ⊞ (claim ⊞ m0) ⊠ (r ⊠ (ra ⊠ ra1)) ⊞ m1 ⊠ (r ⊠ (r1 ⊠ ra1))
    ⊞ m2 ⊠ (r ⊠ (r1 ⊠ ra)))

/-- `k` degree-three rounds of message `0` from the claim on top of `t`: per round `m0 m1 m2 r`
and the next claim, pushed. -/
def cubicRounds (c a : H) (k : UInt64) (t : T) : T :=
  if h : 0 < k then
    let t4 := RecvOps.draw (H := H) (RecvOps.recv (H := H) t 0 3)
    let L := Ops.len (H := H) t4
    cubicRounds c a (k - 1) (Ops.push t4 (cubicNext c a (top (H := H) t) (Ops.get t4 (L - 4))
      (Ops.get t4 (L - 3)) (Ops.get t4 (L - 2)) (Ops.get t4 (L - 1))))
  else t
termination_by k.toNat
decreasing_by exact pred_lt h

/-- `p(r)` for the round `p = c0 + (claim + c2) X + c2 X^2`, `p(0) + p(1) = claim` in
characteristic two (`ClaimBatchC.roundNext`, `hidden::verify_quad_rounds`). -/
@[inline] def roundNext (claim c0 c2 r : H) : H := c0 ⊞ r ⊠ ((claim ⊞ c2) ⊞ r ⊠ c2)

/-- `k` degree-two rounds of message `2` from the claim on top of `t`: per round `c0 c2 r` and
the next claim, pushed (`ClaimBatchC.rounds`). -/
def quadRounds (k : UInt64) (t : T) : T :=
  if h : 0 < k then
    let t3 := RecvOps.draw (H := H) (RecvOps.recv (H := H) t 2 2)
    let L := Ops.len (H := H) t3
    quadRounds (k - 1) (Ops.push t3 (roundNext (top (H := H) t) (Ops.get t3 (L - 3)) (Ops.get t3 (L - 2))
      (Ops.get t3 (L - 1))))
  else t
termination_by k.toNat
decreasing_by exact pred_lt h

/-- `Π_{u < 6} (1 + x_u + x_(b+u))`, `eq` of the coordinates `0 .. 6` and `b .. b + 6` in
characteristic two. -/
@[inline] def eqJ (b : UInt64) : H := loop 6 (fun acc u => acc ⊠ (one ⊞ Ops.coord u ⊞ Ops.coord (b + u))) 0 one

/-- `Π_{u < k} (1 + x_(a+u) + x_(b+u))`, `eq` of the coordinates `a .. a + k` and `b .. b + k` in
characteristic two. -/
@[inline] def eqRun (a b k : UInt64) : H :=
  loop k (fun acc u => acc ⊠ (one ⊞ Ops.coord (a + u) ⊞ Ops.coord (b + u))) 0 one

/-- The lane variables (word `7`). -/
@[inline] def lanesOf (H : Type) {T : Type} [Ops H T] : UInt64 := rd H 7

/-- Where the linear rows' statement starts (word `8`); `0` when there is none. -/
@[inline] def linOf (H : Type) {T : Type} [Ops H T] : UInt64 := rd H 8

/-- The linear rows' variables: six bit variables and their row variables, `0` with no linear
statement. -/
@[inline] def linVars (H : Type) {T : Type} [Ops H T] : UInt64 :=
  if linOf H == 0 then 0 else 6 + rowVarsOf (Shifted H (linOf H))

/-- The linear rows' statement, when there is one, is a word system the receiver evaluates
exactly over the same words: `wordsOk`, placed rows of at most 63 variables, the word variables of
the product rows'. -/
@[inline] def linOk (H : Type) {T : Type} [Ops H T] : Bool :=
  linOf H == 0 ||
    (wordsOk (Shifted H (linOf H)) && rowVarsOf (Shifted H (linOf H)) < 64 &&
      wordVarsOf (Shifted H (linOf H)) == wordVarsOf H)

/-- The words and rows are ones the receiver evaluates exactly: `wordsOk`, placed rows of at most
63 variables, at most 64 word variables and 64 lane variables, and the linear rows' statement
(`linOk`). -/
@[inline] def recvOk (H : Type) {T : Type} [Ops H T] : Bool :=
  wordsOk H && rowVarsOf H < 64 && wordVarsOf H ≤ 64 && lanesOf H ≤ 64 && linOk H

/-- The word coprocessors' receiver (above), `2^lanes` lanes of the system. -/
def receive (t : T) : T :=
  if !recvOk H then RecvOps.assertZero t (one : H) else
  let rv := rowVarsOf H
  let wv := wordVarsOf H
  let n := 6 + rv
  let N := n + lanesOf H
  let b := linOf H
  let nL := linVars H
  let t1 := Ops.push (drawN (H := H) N t) (zero : H)
  let a : H := RecvOps.node (T := T) 2
  let t2 := cubicRounds (H := H) (RecvOps.inv (T := T) (a ⊠ a ⊞ a)) a N t1
  let fB := Ops.len (H := H) t2
  let t3 := RecvOps.recv (H := H) t2 1 3
  let fa : H := Ops.get t3 fB
  let fb : H := Ops.get t3 (fB + 1)
  let fc : H := Ops.get t3 (fB + 2)
  let t4 := drawN (H := H) nL t3
  let G := 2 * N + nL
  let t5 := RecvOps.draw (H := H) t4
  let γ : H := top (H := H) t5
  let γ3 : H := γ ⊠ γ ⊠ γ
  let t6 := RecvOps.assertZero t5 (Ops.get t5 (fB - 1) ⊞
    (fa ⊠ fb ⊞ fc) ⊠ (eqJ (H := H) N ⊠ eqRun (H := H) 6 (N + 6) rv ⊠ eqRun (H := H) n (N + n) (lanesOf H)))
  let t7 := constAt (H := Focus H N n N n G 3) t6 rv
  let cP : H := top (H := H) t7
  let t7L := if b == 0 then Ops.push t7 (zero : H)
    else constAt (H := Shifted (Focus H (2 * N) nL (2 * N) nL G 3) b) t7 (nL - 6)
  let t8 := Ops.push t7L (fa ⊞ γ ⊠ fb ⊞ (γ ⊠ γ) ⊠ fc ⊞ cP ⊞ γ3 ⊠ top (H := H) t7L)
  let t9 := quadRounds (H := H) (6 + wv) t8
  let vB := Ops.len (H := H) t9
  let t10 := RecvOps.recv (H := H) t9 3 1
  let v : H := Ops.get t10 vB
  let ρB := G + 1
  let t11 := weightAt (H := Focus H N n ρB (n + 6 + wv) G 3) t10 rv wv
  let wP : H := top (H := H) t11
  let t11L := if b == 0 then Ops.push t11 (zero : H)
    else weightAt (H := Shifted (Focus H (2 * N) nL ρB (nL + 6 + wv) G 3) b) t11 (nL - 6) wv
  let t12 := RecvOps.assertZero t11L
    (if Ops.len (H := H) t11L < pow2 58 then Ops.get t11L (vB - 1) ⊞ v ⊠ (wP ⊞ γ3 ⊠ top (H := H) t11L) else one)
  Ops.push t12 v

end recv

/-! ## Exports -/

/-- Whether the statement's words pass `wordsOk`: `1` when they do. -/
@[export wr_words_ok] def wordsOkC (cx : UInt64) : UInt8 := if wordsOk (Hd cx) then 1 else 0

/-- The row variables of the statement (`rowVarsOf`); 255 when it cannot be placed. -/
@[export wr_row_vars] def rowVarsC (cx : UInt64) : UInt64 := rowVarsOf (Hd cx)

/-- The word variables of the statement (`wordVarsOf`). -/
@[export wr_word_vars] def wordVarsC (cx : UInt64) : UInt64 := wordVarsOf (Hd cx)

/-- The step weight for the evaluation `cx`, at the statement's word variables: the token after
it; the result is the last entry. -/
@[export wr_weight] def weightC (cx t rv : UInt64) : UInt64 :=
  weightAt (H := Hd cx) (T := Tk cx) t rv (wordVarsOf (Hd cx))

/-- The constant offset for the evaluation `cx`. -/
@[export wr_const] def constC (cx t rv : UInt64) : UInt64 :=
  constAt (H := Hd cx) (T := Tk cx) t rv

/-- The row weight for the evaluation `cx`. -/
@[export wr_row_dot] def rowDotC (cx t rv : UInt64) : UInt64 :=
  rowDotAt (H := Hd cx) (T := Tk cx) t rv

/-- The flat word coprocessor's receiver for the evaluation `cx` (`receive`): the token after
it; the last entry is the segment's value. -/
@[export wr_receive] def receiveC (cx t : UInt64) : UInt64 :=
  receive (H := Hd cx) (T := Tk cx) t

end Dsig.Verifier.WordRowsC
