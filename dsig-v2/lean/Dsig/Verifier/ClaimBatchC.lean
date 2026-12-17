/-! # The claim batch's tiling weight, as scalar code

`Dsig.Verifier.ClaimBatchSpec.Shape.weight` (the tiling weight of a claim at the committed point)
and `Shape.batchWeight` (`Σ_i γ^i t_i`) written so that `lean -c` turns them into C that needs no
Lean runtime, in the form of `Dsig.Verifier.WiringC`: every value is a `UInt64`, every loop a tail
call, field elements are handles that the operations of `Ops` combine. `dsig-slab` compiles this
module with `lean-c-link` and supplies the operations (`cb_mul`, ..., `cb_get`);
`Dsig.Verifier.ClaimBatchCSound` proves the exports equal to the specification at the model
instance, whose operations are the field's own.

The module imports nothing beyond the prelude (`lean-c-link` compiles it on its own).

## The operations

As in `WiringC` (the same members, with the extern prefix `cb_`):

* `mul`, `add`, `zero`, `one`: the field. `isZero h`: true only if `h` is zero (it may answer
  false for a zero); a product with a zero factor is skipped.
* `coord i`: coordinate `i` of the point, zero past it. The point is the committed point `ρ`
  (coordinates `0 .. nc`), then `γ` (coordinate `nc`), then the claims' logical points, `n`
  coordinates each, from coordinate `nc + 1`.
* `eq b n i`: `eq(coordinates b .. b + n, i)` on the low `n` bits of `i`; the code reads it on
  `ρ` only (a piece's selector), where it is served from tables.
* `word i`: word `i` of the layout's words (below), zero past them.
* `push`, `get`, `len`: the scratch list of `WiringC`; the code pushes its one result.

## The words

| word | |
|---|---|
| 0 | `1` when the committed table is tiled, `0` when it is the logical table |
| 1, 2 | `n` (`bit_vars`), `nc` (`committed_vars`) |
| 3, 4, 5 | the numbers of segments `S`, pieces `P` and axes `A` |
| `6 + 4 s` | segment `s`: offset, variables, first piece, number of pieces |
| `oP + 3 q` | piece `q`: its selector in the committed table (`offset >> vars`), first axis, number of axes |
| `oA + 4 a` | axis `a`: variables, cover (`0` a block, `1` a copy), then `free, offset >> free` for a block and `live, 0` for a copy |

with `oP = 6 + 4 S` and `oA = oP + 3 P`. A piece's axes are those of its part above the word's
six bits, least significant first (`ClaimBatchSpec.Placed`). `ClaimBatchCSound.decode` reads the
words back as a `ClaimBatchSpec.Shape`; `wordsOk` is the bound the theorems need, which the code
checks itself (`cb_words_ok`).

## What it computes

For a claim at the logical point `z` and the committed point `ρ`, untiled: `eq(z, ρ)`,
`Π_j (1 + z_j + ρ_j)` in characteristic two. Tiled: `eq(z_{<6}, ρ_{<6})` times the sum over the
segments of `eq(z_{≥ vars}, sel_s)` (skipped when zero, which for a claim lifted from a segment
is every other segment) times the sum over the segment's pieces of the product over its axes
(a block: `eq(z_a[f..], s) · eq(z_a[..f], ρ_next)`, a copy: `1 + prefix(z_a, live)`) and the
piece's selector `eq(ρ_{≥ vars}, sel)`. -/

namespace Dsig.Verifier.ClaimBatchC

set_option autoImplicit false

@[extern "cb_mul", never_extract] opaque cMul : UInt64 → UInt64 → UInt64 → UInt64
@[extern "cb_add", never_extract] opaque cAdd : UInt64 → UInt64 → UInt64 → UInt64
@[extern "cb_zero", never_extract] opaque cZero : UInt64 → UInt64
@[extern "cb_one", never_extract] opaque cOne : UInt64 → UInt64
@[extern "cb_coord", never_extract] opaque cCoord : UInt64 → UInt64 → UInt64
@[extern "cb_eq", never_extract] opaque cEq : UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "cb_word", never_extract] opaque cWord : UInt64 → UInt64 → UInt64
@[extern "cb_push", never_extract] opaque cPush : UInt64 → UInt64 → UInt64 → UInt64
@[extern "cb_get", never_extract] opaque cGet : UInt64 → UInt64 → UInt64 → UInt64
@[extern "cb_is_zero", never_extract] opaque cIsZero : UInt64 → UInt64 → Bool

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

/-- A handle of the evaluation whose state the caller passes as `cx`. -/
def Hd (_ : UInt64) : Type := UInt64

/-- A scratch token of that evaluation: the scratch list's length. -/
def Tk (_ : UInt64) : Type := UInt64

instance instHd (cx : UInt64) : Ops (Hd cx) (Tk cx) :=
  ⟨cMul cx, cAdd cx, cZero cx, cOne cx, cCoord cx, cEq cx, cWord cx, cPush cx, cGet cx, fun t => t,
    cIsZero cx⟩

theorem sub_succ_lt {i n : UInt64} (h : i < n) : (n - (i + 1)).toNat < (n - i).toNat := by
  have h' : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.1 h
  have hn : n.toNat < 2 ^ 64 := n.toNat_lt
  have hi : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add]; simp; omega
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)),
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), hi]
  omega

theorem pred_lt {j : UInt64} (h : 0 < j) : (j - 1).toNat < j.toNat := by
  have h' : 0 < j.toNat := UInt64.lt_iff_toNat_lt.1 h
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]
  simp; omega

/-- Bit `u` of `x`. -/
@[inline] def bit (x u : UInt64) : Bool := u < 64 && (x >>> u) &&& 1 == 1

/-- `2 ^ l` for `l < 64`. -/
@[inline] def pow2 (l : UInt64) : UInt64 := 1 <<< l

/-! ## The layout's words -/

/-- Word `i` of the layout. -/
@[inline] def rd (H : Type) {T : Type} [Ops H T] (i : UInt64) : UInt64 := Ops.word H i

@[inline] def isTiled (H : Type) {T : Type} [Ops H T] : Bool := rd H 0 != 0
@[inline] def nVars (H : Type) {T : Type} [Ops H T] : UInt64 := rd H 1
@[inline] def ncVars (H : Type) {T : Type} [Ops H T] : UInt64 := rd H 2
@[inline] def nSegs (H : Type) {T : Type} [Ops H T] : UInt64 := rd H 3
@[inline] def nPieces (H : Type) {T : Type} [Ops H T] : UInt64 := rd H 4
@[inline] def nAxes (H : Type) {T : Type} [Ops H T] : UInt64 := rd H 5
@[inline] def oP (H : Type) {T : Type} [Ops H T] : UInt64 := 6 + 4 * nSegs H
@[inline] def oA (H : Type) {T : Type} [Ops H T] : UInt64 := oP H + 3 * nPieces H

/-- Every `i` from `i` below `n` has `p i`. -/
@[specialize] def allFrom (n : UInt64) (p : UInt64 → Bool) (i : UInt64) : Bool :=
  if h : i < n then (if p i then allFrom n p (i + 1) else false) else true
termination_by (n - i).toNat
decreasing_by exact sub_succ_lt h

/-- `acc` plus the variables of the axes from `k` below `kEnd`. -/
def axesVarsFrom (H : Type) {T : Type} [Ops H T] (kEnd k acc : UInt64) : UInt64 :=
  if _h : k < kEnd then axesVarsFrom H kEnd (k + 1) (acc + rd H (oA H + 4 * k)) else acc
termination_by (kEnd - k).toNat
decreasing_by exact sub_succ_lt _h

/-- `acc` plus the free variables of the axes from `k` below `kEnd`. -/
def axesFreeFrom (H : Type) {T : Type} [Ops H T] (kEnd k acc : UInt64) : UInt64 :=
  if _h : k < kEnd then
    let o := oA H + 4 * k
    axesFreeFrom H kEnd (k + 1) (acc + (if rd H (o + 1) == 0 then rd H (o + 2) else 0))
  else acc
termination_by (kEnd - k).toNat
decreasing_by exact sub_succ_lt _h

/-- Axis `a` has at most 63 variables and is a block freeing at most them or a copy. -/
@[inline] def axisOk (H : Type) {T : Type} [Ops H T] (a : UInt64) : Bool :=
  let o := oA H + 4 * a
  let tag := rd H (o + 1)
  rd H o ≤ 63 && (tag == 1 || (tag == 0 && rd H (o + 2) ≤ rd H o))

/-- Piece `q`, of a segment of `segVars` variables: its axes are axes, fill the segment above the
word, and its free variables fit the committed table. -/
@[inline] def pieceOk (H : Type) {T : Type} [Ops H T] (segVars q : UInt64) : Bool :=
  let o := oP H + 3 * q
  let fa := rd H (o + 1)
  let na := rd H (o + 2)
  fa ≤ nAxes H && na ≤ nAxes H - fa && axesVarsFrom H (fa + na) fa 0 + 6 == segVars
    && 6 + axesFreeFrom H (fa + na) fa 0 ≤ ncVars H

/-- Segment `s` holds whole words inside the table and its pieces are pieces of it. -/
@[inline] def segOk (H : Type) {T : Type} [Ops H T] (s : UInt64) : Bool :=
  let o := 6 + 4 * s
  let v := rd H (o + 1)
  let fp := rd H (o + 2)
  let np := rd H (o + 3)
  6 ≤ v && v ≤ nVars H && fp ≤ nPieces H && np ≤ nPieces H - fp && allFrom (fp + np) (pieceOk H v) fp

/-- The words are a layout the code evaluates exactly: whole words and at most 63 variables on
either side, a committed table that is the logical one when untiled, counts below `2 ^ 24`, and
every segment, piece and axis well formed. -/
def wordsOk (H : Type) {T : Type} [Ops H T] : Bool :=
  6 ≤ nVars H && nVars H ≤ 63 && ncVars H ≤ 63 && 6 ≤ ncVars H && (isTiled H || nVars H == ncVars H)
    && nSegs H < pow2 24 && nPieces H < pow2 24 && nAxes H < pow2 24
    && allFrom (nAxes H) (axisOk H) 0 && allFrom (nSegs H) (segOk H) 0

section ops

variable {H T : Type} [Ops H T]

local infixl:65 " ⊞ " => Ops.add
local infixl:70 " ⊠ " => Ops.mul

@[inline] def zero : H := Ops.zero
@[inline] def one : H := Ops.one

/-- `x` for a set bit, `1 + x` for a clear one. -/
@[inline] def eqBit (x : H) (b : Bool) : H := if b then x else one ⊞ x

/-! ## The weights -/

/-- `acc · Π_{j ≤ u < k} (1 + x_{a+u} + x_{b+u})`: `eq` of two vectors of the point. -/
def pairProd (a b k : UInt64) (j : UInt64) (acc : H) : H :=
  if _h : j < k then pairProd a b k (j + 1) (acc ⊠ (one ⊞ Ops.coord (a + j) ⊞ Ops.coord (b + j))) else acc
termination_by (k - j).toNat
decreasing_by exact sub_succ_lt _h

/-- `acc · Π_{j ≤ u < n} eqBit(x_{b+u}, bit u of k)`, ending at a zero product. -/
def eqGo (b n k : UInt64) (j : UInt64) (acc : H) : H :=
  if _h : j < n then
    if Ops.isZero acc then acc else eqGo b n k (j + 1) (acc ⊠ eqBit (Ops.coord (b + j)) (bit k j))
  else acc
termination_by (n - j).toNat
decreasing_by exact sub_succ_lt _h

/-- `eq(x_{b .. b + n}, k)`, zero when `k ≥ 2 ^ n` (`Tiling.eqAt`), for `n < 64`. -/
@[inline] def eqAtC (b n k : UInt64) : H := if k >>> n != 0 then zero else eqGo b n k 0 one

/-- `prefix(x_{zb .. zb + j}, live)` from its top coordinate down: `p` and `e` are the prefix
weight and `eq` of the coordinates from `j` on at `live >> j`. -/
def prefixGo (zb live : UInt64) (j : UInt64) (p e : H) : H :=
  if h : 0 < j then
    let z : H := Ops.coord (zb + (j - 1))
    if bit live (j - 1) then prefixGo zb live (j - 1) (p ⊞ (one ⊞ z) ⊠ e) (z ⊠ e)
    else prefixGo zb live (j - 1) p ((one ⊞ z) ⊠ e)
  else p
termination_by j.toNat
decreasing_by all_goals exact pred_lt h

/-- `prefix(x_{zb .. zb + v}, live) = Σ_{l < live} eq(x, l)` (`Tiling.prefixW`), for `v < 64`. -/
@[inline] def prefixAt (zb v live : UInt64) : H :=
  if live >>> v == 0 then prefixGo zb live v zero one else prefixGo zb live v one zero

/-- `acc` times a piece's axes from `k` below `kEnd`, the next at coordinate `zb + zpos` of the
claim and `rpos` of `ρ`, then times the piece's selector `eq(ρ_{rpos ..}, sel)`. A block
contributes `eq(z_a[f..], s) · eq(z_a[..f], ρ_{rpos ..})`, a copy `1 + prefix(z_a, live)`. -/
def axesGo (zb nc sel kEnd : UInt64) (k zpos rpos : UInt64) (acc : H) : H :=
  if _h : k < kEnd then
    let o := oA H + 4 * k
    let v := rd H o
    let x := rd H (o + 2)
    if rd H (o + 1) == 0 then
      let acc' := pairProd (zb + zpos) rpos x 0 (acc ⊠ eqAtC (zb + zpos + x) (v - x) (rd H (o + 3)))
      if Ops.isZero acc' then zero else axesGo zb nc sel kEnd (k + 1) (zpos + v) (rpos + x) acc'
    else axesGo zb nc sel kEnd (k + 1) (zpos + v) rpos (acc ⊠ (one ⊞ prefixAt (zb + zpos) v x))
  else acc ⊠ Ops.eq rpos (nc - rpos) sel
termination_by (kEnd - k).toNat
decreasing_by all_goals exact sub_succ_lt _h

/-- Piece `q`'s weight times its committed point's `eq` at `ρ`, above the word's six variables,
for the claim at `zb`. -/
@[inline] def pieceTerm (zb nc q : UInt64) : H :=
  let o := oP H + 3 * q
  axesGo zb nc (rd H o) (rd H (o + 1) + rd H (o + 2)) (rd H (o + 1)) 6 6 one

/-- `acc` plus the pieces from `q` below `qEnd`. -/
def piecesGo (zb nc qEnd : UInt64) (q : UInt64) (acc : H) : H :=
  if h : q < qEnd then piecesGo zb nc qEnd (q + 1) (acc ⊞ pieceTerm zb nc q) else acc
termination_by (qEnd - q).toNat
decreasing_by exact sub_succ_lt h

/-- `acc` plus the segments from `s` on: each one's selector weight on the claim (skipped when
zero) times its pieces. -/
def segsGo (zb n nc nS : UInt64) (s : UInt64) (acc : H) : H :=
  if h : s < nS then
    let o := 6 + 4 * s
    let v := rd H (o + 1)
    let f : H := eqAtC (zb + v) (n - v) (rd H o >>> v)
    if Ops.isZero f then segsGo zb n nc nS (s + 1) acc
    else segsGo zb n nc nS (s + 1) (acc ⊞ f ⊠ piecesGo zb nc (rd H (o + 2) + rd H (o + 3)) (rd H (o + 2)) zero)
  else acc
termination_by (nS - s).toNat
decreasing_by all_goals exact sub_succ_lt h

/-- The tiling weight of the claim whose logical point starts at coordinate `zb`, at `ρ`
(`ClaimBatchSpec.Shape.weight`). -/
@[inline] def claimWeight (zb : UInt64) : H :=
  if isTiled H then pairProd zb 0 6 0 one ⊠ segsGo zb (nVars H) (ncVars H) (nSegs H) 0 zero
  else pairProd zb 0 (nVars H) 0 one

/-- `acc + Σ_{i ≤ j < K} pw γ^(j - i) t_j`, claim `j` at coordinate `zb + j n`. -/
def batchGo (zb n K : UInt64) (γ : H) (i : UInt64) (pw acc : H) : H :=
  if _h : i < K then batchGo zb n K γ (i + 1) (pw ⊠ γ) (acc ⊞ pw ⊠ claimWeight (zb + i * n)) else acc
termination_by (K - i).toNat
decreasing_by exact sub_succ_lt _h

/-- `Σ_{i < K} γ^i t_i` (`ClaimBatchSpec.Shape.batchWeight`), `γ` at coordinate `nc`, the claims
from `nc + 1`. -/
@[inline] def batchWeight (K : UInt64) : H :=
  let nc := ncVars H
  batchGo (nc + 1) (nVars H) K (Ops.coord nc) 0 one zero

end ops

/-! ## Exports -/

/-- `1` when the layout's words are ones the code evaluates exactly (`wordsOk`), else `0`. -/
@[export cb_words_ok] def wordsOkC (cx : UInt64) : UInt64 := if wordsOk (Hd cx) then 1 else 0

/-- Push the tiling weight of the claim at coordinate `zb`; the token after it. -/
@[export cb_claim_weight] def claimWeightC (cx t zb : UInt64) : UInt64 :=
  Ops.push (H := Hd cx) (T := Tk cx) t (claimWeight zb)

/-- Push `Σ_{i < K} γ^i t_i` over the `K` claims; the token after it. -/
@[export cb_batch_weight] def batchWeightC (cx t K : UInt64) : UInt64 :=
  Ops.push (H := Hd cx) (T := Tk cx) t (batchWeight K)

end Dsig.Verifier.ClaimBatchC
