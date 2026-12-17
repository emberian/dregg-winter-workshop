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
* `coord i`: coordinate `i` of the point. The point is the claims' logical points, `n`
  coordinates each (claim `i` from coordinate `i n`), then the challenges in the order they are
  drawn: `γ` (coordinate `K n`) and the committed point `ρ` (the `nc` coordinates from `K n + 1`).
* `eq b n i`: `eq(coordinates b .. b + n, i)` on the low `n` bits of `i`; the code reads it on
  `ρ` only (a piece's selector), where it is served from tables.
* `word i`: word `i` of the layout's words (below), zero past them.
* `push`, `get`, `len`: the scratch list of `WiringC`.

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
@[extern "cb_recv", never_extract] opaque cRecv : UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "cb_draw", never_extract] opaque cDraw : UInt64 → UInt64 → UInt64
@[extern "cb_assert_zero", never_extract] opaque cAssertZero : UInt64 → UInt64 → UInt64 → UInt64
@[extern "cb_absorb", never_extract] opaque cAbsorb : UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "cb_absorb_word", never_extract] opaque cAbsorbWord : UInt64 → UInt64 → UInt64 → UInt64 → UInt64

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

/-- The receiver's operations on the transcript, beside the weight's (`IntMulC`'s members of
the same names): `recv t tag k` absorbs the next `k` values the prover sent as the message `tag`
and pushes them; `draw t` draws the next challenge, pushes it and appends it to the point;
`assertZero t h` marks the evaluation failed unless `h` is zero, the token unchanged;
`absorb t tag h` absorbs the value `h` as the mode binds it (a value the receiver holds in the
clear, the public part of one it carries) under the label of `tag`; `absorbWord t tag w` absorbs
the word `w`. -/
class RecvOps (H : Type) (T : outParam Type) extends Ops H T where
  recv : T → UInt64 → UInt64 → T
  draw : T → T
  assertZero : T → H → T
  absorb : T → UInt64 → H → T
  absorbWord : T → UInt64 → UInt64 → T

instance instRecv (cx : UInt64) : RecvOps (Hd cx) (Tk cx) :=
  { instHd cx with
    recv := cRecv cx, draw := cDraw cx, assertZero := cAssertZero cx, absorb := cAbsorb cx,
    absorbWord := cAbsorbWord cx }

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

/-- Piece `q`'s weight times its committed point's `eq` at `ρ` (the `nc` coordinates from
`rb`), above the word's six variables, for the claim at `zb`. -/
@[inline] def pieceTerm (zb rb nc q : UInt64) : H :=
  let o := oP H + 3 * q
  axesGo zb (rb + nc) (rd H o) (rd H (o + 1) + rd H (o + 2)) (rd H (o + 1)) 6 (rb + 6) one

/-- `acc` plus the pieces from `q` below `qEnd`. -/
def piecesGo (zb rb nc qEnd : UInt64) (q : UInt64) (acc : H) : H :=
  if h : q < qEnd then piecesGo zb rb nc qEnd (q + 1) (acc ⊞ pieceTerm zb rb nc q) else acc
termination_by (qEnd - q).toNat
decreasing_by exact sub_succ_lt h

/-- `acc` plus the segments from `s` on: each one's selector weight on the claim (skipped when
zero) times its pieces. -/
def segsGo (zb rb n nc nS : UInt64) (s : UInt64) (acc : H) : H :=
  if h : s < nS then
    let o := 6 + 4 * s
    let v := rd H (o + 1)
    let f : H := eqAtC (zb + v) (n - v) (rd H o >>> v)
    if Ops.isZero f then segsGo zb rb n nc nS (s + 1) acc
    else segsGo zb rb n nc nS (s + 1) (acc ⊞ f ⊠ piecesGo zb rb nc (rd H (o + 2) + rd H (o + 3)) (rd H (o + 2)) zero)
  else acc
termination_by (nS - s).toNat
decreasing_by all_goals exact sub_succ_lt h

/-- The tiling weight of the claim whose logical point starts at coordinate `zb`, at the
committed point `ρ` whose `nc` coordinates start at `rb` (`ClaimBatchSpec.Shape.weight`). -/
@[inline] def claimWeight (zb rb : UInt64) : H :=
  if isTiled H then pairProd zb rb 6 0 one ⊠ segsGo zb rb (nVars H) (ncVars H) (nSegs H) 0 zero
  else pairProd zb rb (nVars H) 0 one

/-- `acc + Σ_{i ≤ j < K} pw γ^(j - i) t_j`, claim `j` at coordinate `zb + j n`, `ρ` from `rb`. -/
def batchGo (zb rb n K : UInt64) (γ : H) (i : UInt64) (pw acc : H) : H :=
  if _h : i < K then batchGo zb rb n K γ (i + 1) (pw ⊠ γ) (acc ⊞ pw ⊠ claimWeight (zb + i * n) rb) else acc
termination_by (K - i).toNat
decreasing_by exact sub_succ_lt _h

/-- `Σ_{i < K} γ^i t_i` (`ClaimBatchSpec.Shape.batchWeight`) on the point of the claim batch:
the `K` claims' logical points (claim `i` at coordinate `i n`), then `γ` (coordinate `K n`),
then `ρ` (the `nc` coordinates from `K n + 1`). -/
@[inline] def batchWeight (K : UInt64) : H :=
  let n := nVars H
  batchGo 0 (K * n + 1) n K (Ops.coord (K * n)) 0 one zero

end ops

/-! ## The receiver

`receive t K defer` is the whole verifier of the claim batch (`claim_batch.rs`,
`verify_claim_batch_bound_in`, `verify_claim_batch_hidden` and `verify_claim_batch_bound_deferred`
run it). The `K` claims are its input: their logical points are the point's first `K n`
coordinates and their values the scratch list's entries `0 .. K` (in the deferred form the
claims' tiling weights follow at `K .. 2 K`). It binds the claims itself: it absorbs the count
`K` (message `0`) and each claim's value (message `1`); a claim's point is bound before it
reaches the batch (a coprocessor derives it from earlier challenges, or
`BoundClaims::bind_external` absorbs it on entry). Then it draws `γ`, takes the batched claim
`Σ_i γ^i v_i`, runs `nc` degree-two rounds (message `2`, each `[c0, c2]`, the next claim
`c0 + r (claim + c2 + c2 r)`: `p(0) + p(1)` is the claim in characteristic two), receives the
reduced value `e = m~(ρ)` (message `3`) and checks that the last claim is `e · Σ_i γ^i t_i`, the
weights `batchWeight K` at the drawn `ρ` (in the deferred form the given `t_i`). It pushes the
weight `Σ_i γ^i t_i`, then `e`; the reduced claim is `(ρ, e)`, `ρ` the coordinates from `K n + 1`.
The batched claim it starts from is the entry after `γ`, the first it pushes.

Words the code does not evaluate exactly (`wordsOk`), no claims, or `2 ^ 24` claims or more fail
the evaluation at once. -/

section recv

variable {H T : Type} [RecvOps H T]

local infixl:65 " ⊞ " => Ops.add
local infixl:70 " ⊠ " => Ops.mul

/-- The last entry of the scratch list. -/
@[inline] def top (t : T) : H := Ops.get t (Ops.len (H := H) t - 1)

/-- Absorb the scratch entries from `i` below `e` as the message `tag`. -/
def absorbFrom (tag e : UInt64) (i : UInt64) (t : T) : T :=
  if _h : i < e then absorbFrom tag e (i + 1) (RecvOps.absorb t tag (Ops.get (H := H) t i)) else t
termination_by (e - i).toNat
decreasing_by exact sub_succ_lt _h

/-- `acc + Σ_{i ≤ j < K} pw γ^(j - i) x_(b + j)`, `x` the scratch entries below `t`. -/
def rlcGo (t : T) (b K : UInt64) (γ : H) (i : UInt64) (pw acc : H) : H :=
  if _h : i < K then rlcGo t b K γ (i + 1) (pw ⊠ γ) (acc ⊞ pw ⊠ Ops.get t (b + i)) else acc
termination_by (K - i).toNat
decreasing_by exact sub_succ_lt _h

/-- `p(r)` for the round `p = c0 + (claim + c2) X + c2 X^2`, `p(0) + p(1) = claim` in
characteristic two (`claim_batch.rs` `round_eval`). -/
@[inline] def roundNext (claim c0 c2 r : H) : H := c0 ⊞ r ⊠ ((claim ⊞ c2) ⊞ r ⊠ c2)

/-- `k` degree-two rounds of message `2` from the claim on top of `t`: per round `c0 c2 r` and
the next claim, pushed. -/
def rounds (k : UInt64) (t : T) : T :=
  if h : 0 < k then
    let t3 := RecvOps.draw (H := H) (RecvOps.recv (H := H) t 2 2)
    let L := Ops.len (H := H) t3
    rounds (k - 1) (Ops.push t3 (roundNext (top (H := H) t) (Ops.get t3 (L - 3)) (Ops.get t3 (L - 2)) (Ops.get t3 (L - 1))))
  else t
termination_by k.toNat
decreasing_by exact pred_lt h

/-- `K` is a count the receiver takes: at least one claim and fewer than `2 ^ 24`. -/
@[inline] def countOk (K : UInt64) : Bool := 1 ≤ K && K < pow2 24

/-- The claim batch's receiver (above). -/
def receive (t : T) (K : UInt64) (defer : Bool) : T :=
  if !(wordsOk H && countOk K) then RecvOps.assertZero t (one : H) else
  let t1 := absorbFrom (H := H) 1 K 0 (RecvOps.absorbWord (H := H) t 0 K)
  let gB := Ops.len (H := H) t1
  let t2 := RecvOps.draw (H := H) t1
  let γ : H := Ops.get t2 gB
  let t3 := Ops.push t2 (rlcGo t2 0 K γ 0 one zero)
  let t4 := rounds (H := H) (ncVars H) t3
  let eB := Ops.len (H := H) t4
  let t5 := RecvOps.recv (H := H) t4 3 1
  let e : H := Ops.get t5 eB
  let w : H := if defer then rlcGo t5 K K γ 0 one zero else batchWeight K
  let t6 := RecvOps.assertZero t5 (Ops.get t5 (eB - 1) ⊞ e ⊠ w)
  Ops.push (Ops.push t6 w) e

end recv

/-! ## Exports -/

/-- `1` when the layout's words are ones the code evaluates exactly (`wordsOk`), else `0`. -/
@[export cb_words_ok] def wordsOkC (cx : UInt64) : UInt64 := if wordsOk (Hd cx) then 1 else 0

/-- Push the tiling weight of the claim at coordinate `zb` at `ρ` from coordinate `rb`; the
token after it. -/
@[export cb_claim_weight] def claimWeightC (cx t zb rb : UInt64) : UInt64 :=
  Ops.push (H := Hd cx) (T := Tk cx) t (claimWeight zb rb)

/-- Push `Σ_{i < K} γ^i t_i` over the `K` claims at the point of the claim batch; the token
after it. -/
@[export cb_batch_weight] def batchWeightC (cx t K : UInt64) : UInt64 :=
  Ops.push (H := Hd cx) (T := Tk cx) t (batchWeight K)

/-- The claim batch's receiver for the evaluation `cx` (`receive`, the deferred form when `defer`
is `1`); the token after it. -/
@[export cb_receive] def receiveC (cx t K defer : UInt64) : UInt64 :=
  receive (H := Hd cx) (T := Tk cx) t K (defer != 0)

end Dsig.Verifier.ClaimBatchC
