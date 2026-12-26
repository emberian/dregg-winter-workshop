/-! # The weight and correction of one recursion key, as scalar code

`PanZk.Zkvm.KeyWeight.Key.weight` and `Key.correction` written so that
`lean -c` turns them into C that needs no Lean runtime: every value is a
`UInt64`, every loop a tail call, and field elements are handles that the
operations of `Ops` combine. `dsig-sheetpan` compiles this module with
`lean-c-link` and supplies the operations (`sp_mul`, ..., `sp_word`); every
call passes the address of the evaluation as `cx`.
`PanZk.Zkvm.KeyWeightCSound` relates it, loop by loop, to `KeyWeight` at the
model instance whose operations are the field operations on a point and
whose words are an encoded key.

Nothing here inspects a field element: control flow reads only key words and
`UInt64` arguments. So for a fixed key the exports are straight-line in the
operations, and `Dsig.Sheetpan.KeyWeightCHom` states it: every map between
two instances that commutes with the operations carries one instance's
weight and correction to the other's. `key_weight.rs` runs the exports once
per key with operations that record steps, and replays the steps at each
point; replay at a point is such a map into the model at that point.

The module imports nothing beyond the prelude (`lean-c-link` compiles it on
its own). Two rules keep the C scalar: operations are a type class
specialised at each use (a structure of operations would be passed as
closures), and the operations are `never_extract`, so no constant field
element is cached across evaluations (a handle is valid for one).

## The operations

* `mul`, `add`: the field operations; `gf w` the word `w` of `GF(2^64)`;
  `ext o` the element whose five limbs are words `o .. o + 5` of the key;
  `xFrob t` and `yPow f k` the constants of `KeyWeight.Consts`.
* `coord i`: coordinate `i` of the point. The point is the query
  coordinates `0 .. nq`, then the alpha ladder (8), the transcript ladder
  (`zw`, 16 for every key but the four-child Join's) and the squeeze ladder (16).
* `eq b n i`: `eqIdx (coordinates b .. b + n) i`, which reads the low `n`
  bits of `i`; `mono b n i`: the product of coordinates `b + u` over the set
  bits `u < n` of `i`. An implementation serves both from cached tables.
* `word i`: word `i` of the encoded key (below).

Three functions of these are asked for with the same arguments again and
again; their callers reach them through `Kept`, whose implementation computes
each once.

## The encoded key

Lists are a count and the offset of their first record; records have fixed
sizes. Header (words `0 .. 44`):

| word | field |
|---|---|
| 0 | `bitVars` |
| 1, 2 | segments (2: `vars`, `offset`) |
| 3, 4 | word regions (6: `seg`, `laneVars`, `wordVars`, `minRowVars`, rows) |
| 5, 6 | extension regions (10: `seg`, `laneVars`, `slotVars`, `packed`, `minRowVars`, `tailStart`, `tailEnd` is some, `tailEnd`, rows) |
| 7, 8 | ranges (9: `srcSeg`, `srcBase`, `srcStride`, `dstSeg`, `dstBase`, `dstStride`, `count`, pairs of 2) |
| 9, 10 | triples (12: three of `seg`, `base`, `stride`, then `count`, triples of 3) |
| 11, 12 | dynamic positions (1) |
| 13, 14, 15 | `minLinkDims` |
| 16 .. 23 | FFT: `tuple`, `finalVars`, `logInvRate`, `batchVars`, `cwSeg`, `coeffsSeg`, `coeffsSub` |
| 23 .. 38 | transcript: `keccakSeg`, `tCalls`, pad runs (4), const runs (3: `base`, words), table is some, table `seg`, `base`, entries (4: `wordOffset`, `wordLen`, occurrences of 3), spans (8: `offset`, `seg`, `base`, `stride`, `count`, `streamStride`, `slots`, `elems`), restarts (1) |
| 38 .. 43 | squeeze: `keccakSeg`, call runs (5: `pStart`, `pStride`, `count`, `used`, `offset`), spans (7: `offset`, `stride`, `seg`, `base`, `strideWords`, `count`, `elemWords`) |
| 43 | `priors`: the prior claims of the key's unified argument, whose scales come first |

A word row is 18 words: `start`, `count`, three sides of 3 (terms of 5:
`word`, `op`, lane), `cross` is some, then `seg`, `word`, `wordVars`,
`laneVars`, `laneBase`, `op`. An extension row is 23 words: `start`,
`count`, three sides of 7 (terms of 7: `slot`, `frob`, lane, `gf` is some,
`gf`; then the five limbs of the constant). A lane reference is 3 words:
tag (`same`, `shift`, `child`, `stride4`, `fixed`), sign, magnitude.
-/

namespace Dsig.Sheetpan.KeyWeightC

set_option autoImplicit false

@[extern "sp_mul", never_extract] opaque cMul : UInt64 → UInt64 → UInt64 → UInt64
@[extern "sp_add", never_extract] opaque cAdd : UInt64 → UInt64 → UInt64 → UInt64
@[extern "sp_gf", never_extract] opaque cGf : UInt64 → UInt64 → UInt64
@[extern "sp_ext", never_extract] opaque cExt : UInt64 → UInt64 → UInt64
@[extern "sp_xfrob", never_extract] opaque cXFrob : UInt64 → UInt64 → UInt64
@[extern "sp_ypow", never_extract] opaque cYPow : UInt64 → UInt64 → UInt64 → UInt64
@[extern "sp_coord", never_extract] opaque cCoord : UInt64 → UInt64 → UInt64
@[extern "sp_eq", never_extract] opaque cEq : UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "sp_mono", never_extract] opaque cMono : UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "sp_word", never_extract] opaque cWord : UInt64 → UInt64 → UInt64

/-- The operations the evaluator is written over. -/
class Ops (H : Type) where
  mul : H → H → H
  add : H → H → H
  gf : UInt64 → H
  ext : UInt64 → H
  xFrob : UInt64 → H
  yPow : UInt64 → UInt64 → H
  coord : UInt64 → H
  eq : UInt64 → UInt64 → UInt64 → H
  mono : UInt64 → UInt64 → UInt64 → H
  word : UInt64 → UInt64

/-- A handle of the evaluation whose state the caller passes as `cx` (a
    pointer in `dsig-sheetpan`): every operation receives it, so the compiled
    code keeps no global or thread-local state. -/
def Hd (_ : UInt64) : Type := UInt64

instance instHd (cx : UInt64) : Ops (Hd cx) :=
  ⟨cMul cx, cAdd cx, cGf cx, cExt cx, cXFrob cx, cYPow cx, cCoord cx, cEq cx, cMono cx, cWord cx⟩

theorem sub_succ_lt {i n : UInt64} (h : i < n) : (n - (i + 1)).toNat < (n - i).toNat := by
  have h' : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.1 h
  have hn : n.toNat < 2 ^ 64 := n.toNat_lt
  have hi : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add]; simp; omega
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)),
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), hi]
  omega

/-! ## Loops and words -/

/-- `f (… (f acc i) …) (n - 1)`. -/
@[specialize] def loop {α : Type} (n : UInt64) (f : α → UInt64 → α) (i : UInt64) (acc : α) : α :=
  if h : i < n then loop n f (i + 1) (f acc i) else acc
termination_by (n - i).toNat
decreasing_by exact sub_succ_lt h

/-- `n - k`, or zero below zero (`Nat` subtraction). -/
@[inline] def sub0 (n k : UInt64) : UInt64 := if k ≤ n then n - k else 0

/-- Bit `u` of `x` (`Nat.testBit`). -/
@[inline] def bit (x u : UInt64) : Bool := u < 64 && (x >>> u) &&& 1 == 1

/-- `2 ^ l`; the evaluator is used below `l = 64`. -/
@[inline] def pow2 (l : UInt64) : UInt64 := 1 <<< l

/-- The number of bits of `n` (`KeyWeight.bitsOf`). -/
@[inline] def bitsOf (n : UInt64) : UInt64 :=
  loop 64 (fun acc k => if n >>> k != 0 then k + 1 else acc) 0 0

/-- `n.max(1).next_power_of_two().trailing_zeros()` (`KeyWeight.ceilLog2`). -/
@[inline] def ceilLog2 (n : UInt64) : UInt64 := bitsOf ((max n 1) - 1)

/-- Every `i < n` meets `p`. -/
@[inline] def all (n : UInt64) (p : UInt64 → Bool) : Bool := loop n (fun acc i => acc && p i) 0 true

/-- Trailing zero bits of `x` (`0` when `x == 0`, else the least `u < 64` with `bit x u`). -/
@[inline] def ctz (x : UInt64) : UInt64 :=
  loop 64 (fun acc k => if acc == 64 && bit x k then k else acc) 0 64 % 64

/-- Largest `sh < 64` with `2^sh ≤ count` and `2^sh ∣ b`. -/
@[inline] def bestShift (b count : UInt64) : UInt64 :=
  loop 63 (fun best k =>
    let k1 := k + 1
    let p := pow2 k1
    if p ≤ count && b % p == 0 then k1 else best) 0 0

/-- Verified dyadic shift `sh < 64` with `1 ≤ 2^sh ≤ count` and `2^sh ∣ b`. -/
@[inline] def validShift (b count : UInt64) : UInt64 :=
  if bestShift b count < 64 && pow2 (bestShift b count) ≤ count && b % pow2 (bestShift b count) == 0 then
    bestShift b count
  else 0

theorem dyadic_dec (b : UInt64) {count : UInt64} (h : 0 < count) :
    (count - pow2 (validShift b count)).toNat < count.toNat := by
  have hc : 0 < count.toNat := UInt64.lt_iff_toNat_lt.1 h
  have hsh : validShift b count < 64 ∧ pow2 (validShift b count) ≤ count := by
    unfold validShift
    split
    · rename_i hif
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hif
      exact ⟨hif.1.1, hif.1.2⟩
    · refine ⟨by decide, UInt64.le_iff_toNat_le.2 ?_⟩
      change 1 ≤ count.toNat
      omega
  have hlt64 : (validShift b count).toNat < 64 := UInt64.lt_iff_toNat_lt.1 hsh.1
  have hp_pos : 0 < (pow2 (validShift b count)).toNat := by
    unfold pow2
    simp only [UInt64.toNat_shiftLeft, UInt64.toNat_one, Nat.mod_eq_of_lt hlt64, Nat.shiftLeft_eq, Nat.one_mul]
    rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt64)]
    exact Nat.two_pow_pos _
  have hle : (pow2 (validShift b count)).toNat ≤ count.toNat := UInt64.le_iff_toNat_le.1 hsh.2
  rw [UInt64.toNat_sub_of_le _ _ hsh.2]
  omega

section ops

variable {H : Type} [Ops H]

local infixl:65 " ⊞ " => Ops.add
local infixl:70 " ⊠ " => Ops.mul

/-- Word `i` of the encoded key. -/
@[inline] def rd (H : Type) [Ops H] (i : UInt64) : UInt64 := Ops.word H i

@[inline] def zero : H := Ops.gf 0
@[inline] def one : H := Ops.gf 1

/-- `Σ_{i < n} f i`. -/
@[inline] def sum (n : UInt64) (f : UInt64 → H) : H := loop n (fun acc i => acc ⊞ f i) 0 zero

/-- `Σ_{i < n, p i} f i`. -/
@[inline] def sumIf (n : UInt64) (p : UInt64 → Bool) (f : UInt64 → H) : H :=
  loop n (fun acc i => if p i then acc ⊞ f i else acc) 0 zero

/-- `Π_{i < n} f i`. -/
@[inline] def prod (n : UInt64) (f : UInt64 → H) : H := loop n (fun acc i => acc ⊠ f i) 0 one

/-- Entry `u` of the vector of `n` coordinates from `b`, zero past its end. -/
@[inline] def vat (b n u : UInt64) : H := if u < n then Ops.coord (b + u) else zero

@[inline] def eqBit (x : H) (b : Bool) : H := if b then x else one ⊞ x

@[inline] def eqIdx (b n i : UInt64) : H := Ops.eq b n i

@[inline] def eqIdx0 (b n i : UInt64) : H :=
  if n == 0 then one else eqIdx b n i

/-- `eqPair` of two vectors of `rn` and `hn` entries, `rl` and `hl` of them
    coordinates and the rest zeros. -/
@[specialize] def eqPair (rb rl rn hb hl hn : UInt64) : H :=
  prod (min rn hn) fun u => one ⊞ vat rb rl u ⊞ vat hb hl u

/-! ## Equality kernels -/

/-- The initial state vector: one at state `i`. -/
@[inline] def ini (i s : UInt64) : H := if s == i then one else zero

@[inline] def sel8 (s : UInt64) (d0 d1 d2 d3 d4 d5 d6 d7 : H) : H :=
  if s == 0 then d0 else if s == 1 then d1 else if s == 2 then d2 else if s == 3 then d3
  else if s == 4 then d4 else if s == 5 then d5 else if s == 6 then d6 else d7

@[inline] def pick (xb yb : Bool) (p00 p01 p10 p11 : H) : H :=
  if xb then (if yb then p11 else p10) else (if yb then p01 else p00)

/-- The carry-bit sum of transition `k` of `eq_shifted_range`: from state
    `s = k / 2` (`4 carry + 2 ge + lt`) on bit `xb = k % 2`. -/
@[inline] def shSum (k : UInt64) (d : Bool) : UInt64 :=
  (if k % 2 == 1 then 1 else 0) + (if d then 1 else 0) + (if k / 2 / 4 % 2 == 1 then 1 else 0)

/-- The state transition `k` of `eq_shifted_range` leads to. -/
@[inline] def shNext (k : UInt64) (d lo hi full : Bool) : UInt64 :=
  let s := k / 2
  let xb := k % 2 == 1
  let ge := s / 2 % 2 == 1
  let lt := s % 2 == 1
  let nge := if xb && !lo then true else if !xb && lo then false else ge
  let nlt := if full then true else if !xb && hi then true else if xb && !hi then false else lt
  4 * (shSum k d / 2) + 2 * (if nge then 1 else 0) + (if nlt then 1 else 0)

/-- State `t` after one bit of `eq_shifted_range` (`KeyWeight.shiftedStep`):
    the sum over the transitions that lead to `t`. -/
@[inline] def shState (t : UInt64) (p00 p01 p10 p11 : H) (d lo hi full : Bool)
    (d0 d1 d2 d3 d4 d5 d6 d7 : H) : H :=
  sumIf 16 (fun k => shNext k d lo hi full == t) fun k =>
    sel8 (k / 2) d0 d1 d2 d3 d4 d5 d6 d7 ⊠ pick (k % 2 == 1) (shSum k d % 2 == 1) p00 p01 p10 p11

/-- The recurrence of `KeyWeight.shiftedRun` from bit `u`, ending in `dp[3] + dp[7]`. -/
@[specialize] def shRun (rb rl hb hl steps delta lo hi : UInt64) (full : Bool) (u : UInt64)
    (d0 d1 d2 d3 d4 d5 d6 d7 : H) : H :=
  if h : u < steps then
    let ru : H := vat rb rl u
    let hu : H := vat hb hl u
    let p00 := eqBit ru false ⊠ eqBit hu false
    let p01 := eqBit ru false ⊠ eqBit hu true
    let p10 := eqBit ru true ⊠ eqBit hu false
    let p11 := eqBit ru true ⊠ eqBit hu true
    let db := bit delta u
    let lb := bit lo u
    let hb' := full || bit hi u
    shRun rb rl hb hl steps delta lo hi full (u + 1)
      (shState 0 p00 p01 p10 p11 db lb hb' full d0 d1 d2 d3 d4 d5 d6 d7)
      (shState 1 p00 p01 p10 p11 db lb hb' full d0 d1 d2 d3 d4 d5 d6 d7)
      (shState 2 p00 p01 p10 p11 db lb hb' full d0 d1 d2 d3 d4 d5 d6 d7)
      (shState 3 p00 p01 p10 p11 db lb hb' full d0 d1 d2 d3 d4 d5 d6 d7)
      (shState 4 p00 p01 p10 p11 db lb hb' full d0 d1 d2 d3 d4 d5 d6 d7)
      (shState 5 p00 p01 p10 p11 db lb hb' full d0 d1 d2 d3 d4 d5 d6 d7)
      (shState 6 p00 p01 p10 p11 db lb hb' full d0 d1 d2 d3 d4 d5 d6 d7)
      (shState 7 p00 p01 p10 p11 db lb hb' full d0 d1 d2 d3 d4 d5 d6 d7)
  else d3 ⊞ d7
termination_by (steps - u).toNat
decreasing_by exact sub_succ_lt h

/-- `KeyWeight.shifted` of the vectors `(rb, rl, rn)` and `(hb, hl, hn)`. -/
@[specialize] def shifted (rb rl rn hb hl hn baseR baseRho count : UInt64) : H :=
  let l := rn
  if count == 0 then zero
  else if l == 0 then one
  else if baseR == 0 && baseRho == 0 && count == pow2 l then eqPair rb rl rn hb hl hn
  else
    let endR := baseR + count
    let delta := (baseRho + pow2 l - baseR % pow2 l) % pow2 l
    let full := endR == pow2 l
    let i : UInt64 := if full then 3 else 2
    shRun rb rl hb hl (min rn hn) delta baseR endR full 0
      (ini i 0) (ini i 1) (ini i 2) (ini i 3) (ini i 4) (ini i 5) (ini i 6) (ini i 7)

@[inline] def sel4 (s : UInt64) (d0 d1 d2 d3 : H) : H :=
  if s == 0 then d0 else if s == 1 then d1 else if s == 2 then d2 else d3

/-- The state transition `k` of `eq_range_sum` leads to: from state
    `s = k / 2` (`2 ge + lt`) on bit `k % 2`. -/
@[inline] def rgNext (k : UInt64) (lo hi full : Bool) : UInt64 :=
  let s := k / 2
  let xb := k % 2 == 1
  let ge := s / 2 % 2 == 1
  let lt := s % 2 == 1
  let nge := if xb && !lo then true else if !xb && lo then false else ge
  let nlt := if full then true else if !xb && hi then true else if xb && !hi then false else lt
  2 * (if nge then 1 else 0) + (if nlt then 1 else 0)

/-- State `t` after one bit of `eq_range_sum` (`KeyWeight.rangeStep`). -/
@[inline] def rgState (t : UInt64) (e0 e1 : H) (lo hi full : Bool) (d0 d1 d2 d3 : H) : H :=
  sumIf 8 (fun k => rgNext k lo hi full == t) fun k =>
    sel4 (k / 2) d0 d1 d2 d3 ⊠ (if k % 2 == 1 then e1 else e0)

@[specialize] def rgRun (rb rn lo hi : UInt64) (full : Bool) (u : UInt64) (d0 d1 d2 d3 : H) : H :=
  if h : u < rn then
    let ru : H := Ops.coord (rb + u)
    let e0 := eqBit ru false
    let e1 := eqBit ru true
    let lb := bit lo u
    let hb := full || bit hi u
    rgRun rb rn lo hi full (u + 1)
      (rgState 0 e0 e1 lb hb full d0 d1 d2 d3) (rgState 1 e0 e1 lb hb full d0 d1 d2 d3)
      (rgState 2 e0 e1 lb hb full d0 d1 d2 d3) (rgState 3 e0 e1 lb hb full d0 d1 d2 d3)
  else d3
termination_by (rn - u).toNat
decreasing_by exact sub_succ_lt h

/-- `KeyWeight.rangeSum` of the vector `(rb, rn)`. -/
@[specialize] def rangeSum (rb rn base count : UInt64) : H :=
  if count == 0 then zero
  else if base == 0 && count == pow2 rn then one
  else
    let full := base + count == pow2 rn
    let i : UInt64 := if full then 3 else 2
    rgRun rb rn base (base + count) full 0 (ini i 0) (ini i 1) (ini i 2) (ini i 3)

/-- `KeyWeight.tildeRun f 0` over the vector `(b, n)`. -/
@[specialize] def tildeRun (f b n : UInt64) : H :=
  prod n fun u =>
    let r : H := Ops.coord (b + u)
    one ⊞ r ⊞ r ⊠ Ops.xFrob ((f + u) % 64)

/-- `Dsig.Sheetpan.rsmSrc` with `64` for `none`. -/
@[inline] def rsmSrc (op dst period : UInt64) : UInt64 :=
  if (dst + 64 - op / 1048576 % 64) % period ≤ op / 67108864 % 64 then
    (min (dst + op / 16384 % 64) 63 + op / 256 % 64) % 64
  else 64

/-- `Dsig.Sheetpan.srcBit` with `64` for `none`. -/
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

/-- `KeyWeight.shiftBilinear` with `rJ = (jb, jn)` and `rhoJ = (hb, hn)`. -/
@[specialize] def shiftBilinear (op jb jn hb hn : UInt64) : H :=
  sumIf 64 (fun dst => srcBit op dst < 64) fun dst =>
    eqIdx jb jn dst ⊠ eqIdx hb hn (srcBit op dst)

/-! ## Kept kernels

`shifted`, `shiftBilinear` and `tildeRun` read only their arguments, the key's
words and the point, and a key asks for the same few again and again: every
term of a row names one of a few dozen word operations, and most rows of a
region cover the same lanes. `Kept` is how their callers reach them, so that an
implementation can answer a repeated call from the first one's result. `KeptLaws`
says that it does: whatever is proved of the three functions then holds of it. -/

/-- The three kernels as their callers read them. -/
class Kept (H : Type) where
  shifted : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → H
  shiftBilinear : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → H
  tildeRun : UInt64 → UInt64 → UInt64 → H

/-- A kept kernel is the kernel. -/
class KeptLaws (H : Type) [Ops H] [Kept H] : Prop where
  shifted_eq : ∀ rb rl rn hb hl hn baseR baseRho count,
    (Kept.shifted rb rl rn hb hl hn baseR baseRho count : H) = shifted rb rl rn hb hl hn baseR baseRho count
  shiftBilinear_eq : ∀ op jb jn hb hn, (Kept.shiftBilinear op jb jn hb hn : H) = shiftBilinear op jb jn hb hn
  tildeRun_eq : ∀ f b n, (Kept.tildeRun f b n : H) = tildeRun f b n

/-- Without an implementation of its own, an instance computes them each time. -/
instance (priority := low) instKept : Kept H := ⟨shifted, shiftBilinear, tildeRun⟩

instance : @KeptLaws H _ instKept :=
  @KeptLaws.mk H _ instKept (fun _ _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl)

end ops

@[extern "sp_kept_shifted", never_extract] opaque cShifted :
  UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "sp_kept_shift_bilinear", never_extract] opaque cShiftBilinear :
  UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "sp_kept_tilde_run", never_extract] opaque cTildeRun : UInt64 → UInt64 → UInt64 → UInt64 → UInt64

/-- The host's kernels. That the first call with a list of arguments returns what the export of the kernel
    (`sp_shifted`, `sp_shift_bilinear`, `sp_tilde_run`) returns, and every later one the same handle, is left to it. -/
instance instKeptHd (cx : UInt64) : Kept (Hd cx) := ⟨cShifted cx, cShiftBilinear cx, cTildeRun cx⟩

section ops

variable {H : Type} [Ops H] [Kept H]

local infixl:65 " ⊞ " => Ops.add
local infixl:70 " ⊠ " => Ops.mul

/-- `KeyWeight.child`. -/
@[specialize] def child (rb rn hb hn baseR baseRho count : UInt64) : H :=
  if count == 0 then zero
  else
    let rho0 := eqBit (vat hb hn 0) (baseRho % 2 == 1)
    let top : H := vat rb rn (sub0 rn 1)
    let lo := sub0 rn 1
    let half := pow2 lo
    let endR := baseR + count
    let low := if baseR < half then
        (one ⊞ top) ⊠ rho0 ⊠
          Kept.shifted rb lo lo (hb + 1) (sub0 hn 1) (sub0 hn 1) baseR (baseRho / 2) (min endR half - baseR)
      else zero
    let high := if endR > half then
        let start := max baseR half
        top ⊠ rho0 ⊠ Kept.shifted rb lo lo (hb + 1) (sub0 hn 1) (sub0 hn 1) (start - half)
          (baseRho / 2 + (start - baseR)) (endR - start)
      else zero
    low ⊞ high

/-- `KeyWeight.stride4`. -/
@[specialize] def stride4 (rb rn hb hn baseR baseRho count : UInt64) : H :=
  if count == 0 then zero
  else
    let rhoLo : H := eqIdx hb (min 2 hn) (baseRho % 4)
    let lo := sub0 rn 2
    let quarter := pow2 lo
    let endR := baseR + count
    sumIf 4 (fun q => !(endR ≤ q * quarter || baseR ≥ q * quarter + quarter)) fun q =>
      let qLo := q * quarter
      let a := max baseR qLo
      let e := min endR (qLo + quarter)
      eqIdx (rb + lo) (sub0 rn lo) q ⊠ rhoLo ⊠
        Kept.shifted rb lo lo (hb + 2) (sub0 hn 2) (sub0 hn 2) (a - qLo) (baseRho / 4 + (a - baseR)) (e - a)

/-- `l + d` as an integer, then `Int.toNat`, for a lane reference's sign and magnitude. -/
@[inline] def offset (l sign mag : UInt64) : UInt64 :=
  if sign == 0 then l + mag else sub0 l mag

/-- `KeyWeight.laneWeight` of the lane reference at word `o`. -/
@[specialize] def laneWeight (o rb rn hb hn start count : UInt64) : H :=
  let tag := rd H o
  let sign := rd H (o + 1)
  let mag := rd H (o + 2)
  if tag == 0 then Kept.shifted rb rn rn hb hn hn start start count
  else if tag == 1 then Kept.shifted rb rn rn hb hn hn start (offset start sign mag) count
  else if tag == 2 then child rb rn hb hn start (offset (2 * start) sign mag) count
  else if tag == 3 then stride4 rb rn hb hn start (offset (4 * start) sign mag) count
  else rangeSum rb rn start count ⊠ eqIdx hb hn mag

/-! ## Constants and layout -/

/-- `KeyWeight.tildeGf frob` of the vector `(b, n)`. -/
@[inline] def tildeGf (frob b n : UInt64) : H := Kept.tildeRun (frob % 64) b (min 6 n)

/-- `KeyWeight.tildeBeta frob` of the vector whose first six entries are
    `(lb, ln)` and whose next three are `(kb, kn)`. -/
@[specialize] def tildeBeta2 (frob lb ln kb kn : UInt64) : H :=
  let f := frob % 320
  (eqIdx kb kn 0 ⊞ sum 4 fun i => eqIdx kb kn (i + 1) ⊠ Ops.yPow f (i + 1)) ⊠ Kept.tildeRun f lb ln

/-- `KeyWeight.tildeBeta frob` of the vector `(b, n)`. -/
@[inline] def tildeBeta (frob b n : UInt64) : H :=
  tildeBeta2 frob b (min 6 n) (b + 6) (min 3 (sub0 n 6))

/-- Segment `s` (`Layout.seg`, the default past the end). -/
@[inline] def segVars (H : Type) [Ops H] (s : UInt64) : UInt64 :=
  if s < rd H 1 then rd H (rd H 2 + 2 * s) else 0
@[inline] def segOffset (H : Type) [Ops H] (s : UInt64) : UInt64 :=
  if s < rd H 1 then rd H (rd H 2 + 2 * s + 1) else 0

@[inline] def wordStart (H : Type) [Ops H] (s : UInt64) : UInt64 := segOffset H s / 64

/-- `KeyWeight.segSel` on the vector `(b, n)`. -/
@[inline] def segSel (s b n : UInt64) : H :=
  let v := segVars H s
  eqIdx (b + v) (sub0 n v) (segOffset H s / pow2 v)

/-- `KeyWeight.constBits`. -/
@[specialize] def constBits (w jb jn : UInt64) : H :=
  sumIf 64 (fun j => bit w j) fun j => eqIdx jb jn j

/-! ## Word regions -/

/-- `KeyWeight.wordSide` of the side at word `o` (count, offset, constant). -/
@[specialize] def wordSide (o start count jb jn lb ln hjb hjn hwb hwn hlb hln : UInt64) : H :=
  let off := rd H (o + 1)
  sum (rd H o) fun t =>
    let e := off + 5 * t
    laneWeight (e + 2) lb ln hlb hln start count ⊠ eqIdx hwb hwn (rd H e) ⊠
      Kept.shiftBilinear (rd H (e + 1)) jb jn hjb hjn

/-- `KeyWeight.wordWeight` of the region at word `g`, at `rho = (hb, hn)`. -/
@[specialize] def wordWeight (g jb jn ib iN lb ln hb hn : UInt64) (gamma : H) : H :=
  let wv := rd H (g + 2)
  let hjn := min 6 hn
  let hwb := hb + 6
  let hwn := min wv (sub0 hn 6)
  let hlb := hb + 6 + wv
  let hln := sub0 hn (6 + wv)
  let rows := rd H (g + 5)
  sumIf (rd H (g + 4)) (fun i => rd H (rows + 18 * i + 1) != 0) fun i =>
    let r := rows + 18 * i
    let st := rd H r
    let ct := rd H (r + 1)
    eqIdx ib iN i ⊠
      (wordSide (r + 2) st ct jb jn lb ln hb hjn hwb hwn hlb hln ⊞
        gamma ⊠ (wordSide (r + 5) st ct jb jn lb ln hb hjn hwb hwn hlb hln ⊞
          gamma ⊠ wordSide (r + 8) st ct jb jn lb ln hb hjn hwb hwn hlb hln))

/-- `KeyWeight.wordCross` of the region at word `g`, at `rho = (hb, hn)`. -/
@[specialize] def wordCross (g jb jn ib iN lb ln hb hn : UInt64) (gamma : H) : H :=
  let rows := rd H (g + 5)
  sumIf (rd H (g + 4)) (fun i => rd H (rows + 18 * i + 11) != 0 && rd H (rows + 18 * i + 1) != 0)
    fun i =>
      let r := rows + 18 * i
      let st := rd H r
      let ct := rd H (r + 1)
      let seg := rd H (r + 12)
      let wv := rd H (r + 14)
      let lv := rd H (r + 15)
      let hwb := hb + 6
      let hwn := min wv (sub0 hn 6)
      let hlb := hb + 6 + wv
      let hln := min lv (sub0 hn (6 + wv))
      let n := max ln hln
      gamma ⊠ eqIdx ib iN i ⊠ segSel seg hb hn ⊠ Kept.shiftBilinear (rd H (r + 17)) jb jn hb (min 6 hn) ⊠
        eqIdx hwb hwn (rd H (r + 13)) ⊠
        Kept.shifted lb ln n hlb hln n st (rd H (r + 16)) ct

/-- `KeyWeight.wordConst` of the region at word `g`. -/
@[specialize] def wordConst (g jb jn ib iN lb ln : UInt64) (gamma : H) : H :=
  let rows := rd H (g + 5)
  sumIf (rd H (g + 4)) (fun i => rd H (rows + 18 * i + 1) != 0) fun i =>
    let r := rows + 18 * i
    eqIdx ib iN i ⊠ rangeSum lb ln (rd H r) (rd H (r + 1)) ⊠
      (constBits (rd H (r + 4)) jb jn ⊞
        gamma ⊠ (constBits (rd H (r + 7)) jb jn ⊞ gamma ⊠ constBits (rd H (r + 10)) jb jn))

/-! ## Extension regions -/

/-- `KeyWeight.termBasis` of the term at word `e`, at `rhoBit = (hb, hn)`. -/
@[specialize] def termBasis (e hb hn : UInt64) : H :=
  if rd H (e + 5) == 0 then tildeBeta (rd H (e + 1)) hb hn
  else eqIdx (hb + 6) (min 3 (sub0 hn 6)) (rd H (e + 6)) ⊠ tildeGf (rd H (e + 1)) hb hn

/-- `KeyWeight.extSide` of the side at word `o`. -/
@[specialize] def extSide (o start count lb ln hbb hbn hsb hsn hlb hln : UInt64) : H :=
  let off := rd H (o + 1)
  sum (rd H o) fun t =>
    let e := off + 7 * t
    laneWeight (e + 2) lb ln hlb hln start count ⊠ eqIdx hsb hsn (rd H e) ⊠ termBasis e hbb hbn

/-- `Region.packedSlots`' count: `min 64 (2 ^ slotVars)`. -/
@[inline] def slotSpan (sv : UInt64) : UInt64 := if sv ≥ 6 then 64 else pow2 sv

/-- `KeyWeight.extWeight` of the region at word `g`. The tail point is
    `tBit = (tbb, tbn)`, `tSlot = (tsb, tsn)`, `tLane = (tlb, tln)`. -/
@[specialize] def extWeight (g ib iN lb ln tbb tbn tsb tsn tlb tln hb hn : UInt64)
    (gamma : H) : H :=
  let lv := rd H (g + 1)
  let sv := rd H (g + 2)
  let hbn := min 9 hn
  let hsb := hb + 9
  let hsn := min sv (sub0 hn 9)
  let hlb := hb + 9 + sv
  let hln := sub0 hn (9 + sv)
  let rowsAt := rd H (g + 9)
  let rows := sumIf (rd H (g + 8)) (fun i => rd H (rowsAt + 23 * i + 1) != 0) fun i =>
    let r := rowsAt + 23 * i
    let st := rd H r
    let ct := rd H (r + 1)
    eqIdx ib iN i ⊠
      (extSide (r + 2) st ct lb ln hb hbn hsb hsn hlb hln ⊞
        gamma ⊠ (extSide (r + 9) st ct lb ln hb hbn hsb hsn hlb hln ⊞
          gamma ⊠ extSide (r + 16) st ct lb ln hb hbn hsb hsn hlb hln))
  let tkb := tbb + 6
  let tkn := min 3 (sub0 tbn 6)
  let hkb := hb + 6
  let hkn := min 3 (sub0 hbn 6)
  let high := sum 3 fun k => eqIdx tkb tkn (k + 5) ⊠ eqIdx hkb hkn (k + 5)
  let packed := rd H (g + 3)
  let slots := eqPair tsb tsn tsn hsb hsn hsn ⊞
    sumIf (slotSpan sv) (fun s => bit packed s) fun s => eqIdx tsb tsn s ⊠ eqIdx hsb hsn s
  let n := pow2 lv
  let ts := min (rd H (g + 5)) n
  let te := if rd H (g + 6) == 0 then n else min (rd H (g + 7)) n
  let lanes := if ts == 0 && sub0 te ts == n then eqPair tlb tln tln hlb hln hln
    else Kept.shifted tlb tln tln hlb hln hln ts ts (sub0 te ts)
  rows ⊞ gamma ⊠ gamma ⊠ gamma ⊠ slots ⊠ lanes ⊠ eqPair tbb (min 6 tbn) (min 6 tbn) hb (min 6 hbn) (min 6 hbn) ⊠ high

/-- `KeyWeight.extConst` of the region at word `g`. -/
@[specialize] def extConst (g ib iN lb ln : UInt64) (gamma : H) : H :=
  let rowsAt := rd H (g + 9)
  sumIf (rd H (g + 8)) (fun i => rd H (rowsAt + 23 * i + 1) != 0) fun i =>
    let r := rowsAt + 23 * i
    eqIdx ib iN i ⊠ rangeSum lb ln (rd H r) (rd H (r + 1)) ⊠
      (Ops.ext (r + 4) ⊞ gamma ⊠ (Ops.ext (r + 11) ⊞ gamma ⊠ Ops.ext (r + 18)))

/-! ## Links -/

/-- `KeyWeight.strided` with `tauL = (lb, ln)` and `rhoHi = (hb, hn)`. -/
@[specialize] def strided (lb ln hb hn base stride count : UInt64) : H :=
  if count == 0 then zero
  else
    let hib := hb + stride
    let hin := sub0 hn stride
    let n := max ln hin
    eqIdx hb (min stride hn) (base % pow2 stride) ⊠
      Kept.shifted lb ln n hib hin n 0 (base / pow2 stride) count

/-- 5-limb `BinExt` slot factor `Σ_{i < 5} eqIdx(tauP, 5*j + i) * eqIdx(rho[..3], i)`,
    shared across all link and triple rules via `Arena::shared`. -/
@[inline] def slotLimbFac (pb pn hb j : UInt64) : H :=
  sum 5 fun i => eqIdx pb pn (5 * j + i) ⊠ eqIdx hb 3 i

@[inline] def offAt (H : Type) [Ops H] (ptr recStep col pi : UInt64) : UInt64 :=
  rd H (ptr + recStep * pi + col)

/-- Whether `np` offsets from `base` form `np / 5` 8-word-aligned 5-limb `BinExt` slots. -/
@[inline] def isSlotSide (H : Type) [Ops H] (base np ptr recStep col : UInt64) : Bool :=
  10 ≤ np && np % 5 == 0 &&
    all (np / 5) fun j =>
      let w0 := base + offAt H ptr recStep col (5 * j)
      w0 % 8 == 0 && all 5 fun i => offAt H ptr recStep col (5 * j + i) == offAt H ptr recStep col (5 * j) + i

/-- One side of a `ct = 1` fixed-lane `Link` rule across `np` items, contracting 5-limb `BinExt`
    slots (`SlotEquality`) and factoring shared high `EqTable` blocks above 12 bits. -/
@[specialize] def fixedSide (pb pn hb hn base np ptr recStep col : UInt64) : H :=
  if np == 0 then zero
  else if 3 ≤ hn && isSlotSide H base np ptr recStep col then
    let ns := np / 5
    let q0 := (base + offAt H ptr recStep col 0) / 8
    if 15 < hn && all ns (fun j => ((base + offAt H ptr recStep col (5 * j)) / 8) / 4096 == q0 / 4096) then
      (sum ns fun j => slotLimbFac pb pn hb j ⊠ eqIdx (hb + 3) 12 (((base + offAt H ptr recStep col (5 * j)) / 8) % 4096)) ⊠
        eqIdx (hb + 15) (hn - 15) (q0 / 4096)
    else
      sum ns fun j => slotLimbFac pb pn hb j ⊠ eqIdx0 (hb + 3) (hn - 3) ((base + offAt H ptr recStep col (5 * j)) / 8)
  else if 12 < hn && all np (fun pi => (base + offAt H ptr recStep col pi) / 4096 == (base + offAt H ptr recStep col 0) / 4096) then
    (sum np fun pi => eqIdx pb pn pi ⊠ eqIdx hb 12 ((base + offAt H ptr recStep col pi) % 4096)) ⊠
      eqIdx (hb + 12) (hn - 12) ((base + offAt H ptr recStep col 0) / 4096)
  else
    sum np fun pi => eqIdx pb pn pi ⊠ eqIdx hb hn (base + offAt H ptr recStep col pi)

/-- One side of a `Link` or `Triple` rule across `np` items, factoring `Kept.shifted` out of the
    `pi` sum whenever every item shares the high block `base / 2^stride`, and contracting 5-limb
    `BinExt` slots when aligned. -/
@[specialize] def stridedSide (pb pn lb ln hb hn base stride ct np ptr recStep col : UInt64) : H :=
  if ct == 0 || np == 0 then zero
  else if stride < 64 && all np (fun pi => (base + offAt H ptr recStep col pi) / pow2 stride == base / pow2 stride) then
    let hib := hb + stride
    let hin := sub0 hn stride
    let n := max ln hin
    let lowSum :=
      if 3 ≤ stride && 3 ≤ hn && isSlotSide H base np ptr recStep col then
        let ns := np / 5
        let mid := min stride hn - 3
        sum ns fun j =>
          slotLimbFac pb pn hb j ⊠
            eqIdx0 (hb + 3) mid (((base + offAt H ptr recStep col (5 * j)) % pow2 stride) / 8)
      else
        sum np fun pi => eqIdx pb pn pi ⊠ eqIdx hb (min stride hn) ((base + offAt H ptr recStep col pi) % pow2 stride)
    lowSum ⊠ Kept.shifted lb ln n hib hin n 0 (base / pow2 stride) ct
  else
    sum np fun pi => eqIdx pb pn pi ⊠ strided lb ln hb hn (base + offAt H ptr recStep col pi) stride ct

/-- `KeyWeight.linkWeight`. -/
@[specialize] def linkWeight (rb rn lb ln pb pn : UInt64) (betaT : H) (hb hn : UInt64) : H :=
  let ranges := sumIf (rd H 7) (fun ri => rd H (rd H 8 + 9 * ri + 6) != 0) fun ri =>
    let r := rd H 8 + 9 * ri
    let s := wordStart H (rd H r) + rd H (r + 1)
    let d := wordStart H (rd H (r + 3)) + rd H (r + 4)
    let ct := rd H (r + 6)
    let np := rd H (r + 7)
    let pairs := rd H (r + 8)
    eqIdx rb rn ri ⊠
      if ct == 1 && hn ≤ 26 then
        eqIdx lb ln 0 ⊠
          (fixedSide pb pn hb hn s np pairs 2 0 ⊞
            fixedSide pb pn hb hn d np pairs 2 1)
      else
        stridedSide pb pn lb ln hb hn s (rd H (r + 2)) ct np pairs 2 0 ⊞
          stridedSide pb pn lb ln hb hn d (rd H (r + 5)) ct np pairs 2 1
  let triples := sumIf (rd H 9) (fun ti => rd H (rd H 10 + 12 * ti + 9) != 0) fun ti =>
    let t := rd H 10 + 12 * ti
    let a := wordStart H (rd H t) + rd H (t + 1)
    let b := wordStart H (rd H (t + 3)) + rd H (t + 4)
    let c := wordStart H (rd H (t + 6)) + rd H (t + 7)
    let ct := rd H (t + 9)
    let np := rd H (t + 10)
    let tr := rd H (t + 11)
    betaT ⊠ eqIdx rb rn ti ⊠
      (stridedSide pb pn lb ln hb hn a (rd H (t + 2)) ct np tr 3 0 ⊞
        stridedSide pb pn lb ln hb hn b (rd H (t + 5)) ct np tr 3 1 ⊞
        stridedSide pb pn lb ln hb hn c (rd H (t + 8)) ct np tr 3 2)
  ranges ⊞ triples

/-- `KeyWeight.dynWeight`. -/
@[specialize] def dynWeight (rb rn hb hn : UInt64) : H :=
  sum (rd H 11) fun fi => eqIdx rb rn fi ⊠ eqIdx hb hn (rd H (rd H 12 + fi))

/-! ## FFT -/

@[inline] def fftTuple (H : Type) [Ops H] : Bool := rd H 16 != 0
@[inline] def finalVars (H : Type) [Ops H] : UInt64 := rd H 17
@[inline] def dFinal (H : Type) [Ops H] : UInt64 := rd H 17 + rd H 18
@[inline] def batchVars (H : Type) [Ops H] : UInt64 := rd H 19

/-- `KeyWeight.fftWeight` at `rho = (hb, hn)`. -/
@[specialize] def fftWeight (r0b r0n bb bn cb cn hb hn : UInt64) (scCw scCoeffs : H) : H :=
  let d := dFinal H
  let bv := batchVars H
  let tuple := fftTuple H
  let pos : UInt64 := if tuple then 9 else 6
  let limb : UInt64 := if tuple then 6 else 6 + d
  let cwSeg := rd H 20
  let block := sub0 (segVars H cwSeg) bv
  let wCw := scCw ⊠ segSel cwSeg hb hn ⊠
    eqPair bb bn bn (hb + block) (min bv (sub0 hn block)) (min bv (sub0 hn block)) ⊠
    eqPair r0b r0n r0n (hb + pos) (min d (sub0 hn pos)) (min d (sub0 hn pos)) ⊠
    tildeBeta2 0 hb (min 6 hn) (hb + limb) (min 3 (sub0 hn limb))
  let csSeg := rd H 21
  let coeffVars := 9 + finalVars H
  let blocks := coeffVars + bv
  let wCoeffs := scCoeffs ⊠ segSel csSeg hb hn ⊠
    eqIdx (hb + blocks) (min (sub0 (segVars H csSeg) blocks) (sub0 hn blocks)) (rd H 22 / pow2 bv) ⊠
    eqPair bb bn bn (hb + coeffVars) (min bv (sub0 hn coeffVars)) (min bv (sub0 hn coeffVars)) ⊠
    tildeBeta 0 hb (min 9 hn) ⊠
    eqPair cb cn cn (hb + 9) (min (finalVars H) (sub0 hn 9)) (min (finalVars H) (sub0 hn 9))
  wCw ⊞ wCoeffs

/-! ## Transcript and squeeze -/

/-- `KeyWeight.mono` of the ladder of `n` coordinates from `b`, width `w`. -/
@[inline] def mono (b n w i : UInt64) : H :=
  if w ≤ n then Ops.mono b w i
  else prod w fun u => if bit i u then vat b n u else one

@[inline] def mono0 (b n w i : UInt64) : H :=
  if w == 0 then one else mono b n w i

@[inline] def sel18 (c : UInt64)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 : H) : H :=
  if c == 0 then d0 else if c == 1 then d1 else if c == 2 then d2 else if c == 3 then d3
  else if c == 4 then d4 else if c == 5 then d5 else if c == 6 then d6 else if c == 7 then d7
  else if c == 8 then d8 else if c == 9 then d9 else if c == 10 then d10 else if c == 11 then d11
  else if c == 12 then d12 else if c == 13 then d13 else if c == 14 then d14 else if c == 15 then d15
  else if c == 16 then d16 else d17

@[inline] def cbSum (k s1 : UInt64) (ab : Bool) : UInt64 :=
  (if ab then 1 else 0) + (if k % 2 == 1 then s1 else 0) + (k / 2)

@[inline] def cbState (t s1 : UInt64) (ab : Bool) (p00 p01 p10 p11 : H)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 : H) : H :=
  if s1 < t then zero
  else
    sumIf (2 * (s1 + 1)) (fun k => cbSum k s1 ab / 2 == t) fun k =>
      sel18 (k / 2) d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 ⊠
        pick (k % 2 == 1) (cbSum k s1 ab % 2 == 1) p00 p01 p10 p11

/-- Carry-automaton recurrence over an aligned subcube `t < 2^steps`, reading the single
    `MonoTable` rooted at `z` via shifted indices `(a + c) * 2^(zOff + steps)` so zero auxiliary
    monomial tables are allocated. -/
@[specialize] def cbRun (z zw w zOff s1 hb hn steps a u : UInt64)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 : H) : H :=
  if h : u < steps then
    let zu : H := if zOff + u < w then vat z zw (zOff + u) else one
    let e0 : H := if u < hn then eqBit (Ops.coord (hb + u)) false else one
    let e1 : H := if u < hn then eqBit (Ops.coord (hb + u)) true else one
    let p00 := e0
    let p01 := e0 ⊠ zu
    let p10 := e1
    let p11 := e1 ⊠ zu
    let ab := a % 2 == 1
    cbRun z zw w zOff s1 hb hn steps (a / 2) (u + 1)
      (cbState 0 s1 ab p00 p01 p10 p11 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17)
      (cbState 1 s1 ab p00 p01 p10 p11 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17)
      (cbState 2 s1 ab p00 p01 p10 p11 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17)
      (cbState 3 s1 ab p00 p01 p10 p11 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17)
      (cbState 4 s1 ab p00 p01 p10 p11 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17)
      (cbState 5 s1 ab p00 p01 p10 p11 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17)
      (cbState 6 s1 ab p00 p01 p10 p11 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17)
      (cbState 7 s1 ab p00 p01 p10 p11 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17)
      (cbState 8 s1 ab p00 p01 p10 p11 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17)
      (cbState 9 s1 ab p00 p01 p10 p11 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17)
      (cbState 10 s1 ab p00 p01 p10 p11 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17)
      (cbState 11 s1 ab p00 p01 p10 p11 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17)
      (cbState 12 s1 ab p00 p01 p10 p11 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17)
      (cbState 13 s1 ab p00 p01 p10 p11 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17)
      (cbState 14 s1 ab p00 p01 p10 p11 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17)
      (cbState 15 s1 ab p00 p01 p10 p11 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17)
      (cbState 16 s1 ab p00 p01 p10 p11 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17)
      (cbState 17 s1 ab p00 p01 p10 p11 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17)
  else
    let sh := zOff + steps
    sum (s1 + 1) fun c =>
      sel18 c d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 ⊠
        if sh < w && sh < 64 then mono0 z zw w ((a + c) * pow2 sh) else one
termination_by (steps - u).toNat
decreasing_by exact sub_succ_lt h

/-- One aligned dyadic block `[b, b + 2^sh)` (`2^sh ∣ b`) of `mono * eqIdx`. -/
@[specialize] def cbBlock (z zw w zOff s1 hb hn a b sh : UInt64) : H :=
  eqIdx0 (hb + sh) (sub0 hn sh) (b / pow2 sh) ⊠
    cbRun z zw w zOff s1 hb hn sh a 0
      one zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero

/-- Dyadic decomposition of `Σ_{i < count} mono(a + i * s1) * eqIdx(b + i)`. -/
@[specialize] def dyadicRun (z zw w zOff s1 hb hn a b count : UInt64) (acc : H) : H :=
  if _h : 0 < count then
    let sh := validShift b count
    let step := pow2 sh
    dyadicRun z zw w zOff s1 hb hn (a + step * s1) (b + step) (count - step)
      (acc ⊞ cbBlock z zw w zOff s1 hb hn a b sh)
  else acc
termination_by count.toNat
decreasing_by exact dyadic_dec b _h

/-- Whether `(s1, s2)` takes the `O(log count)` carry-automaton path. -/
@[inline] def canFast (s1 s2 : UInt64) : Bool :=
  let ok1 := if s1 == 0 then true else
    let k1 := ctz s1
    let k1 := if k1 < 64 && s1 % pow2 k1 == 0 then k1 else 0
    let s1' := s1 / pow2 k1
    0 < s1' && s1' ≤ 17
  let ok2 := if s2 == 0 then true else
    let k2 := ctz s2
    let k2 := if k2 < 64 && s2 % pow2 k2 == 0 then k2 else 0
    s2 / pow2 k2 == 1
  ok1 && ok2

/-- Core `O(log count)` bit-carry evaluator for `s1 > 0` and `s2 > 0`. -/
@[specialize] def monoEqApCore (z zw w hb hn off s1 base s2 count : UInt64) : H :=
  let k1 := ctz s1
  let k1 := if k1 < 64 && s1 % pow2 k1 == 0 then k1 else 0
  let s1' := s1 / pow2 k1
  let k2 := ctz s2
  let k2 := if k2 < 64 && s2 % pow2 k2 == 0 then k2 else 0
  let s2' := s2 / pow2 k2
  if 0 < s1' && s1' ≤ 17 && s2' == 1 then
    mono0 z zw w (off % pow2 (min w k1)) ⊠
      eqIdx0 hb (min k2 hn) (base % pow2 k2) ⊠
      dyadicRun z zw w k1 s1' (hb + k2) (sub0 hn k2)
        (off / pow2 k1) (base / pow2 k2) count zero
  else
    sum count fun i => mono0 z zw w (off + i * s1) ⊠ eqIdx0 hb hn (base + i * s2)

/-- `Σ_{i < count} mono(z, zw, w, off + i * s1) * eqIdx0(hb, hn, base + i * s2)` in `O(log count)`. -/
@[specialize] def monoEqAp (z zw w hb hn off s1 base s2 count : UInt64) : H :=
  if count == 0 then zero
  else if count == 1 then mono0 z zw w off ⊠ eqIdx0 hb hn base
  else if s1 == 0 && s2 == 0 then
    if count % 2 == 1 then mono0 z zw w off ⊠ eqIdx0 hb hn base else zero
  else if s1 == 0 then
    mono0 z zw w off ⊠ monoEqApCore z zw 0 hb hn 0 1 base s2 count
  else if s2 == 0 then
    eqIdx0 hb hn base ⊠ monoEqApCore z zw w hb 0 off s1 0 1 count
  else
    monoEqApCore z zw w hb hn off s1 base s2 count

/-- `Transcript.liftWidth`. -/
@[inline] def trLiftWidth (H : Type) [Ops H] : UInt64 :=
  let consts := loop (rd H 27) (fun m j =>
    let c := rd H 28 + 3 * j
    max m (rd H c + rd H (c + 1))) 0 0
  let spans := loop (rd H 34) (fun m j =>
    let s := rd H 35 + 8 * j
    let words := if rd H (s + 6) != 0 then 5 * rd H (s + 7) else rd H (s + 7)
    max m (rd H s + sub0 (rd H (s + 4)) 1 * rd H (s + 5) + words)) 0 0
  let table := if rd H 29 == 0 then 0 else
    loop (rd H 32) (fun m j =>
      let e := rd H 33 + 4 * j
      loop (rd H (e + 2)) (fun m k =>
        let o := rd H (e + 3) + 3 * k
        max m (rd H o + sub0 (rd H (o + 2)) 1 * rd H (o + 1) + rd H (e + 1))) 0 m) 0 0
  bitsOf (sub0 (max (rd H 24 * 16) (max consts (max spans table))) 1)

/-- `Squeeze.liftWidth`. -/
@[inline] def sqLiftWidth (H : Type) [Ops H] : UInt64 :=
  bitsOf (sub0 (loop (rd H 39) (fun acc j =>
    let r := rd H 40 + 5 * j
    acc + rd H (r + 2) * rd H (r + 3)) 0 0) 1)

/-- `KeyWeight.trTarget` with the ladder of `zw` coordinates from `z`. -/
@[specialize] def trTarget (z zw : UInt64) (eta : H) : H :=
  let w := trLiftWidth H
  let value := sum (rd H 27) fun j =>
    let c := rd H 28 + 3 * j
    let base := rd H c
    let ws := rd H (c + 2)
    sumIf (rd H (c + 1)) (fun i => rd H (ws + i) != 0) fun i =>
      mono z zw w (base + i) ⊠ Ops.gf (rd H (ws + i))
  let top := monoEqAp z zw w 0 0 0 16 0 1 (rd H 24)
  let domain := sum (rd H 25) fun j =>
    let r := rd H 26 + 4 * j
    let k := rd H (r + 3)
    if k == 16 then
      eta ⊠ monoEqAp z zw w 0 0 (rd H r * 16) (rd H (r + 1) * 16) 0 1 (rd H (r + 2))
    else
      monoEqAp z zw w 0 0 (rd H r * 16 + k) (rd H (r + 1) * 16) 0 1 (rd H (r + 2))
  value ⊞ top ⊠ eta ⊠ Ops.gf ((0x80 : UInt64) <<< 56) ⊞ domain ⊠ Ops.gf 0x30

/-- `Transcript.fresh`. -/
@[inline] def fresh (H : Type) [Ops H] (p : UInt64) : Bool :=
  p == 0 || loop (rd H 36) (fun acc j => acc || rd H (rd H 37 + j) == p) 0 false

/-- The scalar short-circuit accumulator tests precisely the indicated suffix. -/
private theorem allFrom (n : UInt64) (p : UInt64 → Bool) (i : UInt64) (a : Bool) :
    loop n (fun acc j => acc && p j) i a = true ↔
      a = true ∧ ∀ j : UInt64, i.toNat ≤ j.toNat → j.toNat < n.toNat → p j = true := by
  induction i, a using loop.induct n (fun acc j => acc && p j) with
  | case1 i a h ih =>
    rw [loop, dite_eq_left h, ih, Bool.and_eq_true]
    have hi := UInt64.lt_iff_toNat_lt.mp h
    have hi' : (i + 1).toNat = i.toNat + 1 := by
      have := n.toNat_lt
      rw [UInt64.toNat_add]; simp; omega
    rw [hi']
    constructor
    · rintro ⟨⟨ha, hp⟩, rest⟩
      refine ⟨ha, fun j hj hn => ?_⟩
      by_cases e : i.toNat = j.toNat
      · exact (UInt64.toNat_inj.mp e) ▸ hp
      · exact rest j (by omega) hn
    · rintro ⟨ha, hp⟩
      exact ⟨⟨ha, hp i (by omega) hi⟩, fun j hj => hp j (by omega)⟩
  | case2 i a h =>
    rw [loop, dite_eq_right h]
    have hi := mt UInt64.lt_iff_toNat_lt.mpr h
    exact ⟨fun ha => ⟨ha, fun j hj hn => by omega⟩, And.left⟩

private theorem all_range (n : UInt64) (p : UInt64 → Bool) :
    all n p = true ↔ ∀ j : UInt64, j.toNat < n.toNat → p j = true := by
  simp [all, allFrom]

/-- Adjacent strictly increasing positions imply the whole prefix is smaller. -/
private theorem earlier_lt (pos : UInt64 → UInt64) (n : UInt64)
    (h : all n (fun j => j == 0 || decide (pos (j - 1) < pos j)) = true)
    (i j : UInt64) (hij : i.toNat < j.toNat) (hj : j.toNat < n.toNat) :
    (pos i).toNat < (pos j).toNat := by
  have step := (all_range _ _).mp h j hj
  have nz : j ≠ 0 := by intro e; subst j; simp at hij
  simp only [Bool.or_eq_true, beq_iff_eq, nz, false_or, decide_eq_true_eq,
    UInt64.lt_iff_toNat_lt] at step
  have pred : (j - 1).toNat = j.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega)), UInt64.toNat_one]
  by_cases e : i.toNat = (j - 1).toNat
  · rw [UInt64.toNat_inj.mp e]; exact step
  · exact Nat.lt_trans (earlier_lt pos n h i (j - 1) (by omega) (by omega)) step
termination_by j.toNat
decreasing_by omega

/-- A repeated position contributes only at its first occurrence. -/
@[inline] def restartSum (n tc : UInt64) (pos : UInt64 → UInt64) (term : UInt64 → H) : H :=
  sumIf n (fun j =>
    let p := pos j
    0 < p && p < tc && all j (fun k => pos k != p)) term

@[inline] private def restartSumFast (n tc : UInt64) (pos : UInt64 → UInt64) (term : UInt64 → H) : H :=
  let ordered := all n fun j => j == 0 || decide (pos (j - 1) < pos j)
  sumIf n (fun j =>
    let p := pos j
    0 < p && p < tc && ((ordered && j < n) || all j (fun k => pos k != p))) term

@[csimp] private theorem restartSum_eq : @restartSum = @restartSumFast := by
  funext H inst n tc pos term
  unfold restartSum restartSumFast
  apply congrArg (fun p => sumIf n p term)
  funext j
  dsimp only
  by_cases h : (all n (fun k => k == 0 || decide (pos (k - 1) < pos k)) && j < n) = true
  · have ho := Bool.and_eq_true_iff.mp h
    have hj := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true ho.2)
    have he : all j (fun k => pos k != pos j) = true := by
      apply (all_range _ _).mpr
      intro k hk
      exact bne_iff_ne.mpr fun e => Nat.ne_of_lt (earlier_lt pos n ho.1 k j hk hj) (congrArg UInt64.toNat e)
    simp only [he, Bool.or_true]
  · rw [Bool.eq_false_iff.mpr h, Bool.false_or]

/-- `KeyWeight.trWeight` with the ladder of `zw` coordinates from `z`, at `rho = (hb, hn)`. -/
@[specialize] def trWeight (z zw : UInt64) (eta : H) (hb hn : UInt64) : H :=
  let w := trLiftWidth H
  let rate := (one ⊞ vat hb hn 10) ⊠
      prod 4 (fun i => one ⊞ vat hb hn (6 + i) ⊞ vat hb hn (6 + i) ⊠ vat z zw i) ⊞
    eta ⊠ eqIdx (hb + 6) (min 5 (sub0 hn 6)) 16
  let ks := rd H 23
  let half := pow2 (sub0 (segVars H ks) 12)
  let first := segOffset H ks / pow2 11
  let laneB := hb + 11
  let laneN := sub0 hn 11
  let tc := rd H 24
  let tapsIn := monoEqAp z zw w laneB laneN 0 16 first 1 tc
  let tapsOut := if tc ≤ 1 then zero else
    monoEqAp z zw w laneB laneN 16 16 (first + half) 1 (tc - 1) ⊞
      restartSum (rd H 36) tc (fun j => rd H (rd H 37 + j))
        (fun j =>
          let p := rd H (rd H 37 + j)
          mono z zw w (16 * p) ⊠ eqIdx laneB laneN (first + half + p - 1))
  let taps := tapsIn ⊞ tapsOut
  let chain := if tc == 0 then zero else rate ⊠ taps
  let hib := hb + 6
  let hin := sub0 hn 6
  let spans := sum (rd H 34) fun j =>
    let s := rd H 35 + 8 * j
    let off0 := rd H s
    let w0 := wordStart H (rd H (s + 1)) + rd H (s + 2)
    let st := rd H (s + 3)
    let cnt := rd H (s + 4)
    let sst := rd H (s + 5)
    let slots := rd H (s + 6) != 0
    let el := rd H (s + 7)
    if !slots then
      if 1 < cnt && sst == el && st == el then
        monoEqAp z zw w hib hin off0 1 w0 1 (cnt * el)
      else if canFast sst st && el ≤ cnt then
        sum el fun k => monoEqAp z zw w hib hin (off0 + k) sst (w0 + k) st cnt
      else
        sum cnt fun i => monoEqAp z zw w hib hin (off0 + i * sst) 1 (w0 + i * st) 1 el
    else
      if 1 < cnt && sst == 5 * el && st == 8 * el then
        sum 5 fun limb => monoEqAp z zw w hib hin (off0 + limb) 5 (w0 + limb) 8 (cnt * el)
      else if canFast sst st && el ≤ cnt then
        sum el fun e => sum 5 fun limb =>
          monoEqAp z zw w hib hin (off0 + 5 * e + limb) sst (w0 + 8 * e + limb) st cnt
      else
        sum cnt fun i => sum 5 fun limb =>
          monoEqAp z zw w hib hin (off0 + i * sst + limb) 5 (w0 + i * st + limb) 8 el
  let table := if rd H 29 == 0 then zero else
    let base := wordStart H (rd H 30) + rd H 31
    sum (rd H 32) fun j =>
      let e := rd H 33 + 4 * j
      sum (rd H (e + 1)) fun k =>
        (sum (rd H (e + 2)) fun o =>
          let oc := rd H (e + 3) + 3 * o
          monoEqAp z zw w 0 0 (rd H oc + k) (rd H (oc + 1)) 0 1 (rd H (oc + 2))) ⊠
        eqIdx hib hin (base + rd H e + k)
  tildeGf 0 hb hn ⊠ (chain ⊞ spans ⊞ table)

/-- `KeyWeight.sqWeight` with the ladder from `q`, at `rho = (hb, hn)`. -/
@[specialize] def sqWeight (q hb hn : UInt64) : H :=
  let w := sqLiftWidth H
  let hib := hb + 6
  let hin := sub0 hn 6
  let ks := rd H 38
  let output := segOffset H ks / 64 + pow2 (segVars H ks) / 64 / 2
  let runs := sum (rd H 39) fun j =>
    let r := rd H 40 + 5 * j
    let w0 := output + 32 * rd H r
    let wst := 32 * rd H (r + 1)
    let cnt := rd H (r + 2)
    let used := rd H (r + 3)
    let off0 := rd H (r + 4)
    sum used fun k => monoEqAp q 16 w hib hin (off0 + k) used (w0 + k) wst cnt
  let spans := sum (rd H 41) fun j =>
    let d := rd H 42 + 7 * j
    let off0 := rd H d
    let st := rd H (d + 1)
    let w0 := wordStart H (rd H (d + 2)) + rd H (d + 3)
    let wst := rd H (d + 4)
    let cnt := rd H (d + 5)
    let ew := rd H (d + 6)
    sum ew fun k => monoEqAp q 16 w hib hin (off0 + k) st (w0 + k) wst cnt
  tildeGf 0 hb hn ⊠ (runs ⊞ spans)

/-! ## Shapes and the point -/

@[inline] def wRowVars (H : Type) [Ops H] (g : UInt64) : UInt64 := max (ceilLog2 (rd H (g + 4))) (rd H (g + 3))
@[inline] def eRowVars (H : Type) [Ops H] (g : UInt64) : UInt64 := max (ceilLog2 (rd H (g + 8))) (rd H (g + 4))

/-- `Key.maxOuter`. -/
@[inline] def maxOuter (H : Type) [Ops H] : UInt64 :=
  max (loop (rd H 3) (fun m i => let g := rd H 4 + 6 * i
      max m (6 + wRowVars H g + rd H (g + 1))) 0 0)
    (loop (rd H 5) (fun m i => let g := rd H 6 + 10 * i
      max m (eRowVars H g + rd H (g + 1))) 0 0)

@[inline] def maxSlot (H : Type) [Ops H] : UInt64 :=
  loop (rd H 5) (fun m i => max m (rd H (rd H 6 + 10 * i + 2))) 0 0
@[inline] def maxLane (H : Type) [Ops H] : UInt64 :=
  loop (rd H 5) (fun m i => max m (rd H (rd H 6 + 10 * i + 1))) 0 0

/-- `Key.linkDims`. -/
@[inline] def linkR (H : Type) [Ops H] : UInt64 :=
  max (ceilLog2 (max (max (rd H 7) (rd H 9)) (max (rd H 11) 1))) (rd H 13)
@[inline] def linkL (H : Type) [Ops H] : UInt64 :=
  let l := loop (rd H 9) (fun m i => max m (rd H (rd H 10 + 12 * i + 9)))
    0 (loop (rd H 7) (fun m i => max m (rd H (rd H 8 + 9 * i + 6))) 0 1)
  max (ceilLog2 (max l 1)) (rd H 14)
@[inline] def linkP (H : Type) [Ops H] : UInt64 :=
  let p := loop (rd H 9) (fun m i => max m (rd H (rd H 10 + 12 * i + 10)))
    0 (loop (rd H 7) (fun m i => max m (rd H (rd H 8 + 9 * i + 7))) 0 1)
  max (ceilLog2 (max p 1)) (rd H 15)

/-- `Key.draws`. -/
@[inline, never_extract] def draws (H : Type) [Ops H] : UInt64 :=
  let hasW : UInt64 := if rd H 3 == 0 then 0 else 1
  let hasE : UInt64 := if rd H 5 == 0 then 0 else 1 + 9 + maxSlot H + maxLane H
  maxOuter H + dFinal H + batchVars H + finalVars H + rd H 0 + 1 + hasW + hasE +
    6 + linkR H + linkL H + linkP H + 2 + 2 + 1

/-- The first coordinate of each field of `Key.point`. -/
@[inline] def oR0 (H : Type) [Ops H] : UInt64 := maxOuter H
@[inline] def oBatch (H : Type) [Ops H] : UInt64 := oR0 H + dFinal H
@[inline] def oCoeffs (H : Type) [Ops H] : UInt64 := oBatch H + batchVars H
@[inline] def oRho (H : Type) [Ops H] : UInt64 := oCoeffs H + finalVars H
@[inline] def oGw (H : Type) [Ops H] : UInt64 := oRho H + rd H 0 + 1
@[inline] def oGb (H : Type) [Ops H] : UInt64 := oGw H + (if rd H 3 == 0 then 0 else 1)
@[inline] def oTb (H : Type) [Ops H] : UInt64 := oGb H + (if rd H 5 == 0 then 0 else 1)
@[inline] def nTb (H : Type) [Ops H] : UInt64 := if rd H 5 == 0 then 0 else 9
@[inline] def nTs (H : Type) [Ops H] : UInt64 := if rd H 5 == 0 then 0 else maxSlot H
@[inline] def nTl (H : Type) [Ops H] : UInt64 := if rd H 5 == 0 then 0 else maxLane H
@[inline] def oB (H : Type) [Ops H] : UInt64 := oTb H + nTb H + nTs H + nTl H
@[inline] def oBt (H : Type) [Ops H] : UInt64 := oB H + 6 + linkR H + linkL H + linkP H

/-! ## The bounds the evaluator is proved under -/

@[inline] def lt28 (x : UInt64) : Bool := x < 268435456

/-- A lane reference's offset (tags `shift`, `child`, `stride4`) is below `2^28`. -/
@[inline] def laneOk (H : Type) [Ops H] (o : UInt64) : Bool :=
  let t := rd H o
  !(t == 1 || t == 2 || t == 3) || lt28 (rd H (o + 2))

@[inline] def termsOk (H : Type) [Ops H] (s size : UInt64) : Bool :=
  all (rd H s) fun t => laneOk H (rd H (s + 1) + size * t + 2)

@[inline] def wRowOk (H : Type) [Ops H] (r : UInt64) : Bool :=
  lt28 (rd H r) && lt28 (rd H (r + 1)) && termsOk H (r + 2) 5 && termsOk H (r + 5) 5 && termsOk H (r + 8) 5 &&
    (rd H (r + 11) == 0 || lt28 (rd H (r + 16)) && lt28 (rd H (r + 14)) && lt28 (rd H (r + 15)))

@[inline] def wRegOk (H : Type) [Ops H] (g : UInt64) : Bool :=
  (all (rd H (g + 4)) fun i => wRowOk H (rd H (g + 5) + 18 * i)) && lt28 (rd H (g + 2)) &&
    rd H (g + 1) < 32 && rd H (g + 3) < 32

@[inline] def eRowOk (H : Type) [Ops H] (r : UInt64) : Bool :=
  lt28 (rd H r) && lt28 (rd H (r + 1)) && termsOk H (r + 2) 7 && termsOk H (r + 9) 7 && termsOk H (r + 16) 7

@[inline] def eRegOk (H : Type) [Ops H] (g : UInt64) : Bool :=
  (all (rd H (g + 8)) fun i => eRowOk H (rd H (g + 9) + 23 * i)) && rd H (g + 1) < 32 && lt28 (rd H (g + 2)) &&
    rd H (g + 4) < 32

/-- `KeyWeightCSound.LinkSmall`. -/
@[inline] def linkOk (H : Type) [Ops H] : Bool :=
  (all (rd H 1) fun s => rd H (rd H 2 + 2 * s) < 64 && lt28 (rd H (rd H 2 + 2 * s + 1))) &&
  (all (rd H 7) fun i =>
    let r := rd H 8 + 9 * i
    lt28 (rd H (r + 1)) && lt28 (rd H (r + 4)) && rd H (r + 2) < 64 && rd H (r + 5) < 64 && lt28 (rd H (r + 6)) &&
      all (rd H (r + 7)) fun j => lt28 (rd H (rd H (r + 8) + 2 * j)) && lt28 (rd H (rd H (r + 8) + 2 * j + 1))) &&
  (all (rd H 9) fun i =>
    let t := rd H 10 + 12 * i
    lt28 (rd H (t + 1)) && lt28 (rd H (t + 4)) && lt28 (rd H (t + 7)) && rd H (t + 2) < 64 && rd H (t + 5) < 64 &&
      rd H (t + 8) < 64 && lt28 (rd H (t + 9)) &&
      all (rd H (t + 10)) fun j => lt28 (rd H (rd H (t + 11) + 3 * j)) &&
        lt28 (rd H (rd H (t + 11) + 3 * j + 1)) && lt28 (rd H (rd H (t + 11) + 3 * j + 2)))

/-- In each of the `rd c` records of `size` words from word `rd o`, every word
    `idx` names is below `2^28`. -/
@[inline] def recLt (H : Type) [Ops H] (c o size : UInt64) (idx : UInt64 → Bool) : Bool :=
  all (rd H c) fun i => let r := rd H o + size * i
    loop size (fun acc k => acc && (!idx k || lt28 (rd H (r + k)))) 0 true

/-- `KeyWeightCSound.TrSmall`. -/
@[inline] def trOk (H : Type) [Ops H] : Bool :=
  lt28 (rd H 24) && recLt H 25 26 4 (fun _ => true) && recLt H 27 28 3 (fun k => k != 2) && lt28 (rd H 31) &&
  (rd H 29 == 0 || all (rd H 32) fun i =>
    let e := rd H 33 + 4 * i
    lt28 (rd H e) && lt28 (rd H (e + 1)) && recLt H (e + 2) (e + 3) 3 (fun _ => true)) &&
  recLt H 34 35 8 (fun k => k != 1 && k != 6) && recLt H 39 40 5 (fun _ => true) && rd H 39 < 256 &&
  recLt H 41 42 7 (fun k => k != 2)

/-- `KeyWeightCSound.KeySmall`: the bounds under which `KeyWeightCSound.compiled_eq`
    makes `weight` and `correction` `KeyWeight`'s. -/
@[never_extract] def small (H : Type) [Ops H] : Bool :=
  11 ≤ rd H 0 && rd H 0 < 32 && rd H 3 < 256 && rd H 5 < 256 &&
  (all (rd H 3) fun m => wRegOk H (rd H 4 + 6 * m)) && (all (rd H 5) fun m => eRegOk H (rd H 6 + 10 * m)) &&
  linkOk H && trOk H && rd H 19 < 64 && lt28 (rd H 17) && lt28 (rd H 18) && maxOuter H < 32 &&
  linkR H < 32 && linkL H < 32 && linkP H < 32 && lt28 (rd H 7) && lt28 (rd H 9) && lt28 (rd H 11) &&
  lt28 (maxSlot H) && maxLane H < 32 && rd H 43 < 256

/-! ## The envelope the line degree is proved in -/

/-- Word region `g`'s segment has `6 + wordVars + laneVars` variables, and so has every cross
    operand's (`KeyWeight.Key.Fits.wordSeg`, `wordCross`). -/
@[inline] def wSegOk (H : Type) [Ops H] (g : UInt64) : Bool :=
  segVars H (rd H g) == 6 + rd H (g + 2) + rd H (g + 1) &&
  all (rd H (g + 4)) fun i =>
    let r := rd H (g + 5) + 18 * i
    rd H (r + 11) == 0 || segVars H (rd H (r + 12)) == 6 + rd H (r + 14) + rd H (r + 15)

/-- Extension region `g`'s segment has `9 + slotVars + laneVars` variables, at most the
    table's (`Key.Fits.extSeg`, `extWidth`). -/
@[inline] def eSegOk (H : Type) [Ops H] (g : UInt64) : Bool :=
  segVars H (rd H g) == 9 + rd H (g + 2) + rd H (g + 1) && segVars H (rd H g) ≤ rd H 0

/-- The FFT's codeword segment has `9 + dFinal + batchVars` variables and the coefficient
    segment at least `9 + finalVars + batchVars`, both at most the table's (`Key.Fits.cw`,
    `cw_le`, `coeffs`, `coeffs_le`). -/
@[inline] def fftSegOk (H : Type) [Ops H] : Bool :=
  segVars H (rd H 20) == 9 + dFinal H + batchVars H && segVars H (rd H 20) ≤ rd H 0 &&
    9 + finalVars H + batchVars H ≤ segVars H (rd H 21) && segVars H (rd H 21) ≤ rd H 0

/-- Zero when the key is inside the envelope a cycle registration's line degree is proved in
    with a transcript ladder of `zw` coordinates, else the first condition it fails:
    1 a table of other than 27 or 28 variables, 2 more than 128 regions, 3 an outer point of
    more than 31 variables, 4 link dimensions above 43 in all, 5 a ladder outside 16 to 18 or
    a transcript wider than it, 6 a squeeze wider than 16, 7 an FFT other than 10 final and 13
    folded variables, 8 a word region's segments, 9 an extension region's segment, 10 the
    FFT's segments, 11 more than 8 prior claims. `PanZk.Zkvm.KeyWeightCSound.fits_sound` makes zero `Key.Fits`. -/
@[never_extract] def refusal (H : Type) [Ops H] (zw : UInt64) : UInt64 :=
  if !(rd H 0 == 27 || rd H 0 == 28) then 1
  else if rd H 3 + rd H 5 > 128 then 2
  else if maxOuter H > 31 then 3
  else if linkR H + linkL H + linkP H > 43 then 4
  else if zw < 16 || zw > 18 || trLiftWidth H > zw then 5
  else if sqLiftWidth H > 16 then 6
  else if finalVars H != 10 || dFinal H != 13 then 7
  else if !(all (rd H 3) fun m => wSegOk H (rd H 4 + 6 * m)) then 8
  else if !(all (rd H 5) fun m => eSegOk H (rd H 6 + 10 * m)) then 9
  else if !fftSegOk H then 10
  else if rd H 43 > 8 then 11
  else 0

/-! ## One key -/

/-- `KeyWeight.Key.correction` at `Key.point` of the query coordinates
    `0 .. nq` and the ladders after them, the transcript ladder `zw` long. -/
@[specialize] def correction (nq zw : UInt64) : H :=
  let alpha := nq
  let nw := rd H 3
  let ne := rd H 5
  let gw : H := Ops.coord (oGw H)
  let gb : H := Ops.coord (oGb H)
  let mo := maxOuter H
  let jn := min 6 mo
  let P := rd H 43
  let words := sum nw fun m =>
    let g := rd H 4 + 6 * m
    let rv := wRowVars H g
    Ops.mono alpha 8 (P + m) ⊠
      wordConst g 0 jn 6 (min rv (sub0 mo 6)) (6 + rv) (min (rd H (g + 1)) (sub0 mo (6 + rv))) gw
  let exts := sum ne fun m =>
    let g := rd H 6 + 10 * m
    let rv := eRowVars H g
    Ops.mono alpha 8 (P + nw + m) ⊠
      extConst g 0 (min rv mo) rv (min (rd H (g + 1)) (sub0 mo rv)) gb
  words ⊞ exts ⊞ Ops.mono alpha 8 (nw + ne + P + 3) ⊠ trTarget (nq + 8) zw (Ops.coord (oBt H + 3))

/-- `KeyWeight.Key.weight` at `Key.point` of the query coordinates `0 .. nq`
    and the ladders after them, the transcript ladder `zw` long. -/
@[specialize] def weight (nq zw : UInt64) : H :=
  let alpha := nq
  let nw := rd H 3
  let ne := rd H 5
  let gw : H := Ops.coord (oGw H)
  let gb : H := Ops.coord (oGb H)
  let mo := maxOuter H
  let jn := min 6 mo
  let hb := oRho H
  let hn := rd H 0
  let P := rd H 43
  let words := sum nw fun m =>
    let g := rd H 4 + 6 * m
    let rv := wRowVars H g
    let ib : UInt64 := 6
    let iN := min rv (sub0 mo 6)
    let lb := 6 + rv
    let ln := min (rd H (g + 1)) (sub0 mo (6 + rv))
    let sv := 6 + rd H (g + 2) + rd H (g + 1)
    Ops.mono alpha 8 (P + m) ⊠
      (segSel (rd H g) hb hn ⊠ wordWeight g 0 jn ib iN lb ln hb (min sv hn) gw ⊞
        wordCross g 0 jn ib iN lb ln hb hn gw)
  let tbb := oTb H
  -- The slot and lane maxima scan all extensions. Share them between
  -- the offsets and every summand, including the offset after the lanes.
  let ntb := nTb H
  let nts := nTs H
  let ntl := nTl H
  let tsb := tbb + ntb
  let tlb := tsb + nts
  let exts := sum ne fun m =>
    let g := rd H 6 + 10 * m
    let rv := eRowVars H g
    let lv := rd H (g + 1)
    let sv := rd H (g + 2)
    Ops.mono alpha 8 (P + nw + m) ⊠ segSel (rd H g) hb hn ⊠
      extWeight g 0 (min rv mo) rv (min lv (sub0 mo rv)) tbb (min 9 ntb) tsb (min sv nts)
        tlb (min lv ntl) hb (min (9 + sv + lv) hn) gb
  let N := nw + ne
  let b := tlb + ntl
  let rb := b + 6
  let rn := linkR H
  let lb := rb + rn
  let ln := linkL H
  let pb := lb + ln
  let pn := linkP H
  let bt := oBt H
  let hib := hb + 6
  let hin := sub0 hn 6
  let links := Ops.mono alpha 8 (N + P) ⊠
    (eqPair b 6 6 hb (min 6 hn) (min 6 hn) ⊠ linkWeight rb rn lb ln pb pn (Ops.coord bt) hib hin ⊞
      Ops.coord (bt + 1) ⊠ tildeGf 0 hb hn ⊠ dynWeight rb rn hib hin)
  let fft := fftWeight (oR0 H) (dFinal H) (oBatch H) (batchVars H) (oCoeffs H) (finalVars H) hb hn
    (Ops.mono alpha 8 (N + P + 1)) (Ops.mono alpha 8 (N + P + 2))
  let tr := Ops.mono alpha 8 (N + P + 3) ⊠ trWeight (nq + 8) zw (Ops.coord (bt + 3)) hb hn
  let sq := Ops.mono alpha 8 (N + P + 4) ⊠ sqWeight (nq + 8 + zw) hb hn
  words ⊞ exts ⊞ links ⊞ fft ⊞ tr ⊞ sq

end ops

/-! ## Exports -/

/-- `shifted`, which `sp_kept_shifted` calls for arguments it has not seen. -/
@[export sp_shifted] def spShifted (cx rb rl rn hb hl hn baseR baseRho count : UInt64) : UInt64 :=
  shifted (H := Hd cx) rb rl rn hb hl hn baseR baseRho count

/-- `shiftBilinear`, which `sp_kept_shift_bilinear` calls for arguments it has not seen. -/
@[export sp_shift_bilinear] def spShiftBilinear (cx op jb jn hb hn : UInt64) : UInt64 :=
  shiftBilinear (H := Hd cx) op jb jn hb hn

/-- `tildeRun`, which `sp_kept_tilde_run` calls for arguments it has not seen. -/
@[export sp_tilde_run] def spTildeRun (cx f b n : UInt64) : UInt64 := tildeRun (H := Hd cx) f b n

/-- One when the key draws `nq` query coordinates (`Key.draws`), else zero. -/
@[export sp_draws] def spDraws (cx nq : UInt64) : UInt64 := if draws (Hd cx) == nq then 1 else 0

/-- One when the key meets `small`, else zero. -/
@[export sp_small] def spSmall (cx : UInt64) : UInt64 := if small (Hd cx) then 1 else 0

/-- Zero when the key is inside the envelope the line degree is proved in, else why not
    (`refusal`). -/
@[export sp_refusal] def spRefusal (cx zw : UInt64) : UInt64 := refusal (Hd cx) zw

/-- The weight at the point whose query coordinates are `0 .. nq`, with a transcript ladder of
    `zw` coordinates. -/
@[export sp_weight] def spWeight (cx nq zw : UInt64) : UInt64 := weight (H := Hd cx) nq zw

/-- The correction at the point whose query coordinates are `0 .. nq`, with a transcript ladder
    of `zw` coordinates. -/
@[export sp_correction] def spCorrection (cx nq zw : UInt64) : UInt64 := correction (H := Hd cx) nq zw

end Dsig.Sheetpan.KeyWeightC
