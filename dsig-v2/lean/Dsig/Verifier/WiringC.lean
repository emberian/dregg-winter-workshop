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

/-- A handle of the evaluation whose state the caller passes as `cx`. -/
def Hd (_ : UInt64) : Type := UInt64

/-- A scratch token of that evaluation: the scratch list's length. -/
def Tk (_ : UInt64) : Type := UInt64

instance instHd (cx : UInt64) : Ops (Hd cx) (Tk cx) :=
  ⟨cMul cx, cAdd cx, cZero cx, cOne cx, cCoord cx, cEq cx, cWord cx, cPush cx, cGet cx, fun t => t⟩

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

/-- The last entry of the scratch list: a kernel's result. -/
@[inline] def top (t : T) : H := Ops.get t (Ops.len (H := H) t - 1)

/-- `x` for a set bit, `1 + x` for a clear one. -/
@[inline] def eqBit (x : H) (b : Bool) : H := if b then x else one ⊞ x

/-- `Σ_{i < n} f i`. -/
@[inline] def sum (n : UInt64) (f : UInt64 → H) : H := loop n (fun acc i => acc ⊞ f i) 0 zero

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
  if m ≤ tt && tt - m < L then p ⊠ src t row L cb u ncmp (tt - m) else zero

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
  Ops.push t1 (sum L fun c => cell t1 row L full c ⊠ (Ops.eq (wb + K) (n - K) ((base >>> K) + c) : H))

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
    Ops.push t (sum count fun k => (Ops.eq zb K k : H) ⊠ Ops.eq wb n (base + k * stride))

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
@[specialize] def stridedSide (t : T) (rkb K rbb B wb n start stride count width : UInt64) : T :=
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
      (Ops.eq rkb K k : H) ⊠ Ops.eq rbb B b ⊠ Ops.eq wb n (start + k * stride + b))

end ops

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

end Dsig.Verifier.WiringC
