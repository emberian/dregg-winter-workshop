/-! # A slab circuit's witness check, as scalar code

`check` reads the `SLBC` bytes of a circuit (`Dsig.Compiler.SlabCircuit.encodeSlabCircuitSlbc`) a
byte at a time and evaluates every row of it on a witness, so that a receiver that holds the
witness itself (a public statement small enough that its witness is cheaper to send than a proof)
decides `SlabCircuit.Sat` directly. It covers the circuits written as `SLBC` v1 with no lookup
tables: public words, AND rows and 64-bit multiplication rows. Any other header is refused.

The module imports nothing beyond the prelude: `lean-c-link` compiles it on its own and
`dsig-slab` links it. Every value is a `UInt64` and every loop a tail call, so the C needs no Lean
runtime. The caller supplies three operations, as a type class specialised at each use:

* `byte p`: byte `p` of the circuit's bytes (any value past their end; it is read modulo 256);
* `wit i`: witness word `i` (zero past the witness);
* `pub k`: public word `k`.

`Dsig.Verifier.SlbcCheckCSound.check_iff_sat` proves that on the bytes of a circuit `c` (a v1
circuit without tables, every count and index within the format), `check` with the byte count and
the public word count answers `true` exactly when `c.Sat pub w` holds.

A position past a failed row is `bad`; every later stage passes it on, and the check ends by
comparing the position after the last row with the byte count.
-/

namespace Dsig.Verifier.SlbcCheckC

set_option autoImplicit false

@[extern "sc_byte", never_extract] opaque cByte : UInt64 → UInt64 → UInt64
@[extern "sc_wit", never_extract] opaque cWit : UInt64 → UInt64 → UInt64
@[extern "sc_pub", never_extract] opaque cPub : UInt64 → UInt64 → UInt64

/-- What the check reads: the circuit's bytes, the witness and the public words. -/
class Src (C : Type) where
  byte : UInt64 → UInt64
  wit : UInt64 → UInt64
  pub : UInt64 → UInt64

/-- The evaluation whose state the caller passes as `cx`. -/
def Cx (_ : UInt64) : Type := Unit

instance instCx (cx : UInt64) : Src (Cx cx) := ⟨cByte cx, cWit cx, cPub cx⟩

/-- The position after a refused row. -/
def bad : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- The `SLBC` magic `"SLBC"` read as a little-endian `u32`. -/
def magic : UInt64 := 1128418387

theorem dec_lt {k : UInt64} (h : ¬k = 0) : (k - 1).toNat < k.toNat := by
  have hk : k.toNat ≠ 0 := fun h0 => h (UInt64.toNat_inj.1 (by simpa using h0))
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]
  simp; omega

/-! ## Words of the operations -/

/-- `x` rotated right by `r < 64`. -/
@[inline] def rotr64 (x r : UInt64) : UInt64 := if r == 0 then x else (x >>> r) ||| (x <<< (64 - r))

/-- `x` shifted right arithmetically by `s < 64`. -/
@[inline] def sar (x s : UInt64) : UInt64 := if x ≥ 0x8000000000000000 then ~~~((~~~x) >>> s) else x >>> s

/-- `a` rotated right by `r < 32`. -/
@[inline] def rotr32w (a r : UInt32) : UInt32 := if r == 0 then a else (a >>> r) ||| (a <<< (32 - r))

/-- The word with high half `hi` and low half `lo`. -/
@[inline] def halves (hi lo : UInt32) : UInt64 := (hi.toUInt64 <<< 32) ||| lo.toUInt64

/-- Each 32-bit half of `x` rotated right by `r < 32`. -/
@[inline] def rotr32 (x : UInt64) (r : UInt32) : UInt64 :=
  halves (rotr32w (x >>> 32).toUInt32 r) (rotr32w x.toUInt32 r)

/-- Each 32-bit half of `x` shifted left by `s < 32`. -/
@[inline] def sll32 (x : UInt64) (s : UInt32) : UInt64 := halves ((x >>> 32).toUInt32 <<< s) (x.toUInt32 <<< s)

/-- Each 32-bit half of `x` shifted right by `s < 32`. -/
@[inline] def srl32 (x : UInt64) (s : UInt32) : UInt64 := halves ((x >>> 32).toUInt32 >>> s) (x.toUInt32 >>> s)

/-- Bits `i .. 63` of the run mask of `k`, `st`, `l` (`MaskCode.bits`) over `acc`: bit `i` is set
when `i` lies at most `l` bits past `st`, cyclically within its block of `2^k` bits. -/
def maskGo (k st l i acc : UInt64) : UInt64 :=
  if _hlt : i < 64 then
    maskGo k st l (i + 1) (if (i + 64 - st) % ((1 : UInt64) <<< k) ≤ l then acc ||| ((1 : UInt64) <<< i) else acc)
  else acc
termination_by (64 - i).toNat
decreasing_by
  have hi : i.toNat < 64 := UInt64.lt_iff_toNat_lt.1 _hlt
  have h1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  have h64 : (64 : UInt64).toNat = 64 := rfl
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)),
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), h1, h64]
  omega

/-- `((x rotr rot) >>ₐ ash) ∧ mask(k, st, l)`. -/
@[inline] def rsm (x rot ash k st l : UInt64) : UInt64 := sar (rotr64 x rot) ash &&& maskGo k st l 0 0

/-! ## Reading the bytes -/

section src

variable (C : Type) [Src C]

@[inline] def byte (p : UInt64) : UInt64 := Src.byte C p % 256

@[inline] def u32At (p : UInt64) : UInt64 :=
  byte C p + byte C (p + 1) * 256 + byte C (p + 2) * 65536 + byte C (p + 3) * 16777216

@[inline] def u64At (p : UInt64) : UInt64 := u32At C p + u32At C (p + 4) * 4294967296

/-- The bytes of the shift operation at `q` (`SlabShiftOp.bytes`): six for `rsm`, two otherwise. -/
@[inline] def opLen (q : UInt64) : UInt64 := if byte C q == 0x80 then 6 else 2

/-- The shift operation at `q` (`SlabShiftOp.eval`) applied to `x`. -/
@[inline] def opEval (q x : UInt64) : UInt64 :=
  let tag := byte C q
  let s := byte C (q + 1)
  if tag == 0x80 then rsm x s (byte C (q + 2)) (byte C (q + 3)) (byte C (q + 4)) (byte C (q + 5))
  else if tag == 1 then (if s < 64 then x <<< s else 0)
  else if tag == 2 then (if s < 64 then x >>> s else 0)
  else if tag == 3 then sar x (if s < 63 then s else 63)
  else if tag == 4 then rotr32 x (s % 32).toUInt32
  else if tag == 5 then rotr64 x (s % 64)
  else if tag == 6 then (if s < 32 then sll32 x s.toUInt32 else 0)
  else if tag == 7 then (if s < 32 then srl32 x s.toUInt32 else 0)
  else x

/-- The position after the term at `q`: its word index, then its operation. -/
@[inline] def termEnd (q : UInt64) : UInt64 := q + 4 + opLen C (q + 4)

/-- `acc` xor the `k` terms from `q` evaluated on the witness. -/
def linGo (q acc k : UInt64) : UInt64 :=
  if h : k = 0 then acc
  else linGo (termEnd C q) (acc ^^^ opEval C (q + 4) (Src.wit C (u32At C q))) (k - 1)
termination_by k.toNat
decreasing_by exact dec_lt h

/-- The position after `k` terms from `q`. -/
def linSkip (q k : UInt64) : UInt64 :=
  if h : k = 0 then q else linSkip (termEnd C q) (k - 1)
termination_by k.toNat
decreasing_by exact dec_lt h

/-- The value of the linear form at `p` (`SlabLin.eval`): its constant, its term count, its terms. -/
@[inline] def linVal (p : UInt64) : UInt64 := linGo C (p + 12) (u64At C p) (u32At C (p + 8))

/-- The position after the linear form at `p`. -/
@[inline] def linEnd (p : UInt64) : UInt64 := linSkip C (p + 12) (u32At C (p + 8))

/-- The high word of the 128-bit product of `a` and `b`. -/
@[inline] def mulHi (a b : UInt64) : UInt64 :=
  let a0 := a &&& 0xFFFFFFFF
  let a1 := a >>> 32
  let b0 := b &&& 0xFFFFFFFF
  let b1 := b >>> 32
  let p00 := a0 * b0
  let p01 := a0 * b1
  let p10 := a1 * b0
  let p11 := a1 * b1
  let mid := (p00 >>> 32) + (p01 &&& 0xFFFFFFFF) + (p10 &&& 0xFFFFFFFF)
  p11 + (p01 >>> 32) + (p10 >>> 32) + (mid >>> 32)

/-- `k` AND rows from `p` (`SlabAndRow.Sat`): the position after them, or `bad` at the first
refused row or when `p` is already `bad`. -/
def andGo (p k : UInt64) : UInt64 :=
  if p == bad then bad
  else if h : k = 0 then p
  else
    let pb := linEnd C p
    let pc := linEnd C pb
    if (linVal C p &&& linVal C pb) ^^^ linVal C pc == 0 then andGo (linEnd C pc) (k - 1) else bad
termination_by k.toNat
decreasing_by exact dec_lt h

/-- `k` multiplication rows from `p` (`SlabMul64Row.Sat`), as `andGo`. -/
def mulGo (p k : UInt64) : UInt64 :=
  if p == bad then bad
  else if h : k = 0 then p
  else
    let p1 := linEnd C p
    let p2 := linEnd C p1
    let p3 := linEnd C p2
    let a := linVal C p
    let b := linVal C p1
    if a * b == linVal C p2 && mulHi a b == linVal C p3 then mulGo (linEnd C p3) (k - 1) else bad
termination_by k.toNat
decreasing_by exact dec_lt h

/-- Public words `i .. n - 1`: witness word `u32At (32 + 4 i)` is public word `i`. -/
def pubGo (i n : UInt64) : Bool :=
  if h : i < n then
    if Src.wit C (u32At C (32 + 4 * i)) == Src.pub C i then pubGo (i + 1) n else false
  else true
termination_by (n - i).toNat
decreasing_by
  have hi : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.1 h
  have hn : n.toNat < 2 ^ 64 := n.toNat_lt
  have h1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)),
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), h1]
  omega

/-- The witness check of the circuit whose `len` bytes `byte` reads, with `npub` public words:
a v1 header with no tables or reads and `npub` public words, every public word in place, every
AND row and multiplication row satisfied, and the rows ending at the last byte. -/
def check (len npub : UInt64) : Bool :=
  u32At C 0 == magic && u32At C 4 == 1 && u32At C 12 == npub && u32At C 24 == 0 && u32At C 28 == 0 &&
    pubGo C 0 npub &&
    (mulGo C (andGo C (32 + 4 * npub) (u32At C 16)) (u32At C 20) == len && len != bad)

end src

/-- `check` on the evaluation `cx`: `1` when it holds. -/
@[export sc_check] def checkC (cx len npub : UInt64) : UInt64 := if check (Cx cx) len npub then 1 else 0

end Dsig.Verifier.SlbcCheckC
