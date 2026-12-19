/-! # A slab circuit's witness check, as scalar code

`check` reads the `SLBC` bytes of a circuit (`Dsig.Compiler.SlabCircuit.encodeSlabCircuitSlbc`) a
byte at a time and evaluates every row of it on a witness, so that a receiver that holds the
witness itself (a public statement small enough that its witness is cheaper to send than a proof)
decides `SlabCircuit.Sat` directly. It covers the circuits written as `SLBC` v1, v2 or v4: public
words, AND rows, 64-bit multiplication rows, lookup tables (public or witness slices) and their
reads, uniform row blocks of AND rows and reads, and sum rows. Any other header is refused.

The module imports nothing beyond the prelude: `lean-c-link` compiles it on its own and
`dsig-slab` links it. Every value is a `UInt64` and every loop a tail call, so the C needs no Lean
runtime. The caller supplies three operations, as a type class specialised at each use:

* `byte p`: byte `p` of the circuit's bytes (any value past their end; it is read modulo 256);
* `wit i`: witness word `i` (zero past the witness);
* `pub k`: public word `k`.

`Dsig.Verifier.SlbcCheckCSound.check_iff_sat4` proves that on the bytes of a circuit `c` with sum
rows (every count and index within the format, every witness-slice table inside the witness),
`check` with the byte count and the public word count answers `true` exactly when `c.Sat pub w`
holds and every sum row holds modulo `2^320 - 1`. `checkSlcl` reads an `SLCL` call circuit: its
base circuit in place (`checkAt`), then its call blocks, of three kinds: the `keccak-f1600`
coprocessor, whose instances it runs as 24 rounds on 25 lanes, and add-rotate-xor programs (`arx`,
`arx2`), whose registers the witness carries after the base circuit's words, each compared with
its op on the registers before it (`checkSlcl_iff`).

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

/-- The bytes of the block reference at `q` (`BlockRef`): nine for `affine`, one for `index`. -/
@[inline] def refLen (q : UInt64) : UInt64 := if byte C q == 0 then 9 else 1

/-- The position of the reference `j` places after the one at `q`. -/
def refSkip (q j : UInt64) : UInt64 :=
  if h : j = 0 then q else refSkip (q + refLen C q) (j - 1)
termination_by j.toNat
decreasing_by exact dec_lt h

/-- In instance `r` of a block whose `nr` references start at `rp` and whose index base is `ib`,
the value code `k` reads (`UniformRowBlock.view`): witness word `off + r * stride` for an
`affine` reference, `ib + r` for `index`, zero past the references. -/
@[inline] def viewVal (rp nr ib r k : UInt64) : UInt64 :=
  if k < nr then
    let q := refSkip C rp k
    if byte C q == 0 then Src.wit C (u32At C (q + 1) + r * u32At C (q + 5)) else ib + r
  else 0

/-- The value a term with word index `k` reads: witness word `k` when `md = 0`, otherwise the
block view `viewVal rp nr ib r k`. -/
@[inline] def termVal (md rp nr ib r k : UInt64) : UInt64 :=
  if md == 0 then Src.wit C k else viewVal C rp nr ib r k

/-- `acc` xor the `k` terms from `q` evaluated on what `termVal md rp nr ib r` reads. -/
def linGo (md rp nr ib r q acc k : UInt64) : UInt64 :=
  if h : k = 0 then acc
  else linGo md rp nr ib r (termEnd C q) (acc ^^^ opEval C (q + 4) (termVal C md rp nr ib r (u32At C q))) (k - 1)
termination_by k.toNat
decreasing_by exact dec_lt h

/-- The position after `k` terms from `q`. -/
def linSkip (q k : UInt64) : UInt64 :=
  if h : k = 0 then q else linSkip (termEnd C q) (k - 1)
termination_by k.toNat
decreasing_by exact dec_lt h

/-- The value of the linear form at `p` (`SlabLin.eval`): its constant, its term count, its terms. -/
@[inline] def linVal (md rp nr ib r p : UInt64) : UInt64 := linGo C md rp nr ib r (p + 12) (u64At C p) (u32At C (p + 8))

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

/-- `k` AND rows from `p` (`SlabAndRow.Sat`) on what `termVal md rp nr ib r` reads: the position
after them, or `bad` at the first refused row or when `p` is already `bad`. -/
def andGo (md rp nr ib r p k : UInt64) : UInt64 :=
  if p == bad then bad
  else if h : k = 0 then p
  else
    let pb := linEnd C p
    let pc := linEnd C pb
    if (linVal C md rp nr ib r p &&& linVal C md rp nr ib r pb) ^^^ linVal C md rp nr ib r pc == 0 then
      andGo md rp nr ib r (linEnd C pc) (k - 1)
    else bad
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
    let a := linVal C 0 0 0 0 0 p
    let b := linVal C 0 0 0 0 0 p1
    if a * b == linVal C 0 0 0 0 0 p2 && mulHi a b == linVal C 0 0 0 0 0 p3 then mulGo (linEnd C p3) (k - 1) else bad
termination_by k.toNat
decreasing_by exact dec_lt h

/-- Public words `i .. n - 1` from `base`: witness word `u32At (base + 4 i)` is public word `i`. -/
def pubGo (base i n : UInt64) : Bool :=
  if h : i < n then
    if Src.wit C (u32At C (base + 4 * i)) == Src.pub C i then pubGo base (i + 1) n else false
  else true
termination_by (n - i).toNat
decreasing_by
  have hi : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.1 h
  have hn : n.toNat < 2 ^ 64 := n.toNat_lt
  have h1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)),
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), h1]
  omega

/-! ## Lookup tables and reads -/

/-- The bytes of the table at `q` (`tableBytes`): nine of header, then `2^addrBits * tupleWords`
words for a public table (kind `0`) or a `u32` offset for a witness slice. -/
@[inline] def tabLen (q : UInt64) : UInt64 :=
  if byte C (q + 8) == 0 then 9 + ((1 : UInt64) <<< u32At C q) * u32At C (q + 4) * 8 else 13

/-- The position of the table `j` places after the one at `q`. -/
def tabSkip (q j : UInt64) : UInt64 :=
  if h : j = 0 then q else tabSkip (q + tabLen C q) (j - 1)
termination_by j.toNat
decreasing_by exact dec_lt h

/-- Component `j` of entry `idx` of the table at `tq` with `tw` words an entry
(`ShoutTableDecl.entryWord`): a word of its body for a public table, witness word
`off + idx * tw + j` for a witness slice at `off`. -/
@[inline] def entry (tq tw idx j : UInt64) : UInt64 :=
  if byte C (tq + 8) == 0 then u64At C (tq + 9 + (idx * tw + j) * 8)
  else Src.wit C (u32At C (tq + 9) + idx * tw + j)

/-- The `k` value forms from `q`, components `j ..` of entry `idx` of the table at `tq`: the
position after them, or `bad` at the first form whose value is not its component. -/
def valGo (md rp nr ib r tq tw idx q j k : UInt64) : UInt64 :=
  if h : k = 0 then q
  else if linVal C md rp nr ib r q == entry C tq tw idx j then
    valGo md rp nr ib r tq tw idx (linEnd C q) (j + 1) (k - 1)
  else bad
termination_by k.toNat
decreasing_by exact dec_lt h

/-- The read at `p` (`ShoutReadRow.SatIn`) with its operands on what `termVal md rp nr ib r`
reads, against the `nt` tables from `pt`: the position after it, or `bad` when its table is
missing, its value count is not the table's, its address is past the table or its values are not
the entry's. -/
@[inline] def readOne (md rp nr ib r pt nt p : UInt64) : UInt64 :=
  let tid := u32At C p
  let n := u32At C (p + 4)
  let addr := linVal C md rp nr ib r (p + 8)
  let tq := tabSkip C pt tid
  let tw := u32At C (tq + 4)
  if tid < nt && n == tw && addr < (1 : UInt64) <<< u32At C tq then
    valGo C md rp nr ib r tq tw addr (linEnd C (p + 8)) 0 n
  else bad

/-- `k` reads from `p`, each as `readOne`: the position after them, or `bad` at the first refused
read or when `p` is already `bad`. -/
def readGo (md rp nr ib r pt nt p k : UInt64) : UInt64 :=
  if p == bad then bad
  else if h : k = 0 then p
  else readGo md rp nr ib r pt nt (readOne C md rp nr ib r pt nt p) (k - 1)
termination_by k.toNat
decreasing_by exact dec_lt h

/-- The position after `k` linear forms from `q`. -/
def linsSkip (q k : UInt64) : UInt64 :=
  if h : k = 0 then q else linsSkip (linEnd C q) (k - 1)
termination_by k.toNat
decreasing_by exact dec_lt h

/-- The position after `k` reads from `p`, read without evaluating them. -/
def readSkip (p k : UInt64) : UInt64 :=
  if h : k = 0 then p else readSkip (linsSkip C (linEnd C (p + 8)) (u32At C (p + 4))) (k - 1)
termination_by k.toNat
decreasing_by exact dec_lt h

/-! ## Blocks -/

/-- The position after `k` AND rows from `p`, read without evaluating them. -/
def rowSkip (p k : UInt64) : UInt64 :=
  if h : k = 0 then p else rowSkip (linEnd C (linEnd C (linEnd C p))) (k - 1)
termination_by k.toNat
decreasing_by exact dec_lt h

/-- Instances `r .. count - 1` of the block whose `nAnd` template AND rows start at `p0` and
whose `nRd` template reads follow them: every template row and read holds on every instance's
view, the reads against the `nt` tables from `pt`. -/
def instOk (p0 nAnd nRd pt nt rp nr ib r count : UInt64) : Bool :=
  if h : r < count then
    if readGo C 1 rp nr ib r pt nt (andGo C 1 rp nr ib r p0 nAnd) nRd == bad then false
    else instOk p0 nAnd nRd pt nt rp nr ib (r + 1) count
  else true
termination_by (count - r).toNat
decreasing_by
  have hi : r.toNat < count.toNat := UInt64.lt_iff_toNat_lt.1 h
  have hn : count.toNat < 2 ^ 64 := count.toNat_lt
  have h1 : (r + 1).toNat = r.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)),
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), h1]
  omega

/-- `k` blocks from `p` (`UniformRowBlock.Sat`), their reads against the `nt` tables from `pt`:
the position after them, or `bad` at the first block with an instance a template row or read
refuses. -/
def blockGo (pt nt p k : UInt64) : UInt64 :=
  if p == bad then bad
  else if h : k = 0 then p
  else
    let count := u32At C p
    let ib := u32At C (p + 4)
    let nr := u32At C (p + 8)
    let nAnd := u32At C (p + 12)
    let nRd := u32At C (p + 16)
    let rp := p + 20
    let p0 := refSkip C rp nr
    if instOk C p0 nAnd nRd pt nt rp nr ib 0 count then
      blockGo pt nt (readSkip C (rowSkip C p0 nAnd) nRd) (k - 1)
    else bad
termination_by k.toNat
decreasing_by exact dec_lt h

/-! ## Sum rows (`SLBC` v4)

A sum row (`Dsig.Compiler.SlabSum.SumRow`) is a congruence modulo `2^320 - 1`. A residue is five
limbs `a0 .. a4`, the value `a0 + 2^64 a1 + 2^128 a2 + 2^192 a3 + 2^256 a4 < 2^320`. Since
`2^320 ≡ 1`, a carry out of the top limb comes back in at limb `0` (`addM`), and multiplying by
`2^64` rotates the limbs (`mar`). A loop carries the five limbs as arguments and returns one of
them (`sel`), so a caller runs it once for each limb it needs. -/

/-- Limb `c` of the five. -/
@[inline] def sel (c a0 a1 a2 a3 a4 : UInt64) : UInt64 :=
  if c == 0 then a0 else if c == 1 then a1 else if c == 2 then a2 else if c == 3 then a3 else a4

/-- The carry out of `a + b + cin`, for `cin ≤ 1`. -/
@[inline] def cy (a b cin : UInt64) : UInt64 :=
  (if a + b < a then 1 else 0) + (if a + b + cin < a + b then 1 else 0)

/-- Limb `c` of `a + b` modulo `2^320 - 1`: the five-limb sum, its carry out added at limb `0`. -/
@[inline] def addM (c a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : UInt64) : UInt64 :=
  let k1 := cy a0 b0 0
  let k2 := cy a1 b1 k1
  let k3 := cy a2 b2 k2
  let k4 := cy a3 b3 k3
  let k5 := cy a4 b4 k4
  let r0 := a0 + b0
  let r1 := a1 + b1 + k1
  let r2 := a2 + b2 + k2
  let r3 := a3 + b3 + k3
  let r4 := a4 + b4 + k4
  let e1 := cy r0 k5 0
  let e2 := cy r1 e1 0
  let e3 := cy r2 e2 0
  let e4 := cy r3 e3 0
  sel c (r0 + k5) (r1 + e1) (r2 + e2) (r3 + e3) (r4 + e4)

/-- Limb `c` of `a * 2^64 + x * w` modulo `2^320 - 1`: `a` rotated, plus the low words of the
products `x_i * w`, plus their high words rotated. -/
@[inline] def mar (c a0 a1 a2 a3 a4 x0 x1 x2 x3 x4 w : UInt64) : UInt64 :=
  let t0 := addM 0 a4 a0 a1 a2 a3 (x0 * w) (x1 * w) (x2 * w) (x3 * w) (x4 * w)
  let t1 := addM 1 a4 a0 a1 a2 a3 (x0 * w) (x1 * w) (x2 * w) (x3 * w) (x4 * w)
  let t2 := addM 2 a4 a0 a1 a2 a3 (x0 * w) (x1 * w) (x2 * w) (x3 * w) (x4 * w)
  let t3 := addM 3 a4 a0 a1 a2 a3 (x0 * w) (x1 * w) (x2 * w) (x3 * w) (x4 * w)
  let t4 := addM 4 a4 a0 a1 a2 a3 (x0 * w) (x1 * w) (x2 * w) (x3 * w) (x4 * w)
  addM c t0 t1 t2 t3 t4 (mulHi x4 w) (mulHi x0 w) (mulHi x1 w) (mulHi x2 w) (mulHi x3 w)

/-- Word `i` of the bit run at `q` (`BitRun`: its bit count, its word count, its word indices):
the witness word `i` names, its bits at or past the run's bit count cleared. -/
@[inline] def runWord (q i : UInt64) : UInt64 :=
  let b := u32At C q
  let x := Src.wit C (u32At C (q + 8 + 4 * i))
  if 64 * i + 64 ≤ b then x else if 64 * i < b then x &&& (((1 : UInt64) <<< (b - 64 * i)) - 1) else 0

/-- The position after the bit run at `q`. -/
@[inline] def runEnd (q : UInt64) : UInt64 := q + 8 + 4 * u32At C (q + 4)

/-- Word `i` of the bit run at `q` (`md = 0`) or of the five-word weight at `q` (`md = 1`). -/
@[inline] def srcWord (md q i : UInt64) : UInt64 := if md == 0 then runWord C q i else u64At C (q + 8 * i)

/-- Limb `c` of `a * 2^(64 n) + x * (words 0 .. n - 1 of what `md` names at `q`)` modulo
`2^320 - 1`, by Horner's rule from the top word. -/
def horner (c md q x0 x1 x2 x3 x4 a0 a1 a2 a3 a4 n : UInt64) : UInt64 :=
  if h : n = 0 then sel c a0 a1 a2 a3 a4
  else
    let w := srcWord C md q (n - 1)
    horner c md q x0 x1 x2 x3 x4 (mar 0 a0 a1 a2 a3 a4 x0 x1 x2 x3 x4 w) (mar 1 a0 a1 a2 a3 a4 x0 x1 x2 x3 x4 w)
      (mar 2 a0 a1 a2 a3 a4 x0 x1 x2 x3 x4 w) (mar 3 a0 a1 a2 a3 a4 x0 x1 x2 x3 x4 w)
      (mar 4 a0 a1 a2 a3 a4 x0 x1 x2 x3 x4 w) (n - 1)
termination_by n.toNat
decreasing_by exact dec_lt h

/-- Limb `c` of the value of `x` times what `md` names at `q`, its word count `n`. -/
@[inline] def times (c md q x0 x1 x2 x3 x4 n : UInt64) : UInt64 := horner C c md q x0 x1 x2 x3 x4 0 0 0 0 0 n

/-- Limb `c` of the run at `q`, reduced. -/
@[inline] def runRes (c q : UInt64) : UInt64 := times C c 0 q 1 0 0 0 0 (u32At C (q + 4))

/-- Limb `c` of the product term at `p` (`ProdTerm`: the weight, then the runs `a` and `b`):
`weight * a * b` reduced. -/
@[inline] def prodLimb (c p : UInt64) : UInt64 :=
  let qa := p + 40
  let qb := runEnd C qa
  let nb := u32At C (qb + 4)
  let r0 := runRes C 0 qa
  let r1 := runRes C 1 qa
  let r2 := runRes C 2 qa
  let r3 := runRes C 3 qa
  let r4 := runRes C 4 qa
  times C c 1 p (times C 0 0 qb r0 r1 r2 r3 r4 nb) (times C 1 0 qb r0 r1 r2 r3 r4 nb) (times C 2 0 qb r0 r1 r2 r3 r4 nb)
    (times C 3 0 qb r0 r1 r2 r3 r4 nb) (times C 4 0 qb r0 r1 r2 r3 r4 nb) 5

/-- Limb `c` of the linear term at `p` (`LinTerm`: the weight, then the run): `weight * run`
reduced. -/
@[inline] def linLimb (c p : UInt64) : UInt64 :=
  let q := p + 40
  times C c 1 p (runRes C 0 q) (runRes C 1 q) (runRes C 2 q) (runRes C 3 q) (runRes C 4 q) 5

/-- The position after the term at `p`: a product term (`pr = 1`) or a linear term. -/
@[inline] def termEndS (pr p : UInt64) : UInt64 :=
  if pr == 1 then runEnd C (runEnd C (p + 40)) else runEnd C (p + 40)

/-- Whether two residues are congruent modulo `2^320 - 1`: equal, or one `0` and the other
`2^320 - 1`. -/
@[inline] def eqM (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : UInt64) : Bool :=
  let z := 0
  let o := 0xFFFFFFFFFFFFFFFF
  (a0 == b0 && a1 == b1 && a2 == b2 && a3 == b3 && a4 == b4)
    || (a0 == z && a1 == z && a2 == z && a3 == z && a4 == z && b0 == o && b1 == o && b2 == o && b3 == o && b4 == o)
    || (a0 == o && a1 == o && a2 == o && a3 == o && a4 == o && b0 == z && b1 == z && b2 == z && b3 == z && b4 == z)

/-- The `k` linear terms from `p` added to `b`, then compared with `a` (`eqM`): the position after
them, or `bad` when the sums differ modulo `2^320 - 1`. -/
def linsGo (p k a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : UInt64) : UInt64 :=
  if h : k = 0 then (if eqM a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 then p else bad)
  else
    let t0 := linLimb C 0 p
    let t1 := linLimb C 1 p
    let t2 := linLimb C 2 p
    let t3 := linLimb C 3 p
    let t4 := linLimb C 4 p
    linsGo (termEndS C 0 p) (k - 1) a0 a1 a2 a3 a4 (addM 0 b0 b1 b2 b3 b4 t0 t1 t2 t3 t4)
      (addM 1 b0 b1 b2 b3 b4 t0 t1 t2 t3 t4) (addM 2 b0 b1 b2 b3 b4 t0 t1 t2 t3 t4)
      (addM 3 b0 b1 b2 b3 b4 t0 t1 t2 t3 t4) (addM 4 b0 b1 b2 b3 b4 t0 t1 t2 t3 t4)
termination_by k.toNat
decreasing_by exact dec_lt h

/-- The `k` product terms from `p` added to `a`, then the row's linear terms (`linsGo`, their
count at the position after the products). -/
def prodsGo (p k a0 a1 a2 a3 a4 : UInt64) : UInt64 :=
  if h : k = 0 then linsGo C (p + 4) (u32At C p) a0 a1 a2 a3 a4 0 0 0 0 0
  else
    let t0 := prodLimb C 0 p
    let t1 := prodLimb C 1 p
    let t2 := prodLimb C 2 p
    let t3 := prodLimb C 3 p
    let t4 := prodLimb C 4 p
    prodsGo (termEndS C 1 p) (k - 1) (addM 0 a0 a1 a2 a3 a4 t0 t1 t2 t3 t4) (addM 1 a0 a1 a2 a3 a4 t0 t1 t2 t3 t4)
      (addM 2 a0 a1 a2 a3 a4 t0 t1 t2 t3 t4) (addM 3 a0 a1 a2 a3 a4 t0 t1 t2 t3 t4) (addM 4 a0 a1 a2 a3 a4 t0 t1 t2 t3 t4)
termination_by k.toNat
decreasing_by exact dec_lt h

/-- The sum row at `p` (`SumRow.Sat 320`: its product terms, then its linear terms), in one pass:
the position after it, or `bad` when its two sides differ modulo `2^320 - 1`. -/
@[inline] def sumOne (p : UInt64) : UInt64 := prodsGo C (p + 4) (u32At C p) 0 0 0 0 0

/-- `k` sum rows from `p`: the position after them, or `bad` at the first refused row or when `p`
is already `bad`. -/
def sumGo (p k : UInt64) : UInt64 :=
  if p == bad then bad
  else if h : k = 0 then p
  else sumGo (sumOne C p) (k - 1)
termination_by k.toNat
decreasing_by exact dec_lt h

/-- The witness check of the circuit whose bytes stand at `o ..< e`, with `npub` public words: a
v1 header, a v2 header with blocks or a v4 header with sum rows, and `npub` public words; every
public word in place; every AND row, multiplication row, read, block instance's template row and
read and sum row satisfied; and the sections ending at `e`. -/
def checkAt (o e npub : UInt64) : Bool :=
  let ver := u32At C (o + 4)
  let hdr : UInt64 := if ver == 4 then 40 else if ver == 2 then 36 else 32
  let nBlk := if ver == 2 || ver == 4 then u32At C (o + 32) else 0
  let nSum := if ver == 4 then u32At C (o + 36) else 0
  let nt := u32At C (o + 24)
  let pt := mulGo C (andGo C 0 0 0 0 0 (o + hdr + 4 * npub) (u32At C (o + 16))) (u32At C (o + 20))
  let pr := if pt == bad then bad else tabSkip C pt nt
  u32At C o == magic && (ver == 1 || (ver == 2 && nBlk != 0) || (ver == 4 && nSum != 0)) && u32At C (o + 12) == npub
    && pubGo C (o + hdr) 0 npub &&
    (sumGo C (blockGo C pt nt (readGo C 0 0 0 0 0 pt nt pr (u32At C (o + 28))) nBlk) nSum == e && e != bad)

/-- `checkAt` on the whole of the `len` bytes. -/
def check (len npub : UInt64) : Bool := checkAt C 0 len npub

/-! ## Calls (`SLCL`): `Keccak-f[1600]`

A call circuit (`Dsig.Compiler.SlabCall.encode`) is a base circuit and call blocks; a block names
its coprocessor by tag and its instances by families of `(offset, stride)` ports. The permutation
runs on 25 lanes

The state is 25 lanes `s0 .. s24` (lane `x + 5 y`). `kround i rc` is lane `i` of one round
(`Dsig.Compiler.SlabKeccak.keccakRoundBV`); `kperm` runs the rounds from `24 - n` on and compares
the final lanes with the 25 output words. -/

/-- Lane `j` of the state. -/
@[inline] def lane (j s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 : UInt64) : UInt64 :=
  if j == 0 then s0 else if j == 1 then s1 else if j == 2 then s2 else if j == 3 then s3 else if j == 4 then s4 else if j == 5 then s5 else if j == 6 then s6 else if j == 7 then s7 else if j == 8 then s8 else if j == 9 then s9 else if j == 10 then s10 else if j == 11 then s11 else if j == 12 then s12 else if j == 13 then s13 else if j == 14 then s14 else if j == 15 then s15 else if j == 16 then s16 else if j == 17 then s17 else if j == 18 then s18 else if j == 19 then s19 else if j == 20 then s20 else if j == 21 then s21 else if j == 22 then s22 else if j == 23 then s23 else s24

/-- `x` rotated left by `k < 64`. -/
@[inline] def rotl (x k : UInt64) : UInt64 := if k == 0 then x else (x <<< k) ||| (x >>> (64 - k))

/-- The parity of column `x < 5`. -/
@[inline] def colP (x s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 : UInt64) : UInt64 :=
  lane x s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 ^^^ lane (x + 5) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 ^^^ lane (x + 10) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 ^^^ lane (x + 15) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 ^^^ lane (x + 20) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24

/-- Lane `l` after `theta`. -/
@[inline] def thetaL (l s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 : UInt64) : UInt64 :=
  lane l s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 ^^^ (colP ((l % 5 + 4) % 5) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 ^^^ rotl (colP ((l % 5 + 1) % 5) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) 1)

/-- The `rho` offset of lane `l`. -/
@[inline] def rhoOffU (l : UInt64) : UInt64 :=
  if l == 0 then 0 else if l == 1 then 1 else if l == 2 then 62 else if l == 3 then 28 else if l == 4 then 27 else if l == 5 then 36 else if l == 6 then 44 else if l == 7 then 6 else if l == 8 then 55 else if l == 9 then 20 else if l == 10 then 3 else if l == 11 then 10 else if l == 12 then 43 else if l == 13 then 25 else if l == 14 then 39 else if l == 15 then 41 else if l == 16 then 45 else if l == 17 then 15 else if l == 18 then 21 else if l == 19 then 8 else if l == 20 then 18 else if l == 21 then 2 else if l == 22 then 61 else if l == 23 then 56 else 14

/-- The lane `pi` moves to lane `i`. -/
@[inline] def piSrcU (i : UInt64) : UInt64 := (i % 5 + 3 * (i / 5)) % 5 + 5 * (i % 5)

/-- Lane `i` after `pi ∘ rho ∘ theta`. -/
@[inline] def rhoPiL (i s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 : UInt64) : UInt64 := rotl (thetaL (piSrcU i) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (rhoOffU (piSrcU i))

/-- Lane `i` of one round with round constant `rc`. -/
@[inline] def kround (i rc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 : UInt64) : UInt64 :=
  (rhoPiL i s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 ^^^ (~~~ rhoPiL ((i + 1) % 5 + 5 * (i / 5)) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 &&& rhoPiL ((i + 2) % 5 + 5 * (i / 5)) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24))
    ^^^ (if i == 0 then rc else 0)

/-- The round constant of round `k < 24`. -/
@[inline] def rcU (k : UInt64) : UInt64 :=
  if k == 0 then 0x1 else if k == 1 then 0x8082 else if k == 2 then 0x800000000000808a else if k == 3 then 0x8000000080008000 else if k == 4 then 0x808b else if k == 5 then 0x80000001 else if k == 6 then 0x8000000080008081 else if k == 7 then 0x8000000000008009 else if k == 8 then 0x8a else if k == 9 then 0x88 else if k == 10 then 0x80008009 else if k == 11 then 0x8000000a else if k == 12 then 0x8000808b else if k == 13 then 0x800000000000008b else if k == 14 then 0x8000000000008089 else if k == 15 then 0x8000000000008003 else if k == 16 then 0x8000000000008002 else if k == 17 then 0x8000000000000080 else if k == 18 then 0x800a else if k == 19 then 0x800000008000000a else if k == 20 then 0x8000000080008081 else if k == 21 then 0x8000000000008080 else if k == 22 then 0x80000001 else 0x8000000080008008

/-- The word port `j` of a family names in instance `r` (`SlabCall.portWord`), its
`(offset, stride)` pairs from `q`. -/
@[inline] def portW (q r j : UInt64) : UInt64 :=
  Src.wit C (u32At C (q + 8 * j) + r * u32At C (q + 8 * j + 4))

/-- Lanes `j ..` of the state against the words the pairs from `q` name in instance `r`. -/
def outsOk (q r j s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 : UInt64) : Bool :=
  if h : j < 25 then (lane j s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 == portW C q r j) && outsOk q r (j + 1) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 else true
termination_by (25 - j).toNat
decreasing_by
  have hj : j.toNat < 25 := UInt64.lt_iff_toNat_lt.1 h
  have h1 : (j + 1).toNat = j.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega)),
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega)), h1]
  simp; omega

/-- Rounds `24 - n .. 23` of `Keccak-f[1600]` from the state, the final lanes against the words
the pairs from `q` name in instance `r`. -/
def kperm (q r n s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 : UInt64) : Bool :=
  if h : n = 0 then outsOk C q r 0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 else kperm q r (n - 1) (kround 0 (rcU (24 - n)) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 1 (rcU (24 - n)) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 2 (rcU (24 - n)) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 3 (rcU (24 - n)) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 4 (rcU (24 - n)) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 5 (rcU (24 - n)) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 6 (rcU (24 - n)) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 7 (rcU (24 - n)) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 8 (rcU (24 - n)) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 9 (rcU (24 - n)) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 10 (rcU (24 - n)) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 11 (rcU (24 - n)) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 12 (rcU (24 - n)) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 13 (rcU (24 - n)) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 14 (rcU (24 - n)) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 15 (rcU (24 - n)) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 16 (rcU (24 - n)) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 17 (rcU (24 - n)) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 18 (rcU (24 - n)) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 19 (rcU (24 - n)) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 20 (rcU (24 - n)) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 21 (rcU (24 - n)) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 22 (rcU (24 - n)) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 23 (rcU (24 - n)) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24) (kround 24 (rcU (24 - n)) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24)
termination_by n.toNat
decreasing_by exact dec_lt h

/-- Instances `r .. count - 1` of the `Keccak-f` family at `f`: its count, 25 input pairs, 25
output pairs. -/
def keccakGo (f r count : UInt64) : Bool :=
  if h : r < count then
    if kperm C (f + 204) r 24 (portW C (f + 4) r 0) (portW C (f + 4) r 1) (portW C (f + 4) r 2) (portW C (f + 4) r 3) (portW C (f + 4) r 4) (portW C (f + 4) r 5) (portW C (f + 4) r 6) (portW C (f + 4) r 7) (portW C (f + 4) r 8) (portW C (f + 4) r 9) (portW C (f + 4) r 10) (portW C (f + 4) r 11) (portW C (f + 4) r 12) (portW C (f + 4) r 13) (portW C (f + 4) r 14) (portW C (f + 4) r 15) (portW C (f + 4) r 16) (portW C (f + 4) r 17) (portW C (f + 4) r 18) (portW C (f + 4) r 19) (portW C (f + 4) r 20) (portW C (f + 4) r 21) (portW C (f + 4) r 22) (portW C (f + 4) r 23) (portW C (f + 4) r 24) then keccakGo f (r + 1) count else false
  else true
termination_by (count - r).toNat
decreasing_by
  have hi : r.toNat < count.toNat := UInt64.lt_iff_toNat_lt.1 h
  have hn : count.toNat < 2 ^ 64 := count.toNat_lt
  have h1 : (r + 1).toNat = r.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)),
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), h1]
  omega

/-- `k` `Keccak-f` families from `p`: the position after them, or `bad` at the first with an
instance whose outputs are not the permutation of its inputs, or when `p` is already `bad`. -/
def keccakFams (p k : UInt64) : UInt64 :=
  if p == bad then bad
  else if h : k = 0 then p
  else if keccakGo C p 0 (u32At C p) then keccakFams (p + 404) (k - 1) else bad
termination_by k.toNat
decreasing_by exact dec_lt h

/-! ## Calls: add-rotate-xor programs (`arx`, `arx2`)

A program (`Dsig.Compiler.Arx.Prog`, its `ARXP` bytes at `q`: width `w` at `q + 8`, input count at
`q + 12`, op count at `q + 16`, output count at `q + 20`, ops from `q + 24`) runs on `w`-bit
registers, `w` `32` or `64`. The check has no memory for the registers, so the witness it is given
carries them: after the circuit's words, for every instance of every `arx` or `arx2` block in
order, the registers its ops write, one word each. Register `n < inputs` is the instance's input:
a port word (`arx`) or half of one (`arx2`, two values a word, low half first); register
`inputs + k` is advice word `ad + k`, which the check compares with op `k` evaluated on the
registers before it. -/

/-- The `w`-bit mask. -/
@[inline] def wmask (w : UInt64) : UInt64 := if w == 32 then 0xFFFFFFFF else 0xFFFFFFFFFFFFFFFF

/-- `x < 2^w` rotated right by `k < w`. -/
@[inline] def rotrW (w x k : UInt64) : UInt64 :=
  if w == 32 then (rotr32w x.toUInt32 k.toUInt32).toUInt64 else rotr64 x k

/-- `a` shifted right arithmetically by `s < 32`. -/
@[inline] def sar32 (a s : UInt32) : UInt32 := if a ≥ 0x80000000 then ~~~((~~~a) >>> s) else a >>> s

/-- `x < 2^w` shifted right arithmetically by `k < w`. -/
@[inline] def sarW (w x k : UInt64) : UInt64 :=
  if w == 32 then (sar32 x.toUInt32 k.toUInt32).toUInt64 else sar x k

/-- `x < 2^w` under the shift at `q` (`Arx.Sh.code`: a tag byte, an amount byte). -/
@[inline] def shW (w q x : UInt64) : UInt64 :=
  let t := byte C q
  let k := byte C (q + 1)
  if t == 1 then rotrW w x k else if t == 2 then x >>> k else if t == 3 then (x <<< k) &&& wmask w else x

/-- Register `n` of instance `r` of the program at `q`: an input from the family's ports at `f`
(two values a word when `pk = 1`), or advice word `ad + n - inputs`. -/
@[inline] def regW (pk q f r ad n : UInt64) : UInt64 :=
  let ni := u32At C (q + 12)
  if n < ni then
    (if pk == 1 then (portW C f r (n / 2) >>> (32 * (n % 2))) &&& 0xFFFFFFFF
     else portW C f r n &&& wmask (u32At C (q + 8)))
  else Src.wit C (ad + (n - ni))

/-- `acc` xor the `k` shifted registers from `t` (`Arx.linVal`). -/
def linArx (pk q f r ad w t acc k : UInt64) : UInt64 :=
  if h : k = 0 then acc
  else linArx pk q f r ad w (t + 6) (acc ^^^ shW C w (t + 4) (regW C pk q f r ad (u32At C t))) (k - 1)
termination_by k.toNat
decreasing_by exact dec_lt h

/-- The bytes of the op at `o`. -/
@[inline] def opLenA (o : UInt64) : UInt64 :=
  let t := byte C o
  if t == 2 then 13 + 6 * u32At C (o + 9)
  else if t == 1 || t == 3 || t == 9 then 13
  else if t == 6 then 5 else 9

/-- The op at `o` (`Arx.evalOp`) on the registers. -/
@[inline] def opVal (pk q f r ad o : UInt64) : UInt64 :=
  let w := u32At C (q + 8)
  let m := wmask w
  let t := byte C o
  let a := regW C pk q f r ad (u32At C (o + 1))
  let b := regW C pk q f r ad (u32At C (o + 5))
  if t == 0 then (a + b) &&& m
  else if t == 1 then (a + u64At C (o + 5)) &&& m
  else if t == 2 then linArx C pk q f r ad w (o + 13) (u64At C (o + 1)) (u32At C (o + 9))
  else if t == 3 then (a &&& b) ^^^ regW C pk q f r ad (u32At C (o + 9))
  else if t == 4 then (a * b) &&& m
  else if t == 5 then (if w == 32 then (a * b) >>> 32 else mulHi a b)
  else if t == 6 then a
  else if t == 7 then (a - b) &&& m
  else if t == 8 then (if a < b then 1 else 0)
  else if t == 9 then a &&& u64At C (o + 5)
  else sarW w a (u32At C (o + 5))

/-- Ops `j ..` of instance `r`, `k` of them from `o`: each advice word is its op's value; the
position after them, or `bad`. -/
def arxOps (pk q f r ad o j k : UInt64) : UInt64 :=
  if h : k = 0 then o
  else if Src.wit C (ad + j) == opVal C pk q f r ad o then arxOps pk q f r ad (o + opLenA C o) (j + 1) (k - 1)
  else bad
termination_by k.toNat
decreasing_by exact dec_lt h

/-- Output words `j .. n - 1` of instance `r`, its output pairs from `fo`, the output register
indices from `o`: an `arx` output's low `w` bits are its register; an `arx2` output word holds two
output registers, low half first (`SlabCallArx.packList`). -/
def arxOuts (pk q f fo r ad o j n : UInt64) : Bool :=
  if h : j < n then
    let ok :=
      if pk == 1 then
        let nr := u32At C (q + 20)
        let lo := regW C pk q f r ad (u32At C (o + 8 * j))
        let hi := if 2 * j + 1 < nr then regW C pk q f r ad (u32At C (o + 8 * j + 4)) else 0
        portW C fo r j == (lo ||| (hi <<< 32))
      else (portW C fo r j &&& wmask (u32At C (q + 8))) == regW C pk q f r ad (u32At C (o + 4 * j))
    if ok then arxOuts pk q f fo r ad o (j + 1) n else false
  else true
termination_by (n - j).toNat
decreasing_by
  have hi : j.toNat < n.toNat := UInt64.lt_iff_toNat_lt.1 h
  have hn : n.toNat < 2 ^ 64 := n.toNat_lt
  have h1 : (j + 1).toNat = j.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)),
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), h1]
  omega

/-- Instances `r .. count - 1` of the family at `f` of a block whose program is at `q`, `ni`
input ports and `no` output ports: their advice from `ad` (`nops` words each), every op's advice
word its value and every output word its registers. -/
def arxGo (pk q f ni no ad r count : UInt64) : Bool :=
  if h : r < count then
    let nops := u32At C (q + 16)
    let a := ad + r * nops
    let o := arxOps C pk q (f + 4) r a (q + 24) 0 nops
    if o != bad && arxOuts C pk q (f + 4) (f + 4 + 8 * ni) r a o 0 no then arxGo pk q f ni no ad (r + 1) count
    else false
  else true
termination_by (count - r).toNat
decreasing_by
  have hi : r.toNat < count.toNat := UInt64.lt_iff_toNat_lt.1 h
  have hn : count.toNat < 2 ^ 64 := count.toNat_lt
  have h1 : (r + 1).toNat = r.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)),
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), h1]
  omega

/-- `k` families from `p` of an `arx` block (`pk = 0`) or `arx2` block (`pk = 1`) whose program is
at `q`, their advice from `ad`: the position after them, or `bad`. -/
def arxFams (pk q ni no p ad k : UInt64) : UInt64 :=
  if p == bad then bad
  else if h : k = 0 then p
  else
    let count := u32At C p
    if arxGo C pk q p ni no ad 0 count then
      arxFams pk q ni no (p + 4 + 8 * (ni + no)) (ad + count * u32At C (q + 16)) (k - 1)
    else bad
termination_by k.toNat
decreasing_by exact dec_lt h

/-- The advice cursor after `k` families from `p` with `nops` words an instance. -/
def famsAd (ni no nops p ad k : UInt64) : UInt64 :=
  if h : k = 0 then ad
  else famsAd ni no nops (p + 4 + 8 * (ni + no)) (ad + u32At C p * nops) (k - 1)
termination_by k.toNat
decreasing_by exact dec_lt h

/-- `k` call blocks from `p`, the advice of their `arx` instances from `ad`: the position after
them, or `bad` at the first whose tag is neither `keccak-f1600` (no parameters, 25 words to 25 words)
nor `arx` / `arx2` (an `ARXP` program of width 32 or 64 as parameters) or with a refused instance,
or when `p` is already `bad`. -/
def callsGo (ad p k : UInt64) : UInt64 :=
  if p == bad then bad
  else if h : k = 0 then p
  else
    let t := u32At C p
    if t == 12 && u32At C (p + 4) == 1667458411 && u32At C (p + 8) == 1714252641
        && u32At C (p + 12) == 808465969 && u32At C (p + 16) == 0 && u32At C (p + 20) == 25
        && u32At C (p + 24) == 25 then
      callsGo ad (keccakFams C (p + 32) (u32At C (p + 28))) (k - 1)
    else if (t == 3 && byte C (p + 4) == 97 && byte C (p + 5) == 114 && byte C (p + 6) == 120)
        || (t == 4 && u32At C (p + 4) == 846754401) then
      let pk : UInt64 := if t == 4 then 1 else 0
      let q := p + 8 + t
      let hd := q + u32At C (p + 4 + t)
      let w := u32At C (q + 8)
      let ni := u32At C hd
      let no := u32At C (hd + 4)
      let nf := u32At C (hd + 8)
      if w == 32 || w == 64 then
        callsGo (famsAd C ni no (u32At C (q + 16)) (hd + 12) ad nf) (arxFams C pk q ni no (hd + 12) ad nf) (k - 1)
      else bad
    else bad
termination_by k.toNat
decreasing_by all_goals exact dec_lt h

/-- The witness check of an `SLCL` circuit of `len` bytes with `npub` public words: its base
circuit in place (`checkAt`), then its call blocks, ending at the last byte. -/
def checkSlcl (len npub : UInt64) : Bool :=
  let n := u32At C 8
  u32At C 0 == 1279478867 && u32At C 4 == 1 && checkAt C 12 (12 + n) npub &&
    (callsGo C (u32At C 20) (16 + n) (u32At C (12 + n)) == len && len != bad)

/-! ## Where a refused witness fails (diagnostic)

`locateAt` and `locateSlcl` walk the statement the check reads, with the same helpers, and name
the first constraint that fails, in the order `dsig_slab` counts them: AND rows (every block's
instances, instance by instance, then the flat rows), multiplication rows then sum rows, reads
(every block's instances, then the flat reads), then call instances (`Keccak-f` instances counted
across all their blocks; `arx` and `arx2` instances by block). They are diagnostic output for a
witness the check has refused: no theorem is about them and no verdict is ever taken from them.
The code is the kind in bits `56 .. 63` (`1` AND row, `2` multiplication or sum row, `3` read,
`4` add-rotate-xor instance, `5` `Keccak-f` instance) and the index below it, an add-rotate-xor
block's number in bits `32 .. 55` and its instance below; `0` when no constraint fails. -/

/-- The code of kind `k` at index `i`. -/
@[inline] def locCode (k i : UInt64) : UInt64 := (k <<< 56) ||| i

/-- The first of `k` AND rows from `p` that fails, numbered from `i`, or `bad`. -/
def andFind (md rp nr ib r p k i : UInt64) : UInt64 :=
  if h : k = 0 then bad
  else
    let pb := linEnd C p
    let pc := linEnd C pb
    if (linVal C md rp nr ib r p &&& linVal C md rp nr ib r pb) ^^^ linVal C md rp nr ib r pc == 0 then
      andFind md rp nr ib r (linEnd C pc) (k - 1) (i + 1)
    else i
termination_by k.toNat
decreasing_by exact dec_lt h

/-- The first of `k` multiplication rows from `p` that fails, numbered from `i`, or `bad`. -/
def mulFind (p k i : UInt64) : UInt64 :=
  if _h : k = 0 then bad
  else if mulGo C p 1 == bad then i else mulFind (linsSkip C p 4) (k - 1) (i + 1)
termination_by k.toNat
decreasing_by exact dec_lt _h

/-- The first of `k` sum rows from `p` that fails, numbered from `i`, or `bad`. -/
def sumFind (p k i : UInt64) : UInt64 :=
  if h : k = 0 then bad
  else
    let q := sumOne C p
    if q == bad then i else sumFind q (k - 1) (i + 1)
termination_by k.toNat
decreasing_by exact dec_lt h

/-- The first of `k` reads from `p` that fails, numbered from `i`, or `bad`. -/
def readFind (md rp nr ib r pt nt p k i : UInt64) : UInt64 :=
  if _h : k = 0 then bad
  else if readOne C md rp nr ib r pt nt p == bad then i
  else readFind md rp nr ib r pt nt (readSkip C p 1) (k - 1) (i + 1)
termination_by k.toNat
decreasing_by exact dec_lt _h

/-- The position after `k` blocks from `p`, read without evaluating them. -/
def blockSkip (p k : UInt64) : UInt64 :=
  if h : k = 0 then p
  else blockSkip (readSkip C (rowSkip C (refSkip C (p + 20) (u32At C (p + 8))) (u32At C (p + 12))) (u32At C (p + 16))) (k - 1)
termination_by k.toNat
decreasing_by exact dec_lt h

/-- Instances `r ..` (`n` of them) of the block whose template rows (`rd = 0`, `m` of them) or
template reads (`rd = 1`) start at `q`: the first failing row or read, numbered from `i` with `m`
an instance, or `bad`. -/
def instFind (rd q m pt nt rp nr ib r n i : UInt64) : UInt64 :=
  if _h : n = 0 then bad
  else
    let x := if rd == 0 then andFind C 1 rp nr ib r q m i else readFind C 1 rp nr ib r pt nt q m i
    if x != bad then x else instFind rd q m pt nt rp nr ib (r + 1) (n - 1) (i + m)
termination_by n.toNat
decreasing_by exact dec_lt _h

/-- Over `k` blocks from `p`, the first failing template row (`rd = 0`) or read (`rd = 1`) of an
instance, numbered from `i`, or `bad`; `cnt = 1` gives instead the number of rows or reads. -/
def blocksFind (rd cnt pt nt p k i : UInt64) : UInt64 :=
  if _h : k = 0 then (if cnt == 1 then i else bad)
  else
    let count := u32At C p
    let nr := u32At C (p + 8)
    let nAnd := u32At C (p + 12)
    let nRd := u32At C (p + 16)
    let rp := p + 20
    let p0 := refSkip C rp nr
    let m := if rd == 0 then nAnd else nRd
    let q := if rd == 0 then p0 else rowSkip C p0 nAnd
    let x := if cnt == 1 then bad else instFind C rd q m pt nt rp nr (u32At C (p + 4)) 0 count i
    if x != bad then x else blocksFind rd cnt pt nt (readSkip C (rowSkip C p0 nAnd) nRd) (k - 1) (i + count * m)
termination_by k.toNat
decreasing_by exact dec_lt _h

/-- The first failing constraint of the circuit whose bytes stand at `o`, with `npub` public
words, as a code (the section's description), or `0`. -/
def locateAt (o npub : UInt64) : UInt64 :=
  let ver := u32At C (o + 4)
  let hdr : UInt64 := if ver == 4 then 40 else if ver == 2 then 36 else 32
  let nBlk := if ver == 2 || ver == 4 then u32At C (o + 32) else 0
  let nSum := if ver == 4 then u32At C (o + 36) else 0
  let nAnd := u32At C (o + 16)
  let nMul := u32At C (o + 20)
  let nt := u32At C (o + 24)
  let nRd := u32At C (o + 28)
  let pAnd := o + hdr + 4 * npub
  let pMul := rowSkip C pAnd nAnd
  let pt := linsSkip C pMul (4 * nMul)
  let pR := tabSkip C pt nt
  let pB := readSkip C pR nRd
  let pS := blockSkip C pB nBlk
  let a1 := blocksFind C 0 0 pt nt pB nBlk 0
  let a2 := andFind C 0 0 0 0 0 pAnd nAnd (blocksFind C 0 1 pt nt pB nBlk 0)
  let m1 := mulFind C pMul nMul 0
  let m2 := sumFind C pS nSum nMul
  let r1 := blocksFind C 1 0 pt nt pB nBlk 0
  let r2 := readFind C 0 0 0 0 0 pt nt pR nRd (blocksFind C 1 1 pt nt pB nBlk 0)
  if a1 != bad then locCode 1 a1 else if a2 != bad then locCode 1 a2
  else if m1 != bad then locCode 2 m1 else if m2 != bad then locCode 2 m2
  else if r1 != bad then locCode 3 r1 else if r2 != bad then locCode 3 r2 else 0

/-- Instances `r ..` (`n` of them) of the family at `f` of a `Keccak-f` block (`kd = 0`) or an
add-rotate-xor block (`kd = 1`): the first that fails, or `bad`. -/
def instCall (kd pk q ni no f ad r n : UInt64) : UInt64 :=
  if _h : n = 0 then bad
  else if (if kd == 0 then keccakGo C f r (r + 1) else arxGo C pk q f ni no ad r (r + 1)) then
    instCall kd pk q ni no f ad (r + 1) (n - 1)
  else r
termination_by n.toNat
decreasing_by exact dec_lt _h

/-- Over the families from `f` (`k` of them, `ni` and `no` ports) of a `Keccak-f` block
(`kd = 0`) or an add-rotate-xor block (`kd = 1`, its program at `q`, packed when `pk = 1`, its
advice from `ad`), the first instance that fails, numbered from `i`, or `bad`; `cnt = 1` gives
instead the number of instances. -/
def famsFind (kd cnt pk q ni no f ad k i : UInt64) : UInt64 :=
  if _h : k = 0 then (if cnt == 1 then i else bad)
  else
    let count := u32At C f
    let x := if cnt == 1 then bad else instCall C kd pk q ni no f ad 0 count
    if x != bad then i + x
    else famsFind kd cnt pk q ni no (f + 4 + 8 * (ni + no)) (ad + count * u32At C (q + 16)) (k - 1) (i + count)
termination_by k.toNat
decreasing_by exact dec_lt _h

/-- Over `k` call blocks from `p` (the advice of their add-rotate-xor instances from `ad`, `kc`
`Keccak-f` instances and `ac` add-rotate-xor blocks before them), the first instance that fails
as a code, or `0`. -/
def callsLoc (ad p k kc ac : UInt64) : UInt64 :=
  if h : k = 0 then 0
  else
    let t := u32At C p
    if t == 12 then
      let nf := u32At C (p + 28)
      let x := famsFind C 0 0 0 0 25 25 (p + 32) 0 nf kc
      if x != bad then locCode 5 x
      else callsLoc ad (p + 32 + 404 * nf) (k - 1) (famsFind C 0 1 0 0 25 25 (p + 32) 0 nf kc) ac
    else
      let pk : UInt64 := if t == 4 then 1 else 0
      let q := p + 8 + t
      let hd := q + u32At C (p + 4 + t)
      let ni := u32At C hd
      let no := u32At C (hd + 4)
      let nf := u32At C (hd + 8)
      let x := famsFind C 1 0 pk q ni no (hd + 12) ad nf 0
      if x != bad then locCode 4 ((ac <<< 32) ||| x)
      else
        callsLoc (famsAd C ni no (u32At C (q + 16)) (hd + 12) ad nf) (hd + 12 + (4 + 8 * (ni + no)) * nf) (k - 1) kc
          (ac + 1)
termination_by k.toNat
decreasing_by all_goals exact dec_lt h

/-- The first failing constraint of an `SLCL` circuit with `npub` public words: its base
circuit's (`locateAt`), then its call instances', as a code, or `0`. -/
def locateSlcl (npub : UInt64) : UInt64 :=
  let n := u32At C 8
  let b := locateAt C 12 npub
  if b != 0 then b else callsLoc C (u32At C 20) (16 + n) (u32At C (12 + n)) 0 0

end src

/-- `check` on the evaluation `cx`: `1` when it holds. -/
@[export sc_check] def checkC (cx len npub : UInt64) : UInt64 := if check (Cx cx) len npub then 1 else 0

/-- `checkSlcl` on the evaluation `cx`: `1` when it holds. -/
@[export sc_check_slcl] def checkSlclC (cx len npub : UInt64) : UInt64 := if checkSlcl (Cx cx) len npub then 1 else 0

/-- `locateAt` of the `SLBC` circuit at `0` (`slcl = 0`) or `locateSlcl` (`slcl = 1`) on the
evaluation `cx`: diagnostic output for a refused witness, never a verdict. -/
@[export sc_locate] def locateC (cx slcl npub : UInt64) : UInt64 :=
  if slcl == 1 then locateSlcl (Cx cx) npub else locateAt (Cx cx) 0 npub

/-! ## Which form a public statement's proof takes

`witnessSmaller` is the rule both sides of `dsig_slab::witness_proof` run to choose between a
public statement's witness and its transparent proof, in integer arithmetic only, so that a prover
and a verifier on any machine decide alike. It compares the witness form's bytes `wb` with the
expected bytes of a transparent proof's opening: `40 (64 + 2^fv + 1 + 2 wv + 2 nf)` bytes of lane
evaluations, rounds, fold terms and final polynomial (`fv` final variables, `wv` word variables,
`nf` folds), and the stage-0 opening of `q` uniform queries into a tree of `2^L` leaves: the
expected distinct leaves times `8 · 2^f0` fiber bytes and the expected Merkle siblings (at each
level, a subtree of `2^k` leaves no query reaches whose sibling subtree one does) times `d` digest
bytes. Each probability `(a / 2^L)^q` is taken in fixed point `2^-32` with every product floored
(`fxPow`). Outside `L ≤ 26`, `q ≤ 4096`, `fv ≤ 30`, `f0 ≤ 16`, `d ≤ 256`, `wv, nf < 2^16` the
answer is `false` (the transparent proof), which keeps every intermediate below `2^64`. -/

/-- `r` times `b`, `q` times, in fixed point `2^-32`, every product floored. -/
def fxPowGo (b r q : UInt64) : UInt64 :=
  if h : q = 0 then r else fxPowGo b ((r * b) >>> 32) (q - 1)
termination_by q.toNat
decreasing_by exact dec_lt h

/-- `(a / 2^L)^q` in fixed point `2^-32`, for `a < 2^L`. -/
def fxPow (a L q : UInt64) : UInt64 :=
  fxPowGo (if L ≤ 32 then a <<< (32 - L) else a >>> (L - 32)) 4294967296 q

/-- The siblings level `k` of a tree of `2^L` leaves sends for `q` uniform queries, in fixed point
`2^-32`: `2^(L - k)` subtrees of `2^k` leaves, each sending a sibling when no query reaches it and
one reaches its sibling subtree, `(1 - 2^k / 2^L)^q - (1 - 2^(k+1) / 2^L)^q`. -/
def sibTerm (L q k : UInt64) : UInt64 :=
  let n : UInt64 := 1 <<< L
  let s : UInt64 := 1 <<< k
  (n >>> k) * (fxPow (n - s) L q - fxPow (n - 2 * s) L q)

/-- The expected Merkle siblings of `q` uniform queries into `2^L` leaves, in fixed point
`2^-32`, levels `L - j .. L - 1` added to `acc` (`sibTerm`). -/
def sibsGo (L q j acc : UInt64) : UInt64 :=
  if _hj : j = 0 then acc else sibsGo L q (j - 1) (acc + sibTerm L q (L - j))
termination_by j.toNat
decreasing_by exact dec_lt _hj

/-- Whether the witness form's `wb` bytes are at most the expected bytes of the transparent
proof's opening (the section's description). -/
def witnessSmaller (wb L q f0 d fv wv nf : UInt64) : Bool :=
  if L ≤ 26 && q ≤ 4096 && fv ≤ 30 && f0 ≤ 16 && d ≤ 256 && wv < 65536 && nf < 65536 then
    let n : UInt64 := 1 <<< L
    let distinct := n - ((n * fxPow (n - 1) L q) >>> 32)
    let fixed : UInt64 := 40 * (64 + ((1 : UInt64) <<< fv) + 1 + 2 * wv + 2 * nf)
    wb ≤ fixed + distinct * (8 <<< f0) + (sibsGo L q L 0 >>> 32) * d
  else false

/-- `witnessSmaller`: `1` when the witness form is the smaller. -/
@[export sc_witness_smaller] def witnessSmallerC (wb L q f0 d fv wv nf : UInt64) : UInt64 :=
  if witnessSmaller wb L q f0 d fv wv nf then 1 else 0

end Dsig.Verifier.SlbcCheckC
