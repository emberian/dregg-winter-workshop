import Dsig.Curves.Fp25519

/-!
# `Dsig.Curves.Circuits` — the emitted curve circuits and their witness recipes

Each circuit here is a `CurveCircuit`: a `SlabCircuit` plus sum rows of the multiplier
(`Dsig.Compiler.SlabSum.SumRow`), encoded as `SLBC` v4 bytes for `dsig_slab::slab_circuit` (plain
`SLBC` when it has no sum row), paired with a
*witness recipe* (`WREC` bytes): the `WitOp` steps that compute every non-input word. The recipe
is only how a prover fills the trace; what a verifier checks is the circuit, and the theorems are
about the circuit.

* `fieldMulCircuit`: public `a` (words 0..3), `b` (4..7) and the product (words 8..11).
  `fieldMulCircuit_sound`: the product is `a * b` modulo `2^255 - 19`.
* `fieldMulChain n`: public `a`, `b` and `x_n` with `x_0 = a`, `x_{k+1} = x_k * b`.
  `fieldMulChain_sound`: `x_n ≡ a * b^n (mod 2^255 - 19)`. A chain of `n` multiplications is the
  unit the cost measurements scale.
* `benchMul n`, `benchWide n`, `benchAdc n`, `benchRead n`: `n` bare `64×64` rows, `128×128`
  sum rows, carry rows or byte lookups, for per-row prover costs; no statement.

`WREC` v1: `"WREC"`, version `1 : u32`, `numWords : u32`, `inputWords : u32`, step count `: u32`,
then per step `dst : u32`, `tag : u8` and its operands as `SLBC` linear forms (`encodeSlabLin`):
`0 carry a b cin`, `1 mulLo a b`, `2 mulHi a b`, `3 lin a`, `4 hint` (`kind : u32`, `k : u32`,
`args.length : u32`, the args), `5 andXor a b c` (`(a ∧ b) ⊕ c`), `6 mulWide a0 a1 b0 b1`
(`k : u32`: word `k` of the 256-bit product).
-/

namespace Dsig.Curves.Circuits

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Curves Dsig.Curves.Fp25519
open Dsig.Compiler.SlabSum (SumRow encodeSlbc4)

set_option autoImplicit false

/-! ## Recipe codec -/

def encodeStep (buf : ByteArray) : Nat × WitOp → ByteArray
  | (dst, .carry a b cin) => encodeSlabLin (encodeSlabLin (encodeSlabLin ((pushU32LE buf dst).push 0) a) b) cin
  | (dst, .mulLo a b) => encodeSlabLin (encodeSlabLin ((pushU32LE buf dst).push 1) a) b
  | (dst, .mulHi a b) => encodeSlabLin (encodeSlabLin ((pushU32LE buf dst).push 2) a) b
  | (dst, .lin a) => encodeSlabLin ((pushU32LE buf dst).push 3) a
  | (dst, .hint kind args k) =>
    args.foldl encodeSlabLin (pushU32LE (pushU32LE (pushU32LE ((pushU32LE buf dst).push 4) kind) k) args.length)
  | (dst, .andXor a b c) => encodeSlabLin (encodeSlabLin (encodeSlabLin ((pushU32LE buf dst).push 5) a) b) c
  | (dst, .mulWide a0 a1 b0 b1 k) =>
    encodeSlabLin (encodeSlabLin (encodeSlabLin (encodeSlabLin (pushU32LE ((pushU32LE buf dst).push 6) k) a0) a1) b0) b1

def encodeRecipe (numWords inputWords : Nat) (steps : List (Nat × WitOp)) : ByteArray :=
  let buf := ByteArray.mk #[0x57, 0x52, 0x45, 0x43]
  let buf := pushU32LE buf 1
  let buf := pushU32LE buf numWords
  let buf := pushU32LE buf inputWords
  let buf := pushU32LE buf steps.length
  steps.foldl encodeStep buf

/-- A slab circuit with sum rows. -/
structure CurveCircuit where
  slab : SlabCircuit
  sums : List SumRow := []
  deriving Repr, Inhabited

/-- Satisfaction: the slab circuit's, and every sum row's in the field of 320 bits
(`Dsig.Curves.MulRow.Sat`). -/
def CurveCircuit.Sat (c : CurveCircuit) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) : Prop :=
  c.slab.Sat pubIo w ∧ ∀ r ∈ c.sums, r.Sat 320 w

/-- `SLBC` v4 (`encodeSlbc4`), or plain `SLBC` without sum rows. -/
def encodeCurveCircuit (c : CurveCircuit) : ByteArray := encodeSlbc4 c.slab c.sums

def m64Rows (ms : List MulRow) : List SlabMul64Row :=
  ms.filterMap fun | .m64 r => some r | .sum _ => none
def sumRows (ms : List MulRow) : List SumRow :=
  ms.filterMap fun | .sum r => some r | .m64 _ => none

/-- A circuit from a piece: `numWords` words, the given public words. -/
def ofPiece (numWords : Nat) (pub : List Nat) (P : Piece) : CurveCircuit :=
  { slab := { numWords := numWords, pubIoWords := pub, andRows := P.ands, mulRows := m64Rows P.muls },
    sums := sumRows P.muls }

theorem ofPiece_sat {numWords : Nat} {pub : List Nat} {P : Piece} {pubIo : List (BitVec 64)}
    {w : Nat → BitVec 64} (h : (ofPiece numWords pub P).Sat pubIo w) : P.Sat w := by
  obtain ⟨⟨_, _, ha, hm, _⟩, hw⟩ := h
  refine ⟨fun r hr => ha r (by simpa [ofPiece, SlabCircuit.allAndRows] using hr), fun r hr => ?_⟩
  cases r with
  | m64 r => exact hm r (by simp only [ofPiece, m64Rows, List.mem_filterMap]; exact ⟨_, hr, rfl⟩)
  | sum r => exact hw r (by simp only [ofPiece, sumRows, List.mem_filterMap]; exact ⟨_, hr, rfl⟩)

/-- The public statement of a circuit fixes its public words. -/
theorem ofPiece_pub {numWords : Nat} {pub : List Nat} {P : Piece} {pubIo : List (BitVec 64)}
    {w : Nat → BitVec 64} (h : (ofPiece numWords pub P).Sat pubIo w) : pub.map w = pubIo := by
  have := (sat_iff_pubIo (ofPiece numWords pub P).slab pubIo w).1 h.1
  exact this.1.symm

/-! ## One field multiplication -/

def fieldMulPiece : Piece := fieldMul [0, 1, 2, 3] [4, 5, 6, 7] 8

def fieldMulCircuit : CurveCircuit :=
  ofPiece (8 + fieldMulWords) ([0, 1, 2, 3, 4, 5, 6, 7] ++ fieldMulOut 8) fieldMulPiece

def fieldMulRecipe : ByteArray := encodeRecipe (8 + fieldMulWords) 8 fieldMulPiece.steps

/-- **The emitted field multiplication circuit multiplies modulo `2^255 - 19`.** For every public
statement and every trace satisfying `fieldMulCircuit`, the product words (public words 8..11)
are congruent to the product of the first two public four-word values. -/
theorem fieldMulCircuit_sound {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (h : fieldMulCircuit.Sat pubIo w) :
    val4 w 8 9 10 11 % p = val4 w 0 1 2 3 * val4 w 4 5 6 7 % p :=
  fieldMul_mod w (ofPiece_sat h)

/-! ## A chain of field multiplications -/

/-- Input words of step `k`'s left operand: `a` for `k = 0`, else the previous output. -/
def chainIn (k : Nat) : List Nat :=
  match k with
  | 0 => [0, 1, 2, 3]
  | k + 1 => fieldMulOut (8 + k * fieldMulWords)

def chainPiece : Nat → Piece
  | 0 => Piece.empty
  | k + 1 => chainPiece k ++ fieldMul (chainIn k) [4, 5, 6, 7] (8 + k * fieldMulWords)

def fieldMulChain (n : Nat) : CurveCircuit :=
  ofPiece (8 + n * fieldMulWords) ([0, 1, 2, 3, 4, 5, 6, 7] ++ chainIn n) (chainPiece n)

def fieldMulChainRecipe (n : Nat) : ByteArray :=
  encodeRecipe (8 + n * fieldMulWords) 8 (chainPiece n).steps

def chainVal (w : Nat → BitVec 64) (k : Nat) : Nat :=
  match chainIn k with
  | [x0, x1, x2, x3] => val4 w x0 x1 x2 x3
  | _ => 0

theorem chainPiece_sound (w : Nat → BitVec 64) :
    ∀ n, (chainPiece n).Sat w → chainVal w n % p = val4 w 0 1 2 3 * val4 w 4 5 6 7 ^ n % p
  | 0, _ => by simp [chainVal, chainIn]
  | k + 1, h => by
    obtain ⟨h1, h2⟩ := Piece.sat_append.1 h
    have ih := chainPiece_sound w k h1
    have hm : chainVal w (k + 1) % p = chainVal w k * val4 w 4 5 6 7 % p := by
      cases k with
      | zero => exact fieldMul_mod w h2
      | succ j => exact fieldMul_mod w h2
    rw [hm, Nat.mul_mod, ih, ← Nat.mul_mod, Nat.pow_succ, Nat.mul_assoc]

/-- **A chain of `n` emitted field multiplications computes `a * b^n` modulo `2^255 - 19`.** -/
theorem fieldMulChain_sound {n : Nat} {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (h : (fieldMulChain n).Sat pubIo w) :
    chainVal w n % p = val4 w 0 1 2 3 * val4 w 4 5 6 7 ^ n % p :=
  chainPiece_sound w n (ofPiece_sat h)

/-! ## Unit-cost benches (no statement) -/

/-- `n` multiplication rows `w (4i) * w (4i+1) = w (4i+2) + 2^64 w (4i+3)`; inputs are the
first `2n` words in recipe order (see `benchRecipe`). -/
def benchMulPiece (n : Nat) : Piece :=
  (List.range n).foldr (fun i acc =>
    mulPiece (SlabLin.word (2 * i)) (SlabLin.word (2 * i + 1)) (2 * n + 2 * i) (2 * n + 2 * i + 1) ++ acc)
    Piece.empty

/-- `n` carry rows: carry word `2n + i` of `w (2i) + w (2i+1)`. -/
def benchAdcPiece (n : Nat) : Piece :=
  ⟨(List.range n).map (fun i => carryRowB i n), [],
    (List.range n).map (fun i => (2 * n + i, .carry (SlabLin.word (2 * i)) (SlabLin.word (2 * i + 1)) SlabLin.zero))⟩
where carryRowB (i n : Nat) : SlabAndRow :=
  Dsig.Compiler.SlabDsl.carryRow (SlabLin.word (2 * i)) (SlabLin.word (2 * i + 1)) SlabLin.zero (2 * n + i)

def benchMul (n : Nat) : CurveCircuit := ofPiece (4 * n) [] (benchMulPiece n)
def benchMulRecipe (n : Nat) : ByteArray := encodeRecipe (4 * n) (2 * n) (benchMulPiece n).steps
def benchAdc (n : Nat) : CurveCircuit := ofPiece (3 * n) [] (benchAdcPiece n)
def benchAdcRecipe (n : Nat) : ByteArray := encodeRecipe (3 * n) (2 * n) (benchAdcPiece n).steps

/-- `n` wide rows (sum rows of one `128×128` product): words `4i .. 4i+3` are the operands,
`4n + 4i ..` the product. -/
def benchWidePiece (n : Nat) : Piece :=
  (List.range n).foldr (fun i acc => widePiece (4 * i) (4 * i + 1) (4 * i + 2) (4 * i + 3) (4 * n + 4 * i) ++ acc)
    Piece.empty
def benchWide (n : Nat) : CurveCircuit := ofPiece (8 * n) [] (benchWidePiece n)
def benchWideRecipe (n : Nat) : ByteArray := encodeRecipe (8 * n) (4 * n) (benchWidePiece n).steps

/-- `n` reads of a public 256-entry identity table (a byte range check): address word `i`,
value word `n + i`. -/
def benchRead (n : Nat) : SlabCircuit :=
  { numWords := 2 * n, pubIoWords := [], andRows := [],
    shoutTables := [⟨8, 1, .publicTable ((List.range 256).map fun i => [BitVec.ofNat 64 i])⟩],
    shoutReads := (List.range n).map fun i => ⟨0, SlabLin.word i, [SlabLin.word (n + i)]⟩ }
def benchReadRecipe (n : Nat) : ByteArray :=
  encodeRecipe (2 * n) n ((List.range n).map fun i => (n + i, .lin (SlabLin.word i)))


open Dsig.Compiler.SlabSum

/-- Replay the rows of a circuit emitted by `ofPiece`. These circuits
have no lookup reads. Check the public words against the same trace. -/
def checkPiece (numWords : Nat) (pub : List Nat) (P : Piece)
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) : Bool :=
  let c := ofPiece numWords pub P
  decide (pubIo = c.slab.pubIoWords.map w) &&
    c.slab.allAndRows.all (fun r => decide ((r.a.eval w &&& r.b.eval w) ^^^ r.c.eval w = 0#64)) &&
    c.slab.mulRows.all (fun r => decide ((r.lhs.eval w).toNat * (r.rhs.eval w).toNat =
      (r.lo.eval w).toNat + 2 ^ 64 * (r.hi.eval w).toNat)) &&
    c.sums.all (fun r => decide (prodsVal w r.prods % order 320 = linsVal w r.lins % order 320))

theorem checked_piece_sat {numWords : Nat} {pub : List Nat} {P : Piece}
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (h : checkPiece numWords pub P pubIo w = true) :
    (ofPiece numWords pub P).Sat pubIo w := by
  simp only [checkPiece, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hp, ha⟩, hm⟩, hs⟩ := h
  refine ⟨(sat_iff_pubIo _ _ _).2 ⟨hp, ha, hm, ?_⟩, hs⟩
  simp [ofPiece, SlabCircuit.allShoutReads]

theorem checked_piece {numWords : Nat} {pub : List Nat} {P : Piece}
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (h : checkPiece numWords pub P pubIo w = true) :
    P.Sat w ∧ pub.map w = pubIo :=
  ⟨ofPiece_sat (checked_piece_sat h), ofPiece_pub (checked_piece_sat h)⟩

theorem checked_fieldMulChain (n : Nat) {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (h : checkPiece (8 + n * fieldMulWords) ([0, 1, 2, 3, 4, 5, 6, 7] ++ chainIn n) (chainPiece n) pubIo w = true) :
    chainVal w n % p = val4 w 0 1 2 3 * val4 w 4 5 6 7 ^ n % p :=
  fieldMulChain_sound (n := n) (checked_piece_sat h)

end Dsig.Curves.Circuits
