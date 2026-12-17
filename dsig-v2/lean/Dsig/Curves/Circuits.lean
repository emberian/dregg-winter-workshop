import Dsig.Curves.Fp25519

/-!
# `Dsig.Curves.Circuits` — the emitted curve circuits and their witness recipes

Each circuit here is a `CurveCircuit`: a `SlabCircuit` plus wide multiplication rows, encoded as
`SLBC` v3 bytes for `dsig_slab::slab_circuit` (plain `SLBC` when it has no wide row), paired with a
*witness recipe* (`WREC` bytes): the `WitOp` steps that compute every non-input word. The recipe
is only how a prover fills the trace; what a verifier checks is the circuit, and the theorems are
about the circuit.

* `fieldMulCircuit`: public `a` (words 0..3), `b` (4..7) and the product (words 70..73).
  `fieldMulCircuit_sound`: the product is `a * b` modulo `2^255 - 19`.
* `fieldMulChain n`: public `a`, `b` and `x_n` with `x_0 = a`, `x_{k+1} = x_k * b`.
  `fieldMulChain_sound`: `x_n ≡ a * b^n (mod 2^255 - 19)`. A chain of `n` multiplications is the
  unit the cost measurements scale.
* `benchMul n`, `benchWide n`, `benchAdc n`, `benchRead n`: `n` bare `64×64` or `128×128`
  multiplication rows, carry rows or byte lookups, for per-row prover costs; no statement.

`WREC` v1: `"WREC"`, version `1 : u32`, `numWords : u32`, `inputWords : u32`, step count `: u32`,
then per step `dst : u32`, `tag : u8` and its operands as `SLBC` linear forms (`encodeSlabLin`):
`0 carry a b cin`, `1 mulLo a b`, `2 mulHi a b`, `3 lin a`, `4 hint` (`kind : u32`, `k : u32`,
`args.length : u32`, the args), `5 andXor a b c` (`(a ∧ b) ⊕ c`), `6 mulWide a0 a1 b0 b1`
(`k : u32`: word `k` of the 256-bit product).
-/

namespace Dsig.Curves.Circuits

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Curves Dsig.Curves.Fp25519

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

/-- A slab circuit with wide multiplication rows. -/
structure CurveCircuit where
  slab : SlabCircuit
  wide : List WideRow := []
  deriving Repr, Inhabited

/-- Satisfaction: the slab circuit's, and every wide row. -/
def CurveCircuit.Sat (c : CurveCircuit) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) : Prop :=
  c.slab.Sat pubIo w ∧ ∀ r ∈ c.wide, r.Sat w

def encodeWideRow (acc : ByteArray) (r : WideRow) : ByteArray :=
  [r.l0, r.l1, r.r0, r.r1, r.p0, r.p1, r.p2, r.p3].foldl encodeSlabLin acc

/-- `SLBC` v3: the v2 header (block count included, possibly `0`) followed by the number of wide
rows; the v2 body; then the wide rows, eight linear forms each. A circuit without wide rows is
written as plain `SLBC`. -/
def encodeCurveCircuit (c : CurveCircuit) : ByteArray :=
  if c.wide.isEmpty then encodeSlabCircuitSlbc c.slab else
  let s := c.slab
  let buf := ByteArray.mk #[0x53, 0x4C, 0x42, 0x43]
  let buf := [3, s.numWords, s.pubIoWords.length, s.andRows.length, s.mulRows.length,
    s.shoutTables.length, s.shoutReads.length, s.blocks.length, c.wide.length].foldl pushU32LE buf
  let buf := s.pubIoWords.foldl pushU32LE buf
  let buf := s.andRows.foldl encodeAndRow buf
  let buf := s.mulRows.foldl encodeMulRow buf
  let buf := s.shoutTables.foldl encodeTable buf
  let buf := s.shoutReads.foldl encodeRead buf
  let buf := s.blocks.foldl encodeBlock buf
  c.wide.foldl encodeWideRow buf

def m64Rows (ms : List MulRow) : List SlabMul64Row :=
  ms.filterMap fun | .m64 r => some r | .wide _ => none
def wideRows (ms : List MulRow) : List WideRow :=
  ms.filterMap fun | .wide r => some r | .m64 _ => none

/-- A circuit from a piece: `numWords` words, the given public words. -/
def ofPiece (numWords : Nat) (pub : List Nat) (P : Piece) : CurveCircuit :=
  { slab := { numWords := numWords, pubIoWords := pub, andRows := P.ands, mulRows := m64Rows P.muls },
    wide := wideRows P.muls }

theorem ofPiece_sat {numWords : Nat} {pub : List Nat} {P : Piece} {pubIo : List (BitVec 64)}
    {w : Nat → BitVec 64} (h : (ofPiece numWords pub P).Sat pubIo w) : P.Sat w := by
  obtain ⟨⟨_, _, ha, hm, _⟩, hw⟩ := h
  refine ⟨fun r hr => ha r (by simpa [ofPiece, SlabCircuit.allAndRows] using hr), fun r hr => ?_⟩
  cases r with
  | m64 r => exact hm r (by simp only [ofPiece, m64Rows, List.mem_filterMap]; exact ⟨_, hr, rfl⟩)
  | wide r => exact hw r (by simp only [ofPiece, wideRows, List.mem_filterMap]; exact ⟨_, hr, rfl⟩)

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
    val4 w 70 71 72 73 % p = val4 w 0 1 2 3 * val4 w 4 5 6 7 % p :=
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

/-- `n` wide rows: words `4i .. 4i+3` are the operands, `4n + 4i ..` the product. -/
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

end Dsig.Curves.Circuits
