/-!
# `Dsig.Compiler.SlabCircuit` — Unified Law-#1 `ZkSlab` Multi-Coprocessor Circuit Descriptor (`SLBC` v1/v2)

Canonical Lean-authored circuit intermediate representation and deterministic little-endian `SLBC`
binary format covering the full characteristic-2 64-bit `ZkSlab` proving substrate:

1. **`SlabWordAndRow`**: 64-bit word bitwise AND + GF(2)-linear shifted-word XOR constraints
   `(a.eval w &&& b.eval w) ^^^ c.eval w = 0#64` (`SimdWordAndZkCo`).
2. **`SlabIntMul64Row`**: 64×64 -> 128-bit unsigned integer multiplication constraints
   `(lhs.eval w).toNat * (rhs.eval w).toNat = (lo.eval w).toNat + 2^64 * (hi.eval w).toNat`
   (`IntMulZkCo`).
3. **`ShoutTableDecl` & `ShoutReadRow`**: Multi-word (`tupleWords >= 1`) read-only / write-once
   lookup arenas (`SelfShoutZkCo` + `WiringZk`), supporting both public constant tables
   (`.publicTable rows`) and private witness-trace-pinned arenas (`.witnessSlice wordOffset`, where
   entry `idx < 2^addrBits`, component `j < tupleWords` is pinned bit-for-bit to
   `w (wordOffset + idx * tupleWords + j)`).
4. **`pubIoWords`**: Explicit list of public input/output word indices pinned to the verifier's
   public statement (`pubIo[k] = w (pubIoWords[k])`).
5. **`UniformRowBlock`** (`SLBC` v2): `count` instances of a template of AND rows and reads whose
   word codes resolve per instance to `off + r * stride` or to the constant `idxBase + r`. The
   descriptor stores the template once; its meaning is the unrolled rows.

A circuit that is a `SlabCircuit` value is authored here, comes with a Lean theorem of the shape
`SlabCircuit.Sat c pubIo w → Spec`, is pinned as `.slbc` bytes and is run by the one generic
Rust interpreter (`dsig_slab::slab_circuit`). The circuits emitted this way are the `BlindedPort`
legs, the `SymbolicBisim` upgrade gates, the `RankedReasons` checkers, the `FutamuraWordMembrane`
residuals, the `ZkHol` proof-DAG checker, the default `ZkLean` checker and the `dsig-sheetpan`
receipt circuits (the 16-word block that is the step relation of its recursive proof, and the
standalone receipt batch).

Not every `ZkSlab` circuit is one of these. The recursive step verifier and gadgets of
`dsig-sheetpan`, the semantic VM and sorted-gap nullifier tree of `panzk-zkvm`, and `panzk-zktls`
still build word constraints by hand in Rust. `dsig-slab/tests/slab_law1_ast_gate.rs` lists every
such file with its number of authoring sites; the list may only shrink, and the claim "no
handwritten Rust constraint builders" becomes true when it is empty.
-/

namespace Dsig.Compiler.SlabCircuit

set_option autoImplicit false

/-- Bit-level shift or rotation applied to a 64-bit word (or parallel 32-bit half-words, or four
parallel 16-bit lanes), matching `dsig-slab` `ShiftOp` and `PanZk.Zkvm.WordCompile.ShiftOp`
tag-for-tag (`0..7`, and `16` for `sll16`). -/
inductive SlabShiftOp where
  | id
  | sll (s : UInt8)
  | srl (s : UInt8)
  | sar (s : UInt8)
  | rotr32 (s : UInt8)
  | rotr64 (s : UInt8)
  | sll32 (s : UInt8)
  | srl32 (s : UInt8)
  /-- Four parallel 16-bit logical left shifts: no bit crosses from one lane into the next. -/
  | sll16 (s : UInt8)
  deriving DecidableEq, Repr, Inhabited

/-- Evaluate a `SlabShiftOp` on a 64-bit word. -/
def SlabShiftOp.eval (op : SlabShiftOp) (x : BitVec 64) : BitVec 64 :=
  match op with
  | .id => x
  | .sll s => if s.toNat ≥ 64 then 0#64 else x <<< s.toNat
  | .srl s => if s.toNat ≥ 64 then 0#64 else x >>> s.toNat
  | .sar s => x.sshiftRight (min s.toNat 63)
  | .rotr32 s =>
    let r := s.toNat % 32
    let lo := (BitVec.extractLsb' 0 32 x).rotateRight r
    let hi := (BitVec.extractLsb' 32 32 x).rotateRight r
    BitVec.append hi lo
  | .rotr64 s => x.rotateRight (s.toNat % 64)
  | .sll32 s =>
    if s.toNat ≥ 32 then 0#64
    else
      let lo := (BitVec.extractLsb' 0 32 x) <<< s.toNat
      let hi := (BitVec.extractLsb' 32 32 x) <<< s.toNat
      BitVec.append hi lo
  | .srl32 s =>
    if s.toNat ≥ 32 then 0#64
    else
      let lo := (BitVec.extractLsb' 0 32 x) >>> s.toNat
      let hi := (BitVec.extractLsb' 32 32 x) >>> s.toNat
      BitVec.append hi lo
  | .sll16 s =>
    if s.toNat ≥ 16 then 0#64
    else
      let l := fun k => (BitVec.extractLsb' (16 * k) 16 x) <<< s.toNat
      BitVec.append (BitVec.append (l 3) (l 2)) (BitVec.append (l 1) (l 0))

/-- Bit `i` of a 16-bit lane shift: bit `i - s` of the word when `i` is at least `s` into its lane,
else `0`. -/
theorem SlabShiftOp.sll16_getLsbD (s : UInt8) (hs : s.toNat < 16) (x : BitVec 64) (i : Nat) (hi : i < 64) :
    ((SlabShiftOp.sll16 s).eval x).getLsbD i = (decide (s.toNat ≤ i % 16) && x.getLsbD (i - s.toNat)) := by
  simp only [SlabShiftOp.eval, show ¬ s.toNat ≥ 16 by omega, ↓reduceIte, BitVec.append_eq,
    BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb']
  rcases (by omega : i < 16 ∨ (16 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 64)) with
    h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [show i < 32 by omega, show i < 16 by omega, ↓reduceIte, decide_true, Bool.true_and,
      Nat.mod_eq_of_lt h]
    by_cases hsi : s.toNat ≤ i
    · simp [show ¬ i < s.toNat by omega, hsi, show 16 * 0 + (i - s.toNat) = i - s.toNat by omega,
        show i - s.toNat < 16 by omega]
    · simp [show i < s.toNat by omega, hsi]
  · simp only [show i < 32 by omega, show ¬ i < 16 by omega, ↓reduceIte, show i - 16 < 16 by omega,
      decide_true, Bool.true_and, show i % 16 = i - 16 by omega]
    by_cases hsi : s.toNat ≤ i - 16
    · simp [show ¬ i - 16 < s.toNat by omega, hsi, show 16 * 1 + (i - 16 - s.toNat) = i - s.toNat by omega,
        show i - 16 - s.toNat < 16 by omega]
    · simp [show i - 16 < s.toNat by omega, hsi]
  · simp only [show ¬ i < 32 by omega, show i - 32 < 16 by omega, ↓reduceIte, decide_true,
      Bool.true_and, show i % 16 = i - 32 by omega]
    by_cases hsi : s.toNat ≤ i - 32
    · simp [show ¬ i - 32 < s.toNat by omega, hsi, show 16 * 2 + (i - 32 - s.toNat) = i - s.toNat by omega,
        show i - 32 - s.toNat < 16 by omega]
    · simp [show i - 32 < s.toNat by omega, hsi]
  · simp only [show ¬ i < 32 by omega, show ¬ i - 32 < 16 by omega, ↓reduceIte,
      show i - 32 - 16 < 16 by omega, decide_true, Bool.true_and, show i % 16 = i - 48 by omega]
    by_cases hsi : s.toNat ≤ i - 48
    · simp [show ¬ i - 32 - 16 < s.toNat by omega, hsi,
        show 16 * 3 + (i - 32 - 16 - s.toNat) = i - s.toNat by omega, show i - 32 - 16 - s.toNat < 16 by omega]
    · simp [show i - 32 - 16 < s.toNat by omega, hsi]

/-- Bits `0 .. 14` of every 16-bit lane. -/
def lane16Mask : BitVec 64 := 0x7FFF7FFF7FFF7FFF#64

theorem lane16Mask_getLsbD : ∀ i, i < 64 → lane16Mask.getLsbD i = decide (i % 16 ≠ 15) := by decide

/-- A lane shift by one is the word's lane-local bits shifted by one. -/
theorem SlabShiftOp.sll16_one (x : BitVec 64) : (SlabShiftOp.sll16 1).eval x = (x &&& lane16Mask) <<< 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [SlabShiftOp.sll16_getLsbD 1 (by decide) x i hi, BitVec.getLsbD_shiftLeft]
  simp only [show (1 : UInt8).toNat = 1 from rfl, decide_eq_true hi, Bool.true_and]
  by_cases h0 : i < 1
  · simp [h0, show i % 16 = 0 by omega]
  · rw [BitVec.getLsbD_and, lane16Mask_getLsbD (i - 1) (by omega)]
    by_cases e : i % 16 = 0
    · simp [h0, e, show (i - 1) % 16 = 15 by omega]
    · simp [h0, show 1 ≤ i % 16 by omega, show (i - 1) % 16 ≠ 15 by omega]

/-- Tag + immediate byte encoding of `SlabShiftOp` (`tag : UInt8`, `amt : UInt8`). -/
def SlabShiftOp.toPair : SlabShiftOp → UInt8 × UInt8
  | .id => (0, 0)
  | .sll s => (1, s)
  | .srl s => (2, s)
  | .sar s => (3, s)
  | .rotr32 s => (4, s)
  | .rotr64 s => (5, s)
  | .sll32 s => (6, s)
  | .srl32 s => (7, s)
  | .sll16 s => (16, s)

def SlabShiftOp.ofPair? : UInt8 → UInt8 → Option SlabShiftOp
  | 0, 0 => some .id
  | 1, s => some (.sll s)
  | 2, s => some (.srl s)
  | 3, s => some (.sar s)
  | 4, s => some (.rotr32 s)
  | 5, s => some (.rotr64 s)
  | 6, s => some (.sll32 s)
  | 7, s => some (.srl32 s)
  | 16, s => some (.sll16 s)
  | _, _ => none

/-- `GF(2)`-linear combination of shifted 64-bit witness words plus a 64-bit constant. -/
structure SlabLin where
  constWord : BitVec 64
  terms : List (Nat × SlabShiftOp)
  deriving DecidableEq, Repr, Inhabited

def SlabLin.eval (lin : SlabLin) (w : Nat → BitVec 64) : BitVec 64 :=
  lin.terms.foldl (fun acc t => acc ^^^ t.2.eval (w t.1)) lin.constWord

def SlabLin.zero : SlabLin := ⟨0#64, []⟩
def SlabLin.const (c : BitVec 64) : SlabLin := ⟨c, []⟩
def SlabLin.word (idx : Nat) : SlabLin := ⟨0#64, [(idx, .id)]⟩
def SlabLin.shift (idx : Nat) (op : SlabShiftOp) : SlabLin := ⟨0#64, [(idx, op)]⟩
def SlabLin.xor (x y : SlabLin) : SlabLin := ⟨x.constWord ^^^ y.constWord, x.terms ++ y.terms⟩
def SlabLin.not (x : SlabLin) : SlabLin := ⟨x.constWord ^^^ BitVec.allOnes 64, x.terms⟩

def SlabLin.Bounded (n : Nat) (lin : SlabLin) : Prop :=
  ∀ t ∈ lin.terms, t.1 < n

/-- One 64-bit bitwise AND constraint `(a.eval w &&& b.eval w) ^^^ c.eval w = 0#64`. -/
structure SlabAndRow where
  a : SlabLin
  b : SlabLin
  c : SlabLin
  deriving DecidableEq, Repr, Inhabited

def SlabAndRow.Sat (row : SlabAndRow) (w : Nat → BitVec 64) : Prop :=
  (row.a.eval w &&& row.b.eval w) ^^^ row.c.eval w = 0#64

def SlabAndRow.eqLin (lhs rhs : SlabLin) : SlabAndRow :=
  ⟨SlabLin.zero, SlabLin.zero, lhs.xor rhs⟩

def SlabAndRow.Bounded (n : Nat) (row : SlabAndRow) : Prop :=
  row.a.Bounded n ∧ row.b.Bounded n ∧ row.c.Bounded n

/-- One 64×64 -> 128-bit unsigned integer multiplication constraint. -/
structure SlabMul64Row where
  lhs : SlabLin
  rhs : SlabLin
  lo : SlabLin
  hi : SlabLin
  deriving DecidableEq, Repr, Inhabited

def SlabMul64Row.Sat (row : SlabMul64Row) (w : Nat → BitVec 64) : Prop :=
  (row.lhs.eval w).toNat * (row.rhs.eval w).toNat =
    (row.lo.eval w).toNat + 2 ^ 64 * (row.hi.eval w).toNat

def SlabMul64Row.Bounded (n : Nat) (row : SlabMul64Row) : Prop :=
  row.lhs.Bounded n ∧ row.rhs.Bounded n ∧ row.lo.Bounded n ∧ row.hi.Bounded n

/-- Backing source of a `SelfShout` lookup table of `2^addrBits` entries, each `tupleWords` words wide. -/
inductive ShoutTableSource where
  /-- Fixed public table embedded in the circuit descriptor (`rows.length = 2^addrBits`, each row `tupleWords` words). -/
  | publicTable (rows : List (List (BitVec 64)))
  /-- Write-once arena backed directly by witness words starting at `wordOffset`:
      entry `idx`, component `j` equals `w (wordOffset + idx * tupleWords + j)`, enforced in Rust via `WiringZk`. -/
  | witnessSlice (wordOffset : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Declaration of a `SelfShout` table in a `SlabCircuit`. -/
structure ShoutTableDecl where
  addrBits : Nat
  tupleWords : Nat
  source : ShoutTableSource
  deriving DecidableEq, Repr, Inhabited

/-- Read component `j` of entry `idx` from `ShoutTableDecl` under witness trace `w`. -/
def ShoutTableDecl.entryWord (decl : ShoutTableDecl) (w : Nat → BitVec 64) (idx j : Nat) : BitVec 64 :=
  match decl.source with
  | .publicTable rows => ((rows.getD idx []).getD j 0#64)
  | .witnessSlice off => w (off + idx * decl.tupleWords + j)

def ShoutTableDecl.WF (numWords : Nat) (decl : ShoutTableDecl) : Prop :=
  0 < decl.tupleWords ∧
  match decl.source with
  | .publicTable rows =>
    rows.length = 2 ^ decl.addrBits ∧ ∀ r ∈ rows, r.length = decl.tupleWords
  | .witnessSlice off =>
    off + (2 ^ decl.addrBits) * decl.tupleWords ≤ numWords

/-- One `SelfShout` random-access lookup constraint:
    `addr.eval w < 2^table.addrBits` and for each `j < tupleWords`, `(vals[j]).eval w = table[addr][j]`. -/
structure ShoutReadRow where
  tableId : Nat
  addr : SlabLin
  vals : List SlabLin
  deriving DecidableEq, Repr, Inhabited

def ShoutReadRow.Sat (tables : List ShoutTableDecl) (rd : ShoutReadRow) (w : Nat → BitVec 64) : Prop :=
  ∃ decl, tables[rd.tableId]? = some decl ∧
    rd.vals.length = decl.tupleWords ∧
    (rd.addr.eval w).toNat < 2 ^ decl.addrBits ∧
    ∀ (j : Nat) (hj : j < rd.vals.length),
      (rd.vals[j]'hj).eval w = decl.entryWord w (rd.addr.eval w).toNat j

def ShoutReadRow.Bounded (numWords numTables : Nat) (rd : ShoutReadRow) : Prop :=
  rd.tableId < numTables ∧ rd.addr.Bounded numWords ∧ ∀ v ∈ rd.vals, v.Bounded numWords

/-- `rd.Sat` with the read's operands evaluated in `v` and witness-slice tables read from `w`.
`rd.SatIn tables w w` is `rd.Sat tables w`. -/
def ShoutReadRow.SatIn (tables : List ShoutTableDecl) (rd : ShoutReadRow) (v w : Nat → BitVec 64) :
    Prop :=
  ∃ decl, tables[rd.tableId]? = some decl ∧
    rd.vals.length = decl.tupleWords ∧
    (rd.addr.eval v).toNat < 2 ^ decl.addrBits ∧
    ∀ (j : Nat) (hj : j < rd.vals.length),
      (rd.vals[j]'hj).eval v = decl.entryWord w (rd.addr.eval v).toNat j

theorem ShoutReadRow.satIn_self (tables : List ShoutTableDecl) (rd : ShoutReadRow)
    (w : Nat → BitVec 64) : rd.SatIn tables w w ↔ rd.Sat tables w := Iff.rfl

/-! ## Uniform row blocks (`SLBC` v2)

A `UniformRowBlock` is `count` instances of one template. The template is ordinary rows whose word
indices are *codes*: code `k` names `refs[k]`, which in instance `r` is witness word
`off + r * stride` (`.affine off stride`) or the constant `idxBase + r` (`.index`). Instance `r`
is the template evaluated in the witness view `b.view r w`; read tables stay indexed by `w`.
`SlabGadgets.UniformRowBlock.sat_iff_unrolled` proves this is the same as the unrolled rows
`b.unrollAnd`, `b.unrollReads`. -/

/-- What a template word code names in one instance. -/
inductive BlockRef where
  /-- Witness word `off + r * stride` in instance `r`. -/
  | affine (off stride : Nat)
  /-- The constant `idxBase + r` in instance `r`. -/
  | index
  deriving DecidableEq, Repr, Inhabited

structure UniformRowBlock where
  count : Nat
  idxBase : Nat
  refs : List BlockRef
  templateAndRows : List SlabAndRow
  templateShoutReads : List ShoutReadRow := []
  deriving DecidableEq, Repr, Inhabited

def BlockRef.value (idxBase r : Nat) (w : Nat → BitVec 64) : BlockRef → BitVec 64
  | .affine off stride => w (off + r * stride)
  | .index => BitVec.ofNat 64 (idxBase + r)

/-- The witness seen by instance `r`: code `k` reads `refs[k]`, an unknown code reads `0`. -/
def UniformRowBlock.view (b : UniformRowBlock) (r : Nat) (w : Nat → BitVec 64) :
    Nat → BitVec 64 :=
  fun k => match b.refs[k]? with
    | some ref => ref.value b.idxBase r w
    | none => 0#64

def UniformRowBlock.Sat (b : UniformRowBlock) (tables : List ShoutTableDecl)
    (w : Nat → BitVec 64) : Prop :=
  ∀ r, r < b.count →
    (∀ row ∈ b.templateAndRows, row.Sat (b.view r w)) ∧
    ∀ rd ∈ b.templateShoutReads, rd.SatIn tables (b.view r w) w

/-- Constant contribution of template term `t` in instance `r`. -/
def UniformRowBlock.termConst (b : UniformRowBlock) (r : Nat) (t : Nat × SlabShiftOp) :
    BitVec 64 :=
  match b.refs[t.1]? with
  | some (.affine _ _) => 0#64
  | some .index => t.2.eval (BitVec.ofNat 64 (b.idxBase + r))
  | none => t.2.eval 0#64

/-- Witness term of template term `t` in instance `r`. -/
def UniformRowBlock.termWord (b : UniformRowBlock) (r : Nat) (t : Nat × SlabShiftOp) :
    Option (Nat × SlabShiftOp) :=
  match b.refs[t.1]? with
  | some (.affine off stride) => some (off + r * stride, t.2)
  | _ => none

/-- Instance `r` of a template linear form, over the real witness. -/
def UniformRowBlock.instLin (b : UniformRowBlock) (r : Nat) (lin : SlabLin) : SlabLin :=
  ⟨lin.terms.foldl (fun c t => c ^^^ b.termConst r t) lin.constWord,
   lin.terms.filterMap (b.termWord r)⟩

def UniformRowBlock.instAnd (b : UniformRowBlock) (r : Nat) (row : SlabAndRow) : SlabAndRow :=
  ⟨b.instLin r row.a, b.instLin r row.b, b.instLin r row.c⟩

def UniformRowBlock.instRead (b : UniformRowBlock) (r : Nat) (rd : ShoutReadRow) : ShoutReadRow :=
  ⟨rd.tableId, b.instLin r rd.addr, rd.vals.map (b.instLin r)⟩

/-- All AND rows of the block, instance by instance. -/
def UniformRowBlock.unrollAnd (b : UniformRowBlock) : List SlabAndRow :=
  (List.range b.count).flatMap (fun r => b.templateAndRows.map (b.instAnd r))

def UniformRowBlock.unrollReads (b : UniformRowBlock) : List ShoutReadRow :=
  (List.range b.count).flatMap (fun r => b.templateShoutReads.map (b.instRead r))

/-- Complete Law-#1 `ZkSlab` circuit descriptor (`SLBC` v1, or v2 when `blocks ≠ []`). -/
structure SlabCircuit where
  numWords : Nat
  pubIoWords : List Nat
  andRows : List SlabAndRow
  mulRows : List SlabMul64Row := []
  shoutTables : List ShoutTableDecl := []
  shoutReads : List ShoutReadRow := []
  blocks : List UniformRowBlock := []
  deriving DecidableEq, Repr, Inhabited

/-- The AND rows a circuit constrains: its blocks' instances, then `andRows`. For `blocks = []`
this is `andRows` by definition. -/
def SlabCircuit.allAndRows (c : SlabCircuit) : List SlabAndRow :=
  c.blocks.flatMap UniformRowBlock.unrollAnd ++ c.andRows

def SlabCircuit.allShoutReads (c : SlabCircuit) : List ShoutReadRow :=
  c.blocks.flatMap UniformRowBlock.unrollReads ++ c.shoutReads

def SlabCircuit.WF (c : SlabCircuit) : Prop :=
  (∀ idx ∈ c.pubIoWords, idx < c.numWords) ∧
  (∀ r ∈ c.allAndRows, r.Bounded c.numWords) ∧
  (∀ r ∈ c.mulRows, r.Bounded c.numWords) ∧
  (∀ t ∈ c.shoutTables, t.WF c.numWords) ∧
  (∀ rd ∈ c.allShoutReads, rd.Bounded c.numWords c.shoutTables.length)

/-- Formal satisfaction semantics of a `SlabCircuit` for public statement `pubIo` and private word
trace `w`. Block instances are constrained like the flat rows (`allAndRows`, `allShoutReads`). -/
def SlabCircuit.Sat (c : SlabCircuit) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) : Prop :=
  pubIo.length = c.pubIoWords.length ∧
  (∀ (k : Nat) (hk : k < pubIo.length) (hkw : k < c.pubIoWords.length),
    w (c.pubIoWords[k]'hkw) = pubIo[k]'hk) ∧
  (∀ r ∈ c.allAndRows, r.Sat w) ∧
  (∀ r ∈ c.mulRows, r.Sat w) ∧
  (∀ rd ∈ c.allShoutReads, rd.Sat c.shoutTables w)

/-! ## Canonical Little-Endian `SLBC` Binary Wire Codec

A circuit without blocks is written as `SLBC` v1; a circuit with blocks as `SLBC` v2. The two
differ only in the version word, one extra header word and one extra body section.

Header (`32` bytes in v1, `36` in v2):
- `[0..4]`   magic `"SLBC"` (`0x53, 0x4C, 0x42, 0x43`)
- `[4..8]`   version `1` or `2 : UInt32` (LE)
- `[8..12]`  `numWords : UInt32` (LE)
- `[12..16]` `pubIoWords.length : UInt32` (LE)
- `[16..20]` `andRows.length : UInt32` (LE)
- `[20..24]` `mulRows.length : UInt32` (LE)
- `[24..28]` `shoutTables.length : UInt32` (LE)
- `[28..32]` `shoutReads.length : UInt32` (LE)
- `[32..36]` (v2 only) `blocks.length : UInt32` (LE), never `0`

Body sections (in exact header order):
1. `pubIoWords`: `u32` LE × `pubIoWords.length`
2. `andRows`: for each row, `encodeLin a ++ encodeLin b ++ encodeLin c`
3. `mulRows`: for each row, `encodeLin lhs ++ encodeLin rhs ++ encodeLin lo ++ encodeLin hi`
4. `shoutTables`: for each decl:
   - `addrBits : u32` LE, `tupleWords : u32` LE, `kind : u8` (`0` = `publicTable`, `1` = `witnessSlice`)
   - if `kind = 0`: `(2^addrBits * tupleWords)` `u64` LE words in row-major order
   - if `kind = 1`: `wordOffset : u32` LE
5. `shoutReads`: for each read:
   - `tableId : u32` LE, `vals.length : u32` LE, `encodeLin addr`, then `vals.length` × `encodeLin val_j`
6. (v2 only) `blocks`: for each block:
   - `count`, `idxBase`, `refs.length`, `templateAndRows.length`, `templateShoutReads.length` (`u32` LE each)
   - each ref: `0 : u8`, `off : u32`, `stride : u32` (`.affine`) or `1 : u8` (`.index`)
   - the template AND rows as in section 2, then the template reads as in section 5

Where `encodeLin lin`:
- `constWord : u64` LE (`8` bytes)
- `terms.length : u32` LE (`4` bytes)
- for each `(wordIdx, op)` in `terms` (`6` bytes/term):
  - `wordIdx : u32` LE (`4` bytes), `opTag : u8` (`1` byte), `opAmt : u8` (`1` byte).

Every section is written by a left fold that appends to one `ByteArray`, so encoding is linear in
the output size.
-/

def pushU32LE (buf : ByteArray) (v : Nat) : ByteArray :=
  let b0 : UInt8 := UInt8.ofNat (v % 256)
  let b1 : UInt8 := UInt8.ofNat ((v / 256) % 256)
  let b2 : UInt8 := UInt8.ofNat ((v / 65536) % 256)
  let b3 : UInt8 := UInt8.ofNat ((v / 16777216) % 256)
  (((buf.push b0).push b1).push b2).push b3

def pushU64LE (buf : ByteArray) (w : BitVec 64) : ByteArray :=
  let v := w.toNat
  let lo := v % 4294967296
  let hi := v / 4294967296
  pushU32LE (pushU32LE buf lo) hi

def encodeSlabLin (buf : ByteArray) (lin : SlabLin) : ByteArray :=
  let buf := pushU64LE buf lin.constWord
  let buf := pushU32LE buf lin.terms.length
  lin.terms.foldl (fun acc (idx, op) =>
    let (tag, amt) := op.toPair
    ((pushU32LE acc idx).push tag).push amt) buf

def encodeAndRow (acc : ByteArray) (r : SlabAndRow) : ByteArray :=
  encodeSlabLin (encodeSlabLin (encodeSlabLin acc r.a) r.b) r.c

def encodeMulRow (acc : ByteArray) (r : SlabMul64Row) : ByteArray :=
  encodeSlabLin (encodeSlabLin (encodeSlabLin (encodeSlabLin acc r.lhs) r.rhs) r.lo) r.hi

def encodeTable (acc : ByteArray) (t : ShoutTableDecl) : ByteArray :=
  let acc := pushU32LE (pushU32LE acc t.addrBits) t.tupleWords
  match t.source with
  | .publicTable rows =>
    let acc := acc.push 0
    rows.foldl (fun a2 row => row.foldl pushU64LE a2) acc
  | .witnessSlice off =>
    pushU32LE (acc.push 1) off

def encodeRead (acc : ByteArray) (rd : ShoutReadRow) : ByteArray :=
  let acc := encodeSlabLin (pushU32LE (pushU32LE acc rd.tableId) rd.vals.length) rd.addr
  rd.vals.foldl encodeSlabLin acc

def encodeBlockRef (acc : ByteArray) : BlockRef → ByteArray
  | .affine off stride => pushU32LE (pushU32LE (acc.push 0) off) stride
  | .index => acc.push 1

def encodeBlock (acc : ByteArray) (b : UniformRowBlock) : ByteArray :=
  let acc := pushU32LE (pushU32LE (pushU32LE (pushU32LE (pushU32LE acc b.count) b.idxBase)
    b.refs.length) b.templateAndRows.length) b.templateShoutReads.length
  let acc := b.refs.foldl encodeBlockRef acc
  let acc := b.templateAndRows.foldl encodeAndRow acc
  b.templateShoutReads.foldl encodeRead acc

def encodeSlabCircuitSlbc (c : SlabCircuit) : ByteArray :=
  let v2 := !c.blocks.isEmpty
  let buf := ByteArray.mk #[0x53, 0x4C, 0x42, 0x43]
  let buf := pushU32LE buf (if v2 then 2 else 1)
  let buf := pushU32LE buf c.numWords
  let buf := pushU32LE buf c.pubIoWords.length
  let buf := pushU32LE buf c.andRows.length
  let buf := pushU32LE buf c.mulRows.length
  let buf := pushU32LE buf c.shoutTables.length
  let buf := pushU32LE buf c.shoutReads.length
  let buf := if v2 then pushU32LE buf c.blocks.length else buf
  let buf := c.pubIoWords.foldl pushU32LE buf
  let buf := c.andRows.foldl encodeAndRow buf
  let buf := c.mulRows.foldl encodeMulRow buf
  let buf := c.shoutTables.foldl encodeTable buf
  let buf := c.shoutReads.foldl encodeRead buf
  c.blocks.foldl encodeBlock buf

end Dsig.Compiler.SlabCircuit
