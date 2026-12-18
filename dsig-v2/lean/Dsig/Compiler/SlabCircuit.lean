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

/-- A periodic cyclic run of ones in a 64-bit word: in every block of `2 ^ k` bits (`k ≤ 6`),
the `lenm1 + 1` bits from bit `start` of the block on, wrapping around within the block. Zero
extension is `⟨6, 0, 31⟩`; byte and half-word fields, a word with one bit clear (`⟨6, j + 1, 62⟩`),
the lanes of a 16-bit lane shift (`⟨4, s, 15 - s⟩`) and the bit-slicing masks `0x5555…`,
`0x3333…`, `0x0F0F…` are runs too. On the recorded Solana slot (`solana-lift-rewrite-census`)
these cover 95.5% of the executed AND/OR-with-a-constant masks; the rest are scattered flag
constants. -/
structure MaskCode where
  k : Fin 7
  start : Fin 64
  lenm1 : Fin 64
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- Block length `2 ^ k` of a mask code. -/
def MaskCode.period (m : MaskCode) : Nat := 2 ^ m.k.val

/-- A canonical mask code: `start` and `lenm1` inside one block. -/
def MaskCode.WF (m : MaskCode) : Prop :=
  m.start.val < m.period ∧ m.lenm1.val < m.period

instance (m : MaskCode) : Decidable m.WF := by unfold MaskCode.WF; infer_instance

/-- Bit `i` of the mask: `i` lies at most `lenm1` bits past `start`, cyclically within its block. -/
def MaskCode.bit (m : MaskCode) (i : Nat) : Bool :=
  decide ((i + 64 - m.start.val) % m.period ≤ m.lenm1.val)

/-- The mask as a word. -/
def MaskCode.bits (m : MaskCode) : BitVec 64 :=
  (BitVec.ofBoolListLE ((List.range 64).map m.bit)).cast (by simp)

theorem MaskCode.getLsbD_bits (m : MaskCode) (i : Nat) :
    m.bits.getLsbD i = (decide (i < 64) && m.bit i) := by
  unfold MaskCode.bits
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  by_cases h : i < 64
  · simp [h, List.getD_eq_getElem?_getD]
  · simp [h, List.getD_eq_getElem?_getD]

/-- Bit-level shift or rotation applied to a 64-bit word (or parallel 32-bit half-words), or a
word rotated, shifted arithmetically and masked (`rsm`), matching `dsig-slab` `ShiftOp` and
`PanZk.Zkvm.WordCompile.ShiftOp` tag-for-tag (`0..7`; `rsm` is tag `0x80`).

`rsm rot ash m` is `((x rotr rot) >>ₐ ash) ∧ m.bits`. Every operation here copies, into each bit of
its result, one bit of `x` or zero (`SlabShiftOp.src`, `getLsbD_eval`), and `rsm` is the general
such operation up to the mask's form: with `ash = 0` it is any rotation masked by a run (so `sll`,
`srl`, `rotr64`, `sll32`, `srl32`, an AND with a constant run and zero extension), with
`rot = 32, ash = 32` the sign extension of the low half, and with both a signed field extract. The
mask is applied last, so an AND with a constant of a term is the AND of the masks
(`Dsig.Compiler.SlabMask`). -/
inductive SlabShiftOp where
  | id
  | sll (s : UInt8)
  | srl (s : UInt8)
  | sar (s : UInt8)
  | rotr32 (s : UInt8)
  | rotr64 (s : UInt8)
  | sll32 (s : UInt8)
  | srl32 (s : UInt8)
  /-- Rotate right by `rot`, shift right arithmetically by `ash`, AND with `m.bits`. -/
  | rsm (rot ash : Fin 64) (m : MaskCode)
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
  | .rsm r a m => ((x.rotateRight r.val).sshiftRight a.val) &&& m.bits

/-- Bit `i < 64` of a word rotated right by `r`: bit `(i + r) % 64`. -/
theorem rotateRight_getLsbD64 (x : BitVec 64) (r i : Nat) (hi : i < 64) :
    (x.rotateRight r).getLsbD i = x.getLsbD ((i + r % 64) % 64) := by
  rw [BitVec.getLsbD_rotateRight]
  have hr : r % 64 < 64 := Nat.mod_lt _ (by omega)
  by_cases h : i < 64 - r % 64
  · rw [if_pos h]
    congr 1
    omega
  · rw [if_neg h, decide_eq_true hi, Bool.true_and]
    congr 1
    omega

/-- The bit of `x` that bit `b` of `op.eval x` copies, or `none` when that bit is zero: every
operation is a selection of bits (`getLsbD_eval`). This is the profile the receivers weight a
term with (`Dsig.Spine.UniformZkByteCodec.shiftSrcBit`, `dsig_slab::word_ops::ShiftOp::src_bit`). -/
def SlabShiftOp.src : SlabShiftOp → Nat → Option Nat
  | .id, b => some b
  | .sll s, b => if s.toNat ≤ b then some (b - s.toNat) else none
  | .srl s, b => if s.toNat + b < 64 then some (s.toNat + b) else none
  | .sar s, b => some (if min s.toNat 63 + b < 64 then min s.toNat 63 + b else 63)
  | .rotr64 s, b => some ((b + s.toNat % 64) % 64)
  | .rotr32 s, b => some (if b < 32 then (b + s.toNat % 32) % 32 else 32 + (b - 32 + s.toNat % 32) % 32)
  | .sll32 s, b => if s.toNat < 32 ∧ s.toNat ≤ b % 32 then some (b - s.toNat) else none
  | .srl32 s, b => if s.toNat + b % 32 < 32 then some (s.toNat + b) else none
  | .rsm r a m, b =>
    if m.bit b then some ((min (b + a.val) 63 + r.val) % 64) else none

theorem SlabShiftOp.src_lt (op : SlabShiftOp) (b : Nat) (hb : b < 64) (s : Nat)
    (h : op.src b = some s) : s < 64 := by
  cases op <;> simp only [SlabShiftOp.src] at h
  all_goals first
    | (cases h; omega)
    | (split at h <;> first | (cases h; omega) | cases h)
    | (cases h; split <;> omega)
    | (cases h; exact Nat.mod_lt _ (by omega))

/-- Bit `b < 64` of `op.eval x` is the bit of `x` that `op.src b` names, or zero. -/
theorem SlabShiftOp.getLsbD_eval (op : SlabShiftOp) (x : BitVec 64) (b : Nat) (hb : b < 64) :
    (op.eval x).getLsbD b = (op.src b).elim false x.getLsbD := by
  cases op with
  | id => rfl
  | sll s =>
    simp only [SlabShiftOp.eval, SlabShiftOp.src]
    by_cases big : s.toNat ≥ 64
    · rw [ite_eq_left big, ite_eq_right (show ¬ s.toNat ≤ b by omega)]
      simp
    · rw [ite_eq_right big, BitVec.getLsbD_shiftLeft]
      by_cases le : s.toNat ≤ b
      · rw [ite_eq_left le]
        simp [hb, show ¬ b < s.toNat by omega]
      · rw [ite_eq_right le]
        simp [show b < s.toNat by omega]
  | srl s =>
    simp only [SlabShiftOp.eval, SlabShiftOp.src]
    by_cases big : s.toNat ≥ 64
    · rw [ite_eq_left big, ite_eq_right (show ¬ s.toNat + b < 64 by omega)]
      simp
    · rw [ite_eq_right big, BitVec.getLsbD_ushiftRight]
      by_cases lt : s.toNat + b < 64
      · rw [ite_eq_left lt]
        rfl
      · rw [ite_eq_right lt]
        exact BitVec.getLsbD_of_ge _ _ (by omega)
  | sar s =>
    simp only [SlabShiftOp.eval, SlabShiftOp.src, Option.elim]
    rw [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
    simp only [show ¬ 64 ≤ b by omega, decide_false, Bool.not_false, Bool.true_and]
    split <;> rfl
  | rotr64 s =>
    simp only [SlabShiftOp.eval, SlabShiftOp.src, Option.elim]
    rw [rotateRight_getLsbD64 x _ b hb, Nat.mod_mod]
  | rotr32 s =>
    simp only [SlabShiftOp.eval, SlabShiftOp.src, Option.elim]
    rw [BitVec.append_eq, BitVec.getLsbD_append]
    by_cases lo : b < 32
    · simp only [lo, ite_true, BitVec.getLsbD_rotateRight, BitVec.getLsbD_extractLsb']
      have m : s.toNat % 32 % 32 = s.toNat % 32 := Nat.mod_mod _ _
      rw [m]
      split
      · simp only [show s.toNat % 32 + b < 32 by omega, decide_true, Bool.true_and, Nat.zero_add]
        congr 1
        omega
      · simp only [show b - (32 - s.toNat % 32) < 32 by omega, decide_true, Bool.true_and,
          Nat.zero_add]
        congr 1
        omega
    · simp only [lo, ite_false, BitVec.getLsbD_rotateRight, BitVec.getLsbD_extractLsb']
      have m : s.toNat % 32 % 32 = s.toNat % 32 := Nat.mod_mod _ _
      rw [m]
      split
      · simp only [show s.toNat % 32 + (b - 32) < 32 by omega, decide_true, Bool.true_and]
        congr 1
        omega
      · simp only [show b - 32 < 32 by omega, show b - 32 - (32 - s.toNat % 32) < 32 by omega,
          decide_true, Bool.true_and]
        congr 1
        omega
  | sll32 s =>
    simp only [SlabShiftOp.eval, SlabShiftOp.src]
    by_cases big : s.toNat ≥ 32
    · rw [ite_eq_left big, ite_eq_right (show ¬ (s.toNat < 32 ∧ s.toNat ≤ b % 32) by omega)]
      simp
    · rw [ite_eq_right big, BitVec.append_eq, BitVec.getLsbD_append]
      by_cases lo : b < 32
      · simp only [lo, ite_true, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb']
        by_cases le : s.toNat ≤ b % 32
        · rw [ite_eq_left ⟨by omega, le⟩]
          simp [show ¬ b < s.toNat by omega, show b - s.toNat < 32 by omega]
        · rw [ite_eq_right (fun h => le h.2)]
          simp [show b < s.toNat by omega]
      · simp only [lo, ite_false, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb']
        by_cases le : s.toNat ≤ b % 32
        · rw [ite_eq_left ⟨by omega, le⟩]
          simp only [show b - 32 < 32 by omega, show ¬ b - 32 < s.toNat by omega,
            show b - 32 - s.toNat < 32 by omega, decide_true, decide_false, Bool.not_false,
            Bool.true_and, Option.elim]
          congr 1
          omega
        · rw [ite_eq_right (fun h => le h.2)]
          simp [show b - 32 < s.toNat by omega]
  | srl32 s =>
    simp only [SlabShiftOp.eval, SlabShiftOp.src]
    by_cases big : s.toNat ≥ 32
    · rw [ite_eq_left big, ite_eq_right (show ¬ s.toNat + b % 32 < 32 by omega)]
      simp
    · rw [ite_eq_right big, BitVec.append_eq, BitVec.getLsbD_append]
      by_cases lo : b < 32
      · simp only [lo, ite_true, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb']
        by_cases lt : s.toNat + b % 32 < 32
        · rw [ite_eq_left lt]
          simp [show s.toNat + b < 32 by omega]
        · rw [ite_eq_right lt]
          simp [show ¬ s.toNat + b < 32 by omega]
      · simp only [lo, ite_false, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb']
        by_cases lt : s.toNat + b % 32 < 32
        · rw [ite_eq_left lt]
          simp only [show s.toNat + (b - 32) < 32 by omega, decide_true, Bool.true_and,
            Option.elim]
          congr 1
          omega
        · rw [ite_eq_right lt]
          simp [show ¬ s.toNat + (b - 32) < 32 by omega]
  | rsm r a m =>
    simp only [SlabShiftOp.eval, SlabShiftOp.src, BitVec.getLsbD_and, MaskCode.getLsbD_bits,
      decide_eq_true hb, Bool.true_and]
    by_cases hm : m.bit b
    · simp only [hm, Bool.and_true, ↓reduceIte, Option.elim]
      rw [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
      simp only [show ¬ 64 ≤ b by omega, decide_false, Bool.not_false, Bool.true_and]
      split
      · rw [rotateRight_getLsbD64 _ _ _ (by omega)]
        congr 1
        omega
      · rw [rotateRight_getLsbD64 _ _ _ (by omega)]
        congr 1
        omega
    · simp [hm]

/-- An operation copies one bit of its argument or zero into each bit, so it distributes over
AND, XOR and every bitwise combination. -/
theorem SlabShiftOp.eval_and (op : SlabShiftOp) (x y : BitVec 64) :
    op.eval (x &&& y) = op.eval x &&& op.eval y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, op.getLsbD_eval _ i hi, op.getLsbD_eval _ i hi, op.getLsbD_eval _ i hi]
  cases op.src i <;> simp [BitVec.getLsbD_and]

theorem SlabShiftOp.eval_xor (op : SlabShiftOp) (x y : BitVec 64) :
    op.eval (x ^^^ y) = op.eval x ^^^ op.eval y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, op.getLsbD_eval _ i hi, op.getLsbD_eval _ i hi, op.getLsbD_eval _ i hi]
  cases op.src i <;> simp [BitVec.getLsbD_xor]

/-- Bits `0 .. 14` of every 16-bit lane. -/
def lane16Mask : BitVec 64 := 0x7FFF7FFF7FFF7FFF#64

theorem lane16Mask_getLsbD : ∀ i, i < 64 → lane16Mask.getLsbD i = decide (i % 16 ≠ 15) := by decide

/-- Four parallel 16-bit logical left shifts by `s < 16`, no bit crossing from one lane into the
next: a rotation by `64 - s` masked to bits `s .. 15` of every lane. (For `s ≥ 16` the zero
word.) -/
def SlabShiftOp.sll16 (s : UInt8) : SlabShiftOp :=
  if h : s.toNat < 16 then
    .rsm ⟨(64 - s.toNat) % 64, Nat.mod_lt _ (by omega)⟩ 0 ⟨4, ⟨s.toNat, by omega⟩, ⟨15 - s.toNat, by omega⟩⟩
  else .sll 64

/-- Bit `i` of a 16-bit lane shift: bit `i - s` of the word when `i` is at least `s` into its lane,
else `0`. -/
theorem SlabShiftOp.sll16_getLsbD (s : UInt8) (hs : s.toNat < 16) (x : BitVec 64) (i : Nat) (hi : i < 64) :
    ((SlabShiftOp.sll16 s).eval x).getLsbD i = (decide (s.toNat ≤ i % 16) && x.getLsbD (i - s.toNat)) := by
  rw [SlabShiftOp.sll16, dif_pos hs, SlabShiftOp.getLsbD_eval _ _ _ hi]
  simp only [SlabShiftOp.src, MaskCode.bit, MaskCode.period, Fin.val_zero, Nat.add_zero,
    show ((4 : Fin 7) : Nat) = 4 from rfl]
  by_cases le : s.toNat ≤ i % 16
  · have : (i + 64 - s.toNat) % 2 ^ 4 ≤ 15 - s.toNat := by omega
    simp only [this, decide_true, ↓reduceIte, Option.elim, le, Bool.true_and]
    congr 1
    omega
  · have : ¬ (i + 64 - s.toNat) % 2 ^ 4 ≤ 15 - s.toNat := by omega
    simp [this, le]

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

/-- Byte encoding of a `SlabShiftOp`: `[tag, amt]` for the shifts (tags `0 .. 7`) and
`[0x80, rot, ash, k, start, lenm1]` for `rsm`; the first byte says how many follow. -/
def SlabShiftOp.bytes : SlabShiftOp → List UInt8
  | .id => [0, 0]
  | .sll s => [1, s]
  | .srl s => [2, s]
  | .sar s => [3, s]
  | .rotr32 s => [4, s]
  | .rotr64 s => [5, s]
  | .sll32 s => [6, s]
  | .srl32 s => [7, s]
  | .rsm r a m => [0x80, UInt8.ofNat r.val, UInt8.ofNat a.val, UInt8.ofNat m.k.val,
      UInt8.ofNat m.start.val, UInt8.ofNat m.lenm1.val]

/-- A byte below `n` as a `Fin n`. -/
def finByte? (n : Nat) (b : UInt8) : Option (Fin n) := if h : b.toNat < n then some ⟨b.toNat, h⟩ else none

theorem finByte?_ofNat {n : Nat} (hn : n ≤ 256) (v : Fin n) : finByte? n (UInt8.ofNat v.val) = some v := by
  have hv : (UInt8.ofNat v.val).toNat = v.val := by simp [UInt8.toNat_ofNat']; omega
  simp [finByte?, hv]

/-- Read one encoded `SlabShiftOp` from the front of `bs`. -/
def SlabShiftOp.read? : List UInt8 → Option (SlabShiftOp × List UInt8)
  | 0x80 :: r :: a :: k :: st :: l :: rest => do
    let r ← finByte? 64 r
    let a ← finByte? 64 a
    let k ← finByte? 7 k
    let st ← finByte? 64 st
    let l ← finByte? 64 l
    pure (.rsm r a ⟨k, st, l⟩, rest)
  | 0 :: 0 :: rest => some (.id, rest)
  | 1 :: s :: rest => some (.sll s, rest)
  | 2 :: s :: rest => some (.srl s, rest)
  | 3 :: s :: rest => some (.sar s, rest)
  | 4 :: s :: rest => some (.rotr32 s, rest)
  | 5 :: s :: rest => some (.rotr64 s, rest)
  | 6 :: s :: rest => some (.sll32 s, rest)
  | 7 :: s :: rest => some (.srl32 s, rest)
  | _ => none

theorem SlabShiftOp.read?_bytes (op : SlabShiftOp) (rest : List UInt8) :
    SlabShiftOp.read? (op.bytes ++ rest) = some (op, rest) := by
  cases op with
  | rsm r a m =>
    simp [SlabShiftOp.bytes, SlabShiftOp.read?, finByte?_ofNat]
  | _ => rfl

/-- `dsig_slab::word_ops::ShiftOp::pack`: the tag, then the amount from bit 8; `rsm` is
`0x80 | k`, then `rot` from bit 8, `ash` from bit 14, `start` from bit 20, `lenm1` from bit 26. -/
def SlabShiftOp.pack : SlabShiftOp → Nat
  | .id => 0
  | .sll s => 1 + 256 * s.toNat
  | .srl s => 2 + 256 * s.toNat
  | .sar s => 3 + 256 * s.toNat
  | .rotr32 s => 4 + 256 * s.toNat
  | .rotr64 s => 5 + 256 * s.toNat
  | .sll32 s => 6 + 256 * s.toNat
  | .srl32 s => 7 + 256 * s.toNat
  | .rsm r a m => 128 + m.k.val + 256 * r.val + 16384 * a.val + 1048576 * m.start.val +
      67108864 * m.lenm1.val

theorem SlabShiftOp.pack_rsm_lt (r a : Fin 64) (m : MaskCode) : (SlabShiftOp.rsm r a m).pack < 4294967296 := by
  obtain ⟨r, hr⟩ := r; obtain ⟨a, ha⟩ := a; obtain ⟨⟨k, hk⟩, ⟨st, hst⟩, ⟨l, hl⟩⟩ := m
  simp only [SlabShiftOp.pack]; omega

theorem SlabShiftOp.pack_rsm_tag (r a : Fin 64) (m : MaskCode) : (SlabShiftOp.rsm r a m).pack % 256 ≥ 128 := by
  obtain ⟨r, hr⟩ := r; obtain ⟨a, ha⟩ := a; obtain ⟨⟨k, hk⟩, ⟨st, hst⟩, ⟨l, hl⟩⟩ := m
  simp only [SlabShiftOp.pack]; omega

/-- Read a packed op back. -/
def SlabShiftOp.unpack? (n : Nat) : Option SlabShiftOp :=
  if n ≥ 4294967296 then none
  else if n % 256 ≥ 128 then
    if h : n % 256 - 128 < 7 then
      some (.rsm ⟨n / 256 % 64, Nat.mod_lt _ (by omega)⟩ ⟨n / 16384 % 64, Nat.mod_lt _ (by omega)⟩
        ⟨⟨n % 256 - 128, h⟩, ⟨n / 1048576 % 64, Nat.mod_lt _ (by omega)⟩,
          ⟨n / 67108864 % 64, Nat.mod_lt _ (by omega)⟩⟩)
    else none
  else if n / 65536 = 0 then
    (SlabShiftOp.read? [UInt8.ofNat (n % 256), UInt8.ofNat (n / 256)]).map (·.1)
  else none

theorem SlabShiftOp.unpack?_small (t : Nat) (ht : t < 128) (s : UInt8) :
    SlabShiftOp.unpack? (t + 256 * s.toNat) =
      (SlabShiftOp.read? [UInt8.ofNat t, s]).map (·.1) := by
  have hs := UInt8.toNat_lt s
  unfold SlabShiftOp.unpack?
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show (t + 256 * s.toNat) % 256 = t by omega, show (t + 256 * s.toNat) / 256 = s.toNat by omega,
    UInt8.ofNat_toNat]

theorem SlabShiftOp.unpack?_pack (op : SlabShiftOp) : SlabShiftOp.unpack? op.pack = some op := by
  cases op with
  | rsm r a m =>
    obtain ⟨r, hr⟩ := r; obtain ⟨a, ha⟩ := a; obtain ⟨⟨k, hk⟩, ⟨st, hst⟩, ⟨l, hl⟩⟩ := m
    unfold SlabShiftOp.unpack? SlabShiftOp.pack
    simp only
    rw [if_neg (by omega), if_pos (by omega), dif_pos (by omega)]
    have e1 : (128 + k + 256 * r + 16384 * a + 1048576 * st + 67108864 * l) / 256 % 64 = r := by omega
    have e2 : (128 + k + 256 * r + 16384 * a + 1048576 * st + 67108864 * l) / 16384 % 64 = a := by omega
    have e3 : (128 + k + 256 * r + 16384 * a + 1048576 * st + 67108864 * l) % 256 - 128 = k := by omega
    have e4 : (128 + k + 256 * r + 16384 * a + 1048576 * st + 67108864 * l) / 1048576 % 64 = st := by
      omega
    have e5 : (128 + k + 256 * r + 16384 * a + 1048576 * st + 67108864 * l) / 67108864 % 64 = l := by
      omega
    simp only [e1, e2, e3, e4, e5]
  | id => rfl
  | sll s => rw [SlabShiftOp.pack, SlabShiftOp.unpack?_small 1 (by omega)]; rfl
  | srl s => rw [SlabShiftOp.pack, SlabShiftOp.unpack?_small 2 (by omega)]; rfl
  | sar s => rw [SlabShiftOp.pack, SlabShiftOp.unpack?_small 3 (by omega)]; rfl
  | rotr32 s => rw [SlabShiftOp.pack, SlabShiftOp.unpack?_small 4 (by omega)]; rfl
  | rotr64 s => rw [SlabShiftOp.pack, SlabShiftOp.unpack?_small 5 (by omega)]; rfl
  | sll32 s => rw [SlabShiftOp.pack, SlabShiftOp.unpack?_small 6 (by omega)]; rfl
  | srl32 s => rw [SlabShiftOp.pack, SlabShiftOp.unpack?_small 7 (by omega)]; rfl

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
- for each `(wordIdx, op)` in `terms`: `wordIdx : u32` LE (`4` bytes), then `op.bytes`
  (`[tag, amt]`, or `[0x80, rot, ash, k, start, lenm1]` for `rsm`).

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
  lin.terms.foldl (fun acc (idx, op) => op.bytes.foldl ByteArray.push (pushU32LE acc idx)) buf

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
