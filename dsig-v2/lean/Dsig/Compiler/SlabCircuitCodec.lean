import Dsig.Compiler.SlabCircuit

/-!
# `Dsig.Compiler.SlabCircuitCodec` — `SLBC` v1/v2 decoder and exact binary roundtrip

`decodeSlabCircuitSlbc` parses the little-endian `SLBC` wire format written by
`encodeSlabCircuitSlbc`: v1 for a circuit without blocks, v2 (with a block section) otherwise. It
rejects a wrong magic or version, a v2 header declaring no blocks (that circuit is written as v1),
truncated input, trailing bytes, an unknown shift tag, a table kind outside `{0, 1}`, a block
reference tag outside `{0, 1}`, `addrBits > 32`, and `tupleWords = 0`. A public
table body is read only after the remaining input is known to hold all `2^addrBits * tupleWords`
words, so a header cannot make the decoder iterate over data that is not there.

`SlabCircuit.FitsU32` states what the format can represent: every count and index fits a `u32`,
and a public table is the rectangle its header declares.

`decodeSlabCircuitSlbc_encode`: for every `c` with `c.FitsU32`,
`decodeSlabCircuitSlbc (encodeSlabCircuitSlbc c) = some c`.
-/

namespace Dsig.Compiler.SlabCircuit

set_option autoImplicit false

/-! ## Representability in the wire format -/

def SlabLin.FitsU32 (lin : SlabLin) : Prop :=
  lin.terms.length < 2 ^ 32 ∧ ∀ t ∈ lin.terms, t.1 < 2 ^ 32

instance (lin : SlabLin) : Decidable lin.FitsU32 := by
  delta SlabLin.FitsU32; infer_instance

def SlabAndRow.FitsU32 (r : SlabAndRow) : Prop :=
  r.a.FitsU32 ∧ r.b.FitsU32 ∧ r.c.FitsU32

instance (r : SlabAndRow) : Decidable r.FitsU32 := by
  delta SlabAndRow.FitsU32; infer_instance

def SlabMul64Row.FitsU32 (r : SlabMul64Row) : Prop :=
  r.lhs.FitsU32 ∧ r.rhs.FitsU32 ∧ r.lo.FitsU32 ∧ r.hi.FitsU32

instance (r : SlabMul64Row) : Decidable r.FitsU32 := by
  delta SlabMul64Row.FitsU32; infer_instance

/-- A public table is exactly `2^addrBits` rows of `tupleWords` words; a witness slice offset fits a `u32`. -/
def ShoutTableSource.FitsU32 (addrBits tupleWords : Nat) : ShoutTableSource → Prop
  | .publicTable rows => rows.length = 2 ^ addrBits ∧ ∀ r ∈ rows, r.length = tupleWords
  | .witnessSlice off => off < 2 ^ 32

instance (addrBits tupleWords : Nat) :
    (s : ShoutTableSource) → Decidable (s.FitsU32 addrBits tupleWords)
  | .publicTable rows =>
    inferInstanceAs (Decidable (rows.length = 2 ^ addrBits ∧ ∀ r ∈ rows, r.length = tupleWords))
  | .witnessSlice off => inferInstanceAs (Decidable (off < 2 ^ 32))

def ShoutTableDecl.FitsU32 (t : ShoutTableDecl) : Prop :=
  t.addrBits ≤ 32 ∧ 0 < t.tupleWords ∧ t.tupleWords < 2 ^ 32 ∧
    t.source.FitsU32 t.addrBits t.tupleWords

instance (t : ShoutTableDecl) : Decidable t.FitsU32 := by
  delta ShoutTableDecl.FitsU32; infer_instance

def ShoutReadRow.FitsU32 (rd : ShoutReadRow) : Prop :=
  rd.tableId < 2 ^ 32 ∧ rd.vals.length < 2 ^ 32 ∧ rd.addr.FitsU32 ∧ ∀ v ∈ rd.vals, v.FitsU32

instance (rd : ShoutReadRow) : Decidable rd.FitsU32 := by
  delta ShoutReadRow.FitsU32; infer_instance

def BlockRef.FitsU32 : BlockRef → Prop
  | .affine off stride => off < 2 ^ 32 ∧ stride < 2 ^ 32
  | .index => True

instance : (ref : BlockRef) → Decidable ref.FitsU32
  | .affine off stride => inferInstanceAs (Decidable (off < 2 ^ 32 ∧ stride < 2 ^ 32))
  | .index => inferInstanceAs (Decidable True)

def UniformRowBlock.FitsU32 (b : UniformRowBlock) : Prop :=
  b.count < 2 ^ 32 ∧ b.idxBase < 2 ^ 32 ∧
  b.refs.length < 2 ^ 32 ∧ (∀ ref ∈ b.refs, ref.FitsU32) ∧
  b.templateAndRows.length < 2 ^ 32 ∧ (∀ r ∈ b.templateAndRows, r.FitsU32) ∧
  b.templateShoutReads.length < 2 ^ 32 ∧ (∀ rd ∈ b.templateShoutReads, rd.FitsU32)

instance (b : UniformRowBlock) : Decidable b.FitsU32 := by
  delta UniformRowBlock.FitsU32; infer_instance

/-- The circuits `SLBC` can carry: every count and index fits a `u32`, every table has
`addrBits ≤ 32` and `0 < tupleWords`, and every public table is the declared rectangle. -/
def SlabCircuit.FitsU32 (c : SlabCircuit) : Prop :=
  c.numWords < 2 ^ 32 ∧
  c.pubIoWords.length < 2 ^ 32 ∧ (∀ i ∈ c.pubIoWords, i < 2 ^ 32) ∧
  c.andRows.length < 2 ^ 32 ∧ (∀ r ∈ c.andRows, r.FitsU32) ∧
  c.mulRows.length < 2 ^ 32 ∧ (∀ r ∈ c.mulRows, r.FitsU32) ∧
  c.shoutTables.length < 2 ^ 32 ∧ (∀ t ∈ c.shoutTables, t.FitsU32) ∧
  c.shoutReads.length < 2 ^ 32 ∧ (∀ rd ∈ c.shoutReads, rd.FitsU32) ∧
  c.blocks.length < 2 ^ 32 ∧ (∀ b ∈ c.blocks, b.FitsU32)

instance (c : SlabCircuit) : Decidable c.FitsU32 := by
  delta SlabCircuit.FitsU32; infer_instance

/-! ## Byte-list parsers -/

namespace Slbc

/-- A parser consumes a prefix of the input and returns the value with the remaining bytes. -/
abbrev Parser (α : Type) := List UInt8 → Option (α × List UInt8)

def rdU8 : Parser UInt8
  | b :: r => some (b, r)
  | [] => none

def rdU32 : Parser Nat
  | b0 :: b1 :: b2 :: b3 :: r =>
    some (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat, r)
  | _ => none

def rdU64 : Parser (BitVec 64) := fun s =>
  (rdU32 s).bind fun (lo, s) =>
  (rdU32 s).bind fun (hi, s) =>
  some (BitVec.ofNat 64 (lo + 4294967296 * hi), s)

/-- Run `p` exactly `n` times. Stops at the first failure. -/
def rdMany {α : Type} (p : Parser α) : Nat → Parser (List α)
  | 0 => fun s => some ([], s)
  | n + 1 => fun s =>
    (p s).bind fun (a, s) =>
    (rdMany p n s).bind fun (as, s) =>
    some (a :: as, s)

def rdTerm : Parser (Nat × SlabShiftOp) := fun s =>
  (rdU32 s).bind fun (idx, s) =>
    (SlabShiftOp.read? s).bind fun (op, s) => some ((idx, op), s)

def rdLin : Parser SlabLin := fun s =>
  (rdU64 s).bind fun (c, s) =>
  (rdU32 s).bind fun (n, s) =>
  (rdMany rdTerm n s).bind fun (ts, s) =>
  some (⟨c, ts⟩, s)

def rdAndRow : Parser SlabAndRow := fun s =>
  (rdLin s).bind fun (a, s) =>
  (rdLin s).bind fun (b, s) =>
  (rdLin s).bind fun (c, s) =>
  some (⟨a, b, c⟩, s)

def rdMulRow : Parser SlabMul64Row := fun s =>
  (rdLin s).bind fun (lhs, s) =>
  (rdLin s).bind fun (rhs, s) =>
  (rdLin s).bind fun (lo, s) =>
  (rdLin s).bind fun (hi, s) =>
  some (⟨lhs, rhs, lo, hi⟩, s)

/-- Table header admitted by the decoder. -/
def tableHdrOk (addrBits tupleWords : Nat) : Prop := addrBits ≤ 32 ∧ 0 < tupleWords

instance (a b : Nat) : Decidable (tableHdrOk a b) :=
  inferInstanceAs (Decidable (a ≤ 32 ∧ 0 < b))

/-- The input still holds at least `n` bytes. -/
def hasBytes (n : Nat) (s : List UInt8) : Prop := n ≤ s.length

instance (n : Nat) (s : List UInt8) : Decidable (hasBytes n s) :=
  inferInstanceAs (Decidable (n ≤ s.length))

def rdTable : Parser ShoutTableDecl := fun s =>
  (rdU32 s).bind fun (ab, s) =>
  (rdU32 s).bind fun (tw, s) =>
  (rdU8 s).bind fun (kind, s) =>
  if tableHdrOk ab tw then
    if kind = 0 then
      if hasBytes (2 ^ ab * tw * 8) s then
        (rdMany (rdMany rdU64 tw) (2 ^ ab) s).bind fun (rows, s) =>
        some (⟨ab, tw, .publicTable rows⟩, s)
      else none
    else if kind = 1 then
      (rdU32 s).bind fun (off, s) => some (⟨ab, tw, .witnessSlice off⟩, s)
    else none
  else none

def rdRead : Parser ShoutReadRow := fun s =>
  (rdU32 s).bind fun (tid, s) =>
  (rdU32 s).bind fun (n, s) =>
  (rdLin s).bind fun (addr, s) =>
  (rdMany rdLin n s).bind fun (vals, s) =>
  some (⟨tid, addr, vals⟩, s)

def rdBlockRef : Parser BlockRef := fun s =>
  (rdU8 s).bind fun (tag, s) =>
  if tag = 0 then
    (rdU32 s).bind fun (off, s) =>
    (rdU32 s).bind fun (stride, s) =>
    some (.affine off stride, s)
  else if tag = 1 then some (.index, s)
  else none

def rdBlock : Parser UniformRowBlock := fun s =>
  (rdU32 s).bind fun (count, s) =>
  (rdU32 s).bind fun (idxBase, s) =>
  (rdU32 s).bind fun (nRef, s) =>
  (rdU32 s).bind fun (nAnd, s) =>
  (rdU32 s).bind fun (nRd, s) =>
  (rdMany rdBlockRef nRef s).bind fun (refs, s) =>
  (rdMany rdAndRow nAnd s).bind fun (ands, s) =>
  (rdMany rdRead nRd s).bind fun (rds, s) =>
  some (⟨count, idxBase, refs, ands, rds⟩, s)

/-- The v2 block count: read from the header in v2, `0` in v1. -/
def rdBlockCount (ver : Nat) : Parser Nat := fun s =>
  if ver = 2 then rdU32 s else some (0, s)

/-- Header and all body sections. Magic `"SLBC"` read as a little-endian `u32` is `1128418387`. -/
def rdCircuit : Parser SlabCircuit := fun s =>
  (rdU32 s).bind fun (magic, s) =>
  (rdU32 s).bind fun (ver, s) =>
  if magic = 1128418387 ∧ (ver = 1 ∨ ver = 2) then
    (rdU32 s).bind fun (numWords, s) =>
    (rdU32 s).bind fun (nPub, s) =>
    (rdU32 s).bind fun (nAnd, s) =>
    (rdU32 s).bind fun (nMul, s) =>
    (rdU32 s).bind fun (nTab, s) =>
    (rdU32 s).bind fun (nRd, s) =>
    (rdBlockCount ver s).bind fun (nBlk, s) =>
    if ver = 2 ∧ nBlk = 0 then none else
    (rdMany rdU32 nPub s).bind fun (pub, s) =>
    (rdMany rdAndRow nAnd s).bind fun (ands, s) =>
    (rdMany rdMulRow nMul s).bind fun (muls, s) =>
    (rdMany rdTable nTab s).bind fun (tabs, s) =>
    (rdMany rdRead nRd s).bind fun (rds, s) =>
    (rdMany rdBlock nBlk s).bind fun (blks, s) =>
    some (⟨numWords, pub, ands, muls, tabs, rds, blks⟩, s)
  else none

/-! ## Byte-list form of the encoder -/

def toL (b : ByteArray) : List UInt8 := b.data.toList

def u32Bytes (v : Nat) : List UInt8 :=
  [UInt8.ofNat (v % 256), UInt8.ofNat ((v / 256) % 256), UInt8.ofNat ((v / 65536) % 256),
   UInt8.ofNat ((v / 16777216) % 256)]

def u64Bytes (w : BitVec 64) : List UInt8 :=
  u32Bytes (w.toNat % 4294967296) ++ u32Bytes (w.toNat / 4294967296)

def termBytes (t : Nat × SlabShiftOp) : List UInt8 :=
  u32Bytes t.1 ++ t.2.bytes

def linBytes (lin : SlabLin) : List UInt8 :=
  u64Bytes lin.constWord ++ u32Bytes lin.terms.length ++ lin.terms.flatMap termBytes

def andRowBytes (r : SlabAndRow) : List UInt8 :=
  linBytes r.a ++ linBytes r.b ++ linBytes r.c

def mulRowBytes (r : SlabMul64Row) : List UInt8 :=
  linBytes r.lhs ++ linBytes r.rhs ++ linBytes r.lo ++ linBytes r.hi

def rowBytes (row : List (BitVec 64)) : List UInt8 := row.flatMap u64Bytes

def tableBytes (t : ShoutTableDecl) : List UInt8 :=
  u32Bytes t.addrBits ++ u32Bytes t.tupleWords ++
    match t.source with
    | .publicTable rows => 0 :: rows.flatMap rowBytes
    | .witnessSlice off => 1 :: u32Bytes off

def readBytes (rd : ShoutReadRow) : List UInt8 :=
  u32Bytes rd.tableId ++ u32Bytes rd.vals.length ++ linBytes rd.addr ++ rd.vals.flatMap linBytes

def blockRefBytes : BlockRef → List UInt8
  | .affine off stride => 0 :: (u32Bytes off ++ u32Bytes stride)
  | .index => [1]

def blockBytes (b : UniformRowBlock) : List UInt8 :=
  u32Bytes b.count ++ u32Bytes b.idxBase ++ u32Bytes b.refs.length ++
  u32Bytes b.templateAndRows.length ++ u32Bytes b.templateShoutReads.length ++
  b.refs.flatMap blockRefBytes ++ b.templateAndRows.flatMap andRowBytes ++
  b.templateShoutReads.flatMap readBytes

def specBytes (c : SlabCircuit) : List UInt8 :=
  u32Bytes 1128418387 ++ u32Bytes (if c.blocks.isEmpty then 1 else 2) ++ u32Bytes c.numWords ++
  u32Bytes c.pubIoWords.length ++
  u32Bytes c.andRows.length ++ u32Bytes c.mulRows.length ++ u32Bytes c.shoutTables.length ++
  u32Bytes c.shoutReads.length ++ (if c.blocks.isEmpty then [] else u32Bytes c.blocks.length) ++
  c.pubIoWords.flatMap u32Bytes ++
  c.andRows.flatMap andRowBytes ++ c.mulRows.flatMap mulRowBytes ++
  c.shoutTables.flatMap tableBytes ++ c.shoutReads.flatMap readBytes ++
  c.blocks.flatMap blockBytes

theorem toL_push (b : ByteArray) (x : UInt8) : toL (b.push x) = toL b ++ [x] := by
  cases b
  simp [toL, ByteArray.push]

theorem toL_pushU32 (buf : ByteArray) (v : Nat) :
    toL (pushU32LE buf v) = toL buf ++ u32Bytes v := by
  simp [pushU32LE, toL_push, u32Bytes]

theorem toL_pushU64 (buf : ByteArray) (w : BitVec 64) :
    toL (pushU64LE buf w) = toL buf ++ u64Bytes w := by
  simp [pushU64LE, toL_pushU32, u64Bytes]

theorem toL_foldl {α : Type} {f : ByteArray → α → ByteArray} (g : α → List UInt8)
    (hf : ∀ acc a, toL (f acc a) = toL acc ++ g a) (l : List α) (buf : ByteArray) :
    toL (l.foldl f buf) = toL buf ++ l.flatMap g := by
  induction l generalizing buf with
  | nil => simp
  | cons a l ih => simp [List.foldl_cons, ih, hf, List.flatMap_cons, List.append_assoc]

theorem toL_encodeSlabLin (buf : ByteArray) (lin : SlabLin) :
    toL (encodeSlabLin buf lin) = toL buf ++ linBytes lin := by
  unfold encodeSlabLin
  dsimp only
  rw [toL_foldl termBytes]
  · simp [linBytes, toL_pushU64, toL_pushU32, List.append_assoc]
  · intro acc t
    rcases t with ⟨idx, op⟩
    simp only [termBytes, toL_pushU32, List.append_assoc]
    rw [toL_foldl (fun b => [b]) (fun acc b => toL_push acc b)]
    simp [toL_pushU32]

theorem toL_magic : toL (ByteArray.mk #[0x53, 0x4C, 0x42, 0x43]) = u32Bytes 1128418387 := by
  decide

theorem toL_encodeAndRow (acc : ByteArray) (r : SlabAndRow) :
    toL (encodeAndRow acc r) = toL acc ++ andRowBytes r := by
  simp [encodeAndRow, andRowBytes, toL_encodeSlabLin, List.append_assoc]

theorem toL_encodeMulRow (acc : ByteArray) (r : SlabMul64Row) :
    toL (encodeMulRow acc r) = toL acc ++ mulRowBytes r := by
  simp [encodeMulRow, mulRowBytes, toL_encodeSlabLin, List.append_assoc]

theorem toL_encodeTable (acc : ByteArray) (t : ShoutTableDecl) :
    toL (encodeTable acc t) = toL acc ++ tableBytes t := by
  rcases t with ⟨ab, tw, src⟩
  cases src with
  | publicTable rows =>
    simp only [encodeTable]
    rw [toL_foldl rowBytes (fun a2 row => toL_foldl u64Bytes toL_pushU64 row a2)]
    simp [tableBytes, toL_push, toL_pushU32, List.append_assoc]
  | witnessSlice off =>
    simp [encodeTable, tableBytes, toL_push, toL_pushU32, List.append_assoc]

theorem toL_encodeRead (acc : ByteArray) (rd : ShoutReadRow) :
    toL (encodeRead acc rd) = toL acc ++ readBytes rd := by
  simp [encodeRead, readBytes, toL_encodeSlabLin, toL_pushU32,
    toL_foldl linBytes (fun a v => toL_encodeSlabLin a v), List.append_assoc]

theorem toL_encodeBlockRef (acc : ByteArray) (ref : BlockRef) :
    toL (encodeBlockRef acc ref) = toL acc ++ blockRefBytes ref := by
  cases ref <;> simp [encodeBlockRef, blockRefBytes, toL_push, toL_pushU32, List.append_assoc]

theorem toL_encodeBlock (acc : ByteArray) (b : UniformRowBlock) :
    toL (encodeBlock acc b) = toL acc ++ blockBytes b := by
  simp [encodeBlock, blockBytes, toL_pushU32, toL_foldl blockRefBytes toL_encodeBlockRef,
    toL_foldl andRowBytes toL_encodeAndRow, toL_foldl readBytes toL_encodeRead, List.append_assoc]

theorem toL_encode (c : SlabCircuit) : toL (encodeSlabCircuitSlbc c) = specBytes c := by
  unfold encodeSlabCircuitSlbc specBytes
  cases h : c.blocks.isEmpty <;>
    simp [toL_pushU32, toL_magic, toL_foldl u32Bytes toL_pushU32,
      toL_foldl andRowBytes toL_encodeAndRow, toL_foldl mulRowBytes toL_encodeMulRow,
      toL_foldl tableBytes toL_encodeTable, toL_foldl readBytes toL_encodeRead,
      toL_foldl blockBytes toL_encodeBlock, List.append_assoc]

/-! ## Each parser inverts its encoder piece -/

theorem rdU32_enc (v : Nat) (rest : List UInt8) (h : v < 2 ^ 32) :
    rdU32 (u32Bytes v ++ rest) = some (v, rest) := by
  have e : ∀ n : Nat, (UInt8.ofNat n).toNat = n % 256 := by
    intro n
    first | rfl | simp
  simp only [u32Bytes, List.cons_append, List.nil_append, rdU32, e, Option.some.injEq,
    Prod.mk.injEq, and_true]
  omega

theorem rdU64_enc (w : BitVec 64) (rest : List UInt8) :
    rdU64 (u64Bytes w ++ rest) = some (w, rest) := by
  have hw := w.isLt
  have h1 : w.toNat % 4294967296 < 2 ^ 32 := by omega
  have h2 : w.toNat / 4294967296 < 2 ^ 32 := by omega
  have hv : BitVec.ofNat 64 (w.toNat % 4294967296 + 4294967296 * (w.toNat / 4294967296)) = w := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    omega
  simp [rdU64, u64Bytes, List.append_assoc, rdU32_enc _ _ h1, rdU32_enc _ _ h2, hv]

theorem rdMany_enc {α : Type} (p : Parser α) (g : α → List UInt8) (l : List α)
    (h : ∀ a ∈ l, ∀ rest, p (g a ++ rest) = some (a, rest)) :
    ∀ rest, rdMany p l.length (l.flatMap g ++ rest) = some (l, rest) := by
  induction l with
  | nil => intro rest; simp [rdMany]
  | cons a l ih =>
    intro rest
    have ha := h a (by simp)
    have ih' := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp [rdMany, List.flatMap_cons, List.append_assoc, ha, ih']

theorem rdTerm_enc (t : Nat × SlabShiftOp) (h : t.1 < 2 ^ 32) (rest : List UInt8) :
    rdTerm (termBytes t ++ rest) = some (t, rest) := by
  rcases t with ⟨idx, op⟩
  have h' : idx < 2 ^ 32 := h
  simp [rdTerm, termBytes, List.append_assoc, rdU32_enc _ _ h', SlabShiftOp.read?_bytes]

theorem rdLin_enc (lin : SlabLin) (h : lin.FitsU32) (rest : List UInt8) :
    rdLin (linBytes lin ++ rest) = some (lin, rest) := by
  rcases lin with ⟨c, ts⟩
  have h1 : ts.length < 2 ^ 32 := h.1
  have h2 : ∀ t ∈ ts, t.1 < 2 ^ 32 := h.2
  have hT := rdMany_enc rdTerm termBytes ts (fun t ht rest => rdTerm_enc t (h2 t ht) rest)
  simp [rdLin, linBytes, List.append_assoc, rdU64_enc, rdU32_enc _ _ h1, hT]

theorem rdAndRow_enc (r : SlabAndRow) (h : r.FitsU32) (rest : List UInt8) :
    rdAndRow (andRowBytes r ++ rest) = some (r, rest) := by
  rcases r with ⟨a, b, c⟩
  have ha : a.FitsU32 := h.1
  have hb : b.FitsU32 := h.2.1
  have hc : c.FitsU32 := h.2.2
  simp [rdAndRow, andRowBytes, List.append_assoc, rdLin_enc _ ha, rdLin_enc _ hb,
    rdLin_enc _ hc]

theorem rdMulRow_enc (r : SlabMul64Row) (h : r.FitsU32) (rest : List UInt8) :
    rdMulRow (mulRowBytes r ++ rest) = some (r, rest) := by
  rcases r with ⟨a, b, lo, hi⟩
  have ha : a.FitsU32 := h.1
  have hb : b.FitsU32 := h.2.1
  have hlo : lo.FitsU32 := h.2.2.1
  have hhi : hi.FitsU32 := h.2.2.2
  simp [rdMulRow, mulRowBytes, List.append_assoc, rdLin_enc _ ha, rdLin_enc _ hb,
    rdLin_enc _ hlo, rdLin_enc _ hhi]

theorem u64Bytes_length (w : BitVec 64) : (u64Bytes w).length = 8 := by
  simp [u64Bytes, u32Bytes]

theorem rowBytes_length (row : List (BitVec 64)) : (rowBytes row).length = row.length * 8 := by
  unfold rowBytes
  induction row with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, ih, u64Bytes_length, List.length_cons]
    omega

theorem rowsBytes_length (rows : List (List (BitVec 64))) (tw : Nat)
    (h : ∀ r ∈ rows, r.length = tw) :
    (rows.flatMap rowBytes).length = rows.length * tw * 8 := by
  induction rows with
  | nil => simp
  | cons a l ih =>
    have ha : a.length = tw := h a (by simp)
    have ih' := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    simp only [List.flatMap_cons, List.length_append, rowBytes_length, ih', ha,
      List.length_cons]
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega

theorem rdTable_enc (t : ShoutTableDecl) (h : t.FitsU32) (rest : List UInt8) :
    rdTable (tableBytes t ++ rest) = some (t, rest) := by
  rcases t with ⟨ab, tw, src⟩
  have hab : ab ≤ 32 := h.1
  have htw0 : 0 < tw := h.2.1
  have htw : tw < 2 ^ 32 := h.2.2.1
  have hab32 : ab < 2 ^ 32 := by omega
  have hok : tableHdrOk ab tw := ⟨hab, htw0⟩
  cases src with
  | publicTable rows =>
    have hsrc : rows.length = 2 ^ ab ∧ ∀ r ∈ rows, r.length = tw := h.2.2.2
    obtain ⟨hlen, hrow⟩ := hsrc
    have hR := rdMany_enc (rdMany rdU64 tw) rowBytes rows (fun row hr rest => by
      have := rdMany_enc rdU64 u64Bytes row (fun w _ rest => rdU64_enc w rest) rest
      rwa [hrow row hr] at this)
    rw [hlen] at hR
    have hB : hasBytes (2 ^ ab * tw * 8) (rows.flatMap rowBytes ++ rest) := by
      unfold hasBytes
      rw [List.length_append, rowsBytes_length rows tw hrow, hlen]
      omega
    simp [rdTable, tableBytes, List.append_assoc, rdU32_enc _ _ hab32, rdU32_enc _ _ htw, rdU8,
      hok, hB, hR]
  | witnessSlice off =>
    have hoff : off < 2 ^ 32 := h.2.2.2
    have h10 : ¬ ((1 : UInt8) = 0) := by decide
    simp [rdTable, tableBytes, List.append_assoc, rdU32_enc _ _ hab32, rdU32_enc _ _ htw, rdU8,
      hok, h10, rdU32_enc _ _ hoff]

theorem rdRead_enc (rd : ShoutReadRow) (h : rd.FitsU32) (rest : List UInt8) :
    rdRead (readBytes rd ++ rest) = some (rd, rest) := by
  rcases rd with ⟨tid, addr, vals⟩
  have h1 : tid < 2 ^ 32 := h.1
  have h2 : vals.length < 2 ^ 32 := h.2.1
  have h3 : addr.FitsU32 := h.2.2.1
  have h4 : ∀ v ∈ vals, v.FitsU32 := h.2.2.2
  have hV := rdMany_enc rdLin linBytes vals (fun v hv rest => rdLin_enc v (h4 v hv) rest)
  simp [rdRead, readBytes, List.append_assoc, rdU32_enc _ _ h1, rdU32_enc _ _ h2,
    rdLin_enc _ h3, hV]

theorem rdBlockRef_enc (ref : BlockRef) (h : ref.FitsU32) (rest : List UInt8) :
    rdBlockRef (blockRefBytes ref ++ rest) = some (ref, rest) := by
  cases ref with
  | affine off stride =>
    have h1 : off < 2 ^ 32 := h.1
    have h2 : stride < 2 ^ 32 := h.2
    simp [rdBlockRef, blockRefBytes, rdU8, List.append_assoc, rdU32_enc _ _ h1, rdU32_enc _ _ h2]
  | index =>
    have h10 : ¬ ((1 : UInt8) = 0) := by decide
    simp [rdBlockRef, blockRefBytes, rdU8, h10]

theorem rdBlock_enc (b : UniformRowBlock) (h : b.FitsU32) (rest : List UInt8) :
    rdBlock (blockBytes b ++ rest) = some (b, rest) := by
  rcases b with ⟨count, idxBase, refs, ands, rds⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hR := rdMany_enc rdBlockRef blockRefBytes refs (fun r hr rest => rdBlockRef_enc r (h4 r hr) rest)
  have hA := rdMany_enc rdAndRow andRowBytes ands (fun r hr rest => rdAndRow_enc r (h6 r hr) rest)
  have hD := rdMany_enc rdRead readBytes rds (fun rd hrd rest => rdRead_enc rd (h8 rd hrd) rest)
  simp [rdBlock, blockBytes, List.append_assoc, rdU32_enc _ _ h1, rdU32_enc _ _ h2,
    rdU32_enc _ _ h3, rdU32_enc _ _ h5, rdU32_enc _ _ h7, hR, hA, hD]

theorem rdCircuit_enc (c : SlabCircuit) (h : c.FitsU32) :
    rdCircuit (specBytes c) = some (c, []) := by
  rcases c with ⟨nw, pub, ands, muls, tabs, rds, blks⟩
  have h1 : nw < 2 ^ 32 := h.1
  have h2 : pub.length < 2 ^ 32 := h.2.1
  have h3 : ∀ i ∈ pub, i < 2 ^ 32 := h.2.2.1
  have h4 : ands.length < 2 ^ 32 := h.2.2.2.1
  have h5 : ∀ r ∈ ands, r.FitsU32 := h.2.2.2.2.1
  have h6 : muls.length < 2 ^ 32 := h.2.2.2.2.2.1
  have h7 : ∀ r ∈ muls, r.FitsU32 := h.2.2.2.2.2.2.1
  have h8 : tabs.length < 2 ^ 32 := h.2.2.2.2.2.2.2.1
  have h9 : ∀ t ∈ tabs, t.FitsU32 := h.2.2.2.2.2.2.2.2.1
  have h10 : rds.length < 2 ^ 32 := h.2.2.2.2.2.2.2.2.2.1
  have h11 : ∀ rd ∈ rds, rd.FitsU32 := h.2.2.2.2.2.2.2.2.2.2.1
  have h12 : blks.length < 2 ^ 32 := h.2.2.2.2.2.2.2.2.2.2.2.1
  have h13 : ∀ b ∈ blks, b.FitsU32 := h.2.2.2.2.2.2.2.2.2.2.2.2
  have hPub := rdMany_enc rdU32 u32Bytes pub (fun i hi rest => rdU32_enc i rest (h3 i hi))
  have hAnd := rdMany_enc rdAndRow andRowBytes ands (fun r hr rest => rdAndRow_enc r (h5 r hr) rest)
  have hMul := rdMany_enc rdMulRow mulRowBytes muls (fun r hr rest => rdMulRow_enc r (h7 r hr) rest)
  have hTab := rdMany_enc rdTable tableBytes tabs (fun t ht rest => rdTable_enc t (h9 t ht) rest)
  have hRd := rdMany_enc rdRead readBytes rds (fun rd hrd rest => rdRead_enc rd (h11 rd hrd) rest)
  have hRd0 : rdMany rdRead rds.length (rds.flatMap readBytes) = some (rds, []) := by
    have := hRd []
    rwa [List.append_nil] at this
  have hBlk : rdMany rdBlock blks.length (blks.flatMap blockBytes) = some (blks, []) := by
    have := rdMany_enc rdBlock blockBytes blks (fun b hb rest => rdBlock_enc b (h13 b hb) rest) []
    rwa [List.append_nil] at this
  have hm : (1128418387 : Nat) < 2 ^ 32 := by decide
  cases blks with
  | nil =>
    have hv : (1 : Nat) < 2 ^ 32 := by decide
    simp [rdCircuit, specBytes, rdBlockCount, List.append_assoc, rdU32_enc _ _ hm, rdU32_enc _ _ hv,
      rdU32_enc _ _ h1, rdU32_enc _ _ h2, rdU32_enc _ _ h4, rdU32_enc _ _ h6, rdU32_enc _ _ h8,
      rdU32_enc _ _ h10, hPub, hAnd, hMul, hTab, hRd0, rdMany]
  | cons b bs =>
    have hv : (2 : Nat) < 2 ^ 32 := by decide
    have h12' : bs.length + 1 < 2 ^ 32 := h12
    have hBlk' : rdMany rdBlock (bs.length + 1) (blockBytes b ++ bs.flatMap blockBytes) =
        some (b :: bs, []) := hBlk
    simp [rdCircuit, specBytes, rdBlockCount, List.append_assoc, rdU32_enc _ _ hm, rdU32_enc _ _ hv,
      rdU32_enc _ _ h1, rdU32_enc _ _ h2, rdU32_enc _ _ h4, rdU32_enc _ _ h6, rdU32_enc _ _ h8,
      rdU32_enc _ _ h10, rdU32_enc _ _ h12', hPub, hAnd, hMul, hTab, hRd, hBlk']

end Slbc

/-! ## Decoder and roundtrip -/

/-- Decode an `SLBC` v1 or v2 byte string. Trailing bytes are an error. -/
def decodeSlabCircuitSlbc (bytes : ByteArray) : Option SlabCircuit :=
  match Slbc.rdCircuit (Slbc.toL bytes) with
  | some (c, []) => some c
  | _ => none

theorem decodeSlabCircuitSlbc_encode (c : SlabCircuit) (h : c.FitsU32) :
    decodeSlabCircuitSlbc (encodeSlabCircuitSlbc c) = some c := by
  simp only [decodeSlabCircuitSlbc, Slbc.toL_encode, Slbc.rdCircuit_enc c h]

/-! ## What a successful read guarantees

Keep the unread suffix in the induction. In particular a nested SLBC has exactly the
length charged to it by the outer SLCL reader, even for variable-width shift codes. -/

namespace Slbc

theorem rdU32_sound {s r : List UInt8} {n : Nat} (h : rdU32 s = some (n, r)) :
    n < 2 ^ 32 ∧ s = u32Bytes n ++ r := by
  unfold rdU32 at h
  split at h
  · rename_i a b c d t
    cases Option.some.inj h
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    have hc := c.toNat_lt
    have hd := d.toNat_lt
    refine ⟨by omega, ?_⟩
    simp only [u32Bytes, List.cons_append, List.nil_append, List.cons.injEq,
      ← UInt8.toNat_inj, UInt8.toNat_ofNat']
    exact ⟨by omega, by omega, by omega, by omega, trivial⟩
  · cases h

private theorem rdU64_sound {s r : List UInt8} {w : BitVec 64} (h : rdU64 s = some (w, r)) :
    s = u64Bytes w ++ r := by
  unfold rdU64 at h
  obtain ⟨⟨lo, t⟩, hl, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨hi, u⟩, hh, h⟩ := Option.bind_eq_some_iff.1 h
  cases Option.some.inj h
  obtain ⟨bl, rfl⟩ := rdU32_sound hl
  obtain ⟨bh, rfl⟩ := rdU32_sound hh
  simp only [u64Bytes, BitVec.toNat_ofNat, List.append_assoc]
  rw [Nat.mod_eq_of_lt (show lo + 4294967296 * hi < 2 ^ 64 by omega),
    show (lo + 4294967296 * hi) % 4294967296 = lo by omega,
    show (lo + 4294967296 * hi) / 4294967296 = hi by omega]

/-- An exact count and a pointwise invariant for every repeated section. -/
theorem rdMany_sound {α : Type} {p : Parser α} {g : α → List UInt8} {P : α → Prop}
    (hp : ∀ {s r x}, p s = some (x, r) → P x ∧ s = g x ++ r)
    {n : Nat} {s r : List UInt8} {xs : List α} (h : rdMany p n s = some (xs, r)) :
    xs.length = n ∧ (∀ x ∈ xs, P x) ∧ s = xs.flatMap g ++ r := by
  induction n generalizing s xs with
  | zero =>
    rw [rdMany] at h
    cases Option.some.inj h
    simp
  | succ n ih =>
    rw [rdMany] at h
    obtain ⟨⟨x, t⟩, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨ys, u⟩, hy, h⟩ := Option.bind_eq_some_iff.1 h
    cases Option.some.inj h
    obtain ⟨px, rfl⟩ := hp hx
    obtain ⟨len, py, rfl⟩ := ih hy
    simp only [List.length_cons, len, List.forall_mem_cons, List.flatMap_cons, List.append_assoc]
    exact ⟨trivial, ⟨px, py⟩, trivial⟩

private theorem finByte_sound {n : Nat} {b : UInt8} {x : Fin n} (h : finByte? n b = some x) :
    UInt8.ofNat x.val = b := by
  unfold finByte? at h
  split at h
  · cases Option.some.inj h
    exact UInt8.ofNat_toNat
  · cases h

private theorem shift_sound {s r : List UInt8} {op : SlabShiftOp}
    (h : SlabShiftOp.read? s = some (op, r)) : s = op.bytes ++ r := by
  unfold SlabShiftOp.read? at h
  split at h
  · obtain ⟨rot, hr, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ash, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨st, hs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.1 h
    cases Option.some.inj h
    simp only [SlabShiftOp.bytes, finByte_sound hr, finByte_sound ha, finByte_sound hk,
      finByte_sound hs, finByte_sound hl, List.cons_append, List.nil_append]
  all_goals cases h <;> rfl

theorem rdTerm_sound {s r : List UInt8} {x : Nat × SlabShiftOp} (h : rdTerm s = some (x, r)) :
    x.1 < 2 ^ 32 ∧ s = termBytes x ++ r := by
  unfold rdTerm at h
  obtain ⟨⟨i, t⟩, hi, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨op, u⟩, ho, h⟩ := Option.bind_eq_some_iff.1 h
  cases Option.some.inj h
  obtain ⟨bi, rfl⟩ := rdU32_sound hi
  exact ⟨bi, by simp only [termBytes, shift_sound ho, List.append_assoc]⟩

theorem rdLin_sound {s r : List UInt8} {x : SlabLin} (h : rdLin s = some (x, r)) :
    x.FitsU32 ∧ s = linBytes x ++ r := by
  unfold rdLin at h
  obtain ⟨⟨c, t⟩, hc, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨n, u⟩, hn, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨ts, v⟩, ht, h⟩ := Option.bind_eq_some_iff.1 h
  cases Option.some.inj h
  obtain rfl := rdU64_sound hc
  obtain ⟨bn, rfl⟩ := rdU32_sound hn
  obtain ⟨rfl, bt, rfl⟩ := rdMany_sound (P := fun x : Nat × SlabShiftOp => x.1 < 2 ^ 32) rdTerm_sound ht
  exact ⟨⟨bn, bt⟩, by simp only [linBytes, List.append_assoc]⟩

theorem rdAndRow_sound {s r : List UInt8} {x : SlabAndRow} (h : rdAndRow s = some (x, r)) :
    x.FitsU32 ∧ s = andRowBytes x ++ r := by
  unfold rdAndRow at h
  obtain ⟨⟨a, t⟩, ha, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨b, u⟩, hb, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨c, v⟩, hc, h⟩ := Option.bind_eq_some_iff.1 h
  cases Option.some.inj h
  obtain ⟨ba, rfl⟩ := rdLin_sound ha
  obtain ⟨bb, rfl⟩ := rdLin_sound hb
  obtain ⟨bc, rfl⟩ := rdLin_sound hc
  exact ⟨⟨ba, bb, bc⟩, by simp only [andRowBytes, List.append_assoc]⟩

theorem rdMulRow_sound {s r : List UInt8} {x : SlabMul64Row} (h : rdMulRow s = some (x, r)) :
    x.FitsU32 ∧ s = mulRowBytes x ++ r := by
  unfold rdMulRow at h
  obtain ⟨⟨a, t⟩, ha, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨b, u⟩, hb, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨lo, v⟩, hl, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨hi, z⟩, hh, h⟩ := Option.bind_eq_some_iff.1 h
  cases Option.some.inj h
  obtain ⟨ba, rfl⟩ := rdLin_sound ha
  obtain ⟨bb, rfl⟩ := rdLin_sound hb
  obtain ⟨bl, rfl⟩ := rdLin_sound hl
  obtain ⟨bh, rfl⟩ := rdLin_sound hh
  exact ⟨⟨ba, bb, bl, bh⟩, by simp only [mulRowBytes, List.append_assoc]⟩

private theorem rdU8_sound {s r : List UInt8} {b : UInt8} (h : rdU8 s = some (b, r)) :
    s = b :: r := by
  cases s with
  | nil => cases h
  | cons a t => cases Option.some.inj h; rfl

private theorem rdRow_sound {n : Nat} {s r : List UInt8} {x : List (BitVec 64)}
    (h : rdMany rdU64 n s = some (x, r)) : x.length = n ∧ s = rowBytes x ++ r := by
  obtain ⟨len, -, e⟩ := rdMany_sound (P := fun _ => True) (g := u64Bytes)
    (fun h => ⟨trivial, rdU64_sound h⟩) h
  exact ⟨len, e⟩

theorem rdTable_sound {s r : List UInt8} {x : ShoutTableDecl} (h : rdTable s = some (x, r)) :
    x.FitsU32 ∧ s = tableBytes x ++ r := by
  unfold rdTable at h
  obtain ⟨⟨ab, t⟩, ha, rest1⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨tw, u⟩, hw, rest2⟩ := Option.bind_eq_some_iff.1 rest1
  obtain ⟨⟨tag, v⟩, ht, rest3⟩ := Option.bind_eq_some_iff.1 rest2
  obtain ⟨-, rfl⟩ := rdU32_sound ha
  obtain ⟨bw, rfl⟩ := rdU32_sound hw
  obtain rfl := rdU8_sound ht
  dsimp only at rest3
  split at rest3
  case isFalse => cases rest3
  rename_i hdr
  split at rest3
  · rename_i htag
    subst tag
    split at rest3
    case isFalse => cases rest3
    obtain ⟨⟨rows, z⟩, hr, rest4⟩ := Option.bind_eq_some_iff.1 rest3
    cases Option.some.inj rest4
    obtain ⟨len, rowsOk, rfl⟩ :=
      rdMany_sound (P := fun row : List (BitVec 64) => row.length = tw) (rdRow_sound (n := tw)) hr
    exact ⟨⟨hdr.1, hdr.2, bw, len, rowsOk⟩, by simp [tableBytes, List.append_assoc]⟩
  · split at rest3
    case isFalse => cases rest3
    rename_i htag
    subst tag
    obtain ⟨⟨off, z⟩, ho, rest5⟩ := Option.bind_eq_some_iff.1 rest3
    cases Option.some.inj rest5
    obtain ⟨bo, rfl⟩ := rdU32_sound ho
    exact ⟨⟨hdr.1, hdr.2, bw, bo⟩, by simp [tableBytes, List.append_assoc]⟩

theorem rdRead_sound {s r : List UInt8} {x : ShoutReadRow} (h : rdRead s = some (x, r)) :
    x.FitsU32 ∧ s = readBytes x ++ r := by
  unfold rdRead at h
  obtain ⟨⟨tid, t⟩, ht, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨n, u⟩, hn, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨a, v⟩, ha, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨vals, z⟩, hv, h⟩ := Option.bind_eq_some_iff.1 h
  cases Option.some.inj h
  obtain ⟨bt, rfl⟩ := rdU32_sound ht
  obtain ⟨bn, rfl⟩ := rdU32_sound hn
  obtain ⟨ba, rfl⟩ := rdLin_sound ha
  obtain ⟨rfl, bv, rfl⟩ := rdMany_sound rdLin_sound hv
  exact ⟨⟨bt, bn, ba, bv⟩, by simp only [readBytes, List.append_assoc]⟩

theorem rdBlockRef_sound {s r : List UInt8} {x : BlockRef} (h : rdBlockRef s = some (x, r)) :
    x.FitsU32 ∧ s = blockRefBytes x ++ r := by
  unfold rdBlockRef at h
  obtain ⟨⟨tag, t⟩, ht, rest1⟩ := Option.bind_eq_some_iff.1 h
  obtain rfl := rdU8_sound ht
  dsimp only at rest1
  split at rest1
  · subst tag
    obtain ⟨⟨off, u⟩, ho, rest2⟩ := Option.bind_eq_some_iff.1 rest1
    obtain ⟨⟨stride, v⟩, hs, rest3⟩ := Option.bind_eq_some_iff.1 rest2
    cases Option.some.inj rest3
    obtain ⟨bo, rfl⟩ := rdU32_sound ho
    obtain ⟨bs, rfl⟩ := rdU32_sound hs
    exact ⟨⟨bo, bs⟩, by simp [blockRefBytes, List.append_assoc]⟩
  · split at rest1
    · subst tag
      cases Option.some.inj rest1
      exact ⟨trivial, rfl⟩
    · cases rest1

theorem rdBlock_sound {s r : List UInt8} {x : UniformRowBlock} (h : rdBlock s = some (x, r)) :
    x.FitsU32 ∧ s = blockBytes x ++ r := by
  unfold rdBlock at h
  obtain ⟨⟨n, s₁⟩, hn, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨i, s₂⟩, hi, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨nr, s₃⟩, hr, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨na, s₄⟩, ha, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨nd, s₅⟩, hd, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨refs, s₆⟩, hrefs, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨ands, s₇⟩, hands, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨reads, s₈⟩, hreads, h⟩ := Option.bind_eq_some_iff.1 h
  cases Option.some.inj h
  obtain ⟨bn, rfl⟩ := rdU32_sound hn
  obtain ⟨bi, rfl⟩ := rdU32_sound hi
  obtain ⟨br, rfl⟩ := rdU32_sound hr
  obtain ⟨ba, rfl⟩ := rdU32_sound ha
  obtain ⟨bd, rfl⟩ := rdU32_sound hd
  obtain ⟨rfl, fr, rfl⟩ := rdMany_sound rdBlockRef_sound hrefs
  obtain ⟨rfl, fa, rfl⟩ := rdMany_sound rdAndRow_sound hands
  obtain ⟨rfl, fd, rfl⟩ := rdMany_sound rdRead_sound hreads
  exact ⟨⟨bn, bi, br, fr, ba, fa, bd, fd⟩, by simp only [blockBytes, List.append_assoc]⟩

private theorem blockHeader {ver : Nat} {s r : List UInt8} {bs : List UniformRowBlock}
    (hv : ver = 1 ∨ ver = 2) (h : rdBlockCount ver s = some (bs.length, r))
    (hn : ¬ (ver = 2 ∧ bs.length = 0)) :
    bs.length < 2 ^ 32 ∧ ver = (if bs.isEmpty then 1 else 2) ∧
    s = (if bs.isEmpty then [] else u32Bytes bs.length) ++ r := by
  rcases hv with rfl | rfl
  · rw [rdBlockCount, ite_eq_right (by decide)] at h
    obtain ⟨he, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst bs
    simp
  · rw [rdBlockCount, ite_eq_left rfl] at h
    obtain ⟨b, e⟩ := rdU32_sound h
    cases bs with
    | nil => exact absurd ⟨rfl, rfl⟩ hn
    | cons => exact ⟨b, rfl, e⟩

theorem rdCircuit_sound {s r : List UInt8} {c : SlabCircuit} (h : rdCircuit s = some (c, r)) :
    c.FitsU32 ∧ s = specBytes c ++ r := by
  unfold rdCircuit at h
  obtain ⟨⟨magic, s₁⟩, hm, rest1⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨ver, s₂⟩, hv, rest2⟩ := Option.bind_eq_some_iff.1 rest1
  dsimp only at rest2
  split at rest2
  case isFalse => cases rest2
  rename_i hdr
  obtain ⟨rfl, hvv⟩ := hdr
  obtain ⟨⟨nw, s₃⟩, hw, rest3⟩ := Option.bind_eq_some_iff.1 rest2
  obtain ⟨⟨np, s₄⟩, hp, rest4⟩ := Option.bind_eq_some_iff.1 rest3
  obtain ⟨⟨na, s₅⟩, ha, rest5⟩ := Option.bind_eq_some_iff.1 rest4
  obtain ⟨⟨nm, s₆⟩, hmul, rest6⟩ := Option.bind_eq_some_iff.1 rest5
  obtain ⟨⟨nt, s₇⟩, ht, rest7⟩ := Option.bind_eq_some_iff.1 rest6
  obtain ⟨⟨nd, s₈⟩, hd, rest8⟩ := Option.bind_eq_some_iff.1 rest7
  obtain ⟨⟨nb, s₉⟩, hb, rest9⟩ := Option.bind_eq_some_iff.1 rest8
  dsimp only at rest9
  split at rest9
  case isTrue => cases rest9
  rename_i hn
  obtain ⟨⟨pub, s₁₀⟩, hpub, rest10⟩ := Option.bind_eq_some_iff.1 rest9
  obtain ⟨⟨ands, s₁₁⟩, hands, rest11⟩ := Option.bind_eq_some_iff.1 rest10
  obtain ⟨⟨muls, s₁₂⟩, hmuls, rest12⟩ := Option.bind_eq_some_iff.1 rest11
  obtain ⟨⟨tabs, s₁₃⟩, htabs, rest13⟩ := Option.bind_eq_some_iff.1 rest12
  obtain ⟨⟨reads, s₁₄⟩, hreads, rest14⟩ := Option.bind_eq_some_iff.1 rest13
  obtain ⟨⟨blocks, s₁₅⟩, hblocks, rest15⟩ := Option.bind_eq_some_iff.1 rest14
  cases Option.some.inj rest15
  obtain ⟨-, rfl⟩ := rdU32_sound hm
  obtain ⟨-, rfl⟩ := rdU32_sound hv
  obtain ⟨bw, rfl⟩ := rdU32_sound hw
  obtain ⟨bp, rfl⟩ := rdU32_sound hp
  obtain ⟨ba, rfl⟩ := rdU32_sound ha
  obtain ⟨bm, rfl⟩ := rdU32_sound hmul
  obtain ⟨bt, rfl⟩ := rdU32_sound ht
  obtain ⟨bd, rfl⟩ := rdU32_sound hd
  obtain ⟨rfl, fp, rfl⟩ := rdMany_sound (P := fun i => i < 2 ^ 32) rdU32_sound hpub
  obtain ⟨rfl, fa, rfl⟩ := rdMany_sound rdAndRow_sound hands
  obtain ⟨rfl, fm, rfl⟩ := rdMany_sound rdMulRow_sound hmuls
  obtain ⟨rfl, ft, rfl⟩ := rdMany_sound rdTable_sound htabs
  obtain ⟨rfl, fd, rfl⟩ := rdMany_sound rdRead_sound hreads
  obtain ⟨rfl, fb, rfl⟩ := rdMany_sound rdBlock_sound hblocks
  obtain ⟨bb, rfl, rfl⟩ := blockHeader hvv hb hn
  exact ⟨⟨bw, bp, fp, ba, fa, bm, fm, bt, ft, bd, fd, bb, fb⟩,
    by simp only [specBytes, List.append_assoc]⟩

end Slbc

/-- A successful SLBC read supplies all bounds and recovers the original bytes. -/
theorem decodeSlabCircuitSlbc_sound {bytes : ByteArray} {c : SlabCircuit}
    (h : decodeSlabCircuitSlbc bytes = some c) : c.FitsU32 ∧ Slbc.toL bytes = Slbc.specBytes c := by
  unfold decodeSlabCircuitSlbc at h
  split at h
  · rename_i x hx
    cases Option.some.inj h
    simpa only [List.append_nil] using Slbc.rdCircuit_sound hx
  · cases h

/-! ## A circuit exercising every section -/

/-- One AND row, one multiplication row, a public table, a witness-slice table and a read. -/
def codecSampleCircuit : SlabCircuit where
  numWords := 8
  pubIoWords := [0, 1]
  andRows := [⟨.word 0, .shift 1 (.rotr64 3), (SlabLin.word 2).xor (.const 5#64)⟩]
  mulRows := [⟨.word 0, .word 1, .word 2, .word 3⟩]
  shoutTables :=
    [⟨1, 2, .publicTable [[1#64, 2#64], [3#64, 4#64]]⟩, ⟨1, 1, .witnessSlice 4⟩]
  shoutReads := [⟨0, .word 5, [.word 6, .word 7]⟩]

theorem codecSampleCircuit_fits : codecSampleCircuit.FitsU32 := by decide

theorem codecSampleCircuit_roundtrip :
    decodeSlabCircuitSlbc (encodeSlabCircuitSlbc codecSampleCircuit) = some codecSampleCircuit :=
  decodeSlabCircuitSlbc_encode _ codecSampleCircuit_fits

/-- A block of two instances with an affine and an index reference, next to one flat row. -/
def codecSampleBlocked : SlabCircuit :=
  { codecSampleCircuit with
    blocks := [⟨2, 7, [.affine 1 2, .index, .affine 0 0],
      [⟨.word 0, .word 1, .word 2⟩], [⟨1, .word 0, [.shift 2 (.srl 3)]⟩]⟩] }

theorem codecSampleBlocked_fits : codecSampleBlocked.FitsU32 := by decide

theorem codecSampleBlocked_roundtrip :
    decodeSlabCircuitSlbc (encodeSlabCircuitSlbc codecSampleBlocked) = some codecSampleBlocked :=
  decodeSlabCircuitSlbc_encode _ codecSampleBlocked_fits

end Dsig.Compiler.SlabCircuit
