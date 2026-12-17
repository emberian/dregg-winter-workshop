import SolanaLift.Refine.Serialize
import SolanaLift.Refine.Mem
import SolanaLift.Refine.Start
import SolanaLift.Transfer

/-!
# The Transfer leaf's input is the buffer the runtime serializes

`SolanaLift.Transfer.Serialized` states the layout the lifted Transfer path
reads: which bytes of the program's input are the circuit's words. This file
proves it of the buffer `Svm.serializeParameters` builds.

* `AccountWords k a w o`: the 31 circuit words at `o` are the account `a` at
  address `k` of the runtime's account table (lamports, 165 data bytes,
  executable flag, owner, address).
* `TransferCall`: the instruction as the runtime holds it: three distinct
  accounts that resolve in the transaction, the third a signer, and
  instruction data carrying tag 3 and the amount.
* `transfer_input`: for such an instruction, `serializeParameters` succeeds;
  its address space is the one writable region `start_rel` asks for; its
  buffer satisfies `Serialized`; and the instruction-data address it reports
  is the buffer's instruction-data offset. It also returns the three records
  field by field (`RecordAt`), which the read-back after execution uses.

The byte lemmas (`Seg`) locate a piece of a concatenation without computing
the concatenation.
-/

namespace SolanaLift.Refine
open Trjitt Trjitt.Sbpf Trjitt.Decompile SolanaLift SolanaLift.Transfer

set_option autoImplicit false

/-! ## Bytes of a concatenation -/

theorem get!_append (a c : ByteArray) (i : Nat) :
    (a ++ c).get! i = if i < a.size then a.get! i else c.get! (i - a.size) := by
  simp only [ByteArray.get!, ByteArray.data_append, Array.getElem!_eq_getD,
    Array.getD_eq_getD_getElem?, Array.getElem?_append, ByteArray.size]
  split <;> rfl

theorem get!_oob (b : ByteArray) (i : Nat) (h : b.size ≤ i) : b.get! i = 0 := by
  simp only [ByteArray.get!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
  rw [Array.getElem?_eq_none (by exact h)]
  rfl

/-- Zeros appended to a buffer read as the bytes past its end do. -/
theorem get!_append_zeros (x : ByteArray) (k i : Nat) :
    (x ++ Svm.Bytes.zeros k).get! i = x.get! i := by
  rw [get!_append]
  split
  · rfl
  · rw [zeros_get, get!_oob _ _ (by omega)]

theorem read64_append_zeros (x : ByteArray) (k i : Nat) :
    readU64LE (x ++ Svm.Bytes.zeros k) i = readU64LE x i := by
  simp only [readU64LE, readU32LE, get!_append_zeros]

/-- `x` occupies `b` from offset `off`. -/
structure Seg (b : ByteArray) (off : Nat) (x : ByteArray) : Prop where
  fits : off + x.size ≤ b.size
  get : ∀ i, i < x.size → b.get! (off + i) = x.get! i

theorem Seg.refl (x : ByteArray) : Seg x 0 x :=
  ⟨by omega, fun i _ => by rw [Nat.zero_add]⟩

theorem Seg.inl {b : ByteArray} {off : Nat} {x y : ByteArray} (h : Seg b off (x ++ y)) :
    Seg b off x :=
  ⟨by have := h.fits; rw [ByteArray.size_append] at this; omega, fun i hi => by
    rw [h.get i (by rw [ByteArray.size_append]; omega), get!_append, ite_eq_left hi]⟩

theorem Seg.inr {b : ByteArray} {off : Nat} {x y : ByteArray} (h : Seg b off (x ++ y)) :
    Seg b (off + x.size) y :=
  ⟨by have := h.fits; rw [ByteArray.size_append] at this; omega, fun i hi => by
    rw [Nat.add_assoc, h.get (x.size + i) (by rw [ByteArray.size_append]; omega), get!_append,
      ite_eq_right (by omega)]
    congr 1
    omega⟩

theorem Seg.at {b : ByteArray} {off off' : Nat} {x : ByteArray} (h : Seg b off x)
    (e : off = off') : Seg b off' x := e ▸ h

theorem Seg.read32 {b : ByteArray} {off : Nat} {x : ByteArray} (h : Seg b off x) (i : Nat)
    (hi : i + 4 ≤ x.size) : readU32LE b (off + i) = readU32LE x i := by
  have g0 := h.get i (by omega)
  have g1 := h.get (i + 1) (by omega)
  have g2 := h.get (i + 2) (by omega)
  have g3 := h.get (i + 3) (by omega)
  simp only [← Nat.add_assoc] at g1 g2 g3
  simp only [readU32LE, g0, g1, g2, g3]

theorem Seg.read64 {b : ByteArray} {off : Nat} {x : ByteArray} (h : Seg b off x) (i : Nat)
    (hi : i + 8 ≤ x.size) : readU64LE b (off + i) = readU64LE x i := by
  unfold readU64LE
  rw [h.read32 i (by omega), Nat.add_assoc, h.read32 (i + 4) (by omega)]

/-! ## Fields -/

theorem u64le_size (v : Nat) : (Svm.Bytes.u64le v).size = 8 := by
  simp [Svm.Bytes.le, Svm.Bytes.zeros, Svm.Bytes.size_mk]

theorem u64le_get (v i : Nat) (hi : i < 8) :
    (Svm.Bytes.u64le v).get! i = UInt8.ofNat (v / 256 ^ i % 256) := by
  show (Svm.storeLE (Svm.Bytes.zeros 8) 0 v 8).get! i = _
  rw [storeLE_get!, ite_eq_left ⟨by omega, by omega, by
    simp only [Svm.Bytes.zeros, Svm.Bytes.size_mk, Array.size_replicate]; omega⟩, Nat.sub_zero]

/-- A little-endian field read back as a machine word. -/
theorem read64_u64le (v : Nat) : readU64LE (Svm.Bytes.u64le v) 0 = UInt64.ofNat v := by
  apply UInt64.toNat_inj.mp
  rw [readU64LE_toNat, readU32LE_toNat, readU32LE_toNat]
  simp only [Nat.zero_add, Nat.reduceAdd, u64le_get v _ (by decide : (0 : Nat) < 8),
    u64le_get v _ (by decide : (1 : Nat) < 8), u64le_get v _ (by decide : (2 : Nat) < 8),
    u64le_get v _ (by decide : (3 : Nat) < 8), u64le_get v _ (by decide : (4 : Nat) < 8),
    u64le_get v _ (by decide : (5 : Nat) < 8), u64le_get v _ (by decide : (6 : Nat) < 8),
    u64le_get v _ (by decide : (7 : Nat) < 8), UInt8.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.reducePow, Nat.mod_mod, Nat.div_one]
  omega

theorem flag_get (f : Bool) : (Svm.Serialize.flag f).get! 0 = if f then 1 else 0 := by
  cases f <;> rfl

theorem flag_size (f : Bool) : (Svm.Serialize.flag f).size = 1 := by cases f <;> rfl

/-! ## The record of a first reference -/

/-- A full account record: header, data and growth space, `rent_epoch`. -/
def fullRecord (signer writable : Bool) (k : Svm.Pubkey) (a : Svm.Account) : ByteArray :=
  Svm.AlignedRecord.header signer writable a.executable k a.owner a.lamports a.data.size ++ a.data ++
    Svm.Bytes.zeros (Svm.maxPermittedDataIncrease +
      (Svm.Bytes.alignUp a.data.size Svm.bpfAlignOfU128 - a.data.size)) ++
    Svm.Bytes.u64le (2 ^ 64 - 1)

theorem fullRecord_size (signer writable : Bool) (k : Svm.Pubkey) (a : Svm.Account) :
    (fullRecord signer writable k a).size = Layout.aligned a.data.size + 10336 := by
  simp only [fullRecord, ByteArray.size_append, Svm.AlignedRecord.header_size, u64le_size,
    Svm.Bytes.zeros, Svm.Bytes.size_mk, Array.size_replicate, Svm.maxPermittedDataIncrease,
    Svm.Bytes.alignUp, Svm.bpfAlignOfU128, Layout.aligned,
    show Svm.AlignedRecord.dataOff = 88 from rfl]
  omega

/-- What a full record placed at `h` holds, field by field. -/
structure RecordAt (b : ByteArray) (h : Nat) (signer : Bool) (k : Svm.Pubkey) (a : Svm.Account) :
    Prop where
  mark : b.get! h = 255
  signer : b.get! (h + 1) = if signer then 1 else 0
  executable : b.get! (h + 3) = if a.executable then 1 else 0
  key : ∀ i, i + 8 ≤ 32 → readU64LE b (h + 8 + i) = readU64LE k.bytes i
  owner : ∀ i, i + 8 ≤ 32 → readU64LE b (h + 40 + i) = readU64LE a.owner.bytes i
  lamports : readU64LE b (h + 72) = UInt64.ofNat a.lamports
  len : readU64LE b (h + 80) = UInt64.ofNat a.data.size
  data : ∀ i, i + 8 ≤ a.data.size + 10240 → readU64LE b (h + 88 + i) = readU64LE a.data i
  fits : h + 88 + a.data.size + 10240 ≤ b.size
  ownerSeg : Seg b (h + 40) a.owner.bytes
  dataSeg : Seg b (h + 88) a.data
  /-- The growth space after the data is zero. -/
  pad : ∀ i, a.data.size ≤ i → i < a.data.size + 10240 → b.get! (h + 88 + i) = 0

theorem recordAt {b : ByteArray} {h : Nat} {signer writable : Bool} {k : Svm.Pubkey}
    {a : Svm.Account} (seg : Seg b h (fullRecord signer writable k a)) :
    RecordAt b h signer k a := by
  unfold fullRecord at seg
  rw [ByteArray.append_assoc (b := a.data)] at seg
  have hd := seg.inl.inl
  have dat := seg.inl.inr
  rw [Svm.AlignedRecord.header_size, show Svm.AlignedRecord.dataOff = 88 from rfl] at dat
  unfold Svm.AlignedRecord.header at hd
  have lenS := hd.inr
  have lamS := hd.inl.inr
  have ownS := hd.inl.inl.inr
  have keyS := hd.inl.inl.inl.inr
  have exeS := hd.inl.inl.inl.inl.inl.inr
  have sigS := hd.inl.inl.inl.inl.inl.inl.inl.inr
  have markS := hd.inl.inl.inl.inl.inl.inl.inl.inl
  simp only [ByteArray.size_append, flag_size, u64le_size, Svm.Pubkey.size_eq,
    show (ByteArray.mk #[0xff]).size = 1 from rfl,
    show (Svm.Bytes.zeros 4).size = 4 from rfl] at lenS lamS ownS keyS exeS sigS
  have zsize : (a.data ++ Svm.Bytes.zeros (Svm.maxPermittedDataIncrease +
      (Svm.Bytes.alignUp a.data.size Svm.bpfAlignOfU128 - a.data.size))).size =
      a.data.size + (10240 + (Svm.Bytes.alignUp a.data.size Svm.bpfAlignOfU128 - a.data.size)) := by
    simp only [ByteArray.size_append, Svm.Bytes.zeros, Svm.Bytes.size_mk, Array.size_replicate,
      Svm.maxPermittedDataIncrease]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ownS.at (by omega : _ = h + 40), dat.inl, ?_⟩
  rotate_right 2
  · have := dat.fits
    rw [zsize] at this
    omega
  · intro i lo hi
    have := dat.get i (by rw [zsize]; omega)
    rw [get!_append_zeros, get!_oob _ _ lo] at this
    exact this
  · have := markS.get 0 (by decide)
    rw [Nat.add_zero] at this
    rw [this]; rfl
  · have := sigS.get 0 (by rw [flag_size]; decide)
    rw [Nat.add_zero, flag_get] at this
    exact this
  · have := exeS.get 0 (by rw [flag_size]; decide)
    rw [Nat.add_zero, flag_get] at this
    exact this
  · intro i hi
    exact (keyS.at (by omega : _ = h + 8)).read64 i (by rw [Svm.Pubkey.size_eq]; omega)
  · intro i hi
    exact (ownS.at (by omega : _ = h + 40)).read64 i (by rw [Svm.Pubkey.size_eq]; omega)
  · have := (lamS.at (by omega : _ = h + 72)).read64 0 (by rw [u64le_size]; omega)
    rw [Nat.add_zero, read64_u64le] at this
    exact this
  · have := (lenS.at (by omega : _ = h + 80)).read64 0 (by rw [u64le_size]; omega)
    rw [Nat.add_zero, read64_u64le] at this
    exact this
  · intro i hi
    have := dat.read64 i (by
      simp only [ByteArray.size_append, Svm.Bytes.zeros, Svm.Bytes.size_mk, Array.size_replicate,
        Svm.maxPermittedDataIncrease]
      omega)
    rw [read64_append_zeros] at this
    exact this

/-! ## The Transfer instruction as the runtime holds it -/

/-- The 31 circuit words at `o` are the account `a` at address `k`: lamports,
    the 165 data bytes as twenty words and a five-byte tail, the executable
    flag, the owner and the address. -/
structure AccountWords (k : Svm.Pubkey) (a : Svm.Account) (w : Nat → Word) (o : Nat) : Prop where
  lamports : a.lamports = (w o).toNat
  size : a.data.size = 165
  data : ∀ i, i < 20 → readU64LE a.data (8 * i) = U (w (o + 1 + i))
  tail : (readU64LE a.data 160).toBitVec &&& 0xffffffffff#64 = w (o + 21)
  executable : (w (o + 22)).toNat = if a.executable then 1 else 0
  owner : ∀ i, i < 4 → readU64LE a.owner.bytes (8 * i) = U (w (o + 23 + i))
  key : ∀ i, i < 4 → readU64LE k.bytes (8 * i) = U (w (o + 27 + i))

/-- An owner `Transfer` in the runtime's instruction and transaction context:
    three account positions, none repeating an earlier one, resolving to the
    source `a₀`, the destination `a₁` and the authority `a₂` with their
    addresses; the authority signs; the instruction data is tag 3 and the
    amount; the published words carry the authority's address, its data
    length and the amount.

    Discharged by: transaction loading (positions resolve), the transaction
    itself (signer flag, instruction data, distinct accounts), and the
    account-size limits of the bank (`authSize`, `ixSize`). -/
structure TransferCall (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (k₀ k₁ k₂ : Svm.Pubkey)
    (a₀ a₁ a₂ : Svm.Account) (w : Nat → Word) (n : UInt64) : Prop where
  count : instr.accounts.size = 3
  fresh : ∀ i, i < 3 →
    Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none
  acc₀ : t.accounts[(instr.accounts.getD 0 default).indexInTxn]? = some a₀
  acc₁ : t.accounts[(instr.accounts.getD 1 default).indexInTxn]? = some a₁
  acc₂ : t.accounts[(instr.accounts.getD 2 default).indexInTxn]? = some a₂
  key₀ : t.keys[(instr.accounts.getD 0 default).indexInTxn]? = some k₀
  key₁ : t.keys[(instr.accounts.getD 1 default).indexInTxn]? = some k₁
  key₂ : t.keys[(instr.accounts.getD 2 default).indexInTxn]? = some k₂
  signer : (instr.accounts.getD 2 default).isSigner = true
  authSize : a₂.data.size ≤ Svm.maxPermittedDataLength
  authLen : n = UInt64.ofNat a₂.data.size
  authLenWord : n = U (w authLenW)
  authKey : ∀ i, i < 4 → readU64LE k₂.bytes (8 * i) = U (w (authW + i))
  ixSize : instr.data.size ≤ 2 ^ 20
  ixLen : 9 ≤ instr.data.size
  tag : instr.data.get! 0 = 3
  amount : readU64LE instr.data 1 = U (w amountW)

theorem AccountWords.imageAt {b : ByteArray} {h : Nat} {signer : Bool} {k : Svm.Pubkey}
    {a : Svm.Account} {w : Nat → Word} {o : Nat} (aw : AccountWords k a w o)
    (r : RecordAt b h signer k a) : SolanaLift.Transfer.ImageAt b h w o where
  lamports := by
    rw [r.lamports, aw.lamports]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat', U_toNat, Nat.mod_eq_of_lt (w o).isLt]
  data i hi := by
    rw [r.data (8 * i) (by rw [aw.size]; omega)]
    exact aw.data i hi
  tail := by
    rw [show h + 248 = h + 88 + 160 by omega, r.data 160 (by rw [aw.size]; omega)]
    exact aw.tail
  executable := by
    rw [r.executable]
    apply UInt64.toNat_inj.mp
    rw [U_toNat, aw.executable]
    split <;> rfl
  owner i hi := by
    rw [r.owner (8 * i) (by omega)]
    exact aw.owner i hi
  key i hi := by
    rw [r.key (8 * i) (by omega)]
    exact aw.key i hi

/-- **The runtime serializes the leaf's input.** For an owner `Transfer`
    whose source and destination are the circuit's input images, under the
    aligned layout with copied data: `Svm.serializeParameters` succeeds, maps
    the buffer as one writable region at offset 0, the buffer satisfies the
    leaf's `Serialized`, it is shorter than 4 GiB, and the instruction-data
    address is `ixAt n` into the input region. -/
theorem transfer_input (cfg : Svm.SerializeCfg) (hc : cfg.vasAdjust = false) {t : Svm.TxnCtx}
    {instr : Svm.InstrInfo} {pk k₀ k₁ k₂ : Svm.Pubkey} {a₀ a₁ a₂ : Svm.Account} {w : Nat → Word}
    {n : UInt64} (prog : t.programKey? instr = some pk)
    (call : TransferCall t instr k₀ k₁ k₂ a₀ a₁ a₂ w n) (src : AccountWords k₀ a₀ w srcW)
    (dst : AccountWords k₁ a₁ w dstW) :
    ∃ sr, Svm.serializeParameters cfg t instr false = .ok sr ∧
      sr.inputRegions t instr = #[wholeInput sr.buffer] ∧
      sr.regions = #[wholeRegion sr.buffer.size] ∧
      SolanaLift.Transfer.Serialized n sr.buffer w srcW dstW ∧
      sr.buffer.size < 2 ^ 32 ∧
      sr.instrDataAddr = Svm.inputRegionStart.toNat + SolanaLift.Transfer.ixAt n ∧
      sr.preLens = #[165, 165, a₂.data.size] ∧
      RecordAt sr.buffer 8 (instr.accounts.getD 0 default).isSigner k₀ a₀ ∧
      RecordAt sr.buffer 10512 (instr.accounts.getD 1 default).isSigner k₁ a₁ ∧
      RecordAt sr.buffer 21016 (instr.accounts.getD 2 default).isSigner k₂ a₂ := by
  have res : Resolves t instr := by
    intro i hi _
    rw [call.count] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact ⟨by rw [call.acc₀]; rfl, by rw [call.key₀]; rfl⟩
    · exact ⟨by rw [call.acc₁]; rfl, by rw [call.key₁]; rfl⟩
    · exact ⟨by rw [call.acc₂]; rfl, by rw [call.key₂]; rfl⟩
  obtain ⟨sr, ok, input, regions, buf, addr, preSize, pre⟩ :=
    serialize_legacy cfg hc t instr pk (by rw [call.count]; decide) prog res
  have tailSize := legacyTail_size_le cfg.directAccountPointers t instr
  generalize legacyTail cfg.directAccountPointers t instr = tail at buf tailSize
  have r₀ : legacyRecord t instr 0 =
      fullRecord (instr.accounts.getD 0 default).isSigner (instr.accounts.getD 0 default).isWritable
        k₀ a₀ := by
    simp only [legacyRecord, call.fresh 0 (by decide), call.acc₀, call.key₀, Option.getD_some,
      fullRecord]
  have r₁ : legacyRecord t instr 1 =
      fullRecord (instr.accounts.getD 1 default).isSigner (instr.accounts.getD 1 default).isWritable
        k₁ a₁ := by
    simp only [legacyRecord, call.fresh 1 (by decide), call.acc₁, call.key₁, Option.getD_some,
      fullRecord]
  have r₂ : legacyRecord t instr 2 =
      fullRecord (instr.accounts.getD 2 default).isSigner (instr.accounts.getD 2 default).isWritable
        k₂ a₂ := by
    simp only [legacyRecord, call.fresh 2 (by decide), call.acc₂, call.key₂, Option.getD_some,
      fullRecord]
  have recs : legacyRecords t instr 3 = legacyRecord t instr 0 ++ legacyRecord t instr 1 ++
      legacyRecord t instr 2 := by
    simp only [legacyRecords, ByteArray.empty_append]
  rw [call.count, recs, r₀, r₁, r₂] at buf addr
  have s₀ := fullRecord_size (instr.accounts.getD 0 default).isSigner
    (instr.accounts.getD 0 default).isWritable k₀ a₀
  have s₁ := fullRecord_size (instr.accounts.getD 1 default).isSigner
    (instr.accounts.getD 1 default).isWritable k₁ a₁
  have s₂ := fullRecord_size (instr.accounts.getD 2 default).isSigner
    (instr.accounts.getD 2 default).isWritable k₂ a₂
  rw [src.size, show Layout.aligned 165 = 168 from rfl] at s₀
  rw [dst.size, show Layout.aligned 165 = 168 from rfl] at s₁
  have nNat : n.toNat = a₂.data.size := by
    rw [call.authLen, UInt64.toNat_ofNat']
    have := call.authSize
    unfold Svm.maxPermittedDataLength at this
    omega
  have whole := Seg.refl sr.buffer
  rw [buf] at whole
  have ixS := whole.inl.inl.inr
  have ixLenS := whole.inl.inl.inl.inr
  have rec₂ := whole.inl.inl.inl.inl.inr.inr
  have rec₁ := whole.inl.inl.inl.inl.inr.inl.inr
  have rec₀ := whole.inl.inl.inl.inl.inr.inl.inl
  have cntS := whole.inl.inl.inl.inl.inl
  simp only [ByteArray.size_append, u64le_size, s₀, s₁, s₂, Nat.zero_add] at ixS ixLenS rec₂ rec₁ rec₀
  rw [← buf] at ixS ixLenS rec₂ rec₁ rec₀ cntS
  have size : sr.buffer.size = Layout.aligned a₂.data.size + 31360 + instr.data.size + 32 +
      tail.size := by
    rw [buf]
    simp only [ByteArray.size_append, u64le_size, s₀, s₁, s₂, Svm.Pubkey.size_eq]
    omega
  have alignedLe : Layout.aligned a₂.data.size ≤ a₂.data.size + 7 := by
    unfold Layout.aligned; omega
  have authSize := call.authSize
  unfold Svm.maxPermittedDataLength at authSize
  have ixSize := call.ixSize
  have ixLen := call.ixLen
  rw [call.count] at tailSize
  have ixOff : SolanaLift.Transfer.ixAt n = Layout.aligned a₂.data.size + 31360 := by
    unfold SolanaLift.Transfer.ixAt; rw [nNat]
  have R₀ := recordAt (rec₀.at (by omega : _ = 8))
  have R₁ := recordAt (rec₁.at (by omega : _ = 10512))
  have R₂ := recordAt (rec₂.at (by omega : _ = 21016))
  have ixS' : Seg sr.buffer (SolanaLift.Transfer.ixAt n) instr.data := ixS.at (by rw [ixOff]; omega)
  have ixLenS' : Seg sr.buffer (SolanaLift.Transfer.ixAt n - 8) (Svm.Bytes.u64le instr.data.size) :=
    ixLenS.at (by rw [ixOff]; omega)
  refine ⟨sr, ok, input, regions, ?_, by rw [size]; omega, ?_, ?_, R₀, R₁, R₂⟩
  · refine {
      size := by rw [size, ixOff]; omega
      bounded := by
        rw [size, show base.toNat = 0x400000000 from rfl, show UInt64.size = 2 ^ 64 from rfl]
        omega
      count := by
        have := cntS.get 0 (by rw [u64le_size]; decide)
        rw [Nat.add_zero, u64le_get _ _ (by decide)] at this
        rw [this]; rfl
      srcLen := by rw [show (88 : Nat) = 8 + 80 from rfl, R₀.len, src.size]; rfl
      dstMark := R₁.mark
      dstLen := by rw [show (10592 : Nat) = 10512 + 80 from rfl, R₁.len, dst.size]; rfl
      authMark := R₂.mark
      authLen := by rw [show (21096 : Nat) = 21016 + 80 from rfl, R₂.len, call.authLen]
      authLenWord := call.authLenWord
      signer := by
        rw [show (21017 : Nat) = 21016 + 1 from rfl, R₂.signer, call.signer]; rfl
      ixLen := by
        have := ixLenS'.read64 0 (by rw [u64le_size]; omega)
        rw [Nat.add_zero, read64_u64le] at this
        rw [this]
        apply UInt64.le_iff_toNat_le.mpr
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        exact ixLen
      tag := by
        have := ixS'.get 0 (by omega)
        rw [Nat.add_zero] at this
        rw [this, call.tag]
      amount := by rw [ixS'.read64 1 (by omega), call.amount]
      authKey := fun i hi => by
        rw [show 21024 + 8 * i = 21016 + 8 + 8 * i by omega, R₂.key (8 * i) (by omega)]
        exact call.authKey i hi
      src := src.imageAt R₀
      dst := dst.imageAt R₁ }
  · rw [addr, ixOff]
    simp only [ByteArray.size_append, s₀, s₁, s₂]
    omega
  · apply Array.ext
    · rw [preSize, call.count]; rfl
    · intro i h₁ h₂
      rw [preSize, call.count] at h₁
      have e := pre i (by rw [call.count]; exact h₁)
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [preSize, call.count]; exact h₁),
        Option.getD_some] at e
      rw [e]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · simp only [legacyPreLen, call.fresh 0 (by decide), call.acc₀, Option.getD_some, src.size]; rfl
      · simp only [legacyPreLen, call.fresh 1 (by decide), call.acc₁, Option.getD_some, dst.size]; rfl
      · simp only [legacyPreLen, call.fresh 2 (by decide), call.acc₂, Option.getD_some]; rfl

end SolanaLift.Refine
