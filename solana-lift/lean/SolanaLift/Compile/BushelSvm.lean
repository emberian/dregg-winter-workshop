import SolanaLift.Compile.Bushel
import SolanaLift.Compile.Weth

/-!
# A cell operation on the runtime's memory

`SolanaLift.Compile.Bushel.cellFun` keeps every slot of a cell operation in memory: the argument
words in the instruction data, the cells in the data of the cell's account, the `letE` slots on
the stack. This module fixes where those are in the input the runtime serializes, and what the
operation may assume of the memory it runs on.

The instruction has two accounts. Account 0 is the authority: a signer with no data. Account 1
is the cell: its data is a 32-byte header holding the authority's key, then `ncells` 8-byte
little-endian words (the class's state words, then its result words). The instruction data is
`nargs` 8-byte little-endian words. In the runtime's aligned serialization (`serialize_legacy`)
account 0's record starts at byte 8 and is 10336 bytes long (no data), so account 1's record
starts at 10344 and its data at 10432; with `D = 32 + 8 ncells` (a multiple of 8, so no
alignment padding) account 1's record ends at `20680 + D`, where the instruction data's length
is, and the data follows at `20688 + D`.

* `cellLayout`, `cellPre` (in `SolanaLift.Compile.Bushel`): the slot layout and the checks the
  program makes before it runs; `cell_input` derives their offsets from `Svm`'s serializer.
* `CellMem b S`: the memories that hold the serialized input `b` at `0x400000000` except in the
  cell words, and a writable stack of `S` bytes at `0x200000000`. `cellFrame`: on them the first
  `n` slots are words of their own (`Frame`), for every `n` whose scratch slots fit the stack.
-/

namespace SolanaLift.Compile.Bushel

open PanZk.Bushel PanZk.Pancake PanZk.Compile
open Trjitt Trjitt.Lcnf Trjitt.Sbpf Trjitt.Decompile

set_option autoImplicit false

/-! ## Loads and stores in a region -/

theorem offsetOf_of (r : MemRegion) (k len : Nat) (hk : k + len ≤ r.data.size)
    (hr : r.vaddr.toNat + k < 2 ^ 64) (hl : len < 2 ^ 64) :
    r.offsetOf (r.vaddr + UInt64.ofNat k) (UInt64.ofNat len) = some k := by
  have e := Trjitt.Compile.Weth.offsetOf_at r r.vaddr (UInt64.ofNat k) (UInt64.ofNat len) rfl
    (by rw [UInt64.toNat_ofNat']; omega) (by rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat']; omega)
  rw [e, UInt64.toNat_ofNat']
  congr 1
  omega

/-- An 8-byte load inside the stack region reads the stack. -/
theorem load_stack {mem : GuestMem} (k : Nat) (hk : k + 8 ≤ mem.stack.data.size)
    (hr : mem.stack.vaddr.toNat + k < 2 ^ 64) :
    mem.load .b8 (mem.stack.vaddr + UInt64.ofNat k) = some (readU64LE mem.stack.data k) := by
  unfold GuestMem.load
  simp only [show MemWidth.b8.bytes = UInt64.ofNat 8 from rfl,
    offsetOf_of mem.stack k 8 hk hr (by decide)]

/-- An 8-byte load inside the input region, above the stack, reads the input. -/
theorem load_input {mem : GuestMem} (k : Nat) (hk : k + 8 ≤ mem.input.data.size)
    (hr : mem.input.vaddr.toNat + k < 2 ^ 64)
    (below : mem.stack.vaddr.toNat + mem.stack.data.size ≤ mem.input.vaddr.toNat) :
    mem.load .b8 (mem.input.vaddr + UInt64.ofNat k) = some (readU64LE mem.input.data k) := by
  have ha : (mem.input.vaddr + UInt64.ofNat k).toNat = mem.input.vaddr.toNat + k := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat']; omega
  have hs := Trjitt.Compile.Weth.offsetOf_below mem.stack (mem.input.vaddr + UInt64.ofNat k)
    (UInt64.ofNat 8) (by rw [ha]; omega) (by decide)
  unfold GuestMem.load
  simp only [show MemWidth.b8.bytes = UInt64.ofNat 8 from rfl,
    hs,
    offsetOf_of mem.input k 8 hk hr (by decide)]

/-- An 8-byte store inside the writable stack writes the stack. -/
theorem store_stack {mem : GuestMem} (k : Nat) (v : UInt64) (hk : k + 8 ≤ mem.stack.data.size)
    (hr : mem.stack.vaddr.toNat + k < 2 ^ 64) (hw : mem.stack.writable = true) :
    mem.store .b8 (mem.stack.vaddr + UInt64.ofNat k) v =
      some { mem with stack := { mem.stack with data := write64 mem.stack.data k v } } := by
  unfold GuestMem.store
  simp only [show MemWidth.b8.bytes = UInt64.ofNat 8 from rfl,
    offsetOf_of mem.stack k 8 hk hr (by decide)]
  rw [hw]; rfl

/-- An 8-byte store inside the writable input region, above the stack, writes the input. -/
theorem store_input {mem : GuestMem} (k : Nat) (v : UInt64) (hk : k + 8 ≤ mem.input.data.size)
    (hr : mem.input.vaddr.toNat + k < 2 ^ 64)
    (below : mem.stack.vaddr.toNat + mem.stack.data.size ≤ mem.input.vaddr.toNat)
    (hw : mem.input.writable = true) :
    mem.store .b8 (mem.input.vaddr + UInt64.ofNat k) v =
      some { mem with input := { mem.input with data := write64 mem.input.data k v } } := by
  have ha : (mem.input.vaddr + UInt64.ofNat k).toNat = mem.input.vaddr.toNat + k := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat']; omega
  have hs := Trjitt.Compile.Weth.offsetOf_below mem.stack (mem.input.vaddr + UInt64.ofNat k)
    (UInt64.ofNat 8) (by rw [ha]; omega) (by decide)
  unfold GuestMem.store
  simp only [show MemWidth.b8.bytes = UInt64.ofNat 8 from rfl,
    hs,
    offsetOf_of mem.input k 8 hk hr (by decide)]
  rw [hw]; rfl

/-! ## Where each slot of a cell operation is -/

/-- The byte offset in the input of an argument word or a cell. -/
def inOff (sg : ProgSig) (i : Nat) : Nat :=
  if i < sg.nargs then (cellLayout sg).argOff + 8 * i
  else (cellLayout sg).cellOff + 8 * (i - sg.nargs)

/-- The byte offset in the stack of a `letE` slot. -/
def stOff (sg : ProgSig) (i : Nat) : Nat := 8 * (i - (sg.nargs + sg.ncells + 1))

theorem slotAddr_cell {sg : ProgSig} {i : Nat} {a : UInt64}
    (h : slotAddr sg (cellLayout sg) 0x400000000 i = some a) :
    (i < sg.nargs + sg.ncells ∧ a = 0x400000000 + UInt64.ofNat (inOff sg i)) ∨
      (sg.nargs + sg.ncells < i ∧ a = 0x200000000 + UInt64.ofNat (stOff sg i)) := by
  unfold slotAddr loc at h
  unfold inOff stOff
  by_cases h₁ : i < sg.nargs
  · rw [ite_eq_left h₁] at h
    simp only [vInp, ite_true, Option.some.injEq] at h
    exact .inl ⟨by omega, by rw [ite_eq_left h₁]; exact h.symm⟩
  · by_cases h₂ : i < sg.nargs + sg.ncells
    · rw [ite_eq_right h₁, ite_eq_left h₂] at h
      simp only [vInp, ite_true, Option.some.injEq] at h
      exact .inl ⟨h₂, by rw [ite_eq_right h₁]; exact h.symm⟩
    · by_cases h₃ : i = sg.nargs + sg.ncells
      · rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_left h₃] at h
        cases h
      · rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃] at h
        simp only [vInp, vStk, show (2 : Nat) ≠ 0 from by decide, ite_false,
          Option.some.injEq] at h
        exact .inr ⟨by omega, by rw [← h]; rfl⟩

/-- The memories of a cell operation's run on the serialized input `b`: the input region at
    `0x400000000`, writable, of `b`'s size, holding `b` outside the cell words; a writable stack of
    `S` bytes at `0x200000000`. -/
structure CellMem (sg : ProgSig) (b : ByteArray) (S : Nat) (mem : GuestMem) : Prop where
  inVaddr : mem.input.vaddr = 0x400000000
  inWritable : mem.input.writable = true
  inSize : mem.input.data.size = b.size
  inKeep : ∀ j, ¬ ((cellLayout sg).cellOff ≤ j ∧ j < (cellLayout sg).cellOff + 8 * sg.ncells) →
    mem.input.data.get! j = b.get! j
  stVaddr : mem.stack.vaddr = 0x200000000
  stWritable : mem.stack.writable = true
  stSize : mem.stack.data.size = S

/-- The word slot `i` holds in a memory of a cell operation. -/
def slotRead (sg : ProgSig) (mem : GuestMem) (i : Nat) : UInt64 :=
  if i < sg.nargs + sg.ncells then readU64LE mem.input.data (inOff sg i)
  else readU64LE mem.stack.data (stOff sg i)

/-- What the frame needs of the input and the stack. -/
structure CellFits (sg : ProgSig) (b : ByteArray) (S n : Nat) : Prop where
  args : (cellLayout sg).argOff + 8 * sg.nargs ≤ b.size
  small : b.size < 2 ^ 32
  stack : S ≤ 2 ^ 32
  scratch : 8 * (n - (sg.nargs + sg.ncells + 1)) ≤ S

theorem inOff_fits {sg : ProgSig} {b : ByteArray} {S n : Nat} (hf : CellFits sg b S n) {i : Nat}
    (hi : i < sg.nargs + sg.ncells) : inOff sg i + 8 ≤ b.size := by
  have := hf.args
  simp only [inOff, cellLayout, ixLenOff, cellDataOff, cellDataLen] at *
  split <;> omega

theorem toNat_inp : (0x400000000 : UInt64).toNat = 0x400000000 := rfl
theorem toNat_stk : (0x200000000 : UInt64).toNat = 0x200000000 := rfl

theorem load_slot {sg : ProgSig} {b : ByteArray} {S n : Nat} (hf : CellFits sg b S n)
    {mem : GuestMem} (hm : CellMem sg b S mem) {i : Nat} {a : UInt64} (hi : i < n)
    (ha : slotAddr sg (cellLayout sg) 0x400000000 i = some a) :
    mem.load .b8 a = some (slotRead sg mem i) := by
  have hb := hf.small
  have hS := hf.stack
  have hsc := hf.scratch
  rcases slotAddr_cell ha with ⟨hl, rfl⟩ | ⟨hl, rfl⟩
  · have fit := inOff_fits hf hl
    have e := load_input (mem := mem) (inOff sg i) (by rw [hm.inSize]; omega)
      (by rw [hm.inVaddr]; rw [toNat_inp]; omega)
      (by rw [hm.inVaddr, hm.stVaddr, hm.stSize, toNat_inp, toNat_stk]; omega)
    rw [hm.inVaddr] at e
    rw [e, slotRead, ite_eq_left hl]
  · have e := load_stack (mem := mem) (stOff sg i) (by rw [hm.stSize]; unfold stOff; omega)
      (by rw [hm.stVaddr, toNat_stk]; unfold stOff; omega)
    rw [hm.stVaddr] at e
    rw [e, slotRead, ite_eq_right (by omega)]

theorem inOff_apart {sg : ProgSig} {i j : Nat} (hi : i < sg.nargs + sg.ncells)
    (hj : j < sg.nargs + sg.ncells) (hne : j ≠ i) :
    inOff sg i + 8 ≤ inOff sg j ∨ inOff sg j + 8 ≤ inOff sg i := by
  simp only [inOff, cellLayout, ixLenOff, cellDataOff, cellDataLen]
  split <;> split <;> omega

theorem inOff_cell {sg : ProgSig} {i : Nat} (h₁ : sg.nargs ≤ i) (h₂ : i < sg.nargs + sg.ncells) :
    (cellLayout sg).cellOff ≤ inOff sg i ∧
      inOff sg i + 8 ≤ (cellLayout sg).cellOff + 8 * sg.ncells := by
  simp only [inOff, ite_eq_right (show ¬ i < sg.nargs by omega)]
  omega

theorem CellMem.writeInput {sg : ProgSig} {b : ByteArray} {S : Nat} {mem : GuestMem}
    (hm : CellMem sg b S mem) (o : Nat) (v : UInt64) (lo : (cellLayout sg).cellOff ≤ o)
    (hi : o + 8 ≤ (cellLayout sg).cellOff + 8 * sg.ncells) :
    CellMem sg b S
      ({ mem with input := { mem.input with data := write64 mem.input.data o v } } : GuestMem) :=
  ⟨hm.inVaddr, hm.inWritable, by simp only [write64_size, hm.inSize], fun j hj => by
    simp only
    rw [write64_outside _ _ (by unfold within64; omega), hm.inKeep j hj],
    hm.stVaddr, hm.stWritable, hm.stSize⟩

theorem CellMem.writeStack {sg : ProgSig} {b : ByteArray} {S : Nat} {mem : GuestMem}
    (hm : CellMem sg b S mem) (o : Nat) (v : UInt64) :
    CellMem sg b S
      ({ mem with stack := { mem.stack with data := write64 mem.stack.data o v } } : GuestMem) :=
  ⟨hm.inVaddr, hm.inWritable, hm.inSize, hm.inKeep, hm.stVaddr, hm.stWritable,
    by simp only [write64_size, hm.stSize]⟩

/-- **The first `n` slots of a cell operation are words of their own** on the memories of its
    run, for every `n` whose scratch slots fit the stack. -/
theorem cellFrame {sg : ProgSig} {b : ByteArray} {S n : Nat} (hf : CellFits sg b S n) :
    Frame sg (cellLayout sg) 0x400000000 n (CellMem sg b S) where
  read mem hm i a hi ha := ⟨_, load_slot hf hm hi ha⟩
  write mem hm i a v hi hge ha := by
    have hb := hf.small
    have hS := hf.stack
    have hsc := hf.scratch
    have ha' := ha
    rcases slotAddr_cell ha with ⟨hl, rfl⟩ | ⟨hl, rfl⟩
    · have fit := inOff_fits hf hl
      have cell := inOff_cell hge hl
      have hm' := hm.writeInput (inOff sg i) v cell.1 cell.2
      refine ⟨_, ?_, hm', ?_, ?_⟩
      · have e := store_input (mem := mem) (inOff sg i) v (by rw [hm.inSize]; omega)
          (by rw [hm.inVaddr, toNat_inp]; omega)
          (by rw [hm.inVaddr, hm.stVaddr, hm.stSize, toNat_inp, toNat_stk]; omega) hm.inWritable
        rw [hm.inVaddr] at e
        exact e
      · rw [load_slot hf hm' hi ha', slotRead, ite_eq_left hl]
        show some (readU64LE (write64 _ _ _) _) = _
        rw [read64_write64 _ _ _ (by rw [hm.inSize]; omega)]
      · intro j c hj hne hc
        rw [load_slot hf hm' hj hc, load_slot hf hm hj hc]
        unfold slotRead
        split
        · rename_i hjl
          show some (readU64LE (write64 _ _ _) _) = _
          rw [Trjitt.Compile.Weth.read_write_apart _ _ _ _ (inOff_apart hl hjl hne)]
        · rfl
    · have hm' := hm.writeStack (stOff sg i) v
      have fit : stOff sg i + 8 ≤ S := by unfold stOff; omega
      refine ⟨_, ?_, hm', ?_, ?_⟩
      · have e := store_stack (mem := mem) (stOff sg i) v (by rw [hm.stSize]; omega)
          (by rw [hm.stVaddr, toNat_stk]; omega) hm.stWritable
        rw [hm.stVaddr] at e
        exact e
      · rw [load_slot hf hm' hi ha', slotRead, ite_eq_right (by omega)]
        show some (readU64LE (write64 _ _ _) _) = _
        rw [read64_write64 _ _ _ (by rw [hm.stSize]; omega)]
      · intro j c hj hne hc
        rw [load_slot hf hm' hj hc, load_slot hf hm hj hc]
        unfold slotRead
        split
        · rfl
        · rename_i hjl
          rcases slotAddr_cell hc with ⟨hc', -⟩ | ⟨hc', -⟩
          · exact absurd hc' hjl
          show some (readU64LE (write64 _ _ _) _) = _
          rw [Trjitt.Compile.Weth.read_write_apart _ _ _ _ (by unfold stOff; omega)]

/-! ## The runtime's input for a cell instruction -/

open SolanaLift.Refine in
/-- An instruction of a cell program as the runtime holds it: two account positions, the second
    not repeating the first, resolving to the authority `aa` (no data) and the cell `ac` (the
    header and the cell words), with their keys; instruction data of `nargs` words.

    Discharged by the transaction (accounts, keys, data) and transaction loading (the positions
    resolve). -/
structure CellCall (sg : ProgSig) (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (ka kc : Svm.Pubkey)
    (aa ac : Svm.Account) : Prop where
  count : instr.accounts.size = 2
  fresh : ∀ i, i < 2 →
    Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none
  acc₀ : t.accounts[(instr.accounts.getD 0 default).indexInTxn]? = some aa
  acc₁ : t.accounts[(instr.accounts.getD 1 default).indexInTxn]? = some ac
  key₀ : t.keys[(instr.accounts.getD 0 default).indexInTxn]? = some ka
  key₁ : t.keys[(instr.accounts.getD 1 default).indexInTxn]? = some kc
  authSize : aa.data.size = 0
  cellSize : ac.data.size = cellDataLen sg
  ixSize : instr.data.size = 8 * sg.nargs

open SolanaLift.Refine in
/-- **The runtime serializes a cell instruction into the input `cellLayout` and `cellPre`
    read.** Under the aligned layout with copied data, for a program whose argument words end
    within an instruction's 16-bit offset: one writable region at offset 0 holding the whole
    buffer, under 4 GiB and holding at least the argument words; the account count `2`; the two
    records at `8` and `10344` (so the cell's data at `cellDataOff`); the instruction data's
    length at `ixLenOff sg` and the data after it. -/
theorem cell_input (sg : ProgSig) (hfit : (cellLayout sg).argOff + 8 * sg.nargs ≤ 32768)
    (cfg : Svm.SerializeCfg) (hc : cfg.vasAdjust = false) {t : Svm.TxnCtx}
    {instr : Svm.InstrInfo} {pk ka kc : Svm.Pubkey} {aa ac : Svm.Account}
    (prog : t.programKey? instr = some pk) (call : CellCall sg t instr ka kc aa ac) :
    ∃ sr, Svm.serializeParameters cfg t instr false = .ok sr ∧
      sr.inputRegions t instr = #[wholeInput sr.buffer] ∧
      sr.regions = #[wholeRegion sr.buffer.size] ∧
      (cellLayout sg).argOff + 8 * sg.nargs ≤ sr.buffer.size ∧ sr.buffer.size < 2 ^ 32 ∧
      sr.preLens = #[0, cellDataLen sg] ∧
      RecordAt sr.buffer 8 (instr.accounts.getD 0 default).isSigner ka aa ∧
      RecordAt sr.buffer 10344 (instr.accounts.getD 1 default).isSigner kc ac ∧
      readU64LE sr.buffer 0 = 2 ∧ readU64LE sr.buffer (ixLenOff sg) = UInt64.ofNat (8 * sg.nargs) ∧
      Seg sr.buffer (ixLenOff sg + 8) instr.data := by
  have hfit' := hfit
  simp only [cellLayout, ixLenOff, cellDataOff, cellDataLen] at hfit'
  have res : Resolves t instr := by
    intro i hi _
    rw [call.count] at hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact ⟨by rw [call.acc₀]; rfl, by rw [call.key₀]; rfl⟩
    · exact ⟨by rw [call.acc₁]; rfl, by rw [call.key₁]; rfl⟩
  obtain ⟨sr, ok, input, regions, buf, -, preSize, pre⟩ :=
    serialize_legacy cfg hc t instr pk (by rw [call.count]; decide) prog res
  have tailSize := legacyTail_size_le cfg.directAccountPointers t instr
  generalize legacyTail cfg.directAccountPointers t instr = tail at buf tailSize
  have r₀ : legacyRecord t instr 0 =
      fullRecord (instr.accounts.getD 0 default).isSigner (instr.accounts.getD 0 default).isWritable
        ka aa := by
    simp only [legacyRecord, call.fresh 0 (by decide), call.acc₀, call.key₀, Option.getD_some,
      fullRecord]
  have r₁ : legacyRecord t instr 1 =
      fullRecord (instr.accounts.getD 1 default).isSigner (instr.accounts.getD 1 default).isWritable
        kc ac := by
    simp only [legacyRecord, call.fresh 1 (by decide), call.acc₁, call.key₁, Option.getD_some,
      fullRecord]
  have recs : legacyRecords t instr 2 = legacyRecord t instr 0 ++ legacyRecord t instr 1 := by
    simp only [legacyRecords, ByteArray.empty_append]
  rw [call.count, recs, r₀, r₁] at buf
  have s₀ := fullRecord_size (instr.accounts.getD 0 default).isSigner
    (instr.accounts.getD 0 default).isWritable ka aa
  have s₁ := fullRecord_size (instr.accounts.getD 1 default).isSigner
    (instr.accounts.getD 1 default).isWritable kc ac
  rw [call.authSize, show Layout.aligned 0 = 0 from rfl] at s₀
  rw [call.cellSize, show Layout.aligned (cellDataLen sg) = cellDataLen sg by
    simp only [Layout.aligned, cellDataLen]; omega] at s₁
  have whole := Seg.refl sr.buffer
  rw [buf] at whole
  have ixS := whole.inl.inl.inr
  have ixLenS := whole.inl.inl.inl.inr
  have rec₁ := whole.inl.inl.inl.inl.inr.inr
  have rec₀ := whole.inl.inl.inl.inl.inr.inl
  have cntS := whole.inl.inl.inl.inl.inl
  simp only [ByteArray.size_append, u64le_size, s₀, s₁, Nat.zero_add] at ixS ixLenS rec₁ rec₀
  rw [← buf] at ixS ixLenS rec₁ rec₀ cntS
  have size : sr.buffer.size = ixLenOff sg + 8 + 8 * sg.nargs + 32 + tail.size := by
    rw [buf]
    simp only [ByteArray.size_append, u64le_size, s₀, s₁, Svm.Pubkey.size_eq, call.ixSize,
      ixLenOff, cellDataOff]
    omega
  rw [call.count] at tailSize
  simp only [ixLenOff, cellDataOff, cellDataLen] at size
  refine ⟨sr, ok, input, regions,
    by simp only [cellLayout, ixLenOff, cellDataOff, cellDataLen]; omega, by omega, ?_,
    recordAt (rec₀.at (by omega : _ = 8)), recordAt (rec₁.at (by omega : _ = 10344)), ?_, ?_,
    ixS.at (by simp only [ixLenOff, cellDataOff, cellDataLen]; omega)⟩
  · apply Array.ext
    · rw [preSize, call.count]; rfl
    · intro i h₁ h₂
      rw [preSize, call.count] at h₁
      have e := pre i (by rw [call.count]; exact h₁)
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [preSize, call.count]; exact h₁),
        Option.getD_some] at e
      rw [e]
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · simp only [legacyPreLen, call.fresh 0 (by decide), call.acc₀, Option.getD_some,
          call.authSize]; rfl
      · simp only [legacyPreLen, call.fresh 1 (by decide), call.acc₁, Option.getD_some,
          call.cellSize]; rfl
  · have := cntS.read64 0 (by rw [u64le_size]; omega)
    rw [Nat.add_zero, read64_u64le] at this
    exact this
  · have := (ixLenS.at (by simp only [ixLenOff, cellDataOff, cellDataLen]; omega :
      _ = ixLenOff sg)).read64 0 (by rw [u64le_size]; omega)
    rw [Nat.add_zero, read64_u64le, call.ixSize] at this
    exact this

/-! ## The runtime's start memory -/

/-- A 1-byte load inside the input region, above the stack, reads the input byte. -/
theorem load1_input {mem : GuestMem} (k : Nat) (hk : k + 1 ≤ mem.input.data.size)
    (hr : mem.input.vaddr.toNat + k < 2 ^ 64)
    (below : mem.stack.vaddr.toNat + mem.stack.data.size ≤ mem.input.vaddr.toNat) :
    mem.load .b1 (mem.input.vaddr + UInt64.ofNat k) = some (mem.input.data.get! k).toUInt64 := by
  have ha : (mem.input.vaddr + UInt64.ofNat k).toNat = mem.input.vaddr.toNat + k := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat']; omega
  have hs := Trjitt.Compile.Weth.offsetOf_below mem.stack (mem.input.vaddr + UInt64.ofNat k)
    (UInt64.ofNat 1) (by rw [ha]; omega) (by decide)
  unfold GuestMem.load
  simp only [show MemWidth.b1.bytes = UInt64.ofNat 1 from rfl,
    hs,
    offsetOf_of mem.input k 1 hk hr (by decide)]

/-- The stack of the runtime's start state: 4 KiB for a program without internal calls, at most
    128 KiB. -/
theorem scenario_stack (img : LoadedElf) (prog : VerifiedProgram) (b : ByteArray) (cu : Int64)
    (r2 : UInt64) :
    4096 ≤ (MainnetBench.scenarioVm img prog b cu r2).mem.stack.data.size ∧
      (MainnetBench.scenarioVm img prog b cu r2).mem.stack.data.size ≤ 131072 := by
  show 4096 ≤ (Sbpf.zeroByteArray _).size ∧ (Sbpf.zeroByteArray _).size ≤ 131072
  rw [Sbpf.zeroByteArray_size]
  split
  · omega
  · split <;> omega

/-- The runtime's start memory on the serialized input `b` is a memory of a cell operation's
    run, with the start state's stack. -/
theorem scenario_cellMem (sg : ProgSig) (img : LoadedElf) (prog : VerifiedProgram) (b : ByteArray)
    (cu : Int64) (r2 : UInt64) :
    CellMem sg b (MainnetBench.scenarioVm img prog b cu r2).mem.stack.data.size
      (MainnetBench.scenarioVm img prog b cu r2).mem :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl⟩

/-- The frame's needs on the start memory: the input `cell_input` describes, and scratch slots
    within the 4 KiB every start state's stack has. -/
theorem scenario_cellFits (sg : ProgSig) (img : LoadedElf) (prog : VerifiedProgram)
    (b : ByteArray) (cu : Int64) (r2 : UInt64) (n : Nat)
    (big : (cellLayout sg).argOff + 8 * sg.nargs ≤ b.size) (small : b.size < 2 ^ 32)
    (hn : 8 * (n - (sg.nargs + sg.ncells + 1)) ≤ 4096) :
    CellFits sg b (MainnetBench.scenarioVm img prog b cu r2).mem.stack.data.size n :=
  have hs := scenario_stack img prog b cu r2
  ⟨big, small, by omega, by omega⟩

/-! ## The checks, in account terms -/

theorem below_cell {sg : ProgSig} {b : ByteArray} {S : Nat} {mem : GuestMem}
    (hm : CellMem sg b S mem) (hS : S ≤ 2 ^ 32) :
    mem.stack.vaddr.toNat + mem.stack.data.size ≤ mem.input.vaddr.toNat := by
  rw [hm.stVaddr, hm.stSize, hm.inVaddr, toNat_stk, toNat_inp]; omega

theorem holds_is8 {sg : ProgSig} {b : ByteArray} {S : Nat} {mem : GuestMem}
    (hm : CellMem sg b S mem) (hS : S ≤ 2 ^ 32) (small : b.size < 2 ^ 32) {off : Nat}
    (hoff : off + 8 ≤ b.size) (v code : UInt64) :
    Pre.holds? mem 0x400000000 (.is .b8 off v code) = some (readU64LE mem.input.data off == v) := by
  have e := load_input (mem := mem) off (by rw [hm.inSize]; omega)
    (by rw [hm.inVaddr, toNat_inp]; omega) (below_cell hm hS)
  rw [hm.inVaddr] at e
  rw [Pre.holds?, e]
  rfl

theorem holds_is1 {sg : ProgSig} {b : ByteArray} {S : Nat} {mem : GuestMem}
    (hm : CellMem sg b S mem) (hS : S ≤ 2 ^ 32) (small : b.size < 2 ^ 32) {off : Nat}
    (hoff : off + 1 ≤ b.size) (v code : UInt64) :
    Pre.holds? mem 0x400000000 (.is .b1 off v code) =
      some ((mem.input.data.get! off).toUInt64 == v) := by
  have e := load1_input (mem := mem) off (by rw [hm.inSize]; omega)
    (by rw [hm.inVaddr, toNat_inp]; omega) (below_cell hm hS)
  rw [hm.inVaddr] at e
  rw [Pre.holds?, e]
  rfl

theorem holds_same {sg : ProgSig} {b : ByteArray} {S : Nat} {mem : GuestMem}
    (hm : CellMem sg b S mem) (hS : S ≤ 2 ^ 32) (small : b.size < 2 ^ 32) {o₁ o₂ : Nat}
    (h₁ : o₁ + 8 ≤ b.size) (h₂ : o₂ + 8 ≤ b.size) (code : UInt64) :
    Pre.holds? mem 0x400000000 (.same o₁ o₂ code) =
      some (readU64LE mem.input.data o₁ == readU64LE mem.input.data o₂) := by
  have e₁ := load_input (mem := mem) o₁ (by rw [hm.inSize]; omega)
    (by rw [hm.inVaddr, toNat_inp]; omega) (below_cell hm hS)
  have e₂ := load_input (mem := mem) o₂ (by rw [hm.inSize]; omega)
    (by rw [hm.inVaddr, toNat_inp]; omega) (below_cell hm hS)
  rw [hm.inVaddr] at e₁ e₂
  simp only [Pre.holds?, e₁, e₂]

/-- Every offset a check of a cell's program reads at is an instruction's 16-bit offset, for a
    class whose argument words end within one. -/
theorem cellPre_fits (sg : ProgSig) (hfit : (cellLayout sg).argOff + 8 * sg.nargs ≤ 32768) :
    ∀ q ∈ cellPre sg, q.fits := by
  simp only [cellLayout, ixLenOff, cellDataOff, cellDataLen] at hfit
  intro q hq
  simp only [cellPre, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (simp only [Pre.fits, ixLenOff, cellDataOff, cellDataLen] <;> omega)

open SolanaLift.Refine in
/-- **The ten checks of a cell's program, in account terms.** On a memory holding the input the
    runtime serializes for a `CellCall` (the facts `cell_input` returns), every check reads mapped
    memory, and the code of the first that fails is: none when account 0 signed and the cell's
    header is its key; `3` when account 0 did not sign; `8` when it signed and the header is
    another key. The other checks (two accounts, account 0's empty data, the cell not a
    duplicate, the cell's data length, the instruction's length) hold of every `CellCall`. -/
theorem cell_checks {sg : ProgSig} {b : ByteArray} {S : Nat} {mem : GuestMem}
    (hm : CellMem sg b S mem) (hd : mem.input.data = b) (hS : S ≤ 2 ^ 32)
    {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {ka kc : Svm.Pubkey} {aa ac : Svm.Account}
    (call : CellCall sg t instr ka kc aa ac)
    (big : (cellLayout sg).argOff + 8 * sg.nargs ≤ b.size) (small : b.size < 2 ^ 32)
    {s₁ : Bool} (R₀ : RecordAt b 8 (instr.accounts.getD 0 default).isSigner ka aa)
    (R₁ : RecordAt b 10344 s₁ kc ac) (cnt : readU64LE b 0 = 2)
    (ixLen : readU64LE b (ixLenOff sg) = UInt64.ofNat (8 * sg.nargs)) :
    (∀ q ∈ cellPre sg, (q.holds? mem 0x400000000).isSome) ∧
      preFail mem 0x400000000 (cellPre sg) =
        if (instr.accounts.getD 0 default).isSigner then
          (if Weth.holderOf ac.data = ka.bytes then none else some 8)
        else some 3 := by
  have big' := big
  simp only [cellLayout, ixLenOff, cellDataOff, cellDataLen] at big'
  have cs := call.cellSize
  unfold cellDataLen at cs
  generalize hs : (instr.accounts.getD 0 default).isSigner = s at R₀
  have h1 : (Pre.is .b8 0 2 2).holds? mem 0x400000000 = some true := by
    rw [holds_is8 hm hS small (by omega), hd, cnt]; rfl
  have h2 : (Pre.is .b1 9 1 3).holds? mem 0x400000000 = some s := by
    have e : b.get! 9 = if s then 1 else 0 := R₀.signer
    rw [holds_is1 hm hS small (by omega), hd, e]
    cases s <;> rfl
  have h3 : (Pre.is .b8 88 0 4).holds? mem 0x400000000 = some true := by
    have e : readU64LE b 88 = UInt64.ofNat aa.data.size := R₀.len
    rw [holds_is8 hm hS small (by omega), hd, e, call.authSize]; rfl
  have h4 : (Pre.is .b1 10344 0xff 5).holds? mem 0x400000000 = some true := by
    rw [holds_is1 hm hS small (by omega), hd, R₁.mark]; rfl
  have h5 : (Pre.is .b8 10424 (UInt64.ofNat (cellDataLen sg)) 6).holds? mem 0x400000000 =
      some true := by
    have e : readU64LE b 10424 = UInt64.ofNat ac.data.size := R₁.len
    rw [holds_is8 hm hS small (by omega), hd, e, call.cellSize]
    simp only [beq_self_eq_true]
  have h6 : (Pre.is .b8 (ixLenOff sg) (UInt64.ofNat (8 * sg.nargs)) 7).holds? mem 0x400000000 =
      some true := by
    rw [holds_is8 hm hS small (by simp only [ixLenOff, cellDataOff, cellDataLen]; omega), hd, ixLen]
    simp only [beq_self_eq_true]
  have key : ∀ i, i < 4 → ∀ o, o = 16 + 8 * i → ∀ o', o' = cellDataOff + 8 * i →
      (Pre.same o o' 8).holds? mem 0x400000000 =
        some (readU64LE ka.bytes (8 * i) == readU64LE ac.data (8 * i)) := by
    intro i hi o ho o' ho'
    have a : readU64LE b o = readU64LE ka.bytes (8 * i) := by
      rw [ho, show 16 + 8 * i = 8 + 8 + 8 * i by omega]; exact R₀.key (8 * i) (by omega)
    have c : readU64LE b o' = readU64LE ac.data (8 * i) := by
      rw [ho', show cellDataOff + 8 * i = 10344 + 88 + 8 * i by unfold cellDataOff; omega]
      exact R₁.dataSeg.read64 (8 * i) (by omega)
    rw [holds_same hm hS small (by omega) (by unfold cellDataOff at ho'; omega), hd, a, c]
  have h7 := key 0 (by decide) 16 rfl cellDataOff rfl
  have h8 := key 1 (by decide) 24 rfl (cellDataOff + 8) rfl
  have h9 := key 2 (by decide) 32 rfl (cellDataOff + 16) rfl
  have h10 := key 3 (by decide) 40 rfl (cellDataOff + 24) rfl
  simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul] at h7 h8 h9 h10
  refine ⟨fun q hq => ?_, ?_⟩
  · simp only [cellPre, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, Option.isSome_some]
  · have holder := Weth.holderOf_iff (d := ac.data) (by omega) ka
    have four : (∀ i, i < 4 → readU64LE ka.bytes (8 * i) = readU64LE ac.data (8 * i)) ↔
        (readU64LE ka.bytes 0 = readU64LE ac.data 0 ∧ readU64LE ka.bytes 8 = readU64LE ac.data 8 ∧
          readU64LE ka.bytes 16 = readU64LE ac.data 16 ∧
          readU64LE ka.bytes 24 = readU64LE ac.data 24) :=
      ⟨fun h => ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩,
        fun ⟨a₀, a₁, a₂, a₃⟩ i hi => by
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
          · exact a₀
          · exact a₁
          · exact a₂
          · exact a₃⟩
    simp only [cellPre, preFail, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, Pre.code,
      Option.some.injEq, beq_iff_eq, holder, four, ite_true]
    by_cases a₀ : readU64LE ka.bytes 0 = readU64LE ac.data 0 <;>
    by_cases a₁ : readU64LE ka.bytes 8 = readU64LE ac.data 8 <;>
    by_cases a₂ : readU64LE ka.bytes 16 = readU64LE ac.data 16 <;>
    by_cases a₃ : readU64LE ka.bytes 24 = readU64LE ac.data 24 <;>
    simp [a₀, a₁, a₂, a₃]

end SolanaLift.Compile.Bushel
