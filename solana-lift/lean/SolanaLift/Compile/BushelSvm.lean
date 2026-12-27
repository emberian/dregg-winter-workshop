import SolanaLift.Compile.Bushel
import SolanaLift.Compile.Principal
import SolanaLift.Compile.Weth

/-!
# A cell operation on the runtime's memory

`SolanaLift.Compile.Bushel.cellFun` keeps every slot of an operation in memory: the argument
words and the cells wherever its `Layout` puts them in the serialized input, the `letE` slots on
the stack. This module says what the operation may assume of the memory it runs on, for every
layout, and what the runtime serializes for a call on a cell.

* `SlotMem L b S`: the memories that hold the serialized input `b` at `0x400000000` except in
  the cell words of `L`, and a writable stack of `S` bytes at `0x200000000`. `slotFrame`: for a
  layout whose cell words lie inside the input, 8 bytes apart from each other and from every
  argument word (`SlotFits`), the first `n` slots are words of their own on those memories
  (`Frame`), for every `n` whose scratch slots fit the stack. Its two instances:
  `cellLayout_slotFits` (a cell's program) and `regLayout_slotFits` (the principal registry's,
  whose cells are in two accounts).
* `cell_input`: the runtime serializes a call on a cell (`CellCall`: the signer, its principal
  account, the cell, the Clock) into the buffer whose records are at the offsets
  `SolanaLift.Compile.Bushel` names (`CellBuf`).
* `cell_checks`: the code of the first check of `cellPre` that fails on the start memory is
  `callFail`, a function of the call's accounts and words: whether account `0` signed (`3`),
  whether the registry owns the principal account (`7`) and its key is the signer's (`8`),
  whether account `3` is the Clock (`13`), whether `caller` is the principal's word (`15`),
  whether the other context words are those of the principal's own authority (`16`), and
  whether `era` is the Clock's slot (`17`). The other checks hold of every `CellCall`.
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

theorem toNat_inp : (0x400000000 : UInt64).toNat = 0x400000000 := rfl
theorem toNat_stk : (0x200000000 : UInt64).toNat = 0x200000000 := rfl

/-! ## The frame of a layout -/

/-- The byte offset in the input of an argument word or a cell. -/
def inOff (sg : ProgSig) (L : Layout) (i : Nat) : Nat :=
  if i < sg.nargs then L.argOff i else L.cellOff (i - sg.nargs)

/-- The byte offset in the stack of a `letE` slot. -/
def stOff (sg : ProgSig) (i : Nat) : Nat := 8 * (i - (sg.nargs + sg.ncells + 1))

theorem slotAddr_at {sg : ProgSig} {L : Layout} {i : Nat} {a : UInt64}
    (hs : L.scratch = 0x200000000) (h : slotAddr sg L 0x400000000 i = some a) :
    (i < sg.nargs + sg.ncells ∧ a = 0x400000000 + UInt64.ofNat (inOff sg L i)) ∨
      (sg.nargs + sg.ncells < i ∧ a = 0x200000000 + UInt64.ofNat (stOff sg i)) := by
  unfold slotAddr loc at h
  unfold inOff stOff
  by_cases h₁ : i < sg.nargs
  · rw [ite_eq_left h₁] at h
    simp only [Option.some.injEq] at h
    exact .inl ⟨by omega, by rw [ite_eq_left h₁]; exact h.symm⟩
  · by_cases h₂ : i < sg.nargs + sg.ncells
    · rw [ite_eq_right h₁, ite_eq_left h₂] at h
      simp only [Option.some.injEq] at h
      exact .inl ⟨h₂, by rw [ite_eq_right h₁]; exact h.symm⟩
    · by_cases h₃ : i = sg.nargs + sg.ncells
      · rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_left h₃] at h
        cases h
      · rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃] at h
        simp only [Option.some.injEq] at h
        exact .inr ⟨by omega, by rw [← hs]; exact h.symm⟩

/-- The address of an argument word or a cell. -/
theorem slotAddr_inOff (sg : ProgSig) (L : Layout) {i : Nat} (hi : i < sg.nargs + sg.ncells) :
    slotAddr sg L 0x400000000 i = some (0x400000000 + UInt64.ofNat (inOff sg L i)) := by
  unfold slotAddr loc inOff
  by_cases h₁ : i < sg.nargs
  · rw [ite_eq_left h₁, ite_eq_left h₁]
  · rw [ite_eq_right h₁, ite_eq_left hi, ite_eq_right h₁]

/-- Byte `j` of the input is in a cell word of the layout. -/
def InCells (sg : ProgSig) (L : Layout) (j : Nat) : Prop :=
  ∃ c, c < sg.ncells ∧ L.cellOff c ≤ j ∧ j < L.cellOff c + 8

/-- The memories of an operation's run on the serialized input `b`: the input region at
    `0x400000000`, writable, of `b`'s size, holding `b` outside the cell words; a writable stack of
    `S` bytes at `0x200000000`. -/
structure SlotMem (sg : ProgSig) (L : Layout) (b : ByteArray) (S : Nat) (mem : GuestMem) :
    Prop where
  inVaddr : mem.input.vaddr = 0x400000000
  inWritable : mem.input.writable = true
  inSize : mem.input.data.size = b.size
  inKeep : ∀ j, ¬ InCells sg L j → mem.input.data.get! j = b.get! j
  stVaddr : mem.stack.vaddr = 0x200000000
  stWritable : mem.stack.writable = true
  stSize : mem.stack.data.size = S

/-- What the frame needs of a layout, the input and the stack: every argument word and cell inside
    the input, the cells 8 bytes apart from each other and from every argument word, the scratch
    slots at the stack. -/
structure SlotFits (sg : ProgSig) (L : Layout) (b : ByteArray) (S n : Nat) : Prop where
  args : ∀ i, i < sg.nargs → L.argOff i + 8 ≤ b.size
  cells : ∀ j, j < sg.ncells → L.cellOff j + 8 ≤ b.size
  cellsApart : ∀ j j', j < sg.ncells → j' < sg.ncells → j ≠ j' →
    L.cellOff j + 8 ≤ L.cellOff j' ∨ L.cellOff j' + 8 ≤ L.cellOff j
  argsApart : ∀ i j, i < sg.nargs → j < sg.ncells →
    L.argOff i + 8 ≤ L.cellOff j ∨ L.cellOff j + 8 ≤ L.argOff i
  small : b.size < 2 ^ 32
  stack : S ≤ 2 ^ 32
  scratchAt : L.scratch = 0x200000000
  scratch : 8 * (n - (sg.nargs + sg.ncells + 1)) ≤ S

/-- The word slot `i` holds in a memory of an operation's run. -/
def slotRead (sg : ProgSig) (L : Layout) (mem : GuestMem) (i : Nat) : UInt64 :=
  if i < sg.nargs + sg.ncells then readU64LE mem.input.data (inOff sg L i)
  else readU64LE mem.stack.data (stOff sg i)

variable {sg : ProgSig} {L : Layout} {b : ByteArray} {S n : Nat}

theorem SlotFits.inOff_fits (hf : SlotFits sg L b S n) {i : Nat} (hi : i < sg.nargs + sg.ncells) :
    inOff sg L i + 8 ≤ b.size := by
  unfold inOff
  split
  · exact hf.args i (by omega)
  · exact hf.cells _ (by omega)

theorem SlotMem.below {mem : GuestMem} (hm : SlotMem sg L b S mem) (hS : S ≤ 2 ^ 32) :
    mem.stack.vaddr.toNat + mem.stack.data.size ≤ mem.input.vaddr.toNat := by
  rw [hm.stVaddr, hm.stSize, hm.inVaddr, toNat_stk, toNat_inp]; omega

theorem SlotMem.load8 {mem : GuestMem} (hm : SlotMem sg L b S mem) (hS : S ≤ 2 ^ 32)
    (small : b.size < 2 ^ 32) {off : Nat} (hoff : off + 8 ≤ b.size) :
    mem.load .b8 (0x400000000 + UInt64.ofNat off) = some (readU64LE mem.input.data off) := by
  have e := load_input (mem := mem) off (by rw [hm.inSize]; omega)
    (by rw [hm.inVaddr, toNat_inp]; omega) (hm.below hS)
  rw [hm.inVaddr] at e
  exact e

theorem SlotMem.load1 {mem : GuestMem} (hm : SlotMem sg L b S mem) (hS : S ≤ 2 ^ 32)
    (small : b.size < 2 ^ 32) {off : Nat} (hoff : off + 1 ≤ b.size) :
    mem.load .b1 (0x400000000 + UInt64.ofNat off) = some (mem.input.data.get! off).toUInt64 := by
  have e := load1_input (mem := mem) off (by rw [hm.inSize]; omega)
    (by rw [hm.inVaddr, toNat_inp]; omega) (hm.below hS)
  rw [hm.inVaddr] at e
  exact e

theorem load_slot (hf : SlotFits sg L b S n) {mem : GuestMem} (hm : SlotMem sg L b S mem) {i : Nat}
    {a : UInt64} (hi : i < n) (ha : slotAddr sg L 0x400000000 i = some a) :
    mem.load .b8 a = some (slotRead sg L mem i) := by
  have hb := hf.small
  have hS := hf.stack
  have hsc := hf.scratch
  rcases slotAddr_at hf.scratchAt ha with ⟨hl, rfl⟩ | ⟨hl, rfl⟩
  · rw [hm.load8 hS hb (hf.inOff_fits hl), slotRead, ite_eq_left hl]
  · have e := load_stack (mem := mem) (stOff sg i) (by rw [hm.stSize]; unfold stOff; omega)
      (by rw [hm.stVaddr, toNat_stk]; unfold stOff; omega)
    rw [hm.stVaddr] at e
    rw [e, slotRead, ite_eq_right (by omega)]

theorem inOff_apart (hf : SlotFits sg L b S n) {i j : Nat} (hi₁ : sg.nargs ≤ i)
    (hi : i < sg.nargs + sg.ncells) (hj : j < sg.nargs + sg.ncells) (hne : j ≠ i) :
    inOff sg L i + 8 ≤ inOff sg L j ∨ inOff sg L j + 8 ≤ inOff sg L i := by
  unfold inOff
  rw [ite_eq_right (show ¬ i < sg.nargs by omega)]
  split
  · rename_i hj'
    rcases hf.argsApart j (i - sg.nargs) hj' (by omega) with h | h
    · exact .inr h
    · exact .inl h
  · exact hf.cellsApart _ _ (by omega) (by omega) (by omega)

theorem SlotMem.writeInput {mem : GuestMem} (hm : SlotMem sg L b S mem) (c : Nat) (v : UInt64)
    (hc : c < sg.ncells) :
    SlotMem sg L b S
      ({ mem with input := { mem.input with data := write64 mem.input.data (L.cellOff c) v } } :
        GuestMem) :=
  ⟨hm.inVaddr, hm.inWritable, by simp only [write64_size, hm.inSize], fun j hj => by
    have hout : ¬ (L.cellOff c ≤ j ∧ j < L.cellOff c + 8) := fun h => hj ⟨c, hc, h⟩
    simp only
    rw [write64_outside _ _ (by unfold within64; omega), hm.inKeep j hj],
    hm.stVaddr, hm.stWritable, hm.stSize⟩

theorem SlotMem.writeStack {mem : GuestMem} (hm : SlotMem sg L b S mem) (o : Nat) (v : UInt64) :
    SlotMem sg L b S
      ({ mem with stack := { mem.stack with data := write64 mem.stack.data o v } } : GuestMem) :=
  ⟨hm.inVaddr, hm.inWritable, hm.inSize, hm.inKeep, hm.stVaddr, hm.stWritable,
    by simp only [write64_size, hm.stSize]⟩

/-- **The first `n` slots of an operation are words of their own** on the memories of its run,
    for every layout whose cell words lie inside the input, 8 bytes apart from each other and from
    every argument word, and every `n` whose scratch slots fit the stack. -/
theorem slotFrame (hf : SlotFits sg L b S n) : Frame sg L 0x400000000 n (SlotMem sg L b S) where
  read mem hm i a hi ha := ⟨_, load_slot hf hm hi ha⟩
  write mem hm i a v hi hge ha := by
    have hb := hf.small
    have hS := hf.stack
    have hsc := hf.scratch
    have ha' := ha
    rcases slotAddr_at hf.scratchAt ha with ⟨hl, rfl⟩ | ⟨hl, rfl⟩
    · have fit := hf.inOff_fits hl
      have ioc : inOff sg L i = L.cellOff (i - sg.nargs) := by
        unfold inOff; rw [ite_eq_right (by omega)]
      have hm' := hm.writeInput (i - sg.nargs) v (by omega)
      rw [← ioc] at hm'
      refine ⟨_, ?_, hm', ?_, ?_⟩
      · have e := store_input (mem := mem) (inOff sg L i) v (by rw [hm.inSize]; omega)
          (by rw [hm.inVaddr, toNat_inp]; omega) (hm.below hS) hm.inWritable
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
          rw [Trjitt.Compile.Weth.read_write_apart _ _ _ _ (inOff_apart hf hge hl hjl hne)]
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
          rcases slotAddr_at hf.scratchAt hc with ⟨hc', -⟩ | ⟨hc', -⟩
          · exact absurd hc' hjl
          show some (readU64LE (write64 _ _ _) _) = _
          rw [Trjitt.Compile.Weth.read_write_apart _ _ _ _ (by unfold stOff; omega)]

/-- A cell's program: its argument words and cells are inside an input that holds the
    instruction data, and apart. -/
theorem cellLayout_slotFits (sg : ProgSig) {b : ByteArray} {S n : Nat}
    (big : argsOff sg + 8 * sg.nargs ≤ b.size) (small : b.size < 2 ^ 32) (hS : S ≤ 2 ^ 32)
    (hn : 8 * (n - (sg.nargs + sg.ncells + 1)) ≤ S) : SlotFits sg (cellLayout sg) b S n where
  args i hi := by
    simp only [cellLayout, argsOff, ixLenOff, clockRecOff, cellDataOff, cellDataLen] at *; omega
  cells j hj := by
    simp only [cellLayout, argsOff, ixLenOff, clockRecOff, cellDataOff, cellDataLen] at *; omega
  cellsApart j j' _ _ hne := by simp only [cellLayout]; omega
  argsApart i j _ hj := by
    simp only [cellLayout, argsOff, ixLenOff, clockRecOff, cellDataOff, cellDataLen]; omega
  small := small
  stack := hS
  scratchAt := rfl
  scratch := hn

/-- The registry's program: its argument words (the signer's key) and its cells (the root's
    counter, the principal account's five words) are inside an input that holds both accounts'
    records, and apart. -/
theorem regLayout_slotFits {b : ByteArray} {S n : Nat}
    (big : Principal.regIxLenOff ≤ b.size) (small : b.size < 2 ^ 32) (hS : S ≤ 2 ^ 32)
    (hn : 8 * (n - (Principal.regSg.nargs + Principal.regSg.ncells + 1)) ≤ S) :
    SlotFits Principal.regSg Principal.regLayout b S n where
  args i hi := by
    have hn : Principal.regSg.nargs = 4 := rfl
    have hb : Principal.regIxLenOff = 31064 := rfl
    rw [hn] at hi
    show 16 + 8 * i + 8 ≤ b.size
    omega
  cells j hj := by
    have hn : Principal.regSg.ncells = 6 := rfl
    have hb : Principal.regIxLenOff = 31064 := rfl
    rw [hn] at hj
    show (if j = 0 then 10432 else 20776 + 8 * (j - 1)) + 8 ≤ b.size
    split <;> omega
  cellsApart j j' hj hj' hne := by
    have hn : Principal.regSg.ncells = 6 := rfl
    rw [hn] at hj hj'
    show (if j = 0 then 10432 else 20776 + 8 * (j - 1)) + 8 ≤
        (if j' = 0 then 10432 else 20776 + 8 * (j' - 1)) ∨
      (if j' = 0 then 10432 else 20776 + 8 * (j' - 1)) + 8 ≤
        (if j = 0 then 10432 else 20776 + 8 * (j - 1))
    split <;> split <;> omega
  argsApart i j hi hj := by
    have hn : Principal.regSg.nargs = 4 := rfl
    rw [hn] at hi
    show 16 + 8 * i + 8 ≤ (if j = 0 then 10432 else 20776 + 8 * (j - 1)) ∨
      (if j = 0 then 10432 else 20776 + 8 * (j - 1)) + 8 ≤ 16 + 8 * i
    split <;> omega
  small := small
  stack := hS
  scratchAt := rfl
  scratch := hn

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

/-- The runtime's start memory on the serialized input `b` is a memory of an operation's run,
    with the start state's stack, for every layout. -/
theorem scenario_slotMem (sg : ProgSig) (L : Layout) (img : LoadedElf) (prog : VerifiedProgram)
    (b : ByteArray) (cu : Int64) (r2 : UInt64) :
    SlotMem sg L b (MainnetBench.scenarioVm img prog b cu r2).mem.stack.data.size
      (MainnetBench.scenarioVm img prog b cu r2).mem :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl⟩

/-- A cell's program reaches every slot and check from its base register, for a class whose
    argument words end within 64 KiB of the input. -/
theorem cellLayout_fits (sg : ProgSig) (n : Nat) (hfit : argsOff sg + 8 * sg.nargs ≤ 65536)
    (hn : 8 * (n - (sg.nargs + sg.ncells + 1)) ≤ 32768) : (cellLayout sg).fits sg n := by
  simp only [argsOff, ixLenOff, clockRecOff, cellDataOff, cellDataLen] at hfit
  refine ⟨fun i hi => ?_, fun j hj => ?_, hn⟩ <;>
    simp only [Layout.reach, cellLayout, argsOff, ixLenOff, clockRecOff, cellDataOff,
      cellDataLen] <;> omega

/-! ## Words and addresses as bytes -/

/-- The little-endian bytes of a list of 64-bit words, eight per word. -/
def wordBytes : List Word → ByteArray
  | [] => ByteArray.empty
  | w :: ws => Svm.Bytes.u64le (UInt64.ofBitVec w).toNat ++ wordBytes ws

open SolanaLift.Refine in
theorem wordBytes_size : ∀ ws : List Word, (wordBytes ws).size = 8 * ws.length
  | [] => rfl
  | w :: ws => by
    simp only [wordBytes, ByteArray.size_append, u64le_size, wordBytes_size ws, List.length_cons]
    omega

open SolanaLift.Refine in
theorem wordBytes_read : ∀ (ws : List Word) (i : Nat), i < ws.length →
    readU64LE (wordBytes ws) (8 * i) = UInt64.ofBitVec (ws.getD i 0)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | w :: ws, 0, _ => by
    have e := (Seg.refl (wordBytes (w :: ws))).inl.read64 0 (by rw [u64le_size]; omega)
    simp only [wordBytes] at e
    rw [Nat.add_zero, read64_u64le, UInt64.ofNat_toNat] at e
    exact e
  | w :: ws, i + 1, h => by
    have e := (Seg.refl (wordBytes (w :: ws))).inr.read64 (8 * i)
      (by rw [wordBytes_size]; simp only [List.length_cons] at h; omega)
    simp only [wordBytes, u64le_size] at e
    rw [show 0 + 8 + 8 * i = 8 * (i + 1) by omega,
      wordBytes_read ws i (by simp only [List.length_cons] at h; omega)] at e
    exact e

theorem ofBitVec_inj {x y : Word} : UInt64.ofBitVec x = UInt64.ofBitVec y ↔ x = y :=
  ⟨fun h => by simpa using congrArg UInt64.toBitVec h, fun h => by rw [h]⟩

/-- The first 32 bytes of `x` as an address: four little-endian words. -/
def bytesAddr (x : ByteArray) : Addr :=
  ⟨readU64LE x 0, readU64LE x 8, readU64LE x 16, readU64LE x 24⟩

/-- A key as an address: its four little-endian words. -/
def keyAddr (k : Svm.Pubkey) : Addr := bytesAddr k.bytes

theorem bytesAddr_iff (x : ByteArray) (y : Addr) :
    bytesAddr x = y ↔ readU64LE x 0 = y.a ∧ readU64LE x 8 = y.b ∧ readU64LE x 16 = y.c ∧
      readU64LE x 24 = y.d := by
  cases y
  simp only [bytesAddr, Addr.mk.injEq]

/-! ## The runtime's input for a call on a cell -/

/-- The offsets of a call on a cell, as numbers. -/
theorem cell_offs (sg : ProgSig) :
    signerKeyOff = 16 ∧ prRecOff = 10344 ∧ prDataOff = 10432 ∧ cellRecOff = 20720 ∧
      cellDataOff = 20808 ∧ cellDataLen sg = 8 * sg.ncells ∧
      clockRecOff sg = 31056 + 8 * sg.ncells ∧ ixLenOff sg = 41432 + 8 * sg.ncells ∧
      argsOff sg = 41440 + 8 * sg.ncells := by
  unfold signerKeyOff prDataOff argsOff ixLenOff clockRecOff cellDataOff cellRecOff prRecOff
    cellDataLen
  omega

open SolanaLift.Refine in
/-- A call on a cell as the runtime holds it: four account positions, none repeating an earlier
    one, resolving to the signer `aa` (no data), its principal account `pa` (40 bytes), the cell
    `ac` (the class's words) and the Clock account `ck` (40 bytes), with their keys; instruction
    data of `nargs` words.

    Discharged by the transaction (accounts, keys, data) and transaction loading (the positions
    resolve). -/
structure CellCall (sg : ProgSig) (t : Svm.TxnCtx) (instr : Svm.InstrInfo)
    (ka kp kc kk : Svm.Pubkey) (aa pa ac ck : Svm.Account) : Prop where
  count : instr.accounts.size = 4
  fresh : ∀ i, i < 4 →
    Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none
  acc₀ : t.accounts[(instr.accounts.getD 0 default).indexInTxn]? = some aa
  acc₁ : t.accounts[(instr.accounts.getD 1 default).indexInTxn]? = some pa
  acc₂ : t.accounts[(instr.accounts.getD 2 default).indexInTxn]? = some ac
  acc₃ : t.accounts[(instr.accounts.getD 3 default).indexInTxn]? = some ck
  key₀ : t.keys[(instr.accounts.getD 0 default).indexInTxn]? = some ka
  key₁ : t.keys[(instr.accounts.getD 1 default).indexInTxn]? = some kp
  key₂ : t.keys[(instr.accounts.getD 2 default).indexInTxn]? = some kc
  key₃ : t.keys[(instr.accounts.getD 3 default).indexInTxn]? = some kk
  signerSize : aa.data.size = 0
  principalSize : pa.data.size = 40
  cellSize : ac.data.size = cellDataLen sg
  clockSize : ck.data.size = 40
  ixSize : instr.data.size = 8 * sg.nargs

open SolanaLift.Refine in
/-- The serialized input of a call on a cell: the account count, the four records at the offsets
    `SolanaLift.Compile.Bushel` names, the instruction data's length and the data. -/
structure CellBuf (sg : ProgSig) (b : ByteArray) (instr : Svm.InstrInfo)
    (ka kp kc kk : Svm.Pubkey) (aa pa ac ck : Svm.Account) : Prop where
  big : argsOff sg + 8 * sg.nargs ≤ b.size
  small : b.size < 2 ^ 32
  r₀ : RecordAt b 8 (instr.accounts.getD 0 default).isSigner ka aa
  r₁ : RecordAt b prRecOff (instr.accounts.getD 1 default).isSigner kp pa
  r₂ : RecordAt b cellRecOff (instr.accounts.getD 2 default).isSigner kc ac
  r₃ : RecordAt b (clockRecOff sg) (instr.accounts.getD 3 default).isSigner kk ck
  cnt : readU64LE b 0 = 4
  ixLen : readU64LE b (ixLenOff sg) = UInt64.ofNat (8 * sg.nargs)
  ix : Seg b (argsOff sg) instr.data

open SolanaLift.Refine in
/-- **The runtime serializes a call on a cell into the input `cellLayout` and `cellPre` read.**
    Under the aligned layout with copied data: one writable region at offset 0 holding the whole
    buffer, under 4 GiB (for a class whose argument words end within 64 KiB); the data lengths `0, 40, cellDataLen sg, 40`; and `CellBuf`. -/
theorem cell_input (sg : ProgSig) (hfit : argsOff sg + 8 * sg.nargs ≤ 65536)
    (cfg : Svm.SerializeCfg) (hc : cfg.vasAdjust = false)
    {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {pk ka kp kc kk : Svm.Pubkey}
    {aa pa ac ck : Svm.Account} (prog : t.programKey? instr = some pk)
    (call : CellCall sg t instr ka kp kc kk aa pa ac ck) :
    ∃ sr, Svm.serializeParameters cfg t instr false = .ok sr ∧
      sr.inputRegions t instr = #[wholeInput sr.buffer] ∧
      sr.regions = #[wholeRegion sr.buffer.size] ∧
      sr.preLens = #[0, 40, cellDataLen sg, 40] ∧
      CellBuf sg sr.buffer instr ka kp kc kk aa pa ac ck := by
  have res : Resolves t instr := by
    intro i hi _
    rw [call.count] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact ⟨by rw [call.acc₀]; rfl, by rw [call.key₀]; rfl⟩
    · exact ⟨by rw [call.acc₁]; rfl, by rw [call.key₁]; rfl⟩
    · exact ⟨by rw [call.acc₂]; rfl, by rw [call.key₂]; rfl⟩
    · exact ⟨by rw [call.acc₃]; rfl, by rw [call.key₃]; rfl⟩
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
        kp pa := by
    simp only [legacyRecord, call.fresh 1 (by decide), call.acc₁, call.key₁, Option.getD_some,
      fullRecord]
  have r₂ : legacyRecord t instr 2 =
      fullRecord (instr.accounts.getD 2 default).isSigner (instr.accounts.getD 2 default).isWritable
        kc ac := by
    simp only [legacyRecord, call.fresh 2 (by decide), call.acc₂, call.key₂, Option.getD_some,
      fullRecord]
  have r₃ : legacyRecord t instr 3 =
      fullRecord (instr.accounts.getD 3 default).isSigner (instr.accounts.getD 3 default).isWritable
        kk ck := by
    simp only [legacyRecord, call.fresh 3 (by decide), call.acc₃, call.key₃, Option.getD_some,
      fullRecord]
  have recs : legacyRecords t instr 4 = legacyRecord t instr 0 ++ legacyRecord t instr 1 ++
      legacyRecord t instr 2 ++ legacyRecord t instr 3 := by
    simp only [legacyRecords, ByteArray.empty_append]
  rw [call.count, recs, r₀, r₁, r₂, r₃] at buf
  have s₀ := fullRecord_size (instr.accounts.getD 0 default).isSigner
    (instr.accounts.getD 0 default).isWritable ka aa
  have s₁ := fullRecord_size (instr.accounts.getD 1 default).isSigner
    (instr.accounts.getD 1 default).isWritable kp pa
  have s₂ := fullRecord_size (instr.accounts.getD 2 default).isSigner
    (instr.accounts.getD 2 default).isWritable kc ac
  have s₃ := fullRecord_size (instr.accounts.getD 3 default).isSigner
    (instr.accounts.getD 3 default).isWritable kk ck
  rw [call.signerSize, show Layout.aligned 0 = 0 from rfl] at s₀
  rw [call.principalSize, show Layout.aligned 40 = 40 from rfl] at s₁
  rw [call.cellSize, show Layout.aligned (cellDataLen sg) = cellDataLen sg by
    simp only [Layout.aligned, cellDataLen]; omega] at s₂
  rw [call.clockSize, show Layout.aligned 40 = 40 from rfl] at s₃
  have whole := Seg.refl sr.buffer
  rw [buf] at whole
  have ixS := whole.inl.inl.inr
  have ixLenS := whole.inl.inl.inl.inr
  have recS := whole.inl.inl.inl.inl.inr
  have rec₃ := recS.inr
  have rec₂ := recS.inl.inr
  have rec₁ := recS.inl.inl.inr
  have rec₀ := recS.inl.inl.inl
  have cntS := whole.inl.inl.inl.inl.inl
  simp only [ByteArray.size_append, u64le_size, s₀, s₁, s₂, s₃, Nat.zero_add] at ixS ixLenS rec₃ rec₂ rec₁ rec₀
  rw [← buf] at ixS ixLenS rec₃ rec₂ rec₁ rec₀ cntS
  have o := cell_offs sg
  have size : sr.buffer.size = ixLenOff sg + 8 + 8 * sg.nargs + 32 + tail.size := by
    rw [buf]
    simp only [ByteArray.size_append, u64le_size, s₀, s₁, s₂, s₃, Svm.Pubkey.size_eq, call.ixSize]
    omega
  rw [call.count] at tailSize
  refine ⟨sr, ok, input, regions, ?_, ⟨by omega, by omega, recordAt (rec₀.at (by omega)),
    recordAt (rec₁.at (by omega)), recordAt (rec₂.at (by omega)), recordAt (rec₃.at (by omega)),
    ?_, ?_, ixS.at (by omega)⟩⟩
  · apply Array.ext
    · rw [preSize, call.count]; rfl
    · intro i h₁ h₂
      rw [preSize, call.count] at h₁
      have e := pre i (by rw [call.count]; exact h₁)
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [preSize, call.count]; exact h₁),
        Option.getD_some] at e
      rw [e]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · simp only [legacyPreLen, call.fresh 0 (by decide), call.acc₀, Option.getD_some,
          call.signerSize]; rfl
      · simp only [legacyPreLen, call.fresh 1 (by decide), call.acc₁, Option.getD_some,
          call.principalSize]; rfl
      · simp only [legacyPreLen, call.fresh 2 (by decide), call.acc₂, Option.getD_some,
          call.cellSize]; rfl
      · simp only [legacyPreLen, call.fresh 3 (by decide), call.acc₃, Option.getD_some,
          call.clockSize]; rfl
  · have := cntS.read64 0 (by rw [u64le_size]; omega)
    rw [Nat.add_zero, read64_u64le] at this
    exact this
  · have := (ixLenS.at (by omega : _ = ixLenOff sg)).read64 0 (by rw [u64le_size]; omega)
    rw [Nat.add_zero, read64_u64le, call.ixSize] at this
    exact this

/-! ## Checks on a memory of the run -/

/-- Every byte a comparison reads is inside an input of `n` bytes, at widths 1 and 8. -/
def Chk.inBuf (n : Nat) : Chk → Prop
  | .is .b1 off _ _ => off + 1 ≤ n
  | .is .b8 off _ _ => off + 8 ≤ n
  | .is _ _ _ _ => False
  | .same o₁ o₂ _ => o₁ + 8 ≤ n ∧ o₂ + 8 ≤ n

def Pre.inBuf (n : Nat) : Pre → Prop
  | .chk c => c.inBuf n
  | .unlessZero off cs => off + 8 ≤ n ∧ ∀ c ∈ cs, c.inBuf n

theorem chk_mapped {mem : GuestMem} (hm : SlotMem sg L b S mem) (hS : S ≤ 2 ^ 32)
    (small : b.size < 2 ^ 32) : ∀ c : Chk, c.inBuf b.size → (c.holds? mem 0x400000000).isSome
  | .is .b1 _ _ _, h => by rw [Chk.holds?, hm.load1 hS small h]; rfl
  | .is .b8 _ _ _, h => by rw [Chk.holds?, hm.load8 hS small h]; rfl
  | .is .b2 _ _ _, h => h.elim
  | .is .b4 _ _ _, h => h.elim
  | .same _ _ _, h => by
    simp only [Chk.holds?, hm.load8 hS small h.1, hm.load8 hS small h.2, Option.isSome_some]

theorem pre_mapped {mem : GuestMem} (hm : SlotMem sg L b S mem) (hS : S ≤ 2 ^ 32)
    (small : b.size < 2 ^ 32) : ∀ q : Pre, q.inBuf b.size → q.mapped mem 0x400000000
  | .chk c, h => chk_mapped hm hS small c h
  | .unlessZero _ _, h =>
    ⟨by rw [hm.load8 hS small h.1]; rfl, fun c hc => chk_mapped hm hS small c (h.2 c hc)⟩

theorem fail_is8 {mem : GuestMem} (hm : SlotMem sg L b S mem) (hS : S ≤ 2 ^ 32)
    (small : b.size < 2 ^ 32) {off : Nat} (hoff : off + 8 ≤ b.size) (v code : UInt64) :
    Pre.fail mem 0x400000000 (.chk (.is .b8 off v code)) =
      if readU64LE mem.input.data off = v then none else some code := by
  simp only [Pre.fail, chkFail, Chk.holds?, hm.load8 hS small hoff, Option.map_some,
    Option.some.injEq, beq_iff_eq, Chk.code]

theorem fail_is1 {mem : GuestMem} (hm : SlotMem sg L b S mem) (hS : S ≤ 2 ^ 32)
    (small : b.size < 2 ^ 32) {off : Nat} (hoff : off + 1 ≤ b.size) (v code : UInt64) :
    Pre.fail mem 0x400000000 (.chk (.is .b1 off v code)) =
      if (mem.input.data.get! off).toUInt64 = v then none else some code := by
  simp only [Pre.fail, chkFail, Chk.holds?, hm.load1 hS small hoff, Option.map_some,
    Option.some.injEq, beq_iff_eq, Chk.code]

theorem fail_same {mem : GuestMem} (hm : SlotMem sg L b S mem) (hS : S ≤ 2 ^ 32)
    (small : b.size < 2 ^ 32) {o₁ o₂ : Nat} (h₁ : o₁ + 8 ≤ b.size) (h₂ : o₂ + 8 ≤ b.size)
    (code : UInt64) :
    Pre.fail mem 0x400000000 (.chk (.same o₁ o₂ code)) =
      if readU64LE mem.input.data o₁ = readU64LE mem.input.data o₂ then none else some code := by
  simp only [Pre.fail, chkFail, Chk.holds?, hm.load8 hS small h₁, hm.load8 hS small h₂,
    Option.some.injEq, beq_iff_eq, Chk.code]

theorem preFail_none {mem : GuestMem} {inp : UInt64} {q : Pre} {qs : List Pre}
    (h : q.fail mem inp = none) : preFail mem inp (q :: qs) = preFail mem inp qs := by
  simp only [preFail, h]

theorem preFail_if {mem : GuestMem} {inp : UInt64} {q : Pre} {qs : List Pre} {c : UInt64}
    {P : Prop} [Decidable P] (h : q.fail mem inp = if P then none else some c) :
    preFail mem inp (q :: qs) = if P then preFail mem inp qs else some c := by
  simp only [preFail, h]
  by_cases a : P <;> simp [a]

/-- Four checks with one code fail together: the first that fails gives the code. -/
theorem preFail_group4 {mem : GuestMem} {inp : UInt64} {q₀ q₁ q₂ q₃ : Pre} {qs : List Pre}
    {c : UInt64} {P P₀ P₁ P₂ P₃ : Prop} [Decidable P] [Decidable P₀] [Decidable P₁]
    [Decidable P₂] [Decidable P₃] (hP : P ↔ P₀ ∧ P₁ ∧ P₂ ∧ P₃)
    (h₀ : q₀.fail mem inp = if P₀ then none else some c)
    (h₁ : q₁.fail mem inp = if P₁ then none else some c)
    (h₂ : q₂.fail mem inp = if P₂ then none else some c)
    (h₃ : q₃.fail mem inp = if P₃ then none else some c) :
    preFail mem inp (q₀ :: q₁ :: q₂ :: q₃ :: qs) = if P then preFail mem inp qs else some c := by
  simp only [preFail, h₀, h₁, h₂, h₃]
  by_cases a₀ : P₀ <;> by_cases a₁ : P₁ <;> by_cases a₂ : P₂ <;> by_cases a₃ : P₃ <;>
    simp [a₀, a₁, a₂, a₃, hP]

/-! ## The checks of a cell's program, in account terms -/

/-- **The code of the first check of a cell's program that fails**, in terms of the call: whether
    account `0` signed (`3`); whether the registry `reg` owns the principal account (`7`); whether
    the principal account's key `pkey` is the signer's key `ka` (`8`); whether account `3`'s key
    `kk` is the Clock's (`13`); whether `caller` (word `1` of the call `ws`) is the principal's
    word `p` (`15`); whether `actor` (word `2`) is `caller`, `floor` (word `3`) is `0`, `ceil`
    (word `4`) is `2^64 - 1` and `co` (word `7`) is `0` (`16`); whether `era` (word `5`) is the
    Clock's slot `slot` (`17`). `none` when all hold. -/
def callFail (reg : Addr) (signed : Bool) (ka owner kk : Svm.Pubkey) (pkey : ByteArray)
    (p slot : Word) (ws : List Word) : Option UInt64 :=
  if signed = true then
    if keyAddr owner = reg then
      if pkey = ka.bytes then
        if keyAddr kk = clockAddr then
          if ws.getD 1 0 = p then
            if ws.getD 2 0 = ws.getD 1 0 ∧ ws.getD 3 0 = 0 ∧ ws.getD 4 0 = Kit.maxW ∧
                ws.getD 7 0 = 0 then
              if ws.getD 5 0 = slot then none else some 17
            else some 16
          else some 15
        else some 13
      else some 8
    else some 7
  else some 3

set_option maxRecDepth 8000 in
/-- The generated comparisons read at most the serialized argument prefix.
Prove this once for both the memory and the instruction-offset obligations. -/
theorem cellPre_comparisons (reg : Addr) (sg : ProgSig) (h8 : 8 ≤ sg.nargs) :
    ∀ q ∈ cellPre reg sg, ∃ c : Chk, q = .chk c ∧ c.inBuf (argsOff sg + 8 * sg.nargs) := by
  have o := cell_offs sg
  intro q hq
  simp only [cellPre, isAddr, sameAddr, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals refine ⟨_, rfl, ?_⟩
  all_goals simp only [Chk.inBuf]
  all_goals (repeat' apply And.intro) <;> omega

theorem Chk.inBuf_mono {n m : Nat} {c : Chk} (h : c.inBuf n) (le : n ≤ m) : c.inBuf m := by
  cases c with
  | is w off v code => cases w <;> simp only [Chk.inBuf] at * <;> omega
  | same => exact ⟨Nat.le_trans h.1 le, Nat.le_trans h.2 le⟩

/-- The cell base sits at byte 32768. Every comparison that fits in the first
65536 bytes is reachable using signed 16-bit offsets. -/
theorem Chk.fits_cell_of_inBuf {n : Nat} {c : Chk} (sg : ProgSig) (h : c.inBuf n) (le : n ≤ 65536) :
    c.fits (cellLayout sg) := by
  have reach : ∀ off : Nat, off < n → (cellLayout sg).reach off := by
    intro off ho
    simp only [Layout.reach, cellLayout]
    omega
  cases c with
  | is w off v code =>
    exact reach off (by cases w <;> simp only [Chk.inBuf] at h <;> omega)
  | same a b code =>
    simp only [Chk.inBuf] at h
    exact ⟨reach a (by omega), reach b (by omega)⟩

theorem cellPre_inBuf (reg : Addr) (sg : ProgSig) {b : ByteArray}
    (big : argsOff sg + 8 * sg.nargs ≤ b.size) (h8 : 8 ≤ sg.nargs) :
    ∀ q ∈ cellPre reg sg, q.inBuf b.size := by
  intro q hq
  obtain ⟨c, rfl, hc⟩ := cellPre_comparisons reg sg h8 q hq
  exact Chk.inBuf_mono hc big

theorem cellPre_fits (reg : Addr) (sg : ProgSig) (hfit : argsOff sg + 8 * sg.nargs ≤ 65536)
    (h8 : 8 ≤ sg.nargs) : ∀ q ∈ cellPre reg sg, q.fits (cellLayout sg) := by
  intro q hq
  obtain ⟨c, rfl, hc⟩ := cellPre_comparisons reg sg h8 q hq
  exact Chk.fits_cell_of_inBuf sg hc hfit

set_option maxRecDepth 8000 in
open SolanaLift.Refine in
/-- **The checks of a cell's program, in account terms.** On a memory holding the input the
    runtime serializes for a `CellCall` (`cell_input`), with the call's words `ws`, the
    principal account's data its key `pkey` then its word `p`, and the Clock account's data
    beginning with the slot `slot`: every check reads mapped memory, and the code of the first
    that fails is `callFail`. -/
theorem cell_checks (reg : Addr) {b : ByteArray} {S : Nat} {mem : GuestMem}
    (hm : SlotMem sg (cellLayout sg) b S mem) (hd : mem.input.data = b) (hS : S ≤ 2 ^ 32)
    {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {ka kp kc kk : Svm.Pubkey}
    {aa pa ac ck : Svm.Account} (call : CellCall sg t instr ka kp kc kk aa pa ac ck)
    (cb : CellBuf sg b instr ka kp kc kk aa pa ac ck) (h8 : 8 ≤ sg.nargs)
    (ws : List Word) (hws : ws.length = sg.nargs) (hix : instr.data = wordBytes ws)
    (pkey : ByteArray) (p : Word) (hpk : pkey.size = 32) (hpd : pa.data = pkey ++ wordBytes [p])
    (slot : Word) (rest : ByteArray) (hck : ck.data = wordBytes [slot] ++ rest) :
    (∀ q ∈ cellPre reg sg, q.mapped mem 0x400000000) ∧
      preFail mem 0x400000000 (cellPre reg sg) =
        callFail reg (instr.accounts.getD 0 default).isSigner ka pa.owner kk pkey p slot ws := by
  have big := cb.big
  have small := cb.small
  have o := cell_offs sg
  refine ⟨fun q hq => pre_mapped hm hS small q (cellPre_inBuf reg sg big h8 q hq), ?_⟩
  have R₀ := cb.r₀
  generalize hs : (instr.accounts.getD 0 default).isSigner = s at R₀ ⊢
  -- The words of the call.
  have arg : ∀ i, i < 8 → readU64LE b (argsOff sg + 8 * i) = UInt64.ofBitVec (ws.getD i 0) :=
    fun i hi => by
      rw [cb.ix.read64 (8 * i) (by rw [call.ixSize]; omega), hix,
        wordBytes_read _ _ (by rw [hws]; omega)]
  have a1 := arg 1 (by decide)
  have a2 := arg 2 (by decide)
  have a3 := arg 3 (by decide)
  have a4 := arg 4 (by decide)
  have a5 := arg 5 (by decide)
  have a7 := arg 7 (by decide)
  simp only [Nat.mul_one, Nat.reduceMul] at a1 a2 a3 a4 a5 a7
  have pw : readU64LE b (prDataOff + 32) = UInt64.ofBitVec p := by
    have e := cb.r₁.dataSeg.read64 32 (by rw [call.principalSize]; omega)
    rw [hpd] at e
    have e' := (Seg.refl (pkey ++ wordBytes [p])).inr.read64 0
      (by rw [wordBytes_size]; simp)
    simp only [hpk, Nat.add_zero, Nat.zero_add] at e'
    rw [show prDataOff + 32 = prRecOff + 88 + 32 from rfl, e, e',
      show (0 : Nat) = 8 * 0 from rfl, wordBytes_read _ _ (by simp)]
    rfl
  have sw : readU64LE b (clockRecOff sg + 88) = UInt64.ofBitVec slot := by
    have e := cb.r₃.dataSeg.read64 0 (by rw [call.clockSize]; omega)
    rw [hck, Nat.add_zero] at e
    have e' := (Seg.refl (wordBytes [slot] ++ rest)).inl.read64 0 (by rw [wordBytes_size]; simp)
    simp only [Nat.add_zero] at e'
    rw [e, e', show (0 : Nat) = 8 * 0 from rfl, wordBytes_read _ _ (by simp)]
    rfl
  have hhold : Weth.holderOf pa.data = pkey := by
    have e := (Seg.refl (pkey ++ wordBytes [p])).inl.extract
    rw [Nat.zero_add, hpk] at e
    rw [hpd]
    exact e
  -- Each check.
  have fb : ∀ off, off + 8 ≤ b.size → ∀ v code : UInt64,
      Pre.fail mem 0x400000000 (.chk (.is .b8 off v code)) =
        if readU64LE b off = v then none else some code := fun off h v code => by
    rw [fail_is8 hm hS small h, hd]
  have f1 : ∀ off, off + 1 ≤ b.size → ∀ v code : UInt64,
      Pre.fail mem 0x400000000 (.chk (.is .b1 off v code)) =
        if (b.get! off).toUInt64 = v then none else some code := fun off h v code => by
    rw [fail_is1 hm hS small h, hd]
  have fs : ∀ o₁ o₂, o₁ + 8 ≤ b.size → o₂ + 8 ≤ b.size → ∀ code : UInt64,
      Pre.fail mem 0x400000000 (.chk (.same o₁ o₂ code)) =
        if readU64LE b o₁ = readU64LE b o₂ then none else some code := fun o₁ o₂ h₁ h₂ code => by
    rw [fail_same hm hS small h₁ h₂, hd]
  have q2 : Pre.fail mem 0x400000000 (.chk (.is .b8 0 4 2)) = none := by
    rw [fb 0 (by omega), cb.cnt]; rfl
  have q3 : Pre.fail mem 0x400000000 (.chk (.is .b1 9 1 3)) =
      if s = true then none else some 3 := by
    have e : b.get! 9 = if s then 1 else 0 := R₀.signer
    rw [f1 9 (by omega), e]
    cases s <;> rfl
  have q4 : Pre.fail mem 0x400000000 (.chk (.is .b8 88 0 4)) = none := by
    have e : readU64LE b 88 = UInt64.ofNat aa.data.size := R₀.len
    rw [fb 88 (by omega), e, call.signerSize]; rfl
  have q5 : Pre.fail mem 0x400000000 (.chk (.is .b1 prRecOff 0xff 5)) = none := by
    rw [f1 _ (by omega), cb.r₁.mark]; rfl
  have q6 : Pre.fail mem 0x400000000 (.chk (.is .b8 (prRecOff + 80) 40 6)) = none := by
    rw [fb _ (by omega), cb.r₁.len, call.principalSize]; rfl
  have q7 : ∀ i, i < 4 → ∀ v : UInt64,
      Pre.fail mem 0x400000000 (.chk (.is .b8 (prRecOff + 40 + 8 * i) v 7)) =
        if readU64LE pa.owner.bytes (8 * i) = v then none else some 7 := fun i hi v => by
    rw [fb _ (by omega), cb.r₁.owner (8 * i) (by omega)]
  have q8 : ∀ i o₁ o₂, i < 4 → o₁ = signerKeyOff + 8 * i → o₂ = prDataOff + 8 * i →
      Pre.fail mem 0x400000000 (.chk (.same o₁ o₂ 8)) =
        if readU64LE ka.bytes (8 * i) = readU64LE pa.data (8 * i) then none else some 8 :=
    fun i o₁ o₂ hi h₁ h₂ => by
      subst h₁ h₂
      rw [fs _ _ (by omega) (by omega),
        show signerKeyOff + 8 * i = 8 + 8 + 8 * i by omega,
        R₀.key (8 * i) (by omega),
        show prDataOff + 8 * i = prRecOff + 88 + 8 * i from rfl,
        cb.r₁.dataSeg.read64 (8 * i) (by rw [call.principalSize]; omega)]
  have q9 : Pre.fail mem 0x400000000 (.chk (.is .b1 cellRecOff 0xff 9)) = none := by
    rw [f1 _ (by omega), cb.r₂.mark]; rfl
  have q10 : Pre.fail mem 0x400000000
      (.chk (.is .b8 (cellRecOff + 80) (UInt64.ofNat (cellDataLen sg)) 10)) = none := by
    rw [fb _ (by omega), cb.r₂.len, call.cellSize]
    exact ite_eq_left rfl
  have q11 : Pre.fail mem 0x400000000 (.chk (.is .b1 (clockRecOff sg) 0xff 11)) = none := by
    rw [f1 _ (by omega),
      cb.r₃.mark]; rfl
  have q12 : Pre.fail mem 0x400000000 (.chk (.is .b8 (clockRecOff sg + 80) 40 12)) = none := by
    rw [fb _ (by omega),
      cb.r₃.len, call.clockSize]; rfl
  have q13 : ∀ i, i < 4 → ∀ v : UInt64,
      Pre.fail mem 0x400000000 (.chk (.is .b8 (clockRecOff sg + 8 + 8 * i) v 13)) =
        if readU64LE kk.bytes (8 * i) = v then none else some 13 := fun i hi v => by
    rw [fb _ (by omega),
      cb.r₃.key (8 * i) (by omega)]
  have q14 : Pre.fail mem 0x400000000
      (.chk (.is .b8 (ixLenOff sg) (UInt64.ofNat (8 * sg.nargs)) 14)) = none := by
    rw [fb _ (by omega), cb.ixLen]
    exact ite_eq_left rfl
  have q15 : Pre.fail mem 0x400000000 (.chk (.same (argsOff sg + 8) (prDataOff + 32) 15)) =
      if ws.getD 1 0 = p then none else some 15 := by
    rw [fs _ _ (by omega) (by omega), a1, pw]
    simp only [ofBitVec_inj]
  have q16a : Pre.fail mem 0x400000000 (.chk (.same (argsOff sg + 16) (argsOff sg + 8) 16)) =
      if ws.getD 2 0 = ws.getD 1 0 then none else some 16 := by
    rw [fs _ _ (by omega) (by omega), a2, a1]
    simp only [ofBitVec_inj]
  have q16b : Pre.fail mem 0x400000000 (.chk (.is .b8 (argsOff sg + 24) 0 16)) =
      if ws.getD 3 0 = 0 then none else some 16 := by
    rw [fb _ (by omega), a3, show (0 : UInt64) = UInt64.ofBitVec 0 from rfl]
    simp only [ofBitVec_inj]
  have q16c : Pre.fail mem 0x400000000
      (.chk (.is .b8 (argsOff sg + 32) 0xffffffffffffffff 16)) =
      if ws.getD 4 0 = Kit.maxW then none else some 16 := by
    rw [fb _ (by omega), a4, show (0xffffffffffffffff : UInt64) = UInt64.ofBitVec Kit.maxW from rfl]
    simp only [ofBitVec_inj]
  have q16d : Pre.fail mem 0x400000000 (.chk (.is .b8 (argsOff sg + 56) 0 16)) =
      if ws.getD 7 0 = 0 then none else some 16 := by
    rw [fb _ (by omega), a7, show (0 : UInt64) = UInt64.ofBitVec 0 from rfl]
    simp only [ofBitVec_inj]
  have q17 : Pre.fail mem 0x400000000 (.chk (.same (argsOff sg + 40) (clockRecOff sg + 88) 17)) =
      if ws.getD 5 0 = slot then none else some 17 := by
    rw [fs _ _ (by omega) (by omega), a5, sw]
    simp only [ofBitVec_inj]
  have own : keyAddr pa.owner = reg ↔ readU64LE pa.owner.bytes (8 * 0) = reg.a ∧
      readU64LE pa.owner.bytes (8 * 1) = reg.b ∧ readU64LE pa.owner.bytes (8 * 2) = reg.c ∧
      readU64LE pa.owner.bytes (8 * 3) = reg.d := bytesAddr_iff _ _
  have clk : keyAddr kk = clockAddr ↔ readU64LE kk.bytes (8 * 0) = clockAddr.a ∧
      readU64LE kk.bytes (8 * 1) = clockAddr.b ∧ readU64LE kk.bytes (8 * 2) = clockAddr.c ∧
      readU64LE kk.bytes (8 * 3) = clockAddr.d := bytesAddr_iff _ _
  have key : pkey = ka.bytes ↔
      readU64LE ka.bytes (8 * 0) = readU64LE pa.data (8 * 0) ∧
      readU64LE ka.bytes (8 * 1) = readU64LE pa.data (8 * 1) ∧
      readU64LE ka.bytes (8 * 2) = readU64LE pa.data (8 * 2) ∧
      readU64LE ka.bytes (8 * 3) = readU64LE pa.data (8 * 3) := by
    rw [← hhold, Weth.holderOf_iff (by rw [call.principalSize]; decide)]
    exact ⟨fun h => ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩,
      fun ⟨a₀, a₁, a₂, a₃⟩ i hi => by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
        · exact a₀
        · exact a₁
        · exact a₂
        · exact a₃⟩
  have ctx : (ws.getD 2 0 = ws.getD 1 0 ∧ ws.getD 3 0 = 0 ∧ ws.getD 4 0 = Kit.maxW ∧
      ws.getD 7 0 = 0) ↔ (ws.getD 2 0 = ws.getD 1 0 ∧ ws.getD 3 0 = 0 ∧ ws.getD 4 0 = Kit.maxW ∧
      ws.getD 7 0 = 0) := Iff.rfl
  simp only [cellPre, isAddr, sameAddr, List.cons_append, List.nil_append]
  rw [preFail_none q2, preFail_if q3, preFail_none q4, preFail_none q5, preFail_none q6,
    preFail_group4 own (q7 0 (by decide) _) (q7 1 (by decide) _) (q7 2 (by decide) _)
      (q7 3 (by decide) _),
    preFail_group4 key (q8 0 signerKeyOff prDataOff (by decide) (by omega) (by omega))
      (q8 1 (signerKeyOff + 8) (prDataOff + 8) (by decide) (by omega) (by omega))
      (q8 2 (signerKeyOff + 16) (prDataOff + 16) (by decide) (by omega) (by omega))
      (q8 3 (signerKeyOff + 24) (prDataOff + 24) (by decide) (by omega) (by omega)),
    preFail_none q9, preFail_none q10, preFail_none q11, preFail_none q12,
    preFail_group4 clk (q13 0 (by decide) _) (q13 1 (by decide) _) (q13 2 (by decide) _)
      (q13 3 (by decide) _),
    preFail_none q14, preFail_if q15, preFail_group4 ctx q16a q16b q16c q16d, preFail_if q17]
  rfl

end SolanaLift.Compile.Bushel
