import SolanaLift.Refine.Execute
import Trjitt.Compile.WethProgram

/-!
# The Lean-compiled token transfer, run by the runtime model

trjitt compiles the Lean definition `Trjitt.Compile.wethTransfer` (a 256-bit
balance transfer between two accounts) to an sBPF v3 ELF and proves, as
`Trjitt.Compile.Weth.wethElf_runs_scenario`, that the program its loader and
verifier make of that ELF, started as the runtime starts it, exits normally
within `stepBound` instructions: with r0 = 0 and the input region `credited`
when the input bytes satisfy `Accepts`, and otherwise with a nonzero r0 and
memory unchanged.

This module carries that statement to the runtime model `Svm`:

* `weth_run`: the same run on the program of a `RuntimeCertificate` of the
  compiled ELF (`RuntimeCertificate.same` identifies the two programs), with
  the units spent as an exact count `N ≤ B`.
* `weth_runs_on_svm`: `Svm.run` of the program `Svm.Elf.load` makes of the
  ELF, from the state `Svm.Program.initState` builds on one serialized input
  region, exits with the same r0 and input region after `N ≤ B` units
  (`start_rel`, `runRefinesWithoutSyscalls`).
* `weth_bpfExecute`: what `Svm.bpfExecute` does to the accounts of an
  instruction with a holder, a source and a destination (`WethCall`). When
  the holder signed, the source names the holder and holds at least the
  amount (`Approves`), the source's balance is lowered by the amount and the
  destination's raised by it modulo `2 ^ 256`, nothing else changing;
  otherwise the instruction fails with the program's nonzero code and no
  account changes. The statement reads accounts through `holderOf`,
  `balanceOf`, `amountOf` and `withBalance` (`balanceOf_withBalance`,
  `holderOf_withBalance`), which are where the statement meets the account
  layout. `weth_input` (the runtime's serialization of the instruction),
  `accepts_iff` (trjitt's byte-level `Accepts` is `Approves` on that
  buffer) and `window_eq` (what the read-back writes) are its parts, joined
  by `bpfExecute_of_runWith` and `deserialize_frame`.

The hypotheses common to every statement here:

* `h : compileToElf wethTransferLcnf = .ok out` and
  `hB : stepBound out.prog = some B`: the two equations the emitter
  `trjitt-compile` evaluates when it writes the ELF and its bound (the job
  `dregg/weth-transfer-lean` of `scripts/emit-all`).
* `rc : RuntimeCertificate f out.elf`: `certifyRuntime f out.elf` returns it
  when `Svm.Elf.load` accepts the bytes, the runtime's verifier accepts the
  loaded program and `progRelB` holds slot by slot.
-/

namespace SolanaLift.Compile.Weth
open Trjitt Trjitt.Sbpf Trjitt.Lcnf Trjitt.Compile Trjitt.Compile.Weth Trjitt.Decompile
open SolanaLift.Refine SolanaLift.Transfer

set_option autoImplicit false

/-! ## The meter of a run without syscalls -/

theorem sub_one_le (a : Int) : a - 1 ≤ a := by omega

/-- A step under the handler that stops at every syscall never raises the meter. -/
theorem stepInsn_cu_le (prog : VerifiedProgram) (st : VmState) :
    (stepInsn prog defaultSyscallHandler st).cu.toInt ≤ st.cu.toInt := by
  unfold stepInsn
  by_cases h0 : st.cu ≤ 0
  · simp [h0, StepOutcome.cu]
  have hs := int64_toInt_sub_one h0
  simp only [h0, ite_false]
  split
  · simp [StepOutcome.cu, hs, sub_one_le]
  · split
    · simp [StepOutcome.cu, hs, sub_one_le]
    · rename_i insn _
      cases insn <;> simp only [] <;> (repeat' split) <;>
        (try simp [StepOutcome.cu, VmState.setReg, hs, sub_one_le]; done)
      all_goals
        rename_i heq
        simp only [defaultSyscallHandler, StepOutcome.halt.injEq, reduceCtorEq] at heq
        try (obtain ⟨-, rfl⟩ := heq; simp [StepOutcome.cu, hs, sub_one_le])

/-- A run under the handler that stops at every syscall never raises the meter. -/
theorem runFuel_cu_le (prog : VerifiedProgram) :
    ∀ (n : Nat) (st : VmState),
      (runFuel prog defaultSyscallHandler n st).cu.toInt ≤ st.cu.toInt
  | 0, st => by simp [runFuel, StepOutcome.cu]
  | n + 1, st => by
    have h1 := stepInsn_cu_le prog st
    simp only [runFuel]
    split
    · rename_i c st' heq
      rw [heq] at h1; simpa only [StepOutcome.cu] using h1
    · rename_i st' heq
      rw [heq] at h1; simp only [StepOutcome.cu] at h1
      have := runFuel_cu_le prog n st'
      omega

/-- A meter of `c - N`, read through trjitt's signed counter. -/
theorem cu_sub_of_toInt {c N : Nat} {x : Int64} (hc : c < 2 ^ 63) (hN : N ≤ c)
    (hx : x.toInt = (c : Int) - N) : x = Int64.ofInt (c : Int) - OfNat.ofNat N := by
  apply Int64.toInt_inj.mp
  rw [Int64.toInt_sub, Int64.toInt_ofInt, Int64.toInt_ofNat,
    Int.bmod_eq_of_le (n := (c : Int)) (by simp) (by simp [Int64.size]; omega),
    Int.bmod_eq_of_le (n := (N : Int)) (by simp) (by simp [Int64.size]; omega),
    Int.bmod_eq_of_le (by simp; omega) (by simp; omega), hx]

/-! ## The run on trjitt's machine -/

/-- The certificate's image and program are the ones `compileToElf` loaded, for every compiled
    function `g`, under a runtime without `virtual_address_space_adjustments` (`hv`):
    `compileToElf` verifies with that runtime's stack frames. -/
theorem certified {f : Svm.FeatureSet} {out : CompiledElf} (rc : RuntimeCertificate f out.elf)
    (hv : f.active .virtual_address_space_adjustments = false)
    {g : LcnfFun} (h : compileToElf g = .ok out) : out.image = rc.image ∧ out.prog = rc.prog :=
  let s := compileToElf_sound _ _ h
  rc.same s.1 (by rw [hv]; exact s.2.1)

/-- **The certified program on trjitt's machine.** From the runtime's start
    state on input bytes `b` of at least 31216 bytes (the input of this
    program's three accounts and 32 bytes of instruction data), with `cu ≥ B`
    units, the program exits normally after `N ≤ B` units: with r0 = 0 and
    input `credited b` when `Accepts b`, otherwise with a nonzero r0 and the
    input unchanged.

    `h`, `hB`: the emitter's two equations; `rc`: `certifyRuntime`; `hd`, `hcu`,
    `budget`: the invocation (serialized input, meter). -/
theorem weth_run {f : Svm.FeatureSet} {out : CompiledElf} (rc : RuntimeCertificate f out.elf)
    (hv : f.active .virtual_address_space_adjustments = false)
    (h : compileToElf wethTransferLcnf = .ok out) {B : Nat} (hB : stepBound out.prog = some B)
    (b : ByteArray) (hd : 31216 ≤ b.size) (cu : Nat) (hcu : cu < 2 ^ 63) (budget : B ≤ cu)
    (r2 : UInt64) :
    ∃ (o : VmState) (N : Nat),
      runFuel rc.prog defaultSyscallHandler B
          (MainnetBench.scenarioVm rc.image rc.prog b (Int64.ofInt cu) r2) = .halt .ok o ∧
        N ≤ B ∧ o.cu = Int64.ofInt (cu : Int) - OfNat.ofNat N ∧
        ((Accepts b ∧ o.getReg 0 = 0 ∧ o.mem.input.data = credited b) ∨
          (¬ Accepts b ∧ o.getReg 0 ≠ 0 ∧ o.mem.input.data = b)) := by
  obtain ⟨hi, hp⟩ := certified rc hv h
  have hc : (Int64.ofInt (cu : Int)).toInt = cu := by
    rw [Int64.toInt_ofInt, Int.bmod_eq_of_le (by simp [Int64.size]) (by simp [Int64.size]; omega)]
  obtain ⟨o, run, lo, post⟩ := wethElf_runs_scenario out h B hB b hd (Int64.ofInt cu) r2
    (by rw [hc]; exact_mod_cast budget) B (Nat.le_refl _)
  rw [hi, hp] at run
  have hi_le := runFuel_cu_le rc.prog B (MainnetBench.scenarioVm rc.image rc.prog b (Int64.ofInt cu) r2)
  rw [run] at hi_le
  simp only [StepOutcome.cu] at hi_le
  have hst : (MainnetBench.scenarioVm rc.image rc.prog b (Int64.ofInt cu) r2).cu = Int64.ofInt cu := rfl
  rw [hst, hc] at hi_le
  rw [hc] at lo
  refine ⟨o, (cu - o.cu.toInt).toNat, run, by omega,
    cu_sub_of_toInt hcu (by omega) (by omega), ?_⟩
  rcases post with ⟨a, r0, m⟩ | ⟨a, r0, m⟩
  · exact .inl ⟨a, r0, by rw [m]; rfl⟩
  · exact .inr ⟨a, r0, by rw [m]; rfl⟩

/-! ## The run on the runtime model -/

/-- **The compiled program, run by `Svm`.** `Svm.run` of the program
    `Svm.Elf.load` makes of the compiled ELF, under any syscall handler, from
    the state `Svm.Program.initState` builds with the ELF's read-only image, a
    zero 256 KiB stack, a zero heap of at least 32 KiB and one input region
    holding `b`, exits with the environment untouched after `N ≤ B` units: with
    r0 = 0 and the region holding `credited b` when `Accepts b`, otherwise with
    a nonzero r0 and the region holding `b`.

    `h`, `hB`: the emitter; `rc`: `certifyRuntime`; `hcu`, `budget`, `hheap`,
    `hheap'`: the invocation's meter and heap; the region hypotheses (one
    writable region at offset 0 holding `b`, within its reserved space, under
    4 GiB, at least 31216 bytes): the serializer, as `weth_input` shows for
    this program's instruction. -/
theorem weth_runs_on_svm {f : Svm.FeatureSet} {out : CompiledElf} (rc : RuntimeCertificate f out.elf)
    (hv : f.active .virtual_address_space_adjustments = false)
    (h : compileToElf wethTransferLcnf = .ok out) {B : Nat} (hB : stepBound out.prog = some B)
    {σ : Type} (hd : Svm.SyscallHandler σ) (env : σ) (cu : Nat) (hcu : cu < 2 ^ 63)
    (budget : B ≤ cu) (heapSize : Nat) (hheap : 32768 ≤ heapSize) (hheap' : heapSize ≤ 2 ^ 32)
    (r : Svm.InputRegion) (b : ByteArray) (hv0 : r.vaddrOffset = 0) (hdata : r.data = b)
    (hwr : r.writable = true) (hres : b.size ≤ r.addressSpaceReserved) (hsz : 31216 ≤ b.size)
    (hb : b.size < 2 ^ 32) (r2 : UInt64) (resize : Int) :
    ∃ (sv' : Svm.VmState) (N : Nat),
      Svm.run (rc.loaded.toProgram f) hd
          ((rc.loaded.toProgram f).initState cu
            { rodata := rc.loaded.image.extract 0 rc.loaded.rodataSz,
              stack := Svm.Bytes.zeros Svm.stackMax, heap := Svm.Bytes.zeros heapSize,
              input := #[r], resizeDelta := resize } r2) env = .exit sv' env ∧
        N ≤ B ∧ sv'.cu = cu - N ∧ ∃ h0 : 0 < sv'.mem.input.size,
        ((Accepts b ∧ sv'.getReg 0 = 0 ∧ (sv'.mem.input[0]'h0).data = credited b) ∨
          (¬ Accepts b ∧ sv'.getReg 0 ≠ 0 ∧ (sv'.mem.input[0]'h0).data = b)) := by
  obtain ⟨o, N, run, hN, left, post⟩ := weth_run rc hv h hB b hsz cu hcu budget r2
  obtain ⟨sv', hrun, hs', -⟩ := runRefinesWithoutSyscalls rc.prog _ hd _ _ o _ env rc.progRel
    (start_rel rc cu hcu heapSize hheap hheap' r b hv0 hdata hwr hres hb r2 resize) run
  have h0 : 0 < sv'.mem.input.size := by rw [hs'.mem.count]; omega
  have hdat : (sv'.mem.input[0]'h0).data = o.mem.input.data := (hs'.mem.input 0 h0).data.symm
  have r0 : sv'.getReg 0 = o.getReg 0 := (hs'.reg 0 (by decide)).symm
  refine ⟨sv', N, hrun, hN, cu_after hcu (by omega) hs'.cuSmall left hs'.cu, h0, ?_⟩
  rw [r0, hdat]
  exact post

/-! ## Bytes -/

/-- Two buffers of `8 * n` bytes whose `n` words agree are equal. -/
theorem bytes_eq_of_words {x y : ByteArray} (n : Nat) (hx : x.size = 8 * n) (hy : y.size = 8 * n)
    (h : ∀ i, i < n → readU64LE x (8 * i) = readU64LE y (8 * i)) : x = y := by
  have bytes : ∀ j, j < 8 * n → x.get! j = y.get! j := by
    intro j hj
    have e := h (j / 8) (by omega)
    have jx := byte_of_read x (8 * (j / 8)) (j % 8) (Nat.mod_lt _ (by decide))
    have jy := byte_of_read y (8 * (j / 8)) (j % 8) (Nat.mod_lt _ (by decide))
    rw [show 8 * (j / 8) + j % 8 = j by omega] at jx jy
    rw [← jx, ← jy, e]
  apply ByteArray.ext
  apply Array.ext_getElem?
  intro j
  have sx : x.data.size = 8 * n := hx
  have sy : y.data.size = 8 * n := hy
  by_cases hj : j < 8 * n
  · have e := bytes j hj
    rw [get!_eq_getElem?, get!_eq_getElem?, Array.getElem?_eq_getElem (by omega),
      Array.getElem?_eq_getElem (by omega)] at e
    rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega)]
    exact congrArg some e
  · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]

/-- The four words of a 256-bit number. -/
theorem words_of_val4 {x0 x1 x2 x3 : UInt64} {v : Nat} (h : val4 x0 x1 x2 x3 = v) :
    x0 = UInt64.ofNat v ∧ x1 = UInt64.ofNat (v / 2 ^ 64) ∧ x2 = UInt64.ofNat (v / 2 ^ 128) ∧
      x3 = UInt64.ofNat (v / 2 ^ 192) := by
  unfold val4 at h
  have b0 := x0.toNat_lt; have b1 := x1.toNat_lt; have b2 := x2.toNat_lt; have b3 := x3.toNat_lt
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt64.toNat_inj.mp <;> rw [UInt64.toNat_ofNat'] <;> omega

/-! ## The accounts of the program -/

/-- The key an account of this program names in the first 32 bytes of its
    data: the holder who may move its balance. -/
def holderOf (d : ByteArray) : ByteArray := d.extract 0 32

/-- The balance an account of this program holds: bytes 32 to 64 of its data,
    a 256-bit little-endian number. -/
def balanceOf (d : ByteArray) : Nat := u256At d 32

/-- The amount an instruction of this program carries: its 32 bytes of data,
    a 256-bit little-endian number. -/
def amountOf (ix : ByteArray) : Nat := u256At ix 0

/-- Account data `d` with its balance set to `v` (below `2 ^ 256`) and every
    other byte kept. -/
def withBalance (d : ByteArray) (v : Nat) : ByteArray :=
  write64 (write64 (write64 (write64 d 32 (UInt64.ofNat v)) 40 (UInt64.ofNat (v / 2 ^ 64)))
    48 (UInt64.ofNat (v / 2 ^ 128))) 56 (UInt64.ofNat (v / 2 ^ 192))

theorem withBalance_size (d : ByteArray) (v : Nat) : (withBalance d v).size = d.size := by
  simp only [withBalance, write64_size]

/-- The balance `withBalance` writes is the one read back. -/
theorem balanceOf_withBalance {d : ByteArray} (hd : 64 ≤ d.size) {v : Nat} (hv : v < 2 ^ 256) :
    balanceOf (withBalance d v) = v := by
  unfold balanceOf u256At withBalance
  rw [read_write_apart _ _ _ _ (by omega), read_write_apart _ _ _ _ (by omega),
    read_write_apart _ _ _ _ (by omega), read64_write64 _ _ _ (by omega),
    read_write_apart _ _ _ _ (by omega), read_write_apart _ _ _ _ (by omega),
    read64_write64 _ _ _ (by simp only [write64_size]; omega),
    read_write_apart _ _ _ _ (by omega),
    read64_write64 _ _ _ (by simp only [write64_size]; omega),
    read64_write64 _ _ _ (by simp only [write64_size]; omega)]
  unfold val4
  simp only [UInt64.toNat_ofNat']
  omega

/-- `withBalance` keeps the holder an account names. -/
theorem holderOf_withBalance {d : ByteArray} (hd : 64 ≤ d.size) (v : Nat) :
    holderOf (withBalance d v) = holderOf d := by
  have s₁ := seg_extract (withBalance d v) 0 32 (by rw [withBalance_size]; omega)
  have s₂ := seg_extract d 0 32 (by omega)
  rw [Nat.zero_add] at s₁ s₂
  unfold holderOf
  refine bytes_eq_of_words 4 (by rw [ByteArray.size_extract, withBalance_size]; omega)
    (by rw [ByteArray.size_extract]; omega) fun i hi => ?_
  rw [← s₁.read64 (8 * i) (by rw [ByteArray.size_extract, withBalance_size]; omega),
    ← s₂.read64 (8 * i) (by rw [ByteArray.size_extract]; omega), Nat.zero_add]
  unfold withBalance
  rw [read_write_apart _ _ _ _ (by omega), read_write_apart _ _ _ _ (by omega),
    read_write_apart _ _ _ _ (by omega), read_write_apart _ _ _ _ (by omega)]

/-- An instruction of the compiled program, as the runtime holds it: three
    account positions, none repeating an earlier one, resolving to the
    holder `hold` with no data, the source `src` and the destination `dst` with
    64 bytes of data each, and their keys; 32 bytes of instruction data.

    Discharged by the transaction (its accounts, keys and instruction data)
    and by transaction loading (the positions resolve). -/
structure WethCall (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (kh ks kd : Svm.Pubkey)
    (hold src dst : Svm.Account) : Prop where
  count : instr.accounts.size = 3
  fresh : ∀ i, i < 3 →
    Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none
  acc₀ : t.accounts[(instr.accounts.getD 0 default).indexInTxn]? = some hold
  acc₁ : t.accounts[(instr.accounts.getD 1 default).indexInTxn]? = some src
  acc₂ : t.accounts[(instr.accounts.getD 2 default).indexInTxn]? = some dst
  key₀ : t.keys[(instr.accounts.getD 0 default).indexInTxn]? = some kh
  key₁ : t.keys[(instr.accounts.getD 1 default).indexInTxn]? = some ks
  key₂ : t.keys[(instr.accounts.getD 2 default).indexInTxn]? = some kd
  holderSize : hold.data.size = 0
  srcSize : src.data.size = 64
  dstSize : dst.data.size = 64
  ixSize : instr.data.size = 32

/-- What the runtime's read-back needs to accept the new balances: source
    and destination are writable and owned by the invoked program, the
    transaction's growth total is within its limit, and the three accounts'
    lamports fit a word.

    Discharged by the transaction (writable flags), the deployment (the
    program owns its token accounts), the runtime's growth accounting and the
    bank's account invariants. -/
structure WethRules (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (pk : Svm.Pubkey)
    (hold src dst : Svm.Account) : Prop where
  writable₁ : (instr.accounts.getD 1 default).isWritable = true
  writable₂ : (instr.accounts.getD 2 default).isWritable = true
  owner₁ : src.owner = pk
  owner₂ : dst.owner = pk
  growth : t.resizeDelta ≤ Svm.maxAccountDataAllocsPerTxn
  lamports₀ : hold.lamports < 2 ^ 64
  lamports₁ : src.lamports < 2 ^ 64
  lamports₂ : dst.lamports < 2 ^ 64

/-- The program approves the instruction: the holder signed it, the source's
    data names the holder, and the source's balance covers the amount. -/
structure Approves (instr : Svm.InstrInfo) (kh : Svm.Pubkey) (src : Svm.Account) : Prop where
  signed : (instr.accounts.getD 0 default).isSigner = true
  holder : holderOf src.data = kh.bytes
  funds : amountOf instr.data ≤ balanceOf src.data

/-! ## The runtime's input for the instruction -/

/-- **The runtime serializes the instruction into the input the program
    reads.** Under the aligned layout with copied data: one writable region
    at offset 0 holding the whole buffer, at least the 31216 bytes the
    program reads and under 4 GiB; the account count; the three records at
    8, 10344 and 20744; the instruction data's length and the data at 31152. -/
theorem weth_input (cfg : Svm.SerializeCfg) (hc : cfg.vasAdjust = false) {t : Svm.TxnCtx}
    {instr : Svm.InstrInfo} {pk kh ks kd : Svm.Pubkey} {hold src dst : Svm.Account}
    (prog : t.programKey? instr = some pk) (call : WethCall t instr kh ks kd hold src dst) :
    ∃ sr, Svm.serializeParameters cfg t instr false = .ok sr ∧
      sr.inputRegions t instr = #[wholeInput sr.buffer] ∧
      sr.regions = #[wholeRegion sr.buffer.size] ∧
      31216 ≤ sr.buffer.size ∧ sr.buffer.size < 2 ^ 32 ∧
      sr.preLens = #[0, 64, 64] ∧
      RecordAt sr.buffer 8 (instr.accounts.getD 0 default).isSigner kh hold ∧
      RecordAt sr.buffer 10344 (instr.accounts.getD 1 default).isSigner ks src ∧
      RecordAt sr.buffer 20744 (instr.accounts.getD 2 default).isSigner kd dst ∧
      readU64LE sr.buffer 0 = 3 ∧ readU64LE sr.buffer 31144 = 32 ∧
      Seg sr.buffer 31152 instr.data := by
  have res : Resolves t instr := by
    intro i hi _
    rw [call.count] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact ⟨by rw [call.acc₀]; rfl, by rw [call.key₀]; rfl⟩
    · exact ⟨by rw [call.acc₁]; rfl, by rw [call.key₁]; rfl⟩
    · exact ⟨by rw [call.acc₂]; rfl, by rw [call.key₂]; rfl⟩
  obtain ⟨sr, ok, input, regions, buf, -, preSize, pre⟩ :=
    serialize_legacy cfg hc t instr pk (by rw [call.count]; decide) prog res
  have tailSize := legacyTail_size_le cfg.directAccountPointers t instr
  generalize legacyTail cfg.directAccountPointers t instr = tail at buf tailSize
  have r₀ : legacyRecord t instr 0 =
      fullRecord (instr.accounts.getD 0 default).isSigner (instr.accounts.getD 0 default).isWritable
        kh hold := by
    simp only [legacyRecord, call.fresh 0 (by decide), call.acc₀, call.key₀, Option.getD_some,
      fullRecord]
  have r₁ : legacyRecord t instr 1 =
      fullRecord (instr.accounts.getD 1 default).isSigner (instr.accounts.getD 1 default).isWritable
        ks src := by
    simp only [legacyRecord, call.fresh 1 (by decide), call.acc₁, call.key₁, Option.getD_some,
      fullRecord]
  have r₂ : legacyRecord t instr 2 =
      fullRecord (instr.accounts.getD 2 default).isSigner (instr.accounts.getD 2 default).isWritable
        kd dst := by
    simp only [legacyRecord, call.fresh 2 (by decide), call.acc₂, call.key₂, Option.getD_some,
      fullRecord]
  have recs : legacyRecords t instr 3 = legacyRecord t instr 0 ++ legacyRecord t instr 1 ++
      legacyRecord t instr 2 := by
    simp only [legacyRecords, ByteArray.empty_append]
  rw [call.count, recs, r₀, r₁, r₂] at buf
  have s₀ := fullRecord_size (instr.accounts.getD 0 default).isSigner
    (instr.accounts.getD 0 default).isWritable kh hold
  have s₁ := fullRecord_size (instr.accounts.getD 1 default).isSigner
    (instr.accounts.getD 1 default).isWritable ks src
  have s₂ := fullRecord_size (instr.accounts.getD 2 default).isSigner
    (instr.accounts.getD 2 default).isWritable kd dst
  rw [call.holderSize, show Decompile.Layout.aligned 0 = 0 from rfl] at s₀
  rw [call.srcSize, show Decompile.Layout.aligned 64 = 64 from rfl] at s₁
  rw [call.dstSize, show Decompile.Layout.aligned 64 = 64 from rfl] at s₂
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
  have size : sr.buffer.size = 31216 + tail.size := by
    rw [buf]
    simp only [ByteArray.size_append, u64le_size, s₀, s₁, s₂, Svm.Pubkey.size_eq, call.ixSize]
  rw [call.count] at tailSize
  refine ⟨sr, ok, input, regions, by omega, by omega, ?_, recordAt (rec₀.at (by omega)),
    recordAt (rec₁.at (by omega)), recordAt (rec₂.at (by omega)), ?_, ?_,
    ixS.at (by omega)⟩
  · apply Array.ext
    · rw [preSize, call.count]; rfl
    · intro i h₁ h₂
      rw [preSize, call.count] at h₁
      have e := pre i (by rw [call.count]; exact h₁)
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [preSize, call.count]; exact h₁),
        Option.getD_some] at e
      rw [e]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · simp only [legacyPreLen, call.fresh 0 (by decide), call.acc₀, Option.getD_some,
          call.holderSize]; rfl
      · simp only [legacyPreLen, call.fresh 1 (by decide), call.acc₁, Option.getD_some,
          call.srcSize]; rfl
      · simp only [legacyPreLen, call.fresh 2 (by decide), call.acc₂, Option.getD_some,
          call.dstSize]; rfl
  · have := cntS.read64 0 (by rw [u64le_size]; omega)
    rw [Nat.add_zero, read64_u64le] at this
    exact this
  · have := (ixLenS.at (by omega : _ = 31144)).read64 0 (by rw [u64le_size]; omega)
    rw [Nat.add_zero, read64_u64le, call.ixSize] at this
    exact this

/-! ## The program's checks, in account terms -/

theorem u256At_seg {b x : ByteArray} {off : Nat} (h : Seg b off x) (k : Nat) (hx : k + 32 ≤ x.size) :
    u256At b (off + k) = u256At x k := by
  unfold u256At
  simp only [Nat.add_assoc]
  rw [h.read64 k (by omega), h.read64 (k + 8) (by omega), h.read64 (k + 16) (by omega),
    h.read64 (k + 24) (by omega)]

/-- The first 32 bytes of `d` are the key `k` exactly when their four words are `k`'s. -/
theorem holderOf_iff {d : ByteArray} (hd : 32 ≤ d.size) (k : Svm.Pubkey) :
    holderOf d = k.bytes ↔ ∀ i, i < 4 → readU64LE k.bytes (8 * i) = readU64LE d (8 * i) := by
  have seg := seg_extract d 0 32 (by omega)
  rw [Nat.zero_add] at seg
  have sz : (d.extract 0 32).size = 32 := by rw [ByteArray.size_extract]; omega
  unfold holderOf
  constructor
  · intro h i hi
    rw [← h, ← seg.read64 (8 * i) (by rw [sz]; omega), Nat.zero_add]
  · intro h
    exact bytes_eq_of_words 4 sz k.size_eq fun i hi => by
      rw [h i hi, ← seg.read64 (8 * i) (by rw [sz]; omega), Nat.zero_add]

/-- **The program's checks are `Approves`.** On the buffer the runtime
    serializes for a `WethCall` (the facts `weth_input` returns), the input
    bytes satisfy trjitt's `Accepts` exactly when the holder signed, the
    source names the holder and its balance covers the amount. -/
theorem accepts_iff {b : ByteArray} {t : Svm.TxnCtx} {instr : Svm.InstrInfo}
    {kh ks kd : Svm.Pubkey} {hold src dst : Svm.Account} {s₁ s₂ : Bool}
    (call : WethCall t instr kh ks kd hold src dst)
    (R₀ : RecordAt b 8 (instr.accounts.getD 0 default).isSigner kh hold)
    (R₁ : RecordAt b 10344 s₁ ks src) (R₂ : RecordAt b 20744 s₂ kd dst)
    (cnt : readU64LE b 0 = 3) (ixLen : readU64LE b 31144 = 32) (ix : Seg b 31152 instr.data) :
    Accepts b ↔ Approves instr kh src := by
  have sig : b.get! 9 = if (instr.accounts.getD 0 default).isSigner then 1 else 0 := R₀.signer
  have signed : ¬ (b.get! 9 = 0) ↔ (instr.accounts.getD 0 default).isSigner = true := by
    rw [sig]; cases (instr.accounts.getD 0 default).isSigner <;> decide
  have holderEmpty : readU64LE b 88 = 0 := by
    have := R₀.len; rw [call.holderSize] at this; exact this
  have srcLen : readU64LE b 10424 = 64 := by
    have := R₁.len; rw [call.srcSize] at this; exact this
  have dstLen : readU64LE b 20824 = 64 := by
    have := R₂.len; rw [call.dstSize] at this; exact this
  have key : ∀ i, i < 4 → (readU64LE b (16 + 8 * i) = readU64LE b (10432 + 8 * i) ↔
      readU64LE kh.bytes (8 * i) = readU64LE src.data (8 * i)) := by
    intro i hi
    have a := R₀.key (8 * i) (by omega)
    have c := R₁.dataSeg.read64 (8 * i) (by rw [call.srcSize]; omega)
    rw [show 8 + 8 + 8 * i = 16 + 8 * i by omega] at a
    rw [show 10344 + 88 + 8 * i = 10432 + 8 * i by omega] at c
    rw [a, c]
  have amount : u256At b 31152 = amountOf instr.data := by
    have := u256At_seg ix 0 (by have := call.ixSize; omega); exact this
  have balance : u256At b 10464 = balanceOf src.data := by
    have := u256At_seg R₁.dataSeg 32 (by have := call.srcSize; omega); exact this
  have holder := holderOf_iff (by rw [call.srcSize]; decide) kh
  constructor
  · intro a
    refine ⟨signed.mp a.signed, holder.mpr fun i hi => ?_, ?_⟩
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · exact (key 0 (by decide)).mp a.key0
      · exact (key 1 (by decide)).mp a.key1
      · exact (key 2 (by decide)).mp a.key2
      · exact (key 3 (by decide)).mp a.key3
    · rw [← amount, ← balance]; exact a.funds
  · intro a
    have hk := holder.mp a.holder
    exact ⟨cnt, signed.mpr a.signed, holderEmpty, R₁.mark, srcLen, R₂.mark, dstLen, ixLen,
      (key 0 (by decide)).mpr (hk 0 (by decide)), (key 1 (by decide)).mpr (hk 1 (by decide)),
      (key 2 (by decide)).mpr (hk 2 (by decide)), (key 3 (by decide)).mpr (hk 3 (by decide)),
      by rw [amount, balance]; exact a.funds⟩

/-! ## The data the read-back writes -/

/-- A 64-byte account data field after the program: its first 32 bytes as
    serialized, its last 32 a balance `v`, is `withBalance` of the data. -/
theorem window_eq {B' b d : ByteArray} {o : Nat} (hd : d.size = 64) (fits : o + 64 ≤ B'.size)
    (seg : Seg b o d) (keep : ∀ m, m < 4 → readU64LE B' (o + 8 * m) = readU64LE b (o + 8 * m))
    {v : Nat} (hv : u256At B' (o + 32) = v) :
    B'.extract o (o + 64) = withBalance d v := by
  unfold u256At at hv
  obtain ⟨w0, w1, w2, w3⟩ := words_of_val4 hv
  have cut := seg_extract B' o 64 fits
  have sz : (B'.extract o (o + 64)).size = 64 := by rw [ByteArray.size_extract]; omega
  have wsz : (withBalance d v).size = 64 := by simp only [withBalance, write64_size, hd]
  refine bytes_eq_of_words 8 sz wsz fun m hm => ?_
  rw [← cut.read64 (8 * m) (by omega)]
  have lo : ∀ m, m < 4 → readU64LE (withBalance d v) (8 * m) = readU64LE d (8 * m) := by
    intro m hm
    unfold withBalance
    rw [read_write_apart _ _ _ _ (by omega), read_write_apart _ _ _ _ (by omega),
      read_write_apart _ _ _ _ (by omega), read_write_apart _ _ _ _ (by omega)]
  rcases (by omega : m < 4 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7) with m4 | rfl | rfl | rfl | rfl
  · rw [keep m m4, seg.read64 (8 * m) (by omega), lo m m4]
  · rw [show o + 8 * 4 = o + 32 by omega, w0]
    unfold withBalance
    rw [read_write_apart _ _ _ _ (by omega), read_write_apart _ _ _ _ (by omega),
      read_write_apart _ _ _ _ (by omega), read64_write64 _ _ _ (by omega)]
  · rw [show o + 8 * 5 = o + 32 + 8 by omega, w1]
    unfold withBalance
    rw [read_write_apart _ _ _ _ (by omega), read_write_apart _ _ _ _ (by omega),
      read64_write64 _ _ _ (by simp only [write64_size]; omega)]
  · rw [show o + 8 * 6 = o + 32 + 16 by omega, w2]
    unfold withBalance
    rw [read_write_apart _ _ _ _ (by omega),
      read64_write64 _ _ _ (by simp only [write64_size]; omega)]
  · rw [show o + 8 * 7 = o + 32 + 24 by omega, w3]
    unfold withBalance
    rw [read64_write64 _ _ _ (by simp only [write64_size]; omega)]

/-! ## The instruction -/

set_option maxHeartbeats 1000000 in
/-- **What the runtime does to the three accounts.** `Svm.bpfExecute` of the
    program `Svm.Elf.load` makes of the ELF compiled from `wethTransfer`, on
    an instruction with a holder, a source and a destination account and 32
    bytes of data (`WethCall`), charges the heap cost and `N ≤ B` units, and:

    * if the holder signed, the source's data names the holder and its balance
      covers the amount (`Approves`), it succeeds, and the transaction's
      accounts are as before except the source's data, whose balance is
      lowered by the amount, and the destination's, whose balance is raised by
      it modulo `2 ^ 256`; every other byte of both and every other field of
      every account is kept;
    * otherwise it fails with the error the runtime makes of the program's
      nonzero return code, and the accounts are as before.

    Hypotheses, and who discharges them: `h` and `hB`, the emitter
    `trjitt-compile` (it evaluates both equations when it writes the ELF and
    its bound); `rc`, `certifyRuntime` on the ELF's bytes; `prog` and `call`,
    the transaction (program id, accounts, keys, data) and transaction
    loading; `rules`, the transaction's writable flags, the deployment (the
    program owns both token accounts), the runtime's growth accounting and
    the bank's account invariants, used only when the program approves;
    `hcu`, `heap`, `heapMax`, `budget`, the invocation's compute budget and
    heap. `hvas`: the feature set, without `virtual_address_space_adjustments`: the
    aligned layout with copied account data that this proof reads. -/
theorem weth_bpfExecute (invoke : Svm.Invoker) (env : Svm.ExecEnv) {out : CompiledElf}
    (rc : RuntimeCertificate env.features out.elf) (h : compileToElf wethTransferLcnf = .ok out)
    {B : Nat} (hB : stepBound out.prog = some B) {t : Svm.TxnCtx} {instr : Svm.InstrInfo}
    {pk kh ks kd : Svm.Pubkey} {hold src dst : Svm.Account}
    (prog : t.programKey? instr = some pk) (call : WethCall t instr kh ks kd hold src dst)
    (rules : WethRules t instr pk hold src dst) (cu : Nat) (hcu : cu < 2 ^ 63)
    (heap : 32768 ≤ env.heapSize) (heapMax : env.heapSize ≤ Svm.heapMax)
    (budget : Svm.heapCost env.heapSize + B ≤ cu)
    (hvas : (Svm.SerializeCfg.ofFeatures env.features).vasAdjust = false) :
    ∃ N, N ≤ B ∧
      (Approves instr kh src →
        Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
          ⟨(t.setAccount (instr.accounts.getD 1 default).indexInTxn
              { src with data := withBalance src.data (balanceOf src.data - amountOf instr.data) }
            ).setAccount (instr.accounts.getD 2 default).indexInTxn
              { dst with data :=
                  withBalance dst.data ((balanceOf dst.data + amountOf instr.data) % 2 ^ 256) },
            cu - Svm.heapCost env.heapSize - N, .ok ()⟩) ∧
      (¬ Approves instr kh src → ∃ code : UInt64, code ≠ 0 ∧
        Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
          ⟨t, cu - Svm.heapCost env.heapSize - N, .fail (Svm.programError code.toNat)⟩) := by
  obtain ⟨sr, ok, input, regions, big, small, pre, R₀, R₁, R₂, cnt, ixLen, ix⟩ :=
    weth_input (Svm.SerializeCfg.ofFeatures env.features) hvas prog call
  have acc := accepts_iff call R₀ R₁ R₂ cnt ixLen ix
  obtain ⟨o, N, run, hN, left, post⟩ := weth_run rc hvas h hB sr.buffer big
    (cu - Svm.heapCost env.heapSize) (by omega) (by omega)
    (UInt64.ofNat (if env.features.active .provide_instruction_data_offset_in_vm_r2 then
      sr.instrDataAddr else 0))
  have budget' : Svm.heapCost env.heapSize + N ≤ cu := by omega
  refine ⟨N, hN, fun ap => ?_, fun nap => ?_⟩
  · rcases post with ⟨a, r0, m⟩ | ⟨a, -, -⟩
    rotate_left
    · exact absurd (acc.mpr ap) a
    let b := sr.buffer
    let acct : Nat → Svm.Account := transferAcc hold src dst
    have off₁ : recOff acct 1 = 10344 := by
      show 8 + (Decompile.Layout.aligned hold.data.size + 10336) = 10344
      rw [call.holderSize]; rfl
    have off₂ : recOff acct 2 = 20744 := by
      show 8 + (Decompile.Layout.aligned hold.data.size + 10336) +
        (Decompile.Layout.aligned src.data.size + 10336) = 20744
      rw [call.holderSize, call.srcSize]; rfl
    have count := call.count
    have below : ∀ i, i < instr.accounts.size → i = 0 ∨ i = 1 ∨ i = 2 := fun i hi => by omega
    have funds : u256At b 31152 ≤ u256At b 10464 := a.funds
    have hsz : 31216 ≤ b.size := big
    -- The two data fields after the program.
    have amount : u256At b 31152 = amountOf instr.data :=
      u256At_seg ix 0 (by have := call.ixSize; omega)
    have balance₁ : u256At b 10464 = balanceOf src.data :=
      u256At_seg R₁.dataSeg 32 (by have := call.srcSize; omega)
    have balance₂ : u256At b 20864 = balanceOf dst.data :=
      u256At_seg R₂.dataSeg 32 (by have := call.dstSize; omega)
    have data₁ : recordData (credited b) 10344 64 =
        withBalance src.data (balanceOf src.data - amountOf instr.data) := by
      unfold recordData
      show (credited b).extract 10432 (10432 + 64) = _
      refine window_eq call.srcSize (by rw [credited_size]; omega) R₁.dataSeg (fun m hm => ?_) ?_
      · exact credited_read b _ (by omega) (by omega)
      · rw [credited_src b hsz funds, amount, balance₁]
    have data₂ : recordData (credited b) 20744 64 =
        withBalance dst.data ((balanceOf dst.data + amountOf instr.data) % 2 ^ 256) := by
      unfold recordData
      show (credited b).extract 20832 (20832 + 64) = _
      refine window_eq call.dstSize (by rw [credited_size]; omega) R₂.dataSeg (fun m hm => ?_) ?_
      · exact credited_read b _ (by omega) (by omega)
      · rw [credited_dst b hsz, amount, balance₂]
    have data₀ : recordData (credited b) 8 0 = hold.data :=
      bytes_eq_of_words 0 (by unfold recordData; rw [ByteArray.size_extract]; omega)
        (by rw [call.holderSize]) (fun _ h => absurd h (Nat.not_lt_zero _))
    -- The read-back.
    have hacc : ∀ i, i < instr.accounts.size → t.accounts[idxOf instr i]? = some (acct i) := by
      intro i hi
      rcases below i hi with rfl | rfl | rfl
      · exact call.acc₀
      · exact call.acc₁
      · exact call.acc₂
    have des := deserialize_frame (Svm.SerializeCfg.ofFeatures env.features) hvas t instr
      #[0, 64, 64] b (credited b) acct prog rules.growth (fun i hi => call.fresh i (by omega)) hacc
      (fun i hi => by
        rcases below i hi with rfl | rfl | rfl
        · show (0 : Nat) = hold.data.size; rw [call.holderSize]
        · show (64 : Nat) = src.data.size; rw [call.srcSize]
        · show (64 : Nat) = dst.data.size; rw [call.dstSize])
      (fun i hi => by
        rcases below i hi with rfl | rfl | rfl
        · exact ⟨_, _, R₀⟩
        · exact ⟨_, _, by rw [off₁]; exact R₁⟩
        · exact ⟨_, _, by rw [off₂]; exact R₂⟩)
      (fun i hi => by
        rcases below i hi with rfl | rfl | rfl
        · exact rules.lamports₀
        · exact rules.lamports₁
        · exact rules.lamports₂)
      (fun i hi => by
        unfold Svm.maxPermittedDataLength
        rcases below i hi with rfl | rfl | rfl
        · show hold.data.size ≤ _; rw [call.holderSize]; decide
        · show src.data.size ≤ _; rw [call.srcSize]; decide
        · show dst.data.size ≤ _; rw [call.dstSize]; decide)
      (credited_size b)
      (fun j hj => by
        have h₁ := hj 1 (by omega)
        have h₂ := hj 2 (by omega)
        rw [off₁] at h₁
        rw [off₂] at h₂
        have s₁ : (acct 1).data.size = 64 := call.srcSize
        have s₂ : (acct 2).data.size = 64 := call.dstSize
        rw [s₁] at h₁
        rw [s₂] at h₂
        exact credited_frame b j (by omega) (by omega))
      (fun i hi => by
        rcases below i hi with rfl | rfl | rfl
        · right
          show recordData (credited b) 8 hold.data.size = hold.data
          rw [call.holderSize]; exact data₀
        · exact .inl ⟨rules.writable₁, rules.owner₁⟩
        · exact .inl ⟨rules.writable₂, rules.owner₂⟩)
    rw [← pre] at des
    rw [bpfExecute_of_runWith invoke env rc (keyRel_default _ _ · _) ok input regions small cu N
      hcu heap heapMax budget' 0 (credited_size _) ⟨o, B, run, r0, left, m⟩ (fun _ => des),
      ite_eq_left rfl, count]
    have e₀ : { (acct 0) with data := recordData (credited b) (recOff acct 0) (acct 0).data.size } =
        hold := by
      show { hold with data := recordData (credited b) 8 hold.data.size } = hold
      rw [call.holderSize, data₀]
    have e₁ : { (acct 1) with data := recordData (credited b) (recOff acct 1) (acct 1).data.size } =
        { src with data := withBalance src.data (balanceOf src.data - amountOf instr.data) } := by
      show { src with data := recordData (credited b) (recOff acct 1) src.data.size } = _
      rw [off₁, call.srcSize, data₁]
    have e₂ : { (acct 2) with data := recordData (credited b) (recOff acct 2) (acct 2).data.size } =
        { dst with data :=
          withBalance dst.data ((balanceOf dst.data + amountOf instr.data) % 2 ^ 256) } := by
      show { dst with data := recordData (credited b) (recOff acct 2) dst.data.size } = _
      rw [off₂, call.dstSize, data₂]
    have wb : writeBack t instr (credited b) acct 3 =
        ((t.setAccount (instr.accounts.getD 0 default).indexInTxn hold).setAccount
          (instr.accounts.getD 1 default).indexInTxn
          { src with data := withBalance src.data (balanceOf src.data - amountOf instr.data) }
        ).setAccount (instr.accounts.getD 2 default).indexInTxn
          { dst with data :=
            withBalance dst.data ((balanceOf dst.data + amountOf instr.data) % 2 ^ 256) } := by
      show ((t.setAccount (idxOf instr 0)
          { (acct 0) with data := recordData (credited b) (recOff acct 0) (acct 0).data.size }
          ).setAccount (idxOf instr 1)
          { (acct 1) with data := recordData (credited b) (recOff acct 1) (acct 1).data.size }
          ).setAccount (idxOf instr 2)
          { (acct 2) with data := recordData (credited b) (recOff acct 2) (acct 2).data.size } = _
      rw [e₀, e₁, e₂]
      rfl
    rw [wb, setAccount_self call.acc₀]
  · rcases post with ⟨a, -, -⟩ | ⟨a, r0, m⟩
    · exact absurd (acc.mp a) nap
    · refine ⟨o.getReg 0, r0, ?_⟩
      rw [bpfExecute_of_runWith invoke env rc (keyRel_default _ _ · _) ok input regions small cu N
        hcu heap heapMax budget' (t' := t) (o.getReg 0) rfl ⟨o, B, run, rfl, left, m⟩
        (fun e => absurd e r0), ite_eq_right r0]

#assert_std_axioms weth_run weth_runs_on_svm accepts_iff weth_bpfExecute

end SolanaLift.Compile.Weth
