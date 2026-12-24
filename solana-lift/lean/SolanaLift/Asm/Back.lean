-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Asm.System

/-!
# A run that ends with success is a `Runs`

`Runs.run` and `Runs.halts` go from `Runs` to the machine. This file goes back: where trjitt's machine, started at the
entry of an assembled program, comes to its end, there is a `Runs` of the entry function from the state it started
in to the state it ended in (`Runs.of_ok`, and `Is.accepts_runs` under the handler of `Is.handles`), and an `Exec` where
the function has no return of its own (`Exec.of_ok`, `Is.accepts_exec`). So what a program cannot do by its rules,
because a check would fail on the way, no successful run does: a soundness argument about a program goes by inversion.

Two things are asked of the program and of the handler.

* **Every instruction is one `Op` describes, or a lone system call** (`Code.described`, a `Bool` over the program):
  `Runs` has no rule for any other, so for any other the converse would be false.
* **The handler makes no system call but as `Sys` says** (`HandlesBack`): on a key of `sysKeys` it either stops with a
  fault, never with success, or it continues in the state `Sys` gives, with `Sys`'s units. `handlesBack_asm` proves it
  of `Refine.asmHandler` (no stack gaps, alignment checked): every way the handler continues meets `Sys`'s conditions
  (`out_sha`, `out_memcpy`, `out_memset`, `out_log`), and there `handles_asm` says what it does.

The proof (`back`) is by the run's fuel and the code's structure together: a loop that goes round again, and the body
of a called function, are run with less fuel. Inside a piece of code nothing ends a run with success but a return of the
entry function.

`abc_back`: the hypotheses hold together, of the program that hashes `abc` (`System.lean`).
-/

namespace SolanaLift.Asm
open Trjitt Trjitt.Sbpf Trjitt.SvmSyscalls

set_option autoImplicit false

/-! ## What is asked of the program -/

/-- An instruction `Op` describes. -/
def Insn.described : Insn → Bool
  | .alu64Imm _ _ _ => true
  | .alu64Reg _ _ _ => true
  | .lddw _ _ => true
  | .ldx _ _ _ _ => true
  | .stx .b8 _ _ _ => true
  | .stx .b4 _ _ _ => true
  | _ => false

/-- Every instruction of the code is one `Op` describes, or a lone system call. -/
def Code.described : Code → Bool
  | .ops is => is.all Insn.described || (sysOf is).isSome
  | .seq a b => a.described && b.described
  | .unless _ b => b.described
  | .loop b _ => b.described
  | .call _ | .ret _ | .guard _ _ => true
  | .ite _ a b => a.described && b.described

/-! ## What is asked of the handler -/

/-- The handler makes the system calls of `sysKeys` as `Sys` says and no other way: it stops with a fault, or it
continues in a state `Sys` gives, with its units. -/
def HandlesBack (sys : SyscallHandler) : Prop :=
  ∀ {k : UInt32} {s : St} {vm : VmState}, k ∈ sysKeys → VRel vm s →
    (∀ code w, sys k vm = .halt code w → code ≠ .ok) ∧
    (∀ vm', sys k vm = .cont vm' → ∃ n t, Sys k s n t ∧ (n : Int) ≤ vm.cu.toInt ∧ VRel vm' t ∧ vm'.pc = vm.pc ∧
      vm'.cu.toInt = vm.cu.toInt - n ∧ vm'.frames = vm.frames)

/-! ## The machine's memory, read back -/

section mem
variable {g : GuestMem}

theorem range_of_offset {r : MemRegion} {a n : UInt64} {o : Nat} (h : r.offsetOf a n = some o) :
    r.vaddr.toNat ≤ a.toNat ∧ a.toNat - r.vaddr.toNat + n.toNat ≤ r.data.size ∧ o = a.toNat - r.vaddr.toNat := by
  rw [offsetOf_eq] at h
  split at h
  · rename_i hc
    cases h
    exact ⟨hc.1, hc.2, rfl⟩
  · cases h

theorem reads_span {m : Mem} {a n : UInt64} {lo hi : Nat} (hhi : hi ≤ 2 ^ 63) (h1 : lo ≤ a.toNat)
    (h2 : a.toNat + n.toNat ≤ hi) (hin : ∀ y : UInt64, lo ≤ y.toNat → y.toNat < hi → m.rd y) : m.reads a n := fun i hi' => by
  have := UInt64.lt_iff_toNat_lt.mp hi'
  have e : (a + i).toNat = a.toNat + i.toNat := by rw [UInt64.toNat_add]; omega
  exact hin _ (by omega) (by omega)

theorem writes_span {m : Mem} {a n : UInt64} {lo hi : Nat} (hhi : hi ≤ 2 ^ 63) (h1 : lo ≤ a.toNat)
    (h2 : a.toNat + n.toNat ≤ hi) (hin : ∀ y : UInt64, lo ≤ y.toNat → y.toNat < hi → m.wr y) : m.writes a n := fun i hi' => by
  have := UInt64.lt_iff_toNat_lt.mp hi'
  have e : (a + i).toNat = a.toNat + i.toNat := by rw [UInt64.toNat_add]; omega
  exact hin _ (by omega) (by omega)

theorem reads_stack (F : Flat g) {a n : UInt64} {o : Nat} (h : g.stack.offsetOf a n = some o) : (memOf g).reads a n := by
  obtain ⟨h1, h2, -⟩ := range_of_offset h
  have v : g.stack.vaddr.toNat = 0x200000000 := by rw [F.stack]; rfl
  have := F.stackSize
  rw [v] at h1 h2
  exact reads_span (lo := 0x200000000) (hi := 0x200000000 + g.stack.data.size) (by omega) h1 (by omega)
    fun y a b => .inl ⟨a, b⟩

theorem reads_input (F : Flat g) {a n : UInt64} {o : Nat} (h : g.input.offsetOf a n = some o) : (memOf g).reads a n := by
  obtain ⟨h1, h2, -⟩ := range_of_offset h
  have v : g.input.vaddr.toNat = 0x400000000 := by rw [F.input]; rfl
  have := F.inputSize
  rw [v] at h1 h2
  exact reads_span (lo := 0x400000000) (hi := 0x400000000 + g.input.data.size) (by omega) h1 (by omega)
    fun y a b => .inr (.inl ⟨a, b⟩)

theorem reads_heap (F : Flat g) {a n : UInt64} {o : Nat} (h : g.heap.offsetOf a n = some o) : (memOf g).reads a n := by
  obtain ⟨h1, h2, -⟩ := range_of_offset h
  have v : g.heap.vaddr.toNat = 0x300000000 := by rw [F.heap]; rfl
  have := F.heapSize
  rw [v] at h1 h2
  exact reads_span (lo := 0x300000000) (hi := 0x300000000 + g.heap.data.size) (by omega) h1 (by omega)
    fun y a b => .inr (.inr (.inl ⟨a, b⟩))

theorem reads_ro (F : Flat g) {a n : UInt64} {o : Nat} (h : g.rodata.offsetOf a n = some o) : (memOf g).reads a n := by
  obtain ⟨-, h2, -⟩ := range_of_offset h
  have v : g.rodata.vaddr.toNat = 0 := by rw [F.ro]; rfl
  have := F.roSize
  rw [v] at h2
  exact reads_span (lo := 0) (hi := g.rodata.data.size) (by omega) (Nat.zero_le _) (by omega)
    fun y _ b => .inr (.inr (.inr b))

theorem writes_stack (F : Flat g) {a n : UInt64} {o : Nat} (h : g.stack.offsetOf a n = some o) : (memOf g).writes a n := by
  obtain ⟨h1, h2, -⟩ := range_of_offset h
  have v : g.stack.vaddr.toNat = 0x200000000 := by rw [F.stack]; rfl
  have := F.stackSize
  rw [v] at h1 h2
  exact writes_span (lo := 0x200000000) (hi := 0x200000000 + g.stack.data.size) (by omega) h1 (by omega)
    fun y a b => .inl ⟨a, b⟩

theorem writes_input (F : Flat g) {a n : UInt64} {o : Nat} (h : g.input.offsetOf a n = some o) : (memOf g).writes a n := by
  obtain ⟨h1, h2, -⟩ := range_of_offset h
  have v : g.input.vaddr.toNat = 0x400000000 := by rw [F.input]; rfl
  have := F.inputSize
  rw [v] at h1 h2
  exact writes_span (lo := 0x400000000) (hi := 0x400000000 + g.input.data.size) (by omega) h1 (by omega)
    fun y a b => .inr (.inl ⟨a, b⟩)

theorem writes_heap (F : Flat g) {a n : UInt64} {o : Nat} (h : g.heap.offsetOf a n = some o) : (memOf g).writes a n := by
  obtain ⟨h1, h2, -⟩ := range_of_offset h
  have v : g.heap.vaddr.toNat = 0x300000000 := by rw [F.heap]; rfl
  have := F.heapSize
  rw [v] at h1 h2
  exact writes_span (lo := 0x300000000) (hi := 0x300000000 + g.heap.data.size) (by omega) h1 (by omega)
    fun y a b => .inr (.inr ⟨a, b⟩)

theorem no_bytes {m : Mem} {a : UInt64} : m.reads a 0 ∧ m.writes a 0 :=
  ⟨fun i hi => absurd (UInt64.lt_iff_toNat_lt.mp hi) (by simp), fun i hi => absurd (UInt64.lt_iff_toNat_lt.mp hi) (by simp)⟩

/-- A load the machine makes reads bytes that are readable. -/
theorem reads_of_load (F : Flat g) {w : MemWidth} {a x : UInt64} (h : g.load w a = some x) : (memOf g).reads a w.bytes := by
  cases e1 : g.stack.offsetOf a w.bytes with
  | some o => exact reads_stack F e1
  | none =>
  cases e2 : g.input.offsetOf a w.bytes with
  | some o => exact reads_input F e2
  | none =>
  cases e3 : g.heap.offsetOf a w.bytes with
  | some o => exact reads_heap F e3
  | none =>
  cases e4 : g.rodata.offsetOf a w.bytes with
  | some o => exact reads_ro F e4
  | none =>
  exfalso
  simp [GuestMem.load, e1, e2, e3, e4, F.ext] at h

/-- A store the machine makes writes bytes that are writable. -/
theorem writes_of_store (F : Flat g) {w : MemWidth} {a x : UInt64} {g' : GuestMem} (h : g.store w a x = some g') :
    (memOf g).writes a w.bytes := by
  cases e1 : g.stack.offsetOf a w.bytes with
  | some o => exact writes_stack F e1
  | none =>
  cases e2 : g.input.offsetOf a w.bytes with
  | some o => exact writes_input F e2
  | none =>
  cases e3 : g.heap.offsetOf a w.bytes with
  | some o => exact writes_heap F e3
  | none =>
  exfalso
  simp [GuestMem.store, e1, e2, e3, F.ext] at h

variable {cfg : AgaveConfig}

/-- A slice trjitt's handlers read is readable. -/
theorem reads_of_resolve (hg : cfg.enableStackFrameGaps = false) (F : Flat g) {a n : UInt64} {p : ByteArray × Nat}
    (h : resolveReadSlice cfg g a n = some p) : (memOf g).reads a n := by
  by_cases hz : n = 0
  · subst hz; exact no_bytes.1
  unfold resolveReadSlice at h
  rw [ite_eq_right (by simpa using hz), sliceOffset_flat hg] at h
  cases e1 : g.stack.offsetOf a n with
  | some o => exact reads_stack F e1
  | none =>
  cases e2 : g.input.offsetOf a n with
  | some o => exact reads_input F e2
  | none =>
  cases e3 : g.heap.offsetOf a n with
  | some o => exact reads_heap F e3
  | none =>
  cases e4 : g.rodata.offsetOf a n with
  | some o => exact reads_ro F e4
  | none =>
  exfalso
  simp [e1, e2, e3, e4, F.ext, findExtRegionIdx, findExtRegionIdxGo] at h

/-- A slice trjitt's handlers write is writable. -/
theorem writes_of_locate (hg : cfg.enableStackFrameGaps = false) (F : Flat g) {a n : UInt64} {p : SliceDst × Nat}
    (h : locateWrite cfg g a n = some p) : (memOf g).writes a n := by
  unfold locateWrite at h
  rw [sliceOffset_flat hg] at h
  cases e1 : g.stack.offsetOf a n with
  | some o => exact writes_stack F e1
  | none =>
  cases e2 : g.input.offsetOf a n with
  | some o => exact writes_input F e2
  | none =>
  cases e3 : g.heap.offsetOf a n with
  | some o => exact writes_heap F e3
  | none =>
  exfalso
  cases e4 : g.rodata.offsetOf a n <;> simp [e1, e2, e3, e4, F.ext, findExtRegionIdx, findExtRegionIdxGo] at h

theorem writes_of_canWrite (hg : cfg.enableStackFrameGaps = false) (F : Flat g) {a n : UInt64}
    (h : canWriteGuestSlice cfg g a n = true) : (memOf g).writes a n := by
  by_cases hz : n = 0
  · subst hz; exact no_bytes.2
  unfold canWriteGuestSlice at h
  rw [ite_eq_right (by simpa using hz)] at h
  cases e : locateWrite cfg g a n with
  | none => simp [e] at h
  | some p => exact writes_of_locate hg F e

theorem writes_of_fill (hg : cfg.enableStackFrameGaps = false) (F : Flat g) {a n : UInt64} {v : UInt8} {g' : GuestMem}
    (h : fillGuestSlice cfg g a n v = some g') : (memOf g).writes a n := by
  by_cases hz : n = 0
  · subst hz; exact no_bytes.2
  unfold fillGuestSlice at h
  rw [ite_eq_right (by simpa using hz)] at h
  cases e : locateWrite cfg g a n with
  | none => simp [e] at h
  | some p => exact writes_of_locate hg F e

theorem writes_of_blit (hg : cfg.enableStackFrameGaps = false) (F : Flat g) {a n : UInt64} {src : ByteArray} {so : Nat}
    {g' : GuestMem} (h : blitGuestSliceFrom cfg g a src so n = some g') : (memOf g).writes a n := by
  by_cases hz : n = 0
  · subst hz; exact no_bytes.2
  unfold blitGuestSliceFrom at h
  rw [ite_eq_right (by simpa using hz)] at h
  cases e : locateWrite cfg g a n with
  | none => simp [e] at h
  | some p => exact writes_of_locate hg F e

/-- Where trjitt knows a slice's host offset, the slice lies below the input region and its offset is its address
modulo 8. -/
theorem fixed_of (hg : cfg.enableStackFrameGaps = false) (F : Flat g) {a n : UInt64} (hz : n ≠ 0) {o : Nat}
    (h : fixedHostOffset cfg g a n = some o) : a.toNat < 0x400000000 ∧ o % 8 = a.toNat % 8 := by
  have hn := Refine.toNat_pos hz
  have := F.roSize; have := F.stackSize; have := F.heapSize; have := F.inputSize
  unfold fixedHostOffset at h
  rw [sliceOffset_flat hg] at h
  cases e1 : g.stack.offsetOf a n with
  | some o' =>
    simp only [e1, Option.some.injEq] at h
    subst h
    obtain ⟨h1, h2, h3⟩ := range_of_offset e1
    have v : g.stack.vaddr.toNat = 0x200000000 := by rw [F.stack]; rfl
    rw [v] at h1 h2 h3
    omega
  | none =>
  cases e2 : g.input.offsetOf a n with
  | some o' => simp [e1, e2] at h
  | none =>
  cases e3 : g.heap.offsetOf a n with
  | some o' =>
    simp only [e1, e2, e3, Option.some.injEq] at h
    subst h
    obtain ⟨h1, h2, h3⟩ := range_of_offset e3
    have v : g.heap.vaddr.toNat = 0x300000000 := by rw [F.heap]; rfl
    rw [v] at h1 h2 h3
    omega
  | none =>
  cases e4 : g.rodata.offsetOf a n with
  | none => simp [e1, e2, e3, e4] at h
  | some o' =>
    simp only [e1, e2, e3, e4, Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨-, h2, -⟩ := range_of_offset e4
    have v : g.rodata.vaddr.toNat = 0 := by rw [F.ro]; rfl
    rw [v] at h2
    rw [UInt64.toNat_and, show (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega

end mem

/-! ## The handler, case by case -/

/-- The units a handler takes: at most those it had, and the memory as it was. -/
theorem consumed {st s1 : VmState} {c : UInt64} (h : consumeCu st c = some s1) :
    (c.toNat : Int) ≤ st.cu.toInt ∧ s1.mem = st.mem ∧ s1.cu.toInt = st.cu.toInt - c.toNat := by
  obtain ⟨e1, hpos, e3⟩ := Decompile.Contract.consume_some h
  exact ⟨by omega, by rw [e1], e3⟩

set_option quotPrecheck false
local notation "sha256FeedSlices" =>
  private_in% Trjitt.SvmSyscalls.handleMainnetSyscall sha256FeedSlices

/-- trjitt's loop over the slices stops with a fault, never with success. -/
theorem feed_err {cfg : AgaveConfig} {descs : ByteArray} {dOff : Nat} :
    ∀ k idx (st : VmState) (sha : Sha256State) (r : ExitCode) (w : VmState),
      sha256FeedSlices cfg descs dOff k idx st sha = .error (r, w) → r ≠ .ok
  | 0, _, _, _, _, _, h => by rw [Refine.sha256FeedSlices_zero] at h; cases h
  | k + 1, idx, st, sha, r, w, h => by
    rw [Refine.sha256FeedSlices_succ] at h
    dsimp only at h
    split at h
    · cases h; decide
    · split at h
      · exact feed_err k _ _ _ r w h
      · split at h
        · cases h; decide
        · exact feed_err k _ _ _ r w h

/-- **The slices, back.** Where trjitt's loop over `k` slices from `idx` on goes through, each slice is readable and
the units were there. -/
theorem feed_back {cfg : AgaveConfig} (hg : cfg.enableStackFrameGaps = false) {vm : VmState} (F : Flat vm.mem)
    {a : UInt64} {descs : ByteArray} {dOff : Nat} (cnt : Nat)
    (hd : ∀ q, q < 16 * cnt → descs.get! (dOff + q) = (memOf vm.mem).byte (a + UInt64.ofNat q)) :
    ∀ k idx (st : VmState) (sha : Sha256State) (st' : VmState) (sha' : Sha256State), st.mem = vm.mem → idx + k ≤ cnt →
      sha256FeedSlices cfg descs dOff k idx st sha = .ok (st', sha') → 0 ≤ st.cu.toInt →
      (∀ i, idx ≤ i → i < idx + k →
        (memOf vm.mem).reads (slicePtr (memOf vm.mem).byte a i) (sliceLen (memOf vm.mem).byte a i)) ∧
      ((((List.range' idx k).map (sliceUnits (memOf vm.mem).byte a)).sum : Nat) : Int) ≤ st.cu.toInt := by
  intro k
  induction k with
  | zero =>
    intro idx st sha st' sha' _ _ _ hn
    exact ⟨fun i h1 h2 => by omega, by simpa using hn⟩
  | succ k ih =>
    intro idx st sha st' sha' hm hk h hn
    have hp : readU64LE descs (dOff + idx * 16) = slicePtr (memOf vm.mem).byte a idx := by
      rw [show idx * 16 = 16 * idx by omega]
      exact word_at fun j hj => by rw [Nat.add_assoc]; exact hd _ (by omega)
    have hl : readU64LE descs (dOff + idx * 16 + 8) = sliceLen (memOf vm.mem).byte a idx := by
      rw [show dOff + idx * 16 + 8 = dOff + (16 * idx + 8) by omega]
      exact word_at fun j hj => by rw [Nat.add_assoc]; exact hd _ (by omega)
    rw [Refine.sha256FeedSlices_succ] at h
    simp only [hp, hl] at h
    have hsu : ((if sliceLen (memOf vm.mem).byte a idx / 2 ≥ 10 then sliceLen (memOf vm.mem).byte a idx / 2 else 10 :
        UInt64)).toNat = sliceUnits (memOf vm.mem).byte a idx := Refine.hashCost_toNat _
    have hsum : ((List.range' idx (k + 1)).map (sliceUnits (memOf vm.mem).byte a)).sum =
        sliceUnits (memOf vm.mem).byte a idx + ((List.range' (idx + 1) k).map (sliceUnits (memOf vm.mem).byte a)).sum := by
      simp [List.range'_succ]
    cases ec : consumeCu st
        (if sliceLen (memOf vm.mem).byte a idx / 2 ≥ 10 then sliceLen (memOf vm.mem).byte a idx / 2 else 10) with
    | none => rw [ec] at h; simp at h
    | some s1 =>
      rw [ec] at h
      dsimp only at h
      obtain ⟨hu, hm1, hc1⟩ := consumed ec
      rw [hsu] at hu hc1
      have hm' : s1.mem = vm.mem := hm1.trans hm
      have hn' : 0 ≤ s1.cu.toInt := by omega
      by_cases hz : sliceLen (memOf vm.mem).byte a idx = 0
      · rw [ite_eq_left (by simp [hz])] at h
        obtain ⟨r, u⟩ := ih (idx + 1) s1 sha st' sha' hm' (by omega) h hn'
        refine ⟨fun i h1 h2 => ?_, by rw [hsum]; omega⟩
        by_cases ie : i = idx
        · rw [ie, hz]; exact no_bytes.1
        · exact r i (by omega) (by omega)
      · rw [ite_eq_right (by simpa using hz)] at h
        cases er : resolveReadSlice cfg s1.mem (slicePtr (memOf vm.mem).byte a idx) (sliceLen (memOf vm.mem).byte a idx) with
        | none => rw [er] at h; simp at h
        | some p =>
          obtain ⟨sbuf, soff⟩ := p
          rw [er] at h
          dsimp only at h
          have hr0 := reads_of_resolve hg (by rw [hm']; exact F) er
          rw [hm'] at hr0
          obtain ⟨r, u⟩ := ih (idx + 1) s1 _ st' sha' hm' (by omega) h hn'
          refine ⟨fun i h1 h2 => ?_, by rw [hsum]; omega⟩
          by_cases ie : i = idx
          · rw [ie]; exact hr0
          · exact r i (by omega) (by omega)

/-- What a key of the handler does from `vm`, which is `s`: it stops with a fault, or `Sys` holds of `s` with units that
`vm` has. -/
def AsSys (c : SyscallCfg) (k : UInt32) (s : St) (vm : VmState) : Prop :=
  (∃ code w, Refine.asmHandler c k vm = .halt code w ∧ code ≠ .ok) ∨ ∃ n t, Sys k s n t ∧ (n : Int) ≤ vm.cu.toInt

theorem out_log (c : SyscallCfg) {s : St} {vm : VmState} : AsSys c sysLogUnits s vm := by
  have e0 := asm_ne (c := c) (k := sysLogUnits) (by decide) (by decide) vm
  rw [logUnits_eq] at e0
  cases e : consumeCu vm 100 with
  | none => rw [e] at e0; exact .inl ⟨_, _, e0, by decide⟩
  | some s1 => exact .inr ⟨100, _, .logUnits s, by simpa using (consumed e).1⟩

theorem out_memset (c : SyscallCfg) (hg : c.vm.enableStackFrameGaps = false) {s : St} {vm : VmState} (R : VRel vm s) :
    AsSys c sysMemset s vm := by
  have g1 : vm.getReg 1 = s.reg r1 := R.reg 1 (by decide)
  have g3 : vm.getReg 3 = s.reg r3 := R.reg 3 (by decide)
  have hm : memOf vm.mem = s.mem := R.mem
  have e0 := asm_ne (c := c) (k := sysMemset) (by decide) (by decide) vm
  rw [Refine.memset_eq] at e0
  cases e : consumeCu vm (memOpCuCost (vm.getReg 3)) with
  | none => rw [e] at e0; exact .inl ⟨_, _, e0, by decide⟩
  | some s1 =>
  rw [e] at e0
  dsimp only at e0
  obtain ⟨hu, hm1, -⟩ := consumed e
  have F1 : Flat s1.mem := by rw [hm1]; exact R.flat
  cases ef : fillGuestSlice c.vm s1.mem (vm.getReg 1) (vm.getReg 3) (vm.getReg 2).toUInt8 with
  | none => rw [ef] at e0; exact .inl ⟨_, _, e0, by decide⟩
  | some m' =>
  have hw : s.mem.writes (s.reg r1) (s.reg r3) := by
    have := writes_of_fill hg F1 ef; rwa [hm1, hm, g1, g3] at this
  refine .inr ⟨_, _, .memset s hw, ?_⟩
  have hcost : (memOpCuCost (vm.getReg 3)).toNat = memUnits (s.reg r3) := by rw [Refine.memOpCuCost_toNat, g3]; rfl
  rw [← hcost]; exact hu

theorem out_memcpy (c : SyscallCfg) (hg : c.vm.enableStackFrameGaps = false) {s : St} {vm : VmState} (R : VRel vm s) :
    AsSys c sysMemcpy s vm := by
  have g1 : vm.getReg 1 = s.reg r1 := R.reg 1 (by decide)
  have g2 : vm.getReg 2 = s.reg r2 := R.reg 2 (by decide)
  have g3 : vm.getReg 3 = s.reg r3 := R.reg 3 (by decide)
  have hm : memOf vm.mem = s.mem := R.mem
  have e0 := asm_ne (c := c) (k := sysMemcpy) (by decide) (by decide) vm
  rw [Refine.memcpy_eq] at e0
  cases e : consumeCu vm (memOpCuCost (vm.getReg 3)) with
  | none => rw [e] at e0; exact .inl ⟨_, _, e0, by decide⟩
  | some s1 =>
  rw [e] at e0
  dsimp only at e0
  obtain ⟨hu, hm1, -⟩ := consumed e
  have F1 : Flat s1.mem := by rw [hm1]; exact R.flat
  by_cases hov : (decide (vm.getReg 3 > 0) && decide (absDiffU64 (vm.getReg 1) (vm.getReg 2) < vm.getReg 3)) = true
  · rw [ite_eq_left hov] at e0; exact .inl ⟨_, _, e0, by decide⟩
  rw [ite_eq_right hov] at e0
  cases er : resolveReadSlice c.vm s1.mem (vm.getReg 2) (vm.getReg 3) with
  | none => rw [er] at e0; exact .inl ⟨_, _, e0, by decide⟩
  | some p =>
  obtain ⟨buf, so⟩ := p
  rw [er] at e0
  dsimp only at e0
  cases eb : blitGuestSliceFrom c.vm s1.mem (vm.getReg 1) buf so (vm.getReg 3) with
  | none => rw [eb] at e0; exact .inl ⟨_, _, e0, by decide⟩
  | some m' =>
  have hrd : s.mem.reads (s.reg r2) (s.reg r3) := by
    have := reads_of_resolve hg F1 er; rwa [hm1, hm, g2, g3] at this
  have hw : s.mem.writes (s.reg r1) (s.reg r3) := by
    have := writes_of_blit hg F1 eb; rwa [hm1, hm, g1, g3] at this
  have hov' : s.reg r3 = 0 ∨ s.reg r3 ≤ absDiff (s.reg r1) (s.reg r2) := by
    rw [← g1, ← g2, ← g3]
    by_cases z : vm.getReg 3 = 0
    · exact .inl z
    · refine .inr ?_
      have hpos : (0 : UInt64) < vm.getReg 3 := by
        rw [UInt64.lt_iff_toNat_lt]
        have : (vm.getReg 3).toNat ≠ 0 := fun h => z (UInt64.toNat_inj.mp (by rw [h]; rfl))
        show 0 < (vm.getReg 3).toNat
        omega
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hov
      exact UInt64.not_lt.mp (hov hpos)
  refine .inr ⟨_, _, .memcpy s hw hrd hov', ?_⟩
  have hcost : (memOpCuCost (vm.getReg 3)).toNat = memUnits (s.reg r3) := by rw [Refine.memOpCuCost_toNat, g3]; rfl
  rw [← hcost]; exact hu

theorem out_sha (c : SyscallCfg) (hg : c.vm.enableStackFrameGaps = false) (ha : c.checkAligned = true) {s : St}
    {vm : VmState} (R : VRel vm s) : AsSys c sysSha256 s vm := by
  have g1 : vm.getReg 1 = s.reg r1 := R.reg 1 (by decide)
  have g2 : vm.getReg 2 = s.reg r2 := R.reg 2 (by decide)
  have g3 : vm.getReg 3 = s.reg r3 := R.reg 3 (by decide)
  have hm : memOf vm.mem = s.mem := R.mem
  unfold AsSys
  generalize ho : Refine.asmHandler c sysSha256 vm = o
  unfold Refine.asmHandler Refine.restrict Refine.hashOnFrame at ho
  rw [ite_eq_left (show sysSha256 ∈ sysKeys by decide)] at ho
  by_cases hslot0 : Refine.descsSlot c.vm vm = false
  · rw [ite_eq_left (show sysSha256 = SYS_SOL_SHA256 ∧ Refine.descsSlot c.vm vm = false from ⟨rfl, hslot0⟩)] at ho
    exact .inl ⟨_, _, ho.symm, by decide⟩
  have hslot : Refine.descsSlot c.vm vm = true := by simpa using hslot0
  rw [ite_eq_right (fun h' => by rw [hslot] at h'; exact absurd h'.2 (by decide))] at ho
  simp (config := { decide := true }) only [solanaBuiltinSyscallHandler, handleMainnetSyscall, sysSha256, ite_false,
    ite_true] at ho
  by_cases hcnt : vm.getReg 2 > MAX_SHA256_SLICES
  · rw [ite_eq_left hcnt] at ho; exact .inl ⟨_, _, ho.symm, by decide⟩
  rw [ite_eq_right hcnt] at ho
  cases e1 : consumeCu vm 85 with
  | none => rw [e1] at ho; exact .inl ⟨_, _, ho.symm, by decide⟩
  | some s1 =>
  rw [e1] at ho
  dsimp only at ho
  obtain ⟨hu1, hm1, hcu1⟩ := consumed e1
  have F1 : Flat s1.mem := by rw [hm1]; exact R.flat
  cases ew : canWriteGuestSlice c.vm s1.mem (vm.getReg 3) 32 with
  | false => rw [ew] at ho; exact .inl ⟨_, _, ho.symm, by decide⟩
  | true =>
  rw [ew] at ho
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at ho
  cases er : resolveReadSlice c.vm s1.mem (vm.getReg 1) (vm.getReg 2 * 16) with
  | none => rw [er] at ho; exact .inl ⟨_, _, ho.symm, by decide⟩
  | some p =>
  obtain ⟨descs, dOff⟩ := p
  rw [er] at ho
  dsimp only at ho
  cases ea : hostAligned c s1.mem (vm.getReg 1) (vm.getReg 2 * 16) 8 with
  | false => rw [ea] at ho; exact .inl ⟨_, _, ho.symm, by decide⟩
  | true =>
  rw [ea] at ho
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at ho
  cases ef : sha256FeedSlices c.vm descs dOff (vm.getReg 2).toNat 0 s1 sha256Init with
  | error x =>
    obtain ⟨reason, stErr⟩ := x
    rw [ef] at ho
    exact .inl ⟨_, _, ho.symm, feed_err _ _ _ _ _ _ ef⟩
  | ok y =>
  obtain ⟨stEnd, shaEnd⟩ := y
  -- the conditions of `Sys.sha256`
  have hcnt' : s.reg r2 ≤ 20000 := by have := UInt64.not_lt.mp hcnt; rwa [g2] at this
  have hc2 := UInt64.le_iff_toNat_le.mp hcnt'
  have h16 : (s.reg r2 * 16).toNat = 16 * (s.reg r2).toNat := by
    rw [UInt64.toNat_mul]; simp at hc2 ⊢; omega
  have hdr : s.mem.reads (s.reg r1) (s.reg r2 * 16) := by
    have := reads_of_resolve hg F1 er; rwa [hm1, hm, g1, g2] at this
  have hw : s.mem.writes (s.reg r3) 32 := by
    have := writes_of_canWrite hg F1 ew; rwa [hm1, hm, g3] at this
  have hz2 : s.reg r2 ≠ 0 → vm.getReg 2 * 16 ≠ 0 := fun h0 h1 => h0 (by
    have := congrArg UInt64.toNat h1
    rw [g2, h16] at this
    apply UInt64.toNat_inj.mp; simp at this ⊢; omega)
  have hal : s.reg r2 ≠ 0 → s.reg r1 % 8 = 0 ∧ s.reg r1 < 0x400000000 := fun h0 => by
    have hz := hz2 h0
    have hfix : ∃ o, fixedHostOffset c.vm vm.mem (vm.getReg 1) (vm.getReg 2 * 16) = some o := by
      unfold Refine.descsSlot at hslot
      simp only [Bool.or_eq_true, beq_iff_eq] at hslot
      rcases hslot with h2 | h2
      · exact absurd (by rw [← g2]; exact h2) h0
      · exact Option.isSome_iff_exists.mp h2
    obtain ⟨o', hfo⟩ := hfix
    obtain ⟨lo, hmod⟩ := fixed_of hg R.flat hz hfo
    have hal8 : o' % 8 = 0 := by
      unfold hostAligned at ea
      rw [ha, hm1, hostOffset_of_fixed (c := c) hfo] at ea
      simpa [hz] using ea
    rw [← g1]
    exact ⟨UInt64.toNat_inj.mp (by
        rw [UInt64.toNat_mod, show (8 : UInt64).toNat = 8 from rfl, show (0 : UInt64).toNat = 0 from rfl]; omega),
      UInt64.lt_iff_toNat_lt.mpr (by rw [show (0x400000000 : UInt64).toNat = 0x400000000 from rfl]; exact lo)⟩
  by_cases h0 : s.reg r2 = 0
  · refine .inr ⟨_, _, Sys.sha256 s hcnt' hdr hal (fun i hi => by rw [h0] at hi; simp at hi) hw, ?_⟩
    have : hashUnits s.mem.byte (s.reg r1) (s.reg r2).toNat = 85 := by rw [h0]; simp [hashUnits]
    rw [this]; simpa using hu1
  · have hz := hz2 h0
    obtain ⟨buf, off, hres, -, hb⟩ := resolve_flat (a := vm.getReg 1) hg R.flat hz (by rw [hm, g1, g2]; exact hdr)
    rw [hm1] at er
    have hres' : some (descs, dOff) = some (buf, off) := er.symm.trans hres
    have eb : descs = buf := (Prod.mk.inj (Option.some.inj hres')).1
    have eo : dOff = off := (Prod.mk.inj (Option.some.inj hres')).2
    rw [eb, eo] at ef
    have hd : ∀ q, q < 16 * (s.reg r2).toNat → buf.get! (off + q) = (memOf vm.mem).byte (vm.getReg 1 + UInt64.ofNat q) :=
      fun q hq => hb q (by rw [g2, h16]; exact hq)
    have nn : 0 ≤ s1.cu.toInt := by rw [hcu1]; omega
    obtain ⟨hsl, hsum⟩ := feed_back hg R.flat (s.reg r2).toNat hd (s.reg r2).toNat 0 s1 sha256Init stEnd shaEnd hm1
      (by omega) (by rw [← g2]; exact ef) nn
    refine .inr ⟨_, _, Sys.sha256 s hcnt' hdr hal (fun i hi => ?_) hw, ?_⟩
    · have := hsl i (Nat.zero_le _) (by omega); rwa [hm, g1] at this
    · have hU : hashUnits s.mem.byte (s.reg r1) (s.reg r2).toNat =
          85 + ((List.range' 0 (s.reg r2).toNat).map (sliceUnits s.mem.byte (s.reg r1))).sum := by
        simp [hashUnits, List.range_eq_range']
        rfl
      rw [hU, ← hm, ← g1]
      rw [hcu1] at hsum
      simp only [UInt64.reduceToNat] at hsum hu1
      omega

/-- What the handler does on a key, from what it does on that key at `vm`. -/
theorem back_of_out {c : SyscallCfg} (hg : c.vm.enableStackFrameGaps = false) {k : UInt32} {s : St} {vm : VmState}
    (R : VRel vm s) (o : AsSys c k s vm) :
    (∀ code w, Refine.asmHandler c k vm = .halt code w → code ≠ .ok) ∧
    (∀ vm', Refine.asmHandler c k vm = .cont vm' → ∃ n t, Sys k s n t ∧ (n : Int) ≤ vm.cu.toInt ∧ VRel vm' t ∧
      vm'.pc = vm.pc ∧ vm'.cu.toInt = vm.cu.toInt - n ∧ vm'.frames = vm.frames) := by
  rcases o with ⟨code, w, e, hc⟩ | ⟨n, t, S, hn⟩
  · refine ⟨fun code' w' h => ?_, fun vm' h => ?_⟩
    · rw [e] at h
      injection h with h1
      exact h1 ▸ hc
    · rw [e] at h; cases h
  · obtain ⟨vm'', e, R', p, u, f⟩ := handles_asm c hg S R hn
    refine ⟨fun code w h => ?_, fun vm' h => ?_⟩
    · rw [e] at h; cases h
    · rw [e] at h
      cases h
      exact ⟨n, t, S, hn, R', p, u, f⟩

/-- **trjitt's handler of `SolanaLift.Asm`'s programs makes the system calls as `Sys` says and no other way**, on a
flat memory, for a configuration without stack gaps that checks alignment. -/
theorem handlesBack_asm (c : SyscallCfg) (hg : c.vm.enableStackFrameGaps = false) (ha : c.checkAligned = true) :
    HandlesBack (Refine.asmHandler c) := by
  intro k s vm hk R
  refine back_of_out hg R ?_
  simp only [sysKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact out_sha c hg ha R
  · exact out_memcpy c hg R
  · exact out_memset c hg R
  · exact out_log c

/-! ## Steps of the machine, back -/

section steps
variable {prog : VerifiedProgram} {sys : SyscallHandler}

/-- A run that ends with success had fuel and units. -/
theorem ok_pos {j : Nat} {vm v : VmState} (h : runFuel prog sys j vm = .halt .ok v) : 0 < j ∧ 0 < vm.cu.toInt := by
  cases j with
  | zero => simp [runFuel] at h
  | succ j =>
    refine ⟨Nat.succ_pos _, ?_⟩
    apply Classical.byContradiction
    intro hc
    have hle : vm.cu ≤ 0 := Int64.le_iff_toInt_le.mpr (by rw [show (0 : Int64).toInt = 0 from rfl]; omega)
    simp [runFuel, stepInsn, hle] at h

/-- A step that stops with a fault ends no run with success. -/
theorem halt_not_ok {vm : VmState} {c : ExitCode} (hs : ∃ w, stepInsn prog sys vm = .halt c w) (hc : c ≠ .ok) {j : Nat}
    {v : VmState} (h : runFuel prog sys j vm = .halt .ok v) : False := by
  obtain ⟨w, e⟩ := hs
  cases j with
  | zero => simp [runFuel] at h
  | succ j =>
    simp only [runFuel, e] at h
    injection h with h1
    exact hc h1

theorem Steps.drop {m : Nat} {vm vm' : VmState} (h : Steps prog m vm vm' sys) {j : Nat} (hm : m ≤ j) :
    runFuel prog sys j vm = runFuel prog sys (j - m) vm' := by
  have := h (j - m)
  rwa [Nat.add_sub_cancel' hm] at this

end steps

section back
variable {prog : VerifiedProgram} {fs : List Code}

/-- A described instruction that a run ending with success makes is one `Op` takes `s` by. -/
theorem op_back (P : Is prog fs) (sys : SyscallHandler) {i : Insn} (hd : Insn.described i = true) (hr : Insn.regsOk i = true)
    {vm : VmState} {s : St} (R : VRel vm s) (hi : prog.insns[vm.pc]? = some (some i)) {j : Nat} {v : VmState}
    (h : runFuel prog sys j vm = .halt .ok v) : ∃ t, Op i s t := by
  obtain ⟨-, hc⟩ := ok_pos h
  obtain ⟨c0, c1, c2, -⟩ := step_at P.size hi hc
  cases i with
  | alu64Imm op d im =>
    simp only [Insn.regsOk, decide_eq_true_eq] at hr
    cases e : evalAlu64 .v3 op true (s.reg d) (sext32To64 im) with
    | some x => exact ⟨_, .aluImm op d im s x e⟩
    | none =>
      refine (halt_not_ok (c := .divByZeroOrOverflow) ?_ (by decide) h).elim
      simp only [stepInsn, c0, c1, c2, ite_false, P.version]
      rw [show VmState.getReg { vm with cu := vm.cu - 1 } d = s.reg d from R.reg d hr, e]
      exact ⟨_, rfl⟩
  | alu64Reg op d r =>
    simp only [Insn.regsOk, Bool.and_eq_true, decide_eq_true_eq] at hr
    cases e : evalAlu64 .v3 op false (s.reg d) (s.reg r) with
    | some x => exact ⟨_, .aluReg op d r s x e⟩
    | none =>
      refine (halt_not_ok (c := .divByZeroOrOverflow) ?_ (by decide) h).elim
      simp only [stepInsn, c0, c1, c2, ite_false, P.version]
      rw [show VmState.getReg { vm with cu := vm.cu - 1 } d = s.reg d from R.reg d hr.1,
        show VmState.getReg { vm with cu := vm.cu - 1 } r = s.reg r from R.reg r hr.2, e]
      exact ⟨_, rfl⟩
  | lddw d x => exact ⟨_, .const d x s⟩
  | ldx w d r o =>
    simp only [Insn.regsOk, Bool.and_eq_true, decide_eq_true_eq] at hr
    by_cases hrd : s.mem.reads (s.reg r + off o) w.bytes
    · cases w with
      | b1 => exact ⟨_, .ld8 d r o s hrd⟩
      | b2 => exact ⟨_, .ld16 d r o s hrd⟩
      | b4 => exact ⟨_, .ld32 d r o s hrd⟩
      | b8 => exact ⟨_, .ld64 d r o s hrd⟩
    · refine (halt_not_ok (c := .accessViolation) ?_ (by decide) h).elim
      have e : vm.mem.load w (vm.getReg r + off o) = none := by
        cases el : vm.mem.load w (vm.getReg r + off o) with
        | none => rfl
        | some x => exact (hrd (by rw [← R.mem, ← R.reg r hr.2]; exact reads_of_load R.flat el)).elim
      simp only [off] at e
      simp only [stepInsn, c0, c1, c2, ite_false, GuestMem.loadWithCfg, P.gaps, Bool.not_false, ite_true]
      rw [show VmState.getReg { vm with cu := vm.cu - 1 } r = vm.getReg r from rfl, e]
      exact ⟨_, rfl⟩
  | stx w d r o =>
    simp only [Insn.regsOk, Bool.and_eq_true, decide_eq_true_eq] at hr
    have store_none : ¬ s.mem.writes (s.reg d + off o) w.bytes → ∃ w', stepInsn prog sys vm = .halt .accessViolation w' := by
      intro hw
      have e : vm.mem.store w (vm.getReg d + off o) (vm.getReg r) = none := by
        cases el : vm.mem.store w (vm.getReg d + off o) (vm.getReg r) with
        | none => rfl
        | some x => exact (hw (by rw [← R.mem, ← R.reg d hr.1]; exact writes_of_store R.flat el)).elim
      simp only [off] at e
      simp only [stepInsn, c0, c1, c2, ite_false, GuestMem.storeWithCfg, P.gaps, Bool.not_false, ite_true]
      rw [show VmState.getReg { vm with cu := vm.cu - 1 } d = vm.getReg d from rfl,
        show VmState.getReg { vm with cu := vm.cu - 1 } r = vm.getReg r from rfl, e]
      exact ⟨_, rfl⟩
    cases w with
    | b8 =>
      by_cases hw : s.mem.writes (s.reg d + off o) 8
      · exact ⟨_, .st64 d r o s hw⟩
      · exact (halt_not_ok (store_none hw) (by decide) h).elim
    | b4 =>
      by_cases hw : s.mem.writes (s.reg d + off o) 4
      · exact ⟨_, .st32 d r o s hw⟩
      · exact (halt_not_ok (store_none hw) (by decide) h).elim
    | b1 => simp [Insn.described] at hd
    | b2 => simp [Insn.described] at hd
  | alu32Imm => simp [Insn.described] at hd
  | alu32Reg => simp [Insn.described] at hd
  | endian => simp [Insn.described] at hd
  | stImm => simp [Insn.described] at hd
  | ja => simp [Insn.described] at hd
  | jcc64Imm => simp [Insn.described] at hd
  | jcc64Reg => simp [Insn.described] at hd
  | jcc32Imm => simp [Insn.described] at hd
  | jcc32Reg => simp [Insn.described] at hd
  | callImm => simp [Insn.described] at hd
  | callSyscall => simp [Insn.described] at hd
  | callReg => simp [Insn.described] at hd
  | exit => simp [Insn.described] at hd

/-- Described instructions in a row, back. -/
theorem ops_back (P : Is prog fs) (sys : SyscallHandler) :
    ∀ {is : List Insn}, is.all Insn.described = true → is.all Insn.regsOk = true → ∀ {s : St} {vm : VmState} {j : Nat}
      {v : VmState}, VRel vm s → At prog vm.pc (flat is) → runFuel prog sys j vm = .halt .ok v →
      ∃ t vm', Ops is s t ∧ EndsIn prog sys vm is.length is.length t (vm.pc + (flat is).length) vm' ∧ is.length ≤ j
  | [], _, _, s, vm, _, _, R, _, _ => ⟨s, vm, .nil s, ⟨Steps.zero _ _ sys, R, rfl, by simp, rfl⟩, Nat.zero_le _⟩
  | i :: is, hd, hr, s, vm, j, v, R, A, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hd hr
    have A' : At prog vm.pc (slots i ++ flat is) := A
    have hi : prog.insns[vm.pc]? = some (some i) := by cases i <;> exact A'.head
    obtain ⟨t1, o⟩ := op_back P sys hd.1 hr.1 R hi h
    obtain ⟨hj, hc⟩ := ok_pos h
    obtain ⟨vm1, e1⟩ := o.run P hr.1 R hi hc sys
    have r1 : runFuel prog sys (j - 1) vm1 = .halt .ok v := (Steps.drop e1.steps hj).symm.trans h
    obtain ⟨t, vm2, O, e2, l2⟩ := ops_back P sys hd.2 hr.2 e1.rel (by rw [e1.pc]; exact A'.right) r1
    refine ⟨t, vm2, .cons o O, ?_, by simp only [List.length_cons]; omega⟩
    have := e1.trans e2
    rw [e1.pc] at this
    rw [show (i :: is).length = 1 + is.length by simp; omega,
      show (flat (i :: is)).length = (slots i).length + (flat is).length by simp [flat], ← Nat.add_assoc]
    exact this

/-- What a run that ends with success gives of a piece `c` it runs from `vm`, which is `s`: `c`'s `Runs`, the machine
where that leaves it, and the rest of the run. -/
def Back (prog : VerifiedProgram) (sys : SyscallHandler) (fs : List Code) (c : Code) (j : Nat) : Prop :=
  ∀ {s : St} {vm v : VmState} {q : Outs}, VRel vm s → At prog vm.pc (c.emit (start fs) q) → q.There prog vm.pc c → runFuel prog sys j vm = .halt .ok v →
    ∃ d n o m vm' p, Runs fs d c s n o ∧ EndsIn prog sys vm m n o.st p vm' ∧ o.Lands prog (vm.pc + c.len) p ∧ m ≤ j ∧
      runFuel prog sys (j - m) vm' = .halt .ok v

/-- A return, back. -/
theorem leaving_back (P : Is prog fs) (sys : SyscallHandler) (w : Option Int32) {s : St} {vm v : VmState} {j : Nat} (R : VRel vm s) (A : At prog vm.pc (leaving w))
    (h : runFuel prog sys j vm = .halt .ok v) :
    ∃ vm' p, Ends prog vm (leavingUnits w) (s.leaving w) p vm' sys ∧ prog.insns[p]? = some (some .exit) ∧ leavingUnits w ≤ j ∧ runFuel prog sys (j - leavingUnits w) vm' = .halt .ok v := by
  obtain ⟨hj, hc⟩ := ok_pos h
  have l : leavingUnits w ≤ 1 := by cases w <;> simp [leavingUnits]
  obtain ⟨vm', p, e, x⟩ := leaving_run P w R A (by omega) sys
  exact ⟨vm', p, e, x, by omega, (Steps.drop e.steps (by omega)).symm.trans h⟩

theorem back_lt (P : Is prog fs) (hd : fs.all Code.described = true) {sys : SyscallHandler} (H : HandlesBack sys) :
    ∀ k j, j < k → ∀ c : Code, c.ok = true → c.described = true → Back prog sys fs c j := by
  intro k
  induction k with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero _)
  | succ k IH =>
    intro j hj c
    induction c generalizing j with
    | ops is =>
      intro hok hdc s vm v q R A _ h
      simp only [Code.described, Bool.or_eq_true] at hdc
      by_cases hs : (sysOf is).isSome = true
      · obtain ⟨key, hk⟩ := Option.isSome_iff_exists.mp hs
        have e := sysOf_some hk
        subst e
        have hkey : key ∈ sysKeys := List.contains_iff_mem.mp
          (by simpa only [Code.ok, List.all_cons, List.all_nil, Insn.regsOk, Bool.and_true] using hok)
        have hi : prog.insns[vm.pc]? = some (some (.callSyscall key)) := A.head
        obtain ⟨hj0, hc⟩ := ok_pos h
        obtain ⟨c0, c1, c2, c3⟩ := step_at P.size hi hc
        have R1 : VRel { vm with cu := vm.cu - 1, pc := vm.pc + 1 } s := R.of_eq rfl rfl
        obtain ⟨H1, H2⟩ := H hkey R1
        cases e : sys key { vm with cu := vm.cu - 1, pc := vm.pc + 1 } with
        | halt code w =>
          refine (halt_not_ok (c := code) ?_ (H1 code w e) h).elim
          simp only [stepInsn, c0, c1, c2, ite_false]
          rw [show Insn.slots (.callSyscall key) = 1 from rfl, e]
          exact ⟨_, rfl⟩
        | cont vm1 =>
          obtain ⟨n, t, S, -, R2, p1, u1, f1⟩ := H2 vm1 e
          have st : Steps prog 1 vm vm1 sys := Steps.one (by
            simp only [stepInsn, c0, c1, c2, ite_false]
            rw [show Insn.slots (.callSyscall key) = 1 from rfl, e])
          refine ⟨0, n + 1, .on t, 1, vm1, vm.pc + 1, .sys S, ⟨st, R2, ?_, ?_, f1⟩, rfl, hj0, (Steps.drop st hj0).symm.trans h⟩
          · exact p1
          · rw [u1]; show (vm.cu - 1).toInt - n = _; omega
      · have hall := hdc.resolve_right hs
        obtain ⟨t, vm', O, e, hl⟩ := ops_back P sys hall hok R A h
        exact ⟨0, is.length, .on t, is.length, vm', _, .ops O, e, rfl, hl, (Steps.drop e.steps hl).symm.trans h⟩
    | seq a b iha ihb =>
      intro hok hdc s vm v q R A T h
      simp only [Code.ok, Code.described, Bool.and_eq_true] at hok hdc
      have A' : At prog vm.pc (a.emit (start fs) (q.back b.len) ++ b.emit (start fs) q) := A
      obtain ⟨d1, n1, o1, m1, vm1, p1, X1, e1, L1, l1, r1⟩ := iha j hj hok.1 hdc.1 R A'.left (There.fst T) h
      cases o1 with
      | ret t1 => exact ⟨d1, n1, .ret t1, m1, vm1, p1, .seqRet X1, e1, L1, l1, r1⟩
      | on t1 =>
        cases L1
        have A2 := A'.right
        rw [a.emit_length] at A2
        obtain ⟨d2, n2, o2, m2, vm2, p2, X2, e2, L2, l2, r2⟩ :=
          ihb (j - m1) (by omega) hok.2 hdc.2 e1.rel (by rw [e1.pc]; exact A2) (by rw [e1.pc]; exact There.snd T) r1
        refine ⟨max d1 d2, n1 + n2, o2, m1 + m2, vm2, p2,
          .seq (X1.mono (Nat.le_max_left _ _)) (X2.mono (Nat.le_max_right _ _)), e1.trans e2, ?_, by omega,
          by rwa [show j - (m1 + m2) = j - m1 - m2 by omega]⟩
        rwa [e1.pc, Nat.add_assoc] at L2
    | «unless» cnd b ihb =>
      intro hok hdc s vm v q R A T h
      simp only [Code.ok, Code.described, Bool.and_eq_true, decide_eq_true_eq] at hok hdc
      obtain ⟨hj0, hc⟩ := ok_pos h
      obtain ⟨vm1, e1⟩ := cnd.run P hok.1.1 _ R A.head hc sys
      have r1 : runFuel prog sys (j - 1) vm1 = .halt .ok v := (Steps.drop e1.steps hj0).symm.trans h
      cases hh : cnd.holds s with
      | true =>
        rw [hh, ite_eq_left rfl, jump_fwd _ _ hok.2, Nat.add_assoc] at e1
        exact ⟨0, 1, .on s, 1, vm1, _, .skip hh, e1, rfl, hj0, r1⟩
      | false =>
        rw [hh] at e1
        simp only [Bool.false_eq_true, ite_false] at e1
        obtain ⟨d2, n2, o2, m2, vm2, p2, X2, e2, L2, l2, r2⟩ :=
          ihb (j - 1) (by omega) hok.1.2 hdc e1.rel (by rw [e1.pc]; exact A.tail) (by rw [e1.pc]; exact There.inner T) r1
        refine ⟨d2, n2 + 1, o2, 1 + m2, vm2, p2, .enter hh X2, ?_, ?_, by omega,
          by rwa [show j - (1 + m2) = j - 1 - m2 by omega]⟩
        · have := EndsIn.trans e1 e2
          rwa [Nat.add_comm 1 n2] at this
        · rwa [e1.pc, Nat.add_assoc] at L2
    | ite cnd a b iha ihb =>
      intro hok hdc s vm v q R A T h
      simp only [Code.ok, Code.described, Bool.and_eq_true, decide_eq_true_eq] at hok hdc
      obtain ⟨hj0, hc⟩ := ok_pos h
      have A' : At prog vm.pc ((some (cnd.jump (Int16.ofNat (b.len + 1))) :: b.emit (start fs) (q.back (1 + a.len))) ++
        (some (.ja (Int16.ofNat a.len)) :: a.emit (start fs) q)) := A
      obtain ⟨vm1, e1⟩ := cnd.run P hok.1.1.1.1 _ R A'.left.head hc sys
      have r1 : runFuel prog sys (j - 1) vm1 = .halt .ok v := (Steps.drop e1.steps hj0).symm.trans h
      have A2 := A'.right
      simp only [List.length_cons, b.emit_length] at A2
      cases hh : cnd.holds s with
      | true =>
        rw [hh, ite_eq_left rfl, jump_fwd _ _ hok.2] at e1
        obtain ⟨d2, n2, o2, m2, vm2, p2, X2, e2, L2, l2, r2⟩ :=
          iha (j - 1) (by omega) hok.1.1.1.2 hdc.1 e1.rel (by rw [e1.pc, show vm.pc + 1 + (b.len + 1) = vm.pc + (b.len + 1) + 1 by omega]; exact A2.tail)
            (by rw [e1.pc]; exact There.left T) r1
        refine ⟨d2, n2 + 1, o2, 1 + m2, vm2, p2, .left hh X2, ?_, ?_, by omega,
          by rwa [show j - (1 + m2) = j - 1 - m2 by omega]⟩
        · have := EndsIn.trans e1 e2
          rwa [Nat.add_comm 1 n2] at this
        · rwa [e1.pc, show vm.pc + 1 + (b.len + 1) + a.len = vm.pc + (1 + b.len + (1 + a.len)) by omega] at L2
      | false =>
        rw [hh] at e1
        simp only [Bool.false_eq_true, ite_false] at e1
        obtain ⟨d2, n2, o2, m2, vm2, p2, X2, e2, L2, l2, r2⟩ :=
          ihb (j - 1) (by omega) hok.1.1.2 hdc.2 e1.rel (by rw [e1.pc]; exact A'.left.tail) (by rw [e1.pc]; exact There.right T) r1
        have e3 := EndsIn.trans e1 e2
        cases o2 with
        | ret t2 =>
          refine ⟨d2, n2 + 1, .ret t2, 1 + m2, vm2, p2, .rightRet hh X2, ?_, L2, by omega,
            by rwa [show j - (1 + m2) = j - 1 - m2 by omega]⟩
          rwa [Nat.add_comm 1 n2] at e3
        | on t2 =>
          cases L2
          rw [e1.pc] at e3
          obtain ⟨hj2, hc2⟩ := ok_pos r2
          obtain ⟨vm4, e4⟩ := ja_run P _ e3.rel (by rw [e3.pc]; rwa [show vm.pc + 1 + b.len = vm.pc + (b.len + 1) by omega, A2.head]) hc2 sys
          rw [e3.pc, jump_fwd _ _ hok.1.2] at e4
          refine ⟨d2, n2 + 2, .on t2, 1 + m2 + 1, vm4, vm.pc + 1 + b.len + 1 + a.len, .right hh X2, ?_, ?_, by omega, ?_⟩
          · have := EndsIn.trans e3 e4
            rwa [show 1 + n2 + 1 = n2 + 2 by omega] at this
          · simp only [Out.Lands, Code.len]; omega
          · have := (Steps.drop e4.steps hj2).symm.trans r2
            rwa [show j - 1 - m2 - 1 = j - (1 + m2 + 1) by omega] at this
    | ret w =>
      intro _ _ s vm v q R A _ h
      obtain ⟨vm', p, e, x, l, r⟩ := leaving_back P sys w R A h
      exact ⟨0, _, .ret (s.leaving w), _, vm', p, .ret, e, x, l, r⟩
    | guard cnd w =>
      intro hok _ s vm v q R A T h
      obtain ⟨hj0, hc⟩ := ok_pos h
      obtain ⟨vm1, e1⟩ := cnd.run P hok _ R A.head hc sys
      have r1 : runFuel prog sys (j - 1) vm1 = .halt .ok v := (Steps.drop e1.steps hj0).symm.trans h
      cases hh : cnd.holds s with
      | false =>
        rw [hh] at e1
        exact ⟨0, 1, .on s, 1, vm1, _, .pass hh, e1, rfl, hj0, r1⟩
      | true =>
        obtain ⟨T1, T2⟩ := T w List.mem_cons_self
        simp only [Code.len] at T1 T2
        rw [hh, ite_eq_left rfl, jump_fwd _ _ (by omega)] at e1
        obtain ⟨vm', p, e, x, l, r⟩ := leaving_back P sys w e1.rel (by rw [e1.pc]; exact T1) r1
        exact ⟨0, _, .ret (s.leaving w), _, vm', p, .out hh, EndsIn.trans e1 e, x, by omega, by rwa [Nat.sub_sub] at r⟩
    | loop b cnd ihb =>
      intro hok hdc s vm v q R A T h
      have hok' := hok
      have hdc' := hdc
      simp only [Code.ok, Code.described, Bool.and_eq_true, decide_eq_true_eq] at hok hdc
      have A' : At prog vm.pc (b.emit (start fs) (q.back 1) ++ [some (cnd.jump (Int16.ofInt (-(b.len + 1 : Nat))))]) := A
      obtain ⟨d1, n1, o1, m1, vm1, p1, X1, e1, L1, l1, r1⟩ := ihb j hj hok.1.2 hdc R A'.left (There.body T) h
      cases o1 with
      | ret t1 => exact ⟨d1, n1, .ret t1, m1, vm1, p1, .loopRet X1, e1, L1, l1, r1⟩
      | on t1 =>
        cases L1
        have A2 := A'.right
        rw [b.emit_length] at A2
        obtain ⟨hj1, hc1⟩ := ok_pos r1
        obtain ⟨vm2, e2⟩ := cnd.run P hok.1.1 _ e1.rel (by rw [e1.pc]; exact A2.head) hc1 sys
        have r2 : runFuel prog sys (j - m1 - 1) vm2 = .halt .ok v := (Steps.drop e2.steps hj1).symm.trans r1
        cases hh : cnd.holds t1 with
        | false =>
          rw [show cnd.holds (Out.on t1).st = false from hh] at e2
          simp only [Bool.false_eq_true, ite_false] at e2
          refine ⟨d1, n1 + 1, .on t1, m1 + 1, vm2, _, .done X1 hh, e1.trans e2, ?_, by omega,
            by rwa [show j - (m1 + 1) = j - m1 - 1 by omega]⟩
          simp only [e1.pc, Out.Lands, Code.len, Nat.add_assoc]
        | true =>
          rw [show cnd.holds (Out.on t1).st = true from hh, ite_eq_left rfl, e1.pc, jump_back _ _ hok.2] at e2
          obtain ⟨d3, n3, o3, m3, vm3, p3, X3, e3, L3, l3, r3⟩ :=
            IH (j - m1 - 1) (by omega) (.loop b cnd) hok' hdc' e2.rel (by rw [e2.pc]; exact A) (by rw [e2.pc]; exact T) r2
          refine ⟨max d1 d3, n1 + 1 + n3, o3, m1 + 1 + m3, vm3, p3,
            .again (X1.mono (Nat.le_max_left _ _)) hh (X3.mono (Nat.le_max_right _ _)), (e1.trans e2).trans e3, ?_, by omega,
            by rwa [show j - (m1 + 1 + m3) = j - m1 - 1 - m3 by omega]⟩
          rwa [e2.pc] at L3
    | call f =>
      intro _ _ s vm v q R A _ h
      have hi : prog.insns[vm.pc]? = some (some (.callImm (start fs f))) := A.head
      obtain ⟨hj0, hc⟩ := ok_pos h
      obtain ⟨c0, c1, c2, c3⟩ := step_at P.size hi hc
      cases hf : fs[f]? with
      | none =>
        have hlen : fs.length ≤ f := by simpa using hf
        have ht : prog.numSlots ≤ start fs f := by
          rw [P.slots]
          unfold start
          rw [List.take_of_length_le hlen]
          rw [text, List.length_flatMap]
          exact Nat.le_of_eq (congrArg List.sum (List.map_congr_left fun c _ => Code.whole_length _ c))
        refine (halt_not_ok (c := .invalidCallTarget) ?_ (by decide) h).elim
        simp only [stepInsn, c0, c1, c2, ite_false]
        rw [ite_eq_left (by simp [ht])]
        exact ⟨_, rfl⟩
      | some b =>
        obtain ⟨Af, hs⟩ := P.at_ hf
        have hb : b.ok = true := List.all_eq_true.mp P.ok b (List.mem_of_getElem? hf)
        have hbd : b.described = true := List.all_eq_true.mp hd b (List.mem_of_getElem? hf)
        obtain ⟨i0, l0, h0⟩ := b.emit_head (start fs) b.out [some .exit] ⟨_, _, rfl⟩
        have hns : prog.insns[start fs f]!.isNone = false := by
          rw [h0] at Af
          rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Af.head]; rfl
        by_cases hdep : vm.frames.size + 1 ≥ 64
        · refine (halt_not_ok (c := .callDepthExceeded) ?_ (by decide) h).elim
          simp only [stepInsn, c0, c1, c2, ite_false]
          rw [ite_eq_right (by simp only [hns, Bool.or_false, decide_eq_true_eq]; omega),
            ite_eq_left (by rw [P.depth]; exact hdep)]
          exact ⟨_, rfl⟩
        let fr : CallFrame := ⟨vm.getReg 6, vm.getReg 7, vm.getReg 8, vm.getReg 9, vm.getReg 10, vm.pc + 1⟩
        let v1 : VmState := { (vm.setReg 10 (vm.getReg 10 + 4096)) with
          cu := vm.cu - 1, frames := vm.frames.push fr, pc := start fs f }
        have s1 : stepInsn prog sys vm = .cont v1 := by
          simp only [stepInsn, c0, c1, c2, ite_false]
          rw [ite_eq_right (by simp only [hns, Bool.or_false, decide_eq_true_eq]; omega),
            ite_eq_right (by rw [P.depth]; exact hdep)]
          simp only [callFrameBump, P.version, P.gaps, P.frame]
          rfl
        have R1 : VRel v1 s.enter := by
          have := R.set 10 (vm.getReg 10 + 4096) (by decide)
          rw [R.reg 10 (by decide)] at this
          refine VRel.of_eq this ?_ rfl
          show (vm.setReg 10 (vm.getReg 10 + 4096)).regs = _
          rw [R.reg 10 (by decide)]
        obtain ⟨d2, n2, o2, m2, v2, p2, X2, e2, L2, l2, r2⟩ :=
          IH (j - 1) (by omega) b hb hbd R1 Af.left (P.there hf) ((Steps.drop (Steps.one s1) hj0).symm.trans h)
        have A3 := Af.right
        rw [b.emit_length] at A3
        have x2 : prog.insns[v2.pc]? = some (some .exit) := by
          rw [e2.pc]
          cases o2 with
          | on t => rw [show p2 = start fs f + b.len from L2]; exact A3.head
          | ret t => exact L2
        obtain ⟨hj2, hc2⟩ := ok_pos r2
        obtain ⟨k0, k1, k2, k3⟩ := step_at (vm := v2) P.size x2 hc2
        have fr2 : v2.frames = vm.frames.push fr := e2.frames
        have cu2 : v2.cu.toInt = vm.cu.toInt - 1 - n2 := by rw [e2.cu]; show (vm.cu - 1).toInt - n2 = _; omega
        let v3 : VmState := { (((((v2.setReg 6 fr.savedR6).setReg 7 fr.savedR7).setReg 8 fr.savedR8).setReg 9
          fr.savedR9).setReg 10 fr.savedR10) with cu := v2.cu - 1, frames := vm.frames, pc := vm.pc + 1 }
        have s3 : stepInsn prog sys v2 = .cont v3 := by
          simp only [stepInsn, k0, k1, k2, ite_false]
          rw [ite_eq_left (by rw [fr2]; simp)]
          simp only [fr2, back!_push, Array.pop_push]
          rfl
        refine ⟨d2 + 1, n2 + 2, .on (s.leave o2.st), m2 + 2, v3, vm.pc + 1, .call hf X2, ⟨?_, ?_, rfl, ?_, rfl⟩, rfl, by omega, ?_⟩
        · have := (Steps.one s1).trans (e2.steps.trans (Steps.one s3))
          rwa [show 1 + (m2 + 1) = m2 + 2 by omega] at this
        · have R3 := ((((e2.rel.set 6 fr.savedR6 (by decide)).set 7 fr.savedR7 (by decide)).set 8 fr.savedR8 (by decide)).set 9
            fr.savedR9 (by decide)).set 10 fr.savedR10 (by decide)
          have : VRel v3 _ := R3.of_eq rfl rfl
          refine ⟨this.size, fun q hq => ?_, this.flat, this.mem⟩
          rw [this.reg q hq]
          simp only [St.set_reg, Regs.set_apply, Out.st, St.leave]
          have r6 := R.reg 6 (by decide); have r7 := R.reg 7 (by decide); have r8 := R.reg 8 (by decide)
          have r9 := R.reg 9 (by decide); have r10 := R.reg 10 (by decide)
          by_cases h10 : q = 10
          · subst h10; simp [fr, r10]
          by_cases h9 : q = 9
          · subst h9; simp [fr, r9]
          by_cases h8 : q = 8
          · subst h8; simp [fr, r8]
          by_cases h7 : q = 7
          · subst h7; simp [fr, r7]
          by_cases h6 : q = 6
          · subst h6; simp [fr, r6]
          simp only [h10, h9, h8, h7, h6, ite_false]
          rw [ite_eq_right]
          intro ⟨a, b⟩
          have a := UInt8.le_iff_toNat_le.mp a; have b := UInt8.le_iff_toNat_le.mp b
          have e : ∀ k : UInt8, q ≠ k → q.toNat ≠ k.toNat := fun k h c => h (UInt8.toNat_inj.mp c)
          have := e 10 h10; have := e 9 h9; have := e 8 h8; have := e 7 h7; have := e 6 h6
          simp only [UInt8.reduceToNat] at *
          omega
        · show (v2.cu - 1).toInt = _
          rw [k3, cu2]; omega
        · have := (Steps.drop (Steps.one s3) hj2).symm.trans r2
          rwa [show j - 1 - m2 - 1 = j - (m2 + 2) by omega] at this

theorem back (P : Is prog fs) (hd : fs.all Code.described = true) {sys : SyscallHandler} (H : HandlesBack sys)
    (j : Nat) (c : Code) (hc : c.ok = true) (hdc : c.described = true) : Back prog sys fs c j :=
  back_lt P hd H (j + 1) j (Nat.lt_succ_self j) c hc hdc

/-- **A run that ends with success is a `Runs` of the entry.** Where the machine, started at the entry of an
assembled program with no frames, in a state that is `s`, comes to its end under a handler that makes the system
calls as `Sys` says and no other way, the entry function's `Runs` takes `s` to a state that the machine's last state
is, in units the machine had, and the run took one more for the `exit`. -/
theorem Runs.of_ok (P : Is prog fs) (hd : fs.all Code.described = true) {sys : SyscallHandler} (H : HandlesBack sys)
    {c : Code} (hf : fs[0]? = some c) {s : St} {vm : VmState} (R : VRel vm s) (hp : vm.pc = 0) (hfr : vm.frames = #[])
    {k : Nat} {v : VmState} (h : runFuel prog sys k vm = .halt .ok v) :
    ∃ d n o, Runs fs d c s n o ∧ ((n + 1 : Nat) : Int) ≤ vm.cu.toInt ∧ VRel v o.st ∧
      v.cu.toInt = vm.cu.toInt - (n + 1 : Nat) := by
  obtain ⟨A, -⟩ := P.at_ hf
  have T := P.there hf
  rw [show start fs 0 = vm.pc by rw [hp]; simp [start]] at A T
  have hc : c.ok = true := List.all_eq_true.mp P.ok c (List.mem_of_getElem? hf)
  have hdc : c.described = true := List.all_eq_true.mp hd c (List.mem_of_getElem? hf)
  obtain ⟨d, n, o, m, vm', p, X, e, L, hm, r⟩ := back P hd H k c hc hdc R A.left T h
  have A2 := A.right
  rw [c.emit_length] at A2
  have x : prog.insns[vm'.pc]? = some (some .exit) := by
    rw [e.pc]
    cases o with
    | on t => rw [show p = _ from L]; exact A2.head
    | ret t => exact L
  obtain ⟨hj, hcu⟩ := ok_pos r
  obtain ⟨k0, k1, k2, k3⟩ := step_at (vm := vm') P.size x hcu
  have s3 : stepInsn prog sys vm' = .halt .ok { vm' with cu := vm'.cu - 1 } := by
    simp only [stepInsn, k0, k1, k2, ite_false]
    rw [ite_eq_right (by rw [e.frames, hfr]; simp)]
  obtain ⟨j, hj'⟩ : ∃ j, k - m = j + 1 := ⟨k - m - 1, by omega⟩
  rw [hj'] at r
  simp only [runFuel, s3] at r
  injection r with _ r
  subst r
  have ecu := e.cu
  refine ⟨d, n, o, X, by omega, e.rel.of_eq rfl rfl, ?_⟩
  show (vm'.cu - 1).toInt = _
  rw [k3, ecu]
  omega

/-- **And an `Exec`, where the entry function has no return of its own.** -/
theorem Exec.of_ok (P : Is prog fs) (hd : fs.all Code.described = true) {sys : SyscallHandler} (H : HandlesBack sys)
    {c : Code} (hf : fs[0]? = some c) (hs : c.straight = true) {s : St} {vm : VmState} (R : VRel vm s) (hp : vm.pc = 0) (hfr : vm.frames = #[])
    {k : Nat} {v : VmState} (h : runFuel prog sys k vm = .halt .ok v) :
    ∃ d n t, Exec fs d c s n t ∧ ((n + 1 : Nat) : Int) ≤ vm.cu.toInt ∧ VRel v t ∧
      v.cu.toInt = vm.cu.toInt - (n + 1 : Nat) := by
  obtain ⟨d, n, o, X, r⟩ := Runs.of_ok P hd H hf R hp hfr h
  obtain ⟨t, rfl⟩ := X.straight hs
  exact ⟨d, n, t, X, r⟩

/-- **The same under the handler of an assembled program** (`Is.handles`). -/
theorem Is.accepts_runs (P : Is prog fs) (hd : fs.all Code.described = true) {c : Code} (hf : fs[0]? = some c) {s : St}
    {vm : VmState} (R : VRel vm s) (hp : vm.pc = 0) (hfr : vm.frames = #[]) {k : Nat} {v : VmState}
    (h : runFuel prog (Refine.asmHandler (.ofProgram prog)) k vm = .halt .ok v) :
    ∃ d n o, Runs fs d c s n o ∧ ((n + 1 : Nat) : Int) ≤ vm.cu.toInt ∧ VRel v o.st ∧
      v.cu.toInt = vm.cu.toInt - (n + 1 : Nat) :=
  Runs.of_ok P hd (handlesBack_asm _ P.gaps rfl) hf R hp hfr h

theorem Is.accepts_exec (P : Is prog fs) (hd : fs.all Code.described = true) {c : Code} (hf : fs[0]? = some c) (hs : c.straight = true) {s : St}
    {vm : VmState} (R : VRel vm s) (hp : vm.pc = 0) (hfr : vm.frames = #[]) {k : Nat} {v : VmState}
    (h : runFuel prog (Refine.asmHandler (.ofProgram prog)) k vm = .halt .ok v) :
    ∃ d n t, Exec fs d c s n t ∧ ((n + 1 : Nat) : Int) ≤ vm.cu.toInt ∧ VRel v t ∧
      v.cu.toInt = vm.cu.toInt - (n + 1 : Nat) :=
  Exec.of_ok P hd (handlesBack_asm _ P.gaps rfl) hf hs R hp hfr h

end back

/-- The hypotheses hold together: the program that hashes `abc`, assembled and run as `abc_runs` says, ran its entry
as an `Exec`. -/
theorem abc_back {out : Assembled} (h : assemble hashAbc ByteArray.empty = .ok out) :
    ∃ d n t, Exec hashAbc d (.ops [.callSyscall sysSha256]) abcSt n t := by
  obtain ⟨P, -⟩ := assemble_is h (by decide +kernel) (by decide +kernel)
  obtain ⟨vm', hr, -⟩ := abc_runs h
  obtain ⟨d, n, t, X, -⟩ := P.accepts_exec (c := .ops [.callSyscall sysSha256]) (by decide) rfl rfl abc_rel rfl rfl hr
  exact ⟨d, n, t, X⟩

#assert_std_axioms handlesBack_asm Runs.of_ok Exec.of_ok Is.accepts_exec abc_back

end SolanaLift.Asm
