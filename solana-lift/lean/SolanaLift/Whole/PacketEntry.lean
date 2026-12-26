-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.Submission
import SolanaLift.Ran.CourseRun

/-!
# Loading the packet at the entry of the emitted file

The model has an empty read-only window and a 32 KiB heap. The loader
may have read-only bytes, including the program itself. Its account buffer
must agree in full. The remaining machine checks are the eleven registers
and the compute budget after allocating the heap.
-/

namespace SolanaLift.SolanaSquared.Whole.Packet
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit
open PanZk.Zkvm.SolanaSquared.Book (Dg)
open SolanaLift.Ran SolanaLift.Refine
set_option autoImplicit false

theorem calls_of_handler {σ : Type} {p : Svm.Program} {sys : SyscallHandler} {h : Svm.SyscallHandler σ}
    {F start init} {I : σ → Prop} (rel : HandlerRel p I sys h)
    (seen : ∀ k s e, Layout.Meets p h (fun key t env => key = k ∧ t = s ∧ env = e) F start init → I e) :
    Calls p sys h F start init := by
  intro k j s e witness states
  have step := rel k j s e states (seen k s e witness)
  revert step
  cases sys k j with
  | halt code _ => cases code <;> exact id
  | cont j' =>
    rintro ⟨s', e', answer, _, related, _⟩
    exact ⟨s', e', answer, related⟩

/-- Load the actual emitted program. The VM starts with the exact serialized
input of the model, including duplicated-account references. -/
theorem load_entry {out : Assembled} {c : Course} {j : VmState} {bs : List UInt8}
    (old : c.Older) (clean : c.Clean)
    (alike : Alike c.env.features out = true)
    (elf : Svm.Elf.load (Svm.Elf.configFor c.env.features false) out.elf = .ok c.rp.loaded)
    (buffer : c.sr.buffer.data.toList = bs) (heap : c.env.heapSize = 32768)
    (entry : Entry j) (mem : j.mem = memWith bs)
    (regs : ∀ r : Svm.Reg, r.val < 11 → j.regs[r.val]! = c.start.getReg r)
    (units : j.cu = Int64.ofInt c.start.cu) :
    ProgRel out.prog c.rp.program ∧ StateRel c.rp.program j c.start := by
  obtain ⟨program, _, first, _, _⟩ := alike_reads alike elf
  rw [← old.program] at program
  obtain ⟨one, beginBuf, j', same, _⟩ := start_same c old program first clean.units
  have rel := same.rel old.lower one
  refine ⟨program, entry.size, regs, entry.pc.trans (program.entry.trans first).symm,
    rel.cuSmall, units, ?_, ?_⟩
  · rw [entry.frames]
    trivial
  rw [mem]
  have matchesInput : inputOf_ c.start.mem = (memWith bs).input.data := by
    rw [beginBuf, ← buffer]
    show c.sr.buffer = ⟨c.sr.buffer.data.toList.toArray⟩
    rw [Array.toArray_toList]
  have limit : (memWith bs).input.data.size ≤ 2^32 := by
    rw [← matchesInput]; have := one.inputSize; omega
  have stack : (memWith bs).stack = (guest c.start.mem).stack := rfl
  have sameHeap : (memWith bs).heap = (guest c.start.mem).heap := by
    change _ = (⟨0x300000000, Svm.Bytes.zeros c.env.heapSize, true⟩ : MemRegion)
    rw [heap]
    rfl
  have g := guest_rel one old.lower
  refine .single ⟨0, ?_⟩ (stack.symm ▸ g.stack) rfl g.stackSmall (sameHeap.symm ▸ g.heap)
    rfl rfl one.region rfl matchesInput rfl ?_ rfl limit
  · rw [old.lower.ro]
    refine ⟨rfl, Nat.zero_le _, Nat.le_trans (Nat.le_add_right _ _) one.roSize, ?_⟩
    exact fun i hi => False.elim (Nat.not_lt_zero i hi)
  · change (memWith bs).input.data.size ≤ (inputOf_ c.start.mem).size
    rw [matchesInput]
    exact Nat.le_refl _

#assert_std_axioms calls_of_handler load_entry

/-- A producer for the alignment premise from loader, privilege, frame and
budget checks. Agreement of the programs and machines is proved here. -/
theorem aligned_of_elf {p : Packet} {out : Assembled} {sys : SyscallHandler} {j : VmState}
    {I : Dg} {ns : List Passed} {data : List UInt8} {W : World}
    {n u rp sr}
    (entry : Entry j) (mem : j.mem = inputOf W I ns data)
    (start :
      let top := p.input.beginTopLevel p.info 0
      Svm.maxInstructionStackDepth - top.stack.length = n + 1 ∧ top.push p.info = .ok u ∧
        p.env.bpfTarget? u p.info = some (rp, false))
    (checks :
      let c := p.course n u rp sr
      c.Older ∧ c.Clean ∧ Svm.heapCost c.env.heapSize ≤ c.cu ∧ c.env.heapSize = 32768 ∧
      c.sr.buffer.data.toList = inputBytes W I ns data ∧ Alike c.env.features out = true ∧
      Svm.Elf.load (Svm.Elf.configFor c.env.features false) out.elf = .ok c.rp.loaded ∧
      (∀ r : Svm.Reg, r.val < 11 → j.regs[r.val]! = c.start.getReg r) ∧
      j.cu = Int64.ofInt c.start.cu ∧
      Calls c.rp.program sys c.handler (c.start.cu+1) c.start c.ctx ∧
      One c.out.vm.mem ∧ (inputOf_ c.out.vm.mem).size = c.sr.buffer.size ∧
      (∀ i, i < c.instr.accounts.size → (c.sr.metas.getD i default).vmKeyAddr = headOf W ns i + 8) ∧
      (∀ (i : Nat) k sign, ns[i]? = some (Passed.new k sign false) →
        (Acc.mk (guest c.out.vm.mem) (headOf W ns i)).hw aLamports = (W k).hw aLamports) ∧
      (Svm.deserializeParameters (.ofFeatures c.env.features)
        (Svm.pullAccounts c.sr.regions c.instr c.out.env.txn c.out.vm.mem)
        c.instr false c.sr.preLens (c.sr.bufferAfter c.out.vm.mem.input)).1 = .ok () ∧
      c.done.txn.pop.2 = .ok ()) :
    p.Aligned out.prog sys j I ns data W := by
  obtain ⟨depth, push, target⟩ := start
  obtain ⟨old, clean, cost, heap, serialized, alike, elf, regs, units, rest⟩ := checks
  obtain ⟨prog, state⟩ := load_entry old clean alike elf serialized heap entry mem regs units
  exact ⟨n, u, rp, sr, depth, push, target, old, clean, cost, serialized, prog, state, rest⟩

/-- A failed top-level instruction refutes agreement with an accepted
execution, even if the admission and cost calculations succeeded. -/
#tooth tooth_call_failed : ∀ {day K Q I Vs out W W' t S ns data h j v bank raw p},
    Machine day K Q I Vs out ⟨W, W', t, S, inputOf W I ns data⟩ h j v →
    ShowsW W bank.get → prepare bank raw = some p → p.call.result ≠ .ok () →
    ¬ Supplied bank raw out h j I ns data W := by
  intro day K Q I Vs out W W' t S ns data h j v bank raw p run shown made failed request
  have ready := available run request
  obtain ⟨names, trace⟩ := ready.2 p made
  obtain ⟨eq, _, fee⟩ := p.prepared made
  rw [← eq] at shown
  exact failed (p.returned (p.replayed (p.onKeys shown ns) names fee trace).1)

#assert_std_axioms aligned_of_elf tooth_call_failed

end SolanaLift.SolanaSquared.Whole.Packet
