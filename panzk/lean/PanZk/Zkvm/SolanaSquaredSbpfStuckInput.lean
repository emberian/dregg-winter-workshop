-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfStuckReader
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputRun

/-! Read the exact failed-call buffer from the checked account walk and
sparse dictionary. The digest returned by the account walk is local to it.
The closing consumes a Stuck claim, so there is no transaction to commit. -/
namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
  {p next : Word} {claim : Dg}

theorem RefusedRun.msg (r : RefusedRun H Q mem sponge p claim next) :
    r.advice.getD 4 0#64 = inputMsg mem p := by
  rw [r.read]
  exact (heapWords_getD mem p 9 2 (by decide)).1

/-- Checked rows for both message keys. The account-change counter
returned to the run region is the sum over exactly those rows. -/
theorem RefusedRun.sequence (r : RefusedRun H Q mem sponge p claim next)
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge) :
    ∃ rows : List AccountRow, rows.length = 2 ∧
      AccountSequence H Q mem (ProgramOk mem) (CurveOk mem) p r.effects.invoked rows ∧
      r.changes = w64 (rows.map (AccountRow.changed mem)).sum := by
  have count : keyCount mem (inputMsg mem p) = 2#64 :=
    ((r.parsed.count.trans (congrArg (keyCount mem) r.msg)).symm.trans r.effects.refusal.addresses)
  have accounts := account_provides (mem := mem) hs hp program_provides curve_provides
  have checked := r.effects.accounts.use (Provides.restrict accounts (fun _ hc => hc.1)) rfl
  obtain ⟨xs, seq, _, _, _, _, changes⟩ :=
    AccountOk.sequence checked (by rw [count]; decide) (by rw [r.effects.balanced]) rfl
  refine ⟨xs, ?_, seq, ?_⟩
  · have len := congrArg List.length seq.indices
    rw [List.length_map, List.length_range, count] at len
    exact len
  · rw [r.effects.balanced] at changes
    exact changes

/-- All dictionary reads of input memory are the serialized bytes of this
very instruction and these checked accounts. A zero difference count in
this branch gives an empty list of differences, even before rollback. -/
theorem RefusedRun.serialized (r : RefusedRun H Q mem sponge p claim next)
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (sparse : SparseLifted mem sponge (r.advice.getD 0 0#64) r.machine.ret) :
    let touched := dictRowsFrom mem r.machine.dict 0 (r.machine.hdr.getD 18 0#64).toNat
    let buf := legacyBytes mem p r.dataAt r.len r.key
    buf.size = r.inputLen.toNat ∧ buf.size < 2^32 ∧
    InputCoverage mem p (r.advice.getD 7 0#64) touched ∧ differences mem p = [] ∧
    ∀ t ∈ touched, if isInputWord t then
      ∀ k < 8, inputByte t.before k =
        if 8*(wordPosition t).toNat+k < buf.size then
          (buf.get! (8*(wordPosition t).toNat+k)).toBitVec else 0#8
      else t.before = 0#64 := by
  obtain ⟨_, _, accounts, count⟩ := r.sequence hs hp
  obtain ⟨table, tail⟩ := r.layout.inputTable r.parsed r.msg
  obtain ⟨fit, _, short⟩ := r.parsed.inputBounds
  obtain ⟨hd, hn, size⟩ := r.machine.checked.inputFields
  have touched := (TouchResult.of_calls hs r.machine.touched).1
  obtain ⟨len, lim, cov, changes, reads⟩ := accounts.serialized count touched table tail sparse hs hd hn
    (size.symm.trans r.layout.input) short fit
  rw [r.effects.refusal.unchanged] at changes
  exact ⟨len.trans (congrArg BitVec.toNat size.symm), lim, cov, List.length_eq_zero_iff.mp changes.symm, reads⟩

open PanZk.Zkvm.SbpfChipletSound (Stmt wordLen)
open PanZk.Zkvm.SbpfSparseSound (sparseProgDigest touchedDigest tapeDigest numTouched)

/-- Compare the loader's mapped bytes with the serialized instruction,
including the last partial word. Region 25 supplies the CU bound and the
account and dictionary walks supply the word values. -/
theorem RefusedRun.matches_legacy (r : RefusedRun H Q mem sponge p claim next)
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (sparse : SparseLifted mem sponge (r.advice.getD 0 0#64) r.machine.ret)
    {i : Invocation} {st : Stmt}
    (machine : i.machine = st.cfg 200000#64) (code : i.code = st.codeWord)
    (height : i.sys.stackHeight = st.height) (aligned : i.sys.inputHostBase % 4 = 0)
    (ro : st.RoIs i.ro) (start : st.Starts i.start.mem i.start) (tape : st.tape = [])
    (cu : r.advice.getD 3 0#64 = st.cuUsed)
    (dict : st.dict = dictRowsFrom mem r.machine.dict 0 (r.machine.hdr.getD 18 0#64).toNat)
    (bytes : let buf := legacyBytes mem p r.dataAt r.len r.key
      ∀ t ∈ st.dict, ∀ k < wordLen st.inputLen t.addr,
        i.start.mem (t.addr + BitVec.ofNat 64 k) =
          if isInputWord t then
            if 8*(wordPosition t).toNat+k < buf.size then
              (buf.get! (8*(wordPosition t).toNat+k)).toBitVec else 0#8
          else 0#8) : i.Matches st := by
  refine ⟨machine, code, ?_, height, aligned, ro, ?_, start, tape⟩
  · rw [← cu]
    exact Nat.le_of_lt_succ r.cu
  · obtain ⟨_, _, _, _, reads⟩ := r.serialized hs hp sparse
    rw [← dict] at reads
    intro t ht k hk
    have lt : k < 8 := by unfold wordLen at hk; split at hk <;> omega
    rw [bytes t ht k hk]
    have read := reads t ht
    split <;> rename_i input
    · rw [if_pos input] at read
      exact (read k lt).symm
    · rw [if_neg input] at read
      simp [read]

/-- Build the opening against the actual dictionary in the run.
Its digest and length are consequences of the row walk. -/
theorem RefusedRun.loaded_of_legacy (r : RefusedRun H Q mem sponge p claim next)
    (hs : IsComp H Q sponge) {load : Loader} {i : Invocation} {st : Stmt}
    (fits : i.Matches st) (sized : st.Sized)
    (regs : st.regs 1 = 0x400000000#64 ∧ (∀ j, 2 ≤ j → j ≤ 9 → st.regs j = 0#64) ∧ st.regs 10 = 0x200001000#64)
    (heap : st.heapLen = 32768#64) (height : st.height = 1#64)
    (program : r.machine.program = digToDg (sparseProgDigest st (compToH H)))
    (dict : st.dict = dictRowsFrom mem r.machine.dict 0 (r.machine.hdr.getD 18 0#64).toNat)
    (tape : r.machine.calls = digToDg (tapeDigest st (compToH H)))
    (stack : r.machine.hdr.getD 39 0#64 = st.stackLen)
    (len : r.inputLen = st.inputLen) (cu : r.advice.getD 3 0#64 = st.cuUsed)
    (exit : r.advice.getD 17 0#64 = st.exitCode)
    (image : ∀ v : L2State, w64 v.slot = r.advice.getD 2 0#64 →
      get (wide (keyAtSpec mem (r.advice.getD 4 0#64) 0#64)) v.accounts =
        some (.svm ((mem ((mem (r.advice.getD 6 0#64)).1 + 9#64)).1.toNat + 5000) none (wide emptyData)) →
      load v (wide r.effects.salt) = some i) : r.Loaded load i st := by
  refine ⟨fits, sized, regs, heap, height, program, ?_, tape, stack, len, cu, ?_, exit, image⟩
  · have rows : dgToDig r.machine.rows = touchedDigest st (compToH H) := by
      unfold touchedDigest
      rw [dict]
      exact (TouchResult.of_calls hs r.machine.touched).2.1
    rw [← rows, digToDg_dgToDig]
  · simp [numTouched, dict, dictRowsFrom_length, BitVec.ofNat_toNat]

#assert_std_axioms RefusedRun.msg RefusedRun.sequence RefusedRun.serialized
  RefusedRun.matches_legacy RefusedRun.loaded_of_legacy

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
