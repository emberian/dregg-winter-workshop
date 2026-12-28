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

#assert_std_axioms RefusedRun.msg RefusedRun.sequence RefusedRun.serialized

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
