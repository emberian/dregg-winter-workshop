-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceRun
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputPosted
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputSerialized
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputBalances

/-! The dictionary, key, segment table, tail and accounts come from one
successful run. The two account arguments are the fields of the ledger
projection, so this layer needs no backend acceptance hypothesis. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
  {p next : Word} {claim : Dg} {rows : List AccountRow} {Program Curve : RegionPost}

theorem HeaderOk.inputFields {base len dict : Word} {image hdr : List Word} {program : Dg}
    (h : HeaderOk H mem base len image hdr dict program) :
    dict = base + (mem (base + 9#64)).2 ∧ hdr.getD 18 0#64 = (mem (base + 9#64)).1 ∧
    len = (mem (base + 20#64)).2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [h.dictAt, h.header]
    exact congrArg (base + ·) (heapWords_getD mem base 31 9 (by decide)).2
  · rw [h.header]
    exact (heapWords_getD mem base 31 9 (by decide)).1
  · have get := congrArg (fun xs : List Word => xs.getD 4 0#64) h.config
    have size : hdr.getD 41 0#64 = len := by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using get
    rw [← size, h.header]
    exact (heapWords_getD mem base 31 20 (by decide)).2

theorem JoinedRun.serialized (r : JoinedRun H Q mem sponge p claim next) (hs : IsComp H Q sponge)
    (sparse : SparseLifted mem sponge (r.advice.getD 0 0#64) r.machine.ret)
    (accounts : AccountSequence H Q mem Program Curve p r.effects.invoked rows)
    (count : r.changes = w64 (rows.map (AccountRow.changed mem)).sum) :
    let touched := dictRowsFrom mem r.machine.dict 0 (r.machine.hdr.getD 18 0#64).toNat
    let buf := legacyBytes mem p r.dataAt r.len r.key
    buf.size = r.inputLen.toNat ∧ buf.size < 2^32 ∧
    InputCoverage mem p (r.advice.getD 7 0#64) touched ∧
    r.changes.toNat = (differences mem p).length ∧
    ∀ t ∈ touched, if isInputWord t then
      ∀ k < 8, inputByte t.before k =
        if 8*(wordPosition t).toNat+k < buf.size then
          (buf.get! (8*(wordPosition t).toNat+k)).toBitVec else 0#8
      else t.before = 0#64 := by
  obtain ⟨table, tail⟩ := r.layout.inputTable r.parsed r.msg
  obtain ⟨fit, _, short⟩ := r.parsed.inputBounds
  obtain ⟨hd, hn, size⟩ := r.machine.checked.inputFields
  have touched := (TouchResult.of_calls hs r.machine.touched).1
  have checked := accounts.serialized count touched table tail sparse hs hd hn
    (size.symm.trans r.layout.input) short fit
  exact ⟨checked.1.trans (congrArg BitVec.toNat size.symm), checked.2⟩

theorem JoinedRun.native_balance (r : JoinedRun H Q mem sponge p claim next)
    (accounts : AccountSequence H Q mem Program Curve p r.effects.invoked rows) :
    let tx := headDgOf (r.advice.drop 12)
    let st := stOf tx (r.advice.getD 2 0#64) feeW (.posted :: rows.flatMap AccountRow.items)
    net (st.before.flatMap fun w => heldBy w.2) native =
      net (st.after.flatMap fun w => w.2.holds) native + st.fee := by
  have n : r.n = keyCount mem (inputMsg mem p) := r.parsed.count.trans (congrArg (keyCount mem) r.msg)
  exact accounts.statement_balance (by rw [← n]; exact Nat.lt_trans (by decide : 0 < 1) r.parsed.lower)
    (by rw [← n]; exact r.parsed.upper) _ _

#assert_std_axioms HeaderOk.inputFields JoinedRun.serialized JoinedRun.native_balance

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
