-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputLeaves
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputPosition

/-! Recover the actual accounts in message order, retaining the views, image
checks and query coverage. Program entries contribute to the counter but
make no ledger write and add no key to the transaction chain. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {mem : Heap} {H : Comp} {Q : Asked} {Program Curve : RegionPost}
  {i p keyPtr ret : Word} {cs : List Word} {rows : List AccountRow}

def AccountRow.keys (r : AccountRow) := if r.view.program then [] else [r.view.key]
def AccountRow.changed (mem : Heap) (r : AccountRow) :=
  differentCells mem r.view.cells r.view.span

def AccountRow.Valid (H : Comp) (Q : Asked) (mem : Heap) (Program Curve : RegionPost)
    (p keyPtr : Word) (r : AccountRow) : Prop :=
  ∃ cs : List Word, ∃ out, cs.getD 10 0#64 = keyPtr ∧
    AccountRead mem Program r.view.i p cs r.view ∧ AccountAccess Curve r.view ∧
    AccountDataOk H Q mem r.view r.images ∧ AccountHashes H Q mem cs r.view r.images out

structure AccountSequence (H : Comp) (Q : Asked) (mem : Heap) (Program Curve : RegionPost)
    (p keyPtr : Word) (rows : List AccountRow) : Prop where
  indices : rows.map (·.view.i.toNat) = List.range (keyCount mem (inputMsg mem p)).toNat
  valid : ∀ r ∈ rows, r.Valid H Q mem Program Curve p keyPtr
  balanced : w64 (rows.map (·.view.lam.toNat)).sum = w64 (rows.map (·.view.lam'.toNat)).sum

private structure Folded (H : Comp) (Q : Asked) (mem : Heap) (Program Curve : RegionPost)
    (p : Word) (tx : Dg) (cs : List Word) (rows : List AccountRow)
    (finish : AccountAccum) : Prop where
  valid : ∀ r ∈ rows, r.Valid H Q mem Program Curve p (cs.getD 10 0#64)
  txIn : ChainIn H Q (dgAt cs 0) (rows.flatMap AccountRow.keys)
  txOut : finish.tx = chainFrom H (dgAt cs 0) (rows.flatMap AccountRow.keys)
  claimIn : ChainIn H Q (dgAt cs 4) ((rows.flatMap AccountRow.items).flatMap (EvItem.blocks H tx))
  claimOut : finish.claim =
    chainFrom H (dgAt cs 4) ((rows.flatMap AccountRow.items).flatMap (EvItem.blocks H tx))
  loss : finish.lost + w64 (rows.map (·.view.lam'.toNat)).sum =
    cs.getD 8 0#64 + w64 (rows.map (·.view.lam.toNat)).sum
  count : finish.counted = cs.getD 9 0#64 + w64 (rows.map (AccountRow.changed mem)).sum

private theorem Folded.step {v : AccountView} {x : AccountImages} {r finish : AccountAccum} {tx : Dg}
    (rd : AccountRead mem Program i p cs v) (access : AccountAccess Curve v)
    (data : AccountDataOk H Q mem v x) (hashes : AccountHashes H Q mem cs v x r)
    (rest : Folded H Q mem Program Curve p tx (r.carry cs) rows finish) :
    Folded H Q mem Program Curve p tx cs (⟨v,x⟩ :: rows) finish := by
  let row := AccountRow.mk v x
  have step : r.tx = chainFrom H (dgAt cs 0) row.keys ∧ ChainIn H Q (dgAt cs 0) row.keys := by
    rw [hashes.tx]
    unfold AccountRow.keys row
    dsimp only
    split
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, hashes.txAsked, trivial⟩
  have claim : r.claim = chainFrom H (dgAt cs 4) (row.items.flatMap (EvItem.blocks H tx)) ∧
      ChainIn H Q (dgAt cs 4) (row.items.flatMap (EvItem.blocks H tx)) := by
    have blocks := (AccountRow.checked access data hashes tx).1
    rw [hashes.claim]
    simp only [AccountRow.items, row]
    split
    · exact ⟨rfl, trivial⟩
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, blocks]
      exact ⟨trivial, hashes.claimAsked⟩
  constructor
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨cs, r, rfl, rd.index.symm ▸ rd, access, data, hashes⟩
    exact rest.valid y hy
  · rw [List.flatMap_cons, ChainIn.append, ← step.1]
    exact ⟨step.2, rest.txIn⟩
  · rw [List.flatMap_cons, chainFrom_append, ← step.1]
    exact rest.txOut
  · rw [List.flatMap_cons, List.flatMap_append, ChainIn.append, ← claim.1]
    exact ⟨claim.2, rest.claimIn⟩
  · rw [List.flatMap_cons, List.flatMap_append, chainFrom_append, ← claim.1]
    exact rest.claimOut
  · simp only [List.map_cons, List.sum_cons, MlDsaBook.w64_add, w64_of]
    rw [BitVec.add_comm v.lam', ← BitVec.add_assoc, rest.loss,
      show (r.carry cs).getD 8 0#64 = r.lost from rfl, hashes.lost,
      BitVec.add_assoc (_ - _), BitVec.add_comm _ v.lam', ← BitVec.add_assoc,
      BitVec.sub_add_cancel, BitVec.add_assoc]
  · rw [rest.count, show (r.carry cs).getD 9 0#64 = r.counted from rfl, hashes.counted,
      List.map_cons, List.sum_cons, MlDsaBook.w64_add, BitVec.add_assoc]
    rfl

private theorem AccountOk.fold (ok : AccountOk H Q mem Program Curve i p cs ret)
    (lt : i.toNat < (keyCount mem (inputMsg mem p)).toNat) (tx : Dg) :
    ∃ rows : List AccountRow, ∃ finish : AccountAccum,
      rows.map (·.view.i.toNat) =
        List.range' i.toNat ((keyCount mem (inputMsg mem p)).toNat - i.toNat) ∧
      finish.output mem ret ∧ Folded H Q mem Program Curve p tx cs rows finish := by
  induction ok with
  | @finish i p cs v x r ret rd access data hashes stop output =>
    have n : v.n = keyCount mem (inputMsg mem p) := rd.n
    rw [n, BitVec.toNat_add, BitVec.toNat_ofNat] at stop
    have diff : (keyCount mem (inputMsg mem p)).toNat - i.toNat = 1 := by omega
    refine ⟨[⟨v,x⟩], r, ?_, output, Folded.step rd access data hashes ?_⟩
    · rw [diff, List.map_cons, List.map_nil, rd.index, List.range'_succ]; rfl
    · exact ⟨by simp, trivial, rfl, trivial, rfl, rfl, (BitVec.add_zero _).symm⟩
  | @more i p cs v x r ret rd access data hashes next _ ih =>
    have n : v.n = keyCount mem (inputMsg mem p) := rd.n
    rw [n] at next
    obtain ⟨rows, finish, indices, output, rest⟩ := ih next
    refine ⟨⟨v,x⟩ :: rows, finish, ?_, output, Folded.step rd access data hashes rest⟩
    have add : (i + 1#64).toNat = i.toNat + 1 := by
      have := (keyCount mem (inputMsg mem p)).isLt
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [List.map_cons, indices, add, rd.index,
      show (keyCount mem (inputMsg mem p)).toNat - i.toNat =
        ((keyCount mem (inputMsg mem p)).toNat - (i.toNat + 1)) + 1 by omega, List.range'_succ]

theorem AccountOk.sequence {tx0 claim0 tx : Dg} {later : Word}
    (ok : AccountOk H Q mem Program Curve 0#64 p
      (tx0.words ++ claim0.words ++ [0#64,0#64,keyPtr,later]) ret)
    (pos : 0 < (keyCount mem (inputMsg mem p)).toNat)
    (balanced : (mem (mem ret).2).1 = 0#64)
    (readTx : recAt mem (mem (mem ret).1).1 = tx) :
    ∃ rows : List AccountRow, AccountSequence H Q mem Program Curve p keyPtr rows ∧
      ChainIn H Q tx0 (rows.flatMap AccountRow.keys) ∧
      tx = chainFrom H tx0 (rows.flatMap AccountRow.keys) ∧
      ChainIn H Q claim0 ((rows.flatMap AccountRow.items).flatMap (EvItem.blocks H tx)) ∧
      recAt mem (mem (mem ret).1).2 =
        chainFrom H claim0 ((rows.flatMap AccountRow.items).flatMap (EvItem.blocks H tx)) ∧
      (mem (mem ret).2).2 = w64 (rows.map (AccountRow.changed mem)).sum := by
  obtain ⟨xs, r, indices, output, facts⟩ := ok.fold pos tx
  obtain ⟨left, right, sums⟩ := output
  have lost := facts.loss
  rw [sums] at balanced
  change r.lost = 0#64 at balanced
  change r.lost + _ = 0#64 + _ at lost
  rw [balanced, BitVec.zero_add, BitVec.zero_add] at lost
  refine ⟨xs, ⟨?_, facts.valid, lost.symm⟩, facts.txIn, readTx.symm.trans (left.trans facts.txOut),
    facts.claimIn, right.trans facts.claimOut, ?_⟩
  · rw [List.range_eq_range']
    exact indices
  · rw [sums]
    change r.counted = _
    exact facts.count.trans (BitVec.zero_add _)

#assert_std_axioms AccountOk.sequence

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
