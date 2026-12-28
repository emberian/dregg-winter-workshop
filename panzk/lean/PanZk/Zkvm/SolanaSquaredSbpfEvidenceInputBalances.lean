-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputAccounts
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountModes

/-! The two raw sums fit separately even at 127 message keys. Region 31
subtracts post-state balances from pre-state balances in a word. Its zero
result therefore gives equality in the naturals. In the ledger writes this
means an exact fee difference because the payer's old leaf restores the fee. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {mem : Heap} {H : Comp} {Q : Asked} {Program Curve : RegionPost}
  {p keyPtr : Word} {rows : List AccountRow}

private theorem sums_fit (valid : ∀ r ∈ rows, r.Valid H Q mem Program Curve p keyPtr) :
    (rows.map (·.view.lam.toNat)).sum ≤ rows.length * 2^57 ∧
    (rows.map (·.view.lam'.toNat)).sum ≤ rows.length * 2^57 := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨_, _, _, _, access, _⟩ := valid r List.mem_cons_self
    have a := access.balance
    have b := access.balance'
    obtain ⟨old, new⟩ := ih fun t ht => valid t (List.mem_cons_of_mem _ ht)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    constructor <;> omega

theorem AccountSequence.conservation (s : AccountSequence H Q mem Program Curve p keyPtr rows)
    (upper : (keyCount mem (inputMsg mem p)).toNat < 128) :
    (rows.map (·.view.lam.toNat)).sum < 2^64 ∧
    (rows.map (·.view.lam'.toNat)).sum < 2^64 ∧
    (rows.map (·.view.lam.toNat)).sum = (rows.map (·.view.lam'.toNat)).sum := by
  have len := congrArg List.length s.indices
  rw [List.length_map, List.length_range] at len
  obtain ⟨a,b⟩ := sums_fit s.valid
  exact ⟨by omega, by omega, w64_inj (by omega) (by omega) s.balanced⟩

private theorem leaf_native (h : Holding) (x : Word) (d : Dg)
    (good : goodSol (h.account x d) = true) :
    net (h.account x d).holds native = x.toNat := by
  unfold Holding.account at *
  split at good <;> rename_i m
  · simp only [goodSol, Bool.and_eq_true, decide_eq_true_eq] at good
    simp [m, Account.holds, net, good.1.1.2]
  · split at good <;> rename_i t
    · simp only [goodSol, Bool.and_eq_true, decide_eq_true_eq] at good
      simp [m, t, Account.holds, net, good.1.1.2]
    · simp [m, t, Account.holds, net]

private def inputsOf (items : List EvItem) :=
  (items.filterMap EvItem.write?).flatMap (fun w => heldBy w.2.1)
private def outputsOf (items : List EvItem) :=
  (items.filterMap EvItem.write?).flatMap (fun w => w.2.2.holds)

private theorem native_difference (valid : ∀ r ∈ rows, r.Valid H Q mem Program Curve p keyPtr)
    (nd : (rows.map (·.view.i.toNat)).Nodup) :
    net (inputsOf (rows.flatMap AccountRow.items)) native -
      net (outputsOf (rows.flatMap AccountRow.items)) native =
    (↑((rows.map (·.view.lam.toNat)).sum : Nat) : Int) - (↑((rows.map (·.view.lam'.toNat)).sum : Nat) : Int) +
    (if 0 ∈ rows.map (·.view.i.toNat) then 5000 else 0) := by
  induction rows with
  | nil => simp [inputsOf, outputsOf, net]
  | cons r rs ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    have rest := ih (fun t ht => valid t (List.mem_cons_of_mem _ ht)) nd.2
    obtain ⟨cs, _, _, _, access, data, hashes⟩ := valid r List.mem_cons_self
    have fee := access.lamports.1
    have payer : r.view.i = 0#64 ↔ r.view.i.toNat = 0 := by
      exact ⟨fun e => by rw [e]; rfl, fun e => BitVec.eq_of_toNat_eq e⟩
    simp only [List.map_cons, List.sum_cons, List.mem_cons, List.flatMap_cons]
    unfold inputsOf outputsOf at rest ⊢
    rw [AccountRow.items]
    split
    · rename_i prog
      have equal := (access.executable prog).2
      have ne : r.view.i.toNat ≠ 0 := fun z => Bool.noConfusion
        (prog.symm.trans (access.signer (decide_eq_true (payer.mpr z))))
      simp only [List.nil_append, Ne.symm ne, false_or, equal]
      omega
    · have good := (AccountRow.checked access data hashes Dg.zero).2.2
      change (goodSol r.after && goodSol r.before) = true at good
      rw [Bool.and_eq_true] at good
      obtain ⟨ga,gb⟩ := good
      have before : net r.before.holds native = r.view.before.toNat := leaf_native _ _ _ gb
      have after : net r.after.holds native = r.view.lam'.toNat := leaf_native _ _ _ ga
      have netSome : net (heldBy (some r.before)) native = r.view.before.toNat := before
      simp only [List.cons_append, List.nil_append, List.filterMap_cons, AccountRow.item,
        EvItem.write?, List.flatMap_cons, net_append, netSome, after]
      by_cases z : r.view.i.toNat = 0
      · have absent := nd.1
        rw [z] at absent
        simp only [z, true_or, ↓reduceIte]
        rw [ite_eq_left (payer.mpr z)] at fee
        rw [ite_eq_right absent] at rest
        omega
      · simp only [Ne.symm z, false_or]
        rw [ite_eq_right (fun e => z (payer.mp e))] at fee
        omega

theorem AccountSequence.statement_balance
    (s : AccountSequence H Q mem Program Curve p keyPtr rows)
    (positive : 0 < (keyCount mem (inputMsg mem p)).toNat)
    (upper : (keyCount mem (inputMsg mem p)).toNat < 128)
    (tx : Dg) (slot : Word) :
    let st := stOf tx slot feeW (.posted :: rows.flatMap AccountRow.items)
    net (st.before.flatMap fun w => heldBy w.2) native =
      net (st.after.flatMap fun w => w.2.holds) native + st.fee := by
  have f := native_difference s.valid (by rw [s.indices]; exact List.nodup_range)
  rw [s.indices, ite_eq_left (List.mem_range.mpr positive), (s.conservation upper).2.2] at f
  simp only [stOf, List.filterMap_cons, EvItem.write?, List.flatMap_map]
  change net (inputsOf (rows.flatMap AccountRow.items)) native =
      net (outputsOf (rows.flatMap AccountRow.items)) native + (5000 : Int)
  omega

#assert_std_axioms AccountSequence.conservation AccountSequence.statement_balance

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
