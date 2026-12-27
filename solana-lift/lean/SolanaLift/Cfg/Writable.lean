-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.InvLeaf
import SolanaLift.Layout.Accounts
import Svm.Proof.Lib.StateTactic
import Svm.Spec.Runtime.Executor

/-!
# The loader's writable footprint

An account without a writable reference is unchanged by either phase of
writeback, even if the VM leaves arbitrary region permissions or a malformed
header. The starting table here is the table returned by the last invocation.
-/

namespace SolanaLift.Cfg
open Svm SolanaLift.Refine
set_option autoImplicit false

namespace Writeback
open Svm.Deserialize

variable {ix : InstrInfo} {j : Nat} {old : Option Account}

private def Preserved (j : Nat) (old : Option Account) (t : TxnCtx) : Prop :=
  t.accounts[j]? = old

private theorem separate {t : TxnCtx} {i k : Nat} {a : Account} (ro : ¬ Layout.Writes ix j)
    (ha : t.instrAcct? ix i = some (k, a)) (w : TxnCtx.isWritableIdx ix i = true) : j ≠ k := by
  obtain ⟨ia, hi, found⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp found
  cases e
  intro eq
  refine ro ⟨i, (Array.getElem?_eq_some_iff.mp hi).1, w, ?_⟩
  simpa [idxOf, Array.getD_eq_getD_getElem?, hi] using eq.symm

private theorem update {f : TxnCtx → Except InstrError TxnCtx}
    (frame : ∀ t u, f t = .ok u → u.accounts[j]? = t.accounts[j]?) :
    Inv (Preserved j old) (upd f) := by
  unfold upd
  apply Inv.bind_get
  intro t ht
  split
  · rename_i u hu
    exact Inv.set ((frame t u hu).trans ht)
  · exact Inv.throw _

@[local inv] private theorem lamports (ro : ¬ Layout.Writes ix j) (i l : Nat) :
    Inv (Preserved j old) (upd (·.setLamports ix i l)) := by
  apply update
  intro t u h
  obtain ⟨k, a, ha, frame⟩ := TxnCtx.setLamports_frame h
  obtain ⟨_, wr, eq⟩ := TxnCtx.setLamports_ok ha h
  by_cases same : a.lamports = l
  · rw [eq, ite_eq_left same]
  · exact frame.2 j (separate ro ha (wr (Ne.symm same)))

@[local inv] private theorem data (ro : ¬ Layout.Writes ix j) (i : Nat) (bs : ByteArray) :
    Inv (Preserved j old) (upd (·.setDataFromSlice ix i bs)) := by
  apply update
  intro t u h
  obtain ⟨_, _, ha, frame⟩ := TxnCtx.setDataFromSlice_frame h
  exact frame.2 j (separate ro ha (TxnCtx.setDataFromSlice_ok h).1)

@[local inv] private theorem resize (ro : ¬ Layout.Writes ix j) (i n : Nat) :
    Inv (Preserved j old) (upd (·.setDataLength ix i n)) := by
  apply update
  intro t u h
  obtain ⟨⟨_, _, ha, frame⟩, wr, _⟩ := TxnCtx.setDataLength_ok h
  exact frame.2 j (separate ro ha wr)

@[local inv] private theorem owner (ro : ¬ Layout.Writes ix j) (i : Nat) (key : Pubkey) :
    Inv (Preserved j old) (upd (·.setOwner ix i key)) := by
  apply update
  intro t u h
  obtain ⟨_, _, ha, frame⟩ := TxnCtx.setOwner_frame h
  exact frame.2 j (separate ro ha (TxnCtx.setOwner_ok ha h).2.1)

@[local inv] private theorem readAccount (instr : InstrInfo) (i : Nat) :
    Inv (Preserved j old) (Deserialize.acctOf instr i) := by
  unfold Deserialize.acctOf
  inv_auto

set_option maxHeartbeats 1000000 in
private theorem aligned (ro : ¬ Layout.Writes ix j) (cfg : SerializeCfg)
    (pre : Array Nat) (buf : ByteArray) :
    Inv (Preserved j old) (abiV1 cfg ix pre buf) := by
  unfold abiV1
  inv_auto

/-- Direct synchronization rechecks the current borrow. This covers region
growth before deserialization and any revocation during a CPI. -/
theorem pull_readonly (regions : Array RegionDesc) (t : TxnCtx) (mem : Memory)
    (ro : ¬ Layout.Writes ix j) :
    (pullAccounts regions ix t mem).accounts[j]? = t.accounts[j]? := by
  unfold pullAccounts
  apply Array.foldl_induction (motive := fun _ (u : TxnCtx) => u.accounts[j]? = t.accounts[j]?)
  · rfl
  · intro i u hu
    obtain ⟨d, r⟩ := (regions.zip mem.input)[i]
    dsimp only
    cases d.account with
    | none => exact hu
    | some pos =>
      dsimp only
      unfold TxnCtx.syncMappedData
      by_cases perm : r.writable && (u.canDataBeChanged ix pos).isOk
      · simp only [perm, ite_true]
        have hc : u.canDataBeChanged ix pos = .ok () := by
          cases eq : u.canDataBeChanged ix pos <;> simp_all [Except.isOk, Except.toBool]
        split
        · rename_i k a ha
          have ne := separate ro ha (TxnCtx.canDataBeChanged_ok hc).1
          repeat' split
          all_goals first | exact hu | exact ((TxnCtx.setAccount_frame u k _).2 j ne).trans hu
        · exact hu
      · simp [perm, hu]

theorem deserialize_readonly (cfg : SerializeCfg) (t : TxnCtx) (pre : Array Nat) (buf : ByteArray)
    (ro : ¬ Layout.Writes ix j) :
    (deserializeParameters cfg t ix false pre buf).2.accounts[j]? = t.accounts[j]? :=
  (aligned (old := t.accounts[j]?) ro cfg pre buf).keep t rfl

end Writeback

/-- On errors too, the runtime preserves every transaction slot outside
the instruction's writable references. All aliases count. -/
theorem bpfReturn_readonly (cfg : SerializeCfg) (sr : Serialized) (t : TxnCtx)
    (ix : InstrInfo) (v : VmState) (j : Nat) (ro : ¬ Layout.Writes ix j) :
    (bpfReturn cfg sr t ix false v).txn.accounts[j]? = t.accounts[j]? := by
  have hp := Writeback.pull_readonly sr.regions t v.mem ro
  simp only [bpfReturn, Id.run]
  split
  · exact hp
  · exact (Writeback.deserialize_readonly cfg _ sr.preLens (sr.bufferAfter v.mem.input) ro).trans hp

#assert_std_axioms Writeback.pull_readonly Writeback.deserialize_readonly bpfReturn_readonly
end SolanaLift.Cfg
