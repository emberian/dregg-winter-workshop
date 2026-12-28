-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5FlowClearTable
import PanZk.Zkvm.ShieldedFlowRegistered

/-! Bind the same projected records and the exact authenticated header
to a *full* Plain execution. The host supplies the verified header
and the actual prover table. There is no extraction from a digest. -/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowClear.ProofTable

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book (Word Dg dgAt)
open PanZk.Zkvm.SolanaSquared.Fold (entryWord)
open PanZk.Zkvm.ShieldedFlowRegistered (Host Saved)

set_option autoImplicit false

abbrev Table := Array UInt64

def source (table : Table) (i : Nat) := (table[i]?.getD 0).toNat

def pieces (table : Table) := cut (room.geom spendBook shape) (source table)

def projected (table : Table) := packed (pieces table)

noncomputable def full (table : Table) :=
  Plain.interpretation room spendBook ordersAbi ordersId table

/-- No trace-validity premise. Also true for malformed tables. -/
theorem projected_eq (table : Table) :
    projected table = view (full table) (pieces table) :=
  packed_eq _ _ rfl

/-- Check the independently verified statement before consuming either
the outer tree or the inner verifier. Keep the same assigned room and
use the whole of Plain.execute, including the registered public checks. -/
def execute (h : Host) (root : Dg) (inbox : Word) (p : Prior) (st : List Word)
    (table : Table) (b : BatchInput) : Option (Tree × Pool5FlowClear.Effect) :=
  if table.size = 268435456 then
    (inspect p st (projected table)).bind fun t =>
      (Plain.execute h.registration.install root inbox p room table b).map fun e => (t,e)
  else none

variable {h : Host} {root : Dg} {inbox : Word} {p : Prior} {st : List Word}
  {table : Table} {b : BatchInput} {e : Pool5FlowClear.Effect} {t : Tree}

theorem execute_sound (ok : execute h root inbox p st table b = some (t,e)) :
    table.size = 268435456 ∧
    st = identity ++ publicWords (full table).entry ++ shapeWords ∧
    Inspected p st (view (full table) (pieces table)) t ∧
    dgAt (entrySettledRoots.map (full table).entry) 0 = e.digest ∧
    Plain.execute h.registration.install root inbox p room table b = some e ∧
    ∃ s : Saved, ShieldedFlowRegistered.reopen h root inbox p (full table) b s = some e := by
  unfold execute at ok
  obtain ⟨size, ok⟩ := guards_passed ok
  obtain ⟨tree, inspectedRows, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨out, plain, eq⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  rw [projected_eq] at inspectedRows
  have rows := inspected inspectedRows
  obtain ⟨_, _, digest, _⟩ := Plain.execute_sound plain
  refine ⟨size, rows.transcript, rows, digest, plain, ?_⟩
  obtain ⟨trace, loaded, accepted⟩ := Option.bind_eq_some_iff.mp plain
  rw [(Plain.loaded loaded).2] at accepted
  obtain ⟨rs, saved⟩ := ShieldedFlowRegistered.complete (h := h) accepted
  exact ⟨_, saved⟩

private theorem align {trace : SemVmLinks.Trace} (checked : checkTrace trace = true)
    {parts : Slices} (part : inspect p st (view trace parts) = some t)
    (ok : parent h.registration.install root inbox p (ofTrace trace checked) b = some e) :
    let o := ofTrace trace checked
    let x : Opening := ⟨p,root,inbox,b.accounts,h.registration.install.fission,b.poolData,b.sum o p⟩
    replay x st (view trace parts) = some (t,e) := by
  let v := view trace parts
  let o := ofTrace trace checked
  have accepted := received ok
  have answer : v.answer = e.digest := by
    unfold Input.answer Input.record
    rw [stateEntry_record]
    exact accepted.answer
  unfold parent at ok
  obtain ⟨_, run⟩ := guards_passed ok
  obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, run⟩ := guards_passed run
  obtain ⟨out, made, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, run⟩ := guards_passed run
  cases Option.some.inj run
  unfold replay
  refine Option.bind_eq_some_iff.mpr ⟨t,part,?_⟩
  rw [ite_eq_left accepted.accounts]
  refine Option.bind_eq_some_iff.mpr ⟨e,made,?_⟩
  exact ite_eq_left answer

/-- The all-row checker and measured sidecar use one transition.
Project a successful full execution onto the actual aggregate, paths
and pool data of the registered batch. -/
theorem parent_projection (ok : execute h root inbox p st table b = some (t,e)) :
    ∃ checked : checkTrace (full table) = true,
      let o := ofTrace (full table) checked
      let x : Opening := ⟨p,root,inbox,b.accounts,h.registration.install.fission,b.poolData,b.sum o p⟩
      parent h.registration.install root inbox p o b = some e ∧
      replay x st (projected table) = some (t,e) := by
  obtain ⟨_,_,_,_,plain,_⟩ := execute_sound ok
  obtain ⟨checked, parentOk, _, _⟩ := Plain.execute_sound plain
  obtain ⟨_, ok⟩ := guards_passed ok
  obtain ⟨tree, part, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp ok
  have treeEq := (Prod.mk.inj eq).1
  rw [treeEq, projected_eq] at part
  rw [projected_eq]
  exact ⟨checked, parentOk, align (h := h) checked part parentOk⟩

#assert_std_axioms projected_eq execute_sound parent_projection

end PanZk.Zkvm.SolanaSquared.Pool5FlowClear.ProofTable
