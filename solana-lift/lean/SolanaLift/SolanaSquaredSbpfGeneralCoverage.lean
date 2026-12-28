-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneralAccounts

/-! Every bank change is accounted for. A repeated position never writes.
A first position outside the selected keys must be read-only. -/

namespace SolanaLift.SolanaSquared.SbpfGeneral

open Svm

set_option autoImplicit false

def Covers (instr : InstrInfo) (ws : List Nat) : Prop :=
  ∀ (i : Nat) (a : InstrAccount), instr.accounts[i]? = some a → a.isWritable = true → a.indexInTxn ∈ ws

variable {t t' : TxnCtx} {instr : InstrInfo} {buf : ByteArray} {k i : Nat} {ws : List Nat}

/-- Use transaction indices, including every writable occurrence even
when an earlier occurrence of the same index was read-only. -/
def writableIndices (instr : InstrInfo) : List Nat :=
  (instr.accounts.toList.filter (·.isWritable)).map (·.indexInTxn)

theorem covers_writable (instr : InstrInfo) : Covers instr (writableIndices instr) := by
  intro i a pos wr
  unfold writableIndices
  exact List.mem_map.mpr ⟨a, List.mem_filter.mpr
    ⟨Array.mem_toList_iff.mpr (Array.mem_of_getElem? pos), wr⟩, rfl⟩

/-- A receiver can check a differently ordered, deduplicated selection
against the instruction, including additional keys such as the payer. -/
theorem covers_of_check (ok : (writableIndices instr).all (fun i => ws.contains i) = true) :
    Covers instr ws := by
  intro i a pos wr
  exact List.contains_iff_mem.mp (List.all_eq_true.mp ok _ (covers_writable instr i a pos wr))

theorem Patch.Permitted.readOnly {x : Patch} (h : x.Permitted t instr i)
    (ro : x.ia.isWritable ≠ true) : x.account = x.old := by
  have pay : x.lamports = x.old.lamports :=
    Classical.byContradiction fun ne => ro (h.writable ne)
  have copy : x.data = x.old.data :=
    Classical.byContradiction fun ne => ro (h.data ne).1
  have assign : x.owner = x.old.owner :=
    Classical.byContradiction fun ne => ro (h.assign (Ne.symm ne)).1
  unfold account copied paid
  rw [pay, copy, assign]

theorem Record.off {entry : TxnCtx} {a b : Nat × Array Nat}
    (r : Record entry instr buf i a t b t') (all : Covers instr ws) (away : k ∉ ws) :
    t'.accounts[k]? = t.accounts[k]? := by
  cases r with
  | again => rfl
  | @first x _ _ _ allow _ _ _ =>
    rw [allow.written]
    split
    · rename_i atKey
      have ro : x.ia.isWritable ≠ true :=
        fun wr => away (atKey ▸ all i x.ia allow.position wr)
      rw [allow.readOnly ro, ← atKey, allow.initial]
    · rfl

theorem Walk.off (w : Walk t instr buf) (all : Covers instr ws) (away : k ∉ ws) :
    w.result.accounts[k]? = t.accounts[k]? := by
  have same (j : Nat) (hj : j ≤ instr.accounts.size) : (w.table j).accounts[k]? = t.accounts[k]? := by
    induction j with
    | zero => rw [w.initial]
    | succ j ih => exact ((w.records j hj).off all away).trans (ih (by omega))
  exact same _ (Nat.le_refl _)

#assert_std_axioms covers_writable covers_of_check Patch.Permitted.readOnly Record.off Walk.off

end SolanaLift.SolanaSquared.SbpfGeneral
