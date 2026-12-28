-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AgentFulfilReceipt
import PanZk.Zkvm.AgentFulfilState

/-! # From linked circuits to the paid request

Only the initial agent and terms are identified by the caller. The
settled root, transaction, key, debit, asset amount and slot are read
from the state entry. The proof uses the same linked execution for the
signatures and for the update of the dues and inbox.
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Sovereign.Book
open PanZk.Zkvm.MlDsaBook (IsPerm)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem signed_closing_of_state_entry {H : Comp} {Q : Asked} {sponge : SpongeRel}
    {T : Terms} {s : Agent Reflex}
    (nb : ¬ SolanaSquared.Book.Broken H Q)
    (kt : TermsIn H Q T) (ft : FitsTerms T)
    (ks : AgentIn H Q s) (fit : Fits T s) (good : Good T s)
    (hp : IsPerm sponge) (hs : IsComp H Q sponge) (obl : Bool)
    (mem : Heap) (lanes : List (SemSrc × (Nat → BitVec 64)))
    (hSat : ∀ l ∈ lanes, l.1 ∈ book.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (hExec : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).execPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (compile m.1).record.map m.2)
    (hArena : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map l.2 = [(mem (l.2 a)).1, (mem (l.2 a)).2])
    (hHash : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).hashPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2))
    (hTable : ∀ l ∈ lanes, ∀ tp, Effect.tread tp ∈ (compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j [])
    (we : Nat → BitVec 64)
    (hEntrySat : (stateEntryCircuit abi obl).Sat we)
    (hwe : we entryWEn = BitVec.allOnes 64)
    (hRoot : ∃ m ∈ lanes, (stateEntryRecord abi obl).map we = (compile m.1).record.map m.2)
    (hEntryArena : ∀ p ∈ stateEntryArenaPorts abi obl, (we p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map we = [(mem (we a)).1, (mem (we a)).2])
    (hEntryReg : we entryWRegion = 0#64) (hOk : we entryWStatus = 0#64)
    (before : dgAt (entryPreRoots.map we) 0 = s.dg H)
    (terms : dgAt ((stateEntryArgs abi obl).map we) 0 = T.dg H) :
    let outs := (stateEntryOuts abi obl).map we
    SignedClosing H Q T s (dgAt (entrySettledRoots.map we) 0) (dgAt outs 3) (dgAt outs 9)
      (outs.getD 1 0#64) (outs.getD 2 0#64) (outs.getD 8 0#64) := by
  let outs := (stateEntryOuts abi obl).map we
  exact signed_closing nb kt ft ks fit good (inst := dgAt outs 13) (nonce := outs.getD 7 0#64)
    (saysFulfil_of_state_entry hp hs obl mem lanes hSat hExec hArena hHash hTable
      we hEntrySat hwe hRoot hEntryArena hEntryReg hOk)
    ⟨before, rfl, terms, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩

#assert_std_axioms signed_closing_of_state_entry

end PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
