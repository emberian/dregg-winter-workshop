-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquared.MainnetEvalSettledClaims
import SolanaLift.Whole.CustodyLedger
import SolanaLift.Whole.RecordedOpening

/-!
# From recorded verifier calls and a vault journal to one ledger batch

Use the opening of the same input, table and receipt as the run. The
journal supplies the public prefix and the exact post-cursor. The closing
arithmetic discrepancy stays separate from the counted sets. In particular
the caller still has to give binding, fixed cells, opening soundness and
the conditional trace decoder for this room.
-/

namespace SolanaLift.SolanaSquared.Whole
open SolanaLift.Asm SolanaLift.Vault SolanaLift.LastProof SolanaLift.LastProof.OpeningRun
open SolanaLift.Vault.Clean (SettleInput wordsAt v3StateRoot v3ConsumedSeq)
open Dsig.LastProof.Ext Dsig.Piop
open Dsig.LastProof (cellAt bitE memWord)
open PanZk.Zkvm.HiddenSponge (turbo)
open PanZk.Zkvm.SemVmLinks (Trace)
open PanZk.Zkvm.SolanaSquared (Action Config L2State)
open PanZk.Zkvm.SolanaSquared.Book
open Trjitt.Sbpf

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

theorem settled_ledger_from_calls
    {ι M P : Type} {d : Deployment Ext ι M} {r : Past_} {vault receipt : Dg}
    {R : Room Ext} {c : Check Ext P} {p : Plan} {I state : Bytes} {base : UInt64} {Q : Asked} {cfg : Config}
    {g m : GuestMem} {A : Nat → Nat} {D l : Nat}
    (a : CleanAssumes d) (hr : r ∈ d.setup.runs) (req : SettleInput r vault receipt)
    (s : SettleOnce d.setup.day d.setup.keccak d.setup.asked d.setup.program d.setup.vaults r vault receipt g m A D l)
    (calls : RecordedOpening R c p I state base)
    (binding : ∀ T, Opening.Close p OracleView.roots (Opening.msOf p 0) (oracle p I 0) T →
      ∀ i, i < 2 ^ p.n → T i = c.table i)
    (cells : ∀ row b u, row < 2 ^ R.circuit.k → b < 5 → u < 64 →
      c.table (cellAt row (27 + b) u) = bitE (Cap.fixedCell R.circuit R.hashing row b u))
    (room : CustodyRoom R custodyBookWords) (same : ReceiptAt (r.before receipt) state base)
    {x : CustodyOpening.Site} {ms : List CustodyOpening.Member} {decode : (Nat → Nat) → Trace}
    (site : CustodyOpening.Installed x R) (ev : x.ListEvidence (R.circuit.streams (memWord c.table)) ms)
    (read : CustodyExtraction.Reads R (R.circuit.streams (memWord c.table)) Q x ms decode)
    (bc : BookCfg turbo Q cfg) {st : L2State} (good : Good st) (w : StateIn turbo Q st) (ri : RootIn turbo Q st)
    (under : rootIs (rootOf turbo st) (wordsAt (r.before vault) v3StateRoot))
    {before : Dg} {rs : List Record} {saved : Nat → Dg}
    (ch : Clean.Inbox.Chained st.inbox before rs saved g (A 1))
    (cur : AccountScan.num g (A 1 + (aData + v3ConsumedSeq)) = st.inbox)
    (boundary : Clean.Inbox.BoundaryRecord st.inbox saved g A)
    (queue : let own := Clean.Inbox.portion g A st.inbox rs
             ∀ j (hj : j < own.length), cfg.deposits[st.inbox + j]? = some (depositOf turbo own[j])) :
    let own := Clean.Inbox.portion g A st.inbox rs
    let S := R.circuit.streams (memWord c.table)
    collisionAt p (RecordedOpening.cap R p) I ∨ RecordedOpening.ArithmeticFault R p I ∨
    c.Unlucky R ∨ calls.Hit ∨ x.OpeningSmall S ms ∨ (∃ member ∈ ms, x.BatchSmall S member) ∨
      SettledRun R custodyBookWords c.stmt r vault receipt S ∧
      (frameOf c.stmt).words.map BitVec.toNat = c.stmt ∧
      SettledBy turbo Q (keccakPerm 12) (dgIn c.stmt 4) (dgIn c.stmt 0) (frameOf c.stmt) ∧
      (Broken turbo Q ∨ PrefixConflict turbo (frameOf c.stmt) st.inbox before own ∨
        ∃ (inst : Dg) (here : Word × Word × Word) (ds es : List Crossing) (acts : List (Action Seal)) (st' : L2State),
          SettledActions turbo Q (keccakPerm 12) cfg c.stmt (wordsAt (r.after vault) v3StateRoot) st own inst here ds es acts st' ∧
          AccountScan.num m (A 1 + (aData + v3ConsumedSeq)) = st'.inbox) := by
  rcases calls.evidence binding cells with collision | fault | ⟨e, _, _, broke⟩
  · exact .inl collision
  · exact .inr (.inl fault)
  obtain ⟨few, chain, count, cursor⟩ := settled_prefix (d := d) s (a.calls hr) e same ch cur boundary
  have ledger := settled_ledger_counted a hr req e room same bc good w ri under _ before few chain count queue site ev read
  refine .inr (.inr ?_)
  rcases ledger with unlucky | hit | opened | batch | ⟨run, words, book, result⟩
  · exact .inl unlucky
  · exact .inr (.inl (broke.mp hit))
  · exact .inr (.inr (.inl opened))
  · exact .inr (.inr (.inr (.inl batch)))
  refine .inr (.inr (.inr (.inr ⟨run, words, book, ?_⟩)))
  refine result.imp_right fun rest => rest.imp_right ?_
  rintro ⟨inst, here, ds, es, acts, st', witness⟩
  exact ⟨inst, here, ds, es, acts, st', witness, cursor.trans witness.effects.cursor.symm⟩

#assert_std_axioms settled_ledger_from_calls
end SolanaLift.SolanaSquared.Whole
