-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.CustodySettles
import PanZk.Zkvm.LastProofBudget
import PanZk.Zkvm.SolanaSquaredBook.SettleV3RelayTrace

/-!
# The relay frame at a clean vault settlement

Like the single-book path, this uses a verifier which writes a receipt.
No uncut program is presumed to have done so. Extraction of the binary
trace and the two child registrations are explicit. The conclusion
concerns the registered child proof and the settled words.
-/

namespace SolanaLift.SolanaSquared.Whole

open Dsig.LastProof.Ext SolanaLift.Asm SolanaLift.LastProof
open SolanaLift.Vault (Past_)
open SolanaLift.Vault.Clean (Settlement wordsAt v3StateRoot)
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemVmLinks PanZk.Zkvm.SemVmField192
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.SolanaSquared.Book (Dg leWord custodyAbi)
open PanZk.Zkvm.SolanaSquared.Book.Relay (Pins Registered shown accepted_relay Accepted Collision)
open PanZk.Zkvm.SolanaSquared.Fold (entryWord varying)
open PanZk.Zkvm.SemVmBookDigest (bookDomain digestBytes)
open Dsig.LastProof (memWord)

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

/-- Use the bytes of the actual state book with the registered pins.
The state ABI contributes to its name. -/
def relayWords (pins : Pins) : List (BitVec 64) :=
  let bytes := encodeStateBook (PanZk.Zkvm.SolanaSquared.Book.Relay.book pins) custodyAbi
  let digest := Dsig.Emit.turboShake256List bytes.data.toList bookDomain digestBytes
  ((List.range 6).map fun i => leWord ((digest.drop (8*i)).take 8)) ++ [0x1f#64, 12#64]

/-- The receipt the vault consumed has exactly the registered child's
frame, including the root that actually replaced the old one. -/
theorem MultiEvidence.settled_relay {P : Type} {R : Room Ext} {c : Check Ext P} {p : Plan}
    {I state : Bytes} {base : UInt64} {program vault receipt : Dg} {r : Past_}
    (e : MultiEvidence R c p I state base) (same : ReceiptAt (r.before receipt) state base)
    (s : Settlement program r vault receipt)
    (room span : Registered) (showing : shown.prog R.circuit.header ∈ R.progs)
    (order : R.circuit.stmt = shown.order.map (R.circuit.header + ·))
    (after : 8 ≤ R.circuit.header)
    (named : ∀ i, i < 8 → pinned R.progs (R.circuit.header - 8 + i)
      ((relayWords ⟨room.name, span.name⟩).getD i 0) = true)
    (T : Trace) (abi : T.stateAbi = some custodyAbi) (plain : T.obl = false)
    (entrySat : (stateEntryCircuit custodyAbi false).Sat T.entry)
    (en : T.entry entryWEn = BitVec.allOnes 64) (copy : T.RootCopy (stateEntryRecord custodyAbi false))
    (sat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ (PanZk.Zkvm.SolanaSquared.Book.Relay.book ⟨room.name, span.name⟩).srcs ∧
      (SemReg.compile l.1).circuit.Sat l.2 ∧ FieldSat192 (SemReg.compile l.1) l.2)
    (links : T.LinksOk (PanZk.Zkvm.SolanaSquared.Book.Relay.book ⟨room.name, span.name⟩))
    (hash : ∀ io, T.spongeRel io → realSponge 12 0x1f io)
    (fixed : ∀ i, i < 39 → i ∉ varying 39 →
      T.entry (entryWord 4 i) = R.circuit.streams (memWord c.table) 0 (R.circuit.header + i))
    (varies : ∀ i ∈ varying 39, ∃ w, (i,w) ∈ R.circuit.wiring ∧
      T.entry (entryWord 4 i) = R.circuit.streams (memWord c.table) 0 w) :
    wordsAt (r.before vault) v3StateRoot = statementRoot c.stmt 4 ∧
    wordsAt (r.after vault) v3StateRoot = statementRoot c.stmt 8 ∧
    (∀ j, j < 32 → (r.before receipt).w (saidAt + 8*j) = some ⟨(frameOf c.stmt).words.getD j 0⟩) ∧
    (e.view.Broke ∨ c.Unlucky R ∨
      ((∀ i, i < 8 → R.circuit.streams (memWord c.table) 0 (R.circuit.header + i - 8) =
        (relayWords ⟨room.name, span.name⟩).getD i 0) ∧
      ((Collision (heapOf T.arena) room ∨ Accepted room 0#64 (frameOf c.stmt).words) ∨
       (Collision (heapOf T.arena) span ∨ Accepted span 9#64 (frameOf c.stmt).words)))) := by
  obtain ⟨taken, _, pre, post, _⟩ := e.clean_settlement same s
  refine ⟨pre, post, ?_, ?_⟩
  · intro j hj
    rw [same _ (by unfold saidAt; omega), frameOf_words, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hj, e.statement]
    simp only [Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_take,
      ite_eq_left hj, copiedStatement, List.getElem?_map, List.getElem?_range (show j < statementWords by unfold statementWords; omega)]
    exact congrArg some UInt64.ofNat_toNat.symm
  · rcases taken with t | bad
    · rcases accepted_relay room span R.progs R.circuit R.hashing R.checked R.hashed R.placed showing order
        c.stmt c.table R.size R.large R.distinct t.fixed c.coins c.sent t.accepts T abi plain entrySat en copy sat links hash
        fixed varies with u | ⟨whole, child⟩
      · exact .inr (.inl u)
      · refine .inr (.inr ⟨fun i hi => ?_, child⟩)
        rw [show R.circuit.header + i - 8 = R.circuit.header - 8 + i by omega]
        exact pinned_sound whole.accepts (named i hi)
    · exact .inl bad

open PanZk.Zkvm.LastProofSteps (chainRows treeRows required_rows)
open PanZk.Zkvm.TransparentOpeningNative (sponges)
open PanZk.Zkvm.TransparentOpeningPlan (Shape)
open Dsig.BinField (bin192)

/-- The common opening recorded by the direct and closed-deposit
fixtures. The bit table has 31 variables, the word table 25. -/
def relayOpening : Shape := ⟨[6,4,4,4], 7, 4, 55, 24, 6, 2⟩

theorem relay_tree_rows : treeRows relayOpening = 88557 := by decide +kernel

/-- This opening cannot be put under a 15- or 16-bit plan by sharing
program rows. The bound concerns any circuit which passed the emitter's
checks with this opening, even before an execution on Solana. -/
theorem relay_capacity (R : Room Ext)
    (trees : R.hashing.sponges = sponges bin192 relayOpening) :
    R.circuit.base + (R.hashing.lead + chainRows R.hashing.calls.length) + 88557 ≤ 2 ^ R.circuit.k ∧
    17 ≤ R.circuit.k := by
  have fit := required_rows R.circuit R.hashing relayOpening R.hashed trees (by rw [relay_tree_rows]; decide)
  rw [relay_tree_rows] at fit
  refine ⟨fit, ?_⟩
  by_cases small : R.circuit.k ≤ 16
  · have cap : 2 ^ R.circuit.k ≤ (65536 : Nat) := Nat.pow_le_pow_right (by decide : 0 < 2) small
    omega
  · omega

#assert_std_axioms relay_tree_rows relay_capacity

#assert_std_axioms relayWords MultiEvidence.settled_relay
end SolanaLift.SolanaSquared.Whole
