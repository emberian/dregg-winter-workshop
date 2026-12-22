import PanZk.Zkvm.TransparentOpeningQuery
import PanZk.Zkvm.TransparentOpeningField
import PanZk.Zkvm.TransparentOpeningFe
import PanZk.Zkvm.TransparentOpeningW
import PanZk.Zkvm.TransparentOpeningStage0
import PanZk.Zkvm.TransparentOpeningLater

/-! # The child's opening is accepted, from the derivation

`opening_accepts` states, on the parent's words, that the bound verifier accepts the proof the
opening's arena holds, from the derivation of the opening's entry and the emitter's checks alone
(`TransparentOpeningEntry`, `TransparentOpeningQuery`, `TransparentOpeningField`, `TransparentOpeningFe`,
`TransparentOpeningSig`, `TransparentOpeningW`, `TransparentOpeningStage0`, `TransparentOpeningLater`,
`TransparentOpeningFcChain`). -/

namespace PanZk.Zkvm.TransparentOpeningAccepts

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmTranscript
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentOpening (openingPlan openingBook stateWord rootWord claimWord bindProg bindPairs)
open PanZk.Zkvm.TransparentEmit (Step Opening book bookChecked nRegions)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open PanZk.Zkvm.TransparentOpeningEntry (opening_chain obligations_coins obligations_nonce)
open PanZk.Zkvm.TransparentOpeningQuery (queryChecked_facts opening_queryChecked obligations_queries)

set_option autoImplicit false

open PanZk.Zkvm.TransparentOpeningSound (verifyBound_of_stages digestW claimAt extW_congr
  flatMap_congr arenaProof resumed coinsAt)
open Dsig.Spine.BinPcsVerify (verifyBound)
open PanZk.Zkvm.TransparentDuplex (perm stateOf)

/-- **The child's opening, stated on the parent's words.** For the book the emitter writes
(`bookChecked`), whose binding step is `bindProg (bindPairs ..)` on the opening's state, root and
claim words of row `r` and whose opening is `openingBook r desc (4 + nRegions steps)` with its plan
and row, in an accepted run over the real sponge, with `A` and `E` the absorbed and exports
streams: the bound verifier at the row's Merkle suite (TurboSHAKE256 trees of `r.target.digestBytes`-byte
digests, `48` or `32`) accepts the proof the arena holds, against the `digestWords r` words of `A` from
`rootPos` as the commitment root and the claim the closing step exported (`r.bitVars` coordinates and the value,
six words apart from `claimOff`), resuming from any sponge state whose lanes are the state of the
duplex run of `calls` on `A` under Keccak-p[1600, 12]. The proof's shape, its coins, the grinding
coin and the nonce come from the derivation (`obligations_shape`, `obligations_coins`,
`powWord_clear`, `obligations_nonce`), and so do stage `0`'s queries
(`TransparentOpeningQuery.obligations_queries`), the column check
(`TransparentOpeningField.obligations_cols`), the advice final evaluation
(`TransparentOpeningFe.obligations_fe`), the advice `sigma` (`TransparentOpeningSig.obligations_sig`),
the advice ring-switching weight (`TransparentOpeningW.obligations_w`), stage `0`'s folds and its
opening to the root (`TransparentOpeningStage0.opening_stage0`), the stages after `0` and the last
stage's folds on the final codeword (`TransparentOpeningLater.opening_later`) and, from the advice
values, the sum-check's end (`TransparentOpeningField.obligations_sumcheck`). Who discharges the
hypotheses: `hop` and `hchk` are how `TransparentEmit.emit` builds and checks the book; `hder`,
`hreg`, `hsel`, `hstatus` as in `TransparentDuplex.driver_sound_real`. -/
theorem opening_accepts (steps : List (TransparentEmit.Step Dsig.BinField.bin320)) (calls : List (Nat × Bool))
    (op : TransparentEmit.Opening) (r : Row) (desc : List Nat) (rootPos claimOff : Nat)
    (hop : op = ⟨bindProg (bindPairs (TransparentEmit.drawnWords calls) rootPos claimOff r.bitVars
      (stateWord r) (rootWord r) (claimWord r) (SemVmTranscript.digestWords r)), TransparentOpening.openingBook r desc (4 + TransparentEmit.nRegions steps),
      openingPlan r, r⟩)
    (hchk : TransparentEmit.bookChecked steps calls op = true)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (r0 : PanZk.Zkvm.SemVmRefine.SRec)
    (hder : PanZk.Zkvm.SemVmRefine.BookSem (TransparentEmit.book steps calls op) heap (realSponge 12 0x1F) r0)
    (hreg : r0.region = 0#64) (hsel : r0.arg1 = 0#64) (hstatus : r0.status = 0#64)
    (ks : Dsig.Emit.KeccakState)
    (hks : ∀ j < 25, (Dsig.Emit.getLaneKs ks j).toBitVec =
      (TransparentDuplex.stateOf (perm 12) calls (heapStream heap (heap r0.arg0).1)).getD j 0#64) :
    verifyBound (.turboShake r.target.digestBytes) r
      (digestW (SemVmTranscript.digestWords r) (heapStream heap (heap r0.arg0).1) rootPos)
      [claimAt (heapStream heap (heap (r0.arg0 + 1#64)).1) claimOff 6 r.bitVars] (arenaProof r heap)
      (resumed ks) = .ok () := by
  obtain ⟨hS, hR, hC, -⟩ := TransparentDuplex.opening_inputs steps calls op rootPos claimOff r.bitVars
    (stateWord r) (rootWord r) (claimWord r) (SemVmTranscript.digestWords r)
    (by have := (SemVmTranscript.digestWords_le r).2; omega) (by rw [hop]) hchk heap 12 0x1F r0 hder hreg hsel hstatus
  have hroot : digestW (SemVmTranscript.digestWords r) (heapStream heap (heap r0.arg0).1) rootPos =
      digestW (SemVmTranscript.digestWords r) (heapStream heap 0#64) (rootWord r) := by
    unfold digestW
    exact flatMap_congr _ _ _ fun i hi => by rw [hR i (List.mem_range.mp hi)]
  have hclaim : claimAt (heapStream heap (heap (r0.arg0 + 1#64)).1) claimOff 6 r.bitVars =
      claimAt (heapStream heap 0#64) (claimWord r) 5 r.bitVars := by
    unfold claimAt
    congr 1
    · apply List.map_congr_left
      intro j hj
      exact (extW_congr _ _ _ _ fun k hk => (hC j (by have := List.mem_range.mp hj; omega) k hk)).symm
    · exact (extW_congr _ _ _ _ fun k hk => (hC r.bitVars (Nat.le_refl _) k hk)).symm
  rw [hroot, hclaim]
  obtain ⟨hplan, hco, hsh, hcalls⟩ := opening_chain steps calls op r desc rootPos claimOff hop hchk heap r0 hder hreg hsel
    hstatus
  obtain ⟨hne, hsum, -⟩ := queryChecked_facts _ _ (opening_queryChecked steps calls op r desc rootPos claimOff hop hchk)
  have hst0 := TransparentOpeningStage0.opening_stage0 steps calls op r desc rootPos claimOff hop hchk heap r0 hder hreg
    hsel hstatus ks fun j hj => by rw [hks j hj, hS j hj]
  exact verifyBound_of_stages r heap (resumed ks) hne hsum
    (obligations_queries steps calls op r desc rootPos claimOff hop hchk heap r0 hder hreg hsel hstatus)
    (TransparentOpeningCoins.obligations_shape r heap hsh)
    (obligations_coins steps calls op r desc rootPos claimOff hop hchk heap r0 hder hreg hsel hstatus ks
      fun j hj => by rw [hks j hj, hS j hj])
    (TransparentOpeningCoins.powWord_clear r heap _ hplan hco hcalls)
    (obligations_nonce steps calls op r desc rootPos claimOff hop hchk heap r0 hder hreg hsel hstatus)
    (TransparentOpeningField.obligations_cols steps calls op r desc rootPos claimOff hop hchk heap r0 hder hreg hsel
      hstatus)
    (TransparentOpeningField.obligations_sumcheck steps calls op r desc rootPos claimOff hop hchk heap r0 hder hreg hsel
      hstatus (TransparentOpeningSig.obligations_sig steps calls op r desc rootPos claimOff hop hchk heap r0 hder hreg
        hsel hstatus) (TransparentOpeningFe.obligations_fe steps calls op r desc rootPos claimOff hop hchk heap r0 hder
        hreg hsel hstatus) (TransparentOpeningW.obligations_w steps calls op r desc rootPos claimOff hop hchk heap r0 hder
        hreg hsel hstatus))
    hst0.1 hst0.2 ⟨TransparentOpeningLater.laterL r heap, TransparentOpeningLater.laterV r heap, rfl,
      by simp [TransparentOpeningLater.laterV], TransparentOpeningLater.opening_later steps calls op r desc rootPos
        claimOff hop hchk heap r0 hder hreg hsel hstatus ks fun j hj => by rw [hks j hj, hS j hj]⟩

#assert_std_axioms opening_accepts

end PanZk.Zkvm.TransparentOpeningAccepts
