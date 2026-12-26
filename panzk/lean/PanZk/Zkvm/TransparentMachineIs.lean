-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentMachineSound
import PanZk.Zkvm.TransparentClosingBatch
import PanZk.Zkvm.TransparentOpeningAcceptedQueries

/-! # The emitted book is the verifier, and what it accepts the binary verifier accepts

* `machineBook_is`: in `machineBook` each region is the only one of its number, the hypothesis `IsMachine` of `machine_sound`.
* `accepted_opening`: where the streams are a proof's (`IsProof`), of a child with a closing batch followed by the opening's
  (`LastProofSteps.opening`) and whose sponges and single words are the shape's, the binary verifier of the opening accepts
  (`Dsig.Spine.binPcsVerifyAt` over `GF(2^192)`, whose soundness is `Dsig.Spine.Batch.binPcs_opening_sound`), on the claim the
  claim batch exported, at the coins and the places that the transcript draws. -/

namespace PanZk.Zkvm.TransparentMachine

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.TransparentRun (Streams VOp extAt)

set_option autoImplicit false

section Ids

attribute [local irreducible] SP.regionC

theorem ids : machineBook.srcs.map (·.regionId) = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by
  show [entrySrc.regionId, digestSrc.regionId, replaySrc.regionId, treesSrc.regionId, segsSrc.regionId, loadsSrc.regionId,
    gatesSrc.regionId, wordsSrc.regionId, columnsSrc.regionId] = _
  rw [show entrySrc.regionId = 0 from TransparentRun.regionC_regionId 0 "verifier" 1 0 _,
    show digestSrc.regionId = 1 from TransparentRun.regionC_regionId 1 _ _ _ _,
    show replaySrc.regionId = 2 from TransparentRun.regionC_regionId 2 _ _ _ _,
    show treesSrc.regionId = 3 from TransparentRun.regionC_regionId 3 _ _ _ _,
    show segsSrc.regionId = 4 from TransparentRun.regionC_regionId 4 _ _ _ _,
    show loadsSrc.regionId = 5 from TransparentRun.regionC_regionId 5 _ _ _ _,
    show gatesSrc.regionId = 6 from TransparentRun.regionC_regionId 6 _ _ _ _,
    show wordsSrc.regionId = 7 from TransparentRun.regionC_regionId 7 _ _ _ _,
    show columnsSrc.regionId = 8 from TransparentRun.regionC_regionId 8 _ _ _ _]

end Ids

/-- Region lookup can use the uniqueness part of an installation directly. -/
instance {b : SemBook} {k : Nat} {src : SemSrc} :
    CoeFun (Installed b k src) (fun _ => ∀ s ∈ b.srcs, BitVec.ofNat 64 s.regionId = BitVec.ofNat 64 k → s = src) :=
  ⟨fun h => h.unique⟩

/-- In a consecutively numbered book the source at index `k` has that number, and lookup
by the machine's 64-bit region word cannot resolve to any different source. -/
theorem lookup_of_ids (b : SemBook) (n : Nat) (hn : n < 2 ^ 63) (hid : b.srcs.map (·.regionId) = List.range n) (k : Nat) (src : SemSrc)
    (hk : b.srcs[k]? = some src) : src.regionId = k ∧ Has b k src := by
  have p63 : (2 : Nat) ^ 63 = 9223372036854775808 := by decide
  have hl : b.srcs.length = n := by have := congrArg List.length hid; simpa using this
  have id : ∀ (i : Nat) (s : SemSrc), b.srcs[i]? = some s → s.regionId = i := fun i s hi => by
    have hlt : i < n := hl ▸ (List.getElem?_eq_some_iff.mp hi).1
    have := congrArg (·[i]?) hid
    simp only [List.getElem?_map, hi, Option.map_some, List.getElem?_range hlt] at this
    exact Option.some.inj this
  refine ⟨id k src hk, ?_⟩
  intro s hs he
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hs
  have hi' : i < n := hl ▸ (List.getElem?_eq_some_iff.mp hi).1
  have hk' : k < n := hl ▸ (List.getElem?_eq_some_iff.mp hk).1
  have hh := congrArg BitVec.toNat he
  rw [id i s hi, ofNat_small i (by omega), ofNat_small k (by omega)] at hh
  subst hh
  rw [hi] at hk
  exact Option.some.inj hk

/-- A successful indexed lookup therefore gives both presence and unique dispatch. -/
theorem has_of (b : SemBook) (n : Nat) (hn : n < 2 ^ 63) (hid : b.srcs.map (·.regionId) = List.range n) (k : Nat) (src : SemSrc)
    (hk : b.srcs[k]? = some src) : Installed b k src := by
  obtain ⟨number, unique⟩ := lookup_of_ids b n hn hid k src hk
  exact ⟨List.mem_of_getElem? hk, number, unique⟩

theorem machineBook_is : IsMachine machineBook := by
  have key := has_of machineBook 9 (by decide) ids
  exact ⟨key 0 _ rfl, key 1 _ rfl, key 2 _ rfl, key 3 _ rfl, key 4 _ rfl, key 5 _ rfl, key 6 _ rfl, key 7 _ rfl, key 8 _ rfl⟩

section Accepted

open PanZk.Zkvm.LastProofSteps (Circuit Hashing Whole Transcript opening opened_of_whole)
open PanZk.Zkvm.LastProofSteps
open PanZk.Zkvm.LastProofVerifier
open PanZk.Zkvm.TransparentOpeningVerifier (coinsOf coinOf finalOfS finalEvalM proverOf msgOf)
open PanZk.Zkvm.TransparentOpeningClaim (ringClaim laneAt)
open PanZk.Zkvm.TransparentOpeningPlan (Shape)
open PanZk.Zkvm.TransparentOpeningNative
open PanZk.Zkvm.TransparentOpeningPoints (TwReg)
open PanZk.Zkvm.TransparentOpeningDigestBytes (SpongeAt)
open PanZk.Zkvm.TransparentOpeningPathsTrue (L192)
open PanZk.Zkvm.TransparentOpeningTreesTrue (rootBytes)
open PanZk.Zkvm.TransparentOpeningPhaseTrue (pathsProofOf qIdxOf queryPhaseG_accepts)
open PanZk.Zkvm.TransparentOpeningBitsMeaning (DrawnBits WordBits)
open Dsig.BinField Dsig.Piop
open Dsig.Spine (binPcsVerifyAt BinPcsShape)
open Dsig.Spine.BinPcsQueryGeneric (baseFoldOfG)
open PanZk.Zkvm.TransparentOpeningAcceptedQueries (placesOf opened_queries)

open PanZk.Zkvm.TransparentClosing (Closing closing)
open PanZk.Zkvm.TransparentClosingSpec (pt ePt vals gam)
open PanZk.Zkvm.TransparentClosingBatch (closing_accepts_iff_bin192 closing_accepts_batch_bin192 claims quadProver msgs)
open PanZk.Zkvm.TransparentClosingTiling (layout)
open PanZk.Zkvm.TransparentVmSumcheck (roundCh)

/-- The batch starts exporting at the very offset used by the opening. Its final cursor
and export position are the initial ones for the opening. -/
def batchStep (B : Closing) (start : TransparentVm.Cursor) (claimOff : Nat) : TransparentVm.St bin192 :=
  ((closing (F := bin192) B).run { cur := start, epos := claimOff }).2

/-- The coordinates read by the opening are the round challenges of the accepted closing step.
The following field value is its absorbed reduced value. -/
theorem batch_exports (B : Closing) (hok : B.ok = true) (start : TransparentVm.Cursor)
    (claimOff : Nat) (S : Streams) (h : TransparentRun.accepts (batchStep B start claimOff).prog S) :
    pointOf S claimOff B.committedVars = pt S B start.sblocks ∧
    valueOf S claimOff B.committedVars = ePt S B start.apos := by
  have hexp := ((closing_accepts_iff_bin192 B hok start claimOff).mp h).2.2.2.2
  have hlen : (pt (F := bin192) S B start.sblocks).length = B.committedVars := by simp [pt]
  constructor
  · unfold pointOf
    apply List.ext_getElem (by simp [hlen])
    intro i _ hi
    rw [List.getElem_map, List.getElem_range, hexp i (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_append_left hi, List.getElem?_eq_getElem hi, Option.getD_some]
  · unfold valueOf
    rw [hexp B.committedVars (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    rfl

/-- Changing either the exported point or the reduced value while keeping the batch's inputs
cannot pass its program. -/
#tooth wrong_batch_export_refused : ∀ (B : Closing) (start : TransparentVm.Cursor) (claimOff : Nat) (S : Streams),
    B.ok = true → (pointOf S claimOff B.committedVars ≠ pt S B start.sblocks ∨
    valueOf S claimOff B.committedVars ≠ ePt S B start.apos) →
    ¬ TransparentRun.accepts (batchStep B start claimOff).prog S := by
  intro B start claimOff S hok wrong h
  have eq := batch_exports B hok start claimOff S h
  exact wrong.elim (· eq.1) (· eq.2)

/-- A specific word of stream one comes from a specific lane of a drawn duplex call. -/
def DrawnWord (S : Streams) (calls : List (Nat × Bool)) (i : Nat) : Prop :=
  ∃ n j, n < calls.length ∧ (calls.getD n (0, false)).2 = true ∧ j < 17 ∧
    i = 17 * drawnBefore calls n + j ∧
    S 1 i = (Dsig.Emit.getLaneKs (Dsig.Emit.Duplex.chain (blocks S (calls.map (·.1)) (n + 1)) {}) j).toBitVec

/-- Invert the transcript's forward indexing by calls, skipping calls without draws. -/
theorem drawn_word_of_transcript (S : Streams) (calls : List (Nat × Bool)) (h : Transcript S calls)
    (i : Nat) (hi : i < 17 * (calls.filter (·.2)).length) : DrawnWord S calls i := by
  have find : ∀ (cs : List (Nat × Bool)) (b : Nat), b < (cs.filter (·.2)).length →
      ∃ n, n < cs.length ∧ (cs.getD n (0, false)).2 = true ∧ drawnBefore cs n = b := by
    intro cs
    induction cs with
    | nil => simp
    | cons c cs ih =>
      intro b hb
      rcases c with ⟨l, sq⟩
      cases sq with
      | false =>
        obtain ⟨n, hn, hs, he⟩ := ih b (by simpa using hb)
        refine ⟨n + 1, Nat.succ_lt_succ hn, hs, ?_⟩
        simpa [drawnBefore] using he
      | true =>
        cases b with
        | zero => exact ⟨0, Nat.succ_pos _, rfl, rfl⟩
        | succ b =>
          obtain ⟨n, hn, hs, he⟩ := ih b (by simpa using hb)
          refine ⟨n + 1, Nat.succ_lt_succ hn, hs, ?_⟩
          simpa [drawnBefore] using he
  obtain ⟨n, hn, hs, he⟩ := find calls (i / 17) (by omega)
  have hi' : i = 17 * drawnBefore calls n + i % 17 := by rw [he]; omega
  exact ⟨n, i % 17, hn, hs, by omega, hi', (congrArg (S 1) hi').trans (h n hn hs _ (by omega))⟩

/-- **The binary verifier accepts the closing batch's claim.** The final program is the opening
at the cursor that the batch leaves. Other programs (e.g. shared pin checks) may intervene.
Both the batch's own acceptance and the two export equalities refer to these same streams.
The schedule covers the challenge blocks and the query positions, so every word used for a
coin or query has a specific duplex call. -/
theorem accepted_opening (c : Child) (S : Streams) (h : IsProof c S) (per : Nat) (progs : List (List (VOp bin192)))
    (hl : progs.mapM (lower per) = some c.segs)
    (sh : Shape) (rootPos rootLen g : Nat) (cur : TransparentVm.Cursor) (epos claimOff n : Nat)
    (B : Closing) (hok : B.ok = true) (start : TransparentVm.Cursor)
    (hcur : (batchStep B start claimOff).cur = cur) (hepos : (batchStep B start claimOff).epos = epos)
    (hvars : B.committedVars = n)
    (hprograms : ∃ pre mid : List (List (VOp bin192)),
      progs = pre ++ (batchStep B start claimOff).prog :: (mid ++
      [(opening sh rootPos rootLen g (batchStep B start claimOff).cur (batchStep B start claimOff).epos claimOff B.committedVars).prog]))
    (hbatchDraws : start.sblocks + 1 + n ≤ (c.calls.filter (·.2)).length)
    (hqueryDraws : (placesOf sh rootPos rootLen g cur).drawn + sh.queries < 17 * (c.calls.filter (·.2)).length)
    (hlanes : c.lanes = cur.apos)
    (hsp : c.sponges = sponges bin192 sh) (hal : c.aliases = aliases bin192 sh)
    (p : BinPcsShape) (hpf : p.folds = sh.folds) (hpv : p.finalVars = sh.final) (hpw : p.wordVars = sh.folds.sum + sh.final)
    (hpr : p.logInvRate = sh.rate) (hn : n = 6 + (sh.folds.sum + sh.final))
    (hfolds : ∀ k ∈ sh.folds, 1 ≤ k) (hne : sh.folds ≠ []) (hd0 : sh.d0 < 64) (hpb : sh.placeBits ≤ 56)
    (hl256 : sh.folds.length < 256) (hreg : TwReg sh.tws (sh.folds.sum + sh.final)) (hdig : sh.dig = 2)
    (hcan : 1 ≤ sh.canopy) (hcs : ∀ s, s < sh.folds.length → sh.canopy ≤ sh.height s) :
    (∀ prog ∈ progs, TransparentRun.accepts prog S) ∧ Transcript S c.calls ∧
    (∀ i, i < 17 * (start.sblocks + 1 + n) ∨ i ≤ (placesOf sh rootPos rootLen g cur).drawn + sh.queries →
      DrawnWord S c.calls i) ∧
    Dsig.Spine.ClaimBatch.batchAccepts ((claims (F := bin192) S B).map (layout B).linClaim)
      (fun _ => quadProver (Dsig.Spine.rlc (gam S start.sblocks) (vals S B start.apos)) (msgs S B start.apos)
        (roundCh S (start.sblocks + 1)))
      (fun _ _ => ePt S B start.apos) (gam S start.sblocks) (pt S B start.sblocks) = true ∧
    pointOf S claimOff n = pt S B start.sblocks ∧ valueOf S claimOff n = ePt S B start.apos ∧
      let P := placesOf sh rootPos rootLen g cur
      binPcsVerifyAt bin192 p [(pt S B start.sblocks, ePt S B start.apos)] none (fun _ u => laneAt S cur.apos u)
          (fun _ α' => proverOf sh.folds.sum (msgOf S (formOf sh rootLen) cur.apos) (coinOf S (formOf sh rootLen) cur.sblocks)
            (ringClaim (laneAt S cur.apos) α'))
          (fun _ _ _ => finalOfS S (formOf sh rootLen) cur.apos) (finalEvalM sh.final) (wTrue (pt S B start.sblocks) (ePt S B start.apos))
          (baseFoldOfG (.turboShake 32) p sh.canopy (rootBytes P S 0) (pathsProofOf sh P S))
          (extAt S 1 (17 * cur.sblocks)) (extAt S 1 (17 * cur.sblocks + bin192.words)) (coinsOf S (formOf sh rootLen) cur.sblocks)
          (qIdxOf sh P S) = true := by
  have htf : p.totalFolds = sh.folds.sum := by unfold BinPcsShape.totalFolds; omega
  let C : Circuit := ⟨#[], 0, #[], 0, [], [], c.stated, 0, 0, [], 0, some (cur.apos, 0)⟩
  let H : Hashing := ⟨0, c.calls, c.sponges, c.aliases⟩
  have hw : Whole progs C H (statedWords c S) S := whole_of_isProof c S h per progs hl C H rfl (fun _ _ hi => nomatch hi)
    (fun off R hr => by cases hr; exact hlanes.symm) rfl rfl rfl
  obtain ⟨pre, mid, hlist⟩ := hprograms
  have hbatch := hw.accepts (batchStep B start claimOff).prog (by
    rw [hlist]
    exact List.mem_append_right _ List.mem_cons_self)
  have hprog : (opening sh rootPos rootLen g cur epos claimOff n).prog ∈ progs := by
    rw [hcur, hepos, hvars] at hlist
    rw [hlist]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
  have heq := batch_exports B hok start claimOff S hbatch
  rw [hvars] at heq
  have ho := opened_of_whole progs C H (statedWords c S) S sh rootPos rootLen g cur epos claimOff n 0 (by omega) (by omega) hprog rfl hsp hal hw
  refine ⟨hw.accepts, h.transcript, fun i hi => drawn_word_of_transcript S c.calls h.transcript i (by omega),
    closing_accepts_batch_bin192 B hok start claimOff hbatch, heq.1, heq.2, ?_⟩
  intro P
  rw [← heq.1, ← heq.2, opened_ring _ sh rootPos rootLen g cur claimOff n ho p htf hpv hn]
  exact opened_queries _ sh rootPos rootLen g cur claimOff n ho p hpf hpv hpw hpr hfolds hne hd0 hpb hl256 hreg hdig hcan hcs _ _

end Accepted

#assert_std_axioms lookup_of_ids has_of machineBook_is batch_exports wrong_batch_export_refused drawn_word_of_transcript accepted_opening

end PanZk.Zkvm.TransparentMachine
