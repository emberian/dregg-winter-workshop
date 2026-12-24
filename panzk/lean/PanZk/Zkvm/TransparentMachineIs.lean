-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentMachineSound
import PanZk.Zkvm.TransparentOpeningAcceptedQueries

/-! # The emitted book is the verifier, and what it accepts the binary verifier accepts

* `machineBook_is`: in `machineBook` each region is the only one of its number, the hypothesis `IsMachine` of `machine_sound`.
* `accepted_opening`: where the streams are a proof's (`IsProof`), of a child whose programs end with the opening's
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

/-- In a list whose elements have the numbers `0, 1, ..` in order, the one with number `k` is the `k`-th. -/
theorem has_of (b : SemBook) (n : Nat) (hn : n < 2 ^ 63) (hid : b.srcs.map (·.regionId) = List.range n) (k : Nat) (src : SemSrc)
    (hk : b.srcs[k]? = some src) : Has b k src := by
  have p63 : (2 : Nat) ^ 63 = 9223372036854775808 := by decide
  have hl : b.srcs.length = n := by have := congrArg List.length hid; simpa using this
  have id : ∀ (i : Nat) (s : SemSrc), b.srcs[i]? = some s → s.regionId = i := fun i s hi => by
    have hlt : i < n := hl ▸ (List.getElem?_eq_some_iff.mp hi).1
    have := congrArg (·[i]?) hid
    simp only [List.getElem?_map, hi, Option.map_some, List.getElem?_range hlt] at this
    exact Option.some.inj this
  intro s hs he
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hs
  have hi' : i < n := hl ▸ (List.getElem?_eq_some_iff.mp hi).1
  have hk' : k < n := hl ▸ (List.getElem?_eq_some_iff.mp hk).1
  have hh := congrArg BitVec.toNat he
  rw [id i s hi, ofNat_small i (by omega), ofNat_small k (by omega)] at hh
  subst hh
  rw [hi] at hk
  exact Option.some.inj hk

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

/-- **What the verifier accepts, the binary verifier accepts.** -/
theorem accepted_opening (c : Child) (S : Streams) (h : IsProof c S) (per : Nat) (progs : List (List (VOp bin192)))
    (hl : progs.mapM (lower per) = some c.segs)
    (sh : Shape) (rootPos rootLen g : Nat) (cur : TransparentVm.Cursor) (epos claimOff n : Nat)
    (hprog : (opening sh rootPos rootLen g cur epos claimOff n).prog ∈ progs) (hlanes : c.lanes = cur.apos)
    (hsp : c.sponges = sponges bin192 sh) (hal : c.aliases = aliases bin192 sh)
    (p : BinPcsShape) (hpf : p.folds = sh.folds) (hpv : p.finalVars = sh.final) (hpw : p.wordVars = sh.folds.sum + sh.final)
    (hpr : p.logInvRate = sh.rate) (hn : n = 6 + (sh.folds.sum + sh.final))
    (hfolds : ∀ k ∈ sh.folds, 1 ≤ k) (hne : sh.folds ≠ []) (hd0 : sh.d0 < 64) (hpb : sh.placeBits ≤ 56)
    (hl256 : sh.folds.length < 256) (hreg : TwReg sh.tws (sh.folds.sum + sh.final)) (hdig : sh.dig = 2)
    (hcan : 1 ≤ sh.canopy) (hcs : ∀ s, s < sh.folds.length → sh.canopy ≤ sh.height s) :
    (∀ prog ∈ progs, TransparentRun.accepts prog S) ∧ Transcript S c.calls ∧
      let P := placesOf sh rootPos rootLen g cur
      binPcsVerifyAt bin192 p [(pointOf S claimOff n, valueOf S claimOff n)] none (fun _ u => laneAt S cur.apos u)
          (fun _ α' => proverOf sh.folds.sum (msgOf S (formOf sh rootLen) cur.apos) (coinOf S (formOf sh rootLen) cur.sblocks)
            (ringClaim (laneAt S cur.apos) α'))
          (fun _ _ _ => finalOfS S (formOf sh rootLen) cur.apos) (finalEvalM sh.final) (wTrue (pointOf S claimOff n) (valueOf S claimOff n))
          (baseFoldOfG (.turboShake 32) p sh.canopy (rootBytes P S 0) (pathsProofOf sh P S))
          (extAt S 1 (17 * cur.sblocks)) (extAt S 1 (17 * cur.sblocks + bin192.words)) (coinsOf S (formOf sh rootLen) cur.sblocks)
          (qIdxOf sh P S) = true := by
  have htf : p.totalFolds = sh.folds.sum := by unfold BinPcsShape.totalFolds; omega
  let C : Circuit := ⟨#[], 0, #[], 0, [], [], [], 0, 0, [], 0, some (cur.apos, 0)⟩
  let H : Hashing := ⟨0, c.calls, c.sponges, c.aliases⟩
  have hw : Whole progs C H [] S := whole_of_isProof c S h per progs hl C H rfl (fun _ _ hi => nomatch hi)
    (fun off R hr => by cases hr; exact hlanes.symm) rfl rfl rfl
  have ho := opened_of_whole progs C H [] S sh rootPos rootLen g cur epos claimOff n 0 (by omega) (by omega) hprog rfl hsp hal hw
  refine ⟨hw.accepts, h.transcript, ?_⟩
  intro P
  rw [opened_ring _ sh rootPos rootLen g cur claimOff n ho p htf hpv hn]
  exact opened_queries _ sh rootPos rootLen g cur claimOff n ho p hpf hpv hpw hpr hfolds hne hd0 hpb hl256 hreg hdig hcan hcs _ _

end Accepted

#assert_std_axioms machineBook_is accepted_opening

end PanZk.Zkvm.TransparentMachine
