-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.LastProofVerifier
import PanZk.Zkvm.TransparentOpeningPhaseTrue

/-!
# An accepted last proof is of a binary proof the binary verifier accepts

`LastProofVerifier.opened_ring` makes the binary verifier's checks of the opening (`Dsig.Spine.binPcsVerifyAt` over `GF(2^192)`) its
query check alone, `baseFoldAccepts` at the fold coins, the last polynomial and the drawn places the streams hold. Here that query check is
the canopy-path query phase `BinPcsQueryGeneric.baseFoldOfG` at `.turboShake 32`, on the proof the streams hold
(`TransparentOpeningPhaseTrue.pathsProofOf`):

* `opened_queries`: where the streams hold `OpenedWhole`, the query phase accepts (`TransparentOpeningPhaseTrue.queryPhaseG_accepts`);
* `accepted_verifier`: where the last proof's checks pass, the streams its table holds are a binary proof's (`Whole`), and
  `binPcsVerifyAt` over `GF(2^192)` of the opening's claim, with the verifier's true weight and `baseFoldOfG`, accepts at the coins and
  the drawn places the streams hold; or one of the counted cases.

The shape's side conditions are arithmetic of the shape, but `TwReg` of its table, which the kernel decides for a shape
(`TransparentOpeningTwRegShape`).
-/

namespace PanZk.Zkvm.TransparentOpeningAcceptedQueries

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm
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

set_option autoImplicit false

/-- The places of the opening the emitter puts at the duplex position `cur`. -/
abbrev placesOf (sh : Shape) (rootPos rootLen g : Nat) (cur : Cursor) : Places :=
  openingPlaces sh rootPos rootLen cur.apos cur.sblocks g

theorem take_coins (S : Streams) (sh : Shape) (rootPos rootLen a b g : Nat) :
    (coinsOf (F := bin192) S (formOf sh rootLen) b).take sh.folds.sum =
      PanZk.Zkvm.TransparentOpeningQueryTrue.coinsOf S (L192 sh (openingPlaces sh rootPos rootLen a b g))
        sh.folds.sum := by
  unfold coinsOf PanZk.Zkvm.TransparentOpeningQueryTrue.coinsOf
  rw [← List.map_take, List.take_range, Nat.min_eq_left (by show sh.folds.sum ≤ sh.folds.sum + sh.final; omega)]
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  unfold coinOf
  rw [if_pos (show i < (formOf sh rootLen).folds.sum from hi)]
  rfl

/-- **The query phase accepts an opening the streams hold.** -/
theorem opened_queries (S : Streams) (sh : Shape) (rootPos rootLen g : Nat) (cur : Cursor) (claimOff n : Nat)
    (h : OpenedWhole S sh rootPos rootLen g cur claimOff n) (p : BinPcsShape) (hpf : p.folds = sh.folds)
    (hpv : p.finalVars = sh.final) (hpw : p.wordVars = sh.folds.sum + sh.final) (hpr : p.logInvRate = sh.rate)
    (hfolds : ∀ k ∈ sh.folds, 1 ≤ k) (hne : sh.folds ≠ []) (hd0 : sh.d0 < 64) (hpb : sh.placeBits ≤ 56)
    (hl256 : sh.folds.length < 256) (hreg : TwReg sh.tws (sh.folds.sum + sh.final)) (hdig : sh.dig = 2)
    (hc : 1 ≤ sh.canopy) (hcs : ∀ s, s < sh.folds.length → sh.canopy ≤ sh.height s) (η α : bin192.E) :
    baseFoldOfG (.turboShake 32) p sh.canopy (rootBytes (placesOf sh rootPos rootLen g cur) S 0)
        (pathsProofOf sh (placesOf sh rootPos rootLen g cur) S) η α
        ((coinsOf (F := bin192) S (formOf sh rootLen) cur.sblocks).take p.totalFolds) (finalOfS S (formOf sh rootLen) cur.apos)
        (qIdxOf sh (placesOf sh rootPos rootLen g cur) S) = true := by
  have htf : p.totalFolds = sh.folds.sum := by unfold BinPcsShape.totalFolds; omega
  obtain ⟨-, -, hq, hties, hconsts, hpicks⟩ := h.opened
  rw [htf, take_coins S sh rootPos rootLen cur.apos cur.sblocks g]
  refine queryPhaseG_accepts sh (placesOf sh rootPos rootLen g cur) S p hpf hpv hpw hpr hfolds hne hd0 hpb hl256 hreg hdig hc hcs
    _ (by simp; rfl) _ hq hties hconsts hpicks (fun s d i hs h1 h2 h3 => h.canopy s d i hs h1 h2 h3)
    (fun q s hq hs i hi => ?_) (fun q s l hq hs hl => h.node q s l hq hs hl) (fun q u hq hu => h.sym q u hq hu)
    (fun q s hq hs => (h.addr q s hq hs).1) (fun j m e hj hm he hje => h.cand j m e hj hm he hje)
    (fun q j e hq hj he hje => h.top q j e hq hj he hje) (fun q hq i hi => ?_)
  · have := h.leaf q s hq hs i hi
    unfold leafSponge at this
    simp only [blocksOf_sum] at this
    exact this
  · -- the given bits of query `q`'s place are its drawn word's
    have hj : (q + 1) / 3 < (sh.queries + 3) / 3 := by omega
    obtain ⟨w0, w1, w2, -⟩ := h.bits ((q + 1) / 3) hj
    have hsk : PanZk.Zkvm.TransparentOpeningPlan.skipOf sh (q + 1) = 0 := by
      unfold PanZk.Zkvm.TransparentOpeningPlan.skipOf; rw [if_neg (by omega)]
    have hr : q + 1 = 3 * ((q + 1) / 3) ∨ q + 1 = 3 * ((q + 1) / 3) + 1 ∨ q + 1 = 3 * ((q + 1) / 3) + 2 := by omega
    rcases hr with e | e | e
    · rw [← e, hsk] at w0
      have := w0.2 i (Nat.zero_le _) hi
      simp only [Nat.add_assoc] at this ⊢
      exact this
    · rw [Nat.add_assoc _ (3 * ((q + 1) / 3)) 1, ← e, hsk] at w1
      have := w1.2 i (Nat.zero_le _) hi
      simp only [Nat.add_assoc] at this ⊢
      exact this
    · rw [Nat.add_assoc _ (3 * ((q + 1) / 3)) 2, ← e, hsk] at w2
      have := w2.2 i (Nat.zero_le _) hi
      simp only [Nat.add_assoc] at this ⊢
      exact this

section Accepted

open Dsig.LastProof Dsig.Emit

variable {E : Type} [LawfulIntegralDomain E] [DecidableEq E]

/-- **An accepted last proof is of a binary proof the binary verifier accepts; or the coins fell in a counted case.** Where the last
proof's checks pass, the streams its table holds are a binary proof's (`Whole`), and `binPcsVerifyAt` over `GF(2^192)` of the opening's
claim, with the verifier's true weight and the canopy-path query phase `baseFoldOfG` at `.turboShake 32` on the proof the streams hold,
accepts at the coins and the drawn places the streams hold. -/
theorem accepted_verifier (progs : List (List (VOp bin192))) (C : Circuit) (H : Hashing) (hc : C.check progs = true)
    (hok : H.ok C.base C.k = true) (hpl : H.placed C = true) (stmt : List Nat) (T : Nat → E)
    (pr0 : Nat) (hp : 81 < pr0) (hinj : ∀ a b : Nat, a < pr0 → b < pr0 → (natToRing a : E) = natToRing b → a = b)
    (hfix : Fixed C H T) (c : CoinsH E) (pr : SentH E) (h : AcceptsH C.k C.nch (pubOf stmt) (colsOf C) T c pr)
    (sh : Shape) (rootPos rootLen g : Nat) (cur : Cursor) (epos claimOff n R : Nat)
    (hprog : (opening sh rootPos rootLen g cur epos claimOff n).prog ∈ progs) (hlanes : C.lanes = some (cur.apos, R))
    (hsp : H.sponges = sponges bin192 sh) (hal : H.aliases = aliases bin192 sh)
    (p : BinPcsShape) (hpf : p.folds = sh.folds) (hpv : p.finalVars = sh.final) (hpw : p.wordVars = sh.folds.sum + sh.final)
    (hpr : p.logInvRate = sh.rate) (hn : n = 6 + (sh.folds.sum + sh.final))
    (hfolds : ∀ k ∈ sh.folds, 1 ≤ k) (hne : sh.folds ≠ []) (hd0 : sh.d0 < 64) (hpb : sh.placeBits ≤ 56)
    (hl256 : sh.folds.length < 256) (hreg : TwReg sh.tws (sh.folds.sum + sh.final)) (hdig : sh.dig = 2)
    (hcan : 1 ≤ sh.canopy) (hcs : ∀ s, s < sh.folds.length → sh.canopy ≤ sh.height s) :
    (Whole progs C H stmt (C.streams (memWord T)) ∧
      let S := C.streams (memWord T)
      let P := placesOf sh rootPos rootLen g cur
      binPcsVerifyAt bin192 p [(pointOf S claimOff n, valueOf S claimOff n)] none (fun _ u => laneAt S cur.apos u)
          (fun _ α' => proverOf sh.folds.sum (msgOf S (formOf sh rootLen) cur.apos) (coinOf S (formOf sh rootLen) cur.sblocks)
            (ringClaim (laneAt S cur.apos) α'))
          (fun _ _ _ => finalOfS S (formOf sh rootLen) cur.apos) (finalEvalM sh.final) (wTrue (pointOf S claimOff n) (valueOf S claimOff n))
          (baseFoldOfG (.turboShake 32) p sh.canopy (rootBytes P S 0) (pathsProofOf sh P S))
          (extAt S 1 (17 * cur.sblocks)) (extAt S 1 (17 * cur.sblocks + bin192.words)) (coinsOf S (formOf sh rootLen) cur.sblocks)
          (qIdxOf sh P S) = true) ∨
      Counted C H stmt T c pr := by
  have htf : p.totalFolds = sh.folds.sum := by unfold BinPcsShape.totalFolds; omega
  refine (accepted_opened progs C H hc hok hpl stmt T pr0 hp hinj hfix c pr h sh rootPos rootLen g cur epos claimOff n R (by omega)
    (by omega) hprog hlanes hsp hal).imp_left fun ⟨hw, ho⟩ => ⟨hw, ?_⟩
  intro S P
  rw [opened_ring _ sh rootPos rootLen g cur claimOff n ho p htf hpv hn]
  exact opened_queries _ sh rootPos rootLen g cur claimOff n ho p hpf hpv hpw hpr hfolds hne hd0 hpb hl256 hreg hdig hcan hcs _ _

end Accepted

#assert_std_axioms take_coins opened_queries accepted_verifier

end PanZk.Zkvm.TransparentOpeningAcceptedQueries
