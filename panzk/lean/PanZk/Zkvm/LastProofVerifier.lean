-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.LastProofOpened
import PanZk.Zkvm.TransparentOpeningWeightTrue
import PanZk.Zkvm.TransparentOpeningVerifier

/-!
# What an accepted last proof says of the binary verifier

`LastProofOpened.OpenedWhole` is what the streams of an accepted last proof say of the binary proof's opening. Here it is read as the binary
verifier's own check, `Dsig.Spine.Batch.binPcsVerifyAt (F := bin192)`, whose soundness is `Dsig.Spine.Batch.binPcs_opening_sound`:

* `opened_ring`: on the lanes, the prover's round polynomials, the last polynomial and the coins the streams hold, with the verifier's
  true weight (`TransparentOpeningWeightTrue.weightOf_true192`) and its monomial evaluation of the last polynomial, the verifier's checks
  of an opening of the one claim are its query check alone.
-/

namespace PanZk.Zkvm.LastProofVerifier

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentOpeningRounds PanZk.Zkvm.TransparentOpeningVerifier
open PanZk.Zkvm.TransparentOpeningClaim (ringClaim laneAt)
open PanZk.Zkvm.LastProofSteps (OpenedWhole)
open PanZk.Zkvm.TransparentOpeningPlan (Shape)
open Dsig.BinField Dsig.Piop
open Dsig.Spine (binPcsVerifyAt BinPcsShape combinedHiWeight extBit bitsNat)
open Dsig.Crypto.RingSwitchSubfield (phi)
open Dsig.Category (mle)

set_option autoImplicit false

/-- **The verifier's weight** of the one claim `(z, v)`: the multilinear extension at the coins of `y ↦ φ_α(eq(z[6..], y))`, the form
`BinPcsMember.Honest` asks of `wEval`. -/
def wTrue (z : List bin192.E) (v : bin192.E) (η α : bin192.E) (r : List bin192.E) : bin192.E :=
  mle r fun bs => phi bin192.bits (fun k => extBit (combinedHiWeight r.length [(z, v)] η (bitsNat bs)) k) α

/-- The claim's point, its value, and the form of the opening, as `OpenedWhole` has them. -/
def pointOf (S : Streams) (claimOff n : Nat) : List bin192.E :=
  (List.range n).map fun i => extAt S 2 (claimOff + PanZk.Zkvm.TransparentVm.exportWords bin192 * i)

def valueOf (S : Streams) (claimOff n : Nat) : bin192.E := extAt S 2 (claimOff + PanZk.Zkvm.TransparentVm.exportWords bin192 * n)

def formOf (sh : Shape) (rootLen : Nat) : Form := ⟨sh.folds, rootLen, sh.final⟩

theorem coins_fst (S : Streams) (o : Form) (b : Nat) :
    (coinsOf (F := bin192) S o b).map Prod.fst = PanZk.Zkvm.TransparentOpeningWeight.roundChs bin192 S b (o.folds.sum + o.final) := by
  unfold coinsOf PanZk.Zkvm.TransparentOpeningWeight.roundChs
  rw [List.map_map]
  rfl

/-- **An accepted last proof's opening is the binary verifier's, but the queries.** Where the streams hold `OpenedWhole` of a claim of
`6 + folds + final` coordinates, `binPcsVerifyAt` over `GF(2^192)` of that claim, with the verifier's true weight and on the lanes, the
round polynomials, the last polynomial and the coins the streams hold, is its query check alone. -/
theorem opened_ring (S : Streams) (sh : Shape) (rootPos rootLen g : Nat) (cur : PanZk.Zkvm.TransparentVm.Cursor) (claimOff n : Nat)
    (h : OpenedWhole S sh rootPos rootLen g cur claimOff n) (p : BinPcsShape) (hN : p.totalFolds = sh.folds.sum)
    (hT : p.finalVars = sh.final) (hn : n = 6 + (sh.folds.sum + sh.final))
    (bfa : bin192.E → bin192.E → List (bin192.E × bin192.E) → List bin192.E → List Nat → Bool) (qIdx : List Nat) :
    binPcsVerifyAt bin192 p [(pointOf S claimOff n, valueOf S claimOff n)] none (fun _ u => laneAt S cur.apos u)
        (fun _ α' => proverOf sh.folds.sum (msgOf S (formOf sh rootLen) cur.apos) (coinOf S (formOf sh rootLen) cur.sblocks)
          (ringClaim (laneAt S cur.apos) α'))
        (fun _ _ _ => finalOfS S (formOf sh rootLen) cur.apos) (finalEvalM sh.final) (wTrue (pointOf S claimOff n) (valueOf S claimOff n))
        bfa (extAt S 1 (17 * cur.sblocks)) (extAt S 1 (17 * cur.sblocks + bin192.words)) (coinsOf S (formOf sh rootLen) cur.sblocks) qIdx =
      bfa (extAt S 1 (17 * cur.sblocks)) (extAt S 1 (17 * cur.sblocks + bin192.words))
        ((coinsOf S (formOf sh rootLen) cur.sblocks).take p.totalFolds) (finalOfS S (formOf sh rootLen) cur.apos) qIdx := by
  have hz : (pointOf S claimOff n).length = n := by simp [pointOf]
  have hR := h.opened.1
  rw [h.start, PanZk.Zkvm.TransparentOpeningWeightTrue.weightOf_true192 S _ rfl cur.sblocks _ (extAt S 1 (17 * cur.sblocks))
    (valueOf S claimOff n)] at hR
  have hw : PanZk.Zkvm.TransparentOpeningWeight.roundChs bin192 S cur.sblocks ((pointOf S claimOff n).length - 6) =
      (coinsOf (F := bin192) S (formOf sh rootLen) cur.sblocks).map Prod.fst := by
    rw [coins_fst, hz, hn, Nat.add_sub_cancel_left]
    rfl
  have hl : (pointOf S claimOff n).length - 6 = ((coinsOf (F := bin192) S (formOf sh rootLen) cur.sblocks).map Prod.fst).length := by
    rw [← hw, PanZk.Zkvm.TransparentOpeningWeight.roundChs, List.length_map, List.length_range]
  change Rounds S (formOf sh rootLen) cur.apos cur.sblocks (pointOf S claimOff n) (valueOf S claimOff n) _
    (mle (PanZk.Zkvm.TransparentOpeningWeight.roundChs bin192 S cur.sblocks ((pointOf S claimOff n).length - 6)) fun bs =>
      phi bin192.bits (fun k => extBit (combinedHiWeight ((pointOf S claimOff n).length - 6)
        [(pointOf S claimOff n, valueOf S claimOff n)] (extAt S 1 (17 * cur.sblocks)) (bitsNat bs)) k)
        (extAt S 1 (17 * cur.sblocks + bin192.words))) at hR
  rw [hw] at hR
  rw [hl] at hR
  exact verifyAt_of_rounds S (formOf sh rootLen) cur.apos cur.sblocks _ _ _ _ p hN hT (by rw [hz, hn]; omega) _ bfa qIdx hR

#assert_std_axioms coins_fst opened_ring

section Accepted

open PanZk.Zkvm.LastProofSteps PanZk.Zkvm.TransparentVm Dsig.LastProof Dsig.Emit PanZk.Zkvm.TransparentOpeningNative

variable {E : Type} [LawfulIntegralDomain E] [DecidableEq E]

/-- **An accepted last proof is of a binary proof whose opening the binary verifier checks, but the queries; or the coins fell in a counted
case.** `accepted_opened` and `opened_ring` together: the streams the table holds are a binary proof's (`Whole`), and on them
`binPcsVerifyAt` over `GF(2^192)` of the opening's claim is its query check alone. -/
theorem accepted_binary (progs : List (List (VOp bin192))) (C : Circuit) (H : Hashing) (hc : C.check progs = true)
    (hok : H.ok C.base C.k = true) (hpl : H.placed C = true) (stmt : List Nat) (T : Nat → E)
    (p : Nat) (hp : 81 < p) (hinj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    (hfix : Fixed C H T) (c : CoinsH E) (pr : SentH E) (h : AcceptsH C.k C.nch (pubOf stmt) (colsOf C) T c pr)
    (sh : Shape) (rootPos rootLen g : Nat) (cur : Cursor) (epos claimOff n R : Nat) (hB : sh.placeBits < 64)
    (hprog : (opening sh rootPos rootLen g cur epos claimOff n).prog ∈ progs) (hlanes : C.lanes = some (cur.apos, R))
    (hsp : H.sponges = sponges bin192 sh) (hal : H.aliases = aliases bin192 sh)
    (ps : BinPcsShape) (hN : ps.totalFolds = sh.folds.sum) (hT : ps.finalVars = sh.final) (hn : n = 6 + (sh.folds.sum + sh.final))
    (bfa : bin192.E → bin192.E → List (bin192.E × bin192.E) → List bin192.E → List Nat → Bool) (qIdx : List Nat) :
    (Whole progs C H stmt (C.streams (memWord T)) ∧
      let S := C.streams (memWord T)
      binPcsVerifyAt bin192 ps [(pointOf S claimOff n, valueOf S claimOff n)] none (fun _ u => laneAt S cur.apos u)
          (fun _ α' => proverOf sh.folds.sum (msgOf S (formOf sh rootLen) cur.apos) (coinOf S (formOf sh rootLen) cur.sblocks)
            (ringClaim (laneAt S cur.apos) α'))
          (fun _ _ _ => finalOfS S (formOf sh rootLen) cur.apos) (finalEvalM sh.final) (wTrue (pointOf S claimOff n) (valueOf S claimOff n))
          bfa (extAt S 1 (17 * cur.sblocks)) (extAt S 1 (17 * cur.sblocks + bin192.words)) (coinsOf S (formOf sh rootLen) cur.sblocks) qIdx =
        bfa (extAt S 1 (17 * cur.sblocks)) (extAt S 1 (17 * cur.sblocks + bin192.words))
          ((coinsOf S (formOf sh rootLen) cur.sblocks).take ps.totalFolds) (finalOfS S (formOf sh rootLen) cur.apos) qIdx) ∨
      Counted C H stmt T c pr :=
  (accepted_opened progs C H hc hok hpl stmt T p hp hinj hfix c pr h sh rootPos rootLen g cur epos claimOff n R (by omega) hB hprog
    hlanes hsp hal).imp_left fun ⟨hw, ho⟩ => ⟨hw, opened_ring _ sh rootPos rootLen g cur claimOff n ho ps hN hT hn bfa qIdx⟩

end Accepted

#assert_std_axioms accepted_binary

end PanZk.Zkvm.LastProofVerifier
