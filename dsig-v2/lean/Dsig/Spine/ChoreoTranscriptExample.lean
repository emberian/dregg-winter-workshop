-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.ChoreoTranscriptFlat
import Dsig.Spine.ChoreoTranscriptRbr

/-!
# `Dsig.Spine.ChoreoTranscriptExample` — a two-round sum-check over `Z / 5`, run

A closed protocol in the language of `Dsig.Spine.ChoreoTranscript`, with every definition of the
language evaluated on values: the sum-check of a table `f` on `{0, 1}^2` over `Z / 5` (`Fin 5`).
A round: the prover sends the two values `g(0), g(1)` of the round's line (a `Vec F 2`), the
verifier checks `g(0) + g(1)` against the claim and draws a coin `r`, the next claim is `g(r)`, and
the prover folds its table at `r`. Two rounds by `Choreo.rounds`; the claim left is `f~(r1, r2)`.

On the table `[1, 2, 3, 4]` (sum `0`) the checks below run the joint run, the two endpoints, the
wire and its decoder, the verifier on the flat list, and the prover endpoint as a strategy:

* the joint run on the coins `(2, 3)` sends `[3, 2, 0, 1]`, ends with the claim `3` and the folded
  table `[3]`; the two endpoints produce the same (`Choreo.epp_runEndpoints_eq_jointRun` on values);
* the decoder returns a transcript on the four elements sent and on neither `[3, 2, 0]` nor
  `[3, 2, 0, 1, 4]`; the verifier on the flat list returns the claim on the four elements, a failed
  check on a changed element, and no decoding on a list of three or five;
* with coins computed from the messages (`hashed`, as a Fiat–Shamir transcript computes them) the
  verifier, decoding the wire against the same supply, has the prover's transcript;
* the prover endpoint's second message is a function of the first coin (`ProverEndpoint.strat`);
* `sumcheck2_complete`: on every pair of coins the honest prover is accepted with the claim
  `f~(r1, r2) = 1 + 2 r1 + r2`, by evaluation of the joint run;
* a prover of the false claim `1` (`cheat`) is accepted with a true final claim on `9` of its `25`
  runs (`runs`), within the `2 / 5` that two rounds of degree one allow.
-/

namespace Dsig.Spine.Choreo.Example

set_option autoImplicit false

/-- `Z / 5`. -/
abbrev F : Type := Fin 5

def sumL (l : List F) : F := l.foldl (· + ·) 0

/-- The round's line at `0` and `1`: the sums of the two halves of the table. -/
def roundMsg (tbl : List F) : Vec F 2 :=
  ⟨[sumL (tbl.take (tbl.length / 2)), sumL (tbl.drop (tbl.length / 2))], rfl⟩

/-- The table with its first variable set to `r`. -/
def foldTbl (r : F) (tbl : List F) : List F :=
  List.zipWith (fun a b => a + r * (b - a)) (tbl.take (tbl.length / 2)) (tbl.drop (tbl.length / 2))

/-- The line through `g(0), g(1)` at `r`. -/
def lineAt (g : Vec F 2) (r : F) : F := g.val.getD 0 0 + r * (g.val.getD 1 0 - g.val.getD 0 0)

/-- One round: the line's two values, the sum check, a coin, the fold. -/
def round (_ : Nat) (claim : F) :
    Choreo F (List F) (List F) F [Move.send (.vec 2), Move.coins 1] :=
  .send (.vec 2) (fun tbl => (roundMsg tbl, tbl)) fun g =>
    .check "round sum" (decide (g.val.getD 0 0 + g.val.getD 1 0 = claim))
      (.coins 1 fun r =>
        .update (foldTbl (r.val.getD 0 0)) (.finish (lineAt g (r.val.getD 0 0))))

/-- The protocol: two rounds. -/
def scSpec : Spec := roundsSpec (fun _ => [Move.send (.vec 2), Move.coins 1]) 0 2

/-- **The two-round sum-check** of a table of four values, from a claimed sum. -/
def sumcheck2 (claim : F) : Choreo F (List F) (List F) F scSpec := Choreo.rounds round 0 2 claim

/-- The table `f(0,0), f(0,1), f(1,0), f(1,1)`; its sum is `0`. -/
def tbl : List F := [1, 2, 3, 4]

/-- A tape of two coins. -/
def tape (r1 r2 : F) : CoinSupply F scSpec := fun _ => (⟨[r1], rfl⟩, fun _ => (⟨[r2], rfl⟩, ()))

/-- Coins computed from the messages before them. -/
def hashed : CoinSupply F scSpec := fun g1 =>
  (⟨[g1.val.getD 0 0 * 2 + g1.val.getD 1 0 + 1], rfl⟩,
    fun g2 => (⟨[g2.val.getD 0 0 + 3 * g2.val.getD 1 0], rfl⟩, ()))

/-! ## The joint run -/

#guard Transcript.sent scSpec ((sumcheck2 0).jointRun tbl (tape 2 3)).transcript == [3, 2, 0, 1]
#guard Transcript.coins scSpec ((sumcheck2 0).jointRun tbl (tape 2 3)).transcript == [2, 3]
#guard ((sumcheck2 0).jointRun tbl (tape 2 3)).verdict == some 3
#guard ((sumcheck2 0).jointRun tbl (tape 2 3)).proverOut == (3, [3])
-- a false claim fails the first round's check
#guard ((sumcheck2 1).jointRun tbl (tape 2 3)).verdict == none

/-! ## The two endpoints -/

#guard Transcript.sent scSpec
    (runEndpoints ((sumcheck2 0).toProver tbl) (sumcheck2 0).toPublic (tape 2 3)).transcript
  == [3, 2, 0, 1]
#guard (runEndpoints ((sumcheck2 0).toProver tbl) (sumcheck2 0).toPublic (tape 2 3)).verdict
  == some 3
#guard (runEndpoints ((sumcheck2 0).toProver tbl) (sumcheck2 0).toPublic (tape 2 3)).proverOut
  == (3, [3])

/-! ## The wire and its decoder -/

#guard sentLen scSpec == 4
#guard coinLen scSpec == 2
#guard (sumcheck2 0).wire tbl (tape 2 3) == [3, 2, 0, 1]
#guard (Transcript.read scSpec (tape 2 3) [3, 2, 0, 1]).isSome
-- one element short, one too many
#guard (Transcript.read scSpec (tape 2 3) [3, 2, 0]).isNone
#guard (Transcript.read scSpec (tape 2 3) [3, 2, 0, 1, 4]).isNone
#guard (sumcheck2 0).toPublic.verifyFlat (tape 2 3) [3, 2, 0, 1] == some (some 3)
#guard (sumcheck2 0).toPublic.verifyFlat (tape 2 3) [3, 2, 0] == none
#guard (sumcheck2 0).toPublic.verifyFlat (tape 2 3) [3, 2, 0, 1, 4] == none
-- the right length with a changed element decodes and fails the second round's check
#guard (sumcheck2 0).toPublic.verifyFlat (tape 2 3) [3, 2, 0, 2] == some none

/-- The decoder rejects the list one element short and the list one element too long. -/
theorem read_rejects :
    (Transcript.read scSpec (tape 2 3) [3, 2, 0]).isNone = true ∧
      (Transcript.read scSpec (tape 2 3) [3, 2, 0, 1, 4]).isNone = true := by
  decide

/-! ## Coins computed from the messages -/

#guard (sumcheck2 0).wire tbl hashed == [3, 2, 4, 0]
#guard Transcript.coins scSpec ((sumcheck2 0).jointRun tbl hashed).transcript == [4, 4]
#guard (sumcheck2 0).toPublic.verifyFlat hashed [3, 2, 4, 0] == some (some 3)

/-! ## The prover endpoint as a strategy -/

#guard ProverEndpoint.strat scSpec ((sumcheck2 0).toProver tbl) [] 0 == [3, 2]
#guard ProverEndpoint.strat scSpec ((sumcheck2 0).toProver tbl) [2] 1 == [0, 1]
#guard ProverEndpoint.strat scSpec ((sumcheck2 0).toProver tbl) [4] 1 == [4, 0]
-- the first message does not read a coin; the second is not defined before the first coin
#guard ProverEndpoint.strat scSpec ((sumcheck2 0).toProver tbl) [4] 0 == [3, 2]
#guard ProverEndpoint.strat scSpec ((sumcheck2 0).toProver tbl) [] 1 == []

/-- **The honest prover on every pair of coins**: accepted, with the claim `f~(r1, r2)`. -/
theorem sumcheck2_complete :
    ∀ r1 r2 : F, ((sumcheck2 0).jointRun tbl (tape r1 r2)).verdict = some (1 + 2 * r1 + r2) := by
  decide

/-! ## Every run of a prover of a false claim -/

def elems : List F := [0, 1, 2, 3, 4]

/-- A prover of the false claim `1`: a first line with the claimed sum, then a second line that
keeps `g(0)` true and moves `g(1)`. -/
def cheat : ProverEndpoint F Unit scSpec :=
  ((⟨[3, 3], rfl⟩ : Vec F 2), fun r1 =>
    ((⟨[1 + 2 * r1.val.getD 0 0, 2 + 3 * r1.val.getD 0 0], rfl⟩ : Vec F 2), fun _ => ()))

/-- The verifier of the claim `1` accepts and its final claim is the table's value at the coins. -/
def acceptsTrue (t : Transcript F scSpec) : Bool :=
  (sumcheck2 1).toPublic.verify t
    == some (1 + 2 * (Transcript.coins scSpec t).getD 0 0 + (Transcript.coins scSpec t).getD 1 0)

#guard (runs elems scSpec cheat).length == 25
#guard ((runs elems scSpec cheat).filter fun t => (sumcheck2 1).toPublic.accepts t).length == 25
#guard ((runs elems scSpec cheat).filter acceptsTrue).length == 9
#guard 9 * elems.length ≤ 2 * elems.length ^ coinLen scSpec

#assert_std_axioms sumcheck2_complete read_rejects

end Dsig.Spine.Choreo.Example
