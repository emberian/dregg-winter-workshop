-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.FlatCBatchedRows

/-! # A sequence of one run of word rows, ended by the claim batch

`FlatCBatchedRows.splitBatch_sound` is about a game whose runs are laid out as one of the four receivers
(`FlatCReceivers.Laid`) and whose statement has the batched ending (word `0` is `1`). `FlatCCount.rowsGame` is a
game with that layout and the other ending. Here is one with both, for every statement of word rows, every
strategy of the run's prover and every strategy of the claim batch's:

* `rowsGameB`: the statement of `rowsWords` with word `0` set to `1`, the run given the first `rowsDraws e` challenges.
* `rowsGameB_run`, `rowsGameB_ok`, `rowsGameB_claims`: it has the layout `WordRowsRun`, its words are ones `verify`
  runs, and its one run hands on one claim.
* `rows_batched_sequence`: `splitBatch_sound` at that game, with one claim. Its hypotheses are of the statement
  (sizes, the domain's node `2`), of the table (`bad`: a row of the run's relation is false of the bits `t`) and of
  the claim batch's shape (`logical`: the committed table `W` stands for the table of those bits).
-/

namespace Dsig.Verifier.FlatCSound

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Verifier.FlatCModel
open Dsig.Verifier.WordRowsCRun (nAll nIn nOut nLin lanes val)
open Dsig.Verifier.WordRowsCRunSound (withCh)
open Dsig.Verifier.ClaimBatchCSound (decode)

set_option autoImplicit false

section game

variable {F : Type} [LawfulField F]

/-- The words of `rowsWords` with the batched ending: word `0` is `1`. -/
def rowsWordsB (e : WordRowsCDyn.Env F) (sel m : Nat) : List UInt64 :=
  [1, 0, 1, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, UInt64.ofNat (nIn e), UInt64.ofNat (nIn e),
    UInt64.ofNat (lanes e + nLin e + 1 + nIn e), UInt64.ofNat (lanes e), UInt64.ofNat sel, UInt64.ofNat m]

/-- The game of that statement's run: `e` has the receiver's words, its nodes and the prover's strategy; `E0` gives
the rest, of which `splitBatch` replaces the claim batch's. -/
def rowsGameB (E0 : FlatEnv F) (e : WordRowsCDyn.Env F) (sel m : Nat) : Game F where
  E c := { E0 with w := fun i => (rowsWordsB e sel m).getD i.toNat 0, wr := fun _ => withCh e (c.take (rowsDraws e)) }
  hw _ := rfl

theorem rowsGameB_run (E0 : FlatEnv F) (e : WordRowsCDyn.Env F) {sel m : Nat} (hs : sel < 2 ^ m)
    (hsz : lanes e + nLin e + 1 + nIn e < 2 ^ 64) (hsel : sel < 2 ^ 64) (hm : m < 2 ^ 64) :
    WordRowsRun (rowsGameB E0 e sel m) 0 (rowsDraws e) 0 (fun _ => e) sel m where
  kind := rfl
  claims o ho q hq := by
    have ho' : o = 4 := ho
    subst ho'
    have hq' : q = 12 := hq
    subst hq'
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact UInt64.toNat_ofNat_of_lt' (show nIn e < 2 ^ 64 by omega)
    · exact UInt64.toNat_ofNat_of_lt' (show nIn e < 2 ^ 64 by omega)
    · exact UInt64.toNat_ofNat_of_lt' hsz
    · exact UInt64.toNat_ofNat_of_lt' (show lanes e < 2 ^ 64 by omega)
    · exact UInt64.toNat_ofNat_of_lt' hsel
    · exact UInt64.toNat_ofNat_of_lt' hm
  sel_lt := hs
  words _ := rfl
  own := rfl
  env p x y hp hx := by
    obtain rfl := List.length_eq_zero_iff.1 hp
    show withCh e (([] ++ x ++ y).take (rowsDraws e)) = withCh e x
    rw [List.nil_append, ← hx, List.take_left']
    rfl

theorem rowsGameB_ok (E0 : FlatEnv F) (e : WordRowsCDyn.Env F) (sel m : Nat) (c : List F) :
    FlatC.wordsOk (MTk ((rowsGameB E0 e sel m).E c)) = true := by
  have w0 : ((rowsGameB E0 e sel m).E c).w 0 = 1 := rfl
  have w1 : ((rowsGameB E0 e sel m).E c).w 1 = 0 := rfl
  have w2 : ((rowsGameB E0 e sel m).E c).w 2 = 1 := rfl
  have w3 : ((rowsGameB E0 e sel m).E c).w (3 + 0 + 0) = 4 := rfl
  have w4 : ((rowsGameB E0 e sel m).E c).w 4 = 0 := rfl
  unfold FlatC.wordsOk
  rw [FlatC.kindsOk]
  simp only [FlatC.rd, word_def, w0, w1, w2]
  rw [FlatC.kindsOk]
  simp only [FlatC.rd, word_def, w3, w4]
  rw [dite_eq_left (by decide +kernel), ite_eq_left (by decide +kernel), dite_eq_right (by decide +kernel)]
  decide +kernel

/-- The one run hands on one claim. -/
theorem rowsGameB_claims (E0 : FlatEnv F) (e : WordRowsCDyn.Env F) (sel m : Nat) (c : List F) :
    ((runs ((rowsGameB E0 e sel m).E c)).flatMap (·.claims)).length = 1 := by
  have w1 : ((rowsGameB E0 e sel m).E c).w 1 = 0 := rfl
  have w2 : ((rowsGameB E0 e sel m).E c).w 2 = 1 := rfl
  have w3 : ((rowsGameB E0 e sel m).E c).w (3 + 0 + 0) = 4 := rfl
  have w10 : ((rowsGameB E0 e sel m).E c).w (4 + 6) = 0 := rfl
  have w11 : ((rowsGameB E0 e sel m).E c).w (4 + 7 + 0) = 1 := rfl
  have one : idx 0 (1 : UInt64) = [0] := by decide +kernel
  unfold runs
  rw [w1, w2, one]
  simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, runK, runRes,
    List.length_map]
  rw [w3, w10, w11]
  exact congrArg List.length one

end game

section sequence

variable {CF : Dsig.BinField.ChallengeField} [DecidableEq CF.E]

/-- The run of `rowsGameB`, as a run of the word rows' receiver. -/
def rowsLaidB (pins : Dsig.Compiler.ArxPinned.Pinned CF) (E0 : FlatEnv CF.E) (e : WordRowsCDyn.Env CF.E)
    {sel m : Nat} (hs : sel < 2 ^ m) (hsz : lanes e + nLin e + 1 + nIn e < 2 ^ 64) (hsel : sel < 2 ^ 64)
    (hm : m < 2 ^ 64) (hnd : e.nd 2 ≠ zero ∧ e.nd 2 ≠ one) :
    Laid pins (rowsGameB E0 e sel m) 0 (rowsDraws e) 0 :=
  .rows (fun _ => e) sel m (rowsGameB_run E0 e hs hsz hsel hm) (fun _ => hnd)

/-- **The sequence of one run of word rows, ended by the claim batch.** `FlatC.verify` on the statement
`rowsWordsB`, against any strategy `e.P` of the run's prover and any strategy of the claim batch's that depends on
the run's challenges, accepts with a reduced claim true of the committed table `W`, whose logical table is that of
bits `t` of which a row of the run is false, on at most the run's `err` and `2 nc` in `|S|` of the challenges:
`rowsDraws e` of the run, then `1 + nc` of the claim batch, `nc = (w 2).toNat` its committed variables. -/
theorem rows_batched_sequence (pins : Dsig.Compiler.ArxPinned.Pinned CF) (E0 : FlatEnv CF.E)
    (e : WordRowsCDyn.Env CF.E) {sel m : Nat} (hs : sel < 2 ^ m) (hsz : lanes e + nLin e + 1 + nIn e < 2 ^ 64)
    (hsel : sel < 2 ^ 64) (hm : m < 2 ^ 64) (hnd : e.nd 2 ≠ zero ∧ e.nd 2 ≠ one)
    (w : UInt64 → UInt64) (strategy : List CF.E → List CF.E → Nat → List CF.E)
    (S : List CF.E) (hS : S.Nodup) (t : Nat → Bool) (W : List Bool → CF.E)
    (logical : tabOf (w 1).toNat ((decode w).logical W) = bitsTab t)
    (bad : ¬ (rowsLaidB pins E0 e hs hsz hsel hm hnd).Rel t) :
    ((tuples S (rowsDraws e + (1 + (w 2).toNat))).filter
      (redAccTrue (splitBatch (rowsGameB E0 e sel m) (rowsDraws e) w strategy) (tabOf (w 2).toNat W))).length *
        S.length ≤
      ((rowsLaidB pins E0 e hs hsz hsel hm hnd).err + 2 * (w 2).toNat) *
        S.length ^ (rowsDraws e + (1 + (w 2).toNat)) := by
  have hj : 0 < (rowsGameB E0 e sel m).nRuns := by
    show 0 < (idx 0 (1 : UInt64)).length
    decide +kernel
  have h := splitBatch_sound (rowsLaidB pins E0 e hs hsz hsel hm hnd) 0 w strategy (rowsGameB_ok E0 e sel m [])
    rfl hj t S hS bad W logical 1 (by omega)
    (fun p _ => Nat.le_of_eq (rowsGameB_claims E0 e sel m p))
  rwa [Nat.zero_add, Nat.add_zero, Nat.sub_self, Nat.zero_add] at h

end sequence

#assert_std_axioms rowsGameB_run rowsGameB_ok rowsGameB_claims rows_batched_sequence

end Dsig.Verifier.FlatCSound
