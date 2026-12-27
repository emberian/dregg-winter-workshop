-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.OpeningCompletedReplay

/-!
# The opening's permutation schedule

The verifier's Fiat–Shamir messages determine a schedule before any
permutation queries. The schedule contains its absorptions, alignment
and field rounds. The final word is the nonce. The terminal trial reads
the complete query coin starting at the next permutation input.
-/
namespace Dsig.Spine.OpeningFs.Query.Schedule

open Dsig.Emit Dsig.Emit.Duplex Dsig.Spine.FiatShamir Dsig.Spine.BinPcsVerify
open Dsig.Spine.OpeningIop Dsig.Piop CommRingOps
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
set_option autoImplicit false
set_option maxHeartbeats 600000

abbrev F := Dsig.BinField.BinExt320
abbrev Pair := F × F
inductive Cmd where
  | word (w : Nat)
  | align
  | field (two : Bool)

def field [Permutation] (two : Bool) (t : Transcript) : Pair × Transcript :=
  let a := t.challengeExt
  if two then ((a.1, a.2.challengeExt.1), a.2.challengeExt.2)
  else ((a.1, zero), a.2)

def run [Permutation] : List Cmd → Transcript → List Pair × Transcript
  | [], t => ([],t)
  | .word w :: xs, t => run xs (t.absorbWord w)
  | .align :: xs, t => run xs t.align
  | .field two :: xs, t =>
    let c := field two t
    let r := run xs c.2
    (c.1 :: r.1, r.2)

theorem run_append [Permutation] (xs ys : List Cmd) (t : Transcript) :
    run (xs ++ ys) t =
      ((run xs t).1 ++ (run ys (run xs t).2).1, (run ys (run xs t).2).2) := by
  induction xs generalizing t with
  | nil => simp [run]
  | cons x xs ih => cases x <;> simp only [List.cons_append, run, ih]

def limbWords (a : F) := a.1.map (·.val)
def extWords (as : List F) := as.flatMap limbWords
def digWords (db : Nat) (bs : Bytes) :=
  (List.range (db/8)).map fun i => leNat ((bs.drop (8*i)).take 8)
def claimWords (cl : Claim F) :=
  extWords cl.1 ++ limbWords cl.2

def put (ws : List Nat) := ws.map Cmd.word

theorem run_put [Permutation] (ws : List Nat) (t : Transcript) :
    run (put ws) t = ([], t.absorbWords ws) := by
  unfold put Transcript.absorbWords
  induction ws generalizing t with
  | nil => rfl
  | cons w ws ih => exact ih _

theorem absorb_append [Permutation] (xs ys : List Nat) (t : Transcript) :
    t.absorbWords (xs ++ ys) = (t.absorbWords xs).absorbWords ys := List.foldl_append

theorem absorb_exts [Permutation] (as : List F) (t : Transcript) :
    t.absorbWords (extWords as) = t.absorbExts as := by
  unfold extWords Transcript.absorbExts
  induction as generalizing t with
  | nil => rfl
  | cons a as ih => rw [List.flatMap_cons, absorb_append, ih, List.foldl_cons]; rfl

theorem absorb_claims [Permutation] (cs : List (Claim F)) (t : Transcript) :
    t.absorbWords (cs.flatMap claimWords) =
      cs.foldl (fun u cl => (u.absorbExts cl.1).absorbExt cl.2) t := by
  induction cs generalizing t with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons, absorb_append, ih, List.foldl_cons, claimWords, absorb_append, absorb_exts]
    rfl

def statement (r : Row) (out : Output) : List Nat :=
  let ms := MerkleSuite.turboShake r.target.digestBytes
  descriptorWords ms r ++ [out.claims.length] ++ out.claims.flatMap claimWords ++
    digWords ms.db out.root

def outer (r : Row) (out : Output) : List Cmd :=
  put (out.pre ++ statement r out) ++ [.align] ++
    put (out.pf.lanes.flatMap extWords) ++ [.field true]

theorem absorb_lanes [Permutation] (ls : List (List F)) (t : Transcript) :
    t.absorbWords (ls.flatMap extWords) = ls.foldl (fun u s => u.absorbExts s) t := by
  induction ls generalizing t with
  | nil => rfl
  | cons a ls ih => rw [List.flatMap_cons, absorb_append, absorb_exts, ih, List.foldl_cons]

theorem statement_eq [Permutation] (r : Row) (out : Output) :
    (Transcript.new []).absorbWords (out.pre ++ statement r out) = stmtTranscript r out := by
  simp only [statement, absorb_append, absorb_claims]
  rfl

def roundWords (pf : Proof) (two : Bool) (i : Nat) : List Nat :=
  let ab := pf.sumcheck.getD i (zero,zero)
  let cd := pf.terms.getD i (zero,zero)
  extWords [ab.1,ab.2] ++ if two then extWords [cd.1,cd.2] else []

def rounds (pf : Proof) (two : Bool) : Nat → Nat → List Cmd
  | _, 0 => []
  | i, n+1 => put (roundWords pf two i) ++ .field two :: rounds pf two (i+1) n

def oneRound [Permutation] (pf : Proof) (two : Bool) : Nat → Transcript → Pair × Transcript :=
  if two then foldRound pf else tailRound pf

theorem oneRound_eq [Permutation] (pf : Proof) (two : Bool) (i : Nat) (t : Transcript) :
    oneRound pf two i t = field two (t.absorbWords (roundWords pf two i)) := by
  cases two <;> simp only [oneRound, roundWords, Bool.false_eq_true, ↓reduceIte,
    List.append_nil, absorb_append, absorb_exts, field, foldRound, tailRound]

theorem rounds_eq [Permutation] (pf : Proof) (two : Bool) (i n : Nat) (t : Transcript) :
    run (rounds pf two i n) t = runRounds (oneRound pf two) i n t := by
  induction n generalizing i t with
  | zero => rfl
  | succ n ih =>
    simp only [rounds, run_append, run_put, run, List.nil_append, ih, runRounds, oneRound_eq]

def rootWords (db : Nat) (pf : Proof) (n s : Nat) :=
  if s+1 < n then digWords db (pf.roots.getD s []) else []

def stages (db : Nat) (pf : Proof) (n : Nat) : List Nat → Nat → Nat → List Cmd
  | [], _, _ => []
  | k::ks, s, i => rounds pf true i k ++ put (rootWords db pf n s) ++ stages db pf n ks (s+1) (i+k)

theorem absorb_root [Permutation] (db : Nat) (pf : Proof) (n s : Nat) (t : Transcript) :
    t.absorbWords (rootWords db pf n s) =
      if s+1 < n then t.absorbDigest db (pf.roots.getD s []) else t := by
  unfold rootWords
  split <;> rfl

theorem stages_eq [Permutation] (db : Nat) (pf : Proof) (n : Nat) (ks : List Nat)
    (s i : Nat) (t : Transcript) :
    run (stages db pf n ks s i) t = foldStages db pf n ks s i t := by
  induction ks generalizing s i t with
  | nil => rfl
  | cons k ks ih =>
    simp only [stages, run_append, run_put, rounds_eq, absorb_root, List.append_nil, ih,
      oneRound, ↓reduceIte, foldStages]

def commands (r : Row) (out : Output) :=
  outer r out ++ stages r.target.digestBytes out.pf r.folds.length r.folds 0 0 ++
    put (extWords out.pf.final) ++ rounds out.pf false (totalFolds r) r.finalVars ++
    [.word out.pf.nonce]

/-- The ring-switch pair, the fold and tail challenges and the transcript
immediately before the first squeeze of the terminal coin. -/
theorem run_commands [H : Permutation] (r : Row) (out : Output) :
    let ms := MerkleSuite.turboShake r.target.digestBytes
    let t := stmtTranscript r out
    let c := coinsBound ms r out.pf t
    run (commands r out) (Transcript.new []) =
      ((c.eta,c.alpha) :: c.rs, (beforeNonce ms r out.pf t).absorbWord out.pf.nonce) := by
  simp only [commands, outer, run_append, run_put, statement_eq, absorb_lanes, run,
    rounds_eq, stages_eq, absorb_exts, field, oneRound, ↓reduceIte, List.nil_append,
    List.append_nil, List.cons_append, coinsBound, coinsFrom, beforeNonce, bindBound]
  <;> rfl

#assert_std_axioms statement_eq rounds_eq stages_eq run_commands
end Dsig.Spine.OpeningFs.Query.Schedule
