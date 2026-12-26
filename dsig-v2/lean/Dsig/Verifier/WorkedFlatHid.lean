-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.FlatCHidEnd
import Dsig.Verifier.WorkedSeal
import Dsig.Verifier.WorkedWordRows
import Dsig.Verifier.WorkedClaimBatch
import Dsig.Verifier.WorkedIntMul
import Dsig.Verifier.WorkedArx
import Dsig.Tooth

/-! # The hiding flat sequence's clauses are met by an evaluation

`FlatCHidEnd.OpsSound` states, of the operations a hiding evaluation of `fl_verify` is made with, what
every call must do. Of Rust's (`Supplied.extern`) Lean proves nothing. Here operations written in Lean
meet every clause, at an evaluation that did not fail: one run, its product check, two claims, the
hiding claim batch and the bank fold, over `GF(2)` with handles that are words
(`Dsig.Verifier.WorkedForms`).

* The run is the word rows' worked evaluation (`WorkedWordRows.worked`): thirty-four values padded by the
  slots `0 .. 33` and one product of two carried values, its wire padded by slot `34`.
* `sealS`: its product check on the words `0, 34, 1`: the wire, the cross term, `e` and the opened value,
  and two queries, on the slots `34 .. 36`.
* The claims are the run's outputs `0` and `8` (carried: `1 + b(33)` and `b(32)`) at the points the
  selectors `38` and `19` spell.
* `cb`: the hiding claim batch on them, its six rounds padded by the slots `37 .. 48`, the reduced value in
  the clear, one query.
* `foldS`: the bank fold of the five queries kept, with `λ = 1`: one query.

`supplied` are the operations, `fenv` the model's environment, `arena` what the evaluation holds at its
end. `worked_opsSound`: they meet `FlatCHidEnd.OpsSound`. `bank` is a bank at which every query kept is
zero and the product's wire is the product of its factors: there `worked_ended` is `FlatCHidEnd.accepts`
with neither of its two events, so the hiding model and the clear run accept on this statement.

What this does not say: anything of Rust. That the externs meet the clauses is `OpsSound Supplied.extern`,
a hypothesis wherever a theorem speaks of the deployed verifier. -/

namespace Dsig.Verifier.WorkedFlatHid

open Dsig.Piop CommRingOps LawfulCommRing
open Dsig.BinField (GF2)
open Dsig.Verifier.FlatFS Dsig.Verifier.FlatCHid Dsig.Verifier.FlatCHidModel Dsig.Verifier.FlatCHidEnd
open Dsig.Verifier.HidArena Dsig.Verifier.HidEnd Dsig.Verifier.WorkedForms Dsig.Verifier.WorkedSeal
open Dsig.Verifier.FlatCModel (drawnOf idx pointOf)

set_option autoImplicit false

/-! ## The evaluation -/

/-- The run. -/
abbrev run : Data := WorkedWordRows.worked

/-- The run's product check, before its recording: the words `base, sends, p`, the product's wire, the
cross term and the opened value in the clear, `e`, and the product's two factors. -/
def sealBase : Seal where
  w := sealWords 0 34 1
  msg := fun tag => if tag = 0 then [one] else if tag = 1 then [zero] else [one]
  e := one
  fac := fun _ i => if i = 0 then wireW (one, some 18) else wireW (one, some 19)
  q := fun _ => pubW zero
  scr := []
  qs := []

/-- The product check with what its recording leaves. -/
def sealS : Seal := sealBase.with (SealC.check (WorkedSeal.RecH sealBase) (T := Rec) Rec.start)

/-- The two claims' values: the run's outputs `0` and `8`, counted from the end of its scratch list. -/
def cl : List UInt64 := [run.scr.getD (run.scr.length - 1 - 0) 0, run.scr.getD (run.scr.length - 1 - 8) 0]

/-- The claim batch, before its recording: `WorkedClaimBatch`'s view and challenges, the two claims at the
points `pts`, six rounds of two values each padded by its own slot from `37`, and the reduced value in
the clear. -/
def cbBase : Data where
  w := wordsOf WorkedClaimBatch.words
  ch := [one, one, one, zero, zero, one, zero]
  pts := [zero, one, one, zero, zero, one, one, one, zero, zero, one, zero]
  Ph := fun c tag =>
    if tag = 2 then [(g2 (c.length % 2 == 0), some (2 * c.length + 35)), (one, some (2 * c.length + 36))]
    else [(one, none)]
  scr := []
  prods := []
  qs := []

/-- The claim batch with what its recording leaves. -/
def cb : Data := cbBase.with (ClaimBatchC.receive (H := WorkedClaimBatch.RecH cbBase) ⟨cl, 0, []⟩ 2 false)

/-- Every query kept, in order: the run's, its product check's, the claim batch's. -/
def kept : List UInt64 := run.qs ++ sealS.qs ++ cb.qs

/-- The bank fold, before its recording: the word `[n]`, `λ`, and the queries kept. -/
def foldBase : Seal where
  w := fun i => if i = 0 then UInt64.ofNat kept.length else 0
  msg := fun _ => []
  e := one
  fac := fun _ _ => 0
  q := fun i => kept.getD i 0
  scr := []
  qs := []

/-- The bank fold with what its recording leaves. -/
def foldS : Seal := foldBase.with (SealC.fold (WorkedSeal.RecH foldBase) (T := Rec) Rec.start)

/-- The flat words: the hiding ending, no binding word, one run; its record at word `6`; the claim batch's
base slot `37` and the bank's `62` slots; the record `kind 0, a, b, base 0, sends 34, prods 1`, no header
word, two claims `j b n b' n' sel m`. -/
def words : List UInt64 :=
  [2, 0, 1, 6, 37, 62, 0, 0, 0, 0, 34, 1, 0, 2, 0, 0, 0, 0, 0, 38, 6, 8, 0, 0, 0, 0, 19, 6]

/-- A bank at which everything the evaluation kept holds. -/
def bank : Nat → GF2 := bankOf [0, 37]

/-! ## The operations, the environment, the arena -/

/-- How an element meets the transcript: one word. -/
def lim : Limbs GF2 := ⟨1, fun v => [if bb v then 1 else 0], fun ws => g2 (ws.headD 0 != 0)⟩

/-- **The operations**: the flat words, the word rows' for every run, the product check's at the address
`0` and the bank fold's at any other, the claim batch's. The kinds this statement does not run have their
own worked operations. -/
def supplied : Supplied where
  word := fun _ => wordsOf words
  wr := fun _ => WorkedWordRows.ops run
  im := fun _ => WorkedIntMul.ops WorkedIntMul.worked
  ax := fun _ => WorkedArx.ops WorkedArx.worked
  wi := fun _ => WorkedWiring.ops WorkedWiring.worked
  se := fun cx => if cx = 0 then sops sealS else sops foldS
  cb := fun _ => WorkedClaimBatch.ops cb

/-- **The model's environment**: the flat words, the run's environment and wire values, its product check's
messages, `e` and factors, the claim batch's, the fold's `λ`. -/
def fenv : HFlatEnv GF2 where
  w := wordsOf words
  lim := lim
  wr := fun _ => WorkedWordRows.env run
  im := fun _ => WorkedIntMul.env WorkedIntMul.worked
  ax := fun _ => WorkedArx.env WorkedArx.worked.data
  wi := fun _ => WorkedWiring.env WorkedWiring.worked
  Ph := fun _ => run.Ph
  se := fun _ => ⟨sealS.msg, sealS.e, fun j i => carry (sealS.fac j i)⟩
  cbw := cb.w
  cbPh := cb.Ph
  cbch := cb.ch
  lam := foldS.e

/-- The run as the evaluation left it: the receiver's arena, the product check's, and the nineteen
challenges the receiver drew. -/
def runArena : RunArena GF2 := ⟨0, run.arena, 0, sealS.data.arena, drawnOf run.ch 19⟩

/-- The claims `fl_claim` appends for the run whose record is at `o` (`FlatCHidEnd.claimsOf`). -/
def claimsAt (o : UInt64) : List (List GF2 × BH GF2) :=
  (idx 0 (fenv.w (o + 7 + fenv.w (o + 6)))).map
    (hclaimAt fenv (runArena.rcv.scr.map runArena.rcv.carry) runArena.ch (o + 7 + fenv.w (o + 6) + 1))

/-- **What the evaluation holds at its end.** -/
def arena : HFArena GF2 where
  ok := true
  run := fun _ => runArena
  claims := (idx 0 (fenv.w 2)).flatMap fun k => claimsAt (fenv.w (3 + fenv.w 1 + k))
  batchCx := 0
  batch := cb.arena
  reduced := some ((drawnOf cb.ch 7).drop 1, one)
  qs := kept.map carry
  foldCx := 1
  fold := foldS.data.arena

/-! ## The words -/

theorem w6 : fenv.w 6 = 0 := by kernel_rfl
theorem w9 : fenv.w (6 + 3) = 0 := by kernel_rfl
theorem w10 : fenv.w (6 + 4) = 34 := by kernel_rfl
theorem w11 : fenv.w (6 + 5) = 1 := by kernel_rfl
theorem record0 : fenv.w (3 + fenv.w 1 + 0) = 6 := by kernel_rfl

/-- The one run. -/
theorem runs_eq : idx 0 (fenv.w 2) = [0] := by
  rw [FlatCModel.idx_eq]; rfl

theorem words_ok (b : Nat → GF2) : FlatC.wordsOk (HTk fenv b) = true := by kernel_rfl

theorem apart : EndingApart fenv.w := by
  refine EndingApart.of_bounds _ (by decide) fun k hk o ho => ?_
  rw [runs_eq] at hk
  obtain rfl := List.mem_singleton.1 hk
  subst ho
  decide

/-! ## The run -/

/-- The wire of the run's product is the proof's product padded by slot `34`. -/
theorem wire34 : carry (wireW (one, some 34)) = BH.pad one 34 := by
  have h1 : car (wireW ((one : GF2), some 34)) = true := by decide
  have h2 : cst (wireW ((one : GF2), some 34)) = one := by decide
  have hv : (fun b : Nat → GF2 => add (cst (wireW ((one : GF2), some 34))) (evL b (wireW ((one : GF2), some 34)) (List.range 62))) =
      fun b => add one (b 34) := by
    funext b
    have h := eval_wireW b ((one : GF2), some 34) (by decide)
    rw [eval_carW b _ h1] at h
    exact h
  show (⟨car (wireW ((one : GF2), some 34)), cst (wireW ((one : GF2), some 34)),
    fun b => add (cst (wireW ((one : GF2), some 34))) (evL b (wireW ((one : GF2), some 34)) (List.range 62))⟩ : BH GF2) = ⟨true, one, fun b => add one (b 34)⟩
  rw [hv, h1, h2]

set_option maxRecDepth 100000 in
/-- The hiding model's run draws nineteen challenges, at every bank at which the run's arena holds. -/
theorem run_d (b : Nat → GF2) (hb : run.arena.Holds b) :
    (WordRowsC.receive (H := WrB (WorkedWordRows.env run) run.Ph lim b) (⟨HSt.init, []⟩ : Sh (HSt GF2) GF2)).st.d = 19 := by
  have e1 := congrArg WordRowsCDyn.St.d
    (wordRows_hid (WorkedWordRows.env run) run.Ph lim b (⟨HSt.init, []⟩ : Sh (HSt GF2) GF2))
  have e2 := congrArg WordRowsCDyn.St.d
    (WordRowsCEnd.run_model (WorkedWordRows.ops run) (wrClear (WorkedWordRows.env run) run.Ph b) (run.arena.at b))
  have e3 : (WordRowsC.receive (H := WorkedWordRows.RHb run b hb) (T := WorkedWordRows.RTb run b hb)
        (WorkedWordRows.rstart hb)).p =
      WordRowsCEnd.run (WorkedWordRows.ops run) (wrClear (WorkedWordRows.env run) run.Ph b) (run.arena.at b) :=
    WordRowsCRecv.receive_hom (WorkedWordRows.refHom hb) (WordRowsCRun.recvOk_words (fun _ => rfl))
      (WorkedWordRows.rstart hb)
  have e4 : (WordRowsC.receive (H := WorkedWordRows.RHb run b hb) (T := WorkedWordRows.RTb run b hb)
      (WorkedWordRows.rstart hb)).p.σ.d = 19 := by kernel_rfl
  exact e1.trans (e2.symm.trans ((congrArg (fun p => p.σ.d) e3).symm.trans e4))

/-- The product check's environment at the model is the worked check's. -/
theorem sealEnv_eq (b : Nat → GF2) :
    sealEnvAt fenv b (UInt64.toNat 0) (fenv.w (6 + 3)) (fenv.w (6 + 4)) (fenv.w (6 + 5)) = senv sealS b := by
  have hq : (fun _ : Nat => (zero : GF2)) = fun i => (carry (sealS.q i)).eval b :=
    funext fun _ => (eval_pubW' b zero).symm
  rw [w9, w10, w11]
  show (⟨sealWords 0 34 1, sealS.msg, sealS.e, fun j i => (carry (sealS.fac j i)).eval b, b, fun _ => zero⟩ :
    SealCModel.Env GF2) = _
  rw [hq]; rfl

theorem kept_map : arena.qs = run.arena.qs ++ sealS.data.arena.qs ++ cb.arena.qs := by
  show (run.qs ++ sealS.qs ++ cb.qs).map carry = _
  rw [List.map_append, List.map_append]; rfl

/-- **The run's receiver meets its clauses** (`WorkedWordRows.worked_hiding`): the record's kind is `0`, the
word rows. -/
theorem worked_receiver :
    ReceiverSound supplied fenv 0 (fenv.w 6) (fenv.w (6 + 1)) (fenv.w (6 + 2)) 0 run.arena := by
  unfold ReceiverSound
  simp only [w6, ↓reduceIte]
  exact WorkedWordRows.worked_hiding

set_option maxRecDepth 100000 in
/-- **The run's clauses are met**: the word rows' receiver, the product check, and the glue between them. -/
theorem worked_run : RunSound supplied fenv arena 6 0 where
  ok := ⟨rfl, rfl⟩
  receiver := worked_receiver
  ch := fun b hb => by
    simp only [hrunOf, w6, ↓reduceIte]
    exact congrArg (drawnOf run.ch) (run_d b hb).symm
  check := fun b hb => by
    rw [sealEnv_eq b]
    exact check_sound (S := sealS) hb (by kernel_rfl)
  clear := rfl
  factors :=
    (show run.arena.prods = [(carry (wireW (one, some 18)), carry (wireW (one, some 19)), BH.pad one 34)] from by
      rw [← wire34]; rfl).trans (by kernel_rfl)
  slots := by rw [w9, w10, w11]; decide
  kept := fun q hq => by
    rw [kept_map]
    rcases hq with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact List.mem_append_left _ (List.mem_append_right _ h)

/-! ## The claim batch -/

set_option maxRecDepth 100000 in
/-- **The claim batch's clauses are met** on the run's two outputs, at every bank at which its arena holds. -/
theorem cb_hiding : HidEnd.ClaimBatchSound (WorkedClaimBatch.ops cb) (WorkedClaimBatch.env cb) cb.Ph cb.arena 2
    (WorkedClaimBatch.vals cl) 2 :=
  fun _ hb => WorkedClaimBatch.sound hb cl (by kernel_rfl)

set_option maxRecDepth 100000 in
theorem claims_pts : arena.claims.flatMap (·.1) = cb.pts := by kernel_rfl

set_option maxRecDepth 100000 in
theorem claims_vals : arena.claims.map (·.2) = WorkedClaimBatch.vals cl := by kernel_rfl

set_option maxRecDepth 100000 in
theorem claims_len : UInt64.ofNat arena.claims.length = 2 := by kernel_rfl

set_option maxRecDepth 100000 in
/-- The hiding model's claim batch draws seven challenges, at every bank at which its arena holds. -/
theorem batch_d (b : Nat → GF2) (hb : cb.arena.Holds b) :
    (ClaimBatchC.receive (H := CbB (WorkedClaimBatch.env cb) cb.Ph lim b)
      (⟨⟨WorkedClaimBatch.vals cl, 0, true, [], 0⟩, []⟩ : Sh (HSt GF2) GF2) 2 false).st.d = 7 := by
  have e1 := congrArg ClaimBatchCDyn.St.d (claimBatch_hid (WorkedClaimBatch.env cb) cb.Ph lim b
    (⟨⟨WorkedClaimBatch.vals cl, 0, true, [], 0⟩, []⟩ : Sh (HSt GF2) GF2) 2 false)
  have e2 := congrArg ClaimBatchCDyn.St.d (ClaimBatchCEnd.run_model (WorkedClaimBatch.ops cb)
    (cbClear (WorkedClaimBatch.env cb) cb.Ph b) (cb.arena.atCb b) (UInt64.ofNat cl.length)
    ((WorkedClaimBatch.vals cl).map (BH.eval b)) (UInt64.ofNat cl.length) false)
  have e3 : (WorkedClaimBatch.rrun hb cl).p = ClaimBatchCEnd.run (WorkedClaimBatch.ops cb)
      (cbClear (WorkedClaimBatch.env cb) cb.Ph b) (cb.arena.atCb b) (UInt64.ofNat cl.length)
      ((WorkedClaimBatch.vals cl).map (BH.eval b)) (UInt64.ofNat cl.length) false :=
    ClaimBatchCRecv.receive_hom (WorkedClaimBatch.refHom hb) (WorkedClaimBatch.rstart hb cl) _ false
  have e4 : (WorkedClaimBatch.rrun hb cl).p.σ.d = 7 := by kernel_rfl
  exact e1.trans (e2.symm.trans ((congrArg (fun p => p.σ.d) e3).symm.trans e4))

theorem hbatch_d (b : Nat → GF2) (hb : cb.arena.Holds b) : (hbatchRun fenv b arena.claims).st.d = 7 := by
  have key : ∀ (pts : List GF2) (vs : List (BH GF2)) (n : UInt64), pts = cb.pts → vs = WorkedClaimBatch.vals cl →
      n = 2 → (ClaimBatchC.receive (H := CbB (fenv.cbEnv pts) fenv.cbPh fenv.lim b)
        (⟨⟨vs, 0, true, [], 0⟩, []⟩ : Sh (HSt GF2) GF2) n false).st.d = 7 := by
    intro pts vs n h1 h2 h3
    subst h1 h2 h3
    exact batch_d b hb
  exact key _ _ _ claims_pts claims_vals claims_len

set_option maxRecDepth 100000 in
/-- **The claim batch's call is met**: on the claims collected, with the reduced claim it hands on. -/
theorem worked_batch : BatchSound supplied fenv arena where
  points := by kernel_rfl
  ok := rfl
  batch := by
    rw [claims_pts, claims_vals, claims_len]
    exact cb_hiding
  clear := rfl
  kept := fun q hq => by
    rw [kept_map]; exact List.mem_append_right _ hq
  nonempty := fun h => by
    have hl := congrArg List.length h
    rw [show arena.batch.scr.length = 31 from by kernel_rfl] at hl
    exact absurd hl (by decide)
  reduced := fun b hb => by
    have hv : (arena.batch.at b).val (arena.batch.scr.getD (arena.batch.scr.length - 1) 0) = one := by
      show (carry (cb.scr.getD (cb.scr.length - 1) 0)).eval b = one
      rw [show cb.scr.getD (cb.scr.length - 1) 0 = pubW one from by kernel_rfl]
      exact eval_pubW' b one
    rw [hbatch_d b hb, hv]
    rfl

/-! ## The bank fold -/

theorem getH_map (l : List UInt64) (i : Nat) (b : Nat → GF2) :
    (getH (l.map carry) i).eval b = (carry (l.getD i 0)).eval b := by
  have h0 : (carry 0).eval b = (zero : GF2) := rfl
  unfold getH
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? with
  | none => exact h0.symm
  | some h => rfl

/-- The bank fold's environment at the model is the worked fold's. -/
theorem foldEnv_eq (b : Nat → GF2) : foldEnv fenv b arena.qs = senv foldS b := by
  have hq : (fun i => (getH (kept.map carry) i).eval b) = fun i => (carry (kept.getD i 0)).eval b :=
    funext fun i => getH_map kept i b
  have hf : (fun _ _ : Nat => (zero : GF2)) = fun j i => (carry (foldS.fac j i)).eval b :=
    funext fun _ => funext fun _ => (show (carry 0).eval b = (zero : GF2) from rfl).symm
  show (⟨fun i => if i = 0 then UInt64.ofNat (kept.map carry).length else 0, fun _ => [], foldS.e,
    fun _ _ => zero, b, fun i => (getH (kept.map carry) i).eval b⟩ : SealCModel.Env GF2) =
    ⟨foldS.w, foldS.msg, foldS.e, fun j i => (carry (foldS.fac j i)).eval b, b, fun i => (carry (foldS.q i)).eval b⟩
  rw [hq, List.length_map, hf]; rfl

set_option maxRecDepth 100000 in
theorem kept_count : arena.qs.length = 5 := by kernel_rfl

set_option maxRecDepth 100000 in
/-- **The bank fold's call is met**: every query kept folded into one. -/
theorem worked_fold : FoldRun supplied fenv arena where
  ok := rfl
  fold := fun b hb => by
    rw [foldEnv_eq b]
    exact fold_sound (S := foldS) hb (by kernel_rfl)
  count := by rw [kept_count]; decide
  products := Nat.zero_le _
  queries := by
    rw [FoldTrace.cost_eq, kept_count, show arena.fold.qs.length = 1 from by kernel_rfl]
    decide

/-! ## The whole -/

/-- **Every call of the evaluation met its clause.** -/
theorem worked_calls : Calls supplied fenv arena where
  words := ⟨words_ok, by kernel_rfl⟩
  apart := apart
  runs := fun k hk => by
    rw [runs_eq] at hk
    obtain rfl := List.mem_singleton.1 hk
    rw [record0]
    exact worked_run
  claims := rfl
  batch := worked_batch
  fold := worked_fold

/-- **Some operations meet `FlatCHidEnd.OpsSound`**, at an evaluation that did not fail: one run with a
product of two carried values, its product check, two claims, the claim batch and the bank fold. -/
theorem worked_opsSound : OpsSound supplied 0 fenv arena := ⟨fun _ => rfl, fun _ => worked_calls⟩

/-! ## A bank at which it holds -/

set_option maxRecDepth 100000 in
theorem run_holds : run.arena.Holds bank := holds_of (by kernel_rfl)

set_option maxRecDepth 100000 in
theorem seal_holds : sealS.data.arena.Holds bank := holds_of (by kernel_rfl)

set_option maxRecDepth 100000 in
theorem cb_holds : cb.arena.Holds bank := holds_of (by kernel_rfl)

set_option maxRecDepth 100000 in
theorem fold_holds : foldS.data.arena.Holds bank := holds_of (by kernel_rfl)

/-- What the opening proves of the bank: the fold's one query is zero under it. -/
theorem worked_opened : Opened arena bank := fun q hq => by
  refine fold_holds.qs q ?_
  cases hl : arena.fold.qs with
  | nil => rw [hl] at hq; cases hq
  | cons x xs =>
    rw [hl] at hq
    cases hq
    exact hl ▸ List.mem_cons_self

/-- Every query kept is zero under the bank. -/
theorem kept_zero (q : BH GF2) (hq : q ∈ arena.qs) : q.eval bank = zero := by
  rw [kept_map] at hq
  rcases List.mem_append.1 hq with h | h
  · rcases List.mem_append.1 h with h | h
    · exact run_holds.qs q h
    · exact seal_holds.qs q h
  · exact cb_holds.qs q h

theorem no_foldMiss : ¬ FoldMiss fenv arena bank := fun ⟨⟨i, hi, hne⟩, _⟩ => hne (by
  have hm : getH arena.qs i ∈ arena.qs := by
    unfold getH
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  exact kept_zero _ hm)

set_option maxRecDepth 100000 in
theorem no_productMiss : ¬ ProductMiss fenv bank := fun ⟨k, hk, j, hj, hm⟩ => by
  rw [runs_eq] at hk
  obtain rfl := List.mem_singleton.1 hk
  have hp : (fenv.w (fenv.w (3 + fenv.w 1 + 0) + 5)).toNat = 1 := by kernel_rfl
  rw [hp] at hj
  obtain rfl : j = 0 := by omega
  exact hm.1 (by kernel_rfl)

/-- **The hiding model accepts on this statement**, and so does the clear run under the bank
(`FlatCHidEnd.accepts` with neither of its two events): the clauses are met together at an evaluation
whose proof is a valid one. -/
theorem worked_ended : Ended fenv arena bank :=
  (accepts worked_opsSound rfl bank worked_opened).resolve_right fun h => h.elim no_foldMiss no_productMiss

#assert_std_axioms wire34 run_d sealEnv_eq worked_receiver worked_run cb_hiding batch_d hbatch_d worked_batch foldEnv_eq worked_fold
  worked_calls worked_opsSound worked_opened no_foldMiss no_productMiss worked_ended

end Dsig.Verifier.WorkedFlatHid
