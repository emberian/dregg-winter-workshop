-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.FlatCHidModel
import Dsig.Verifier.HidEnd

/-! # The compiled flat sequence in the hiding mode, with the trust in Rust named

`FlatC.verifyC` (`fl_verify`) with the hiding ending (flat word `0` is `2`) is what
`dsig-slab` `flat_lean::verify_hiding` runs with `Receivers::Lean`: every coprocessor's receiver over
carried values with its product check, the hiding claim batch, the bank fold. (The verifiers run
`Receivers::Rust`, the same sequence and receivers written in Rust over the same arena, which the
tests hold equal; that equality is tested, not proved.) As `Dsig.Verifier.FlatCEnd` does for the
transparent endings, this module states what Rust supplies in one hypothesis (`OpsSound`) and
concludes what an evaluation that did not fail means.

**The bank.** The prover committed a bank of masks `b` before the first challenge, and the opening
proves one word claim about it: the bank fold's query is zero (`A.fold.Holds b`). From there:

* the fold accepts at `SealCModel`, so every query kept is zero under `b`, or the drawn `λ` is a
  root of the nonzero polynomial with the queries' values as coefficients (`FoldMiss`; at most
  `n - 1` values of `λ`, `SealCModel.fold_binds`);
* each run's product check then accepts, so each product wire is the product of the factors the run
  kept, or that run's drawn `e` is the one value fixed before it was drawn (`ProductMiss`;
  `SealCModel.check_binds`);
* so each run's arena holds at `b` (`HArena.Holds`), the receiver's End theorem applies
  (`Dsig.Verifier.HidEnd`), and the claim batch's.

`accepts`: outside those two events the hiding model (`FlatCHidModel.hmodel`) accepts, every query
it records is zero under the bank, and the claims and the reduced claim Rust hands on are the
model's under the bank. `ClearEnded`, `accepts_clear`: then the clear run (each padded value `v + b(s)`) accepts
as the transparent verifier with the batched ending does, and the reduced claim Rust hands the
opening is that run's.

**The trust.** `FlatC.verify` reads only words for its control flow, so the calls `fl_verify` makes
are the runs `0 .. E.w 2` in order on their records and then the ending
(`FlatCHidModel.verify_hid_state`). `OpsSound` has one clause for each: `RunSound` (`fl_run`,
`fl_seal` of one run), the claims (`fl_claim`), `BatchSound` (`fl_hbatch`), `FoldRun`
(`fl_fold`). Each asks the receiver's own per-call `OpsSound` of the arena that call left, and what
the glue of `flat_lean.rs` adds: the product check reads the factors the receiver multiplied, every
query is kept, a claim is the run's output at its point. No clause mentions the prover's bank: a
clause that reads carried values does so at every bank at which its arena holds.

That the challenges are the transcript's (`FlatFS.FsHolds` of the model's log) is the transcript's
contract, as in the transparent mode. What the opening proves of the bank is the opening's. -/

namespace Dsig.Verifier.FlatCHidEnd

open Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Verifier.FlatFS Dsig.Verifier.FlatCHid Dsig.Verifier.FlatCHidModel
open Dsig.Verifier.HidArena Dsig.Verifier.HidEnd
open Dsig.Verifier.FlatCModel (drawnOf idx pointsOk reducedOf batchRun)

set_option autoImplicit false

variable {F : Type} [LawfulField F]

/-! ## What Rust's evaluation holds, and what each call must do -/

/-- One run as the evaluation left it: the receiver's arena and the product check's, with the
addresses their externs were given, and the challenges the receiver drew. -/
structure RunArena (F : Type) where
  recCx : UInt64
  rcv : HArena F
  sealCx : UInt64
  chk : HArena F
  ch : List F

/-- What Rust's hiding evaluation (`flat_lean::Flat` in the mode `Recorder`) holds at its end:
whether it did not fail, each run, the claims collected (points, carried values), the claim batch's
arena and reduced claim, every bank query kept in order, and the bank fold's arena, whose queries
are the one the opening proves (none when the fold is a public zero). -/
structure HFArena (F : Type) where
  ok : Bool
  run : Nat → RunArena F
  claims : List (List F × BH F)
  batchCx : UInt64
  batch : HArena F
  reduced : Option (List F × F)
  qs : List (BH F)
  foldCx : UInt64
  fold : HArena F

/-- The trust in the receiver of kind `kind` for run `k`. -/
def ReceiverSound (E : HFlatEnv F) (k kind a bb cx : UInt64) (R : HArena F) : Prop :=
  if kind = 0 then WordRowsSound (WordRowsC.instRecv cx) (E.wr k.toNat) (E.Ph k.toNat) R
  else if kind = 1 then IntMulSound (IntMulC.instHd cx) (E.im k.toNat) (E.Ph k.toNat) R
  else if kind = 2 then ArxSound (ArxC.instHd cx) (E.ax k.toNat) (E.Ph k.toNat) R
  else if kind = 3 then WiringSound (WiringC.instRecv cx) (E.wi k.toNat) (E.Ph k.toNat) R a bb
  else False

/-- **`fl_run` and `fl_seal` of run `k`**, its record at word `o` (`kind, a, b, base, sends,
prods`).

* `ok`: neither evaluation failed (`Flat::run`, `Flat::seal`).
* `receiver`: the receiver's operations met their clauses.
* `ch`: the draws kept are the receiver's (`arena.point()`).
* `check`: the product check's operations met theirs, on the run's words, messages and factors.
* `clear`: the check multiplies carried values by public ones only.
* `factors`: what the check reads is what the receiver multiplied, in order: factor `i` of product
  `j` (`Recorder::factor`), its wire the proof's `j`-th product padded by slot
  `base + sends + 3 j` (`Recorder::product_wire`).
* `slots`: the run's slots are bank slots (the caller's layout).
* `kept`: the queries of both are kept. -/
structure RunSound (E : HFlatEnv F) (A : HFArena F) (o k : UInt64) : Prop where
  ok : (A.run k.toNat).rcv.ok = true ∧ (A.run k.toNat).chk.ok = true
  receiver : ReceiverSound E k (E.w o) (E.w (o + 1)) (E.w (o + 2)) (A.run k.toNat).recCx (A.run k.toNat).rcv
  ch : ∀ b, (A.run k.toNat).rcv.Holds b →
    (A.run k.toNat).ch = (hrunOf E b k (E.w o) (E.w (o + 1)) (E.w (o + 2))).ch
  check : ∀ b, (A.run k.toNat).chk.Holds b → SealCEnd.CheckSound (SealC.instHd (A.run k.toNat).sealCx)
    (sealEnvAt E b k.toNat (E.w (o + 3)) (E.w (o + 4)) (E.w (o + 5))) ((A.run k.toNat).chk.at b)
  clear : (A.run k.toNat).chk.prods = []
  factors : (A.run k.toNat).rcv.prods = (List.range (E.w (o + 5)).toNat).map fun j =>
    ((E.se k.toNat).fac j 0, (E.se k.toNat).fac j 1,
      BH.pad (((E.se k.toNat).msg 0).getD j zero) ((E.w (o + 3)).toNat + (E.w (o + 4)).toNat + 3 * j))
  slots : (E.w (o + 3)).toNat + (E.w (o + 4)).toNat + 3 * (E.w (o + 5)).toNat + 2 < 2 ^ 64
  kept : ∀ q, q ∈ (A.run k.toNat).rcv.qs ∨ q ∈ (A.run k.toNat).chk.qs → q ∈ A.qs

/-- The claims `fl_claim` appends for run `k`, its record at `o`: outputs of the run's scratch list
at their points (`FlatCHidModel.hclaimAt`). -/
def claimsOf (E : HFlatEnv F) (A : HFArena F) (o k : UInt64) : List (List F × BH F) :=
  (idx 0 (E.w (o + 7 + E.w (o + 6)))).map
    (hclaimAt E ((A.run k.toNat).rcv.scr.map (A.run k.toNat).rcv.carry) (A.run k.toNat).ch
      (o + 7 + E.w (o + 6) + 1))

/-- **`fl_hbatch`** on every claim collected: their points have the view's length, the claim batch's
operations met their clauses and it multiplied no two carried values (`Padded::mul` refuses), its
query is kept, and the reduced claim is the challenges after the first with the scratch list's last
value. -/
structure BatchSound (E : HFlatEnv F) (A : HFArena F) : Prop where
  points : A.claims.all (fun c => c.1.length == (E.cbw 1).toNat) = true
  ok : A.batch.ok = true
  batch : ClaimBatchSound (ClaimBatchC.instRecv A.batchCx) (E.cbEnv (A.claims.flatMap (·.1))) E.cbPh A.batch
    (UInt64.ofNat A.claims.length) (A.claims.map (·.2)) (UInt64.ofNat A.claims.length)
  clear : A.batch.prods = []
  kept : ∀ q, q ∈ A.batch.qs → q ∈ A.qs
  nonempty : A.batch.scr ≠ []
  reduced : ∀ b, A.batch.Holds b →
    A.reduced = some ((drawnOf E.cbch (hbatchRun E b A.claims).st.d).drop 1,
      (A.batch.at b).val (A.batch.scr.getD (A.batch.scr.length - 1) 0))

/-- **`fl_fold`** on every query kept. -/
structure FoldRun (E : HFlatEnv F) (A : HFArena F) : Prop where
  ok : A.fold.ok = true
  fold : ∀ b, A.fold.Holds b →
    SealCEnd.FoldSound (SealC.instHd A.foldCx) (foldEnv E b A.qs) (A.fold.at b)
  count : A.qs.length < 2 ^ 64

/-- The calls of an evaluation that did not fail, each met. `words`: the flat words are ones the
sequence runs (`fl_words_ok`) with the hiding ending (`Ending::Hiding`). -/
structure Calls (E : HFlatEnv F) (A : HFArena F) : Prop where
  words : (∀ b, FlatC.wordsOk (HTk E b) = true) ∧ E.w 0 = 2
  runs : ∀ k, k ∈ idx 0 (E.w 2) → RunSound E A (E.w (3 + E.w 1 + k)) k
  claims : A.claims = (idx 0 (E.w 2)).flatMap fun k => claimsOf E A (E.w (3 + E.w 1 + k)) k
  batch : BatchSound E A
  fold : FoldRun E A

/-- **The trust in Rust's operations, for one hiding evaluation of `fl_verify`** (`cx` its address):
`fl_word` reads the words `E.w`, and if the evaluation did not fail, every call met its clause. -/
structure OpsSound (cx : UInt64) (E : HFlatEnv F) (A : HFArena F) : Prop where
  word : ∀ i, FlatC.cWord cx i = E.w i
  calls : A.ok = true → Calls E A

/-! ## The two events of the drawn challenges -/

/-- Some query kept is not zero under the bank, and `λ` is a root of the polynomial whose
coefficients are the queries' values, fixed before `λ` was drawn. -/
def FoldMiss (E : HFlatEnv F) (A : HFArena F) (b : Nat → F) : Prop :=
  (∃ i < A.qs.length, (getH A.qs i).eval b ≠ zero) ∧
    SealCModel.psum (fun i => (getH A.qs i).eval b) E.lam A.qs.length = zero

/-- Product `j` of run `k` (its record at `o`): the wire is not the product of its factors under the
bank, and the run's `e` is the one value the committed bank and the messages before it fix. -/
def ProductMissAt (E : HFlatEnv F) (b : Nat → F) (o k : UInt64) (j : Nat) : Prop :=
  let se := E.se k.toNat
  let s := (E.w (o + 3)).toNat + (E.w (o + 4)).toNat + 3 * j
  let W := add ((se.msg 0).getD j zero) (b s)
  let p := (se.fac j 0).eval b
  let q := (se.fac j 1).eval b
  W ≠ mul p q ∧
    se.e = mul (sub (mul q (b (s + 1))) (add ((se.msg 1).getD j zero) (b (s + 2))))
      (LawfulField.inv (sub W (mul p q)))

/-- Some product of some run is missed by its check. -/
def ProductMiss (E : HFlatEnv F) (b : Nat → F) : Prop :=
  ∃ k ∈ idx 0 (E.w 2), ∃ j < (E.w (E.w (3 + E.w 1 + k) + 5)).toNat, ProductMissAt E b (E.w (3 + E.w 1 + k)) k j

/-! ## One run -/

section run

variable {E : HFlatEnv F} {A : HFArena F}

/-- The receiver's End theorem, whichever its kind. -/
theorem receiver_end {k kind a bb cx : UInt64} {R : HArena F} (hs : ReceiverSound E k kind a bb cx R)
    (hok : R.ok = true) (b : Nat → F) (hb : R.Holds b) :
    Ends R b (hrunOf E b k kind a bb).ok (hrunOf E b k kind a bb).qs (hrunOf E b k kind a bb).s := by
  unfold ReceiverSound at hs
  by_cases h0 : kind = 0
  · simp only [h0, ↓reduceIte] at hs
    simp only [hrunOf, h0, ↓reduceIte]
    exact wordRows_end hs hok E.lim b hb
  by_cases h1 : kind = 1
  · simp only [h1, ↓reduceIte] at hs
    simp only [hrunOf, h1, ↓reduceIte]
    exact intMul_end hs hok E.lim b hb
  by_cases h2 : kind = 2
  · simp only [h2, ↓reduceIte] at hs
    simp only [hrunOf, h2, ↓reduceIte]
    exact arx_end hs hok E.lim b hb
  by_cases h3 : kind = 3
  · simp only [h3, ↓reduceIte] at hs
    simp only [hrunOf, h3, ↓reduceIte]
    exact wiring_end hs hok E.lim b hb
  · simp only [h0, h1, h2, h3, ↓reduceIte] at hs

/-- The product check of a run accepts at `SealCModel` under a bank at which every query kept is
zero. -/
theorem check_ok {o k : UInt64} (hr : RunSound E A o k) (b : Nat → F) (hq : ∀ q, q ∈ A.qs → q.eval b = zero) :
    (SealC.check (SealCModel.Model (sealEnvAt E b k.toNat (E.w (o + 3)) (E.w (o + 4)) (E.w (o + 5))))
      (⟨[], true⟩ : SealCModel.Tok (sealEnvAt E b k.toNat (E.w (o + 3)) (E.w (o + 4)) (E.w (o + 5))))).ok = true := by
  have hh : (A.run k.toNat).chk.Holds b :=
    ⟨fun p hp => (by rw [hr.clear] at hp; cases hp), fun q hqm => hq q (hr.kept q (Or.inr hqm))⟩
  exact SealCEnd.check_accepts _ _ _ (hr.check b hh) hr.ok.2

/-- **A run's arena holds** at a bank at which every query kept is zero, unless a product is missed
by its check. -/
theorem run_holds {o k : UInt64} (hr : RunSound E A o k) (b : Nat → F) (hq : ∀ q, q ∈ A.qs → q.eval b = zero)
    (hm : ∀ j < (E.w (o + 5)).toNat, ¬ ProductMissAt E b o k j) : (A.run k.toNat).rcv.Holds b := by
  refine ⟨fun p hp => ?_, fun q hqm => hq q (hr.kept q (Or.inl hqm))⟩
  rw [hr.factors, List.mem_map] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  have hj' := List.mem_range.1 hj
  have w0 : sealWords (E.w (o + 3)) (E.w (o + 4)) (E.w (o + 5)) 0 = E.w (o + 3) := rfl
  have w1 : sealWords (E.w (o + 3)) (E.w (o + 4)) (E.w (o + 5)) 1 = E.w (o + 4) := rfl
  have w2 : sealWords (E.w (o + 3)) (E.w (o + 4)) (E.w (o + 5)) 2 = E.w (o + 5) := rfl
  have hc := SealCModel.check_binds (sealEnvAt E b k.toNat (E.w (o + 3)) (E.w (o + 4)) (E.w (o + 5)))
    (show SealCModel.WordsOk _ by
      unfold SealCModel.WordsOk sealEnvAt; simp only [w0, w1, w2]; exact hr.slots)
    (check_ok hr b hq) j (by unfold sealEnvAt; simp only [w2]; exact hj')
  have hc' : add (((E.se k.toNat).msg 0).getD j zero) (b ((E.w (o + 3)).toNat + (E.w (o + 4)).toNat + 3 * j)) =
      mul (((E.se k.toNat).fac j 0).eval b) (((E.se k.toNat).fac j 1).eval b) := by
    rcases hc with hc | hc
    · exact hc
    · exact Classical.byContradiction fun hne => hm j hj' ⟨hne, hc⟩
  exact hc'

/-- **One run at the hiding model**: its receiver and its product check accept with every query zero
under the bank, and its scratch list and draws are Rust's. -/
theorem run_end {o k : UInt64} (hr : RunSound E A o k) (b : Nat → F) (hq : ∀ q, q ∈ A.qs → q.eval b = zero)
    (hm : ∀ j < (E.w (o + 5)).toNat, ¬ ProductMissAt E b o k j) :
    ((hrunRes E b o k).out.ok && (hrunRes E b o k).chk.st.ok) = true ∧
      qsOk b ((hrunRes E b o k).out.qs ++ (hrunRes E b o k).chk.st.qs) = true ∧
      (hrunRes E b o k).claims.map (evalC b) = (claimsOf E A o k).map (evalC b) := by
  have hh := run_holds hr b hq hm
  obtain ⟨h1, h2⟩ := receiver_end hr.receiver hr.ok.1 b hh
  have h3 := hr.ch b hh
  have hse := se_check E b k.toNat (E.w (o + 3)) (E.w (o + 4)) (E.w (o + 5)) (⟨HSt.init, []⟩ : Sh (HSt F) F)
  have h4 : ((sealOf E k.toNat (E.w (o + 3)) (E.w (o + 4)) (E.w (o + 5))).st.ok &&
      qsOk b (sealOf E k.toNat (E.w (o + 3)) (E.w (o + 4)) (E.w (o + 5))).st.qs) = true :=
    (congrArg SealCModel.St.ok hse).trans (check_ok hr b hq)
  rw [Bool.and_eq_true] at h1 h4
  refine ⟨?_, ?_, ?_⟩
  · rw [Bool.and_eq_true]; exact ⟨h1.1, h4.1⟩
  · rw [qsOk_app, Bool.and_eq_true]; exact ⟨h1.2, h4.2⟩
  · show ((idx 0 (E.w (o + 7 + E.w (o + 6)))).map (hclaimAt E _ _ (o + 7 + E.w (o + 6) + 1))).map (evalC b) = _
    unfold claimsOf
    rw [List.map_map, List.map_map, h3]
    apply List.map_congr_left
    intro j _
    have hl := congrArg List.length h2
    simp only [List.length_map] at hl
    simp only [Function.comp, evalC, hclaimAt, hclaimOf, eval_getH, h2, List.length_map, hl]

end run

/-! ## The ending -/

section ending

variable (E : HFlatEnv F) (b : Nat → F)

/-- Two claim lists with the same points and the same values under the bank give the claim batch the
same clear state. -/
theorem batch_congr (cs cs' : List (List F × BH F)) (h : cs.map (evalC b) = cs'.map (evalC b)) :
    toCb b (hbatchRun E b cs) = toCb b (hbatchRun E b cs') := by
  have pts : ∀ l : List (List F × BH F), l.flatMap (·.1) = (l.map (evalC b)).flatMap (·.1) := by
    intro l; induction l with
    | nil => rfl
    | cons c l ih => simp only [List.map_cons, List.flatMap_cons, ih]; rfl
  have vals : ∀ l : List (List F × BH F), (l.map (·.2)).map (BH.eval b) = (l.map (evalC b)).map (·.2) := by
    intro l; simp only [List.map_map]; rfl
  have hl : cs.length = cs'.length := by simpa using congrArg List.length h
  have key : ∀ (p p' : List F) (v v' : List F) (n n' : Nat), p = p' → v = v' → n = n' →
      ClaimBatchC.receive (H := ClaimBatchCDyn.Model (cbClear (E.cbEnv p) E.cbPh b))
          (⟨v, 0, true⟩ : ClaimBatchCDyn.St F) (UInt64.ofNat n) false =
        ClaimBatchC.receive (H := ClaimBatchCDyn.Model (cbClear (E.cbEnv p') E.cbPh b))
          (⟨v', 0, true⟩ : ClaimBatchCDyn.St F) (UInt64.ofNat n') false := by
    intro p p' v v' n n' h1 h2 h3; subst h1 h2 h3; rfl
  have e := claimBatch_hid (E.cbEnv (cs.flatMap (·.1))) E.cbPh E.lim b
    (⟨⟨cs.map (·.2), 0, true, [], 0⟩, []⟩ : Sh (HSt F) F) (UInt64.ofNat cs.length) false
  have e' := claimBatch_hid (E.cbEnv (cs'.flatMap (·.1))) E.cbPh E.lim b
    (⟨⟨cs'.map (·.2), 0, true, [], 0⟩, []⟩ : Sh (HSt F) F) (UInt64.ofNat cs'.length) false
  exact e.trans ((key _ _ _ _ _ _ (by rw [pts, pts cs', h]) (by rw [vals, vals, h]) hl).trans e'.symm)

theorem foldFrom_zero (env : SealCModel.Env F) (h : ∀ i, env.q i = zero) (n lam i : UInt64) (l pw : F) :
    SealC.foldFrom (SealCModel.Model env) (T := SealCModel.Tok env) n l i (zero : F) pw = (zero : F) := by
  rw [SealC.foldFrom]
  by_cases hi : i < n
  · simp only [hi, ↓reduceDIte]
    have e : (SealC.Ops.add (H := SealCModel.Model env) (zero : F)
        (SealC.Ops.mul (H := SealCModel.Model env) pw (SealC.Ops.query (T := SealCModel.Tok env) i)) : F) = zero := by
      show add zero (mul pw (env.q i.toNat)) = zero
      rw [h, mul_zero, zero_add]
    rw [e]
    exact foldFrom_zero env h n lam (i + 1) l _
  · simp only [hi, ↓reduceDIte]
termination_by (n - i).toNat
decreasing_by exact SealC.sub_succ_lt hi

/-- **The clear claim batch is the hiding one under the bank.** -/
theorem batch_clear (cs : List (List F × BH F)) :
    (batchRun (E.clear b) (cs.map (evalC b))).st = toCb b (hbatchRun E b cs) := by
  have key : ∀ (p p' : List F) (v v' : List F) (n n' : Nat), p = p' → v = v' → n = n' →
      ClaimBatchC.receive (H := ClaimBatchCDyn.Model (cbClear (E.cbEnv p) E.cbPh b))
          (⟨v, 0, true⟩ : ClaimBatchCDyn.St F) (UInt64.ofNat n) false =
        ClaimBatchC.receive (H := ClaimBatchCDyn.Model (cbClear (E.cbEnv p') E.cbPh b))
          (⟨v', 0, true⟩ : ClaimBatchCDyn.St F) (UInt64.ofNat n') false := by
    intro p p' v v' n n' h1 h2 h3; subst h1 h2 h3; rfl
  have pts : (cs.map (evalC b)).flatMap (·.1) = cs.flatMap (·.1) := by
    induction cs with
    | nil => rfl
    | cons c l ih => simp only [List.map_cons, List.flatMap_cons, ih]; rfl
  have vals : (cs.map (evalC b)).map (·.2) = (cs.map (·.2)).map (BH.eval b) := by
    simp only [List.map_map]; rfl
  have W := FlatFS.claimBatch_st ((E.clear b).cbEnv ((cs.map (evalC b)).flatMap (·.1))) E.lim
    (⟨⟨(cs.map (evalC b)).map (·.2), 0, true⟩, []⟩ : Sh (ClaimBatchCDyn.St F) F)
    (UInt64.ofNat (cs.map (evalC b)).length) false
  have e := claimBatch_hid (E.cbEnv (cs.flatMap (·.1))) E.cbPh E.lim b
    (⟨⟨cs.map (·.2), 0, true, [], 0⟩, []⟩ : Sh (HSt F) F) (UInt64.ofNat cs.length) false
  exact (W.trans (key _ _ _ _ _ _ pts vals (List.length_map ..))).trans e.symm

/-- Rust's last scratch entry is the last of the values its scratch list names. -/
theorem last_eq (R : HArena F) (s : List F) (h : (R.scr.map R.carry).map (BH.eval b) = s) (hne : R.scr ≠ []) :
    (R.at b).val (R.scr.getD (R.scr.length - 1) 0) = s.getD (s.length - 1) zero := by
  subst h
  have hpos : R.scr.length - 1 < R.scr.length := by
    have := List.length_pos_iff.2 hne; omega
  simp only [List.length_map, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hpos,
    Option.map_some, Option.getD_some]
  rfl

/-- The model's fold of queries that are zero under the bank accepts, its own query zero. -/
theorem foldOf_of_zero (qs : List (BH F)) (h : ∀ i, (getH qs i).eval b = zero) :
    ((foldOf E qs).st.ok && qsOk b (foldOf E qs).st.qs) = true := by
  by_cases h0 : (UInt64.ofNat qs.length == 0) = true
  · have : foldOf E qs = (⟨HSt.init, []⟩ : Sh (HSt F) F) := by
      simp only [foldOf, SealC.fold, SealC.Ops.word, ↓reduceIte, h0]
    rw [this]; rfl
  · have hfo : foldOf E qs = hassert
        (⟨{ HSt.init with s := [BH.pub E.lam], d := 1 }, [.draw E.lam]⟩ : Sh (HSt F) F) (foldVal E qs) := by
      simp only [foldOf, SealC.fold, SealC.Ops.word, ↓reduceIte, h0, Bool.false_eq_true]
      rfl
    rw [hfo, assert_ok]
    have hv : (foldVal E qs).eval b = zero := by
      unfold foldVal
      refine (foldFrom_eval E b qs (UInt64.ofNat qs.length) 1 (BH.pub E.lam) (getH qs 0) (BH.pub E.lam)).trans ?_
      rw [h 0]
      exact foldFrom_zero (foldEnv E b qs) h _ 0 _ _ _
    rw [hv]
    simp [HSt.init, qsOk]

end ending

/-! ## The End theorem -/

section accepts

variable {E : HFlatEnv F} {A : HFArena F}

/-- **The fold binds the queries**: when the opening's word claim holds of the bank, every query
kept is zero under it, or `λ` is one of the few values of `FoldMiss`. -/
theorem queries_zero (hc : Calls E A) (b : Nat → F) (hb : A.fold.Holds b) :
    (∀ q, q ∈ A.qs → q.eval b = zero) ∨ FoldMiss E A b := by
  by_cases hall : ∀ i < A.qs.length, (getH A.qs i).eval b = zero
  · refine Or.inl fun q hq => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    have := hall i hi
    simpa only [getH, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] using this
  · refine Or.inr ⟨by simpa using hall, ?_⟩
    have hlt : (UInt64.ofNat A.qs.length).toNat = A.qs.length := by simp [Nat.mod_eq_of_lt hc.fold.count]
    have hw0 : (foldEnv E b A.qs).w 0 = UInt64.ofNat A.qs.length := rfl
    have hne : (foldEnv E b A.qs).w 0 ≠ 0 := by
      rw [hw0]; intro hz
      rw [hz] at hlt
      exact hall fun i hi => absurd hi (by rw [← hlt]; simp)
    have h := (SealCModel.fold_ok (env := foldEnv E b A.qs) hne).1
      (SealCEnd.fold_accepts _ _ _ (hc.fold.fold b hb) hc.fold.ok)
    rw [hw0, hlt] at h
    exact h

/-- **The clear run of an accepted hiding evaluation**, at `E.clear b` (each padded value
`v + b(s)`, the same words and challenges): every run's receiver accepts, the claims Rust collected
are the runs' claims, their points have the claim view's length, the claim batch accepts on them,
and the reduced claim Rust hands the opening is that claim batch's. It is what the transparent
verifier with the batched ending accepts (`FlatCModel.verify_spec`, ending `1`). -/
structure ClearEnded (E : HFlatEnv F) (A : HFArena F) (b : Nat → F) : Prop where
  runs : (FlatCModel.runs (E.clear b)).all (·.out.ok) = true
  claims : A.claims.map (evalC b) = (FlatCModel.runs (E.clear b)).flatMap (·.claims)
  points : pointsOk (E.clear b) (A.claims.map (evalC b)) = true
  batch : (batchRun (E.clear b) (A.claims.map (evalC b))).st.ok = true
  reduced : A.reduced = some (reducedOf ((E.clear b).cbEnv ((A.claims.map (evalC b)).flatMap (·.1)))
    (batchRun (E.clear b) (A.claims.map (evalC b))).st)

/-- **What an evaluation that did not fail ends at**, under the bank `b`: the hiding model accepts,
every query it records and its fold's are zero, the claims and the reduced claim are Rust's, and
the clear run accepts. -/
structure Ended (E : HFlatEnv F) (A : HFArena F) (b : Nat → F) : Prop where
  ok : (FlatC.verify (T := HTk E b) HFlatSt.init).ok = true
  qs : qsOk b (FlatC.verify (T := HTk E b) HFlatSt.init).qs = true
  fin : qsOk b (FlatC.verify (T := HTk E b) HFlatSt.init).fin = true
  claims : A.claims.map (evalC b) = (FlatC.verify (T := HTk E b) HFlatSt.init).claims.map (evalC b)
  reduced : A.reduced = (FlatC.verify (T := HTk E b) HFlatSt.init).reduced.map (evalC b)
  clear : ClearEnded E A b

/-- **If Rust's hiding evaluation did not fail, the hiding model's run accepts.** `hs` is the trust in
Rust's operations; `hb` what the opening proves: the bank fold's one query is zero under the
committed bank `b`. Then the hiding model accepts at `E` with every query zero under the bank, and
what Rust collected and hands the opening is the model's (`Ended`); or a drawn challenge is one of
the few values that the messages before it fix: `λ` (`FoldMiss`) or some run's `e`
(`ProductMiss`). -/
theorem accepts {cx : UInt64} (hs : OpsSound cx E A) (hok : A.ok = true) (b : Nat → F) (hb : A.fold.Holds b) :
    Ended E A b ∨ FoldMiss E A b ∨ ProductMiss E b := by
  have hc := hs.calls hok
  rcases queries_zero hc b hb with hq | hf
  case inr => exact Or.inr (Or.inl hf)
  by_cases hpm : ProductMiss E b
  · exact Or.inr (Or.inr hpm)
  refine Or.inl ?_
  -- the runs
  have hrun : ∀ k, k ∈ idx 0 (E.w 2) → _ := fun k hk =>
    run_end (hc.runs k hk) b hq fun j hj hmm => hpm ⟨k, hk, j, hj, hmm⟩
  obtain ⟨m1, m2, m3⟩ := hmid_spec E b
  have hmok : (hmid E b).ok = true := by
    rw [m2, List.all_eq_true]
    intro rr hrr
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hrr
    exact (hrun k hk).1
  have hmqs : qsOk b (hmid E b).qs = true := by
    rw [m3]
    unfold qsOk
    rw [List.all_eq_true]
    intro q hqm
    obtain ⟨rr, hrr, hqr⟩ := List.mem_flatMap.1 hqm
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hrr
    exact List.all_eq_true.1 (hrun k hk).2.1 q hqr
  have hcl : A.claims.map (evalC b) = (hmid E b).claims.map (evalC b) := by
    have fm : ∀ l : List UInt64, (∀ k, k ∈ l → k ∈ idx 0 (E.w 2)) →
        (l.flatMap fun k => claimsOf E A (E.w (3 + E.w 1 + k)) k).map (evalC b) =
          ((l.map fun k => hrunRes E b (E.w (3 + E.w 1 + k)) k).flatMap (·.claims)).map (evalC b) := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons k l ih =>
        intro hl
        simp only [List.map_cons, List.flatMap_cons, List.map_append]
        rw [ih fun k' hk' => hl k' (List.mem_cons_of_mem _ hk'), (hrun k (hl k List.mem_cons_self)).2.2]
    rw [hc.claims, m1]
    exact fm _ fun _ h => h
  -- the claim batch
  have hbh : A.batch.Holds b :=
    ⟨fun p hp => (by rw [hc.batch.clear] at hp; cases hp), fun q hqm => hq q (hc.batch.kept q hqm)⟩
  obtain ⟨b1, b2⟩ := claimBatch_end hc.batch.batch hc.batch.ok E.lim b hbh
  have hred := hc.batch.reduced b hbh
  have hclear : ClearEnded E A b := by
    have hrl := runs_rel_list E b (idx 0 (E.w 2)) (3 + E.w 1) (by rw [m2] at hmok; exact hmok)
      (by rw [m3] at hmqs; exact hmqs)
    refine ⟨hrl.1, ?_, ?_, ?_, ?_⟩
    · rw [hcl, m1]; exact hrl.2.symm
    · unfold pointsOk; rw [List.all_map]; exact hc.batch.points
    · rw [batch_clear]; exact b1
    · rw [batch_clear, hred, last_eq b A.batch _ b2 hc.batch.nonempty]
      rfl
  have b1' : (toCb b (hbatchRun E b A.claims)).ok = true := b1
  have b2' : (A.batch.scr.map A.batch.carry).map (BH.eval b) = (toCb b (hbatchRun E b A.claims)).s := b2
  have hbd : (hbatchRun E b A.claims).st.d = (toCb b (hbatchRun E b A.claims)).d := rfl
  rw [batch_congr E b _ _ hcl] at b1' b2' hbd
  have hpts : (hmid E b).claims.all (fun c => c.1.length == (E.cbw 1).toNat) = true := by
    have h1 := hc.batch.points
    have e : ∀ l : List (List F × BH F), l.all (fun c => c.1.length == (E.cbw 1).toNat) =
        (l.map (evalC b)).all (fun c => c.1.length == (E.cbw 1).toNat) := by
      intro l; rw [List.all_map]; rfl
    rw [e, ← hcl, ← e]; exact h1
  have b1'' : ((hbatchRun E b (hmid E b).claims).st.ok && qsOk b (hbatchRun E b (hmid E b).claims).st.qs) = true := b1'
  rw [Bool.and_eq_true] at b1''
  -- the state after the claim batch
  have hst : hbatchSt E b (hmid E b) = { (hmid E b) with
      log := (hmid E b).log ++ (hbatchRun E b (hmid E b).claims).log
      ok := (hmid E b).ok && (hbatchRun E b (hmid E b).claims).st.ok
      qs := (hmid E b).qs ++ (hbatchRun E b (hmid E b).claims).st.qs
      reduced := some ((drawnOf E.cbch (hbatchRun E b (hmid E b).claims).st.d).drop 1,
        getH (hbatchRun E b (hmid E b).claims).st.s ((hbatchRun E b (hmid E b).claims).st.s.length - 1)) } := by
    unfold hbatchSt; simp only [hpts, ↓reduceIte]
  have hqall : qsOk b ((hmid E b).qs ++ (hbatchRun E b (hmid E b).claims).st.qs) = true := by
    rw [qsOk_app, hmqs, b1''.2]; rfl
  have hzero : ∀ i, (getH ((hmid E b).qs ++ (hbatchRun E b (hmid E b).claims).st.qs) i).eval b = zero := by
    intro i
    rw [eval_getH]
    generalize (hmid E b).qs ++ (hbatchRun E b (hmid E b).claims).st.qs = l at hqall
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases hi : l[i]? with
    | none => rfl
    | some q =>
      unfold qsOk at hqall
      exact @of_decide_eq_true _ (Classical.propDecidable _)
        (List.all_eq_true.1 hqall q (List.mem_of_getElem? hi))
  have hfold := foldOf_of_zero E b _ hzero
  rw [Bool.and_eq_true] at hfold
  -- the whole
  have hw := hc.words
  obtain ⟨e1, e2, e3⟩ := verify_hid_eq E b (hw.1 b) hw.2
  obtain ⟨t, hsame, hv⟩ := verify_hid_state E b (hw.1 b) hw.2
  obtain ⟨o1, o2⟩ := finish_same_out E b t _ hsame
  rw [← hv] at o1 o2
  refine ⟨?_, ?_, ?_, ?_, ?_, hclear⟩
  · rw [e1]
    simp only [hfinish, FlatC.Ops.align, FlatC.Ops.fold, hst, hmok, b1''.1, hfold.1, Bool.and_self]
  · rw [e2]
    simp only [hfinish, FlatC.Ops.align, FlatC.Ops.fold, hst]
    exact hqall
  · rw [e3]
    simp only [hfinish, FlatC.Ops.align, FlatC.Ops.fold, hst]
    exact hfold.2
  · rw [o1]; exact hcl
  · rw [o2, hred, last_eq b A.batch _ b2' hc.batch.nonempty, hbd]
    simp only [hfinish, FlatC.Ops.align, FlatC.Ops.fold, hst, Option.map_some, evalC, eval_getH]
    simp only [toCb, List.length_map]

/-- **What an accepted hiding evaluation means of the committed values**: `accepts`, its clear half.
Whatever is proved of the transparent batched verifier's accepted runs is proved of this one's. -/
theorem accepts_clear {cx : UInt64} (hs : OpsSound cx E A) (hok : A.ok = true) (b : Nat → F) (hb : A.fold.Holds b) :
    ClearEnded E A b ∨ FoldMiss E A b ∨ ProductMiss E b :=
  (accepts hs hok b hb).imp_left Ended.clear

end accepts

#assert_std_axioms receiver_end check_ok run_holds run_end batch_congr batch_clear last_eq foldFrom_zero foldOf_of_zero queries_zero
  accepts accepts_clear

end Dsig.Verifier.FlatCHidEnd
