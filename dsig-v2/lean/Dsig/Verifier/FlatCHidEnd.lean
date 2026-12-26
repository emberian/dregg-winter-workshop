-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.FlatCHidModel
import Dsig.Verifier.HidEnd
import Dsig.Tooth

/-! # The compiled flat sequence in the hiding mode, with the trust in Rust named

`FlatC.verifyC` (`fl_verify`) with the hiding ending (flat word `0` is `2`) is what
`dsig-slab` `flat_lean::verify_hiding` runs with `Receivers::Lean`: every coprocessor's receiver over
carried values with its product check, the hiding claim batch, the bank fold. (The verifiers run
`Receivers::Rust`, the same sequence and receivers written in Rust over the same arena, which the
tests hold equal; that equality is tested, not proved.) As `Dsig.Verifier.FlatCEnd` does for the
transparent endings, this module states what Rust supplies in one hypothesis (`OpsSound`) and
concludes what an evaluation that did not fail means.

**The bank.** The prover committed a bank of masks `b` before the first challenge, and the opening
proves one word claim about it: the bank fold's query is zero (`Opened A b`). From there:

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
(`FlatCHidModel.verify_hid_state`). The clauses are stated of any operations on words (`Supplied`: the
words read, each receiver's operations, the product check's, the claim batch's); Rust's are
`Supplied.extern`, and `Dsig.Verifier.WorkedFlatHid` meets every clause with operations written in Lean,
at an evaluation that did not fail and at a bank at which everything it kept holds. `OpsSound` has one
clause for each: `RunSound` (`fl_run`,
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

/-- **The operations the calls of one evaluation are made with**, each by the address its call was given: the words
`fl_word` reads, the receivers' (`wr_*`, `im_*`, `ax_*`, `sw_*`), the product check's and the bank fold's (`se_*`), the
claim batch's (`cb_*`). The clauses below are stated of any such operations. Rust's are the bodiless externs
(`Supplied.extern`), of which Lean proves nothing; `Dsig.Verifier.WorkedFlatHid` writes some in Lean and meets every
clause with them, at an evaluation that did not fail. -/
structure Supplied where
  word : UInt64 → UInt64 → UInt64
  wr : UInt64 → WordRowsC.RecvOps UInt64 UInt64
  im : UInt64 → IntMulC.Ops UInt64 UInt64
  ax : UInt64 → ArxC.Ops UInt64 UInt64
  wi : UInt64 → WiringC.RecvOps UInt64 UInt64
  se : UInt64 → SealC.Ops UInt64 UInt64
  cb : UInt64 → ClaimBatchC.RecvOps UInt64 UInt64

/-- Rust's operations: the externs the compiled sequence and its receivers are linked with. -/
def Supplied.extern : Supplied where
  word := FlatC.cWord
  wr cx := WordRowsC.instRecv cx
  im cx := IntMulC.instHd cx
  ax cx := ArxC.instHd cx
  wi cx := WiringC.instRecv cx
  se cx := SealC.instHd cx
  cb cx := ClaimBatchC.instRecv cx

/-- The trust in the receiver of kind `kind` for run `k`. -/
def ReceiverSound (X : Supplied) (E : HFlatEnv F) (k kind a bb cx : UInt64) (R : HArena F) : Prop :=
  if kind = 0 then WordRowsSound (X.wr cx) (E.wr k.toNat) (E.Ph k.toNat) R
  else if kind = 1 then IntMulSound (X.im cx) (E.im k.toNat) (E.Ph k.toNat) R
  else if kind = 2 then ArxSound (X.ax cx) (E.ax k.toNat) (E.Ph k.toNat) R
  else if kind = 3 then WiringSound (X.wi cx) (E.wi k.toNat) (E.Ph k.toNat) R a bb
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
structure RunSound (X : Supplied) (E : HFlatEnv F) (A : HFArena F) (o k : UInt64) : Prop where
  ok : (A.run k.toNat).rcv.ok = true ∧ (A.run k.toNat).chk.ok = true
  receiver : ReceiverSound X E k (E.w o) (E.w (o + 1)) (E.w (o + 2)) (A.run k.toNat).recCx (A.run k.toNat).rcv
  ch : ∀ b, (A.run k.toNat).rcv.Holds b →
    (A.run k.toNat).ch = (hrunOf E b k (E.w o) (E.w (o + 1)) (E.w (o + 2))).ch
  check : ∀ b, (A.run k.toNat).chk.Holds b → SealCEnd.CheckSound (X.se (A.run k.toNat).sealCx)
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
structure BatchSound (X : Supplied) (E : HFlatEnv F) (A : HFArena F) : Prop where
  points : A.claims.all (fun c => c.1.length == (E.cbw 1).toNat) = true
  ok : A.batch.ok = true
  batch : ClaimBatchSound (X.cb A.batchCx) (E.cbEnv (A.claims.flatMap (·.1))) E.cbPh A.batch
    (UInt64.ofNat A.claims.length) (A.claims.map (·.2)) (UInt64.ofNat A.claims.length)
  clear : A.batch.prods = []
  kept : ∀ q, q ∈ A.batch.qs → q ∈ A.qs
  nonempty : A.batch.scr ≠ []
  reduced : ∀ b, A.batch.Holds b →
    A.reduced = some ((drawnOf E.cbch (hbatchRun E b A.claims).st.d).drop 1,
      (A.batch.at b).val (A.batch.scr.getD (A.batch.scr.length - 1) 0))

/-! ### Shape of the final fold

Count the possible recorder calls in the actual `SealC.fold` program. Only a product with two
carried operands needs a product wire. A zero assertion can make at most one bank query. The
fold reads one public scratch entry (the draw) and otherwise reads queries, conservatively
classified here as carried even when a public zero multiplier cancels one. -/

namespace FoldTrace

structure Value where
  carried : Bool
  products : Nat

structure Counts where
  products : Nat
  checks : Nat

abbrev Handle (_ : UInt64) : Type := Value

instance ops (n : UInt64) : SealC.Ops (Handle n) Counts where
  mul x y := ⟨x.carried || y.carried, x.products + y.products + (if x.carried && y.carried then 1 else 0)⟩
  add x y := ⟨x.carried || y.carried, x.products + y.products⟩
  word i := if i = 0 then n else 0
  get _ _ := ⟨false, 0⟩
  draw t := t
  query _ := ⟨true, 0⟩
  assertZero t h := ⟨t.products + h.products, t.checks + 1⟩
  recv t _ _ := t
  factor _ _ := ⟨true, 0⟩
  slot _ := ⟨true, 0⟩

def cost (n : UInt64) : Counts := SealC.fold (Handle n) (⟨0, 0⟩ : Counts)

/-- Every power of the public draw stays public, including when the accumulator is carried. -/
theorem from_cost (n i : UInt64) (x : Handle n) :
    (SealC.foldFrom (Handle n) n ⟨false, 0⟩ i x ⟨false, 0⟩).products = x.products := by
  rw [SealC.foldFrom]
  by_cases h : i < n
  · simp only [h, ↓reduceDIte]
    exact from_cost n (i + 1) _
  · simp only [h, ↓reduceDIte]
termination_by (n - i).toNat
decreasing_by exact SealC.sub_succ_lt h

theorem cost_eq (n : UInt64) : cost n = ⟨0, if n = 0 then 0 else 1⟩ := by
  by_cases hn : n = 0
  · subst n
    rfl
  · simp only [cost, SealC.fold, SealC.Ops.word, ↓reduceIte, beq_eq_false_iff_ne.mpr hn,
      Bool.false_eq_true, hn]
    change Counts.mk (0 + (SealC.foldFrom (Handle n) n ⟨false, 0⟩ 1 ⟨true, 0⟩ ⟨false, 0⟩).products) 1 = _
    rw [from_cost]
    rfl

end FoldTrace

/-- The opening checks the first query only, if present. Coverage of all remaining recorder
obligations is proved separately from the operations of `fl_fold`. -/
def Opened (A : HFArena F) (b : Nat → F) : Prop :=
  ∀ q, A.fold.qs.head? = some q → q.eval b = zero

/-- **`fl_fold`** on every query kept. The Rust recorder must account for each product by a
carried multiplication and each query by a zero assertion in the compiled fold. -/
structure FoldRun (X : Supplied) (E : HFlatEnv F) (A : HFArena F) : Prop where
  ok : A.fold.ok = true
  fold : ∀ b, A.fold.Holds b →
    SealCEnd.FoldSound (X.se A.foldCx) (foldEnv E b A.qs) (A.fold.at b)
  count : A.qs.length < 2 ^ 64
  products : A.fold.prods.length ≤ (FoldTrace.cost (UInt64.ofNat A.qs.length)).products
  queries : A.fold.qs.length ≤ (FoldTrace.cost (UInt64.ofNat A.qs.length)).checks

theorem FoldRun.shape {X : Supplied} {E : HFlatEnv F} {A : HFArena F} (h : FoldRun X E A) :
    A.fold.prods = [] ∧ A.fold.qs = A.fold.qs.head?.toList := by
  have hp := h.products
  have hq := h.queries
  rw [FoldTrace.cost_eq] at hp hq
  have hl : A.fold.qs.length ≤ 1 := Nat.le_trans hq (by dsimp; split <;> decide)
  refine ⟨List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hp), ?_⟩
  generalize A.fold.qs = qs at hl ⊢
  cases qs with
  | nil => rfl
  | cons q qs =>
    cases qs with
    | nil => rfl
    | cons q' qs' => simp at hl

theorem FoldRun.holds {X : Supplied} {E : HFlatEnv F} {A : HFArena F} (h : FoldRun X E A)
    {b : Nat → F} (hb : Opened A b) : A.fold.Holds b := by
  refine ⟨fun p hp => ?_, fun q hq => ?_⟩
  · rw [h.shape.1] at hp
    cases hp
  · rw [h.shape.2] at hq
    exact hb q (by simpa using hq)

/-- Checking only the first value would be insufficient if the recorder could insert
a second query. -/
#tooth extra_fold_query : ∀ (A : HFArena F) (b : Nat → F),
    let R := { A with fold := { A.fold with prods := [], qs := [BH.pub zero, BH.pub one] } }
    Opened R b ∧ ¬ R.fold.Holds b ∧ ∀ X E, ¬ FoldRun X E R := by
  intro A b R
  refine ⟨fun q h => ?_, fun h => ?_, fun X E h => ?_⟩
  · have : BH.pub (zero : F) = q := Option.some.inj h
    subst q
    rfl
  · exact LawfulIntegralDomain.zero_ne_one (h.qs (BH.pub one) (by simp [R])).symm
  · have := congrArg List.length h.shape.2
    simp [R] at this

/-- The flat word table written by `flat_lean::statement` keeps the ending separate from
the offset table, the records, their headers and claim descriptors. Explicitly disallow
aliases caused by malformed pointers or modular wraparound. -/
structure RecordApart (w : UInt64 → UInt64) (o : UInt64) : Prop where
  kind : o ≠ 0
  a : o + 1 ≠ 0
  b : o + 2 ≠ 0
  h : o + 6 ≠ 0
  header : ∀ j ∈ idx 0 (w (o + 6)), o + 7 + j ≠ 0
  count : o + 7 + w (o + 6) ≠ 0
  claims : ∀ j ∈ idx 0 (w (o + 7 + w (o + 6))),
    let q := o + 7 + w (o + 6) + 1 + 7 * j
    q ≠ 0 ∧ q + 1 ≠ 0 ∧ q + 2 ≠ 0 ∧ q + 3 ≠ 0 ∧ q + 4 ≠ 0 ∧ q + 5 ≠ 0 ∧ q + 6 ≠ 0

def EndingApart (w : UInt64 → UInt64) : Prop :=
  ∀ k ∈ idx 0 (w 2), 3 + w 1 + k ≠ 0 ∧ RecordApart w (w (3 + w 1 + k))

/-- The numeric bounds that the vector builder in `flat_lean::statement` supplies suffice.
A nonempty record has seven fixed words, a variable header, a count, and seven words per
claim. Require the table and records to fit, with record starts strictly after word 0. -/
theorem EndingApart.of_bounds (w : UInt64 → UInt64)
    (ht : 3 + (w 1).toNat + (w 2).toNat ≤ 2 ^ 64)
    (hr : ∀ k ∈ idx 0 (w 2), ∀ o, o = w (3 + w 1 + k) →
      0 < o.toNat ∧ o.toNat + 8 + (w (o + 6)).toNat +
        7 * (w (o + 7 + w (o + 6))).toNat ≤ 2 ^ 64) :
    EndingApart w := by
  have lt (i e : UInt64) (h : i ∈ idx 0 e) : i.toNat < e.toNat := by
    rw [FlatCModel.idx_eq] at h
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
    rw [List.mem_range'] at hj
    simp at hj
    have := e.toNat_lt
    rw [UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)]
    omega
  intro k hk
  have hk' := lt _ _ hk
  constructor
  · intro e
    have := congrArg UInt64.toNat e
    simp [UInt64.toNat_add] at this
    omega
  let o := w (3 + w 1 + k)
  obtain ⟨ho, hf⟩ := hr k hk o rfl
  change RecordApart w o
  have ne (i : UInt64) (h : 0 < i.toNat) : i ≠ 0 := fun he => by subst i; simp at h
  refine ⟨ne o ho, ne _ ?_, ne _ ?_, ne _ ?_, ?_, ne _ ?_, ?_⟩
  · simp [UInt64.toNat_add]; omega
  · simp [UInt64.toNat_add]; omega
  · simp [UInt64.toNat_add]; omega
  · intro j hj
    have := lt _ _ hj
    apply ne
    simp [UInt64.toNat_add]; omega
  · simp [UInt64.toNat_add]; omega
  · intro j hj q
    have := lt _ _ hj
    have hq : q.toNat = o.toNat + 8 + (w (o + 6)).toNat + 7 * j.toNat := by
      simp [q, UInt64.toNat_add, UInt64.toNat_mul]
      omega
    refine ⟨ne _ ?_, ne _ ?_, ne _ ?_, ne _ ?_, ne _ ?_, ne _ ?_, ne _ ?_⟩
    all_goals simp [UInt64.toNat_add, hq] <;> omega

#tooth rejects_aliased_record : ∀ (w : UInt64 → UInt64) (k : UInt64), k ∈ idx 0 (w 2) →
    w (3 + w 1 + k) = 0 → ¬ EndingApart w :=
  fun _ k hk bad h => (h k hk).2.kind bad

/-- The calls of an evaluation that did not fail, each met. `words`: the flat words are ones the
sequence runs (`fl_words_ok`) with the hiding ending (`Ending::Hiding`). -/
structure Calls (X : Supplied) (E : HFlatEnv F) (A : HFArena F) : Prop where
  words : (∀ b, FlatC.wordsOk (HTk E b) = true) ∧ E.w 0 = 2
  apart : EndingApart E.w
  runs : ∀ k, k ∈ idx 0 (E.w 2) → RunSound X E A (E.w (3 + E.w 1 + k)) k
  claims : A.claims = (idx 0 (E.w 2)).flatMap fun k => claimsOf E A (E.w (3 + E.w 1 + k)) k
  batch : BatchSound X E A
  fold : FoldRun X E A

/-- **The trust in the operations `X`, for one hiding evaluation of `fl_verify`** (`cx` its address):
`fl_word` reads the words `E.w`, and if the evaluation did not fail, every call met its clause. Of Rust's it is
`OpsSound Supplied.extern cx E A`. -/
structure OpsSound (X : Supplied) (cx : UInt64) (E : HFlatEnv F) (A : HFArena F) : Prop where
  word : ∀ i, X.word cx i = E.w i
  calls : A.ok = true → Calls X E A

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

variable {X : Supplied} {E : HFlatEnv F} {A : HFArena F}

/-- The receiver's End theorem, whichever its kind. -/
theorem receiver_end {k kind a bb cx : UInt64} {R : HArena F} (hs : ReceiverSound X E k kind a bb cx R)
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
theorem check_ok {o k : UInt64} (hr : RunSound X E A o k) (b : Nat → F) (hq : ∀ q, q ∈ A.qs → q.eval b = zero) :
    (SealC.check (SealCModel.Model (sealEnvAt E b k.toNat (E.w (o + 3)) (E.w (o + 4)) (E.w (o + 5))))
      (⟨[], true⟩ : SealCModel.Tok (sealEnvAt E b k.toNat (E.w (o + 3)) (E.w (o + 4)) (E.w (o + 5))))).ok = true := by
  have hh : (A.run k.toNat).chk.Holds b :=
    ⟨fun p hp => (by rw [hr.clear] at hp; cases hp), fun q hqm => hq q (hr.kept q (Or.inr hqm))⟩
  exact SealCEnd.check_accepts _ _ _ (hr.check b hh) hr.ok.2

/-- **A run's arena holds** at a bank at which every query kept is zero, unless a product is missed
by its check. -/
theorem run_holds {o k : UInt64} (hr : RunSound X E A o k) (b : Nat → F) (hq : ∀ q, q ∈ A.qs → q.eval b = zero)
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
theorem run_end {o k : UInt64} (hr : RunSound X E A o k) (b : Nat → F) (hq : ∀ q, q ∈ A.qs → q.eval b = zero)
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

variable {X : Supplied} {E : HFlatEnv F} {A : HFArena F}

/-- **The fold binds the queries**: when the opening's word claim holds of the bank, every query
kept is zero under it, or `λ` is one of the few values of `FoldMiss`. -/
theorem queries_zero (hc : Calls X E A) (b : Nat → F) (hb : Opened A b) :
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
      (SealCEnd.fold_accepts _ _ _ (hc.fold.fold b (hc.fold.holds hb)) hc.fold.ok)
    rw [hw0, hlt] at h
    exact h

/-! ### Moving from ending 2 to ending 1 -/

/-- Unmask every received value and select the transparent batched ending. All words
except the ending and all challenges are unchanged. -/
noncomputable def batched (E : HFlatEnv F) (b : Nat → F) : FlatCModel.FlatEnv F :=
  { E.clear b with w := fun i => if i = 0 then 1 else E.w i }

section transfer

open Dsig.Verifier.FlatCModel (MTk FlatSt)
variable (E : HFlatEnv F) (b : Nat → F)

theorem batched_word {i : UInt64} (h : i ≠ 0) : (batched E b).w i = E.w i :=
  ite_eq_right h

theorem batched_kinds (o n k : UInt64)
    (ha : ∀ j ∈ idx k n, o + j ≠ 0 ∧ E.w (o + j) ≠ 0) :
    FlatC.kindsOk (MTk (batched E b)) o n k = FlatC.kindsOk (HTk E b) o n k := by
  conv => lhs; rw [FlatC.kindsOk]
  conv => rhs; rw [FlatC.kindsOk]
  rw [idx] at ha
  by_cases h : k < n
  · simp only [h, ↓reduceDIte] at ha ⊢
    obtain ⟨ht, hr⟩ := ha k List.mem_cons_self
    change (if (batched E b).w ((batched E b).w (o + k)) ≤ 3 then _ else false) =
      (if E.w (E.w (o + k)) ≤ 3 then _ else false)
    rw [batched_word E b ht, batched_word E b hr,
      batched_kinds o n (k + 1) (fun j hj => ha j (List.mem_cons_of_mem _ hj))]
  · simp only [h, ↓reduceDIte]
termination_by (n - k).toNat
decreasing_by exact FlatC.sub_succ_lt h

theorem batched_words (ha : EndingApart E.w) (hw : FlatC.wordsOk (HTk E b) = true) :
    FlatC.wordsOk (MTk (batched E b)) = true := by
  rw [FlatC.wordsOk, Bool.and_eq_true] at hw ⊢
  refine ⟨rfl, ?_⟩
  change FlatC.kindsOk _ (3 + (batched E b).w 1) ((batched E b).w 2) 0 = true
  rw [batched_word E b (show (1 : UInt64) ≠ 0 by decide),
      batched_word E b (show (2 : UInt64) ≠ 0 by decide),
      batched_kinds E b _ _ _ fun j hj => ⟨(ha j hj).1, (ha j hj).2.kind⟩]
  exact hw.2

/-- The shift of ending changes neither a run's inputs, its log, nor any of the seven
descriptor words that determine each output. -/
theorem batched_record (o k : UInt64) (hr : RecordApart E.w o) :
    FlatCModel.runRes (batched E b) o k = FlatCModel.runRes (E.clear b) o k := by
  have hr0 : ∀ i, (E.clear b).w i = E.w i := fun _ => rfl
  have he : ∀ kind a c, FlatCModel.runOf (batched E b) k kind a c =
      FlatCModel.runOf (E.clear b) k kind a c := fun _ _ _ => rfl
  have hh : ((idx 0 (E.w (o + 6))).map fun j => TOp.absorb (F := F) ((batched E b).w (o + 7 + j))) =
      ((idx 0 (E.w (o + 6))).map fun j => TOp.absorb (F := F) (E.w (o + 7 + j))) :=
    List.map_congr_left fun j hj => congrArg _ (batched_word E b (hr.header j hj))
  simp only [FlatCModel.runRes, hr0, batched_word E b hr.h, batched_word E b hr.kind,
    batched_word E b hr.a, batched_word E b hr.b, batched_word E b hr.count, he, hh]
  congr 1
  apply List.map_congr_left
  intro j hj
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := hr.claims j hj
  simp only [FlatCModel.claimAt, hr0, batched_word E b h0, batched_word E b h1,
    batched_word E b h2, batched_word E b h3, batched_word E b h4, batched_word E b h5,
    batched_word E b h6]

theorem batched_runs (ha : EndingApart E.w) :
    FlatCModel.runs (batched E b) = FlatCModel.runs (E.clear b) := by
  unfold FlatCModel.runs
  rw [batched_word E b (show (1 : UInt64) ≠ 0 by decide),
    batched_word E b (show (2 : UInt64) ≠ 0 by decide)]
  apply List.map_congr_left
  intro k hk
  unfold FlatCModel.runK
  rw [batched_word E b (ha k hk).1]
  exact batched_record E b _ _ (ha k hk).2

/-- The actual transparent verdict and the exact claims passed to the opening. Transcript
consistency (`FlatFS.FsHolds`) is a separate obligation on this verifier's own log. -/
structure Transparent (E : HFlatEnv F) (A : HFArena F) (b : Nat → F) : Prop where
  words : FlatC.wordsOk (MTk (batched E b)) = true
  ending : (batched E b).w 0 = 1
  ok : (FlatC.verify (T := MTk (batched E b)) FlatSt.init).ok = true
  claims : A.claims.map (evalC b) = (FlatC.verify (T := MTk (batched E b)) FlatSt.init).claims
  reduced : A.reduced = (FlatC.verify (T := MTk (batched E b)) FlatSt.init).reduced

/-- Ending 2 at the transparent model really would give a refusal, even on valid words. -/
#tooth unchanged_ending_refused : ∀ X : FlatCModel.FlatEnv F,
    FlatC.wordsOk (MTk X) = true → X.w 0 = 2 →
    (FlatC.verify (T := MTk X) FlatSt.init).ok = false := by
  intro X hw he
  have h := ((FlatCModel.verify_spec X hw).2.2.1 (by simp [he])).2.1
  simpa [he] using h

end transfer

/-- **The clear run of an accepted hiding evaluation**, at `E.clear b` (each padded value
`v + b(s)`, the same words and challenges): every run's receiver accepts, the claims Rust collected
are the runs' claims, their points have the claim view's length, the claim batch accepts on them,
and the reduced claim Rust hands the opening is that claim batch's. -/
structure ClearChecks (E : HFlatEnv F) (A : HFArena F) (b : Nat → F) : Prop where
  runs : (FlatCModel.runs (E.clear b)).all (·.out.ok) = true
  claims : A.claims.map (evalC b) = (FlatCModel.runs (E.clear b)).flatMap (·.claims)
  points : pointsOk (E.clear b) (A.claims.map (evalC b)) = true
  batch : (batchRun (E.clear b) (A.claims.map (evalC b))).st.ok = true
  reduced : A.reduced = some (reducedOf ((E.clear b).cbEnv ((A.claims.map (evalC b)).flatMap (·.1)))
    (batchRun (E.clear b) (A.claims.map (evalC b))).st)


/-- The clear components at ending 2, together with actual verification at ending 1. -/
structure ClearEnded (E : HFlatEnv F) (A : HFArena F) (b : Nat → F) : Prop extends ClearChecks E A b where
  transparent : Transparent E A b

theorem verify_batched {b : Nat → F} (hc : Calls X E A) (c : ClearChecks E A b) : Transparent E A b := by
  have hw := batched_words E b hc.apart (hc.words.1 b)
  have he : (batched E b).w 0 = 1 := rfl
  obtain ⟨_, hcl, _, hbat⟩ := FlatCModel.verify_spec _ hw
  obtain ⟨hok, hred⟩ := hbat he
  rw [batched_runs E b hc.apart, ← c.claims] at hcl hok hred
  have hp : pointsOk (batched E b) (A.claims.map (evalC b)) = true := c.points
  have hb : (batchRun (batched E b) (A.claims.map (evalC b))).st.ok = true := c.batch
  refine ⟨hw, he, ?_, hcl.symm, ?_⟩
  · rw [hok, c.runs, hp, hb]; rfl
  · rw [(hred hp).2]
    exact c.reduced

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
theorem accepts {cx : UInt64} (hs : OpsSound X cx E A) (hok : A.ok = true) (b : Nat → F) (hb : Opened A b) :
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
  have hclear : ClearChecks E A b := by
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨hclear, verify_batched hc hclear⟩⟩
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
The clear verifier runs on `batched E b`, with ending 1. Its verdict and outputs are in
`ClearEnded.transparent`. A theorem about Fiat–Shamir still needs its own log condition. -/
theorem accepts_clear {cx : UInt64} (hs : OpsSound X cx E A) (hok : A.ok = true) (b : Nat → F) (hb : Opened A b) :
    ClearEnded E A b ∨ FoldMiss E A b ∨ ProductMiss E b :=
  (accepts hs hok b hb).imp_left Ended.clear

end accepts

#assert_std_axioms receiver_end check_ok run_holds run_end batch_congr batch_clear last_eq foldFrom_zero foldOf_of_zero queries_zero
  FoldTrace.from_cost FoldTrace.cost_eq FoldRun.shape FoldRun.holds extra_fold_query EndingApart.of_bounds rejects_aliased_record
  batched_word batched_kinds batched_words batched_record batched_runs unchanged_ending_refused
  verify_batched accepts accepts_clear

end Dsig.Verifier.FlatCHidEnd
