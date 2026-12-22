-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.GigacircuitSparseRam
import PanZk.Zkvm.TransparentReplaySound
import PanZk.Zkvm.SemBookWP
import PanZk.Zkvm.SemVmLinks

/-!
# The shard book's regions compute the shard's checks

`gigacircuitSparseRamShardBook` runs an entry, one region a dictionary record and one region an op
record. `shardBook_sound`: every status-`0` record of its entry in the book's semantics (`BookSem`)
has, for the records decoded from the heap at the header's pointers (`shardDict`, `shardOps`),
`shardCheck = true`, so by `shardCheck_sound` the decoded ops run the RAM from the pre values to
the post values; and the hash record at the returned pointer `c` (cells `c`, `c ^ 1`: the settled
root under the book's root mode) is `shardRoot` of the export commitment and `opsDigest` of the
decoded ops, that commitment being `shardCommit` of the decoded dictionary's slots. `shardBook_sound_real` is the same over the sponge relation
`SemVmLinkChecks.trace_sound_real` gives.

No bound on the counts or pointers is assumed. The decoding uses the regions' own 64-bit cell
addresses (`opCell`, `dictCell`), so an address that wraps names the same cell in the theorem and in
the region.

The proof reads each region's equations off its program:

* `run_eqs`: a status-`0` run of any operation list satisfies every operation's equation (`OpEq`)
  on its final values. Field operations say nothing; the dictionary's products are not used here.
* `Spec` and its rules turn those equations into what each step of an `SP` program computes, with
  no counters: `wellBuilt`, decided once a region, says every operation reads earlier values.
* `region_satisfies` gives a region's `SemBookWP.RegionSatisfiesContract`; the contracts are
  `shardEntryC`, `dictRowC` and `opRowC`, composed by `prove_sembook_all_records`.

Section 9 runs the book on a four-op shard under its real hashes to status `0`, checks that run as a
derivation (`checkRun_sound`) and so exhibits an arena the theorem applies to (`demo_runs`).
-/

namespace PanZk.Zkvm.GigacircuitSparseRam

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.FixedPointSemVmVerifier
open PanZk.Zkvm.DagPcdAndMegacircuit (domDrglinkA domDrglinkB domDrglinkAHi)
open PanZk.Zkvm.TransparentReplay (outsSum outsSum_append)
open Dsig.BinField (BinExt320)

set_option autoImplicit false

/-! ## 1. The equations of a status-`0` run -/

/-- A run's heap, sponge relation and call relation, and its final word values. -/
structure RunEnv where
  heap : Heap
  sponge : SpongeRel
  call : SRec → Prop
  w : Nat → BitVec 64

/-- The value ids an operation reads. -/
def readIds : SOp → List Nat
  | .xor a b | .and a b | .or a b | .add a b | .sub a b | .ltu a b | .consRead a b | .hashRead a b => [a, b]
  | .not a | .shift a _ | .isZero a | .neZero a | .bit0 a | .trap a => [a]
  | .mux a b c | .consAlloc a b c => [a, b, c]
  | .hashAlloc c a0 a1 a2 a3 => [c, a0, a1, a2, a3]
  | .call c k a0 a1 cs _ => [c, k, a0, a1] ++ cs
  | .callRow0 c _ a0 a1 cs => [c, a0, a1] ++ cs
  | .hash c ins => c :: ins
  | .hashAl ins _ => ins
  | _ => []

/-- What an operation at value id `n` says of a status-`0` run's final values. Field operations
and the operations the shard book does not use say nothing. -/
def OpEq (E : RunEnv) (n : Nat) : SOp → Prop
  | .const c => E.w n = c
  | .xor a b => E.w n = E.w a ^^^ E.w b
  | .and a b => E.w n = E.w a &&& E.w b
  | .or a b => E.w n = E.w a ||| E.w b
  | .not a => E.w n = ~~~E.w a
  | .add a b => E.w n = E.w a + E.w b
  | .sub a b => E.w n = E.w a - E.w b
  | .shift a op => E.w n = op.eval (E.w a)
  | .ltu a b => E.w n = maskOf (decide ((E.w a).toNat < (E.w b).toNat))
  | .isZero a => E.w n = maskOf (decide (E.w a = 0#64))
  | .neZero a => E.w n = maskOf (decide (E.w a ≠ 0#64))
  | .bit0 a => E.w n = maskOf ((E.w a).getLsbD 0)
  | .mux m t f => E.w n = if (E.w m).getLsbD 0 then E.w t else E.w f
  | .trap c => (E.w c).getLsbD 0 = false
  | .consRead c p =>
      E.w n = (if (E.w c).getLsbD 0 then (E.heap (E.w p)).1 else 0#64) ∧
      E.w (n + 1) = (if (E.w c).getLsbD 0 then (E.heap (E.w p)).2 else 0#64)
  | .hashRead c p => (E.w c).getLsbD 0 = true →
      E.w n = (E.heap (E.w p)).1 ∧ E.w (n + 1) = (E.heap (E.w p)).2 ∧
      E.w (n + 2) = (E.heap (E.w p ^^^ 1#64)).1 ∧ E.w (n + 3) = (E.heap (E.w p ^^^ 1#64)).2
  | .hashAlloc c a0 a1 a2 a3 => (E.w c).getLsbD 0 = true →
      E.heap (E.w n) = (E.w a0, E.w a1) ∧ E.heap (E.w n ^^^ 1#64) = (E.w a2, E.w a3)
  | .consAlloc c f g => (E.w c).getLsbD 0 = true → E.heap (E.w n) = (E.w f, E.w g)
  | .call c k a0 a1 cs _ => (E.w c).getLsbD 0 = true →
      ∃ f fo, E.call ⟨E.w k, E.w a0, E.w a1, f, E.w n, fo, 0#64, cs.map E.w⟩
  | .callRow0 c src a0 a1 cs => (E.w c).getLsbD 0 = true →
      ∃ f fo, E.call ⟨BitVec.ofNat 64 src, E.w a0, E.w a1, f, E.w n, fo, 0#64, cs.map E.w⟩
  | .hash c ins => (E.w c).getLsbD 0 = true →
      E.sponge (ins.map E.w ++ [E.w n, E.w (n + 1), E.w (n + 2), E.w (n + 3)])
  | .hashAl ins nout =>
      ∃ r, r.length = nout ∧ E.sponge (ins.map E.w ++ r) ∧ ∀ i < nout, E.w (n + i) = r.getD i 0#64
  | _ => True

/-- Every operation's equation, the first at value id `n`. -/
def OpEqs (E : RunEnv) : Nat → List SOp → Prop
  | _, [] => True
  | n, op :: ops => OpEq E n op ∧ OpEqs E (n + op.outs) ops

/-- Each operation reads only values made before it. -/
def readsBefore : Nat → List SOp → Bool
  | _, [] => true
  | n, op :: ops => (readIds op).all (· < n) && readsBefore (n + op.outs) ops

theorem opEqs_append (E : RunEnv) (a b : List SOp) : ∀ n, OpEqs E n (a ++ b) ↔
    OpEqs E n a ∧ OpEqs E (n + outsSum a) b := by
  induction a with
  | nil => intro n; simp [OpEqs, outsSum]
  | cons op a ih => intro n; simp [OpEqs, outsSum, ih, Nat.add_assoc, and_assoc]

theorem runs_of_status {es : ESt} (h : es.status = 0#64) (c : BitVec 64) : es.runs c = c.getLsbD 0 := by
  simp [ESt.runs, h]

theorem status_of_runs {es : ESt} {c : BitVec 64} (h : es.runs c = true) : es.status = 0#64 := by
  simp only [ESt.runs, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

section Step

variable (heap : Heap) (sponge : SpongeRel) (call : SRec → Prop)

/-- What one operation leaves behind when the status after it is `0`: the state before it had
status `0` and an allowed log, and it appended `outs` values `V` of which its equation holds. -/
def StepOk (es e1 : ESt) (op : SOp) : Prop :=
  es.status = 0#64 ∧ (∀ q ∈ es.log, EnvLogOk heap sponge call q) ∧
  ∃ V, e1.vals = es.vals ++ V ∧ V.length = op.outs ∧
    ∀ w : Nat → BitVec 64, (∀ i < es.vals.length, w i = es.v i) →
      (∀ k < V.length, w (es.vals.length + k) = V.getD k 0#64) → OpEq ⟨heap, sponge, call, w⟩ es.vals.length op

variable {heap sponge call}

theorem stepOk_pure {es : ESt} {op : SOp} (V : List (BitVec 64)) (hst : es.status = 0#64)
    (hlog : ∀ q ∈ es.log, EnvLogOk heap sponge call q) (hV : V.length = op.outs)
    (h : ∀ w : Nat → BitVec 64, (∀ i < es.vals.length, w i = es.v i) →
      (∀ k < V.length, w (es.vals.length + k) = V.getD k 0#64) → OpEq ⟨heap, sponge, call, w⟩ es.vals.length op) :
    StepOk heap sponge call es (es.pushAll V) op :=
  ⟨hst, hlog, V, rfl, hV, h⟩

theorem map_w_eq {w : Nat → BitVec 64} {es : ESt} {cs : List Nat} (hw : ∀ i < es.vals.length, w i = es.v i)
    (hcs : ∀ i ∈ cs, i < es.vals.length) : cs.map w = cs.map es.v :=
  List.map_congr_left fun i hi => hw i (hcs i hi)

theorem step_ok (op : SOp) (es : ESt) (xs : List BinExt320)
    (hwf : (readIds op).all (· < es.vals.length) = true)
    (hst : (estepX (es, xs) op).1.status = 0#64)
    (hlog : ∀ q ∈ (estepX (es, xs) op).1.log, EnvLogOk heap sponge call q) :
    StepOk heap sponge call es (estepX (es, xs) op).1 op := by
  cases op with
  | const c => exact stepOk_pure [c] hst hlog rfl fun w _ h => h 0 Nat.zero_lt_one
  | xor a b | and a b | or a b | add a b | sub a b | ltu a b =>
    simp only [readIds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine stepOk_pure [_] hst hlog rfl fun w hw h => ?_
    simp only [OpEq, hw _ hwf.1, hw _ hwf.2]
    exact h 0 Nat.zero_lt_one
  | not a | shift a _ | isZero a | neZero a | bit0 a =>
    simp only [readIds, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at hwf
    refine stepOk_pure [_] hst hlog rfl fun w hw h => ?_
    simp only [OpEq, hw _ hwf]
    exact h 0 Nat.zero_lt_one
  | mux m t f =>
    simp only [readIds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine stepOk_pure [_] hst hlog rfl fun w hw h => ?_
    simp only [OpEq, hw _ hwf.1, hw _ hwf.2.1, hw _ hwf.2.2]
    exact h 0 Nat.zero_lt_one
  | mul a b => exact stepOk_pure [_, _] hst hlog rfl fun _ _ _ => trivial
  | trap c =>
    simp only [readIds, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at hwf
    change (trapOp (es.runs (es.v c)) es).status = 0#64 at hst
    change ∀ q ∈ (trapOp (es.runs (es.v c)) es).log, _ at hlog
    change StepOk heap sponge call es (trapOp (es.runs (es.v c)) es) _
    cases hr : es.runs (es.v c) with
    | true => rw [hr] at hst; exact absurd hst (by simp [trapOp])
    | false =>
      rw [hr] at hst hlog
      refine ⟨hst, hlog, [], by simp [trapOp], rfl, fun w hw _ => ?_⟩
      simp only [OpEq, hw _ hwf]
      rw [← runs_of_status hst]; exact hr
  | consRead c p =>
    simp only [readIds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hwf
    change (readOp (es.runs (es.v c)) (es.v p) es).status = 0#64 at hst
    change ∀ q ∈ (readOp (es.runs (es.v c)) (es.v p) es).log, _ at hlog
    change StepOk heap sponge call es (readOp (es.runs (es.v c)) (es.v p) es) _
    cases hr : es.runs (es.v c) with
    | true =>
      rw [hr] at hst hlog
      have hs := status_of_runs hr
      have hq : es.reply = [(heap (es.v p)).1, (heap (es.v p)).2] :=
        (hlog (.read (es.v p), es.reply) (by simp [readOp, ESt.ask, ESt.pushAll])).1
      refine ⟨hs, fun q hq => hlog q (by simp [readOp, ESt.ask, ESt.pushAll, hq]), _, rfl, rfl, fun w hw h => ?_⟩
      have hb := (runs_of_status hs (es.v c)).symm.trans hr
      have h0 := h 0 (by simp); have h1 := h 1 (by simp)
      simp only [hq] at h0 h1
      simp only [OpEq, hw _ hwf.1, hw _ hwf.2, hb, ite_true]
      exact ⟨h0, h1⟩
    | false =>
      rw [hr] at hst hlog
      refine ⟨hst, hlog, [0#64, 0#64], rfl, rfl, fun w hw h => ?_⟩
      have hb := (runs_of_status (es := es) hst (es.v c)).symm.trans hr
      simp only [OpEq, hw _ hwf.1, hb]
      exact ⟨h 0 (by simp), h 1 (by simp)⟩
  | hashRead c p =>
    simp only [readIds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hwf
    change (hashReadOp (es.runs (es.v c)) (es.v p) es).status = 0#64 at hst
    change ∀ q ∈ (hashReadOp (es.runs (es.v c)) (es.v p) es).log, _ at hlog
    change StepOk heap sponge call es (hashReadOp (es.runs (es.v c)) (es.v p) es) _
    cases hr : es.runs (es.v c) with
    | true =>
      rw [hr] at hst hlog
      have hs := status_of_runs hr
      have h1 : es.reply = [(heap (es.v p)).1, (heap (es.v p)).2] :=
        (hlog (.read (es.v p), es.reply) (by simp [hashReadOp, ESt.ask, ESt.pushAll])).1
      have h2 : (es.ask (.read (es.v p))).reply = [(heap (es.v p ^^^ 1#64)).1, (heap (es.v p ^^^ 1#64)).2] :=
        (hlog (.read (es.v p ^^^ 1#64), (es.ask (.read (es.v p))).reply)
          (by simp [hashReadOp, ESt.ask, ESt.pushAll])).1
      refine ⟨hs, fun q hq => hlog q (by simp [hashReadOp, ESt.ask, ESt.pushAll, hq]), _, rfl, rfl,
        fun w hw h _ => ?_⟩
      have g0 := h 0 (by simp); have g1 := h 1 (by simp); have g2 := h 2 (by simp); have g3 := h 3 (by simp)
      simp only [h1, h2] at g0 g1 g2 g3
      simp only [hw _ hwf.2]
      exact ⟨g0, g1, g2, g3⟩
    | false =>
      rw [hr] at hst hlog
      refine ⟨hst, hlog, [0#64, 0#64, 0#64, 0#64], rfl, rfl, fun w hw h hb => ?_⟩
      have := (runs_of_status (es := es) hst (es.v c)).symm.trans hr
      simp only [hw _ hwf.1, this] at hb
      exact absurd hb (by decide)
  | consAlloc c f g =>
    simp only [readIds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hwf
    change (allocOp (es.runs (es.v c)) [(es.v f, es.v g)] es).status = 0#64 at hst
    change ∀ q ∈ (allocOp (es.runs (es.v c)) [(es.v f, es.v g)] es).log, _ at hlog
    change StepOk heap sponge call es (allocOp (es.runs (es.v c)) [(es.v f, es.v g)] es) _
    cases hr : es.runs (es.v c) with
    | true =>
      rw [hr] at hst hlog
      obtain ⟨p, hp, hc⟩ := (hlog (.alloc [(es.v f, es.v g)], es.reply)
        (by simp [allocOp, ESt.ask, ESt.push, ESt.pushAll])).1
      refine ⟨status_of_runs hr, fun q hq => hlog q (by simp [allocOp, ESt.ask, ESt.push, ESt.pushAll, hq]), [_], rfl, rfl,
        fun w hw h _ => ?_⟩
      have h0 := h 0 Nat.zero_lt_one
      rw [hp] at h0
      have h0' : w es.vals.length = p := h0
      simp only [hw _ hwf.2.1, hw _ hwf.2.2, h0']
      have c0 := hc 0 _ rfl
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.xor_zero] at c0
    | false =>
      rw [hr] at hst hlog
      refine ⟨hst, hlog, [0#64], rfl, rfl, fun w hw h hb => ?_⟩
      have := (runs_of_status (es := es) hst (es.v c)).symm.trans hr
      simp only [hw _ hwf.1, this] at hb
      exact absurd hb (by decide)
  | hashAlloc c a0 a1 a2 a3 =>
    simp only [readIds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hwf
    change (allocOp (es.runs (es.v c)) [(es.v a0, es.v a1), (es.v a2, es.v a3)] es).status = 0#64 at hst
    change ∀ q ∈ (allocOp (es.runs (es.v c)) [(es.v a0, es.v a1), (es.v a2, es.v a3)] es).log, _ at hlog
    change StepOk heap sponge call es (allocOp (es.runs (es.v c)) [(es.v a0, es.v a1), (es.v a2, es.v a3)] es) _
    cases hr : es.runs (es.v c) with
    | true =>
      rw [hr] at hst hlog
      obtain ⟨p, hp, hc⟩ := (hlog (.alloc [(es.v a0, es.v a1), (es.v a2, es.v a3)], es.reply)
        (by simp [allocOp, ESt.ask, ESt.push, ESt.pushAll])).1
      refine ⟨status_of_runs hr, fun q hq => hlog q (by simp [allocOp, ESt.ask, ESt.push, ESt.pushAll, hq]), [_], rfl, rfl,
        fun w hw h _ => ?_⟩
      have h0 := h 0 Nat.zero_lt_one
      rw [hp] at h0
      have h0' : w es.vals.length = p := h0
      simp only [hw _ hwf.2.1, hw _ hwf.2.2.1, hw _ hwf.2.2.2.1, hw _ hwf.2.2.2.2, h0']
      have c0 := hc 0 _ rfl
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.xor_zero] at c0
      exact ⟨c0, hc 1 _ rfl⟩
    | false =>
      rw [hr] at hst hlog
      refine ⟨hst, hlog, [0#64], rfl, rfl, fun w hw h hb => ?_⟩
      have := (runs_of_status (es := es) hst (es.v c)).symm.trans hr
      simp only [hw _ hwf.1, this] at hb
      exact absurd hb (by decide)
  | call c k a0 a1 cs adj =>
    simp only [readIds, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true] at hwf
    change (callOp (es.runs (es.v c)) (es.v k) (es.v a0) (es.v a1) (cs.map es.v) es).status = 0#64 at hst
    change ∀ q ∈ (callOp (es.runs (es.v c)) (es.v k) (es.v a0) (es.v a1) (cs.map es.v) es).log, _ at hlog
    change StepOk heap sponge call es (callOp (es.runs (es.v c)) (es.v k) (es.v a0) (es.v a1) (cs.map es.v) es) _
    cases hr : es.runs (es.v c) with
    | true =>
      rw [hr] at hst hlog
      have hc := (hlog (.call (es.v k) (es.v a0) (es.v a1) es.fuel (cs.map es.v), es.reply)
        (by simp [callOp, ESt.ask, ESt.push, ESt.pushAll])).2 _ rfl
      have h2 : es.reply.getD 2 0#64 = 0#64 := hst
      refine ⟨status_of_runs hr, fun q hq => hlog q (by simp [callOp, ESt.ask, ESt.push, ESt.pushAll, hq]), [_], rfl, rfl,
        fun w hw h _ => ⟨es.fuel, es.reply.getD 1 0#64, ?_⟩⟩
      have h0 : w es.vals.length = es.reply.getD 0 0#64 := h 0 Nat.zero_lt_one
      simp only [hw _ hwf.1.2.1, hw _ hwf.1.2.2.1, hw _ hwf.1.2.2.2, h0, map_w_eq hw hwf.2]
      rw [h2] at hc
      exact hc
    | false =>
      rw [hr] at hst hlog
      refine ⟨hst, hlog, [0#64], rfl, rfl, fun w hw h hb => ?_⟩
      have := (runs_of_status (es := es) hst (es.v c)).symm.trans hr
      simp only [hw _ hwf.1.1, this] at hb
      exact absurd hb (by decide)
  | hashAl ins nout =>
    simp only [readIds, List.all_eq_true, decide_eq_true_eq] at hwf
    have hq := (hlog (.hash (ins.map es.v) nout, es.reply)
      (by simp [estepX, estep, hashAlOp, ESt.ask, ESt.pushAll])).1
    refine ⟨hst, fun q hq => hlog q (by simp [estepX, estep, hashAlOp, ESt.ask, ESt.pushAll, hq]), _, rfl, by simp [SOp.outs],
      fun w hw h => ⟨es.reply, hq.1, ?_, fun i hi => ?_⟩⟩
    · rw [map_w_eq hw hwf]; exact hq.2
    · refine (h i (by simpa using hi)).trans ?_
      simp [List.getD_eq_getElem?_getD, hi]
  | hash c ins =>
    simp only [readIds, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hwf
    change (hashOp (es.runs (es.v c)) (ins.map es.v) es).status = 0#64 at hst
    change ∀ q ∈ (hashOp (es.runs (es.v c)) (ins.map es.v) es).log, _ at hlog
    change StepOk heap sponge call es (hashOp (es.runs (es.v c)) (ins.map es.v) es) _
    cases hr : es.runs (es.v c) with
    | true =>
      rw [hr] at hst hlog
      have hq := (hlog (.hash (ins.map es.v) 4, es.reply) (by simp [hashOp, ESt.ask, ESt.pushAll])).1
      refine ⟨status_of_runs hr, fun q hq => hlog q (by simp [hashOp, ESt.ask, ESt.pushAll, hq]), _, rfl, rfl,
        fun w hw h _ => ?_⟩
      have h0 := h 0 (by simp); have h1 := h 1 (by simp); have h2 := h 2 (by simp); have h3 := h 3 (by simp)
      simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3
      show sponge (ins.map w ++ [w es.vals.length, w (es.vals.length + 1), w (es.vals.length + 2), w (es.vals.length + 3)])
      rw [h0, h1, h2, h3, map_w_eq hw hwf.2, ← reply_eq_four hq.1]
      exact hq.2
    | false =>
      rw [hr] at hst hlog
      refine ⟨hst, hlog, [0#64, 0#64, 0#64, 0#64], rfl, rfl, fun w hw h hb => ?_⟩
      have := (runs_of_status (es := es) hst (es.v c)).symm.trans hr
      simp only [hw _ hwf.1, this] at hb
      exact absurd hb (by decide)
  | callRow0 c src a0 a1 cs =>
    simp only [readIds, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true] at hwf
    change (callOp (es.runs (es.v c)) (BitVec.ofNat 64 src) (es.v a0) (es.v a1) (cs.map es.v) es).status = 0#64 at hst
    change ∀ q ∈ (callOp (es.runs (es.v c)) (BitVec.ofNat 64 src) (es.v a0) (es.v a1) (cs.map es.v) es).log, _ at hlog
    change StepOk heap sponge call es (callOp (es.runs (es.v c)) (BitVec.ofNat 64 src) (es.v a0) (es.v a1) (cs.map es.v) es) _
    cases hr : es.runs (es.v c) with
    | true =>
      rw [hr] at hst hlog
      have hc := (hlog (.call (BitVec.ofNat 64 src) (es.v a0) (es.v a1) es.fuel (cs.map es.v), es.reply)
        (by simp [callOp, ESt.ask, ESt.push, ESt.pushAll])).2 _ rfl
      have h2 : es.reply.getD 2 0#64 = 0#64 := hst
      refine ⟨status_of_runs hr, fun q hq => hlog q (by simp [callOp, ESt.ask, ESt.push, ESt.pushAll, hq]), [_], rfl, rfl,
        fun w hw h _ => ⟨es.fuel, es.reply.getD 1 0#64, ?_⟩⟩
      have h0 : w es.vals.length = es.reply.getD 0 0#64 := h 0 Nat.zero_lt_one
      simp only [hw _ hwf.1.2.1, hw _ hwf.1.2.2, h0, map_w_eq hw hwf.2]
      rw [h2] at hc
      exact hc
    | false =>
      rw [hr] at hst hlog
      refine ⟨hst, hlog, [0#64], rfl, rfl, fun w hw h hb => ?_⟩
      have := (runs_of_status (es := es) hst (es.v c)).symm.trans hr
      simp only [hw _ hwf.1.1, this] at hb
      exact absurd hb (by decide)
  | look c src pos a0 a1 cs =>
    change (lookOp (es.runs (es.v c)) (BitVec.ofNat 64 src) (es.v a0) (es.v a1) (cs.map es.v) es).status = 0#64 at hst
    change ∀ q ∈ (lookOp (es.runs (es.v c)) (BitVec.ofNat 64 src) (es.v a0) (es.v a1) (cs.map es.v) es).log, _ at hlog
    change StepOk heap sponge call es (lookOp (es.runs (es.v c)) (BitVec.ofNat 64 src) (es.v a0) (es.v a1) (cs.map es.v) es) _
    cases hr : es.runs (es.v c) with
    | true =>
      rw [hr] at hst hlog
      exact ⟨status_of_runs hr, fun q hq => hlog q (by simp [lookOp, ESt.ask, ESt.pushAll, hq]), _, rfl, rfl,
        fun _ _ _ => trivial⟩
    | false => rw [hr] at hst hlog; exact ⟨hst, hlog, [0#64, 0#64, 0#64, 0#64], rfl, rfl, fun _ _ _ => trivial⟩
  | peek c src pos n =>
    change (peekOp (es.runs (es.v c)) (BitVec.ofNat 64 src) n es).status = 0#64 at hst
    change ∀ q ∈ (peekOp (es.runs (es.v c)) (BitVec.ofNat 64 src) n es).log, _ at hlog
    change StepOk heap sponge call es (peekOp (es.runs (es.v c)) (BitVec.ofNat 64 src) n es) _
    cases hr : es.runs (es.v c) with
    | true =>
      rw [hr] at hst hlog
      exact ⟨status_of_runs hr, fun q hq => hlog q (by simp [peekOp, ESt.ask, ESt.pushAll, hq]), _, rfl, by simp [SOp.outs],
        fun _ _ _ => trivial⟩
    | false => rw [hr] at hst hlog; exact ⟨hst, hlog, _, rfl, by simp [SOp.outs], fun _ _ _ => trivial⟩
  | tread c key tbl pos n =>
    change (treadOp (es.runs (es.v c)) (normTbl n tbl) (es.v key) n es).status = 0#64 at hst
    change ∀ q ∈ (treadOp (es.runs (es.v c)) (normTbl n tbl) (es.v key) n es).log, _ at hlog
    change StepOk heap sponge call es (treadOp (es.runs (es.v c)) (normTbl n tbl) (es.v key) n es) _
    cases hr : es.runs (es.v c) with
    | true =>
      rw [hr] at hst hlog
      exact ⟨status_of_runs hr, fun q hq => hlog q (by simp [treadOp, ESt.ask, ESt.pushAll, hq]), _, rfl, by simp [SOp.outs],
        fun _ _ _ => trivial⟩
    | false => rw [hr] at hst hlog; exact ⟨hst, hlog, _, rfl, by simp [SOp.outs], fun _ _ _ => trivial⟩
  | block c ins =>
    exact ⟨hst, fun q hq => hlog q (by simp [estepX, estep, blockOp, ESt.ask, ESt.pushAll, hq]), _, rfl, by simp [SOp.outs],
      fun _ _ _ => trivial⟩
  | twistRd p cell c a =>
    change (twistRdOp (es.runs (es.v c)) p cell (es.v a) es).status = 0#64 at hst
    change ∀ q ∈ (twistRdOp (es.runs (es.v c)) p cell (es.v a) es).log, _ at hlog
    change StepOk heap sponge call es (twistRdOp (es.runs (es.v c)) p cell (es.v a) es) _
    cases hr : es.runs (es.v c) with
    | true =>
      rw [hr] at hst hlog
      exact ⟨status_of_runs hr, fun q hq => hlog q (by simp [twistRdOp, ESt.ask, ESt.push, ESt.pushAll, hq]), _, rfl,
        by simp [SOp.outs], fun _ _ _ => trivial⟩
    | false => rw [hr] at hst hlog; exact ⟨hst, hlog, _, rfl, by simp [SOp.outs], fun _ _ _ => trivial⟩
  | twistWr cell v =>
    exact ⟨hst, fun q hq => hlog q (by simp [estepX, estep, twistWrOp, ESt.ask, hq]), [], (List.append_nil _).symm, rfl,
      fun _ _ _ => trivial⟩
  | reserve n => exact ⟨hst, hlog, [], (List.append_nil _).symm, rfl, fun _ _ _ => trivial⟩
  | extToWords a => exact stepOk_pure (limbs (xv xs a)) hst hlog (by simp [limbs, SOp.outs]) fun _ _ _ => trivial
  | extLin c ts => exact ⟨hst, hlog, [], (List.append_nil _).symm, rfl, fun _ _ _ => trivial⟩
  | extMul a b => exact ⟨hst, hlog, [], (List.append_nil _).symm, rfl, fun _ _ _ => trivial⟩
  | extFromWords ws => exact ⟨hst, hlog, [], (List.append_nil _).symm, rfl, fun _ _ _ => trivial⟩

/-- **The equations of a run.** Operations that read only earlier values, run to status `0` with an
allowed log, keep the values they start from and satisfy their equations on the final values. -/
theorem run_eqs : ∀ (ops : List SOp) (es : ESt) (xs : List BinExt320),
    readsBefore es.vals.length ops = true →
    (ops.foldl estepX (es, xs)).1.status = 0#64 →
    (∀ q ∈ (ops.foldl estepX (es, xs)).1.log, EnvLogOk heap sponge call q) →
    es.status = 0#64 ∧ (∀ q ∈ es.log, EnvLogOk heap sponge call q) ∧
    es.vals <+: (ops.foldl estepX (es, xs)).1.vals ∧
    OpEqs ⟨heap, sponge, call, (ops.foldl estepX (es, xs)).1.v⟩ es.vals.length ops
  | [], es, _, _, hst, hlog => ⟨hst, hlog, List.prefix_refl _, trivial⟩
  | op :: ops, es, xs, hwf, hst, hlog => by
    rw [readsBefore, Bool.and_eq_true] at hwf
    rw [List.foldl_cons] at hst hlog ⊢
    generalize he : estepX (es, xs) op = p at hst hlog ⊢
    obtain ⟨e1, x1⟩ := p
    -- the number of values an operation adds does not depend on its status
    have hlen : e1.vals.length = es.vals.length + op.outs := by
      have : e1 = (estepX (es, xs) op).1 := by rw [he]
      rw [this]
      cases op <;> simp only [estepX, estep, trapOp, readOp, allocOp, hashReadOp, hashOp, hashAlOp, callOp, lookOp, peekOp,
        treadOp, blockOp, twistRdOp, twistWrOp, SOp.outs] <;> (try split) <;> simp [ESt.push, ESt.pushAll, ESt.ask, limbs]
    obtain ⟨s1, l1, p1, eq1⟩ := run_eqs ops e1 x1 (by rw [hlen]; exact hwf.2) hst hlog
    have he1 : (estepX (es, xs) op).1 = e1 := by rw [he]
    obtain ⟨s0, l0, V, hV, hVl, hop⟩ := step_ok (heap := heap) (sponge := sponge) (call := call) op es xs hwf.1
      (by rw [he1]; exact s1) (by rw [he1]; exact l1)
    rw [he1] at hV
    obtain ⟨T, hT⟩ := p1
    have hv : ∀ i, ((ops.foldl estepX (e1, x1)).1).v i = (es.vals ++ (V ++ T)).getD i 0#64 := fun i => by
      rw [ESt.v, ← hT, hV, List.append_assoc]
    refine ⟨s0, l0, ⟨V ++ T, by rw [← hT, hV, List.append_assoc]⟩, hop _ (fun i hi => ?_) (fun k hk => ?_), ?_⟩
    · rw [hv]; simp only [ESt.v, List.getD_eq_getElem?_getD]; rw [List.getElem?_append_left hi]
    · rw [hv]; simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_append_left hk]
    · rw [← hlen]; exact eq1

end Step

/-! ## 2. Reading the equations off a region's program -/

/-- The operations built so far start at value id `b`, and their equations hold. -/
def Built (E : RunEnv) (b : Nat) (s : PB) : Prop :=
  s.nvals = b + outsSum s.ops.reverse ∧ OpEqs E b s.ops.reverse

/-- **What a program computes.** When the equations of every operation built by the end of `m` hold,
so did those of the operations before it, and `Q` holds of its result. -/
def Spec {α : Type} (E : RunEnv) (m : SP α) (Q : α → Prop) : Prop :=
  ∀ (b : Nat) (s : PB), Built E b (m.run s).2 → Built E b s ∧ Q (m.run s).1

section Rules

variable {E : RunEnv} {α β : Type}

theorem spec_pure {Q : α → Prop} {a : α} (h : Q a) : Spec E (pure a) Q := fun _ _ hb => ⟨hb, h⟩

/-- What the first step gives is a hypothesis of what is asked after the second. -/
theorem spec_bind {m : SP α} {f : α → SP β} {R : α → Prop} {Q : β → Prop} (hm : Spec E m R)
    (hf : ∀ a, Spec E (f a) fun r => R a → Q r) : Spec E (m >>= f) Q := fun b s hb => by
  obtain ⟨h1, h2⟩ := hf (m.run s).1 b (m.run s).2 hb
  obtain ⟨h3, h4⟩ := hm b s h1
  exact ⟨h3, h2 h4⟩

theorem spec_mono {m : SP α} {Q Q' : α → Prop} (h : Spec E m Q) (hQ : ∀ a, Q a → Q' a) : Spec E m Q' :=
  fun b s hb => ⟨(h b s hb).1, hQ _ (h b s hb).2⟩

/-- A program about whose result nothing is asked. -/
abbrev Any (E : RunEnv) (m : SP α) : Prop := Spec E m fun _ => True

theorem any_bind {m : SP α} {f : α → SP β} (hm : Any E m) (hf : ∀ a, Any E (f a)) : Any E (m >>= f) :=
  spec_bind hm fun a => spec_mono (hf a) fun _ _ _ => trivial

theorem spec_emit (op : SOp) : Spec E (SP.emit op) fun n => OpEq E n op := fun b s hb => by
  obtain ⟨h1, h2⟩ := hb
  change s.nvals + op.outs = b + outsSum (op :: s.ops).reverse at h1
  change OpEqs E b (op :: s.ops).reverse at h2
  rw [List.reverse_cons, outsSum_append] at h1
  rw [List.reverse_cons, opEqs_append] at h2
  have hn : s.nvals = b + outsSum s.ops.reverse := by simp only [outsSum] at h1; omega
  exact ⟨⟨hn, h2.1⟩, by show OpEq E s.nvals op; rw [hn]; exact h2.2.1⟩

theorem any_emit (op : SOp) : Any E (SP.emit op) := spec_mono (spec_emit op) fun _ _ => trivial

theorem any_emitE (op : SOp) (ho : op.outs = 0) : Any E (SP.emitE op) := fun b s hb => by
  obtain ⟨h1, h2⟩ := hb
  change s.nvals = b + outsSum (op :: s.ops).reverse at h1
  change OpEqs E b (op :: s.ops).reverse at h2
  rw [List.reverse_cons, outsSum_append] at h1
  rw [List.reverse_cons, opEqs_append] at h2
  exact ⟨⟨by simp only [outsSum] at h1; omega, h2.1⟩, trivial⟩

theorem any_mapM (f : α → SP β) (hf : ∀ a, Any E (f a)) : ∀ l : List α, Any E (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact spec_pure trivial
  | a :: l => by
    rw [List.mapM_cons]
    exact any_bind (hf a) fun _ => any_bind (any_mapM f hf l) fun _ => spec_pure trivial

theorem any_foldlM (f : β → α → SP β) (hf : ∀ b a, Any E (f b a)) : ∀ (l : List α) (b : β), Any E (l.foldlM f b)
  | [], b => by rw [List.foldlM_nil]; exact spec_pure trivial
  | a :: l, b => by rw [List.foldlM_cons]; exact any_bind (hf b a) fun _ => any_foldlM f hf l _

end Rules

section Prims

variable {E : RunEnv}

theorem spec_const (c : BitVec 64) : Spec E (SP.const c) fun n => E.w n = c := spec_emit _
theorem spec_xor (a b : Nat) : Spec E (SP.xor a b) fun n => E.w n = E.w a ^^^ E.w b := spec_emit _
theorem spec_and (a b : Nat) : Spec E (SP.and a b) fun n => E.w n = E.w a &&& E.w b := spec_emit _
theorem spec_or (a b : Nat) : Spec E (SP.or a b) fun n => E.w n = E.w a ||| E.w b := spec_emit _
theorem spec_add (a b : Nat) : Spec E (SP.add a b) fun n => E.w n = E.w a + E.w b := spec_emit _
theorem spec_shl (a : Nat) (s : UInt8) :
    Spec E (SP.shl a s) fun n => E.w n = (PanZk.Zkvm.WordCompile.ShiftOp.sll s).eval (E.w a) := spec_emit _
theorem spec_ltu (a b : Nat) : Spec E (SP.ltu a b) fun n => E.w n = maskOf (decide ((E.w a).toNat < (E.w b).toNat)) :=
  spec_emit _
theorem spec_isZero (a : Nat) : Spec E (SP.isZero a) fun n => E.w n = maskOf (decide (E.w a = 0#64)) := spec_emit _
theorem spec_neZero (a : Nat) : Spec E (SP.neZero a) fun n => E.w n = maskOf (decide (E.w a ≠ 0#64)) := spec_emit _
theorem spec_bit0 (a : Nat) : Spec E (SP.bit0 a) fun n => E.w n = maskOf ((E.w a).getLsbD 0) := spec_emit _
theorem spec_mux (m t f : Nat) : Spec E (SP.mux m t f) fun n => E.w n = if (E.w m).getLsbD 0 then E.w t else E.w f :=
  spec_emit _

theorem spec_addK (a : Nat) (k : BitVec 64) : Spec E (SP.addK a k) fun n => E.w n = E.w a + k :=
  spec_bind (spec_const k) fun c => spec_mono (spec_add a c) fun _ h hc => by rw [h, hc]

theorem spec_subK (a : Nat) (k : BitVec 64) : Spec E (SP.subK a k) fun n => E.w n = E.w a - k :=
  spec_bind (spec_const k) fun c => spec_mono (spec_emit (.sub a c)) fun _ h hc => by
    simp only [OpEq] at h; rw [h, hc]

theorem spec_trapIf (c : Nat) : Spec E (SP.trapIf c) fun _ => (E.w c).getLsbD 0 = false :=
  spec_bind (spec_emit (.trap c)) fun _ => spec_pure fun h => h

theorem spec_consRead (c p : Nat) : Spec E (SP.consRead c p) fun r =>
    E.w r.1 = (if (E.w c).getLsbD 0 then (E.heap (E.w p)).1 else 0#64) ∧
    E.w r.2 = (if (E.w c).getLsbD 0 then (E.heap (E.w p)).2 else 0#64) :=
  spec_bind (spec_emit (.consRead c p)) fun _ => spec_pure fun h => h

theorem spec_hashRead (c p : Nat) : Spec E (SP.hashRead c p) fun r => (E.w c).getLsbD 0 = true →
    E.w r.1 = (E.heap (E.w p)).1 ∧ E.w r.2.1 = (E.heap (E.w p)).2 ∧
    E.w r.2.2.1 = (E.heap (E.w p ^^^ 1#64)).1 ∧ E.w r.2.2.2 = (E.heap (E.w p ^^^ 1#64)).2 :=
  spec_bind (spec_emit (.hashRead c p)) fun _ => spec_pure fun h => h

theorem spec_hashAlloc (c a0 a1 a2 a3 : Nat) : Spec E (SP.hashAlloc c a0 a1 a2 a3) fun n => (E.w c).getLsbD 0 = true →
    E.heap (E.w n) = (E.w a0, E.w a1) ∧ E.heap (E.w n ^^^ 1#64) = (E.w a2, E.w a3) := spec_emit _

theorem spec_consAlloc (c f g : Nat) : Spec E (SP.consAlloc c f g) fun n => (E.w c).getLsbD 0 = true →
    E.heap (E.w n) = (E.w f, E.w g) := spec_emit _

theorem spec_callC (c k a0 a1 : Nat) (cs : List Nat) : Spec E (SP.callC c k a0 a1 cs) fun n =>
    (E.w c).getLsbD 0 = true → ∃ f fo, E.call ⟨E.w k, E.w a0, E.w a1, f, E.w n, fo, 0#64, cs.map E.w⟩ := spec_emit _

theorem spec_callNext (c k a0 a1 : Nat) (cs : List Nat) : Spec E (SP.callNext c k a0 a1 cs) fun n =>
    (E.w c).getLsbD 0 = true → ∃ f fo, E.call ⟨E.w k, E.w a0, E.w a1, f, E.w n, fo, 0#64, cs.map E.w⟩ := spec_emit _

theorem spec_callRow0 (c src a0 a1 : Nat) (cs : List Nat) : Spec E (SP.callRow0 c src a0 a1 cs) fun n =>
    (E.w c).getLsbD 0 = true → ∃ f fo, E.call ⟨BitVec.ofNat 64 src, E.w a0, E.w a1, f, E.w n, fo, 0#64, cs.map E.w⟩ :=
  spec_emit _

theorem spec_hash64 (c : Nat) (ins : List Nat) : Spec E (SP.hash64 c ins) fun r => (E.w c).getLsbD 0 = true →
    E.sponge (ins.map E.w ++ [E.w r.1, E.w r.2.1, E.w r.2.2.1, E.w r.2.2.2]) :=
  spec_bind (spec_emit (.hash c ins)) fun _ => spec_pure fun h => h

/-- The five words of a field value: their ids only. -/
theorem spec_extToWords (a : Nat) : Spec E (SP.extToWords a) fun ws => ∃ i, ws = [i, i + 1, i + 2, i + 3, i + 4] :=
  spec_bind (any_emit (.extToWords a)) fun i => spec_pure fun _ => ⟨i, rfl⟩

/-- Consecutive carried words. -/
theorem spec_carries (c : Nat) (l : List Nat) :
    Spec E (l.mapM fun k => SP.carryIn (c + k)) fun r => r = l.map fun k => 2 + (c + k) := by
  induction l with
  | nil => rw [List.mapM_nil]; exact spec_pure rfl
  | cons a l ih =>
    rw [List.mapM_cons]
    exact spec_bind (R := fun r => r = 2 + (c + a)) (spec_pure rfl) fun x =>
      spec_bind ih fun xs => spec_pure fun h1 h2 => by rw [h1, h2]; rfl

/-- The word sponge under `H`, on eight words. -/
def SpongeIs (H : List (BitVec 64) → List (BitVec 64)) (sponge : SpongeRel) : Prop :=
  ∀ l, sponge l → l.length = 12 → l.drop 8 = H (l.take 8)

theorem spec_ts12Al {H : List (BitVec 64) → List (BitVec 64)} (hH : SpongeIs H E.sponge) (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) :
    Spec E (ts12Al a0 a1 a2 a3 a4 a5 a6 a7) fun r => ∃ a, r = [a, a + 1, a + 2, a + 3] ∧
      [E.w a, E.w (a + 1), E.w (a + 2), E.w (a + 3)] =
        H [E.w a0, E.w a1, E.w a2, E.w a3, E.w a4, E.w a5, E.w a6, E.w a7] :=
  spec_bind (spec_emit (.hashAl [a0, a1, a2, a3, a4, a5, a6, a7] 4)) fun a => spec_pure fun ⟨r, hl, hs, hw⟩ => by
    refine ⟨a, rfl, ?_⟩
    have h := hH _ hs (by simp [hl])
    match r, hl with
    | [r0, r1, r2, r3], _ =>
      have h0 := hw 0 (by decide); have h1 := hw 1 (by decide)
      have h2 := hw 2 (by decide); have h3 := hw 3 (by decide)
      simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3
      rw [h0, h1, h2, h3]
      exact h

/-- Word `m` of the cells from `p`. -/
def cellW (heap : Heap) (p : BitVec 64) (m : Nat) : BitVec 64 :=
  if m % 2 = 0 then (heap (p + BitVec.ofNat 64 (m / 2))).1 else (heap (p + BitVec.ofNat 64 (m / 2))).2

/-- **`readCells`.** Word `m` read is word `m` of the cells from the address, or zero when the
reader is off. -/
theorem spec_readCells (en c k : Nat) : Spec E (readCells en c k) fun ws =>
    ws.length = 2 * k ∧ ∀ m d, m < 2 * k → E.w (ws.getD m d) =
      if (E.w en).getLsbD 0 then cellW E.heap (E.w c) m else 0#64 := by
  let I : Nat → List Nat → Prop := fun k ws => ws.length = 2 * k ∧ ∀ m d, m < 2 * k → E.w (ws.getD m d) =
    if (E.w en).getLsbD 0 then cellW E.heap (E.w c) m else 0#64
  have step : ∀ (i : Nat) (ws : List Nat) (ad x y : Nat), I i ws → E.w ad = E.w c + BitVec.ofNat 64 i →
      (E.w x = (if (E.w en).getLsbD 0 then (E.heap (E.w ad)).1 else 0#64) ∧
        E.w y = (if (E.w en).getLsbD 0 then (E.heap (E.w ad)).2 else 0#64)) → I (i + 1) (ws ++ [x, y]) := by
    intro i ws ad x y ⟨hl, hw⟩ had ⟨hx, hy⟩
    refine ⟨by simp [hl]; omega, fun m d hm => ?_⟩
    rw [List.getD_eq_getElem?_getD]
    by_cases h : m < 2 * i
    · rw [List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]; exact hw m d h
    · rw [List.getElem?_append_right (by omega), hl]
      rcases (show m = 2 * i ∨ m = 2 * i + 1 by omega) with rfl | rfl
      · simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, cellW, Nat.mul_mod_right, ite_true,
          show 2 * i / 2 = i by omega, hx, had]
      · simp only [show 2 * i + 1 - 2 * i = 1 by omega, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, cellW, show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1) / 2 = i by omega, hy, had]
        rfl
  have loop : ∀ (n i : Nat) (ws : List Nat), Spec E
      (forIn (List.range' i n) ws fun i out => do
        let ad ← if i = 0 then pure c else SP.addK c (BitVec.ofNat 64 i)
        let r ← SP.consRead en ad
        pure (ForInStep.yield (out ++ [r.1, r.2]))) fun r => I i ws → I (i + n) r := by
    intro n
    induction n with
    | zero => intro i ws; exact spec_pure fun h => h
    | succ n ih =>
      intro i ws
      rw [List.range'_succ, List.forIn_cons]
      refine spec_bind (R := fun r => ∃ ws', r = .yield ws' ∧ (I i ws → I (i + 1) ws')) ?_ fun r => ?_
      · have tail : ∀ ad, Spec E (SP.consRead en ad >>= fun r => pure (ForInStep.yield (ws ++ [r.1, r.2])))
            fun r => E.w ad = E.w c + BitVec.ofNat 64 i → ∃ ws', r = .yield ws' ∧ (I i ws → I (i + 1) ws') := fun ad =>
          spec_bind (spec_consRead en ad) fun xy => spec_pure fun h1 h2 => ⟨_, rfl, fun hI => step i ws ad _ _ hI h2 h1⟩
        dsimp only
        split
        · next h => subst h; exact spec_bind (R := fun ad => E.w ad = _) (spec_pure (BitVec.add_zero _).symm) tail
        · exact spec_bind (spec_addK c _) tail
      · cases r with
        | done b => exact spec_pure fun ⟨_, h, _⟩ => by cases h
        | yield ws' =>
          refine spec_mono (ih (i + 1) ws') fun r h ⟨ws'', he, h1⟩ hI => ?_
          cases he
          have := h (h1 hI)
          rwa [show i + 1 + n = i + (n + 1) by omega] at this
  unfold readCells
  simp only [bind_pure, List.range_eq_range']
  refine spec_mono (loop k 0 []) fun ws h => ?_
  have := h ⟨rfl, fun m _ hm => absurd hm (by omega)⟩
  rwa [Nat.zero_add] at this

/-- A chain of `or`s from `acc`. -/
theorem spec_orFold : ∀ (ds : List Nat) (acc : Nat), Spec E (ds.foldlM (fun a d => SP.or a d) acc) fun r =>
    (E.w r = 0#64 ↔ E.w acc = 0#64 ∧ ∀ d ∈ ds, E.w d = 0#64) ∧
    (E.w r).getLsbD 0 = ((E.w acc).getLsbD 0 || ds.any fun d => (E.w d).getLsbD 0)
  | [], acc => by rw [List.foldlM_nil]; exact spec_pure (by simp)
  | d :: ds, acc => by
    rw [List.foldlM_cons]
    refine spec_bind (spec_or acc d) fun a => spec_mono (spec_orFold ds a) fun r ⟨h1, h2⟩ ha => ⟨?_, ?_⟩
    · rw [h1, ha, BitVec.or_eq_zero_iff]; simp [and_assoc]
    · rw [h2, ha]; simp [Bool.or_assoc]

/-- **`orAll`.** Bit `0` of the result is set when some disjunct's is. -/
theorem spec_orAll (xs : List Nat) : Spec E (orAll xs) fun r =>
    (E.w r).getLsbD 0 = xs.any fun x => (E.w x).getLsbD 0 := by
  unfold orAll
  exact spec_bind (spec_const _) fun z => spec_mono (spec_orFold xs z) fun r h hz => by rw [h.2, hz]; simp

theorem spec_xors : ∀ ps : List (Nat × Nat), Spec E (ps.mapM fun p => SP.xor p.1 p.2) fun ds =>
    (∀ d ∈ ds, E.w d = 0#64) ↔ ∀ p ∈ ps, E.w p.1 = E.w p.2
  | [] => by rw [List.mapM_nil]; exact spec_pure (by simp)
  | p :: ps => by
    rw [List.mapM_cons]
    refine spec_bind (spec_xor p.1 p.2) fun d => spec_bind (spec_xors ps) fun ds => spec_pure fun h hd => ?_
    simp only [List.mem_cons, forall_eq_or_imp, h, hd, BitVec.xor_eq_zero_iff]

/-- **`neqWords`** is the mask of a word of `xs` that differs from its partner in `ys`. -/
theorem spec_neqWords (xs ys : List Nat) : Spec E (neqWords xs ys) fun b =>
    E.w b = maskOf ((xs.zip ys).any fun p => E.w p.1 != E.w p.2) := by
  unfold neqWords
  refine spec_bind (spec_const _) fun z => spec_bind (spec_xors (xs.zip ys)) fun ds =>
    spec_bind (spec_orFold ds z) fun acc => spec_mono (spec_neZero acc) fun b h1 h2 h3 h4 => ?_
  rw [h1]
  congr 1
  have h := h2.1
  rw [h4, h3] at h
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ne_eq, h]
  simp

end Prims

/-- Closes `Any` goals: a program built from operations, `mapM` and `foldlM`. -/
macro "spec_any" : tactic => `(tactic| repeat' first
  | exact any_emit _
  | exact any_emitE _ rfl
  | exact spec_pure trivial
  | refine any_mapM _ (fun _ => ?_) _
  | refine any_foldlM _ (fun _ _ => ?_) _ _
  | refine any_bind ?_ fun _ => ?_)

/-! ## 3. From a region's program to its contract -/

/-- A region's program numbers its values consecutively, and its operations read only values made
before them. Decided once per region. -/
def wellBuilt (ncarry : Nat) (prog : SP Nat) : Bool :=
  let s := (prog.run ⟨2 + ncarry, 0, []⟩).2
  s.nvals == 2 + ncarry + outsSum s.ops.reverse && readsBefore (2 + ncarry) s.ops.reverse

/-- **What a lane returns**, from its program's specification: a status-`0` run whose queries the heap, the
sponge and the call relation allow. -/
theorem evalSrc_spec {mem : Heap} {sponge : SpongeRel} {call : SRec → Prop} {rid : Nat} {name : String}
    {cost ncarry : Nat} {prog : SP Nat} (hwf : wellBuilt ncarry prog = true) {a0 a1 fuelIn : BitVec 64}
    {cs : List (BitVec 64)} {rs : List Reply} {Q : BitVec 64 → Prop} (hcs : cs.length = ncarry)
    (hst : (evalSrc (SP.regionC rid name cost ncarry prog) a0 a1 fuelIn cs rs).status = 0#64)
    (hlog : ∀ q ∈ (evalSrc (SP.regionC rid name cost ncarry prog) a0 a1 fuelIn cs rs).log, EnvLogOk mem sponge call q)
    (h : ∀ w : Nat → BitVec 64, (∀ i < 2 + ncarry, w i = ([a0, a1] ++ cs).getD i 0#64) →
      Spec ⟨mem, sponge, call, w⟩ prog fun ret => Q (w ret)) :
    Q (evalSrc (SP.regionC rid name cost ncarry prog) a0 a1 fuelIn cs rs).ret := by
  simp only [wellBuilt, Bool.and_eq_true, beq_iff_eq] at hwf
  obtain ⟨hn, hwf⟩ := hwf
  rw [← PanZk.Zkvm.TransparentRun.regionC_ops rid name cost ncarry prog] at hwf
  have hl : (einit (SP.regionC rid name cost ncarry prog) a0 a1 fuelIn cs rs).vals.length = 2 + ncarry := by
    simp [einit, hcs]; omega
  obtain ⟨-, -, ⟨T, hT⟩, heq⟩ := run_eqs (heap := mem) (sponge := sponge) (call := call)
    (SP.regionC rid name cost ncarry prog).ops (einit (SP.regionC rid name cost ncarry prog) a0 a1 fuelIn cs rs) []
    (by rw [hl]; exact hwf) hst hlog
  rw [hl] at heq
  have hret : (evalSrc (SP.regionC rid name cost ncarry prog) a0 a1 fuelIn cs rs).ret =
      ((SP.regionC rid name cost ncarry prog).ops.foldl estepX
        (einit (SP.regionC rid name cost ncarry prog) a0 a1 fuelIn cs rs, [])).1.v
        (SP.regionC rid name cost ncarry prog).ret := by
    unfold evalSrc at hst ⊢
    exact ite_eq_left hst
  rw [hret, PanZk.Zkvm.TransparentReplay.regionC_ret]
  refine (h _ (fun i hi => ?_) (2 + ncarry) ⟨2 + ncarry, 0, []⟩ ⟨?_, ?_⟩).2
  · rw [ESt.v, ← hT, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hl]; exact hi)]
    rw [List.getD_eq_getElem?_getD]; rfl
  · exact hn
  · rw [← PanZk.Zkvm.TransparentRun.regionC_ops rid name cost ncarry prog]
    exact heq

/-- **A region satisfies its contract** when its program's specification gives it from the region's
arguments and carried words, a call having given its callee's. -/
theorem region_satisfies (book : SemBook) (sponge : SpongeRel) (C : BookContracts book) (rid : Nat) (name : String)
    (cost ncarry : Nat) (prog : SP Nat)
    (hwf : wellBuilt ncarry prog = true)
    (h : ∀ (mem : Heap) (a0 a1 : BitVec 64) (cs : List (BitVec 64)), cs.length = ncarry → ∀ w : Nat → BitVec 64,
      (∀ i < 2 + ncarry, w i = ([a0, a1] ++ cs).getD i 0#64) →
      Spec ⟨mem, sponge, ContractCallOk C mem, w⟩ prog fun ret => C rid mem a0 a1 cs (w ret)) :
    RegionSatisfiesContract book sponge C (SP.regionC rid name cost ncarry prog) := by
  intro mem a0 a1 fuelIn cs rs hcs hst hlog
  rw [PanZk.Zkvm.TransparentRun.regionC_ncarry] at hcs
  rw [PanZk.Zkvm.TransparentRun.regionC_regionId]
  exact evalSrc_spec (Q := fun ret => C rid mem a0 a1 cs ret) hwf hcs hst hlog fun w hw => h mem a0 a1 cs hcs w hw

/-! ## 4. The records an arena holds -/

/-- The op record at cell `c`: eight words `(isW, slot, addr, val, curV, prev1, next1, _)`. -/
def opRecCell (mem : Heap) (c : BitVec 64) : OpRec where
  isW := (cellW mem c 0).getLsbD 0
  slot := (cellW mem c 1).toNat
  addr := (cellW mem c 2).toNat
  val := (cellW mem c 3).toNat
  curV := (cellW mem c 4).toNat
  prev1 := (cellW mem c 5).toNat
  next1 := (cellW mem c 6).toNat

/-- The dictionary record at cell `c`: four words `(addr, preVal, postVal, first)`. -/
def dictRecCell (mem : Heap) (c : BitVec 64) : DictRec where
  slot := ⟨(cellW mem c 0).toNat, (cellW mem c 1).toNat, (cellW mem c 2).toNat⟩
  first := (cellW mem c 3).toNat

/-- The cell of op record `i` of the list at `p`, as the regions address it. -/
def opCell (p i : BitVec 64) : BitVec 64 := p + i <<< 2

/-- The cell of dictionary record `k` of the list at `p`. -/
def dictCell (p k : BitVec 64) : BitVec 64 := p + k <<< 1

/-- The `n` op records at `p`. -/
def opRecs (mem : Heap) (p n : BitVec 64) : List OpRec :=
  (List.range n.toNat).map fun i => opRecCell mem (opCell p (BitVec.ofNat 64 i))

/-- The `n` dictionary records at `p`. -/
def dictRecs (mem : Heap) (p n : BitVec 64) : List DictRec :=
  (List.range n.toNat).map fun k => dictRecCell mem (dictCell p (BitVec.ofNat 64 k))

theorem opRecs_get (mem : Heap) (p n i : BitVec 64) (h : i.toNat < n.toNat) :
    (opRecs mem p n)[i.toNat]? = some (opRecCell mem (opCell p i)) := by
  simp [opRecs, h]

theorem dictRecs_get (mem : Heap) (p n k : BitVec 64) (h : k.toNat < n.toNat) :
    (dictRecs mem p n)[k.toNat]? = some (dictRecCell mem (dictCell p k)) := by
  simp [dictRecs, h]

/-- The op-list digest under the word hash `H`: from the digest `d` and the index `i` of the first
op, each op makes the digest `H (d, isW, addr, val, index)`. -/
def opsDigestFrom (H : List (BitVec 64) → List (BitVec 64)) :
    List (BitVec 64) → Nat → List LocalRamOp → List (BitVec 64)
  | d, _, [] => d
  | d, i, .read a v :: ops =>
    opsDigestFrom H (H (d ++ [0#64, BitVec.ofNat 64 a, BitVec.ofNat 64 v, BitVec.ofNat 64 i])) (i + 1) ops
  | d, i, .write a v :: ops =>
    opsDigestFrom H (H (d ++ [1#64, BitVec.ofNat 64 a, BitVec.ofNat 64 v, BitVec.ofNat 64 i])) (i + 1) ops

/-- The digest of a list of ops, from zero. -/
def opsDigest (H : List (BitVec 64) → List (BitVec 64)) (ops : List LocalRamOp) : List (BitVec 64) :=
  opsDigestFrom H [0#64, 0#64, 0#64, 0#64] 0 ops

/-- A dictionary digest under `H`: from the digest `d` and the index `k` of the first slot, each slot
makes the digest `H (d, addr, v, index, tag)`. -/
def dictDigestFrom (H : List (BitVec 64) → List (BitVec 64)) (v : BoundarySlot → Nat) (tag : BitVec 64) :
    List (BitVec 64) → Nat → List BoundarySlot → List (BitVec 64)
  | d, _, [] => d
  | d, k, s :: ss =>
    dictDigestFrom H v tag (H (d ++ [BitVec.ofNat 64 s.addr, BitVec.ofNat 64 (v s), BitVec.ofNat 64 k, tag])) (k + 1) ss

/-- The digest of a dictionary's values before the shard, from zero. -/
def preDigest (H : List (BitVec 64) → List (BitVec 64)) (slots : List BoundarySlot) : List (BitVec 64) :=
  dictDigestFrom H (·.preVal) 1#64 [0#64, 0#64, 0#64, 0#64] 0 slots

/-- The digest of a dictionary's values after the shard, from zero. -/
def postDigest (H : List (BitVec 64) → List (BitVec 64)) (slots : List BoundarySlot) : List (BitVec 64) :=
  dictDigestFrom H (·.postVal) 2#64 [0#64, 0#64, 0#64, 0#64] 0 slots

/-- The summary of the shards `sIdx .. eIdx` with the dictionary digests `pre` and `post`
(`gigaSummary256SP`). -/
def gigaSummary256 (H : List (BitVec 64) → List (BitVec 64)) (sIdx eIdx : BitVec 64) (pre post : List (BitVec 64)) :
    List (BitVec 64) :=
  H ([domGigaSummary, sIdx, eIdx] ++ H (pre ++ post) ++ [0#64])

/-- The salted six-word commitment to the four words `payload` (`drglinkCommit48AlSP`). -/
def drglinkCommit48 (H : List (BitVec 64) → List (BitVec 64)) (schema : BitVec 64) (payload salt : List (BitVec 64)) :
    List (BitVec 64) :=
  let lo := H (H ([domDrglinkA, domDrglinkB, schema] ++ salt ++ [6#64]) ++ payload)
  lo ++ (H ([domDrglinkAHi, schema] ++ List.zipWith (· ^^^ ·) payload salt ++ lo.take 2)).take 2

/-- The export commitment of a shard `sIdx` with the dictionary `slots`: what a merge consumes. -/
def shardCommit (H : List (BitVec 64) → List (BitVec 64)) (sIdx : BitVec 64) (slots : List BoundarySlot)
    (salt : List (BitVec 64)) : List (BitVec 64) :=
  drglinkCommit48 H schemaGigaRamBus (gigaSummary256 H sIdx (sIdx + 1#64) (preDigest H slots) (postDigest H slots)) salt

/-- The digest a hash record at `p` holds. -/
def digestCells (mem : Heap) (p : BitVec 64) : List (BitVec 64) :=
  [(mem p).1, (mem p).2, (mem (p ^^^ 1#64)).1, (mem (p ^^^ 1#64)).2]

/-! ## 5. The op rows -/

theorem maskBit (b : Bool) : (maskOf b).getLsbD 0 = b := by cases b <;> decide

theorem toNat_pred {x : BitVec 64} (h : x ≠ 0#64) : (x - 1#64).toNat = x.toNat - 1 := by
  have : x.toNat ≠ 0 := fun h0 => h (BitVec.eq_of_toNat_eq h0)
  rw [BitVec.toNat_sub]; simp; omega

theorem toNat_succ {x y : BitVec 64} (h : x.toNat < y.toNat) : (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add]; simp; omega

/-- **An op row's comparisons are `opRowOk`** of the records the arena holds. -/
theorem opRowOk_of_words (mem : Heap) (pDict pOps nDict nOps i : BitVec 64) (hi : i.toNat < nOps.toNat)
    (o d p n : Nat → BitVec 64) (ho : o = cellW mem (opCell pOps i)) (hd : d = cellW mem (dictCell pDict (o 1)))
    (hp : p = cellW mem (opCell pOps (o 5 - 1#64))) (hn : n = cellW mem (opCell pOps (o 6 - 1#64)))
    (h2 : (o 0).toNat < 2) (hslot : (o 1).toNat < nDict.toNat) (haddr : d 0 = o 2) (hread : o 0 = 0#64 → o 3 = o 4)
    (hfirst : o 5 = 0#64 → o 4 = d 1 ∧ d 3 = i)
    (hprev : o 5 ≠ 0#64 → (o 5 - 1#64).toNat < i.toNat ∧ p 1 = o 1 ∧
      (if (p 0).getLsbD 0 then p 3 else p 4) = o 4 ∧ p 6 = i + 1#64)
    (hlast : o 6 = 0#64 → (if (o 0).getLsbD 0 then o 3 else o 4) = d 2)
    (hnext : o 6 ≠ 0#64 → i.toNat < (o 6 - 1#64).toNat ∧ (o 6 - 1#64).toNat < nOps.toNat ∧ n 1 = o 1 ∧
      n 5 = i + 1#64) :
    opRowOk (dictRecs mem pDict nDict) (opRecs mem pOps nOps) i.toNat (opRecCell mem (opCell pOps i)) = true := by
  have nz : ∀ x : BitVec 64, x ≠ 0#64 → x.toNat ≠ 0 := fun x h h0 => h (BitVec.eq_of_toNat_eq h0)
  have hi1 := toNat_succ hi
  have after : ∀ c : BitVec 64, (opRecCell mem c).afterV =
      (if (cellW mem c 0).getLsbD 0 then cellW mem c 3 else cellW mem c 4).toNat := fun c => by
    exact (apply_ite BitVec.toNat _ _ _).symm
  subst ho hd
  refine (opRowOk_iff ..).mpr ⟨_, dictRecs_get mem pDict nDict _ hslot, ?_, ?_, ?_, ?_⟩
  · exact congrArg BitVec.toNat haddr
  · cases hw : (cellW mem (opCell pOps i) 0).getLsbD 0 with
    | true => exact Or.inl hw
    | false =>
      refine Or.inr (congrArg BitVec.toNat (hread (BitVec.eq_of_toNat_eq ?_)))
      rw [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at hw
      simp; omega
  · by_cases h : cellW mem (opCell pOps i) 5 = 0#64
    · obtain ⟨h1, h3⟩ := hfirst h
      exact Or.inl ⟨congrArg BitVec.toNat h, congrArg BitVec.toNat h1,
        congrArg BitVec.toNat h3⟩
    · obtain ⟨h1, h3, h4, h5⟩ := hprev h
      subst hp
      have e := toNat_pred h
      refine Or.inr ⟨nz _ h, opRecCell mem (opCell pOps (cellW mem (opCell pOps i) 5 - 1#64)), ?_, ?_, ?_, ?_, ?_⟩
      · show (opRecs mem pOps nOps)[(cellW mem (opCell pOps i) 5).toNat - 1]? = _
        rw [← e]; exact opRecs_get mem pOps nOps _ (by omega)
      · show (cellW mem (opCell pOps i) 5).toNat - 1 < _
        rw [← e]; exact h1
      · exact congrArg BitVec.toNat h3
      · rw [after]; exact congrArg BitVec.toNat h4
      · rw [← hi1]; exact congrArg BitVec.toNat h5
  · by_cases h : cellW mem (opCell pOps i) 6 = 0#64
    · refine Or.inl ⟨congrArg BitVec.toNat h, ?_⟩
      rw [after]; exact congrArg BitVec.toNat (hlast h)
    · obtain ⟨h1, h2', h3, h5⟩ := hnext h
      subst hn
      have e := toNat_pred h
      refine Or.inr ⟨nz _ h, opRecCell mem (opCell pOps (cellW mem (opCell pOps i) 6 - 1#64)), ?_, ?_, ?_, ?_⟩
      · show (opRecs mem pOps nOps)[(cellW mem (opCell pOps i) 6).toNat - 1]? = _
        rw [← e]; exact opRecs_get mem pOps nOps _ h2'
      · show _ < (cellW mem (opCell pOps i) 6).toNat - 1
        rw [← e]; exact h1
      · exact congrArg BitVec.toNat h3
      · rw [← hi1]; exact congrArg BitVec.toNat h5

/-- The digest step of an op record whose flag word is `0` or `1`. -/
theorem opsDigestFrom_rec (H : List (BitVec 64) → List (BitVec 64)) (mem : Heap) (c i : BitVec 64) (d : List (BitVec 64))
    (ops : List LocalRamOp) (h2 : (cellW mem c 0).toNat < 2) :
    opsDigestFrom H d i.toNat ((opRecCell mem c).toOp :: ops) =
      opsDigestFrom H (H (d ++ [cellW mem c 0, cellW mem c 2, cellW mem c 3, i])) (i.toNat + 1) ops := by
  have h01 : cellW mem c 0 = 0#64 ∨ cellW mem c 0 = 1#64 := by
    rcases (show (cellW mem c 0).toNat = 0 ∨ (cellW mem c 0).toNat = 1 by omega) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases h01 with h | h <;> simp [OpRec.toOp, opRecCell, h, opsDigestFrom]

/-- The op row's contract on ops `a0 .. a1`, its carried words `(pDict, pOps, nDict, d0 .. d3)`:
every record passes its check, and the returned hash record holds the digest of the ops from `d`. -/
def opRowC (H : List (BitVec 64) → List (BitVec 64)) : RegionContract := fun mem a0 a1 cs ret =>
  a0.toNat < a1.toNat →
    (∀ i : BitVec 64, a0.toNat ≤ i.toNat → i.toNat < a1.toNat →
      opRowOk (dictRecs mem (cs.getD 0 0#64) (cs.getD 2 0#64)) (opRecs mem (cs.getD 1 0#64) a1) i.toNat
        (opRecCell mem (opCell (cs.getD 1 0#64) i)) = true) ∧
    digestCells mem ret = opsDigestFrom H [cs.getD 3 0#64, cs.getD 4 0#64, cs.getD 5 0#64, cs.getD 6 0#64] a0.toNat
      (((opRecs mem (cs.getD 1 0#64) a1).drop a0.toNat).map OpRec.toOp)

/-- The dictionary row's contract on records `a0 .. a1`, its carried words `prevAddr` at `0` and
`(pDict, pChal, pOps, nOps)` at `19 .. 22`: every record's first op is one of the list, on its slot,
with no previous op, and the addresses ascend from `prevAddr` (which record `0` does not read). The
returned pair's first word names the pair of the pre and post digests from the carried ones, at
`1 .. 4` and `5 .. 8`. -/
def dictRowC (H : List (BitVec 64) → List (BitVec 64)) : RegionContract := fun mem a0 a1 cs ret =>
  a0.toNat < a1.toNat →
    (∀ k : BitVec 64, a0.toNat ≤ k.toNat → k.toNat < a1.toNat →
      dictRowOk (opRecs mem (cs.getD 21 0#64) (cs.getD 22 0#64)) k.toNat
        (dictRecCell mem (dictCell (cs.getD 19 0#64) k)) = true ∧
      (k ≠ 0#64 → (if k = a0 then cs.getD 0 0#64 else cellW mem (dictCell (cs.getD 19 0#64) (k - 1#64)) 0).toNat <
        (cellW mem (dictCell (cs.getD 19 0#64) k) 0).toNat)) ∧
    digestCells mem (mem (mem ret).1).1 = dictDigestFrom H (·.preVal) 1#64
      [cs.getD 1 0#64, cs.getD 2 0#64, cs.getD 3 0#64, cs.getD 4 0#64] a0.toNat
      (((dictRecs mem (cs.getD 19 0#64) a1).drop a0.toNat).map (·.slot)) ∧
    digestCells mem (mem (mem ret).1).2 = dictDigestFrom H (·.postVal) 2#64
      [cs.getD 5 0#64, cs.getD 6 0#64, cs.getD 7 0#64, cs.getD 8 0#64] a0.toNat
      (((dictRecs mem (cs.getD 19 0#64) a1).drop a0.toNat).map (·.slot))

/-- **The emitted op row satisfies its contract.** A lane that does not trap has every comparison of
`opRowOk` on the records it read; the lanes after it are the next lane's contract. -/
theorem opRow_satisfies (H : List (BitVec 64) → List (BitVec 64)) (sponge : SpongeRel) (hH : SpongeIs H sponge)
    (book : SemBook) (C : BookContracts book) (hC : C 2 = opRowC H) :
    RegionSatisfiesContract book sponge C gigaShardOpRowSrc := by
  unfold gigaShardOpRowSrc
  refine region_satisfies book sponge C 2 _ _ 7 _ (by decide +kernel) ?_
  intro mem a0 a1 cs hcs w hin
  simp only [SP.arg0, SP.arg1, SP.carryIn, List.mapM_pure, pure_bind]
  refine spec_bind (spec_const _) fun one => spec_bind (spec_const _) fun z => spec_bind (spec_const _) fun two =>
    spec_bind (spec_const _) fun selfId => ?_
  -- the op record and the digest step
  refine spec_bind (spec_shl _ _) fun s1 => spec_bind (spec_add _ _) fun po => spec_bind (spec_readCells _ _ _) fun ow =>
    spec_bind (spec_ts12Al hH _ _ _ _ _ _ _ _) fun nod => ?_
  -- the dictionary record
  refine spec_bind (spec_ltu _ _) fun slotOk => spec_bind (spec_shl _ _) fun s2 => spec_bind (spec_add _ _) fun pd =>
    spec_bind (spec_readCells _ _ _) fun dw => spec_bind (spec_bit0 _) fun wb => spec_bind (spec_mux _ _ _) fun afterV =>
    spec_bind (spec_addK _ _) fun i1 => ?_
  -- the previous op
  refine spec_bind (spec_neZero _) fun hasPrev => spec_bind (spec_isZero _) fun isFirst =>
    spec_bind (spec_subK _ _) fun prevIdx => spec_bind (spec_ltu _ _) fun prevLt =>
    spec_bind (spec_and _ _) fun prevOk => spec_bind (spec_shl _ _) fun s3 => spec_bind (spec_add _ _) fun pp =>
    spec_bind (spec_readCells _ _ _) fun pw => spec_bind (spec_bit0 _) fun pb =>
    spec_bind (spec_mux _ _ _) fun prevAfter => ?_
  -- the next op
  refine spec_bind (spec_neZero _) fun hasNext => spec_bind (spec_isZero _) fun isLast =>
    spec_bind (spec_subK _ _) fun nextIdx => spec_bind (spec_ltu _ _) fun nextGt => spec_bind (spec_ltu _ _) fun nextLt =>
    spec_bind (spec_and _ _) fun nextIn => spec_bind (spec_and _ _) fun nextOk => spec_bind (spec_shl _ _) fun s4 =>
    spec_bind (spec_add _ _) fun pn => spec_bind (spec_readCells _ _ _) fun nw => ?_
  -- the trap's disjuncts
  refine spec_bind (spec_ltu _ _) fun flagLt => spec_bind (spec_isZero _) fun t1 => spec_bind (spec_isZero _) fun t2 =>
    spec_bind (spec_neqWords _ _) fun t3 => spec_bind (spec_isZero _) fun isR => spec_bind (spec_neqWords _ _) fun rdNe =>
    spec_bind (spec_and _ _) fun t4 => spec_bind (spec_neqWords _ _) fun fsNe => spec_bind (spec_and _ _) fun t5 =>
    spec_bind (spec_isZero _) fun prevBad => spec_bind (spec_neqWords _ _) fun pvNe => spec_bind (spec_or _ _) fun pvBad =>
    spec_bind (spec_and _ _) fun t6 => spec_bind (spec_neqWords _ _) fun lsNe => spec_bind (spec_and _ _) fun t7 =>
    spec_bind (spec_isZero _) fun nextBad => spec_bind (spec_neqWords _ _) fun nxNe => spec_bind (spec_or _ _) fun nxBad =>
    spec_bind (spec_and _ _) fun t8 => spec_bind (spec_orAll _) fun t => spec_bind (spec_trapIf _) fun _ => ?_
  -- the next lane
  refine spec_bind (spec_ltu _ _) fun more => spec_bind (spec_isZero _) fun fin =>
    spec_bind (spec_callNext _ _ _ _ _) fun r => spec_bind (spec_hashAlloc _ _ _ _ _) fun hp =>
    spec_mono (spec_mux _ _ _) fun ret => ?_
  intro eret ehp er efin emore htrap et et8 enxBad enxNe enextBad et7 elsNe et6 epvBad epvNe eprevBad et5 efsNe et4 erdNe
    eisR et3 et2 et1 eflagLt enw epn es4 enextOk enextIn enextLt enextGt enextIdx eisLast ehasNext eprevAfter epb epw epp
    es3 eprevOk eprevLt eprevIdx eisFirst ehasPrev ei1 eafterV ewb edw epd es2 eslotOk enod eow epo es1 eself etwo ez eone
  dsimp only at *
  rw [hC]
  intro hlt
  have h0 : w 0 = a0 := hin 0 (by decide)
  have h1 : w 1 = a1 := hin 1 (by decide)
  have hc : ∀ i < 7, w (2 + i) = cs.getD i 0#64 := fun i hi => by
    rw [hin _ (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp
  obtain ⟨nd, rfl, end4⟩ := enod
  simp only [hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), h0, h1, List.map_cons, List.cons_append,
    List.nil_append, List.map_nil] at er epn epp epd epo eslotOk eprevLt enextLt enextGt es1 ei1 emore
  -- the records read
  have eo : ∀ m d, m < 8 → w (ow.getD m d) = cellW mem (opCell (cs.getD 1 0#64) a0) m := fun m d hm => by
    rw [eow.2 m d hm, ite_eq_left (by rw [eone]; rfl), epo, es1]; rfl
  have ed : (w slotOk).getLsbD 0 = true → ∀ m d, m < 4 →
      w (dw.getD m d) = cellW mem (dictCell (cs.getD 0 0#64) (cellW mem (opCell (cs.getD 1 0#64) a0) 1)) m :=
    fun hs m d hm => by rw [edw.2 m d hm, ite_eq_left hs, epd, es2, eo 1 _ (by decide)]; rfl
  have ep : (w prevOk).getLsbD 0 = true → ∀ m d, m < 8 → w (pw.getD m d) =
      cellW mem (opCell (cs.getD 1 0#64) (cellW mem (opCell (cs.getD 1 0#64) a0) 5 - 1#64)) m :=
    fun hs m d hm => by rw [epw.2 m d hm, ite_eq_left hs, epp, es3, eprevIdx, eo 5 _ (by decide)]; rfl
  have en : (w nextOk).getLsbD 0 = true → ∀ m d, m < 8 → w (nw.getD m d) =
      cellW mem (opCell (cs.getD 1 0#64) (cellW mem (opCell (cs.getD 1 0#64) a0) 6 - 1#64)) m :=
    fun hs m d hm => by rw [enw.2 m d hm, ite_eq_left hs, epn, es4, enextIdx, eo 6 _ (by decide)]; rfl
  -- each disjunct is clear
  rw [et] at htrap
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at htrap
  obtain ⟨T1, T2, T3, T4, T5, T6, T7, T8⟩ := htrap
  simp only [et1, et2, et3, et4, et5, et6, et7, et8, eflagLt, eisR, erdNe, eisFirst, efsNe, ehasPrev, epvBad, eprevBad,
    epvNe, eisLast, elsNe, ehasNext, enxBad, enextBad, enxNe, eprevAfter, epb, eafterV, ewb, etwo, ei1,
    h0, maskBit, BitVec.getLsbD_and, BitVec.getLsbD_or, maskOf_eq_zero, List.zip_cons_cons, List.zip_nil_right,
    List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_false_iff, Bool.or_eq_false_iff, bne_eq_false_iff_eq,
    decide_eq_false_iff_not, ne_eq, Classical.not_not] at T1 T2 T3 T4 T5 T6 T7 T8
  have nz : ∀ b : Bool, ¬maskOf b = 0#64 → b = true := fun b h => by
    cases b with
    | true => rfl
    | false => exact absurd rfl h
  have flagTwo : (cellW mem (opCell (cs.getD 1 0#64) a0) 0).toNat < 2 := by rw [← eo 0 z (by decide)]; exact T1
  have slotLt := nz _ (eslotOk ▸ T2)
  have hslot : (w slotOk).getLsbD 0 = true := by rw [eslotOk, slotLt]; rfl
  rw [decide_eq_true_eq] at slotLt
  have row : opRowOk (dictRecs mem (cs.getD 0 0#64) (cs.getD 2 0#64)) (opRecs mem (cs.getD 1 0#64) a1) a0.toNat
      (opRecCell mem (opCell (cs.getD 1 0#64) a0)) = true := by
    simp only [eo _ _ (show 0 < 8 by decide), eo _ _ (show 1 < 8 by decide), eo _ _ (show 2 < 8 by decide),
      eo _ _ (show 3 < 8 by decide), eo _ _ (show 4 < 8 by decide), eo _ _ (show 5 < 8 by decide),
      eo _ _ (show 6 < 8 by decide), ed hslot _ _ (show 0 < 4 by decide), ed hslot _ _ (show 1 < 4 by decide),
      ed hslot _ _ (show 2 < 4 by decide), ed hslot _ _ (show 3 < 4 by decide)] at T3 T4 T5 T6 T7 T8 slotLt
    refine opRowOk_of_words mem _ _ _ _ a0 hlt _ _ _ _ rfl rfl rfl rfl flagTwo slotLt T3 (fun h => T4.resolve_left (· h))
      (fun h => T5.resolve_left (· h)) (fun h => ?_) (fun h => T7.resolve_left (· h)) fun h => ?_
    · obtain ⟨g, g1, g2, g3⟩ := T6.resolve_left h
      rw [eprevOk, ehasPrev, eprevLt, maskOf_and] at g
      have g := nz _ g
      have hp : (w prevOk).getLsbD 0 = true := by rw [eprevOk, ehasPrev, eprevLt, maskOf_and, g]; rfl
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, eprevIdx, eo 5 _ (by decide)] at g
      rw [ep hp 1 _ (by decide)] at g1
      rw [ep hp 0 _ (by decide), ep hp 3 _ (by decide), ep hp 4 _ (by decide)] at g2
      rw [ep hp 6 _ (by decide)] at g3
      exact ⟨g.2, g1, g2, g3⟩
    · obtain ⟨g, g1, g2⟩ := T8.resolve_left h
      rw [enextOk, enextIn, ehasNext, enextGt, enextLt, maskOf_and, maskOf_and] at g
      have g := nz _ g
      have hn : (w nextOk).getLsbD 0 = true := by
        rw [enextOk, enextIn, ehasNext, enextGt, enextLt, maskOf_and, maskOf_and, g]; rfl
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, enextIdx,
        eo 6 _ (by decide)] at g
      rw [en hn 1 _ (by decide)] at g1
      rw [en hn 5 _ (by decide)] at g2
      exact ⟨g.2.1, g.2.2, g1, g2⟩
  -- the digest after this op
  have hc' : ∀ i < 4, w (2 + (3 + i)) = cs.getD (3 + i) 0#64 := fun i hi => hc (3 + i) (by omega)
  have ed4 : [w nd, w (nd + 1), w (nd + 2), w (nd + 3)] =
      H [cs.getD 3 0#64, cs.getD 4 0#64, cs.getD 5 0#64, cs.getD 6 0#64, cellW mem (opCell (cs.getD 1 0#64) a0) 0,
        cellW mem (opCell (cs.getD 1 0#64) a0) 2, cellW mem (opCell (cs.getD 1 0#64) a0) 3, a0] := by
    rw [end4, eo 0 _ (by decide), eo 2 _ (by decide), eo 3 _ (by decide), h0]
    exact congrArg H (by
      show [w (2 + (3 + 0)), w (2 + (3 + 1)), w (2 + (3 + 2)), w (2 + (3 + 3)), _, _, _, _] = _
      rw [hc' 0 (by decide), hc' 1 (by decide), hc' 2 (by decide), hc' 3 (by decide)])
  have hs1 := toNat_succ hlt
  have hdrop : (opRecs mem (cs.getD 1 0#64) a1).drop a0.toNat =
      opRecCell mem (opCell (cs.getD 1 0#64) a0) :: (opRecs mem (cs.getD 1 0#64) a1).drop (a0.toNat + 1) := by
    obtain ⟨hl, hg⟩ := List.getElem?_eq_some_iff.mp (opRecs_get mem (cs.getD 1 0#64) a1 a0 hlt)
    rw [List.drop_eq_getElem_cons hl, hg]
  rw [hdrop, List.map_cons, opsDigestFrom_rec H mem _ a0 _ _ flagTwo]
  rw [show ∀ a b c d e f g h : BitVec 64, [a, b, c, d] ++ [e, f, g, h] = [a, b, c, d, e, f, g, h] from
    fun _ _ _ _ _ _ _ _ => rfl, ← ed4]
  by_cases hm : (a0 + 1#64).toNat < a1.toNat
  · have hb : (w more).getLsbD 0 = true := by rw [emore, ei1, decide_eq_true hm]; rfl
    obtain ⟨f, fo, hcall⟩ := er hb
    have hcall := hcall rfl
    simp only [eself, ei1] at hcall
    rw [show (2#64 : BitVec 64).toNat = 2 from rfl, hC] at hcall
    obtain ⟨hrows, hdig⟩ := hcall hm
    rw [eret, ite_eq_left hb]
    refine ⟨fun i h1 h2 => ?_, ?_⟩
    · by_cases hi : i = a0
      · rw [hi]; exact row
      · have : i.toNat ≠ a0.toNat := fun h => hi (BitVec.eq_of_toNat_eq h)
        exact hrows i (by omega) h2
    · rw [hdig, hs1]; rfl
  · have hb : w more = 0#64 := by rw [emore, ei1, decide_eq_false hm]; rfl
    have hf : (w fin).getLsbD 0 = true := by rw [efin, maskBit]; exact decide_eq_true hb
    rw [eret, ite_eq_right (by rw [hb]; decide)]
    refine ⟨fun i h1 h2 => ?_, ?_⟩
    · rw [show i = a0 from BitVec.eq_of_toNat_eq (by omega)]; exact row
    · obtain ⟨g1, g2⟩ := ehp hf
      rw [List.drop_of_length_le (by simp [opRecs]; omega)]
      simp only [digestCells, g1, g2, List.map_nil, opsDigestFrom]
      rfl

/-! ## 6. The dictionary rows -/

theorem any_ramFactor {E : RunEnv} (a a2 g x v : Nat) : Any E (ramFactorSP a a2 g x v) := by
  unfold ramFactorSP; spec_any

theorem any_packExt5 {E : RunEnv} (en : Nat) (ws : List Nat) : Any E (packExt5 en ws) := by
  unfold packExt5; spec_any

/-- **The emitted dictionary row satisfies its contract.** -/
theorem dictRow_satisfies (H : List (BitVec 64) → List (BitVec 64)) (sponge : SpongeRel) (hH : SpongeIs H sponge)
    (book : SemBook) (C : BookContracts book) (hC : C 1 = dictRowC H) :
    RegionSatisfiesContract book sponge C gigaShardDictRowSrc := by
  unfold gigaShardDictRowSrc
  refine region_satisfies book sponge C 1 _ _ 23 _ (by decide +kernel) ?_
  intro mem a0 a1 cs hcs w hin
  simp only [SP.arg0, SP.arg1, SP.carryIn, List.mapM_pure, pure_bind]
  -- the record, its order and its first op
  refine spec_bind (spec_const _) fun one => spec_bind (spec_const _) fun z => spec_bind (spec_const _) fun selfId =>
    spec_bind (spec_shl _ _) fun s1 => spec_bind (spec_add _ _) fun pd => spec_bind (spec_readCells _ _ _) fun sw =>
    spec_bind (spec_neZero _) fun notFirst => spec_bind (spec_ltu _ _) fun asc => spec_bind (spec_isZero _) fun nasc =>
    spec_bind (spec_and _ _) fun badOrder => spec_bind (spec_ltu _ _) fun firstOk => spec_bind (spec_shl _ _) fun s2 =>
    spec_bind (spec_add _ _) fun pf => spec_bind (spec_readCells _ _ _) fun fw => spec_bind (spec_isZero _) fun fBad =>
    spec_bind (spec_neqWords _ _) fun fNe => spec_bind (spec_or _ _) fun badFirst => spec_bind (spec_or _ _) fun t =>
    spec_bind (spec_trapIf _) fun _ => ?_
  -- the products (only the ids of their words matter here) and the digests
  refine spec_bind (spec_readCells _ _ _) fun cw => spec_bind (any_emitE _ rfl) fun alpha =>
    spec_bind (any_emitE _ rfl) fun gamma => spec_bind (any_emitE _ rfl) fun alpha2 => spec_bind (any_emitE _ rfl) fun p1 =>
    spec_bind (any_ramFactor _ _ _ _ _) fun f1 => spec_bind (any_emitE _ rfl) fun q1 =>
    spec_bind (spec_extToWords _) fun nPreP => spec_bind (any_emitE _ rfl) fun p2 =>
    spec_bind (any_ramFactor _ _ _ _ _) fun f2 => spec_bind (any_emitE _ rfl) fun q2 =>
    spec_bind (spec_extToWords _) fun nPostP => spec_bind (spec_ts12Al hH _ _ _ _ _ _ _ _) fun nPreD =>
    spec_bind (spec_const _) fun two => spec_bind (spec_ts12Al hH _ _ _ _ _ _ _ _) fun nPostD => ?_
  refine spec_bind (spec_addK _ _) fun i1 => spec_bind (spec_ltu _ _) fun more => spec_bind (spec_isZero _) fun fin =>
    spec_bind (spec_callNext _ _ _ _ _) fun r => spec_bind (spec_hashAlloc _ _ _ _ _) fun hpr =>
    spec_bind (spec_hashAlloc _ _ _ _ _) fun hpo => spec_bind (spec_consAlloc _ _ _) fun pD =>
    spec_bind (any_packExt5 _ _) fun _ => spec_bind (any_packExt5 _ _) fun _ => spec_bind (any_emit _) fun pP =>
    spec_bind (spec_consAlloc _ _ _) fun top => spec_mono (spec_mux _ _ _) fun ret => ?_
  intro eret etop _ _ _ epD ehpo ehpr er efin emore ei1 ePostD etwo ePreD ePostP _ _ _ ePreP _ _ _ _ _ _ _ htrap et ebadFirst efNe efBad efw epf
    es2 efirstOk ebadOrder enasc easc enotFirst esw epd es1 eself ez eone
  obtain ⟨d2, rfl, ed2⟩ := ePostD
  obtain ⟨d1, rfl, ed1⟩ := ePreD
  obtain ⟨x2, rfl⟩ := ePostP
  obtain ⟨x1, rfl⟩ := ePreP
  dsimp only at *
  rw [hC]
  intro hlt
  have h0 : w 0 = a0 := hin 0 (by decide)
  have h1 : w 1 = a1 := hin 1 (by decide)
  have hc : ∀ i < 23, w (2 + i) = cs.getD i 0#64 := fun i hi => by
    rw [hin _ (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp
  simp only [hc 0 (by decide), hc 19 (by decide), hc 20 (by decide), hc 21 (by decide), hc 22 (by decide), h0, h1,
    List.map_cons, List.cons_append, List.nil_append, List.map_nil] at er epd epf efirstOk es1 ei1 emore easc enotFirst
  have es : ∀ m d, m < 4 → w (sw.getD m d) = cellW mem (dictCell (cs.getD 19 0#64) a0) m := fun m d hm => by
    rw [esw.2 m d hm, ite_eq_left (by rw [eone]; rfl), epd, es1]; rfl
  have ef : (w firstOk).getLsbD 0 = true → ∀ m d, m < 8 → w (fw.getD m d) =
      cellW mem (opCell (cs.getD 21 0#64) (cellW mem (dictCell (cs.getD 19 0#64) a0) 3)) m :=
    fun hs m d hm => by rw [efw.2 m d hm, ite_eq_left hs, epf, es2, es 3 _ (by decide)]; rfl
  rw [et] at htrap
  simp only [ebadFirst, efNe, efBad, ebadOrder, enasc, enotFirst, easc, efirstOk, es 0 _ (show 0 < 4 by decide),
    es 3 _ (show 3 < 4 by decide), h0, ez, maskBit, BitVec.getLsbD_and, BitVec.getLsbD_or, maskOf_eq_zero,
    List.zip_cons_cons, List.zip_nil_right, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_false_iff,
    Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, ne_eq, Classical.not_not] at htrap
  obtain ⟨Tord, Tlt, Tslot, Tprev⟩ := htrap
  have hlt3 : (cellW mem (dictCell (cs.getD 19 0#64) a0) 3).toNat < (cs.getD 22 0#64).toNat := by simpa using Tlt
  have hf : (w firstOk).getLsbD 0 = true := by
    rw [efirstOk, es 3 _ (by decide), decide_eq_true hlt3]; rfl
  rw [ef hf 1 _ (by decide)] at Tslot
  rw [ef hf 5 _ (by decide)] at Tprev
  have row : dictRowOk (opRecs mem (cs.getD 21 0#64) (cs.getD 22 0#64)) a0.toNat
      (dictRecCell mem (dictCell (cs.getD 19 0#64) a0)) = true :=
    (dictRowOk_iff ..).mpr ⟨_, opRecs_get mem _ _ _ hlt3, congrArg BitVec.toNat Tslot, congrArg BitVec.toNat Tprev⟩
  have ord : a0 ≠ 0#64 → (cs.getD 0 0#64).toNat < (cellW mem (dictCell (cs.getD 19 0#64) a0) 0).toNat := fun h => by
    simpa using Tord.resolve_left h
  have hs1 := toNat_succ hlt
  -- the digests after this record
  have hd1 : [w d1, w (d1 + 1), w (d1 + 2), w (d1 + 3)] = H ([cs.getD 1 0#64, cs.getD 2 0#64, cs.getD 3 0#64,
      cs.getD 4 0#64] ++ [cellW mem (dictCell (cs.getD 19 0#64) a0) 0, cellW mem (dictCell (cs.getD 19 0#64) a0) 1, a0,
        1#64]) := by
    rw [ed1, es 0 _ (by decide), es 1 _ (by decide), h0, eone]
    exact congrArg H (by
      show [w (2 + 1), w (2 + 2), w (2 + 3), w (2 + 4), _, _, _, _] = _
      rw [hc 1 (by decide), hc 2 (by decide), hc 3 (by decide), hc 4 (by decide)]; rfl)
  have hd2 : [w d2, w (d2 + 1), w (d2 + 2), w (d2 + 3)] = H ([cs.getD 5 0#64, cs.getD 6 0#64, cs.getD 7 0#64,
      cs.getD 8 0#64] ++ [cellW mem (dictCell (cs.getD 19 0#64) a0) 0, cellW mem (dictCell (cs.getD 19 0#64) a0) 2, a0,
        2#64]) := by
    rw [ed2, es 0 _ (by decide), es 2 _ (by decide), h0, etwo]
    exact congrArg H (by
      show [w (2 + 5), w (2 + 6), w (2 + 7), w (2 + 8), _, _, _, _] = _
      rw [hc 5 (by decide), hc 6 (by decide), hc 7 (by decide), hc 8 (by decide)]; rfl)
  have hdrop : (dictRecs mem (cs.getD 19 0#64) a1).drop a0.toNat =
      dictRecCell mem (dictCell (cs.getD 19 0#64) a0) :: (dictRecs mem (cs.getD 19 0#64) a1).drop (a0.toNat + 1) := by
    obtain ⟨hl, hg⟩ := List.getElem?_eq_some_iff.mp (dictRecs_get mem (cs.getD 19 0#64) a1 a0 hlt)
    rw [List.drop_eq_getElem_cons hl, hg]
  rw [hdrop, List.map_cons, dictDigestFrom, dictDigestFrom]
  simp only [dictRecCell, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [← hd1, ← hd2]
  by_cases hm : (a0 + 1#64).toNat < a1.toNat
  · have hb : (w more).getLsbD 0 = true := by rw [emore, ei1, decide_eq_true hm]; rfl
    obtain ⟨f, fo, hcall⟩ := er hb
    have hcall := hcall rfl
    simp only [eself, ei1] at hcall
    rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hC] at hcall
    obtain ⟨hrows, hdpre, hdpost⟩ := hcall hm
    rw [eret, ite_eq_left hb]
    refine ⟨fun k h1 h2 => ?_, by rw [hdpre, hs1]; rfl, by rw [hdpost, hs1]; rfl⟩
    by_cases hk : k = a0
    · subst hk; exact ⟨row, fun h => by rw [ite_eq_left rfl]; exact ord h⟩
    · have hne : k.toNat ≠ a0.toNat := fun h => hk (BitVec.eq_of_toNat_eq h)
      obtain ⟨g1, g2⟩ := hrows k (by omega) h2
      refine ⟨g1, fun hk0 => ?_⟩
      rw [ite_eq_right hk]
      have := g2 hk0
      by_cases hk1 : k = a0 + 1#64
      · rw [ite_eq_left hk1] at this
        rw [hk1, BitVec.add_sub_cancel, ← es 0 z (by decide), ← hk1]
        exact this
      · rw [ite_eq_right hk1] at this
        exact this
  · have hb : w more = 0#64 := by rw [emore, ei1, decide_eq_false hm]; rfl
    have hf : (w fin).getLsbD 0 = true := by rw [efin, maskBit]; exact decide_eq_true hb
    rw [eret, ite_eq_right (by rw [hb]; decide), etop hf]
    simp only [epD hf]
    refine ⟨fun k h1 h2 => ?_, ?_, ?_⟩
    · obtain rfl : k = a0 := BitVec.eq_of_toNat_eq (by omega)
      exact ⟨row, fun h => by rw [ite_eq_left rfl]; exact ord h⟩
    · rw [List.drop_of_length_le (by simp [dictRecs]; omega)]
      simp only [digestCells, (ehpr hf).1, (ehpr hf).2, List.map_nil, dictDigestFrom]
      rfl
    · rw [List.drop_of_length_le (by simp [dictRecs]; omega)]
      simp only [digestCells, (ehpo hf).1, (ehpo hf).2, List.map_nil, dictDigestFrom]
      rfl

/-! ## 7. The entry -/

/-- `n` words of the cells from `p`. -/
def cellWords (mem : Heap) (p : BitVec 64) (n : Nat) : List (BitVec 64) := (List.range n).map (cellW mem p)

/-- The shard's settled root, from the six words of its export commitment and the four of its
op-list digest. -/
def shardRoot (H : List (BitVec 64) → List (BitVec 64)) (bus od : List (BitVec 64)) : List (BitVec 64) :=
  H (H (bus ++ od.take 2) ++ od.drop 2 ++ [0#64, 0#64])

/-- The dictionary records of the shard whose header is at cell `0`: header words `1` (their
number) and `2` (their cell). -/
def shardDict (mem : Heap) : List DictRec := dictRecs mem (cellW mem 0#64 2) (cellW mem 0#64 1)

/-- The op records of the shard whose header is at cell `0`: header words `3` (their number) and
`4` (their cell). -/
def shardOps (mem : Heap) : List OpRec := opRecs mem (cellW mem 0#64 4) (cellW mem 0#64 3)

/-- The entry's contract: the arena's records pass the shard's check, and the hash record at the
returned pointer `c` (cells `c` and `c ^ 1`, the settled root a statement reads in the book's root
mode `arenaHashPtr`, `SemVmLinks`) is `shardRoot` of the export commitment (cells `6 .. 8`) and the
digest of the ops; and that commitment is `shardCommit` of the shard's index, the dictionary's slots
and the salt (cells `4, 5`). -/
def shardEntryC (H : List (BitVec 64) → List (BitVec 64)) : RegionContract := fun mem _ _ _ ret =>
  shardCheck (shardDict mem) (shardOps mem) = true ∧
  digestCells mem ret = shardRoot H (cellWords mem 6#64 6) (opsDigest H ((shardOps mem).map OpRec.toOp)) ∧
  cellWords mem 6#64 6 = shardCommit H (cellW mem 0#64 0) ((shardDict mem).map (·.slot)) (cellWords mem 4#64 4)

/-- The contracts of the shard book's regions. -/
def shardContracts (H : List (BitVec 64) → List (BitVec 64)) : BookContracts gigacircuitSparseRamShardBook := fun r =>
  if r = 0 then shardEntryC H else if r = 1 then dictRowC H else if r = 2 then opRowC H else fun _ _ _ _ _ => True

theorem sortedSlots_of_steps : ∀ l : List BoundarySlot,
    (∀ k s t, l[k]? = some s → l[k + 1]? = some t → s.addr < t.addr) → StrictlySortedSlots l = true
  | [], _ => rfl
  | [_], _ => rfl
  | s :: t :: l, h => by
    rw [StrictlySortedSlots, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h 0 s t rfl rfl, sortedSlots_of_steps (t :: l) fun k a b ha hb => h (k + 1) a b ha hb⟩

theorem ofNat_toNat_of_lt {k : Nat} {n : BitVec 64} (h : k < n.toNat) : (BitVec.ofNat 64 k).toNat = k := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

/-- **The rows' contracts from index `0` are the shard's check.** -/
theorem shardCheck_of_rows (mem : Heap) (pDict nDict pOps nOps : BitVec 64)
    (hd : ∀ k : BitVec 64, k.toNat < nDict.toNat →
      dictRowOk (opRecs mem pOps nOps) k.toNat (dictRecCell mem (dictCell pDict k)) = true ∧
      (k ≠ 0#64 → (cellW mem (dictCell pDict (k - 1#64)) 0).toNat < (cellW mem (dictCell pDict k) 0).toNat))
    (ho : ∀ i : BitVec 64, i.toNat < nOps.toNat →
      opRowOk (dictRecs mem pDict nDict) (opRecs mem pOps nOps) i.toNat (opRecCell mem (opCell pOps i)) = true) :
    shardCheck (dictRecs mem pDict nDict) (opRecs mem pOps nOps) = true := by
  have getD : ∀ (k : Nat) (d : DictRec), (dictRecs mem pDict nDict)[k]? = some d →
      k < nDict.toNat ∧ d = dictRecCell mem (dictCell pDict (BitVec.ofNat 64 k)) := fun k d h => by
    rw [dictRecs, List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨j, h1, h2⟩ := h
    obtain ⟨hl, h1⟩ := List.getElem?_eq_some_iff.mp h1
    rw [List.getElem_range] at h1
    subst h1
    exact ⟨by simpa using hl, h2.symm⟩
  have getO : ∀ (k : Nat) (d : OpRec), (opRecs mem pOps nOps)[k]? = some d →
      k < nOps.toNat ∧ d = opRecCell mem (opCell pOps (BitVec.ofNat 64 k)) := fun k d h => by
    rw [opRecs, List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨j, h1, h2⟩ := h
    obtain ⟨hl, h1⟩ := List.getElem?_eq_some_iff.mp h1
    rw [List.getElem_range] at h1
    subst h1
    exact ⟨by simpa using hl, h2.symm⟩
  refine (shardCheck_iff _ _).mpr ⟨sortedSlots_of_steps _ fun k s t hs ht => ?_, fun k d h => ?_, fun i r h => ?_⟩
  · rw [List.getElem?_map, Option.map_eq_some_iff] at hs ht
    obtain ⟨a, ha, rfl⟩ := hs
    obtain ⟨b, hb, rfl⟩ := ht
    obtain ⟨-, rfl⟩ := getD k a ha
    obtain ⟨hk, rfl⟩ := getD (k + 1) b hb
    have e := ofNat_toNat_of_lt hk
    have := (hd (BitVec.ofNat 64 (k + 1)) (by rw [e]; exact hk)).2 fun h => by rw [h] at e; simp at e
    rwa [show BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k by rw [BitVec.ofNat_add, BitVec.add_sub_cancel]] at this
  · obtain ⟨hk, rfl⟩ := getD k d h
    have e := ofNat_toNat_of_lt hk
    have := (hd (BitVec.ofNat 64 k) (by rw [e]; exact hk)).1
    rwa [e] at this
  · obtain ⟨hk, rfl⟩ := getO i r h
    have e := ofNat_toNat_of_lt hk
    have := ho (BitVec.ofNat 64 i) (by rw [e]; exact hk)
    rwa [e] at this

/-- Words read by an enabled `readCells`. -/
theorem map_readCells {w : Nat → BitVec 64} {mem : Heap} {p : BitVec 64} {ws : List Nat} {n : Nat} (hl : ws.length = n)
    (hw : ∀ m d, m < n → w (ws.getD m d) = cellW mem p m) : ws.map w = cellWords mem p n := by
  apply List.ext_getElem (by simp [cellWords, hl])
  intro m h1 h2
  have hm : m < ws.length := by simpa using h1
  have := hw m 0 (by omega)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm] at this
  simpa [cellWords] using this

/-- No unequal pair, at equal lengths: the same words. -/
theorem map_eq_of_neq {w : Nat → BitVec 64} : ∀ (xs ys : List Nat), xs.length = ys.length →
    ((xs.zip ys).any fun p => w p.1 != w p.2) = false → xs.map w = ys.map w
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hl, h => by
    simp only [List.zip_cons_cons, List.any_cons, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h
    rw [List.map_cons, List.map_cons, h.1, map_eq_of_neq xs ys (by simpa using hl) h.2]

theorem any_unpackExt5 {E : RunEnv} (en p : Nat) : Any E (unpackExt5 en p) := by unfold unpackExt5; spec_any
theorem any_nonZeroMask {E : RunEnv} (e : Nat) : Any E (extNonZeroMask e) := by unfold extNonZeroMask orAll; spec_any
theorem any_perm {E : RunEnv} (l : List Nat) : Any E (SP.perm l) := any_bind (any_emit _) fun _ => spec_pure trivial

theorem spec_summary {E : RunEnv} {H : List (BitVec 64) → List (BitVec 64)} (hH : SpongeIs H E.sponge)
    (a b p0 p1 p2 p3 q0 q1 q2 q3 : Nat) :
    Spec E (gigaSummary256SP a b [p0, p1, p2, p3] [q0, q1, q2, q3]) fun r => r.length = 4 ∧
      r.map E.w = gigaSummary256 H (E.w a) (E.w b) [E.w p0, E.w p1, E.w p2, E.w p3] [E.w q0, E.w q1, E.w q2, E.w q3] := by
  unfold gigaSummary256SP
  refine spec_bind (spec_const _) fun z => spec_bind (spec_ts12Al hH _ _ _ _ _ _ _ _) fun dr =>
    spec_bind (spec_const _) fun dom => spec_mono (spec_ts12Al hH _ _ _ _ _ _ _ _) fun r => ?_
  intro ⟨a', hr, hw⟩ edom ⟨d, hd, edr⟩ ez
  subst hr hd
  refine ⟨rfl, hw.trans ?_⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ] at edr ⊢
  rw [edom, ez, gigaSummary256]
  refine congrArg H ?_
  show _ = [domGigaSummary, E.w a, E.w b] ++ H [_, _, _, _, _, _, _, _] ++ [0#64]
  rw [← edr]
  rfl

/-- The export commitment: six words, `drglinkCommit48` of a four-word payload and salt. -/
theorem spec_commit48 {E : RunEnv} {H : List (BitVec 64) → List (BitVec 64)} (hH : SpongeIs H E.sponge) (s : Nat)
    (p salt : List Nat) : Spec E (drglinkCommit48AlSP s p salt) fun r =>
    (∃ a b, r = [a, a + 1, a + 2, a + 3, b, b + 1]) ∧
    (p.length = 4 → salt.length = 4 → r.map E.w = drglinkCommit48 H (E.w s) (p.map E.w) (salt.map E.w)) := by
  unfold drglinkCommit48AlSP
  refine spec_bind (spec_const _) fun z => spec_bind (spec_const _) fun dA => spec_bind (spec_const _) fun dB =>
    spec_bind (spec_const _) fun dA1 => spec_bind (spec_const _) fun six =>
    spec_bind (spec_ts12Al hH _ _ _ _ _ _ _ _) fun sh => spec_bind (spec_ts12Al hH _ _ _ _ _ _ _ _) fun lo =>
    spec_bind (spec_xor _ _) fun x0 => spec_bind (spec_xor _ _) fun x1 => spec_bind (spec_xor _ _) fun x2 =>
    spec_bind (spec_xor _ _) fun x3 => spec_bind (spec_ts12Al hH _ _ _ _ _ _ _ _) fun hi => spec_pure ?_
  intro ⟨b, hb, ehi⟩ e3 e2 e1 e0 ⟨a, ha, elo⟩ ⟨c, hc, esh⟩ esix edA1 edB edA _
  subst hb ha hc
  refine ⟨⟨a, b, rfl⟩, fun hp hs => ?_⟩
  match p, hp, salt, hs with
  | [p0, p1, p2, p3], _, [s0, s1, s2, s3], _ =>
    simp only [List.getD_cons_zero, List.getD_cons_succ] at ehi e3 e2 e1 e0 elo esh
    rw [edA, edB, esix] at esh
    rw [edA1, e0, e1, e2, e3] at ehi
    have hlo : [E.w a, E.w (a + 1), E.w (a + 2), E.w (a + 3)] = H (H ([domDrglinkA, domDrglinkB, E.w s] ++
        [E.w s0, E.w s1, E.w s2, E.w s3] ++ [6#64]) ++ [E.w p0, E.w p1, E.w p2, E.w p3]) := by
      show _ = H (H [domDrglinkA, domDrglinkB, E.w s, E.w s0, E.w s1, E.w s2, E.w s3, 6#64] ++ _)
      rw [← esh]; exact elo
    simp only [drglinkCommit48, List.map_cons, List.map_nil]
    rw [← hlo]
    show _ = [E.w a, E.w (a + 1), E.w (a + 2), E.w (a + 3)] ++ (H [domDrglinkAHi, E.w s, E.w p0 ^^^ E.w s0,
      E.w p1 ^^^ E.w s1, E.w p2 ^^^ E.w s2, E.w p3 ^^^ E.w s3, E.w a, E.w (a + 1)]).take 2
    rw [← ehi]
    rfl

/-- **The emitted entry satisfies its contract**, given those of the two rows it calls. -/
theorem entry_satisfies (H : List (BitVec 64) → List (BitVec 64)) (sponge : SpongeRel) (hH : SpongeIs H sponge)
    (book : SemBook) (C : BookContracts book) (hC0 : C 0 = shardEntryC H) (hC1 : C 1 = dictRowC H) (hC2 : C 2 = opRowC H) :
    RegionSatisfiesContract book sponge C gigaShardEntrySrc := by
  unfold gigaShardEntrySrc SP.region
  refine region_satisfies book sponge C 0 _ _ 0 _ (by decide +kernel) ?_
  intro mem a0 a1 cs hcs w hin
  clear hin hcs
  refine spec_bind (spec_const _) fun one => spec_bind (spec_const _) fun z => spec_bind (spec_const _) fun rootCell =>
    spec_bind (spec_readCells _ _ _) fun h => spec_bind (spec_const _) fun k4 => spec_bind (spec_readCells _ _ _) fun salt =>
    spec_bind (spec_const _) fun k6 => spec_bind (spec_readCells _ _ _) fun bus => spec_bind (spec_const _) fun k1 =>
    spec_bind (spec_callC _ _ _ _ _) fun topPtr => spec_bind (spec_const _) fun k2 =>
    spec_bind (spec_callC _ _ _ _ _) fun opsPtr => spec_bind (spec_hashRead _ _) fun od => ?_
  -- the dictionary's digests and products
  refine spec_bind (spec_consRead _ _) fun pt => spec_bind (spec_consRead _ _) fun pd => spec_bind (spec_consRead _ _) fun _ =>
    spec_bind (spec_hashRead _ _) fun pr => spec_bind (spec_hashRead _ _) fun po => spec_bind (spec_const _) fun _ =>
    spec_bind (spec_const _) fun _ => spec_bind (any_perm _) fun fsOut => spec_bind (spec_readCells _ _ _) fun chal =>
    spec_bind (any_unpackExt5 _ _) fun _ => spec_bind (any_emitE _ rfl) fun preP => spec_bind (any_unpackExt5 _ _) fun _ =>
    spec_bind (any_emitE _ rfl) fun postP => spec_bind (spec_readCells _ _ _) fun _ => spec_bind (any_emitE _ rfl) fun accE =>
    spec_bind (spec_addK _ _) fun s1 => spec_bind (spec_summary hH _ _ _ _ _ _ _ _ _ _) fun sum =>
    spec_bind (spec_const _) fun sch => spec_bind (spec_commit48 hH _ _ _) fun bus48 => ?_
  -- the settled root and the checks
  refine spec_bind (spec_ts12Al hH _ _ _ _ _ _ _ _) fun mid => spec_bind (spec_ts12Al hH _ _ _ _ _ _ _ _) fun want =>
    spec_bind (spec_ltu _ _) fun dPos => spec_bind (spec_isZero _) fun t1 => spec_bind (spec_ltu _ _) fun oPos =>
    spec_bind (spec_isZero _) fun t2 => spec_bind (spec_neqWords _ _) fun t3 => spec_bind (any_nonZeroMask _) fun _ =>
    spec_bind (spec_isZero _) fun t4 => spec_bind (any_emitE _ rfl) fun _ => spec_bind (any_emitE _ rfl) fun _ =>
    spec_bind (any_nonZeroMask _) fun t5 => spec_bind (spec_neqWords _ _) fun t6 =>
    spec_bind (spec_readCells _ _ _) fun root => spec_bind (spec_neqWords _ _) fun t7 => spec_bind (spec_orAll _) fun t =>
    spec_bind (spec_trapIf _) fun _ => spec_pure ?_
  intro htrap et et7 eroot et6 _ _ _ _ _ _ et2 eoPos et1 edPos ewant emid ebus48 esch esum es1 _ _ _ _ _ _ _ _ _ _
    epo epr _ epd ept eod eops ek2 etop ek1 ebus ek6 esalt ek4 eh erc ez eone
  dsimp only at *
  rw [hC0]
  have hb1 : (w one).getLsbD 0 = true := by rw [eone]; rfl
  have hw : ∀ m d, m < 8 → w (h.getD m d) = cellW mem 0#64 m := fun m d hm => by
    rw [eh.2 m d hm, ite_eq_left hb1, ez]
  -- the checks are clear
  rw [et] at htrap
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at htrap
  obtain ⟨T1, T2, -, -, -, T6, T7⟩ := htrap
  simp only [et1, edPos, ez, hw 1 _ (show 1 < 8 by decide), maskBit, maskOf_eq_zero, decide_eq_false_iff_not,
    Classical.not_not] at T1
  simp only [et2, eoPos, ez, hw 3 _ (show 3 < 8 by decide), maskBit, maskOf_eq_zero, decide_eq_false_iff_not,
    Classical.not_not] at T2
  obtain ⟨⟨b0, b4, rfl⟩, ecom⟩ := ebus48
  obtain ⟨m0, rfl, emid⟩ := emid
  obtain ⟨r0, rfl, ewant⟩ := ewant
  rw [et6, maskBit] at T6
  rw [et7, maskBit] at T7
  have T6 := map_eq_of_neq _ _ (by rw [ebus.1]; rfl) T6
  have T7 := map_eq_of_neq _ _ (by rw [eroot.1]; rfl) T7
  rw [map_readCells (mem := mem) (p := 6#64) ebus.1 fun m d hm => by rw [ebus.2 m d hm, ite_eq_left hb1, ek6]] at T6
  rw [map_readCells (mem := mem) (p := 10#64) eroot.1 fun m d hm => by rw [eroot.2 m d hm, ite_eq_left hb1, erc]] at T7
  -- the calls
  obtain ⟨_, _, etop⟩ := etop hb1
  obtain ⟨_, _, eops⟩ := eops hb1
  have etop := etop rfl
  have eops := eops rfl
  simp only [ek1, ek2, ez, eone, hw 1 _ (show 1 < 8 by decide), hw 2 _ (show 2 < 8 by decide),
    hw 3 _ (show 3 < 8 by decide), hw 4 _ (show 4 < 8 by decide), hw 5 _ (show 5 < 8 by decide), List.map_cons, List.map_nil,
    List.map_append, List.map_replicate] at etop eops
  rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hC1] at etop
  rw [show (2#64 : BitVec 64).toNat = 2 from rfl, hC2] at eops
  obtain ⟨hD, hpre, hpost⟩ := etop T1
  obtain ⟨hO, hdig⟩ := eops T2
  refine ⟨shardCheck_of_rows mem _ _ _ _ (fun k hk => ?_) fun i hi => hO i (Nat.zero_le _) hi, ?_, ?_⟩
  · obtain ⟨g1, g2⟩ := hD k (Nat.zero_le _) hk
    exact ⟨g1, fun hk0 => by have := g2 hk0; rwa [ite_eq_right hk0] at this⟩
  · have hdig : digestCells mem (w opsPtr) = opsDigest H ((shardOps mem).map OpRec.toOp) := hdig
    obtain ⟨o0, o1, o2, o3⟩ := eod hb1
    have hroot : digestCells mem (w rootCell) = cellWords mem 10#64 (2 * 2) := by rw [erc]; rfl
    rw [hroot, T7, ← hdig]
    show [w r0, w (r0 + 1), w (r0 + 2), w (r0 + 3)] = _
    rw [ewant]
    refine congrArg H ?_
    show [w m0, w (m0 + 1), w (m0 + 2), w (m0 + 3)] ++ [w od.2.2.1, w od.2.2.2, w z, w z] = _
    rw [emid, o2, o3, ez, T6, List.append_assoc]
    refine congrArg (· ++ _) (congrArg H ?_)
    show [w b0, w (b0 + 1), w (b0 + 2), w (b0 + 3), w b4, w (b4 + 1), w od.1, w od.2.1] = _
    rw [o0, o1]
    rfl
  · have hpre : digestCells mem (mem (mem (w topPtr)).1).1 = preDigest H ((shardDict mem).map (·.slot)) := hpre
    have hpost : digestCells mem (mem (mem (w topPtr)).1).2 = postDigest H ((shardDict mem).map (·.slot)) := hpost
    simp only [ite_eq_left hb1] at ept epd
    rw [← ept.1, ← epd.1] at hpre
    rw [← ept.1, ← epd.2] at hpost
    obtain ⟨u0, u1, u2, u3⟩ := epr hb1
    obtain ⟨v0, v1, v2, v3⟩ := epo hb1
    have hsalt : salt.map w = cellWords mem 4#64 (2 * 2) := map_readCells esalt.1 fun m d hm => by
      rw [esalt.2 m d hm, ite_eq_left hb1, ek4]
    refine T6.trans ((ecom esum.1 esalt.1).trans ?_)
    rw [esum.2, hsalt, esch, es1, hw 0 _ (by decide), u0, u1, u2, u3, v0, v1, v2, v3, shardCommit, ← hpre, ← hpost]
    rfl

/-! ## 8. The book -/

theorem entrySrc_id : gigaShardEntrySrc.regionId = 0 := by
  unfold gigaShardEntrySrc SP.region; exact PanZk.Zkvm.TransparentRun.regionC_regionId ..

theorem dictRowSrc_id : gigaShardDictRowSrc.regionId = 1 := by
  unfold gigaShardDictRowSrc; exact PanZk.Zkvm.TransparentRun.regionC_regionId ..

theorem opRowSrc_id : gigaShardOpRowSrc.regionId = 2 := by
  unfold gigaShardOpRowSrc; exact PanZk.Zkvm.TransparentRun.regionC_regionId ..

theorem forall_shardBook {P : SemSrc → Prop} (h0 : P gigaShardEntrySrc) (h1 : P gigaShardDictRowSrc)
    (h2 : P gigaShardOpRowSrc) : ∀ src ∈ gigacircuitSparseRamShardBook.srcs, P src := by
  unfold gigacircuitSparseRamShardBook
  intro src h
  rcases List.mem_cons.mp h with h | h
  · rw [h]; exact h0
  rcases List.mem_cons.mp h with h | h
  · rw [h]; exact h1
  · rw [List.mem_singleton.mp h]; exact h2

theorem shardBook_ids : ∀ src ∈ gigacircuitSparseRamShardBook.srcs, src.regionId < 2 ^ 64 :=
  forall_shardBook (P := fun src => src.regionId < 2 ^ 64) (by rw [entrySrc_id]; decide) (by rw [dictRowSrc_id]; decide)
    (by rw [opRowSrc_id]; decide)

theorem shardContracts_zero (H : List (BitVec 64) → List (BitVec 64)) : shardContracts H 0 = shardEntryC H := by
  unfold shardContracts; exact ite_eq_left rfl

theorem shardContracts_one (H : List (BitVec 64) → List (BitVec 64)) : shardContracts H 1 = dictRowC H := by
  unfold shardContracts; rw [ite_eq_right (by decide), ite_eq_left rfl]

theorem shardContracts_two (H : List (BitVec 64) → List (BitVec 64)) : shardContracts H 2 = opRowC H := by
  unfold shardContracts; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

attribute [local irreducible] RegionSatisfiesContract in
/-- Every region of the shard book satisfies its contract. -/
theorem shardBook_satisfies (H : List (BitVec 64) → List (BitVec 64)) (sponge : SpongeRel) (hH : SpongeIs H sponge) :
    ∀ src ∈ gigacircuitSparseRamShardBook.srcs,
      RegionSatisfiesContract gigacircuitSparseRamShardBook sponge (shardContracts H) src :=
  forall_shardBook (P := RegionSatisfiesContract gigacircuitSparseRamShardBook sponge (shardContracts H))
    (entry_satisfies H sponge hH _ _ (shardContracts_zero H) (shardContracts_one H) (shardContracts_two H))
    (dictRow_satisfies H sponge hH _ _ (shardContracts_one H)) (opRow_satisfies H sponge hH _ _ (shardContracts_two H))

/-- **A run of the shard book checks the shard.** Take any status-`0` record of the book's entry, over
any heap and any sponge relation whose twelve-word instances are a function `H` of their first
eight. The dictionary and op records the heap holds at the header's pointers pass `shardCheck`; the
decoded ops are a run of the RAM from the decoded pre values to the post values; and the hash record
at the returned pointer, the settled root a statement of the book reads, is `shardRoot H` of the
export commitment and the digest of the decoded ops. The export commitment (cells `6 .. 8`) is
`shardCommit H` of the header's shard index, the decoded slots and the salt (cells `4, 5`). -/
theorem shardBook_sound (H : List (BitVec 64) → List (BitVec 64)) (sponge : SpongeRel) (hH : SpongeIs H sponge)
    (mem : Heap) (r : SRec) (hrun : BookSem gigacircuitSparseRamShardBook mem sponge r) (hentry : r.region = 0#64)
    (hok : r.status = 0#64) :
    shardCheck (shardDict mem) (shardOps mem) = true ∧
    ShardRefinesRam ((shardDict mem).map (·.slot)) ((shardOps mem).map OpRec.toOp) ∧
    digestCells mem r.ret = shardRoot H (cellWords mem 6#64 6) (opsDigest H ((shardOps mem).map OpRec.toOp)) ∧
    cellWords mem 6#64 6 =
      shardCommit H (cellW mem 0#64 0) ((shardDict mem).map (·.slot)) (cellWords mem 4#64 4) := by
  have h := prove_sembook_all_records gigacircuitSparseRamShardBook shardBook_ids sponge (shardContracts H)
    (shardBook_satisfies H sponge hH) mem r hrun hok
  rw [hentry, show (0#64 : BitVec 64).toNat = 0 from rfl, shardContracts_zero] at h
  obtain ⟨h1, h2⟩ := h
  exact ⟨h1, shardCheck_sound _ _ h1, h2⟩

/-- The one-block sponge the book's hash kind names (`Keccak-p[1600, 12]`, domain byte `0x1F`), on
eight words. -/
def ts12Hash : List (BitVec 64) → List (BitVec 64) := PanZk.Zkvm.SemVmLinks.spongeOutOf 12 0x1F

theorem ts12_spongeIs :
    SpongeIs ts12Hash fun io => PanZk.Zkvm.SemVmLinks.SpongeReal 12 0x1F io ∨ PanZk.Zkvm.SemVmLinks.PermReal 12 io := by
  intro io h hl
  have hs := PanZk.Zkvm.SemVmLinks.spongeReal_of_length h (by omega)
  rw [← List.take_append_drop 8 io] at hs
  exact PanZk.Zkvm.SemVmLinks.spongeReal_append (by simp [hl]) hs

/-- **`shardBook_sound` over the book's own sponge**: the relation `SemVmLinkChecks.trace_sound_real`
gives a committed trace's entry record. -/
theorem shardBook_sound_real (mem : Heap) (r : SRec)
    (hrun : BookSem gigacircuitSparseRamShardBook mem
      (fun io => PanZk.Zkvm.SemVmLinks.SpongeReal 12 0x1F io ∨ PanZk.Zkvm.SemVmLinks.PermReal 12 io) r)
    (hentry : r.region = 0#64) (hok : r.status = 0#64) :
    shardCheck (shardDict mem) (shardOps mem) = true ∧
    ShardRefinesRam ((shardDict mem).map (·.slot)) ((shardOps mem).map OpRec.toOp) ∧
    digestCells mem r.ret =
      shardRoot ts12Hash (cellWords mem 6#64 6) (opsDigest ts12Hash ((shardOps mem).map OpRec.toOp)) ∧
    cellWords mem 6#64 6 =
      shardCommit ts12Hash (cellW mem 0#64 0) ((shardDict mem).map (·.slot)) (cellWords mem 4#64 4) :=
  shardBook_sound ts12Hash _ ts12_spongeIs mem r hrun hentry hok

/-! ## 9. A shard that runs -/

/-- A region's run with the replies it read and the runs of its calls. -/
inductive RunTree where
  | node (r : SRec) (rs : List Reply) (calls : List RunTree)

def RunTree.record : RunTree → SRec
  | .node r _ _ => r

/-- `ReplyOk` over a decided sponge, for the queries the shard book makes. -/
def replyOkB (mem : Heap) (sponge : List (BitVec 64) → Bool) : Query × Reply → Bool
  | (.read c, r) => r == [(mem c).1, (mem c).2]
  | (.alloc cells, [p]) => (List.range cells.length).all fun i => cells[i]? == some (mem (p ^^^ BitVec.ofNat 64 i))
  | (.hash ins n, r) => r.length == n && sponge (ins ++ r)
  | (.call .., _) => true
  | _ => false

/-- A tree of depth at most `n` is a derivation of its record. -/
def checkRun (b : SemBook) (mem : Heap) (sponge : List (BitVec 64) → Bool) : Nat → RunTree → Bool
  | 0, _ => false
  | n + 1, .node r rs calls =>
    b.srcs.any (fun src =>
      let o := evalSrc src r.arg0 r.arg1 r.fuelIn r.carry rs
      BitVec.ofNat 64 src.regionId == r.region && r.carry.length == src.ncarry && o.ret == r.ret &&
        o.fuelOut == r.fuelOut && o.status == r.status && o.log.filterMap callRec == calls.map RunTree.record &&
        o.log.all (replyOkB mem sponge)) &&
    calls.all (checkRun b mem sponge n)

theorem replyOkB_sound {mem : Heap} {sponge : List (BitVec 64) → Bool} {S : SpongeRel}
    (hS : ∀ io, sponge io = true → S io) {q : Query × Reply} (h : replyOkB mem sponge q = true) : ReplyOk mem S q := by
  unfold replyOkB at h
  split at h
  · simpa [ReplyOk] using h
  · refine ⟨_, rfl, fun i c hc => ?_⟩
    have := List.all_eq_true.mp h i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hc).1)
    rw [hc, beq_iff_eq] at this
    exact (Option.some.inj this).symm
  · rw [Bool.and_eq_true, beq_iff_eq] at h; exact ⟨h.1, hS _ h.2⟩
  · trivial
  · cases h

theorem checkRun_sound (b : SemBook) (mem : Heap) (sponge : List (BitVec 64) → Bool) (S : SpongeRel)
    (hS : ∀ io, sponge io = true → S io) : ∀ (n : Nat) (t : RunTree),
    checkRun b mem sponge n t = true → BookSem b mem S t.record
  | n + 1, .node r rs calls, h => by
    rw [checkRun, Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at h
    obtain ⟨⟨src, hsrc, ho⟩, hcalls⟩ := h
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ho
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := ho
    refine PanZk.Zkvm.ExecLookup.Derives.mk r (calls.map RunTree.record)
      ⟨src, hsrc, h1, h2, rs, h3, h4, h5, h6, fun q hq => replyOkB_sound hS (h7 q hq)⟩ fun c hc => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    exact checkRun_sound b mem sponge S hS n t (hcalls t ht)

/-- The cells of a list, zero past its end. -/
def cellsHeap (cells : List (BitVec 64 × BitVec 64)) : Heap := fun p => cells.getD p.toNat (0#64, 0#64)

/-- Run a region of the book from the cells `cells`, its hashes answered by `hash` and its
allocations by new cells at the end: the run and the cells after it. -/
def execRegion (b : SemBook) (hash : List (BitVec 64) → Nat → List (BitVec 64)) :
    Nat → List (BitVec 64 × BitVec 64) → (k a0 a1 fuel : BitVec 64) → (cs : List (BitVec 64)) →
      RunTree × List (BitVec 64 × BitVec 64)
  | 0, cells, k, a0, a1, f, cs => (.node ⟨k, a0, a1, f, 0#64, 0#64, 1#64, cs⟩ [] [], cells)
  | n + 1, cells, k, a0, a1, f, cs =>
    match b.srcs.find? fun src => BitVec.ofNat 64 src.regionId == k with
    | none => (.node ⟨k, a0, a1, f, 0#64, 0#64, 1#64, cs⟩ [] [], cells)
    | some src =>
      let s := src.ops.foldl (init := ((einit src a0 a1 f cs [], ([] : List BinExt320)), ([] : List Reply),
          ([] : List RunTree), cells)) fun (st, rs, calls, cells) op =>
        let qs := (estepX ({ st.1 with rs := [], log := [] }, st.2) op).1.log.map (·.1)
        let (new, calls, cells) := qs.foldl (init := (([] : List Reply), calls, cells)) fun (new, calls, cells) q =>
          match q with
          | .read c => (new ++ [[(cellsHeap cells c).1, (cellsHeap cells c).2]], calls, cells)
          | .alloc cs =>
            let cells := if cells.length % 2 = 0 then cells else cells ++ [(0#64, 0#64)]
            (new ++ [[BitVec.ofNat 64 cells.length]], calls, cells ++ cs)
          | .hash ins m => (new ++ [hash ins m], calls, cells)
          | .call k a0 a1 f cs =>
            let (t, cells) := execRegion b hash n cells k a0 a1 f cs
            (new ++ [[t.record.ret, t.record.fuelOut, t.record.status]], calls ++ [t], cells)
          | _ => (new ++ [[]], calls, cells)
        (estepX ({ st.1 with rs := new, log := [] }, st.2) op, rs ++ new, calls, cells)
      let st := s.1.1
      (.node ⟨k, a0, a1, f, if st.status = 0#64 then st.v src.ret else 0#64,
        if f.toNat < src.cost then f else st.fuel, st.status, cs⟩ s.2.1 s.2.2.1, s.2.2.2)

/-- Words in pairs, one pair a cell. -/
def pairCells : List (BitVec 64) → List (BitVec 64 × BitVec 64)
  | a :: b :: ws => (a, b) :: pairCells ws
  | [a] => [(a, 0#64)]
  | [] => []

/-- The arena of a shard with the dictionary records `dict` and the op records `ops`, over the hash
`hash`: the header, the salt and the export commitment at cells `0 .. 8`, the settled root's hash
record at `10, 11`, then the records, the challenges and the accumulator. -/
def shardArena (hash : List (BitVec 64) → Nat → List (BitVec 64)) (dict : List DictRec) (ops : List OpRec) :
    List (BitVec 64 × BitVec 64) :=
  let H := fun l => hash l 4
  let w := BitVec.ofNat 64
  let nD := dict.length; let nO := ops.length
  let salt : List (BitVec 64) := [11#64, 12#64, 13#64, 14#64]
  let slots := dict.map (·.slot)
  let pre := preDigest H slots; let post := postDigest H slots
  let chal := (hash ([0#64, w nD] ++ pre ++ post ++ [0x1F#64, 0x8000000000000000#64] ++ List.replicate 13 0#64) 25).take 10
  let ext := fun (l : List (BitVec 64)) => BinExt320.ofWords (l.getD 0 0#64).toNat (l.getD 1 0#64).toNat
    (l.getD 2 0#64).toNat (l.getD 3 0#64).toNat (l.getD 4 0#64).toNat
  let alpha := ext chal; let gamma := ext (chal.drop 5)
  let prod := fun (v : DictRec → Nat) => dict.foldl (init := (1 : BinExt320)) fun acc r =>
    acc * (gamma + alpha * ext [w r.slot.addr] + alpha * alpha * ext [w (v r)])
  let acc := prod (·.slot.postVal) * BinExt320.inv (prod (·.slot.preVal))
  let bus := shardCommit H 0#64 slots salt
  let root := shardRoot H bus (opsDigest H (ops.map OpRec.toOp))
  let dictW := dict.flatMap fun r => [w r.slot.addr, w r.slot.preVal, w r.slot.postVal, w r.first]
  let opsW := ops.flatMap fun r =>
    [if r.isW then 1#64 else 0#64, w r.slot, w r.addr, w r.val, w r.curV, w r.prev1, w r.next1, 0#64]
  pairCells ([0#64, w nD, w 12, w nO, w (12 + 2 * nD), w (12 + 2 * nD + 4 * nO), w (12 + 2 * nD + 4 * nO + 5), 0#64] ++
    salt ++ bus ++ [0#64, 0#64] ++ root ++ dictW ++ opsW ++ chal ++ limbs acc ++ [0#64])

/-- The slots and ops of the example: two addresses, four ops. -/
def demoSlots : List BoundarySlot := [⟨0xA0, 100, 999⟩, ⟨0xA1, 5, 6⟩]
def demoOps : List LocalRamOp := [.write 0xA0 7, .write 0xA1 6, .read 0xA0 7, .write 0xA0 999]

/-- The example's run under a hash. -/
def demoRun (hash : List (BitVec 64) → Nat → List (BitVec 64)) : RunTree × List (BitVec 64 × BitVec 64) :=
  execRegion gigacircuitSparseRamShardBook hash 6
    (shardArena hash (traceDictRecs demoSlots demoOps) (traceOpRecs demoSlots demoOps)) 0#64 0#64 0#64 1000#64 []

/-- One round of `Keccak-p[1600, 12]` on a list of limbs. -/
def permRound (st : List (BitVec 64)) (k : Nat) : List (BitVec 64) :=
  (List.range 25).map (Dsig.Compiler.SlabKeccak.keccakRoundBV (keccakPRc 12 k) fun j => st.getD j 0#64)

/-- `Keccak-p[1600, 12]` on a list of limbs, each round's limbs computed once. -/
def permList (l : List (BitVec 64)) : List (BitVec 64) := (List.range 12).foldl permRound l

theorem getD_map_range25 (f : Nat → BitVec 64) (j : Nat) (hj : j < 25) :
    ((List.range 25).map f).getD j 0#64 = f j := by
  simp [List.getD_eq_getElem?_getD, hj]

theorem permList_eq (s : Nat → BitVec 64) (l : List (BitVec 64)) (h : ∀ j < 25, s j = l.getD j 0#64) (j : Nat)
    (hj : j < 25) : keccakPRounds 12 12 s j = (permList l).getD j 0#64 := by
  have key : ∀ n, ∀ j < 25, keccakPRounds 12 n s j = ((List.range n).foldl permRound l).getD j 0#64 := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih =>
      intro j hj
      rw [keccakPRounds_succ, List.range_succ (n := n), List.foldl_append, List.foldl_cons, List.foldl_nil, permRound,
        getD_map_range25 _ j hj]
      exact Dsig.Compiler.SlabKeccak.keccakRoundBV_congr _ ih j
  exact key 12 j hj

/-- The book's hashes, computed: the one-block sponge on eight words, the permutation on twenty-five. -/
def realHash (ins : List (BitVec 64)) (n : Nat) : List (BitVec 64) :=
  if n = 25 then permList ins
  else (permList ((List.range 25).map (sponge64InitState 0x1F fun i => ins.getD i 0#64))).take 4

/-- An instance of the book's sponge relation, decided. -/
def realSpongeB (io : List (BitVec 64)) : Bool :=
  (io.length == 12 && io.drop 8 == realHash io 4) || (io.length == 50 && io.drop 25 == realHash io 25)

theorem realSpongeB_sound (io : List (BitVec 64)) (h : realSpongeB io = true) :
    PanZk.Zkvm.SemVmLinks.SpongeReal 12 0x1F io ∨ PanZk.Zkvm.SemVmLinks.PermReal 12 io := by
  have drop : ∀ n j, io.getD (n + j) 0#64 = (io.drop n).getD j 0#64 := fun n j => by
    simp [List.getD_eq_getElem?_getD]
  simp only [realSpongeB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨hl, hv⟩ | ⟨hl, hv⟩
  · refine Or.inl ⟨hl, fun j hj => ?_⟩
    rw [drop, hv, permList_eq _ _ (fun i hi => (getD_map_range25 _ i hi).symm) j (by omega)]
    simp only [realHash, show ¬(4 = 25) by decide, ite_false, List.getD_eq_getElem?_getD, List.getElem?_take, hj, ite_true]
  · refine Or.inr ⟨hl, fun j hj => ?_⟩
    rw [drop, hv, permList_eq _ io (fun i hi => ite_eq_left hi) j hj]
    rfl

/-- The example's run, its last cells as the heap: it derives in the book over the real sponge,
with status `0`, and the heap's records are the example's. -/
def demoOk : Bool :=
  let run := demoRun realHash
  let mem := cellsHeap run.2
  checkRun gigacircuitSparseRamShardBook mem realSpongeB 6 run.1 && run.1.record.region == 0#64 &&
    run.1.record.status == 0#64 && (shardDict mem).map (·.slot) == demoSlots && (shardOps mem).map OpRec.toOp == demoOps

#guard demoOk

/-- What the guard above evaluates: the hypotheses of `shardBook_sound_real` hold of an arena whose
records decode to the example's slots and ops. -/
theorem demo_runs (h : demoOk = true) : ∃ (mem : Heap) (r : SRec),
    BookSem gigacircuitSparseRamShardBook mem
      (fun io => PanZk.Zkvm.SemVmLinks.SpongeReal 12 0x1F io ∨ PanZk.Zkvm.SemVmLinks.PermReal 12 io) r ∧
    r.region = 0#64 ∧ r.status = 0#64 ∧ (shardDict mem).map (·.slot) = demoSlots ∧
    (shardOps mem).map OpRec.toOp = demoOps := by
  simp only [demoOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨_, _, checkRun_sound _ _ realSpongeB _ realSpongeB_sound 6 _ h1, h2, h3, h4, h5⟩

#assert_std_axioms run_eqs region_satisfies opRowOk_of_words opRow_satisfies dictRow_satisfies entry_satisfies
  shardCheck_of_rows shardBook_sound shardBook_sound_real checkRun_sound demo_runs

end PanZk.Zkvm.GigacircuitSparseRam
