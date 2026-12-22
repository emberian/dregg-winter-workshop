import PanZk.Zkvm.TransparentRun
import Dsig.Tactics.StdAxioms

/-! # The compiled operations of a verifier program mean the program

`TransparentRun.compileOps ncarry prog` is the operation list of the region
that runs the straight-line verifier program `prog`. This file proves that the
region's meaning (`SemVmRefine.evalSrc`) is the program's (`accepts`):

* `compiled_run_accepts`: for every program whose stream indices name lane
  inputs (`wellFormed`), every heap and every lane input, a run of the compiled
  operations that ends with status `0` and whose logged reads are the heap's
  implies `accepts prog` on the streams the heap holds at the lane's pointers.
* `runSrc_ops`, `runSrc_ncarry`, `runSrc_regionId`: `runSrc` is a region with
  exactly those operations.
* `runs_accepts`: the same statement for a record of a book
  (`SemVmRefine.Runs`) whose region is `runSrc`.

The proof follows the compiled operations one program step at a time
(`compileOp_sound`): a step appends `VOp.words` word values, leaves the lane's
inputs and constant one in place, never clears a nonzero status and only
extends the log; when the status after it is `0` and the log is the heap's, the
field values equal the reference values and the step's check holds. -/

namespace PanZk.Zkvm.TransparentRun

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.BinExtVole (limbOf coord ext_coord coord_zero)
open Dsig.Piop Dsig.BinField

set_option autoImplicit false

/-! ## The evaluator on single operations -/

theorem estepX_const (es : ESt) (xs : List BinExt320) (c : BitVec 64) :
    estepX (es, xs) (.const c) = (es.pushAll [c], xs) := rfl

theorem estepX_add (es : ESt) (xs : List BinExt320) (a b : Nat) :
    estepX (es, xs) (.add a b) = (es.pushAll [es.v a + es.v b], xs) := rfl

theorem estepX_or (es : ESt) (xs : List BinExt320) (a b : Nat) :
    estepX (es, xs) (.or a b) = (es.pushAll [es.v a ||| es.v b], xs) := rfl

theorem estepX_xor (es : ESt) (xs : List BinExt320) (a b : Nat) :
    estepX (es, xs) (.xor a b) = (es.pushAll [es.v a ^^^ es.v b], xs) := rfl

theorem estepX_neZero (es : ESt) (xs : List BinExt320) (a : Nat) :
    estepX (es, xs) (.neZero a) = (es.pushAll [maskOf (decide (es.v a ≠ 0#64))], xs) := rfl

theorem estepX_trap (es : ESt) (xs : List BinExt320) (c : Nat) :
    estepX (es, xs) (.trap c) = (trapOp (es.runs (es.v c)) es, xs) := rfl

theorem estepX_consRead (es : ESt) (xs : List BinExt320) (c p : Nat) :
    estepX (es, xs) (.consRead c p) = (readOp (es.runs (es.v c)) (es.v p) es, xs) := rfl

theorem estepX_extFromWords (es : ESt) (xs : List BinExt320) (ws : List Nat) :
    estepX (es, xs) (.extFromWords ws) =
      (es, xs ++ [BinExt320.ofWords ((ws.map es.v).getD 0 0#64).toNat ((ws.map es.v).getD 1 0#64).toNat
        ((ws.map es.v).getD 2 0#64).toNat ((ws.map es.v).getD 3 0#64).toNat ((ws.map es.v).getD 4 0#64).toNat]) :=
  rfl

theorem estepX_extToWords (es : ESt) (xs : List BinExt320) (a : Nat) :
    estepX (es, xs) (.extToWords a) = (es.pushAll (limbs (xv xs a)), xs) := rfl

theorem pushAll_pushAll (es : ESt) (L M : List (BitVec 64)) :
    (es.pushAll L).pushAll M = es.pushAll (L ++ M) := by
  simp only [ESt.pushAll, List.append_assoc]

theorem pushAll_status (es : ESt) (L : List (BitVec 64)) : (es.pushAll L).status = es.status := rfl

theorem pushAll_log (es : ESt) (L : List (BitVec 64)) : (es.pushAll L).log = es.log := rfl

theorem pushAll_vals (es : ESt) (L : List (BitVec 64)) : (es.pushAll L).vals = es.vals ++ L := rfl

theorem v_pushAll_old (es : ESt) (L : List (BitVec 64)) (i : Nat) (h : i < es.vals.length) :
    (es.pushAll L).v i = es.v i := by
  simp only [ESt.v, ESt.pushAll, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem v_pushAll_new (es : ESt) (L : List (BitVec 64)) (k : Nat) :
    (es.pushAll L).v (es.vals.length + k) = L.getD k 0#64 := by
  simp only [ESt.v, ESt.pushAll, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem v_pushAll_len (es : ESt) (L : List (BitVec 64)) :
    (es.pushAll L).v es.vals.length = L.getD 0 0#64 := v_pushAll_new es L 0

theorem v_of_vals (e : ESt) (V L : List (BitVec 64)) (h : e.vals = V ++ L) (k : Nat) :
    e.v (V.length + k) = L.getD k 0#64 := by
  simp only [ESt.v, h, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

/-- A state whose values end in `L` is the state without them, extended by `L`. -/
theorem eq_pushAll_of_vals (e : ESt) (V L : List (BitVec 64)) (h : e.vals = V ++ L) :
    e = ({ e with vals := V } : ESt).pushAll L := by
  cases e
  simp only [ESt.pushAll] at h ⊢
  subst h
  rfl

theorem maskOf_bit0 (b : Bool) : (maskOf b).getLsbD 0 = b := by
  cases b <;> decide

theorem runs_one (es : ESt) : es.runs 1#64 = decide (es.status = 0#64) := by
  simp only [ESt.runs, show (1#64).getLsbD 0 = true by decide, Bool.and_true]

theorem trapOp_vals (en : Bool) (es : ESt) : (trapOp en es).vals = es.vals := by
  cases en <;> rfl

theorem trapOp_log (en : Bool) (es : ESt) : (trapOp en es).log = es.log := by
  cases en <;> rfl

/-- A trap that leaves the status `0` did not fire, and the status was `0`. -/
theorem trapOp_status_zero (en : Bool) (es : ESt) (h : (trapOp en es).status = 0#64) :
    en = false ∧ es.status = 0#64 := by
  cases en
  · exact ⟨rfl, h⟩
  · have h2 : (2#64 : BitVec 64) ≠ 0#64 := by decide
    exact absurd h h2

/-! ## Field values and their limbs -/

theorem limbs_eq (x : BinExt320) :
    limbs x = [BitVec.ofNat 64 (limbOf x 0), BitVec.ofNat 64 (limbOf x 1), BitVec.ofNat 64 (limbOf x 2),
      BitVec.ofNat 64 (limbOf x 3), BitVec.ofNat 64 (limbOf x 4)] := rfl

/-- A field value whose five limbs are zero is zero. -/
theorem eq_zero_of_limbs (x : BinExt320) (h : ∀ k < 5, BitVec.ofNat 64 (limbOf x k) = 0#64) : x = 0 := by
  apply ext_coord
  intro c hc
  rw [coord_zero]
  unfold coord
  have hk : c / 64 < 5 := by omega
  have hlt : limbOf x (c / 64) < 2 ^ 64 := (x.1.getD (c / 64) CommRingOps.zero).isLt
  have h0 : limbOf x (c / 64) = 0 := by
    have := congrArg BitVec.toNat (h _ hk)
    simpa [Nat.mod_eq_of_lt hlt] using this
  rw [h0]
  exact Nat.zero_testBit _

/-! ## Streams of a heap -/

/-- The streams at the cell pointers `base`. -/
def baseStreams (heap : BitVec 64 → BitVec 64 × BitVec 64) (base : Nat → BitVec 64) : Streams :=
  fun s w => heapStream heap (base s) w

theorem heapStream_even (heap : BitVec 64 → BitVec 64 × BitVec 64) (b : BitVec 64) (c : Nat) :
    heapStream heap b (2 * c) = (heap (b + BitVec.ofNat 64 c)).1 := by
  simp only [heapStream, Nat.mul_mod_right, ite_true, Nat.mul_div_cancel_left c (by decide : 0 < 2)]

theorem heapStream_odd (heap : BitVec 64 → BitVec 64 × BitVec 64) (b : BitVec 64) (c : Nat) :
    heapStream heap b (2 * c + 1) = (heap (b + BitVec.ofNat 64 c)).2 := by
  simp only [heapStream, show (2 * c + 1) % 2 = 1 by omega, show (2 * c + 1) / 2 = c by omega,
    show ¬ (1 = 0) by decide, ite_false]

/-- The field value at a word offset of a heap stream, by the offset's parity. -/
theorem extAt_heap (heap : BitVec 64 → BitVec 64 × BitVec 64) (base : Nat → BitVec 64) (s off : Nat) :
    extAt (baseStreams heap base) s off =
      if off % 2 = 0 then
        BinExt320.ofWords (heap (base s + BitVec.ofNat 64 (off / 2))).1.toNat
          (heap (base s + BitVec.ofNat 64 (off / 2))).2.toNat
          (heap (base s + BitVec.ofNat 64 (off / 2 + 1))).1.toNat
          (heap (base s + BitVec.ofNat 64 (off / 2 + 1))).2.toNat
          (heap (base s + BitVec.ofNat 64 (off / 2 + 2))).1.toNat
      else
        BinExt320.ofWords (heap (base s + BitVec.ofNat 64 (off / 2))).2.toNat
          (heap (base s + BitVec.ofNat 64 (off / 2 + 1))).1.toNat
          (heap (base s + BitVec.ofNat 64 (off / 2 + 1))).2.toNat
          (heap (base s + BitVec.ofNat 64 (off / 2 + 2))).1.toNat
          (heap (base s + BitVec.ofNat 64 (off / 2 + 2))).2.toNat := by
  obtain hr | hr := Nat.mod_two_eq_zero_or_one off
  · obtain ⟨c, rfl⟩ : ∃ c, off = 2 * c := ⟨off / 2, by omega⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hr), Nat.mul_div_cancel_left c (by decide : 0 < 2)]
    simp only [extAt_bin320, baseStreams]
    rw [show 2 * c + 2 = 2 * (c + 1) by omega, show 2 * c + 3 = 2 * (c + 1) + 1 by omega,
      show 2 * c + 4 = 2 * (c + 2) by omega]
    simp only [heapStream_even, heapStream_odd]
  · obtain ⟨c, rfl⟩ : ∃ c, off = 2 * c + 1 := ⟨off / 2, by omega⟩
    have hne : ¬ ((2 * c + 1) % 2 = 0) := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne), show (2 * c + 1) / 2 = c by omega]
    simp only [extAt_bin320, baseStreams]
    rw [show 2 * c + 1 + 1 = 2 * (c + 1) by omega, show 2 * c + 1 + 2 = 2 * (c + 1) + 1 by omega,
      show 2 * c + 1 + 3 = 2 * (c + 2) by omega, show 2 * c + 1 + 4 = 2 * (c + 2) + 1 by omega]
    simp only [heapStream_even, heapStream_odd]

/-! ## The lane's fixed values -/

/-- The lane's constant one is value `one`, and value `s < one` is `base s`. -/
def Pre (one : Nat) (base : Nat → BitVec 64) (es : ESt) : Prop :=
  one < es.vals.length ∧ es.v one = 1#64 ∧ ∀ s < one, es.v s = base s

theorem Pre.ext {one : Nat} {base : Nat → BitVec 64} {es es' : ESt} (L : List (BitVec 64))
    (h : Pre one base es) (hv : es'.vals = es.vals ++ L) : Pre one base es' := by
  obtain ⟨h1, hone, hb⟩ := h
  have key : ∀ i < es.vals.length, es'.v i = es.v i := fun i hi => by
    simp only [ESt.v, hv, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  refine ⟨by rw [hv, List.length_append]; omega, (key one h1).trans hone, fun s hs => ?_⟩
  exact (key s (by omega)).trans (hb s hs)

/-! ## Reading a cell -/

/-- The three operations of a cell read append the offset, the cell pointer and
the reply's two words; with status `0` and a log the heap allows, the two words
are the cell's. -/
theorem readCell_fold (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (one : Nat) (base : Nat → BitVec 64) (es : ESt) (xs : List BinExt320) (s c nw : Nat)
    (hnw : es.vals.length = nw) (hpre : Pre one base es) (hs : s < one) :
    ∃ (es' : ESt) (w0 w1 : BitVec 64),
      (readCellOps one s c nw).foldl estepX (es, xs) = (es', xs) ∧
      es'.vals = es.vals ++ [BitVec.ofNat 64 c, base s + BitVec.ofNat 64 c, w0, w1] ∧
      es'.status = es.status ∧ es.log <+: es'.log ∧
      (es.status = 0#64 → (∀ q ∈ es'.log, ReplyOk heap sponge q) →
        w0 = (heap (base s + BitVec.ofNat 64 c)).1 ∧ w1 = (heap (base s + BitVec.ofNat 64 c)).2) := by
  subst hnw
  obtain ⟨h1, hone, hb⟩ := hpre
  have hsv := hb s hs
  have hs' : s < es.vals.length := by omega
  have hfold : (readCellOps one s c es.vals.length).foldl estepX (es, xs) =
      (readOp (decide (es.status = 0#64)) (base s + BitVec.ofNat 64 c)
        (es.pushAll [BitVec.ofNat 64 c, base s + BitVec.ofNat 64 c]), xs) := by
    simp only [readCellOps, List.foldl_cons, List.foldl_nil, estepX_const, estepX_add, estepX_consRead,
      pushAll_pushAll, v_pushAll_old _ _ _ hs', v_pushAll_old _ _ _ h1, v_pushAll_len, v_pushAll_new,
      List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, hone, hsv, runs_one,
      pushAll_status]
    rfl
  rw [hfold]
  by_cases hst : es.status = 0#64
  · refine ⟨((es.pushAll [BitVec.ofNat 64 c, base s + BitVec.ofNat 64 c]).ask
        (.read (base s + BitVec.ofNat 64 c))).pushAll [es.reply.getD 0 0#64, es.reply.getD 1 0#64],
      es.reply.getD 0 0#64, es.reply.getD 1 0#64, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [readOp, hst, decide_true, ite_true]
      rfl
    · simp only [ESt.pushAll, ESt.ask, List.append_assoc, List.cons_append, List.nil_append]
    · rfl
    · exact ⟨[(.read (base s + BitVec.ofNat 64 c), es.reply)], rfl⟩
    · intro _ hlog
      have hr : es.reply = [(heap (base s + BitVec.ofNat 64 c)).1, (heap (base s + BitVec.ofNat 64 c)).2] :=
        hlog (.read (base s + BitVec.ofNat 64 c), es.reply)
          (show (Query.read (base s + BitVec.ofNat 64 c), es.reply) ∈
              es.log ++ [(Query.read (base s + BitVec.ofNat 64 c), es.reply)] from
            List.mem_append_right _ (List.mem_singleton.mpr rfl))
      rw [hr]
      exact ⟨rfl, rfl⟩
  · refine ⟨(es.pushAll [BitVec.ofNat 64 c, base s + BitVec.ofNat 64 c]).pushAll [0#64, 0#64],
      0#64, 0#64, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [readOp, hst, decide_false, Bool.false_eq_true, ite_false]
    · simp only [ESt.pushAll, List.append_assoc, List.cons_append, List.nil_append]
    · rfl
    · exact ⟨[], List.append_nil _⟩
    · intro h
      exact absurd h hst

/-! ## The check tails -/

/-- The OR chain, the nonzero test and the trap of a zero check. -/
theorem zeroTail_fold (es : ESt) (xs : List BinExt320) (nw : Nat) (hnw : es.vals.length = nw)
    (l0 l1 l2 l3 l4 : BitVec 64) :
    ([.or nw (nw + 1), .or (nw + 5) (nw + 2), .or (nw + 6) (nw + 3), .or (nw + 7) (nw + 4),
        .neZero (nw + 8), .trap (nw + 9)] : List SOp).foldl estepX (es.pushAll [l0, l1, l2, l3, l4], xs) =
      (trapOp (decide (es.status = 0#64) && decide (l0 ||| l1 ||| l2 ||| l3 ||| l4 ≠ 0#64))
        (es.pushAll [l0, l1, l2, l3, l4, l0 ||| l1, l0 ||| l1 ||| l2, l0 ||| l1 ||| l2 ||| l3,
          l0 ||| l1 ||| l2 ||| l3 ||| l4, maskOf (decide (l0 ||| l1 ||| l2 ||| l3 ||| l4 ≠ 0#64))]), xs) := by
  subst hnw
  simp only [List.foldl_cons, List.foldl_nil, estepX_or, estepX_neZero, estepX_trap, pushAll_pushAll,
    v_pushAll_len, v_pushAll_new, List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ,
    ESt.runs, pushAll_status, maskOf_bit0]
  rfl

/-- The comparison of a read word with a public word, and its trap. `b` picks
the cell's half. -/
theorem wordTail_fold (es : ESt) (xs : List BinExt320) (nw : Nat) (hnw : es.vals.length = nw)
    (c0 p w0 w1 w : BitVec 64) (b : Nat) (hb : b < 2) :
    ([.const w, .xor (nw + 2 + b) (nw + 4), .neZero (nw + 5), .trap (nw + 6)] : List SOp).foldl estepX
        (es.pushAll [c0, p, w0, w1], xs) =
      (trapOp (decide (es.status = 0#64) && decide ([w0, w1].getD b 0#64 ^^^ w ≠ 0#64))
        (es.pushAll [c0, p, w0, w1, w, [w0, w1].getD b 0#64 ^^^ w,
          maskOf (decide ([w0, w1].getD b 0#64 ^^^ w ≠ 0#64))]), xs) := by
  subst hnw
  obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  all_goals
    simp only [List.foldl_cons, List.foldl_nil, estepX_const, estepX_xor, estepX_neZero, estepX_trap,
      pushAll_pushAll, Nat.add_assoc, Nat.reduceAdd, Nat.add_zero, v_pushAll_new, List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ,
      ESt.runs, pushAll_status, maskOf_bit0]
    rfl

/-- The field value an input step takes from three read cells. `b` is the
parity of its word offset. -/
theorem inputTail (e : ESt) (xs : List BinExt320) (V : List (BitVec 64))
    (c0 p0 a0 a1 c1 p1 b0 b1 c2 p2 d0 d1 : BitVec 64)
    (hv : e.vals = V ++ [c0, p0, a0, a1, c1, p1, b0, b1, c2, p2, d0, d1]) (b : Nat) (hb : b < 2) :
    estepX (e, xs) (.extFromWords
        (([V.length + 2, V.length + 3, V.length + 6, V.length + 7, V.length + 10, V.length + 11].drop b).take 5)) =
      (e, xs ++ [if b = 0 then BinExt320.ofWords a0.toNat a1.toNat b0.toNat b1.toNat d0.toNat
        else BinExt320.ofWords a1.toNat b0.toNat b1.toNat d0.toNat d1.toNat]) := by
  obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  all_goals
    simp only [estepX_extFromWords, List.drop, List.take, List.map, v_of_vals e _ _ hv, List.getD_cons_zero,
      List.getD_cons_succ]
    rfl

/-! ## One program step -/

/-- **One step.** The compiled operations of `op`, run from a state holding the
lane's fixed values: they append `op.words` values and keep the fixed values;
if the status after them is `0` and the log is the heap's, the same held before
them, and from equal field values the reference step's check holds and the
field values stay equal. -/
theorem compileOp_sound (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (one : Nat) (base : Nat → BitVec 64) (op : VOp bin320) (es : ESt) (xs : List BinExt320) (vst : VSt bin320)
    (hwf : VOp.wf one op = true) (hpre : Pre one base es) :
    (((compileOp one es.vals.length op).foldl estepX (es, xs)).1.vals.length = es.vals.length + op.words) ∧
    Pre one base ((compileOp one es.vals.length op).foldl estepX (es, xs)).1 ∧
    (((compileOp one es.vals.length op).foldl estepX (es, xs)).1.status = 0#64 →
      (∀ q ∈ ((compileOp one es.vals.length op).foldl estepX (es, xs)).1.log, ReplyOk heap sponge q) →
      es.status = 0#64 ∧ (∀ q ∈ es.log, ReplyOk heap sponge q) ∧
      (vst.ok = true → xs = vst.regs →
        (vstep (baseStreams heap base) vst op).ok = true ∧
        ((compileOp one es.vals.length op).foldl estepX (es, xs)).2 =
          (vstep (baseStreams heap base) vst op).regs)) := by
  cases op with
  | const c =>
    refine ⟨rfl, hpre, fun hst hlog => ⟨hst, hlog, fun hok hxs => ⟨hok, ?_⟩⟩⟩
    subst hxs
    rfl
  | lin c ts =>
    refine ⟨rfl, hpre, fun hst hlog => ⟨hst, hlog, fun hok hxs => ⟨hok, ?_⟩⟩⟩
    subst hxs
    show vst.regs ++ [(ts.map fun t => (t.1, 0, t.2)).foldl _ c] = vst.regs ++ [_]
    rw [List.foldl_map]
    rfl
  | mul a b =>
    refine ⟨rfl, hpre, fun hst hlog => ⟨hst, hlog, fun hok hxs => ⟨hok, ?_⟩⟩⟩
    subst hxs
    rfl
  | zero a =>
    have hfold : (compileOp one es.vals.length (.zero a)).foldl estepX (es, xs) =
        (trapOp (decide (es.status = 0#64) && decide
            (BitVec.ofNat 64 (limbOf (xv xs a) 0) ||| BitVec.ofNat 64 (limbOf (xv xs a) 1) |||
              BitVec.ofNat 64 (limbOf (xv xs a) 2) ||| BitVec.ofNat 64 (limbOf (xv xs a) 3) |||
              BitVec.ofNat 64 (limbOf (xv xs a) 4) ≠ 0#64))
          (es.pushAll [BitVec.ofNat 64 (limbOf (xv xs a) 0), BitVec.ofNat 64 (limbOf (xv xs a) 1),
            BitVec.ofNat 64 (limbOf (xv xs a) 2), BitVec.ofNat 64 (limbOf (xv xs a) 3),
            BitVec.ofNat 64 (limbOf (xv xs a) 4),
            BitVec.ofNat 64 (limbOf (xv xs a) 0) ||| BitVec.ofNat 64 (limbOf (xv xs a) 1),
            BitVec.ofNat 64 (limbOf (xv xs a) 0) ||| BitVec.ofNat 64 (limbOf (xv xs a) 1) |||
              BitVec.ofNat 64 (limbOf (xv xs a) 2),
            BitVec.ofNat 64 (limbOf (xv xs a) 0) ||| BitVec.ofNat 64 (limbOf (xv xs a) 1) |||
              BitVec.ofNat 64 (limbOf (xv xs a) 2) ||| BitVec.ofNat 64 (limbOf (xv xs a) 3),
            BitVec.ofNat 64 (limbOf (xv xs a) 0) ||| BitVec.ofNat 64 (limbOf (xv xs a) 1) |||
              BitVec.ofNat 64 (limbOf (xv xs a) 2) ||| BitVec.ofNat 64 (limbOf (xv xs a) 3) |||
              BitVec.ofNat 64 (limbOf (xv xs a) 4),
            maskOf (decide
              (BitVec.ofNat 64 (limbOf (xv xs a) 0) ||| BitVec.ofNat 64 (limbOf (xv xs a) 1) |||
                BitVec.ofNat 64 (limbOf (xv xs a) 2) ||| BitVec.ofNat 64 (limbOf (xv xs a) 3) |||
                BitVec.ofNat 64 (limbOf (xv xs a) 4) ≠ 0#64))]), xs) := by
      simp only [compileOp, List.foldl_cons, estepX_extToWords, limbs_eq]
      exact zeroTail_fold es xs es.vals.length rfl _ _ _ _ _
    rw [hfold]
    refine ⟨?_, ?_, ?_⟩
    · simp only [trapOp_vals, pushAll_vals, List.length_append, List.length_cons, List.length_nil, VOp.words]
    · exact hpre.ext _ (by rw [trapOp_vals, pushAll_vals])
    · intro hst hlog
      obtain ⟨hen, hst0⟩ := trapOp_status_zero _ _ hst
      rw [pushAll_status] at hst0
      rw [trapOp_log, pushAll_log] at hlog
      refine ⟨hst0, hlog, fun hok hxs => ⟨?_, hxs⟩⟩
      subst hxs
      simp only [hst0, decide_true, Bool.true_and, decide_eq_false_iff_not, Decidable.not_not] at hen
      obtain ⟨h0123, h4⟩ := BitVec.or_eq_zero_iff.mp hen
      obtain ⟨h012, h3⟩ := BitVec.or_eq_zero_iff.mp h0123
      obtain ⟨h01, h2⟩ := BitVec.or_eq_zero_iff.mp h012
      obtain ⟨h0, h1⟩ := BitVec.or_eq_zero_iff.mp h01
      have hx : xv vst.regs a = 0 := eq_zero_of_limbs _ fun k hk => by
        obtain rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
        all_goals assumption
      show (vst.ok && decide (vst.x a = 0)) = true
      rw [hok, Bool.true_and, decide_eq_true_eq]
      exact hx
  | word s off w =>
    have hs : s < one := of_decide_eq_true hwf
    obtain ⟨es1, w0, w1, hf1, hv1, hst1, hlog1, hrd1⟩ :=
      readCell_fold heap sponge one base es xs s (off / 2) es.vals.length rfl hpre hs
    have he1 := eq_pushAll_of_vals es1 _ _ hv1
    have hfold : (compileOp one es.vals.length (.word s off w)).foldl estepX (es, xs) =
        (trapOp (decide (es1.status = 0#64) && decide ([w0, w1].getD (off % 2) 0#64 ^^^ w ≠ 0#64))
          (({ es1 with vals := es.vals } : ESt).pushAll
            [BitVec.ofNat 64 (off / 2), base s + BitVec.ofNat 64 (off / 2), w0, w1, w,
              [w0, w1].getD (off % 2) 0#64 ^^^ w,
              maskOf (decide ([w0, w1].getD (off % 2) 0#64 ^^^ w ≠ 0#64))]), xs) := by
      simp only [compileOp, List.foldl_append, hf1]
      refine Eq.trans (congrArg (fun e => List.foldl estepX (e, xs) _) he1) ?_
      exact wordTail_fold ({ es1 with vals := es.vals } : ESt) xs es.vals.length rfl _ _ w0 w1 w (off % 2)
        (Nat.mod_lt _ (by decide))
    rw [hfold]
    refine ⟨?_, ?_, ?_⟩
    · simp only [trapOp_vals, pushAll_vals, List.length_append, List.length_cons, List.length_nil, VOp.words]
    · exact hpre.ext _ (by rw [trapOp_vals, pushAll_vals])
    · intro hst hlog
      obtain ⟨hen, hst0⟩ := trapOp_status_zero _ _ hst
      rw [pushAll_status] at hst0
      rw [trapOp_log, pushAll_log] at hlog
      change es1.status = 0#64 at hst0
      change ∀ q ∈ es1.log, ReplyOk heap sponge q at hlog
      have hes : es.status = 0#64 := hst1 ▸ hst0
      refine ⟨hes, fun q hq => hlog q (hlog1.subset hq), fun hok hxs => ⟨?_, hxs⟩⟩
      obtain ⟨hw0, hw1⟩ := hrd1 hes hlog
      have hen' : [w0, w1].getD (off % 2) 0#64 ^^^ w = 0#64 := by
        have h : (decide (es1.status = 0#64) &&
            decide ([w0, w1].getD (off % 2) 0#64 ^^^ w ≠ 0#64)) = false := hen
        simpa only [hst0, decide_true, Bool.true_and, decide_eq_false_iff_not, Decidable.not_not] using h
      have hword : baseStreams heap base s off = w := by
        rw [← BitVec.xor_eq_zero_iff.mp hen']
        obtain hr | hr := Nat.mod_two_eq_zero_or_one off
        · have hoff : off = 2 * (off / 2) := by omega
          rw [hr, hw0]
          show heapStream heap (base s) off = _
          rw [hoff, heapStream_even, ← hoff]
          rfl
        · have hoff : off = 2 * (off / 2) + 1 := by omega
          rw [hr, hw1]
          show heapStream heap (base s) off = _
          rw [hoff, heapStream_odd, ← hoff]
          rfl
      show (vst.ok && decide (baseStreams heap base s off = w)) = true
      rw [hok, Bool.true_and, decide_eq_true_eq]
      exact hword
  | input s off =>
    have hs : s < one := of_decide_eq_true hwf
    obtain ⟨es1, a0, a1, hf1, hv1, hst1, hlog1, hrd1⟩ :=
      readCell_fold heap sponge one base es xs s (off / 2) es.vals.length rfl hpre hs
    have hpre1 : Pre one base es1 := hpre.ext _ hv1
    have hlen1 : es1.vals.length = es.vals.length + 4 := by
      rw [hv1]
      simp only [List.length_append, List.length_cons, List.length_nil]
    obtain ⟨es2, b0, b1, hf2, hv2, hst2, hlog2, hrd2⟩ :=
      readCell_fold heap sponge one base es1 xs s (off / 2 + 1) (es.vals.length + 4) hlen1 hpre1 hs
    have hpre2 : Pre one base es2 := hpre1.ext _ hv2
    have hlen2 : es2.vals.length = es.vals.length + 8 := by
      rw [hv2, hv1]
      simp only [List.length_append, List.length_cons, List.length_nil]
    obtain ⟨es3, d0, d1, hf3, hv3, hst3, hlog3, hrd3⟩ :=
      readCell_fold heap sponge one base es2 xs s (off / 2 + 2) (es.vals.length + 8) hlen2 hpre2 hs
    have hv : es3.vals = es.vals ++ [BitVec.ofNat 64 (off / 2), base s + BitVec.ofNat 64 (off / 2), a0, a1,
        BitVec.ofNat 64 (off / 2 + 1), base s + BitVec.ofNat 64 (off / 2 + 1), b0, b1,
        BitVec.ofNat 64 (off / 2 + 2), base s + BitVec.ofNat 64 (off / 2 + 2), d0, d1] := by
      rw [hv3, hv2, hv1]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hfold : (compileOp one es.vals.length (.input s off)).foldl estepX (es, xs) =
        (es3, xs ++ [if off % 2 = 0 then BinExt320.ofWords a0.toNat a1.toNat b0.toNat b1.toNat d0.toNat
          else BinExt320.ofWords a1.toNat b0.toNat b1.toNat d0.toNat d1.toNat]) := by
      simp only [compileOp, List.foldl_append, hf1, hf2, hf3, List.foldl_cons, List.foldl_nil]
      exact inputTail es3 xs es.vals _ _ a0 a1 _ _ b0 b1 _ _ d0 d1 hv (off % 2) (Nat.mod_lt _ (by decide))
    rw [hfold]
    refine ⟨?_, hpre.ext _ hv, ?_⟩
    · show es3.vals.length = _
      rw [hv]
      simp only [List.length_append, List.length_cons, List.length_nil, VOp.words]
    · intro hst hlog
      change es3.status = 0#64 at hst
      change ∀ q ∈ es3.log, ReplyOk heap sponge q at hlog
      have hes2 : es2.status = 0#64 := hst3 ▸ hst
      have hes1 : es1.status = 0#64 := hst2 ▸ hes2
      have hes : es.status = 0#64 := hst1 ▸ hes1
      have hl2 : ∀ q ∈ es2.log, ReplyOk heap sponge q := fun q hq => hlog q (hlog3.subset hq)
      have hl1 : ∀ q ∈ es1.log, ReplyOk heap sponge q := fun q hq => hl2 q (hlog2.subset hq)
      refine ⟨hes, fun q hq => hl1 q (hlog1.subset hq), fun hok hxs => ⟨hok, ?_⟩⟩
      obtain ⟨ha0, ha1⟩ := hrd1 hes hl1
      obtain ⟨hb0, hb1⟩ := hrd2 hes1 hl2
      obtain ⟨hd0, hd1⟩ := hrd3 hes2 hlog
      subst hxs ha0 ha1 hb0 hb1 hd0 hd1
      show vst.regs ++ [_] = vst.regs ++ [extAt (baseStreams heap base) s off]
      rw [extAt_heap]

/-- **The compiled steps.** Run from a state holding the lane's fixed values,
with `nw` the number of its values: if the status after them is `0` and the log
is the heap's, the same held before them, and from equal field values with
every earlier check holding, every check of `prog` holds. -/
theorem compileFrom_sound (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (one : Nat) (base : Nat → BitVec 64) :
    ∀ (prog : List (VOp bin320)) (es : ESt) (xs : List BinExt320) (vst : VSt bin320),
      prog.all (VOp.wf one) = true → Pre one base es →
      ((compileFrom one es.vals.length prog).foldl estepX (es, xs)).1.status = 0#64 →
      (∀ q ∈ ((compileFrom one es.vals.length prog).foldl estepX (es, xs)).1.log, ReplyOk heap sponge q) →
      es.status = 0#64 ∧ (∀ q ∈ es.log, ReplyOk heap sponge q) ∧
        (vst.ok = true → xs = vst.regs → (prog.foldl (vstep (baseStreams heap base)) vst).ok = true)
  | [], _, _, _, _, _, hst, hlog => ⟨hst, hlog, fun hok _ => hok⟩
  | op :: rest, es, xs, vst, hwf, hpre, hst, hlog => by
    rw [List.all_cons, Bool.and_eq_true] at hwf
    obtain ⟨hlen, hpre1, hcond⟩ := compileOp_sound heap sponge one base op es xs vst hwf.1 hpre
    simp only [compileFrom, List.foldl_append] at hst hlog
    rw [← hlen] at hst hlog
    obtain ⟨hst1, hlog1, hrest⟩ := compileFrom_sound heap sponge one base rest _ _
      (vstep (baseStreams heap base) vst op) hwf.2 hpre1 hst hlog
    obtain ⟨hst0, hlog0, hstep⟩ := hcond hst1 hlog1
    exact ⟨hst0, hlog0, fun hok hxs => hrest (hstep hok hxs).1 (hstep hok hxs).2⟩

/-! ## The region -/

/-- **The compiled operations mean the program.** For every verifier program
`prog` whose stream indices name lane inputs, every heap and every lane input:
if the region's operations are `compileOps src.ncarry prog`, its run ends with
status `0`, and every logged query is answered as the heap and the sponge allow,
then every check of `prog` holds on the streams the heap holds at the lane's
pointers.

`hops` is `runSrc_ops` for the region `runSrc`; `hwf` is decided by the emitter
on the program it emits; `hcs`, `hstatus` and `hreplies` are the content of
`SemVmRefine.Runs` for the lane's record (`runs_accepts`), which
`SemVmRefine.book_sound` gives for every enabled lane of an accepted trace. -/
theorem compiled_run_accepts (prog : List (VOp bin320)) (src : SemSrc)
    (hops : src.ops = compileOps src.ncarry prog) (hwf : wellFormed src.ncarry prog = true)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (a0 a1 fuelIn : BitVec 64) (cs : List (BitVec 64)) (rs : List Reply)
    (hcs : cs.length = src.ncarry)
    (hstatus : (evalSrc src a0 a1 fuelIn cs rs).status = 0#64)
    (hreplies : ∀ q ∈ (evalSrc src a0 a1 fuelIn cs rs).log, ReplyOk heap sponge q) :
    accepts prog (laneStreams heap a0 a1 cs) := by
  have hl : (einit src a0 a1 fuelIn cs rs).vals.length = 2 + src.ncarry := by
    show ([a0, a1] ++ cs).length = _
    rw [List.length_append, hcs]
    rfl
  have hlen : ((einit src a0 a1 fuelIn cs rs).pushAll [1#64]).vals.length = 3 + src.ncarry := by
    rw [pushAll_vals, List.length_append, hl]
    show 2 + src.ncarry + 1 = _
    omega
  have hinit : src.ops.foldl estepX (einit src a0 a1 fuelIn cs rs, []) =
      (compileFrom (2 + src.ncarry) ((einit src a0 a1 fuelIn cs rs).pushAll [1#64]).vals.length prog).foldl estepX
        ((einit src a0 a1 fuelIn cs rs).pushAll [1#64], []) := by
    rw [hops, hlen]
    rfl
  have hpre : Pre (2 + src.ncarry) (fun s => ([a0, a1] ++ cs).getD s 0#64)
      ((einit src a0 a1 fuelIn cs rs).pushAll [1#64]) := by
    refine ⟨by rw [hlen]; omega, ?_, fun s hs => ?_⟩
    · rw [← hl]
      exact v_pushAll_len _ _
    · exact v_pushAll_old _ _ s (by rw [hl]; exact hs)
  have hst : ((compileFrom (2 + src.ncarry) ((einit src a0 a1 fuelIn cs rs).pushAll [1#64]).vals.length
      prog).foldl estepX ((einit src a0 a1 fuelIn cs rs).pushAll [1#64], [])).1.status = 0#64 := by
    rw [← hinit]
    exact hstatus
  have hlog : ∀ q ∈ ((compileFrom (2 + src.ncarry) ((einit src a0 a1 fuelIn cs rs).pushAll [1#64]).vals.length
      prog).foldl estepX ((einit src a0 a1 fuelIn cs rs).pushAll [1#64], [])).1.log, ReplyOk heap sponge q := by
    rw [← hinit]
    exact hreplies
  exact (compileFrom_sound heap sponge _ _ prog _ [] ⟨[], true⟩ hwf hpre hst hlog).2.2 rfl rfl

/-! ## `runSrc` -/

theorem regionC_ops (regionId : Nat) (name : String) (cost ncarry : Nat) (body : SP Nat) :
    (SP.regionC regionId name cost ncarry body).ops =
      (body.run { nvals := 2 + ncarry, nexts := 0, ops := [] }).2.ops.reverse := by
  unfold SP.regionC
  dsimp only
  split <;> rfl

theorem regionC_ncarry (regionId : Nat) (name : String) (cost ncarry : Nat) (body : SP Nat) :
    (SP.regionC regionId name cost ncarry body).ncarry = ncarry := by
  unfold SP.regionC
  dsimp only
  split <;> rfl

theorem regionC_regionId (regionId : Nat) (name : String) (cost ncarry : Nat) (body : SP Nat) :
    (SP.regionC regionId name cost ncarry body).regionId = regionId := by
  unfold SP.regionC
  dsimp only
  split <;> rfl

/-- The operations of `runSrc` are the compiled operations of its program. -/
theorem runSrc_ops (regionId : Nat) (name : String) (ncarry : Nat) (prog : List (VOp bin320)) :
    (runSrc regionId name ncarry prog).ops = compileOps ncarry prog := by
  unfold runSrc
  rw [regionC_ops]
  show ((compileOps ncarry prog).reverse ++ []).reverse = _
  rw [List.append_nil, List.reverse_reverse]

theorem runSrc_ncarry (regionId : Nat) (name : String) (ncarry : Nat) (prog : List (VOp bin320)) :
    (runSrc regionId name ncarry prog).ncarry = ncarry := regionC_ncarry ..

theorem runSrc_regionId (regionId : Nat) (name : String) (ncarry : Nat) (prog : List (VOp bin320)) :
    (runSrc regionId name ncarry prog).regionId = regionId := regionC_regionId ..

/-- **A record of the verifier region.** In a book whose sources with the
record's region id are all `runSrc regionId name ncarry prog`, a record that
runs (`SemVmRefine.Runs`) with status `0` states that every check of `prog`
holds on the streams the heap holds at the record's `arg0`, `arg1` and carried
inputs.

`hsrc` is decided on the book the emitter builds (its region ids are distinct);
`hwf` is decided by the emitter on `prog`; `hruns` is what
`SemVmRefine.book_sound` gives for every enabled lane of an accepted trace;
`hstatus` is read from the record. -/
theorem runs_accepts (b : SemBook) (regionId : Nat) (name : String) (ncarry : Nat) (prog : List (VOp bin320))
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop) (r : SRec) (calls : List SRec)
    (hsrc : ∀ src ∈ b.srcs, BitVec.ofNat 64 src.regionId = r.region → src = runSrc regionId name ncarry prog)
    (hwf : wellFormed ncarry prog = true) (hruns : Runs b heap sponge r calls) (hstatus : r.status = 0#64) :
    accepts prog (laneStreams heap r.arg0 r.arg1 r.carry) := by
  obtain ⟨src, hmem, hid, hlen, rs, _, _, hst, _, hlog⟩ := hruns
  have hsrc' := hsrc src hmem hid
  subst hsrc'
  rw [runSrc_ncarry] at hlen
  exact compiled_run_accepts prog _ (by rw [runSrc_ops, runSrc_ncarry]) (by rw [runSrc_ncarry]; exact hwf)
    heap sponge r.arg0 r.arg1 r.fuelIn r.carry rs (by rw [runSrc_ncarry]; exact hlen) (hst.trans hstatus) hlog

/-! ## Runs of `runSrc` on small programs

Status `0` is reached, and a check that does not hold ends the run with
status `2`. -/

/-- `x + x'` is zero, for `x` at words `1 .. 5` of stream 0 and `x'` at words
`0 .. 4` of stream 1. -/
private def sumProg : List (VOp bin320) :=
  [.input 0 1, .input 1 0, .lin 0 [(0, BinExt320.ofWords 1 0 0 0 0), (1, BinExt320.ofWords 1 0 0 0 0)], .zero 2]

#guard (evalSrc (runSrc 7 "t" 0 sumProg) 100#64 200#64 5#64 []
  [[9#64, 1#64], [2#64, 3#64], [4#64, 5#64], [1#64, 2#64], [3#64, 4#64], [5#64, 9#64]]).status == 0#64
#guard (evalSrc (runSrc 7 "t" 0 sumProg) 100#64 200#64 5#64 []
  [[9#64, 1#64], [2#64, 3#64], [4#64, 5#64], [1#64, 2#64], [3#64, 4#64], [6#64, 9#64]]).status == 2#64
#guard (evalSrc (runSrc 7 "t" 0 sumProg) 100#64 200#64 5#64 []
  [[9#64, 1#64], [2#64, 3#64], [4#64, 5#64], [1#64, 2#64], [3#64, 4#64], [5#64, 9#64]]).log.map (·.1) ==
  [.read 100#64, .read 101#64, .read 102#64, .read 200#64, .read 201#64, .read 202#64]
#guard (evalSrc (runSrc 7 "t" 1 [.word 2 3 7#64]) 0#64 0#64 5#64 [300#64] [[5#64, 7#64]]).status == 0#64
#guard (evalSrc (runSrc 7 "t" 1 [.word 2 3 7#64]) 0#64 0#64 5#64 [300#64] [[7#64, 5#64]]).status == 2#64
#guard (evalSrc (runSrc 7 "t" 1 [.word 2 3 7#64]) 0#64 0#64 5#64 [300#64] [[5#64, 7#64]]).log ==
  [(.read 301#64, [5#64, 7#64])]
#guard wellFormed 0 sumProg && wellFormed (F := bin320) 1 [.word 2 3 7#64] &&
  !wellFormed (F := bin320) 0 [.word 2 3 7#64]

#assert_std_axioms compileOp_sound compileFrom_sound compiled_run_accepts runSrc_ops runSrc_ncarry
  runSrc_regionId runs_accepts

end PanZk.Zkvm.TransparentRun
