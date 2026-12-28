-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonClosed
import PanZk.Zkvm.PublicHttpsJsonEmit

/-! # The bytes and blocks of an actual region 28 derivation

Both callers start with the length block (unless the quota is zero).
On reprocessing the first array byte or the delimiter after a scalar
the scanner does not emit. Every advancing step inside a capture emits its byte.
Thus the selected bytes form a contiguous interval of the input body.
-/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Json

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word Comp Asked IsComp Dg DW dwAt dgAt recAt)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.WitnessedCall (Bytes)
open PanZk.WitnessedCall.Text (streamByte streamBytes)
open PanZk.WitnessedCall.Resp (streamBytes_succ streamByte_lt)

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

variable {valid : SRec → Prop} {big : SemBook} {mem : Heap} {sp : SpongeRel} {H : Comp} {Q : Asked} {cell : Nat}

private theorem mux_small {CallOk : SRec → Prop} {V : Nat → Word} {g c : W .mask}
    {gv : Bool} {n : Nat} {es : ESt} {x y : U}
    (bx : x.id < n) (by' : y.id < n) (sx : (V x.id).toNat < 8) (sy : (V y.id).toNat < 8) :
    SemBWP mem sp CallOk V g gv n es (muxW c x y) (fun o n' _ =>
      n < n' ∧ o.id < n' ∧ (V o.id).toNat < 8) := by
  refine ⟨?_⟩
  intro len _ _ ag _ _
  let z := if (es.v c.id).getLsbD 0 then es.v x.id else es.v y.id
  change Agree V (es.push z) at ag
  have look : ∀ i < n, es.v i = V i :=
    fun i hi => ((Agree.of_extends ⟨[_], rfl⟩ ag) i (len ▸ hi)).symm
  have val : V es.vals.length = z := by
    rw [ag es.vals.length (by simp [ESt.push, ESt.pushAll])]
    simp [ESt.push, ESt.pushAll, ESt.v]
  rw [len] at val
  refine ⟨Nat.lt_succ_self n, Nat.lt_succ_self n, ?_⟩
  change (V n).toNat < 8
  rw [val]
  unfold z
  rw [look _ bx, look _ by']
  split <;> assumption

/-- This property of the actual state update is independent of which
of the mutually exclusive conditions led to the update. -/
private theorem state_bound {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask}
    {gv : Bool} {n : Nat} {es : ESt}
    {ws a b c d e f h i j k l m p q r s : W .mask}
    {state zero one two three four five six seven : U}
    (bs : state.id < n) (b0 : zero.id < n) (b1 : one.id < n) (b2 : two.id < n)
    (b3 : three.id < n) (b4 : four.id < n) (b5 : five.id < n) (b6 : six.id < n) (b7 : seven.id < n)
    (small : (V state.id).toNat < 8) (v0 : V zero.id = 0#64) (v1 : V one.id = 1#64)
    (v2 : V two.id = 2#64) (v3 : V three.id = 3#64) (v4 : V four.id = 4#64)
    (v5 : V five.id = 5#64) (v6 : V six.id = 6#64) (v7 : V seven.id = 7#64) :
    SemBWP mem sp CallOk V g gv n es
      (jsonNextStateW ws state a b c d e f h i j k l m p q r s zero one two three four five six seven)
      (fun o n' _ => n < n' ∧ o.id < n' ∧ (V o.id).toNat < 8) := by
  unfold jsonNextStateW
  have s0 : (V zero.id).toNat < 8 := by rw [v0]; decide
  have s1 : (V one.id).toNat < 8 := by rw [v1]; decide
  have s2 : (V two.id).toNat < 8 := by rw [v2]; decide
  have s3 : (V three.id).toNat < 8 := by rw [v3]; decide
  have s4 : (V four.id).toNat < 8 := by rw [v4]; decide
  have s5 : (V five.id).toNat < 8 := by rw [v5]; decide
  have s6 : (V six.id).toNat < 8 := by rw [v6]; decide
  have s7 : (V seven.id).toNat < 8 := by rw [v7]; decide
  iterate 16 (
    refine (mux_small (by omega) (by omega) (by assumption) (by assumption)).step ?_
    intro _ _ _ _ ⟨_, _, _⟩)
  refine (mux_small (by omega) (by omega) (by assumption) (by assumption)).weaken ?_
  intro _ _ _ _ ⟨_, h, e⟩
  exact ⟨by omega, h, e⟩

/-- The successful scanner invocation at the beginning of a nonempty
capture, with its caller's immutable inputs. Both depth counters agree
with the pinned path length and no earlier capture has started. -/
def StartWitness (valid : SRec → Prop)
    (h : Word × Word × Word × Word × Word × Word) (pos : Nat) : Prop :=
  ∃ y : SRec, valid y ∧ y.region = 28#64 ∧ y.status = 0#64 ∧
    header y = h ∧ y.arg0.toNat = pos ∧ pos < y.arg1.toNat ∧
    y.carry.getD 1 0#64 = 0#64 ∧ y.carry.getD 10 0#64 = 0#64 ∧
    y.carry.getD 3 0#64 = y.carry.getD 6 0#64 ∧
    y.carry.getD 4 0#64 = y.carry.getD 6 0#64

/-- At a book call, the witness retains the full BookSem derivation. -/
def StartsAt (big : SemBook) (mem : Heap) (sp : SpongeRel) :=
  StartWitness (BookSem big mem sp)

/-- The byte at this invocation begins a token. A state-zero call
that skips leading whitespace has the same depth and match counters. -/
def AtToken (mem : Heap) (valid : SRec → Prop) (x : SRec) : Prop :=
  valid x ∧ PanZk.WitnessedCall.isWs
    (streamByte mem (x.carry.getD 0 0#64) x.arg0.toNat) = false

theorem StartWitness.forget {h : Word × Word × Word × Word × Word × Word} {p : Nat}
    (s : StartWitness (AtToken mem valid) h p) : StartWitness valid h p := by
  obtain ⟨y, ⟨run, _⟩, rest⟩ := s
  exact ⟨y, run, rest⟩

private def window (found : Word) (raw body : Bytes) (here : Nat → Prop) : Prop :=
  ∃ left right : Bytes, body = left ++ raw ++ right ∧ (found = 1#64 → left = []) ∧
    (found = 0#64 → raw ≠ [] ∧ here left.length)

private theorem empty_window (found : Word) (body : Bytes) {here : Nat → Prop}
    (started : found ≠ 0#64) : window found [] body here :=
  ⟨[], body, rfl, (fun _ => rfl), fun e => (started e).elim⟩

private def receipt (valid : SRec → Prop) (mem : Heap) (H : Comp) (Q : Asked) (cell : Nat) (x : SRec) : Prop :=
  (x.carry.getD 10 0#64 = 2#64 → recAt mem (BitVec.ofNat 64 cell) = dgAt x.carry 17) ∧
  ∀ pre : Bytes, (x.carry.getD 1 0#64).toNat < 8 → x.carry.getD 10 0#64 ≠ 2#64 →
    Packing H Q (x.carry.getD 16 0#64) (x.carry.getD 15 0#64)
      (x.carry.getD 12 0#64) (x.carry.getD 13 0#64) (x.carry.getD 14 0#64)
      (dgAt x.carry 17) pre →
    pre.length ≤ x.arg0.toNat → x.arg0.toNat ≤ x.arg1.toNat →
    ∃ rest : Bytes,
      window (x.carry.getD 10 0#64) rest (streamBytes mem (x.carry.getD 0 0#64) x.arg0.toNat (x.arg1.toNat - x.arg0.toNat))
          (fun k => StartWitness (AtToken mem valid) (header x) (x.arg0.toNat + k)) ∧
      Captured H Q (x.carry.getD 16 0#64) (x.carry.getD 15 0#64)
        (recAt mem (BitVec.ofNat 64 cell)) (pre ++ rest)

private theorem begin_receipt {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask}
    {gv : Bool} {n : Nat} {es : ESt} {prog : SemM U} {x : SRec}
    (done : x.carry.getD 10 0#64 = 2#64 → recAt mem (BitVec.ofNat 64 cell) = dgAt x.carry 17)
    (go : ∀ pre : Bytes, (x.carry.getD 1 0#64).toNat < 8 → x.carry.getD 10 0#64 ≠ 2#64 →
      Packing H Q (x.carry.getD 16 0#64) (x.carry.getD 15 0#64)
        (x.carry.getD 12 0#64) (x.carry.getD 13 0#64) (x.carry.getD 14 0#64)
        (dgAt x.carry 17) pre →
      pre.length ≤ x.arg0.toNat → x.arg0.toNat ≤ x.arg1.toNat →
      SemBWP mem sp CallOk V g gv n es prog (fun _ _ _ =>
        ∃ rest : Bytes,
          window (x.carry.getD 10 0#64) rest (streamBytes mem (x.carry.getD 0 0#64) x.arg0.toNat (x.arg1.toNat - x.arg0.toNat))
          (fun k => StartWitness (AtToken mem valid) (header x) (x.arg0.toNat + k)) ∧
          Captured H Q (x.carry.getD 16 0#64) (x.carry.getD 15 0#64)
            (recAt mem (BitVec.ofNat 64 cell)) (pre ++ rest))) :
    SemBWP mem sp CallOk V g gv n es prog (fun _ _ _ => receipt valid mem H Q cell x) :=
  ⟨fun l a b d e f => ⟨done, fun pre st u p i j => (go pre st u p i j).hold l a b d e f⟩⟩

private def suffix (m : Heap) (base i j : Word) : Bytes :=
  streamBytes m base i.toNat (j.toNat - i.toNat)

private theorem progress {base i j found : Word} {pre : Bytes} {wait emit start : Bool}
    (lt : i.toNat < j.toNat) (small : pre.length ≤ i.toNat)
    (stall : wait = true → emit = false)
    (on : emit = true → start = true ∨ found = 1#64)
    (keep : found = 1#64 → wait = false → emit = true)
    (first : start = true → emit = true) {atPos : Nat → Prop}
    (hit : start = true → atPos i.toNat) :
    let b := streamByte mem base i.toNat
    let pre' := if emit then pre ++ [b] else pre
    let i' := if wait then i else i + 1#64
    pre'.length ≤ i'.toNat ∧ i'.toNat ≤ j.toNat ∧
    ∀ rest : Bytes, window (if start then 1#64 else found) rest (suffix mem base i' j) (fun k => atPos (i'.toNat + k)) →
      ∃ more : Bytes, window found more (suffix mem base i j) (fun k => atPos (i.toNat + k)) ∧ pre ++ more = pre' ++ rest := by
  have next : (i + 1#64).toNat = i.toNat + 1 := by
    have bound := j.isLt
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change i.toNat + 1 < 2^64; omega)
  have succ : suffix mem base i j = streamByte mem base i.toNat :: suffix mem base (i + 1#64) j := by
    unfold suffix
    rw [next, show j.toNat - i.toNat = (j.toNat - (i.toNat+1)) + 1 by omega, streamBytes_succ]
  cases wait
  · cases emit
    · refine ⟨by simp [next] <;> omega, by simp [next] <;> omega, ?_⟩
      rintro rest ⟨l, r, eq, _, later⟩
      refine ⟨rest, ⟨streamByte mem base i.toNat :: l, r, ?_, ?_, ?_⟩, rfl⟩
      · change suffix mem base (i + 1#64) j = _ at eq
        rw [succ, eq]; rfl
      · intro live; exact absurd (keep live rfl) (by decide)
      · intro initial
        have off : ¬start = true := fun s => absurd (first s) (by decide)
        obtain ⟨ne, e⟩ := later (by rw [ite_eq_right off, initial])
        change atPos ((i + 1#64).toNat + l.length) at e
        rw [next, Nat.add_assoc, Nat.add_comm 1] at e
        exact ⟨ne, e⟩
    · refine ⟨?_, by simp [next] <;> omega, ?_⟩
      · simp only [ite_true, Bool.false_eq_true, ite_false, List.length_append, List.length_singleton]
        omega
      rintro rest ⟨l, r, eq, left, later⟩
      have el : l = [] := left (by
        rcases on rfl with s | e
        · rw [ite_eq_left s]
        · simp [e])
      subst l
      refine ⟨streamByte mem base i.toNat :: rest, ⟨[], r, ?_, (fun _ => rfl), ?_⟩, ?_⟩
      · change suffix mem base (i + 1#64) j = _ at eq
        rw [succ, eq]; rfl
      · intro initial
        refine ⟨List.cons_ne_nil _ _, ?_⟩
        exact hit ((on rfl).resolve_right (by rw [initial]; decide))
      · simp
  · simp only [stall rfl, ite_true, Bool.false_eq_true, ite_false]
    refine ⟨small, Nat.le_of_lt lt, ?_⟩
    rintro rest ⟨l, r, eq, left, later⟩
    refine ⟨rest, ⟨l, r, eq, (fun h => left (by simp [h])), ?_⟩, rfl⟩
    intro initial
    have off : ¬start = true := fun s => absurd (first s) (by rw [stall rfl]; decide)
    exact later (by rw [ite_eq_right off, initial])

private theorem join_receipt {x c : SRec} {pre : Bytes} {wait emit finish start : Bool}
    (next : receipt valid mem H Q cell c) (lt : x.arg0.toNat < x.arg1.toNat)
    (openNow : x.carry.getD 10 0#64 ≠ 2#64)
    (small : pre.length ≤ x.arg0.toNat)
    (stall : wait = true → emit = false)
    (on : emit = true → start = true ∨ x.carry.getD 10 0#64 = 1#64)
    (keep : x.carry.getD 10 0#64 = 1#64 → wait = false → emit = true)
    (first : start = true → emit = true)
    (hit : start = true → StartWitness (AtToken mem valid) (header x) x.arg0.toNat)
    (active : finish = true → x.carry.getD 10 0#64 = 1#64)
    (hdr : header c = header x)
    (state : (c.carry.getD 1 0#64).toNat < 8)
    (pos : c.arg0 = if wait then x.arg0 else x.arg0 + 1#64)
    (lim : c.arg1 = x.arg1) (base : c.carry.getD 0 0#64 = x.carry.getD 0 0#64)
    (cap : c.carry.getD 10 0#64 =
      if finish then 2#64 else if start then 1#64 else x.carry.getD 10 0#64)
    (room : c.carry.getD 15 0#64 = x.carry.getD 15 0#64)
    (len : c.carry.getD 16 0#64 = x.carry.getD 16 0#64)
    (out : let raw := if emit then pre ++ [streamByte mem (x.carry.getD 0 0#64) x.arg0.toNat] else pre
      if finish then Captured H Q (c.carry.getD 16 0#64) (c.carry.getD 15 0#64)
        (dgAt c.carry 17) raw
      else Packing H Q (c.carry.getD 16 0#64) (c.carry.getD 15 0#64)
        (c.carry.getD 12 0#64) (c.carry.getD 13 0#64) (c.carry.getD 14 0#64) (dgAt c.carry 17) raw) :
    ∃ rest : Bytes, window (x.carry.getD 10 0#64) rest (suffix mem (x.carry.getD 0 0#64) x.arg0 x.arg1)
      (fun k => StartWitness (AtToken mem valid) (header x) (x.arg0.toNat + k)) ∧
      Captured H Q (x.carry.getD 16 0#64) (x.carry.getD 15 0#64)
        (recAt mem (BitVec.ofNat 64 cell)) (pre ++ rest) := by
  have step := progress (mem := mem) (base := x.carry.getD 0 0#64) lt small stall on keep first (atPos := StartWitness (AtToken mem valid) (header x)) hit
  dsimp only at step out
  rw [← pos] at step
  obtain ⟨a, b, join⟩ := step
  rw [← room, ← len]
  split at out
  · rename_i done
    have closed := next.1 (by rw [cap, ite_eq_left done])
    obtain ⟨more, sub, eq⟩ := join [] (empty_window _ _ (by rw [active done]; simp))
    refine ⟨more, sub, ?_⟩
    rw [eq, List.append_nil, closed]; exact out
  · rename_i notDone
    have busy : c.carry.getD 10 0#64 ≠ 2#64 := by
      rw [cap, ite_eq_right notDone]
      split
      · decide
      · exact openNow
    obtain ⟨rest, sub, captured⟩ := next.2 _ state busy out a (by rw [lim]; exact b)
    rw [base, lim, cap, ite_eq_right notDone, hdr] at sub
    obtain ⟨more, sub', eq⟩ := join rest sub
    exact ⟨more, sub', by rw [eq]; exact captured⟩

/-- The two reprocessing masks and the emit mask use disjoint cases.
The unused byte classes are arbitrary here. -/
private theorem no_repeat (state : Word) (skip capture capNow brace brack quote comma delim : Bool) :
    let a := fun k : Word => (!skip) && decide (state = k)
    let close12 := (a 1#64 && brace) || (a 2#64 && brack)
    let s34 := a 3#64 || (a 4#64 && !delim)
    let s5 := (a 5#64 && comma) || ((a 5#64 && brace) || (a 5#64 && brack))
    let key := (a 1#64 || a 7#64) && quote
    ((a 2#64 && !brack) || (a 4#64 && delim)) = true →
      (((a 0#64 && capNow) ||
        (capture && ((((close12 || s34) || s5) || a 6#64) || key))) ||
        (capture && skip)) = false := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  rintro (⟨⟨s, rfl⟩, b⟩ | ⟨⟨s, rfl⟩, b⟩) <;> simp [s, b]

private theorem active_emit (state : Word) (skip brace brack quote comma delim : Bool)
    (small : state.toNat < 8)
    (key : ((!skip) && decide (state = 1#64)) = true → (brace || quote) = true)
    (nextKey : ((!skip) && decide (state = 7#64)) = true → quote = true)
    (after : ((!skip) && decide (state = 5#64)) = true → ((comma || brace) || brack) = true) :
    let a := fun k : Word => (!skip) && decide (state = k)
    let close12 := (a 1#64 && brace) || (a 2#64 && brack)
    let s34 := a 3#64 || (a 4#64 && !delim)
    let s5 := (a 5#64 && comma) || ((a 5#64 && brace) || (a 5#64 && brack))
    let keyStart := (a 1#64 || a 7#64) && quote
    ((a 2#64 && !brack) || (a 4#64 && delim)) = false →
      ((a 0#64 || ((((close12 || s34) || s5) || a 6#64) || keyStart)) || skip) = true := by
  cases skip
  · have cases : state = 0#64 ∨ state = 1#64 ∨ state = 2#64 ∨ state = 3#64 ∨
        state = 4#64 ∨ state = 5#64 ∨ state = 6#64 ∨ state = 7#64 := by
      simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat]
      omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Bool.or_eq_true, or_assoc] at key nextKey after ⊢ <;> assumption
  · simp

private theorem bitNot (w : Word) : (~~~w).getLsbD 0 = !w.getLsbD 0 := by simp

private theorem adjacent_position {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask}
    {gv : Bool} {n : Nat} {es : ESt} {callee a0 a1 : U} {cs : List U}
    (live : gv = true) :
    SemBWP mem sp CallOk V g gv n es (callNextW callee a0 a1 cs)
      (fun _ _ _ => ∃ child, CallOk child ∧ child.region = es.v callee.id ∧
        child.status = 0#64 ∧ child.arg0 = es.v a0.id ∧ child.arg1 = es.v a1.id ∧ child.carry = (cs.map W.id).map es.v ∧
        ∀ i < n, es.v i = V i) := by
  refine ⟨?_⟩
  intro hlen hg hgv ag st log
  let op := SOp.call g.id callee.id a0.id a1.id (cs.map W.id) true
  let after := estep es op
  change Agree V after at ag
  change after.status = 0#64 at st
  have look : ∀ i < n, es.v i = V i := fun i hi =>
    ((Agree.of_extends (estep_vals_len_and_extends es op rfl).2 ag) i (hlen ▸ hi)).symm
  have good := estep_status_zero es op st
  have active : es.runs (es.v g.id) = true := by
    simp only [ESt.runs, good, decide_true, Bool.true_and, look _ hg, hgv, live]
  let q := Query.call (es.v callee.id) (es.v a0.id) (es.v a1.id) es.fuel ((cs.map W.id).map es.v)
  have result : after = ({ es.ask q with
      fuel := es.reply.getD 1 0#64, status := es.reply.getD 2 0#64 } : ESt).push (es.reply.getD 0 0#64) := by
    simp only [after, op, estep, callOp, active, ite_true, q]
  have memQ : (q, es.reply) ∈ after.log := by
    rw [result]
    exact List.mem_append_right _ List.mem_cons_self
  have c := (log (q, es.reply) memQ).2 _ rfl
  rw [result] at st
  exact ⟨_, c, rfl, st, rfl, rfl, rfl, look⟩

local macro "capSkip" : tactic => `(tactic| (
  refine SemBWP.step (P := fun _ _ _ => True) ⟨fun _ _ _ _ _ _ => True.intro⟩ ?_
  intro _ _ _ _ _))

local macro "capAnd" w:ident h:ident : tactic => `(tactic| (
  refine (SemBWP.of_semWP (wp_andW (by jsonIdx) (by jsonIdx))).step ?_
  intro $w _ _ _ ⟨_, _, _, $h⟩))

local macro "capOr" w:ident h:ident : tactic => `(tactic| (
  refine (SemBWP.of_semWP (wp_orW (by jsonIdx) (by jsonIdx))).step ?_
  intro $w _ _ _ ⟨_, _, _, $h⟩))

local macro "capMux" w:ident h:ident : tactic => `(tactic| (
  refine (SemBWP.of_semWP (wp_muxW (by jsonIdx) (by jsonIdx) (by jsonIdx))).step ?_
  intro $w _ _ _ ⟨_, _, _, $h⟩))


/-- The first conjunct can be read without computing the second one. -/
private theorem left_bit {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask}
    {gv : Bool} {n : Nat} {es : ESt} {x y : W .mask} (b : x.id < n) :
    SemBWP mem sp CallOk V g gv n es (x &&w y) (fun out n' _ =>
      out.id < n' ∧ ((V out.id).getLsbD 0 = true → (V x.id).getLsbD 0 = true)) := by
  refine ⟨?_⟩
  intro len _ _ ag _ _
  change Agree V (es.push (es.v x.id &&& es.v y.id)) at ag
  have look : es.v x.id = V x.id :=
    ((Agree.of_extends ⟨[_], rfl⟩ ag) x.id (len ▸ b)).symm
  have val : V es.vals.length = es.v x.id &&& es.v y.id := by
    rw [ag es.vals.length (by simp [ESt.push, ESt.pushAll])]
    simp [ESt.push, ESt.pushAll, ESt.v]
  rw [len] at val
  refine ⟨Nat.lt_succ_self n, ?_⟩
  change (V n).getLsbD 0 = true → _
  rw [val, BitVec.getLsbD_and, look, Bool.and_eq_true]
  exact And.left

local macro "firstBit" w:ident h:ident : tactic => `(tactic| (
  refine (left_bit (by jsonIdx)).step ?_
  intro $w _ _ _ ⟨_, $h⟩))

private theorem receipt_of_run (ind : ScannerInduction cell mem sp valid) (hs : IsComp H Q sp)
    {r : SRec} (hd : valid r) (hr : r.region = 28#64) (ok : r.status = 0#64) :
    receipt valid mem H Q cell r := by
  refine ind hd hr ok (receipt valid mem H Q cell) ?_
  intro x run reg status V es v0 v1 vc
  refine begin_receipt (closed_via ind hs run reg status) ?_
  intro pre st busy pack small bound
  by_cases eof : x.arg0 = x.arg1
  · have check := end_via ind hs run reg status eof
    obtain ⟨st, active, len⟩ := (EndCheck.finished check).resolve_left busy
    dsimp only at active
    refine after_checks ⟨[], empty_window _ _ (by rw [active]; decide), ?_⟩
    rw [List.append_nil]
    refine pack.finish len ?_
    have query := EndCheck.digest check
    simpa only [st, active, true_and, block] using query
  have lt := Nat.lt_of_le_of_ne bound (fun h => eof (BitVec.eq_of_toNat_eq h))
  have space : (x.carry.getD 12 0#64).toNat + 1 < 2^64 := by
    rw [pack.cursor]
    have := x.arg1.isLt
    omega
  jsonInputs
  jsonLit zero vz 0
  jsonLit one v1' 1
  jsonLit two v2 2
  jsonLit three v3 3
  jsonLit four v4 4
  jsonLit five v5 5
  jsonLit six v6 6
  jsonLit seven v7 7
  mstep eq he
  mstep ne hn
  refine (checkEof_bwp hs (by omega) (by dsimp; omega) (by dsimp; omega)
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    (by dsimp; omega) (by dsimp; omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by constructor <;> dsimp [dwAt] <;> omega)
    (by dsimp; omega) vz v1' v2 v4 v5).step ?_
  intro ⟨sk, st4, st5, found⟩ n₀ _ _ ⟨_, _, b4, b5, bf, _, s4, s5, capturing, _⟩
  dsimp only at b4 b5 bf s4 s5 capturing ⊢
  have wires : 25 ≤ n₀ := by omega
  have inputs (i : Nat) (small : i < 25) : i < n₀ := Nat.lt_of_lt_of_le small wires
  have startD : (dwAt 19).Lt n₀ := by constructor <;> dsimp [dwAt] <;> omega
  have live : (V ne.id).getLsbD 0 = true := by
    change V eq.id = maskOf (decide (V 0 = V 1)) at he
    simp [hn, he, v0, v1, eof]
  refine bwp_withGuard_bind (by jsonIdx) fun _ _ _ _ _ => ?_
  refine (readStreamByte_bwp (by dsimp; omega) (by dsimp; omega)).weaken ?_
  intro b _ _ _ ⟨_, _, byte⟩
  replace byte := byte (by rw [live]; rfl)
  change (V b.id).toNat = streamByte mem (V (2+0)) (V 0).toNat at byte
  rw [vc 0 (by decide), v0] at byte
  mstep inc incV
  refine (byteClass_bwp (by jsonIdx) (by jsonIdx) (by jsonIdx) v1' v5).step ?_
  intro f _ _ _ ⟨_, cf⟩
  obtain ⟨_, ws⟩ := cf.isWS
  obtain ⟨_, _⟩ := cf.isRBrace
  obtain ⟨_, _⟩ := cf.isRBrack
  obtain ⟨_, _⟩ := cf.isQuote
  obtain ⟨_, _⟩ := cf.isComma
  obtain ⟨_, _⟩ := cf.isDelim
  mstep m0 h0
  mstep m1 h1
  mstep m2 h2
  mstep m3 h3
  mstep m6 h6
  mstep m7 h7
  iterate 13 capSkip
  try dsimp only
  capOr canSkip1 hs1
  capOr canSkip2 hs2
  capOr canSkip3 hs3
  capOr canSkip4 hs4
  capOr canSkip hs5
  capAnd skip hskip
  refine (SemBWP.of_semWP (wp_notW (by jsonIdx))).step ?_
  intro notSkip _ _ _ ⟨_, _, _, hns⟩
  capAnd active ha
  capAnd a0 ha0
  refine (SemBWP.of_semWP (wp_eqW (Nat.lt_of_lt_of_le (inputs 5 (by decide)) (by jsonIdx))
    (Nat.lt_of_lt_of_le (inputs 8 (by decide)) (by jsonIdx)))).step ?_
  intro depthHere _ _ _ ⟨_, _, _, dh⟩
  refine (SemBWP.of_semWP (wp_eqW (Nat.lt_of_lt_of_le (inputs 6 (by decide)) (by jsonIdx))
    (Nat.lt_of_lt_of_le (inputs 8 (by decide)) (by jsonIdx)))).step ?_
  intro matchHere _ _ _ ⟨_, _, _, mh⟩
  capAnd both db
  refine (SemBWP.of_semWP (wp_eqW (Nat.lt_of_lt_of_le (inputs 12 (by decide)) (by jsonIdx))
    (by jsonIdx))).step ?_
  intro empty _ _ _ ⟨_, _, _, eh⟩
  capAnd ready dr
  capAnd start ds
  capOr capNow capV
  iterate 13 capSkip
  capAnd a1 ha1
  capAnd a7 ha7
  capOr a17 ha17
  capAnd close1 hc1
  capAnd keyQuote hk
  capOr q1 vq1
  refine bwp_withGuard_bind (by jsonIdx) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireW (by jsonIdx))).weaken ?_
  intro _ _ _ _ ⟨_, _, key1⟩
  refine bwp_withGuard_bind (by jsonIdx) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireW (by jsonIdx))).weaken ?_
  intro _ _ _ _ ⟨_, _, key7⟩
  iterate 4 capSkip
  capAnd a2 ha2
  capAnd close2 hc2
  refine (SemBWP.of_semWP (wp_notW (by jsonIdx))).step ?_
  intro notBracket _ _ _ ⟨_, _, _, nbr⟩
  capAnd elem helem
  iterate 8 capSkip
  capAnd a3 ha3
  iterate 50 capSkip
  try dsimp only
  capAnd a4 ha4
  capAnd ending hend
  refine (SemBWP.of_semWP (wp_notW (by jsonIdx))).step ?_
  intro more _ _ _ ⟨_, _, _, hmore⟩
  capAnd cont hcont
  iterate 2 capSkip
  capAnd a5 ha5
  capSkip
  capAnd comma hcomma
  capAnd brace hbrace
  capAnd brack hbrack
  capOr sep vs
  capOr sep5 vs5
  refine bwp_withGuard_bind (by jsonIdx) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireW (by jsonIdx))).weaken ?_
  intro _ _ _ _ ⟨_, _, after5⟩
  iterate 6 capSkip
  capAnd a6 ha6
  capSkip
  try dsimp only
  capAnd emit0 he0
  capOr close12 hc12
  capOr emit34 he34
  capOr close5 hc5
  capOr emit5 he5
  capOr other1 ho1
  capOr other2 ho2
  capOr other3 ho3
  capOr other4 ho4
  capAnd emitOther heo
  capAnd emitWS hew
  capOr emitNonWS hen
  capOr emit hem
  have stall : ((V elem.id).getLsbD 0 || (V ending.id).getLsbD 0) = true →
      (V emit.id).getLsbD 0 = false := by
    simp only [hem, hen, hew, heo, ho4, ho3, ho2, ho1, he5, hc5, he34, hc12, he0, hk,
      helem, hend, hbrace, hbrack, hcomma, hcont, hc1, hc2, ha17, ha0, ha1, ha2, ha3,
      ha4, ha5, ha6, ha7, ha, hns, nbr, hmore, h0, h1, h2, h3, s4, s5, h6, h7,
      vz, v1', v2, v3, v6, v7, BitVec.getLsbD_or, BitVec.getLsbD_and, bitNot,
      maskOf_getLsbD_zero, live, Bool.true_and]
    exact no_repeat _ _ _ _ _ _ _ _ _
  have cap_bit : (V found.id).getLsbD 0 = decide (x.carry.getD 10 0#64 = 1#64) := by
    rw [capturing, maskOf_getLsbD_zero, vc 10 (by decide)]
  have on : (V emit.id).getLsbD 0 = true →
      (V start.id).getLsbD 0 = true ∨ x.carry.getD 10 0#64 = 1#64 := by
    simp only [hem, hen, he0, heo, hew, capV, BitVec.getLsbD_or, BitVec.getLsbD_and,
      cap_bit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rintro ((⟨_, h⟩ | ⟨h, _⟩) | ⟨h, _⟩)
    · exact h
    · exact .inr h
    · exact .inr h
  have keep : x.carry.getD 10 0#64 = 1#64 →
      ((V elem.id).getLsbD 0 || (V ending.id).getLsbD 0) = false →
      (V emit.id).getLsbD 0 = true := by
    intro started
    have sm : (V (2+1)).toNat < 8 := by rw [vc 1 (by decide)]; exact st
    simp only [ha1, ha7, ha5, ha, hns, h1, h7, s5, v1', v7, vq1, vs5, vs,
      BitVec.getLsbD_and, BitVec.getLsbD_or, bitNot, live, Bool.true_and,
      maskOf_getLsbD_zero] at key1 key7 after5
    simp only [hem, hen, hew, heo, ho4, ho3, ho2, ho1, he5, hc5, he34, hc12, he0, hk,
      helem, hend, hbrace, hbrack, hcomma, hcont, hc1, hc2, ha17, ha0, ha1, ha2, ha3,
      ha4, ha5, ha6, ha7, ha, hns, nbr, hmore, h0, h1, h2, h3, s4, s5, h6, h7,
      vz, v1', v2, v3, v6, v7, capV, BitVec.getLsbD_or, BitVec.getLsbD_and, bitNot,
      maskOf_getLsbD_zero, live, Bool.true_and, cap_bit, started, decide_true,
      Bool.or_true, Bool.and_true]
    exact active_emit _ _ _ _ _ _ _ sm key1 key7 after5
  have first : (V start.id).getLsbD 0 = true → (V emit.id).getLsbD 0 = true := by
    intro h
    have a := h
    rw [ds, BitVec.getLsbD_and, Bool.and_eq_true] at a
    simp only [hem, hen, he0, capV, BitVec.getLsbD_or, BitVec.getLsbD_and, a.1, h, Bool.true_or,
      Bool.true_and]
  have hit : (V start.id).getLsbD 0 = true → StartWitness (AtToken mem valid) (header x) x.arg0.toNat := by
    intro h
    simp only [ds, ha0, dr, db, dh, mh, eh, h0, BitVec.getLsbD_and, Bool.and_eq_true,
      maskOf_getLsbD_zero, decide_eq_true_eq, vz] at h
    have nws : PanZk.WitnessedCall.isWs
        (streamByte mem (x.carry.getD 0 0#64) x.arg0.toNat) = false := by
      have hactive := h.1.1
      simp only [ha, hns, hskip, hs5, hs3, hs1, h0, vz, BitVec.getLsbD_and, bitNot,
        BitVec.getLsbD_or, maskOf_getLsbD_zero, h.1.2, decide_true, Bool.true_or,
        Bool.true_and, live, ws, byte, Bool.not_eq_true'] at hactive
      apply Bool.eq_false_iff.mpr
      intro bad
      apply Bool.false_ne_true
      rw [← hactive]
      simpa only [PanZk.WitnessedCall.isWs, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
        or_assoc] using bad
    refine ⟨x, ⟨run, nws⟩, reg, status, rfl, rfl, lt, ?_, ?_, ?_, ?_⟩
    · exact (vc 1 (by decide)).symm.trans h.1.2
    · exact (vc 10 (by decide)).symm.trans h.2.2
    · exact (vc 3 (by decide)).symm.trans (h.2.1.1.trans (vc 6 (by decide)))
    · exact (vc 4 (by decide)).symm.trans (h.2.1.2.trans (vc 6 (by decide)))
  have accEq : (dwAt 19).v V = dgAt x.carry 17 :=
    Dg.ext (vc 17 (by decide)) (vc 18 (by decide)) (vc 19 (by decide)) (vc 20 (by decide))
  rw [← vc 12 (by decide)] at space
  rw [← vc 12 (by decide), ← vc 13 (by decide), ← vc 14 (by decide), ← vc 15 (by decide),
    ← vc 16 (by decide), ← accEq] at pack
  have range : (V b.id).toNat < 256 := by rw [byte]; exact streamByte_lt ..
  refine emit_bwp hs (by jsonIdx) (by jsonIdx)
    (Nat.lt_of_lt_of_le (inputs 14 (by decide)) (by jsonIdx))
    (Nat.lt_of_lt_of_le (inputs 15 (by decide)) (by jsonIdx))
    (Nat.lt_of_lt_of_le (inputs 16 (by decide)) (by jsonIdx))
    (Nat.lt_of_lt_of_le (inputs 17 (by decide)) (by jsonIdx))
    (by jsonIdx) (by jsonIdx) (by jsonIdx) (startD.mono (by jsonIdx))
    vz v1' v7 range (fun _ => space) pack _ ?_
  intro acc word pos count n₁ _ _ ba _ _ _ packedAfter
  iterate 2 capSkip
  firstBit capC capCh
  capSkip
  firstBit doneC doneCh
  firstBit capS capSh
  capSkip
  firstBit doneS doneSh
  firstBit capN capNh
  capSkip
  firstBit doneN doneNh
  capOr interim interimH
  capOr finish finishH
  have closing : (V finish.id).getLsbD 0 = true → x.carry.getD 10 0#64 = 1#64 := by
    rw [finishH, interimH, BitVec.getLsbD_or, BitVec.getLsbD_or, Bool.or_eq_true, Bool.or_eq_true]
    intro either
    apply of_decide_eq_true
    rw [← cap_bit]
    rcases either with ((h | h) | h)
    · exact capCh (doneCh h)
    · exact capSh (doneSh h)
    · exact capNh (doneNh h)
  refine finish_bwp hs (by jsonIdx) (by jsonIdx) (by jsonIdx) (by jsonIdx)
    (Nat.lt_of_lt_of_le (inputs 17 (by decide)) (by jsonIdx))
    (Nat.lt_of_lt_of_le (inputs 18 (by decide)) (by jsonIdx))
    (by jsonIdx) (by jsonIdx) (ba.mono (by jsonIdx)) vz packedAfter _ ?_
  intro out w c n₂ _ _ bo _ _ outV
  refine (SemBWP.of_semWP (wp_muxW (by jsonIdx) (by jsonIdx)
    (Nat.lt_of_lt_of_le (inputs 12 (by decide)) (by jsonIdx)))).step ?_
  intro interimFound _ _ _ ⟨_, _, _, interimV⟩
  capMux found' foundV
  capSkip
  try dsimp only
  capOr wait waitV
  refine (SemBWP.of_semWP (wp_muxW (by jsonIdx)
    (Nat.lt_of_lt_of_le (inputs 0 (by decide)) (by jsonIdx)) (by jsonIdx))).step ?_
  intro nextPos _ _ _ ⟨_, _, _, nextV⟩
  refine (state_bound (Nat.lt_of_lt_of_le (inputs 3 (by decide)) (by jsonIdx))
    (by jsonIdx) (by jsonIdx) (by jsonIdx) (by jsonIdx) (by jsonIdx) (by jsonIdx)
    (by jsonIdx) (by jsonIdx) (by change (V (2+1)).toNat < 8; rw [vc 1 (by decide)]; exact st)
    vz v1' v2 v3 v4 v5 v6 v7).step ?_
  intro newState _ _ _ ⟨_, _, stateV⟩
  repeat jsonBeforeSelf
  jsonLit selfW selfV ridJsonExtract
  refine bwp_withGuard_bind (by jsonIdx) fun _ n' es' _ _ => ?_
  refine (adjacent_position (by rw [live]; rfl)).weaken ?_
  intro _ _ _ _ ⟨child, ih, cr, cs, ca, cb, cc, look⟩
  refine SemBWP.pure fun _ _ _ => ?_
  rw [look selfW.id (by jsonIdx), selfV] at cr
  have le : n₂ ≤ n' := by omega
  have input (i : Nat) (small : i < 25) := look i
    (Nat.lt_of_lt_of_le (inputs i small) (by jsonIdx))
  have eqD : out.v es'.v = out.v V := by
    have bnd := bo.mono le
    simp only [DW.v, look _ bnd.a, look _ bnd.b, look _ bnd.c, look _ bnd.d]
  refine join_receipt (start := (V start.id).getLsbD 0)
    (finish := (V finish.id).getLsbD 0) (ih cr cs) lt busy small stall on keep first hit closing ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · unfold header
    rw [cb, cc]
    change (es'.v 1, es'.v (2+0), es'.v (2+5), es'.v (2+6), es'.v (2+15), es'.v (2+16)) = _
    rw [input 1 (by decide), input (2+0) (by decide), input (2+5) (by decide), input (2+6) (by decide),
      input (2+15) (by decide), input (2+16) (by decide), v1, vc 0 (by decide), vc 5 (by decide),
      vc 6 (by decide), vc 15 (by decide), vc 16 (by decide)]
  · rw [cc]
    change (es'.v newState.id).toNat < 8
    rw [look newState.id (by jsonIdx)]; exact stateV
  · rw [ca, look nextPos.id (by jsonIdx), nextV, waitV, BitVec.getLsbD_or, incV, v1']
    change (if _ then V 0 else V 0 + 1#64) = _
    rw [v0]
  · rw [cb, input 1 (by decide), v1]
  · rw [cc]
    exact (input 2 (by decide)).trans (vc 0 (by decide))
  · rw [cc]
    change es'.v found'.id = _
    rw [look found'.id (by jsonIdx), foundV, interimV, v2, v1', vc 10 (by decide)]
  · rw [cc]
    exact (input 17 (by decide)).trans (vc 15 (by decide))
  · rw [cc]
    exact (input 18 (by decide)).trans (vc 16 (by decide))
  · rw [cc]
    change (if (V finish.id).getLsbD 0 then Captured H Q (es'.v 18) (es'.v 17)
        (out.v es'.v) _
      else Packing H Q (es'.v 18) (es'.v 17) (es'.v pos.id) (es'.v w.id) (es'.v c.id)
        (out.v es'.v) _)
    rw [input 18 (by decide), input 17 (by decide), eqD, look pos.id (by jsonIdx),
      look w.id (by jsonIdx), look c.id (by jsonIdx)]
    rw [byte] at outV
    exact outV

/-- The actual accepted reader returns the digest of a contiguous
interval of body bytes. All words belong to this one sequence and the
length is the full byte count, even if the word budget is zero. -/
theorem located_via (ind : ScannerInduction cell mem sp valid) (hs : IsComp H Q sp)
    {r : SRec} (hd : valid r) (hr : r.region = 28#64) (ok : r.status = 0#64)
    {base path segments count room len : Word} {acc : Dg}
    (args : r.carry = initialCarry base path segments count room len acc)
    (bound : r.arg0.toNat ≤ r.arg1.toNat)
    (hc : count = if room = 0#64 then 0#64 else 1#64)
    (ha : if room = 0#64 then acc = Dg.zero else
      acc = H Dg.zero ⟨len, 0#64, 0#64, 0#64⟩ ∧ Q Dg.zero ⟨len, 0#64, 0#64, 0#64⟩) :
    ∃ raw l t : Bytes,
      streamBytes mem base r.arg0.toNat (r.arg1.toNat - r.arg0.toNat) = l ++ raw ++ t ∧
      raw ≠ [] ∧ StartWitness (AtToken mem valid) (r.arg1, base, path, segments, room, len) (r.arg0.toNat + l.length) ∧
      Captured H Q len room (recAt mem (BitVec.ofNat 64 cell)) raw := by
  have h := (receipt_of_run ind hs hd hr ok).2
  unfold header at h
  rw [args] at h
  obtain ⟨raw, ⟨l, r', eq, _, found⟩, cap⟩ := h [] (by change (0#64 : Word).toNat < 8; decide)
    (by change (0#64 : Word) ≠ 2#64; decide) (Packing.start hc ha) (Nat.zero_le _) bound
  exact ⟨raw, l, r', eq, (found rfl).1, (found rfl).2, cap⟩

theorem located_of_run (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    {r : SRec} (hd : BookSem big mem sp r) (hr : r.region = 28#64) (ok : r.status = 0#64)
    {base path segments count room len : Word} {acc : Dg}
    (args : r.carry = initialCarry base path segments count room len acc)
    (bound : r.arg0.toNat ≤ r.arg1.toNat)
    (hc : count = if room = 0#64 then 0#64 else 1#64)
    (ha : if room = 0#64 then acc = Dg.zero else
      acc = H Dg.zero ⟨len, 0#64, 0#64, 0#64⟩ ∧ Q Dg.zero ⟨len, 0#64, 0#64, 0#64⟩) :
    ∃ raw l t : Bytes,
      streamBytes mem base r.arg0.toNat (r.arg1.toNat - r.arg0.toNat) = l ++ raw ++ t ∧
      (raw ≠ [] → StartsAt big mem sp (r.arg1, base, path, segments, room, len) (r.arg0.toNat + l.length)) ∧
      Captured H Q len room (recAt mem (BitVec.ofNat 64 cell)) raw := by
    obtain ⟨raw, l, t, eq, _, start, cap⟩ := located_via (book_induction hb) hs hd hr ok args bound hc ha
    exact ⟨raw, l, t, eq, fun _ => start.forget, cap⟩

/-- A reader table using `runC` supplies the same captured interval,
with the successful start witnessed by an actual projected evaluation.
The contract hides fuel, while `located_of_run` retains it. -/
theorem located_of_contract (hs : IsComp H Q sp) {pos lim ret : Word} {cs : List Word}
    (hd : runC cell sp mem pos lim cs ret)
    {base path segments count room len : Word} {acc : Dg}
    (args : cs = initialCarry base path segments count room len acc)
    (bound : pos.toNat ≤ lim.toNat)
    (hc : count = if room = 0#64 then 0#64 else 1#64)
    (ha : if room = 0#64 then acc = Dg.zero else
      acc = H Dg.zero ⟨len, 0#64, 0#64, 0#64⟩ ∧ Q Dg.zero ⟨len, 0#64, 0#64, 0#64⟩) :
    ∃ raw l t : Bytes,
      streamBytes mem base pos.toNat (lim.toNat - pos.toNat) = l ++ raw ++ t ∧
      (raw ≠ [] → StartWitness (projected cell mem sp)
        (lim, base, path, segments, room, len) (pos.toNat + l.length)) ∧
      Captured H Q len room (recAt mem (BitVec.ofNat 64 cell)) raw := by
    obtain ⟨raw, l, t, eq, _, start, cap⟩ := located_via contract_induction hs
      (r := ⟨28#64, pos, lim, 0#64, ret, 0#64, 0#64, cs⟩) hd rfl rfl args bound hc ha
    exact ⟨raw, l, t, eq, fun _ => start.forget, cap⟩

#assert_std_axioms located_via located_of_contract
#print axioms located_via
#print axioms located_of_contract

#assert_std_axioms located_of_run
#print axioms located_of_run

/-- The actual accepted reader returns the digest of a contiguous
interval of body bytes. All words belong to this one sequence and the
length is the full byte count, even if the word budget is zero. -/
theorem interval_of_run (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    {r : SRec} (hd : BookSem big mem sp r) (hr : r.region = 28#64) (ok : r.status = 0#64)
    {base path segments count room len : Word} {acc : Dg}
    (args : r.carry = initialCarry base path segments count room len acc)
    (bound : r.arg0.toNat ≤ r.arg1.toNat)
    (hc : count = if room = 0#64 then 0#64 else 1#64)
    (ha : if room = 0#64 then acc = Dg.zero else
      acc = H Dg.zero ⟨len, 0#64, 0#64, 0#64⟩ ∧ Q Dg.zero ⟨len, 0#64, 0#64, 0#64⟩) :
    ∃ raw : Bytes, (∃ l r' : Bytes, streamBytes mem base r.arg0.toNat (r.arg1.toNat - r.arg0.toNat) = l ++ raw ++ r') ∧
      Captured H Q len room (recAt mem (BitVec.ofNat 64 cell)) raw := by
  obtain ⟨raw, l, t, eq, _, cap⟩ := located_of_run hb hs hd hr ok args bound hc ha
  exact ⟨raw, ⟨l, t, eq⟩, cap⟩

#assert_std_axioms interval_of_run
#print axioms interval_of_run

/-- The actual accepted reader returns the digest of a sequence of
body bytes in order. All words belong to this one sequence and the
length is the full byte count, even if the word budget is zero. -/
theorem captured_of_run (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    {r : SRec} (hd : BookSem big mem sp r) (hr : r.region = 28#64) (ok : r.status = 0#64)
    {base path segments count room len : Word} {acc : Dg}
    (args : r.carry = initialCarry base path segments count room len acc)
    (bound : r.arg0.toNat ≤ r.arg1.toNat)
    (hc : count = if room = 0#64 then 0#64 else 1#64)
    (ha : if room = 0#64 then acc = Dg.zero else
      acc = H Dg.zero ⟨len, 0#64, 0#64, 0#64⟩ ∧ Q Dg.zero ⟨len, 0#64, 0#64, 0#64⟩) :
    ∃ raw : Bytes, raw.Sublist (streamBytes mem base r.arg0.toNat (r.arg1.toNat - r.arg0.toNat)) ∧
      Captured H Q len room (recAt mem (BitVec.ofNat 64 cell)) raw := by
  obtain ⟨raw, ⟨l, t, eq⟩, cap⟩ := interval_of_run hb hs hd hr ok args bound hc ha
  refine ⟨raw, ?_, cap⟩
  rw [eq]
  exact List.Sublist.trans (List.sublist_append_right l raw) (List.sublist_append_left _ _)

#assert_std_axioms captured_of_run
#print axioms captured_of_run

end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
