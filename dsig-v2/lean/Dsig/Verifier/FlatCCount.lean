-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.FlatCSound
import Dsig.Verifier.FlatCDraws
import Dsig.Verifier.FlatCBind
import Dsig.Verifier.WordRowsCRunSound
import Dsig.Piop.PointerLinkOneTrue

/-! # The receivers' counts in the flat sequence's terms

`FlatCSound.flat_count` bounds the challenges on which the flat sequence accepts with every claim true
of a table, from one run that is counted (`FlatCSound.RunCounted`: its verdict and the claims the
sequence collects from it). A receiver's soundness theorem counts something else: that its model run
accepts and that the value it returns is the table's at the point it names. This module is the link.

* `run_at`: run `j` of the sequence is `FlatCModel.runRes` of the record its table entry names.
* `WordRowsRun G T a j`: what the caller's layout says of a run of word rows: the record's kind, its
  one claim (the output `0` at the last `6 + wv` challenges, then the lanes' part of the outer point,
  then the segment's selector), and that the run is given its own challenges and messages that
  depend on the earlier ones (`e`, the prover's strategy). The words of the descriptor are written by
  Rust's `WordAndCo::flat_run`.
* `wordRows_counted`: such a run is counted, with `WordRowsCRunSound.receive_sound_lanes`' bound, for
  every table on whose segment some lane has a false row.
* `rowsGame`, `rows_sequence`: a sequence of one run of word rows has that layout, whatever its
  statement and the prover's strategy, and `flat_count` applies to it with no hypothesis on the run.

The segment is read as the table `segOf T K sel`: the entries `lo + 2^K sel`. -/

namespace Dsig.Verifier.FlatCSound

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Verifier.FlatCModel
open Dsig.Verifier.FlatFS (Sh)
open Dsig.Verifier.WordRowsCRun (nAll nIn nOut nLin lanes val)
open Dsig.Verifier.WordRowsCRunSound (withCh lane gateAt sideVal linSys)

set_option autoImplicit false

variable {F : Type} [LawfulField F]

/-- The entries of the table `T` in the segment of `2^K` entries that the selector `sel` names. -/
def segOf (T : Nat → F) (K sel : Nat) : Nat → F := fun lo => T (lo + 2 ^ K * sel)

/-- A claim's point ends in the selector's bits, and its value there is the segment's. -/
theorem mle_segOf (T : Nat → F) (xs : List F) (sel m : Nat) (hs : sel < 2 ^ m) :
    Twist.mle T (xs ++ (List.range m).map fun u => if sel.testBit u then one else zero) =
      Twist.mle (segOf T xs.length sel) xs :=
  PointerLink.One.mle_bitsPt_right T xs sel m hs

theorem idx_get (n : UInt64) (j : Nat) (hj : j < (idx 0 n).length) : (idx 0 n)[j]? = some (UInt64.ofNat j) := by
  rw [idx_eq] at hj ⊢
  simp only [List.length_map, List.length_range', UInt64.toNat_zero, Nat.sub_zero] at hj ⊢
  rw [List.getElem?_map, List.getElem?_range' hj]
  simp

/-- **Run `j` of the sequence** is the run of the record that word `oT + j` names. -/
theorem run_at (E : FlatEnv F) (j : Nat) (hj : j < (idx 0 (E.w 2)).length) :
    (runs E)[j]? = some (runRes E (E.w (3 + E.w 1 + UInt64.ofNat j)) (UInt64.ofNat j)) := by
  unfold runs
  rw [List.getElem?_map, idx_get _ _ hj]
  rfl

theorem drawnOf_full (ch : List F) (d : Nat) (h : ch.length = d) : drawnOf ch d = ch := by
  subst h
  refine List.ext_getElem (by simp [drawnOf]) fun i h1 h2 => ?_
  simp [drawnOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- A run of word rows as its receiver's model run. -/
theorem runOf_wordRows (E : FlatEnv F) (k a b : UInt64) :
    let r := WordRowsC.receive (H := WordRowsCDyn.Model (E.wr k.toNat)) (⟨[], 0, true⟩ : WordRowsCDyn.St F)
    (runOf E k 0 a b).ok = r.ok ∧ (runOf E k 0 a b).s = r.s ∧ (runOf E k 0 a b).ch = drawnOf (E.wr k.toNat).ch r.d := by
  intro r
  have W := FlatFS.wordRows_st (E.wr k.toNat) E.lim (⟨⟨[], 0, true⟩, []⟩ : Sh (WordRowsCDyn.St F) F)
  simp only [runOf, ↓reduceIte]
  exact ⟨congrArg WordRowsCDyn.St.ok W, congrArg WordRowsCDyn.St.s W,
    congrArg (fun t => drawnOf (E.wr k.toNat).ch (WordRowsCDyn.St.d t)) W⟩

/-- A statement the word rows' receiver does not take fails its run. -/
theorem receive_refuses (env : WordRowsCDyn.Env F) (hok : ¬ WordRowsC.recvOk (WordRowsCDyn.Model env) = true) :
    (WordRowsC.receive (H := WordRowsCDyn.Model env) (⟨[], 0, true⟩ : WordRowsCDyn.St F)).ok = false := by
  unfold WordRowsC.receive
  have hb : (!WordRowsC.recvOk (WordRowsCDyn.Model env)) = true := by simpa using hok
  simp only [hb, ↓reduceIte, WordRowsCDyn.assertZero_def, WordRowsCDyn.one_def, Bool.true_and]
  cases hz : WordRowsCDyn.isZeroB (one : F)
  · rfl
  · exact absurd ((WordRowsCDyn.isZeroB_iff _).1 hz).symm LawfulIntegralDomain.zero_ne_one

variable [DecidableEq F]

/-! ## Word rows -/

/-- **A run of word rows, as the caller lays it out.** `o` is run `j`'s record; `e p` the receiver's
environment after the earlier challenges `p` (the words, the nodes, the prover's messages), `K` its
statement's words. -/
structure WordRowsRun (G : Game F) (a n j : Nat) (e : List F → WordRowsCDyn.Env F) (sel m : Nat) : Prop where
  /-- The record is of kind `0`. -/
  kind : (G.E []).w ((G.E []).w (3 + (G.E []).w 1 + UInt64.ofNat j)) = 0
  /-- One claim, its seven words those of `WordAndCo::flat_run`. -/
  claims : ∀ o, o = (G.E []).w (3 + (G.E []).w 1 + UInt64.ofNat j) → ∀ q, q = o + 7 + (G.E []).w (o + 6) + 1 →
    (G.E []).w (o + 7 + (G.E []).w (o + 6)) = 1 ∧ (G.E []).w q = 0 ∧
      ((G.E []).w (q + 1)).toNat = nIn (e []) ∧ ((G.E []).w (q + 2)).toNat = nIn (e []) ∧
      ((G.E []).w (q + 3)).toNat = lanes (e []) + nLin (e []) + 1 + nIn (e []) ∧
      ((G.E []).w (q + 4)).toNat = lanes (e []) ∧ ((G.E []).w (q + 5)).toNat = sel ∧ ((G.E []).w (q + 6)).toNat = m
  sel_lt : sel < 2 ^ m
  /-- The statement's words do not depend on the challenges. -/
  words : ∀ p, (e p).w = (e []).w
  /-- The run's own challenges are as many as the receiver draws. -/
  own : n = 2 * nAll (e []) + nLin (e []) + 1 + nIn (e [])
  /-- The run is given its own challenges, and a strategy that depends on the earlier ones. -/
  env : ∀ p x y, p.length = a → x.length = n →
    (G.E (p ++ x ++ y)).wr (UInt64.ofNat j).toNat = withCh (e p) x

/-- **The sequence's verdict of a run of word rows is its receiver's**: the run accepts with its
collected claim true of `T` exactly when the receiver's model run accepts and the value it returns
is the segment's at the point it names. -/
theorem wordRows_accTrue (h2 : Char2 F) (G : Game F) (T : Nat → F) {a n j : Nat} {e : List F → WordRowsCDyn.Env F}
    {sel m : Nat} (hj : j < G.nRuns) (h : WordRowsRun G a n j e sel m) (p x y : List F) (hp : p.length = a)
    (hx : x.length = n) :
    runAccTrue G T (p ++ x ++ y) j =
      WordRowsCRunSound.accTrue (e p) (segOf T (nIn (e []) + lanes (e [])) sel) x := by
  have hw := G.hw (p ++ x ++ y)
  have hr := run_at (G.E (p ++ x ++ y)) j (by rw [hw]; exact hj)
  unfold runAccTrue
  rw [hr, hw]
  simp only
  generalize ho : (G.E []).w (3 + (G.E []).w 1 + UInt64.ofNat j) = o
  have hk : (G.E []).w o = 0 := ho ▸ h.kind
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := h.claims o ho.symm _ rfl
  -- the run is the receiver's at its environment
  obtain ⟨r1, r2, r3⟩ := runOf_wordRows (G.E (p ++ x ++ y)) (UInt64.ofNat j) ((G.E []).w (o + 1)) ((G.E []).w (o + 2))
  rw [h.env p x y hp hx] at r1 r2 r3
  simp only [runRes, hw, hk, c1]
  rw [r1, r2, r3]
  unfold WordRowsCRunSound.accTrue
  by_cases hok : WordRowsC.recvOk (WordRowsCDyn.Model (withCh (e p) x)) = true
  case neg =>
    rw [receive_refuses _ hok, Bool.false_and, Bool.false_and]
  obtain ⟨-, ⟨pre, hs⟩, hd⟩ := WordRowsCRun.receive_model_out (withCh (e p) x) h2 hok
  have ew : (withCh (e p) x).w = (e []).w := h.words p
  have eA : nAll (withCh (e p) x) = nAll (e []) := by unfold nAll nOut lanes; rw [ew]
  have eO : nOut (withCh (e p) x) = nOut (e []) := by unfold nOut; rw [ew]
  have eI : nIn (withCh (e p) x) = nIn (e []) := by unfold nIn; rw [ew]
  have eN : nLin (withCh (e p) x) = nLin (e []) := by unfold nLin WordRowsCRun.linW; rw [ew]
  have eL : lanes (withCh (e p) x) = lanes (e []) := by unfold lanes; rw [ew]
  have hdn : (WordRowsC.receive (H := WordRowsCDyn.Model (withCh (e p) x)) (⟨[], 0, true⟩ : WordRowsCDyn.St F)).d
      = x.length := by rw [hd, eA, eN, eI, hx, h.own]
  congr 1
  -- the one claim
  have hidx : idx 0 (1 : UInt64) = [0] := by decide +kernel
  rw [hidx]
  simp only [List.map_cons, List.map_nil, holdsAll, List.all_cons, List.all_nil, Bool.and_true]
  rw [hdn, show (withCh (e p) x).ch = x from rfl, drawnOf_full x _ rfl, hs]
  simp only [claimAt, claimOf, hw, UInt64.mul_zero, UInt64.add_zero, c2, UInt64.toNat_zero, Nat.sub_zero]
  have hlast : (pre ++ [val (withCh (e p) x)]).getD ((pre ++ [val (withCh (e p) x)]).length - 1) zero =
      val (withCh (e p) x) := by simp [List.getD_eq_getElem?_getD]
  rw [hlast]
  have hown := h.own
  have hA : nAll (e []) = nOut (e []) + lanes (e []) := rfl
  -- the claim's point: the last `nIn` challenges, the lanes' of the outer point, the selector
  have hpt : pointOf x ((G.E []).w (o + 7 + (G.E []).w (o + 6) + 1 + 1)) ((G.E []).w (o + 7 + (G.E []).w (o + 6) + 1 + 2))
      ((G.E []).w (o + 7 + (G.E []).w (o + 6) + 1 + 3)) ((G.E []).w (o + 7 + (G.E []).w (o + 6) + 1 + 4))
      ((G.E []).w (o + 7 + (G.E []).w (o + 6) + 1 + 5)) ((G.E []).w (o + 7 + (G.E []).w (o + 6) + 1 + 6)) =
      (WordRowsCRun.seg x (2 * nAll (e []) + nLin (e []) + 1) (nIn (e [])) ++ WordRowsCRun.seg x (nAll (e []) + nOut (e [])) (lanes (e []))) ++
        (List.range m).map fun u => if sel.testBit u then one else zero := by
    unfold pointOf rangeOf WordRowsCRun.seg
    rw [c3, c4, c5, c6, c7, c8, hx,
      show n - nIn (e []) = 2 * nAll (e []) + nLin (e []) + 1 by omega,
      show n - (lanes (e []) + nLin (e []) + 1 + nIn (e [])) = nAll (e []) + nOut (e []) by omega]
  rw [hpt, mle_segOf T _ sel m h.sel_lt]
  have eA' : nAll (e p) = nAll (e []) := eA
  have eO' : nOut (e p) = nOut (e []) := eO
  have eI' : nIn (e p) = nIn (e []) := eI
  have eN' : nLin (e p) = nLin (e []) := eN
  have eL' : lanes (e p) = lanes (e []) := eL
  rw [eA', eO', eI', eN', eL']
  simp only [List.length_append, WordRowsCRun.seg_length]
  exact decide_eq_decide.2 ⟨Eq.symm, Eq.symm⟩

/-- **A run of word rows is counted**, for every table on whose segment some lane has a false active row
or a linear row with a nonzero side, with the receiver's bound
(`WordRowsCRunSound.receive_sound_lanes`): `N + 3 N + lv + nLin + 5 + 2 (6 + wv)`.

Hypotheses and who discharges them: `h2` the field; `hnd` the domain's node `2`
(`WordRowsCEnd.Call.node`); `hS` the challenge set; `hj`, `h` the caller's layout of the record and
the slicing of the challenges (`WordRowsRun`); `hfalse` the false statement. -/
theorem wordRows_counted (h2 : Char2 F) (G : Game F) (T : Nat → F) {a n j : Nat} {e : List F → WordRowsCDyn.Env F}
    {sel m : Nat} (hj : j < G.nRuns) (h : WordRowsRun G a n j e sel m)
    (hnd : ∀ p, (e p).nd 2 ≠ zero ∧ (e p).nd 2 ≠ one) (S : List F) (hS : S.Nodup)
    (hfalse : let T' := segOf T (nIn (e []) + lanes (e [])) sel
      (∃ l, l < 2 ^ lanes (e []) ∧ ∃ q ∈ (WordRowsCWords.decode (e []).w).rows, ∃ b, b < 64 ∧
        gateAt (WordRowsCWords.decode (e []).w) (lane T' (nIn (e [])) l) (64 * q + b) ≠ zero) ∨
      (∃ l, l < 2 ^ lanes (e []) ∧ ∃ y, y < 2 ^ nLin (e []) ∧ ∃ s, s < 3 ∧
        sideVal (linSys (e [])) (lane T' (nIn (e [])) l) s y ≠ zero)) :
    RunCounted G T S j a n (nAll (e []) + 3 * nAll (e []) + lanes (e []) + nLin (e []) + 5 + 2 * nIn (e [])) := by
  have key := fun p x y hp hx => wordRows_accTrue h2 G T hj h p x y hp hx
  refine ⟨fun p x y hp hx => ?_, fun p hp => ?_⟩
  · have h0 := key p x [] hp hx
    rw [List.append_nil] at h0
    rw [key p x y hp hx, h0]
  · have hpl := tuples_length S _ p hp
    have hf : ((tuples S n).filter fun x => runAccTrue G T (p ++ x) j) =
        (tuples S n).filter fun x => WordRowsCRunSound.accTrue (e p) (segOf T (nIn (e []) + lanes (e [])) sel) x := by
      apply List.filter_congr
      intro x hx
      have h0 := key p x [] hpl (tuples_length S _ x hx)
      rwa [List.append_nil] at h0
    rw [hf]
    have ew := h.words p
    have eA : nAll (e p) = nAll (e []) := by unfold nAll nOut lanes; rw [ew]
    have eI : nIn (e p) = nIn (e []) := by unfold nIn; rw [ew]
    have eN : nLin (e p) = nLin (e []) := by unfold nLin WordRowsCRun.linW; rw [ew]
    have eL : lanes (e p) = lanes (e []) := by unfold lanes; rw [ew]
    have eS : linSys (e p) = linSys (e []) := by unfold WordRowsCRunSound.linSys WordRowsCRun.linW; rw [ew]
    by_cases hrecv : WordRowsC.recvOk (WordRowsCDyn.Model (e p)) = true
    · have hc := WordRowsCRunSound.receive_sound_lanes h2 (e p) hrecv (hnd p) S hS
        (segOf T (nIn (e []) + lanes (e [])) sel) (by rw [ew, eI, eN, eL, eS]; exact hfalse)
      rw [eA, eI, eN, eL, ← h.own] at hc
      exact hc
    · have hnil : ((tuples S n).filter fun x =>
          WordRowsCRunSound.accTrue (e p) (segOf T (nIn (e []) + lanes (e [])) sel) x) = [] := by
        refine List.filter_eq_nil_iff.2 fun x _ => ?_
        have hf' : (WordRowsC.receive (H := WordRowsCDyn.Model (withCh (e p) x)) (⟨[], 0, true⟩ : WordRowsCDyn.St F)).ok
            = false := receive_refuses _ (by
          have hq : WordRowsC.recvOk (WordRowsCDyn.Model (withCh (e p) x)) = WordRowsC.recvOk (WordRowsCDyn.Model (e p)) :=
            WordRowsCRun.recvOk_words (fun _ => rfl)
          rw [hq]; exact hrecv)
        unfold WordRowsCRunSound.accTrue
        rw [hf']; simp
      rw [hnil]; simp

/-! ### A sequence of one run of word rows

The layout `WordRowsRun` asks for is one that a sequence has: here is one, for every statement of word
rows and every strategy, and `flat_count` applied to it. -/

/-- The words of a flat statement with one run, of word rows, whose claims are opened directly: no
binding word, the record at word `4` with no header word, and the claim of `WordAndCo::flat_run`. -/
def rowsWords (e : WordRowsCDyn.Env F) (sel m : Nat) : List UInt64 :=
  [0, 0, 1, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, UInt64.ofNat (nIn e), UInt64.ofNat (nIn e),
    UInt64.ofNat (lanes e + nLin e + 1 + nIn e), UInt64.ofNat (lanes e), UInt64.ofNat sel, UInt64.ofNat m]

/-- The challenges a run of word rows draws. -/
def rowsDraws (e : WordRowsCDyn.Env F) : Nat := 2 * nAll e + nLin e + 1 + nIn e

/-- The game of that statement: `e` has the receiver's words, its nodes and the prover's strategy. `E0`
gives what a sequence without other receivers does not read. -/
def rowsGame (E0 : FlatEnv F) (e : WordRowsCDyn.Env F) (sel m : Nat) : Game F where
  E c := { E0 with w := fun i => (rowsWords e sel m).getD i.toNat 0, wr := fun _ => withCh e (c.take (rowsDraws e)) }
  hw _ := rfl

omit [DecidableEq F] in
theorem rowsGame_run (E0 : FlatEnv F) (e : WordRowsCDyn.Env F) {sel m : Nat} (hs : sel < 2 ^ m)
    (hsz : lanes e + nLin e + 1 + nIn e < 2 ^ 64) (hsel : sel < 2 ^ 64) (hm : m < 2 ^ 64) :
    WordRowsRun (rowsGame E0 e sel m) 0 (rowsDraws e) 0 (fun _ => e) sel m where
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

omit [DecidableEq F] in
theorem rowsGame_ok (E0 : FlatEnv F) (e : WordRowsCDyn.Env F) (sel m : Nat) (c : List F) :
    FlatC.wordsOk (MTk ((rowsGame E0 e sel m).E c)) = true := by
  have w0 : ((rowsGame E0 e sel m).E c).w 0 = 0 := rfl
  have w1 : ((rowsGame E0 e sel m).E c).w 1 = 0 := rfl
  have w2 : ((rowsGame E0 e sel m).E c).w 2 = 1 := rfl
  have w3 : ((rowsGame E0 e sel m).E c).w (3 + 0 + 0) = 4 := rfl
  have w4 : ((rowsGame E0 e sel m).E c).w 4 = 0 := rfl
  unfold FlatC.wordsOk
  rw [FlatC.kindsOk]
  simp only [FlatC.rd, word_def, w0, w1, w2]
  rw [FlatC.kindsOk]
  simp only [FlatC.rd, word_def, w3, w4]
  rw [dite_eq_left (by decide +kernel), ite_eq_left (by decide +kernel), dite_eq_right (by decide +kernel)]
  decide +kernel

/-- **The sequence of one run of word rows.** `FlatC.verify` on that statement, against any strategy
`e.P`, accepts with its collected claim true of a table `T`, on whose segment some lane has a false
row, on at most `N + 3 N + lv + nLin + 5 + 2 (6 + wv)` in `|S|` of the challenges. The hypotheses are
of the statement alone: its sizes, the domain's node `2`, and the false row. -/
theorem rows_sequence (h2 : Char2 F) (E0 : FlatEnv F) (e : WordRowsCDyn.Env F) {sel m : Nat} (hs : sel < 2 ^ m)
    (hsz : lanes e + nLin e + 1 + nIn e < 2 ^ 64) (hsel : sel < 2 ^ 64) (hm : m < 2 ^ 64)
    (hnd : e.nd 2 ≠ zero ∧ e.nd 2 ≠ one) (S : List F) (hS : S.Nodup) (T : Nat → F)
    (hfalse : let T' := segOf T (nIn e + lanes e) sel
      (∃ l, l < 2 ^ lanes e ∧ ∃ q ∈ (WordRowsCWords.decode e.w).rows, ∃ b, b < 64 ∧
        gateAt (WordRowsCWords.decode e.w) (lane T' (nIn e) l) (64 * q + b) ≠ zero) ∨
      (∃ l, l < 2 ^ lanes e ∧ ∃ y, y < 2 ^ nLin e ∧ ∃ s, s < 3 ∧
        sideVal (linSys e) (lane T' (nIn e) l) s y ≠ zero)) :
    ((tuples S (rowsDraws e)).filter (accTrue (rowsGame E0 e sel m) T)).length * S.length ≤
      (nAll e + 3 * nAll e + lanes e + nLin e + 5 + 2 * nIn e) * S.length ^ rowsDraws e := by
  have hj : 0 < (rowsGame E0 e sel m).nRuns := by
    show 0 < (idx 0 (1 : UInt64)).length
    decide +kernel
  have h := flat_count (rowsGame E0 e sel m) (rowsGame_ok E0 e sel m)
    (show (0 : UInt64) ≠ 1 by decide +kernel) T S 0 0 (rowsDraws e) 0 _ hj
    (wordRows_counted h2 _ T hj (rowsGame_run E0 e hs hsz hsel hm) (fun _ => hnd) S hS hfalse)
  rwa [Nat.zero_add, Nat.add_zero] at h

#assert_std_axioms mle_segOf run_at runOf_wordRows wordRows_accTrue wordRows_counted
  rowsGame_run rowsGame_ok rows_sequence

end Dsig.Verifier.FlatCSound
