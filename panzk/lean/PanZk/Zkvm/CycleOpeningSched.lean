-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Sheetpan.OpeningSchedC
import Dsig.ConcreteSecurity.BinPcsCycle
import PanZk.Zkvm.TransparentOpening

/-! # The replay of a child's opening follows the opening verifier

`Dsig.Sheetpan.OpeningSchedC.run` and `pool` are the programs `dsig-sheetpan` runs to replay the transcript of an
opening a cycle key verifies into the words of a data segment. Here they are run at a model instance whose token is the
list of their steps, and the steps are read as transcript calls, a word at a time (`calls`: a step that absorbs `n`
extension values is `5 n` words absorbed, one that draws an extension value is five words drawn, and so on).

The opening verifier's own order is `PanZk.Zkvm.TransparentOpening.coinsO r offs`: the event list that
`Dsig.Spine.BinPcsVerify.coinsBound` runs, word by word, from the aligned state its statement is bound to
(`TransparentOpeningCoins.coinsBound_runT`). Its events are read as calls with their arena offsets erased
(`callOf`).

* `calls_run`: for a row of three fold stages with 48-byte digests and an arena of one claim, the calls of `run` at the
  row's sizes are the calls of `coinsO`, in order.
* `calls_run_chain`, `calls_run_tree`: that at the two rows a cycle key opens under
  (`Dsig.ConcreteSecurity.BinPcsPlan.cycleRows`), with the sizes `transcript::record` passes for them.
* `calls_pool`: the calls of `pool` are `poolHead`, then the calls of `coinsO` after its lanes, `eta` and `alpha`: a
  pooled opening runs the rounds of an opening of one table. `poolHead` is `pool`'s own beginning in closed form (the
  restart, every table's state, the count, the alignment, every table's lanes, three coins and the index rounds). No
  Lean definition states the coin order of `dsig_binfield::pcs::forest::verify`, so `poolHead` is compared with
  nothing here.

What this does not say: which word each step names (the layout is the programs' own, and the rows that read the words
are the pieces `transition/wrap` installs there), that Rust passes the programs the sizes of the opening's parameters,
and that the recorder's calls are the transcript's (the tape: `PanZk.Zkvm.CycleTapeReplay`,
`PanZk.Zkvm.CycleTranscriptCheck`). -/
namespace PanZk.Zkvm.CycleOpeningSched

open Dsig.Sheetpan.OpeningSchedC
open PanZk.Zkvm.TransparentOpening (OEv wordsO drawsO pairO foldRoundO tailRoundO roundsO stagesO lanesO finalO coinsO)
open PanZk.Zkvm.SemVmTranscript (StreamOffsets digestWords)
open Dsig.ConcreteSecurity.BinPcsPlan (Row cycleRows)

set_option autoImplicit false

/-- One step of a replay. -/
structure Ev where
  kind : UInt64
  tag : UInt64
  seg : UInt64
  w : UInt64
  n : UInt64
  deriving Repr, DecidableEq, Inhabited

/-- The model instance: the token is the list of steps so far. -/
instance model : Ops (List Ev) := ⟨fun t kind tag seg w n => t ++ [⟨kind, tag, seg, w, n⟩]⟩

/-- A call of a transcript: a word absorbed, a word drawn, a new duplex, an alignment. -/
inductive Call where
  | word
  | draw
  | restart
  | align
  deriving Repr, DecidableEq, Inhabited

/-- A step as transcript calls (the kinds at `Dsig.Sheetpan.OpeningSchedC`): an extension value is five words, and
    the count is one absorbed word. -/
def callsOf (e : Ev) : List Call :=
  if e.kind = 0 then List.replicate (5 * e.n.toNat) .word
  else if e.kind = 1 then List.replicate e.n.toNat .word
  else if e.kind = 2 then [.word]
  else if e.kind = 3 then [.restart]
  else if e.kind = 4 then [.align]
  else if e.kind = 5 then List.replicate 5 .draw
  else if e.kind = 6 then [.draw]
  else []

def calls (es : List Ev) : List Call := es.flatMap callsOf

/-- An event of the opening verifier as a call, its arena offset erased. -/
def callOf : OEv → Call
  | .abs _ => .word
  | .draw => .draw

/-! ## Lists -/

theorem rep_add {α : Type} (a b : Nat) (x : α) : List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with
  | zero => simp
  | succ a ih => rw [List.replicate_succ, List.cons_append, ih, show a + 1 + b = (a + b) + 1 by omega, List.replicate_succ]

theorem flatMap_const {α : Type} (m : Nat) (e : List α) :
    ((List.range m).flatMap fun _ => e) = (List.replicate m e).flatten := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ']
    simp

theorem flatten_single {α : Type} (n : Nat) (b : α) : (List.replicate n [b]).flatten = List.replicate n b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, ih, List.replicate_succ]; rfl

theorem flatten_rep {α : Type} (n k : Nat) (a : α) :
    (List.replicate n (List.replicate k a)).flatten = List.replicate (k * n) a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, ih, rep_add, Nat.mul_succ, Nat.add_comm]

theorem map_const_range {α : Type} (n : Nat) (a : α) : (List.range n).map (fun _ => a) = List.replicate n a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, ih, List.replicate_succ']; rfl

/-! ## Loops -/

theorem loop_from {α : Type} (n : UInt64) (f : α → UInt64 → α) (i : UInt64) (acc : α) :
    loop n f i acc =
      (List.range' i.toNat (n.toNat - i.toNat)).foldl (fun a k => f a (UInt64.ofNat k)) acc := by
  induction i, acc using loop.induct n f with
  | case1 i acc h ih =>
    rw [loop, dite_eq_left_of_eq_true (eq_true h), ih]
    have h' : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.1 h
    have hn : n.toNat < 2 ^ 64 := n.toNat_lt
    have hi : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    rw [hi, show n.toNat - i.toNat = (n.toNat - (i.toNat + 1)) + 1 by omega, List.range'_succ]
    simp [UInt64.ofNat_toNat]
  | case2 i acc h =>
    rw [loop, dite_eq_right_of_eq_false (eq_false h)]
    have : n.toNat ≤ i.toNat := by
      have := mt UInt64.lt_iff_toNat_lt.2 h; omega
    simp [show n.toNat - i.toNat = 0 by omega]

theorem loop_eq {α : Type} (n : UInt64) (f : α → UInt64 → α) (acc : α) :
    loop n f 0 acc = (List.range n.toNat).foldl (fun a k => f a (UInt64.ofNat k)) acc := by
  rw [loop_from]; simp [List.range_eq_range']

theorem calls_append (a b : List Ev) : calls (a ++ b) = calls a ++ calls b := List.flatMap_append

theorem calls_nil : calls [] = [] := rfl

/-- A loop whose body adds the calls `c` adds them once for each turn. -/
theorem calls_loop (n : UInt64) (f : List Ev → UInt64 → List Ev) (c : List Call)
    (h : ∀ t i, calls (f t i) = calls t ++ c) (t : List Ev) :
    calls (loop n f 0 t) = calls t ++ (List.replicate n.toNat c).flatten := by
  rw [loop_eq, ← flatMap_const]
  generalize n.toNat = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append]
    simp [h, ih, List.flatMap_append, List.append_assoc]

/-! ## The steps -/

theorem calls_step (t : List Ev) (kind tag seg w n : UInt64) :
    calls (Ops.step t kind tag seg w n) = calls t ++ callsOf ⟨kind, tag, seg, w, n⟩ := by
  simp [Ops.step, calls]

theorem calls_exts (t : List Ev) (g s w n : UInt64) :
    calls (exts t g s w n) = calls t ++ List.replicate (5 * n.toNat) .word := by
  rw [exts, calls_step]; rfl

theorem calls_words (t : List Ev) (g s w n : UInt64) :
    calls (words t g s w n) = calls t ++ List.replicate n.toNat .word := by
  rw [words, calls_step]; rfl

theorem calls_count (t : List Ev) (n : UInt64) : calls (count t n) = calls t ++ [.word] := by
  rw [count, calls_step]; rfl

theorem calls_restart (t : List Ev) : calls (restart t) = calls t ++ [.restart] := by
  rw [restart, calls_step]; rfl

theorem calls_align (t : List Ev) : calls (align t) = calls t ++ [.align] := by
  rw [align, calls_step]; rfl

theorem calls_coin (t : List Ev) (g w : UInt64) : calls (coin t g w) = calls t ++ List.replicate 5 .draw := by
  rw [coin, calls_step]; rfl

theorem calls_word (t : List Ev) (g w : UInt64) : calls (word t g w) = calls t ++ [.draw] := by
  rw [word, calls_step]; rfl

theorem calls_coin2 (t : List Ev) (g w h v : UInt64) :
    calls (coin (coin t g w) h v) = calls t ++ List.replicate 10 .draw := by
  rw [calls_coin, calls_coin, List.append_assoc, rep_add]

theorem calls_coin3 (t : List Ev) (g w h v i u : UInt64) :
    calls (coin (coin (coin t g w) h v) i u) = calls t ++ List.replicate 15 .draw := by
  rw [calls_coin, calls_coin2, List.append_assoc, rep_add]

/-- A fold round: its two terms and its two fold terms absorbed, its two coins drawn. -/
def foldCalls : List Call := List.replicate 20 .word ++ List.replicate 10 .draw

/-- A round after the folds: its two terms absorbed, its coin drawn. -/
def tailCalls : List Call := List.replicate 10 .word ++ List.replicate 5 .draw

/-- An opening of one table from its first fold round to its last draw: three stages of `k0`, `k1` and `k2` fold
    rounds with a six-word inner root after the first and the second, the `n` coefficients of the final polynomial,
    `fv` more rounds, the nonce, the work draw and `q` query draws. -/
def roundCalls (k0 k1 k2 n fv q : Nat) : List Call :=
  (List.replicate k0 foldCalls).flatten ++ List.replicate 6 .word ++ (List.replicate k1 foldCalls).flatten ++
    List.replicate 6 .word ++ (List.replicate k2 foldCalls).flatten ++ List.replicate (5 * n) .word ++
    (List.replicate fv tailCalls).flatten ++ [.word, .draw] ++ List.replicate q .draw

theorem calls_foldRound (t : List Ev) (i : UInt64) : calls (foldRound t i) = calls t ++ foldCalls := by
  unfold foldRound
  simp only [calls_coin, calls_exts, List.append_assoc]
  rfl

theorem calls_tailRound (t : List Ev) (i : UInt64) : calls (tailRound t i) = calls t ++ tailCalls := by
  unfold tailRound
  simp only [calls_coin, calls_exts, List.append_assoc]
  rfl

/-- A round over the table index: its two terms absorbed, its coin drawn. -/
theorem calls_indexRound (t : List Ev) (j : UInt64) :
    calls (coin (exts t 15 0 (34840 + 24 * j) 2) 16 (34840 + 24 * j + 16)) =
      calls t ++ (List.replicate 10 .word ++ List.replicate 5 .draw) := by
  rw [calls_coin, calls_exts, List.append_assoc]
  rfl

theorem calls_stage (t : List Ev) (b k : UInt64) :
    calls (stage t b k) = calls t ++ (List.replicate k.toNat foldCalls).flatten := by
  unfold stage
  rw [calls_loop k _ foldCalls (fun t j => calls_foldRound t (b + j))]

/-- **The calls of `rounds`.** -/
theorem calls_rounds (t : List Ev) (k0 k1 k2 fv q : UInt64) :
    calls (rounds t k0 k1 k2 fv q) =
      calls t ++ roundCalls k0.toNat k1.toNat k2.toNat ((1 <<< fv) + 1).toNat fv.toNat q.toNat := by
  unfold rounds
  simp only [calls_words, calls_word, calls_exts, calls_stage,
    calls_loop fv _ tailCalls (fun t j => calls_tailRound t (k0 + k1 + k2 + j)),
    calls_loop q _ [Call.draw] (fun t i => calls_word t 12 (34106 + i)), flatten_single, roundCalls,
    List.append_assoc]
  rfl

/-! ## The opening verifier's events as calls -/

theorem wordsO_call (o : Option Nat) (n : Nat) : (wordsO o n).map callOf = List.replicate n .word := by
  unfold wordsO
  rw [List.map_map]
  exact map_const_range n Call.word

theorem drawsO_call (n : Nat) : (drawsO n).map callOf = List.replicate n .draw := by
  unfold drawsO
  rw [List.map_replicate]
  rfl

theorem foldRoundO_call (offs : StreamOffsets) (i : Nat) : (foldRoundO offs i).map callOf = foldCalls := by
  unfold foldRoundO pairO
  simp only [List.map_append, wordsO_call, drawsO_call]
  rfl

theorem tailRoundO_call (offs : StreamOffsets) (i : Nat) : (tailRoundO offs i).map callOf = tailCalls := by
  unfold tailRoundO pairO
  simp only [List.map_append, wordsO_call, drawsO_call]
  rfl

theorem roundsO_call (f : Nat → List OEv) (c : List Call) (h : ∀ i, (f i).map callOf = c) :
    ∀ i n, (roundsO f i n).map callOf = (List.replicate n c).flatten
  | _, 0 => rfl
  | i, n + 1 => by
    rw [roundsO, List.map_append, h, roundsO_call f c h (i + 1) n, List.replicate_succ, List.flatten_cons]

theorem flatMap_call {α : Type} (l : List α) (f : α → List OEv) (c : List Call) (h : ∀ a, (f a).map callOf = c) :
    (l.flatMap f).map callOf = (List.replicate l.length c).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.map_append, h, ih, List.length_cons, List.replicate_succ, List.flatten_cons]

theorem lanesO_call (offs : StreamOffsets) (hl : offs.lanes.length = 1) :
    (lanesO offs).map callOf = List.replicate 320 .word := by
  unfold lanesO
  rw [flatMap_call offs.lanes _ (List.replicate 320 .word) (fun o => by
    rw [flatMap_call (List.range 64) _ (List.replicate 5 .word) (fun u => wordsO_call _ 5), List.length_range,
      flatten_rep]), hl, flatten_rep, Nat.mul_one]

theorem finalO_call (r : Row) (offs : StreamOffsets) :
    (finalO r offs).map callOf = List.replicate (5 * (2 ^ r.finalVars + 1)) .word := by
  unfold finalO
  rw [flatMap_call (List.range (2 ^ r.finalVars + 1)) _ (List.replicate 5 .word) (fun i => wordsO_call _ 5),
    List.length_range, flatten_rep]

/-- The fold stages of a row with three, their inner roots six words. -/
theorem stagesO_call (offs : StreamOffsets) (k0 k1 k2 : Nat) :
    (stagesO 6 offs 3 [k0, k1, k2] 0 0).map callOf =
      (List.replicate k0 foldCalls).flatten ++ List.replicate 6 .word ++ (List.replicate k1 foldCalls).flatten ++
        List.replicate 6 .word ++ (List.replicate k2 foldCalls).flatten := by
  have h := roundsO_call _ _ (foldRoundO_call offs)
  simp only [stagesO, Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte, Nat.lt_irrefl, List.map_append,
    List.append_nil, h, wordsO_call, List.append_assoc]

/-- **The calls of the opening verifier's events**, for a row of three fold stages with 48-byte digests and an arena
    of one claim: the claim's lanes, `eta` and `alpha`, then the rounds. -/
theorem coinsO_call (r : Row) (offs : StreamOffsets) (k0 k1 k2 : Nat) (hf : r.folds = [k0, k1, k2])
    (hl : offs.lanes.length = 1) (hd : r.target.digestBytes = 48) :
    (coinsO r offs).map callOf =
      List.replicate 320 .word ++ List.replicate 10 .draw ++
        roundCalls k0 k1 k2 (2 ^ r.finalVars + 1) r.finalVars r.queries := by
  have hdw : digestWords r = 6 := by unfold digestWords; rw [hd]
  unfold coinsO
  rw [hf, hdw]
  simp only [List.map_append, lanesO_call offs hl, drawsO_call, List.length_cons, List.length_nil, Nat.zero_add,
    Nat.reduceAdd, stagesO_call, finalO_call, roundsO_call _ _ (tailRoundO_call offs), roundCalls, List.append_assoc]
  rfl

/-! ## The replays -/

theorem fits_final {k0 k1 k2 fv q : UInt64} (h : fits k0 k1 k2 fv q = true) : fv.toNat ≤ 12 := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at h
  exact UInt64.le_iff_toNat_le.1 h.1.1.2

theorem final_small : ∀ f, f < 13 → ((1 <<< UInt64.ofNat f) + 1 : UInt64).toNat = 2 ^ f + 1 := by decide +kernel

/-- The final polynomial of `fv ≤ 12` variables has `2 ^ fv + 1` coefficients. -/
theorem final_count (fv : UInt64) (h : fv.toNat ≤ 12) : ((1 <<< fv) + 1).toNat = 2 ^ fv.toNat + 1 := by
  have := final_small fv.toNat (by omega)
  rwa [UInt64.ofNat_toNat] at this

/-- **The replay of an opening of one table makes the opening verifier's calls.** `r` is a row of three fold stages
    with 48-byte digests, `offs` the arena offsets of an opening of one claim, and `run` is given the row's sizes
    (`hf`, `hv`, `hq`), which fit the data segment (`hfit`). The words `run` absorbs and draws, in order, are those of
    `coinsO r offs`, the events `BinPcsVerify.coinsBound` runs from the aligned state. -/
theorem calls_run (r : Row) (offs : StreamOffsets) (k0 k1 k2 fv q : UInt64)
    (hf : r.folds = [k0.toNat, k1.toNat, k2.toNat]) (hv : r.finalVars = fv.toNat) (hq : r.queries = q.toNat)
    (hl : offs.lanes.length = 1) (hd : r.target.digestBytes = 48) (hfit : fits k0 k1 k2 fv q = true) :
    calls (run (T := List Ev) [] k0 k1 k2 fv q) = (coinsO r offs).map callOf := by
  rw [coinsO_call r offs _ _ _ hf hl hd, hv, hq, ← final_count fv (fits_final hfit)]
  unfold run
  rw [ite_eq_left_of_eq_true _ _ (eq_true hfit), calls_rounds, calls_coin2, calls_exts, calls_nil, List.nil_append]
  rfl

/-- The opening of a chain registration: 27 variables, folds `[6, 3, 3]`, 87 queries. -/
theorem calls_run_chain (offs : StreamOffsets) (hl : offs.lanes.length = 1) :
    calls (run (T := List Ev) [] 6 3 3 9 87) = (coinsO (cycleRows[0]'(by decide)) offs).map callOf :=
  calls_run _ offs 6 3 3 9 87 rfl rfl rfl hl rfl (by decide)

/-- The opening of a tree registration: 28 variables, folds `[6, 4, 3]`, 87 queries. -/
theorem calls_run_tree (offs : StreamOffsets) (hl : offs.lanes.length = 1) :
    calls (run (T := List Ev) [] 6 4 3 9 87) = (coinsO (cycleRows[1]'(by decide)) offs).map callOf :=
  calls_run _ offs 6 4 3 9 87 rfl rfl rfl hl rfl (by decide)

/-- An arena of one claim. -/
example : ∃ offs : StreamOffsets, offs.lanes.length = 1 := ⟨{ (default : StreamOffsets) with lanes := [0] }, rfl⟩

/-- The beginning of one opening of `2 ^ kx` tables: a new duplex, every table's 25-word state, the count, an
    alignment, every table's 64 lane evaluations, `eta`, `alpha` and the batching coin, and for each of the `kx`
    rounds over the table index its two terms and its coin. -/
def poolHead (kx : Nat) : List Call :=
  [.restart] ++ (List.replicate (2 ^ kx) (List.replicate 25 .word)).flatten ++ [.word, .align] ++
    (List.replicate (2 ^ kx) (List.replicate 320 .word)).flatten ++ List.replicate 15 .draw ++
    (List.replicate kx (List.replicate 10 .word ++ List.replicate 5 .draw)).flatten

theorem tables_small : ∀ k, k < 5 → ((1 : UInt64) <<< UInt64.ofNat k).toNat = 2 ^ k := by decide +kernel

theorem tables_count (kx : UInt64) (h : kx ≤ 4) : ((1 : UInt64) <<< kx).toNat = 2 ^ kx.toNat := by
  have h' : kx.toNat ≤ 4 := UInt64.le_iff_toNat_le.1 h
  have := tables_small kx.toNat (by omega)
  rwa [UInt64.ofNat_toNat] at this

/-- **The replay of one opening of several tables**, at sizes that fit and `1 ≤ kx ≤ 4`: `poolHead`, then the calls
    of `rounds`. -/
theorem calls_pool_rounds (kx halves k0 k1 k2 fv q : UInt64) (hfit : fits k0 k1 k2 fv q = true) (h1 : 1 ≤ kx)
    (h4 : kx ≤ 4) :
    calls (pool (T := List Ev) [] kx halves k0 k1 k2 fv q) =
      poolHead kx.toNat ++ roundCalls k0.toNat k1.toNat k2.toNat ((1 <<< fv) + 1).toNat fv.toNat q.toNat := by
  have hc : (fits k0 k1 k2 fv q && decide (1 ≤ kx) && decide (kx ≤ 4)) = true := by simp [hfit, h1, h4]
  unfold pool
  rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
  simp only [calls_rounds, calls_coin3, calls_align, calls_count, calls_restart, calls_nil, List.nil_append,
    calls_loop (1 <<< kx) _ (List.replicate 25 Call.word) (fun t i => calls_words t 13 i (34048 - origin halves i) 25),
    calls_loop (1 <<< kx) _ (List.replicate 320 Call.word) (fun t i => calls_exts t 0 i (34320 - origin halves i) 64),
    calls_loop kx _ (List.replicate 10 Call.word ++ List.replicate 5 Call.draw) calls_indexRound,
    tables_count kx h4, poolHead, List.append_assoc]
  rfl

/-- **A pooled opening runs the rounds of an opening of one table.** For a row and an arena as in `calls_run`, the
    calls of `pool` are `poolHead`, then the calls of `coinsO r offs` after the 320 words of its lanes and the ten of
    `eta` and `alpha`. -/
theorem calls_pool (r : Row) (offs : StreamOffsets) (kx halves k0 k1 k2 fv q : UInt64)
    (hf : r.folds = [k0.toNat, k1.toNat, k2.toNat]) (hv : r.finalVars = fv.toNat) (hq : r.queries = q.toNat)
    (hl : offs.lanes.length = 1) (hd : r.target.digestBytes = 48) (hfit : fits k0 k1 k2 fv q = true) (h1 : 1 ≤ kx)
    (h4 : kx ≤ 4) :
    calls (pool (T := List Ev) [] kx halves k0 k1 k2 fv q) =
      poolHead kx.toNat ++ ((coinsO r offs).map callOf).drop 330 := by
  rw [calls_pool_rounds kx halves k0 k1 k2 fv q hfit h1 h4, coinsO_call r offs _ _ _ hf hl hd, hv, hq,
    ← final_count fv (fits_final hfit),
    List.drop_left' (by rw [List.length_append, List.length_replicate, List.length_replicate])]

/-- A pooled opening of two tables of a tree registration. -/
example (offs : StreamOffsets) (hl : offs.lanes.length = 1) :
    calls (pool (T := List Ev) [] 1 2 6 4 3 9 87) =
      poolHead 1 ++ ((coinsO (cycleRows[1]'(by decide)) offs).map callOf).drop 330 :=
  calls_pool _ offs 1 2 6 4 3 9 87 rfl rfl rfl hl rfl (by decide) (by decide) (by decide)

#assert_std_axioms calls_rounds coinsO_call calls_run calls_run_chain calls_run_tree calls_pool_rounds calls_pool

end PanZk.Zkvm.CycleOpeningSched
