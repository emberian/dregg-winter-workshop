-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.SpanWindow

/-!
# `Dsig.Piop.MemRuns` — memory as run records over cells, and its agreement with cell memory

A copy or a set writes a **run record**: the destination keys `key i` and the words `val i` for the
live indices `[lo, hi)`, the words committed once as a run (`SpanWindow`, `dsig_slab::window`).
Nothing is expanded into cells when the record is written. Memory is the records, latest first,
over the cells (`RMem`); its meaning is `RMem.view`, a function `K → Option V` like `MemSpan.Run`'s
memory.

* **Write** (`RMem.put`): a copy or a set pushes its record. `put_view`: the view is the record's
  words where it has a live index for the key, the old view elsewhere; `record_writeLoop`: for a
  record of `n` words at distinct keys that is `MemSpan.writeLoop`, so `put_of_move` is the
  meaning of a copy (`MemSpan.run_moveSpan`, `SpanWindow.run_record_of_move`) and `put_of_write`
  that of a set (`MemSpan.run_writeSpan`).
* **Load** (`load_of_top`): a load of a key that the latest record covering it holds at index `i`
  reads that record's word `i`; with no record covering the key it reads the cell
  (`load_of_cell`).
* **Store** (`RMem.store`): a store to a key splits every record that holds it, around that
  index (`RunRec.cut`: `[lo, j)` and `[j + 1, hi)`), and writes the cell; only the overwritten word
  leaves the runs. `store_view`: for records whose live keys are distinct, the view after is the
  view before updated at the key, as a cell store is in `MemSpan.Run`.
* **Agreement** (`exec_view`): for every list of operations (load, store, write of a record) the
  view of the records-over-cells memory is the plain memory the same operations make, and every
  load reads the plain memory's word, so what `MemCheck.Valid` gives a trace (`run_of_valid`)
  holds of the run-record memory.

This module states the meaning. What a circuit must still show is that a load reads the latest
owner of its key at the right index. That index, `(address - base) / 8`, is data: a load inside a
run is a read of a committed run at a private position. A public one-word window
(`dsig_slab::window`) would put every load address in the proof and cost the verifier work per
load, so loads into runs go through a private-index argument: either ownership tokens over key
intervals (one token per live record piece, split by stores; per key they project to
`MemCheck` accesses, so `valid_of_checks` applies) with the run's word read by a lookup, or the
run's words entered as cell tokens when the copy lands in memory that scalar loads read. That
protocol is the next piece; its statement reduces to `MemCheck.Valid` on the projection.
-/

namespace Dsig.Piop.MemRuns

open Dsig.Piop.MemCheck

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {K V : Type} [DecidableEq K] [DecidableEq V]

/-- A run record: the key and the word of every index, live on `[lo, hi)`. -/
structure RunRec (K V : Type) where
  key : Nat → K
  val : Nat → V
  lo : Nat
  hi : Nat

/-- The first index of `[i, i + n)` whose key is `k`. -/
def idxFrom (key : Nat → K) (k : K) : Nat → Nat → Option Nat
  | _, 0 => none
  | i, n + 1 => if key i = k then some i else idxFrom key k (i + 1) n

/-- The live index of `k` in the record, the first if several. -/
def RunRec.idx (R : RunRec K V) (k : K) : Option Nat := idxFrom R.key k R.lo (R.hi - R.lo)

/-- The record's word at `k`. -/
def RunRec.look (R : RunRec K V) (k : K) : Option V := (R.idx k).map R.val

/-- The live keys are distinct. -/
def RunRec.KeyInj (R : RunRec K V) : Prop :=
  ∀ i j, R.lo ≤ i → i < R.hi → R.lo ≤ j → j < R.hi → R.key i = R.key j → i = j

/-- The record with `k`'s index taken out: the two runs around it. -/
def RunRec.cut (R : RunRec K V) (k : K) : List (RunRec K V) :=
  match R.idx k with
  | none => [R]
  | some j => [{ R with hi := j }, { R with lo := j + 1 }]

/-- Records, latest first, over cells. -/
def view : List (RunRec K V) → (K → Option V) → K → Option V
  | [], c, k => c k
  | R :: rs, c, k => (R.look k).or (view rs c k)

/-- Memory as run records over cells. -/
structure RMem (K V : Type) where
  recs : List (RunRec K V)
  cell : K → Option V

def RMem.view (M : RMem K V) : K → Option V := Dsig.Piop.MemRuns.view M.recs M.cell

/-- A copy or a set: push its record. -/
def RMem.put (M : RMem K V) (R : RunRec K V) : RMem K V := ⟨R :: M.recs, M.cell⟩

/-- A store: split every record that holds the key, write the cell. -/
def RMem.store (M : RMem K V) (k : K) (w : V) : RMem K V :=
  ⟨M.recs.flatMap (·.cut k), upd M.cell k (some w)⟩

/-! ## Indices -/

theorem idxFrom_spec (key : Nat → K) (k : K) : ∀ (n i j : Nat), idxFrom key k i n = some j →
    i ≤ j ∧ j < i + n ∧ key j = k ∧ ∀ l, i ≤ l → l < j → key l ≠ k
  | 0, _, _, h => by simp [idxFrom] at h
  | n + 1, i, j, h => by
    simp only [idxFrom] at h
    by_cases hk : key i = k
    · rw [ite_eq_left hk] at h
      cases h
      exact ⟨Nat.le_refl _, by omega, hk, fun l h1 h2 => by omega⟩
    · rw [ite_eq_right hk] at h
      obtain ⟨h1, h2, h3, h4⟩ := idxFrom_spec key k n (i + 1) j h
      refine ⟨by omega, by omega, h3, fun l hl1 hl2 => ?_⟩
      by_cases hl : l = i
      · subst hl; exact hk
      · exact h4 l (by omega) hl2

theorem idxFrom_none (key : Nat → K) (k : K) : ∀ (n i : Nat), idxFrom key k i n = none →
    ∀ l, i ≤ l → l < i + n → key l ≠ k
  | 0, _, _, l, h1, h2 => by omega
  | n + 1, i, h, l, h1, h2 => by
    simp only [idxFrom] at h
    by_cases hk : key i = k
    · rw [ite_eq_left hk] at h; cases h
    · rw [ite_eq_right hk] at h
      by_cases hl : l = i
      · subst hl; exact hk
      · exact idxFrom_none key k n (i + 1) h l (by omega) (by omega)

theorem idxFrom_none_of (key : Nat → K) (k : K) : ∀ (n i : Nat), (∀ l, i ≤ l → l < i + n → key l ≠ k) →
    idxFrom key k i n = none
  | 0, _, _ => rfl
  | n + 1, i, h => by
    simp only [idxFrom]
    rw [ite_eq_right (h i (Nat.le_refl _) (by omega))]
    exact idxFrom_none_of key k n (i + 1) fun l h1 h2 => h l (by omega) (by omega)

/-- The first index of a range split at `j`: below `j`, then `j`, then above. -/
theorem idxFrom_split (key : Nat → K) (k : K) : ∀ (a i b : Nat),
    idxFrom key k i (a + 1 + b) =
      (idxFrom key k i a).or (if key (i + a) = k then some (i + a) else idxFrom key k (i + a + 1) b)
  | 0, i, b => by
    rw [Nat.zero_add, Nat.add_comm 1 b]
    simp only [idxFrom, Nat.add_zero, Option.none_or]
  | a + 1, i, b => by
    rw [show a + 1 + 1 + b = (a + 1 + b) + 1 by omega]
    simp only [idxFrom]
    by_cases hk : key i = k
    · rw [ite_eq_left hk, ite_eq_left hk]; rfl
    · rw [ite_eq_right hk, ite_eq_right hk, idxFrom_split key k a (i + 1) b,
        show i + 1 + a = i + (a + 1) by omega]

/-! ## Cutting a record -/

/-- A cut record's two parts read every other key as the record did. -/
theorem look_cut_ne (R : RunRec K V) (k k' : K) (h : k' ≠ k) :
    view (R.cut k) (fun _ => none) k' = R.look k' := by
  unfold RunRec.cut
  cases hj : R.idx k with
  | none => simp [view]
  | some j =>
    obtain ⟨h1, h2, h3, _⟩ := idxFrom_spec R.key k _ _ _ hj
    simp only [view, Option.or_none]
    unfold RunRec.look RunRec.idx
    simp only
    have hsplit := idxFrom_split R.key k' (j - R.lo) R.lo (R.hi - (j + 1))
    rw [show j - R.lo + 1 + (R.hi - (j + 1)) = R.hi - R.lo by omega,
      show R.lo + (j - R.lo) = j by omega, ite_eq_right (by rw [h3]; exact Ne.symm h)] at hsplit
    rw [hsplit, Option.map_or]

/-- With distinct live keys, the cut parts hold the cut key nowhere. -/
theorem look_cut_self (R : RunRec K V) (hR : R.KeyInj) (k : K) :
    view (R.cut k) (fun _ => none) k = none := by
  unfold RunRec.cut
  cases hj : R.idx k with
  | none => simp [view, RunRec.look, hj]
  | some j =>
    obtain ⟨h1, h2, h3, h4⟩ := idxFrom_spec R.key k _ _ _ hj
    simp only [view, Option.or_none, RunRec.look, RunRec.idx]
    rw [idxFrom_none_of R.key k (j - R.lo) R.lo (fun l hl1 hl2 => h4 l hl1 (by omega)),
      idxFrom_none_of R.key k (R.hi - (j + 1)) (j + 1) (fun l hl1 hl2 hk =>
        absurd (hR l j (by omega) (by omega) h1 (by omega) (hk.trans h3.symm)) (by omega))]
    rfl

theorem view_cons (R : RunRec K V) (rs : List (RunRec K V)) (c : K → Option V) (k : K) :
    view (R :: rs) c k = (R.look k).or (view rs c k) := rfl

theorem view_append (a b : List (RunRec K V)) (c : K → Option V) (k : K) :
    view (a ++ b) c k = (view a (fun _ => none) k).or (view b c k) := by
  induction a with
  | nil => simp [view]
  | cons R a ih => simp only [List.cons_append, view, ih, Option.or_assoc]

/-! ## The operations' meanings -/

theorem put_view (M : RMem K V) (R : RunRec K V) (k : K) :
    (M.put R).view k = (R.look k).or (M.view k) := rfl

/-- **Load from a run**: when the latest record holding `k` holds it at index `i`, the view is that
record's word `i`. -/
theorem load_of_top (pre : List (RunRec K V)) (R : RunRec K V) (rest : List (RunRec K V)) (c : K → Option V)
    (k : K) (i : Nat) (hpre : ∀ P ∈ pre, P.look k = none) (hi : R.idx k = some i) :
    view (pre ++ R :: rest) c k = some (R.val i) := by
  rw [view_append]
  have : view pre (fun _ => none) k = none := by
    clear hi
    induction pre with
    | nil => rfl
    | cons P pre ih =>
      simp only [view, hpre P (List.mem_cons_self ..), Option.none_or]
      exact ih fun Q hQ => hpre Q (List.mem_cons_of_mem P hQ)
  rw [this, Option.none_or, view_cons]
  simp [RunRec.look, hi]

/-- **Load from a cell**: with no record holding `k`, the view is the cell. -/
theorem load_of_cell (rs : List (RunRec K V)) (c : K → Option V) (k : K) (h : ∀ R ∈ rs, R.look k = none) :
    view rs c k = c k := by
  induction rs with
  | nil => rfl
  | cons R rs ih =>
    simp only [view, h R (List.mem_cons_self ..), Option.none_or]
    exact ih fun Q hQ => h Q (List.mem_cons_of_mem R hQ)

theorem view_flatMap_cut_ne (k k' : K) (h : k' ≠ k) (c : K → Option V) :
    ∀ rs : List (RunRec K V), view (rs.flatMap (·.cut k)) c k' = view rs c k'
  | [] => rfl
  | R :: rs => by
    rw [List.flatMap_cons, view_append, look_cut_ne R k k' h, view_flatMap_cut_ne k k' h c rs]
    rfl

theorem view_flatMap_cut_self (k : K) (c : K → Option V) :
    ∀ rs : List (RunRec K V), (∀ R ∈ rs, R.KeyInj) → view (rs.flatMap (·.cut k)) c k = c k
  | [], _ => rfl
  | R :: rs, h => by
    rw [List.flatMap_cons, view_append, look_cut_self R (h R (List.mem_cons_self ..)) k, Option.none_or]
    exact view_flatMap_cut_self k c rs fun Q hQ => h Q (List.mem_cons_of_mem R hQ)

/-- **A store splits the runs that hold the key and writes the cell**: for records whose live keys
are distinct, the view after is the view before updated at the key, as a cell store is in
`MemSpan.Run` (`run_single`). -/
theorem view_upd_ne (k k' : K) (h : k' ≠ k) (c : K → Option V) (x : Option V) :
    ∀ rs : List (RunRec K V), view rs (upd c k x) k' = view rs c k'
  | [] => upd_ne h
  | R :: rs => by simp only [view, view_upd_ne k k' h c x rs]

theorem store_view (M : RMem K V) (hM : ∀ R ∈ M.recs, R.KeyInj) (k : K) (w : V) :
    (M.store k w).view = upd M.view k (some w) := by
  funext k'
  unfold RMem.view RMem.store
  by_cases h : k' = k
  · subst h
    rw [upd_self, view_flatMap_cut_self k' _ _ hM]
    exact upd_self _ _ _
  · rw [upd_ne h, view_flatMap_cut_ne k k' h, view_upd_ne k k' h]

/-! ## A copy and a set are records -/

/-- A record of `n` words from index `0` at distinct keys reads as `writeLoop`. -/
theorem record_writeLoop (dst : Nat → K) (A : Nat → V) (m : K → Option V) :
    ∀ n, (∀ i j, i < n → j < n → dst i = dst j → i = j) →
      ∀ k, ((⟨dst, A, 0, n⟩ : RunRec K V).look k).or (m k) = writeLoop m dst A n k
  | 0, _, k => by simp [RunRec.look, RunRec.idx, idxFrom, writeLoop]
  | n + 1, hinj, k => by
    have ih := record_writeLoop dst A m n (fun i j hi hj => hinj i j (by omega) (by omega)) k
    simp only [RunRec.look, RunRec.idx, Nat.sub_zero] at ih ⊢
    rw [show n + 1 = n + 1 + 0 by rfl, idxFrom_split dst k n 0 0, Nat.zero_add]
    simp only [writeLoop]
    by_cases hk : dst n = k
    · subst hk
      rw [ite_eq_left rfl, upd_self,
        idxFrom_none_of dst (dst n) n 0 (fun l _ hl he => absurd (hinj l n (by omega) (by omega) he) (by omega))]
      rfl
    · rw [ite_eq_right hk, show idxFrom dst k (n + 1) 0 = none from rfl, Option.or_none,
        upd_ne (Ne.symm hk), ih]

/-- **A copy is a record**: a move span from a source holding `A` (a frozen source,
`SpanWindow.frozen_of_run`) leaves the memory the records-over-cells view gives after pushing the
record `(dst, A)` on `M`, when `M`'s view was the memory before and the destination keys are
distinct. -/
theorem put_of_move (M : RMem K V) (src dst : Nat → K) (tr tw : Nat → Nat) (v old : Nat → V) (n : Nat)
    (m' : K → Option V) (A : Nat → V)
    (hinj : ∀ i j, i < n → j < n → dst i = dst j → i = j)
    (hA : ∀ j < n, M.view (src j) = some (A j))
    (h : Run M.view (moveSpan src dst tr tw v old n) m') :
    (M.put ⟨dst, A, 0, n⟩).view = m' := by
  obtain ⟨_, hm⟩ := SpanWindow.run_record_of_move src dst tr tw v old n M.view m' A hA h
  funext k
  rw [put_view, record_writeLoop dst A M.view n hinj k, hm]

/-- **A set is a record**: a write span of the words `w` (a constant for `memset`) leaves the view
after pushing the record `(dst, w)`. -/
theorem put_of_write (M : RMem K V) (dst : Nat → K) (tm : Nat → Nat) (w old : Nat → V) (n : Nat)
    (m' : K → Option V) (hinj : ∀ i j, i < n → j < n → dst i = dst j → i = j)
    (h : Run M.view (writeSpan dst tm w old n) m') :
    (M.put ⟨dst, w, 0, n⟩).view = m' := by
  obtain ⟨hm, _⟩ := (run_writeSpan dst tm w old n M.view m').1 h
  funext k
  rw [put_view, record_writeLoop dst w M.view n hinj k, hm]

/-! ## Agreement with cell memory -/

/-- A memory operation of a trace: a load reading `v`, a store writing `w`, or a copy or set writing
a record. -/
inductive MOp (K V : Type) where
  | load (k : K) (v : V)
  | store (k : K) (w : V)
  | put (R : RunRec K V)

/-- The plain memory an operation leaves, and what it requires of the memory before (a load reads
the memory's word). -/
def MOp.apply : MOp K V → (K → Option V) → K → Option V
  | .load _ _, m => m
  | .store k w, m => upd m k (some w)
  | .put R, m => fun k => (R.look k).or (m k)

def MOp.ok : MOp K V → (K → Option V) → Prop
  | .load k v, m => m k = some v
  | .store _ _, _ => True
  | .put _, _ => True

/-- The operation on the records-over-cells memory. -/
def MOp.exec : MOp K V → RMem K V → RMem K V
  | .load _ _, M => M
  | .store k w, M => M.store k w
  | .put R, M => M.put R

/-- Records whose live keys are distinct. -/
def MOp.Inj : MOp K V → Prop
  | .put R => R.KeyInj
  | _ => True

/-- The plain memory of a trace, and that each load reads it. -/
def runOps : (K → Option V) → List (MOp K V) → (K → Option V) → Prop
  | m, [], m' => m' = m
  | m, op :: ops, m' => op.ok m ∧ runOps (op.apply m) ops m'

/-- Each load of the trace reads the records-over-cells memory as it stands at the load. -/
def okR : RMem K V → List (MOp K V) → Prop
  | _, [] => True
  | M, op :: ops => op.ok M.view ∧ okR (op.exec M) ops

/-- The parts of a cut record keep distinct live keys. -/
theorem cut_keyInj (R : RunRec K V) (hR : R.KeyInj) (k : K) : ∀ P ∈ R.cut k, P.KeyInj := by
  unfold RunRec.cut
  cases hj : R.idx k with
  | none => intro P hP; simp only [List.mem_singleton] at hP; subst hP; exact hR
  | some j =>
    obtain ⟨h1, h2, _, _⟩ := idxFrom_spec R.key k _ _ _ hj
    intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl
    · intro a b ha1 ha2 hb1 hb2 he
      exact hR a b ha1 (by simp only at ha2; omega) hb1 (by simp only at hb2; omega) he
    · intro a b ha1 ha2 hb1 hb2 he
      exact hR a b (by simp only at ha1; omega) ha2 (by simp only at hb1; omega) hb2 he

/-- One operation on the records-over-cells memory moves its view as the operation moves plain
memory, and keeps the records' live keys distinct. -/
theorem exec_step (op : MOp K V) (M : RMem K V) (hM : ∀ R ∈ M.recs, R.KeyInj) (hop : op.Inj) :
    (op.exec M).view = op.apply M.view ∧ ∀ R ∈ (op.exec M).recs, R.KeyInj := by
  cases op with
  | load k v => exact ⟨rfl, hM⟩
  | put R =>
    refine ⟨funext fun k => rfl, fun Q hQ => ?_⟩
    rcases List.mem_cons.1 hQ with rfl | hQ
    · exact hop
    · exact hM Q hQ
  | store k w =>
    refine ⟨store_view M hM k w, fun R hR => ?_⟩
    obtain ⟨Q, hQ, hRQ⟩ := List.mem_flatMap.1 hR
    exact cut_keyInj Q (hM Q hQ) k R hRQ

/-- **The run-record memory agrees with the plain memory.** For every trace whose records have
distinct live keys, from a records-over-cells memory whose records have distinct live keys: the
plain memory run of the trace from the view reaches `m'` exactly when every load reads the
records-over-cells memory as it stands and its final view is `m'`. So what `MemCheck.Valid` gives
a trace of cell accesses (`MemSpan.run_of_valid`) holds of the run-record memory that serves it. -/
theorem exec_agrees : ∀ (ops : List (MOp K V)) (M : RMem K V), (∀ R ∈ M.recs, R.KeyInj) →
    (∀ op ∈ ops, op.Inj) → ∀ m', runOps M.view ops m' ↔ okR M ops ∧ (ops.foldl (fun N op => op.exec N) M).view = m'
  | [], M, _, _, m' => by
    simp only [runOps, okR, List.foldl_nil, true_and]
    exact eq_comm
  | op :: ops, M, hM, hops, m' => by
    obtain ⟨hv, hM'⟩ := exec_step op M hM (hops op (List.mem_cons_self ..))
    have ih := exec_agrees ops (op.exec M) hM' (fun o ho => hops o (List.mem_cons_of_mem op ho)) m'
    simp only [runOps, okR, List.foldl_cons]
    rw [← hv, ih, and_assoc]

end Dsig.Piop.MemRuns
