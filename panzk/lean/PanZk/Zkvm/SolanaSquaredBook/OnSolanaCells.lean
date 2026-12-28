-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaKept

/-!
# Copying a span's records into stable cells

Use a Table in cell order. Its length is the next free cell. Each hint is a
global cell number after resolving the account slot and offset in the instruction.
Only the proved new bit can append. The copy never has to search for a key.

`FlagPuts.copy` derives absence from the old leaf opened by the put. Even though
the hints are outside the digest, every successful copy preserves uniqueness.
`Shown.copy_has` relates the cells to the append-only history of `Table.Shown.has`.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.Keep

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

def cellsPerShard : Nat := 54612
def shardOf (i : Nat) := i / cellsPerShard
def offsetOf (i : Nat) := 160 + 192 * (i % cellsPerShard)

theorem cell_address (i : Nat) :
    shardOf i * cellsPerShard + (offsetOf i - 160) / 192 = i ∧
    160 ≤ offsetOf i ∧ offsetOf i + 192 ≤ 10 * 1024 * 1024 := by
  unfold shardOf offsetOf cellsPerShard
  omega

abbrev Rows := List (List Dg)

/-- One six-block record per occupied cell, with distinct keys. -/
def Cells (rs : Rows) : Prop :=
  (∀ R ∈ rs, R.length = 6) ∧ rs.Pairwise (fun R S => R.head? ≠ S.head?)

/-- An existing key must be found at the named position. A fresh key takes
exactly the next position, even if another account has unused capacity. -/
def write (rs : Rows) (e : Entry) (i : Nat) : Option Rows :=
  if e.new then
    if i = rs.length then some (rs ++ [e.record]) else none
  else
    match rs.drop i with
    | [] => none
    | R :: tail =>
      if R.head? = e.record.head? then some (rs.take i ++ e.record :: tail) else none

def copy : Rows → List Entry → List Nat → Option Rows
  | rs, [], [] => some rs
  | rs, e :: es, i :: is => (write rs e i).bind fun us => copy us es is
  | _, _, _ => none

def additions (es : List Entry) := (es.filter Entry.new).length

/-- What is true of the rows after a copy, compared with appending the
same records to the history. -/
structure Copied (rs : Rows) (es : List Entry) (us : Rows) : Prop where
  cells : Cells us
  size : us.length = rs.length + additions es
  fromRows : ∀ R ∈ us, R ∈ rs ++ records es
  last : ∀ i, lastAt us i = lastAt (rs ++ records es) i

variable {rs us : Rows} {e : Entry} {es : List Entry} {k : Dg}

theorem write_new (h : e.new = true) (i : Nat) :
    write rs e i = some us ↔ i = rs.length ∧ us = rs ++ [e.record] := by
  by_cases hi : i = rs.length <;> simp [write, h, hi, eq_comm]

theorem write_old (h : e.new = false) (i : Nat) :
    write rs e i = some us ↔ ∃ R tail, rs.drop i = R :: tail ∧
      R.head? = e.record.head? ∧ us = rs.take i ++ e.record :: tail := by
  cases hd : rs.drop i with
  | nil => simp [write, h, hd]
  | cons R tail =>
    by_cases he : R.head? = e.record.head? <;> simp [write, h, hd, he, eq_comm] <;> grind

private theorem absent {i : Nat} (none : lastAt rs i = none)
    (hd : e.record.head? = some k) (eq : slotOf k = i) :
    ∀ R ∈ rs, R.head? ≠ e.record.head? := by
  intro R m same
  exact lastAt_none none m (same.trans hd) eq

private theorem replace_cell {l r : Rows} {R : List Dg}
    (cells : Cells (l ++ R :: r)) (hd : e.record.head? = some k)
    (same : R.head? = e.record.head?) (six : e.record.length = 6) (old : e.new = false) :
    Copied (l ++ R :: r) [e] (l ++ e.record :: r) := by
  obtain ⟨cl, cr, cross⟩ := List.pairwise_append.mp cells.2
  obtain ⟨away, tail⟩ := List.pairwise_cons.mp cr
  have miss : lastAt r (slotOf k) = none := by
    cases hx : lastAt r (slotOf k) with
    | none => rfl
    | some T =>
      obtain ⟨m, j, ht, eq⟩ := lastAt_some hx
      exact False.elim (away T m (by rw [same, hd, ht, slotOf_inj eq]))
  refine ⟨⟨?_, List.pairwise_append.mpr ⟨cl, List.pairwise_cons.mpr ⟨by rw [← same]; exact away, tail⟩, ?_⟩⟩, ?_, ?_, ?_⟩
  · intro T m
    rcases List.mem_append.mp m with ml | mr
    · exact cells.1 T (List.mem_append_left _ ml)
    rcases List.mem_cons.mp mr with rfl | mt
    · exact six
    · exact cells.1 T (by simp [mt])
  · intro T m U n
    rcases List.mem_cons.mp n with rfl | n
    · rw [← same]; exact cross T m R (by simp)
    · exact cross T m U (by simp [n])
  · simp [additions, old]
  · intro T m
    simp only [records, List.mem_append, List.mem_cons, List.map_cons, List.map_nil] at *
    grind
  · intro i
    change lastAt (l ++ ([e.record] ++ r)) i = lastAt ((l ++ ([R] ++ r)) ++ [e.record]) i
    simp only [lastAt_append, lastAt_one hd, lastAt_one (same.trans hd)]
    by_cases h : i = slotOf k
    · subst i; simp [miss]
    · simp [h]

private theorem wrote (cells : Cells rs) (hd : e.record.head? = some k)
    (six : e.record.length = 6) (fresh : e.new = true ↔ lastAt rs (slotOf k) = none)
    {i : Nat} (ok : write rs e i = some us) : Copied rs [e] us := by
  cases h : e.new with
  | true =>
    obtain ⟨_, rfl⟩ := (write_new h i).mp ok
    refine ⟨⟨?_, List.pairwise_append.mpr ⟨cells.2, by simp, ?_⟩⟩, by simp [additions, h], fun _ m => m, fun _ => rfl⟩
    · intro T m
      rcases List.mem_append.mp m with m | m
      · exact cells.1 T m
      · rw [List.mem_singleton.mp m]; exact six
    · intro T m U n
      rw [List.mem_singleton.mp n]
      exact absent (fresh.mp h) hd rfl T m
  | false =>
    obtain ⟨R, tail, drop, same, rfl⟩ := (write_old h i).mp ok
    have split : rs.take i ++ R :: tail = rs := by rw [← drop, List.take_append_drop]
    have out := replace_cell (l := rs.take i) (r := tail) (R := R) (by rw [split]; exact cells) hd same six h
    rw [split] at out
    exact out

private theorem hint (hd : e.record.head? = some k)
    (fresh : e.new = true ↔ lastAt rs (slotOf k) = none) :
    ∃ i us, write rs e i = some us := by
  cases h : e.new with
  | true => exact ⟨rs.length, _, (write_new h _).mpr ⟨rfl, rfl⟩⟩
  | false =>
    cases hx : lastAt rs (slotOf k) with
    | none => exact absurd (fresh.mpr hx) (by simp [h])
    | some R =>
      obtain ⟨m, j, ht, eq⟩ := lastAt_some hx
      obtain ⟨l, r, rfl⟩ := List.append_of_mem m
      exact ⟨l.length, _, (write_old h _).mpr ⟨R, r, by simp, by rw [ht, hd, slotOf_inj eq], rfl⟩⟩

private theorem Copied.cons {ts : Rows} (first : Copied rs [e] us) (rest : Copied us es ts) :
    Copied rs (e :: es) ts := by
  have split : rs ++ records (e :: es) = (rs ++ [e.record]) ++ records es := by simp [records]
  refine ⟨rest.cells, ?_, ?_, ?_⟩
  · rw [rest.size, first.size]
    cases h : e.new <;> simp [additions, h] <;> omega
  · intro T m
    rw [split]
    exact List.mem_append.mpr ((List.mem_append.mp (rest.fromRows T m)).imp_left (first.fromRows T))
  · intro i
    rw [rest.last, split, lastAt_append, lastAt_append (rs ++ [e.record]), first.last]
    rfl

private def leaves (H : Comp) (rs : Rows) : Nat → Dg :=
  (⟨rs, Dg.zero, Dg.zero, Dg.zero, Dg.zero⟩ : Table).leaf H

private theorem Copied.leaves {f : Nat → Dg} (before : f = Keep.leaves H rs)
    (first : Copied rs [e] us) (hd : e.record.head? = some k) :
    set f (slotOf k) (chain H e.record) = Keep.leaves H us := by
  subst f
  funext i
  unfold Keep.leaves Table.leaf
  dsimp only
  rw [first.last, show records [e] = [e.record] from rfl, lastAt_append, lastAt_one hd]
  by_cases q : i = slotOf k <;> simp [set, q]

/-- Correct hints exist, and *any* accepted hints give the same records
as the append-only table. An inconsistent new bit cannot pass the puts. -/
theorem FlagPuts.copy (nb : ¬ Broken H Q) {a b : Dg} (puts : FlagPuts H Q a es b) :
    ∀ {rs : Rows} {f : Nat → Dg}, Cells rs → (∀ R ∈ rs, ChainIn H Q Dg.zero R) →
      f = leaves H rs → WholeIn H Q f → a = mapRoot H f →
      (∃ hints us, Keep.copy rs es hints = some us) ∧
      (∀ hints us, Keep.copy rs es hints = some us → Copied rs es us) := by
  induction puts with
  | nil =>
    intro rs f cells _ _ _ _
    refine ⟨⟨[], rs, rfl⟩, ?_⟩
    rintro (_ | _) us ok
    · simp [Keep.copy] at ok
      subst us
      exact ⟨cells, rfl, fun R m => by simpa [records] using m, fun i => by simp [records]⟩
    · cases ok
  | @cons a b c e es k old hd six hashed was flag moved put rest ih =>
    intro rs f cells queries before whole root
    obtain ⟨atKey, next, whole'⟩ := put_opens nb was (val_of hd (by omega) hashed) put whole root
    have fresh : e.new = true ↔ lastAt rs (slotOf k) = none := by
      rw [flag, atKey, before]
      unfold leaves Table.leaf
      dsimp only
      cases h : lastAt rs (slotOf k) with
      | none => simp
      | some R =>
        have m := (lastAt_some h).1
        have ne : R ≠ [] := by have := cells.1 R m; intro hr; simp [hr] at this
        simp [chain_ne_zero nb (queries R m) ne]
    have after {i : Nat} {us : Rows} (ok : write rs e i = some us) := by
      have first := wrote cells hd six fresh ok
      have q : ∀ R ∈ us, ChainIn H Q Dg.zero R := by
        intro R m
        rcases List.mem_append.mp (first.fromRows R m) with h | h
        · exact queries R h
        · rw [List.mem_singleton.mp (show R ∈ [e.record] from h)]; exact hashed
      exact ih first.cells q (first.leaves before hd) whole' next
    constructor
    · obtain ⟨i, us, ok⟩ := hint hd fresh
      obtain ⟨is, ts, done⟩ := (after ok).1
      exact ⟨i :: is, ts, by rw [Keep.copy, ok]; exact done⟩
    · rintro (_ | ⟨i, is⟩) ts ok
      · cases ok
      rw [Keep.copy] at ok
      cases hw : write rs e i with
      | none => rw [hw] at ok; cases ok
      | some us =>
        rw [hw] at ok
        exact (wrote cells hd six fresh hw).cons ((after hw).2 is ts ok)

/-- The four blocks are copied alongside the rows. -/
def install (t : Table) (es : List Entry) (hints : List Nat) (d r c m : Dg) : Option Table :=
  (copy t.records es hints).map fun rs => ⟨rs, d, r, c, m⟩

theorem Shown.copy_has (nb : ¬ Broken H Q) {pre post d r c m : Dg} (sh : Shown H Q pre post es d r c m)
    {s s' : L2State} {t : Table} (w : StateIn H Q s) (ri : RootIn H Q s) (e : rootOf H s = pre)
    (w' : StateIn H Q s') (ri' : RootIn H Q s') (e' : rootOf H s' = post)
    (h : t.Has H Q s) (cells : Cells t.records) :
    (∃ hints t', install t es hints d r c m = some t') ∧
    (∀ hints t', install t es hints d r c m = some t' →
      Cells t'.records ∧ t'.records.length = t.records.length + additions es ∧ t'.Has H Q s') := by
  have history := sh.has nb w ri e w' ri' e' h
  obtain ⟨a, _, _, _, _, b, low, top, rfl, puts, _⟩ := sh
  have root := (root_is nb ri low top e).1
  obtain ⟨⟨is, us, ok⟩, sound⟩ := puts.copy nb cells h.hashed (funext h.leaves) w.ledger.tree root
  refine ⟨⟨is, ⟨us, d, r, c, m⟩, by simp [install, ok]⟩, ?_⟩
  intro hints t' accepted
  unfold install at accepted
  obtain ⟨rows, exactRows, rfl⟩ := Option.map_eq_some_iff.mp accepted
  have got := sound hints rows exactRows
  exact ⟨got.cells, got.size, history.cells got.fromRows got.last ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Bootstrap does not require a prior settled ledger or a settlement receipt. -/
theorem load_has (nb : ¬ Broken H Q)
    (bare : ∀ i < 32, Q (treeRoot H i fun _ => Dg.zero) (treeRoot H i fun _ => Dg.zero))
    {b d r c m : Dg} (puts : FlagPuts H Q (mapRoot H fun _ => Dg.zero) es b)
    (low : ChainIn H Q Dg.zero [b, d, c]) (top : ChainIn H Q Dg.zero [chain H [b, d, c], r, m])
    {s : L2State} (w : StateIn H Q s) (ri : RootIn H Q s)
    (e : rootOf H s = chain H [chain H [b, d, c], r, m]) :
    (∃ hints us, copy [] es hints = some us) ∧
    (∀ hints us, copy [] es hints = some us → Cells us ∧ (⟨us, d, r, c, m⟩ : Table).Has H Q s) := by
  have history := loaded_has nb bare puts.puts low top w ri e
  obtain ⟨exists_, sound⟩ := puts.copy (rs := []) nb (by simp [Cells]) (by simp) rfl (empty_whole bare) rfl
  refine ⟨exists_, fun hints us ok => ?_⟩
  have got := sound hints us ok
  exact ⟨got.cells, history.cells got.fromRows got.last ⟨rfl, rfl, rfl, rfl⟩⟩

-- A new key, followed by a rewrite at the same cell with a different value.
private def sample (new : Bool) (k x : Word) : Entry :=
  ⟨new, [⟨k, 0, 0, 0⟩, ⟨x, 0, 0, 0⟩, Dg.zero, Dg.zero, Dg.zero, Dg.zero]⟩

#guard copy [] [sample true 1 2, sample false 1 3] [0, 0] == some [(sample false 1 3).record]
#guard copy [] [sample true 1 2] [1] == none
#guard copy [] [sample true 1 2, sample false 2 3] [0, 0] == none
#guard copy [] [sample true 1 2, sample false 1 3] [0, 1] == none
#guard copy [] [sample true 1 2] [] == none
#guard copy [] [] [0] == none

#assert_std_axioms load_has cell_address write_new write_old FlagPuts.copy Shown.copy_has

end PanZk.Zkvm.SolanaSquared.Book.Keep
