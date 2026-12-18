-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.BlockLog
import Dsig.Piop.MemCheck

/-!
# A block's access log as a read/write table: `MemValid` from the memory checks

`BlockLog` reduces a block to `MemValid before trace` (each statement's reads are the current
words, its writes update them) and the last write of every key being its `after` entry. This
module derives both from the memory table's conclusion, `Dsig.Piop.MemCheck.Valid`, which the
circuit construction `Dsig.Compiler.SlabMemory.MemLayout.holds_of_sat` gives on published words.

**Records.** Each operation of the body publishes one record per key it touches (`Rec`): the
key, the word it reads, and the word it writes (`none`: it only reads). Operation `i`'s records
are the table's accesses at time `2 i + 1` (`accesses`), each writing back what it read when it
does not write. Its reads are all its records' read words (`recReads`), its writes those of its
writing records (`recWrites`).

`memValid_of_valid`: for distinct `before` keys, `Valid` gives `MemValid before (trace ops)` and,
per key, that the table's final entry is the last write of the block or the `before` word
(`look (before ++ writes) k`). Distinct keys within each operation are not a hypothesis: one
operation's records share a time and `Valid` orders a key's accesses strictly in time
(`nodup_of_valid`), so records whose keys alias at run time are refused by the table, and a
template whose keys may alias publishes one record per distinct key. A statement that reads fewer keys
than its records (a key it only writes) still fits: `MemValid` only weakens when reads are
dropped (`memValid_of_sub`).
-/

namespace Dreggference.Evm.BlockTable

open Dreggference.Evm.BlockLog
open Dsig.Piop.MemCheck (Access Valid VChain accOf)

set_option autoImplicit false

/-- One record of an operation: key, the word read, the word written (`none`: read only). -/
abbrev Rec := Key × Val × Option Val

def recReads (op : List Rec) : List (Key × Val) := op.map fun r => (r.1, r.2.1)

def recWrites (op : List Rec) : List (Key × Val) := op.filterMap fun r => r.2.2.map (r.1, ·)

/-- The block's trace as `BlockLog` reads it. -/
def trace (ops : List (List Rec)) : List (List (Key × Val) × List (Key × Val)) :=
  ops.map fun op => (recReads op, recWrites op)

/-- The access a record is in the table, for operation `i`. -/
def toAccess (i : Nat) (r : Rec) : Access Key Val := ⟨r.1, 2 * i + 1, 0, r.2.1, r.2.2.getD r.2.1⟩

/-- The table's accesses: operation `i`'s records at time `2 i + 1`. -/
def accesses : Nat → List (List Rec) → List (Access Key Val)
  | _, [] => []
  | i, op :: ops => op.map (toAccess i) ++ accesses (i + 1) ops

theorem look_filter (xs : List (Key × Val)) (k : Key) : look xs k = look (xs.filter (·.1 = k)) k := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.1 = k
    · simp [look, h, ih]
    · simp [look, h, ih]

theorem lookup_eq_look : ∀ (l : List (Key × Val)), (l.map (·.1)).Nodup →
    ∀ k, Dsig.Piop.MemCheck.lookup l k = look l k
  | [], _, _ => rfl
  | e :: es, h, k => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    have ih := lookup_eq_look es h.2 k
    by_cases he : e.1 = k
    · have hn : look es k = none := look_none_of fun f hf hfk => h.1 ⟨f, hf, hfk.trans he.symm⟩
      simp [Dsig.Piop.MemCheck.lookup, he, look, hn]
    · simp only [Dsig.Piop.MemCheck.lookup, List.find?_cons, he, decide_false] at ih ⊢
      simp [look, he, ← ih]

/-- One operation's records of one key: none, or exactly one. -/
theorem filter_le_one {op : List Rec} (h : (op.map (·.1)).Nodup) (k : Key) :
    op.filter (·.1 = k) = [] ∨ ∃ r, r.1 = k ∧ op.filter (·.1 = k) = [r] := by
  induction op with
  | nil => exact .inl rfl
  | cons r op ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    by_cases hr : r.1 = k
    · have hn : op.filter (·.1 = k) = [] :=
        List.filter_eq_nil_iff.2 fun x hx hxk => h.1 ⟨x, hx, by simp at hxk; rw [hxk, hr]⟩
      exact .inr ⟨r, hr, by simp [hr, hn]⟩
    · simpa [List.filter_cons, hr] using ih h.2

theorem reads_filter (op : List Rec) (k : Key) :
    (recReads op).filter (·.1 = k) = (op.filter (·.1 = k)).map fun r => (r.1, r.2.1) := by
  simp [recReads, List.filter_map, Function.comp_def]

theorem look_writes (op : List Rec) (k : Key) :
    look (recWrites op) k = look (recWrites (op.filter (·.1 = k))) k := by
  rw [look_filter, look_filter (recWrites (op.filter _))]
  congr 1
  induction op with
  | nil => rfl
  | cons r op ih =>
    by_cases hr : r.1 = k
    · cases hw : r.2.2 <;> simp [recWrites, hr, hw] at ih ⊢ <;>
        exact ih
    · cases hw : r.2.2 <;> simp [recWrites, hr, hw] at ih ⊢ <;>
        exact ih

theorem accOf_cons (i : Nat) (op : List Rec) (ops : List (List Rec)) (k : Key) :
    accOf (accesses i (op :: ops)) k = (op.filter (·.1 = k)).map (toAccess i) ++ accOf (accesses (i + 1) ops) k := by
  simp only [accOf, accesses, List.filter_append, List.filter_map]
  rfl

theorem time_ge : ∀ (i : Nat) (ops : List (List Rec)) (a : Access Key Val), a ∈ accesses i ops → 2 * i + 1 ≤ a.time
  | _, [], _, h => by cases h
  | i, op :: ops, a, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨r, _, rfl⟩ := List.mem_map.1 h
      exact Nat.le_refl _
    · have := time_ge (i + 1) ops a h
      omega

/-- The table's accesses of one key are in strictly increasing time. -/
theorem accOf_sorted (k : Key) : ∀ (i : Nat) (ops : List (List Rec)), (∀ op ∈ ops, (op.map (·.1)).Nodup) →
    (accOf (accesses i ops) k).Pairwise fun a b => a.time < b.time
  | _, [], _ => List.Pairwise.nil
  | i, op :: ops, h => by
    rw [accOf_cons]
    refine List.pairwise_append.2 ⟨?_, accOf_sorted k (i + 1) ops fun o ho => h o (List.mem_cons_of_mem _ ho), ?_⟩
    · rcases filter_le_one (h op (List.mem_cons_self ..)) k with he | ⟨r, _, he⟩ <;> simp [he]
    · intro a ha b hb
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 ha
      have := time_ge (i + 1) ops b (List.mem_filter.1 hb).1
      simp only [toAccess]
      omega

/-- **One key's chain in the table is its chain in the block.** -/
theorem keyChain_of_vchain (k : Key) : ∀ (i : Nat) (ops : List (List Rec)) (c : Option Val) (t0 : Nat)
    (f : Option Val), (∀ op ∈ ops, (op.map (·.1)).Nodup) →
    VChain c t0 (accOf (accesses i ops) k) f →
    KeyChain c (keyTrace k (trace ops)) ∧ f = (look (ops.flatMap recWrites) k).or c
  | _, [], c, _, f, _, h => by
    simp only [accOf, accesses, List.filter_nil, VChain] at h
    simp [h, trace, keyTrace, KeyChain, look]
  | i, op :: ops, c, t0, f, hnd, h => by
    rw [accOf_cons] at h
    have hnd' : ∀ o ∈ ops, (o.map (·.1)).Nodup := fun o ho => hnd o (List.mem_cons_of_mem _ ho)
    simp only [trace, List.map_cons, keyTrace_cons, KeyChain, List.flatMap_cons, look_append]
    rw [reads_filter, look_writes]
    rcases filter_le_one (hnd op (List.mem_cons_self ..)) k with he | ⟨r, hrk, he⟩
    · rw [he] at h ⊢
      simp only [List.map_nil, List.nil_append] at h
      have ih := keyChain_of_vchain k (i + 1) ops c t0 f hnd' h
      have h0 : look (recWrites ([] : List Rec)) k = none := rfl
      rw [h0, Option.none_or]
      refine ⟨⟨by simp, ih.1⟩, ?_⟩
      rw [ih.2, Option.or_none]
    · rw [he] at h ⊢
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, VChain, toAccess] at h
      obtain ⟨hc, _, h3⟩ := h
      have ih := keyChain_of_vchain k (i + 1) ops _ _ f hnd' h3
      have hw : look (recWrites [r]) k = r.2.2 := by
        cases hr2 : r.2.2 <;> simp [recWrites, hr2, look, hrk]
      rw [hw]
      have hc' : some (r.2.2.getD r.2.1) = r.2.2.or c := by
        rw [hc]; cases r.2.2 <;> rfl
      refine ⟨⟨by simp [hc], ?_⟩, ?_⟩
      · rw [← hc']; exact ih.1
      · rw [ih.2, hc', Option.or_assoc]

/-- A key's chain lists its accesses in strictly increasing time. -/
theorem vchain_sorted : ∀ {c : Option Val} {t0 : Nat} {L : List (Access Key Val)} {f : Option Val},
    VChain c t0 L f → L.Pairwise fun a b => a.time < b.time
  | _, _, [], _, _ => List.Pairwise.nil
  | _, _, _ :: _, _, h => List.pairwise_cons.2 ⟨fun b hb => Dsig.Piop.MemCheck.vchain_gt h.2.2 b hb, vchain_sorted h.2.2⟩

/-- Records with at most one per key have distinct keys. -/
theorem nodup_of_filter_le_one : ∀ (op : List Rec), (∀ k, (op.filter (·.1 = k)).length ≤ 1) →
    (op.map (·.1)).Nodup
  | [], _ => List.nodup_nil
  | r :: op, h => by
    refine List.nodup_cons.2 ⟨fun hm => ?_, nodup_of_filter_le_one op fun k => ?_⟩
    · obtain ⟨x, hx, hxk⟩ := List.mem_map.1 hm
      have hpos : 0 < (op.filter (·.1 = r.1)).length :=
        List.length_pos_of_mem (List.mem_filter.2 ⟨hx, by simpa using hxk⟩)
      have := h r.1
      simp only [List.filter_cons, decide_true, ite_true, List.length_cons] at this
      omega
    · exact Nat.le_trans (((List.sublist_cons_self r op).filter _).length_le) (h k)

/-- Accesses of one key at distinct times give each operation distinct record keys. -/
theorem nodup_of_times : ∀ (i : Nat) (ops : List (List Rec)),
    (∀ k, ((accOf (accesses i ops) k).map (·.time)).Nodup) → ∀ op ∈ ops, (op.map (·.1)).Nodup
  | _, [], _, _, h => by cases h
  | i, op :: ops, h, o, ho => by
    rcases List.mem_cons.1 ho with rfl | ho
    · refine nodup_of_filter_le_one o fun k => ?_
      have hk := h k
      rw [accOf_cons, List.map_append, List.nodup_append] at hk
      have hc : ((o.filter (·.1 = k)).map (toAccess i)).map (·.time) =
          (o.filter (·.1 = k)).map fun _ => 2 * i + 1 := by
        simp [Function.comp_def, toAccess]
      have h1 := hk.1
      rw [hc] at h1
      generalize o.filter (·.1 = k) = l at h1 ⊢
      match l, h1 with
      | [], _ => simp
      | [_], _ => simp
      | _ :: _ :: _, h1 => simp at h1
    · refine nodup_of_times (i + 1) ops (fun k => ?_) o ho
      have hk := h k
      rw [accOf_cons, List.map_append, List.nodup_append] at hk
      exact hk.2.1

/-- **The table gives distinct keys within each operation.** One operation's records share the
time `2 i + 1`, and `Valid` orders each key's accesses strictly in time, so no operation publishes
two records of one key: a block whose published keys alias at run time has no `Valid` table. -/
theorem nodup_of_valid {before after : List (Key × Val)} {ops : List (List Rec)}
    (hv : Valid before (accesses 0 ops) after) : ∀ op ∈ ops, (op.map (·.1)).Nodup :=
  nodup_of_times 0 ops fun k => by
    obtain ⟨L, hL, hch⟩ := hv k
    exact (hL.map _).nodup_iff.1 <|
      ((vchain_sorted hch).map _ fun _ _ h => Nat.ne_of_lt h)

/-- **The memory table gives `BlockLog`'s statement.** For distinct `before` keys (the block state
circuit opens each key once), the table's `Valid` on the block's accesses gives `MemValid before
(trace ops)`, and every key's final entry is the block's last write of it, or its `before` word.
Distinct keys within each operation follow from `Valid` (`nodup_of_valid`). -/
theorem memValid_of_valid (before after : List (Key × Val)) (ops : List (List Rec))
    (hb : (before.map (·.1)).Nodup) (hv : Valid before (accesses 0 ops) after) :
    MemValid before (trace ops) ∧
      ∀ k, Dsig.Piop.MemCheck.lookup after k = look (before ++ ops.flatMap recWrites) k := by
  have hnd := nodup_of_valid hv
  have key : ∀ k, KeyChain (look before k) (keyTrace k (trace ops)) ∧
      Dsig.Piop.MemCheck.lookup after k = look (before ++ ops.flatMap recWrites) k := by
    intro k
    obtain ⟨L, hL, hch⟩ := hv k
    have hsortL := vchain_sorted hch
    have hLeq : L = accOf (accesses 0 ops) k :=
      List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd (Nat.lt_trans h1 h2) (Nat.lt_irrefl _))
        hsortL (accOf_sorted k 0 ops hnd) hL
    rw [hLeq, lookup_eq_look before hb] at hch
    have := keyChain_of_vchain k 0 ops _ 0 _ hnd hch
    exact ⟨this.1, by rw [this.2, look_append]⟩
  exact ⟨(memValid_iff_keys _ _).2 fun k => (key k).1, fun k => (key k).2⟩

/-- **Fewer reads keep memory valid**: a trace whose reads are among another's, with the same
writes, is valid wherever the other is. -/
theorem memValid_of_sub : ∀ (cur : List (Key × Val)) (t t' : List (List (Key × Val) × List (Key × Val))),
    Jaune.List.Forall₂ (fun x y => (∀ e ∈ x.1, e ∈ y.1) ∧ x.2 = y.2) t t' → MemValid cur t' → MemValid cur t
  | _, [], [], _, _ => trivial
  | cur, (rs, ws) :: t, (rs', ws') :: t', .cons ⟨hsub, hw⟩ hrest, ⟨hr, hm⟩ => by
    simp only at hw
    subst hw
    exact ⟨fun e he => hr e (hsub e he), memValid_of_sub _ t t' hrest hm⟩

#assert_std_axioms memValid_of_valid memValid_of_sub nodup_of_valid

end Dreggference.Evm.BlockTable
