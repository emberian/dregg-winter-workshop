-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaJoint

/-!
# From the four-byte hints of a Clean settlement to stable cell numbers

The input is the records section of the staging account, after stripping
its prefix, joint context and exit bodies. The slots are the accounts
starting at instruction account eight, after checking their identities
against the vault and the shard number. The two low bytes of each hint
are a little-endian cell position, the third selects a slot and the
fourth must be zero. Slots can name nonconsecutive shards.

A successful read names an in-bounds cell in exactly the shard implied
by its global index. The joint copy uses the same bytes up to the first
hint. Authentication of the accounts and actual memory writes belong to
the handler.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.Keep.Shards

open SpanHistory SpanHistory.Joint

set_option autoImplicit false

structure Slot where
  number : Nat
  len : Nat

def located (slots : List Slot) (i : Nat) : Prop :=
  ∃ j s, j < 24 ∧ slots[j]? = some s ∧ s.number = shardOf i ∧
    160 ≤ offsetOf i ∧ offsetOf i + 192 ≤ s.len ∧ i < 2^64

def resolve (slots : List Slot) (lo hi slot spare : UInt8) : Option Nat :=
  let k := lo.toNat + 256 * hi.toNat
  match slots[slot.toNat]? with
  | none => none
  | some s =>
    if spare = 0 ∧ slot.toNat < 24 ∧ s.number < 2^32 ∧ k < cellsPerShard ∧
        160 + 192 * (k + 1) ≤ s.len then some (s.number * cellsPerShard + k)
    else none

theorem resolve_located {slots : List Slot} {lo hi slot spare : UInt8} {i : Nat}
    (ok : resolve slots lo hi slot spare = some i) :
    located slots i ∧ spare = 0 ∧ offsetOf i = 160 + 192 * (lo.toNat + 256 * hi.toNat) := by
  unfold resolve at ok
  dsimp only at ok
  cases h : slots[slot.toNat]? with
  | none => simp [h] at ok
  | some s =>
    simp only [h] at ok
    split at ok
    · rename_i good
      obtain ⟨zero, small, fits, bound, capacity⟩ := good
      cases ok
      refine ⟨⟨slot.toNat, s, small, h, ?_, ?_, ?_, ?_⟩, zero, ?_⟩ <;>
        simp only [shardOf, offsetOf, cellsPerShard] at * <;> omega
    · contradiction

def readHints (slots : List Slot) : Nat → List UInt8 → Option (List Nat)
  | 0, [] => some []
  | n + 1, lo :: hi :: slot :: spare :: rest =>
    (resolve slots lo hi slot spare).bind fun i => (readHints slots n rest).map (i :: ·)
  | _, _ => none

theorem readHints_located {slots : List Slot} {n : Nat} {raw : List UInt8} {indices : List Nat}
    (ok : readHints slots n raw = some indices) :
    raw.length = 4 * n ∧ indices.length = n ∧ ∀ i ∈ indices, located slots i := by
  induction n generalizing raw indices with
  | zero =>
    cases raw with
    | nil => simp [readHints] at ok; subst indices; simp
    | cons => cases ok
  | succ n ih =>
    rcases raw with _ | ⟨lo, _ | ⟨hi, _ | ⟨slot, _ | ⟨spare, rest⟩⟩⟩⟩ <;> try cases ok
    rw [readHints] at ok
    obtain ⟨i, got, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨is, tail, rfl⟩ := Option.map_eq_some_iff.mp more
    obtain ⟨bytes, count, fits⟩ := ih tail
    refine ⟨by simp only [List.length_cons]; omega, by simp [count], ?_⟩
    intro j mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact (resolve_located got).1
    · exact fits j later

/-- As in SETTLE, the staging length determines the record count. -/
def receiveSection (digest : Dg) (s : Settled) (x : Opening) (t : Table)
    (slots : List Slot) (chunk : List UInt8) : Option Table :=
  let n := (chunk.length - 128) / 197
  let start := 128 + 193 * n
  if chunk.length = 128 + 197 * n then
    (readHints slots n (chunk.drop start)).bind fun hints =>
      receiveRecords digest s x t (chunk.take start) hints
  else none

theorem receiveSection_spec {digest : Dg} {s : Settled} {x : Opening} {t t' : Table}
    {slots : List Slot} {chunk : List UInt8}
    (ok : receiveSection digest s x t slots chunk = some t') :
    ∃ (staged : List UInt8) (hints : List Nat), chunk = staged ++ chunk.drop staged.length ∧
      staged.length = 128 + 193 * hints.length ∧
      readHints slots hints.length (chunk.drop staged.length) = some hints ∧
      (∀ i ∈ hints, located slots i) ∧ receiveRecords digest s x t staged hints = some t' := by
  unfold receiveSection at ok
  dsimp only at ok
  split at ok
  · rename_i size
    obtain ⟨hints, read, accepted⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, count, fits⟩ := readHints_located read
    let start := 128 + 193 * ((chunk.length - 128) / 197)
    have len : (chunk.take start).length = start := by rw [List.length_take, Nat.min_eq_left (by unfold start; omega)]
    refine ⟨chunk.take start, hints, ?_, ?_, ?_, fits, accepted⟩
    · rw [len, List.take_append_drop]
    · rw [len, count]
    · rw [len, count]; exact read
  · contradiction

/-- Changing even a non-record field of the opening cannot preserve
acceptance unless both joint preimages have the same digest. -/
theorem receiveSection_bound {digest : Dg} {s : Settled} {x : Opening} {t t' : Table}
    {slots : List Slot} {chunk : List UInt8}
    (ok : receiveSection digest s x t slots chunk = some t') :
    keccakDg (jointBytes s x) = digest := by
  obtain ⟨_, _, _, _, _, _, accepted⟩ := receiveSection_spec ok
  unfold receiveRecords at accepted
  split at accepted
  · rename_i eq; exact eq
  · cases accepted

-- Last full cell of shard zero, first cell of a distant shard, then
-- malformed positions, short accounts, stray bytes and missing hints.
private def slotsForTest : List Slot := [⟨0, 10485760⟩, ⟨37, 352⟩]
#guard readHints slotsForTest 2 [83, 213, 0, 0, 0, 0, 1, 0] == some [54611, 37 * 54612]
#guard readHints slotsForTest 1 [84, 213, 0, 0] == none
#guard readHints slotsForTest 1 [1, 0, 1, 0] == none
#guard readHints slotsForTest 1 [0, 0, 2, 0] == none
#guard readHints slotsForTest 1 [0, 0, 0, 1] == none
#guard readHints slotsForTest 1 [0, 0, 0] == none
#guard readHints slotsForTest 0 [0] == none

#assert_std_axioms resolve_located readHints_located receiveSection_spec receiveSection_bound

end PanZk.Zkvm.SolanaSquared.Book.Keep.Shards
