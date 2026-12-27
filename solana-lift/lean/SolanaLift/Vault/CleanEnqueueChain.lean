-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CleanInboxChain
import SolanaLift.Vault.CleanPosts
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Rules

/-!
# Inbox links and the prefix a settlement consumes

The journal keeps the link written in each record account. Its indices are
relative to the first unconsumed sequence number. In a partial settlement
account 5 supplies the journal entry at the end of the prefix.
-/

namespace SolanaLift.Vault.Clean.Inbox
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit OrderFill
open PanZk.Zkvm.SolanaSquared.Book (Dg Record linked linked_append kLink keccakF24 w64)

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

def digest (g : GuestMem) (a o : Nat) : Dg :=
  dg4 fun i => (wd g (a + (aData + o + 8 * i))).getD 0

def chainAt (before : Dg) (rs : List Record) (n : Nat) := linked keccakF24 before (rs.take n)

/-- The cursor counts the pending records from start. The vault has the
latest link and each archived record has its own prefix link. -/
structure Chained (start : Nat) (before : Dg) (rs : List Record) (saved : Nat → Dg)
    (g : GuestMem) (v : Nat) : Prop where
  room : start + rs.length < 2 ^ 64
  tip : wd g (v + (aData + v3InboxSeq)) = some (.ofNat (start + rs.length))
  last : digest g v v3InboxChain = linked keccakF24 before rs
  history : ∀ k, k < rs.length → saved k = chainAt before rs (k + 1)

def save (old : Nat → Dg) (n : Nat) (x : Dg) : Nat → Dg := fun i => if i = n then x else old i

variable {start : Nat} {before : Dg} {rs : List Record} {saved : Nat → Dg}
  {g m : GuestMem} {v recA : Nat}

/-- Starting a fresh interval at a consumed tip needs no archived records. -/
theorem begin_at {seq : UInt64} (read : wd g (v + (aData + v3InboxSeq)) = some seq) :
    Chained seq.toNat (digest g v v3InboxChain) [] saved g v := by
  refine ⟨seq.toNat_lt, ?_, rfl, fun _ h => by cases h⟩
  simpa using read

theorem Chained.append (h : Chained start before rs saved g v) (r : Record)
    (room : start + rs.length + 1 < 2 ^ 64)
    (tip : wd m (v + (aData + v3InboxSeq)) = some (.ofNat (start + rs.length + 1)))
    (last : digest m v v3InboxChain = kLink keccakF24 (digest g v v3InboxChain) r)
    (copy : digest m recA inChain = digest m v v3InboxChain) :
    Chained start before (rs ++ [r]) (save saved rs.length (digest m recA inChain)) m v := by
  have len : start + (rs ++ [r]).length = start + rs.length + 1 := by simp [Nat.add_assoc]
  have chain : digest m v v3InboxChain = linked keccakF24 before (rs ++ [r]) := by
    rw [last, h.last, linked_append]; rfl
  refine ⟨by rwa [len], by rwa [len], chain, fun k hk => ?_⟩
  simp only [List.length_append, List.length_cons, List.length_nil] at hk
  unfold save chainAt
  split
  · rename_i e
    subst k
    rw [List.take_of_length_le (by simp), copy, chain]
  · rw [List.take_append_of_le_length (by omega)]
    exact h.history k (by omega)

/-- Record continuity only at the account actually read on a partial
settlement. No record is needed for zero consumption or for the full tip. -/
def BoundaryRecord (start : Nat) (saved : Nat → Dg) (g : GuestMem) (A : Nat → Nat) : Prop :=
  ∀ t : UInt64, wd g (A 2 + (aData + 376)) = some t →
    start < t.toNat → wd g (A 1 + (aData + v3InboxSeq)) ≠ some t →
    wd g (A 5 + (aData + inSeq)) = some (t - 1) →
    digest g (A 5) inChain = saved (t.toNat - start - 1)

private theorem same_digest {a b o p : Nat} (h : Same32 g a (aData + o) g b (aData + p)) :
    digest g a o = digest g b p := by
  apply Life.dg4_congr
  intro j hj
  obtain ⟨x, hx, hy⟩ := h j hj
  rw [hx, hy]

def consumed (g : GuestMem) (A : Nat → Nat) := AccountScan.num g (A 2 + (aData + 376))

def portion (g : GuestMem) (A : Nat → Nat) (start : Nat) (rs : List Record) :=
  rs.take (consumed g A - start)

/-- The receipt has exactly the consumed prefix's link, with the zero sentinel
for an empty prefix. The count is an equality of natural numbers before packing. -/
theorem prefix_of_gate {A : Nat → Nat} {D l : Nat}
    (chain : Chained start before rs saved g (A 1))
    (cur : AccountScan.num g (A 1 + (aData + v3ConsumedSeq)) = start)
    (bound : start ≤ consumed g A) (gate : InboxNamed g A D l) (record : BoundaryRecord start saved g A)
    (limit : consumed g A ≤ start + rs.length) :
    let own := portion g A start rs
    own.length < 2 ^ 64 ∧ consumed g A = start + own.length ∧
    digest g (A 2) 344 = if own = [] then Dg.zero else linked keccakF24 before own := by
  have len : (portion g A start rs).length = consumed g A - start := by
    rw [portion, List.length_take, Nat.min_eq_left (by omega)]
  have room := chain.room
  refine ⟨by omega, by omega, ?_⟩
  obtain ⟨was, t, hw, ht, cases'⟩ := gate
  have was' : was.toNat = start := (AccountScan.num_of hw).symm.trans cur
  have to' : t.toNat = consumed g A := (AccountScan.num_of ht).symm
  by_cases same : t = was
  · have empty : portion g A start rs = [] := List.length_eq_zero_iff.mp (by rw [same] at to'; omega)
    rw [ite_eq_left empty]
    have zero := cases'.resolve_right (fun z => z.elim (fun q => q.1 same) (fun q => q.1 same))
    change digest g (A 2) 344 = dg4 (fun _ => 0)
    apply Life.dg4_congr
    intro j hj
    rw [zero.2 j hj]; rfl
  have ne : t.toNat ≠ was.toNat := fun e => same (UInt64.toNat_inj.mp e)
  have nonempty : portion g A start rs ≠ [] := fun e => by rw [e, List.length_nil] at len; omega
  rw [ite_eq_right nonempty]
  rcases cases' with ⟨h, -⟩ | ⟨-, top, eq⟩ | ⟨-, below, -, -, num, eq⟩
  · exact absurd h same
  · have full := congrArg UInt64.toNat (Option.some.inj (top.symm.trans chain.tip))
    rw [lit_toNat room] at full
    rw [same_digest eq, chain.last, portion, List.take_of_length_le (by omega)]
  · rw [same_digest eq, record t ht (by omega) below num, chain.history _ (by omega), chainAt,
      show t.toNat - start - 1 + 1 = consumed g A - start by omega]
    rfl

/-- The update at the first live record is the hash of that record, even
for a zero-valued message. The next update cannot overwrite it. -/
theorem two_records (p : Dg) (r s : Record) (journal : Nat → Dg) :
    save (save journal 0 (kLink keccakF24 p r)) 1 (linked keccakF24 p [r, s]) 0 =
      chainAt p [r, s] 1 ∧ chainAt p [r, s] 2 = kLink keccakF24 (kLink keccakF24 p r) s :=
  ⟨rfl, rfl⟩

#assert_std_axioms begin_at Chained.append prefix_of_gate two_records

end SolanaLift.Vault.Clean.Inbox
