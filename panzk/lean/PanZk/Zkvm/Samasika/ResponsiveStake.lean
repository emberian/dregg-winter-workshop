-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Samasika.Finality

/-!
# The stake behind the votes of one epoch

The predecessor fixes a duplicate-free roster and the replies for the incoming
epoch. A reply is indexed by the registered voting key and the epoch it is for.
An account balance alone is neither a registration nor a reply. A later timeout
does not change the table used to compare two certificates of this predecessor.

These statements concern the selection of weights given authenticated inputs.
They do not establish delivery of shares or agreement on the predecessor.
-/

namespace PanZk.Zkvm.Samasika.ResponsiveStake

open Finality

variable {Key : Type}

structure Snapshot (Key : Type) where
  epoch : Nat
  keys : List Key
  unique : keys.Nodup
  registered : Key → Bool
  answeredFor : Key → Option Nat

def Snapshot.ready (s : Snapshot Key) (k : Key) : Bool :=
  s.registered k && s.answeredFor k == some s.epoch

/-- Measure both sides of the strict inequality on exactly the same keys. -/
def Snapshot.table (s : Snapshot Key) (bonded : Key → Nat) : Table Key :=
  let voters := s.keys.filter s.ready
  { voters
    stake := bonded
    total := weight bonded voters (fun _ => true)
    total_ge := Nat.le_refl _
    nodup := s.unique.filter _ }

variable {s : Snapshot Key} {bonded other : Key → Nat} {a b off : Key → Bool}

theorem eligible {k : Key} :
    k ∈ (s.table bonded).voters ↔ k ∈ s.keys ∧ s.registered k = true ∧ s.answeredFor k = some s.epoch := by
  simp [Snapshot.table, Snapshot.ready]

/-- Even a bond larger than all other bonds together makes no difference
to either side if its key is absent, unregistered or did not answer. -/
theorem unchanged (h : ∀ k ∈ s.keys, s.registered k = true → s.answeredFor k = some s.epoch → bonded k = other k)
    (votes : Key → Bool) : (s.table bonded).signed votes = (s.table other).signed votes := by
  change ((s.keys.filter s.ready |>.filter votes).map bonded).sum = ((s.keys.filter s.ready |>.filter votes).map other).sum
  congr 1
  apply List.map_congr_left
  intro k hk
  obtain ⟨hk, hr, ha⟩ := (eligible (s := s) (bonded := bonded)).mp (List.mem_filter.mp hk).1
  exact h k hk hr ha

theorem same_quorums (h : ∀ k ∈ s.keys, s.registered k = true → s.answeredFor k = some s.epoch → bonded k = other k) :
    (s.table bonded).Quorum a ↔ (s.table other).Quorum a := by
  have totals : (s.table bonded).total = (s.table other).total := unchanged h (fun _ => true)
  simp only [Table.Quorum, totals, unchanged h]

theorem intersection (qa : (s.table bonded).Quorum a) (qb : (s.table bonded).Quorum b) :
    (s.table bonded).total < 3 * (s.table bonded).signed (fun k => a k && b k) :=
  Table.quorums_share qa qb

theorem common_responder (faults : (s.table bonded).Third off)
    (qa : (s.table bonded).Quorum a) (qb : (s.table bonded).Quorum b) :
    ∃ k ∈ s.keys, s.registered k = true ∧ s.answeredFor k = some s.epoch ∧
      a k = true ∧ b k = true ∧ off k = false := by
  obtain ⟨k, hk, va, vb, good⟩ := Table.quorums_share_ruled faults qa qb
  obtain ⟨mem, reg, reply⟩ := eligible.mp hk
  exact ⟨k, mem, reg, reply, va, vb, good⟩

/-- Without a fresh reply the previous epoch's seat expires. -/
theorem expired {k : Key} {e : Nat} (last : s.answeredFor k = some e) (past : e < s.epoch) :
    k ∉ (s.table bonded).voters := by
  intro mem
  have eq := (eligible.mp mem).2.2
  rw [last] at eq
  exact (Nat.ne_of_lt past) (Option.some.inj eq)

/-- Two thirds exactly fail. A larger outsider, a stale reply and a
registration without a reply cannot prevent all three voting together. -/
private def sample : Snapshot Nat :=
  ⟨7, [0, 1, 2, 3, 4, 5], by decide, fun k => k != 3,
    fun k => if k = 5 then none else if k = 4 then some 6 else some 7⟩

example :
    let t := sample.table (fun k => if k < 3 then 1 else 100)
    t.total = 3 ∧ ¬ t.Quorum (fun k => k < 2) ∧ t.Quorum (fun k => k < 3) := by decide

example : ¬ (sample.table (fun _ => 0)).Quorum (fun _ => true) := by decide

end PanZk.Zkvm.Samasika.ResponsiveStake
