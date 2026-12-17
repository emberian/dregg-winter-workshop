-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.R1Session

/-!
The finite policy shared by the R1 buyer and cold collector. The lookup
key contains only the public numeric terms and the local cumulative tick.
The host authenticates the funding, worker, checked projections, delivery
and selected buyer image. No table entry alone constitutes evidence.
-/
namespace Dreggference.R1Session.Policy
set_option autoImplicit false

structure Key where
  ticks : Nat
  price : Nat
  expiry : Nat
  tick : Nat
  deriving DecidableEq

structure Row where
  key : Key
  first : Nat
  terminal : Bool
  earned : Nat
  refund : Nat

def row (base tick : Nat) : Row :=
  let t := terms base ()
  ⟨⟨t.maxTicks, t.unitPrice, t.expirySlot, tick⟩,
    24 * (base + tick - 1), decide (base + tick = 4),
    tick * t.unitPrice, (t.maxTicks - tick) * t.unitPrice⟩

/-- A primary and every nonempty strict suffix, each from its first
local voucher through its last executable group. -/
def rows : List Row :=
  (List.range 4).flatMap fun base =>
    (List.range (4 - base)).map fun k => row base (k + 1)

def select (key : Key) : Option Row :=
  rows.find? fun r => decide (r.key = key)

variable {base tick : Nat} {key : Key} {r : Row}

theorem selected (h : select key = some r) :
    ∃ b, 0 < key.tick ∧ b + key.tick ≤ 4 ∧
      key = ⟨capacity b, 2, 500, key.tick⟩ ∧ r = row b key.tick := by
  unfold select at h
  have found := List.find?_some h
  have matchesKey : r.key = key := of_decide_eq_true found
  obtain ⟨b, _, entry⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some h)
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp entry
  have lt := List.mem_range.mp hk
  subst key
  exact ⟨b, Nat.zero_lt_succ _, by change b + (k + 1) ≤ 4; omega, rfl, rfl⟩

/-- The first match gives exactly the canonical row, even on a successor
channel where absolute matrix numbering continues but ticks restart. -/
theorem complete (pos : 0 < tick) (bound : base + tick ≤ 4) :
    select ⟨capacity base, 2, 500, tick⟩ = some (row base tick) := by
  have mem : row base tick ∈ rows := by
    refine List.mem_flatMap.mpr ⟨base, List.mem_range.mpr (by omega), ?_⟩
    refine List.mem_map.mpr ⟨tick - 1, List.mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel pos]
  cases h : select ⟨capacity base, 2, 500, tick⟩ with
  | none =>
    unfold select at h
    exact False.elim (List.find?_eq_none.mp h _ mem (by simp [row, terms]))
  | some entry =>
    obtain ⟨b, _, fits, equal, result⟩ := selected h
    have same : capacity base = capacity b := congrArg Key.ticks equal
    change b + tick ≤ 4 at fits
    have eq : base = b := by
      unfold capacity at same
      split at same <;> split at same <;> omega
    subst b
    exact congrArg some result

theorem bounds (h : select key = some r) :
    r.earned + r.refund = key.ticks * key.price ∧
    r.first + 24 ≤ 96 ∧ (r.terminal = true ↔ r.first + 24 = 96) := by
  obtain ⟨b, pos, bound, eq, rfl⟩ := selected h
  obtain ⟨_, _, splitPay, last, final⟩ := schedule pos bound
  have ticks : key.ticks = capacity b := congrArg Key.ticks eq
  have price : key.price = 2 := congrArg Key.price eq
  simp only [row, terms, ticks, price, last, decide_eq_true_eq, final]
  exact ⟨splitPay, by omega, trivial⟩

variable {checked : Nat → Nat → Nat → Prop} {delivered : Nat → Nat → Prop}
  {worker leaf : Nat}

/-- The buyer advances only after checking the indicated 24 projections,
and requiring a published result at precisely the terminal row. -/
theorem advance {k : Nat} (prior : Prefix checked delivered worker leaf base k)
    (h : select ⟨capacity base, 2, 500, k + 1⟩ = some r)
    (group : ∀ i : Fin 24, checked worker leaf (r.first + i.val))
    (delivery : r.terminal = true → delivered worker leaf) :
    Prefix checked delivered worker leaf base (k + 1) := by
  obtain ⟨b, _, fits, eq, result⟩ := selected h
  change b + (k + 1) ≤ 4 at fits
  have same : capacity base = capacity b := congrArg Key.ticks eq
  have eqBase : base = b := by
    unfold capacity at same
    split at same <;> split at same <;> omega
  subst b
  subst r
  refine .next prior ⟨by omega, ?_, ?_⟩
  · simpa [row, Nat.add_assoc] using group
  · intro last
    exact delivery (by simp [row, ← Nat.add_assoc, last])

/-- The amounts used to renew an earned claim agree with the one-shot
D12 spend of the accumulated voucher, including the primary's spare tick. -/
theorem settle {D : Type} [DecidableEq D] {H : D → D} {root word : D}
    (work : Prefix checked delivered worker leaf base tick)
    (pos : 0 < tick) (hash : TabEscrow.iter H tick word = root) (now : Nat)
    (h : select ⟨capacity base, 2, 500, tick⟩ = some r) :
    spend H base root none now tick word = some ⟨r.earned, r.refund⟩ := by
  rw [complete pos (work.bounds pos).1] at h
  cases h
  exact collect_earned work pos hash now

#assert_std_axioms selected complete bounds advance settle
end Dreggference.R1Session.Policy
