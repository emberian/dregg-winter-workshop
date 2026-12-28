-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ShieldedFlowCompact
import PanZk.Pool.FlowClearMove

/-!
# Charged deferred clearing

Off L1 the third commitment pays the admission fee. Only the second commitment
enters the tree. The first becomes a waiting entitlement under the clearing
selected from the opened sum. The submitter can choose a candidate index and
present the venue payment. Neither the grains nor the fee are witness fields.

This is the pure transition. The opening, spend proofs, epoch and account
must be authenticated by its caller. It does not authorize a custody claim.
-/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowClear

open PanZk.Pool
open PanZk.Pool.FlowCurve
open PanZk.Pool.FlowKeeperSettle (Clear Order boughtOf soldOf grains)
open PanZk.Pool.FlowOrderAdmission (Ladder)
open PanZk.Pool.FlowSelfSettle (Pending)
open PanZk.Pool.NoteLedger (Word)
open PanZk.Zkvm.ShieldedPublicLiquidity
open PanZk.Zkvm.ShieldedFlowOpening (Priced)

set_option autoImplicit false

def price (l : Ladder) (t : Nat) := l.base.toNat + l.step.toNat * t

def choices (l : Ladder) (s : FlowStepSchedule) :=
  (FlowClearingSearch.full s).clearings (fun t => BitVec.ofNat 64 (price l t)) l.size true

def tick (c : Clear) : Fin 128 := ⟨min c.tick.toNat 127, by omega⟩

def quote (l : Ladder) (s : FlowStepSchedule) (c : Clear) (reserve : Nat × Nat)
    (paid : Option Nat) : FlowClearMove.In :=
  ⟨c.price.toNat, c.size.toNat, boughtOf s (tick c) c.kBuy.toNat, soldOf s (tick c) c.kSell.toNat,
   buyDemandByTick s 0, price l 127, reserve, paid⟩

/-- The ledger's BTreeMap compares the 32 bytes in wire order. -/
def keyBytes (x : List Word) : List Nat :=
  x.flatMap fun w => (List.range 8).map fun i => (w.toNat >>> (8 * i)) % 256

def ordered (p : Pending) : Pending :=
  p.mergeSort fun x y => decide (keyBytes x.1 ≤ keyBytes y.1)

/-- The caller supplies the public, ordered spends. No plaintext order or
owner payout enters the table. The packed frontier needs a spare slot. -/
def add (old : Pending) (xs : List SpendPub) (c : Clear) : Option Pending :=
  let all : Pending := (xs.map fun x => (x.intent, c)) ++ old
  if all.length < 2 ^ 24 ∧ all.names.Nodup ∧ SwapClear.none4 ∉ all.names ∧
      (∀ k ∈ all.names, k.length = 4) then some (ordered all) else none

structure Result where
  clear : Clear
  movement : FlowClearMove.Out
  pending : Pending

def settle (l : Ladder) (s : FlowStepSchedule) (xs : List SpendPub) (old : Pending)
    (reserve : Nat × Nat) (idx : Nat) (paid : Option Nat) : Option Result :=
  if 2 ≤ xs.length ∧ xs.length ≤ 48 ∧ price l 127 < 2^64 then
    (choices l s)[idx]?.bind fun c =>
      if c.tick.toNat < 128 ∧ c.price.toNat = price l c.tick.toNat ∧ c.size = l.size ∧
          c.kBuy.toNat ≤ grains ∧ c.kSell.toNat ≤ grains then
        (FlowClearMove.run (quote l s c reserve paid)).bind fun o =>
          (add old xs c).map fun p => ⟨c, o, p⟩
      else none
  else none

variable {l : Ladder} {s : FlowStepSchedule} {xs : List SpendPub} {old : Pending}
  {reserve : Nat × Nat} {idx : Nat} {paid : Option Nat} {r : Result}

structure Checked (l : Ladder) (s : FlowStepSchedule) (xs : List SpendPub) (old : Pending)
    (reserve : Nat × Nat) (idx : Nat) (paid : Option Nat) (r : Result) : Prop where
  count : 2 ≤ xs.length ∧ xs.length ≤ 48
  top : price l 127 < 2^64
  candidate : (choices l s)[idx]? = some r.clear
  atTick : r.clear.tick.toNat = (tick r.clear).val
  priced : Priced l r.clear
  moved : FlowClearMove.run (quote l s r.clear reserve paid) = some r.movement
  entries : r.pending.Perm ((xs.map fun x => (x.intent, r.clear)) ++ old)
  sorted : r.pending = ordered ((xs.map fun x => (x.intent, r.clear)) ++ old)
  cap : r.pending.length < 2^24
  unique : r.pending.names.Nodup
  present : SwapClear.none4 ∉ r.pending.names
  shaped : ∀ k ∈ r.pending.names, k.length = 4

theorem checked (h : settle l s xs old reserve idx paid = some r) :
    Checked l s xs old reserve idx paid r := by
  unfold settle at h
  split at h
  case isFalse => cases h
  rename_i b
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  case isFalse => cases h
  rename_i a
  obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold add at hp
  dsimp only at hp
  split at hp
  case isFalse => cases hp
  rename_i f
  let ps := (xs.map fun x => (x.intent, c)) ++ old
  have perm : p.Perm ps := by
    rw [← Option.some.inj hp]
    exact List.mergeSort_perm _ _
  have names := perm.map Prod.fst
  refine ⟨⟨b.1, b.2.1⟩, b.2.2, hc, ?_, ⟨a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩, ho, perm, (Option.some.inj hp).symm,
    ?_, names.nodup_iff.mpr f.2.1, fun m => f.2.2.1 (names.subset m), fun k m => f.2.2.2 k (names.subset m)⟩
  · exact (Nat.min_eq_left (Nat.le_of_lt_succ a.1)).symm
  · exact Nat.lt_of_le_of_lt (Nat.le_of_eq perm.length_eq) f.1

theorem cannot_collect_twice (h : settle l s xs old reserve idx paid = some r)
    {cm : List Word} {c : Clear} {rest : Pending} (take : r.pending.take cm = some (c, rest)) :
    cm ∉ rest.names ∧ rest.take cm = none :=
  (FlowSelfSettle.self_settle_nullifier_prevents_double_claim (checked h).unique take).2

#assert_std_axioms checked cannot_collect_twice

end PanZk.Zkvm.SolanaSquared.Pool5FlowClear

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowClear.Controls

open PanZk.Pool
open PanZk.Pool.FlowKeeperSettle (Order)
open PanZk.Zkvm.ShieldedPublicLiquidity (SpendPub)

private def sample (sell : Bool) (lots : Nat) : Order :=
  let z := SwapClear.none4
  ⟨sell, 100000, BitVec.ofNat 64 lots, 0, 25600, z, [0,0,0], z, z, [1,0,0]⟩

private def spend (name : Nat) : SpendPub :=
  let z := SwapClear.none4
  ⟨z, z, z, [BitVec.ofNat 64 name,0,0,0], z, z, 9⟩

/-- An arithmetic and table control. The lower candidate gives buyers
3 * 170 grains and sellers 2 * 256. The two-grain residual earns 40,
against a fee of 15000. The byte order is the reverse of word order. -/
private def trial (names : List Nat) (i : Nat) (paid : Option Nat) :=
  settle ⟨20,1,100,64⟩ (FlowCurve.sumSchedules [(sample false 3).schedule, (sample true 2).schedule])
    (names.map spend) [] (0,0) i paid

#guard match trial [1,256] 0 (some 40) with
  | none => false
  | some r => decide (r.movement = ⟨-14960,-200,(0,0)⟩ ∧ r.clear.kBuy = 170 ∧
      r.pending.names = [(spend 256).intent, (spend 1).intent])
#guard (trial [1,256] 0 (some 39)).isNone
#guard (trial [1,256] 0 none).isNone
#guard (trial [1,256] 2 (some 40)).isNone
#guard (trial [1] 0 (some 40)).isNone
#guard (trial [1,1] 0 (some 40)).isNone
#guard (trial [0,1] 0 (some 40)).isNone

end PanZk.Zkvm.SolanaSquared.Pool5FlowClear.Controls
