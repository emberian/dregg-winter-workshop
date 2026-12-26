-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Bushel.CompiledExamples
import PanZk.Bushel.Pool5CellBridge

/-! # Tab payouts into Pool5

Tab deltas count units coming into escrow. Pool5 counts units released
from it. Convert signs at the port. The port checks the balance range
even on states that were never reachable from a fresh tab. -/
namespace PanZk.Bushel.Pool5CellBridge.Tab
open PanZk.Bushel.Examples
set_option autoImplicit false

def releases (ds : DeltaVec) : DeltaVec :=
  ds.map fun d => ⟨d.asset, -d.delta⟩

def portStep (c : AuthCtx) (_ : TabParams) (s : TabState) (o : TabOp) :
    StepOutcome TabRefusal (TabState × DeltaVec) :=
  if s.settled.toNat ≤ s.budget.toNat ∧ s.budget.toNat < 2^63 then
    match tabStep c s o with
    | .accepted (u, ds) => .accepted (u, releases ds)
    | .refused e => .refused e
  else .refused .budgetExceeded

theorem port_accepted {c : AuthCtx} {p : TabParams} {s u : TabState} {o : TabOp} {ds : DeltaVec}
    (h : portStep c p s o = .accepted (u, ds)) :
    s.settled.toNat ≤ s.budget.toNat ∧ s.budget.toNat < 2^63 ∧
      ∃ d, tabStep c s o = .accepted (u, d) ∧ ds = releases d := by
  unfold portStep at h
  split at h
  · rename_i ok
    split at h
    · rename_i t d he
      cases h
      exact ⟨ok.1, ok.2, d, he, rfl⟩
    · cases h
  · cases h

/-- The extra range check never refuses a reachable tab transition. -/
theorem port_complete {c : AuthCtx} {p : TabParams} {s u : TabState} {o : TabOp} {ds : DeltaVec}
    (i : TabInv p s) (h : tabStep c s o = .accepted (u, ds)) :
    portStep c p s o = .accepted (u, releases ds) := by
  have ok : s.settled.toNat ≤ s.budget.toNat ∧ s.budget.toNat < 2^63 :=
    ⟨i.2.2.2.2.2.2, i.2.1.symm ▸ p.budget_lt⟩
  simp only [portStep, ite_eq_left ok, h]

def spec : BushelSpec where
  State := TabState
  Params := TabParams
  Op := TabOp
  Refusal := TabRefusal
  init := TabEscrowBushel.init
  step := portStep
  cohort := TabEscrowBushel.cohort
  Inv := TabInv
  inv_init := tabInv_init
  inv_step := by
    intro c p s o u ds i h
    obtain ⟨_, _, d, e, _⟩ := port_accepted h
    exact tabInv_step c p s o u d i e

def held (s : TabState) (a : AssetId) : Nat :=
  if s.asset = a ∧ s.closed = 0#64 then s.budget.toNat - s.settled.toNat else 0

theorem payout (a x y : BitVec 64) (lo : y.toNat ≤ x.toNat) (hi : x.toNat < 2^63)
    (k : AssetId) :
    DeltaVec.net (releases [⟨a, 0#64 - (x - y)⟩]) k =
      if a = k then ((x.toNat - y.toNat : Nat) : Int) else 0 := by
  have e := BitVec.toNat_sub_of_le (BitVec.le_def.mpr lo)
  have size : (x - y).toNat < 2^63 := by omega
  simp only [releases, List.map_cons, List.map_nil, DeltaVec.net, BitVec.zero_sub,
    BitVec.neg_neg, Int.add_zero]
  rw [BitVec.toInt_eq_toNat_cond, ite_eq_left (show 2 * (x - y).toNat < 2^64 by omega), e]

theorem accounting : CellBalanceAccounting spec held := by
  intro c p s o u ds h a
  change portStep c p s o = .accepted (u, ds) at h
  obtain ⟨le, hi, d, he, rfl⟩ := port_accepted h
  change (held u a : Int) = (held s a : Int) - DeltaVec.net (releases d) a
  change TabOp at o
  cases o with
  | settle tick =>
    obtain ⟨_, _, hc, lt, hb, _, _, rfl, rfl⟩ := tabStep_settle_accepted he
    rw [payout _ _ _ (Nat.le_of_lt lt) (Nat.lt_of_le_of_lt hb hi)]
    by_cases ha : s.asset = a <;> simp [held, ha, hc] <;> omega
  | roll e =>
    obtain ⟨_, _, _, rfl, rfl⟩ := tabStep_roll_accepted he
    simp [held, releases]
  | expire =>
    obtain ⟨_, hc, _, _, rfl, rfl⟩ := tabStep_expire_accepted he
    rw [payout _ _ _ le hi]
    by_cases ha : s.asset = a <;> simp [held, ha, hc]

theorem trace_balance (HState : spec.State → Digest50) (bridge : AssetBridge)
    (HBus : Sponge64) (depth : Nat) (p : spec.Params)
    {s t : Pool5LedgerState spec} (inv : spec.Inv p s.cellState)
    (h : Pool5CellTrace spec HState bridge HBus depth p s t) (a : AssetId) :
    t.poolSupply a + held t.cellState a = s.poolSupply a + held s.cellState a :=
  (pool5_cell_port_seq_zero_inflation spec HState held accounting bridge HBus depth p inv h).2.1 a

#assert_std_axioms port_complete accounting trace_balance
end PanZk.Bushel.Pool5CellBridge.Tab
