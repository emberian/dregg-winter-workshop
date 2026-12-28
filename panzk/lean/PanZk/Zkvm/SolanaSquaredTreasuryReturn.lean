-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredTreasury
import PanZk.Zkvm.SolanaSquaredBook.L1Vault

/-!
# The owner returns after a finder folds four rows into two

The exact policy and first improvement from `ZkLeanVaultFloorEmit`, with
the funding example from the treasury guide. Both payments use wires
computable at funding. The intervening improvement names a
distinct finder. This tests the contract relation and the predicates
in `Took`. The executable gate check is independent of VM execution,
signatures and settlement.
-/

namespace PanZk.Zkvm.SolanaSquared.Treasury.Return

open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract
open PanZk.ZkLean.TreasuryPolicy (Policy cap)
open PanZk.ZkLean.ParetoBountyAccount (Contract)
open PanZk.ZkLean.ParetoRatchetFloor (Ratchets cost cost_pay not_ratchets_of_cost)
open PanZk.ZkLean.VkRefinement (CircuitDesc CircuitSat Gates rowsSat)
open PanZk.ZkLean.DirectCircuit (wires rowsOf direct_wires)
open PanZk.ZkLean.SemVmBook (Block64 Sponge64)
open PanZk.ZkLean.SemVmBookSound (exprHashBlocks)
open PanZk.ZkLean.RatchetFloorEnv (circuitE gatesE)

set_option autoImplicit false

-- Policy stores predecessors. The two addresses match contract_tests.rs.
def policy : Policy := ⟨999_999, 4, 3, false⟩
def folded : CircuitDesc := { policy with sharePred := 9, rowsPred := 1 }.first
def owner : Dg := ⟨1, 2, 3, 4⟩
def finder : Dg := ⟨0x8000000000000001, 7, 0, 0xfffffffffffffff0⟩
def terms : Terms := termsOf policy owner 100 6
def amount : Nat := 20_000_000
def deposit : Move := .fund 40_000_000 900
def upgrade : Move := .improve folded finder

def funded : Contract := ⟨policy.first, 0, 40_000_000, 900⟩
def improved : Contract := ⟨folded, 0, 40_000_000, 300⟩
def paidOnce : Contract := ⟨folded, 20_000_000, 20_000_000, 300⟩
def paidTwice : Contract := ⟨folded, 40_000_000, 0, 300⟩

/-- The specialization exported as `bounty_first`. -/
theorem first_fold : Ratchets (.mk terms.first folded) :=
  PanZk.ZkLean.ParetoRatchetFloor.Proofs.fold_ratchets 1_000_000 5 4 10 2 1 20 rfl rfl rfl

/-- Both inputs to the solver are fixed at funding, including the count
before the second payment. It never inspects the replacement. -/
def originalWires (i : Nat) := wires terms.first i (i + amount)

theorem original_witness (i : Nat) (room : i + amount < lim) :
    CircuitSat terms.first i (i + amount) (originalWires i) ∧
    ∀ j k, j < rowsOf terms.first → originalWires i j k < 2 ^ 64 := by
  have bound := Nat.lt_trans room (by decide : lim < 2 ^ 64)
  apply direct_wires (direct_first policy (by decide) (by decide)) (by omega) bound
  apply (exact_pays (p := policy) rfl _ _).2
  rw [cap]
  rfl

/-- Package the solver's one private word per row with the output count
for the executable gate checker. Neither input depends on the finder. -/
def originalRows (i : Nat) : List (List Nat × Nat) :=
  (List.range (rowsOf terms.first)).map fun j =>
    ([originalWires i j 0], i + (j + 1) * (policy.unit * policy.share))

/-- The four-row witnesses prepared at funding work at both offsets.
Replaying the first list at the second offset or on the folded circuit fails. -/
theorem prepared :
    evalCircuit terms.first 0 amount (originalRows 0) = true ∧
    evalCircuit terms.first amount (amount + amount) (originalRows amount) = true ∧
    evalCircuit terms.first amount (amount + amount) (originalRows 0) = false ∧
    evalCircuit folded 0 amount (originalRows 0) = false := by decide +kernel

theorem funded_run : Run terms (fresh policy) [deposit] funded := by
  have st : Step terms (fresh policy) deposit funded :=
    .fund 40_000_000 900
      (.inr ⟨by decide, amount, by decide, ⟨2, rfl⟩,
        .inr (evalCircuit_sat prepared.1)⟩)
      (.inr ⟨by decide, by decide +kernel⟩)
  exact Run.nil.snoc st

theorem improved_run : Run terms (fresh policy) [deposit, upgrade] improved :=
  funded_run.snoc (.improve folded finder first_fold)

/-- Two actual payments through the first-circuit branch of `Step.pay`.
The same payments are legal under the circuit now in force. -/
theorem returned :
    Run terms (fresh policy) [deposit, upgrade, .pay amount, .pay amount] paidTwice ∧
    PaymentFits terms improved amount paidOnce ∧ PaymentFits terms paidOnce amount paidTwice ∧
    Effect policy.floor terms improved paidOnce (.pay amount) ∧
    Effect policy.floor terms paidOnce paidTwice (.pay amount) ∧ Capacity paidTwice := by
  have one : Step terms improved (.pay amount) paidOnce :=
    .pay amount (by decide) (.inr (evalCircuit_sat prepared.1)) (by decide)
  have two : Step terms paidOnce (.pay amount) paidTwice :=
    .pay amount (by decide) (.inr (evalCircuit_sat prepared.2.1)) (by decide)
  have r := improved_run.snoc one
  exact ⟨r.snoc two, payment_fits (treasury_capacity improved_run) one,
    payment_fits (treasury_capacity r) two, effect_of_step improved_run one,
    effect_of_step r two, treasury_capacity (r.snoc two)⟩

/-- The funding and improvement gains fit the signed ledger word. The finder receives
six saved constraint rows at 100 each, leaving 300 in the bounty. -/
theorem accounting :
    finder ≠ terms.owner ∧ cost terms.first = 12 ∧ cost folded = 6 ∧
    prize terms funded folded = 600 ∧
    Small (BitVec.ofInt 64 (deposit.gain terms (fresh policy))) ∧
    (BitVec.ofInt 64 (deposit.gain terms (fresh policy))).toInt = 40_000_900 ∧
    Small (BitVec.ofInt 64 (upgrade.gain terms funded)) ∧
    (BitVec.ofInt 64 (upgrade.gain terms funded)).toInt = -600 ∧
    paidTwice.bounty + prize terms funded folded = 900 ∧
    paidTwice.principal = 0 ∧ paidTwice.released = 40_000_000 := by
  refine ⟨by decide, cost_pay 1_000_000 5 4, cost_pay 1_000_000 10 2, rfl,
    ?_, rfl, ?_, rfl, rfl, rfl, ?_⟩
  · unfold Small
    decide +kernel
  · unfold Small
    decide +kernel
  · exact (treasury_books returned.1).2.1

/-- One lamport short still fits the principal and is under the cap.
Neither circuit can authorize it. Going back to four rows is also refused. -/
theorem refused (s : Contract) :
    ¬ Step terms improved (.pay 19_999_999) s ∧
      ¬ Step terms improved (.improve terms.first finder) s := by
  constructor
  · intro st
    have eq := (exact_pays (p := policy) rfl _ _).1 (pays_as_first improved_run rfl st)
    rw [cap] at eq
    exact (by decide : (19_999_999 : Nat) ≠ 20_000_000) (Nat.add_left_cancel eq)
  · intro st
    cases st with
    | improve _ _ h => exact not_ratchets_of_cost (by decide +kernel) h

def largeDeposit : Nat := (lim / amount) * amount

/-- A whole deposit just below the limit fits when fresh. After both
payments the principal is zero again, but the release count is live. -/
theorem funding_limit :
    Step terms (fresh policy) (.fund largeDeposit 0)
      { fresh policy with principal := largeDeposit } ∧
    ∀ s, ¬ Step terms paidTwice (.fund largeDeposit 0) s := by
  constructor
  · exact .fund largeDeposit 0
      (.inr ⟨by decide, amount, by decide, ⟨lim / amount, by decide⟩,
        .inr (evalCircuit_sat prepared.1)⟩) (.inl rfl)
  · intro s st
    have bound := (treasury_capacity (returned.1.snoc st)).1
    cases st
    exact (by decide : ¬ 40_000_000 + largeDeposit < lim) bound

#assert_std_axioms first_fold original_witness prepared funded_run improved_run returned accounting refused funding_limit

/-! ## What the entry checks

`rowsSat` peels off the last row while `Rows` starts with the first.
Accumulate the visited rows as a suffix. -/

private theorem prepend_rows {H : Sponge64} {Q : Block64 → Prop} {d : Dg} {gs : Gates}
    {w : Nat → Nat → Nat} {n i o : Nat} (hash : Nm H Q d (gatesE gs))
    (sat : rowsSat gs w n i o) :
    ∀ {k m}, Rows H Q d k o m → Rows H Q d (n + k) i m := by
  induction n generalizing o with
  | zero =>
    intro k m tail
    obtain rfl : i = o := sat
    rw [Nat.zero_add]
    exact tail
  | succ n ih =>
    intro k m tail
    obtain ⟨mid, prev, g⟩ := sat
    rw [Nat.succ_add, ← Nat.add_succ]
    exact ih prev (.row gs (w n) hash g tail)

private def originalGates : Gates := match terms.first with | .mk _ gs => gs

/-- Scope the hashes to the two descriptors and the original payment gates. -/
def queries (H : Sponge64) (x : Block64) : Prop :=
  x ∈ exprHashBlocks H .empty (circuitE terms.first) ∨
  x ∈ exprHashBlocks H .empty (circuitE folded) ∨
  x ∈ exprHashBlocks H .empty (gatesE originalGates)

theorem original_paid (H : Sponge64) (i : Nat) (room : i + amount < lim) :
    PaidBy H (queries H) (nm H (circuitE terms.first)) (w64 i) (w64 (i + amount)) := by
  have hg : Nm H (queries H) (nm H (gatesE originalGates)) (gatesE originalGates) :=
    ⟨rfl, fun _ h => .inr (.inr h)⟩
  refine paidBy_of_rows (rows := 4) (by decide) ⟨rfl, fun _ h => .inl h⟩ hg ?_
  rw [w64_nat (show i < lim by omega), w64_nat room]
  exact prepend_rows (n := 4) (w := originalWires i) (k := 0) hg
    (original_witness i room).1 (.done (i + amount))

/-- Supply the funding, improvement and payment predicates of `Took`.
The improvement uses the proof branch even for an arbitrary sponge.
Both payments name the original circuit, as with the first flag set. -/
theorem entry_checks (H : Sponge64) :
    let old := nm H (circuitE terms.first)
    let new := nm H (circuitE folded)
    let Q := queries H
    Whole H Q old old 0 (w64 funded.principal) ∧
    Earned H Q old terms.reward (w64 funded.bounty) ∧
    Bettered H Q old new terms.reward (w64 funded.bounty) (w64 600) ∧
    PaidBy H Q old (w64 improved.released) (w64 paidOnce.released) ∧
    PaidBy H Q old (w64 paidOnce.released) (w64 paidTwice.released) := by
  have old : Nm H (queries H) (nm H (circuitE terms.first)) (circuitE terms.first) :=
    ⟨rfl, fun _ h => .inl h⟩
  have new : Nm H (queries H) (nm H (circuitE folded)) (circuitE folded) :=
    ⟨rfl, fun _ h => .inr (.inl h)⟩
  have first := original_paid H 0 (by decide)
  exact ⟨⟨w64 amount, 1, 2, rfl, by decide, by decide, first⟩,
    ⟨_, old, by decide +kernel⟩, ⟨_, _, old, new, .inr first_fold, rfl⟩,
    first, original_paid H amount (by decide)⟩

/-- Form the two-account transaction the contract binds to its state change.
Authorization of the other leg is separate. -/
noncomputable def paired (H : Sponge64) (key vk inst : Dg) (nonce : Word)
    (before after : Contract) (m : Move) (other : Dg) : Prop :=
  let gain := BitVec.ofInt 64 (m.gain terms before)
  let salt := portSalt H key vk (Contract.held H before) (Contract.held H after) nonce gain
  let tx := chain (comp H) [comp H salt Dg.zero, key, other]
  m.agreed H terms ⟨tx, nonce, 44, key, inst⟩ (Contract.held H before) (Contract.held H after) gain

theorem counterparties (H : Sponge64) (key vk inst : Dg) :
    finder ≠ terms.owner ∧
    paired H key vk inst 1 funded improved upgrade finder ∧
    paired H key vk inst 2 improved paidOnce (.pay amount) owner ∧
    paired H key vk inst 3 paidOnce paidTwice (.pay amount) owner :=
  ⟨accounting.1, ⟨vk, .inl rfl⟩, ⟨vk, .inl rfl⟩, ⟨vk, .inl rfl⟩⟩

#assert_std_axioms prepend_rows original_paid entry_checks counterparties

end PanZk.Zkvm.SolanaSquared.Treasury.Return
