-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredL2
import PanZk.ZkLean.VaultFloor

/-!
# A treasury on SolanaSquared that replaces its own verifier key

The commitment of a treasury account is the count of lamports it has released, and its floor is a
`FloorSpec` of `PanZk.ZkLean.VaultFloor`. A receiver accepts a leg of it only when a proof shows the circuit
its key names satisfied from the count before to the count after (`LegSound.sat`), and what leaves the account
is the difference of the counts, in lamports and in nothing else (`LegSound.out`, `LegSound.only`).

* `vaultHolds_of_admits`: a circuit with a proof of `VaultAdmits` gives a key that refines the floor.
* `treasury_conserves`: over a batch, through any number of changes of key, each action leaves lamports held
  plus lamports released as they were, or is a deposit into the account.
* `release_capped`: one update releases no more than the cap, whichever key accepted it.
* `admitted_can_pay`: from every count an admitted key's circuit has an update that releases a lamport or more, and it is
  one the floor allows. That the account's owner signs it, and that the port holds what it releases, is the owner's to see to.
-/

namespace PanZk.Zkvm.SolanaSquared.Vault

open PanZk.ZkLean.VkRefinement (CircuitDesc CircuitSat add)
open PanZk.ZkLean.VaultFloor (FloorSpec VaultAdmits Allows allows_iff add_eq)

variable {P : Type}

/-- What the floor `unit, count` allows an update to be, `read` giving the count a commitment holds. -/
def vaultFloor (unit count : Nat) (read : Digest → Nat) (st : LegStatement) : Prop :=
  read st.before ≤ read st.after ∧ read st.after ≤ read st.before + unit * count ∧
    ∀ a, net (ofDeltas st.deltas) a = if a = native then (read st.before : Int) - read st.after else 0

/-- What a receiver has checked of a leg under the key `vk` of `circuit`. -/
structure LegSound (be : Backend P) (vk : Digest) (circuit : CircuitDesc) (read : Digest → Nat) : Prop where
  sat : ∀ st p, be.leg vk st p = true → ∃ wit, CircuitSat circuit (read st.before) (read st.after) wit
  out : ∀ st p, be.leg vk st p = true → net (ofDeltas st.deltas) native = (read st.before : Int) - read st.after
  only : ∀ st p, be.leg vk st p = true → ∀ a, a ≠ native → net (ofDeltas st.deltas) a = 0

/-- **An admitted circuit's key refines the treasury's floor.** `adm` is the public statement a `.zolean` proof establishes. -/
theorem vaultHolds_of_admits {be : Backend P} {allows : Floors} {f vk : Digest} {unit count : Nat} {circuit : CircuitDesc}
    {read : Digest → Nat} (floor : allows f = vaultFloor unit count read) (leg : LegSound be vk circuit read)
    (adm : VaultAdmits (.mk (.mk unit count) circuit)) : FloorHolds be allows f vk := by
  intro st p h
  obtain ⟨wit, sat⟩ := leg.sat st p h
  obtain ⟨h1, h2⟩ := allows_iff.1 (adm.1 _ _ wit sat)
  rw [floor]
  refine ⟨h1, h2, fun a => ?_⟩
  by_cases e : a = native
  · subst e; simpa using leg.out st p h
  · rw [leg.only st p h a e]; simp [e]

/-- Lamports in the account and lamports it has released. -/
def booked (read : Digest → Nat) (v : VkAccount) : Int := net v.port native + read v.commitment

/-- One allowed update releases no more than the cap, and what it releases leaves the port. -/
theorem release_capped {unit count : Nat} {read : Digest → Nat} {tx : Digest} {slot : Nat} {v : VkAccount} {g : Leg P}
    (ok : vaultFloor unit count read (v.states tx slot g)) :
    ∃ w : Nat, w ≤ unit * count ∧ read (v.after g).commitment = read v.commitment + w ∧
      net (v.after g).port native = net v.port native - w := by
  obtain ⟨h1, h2, h3⟩ := ok
  have h3 := h3 native
  simp only [VkAccount.states, ite_true] at h1 h2 h3
  refine ⟨read g.commitment - read v.commitment, by omega, ?_, ?_⟩
  · show read g.commitment = _; omega
  · show net (adjust v.port (ofDeltas g.deltas)) native = _
    rw [net_adjust, h3]; omega

theorem AllAllowed.booked_eq {allows : Floors} {f : Digest} {unit count : Nat} {read : Digest → Nat}
    (floor : allows f = vaultFloor unit count read) {tx : Digest} {slot : Nat} {v w : VkAccount}
    (h : AllAllowed (P := P) allows f tx slot v w) :
    booked read w = booked read v ∧ read v.commitment ≤ read w.commitment := by
  induction h with
  | same v => exact ⟨rfl, Nat.le_refl _⟩
  | leg g ok _ ih =>
    rw [floor] at ok
    obtain ⟨n, _, e1, e2⟩ := release_capped ok
    unfold booked at ih ⊢
    omega

/-- **A treasury keeps its books across its own upgrades.** Over any batch from a state whose floored accounts refine
their floors, the account at `k` is there after it with the same floor, under a key that refines it; and every action
leaves the lamports it holds plus the lamports it has released as they were, never taking a release back, or is a
deposit to it. -/
theorem treasury_conserves {cfg : Config} {be : Backend P} {allows : Floors} (sound : FloorSound be allows)
    {k : Key} {f : Digest} {unit count : Nat} {read : Digest → Nat} (floor : allows f = vaultFloor unit count read)
    {acts : List (Action P)} {s s' : L2State} (run : applyAll cfg be s acts = some s') (fl : Floored be allows s)
    {v : VkAccount} (at_ : get k s.accounts = some (.vk v)) (ef : v.floor = some f) :
    (∃ w, get k s'.accounts = some (.vk w) ∧ w.floor = some f ∧ FloorHolds be allows f w.vk) ∧
      ∀ (pre : List (Action P)) (act : Action P) (post : List (Action P)), acts = pre ++ act :: post →
        ∃ m m' x y, applyAll cfg be s pre = some m ∧ apply cfg be m act = some m' ∧
          get k m.accounts = some (.vk x) ∧ get k m'.accounts = some (.vk y) ∧
          ((booked read y = booked read x ∧ read x.commitment ≤ read y.commitment) ∨
            ∃ d : Deposit, d ∈ cfg.deposits ∧ d.to = k ∧ y = { x with port := bump d.asset d.amount x.port }) := by
  obtain ⟨_, last, each⟩ := solanaSquared_upgrade_preserves_floor sound acts run fl at_ ef
  refine ⟨last, fun pre act post q => ?_⟩
  obtain ⟨m, m', x, y, r1, r2, g1, g2, how⟩ := each pre act post q
  refine ⟨m, m', x, y, r1, r2, g1, g2, ?_⟩
  rcases how with ⟨tx, slot, all⟩ | ⟨e1, e2⟩ | d
  · exact .inl (AllAllowed.booked_eq floor all)
  · exact .inl ⟨by unfold booked; rw [e1, e2], by rw [e1]; exact Nat.le_refl _⟩
  · exact .inr d

/-- **An admitted key is not a brick**: from every count its circuit has an update the floor allows that releases a lamport
or more. -/
theorem admitted_can_pay {unit count : Nat} {circuit : CircuitDesc} (adm : VaultAdmits (.mk (.mk unit count) circuit))
    (released : Nat) : ∃ after wit, CircuitSat circuit released after wit ∧ released < after ∧ after ≤ released + unit * count := by
  obtain ⟨w, wit, sat⟩ := adm.2 released
  have h := (allows_iff.1 (adm.1 _ _ wit sat)).2
  refine ⟨_, wit, sat, ?_, h⟩
  rw [add_eq]; exact Nat.lt_add_of_pos_right (Nat.succ_pos w)

#assert_std_axioms vaultHolds_of_admits release_capped treasury_conserves admitted_can_pay

end PanZk.Zkvm.SolanaSquared.Vault
