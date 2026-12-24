-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredShown
import PanZk.ZkLean.ParetoBountyAccount

/-!
# An account on SolanaSquared that pays whoever makes its circuit cheaper

The commitment of such an account is of a `Contract` (`PanZk.ZkLean.ParetoBountyAccount`): its circuit in force, the lamports it has
released, its principal and its bounty. Its key is of its terms alone and never changes, so an improvement is no change of key. It is a
leg like any other, in the transaction that also has the leg of whoever is paid, and the kernel does both or neither.

`contractFloor` is what a receiver accepts of a leg: one `Step`, whose gain is what the leg moves, in lamports and in nothing else. For a
payment it has evaluated the circuit on the wires it was shown. For an improvement it has checked a `.zolean` proof of `Ratchets` about the
circuit in force and the next one, and that such a proof makes the statement true is what the receiver relies on; and it has computed that the
next circuit is `direct` (`PanZk.ZkLean.DirectCircuit`), so that no payment has a private wire that only the circuit's author knows.

* `contract_over_batch`: over any accepted batch the account's states are a `Run`, so every theorem of `ParetoBountyAccount` is about the
  ledger; and what its port holds beyond principal and bounty only grows, by deposits.
* `contract_keeps`: so its circuit stays admitted for its floor, no prize touches the principal, the port still covers both, and the owner can
  work out the wires of a payment from the two counts, whoever wrote the circuit.
* `prize_is_paid_at_once`: in the action that has the improvement, everybody else together gets exactly the prize.
-/

namespace PanZk.Zkvm.SolanaSquared.Bounty

open PanZk.ZkLean.VkRefinement (CircuitDesc CircuitSat)
open PanZk.ZkLean.VaultFloor (VaultAdmits)
open PanZk.ZkLean.ParetoRatchetFloor (cost Accepts)
open PanZk.ZkLean.ParetoBountyAccount
open PanZk.ZkLean.DirectCircuit (direct wires)

variable {P : Type}

/-- What the terms with this `reward` allow an update to be, `read` giving the contract a commitment is of. -/
def contractFloor (reward : Nat) (read : Digest → Contract) (st : LegStatement) : Prop :=
  ∃ m, Step reward (read st.before) m (read st.after) ∧
    ∀ a, net (ofDeltas st.deltas) a = if a = native then m.gain reward (read st.before) else 0

/-- What the account holds beyond its principal and its bounty. -/
def surplus (read : Digest → Contract) (v : VkAccount) : Int :=
  net v.port native - ((read v.commitment).principal + (read v.commitment).bounty : Nat)

theorem AllAllowed.run {allows : Floors} {f : Digest} {reward : Nat} {read : Digest → Contract}
    (floor : allows f = contractFloor reward read) {tx : Digest} {slot : Nat} {v w : VkAccount}
    (h : AllAllowed (P := P) allows f tx slot v w) :
    (∃ ms n, Run reward (read v.commitment) ms n (read w.commitment)) ∧ surplus read w = surplus read v := by
  induction h with
  | same v => exact ⟨⟨[], 0, .nil _⟩, rfl⟩
  | leg g ok _ ih =>
    obtain ⟨⟨ms, n, run⟩, same⟩ := ih
    rw [floor] at ok
    obtain ⟨m, one, moved⟩ := ok
    refine ⟨⟨m :: ms, _, .cons one run⟩, same.trans ?_⟩
    have gains := one.gains
    have moved := moved native
    simp only [VkAccount.states, ite_true] at gains moved
    show net (adjust _ (ofDeltas g.deltas)) native - _ = _ - _
    rw [net_adjust, moved]
    show _ - ((((read g.commitment).principal + (read g.commitment).bounty : Nat)) : Int) = _
    omega

/-- **What a batch does to a contract is a run of it.** From a state whose floored accounts refine their floors, over any accepted batch,
the account at `k` is there after it with the same floor, went from the contract it was to the one it is by moves, and holds at
least as much beyond principal and bounty as before. -/
theorem contract_over_batch {cfg : Config} {be : Backend P} {allows : Floors} (sound : FloorSound be allows)
    {k : Key} {f : Digest} {reward : Nat} {read : Digest → Contract} (floor : allows f = contractFloor reward read) :
    ∀ (acts : List (Action P)) {s s' : L2State}, applyAll cfg be s acts = some s' → Floored be allows s →
      ∀ {v : VkAccount}, get k s.accounts = some (.vk v) → v.floor = some f →
        ∃ w, get k s'.accounts = some (.vk w) ∧ w.floor = some f ∧
          (∃ ms n, Run reward (read v.commitment) ms n (read w.commitment)) ∧ surplus read v ≤ surplus read w
  | [], s, s', h, _, v, g, ef => by
    obtain rfl := (Option.some.inj h).symm
    exact ⟨v, g, ef, ⟨[], 0, .nil _⟩, Int.le_refl _⟩
  | a :: acts, s, s', h, fl, v, g, ef => by
    simp only [applyAll] at h
    split at h
    · cases h
    rename_i s₁ e
    have one : applyAll cfg be s [a] = some s₁ := by simp only [applyAll, e]
    obtain ⟨fl₁, ⟨u, gu, eu, _⟩, each⟩ := solanaSquared_upgrade_preserves_floor sound [a] one fl g ef
    obtain ⟨m, m', x, y, r1, r2, g1, g2, how⟩ := each [] a [] rfl
    obtain rfl := Option.some.inj r1
    obtain rfl := Option.some.inj (e.symm.trans r2)
    obtain rfl := Account.vk.inj (Option.some.inj (g.symm.trans g1))
    obtain rfl := Account.vk.inj (Option.some.inj (gu.symm.trans g2))
    obtain ⟨w, gw, ew, ⟨l, n, run⟩, more⟩ := contract_over_batch sound floor acts h fl₁ gu eu
    have first : (∃ ms n, Run reward (read v.commitment) ms n (read u.commitment)) ∧ surplus read v ≤ surplus read u := by
      rcases how with ⟨tx, slot, all⟩ | ⟨e1, e2⟩ | ⟨d, _, _, rfl⟩
      · obtain ⟨r, q⟩ := AllAllowed.run floor all
        exact ⟨r, Int.le_of_eq q.symm⟩
      · exact ⟨by rw [e1]; exact ⟨[], 0, .nil _⟩, by unfold surplus; rw [e1, e2]; exact Int.le_refl _⟩
      · refine ⟨⟨[], 0, .nil _⟩, ?_⟩
        show net v.port native - _ ≤ net (bump _ _ v.port) native - ((read v.commitment).principal + (read v.commitment).bounty : Nat)
        rw [net_bump]; split <;> omega
    obtain ⟨⟨ms, k', r⟩, le⟩ := first
    exact ⟨w, gw, ew, ⟨ms ++ l, k' + n, r.append run⟩, Int.le_trans le more⟩

/-- **What holds of a contract holds after any batch**, whoever sent its moves, if the proofs that the batch shows are true. If its circuit was admitted for `unit * count` and its
port covered its principal and its bounty, then both are so of what it has become; it accepts the same updates by a circuit that costs
no more; and while the principal covers the cap, and the count has room for it in 64 bits, there is a payment of a lamport or more whose private
wires the owner computes from the counts before and after. -/
theorem contract_keeps {cfg : Config} {be : Backend P} {allows : Floors} {acts : List (Action P)} {s s' : L2State}
    (sound : FloorSound (be.shownAll cfg s acts) allows)
    {k : Key} {f : Digest} {reward unit count : Nat} {read : Digest → Contract} (floor : allows f = contractFloor reward read)
    (run : applyAll cfg be s acts = some s') (fl : Floored (be.shownAll cfg s acts) allows s)
    {v : VkAccount} (at_ : get k s.accounts = some (.vk v)) (ef : v.floor = some f)
    (adm : VaultAdmits (.mk (.mk unit count) (read v.commitment).circuit)) (open_ : direct (read v.commitment).circuit = true)
    (covered : 0 ≤ surplus read v) :
    ∃ w, get k s'.accounts = some (.vk w) ∧ w.floor = some f ∧ 0 ≤ surplus read w ∧
      VaultAdmits (.mk (.mk unit count) (read w.commitment).circuit) ∧
      (∀ i o, Accepts (read w.commitment).circuit i o ↔ Accepts (read v.commitment).circuit i o) ∧
      cost (read w.commitment).circuit ≤ cost (read v.commitment).circuit ∧
      (unit * count ≤ (read w.commitment).principal → (read w.commitment).released + unit * count < 2 ^ 64 →
        ∃ n t, 0 < n ∧ n ≤ unit * count ∧ Step reward (read w.commitment) (.pay n) t ∧
          CircuitSat (read w.commitment).circuit (read w.commitment).released ((read w.commitment).released + n)
            (wires (read w.commitment).circuit (read w.commitment).released ((read w.commitment).released + n))) := by
  obtain ⟨w, gw, ew, ⟨ms, n, r⟩, le⟩ := contract_over_batch sound floor acts (applyAll_shown.trans run) fl at_ ef
  have same := same_updates r
  exact ⟨w, gw, ew, Int.le_trans covered le, keeps_floor r adm, same.1, by omega, fun has room =>
    let ⟨n, t, pos, cap, st, sat, _⟩ := owner_finds_the_way_out r adm open_ has room
    ⟨n, t, pos, cap, st, sat⟩⟩

/-- **The prize is paid in the action that improves the circuit.** Of an accepted action with the leg `g`, which moves what an improvement
of the contract `c` to `next` does, all else that it moves, other accounts, exits and the fee, comes to the prize in lamports. -/
theorem prize_is_paid_at_once {cfg : Config} {be : Backend P} {s s' : L2State} {e : Exec P} {pre post : List (Leg P)} {g : Leg P}
    {reward : Nat} {c : Contract} {next : CircuitDesc} (h : apply cfg be s (.exec e) = some s') (legs : e.legs = pre ++ g :: post)
    (improves : net (ofDeltas g.deltas) native = (Move.improve next).gain reward c) :
    ∃ l written, writeAll cfg s.accounts e.writes = some (l, written) ∧
      net written native + net ((pre ++ post).flatMap fun x => ofDeltas x.deltas) native + net (amounts e.exits) native + e.fee =
        prize reward c next := by
  obtain ⟨_, _, l, written, _, ew, _, bal, _⟩ := clear_some (exec_clears h).2
  refine ⟨l, written, ew, ?_⟩
  have z := balanced_net bal native
  simp only [flow, legs, List.flatMap_append, List.flatMap_cons, net_append, improves, Move.gain, net, ite_true] at z ⊢
  omega

#assert_std_axioms AllAllowed.run contract_over_batch contract_keeps prize_is_paid_at_once

end PanZk.Zkvm.SolanaSquared.Bounty
