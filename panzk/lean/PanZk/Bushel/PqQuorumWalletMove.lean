-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Bushel.PqQuorumWalletBook

/-!
# A wallet of today goes under the book's key

A wallet whose account has the digest of its own keyset, or of its own guardians' policy, for a key is no book's, so nobody has a proof for it when the vault is frozen
(`unread_key_never_moves`). While the ledger lives it goes under the book's key (`PqQuorumWalletBook`), by the signatures it has.

* **In its place** (`moves_in_place`), for a wallet of devices alone. Its key takes any commitment, so one leg that moves nothing puts the wallet's own there, and then the present key agrees to the
  next one. The address stays, so what was sent there, what others hold of it and what it issued stay too; so do its balances and its floor, which has to admit the book. The account's count goes to the next generation: what the
  devices signed for the old key is for counts that are past.
* **By a leg to a new account** (`moves_over`), for a wallet with guardians. Its key names the guardians alone; the devices in force are in the commitment, which nobody who judges a change of key is shown. So such
  a key has no next one, and all that the account holds goes over in one transaction with a leg of each: the old wallet's spend, and the new wallet's. Both name the transaction, which is done once.

Nothing is made or lost in either (`apply_conserves`), whatever else the transaction does.
-/

namespace PanZk.Bushel.PqQuorumWallet

open PanZk.Bushel.GuardedWallet (Policy State)
open PanZk.Zkvm.SolanaSquared

set_option autoImplicit false

section Moves
variable {P : Type} {cfg : Config} {be : Backend P} {H : Book.Comp} {Q : Book.Asked}

/-- Of legs of different accounts each is accepted on its account as that was, and leaves it as it says. -/
theorem legs_apart {tx : Digest} {slot : Nat} : ∀ {gs : List (Zkvm.SolanaSquared.Leg P)} {l l' : Ledger}, legAllCfg cfg be tx slot l gs = some l' → (gs.map (·.key)).Nodup →
    ∀ g ∈ gs, ∀ v, get g.key l = some (.vk v) → be.leg v.vk (v.states tx slot g) g.proof = true ∧ get g.key l' = some (.vk (v.after g))
  | [], _, _, _, _, g, m, _, _ => by cases m
  | x :: gs, l, l', h, nd, g, m, v, at_ => by
    simp only [List.map_cons, List.nodup_cons] at nd
    simp only [legAllCfg] at h
    split at h
    · cases h
    rename_i l₁ e
    obtain ⟨u, gu, ok, _, rfl⟩ := legCfg_some e
    rcases List.mem_cons.1 m with rfl | m
    · obtain rfl := Account.vk.inj (Option.some.inj (gu.symm.trans at_))
      exact ⟨ok, by rw [legAllCfg_other gs h nd.1, get_put, ite_eq_left rfl]⟩
    · have ne : x.key ≠ g.key := fun q => nd.1 (q ▸ List.mem_map_of_mem m)
      exact legs_apart h nd.2 g m v (by rw [get_put, ite_eq_right ne]; exact at_)

/-- What an accepted transaction did to the accounts it has one leg of. -/
theorem exec_legs {s s' : L2State} {e : Exec P} (h : apply cfg be s (.exec e) = some s') (nd : (e.legs.map (·.key)).Nodup) {g : Zkvm.SolanaSquared.Leg P} (m : g ∈ e.legs) {v : VkAccount}
    (at_ : get g.key s.accounts = some (.vk v)) :
    be.leg v.vk (v.states e.tx s.slot g) g.proof = true ∧ get g.key s'.accounts = some (.vk (v.after g)) ∧ s'.done = e.tx :: s.done := by
  obtain ⟨_, _, l, written, l', ew, el, _, _, rfl⟩ := clear_some (exec_clears h).2
  obtain ⟨a, b⟩ := legs_apart el nd g m v (writeAll_vk _ ew at_)
  exact ⟨a, b, rfl⟩

/-- **A wallet of devices goes under the book's key in its place.** A transaction has a leg of the account that moves nothing and leaves the new wallet's commitment, and then the account has a change of key. Then the
account is at the same address under the book's key `X`, stands at the wallet `Pol`, `ws`, and has the floor and the balances that it had. The old key agreed to both, both are done once, and the account's count is past every one that the old key signed for. -/
theorem moves_in_place {s s₁ s₂ : L2State} {e : Exec P} {g : Zkvm.SolanaSquared.Leg P} (one : e.legs = [g]) {v : VkAccount} (at_ : get g.key s.accounts = some (.vk v))
    (still : ∀ a, net (ofDeltas g.deltas) a = 0) {Pol : Policy} {ws : State} {c : Book.Dg} (stands : Stands H Q Pol ws c) (com : g.commitment = Book.wide c)
    (h₁ : apply cfg be s (.exec e) = some s₁) {X : Digest} {skip : Nat} {auth p : P} (h₂ : apply cfg be s₁ (.upgrade g.key X skip auth p) = some s₂) :
    ∃ w, get g.key s₂.accounts = some (.vk w) ∧ w.vk = X ∧ Stands H Q Pol ws (Book.nar w.commitment) ∧ w.floor = v.floor ∧ (∀ a, net w.port a = net v.port a) ∧
      v.nonce + g.skip < w.nonce ∧ be.leg v.vk (v.states e.tx s.slot g) g.proof = true ∧
      (∃ n, v.nonce + g.skip < n ∧ n < w.nonce ∧ be.handover v.vk (cfg.handoverTx g.key n X) g.key n X auth = true ∧ cfg.handoverTx g.key n X ∈ s₂.done) ∧ e.tx ∈ s₂.done ∧
      ∀ a, supply s₂ a - supply s a = net s₂.vault a - net s.vault a := by
  obtain ⟨ok, at₁, d₁⟩ := exec_legs h₁ (by simp [one]) (by simp [one]) at_
  have c₁ := fun a => apply_conserves h₁ a
  have c₂ := fun a => apply_conserves h₂ a
  simp only [apply, at₁] at h₂
  obtain ⟨_, _, hand, _, rfl⟩ := rekey_some h₂
  have lt := lt_firstOfNext ((v.after g).nonce + skip)
  have n : (v.after g).nonce = v.nonce + g.skip + 1 := rfl
  refine ⟨{ v.after g with vk := X, nonce := firstOfNext ((v.after g).nonce + skip) }, by rw [get_put, ite_eq_left rfl], rfl, ?_, rfl, fun a => ?_, ?_, ok, ⟨_, ?_, lt, hand, List.mem_cons_self⟩, ?_, fun a => ?_⟩
  · show Stands H Q Pol ws (Book.nar g.commitment)
    rw [com, Book.nar_wide]; exact stands
  · show net (adjust v.port (ofDeltas g.deltas)) a = _
    rw [net_adjust, still]; omega
  · show _ < firstOfNext _
    omega
  · omega
  · exact List.mem_cons_of_mem _ (by rw [d₁]; exact List.mem_cons_self)
  · have := c₁ a; have := c₂ a; omega

/-- **All that a wallet holds goes over to an account under the book's key, in one transaction.** `old` is its leg and `new` is that of the new account, which moves in what `old` moves out, and `old` moves out all there is. Then the old
account has nothing, the new one has what both had, of every asset, and is the wallet it was; each key accepted its own leg, and the transaction is done once. -/
theorem moves_over {s s' : L2State} {e : Exec P} {old new : Zkvm.SolanaSquared.Leg P} (legs : e.legs = [old, new]) (two : old.key ≠ new.key) {v w : VkAccount}
    (at_ : get old.key s.accounts = some (.vk v)) (at' : get new.key s.accounts = some (.vk w)) (all : ∀ a, net v.port a + net (ofDeltas old.deltas) a = 0)
    (same : ∀ a, net (ofDeltas new.deltas) a = -net (ofDeltas old.deltas) a) {Pol : Policy} {ws : State} (stands : Stands H Q Pol ws (Book.nar w.commitment)) (stays : new.commitment = w.commitment)
    (h : apply cfg be s (.exec e) = some s') :
    ∃ v' w', get old.key s'.accounts = some (.vk v') ∧ get new.key s'.accounts = some (.vk w') ∧ (∀ a, net v'.port a = 0) ∧ (∀ a, net w'.port a = net w.port a + net v.port a) ∧
      w'.vk = w.vk ∧ Stands H Q Pol ws (Book.nar w'.commitment) ∧ be.leg v.vk (v.states e.tx s.slot old) old.proof = true ∧ be.leg w.vk (w.states e.tx s.slot new) new.proof = true ∧
      e.tx ∈ s'.done ∧ (∀ e' : Exec P, e'.tx = e.tx → apply cfg be s' (.exec e') = none) ∧ ∀ a, supply s' a - supply s a = net s'.vault a - net s.vault a := by
  have nd : (e.legs.map (·.key)).Nodup := by simp [legs, two]
  obtain ⟨ok, a₁, d⟩ := exec_legs h nd (by simp [legs]) at_
  obtain ⟨ok', a₂, -⟩ := exec_legs h nd (by simp [legs]) at'
  have done_ : e.tx ∈ s'.done := by rw [d]; exact List.mem_cons_self
  refine ⟨_, _, a₁, a₂, fun a => ?_, fun a => ?_, rfl, ?_, ok, ok', done_, fun e' q => no_replay (q ▸ done_), fun a => apply_conserves h a⟩
  · show net (adjust v.port (ofDeltas old.deltas)) a = 0
    rw [net_adjust]; exact all a
  · show net (adjust w.port (ofDeltas new.deltas)) a = _
    rw [net_adjust, same]; have := all a; omega
  · show Stands H Q Pol ws (Book.nar new.commitment)
    rw [stays]; exact stands

end Moves

/-! ## Both, run -/

section Teeth
open Example

/-- What the pool's holders sign for: their own keyset, in blocks. The digests here are of a hash without security. -/
def toyHash : Book.Comp := fun x y => ⟨x.a * 3 + y.a + 1, x.b + y.b * 5, x.c + y.c, x.d + y.d⟩

def itsCommitment : Digest := Book.wide (commit toyHash alone three)

/-- In its place: a leg that lists zero lamports and leaves the commitment, and the next key, which is the folded cell's here. The pool keeps its address and its 300 lamports, and its count is the next generation's. The same leg is not taken again. -/
#tooth tooth_in_place :
    let leg : Exec Unit := ⟨7#400, [], .builtin (), [⟨pool, itsCommitment, [⟨native, 0#64⟩], (), 0⟩], [], 0⟩
    (applyAll cfg be start [.exec leg, .upgrade pool keyFolded 0 () ()]).map (fun s => Zkvm.SolanaSquared.get pool s.accounts) =
        some (some (.vk ⟨keyFolded, none, itsCommitment, [(native, 300)], 1024⟩)) ∧
      applyAll cfg be start [.exec leg, .upgrade pool keyFolded 0 () (), .exec leg] = none := by kernel_decide

/-- Over to a new account: it is made with the wallet's commitment, and one transaction empties the pool into it. A leg that moves in more than went out is refused. -/
#tooth tooth_over :
    let made : Key := cfg.home keyAny none itsCommitment 0
    let both (n : BitVec 64) : Exec Unit := ⟨7#400, [], .builtin (), [⟨pool, 0#400, [⟨native, -300#64⟩], (), 0⟩, ⟨made, itsCommitment, [⟨native, n⟩], (), 0⟩], [], 0⟩
    (applyAll cfg be start [.create keyAny none itsCommitment 0 (), .exec (both 300#64)]).map (fun s => [pool, made].map fun k => Zkvm.SolanaSquared.get k s.accounts) =
        some [some (.vk ⟨keyAny, none, 0#400, [(native, 0)], 1⟩), some (.vk ⟨keyAny, none, itsCommitment, [(native, 300)], 1⟩)] ∧
      applyAll cfg be start [.create keyAny none itsCommitment 0 (), .exec (both 301#64)] = none ∧
      applyAll cfg be start [.create keyAny none itsCommitment 0 (), .exec (both 300#64), .exec (both 300#64)] = none := by kernel_decide

end Teeth

#assert_std_axioms legs_apart exec_legs moves_in_place moves_over tooth_in_place tooth_over

end PanZk.Bushel.PqQuorumWallet
