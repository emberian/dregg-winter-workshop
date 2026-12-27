-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.CustodySettles
import SolanaLift.SolanaSquared.MainnetEvalSettledBatch
import PanZk.Zkvm.SolanaSquaredBook.Reserve

/-!
# What a settled batch did to the ledger

`settled_ledger`: a settlement of `vault_node.so` in a history of Solana's, by a receipt of the custody book's last proof, is a list of the
kernel's actions from the ledger under the vault's root before to one under its root after. So it has the kernel's laws, action by action
(`Lawful`): what an asset's accounts hold changes by what crossed and by nothing else, a transaction that was done is not done again, and an
account under a key changes by that key's leg, a consented upgrade or an entry of the queue. The same actions give the exact
inbox advance, exit count and committee decision, including forced replay up to action counter wrap (`CustodyEffects`).

Its other outcomes are found in that settlement: coins in a counted case, an opening that failed, an accepted binary proof of no run, blocks of
the ledger's hash that collide, or two links of the inbox's chain that do.
-/

namespace SolanaLift.SolanaSquared.Whole
open SolanaLift.Asm SolanaLift.Vault SolanaLift.LastProof Dsig.LastProof.Ext Dsig.Piop
open SolanaLift.Vault.Clean (SettleInput wordsAt v3StateRoot)
open PanZk.Zkvm.SolanaSquared (Action Backend Config L2State applyAll)
open PanZk.Zkvm PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

/-- The kernel's laws of the actions `acts`, that took `st` to `st'`. -/
structure Lawful {S : Type} (cfg : Config) (be : Backend S) (st : L2State) (acts : List (Action S)) (st' : L2State) : Prop where
  /-- Of every asset, what the accounts hold, with the fees, is what they held and what the entries taken in brought, less what the exits take. -/
  crossed : ∀ a, SolanaSquared.supply st' a =
    SolanaSquared.supply st a + PrivateL3.paidIn cfg st.inbox st'.inbox a - SolanaSquared.net (SolanaSquared.amounts (acts.flatMap exitsOf)) a
  /-- And of an asset that the vault's balances count, as lamports, it changes by as much as they do. Tokens of Solana's mints they do not count. -/
  conserved : ∀ a, cfg.counted a = true → SolanaSquared.supply st' a - SolanaSquared.supply st a = SolanaSquared.net st'.vault a - SolanaSquared.net st.vault a
  each : ∀ front act back, acts = front ++ act :: back → ∃ s s', applyAll cfg be st front = some s ∧ SolanaSquared.apply cfg be s act = some s' ∧
    (∀ e, act = .exec e → e.tx ∉ s.done) ∧
    ∀ (k : SolanaSquared.Key) (v : SolanaSquared.VkAccount), SolanaSquared.get k s.accounts = some (.vk v) →
      ∃ w, SolanaSquared.get k s'.accounts = some (.vk w) ∧ w.floor = v.floor ∧
        (w = v ∨ (∃ e, act = .exec e ∧ SolanaSquared.Updated be e.tx s.slot k v w) ∨
          (∃ vk skip auth p, act = .upgrade k vk skip auth p ∧ SolanaSquared.Upgraded cfg be s k v w vk skip auth p) ∨
          ∃ d, cfg.deposits[s.inbox]? = some d ∧ d.to = k ∧ w = { v with port := SolanaSquared.bump d.asset d.amount v.port })

theorem Lawful.of_run {S : Type} {cfg : Config} {be : Backend S} {st st' : L2State} {acts : List (Action S)}
    (h : applyAll cfg be st acts = some st') : Lawful cfg be st acts st' := by
  refine ⟨fun a => (PrivateL3.supply_gains a acts h).2, fun a k => SolanaSquared.solanaSquared_zero_inflation a acts h k, fun front act back e => ?_⟩
  subst e
  obtain ⟨s, s', before, one⟩ := cut front h
  refine ⟨s, s', before, one, fun e q again => ?_, fun k v g => SolanaSquared.vkAccount_needs_its_key one g⟩
  subst q
  rw [SolanaSquared.no_replay again] at one
  cases one
where
  cut {act : Action S} {back : List (Action S)} : ∀ (front : List (Action S)) {st : L2State},
      applyAll cfg be st (front ++ act :: back) = some st' →
      ∃ s s', applyAll cfg be st front = some s ∧ SolanaSquared.apply cfg be s act = some s'
    | [], st, h => by
      simp only [List.nil_append, applyAll] at h
      split at h
      · cases h
      · rename_i s' e; exact ⟨st, s', rfl, e⟩
    | x :: front, st, h => by
      simp only [List.cons_append, applyAll] at h ⊢
      split at h
      · cases h
      · exact cut front h

/-- All ledger conclusions about one list of actions. A claim keeps this
whole witness, including the instance, outbox and payments it was checked against. -/
structure SettledActions (H : Comp) (Q : Asked) (π : Permutation) (cfg : Config)
    (stmt : List Nat) (afterRoot : List UInt64) (st : L2State) (own : List Record)
    (inst : Dg) (here : Word × Word × Word) (ds es : List Crossing) (acts : List (Action Seal)) (st' : L2State) : Prop where
  instanceKey : InstOf π (dgIn stmt 0) inst here
  taken : Taken H (frameOf stmt).ref (w64 st.inbox) own ds
  exits : (frameOf stmt).exits = exitRoot keccakF24 (dgIn stmt 0) (es.map exitLeaf)
  count : (frameOf stmt).count = w64 es.length
  total : (frameOf stmt).total.toNat = solTotal (es.map exitLeaf)
  paid : acts.flatMap exitsOf = es.map (fun x => x.pays H)
  run : applyAll cfg (closedBackend H Q π inst) st acts = some st'
  root : rootIs (rootOf H st') afterRoot
  laws : Lawful cfg (closedBackend H Q π inst) st acts st'
  effects : CustodyEffects H Q cfg inst (frameOf stmt) st own es acts st'

/-- A bridged asset's exits are covered by its initial holdings and the entries
actually consumed. In particular, when the starting supply is zero, no more
tokens leave than entered. No separate run or final state is required. -/
theorem SettledActions.tokens_covered {H : Comp} {Q : Asked} {π : Permutation} {cfg : Config}
    {stmt : List Nat} {afterRoot : List UInt64} {st : L2State} {own : List Record}
    {inst : Dg} {here : Word × Word × Word} {ds es : List Crossing} {acts : List (Action Seal)} {st' : L2State}
    (b : SettledActions H Q π cfg stmt afterRoot st own inst here ds es acts st')
    {a : SolanaSquared.Asset} (l1 : fromL1 a = true) :
    SolanaSquared.net (SolanaSquared.amounts (es.map fun x => x.pays H)) a ≤
      SolanaSquared.supply st a + PrivateL3.paidIn cfg st.inbox (st.inbox + own.length) a := by
  have total := b.laws.crossed a
  rw [b.paid, b.effects.cursor] at total
  have nonneg := tokens_nonneg b.effects.good b.effects.stateIn l1
  omega

section
variable {ι M P : Type} {d : Deployment Ext ι M} {r : Past_} {vault receipt : Dg}
  {R : Room Ext} {c : Check Ext P} {p : Plan} {I state : Bytes} {base : UInt64} {H : Comp} {Q : Asked} {π : Permutation} {cfg : Config}

/-- **A settled batch, from the transaction on Solana to the ledger's own laws.** `own` are the records that the chain in the receipt is over
and that the ledger's queue has; `st` is a ledger under the vault's root before the settlement. -/
theorem settled_ledger (a : CleanAssumes d) (hr : r ∈ d.setup.runs) (req : SettleInput r vault receipt)
    (e : MultiEvidence R c p I state base) (room : CustodyRoom R custodyBookWords) (same : ReceiptAt (r.before receipt) state base)
    (bc : BookCfg H Q cfg) {st : L2State} (g : Good st) (w : StateIn H Q st) (ri : RootIn H Q st)
    (under : rootIs (rootOf H st) (wordsAt (r.before vault) v3StateRoot))
    (own : List Record) (before : Dg) (few : own.length < 2 ^ 64)
    (chained : (frameOf c.stmt).inbox = if own = [] then Dg.zero else linked keccakF24 before own)
    (consumed : (frameOf c.stmt).consumedTo = w64 st.inbox + w64 own.length)
    (queue : ∀ j (hj : j < own.length), cfg.deposits[st.inbox + j]? = some (depositOf H own[j])) :
    c.Unlucky R ∨ e.view.Broke ∨ c.Groundless H Q π R ∨ Broken H Q ∨
      PrefixConflict H (frameOf c.stmt) st.inbox before own ∨
      ∃ (inst : Dg) (here : Word × Word × Word) (ds es : List Crossing) (acts : List (Action Seal)) (st' : L2State),
        SettledActions H Q π cfg c.stmt (wordsAt (r.after vault) v3StateRoot) st own inst here ds es acts st' := by
  rcases e.settles_ledger (π := π) room same (a.settled hr req) bc g w ri under own before few chained consumed queue with
    h | h | h | h | h | ⟨inst, here, ds, es, acts, st', io, taken, exits, count, total, run, root, paid, effects⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨inst, here, ds, es, acts, st', io, taken, exits, count, total, paid, run, root, .of_run run, effects⟩))))

end

#assert_std_axioms Lawful.of_run SettledActions.tokens_covered settled_ledger

end SolanaLift.SolanaSquared.Whole
