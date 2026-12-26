-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredL2
import PanZk.Zkvm.Rights

/-!
# A component as an account of the ledger

An account under a key (`VkAccount`) stands for a `Component` of `PanZk.Zkvm.Rights` when its commitment is of the
component's state and its port is what the component holds (`Stands`): of an asset that is not its own to issue, no less
than the component holds; of a bearer sub-asset that it issues (`isHomeSubAsset`), exactly what the component holds of its
`credit` less the credit, so that the account owes on the ledger what is out. The key is the component's (`KeyOf`) when a
step of the component is read from every proof under it, and the deltas and the proof of every step are computed
(`KeyOf.prove`).

* `leg_stands`: a leg that the ledger takes is a step of the component at the ledger's slot, moving what the step moves, a
  holder's only where the holder asked for that step in that transaction; and the account stands for the component after it.
  Otherwise the proof was read as a step from another state with the same commitment. So what `Honors` says of every step
  is so of every leg, whoever sends it.
* `step_is_taken`: the ledger takes the leg of every step of the component (`KeyOf.legOf`), and refuses none for what the
  account holds. `tick_is_taken`: anybody brings the component's time to the slot. `claim_is_taken`: the leg of a holder's
  claim that can be given up is computed (`claimLeg`), the ledger takes it, and every other holder's claims are as they were.
* `claim_is_delivered`: the action of that leg and of the holder's own, with nothing written, nothing out to L1 and no fee,
  is one the kernel accepts, and after it the holder's account has exactly what the terms pay, less what they ask. So a
  holder that is paid needs nobody's action but its own, and none of what it is paid is a fee or leaves the ledger.
  The transaction the holder asked for names the receiving account. The kernel checks its proof at the address and
  verifier in the trusted holder directory (`AuthorizedDestination`). Any action first marking that transaction done
  needs this account's consent, barring an actual handover with the same digest (`RequiresConsent`).
  `leg_stands` says the other half: a holder's step is in no transaction but the one the holder asked for.
* `upgrade_keeps_component`, `upgrade_keeps_claims`: an account that was made with a floor stands for the same component in
  the same state after a change of its key, and where every key the floor admits is the component's (`FloorOf`), a holder's
  claim is taken under the new key and delivered when the holder supplies its matching authorized leg.

A claim that is an asset of the ledger (`Terms.hand`) needs no separate signature under the component's key.
`handed_in_was_held`: the ledger checks the writes and all the legs funding a receipt. Each non-issuing account
had enough before the action for its own net debit, even when several payers share the cost and use repeated legs.
`sole_payer_covers_receipt` gives the stronger bound on one payer if it alone funds the receipt.

The port has each asset once (`Tidy`), which an account keeps (`tidy_adjust`).

What these theorems do not say: that an account made without a floor keeps its key; that the component's time is not
ahead of the ledger's when the account is made; and that a holder knows the state behind the commitment, without which
it has no proof to send.
-/

namespace PanZk.Zkvm.Rights.Ledger

open PanZk.Bushel (DeltaVec)
open PanZk.Zkvm.SolanaSquared

set_option autoImplicit false

variable {P S K H : Type}

/-- A port that has each asset once. -/
def Tidy (x : Balances) : Prop := (x.map Prod.fst).Nodup

theorem net_absent {a : Asset} : ∀ {x : Balances}, a ∉ x.map Prod.fst → net x a = 0
  | [], _ => rfl
  | (b, n) :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [net, net_absent h.2, ite_eq_right (fun e => h.1 e.symm)]; rfl

theorem net_of_mem {a : Asset} {m : Int} : ∀ {x : Balances}, Tidy x → (a, m) ∈ x → net x a = m
  | (b, n) :: l, t, h => by
    have t' := List.nodup_cons.mp t
    rcases List.mem_cons.mp h with e | e
    · cases e
      rw [net, net_absent t'.1]; simp
    · have here : a ∈ l.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) e
      have ne : b ≠ a := fun q => by subst q; exact t'.1 here
      rw [net, ite_eq_right ne, net_of_mem t'.2 e]; omega

theorem keys_bump (a : Asset) (n : Int) {k : Asset} :
    ∀ {l : Balances}, k ∈ (bump a n l).map Prod.fst → k = a ∨ k ∈ l.map Prod.fst
  | [], h => by simp only [bump, List.map_cons, List.map_nil, List.mem_singleton] at h; exact .inl h
  | (b, m) :: l, h => by
    unfold bump at h
    split at h
    · exact .inr h
    · simp only [List.map_cons, List.mem_cons] at h ⊢
      rcases h with e | e
      · exact .inr (.inl e)
      · rcases keys_bump a n e with q | q
        · exact .inl q
        · exact .inr (.inr q)

theorem tidy_bump (a : Asset) (n : Int) : ∀ {l : Balances}, Tidy l → Tidy (bump a n l)
  | [], _ => by simp [bump, Tidy]
  | (b, m) :: l, t => by
    have t' := List.nodup_cons.mp t
    unfold bump
    split
    · exact t
    · rename_i ne
      refine List.nodup_cons.mpr ⟨fun h => ?_, tidy_bump a n t'.2⟩
      rcases keys_bump a n h with q | q
      · exact ne q
      · exact t'.1 q

theorem tidy_adjust : ∀ (x : Balances) {port : Balances}, Tidy port → Tidy (adjust port x)
  | [], _, t => t
  | (b, n) :: x, port, t => by
    show Tidy (adjust (bump b n port) x)
    exact tidy_adjust x (tidy_bump b n t)

/-- A tidy port that is not below zero in any asset but those its account issues is one the ledger lets a leg leave. -/
theorem portSolvent_of {cfg : Config} {home : Key} {x : Balances} (t : Tidy x)
    (h : ∀ a, isHomeSubAsset cfg home a = false → 0 ≤ net x a) : portSolvent cfg home x = true := by
  unfold portSolvent
  rw [List.all_eq_true]
  intro e he
  show (decide (0 ≤ e.2) || isHomeSubAsset cfg home e.1) = true
  have m := net_of_mem (a := e.1) (m := e.2) t he
  cases own : isHomeSubAsset cfg home e.1 with
  | true => rw [Bool.or_true]
  | false =>
    have := h e.1 own
    rw [Bool.or_false, decide_eq_true_eq]; omega

/-- The account `v` at `home` is the component in the state `s`: its commitment is of `s`; of an asset that is not its own
to issue its port has no less than the component holds (it may have more: anybody can pay into an account); and of a
sub-asset that it issues, the component holds what is not out of `credit`, and the port owes the rest. -/
structure Stands (cfg : Config) (home : Key) (credit : Asset → Nat) (c : Component S Asset K H) (com : S → Digest)
    (v : VkAccount) (s : S) : Prop where
  commitment : v.commitment = com s
  tidy : Tidy v.port
  port : ∀ a, isHomeSubAsset cfg home a = false → (c.held s a : Int) ≤ net v.port a
  issued : ∀ a, isHomeSubAsset cfg home a = true → net v.port a + (credit a : Int) = c.held s a

/-- **The key is the component's.** From a proof under it a step of the component is read, between the two commitments, at
the ledger's slot, which moves what the leg moves, and which a holder makes only where the holder asked for that very step
in that transaction (`says`). And the deltas and the proof of every such step are computed (`prove`, `proves`): nobody is
kept from a step of the component for want of one. `asked h tx s x t` is the holder's word for the step from `s` to `t`:
its signature on what the step does, or, for a claim that is an asset, nothing, since the ledger takes the asset from an
account only by that account's own word. -/
structure KeyOf (be : Backend P) (vk : Digest) (c : Component S Asset K H) (com : S → Digest)
    (asked : H → Digest → S → Act H Asset → S → Prop) where
  read : LegStatement → P → S × Act H Asset × S
  says : ∀ (st : LegStatement) (proof : P), be.leg vk st proof = true →
    com (read st proof).1 = st.before ∧ com (read st proof).2.2 = st.after ∧
      c.step (read st proof).1 (read st proof).2.1 (read st proof).2.2 ∧ c.now (read st proof).2.2 = st.slot ∧
      (∀ h, (read st proof).2.1.who = some h →
        asked h st.tx (read st proof).1 (read st proof).2.1 (read st proof).2.2) ∧
      ∀ a, DeltaVec.net st.deltas a = ((read st proof).2.1.put a : Int) - (read st proof).2.1.out a
  /-- The deltas and the proof of a step, in a transaction, for an account and its count. -/
  prove : S → Act H Asset → S → Digest → Key → Nat → DeltaVec × P
  proves : ∀ (s : S) (x : Act H Asset) (t : S) (tx : Digest) (key : Key) (nonce : Nat), c.step s x t →
    (∀ h, x.who = some h → asked h tx s x t) →
    (∀ a, DeltaVec.net (prove s x t tx key nonce).1 a = (x.put a : Int) - x.out a) ∧
      be.leg vk ⟨tx, key, nonce, c.now t, com s, com t, (prove s x t tx key nonce).1⟩ (prove s x t tx key nonce).2 = true

variable {be : Backend P} {c : Component S Asset K H} {com : S → Digest} {asked : H → Digest → S → Act H Asset → S → Prop}
  {inv : S → Prop} {cfg : Config} {credit : Asset → Nat}

/-- The leg of a step of the component: for the account at `k` and its count `nonce`, in the transaction `tx`. -/
def KeyOf.legOf {vk : Digest} (key : KeyOf be vk c com asked) (s : S) (x : Act H Asset) (t : S) (tx : Digest) (k : Key)
    (nonce : Nat) : Leg P :=
  ⟨k, com t, (key.prove s x t tx k nonce).1, (key.prove s x t tx k nonce).2, 0⟩

/-- An account that stands for the component stands for it after a leg that moves what a step moves. -/
theorem Stands.after {home : Key} {v : VkAccount} {s t : S} {x : Act H Asset} (st : Stands cfg home credit c com v s)
    (hon : Honors c inv) (i : inv s) (step : c.step s x t) (g : Leg P)
    (mv : ∀ a, DeltaVec.net g.deltas a = (x.put a : Int) - x.out a) (ct : g.commitment = com t) :
    Stands cfg home credit c com (v.after g) t := by
  refine ⟨ct, tidy_adjust _ st.tidy, fun a na => ?_, fun a own => ?_⟩
  · show (c.held t a : Int) ≤ net (adjust v.port (ofDeltas g.deltas)) a
    have m := mv a
    have b := hon.balance i step a
    have p := st.port a na
    rw [net_adjust, net_ofDeltas]; omega
  · show net (adjust v.port (ofDeltas g.deltas)) a + (credit a : Int) = c.held t a
    have m := mv a
    have b := hon.balance i step a
    have p := st.issued a own
    rw [net_adjust, net_ofDeltas]; omega

/-- **A leg that the ledger takes is a step of the component**, at the ledger's slot, a holder's only where the holder asked
for it, and it moves what the step moves; and the account stands for the component after it as before. Or the proof was
read as a step from another state, which has the commitment of the account's. -/
theorem leg_stands {v : VkAccount} (key : KeyOf be v.vk c com asked) (hon : Honors c inv) {s : S} (i : inv s)
    {tx : Digest} {slot : Nat} {l l' : Ledger} {g : Leg P} (st : Stands cfg g.key credit c com v s)
    (at_ : get g.key l = some (.vk v)) (h : legCfg cfg be tx slot l g = some l') :
    ((key.read (v.states tx slot g) g.proof).1 ≠ s ∧ com (key.read (v.states tx slot g) g.proof).1 = com s) ∨
      ∃ x t, c.step s x t ∧ c.now t = slot ∧ (∀ who, x.who = some who → asked who tx s x t) ∧ inv t ∧
        (∀ a, DeltaVec.net g.deltas a = (x.put a : Int) - x.out a) ∧
        get g.key l' = some (.vk (v.after g)) ∧ Stands cfg g.key credit c com (v.after g) t := by
  obtain ⟨w, e, ok, _, rfl⟩ := legCfg_some h
  rw [at_] at e
  cases e
  obtain ⟨cs, ct, step, time, sig, mv⟩ := key.says (v.states tx slot g) g.proof ok
  by_cases q : (key.read (v.states tx slot g) g.proof).1 = s
  · rw [q] at step sig
    exact .inr ⟨_, _, step, time, sig, hon.keeps i step, mv, by rw [get_put]; simp,
      st.after hon i step g mv ct.symm⟩
  · exact .inl ⟨q, cs.trans st.commitment⟩

/-- **The ledger takes every step of the component**, in the slot that is the component's time after it: its leg is
computed, and the account stands for the component after it. The ledger refuses none for what the account holds. -/
theorem step_is_taken {v : VkAccount} (key : KeyOf be v.vk c com asked) (hon : Honors c inv) {s t : S} {x : Act H Asset}
    (i : inv s) {k : Key} (st : Stands cfg k credit c com v s) (step : c.step s x t) {tx : Digest}
    (sig : ∀ who, x.who = some who → asked who tx s x t) {l : Ledger} (at_ : get k l = some (.vk v)) :
    legCfg cfg be tx (c.now t) l (key.legOf s x t tx k v.nonce) =
        some (put k (.vk (v.after (key.legOf s x t tx k v.nonce))) l) ∧ inv t ∧
      Stands cfg k credit c com (v.after (key.legOf s x t tx k v.nonce)) t ∧
      ∀ a, DeltaVec.net (key.legOf s x t tx k v.nonce).deltas a = (x.put a : Int) - x.out a := by
  obtain ⟨mv, ok⟩ := key.proves s x t tx k v.nonce step sig
  have hg : key.legOf s x t tx k v.nonce =
      ⟨k, com t, (key.prove s x t tx k v.nonce).1, (key.prove s x t tx k v.nonce).2, 0⟩ := rfl
  rw [hg]
  generalize key.prove s x t tx k v.nonce = dp at mv ok ⊢
  obtain ⟨ds, proof⟩ := dp
  dsimp only at mv ok ⊢
  have stands : Stands cfg k credit c com (v.after (⟨k, com t, ds, proof, 0⟩ : Leg P)) t :=
    st.after hon i step ⟨k, com t, ds, proof, 0⟩ mv rfl
  refine ⟨?_, hon.keeps i step, stands, mv⟩
  have ok' : be.leg v.vk (v.states tx (c.now t) (⟨k, com t, ds, proof, 0⟩ : Leg P)) proof = true := by
    show be.leg v.vk ⟨tx, k, v.nonce + 0, c.now t, v.commitment, com t, ds⟩ proof = true
    rw [st.commitment]; exact ok
  have sol : portSolvent cfg k (v.after (⟨k, com t, ds, proof, 0⟩ : Leg P)).port = true :=
    portSolvent_of stands.tidy fun a na => Int.le_trans (Int.natCast_nonneg _) (stands.port a na)
  unfold legCfg
  rw [at_]
  simp only [ok', sol, inKey_zero, Bool.and_self, ite_true]

/-- The leg by which anybody brings the component's time to `slot`. -/
def tickLeg {vk : Digest} (key : KeyOf be vk c com asked) (ch : ConstructiveHonors c inv) {s : S} (i : inv s) (slot : Nat)
    (later : c.now s ≤ slot) (tx : Digest) (k : Key) (nonce : Nat) : Leg P :=
  key.legOf s (ch.tick slot i later).act (ch.tick slot i later).next tx k nonce

/-- **Anybody brings the component's time to the slot**, by a leg that moves nothing. -/
theorem tick_is_taken {v : VkAccount} (key : KeyOf be v.vk c com asked) (ch : ConstructiveHonors c inv) {s : S} (i : inv s)
    {k : Key} (st : Stands cfg k credit c com v s) (tx : Digest) {slot : Nat} (later : c.now s ≤ slot) {l : Ledger}
    (at_ : get k l = some (.vk v)) :
    legCfg cfg be tx slot l (tickLeg key ch i slot later tx k v.nonce) =
        some (put k (.vk (v.after (tickLeg key ch i slot later tx k v.nonce))) l) ∧
      inv (ch.tick slot i later).next ∧
      Stands cfg k credit c com (v.after (tickLeg key ch i slot later tx k v.nonce)) (ch.tick slot i later).next ∧
      c.now (ch.tick slot i later).next = slot ∧ (∀ h j, c.has (ch.tick slot i later).next h j = c.has s h j) ∧
      ∀ a, DeltaVec.net (tickLeg key ch i slot later tx k v.nonce).deltas a = 0 := by
  have free := (ch.tick slot i later).free
  obtain ⟨taken, it, stands, mv⟩ :=
    step_is_taken key ch.toHonors i st (ch.tick slot i later).step (tx := tx)
      (fun who w => by rw [free.1] at w; cases w) at_
  rw [(ch.tick slot i later).nowEq] at taken
  exact ⟨taken, it, stands, (ch.tick slot i later).nowEq, (ch.tick slot i later).hasEq,
    fun a => (mv a).trans (by rw [free.2.2.1 a, free.2.2.2 a]; rfl)⟩

/-- The leg by which `who` gives up `n` of `j` that can be given up. -/
def claimLeg {vk : Digest} (key : KeyOf be vk c com asked) (ch : ConstructiveHonors c inv) {s : S} (i : inv s) (who : H)
    (j : K) {p : Asset → Nat} (n : Nat) (can : (c.terms j).exit (c.view j s) = some p) (pos : 0 < n)
    (has : n ≤ c.has s who j) (tx : Digest) (k : Key) (nonce : Nat) : Leg P :=
  key.legOf s (ch.collect who j n i can pos has).act (ch.collect who j n i can pos has).next tx k nonce

/-- **A holder's claim that can be given up is taken by the ledger**, in a transaction in which the holder asked for it:
its leg pays out of the account exactly what the terms say and takes in what they ask, whatever legs anybody sent before,
and no other holder's claims and no other kind change. -/
theorem claim_is_taken {v : VkAccount} (key : KeyOf be v.vk c com asked) (ch : ConstructiveHonors c inv) {s : S} (i : inv s)
    {k : Key} (st : Stands cfg k credit c com v s) (who : H) (j : K) {p : Asset → Nat} (n : Nat)
    (can : (c.terms j).exit (c.view j s) = some p) (pos : 0 < n) (has : n ≤ c.has s who j) {tx : Digest}
    (sig : asked who tx s (ch.collect who j n i can pos has).act (ch.collect who j n i can pos has).next)
    {l : Ledger} (at_ : get k l = some (.vk v)) :
    legCfg cfg be tx (c.now s) l (claimLeg key ch i who j n can pos has tx k v.nonce) =
        some (put k (.vk (v.after (claimLeg key ch i who j n can pos has tx k v.nonce))) l) ∧
      inv (ch.collect who j n i can pos has).next ∧
      Stands cfg k credit c com (v.after (claimLeg key ch i who j n can pos has tx k v.nonce))
        (ch.collect who j n i can pos has).next ∧
      c.has (ch.collect who j n i can pos has).next who j + n = c.has s who j ∧
      (∀ h' j', h' ≠ who ∨ j' ≠ j → c.has (ch.collect who j n i can pos has).next h' j' = c.has s h' j') ∧
      ∀ a, DeltaVec.net (claimLeg key ch i who j n can pos has tx k v.nonce).deltas a =
        ((n * c.unitPut s j a : Nat) : Int) - (n * p a : Nat) := by
  obtain ⟨taken, it, stands, mv⟩ :=
    step_is_taken key ch.toHonors i st (ch.collect who j n i can pos has).step (tx := tx)
      (fun who' w' => by
        rw [(ch.collect who j n i can pos has).whoEq] at w'
        cases w'
        exact sig) at_
  rw [(ch.collect who j n i can pos has).nowEq] at taken
  exact ⟨taken, it, stands, (ch.collect who j n i can pos has).hasSelf, (ch.collect who j n i can pos has).hasOther,
    fun a => (mv a).trans (by
      rw [(ch.collect who j n i can pos has).outEq a, (ch.collect who j n i can pos has).putEq a])⟩

/-! ## The action that a leg is in -/

/-- What the other parts of an action add to the ledger and take out of it: its writes, its other legs, its exits and its
fee. -/
def rest (e : Exec P) (written : Balances) (pre post : List (Leg P)) : Balances :=
  written ++ (pre ++ post).flatMap (fun g => ofDeltas g.deltas) ++ amounts e.exits ++ [(native, (e.fee : Int))]

/-- **What a leg moves, the rest of its action moves the other way.** What a component pays out goes to the writes, the
other legs, the exits and the fee of the action that its leg is in, and to nothing else; what it takes in came from them. -/
theorem leg_is_met {e : Exec P} {written : Balances} (bal : balanced (flow e written) = true) {pre post : List (Leg P)}
    {g : Leg P} (at_ : e.legs = pre ++ g :: post) (a : Asset) :
    net (rest e written pre post) a + DeltaVec.net g.deltas a = 0 := by
  have b := balanced_net bal a
  unfold flow at b
  rw [at_] at b
  simp only [rest, List.flatMap_append, List.flatMap_cons, net_append] at b ⊢
  rw [net_ofDeltas] at b
  omega

/-- Writes and other legs together lose at least what this leg takes in. -/
theorem other_accounts_cover {e : Exec P} {written : Balances} (bal : balanced (flow e written) = true)
    {pre post : List (Leg P)} {g : Leg P} (at_ : e.legs = pre ++ g :: post) (a : Asset) :
    net written a + net ((pre ++ post).flatMap fun g => ofDeltas g.deltas) a + DeltaVec.net g.deltas a ≤ 0 := by
  have m := leg_is_met bal at_ a
  have x := net_amounts_nonneg a e.exits
  simp only [rest, net_append] at m
  have f : 0 ≤ net [(native, (e.fee : Int))] a := by
    simp only [net]
    split <;> omega
  omega

/-- The last leg touching an account leaves its port solvent. Earlier legs may touch it too. -/
private theorem touched_solvent {tx : Digest} {slot : Nat} {k : Key} :
    ∀ (gs : List (Leg P)) {l l' : Ledger}, legAllCfg cfg be tx slot l gs = some l' →
      k ∈ gs.map (·.key) → ∃ v, get k l' = some (.vk v) ∧ portSolvent cfg k v.port = true
  | [], _, _, _, mem => by cases mem
  | g :: gs, l, l', ok, mem => by
    simp only [legAllCfg] at ok
    split at ok
    · cases ok
    rename_i l₁ leg
    by_cases later : k ∈ gs.map (·.key)
    · exact touched_solvent gs ok later
    · have eq := (List.mem_cons.mp mem).resolve_right later
      subst k
      obtain ⟨v, _, _, sol, rfl⟩ := legCfg_some leg
      exact ⟨v.after g, by rw [legAllCfg_other gs ok later, get_put, ite_eq_left rfl], sol⟩

/-- **Every non-issuer held enough for its part of the payment.** Writes and
other legs cover the receipt together. Every participating leg account consented,
and the net debit across its legs fits its original balance for assets it cannot issue. -/
theorem handed_in_was_held {σ σ' : L2State} {e : Exec P} (ok : apply cfg be σ (.exec e) = some σ')
    {pre post : List (Leg P)} {g : Leg P} (at_ : e.legs = pre ++ g :: post) (a : Asset) :
    ∃ l written, writeAll cfg σ.accounts e.writes = some (l, written) ∧
      net written a + net ((pre ++ post).flatMap fun x => ofDeltas x.deltas) a + DeltaVec.net g.deltas a ≤ 0 ∧
      ∀ payer ∈ e.legs, ∃ v w : VkAccount,
        get payer.key σ.accounts = some (.vk v) ∧ get payer.key σ'.accounts = some (.vk w) ∧
        Updated be e.tx σ.slot payer.key v w ∧ Consents be σ e.tx e payer.key ∧
        net w.port a = net v.port a + net (legFlow payer.key e.legs) a ∧
        (isHomeSubAsset cfg payer.key a = false →
          0 ≤ net w.port a ∧ -net (legFlow payer.key e.legs) a ≤ net v.port a) := by
  obtain ⟨_, _, l, written, l', ew, el, bal, _, rfl⟩ := clear_some (exec_clears ok).2
  refine ⟨l, written, ew, other_accounts_cover bal at_ a, fun payer paid => ?_⟩
  obtain ⟨v, u, old, vk, auth⟩ := legAllCfg_each _ el payer paid
  have original := writeAll_isVk _ ew v old
  obtain ⟨w, final, changes⟩ := legAllCfg_vk _ el old
  obtain ⟨w', final', sol⟩ := touched_solvent _ el (List.mem_map_of_mem (f := Leg.key) paid)
  have eq : w' = w := Account.vk.inj (Option.some.inj (final'.symm.trans final))
  subst w'
  have moved := legAllCfg_port _ el old final a
  refine ⟨v, w, original, final, changes, .inr ⟨v, u, payer, original, vk, paid, rfl, auth⟩, moved, fun foreign => ?_⟩
  have after := net_nonneg_of_portSolvent foreign sol
  exact ⟨after, by omega⟩

private theorem legFlow_le (source : Key) (a : Asset) :
    ∀ (gs : List (Leg P)), (∀ g ∈ gs, g.key ≠ source → 0 ≤ DeltaVec.net g.deltas a) →
      net (legFlow source gs) a ≤ net (gs.flatMap fun g => ofDeltas g.deltas) a
  | [], _ => Int.le_refl _
  | g :: gs, h => by
    have ih := legFlow_le source a gs (fun x hx => h x (List.mem_cons_of_mem _ hx))
    unfold legFlow at ih ⊢
    simp only [List.filter_cons, beq_iff_eq]
    split
    · rw [List.flatMap_cons, List.flatMap_cons, net_append, net_append]
      omega
    · rename_i ne
      have := h g List.mem_cons_self ne
      rw [List.flatMap_cons, net_append, net_ofDeltas]
      omega

/-- **A receipt from one non-issuer debits an account that already held enough.**
The named payer may have several legs. No write or other account contributes a net
debit. The execution supplies the old and new accounts and the authorization of
each update under the payer's own key. An issuer can instead create its own debt. -/
theorem sole_payer_covers_receipt {σ σ' : L2State} {e : Exec P}
    (ok : apply cfg be σ (.exec e) = some σ') {pre post : List (Leg P)} {g payer : Leg P}
    (at_ : e.legs = pre ++ g :: post) (a : Asset) (takes : 0 < DeltaVec.net g.deltas a)
    (paid : payer ∈ e.legs) (apart : g.key ≠ payer.key) (foreign : isHomeSubAsset cfg payer.key a = false)
    (writes : ∀ l written, writeAll cfg σ.accounts e.writes = some (l, written) → 0 ≤ net written a)
    (others : ∀ x ∈ pre ++ post, x.key ≠ payer.key → 0 ≤ DeltaVec.net x.deltas a) :
    ∃ v w : VkAccount, get payer.key σ.accounts = some (.vk v) ∧ get payer.key σ'.accounts = some (.vk w) ∧
      Updated be e.tx σ.slot payer.key v w ∧ Consents be σ e.tx e payer.key ∧
      net w.port a = net v.port a + net (legFlow payer.key e.legs) a ∧
      0 ≤ net w.port a ∧ net w.port a < net v.port a ∧
      net w.port a + DeltaVec.net g.deltas a ≤ net v.port a ∧ DeltaVec.net g.deltas a ≤ net v.port a := by
  obtain ⟨l, written, ew, cover, each⟩ := handed_in_was_held ok at_ a
  obtain ⟨v, w, original, final, changes, consent, moved, enough⟩ := each payer paid
  have after := (enough foreign).1
  have le := legFlow_le payer.key a (pre ++ post) others
  have same : legFlow payer.key e.legs = legFlow payer.key (pre ++ post) := by
    simp only [at_, legFlow, List.filter_append, List.filter_cons, beq_iff_eq, ite_eq_right apart]
  rw [← same] at le
  have := writes l written ew
  exact ⟨v, w, original, final, changes, consent, moved, after, by omega, by omega, by omega⟩

/-- The action of a claim: the component's leg and the holder's own. It writes no account, sends nothing to L1 and pays
no fee. -/
def claimExec (tx : Digest) (ev : Evidence P) (g gh : Leg P) : Exec P :=
  { tx := tx, writes := [], evidence := ev, legs := [g, gh], exits := [], fee := 0 }

/-- The same balanced pair of legs clears with 300 lamports in the pool and
fails when the pool held only 29 before the requested debit of 30. -/
#tooth tooth_balanced_overdraft_refused :
    let g : Leg Unit := ⟨SolanaSquared.Example.cell, 95#400, [⟨native, 30#64⟩], (), 0⟩
    let gh : Leg Unit := ⟨SolanaSquared.Example.pool, 1#400, [⟨native, -30#64⟩], (), 0⟩
    let e := claimExec 3#400 (.builtin ()) g gh
    let start := SolanaSquared.Example.start
    let reduced := Account.vk ⟨SolanaSquared.Example.keyAny, none, 0#400, [(native, 29)], 0⟩
    let poor := { start with accounts := put gh.key reduced start.accounts }
    balanced (flow e []) = true ∧
      (apply SolanaSquared.Example.cfg SolanaSquared.Example.be start (.exec e)).isSome = true ∧
      (apply SolanaSquared.Example.cfg SolanaSquared.Example.be poor (.exec e)).isSome = false := by
  kernel_decide

/-- The trusted holder directory binds both the address and the verifier. The
proof at that verifier covers this transaction, account, nonce, slot and deltas. -/
structure AuthorizedDestination (be : Backend P) (accounts : H → Key × Digest) (who : H)
    (tx : Digest) (slot : Nat) (v : VkAccount) (g : Leg P) : Prop where
  bound : accounts who = (g.key, v.vk)
  approved : be.leg (accounts who).2 (v.states tx slot g) g.proof = true
  current : inKey v.nonce g.skip = true

/-- The named destination has a veto over every first use of the transaction.
For an upgrade, compare the digest of that particular handover. -/
def RequiresConsent (cfg : Config) (be : Backend P) (tx : Digest) (recipient : Key) : Prop :=
  ∀ (σ σ' : L2State) (act : Action P),
    (∀ k v vk skip auth p, act = .upgrade k vk skip auth p →
      get k σ.accounts = some (.vk v) → tx ≠ cfg.handoverTx k (v.nonce + skip) vk) →
    apply cfg be σ act = some σ' → tx ∈ σ'.done → tx ∉ σ.done →
    ∃ e, act = .exec e ∧ e.tx = tx ∧ recipient ∈ e.touches ∧ Consents be σ tx e recipient

theorem named_requires_consent {tx : Digest} {ks : List Key} {recipient : Key}
    (names : cfg.names tx = some ks) (named : recipient ∈ ks) : RequiresConsent cfg be tx recipient := by
  intro σ σ' act separate ok now before
  obtain ⟨e, action, id, touched, consent, _⟩ := no_foreign_tx_squatting names named separate ok now before
  exact ⟨e, action, id, touched, consent⟩

/-- The redirected leg has the same proof, verifier, opening and deltas. Alone
the ledger clearing rules accept it, but the transaction names the original cell. -/
#tooth tooth_destination_cannot_change :
    let cfg := SolanaSquared.Example.cfg
    let be := SolanaSquared.Example.be
    let start := SolanaSquared.Example.start
    let other := Account.vk ⟨SolanaSquared.Example.keyUnrolled, some SolanaSquared.Example.floor5, 100#400, [], 0⟩
    let σ := { start with accounts := put 5#400 other start.accounts }
    let g : Leg Unit := ⟨SolanaSquared.Example.pool, 1#400, [⟨native, -30#64⟩], (), 0⟩
    let gh : Leg Unit := ⟨SolanaSquared.Example.cell, 95#400, [⟨native, 30#64⟩], (), 0⟩
    let good := claimExec 3#400 (.builtin ()) g gh
    let bad := claimExec 3#400 (.builtin ()) g { gh with key := 5#400 }
    cfg.names good.tx = some [gh.key, g.key] ∧ (apply cfg be σ (.exec good)).isSome = true ∧
      (clear cfg be σ bad).isSome = true ∧ bad.does cfg = false ∧ (apply cfg be σ (.exec bad)).isSome = false := by
  kernel_decide

/-- **A claim is delivered in full to its holder's account.** The holder `who` has an account `vh` under its own key at
`gh.key`, and a leg `gh` of it that takes what the claim pays and gives what the claim asks, which the ledger takes after
the component's (`holder`: the holder's own proof, and that it has what it hands in). Then the kernel accepts the action
of the two legs alone, in which nothing is written, nothing leaves to L1 and no fee is paid; the fees and the vault are
as they were; the component's account stands for the component after the claim; the holder's account has, of every
asset, what it had and what the terms pay for `n` units, less what they ask; and every other account of the ledger is as
it was. -/
theorem claim_is_delivered {v vh : VkAccount} (key : KeyOf be v.vk c com asked) (ch : ConstructiveHonors c inv) {s : S}
    (i : inv s) {k : Key} (who : H) (j : K) {p : Asset → Nat} (n : Nat) (can : (c.terms j).exit (c.view j s) = some p)
    (pos : 0 < n) (has : n ≤ c.has s who j) {tx : Digest}
    (sig : asked who tx s (ch.collect who j n i can pos has).act (ch.collect who j n i can pos has).next)
    {σ : L2State} (st : Stands cfg k credit c com v s) (at_ : get k σ.accounts = some (.vk v)) (now : c.now s = σ.slot)
    (ev : Evidence P) (gh : Leg P) (apart : gh.key ≠ k) (hat : get gh.key σ.accounts = some (.vk vh))
    (accounts : H → Key × Digest) (dest : accounts who = (gh.key, vh.vk))
    {ks : List Key} (names : cfg.names tx = some ks) (named : gh.key ∈ ks)
    (mirror : ∀ a, DeltaVec.net gh.deltas a = ((n * p a : Nat) : Int) - (n * c.unitPut s j a : Nat)) {l' : Ledger}
    (holder : legCfg cfg be tx σ.slot
      (put k (.vk (v.after (claimLeg key ch i who j n can pos has tx k v.nonce))) σ.accounts) gh = some l')
    (does : (claimExec tx ev (claimLeg key ch i who j n can pos has tx k v.nonce) gh).does cfg = true)
    (fresh : σ.done.contains tx = false) (backed : solvent σ.vault = true) :
    ∃ σ', apply cfg be σ (.exec (claimExec tx ev (claimLeg key ch i who j n can pos has tx k v.nonce) gh)) = some σ' ∧
      σ'.fees = σ.fees ∧ σ'.vault = σ.vault ∧
      get k σ'.accounts = some (.vk (v.after (claimLeg key ch i who j n can pos has tx k v.nonce))) ∧
      Stands cfg k credit c com (v.after (claimLeg key ch i who j n can pos has tx k v.nonce))
        (ch.collect who j n i can pos has).next ∧
      AuthorizedDestination be accounts who tx σ.slot vh gh ∧ get gh.key σ'.accounts = some (.vk (vh.after gh)) ∧
      RequiresConsent cfg be tx gh.key ∧
      Consents be σ tx (claimExec tx ev (claimLeg key ch i who j n can pos has tx k v.nonce) gh) gh.key ∧
      (∀ a, net (vh.after gh).port a = net vh.port a + ((n * p a : Nat) : Int) - (n * c.unitPut s j a : Nat)) ∧
      ∀ k', k' ≠ k → k' ≠ gh.key → get k' σ'.accounts = get k' σ.accounts := by
  obtain ⟨taken, _, stands, _, _, mv⟩ := claim_is_taken key ch i st who j n can pos has sig at_
  rw [now] at taken
  generalize claimLeg key ch i who j n can pos has tx k v.nonce = g at taken stands mv holder does ⊢
  obtain ⟨w, gw, approved, _, rfl⟩ := legCfg_some holder
  have current := legCfg_inKey holder gw
  rw [get_put, ite_eq_right (Ne.symm apart), hat] at gw
  obtain rfl := Account.vk.inj (Option.some.inj gw)
  have legs : legAllCfg cfg be tx σ.slot σ.accounts [g, gh] =
      some (put gh.key (.vk (vh.after gh)) (put k (.vk (v.after g)) σ.accounts)) := by
    simp only [legAllCfg, taken, holder]
  have even : ∀ a, net (flow (claimExec tx ev g gh) (wrote σ.accounts (claimExec tx ev g gh).writes)) a = 0 := fun a => by
    show net (([] ++ ([g, gh].flatMap fun g => ofDeltas g.deltas)) ++ amounts [] ++ [(native, ((0 : Nat) : Int))]) a = 0
    have m := mv a
    have m' := mirror a
    simp only [List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, net_append, net_ofDeltas, amounts,
      List.map_nil, net]
    split <;> omega
  have accepted := exec_accepts_cfg (s := σ) does fresh (.inl rfl) (by show ([] : List Key).Nodup; exact List.nodup_nil)
    (fun w hw => absurd (show w ∈ ([] : List (Key × Account)) from hw) List.not_mem_nil) legs even backed (.inl rfl)
  have required : RequiresConsent cfg be tx gh.key := named_requires_consent names named
  have unused : tx ∉ σ.done := fun h => Bool.false_ne_true (fresh.symm.trans (List.contains_iff_mem.2 h))
  obtain ⟨_, eq, _, _, agreed⟩ := required σ _ (.exec (claimExec tx ev g gh))
    (fun _ _ _ _ _ _ impossible => nomatch impossible) accepted List.mem_cons_self unused
  cases eq
  refine ⟨_, accepted, rfl, rfl, ?_, stands, ⟨dest, by rw [dest]; exact approved, current⟩, ?_, required, agreed,
    fun a => ?_, fun k' nk nh => ?_⟩
  · show get k (put gh.key (.vk (vh.after gh)) (put k (.vk (v.after g)) σ.accounts)) = _
    rw [get_put, ite_eq_right apart, get_put, ite_eq_left rfl]
  · show get gh.key (put gh.key (.vk (vh.after gh)) (put k (.vk (v.after g)) σ.accounts)) = _
    rw [get_put, ite_eq_left rfl]
  · show net (adjust vh.port (ofDeltas gh.deltas)) a = _
    rw [net_adjust, net_ofDeltas, mirror a]; omega
  · show get k' (put gh.key (.vk (vh.after gh)) (put k (.vk (v.after g)) σ.accounts)) = _
    rw [get_put, ite_eq_right (Ne.symm nh), get_put, ite_eq_right (Ne.symm nk)]

/-! ## A change of key -/

/-- **The floor is the component's**: every key that the floor admits is a key of the component. -/
structure FloorOf (be : Backend P) (f : Digest) (c : Component S Asset K H) (com : S → Digest)
    (asked : H → Digest → S → Act H Asset → S → Prop) where
  key : ∀ (vk : Digest) (p : P), be.floor f vk p = true → KeyOf be vk c com asked

/-- **A change of key leaves the component where it was.** The account at `k` has the floor `f` and stands for the
component in `s`. After its key is changed it is an account with that floor, under the new key, which the floor admitted,
and it stands for the component in `s`: its commitment and its port are as they were. -/
theorem upgrade_keeps_component {σ σ' : L2State} {k : Key} {vk : Digest} {skip : Nat} {auth p : P}
    (h : apply cfg be σ (.upgrade k vk skip auth p) = some σ') {v : VkAccount} (at_ : get k σ.accounts = some (.vk v))
    {f : Digest} (floor : v.floor = some f) {s : S} (st : Stands cfg k credit c com v s) :
    ∃ w, get k σ'.accounts = some (.vk w) ∧ w.vk = vk ∧ w.floor = some f ∧ be.floor f vk p = true ∧
      Stands cfg k credit c com w s := by
  obtain ⟨v', gv, adm, rfl⟩ := upgrade_some h
  obtain rfl := Account.vk.inj (Option.some.inj (gv.symm.trans at_))
  rw [floor] at adm
  exact ⟨{ v' with vk, nonce := firstOfNext (v'.nonce + skip) }, by rw [get_put]; simp, rfl, floor, adm,
    ⟨st.commitment, st.tidy, st.port, st.issued⟩⟩

/-- **A holder is paid under the new key as under the old.** The new key accepts the claim.
The upgrade preserves the holder's old account, so its own approved solvent leg
still delivers the matching credit in a fresh, correctly named transaction. -/
theorem upgrade_keeps_claims {σ σ' : L2State} {k : Key} {vk : Digest} {skip : Nat} {auth p : P}
    (h : apply cfg be σ (.upgrade k vk skip auth p) = some σ') {v : VkAccount} (at_ : get k σ.accounts = some (.vk v))
    {f : Digest} (floor : v.floor = some f) (fl : FloorOf be f c com asked) (ch : ConstructiveHonors c inv) {s : S}
    (i : inv s) (st : Stands cfg k credit c com v s) (who : H) (j : K) {q : Asset → Nat} (n : Nat)
    (can : (c.terms j).exit (c.view j s) = some q) (pos : 0 < n) (has : n ≤ c.has s who j) :
    ∃ (w : VkAccount) (key' : KeyOf be w.vk c com asked), get k σ'.accounts = some (.vk w) ∧ w.floor = some f ∧
      ∀ tx, asked who tx s (ch.collect who j n i can pos has).act (ch.collect who j n i can pos has).next →
        legCfg cfg be tx (c.now s) σ'.accounts (claimLeg key' ch i who j n can pos has tx k w.nonce) =
          some (put k (.vk (w.after (claimLeg key' ch i who j n can pos has tx k w.nonce))) σ'.accounts) ∧
        ∀ (accounts : H → Key × Digest) (ev : Evidence P) (gh : Leg P) (vh : VkAccount) (ks : List Key),
          let g := claimLeg key' ch i who j n can pos has tx k w.nonce
          accounts who = (gh.key, vh.vk) → gh.key ≠ k → get gh.key σ.accounts = some (.vk vh) →
          cfg.names tx = some ks → gh.key ∈ ks →
          c.now s = σ.slot → (∀ a, DeltaVec.net gh.deltas a = ((n * q a : Nat) : Int) - (n * c.unitPut s j a : Nat)) →
          be.leg vh.vk (vh.states tx σ.slot gh) gh.proof = true →
          portSolvent cfg gh.key (vh.after gh).port = true → inKey vh.nonce gh.skip = true →
          (claimExec tx ev g gh).does cfg = true → σ'.done.contains tx = false → solvent σ.vault = true →
          ∃ σ'', apply cfg be σ' (.exec (claimExec tx ev g gh)) = some σ'' ∧
            AuthorizedDestination be accounts who tx σ.slot vh gh ∧ get gh.key σ''.accounts = some (.vk (vh.after gh)) ∧
            RequiresConsent cfg be tx gh.key ∧ Consents be σ' tx (claimExec tx ev g gh) gh.key ∧
            (∀ a, net (vh.after gh).port a = net vh.port a + ((n * q a : Nat) : Int) - (n * c.unitPut s j a : Nat)) ∧
            get k σ''.accounts = some (.vk (w.after g)) ∧
            Stands cfg k credit c com (w.after g) (ch.collect who j n i can pos has).next := by
  obtain ⟨w, gw, rfl, wf, adm, st'⟩ := upgrade_keeps_component h at_ floor st
  let key' := fl.key w.vk p adm
  refine ⟨w, key', gw, wf, fun tx sig => ⟨(claim_is_taken key' ch i st' who j n can pos has sig gw).1, ?_⟩⟩
  intro accounts ev gh vh ks g dest apart hat names named now mirror approved funds current does fresh backed
  obtain ⟨_, _, _, change⟩ := upgrade_some h
  have hat' : get gh.key σ'.accounts = some (.vk vh) := by
    simp only [change, get_put, ite_eq_right (Ne.symm apart), hat]
  have sameSlot : σ'.slot = σ.slot := by rw [change]
  have sameVault : σ'.vault = σ.vault := by rw [change]
  have holder : legCfg cfg be tx σ'.slot (put k (.vk (w.after g)) σ'.accounts) gh =
      some (put gh.key (.vk (vh.after gh)) (put k (.vk (w.after g)) σ'.accounts)) := by
    unfold legCfg
    rw [get_put, ite_eq_right (Ne.symm apart), hat', sameSlot]
    simp only [approved, funds, current, Bool.and_self, ite_true]
  obtain ⟨σ'', done, _, _, account, stands, verified, paid, required, agreed, amount, _⟩ :=
    claim_is_delivered key' ch i who j n can pos has sig st' gw (now.trans sameSlot.symm) ev gh apart hat' accounts dest
      names named mirror holder does fresh (sameVault.symm ▸ backed)
  rw [sameSlot] at verified
  exact ⟨σ'', done, verified, paid, required, agreed, amount, account, stands⟩

/-! ## A key, a floor and an account that there are -/

namespace Example

/-- A clock: its state is its time, nobody has a claim on it, and it holds nothing. Anybody lets time pass. -/
def clock : Component Nat Asset Empty Empty where
  terms k := nomatch k
  view k _ := nomatch k
  has _ h _ := nomatch h
  held _ _ := 0
  now s := s
  step s x t := x.Free ∧ s ≤ t

/-- The commitment of a time. -/
def clockCom (s : Nat) : Digest := BitVec.ofNat 400 s

/-- A backend whose proof of a leg is nothing: it accepts a leg that moves nothing, from a time to a slot no earlier, with
the commitment of that slot after it. Every key is admitted by every floor. -/
def backend : Backend Unit where
  builtin _ _ := false
  bytecode _ _ := false
  leg _ st _ := decide (st.before.toNat ≤ st.slot) && (st.after == clockCom st.slot) && st.deltas.isEmpty
  handover _ _ _ _ _ _ := false
  floor _ _ _ := true

theorem clockCom_toNat (d : Digest) : clockCom d.toNat = d :=
  BitVec.eq_of_toNat_eq (by rw [clockCom, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt d.isLt)

/-- **Every key is the clock's under this backend.** -/
def keyOf (vk : Digest) : KeyOf backend vk clock clockCom (fun _ _ _ _ _ => True) where
  read st _ := (st.before.toNat, ⟨none, none, fun _ => 0, fun _ => 0, fun _ _ => 0⟩, st.slot)
  says := fun st _ ok => by
    simp only [backend, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.isEmpty_iff] at ok
    obtain ⟨⟨le, after⟩, none⟩ := ok
    refine ⟨clockCom_toNat st.before, after.symm, ⟨⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩, le⟩, rfl, (fun h => nomatch h),
      fun a => ?_⟩
    rw [none]
    exact (net_ofDeltas [] a).symm
  prove _ _ _ _ _ _ := ([], ())
  proves := fun s x t _ _ _ step _ => by
    refine ⟨fun a => ?_, ?_⟩
    · rw [step.1.2.2.1 a, step.1.2.2.2 a]
      exact (net_ofDeltas [] a).symm
    · have le : (clockCom s).toNat ≤ t := by
        rw [clockCom, BitVec.toNat_ofNat]
        exact Nat.le_trans (Nat.mod_le _ _) step.2
      simp only [backend, clock, decide_eq_true le, beq_self_eq_true, List.isEmpty_nil, Bool.and_self]

/-- **Every floor is the clock's under this backend.** -/
def floorOf (f : Digest) : FloorOf backend f clock clockCom (fun _ _ _ _ _ => True) where
  key vk _ _ := keyOf vk

/-- **An account with nothing in it stands for the clock at any time**, whatever it issues. -/
theorem stands (cfg : Config) (k : Key) (vk : Digest) (floor : Option Digest) (s nonce : Nat) :
    Stands cfg k (fun _ => 0) clock clockCom ⟨vk, floor, clockCom s, [], nonce⟩ s :=
  ⟨rfl, List.nodup_nil, fun _ _ => Int.le_refl 0, fun _ _ => rfl⟩

end Example

#assert_std_axioms net_absent net_of_mem keys_bump tidy_bump tidy_adjust touched_solvent legFlow_le Example.clockCom_toNat
#assert_std_axioms portSolvent_of Stands.after leg_stands step_is_taken tick_is_taken claim_is_taken leg_is_met
  other_accounts_cover handed_in_was_held sole_payer_covers_receipt tooth_balanced_overdraft_refused
  named_requires_consent tooth_destination_cannot_change claim_is_delivered
  upgrade_keeps_component upgrade_keeps_claims Example.keyOf Example.floorOf
  Example.stands

end PanZk.Zkvm.Rights.Ledger
