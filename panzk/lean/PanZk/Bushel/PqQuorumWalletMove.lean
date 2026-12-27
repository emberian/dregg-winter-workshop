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

/-! ## The key that the account goes under -/
open PanZk.Bushel.GuardedWallet (Checks moving makes spend_needs_quorum)
open PanZk.Bushel.PqSmartWallet (quorum)
open Book (Native Dg Word legOf legSt ChainIn chain nar wide nar_wide)

/-- The key names a sound wallet book. The backend binds each accepted statement to a
finished check under this key, for the ledger's own encoding in this instance. -/
structure WalletKey {M : Type} (H : Book.Comp) (Q : Book.Asked) (C : Checks) (N : Native M)
    (inst : Dg) (be : Backend P) (X : Digest) : Prop where
  encoded : X = wide (nar X)
  sound : BookSound H Q C N (nar X)
  checked : ∀ st p, be.leg X st p = true →
    ∃ (tx key com : Dg) (d0 a d1 : Word) (before : Dg) (nonce slot : Word),
      st = legSt tx key com d0 a d1 before nonce slot ∧
      ChainIn H Q Dg.zero (legOf tx key com d0 a d1 before (nar X) inst nonce slot) ∧
      N.proves (nar X) (chain H (legOf tx key com d0 a d1 before (nar X) inst nonce slot)) = true

variable {M : Type} {C : Checks} {N : Native M} {inst : Dg}

/-- On L1 the interpretation follows from separation from native and one-time keys,
soundness of the book and inclusion of the checked leg hashes in the query set. -/
theorem WalletKey.ofL1 {x : Dg} (book : BookSound H Q C N x)
    (nativeKeys : ∀ q, N.made q = true → x ≠ N.vk q)
    (trees : ∀ i m ps path, ¬ Book.SigOk H Q x i m ps path)
    (asked : ∀ tx key com d0 a d1 before nonce slot,
      N.proves x (chain H (legOf tx key com d0 a d1 before x inst nonce slot)) = true →
      ChainIn H Q Dg.zero (legOf tx key com d0 a d1 before x inst nonce slot)) :
    WalletKey H Q C N inst (Book.l1Backend H Q N inst) (wide x) := by
  refine ⟨by rw [nar_wide], by rw [nar_wide]; exact book, fun st p h => ?_⟩
  simp only [Book.l1Backend, decide_eq_true_eq] at h
  obtain ⟨tx, key, com, d0, a, d1, before, v, nonce, slot, ev, rfl, h⟩ := h
  obtain rfl := Book.wide_inj ev
  simp only [nar_wide]
  cases p with
  | signer => exact absurd h.2.1 (nativeKeys _ h.1)
  | program => exact absurd h.2.1 (nativeKeys _ h.1)
  | vault => exact absurd h.2.1 (nativeKeys _ h.1)
  | oneTime => obtain ⟨_, _, h⟩ := h; exact absurd h (trees _ _ _ _)
  | tx => exact False.elim h
  | address => exact False.elim h
  | proof => exact ⟨_, _, _, _, _, _, _, _, _, rfl, asked _ _ _ _ _ _ _ _ _ h, h⟩

/-- The signed digest commits to the actual leg. A payment needs a live wallet and
the current devices' quorum, and preserves the wallet state. -/
def WalletStep (H : Book.Comp) (Q : Book.Asked) (C : Checks) (inst : Dg)
    (X : Digest) (Pol : Policy) (ws : State) (st : LegStatement) : Prop :=
  ∃ (tx key com : Dg) (d0 a d1 : Word) (before : Dg) (nonce slot : Word),
    st = legSt tx key com d0 a d1 before nonce slot ∧
    let msg := signedBytes (chain H (legOf tx key com d0 a d1 before (nar X) inst nonce slot))
    ∃ t m ap, makes C Pol st.slot msg (moving st.deltas) ws m ap = some t ∧
      Stands H Q Pol t (nar st.after) ∧
      (moving st.deltas = true → m = .spend ∧ ws.frozen = false ∧
        quorum C.sv ws.keyset msg ws.keyset.k ap = true ∧ t = ws)

/-- What the transferred account enforces on any subsequent leg. -/
structure Governed (H : Book.Comp) (Q : Book.Asked) (C : Checks) (N : Native M)
    (inst : Dg) (be : Backend P) (Pol : Policy) (ws : State) (v : VkAccount) : Prop where
  key : WalletKey H Q C N inst be v.vk
  stands : Stands H Q Pol ws (nar v.commitment)
  step : ∀ st p, st.before = v.commitment → be.leg v.vk st p = true → WalletStep H Q C inst v.vk Pol ws st

theorem WalletKey.governs {v : VkAccount} {Pol : Policy} {ws : State}
    (book : WalletKey H Q C N inst be v.vk) (nb : ¬ Book.Broken H Q)
    (stands : Stands H Q Pol ws (nar v.commitment)) : Governed H Q C N inst be Pol ws v := by
  refine ⟨book, stands, fun st p from_ h => ?_⟩
  obtain ⟨tx, key, com, d0, a, d1, before, nonce, slot, rfl, asked, proven⟩ := book.checked st p h
  change wide before = v.commitment at from_
  rw [← from_, nar_wide] at stands
  obtain ⟨t, m, ap, mk, post⟩ := a_leg_is_a_step nb book.sound asked stands proven
  refine ⟨_, _, _, _, _, _, _, _, _, rfl, t, m, ap, mk, ?_, spend_needs_quorum mk⟩
  simpa only [legSt, nar_wide] using post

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
account is at the same address under the book's key `X`, stands at the wallet `Pol`, `ws`, and has the floor and the balances that it had. The old key agreed to both, both are done once, and the account's count is past every one that the old key signed for.
Every subsequent leg checked at this commitment is a step of the wallet under `X`. -/
theorem moves_in_place {s s₁ s₂ : L2State} {e : Exec P} {g : Zkvm.SolanaSquared.Leg P} (one : e.legs = [g]) {v : VkAccount} (at_ : get g.key s.accounts = some (.vk v))
    (still : ∀ a, net (ofDeltas g.deltas) a = 0) {Pol : Policy} {ws : State} {c : Book.Dg} (stands : Stands H Q Pol ws c) (com : g.commitment = Book.wide c)
    (h₁ : apply cfg be s (.exec e) = some s₁) {X : Digest} (book : WalletKey H Q C N inst be X) (nb : ¬ Book.Broken H Q)
    {skip : Nat} {auth p : P} (h₂ : apply cfg be s₁ (.upgrade g.key X skip auth p) = some s₂) :
    ∃ w, get g.key s₂.accounts = some (.vk w) ∧ w.vk = X ∧ Governed H Q C N inst be Pol ws w ∧ w.floor = v.floor ∧ (∀ a, net w.port a = net v.port a) ∧
      v.nonce + g.skip < w.nonce ∧ be.leg v.vk (v.states e.tx s.slot g) g.proof = true ∧
      (∃ n, v.nonce + g.skip < n ∧ n < w.nonce ∧ be.handover v.vk (cfg.handoverTx g.key n X) g.key n X auth = true ∧ cfg.handoverTx g.key n X ∈ s₂.done) ∧ e.tx ∈ s₂.done ∧
      ∀ a, cfg.counted a = true → supply s₂ a - supply s a = net s₂.vault a - net s.vault a := by
  obtain ⟨ok, at₁, d₁⟩ := exec_legs h₁ (by simp [one]) (by simp [one]) at_
  have c₁ := fun a k => apply_conserves h₁ a k
  have c₂ := fun a k => apply_conserves h₂ a k
  simp only [apply, at₁] at h₂
  obtain ⟨_, _, hand, _, rfl⟩ := rekey_some h₂
  have lt := lt_firstOfNext ((v.after g).nonce + skip)
  have n : (v.after g).nonce = v.nonce + g.skip + 1 := rfl
  refine ⟨{ v.after g with vk := X, nonce := firstOfNext ((v.after g).nonce + skip) }, by rw [get_put, ite_eq_left rfl], rfl, ?_, rfl, fun a => ?_, ?_, ok, ⟨_, ?_, lt, hand, List.mem_cons_self⟩, ?_, fun a => ?_⟩
  · refine WalletKey.governs book nb ?_
    show Stands H Q Pol ws (Book.nar g.commitment)
    rw [com, Book.nar_wide]; exact stands
  · show net (adjust v.port (ofDeltas g.deltas)) a = _
    rw [net_adjust, still]; omega
  · show _ < firstOfNext _
    omega
  · omega
  · exact List.mem_cons_of_mem _ (by rw [d₁]; exact List.mem_cons_self)
  · intro k; have := c₁ a k; have := c₂ a k; omega

/-- **All that a wallet holds goes over to an account under the book's key, in one transaction.** `old` is its leg and `new` is that of the new account, which moves in what `old` moves out, and `old` moves out all there is. Then the old
account has nothing, the new one has what both had, of every asset, and is the wallet it was; each key accepted its own leg, and the transaction is done once.
The receiving leg itself is a wallet step, and its post-state is governed by that wallet. -/
theorem moves_over {s s' : L2State} {e : Exec P} {old new : Zkvm.SolanaSquared.Leg P} (legs : e.legs = [old, new]) (two : old.key ≠ new.key) {v w : VkAccount}
    (at_ : get old.key s.accounts = some (.vk v)) (at' : get new.key s.accounts = some (.vk w)) (all : ∀ a, net v.port a + net (ofDeltas old.deltas) a = 0)
    (same : ∀ a, net (ofDeltas new.deltas) a = -net (ofDeltas old.deltas) a) {Pol : Policy} {ws : State} (stands : Stands H Q Pol ws (Book.nar w.commitment)) (stays : new.commitment = w.commitment)
    (book : WalletKey H Q C N inst be w.vk) (nb : ¬ Book.Broken H Q)
    (h : apply cfg be s (.exec e) = some s') :
    ∃ v' w', get old.key s'.accounts = some (.vk v') ∧ get new.key s'.accounts = some (.vk w') ∧ (∀ a, net v'.port a = 0) ∧ (∀ a, net w'.port a = net w.port a + net v.port a) ∧
      w'.vk = w.vk ∧ Governed H Q C N inst be Pol ws w' ∧ WalletStep H Q C inst w.vk Pol ws (w.states e.tx s.slot new) ∧
      be.leg v.vk (v.states e.tx s.slot old) old.proof = true ∧ be.leg w.vk (w.states e.tx s.slot new) new.proof = true ∧
      e.tx ∈ s'.done ∧ (∀ e' : Exec P, e'.tx = e.tx → apply cfg be s' (.exec e') = none) ∧
      ∀ a, cfg.counted a = true → supply s' a - supply s a = net s'.vault a - net s.vault a := by
  have nd : (e.legs.map (·.key)).Nodup := by simp [legs, two]
  obtain ⟨ok, a₁, d⟩ := exec_legs h nd (by simp [legs]) at_
  obtain ⟨ok', a₂, -⟩ := exec_legs h nd (by simp [legs]) at'
  have done_ : e.tx ∈ s'.done := by rw [d]; exact List.mem_cons_self
  refine ⟨_, _, a₁, a₂, fun a => ?_, fun a => ?_, rfl, ?_, (book.governs nb stands).step _ _ rfl ok', ok, ok', done_, fun e' q => no_replay (q ▸ done_), fun a k => apply_conserves h a k⟩
  · show net (adjust v.port (ofDeltas old.deltas)) a = 0
    rw [net_adjust]; exact all a
  · show net (adjust w.port (ofDeltas new.deltas)) a = _
    rw [net_adjust, same]; have := all a; omega
  · refine WalletKey.governs book nb ?_
    show Stands H Q Pol ws (Book.nar new.commitment)
    rw [stays]; exact stands

end Moves

/-! ## Both, run -/

section Teeth
open Example
open PanZk.Bushel.GuardedWallet (Checks)
open Book (Dg Native)

/-- What the pool's holders sign for: their own keyset, in blocks. The digests here are of a hash without security. -/
def toyHash : Book.Comp := fun x y => ⟨x.a * 3 + y.a + 1, x.b + y.b * 5, x.c + y.c, x.d + y.d⟩

def itsCommitment : Digest := Book.wide (commit toyHash alone three)

/-- The ledger examples use a permissive key. Its acceptance of an empty list of
deltas refutes the wallet interpretation even with the correct commitment. -/
#tooth tooth_permissive_key :
    ∀ {M : Type} (Q : Book.Asked) (C : Checks) (N : Native M) (inst : Dg),
      ¬ WalletKey toyHash Q C N inst Example.be keyAny := by
  intro M Q C N inst h
  let st : LegStatement := ⟨7#400, pool, 0, 0, itsCommitment, itsCommitment, []⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, eq, _⟩ := h.checked st () (by kernel_decide)
  have hd := congrArg LegStatement.deltas eq
  cases hd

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


namespace Migration
open PanZk.Bushel.PqSmartWallet (Approval quorum)
open Book (wide nar nar_wide chain ChainIn legOf legSt)
set_option exponentiation.threshold 512

/-! The two statements the fixture can check are a payment of one lamport as a fee
after rekeying and a receipt of 300 lamports by the new account. The signatures
are the device-name fixtures of `toyChecks`. Every hash query is listed below. -/

def x : Dg := dgN 11
def cm := commit toyHash alone three
def tx (incoming : Bool) := dgN (if incoming then 9 else 8)
def amount (incoming : Bool) : Book.Word := if incoming then 300#64 else -1#64
def nonce (incoming : Bool) : Book.Word := if incoming then 0#64 else 1024#64
def blocks (i : Bool) := legOf (tx i) (nar pool) cm (amount i) 0 0 cm x Dg.zero (nonce i) 9
def stated (i : Bool) := legSt (tx i) (nar pool) cm (amount i) 0 0 cm (nonce i) 9
def message (i : Bool) := signedBytes (chain toyHash (blocks i))

def inputs : List (List Dg) :=
  [formulaBlocks alone.recovery, policyBlocks toyHash alone, keysetBlocks three.keyset,
    walletBlocks toyHash alone three, blocks false, blocks true]

def pairs (a : Dg) : List Dg → List (Dg × Dg)
  | [] => []
  | b :: bs => (a, b) :: pairs (toyHash a b) bs

def queries := inputs.flatMap (pairs Dg.zero)
def asked : Book.Asked := fun a b => (a, b) ∈ queries

theorem covered {bs : List Dg} (mem : bs ∈ inputs) : ChainIn toyHash asked Dg.zero bs := by
  suffices ∀ (ys : List Dg) (a : Dg), (∀ e ∈ pairs a ys, e ∈ queries) → ChainIn toyHash asked a ys from
    this bs Dg.zero fun _ h => List.mem_flatMap.2 ⟨bs, mem, h⟩
  intro ys
  induction ys with
  | nil => exact fun _ _ => trivial
  | cons b ys ih =>
    intro a h
    exact ⟨h _ List.mem_cons_self, ih _ fun e he => h e (List.mem_cons_of_mem _ he)⟩

theorem intact : ¬ Book.Broken toyHash asked := by
  have test : (queries.all fun a => decide (toyHash a.1 a.2 ≠ Dg.zero) &&
      queries.all fun b => decide (toyHash a.1 a.2 = toyHash b.1 b.2 → a = b)) = true := by kernel_decide
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at test
  rintro (⟨a, b, c, d, hab, hcd, ne, eq⟩ | ⟨a, b, hab, eq⟩)
  · exact ne ((test (a, b) hab).2 (c, d) hcd eq)
  · exact (test (a, b) hab).1 eq

theorem stands : Stands toyHash asked alone three cm := by
  refine ⟨toys_fit.1, toys_fit.2.1, rfl, ?_, rfl⟩
  exact ⟨trivial, trivial, covered (by simp [inputs]), covered (by simp [inputs]),
    covered (by simp [inputs]), by simp [three], trivial, covered (by simp [inputs])⟩

def blank : Native Unit :=
  ⟨fun _ _ => false, fun _ => Dg.zero, fun _ => false, fun _ _ => none, fun _ _ _ _ => false,
    fun _ _ => false, fun _ => Dg.zero, wide, fun _ => none, fun _ => none, fun _ _ _ _ _ _ => false, fun _ _ => false⟩

noncomputable def seen := sight toyHash asked toyChecks blank x

def matchesLeg (s t : LegStatement) : Bool :=
  decide (s.tx = t.tx ∧ s.key = t.key ∧ s.nonce = t.nonce ∧ s.slot = t.slot ∧
    s.before = t.before ∧ s.after = t.after ∧ s.deltas = t.deltas)

theorem matchesLeg_iff (s t : LegStatement) : matchesLeg s t = true ↔ s = t := by
  cases s; cases t
  simp only [matchesLeg, decide_eq_true_eq, LegStatement.mk.injEq]

abbrev Proof := Bool × Approval

/-- The old key may hand over. Under the new key only a quorum on the exact leg suffices. -/
def backend : Backend Proof where
  builtin st _ := Example.be.builtin st ()
  bytecode st _ := Example.be.bytecode st ()
  leg vk st p := if vk = wide x then
      matchesLeg st (stated p.1) && quorum toyChecks.sv three.keyset (message p.1) three.keyset.k p.2
    else Example.be.leg vk st ()
  handover vk _ _ _ _ _ := decide (vk = keyAny)
  floor f vk _ := Example.be.floor f vk ()

theorem wallet : WalletKey toyHash asked toyChecks seen Dg.zero backend (wide x) := by
  have cert := sight_is intact toyChecks blank x
  refine ⟨by rw [nar_wide], by rw [nar_wide]; exact cert.1, fun st p h => ?_⟩
  simp only [backend, ite_true, Bool.and_eq_true, matchesLeg_iff] at h
  have queried : ChainIn toyHash asked Dg.zero (blocks p.1) :=
    covered (by cases p.1 <;> simp [inputs])
  rw [nar_wide]
  refine ⟨tx p.1, nar pool, cm, amount p.1, 0, 0, cm, nonce p.1, 9, h.1, queried, cert.2.1 _ ?_⟩
  exact ⟨tx p.1, nar pool, cm, amount p.1, 0, 0, cm, x, Dg.zero, nonce p.1, 9, queried, rfl,
    quorum_steps (C := toyChecks) (ap := p.2) stands rfl h.2⟩

def sign (i : Bool) := by_ [(0, 1), (2, 3)] (message i)
def short (i : Bool) := by_ [(0, 1)] (message i)
def oldAccount : VkAccount := ⟨keyAny, none, 0#400, [(native, 300)], 0⟩
def putCommit : Zkvm.SolanaSquared.Leg Proof := ⟨pool, wide cm, [⟨native, 0⟩], (false, []), 0⟩
def install : Exec Proof := ⟨7#400, [], .builtin (false, []), [putCommit], [], 0⟩
def rekeyTx : Action Proof := .upgrade pool (wide x) 0 (false, []) (false, [])
def prepared := (apply cfg backend start (.exec install)).get (by kernel_decide)
def upgraded := (apply cfg backend prepared rekeyTx).get (by kernel_decide)
def pay (ap : Approval) : Exec Proof :=
  ⟨wide (tx false), [], .builtin (false, []), [⟨pool, wide cm, [⟨native, -1#64⟩], (false, ap), 0⟩], [], 1⟩

/-- The ledger rekeys this account, then charges exactly one lamport to the two
signers. Removing one approval from the very same payment blocks it. -/
#tooth tooth_rekey_then_pay :
    apply cfg backend start (.exec install) = some prepared ∧
    apply cfg backend prepared rekeyTx = some upgraded ∧
    (∃ w, get pool upgraded.accounts = some (.vk w) ∧ w.vk = wide x ∧
      Governed toyHash asked toyChecks seen Dg.zero backend alone three w) ∧
    (apply cfg backend upgraded (.exec (pay (sign false)))).map (fun s => (get pool s.accounts, s.fees)) =
      some (some (.vk ⟨wide x, none, wide cm, [(native, 299)], 1025⟩), 1) ∧
    apply cfg backend upgraded (.exec (pay (short false))) = none := by
  have ready : apply cfg backend start (.exec install) = some prepared := by kernel_decide
  have moved : apply cfg backend prepared rekeyTx = some upgraded := by kernel_decide
  have still : ∀ a, net (ofDeltas putCommit.deltas) a = 0 := by
    intro a; simp [ofDeltas, putCommit, net]
  obtain ⟨w, found, key, governs, _⟩ := moves_in_place (g := putCommit) (v := oldAccount) rfl
    (by kernel_decide) still stands rfl ready wallet intact (skip := 0) (auth := (false, [])) (p := (false, [])) moved
  exact ⟨ready, moved, ⟨w, found, key, governs⟩, by kernel_decide, by kernel_decide⟩

def target : VkAccount := ⟨wide x, none, wide cm, [], 0⟩
def source : Key := 6#400
def separate : L2State := { start with accounts := [(source, .vk oldAccount), (pool, .vk target)] }
def give : Zkvm.SolanaSquared.Leg Proof := ⟨source, 0, [⟨native, -300#64⟩], (false, []), 0⟩
def takeIn (ap : Approval) : Zkvm.SolanaSquared.Leg Proof := ⟨pool, wide cm, [⟨native, 300⟩], (true, ap), 0⟩
def transferAll (ap : Approval) : Exec Proof :=
  ⟨wide (tx true), [], .builtin (false, []), [give, takeIn ap], [], 0⟩
def transferred := (apply cfg backend separate (.exec (transferAll (sign true)))).get (by kernel_decide)

/-- A two-leg migration has the same governance. The recipient must approve the
incoming leg, including its exact source transaction and 300-lamport amount. -/
#tooth tooth_transfer_to_book :
    apply cfg backend separate (.exec (transferAll (sign true))) = some transferred ∧
    (∃ v w, get source transferred.accounts = some (.vk v) ∧ get pool transferred.accounts = some (.vk w) ∧
      net v.port native = 0 ∧ net w.port native = 300 ∧ Governed toyHash asked toyChecks seen Dg.zero backend alone three w ∧
      WalletStep toyHash asked toyChecks Dg.zero target.vk alone three
        (target.states (wide (tx true)) separate.slot (takeIn (sign true)))) ∧
    apply cfg backend separate (.exec (transferAll (short true))) = none := by
  have ok : apply cfg backend separate (.exec (transferAll (sign true))) = some transferred := by kernel_decide
  have drains : ∀ a, net oldAccount.port a + net (ofDeltas give.deltas) a = 0 := by
    intro a
    by_cases e : native = a <;> simp [oldAccount, ofDeltas, give, net, e] <;> kernel_decide
  have balanced : ∀ a, net (ofDeltas (takeIn (sign true)).deltas) a = -net (ofDeltas give.deltas) a := by
    intro a
    by_cases e : native = a <;> simp [takeIn, ofDeltas, give, net, e] <;> kernel_decide
  have st : Stands toyHash asked alone three (nar target.commitment) := by
    change Stands toyHash asked alone three (nar (wide cm))
    rw [nar_wide]; exact stands
  obtain ⟨v, w, hv, hw, empty, both, _, gov, step, _⟩ := moves_over
    (old := give) (new := takeIn (sign true)) (v := oldAccount) (w := target) rfl
    (by kernel_decide) (by kernel_decide) (by kernel_decide) drains balanced st rfl wallet intact ok
  exact ⟨ok, ⟨v, w, hv, hw, empty native, (both native).trans (by kernel_decide), gov, step⟩, by kernel_decide⟩

#assert_std_axioms covered intact stands matchesLeg_iff wallet tooth_rekey_then_pay tooth_transfer_to_book
end Migration

end Teeth

#assert_std_axioms WalletKey.ofL1 WalletKey.governs tooth_permissive_key legs_apart exec_legs moves_in_place moves_over tooth_in_place tooth_over

end PanZk.Bushel.PqQuorumWallet
