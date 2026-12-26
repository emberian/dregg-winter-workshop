-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.WindOut
import PanZk.Bushel.GuardedWallet

/-!
# An account of devices leaves a frozen vault

An account under a keyset of ML-DSA devices, or under a guarded wallet, has a key whose digest is of its own label. L1 takes a finished check of a proof for an account when the account's key is the digest of the
book that the proof is of (`Native.proves`, `dsig_solana_wire::claim_run::proves`), and no book is theirs. So `every_vk_account_can_escape_frozen_vault` has a premise that such an account never meets, and
`unread_key_never_moves` says what follows: it stays.

The way out that is stated here is one book more, the same for all wallets, whose key `W` the program names itself. What it proves of a key `x` and the digest `d` of a leg is `walletSays`: a wallet that `x` is the
digest of agreed to that leg. `withWallets` is L1's sight with it: a leg of `x` is shown by a proof under `x`, as before, or by one under `W` that says so. Nothing else of the vault changes. The exit is the leg of
`Moves.leave`, so all that `WindOut` proves for any such sight holds of this one: that the vault is solvent, that an account is paid no more than it had, each leg once.

* `a_wallet_leaves_a_frozen_vault`: with such a proof, an account of either kind is paid. A guarded wallet whose devices are lost goes on with legs that move nothing, until its guardians' keyset is in force.
* `an_exit_is_agreed_to`: an exit that is shown so was agreed to by the wallet of the account's key: this vault, this account, this recipient, this amount. `a_payment_has_a_quorum`: where it pays anything, a
  quorum of the devices in force signed it. `too_few_devices_pay_nothing`: with the signatures of fewer devices than that there is no such exit.
* `the_book_opens_wallets_alone`: for a key that is no wallet's, `W` shows nothing.

**What is taken for granted** is `WalletBook`: a finished check under `W` is of a wallet that agreed. That is the soundness of the book that would check the signatures (`dsig_realcrypto::mldsa65_dovetail` proves such
claims, and its verifier is no book yet), of the proof system, and of L1's check. Whoever could make `W` another book could empty every wallet, so it is the program's and no field that somebody sets. The digest of a
key is a hash cut to 32 bytes: that another wallet has the same one is an outcome here, with that wallet in it, and no premise says that it cannot be.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Bushel.PqSmartWallet (Keyset Approval quorum quorum_sound quorum_needs_distinct_devices)
open PanZk.Bushel.GuardedWallet (Policy State Ctx accepts accepts_parts funds_need_quorum)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {M : Type}

/-! ## The book of all wallets -/

/-- What a proof of the wallets' book says: a wallet that `x` is the digest of agreed to the leg with the digest `d`. -/
def walletSays (x d : Dg) : List Dg := [x, d, ⟨21#64, 0#64, 0#64, 0#64⟩]

/-- L1's sight with the book `W`. -/
def withWallets (H : Comp) (W : Dg) (N : Native M) : Native M := { N with proves := fun x d => N.proves x d || N.proves W (chain H (walletSays x d)) }

/-- The two kinds of accounts of devices: some of which so many sign, and one with guardians, whose devices in force are in its state. -/
inductive Wallet where
  | devices (ks : Keyset)
  | guarded (P : Policy)

/-- How wallets are named and what their devices sign: the digest that a wallet's key goes by, and the bytes that are signed for a leg with this digest. The rest is the guarded wallet's (`Ctx`), where what is signed is
those bytes too. -/
structure Devices where
  name : Wallet → Dg
  signed : Dg → List UInt8
  ctx : Ctx

/-- What a guarded wallet checks a leg with, when the leg has the digest `d`. -/
def Devices.at_ (K : Devices) (d : Dg) : Ctx := { K.ctx with msg := fun _ => K.signed d }

/-- The leg without what it moves none of. The ledger's form of a leg always has a place for lamports (`deltasOf`), and a guarded wallet takes any move but a spend only where nothing is moved (`accepts`): a book
that read the zero there for a movement would refuse every step of a recovery (`a_recovery_can_be_shown`). -/
def moved (st : LegStatement) : LegStatement := { st with deltas := st.deltas.filter fun x => x.delta != 0#64 }

/-- The wallet agrees to the leg `st`, whose digest is `d`. -/
def Wallet.Agrees (K : Devices) (st : LegStatement) (d : Dg) : Wallet → Prop
  | .devices ks => ∃ ap, quorum K.ctx.sv ks (K.signed d) ks.k ap = true
  | .guarded P => ∃ s m ap, accepts (K.at_ d) P (moved st) s m ap = true

/-- **What the book `W` has to mean**: a finished check under it is of a leg to which a wallet of that name agreed, and the book hashed the leg itself. -/
def WalletBook (H : Comp) (Q : Asked) (N : Native M) (W : Dg) (K : Devices) : Prop :=
  ∀ s, N.proves W s = true → ∃ (w : Wallet) (tx key com : Dg) (d0 a d1 : Word) (before inst : Dg) (nonce slot : Word),
    let leg := legOf tx key com d0 a d1 before (K.name w) inst nonce slot
    s = chain H (walletSays (K.name w) (chain H leg)) ∧ ChainIn H Q Dg.zero (walletSays (K.name w) (chain H leg)) ∧ ChainIn H Q Dg.zero leg ∧
      w.Agrees K (legSt tx key com d0 a d1 before nonce slot) (chain H leg)

variable {N : Native M} {W vault : Dg} {K : Devices}

/-! ## Out -/

/-- **An account of devices leaves a frozen vault.** Whoever has a finished check under `W` of a leg that takes the account from the commitment it stands at, and releases `n` lamports to `to`, has them paid, and the
account goes on from where the leg left it. -/
theorem a_wallet_leaves_a_frozen_vault (nb : ¬ Broken H Q) {v : Vault} (h : Reached H Q (withWallets H W N) vault v) (f : v.frozen = true) {s : L2State} (u : Under H Q v s)
    {k : Key} {w : VkAccount} (here : (k, .vk w) ∈ s.accounts) (unshown : ∀ e ∈ v.shown, e.1 ≠ slot k) {now t n : Nat} {to com : Dg} {d0 slot' : Word}
    (when : v.settledAt ≤ t ∧ t ≤ now ∧ now ≤ t + proofAge) (at_ : slot'.toNat = s.slot + (t - v.settledAt)) (moves : d0.toInt = -(n : Int))
    (shown : N.proves W (chain H (walletSays (nar w.vk) (exitLeg H vault (nar k) (nar w.vk) to (stand v.went (slot k) (nar w.commitment)) com d0
      (w64 w.nonce + w64 (legs v.went (slot k))) slot'))) = true)
    (fits : out v.escaped (slot k) + n ≤ lam (.vk w)) :
    ∃ v', Moves H Q (withWallets H W N) vault now v [(to, n)] v' ∧ v'.frozen = true ∧ Under H Q v' s ∧ out v'.escaped (slot k) = out v.escaped (slot k) + n ∧
      stand v'.went (slot k) (nar w.commitment) = com ∧ legs v'.went (slot k) = legs v.went (slot k) + 1 :=
  every_vk_account_can_escape_frozen_vault nb h f u here unshown when at_ moves (by simp only [withWallets, shown, Bool.or_true]) fits

/-! ## Nobody else -/

/-- What the book shows of a key and a leg that L1 hashed: a wallet of that name agreed to this very leg. -/
theorem shown_is_agreed (nb : ¬ Broken H Q) (book : WalletBook H Q N W K) {x tx key com : Dg} {d0 a d1 : Word} {before inst : Dg} {nonce slot : Word}
    (hl : ChainIn H Q Dg.zero (legOf tx key com d0 a d1 before x inst nonce slot)) (hs : ChainIn H Q Dg.zero (walletSays x (chain H (legOf tx key com d0 a d1 before x inst nonce slot))))
    (h : N.proves W (chain H (walletSays x (chain H (legOf tx key com d0 a d1 before x inst nonce slot)))) = true) :
    ∃ w, K.name w = x ∧ w.Agrees K (legSt tx key com d0 a d1 before nonce slot) (chain H (legOf tx key com d0 a d1 before x inst nonce slot)) := by
  obtain ⟨w, tx', key', com', d0', a', d1', before', inst', nonce', slot', e, qs, ql, agrees⟩ := book _ h
  have e := chain_eq nb hs qs e
  simp only [walletSays, List.cons.injEq, and_true] at e
  obtain ⟨ex, ed⟩ := e
  have l := chain_eq nb hl ql ed
  simp only [legOf, callOf, List.cons_append, List.nil_append, List.cons.injEq, Dg.mk.injEq, and_true, true_and] at l
  obtain ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl, -, rfl, rfl, rfl⟩ := l
  exact ⟨w, ex.symm, by rw [ex]; exact agrees⟩

/-- **An exit of a wallet is one that it agreed to.** The account's key `x` is no book's, so L1 was shown the exit under `W`. Then a wallet with this name agreed to the leg that names this vault, this account, this
recipient and this amount. -/
theorem an_exit_is_agreed_to (nb : ¬ Broken H Q) (book : WalletBook H Q N W K) {k x to before com : Dg} {d0 nonce slot : Word} (own : ∀ d, N.proves x d = false)
    (hl : ChainIn H Q Dg.zero (legOf (exitTx H vault k to) k com d0 0#64 0#64 before x vault nonce slot))
    (hs : ChainIn H Q Dg.zero (walletSays x (exitLeg H vault k x to before com d0 nonce slot)))
    (h : (withWallets H W N).proves x (exitLeg H vault k x to before com d0 nonce slot) = true) :
    ∃ w, K.name w = x ∧ w.Agrees K (legSt (exitTx H vault k to) k com d0 0#64 0#64 before nonce slot) (exitLeg H vault k x to before com d0 nonce slot) := by
  simp only [withWallets, own, Bool.false_or] at h
  exact shown_is_agreed nb book hl hs h

/-- The devices whose word it is: those of the keyset, or those in force in the state that the account stands at, of a wallet that is not frozen. -/
def Wallet.InForce (K : Devices) (before : Dg) : Wallet → Keyset → Prop
  | .devices ks, now => now = ks
  | .guarded _, now => ∃ s : State, s.Fits ∧ K.ctx.D s.bytes = wide before ∧ s.frozen = false ∧ now = s.keyset

/-- **What pays has a quorum**: an exit that moves anything was signed by as many of the devices in force as the wallet asks for. -/
theorem a_payment_has_a_quorum {w : Wallet} {tx key com before : Dg} {d0 a d1 nonce slot : Word} {d : Dg} (h : w.Agrees K (legSt tx key com d0 a d1 before nonce slot) d) (pays : d0 ≠ 0#64) :
    ∃ ks ap, w.InForce K before ks ∧ quorum K.ctx.sv ks (K.signed d) ks.k ap = true := by
  cases w with
  | devices ks => obtain ⟨ap, q⟩ := h; exact ⟨ks, ap, rfl, q⟩
  | guarded P =>
    obtain ⟨s, m, ap, h⟩ := h
    have some_ : (moved (legSt tx key com d0 a d1 before nonce slot)).deltas ≠ [] := by simp [moved, legSt, deltasOf, pays]
    obtain ⟨-, live, q⟩ := funds_need_quorum h some_
    obtain ⟨fits, at_, -⟩ := accepts_parts h
    exact ⟨s.keyset, ap, ⟨s, fits, at_, live, rfl⟩, q⟩

/-- A leg that moves nothing is, for a guarded wallet, one that moves nothing: so a request of its guardians is finished in a frozen vault, and the devices that they named spend next. Without `moved` it is not. -/
theorem a_recovery_can_be_shown (tx key com before : Dg) (nonce slot : Word) :
    (moved (legSt tx key com 0#64 0#64 0#64 before nonce slot)).deltas = [] ∧ (legSt tx key com 0#64 0#64 0#64 before nonce slot).deltas ≠ [] := by
  simp [moved, legSt, deltasOf]

/-- **With the signatures of too few devices nothing is paid.** The devices at the places `held` are somebody's, and no other's signature of this exit is anywhere. If they are fewer than the wallet asks for, L1 was
not shown it; or another wallet has the same name, which agreed. -/
theorem too_few_devices_pay_nothing (nb : ¬ Broken H Q) (book : WalletBook H Q N W K) {ks : Keyset} {k to before com : Dg} {d0 nonce slot : Word}
    (own : ∀ d, N.proves (K.name (.devices ks)) d = false)
    (hl : ChainIn H Q Dg.zero (legOf (exitTx H vault k to) k com d0 0#64 0#64 before (K.name (.devices ks)) vault nonce slot))
    (hs : ChainIn H Q Dg.zero (walletSays (K.name (.devices ks)) (exitLeg H vault k (K.name (.devices ks)) to before com d0 nonce slot)))
    (held : List Nat) (few : held.length < ks.k)
    (others : ∀ i pk sig, i ∉ held → ks.devices[i]? = some pk → K.ctx.sv pk (K.signed (exitLeg H vault k (K.name (.devices ks)) to before com d0 nonce slot)) sig = false) :
    (withWallets H W N).proves (K.name (.devices ks)) (exitLeg H vault k (K.name (.devices ks)) to before com d0 nonce slot) = false ∨
      ∃ w, w ≠ .devices ks ∧ K.name w = K.name (.devices ks) ∧
        w.Agrees K (legSt (exitTx H vault k to) k com d0 0#64 0#64 before nonce slot) (exitLeg H vault k (K.name (.devices ks)) to before com d0 nonce slot) := by
  cases h : (withWallets H W N).proves (K.name (.devices ks)) (exitLeg H vault k (K.name (.devices ks)) to before com d0 nonce slot) with
  | false => exact .inl rfl
  | true =>
    obtain ⟨w, same, agrees⟩ := an_exit_is_agreed_to nb book own hl hs h
    by_cases e : w = .devices ks
    · subst e
      obtain ⟨ap, q⟩ := agrees
      refine absurd (quorum_needs_distinct_devices held q fun p hp => ?_) (by omega)
      obtain ⟨pk, there, ok⟩ := (quorum_sound q).2.2 p hp
      exact Classical.byContradiction fun out => by rw [others p.1 pk p.2 out there] at ok; cases ok
    · exact .inr ⟨w, e, same, agrees⟩

/-- **The book opens wallets alone**: for a key that is the digest of no wallet, L1 is shown by it what it was shown before, and no more. -/
theorem the_book_opens_wallets_alone (nb : ¬ Broken H Q) (book : WalletBook H Q N W K) {x : Dg} (none_ : ∀ w, K.name w ≠ x) {tx key com : Dg} {d0 a d1 : Word} {before inst : Dg} {nonce slot : Word}
    (hl : ChainIn H Q Dg.zero (legOf tx key com d0 a d1 before x inst nonce slot)) (hs : ChainIn H Q Dg.zero (walletSays x (chain H (legOf tx key com d0 a d1 before x inst nonce slot)))) :
    (withWallets H W N).proves x (chain H (legOf tx key com d0 a d1 before x inst nonce slot)) = N.proves x (chain H (legOf tx key com d0 a d1 before x inst nonce slot)) := by
  cases h : N.proves W (chain H (walletSays x (chain H (legOf tx key com d0 a d1 before x inst nonce slot)))) with
  | false => simp only [withWallets, h, Bool.or_false]
  | true => obtain ⟨w, e, -⟩ := shown_is_agreed nb book hl hs h; exact absurd e (none_ w)

#assert_std_axioms a_wallet_leaves_a_frozen_vault shown_is_agreed an_exit_is_agreed_to a_payment_has_a_quorum a_recovery_can_be_shown too_few_devices_pay_nothing the_book_opens_wallets_alone

end PanZk.Zkvm.SolanaSquared.Book
