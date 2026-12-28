-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.FrozenMaker
import PanZk.Zkvm.FrozenRange
import PanZk.Zkvm.FrozenBasket
import PanZk.Zkvm.FrozenOwners
import PanZk.Zkvm.FrozenAgent
import PanZk.Zkvm.FrozenProgram
import PanZk.Zkvm.FrozenPort
import PanZk.Zkvm.ShieldedFlowFrozenExit
import PanZk.Zkvm.FrozenPartition
import PanZk.Zkvm.SolanaSquaredBook.ClosedSound
import PanZk.Zkvm.FrozenVenueRights

/-!
# Everything that leaves a frozen vault of seven instructions

`SolanaLift.Vault.Clean.escapeFrozen` pays an item once, on a receipt of the program that the vault pinned (`SolanaLift.Shown.EscapeItem`). It keeps one id an item and no count of what an account was paid, and it does not compare a
payment with what the ledger owes: it takes any amount that its reserve has. So that nobody is paid out of somebody else's lamports is a property of what there are receipts for, which is this file.

An account of the settled ledger is **one item, or a pot of items**, and its record says which (`itemOf`, `Pot`):

* the lamports at an address without data leave whole when the address signs (`Shows.itself`), or, where the address is of an account that nobody made, as that account would (`Shows.unmade`); under one id, for it is one account;
* an account of a key leaves whole by its holder's signature (`Shows.whole`), or by a chain of updates of its circuit or of proofs under its key, of which the holder says which is the last (`Updates`, `Legs`);
* the native wallet port pays what is left of its SOL balance once to its fixed payee. Each device signs the frozen record with its last Step key (`Pays.port`). Its one share uses the account id.
* a payment that a sovereign agent's episode decided to send on Solana leaves once under its index in `dues`, only to its recorded address (`Pays.agent`, `FrozenAgent.covered`). What the agent did not owe on Solana stays.
* a house pays its free native balance, a bounty its remaining lamports and a channel its final signed ticks and then the remainder (`Pays.house`, `Pays.bounty`, `Pays.channel`).
* a basket deposit pays its recorded owner the native part after resolution or being passed over (`Pays.basket`, `FrozenBasket.covered`). Incomplete and waiting entries stay.
* a concentrated range pays its owner the lamports of a full burn and collection, including fees (`Pays.range`, `FrozenRange.all_covered`). A position put aside still pays its uncollected debt.
* a maker takes the lamports of one order book slot, by the current signer of the ring account (`Pays.maker`, `FrozenMaker.covered`). Fees and tokens stay behind.
* a live classic SPL account created in the ledger pays its lamports to its signing owner. Its token balance is separate and stays in the ledger (Shows.token);
* the account of a program that came down goes to its own address (`Pays.guest`);
* an account that holds for others under a key that nobody opens as its own, as that of a ledger inside this one, pays shares: an account of the ledger below leaves by what its own kind asks there (`Pays.share`). A program account that went on into a child returns to its address (`Pays.came`). The vault does not compare
  the shares of one account with its lamports; the program that writes the receipts counts them (`EscapeItem.counted`), and `Left.cons`'s `room` is that count: the receipts written are at least those paid;
* a registered DRGRIGHT cell leaves as a share of its issuer (Pays.right). The signer claims the whole balance or the pool spends a note. Covers pay what was posted, ladder bins their sales, venue cohorts their native share and dealer legs
  their market payout. The issuer must cover the book. The two cell counts bound units and the issuer count bounds lamports (FrozenVenueRights.bounded, FrozenVenueRights.all_fit);
* a note of a leg in a partition market leaves under its scoped nullifier for the number of units times its price at the recorded outcome. Failure or no outcome pays the even split. The account count bounds receipts, and the
  market's hoard covers all its live notes (`Pays.partition`, `FrozenPartition.shares_fit`). A deposit in the hall is a separate holding and cannot leave as a note.
* an account of private notes is a pot: a note and the money of a cleared order leave each under its own id (`Pays.pot`), and the account itself never does (`a_pot_is_no_item`).

**What the vault holds covers all of them together** (`frozen_vault_covers_every_item`): after any payments, what every account still has and every entry that no batch took are at most the reserve, from which the lamports of settled
exits were set aside. **Whoever has not been paid can be** (`whoever_was_not_paid_can_be`), in any order, unless another item that was paid has the same id. The following theorems show what each holder can present. See also `a_token_owner_leaves` for a live SPL account. `a_solana_key_leaves`,
`a_key_leaves`, `an_account_leaves_by_its_proofs`, and `what_waits_leaves` for what is at the address of an account that nobody made.

**A part, and the rest.** An id is used once, so what the last step leaves in an account stays in the vault. It is the holder that says so: `a_step_is_not_the_last` has that the word signed for a step on the way is not that of a last one, so
nobody can end the account of another with less than its holder asked for. Each step is an update that the treasury's circuit admits, or a leg that the account's floor allows (`every_leg_keeps_the_floor`).

**Not everybody is paid.** There is no receipt out of a market without an identified holder, a venue without a priced native right, a pool without recorded ownership, an agent's undecided funds, a contract without a bounty, a mint, an extension account or another program's account that was made in the ledger. Their lamports are among what every
account "still has" in the theorem, and stay in the vault. A share needs `room`: whoever is in a ledger whose accounts have more than is held for it may come too late.

What an accepted run of the program says is taken here as `Pays`; that the emitted program asks for all of it is read off its text and not proved.
-/

namespace PanZk.Zkvm.FrozenVaultItems

open PanZk.Zkvm.SolanaSquared PanZk.Zkvm.SolanaSquared.Book
open PanZk.Pool.NoteLedger (Notes Input Good Break)
open PanZk.Pool.PoolSpend (TraceCollision)
open PanZk.Pool.FlowKeeperSettle (Market)
open PanZk.Pool.FrozenEscape (legCircuit legPublics legNote)
open PanZk.Zkvm.ShieldedFrozenExit (lamports)
open PanZk.Zkvm.ShieldedFlowFrozenExit (Waits Gone Stands leaves stands_at_the_freeze a_note_leaves_whole a_pending_order_leaves_with_its_fill)

set_option autoImplicit false

abbrev Within := ShieldedFlowFrozenExit.Item

variable {M : Type} {H : Comp} {Q : Asked} {N : Native M} {vault : Dg}

/-! ## What a holder shows -/

/-- The word that says whether a step is the last. -/
def lastWord (last : Bool) : Word := if last then 1#64 else 0#64

/-- What the owner of a treasury signs for one update out of a frozen vault (`escape_item::release`). -/
def releaseStep (H : Comp) (vault k to : Dg) (i o : Nat) (last : Bool) : Dg := chain H [vault, k, to, ⟨11#64, w64 i, w64 o, lastWord last⟩]

/-- What a leg out of a frozen vault names for its transaction (`escape_item::exit_tx`), and the leg. -/
def exitStepTx (H : Comp) (vault k to : Dg) (last : Bool) : Dg := chain H [vault, k, to, ⟨12#64, lastWord last, 0#64, 0#64⟩]
def exitStep (H : Comp) (vault k x to before com : Dg) (d0 nonce slot : Word) (last : Bool) : Dg :=
  chain H (legOf (exitStepTx H vault k to last) k com d0 0#64 0#64 before x vault nonce slot)

/-- Updates of a treasury's circuit from the count `i` to `o`, one after another, each signed by its owner, and the last one as the last. -/
inductive Updates (H : Comp) (N : Native M) (vault k to : Dg) (circuit owner : Digest) : Nat → Nat → Prop where
  | last (i n : Nat) (ws : List (List Nat × Nat)) (sat : N.satisfied circuit i (i + n) ws = true) (signed : N.signs owner (wide (releaseStep H vault k to i (i + n) true)) = true) :
      Updates H N vault k to circuit owner i (i + n)
  | more (i n o : Nat) (ws : List (List Nat × Nat)) (sat : N.satisfied circuit i (i + n) ws = true) (signed : N.signs owner (wide (releaseStep H vault k to i (i + n) false)) = true)
      (rest : Updates H N vault k to circuit owner (i + n) o) : Updates H N vault k to circuit owner i o

theorem Updates.le {k to : Dg} {circuit owner : Digest} {i o : Nat} (h : Updates H N vault k to circuit owner i o) : i ≤ o := by
  induction h with
  | last => omega
  | more _ _ _ _ _ _ _ ih => omega

/-- Legs of an account under its own key, from the commitment `before` and the nonce, that release `n` lamports in all. `onTime` is of the slots that a proof may be for. -/
inductive Legs (H : Comp) (N : Native M) (vault k x to : Dg) (onTime : Word → Prop) : Dg → Word → Nat → Prop where
  | last (before com : Dg) (d0 nonce slot : Word) (n : Nat) (time : onTime slot) (moves : d0.toInt = -(n : Int)) (shown : N.proves x (exitStep H vault k x to before com d0 nonce slot true) = true) :
      Legs H N vault k x to onTime before nonce n
  | more (before com : Dg) (d0 nonce slot : Word) (n m : Nat) (time : onTime slot) (moves : d0.toInt = -(n : Int)) (shown : N.proves x (exitStep H vault k x to before com d0 nonce slot false) = true)
      (rest : Legs H N vault k x to onTime com (nonce + 1#64) m) : Legs H N vault k x to onTime before nonce (n + m)

/-- Evidence for all of an account at once: a treasury's owner has no such. -/
def AtOnce : Seen M → Prop
  | .signer _ | .oneTime _ _ | .program _ _ _ _ _ => True
  | _ => False

/-- **What the program asks before it writes a receipt for `n` lamports of an account**, by the record of it, to be paid to `to`. `signed k`: the address `k` signs in the transaction, which a program's address does by a call. -/
inductive Shows (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (signed : Dg → Prop) (onTime : Word → Prop) : List Dg → Dg → Nat → Prop where
  | token (k : Dg) (data_ : TokenData) (l asset qty : Word) (live : data_.Live) (sig : signed data_.owner) :
      Shows H Q N vault signed onTime [k, data_.digest (keccakPerm 24), ⟨2#64, l, asset, qty⟩, Dg.zero, Dg.zero, Dg.zero] data_.owner l.toNat
  | itself (k to : Dg) (l : Word) (sig : signed k) : Shows H Q N vault signed onTime [k, emptyData, ⟨1#64, l, 0#64, 0#64⟩, Dg.zero, Dg.zero, Dg.zero] to l.toNat
  | itselfWithToken (k to : Dg) (l a m : Word) (sig : signed k) :
      Shows H Q N vault signed onTime [k, emptyData, ⟨2#64, l, a, m⟩, Dg.zero, Dg.zero, Dg.zero] to l.toNat
  | whole (k x m fl cm pt to : Dg) (p : Seen M) (n : Nat) (tag : Keyed m) (once : AtOnce p) (takes : Takes H Q N vault [k, x, m, fl, cm, pt] 0 (some p) to n) :
      Shows H Q N vault signed onTime [k, x, m, fl, cm, pt] to n
  | treasury (k m fl pt to floor : Dg) (circuit owner : Digest) (c o : Nat) (tag : Keyed m) (made : N.made (.vault floor circuit owner) = true) (run : Updates H N vault k to circuit owner c o) :
      Shows H Q N vault signed onTime [k, N.vk (.vault floor circuit owner), m, fl, N.cell c, pt] to (o - c)
  | proved (k x m fl cm pt to : Dg) (n : Nat) (tag : Keyed m) (legs : Legs H N vault k x to onTime cm m.b n) : Shows H Q N vault signed onTime [k, x, m, fl, cm, pt] to n
  | unmade (k x fl cm to : Dg) (floored : Bool) (number l : Word) (n : Nat) (plain : floored = false → fl = Dg.zero) (hashed : ChainIn H Q Dg.zero (homeOf floored x fl cm number))
      (at_ : k = chain H (homeOf floored x fl cm number))
      (made : Shows H Q N vault signed onTime [k, x, ⟨if floored then tagFloor else tagPlain, 0#64, 0#64, 0#64⟩, fl, cm, ⟨1#64, l, 0#64, 0#64⟩] to n) :
      Shows H Q N vault signed onTime [k, emptyData, ⟨1#64, l, 0#64, 0#64⟩, Dg.zero, Dg.zero, Dg.zero] to n
  | unmadeWithToken (k x fl cm to : Dg) (floored : Bool) (number l a m : Word) (n : Nat)
      (plain : floored = false → fl = Dg.zero) (hashed : ChainIn H Q Dg.zero (homeOf floored x fl cm number))
      (at_ : k = chain H (homeOf floored x fl cm number))
      (made : Shows H Q N vault signed onTime [k, x, ⟨if floored then tagFloor else tagPlain, 0#64, 0#64, 0#64⟩, fl, cm, ⟨1#64, l, 0#64, 0#64⟩] to n) :
      Shows H Q N vault signed onTime [k, emptyData, ⟨2#64, l, a, m⟩, Dg.zero, Dg.zero, Dg.zero] to n

/-! ## Items -/

/-- What leaves under an id of its own: something in the pot of the account `k`; the account `k`; the account of a program that came down, by the digest that its record has; the
account `k` of the ledger `name` below; or the account `k` of a program that went on into the ledger `name`, by the digest that its record has there. -/
inductive Item where
  | pot (k : Dg) (i : Within)
  | account (k : Dg)
  | guest (x : Dg)
  | share (name k : Dg)
  | came (name k x : Dg)

def Item.shared : Item → Prop
  | .share _ _ | .came _ _ _ => True
  | _ => False

/-- The item that an account is, by its record. -/
def itemOf : List Dg → Item
  | [k, x, m, _, _, _] => if m.a = 1#64 ∧ x ≠ emptyData then .guest x else .account k
  | _ => .account Dg.zero

variable {signed : Dg → Prop} {onTime : Word → Prop} {holds : Dg → Prop} {Says : Dg → (Nat → Word) → Prop}

/-- Whatever is shown of an account is of the item that its record says it is. -/
theorem Shows.item {R : List Dg} {to : Dg} {n : Nat} (h : Shows H Q N vault signed onTime R to n) : ∃ k x m a b c, R = [k, x, m, a, b, c] ∧ itemOf R = .account k := by
  have keyed {m x : Dg} (t : Keyed m) : ¬ (m.a = 1#64 ∧ x ≠ emptyData) := by
    rintro ⟨e, -⟩; rcases t with t | t <;> rw [t] at e <;> exact absurd e (by decide)
  cases h with
  | token => exact ⟨_, _, _, _, _, _, rfl, ite_eq_right fun h => absurd (show (2#64 : Word) = 1#64 from h.1) (by decide)⟩
  | itself => exact ⟨_, _, _, _, _, _, rfl, ite_eq_right fun h => h.2 rfl⟩
  | itselfWithToken => exact ⟨_, _, _, _, _, _, rfl, ite_eq_right fun h => h.2 rfl⟩
  | whole _ _ _ _ _ _ _ _ _ tag => exact ⟨_, _, _, _, _, _, rfl, ite_eq_right (keyed tag)⟩
  | treasury _ _ _ _ _ _ _ _ _ _ tag => exact ⟨_, _, _, _, _, _, rfl, ite_eq_right (keyed tag)⟩
  | proved _ _ _ _ _ _ _ _ tag => exact ⟨_, _, _, _, _, _, rfl, ite_eq_right (keyed tag)⟩
  | unmade => exact ⟨_, _, _, _, _, _, rfl, ite_eq_right fun h => h.2 rfl⟩
  | unmadeWithToken => exact ⟨_, _, _, _, _, _, rfl, ite_eq_right fun h => h.2 rfl⟩

/-- A live account with eleven tokens pays seven lamports to the signing owner. -/
example (k owner mint : Dg) :
    let a : TokenData := ⟨mint, owner, [0, 0, 0, 0, 0x100000000, 0, 0, 0, 0, 0, 0, 0]⟩
    Shows H Q N vault (· = owner) (fun _ => False)
      [k, a.digest (keccakPerm 24), ⟨2#64, 7#64, 1#64, 11#64⟩, Dg.zero, Dg.zero, Dg.zero] owner 7 := by
  intro a
  have live : a.Live := by
    constructor
    · rfl
    · change (0x100000000#64 : Word) >>> 32 = 1#64
      decide
    · change (0#64 : Word) &&& 0xff#64 = 0#64
      decide
    · change (0#64 : Word).toNat < 2 ^ 40
      decide
  exact Shows.token k a 7#64 1#64 11#64 live rfl

/-- Nobody opens the key `x` as one that an account leaves by: it is none that L1 makes, no tree of one-time keys, and no proof is under it. For the key of a ledger inside another this is `ledgerKey_is_not_one` and its label. -/
def Unread (H : Comp) (Q : Asked) (N : Native M) (x : Dg) : Prop :=
  (∀ q, N.made q = true → x ≠ N.vk q) ∧ (∀ i m ps path, ¬ SigOk H Q x i m ps path) ∧ ∀ m, N.proves x m = false

theorem Unread.shows {x : Dg} (u : Unread H Q N x) {k m fl cm pt to : Dg} {n : Nat} (keyed : Keyed m) : ¬ Shows H Q N vault signed onTime [k, x, m, fl, cm, pt] to n := by
  obtain ⟨none_, tree, unproved⟩ := u
  intro t
  cases t with
  | token =>
    rcases keyed with h | h
    · exact absurd (show (2#64 : Word) = tagPlain from h) (by decide)
    · exact absurd (show (2#64 : Word) = tagFloor from h) (by decide)
  | itself => exact not_keyed _ keyed
  | itselfWithToken =>
    rcases keyed with h | h
    · exact absurd (show (2#64 : Word) = tagPlain from h) (by decide)
    · exact absurd (show (2#64 : Word) = tagFloor from h) (by decide)
  | whole _ _ _ _ _ _ _ p _ _ once takes =>
    cases takes with
    | itself _ _ _ _ _ _ _ _ sol => rcases keyed with q | q <;> rw [q] at sol <;> exact absurd sol (by decide)
    | oneTime _ _ _ _ _ _ _ _ ps path _ sig => obtain ⟨_, _, sig⟩ := sig; exact tree _ _ _ _ sig
    | signer _ _ _ _ _ _ _ pk _ made => exact none_ _ made rfl
    | owner _ _ _ _ _ _ _ prog c o _ _ _ made => exact none_ _ made rfl
    | runs _ _ _ _ _ _ prog c o _ _ _ made => exact none_ _ made rfl
    | treasury => exact once
    | unmade => exact not_keyed _ keyed
  | treasury _ _ _ _ _ _ _ _ _ _ _ made => exact none_ _ made rfl
  | proved _ _ _ _ _ _ _ _ _ legs => cases legs with
    | last _ _ _ _ _ _ _ _ shown => rw [unproved] at shown; cases shown
    | more _ _ _ _ _ _ _ _ _ shown => rw [unproved] at shown; cases shown
  | unmade => exact not_keyed _ keyed
  | unmadeWithToken =>
    rcases keyed with h | h
    · exact absurd (show (2#64 : Word) = tagPlain from h) (by decide)
    · exact absurd (show (2#64 : Word) = tagFloor from h) (by decide)

/-- An account that holds notes, and what is in it: the settled notes and the cleared orders that wait. Nobody has all of it: this is what stands behind the state. -/
structure Pot where
  key : Dg
  port : Nat
  scope : List Word
  market : Market
  notes : Notes
  waits : List Waits

/-- The notes' hashes that a proof was made with. -/
abbrev NotesAsked := PanZk.Pool.NoteLedger.Asked

/-- **A pot of the ledger `s`**: an account of a key whose lamports cover its notes and its cleared orders, and whose key is of none of the kinds that an account leaves by. The key of such an account is a digest under a label of its own, so a
key of another kind, a one-time key or a proof under it would be a second opening of that digest. -/
structure Pot.In (H : Comp) (Q : Asked) (N : Native M) (holds : Dg → Prop) (Q' : NotesAsked) (d : Nat) (s : L2State) (P : Pot) : Prop where
  there : ∃ e ∈ s.accounts, nar e.1 = P.key ∧ ∃ w, e.2 = .vk w ∧ lam e.2 = P.port ∧ Unread H Q N (nar w.vk) ∧ ¬ holds (nar w.vk)
  good : Good Q' d P.scope P.notes
  covered : P.notes.live lamports + (P.waits.map Waits.money).sum ≤ P.port
  market : P.market.Shaped
  shaped : ∀ x ∈ P.waits, x.order.Shaped
  once : (P.waits.map fun x => x.order.note P.market).Nodup

/-- What the program asks for `n` lamports of something in a pot: an unspent note under a root that the state keeps, or a cleared order that waits, by a proof of its circuit (`EscapeItem.certify`). -/
inductive Pot.Pays (Q' : NotesAsked) (d : Nat) (P : Pot) : Within → Nat → Prop where
  | note (x : Input d P.scope) (hashed : x.Hashed Q') (asset : x.asset = lamports) (known : x.anchor ∈ P.notes.anchors) (unspent : x.nf ∉ P.notes.spent) : Pot.Pays Q' d P (.note x.nf) x.value.toNat
  | leg (x : Waits) (waits : x ∈ P.waits) (out : Word) (binding : List Word) (w : Nat → Word) (sat : legCircuit.Sat (legPublics P.market x.clear (x.order.note P.market) false out binding) w) :
      Pot.Pays Q' d P (.leg (x.order.note P.market)) out.toNat

/-- Two hashes of the notes' that collide, by which somebody has a note or an order's leg that the state has not. -/
def Pot.Broken (Q' : NotesAsked) (d : Nat) (P : Pot) : Prop :=
  (∃ x : Input d P.scope, Break Q' d P.notes.made x) ∨ ∃ x ∈ P.waits, x.order.note P.market = PanZk.Pool.SwapClear.none4 ∨
    (∃ j : PanZk.Pool.FlowKeeperSettle.Order, TraceCollision (x.order.queries P.market ++ j.queries P.market)) ∨
      ∃ z : PanZk.Pool.FlowKeeperSettle.Opened, TraceCollision [z.query, (legNote P.market x.clear x.order false).query]

/-- A signer of the whole cell, or the proof of one note of that asset in the holder pool.
The share is identified by the full right and owner, or by the note's nullifier. -/
inductive RightOwner (H : Comp) (Q : Asked) (N : Native M) (signed : Dg → Prop)
    (Q' : NotesAsked) (d : Nat) (pots : List Pot) (root : Dg) (c : StepWindOut.Claim) : Dg → Dg → Prop where
  | publicCell (pk m cm pt : Dg) (sig : signed pk) (tag : m.a = tagPlain)
      (opens : Opens H Q root (slotOf c.holder.owner) [c.holder.owner, N.vk (.signer (wide pk)), m, Dg.zero, cm, pt])
      (whole : c.marks = []) : RightOwner H Q N signed Q' d pots root c c.holder.vk c.holder.owner
  | note (P : Pot) (mem : P ∈ pots) (owner : P.key = c.holder.owner) (x : Input d P.scope)
      (hashed : x.Hashed Q') (asset : x.asset = [c.holder.vk.a, 0#64, 0#64, 0#64])
      (amount : x.value.toNat = c.units) (known : x.anchor ∈ P.notes.anchors) (free : x.nf ∉ P.notes.spent)
      (nf : Dg) (mark : x.nf = [nf.a, nf.b, nf.c, nf.d]) (one : c.marks = [(2, nf)]) :
      RightOwner H Q N signed Q' d pots root c Dg.zero nf

/-- **What there is a receipt for** under the settled root: an item, the place of the account that its lamports are of, who is paid, and how many. -/
inductive Pays (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (signed : Dg → Prop) (onTime : Word → Prop) (holds : Dg → Prop) (Says : Dg → (Nat → Word) → Prop) (Q' : NotesAsked) (d : Nat) (pots : List Pot) (root : Dg) : Item → Nat → Dg → Nat → Prop where
  | account (k x m a b c to : Dg) (n : Nat) (opens : Opens H Q root (slotOf k) [k, x, m, a, b, c]) (shows_ : Shows H Q N vault signed onTime [k, x, m, a, b, c] to n) (some_ : 0 < n) (fits : n ≤ lamportsOf [k, x, m, a, b, c]) :
      Pays H Q N vault signed onTime holds Says Q' d pots root (.account k) (slotOf k) to n
  | agent (i m fl pt to : Dg) (terms mindBytes : List UInt8) (s : SolanaSquared.Sovereign.Agent Unit) (idx place n : Nat)
      (here : place = slotOf i)
      (inst : Opens H Q root (slotOf i) [i, FrozenAgent.key terms, m, fl, FrozenAgent.cm mindBytes s, pt])
      (keyed : Keyed m) (holder : holds (FrozenAgent.key terms)) (due : FrozenAgent.DueAt s idx to n) :
      Pays H Q N vault signed onTime holds Says Q' d pots root (.share i ⟨w64 idx, 4#64, 0#64, 0#64⟩) place to n
  | house (i m fl pt pk a b c z to : Dg) (h : FrozenOwners.House) (place : Nat) (here : place = slotOf i)
      (inst : Opens H Q root (slotOf i) [i, h.key, m, fl, h.cm, pt]) (keyed : Keyed m) (holder : holds h.key)
      (owner : Opens H Q root (slotOf h.owner) [h.owner, N.vk (.signer (wide pk)), a, b, c, z]) (kind : Keyed a) (sig : signed pk) (some_ : 0 < h.native) :
      Pays H Q N vault signed onTime holds Says Q' d pots root (.share i ⟨0#64, 2#64, 0#64, 0#64⟩) place to h.native
  | bounty (i m fl cm pt to : Dg) (b : FrozenOwners.Bounty) (place : Nat) (here : place = slotOf i)
      (inst : Opens H Q root (slotOf i) [i, b.key, m, fl, cm, pt]) (keyed : Keyed m) (holder : holds b.key) (sig : signed b.owner)
      (some_ : 0 < lamportsOf [i, b.key, m, fl, cm, pt]) :
      Pays H Q N vault signed onTime holds Says Q' d pots root (.share i ⟨0#64, 2#64, 0#64, 0#64⟩) place to (lamportsOf [i, b.key, m, fl, cm, pt])
  | channel (i m fl pt payer payee to : Dg) (f : FrozenOwners.Final) (place port : Nat) (refund : Bool) (here : place = slotOf i)
      (inst : Opens H Q root (slotOf i) [i, f.key, m, fl, f.cm, pt]) (keyed : Keyed m) (holder : holds f.key)
      (held : port = lamportsOf [i, f.key, m, fl, f.cm, pt]) (valid : f.Valid i port)
      (parties : f.terms.payer = FrozenAside.bytes payer ∧ f.terms.payee = FrozenAside.bytes payee)
      (finalized : signed payee) (back : refund = true → signed payer) :
      Pays H Q N vault signed onTime holds Says Q' d pots root (.share i ⟨lastWord refund, 3#64, 0#64, 0#64⟩) place to (if refund then port - f.due else f.due)
  | basket (i m fl pt to market id : Dg) (roster waiting : List UInt8) (leaf : FrozenBasket.Leaf) (path : List Dg) (place : Nat)
      (here : place = slotOf i)
      (inst : Opens H Q root (slotOf i) [i, FrozenBasket.key market roster, m, fl, FrozenBasket.commitment waiting id leaf path, pt])
      (keyed : Keyed m) (holder : holds (FrozenBasket.key market roster)) (some_ : 0 < leaf.out) (sig : signed leaf.owner) :
      Pays H Q N vault signed onTime holds Says Q' d pots root (.share i id) place to leaf.out
  | range (i m fl cm pt to terms : Dg) (program : BitVec 384) (asset : Word) (pos : FrozenRange.Position) (place n : Nat)
      (here : place = slotOf i) (inst : Opens H Q root (slotOf i) [i, FrozenRange.key program terms asset, m, fl, cm, pt])
      (keyed : Keyed m) (holder : holds (FrozenRange.key program terms asset)) (due : FrozenRange.Due H pos cm n)
      (some_ : 0 < n) (sig : signed pos.owner) :
      Pays H Q N vault signed onTime holds Says Q' d pots root (.share i ⟨pos.id, 1#64, 0#64, 0#64⟩) place to n
  | maker (i m fl pt owner pk a b c z to : Dg) (ring : FrozenMaker.Ring) (book : ProofFission.Lob.Orderbook) (j place n : Nat)
      (here : place = slotOf i) (inst : Opens H Q root (slotOf i) [i, ring.vk, m, fl, chain H (ProofFission.Lob.ownBlocks book), pt])
      (keyed : Keyed m) (holder : holds ring.vk) (due : FrozenMaker.Due book ring j owner n)
      (signer : Opens H Q root (slotOf owner) [owner, N.vk (.signer (wide pk)), a, b, c, z]) (kind : Keyed a) (sig : signed pk) :
      Pays H Q N vault signed onTime holds Says Q' d pots root (.share i ⟨w64 j, 0#64, 0#64, 0#64⟩) place to n
  | guest (k x to : Dg) (l : Word) (home : to = k) (opens : Opens H Q root (slotOf k) [k, x, ⟨1#64, l, 0#64, 0#64⟩, Dg.zero, Dg.zero, Dg.zero]) (down : x ≠ emptyData) (some_ : 0 < l.toNat) :
      Pays H Q N vault signed onTime holds Says Q' d pots root (.guest x) (slotOf k) to l.toNat
  | share (i x m fl cm pt nm st k to : Dg) (us : List (List Dg × Nat)) (q R : List Dg) (place : Nat) (here : place = slotOf i) (n : Nat) (inst : Opens H Q root (slotOf i) [i, x, m, fl, cm, pt]) (keyed : Keyed m) (holder : holds x)
      (nested : Nested H Q [i] (nameBelow H vault i) cm us q nm st) (opens : Opens H Q st (slotOf k) R) (shows_ : Shows H Q N nm signed onTime R to n) (some_ : 0 < n) (fits : n ≤ lamportsOf R) :
      Pays H Q N vault signed onTime holds Says Q' d pots root (.share nm k) place to n
  | right (i x m fl cm pt nm k : Dg) (place : Nat) (here : place = slotOf i)
      (inst : Opens H Q root (slotOf i) [i, x, m, fl, cm, pt]) (keyed : Keyed m) (holder : holds x)
      (c : StepWindOut.Claim) (used retired debt : Nat) (counts : FrozenVenueRights.Counts H Q root i c used retired debt)
      (owner : RightOwner H Q N signed Q' d pots root c nm k)
      (price : FrozenVenueRights.Price)
      (quoted : c.pay = price.worth c.units) (rich : price.worth debt ≤ lamportsOf [i, x, m, fl, cm, pt]) :
      Pays H Q N vault signed onTime holds Says Q' d pots root (.share nm k) place c.to c.pay
  | partition (i m fl pt nf to : Dg) (p : FrozenPartition.Snapshot) (place n : Nat) (here : place = slotOf i)
      (inst : Opens H Q root (slotOf i) [i, p.vk, m, fl, p.commitment, pt]) (keyed : Keyed m) (holder : holds p.vk)
      (proof : p.Proved i vault root to nf n) :
      Pays H Q N vault signed onTime holds Says Q' d pots root (.share Dg.zero nf) place to n
  | port (i : Dg) (t : FrozenPort.Policy) (s : FrozenPort.State) (nonce slot : Word) (pt : Dg) (n : Nat)
      (holder : holds (t.key H)) (checked : FrozenPort.Checked H Q vault root i t s nonce slot pt) (some_ : 0 < n) (fits : n ≤ pt.b.toNat) :
      Pays H Q N vault signed onTime holds Says Q' d pots root (.share i ⟨0#64, 6#64, 0#64, 0#64⟩) (slotOf i) t.payee n
  | programLeg (i m fl cm₀ pt terms mint cm' : Dg) (dec : Word) (l : List Dg) (asset nonce' : Word)
      (ps pt' : Nat) (legs : List FrozenProgram.ProgramLeg)
      (step : FrozenProgram.ProgramLeg) (place : Nat) (here : place = slotOf i)
      (inst : Opens H Q root (slotOf i) [i, Closing.boundKey H (chain H l) terms asset, m, fl, cm₀, pt])
      (keyed : Keyed m) (holder : holds (Closing.boundKey H (chain H l) terms asset))
      (chainOk : FrozenProgram.ProgramChain H Q N Says signed vault root i terms mint dec l asset cm₀ m.b
        (lamportsOf [i, Closing.boundKey H (chain H l) terms asset, m, fl, cm₀, pt]) pt'
        cm' nonce' ps pt' (step :: legs))
      (some_ : 0 < step.paySol) :
      Pays H Q N vault signed onTime holds Says Q' d pots root (.share i ⟨step.nonce, 5#64, 0#64, 0#64⟩) place step.to step.paySol
  /-- The account `k` of a program that came down and went on into the ledger `nm`, to its own address (`EscapeBelow.home`). The record that it left here is of no account any more (`away`): that it says which ledger the account went into, whose
  it was and what it left with is read by the program and not said here. -/
  | came (i x m fl cm pt nm st k away y to : Dg) (l₀ l : Word) (us : List (List Dg × Nat)) (q : List Dg) (place : Nat) (here : place = slotOf i) (inst : Opens H Q root (slotOf i) [i, x, m, fl, cm, pt]) (keyed : Keyed m) (holder : holds x)
      (nested : Nested H Q [i] (nameBelow H vault i) cm us q nm st) (left : Opens H Q root (slotOf k) [k, away, ⟨1#64, l₀, 0#64, 0#64⟩, Dg.zero, Dg.zero, Dg.zero]) (went : away ≠ emptyData)
      (opens : Opens H Q st (slotOf k) [k, y, ⟨1#64, l, 0#64, 0#64⟩, Dg.zero, Dg.zero, Dg.zero]) (down : y ≠ emptyData) (home : to = k) (some_ : 0 < l.toNat) :
      Pays H Q N vault signed onTime holds Says Q' d pots root (.came nm k y) place to l.toNat
  | pot (P : Pot) (mem : P ∈ pots) (i : Within) (place : Nat) (here : place = slotOf P.key) (to : Dg) (n : Nat) (pays : P.Pays Q' d i n) (some_ : 0 < n) : Pays H Q N vault signed onTime holds Says Q' d pots root (.pot P.key i) place to n

namespace PublicRight
open StepWindOut.Example

def signerReader : Native Nat := { reader with vk := fun _ => tag 71 }

/-- The venue owes ten units, four of them to the signer, at one lamport
per unit. The example opens the settled accounts and both cells. -/
theorem signedPayment (q : NotesAsked) (ps : List Pot) : Pays comp asked signerReader (tag 90) (· = tag 11) (fun _ => False) (· = tag 70) (fun _ _ => False)
    q 0 ps StepWindOut.Example.root (.share right aliceKey) (slotOf venueKey) (tag 801) 4 := by
  have v := account_opens sound under (e := (wide venueKey, .vk venueAcc)) (.head _)
  have a := account_opens sound under (e := (wide aliceKey, .vk aliceAcc)) (.tail _ (.head _))
  dsimp only [enc, venueAcc, aliceAcc] at v a
  simp only [slot_wide, nar_wide] at v a
  refine Pays.right (holds := fun x => x = tag 70) (signed := fun x => x = tag 11) venueKey (tag 70) ⟨tagPlain, 1#64, 0#64, 0#64⟩ Dg.zero Dg.zero
    ⟨1#64, 10#64, 0#64, 0#64⟩ right aliceKey _ rfl v (.inl rfl) rfl ofAlice 0 0 10
    FrozenVenueRights.Worked.both.1 ?_ (.dealer 1 1) (by decide) (by decide)
  exact .publicCell (tag 11) ⟨tagPlain, 1#64, 0#64, 0#64⟩ Dg.zero Dg.zero rfl rfl a rfl

theorem paid : Pays comp asked signerReader (tag 90) (· = tag 11) (fun _ => False) (· = tag 70) (fun _ _ => False)
    (fun _ _ => False) 0 [] StepWindOut.Example.root (.share right aliceKey) (slotOf venueKey) (tag 801) 4 :=
  signedPayment _ _

#assert_std_axioms paid
end PublicRight

/-- One payment of the vault's. -/
structure Paid where
  item : Item
  place : Nat
  to : Dg
  n : Nat

def places (l : List Paid) : List (Nat × Nat) := l.map fun p => (p.place, p.n)
def paidOut (l : List Paid) : Nat := (l.map (·.n)).sum

variable {Q' : NotesAsked} {d : Nat} {pots : List Pot} {root : Dg} {I : Type} {ident : Item → I}

/-- The account that `p` is a share of has the lamports of it beside those of the shares before: the program's count. -/
def Room (H : Comp) (Q : Asked) (root : Dg) (l : List Paid) (p : Paid) : Prop := ∀ R, Opens H Q root p.place R → out (places l) p.place + p.n ≤ lamportsOf R

/-- **The program's check is enough**: it compares its count with the lamports of the one record that it was shown, and there is no other at that place. -/
theorem room_of_count (nb : ¬ Broken H Q) {l : List Paid} {p : Paid} {R : List Dg} (shown : Opens H Q root p.place R) (count : out (places l) p.place + p.n ≤ lamportsOf R) : Room H Q root l p :=
  fun _ o => opened_unique nb o shown ▸ count

/-- **Payments that the vault takes one after another**, the last one first: each on a receipt, under an id that none before it had. -/
inductive Left (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (signed : Dg → Prop) (onTime : Word → Prop) (holds : Dg → Prop) (Says : Dg → (Nat → Word) → Prop) (Q' : NotesAsked) (d : Nat) (pots : List Pot) (ident : Item → I) (root : Dg) : List Paid → Prop where
  | nil : Left H Q N vault signed onTime holds Says Q' d pots ident root []
  | cons (p : Paid) (l : List Paid) (before : Left H Q N vault signed onTime holds Says Q' d pots ident root l) (new : ident p.item ∉ l.map fun q => ident q.item)
      (pays : Pays H Q N vault signed onTime holds Says Q' d pots root p.item p.place p.to p.n) (room : p.item.shared → Room H Q root l p) : Left H Q N vault signed onTime holds Says Q' d pots ident root (p :: l)

/-- A share for which the count has room leaves, whoever was paid before. -/
theorem a_share_leaves (nb : ¬ Broken H Q) {l : List Paid} {p : Paid} {R : List Dg} (before : Left H Q N vault signed onTime holds Says Q' d pots ident root l) (new : ident p.item ∉ l.map fun q => ident q.item)
    (pays : Pays H Q N vault signed onTime holds Says Q' d pots root p.item p.place p.to p.n) (shown : Opens H Q root p.place R) (count : out (places l) p.place + p.n ≤ lamportsOf R) :
    Left H Q N vault signed onTime holds Says Q' d pots ident root (p :: l) := .cons p l before new pays fun _ => room_of_count nb shown count

/-- Paid receipts are a subset of issued receipts. If the earlier payments
fit in the earlier charges, the valuation of all kinds proves the vault has
room for the next one, even if some issued receipts have yet to be used. -/
theorem a_right_leaves (nb : ¬ Broken H Q) {l : List Paid} {p : Paid} {R : List Dg}
    (before : Left H Q N vault signed onTime holds Says Q' d pots ident root l)
    (new : ident p.item ∉ l.map fun q => ident q.item)
    (pays : Pays H Q N vault signed onTime holds Says Q' d pots root p.item p.place p.to p.n)
    (shown : Opens H Q root p.place R) {home : Dg} {kinds : List Dg}
    {price : Dg → FrozenVenueRights.Price} {debt : Dg → Nat}
    {c : StepWindOut.Claim} {cs : List StepWindOut.Claim}
    (run : FrozenVenueRights.Charges H Q root home kinds price debt (c :: cs))
    (nd : kinds.Nodup) (rich : (kinds.map fun k => (price k).worth (debt k)).sum ≤ lamportsOf R)
    (here : p.place = slotOf home) (prior : out (places l) (slotOf home) ≤ StepWindOut.total cs)
    (amount : p.n = c.pay) :
    Left H Q N vault signed onTime holds Says Q' d pots ident root (p :: l) := by
  apply a_share_leaves nb before new pays shown
  have room := run.funded nd rich
  simp only [StepWindOut.total, List.map_cons, List.sum_cons] at room prior
  rw [here, amount]
  omega

#assert_std_axioms a_right_leaves

namespace PublicRight
open StepWindOut.Example FrozenVenueRights.Worked PanZk.Pool.Pool5Spend

-- A depth-zero pool, so its only commitment is the root. The example
-- needs the fields of an opened note, without evaluating a hash.
def words4 : List Word := [1#64, 2#64, 3#64, 4#64]
def coin : List Word := [right.a, 0#64, 0#64, 0#64]
def cm6 := note5Commit coin 6#64 (ownerRoot5 (pkPrf5 words4) words4)
    (List.replicate 4 0#64) [5#64, 6#64, 7#64]
def mark6 : Dg :=
  match note5Nullifier words4 cm6 0#64 words4 with
  | [a, b, c, d] => ⟨a, b, c, d⟩
  | _ => Dg.zero

def six : Input 0 words4 :=
  ⟨cm6, [mark6.a, mark6.b, mark6.c, mark6.d], coin, 6#64,
    ⟨false, words4, words4, coin, 6#64, List.replicate 4 0#64, [5#64, 6#64, 7#64], 0#64,
     rfl, rfl, rfl, rfl, rfl, (fun _ => by decide), (fun h => by cases h), (fun h => by cases h),
     rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => ⟨[], rfl, by simp, rfl, rfl⟩⟩⟩

def pool6 : Pot :=
  ⟨poolKey, 0, words4, ⟨words4, lamports, coin⟩, ⟨[six.note], [], [], [cm6]⟩, []⟩

def queries : NotesAsked := fun t w =>
  (t = pk5Tag ∧ w = words4) ∨ (t = own5Tag ∧ w = pkPrf5 words4 ++ words4) ∨
  (t = note5Tag ∧ w = six.note.block)

def first : Paid := ⟨.share right aliceKey, slotOf venueKey, tag 801, 4⟩
def second : Paid := ⟨.share Dg.zero mark6, slotOf venueKey, tag 802, 6⟩

/-- One frozen account covers both receipts. Use the item itself as the
identifier, with the public owner in one case and a nullifier in the other. -/
theorem both_leave : Left comp asked signerReader (tag 90) (· = tag 11) (fun _ => False)
    (· = tag 70) (fun _ _ => False) queries 0 [pool6] id StepWindOut.Example.root [second, first] := by
  have v := account_opens sound under (e := (wide venueKey, .vk venueAcc)) (.head _)
  dsimp only [enc, venueAcc] at v
  simp only [slot_wide, nar_wide] at v
  have done : Left comp asked signerReader (tag 90) (· = tag 11) (fun _ => False)
      (· = tag 70) (fun _ _ => False) queries 0 [pool6] id StepWindOut.Example.root [first] :=
    a_share_leaves (p := first) sound .nil (by simp) (signedPayment queries [pool6]) v (by decide)
  have own : RightOwner comp asked signerReader (· = tag 11) queries 0 [pool6]
      StepWindOut.Example.root (single mark6) Dg.zero mark6 :=
    .note pool6 (.head _) rfl six
      ⟨.inl ⟨rfl, rfl⟩, .inr (.inl ⟨rfl, rfl⟩), .inr (.inr ⟨rfl, rfl⟩)⟩
      rfl rfl (.head _) (by intro h; cases h) mark6 rfl rfl
  have pay : Pays comp asked signerReader (tag 90) (· = tag 11) (fun _ => False) (· = tag 70) (fun _ _ => False)
      queries 0 [pool6] StepWindOut.Example.root second.item second.place second.to second.n :=
    Pays.right (holds := fun x => x = tag 70) (signed := fun x => x = tag 11) venueKey (tag 70) ⟨tagPlain, 1#64, 0#64, 0#64⟩ Dg.zero Dg.zero
      ⟨1#64, 10#64, 0#64, 0#64⟩ Dg.zero mark6 _ rfl v (.inl rfl) rfl (single mark6) 0 4 10
      (singleOK mark6) own (.dealer 1 1) (by decide) (by decide)
  refine a_right_leaves (p := second) sound done ?_ pay v (charged mark6) (List.pairwise_singleton _ _)
    (by decide) rfl (by decide) rfl
  simp only [List.map_cons, List.map_nil, List.mem_singleton, id_eq, first, second, Item.share.injEq]
  exact fun h => (by decide : Dg.zero ≠ right) h.1

#assert_std_axioms both_leave
end PublicRight

/-! ## Nobody is paid out of what is another's -/

/-- What left the pot of `k`. -/
def inPot (k : Dg) (p : Paid) : Option Within :=
  match p.item with
  | .pot j i => if j = k then some i else none
  | _ => none
def gone (k : Dg) (l : List Paid) : Gone := ⟨l.filterMap (inPot k), out (places l) (slotOf k)⟩

/-- **The account of private notes is no item**: whatever is shown, its record gives no receipt for the account itself. -/
theorem a_pot_is_no_item {s : L2State} {P : Pot} (h : P.In H Q N holds Q' d s) {e : Key × Account} (here : e ∈ s.accounts) (key : nar e.1 = P.key) (slots : s.accounts.Pairwise fun a b => slot a.1 ≠ slot b.1) {to : Dg} {n : Nat} :
    ¬ Shows H Q N vault signed onTime (enc e.1 e.2) to n := by
  obtain ⟨f, hf, kf, w, ew, -, unread, -⟩ := h.there
  obtain rfl := one_at_place slots hf here (by simp only [slot, kf, key])
  obtain ⟨m, fl, pt, r, keyed, -⟩ := keyed_vk f.1 w
  rw [ew, r]
  exact unread.shows keyed

/-- What holds of the ledger behind the vault after some payments. -/
structure Fine (holds : Dg → Prop) (Q' : NotesAsked) (d : Nat) (pots : List Pot) (s : L2State) (l : List Paid) : Prop where
  cover : ∀ P ∈ pots, ∃ L, Stands Q' d P.scope P.market P.notes P.waits P.port (gone P.key l) L
  others : ∀ e ∈ s.accounts, (∀ P ∈ pots, P.key ≠ nar e.1) → out (places l) (slot e.1) = 0 ∨ (itemOf (enc e.1 e.2) ∈ l.map (·.item) ∧ out (places l) (slot e.1) ≤ lam e.2) ∨
    ((∃ w, e.2 = .vk w ∧ holds (nar w.vk)) ∧ out (places l) (slot e.1) ≤ lam e.2)
  there : ∀ p ∈ l, ∃ e ∈ s.accounts, slot e.1 = p.place

theorem gone_elsewhere {k : Dg} {p : Paid} {l : List Paid} (other : p.place ≠ slotOf k) (no : inPot k p = none) : gone k (p :: l) = gone k l := by
  simp only [gone, List.filterMap_cons, no, places, List.map_cons, out, other, ite_false, Nat.zero_add]

/-- A payment out of an account that is one item. -/
theorem Fine.item {s : L2State} (good : GoodLedger s.accounts) {l : List Paid} (h : Fine holds Q' d pots s l) {p : Paid} {e : Key × Account} (here : e ∈ s.accounts)
    (place : slot e.1 = p.place) (item : p.item = itemOf (enc e.1 e.2)) (own : ∀ k, inPot k p = none) (apart : ∀ P ∈ pots, P.key ≠ nar e.1) (new : p.item ∉ l.map (·.item)) (one : ∀ w, e.2 = .vk w → ¬ holds (nar w.vk)) (fits : p.n ≤ lam e.2) : Fine holds Q' d pots s (p :: l) := by
  refine ⟨fun P m => ?_, fun f hf no => ?_, fun q m => ?_⟩
  · rw [gone_elsewhere (fun e' => apart P m (slotOf_inj (e'.symm.trans place.symm))) (own _)]; exact h.cover P m
  · by_cases q : slot e.1 = slot f.1
    · obtain rfl := one_at_place good.slots here hf q
      right; left
      rcases h.others e here apart with z | z | ⟨⟨w, ew, hw⟩, -⟩
      · refine ⟨by rw [← item]; exact List.mem_cons_self, ?_⟩
        simp only [places, List.map_cons, out, ← place, ite_true] at z ⊢; omega
      · exact absurd (item ▸ z.1) new
      · exact absurd hw (one w ew)
    · have o : out (places (p :: l)) (slot f.1) = out (places l) (slot f.1) := by simp only [places, List.map_cons, out, ← place, q, ite_false, Nat.zero_add]
      rw [o]
      exact (h.others f hf no).imp id (Or.imp (fun z => ⟨List.mem_cons_of_mem _ z.1, z.2⟩) id)
  · rcases List.mem_cons.1 m with rfl | m
    · exact ⟨e, here, place⟩
    · exact h.there q m

/-- **A payment out of an account that holds for others**: its record is under the root, it is of a key that nobody opens as its own (`holds`), and it has the lamports beside those of the shares before (`Room`). Whose the share is, and by what it
is shown, is each kind's to say: whatever is paid out of such an account, for whatever reason, keeps `Fine`. -/
theorem Fine.share (nb : ¬ Broken H Q) {s : L2State} (good : GoodLedger s.accounts) (within : LedgerIn H Q s.accounts) (asked : RootIn H Q s) (r : root = rootOf H s) (hp : ∀ P ∈ pots, P.In H Q N holds Q' d s) {l : List Paid}
    (f : Fine holds Q' d pots s l) {p : Paid} {i x m fl cm pt : Dg} (here : p.place = slotOf i) (inst : Opens H Q root (slotOf i) [i, x, m, fl, cm, pt]) (keyed : Keyed m) (holder : holds x) (own : ∀ k, inPot k p = none) (room : Room H Q root l p) :
    Fine holds Q' d pots s (p :: l) := by
  obtain ⟨e, he, ps, eq⟩ := opens_state nb good within asked (r ▸ inst)
  have at_ : slot e.1 = p.place := ps.trans here.symm
  obtain ⟨w, ew, hw⟩ : ∃ w, e.2 = .vk w ∧ nar w.vk = x := by
    rcases e with ⟨j, a⟩
    have tagged {y : Dg} (t : y.a = 1#64 ∨ y.a = 2#64 ∨ y.a = 3#64) : ¬ Keyed y := by rintro (u | u) <;> rw [u] at t <;> exact absurd t (by decide)
    cases a with
    | svm l t y => cases t with
      | none => simp only [enc, List.cons.injEq] at eq; rw [← eq.2.2.1] at keyed; exact absurd keyed (tagged (.inl rfl))
      | some t => obtain ⟨_, _⟩ := t; simp only [enc, List.cons.injEq] at eq; rw [← eq.2.2.1] at keyed; exact absurd keyed (tagged (.inr (.inl rfl)))
    | mint l a n y => simp only [enc, List.cons.injEq] at eq; rw [← eq.2.2.1] at keyed; exact absurd keyed (tagged (.inr (.inr rfl)))
    | vk w => simp only [enc, List.cons.injEq] at eq; exact ⟨w, rfl, eq.2.1⟩
  have fit : out (places l) p.place + p.n ≤ lam e.2 := by
    have t := room _ (by rw [here]; exact inst)
    rw [← eq, lamportsOf_enc (good.accounts e he)] at t; exact t
  refine ⟨fun P m => ?_, fun g hg no => ?_, fun q m => ?_⟩
  · rw [gone_elsewhere (fun e' => ?_) (own _)]
    · exact f.cover P m
    · obtain ⟨g, hg, kg, w', ew', -, -, no⟩ := (hp P m).there
      obtain rfl := one_at_place good.slots hg he (by rw [at_]; exact (by simp only [slot, kg] : slot g.1 = slotOf P.key).trans e'.symm)
      rw [ew] at ew'; cases ew'
      exact no (hw ▸ holder)
  · by_cases same : slot e.1 = slot g.1
    · obtain rfl := one_at_place good.slots he hg same
      refine .inr (.inr ⟨⟨w, ew, hw ▸ holder⟩, ?_⟩)
      simp only [places, List.map_cons, out, at_, ite_true] at fit ⊢; omega
    · have o : out (places (p :: l)) (slot g.1) = out (places l) (slot g.1) := by simp only [places, List.map_cons, out, ← at_, same, ite_false, Nat.zero_add]
      rw [o]
      exact (f.others g hg no).imp id (Or.imp (fun z => ⟨List.mem_cons_of_mem _ z.1, z.2⟩) id)
  · rcases List.mem_cons.1 m with rfl | m
    · exact ⟨e, he, at_⟩
    · exact f.there q m

theorem one_pot : ∀ {pots : List Pot}, (pots.map (·.key)).Nodup → ∀ {P R : Pot}, P ∈ pots → R ∈ pots → P.key = R.key → P = R
  | X :: l, k, P, R, hP, hR, e => by
    simp only [List.map_cons, List.nodup_cons] at k
    rcases List.mem_cons.1 hP with rfl | p <;> rcases List.mem_cons.1 hR with rfl | q
    · rfl
    · exact absurd (e ▸ List.mem_map_of_mem (f := Pot.key) q) k.1
    · exact absurd (e ▸ List.mem_map_of_mem (f := Pot.key) p) k.1
    · exact one_pot k.2 p q e

/-- **Every payment is out of its own account's lamports**: the pots cover what is in them yet, and an account that is one item was paid once and no more than it has. -/
theorem left_is_fine (nb : ¬ Broken H Q) {s : L2State} (good : GoodLedger s.accounts) (within : LedgerIn H Q s.accounts) (asked : RootIn H Q s) (r : root = rootOf H s) (hp : ∀ P ∈ pots, P.In H Q N holds Q' d s)
    (keys : (pots.map (·.key)).Nodup) (apart : ∀ x, holds x → Unread H Q N x) {l : List Paid} (h : Left H Q N vault signed onTime holds Says Q' d pots ident root l) : Fine holds Q' d pots s l ∨ ∃ P ∈ pots, P.Broken Q' d := by
  induction h with
  | nil => exact .inl ⟨fun P m => ⟨_, stands_at_the_freeze (hp P m).good (hp P m).covered⟩, fun e _ _ => .inl rfl, fun p m => by cases m⟩
  | cons p l _ new pays room ih =>
    rcases ih with f | br
    rotate_left; · exact .inr br
    have new : p.item ∉ l.map (·.item) := fun m => new (by obtain ⟨q, hq, e⟩ := List.mem_map.1 m; exact List.mem_map.2 ⟨q, hq, by rw [e]⟩)
    obtain ⟨item, place, to, n⟩ := p
    cases pays with
    | account k x m a b c _ _ opens shows_ some_ fits =>
      obtain ⟨e, he, ps, q⟩ := opens_state nb good within asked (r ▸ opens)
      have ke : nar e.1 = k := slotOf_inj ps
      refine .inl (f.item good he ps ?_ (fun _ => rfl) (fun P mP eq => ?_) new (fun w ew hw => ?_) ?_)
      · obtain ⟨_, _, _, _, _, _, e', i⟩ := shows_.item
        rw [q, i]; cases e'; rfl
      · exact a_pot_is_no_item (hp P mP) he eq.symm good.slots (q ▸ shows_)
      · obtain ⟨m', fl, pt, r', keyed, -⟩ := keyed_vk e.1 w
        exact (apart _ hw).shows keyed (by rw [← r', ← ew, q]; exact shows_)
      · rw [← q, lamportsOf_enc (good.accounts e he)] at fits; exact fits
    | agent _ _ _ _ _ _ _ _ _ _ _ here inst keyed holder _ =>
      exact .inl (f.share nb good within asked r hp here inst keyed holder (fun _ => rfl) (room trivial))
    | house _ _ _ _ _ _ _ _ _ _ _ _ here inst keyed holder _ _ _ _ =>
      exact .inl (f.share nb good within asked r hp here inst keyed holder (fun _ => rfl) (room trivial))
    | bounty _ _ _ _ _ _ _ _ here inst keyed holder _ _ =>
      exact .inl (f.share nb good within asked r hp here inst keyed holder (fun _ => rfl) (room trivial))
    | channel _ _ _ _ _ _ _ _ _ _ _ here inst keyed holder _ _ _ _ _ =>
      exact .inl (f.share nb good within asked r hp here inst keyed holder (fun _ => rfl) (room trivial))
    | basket _ _ _ _ _ _ _ _ _ _ _ _ here inst keyed holder _ _ =>
      exact .inl (f.share nb good within asked r hp here inst keyed holder (fun _ => rfl) (room trivial))
    | range _ _ _ _ _ _ _ _ _ _ _ _ here inst keyed holder _ _ _ =>
      exact .inl (f.share nb good within asked r hp here inst keyed holder (fun _ => rfl) (room trivial))
    | maker _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ here inst keyed holder _ _ _ _ =>
      exact .inl (f.share nb good within asked r hp here inst keyed holder (fun _ => rfl) (room trivial))
    | guest k x _ l' _ opens down some_ =>
      obtain ⟨e, he, ps, q⟩ := opens_state nb good within asked (r ▸ opens)
      refine .inl (f.item good he ps ?_ (fun _ => rfl) (fun P mP eq => ?_) new (fun w ew hw => ?_) ?_)
      · rw [q]; exact (ite_eq_left ⟨rfl, down⟩).symm
      · obtain ⟨g, hg, kg, w, ew, -⟩ := (hp P mP).there
        obtain rfl := one_at_place good.slots hg he (by simp only [slot, kg, eq])
        obtain ⟨m, fl, pt, r', keyed, -⟩ := keyed_vk g.1 w
        rw [ew, r'] at q
        simp only [List.cons.injEq] at q
        rw [q.2.2.1] at keyed; exact not_keyed _ keyed
      · obtain ⟨m, fl, pt, r', keyed, -⟩ := keyed_vk e.1 w
        rw [ew, r'] at q
        simp only [List.cons.injEq] at q
        rw [q.2.2.1] at keyed; exact not_keyed _ keyed
      · have t := lamportsOf_enc (k := e.1) (good.accounts e he)
        rw [q] at t; simp only [lamportsOf, true_or, ite_true] at t; show l'.toNat ≤ _; omega
    | share i x m fl cm pt nm st k _ us q R _ here _ inst keyed holder nested opens shows_ some_ fits =>
      exact .inl (f.share nb good within asked r hp here inst keyed holder (fun _ => rfl) (room trivial))
    | came i x m fl cm pt nm st k away y _ l₀ l us q _ here inst keyed holder =>
      exact .inl (f.share nb good within asked r hp here inst keyed holder (fun _ => rfl) (room trivial))
    | right i x m fl cm pt nm k _ here inst keyed holder c used retired debt counts owner price quoted rich =>
      exact .inl (f.share nb good within asked r hp here inst keyed holder (fun _ => rfl) (room trivial))
    | partition i m fl pt nf _ p _ _ here inst keyed holder proof =>
      exact .inl (f.share nb good within asked r hp here inst keyed holder (fun _ => rfl) (room trivial))
    | port i t s nonce slot pt n holder checked =>
      exact .inl (f.share nb good within asked r hp rfl checked.opens (.inl rfl) holder (fun _ => rfl) (room trivial))
    | programLeg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ here inst keyed holder _ _ =>
      exact .inl (f.share nb good within asked r hp here inst keyed holder (fun _ => rfl) (room trivial))
    | pot P mP i _ here _ _ pays some_ =>
      replace here : place = slotOf P.key := here
      obtain ⟨L, st⟩ := f.cover P mP
      have hP := hp P mP
      have fresh : i ∉ (gone P.key l).items := fun m => by
        obtain ⟨q, hq, e⟩ := List.mem_filterMap.1 m
        refine new (List.mem_map.2 ⟨q, hq, ?_⟩)
        unfold inPot at e
        split at e
        · rename_i j i' eq
          split at e
          · rename_i jk; rw [eq, jk, Option.some.inj e]
          · cases e
        · cases e
      have next : (∃ G L, leaves P.port (gone P.key l) i n = some G ∧ Stands Q' d P.scope P.market P.notes P.waits P.port G L) ∨ P.Broken Q' d := by
        cases pays with
        | note x hashed asset known unspent =>
          rcases a_note_leaves_whole st hashed asset known unspent fresh with ⟨G, L', a, b⟩ | br
          · exact .inl ⟨G, L', a, b⟩
          · exact .inr (.inl ⟨x, br⟩)
        | leg x waits out' binding w sat =>
          rcases a_pending_order_leaves_with_its_fill hP.market st hP.once waits (hP.shaped x waits) fresh sat with ⟨G, a, -, b, -⟩ | br
          · exact .inl ⟨G, L, a, b⟩
          · exact .inr (.inr ⟨x, waits, br⟩)
      rcases next with ⟨G, L', t, st'⟩ | br
      rotate_left; · exact .inr ⟨P, mP, br⟩
      obtain ⟨e, he, ke, -⟩ := hP.there
      have eG : gone P.key (⟨.pot P.key i, place, to, n⟩ :: l) = G := by
        unfold leaves at t
        split at t
        · rw [← Option.some.inj t]
          simp only [gone, List.filterMap_cons, inPot, ite_true, places, List.map_cons, out, here, Gone.mk.injEq, true_and]; omega
        · cases t
      refine .inl ⟨fun P₂ m₂ => ?_, fun g hg no => ?_, fun q m => ?_⟩
      · by_cases same : P₂.key = P.key
        · obtain rfl := one_pot keys m₂ mP same
          exact ⟨L', eG ▸ st'⟩
        · rw [gone_elsewhere (fun e' => same (slotOf_inj (here.symm.trans e')).symm) (by simp only [inPot, ite_eq_right_iff, reduceCtorEq, imp_false]; exact fun h => same h.symm)]
          exact f.cover P₂ m₂
      · have o : place ≠ slot g.1 := fun e' => no P mP (slotOf_inj (here.symm.trans e'))
        have o : out (places (⟨.pot P.key i, place, to, n⟩ :: l)) (slot g.1) = out (places l) (slot g.1) := by simp only [places, List.map_cons, out, o, ite_false, Nat.zero_add]
        rw [o]
        exact (f.others g hg no).imp id (Or.imp (fun z => ⟨List.mem_cons_of_mem _ z.1, z.2⟩) id)
      · rcases List.mem_cons.1 m with rfl | m
        · exact ⟨e, he, by show slot e.1 = place; rw [here, slot, ke]⟩
        · exact f.there q m

/-- No account was paid more than it has. -/
theorem Fine.low {s : L2State} (slots : s.accounts.Pairwise fun a b => slot a.1 ≠ slot b.1) (hp : ∀ P ∈ pots, P.In H Q N holds Q' d s) {l : List Paid} (h : Fine holds Q' d pots s l) : ∀ e ∈ s.accounts, out (places l) (slot e.1) ≤ lam e.2 := by
  intro e he
  by_cases c : ∀ P ∈ pots, P.key ≠ nar e.1
  · rcases h.others e he c with z | z | z
    · omega
    · exact z.2
    · exact z.2
  · simp only [Classical.not_forall, Classical.not_not] at c
    obtain ⟨P, m, k⟩ := c
    obtain ⟨L, st⟩ := h.cover P m
    obtain ⟨f, hf, kf, _, _, port, -⟩ := (hp P m).there
    obtain rfl := one_at_place slots hf he (by simp only [slot, kf, k])
    have w := st.worth
    simp only [gone, k] at w
    show out (places l) (slotOf (nar f.1)) ≤ _
    omega

theorem paid_is_out {s : L2State} (slots : s.accounts.Pairwise fun a b => slot a.1 ≠ slot b.1) {l : List Paid} (there : ∀ p ∈ l, ∃ e ∈ s.accounts, slot e.1 = p.place) : paidOut l = outOf s.accounts (places l) := by
  induction l with
  | nil => exact (outOf_nil _).symm
  | cons p l ih =>
    obtain ⟨e, he, q⟩ := there p List.mem_cons_self
    have := outOf_cons (n := p.n) (m := places l) slots he
    have i := ih fun p m => there p (List.mem_cons_of_mem _ m)
    simp only [paidOut, places, List.map_cons, List.sum_cons] at i this ⊢
    rw [← q, this]; omega

/-! ## The vault -/

/-- What a vault of seven instructions keeps of its lamports, without its rent: the entries of its queue and how many batches took in; the settled exits; the settled root; the reserve, from which a settlement sets the lamports of
its exits aside (`Clean.clean_vault_sol_reserve_accounting_sound`); what was claimed and given back; and what it paid on receipts. -/
structure Vault7 where
  deposits : List (Dg × Nat)
  inbox : Nat
  exits : List (Dg × Nat)
  root : Dg
  reserve : Nat
  frozen : Bool
  claimed : List Nat
  reclaimed : List Nat
  paid : List Paid

/-- The same as `WindOut` has it, for what a settlement leaves true of the ledger (`Under`). -/
def Vault7.book (v : Vault7) : Vault := ⟨v.deposits, v.inbox, v.exits, v.root, 0, 0, 0, v.frozen, v.claimed, v.reclaimed, [], [], 0, []⟩

/-- One instruction, with whom it pays. When a vault may be frozen, and what a settlement asks beside, are not said here. -/
inductive Moves7 (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (signed : Dg → Prop) (onTime : Word → Prop) (holds : Dg → Prop) (Says : Dg → (Nat → Word) → Prop) (Q' : NotesAsked) (d : Nat) (pots : List Pot) (ident : Item → I) : Vault7 → List (Dg × Nat) → Vault7 → Prop where
  | enqueue (v : Vault7) (back : Dg) (n : Nat) (live : v.frozen = false) : Moves7 H Q N vault signed onTime holds Says Q' d pots ident v [] { v with deposits := v.deposits ++ [(back, n)], reserve := v.reserve + n }
  | settle (v : Vault7) (inbox' : Nat) (es : List (Dg × Nat)) (root' : Dg) (live : v.frozen = false) (on : v.inbox ≤ inbox') (recorded : inbox' ≤ v.deposits.length) (rich : amt es ≤ v.reserve) :
      Moves7 H Q N vault signed onTime holds Says Q' d pots ident v [] { v with inbox := inbox', exits := v.exits ++ es, root := root', reserve := v.reserve - amt es }
  | claim (v : Vault7) (i : Nat) (to : Dg) (n : Nat) (is : v.exits[i]? = some (to, n)) (fresh : i ∉ v.claimed) : Moves7 H Q N vault signed onTime holds Says Q' d pots ident v [(to, n)] { v with claimed := i :: v.claimed }
  | freeze (v : Vault7) (live : v.frozen = false) : Moves7 H Q N vault signed onTime holds Says Q' d pots ident v [] { v with frozen := true }
  | reclaim (v : Vault7) (i : Nat) (to : Dg) (n : Nat) (frozen : v.frozen = true) (untaken : v.inbox ≤ i) (is : v.deposits[i]? = some (to, n)) (fresh : i ∉ v.reclaimed) (rich : n ≤ v.reserve) :
      Moves7 H Q N vault signed onTime holds Says Q' d pots ident v [(to, n)] { v with reclaimed := i :: v.reclaimed, reserve := v.reserve - n }
  | escape (v : Vault7) (p : Paid) (frozen : v.frozen = true) (new : ident p.item ∉ v.paid.map fun q => ident q.item) (pays : Pays H Q N vault signed onTime holds Says Q' d pots v.root p.item p.place p.to p.n) (room : p.item.shared → Room H Q v.root v.paid p) (rich : p.n ≤ v.reserve) :
      Moves7 H Q N vault signed onTime holds Says Q' d pots ident v [(p.to, p.n)] { v with paid := p :: v.paid, reserve := v.reserve - p.n }

inductive Reached7 (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (signed : Dg → Prop) (onTime : Word → Prop) (holds : Dg → Prop) (Says : Dg → (Nat → Word) → Prop) (Q' : NotesAsked) (d : Nat) (pots : List Pot) (ident : Item → I) : Vault7 → Prop where
  | opened (root : Dg) : Reached7 H Q N vault signed onTime holds Says Q' d pots ident ⟨[], 0, [], root, 0, false, [], [], []⟩
  | then_ {v v' : Vault7} {ps : List (Dg × Nat)} (h : Reached7 H Q N vault signed onTime holds Says Q' d pots ident v) (m : Moves7 H Q N vault signed onTime holds Says Q' d pots ident v ps v') : Reached7 H Q N vault signed onTime holds Says Q' d pots ident v'

/-- What every instruction keeps. -/
structure Kept7 (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (signed : Dg → Prop) (onTime : Word → Prop) (holds : Dg → Prop) (Says : Dg → (Nat → Word) → Prop) (Q' : NotesAsked) (d : Nat) (pots : List Pot) (ident : Item → I) (v : Vault7) : Prop where
  sum : v.reserve + amt v.exits + Book.gone (v.deposits.drop v.inbox) v.inbox v.reclaimed + paidOut v.paid = amt v.deposits
  inbox : v.inbox ≤ v.deposits.length
  live : v.frozen = false → v.reclaimed = [] ∧ v.paid = []
  left : Left H Q N vault signed onTime holds Says Q' d pots ident v.root v.paid

theorem reached_kept7 {v : Vault7} (h : Reached7 H Q N vault signed onTime holds Says Q' d pots ident v) : Kept7 H Q N vault signed onTime holds Says Q' d pots ident v := by
  induction h with
  | opened root => exact ⟨rfl, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩, .nil⟩
  | then_ _ m k =>
    cases m with
    | enqueue back n live =>
      obtain ⟨r, e⟩ := k.live live
      have s := k.sum
      refine ⟨?_, by have := k.inbox; simp only [List.length_append]; omega, fun _ => ⟨r, e⟩, k.left⟩
      simp only [r, gone_nil, amt_append] at s ⊢
      have : amt [(back, n)] = n := by simp [amt]
      omega
    | settle inbox' es root' live on recorded rich =>
      obtain ⟨r, e⟩ := k.live live
      have s := k.sum
      refine ⟨?_, recorded, fun _ => ⟨r, e⟩, by simp only [e]; exact .nil⟩
      simp only [r, gone_nil, amt_append] at s ⊢; omega
    | claim i to n is fresh => exact ⟨k.sum, k.inbox, k.live, k.left⟩
    | freeze live => exact ⟨k.sum, k.inbox, fun q => (by cases q), k.left⟩
    | reclaim i to n frozen untaken is fresh rich =>
      have s := k.sum
      have g := gone_cons fresh (_ : List (Dg × Nat)) _ untaken (by rw [List.getElem?_drop, Nat.add_sub_cancel' untaken]; exact is)
      refine ⟨?_, k.inbox, fun q => absurd (frozen.symm.trans q) (by decide), k.left⟩
      simp only at s ⊢; omega
    | escape p frozen new pays room rich =>
      have s := k.sum
      refine ⟨?_, k.inbox, fun q => absurd (frozen.symm.trans q) (by decide), .cons p _ k.left new pays room⟩
      simp only [paidOut, List.map_cons, List.sum_cons] at s ⊢; omega

/-- What `Under` says of the ledger's lamports. -/
theorem all_lamports {v : Vault7} {s : L2State} (u : Under H Q v.book s) :
    net (SolanaSquared.held s.accounts) native + amt v.exits ≤ amt (v.deposits.take v.inbox) := by
  have b := u.backed
  have w := u.vault
  unfold Backed supply at b
  simp only [ite_true] at b
  simp only [Vault.taken, Vault7.book] at w
  omega

/-- **A frozen vault covers every item.** Whatever it paid, on receipts of every kind, for entries given back and for exits claimed: no account was paid more than it has, and the reserve, which the lamports of settled exits are not in, is
at least the entries that no batch took and nobody took back, and what every account still has, together. So all that the kinds can take is at most what the vault holds beside its queue and its exits. -/
theorem frozen_vault_covers_every_item (nb : ¬ Broken H Q) {v : Vault7} (h : Reached7 H Q N vault signed onTime holds Says Q' d pots ident v) {s : L2State} (u : Under H Q v.book s) (hp : ∀ P ∈ pots, P.In H Q N holds Q' d s)
    (keys : (pots.map (·.key)).Nodup) (apart : ∀ x, holds x → Unread H Q N x) :
    ((∀ e ∈ s.accounts, out (places v.paid) (slot e.1) ≤ lam e.2) ∧ still (v.deposits.drop v.inbox) v.inbox v.reclaimed + stays s.accounts (places v.paid) ≤ v.reserve) ∨ ∃ P ∈ pots, P.Broken Q' d := by
  have k := reached_kept7 h
  rcases left_is_fine nb u.good.ledger u.within.ledger u.asked u.root hp keys apart k.left with f | br
  rotate_left; · exact .inr br
  have low := f.low u.good.ledger.slots hp
  refine .inl ⟨low, ?_⟩
  have a := outOf_stays u.good.ledger.accounts low
  have b := paid_is_out u.good.ledger.slots f.there
  have c := all_lamports u
  have g := gone_still (v.deposits.drop v.inbox) v.inbox v.reclaimed
  have t := amt_take_drop v.deposits v.inbox
  have sm := k.sum
  omega

/-- **Whoever was not paid can be**, whoever was before: an item for which there is a receipt, that was not paid, is paid all of it, unless another item that was paid has its id. A share asks beside that its holding account has room for it. Nobody is asked but its holder. -/
theorem whoever_was_not_paid_can_be (nb : ¬ Broken H Q) {v : Vault7} (h : Reached7 H Q N vault signed onTime holds Says Q' d pots ident v) (f : v.frozen = true) {s : L2State} (u : Under H Q v.book s)
    (hp : ∀ P ∈ pots, P.In H Q N holds Q' d s) (keys : (pots.map (·.key)).Nodup) (apart : ∀ x, holds x → Unread H Q N x) {i : Item} {place : Nat} {to : Dg} {n : Nat} (pays : Pays H Q N vault signed onTime holds Says Q' d pots v.root i place to n) (new : i ∉ v.paid.map (·.item))
    (room : i.shared → Room H Q v.root v.paid ⟨i, place, to, n⟩) :
    (∃ v', Moves7 H Q N vault signed onTime holds Says Q' d pots ident v [(to, n)] v' ∧ v'.frozen = true ∧ v'.root = v.root ∧ i ∈ v'.paid.map (·.item)) ∨
      (∃ q ∈ v.paid, q.item ≠ i ∧ ident q.item = ident i) ∨ ∃ P ∈ pots, P.Broken Q' d := by
  by_cases c : ident i ∈ v.paid.map fun q => ident q.item
  · obtain ⟨q, hq, e⟩ := List.mem_map.1 c
    exact .inr (.inl ⟨q, hq, fun e' => new (List.mem_map.2 ⟨q, hq, e'⟩), e⟩)
  have k := reached_kept7 h
  rcases left_is_fine nb u.good.ledger u.within.ledger u.asked u.root hp keys apart (.cons ⟨i, place, to, n⟩ _ k.left c pays room) with fine | br
  rotate_left; · exact .inr (.inr br)
  have low := fine.low u.good.ledger.slots hp
  have a := outOf_stays u.good.ledger.accounts low
  have b := paid_is_out u.good.ledger.slots fine.there
  have cc := all_lamports u
  have g := gone_still (v.deposits.drop v.inbox) v.inbox v.reclaimed
  have t := amt_take_drop v.deposits v.inbox
  have sm := k.sum
  have e : paidOut (⟨i, place, to, n⟩ :: v.paid) = n + paidOut v.paid := by simp [paidOut]
  exact .inl ⟨_, .escape v ⟨i, place, to, n⟩ f c pays room (by show n ≤ v.reserve; omega), f, rfl, List.mem_cons_self⟩

/-- **An item is paid once**, whoever is named and however much, and whatever the vault did between. -/
theorem no_item_is_paid_twice {v : Vault7} (h : Reached7 H Q N vault signed onTime holds Says Q' d pots ident v) : (v.paid.map (·.item)).Nodup := by
  have l := (reached_kept7 h).left
  generalize v.paid = l' at l
  induction l with
  | nil => exact List.nodup_nil
  | cons p l _ new _ _ ih =>
    refine List.nodup_cons.2 ⟨fun m => new ?_, ih⟩
    obtain ⟨q, hq, e⟩ := List.mem_map.1 m
    exact List.mem_map.2 ⟨q, hq, by rw [e]⟩

/-! ## What holders can present -/

variable {cfg : Config}

theorem opens_here (nb : ¬ Broken H Q) {v : Vault7} {s : L2State} (u : Under H Q v.book s) {e : Key × Account} (m : e ∈ s.accounts) : Opens H Q v.root (slotOf (nar e.1)) (enc e.1 e.2) := account_opens nb u m

/-- The owner recorded in a live SPL account receives its entire lamport balance.
The quantity of tokens is a different word and never contributes to the payment. -/
theorem a_token_owner_leaves (nb : ¬ Broken H Q) {v : Vault7} {s : L2State} (u : Under H Q v.book s)
    {k : Key} {l qty : Nat} {asset : Word} {a : TokenData}
    (here : (k, .svm l (some (asset, qty)) (wide (a.digest (keccakPerm 24)))) ∈ s.accounts)
    (some_ : 0 < l) (live : a.Live) (sig : signed a.owner) :
    Pays H Q N vault signed onTime holds Says Q' d pots v.root (.account (nar k)) (slotOf (nar k)) a.owner l := by
  have small : l < lim := by have g := u.good.ledger.accounts _ here; cases g; assumption
  have o := opens_here nb u here
  simp only [enc, nar_wide] at o
  have n : (w64 l).toNat = l := lim_word small
  have t := Shows.token (H := H) (Q := Q) (N := N) (vault := vault) (onTime := onTime) (nar k) a (w64 l) asset (w64 qty) live sig
  rw [n] at t
  exact .account _ _ _ _ _ _ a.owner l o t some_ (by simp [lamportsOf, n])

/-- **A Solana key has its lamports, wherever it says.** -/
theorem a_solana_key_leaves (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg) {v : Vault7} {s : L2State} (u : Under H Q v.book s) {k : Key} {l : Nat} (here : (k, .svm l none cfg.empty) ∈ s.accounts) (some_ : 0 < l) (sig : signed (nar k)) (to : Dg) :
    Pays H Q N vault signed onTime holds Says Q' d pots v.root (.account (nar k)) (slotOf (nar k)) to l := by
  have small : l < lim := by have g := u.good.ledger.accounts _ here; cases g; assumption
  have o := opens_here nb u here
  have r : enc k (.svm l none cfg.empty) = [nar k, emptyData, ⟨1#64, w64 l, 0#64, 0#64⟩, Dg.zero, Dg.zero, Dg.zero] := by simp only [enc, bc.empty, nar_wide]
  have n : (w64 l).toNat = l := lim_word small
  simp only [r] at o
  have t := Shows.itself (H := H) (Q := Q) (N := N) (vault := vault) (onTime := onTime) (nar k) to (w64 l) sig
  rw [n] at t
  exact .account _ _ _ _ _ _ to l o t some_ (by simp [lamportsOf, n])

/-- **A Solana key that also holds a bridged token still has its lamports, wherever it says.** -/
theorem a_solana_key_with_token_leaves (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg) {v : Vault7} {s : L2State} (u : Under H Q v.book s) {k : Key} {l m : Nat} {a : Asset}
    (here : (k, .svm l (some (a, m)) cfg.empty) ∈ s.accounts) (some_ : 0 < l) (sig : signed (nar k)) (to : Dg) :
    Pays H Q N vault signed onTime holds Says Q' d pots v.root (.account (nar k)) (slotOf (nar k)) to l := by
  have small : l < lim := by have g := u.good.ledger.accounts _ here; cases g; assumption
  have o := opens_here nb u here
  have r : enc k (.svm l (some (a, m)) cfg.empty) = [nar k, emptyData, ⟨2#64, w64 l, a, w64 m⟩, Dg.zero, Dg.zero, Dg.zero] := by simp only [enc, bc.empty, nar_wide]
  have n : (w64 l).toNat = l := lim_word small
  simp only [r] at o
  have t := Shows.itselfWithToken (H := H) (Q := Q) (N := N) (vault := vault) (onTime := onTime) (nar k) to (w64 l) a (w64 m) sig
  rw [n] at t
  exact .account _ _ _ _ _ _ to l o t some_ (by simp [lamportsOf, n])

/-- **An account of a key leaves whole by what its key signs**: the Ed25519 key, or the last of its one-time keys. -/
theorem a_key_leaves (nb : ¬ Broken H Q) {v : Vault7} {s : L2State} (u : Under H Q v.book s) {k : Key} {w : VkAccount} (here : (k, .vk w) ∈ s.accounts) (some_ : 0 < lam (.vk w)) {to : Dg}
    (signs : KeySigns H Q N (nar w.vk) (consentFor H vault (nar k) to)) : Pays H Q N vault signed onTime holds Says Q' d pots v.root (.account (nar k)) (slotOf (nar k)) to (lam (.vk w)) := by
  have o := opens_here nb u here
  have all := lamportsOf_enc (k := k) (u.good.ledger.accounts _ here)
  obtain ⟨m, fl, pt, r, keyed, -⟩ := keyed_vk k w
  simp only [r] at o all
  refine .account _ _ _ _ _ _ to _ o ?_ some_ (by rw [all]; exact Nat.le_refl _)
  rcases signs with ⟨pk, e, made, sig⟩ | ⟨ps, path, sig⟩
  · rw [e] at all ⊢
    have t := Takes.signer (H := H) (Q := Q) _ m fl (nar w.commitment) pt to 0 pk keyed made sig
    rw [all] at t; exact .whole _ _ _ _ _ _ _ (.signer pk) _ keyed trivial t
  · have t := Takes.oneTime (N := N) (nar k) _ m fl (nar w.commitment) pt to 0 ps path keyed sig
    rw [all] at t; exact .whole _ _ _ _ _ _ _ (.oneTime ps path) _ keyed trivial t

/-- **An account under a proof key leaves by its proofs**, with as much as they release: all that it has, where its floor lets it. -/
theorem an_account_leaves_by_its_proofs (nb : ¬ Broken H Q) {v : Vault7} {s : L2State} (u : Under H Q v.book s) {k : Key} {w : VkAccount} (here : (k, .vk w) ∈ s.accounts) {to : Dg} {n : Nat} (some_ : 0 < n) (fits : n ≤ lam (.vk w))
    (legs : Legs H N vault (nar k) (nar w.vk) to onTime (nar w.commitment) (w64 w.nonce) n) : Pays H Q N vault signed onTime holds Says Q' d pots v.root (.account (nar k)) (slotOf (nar k)) to n := by
  have o := opens_here nb u here
  have all := lamportsOf_enc (k := k) (u.good.ledger.accounts _ here)
  obtain ⟨m, fl, pt, r, keyed, -⟩ := keyed_vk k w
  have mb : m.b = w64 w.nonce := by have := r; simp only [enc, List.cons.injEq] at this; rw [← this.2.2.1]
  simp only [r] at o all
  exact .account _ _ _ _ _ _ to n o (.proved _ _ _ _ _ _ _ _ keyed (mb ▸ legs)) some_ (by rw [all]; exact fits)

/-- **What waits at the address of an account that nobody made leaves as the account would**: whatever would be shown of the account made of it is good for it, and for all of it where that is what is shown. -/
theorem what_waits_leaves (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg) {v : Vault7} {s : L2State} (u : Under H Q v.book s) {floored : Bool} {x fl cm : Dg} {number : Word} (plain : floored = false → fl = Dg.zero)
    (hashed : ChainIn H Q Dg.zero (homeOf floored x fl cm number)) {l n : Nat} (waits : (homeAt cfg floored x fl cm number, .svm l none cfg.empty) ∈ s.accounts) {to : Dg} (some_ : 0 < n) (fits : n ≤ l)
    (made : Shows H Q N vault signed onTime (enc (homeAt cfg floored x fl cm number) (.vk (asMade floored x fl cm l))) to n) :
    Pays H Q N vault signed onTime holds Says Q' d pots v.root (.account (nar (homeAt cfg floored x fl cm number))) (slotOf (nar (homeAt cfg floored x fl cm number))) to n := by
  have small : l < lim := by have g := u.good.ledger.accounts _ waits; cases g; assumption
  have o := opens_here nb u waits
  have r : enc (homeAt cfg floored x fl cm number) (.svm l none cfg.empty) =
      [nar (homeAt cfg floored x fl cm number), emptyData, ⟨1#64, w64 l, 0#64, 0#64⟩, Dg.zero, Dg.zero, Dg.zero] := by simp only [enc, bc.empty, nar_wide]
  simp only [r] at o
  rw [enc_asMade plain] at made
  exact .account _ _ _ _ _ _ to n o (.unmade _ x fl cm to floored number (w64 l) n plain hashed (homeAt_is bc plain hashed) made) some_ (by simpa [lamportsOf, lim_word small] using fits)

/-- So its key's signature has all of it. -/
theorem all_that_waits_leaves (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg) {v : Vault7} {s : L2State} (u : Under H Q v.book s) {floored : Bool} {x fl cm : Dg} {number : Word} (plain : floored = false → fl = Dg.zero)
    (hashed : ChainIn H Q Dg.zero (homeOf floored x fl cm number)) {l : Nat} (waits : (homeAt cfg floored x fl cm number, .svm l none cfg.empty) ∈ s.accounts) {to : Dg} (some_ : 0 < l)
    (signs : KeySigns H Q N x (consentFor H vault (nar (homeAt cfg floored x fl cm number)) to)) :
    Pays H Q N vault signed onTime holds Says Q' d pots v.root (.account (nar (homeAt cfg floored x fl cm number))) (slotOf (nar (homeAt cfg floored x fl cm number))) to l := by
  have small : l < lim := by have g := u.good.ledger.accounts _ waits; cases g; assumption
  refine what_waits_leaves nb bc u plain hashed waits some_ (Nat.le_refl _) ?_
  have all := lamportsOf_enc (k := homeAt cfg floored x fl cm number) (.vk _ (asMade_good floored x fl cm small))
  rw [lam_asMade] at all
  rw [enc_asMade plain] at all ⊢
  have keyed : Keyed ⟨if floored then tagFloor else tagPlain, 0#64, 0#64, 0#64⟩ := by cases floored <;> simp [Keyed]
  rcases signs with ⟨pk, rfl, made, sig⟩ | ⟨ps, path, sig⟩
  · have t := Takes.signer (H := H) (Q := Q) _ _ fl cm ⟨1#64, w64 l, 0#64, 0#64⟩ to 0 pk keyed made sig
    rw [all] at t; exact .whole _ _ _ _ _ _ _ (.signer pk) _ keyed trivial t
  · have t := Takes.oneTime (N := N) _ x _ fl cm ⟨1#64, w64 l, 0#64, 0#64⟩ to 0 ps path keyed sig
    rw [all] at t; exact .whole _ _ _ _ _ _ _ (.oneTime ps path) _ keyed trivial t

/-- **An unmade keyed account that also holds a bridged token still leaves with all its lamports.** -/
theorem all_that_waits_with_token_leaves (nb : ¬ Broken H Q) (bc : BookCfg H Q cfg) {v : Vault7} {s : L2State} (u : Under H Q v.book s) {floored : Bool} {x fl cm : Dg} {number : Word}
    (plain : floored = false → fl = Dg.zero) (hashed : ChainIn H Q Dg.zero (homeOf floored x fl cm number)) {l m : Nat} {a : Asset}
    (waits : (homeAt cfg floored x fl cm number, .svm l (some (a, m)) cfg.empty) ∈ s.accounts) {to : Dg} (some_ : 0 < l)
    (signs : KeySigns H Q N x (consentFor H vault (nar (homeAt cfg floored x fl cm number)) to)) :
    Pays H Q N vault signed onTime holds Says Q' d pots v.root (.account (nar (homeAt cfg floored x fl cm number))) (slotOf (nar (homeAt cfg floored x fl cm number))) to l := by
  have small : l < lim := by have g := u.good.ledger.accounts _ waits; cases g; assumption
  have o := opens_here nb u waits
  have r : enc (homeAt cfg floored x fl cm number) (.svm l (some (a, m)) cfg.empty) =
      [nar (homeAt cfg floored x fl cm number), emptyData, ⟨2#64, w64 l, a, w64 m⟩, Dg.zero, Dg.zero, Dg.zero] := by simp only [enc, bc.empty, nar_wide]
  simp only [r] at o
  have all := lamportsOf_enc (k := homeAt cfg floored x fl cm number) (.vk _ (asMade_good floored x fl cm small))
  rw [lam_asMade, enc_asMade plain] at all
  have keyed : Keyed ⟨if floored then tagFloor else tagPlain, 0#64, 0#64, 0#64⟩ := by cases floored <;> simp [Keyed]
  have made : Shows H Q N vault signed onTime [nar (homeAt cfg floored x fl cm number), x, ⟨if floored then tagFloor else tagPlain, 0#64, 0#64, 0#64⟩, fl, cm, ⟨1#64, w64 l, 0#64, 0#64⟩] to l := by
    rcases signs with ⟨pk, rfl, made, sig⟩ | ⟨ps, path, sig⟩
    · have t := Takes.signer (H := H) (Q := Q) _ _ fl cm ⟨1#64, w64 l, 0#64, 0#64⟩ to 0 pk keyed made sig
      rw [all] at t; exact .whole _ _ _ _ _ _ _ (.signer pk) _ keyed trivial t
    · have t := Takes.oneTime (N := N) _ x _ fl cm ⟨1#64, w64 l, 0#64, 0#64⟩ to 0 ps path keyed sig
      rw [all] at t; exact .whole _ _ _ _ _ _ _ (.oneTime ps path) _ keyed trivial t
  exact .account _ _ _ _ _ _ to l o (.unmadeWithToken _ x fl cm to floored number (w64 l) a (w64 m) l plain hashed (homeAt_is bc plain hashed) made) some_
    (by simp [lamportsOf, lim_word small])

/-! ## A part, and the rest -/

/-- **A step on the way is not the last one.** What an owner signed for an update, or proved for a leg, that is followed by others, is not what the last one would be: nobody ends an account's way out with less than its holder asked for. -/
theorem a_step_is_not_the_last (nb : ¬ Broken H Q) {vault k to vault' k' to' : Dg} :
    (∀ {i o i' o' : Nat}, ChainIn H Q Dg.zero [vault, k, to, ⟨11#64, w64 i, w64 o, lastWord false⟩] → ChainIn H Q Dg.zero [vault', k', to', ⟨11#64, w64 i', w64 o', lastWord true⟩] →
      releaseStep H vault k to i o false ≠ releaseStep H vault' k' to' i' o' true) ∧
    ∀ {x before com x' before' com' : Dg} {d0 nonce slot d0' nonce' slot' : Word}, ChainIn H Q Dg.zero [vault, k, to, ⟨12#64, lastWord false, 0#64, 0#64⟩] →
      ChainIn H Q Dg.zero [vault', k', to', ⟨12#64, lastWord true, 0#64, 0#64⟩] → ChainIn H Q Dg.zero (legOf (exitStepTx H vault k to false) k com d0 0#64 0#64 before x vault nonce slot) →
      ChainIn H Q Dg.zero (legOf (exitStepTx H vault' k' to' true) k' com' d0' 0#64 0#64 before' x' vault' nonce' slot') →
      exitStep H vault k x to before com d0 nonce slot false ≠ exitStep H vault' k' x' to' before' com' d0' nonce' slot' true := by
  refine ⟨fun a b e => ?_, fun a b a' b' e => ?_⟩
  · have := chain_eq nb a b e
    simp [lastWord] at this
  · have t := chain_eq nb a' b' e
    simp only [legOf, callOf, List.cons_append, List.nil_append, List.cons.injEq] at t
    have := chain_eq nb a b t.1
    simp [lastWord] at this

/-- **Every leg out of the vault is one that the account's floor allows**: it is a leg of its key like any other. -/
theorem every_leg_keeps_the_floor {allows : Floors} {f : Digest} {x : Dg} (holds : FloorHolds (l1Backend H Q N vault) allows f (wide x)) {k to before com : Dg} {d0 nonce slot : Word} {last : Bool}
    (h : N.proves x (exitStep H vault k x to before com d0 nonce slot last) = true) : allows f (legSt (exitStepTx H vault k to last) k com d0 0#64 0#64 before nonce slot) := by
  refine holds _ .proof ?_
  simp only [l1Backend, decide_eq_true_eq]
  exact ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, h⟩

/-! ### A native port: three devices, and one or two within their limits

Its account pays by `Pays.port` once, and by `Pays.programLeg` for as many turns as its program shows. Both are shares of one account,
so the statement is of their sum. -/

section Port
variable {i pt : Dg} {t : FrozenPort.Policy} {s : FrozenPort.State} {nonce slot : Word}

/-- Whatever is paid at the place of a port is counted: nobody opens its key as one that an account leaves by whole, its record is of no
program's account, and it is no pot. -/
theorem counted_at_port (nb : ¬ Broken H Q) (c : FrozenPort.Checked H Q vault root i t s nonce slot pt)
    (unread : Unread H Q N (t.key H)) (apart : ∀ P ∈ pots, slotOf P.key ≠ slotOf i)
    {item : Item} {place n : Nat} {to : Dg} (pays : Pays H Q N vault signed onTime holds Says Q' d pots root item place to n)
    (here : place = slotOf i) : item.shared := by
  cases pays with
  | account k x m a b c' to n opens shows_ _ _ =>
    rw [here] at opens
    have e := opened_unique nb opens c.opens
    simp only [FrozenPort.record, List.cons.injEq, and_true] at e
    obtain ⟨-, rfl, rfl, -⟩ := e
    exact absurd shows_ (unread.shows (.inl rfl))
  | guest k x to l _ opens _ _ =>
    rw [here] at opens
    have e := opened_unique nb opens c.opens
    simp only [FrozenPort.record, List.cons.injEq, Dg.mk.injEq, and_true] at e
    exact absurd e.2.2.1.1 (by decide)
  | pot P mem _ _ at_ _ _ _ _ => exact absurd (at_.symm.trans here) (apart P mem)
  | _ => trivial

/-- **All that leaves a port, by the three devices and by the turns of one or two, in any order, is never more than it held.** -/
theorem port_routes_never_exceed (nb : ¬ Broken H Q) (c : FrozenPort.Checked H Q vault root i t s nonce slot pt)
    (unread : Unread H Q N (t.key H)) (apart : ∀ P ∈ pots, slotOf P.key ≠ slotOf i) {l : List Paid}
    (h : Left H Q N vault signed onTime holds Says Q' d pots ident root l) : out (places l) (slotOf i) ≤ pt.b.toNat := by
  induction h with
  | nil => exact Nat.zero_le _
  | cons p l _ _ pays room ih =>
    by_cases here : p.place = slotOf i
    · have r := room (counted_at_port nb c unread apart pays here) _ (here ▸ c.opens)
      rw [c.whole, here] at r
      simp only [places, List.map_cons, out, here, ite_true] at r ⊢
      omega
    · simpa only [places, List.map_cons, out, here, ite_false, Nat.zero_add] using ih

/-- **The three approvals pay what is left, whatever was paid before**: they are of the record, so the same three hold for every list
`v.paid`, and the payments of one or two devices in between take nothing from them but the lamports. After it the account has paid
exactly its balance. -/
theorem a_port_leaves (nb : ¬ Broken H Q) {v : Vault7} (frozen : v.frozen = true) (holder : holds (t.key H))
    (c : FrozenPort.Checked H Q vault v.root i t s nonce slot pt) (some_ : out (places v.paid) (slotOf i) < pt.b.toNat)
    (rich : pt.b.toNat - out (places v.paid) (slotOf i) ≤ v.reserve)
    (new : ident (.share i ⟨0#64, 6#64, 0#64, 0#64⟩) ∉ v.paid.map fun q => ident q.item) :
    let n := pt.b.toNat - out (places v.paid) (slotOf i)
    let p : Paid := ⟨.share i ⟨0#64, 6#64, 0#64, 0#64⟩, slotOf i, t.payee, n⟩
    let next := { v with paid := p :: v.paid, reserve := v.reserve - n }
    Moves7 H Q N vault signed onTime holds Says Q' d pots ident v [(t.payee, n)] next ∧
      next.reserve + n = v.reserve ∧ out (places next.paid) (slotOf i) = pt.b.toNat ∧ ident p.item ∈ next.paid.map (fun q => ident q.item) := by
  intro n p next
  have whole : n + out (places v.paid) (slotOf i) = pt.b.toNat := Nat.sub_add_cancel (Nat.le_of_lt some_)
  refine ⟨.escape v p frozen new (.port i t s nonce slot pt n holder c (Nat.sub_pos_of_lt some_) (Nat.sub_le _ _)) (fun _ => ?_) rich,
    Nat.sub_add_cancel rich, ?_, List.mem_cons_self⟩
  · apply room_of_count nb c.opens
    change out (places v.paid) (slotOf i) + n ≤ _
    rw [c.whole]; omega
  · simp only [next, p, places, List.map_cons, out, ite_true]
    exact whole

/-- After that no turn of the port has anything to pay. -/
theorem nothing_after_a_port (c : FrozenPort.Checked H Q vault root i t s nonce slot pt) {l : List Paid} (all : out (places l) (slotOf i) = pt.b.toNat)
    {q : Paid} (here : q.place = slotOf i) (room : Room H Q root l q) : q.n = 0 := by
  have r := room _ (here ▸ c.opens)
  rw [c.whole, here, all] at r
  omega
end Port

/-- **A `boundKey` program leg leaves**: when prior payments on `i` fit within the `ProgramChain`'s
prefix sum `ps`, the next verified step `step` fits automatically in `lamportsOf R` and leaves. -/
theorem a_program_leg_leaves (nb : ¬ Broken H Q) {l : List Paid} {p : Paid} {R : List Dg}
    (before : Left H Q N vault signed onTime holds Says Q' d pots ident root l)
    (new : ident p.item ∉ l.map fun q => ident q.item)
    (pays : Pays H Q N vault signed onTime holds Says Q' d pots root p.item p.place p.to p.n)
    (shown : Opens H Q root p.place R)
    {i terms mint cm₀ cm' : Dg} {dec : Word} {shapes : List Dg}
    {asset nonce₀ nonce' : Word} {tok₀ ps pt : Nat} {legs : List FrozenProgram.ProgramLeg}
    {step : FrozenProgram.ProgramLeg}
    (chainOk : FrozenProgram.ProgramChain H Q N Says signed vault root i terms mint dec shapes asset cm₀ nonce₀
      (lamportsOf R) tok₀ cm' nonce' (ps + step.paySol) pt (step :: legs))
    (here : p.place = slotOf i)
    (prior : out (places l) (slotOf i) ≤ ps)
    (amount : p.n = step.paySol) :
    Left H Q N vault signed onTime holds Says Q' d pots ident root (p :: l) := by
  apply a_share_leaves nb before new pays shown
  have hbd := chainOk.bounded.1
  rw [here, amount]
  omega

/-- A `boundKey` is `Unread` (cannot leave as an L1 key, one-time key, or `Legs` proof) whenever
neither L1 `N.made` nor `N.proves` collides with it and no hash hits the three negligible blocks. -/
theorem boundKey_unread (nb : ¬ Broken H Q) {names terms : Dg} {asset : Word}
    (hq : ChainIn H Q (Closing.boundHead asset) (Closing.provenBlocks names terms))
    (noHit : ∀ a b, Q a b → H a b ≠ Closing.provenTail ∧ H a b ≠ Closing.boundHead asset ∧ ∀ j, H a b ≠ genOf j)
    (noMade : ∀ q, N.made q = true → Closing.boundKey H names terms asset ≠ N.vk q)
    (noProves : ∀ m, N.proves (Closing.boundKey H names terms asset) m = false) :
    Unread H Q N (Closing.boundKey H names terms asset) := by
  refine ⟨noMade, fun j m ps path sig => ?_, noProves⟩
  obtain ⟨a, b, qab, hhit⟩ := Closing.boundKey_is_not_one nb hq sig
  obtain ⟨h1, h2, h3⟩ := noHit a b qab
  rcases hhit with e | e | e
  · exact h1 e
  · exact h2 e
  · exact h3 j e

#assert_std_axioms counted_at_port port_routes_never_exceed a_port_leaves nothing_after_a_port a_token_owner_leaves a_program_leg_leaves boundKey_unread room_of_count a_share_leaves Shows.item Unread.shows a_pot_is_no_item left_is_fine Fine.low paid_is_out reached_kept7 frozen_vault_covers_every_item whoever_was_not_paid_can_be no_item_is_paid_twice a_solana_key_leaves a_solana_key_with_token_leaves a_key_leaves an_account_leaves_by_its_proofs
  what_waits_leaves all_that_waits_leaves all_that_waits_with_token_leaves a_step_is_not_the_last every_leg_keeps_the_floor

end PanZk.Zkvm.FrozenVaultItems
