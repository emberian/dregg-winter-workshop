-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Liveness
import PanZk.Zkvm.SolanaSquaredBook.L1Vault
import PanZk.Zkvm.SolanaSquaredBook.Signature

/-!
# The end of a vault whose committee is gone

The L1 vault as a machine (`Vault`, `Moves`), its frozen part included: `bridge.rs`'s deposit, settlement, claim, `WIND_OUT`, `RECLAIM`
and `ESCAPE`, by their checks. An escape shows a path from the settled root to a record (`Opens`) and what gives its lamports to somebody
(`Takes`); the machine is given no ledger.

* `windout_solvent`: in any reachable frozen vault the lamports are at least the deposits no batch took and nobody reclaimed, the
  settled exits nobody claimed, and what every account of the settled ledger still has, together.
* `windout_no_double_claim`, `escapes_within`: nothing is paid twice, no deposit that a batch took is reclaimed, and no account is paid
  more than it had.
* `no_permanent_lock_under_dead_committee`: when the slots are over the vault can be frozen, and from then on each of the three can be
  paid, whatever else was paid before. No move after the last settlement has a signature of the committee or the operator among its checks.
* `who_could_move_it_can_leave`: **a freeze takes no account from its holder.** If L1 would have accepted a leg that takes lamports out of an account
  (`l1Backend`), the holder of the same key has at least as many out of the frozen vault. An account without a floor leaves whole. One
  whose floor is a program leaves whole when the program runs on its state, as a leg does. A treasury is paid by updates of its circuit, one after
  another, so its floor holds to the end (`frozen_treasury_keeps_its_floor`), and it always has a next one (`treasury_has_a_next_update`).
* `every_vk_account_can_escape_frozen_vault`: **an account under any other key goes on by proofs.** A post-quantum wallet, a pool or a child ledger is
  its key's to move. A finished check of a proof under that key, of a leg that names this vault and a recipient, pays what the leg releases, and the next leg goes on
  from the commitment it left (`Moves.leave`). `proved_exit_keeps_the_floor`: each is a leg like any other, so what the account's floor asks of
  its key holds of it. The ledger's clock goes on with Solana's, so a key that waits for a slot gets there.
* `Moves.home`: an account of a program that came down goes home from where it lies (`Lies`), an instance below the ledger or not. What comes out of an instance is charged to the instance's account in the
  ledger, as what its key takes is, so the two together are no more than the ledger holds for it.
* `Moves.note`, `every_note_can_leave_frozen_vault`: **a note of a shielded account leaves by its spend**, proved under the account's key against its settled notes; the vault
  keeps the spend's nullifiers, and takes none of them again (`no_note_leaves_twice`). `Moves.below`, `every_account_below_can_leave_frozen_vault`: an account of a ledger below, at any depth,
  leaves by what its own kind asks, with its record under that ledger's state (`Nested`). Both are charged to the account that holds for them; what is charged to the ledgers between, and to the account below itself, is
  counted in `LedgersOut`.
* `Takes.unmade`: **lamports at an address of a key are the key's, whether its account was made or not.** An address is of a key, a floor, a first commitment and a number (`homeOf`). Lamports sent there
  before anybody made the account leave as the account's would if it had been made of them: `what_waits_is_paid_as_if_made`, `whoever_could_make_it_has_what_waits`, `all_that_waits_goes_where_its_key_signs`.
  Shown any other key, floor, commitment or number, the vault pays nothing (`tooth_what_waits_is_no_other_keys`).
* `unread_key_never_moves`: under a key that is none L1 makes, no tree of one-time keys, and that no finished check is under, an account does not move, in the frozen vault or
  the live one. `only_lamports_are_owed`: what else accounts hold is of the ledger's own mints. The vault has none of it.

* `Takes.itself`: **a Solana account is paid at its own address, and one that is lamports alone only when that address signs.** The record of lamports alone does not say whose address it is: at the address of a
  key whose account was not made nobody signs on L1, and whoever sent them there would lose them for the key's holder. So nothing leaves such a record without its own signature or its key's
  (`lamports_alone_are_signed_for`). An account with data is no such address: it goes home for whoever asks, as an associated token account cannot sign.

Two things may stay behind. A treasury keeps what is less than any update of its circuit releases. And a Solana account is paid at its own address:
where that is an address some program of the ledger derives, whoever can move it on L1 is that program there, if it is deployed; of lamports alone it signs for them by a call.

The ledger `s` is the one under the vault's root, and `Under` says what the last settlement left true of it: its vault is what batches
took in less what they paid out, and backs what it holds (`backed_stays`, `l1_claims_chain_settles`). Whoever escapes needs the records and
the siblings of their own account and no more of the ledger's data: `Follow` has what they keep, and who can give it to them.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-! ## Sums over a list some of whose places are marked -/

def amt (l : List (Dg × Nat)) : Nat := (l.map (·.2)).sum

/-- What the marked places of `l`, which begins at place `i`, amount to; and the others. -/
def gone : List (Dg × Nat) → Nat → List Nat → Nat
  | [], _, _ => 0
  | e :: l, i, m => (if i ∈ m then e.2 else 0) + gone l (i + 1) m

def still : List (Dg × Nat) → Nat → List Nat → Nat
  | [], _, _ => 0
  | e :: l, i, m => (if i ∈ m then 0 else e.2) + still l (i + 1) m

theorem gone_still : ∀ (l : List (Dg × Nat)) (i : Nat) (m : List Nat), gone l i m + still l i m = amt l
  | [], _, _ => rfl
  | e :: l, i, m => by
    have := gone_still l (i + 1) m
    simp only [gone, still, amt, List.map_cons, List.sum_cons] at this ⊢
    split <;> omega

theorem gone_nil : ∀ (l : List (Dg × Nat)) (i : Nat), gone l i [] = 0
  | [], _ => rfl
  | e :: l, i => by simp [gone, gone_nil l (i + 1)]

theorem gone_low (j : Nat) {m : List Nat} : ∀ (l : List (Dg × Nat)) (i : Nat), j < i → gone l i (j :: m) = gone l i m
  | [], _, _ => rfl
  | e :: l, i, h => by
    have : i ≠ j := by omega
    simp only [gone, List.mem_cons, this, false_or, gone_low j l (i + 1) (by omega)]

/-- One more place marked. -/
theorem gone_cons {j n : Nat} {to : Dg} {m : List Nat} (fresh : j ∉ m) : ∀ (l : List (Dg × Nat)) (i : Nat), i ≤ j → l[j - i]? = some (to, n) →
    gone l i (j :: m) = gone l i m + n
  | [], _, _, h => by simp at h
  | e :: l, i, le, h => by
    by_cases q : i = j
    · subst q
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [gone, List.mem_cons, true_or, ite_true, fresh, ite_false, gone_low i l (i + 1) (by omega)]; omega
    · rw [show j - i = (j - (i + 1)) + 1 by omega, List.getElem?_cons_succ] at h
      simp only [gone, List.mem_cons, q, false_or, gone_cons fresh l (i + 1) (by omega) h]; omega

/-- A place that is not marked is among the others. -/
theorem still_ge {j n : Nat} {to : Dg} {m : List Nat} (fresh : j ∉ m) : ∀ (l : List (Dg × Nat)) (i : Nat), i ≤ j → l[j - i]? = some (to, n) → n ≤ still l i m := by
  intro l i le h
  have := gone_cons fresh l i le h
  have a := gone_still l i m
  have b := gone_still l i (j :: m)
  omega

theorem amt_append (l m : List (Dg × Nat)) : amt (l ++ m) = amt l + amt m := by simp [amt]

theorem amt_take_drop (l : List (Dg × Nat)) (n : Nat) : amt (l.take n) + amt (l.drop n) = amt l := by
  rw [← amt_append, List.take_append_drop]

/-! ## The vault -/

/-- What an L1 vault keeps, but for its committee, its seat and its rent. -/
structure Vault where
  /-- Every deposit recorded: who gets it back, and lamports. -/
  deposits : List (Dg × Nat)
  /-- How many of them batches took in. -/
  inbox : Nat
  /-- Every exit of a settled batch: to whom, and lamports. -/
  exits : List (Dg × Nat)
  /-- The root of the settled ledger. -/
  root : Dg
  /-- The slot of the last settlement, the lease, and the slots past it. -/
  settledAt : Nat
  lease : Nat
  wind : Nat
  frozen : Bool
  claimed : List Nat
  reclaimed : List Nat
  /-- What was paid to accounts of the ledger: the place of each, and lamports. -/
  escaped : List (Nat × Nat)
  /-- Where a proved leg out of the frozen vault left its account: the place, and the commitment after. The last leg first. -/
  went : List (Nat × Dg)
  lamports : Nat
  /-- What was shown of an account that holds for others: the account's place, and a note's nullifier, the place of an account below it that went home, or the name of the ledger below that an account left. -/
  shown : List (Nat × Dg)

def Vault.taken (v : Vault) : Nat := amt (v.deposits.take v.inbox)
def Vault.untaken (v : Vault) : List (Dg × Nat) := v.deposits.drop v.inbox
def Vault.left (v : Vault) : Nat := (v.escaped.map (·.2)).sum

/-- The lamports a record says its account has (`wind_out::Escape::read`). -/
def lamportsOf : List Dg → Nat
  | [_, _, m, _, _, pt] => if m.a = 1#64 ∨ m.a = 2#64 ∨ m.a = 3#64 then m.b.toNat else if m.a = tagPlain ∨ m.a = tagFloor then (if pt.a = 0#64 then 0 else pt.b.toNat) else 0
  | _ => 0

/-- The one-time key that signs where an account goes: the last (`ledger_run::LAST_KEY`). -/
def lastKey : Nat := 2 ^ keyDepth - 1

/-- `ps` and `path` sign `m` with the last one-time key of `x`, of whatever generation that key is: it is of one alone (`one_nonce`). -/
def LastSigns (H : Comp) (Q : Asked) (x m : Dg) (ps : Sig) (path : List Dg) : Prop := ∃ i, i % 2 ^ keyDepth = lastKey ∧ SigOk H Q x i m ps path

/-- What the holder of the account at `k` signs to have its lamports at `to` when `vault` is frozen (`wind_out::consent`). -/
def consentFor (H : Comp) (vault k to : Dg) : Dg := chain H [vault, k, to, ⟨10#64, 0#64, 0#64, 0#64⟩]

/-- What the owner of a treasury signs to have `to` paid what its count gains from `i` to `o` (`wind_out::release`). -/
def releaseTo (H : Comp) (vault k to : Dg) (i o : Nat) : Dg := chain H [vault, k, to, ⟨11#64, w64 i, w64 o, 0#64⟩]

/-- A record of an account of a key. -/
def Keyed (m : Dg) : Prop := m.a = tagPlain ∨ m.a = tagFloor

theorem not_keyed (l : Word) : ¬ Keyed ⟨1#64, l, 0#64, 0#64⟩ := by
  rintro (h | h)
  · exact absurd (show (1#64 : Word) = tagPlain from h) (by decide)
  · exact absurd (show (1#64 : Word) = tagFloor from h) (by decide)

/-- `to` may have `n` lamports of the account with the record `R`, of which `paid` have left: it is a Solana account's own address, which signs where the account is lamports alone, or L1
saw `p` (`bridge.rs`'s `escape`). Who has the key takes all that is left. A treasury's updates go on from the count in its record and what it was paid since. -/
inductive Takes {M : Type} (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) : List Dg → Nat → Option (Seen M) → Dg → Nat → Prop where
  | itself (k x m a b c : Dg) (paid : Nat) (p : Option (Seen M)) (sol : m.a = 1#64 ∨ m.a = 2#64 ∨ m.a = 3#64) (asked : p = some (.address k) ∨ (p = none ∧ x ≠ emptyData)) :
      Takes H Q N vault [k, x, m, a, b, c] paid p k (lamportsOf [k, x, m, a, b, c])
  | oneTime (k x m fl cm pt to : Dg) (paid : Nat) (ps : Sig) (path : List Dg) (tag : Keyed m)
      (sig : LastSigns H Q x (consentFor H vault k to) ps path) :
      Takes H Q N vault [k, x, m, fl, cm, pt] paid (some (.oneTime ps path)) to (lamportsOf [k, x, m, fl, cm, pt] - paid)
  | signer (k m fl cm pt to : Dg) (paid : Nat) (pk : Digest) (tag : Keyed m) (made : N.made (.signer pk) = true)
      (signed : N.signs pk (wide (consentFor H vault k to)) = true) :
      Takes H Q N vault [k, N.vk (.signer pk), m, fl, cm, pt] paid (some (.signer pk)) to (lamportsOf [k, N.vk (.signer pk), m, fl, cm, pt] - paid)
  /-- Without a floor the owner could give the account any key, so its program is not run. -/
  | owner (k m fl cm pt to : Dg) (paid : Nat) (prog : Dg) (circuit owner : Digest) (i o : Nat) (tag : m.a = tagPlain)
      (made : N.made (.program prog circuit owner) = true) (signed : N.signs owner (wide (consentFor H vault k to)) = true) :
      Takes H Q N vault [k, N.vk (.program prog circuit owner), m, fl, cm, pt] paid (some (.program prog circuit owner i o)) to
        (lamportsOf [k, N.vk (.program prog circuit owner), m, fl, cm, pt] - paid)
  | runs (k m fl pt to : Dg) (paid : Nat) (prog : Dg) (circuit owner : Digest) (i o : Nat) (tag : m.a = tagFloor)
      (made : N.made (.program prog circuit owner) = true) (run : N.runs prog i = some o)
      (signed : N.signs owner (wide (consentFor H vault k to)) = true) :
      Takes H Q N vault [k, N.vk (.program prog circuit owner), m, fl, N.cell i, pt] paid (some (.program prog circuit owner i o)) to
        (lamportsOf [k, N.vk (.program prog circuit owner), m, fl, N.cell i, pt] - paid)
  | treasury (k m fl pt to : Dg) (paid : Nat) (floor : Dg) (circuit owner : Digest) (c n : Nat) (ws : List (List Nat × Nat)) (tag : Keyed m)
      (made : N.made (.vault floor circuit owner) = true) (sat : N.satisfied circuit (c + paid) (c + paid + n) ws = true)
      (signed : N.signs owner (wide (releaseTo H vault k to (c + paid) (c + paid + n))) = true) :
      Takes H Q N vault [k, N.vk (.vault floor circuit owner), m, fl, N.cell c, pt] paid
        (some (.vault floor circuit owner (c + paid) (c + paid + n) ws)) to n
  /-- **Lamports that wait at the address of an account of a key that was not made** are paid as that account's would be if it had been made of them (`Step.create`): L1 is shown what the
  address is made of, and then what the key's kind asks. A record of anything but lamports alone is not one that the ledger would have made an account of. -/
  | unmade (k x fl cm to : Dg) (floored : Bool) (number l : Word) (paid n : Nat) (p : Option (Seen M)) (plain : floored = false → fl = Dg.zero)
      (hashed : ChainIn H Q Dg.zero (homeOf floored x fl cm number)) (at_ : k = chain H (homeOf floored x fl cm number))
      (made : Takes H Q N vault [k, x, ⟨if floored then tagFloor else tagPlain, 0#64, 0#64, 0#64⟩, fl, cm, ⟨1#64, l, 0#64, 0#64⟩] paid p to n) :
      Takes H Q N vault [k, emptyData, ⟨1#64, l, 0#64, 0#64⟩, Dg.zero, Dg.zero, Dg.zero] paid p to n

/-- Out of an account of a key nothing leaves that L1 saw no evidence for. -/
theorem keyed_is_shown {M : Type} {H : Comp} {Q : Asked} {N : Native M} {vault k x m a b c to : Dg} {paid n : Nat} {p : Option (Seen M)} (t : Takes H Q N vault [k, x, m, a, b, c] paid p to n) (keyed : Keyed m) :
    ∃ e, p = some e := by
  cases t with
  | itself _ _ _ _ _ _ _ _ sol => rcases keyed with q | q <;> rw [q] at sol <;> exact absurd sol (by decide)
  | unmade => exact absurd keyed (not_keyed _)
  | _ => exact ⟨_, rfl⟩

/-- **Out of lamports alone nothing leaves unsigned**: the address signed and is paid, or it is the address of a key and L1 saw what the key's kind asks. -/
theorem lamports_alone_are_signed_for {M : Type} {H : Comp} {Q : Asked} {N : Native M} {vault k a b c to : Dg} {l : Word} {paid n : Nat} {p : Option (Seen M)}
    (t : Takes H Q N vault [k, emptyData, ⟨1#64, l, 0#64, 0#64⟩, a, b, c] paid p to n) : ∃ e, p = some e := by
  generalize em : (⟨1#64, l, 0#64, 0#64⟩ : Dg) = m at t
  generalize ex : emptyData = x at t
  cases t with
  | itself _ _ _ _ _ _ _ _ _ asked => exact asked.elim (fun e => ⟨_, e⟩) fun e => absurd ex.symm e.2
  | unmade _ _ _ _ _ floored _ _ _ _ _ _ _ _ made => exact keyed_is_shown made (by cases floored <;> simp [Keyed])
  | _ => exact ⟨_, rfl⟩

/-- What left the place `i`. -/
def out : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | e :: m, i => (if e.1 = i then e.2 else 0) + out m i

/-- `R` is a record under `root`, at the place `i`: the hashes `Escape::read` makes. -/
def Opens (H : Comp) (Q : Asked) (root : Dg) (i : Nat) (R : List Dg) : Prop :=
  ∃ (k acc done reg x y : Dg), R.head? = some k ∧ i = slotOf k ∧ ChainIn H Q Dg.zero R ∧
    (2 ≤ R.length ∧ FoundIn H Q i (chain H R) acc) ∧
    ChainIn H Q Dg.zero [acc, done, x] ∧ ChainIn H Q Dg.zero [chain H [acc, done, x], reg, y] ∧ root = chain H [chain H [acc, done, x], reg, y]

/-- The commitment of the account at the place `i`, which the settled state has with `c`. -/
def stand : List (Nat × Dg) → Nat → Dg → Dg
  | [], _, c => c
  | e :: m, i, c => if e.1 = i then e.2 else stand m i c

/-- How many legs the account at the place `i` has had since. -/
def legs (went : List (Nat × Dg)) (i : Nat) : Nat := went.countP fun e => e.1 == i

/-- What a leg out of the frozen vault names as its transaction: the vault, the account, and who is paid. -/
def exitTx (H : Comp) (vault k to : Dg) : Dg := chain H [vault, k, to, ⟨12#64, 0#64, 0#64, 0#64⟩]

/-- **A leg out of the frozen vault**, as the holder of a key proves it: the account at `k`, under `x`, goes from `before` to `com` and releases what `d0` takes, to
`to`. For the instance it names the vault, which no live ledger's leg does. -/
def exitLeg (H : Comp) (vault k x to before com : Dg) (d0 nonce slot : Word) : Dg :=
  chain H (legOf (exitTx H vault k to) k com d0 0#64 0#64 before x vault nonce slot)

/-- What a spend out of the notes of a frozen account is a proof of: the vault, the account and who is paid, the notes' state, the spend's two nullifiers and the lamports
it moves out (`note_out`). -/
def noteOut (H : Comp) (vault k to cm nf₀ nf₁ : Dg) (n : Nat) : Dg := chain H [vault, k, to, cm, nf₀, nf₁, ⟨13#64, w64 n, 0#64, 0#64⟩]

/-- The name of an instance settled on the ledger with the name `of`, a vault's being its address (`crossing::name_below`). What the holder of an account below signs names it. -/
def nameBelow (H : Comp) (of i : Dg) : Dg := chain H [of, i]

/-- A place below, as the vault keeps that it was shown. -/
def placeBelow (j : Nat) : Dg := dgOf j

theorem placeBelow_slotOf (k : Dg) : placeBelow (slotOf k) = k := dgOf_slotOf k

/-- The settled ledger's slot, by the blocks over its root. -/
def Clock (H : Comp) (Q : Asked) (root : Dg) (slot : Word) : Prop :=
  ∃ (a reg : Dg) (vault bond : Word), ChainIn H Q Dg.zero [a, reg, ⟨vault, slot, bond, 0#64⟩] ∧ root = chain H [a, reg, ⟨vault, slot, bond, 0#64⟩]

/-- **Where the account of a Solana program lies that came down to the ledger**, and may have gone on into an instance below: in the state `root` the account at `k` has `n` lamports. They are those of its
record there, and those that it has in the instance's own state (`crossing::find`). `ds` says out of which accounts of the state they are: the place of each, how many, and how many that account has. What is
in the instance is out of the instance's one account here, so no more than is held for it. `went`: an instance that proofs moved on is in the state where they left it. What the account is, its owner and data,
and that its record names the instance, is `AccountHomes`' to say, and not said here. -/
inductive Lies (H : Comp) (Q : Asked) (k : Dg) : List (Nat × Dg) → Dg → Nat → List (Nat × Nat × Nat) → Prop where
  | here (went : List (Nat × Dg)) (root x m a b c : Dg) (sol : m.a = 1#64) (opens : Opens H Q root (slotOf k) [k, x, m, a, b, c]) :
      Lies H Q k went root m.b.toNat [(slotOf k, m.b.toNat, m.b.toNat)]
  | further (went : List (Nat × Dg)) (root x m a b c i x' m' fl cm pt : Dg) (n : Nat) (ds : List (Nat × Nat × Nat)) (sol : m.a = 1#64) (opens : Opens H Q root (slotOf k) [k, x, m, a, b, c])
      (inst : Opens H Q root (slotOf i) [i, x', m', fl, cm, pt]) (keyed : Keyed m') (there : Lies H Q k [] (stand went (slotOf i) cm) n ds) :
      Lies H Q k went root (m.b.toNat + n) [(slotOf k, m.b.toNat, m.b.toNat), (slotOf i, n, lamportsOf [i, x', m', fl, cm, pt])]

/-- **Down through ledgers inside ledgers**: from the ledger in the state `st`, whose name is `nm` and to which the addresses `p` lead, one account after another whose commitment is a ledger's root, to the ledger in the
state `st'`, named `nm'`, to which `q` lead. `us`: the way to each of those accounts, and the lamports that the ledger it is in holds for it. A ledger inside is in the state that the one above has of it: it does not
go on by proofs of its own since the freeze, but for the first, whose state `Moves.below` says. -/
inductive Nested (H : Comp) (Q : Asked) : List Dg → Dg → Dg → List (List Dg × Nat) → List Dg → Dg → Dg → Prop where
  | here (p : List Dg) (nm st : Dg) : Nested H Q p nm st [] p nm st
  | into (p : List Dg) (nm st i x m fl cm pt : Dg) (us : List (List Dg × Nat)) (q : List Dg) (nm' st' : Dg) (inst : Opens H Q st (slotOf i) [i, x, m, fl, cm, pt]) (keyed : Keyed m)
      (rest : Nested H Q (p ++ [i]) (nameBelow H nm i) cm us q nm' st') : Nested H Q p nm st ((p ++ [i], lamportsOf [i, x, m, fl, cm, pt]) :: us) q nm' st'

/-- How many slots a proof may take from when it is made for until it is shown. -/
def proofAge : Nat := 9000

/-- One instruction in slot `now`, with whom it pays. -/
inductive Moves {M : Type} (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (now : Nat) : Vault → List (Dg × Nat) → Vault → Prop where
  | deposit (v : Vault) (back : Dg) (n : Nat) (live : v.frozen = false) :
      Moves H Q N vault now v [] { v with deposits := v.deposits ++ [(back, n)], lamports := v.lamports + n }
  /-- A batch. What else a settlement asks, a quorum and a proof, is `l1_claims_chain_settles`'. -/
  | settle (v : Vault) (inbox' : Nat) (es : List (Dg × Nat)) (root' : Dg) (live : v.frozen = false) (on : v.inbox ≤ inbox')
      (recorded : inbox' ≤ v.deposits.length) (covered : amt (v.exits ++ es) ≤ amt (v.deposits.take inbox')) :
      Moves H Q N vault now v [] { v with inbox := inbox', exits := v.exits ++ es, root := root', settledAt := now }
  | claim (v : Vault) (i : Nat) (to : Dg) (n : Nat) (is : v.exits[i]? = some (to, n)) (fresh : i ∉ v.claimed) (rich : n ≤ v.lamports) :
      Moves H Q N vault now v [(to, n)] { v with claimed := i :: v.claimed, lamports := v.lamports - n }
  | windOut (v : Vault) (live : v.frozen = false) (late : v.settledAt + v.lease + v.wind < now) : Moves H Q N vault now v [] { v with frozen := true }
  | reclaim (v : Vault) (i : Nat) (to : Dg) (n : Nat) (frozen : v.frozen = true) (untaken : v.inbox ≤ i) (is : v.deposits[i]? = some (to, n))
      (fresh : i ∉ v.reclaimed) (rich : n ≤ v.lamports) :
      Moves H Q N vault now v [(to, n)] { v with reclaimed := i :: v.reclaimed, lamports := v.lamports - n }
  | escape (v : Vault) (i : Nat) (to : Dg) (R : List Dg) (p : Option (Seen M)) (n : Nat) (frozen : v.frozen = true) (opens : Opens H Q v.root i R)
      (takes : Takes H Q N vault R (out v.escaped i) p to n) (some_ : 0 < n) (fits : out v.escaped i + n ≤ lamportsOf R)
      (within : v.left + n ≤ v.taken - amt v.exits) (rich : n ≤ v.lamports) :
      Moves H Q N vault now v [(to, n)] { v with escaped := (i, n) :: v.escaped, lamports := v.lamports - n }
  /-- A leg of a key's account, proved under the key for the slot `t` of Solana. It may release nothing and only change the state. Nothing was shown of the account that it holds for others: who made the proof
  did not know what this vault paid of it, so who left would be in the state that the proof goes on from, and somebody else there would be short (`unshown`). -/
  | leave (v : Vault) (k x m fl cm pt to com : Dg) (n t : Nat) (d0 began slot : Word) (frozen : v.frozen = true)
      (opens : Opens H Q v.root (slotOf k) [k, x, m, fl, cm, pt]) (keyed : Keyed m) (unshown : ∀ e ∈ v.shown, e.1 ≠ slotOf k) (clock : Clock H Q v.root began)
      (when : v.settledAt ≤ t ∧ t ≤ now ∧ now ≤ t + proofAge) (at_ : slot.toNat = began.toNat + (t - v.settledAt)) (moves : d0.toInt = -(n : Int))
      (shown : N.proves x (exitLeg H vault k x to (stand v.went (slotOf k) cm) com d0 (m.b + w64 (legs v.went (slotOf k))) slot) = true)
      (fits : out v.escaped (slotOf k) + n ≤ lamportsOf [k, x, m, fl, cm, pt]) (within : v.left + n ≤ v.taken - amt v.exits) (rich : n ≤ v.lamports) :
      Moves H Q N vault now v [(to, n)]
        { v with escaped := (slotOf k, n) :: v.escaped, went := (slotOf k, com) :: v.went, lamports := v.lamports - n }
  /-- The account of a program that came down goes home, once, with all it has in the ledger and in the instance that it went on into. Out of an instance comes no more than is held for it, by this way and by its
  key's together: `out` is one count of both. That it was there is shown of the instance, whose proofs do not go on from then. -/
  | home (v : Vault) (k : Dg) (n : Nat) (ds : List (Nat × Nat × Nat)) (frozen : v.frozen = true) (lies : Lies H Q k v.went v.root n ds) (once : slotOf k ∉ v.escaped.map (·.1))
      (new : ∀ d ∈ ds.tail, (d.1, placeBelow (slotOf k)) ∉ v.shown) (fits : ∀ d ∈ ds, out v.escaped d.1 + d.2.1 ≤ d.2.2) (within : v.left + n ≤ v.taken - amt v.exits) (rich : n ≤ v.lamports) :
      Moves H Q N vault now v [(k, n)]
        { v with escaped := ds.map (fun d => (d.1, d.2.1)) ++ v.escaped, shown := ds.tail.map (fun d => (d.1, placeBelow (slotOf k))) ++ v.shown, lamports := v.lamports - n }
  /-- A note of a shielded account leaves: a spend of it, proved under the account's key against the notes of the state the account stands in, with nullifiers that no note
  that left had. The vault pays what the spend moves out, out of what the account holds, and keeps the two nullifiers. What the proof and the vault's reading of the notes say
  is `ShieldedFrozenExit`'s. -/
  | note (v : Vault) (k x m fl cm pt to nf₀ nf₁ : Dg) (n : Nat) (frozen : v.frozen = true) (opens : Opens H Q v.root (slotOf k) [k, x, m, fl, cm, pt]) (keyed : Keyed m)
      (shown : N.proves x (noteOut H vault k to (stand v.went (slotOf k) cm) nf₀ nf₁ n) = true) (new : (slotOf k, nf₀) ∉ v.shown ∧ (slotOf k, nf₁) ∉ v.shown) (two : nf₀ ≠ nf₁)
      (some_ : 0 < n) (fits : out v.escaped (slotOf k) + n ≤ lamportsOf [k, x, m, fl, cm, pt]) (within : v.left + n ≤ v.taken - amt v.exits) (rich : n ≤ v.lamports) :
      Moves H Q N vault now v [(to, n)]
        { v with escaped := (slotOf k, n) :: v.escaped, shown := (slotOf k, nf₁) :: (slotOf k, nf₀) :: v.shown, lamports := v.lamports - n }
  /-- An account of a ledger below leaves, at any depth: its record under the state that ledger is in, by what its own kind asks of an account of the vault's ledger, where what its holder signs names the ledger it
  is in. It is charged to the vault's ledger's account that all of it is under, so out of that comes no more than is held for it, by every way together, and the account's proofs do not go on. `paid` is what left the
  account before: that it is, and what the ledgers between are charged, is `LedgersOut.Goes.below`'s. -/
  | below (v : Vault) (i x m fl cm pt to nm st : Dg) (us : List (List Dg × Nat)) (q : List Dg) (j : Nat) (R : List Dg) (p : Option (Seen M)) (paid n : Nat) (frozen : v.frozen = true)
      (inst : Opens H Q v.root (slotOf i) [i, x, m, fl, cm, pt]) (keyed : Keyed m) (nested : Nested H Q [i] (nameBelow H vault i) (stand v.went (slotOf i) cm) us q nm st) (opens : Opens H Q st j R)
      (takes : Takes H Q N nm R paid p to n) (some_ : 0 < n)
      (fits : out v.escaped (slotOf i) + n ≤ lamportsOf [i, x, m, fl, cm, pt]) (within : v.left + n ≤ v.taken - amt v.exits) (rich : n ≤ v.lamports) :
      Moves H Q N vault now v [(to, n)] { v with escaped := (slotOf i, n) :: v.escaped, shown := (slotOf i, nm) :: v.shown, lamports := v.lamports - n }

/-- A vault some instructions led to from an opened one. -/
inductive Reached {M : Type} (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) : Vault → Prop where
  | opened (root : Dg) (now lease wind : Nat) : Reached H Q N vault ⟨[], 0, [], root, now, lease, wind, false, [], [], [], [], 0, []⟩
  | then_ {v v' : Vault} {ps : List (Dg × Nat)} (now : Nat) (h : Reached H Q N vault v) (m : Moves H Q N vault now v ps v') : Reached H Q N vault v'

variable {M : Type} {N : Native M} {vault : Dg}

/-- What goes home is what leaves the accounts. -/
theorem Lies.sum {k root : Dg} {went : List (Nat × Dg)} {n : Nat} {ds : List (Nat × Nat × Nat)} (h : Lies H Q k went root n ds) : (ds.map (·.2.1)).sum = n := by
  cases h <;> simp

theorem Lies.left {k root : Dg} {went : List (Nat × Dg)} {n : Nat} {ds : List (Nat × Nat × Nat)} (h : Lies H Q k went root n ds) (m : List (Nat × Nat)) :
    ((ds.map (fun d => (d.1, d.2.1)) ++ m).map (·.2)).sum = n + (m.map (·.2)).sum := by
  rw [← h.sum]; simp [Function.comp_def]

/-- What went home changes nothing of an account that it was not out of. -/
theorem out_elsewhere {i : Nat} {m : List (Nat × Nat)} : ∀ {ds : List (Nat × Nat × Nat)}, (∀ d ∈ ds, d.1 ≠ i) → out (ds.map (fun d => (d.1, d.2.1)) ++ m) i = out m i
  | [], _ => rfl
  | d :: ds, h => by
    simp only [List.map_cons, List.cons_append, out, h d List.mem_cons_self, ite_false, Nat.zero_add]
    exact out_elsewhere fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- What every instruction keeps. -/
structure Kept' (v : Vault) : Prop where
  /-- Every lamport of the vault came by a deposit and has not gone. -/
  sum : v.lamports + gone v.exits 0 v.claimed + gone v.untaken v.inbox v.reclaimed + v.left = amt v.deposits
  inbox : v.inbox ≤ v.deposits.length
  covered : amt v.exits + v.left ≤ v.taken
  live : v.frozen = false → v.reclaimed = [] ∧ v.escaped = []
  once : v.claimed.Nodup ∧ v.reclaimed.Nodup
  untaken : ∀ i ∈ v.reclaimed, v.inbox ≤ i
  exits : ∀ i ∈ v.claimed, i < v.exits.length

theorem gone_append {m : List Nat} (es : List (Dg × Nat)) : ∀ (l : List (Dg × Nat)) (i : Nat), (∀ j ∈ m, j < i + l.length) → gone (l ++ es) i m = gone l i m
  | [], i, h => by
    show gone es i m = 0
    suffices ∀ (es : List (Dg × Nat)) (i : Nat), (∀ j ∈ m, j < i) → gone es i m = 0 from this es i (by simpa using h)
    clear h i
    intro es
    induction es with
    | nil => intros; rfl
    | cons e es ih => intro i h; simp only [gone, ih (i + 1) fun j q => Nat.lt_succ_of_lt (h j q), show i ∉ m from fun q => Nat.lt_irrefl _ (h i q), ite_false]
  | e :: l, i, h => by
    simp only [List.cons_append, gone]
    rw [gone_append es l (i + 1) fun j q => by have := h j q; simp only [List.length_cons] at this; omega]

theorem reached_kept {v : Vault} (h : Reached H Q N vault v) : Kept' v := by
  induction h with
  | opened root now lease wind => exact ⟨rfl, Nat.le_refl _, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩, by simp, by simp, by simp⟩
  | @then_ v v' ps now _ m k =>
    cases m with
    | deposit back n live =>
      obtain ⟨r, e⟩ := k.live live
      have hs := k.sum
      have ht : (v.deposits ++ [(back, n)]).take v.inbox = v.deposits.take v.inbox := List.take_append_of_le_length k.inbox
      refine ⟨?_, by have := k.inbox; simp only [List.length_append]; omega, ?_, fun _ => ⟨r, e⟩, k.once, k.untaken, k.exits⟩
      · simp only [Vault.untaken, Vault.left, r, e, gone_nil, amt_append] at hs ⊢; simp only [amt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hs ⊢; omega
      · simp only [Vault.taken, ht]; exact k.covered
    | settle inbox' es root' live on recorded covered =>
      obtain ⟨r, e⟩ := k.live live
      have hs := k.sum
      refine ⟨?_, recorded, ?_, fun _ => ⟨r, e⟩, k.once, by simp [r], fun i m => ?_⟩
      · simp only [Vault.untaken, Vault.left, r, e, gone_nil] at hs ⊢
        rw [gone_append es v.exits 0 fun j q => by simpa using k.exits j q]; exact hs
      · simp only [Vault.left, e, Vault.taken]; simpa using covered
      · have := k.exits i m; simp only [List.length_append]; omega
    | claim i to n is fresh rich =>
      have hs := k.sum
      have g := gone_cons (m := v.claimed) fresh v.exits 0 (Nat.zero_le _) (by simpa using is)
      refine ⟨?_, k.inbox, k.covered, k.live, ⟨List.nodup_cons.2 ⟨fresh, k.once.1⟩, k.once.2⟩, k.untaken, fun j m => ?_⟩
      · simp only [Vault.untaken, Vault.left] at hs ⊢; omega
      · rcases List.mem_cons.1 m with rfl | m
        · exact (List.getElem?_eq_some_iff.1 is).1
        · exact k.exits j m
    | windOut live late =>
      exact ⟨k.sum, k.inbox, k.covered, fun q => (by cases q), k.once, k.untaken, k.exits⟩
    | reclaim i to n frozen untaken is fresh rich =>
      have hs := k.sum
      have g := gone_cons (m := v.reclaimed) fresh v.untaken v.inbox untaken (by
        rw [Vault.untaken, List.getElem?_drop, show v.inbox + (i - v.inbox) = i by omega]; exact is)
      refine ⟨?_, k.inbox, k.covered, fun q => absurd (frozen.symm.trans q) (by decide), ⟨k.once.1, List.nodup_cons.2 ⟨fresh, k.once.2⟩⟩, fun j m => ?_, k.exits⟩
      · simp only [Vault.untaken, Vault.left] at hs g ⊢; omega
      · rcases List.mem_cons.1 m with rfl | m
        · exact untaken
        · exact k.untaken j m
    | escape i to R p n frozen opens takes some_ fits within rich =>
      have hs := k.sum
      refine ⟨?_, k.inbox, ?_, fun q => absurd (frozen.symm.trans q) (by decide), k.once, k.untaken, k.exits⟩
      · simp only [Vault.untaken, Vault.left, List.map_cons, List.sum_cons] at hs ⊢; omega
      · have := k.covered; simp only [Vault.taken, Vault.left, List.map_cons, List.sum_cons] at this within ⊢; omega
    | leave k' x m fl cm pt to com n t d0 began slot frozen opens keyed unshown clock when at_ moves shown fits within rich =>
      have hs := k.sum
      refine ⟨?_, k.inbox, ?_, fun q => absurd (frozen.symm.trans q) (by decide), k.once, k.untaken, k.exits⟩
      · simp only [Vault.untaken, Vault.left, List.map_cons, List.sum_cons] at hs ⊢; omega
      · have := k.covered; simp only [Vault.taken, Vault.left, List.map_cons, List.sum_cons] at this within ⊢; omega
    | home k' n ds frozen lies once new fits within rich =>
      have hs := k.sum
      have l := lies.left v.escaped
      refine ⟨?_, k.inbox, ?_, fun q => absurd (frozen.symm.trans q) (by decide), k.once, k.untaken, k.exits⟩
      · simp only [Vault.untaken, Vault.left] at hs l ⊢; omega
      · have := k.covered; simp only [Vault.taken, Vault.left] at this within l ⊢; omega
    | note k' x m fl cm pt to nf₀ nf₁ n frozen opens keyed shown new two some_ fits within rich =>
      have hs := k.sum
      refine ⟨?_, k.inbox, ?_, fun q => absurd (frozen.symm.trans q) (by decide), k.once, k.untaken, k.exits⟩
      · simp only [Vault.untaken, Vault.left, List.map_cons, List.sum_cons] at hs ⊢; omega
      · have := k.covered; simp only [Vault.taken, Vault.left, List.map_cons, List.sum_cons] at this within ⊢; omega
    | below i x m fl cm pt to nm st us q j R p paid n frozen inst keyed nested opens takes some_ fits within rich =>
      have hs := k.sum
      refine ⟨?_, k.inbox, ?_, fun q => absurd (frozen.symm.trans q) (by decide), k.once, k.untaken, k.exits⟩
      · simp only [Vault.untaken, Vault.left, List.map_cons, List.sum_cons] at hs ⊢; omega
      · have := k.covered; simp only [Vault.taken, Vault.left, List.map_cons, List.sum_cons] at this within ⊢; omega

/-- **No exit and no deposit is paid twice**, and no deposit that a batch took in is reclaimed: it is in the ledger's accounts. -/
theorem windout_no_double_claim {v : Vault} (h : Reached H Q N vault v) :
    v.claimed.Nodup ∧ v.reclaimed.Nodup ∧ ∀ i ∈ v.reclaimed, v.inbox ≤ i :=
  ⟨(reached_kept h).once.1, (reached_kept h).once.2, (reached_kept h).untaken⟩

/-- **A freeze is for good**: every instruction leaves a frozen vault frozen, with its state, its deposits and its exits as they were. -/
theorem frozen_for_good {now : Nat} {v v' : Vault} {ps : List (Dg × Nat)} (m : Moves H Q N vault now v ps v') (f : v.frozen = true) :
    v'.frozen = true ∧ v'.root = v.root ∧ v'.deposits = v.deposits ∧ v'.inbox = v.inbox ∧ v'.exits = v.exits := by
  cases m with
  | deposit _ _ live => rw [f] at live; cases live
  | settle _ _ _ live => rw [f] at live; cases live
  | windOut live => rw [f] at live; cases live
  | claim => exact ⟨f, rfl, rfl, rfl, rfl⟩
  | reclaim => exact ⟨f, rfl, rfl, rfl, rfl⟩
  | escape => exact ⟨f, rfl, rfl, rfl, rfl⟩
  | leave => exact ⟨f, rfl, rfl, rfl, rfl⟩
  | home => exact ⟨f, rfl, rfl, rfl, rfl⟩
  | note => exact ⟨f, rfl, rfl, rfl, rfl⟩
  | below => exact ⟨f, rfl, rfl, rfl, rfl⟩

/-! ## The ledger under the root -/

/-- An account's lamports. -/
def lam (a : Account) : Nat := (net a.holds native).toNat

theorem lam_int {a : Account} (g : GoodAcc a) : (lam a : Int) = net a.holds native := Int.toNat_of_nonneg (lamports_nonneg g)

/-- A record says what its account has. -/
theorem lamportsOf_enc {k : Key} {a : Account} (g : GoodAcc a) : lamportsOf (enc k a) = lam a := by
  cases g with
  | svm l x h => simp [lamportsOf, enc, lam, Account.holds, net, lim_word h]
  | token l b n x h hb => simp [lamportsOf, enc, lam, Account.holds, net, hb, lim_word h]
  | mint l b n x h hb => simp [lamportsOf, enc, lam, Account.holds, net, hb, lim_word h]
  | vk v gv =>
    have tag : ∀ b : Bool, ¬ ((if b then tagFloor else tagPlain) = 1#64 ∨ (if b then tagFloor else tagPlain) = 2#64 ∨ (if b then tagFloor else tagPlain) = 3#64) ∧
        ((if b then tagFloor else tagPlain) = tagPlain ∨ (if b then tagFloor else tagPlain) = tagFloor) := by decide
    simp only [lamportsOf, enc, ite_eq_right (tag v.floor.isSome).1, ite_eq_left (tag v.floor.isSome).2, lam, Account.holds]
    have hp := gv.port
    generalize v.port = p at hp
    cases hp with
    | none => rfl
    | one n h => simp [portW, net]; rw [lim_eq] at h; omega
    | two n b m h hb => simp [portW, net, hb]; rw [lim_eq] at h; omega

/-- What left the accounts of a ledger, by the payments `m`; and what they still have. -/
def outOf : Ledger → List (Nat × Nat) → Nat
  | [], _ => 0
  | e :: l, m => out m (slot e.1) + outOf l m

def stays : Ledger → List (Nat × Nat) → Nat
  | [], _ => 0
  | e :: l, m => (lam e.2 - out m (slot e.1)) + stays l m

theorem outOf_stays {m : List (Nat × Nat)} : ∀ {l : Ledger}, (∀ e ∈ l, GoodAcc e.2) → (∀ e ∈ l, out m (slot e.1) ≤ lam e.2) →
    ((outOf l m + stays l m : Nat) : Int) = net (SolanaSquared.held l) native
  | [], _, _ => rfl
  | e :: l, g, h => by
    have ih := outOf_stays (fun x q => g x (List.mem_cons_of_mem _ q)) (fun x q => h x (List.mem_cons_of_mem _ q))
    have hl := lam_int (g e List.mem_cons_self)
    have he := h e List.mem_cons_self
    show _ = net (e.2.holds ++ SolanaSquared.held l) native
    rw [net_append, ← ih, ← hl]
    simp only [outOf, stays]
    omega

theorem outOf_nil : ∀ l : Ledger, outOf l [] = 0
  | [] => rfl
  | e :: l => by simp [outOf, out, outOf_nil l]

theorem outOf_other {i n : Nat} {m : List (Nat × Nat)} : ∀ {l : Ledger}, (∀ e ∈ l, slot e.1 ≠ i) → outOf l ((i, n) :: m) = outOf l m
  | [], _ => rfl
  | e :: l, h => by
    simp only [outOf, out, (h e List.mem_cons_self).symm, ite_false, Nat.zero_add, outOf_other fun x q => h x (List.mem_cons_of_mem _ q)]

/-- One more payment to an account: no two have a place. -/
theorem outOf_cons {e : Key × Account} {n : Nat} {m : List (Nat × Nat)} : ∀ {l : Ledger}, l.Pairwise (fun a b => slot a.1 ≠ slot b.1) → e ∈ l →
    outOf l ((slot e.1, n) :: m) = outOf l m + n
  | x :: l, p, q => by
    obtain ⟨p₁, p₂⟩ := List.pairwise_cons.1 p
    rcases List.mem_cons.1 q with rfl | q
    · simp only [outOf, out, ite_true, outOf_other fun y hy => (p₁ y hy).symm]; omega
    · simp only [outOf, out, (p₁ e q).symm, ite_false, outOf_cons p₂ q]; omega

theorem stays_ge {e : Key × Account} {m : List (Nat × Nat)} : ∀ {l : Ledger}, e ∈ l → lam e.2 - out m (slot e.1) ≤ stays l m
  | x :: l, q => by
    rcases List.mem_cons.1 q with rfl | q
    · simp only [stays]; omega
    · have := stays_ge (m := m) q; simp only [stays]; omega

/-- What two accounts still have is among what all have. -/
theorem stays_two {e f : Key × Account} {m : List (Nat × Nat)} : ∀ {l : Ledger}, l.Pairwise (fun a b => slot a.1 ≠ slot b.1) → e ∈ l → f ∈ l → slot e.1 ≠ slot f.1 →
    (lam e.2 - out m (slot e.1)) + (lam f.2 - out m (slot f.1)) ≤ stays l m
  | x :: l, p, he, hf, ne => by
    obtain ⟨-, p⟩ := List.pairwise_cons.1 p
    rcases List.mem_cons.1 he with e1 | e1 <;> rcases List.mem_cons.1 hf with e2 | e2
    · exact absurd (by rw [e1, e2]) ne
    · have := stays_ge (m := m) e2; subst e1; simp only [stays]; omega
    · have := stays_ge (m := m) e1; subst e2; simp only [stays]; omega
    · have := stays_two (m := m) p e1 e2 ne; simp only [stays]; omega

/-- No two accounts have a place. -/
theorem one_at_place {e x : Key × Account} : ∀ {l : Ledger}, l.Pairwise (fun a b => slot a.1 ≠ slot b.1) → x ∈ l → e ∈ l → slot x.1 = slot e.1 → x = e
  | z :: l, q, hx, he, px => by
    obtain ⟨q₁, q₂⟩ := List.pairwise_cons.1 q
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 he with rfl | he'
    · rfl
    · exact absurd px (q₁ _ he')
    · exact absurd px.symm (q₁ _ hx')
    · exact one_at_place q₂ hx' he' px

/-- What the last settlement left: `s` is the ledger under the vault's root, holds what its own vault backs, and that is what batches took in
less what they paid out. -/
structure Under (H : Comp) (Q : Asked) (v : Vault) (s : L2State) : Prop where
  good : Good s
  within : StateIn H Q s
  asked : RootIn H Q s
  root : v.root = rootOf H s
  backed : Backed s
  vault : net s.vault native = (v.taken : Int) - amt v.exits

/-- For this direction only the width of each key matters. -/
theorem opens_state_of_keys (nb : ¬ Broken H Q) {s : L2State} (keys : ∀ e ∈ s.accounts, Narrow e.1) (within : LedgerIn H Q s.accounts) (asked : RootIn H Q s) {i : Nat} {R : List Dg} (h : Opens H Q (rootOf H s) i R) :
    ∃ e ∈ s.accounts, slot e.1 = i ∧ enc e.1 e.2 = R := by
  obtain ⟨k, acc, done, reg, x, y, hh, rfl, hR, ⟨len, p⟩, h₁, h₂, e⟩ := h
  have e' : chain H [chain H [acc, done, x], reg, y] = chain H [nar (header (commit H) s).accountTreeRoot, mapRoot H (setLeaf H s.registry),
      ⟨vaultW s.vault, w64 s.slot, w64 s.bondPool, 0#64⟩] := by
    rw [← e]; simp only [rootOf, headerRoot, header, commit, nar_wide]
  have t := (List.cons.inj (chain_eq nb h₂ asked.2 e')).1
  simp only [header, commit, nar_wide] at t
  have a := (List.cons.inj (chain_eq nb h₁ asked.1 t)).1
  have leaf := found_opens nb (val_of hh len hR) p within.tree a
  obtain ⟨b, gb, eb⟩ := get_of_leaf nb hR hh keys within.records leaf
  exact ⟨_, mem_of_get_at gb, slot_wide k, eb⟩

/-- A record that opens under the root of the state `s` is an account of it. -/
theorem opens_state (nb : ¬ Broken H Q) {s : L2State} (good : GoodLedger s.accounts) (within : LedgerIn H Q s.accounts) (asked : RootIn H Q s) {i : Nat} {R : List Dg} (h : Opens H Q (rootOf H s) i R) :
    ∃ e ∈ s.accounts, slot e.1 = i ∧ enc e.1 e.2 = R :=
  opens_state_of_keys nb good.keys within asked h

/-- **A record that opens is an account of the ledger.** Nobody escapes with what the settled state does not have. -/
theorem opens_account (nb : ¬ Broken H Q) {v : Vault} {s : L2State} (u : Under H Q v s) {i : Nat} {R : List Dg} (h : Opens H Q v.root i R) :
    ∃ e ∈ s.accounts, slot e.1 = i ∧ enc e.1 e.2 = R :=
  opens_state nb u.good.ledger u.within.ledger u.asked (by rw [← u.root]; exact h)

/-- **One place of one root has one record.** -/
theorem opened_unique (nb : ¬ Broken H Q) {root : Dg} {i : Nat} {R R' : List Dg} (h : Opens H Q root i R) (h' : Opens H Q root i R') : R = R' := by
  obtain ⟨k, acc, done, reg, x, y, hh, rfl, hR, ⟨len, p⟩, h₁, h₂, e⟩ := h
  obtain ⟨k', acc', done', reg', x', y', hh', ek, hR', ⟨len', p'⟩, h₁', h₂', e'⟩ := h'
  have top := (List.cons.inj (chain_eq nb h₂ h₂' (e.symm.trans e'))).1
  have same := (List.cons.inj (chain_eq nb h₁ h₁' top)).1
  subst same
  exact chain_eq nb hR hR' (found_unique nb (val_of hh len hR) (by rw [ek]; exact val_of hh' len' hR') p p')

/-- What goes home is of accounts of the ledger, one or two, and no two places are one. -/
theorem Lies.accounts (nb : ¬ Broken H Q) {v : Vault} {s : L2State} (u : Under H Q v s) {k : Dg} {went : List (Nat × Dg)} {n : Nat} {ds : List (Nat × Nat × Nat)} (h : Lies H Q k went v.root n ds) :
    (∃ e ∈ s.accounts, ds = [(slot e.1, n, lam e.2)]) ∨
      ∃ e ∈ s.accounts, ∃ i ∈ s.accounts, ∃ a b, slot e.1 ≠ slot i.1 ∧ ds = [(slot e.1, a, lam e.2), (slot i.1, b, lam i.2)] ∧ n = a + b := by
  have sol_ : ∀ {k x m a b c : Dg}, m.a = 1#64 → lamportsOf [k, x, m, a, b, c] = m.b.toNat := fun h => by simp [lamportsOf, h]
  cases h with
  | here _ _ x m a b c sol opens =>
    obtain ⟨e, he, ps, q⟩ := opens_account nb u opens
    refine .inl ⟨e, he, ?_⟩
    rw [ps, ← lamportsOf_enc (k := e.1) (u.good.ledger.accounts e he), q, sol_ sol]
  | further _ _ x m a b c i x' m' fl cm pt n' ds' sol opens inst keyed there =>
    obtain ⟨e, he, ps, q⟩ := opens_account nb u opens
    obtain ⟨f, hf, pf, r⟩ := opens_account nb u inst
    refine .inr ⟨e, he, f, hf, _, _, fun same => ?_, ?_, rfl⟩
    · obtain rfl := one_at_place u.good.ledger.slots he hf same
      rw [q] at r
      simp only [List.cons.injEq] at r
      rw [← r.2.2.1] at keyed
      rcases keyed with t | t <;> rw [t] at sol <;> exact absurd sol (by decide)
    · rw [ps, pf, ← lamportsOf_enc (k := e.1) (u.good.ledger.accounts e he), q, sol_ sol, ← lamportsOf_enc (k := f.1) (u.good.ledger.accounts f hf), r]

/-- One more payment within what an account had leaves each account within what it had. -/
theorem out_within {l : Ledger} (sl : l.Pairwise fun a b => slot a.1 ≠ slot b.1) {e : Key × Account} {n : Nat} {m : List (Nat × Nat)} (he : e ∈ l) (fits : out m (slot e.1) + n ≤ lam e.2)
    (low : ∀ x ∈ l, out m (slot x.1) ≤ lam x.2) : ∀ x ∈ l, out ((slot e.1, n) :: m) (slot x.1) ≤ lam x.2 := fun x hx => by
  have hb := low x hx
  by_cases q : slot e.1 = slot x.1
  · obtain rfl := one_at_place sl he hx q
    simp only [out, ite_true]; omega
  · simp only [out, q, ite_false]; omega

/-- **What left the vault left its accounts, and none more than it had.** -/
theorem left_is (nb : ¬ Broken H Q) {v : Vault} (h : Reached H Q N vault v) : ∀ {s : L2State}, Under H Q v s →
    v.left = outOf s.accounts v.escaped ∧ ∀ e ∈ s.accounts, out v.escaped (slot e.1) ≤ lam e.2 := by
  induction h with
  | opened => intro s _; simp [Vault.left, outOf_nil, out]
  | @then_ v v' ps now r m ih =>
    intro s u
    have k := reached_kept r
    cases m with
    | deposit back n live => simp [Vault.left, (k.live live).2, outOf_nil, out]
    | settle _ _ _ live => simp [Vault.left, (k.live live).2, outOf_nil, out]
    | windOut live => simp [Vault.left, (k.live live).2, outOf_nil, out]
    | claim => exact ih ⟨u.good, u.within, u.asked, u.root, u.backed, u.vault⟩
    | reclaim => exact ih ⟨u.good, u.within, u.asked, u.root, u.backed, u.vault⟩
    | escape i to R p n frozen opens takes some_ fits within rich =>
      have u' : Under H Q v s := ⟨u.good, u.within, u.asked, u.root, u.backed, u.vault⟩
      obtain ⟨l, b⟩ := ih u'
      obtain ⟨e, m, rfl, rfl⟩ := opens_account nb u' opens
      have c := outOf_cons (n := n) (m := v.escaped) u.good.ledger.slots m
      rw [lamportsOf_enc (u.good.ledger.accounts e m)] at fits
      refine ⟨?_, fun x hx => ?_⟩
      · simp only [Vault.left, List.map_cons, List.sum_cons] at l ⊢; omega
      · have hb := b x hx
        by_cases q : slot e.1 = slot x.1
        · obtain rfl := one_at_place u.good.ledger.slots m hx q
          simp only [out, ite_true]; omega
        · simp only [out, q, ite_false]; omega
    | leave k' x m fl cm pt to com n t d0 began slot' frozen opens keyed unshown clock when at_ moves shown fits within rich =>
      have u' : Under H Q v s := ⟨u.good, u.within, u.asked, u.root, u.backed, u.vault⟩
      obtain ⟨l, b⟩ := ih u'
      obtain ⟨e, m, pl, q⟩ := opens_account nb u' opens
      rw [← pl] at fits ⊢
      rw [← q] at fits
      have c := outOf_cons (n := n) (m := v.escaped) u.good.ledger.slots m
      rw [lamportsOf_enc (u.good.ledger.accounts e m)] at fits
      refine ⟨?_, fun x hx => ?_⟩
      · simp only [Vault.left, List.map_cons, List.sum_cons] at l ⊢; omega
      · have hb := b x hx
        by_cases q : slot e.1 = slot x.1
        · obtain rfl := one_at_place u.good.ledger.slots m hx q
          simp only [out, ite_true]; omega
        · simp only [out, q, ite_false]; omega
    | home k' n ds frozen lies once new fits within rich =>
      have u' : Under H Q v s := ⟨u.good, u.within, u.asked, u.root, u.backed, u.vault⟩
      obtain ⟨l, b⟩ := ih u'
      have sl := u.good.ledger.slots
      rcases lies.accounts nb u' with ⟨e, he, rfl⟩ | ⟨e, he, f, hf, x, y, ne, rfl, rfl⟩
      · have w := fits _ List.mem_cons_self
        refine ⟨?_, out_within sl he w b⟩
        have := outOf_cons (n := n) (m := v.escaped) sl he
        simp only [Vault.left, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.sum_cons] at l ⊢; omega
      · have w := fits _ List.mem_cons_self
        have w' := fits _ (List.mem_cons_of_mem _ List.mem_cons_self)
        dsimp only at w w'
        have b' := out_within sl hf w' b
        have o1 := outOf_cons (n := y) (m := v.escaped) sl hf
        have o2 := outOf_cons (n := x) (m := (slot f.1, y) :: v.escaped) sl he
        have w2 : out ((slot f.1, y) :: v.escaped) (slot e.1) + x ≤ lam e.2 := by simp only [out, ne.symm, ite_false]; omega
        refine ⟨?_, out_within sl he w2 b'⟩
        simp only [Vault.left, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.sum_cons] at l ⊢; omega
    | note k' x m fl cm pt to nf₀ nf₁ n frozen opens keyed shown new two some_ fits within rich =>
      have u' : Under H Q v s := ⟨u.good, u.within, u.asked, u.root, u.backed, u.vault⟩
      obtain ⟨l, b⟩ := ih u'
      obtain ⟨e, m, pl, q⟩ := opens_account nb u' opens
      rw [← pl] at fits ⊢
      rw [← q] at fits
      have c := outOf_cons (n := n) (m := v.escaped) u.good.ledger.slots m
      rw [lamportsOf_enc (u.good.ledger.accounts e m)] at fits
      refine ⟨?_, fun x hx => ?_⟩
      · simp only [Vault.left, List.map_cons, List.sum_cons] at l ⊢; omega
      · have hb := b x hx
        by_cases q : slot e.1 = slot x.1
        · obtain rfl := one_at_place u.good.ledger.slots m hx q
          simp only [out, ite_true]; omega
        · simp only [out, q, ite_false]; omega
    | below i x' m fl cm pt to nm st us q j R p paid n frozen inst keyed nested opens takes some_ fits within rich =>
      have u' : Under H Q v s := ⟨u.good, u.within, u.asked, u.root, u.backed, u.vault⟩
      obtain ⟨l, b⟩ := ih u'
      obtain ⟨e, m, pl, q⟩ := opens_account nb u' inst
      rw [← pl] at fits ⊢
      rw [← q] at fits
      have c := outOf_cons (n := n) (m := v.escaped) u.good.ledger.slots m
      rw [lamportsOf_enc (u.good.ledger.accounts e m)] at fits
      refine ⟨?_, fun x hx => ?_⟩
      · simp only [Vault.left, List.map_cons, List.sum_cons] at l ⊢; omega
      · have hb := b x hx
        by_cases q : slot e.1 = slot x.1
        · obtain rfl := one_at_place u.good.ledger.slots m hx q
          simp only [out, ite_true]; omega
        · simp only [out, q, ite_false]; omega

/-- **No account is paid more than it had.** -/
theorem escapes_within (nb : ¬ Broken H Q) {v : Vault} (h : Reached H Q N vault v) {s : L2State} (u : Under H Q v s) :
    ∀ e ∈ s.accounts, out v.escaped (slot e.1) ≤ lam e.2 := (left_is nb h u).2

/-- **A frozen vault pays everybody.** Its lamports are at least the deposits no batch took and nobody reclaimed, the settled exits
nobody claimed, and what every account still has, all together. -/
theorem windout_solvent {v : Vault} (h : Reached H Q N vault v) {s : L2State} (u : Under H Q v s) :
    Broken H Q ∨ still v.untaken v.inbox v.reclaimed + still v.exits 0 v.claimed + stays s.accounts v.escaped ≤ v.lamports := by
  by_cases nb : Broken H Q
  · exact .inl nb
  have k := reached_kept h
  obtain ⟨l, low⟩ := left_is nb h u
  have a := gone_still v.untaken v.inbox v.reclaimed
  have b := gone_still v.exits 0 v.claimed
  have c := outOf_stays u.good.ledger.accounts low
  have d := amt_take_drop v.deposits v.inbox
  have e := u.backed
  have f := u.vault
  have g := k.sum
  have i := k.covered
  unfold Backed supply at e
  simp only [ite_true] at e
  simp only [Vault.untaken, Vault.taken] at *
  right; omega

/-! ## Nothing is locked -/

/-- Distinct places suffice even for accounts with additional kinds of assets. -/
theorem state_opens_of_slots (nb : ¬ Broken H Q) {s : L2State} (slots : s.accounts.Pairwise fun a b => slot a.1 ≠ slot b.1) (within : LedgerIn H Q s.accounts) (asked : RootIn H Q s) {e : Key × Account} (m : e ∈ s.accounts) :
    Opens H Q (rootOf H s) (slot e.1) (enc e.1 e.2) := by
  have leaf : accLeaf H s.accounts (slot e.1) = chain H (enc e.1 e.2) := by
    unfold accLeaf
    split
    · rename_i x hx
      have mx := List.mem_of_find?_eq_some hx
      have px : slot x.1 = slot e.1 := by simpa using List.find?_some hx
      rw [one_at_place slots mx m px]
    · rename_i hx
      exact absurd (List.find?_eq_none.1 hx e m) (by simp)
  have p := whole_found nb within.tree (i := slot e.1) (by rw [leaf]; exact (enc_val (within.records e m)).ne_zero nb)
  rw [leaf] at p
  have head : (enc e.1 e.2).head? = some (nar e.1) := by
    obtain ⟨k, a⟩ := e
    cases a with
    | svm l t x => cases t with
      | none => rfl
      | some t => obtain ⟨_, _⟩ := t; rfl
    | mint => rfl
    | vk => rfl
  refine ⟨nar e.1, mapRoot H (accLeaf H s.accounts), mapRoot H (setLeaf H s.done), mapRoot H (setLeaf H s.registry),
    ⟨w64 s.fees, w64 s.inbox, 0#64, 0#64⟩, ⟨vaultW s.vault, w64 s.slot, w64 s.bondPool, 0#64⟩, head, rfl, within.records e m, ⟨enc_two _ _, p⟩, asked.1, ?_, ?_⟩
  · have := asked.2; simpa only [header, commit, nar_wide] using this
  · simp only [rootOf, headerRoot, header, commit, nar_wide]

/-- Each account of a state opens under its root. -/
theorem state_opens (nb : ¬ Broken H Q) {s : L2State} (good : GoodLedger s.accounts) (within : LedgerIn H Q s.accounts) (asked : RootIn H Q s) {e : Key × Account} (m : e ∈ s.accounts) :
    Opens H Q (rootOf H s) (slot e.1) (enc e.1 e.2) :=
  state_opens_of_slots nb good.slots within asked m

/-- **Each account of the ledger opens**: whoever has the ledger has the path. -/
theorem account_opens (nb : ¬ Broken H Q) {v : Vault} {s : L2State} (u : Under H Q v s) {e : Key × Account} (m : e ∈ s.accounts) :
    Opens H Q v.root (slot e.1) (enc e.1 e.2) := by
  rw [u.root]; exact state_opens nb u.good.ledger u.within.ledger u.asked m

/-- **A dead committee locks nothing.** Once the lease and the slots past it are over with no batch settled, anybody freezes the vault. And in
a frozen vault, whatever left it before: each deposit no batch took goes back, each settled exit is claimed, each account of the
ledger pays whatever its holder may take of what it still has, and each account of a program that came down goes home, unless its instance's own key took what was held for it. None of these moves asks the committee or the operator. -/
theorem no_permanent_lock_under_dead_committee (nb : ¬ Broken H Q) {v : Vault} (h : Reached H Q N vault v) (now : Nat) :
    (v.frozen = false → v.settledAt + v.lease + v.wind < now → Moves H Q N vault now v [] { v with frozen := true }) ∧
    (v.frozen = true → ∀ {s : L2State}, Under H Q v s →
      (∀ i to n, v.inbox ≤ i → v.deposits[i]? = some (to, n) → i ∉ v.reclaimed → ∃ v', Moves H Q N vault now v [(to, n)] v') ∧
      (∀ i to n, v.exits[i]? = some (to, n) → i ∉ v.claimed → ∃ v', Moves H Q N vault now v [(to, n)] v') ∧
      (∀ e ∈ s.accounts, ∀ p to n, Takes H Q N vault (enc e.1 e.2) (out v.escaped (slot e.1)) p to n → 0 < n → out v.escaped (slot e.1) + n ≤ lam e.2 →
        ∃ v', Moves H Q N vault now v [(to, n)] v') ∧
      (∀ k n ds, Lies H Q k v.went v.root n ds → slotOf k ∉ v.escaped.map (·.1) → (∀ d ∈ ds.tail, (d.1, placeBelow (slotOf k)) ∉ v.shown) → (∀ d ∈ ds, out v.escaped d.1 + d.2.1 ≤ d.2.2) → ∃ v', Moves H Q N vault now v [(k, n)] v')) := by
  refine ⟨fun live late => .windOut v live late, fun f s u => ?_⟩
  have sol := (windout_solvent h u).resolve_left nb
  refine ⟨fun i to n un is fresh => ?_, fun i to n is fresh => ?_, fun e m p to n takes pos fits => ?_, fun k n ds lies once new fits => ?_⟩
  · have := still_ge fresh v.untaken v.inbox un (by rw [Vault.untaken, List.getElem?_drop, show v.inbox + (i - v.inbox) = i by omega]; exact is)
    exact ⟨_, .reclaim v i to n f un is fresh (by omega)⟩
  · have := still_ge fresh v.exits 0 (Nat.zero_le _) (by simpa using is)
    exact ⟨_, .claim v i to n is fresh (by omega)⟩
  · have g := u.good.ledger.accounts e m
    have here := stays_ge (m := v.escaped) m
    obtain ⟨l, low⟩ := left_is nb h u
    have c := outOf_stays u.good.ledger.accounts low
    have b := u.backed
    have w := u.vault
    unfold Backed supply at b
    simp only [ite_true] at b
    exact ⟨_, .escape v (slot e.1) to (enc e.1 e.2) p n f (account_opens nb u m) takes pos (by rw [lamportsOf_enc g]; exact fits) (by omega) (by omega)⟩
  · obtain ⟨l, low⟩ := left_is nb h u
    have c := outOf_stays u.good.ledger.accounts low
    have b := u.backed
    have w := u.vault
    unfold Backed supply at b
    simp only [ite_true] at b
    have there : n ≤ stays s.accounts v.escaped := by
      rcases lies.accounts nb u with ⟨e, he, rfl⟩ | ⟨e, he, i, hi, x, y, ne, rfl, rfl⟩
      · have := fits _ List.mem_cons_self
        have := stays_ge (m := v.escaped) he
        dsimp only at *; omega
      · have a := fits _ List.mem_cons_self
        have a' := fits _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have := stays_two (m := v.escaped) u.good.ledger.slots he hi ne
        dsimp only at a a'; omega
    exact ⟨_, .home v k n ds f lies once new fits (by omega) (by omega)⟩

/-! ## A freeze takes no account from its holder -/

/-- The holder of the key L1 saw in `p` signs for `to`: the consent, or for a treasury this update of it. (A key that L1 knows by proofs alone proves its
exit instead: `every_vk_account_can_escape_frozen_vault`.) -/
def Agrees (H : Comp) (Q : Asked) (N : Native M) (vault k x to : Dg) : Seen M → Prop
  | .signer pk => N.signs pk (wide (consentFor H vault k to)) = true
  | .program _ _ owner _ _ => N.signs owner (wide (consentFor H vault k to)) = true
  | .vault _ _ owner i o _ => N.signs owner (wide (releaseTo H vault k to i o)) = true
  | .oneTime _ _ => ∃ ps path, LastSigns H Q x (consentFor H vault k to) ps path
  | .tx _ | .proof | .address _ => False

theorem keyed_vk (k : Key) (v : VkAccount) : ∃ m fl pt, enc k (.vk v) = [nar k, nar v.vk, m, fl, nar v.commitment, pt] ∧ Keyed m ∧
    (m.a = tagPlain ∨ m.a = tagFloor) := by
  refine ⟨_, _, _, rfl, ?_, ?_⟩ <;> cases v.floor <;> simp [Keyed]

/-- **Whoever could take lamports out of an account by a leg can take as many out of the frozen vault**, by the same key. `p` is the evidence with
which L1 would have accepted the leg `st` from the account's settled state. Nothing is asked of the committee, and nothing of the holder but
the key and, for an account with a floor, the same run of its program or the same update of its circuit. -/
theorem taken_as_by_a_leg {inst : Dg} {k : Key} {v : VkAccount} (gv : GoodVk v) {st : LegStatement} {p : Seen M}
    (leg : (l1Backend H Q N inst).leg v.vk st p = true) (from_ : st.before = v.commitment) (outward : net (ofDeltas st.deltas) native < 0)
    (rich : -net (ofDeltas st.deltas) native ≤ lam (.vk v)) {to : Dg} (agrees : Agrees H Q N vault (nar k) (nar v.vk) to p) :
    ∃ p' n, Takes H Q N vault (enc k (.vk v)) 0 p' to n ∧ 0 < n ∧ n ≤ lam (.vk v) ∧ -net (ofDeltas st.deltas) native ≤ n := by
  obtain ⟨m, fl, pt, e, keyed, tag⟩ := keyed_vk k v
  have all : lamportsOf (enc k (.vk v)) = lam (.vk v) := lamportsOf_enc (.vk v gv)
  have pos : 0 < lam (.vk v) := by omega
  simp only [l1Backend, decide_eq_true_eq] at leg
  obtain ⟨tx, key, com, d0, a, d1, before, x, nonce, slot, ev, rfl, h⟩ := leg
  have ex : nar v.vk = x := by rw [ev, nar_wide]
  have eb : nar v.commitment = before := by rw [← from_]; exact nar_wide _
  rw [e, ex, eb] at all ⊢
  rw [ex] at agrees
  cases p with
  | signer pk =>
    obtain ⟨made, rfl, _⟩ := h
    exact ⟨_, _, .signer _ _ _ _ _ to 0 pk keyed made agrees, by omega, by omega, by omega⟩
  | oneTime ps path =>
    obtain ⟨ps', path', sig⟩ := agrees
    exact ⟨_, _, .oneTime _ _ _ _ _ _ to 0 ps' path' keyed sig, by omega, by omega, by omega⟩
  | program prog circuit owner i o =>
    obtain ⟨made, rfl, run, rfl, _, _⟩ := h
    rcases tag with plain | floored
    · exact ⟨_, _, .owner _ _ _ _ _ to 0 prog circuit owner i o plain made agrees, by omega, by omega, by omega⟩
    · exact ⟨_, _, .runs _ _ _ _ to 0 prog circuit owner i o floored made run agrees, by omega, by omega, by omega⟩
  | vault floor circuit owner i o ws =>
    obtain ⟨made, rfl, sat, rfl, rfl, ⟨rfl, rfl, moved⟩, _⟩ := h
    have q : net (ofDeltas (legSt tx key (N.cell o) d0 0#64 0#64 (N.cell i) nonce slot).deltas) native = d0.toInt := by
      simp [legSt, deltasOf, ofDeltas, net]
    rw [q] at outward rich ⊢
    obtain ⟨n, rfl⟩ : ∃ n, o = i + n := ⟨o - i, by omega⟩
    exact ⟨_, n, .treasury _ _ _ _ to 0 floor circuit owner i n ws keyed made (by simpa using sat) (by simpa [Agrees] using agrees),
      by omega, by omega, by omega⟩
  | tx m => exact absurd h id
  | proof => exact absurd agrees id
  | address => exact absurd agrees id

/-- **A freeze takes no account from its holder**: in a frozen vault that has paid an account nothing yet, whoever could have moved lamports out of
it by a leg on L1 is paid at least as many. -/
theorem who_could_move_it_can_leave (nb : ¬ Broken H Q) {v : Vault} (h : Reached H Q N vault v) (now : Nat) (f : v.frozen = true) {s : L2State}
    (u : Under H Q v s) {inst : Dg} {k : Key} {w : VkAccount} (here : (k, .vk w) ∈ s.accounts) (whole : out v.escaped (slot k) = 0)
    {st : LegStatement} {p : Seen M} (leg : (l1Backend H Q N inst).leg w.vk st p = true) (from_ : st.before = w.commitment)
    (outward : net (ofDeltas st.deltas) native < 0) (rich : -net (ofDeltas st.deltas) native ≤ lam (.vk w)) {to : Dg}
    (agrees : Agrees H Q N vault (nar k) (nar w.vk) to p) :
    ∃ v' n, Moves H Q N vault now v [(to, n)] v' ∧ -net (ofDeltas st.deltas) native ≤ n := by
  have gv : GoodVk w := by have g := u.good.ledger.accounts _ here; cases g; assumption
  obtain ⟨p', n, takes, pos, fits, le⟩ := taken_as_by_a_leg gv leg from_ outward rich agrees
  obtain ⟨v', m⟩ := ((no_permanent_lock_under_dead_committee nb h now).2 f u).2.2.1 _ here p' to n (by rw [whole]; exact takes) pos (by
    show out v.escaped (slot k) + n ≤ lam (.vk w); rw [whole]; omega)
  exact ⟨v', n, m, le⟩

/-! ## An account goes on by proofs -/

/-- The slot shown is the settled ledger's. -/
theorem clock_true (nb : ¬ Broken H Q) {v : Vault} {s : L2State} (u : Under H Q v s) {began : Word} (h : Clock H Q v.root began) : began.toNat = s.slot := by
  obtain ⟨a, reg, vlt, bond, hq, e⟩ := h
  have e' : chain H [a, reg, ⟨vlt, began, bond, 0#64⟩] = chain H [nar (header (commit H) s).accountTreeRoot, mapRoot H (setLeaf H s.registry),
      ⟨vaultW s.vault, w64 s.slot, w64 s.bondPool, 0#64⟩] := by
    rw [← e, u.root]; simp only [rootOf, headerRoot, header, commit, nar_wide]
  have t := (List.cons.inj (List.cons.inj (List.cons.inj (chain_eq nb hq u.asked.2 e')).2).2).1
  simp only [Dg.mk.injEq] at t
  rw [t.2.1]
  exact Nat.mod_eq_of_lt u.good.slot

/-- Whoever has the ledger shows its slot. -/
theorem clock_opens {v : Vault} {s : L2State} (u : Under H Q v s) : Clock H Q v.root (w64 s.slot) :=
  ⟨_, _, _, _, u.asked.2, by rw [u.root]; simp only [rootOf, headerRoot, header, commit, nar_wide]⟩

/-- A proved exit is a leg L1 accepts of the account's own key, as it would a live ledger's. -/
theorem proved_leg {k x to before com : Dg} {d0 nonce slot : Word} (h : N.proves x (exitLeg H vault k x to before com d0 nonce slot) = true) :
    (l1Backend H Q N vault).leg (wide x) (legSt (exitTx H vault k to) k com d0 0#64 0#64 before nonce slot) .proof = true := by
  simp only [l1Backend, decide_eq_true_eq]
  exact ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, h⟩

/-- `every_vk_account_can_escape_frozen_vault`, with what the vault has as before: its clock, and what was shown of accounts that hold for others. So the next leg has the same premises. -/
theorem vk_account_leaves (nb : ¬ Broken H Q) {v : Vault} (h : Reached H Q N vault v) (f : v.frozen = true) {s : L2State}
    (u : Under H Q v s) {k : Key} {w : VkAccount} (here : (k, .vk w) ∈ s.accounts) (unshown : ∀ e ∈ v.shown, e.1 ≠ slot k) {now t n : Nat} {to com : Dg} {d0 slot' : Word}
    (when : v.settledAt ≤ t ∧ t ≤ now ∧ now ≤ t + proofAge) (at_ : slot'.toNat = s.slot + (t - v.settledAt)) (moves : d0.toInt = -(n : Int))
    (shown : N.proves (nar w.vk) (exitLeg H vault (nar k) (nar w.vk) to (stand v.went (slot k) (nar w.commitment)) com d0
      (w64 w.nonce + w64 (legs v.went (slot k))) slot') = true)
    (fits : out v.escaped (slot k) + n ≤ lam (.vk w)) :
    ∃ v', Moves H Q N vault now v [(to, n)] v' ∧ v'.frozen = true ∧ Under H Q v' s ∧ out v'.escaped (slot k) = out v.escaped (slot k) + n ∧
      stand v'.went (slot k) (nar w.commitment) = com ∧ legs v'.went (slot k) = legs v.went (slot k) + 1 ∧ v'.settledAt = v.settledAt ∧ v'.shown = v.shown := by
  have g := u.good.ledger.accounts _ here
  have open_ := account_opens nb u here
  have still_ := stays_ge (m := v.escaped) here
  obtain ⟨l, low⟩ := left_is nb h u
  have sol := (windout_solvent h u).resolve_left nb
  have c := outOf_stays u.good.ledger.accounts low
  have b := u.backed
  have hv := u.vault
  unfold Backed supply at b
  simp only [ite_true] at b
  have all := lamportsOf_enc (k := k) g
  obtain ⟨m, fl, pt, e, keyed, _⟩ := keyed_vk k w
  have mb : m.b = w64 w.nonce := by
    have := e; simp only [enc, List.cons.injEq] at this; rw [← this.2.2.1]
  have pl : slotOf (nar k) = slot k := rfl
  simp only at open_ still_
  rw [e] at open_ all
  refine ⟨_, .leave v (nar k) (nar w.vk) m fl (nar w.commitment) pt to com n t d0 (w64 s.slot) slot' f open_ keyed unshown (clock_opens u) when
    (by rw [at_, w64_toNat u.good.slot]) moves (by rw [mb]; exact shown) (by rw [all]; exact fits) (by omega) (by omega), f,
    ⟨u.good, u.within, u.asked, u.root, u.backed, u.vault⟩, ?_, ?_, ?_, rfl, rfl⟩
  · simp only [out, pl, ite_true]; omega
  · simp only [stand, pl, ite_true]
  · simp only [legs, pl, List.countP_cons, beq_self_eq_true, ite_true]

/-- **Every account of a key can leave a frozen vault by its own key.** The holder has a proof under the key, whatever kind of key it is, of a leg that takes the account from
the commitment it stands at, for a slot the ledger's clock has come to, and releases `n` lamports to `to`. If the account still has them, the vault pays them, whatever
it paid before; and the account stands where the leg left it, so the holder goes on from there. Nobody else is asked for anything. -/
theorem every_vk_account_can_escape_frozen_vault (nb : ¬ Broken H Q) {v : Vault} (h : Reached H Q N vault v) (f : v.frozen = true) {s : L2State}
    (u : Under H Q v s) {k : Key} {w : VkAccount} (here : (k, .vk w) ∈ s.accounts) (unshown : ∀ e ∈ v.shown, e.1 ≠ slot k) {now t n : Nat} {to com : Dg} {d0 slot' : Word}
    (when : v.settledAt ≤ t ∧ t ≤ now ∧ now ≤ t + proofAge) (at_ : slot'.toNat = s.slot + (t - v.settledAt)) (moves : d0.toInt = -(n : Int))
    (shown : N.proves (nar w.vk) (exitLeg H vault (nar k) (nar w.vk) to (stand v.went (slot k) (nar w.commitment)) com d0
      (w64 w.nonce + w64 (legs v.went (slot k))) slot') = true)
    (fits : out v.escaped (slot k) + n ≤ lam (.vk w)) :
    ∃ v', Moves H Q N vault now v [(to, n)] v' ∧ v'.frozen = true ∧ Under H Q v' s ∧ out v'.escaped (slot k) = out v.escaped (slot k) + n ∧
      stand v'.went (slot k) (nar w.commitment) = com ∧ legs v'.went (slot k) = legs v.went (slot k) + 1 := by
  obtain ⟨v', m, f', u', o, st, l, _⟩ := vk_account_leaves nb h f u here unshown when at_ moves shown fits
  exact ⟨v', m, f', u', o, st, l⟩

/-- With one leg for all it still has, nothing stays behind. -/
theorem leaves_whole (nb : ¬ Broken H Q) {v : Vault} (h : Reached H Q N vault v) (f : v.frozen = true) {s : L2State}
    (u : Under H Q v s) {k : Key} {w : VkAccount} (here : (k, .vk w) ∈ s.accounts) (unshown : ∀ e ∈ v.shown, e.1 ≠ slot k) {now t : Nat} {to com : Dg} {d0 slot' : Word}
    (when : v.settledAt ≤ t ∧ t ≤ now ∧ now ≤ t + proofAge) (at_ : slot'.toNat = s.slot + (t - v.settledAt))
    (moves : d0.toInt = -((lam (.vk w) - out v.escaped (slot k) : Nat) : Int))
    (shown : N.proves (nar w.vk) (exitLeg H vault (nar k) (nar w.vk) to (stand v.went (slot k) (nar w.commitment)) com d0
      (w64 w.nonce + w64 (legs v.went (slot k))) slot') = true) :
    ∃ v', Moves H Q N vault now v [(to, lam (.vk w) - out v.escaped (slot k))] v' ∧ out v'.escaped (slot k) = lam (.vk w) := by
  have le := escapes_within nb h u _ here
  simp only at le
  obtain ⟨v', m, _, _, o, _⟩ := every_vk_account_can_escape_frozen_vault nb h f u here unshown when at_ moves shown (by omega)
  exact ⟨v', m, by omega⟩

/-- **A proved exit is one the account's floor allows**, as every leg of its key is. The committee's end lets nobody around a floor. -/
theorem proved_exit_keeps_the_floor {allows : Floors} {f : Digest} {x : Dg} (holds : FloorHolds (l1Backend H Q N vault) allows f (wide x))
    {k to before com : Dg} {d0 nonce slot : Word} (h : N.proves x (exitLeg H vault k x to before com d0 nonce slot) = true) :
    allows f (legSt (exitTx H vault k to) k com d0 0#64 0#64 before nonce slot) := holds _ _ (proved_leg h)

/-- **Lamports are all a vault owes.** It has nothing of any other asset, and never took any in: what an account's port holds beside lamports is of a mint of the
ledger's own, and its worth ends with the ledger. -/
theorem only_lamports_are_owed {v : Vault} {s : L2State} (u : Under H Q v s) {a : Asset} (other : a ≠ native) : net s.vault a = 0 := by
  obtain ⟨n, _, e⟩ := u.good.vault
  simp [e, net, other.symm]

/-- **A proof for one recipient pays no other**: the statement a proof is of names who is paid, and the vault, the account and the commitment it goes from. -/
#tooth tooth_a_proof_for_one_is_no_proof_for_another : ¬ Broken H Q → ∀ {k x to before com k' x' to' before' com' vault' : Dg} {d0 nonce slot d0' nonce' slot' : Word},
    ChainIn H Q Dg.zero [vault, k, to, ⟨12#64, 0#64, 0#64, 0#64⟩] → ChainIn H Q Dg.zero [vault', k', to', ⟨12#64, 0#64, 0#64, 0#64⟩] →
    ChainIn H Q Dg.zero (legOf (exitTx H vault k to) k com d0 0#64 0#64 before x vault nonce slot) →
    ChainIn H Q Dg.zero (legOf (exitTx H vault' k' to') k' com' d0' 0#64 0#64 before' x' vault' nonce' slot') →
    exitLeg H vault k x to before com d0 nonce slot = exitLeg H vault' k' x' to' before' com' d0' nonce' slot' →
    vault = vault' ∧ k = k' ∧ x = x' ∧ to = to' ∧ before = before' ∧ com = com' ∧ d0 = d0' ∧ nonce = nonce' ∧ slot = slot' := by
  intro nb k x to before com k' x' to' before' com' vault' d0 nonce slot d0' nonce' slot' ht ht' hl hl' e
  have e := chain_eq nb hl hl' e
  simp only [legOf, callOf, List.cons_append, List.nil_append, List.cons.injEq, Dg.mk.injEq, and_true, true_and] at e
  obtain ⟨et, ek, ec, ed, eb, ex, ev, en, es⟩ := e
  have t := chain_eq nb ht ht' et
  simp only [List.cons.injEq, and_true] at t
  exact ⟨ev, ek, ex, t.2.2, eb, ec, ed, en, es⟩

/-- **An account under a key nobody can show anything of does not move**: where it is no key L1 makes, signs nothing as a tree of one-time
keys, and no finished check is under it, the frozen vault pays it to nobody, and the live one accepts no leg of it. The freeze is not what locks it. -/
theorem unread_key_never_moves {inst : Dg} {k : Key} {v : VkAccount} (none_ : ∀ q, N.made q = true → nar v.vk ≠ N.vk q)
    (tree : ∀ i m ps path, ¬ SigOk H Q (nar v.vk) i m ps path) (unproved : ∀ d, N.proves (nar v.vk) d = false) :
    (∀ st p, (l1Backend H Q N inst).leg v.vk st p = false) ∧ (∀ paid p to n, ¬ Takes H Q N vault (enc k (.vk v)) paid p to n) ∧
      ∀ to before com d0 nonce slot, N.proves (nar v.vk) (exitLeg H vault (nar k) (nar v.vk) to before com d0 nonce slot) = false := by
  refine ⟨fun st p => ?_, fun paid p to n t => ?_, fun _ _ _ _ _ _ => unproved _⟩
  · refine Bool.eq_false_iff.2 fun h => ?_
    simp only [l1Backend, decide_eq_true_eq] at h
    obtain ⟨tx, key, com, d0, a, d1, before, x, nonce, slot, ev, _, h⟩ := h
    have ex : nar v.vk = x := by rw [ev, nar_wide]
    subst ex
    cases p with
    | signer pk => exact none_ _ h.1 h.2.1
    | program => exact none_ _ h.1 h.2.1
    | vault => exact none_ _ h.1 h.2.1
    | oneTime ps path => obtain ⟨_, _, h⟩ := h; exact tree _ _ _ _ h
    | tx m => exact h
    | address k => exact h
    | proof => rw [unproved] at h; cases h
  · obtain ⟨m, fl, pt, e, keyed, _⟩ := keyed_vk k v
    rw [e] at t
    generalize ex : nar v.vk = x at t none_ tree
    generalize nar v.commitment = cm at t
    cases t with
    | itself _ _ _ _ _ _ _ _ sol => rcases keyed with q | q <;> rw [q] at sol <;> exact absurd sol (by decide)
    | oneTime _ _ _ _ _ _ _ _ ps path _ sig => obtain ⟨_, _, sig⟩ := sig; exact tree _ _ _ _ sig
    | signer _ _ _ _ _ _ _ pk _ made => exact none_ _ made rfl
    | owner _ _ _ _ _ _ _ prog c o _ _ _ made => exact none_ _ made rfl
    | runs _ _ _ _ _ _ prog c o _ _ _ made => exact none_ _ made rfl
    | treasury _ _ _ _ _ _ f c o _ _ _ _ made => exact none_ _ made rfl
    | unmade => exact not_keyed _ keyed

/-! ## What an account holds for others -/

/-- What was shown stays shown. -/
theorem shown_stays {now : Nat} {v v' : Vault} {ps : List (Dg × Nat)} (m : Moves H Q N vault now v ps v') : ∀ e ∈ v.shown, e ∈ v'.shown := by
  cases m with
  | note => exact fun e h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  | below => exact fun e h => List.mem_cons_of_mem _ h
  | home => exact fun e h => List.mem_append_right _ h
  | _ => exact fun _ h => h

/-- **A note leaves a frozen vault by its spend.** The owner of a note of a shielded account has a finished check, under the account's key, of a spend out of the notes of
the state the account stands in, moving `n` lamports to `to`, with nullifiers that no note that left had. If the account still has them, the vault pays them, whatever it
paid before, and keeps the nullifiers. Nobody else is asked for anything. That the account has them whoever left before is `the_port_refuses_no_exit`. -/
theorem every_note_can_leave_frozen_vault (nb : ¬ Broken H Q) {v : Vault} (h : Reached H Q N vault v) (f : v.frozen = true) {s : L2State}
    (u : Under H Q v s) {k : Key} {w : VkAccount} (here : (k, .vk w) ∈ s.accounts) {now n : Nat} {to nf₀ nf₁ : Dg}
    (shown : N.proves (nar w.vk) (noteOut H vault (nar k) to (stand v.went (slot k) (nar w.commitment)) nf₀ nf₁ n) = true)
    (new : (slot k, nf₀) ∉ v.shown ∧ (slot k, nf₁) ∉ v.shown) (two : nf₀ ≠ nf₁) (pos : 0 < n) (fits : out v.escaped (slot k) + n ≤ lam (.vk w)) :
    ∃ v', Moves H Q N vault now v [(to, n)] v' ∧ v'.frozen = true ∧ Under H Q v' s ∧ out v'.escaped (slot k) = out v.escaped (slot k) + n ∧
      (slot k, nf₀) ∈ v'.shown ∧ (slot k, nf₁) ∈ v'.shown := by
  have g := u.good.ledger.accounts _ here
  have open_ := account_opens nb u here
  have still_ := stays_ge (m := v.escaped) here
  obtain ⟨l, low⟩ := left_is nb h u
  have sol := (windout_solvent h u).resolve_left nb
  have c := outOf_stays u.good.ledger.accounts low
  have b := u.backed
  have hv := u.vault
  unfold Backed supply at b
  simp only [ite_true] at b
  have all := lamportsOf_enc (k := k) g
  obtain ⟨m, fl, pt, e, keyed, _⟩ := keyed_vk k w
  have pl : slotOf (nar k) = slot k := rfl
  simp only at open_ still_
  rw [e] at open_ all
  refine ⟨_, .note v (nar k) (nar w.vk) m fl (nar w.commitment) pt to nf₀ nf₁ n f open_ keyed shown new two pos (by rw [all]; exact fits) (by omega) (by omega), f,
    ⟨u.good, u.within, u.asked, u.root, u.backed, u.vault⟩, ?_, List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩
  simp only [out, pl, ite_true]; omega

/-- **An account of a ledger below leaves a frozen vault**, at any depth, by what its kind asks: a record under the state that ledger is in, and what gives its lamports to
`to`, where a holder's signature names the ledger. If the vault's ledger still holds them for the account that all of it is under, the vault pays them. That it does is `LedgersOut`'s. -/
theorem every_account_below_can_leave_frozen_vault (nb : ¬ Broken H Q) {v : Vault} (h : Reached H Q N vault v) (f : v.frozen = true) {s : L2State}
    (u : Under H Q v s) {i : Key} {w : VkAccount} (here : (i, .vk w) ∈ s.accounts) {now paid n j : Nat} {to nm st : Dg} {us : List (List Dg × Nat)} {q R : List Dg} {p : Option (Seen M)}
    (nested : Nested H Q [nar i] (nameBelow H vault (nar i)) (stand v.went (slot i) (nar w.commitment)) us q nm st) (opens : Opens H Q st j R) (takes : Takes H Q N nm R paid p to n)
    (pos : 0 < n) (fits : out v.escaped (slot i) + n ≤ lam (.vk w)) :
    ∃ v', Moves H Q N vault now v [(to, n)] v' ∧ v' = { v with escaped := (slot i, n) :: v.escaped, shown := (slot i, nm) :: v.shown, lamports := v.lamports - n } ∧ Under H Q v' s := by
  have g := u.good.ledger.accounts _ here
  have open_ := account_opens nb u here
  have still_ := stays_ge (m := v.escaped) here
  obtain ⟨l, low⟩ := left_is nb h u
  have sol := (windout_solvent h u).resolve_left nb
  have c := outOf_stays u.good.ledger.accounts low
  have b := u.backed
  have hv := u.vault
  unfold Backed supply at b
  simp only [ite_true] at b
  have all := lamportsOf_enc (k := i) g
  obtain ⟨m, fl, pt, e, keyed, _⟩ := keyed_vk i w
  have pl : slotOf (nar i) = slot i := rfl
  simp only at open_ still_
  rw [e] at open_ all
  exact ⟨_, .below v (nar i) (nar w.vk) m fl (nar w.commitment) pt to nm st us q j R p paid n f open_ keyed nested opens takes pos (by rw [all]; exact fits) (by omega) (by omega), rfl,
    ⟨u.good, u.within, u.asked, u.root, u.backed, u.vault⟩⟩

/-- Some instructions later. -/
inductive Later {M : Type} (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (v : Vault) : Vault → Prop where
  | here : Later H Q N vault v v
  | then_ {w w' : Vault} {ps : List (Dg × Nat)} (now : Nat) (h : Later H Q N vault v w) (m : Moves H Q N vault now w ps w') : Later H Q N vault v w'

theorem Later.shown {v v' : Vault} (h : Later H Q N vault v v') : ∀ e ∈ v.shown, e ∈ v'.shown := by
  induction h with
  | here => exact fun _ m => m
  | then_ _ _ m ih => exact fun e x => shown_stays m e (ih e x)

/-- **No note leaves twice.** A payment by a note's spend asks for two nullifiers that the vault does not have of the account, and leaves both there for good: after it, whatever the vault did between, each of them is one that no
later payment of a note may show. -/
theorem no_note_leaves_twice {v v₁ v₂ : Vault} {a b c d : Nat × Dg} (after : v₁.shown = b :: a :: v.shown) (later : Later H Q N vault v₁ v₂)
    (new : c ∉ v₂.shown ∧ d ∉ v₂.shown) : c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b := by
  have ha : a ∈ v₂.shown := later.shown a (by rw [after]; simp)
  have hb : b ∈ v₂.shown := later.shown b (by rw [after]; simp)
  exact ⟨fun e => new.1 (e ▸ ha), fun e => new.1 (e ▸ hb), fun e => new.2 (e ▸ ha), fun e => new.2 (e ▸ hb)⟩

/-! ## A treasury to its end -/

open PanZk.ZkLean.VkRefinement (CircuitDesc Gates Gate Wire CircuitSat rowsSat gatesSat gateSat wireVal)
open PanZk.ZkLean.VaultFloor (FloorSpec VaultAdmits allows_iff add_eq mul_eq)

/-- **The floor of a treasury outlives its committee.** What the frozen vault pays out of an account under a treasury's key is an update of the key's circuit
from the count reached so far, so no more than the floor lets one update release, whatever the owner signs. -/
theorem frozen_treasury_keeps_its_floor {circuitAt : Digest → CircuitDesc} {floorAt : Dg → FloorSpec} {read : Digest → Nat}
    (S : Sight H Q N circuitAt floorAt read) {f : Dg} {c owner : Digest} (made : N.made (.vault f c owner) = true) (adm : N.admitted f c = true)
    {unit count : Nat} (ef : floorAt f = .mk unit count) {k m fl cm pt to : Dg} (keyed : Keyed m) {paid n : Nat} {p : Option (Seen M)}
    (t : Takes H Q N vault [k, N.vk (.vault f c owner), m, fl, cm, pt] paid p to n) :
    n ≤ unit * count ∧ ∃ i wit, cm = N.cell i ∧ CircuitSat (circuitAt c) (i + paid) (i + paid + n) wit := by
  generalize ex : N.vk (.vault f c owner) = x at t
  cases t with
  | itself _ _ _ _ _ _ _ _ sol => rcases keyed with q | q <;> rw [q] at sol <;> exact absurd sol (by decide)
  | oneTime _ _ _ _ _ _ _ _ ps path _ sig => subst ex; obtain ⟨_, _, sig⟩ := sig; exact absurd sig (S.trees made)
  | signer _ _ _ _ _ _ _ pk _ made' => exact absurd (S.keys made made' ex) (by simp)
  | owner _ _ _ _ _ _ _ prog c' o' _ _ _ made' => exact absurd (S.keys made made' ex) (by simp)
  | runs _ _ _ _ _ _ prog c' o' _ _ _ made' => exact absurd (S.keys made made' ex) (by simp)
  | unmade => exact absurd keyed (not_keyed _)
  | treasury _ _ _ _ _ _ f' c' o' i _ ws _ made' sat =>
    obtain ⟨rfl, rfl, rfl⟩ := KeyOf.vault.inj (S.keys made made' ex)
    obtain ⟨wit, sat⟩ := evalCircuit_sat (S.evaluates sat).1
    have safe := S.admits adm
    rw [ef] at safe
    exact ⟨by have := (allows_iff.1 (safe.1 _ _ wit sat)).2; omega, i, wit, rfl, sat⟩

/-- One more than the private wires of some gates. -/
def wiresOf : Gates → Nat
  | .nil => 0
  | .cons (.mul a b c) gs | .cons (.add a b c) gs => max (max (top a) (max (top b) (top c))) (wiresOf gs)
where
  top : Wire → Nat
    | .wit k => k + 1
    | _ => 0

theorem wireAt_range {i o b : Nat} {w : Nat → Nat} {x : Wire} (h : wiresOf.top x ≤ b) :
    wireAt i o ((List.range b).map w) x = wireVal i o w x := by
  cases x with
  | wit k =>
    have h : k < b := h
    show ((List.range b).map w).getD k 0 = w k
    simp [List.getD, h]
  | _ => rfl

theorem gatesOk_of_sat {i o b : Nat} {w : Nat → Nat} : ∀ {gs : Gates}, wiresOf gs ≤ b → gatesSat i o w gs → gatesOk i o ((List.range b).map w) gs = true
  | .nil, _, _ => rfl
  | .cons (.mul x y z) gs, h, s => by
    simp only [wiresOf] at h
    have s₁ : PanZk.ZkLean.VkRefinement.mul (wireVal i o w x) (wireVal i o w y) = wireVal i o w z := s.1
    rw [mul_eq] at s₁
    simp only [gatesOk, gateOk, Bool.and_eq_true, beq_iff_eq]
    exact ⟨by rw [wireAt_range (by omega), wireAt_range (by omega), wireAt_range (by omega)]; exact s₁, gatesOk_of_sat (by omega) s.2⟩
  | .cons (.add x y z) gs, h, s => by
    simp only [wiresOf] at h
    have s₁ : PanZk.ZkLean.VkRefinement.add (wireVal i o w x) (wireVal i o w y) = wireVal i o w z := s.1
    rw [add_eq] at s₁
    simp only [gatesOk, gateOk, Bool.and_eq_true, beq_iff_eq]
    exact ⟨by rw [wireAt_range (by omega), wireAt_range (by omega), wireAt_range (by omega)]; exact s₁, gatesOk_of_sat (by omega) s.2⟩

theorem rowsOk_append {gs : Gates} {w : List Nat} {m o : Nat} (last : gatesOk m o w gs = true) : ∀ {rs : List (List Nat × Nat)} {i : Nat},
    rowsOk gs rs i m = true → rowsOk gs (rs ++ [(w, o)]) i o = true
  | [], i, h => by
    obtain rfl : i = m := by simpa [rowsOk] using h
    simp [rowsOk, last]
  | (w', m') :: rs, i, h => by
    simp only [rowsOk, List.cons_append, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, rowsOk_append last h.2⟩

theorem rowsOk_of_sat {gs : Gates} {w : Nat → Nat → Nat} {i : Nat} : ∀ {n o : Nat}, rowsSat gs w n i o →
    ∃ rs : List (List Nat × Nat), rs.length = n ∧ rowsOk gs rs i o = true
  | 0, o, h => ⟨[], rfl, by have h : i = o := h; simp [rowsOk, h]⟩
  | n + 1, o, h => by
    obtain ⟨m, before, last⟩ := h
    obtain ⟨rs, len, ok⟩ := rowsOk_of_sat before
    exact ⟨rs ++ [(_, o)], by simp [len], rowsOk_append (gatesOk_of_sat (Nat.le_refl _) last) ok⟩

/-- **Whatever satisfies a circuit, L1 can be shown**: the converse of `evalCircuit_sat`. -/
theorem evalCircuit_of_sat {c : CircuitDesc} {i o : Nat} {wit : Nat → Nat → Nat} (h : CircuitSat c i o wit) : ∃ rs, evalCircuit c i o rs = true := by
  cases c with
  | mk rows gs =>
    obtain ⟨rs, len, ok⟩ := rowsOk_of_sat (show rowsSat gs wit rows i o from h)
    exact ⟨rs, by simp [evalCircuit, len, ok]⟩

/-- **A treasury has a next update, from every count**: one that releases a lamport or more, and no more than its floor lets go. So it goes on
until it has less than that left. -/
theorem treasury_has_a_next_update {unit count : Nat} {c : CircuitDesc} (adm : VaultAdmits (.mk (.mk unit count) c)) (released : Nat) :
    ∃ n rs, 0 < n ∧ n ≤ unit * count ∧ evalCircuit c released (released + n) rs = true := by
  obtain ⟨o, wit, sat, more, cap⟩ := Vault.admitted_can_pay adm released
  obtain ⟨n, rfl⟩ : ∃ n, o = released + n := ⟨o - released, by omega⟩
  obtain ⟨rs, h⟩ := evalCircuit_of_sat sat
  exact ⟨n, rs, by omega, by omega, h⟩

/-- A treasury with 50 lamports that released 10 is paid 3, by one update of its circuit: `3 * 1 = w0`, `inp + w0 = out`. -/
example (H : Comp) (Q : Asked) (vault k fl to : Dg) (f : Dg) (c o : Digest) :
    let N : Native Unit := ⟨fun _ _ => true, fun _ => Dg.zero, fun _ => true, fun _ _ => none,
      fun _ i o ws => evalCircuit (.mk 1 (.cons (.mul (.lit 3) (.lit 1) (.wit 0)) (.cons (.add .inp (.wit 0) .out) .nil))) i o ws,
      fun _ _ => true, fun n => ⟨w64 n, 0#64, 0#64, 0#64⟩, fun _ => 0, fun _ => none, fun _ => none, fun _ _ _ _ _ _ => false, fun _ _ => false⟩
    ∃ p, Takes H Q N vault [k, N.vk (.vault f c o), ⟨tagFloor, 0#64, 0#64, 0#64⟩, fl, N.cell 10, ⟨1#64, 50#64, 0#64, 0#64⟩] 0 p to 3 :=
  ⟨_, .treasury _ _ _ _ _ 0 f c o 10 3 [([3], 13)] (.inr rfl) rfl
    (show evalCircuit (.mk 1 (.cons (.mul (.lit 3) (.lit 1) (.wit 0)) (.cons (.add .inp (.wit 0) .out) .nil))) 10 13 [([3], 13)] = true by decide) rfl⟩

/-! ## What the vault refuses -/

/-- **No freeze before its time.** -/
#tooth tooth_no_early_freeze : ∀ {now : Nat} {v v' : Vault} {ps : List (Dg × Nat)}, now ≤ v.settledAt + v.lease + v.wind → v.frozen = false →
    Moves H Q N vault now v ps v' → v'.frozen = false := by
  intro now v v' ps early live m
  cases m with
  | windOut _ late => omega
  | reclaim _ _ _ f => rw [live] at f; cases f
  | escape _ _ _ _ _ f => rw [live] at f; cases f
  | leave _ _ _ _ _ _ _ _ _ _ _ _ _ f => rw [live] at f; cases f
  | home _ _ _ f => rw [live] at f; cases f
  | note _ _ _ _ _ _ _ _ _ _ f => rw [live] at f; cases f
  | below _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f => rw [live] at f; cases f
  | deposit => exact live
  | settle => exact live
  | claim => exact live

/-- **An account that was paid all it had is paid no more.** -/
#tooth tooth_double_escape : ¬ Broken H Q → ∀ {now : Nat} {v v' : Vault} {s : L2State} {ps : List (Dg × Nat)}, Under H Q v s → ∀ {e : Key × Account} {n : Nat},
    e ∈ s.accounts → out v.escaped (slot e.1) = lam e.2 → 0 < n → Moves H Q N vault now v ps v' → v'.escaped ≠ (slot e.1, n) :: v.escaped := by
  intro nb now v v' s ps u e n here gone_ pos m
  have self : ∀ {α : Type} (x : α) (l : List α), l ≠ x :: l := fun x l e => by have := congrArg List.length e; simp at this
  cases m with
  | escape j _ R _ n' _ opens _ some_ fits =>
    intro q
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.cons.inj q).1
    obtain ⟨x, hx, ps, rfl⟩ := opens_account nb u opens
    obtain rfl := one_at_place u.good.ledger.slots hx here ps
    rw [lamportsOf_enc (u.good.ledger.accounts _ hx)] at fits
    omega
  | leave k' x m fl cm pt to com n' t d0 began slot' _ opens _ _ _ _ _ _ _ fits =>
    intro q
    obtain ⟨ei, rfl⟩ := Prod.mk.inj (List.cons.inj q).1
    obtain ⟨y, hy, ps, eq⟩ := opens_account nb u opens
    obtain rfl := one_at_place u.good.ledger.slots hy here (ps.trans ei)
    rw [← eq, lamportsOf_enc (u.good.ledger.accounts _ hy), ← ps] at fits
    omega
  | home k' n' ds _ lies _ _ fits =>
    intro q
    rcases lies.accounts nb u with ⟨x, hx, rfl⟩ | ⟨x, hx, y, hy, a, b, ne, rfl, rfl⟩
    · have w : out v.escaped (slot x.1) + n' ≤ lam x.2 := fits _ List.mem_cons_self
      obtain ⟨ps, en⟩ := Prod.mk.inj (List.cons.inj q).1
      have en : n' = n := en
      obtain rfl := one_at_place u.good.ledger.slots hx here ps
      omega
    · have := congrArg List.length q
      simp at this
  | note k' x m fl cm pt to nf₀ nf₁ n' _ opens _ _ _ _ _ fits =>
    intro q
    obtain ⟨ei, rfl⟩ := Prod.mk.inj (List.cons.inj q).1
    obtain ⟨y, hy, ps, eq⟩ := opens_account nb u opens
    obtain rfl := one_at_place u.good.ledger.slots hy here (ps.trans ei)
    rw [← eq, lamportsOf_enc (u.good.ledger.accounts _ hy), ← ps] at fits
    omega
  | below i x m fl cm pt to _ _ _ _ j R p _ n' _ inst _ _ _ _ _ fits =>
    intro q
    obtain ⟨ei, rfl⟩ := Prod.mk.inj (List.cons.inj q).1
    obtain ⟨y, hy, ps, eq⟩ := opens_account nb u inst
    obtain rfl := one_at_place u.good.ledger.slots hy here (ps.trans ei)
    rw [← eq, lamportsOf_enc (u.good.ledger.accounts _ hy), ← ps] at fits
    omega
  | _ => exact self _ _

/-- **An owner's signature does not empty a treasury.** The consent with which an account without a floor leaves whole moves nothing of an account under a
treasury's key: with lamports beyond what the floor lets one update release, no evidence takes them all. -/
#tooth tooth_an_owner_does_not_empty_a_treasury : ∀ {circuitAt : Digest → CircuitDesc} {floorAt : Dg → FloorSpec} {read : Digest → Nat},
    Sight H Q N circuitAt floorAt read → ∀ {f : Dg} {c owner : Digest}, N.made (.vault f c owner) = true → N.admitted f c = true →
    ∀ {unit count : Nat}, floorAt f = .mk unit count → ∀ {k m fl cm pt to : Dg}, Keyed m →
    unit * count < lamportsOf [k, N.vk (.vault f c owner), m, fl, cm, pt] → ∀ p paid,
    ¬ Takes H Q N vault [k, N.vk (.vault f c owner), m, fl, cm, pt] paid p to (lamportsOf [k, N.vk (.vault f c owner), m, fl, cm, pt]) := by
  intro circuitAt floorAt read S f c owner made adm unit count ef k m fl cm pt to keyed big p paid t
  exact absurd (frozen_treasury_keeps_its_floor S made adm ef keyed t).1 (by omega)

/-- **A deposit a batch took is not reclaimed**: its lamports are an account's. -/
#tooth tooth_reclaim_a_taken_deposit : ∀ {now : Nat} {v v' : Vault} {ps : List (Dg × Nat)} {i : Nat}, i < v.inbox → Moves H Q N vault now v ps v' →
    v'.reclaimed ≠ i :: v.reclaimed := by
  intro now v v' ps i taken m
  have self : ∀ {α : Type} (x : α) (l : List α), l ≠ x :: l := fun x l e => by have := congrArg List.length e; simp at this
  cases m with
  | reclaim j _ _ _ un => intro e; have := (List.cons.inj e).1; omega
  | _ => exact self _ _

/-- **No batch settles in a frozen vault**, and nobody deposits into one. -/
#tooth tooth_frozen_takes_nothing : ∀ {now : Nat} {v v' : Vault} {ps : List (Dg × Nat)}, v.frozen = true → Moves H Q N vault now v ps v' →
    v'.root = v.root ∧ v'.deposits = v.deposits ∧ v'.exits = v.exits :=
  fun f m => ⟨(frozen_for_good m f).2.1, (frozen_for_good m f).2.2.1, (frozen_for_good m f).2.2.2.2⟩

/-- **Nobody escapes with more than an account has.** A record under the root that says so is the account's own. -/
#tooth tooth_forged_escape : ¬ Broken H Q → ∀ {v : Vault} {s : L2State}, Under H Q v s → ∀ {i : Nat} {R : List Dg}, (∀ e ∈ s.accounts, enc e.1 e.2 ≠ R) →
    ¬ Opens H Q v.root i R :=
  fun nb _ _ u _ _ no h => let ⟨e, m, _, q⟩ := opens_account nb u h; no e m q

/-! ## What waits at a key's address

The address of an account of a key is there before the account: `Config.home` of its key, its floor, its first commitment and a number. On the live ledger whoever has these makes the account, and it has what
waits (`lamports_before_the_account`). A frozen vault makes none, and pays what waits as it would pay the account. -/

variable {cfg : Config} {P : Type}

/-- The address of the account of the key `x`, in the ledger's configuration. -/
def homeAt (cfg : Config) (floored : Bool) (x fl cm : Dg) (number : Word) : Key :=
  cfg.home (wide x) (if floored then some (wide fl) else none) (wide cm) number.toNat

/-- The account that `create` makes there of `l` lamports. -/
def asMade (floored : Bool) (x fl cm : Dg) (l : Nat) : VkAccount :=
  ⟨wide x, if floored then some (wide fl) else none, wide cm, [(native, (l : Int))], 0⟩

theorem enc_asMade {k : Key} {floored : Bool} {x fl cm : Dg} (plain : floored = false → fl = Dg.zero) (l : Nat) : enc k (.vk (asMade floored x fl cm l)) =
    [nar k, x, ⟨if floored then tagFloor else tagPlain, 0#64, 0#64, 0#64⟩, fl, cm, ⟨1#64, w64 l, 0#64, 0#64⟩] := by
  cases floored
  · obtain rfl := plain rfl
    simp [asMade, enc, portW, nar_wide, w64]
  · simp [asMade, enc, portW, nar_wide, w64]

theorem asMade_good (floored : Bool) (x fl cm : Dg) {l : Nat} (h : l < lim) : GoodVk (asMade floored x fl cm l) where
  vk := narrow_wide x
  floor f e := by
    cases floored
    · simp [asMade] at e
    · simp only [asMade, ite_true, Option.some.injEq] at e; subst e; exact narrow_wide fl
  commitment := narrow_wide cm
  nonce := Nat.two_pow_pos _
  port := .one l h

theorem lam_asMade (floored : Bool) (x fl cm : Dg) (l : Nat) : lam (.vk (asMade floored x fl cm l)) = l := by simp [lam, asMade, Account.holds, net]

theorem lam_svm (l : Nat) (y : Digest) : lam (.svm l none y) = l := by simp [lam, Account.holds, net]

/-- The hash that L1 computes of what it is shown is the address that the ledger makes accounts at. -/
theorem homeAt_is (bc : BookCfg H Q cfg) {floored : Bool} {x fl cm : Dg} {number : Word} (plain : floored = false → fl = Dg.zero)
    (hashed : ChainIn H Q Dg.zero (homeOf floored x fl cm number)) : nar (homeAt cfg floored x fl cm number) = chain H (homeOf floored x fl cm number) := by
  rw [homeAt, bc.home _ _ _ _ _ plain hashed, nar_wide]

/-- Whatever takes lamports out of the account if it had been made takes them out of what waits. -/
theorem unmade_takes (bc : BookCfg H Q cfg) {floored : Bool} {x fl cm : Dg} {number : Word} (plain : floored = false → fl = Dg.zero)
    (hashed : ChainIn H Q Dg.zero (homeOf floored x fl cm number)) {l paid n : Nat} {to : Dg} {p : Option (Seen M)}
    (t : Takes H Q N vault (enc (homeAt cfg floored x fl cm number) (.vk (asMade floored x fl cm l))) paid p to n) :
    Takes H Q N vault (enc (homeAt cfg floored x fl cm number) (.svm l none cfg.empty)) paid p to n := by
  rw [enc_asMade plain] at t
  have r : enc (homeAt cfg floored x fl cm number) (.svm l none cfg.empty) =
      [nar (homeAt cfg floored x fl cm number), emptyData, ⟨1#64, w64 l, 0#64, 0#64⟩, Dg.zero, Dg.zero, Dg.zero] := by simp only [enc, bc.empty, nar_wide]
  rw [r]
  exact .unmade _ x fl cm to floored number (w64 l) paid n p plain hashed (homeAt_is bc plain hashed) t

/-- **Lamports at an address of a key are the key's, whether its account was made or not.** `l` lamports wait at the address of the key `x`, the floor `fl`, the first commitment `cm` and the number
`number`, in the settled state of a frozen vault. Whatever would take `n` of them out of the account, had it been made (`Takes` of its record), takes them out of the vault, as long as they are there. -/
theorem what_waits_is_paid_as_if_made (nb : ¬ Broken H Q) {v : Vault} (h : Reached H Q N vault v) (f : v.frozen = true) {s : L2State} (u : Under H Q v s)
    (bc : BookCfg H Q cfg) {floored : Bool} {x fl cm : Dg} {number : Word} (plain : floored = false → fl = Dg.zero)
    (hashed : ChainIn H Q Dg.zero (homeOf floored x fl cm number)) {l : Nat}
    (waits : get (homeAt cfg floored x fl cm number) s.accounts = some (.svm l none cfg.empty)) {now n : Nat} {to : Dg} {p : Option (Seen M)}
    (takes : Takes H Q N vault (enc (homeAt cfg floored x fl cm number) (.vk (asMade floored x fl cm l))) (out v.escaped (slot (homeAt cfg floored x fl cm number))) p to n)
    (pos : 0 < n) (fits : out v.escaped (slot (homeAt cfg floored x fl cm number)) + n ≤ l) :
    ∃ v', Moves H Q N vault now v [(to, n)] v' ∧ v'.frozen = true ∧ Under H Q v' s ∧
      out v'.escaped (slot (homeAt cfg floored x fl cm number)) = out v.escaped (slot (homeAt cfg floored x fl cm number)) + n := by
  have there := unmade_takes bc plain hashed takes
  generalize homeAt cfg floored x fl cm number = k at waits there fits ⊢
  have here := mem_of_get_at waits
  have g := u.good.ledger.accounts _ here
  have still_ := stays_ge (m := v.escaped) here
  have open_ := account_opens nb u here
  simp only [lam_svm] at still_ open_
  have all := lamportsOf_enc (k := k) g
  simp only [lam_svm] at all
  obtain ⟨le, low⟩ := left_is nb h u
  have sol := (windout_solvent h u).resolve_left nb
  have c := outOf_stays u.good.ledger.accounts low
  have b := u.backed
  have w := u.vault
  unfold Backed supply at b
  simp only [ite_true] at b
  refine ⟨_, .escape v (slot k) to _ p n f open_ there pos (by rw [all]; exact fits) (by omega) (by omega), f,
    ⟨u.good, u.within, u.asked, u.root, u.backed, u.vault⟩, ?_⟩
  simp only [out, ite_true]; omega

/-- What `create` makes of what waits is `asMade`. -/
theorem create_makes {be : Backend P} {s s' : L2State} {floored : Bool} {x fl cm : Dg} {number : Word} {l : Nat} {y : Digest} {q : P}
    (waits : get (homeAt cfg floored x fl cm number) s.accounts = some (.svm l none y))
    (make : apply cfg be s (.create (wide x) (if floored then some (wide fl) else none) (wide cm) number.toNat q) = some s') :
    y = cfg.empty ∧ get (homeAt cfg floored x fl cm number) s'.accounts = some (.vk (asMade floored x fl cm l)) := by
  obtain ⟨port, w, _, _, rfl⟩ := create_some make
  unfold homeAt at waits ⊢
  rw [waits] at w
  simp only [waiting] at w
  split at w
  · rename_i e
    obtain rfl := Option.some.inj w
    exact ⟨e, by simp only [get_put, ite_true]; rfl⟩
  · cases w

/-- **Whoever could have made the account there has what waits at its address.** In the settled ledger the kernel would still make it (`make`): nobody can now, for the vault is frozen. What L1 would pay
of the account so made, `a`, by its key's signature, a run of its program or an update of its circuit, it pays of the lamports that wait. -/
theorem whoever_could_make_it_has_what_waits (nb : ¬ Broken H Q) {v : Vault} (h : Reached H Q N vault v) (f : v.frozen = true) {s s' : L2State} (u : Under H Q v s)
    (bc : BookCfg H Q cfg) {be : Backend P} {floored : Bool} {x fl cm : Dg} {number : Word} (plain : floored = false → fl = Dg.zero)
    (hashed : ChainIn H Q Dg.zero (homeOf floored x fl cm number)) {l : Nat} {y : Digest} {q : P} {a : Account}
    (waits : get (homeAt cfg floored x fl cm number) s.accounts = some (.svm l none y))
    (make : apply cfg be s (.create (wide x) (if floored then some (wide fl) else none) (wide cm) number.toNat q) = some s')
    (made : get (homeAt cfg floored x fl cm number) s'.accounts = some a) {now n : Nat} {to : Dg} {p : Option (Seen M)}
    (takes : Takes H Q N vault (enc (homeAt cfg floored x fl cm number) a) (out v.escaped (slot (homeAt cfg floored x fl cm number))) p to n)
    (pos : 0 < n) (fits : out v.escaped (slot (homeAt cfg floored x fl cm number)) + n ≤ lam a) :
    ∃ v', Moves H Q N vault now v [(to, n)] v' ∧ v'.frozen = true ∧ Under H Q v' s ∧
      out v'.escaped (slot (homeAt cfg floored x fl cm number)) = out v.escaped (slot (homeAt cfg floored x fl cm number)) + n := by
  obtain ⟨rfl, g⟩ := create_makes waits make
  obtain rfl := Option.some.inj (g.symm.trans made)
  rw [lam_asMade] at fits
  exact what_waits_is_paid_as_if_made nb h f u bc plain hashed waits takes pos fits

/-- **A freeze takes from nobody what came before their account**: whoever could have moved lamports out of the account by a leg on L1, had it been made of what waits, is paid at least as many by the same key.
It is `who_could_move_it_can_leave` of an account that is not there. -/
theorem who_could_move_it_if_made_can_leave (nb : ¬ Broken H Q) {v : Vault} (h : Reached H Q N vault v) (now : Nat) (f : v.frozen = true) {s : L2State} (u : Under H Q v s)
    (bc : BookCfg H Q cfg) {inst : Dg} {floored : Bool} {x fl cm : Dg} {number : Word} (plain : floored = false → fl = Dg.zero)
    (hashed : ChainIn H Q Dg.zero (homeOf floored x fl cm number)) {l : Nat}
    (waits : get (homeAt cfg floored x fl cm number) s.accounts = some (.svm l none cfg.empty)) (whole : out v.escaped (slot (homeAt cfg floored x fl cm number)) = 0)
    {st : LegStatement} {p : Seen M} (leg : (l1Backend H Q N inst).leg (wide x) st p = true) (from_ : st.before = wide cm)
    (outward : net (ofDeltas st.deltas) native < 0) (rich : -net (ofDeltas st.deltas) native ≤ l) {to : Dg}
    (agrees : Agrees H Q N vault (nar (homeAt cfg floored x fl cm number)) x to p) :
    ∃ v' n, Moves H Q N vault now v [(to, n)] v' ∧ -net (ofDeltas st.deltas) native ≤ n := by
  have small : l < lim := by have g := u.good.ledger.accounts _ (mem_of_get_at waits); cases g; assumption
  obtain ⟨p', n, takes, pos, most, le⟩ := taken_as_by_a_leg (k := homeAt cfg floored x fl cm number) (asMade_good floored x fl cm small) leg from_ outward
    (by rw [lam_asMade]; exact rich) (to := to) (by simpa only [asMade, nar_wide] using agrees)
  rw [lam_asMade] at most
  obtain ⟨v', m, _⟩ := what_waits_is_paid_as_if_made nb h f u bc plain hashed waits (now := now) (by rw [whole]; exact takes) pos (by omega)
  exact ⟨v', n, m, le⟩

/-- The key `x` signs `m` as L1 reads signatures: it is an Ed25519 key's, or the root of a tree of one-time keys whose last one signs. -/
def KeySigns (H : Comp) (Q : Asked) (N : Native M) (x m : Dg) : Prop :=
  (∃ pk, x = N.vk (.signer pk) ∧ N.made (.signer pk) = true ∧ N.signs pk (wide m) = true) ∨ ∃ ps path, LastSigns H Q x m ps path

/-- **All that waits goes where the key signs, once.** The key signs for the vault, the address and who is paid, and nothing more is asked. Afterwards nothing is left there, and no instruction pays
anything of it again, by this way or as a Solana account's. -/
theorem all_that_waits_goes_where_its_key_signs (nb : ¬ Broken H Q) {v : Vault} (h : Reached H Q N vault v) (now : Nat) (f : v.frozen = true) {s : L2State} (u : Under H Q v s)
    (bc : BookCfg H Q cfg) {floored : Bool} {x fl cm : Dg} {number : Word} (plain : floored = false → fl = Dg.zero)
    (hashed : ChainIn H Q Dg.zero (homeOf floored x fl cm number)) {l : Nat} (some_ : 0 < l)
    (waits : get (homeAt cfg floored x fl cm number) s.accounts = some (.svm l none cfg.empty)) (whole : out v.escaped (slot (homeAt cfg floored x fl cm number)) = 0) {to : Dg}
    (signs : KeySigns H Q N x (consentFor H vault (nar (homeAt cfg floored x fl cm number)) to)) :
    ∃ v', Moves H Q N vault now v [(to, l)] v' ∧ v'.frozen = true ∧ Under H Q v' s ∧ out v'.escaped (slot (homeAt cfg floored x fl cm number)) = l ∧
      ∀ {now' : Nat} {ps : List (Dg × Nat)} {v'' : Vault} {n : Nat}, 0 < n → Moves H Q N vault now' v' ps v'' →
        v''.escaped ≠ (slot (homeAt cfg floored x fl cm number), n) :: v'.escaped := by
  have here := mem_of_get_at waits
  have small : l < lim := by have g := u.good.ledger.accounts _ here; cases g; assumption
  have all := lamportsOf_enc (k := homeAt cfg floored x fl cm number) (.vk _ (asMade_good floored x fl cm small))
  rw [lam_asMade, enc_asMade plain] at all
  have keyed : Keyed ⟨if floored then tagFloor else tagPlain, 0#64, 0#64, 0#64⟩ := by cases floored <;> simp [Keyed]
  have takes : ∃ p, Takes H Q N vault (enc (homeAt cfg floored x fl cm number) (.vk (asMade floored x fl cm l))) 0 p to l := by
    rw [enc_asMade plain]
    rcases signs with ⟨pk, rfl, made, signed⟩ | ⟨ps, path, sig⟩
    · have t := Takes.signer (H := H) (Q := Q) _ _ fl cm ⟨1#64, w64 l, 0#64, 0#64⟩ to 0 pk keyed made signed
      rw [all] at t; exact ⟨_, t⟩
    · have t := Takes.oneTime (N := N) _ x _ fl cm ⟨1#64, w64 l, 0#64, 0#64⟩ to 0 ps path keyed sig
      rw [all] at t; exact ⟨_, t⟩
  obtain ⟨p, takes⟩ := takes
  obtain ⟨v', m, f', u', o⟩ := what_waits_is_paid_as_if_made nb h f u bc plain hashed waits (now := now) (by rw [whole]; exact takes) some_ (by omega)
  have o : out v'.escaped (slot (homeAt cfg floored x fl cm number)) = l := by omega
  exact ⟨v', m, f', u', o, fun pos m' => tooth_double_escape nb u' here (by rw [lam_svm]; exact o) pos m'⟩

/-- **What waits at an address is no other key's.** The address is of `x`, `fl`, `cm` and `number`, and somebody hashed that. Whatever takes lamports from there either has the signature of the address itself and pays it, or is what the account of `x` with that floor and that commitment asks, had it been made: another key, floor, commitment or number shows nothing. -/
#tooth tooth_what_waits_is_no_other_keys : ¬ Broken H Q → ∀ {floored : Bool} {x fl cm to : Dg} {number l : Word} {paid n : Nat} {p : Option (Seen M)},
    ChainIn H Q Dg.zero (homeOf floored x fl cm number) →
    Takes H Q N vault [chain H (homeOf floored x fl cm number), emptyData, ⟨1#64, l, 0#64, 0#64⟩, Dg.zero, Dg.zero, Dg.zero] paid p to n →
      (p = some (.address (chain H (homeOf floored x fl cm number))) ∧ to = chain H (homeOf floored x fl cm number)) ∨
        Takes H Q N vault [chain H (homeOf floored x fl cm number), x, ⟨if floored then tagFloor else tagPlain, 0#64, 0#64, 0#64⟩, fl, cm, ⟨1#64, l, 0#64, 0#64⟩] paid p to n := by
  intro nb floored x fl cm to number l paid n p hashed t
  generalize e : [chain H (homeOf floored x fl cm number), emptyData, ⟨1#64, l, 0#64, 0#64⟩, Dg.zero, Dg.zero, Dg.zero] = R at t
  cases t with
  | itself _ _ _ _ _ _ _ _ _ asked =>
    have ek := (List.cons.inj e).1
    have ex := (List.cons.inj (List.cons.inj e).2).1
    exact .inl ⟨(asked.resolve_right fun a => a.2 ex.symm).trans (by rw [ek]), ek.symm⟩
  | oneTime _ _ _ _ _ _ _ _ _ _ tag => rw [← (List.cons.inj (List.cons.inj (List.cons.inj e).2).2).1] at tag; exact absurd tag (not_keyed l)
  | signer _ _ _ _ _ _ _ _ tag => rw [← (List.cons.inj (List.cons.inj (List.cons.inj e).2).2).1] at tag; exact absurd tag (not_keyed l)
  | owner _ _ _ _ _ _ _ _ _ _ _ _ tag => rw [← (List.cons.inj (List.cons.inj (List.cons.inj e).2).2).1] at tag; exact absurd (.inl tag) (not_keyed l)
  | runs _ _ _ _ _ _ _ _ _ _ _ tag => rw [← (List.cons.inj (List.cons.inj (List.cons.inj e).2).2).1] at tag; exact absurd (.inr tag) (not_keyed l)
  | treasury _ _ _ _ _ _ _ _ _ _ _ _ tag => rw [← (List.cons.inj (List.cons.inj (List.cons.inj e).2).2).1] at tag; exact absurd tag (not_keyed l)
  | unmade k' x' fl' cm' _ floored' number' l' _ _ _ plain hashed' at_ made =>
    simp only [List.cons.injEq, Dg.mk.injEq, and_true, true_and] at e
    obtain ⟨ek, rfl⟩ := e
    have t := chain_eq nb hashed hashed' (ek.trans at_)
    simp only [homeOf, List.cons.injEq, Dg.mk.injEq, and_true] at t
    obtain ⟨rfl, rfl, rfl, tag, rfl⟩ := t
    obtain rfl : floored = floored' := by cases floored <;> cases floored' <;> first | rfl | exact absurd tag (by decide)
    rw [← ek] at made
    exact .inr made

#assert_std_axioms opens_state_of_keys state_opens_of_slots reached_kept windout_no_double_claim frozen_for_good opened_unique opens_account left_is windout_solvent Lies.accounts account_opens
  escapes_within shown_stays vk_account_leaves every_note_can_leave_frozen_vault every_account_below_can_leave_frozen_vault no_note_leaves_twice no_permanent_lock_under_dead_committee taken_as_by_a_leg who_could_move_it_can_leave clock_true proved_leg every_vk_account_can_escape_frozen_vault leaves_whole proved_exit_keeps_the_floor only_lamports_are_owed
  unread_key_never_moves tooth_a_proof_for_one_is_no_proof_for_another
  frozen_treasury_keeps_its_floor evalCircuit_of_sat treasury_has_a_next_update tooth_an_owner_does_not_empty_a_treasury tooth_no_early_freeze tooth_double_escape tooth_reclaim_a_taken_deposit tooth_frozen_takes_nothing
  tooth_forged_escape
  keyed_is_shown lamports_alone_are_signed_for
  what_waits_is_paid_as_if_made create_makes whoever_could_make_it_has_what_waits who_could_move_it_if_made_can_leave all_that_waits_goes_where_its_key_signs tooth_what_waits_is_no_other_keys

end PanZk.Zkvm.SolanaSquared.Book
