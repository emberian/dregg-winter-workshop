-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.Proof
import SolanaLift.Vault.Clean
import SolanaLift.Whole.Wallets
import SolanaLift.Whole.Leaving
import PanZk.Zkvm.Samasika.CertifiedRule

/-!
# What a user of SolanaSquared has, of a life of its program

`holds_of_life`; `Whole/Solana` says it of what happened on Solana (`solana_squared_holds`), where the life is a theorem. `Setup` is a deployment and what became of it: the program, whose file Lean writes; all accounts of Solana and every run of the program so far, by anybody, with
anything; one vault of it; the proofs that L1 took for that vault; and the stakers and producers of its chain. `Supposed` is all that is asked: `Grants`, a field for each thing that is taken for granted, and that the runs are a life of the program. `Holds` is what then is so:

* **safe** (`Safe`): the vault's account is a port of the model with every record of it true, it has what it owes, and there is a ledger under its root that actions led to from the empty one, each taking from
  those alone who agreed to it;
* **final** (`Final`): the settled state is that of a certified block, no two certified blocks conflict, and the chain grows above one by the rule that we run;
* **out** (`Out`): whoever has something in it has it out by transactions that need nobody else. A vault that nobody settles any more is ended by one that nobody has to sign, and one more pays an entry that no
  batch took, or a Solana account of the ledger; an exit is paid by one at any time. Each is written out: its accounts and its bytes.

Or one of four things happened (`Broke`), each found in what there was and not merely said to exist: two different inputs that were hashed have one digest; two records of these vaults have one address; the coins of a proof that L1 took fell in one of
the fifteen counted cases; a binary proof that L1's check accepted is of no run. How likely those are is not said here.

`Grants.emitted` and the transactions of `Out` refer to the full handler image.
`Setup.CleanLife` and `Whole/Clean.lean` cover the seven-instruction custody image.
They share the runtime's history and account model. Their instruction sets and account layouts differ.

The table in `docs/notes/solana-squared-closed-world.md` has every field of `Supposed`, with where it is proved or what is missing. A field goes when its proof is there. `Whole/Witness.lean` has a world that meets
all of them together, with a vault that ended and an entry that goes back; `Whole/Fields.lean` has what some of them fail of.
-/

namespace SolanaLift.SolanaSquared.Whole
open Trjitt.Sbpf PanZk.Zkvm SolanaLift.SolanaSquared SolanaLift.Vault SolanaLift.Asm Kit Life Crossing
open PanZk.Zkvm.SolanaSquared (Backend Config L2State Action native AllHomed Deposit)
open PanZk.Zkvm.SolanaSquared.Book (Asked Dg Native Vault Under Moves Port Acts Since Permutation Broken bookCfg bookCfg_ok rootOf still amt slot out nar port_reached ChainIn chain inBlocks inBlocks_inj chain_eq)
open PanZk.Zkvm.HiddenSponge (turbo)
open PanZk.Zkvm.Samasika (Block ssqParams)
open PanZk.Zkvm.Samasika.Finality (Net Votes Statement SignsAhead certified_blocks_agree signsAhead_ruled)
open Dsig.Piop

set_option autoImplicit false

/-! ## A deployment, and what became of it -/

/-- **The producers of blocks above a certified one**, with the facts that `CertifiedRun.theorem2_ssq_shown` counts by: that their blocks are chained and drawn as the rule says (`drawn`), that no two blocks
hashed among them have one digest (`records`), and what the lottery gives with a probability that `MarginNumbers` counts, a pivot in every 22,118 slots and in each window fewer slots off the rules than isolated ones on
them (`pivots`, `floor`). -/
structure Producers where
  name : List Block → Dg
  seed : Dg
  stakes : Dg
  wins : PanZk.Zkvm.Samasika.Wins
  upto : Nat
  forks : Nat → List Block → List Block → PanZk.Zkvm.Samasika.ForkCert
  Q : Asked
  run : PanZk.Zkvm.Samasika.Finality.CertifiedRun Block.slot wins PanZk.Zkvm.Samasika.designDelay upto (PanZk.Zkvm.Samasika.betterShown ssqParams turbo name seed stakes forks)
  drawn : PanZk.Zkvm.Samasika.Drawn ssqParams name run.cert run.after
  records : PanZk.Zkvm.Samasika.Records ssqParams turbo Q name seed stakes run.cert forks run.after
  start : Nat
  late : PanZk.Zkvm.Samasika.label Block.slot run.cert ≤ start
  soon : start ≤ PanZk.Zkvm.Samasika.label Block.slot run.cert + 49152
  pivots : PanZk.Zkvm.Samasika.Pivots (wins.after (PanZk.Zkvm.Samasika.label Block.slot run.cert) run.from_) PanZk.Zkvm.Samasika.designDelay 22118 start upto
  floor : PanZk.Zkvm.Samasika.ForkFloor ssqParams (wins.after (PanZk.Zkvm.Samasika.label Block.slot run.cert) run.from_) PanZk.Zkvm.Samasika.designDelay 22118 start upto

/-- **A deployment of SolanaSquared, and all that happened since.** Data: what is asked of it is `Supposed`. Only the producers come with
their facts, for the statement about them is of a run that has them. -/
structure Setup (E ι M : Type) [LawfulIntegralDomain E] where
  /-- The program: its file, its address, and the runtime on the day it was deployed. -/
  file : Assembled
  program : Dg
  day : Runtime
  /-- The addresses of the vaults that there are, and the one that this is about. -/
  vaults : Dg → Prop
  vault : Dg
  /-- Every run of the program so far, the last first; the present slot; and all accounts of Solana. -/
  runs : List Past_
  now : Nat
  world : World
  /-- The runtime that there is at each slot from now on, the machine that asks it, and what a byte's place on the chain costs then. -/
  later : Nat → Runtime
  machine : Nat → SyscallHandler
  rate : UInt64
  years : UInt64
  /-- Keccak, as the runtime has it, and the blocks that the ledger's own hash was asked of: in the runs so far, for the settled state, and for what holders may still show of it. -/
  keccak : List UInt8 → Nat → UInt64
  asked : Asked
  /-- The ledger: the name it goes by in what is signed, and the entries of its queue. -/
  instance_ : Dg
  queue : List Deposit
  /-- What L1 reads for a claim of a batch: of keys, and of the messages `M` that it carries out itself. -/
  reads : Native M
  /-- How the ledger names Solana's accounts, and what it keeps of one. -/
  name : Svm.Pubkey → PanZk.Zkvm.SolanaSquared.Key
  reading : Reading
  /-- What the vault reads of the key of an account that leaves a frozen vault. It carries out no message there. -/
  native : Native Unit
  /-- The permutation of the closed step book's own hash. -/
  perm : Permutation
  /-- What L1 checks a last proof by, and the proofs that it took for this vault. -/
  room : Room E
  checks : List (Check E (Evident M))
  /-- The stakers: their tables and signatures, who of them is off the rules, their votes; the state after each block; and the producers. -/
  net : Net ι Block
  off : ι → Bool
  votes : Statement Block → Votes ι (List Block)
  stateOf : List Block → Dg
  producers : Dg → Producers

section
variable {E ι M : Type} [LawfulIntegralDomain E] [DecidableEq E] (s : Setup E ι M)

/-- The ledger's configuration, and all that its actions may rest on. -/
noncomputable def Setup.cfg : Config := bookCfg turbo s.asked s.queue
noncomputable def Setup.be : Backend (Evident M) := everything turbo s.asked s.perm s.reads s.instance_

/-- The books of this vault among the accounts `W`. -/
abbrev Setup.Books (W : World) (P : Port) (Bs : List (List Exit)) (rent more : Nat) : Prop := BooksOf s.day s.keccak s.asked s.program W s.vault P Bs rent more

/-- **The run `r` took this vault from the port `P` to `P'`.** -/
def Setup.Took (r : Past_) (P P' : Port) : Prop :=
  ∃ Bs Bs' rent rent' more ps, s.Books r.before P Bs rent more ∧ s.Books r.after P' Bs' rent' more ∧ Acts turbo s.asked s.native s.vault r.slot (Settle.patient P more) ps (Settle.patient P' more)

/-- **The slot that the vault's lease counted from when it was opened**, as the run that opened it left it in the account. -/
def Setup.OpenedAt (first : Nat) : Prop :=
  ∃ r ∈ s.runs, ¬ IsVault (r.before s.vault) s.program ∧ IsVault (r.after s.vault) s.program ∧ ∃ P Bs rent more, s.Books r.after P Bs rent more ∧ P.v.settledAt = first

/-- The producer run for each settled root starts at the very chain
certified by the network for that root. Distinct settlements can have
different prefixes. -/
def Setup.Certified (root : Dg) : Prop :=
  ∃ h, s.net.Final h ∧ (s.producers root).run.cert ∈ h ∧
    s.stateOf (s.producers root).run.cert = root

#tooth tooth_unrelated_producer : ∀ {root : Dg},
    s.stateOf (s.producers root).run.cert ≠ root → ¬ s.Certified root := by
  rintro root ne ⟨_, _, _, eq⟩
  exact ne eq

/-! ## One transaction -/

/-- **The runtime of the slot `t`**: a host for this program's runs, which serves its calls, makes accounts and tells the rent. -/
structure Setup.Up (t : Nat) : Prop where
  host : Host s.day (s.later t) s.keccak s.program (s.machine t) t
  serves : Serves (s.later t)
  pays : Pays (s.later t) s.program
  rents : Rents (s.later t) s.rate s.years

/-- **The transaction of the accounts `ns` and the bytes `data` fits**, sent at the slot `t`: a machine that has it for its input ends it before its units do, and what the ledger's hash would be asked of for it is among
what is counted in `asked`. The first is measured by the tests and not proved. -/
structure Setup.Fits (t : Nat) (ns : List Passed) (data : List UInt8) : Prop where
  units : ∃ vm k, Entry vm ∧ vm.mem = inputOf s.world s.program ns data ∧ Affords s.file.prog (s.machine t) k vm
  heard : Heard (s.later t) s.asked (inputOf s.world s.program ns data)

/-- **The transaction is taken, at the slot `t`**: with it this is a life of the program too, and afterwards `after` holds of the accounts. Who has to sign it is written in `ns`. -/
def Setup.Does (t : Nat) (ns : List Passed) (data : List UInt8) (after : World → Prop) : Prop :=
  ∃ W, Life s.day s.keccak s.asked s.program s.vaults s.file (⟨s.world, W, t, s.later t, inputOf s.world s.program ns data⟩ :: s.runs) t W ∧ after W

/-- `to` has `n` lamports more among the accounts `W` than now, but for `cost`. -/
def Setup.Gets (to : Dg) (n cost : Nat) (W : World) : Prop := ∃ a b, (s.world to).hw aLamports = some a ∧ (W to).hw aLamports = some b ∧ a.toNat + n ≤ b.toNat + cost

/-- No vault has this address and no record of one's. -/
abbrev Setup.Apart (k : Dg) : Prop := Nowhere s.day s.asked s.program s.vaults k

/-- The record `R` names who paid for it, at the place `o` of its data. -/
def Setup.PaidBy (R : Dg) (o : Nat) (who : Dg) : Prop := ∃ y : Nat → UInt64, (∀ j, j < 4 → (s.world R).w (o + 8 * j) = some (y j)) ∧ dg4 y = who

/-- What the record that an account was paid costs, eight bytes, which whoever sends its escape pays for. -/
def Setup.placesCost : Nat := (136 * perByte s.rate s.years).toNat

/-- A wallet with enough for that record: the System program's, without data, and at no address of a vault's. -/
structure Setup.Purse (who : Dg) : Prop where
  plain : (s.world who).nobodys
  empty : (s.world who).hw aLen = some 0
  has : ∃ n, (s.world who).hw aLamports = some n ∧ s.placesCost ≤ n.toNat
  apart : s.Apart who
  some_ : who ≠ Dg.zero

/-! ## What is taken for granted -/

/-- **Two records of the vaults that there are have one address**: of different vaults, of different kinds or of different numbers. An address is SHA-256 of these three, so it would be a collision of that. Of the records that go by
an account's whole address, those of accounts whose place was hashed are meant (`Kind.has`, by `s.asked`): of all there could be, some two have to have one. -/
def Setup.OneAddress : Prop := ∃ V V' t t' n n' x, s.vaults V ∧ s.vaults V' ∧ At s.day s.asked s.program V t n x ∧ At s.day s.asked s.program V' t' n' x ∧ ¬ (V = V' ∧ t = t' ∧ n = n')

/-- An exception belongs to a specific movement of this vault. Membership
in the list of checks alone does not give this provenance. -/
def Setup.Used (c : Check E (Evident M)) : Prop :=
  ∃ r ∈ s.runs, ∃ P P', s.Took r P P' ∧ Moved P.v P'.v ∧
    Shown turbo s.asked s.cfg s.be s.instance_ s.room c P.v P'.v

#tooth tooth_unaccepted_check : ∀ {c : Check E (Evident M)}, ¬ c.Taken s.room → ¬ s.Used c := by
  rintro c no ⟨_, _, _, _, _, _, sh⟩
  exact no sh.taken

/-- **One of four things happened**, in what was hashed, in the proofs that were taken and among the addresses of these vaults. -/
def Broke : Prop :=
  Broken turbo s.asked ∨ Met s.day s.keccak s.asked s.program s.runs ∨ (∃ c ∈ s.checks, s.Used c ∧ (c.Unlucky s.room ∨ c.Baseless turbo s.asked s.perm s.room)) ∨ s.OneAddress

/-- A life of the seven-instruction program, on the runs and accounts
of this same deployment. Its emitter is `SolanaLiftVaultNode`. -/
structure Setup.CleanLife : Prop where
  emitted : Clean.build = .ok s.file
  life : Life s.day s.keccak s.asked s.program s.vaults s.file s.runs s.now s.world

/-- Evidence accompanying each ledger movement. The receipt specialization
in `Whole/Receipts` derives the `Shown` instance from a verifier trace and
the ledger data supplied alongside it. -/
def Setup.Accounted (evidence : Check E (Evident M) → Vault → Vault → Prop) : Prop :=
  ∀ r ∈ s.runs, ∀ P P', s.Took r P P' → Moved P.v P'.v →
    Broke s ∨ ∃ c ∈ s.checks, evidence c P.v P'.v

/-- The four little-endian words of a digest at an account offset. -/
def ReadsDigest (x : Acc) (off : Nat) (d : Dg) : Prop :=
  ∃ y : Nat → UInt64, (∀ j, j < 4 → x.w (off + 8 * j) = some (y j)) ∧ dg4 y = d

/-- Fields read from the program-owned queue record before the settlement.
The beneficiary is the first 32 bytes of the 50-byte address. The vault's
flow handler pads those bytes with 18 zeros when it computes the link. -/
def Setup.ReadEntry (W : World) (i : Nat) (d : PanZk.Zkvm.SolanaSquared.Book.Crossing) (back salt : Dg) : Prop :=
  ∃ k, At s.day s.asked s.program s.vault .entry i k ∧ (W k).own s.program ∧
    (W k).w dAmount = some ⟨d.n⟩ ∧ ReadsDigest (W k) dBack back ∧
    ReadsDigest (W k) dTo d.to ∧ (W k).w (dTo + 32) = some 0 ∧
    (W k).w (dTo + 40) = some 0 ∧
    (W k).g.load .b2 (.ofNat ((W k).a + (aData + (dTo + 48)))) = some 0 ∧
    (W k).w dKind = some ⟨d.kind⟩ ∧ ReadsDigest (W k) dData d.data ∧
    s.asked back salt ∧ d.data = turbo back salt ∧
    (d.kind = PanZk.Zkvm.SolanaSquared.Book.kValue → salt = Dg.zero)

/-- The list decoded from the accounts has the public input digest. It need
not be supplied as the crossing list, and contains no model deposit lookup. -/
def Setup.Receipt (W : World) (first : Nat) (digest : Dg) : Prop :=
  ∃ ds : List PanZk.Zkvm.SolanaSquared.Book.Crossing,
    ChainIn turbo s.asked Dg.zero (inBlocks ds) ∧ chain turbo (inBlocks ds) = digest ∧
    ∀ j (hj : j < ds.length), ∃ back salt, s.ReadEntry W (first + j) ds[j] back salt

/-- A settlement advancing the inbox is a movement, even if both the
root and list of exits stay fixed. -/
theorem moved_past {v v' : Vault} {n : Nat} (old : ¬ n < v.inbox) (advanced : n < v'.inbox) :
    Moved v v' := by
  intro same
  rw [same.2.1] at advanced
  exact old advanced

/-- Read a settlement from the books on the two sides of the same run.
The port transition follows from coverage and the next entry's deadline. -/
theorem Setup.took_settlement {r : Past_} {P : Port} {Bs Bs' : List (List Exit)}
    {rent rent' more inbox : Nat} {es : List (Dg × Nat)} {root : Dg}
    (old : s.Books r.before P Bs rent more)
    (live : P.v.frozen = false) (on : P.v.inbox ≤ inbox)
    (bound : inbox ≤ P.v.deposits.length)
    (covered : amt (P.v.exits ++ es) ≤ amt (P.v.deposits.take inbox))
    (timely : ∀ t, P.sent[inbox]? = some t → r.slot ≤ t + (P.window + more))
    (new_ : s.Books r.after
      { P with v := { P.v with inbox := inbox, exits := P.v.exits ++ es, root := root, settledAt := r.slot } }
      Bs' rent' more) :
    s.Took r P { P with v := { P.v with inbox := inbox, exits := P.v.exits ++ es, root := root, settledAt := r.slot } } :=
  ⟨Bs, Bs', rent, rent', more, [], old, new_,
    Acts.settle (Settle.patient P more) inbox es root live on bound covered timely⟩

/-- Witness the indexed digest directly when every crossing of this
accepted check has been decoded from the corresponding record. -/
theorem Setup.receipt_of_entries {W : World} {c : Check E (Evident M)} {v v' : Vault}
    (sh : Shown turbo s.asked s.cfg s.be s.instance_ s.room c v v')
    (records : ∀ j (hj : j < c.ins.length), ∃ back salt,
      s.ReadEntry W (v.inbox + j) c.ins[j] back salt) :
    s.Receipt W v.inbox (dgIn c.stmt atIns) :=
  ⟨c.ins, sh.insIn, sh.ins.symm, records⟩

#assert_std_axioms moved_past Setup.took_settlement Setup.receipt_of_entries

theorem Setup.receipt_matches {W : World} {P : Port} {Bs : List (List Exit)} {rent more : Nat}
    {c : Check E (Evident M)} {v' : Vault} (nb : ¬ Broken turbo s.asked)
    (bk : s.Books W P Bs rent more) (sh : Shown turbo s.asked s.cfg s.be s.instance_ s.room c P.v v')
    (recpt : s.Receipt W P.v.inbox (dgIn c.stmt atIns)) (j : Nat) (hj : j < c.ins.length) :
    ∃ back salt, P.v.deposits[P.v.inbox + j]? = some (back, c.ins[j].n.toNat) ∧
      s.ReadEntry W (P.v.inbox + j) c.ins[j] back salt := by
  obtain ⟨ds, asked, digest, entries⟩ := recpt
  have eq : ds = c.ins := inBlocks_inj (chain_eq nb asked sh.insIn (digest.trans sh.ins))
  subst ds
  obtain ⟨back, salt, entry⟩ := entries j hj
  refine ⟨back, salt, ?_, entry⟩
  obtain ⟨k, place, own, amount, ⟨y, words, key⟩, _⟩ := entry
  have recd : EntryRec P (W k) (P.v.inbox + j) := ((bk.recs k).says place own).2
  obtain ⟨x, n, found, read, z, hz, hn⟩ := recd.back
  have same : dg4 x = dg4 y := by
    have e (i : Nat) (hi : i < 4) := Option.some.inj ((read i hi).symm.trans (words i hi))
    unfold dg4
    rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide)]
  have ez := Option.some.inj (hz.symm.trans amount)
  subst z
  rw [same, key, ← hn] at found
  exact found

/-- Each kind of crossing records the quantity of its own asset.
The native-only sum is a separate projection. -/
private theorem entry_amount {Q : Asked} {d : Deposit} {x : PanZk.Zkvm.SolanaSquared.Book.Crossing}
    (entry : PanZk.Zkvm.SolanaSquared.Book.EntryIs turbo Q d x) : d.amount = x.n.toNat := by
  unfold PanZk.Zkvm.SolanaSquared.Book.EntryIs at entry
  grind

/-- Every consumed index has a checked crossing, a ledger deposit and a
matching vault entry. One run takes the very ports of the check. Its
pre-state supplies both the whole receipt and this indexed record. -/
def Setup.Consumed (v : Vault) : Prop :=
  ∀ i, i < v.inbox → ∃ c ∈ s.checks, ∃ (u u' : Port) (j : Nat) (hj : j < c.ins.length) (d : Deposit) (back salt : Dg),
    Shown turbo s.asked s.cfg s.be s.instance_ s.room c u.v u'.v ∧ i = u.v.inbox + j ∧
    s.queue[i]? = some d ∧ PanZk.Zkvm.SolanaSquared.Book.EntryIs turbo s.asked d c.ins[j] ∧
    d.amount = c.ins[j].n.toNat ∧ v.deposits[i]? = some (back, d.amount) ∧
    ∃ r ∈ s.runs, s.Took r u u' ∧ Moved u.v u'.v ∧ u.v.inbox ≤ u.v.deposits.length ∧
      s.Receipt r.before u.v.inbox (dgIn c.stmt atIns) ∧ s.ReadEntry r.before i c.ins[j] back salt

/-- Even a valid proof and a matching record in another run do not suffice
if the history has no movement across this index. -/
#tooth tooth_no_settlement : ∀ {v : Vault} {i : Nat}, i < v.inbox →
    (∀ r ∈ s.runs, ∀ u u', s.Took r u u' → u.v.inbox ≤ i → u'.v.inbox ≤ i) → ¬ s.Consumed v := by
  intro v i lt none consumed
  obtain ⟨c, _, u, u', j, hj, _, _, _, sh, idx, _, _, _, _, r, hr, took, _⟩ := consumed i lt
  have hi := none r hr u u' took (by omega)
  have := sh.inbox
  omega

#tooth tooth_missing_deposit : ∀ {v : Vault} {i : Nat},
    i < v.inbox → v.deposits[i]? = none → ¬ s.Consumed v := by
  intro v i lt empty consumed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, found, _⟩ := consumed i lt
  rw [empty] at found
  cases found

/-- **All that is taken for granted.** Of each field the note's table says where it is proved, or what is missing. What is said of the
program's runs is said unless one of the four things happened, so that it can be proved of the program: two batches with one digest are one batch to it. -/
structure Grants : Prop where
  /-- The program that is deployed is the one that Lean writes. -/
  emitted : build = .ok s.file
  /-- The program has an address of its own. -/
  program_ : s.program ≠ Dg.zero
  /-- The runtime derives one address for one record. -/
  one : ∀ V, s.vaults V → ∀ {t : Kind} {n : Nat} {x y : Dg}, At s.day s.asked s.program V t n x → At s.day s.asked s.program V t n y → x = y
  /-- The System program's is none of these. -/
  system : s.Apart Dg.zero
  few : s.runs.length < 2 ^ 36
  soon : s.now < 2 ^ 62
  /-- Accounts are as Solana's are: all their bytes are there, no more than 16 MB of them, and nobody has 2^62 lamports. -/
  accounts : ∀ k, Full (s.world k) ∧ ∀ z, (s.world k).hw aLamports = some z → z.toNat < 2 ^ 62
  /-- Solana goes on, with a runtime that does what its calls are for. -/
  up : ∀ t, s.now ≤ t → t < 2 ^ 62 → s.Up t
  /-- The vault was opened over a ledger in which nobody has anything. -/
  genesis : ∀ r ∈ s.runs, ¬ IsVault (r.before s.vault) s.program → IsVault (r.after s.vault) s.program →
    ∃ g, Genesis turbo s.asked s.cfg s.be g ∧ ∀ P Bs rent more, s.Books r.after P Bs rent more → P.v.root = rootOf turbo g
  /-- The program changes the root, the inbox or the exits only when it was shown a proof of just that. -/
  shown : s.Accounted (Shown turbo s.asked s.cfg s.be s.instance_ s.room)
  /-- Receipt premise. The digest in the proof was computed from the
  program-owned queue accounts. This is a link between the vault's recorded
  flow and the ledger proof, separate from the model's list of deposits. -/
  indexed : ∀ r ∈ s.runs, ∀ P P', s.Took r P P' → Moved P.v P'.v →
    ∀ c ∈ s.checks, Shown turbo s.asked s.cfg s.be s.instance_ s.room c P.v P'.v → s.Receipt r.before P.v.inbox (dgIn c.stmt atIns)
  /-- And only to the state of a certified block. -/
  certified : ∀ r ∈ s.runs, ∀ P P', s.Took r P P' → Moved P.v P'.v → Broke s ∨ s.Certified P'.v.root
  /-- A message that L1 carries out for a claim is a transaction of Solana, on the ledger's accounts. -/
  carried : RunsAsSolana s.reading s.name s.reads
  /-- At most a third of the stake of each table is off the rules. -/
  third : ∀ h, (s.net.table h).Third s.off
  /-- The others vote and sign by the rules. -/
  votes : ∀ h, PanZk.Zkvm.Samasika.Finality.Follows (s.net.table h) s.off (s.votes h)
  signs : SignsAhead s.net s.off s.votes

/-- All this, of a life of the program: its runs, by anybody, with anything, and whatever else the runtime did. -/
structure Supposed : Prop extends Grants s where
  life : Life s.day s.keccak s.asked s.program s.vaults s.file s.runs s.now s.world

/-! ## What is so -/

/-- **The vault with the port `P` is safe.** -/
structure Safe (P : Port) (g l : L2State) (acts : List (Action (Evident M))) : Prop where
  /-- Actions led from the empty ledger `g` to `l`, each taking from those alone who agreed to it (`Agreed`). -/
  genesis : Genesis turbo s.asked s.cfg s.be g
  ideal : Run s.cfg s.be g acts l
  /-- Carried debits are writes in the same verified packet's bank transition.
  An on-curve wallet has either its signature or the seeded-base authorization. -/
  signed : ∀ before e after m m' msg, acts = before ++ .exec e :: after → PanZk.Zkvm.SolanaSquared.applyAll s.cfg s.be g before = some m → PanZk.Zkvm.SolanaSquared.apply s.cfg s.be m (.exec e) = some m' →
    e.evidence = .bytecode (.inl (.tx msg)) → ∀ k had wrote n t x n' t' x', PanZk.Zkvm.SolanaSquared.get k m.accounts = some had → (k, wrote) ∈ e.writes → had = .svm n t x → wrote = .svm n' t' x' → n' < n → SignedFor s.reading s.name s.reads m e msg k n n' t t' x x'
  /-- `l` is under the vault's root, backed by it, and has taken in just the entries that the vault says. -/
  under : Under turbo s.asked P.v l
  inbox : l.inbox = P.v.inbox
  consumed : s.Consumed P.v
  /-- Every account of a key is at the address of a key, and has that key or one that it agreed to. -/
  homed : AllHomed s.cfg s.be l
  /-- The vault has what it owes: the entries that no batch took, the exits, and what every account still has. -/
  solvent : still P.v.untaken P.v.inbox P.v.reclaimed + still P.v.exits 0 P.v.claimed + PanZk.Zkvm.SolanaSquared.Book.stays l.accounts P.v.escaped ≤ P.v.lamports
  /-- Nothing is paid twice. -/
  once : P.v.claimed.Nodup ∧ P.v.reclaimed.Nodup

/-- **What was settled is final.** -/
structure Final (P : Port) (g : L2State) : Prop where
  settled : P.v.root = rootOf turbo g ∨ s.Certified P.v.root
  agree : ∀ {h h' : Statement Block} {x y : List Block}, s.net.Final h → s.net.Final h' → x ∈ h → y ∈ h' → x <:+ y ∨ y <:+ x
  /-- The producer hypotheses give growth above this particular certified
  prefix. No producer prefix is asserted for an uncertified genesis. -/
  grows : s.Certified P.v.root →
    let p := s.producers P.v.root
    p.run.after.Sound
      (p.run.rule_shown p.drawn p.records p.pivots (PanZk.Zkvm.Samasika.ssq_fits_shown p.late p.soon) p.floor) 22118 p.start

/-- What a claim of an exit hashed has two things with one digest: the outcome beside its payment. -/
def Setup.Clashes (ns : List Passed) (data : List UInt8) (Bs : List (List Exit)) : Prop :=
  Clash s.keccak (inputOf s.world s.program ns data) 4 (headOf s.world ns) (dataOf s.world ns) 0 Bs ∧
    ∃ m, Begins s.world s.program ns data m ∧ Clash s.keccak m 4 (headOf s.world ns) (dataOf s.world ns) 0 Bs

/-- **Whoever has something in the vault with the port `P` and the batches `Bs`, over the ledger `l`, has it out**, at any slot `t` from now on, by one transaction, given here with its accounts and its bytes.
It is anybody's to send: nobody signs one for the program but who pays for a record that it makes. `first` is the slot that the lease counted from when the vault was opened, and `more` the slots that key holders have. -/
structure Out (P : Port) (Bs : List (List Exit)) (more first : Nat) (l : L2State) (t : Nat) : Prop where
  /-- An exit is paid, whether the vault goes on or not: number `j` of batch `b`, which has a record at `R` while anything of it was not claimed, and `by_` paid for that. It is a payment (`kind`) of something, to an address that is
  not the program's; and not to whoever settled the batch, whom the record names. -/
  exit : ∀ (b j : Nat) (es : List Exit) (e : Exit) (R by_ : Dg), Bs[b]? = some es → es[j]? = some e → before Bs b + j ∉ P.v.claimed → 0 < e.n.toNat → e.kind = .ofNat kValue ∨ e.kind = .ofNat kBack →
    At s.day s.asked s.program s.vault .batch b R → s.PaidBy R bPayer by_ → s.Apart e.to → e.to ≠ Life.whoever → ¬ (s.world e.to).own s.program → s.Apart by_ →
    let ns := reclaimSlots s.vault R e.to by_; let data := claimData b j e (treeSibs (nodeH s.keccak) 8 (leaves s.keccak s.vault (.ofNat b) es) j)
    s.Fits t ns data → s.Clashes ns data Bs ∨ s.Does t ns data (s.Gets e.to e.n.toNat 0)
  /-- When nothing was settled for the lease and the slots past it, the vault ends, if it was opened to end some day. -/
  ends : P.v.frozen = false → P.v.wind ≠ 0 → P.v.settledAt + P.v.lease + P.v.wind < t → s.Fits t (freezeSlots s.vault) freezeData →
    s.Does t (freezeSlots s.vault) freezeData fun W => ∃ P' Bs' rent', s.Books W P' Bs' rent' more ∧ P'.v = { P.v with frozen := true }
  /-- That is not put off from who waits. While an entry was not taken, the lease counts from no later than the end of its window, or the vault's first slot: its sender knew both when it sent. So `lease + wind` slots
  after the later of the two a batch has taken it, or one transaction ends the vault (`ends`) and one more gives it back (`entry`). -/
  waits : ∀ i sent, P.v.inbox ≤ i → P.sent[i]? = some sent → P.v.settledAt ≤ max (sent + (P.window + more)) first
  /-- A vault that ended gives back an entry that no batch took. Its record is at `E`, and `by_` paid for that. An account that crossed goes back by another instruction, of which nothing is said. -/
  entry : P.v.frozen = true → ∀ (i : Nat) (to : Dg) (n : Nat) (E by_ : Dg), P.v.inbox ≤ i → P.v.deposits[i]? = some (to, n) → i ∉ P.v.reclaimed →
    At s.day s.asked s.program s.vault .entry i E → (s.world E).w dKind ≠ some (.ofNat kAccount) → s.PaidBy E dPayer by_ → s.Apart to → s.Apart by_ →
    let ns := reclaimSlots s.vault E to by_
    s.Fits t ns reclaimData → s.Does t ns reclaimData (s.Gets to n 0)
  /-- And it pays each Solana account of the ledger that was not paid, at its own address, all that it has there; `who` sends it, the account itself or anybody, and pays for the record `R` that it was paid.
  Others may share digits of its place: the opening has a tree more for each digit that is shared, and is as good. A transaction of Solana has room for three trees; whoever wants a fourth in it has to find 96 bits of a hash.
  What the bytes show, whoever has the ledger has (`openingOf`). `tail`: the root in the vault is followed by zeros, as the program leaves it. Accounts under a key of the ledger's own are not among these. -/
  account : P.v.frozen = true → bytesAt (s.world s.vault).g (.ofNat ((s.world s.vault).a + (aData + (vState + 32)))) 18 = List.replicate 18 0 →
    ∀ e ∈ l.accounts, Solanas e.2 → 0 < PanZk.Zkvm.SolanaSquared.Book.lam e.2 → slot e.1 ∉ placed P.v → ∀ (R who : Dg), At s.day s.asked s.program s.vault .places (slot e.1) R →
    (s.world R).own s.program ∨ (s.world R).hw aLen = some 0 → s.Apart (nar e.1) → ¬ (s.world (nar e.1)).own s.program → nar e.1 ≠ Dg.zero → s.Purse who →
    let ns := escapeSlots who s.vault R (nar e.1); let data := escapeData (openingOf l e.1 e.2)
    s.Fits t ns data → s.Does t ns data fun W' => ∃ (z n : UInt64),
      (s.world R).hw aLamports = some z ∧ n.toNat = PanZk.Zkvm.SolanaSquared.Book.lam e.2 ∧
      EscapePaid s.program R (nar e.1) who s.world W' (136 * perByte s.rate s.years) n ∧
      s.Gets (nar e.1) (PanZk.Zkvm.SolanaSquared.Book.lam e.2)
        (open Classical in if nar e.1 = who ∧ ¬ (s.world R).own s.program then s.placesCost - z.toNat else 0) W'

/-- **What a user has**: the vault's account has the books of a port that is safe, final, and lets everybody out. -/
def Holds : Prop :=
  IsVault (s.world s.vault) s.program → ∃ P Bs rent more first g l acts, s.Books s.world P Bs rent more ∧ s.OpenedAt first ∧ Safe s P g l acts ∧ Final s P g ∧
    ∀ t, s.now ≤ t → t < 2 ^ 62 → Out s P Bs more first l t

/-! ## The assembly -/

/-- What the life of the program carries of the vault's port. -/
def Setup.Story (V : Dg) (at_ : Nat) (P : Port) : Prop :=
  Since turbo s.asked s.native V at_ P ∧ (V = s.vault → (∃ first, s.OpenedAt first ∧ Waits first at_ P) ∧
    ∃ g, Genesis turbo s.asked s.cfg s.be g ∧ Grounded turbo s.asked s.cfg s.be g P.v ∧ s.Consumed P.v ∧ (P.v.root = rootOf turbo g ∨ s.Certified P.v.root))

omit [DecidableEq E] in
theorem Setup.takes_ : Takes turbo s.asked s.perm s.be s.instance_ := everything_takes ..

variable {s}

/-- No two records have one address, unless that is what happened. -/
theorem Supposed.names (a : Supposed s) (ok : ¬ Broke s) : Names s.day s.asked s.program s.vaults where
  prog := a.program_
  one h _ _ _ _ p q := a.one _ h p q
  two h h' _ _ _ _ _ p q := Classical.byContradiction fun no => ok (.inr (.inr (.inr ⟨_, _, _, _, _, _, _, h, h', p, q, no⟩)))

theorem story_carried (a : Supposed s) (ok : ¬ Broke s) : Carries s.Story s.day s.keccak s.asked s.native s.program s.runs := by
  have nb : ¬ Broken turbo s.asked := fun b => ok (.inl b)
  haveI : Nonempty (Evident M) := ⟨.inr none⟩
  refine ⟨And.left, ?_, ?_⟩
  · intro r hr V root start lease wind window gap rent more was is le books
    refine ⟨.opened _ _ _ _ _ _ _ le, fun e => ?_⟩
    subst e
    obtain ⟨g, gen, same⟩ := a.genesis r hr was is
    have e : root = rootOf turbo g := same _ _ _ _ books
    subst e
    refine ⟨⟨start, ⟨r, hr, was, is, _, _, _, _, books, rfl⟩, Nat.le_max_right _ _, fun i t _ h => ?_⟩, g, gen, grounded_opened gen _ _ _, (fun _ lt => False.elim (Nat.not_lt_zero _ lt)), .inl rfl⟩
    simp only [Settle.patient, List.getElem?_nil, reduceCtorEq] at h
  · intro r hr V P P' Bs Bs' rent rent' more slot ps on story b b' act
    refine ⟨.then_ _ on story.1 act, fun e => ?_⟩
    subst e
    obtain ⟨⟨first, opened, waits⟩, g, gen, ⟨acts, l, run, u, i, homed⟩, consumed, tip⟩ := story.2 rfl
    have took : s.Took r P P' := ⟨Bs, Bs', rent, rent', more, ps, b, b', act⟩
    have reached := port_reached story.1
    refine ⟨⟨first, opened, waits.acts story.1 on act⟩, g, gen, ?_, ?_, ?_⟩
    · exact grounded_acts nb (bookCfg_ok nb _) s.takes_ act reached (fun moved => by
        obtain ⟨c, hc, sh⟩ := (a.shown r hr P P' took moved).resolve_left ok
        rcases shown_proved (π := s.perm) sh with u | u | p
        · exact absurd (.inr (.inr (.inl ⟨c, hc, ⟨r, hr, P, P', took, moved, sh⟩, .inl u⟩))) ok
        · exact absurd (.inr (.inr (.inl ⟨c, hc, ⟨r, hr, P, P', took, moved, sh⟩, .inr u⟩))) ok
        · exact p) ⟨acts, l, run, u, i, homed⟩
    · change s.Consumed P'.v
      change s.Consumed P.v at consumed
      intro n hn
      obtain ⟨extra, extends_⟩ := acts_deposits act
      have ext : P'.v.deposits = P.v.deposits ++ extra := extends_
      by_cases past : n < P.v.inbox
      · obtain ⟨c, hc, v, v', j, hj, d, back, salt, sh, idx, queued, entry, am, found, recorded⟩ := consumed n past
        refine ⟨c, hc, v, v', j, hj, d, back, salt, sh, idx, queued, entry, am, ?_, recorded⟩
        rw [ext, List.getElem?_append_left (List.getElem?_eq_some_iff.1 found).1, found]
      have moved : Moved P.v P'.v := moved_past past hn
      obtain ⟨c, hc, sh⟩ := (a.shown r hr P P' took moved).resolve_left ok
      let j := n - P.v.inbox
      have idx : n = P.v.inbox + j := by unfold j; omega
      have hj : j < c.ins.length := by have := sh.inbox; omega
      obtain ⟨d, queued, entry⟩ := sh.next j hj
      have receipt := a.indexed r hr P P' took moved c hc sh
      obtain ⟨back, salt, found, record⟩ := s.receipt_matches nb b sh receipt j hj
      have am : d.amount = c.ins[j].n.toNat := entry_amount entry
      have prior : P.v.inbox ≤ P.v.deposits.length :=
        (PanZk.Zkvm.SolanaSquared.Book.reached_kept reached).inbox
      refine ⟨c, hc, P, P', j, hj, d, back, salt, sh, idx, ?_, entry, am, ?_, r, hr, took,
        moved, prior, receipt, ?_⟩
      · rw [idx]; exact queued
      · rw [idx, am, ext, List.getElem?_append_left (List.getElem?_eq_some_iff.1 found).1, found]
      · rw [idx]; exact record
    · by_cases q : Moved P.v P'.v
      · exact .inr ((a.certified r hr P P' took q).resolve_left ok)
      · have e : P'.v.root = P.v.root := (Classical.not_not.1 q).1
        exact tip.imp (e.trans ·) fun c => by show s.Certified P'.v.root; rw [e]; exact c

/-- **An entry that waits has its record**: at its address is an account of the program. -/
theorem an_entry_has_its_record {W : World} {P : Port} {Bs : List (List Exit)} {rent more i n : Nat} {to E' : Dg} (bk : s.Books W P Bs rent more) (at_ : At s.day s.asked s.program s.vault .entry i E') (un : P.v.inbox ≤ i)
    (is : P.v.deposits[i]? = some (to, n)) (fresh : i ∉ P.v.reclaimed) : (W E').own s.program :=
  Classical.byContradiction fun no => ((bk.recs E').unsaid at_ no).2 (List.getElem?_eq_some_iff.1 is).1 |>.elim (fun lt => absurd un (Nat.not_le.2 lt)) fresh

/-- **And so has a batch of which something was not claimed.** -/
theorem a_claim_has_its_record {W : World} {P : Port} {Bs : List (List Exit)} {rent more b j : Nat} {es : List Exit} {e : Exit} {R : Dg} (bk : s.Books W P Bs rent more) (at_ : At s.day s.asked s.program s.vault .batch b R)
    (hs : Bs[b]? = some es) (is : es[j]? = some e) (fresh : before Bs b + j ∉ P.v.claimed) (pos : 0 < e.n.toNat) : (W R).own s.program :=
  Classical.byContradiction fun no => by
    have z := ((bk.recs R).unsaid at_ no).2 es hs
    have := PanZk.Zkvm.SolanaSquared.Book.still_ge fresh (Life.flows es) (before Bs b) (Nat.le_add_right _ _) (n := e.n.toNat) (to := e.to) (by rw [Nat.add_sub_cancel_left, Life.flows, List.getElem?_map, is]; rfl)
    omega

/-- All that is so of this life at this moment, unless one of the four things happened. -/
theorem Supposed.stands (a : Supposed s) (ok : ¬ Broke s) : StandsWith s.Story s.day (WasTold s.keccak) s.keccak s.asked s.program s.vaults s.runs.length s.now s.world :=
  ((the_closed_world_stands a.emitted (a.names ok) a.life (story_carried a ok) a.few a.soon).resolve_left fun b => ok (.inl b)).resolve_left fun m => ok (.inr (.inl m))

/-- **What a user of SolanaSquared has**, whoever sent whatever: the vault is safe, what it settled is final, and what is theirs they have out alone; or one of four things happened that nobody is known to be
able to bring about. -/
theorem holds_of_life (a : Supposed s) : Broke s ∨ Holds s := by
  by_cases ok : Broke s
  · exact .inl ok
  refine .inr fun iv => ?_
  have nb : ¬ Broken turbo s.asked := fun b => ok (.inl b)
  have st := a.stands ok
  obtain ⟨P, Bs, rent, more, at_, le, ⟨since, story⟩, early, books⟩ := st.vaults s.vault iv
  replace st := st.weaken (J' := fun V slot P => Since turbo s.asked s.native V slot P) And.left
  obtain ⟨⟨first, opened, waits⟩, g, gen, ⟨acts, l, run, u, i, homed⟩, consumed, tip⟩ := story rfl
  have reached : PanZk.Zkvm.SolanaSquared.Book.Reached turbo s.asked s.native s.vault P.v := port_reached (p := Settle.patient P more) since
  have sol := (PanZk.Zkvm.SolanaSquared.Book.windout_solvent reached u).resolve_left nb
  have ruled : ∀ j, s.off j = false → s.net.Ruled j := fun j hj => signsAhead_ruled a.votes a.third a.signs hj
  refine ⟨P, Bs, rent, more, first, g, l, acts, books, opened,
    ⟨gen, run, fun _ _ _ _ _ _ _ _ step ev _ _ _ _ _ _ _ _ _ at_ mem e1 e2 less => a_debit_is_signed a.carried ev step (e1 ▸ at_) (e2 ▸ mem) less, u, i, consumed, homed, sol, (PanZk.Zkvm.SolanaSquared.Book.port_once since).1, (PanZk.Zkvm.SolanaSquared.Book.port_once since).2.1⟩,
    ⟨tip, fun f f' hx hy => certified_blocks_agree a.third ruled f f' hx hy,
      fun _ => let p := s.producers P.v.root; p.run.theorem2_ssq_shown p.drawn p.records p.late p.soon p.pivots p.floor⟩, fun t on small => ?_⟩
  obtain ⟨host, Sv, Py, Rn⟩ := a.up t on small
  have hV := st.begun _ iv
  refine ⟨?_, ?_, fun j sent un hs => waits.untaken j sent un hs, ?_, ?_⟩
  · intro b j es e R by_ hs is fresh pos kind at_R paid to_ named other from_ ns data ⟨⟨vm, k, En, hm, pays⟩, heard⟩
    have own : (s.world R).own s.program := a_claim_has_its_record books at_R hs is fresh pos
    obtain ⟨yp, y1, y2⟩ := paid
    obtain ⟨g', m, B, c | ⟨next, -, -, -, y, y', h1, h2, h3⟩⟩ := anyone_claims a.emitted (a.names ok) a.life st a.few small on host Sv iv le since early books hs is fresh kind at_R own ⟨y1, y2⟩
      ⟨(to_ _ hV).1, fun e => (to_ _ hV).2 _ _ (e ▸ at_R), (from_ _ hV).1, fun e => (from_ _ hV).2 _ _ (e ▸ at_R)⟩ named (fun x hx _ => by rcases hx with rfl | rfl <;> assumption) (fun o => absurd o other)
      (fun x _ => (a.accounts x).1) (fun x _ => (a.accounts x).2) rfl heard En hm pays
    · exact .inl ⟨c.1, m, B, c.2⟩
    · exact .inr ⟨_, next, y, y', h1, h2, h3⟩
  · intro live wind late ⟨⟨vm, k, En, hm, pays⟩, heard⟩
    obtain ⟨W', P', Bs', rent', next, -, bk', e, -⟩ := anyone_freezes a.emitted (a.names ok) a.life st a.few small on host Sv iv (a.accounts _).1 le since early books live wind late heard En hm pays
    exact ⟨W', next, P', Bs', rent', bk', e⟩
  · intro froz i to n E by_ un is fresh at_E kind paid to_ from_ ns ⟨⟨vm, k, En, hm, pays⟩, heard⟩
    have own : (s.world E).own s.program := an_entry_has_its_record books at_E un is fresh
    obtain ⟨yp, y1, y2⟩ := paid
    obtain ⟨W', P', Bs', rent', y, y', next, bk', h1, h2, h3⟩ := anyone_reclaims a.emitted (a.names ok) a.life st a.few small on host Sv iv le since early books froz is un fresh at_E own kind ⟨y1, y2⟩ ⟨to_, from_⟩
      (fun x _ => (a.accounts x).1) (fun x _ => (a.accounts x).2) heard En hm pays
    exact ⟨W', next, y, y', h1, h2, h3⟩
  · intro froz tail e he sol_ pos fresh R who at_R room to_ other nz purse ns data ⟨⟨vm, k, En, hm, pays⟩, heard⟩
    obtain ⟨x, kd, n, p, q, rec, k0, k3, worth, most⟩ := solanas_record (k := e.1) (u.good.ledger.accounts e he) sol_
    have opens := opening_opens nb u.good u.within.ledger he
    obtain ⟨g', m, B, next, -, -, ⟨_, _, _, _, paid, _⟩, _⟩ := anyone_escapes a.emitted (a.names ok) a.life st a.few small on host Sv Py Rn nb iv le since early books froz tail (O := openingOf l e.1 e.2) (key := nar e.1) rec
      (openingOf_few ..).1 (openingOf_few ..).2 (by refine Eq.trans u.root (Eq.trans opens.symm ?_); rw [i]; rfl) ⟨k0, k3⟩ (fun z => by rw [z] at worth; have : (0 : UInt64).toNat = 0 := rfl; omega) most (by rw [worth]; exact left_fits nb reached u he (out_none fresh))
      (fun p => fresh p.1) at_R other ⟨(to_ _ hV).1, fun e' => (to_ _ hV).2 _ _ (e' ▸ at_R), nz, purse.some_⟩ (fun _ => to_) purse.apart a.system
      (fun no => ⟨room.resolve_left no, purse.plain, purse.empty, purse.has⟩) (fun x _ => (a.accounts x).1) (fun x _ => (a.accounts x).2) heard En hm pays
    obtain ⟨z, y, y', hz, h1, h2, eq⟩ := paid
    refine ⟨_, next, z, n, hz, worth, ⟨z, y, y', hz, h1, h2, eq⟩, y, y', h1, h2, ?_⟩
    rw [← worth]
    exact Nat.le_of_eq eq

end

#assert_std_axioms Setup.receipt_matches tooth_unrelated_producer tooth_unaccepted_check tooth_missing_deposit tooth_no_settlement
end SolanaLift.SolanaSquared.Whole

#assert_std_axioms SolanaLift.SolanaSquared.Whole.story_carried SolanaLift.SolanaSquared.Whole.holds_of_life
