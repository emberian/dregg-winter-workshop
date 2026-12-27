// SPDX-License-Identifier: AGPL-3.0-or-later
//! SolanaSquared: one ledger of Solana accounts and accounts with their own verifier keys, and
//! instances of it inside one another.
//!
//! This file is Lean `PanZk.Zkvm.SolanaSquared` (`SolanaSquaredL2.lean`) in Rust, definition by
//! definition: [`Account`], [`State`], [`Exec`], [`Action`], the total function [`State::apply`] and
//! the court [`refutes`]. Where Lean answers `none`, this answers why ([`Refused`]). Numbers are
//! Lean's where they fit: an amount that leaves 64 bits is refused.
//!
//! * [`tree`]: the ledger under one BLAKE3 root, and the part of it a verifier needs;
//! * [`evidence`]: the verifiers `apply` calls. Solana transactions by conservation steps and sBPF
//!   runs, and proofs under accounts' own keys: a circuit admitted for a program, a signature, or a
//!   whole batch of a child instance;
//! * [`batch`]: a batch proved and received, its published data under a 144-byte ZODA header, and
//!   what a light client checks;
//! * [`pq_wallet`]: accounts under a quorum of ML-DSA-65 device keys, whose legs carry the signatures
//!   or leave them to one proof a batch;
//! * [`guarded_wallet`]: accounts of devices that guardians can give other devices, by releases of one event;
//! * [`wallet_book`]: such wallets under one book's key, the wallet in the account's commitment, so that proofs of the book take it out of a vault that has ended (`PqQuorumWalletBook.lean`);
//! * [`home`]: accounts that are an owner's house, of escrows, capabilities and voices whose steps are the program Lean emitted for them;
//! * [`gate`]: accounts that hold a withdrawal until their key proves a verdict on it, or a review is over;
//! * [`agent`]: agents that nobody has the key of, whose episodes anybody makes, each with one outcome;
//! * [`payword`]: accounts a payer streams from, a hash a payment, settled by one leg whatever their number;
//! * [`atomic`]: one step of several people in instances that know nothing of each other, done whole or not at all by the word of a chain of others;
//! * [`partition_market`]: accounts whose claims add up: cells, tranches, term loans and forecasts, paid out of one hoard whatever happens;
//! * [`market_rule`], [`market_evidence`]: what such a market comes to, as a function of the states of ledgers, of Solana and of Ethereum, and what shows it; [`portfolio`]: programs over several markets, and [`polytope_margin`]: one collateral under all of them;
//! * [`l2_rollup_finality`]: blocks of Base and of Robinhood Chain from a final state of Ethereum's, for markets and fills there;
//! * [`shielded_dispatch`]: cells where credentialed providers serve a demand together, at prices that all see, by plans that nobody does;
//! * [`evm_vk_account`]: accounts whose state is Ethereum's, a token's ledger under a Merkle-Patricia root, and one transaction over them, Solana's accounts and
//!   shielded notes (`SolanaSquaredEvmAccount.lean`);
//! * [`basket_market`]: accounts where orders on baskets of goods meet, a batch at a time, at one price a good;
//! * [`autopoietic_venue`]: a venue whose reserves are owned by shares that notes hold, and which pays for the depth, the news of other chains, the lighter circuits and
//!   the batches it needs;
//! * [`clock`]: sequential hash steps beside a ledger's slots, for receivers that do not take a proposer's word for time;
//! * [`qwen_gate`]: accounts that hold many withdrawals and release each on the verdict of a 24-layer language model, by a
//!   receipt, a matured bond or time;
//! * [`step`]: a ledger of accounts under keys whose batches are one proof, by the Lean-authored program
//!   `solanaSquaredStepBook`;
//! * [`vault`]: treasuries that count what they release, under circuits admitted for a floor;
//! * [`self_upgrade`]: such a treasury replacing its own key by a proof, batch by batch;
//! * [`frozen_subasset_unwind`]: a note of a right leaves a frozen vault, for what the right is worth at the venue that issued it (`FinancialNonGriefdomCapstone.lean`);
//! * [`credentials`]: who may come to a venue by a credential that says nothing else of them, a spent note shown innocent without
//!   saying which, and one act a credential a scope (`CredentialGate.lean`);
//! * `devnet` and `lifecycle` (feature `devnet`): the L1 vault in LiteSVM, and an instance's life against it, for the
//!   `solana_squared` program;
//! * [`blind_seq`]: orders sealed to a round of the committee, ordered as ciphertexts and opened by the batch it locks
//!   (`BlindSequencing.lean`);
//! * [`focil`]: what the seats have seen for a batch, and which batches they sign for it: a leader leaves out nothing that there is room for
//!   (`FocilInclusionList.lean`);
//! * [`forced_inbox`]: a queue on Ethereum, Base or Robinhood Chain that a vault has to take from, and entries that anybody may carry to Solana (`ForcedInclusionInbox.lean`);
//! * [`slot_encrypt`]: orders sealed to the whole committee under one short lattice ciphertext, opened by the keys
//!   its members release for the batch they lock, and what an order that does not open pays (`SlotEncryption.lean`);
//! * [`venue_superposition`]: every sealed payload in a cell of one length, and flow orders of several markets under one key
//!   that do not say which market they are for until their batch is opened (`MultiVenueSuperposition.lean`);
//! * [`samasika`]: who may make a slot's block, by a draw that stays private until the block is out, and which chain to follow
//!   (`Samasika/*.lean`, `SamasikaBook.lean`);
//! * [`samasika_keys`]: a producer's key, which forgets the slots behind it, and the file it lives in
//!   (`Samasika/KeySchedule.lean`, `Samasika/ForwardSecure.lean`);
//! * [`accountable_liveness`]: seats that keep silent pay for it, and from half the window on whoever proves a batch settles it
//!   (`AccountableLivenessAndTakeover.lean`);
//! * [`flow_share_proof`]: a seat's key by which its share of a batch's sum is checked, and the proof that a share is that seat's
//!   (`FlowShareCheck.lean`);
//! * [`economics`]: what an action pays, and how much a bonded sequencer may promise (`SequencerEconomics.lean`);
//! * `simulator` (tests): an instance over several epochs with people in it who cheat;
//! * [`operator`]: committee certificates and hand-offs, and the operator's faults
//!   (`FractalSolanaSquared.lean`, sections 4 and 5).
//!
//! **A child instance** settles on its parent as a [`VkAccount`]: its key names the child's
//! configuration, its commitment is the child's state, and its `port` is what the parent holds for
//! it (Lean `Kids.cons port`). A leg pays out of the port and no more: [`State::apply`] refuses a
//! port that would go below zero whatever the child's proof says. The one asset that an account may owe is a
//! bearer asset of its own ([`Backend::sub_asset_owner`]): what it owes is what others hold.

pub mod accountable_liveness;
pub mod agent;
pub mod agile;
pub mod atomic;
pub mod autopoietic_venue;
pub mod basket_market;
pub mod batch;
pub mod blind_combinatorial;
pub mod blind_seq;
pub mod bounty;
pub mod bounty_hunter;
pub mod word_ratchet;
pub mod canonical_markets;
pub mod certified;
pub mod clock;
pub mod collection;
pub mod credentials;
pub mod dark_ladder;
#[cfg(feature = "devnet")]
pub mod devnet;
pub mod economics;
pub mod evidence;
pub mod return_sweep;
pub mod evm_onboarding;
pub mod evm_vk_account;
pub mod fission;
pub mod fission_child;
pub mod fission_clmm;
pub mod fission_lob;
#[cfg(test)]
mod fission_properties;
pub mod flow_admit;
pub mod flow_curve;
pub mod flow_handover;
pub mod flow_keeper;
pub mod flow_settle;
pub mod frozen_escape;
pub mod flow_share_proof;
#[cfg(test)]
mod refusals;
pub mod focil;
pub mod forced_inbox;
pub mod frozen_subasset_unwind;
pub mod gate;
pub mod guarded_wallet;
pub mod home;
pub mod l2_rollup_finality;
#[cfg(feature = "devnet")]
pub mod lifecycle;
pub mod market_evidence;
pub mod market_rule;
pub mod mempool;
pub mod named_crosschain_invoice;
pub mod note_box;
pub mod reverse_order;
pub mod oblivious_directory_account;
pub mod operator;
pub mod partition_hall;
pub mod partition_key;
pub mod partition_market;
pub mod partition_split;
pub mod payword;
pub mod polytope_margin;
pub mod portfolio;
pub mod pq_wallet;
pub mod private_l3;
pub mod qwen_gate;
pub mod round_layer;
pub mod routed_nullifiers;
pub mod samasika;
pub mod samasika_keys;
pub mod scoring_dealer;
pub mod sealed_queue;
pub mod self_upgrade;
pub mod shielded_amm;
pub mod shielded_consolidate;
pub mod shielded_dispatch;
pub mod shielded_note;
pub mod shielded_spend;
#[cfg(any(test, feature = "deterministic-testing"))]
pub mod simulator;
pub mod slot_encrypt;
pub mod step;
mod tape;
pub mod tree;
pub mod universal_vk;
pub mod vault;
pub mod venue_circuit;
pub mod venue_superposition;
pub mod wallet_book;

use std::collections::BTreeMap;

use crate::bushel_host::{Digest50, digest50};
use dsig_solana_wire::claim_run::dg;
use dsig_solana_wire::ledger_run::{ACCOUNT, CALL, Crossing, VALUE, carried, next_first, update_of};
use tree::Trie;

pub type Digest = Digest50;
/// An account's address. A Solana address is its 32 bytes and 18 zeros ([`solana_key`]).
pub type Key = Digest50;
/// The 64-bit id an asset was registered with.
pub type Asset = u64;

/// Lamports.
pub const NATIVE: Asset = 0;

pub fn solana_key(address: &[u8; 32]) -> Key {
    let mut k = [0; 50];
    k[..32].copy_from_slice(address);
    k
}

/// Amounts of assets. Entries of one asset add up.
pub type Balances = Vec<(Asset, i128)>;

/// How much of `a`.
pub fn net(x: &[(Asset, i128)], a: Asset) -> i128 {
    x.iter().filter(|e| e.0 == a).map(|e| e.1).sum()
}

/// Every asset adds up to nothing.
pub fn balanced(x: &[(Asset, i128)]) -> bool {
    x.iter().all(|e| net(x, e.0) == 0)
}

fn solvent(x: &[(Asset, i128)]) -> bool {
    x.iter().all(|e| e.1 >= 0)
}

/// Whether `a` is a bearer asset that the account at `home` alone issues (Lean `isHomeSubAsset`).
fn is_home_sub_asset<P>(cfg: &Rules<'_>, be: &impl Backend<P>, home: &Key, a: Asset) -> bool {
    let own = |(h, kind): (Key, u64)| h == *home && scoring_dealer::derive_drg_right_sub_asset(home, kind) == a;
    a != NATIVE && !(cfg.bridged)(a) && be.sub_asset_owner(a).is_some_and(own)
}

/// Nothing below zero but what the account at `home` issued of its own bearer assets (Lean `portSolvent`).
fn port_solvent<P>(cfg: &Rules<'_>, be: &impl Backend<P>, home: &Key, port: &[(Asset, i128)]) -> bool {
    port.iter().all(|e| e.1 >= 0 || is_home_sub_asset(cfg, be, home, e.0))
}

/// Add `n` of `a`.
pub fn bump(x: &mut Balances, a: Asset, n: i128) {
    match x.iter_mut().find(|e| e.0 == a) {
        Some(e) => e.1 += n,
        None => x.push((a, n)),
    }
}

/// A leg's movement of one asset, into the account when positive.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Delta {
    pub asset: Asset,
    pub delta: i64,
}

fn of_deltas(ds: &[Delta]) -> impl Iterator<Item = (Asset, i128)> + '_ {
    ds.iter().map(|d| (d.asset, d.delta as i128))
}

/// An account that is a verifier key's.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VkAccount {
    pub vk: Digest,
    /// What every key this account ever has must refine.
    pub floor: Option<Digest>,
    pub commitment: Digest,
    pub port: Balances,
    pub nonce: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Account {
    /// A Solana account: its lamports, its tokens when it is a token account, and the digest of its
    /// owner and data. A wrapped SOL account's tokens are its lamports: it is given with none.
    Svm { lamports: u64, token: Option<(Asset, u64)>, data: Digest },
    /// A mint of the ledger's own.
    Mint { lamports: u64, asset: Asset, supply: u64, data: Digest },
    Vk(VkAccount),
}

impl Account {
    /// What the account holds. A mint owes its supply.
    pub fn holds(&self) -> Balances {
        match self {
            Account::Svm { lamports, token, .. } => {
                let mut b = vec![(NATIVE, *lamports as i128)];
                b.extend(token.map(|(a, n)| (a, n as i128)));
                b
            }
            Account::Mint { lamports, asset, supply, .. } => vec![(NATIVE, *lamports as i128), (*asset, -(*supply as i128))],
            Account::Vk(v) => v.port.clone(),
        }
    }

    pub fn as_vk(&self) -> Option<&VkAccount> {
        match self {
            Account::Vk(v) => Some(v),
            _ => None,
        }
    }

    /// The account's encoding, which its leaf in the ledger's tree hashes.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut b = Vec::new();
        let u = |b: &mut Vec<u8>, v: u64| b.extend(v.to_le_bytes());
        match self {
            Account::Svm { lamports, token, data } => {
                b.push(if token.is_some() { 1 } else { 0 });
                u(&mut b, *lamports);
                if let Some((a, n)) = token {
                    u(&mut b, *a);
                    u(&mut b, *n);
                }
                b.extend(data);
            }
            Account::Mint { lamports, asset, supply, data } => {
                b.push(2);
                [*lamports, *asset, *supply].into_iter().for_each(|v| u(&mut b, v));
                b.extend(data);
            }
            Account::Vk(v) => {
                b.push(if v.floor.is_some() { 4 } else { 3 });
                b.extend(v.vk);
                b.extend(v.floor.iter().flatten());
                b.extend(v.commitment);
                u(&mut b, v.nonce);
                b.extend((v.port.len() as u32).to_le_bytes());
                for (a, n) in &v.port {
                    u(&mut b, *a);
                    b.extend(n.to_le_bytes());
                }
            }
        }
        b
    }

    /// Read [`Self::to_bytes`] from the front of `b`.
    pub fn read(b: &mut &[u8]) -> Option<Self> {
        fn take<const N: usize>(b: &mut &[u8]) -> Option<[u8; N]> {
            let (a, rest) = b.split_first_chunk::<N>()?;
            *b = rest;
            Some(*a)
        }
        let u = |b: &mut &[u8]| take::<8>(b).map(u64::from_le_bytes);
        let [tag] = take(b)?;
        Some(match tag {
            0 | 1 => Account::Svm {
                lamports: u(b)?,
                token: if tag == 1 { Some((u(b)?, u(b)?)) } else { None },
                data: take(b)?,
            },
            2 => Account::Mint { lamports: u(b)?, asset: u(b)?, supply: u(b)?, data: take(b)? },
            3 | 4 => {
                let vk = take(b)?;
                let floor = if tag == 4 { Some(take(b)?) } else { None };
                let (commitment, nonce) = (take(b)?, u(b)?);
                let n = u32::from_le_bytes(take(b)?) as usize;
                if n > b.len() / 24 {
                    return None;
                }
                let port = (0..n).map(|_| Some((u(b)?, i128::from_le_bytes(take(b)?)))).collect::<Option<_>>()?;
                Account::Vk(VkAccount { vk, floor, commitment, port, nonce })
            }
            _ => return None,
        })
    }
}

/// Accounts by address, under their root. A verifier may hold a part of the tree and the accounts in
/// it; asking for one outside that part is [`Refused::NotWitnessed`], which is not an answer.
#[derive(Clone, Debug, Default)]
pub struct Ledger {
    accounts: BTreeMap<Key, Account>,
    tree: Trie,
}

impl Ledger {
    pub fn get(&self, k: &Key) -> Result<Option<&Account>, Refused> {
        match self.tree.get(k).ok_or(Refused::NotWitnessed)? {
            None => Ok(None),
            Some(leaf) => {
                let a = self.accounts.get(k).ok_or(Refused::NotWitnessed)?;
                // The part of a ledger a verifier is given comes with accounts to match its leaves.
                if tree::value_hash(&a.to_bytes()) == leaf { Ok(Some(a)) } else { Err(Refused::NotWitnessed) }
            }
        }
    }

    pub fn put(&mut self, k: Key, a: Account) -> Result<(), Refused> {
        self.tree.put(&k, tree::value_hash(&a.to_bytes())).ok_or(Refused::NotWitnessed)?;
        self.accounts.insert(k, a);
        Ok(())
    }

    pub fn iter(&self) -> impl Iterator<Item = (&Key, &Account)> {
        self.accounts.iter()
    }

    pub fn tree(&self) -> &Trie {
        &self.tree
    }

    /// The part of the ledger that answers for `keys`.
    pub fn witness<'a>(&self, keys: impl IntoIterator<Item = &'a Key>) -> Ledger {
        let keys: std::collections::BTreeSet<&Key> = keys.into_iter().collect();
        Ledger {
            accounts: keys.iter().filter_map(|k| Some((**k, self.accounts.get(*k)?.clone()))).collect(),
            tree: self.tree.prune(keys),
        }
    }

    fn held_by(&self, k: &Key) -> Result<Balances, Refused> {
        Ok(self.get(k)?.map(Account::holds).unwrap_or_default())
    }
}

/// Lean `L2State`.
#[derive(Clone, Debug, Default)]
pub struct State {
    pub accounts: Ledger,
    /// Keys anyone registered.
    pub registry: Trie,
    /// The balances of the vault above: L1's, or the parent's port for this instance.
    pub vault: Balances,
    /// Lamports of the fees that the ledger collected. No action pays them out.
    pub fees: u64,
    /// How many of the deposits above were taken in.
    pub inbox: u64,
    /// Transactions done.
    pub done: Trie,
    /// The `$DREGG` the proposers bonded. The court moves it, not the kernel.
    pub bond_pool: u64,
    pub slot: u64,
}

/// The commitments held above of a state (Lean `Header`), whose digest is [`State::commitment`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StateHeader {
    /// The roots of the ledger and of the transactions done, with the kernel's counters.
    pub accounts: [u8; 32],
    pub done: [u8; 32],
    pub fees: u64,
    pub inbox: u64,
    pub registry: [u8; 32],
    pub vault: Balances,
    pub bond_pool: u64,
    pub slot: u64,
}

impl StateHeader {
    pub fn digest(&self) -> Digest {
        // Entry by entry, as the kernel reads them: another order is another state.
        let vault: Vec<u8> = self.vault.iter().flat_map(|(a, n)| [&a.to_le_bytes()[..], &n.to_le_bytes()].concat()).collect();
        let counters: Vec<u8> = [self.fees, self.inbox, self.bond_pool, self.slot].iter().flat_map(|v| v.to_le_bytes()).collect();
        digest50(b"solana-squared.state/v1", &[&self.accounts, &self.done, &self.registry, &vault, &counters])
    }
}

impl State {
    pub fn header(&self) -> StateHeader {
        StateHeader {
            accounts: self.accounts.tree.root(),
            done: self.done.root(),
            fees: self.fees,
            inbox: self.inbox,
            registry: self.registry.root(),
            vault: self.vault.clone(),
            bond_pool: self.bond_pool,
            slot: self.slot,
        }
    }

    pub fn commitment(&self) -> Digest {
        self.header().digest()
    }

    /// What the ledger holds of an asset (Lean `supply`). Of a whole state only.
    pub fn supply(&self, a: Asset) -> i128 {
        self.accounts.iter().map(|(_, x)| net(&x.holds(), a)).sum::<i128>() + if a == NATIVE { self.fees as i128 } else { 0 }
    }
}

// --- Actions ---

/// A deposit recorded above.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Deposit {
    pub asset: Asset,
    pub amount: u64,
    pub to: Key,
    /// What comes along ([`Crossing`]): [`VALUE`], a call, or an account.
    pub kind: u64,
    /// Whose address above has the lamports back if it does not stay.
    pub back: [u8; 32],
    /// The salt of a call's message, or the marked digest of an account ([`dsig_solana_wire::crossing::marked`]), or the mint of tokens; zero with lamports alone.
    pub what: step::Root,
}

impl Deposit {
    /// Lamports alone for `to`, whose address on this side has them back.
    pub fn value(amount: u64, to: Key) -> Self {
        Self::value_back(amount, to, to[..32].try_into().expect("32 bytes"))
    }

    /// The entry of an L1 vault whose record is `r`.
    pub fn of_record(r: &[u8]) -> Self {
        use dsig_solana_wire::bridge_vault as l1;
        let u = |at: usize| u64::from_le_bytes(r[at..at + 8].try_into().expect("8 bytes"));
        let (kind, back) = (u(l1::D_KIND), r[l1::D_BACK..l1::D_PAYER].try_into().expect("32 bytes"));
        let what = match kind {
            CALL => l1::message_salt(&r[l1::DEPOSIT_LEN..]),
            ACCOUNT => dg(&r[l1::DEPOSIT_LEN..]),
            _ => step::ZERO,
        };
        Deposit { asset: NATIVE, amount: u(l1::D_AMOUNT), to: r[l1::D_TO..l1::D_CHAIN].try_into().expect("50 bytes"), kind, back, what }
    }

    /// The data of the entry, which its digests have.
    pub fn data(&self) -> step::Root {
        carried(&dg(&self.back), &self.what)
    }

    /// All of it.
    pub fn to_bytes(&self) -> Vec<u8> {
        let what: Vec<u8> = self.what.iter().flat_map(|w| w.to_le_bytes()).collect();
        [&self.asset.to_le_bytes()[..], &self.amount.to_le_bytes(), &self.to, &self.kind.to_le_bytes(), &self.back, &what].concat()
    }

    pub fn from_bytes(b: &[u8; 138]) -> Self {
        let u = |at: usize| u64::from_le_bytes(b[at..at + 8].try_into().expect("8 bytes"));
        let (to, back) = (b[16..66].try_into().expect("50 bytes"), b[74..106].try_into().expect("32 bytes"));
        Deposit { asset: u(0), amount: u(8), to, kind: u(66), back, what: dg(&b[106..]) }
    }

    /// As a step ledger's digests have it. `None` for a key of more than 32 bytes.
    pub fn crossing(&self) -> Option<Crossing> {
        (self.to[32..] == [0; 18]).then(|| Crossing { to: dg(&self.to), n: self.amount, kind: self.kind, data: self.data() })
    }

    /// The same of an entry that a step ledger takes: lamports with what they bring, or tokens, which go back. An amount of another asset that is not said to be
    /// tokens is neither.
    pub fn taken(&self) -> Option<Crossing> {
        self.crossing().filter(|x| x.is_token() || self.asset == NATIVE)
    }

    /// Lamports alone for `to`, for `back` to have back.
    pub fn value_back(amount: u64, to: Key, back: [u8; 32]) -> Self {
        Deposit { asset: NATIVE, amount, to, kind: VALUE, back, what: step::ZERO }
    }
}

/// Lean `Config`. The deposits are the ones at hand, the first of them number `first`.
#[derive(Clone, Copy)]
pub struct Rules<'a> {
    /// Assets that come from above.
    pub bridged: &'a dyn Fn(Asset) -> bool,
    /// The asset id a mint's address was registered with.
    pub asset_of: &'a dyn Fn(&Key) -> Option<Asset>,
    pub first: u64,
    pub deposits: &'a [Deposit],
    /// The digest of an account of the System program without data.
    pub empty: Digest,
    /// The place of an address in the ledger's tree, for a tree with fewer places than addresses; `None`: each address has its
    /// own. A deposit makes no account where another address has the place. Looked for among the accounts at hand, so a
    /// ledger with places is given whole.
    pub place: Option<&'a dyn Fn(&Key) -> u64>,
    /// The accounts of the ledger that the transaction with a digest names, programs aside, read off its
    /// message. `None` when the batch came without that message.
    pub names: &'a dyn Fn(&Digest) -> Option<Vec<Key>>,
    /// The digest a change of key is done under: of the account, its nonce and the next key.
    pub handover_tx: &'a dyn Fn(&Key, u64, &Digest) -> Digest,
    /// The address of an account that is made: of its key, its floor, its first commitment and a number its maker chose.
    pub home: &'a dyn Fn(&Digest, Option<&Digest>, &Digest, u64) -> Key,
}

/// An update of a [`VkAccount`].
#[derive(Clone, Debug)]
pub struct Leg<P> {
    pub key: Key,
    pub commitment: Digest,
    pub deltas: Vec<Delta>,
    pub proof: P,
    /// How many of the account's nonces it leaves out, none past the generation of its key: what was signed for those is void after it.
    pub skip: u64,
}

/// What a leg's proof states: the public words of a proof under the account's key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LegStatement {
    pub tx: Digest,
    pub key: Key,
    pub nonce: u64,
    pub slot: u64,
    pub before: Digest,
    pub after: Digest,
    pub deltas: Vec<Delta>,
}

impl LegStatement {
    pub fn digest(&self) -> Digest {
        let deltas: Vec<u8> = self.deltas.iter().flat_map(|d| [d.asset.to_le_bytes(), d.delta.to_le_bytes()].concat()).collect();
        let (nonce, slot) = (self.nonce.to_le_bytes(), self.slot.to_le_bytes());
        digest50(b"solana-squared.leg/v1", &[&self.tx, &self.key, &nonce, &slot, &self.before, &self.after, &deltas])
    }
}

/// How the Solana accounts an action writes were established.
#[derive(Clone, Debug)]
pub enum Evidence<P> {
    /// Conservation steps of the built-in programs. Nothing was run.
    Builtin(P),
    /// Runs of deployed bytecode, their invocations joined.
    Bytecode(P),
}

#[derive(Clone, Debug)]
pub struct Exec<P> {
    pub tx: Digest,
    pub writes: Vec<(Key, Account)>,
    /// Looked at only when there are writes.
    pub evidence: Option<Evidence<P>>,
    pub legs: Vec<Leg<P>>,
    /// What leaves to the instance above.
    pub exits: Vec<(Asset, u64)>,
    pub fee: u64,
}

impl<P> Exec<P> {
    /// Whose transaction it is (Lean `Exec.does`): the action touches an account, and writes or has a leg of
    /// every account its transaction names. Otherwise anyone could use up the digest of a transaction whose
    /// accounts they leave as they were.
    fn does(&self, cfg: &Rules<'_>) -> bool {
        let touches = |k: &Key| self.writes.iter().any(|w| w.0 == *k) || self.legs.iter().any(|g| g.key == *k);
        !(self.writes.is_empty() && self.legs.is_empty()) && (cfg.names)(&self.tx).is_some_and(|ks| ks.iter().all(touches))
    }
}

/// What the evidence for an action's writes states.
#[derive(Clone, Debug)]
pub struct SvmStatement {
    pub tx: Digest,
    pub slot: u64,
    pub before: Vec<(Key, Option<Account>)>,
    pub after: Vec<(Key, Account)>,
    pub calls: Vec<(Key, Digest, Vec<Delta>)>,
    pub exits: Vec<(Asset, u64)>,
    pub fee: u64,
}

#[derive(Clone, Debug)]
pub enum Action<P> {
    Exec(Exec<P>),
    /// Any key may be registered.
    Register(Digest),
    /// A new [`VkAccount`], at the address [`Rules::home`] gives it, with the lamports that came there before it. With a floor, a proof that its key
    /// refines it.
    Create { vk: Digest, floor: Option<Digest>, commitment: Digest, number: u64, admission: Option<P> },
    /// A new key for an account: authorized under the present one, and admitted by the floor. It names no
    /// transaction: it is done under a digest of what it does ([`Rules::handover_tx`]).
    Upgrade { key: Key, vk: Digest, skip: u64, auth: P, admission: Option<P> },
    /// The next deposit of the queue above.
    Deposit,
    /// The next deposit of the queue above, which no account can take: it leaves again, to the address it was for.
    Refund(Deposit),
    Tick,
}

/// The verifiers the kernel calls.
pub trait Backend<P> {
    fn builtin(&self, st: &SvmStatement, p: &P) -> bool;
    fn bytecode(&self, st: &SvmStatement, p: &P) -> bool;
    /// A proof under a user's key.
    fn leg(&self, vk: &Digest, st: &LegStatement, p: &P) -> bool;
    /// The present key agrees to the next one: transaction, account, nonce, next key.
    fn handover(&self, vk: &Digest, tx: &Digest, key: &Key, nonce: u64, next: &Digest, p: &P) -> bool;
    /// A proof that a key refines a floor.
    fn floor(&self, floor: &Digest, vk: &Digest, p: Option<&P>) -> bool;
    /// The account that issues the bearer asset `a`, and the kind it is of (Lean `Config.subAssetOwner`). The kernel derives the asset again from the two. A receiver that
    /// knows of none takes no account that owes anything.
    fn sub_asset_owner(&self, a: Asset) -> Option<(Key, u64)> {
        let _ = a;
        None
    }
}

/// Why the kernel refuses an action.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    /// The action touches no account, or leaves out one its transaction names; or the transaction's message
    /// was not given.
    NotItsAccounts,
    /// The transaction was done before.
    Done,
    /// The evidence for the writes does not verify.
    Evidence,
    /// A write to or of a [`VkAccount`], or of a mint the ledger may not have.
    Write,
    /// No [`VkAccount`] is at the leg's or upgrade's address.
    NoSuchKeyAccount,
    /// The proof under the account's key does not verify.
    Leg,
    /// An account's port would go below zero.
    Port,
    /// What the action moves does not add up to nothing.
    Unbalanced,
    /// The vault above does not hold what would leave.
    Vault,
    /// The address is taken.
    Taken,
    NotRegistered,
    Handover,
    /// The key was not shown to refine the account's floor.
    Floor,
    /// There is no such deposit next, or no account can take it, or one can that is to be paid back.
    Deposit,
    /// An amount leaves 64 bits.
    Amount,
    /// The verifier was not given the part of the state the action needs.
    NotWitnessed,
}

// --- The kernel ---

/// What a Solana program may leave at `k`.
fn writable(cfg: &Rules<'_>, k: &Key, v: &Account) -> bool {
    match v {
        Account::Vk(_) => false,
        Account::Mint { asset, .. } => (cfg.asset_of)(k) == Some(*asset) && !(cfg.bridged)(*asset) && *asset != NATIVE,
        Account::Svm { .. } => true,
    }
}

impl VkAccount {
    /// What the proof of a leg must state.
    pub fn states<P>(&self, tx: Digest, slot: u64, g: &Leg<P>) -> LegStatement {
        LegStatement {
            tx,
            key: g.key,
            nonce: self.nonce.saturating_add(g.skip),
            slot,
            before: self.commitment,
            after: g.commitment,
            deltas: g.deltas.clone(),
        }
    }

    /// The account after an accepted leg.
    fn after<P>(&self, g: &Leg<P>) -> Result<Self, Refused> {
        let mut v = self.clone();
        of_deltas(&g.deltas).for_each(|(a, n)| bump(&mut v.port, a, n));
        v.commitment = g.commitment;
        v.nonce = update_of(self.nonce, g.skip).ok_or(Refused::Amount)? + 1;
        Ok(v)
    }
}

/// Add a deposit to an account that can hold its asset.
fn credit_to(a: Asset, n: u64, v: &Account) -> Option<Account> {
    let mut v = v.clone();
    match &mut v {
        Account::Svm { lamports, .. } if a == NATIVE => *lamports = lamports.checked_add(n)?,
        Account::Svm { token: Some((b, m)), .. } if *b == a => *m = m.checked_add(n)?,
        Account::Mint { lamports, .. } if a == NATIVE => *lamports = lamports.checked_add(n)?,
        Account::Vk(k) => bump(&mut k.port, a, n as i128),
        _ => return None,
    }
    Some(v)
}

/// The account a deposit goes to, after it. Lamports make an account where there is none and the place is
/// free. `None`: no account can take it, and [`Action::Refund`] is what the kernel accepts, so the queue
/// waits for no deposit (Lean `deposit_never_waits`).
fn credited(cfg: &Rules<'_>, l: &Ledger, d: &Deposit) -> Result<Option<Account>, Refused> {
    if !(cfg.bridged)(d.asset) {
        return Ok(None);
    }
    Ok(match l.get(&d.to)? {
        Some(v) => credit_to(d.asset, d.amount, v),
        None => {
            let free = cfg.place.is_none_or(|place| l.accounts.keys().all(|k| place(k) != place(&d.to)));
            (d.asset == NATIVE && free).then_some(Account::Svm { lamports: d.amount, token: None, data: cfg.empty })
        }
    })
}

/// The set `t` with one more member. Members carry no value.
fn insert(t: &mut Trie, k: &Digest) -> Result<(), Refused> {
    t.put(k, [1; 32]).ok_or(Refused::NotWitnessed)
}

fn member(t: &Trie, k: &Digest) -> Result<bool, Refused> {
    Ok(t.get(k).ok_or(Refused::NotWitnessed)?.is_some())
}

impl State {
    pub fn statement_of<P>(&self, e: &Exec<P>) -> Result<SvmStatement, Refused> {
        Ok(SvmStatement {
            tx: e.tx,
            slot: self.slot,
            before: e.writes.iter().map(|w| Ok((w.0, self.accounts.get(&w.0)?.cloned()))).collect::<Result<_, _>>()?,
            after: e.writes.clone(),
            calls: e.legs.iter().map(|g| (g.key, g.commitment, g.deltas.clone())).collect(),
            exits: e.exits.clone(),
            fee: e.fee,
        })
    }

    fn exec<P>(&self, cfg: &Rules<'_>, be: &impl Backend<P>, e: &Exec<P>) -> Result<State, Refused> {
        if !e.does(cfg) {
            return Err(Refused::NotItsAccounts);
        }
        if member(&self.done, &e.tx)? {
            return Err(Refused::Done);
        }
        if !e.writes.is_empty() {
            let st = self.statement_of(e)?;
            let ok = match &e.evidence {
                Some(Evidence::Builtin(p)) => be.builtin(&st, p),
                Some(Evidence::Bytecode(p)) => be.bytecode(&st, p),
                None => false,
            };
            if !ok {
                return Err(Refused::Evidence);
            }
        }
        let mut s = self.clone();
        // What the action moves, in all: it must come to nothing.
        let mut flow = Balances::new();
        for (k, v) in &e.writes {
            if !writable(cfg, k, v) || s.accounts.get(k)?.is_some_and(|a| a.as_vk().is_some()) {
                return Err(Refused::Write);
            }
            flow.extend(v.holds());
            flow.extend(s.accounts.held_by(k)?.into_iter().map(|(a, n)| (a, -n)));
            s.accounts.put(*k, v.clone())?;
        }
        for g in &e.legs {
            let v = s.accounts.get(&g.key)?.and_then(Account::as_vk).ok_or(Refused::NoSuchKeyAccount)?;
            if !be.leg(&v.vk, &v.states(e.tx, self.slot, g), &g.proof) {
                return Err(Refused::Leg);
            }
            let after = v.after(g)?;
            if !port_solvent(cfg, be, &g.key, &after.port) {
                return Err(Refused::Port);
            }
            flow.extend(of_deltas(&g.deltas));
            s.accounts.put(g.key, Account::Vk(after))?;
        }
        for &(a, n) in &e.exits {
            flow.push((a, n as i128));
            bump(&mut s.vault, a, -(n as i128));
        }
        flow.push((NATIVE, e.fee as i128));
        if !balanced(&flow) {
            return Err(Refused::Unbalanced);
        }
        if !solvent(&s.vault) {
            return Err(Refused::Vault);
        }
        s.fees = s.fees.checked_add(e.fee).ok_or(Refused::Amount)?;
        insert(&mut s.done, &e.tx)?;
        Ok(s)
    }

    fn next_deposit<'a>(&self, cfg: &Rules<'a>) -> Option<&'a Deposit> {
        cfg.deposits.get(self.inbox.checked_sub(cfg.first)? as usize)
    }

    /// **The kernel** (Lean `apply`).
    pub fn apply<P>(&self, cfg: &Rules<'_>, be: &impl Backend<P>, act: &Action<P>) -> Result<State, Refused> {
        let admits = |floor: &Option<Digest>, vk: &Digest, p: &Option<P>| match floor {
            Some(f) if !be.floor(f, vk, p.as_ref()) => Err(Refused::Floor),
            _ => Ok(()),
        };
        let mut s = self.clone();
        match act {
            Action::Exec(e) => return self.exec(cfg, be, e),
            Action::Register(vk) => insert(&mut s.registry, vk)?,
            Action::Create { vk, floor, commitment, number, admission } => {
                let key = (cfg.home)(vk, floor.as_ref(), commitment, *number);
                let port = match self.accounts.get(&key)? {
                    None => Vec::new(),
                    Some(Account::Svm { lamports, token: None, data }) if *data == cfg.empty => vec![(NATIVE, i128::from(*lamports))],
                    Some(_) => return Err(Refused::Taken),
                };
                if !member(&self.registry, vk)? {
                    return Err(Refused::NotRegistered);
                }
                admits(floor, vk, admission)?;
                let v = VkAccount { vk: *vk, floor: *floor, commitment: *commitment, port, nonce: 0 };
                s.accounts.put(key, Account::Vk(v))?;
            }
            Action::Upgrade { key, vk, skip, auth, admission } => {
                let mut v = self.accounts.get(key)?.and_then(Account::as_vk).ok_or(Refused::NoSuchKeyAccount)?.clone();
                let nonce = update_of(v.nonce, *skip).ok_or(Refused::Amount)?;
                let tx = (cfg.handover_tx)(key, nonce, vk);
                if member(&self.done, &tx)? {
                    return Err(Refused::Done);
                }
                if !member(&self.registry, vk)? {
                    return Err(Refused::NotRegistered);
                }
                if !be.handover(&v.vk, &tx, key, nonce, vk, auth) {
                    return Err(Refused::Handover);
                }
                admits(&v.floor, vk, admission)?;
                (v.vk, v.nonce) = (*vk, next_first(nonce).ok_or(Refused::Amount)?);
                s.accounts.put(*key, Account::Vk(v))?;
                insert(&mut s.done, &tx)?;
            }
            Action::Refund(d) => {
                if self.next_deposit(cfg) != Some(d) || (d.kind == VALUE && credited(cfg, &self.accounts, d)?.is_some()) {
                    return Err(Refused::Deposit);
                }
                s.inbox += 1;
            }
            Action::Deposit => {
                // Only a step ledger's batches run a message as they take it in, or let an account in.
                let d = self.next_deposit(cfg).filter(|d| d.kind == VALUE).ok_or(Refused::Deposit)?;
                let v = credited(cfg, &self.accounts, d)?.ok_or(Refused::Deposit)?;
                s.accounts.put(d.to, v)?;
                bump(&mut s.vault, d.asset, d.amount as i128);
                s.inbox += 1;
            }
            Action::Tick => s.slot += 1,
        }
        Ok(s)
    }

    /// The actions in order; the first refused one, with its place.
    pub fn apply_all<P>(&self, cfg: &Rules<'_>, be: &impl Backend<P>, acts: &[Action<P>]) -> Result<State, (usize, Refused)> {
        let mut s = self.clone();
        for (i, a) in acts.iter().enumerate() {
            s = s.apply(cfg, be, a).map_err(|e| (i, e))?;
        }
        Ok(s)
    }
}

// --- The court ---

/// What a proposer claims of a batch: the state it starts from, and the one after each action.
#[derive(Clone, Debug)]
pub struct Claim<P> {
    pub start: Digest,
    pub steps: Vec<(Action<P>, Digest)>,
}

/// Lean `refutes`: the challenger names step `i` and opens the state before it; the claim falls when
/// the kernel's state after it is not the claimed one. An opening that lacks a part of the state the
/// step needs refutes nothing. [`Rules::names`] reads the messages the claim was published with, so a claimed
/// execution without its message falls.
pub fn refutes<P>(cfg: &Rules<'_>, be: &impl Backend<P>, c: &Claim<P>, i: usize, opened: &State) -> bool {
    let Some((act, after)) = c.steps.get(i) else { return false };
    let before = if i == 0 { &c.start } else { &c.steps[i - 1].1 };
    opened.commitment() == *before
        && match opened.apply(cfg, be, act) {
            Ok(s) => s.commitment() != *after,
            Err(Refused::NotWitnessed) => false,
            Err(_) => true,
        }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Lean `SolanaSquaredL2.Example`, with its names.
    struct Be;

    const USD: Asset = 7;
    fn d(n: u8) -> Digest {
        let mut x = [0; 50];
        x[0] = n;
        x
    }
    const PAYER: u8 = 1;
    const WALLET: u8 = 2;
    const CELL: u8 = 3;
    const POOL: u8 = 4;
    const UNROLLED: u8 = 10;
    const FOLDED: u8 = 11;
    const ANY: u8 = 12;
    const FLOOR5: u8 = 100;

    impl Backend<()> for Be {
        fn builtin(&self, _: &SvmStatement, _: &()) -> bool {
            true
        }
        fn bytecode(&self, _: &SvmStatement, _: &()) -> bool {
            true
        }
        fn leg(&self, vk: &Digest, st: &LegStatement, _: &()) -> bool {
            if *vk == d(UNROLLED) || *vk == d(FOLDED) { 5 + st.after[0] == st.before[0] } else { *vk == d(ANY) }
        }
        fn handover(&self, _: &Digest, _: &Digest, _: &Key, _: u64, _: &Digest, _: &()) -> bool {
            true
        }
        fn floor(&self, f: &Digest, vk: &Digest, _: Option<&()>) -> bool {
            *f == d(FLOOR5) && (*vk == d(UNROLLED) || *vk == d(FOLDED))
        }
    }

    fn svm(lamports: u64, token: Option<(Asset, u64)>) -> Account {
        Account::Svm { lamports, token, data: d(0) }
    }

    fn start() -> State {
        let mut s = State { bond_pool: 1000, slot: 9, ..State::default() };
        let vk = |vk, floor, c, port| Account::Vk(VkAccount { vk: d(vk), floor, commitment: d(c), port, nonce: 0 });
        for (k, a) in [
            (PAYER, svm(1000, None)),
            (WALLET, svm(50, Some((USD, 0)))),
            (CELL, vk(UNROLLED, Some(d(FLOOR5)), 100, vec![])),
            (POOL, vk(ANY, None, 0, vec![(NATIVE, 300)])),
        ] {
            s.accounts.put(d(k), a).unwrap();
        }
        [UNROLLED, FOLDED, ANY].iter().for_each(|k| insert(&mut s.registry, &d(*k)).unwrap());
        s
    }

    fn with<R>(asset_of: Asset, f: impl FnOnce(&Rules<'_>) -> R) -> R {
        let deposits = [Deposit { asset: USD, ..Deposit::value(500, d(CELL)) }];
        f(&Rules { bridged: &|a| a == USD, asset_of: &|_| Some(asset_of), first: 0, deposits: &deposits, empty: d(0), place: None, names: &names, handover_tx: &handover_tx, home: &home })
    }

    /// Lean `Example.cfg.names`.
    fn names(tx: &Digest) -> Option<Vec<Key>> {
        let of: &[u8] = match tx[0] {
            1 => &[PAYER, WALLET],
            2 => &[WALLET, CELL],
            3 => &[CELL, POOL],
            5 => &[POOL],
            _ => &[],
        };
        Some(of.iter().map(|k| d(*k)).collect())
    }

    fn home(vk: &Digest, floor: Option<&Digest>, commitment: &Digest, number: u64) -> Key {
        super::evidence::home(vk, floor, commitment, number)
    }

    fn handover_tx(k: &Key, nonce: u64, vk: &Digest) -> Digest {
        digest50(b"test.handover", &[k, &nonce.to_le_bytes(), vk])
    }

    fn exec(tx: u8, writes: &[(u8, Account)], legs: &[(u8, u8, &[(Asset, i64)])], exits: &[(Asset, u64)], fee: u64) -> Action<()> {
        Action::Exec(Exec {
            tx: d(tx),
            writes: writes.iter().map(|(k, a)| (d(*k), a.clone())).collect(),
            evidence: Some(Evidence::Bytecode(())),
            legs: legs
                .iter()
                .map(|(k, c, ds)| Leg { skip: 0,
                    key: d(*k),
                    commitment: d(*c),
                    deltas: ds.iter().map(|&(asset, delta)| Delta { asset, delta }).collect(),
                    proof: (),
                })
                .collect(),
            exits: exits.to_vec(),
            fee,
        })
    }

    fn transfer() -> Action<()> {
        exec(1, &[(PAYER, svm(975, None)), (WALLET, svm(70, Some((USD, 0))))], &[], &[], 5)
    }

    fn upgrade(vk: u8) -> Action<()> {
        Action::Upgrade { skip: 0, key: d(CELL), vk: d(vk), auth: (), admission: None }
    }

    fn batch() -> Vec<Action<()>> {
        vec![
            Action::Deposit,
            transfer(),
            exec(2, &[(WALLET, svm(70, Some((USD, 200))))], &[(CELL, 95, &[(USD, -200)])], &[], 0),
            exec(3, &[], &[(CELL, 90, &[(USD, -100), (NATIVE, 30)]), (POOL, 1, &[(USD, 100), (NATIVE, -30)])], &[], 0),
            upgrade(FOLDED),
            exec(5, &[], &[(POOL, 2, &[(USD, -40)])], &[(USD, 40)], 0),
            Action::Tick,
        ]
    }

    /// Lean `batch_runs`, and `solanaSquared_zero_inflation` at each of its steps.
    #[test]
    fn batch_runs() {
        with(0, |cfg| {
            let (mut s, vault) = (start(), |s: &State, a| net(&s.vault, a));
            for a in batch() {
                let t = s.apply(cfg, &Be, &a).unwrap();
                for asset in [NATIVE, USD] {
                    assert_eq!(t.supply(asset) - s.supply(asset), vault(&t, asset) - vault(&s, asset));
                }
                s = t;
            }
            let cell = VkAccount { vk: d(FOLDED), floor: Some(d(FLOOR5)), commitment: d(90), port: vec![(USD, 200), (NATIVE, 30)], nonce: 1_024 };
            assert_eq!(s.accounts.get(&d(CELL)).unwrap(), Some(&Account::Vk(cell)));
            assert_eq!((s.supply(USD), vault(&s, USD), s.fees), (460, 460, 5));
        });
    }

    /// Lean `portSolvent`, `subAsset_sole_issuer_backed`: an account issues its own bearer asset, and owes what others hold of it. Nobody else owes any, and it owes nothing else.
    #[test]
    fn an_account_owes_its_own_bearer_asset_alone() {
        struct Knows(Asset);
        impl Backend<()> for Knows {
            fn builtin(&self, st: &SvmStatement, p: &()) -> bool {
                Be.builtin(st, p)
            }
            fn bytecode(&self, st: &SvmStatement, p: &()) -> bool {
                Be.bytecode(st, p)
            }
            fn leg(&self, vk: &Digest, st: &LegStatement, p: &()) -> bool {
                Be.leg(vk, st, p)
            }
            fn handover(&self, vk: &Digest, tx: &Digest, k: &Key, n: u64, next: &Digest, p: &()) -> bool {
                Be.handover(vk, tx, k, n, next, p)
            }
            fn floor(&self, f: &Digest, vk: &Digest, p: Option<&()>) -> bool {
                Be.floor(f, vk, p)
            }
            fn sub_asset_owner(&self, a: Asset) -> Option<(Key, u64)> {
                (a == self.0).then(|| (d(POOL), 3))
            }
        }
        const HOLDER: u8 = 5;
        let share = scoring_dealer::derive_drg_right_sub_asset(&d(POOL), 3);
        let mut s = start();
        s.accounts.put(d(HOLDER), Account::Vk(VkAccount { vk: d(ANY), floor: None, commitment: d(0), port: vec![(NATIVE, 300)], nonce: 0 })).unwrap();
        with(0, |cfg| {
            let issue = |n: i64, t| exec(t, &[], &[(POOL, 1, &[(share, -n), (NATIVE, 100)]), (HOLDER, 1, &[(share, n), (NATIVE, -100)])], &[], 0);
            let of = |s: &State, k| net(&s.accounts.get(&d(k)).unwrap().unwrap().holds(), share);
            let t = s.apply(cfg, &Knows(share), &issue(40, 6)).unwrap();
            assert_eq!((of(&t, POOL), of(&t, HOLDER), t.supply(share)), (-40, 40, 0));
            // Back again, and no more than there are.
            let back = t.apply(cfg, &Knows(share), &issue(-40, 7)).unwrap();
            assert_eq!((of(&back, POOL), of(&back, HOLDER)), (0, 0));
            assert_eq!(t.apply(cfg, &Knows(share), &issue(-41, 7)).unwrap_err(), Refused::Port);
            // A receiver that does not know the asset, one that is told of another preimage, somebody else's issue, and another asset.
            assert_eq!(s.apply(cfg, &Be, &issue(40, 6)).unwrap_err(), Refused::Port);
            let other = exec(6, &[], &[(POOL, 1, &[(share ^ 1, -40)]), (HOLDER, 1, &[(share ^ 1, 40)])], &[], 0);
            assert_eq!(s.apply(cfg, &Knows(share ^ 1), &other).unwrap_err(), Refused::Port);
            assert_eq!(s.apply(cfg, &Knows(share), &other).unwrap_err(), Refused::Port);
            let theirs = exec(6, &[], &[(HOLDER, 1, &[(share, -40)]), (POOL, 1, &[(share, 40)])], &[], 0);
            assert_eq!(s.apply(cfg, &Knows(share), &theirs).unwrap_err(), Refused::Port);
            let lamports = exec(6, &[], &[(POOL, 1, &[(NATIVE, -301)]), (HOLDER, 1, &[(NATIVE, 301)])], &[], 0);
            assert_eq!(s.apply(cfg, &Knows(share), &lamports).unwrap_err(), Refused::Port);
        });
    }

    /// Lean's refused variants, each for its reason.
    #[test]
    fn refused() {
        let s = start();
        with(0, |cfg| {
            let no = |a: Action<()>| s.apply(cfg, &Be, &a).unwrap_err();
            // `inflation_refused`, `debt_refused`, `written_inflation_refused`.
            assert_eq!(no(exec(6, &[], &[(POOL, 1, &[(USD, 100)])], &[], 0)), Refused::Unbalanced);
            assert_eq!(no(exec(6, &[(WALLET, svm(50, Some((USD, 100))))], &[(POOL, 1, &[(USD, -100)])], &[], 0)), Refused::Port);
            assert_eq!(no(exec(6, &[(PAYER, svm(1001, None))], &[], &[], 0)), Refused::Unbalanced);
            // `write_refused`, `upgrade_refused`.
            assert_eq!(no(exec(6, &[(POOL, svm(300, None))], &[], &[], 0)), Refused::Write);
            assert_eq!(no(upgrade(ANY)), Refused::Floor);
            assert_eq!(no(upgrade(77)), Refused::NotRegistered);
            // `double_spend_refused`.
            let twice = |a: Action<()>| s.apply_all(cfg, &Be, &[a.clone(), a]).unwrap_err();
            assert_eq!(twice(transfer()), (1, Refused::Done));
            assert_eq!(twice(Action::Deposit), (1, Refused::Deposit));
            // An exit the vault does not hold.
            assert_eq!(no(exec(6, &[(PAYER, svm(990, None))], &[], &[(NATIVE, 10)], 0)), Refused::Vault);
        });
        with(USD, |cfg| {
            let mint = Account::Mint { lamports: 0, asset: USD, supply: 100, data: d(0) };
            let a = exec(6, &[(9, mint), (WALLET, svm(50, Some((USD, 100))))], &[], &[], 0);
            assert_eq!(s.apply(cfg, &Be, &a).unwrap_err(), Refused::Write);
        });
    }

    /// Lean's teeth `tooth_idle_action_uses_up_a_transfer` and `tooth_chosen_upgrade_digest_uses_up_a_transfer`, and
    /// what the court does with a claim that took such an action.
    #[test]
    fn nobody_uses_up_anothers_transaction() {
        with(0, |cfg| {
            let s = start();
            let idle = exec(1, &[], &[], &[], 0);
            let idle_leg = exec(1, &[], &[(POOL, 0, &[])], &[], 0);
            // A write of one of the transfer's two accounts, which moves nothing.
            let half = exec(1, &[(PAYER, svm(1000, None))], &[], &[], 0);
            // What the kernel would leave without the rule: the transfer's digest done, and nothing else but the leg's nonce.
            let mut squatted = s.clone();
            insert(&mut squatted.done, &d(1)).unwrap();
            for a in [idle, idle_leg, half] {
                assert_eq!(s.apply(cfg, &Be, &a).unwrap_err(), Refused::NotItsAccounts);
                let claim = Claim { start: s.commitment(), steps: vec![(a, squatted.commitment())] };
                assert!(refutes(cfg, &Be, &claim, 0, &s));
            }
            assert_eq!(squatted.apply(cfg, &Be, &transfer()).unwrap_err(), Refused::Done);
            // A transaction whose message nobody published.
            let quiet = Rules { names: &|_| None, ..*cfg };
            assert_eq!(s.apply(&quiet, &Be, &transfer()).unwrap_err(), Refused::NotItsAccounts);
            // A change of key is done under its own digest and leaves the transfer to be done.
            let t = s.apply(cfg, &Be, &upgrade(FOLDED)).unwrap();
            assert_eq!(member(&t.done, &handover_tx(&d(CELL), 0, &d(FOLDED))), Ok(true));
            let after = t.apply(cfg, &Be, &transfer()).unwrap();
            // The court derives the digest too: a claim that the change was done under the transfer's falls.
            let mut chosen = t.clone();
            chosen.done = squatted.done.clone();
            let claim = |c: &State| Claim { start: s.commitment(), steps: vec![(upgrade(FOLDED), c.commitment()), (transfer(), after.commitment())] };
            assert!(refutes(cfg, &Be, &claim(&chosen), 0, &s));
            assert!(!refutes(cfg, &Be, &claim(&t), 0, &s) && !refutes(cfg, &Be, &claim(&t), 1, &t));
        });
    }

    /// Lean `deposit_makes_an_account`; a mint takes lamports too.
    #[test]
    fn lamports_are_always_taken_in() {
        let deposits = [9, 8].map(|k| Deposit::value(5, d(k)));
        let cfg = Rules { bridged: &|_| true, asset_of: &|_| None, first: 0, deposits: &deposits, empty: d(0), place: None, names: &names, handover_tx: &handover_tx, home: &home };
        let mut s = start();
        s.accounts.put(d(8), Account::Mint { lamports: 1, asset: USD, supply: 0, data: d(0) }).unwrap();
        let s = s.apply_all(&cfg, &Be, &[Action::Deposit, Action::Deposit]).unwrap();
        assert_eq!(s.accounts.get(&d(9)).unwrap(), Some(&svm(5, None)));
        assert_eq!(s.accounts.get(&d(8)).unwrap(), Some(&Account::Mint { lamports: 6, asset: USD, supply: 0, data: d(0) }));
    }

    /// Two states with one commitment would let a proposer and a challenger run the kernel apart.
    #[test]
    fn the_commitment_is_of_the_vault_as_it_is() {
        let of = |vault| State { vault, ..start() }.commitment();
        assert_ne!(of(vec![(NATIVE, 5), (NATIVE, 10)]), of(vec![(NATIVE, 10), (NATIVE, 5)]));
        assert_ne!(of(vec![(NATIVE, 5)]), of(vec![(NATIVE, 5), (USD, 0)]));
    }

    /// Lean `court_runs`, with the opening a part of the state.
    #[test]
    fn court_runs() {
        with(0, |cfg| {
            let s = start();
            let after = s.apply(cfg, &Be, &transfer()).unwrap().commitment();
            let claim = |post| Claim { start: s.commitment(), steps: vec![(transfer(), post)] };
            let part = |keys: &[u8]| {
                let keys: Vec<Key> = keys.iter().map(|k| d(*k)).collect();
                State { accounts: s.accounts.witness(&keys), done: s.done.prune([&d(1)]), registry: s.registry.prune([]), ..s.clone() }
            };
            let opened = part(&[PAYER, WALLET]);
            assert_eq!(opened.commitment(), s.commitment());
            assert!(!refutes(cfg, &Be, &claim(after), 0, &opened) && !refutes(cfg, &Be, &claim(after), 0, &s));
            assert!(refutes(cfg, &Be, &claim(s.commitment()), 0, &opened));
            // Another state, or too little of this one, refutes nothing.
            assert!(!refutes(cfg, &Be, &claim(s.commitment()), 0, &State::default()));
            assert!(!refutes(cfg, &Be, &claim(s.commitment()), 0, &part(&[PAYER])));
            // A witness whose accounts are not its tree's is no opening.
            let mut lying = opened.clone();
            lying.accounts.accounts.insert(d(PAYER), svm(5000, None));
            assert_eq!(lying.apply(cfg, &Be, &transfer()).unwrap_err(), Refused::NotWitnessed);
        });
    }

    #[test]
    fn accounts_encode() {
        let v = VkAccount { vk: d(1), floor: Some(d(2)), commitment: d(3), port: vec![(1, 5), (2, 0)], nonce: 9 };
        let all = [
            svm(1, None),
            svm(1, Some((2, 3))),
            Account::Mint { lamports: 1, asset: 2, supply: 3, data: d(4) },
            Account::Vk(VkAccount { floor: None, ..v.clone() }),
            Account::Vk(v),
        ];
        let bytes: Vec<u8> = all.iter().flat_map(Account::to_bytes).collect();
        let mut r = &bytes[..];
        all.iter().for_each(|a| assert_eq!(Account::read(&mut r).as_ref(), Some(a)));
        assert!(r.is_empty() && Account::read(&mut &bytes[..20]).is_none());
    }
}
