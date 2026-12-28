// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a locked batch does to the ledger, as a function: the state before, the public part and the opened orders give one header
//! ([`assemble`]).
//!
//! The sequencer computes it to make a batch, computes it again after a restart and gets the same bytes, and a committee member
//! computes it before it signs a header. So a header is of the batch that the committee locked, and an operator that leaves out an order,
//! changes the order of two or adds one of its own gets no certificate.
//!
//! A batch is, in this order: a tick, what L1's queue brings ([`Entry`]), the public actions as they were accepted, one transaction for all
//! trades with the public pool ([`Draft::net`]), the fee of each blind order by ticket, and then what each of them holds. An action that the
//! ledger refuses leaves the state as it was, and so does an opened order that holds no transaction (Lean `garbage_changes_nothing`): its fee
//! is paid.
//!
//! A network whose manifest names Solana programs runs them, and one that has the configuration for it runs those that anybody deploys while it runs ([`deployments`]). Their accounts come down from L1 with their bytes, which the state keeps beside
//! the ledger's digests of them ([`Held`]). Members replay the message. On a message-enabled custody span the last proof must cover the run.
//! Where L1 itself checks the claims, an entry that cannot be taken in goes back with a proof of why ([`stuck`](panzk_zkvm::solana_squared::step::stuck)).

use solana_squared_book::book::flow_orders;
pub use solana_squared_book::book::NoteLog;

use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle};
use dsig_solana_wire::samasika::Tip;
use dsig_solana_wire::crossing::marked;
use dsig_solana_wire::ledger_run::{ACCOUNT, CALL, Crossing, EMPTY_DATA, VALUE, carried, is_token};
use std::borrow::Cow;
use std::cell::RefCell;
pub mod private_notes;
pub mod custody;
pub mod launchpad;
pub mod deployments;
pub mod port;
pub mod plan;
pub mod proven_contract;
pub use proven_contract::{ProvenContract, ProvenContractEnv};

use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};
use std::io;
use std::num::NonZeroU64;
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};

use dreggference_wire::pool5::DrgPool5Note;
use dsig_binfield::BinZkProfile;
use dsig_field::keccak::digest50_framed;
use dsig_realcrypto::mlkem_diversified::{ADDRESS_BYTES, Address as Payee};
use dsig_solana_wire::bridge_vault::{Handoff, Header, KIND_SEAL, MAX_MEMBERS, RootPublicFrame, message_salt, members_root, two_thirds_rule};
use dsig_solana_wire::finality::quorum as stake_quorum;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::checked;
use panzk_zkvm::sem_vm::SemTileCounts;
use panzk_zkvm::solana_slot::account_proof::AccountInfoSnapshot;
use panzk_zkvm::solana_slot::partial_zk::SYSTEM_PROGRAM_ID;
use panzk_zkvm::solana_squared::batch::{Availability, Place, publish};
use panzk_zkvm::solana_squared::agent::{self, Agent, AgentLeg, Brain, Episode, Letter, Mind, Move, Receipt, Shown, Way};
use panzk_zkvm::solana_squared::atomic::BookMove;
use panzk_zkvm::solana_squared::atomic::wire::Wire as _;
use panzk_zkvm::solana_squared::blind_seq::{Committee, Payload, Registration, SealedOrder};
use panzk_zkvm::solana_squared::certified::Weights;
use panzk_zkvm::agile_verifier::{Impl, Translation};
use panzk_zkvm::solana_squared::agile::{self, AgileLeg, Held as Cell, Statements};
use panzk_zkvm::solana_squared::bounty::{self, BountyLeg, Contract, KernelContract, KernelLeg, KernelMove, KernelPayout, KernelTerms, Obligation, Ratchets, obligations};
use panzk_zkvm::solana_squared::dark_ladder::vault_commitment;
#[cfg(test)]
use panzk_zkvm::solana_squared::economics::Usage;
use panzk_zkvm::solana_squared::economics::{Prices, sealed_fee, trace_bits};
use panzk_zkvm::solana_squared::evidence::{OpenDoor, agent_vk};
use panzk_zkvm::solana_squared::evidence::{Aside, Chain, Exit, Proof, StepChain, StepProof, VkDesc, World, ledger_accounts, message_accounts};
use panzk_zkvm::solana_squared::fission::{self, Ask, Pool, PoolKey, Rate, Terms};
use panzk_zkvm::solana_squared::fission_child;
use panzk_zkvm::solana_squared::fission_clmm::ClmmOrder;
#[cfg(test)]
use panzk_zkvm::solana_squared::fission_child::ProvedPool;
#[cfg(test)]
use panzk_zkvm::solana_squared::flow_admit::{AdmitStatement, FLOW_ADMIT_MAX_LOTS};
use panzk_zkvm::solana_squared::flow_curve::{
    AggregateExcessDemand, FlowBatchShare, FlowEpochKey, FlowOrderCiphertext,
};
#[cfg(test)]
use panzk_zkvm::solana_squared::flow_curve::reconstruct_excess_demand;
use panzk_zkvm::solana_squared::flow_keeper::{FlowClear, FlowLadder, KeeperFillCap, clearing_tick};
use panzk_zkvm::solana_squared::flow_settle::SelfTerms;
use panzk_zkvm::solana_squared::note_box::NoteBox;
use panzk_zkvm::solana_squared::reverse_order::{self, ReverseLeg};
use panzk_zkvm::solana_squared::operator::signed_by;
use panzk_zkvm::solana_squared::global_nullifiers::Bucket;
use panzk_zkvm::solana_squared::self_upgrade;
use panzk_zkvm::solana_squared::shielded_amm::{self as amm, Consolidation, FlowBatch, FlowPaid, FlowSelfSettle, FlowSpend, Hash, OpenedFlow, Opening, PayWordSettlement, Shielded, ShieldedKey, Spend, payword_binding};
use panzk_zkvm::solana_squared::shielded_note::{FlowOrderCrowd, consolidate_binding, exit_binding, flow_order_binding_of, flow_order_digest, flow_self_settle_binding, renew_binding};
use panzk_zkvm::solana_squared::slot_encrypt::{SealedPayload, SingleUseTicketEnvelope, TicketSlab};
use panzk_zkvm::solana_squared::step::child::Code;
use panzk_zkvm::solana_squared::step::claims::{Claim, EvItem, key_of, solana_run, stripped, vk_of};
use panzk_zkvm::solana_squared::step::l1::ROOMS;
use panzk_zkvm::solana_squared::step::l1_claims;
use panzk_zkvm::solana_squared::step::orders;
use panzk_zkvm::solana_squared::step::settle::header_of;
use panzk_zkvm::solana_squared::step::stuck::{StuckProof, no_accounts, taken};
use panzk_zkvm::solana_squared::autopoietic_venue::{AutopoieticLeg, AutopoieticMove};
use panzk_zkvm::solana_squared::step::closed::mosaic;
use panzk_zkvm::solana_squared::step::{Auth, Batch, settler, LIMIT, Ledger, Moves, ProvingTape, Root, Signature, StepError, StepLeg, Transaction, home_of, l1_asset, narrow, short, sig_ok, tx_of, wide};
use panzk_zkvm::solana_squared::vault::{self, FloorRegistry};
use panzk_zkvm::solana_squared::{Account, Deposit, Digest, NATIVE, net, solana_key};
use panzk_zkvm::vk_refine::CircuitDesc;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::again::{After, Script};
use crate::anchor::{UnifiedInputsChain, batch_seal};
use crate::config::{GenesisPoolConfig, L1ExecutionKind, NetworkManifest, decode_hex_exact};
use crate::doors::{self, Doors, DoorsEnv};
use crate::holder::TAKEN;
use crate::inputs::{admitted_flow, flow_crowd_allows, flow_crowd_allows_any};
#[cfg(test)]
use crate::inputs::sum_of;
use crate::names::{self, Names, is_names};
use oblivious_naming::forced::is_forced;
use panzk_zkvm::solana_squared::collection::Book as Studio;
use crate::markets::{self, MarketAct, Markets, MarketsEnv, NotePays};
use crate::forced_windows::{self, Pending, WindowOpening, WindowRoot};
use crate::quorum_seat::{NextKey, Quorum, Seated};
use panzk_zkvm::solana_squared::slot_encrypt::{L1WindowEpoch, L1WindowKeys, l1_window_key_hash};
use crate::seats::{Gift, Holder, MOST_ENDPOINT};
use crate::tickets::{self, Later, SlabKeys};
use crate::slots::slot_fees;
use crate::below;
use crate::child::{self, Brought, Kept};
use deployments::Deployments;
use crate::terms::Shares;
use crate::wire::HexBytes;
use crate::wire::{
    AcrossProof, AgentAct, AgentParty, BrainWire, BatchNotes, BinReader, BinWriter, MOST_AGENT, MOST_CIRCUIT, MOST_PAID, MOST_VERIFIER, MempoolAction, PaidNote, ShieldedRecordWire, decode_registration, SignedMessage, read_batch_zk, read_bounty_terms, read_claim_proof, read_contract, read_vk_desc,
    write_bounty_terms, write_contract, read_kernel_bounty_terms, read_kernel_contract, write_kernel_bounty_terms, write_kernel_contract,
};

/// Lamports per buy lot spent on a reserve-bearing Flow account.
pub use panzk_zkvm::solana_squared::flow_keeper::CLEARING_FEE;
/// Brains that a network keeps, but for those that every node has.
const MOST_BRAINS: usize = 64;
/// Why an order of the first pool by an Ed25519 key, or one of another venue, is refused where L1 checks proofs. The legs of their accounts are shown by proofs that neither L1's program nor the proof of a batch
/// reads, so a batch with one would never settle, nor any after it.
pub(crate) const UNSIGNED: &str = "sign the order with the one-time key of the account and leave signer_pubkey_hex empty";
const UNREAD: &str = "the batch proof cannot settle this action. Use provedPool or a taker venue marked l1_proof";
const NO_PROVED_POOL: &str = "this network settles by proofs and has no pool whose orders the proof of a batch takes in: its pool takes the orders of private notes alone, and there are no other markets";
/// Said of a private order on a custody vault: the proof of its batches leaves no claim, and its book has no lane that checks a spend of private notes.
const NOTES_UNSHOWN: &str = "this network settles by a proof that does not read private notes, so an order of one could never settle: nothing of it was taken";
const POST_IT: &str = "this network runs the messages of its vault's inbox, where Solana checks who signs: put it there (`solana-squared message call`, docs/guide/solana-programs.md)";
pub(crate) const CUSTODY_CLAIM: &str = "the custody prover has no closed witness for this claim";
/// A claim needs an accompanying proof.
pub const CLAIMLESS: &str = "no proof can discharge this action's claims";
/// The salts of the transactions the proposer makes itself.
const EXIT_SALT: u64 = u64::from_le_bytes(*b"ssq-exit");
const PROVED_SALT: u64 = u64::from_le_bytes(*b"ssq-prov");
const PAYWORD_SALT: u64 = u64::from_le_bytes(*b"ssq-payw");
const RENEW_SALT: u64 = u64::from_le_bytes(*b"ssq-renw");
const CONSOLIDATE_SALT: u64 = u64::from_le_bytes(*b"ssq-cons");
/// Of the payment of a flow curve's orders.
const FLOW_SALT: u64 = u64::from_le_bytes(*b"ssq-flow");
/// Of a keeperless flow self-settlement leg.
const SELF_SETTLE_SALT: u64 = u64::from_le_bytes(*b"ssq-self");

pub(crate) fn why<E: std::fmt::Debug>(e: E) -> String {
    format!("{e:?}")
}

pub fn unhex(what: &str, s: &str) -> Result<Vec<u8>, String> {
    hex::decode(s.trim()).map_err(|e| format!("{what}: {e}"))
}

/// The first 32 bytes of a step ledger's key: the L1 address that it is.
pub fn address_of(k: &Root) -> [u8; 32] {
    wide(k)[..32].try_into().expect("32 bytes")
}

// --- What does not change ---

mod pool_env;
pub use pool_env::{PoolEnv, ProvedPoolEnv};

/// What a node knows of the instance beside its state.
/// What a batch opens of sealed entries: the messages that they hold, in the queue's order, the pieces of others that are not there whole yet, and the entries that are done with.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Opened {
    pub messages: Vec<Vec<u8>>,
    pub pieces: BTreeMap<u64, Vec<u8>>,
    pub gone: BTreeSet<u64>,
}

pub struct Env {
    naming_authority: [u8; 32],
    directory_pins: names::v2::ManifestPins,
    /// The key of the directory's account, and what its changes are proved with.
    pub bound_names: names::bound::BoundDirectoryEnv,
    pub of: StepChain,
    pub inst: Root,
    /// The vault's address, its first committee, whose numbers every later one has, its members, and which batches each has. Who has the seats later is in the state ([`Seats`]).
    pub instance: [u8; 32],
    /// Checked outcomes from this vault's finalized inbox reader, until settlement.
    epoch_openings: BTreeMap<(u64, Hash), Option<Vec<u8>>>,
    /// The keys of the windows that entries of L1's queue are sealed to: the first epoch's, and those of the last epochs that this node knows ([`Self::knows_windows`]).
    first_windows: Option<L1WindowKeys>,
    pub(crate) windows: forced_windows::Epochs,
    /// What the entries hold that this node has opened with the windows' keys, by the digest of all that it follows from: a batch is made, voted on and signed with the same.
    unsealed: RefCell<BTreeMap<Hash, Option<Vec<u8>>>>,
    /// The slots that L1's queue lets an entry wait.
    lease: u64,
    pub(crate) custody: Option<crate::handover::custody::Custody>,
    pub roster: Handoff,
    pub members: Vec<[u8; 32]>,
    /// What each of them has at stake by the first entry, where they vote for that. Empty: a vote each.
    pub stakes: Vec<u64>,
    pub ticket_bits: u8,
    /// How many tickets that are used once a slab has ([`crate::tickets`]): zero where the network has none.
    pub slab_tickets: u32,
    pub shares: Shares,
    /// The committee of the vault, where a proof carries its word ([`crate::quorum_seat`]).
    pub seated: Option<Seated>,
    /// Whether the members vote for stake.
    pub(crate) stakers: bool,
    pub world: World,
    /// The Solana programs that run here, if any do.
    pub solana: Option<Chain>,
    /// The same with the programs deployed before this batch ([`Self::runs`]). A legacy L1 replay or refund knows only [`Self::solana`].
    pub(crate) solana_now: Option<Chain>,
    pub(crate) deployed: Deployments,
    pub pool: Option<PoolEnv>,
    /// The doors that take a credential.
    pub doors: Option<DoorsEnv>,
    /// The other venues, and the key of their house where this node has it.
    pub markets: Option<MarketsEnv>,
    /// Step asset id of the network’s bond mint.
    pub dregg_asset: u64,
    pub house: Option<SigningKey>,
    /// Require the remaining claims to be verifiable on L1 ([`Self::shows`]).
    pub claimless: bool,
    /// L1 checks proofs of the batches, and then what they leave as well ([`crate::l1_shown`]).
    pub proved: bool,
    /// This room proves the closed batch itself. A separate L1 claim check cannot discharge a claim in it.
    pub(crate) custody_room: bool,
    /// Whether the last proof takes in the runs of Solana programs ([`crate::core::executions`]).
    proves_runs: bool,
    pub(crate) execution_profile: crate::core::executions::Profile,
    /// Only a local vault already taking posted messages can prove them against ledger deployments.
    posted_deployments: bool,
    /// Whether L1 takes a batch that draws the ledger's fees ([`Self::draws`]): a proof's room has to have a draw slot (including custody vaults via `custody_room::ROOM`), and L1's own run knows no such item.
    drawable: bool,
    /// What a ledger inside this one, or inside one of those, is of; `None` where the vault takes no roots.
    below: Option<Code>,
    /// Bytes of a batch's key set of slot encryption. Zero: the committee has no such keys.
    pub key_set: u64,
    /// What a proof for this vault has room for, where L1 checks proofs. A batch with more would never settle, nor any after it.
    pub(crate) room: Option<SemTileCounts>,
    /// Bytes that L1's account of a batch's claims may have ([`crate::l1_shown::MOST_OF_CLAIMS`]): whoever settles has the rent of so many.
    pub(crate) most_claims: usize,
    /// Milliseconds of a slot of the ledger where Solana's take 400.
    slot_ms: u64,
    /// L1's slot at the ledger's slot 0, where the vault is beside a verifier.
    begins: u64,
    /// The vault pins the venue book, which checks the four public relations.
    pub(crate) venues: bool,
    /// Proof-key digests pinned by this vault (`m.execution.keys().concat()`), execution name, and room name.
    pub(crate) vault_keys: Vec<u8>,
    pub(crate) execution_digest: [u8; 32],
    pub(crate) l1_room: String,
    /// Signs the faucet's payments ([`Draft::item`]).
    pub faucet: Option<SigningKey>,
    /// What this node was given to pay orders of the flow curve by, each by its escrow note. They are the orders in the clear: nothing that leaves the node has one.
    pub(crate) flow_caps: flow_orders::Caps,
    /// What is noted of the checks of the batch that is being made.
    checks: RefCell<Checks>,
    /// What the node's proofs draw their randomness from: the operating system's, drawn when this was made. Nobody else has it, whichever keys the node has or has not.
    entropy: [u8; 32],
    /// Where the interface of treasuries' floors is, and where this node keeps the certificates it has checked.
    floors: PathBuf,
    admissions: PathBuf,
    /// Pinned `[contract, contract-improve]` shapes and canonical Ratchet statement loaded once in `Env::new`.
    pub proven_contract: Option<ProvenContractEnv>,
}

/// Why an order without what opens it is refused where a keeper pays it in the batch.
pub(crate) const ASKS_A_KEEPER: &str = "Solana follows every leg of this network's private account and reads no order that waits for its owner: an order here names what pays it (keeper_cap_hex)";
/// How an error begins that says that L1's account of claims has no room for a private action.
pub(crate) const LANE_FULL: &str = "the private lane is full";
/// Bytes that whoever chooses the orders of a sum leaves free, for the nullifiers of what the batch's envelopes turn out to hold.
const SPARE_CLAIMS: usize = 12 << 10;
/// How an error begins that says that a draft is full.
pub(crate) const NO_ROOM: &str = "the batch has no room left";

/// Whether `e` says that an action has no room in this batch and would have in the next: [`NO_ROOM`], and each count that a batch has at most, or an account that moves in it already
/// ("send it for the next").
fn wants_the_next(e: &str) -> bool {
    e.starts_with(NO_ROOM) || e.contains("send it for the next")
}

/// What the checks of a batch came to: of proofs, and of the room that they leave. The rest of a batch is a function of these, its script and the state before it.
#[derive(Default)]
enum Checks {
    #[default]
    Made,
    /// Each is written down, in order.
    Noted(Vec<bool>),
    /// They were made elsewhere, and what they came to is here.
    Told(VecDeque<bool>),
}

/// The files of the statements that a node checks certificates against: those of floors, of verifiers and of contracts.
pub(crate) const STATEMENTS: [&str; 8] = [
    "zklean_vaultfloor.zlface", "zklean_vaultfloor.zlnames", "zklean_agile.zlface", "zklean_agile_migrates.zlface", "zklean_agile_pareto.zlface", "zklean_agile.zlnames", "zklean_ratchet.zlface",
    "zklean_ratchet.zlnames",
];

/// Where they are: beside the rooms where the environment names those and they are there ([`crate::deploy::write_artifacts`]), and otherwise in the checkout this program was built in.
pub(crate) fn statements_dir() -> PathBuf {
    let has = |d: &Path| d.join(STATEMENTS[0]).exists();
    std::env::var_os(crate::core::ROOMS_DIR)
        .and_then(|d| PathBuf::from(d).parent().map(Path::to_path_buf))
        .filter(|d| has(d))
        .or_else(|| std::env::current_exe().ok().and_then(|p| p.parent().map(Path::to_path_buf)).filter(|d| has(d)))
        .unwrap_or_else(|| concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm/artifacts").into())
}

impl Env {
    pub fn record_window(&mut self, index: u64, entry: &Entry, outcome: Option<Vec<u8>>) -> Result<(), String> {
        let digest = entry.epoch_digest().ok_or("uncommitted window payload")?;
        self.epoch_openings.insert((index, digest), outcome);
        Ok(())
    }

    /// L1's slot at the ledger's slot `slot`. Where the vault is beside a verifier the manifest names the slot that the ledger's clock begins in.
    pub(crate) fn l1_slot(&self, slot: u64) -> u64 {
        self.begins.saturating_add(slot.saturating_mul(self.slot_ms / 400))
    }

    /// The slots that L1's queue lets an entry wait.
    pub(crate) fn lease(&self) -> u64 {
        self.lease
    }

    /// Have the keys of the windows whose entries batch `seq` takes in or opens, by the seats of the state before it.
    pub(crate) fn knows_windows(&mut self, seats: &Seats, seq: u64) {
        let Some(s) = &self.seated else { return };
        // The next epoch's stand before the batch that closes this one. Two blocks of which none is locked may say two things of them.
        let known: BTreeSet<u64> = seats.windows_over.keys().copied().chain([s.shares.epoch_of(seq), s.shares.epoch_of(seq + 1)]).collect();
        self.windows.retain(|e, _| known.contains(e));
        for e in known {
            let keys = seats.window_keys(self, e);
            if self.windows.get(&e).is_none_or(|had| had.as_ref().map(|h| h.keys()) != keys.as_ref()) {
                self.windows.insert(e, keys.and_then(|k| L1WindowEpoch::new(k).ok()).map(Arc::new));
            }
        }
    }

    /// The sealed entries that `p` takes in, by their numbers, each as the state has it until it is opened; `None` for one that is void whatever anybody gives. `taken`: L1's slot of the batch.
    pub(crate) fn sealed_of(&self, p: &PublicPart, taken: u64) -> Result<Vec<(u64, Option<Pending>)>, String> {
        let entries: Vec<_> = (p.inbox..).zip(p.entries()?).filter(|e| e.1.is_sealed()).collect();
        if entries.len() != p.sealed_slots.len() {
            return Err("a batch that does not say of each sealed entry when it was posted".into());
        }
        let known = self.seated.is_some();
        Ok(entries.iter().zip(&p.sealed_slots).map(|((n, e), slot)| (*n, forced_windows::window_of(&self.windows, *slot, &e.brings).filter(|_| known).map(|at| Pending::of(at, e, taken)))).collect())
    }

    /// What `payload`, the bytes of the sealed entry `of`, holds by the keys `by` of its window.
    pub(crate) fn unseal(&self, of: &Pending, payload: &[u8], by: &tickets::Opening) -> Result<Option<Vec<u8>>, String> {
        let keys = self.windows.get(&of.at.0).and_then(|k| k.as_ref()).ok_or("nobody has the keys of an entry's epoch")?;
        let mut h = blake3::Hasher::new();
        h.update(&keys.key_hash()).update(&of.at.1.to_le_bytes()).update(&of.amount.to_le_bytes()).update(&of.back).update(&of.to).update(&of.payload).update(blake3::hash(payload).as_bytes()).update(&by.to_bytes());
        let id = h.finalize().into();
        if let Some(was) = self.unsealed.borrow().get(&id) {
            return Ok(was.clone());
        }
        let holds = of.open(keys, &self.instance, payload, &by.columns, &by.releases)?;
        let mut all = self.unsealed.borrow_mut();
        // A hundred batches' worth, or a few megabytes.
        if all.len() >= 1_024 {
            all.clear();
        }
        all.insert(id, holds.clone());
        Ok(holds)
    }

    /// What a batch with `windows` opens of the entries `pending`. Everybody who has the state before the batch finds the same.
    pub(crate) fn opened_by(&self, pending: &BTreeMap<u64, Pending>, windows: &[WindowOpening]) -> Result<Opened, String> {
        let mut out = Opened::default();
        if !windows.is_sorted_by(|a, b| (a.epoch, a.window) < (b.epoch, b.window)) {
            return Err("windows out of their order, or one twice".into());
        }
        let mut messages = BTreeMap::new();
        for w in windows {
            let by = tickets::Opening::from_bytes(w.by_hex.strict().ok_or("the keys of a window in another spelling")?).ok_or("not the keys of a window")?;
            if w.entries.is_empty() || !w.entries.is_sorted_by(|a, b| a.0 < b.0) {
                return Err("a window that a batch opens nothing of, or entries out of their order".into());
            }
            let at = (w.epoch, w.window);
            let mut pieces: BTreeMap<u64, Vec<u8>> = pending.iter().filter(|p| p.1.at == at).filter_map(|(n, p)| Some((*n, p.piece.clone()?))).collect();
            for (n, payload) in &w.entries {
                let of = pending.get(n).filter(|p| p.at == at && p.piece.is_none()).ok_or_else(|| format!("entry {n} is none of window {} that waits to be opened", w.window))?;
                let holds = self.unseal(of, payload.strict().ok_or("an entry in another spelling")?, &by).map_err(|e| format!("entry {n}: {e}"))?;
                match holds.and_then(forced_windows::read) {
                    Some(forced_windows::Holds::Piece(p)) => {
                        out.pieces.insert(*n, p.clone());
                        pieces.insert(*n, p);
                    }
                    held => {
                        out.gone.insert(*n);
                        if let Some(forced_windows::Holds::Message(m)) = held {
                            messages.insert(*n, m);
                        }
                    }
                }
            }
            for (n, (of, whole)) in forced_windows::messages(pieces.iter().map(|(n, p)| (*n, &p[..]))) {
                out.gone.extend(of);
                messages.insert(n, whole);
            }
        }
        out.pieces.retain(|n, _| !out.gone.contains(n));
        out.messages = messages.into_values().map(forced_windows::text_of).collect();
        Ok(out)
    }

    /// Only the finalized consumed prefix can be discarded. Its certified
    /// scripts carry outcomes, so catch-up requires no retired key.
    pub fn forget_settled_openings(&mut self, consumed_seq: u64) {
        self.epoch_openings.retain(|(index, _), _| *index >= consumed_seq);
    }

    /// Local transition tests can check native evidence without submitting a batch.
    /// This environment is never loaded by a node or attached to a vault.
    #[cfg(test)]
    pub(crate) fn local_steps(m: &NetworkManifest, dir: &Path) -> Self {
        let mut env = Self::new(m, None, dir).unwrap();
        assert!(env.claimless && env.proved);
        env.claimless = false;
        env.proved = false;
        env.venues = false;
        env.room = None;
        (env.world.agents.shape, env.world.agents.brain_shape) = (None, None);
        env
    }

    pub fn new(m: &NetworkManifest, floors: Option<&Path>, dir: &Path) -> Result<Self, String> {
        let of = m.step_chain()?;
        let proves_runs = crate::core::executions::posted(m);
        let posted_deployments = proves_runs && crate::l1::is_local(&m.l1_rpc_url);
        let mut world = World::default();
        world.add_step(of);
        world.posted_refunds = posted_deployments.then(|| of.instance());
        world.wallet_authority = Some(custody::verify);
        let solana = m.solana_chain()?;
        world.chains.extend(solana.iter().map(|c| (c.digest(), c.clone())));
        let pool = PoolEnv::of(m)?;
        let markets = m.genesis_markets.as_ref().map(|c| MarketsEnv::of(c).map(|e| MarketsEnv { inst: of.instance(), ..e })).transpose()?;
        if let Some((e,p)) = markets.as_ref().zip(pool.as_ref())
            && let Some((address,vk)) = e.shared
            && e.asset == p.shielded.asset && p.shielded.on_l1() && !m.execution.custody_room()
        {
            world.shared_clob = Some((address,vk,p.notes,e.asset));
        }
        world.market = pool.as_ref().and_then(|p| p.proved).map(|p| p.shape);
        world.venue_shapes = m.genesis_markets.as_ref().and_then(|m| m.proof_shapes);
        if let Some(shapes) = world.venue_shapes {
            if world.market.is_none_or(|cpmm| shapes.contains(&cpmm)) || shapes != crate::core::proved_venue_shapes()? {
                return Err("unrecognized concentrated pool or order book proof keys".into());
            }
        }
        if let Some(config) = m.genesis_markets.as_ref() {
            if let Some(pin) = config.root_clearing_hex.as_ref() {
                let shape = key_of(&decode_hex_exact("root clearing proof", pin)?);
                if world.venue_shapes.is_none() || config.goods.len() != 3 || shape != crate::core::clearing_descriptor()?.digest() {
                    return Err("unrecognized root clearing proof key".into());
                }
                world.root_clearing = Some(shape);
            }
            if let Some(pool_hex) = &config.residual_pool_hex {
                let registered = key_of(&decode_hex_exact("residual pool", pool_hex)?);
                if config.bearer_shapes_hex.is_none() || pool.as_ref().is_none_or(|p| p.pool != registered || p.shielded.asset != config.asset) {
                    return Err("the LP residual must name this network's notes pool and asset".into());
                }
            }
            if let Some(pins) = &config.bearer_shapes_hex {
                if world.venue_shapes.is_none() || pins != &markets::bearer::pins()? {
                    return Err("unrecognized bearer proof keys".into());
                }
            }
            if let Some(pin) = &config.dealer_shape_hex {
                let shape = key_of(&decode_hex_exact("dealer proof", pin)?);
                if world.venue_shapes.is_none() || shape != crate::core::dealer_descriptor()?.digest() {
                    return Err("unrecognized scoring dealer proof key".into());
                }
            }
            if let Some(pin) = config.ladder_shape_hex.as_ref() {
                let shape = key_of(&decode_hex_exact("dark ladder proof", pin)?);
                if world.venue_shapes.is_none() || shape != crate::core::ladder_descriptor()?.digest() {
                    return Err("unrecognized dark ladder proof key".into());
                }
            }
        }
        m.takes_agents()?;
        (world.agents.shape, world.agents.brain_shape) = (m.agent_shape()?, m.agent_brain_shape()?);
        if world.market.is_some() && !m.execution.program_calls() {
            return Err("a pool whose orders the proof of a batch takes in, on a network whose vault takes no such proof".into());
        }
        let has = |p: &Path| p.join(STATEMENTS[0]).is_file();
        let floors = floors.filter(|p| has(p)).map(Path::to_path_buf).or_else(|| std::env::var_os("SSQ_FLOOR_DIR").map(PathBuf::from));
        Ok(Env {
            naming_authority: m.authority_pubkey()?,
            directory_pins: names::v2::ManifestPins::from_manifest(m)?,
            bound_names: names::bound::BoundDirectoryEnv::load(m, of.instance())?,
            inst: of.instance(),
            of,
            instance: m.vault_address()?,
            epoch_openings: BTreeMap::new(),
            first_windows: m.first_windows()?,
            windows: BTreeMap::new(),
            unsealed: RefCell::default(),
            lease: m.lease_slots,
            custody: None,
            roster: m.handoff()?,
            members: m.member_pubkeys()?,
            stakes: m.stakes(),
            ticket_bits: m.ticket_bits,
            slab_tickets: m.ticket_slab.as_ref().map_or(0, |s| s.tickets),
            shares: m.shares(),
            seated: Seated::of(m)?,
            stakers: m.producers.is_some(),
            world,
            solana_now: None,
            deployed: Deployments::default(),
            solana,
            doors: match &m.genesis_credentials {
                Some(c) => {
                    let doors_env = DoorsEnv::of(c, &of.instance())?;
                    let b = &doors_env.bound;
                    if !m.genesis_ledger()?.get(&b.issuer_acct).and_then(Account::as_vk).is_some_and(|v| v.vk == wide(&b.issuer_first_vk) && v.commitment == wide(&doors::ISSUER_FRESH)) {
                        return Err("genesis ledger issuer account does not match the pinned signature key".into());
                    }
                    Some(doors_env)
                }
                None => None,
            },
            pool,
            dregg_asset: panzk_zkvm::solana_squared::step::asset_of(&short(&solana_key(&m.dregg_mint()?))),
            markets,
            house: None,
            claimless: true,
            proved: true,
            custody_room: m.execution.custody_room(),
            proves_runs,
            execution_profile: crate::core::executions::Profile::local(m)?,
            posted_deployments,
            most_claims: crate::l1_shown::MOST_OF_CLAIMS,
            slot_ms: m.slot_len.saturating_mul(400),
            begins: m.l1_begins,
            // Custody vaults always register `custody_room::ROOM` as their primary circuit (`core::custody::choose`, pinned by `last_proof.name` at genesis) and draw through its `draws: 1` slot; step-room vaults draw through `ROOMS`.
            drawable: match &m.execution {
                L1ExecutionKind::L1ZkProof { room, .. } => {
                    // Mosaic uses the open step room, including its draw slot.
                    let name = crate::l1::room_name(room);
                    let step = if name == mosaic::ROOM { "open" } else { name };
                    let step_draws = ROOMS.iter().any(|(r, rm)| *r == step && rm.draws > 0);
                    let custody_draws = panzk_zkvm::solana_squared::step::closed::custody_room::ROOM.actions.draws > 0;
                    if m.execution.custody_span() {
                        ROOMS.iter().any(|(r, rm)| *r == crate::core::SPAN_ROOM && rm.draws > 0)
                    } else if m.execution.custody_room() {
                        custody_draws
                    } else if m.proof_programs().is_some() {
                        custody_draws && step_draws
                    } else {
                        step_draws
                    }
                }
            },
            below: m.execution.tree()?.map(|tree| Code { tree }),
            key_set: 0,
            venues: matches!(&m.execution, L1ExecutionKind::L1ZkProof { room, .. } if crate::l1::room_name(room) == mosaic::ROOM),
            vault_keys: m.execution.keys()?.concat(),
            execution_digest: crate::l1::execution_name(m)?,
            l1_room: {
                let L1ExecutionKind::L1ZkProof { room, .. } = &m.execution;
                crate::l1::room_name(room).to_owned()
            },
            room: match &m.execution {
                // Every batch of a span is proved by prove_child. Only the recursive open room
                // includes the credit and account writes of a posted call. Keep the standalone key unchanged.
                _ if m.execution.custody_span() => {
                    let room = panzk_zkvm::solana_squared::step::fold::room(crate::core::SPAN_ROOM).ok_or("missing recursive room")?;
                    Some(room.counts().map_err(why)?)
                }
                L1ExecutionKind::L1ZkProof { room, .. } if crate::l1::room_name(room) == mosaic::ROOM => Some(mosaic::step_room().map_err(why)?),
                L1ExecutionKind::L1ZkProof { room, .. } => Some(crate::core::room(crate::l1::room_name(room))?),
            },
            faucet: None,
            flow_caps: flow_orders::Caps::default(),
            checks: RefCell::default(),
            entropy: panzk_zkvm::fresh_zk_seed(b"solana-squared/node-entropy/v1", [0; 32]).map_err(|e| format!("the system's randomness: {e}"))?,
            proven_contract: match (&m.contract_shapes_hex, &m.contract_ratchet_hex) {
                (Some(sh), Some(st)) => {
                    let expected = ProvenContractEnv {
                        shapes: ProvenContractEnv::decode_shapes(sh)?,
                        statement: ProvenContractEnv::decode_statement(st)?,
                    };
                    let floor_dir = floors.as_ref().cloned().unwrap_or_else(statements_dir);
                    let local = ProvenContractEnv::load(&floor_dir)?;
                    if local != expected {
                        return Err("installed contract verifiers or ratchet environment do not match network manifest".into());
                    }
                    Some(expected)
                }
                (None, None) => None,
                _ => return Err("network manifest must set both contract_shapes_hex and contract_ratchet_hex or neither".into()),
            },
            floors: floors.unwrap_or_else(statements_dir),
            admissions: dir.join("admissions"),
        })
    }

    pub fn profile(&self) -> BinZkProfile {
        self.of.profile
    }

    /// Whether orders of the flow curve are paid in their batch, by whoever has what opens them: where Solana follows every leg of the account itself
    /// (`ShieldedKey::on_l1`), and reads no order that waits. Everywhere else a batch records what it cleared at beside each order's escrow, its owner settles it, and nobody is sent what opens an order.
    pub fn keeps_caps(&self) -> bool {
        self.pool.as_ref().is_some_and(|p| p.shielded.on_l1())
    }

    /// Take what opens an order out of `a`, where nobody needs it.
    pub(crate) fn drop_cap(&self, a: &mut MempoolAction) {
        if let MempoolAction::FlowCurveOrder { keeper_cap_hex, .. } = a
            && !self.keeps_caps()
        {
            *keeper_cap_hex = None;
        }
    }

    /// Parse and validate a `FlowCurveOrder`'s `KeeperFillCap` without mutating `self.flow_caps`. Where nobody needs one it is not read.
    fn read_cap(&self, a: &MempoolAction, slot: u64) -> Result<Option<(Hash, KeeperFillCap, u64)>, String> {
        let MempoolAction::FlowCurveOrder { keeper_cap_hex: Some(cap), until, .. } = a else { return Ok(None) };
        if !self.keeps_caps() {
            return Ok(None);
        }
        if *until < slot {
            return Err("an offer past its last slot".into());
        }
        let cap = KeeperFillCap::from_bytes(&unhex("keeper_cap_hex", cap)?).map_err(|e| format!("a keeper's capability: {e:?}"))?;
        let p = self.pool.as_ref().ok_or("no shielded account")?;
        let cm = intent_of(a).ok_or("not a spend")?;
        validate_flow_cap(p, &amm::flow_venue(&p.shielded), &cm, &cap)?;
        Ok(Some((cm, cap, *until)))
    }

    /// Take what pays an order of the flow curve out of `a`, and keep it if it is that order's. It reads the order, so no batch has it.
    pub(crate) fn keep_cap(&mut self, a: &mut MempoolAction, slot: u64) -> Result<(), String> {
        let res = self.read_cap(a, slot);
        if let MempoolAction::FlowCurveOrder { keeper_cap_hex, .. } = a {
            *keeper_cap_hex = None;
        }
        if let Some((cm, cap, until)) = res? {
            self.flow_caps.keep(slot, cm, cap, until);
        }
        Ok(())
    }

    /// What a ledger inside this one, or inside one of those, is of: the key of its account is of this.
    pub fn code_below(&self) -> Result<&Code, String> {
        self.below.as_ref().ok_or_else(|| "ledgers inside a network settle in the proof by which L1 settles many batches, and this network's vault takes none".into())
    }

    /// Have the keys of the proofs of what ledgers inside this one did.
    fn know_tree(&mut self) -> Result<(), String> {
        let code = self.code_below()?;
        if self.world.tree.is_none() {
            let keys = crate::core::tree_keys()?;
            if keys.digest() != code.tree {
                return Err("this program makes other proofs of what ledgers inside did than the network's".into());
            }
            self.world.tree = Some(keys);
        }
        Ok(())
    }

    /// Whether an order `a` leaves legs that somebody can show whoever settles this network's batches. It is asked of an order that everybody sees and of one that an envelope held.
    fn trades_here(&self, a: &MempoolAction) -> Result<(), String> {
        match a {
            MempoolAction::FissionOrder { .. } | MempoolAction::Market { .. } if self.closes_nothing() => Err(CUSTODY_CLAIM.into()),
            // It is cleared inside the batch ([`Draft::pay_flow`]), where nothing asks [`Self::shows`] any more, so it is refused before it is taken.
            MempoolAction::FlowCurveOrder { .. } if self.claimless && self.pool.as_ref().is_some_and(|p| !p.shielded.on_l1()) => Err(NOTES_UNSHOWN.into()),
            MempoolAction::FissionOrder { .. } | MempoolAction::Market { .. } if self.claimless && !self.proved => Err(CLAIMLESS.into()),
            MempoolAction::FissionOrder { .. } if self.pool.as_ref().is_none_or(|p| p.proved.is_none()) => Err(NO_PROVED_POOL.into()),
            MempoolAction::Market { .. } if self.proved && self.pool.as_ref().is_none_or(|p| p.proved.is_none()) => Err(NO_PROVED_POOL.into()),
            MempoolAction::Market { act: MarketAct::Order { venue, signer_pubkey_hex, .. } }
                if self.markets.as_ref().and_then(|e| e.proved_market(venue)).is_some() => {
                if !signer_pubkey_hex.is_empty() { return Err(UNSIGNED.into()); }
                Ok(())
            }
            MempoolAction::Market { act } if self.markets.as_ref().is_some_and(|e| e.shared_act(act)) => {
                match act {
                    MarketAct::Quote { signer_pubkey_hex, once:Some(_), .. } | MarketAct::Order { signer_pubkey_hex, limit:Some(_), once:Some(_), .. }
                        if signer_pubkey_hex.is_empty() => Ok(()),
                    _ => Err("sign an exact shared fill with the account nonce and price".into()),
                }
            }
            MempoolAction::Market { act } if self.markets.as_ref().is_some_and(|e| e.personal(act)) => {
                match act {
                    MarketAct::Quote { signer_pubkey_hex, .. } | MarketAct::Order { signer_pubkey_hex, limit: Some(_), .. }
                        if signer_pubkey_hex.is_empty() => Ok(()),
                    _ => Err("a one-time signature and explicit price for a personal listing".into()),
                }
            }
            MempoolAction::Market { act: MarketAct::Quote { .. } } => Err("the batch proof covers takers only. Maker quotes cannot settle here".into()),
            MempoolAction::Market { act: MarketAct::Margin { .. } } => markets::margin::profile(self).map(drop),
            MempoolAction::Market { act: MarketAct::OpenPartition { .. } | MarketAct::VenueOrder { .. } | MarketAct::PublishFeed { .. } | MarketAct::ResolveFeed { .. } }
                if self.proved && self.venues && self.markets.as_ref().is_some_and(|e| e.bearer_shapes.is_some()) => Ok(()),
            MempoolAction::Market { act: MarketAct::DealerFill { signer_pubkey_hex, .. } }
                if self.proved && self.venues && signer_pubkey_hex.is_empty() && self.markets.as_ref().is_some_and(|e| e.dealer_shape.is_some()) => Ok(()),
            MempoolAction::Market { act: MarketAct::RootBookSettle { .. } }
                if self.proved && self.world.root_clearing.is_some() => Ok(()),
            MempoolAction::Market { act: MarketAct::DarkLadderSweep { signer_pubkey_hex, .. } }
                if self.markets.as_ref().is_some_and(|e| e.ladder_shape.is_some()) => {
                if !signer_pubkey_hex.is_empty() { return Err(UNSIGNED.into()); }
                Ok(())
            }
            MempoolAction::Market { act: MarketAct::Claims { of } } if self.proved
                && matches!(of, crate::claims::Act::Open { .. } | crate::claims::Act::Follow { .. } | crate::claims::Act::Show { .. }) => {
                // Work::claims also checks the exact registered program, market request and heads.
                self.code_below().map(|_| ())
            }
            MempoolAction::Market { act: MarketAct::Order { .. } | MarketAct::DarkLadderSweep { .. } } => Err(UNREAD.into()),
            MempoolAction::Market { .. } if self.proved => Err(UNREAD.into()),
            MempoolAction::FissionOrder { signer_pubkey_hex, .. } if !signer_pubkey_hex.trim().is_empty() => Err(UNSIGNED.into()),
            _ => Ok(()),
        }
    }

    /// Whether anybody deploys a Solana program here: wherever the ledger's name has the configuration that programs run by.
    pub fn takes_programs(&self) -> bool {
        self.solana.is_some()
    }

    /// Whether a batch here takes the runs of Solana programs that somebody signed. Its proof has to show each, and no prover makes that proof yet.
    pub fn takes_calls(&self) -> bool {
        self.solana.is_some() && !self.proved
    }

    /// Whether the vault's proof is of the step book's run alone, so that no batch may leave a claim. That of a custody span is over the closings of its batches.
    pub(crate) fn closes_nothing(&self) -> bool {
        self.custody_room && self.below.is_none()
    }

    /// Whether `claim` is of a message that Solana's queue brought, which the prover runs again.
    pub(crate) fn is_posted(&self, claim: &Claim) -> bool {
        self.proves_runs && matches!(claim, Claim::Evidence { items, .. } if items.first() == Some(&EvItem::Posted))
    }

    /// Whether the proof of this custody vault leaves none of `claims`: Solana is shown none. `proofs` has what shows each, `None` where only the maker of the batch has
    /// that yet. An account of private notes is never such a one. A refund has its own execution proof. The sequencer retries shorter
    /// inbox prefixes when another execution would share this batch.
    fn custody_claims(&self, claims: &[Claim], proofs: &[Option<&Proof>]) -> Result<(), String> {
        if !self.custody_room {
            return Ok(());
        }
        if self.execution_profile.paired() && claims.len() > 1 {
            return Err("the paired rehearsal needs a separate batch for each execution".into());
        }
        if self.proves_runs && self.world.posted_refunds == Some(self.inst)
            && matches!(claims, [Claim::Stuck { kind: CALL, lamports: 1.., .. }])
        {
            return Ok(());
        }
        let notes = self.pool.as_ref().map(|p| p.notes);
        let closed = |(i, c): (usize, &Claim)| {
            self.is_posted(c) || self.below.is_some() && match proofs.get(i).copied().flatten() {
                Some(p) => crate::core::is_taken_in(p),
                None => matches!(c, Claim::Leg { key, .. } if Some(*key) != notes),
            }
        };
        if claims.iter().enumerate().all(closed) { Ok(()) } else { Err(CUSTODY_CLAIM.into()) }
    }

    /// Whether the ledger runs the messages of Solana's queue, each with a proof.
    pub(crate) fn proves_runs(&self) -> bool {
        self.proves_runs
    }

    /// Whether all claims of this ledger's batches are inside its last proof, which leaves L1 none to be shown.
    pub(crate) fn proves_claims(&self) -> bool {
        self.custody_room && !self.closes_nothing()
    }

    /// Whether L1 can be shown the claims `claims`, where it takes nobody's word for them.
    fn shows(&self, claims: &[Claim], proofs: &[Proof]) -> Result<(), String> {
        if !self.claimless || claims.is_empty() {
            return Ok(());
        }
        if !self.proved {
            return Err(CLAIMLESS.into());
        }
        self.custody_claims(claims, &proofs.iter().map(Some).collect::<Vec<_>>())?;
        let shown = crate::l1_shown::Shown::and_over(self, claims, proofs).map_err(|e| format!("L1 cannot be shown it: {e}"))?;
        if shown.is_none_or(|s| s.1 == 0) {
            return Ok(());
        }
        let slot = claims.iter().find_map(|c| if let Claim::Leg { slot, .. } = c { Some(*slot) } else { None });
        Err(self.lane_is_full(slot.unwrap_or(0)))
    }

    /// What an owner is told whose private action L1's account of claims has no room for at `_slot`.
    fn lane_is_full(&self, _slot: u64) -> String {
        format!(
            "{LANE_FULL}: this private leg exceeds Solana's {} KiB claims account budget ({} KiB kept for exits). Your note is not spent, and nothing of yours is locked",
            self.most_claims >> 10,
            crate::l1_shown::KEPT_FOR_EXITS >> 10,
        )
    }

    /// How many orders of a flow curve one leg of `notes` can clear at `slot`, for L1 to be shown it in the account whose rent every settler has. Any number where L1 is shown no leg.
    pub(crate) fn orders_that_fit(&self, notes: &Shielded, slot: u64) -> Result<usize, String> {
        self.orders_beside(notes, slot, 0)
    }

    /// How many a sum may be opened of, that is asked for at `slot` and clears in a later one or never.
    pub(crate) fn orders_to_open(&self, notes: &Shielded, slot: u64) -> Result<usize, String> {
        self.orders_beside(notes, slot, SPARE_CLAIMS)
    }

    fn orders_beside(&self, notes: &Shielded, slot: u64, spare: usize) -> Result<usize, String> {
        if !self.keeps_caps() {
            return Ok(usize::MAX);
        }
        let (none, each) = notes.l1_clearing_bytes(slot)?;
        let room = self.most_claims.saturating_sub(crate::l1_shown::KEPT_FOR_EXITS + spare + none);
        Ok((room / each).min(dsig_solana_wire::claim_run::shielded::MAX_FLOW_ORDERS))
    }

    /// Whether `r` is the own of who has that seat in the epoch it names, by `seats`.
    pub fn registers(&self, seats: &Seats, r: &Registration) -> bool {
        let epoch = r.schedule.epoch;
        let (stakes, _) = seats.stakes_of(self, epoch);
        Committee::without_keys_staked(seats.roster(self, epoch), &seats.members(self, epoch), &stakes, self.ticket_bits)
            .is_ok_and(|mut c| c.register(r.schedule.member, r, true).is_ok())
    }

    /// Verify and open the batch's admitted flow sum (`OpenedFlow`) from `public` when either
    /// `flow_clearing_hex` (zero-depth-leak clamped clearing) or `flow_shares_hex` (legacy 256-tick) is present.
    /// Enforces strict bi-directional mode isolation: legacy networks refuse `flow_clearing_hex`,
    /// zero-leak networks refuse `flow_shares_hex`, and batches carrying both are always refused.
    pub(crate) fn opened_flow(&self, public: &PublicPart) -> Option<Arc<OpenedFlow>> {
        let p = self.pool.as_ref()?;
        let scope = panzk_zkvm::solana_squared::shielded_note::scope(&self.inst, &p.notes);
        if !public.flow_shares_hex.is_empty() && public.flow_clearing_hex.is_some() {
            return None;
        }
        if let Some(cert_hex) = &public.flow_clearing_hex {
            if !p.zero_leak_clearing {
                return None;
            }
            let cert = panzk_zkvm::solana_squared::flow_zero_leak::ZeroLeakClearingCert::from_bytes(cert_hex.strict()?)?;
            let seq = cert.log_seq;
            let reserve = !p.shielded.on_l1();
            return admitted_flow(self, public).ok()??.open_zero_leak(scope, seq, cert, reserve).ok().map(Arc::new);
        }
        if public.flow_shares_hex.is_empty() || p.zero_leak_clearing {
            return None;
        }
        let shares = public
            .flow_shares_hex
            .iter()
            .map(|h| FlowBatchShare::from_bytes(h.strict()?).ok())
            .collect::<Option<Vec<_>>>()?;
        let seq = shares.first()?.log_seq;
        admitted_flow(self, public).ok()??.open(scope, seq, &shares).ok().map(Arc::new)
    }

    /// Do `f` with the tables of stakes and the verified flow sum opening that `public` has, and no others.
    pub fn with_tables<R>(&mut self, public: &PublicPart, f: impl FnOnce(&mut Env) -> R) -> R {
        let own = std::mem::replace(&mut self.world.tables, public.tables().ok().filter(|_| self.stakers).unwrap_or_default());
        let next_flow = self.opened_flow(public);
        let flow = std::mem::replace(&mut self.world.flow, next_flow);
        let r = f(self);
        self.world.flow = flow;
        self.world.tables = own;
        r
    }

    /// Whether something in a batch passes the check `f`. Whoever makes the batch again from what was noted takes the answer from there: a quorum has signed what came of it.
    pub(crate) fn checked(&self, f: impl FnOnce() -> Result<(), String>) -> Result<(), String> {
        if let Checks::Told(l) = &mut *self.checks.borrow_mut() {
            return if l.pop_front() == Some(true) { Ok(()) } else { Err("it was refused when the batch was made".into()) };
        }
        let r = f();
        if let Checks::Noted(l) = &mut *self.checks.borrow_mut() {
            l.push(r.is_ok());
        }
        r
    }

    /// Do `f` with nothing noted or told.
    fn unnoted<R>(&mut self, f: impl FnOnce(&mut Env) -> R) -> R {
        let was = std::mem::take(self.checks.get_mut());
        let r = f(self);
        *self.checks.get_mut() = was;
        r
    }

    /// Whether what was just tried may be taken. Into a draft nothing is taken while a proof waits for its check. A batch that is noted goes on, so that one pass comes to all of its proofs, and
    /// [`assemble`] says what is left to whoever asked for it.
    fn takes(&self) -> Result<(), String> {
        if matches!(*self.checks.borrow(), Checks::Noted(_)) { Ok(()) } else { checked::none_waits() }
    }

    pub(crate) fn is_told(&self) -> bool {
        matches!(*self.checks.borrow(), Checks::Told(_))
    }

    /// The tables of this node's that `items` write in the book, for the public part.
    pub fn tables_in(&self, items: &[PublicItem]) -> Vec<(u64, HexBytes)> {
        let legs = items.iter().flat_map(|i| if let MempoolAction::AcrossInstances { legs, .. } = &i.action { &legs[..] } else { &[] });
        let epochs: BTreeSet<u64> = legs
            .filter_map(|l| match l.proof().ok()? {
                Proof::Book(b) => if let BookMove::Table { epoch, .. } = b.action { Some(epoch) } else { None },
                _ => None,
            })
            .collect();
        epochs.into_iter().filter_map(|e| Some((e, self.world.tables.get(&e)?.to_bytes().into()))).collect()
    }

    /// The extra blocks are unreferenced advice. Each adds four arena words.
    pub(crate) fn has_room(&self, batch: &mut Batch, beside: usize) -> Result<(), String> {
        self.custody_claims(batch.claims(), &[])?;
        self.measure(batch, beside, plan::Stage::Raw).map(drop).map_err(plan::Refusal::message)
    }

    /// Randomness for one use, which `parts` name. It is the same when it is asked for again: a step that waits for the check of a proof is done once more, and has to make that proof.
    pub fn seed(&self, what: &[u8], parts: &[&[u8]]) -> [u8; 32] {
        let d = digest50_framed(b"solana-squared.node-seed/v1", &[&[&self.entropy[..], what][..], parts].concat());
        d[..32].try_into().expect("32 bytes")
    }

    /// Know what the proofs `of` claims name: a ledger inside this one, and the floors of treasuries.
    pub fn prepare<'a>(&mut self, claims: impl IntoIterator<Item = (&'a Claim, &'a Proof)>) -> Result<(), String> {
        for (c, p) in claims {
            match (c, p) {
                (Claim::Leg { key, .. }, Proof::Step(_)) => self.know_child(key),
                (Claim::Leg { .. }, Proof::Child(_)) => self.know_tree()?,
                (_, Proof::Vault(_)) => self.know_floors()?,
                (_, Proof::Bounty(_)) => self.know_ratchets()?,
                // An agent's floor is its rule, which every node has without extra files.
                (_, Proof::Floor { desc: VkDesc::Agent(..), .. }) => {}
                // On a proof-settled vault (`L1ZkProof`), committee-checked `Proof::Floor` and `Proof::AgileFirst`
                // shortcuts are refused: contracts and verifiers must discharge through bound program calls
                // (`Proof::Proven`) or the `venues` room (`Proof::Mosaic`). Placed before `Proof::Agile(_)` so
                // `Proof::AgileFirst(_)` cannot bypass the check.
                (_, Proof::Floor { .. } | Proof::AgileFirst(_)) if self.proved => {
                    return Err("committee-checked Proof::Floor / Proof::AgileFirst is not allowed on a proof-settled vault; use a bound program call or Mosaic proof".into());
                }
                (_, Proof::Agile(_) | Proof::AgileFirst(_)) => self.know_verifiers()?,
                (_, Proof::Floor { desc: VkDesc::KernelBounty(_), .. }) => {}
                (_, Proof::Floor { desc, admission }) => {
                    self.know_floors()?;
                    if matches!(desc, VkDesc::Bounty(_)) {
                        self.know_ratchets()?;
                    }
                    self.shows_itself(desc, admission.as_ref().map(|a| &a.0[..]))?;
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// A key under a floor comes with the certificate of its own circuit for that floor, also where this node has admitted the circuit
    /// before. What a node remembers is its own, and a batch has to come out the same at all of them: one that took a key from memory
    /// would lock a batch that the others make without it, and nobody could certify that number.
    fn shows_itself(&self, desc: &VkDesc, statement: Option<&[u64]>) -> Result<(), String> {
        let VkDesc::Vault { floor, circuit, .. } = desc else { return Ok(()) };
        let floors = self.world.floors.as_ref().ok_or("no registry of floors")?.borrow();
        let face = floors.interface();
        let (of, shown) = face.claim_of_statement(statement.ok_or("a key under a floor without its certificate")?).map_err(why)?;
        if face.floor_digest(&of) != *floor || shown.digest() != *circuit {
            return Err("a certificate of another circuit or floor".into());
        }
        Ok(())
    }

    /// Read the statements about verifiers once.
    fn know_verifiers(&mut self) -> Result<(), String> {
        if self.world.verifiers.is_none() {
            self.world.verifiers = Some(Statements::read(&self.floors)?.into());
        }
        Ok(())
    }

    /// The name here of the statements about verifiers.
    pub fn verifier_statements(&mut self) -> Result<Digest, String> {
        self.know_verifiers()?;
        Ok(self.world.verifiers.as_ref().ok_or("no statements about verifiers")?.borrow().digest())
    }

    /// What the identity in `t` asks of the verifier `by`, and whether `cert` shows it: why not, if it does not. With `over`, also what an improvement on the
    /// verifier there asks of these programs, and whether the certificate beside them is that finder's proof of it.
    pub fn judge_verifier(
        &mut self, t: &agile::Terms, by: &Impl, cert: &[u8], over: Option<(&Impl, &Translation, &[u8; 32], &[u8])>,
    ) -> Result<(Vec<agile::Obligation>, Option<String>), String> {
        self.know_verifiers()?;
        let mut asked = agile::obligations(t, by);
        if let Some((now, programs, ..)) = over {
            asked.extend(agile::improvement(t, now, by, programs));
        }
        let not = match asked.iter().find(|o| o.holds == Some(false)) {
            Some(o) => Some(format!("{}: {}", o.name, o.shown)),
            None => {
                let mut s = self.world.verifiers.as_ref().ok_or("no statements about verifiers")?.borrow_mut();
                s.admits(&t.identity, by, cert).and_then(|()| over.map_or(Ok(()), |(now, programs, finder, same)| s.equivalent(&t.identity, now, by, programs, finder, same))).err()
            }
        };
        if not.is_none() {
            for o in asked.iter_mut().filter(|o| o.holds.is_none()) {
                (o.holds, o.shown) = (Some(true), "shown by the certificate".into());
            }
        }
        Ok((asked, not))
    }

    /// Read the statement of improvements once.
    fn know_ratchets(&mut self) -> Result<(), String> {
        if self.world.ratchets.is_none() {
            self.world.ratchets = Some(Ratchets::read(&self.floors)?.into());
        }
        Ok(())
    }

    /// What the statement of an improvement asks of `new` in place of `old`, and whether `cert` shows it: why not, if it does not.
    pub fn judge(&mut self, old: &CircuitDesc, new: &CircuitDesc, cert: &[u8]) -> Result<(Vec<Obligation>, Option<String>), String> {
        self.know_ratchets()?;
        let mut r = self.world.ratchets.as_ref().ok_or("no interface of improvements")?.borrow_mut();
        let mut asked = obligations(old, new);
        let not = r.check(old, new, cert).err();
        if not.is_none() {
            for o in asked.iter_mut().filter(|o| o.holds.is_none()) {
                (o.holds, o.shown) = (Some(true), "shown by the certificate".into());
            }
        }
        Ok((asked, not))
    }

    /// Read the interface of floors once, and admit again what this node admitted before.
    fn know_floors(&mut self) -> Result<(), String> {
        if self.world.floors.is_some() {
            return Ok(());
        }
        let mut r = FloorRegistry::new(self_upgrade::interface(&self.floors)?);
        for f in std::fs::read_dir(&self.admissions).into_iter().flatten().flatten() {
            // A file that does not check is no admission.
            let read = std::fs::read(f.path()).ok();
            let parts = read.as_deref().and_then(|b| {
                let mut b = BinReader::new(b);
                Some((b.u64_vec(1 << 16)?, b.vec(16 << 20)?))
            });
            if let Some((statement, cert)) = parts {
                let _ = r.admit_statement(&statement, &cert);
            }
        }
        self.world.floors = Some(r.into());
        Ok(())
    }

    /// Where the certificate is kept by which `circuit` was admitted for `floor`.
    fn admission_file(&self, (floor, circuit): &Admission) -> PathBuf {
        self.admissions.join(hex::encode(&digest50_framed(b"solana-squared.admission/v1", &[floor, circuit])[..16]))
    }

    /// Keep the certificates of a batch that checked, for after a restart and for members that were away.
    pub fn keep_admissions(&self, proofs: &[Proof]) -> Result<(), String> {
        for p in proofs {
            let Proof::Floor { desc: VkDesc::Vault { floor, circuit, .. }, admission: Some((statement, cert)) } = p else { continue };
            let path = self.admission_file(&(*floor, *circuit));
            if !path.exists() {
                let mut w = BinWriter::new();
                w.u64_slice(statement);
                w.bytes(cert);
                let tmp = path.with_extension("tmp");
                std::fs::create_dir_all(&self.admissions)
                    .and_then(|()| crate::durable::replace(&path, &tmp, &w.finish()))
                    .map_err(|e| format!("{}: {e}", path.display()))?;
            }
        }
        Ok(())
    }

    /// The statement and the certificate by which a circuit was admitted, for a node that has not seen them.
    pub fn admission(&self, of: &Admission) -> Option<(Vec<u64>, Vec<u8>)> {
        let b = std::fs::read(self.admission_file(of)).ok()?;
        let mut r = BinReader::new(&b);
        Some((r.u64_vec(1 << 16)?, r.vec(16 << 20)?))
    }

    /// Which of the circuits that a state has as admitted this node cannot check payments under, for want of their certificates.
    pub fn lacks(&mut self, admitted: &BTreeSet<Admission>) -> Result<Vec<Admission>, String> {
        if admitted.is_empty() {
            return Ok(vec![]);
        }
        self.know_floors()?;
        let r = self.world.floors.as_ref().ok_or("no registry of floors")?.borrow();
        Ok(admitted.iter().filter(|(f, c)| r.key(f, c).is_none()).copied().collect())
    }

    /// Whether this node can say what `a` does where the circuits `admitted` are: it checks no payment of a treasury whose certificate it lacks.
    fn judges(&mut self, a: &MempoolAction, admitted: &BTreeSet<Admission>) -> Result<(), String> {
        if self.is_told() || !matches!(a, MempoolAction::TreasuryPay { .. }) || self.lacks(admitted)?.is_empty() { Ok(()) } else { Err("a treasury pays under a circuit whose certificate this node lacks".into()) }
    }

    /// Take the certificate of one of the `wanted` circuits from a peer: it is checked here.
    pub fn admit(&mut self, wanted: &[Admission], statement: Vec<u64>, cert: Vec<u8>) -> Result<(), String> {
        self.know_floors()?;
        let of = {
            let r = self.world.floors.as_ref().ok_or("no registry of floors")?.borrow();
            let (floor, circuit) = r.interface().claim_of_statement(&statement).map_err(why)?;
            (r.interface().floor_digest(&floor), circuit.digest())
        };
        if !wanted.contains(&of) {
            return Err("a certificate nobody asked for".into());
        }
        self.world.floors.as_ref().ok_or("no registry of floors")?.borrow_mut().admit_statement(&statement, &cert).map_err(why)?;
        let desc = VkDesc::Vault { floor: of.0, circuit: of.1, owner: [0; 32] };
        self.keep_admissions(&[Proof::Floor { desc, admission: Some((statement, cert)) }])
    }
}

// --- The state between two batches ---

/// A floor, and a circuit admitted for it.
pub type Admission = (Digest, Digest);

/// A Solana account that came down, but for its lamports, which the ledger has with a digest of the rest: the program whose it is, its data, and its number. One that a program deployed here made has none,
/// [`Self::BORN`], and never leaves.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Held {
    pub owner: [u8; 32],
    pub data: Vec<u8>,
    pub mark: u64,
}

impl Held {
    /// In place of a number, which counts the entries of L1's queue and does not come this far.
    pub const BORN: u64 = u64::MAX;

    pub fn digest(&self) -> Root {
        match self.came() {
            Some(n) => marked(n, &self.owner, &self.data),
            None => panzk_zkvm::solana_squared::evidence::born(&self.owner, &self.data),
        }
    }

    /// The number that it came down under.
    pub fn came(&self) -> Option<u64> {
        (self.mark != Self::BORN).then_some(self.mark)
    }

    pub(crate) fn write(&self, w: &mut BinWriter) {
        w.u64(self.mark);
        w.fixed(&self.owner);
        w.bytes(&self.data);
    }

    pub(crate) fn read(r: &mut BinReader<'_>) -> Option<Self> {
        Some(Held { mark: r.u64()?, owner: r.fixed()?, data: r.vec(16 << 20)? })
    }
}

/// An agent without a key, as the ledger has it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AgentKept {
    pub terms: agent::Terms,
    pub agent: Agent,
    /// The last episode that was made.
    pub last: Option<Episode>,
}

#[derive(Clone)]
pub struct DeskState {
    /// The number of the next batch, and L1's chain of deposits up to the first one no batch took.
    pub seq: u64,
    pub inbox_chain: [u8; 32],
    /// The chain's tip.
    pub tip: Tip,
    /// The batches so far, as L1's vault has them once they are settled ([`Header::leaves`]).
    pub trail: [u8; 32],
    /// The digest of every batch so far: its header, and the script it is made by ([`crate::again::Script`]). With one of them two nodes have one state, also where no commitment of the ledger
    /// has it.
    pub made: Digest,
    pub ledger: Ledger,
    pub pool: Option<Pool>,
    /// The pool whose orders the proof of a batch takes in ([`ProvedPoolEnv`]).
    pub proved_pool: Option<Pool>,
    pub notes: Option<Arc<Shielded>>,
    pub leaves: Arc<NoteLog<Hash>>,
    /// Nullifiers in order, each with its epoch.
    pub spent: Arc<NoteLog<(Hash, u64)>>,
    /// The records of the notes that the last batch made. They are published with it, and whoever serves wallets keeps them: no batch asks for an old one.
    pub records: BatchNotes,
    /// Openings of the bound launchpad accounts in the ledger.
    pub launchpad: Arc<launchpad::Directory>,
    /// The circuits of treasuries admitted so far. Whether a treasury may pay is judged by this and not by what a node happens to have
    /// checked: a batch has to come out the same at all of them.
    pub admitted: BTreeSet<Admission>,
    /// The agents without keys, whose commitments the ledger has.
    pub agents: BTreeMap<Root, AgentKept>,
    /// The brains that came with agents, by the keys that minds have them by.
    pub brains: BTreeMap<Digest, Arc<Brain>>,
    /// The accounts that came down and are here, by address.
    pub svm: BTreeMap<[u8; 32], Held>,
    /// The Solana programs that were deployed here, with their files, by address.
    pub programs: Deployments,
    /// The directory of handles, whose root the ledger has, and the letters beside it.
    pub names: Arc<Names>,
    /// The generative pieces of the ledger's studio, beside it in the same account's state.
    pub studio: Arc<Studio>,
    /// The doors that take a credential, beside both.
    pub doors: Option<Arc<Doors>>,
    /// The children that have settled here, by number.
    pub children: BTreeMap<u32, Kept>,
    /// The ledgers under keys that have settled here by their own proofs, by their accounts, with those inside them.
    pub below: below::Below,
    /// The contracts with a bounty, whose commitments the ledger has.
    pub contracts: BTreeMap<Root, (bounty::Terms, Contract)>,
    /// The `(SLBC, SLRN)` 64-bit word supercompiler bounty contracts, whose commitments the ledger has.
    pub kernel_contracts: BTreeMap<Root, (KernelTerms, KernelContract)>,
    /// The contracts with a bounty whose every move a bound program proof shows.
    pub proven_contracts: BTreeMap<Root, ProvenContract>,
    /// The accounts whose verifier can be replaced, and the state that the root of each opens to.
    pub cells: BTreeMap<Root, Evolving>,
    /// The intents that no batch has filled so far, by their notes' commitments. What they ask is with whoever makes and checks batches, and not here: a
    /// state goes to everybody.
    pub window: Vec<Resting>,
    /// The nullifiers of each note that an order of an opened sum would have spent and that no batch has spent since, the two of an order together. No sum takes such a note again
    /// ([`crate::inputs`], Lean `LockOpens.exchanged_orders_open_alike`): its owner makes a new note of it first.
    pub opened_notes: BTreeSet<[Hash; 2]>,
    /// What came of the last clearing.
    pub cleared: Option<Cleared>,
    /// The concentrated pool, the order books and the hall of baskets.
    pub markets: Option<Markets>,
    /// The members' keys of the epochs after the first.
    pub seats: Seats,
    /// Self-verifying epoch/window encryption key descriptors committed in certified batches and `After` checkpoints.
    pub epoch_keys: BTreeMap<u64, crate::l1::clean::EpochKeyDescriptor>,
    /// The sealed entries of L1's queue that the ledger has taken in and nobody has opened yet, by their numbers.
    pub sealed: BTreeMap<u64, Pending>,
    /// Consumed L1 inbox records persisted in certified batches and `After` checkpoints for replay across `close_consumed`.
    pub consumed_inbox: BTreeMap<u64, crate::l1::clean::ConsumedInboxRecord>,
}

/// The committee's seats, as batches have changed them.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Seats {
    /// The registrations of members that batches have brought, by epoch and place in the roster, each with whether it came before its epoch began. Those of the first epoch are in the manifest. The
    /// members of whom an epoch's tickets are have to be the same for everybody who opens one, so they are the state's.
    keys: Arc<BTreeMap<(u64, u32), (Arc<[u8]>, bool)>>,
    /// Who has the seats from an epoch on, for each epoch in which some went to others (Lean `CommitteeSeats.Rosters`). Before the first of them they are the manifest's members'.
    held: Arc<BTreeMap<u64, Arc<Vec<Holder>>>>,
    /// The slabs of tickets after the manifest's, as the members register them (Lean `EpochKeyReplenishment.Book`), by slab.
    slabs: Arc<BTreeMap<u32, Arc<Slab>>>,
    /// The last three agreed slot windows, including the one prepared ahead.
    pub(crate) slot_windows: Arc<Vec<crate::slots::windows::Plan>>,
    /// How many slabs there have been, the manifest's among them: the number of the next. Zero while no batch has brought one.
    made: u32,
    /// The slabs that makers of batches said they give tickets of, each with how far they had come when they last said so.
    given: BTreeMap<u32, u32>,
    /// The seats that the further tickets of a slab are without, by slab, the manifest's among them: a batch's maker said that it has no key of theirs, and the members that voted for the
    /// batch had asked for it and had none either ([`PublicPart::tickets_without`]; Lean `only_a_silent_seat_is_dropped`). A seat stays out of that slab, and begins the next one of the epoch
    /// when it is back.
    without: BTreeMap<u32, BTreeSet<u32>>,
    /// The tickets of each slab whose envelope is in a batch, so that its keys were given: no batch has one again. A node that went past the batches in between has them from here, and its own log cannot
    /// know of them.
    used: BTreeMap<u32, BTreeSet<u32>>,
    /// The members' one-time keys for the settlements of a custody vault ([`NextKey`]), by the vault's epoch and the member's place. Those of the first epoch are in the manifest.
    steps: BTreeMap<(u64, u32), [u8; 32]>,
    /// The members' keys of the windows that forced entries are sealed to, by the vault's epoch ([`crate::forced_windows`]).
    windows: BTreeMap<(u64, u32), forced_windows::Roots>,
    /// The epochs that are over of which sealed entries may still come or be opened, each with L1's slot of its last batch.
    windows_over: BTreeMap<u64, u64>,
    /// Optional explicit fault bound per epoch when committee size or fault tolerance changes (`N_e -> N_{e+1}`).
    fault_bounds: BTreeMap<u64, u32>,
    /// Optional per-epoch `(active_seat_stakes, passive_keyless_stake)`: passive keyless stake has `0` active voting weight while still counting in the total-stake supermajority gate.
    stakes: BTreeMap<u64, Arc<(Vec<u64>, u64)>>,
}

/// A slab of tickets after the manifest's, as the state has it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Slab {
    epoch: u64,
    /// The batch that brought the word with which as many members had registered it as open an envelope.
    enough: Option<u64>,
    /// Tickets are given of it, to the seats whose words are here: every seat, or as many as open an envelope. No word of it is taken after that, so everybody who reads the state seals to the same.
    made: bool,
    /// Each member's word of its keys ([`SlabKeys`]) by its place.
    words: BTreeMap<u32, Vec<u8>>,
}

/// The members register the first slab of the next epoch so many batches before it begins, where a quarter of the epoch is less.
const LEAD: u64 = 8;
/// A slab that as many members have registered as open an envelope is made without the others so many batches later, at the earliest: that long their words are waited for. With the batch or two
/// that the first words take it is within the eight batches that the last quarter of a slab lasts (`tickets::rate`).
const GRACE: u64 = 4;

impl Seats {
    /// Exact equality with `Arc::ptr_eq` short-circuits on shared persistent maps.
    pub(crate) fn same_as(&self, other: &Self) -> bool {
        let Self { keys, held, slabs, slot_windows, made, given, without, used, steps, windows, windows_over, fault_bounds, stakes } = self;
        made == &other.made
            && given == &other.given
            && without == &other.without
            && used == &other.used
            && steps == &other.steps
            && windows == &other.windows
            && windows_over == &other.windows_over
            && fault_bounds == &other.fault_bounds
            && (Arc::ptr_eq(keys, &other.keys) || keys == &other.keys)
            && (Arc::ptr_eq(held, &other.held) || held == &other.held)
            && (Arc::ptr_eq(slabs, &other.slabs) || slabs == &other.slabs)
            && (Arc::ptr_eq(slot_windows, &other.slot_windows) || slot_windows == &other.slot_windows)
            && stakes.len() == other.stakes.len()
            && stakes
                .iter()
                .zip(&other.stakes)
                .all(|((k1, v1), (k2, v2))| k1 == k2 && (Arc::ptr_eq(v1, v2) || v1 == v2))
    }

    pub(crate) fn take_window(&mut self, plan: Option<&crate::slots::windows::Plan>) {
        if let Some(plan) = plan {
            let windows = Arc::make_mut(&mut self.slot_windows);
            if windows.last().map_or(Some(1), |p| p.id.checked_add(1)) == Some(plan.id) {
                windows.push(plan.clone());
                if windows.len() > 3 { windows.remove(0); }
            }
        }
    }

    pub fn has(&self, epoch: u64, member: u32) -> bool {
        self.keys.contains_key(&(epoch, member))
    }

    /// The members that have registered for `epoch`.
    pub fn of(&self, epoch: u64) -> impl Iterator<Item = (u32, Registration, bool)> + '_ {
        self.keys.range((epoch, 0)..=(epoch, u32::MAX)).filter_map(|(k, (b, in_time))| Some((k.1, decode_registration(b)?, *in_time)))
    }

    /// Who has the seats in `epoch`: for good for that of the state's next batch and the one after it, and as far as is said now for the next but one.
    pub fn holders(&self, env: &Env, epoch: u64) -> Vec<Holder> {
        let first = || env.members.iter().map(|k| Holder { key: *k, endpoint: String::new() }).collect();
        self.held.range(..=epoch).next_back().map_or_else(first, |h| h.1.as_ref().clone())
    }

    pub fn members(&self, env: &Env, epoch: u64) -> Vec<[u8; 32]> {
        self.holders(env, epoch).iter().map(|h| h.key).collect()
    }

    /// The `(active_seat_stakes, passive_keyless_stake)` scheduled for `epoch`.
    /// For epoch 0, returns `(env.stakes, 0)`. Empty `active_seat_stakes` and `0` passive stake denote an equal-weight roster.
    /// Note: `Handoff.members_root` commits to the active seats and their active stakes for L1/light-client wire compatibility,
    /// while `passive_keyless_stake` is tracked in state and enforced by `schedule_roster`, `key_ready_ok`, `quorum`, `rotation`,
    /// and `Terms::gather_staked_with_passive`.
    pub fn stakes_of(&self, env: &Env, epoch: u64) -> (Vec<u64>, u64) {
        if epoch == env.roster.epoch {
            return (env.stakes.clone(), 0);
        }
        self.stakes.range(..=epoch).next_back().map_or_else(|| (Vec::new(), 0), |(_, s)| s.as_ref().clone())
    }

    /// The fault bound of `epoch` (`(N_e - 1) / 3` by default when resized, or `env.roster.fault_bound` when unchanged).
    pub fn fault_bound_of(&self, env: &Env, epoch: u64) -> u32 {
        if epoch == env.roster.epoch {
            return env.roster.fault_bound;
        }
        let n = self.holders(env, epoch).len() as u32;
        if let Some((_, &f)) = self.fault_bounds.range(..=epoch).next_back()
            && f < n
        {
            return f;
        }
        if n == env.roster.committee_size { env.roster.fault_bound } else { n.saturating_sub(1) / 3 }
    }

    /// Schedule a resized/reweighted committee roster for epoch `now + 2` (2-epoch lead preserving
    /// `CommitteeSeats.the_next_roster_stands`: neither `now` nor `now + 1` moves).
    ///
    /// Supports both growing (e.g. `4 -> 7 -> 16 -> 28`, crossing the 27-seat `QAx` boundary) and
    /// shrinking (`7 -> 5`). Passive keyless stake receives `0` active voting weight, and any
    /// schedule whose active stake is `<= 2/3` of total stake is refused immediately.
    pub fn schedule_roster(
        &mut self,
        env: &Env,
        now: u64,
        holders: Vec<Holder>,
        fault_bound: u32,
        stakes: Vec<u64>,
        passive_stake: u64,
    ) -> Result<Handoff, String> {
        let n = u32::try_from(holders.len()).map_err(|_| "too many seats")?;
        if n == 0 || holders.len() > MAX_MEMBERS {
            return Err(format!("committee size {n} outside 1..={MAX_MEMBERS}"));
        }
        if env.slab_tickets != 0 && n < 4 {
            return Err("a committee with single-use tickets needs at least 4 seats".into());
        }
        if holders.iter().map(|h| h.key).collect::<BTreeSet<_>>().len() != holders.len() {
            return Err("a key named twice in scheduled roster".into());
        }
        if !(stakes.is_empty() || stakes.len() == holders.len()) {
            return Err("as many stakes as scheduled members".into());
        }
        let quorum = two_thirds_rule(n, fault_bound);
        if !(quorum <= n && u64::from(n) + u64::from(fault_bound) < 2 * u64::from(quorum))
            || (n >= 4 && quorum <= 2 * fault_bound)
        {
            return Err(format!("unsound committee numbers ({n}, {fault_bound}, {quorum})"));
        }
        if !stakes.is_empty() || passive_stake > 0 {
            let active_stake: u64 = if stakes.is_empty() {
                u64::from(n)
            } else {
                stakes.iter().try_fold(0u64, |acc, &s| acc.checked_add(s)).ok_or("active stake overflow")?
            };
            let total_stake = active_stake.checked_add(passive_stake).ok_or("total stake overflow")?;
            if total_stake == 0 || !stake_quorum(active_stake, total_stake) {
                return Err(format!(
                    "active stake {active_stake} is at most two thirds of total stake {total_stake} (passive keyless stake {passive_stake}): refusing broken roster"
                ));
            }
        }
        let target = now.checked_add(2).ok_or("epoch overflow")?;
        Arc::make_mut(&mut self.held).insert(target, Arc::new(holders));
        self.fault_bounds.insert(target, fault_bound);
        if !stakes.is_empty() || passive_stake > 0 {
            self.stakes.insert(target, Arc::new((stakes, passive_stake)));
        } else {
            self.stakes.insert(target, Arc::new((Vec::new(), 0)));
        }
        Ok(self.roster(env, target))
    }

    /// The roster of `epoch`, without what comes of the epochs before: what its members register under.
    pub fn roster(&self, env: &Env, epoch: u64) -> Handoff {
        if epoch == env.roster.epoch {
            return env.roster;
        }
        let members = self.members(env, epoch);
        let n = members.len() as u32;
        let (stakes, _) = self.stakes_of(env, epoch);
        let fault_bound = self.fault_bound_of(env, epoch);
        let quorum = if n == env.roster.committee_size && fault_bound == env.roster.fault_bound {
            env.roster.quorum
        } else {
            two_thirds_rule(n, fault_bound)
        };
        let members_root = if stakes.is_empty() {
            members_root(&HostKeccak256, members.as_flattened())
        } else {
            panzk_zkvm::solana_squared::operator::roster_root(&members, &stakes)
        };
        Handoff { epoch, members_root, committee_size: n, fault_bound, quorum, ..env.roster }
    }

    /// Whether a batch of the epoch `now` takes the gift `g` (Lean `CommitteeSeats.gives`): for the epoch after next, from who has the seat in the one before that, once, and to a key that has no other.
    pub fn gives(&self, env: &Env, now: u64, g: &Gift) -> bool {
        let (i, before, then) = (g.member as usize, self.holders(env, now + 1), self.holders(env, now + 2));
        let (Some(a), Some(b)) = (before.get(i), then.get(i)) else { return false };
        let to = &g.offer.to.key;
        !env.stakers && g.term == now + 2 && a == b && (*to == a.key || then.iter().all(|h| h.key != *to)) && g.is_of(&env.instance, &a.key)
    }

    /// Take the gifts that batch `seq` brings. One that does not hold is passed over.
    pub(crate) fn give(&mut self, env: &Env, seq: u64, gifts: &[HexBytes]) {
        let now = env.shares.epoch_of(seq);
        let cap = self.holders(env, now + 1).len().max(env.members.len()).min(MAX_MEMBERS);
        for g in gifts.iter().take(cap).filter_map(|g| Gift::from_bytes(g.strict()?)) {
            if self.gives(env, now, &g) {
                let mut then = self.holders(env, now + 2);
                then[g.member as usize] = g.offer.to;
                Arc::make_mut(&mut self.held).insert(now + 2, Arc::new(then));
            }
        }
    }

    /// Take what batch `seq` brings: a registration for its own epoch or the next, by a member that has none there. Anything else is passed over, or no batch would follow one that a proposer
    /// put it in.
    pub(crate) fn take(&mut self, env: &Env, seq: u64, keys: &[HexBytes]) {
        let now = env.shares.epoch_of(seq);
        for k in keys.iter().take(2 * MAX_MEMBERS) {
            let Some(r) = k.strict().and_then(decode_registration) else { continue };
            let (epoch, member) = (r.schedule.epoch, r.schedule.member);
            if epoch == 0 || !(now..=now + 1).contains(&epoch) || self.has(epoch, member) || !env.registers(self, &r) {
                continue;
            }
            Arc::make_mut(&mut self.keys).insert((epoch, member), (k.shared(), epoch > now));
        }
        // Those of the epoch before stay: a member that was away is shown its last batch.
        let kept = env.shares.epoch_of(seq + 1).saturating_sub(1);
        // A no-op retain must not detach an entire snapshot.
        if self.keys.keys().next().is_some_and(|k| k.0 < kept) {
            Arc::make_mut(&mut self.keys).retain(|k, _| k.0 >= kept);
        }
        if let Some((&from, _)) = self.held.range(..=kept).next_back()
            && self.held.keys().next().is_some_and(|e| *e < from)
        {
            Arc::make_mut(&mut self.held).retain(|e, _| *e >= from);
        }
        if let Some((&from, _)) = self.fault_bounds.range(..=kept).next_back() {
            self.fault_bounds.retain(|e, _| *e >= from);
        }
        if let Some((&from, _)) = self.stakes.range(..=kept).next_back() {
            self.stakes.retain(|e, _| *e >= from);
        }
    }

    // --- The keys of the vault's committee ---

    pub fn has_step(&self, epoch: u64, member: u32) -> bool {
        self.steps.contains_key(&(epoch, member))
    }

    /// Whether `epoch` inherits `env.seated.first` unchanged in size, fault bound, quorum, and weights.
    fn uses_first_quorum(&self, env: &Env, epoch: u64, s: &Seated) -> bool {
        if epoch == 0 {
            return true;
        }
        let n = self.members(env, epoch).len();
        let (stakes, passive) = self.stakes_of(env, epoch);
        let roster = self.roster(env, epoch);
        n == s.first.members.len()
            && env.stakes.is_empty()
            && stakes.is_empty()
            && passive == 0
            && roster.fault_bound == env.roster.fault_bound
            && roster.quorum == env.roster.quorum
    }

    /// The committee of the vault's epoch `epoch`:
    /// - When unchanged in size, fault bound, quorum, and equal-weight, preserves `env.seated.first`
    ///   with each member's newest registered step key (`<= epoch`).
    /// - Otherwise, builds an active quorum from exact epoch step keys where passive keyless stake
    ///   and unready seats receive `0` active voting weight, the threshold never drops below
    ///   `roster.quorum`, and `<= 2/3` key-ready stake returns `None`.
    pub fn quorum(&self, env: &Env, epoch: u64) -> Option<Quorum> {
        let s = env.seated.as_ref()?;
        if epoch == 0 {
            return Some(s.first.clone());
        }
        if self.uses_first_quorum(env, epoch, s) {
            let mut q = s.first.clone();
            for (i, m) in (0..).zip(&mut q.members) {
                if let Some((_, k)) = self.steps.iter().filter(|(at, _)| at.1 == i && at.0 <= epoch).next_back() {
                    m.0 = dsig_solana_wire::claim_run::dg(k);
                }
            }
            return Some(q);
        }
        let members = self.members(env, epoch);
        let n = members.len();
        let (stakes, passive) = self.stakes_of(env, epoch);
        let roster = self.roster(env, epoch);
        let mut ready: Vec<(Root, u64)> = Vec::with_capacity(n);
        let mut unready_stake = passive;
        for i in 0..n {
            let w = if stakes.is_empty() { 1 } else { stakes[i] };
            if let Some(k) = self.steps.get(&(epoch, i as u32)) {
                if w > 0 {
                    ready.push((dsig_solana_wire::claim_run::dg(k), w));
                }
            } else {
                unready_stake = unready_stake.checked_add(w)?;
            }
        }
        if stakes.is_empty() {
            let total = (n as u64).checked_add(passive)?;
            let ready_n = ready.len() as u64;
            let supermajority = (2 * total) / 3 + 1;
            let threshold = u64::from(roster.quorum).max(supermajority);
            if ready_n < threshold || !stake_quorum(ready_n, total) {
                return None;
            }
            return Quorum::each(ready.into_iter().map(|(k, _)| k).collect(), threshold).ok();
        }
        Quorum::by_active_stake(&ready, unready_stake).ok()
    }

    /// How much weight (places or stake) of epoch `epoch` is key-ready, counting members for which `more` holds.
    pub fn stands(&self, env: &Env, epoch: u64, more: impl Fn(u32) -> bool) -> u64 {
        let Some(s) = env.seated.as_ref() else { return 0 };
        if self.uses_first_quorum(env, epoch, s) {
            return (0..).zip(&s.first.members).filter(|(i, _)| epoch == 0 || self.has_step(epoch, *i) || more(*i)).map(|(_, m)| m.1).sum();
        }
        let n = self.members(env, epoch).len();
        let (stakes, _) = self.stakes_of(env, epoch);
        (0..n as u32)
            .filter(|i| self.has_step(epoch, *i) || more(*i))
            .map(|i| if stakes.is_empty() { 1 } else { stakes[i as usize] })
            .fold(0u64, |acc, w| acc.saturating_add(w))
    }

    /// Total voting denominator (places or active+passive stake) for epoch `epoch`, and whether
    /// `ready` weight satisfies the epoch's strict supermajority gate (`> 2/3` key-ready stake and
    /// `>= roster.quorum` for equal-weight committees, refusing rotation on `<= 2/3`).
    pub fn key_ready_ok(&self, env: &Env, epoch: u64, more: impl Fn(u32) -> bool) -> (bool, u64, u64) {
        let Some(s) = env.seated.as_ref() else { return (false, 0, 0) };
        if self.uses_first_quorum(env, epoch, s) {
            let ready = self.stands(env, epoch, more);
            let all: u64 = s.first.members.iter().map(|m| m.1).sum();
            return (ready >= s.first.threshold, ready, all);
        }
        let n = self.members(env, epoch).len();
        let (stakes, passive) = self.stakes_of(env, epoch);
        let active_total: u64 = if stakes.is_empty() {
            n as u64
        } else {
            stakes.iter().fold(0u64, |acc, &w| acc.saturating_add(w))
        };
        let Some(total) = active_total.checked_add(passive) else { return (false, 0, u64::MAX) };
        let ready = self.stands(env, epoch, more);
        let roster = self.roster(env, epoch);
        let ok = if stakes.is_empty() {
            ready >= u64::from(roster.quorum) && stake_quorum(ready, total)
        } else {
            stake_quorum(ready, total)
        };
        (ok, ready, total)
    }

    /// Whom the batch `seq` after this state hands the vault to (Lean `SettleV3`, `rotation`): the next epoch's committee, where it is the last of an epoch. Everybody makes it of the state, so nobody
    /// proposes it. Refuses rotation when `<= 2/3` of total stake (including passive keyless stake) is key-ready.
    pub fn rotation(&self, env: &Env, seq: u64) -> Result<Option<crate::l1::clean::Rotation>, String> {
        let Some(s) = env.seated.as_ref().filter(|s| s.closes(seq)) else { return Ok(None) };
        let next = s.shares.epoch_of(seq + 1);
        let (ready_ok, ready, total) = self.key_ready_ok(env, next, |_| false);
        if !ready_ok {
            return Err(format!(
                "the vault cannot go over to its epoch {next}: key-ready stake {ready} of {total} is at most two thirds"
            ));
        }
        let committee = self.quorum(env, next).ok_or("no committee for next epoch (insufficient key-ready stake)")?.root();
        // Seats fix the committee. A network that stages window keys also fixes their hash before the input lock.
        // After finality, replay of the closing batch sees that same successor as the active epoch.
        let epoch_key_hash = match env.custody_epoch() {
            // Without keys nobody can seal an entry, and what looks like one is void.
            None => self.window_keys(env, next).map_or([0; 32], |k| l1_window_key_hash(&k)),
            Some(active) if active.number() == next => active.rotation().epoch_key_hash,
            Some(_) => env.custody_key_hash(seq).ok_or("no staged custody successor for this boundary")?,
        };
        Ok(Some(crate::l1::clean::Rotation { committee, epoch_key_hash }))
    }

    /// Whether the batch `seq` takes the word `k`: of the next epoch, from who has the seat, once, and a key that no member has or had. The last batch of an epoch takes none, for whom it hands over to is
    /// said by the state before it.
    pub fn takes_step(&self, env: &Env, seq: u64, k: &NextKey) -> bool {
        let Some(s) = env.seated.as_ref().filter(|s| !s.closes(seq)) else { return false };
        k.epoch == s.shares.epoch_of(seq) + 1
            && !self.has_step(k.epoch, k.member)
            && self.steps.values().all(|x| *x != k.key)
            && s.first.members.iter().all(|m| *dsig_solana_wire::claim_run::bytes(&m.0) != k.key)
            && self.members(env, k.epoch).get(k.member as usize).is_some_and(|holder| k.is_of(&env.instance, holder))
    }

    pub(crate) fn take_steps(&mut self, env: &Env, seq: u64, words: &[HexBytes]) {
        let Some(s) = &env.seated else { return };
        let next = s.shares.epoch_of(seq) + 1;
        let cap = self.members(env, next).len().max(env.members.len()).min(MAX_MEMBERS);
        for k in words.iter().take(cap).filter_map(|w| NextKey::from_bytes(w.strict()?)) {
            if self.takes_step(env, seq, &k) {
                self.steps.insert((k.epoch, k.member), k.key);
            }
        }
        // The committees of this epoch and the one before are still asked for. Of each member the last key before those stays.
        let kept = s.shares.epoch_of(seq + 1).saturating_sub(1);
        let last: BTreeMap<u32, u64> = self.steps.keys().filter(|k| k.0 <= kept).map(|k| (k.1, k.0)).collect();
        self.steps.retain(|k, _| last.get(&k.1).is_none_or(|e| k.0 >= *e));
    }

    // --- The keys of the windows that forced entries are sealed to ---

    /// The ranges that the state fixed for the windows' keys of the vault's epoch `epoch`, each by its first slab with who has said its root of them; none before the first batch of the epoch before.
    pub fn windows_of(&self, epoch: u64) -> impl DoubleEndedIterator<Item = (u32, &forced_windows::Roots)> + '_ {
        self.windows.range((epoch, 0)..=(epoch, u32::MAX)).map(|(at, of)| (at.1, of))
    }

    /// The keys of the windows of `epoch`: of the latest range that as many members have registered as open an entry. They stand from the last batch of the epoch before on.
    pub fn window_keys(&self, env: &Env, epoch: u64) -> Option<L1WindowKeys> {
        if epoch == 0 {
            return env.first_windows.clone();
        }
        let (roster, stakes) = (self.roster(env, epoch), self.stakes_of(env, epoch).0);
        self.windows_of(epoch).rev().find_map(|(first, of)| forced_windows::keys(&roster, &stakes, first, of))
    }

    /// Whether an entry that is sealed to the keys of `epoch` may still come, or wait to be opened, when the ledger is in the epoch `now`. A member keeps its secret of the epoch for as long.
    pub fn keeps_windows(&self, epoch: u64, now: u64) -> bool {
        epoch >= now || self.windows_over.contains_key(&epoch)
    }

    /// Whether the batch `seq` takes the word `k`: of the next epoch and the last windows that the state fixed for it, from who has the seat, once. The last batch of an epoch takes none: what it
    /// hands over to is said by the state before it.
    pub fn takes_window(&self, env: &Env, seq: u64, k: &WindowRoot) -> bool {
        let Some(s) = env.seated.as_ref().filter(|s| !s.closes(seq)) else { return false };
        k.epoch == s.shares.epoch_of(seq) + 1
            && self.windows_of(k.epoch).next_back().is_some_and(|(first, of)| first == k.first_slab && !of.contains_key(&k.member))
            && self.members(env, k.epoch).get(k.member as usize).is_some_and(|holder| k.is_of(&self.roster(env, k.epoch), holder))
    }

    /// Take what batch `seq` of the ledger's slot `slot` brings, and have the windows of the next epoch fixed. Where the vault is beside a verifier the manifest names the slot that the ledger's clock begins in.
    ///
    /// `shut`: the epochs of the entries that nobody has opened after it. L1 lets an entry wait for no longer than the lease, and the vault goes over to the next epoch no later than that after an epoch's
    /// last batch: so when two leases are over no entry of that epoch comes any more.
    pub(crate) fn take_windows(&mut self, env: &Env, seq: u64, slot: u64, words: &[HexBytes], shut: &BTreeSet<u64>) {
        let Some(s) = &env.seated else { return };
        for k in words.iter().take(MAX_MEMBERS).filter_map(|w| WindowRoot::from_bytes(w.strict()?)) {
            if self.takes_window(env, seq, &k) {
                self.windows.entry((k.epoch, k.first_slab)).or_default().insert(k.member, k.root);
            }
        }
        // By the state after a batch the next one is made, so the windows are those of the epoch after that one's. They begin in the slab of now. Where that is over and the epoch is not, a later range
        // comes beside the first, which stays until enough members have registered that one.
        let (now, l1_slot) = (s.shares.epoch_of(seq + 1), env.l1_slot(slot));
        let next = now + 1;
        if s.closes(seq) {
            self.windows_over.insert(now - 1, l1_slot);
        }
        // The vault may be a hand-over behind, so the last epoch's stay as long as this one lasts in any case.
        self.windows_over.retain(|e, last| shut.contains(e) || now <= e + 1 || l1_slot <= last.saturating_add(2 * env.lease).saturating_add(forced_windows::OPEN_SLOTS));
        let last = self.windows_of(next).next_back().map(|w| w.0);
        if let Some(slab) = forced_windows::slab_at(l1_slot).filter(|slab| last.is_none_or(|l| l < *slab)) {
            self.windows.insert((next, slab), BTreeMap::new());
        }
        let over = &self.windows_over;
        self.windows.retain(|e, _| e.0 >= now || over.contains_key(&e.0));
    }

    // --- The slabs of tickets that are used once ---

    pub fn has_slab(&self, slab: u32, member: u32) -> bool {
        self.slabs.get(&slab).is_some_and(|s| s.words.contains_key(&member))
    }

    /// Whether `member` has registered a slab of `epoch`.
    pub fn has_slab_of(&self, epoch: u64, member: u32) -> bool {
        self.slabs.values().any(|s| s.epoch == epoch && s.words.contains_key(&member))
    }

    /// Whether tickets of `slab` are given: the manifest's, and one that is made.
    pub fn is_made(&self, slab: u32) -> bool {
        slab == tickets::SLAB || self.slabs.get(&slab).is_some_and(|s| s.made)
    }

    /// The slabs after the manifest's that are made, each of the members that registered it and without those that batches dropped since. `first`: the manifest's.
    pub fn later(&self, env: &Env, first: &TicketSlab) -> Vec<Later> {
        let one = |(id, s): (&u32, &Arc<Slab>)| {
            let (stakes, _) = self.stakes_of(env, s.epoch);
            Later::of(first, &self.roster(env, s.epoch), &stakes, self.members(env, s.epoch), *id, &s.words).without(self.without_of(*id))
        };
        self.slabs.iter().filter(|s| s.1.made).map(one).collect()
    }

    /// Whether an envelope under the ticket `at` is in a batch before.
    pub fn is_used(&self, at: tickets::Ticket) -> bool {
        self.used.get(&at.0).is_some_and(|u| u.contains(&at.1))
    }

    /// The seats that the further tickets of `slab` are without.
    pub fn without_of(&self, slab: u32) -> BTreeSet<u32> {
        self.without.get(&slab).cloned().unwrap_or_default()
    }

    /// The seats that a ticket of `slab` is sealed to now (Lean `current`): those that registered it, all of them for the manifest's, without those that batches dropped. None where no
    /// ticket of it is given.
    pub fn seats_of(&self, env: &Env, slab: u32) -> Vec<u32> {
        let all: Vec<u32> = match self.slabs.get(&slab) {
            _ if slab == tickets::SLAB => (0..env.roster.committee_size).collect(),
            Some(s) if s.made => s.words.keys().copied().collect(),
            _ => vec![],
        };
        all.into_iter().filter(|i| self.without.get(&slab).is_none_or(|d| !d.contains(i))).collect()
    }

    /// Whether a batch `seq` can drop `seat` from `slab`, by its word for the ticket `ticket`: tickets of the slab are given, it is of the batch's epoch, the seat is one that its tickets are sealed to, and
    /// those that are left can lease a ticket and open an envelope, whoever of them lies ([`tickets::bears`]).
    pub fn can_drop(&self, env: &Env, seq: u64, (slab, ticket, seat): (u32, u32, u32)) -> bool {
        let now = env.shares.epoch_of(seq);
        let mut left = self.seats_of(env, slab);
        let sealed_to = left.contains(&seat);
        left.retain(|i| *i != seat);
        env.slab_tickets != 0 && self.epoch_of_slab(env, slab) == Some(now) && self.is_made(slab) && ticket < env.slab_tickets && sealed_to
            && {
                let (stakes, _) = self.stakes_of(env, now);
                let roster = self.roster(env, now);
                if stakes.is_empty() {
                    tickets::bears(&roster, &stakes, &left)
                } else {
                    tickets::opens(&roster, &stakes).and_then(|q|
                        panzk_zkvm::solana_squared::slot_encrypt::ticket_lease::TicketPlan::of(
                            roster.committee_size as usize, q as usize, &stakes, left.iter().map(|&i| i as usize).collect()
                        )
                    ).is_some()
                }
            } && self.suffice_for(env, now, left.into_iter())
    }

    /// Whether the batch `seq` drops the seat of `word`: it can, and members with more than two thirds of the stake, or as many as open an envelope where they have a vote each, signed that the seat did
    /// not answer them. A seat that answers is dropped by no maker, whoever helps it (Lean `SilentSeat.a_seat_that_answers_has_no_good_claim`), and no vote hangs on what a member knows of the seat by then.
    pub fn drops(&self, env: &Env, seq: u64, word: (u32, u32, u32), by: &[(u32, HexBytes)]) -> bool {
        by.len() <= MAX_MEMBERS && self.can_drop(env, seq, word) && {
            let good: BTreeSet<u32> = by.iter().filter_map(|(i, s)| {
                let signature = s.strict()?.try_into().ok()?;
                self.is_silent_word(env, word, *i, signature).then_some(*i)
            }).collect();
            self.are_enough(env, word.0, good.into_iter())
        }
    }

    /// Whether the words of the members `by` are enough to drop a seat from `slab`.
    pub fn are_enough(&self, env: &Env, slab: u32, by: impl Iterator<Item = u32>) -> bool {
        self.epoch_of_slab(env, slab).is_some_and(|e| self.suffice_for(env, e, by))
    }

    /// Whether `signature` is the member's that has the seat `member` in the slab's epoch, of its word that the seat of `word` did not answer it. A seat says nothing of itself.
    pub fn is_silent_word(&self, env: &Env, (slab, ticket, seat): (u32, u32, u32), member: u32, signature: &[u8; 64]) -> bool {
        let Some(epoch) = self.epoch_of_slab(env, slab).filter(|_| member != seat) else { return false };
        self.members(env, epoch).get(member as usize).is_some_and(|k| signed_by(k, &tickets::silent_word(&env.instance, epoch, (slab, ticket), seat), signature))
    }

    fn epoch_of_slab(&self, env: &Env, slab: u32) -> Option<u64> {
        if slab == tickets::SLAB { Some(env.roster.epoch) } else { self.slabs.get(&slab).map(|s| s.epoch) }
    }

    /// Whether the seats `seats` open an envelope of a slab of `epoch`: no slab is made of fewer, and none goes on with fewer.
    fn suffice_for(&self, env: &Env, epoch: u64, seats: impl Iterator<Item = u32>) -> bool {
        let roster = self.roster(env, epoch);
        let (stakes, _) = self.stakes_of(env, epoch);
        tickets::opens(&roster, &stakes).is_some_and(|n| tickets::suffice(n, &stakes, seats))
    }

    /// Whether the seats `seats` can serve envelopes of a slab of `epoch` (every locking quorum opens them and no third of the stake does).
    fn slab_suffices(&self, env: &Env, epoch: u64, seats: impl Iterator<Item = u32>) -> bool {
        let roster = self.roster(env, epoch);
        let (stakes, _) = self.stakes_of(env, epoch);
        tickets::opens(&roster, &stakes).is_some_and(|n| {
            if stakes.is_empty() {
                tickets::suffice(n, &stakes, seats)
            } else {
                panzk_zkvm::solana_squared::slot_encrypt::ticket_lease::TicketPlan::of(
                    roster.committee_size as usize,
                    n as usize,
                    &stakes,
                    seats.map(|i| i as usize).collect(),
                )
                .is_some()
            }
        })
    }

    /// Whether the newest slab of `epoch` was made without `member`, who may begin another: its own key is in none of that slab's envelopes, and every member of that slab may be needed to open
    /// one (Lean `tooth_another_quorum_does_not_open_a_quorum_slab`). No more than a slab a seat is begun so in an epoch, whoever comes and goes.
    fn is_left_out(&self, env: &Env, epoch: u64, member: u32) -> bool {
        let all = self.members(env, epoch).len();
        let dropped = |id: &u32| self.without.get(id).is_some_and(|d| !d.is_empty());
        let short = self.slabs.iter().filter(|(id, s)| s.epoch == epoch && s.made && (s.words.len() < all || dropped(id))).count();
        let out = match self.slabs.iter().filter(|s| s.1.epoch == epoch).next_back() {
            Some((id, s)) => s.made && (!s.words.contains_key(&member) || self.without.get(id).is_some_and(|d| d.contains(&member))),
            // The manifest's slab is the newest of its epoch until that has another.
            None => env.roster.epoch == epoch && self.without.get(&tickets::SLAB).is_some_and(|d| d.contains(&member)),
        };
        (member as usize) < all && short <= all && out
    }

    /// The slabs that `member` is to register for the batch `seq`, each with its epoch, or with `None` those that every member is: another of this epoch when three quarters of every one that it gives
    /// tickets of are given (Lean `Keeps.more`), the first of the next epoch in the last quarter of this one (`Keeps.ahead`), and another of this epoch for a member that its newest was made
    /// without. One that is begun keeps its number and is every member's, and one waits for no other: a member that is away for the rest of an epoch keeps nobody from the next.
    fn plan(&self, env: &Env, seq: u64, member: Option<u32>) -> Vec<(u64, u32)> {
        let (each, now) = (env.slab_tickets, env.shares.epoch_of(seq));
        if each == 0 {
            return vec![];
        }
        let begun = |epoch: u64| self.slabs.iter().find(|(_, s)| s.epoch == epoch && !s.made).map(|(id, _)| (epoch, *id));
        let of = |epoch: u64| (env.roster.epoch == epoch).then_some(tickets::SLAB).into_iter().chain(self.slabs.iter().filter(move |s| s.1.epoch == epoch).map(|s| *s.0));
        let mut next = self.made.max(1);
        let mut new = |epoch: u64| {
            next += 1;
            (epoch, next - 1)
        };
        // Of a slab that was made without a member no ticket is given once the epoch has a later one ([`tickets::Tickets::gives`]): what is given of it says nothing of what is left.
        let (all, newest) = (self.members(env, now).len(), of(now).last());
        let gives = |id: &u32| Some(*id) == newest || (self.slabs.get(id).is_none_or(|s| s.words.len() == all) && self.without.get(id).is_none_or(|d| d.is_empty()));
        let more = of(now).filter(gives).all(|id| tickets::is_due(self.given.get(&id).copied().unwrap_or(0), each));
        let back = || member.is_some_and(|m| self.is_left_out(env, now, m));
        let mut plan: Vec<_> = begun(now).or_else(|| (more || back()).then(|| new(now))).into_iter().collect();
        let (begins, ends) = (env.shares.start(now), env.shares.start(now + 1));
        if seq >= ends.saturating_sub(((ends - begins) / 4).max(LEAD)) {
            plan.extend(begun(now + 1).or_else(|| of(now + 1).next().is_none().then(|| new(now + 1))));
        }
        plan
    }

    /// The slabs that every member is to register for the batch `seq`, each with its epoch.
    pub fn wanted(&self, env: &Env, seq: u64) -> Vec<(u64, u32)> {
        self.plan(env, seq, None)
    }

    /// The same for `member`: those, and the one that it begins where the newest slab of the epoch was made without it.
    pub fn wanted_of(&self, env: &Env, seq: u64, member: u32) -> Vec<(u64, u32)> {
        self.plan(env, seq, Some(member))
    }

    /// Whether the batch `seq` takes the word `k` (Lean `takes`): it is of a slab that its member is to register, by the holder of its seat in that slab's epoch, and the state has none of that seat.
    pub fn takes_slab(&self, env: &Env, seq: u64, k: &SlabKeys) -> bool {
        if k.tickets != env.slab_tickets || self.has_slab(k.slab, k.member) || !self.wanted_of(env, seq, k.member).contains(&(k.epoch, k.slab)) {
            return false;
        }
        let roster = self.roster(env, k.epoch);
        let (stakes, _) = self.stakes_of(env, k.epoch);
        tickets::takes(&roster, &stakes) && self.members(env, k.epoch).get(k.member as usize).is_some_and(|holder| k.is_of(&roster, holder))
    }

    /// Whether a slab of `epoch` has the words of as many members as open an envelope and is not made: batches make it, with or without the others (Lean `quorum_slab_activation_survives_f_absent_seats`).
    pub fn waits(&self, env: &Env, epoch: u64) -> bool {
        self.slabs.values().any(|s| s.epoch == epoch && !s.made && self.slab_suffices(env, epoch, s.words.keys().copied()))
    }

    /// Take what batch `seq` brings of the slabs: the members' words, and what its maker says it has given. A word that does not hold is passed over. A slab is made when every member has
    /// registered it. One that as many have as open an envelope is made without the others when its epoch runs or begins with the next batch, [`GRACE`] batches after the last of those words at
    /// the earliest: nobody who is away keeps the others from sealing, and whoever is up has had the time.
    pub(crate) fn take_slabs(&mut self, env: &Env, seq: u64, words: &[HexBytes], given: Option<(u32, u32)>, without: Option<((u32, u32, u32), &[(u32, HexBytes)])>, used: &[u64]) {
        for w in words.iter().take(2 * MAX_MEMBERS) {
            let Some(k) = w.strict().and_then(SlabKeys::from_bytes) else { continue };
            if self.takes_slab(env, seq, &k) {
                let slab = Arc::make_mut(&mut self.slabs).entry(k.slab).or_insert_with(|| Arc::new(Slab { epoch: k.epoch, ..Slab::default() }));
                Arc::make_mut(slab).words.insert(k.member, w.to_vec());
                self.made = self.made.max(k.slab + 1);
            }
        }
        let begins = env.shares.epoch_of(seq + 1);
        let updates: Vec<(u32, Option<u64>, bool)> = self
            .slabs
            .iter()
            .filter_map(|(&id, s)| {
                let all = self.members(env, s.epoch).len();
                let suffices = self.slab_suffices(env, s.epoch, s.words.keys().copied());
                let enough = suffices.then(|| s.enough.unwrap_or(seq));
                let made = s.words.len() == all || enough.is_some_and(|at| s.epoch <= begins && seq >= at.saturating_add(GRACE));
                (!s.made && (made || enough != s.enough)).then_some((id, enough, made))
            })
            .collect();
        if !updates.is_empty() {
            let slabs = Arc::make_mut(&mut self.slabs);
            for (id, enough, made) in updates {
                if let Some(slab) = slabs.get_mut(&id) {
                    let s = Arc::make_mut(slab);
                    (s.enough, s.made) = (enough, made);
                }
            }
        }
        // Its word of a slab that is there, and no less than was said before.
        if let Some((slab, n)) = given.filter(|g| env.slab_tickets != 0 && self.is_made(g.0)) {
            let had = self.given.entry(slab).or_default();
            *had = (*had).max(n.min(env.slab_tickets));
        }
        // A seat that did not answer a quorum: the slab's further tickets are without it.
        if let Some((w, _)) = without.filter(|(w, by)| self.drops(env, seq, *w, by)) {
            self.without.entry(w.0).or_default().insert(w.2);
        }
        for (slab, j) in used.iter().map(|n| tickets::place(*n)) {
            self.used.entry(slab).or_default().insert(j);
        }
        // Those of the epoch before stay, as the members' keys do.
        let kept = env.shares.epoch_of(seq + 1).saturating_sub(1);
        if self.slabs.values().any(|s| s.epoch < kept) {
            Arc::make_mut(&mut self.slabs).retain(|_, s| s.epoch >= kept);
        }
        let slabs = &self.slabs;
        let stays = |id: &u32| if *id == tickets::SLAB { env.roster.epoch >= kept } else { slabs.contains_key(id) };
        self.given.retain(|id, _| stays(id));
        self.without.retain(|id, _| stays(id));
        self.used.retain(|id, _| stays(id));
    }

    /// How far the makers of batches said they had come in `slab`.
    pub fn given_of(&self, slab: u32) -> u32 {
        self.given.get(&slab).copied().unwrap_or(0)
    }

    /// The slabs for a status: each with its epoch, how many members have registered and which, whether it is made, and how many of its tickets are given.
    pub fn slabs_json(&self, env: &Env, seq: u64) -> Value {
        let one = |(id, s): (&u32, &Arc<Slab>)| json!({ "slab": id, "epoch": s.epoch.to_string(), "registered": s.words.len(), "seats": s.words.keys().collect::<Vec<_>>(), "made": s.made, "given": self.given_of(*id), "without": self.without_of(*id) });
        json!({
            "tickets": env.slab_tickets,
            "first_given": self.given_of(tickets::SLAB),
            "first_without": self.without_of(tickets::SLAB),
            "slabs": self.slabs.iter().map(one).collect::<Vec<_>>(),
            "wanted": self.wanted(env, seq).iter().map(|(epoch, slab)| json!({ "epoch": epoch.to_string(), "slab": slab })).collect::<Vec<_>>(),
        })
    }
}

/// An account whose verifier can be replaced, as the last batch has it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Evolving {
    pub terms: agile::Terms,
    pub held: Cell,
    /// What the root opens to, if that is public.
    pub state: Option<Vec<panzk_zkvm::agile_verifier::Cell>>,
}

/// An intent that waits, and the last slot of a swap that may fill it. Its owner's note is not spent.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Resting {
    pub intent: Hash,
    pub until: u64,
    #[serde(default, skip_serializing_if = "crate::inputs::is_default_crowd", with = "crate::inputs::crowd_serde")]
    pub crowd: FlowOrderCrowd,
}

/// Aggregate Hint-MLWE `FlowCurve` clearing record reconstructed strictly from `> 2/3` `4 kB`
/// [`FlowBatchShare`] partial decryptions (`0` individual orders ever decrypted).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FlowClearedSummary {
    pub venue_id_hex: String,
    pub log_seq: u64,
    pub order_count: u32,
    pub clearing_tick: u8,
    pub matched_lots: u64,
    pub net_excess_demand: i128,
    pub buy_demand_by_tick: Vec<u64>,
    pub sell_supply_by_tick: Vec<u64>,
    /// Lamports that the clearing left to those who are paid for it: the pool's fee and the proposer's ([`FlowFees::pool_fee`] and [`FlowFees::settler_fee`]).
    #[serde(default)]
    pub fee: u64,
    #[serde(default)]
    pub fees: FlowFees,
}

/// What a clearing moved. Buyer fees are set aside separately from the escrows.
/// The residual crossing can contribute additional fees from the venue.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct FlowFees {
    /// Grains that the orders bought beyond what they sold each other, and sold beyond what they bought. One of the two is `0`.
    pub crossed: [u64; 2],
    /// Whether they crossed with resting dark-ladder liquidity, and not with the pool.
    pub ladder: bool,
    /// The authenticated CLOB that covered this residual, if any.
    #[serde(default,skip_serializing_if = "Option::is_none")]
    pub shared_book: Option<String>,
    /// The self-funding venue that they crossed with, by its address in hex, where it paid more than the pool and the dark ladder ([`markets::venue_for_flow_ask`]); the fee that
    /// the venue took of the crossing, `κG + κ'R` of what moved; and what of that fee came back to the batch. The rest is the venue's shares' and its two pots'.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub venue: Option<String>,
    #[serde(default)]
    pub venue_fee: u64,
    #[serde(default)]
    pub venue_back: u64,
    /// What the account gave for them, and what it was paid: lamports for tokens where grains were bought, tokens for lamports where they were sold.
    pub gave: u64,
    pub paid: u64,
    /// Of `paid`, what the orders' notes hold: the grains at the batch's price.
    pub owed: u64,
    /// Lamports that the pool's fee took (`Pool::fees`), and tokens that its mint withheld (`Pool::withheld`).
    pub pool_fee: u64,
    pub withheld: u64,
    /// Total lamports credited to Ledger::fees, including the clearing fee.
    pub settler_fee: u64,
    /// Of settler_fee, the amount funded by the third outputs of order spends.
    #[serde(default)]
    pub clearing_fee: u64,
    /// What the venue's reserve gained in lamports and in tokens (`paid - owed` in the one that was paid; below zero where it gave), and what it holds after.
    pub reserve_gain: [i64; 2],
    pub reserve: [u64; 2],
    /// Of `paid`, what is neither the notes' nor the reserve's: `0`, but in an account whose legs L1 follows, which keeps no reserve. There what the venue
    /// paid beyond the batch's price stays in the account and is nobody's.
    pub unclaimed: u64,
}

impl FlowClearedSummary {
    /// The clearing as a page is shown it: what it took, and where the ledger has each part ([`FlowFees`]).
    pub fn view(&self) -> Value {
        let x = &self.fees;
        json!({
            "venue": self.venue_id_hex, "seq": dec(self.log_seq), "orders": self.order_count, "tick": self.clearing_tick, "lots": dec(self.matched_lots), "fee": dec(self.fee),
            "crossedIn": dec(x.crossed[0]), "crossedOut": dec(x.crossed[1]), "ladder": x.ladder, "gave": dec(x.gave), "paid": dec(x.paid), "owed": dec(x.owed),
            "poolFee": dec(x.pool_fee), "withheld": dec(x.withheld), "settlerFee": dec(x.settler_fee), "clearingFee": dec(x.clearing_fee),
            "sharedBook": x.shared_book, "selfFundingVenue": x.venue, "venueFee": dec(x.venue_fee), "venueBack": dec(x.venue_back),
            "reserveGain": x.reserve_gain.map(|n| n.to_string()), "reserve": x.reserve.map(dec), "unclaimed": dec(x.unclaimed),
        })
    }

    pub fn from_excess_demand(curve: &AggregateExcessDemand, order_count: u32) -> Self {
        let tick = clearing_tick(curve);
        let at = usize::from(tick);
        FlowClearedSummary {
            venue_id_hex: hex::encode(curve.venue_id),
            log_seq: curve.log_seq,
            order_count,
            clearing_tick: tick,
            matched_lots: curve.clearable_volume_at(at),
            net_excess_demand: curve.excess_demand_at(at),
            buy_demand_by_tick: curve.buy_demand_by_tick.to_vec(),
            sell_supply_by_tick: curve.sell_supply_by_tick.to_vec(),
            fee: 0,
            fees: FlowFees::default(),
        }
    }

    /// Summary from any authenticated [`OpenedFlow`]: in zero-leak price-only mode, `buy_demand_by_tick`
    /// and `sell_supply_by_tick` remain empty (zero off-tick demand numbers published). As in
    /// [`Self::from_excess_demand`], `fee` and `fees` are populated by `Draft::pay_flow`.
    pub fn from_opened(opened: &OpenedFlow, order_count: u32) -> Self {
        if let Some(curve) = opened.demand_opt() {
            return Self::from_excess_demand(curve, order_count);
        }
        let cert = opened.zero_leak_cert().expect("zero-leak opened flow carries cert");
        FlowClearedSummary {
            venue_id_hex: hex::encode(cert.venue_id),
            log_seq: cert.log_seq,
            order_count,
            clearing_tick: cert.outcome.tick,
            matched_lots: cert.outcome.matched_lots,
            net_excess_demand: 0,
            buy_demand_by_tick: Vec::new(),
            sell_supply_by_tick: Vec::new(),
            fee: 0,
            fees: FlowFees::default(),
        }
    }
}

/// A clearing as everybody sees it: aggregate `FlowCurve` excess-demand reconstruction (`0` individual orders
/// decrypted), how many escrowed orders settled, and any resting intents left out.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Cleared {
    pub seq: u64,
    pub sell: bool,
    pub amount: u64,
    pub paid: u64,
    pub fee: u64,
    pub rate: [u64; 4],
    pub filled: usize,
    pub passed: Vec<Hash>,
    pub left_out: Vec<Hash>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub flow_curve: Option<FlowClearedSummary>,
}

impl DeskState {
    pub fn genesis(env: &Env, m: &NetworkManifest) -> Result<Self, String> {
        let ledger = m.genesis_ledger()?;
        let (pool, notes) = match (&env.pool, &m.genesis_pool) {
            (Some(p), Some(g)) => (
                Some(Pool { lamports: g.pool_lamports, tokens: g.pool_tokens, fees: 0, withheld: 0 }),
                Some(Arc::new(Shielded::new(p.shielded, env.inst, p.notes, 0))),
            ),
            _ => (None, None),
        };
        let s = DeskState { launchpad: Arc::default(), seq: 0, inbox_chain: [0; 32], tip: Tip::GENESIS, trail: [0; 32], made: wide(&env.inst), ledger, pool, proved_pool: env.pool.as_ref().and_then(|p| p.proved).map(|p| p.begins), notes, leaves: Arc::default(), spent: Arc::default(), records: BatchNotes::default(), admitted: BTreeSet::new(), agents: BTreeMap::new(), brains: BTreeMap::new(), svm: crate::config::held(&m.genesis_accounts)?, programs: Deployments::default(), children: BTreeMap::new(), below: BTreeMap::new(), contracts: BTreeMap::new(), kernel_contracts: BTreeMap::new(), proven_contracts: BTreeMap::new(), cells: BTreeMap::new(), window: vec![], opened_notes: BTreeSet::new(), cleared: None, seats: Seats::default(), epoch_keys: BTreeMap::new(), sealed: BTreeMap::new(), consumed_inbox: BTreeMap::new(), names: Arc::new(Names::new(&env.inst, &env.bound_names)), studio: Arc::new(names::studio()), doors: env.doors.as_ref().map(Doors::new).transpose()?.map(Arc::new), markets: None };
        let s = DeskState { markets: env.markets.as_ref().zip(m.genesis_markets.as_ref()).map(|(e, c)| Markets::genesis(e, c)).transpose()?, ..s };
        let cohort = m.genesis_markets.as_ref().map(|c| c.cohort()).transpose()?.flatten();
        let s = DeskState {
            agents: m.genesis_agent.iter().map(|g| g.first()).collect::<Result<_, _>>()?,
            kernel_contracts: cohort.into_iter().map(|g| g.contract).collect(),
            ..s
        };
        s.holds(env)?;
        Ok(s)
    }

    /// The ledger's accounts of the pool and the notes, and those with data, are under what this state has of them.
    fn holds(&self, env: &Env) -> Result<(), String> {
        self.launchpad.check(env, &self.ledger)?;
        let with_data = self.ledger.accounts().filter_map(|(k, a)| match a {
            Account::Svm { token: None, data, .. } if *data != wide(&EMPTY_DATA) => Some((address_of(k), *data)),
            _ => None,
        });
        if !with_data.eq(sorted(&self.svm)) {
            return Err("the data of an account is not the ledger's".into());
        }
        self.has_programs()?;
        if self.names.v2.setup.as_ref().is_some_and(|s| s.authority != env.naming_authority)
            || self.names.v2.check_manifest_pins(&env.directory_pins).is_err()
            || self.doors.is_some() != env.doors.is_some() || self.studio.key != names::studio().key || !names::held_by(&self.names, &self.studio, &self.ledger, &env.bound_names) {
            return Err("the directory of names, the studio or the doors are not the ledger's".into());
        }
        if let (Some(e), Some(d)) = (&env.doors, &self.doors) {
            let b = &e.bound;
            let ok = self.ledger.get(&b.account).and_then(Account::as_vk).is_some_and(|v| {
                v.vk == wide(&b.key.bound_vk()) && v.commitment == wide(&d.leg_commitment(b))
            });
            if !ok {
                return Err("the bound credential door account is not the ledger's".into());
            }
        }
        if env.solana.is_some() {
            for n in 0..child::MOST {
                let c = env.child(n)?;
                match self.children.get(&n) {
                    Some(k) => k.holds(&c, &self.ledger)?,
                    None if self.ledger.get(&c.key).and_then(Account::as_vk).is_some_and(|a| a.commitment != wide(&Kept::new().ledger.root())) => {
                        return Err("a child that has settled, without its state".into());
                    }
                    None => {}
                }
            }
        } else if !self.children.is_empty() {
            return Err("children of a ledger that has none".into());
        }
        match &env.below {
            Some(code) => below::Kept::hold(&self.below, &self.ledger, code)?,
            None if self.below.is_empty() => {}
            None => return Err("ledgers below in a network that has none".into()),
        }
        let is = |(k, (t, c)): (&Root, &(bounty::Terms, Contract))| {
            self.ledger.get(k).and_then(Account::as_vk).is_some_and(|v| v.vk == wide(&vk_of(&VkDesc::Bounty(*t))) && v.commitment == wide(&short(&c.commitment())))
        };
        if !self.contracts.iter().all(is) {
            return Err("a contract is not the ledger's".into());
        }
        let is_kernel = |(k, (t, c)): (&Root, &(KernelTerms, KernelContract))| {
            c.commitment(t).ok().is_some_and(|com| {
                self.ledger.get(k).and_then(Account::as_vk).is_some_and(|v| {
                    (v.vk == wide(&vk_of(&VkDesc::KernelBounty(*t))) && v.commitment == wide(&short(&com)))
                        || crate::kernel_bounty_proved::holds(t, c, v)
                })
            })
        };
        if !self.kernel_contracts.iter().all(is_kernel) {
            return Err("a kernel contract is not the ledger's".into());
        }
        if !self.proven_contracts.iter().all(|(k, c)| self.ledger.get(k).and_then(Account::as_vk).is_some_and(|v| v.vk == wide(&c.vk()) && v.commitment == wide(&c.held.commitment()))) {
            return Err("a contract that proofs move is not the ledger's".into());
        }
        let is = |(k, c): (&Root, &Evolving)| {
            self.ledger.get(k).and_then(Account::as_vk).is_some_and(|v| v.vk == wide(&vk_of(&VkDesc::Agile(Box::new(c.terms.clone())))) && v.commitment == wide(&short(&c.held.commitment())))
        };
        if !self.cells.iter().all(is) {
            return Err("an account with a verifier is not the ledger's".into());
        }
        let is = |(k, a): (&Root, &AgentKept)| {
            if let Mind::Vk(pin) = &a.agent.mind && env.proved {
                if env.world.agents.brain_shape.is_none() || agent::provable(&a.terms, &a.agent.mind, self.brains.get(pin).map(AsRef::as_ref)).is_err() {
                    return false;
                }
            }
            self.ledger.get(k).and_then(Account::as_vk).is_some_and(|v| v.vk == wide(&short(&agent_vk(&a.terms, env.world.agents.shape_of(&a.agent.mind)))) && v.commitment == wide(&short(&a.agent.commitment())))
        };
        if !self.agents.iter().all(is) {
            return Err("an agent is not the ledger's".into());
        }
        match (&env.markets, &self.markets) {
            (Some(e), Some(m)) => m.holds(e, &self.ledger)?,
            (None, None) => {}
            _ => return Err("venues that the network does not have, or a state without them".into()),
        }
        let Some(p) = &env.pool else { return Ok(()) };
        let at = |k: &Root| self.ledger.get(k).and_then(Account::as_vk).map(|v| v.commitment);
        if at(&p.pool) != self.pool.map(|x| wide(&x.commitment())) || at(&p.notes) != self.notes.as_ref().map(|x| wide(&x.commitment())) {
            return Err("the pool or the notes are not the ledger's".into());
        }
        if p.proved.map(|e| at(&e.at)) != self.proved_pool.map(|x| Some(wide(&x.commitment()))) {
            return Err("the pool of one-time keys is not the ledger's".into());
        }
        Ok(())
    }

    /// The doors as they are open now.
    fn open_doors(&self, env: &Env) -> Vec<OpenDoor> {
        self.doors.as_ref().zip(env.doors.as_ref()).map_or(vec![], |(d, e)| d.open(e))
    }

    /// Whoever checks legs of Ethereum-state accounts has their circuits, and the doors as they are now beside those that were open before in this batch ([`knows`]). Its claims are checked once more when it is
    /// whole, and the issuer may have spoken after the first of them. An action itself is held to the doors of its moment ([`Work::act`]).
    fn shown_to(&self, env: &mut Env) {
        let says = |d: &OpenDoor| (d.era, d.heartbeats.iter().map(|h| h.heartbeat_digest).collect::<Vec<_>>());
        for d in self.open_doors(env) {
            let seen = env.world.doors.entry(d.venue.digest()).or_default();
            if seen.last().is_none_or(|l| says(l) != says(&d)) {
                seen.push(d);
            }
        }
    }

    /// The Solana account at `k`, where `ledger` is the one this state goes with: `None` where nothing is.
    pub(crate) fn image(&self, ledger: &Ledger, k: &[u8; 32]) -> Result<Option<AccountInfoSnapshot>, String> {
        let of = |lamports, owner, data| Some(AccountInfoSnapshot { pubkey: *k, lamports, owner, executable: false, data });
        match ledger.get(&key_of(k)) {
            None => Ok(None),
            Some(Account::Svm { lamports, token: None, .. }) => {
                Ok(self.svm.get(k).map_or_else(|| of(*lamports, SYSTEM_PROGRAM_ID, vec![]), |h| of(*lamports, h.owner, h.data.clone())))
            }
            Some(_) => Err("an account of a key, or of tokens, which a message does not move here".into()),
        }
    }

    /// The shielded account's nullifiers, one bucket for each epoch from `from` to `to`, or to the account's own where that comes first.
    pub fn buckets(&self, from: u64, to: u64) -> Result<Vec<Bucket>, String> {
        let n = self.notes.as_ref().ok_or("no shielded account")?;
        let to = to.min(n.epoch());
        if from < n.first_epoch() || from > to {
            return Err(format!("the account's epochs are {} to {}", n.first_epoch(), n.epoch()));
        }
        // They are in the order of their epochs.
        let at = |e: u64| self.spent.partition_point(|x| x.1 < e);
        let mut spent = self.spent.iter().skip(at(from)).peekable();
        Ok((from..=to).map(|e| {
            let mut bucket = Bucket::new();
            while let Some((nf, _)) = spent.next_if(|x| x.1 == e) {
                bucket.push(*nf);
            }
            bucket
        }).collect())
    }

    /// Where the next batch settles, whose block is in `slot`; none in a slot that is not a later one.
    pub fn place(&self, env: &Env, slot: u64) -> Option<Place> {
        Some(Place { instance: env.instance, epoch: env.shares.epoch_of(self.seq), seq: self.seq, inbox_chain: self.inbox_chain, tip: self.tip.block(slot)?, trail: self.trail })
    }

    /// Compare every field of `self` and `other` — including all off-ledger side state
    /// not committed by `Header` or `After` on non-checkpoint batches. Compares `ledger`
    /// by commitment, `Arc`-shared persistent structures (`NoteLog`, `Seats`, `Names`,
    /// `Studio`, `Doors`) by `Arc::ptr_eq` or digest without serializing the ledger, and
    /// flat side-car maps directly. Exhaustive field destructuring ensures any new
    /// `DeskState` field must be accounted for here.
    pub(crate) fn same_side_state(&self, other: &Self, env: &Env) -> Result<(), &'static str> {
        let Self {
            seq, inbox_chain, tip, trail, made, ledger,
            pool, proved_pool, notes, leaves, spent, records, launchpad,
            admitted, agents, brains, svm, programs, names, studio, doors,
            children, below, contracts, kernel_contracts, proven_contracts,
            cells,
            window, opened_notes, cleared,
            markets, seats, epoch_keys, sealed, consumed_inbox,
        } = self;
        if !Arc::ptr_eq(launchpad, &other.launchpad) && launchpad != &other.launchpad { return Err("launchpad"); }
        if seq != &other.seq { return Err("seq"); }
        if inbox_chain != &other.inbox_chain { return Err("inbox_chain"); }
        if tip != &other.tip { return Err("tip"); }
        if trail != &other.trail { return Err("trail"); }
        if made != &other.made { return Err("made"); }
        if ledger.commitment() != other.ledger.commitment() { return Err("ledger"); }
        if pool != &other.pool { return Err("pool"); }
        if proved_pool != &other.proved_pool { return Err("proved_pool"); }
        let same_notes = match (notes, &other.notes) {
            (None, None) => true,
            (Some(a), Some(b)) => Arc::ptr_eq(a, b) || (
                a.commitment() == b.commitment()
                && a.note_root() == b.note_root()
                && a.epoch() == b.epoch()
                && a.nullifiers().depth() == b.nullifiers().depth()
                && a.nullifiers().next() == b.nullifiers().next()
                && a.anchors() == b.anchors()
                && a.reserve() == b.reserve()
                && a.pending() == b.pending()
            ),
            _ => false,
        };
        if !same_notes { return Err("notes"); }
        if !(Arc::ptr_eq(leaves, &other.leaves) || leaves == &other.leaves) { return Err("leaves"); }
        if !(Arc::ptr_eq(spent, &other.spent) || spent == &other.spent) { return Err("spent"); }
        if records != &other.records { return Err("records"); }
        if admitted != &other.admitted { return Err("admitted"); }
        if agents != &other.agents { return Err("agents"); }
        if brains.len() != other.brains.len()
            || !brains.iter().zip(&other.brains).all(|((k1, v1), (k2, v2))| k1 == k2 && (Arc::ptr_eq(v1, v2) || v1.parts() == v2.parts()))
        {
            return Err("brains");
        }
        if svm != &other.svm { return Err("svm"); }
        if !Arc::ptr_eq(programs, &other.programs) && !programs.iter().map(|(k, p)| (k, &p.elf)).eq(other.programs.iter().map(|(k, p)| (k, &p.elf))) {
            return Err("programs");
        }
        if !(Arc::ptr_eq(names, &other.names)
            || (names.uploads == other.names.uploads && names.v2.machine.commitment() == other.names.v2.machine.commitment()))
        {
            return Err("names");
        }
        if !(Arc::ptr_eq(studio, &other.studio)
            || studio.state().commitment() == other.studio.state().commitment())
        {
            return Err("studio");
        }
        let same_doors = match (doors, &other.doors) {
            (None, None) => true,
            (Some(a), Some(b)) => Arc::ptr_eq(a, b)
                || env.doors.as_ref().is_some_and(|e| a.digest(e) == b.digest(e)),
            _ => false,
        };
        if !same_doors { return Err("doors"); }
        if children.len() != other.children.len()
            || !children.iter().zip(&other.children).all(|((k1, v1), (k2, v2))| {
                k1 == k2 && v1.batches == v2.batches && v1.ledger.commitment() == v2.ledger.commitment() && v1.svm == v2.svm
            })
        {
            return Err("children");
        }
        if below != &other.below { return Err("below"); }
        if contracts != &other.contracts { return Err("contracts"); }
        if kernel_contracts != &other.kernel_contracts { return Err("kernel_contracts"); }
        if proven_contracts != &other.proven_contracts { return Err("proven_contracts"); }
        if cells != &other.cells { return Err("cells"); }
        if window != &other.window { return Err("window"); }
        if opened_notes != &other.opened_notes { return Err("opened_notes"); }
        if cleared != &other.cleared { return Err("cleared"); }
        if markets != &other.markets { return Err("markets"); }
        if !seats.same_as(&other.seats) { return Err("seats"); }
        if epoch_keys != &other.epoch_keys { return Err("epoch_keys"); }
        if sealed != &other.sealed { return Err("sealed"); }
        if consumed_inbox != &other.consumed_inbox { return Err("consumed_inbox"); }
        Ok(())
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = BinWriter::new();
        w.u64(self.seq);
        w.fixed(&self.inbox_chain);
        w.fixed(&self.tip.to_bytes());
        w.fixed(&self.trail);
        w.fixed(&self.made);
        w.bytes(&self.ledger.to_snapshot_bytes());
        let a_pool = |w: &mut BinWriter, p: &Pool| [p.lamports, p.tokens, p.fees, p.withheld].into_iter().for_each(|v| w.u64(v));
        w.opt(self.pool.as_ref(), a_pool);
        w.opt(self.notes.as_ref(), |w, n| {
            w.u64(n.epoch());
            w.bytes(n.anchors().as_flattened());
            w.u32((self.leaves.len() * 32) as u32);
            for cm in self.leaves.iter() {
                w.fixed(cm);
            }
            w.u32(self.spent.len() as u32);
            for (nf, epoch) in self.spent.iter() {
                w.fixed(nf);
                w.u64(*epoch);
            }
            // A reserve is written where there is one, and the count's high bit says so: a state without one has the bytes it had before there was such a thing.
            let reserve = n.reserve();
            // So are the notes of opened sums, by the bit below.
            let opened = if self.opened_notes.is_empty() { 0 } else { 1 << 30 };
            w.u32(n.pending().len() as u32 | opened | if reserve == [0; 2] { 0 } else { 1 << 31 });
            for (cm, clear) in n.pending() {
                w.fixed(cm);
                w.fixed(&clear.to_bytes());
            }
            if reserve != [0; 2] {
                reserve.into_iter().for_each(|v| w.u64(v));
            }
            if opened != 0 {
                w.u32(self.opened_notes.len() as u32);
                self.opened_notes.iter().flatten().for_each(|n| w.fixed(n));
            }
        });
        w.bytes(&serde_json::to_vec(&self.records).expect("records are JSON"));
        w.u32(self.admitted.len() as u32);
        for (floor, circuit) in &self.admitted {
            w.fixed(floor);
            w.fixed(circuit);
        }
        w.u32(self.agents.len() as u32);
        for (k, a) in &self.agents {
            w.root(k);
            w.bytes(&a.terms.to_bytes());
            w.bytes(&a.agent.to_bytes());
            w.opt(a.last.as_ref(), |w, e| w.bytes(&e.to_bytes()));
        }
        w.u32(self.brains.len() as u32);
        for b in self.brains.values() {
            let (slbc, slrn) = b.parts();
            w.bytes(slbc);
            w.bytes(slrn);
        }
        w.u32(self.svm.len() as u32);
        for (k, h) in &self.svm {
            w.fixed(k);
            h.write(&mut w);
        }
        w.u32(self.children.len() as u32);
        for (n, k) in &self.children {
            w.u32(*n);
            k.write(&mut w);
        }
        below::Kept::write_all(&mut w, &self.below);
        w.u32(self.contracts.len() as u32);
        for (k, (t, c)) in &self.contracts {
            w.root(k);
            write_bounty_terms(&mut w, t);
            write_contract(&mut w, c);
        }
        w.u32(self.kernel_contracts.len() as u32);
        for (k, (t, c)) in &self.kernel_contracts {
            w.root(k);
            write_kernel_bounty_terms(&mut w, t);
            write_kernel_contract(&mut w, c);
        }
        w.u32(self.proven_contracts.len() as u32);
        for (k, c) in &self.proven_contracts {
            w.root(k);
            w.bytes(&c.snapshot());
        }
        self.write_programs(&mut w);
        w.u32(self.cells.len() as u32);
        for (k, c) in &self.cells {
            w.root(k);
            let mut b = Vec::new();
            c.terms.write(&mut b);
            c.held.write(&mut b);
            agile::write_shown(&mut b, c.state.as_deref());
            w.bytes(&b);
        }
        w.bytes(&serde_json::to_vec(&(&self.window, &self.cleared)).expect("a window is JSON"));
        w.u32(self.seats.keys.len() as u32);
        for ((epoch, _), (b, in_time)) in self.seats.keys.iter() {
            w.u64(*epoch);
            w.u8(u8::from(*in_time));
            w.bytes(b);
        }
        w.u32(self.seats.held.len() as u32);
        for (epoch, holders) in self.seats.held.iter() {
            w.u64(*epoch);
            w.u32(holders.len() as u32);
            for h in holders.iter() {
                w.fixed(&h.key);
                w.bytes(h.endpoint.as_bytes());
            }
        }
        w.u32(self.seats.made);
        w.u32(self.seats.slabs.len() as u32);
        for (slab, s) in self.seats.slabs.iter() {
            w.u32(*slab);
            w.u64(s.epoch);
            w.opt(s.enough.as_ref(), |w, at| w.u64(*at));
            w.u8(u8::from(s.made));
            w.u32(s.words.len() as u32);
            s.words.values().for_each(|b| w.bytes(b));
        }
        w.u32(self.seats.given.len() as u32);
        for (slab, n) in &self.seats.given {
            w.u32(*slab);
            w.u32(*n);
        }
        w.u32(self.seats.without.len() as u32);
        for (slab, seats) in &self.seats.without {
            w.u32(*slab);
            w.u32(seats.len() as u32);
            seats.iter().for_each(|i| w.u32(*i));
        }
        w.u32(self.seats.used.len() as u32);
        for (slab, seats) in &self.seats.used {
            w.u32(*slab);
            w.u32(seats.len() as u32);
            seats.iter().for_each(|i| w.u32(*i));
        }
        w.u32(self.seats.steps.len() as u32);
        for ((epoch, member), key) in &self.seats.steps {
            w.u64(*epoch);
            w.u32(*member);
            w.fixed(key);
        }
        // The old next field is a bounded byte string, never these markers.
        if !self.seats.slot_windows.is_empty() {
            w.u32(u32::MAX);
            w.bytes(&serde_json::to_vec(self.seats.slot_windows.as_ref()).expect("slot windows"));
        }
        if !self.seats.fault_bounds.is_empty() || !self.seats.stakes.is_empty() {
            w.u32(u32::MAX - 1);
            w.u32(self.seats.fault_bounds.len() as u32);
            for (&epoch, &f) in &self.seats.fault_bounds {
                w.u64(epoch);
                w.u32(f);
            }
            w.u32(self.seats.stakes.len() as u32);
            for (&epoch, s) in &self.seats.stakes {
                w.u64(epoch);
                w.u32(s.0.len() as u32);
                for &w_stake in &s.0 {
                    w.u64(w_stake);
                }
                w.u64(s.1);
            }
        }
        if !self.epoch_keys.is_empty() || !self.consumed_inbox.is_empty() {
            w.u32(u32::MAX - 2);
            w.u32(self.epoch_keys.len() as u32);
            for d in self.epoch_keys.values() {
                w.bytes(&serde_json::to_vec(d).expect("epoch key descriptor is JSON"));
            }
            w.u32(self.consumed_inbox.len() as u32);
            for rec in self.consumed_inbox.values() {
                w.bytes(&serde_json::to_vec(rec).expect("consumed inbox record is JSON"));
            }
        }
        if !self.seats.windows.is_empty() || !self.seats.windows_over.is_empty() || !self.sealed.is_empty() {
            w.u32(u32::MAX - 3);
            w.u32(self.seats.windows.len() as u32);
            for ((epoch, first_slab), of) in &self.seats.windows {
                w.u64(*epoch);
                w.u32(*first_slab);
                w.u32(of.len() as u32);
                for (member, root) in of {
                    w.u32(*member);
                    w.fixed(root);
                }
            }
            w.u32(self.seats.windows_over.len() as u32);
            for (epoch, last) in &self.seats.windows_over {
                w.u64(*epoch);
                w.u64(*last);
            }
            w.u32(self.sealed.len() as u32);
            for (n, p) in &self.sealed {
                [*n, p.at.0, p.at.1, p.amount, p.taken].iter().for_each(|x| w.u64(*x));
                [&p.back, &p.to, &p.payload].iter().for_each(|x| w.fixed(*x));
                w.bytes(p.piece.as_deref().unwrap_or_default());
            }
        }
        if !self.launchpad.is_empty() {
            w.u32(u32::MAX - 4);
            self.launchpad.write(&mut w);
        }
        w.bytes(&self.names.to_bytes());
        w.bytes(&self.studio.to_bytes());
        w.opt(self.doors.as_ref(), |w, d| w.bytes(&d.to_bytes()));
        w.opt(self.markets.as_ref(), |w, m| m.write(w));
        // At the end, and only where there is one: a state without it has the bytes it had before there was such a thing.
        if let Some(p) = &self.proved_pool {
            a_pool(&mut w, p);
        }
        w.finish()
    }

    /// Read [`Self::to_bytes`]. The ledger is the one its root names, and the pool and the notes are the ledger's.
    pub fn from_bytes(env: &Env, b: &[u8]) -> Result<Self, String> {
        // A state grows with its ledger. What is read here came whole and checked, by its owner's disk or in parts.
        const MOST: usize = u32::MAX as usize;
        let mut r = BinReader::new(b);
        let hashes = |b: &[u8]| b.as_chunks::<32>().0.to_vec();
        let mut read = || {
            let (seq, inbox_chain, tip, trail, made) = (r.u64()?, r.fixed()?, Tip::from_bytes(&r.fixed()?), r.fixed()?, r.fixed()?);
            let ledger = Ledger::from_snapshot_bytes(r.slice(MOST)?)?;
            let a_pool = |r: &mut BinReader<'_>| Some(Pool { lamports: r.u64()?, tokens: r.u64()?, fees: r.u64()?, withheld: r.u64()? });
            let pool = r.opt(a_pool)?;
            let notes = r.opt(|r| {
                let (epoch, anchors, leaves) = (r.u64()?, hashes(r.slice(MOST)?), hashes(r.slice(MOST)?));
                let spent = (0..r.u32()?).map(|_| Some((r.fixed::<32>()?, r.u64()?))).collect::<Option<Vec<_>>>()?;
                let count = r.u32()?;
                let pending = (0..count & 0x3fff_ffff)
                    .map(|_| {
                        let cm = r.fixed::<32>()?;
                        let clear = FlowClear::from_bytes(&r.fixed::<33>()?)?;
                        Some((cm, clear))
                    })
                    .collect::<Option<Vec<_>>>()?;
                let reserve = if count >> 31 == 0 { [0; 2] } else { Some([r.u64()?, r.u64()?]).filter(|x| *x != [0; 2])? };
                let mut opened = BTreeSet::new();
                if count & 1 << 30 != 0 {
                    let n = r.u32()?;
                    for _ in 0..n {
                        // As they are written: in order, and none twice.
                        let x = [r.fixed::<32>()?, r.fixed::<32>()?];
                        (opened.last().is_none_or(|l| *l < x) && opened.insert(x)).then_some(())?;
                    }
                    (n != 0).then_some(())?;
                }
                Some((epoch, anchors, leaves, spent, pending, reserve, opened))
            })?;
            let records = serde_json::from_slice(r.slice(MOST)?).ok()?;
            let admitted = (0..r.u32()?).map(|_| Some((r.fixed()?, r.fixed()?))).collect::<Option<_>>()?;
            let agent = |r: &mut BinReader<'_>| {
                let (terms, agent) = (agent::Terms::from_bytes(r.slice(agent::MOST_TERMS)?)?, Agent::from_bytes(r.slice(MOST_AGENT)?)?);
                Some(AgentKept { terms, agent, last: r.opt(|r| Episode::from_bytes(r.slice(MOST_AGENT)?))? })
            };
            let agents = (0..r.u32()?).map(|_| Some((r.root()?, agent(&mut r)?))).collect::<Option<_>>()?;
            let brain = |r: &mut BinReader<'_>| crate::agent::load_parts(r.vec(agent::brain::MOST_PART)?, r.vec(agent::brain::MOST_BRAIN)?).ok().map(|b| (b.digest(), b));
            let brains = (0..r.u32()?).map(|_| brain(&mut r)).collect::<Option<_>>()?;
            let svm = (0..r.u32()?).map(|_| Some((r.fixed()?, Held::read(&mut r)?))).collect::<Option<_>>()?;
            let children = (0..r.u32()?).map(|_| Some((r.u32()?, Kept::read(&mut r)?))).collect::<Option<_>>()?;
            let below = below::Kept::read_all(&mut r)?;
            let contracts = (0..r.u32()?).map(|_| Some((r.root()?, (read_bounty_terms(&mut r)?, read_contract(&mut r)?)))).collect::<Option<_>>()?;
            let kernel_contracts = (0..r.u32()?).map(|_| Some((r.root()?, (read_kernel_bounty_terms(&mut r)?, read_kernel_contract(&mut r)?)))).collect::<Option<_>>()?;
            let proven_contracts = (0..r.u32()?).map(|_| Some((r.root()?, ProvenContract::restore(r.slice(1 << 18)?)?))).collect::<Option<_>>()?;
            let programs = deployments::read_programs(&mut r)?;
            let cells = (0..r.u32()?)
                .map(|_| {
                    let (k, mut b) = (r.root()?, r.slice(MOST_VERIFIER)?);
                    let c = Evolving { terms: agile::Terms::read(&mut b)?, held: Cell::read(&mut b)?, state: agile::read_shown(&mut b)? };
                    b.is_empty().then_some((k, c))
                })
                .collect::<Option<_>>()?;
            let trades: (Vec<Resting>, Option<Cleared>) = serde_json::from_slice(r.slice(MOST)?).ok()?;
            let seat = |r: &mut BinReader<'_>| {
                let (epoch, in_time, b) = (r.u64()?, r.u8()? == 1, r.vec(1 << 16)?);
                Some(((epoch, decode_registration(&b)?.schedule.member), (Arc::from(b), in_time)))
            };
            let keys = (0..r.u32()?).map(|_| seat(&mut r)).collect::<Option<_>>()?;
            let holder = |r: &mut BinReader<'_>| Some(Holder { key: r.fixed()?, endpoint: String::from_utf8(r.vec(MOST_ENDPOINT)?).ok()? });
            let held = (0..r.u32()?)
                .map(|_| {
                    let epoch = r.u64()?;
                    let n = r.u32()? as usize;
                    if n == 0 || n > MAX_MEMBERS {
                        return None;
                    }
                    Some((epoch, Arc::new((0..n).map(|_| holder(&mut r)).collect::<Option<_>>()?)))
                })
                .collect::<Option<_>>()?;
            let made_slabs = r.u32()?;
            let slab = |r: &mut BinReader<'_>| {
                let (id, epoch, enough, made) = (r.u32()?, r.u64()?, r.opt(BinReader::u64)?, r.u8()?);
                let word = |r: &mut BinReader<'_>| r.vec(256).and_then(|b| Some((SlabKeys::from_bytes(&b)?.member, b)));
                (made <= 1).then_some(())?;
                Some((id, Arc::new(Slab { epoch, enough, made: made == 1, words: (0..r.u32()?).map(|_| word(r)).collect::<Option<_>>()? })))
            };
            let slabs = (0..r.u32()?).map(|_| slab(&mut r)).collect::<Option<_>>()?;
            let given = (0..r.u32()?).map(|_| Some((r.u32()?, r.u32()?))).collect::<Option<_>>()?;
            let dropped = |r: &mut BinReader<'_>| Some((r.u32()?, (0..r.u32()?.min(MAX_MEMBERS as u32 + 1)).map(|_| r.u32()).collect::<Option<BTreeSet<u32>>>()?));
            let without = (0..r.u32()?).map(|_| dropped(&mut r)).collect::<Option<_>>()?;
            let tickets = |r: &mut BinReader<'_>| Some((r.u32()?, (0..r.u32()?.min(1 << 20)).map(|_| r.u32()).collect::<Option<BTreeSet<u32>>>()?));
            let used = (0..r.u32()?).map(|_| tickets(&mut r)).collect::<Option<_>>()?;
            let steps = (0..r.u32()?).map(|_| Some(((r.u64()?, r.u32()?), r.fixed()?))).collect::<Option<_>>()?;
            let slot_windows = if r.0.starts_with(&u32::MAX.to_le_bytes()) {
                r.u32()?;
                let plans: Vec<crate::slots::windows::Plan> = serde_json::from_slice(r.slice(1 << 20)?).ok()?;
                if plans.len() > 3 || !plans.windows(2).all(|p| p[0].id.checked_add(1) == Some(p[1].id)) { return None; }
                Arc::new(plans)
            } else { Arc::default() };
            let (fault_bounds, stakes) = if r.0.starts_with(&(u32::MAX - 1).to_le_bytes()) {
                r.u32()?;
                let fault_bounds = (0..r.u32()?).map(|_| Some((r.u64()?, r.u32()?))).collect::<Option<_>>()?;
                let stakes = (0..r.u32()?)
                    .map(|_| {
                        let epoch = r.u64()?;
                        let n = r.u32()? as usize;
                        if n > MAX_MEMBERS {
                            return None;
                        }
                        let active = (0..n).map(|_| r.u64()).collect::<Option<Vec<u64>>>()?;
                        let passive = r.u64()?;
                        Some((epoch, Arc::new((active, passive))))
                    })
                    .collect::<Option<_>>()?;
                (fault_bounds, stakes)
            } else {
                (BTreeMap::new(), BTreeMap::new())
            };
            let mut seats = Seats { slot_windows, keys: Arc::new(keys), held: Arc::new(held), slabs: Arc::new(slabs), made: made_slabs, given, without, used, steps, windows: BTreeMap::new(), windows_over: BTreeMap::new(), fault_bounds, stakes };
            let (epoch_keys, consumed_inbox) = if r.0.starts_with(&(u32::MAX - 2).to_le_bytes()) {
                r.u32()?;
                let n_keys = r.u32()? as usize;
                if n_keys > crate::l1::clean::MAX_PERSISTED_EPOCH_KEYS {
                    return None;
                }
                let epoch_keys: BTreeMap<u64, crate::l1::clean::EpochKeyDescriptor> = (0..n_keys)
                    .map(|_| {
                        let d: crate::l1::clean::EpochKeyDescriptor = serde_json::from_slice(r.slice(MOST)?).ok()?;
                        (d.vault() == env.instance && d.key_hash().is_ok()).then_some((d.epoch(), d))
                    })
                    .collect::<Option<_>>()?;
                let n_recs = r.u32()? as usize;
                if n_recs > crate::l1::clean::MAX_PERSISTED_CONSUMED_INBOX {
                    return None;
                }
                let consumed_inbox: BTreeMap<u64, crate::l1::clean::ConsumedInboxRecord> = (0..n_recs)
                    .map(|_| {
                        let rec: crate::l1::clean::ConsumedInboxRecord = serde_json::from_slice(r.slice(MOST)?).ok()?;
                        (rec.payload.len() <= dsig_solana_wire::bridge_vault::MAX_INBOX_V3_PAYLOAD).then_some((rec.seq, rec))
                    })
                    .collect::<Option<_>>()?;
                (epoch_keys, consumed_inbox)
            } else {
                (BTreeMap::new(), BTreeMap::new())
            };
            let mut sealed = BTreeMap::new();
            if r.0.starts_with(&(u32::MAX - 3).to_le_bytes()) {
                r.u32()?;
                let roots = |r: &mut BinReader<'_>| {
                    let (epoch, first_slab, n) = (r.u64()?, r.u32()?, r.u32()?);
                    let of = (0..n.min(MAX_MEMBERS as u32 + 1)).map(|_| Some((r.u32()?, r.fixed()?))).collect::<Option<_>>()?;
                    Some(((epoch, first_slab), of))
                };
                seats.windows = (0..r.u32()?).map(|_| roots(&mut r)).collect::<Option<_>>()?;
                seats.windows_over = (0..r.u32()?).map(|_| Some((r.u64()?, r.u64()?))).collect::<Option<_>>()?;
                let pending = |r: &mut BinReader<'_>| {
                    let (n, at, amount, taken) = (r.u64()?, (r.u64()?, r.u64()?), r.u64()?, r.u64()?);
                    Some((n, Pending { at, amount, back: r.fixed()?, to: r.fixed()?, payload: r.fixed()?, taken, piece: Some(r.slice(MOST)?.to_vec()).filter(|p| !p.is_empty()) }))
                };
                sealed = (0..r.u32()?).map(|_| pending(&mut r)).collect::<Option<BTreeMap<_, _>>>()?;
            }
            let launchpad = if r.0.starts_with(&(u32::MAX - 4).to_le_bytes()) {
                r.u32()?;
                Arc::new(launchpad::Directory::read(&mut r)?)
            } else {
                Arc::default()
            };
            let names = Arc::new(Names::from_bytes(&env.inst, r.slice(MOST)?, &env.bound_names)?);
            let studio = Arc::new(Studio::from_bytes(r.slice(MOST)?)?);
            let leaves = notes.as_ref().map_or(&[][..], |n| &n.2);
            let doors = r.opt(|r| Doors::from_bytes(env.doors.as_ref()?, r.slice(MOST)?).map(Arc::new))?;
            // The optional funded clearing ends the markets encoding. Bound
            // that reader before it can consume the proved pool's four words
            // as a clearing when the two kinds of accounts coexist.
            let proved_pool = if env.pool.as_ref().is_some_and(|p| p.proved.is_some()) {
                let (prefix, trailer) = r.0.split_at_checked(r.0.len().checked_sub(4 * 8)?)?;
                r.0 = prefix;
                Some(a_pool(&mut BinReader::new(trailer))?)
            } else {
                None
            };
            let markets = r.opt(|r| Markets::read(env.markets.as_ref()?, r))?;
            let pool = (pool, proved_pool);
            r.is_empty().then_some((seq, inbox_chain, tip, trail, made, ledger, pool, notes, records, admitted, agents, brains, svm, children, below, contracts, (kernel_contracts, proven_contracts), programs, cells, trades, seats, (epoch_keys, sealed), consumed_inbox, launchpad, names, studio, doors, markets))
        };
        let (seq, inbox_chain, tip, trail, made, ledger, (pool, proved_pool), parts, records, admitted, agents, brains, svm, children, below, contracts, (kernel_contracts, proven_contracts), programs, cells, (window, cleared), seats, (epoch_keys, sealed), consumed_inbox, launchpad, names, studio, doors, markets) = read().ok_or("not a state")?;
        let mut s = DeskState { seq, inbox_chain, tip, trail, made, ledger, pool, proved_pool, notes: None, leaves: Arc::default(), spent: Arc::default(), records, admitted, agents, brains, svm, programs, children, below, contracts, kernel_contracts, proven_contracts, cells, window, opened_notes: BTreeSet::new(), cleared, seats, epoch_keys, sealed, consumed_inbox, launchpad, names, studio, doors, markets };
        if let (Some((epoch, anchors, leaves, spent, pending, reserve, opened)), Some(p)) = (parts, &env.pool) {
            if epoch > p.shielded.epoch(s.ledger.slot) {
                return Err("shielded epoch exceeds ledger slot".into());
            }
            s.opened_notes = opened;
            let mut sh = Shielded::restore(p.shielded, env.inst, p.notes, 0, &leaves, anchors, &spent, epoch)?;
            let mut p_map = BTreeMap::new();
            for (cm, clear) in pending {
                if cm == [0; 32] || !clear.well_formed() || p_map.insert(cm, clear).is_some() {
                    return Err("not a state".into());
                }
            }
            sh.restore_pending(p_map);
            sh.restore_reserve(reserve);
            s.notes = Some(Arc::new(sh));
            (s.leaves, s.spent) = (Arc::new(leaves.into()), Arc::new(spent.into()));
        }
        s.holds(env)?;
        Ok(s)
    }
}

/// The addresses and digests of `svm`, in the order of the ledger's keys, whose first word is little-endian.
fn sorted(svm: &BTreeMap<[u8; 32], Held>) -> impl Iterator<Item = ([u8; 32], Digest)> {
    let by_key: BTreeMap<Root, _> = svm.iter().map(|(k, h)| (key_of(k), (*k, wide(&h.digest())))).collect();
    by_key.into_values()
}

// --- What a proposer adds to the sealed orders ---

/// An entry of L1's queue with what it brings, of which L1's chain of entries has the digest: a call's message; an account's owner, and then its
/// data; nothing with lamports alone.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    pub of: Deposit,
    pub brings: Vec<u8>,
}

/// The entry `d` of L1's queue as a batch has it: one that brings a message is lamports for whoever posted it, also where it is none, and only the state knows of the message ([`Work::take_in`]). The batch's
/// proof is of this.
pub(crate) fn as_taken(d: &Deposit) -> Deposit {
    if d.kind == KIND_SEAL { Deposit::value_back(d.amount, d.to, d.back) } else { d.clone() }
}

impl Entry {
    /// Whether it may be sealed to the members' keys of a window. An upload of the directory comes under the same kind and is open.
    pub(crate) fn is_sealed(&self) -> bool {
        self.of.kind == KIND_SEAL && !is_forced(&self.brings)
    }

    fn epoch_digest(&self) -> Option<Hash> {
        if self.of.kind != KIND_SEAL { return None; }
        let digest = HostKeccak256.keccak256_slices(&[b"SSQPLD01", &self.brings]);
        (dsig_solana_wire::claim_run::dg(&digest) == self.of.what).then_some(digest)
    }

    /// [`Deposit::to_bytes`], and then what it brings.
    pub fn to_bytes(&self) -> Vec<u8> {
        [self.of.to_bytes(), self.brings.clone()].concat()
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let (of, brings) = b.split_first_chunk()?;
        Some(Entry { of: Deposit::from_bytes(of), brings: brings.to_vec() })
    }

    /// The account that entry number `index` brings.
    fn held(&self, index: u64) -> Option<Held> {
        let (owner, data) = self.brings.split_first_chunk()?;
        Some(Held { owner: *owner, data: data.to_vec(), mark: index }).filter(|h| h.digest() == self.of.what)
    }
}

/// An action of a batch, with the randomness that a faucet's payment is made with.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PublicItem {
    pub action: MempoolAction,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub seed_hex: Option<String>,
    /// The signature of the operator's own key by which the faucet or the house pays ([`Draft::item`]). With it whoever makes the batch checks this payment as every other.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub paid_hex: Option<String>,
}

/// Count the same compact JSON bytes that go into the public part without
/// allocating a second buffer for a potentially large item.
fn item_size(item: &PublicItem) -> Result<usize, String> {
    json_size(item)
}

pub(crate) fn json_size(item: &impl Serialize) -> Result<usize, String> {
    struct Count(usize);

    impl io::Write for Count {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            self.0 += bytes.len();
            Ok(bytes.len())
        }

        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    let mut count = Count(0);
    serde_json::to_writer(&mut count, item).map_err(why)?;
    Ok(count.0)
}

impl From<MempoolAction> for PublicItem {
    fn from(action: MempoolAction) -> Self {
        PublicItem { action, seed_hex: None, paid_hex: None }
    }
}

/// What an item has beside its action.
#[derive(Clone, Default)]
struct Beside {
    seed: Option<[u8; 32]>,
    paid: Option<[u8; 64]>,
    spend: Option<Box<Spend>>,
    merge: Option<Box<Consolidation>>,
    payword: Option<Box<PayWordSettlement>>,
}

impl Beside {
    /// The same proof supplies the cancellation lookup and both trials.
    fn read(action: &MempoolAction) -> Result<Self, String> {
        let mut b = Self::default();
        match action {
            MempoolAction::Launchpad { request } => {
                if let Some(x) = request.pays() {
                    b.spend = Some(Box::new(Spend::from_bytes(&unhex("a spend", &x.spend_wire_hex)?).ok_or("not a spend")?));
                }
            }
            MempoolAction::ShieldedExit { spend_wire_hex: x, .. } | MempoolAction::ShieldedTokensOut { spend_wire_hex: x, .. } | MempoolAction::ShieldedRenew { spend_wire_hex: x, .. } | MempoolAction::PayWordOpen { spend_wire_hex: x, .. } => {
                b.spend = Some(Box::new(Spend::from_bytes(&unhex("a spend", x)?).ok_or("not a spend")?));
            }
            MempoolAction::PayWordSettle { settlement_wire_hex: x, .. } => {
                b.payword = Some(Box::new(PayWordSettlement::from_bytes(&unhex("a PayWord settlement", x)?).ok_or("not a PayWord settlement")?));
            }
            MempoolAction::ShieldedConsolidate { consolidation_wire_hex: x, .. } => {
                b.merge = Some(Box::new(Consolidation::from_bytes(&unhex("a consolidation", x)?).ok_or("not a consolidation")?));
            }
            _ => {}
        }
        Ok(b)
    }
}

/// A payment of the faucet, before its signature.
struct FaucetPays {
    notes: Vec<DrgPool5Note>,
    records: Vec<ShieldedRecordWire>,
    nonce: u64,
    keys: Vec<Root>,
    salt: Root,
    leg: StepLeg,
    /// What the faucet's key signs.
    digest: Digest,
}

mod public_part;
pub use public_part::PublicPart;
pub(crate) use public_part::PublicView;
#[cfg(test)]
pub(crate) use public_part::PUBLIC_READS;

// --- Blind orders ---

/// Lamports a sealed order pays: its bytes and the trace bits it asks for, a margin and the tip.
pub fn blind_fee(prices: &Prices, ciphertext: usize, bits: u64, tip: u64) -> Option<u64> {
    sealed_fee(prices, ciphertext, bits, tip).filter(|n| *n < LIMIT)
}

pub use solana_squared_book::book::{FeeMeter, Unsealed};

/// Lamports of fees from which on a batch draws them: a settlement costs its settler about as much, with the rent of the record of its exits
/// ([`crate::purse::PurseToml::settle_lamports`]), and a smaller exit would hardly pay for its own.
pub const DRAW_FROM: u64 = 2_000_000;

impl Env {
    /// Lamports of fees that the batch after `l` draws, for whoever settles it: all there are, from [`DRAW_FROM`] on. It follows from the ledger alone, so every node makes the same batch.
    pub fn draws(&self, l: &Ledger) -> u64 {
        if self.drawable && l.fees >= DRAW_FROM && l.fees <= l.vault && l.fees < LIMIT { l.fees } else { 0 }
    }

}

/// The trace bits of a transfer with `legs` accounts and `exits` payments out.
pub fn transfer_bits(legs: usize, exits: usize) -> u64 {
    trace_bits((legs + exits + 2) as u64, 0)
}

/// The state an account is made with that a key alone signs for.
pub const PLAIN: Root = [1, 0, 0, 0];

/// The account an Ed25519 key pays for a sealed order from: the one that it makes, or the one a ledger began with at its address.
pub fn account_of(ledger: &Ledger, signer: &[u8; 32]) -> Root {
    let made = home_of(&vk_of(&VkDesc::Signer(*signer)), None, &PLAIN, 0);
    if ledger.get(&made).is_some_and(|a| a.as_vk().is_some()) { made } else { key_of(signer) }
}

/// The [`SealedOrder::fee`] of a payer whose account has the commitment `commitment` and the nonce `nonce` when the order's batch runs,
/// in slot `slot`: what the account's owner signs of the leg that pays `lamports`. So one signature pays for the order and is the leg's.
pub fn blind_fee_message(inst: &Root, key: Root, payer: &[u8; 32], commitment: &Root, nonce: u64, slot: u64, ciphertext: &[u8], lamports: u64) -> Vec<u8> {
    let claim = Claim::Leg {
        tx: tx_of(&SealedOrder::fee_salt(ciphertext), &[], std::iter::once(key)),
        key,
        commitment: *commitment,
        moves: Moves::lamports(-(lamports as i64)),
        before: *commitment,
        vk: vk_of(&VkDesc::Signer(*payer)),
        nonce,
        slot,
    };
    wide(&claim.digest(inst).expect("a leg has a digest")).to_vec()
}

/// A ticket fee signs the ordinary ledger leg. The salt includes the complete
/// canonical envelope, including the ticket and lease, in a separate domain.
fn envelope_fee_salt(envelope: &[u8]) -> Root {
    short(&digest50_framed(b"solana-squared.ggm-fee/v1", &[envelope]))
}

/// The bytes signed by an Ed25519 fee payer at the given ledger state and execution slot.
/// The nonce, the ledger instance and the exact amount are part of this claim.
pub fn envelope_fee_message(inst: &Root, ledger: &Ledger, slot: u64, payer: &[u8; 32], envelope: &[u8], fee: u64) -> Result<Digest, String> {
    let key = account_of(ledger, payer);
    let v = vk_account(ledger, &key)?;
    let commitment = narrow(&v.commitment).ok_or("a commitment")?;
    let vk = vk_of(&VkDesc::Signer(*payer));
    if fee == 0 || v.vk != wide(&vk) || net(&v.port, NATIVE) < i128::from(fee) {
        return Err("invalid or unfunded envelope fee".into());
    }
    let claim = Claim::Leg {
        tx: tx_of(&envelope_fee_salt(envelope), &[], std::iter::once(key)),
        key, commitment, moves: Moves::lamports(-signed(fee)?), before: commitment,
        vk, nonce: v.nonce, slot,
    };
    Ok(wide(&claim.digest(inst).ok_or("an envelope fee claim")?))
}

/// What a client seals: one [`MempoolAction::TransferOrExit`] or order of the hall, as JSON in a [`Payload`] without signatures of its own.
pub fn blind_payload(action: &MempoolAction) -> Vec<u8> {
    Payload { message: serde_json::to_vec(action).expect("an action is JSON"), signatures: Vec::new() }.to_bytes()
}

// --- A batch being made ---

/// The ordered logs in Work.state stay frozen until the draft is committed.
/// Trials share the first lookup's index and detach only their own additions.
#[derive(Clone, Default)]
struct DraftHistory {
    prefix: Arc<OnceLock<HashSet<Hash>>>,
    added: Arc<Additions>,
}

#[derive(Clone, Default)]
struct Additions {
    leaves: Vec<Hash>,
    spent: Vec<(Hash, u64)>,
    nullifiers: HashSet<Hash>,
}

impl DraftHistory {
    fn contains(&self, spent: &NoteLog<(Hash, u64)>, nf: &Hash) -> bool {
        self.added.nullifiers.contains(nf) || self.prefix.get_or_init(|| spent.iter().map(|x| x.0).collect()).contains(nf)
    }

    fn spend(&mut self, nfs: impl IntoIterator<Item = Hash>, epoch: u64) {
        let added = Arc::make_mut(&mut self.added);
        for nf in nfs {
            added.nullifiers.insert(nf);
            added.spent.push((nf, epoch));
        }
    }

    fn finish(self, state: &mut DeskState) {
        if !self.added.leaves.is_empty() {
            Arc::make_mut(&mut state.leaves).append(&self.added.leaves);
        }
        if !self.added.spent.is_empty() {
            Arc::make_mut(&mut state.spent).append(&self.added.spent);
        }
    }
}

/// The part of a batch that an action changes.
#[derive(Clone)]
pub(crate) struct Work {
    history: DraftHistory,
    pub(crate) batch: Batch,
    /// What shows each claim of `batch`, in their order. A place is empty where the proof is its maker's alone and this node makes the batch again without it: a pool's or a book's of the orders it took.
    /// So the maker and the members have as many places, and whatever is a function of them is the same at both.
    proofs: Vec<Option<Proof>>,
    /// Checked executions in proof-slot order. Only the producer proves them.
    pub(crate) finality: Vec<crate::claims::finality::Pending>,
    pub(crate) kernel_bounty: Vec<crate::kernel_bounty_proved::Pending>,
    pub(crate) state: DeskState,
    /// The accounts that went home, as they left.
    gone: Vec<([u8; 32], Held)>,
    /// Previous images of Solana accounts touched by the current trial, in write order.
    svm_undo: Vec<([u8; 32], Option<Held>)>,
    /// Names registered, letters left, and pieces minted and moved.
    book: names::Book,
    /// The first signature that was not of what it came with, for whoever is told that the ledger refuses it.
    unsigned: Option<String>,
    /// Set by actions that close through the recursive path on `prove == true` while
    /// leaving a `None` placeholder on `prove == false` (such as bound-proof dark ladder
    /// sweeps), keeping `Work::fits` and `finish_proofs` identical across both paths.
    recursive: bool,
    /// Number of `requires_first()` program claims (e.g. bound credential actions) already
    /// appended to `batch`, tracked identically on `prove == true` and `prove == false`.
    first_programs: usize,
    /// Compute units that the batch's Solana programs used, against [`deployments::MOST_UNITS`].
    units: u64,
    /// Execute each door transition where it appears. Keep its witness
    /// at that claim index for the producer to prove after assembly.
    pending_doors: Vec<(usize, Arc<doors::BoundDoorPrepared>)>,
}

/// With whom the grains cross that a batch's orders of the flow curve do not have of each other.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FlowWay {
    Pool,
    Shared,
    /// Resting `DarkLadder` liquidity.
    Ladder,
    /// The self-funding venue at this address ([`markets::venue_for_flow_ask`]).
    Venue(Root),
}

/// The envelope that an action brings.
pub fn envelope_of(a: &MempoolAction) -> Option<SingleUseTicketEnvelope> {
    let MempoolAction::SealedGgEnvelope { envelope_wire_hex, .. } = a else { return None };
    SingleUseTicketEnvelope::from_bytes(&hex::decode(envelope_wire_hex).ok()?).ok()
}

/// A refused first occurrence still owns its ticket. Its absent result must
/// never fall through to a later duplicate. Only placed items have a slot.
fn ticket_results(items: &[PublicItem], placed: &[bool]) -> BTreeMap<u64, Option<usize>> {
    let mut results = BTreeMap::new();
    let mut next = 0;
    for (item, &ok) in items.iter().zip(placed) {
        if let Some(e) = envelope_of(&item.action) {
            results.entry(tickets::number(tickets::ticket_of(&e))).or_insert(ok.then_some(next));
        }
        next += usize::from(ok);
    }
    results
}

/// The `DRGPOOL5` escrow note commitment of a confidential `FlowCurveOrder`, as its spend names it.
pub fn intent_of(a: &MempoolAction) -> Option<Hash> {
    let MempoolAction::FlowCurveOrder { spend_wire_hex, .. } = a else { return None };
    // The root, two nullifiers, and the first note it makes (`Spend::to_bytes`).
    decode_hex_exact("an intent", spend_wire_hex.get(192..256)?).ok()
}

/// The nullifiers of a spend of shielded notes.
pub fn spends(a: &MempoolAction) -> Option<[Hash; 2]> {
    if let MempoolAction::Launchpad { request } = a {
        let x = &request.pays()?.spend_wire_hex;
        return Some([decode_hex_exact("a nullifier", x.get(64..128)?).ok()?, decode_hex_exact("a nullifier", x.get(128..192)?).ok()?]);
    }
    let (MempoolAction::FlowCurveOrder { spend_wire_hex: x, .. } | MempoolAction::ShieldedExit { spend_wire_hex: x, .. } | MempoolAction::ShieldedTokensOut { spend_wire_hex: x, .. } | MempoolAction::ShieldedRenew { spend_wire_hex: x, .. } | MempoolAction::PayWordOpen { spend_wire_hex: x, .. }
    | MempoolAction::ReverseOrderFund { pays: markets::NotePays { spend_wire_hex: x, .. }, .. }) = a
    else {
        return None;
    };
    Some([decode_hex_exact("a nullifier", x.get(64..128)?).ok()?, decode_hex_exact("a nullifier", x.get(128..192)?).ok()?])
}

/// All active nullifiers burned by a shielded spend or an `8-to-1` consolidation action.
pub fn spent_nullifiers(a: &MempoolAction) -> Vec<Hash> {
    if let Some(nfs) = spends(a) {
        return nfs.to_vec();
    }
    if let MempoolAction::AcrossInstances { legs, .. } = a {
        let mut out = Vec::new();
        for l in legs {
            if let AcrossProof::ShieldedPay(markets::NotePays { spend_wire_hex: x, .. }) = &l.shown
                && let (Some(a), Some(b)) = (
                    x.get(64..128).and_then(|s| decode_hex_exact("a nullifier", s).ok()),
                    x.get(128..192).and_then(|s| decode_hex_exact("a nullifier", s).ok()),
                )
            {
                out.extend([a, b]);
            }
        }
        return out;
    }
    if let MempoolAction::PayWordSettle { settlement_wire_hex, .. } = a
        && let Some(hex_slice) = settlement_wire_hex.get(64..128)
        && let Ok(nf) = decode_hex_exact::<32>("a nullifier", hex_slice)
        && nf != [0u8; 32]
    {
        return vec![nf];
    }
    if let MempoolAction::ShieldedConsolidate { consolidation_wire_hex, .. } = a {
        let mut out = Vec::new();
        for i in 0..8 {
            let start = 64 + 64 * i;
            if let Some(hex_slice) = consolidation_wire_hex.get(start..start + 64)
                && let Ok(nf) = decode_hex_exact::<32>("a nullifier", hex_slice)
                && nf != [0u8; 32]
            {
                out.push(nf);
            }
        }
        return out;
    }
    Vec::new()
}

/// A certified replay only needs this much of an order that moved no
/// money. In particular, replacements and spends can still cancel it.
#[derive(Clone, Copy, Serialize, Deserialize)]
struct Intent {
    anchor: Hash,
    nullifiers: [Hash; 2],
    note: Hash,
    until: u64,
    #[serde(default, skip_serializing_if = "crate::inputs::is_default_crowd", with = "crate::inputs::crowd_serde")]
    crowd: FlowOrderCrowd,
}

struct FlowSwap {
    item: Option<usize>,
    intent: Intent,
    fill: Option<Box<Fill>>,
}

struct Fill {
    spend: Spend,
    ciphertext: Hash,
    payout: ShieldedRecordWire,
    change: Option<ShieldedRecordWire>,
}

/// What an action does in a draft once that takes it.
enum Step {
    FlowSwap(FlowSwap),
    GgEnvelope(SingleUseTicketEnvelope),
    /// An intent of the window that is good no more, and why.
    Lost(String),
    /// An order for the pool of one-time keys.
    Order(Asked),
    /// A sweep of the proved `DarkLadder` vault.
    Ladder(markets::LadderSweep),
    Deal(Box<MarketAct>),
    /// Already committed to the draft after the last check. What its sender is told, and which intent it takes back.
    Moves { told: Value, back: Option<usize> },
}

/// An order for the pool whose orders a batch's proof takes in, before anybody knows what it is paid.
struct Asked {
    item: Option<usize>,
    order: orders::Filled,
}

fn request(f: &orders::Filled) -> ClmmOrder {
    let o = f.order;
    ClmmOrder { ask: Ask { sell: o.sell, amount: o.amount, least: o.least }, limit: f.limit }
}

/// Bytes of a batch's actions, as the public part has them. The public part goes in hex in one message to each member with what the batch's receiver needs beside it
/// ([`crate::net::MAX_PEER_BODY`]), and in one record of the sequencer's log. An improvement of a contract is the largest action, with 8 MiB.
pub const MOST_ITEMS: usize = 16 << 20;

pub struct Draft {
    w: Work,
    /// Draft admission and replay execute the shared state book without proving.
    prove_shared: bool,
    opening_fees: u64,
    deposits: Vec<Deposit>,
    swaps: flow_orders::Orders<FlowSwap>,
    /// Draft positions, after refused items have been skipped.
    last_flow: Option<(usize, Intent)>,
    // Draft positions removed by a successfully executed public renewal.
    renewed: BTreeSet<usize>,
    paid_flow: BTreeSet<usize>,
    opened_unpaid: BTreeSet<usize>,
    /// How this draft paid the orders of the flow curve, where it was not told ([`PublicPart::flow_paid_hex`]).
    flow_paid: Option<Vec<u8>>,
    /// Whether the orders whose sum was opened are to be paid, and are not by the one clearing that the sum, the state and the reserve make ([`amm::flow_route`]).
    flow_owed: bool,
    /// Whether the payment that the public part brings was read, and is good.
    flow_used: bool,
    offered_tickets: BTreeSet<(u32, u32)>,
    spent_ggm_serials: BTreeSet<(u64, u32, [u8; 32])>,
    /// The intents that were offered to this batch, those it refused as well.
    named: BTreeSet<Hash>,
    /// Those with the pool of one-time keys.
    orders: Vec<Asked>,
    /// Sweeps of the proved `DarkLadder` vault.
    ladders: Vec<markets::LadderSweep>,
    dealers: Vec<(Option<usize>, Box<MarketAct>)>,
    /// Whether the batch goes on without anybody's action: it resolved a batch of the hall, or an order there waits.
    goes_on: bool,
    /// How many sealed entries of L1's queue it opens ([`Self::begin`]).
    opened: usize,
    /// Accounts whose nonce something that runs later has signed: nothing else may move them.
    held: BTreeSet<Root>,
    /// Why this node cannot say what an action does that was opened. It makes no batch then: it would be another than the others make.
    unjudged: Option<String>,
    items: Vec<PublicItem>,
    /// Bytes of the items as the public part has them.
    bytes: usize,
    /// What each item's owner is told beside a receipt, or why it did not run after all.
    pub results: Vec<Result<Value, String>>,
}

pub(crate) fn leg(key: Root, commitment: Root, lamports: i64, (asset, amount): (u64, i64), auth: Auth) -> StepLeg {
    let asset = if amount == 0 { NATIVE } else { asset };
    StepLeg { key, commitment, moves: Moves { lamports, asset, amount }, auth }
}

pub(crate) fn signed(n: u64) -> Result<i64, String> {
    i64::try_from(n).ok().filter(|_| n < LIMIT).ok_or("an amount".into())
}

pub(crate) fn vk_account<'a>(l: &'a Ledger, k: &Root) -> Result<&'a panzk_zkvm::solana_squared::VkAccount, String> {
    l.get(k).and_then(Account::as_vk).ok_or_else(|| "no account of a key there".into())
}

/// Whether the account can be paid in `asset`. An account has lamports and one asset beside them, and the trades of a batch with one venue are one transaction, which would fail for all of them.
pub(crate) fn has_room_for(v: &panzk_zkvm::solana_squared::VkAccount, asset: u64) -> Result<(), String> {
    if v.port.iter().any(|(a, _)| *a != NATIVE && *a != asset) { Err("the account has another asset, and an account keeps one beside lamports: trade from another account".into()) } else { Ok(()) }
}

/// How a leg is shown: a one-time signature, or an Ed25519 signature with its key. A one-time signature is of the slot of the batch that takes it and of no other, or it has after it the last
/// slot that it is good in ([`Auth::SignedUntil`]): whoever signs it then need not know which batch that will be, and uses one one-time key.
pub(crate) fn authority(auth: &str, signer: Option<&str>) -> Result<(Auth, Option<Proof>), String> {
    match signer.filter(|s| !s.is_empty()) {
        Some(pk) => {
            let desc = VkDesc::Signer(decode_hex_exact("a signer's key", pk)?);
            Ok((Auth::Claimed, Some(Proof::Signed { desc, signature: decode_hex_exact("a signature", auth)? })))
        }
        None => Ok((Auth::signed_from(&unhex("a signature", auth)?).ok_or("not a one-time signature")?, None)),
    }
}

pub(crate) fn dec(n: u64) -> Value {
    Value::String(n.to_string())
}

impl Work {
    /// A Solana message can replace, create or remove an image, even several times in one trial.
    fn update_svm(&mut self, key: [u8; 32], image: Option<Held>) {
        let old = match image {
            Some(h) => self.state.svm.insert(key, h),
            None => self.state.svm.remove(&key),
        };
        self.svm_undo.push((key, old));
    }

    /// Keep the side effects of a successful append. Account images have a write log and
    /// the note records, proofs and departures only grow at their ends. Keep a snapshot
    /// of the remaining desk state, which also shares the persistent ledger and note roots.
    fn with_state<R, E>(&mut self, f: impl FnOnce(&mut Self) -> Result<R, E>) -> Result<R, E> {
        let (svm, records) = (std::mem::take(&mut self.state.svm), std::mem::take(&mut self.state.records));
        let mut state = self.state.clone();
        let (pool, markets) = (records.pool.len(), records.markets.len());
        (self.state.svm, self.state.records) = (svm, records);
        let (history, book, unsigned) = (self.history.clone(), self.book.clone(), self.unsigned.clone());
        let finality = self.finality.len();
        let (proofs, kernel_bounty, gone, recursive, first_programs, units, pending) = (self.proofs.len(), self.kernel_bounty.len(), self.gone.len(), self.recursive, self.first_programs, self.units, self.pending_doors.len());
        let result = f(self);
        if result.is_err() {
            for (key, old) in self.svm_undo.drain(..).rev() {
                match old {
                    Some(h) => { self.state.svm.insert(key, h); }
                    None => { self.state.svm.remove(&key); }
                }
            }
            self.state.records.pool.truncate(pool);
            self.state.records.markets.truncate(markets);
            (state.svm, state.records) = (std::mem::take(&mut self.state.svm), std::mem::take(&mut self.state.records));
            (self.state, self.history, self.book, self.unsigned, self.recursive, self.first_programs, self.units) = (state, history, book, unsigned, recursive, first_programs, units);
            self.pending_doors.truncate(pending);
            self.proofs.truncate(proofs);
            self.finality.truncate(finality);
            self.kernel_bounty.truncate(kernel_bounty);
            self.gone.truncate(gone);
        } else {
            self.svm_undo.clear();
        }
        result
    }

    /// Append in place under the batch's checkpoint. Swap the batch back into Work
    /// while the action runs so even a partial write is covered by the checkpoint.
    fn try_append<R>(&mut self, f: impl FnOnce(&mut Self) -> Result<R, String>) -> Result<R, String> {
        let mut batch = self.batch.apart();
        std::mem::swap(&mut self.batch, &mut batch);
        let mut output = None;
        let result = batch.try_append(|prefix| {
            std::mem::swap(prefix, &mut self.batch);
            let result = self.with_state(f);
            std::mem::swap(prefix, &mut self.batch);
            result.map(|value| output = Some(value))
        });
        self.batch = batch;
        result.map(|()| output.expect("a successful append returned a value"))
    }

    /// Run an action on its own tape. Even success discards the changes to the desk.
    pub(crate) fn isolated<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        let alone = self.batch.apart();
        let batch = std::mem::replace(&mut self.batch, alone);
        let finality = std::mem::take(&mut self.finality);
        let (proofs, kernel_bounty, gone, unsigned, recursive, first_programs, units, pending_doors) = (
            std::mem::take(&mut self.proofs),
            std::mem::take(&mut self.kernel_bounty),
            std::mem::take(&mut self.gone),
            self.unsigned.take(),
            std::mem::replace(&mut self.recursive, false),
            std::mem::replace(&mut self.first_programs, 0),
            std::mem::take(&mut self.units),
            std::mem::take(&mut self.pending_doors),
        );
        let result = self.with_state(|w| Err::<(), _>(f(w))).unwrap_err();
        (self.batch, self.proofs, self.kernel_bounty, self.gone, self.unsigned, self.recursive, self.first_programs, self.units, self.pending_doors) = (batch, proofs, kernel_bounty, gone, unsigned, recursive, first_programs, units, pending_doors);
        self.finality = finality;
        result
    }

    pub(crate) fn slot(&self) -> u64 {
        self.batch.ledger().slot
    }

    pub(crate) fn run(&mut self, t: &Transaction, proofs: Vec<Proof>) -> Result<(), String> {
        self.run_shown(t, proofs.into_iter().map(Some).collect())
    }

    /// The same, where a proof is its maker's alone: whoever makes the batch without it leaves its place empty ([`Work::proofs`]).
    pub(crate) fn run_shown(&mut self, t: &Transaction, proofs: Vec<Option<Proof>>) -> Result<(), String> {
        if self.unsigned.is_none() {
            self.unsigned = self.not_signed(t);
        }
        self.batch.transaction(t).map_err(why)?;
        for p in &proofs {
            if let Some(Proof::Proven(call)) = p && call.requires_first() {
                self.first_programs += 1;
                self.recursive = true;
            }
        }
        self.proofs.extend(proofs);
        if self.proofs.len() != self.batch.claims().len() {
            return Err(format!("{} proof slots for {} claims", self.proofs.len(), self.batch.claims().len()));
        }
        Ok(())
    }

    pub(crate) fn issue(&mut self, t: &panzk_zkvm::solana_squared::step::rights_proof::RightsTx) -> Result<(), String> {
        let count = t.names().len();
        let start = self.proofs.len();
        t.append(&mut self.batch).map_err(why)?;
        if start + count != self.batch.claims().len() { return Err("wrong number of issued claims".into()); }
        self.proofs.push(None);
        self.proofs.resize(start + count, Some(Proof::IssuePart));
        self.mark_recursive();
        Ok(())
    }

    /// Put down what a prover makes the proofs of the doors' legs from ([`crate::core::prove_span`]).
    fn show_doors(&mut self, env: &Env) -> Result<(), String> {
        for (idx, prepared) in std::mem::take(&mut self.pending_doors) {
            self.set_proof(idx, self.door_input(env, idx, &prepared)?);
        }
        Ok(())
    }

    fn door_input(&self, env: &Env, idx: usize, prepared: &doors::BoundDoorPrepared) -> Result<Proof, String> {
        let b = &env.doors.as_ref().ok_or("this network has no credentials")?.bound;
        let shapes = [b.word_shape, b.act_shape, b.pass_shape];
        let work = match prepared {
            doors::BoundDoorPrepared::Word(c, _) => c.work(shapes),
            doors::BoundDoorPrepared::Act(c, _) => c.work(shapes),
            doors::BoundDoorPrepared::Pass(c) => c.work(shapes),
        };
        work.check(&env.inst, self.batch.claims().get(idx).ok_or("missing credential claim")?)?;
        Ok(Proof::Door(Box::new(work)))
    }

    pub(crate) fn mark_recursive(&mut self) {
        self.recursive = true;
    }

    pub(crate) fn set_proof(&mut self, at: usize, proof: Proof) {
        self.proofs[at] = Some(proof);
    }

    pub(crate) fn run_check(&mut self) -> Result<(), String> {
        self.batch.run().map(drop).map_err(|e| self.unsigned.take().unwrap_or_else(|| format!("the ledger refuses it: {e:?}")))
    }

    /// Which one-time signature of `t` is not of this transaction and of its account as they are here, and what it had to be of. The batch's program refuses such a transaction and says no more.
    fn not_signed(&self, t: &Transaction) -> Option<String> {
        let tx = t.digest();
        t.legs.iter().enumerate().find_map(|(i, g)| {
            let s = g.auth.signature()?;
            // A second leg of an account is signed for what the first leaves of it, which is not here yet.
            if t.legs[..i].iter().any(|h| h.key == g.key) {
                return None;
            }
            let v = self.batch.ledger().get(&g.key).and_then(Account::as_vk)?;
            // The slot that it names: this batch's, or a later one. One that names a slot which is over is refused where the batch is made, and says so there.
            let named = g.auth.slot(self.slot()).ok()?;
            let m = self.batch.leg_digest_until(&tx, &g.key, &g.commitment, &g.moves, s.nonce, named)?;
            (!narrow(&v.vk).is_some_and(|vk| sig_ok(&vk, s.nonce, &m, s))).then(|| {
                let of = hex::encode(address_of(&g.key));
                let until = if matches!(g.auth, Auth::SignedUntil(..)) { format!(", which it is to be taken in up to slot {named}") } else { String::new() };
                format!(
                    "the signature with the number {} is not one of the account {of} for this transaction{until}: the account is at {}, and the ledger at slot {}",
                    s.nonce,
                    v.nonce,
                    self.slot()
                )
            })
        })
    }

    /// Run a Solana message, which `enter` writes into the batch. `paid` is who has just been given how much to pay for it. The message has its
    /// signatures, or is one that L1's queue ordered and has none.
    fn message(
        &mut self, env: &Env, message: &[u8], signatures: Vec<[u8; 64]>, paid: Option<([u8; 32], u64)>, enter: impl FnOnce(&mut Batch, &Transaction) -> Result<(), StepError>,
    ) -> Result<(), String> {
        self.message_with(env, message, signatures, paid, None, enter)
    }

    /// The same, where `below` settles a batch of a child by it: its leg, what shows that, and the accounts that come up out of it.
    fn message_with(
        &mut self, env: &Env, message: &[u8], signatures: Vec<[u8; 64]>, paid: Option<([u8; 32], u64)>, below: Option<(StepLeg, Proof, BTreeMap<[u8; 32], Brought>)>, enter: impl FnOnce(&mut Batch, &Transaction) -> Result<(), StepError>,
    ) -> Result<(), String> {
        let chain = if paid.is_some() { env.posted_chain() } else { env.solana_now.as_ref().or(env.solana.as_ref()) }
            .ok_or("this network runs no Solana programs")?;
        let (mut before, mut aside, mut legs) = (Vec::new(), Aside::default(), vec![]);
        if let Some((leg, shown, brought)) = below {
            (legs, aside.brought) = (vec![leg], brought);
            self.proofs.push(Some(shown));
        }
        for k in ledger_accounts(chain, message, &legs.iter().map(|g| wide(&g.key)).collect::<Vec<_>>())? {
            let mut a = self.state.image(self.batch.ledger(), &k)?;
            if let Some((_, n)) = paid.filter(|p| p.0 == k) {
                let a = a.get_or_insert(AccountInfoSnapshot { pubkey: k, lamports: 0, owner: SYSTEM_PROGRAM_ID, executable: false, data: vec![] });
                a.lamports = a.lamports.checked_add(n).ok_or("an amount")?;
            }
            before.extend(a);
            aside.marks.extend(self.state.svm.get(&k).and_then(|h| Some((k, h.came()?))));
        }
        let (t, proof, did) = solana_run(chain, message.to_vec(), signatures, before, &aside, legs)?;
        // What the queue orders is never put off: L1 would show no reason for it.
        self.units += did.units;
        if paid.is_none() && did.units > deployments::MOST_UNITS {
            return Err(format!("the message uses {} compute units, and a whole batch has {}", did.units, deployments::MOST_UNITS));
        }
        if paid.is_none() && self.units > deployments::MOST_UNITS {
            return Err(format!("{NO_ROOM} for the compute units of this message: send it for the next"));
        }
        enter(&mut self.batch, &t).map_err(why)?;
        self.proofs.push(Some(proof));
        for a in did.after {
            match did.marks.get(&a.pubkey) {
                Some(mark) => self.update_svm(a.pubkey, Some(Held { owner: a.owner, data: a.data, mark: *mark })),
                None if a.owner == SYSTEM_PROGRAM_ID && a.data.is_empty() => self.update_svm(a.pubkey, None),
                // Also of a message that the queue orders: it names an account of such a program without calling it, and runs above too.
                None if self.state.programs.contains_key(&a.owner) => self.update_svm(a.pubkey, Some(Held { owner: a.owner, data: a.data, mark: Held::BORN })),
                None => return Err("an account with data that did not come down".into()),
            }
        }
        self.gone.extend(did.gone.into_iter().map(|(mark, a)| (a.pubkey, Held { owner: a.owner, data: a.data, mark })));
        Ok(())
    }

    /// Whether the run that was just made has a proof. A batch with one that has none would never settle.
    fn has_proof(&self, env: &Env) -> Result<(), String> {
        // Who makes a certified batch again has it that this was asked.
        if !env.proves_runs || env.is_told() {
            return Ok(());
        }
        let (Some(Some(Proof::Solana(p))), Some(chain)) = (self.proofs.last(), env.posted_chain()) else { return Err("a run without what shows it".into()) };
        crate::core::executions::provable(env.execution_profile, chain, &self.state.ledger, p, self.slot()).map_err(|e| format!("nobody can prove this run: {e}"))
    }

    /// What shows that the call of `lamports` for `to` with this message does not run here; `None` where it does.
    fn stays_out(&self, env: &Env, to: &Root, lamports: u64, message: &[u8]) -> Option<StuckProof> {
        let ledger = self.batch.ledger();
        let named = env.solana.as_ref().and_then(|c| ledger_accounts(c, message, &[]).ok()).unwrap_or_default();
        // An account of a key among them has no image, and is why the message does not run.
        let before: Vec<_> = named.iter().filter_map(|k| self.state.image(ledger, k).ok().flatten()).collect();
        let marks = named.iter().filter_map(|k| Some((*k, self.state.svm.get(k)?.came()?))).collect();
        l1_claims::stuck(&env.world, &env.of, ledger, to, lamports, Some(message), &before, &marks)
    }

    /// Take in L1's entry number `index`. One that is not what L1's chain has is no entry; one that cannot be here goes back, with what shows that.
    fn take_in(&mut self, env: &mut Env, index: u64, e: &Entry) -> Result<(), String> {
        let (d, brings) = (&e.of, &e.brings);
        let (to, back) = (narrow(&d.to).ok_or("a deposit to no key")?, key_of(&d.back));
        // Tokens stay with the account of a key that has room for them, where their mint is registered, and go back whole anywhere else, whatever they came with: the ledger says which, and
        // nobody's deposit of a mint holds up the queue. That an entry is one of tokens is said by its kind, and the kind by the mint's 32 bytes ([`crate::l1::L1DepositWire::to_entry`]).
        if is_token(d.kind) {
            let decimals = u8::try_from(d.kind >> 8).map_err(|_| "tokens of more than 255 decimals")?;
            return self.batch.tokens(to, d.amount, back, d.what, decimals).map(drop).map_err(why);
        }
        if d.asset != NATIVE {
            return Err("an entry of an asset that this ledger does not have".into());
        }
        match d.kind {
            CALL => {
                if env.custody_room && !env.proves_runs {
                    return Err("this vault takes no posted messages".into());
                }
                let salt = if env.proves_runs { dsig_solana_wire::claim_run::dg(&dsig_solana_wire::bridge_vault::inbox_payload_hash_v3(&HostKeccak256, brings)) } else { message_salt(brings) };
                if salt != d.what {
                    return Err("another message than the entry's".into());
                }
                if env.execution_profile.paired() && !self.batch.claims().is_empty() {
                    return Err("the next execution needs a new batch".into());
                }
                env.execution_profile.check_entry(brings, &address_of(&to), d.amount, self.batch.ledger())?;
                // Probe the positive witness before the ordinary success path.
                // A refusal from message(), the host or a proof check never
                // authorizes a refund. Script replay repeats this same probe.
                if env.proves_runs && env.world.posted_refunds == Some(env.inst) {
                    if self.batch.claims().iter().any(|c| matches!(c, Claim::Stuck { .. })) {
                        return Err("another call after a refund needs a new batch".into());
                    }
                    let chain = env.solana.as_ref().ok_or("no Solana configuration for the posted call")?;
                    if !self.state.svm.contains_key(&address_of(&to))
                        && let Some(proof) = crate::core::executions::refund(env.execution_profile, chain, &self.state.ledger, &mut self.batch, index, e)?
                    {
                        self.proofs.push(Some(proof));
                        return Ok(());
                    }
                }
                let paid = Some((address_of(&to), d.amount));
                let run = |env: &Env, w: &mut Work| {
                    w.message(env, brings, vec![], paid, |b, t| b.call(to, d.amount, back, &Transaction { salt, ..t.clone() }))?;
                    w.has_proof(env)
                };
                if let Err(e) = tried(env, self, run) {
                    if env.proves_runs {
                        return Err(format!("entry {index} is a message that has no proof here, and the queue waits behind it: {e}"));
                    }
                    let p = self.stays_out(env, &to, d.amount, brings).ok_or_else(|| format!("entry {index} runs on L1 and not here: {e}"))?;
                    self.batch.bounce(to, d.amount, back, d.what).map_err(why)?;
                    self.proofs.push(Some(Proof::Stuck(Box::new(p))));
                }
            }
            ACCOUNT => {
                let h = e.held(index).ok_or("another account than the entry's")?;
                // L1 lets anybody send a token account or an empty address here, whatever this ledger runs. Without programs no message could use one or send it home, so it goes back.
                // With programs one of any program is let in where there is room.
                let p = if env.solana.is_none() {
                    no_accounts(self.batch.ledger(), &to, d.amount, &d.what)
                } else {
                    match self.batch.arrive(to, d.amount, back, d.what) {
                        Ok(()) => {
                            self.state.svm.insert(address_of(&to), h);
                            return Ok(());
                        }
                        Err(StepError::Place) => taken(self.batch.ledger(), &to, d.amount, &d.what).ok_or("a place that is taken by nothing")?,
                        Err(e) => return Err(why(e)),
                    }
                };
                self.batch.send_back(to, d.amount, back, d.what).map_err(why)?;
                self.proofs.push(Some(Proof::Stuck(Box::new(p))));
            }
            KIND_SEAL => {
                e.epoch_digest().ok_or("another payload than the inbox record commits")?;
                // Even a zero-value forced message consumes one inbox position.
                self.batch.deposit_back(to, d.amount, back).map_err(why)?;
                if is_forced(brings) {
                    if let Some((id, op)) = names::Book::ordered(&mut self.state.names, brings, index) {
                        let what = self.ordered_name(env, &op)?;
                        self.book.answer(id, what);
                    }
                }
            }
            _ if !brings.is_empty() => return Err("lamports that bring something".into()),
            _ => self.batch.deposit_back(to, d.amount, back).map_err(why)?,
        }
        Ok(())
    }

    /// Take the shielded account after a leg, and the notes and records that the leg made.
    pub(crate) fn notes_made(&mut self, after: Shielded, made: impl IntoIterator<Item = Hash>, records: Vec<ShieldedRecordWire>) {
        let leaves = &mut Arc::make_mut(&mut self.history.added).leaves;
        let start = leaves.len();
        let from = self.state.leaves.len() + start;
        leaves.extend(made);
        let made = &leaves[start..];
        // A record counts where its commitment is a note that this leg made, and is of the first of them that is that note.
        let mut first = BTreeMap::new();
        if !records.is_empty() {
            for (i, l) in made.iter().enumerate() {
                first.entry(*l).or_insert(i);
            }
        }
        for mut r in records {
            let of = decode_hex_exact::<32>("commitment_hex", &r.commitment_hex).ok();
            if let Some(i) = of.and_then(|c| first.get(&c)) {
                r.leaf_index = (from + i) as u64;
                self.state.records.pool.push(r);
            }
        }
        self.state.notes = Some(Arc::new(after));
    }

    pub(crate) fn spent(&mut self, key: &ShieldedKey, nfs: impl IntoIterator<Item = Hash>) {
        let epoch = key.epoch(self.slot());
        self.history.spend(nfs, epoch);
    }

    /// A shielded note pays `out` of `asset` (either `NATIVE` or the pool's bearer asset) in the transaction opened by `opening` with `salt`.
    fn from_note_asset(&mut self, env: &Env, x: &NotePays, asset: u64, out: u64, salt: Root, opening: Opening) -> Result<(Root, Proof), String> {
        let max_open = dsig_solana_wire::claim_run::shielded::MAX_PAY_OPENING;
        if opening.keys.is_empty() || opening.keys.len() > max_open || opening.exits.len() > max_open {
            return Err("more accounts or exits than a shielded payment leg names".into());
        }
        let pool = env.pool.as_ref().ok_or("no shielded account")?;
        let s = Spend::from_bytes(&unhex("a spend", &x.spend_wire_hex)?).ok_or("not a spend")?;
        recorded(x.change.as_ref(), &s.made[0])?;
        let there = self.state.notes.as_deref().ok_or("no shielded account")?;
        let tx = tx_of(&salt, &opening.exits, opening.keys.iter().copied());
        let binding = panzk_zkvm::solana_squared::shielded_note::pay_binding(&there.scope(), &tx, out);
        fresh_of(env, self, there, &s, (asset, out), &binding)?;
        let (made, nfs) = (s.made, s.nullifiers);
        let paid = if asset == NATIVE {
            there.paid(s, out, salt, opening, self.slot())?
        } else if pool.shielded.is_masp() {
            there.paid_asset(asset, s, out, salt, opening, self.slot())?
        } else if asset == pool.shielded.asset {
            there.paid_right(s, out, salt, opening, self.slot())?
        } else {
            return Err("shielded payment asset is not held by this pool".into());
        };
        let com = paid.after.commitment();
        self.notes_made(paid.after, made, x.change.iter().cloned().collect());
        self.spent(&pool.shielded, nfs);
        Ok((com, Proof::Shielded(Box::new(paid.leg))))
    }

    fn is_spent(&self, nf: &Hash) -> bool {
        self.history.contains(&self.state.spent, nf)
    }

    /// Run one action. `prove` is whether the proposer's own proofs are wanted.
    fn land(&mut self, env: &Env, note: &PaidNote, fee: u64, record: &Option<ShieldedRecordWire>, memo: Hash, salt: Root) -> Result<Value, String> {
        let (b, n) = note_box(env, note, fee, memo)?;
        let discovery = if let Some(r) = record {
            // Swap metadata switches the wallet to a different opener and is outside memo_digest.
            if !r.sized() || (b.memo != [0; 32] && r.sealed_hex.is_some()) {
                return Err("record does not match the invoice".into());
            }
            Some(amm::NoteRecord {
                cm: decode_hex_exact("commitment_hex", &r.commitment_hex)?,
                kem: Box::new(decode_hex_exact("ciphertext_hex", &r.ciphertext_hex)?),
                body: decode_hex_exact("body_hex", &r.body_hex)?,
            })
        } else {
            None
        };
        if !b.accepts_record(discovery.as_ref()) {
            return Err("missing or incorrect invoice memo".into());
        }
        let (at, takes) = (b.address(), b.takes().filter(|n| (*n as u64) < LIMIT).ok_or("an amount")?);
        let there = self.batch.ledger().get(&at);
        if there.map_or(0, |a| net(&a.holds(), NATIVE)) < i128::from(takes) {
            return Err("the box of this note has less than the note and the fee".into());
        }
        // What came before there was an account is at its address, and is the account's once it is made.
        if there.and_then(Account::as_vk).is_none() {
            self.batch.create(b.vk(), None, b.commitment(), 0).map_err(why)?;
        }
        let held = vk_account(self.batch.ledger(), &at)?;
        if held.vk != wide(&b.vk()) || held.commitment != wide(&b.commitment()) {
            return Err("wrong funding account or invoice".into());
        }
        let nonce = held.nonce;
        if salt != amm::shield_salt(&[n], nonce) {
            return Err("the transaction salt does not open the note".into());
        }
        let (salt, keys) = (salt, vec![at, b.notes]);
        let m = self.state.notes.as_ref().ok_or("no shielded account")?.shield(vec![n], nonce, Opening { exits: vec![], keys }, self.slot())?;
        let legs = vec![leg(at, b.commitment(), -takes, (NATIVE, 0), Auth::Claimed), leg(b.notes, m.after.commitment(), m.moved[0], (NATIVE, 0), Auth::Claimed)];
        let tx = Transaction { salt, legs, fee, ..Transaction::default() };
        self.notes_made(m.after, [b.note], record.iter().cloned().collect());
        self.run(&tx, vec![Proof::NoteBox(b), Proof::Shielded(Box::new(m.leg))])?;
        Ok(json!({ "commitment": hex::encode(b.note) }))
    }

    /// Lock what the terms say out of a shielded note, in the account that the terms name.
    fn reverse_fund(&mut self, env: &Env, terms: reverse_order::Terms, salt: Root, pays: &markets::NotePays, fee: u64) -> Result<Value, String> {
        terms.fits()?;
        let notes = env.pool.as_ref().ok_or("no shielded account")?.notes;
        if terms.notes != notes {
            return Err("a refund into another account than this network's notes".into());
        }
        // Without the chain's blocks there would be no way out for these lamports.
        let chain = crate::cohort_feeds::Chain::Ethereum(terms.chain_id);
        if !env.markets.as_ref().is_some_and(|m| m.chains.follows(&chain)) {
            return Err(crate::chains::Refused::NotFollowed(chain).into());
        }
        let l = ReverseLeg { terms, action: reverse_order::Move::Fund };
        let ([open, funded], gain) = l.moves()?;
        let out = terms.lamports.checked_add(fee).filter(|n| *n < LIMIT).ok_or("an amount")?;
        let at = terms.address();
        if self.batch.ledger().get(&at).and_then(Account::as_vk).is_none() {
            self.register(reverse_order::reverse_order_vk());
            self.batch.create(reverse_order::reverse_order_vk(), None, open, 0).map_err(why)?;
        }
        if vk_account(self.batch.ledger(), &at)?.commitment != wide(&open) {
            return Err("the order was funded before".into());
        }
        let (com, proof) = self.from_note(env, pays, out, salt, Opening { exits: vec![], keys: vec![notes, at] })?;
        let legs = vec![leg(notes, com, -signed(out)?, (NATIVE, 0), Auth::Claimed), leg(at, funded, gain, (NATIVE, 0), Auth::Claimed)];
        self.run(&Transaction { salt, legs, fee, ..Transaction::default() }, vec![proof, Proof::ReverseOrder(Box::new(l))])?;
        Ok(json!({ "address_hex": hex::encode(address_of(&at)), "order_hex": hex::encode(terms.order(&env.inst)) }))
    }

    /// Settle an order by what the other chain's final blocks show.
    fn reverse_settle(&mut self, env: &Env, l: ReverseLeg, refund: Option<&PaidNote>, record: Option<&ShieldedRecordWire>) -> Result<Value, String> {
        let t = l.terms;
        let ([funded, closed], gain) = l.moves()?;
        let at = t.address();
        if vk_account(self.batch.ledger(), &at)?.commitment != wide(&funded) {
            return Err("the order is not funded, or settled before".into());
        }
        l.shows(&env.inst, &env.world.seen)?;
        let theirs = leg(at, closed, gain, (NATIVE, 0), Auth::Claimed);
        let n = t.pays().ok_or("an amount")?;
        match &l.action {
            reverse_order::Move::Fund => Err("an order is funded out of a note".into()),
            reverse_order::Move::Paid { claimant, salt, .. } => {
                if refund.is_some() || record.is_some() {
                    return Err("a payment that has a refund with it".into());
                }
                let (salt, to) = (*salt, *claimant);
                let t = Transaction { salt, legs: vec![theirs], exits: vec![Crossing::value(key_of(&to), n)], fee: t.fee, writes: vec![] };
                self.run(&t, vec![Proof::ReverseOrder(Box::new(l))])?;
                Ok(json!({ "to_hex": hex::encode(to), "lamports": dec(n), "seq": dec(self.state.seq) }))
            }
            reverse_order::Move::Unpaid { .. } => {
                // The box of the same note checks its opening and its record.
                let (b, note) = note_box(env, refund.ok_or("a refund without its note")?, t.fee, t.memo)?;
                if b.note != t.refund || b.lamports != n || b.notes != t.notes {
                    return Err("not the note that the order's terms name".into());
                }
                let shown = record.map(|r| {
                    if !r.sized() || (t.memo != [0; 32] && r.sealed_hex.is_some()) {
                        return Err("a record that does not match the order".to_string());
                    }
                    Ok(amm::NoteRecord {
                        cm: decode_hex_exact("commitment_hex", &r.commitment_hex)?,
                        kem: Box::new(decode_hex_exact("ciphertext_hex", &r.ciphertext_hex)?),
                        body: decode_hex_exact("body_hex", &r.body_hex)?,
                    })
                }).transpose()?;
                if !b.accepts_record(shown.as_ref()) {
                    return Err("the order's refund comes without its record, or with another".into());
                }
                let nonce = vk_account(self.batch.ledger(), &at)?.nonce;
                let salt = amm::shield_salt(&[note], nonce);
                let m = self.state.notes.as_ref().ok_or("no shielded account")?.shield(vec![note], nonce, Opening { exits: vec![], keys: vec![at, t.notes] }, self.slot())?;
                let legs = vec![theirs, leg(t.notes, m.after.commitment(), m.moved[0], (NATIVE, 0), Auth::Claimed)];
                self.notes_made(m.after, [t.refund], record.cloned().into_iter().collect());
                self.run(&Transaction { salt, legs, fee: t.fee, ..Transaction::default() }, vec![Proof::ReverseOrder(Box::new(l)), Proof::Shielded(Box::new(m.leg))])?;
                Ok(json!({ "commitment": hex::encode(t.refund), "lamports": dec(n) }))
            }
        }
    }

    fn act(&mut self, env: &Env, mut action: &MempoolAction, beside: Beside) -> Result<Value, String> {
        let none = Ok(Value::Null);
        // That account takes proofs of the directory's own program, and no leg that an action names.
        // Check the entire chain once. Key changes update only the batch,
        // never the directory address or the set of launchpad accounts.
        let accounts = touches(env, action);
        if accounts.iter().any(is_names) {
            return Err("the directory's account is nobody's to move".into());
        }
        if !matches!(action, MempoolAction::Launchpad { .. })
            && accounts.iter().any(|k| self.state.launchpad.contains(k)) {
            return Err("use the bound launchpad action for this venue".into());
        }
        // Each accepted change runs before its continuation. Keep a single
        // action frame even when the final proof cannot fit the whole batch.
        while let MempoolAction::ChangeKey { account, next, auth_hex, then } = action {
            if launchpad::Directory::reserved(env, next) {
                return Err("cannot change into a launch account".into());
            }
            deployments::is_not_given(next)?;
            let by = Signature::from_bytes(&unhex("a signature", auth_hex)?).ok_or("not a one-time signature")?;
            if vk_account(self.batch.ledger(), account)?.floor.is_some() {
                return Err("an account with a floor changes its key by what its floor asks".into());
            }
            if !self.batch.may_change(account, next, by.nonce) {
                return Err(TAKEN.into());
            }
            self.batch.change_key(*account, *next, by).map_err(why)?;
            action = match then.as_deref() {
                None => return none,
                // The kinds that run as they come. What waits for the batch's end is signed for an account as it was.
                Some(
                    a @ (MempoolAction::ChangeKey { .. } | MempoolAction::CreateAccount { .. } | MempoolAction::TransferOrExit { .. } | MempoolAction::AgentMove { .. } | MempoolAction::AgileMove { .. }
                    | MempoolAction::BountyFund { .. } | MempoolAction::BountyImprove { .. }
                    | MempoolAction::KernelBountyFund { .. } | MempoolAction::KernelBountyImprove { .. }
                    | MempoolAction::TokensOut { .. } | MempoolAction::Shield { .. } | MempoolAction::DeployProgram { .. }),
                ) => a,
                Some(a) if crate::treasury::paired(a) => a,
                Some(_) => return Err("this does not go in one action with a change of key: send the change first".into()),
            };
        }
        match action {
            MempoolAction::Launchpad { request } => self.launchpad_action(env, request),
            MempoolAction::TreasuryOpen(policy) => {
                if !env.proved || env.code_below().is_err() {
                    return Err("a treasury needs a proof network with recursive program calls".into());
                }
                let pinned = env.proven_contract.as_ref().ok_or("no pinned treasury verifiers")?;
                let c = policy.open(pinned)?;
                let vk = c.vk();
                self.register(vk);
                let key = self.batch.create(vk, None, c.held.commitment(), 0).map_err(why)?;
                self.state.proven_contracts.insert(key, c);
                Ok(json!({ "address_hex": hex::encode(address_of(&key)) }))
            }
            MempoolAction::TreasuryPay { .. } | MempoolAction::TreasuryUpgrade { .. } | MempoolAction::AgileMove { .. } if env.proved => {
                Err("use a bound contract proof and a signed payment leg on this network".into())
            }
            MempoolAction::CreateAccount { vk, commitment, number, signer_pubkey_hex } => {
                if launchpad::Directory::reserved(env, vk) {
                    return Err("create a launch account through the launchpad".into());
                }
                if let Some(pk) = signer_pubkey_hex {
                    if vk_of(&VkDesc::Signer(decode_hex_exact("signer_pubkey_hex", pk)?)) != *vk {
                        return Err("the key is not the signer's".into());
                    }
                }
                deployments::is_not_given(vk)?;
                self.register(*vk);
                let key = self.batch.create(*vk, None, *commitment, *number).map_err(why)?;
                Ok(json!({ "address_hex": hex::encode(address_of(&key)) }))
            }
            MempoolAction::LandNote { note, fee, record, memo, salt } => self.land(env, note, *fee, record, *memo, *salt),
            MempoolAction::ReverseOrderFund { terms_hex, salt, pays, fee } => self.reverse_fund(env, reverse_terms(terms_hex)?, *salt, pays, *fee),
            MempoolAction::ReverseOrderSettle { leg_hex, refund, record } => self.reverse_settle(env, reverse_leg(leg_hex)?, refund.as_ref(), record.as_ref()),
            MempoolAction::TransferOrExit { to_new_vk, .. } => {
                if to_new_vk.is_some_and(|vk| launchpad::Directory::reserved(env, &vk)) {
                    return Err("create a launch account through the launchpad".into());
                }
                self.transfer(action).map(|()| Value::Null)
            }
            MempoolAction::ChangeKey { .. } => unreachable!("key changes were consumed above"),
            MempoolAction::AcrossInstances { salt, legs, fee } => {
                let keys: Vec<Root> = legs.iter().map(|l| l.account).collect();
                let mut proofs: Vec<Option<Proof>> = Vec::new();
                let mut passed = None;
                let mut steps = Vec::with_capacity(legs.len());
                let mut moved = Vec::new();
                for l in legs {
                    if let AcrossProof::Contract { opening_hex, proof_hex } = &l.shown {
                        let pinned = env.proven_contract.as_ref().ok_or("proven contracts are not enabled on this network")?;
                        moved.push((l.account, ProvenContract::after(pinned, opening_hex, proof_hex, l, vk_account(self.batch.ledger(), &l.account)?, legs, self.state.proven_contracts.get(&l.account), self.state.seq)?));
                    }
                    if let AcrossProof::Proven(proof_hex) = &l.shown {
                        if self.state.proven_contracts.contains_key(&l.account) {
                            return Err("a contract's move must use AcrossProof::Contract with its opening".into());
                        }
                        if let Some(pinned) = &env.proven_contract {
                            let call = panzk_zkvm::solana_squared::step::closing::ProgramCall::from_node_bytes(&unhex("a program's proof", proof_hex)?)?;
                            if call.shapes()?.as_slice() == pinned.shapes.as_slice() {
                                return Err("a contract's move must use AcrossProof::Contract with its opening".into());
                            }
                        }
                    }
                    let mut commitment = l.commitment;
                    let auth = match &l.shown {
                        AcrossProof::OneTime(s) => authority(s, None)?.0,
                        AcrossProof::Proven(_) | AcrossProof::Contract { .. } => {
                            if !env.proved || env.code_below().is_err() {
                                return Err("the vault takes no program proofs".into());
                            }
                            if env.doors.as_ref().is_some_and(|d| d.bound.account == l.account) {
                                return Err("credential door updates must go through /credentials".into());
                            }
                            let proof = l.proof()?;
                            // A proof of more than half a closing closes directly over its batch, and a batch has one of those: a credential's, or an account's under a verifier that can be replaced.
                            if let Proof::Proven(call) = &proof && call.requires_first() {
                                if panzk_zkvm::solana_squared::step::closing::ProgramCall::credential_registry(&call.shapes()?).is_ok() {
                                    return Err("credential action proofs must go through /credentials".into());
                                }
                                if self.first_programs != 0 || proofs.iter().flatten().any(|p| matches!(p, Proof::Proven(c) if c.requires_first())) {
                                    return Err(format!("{NO_ROOM} for more than one large program proof in a batch: send it for the next batch"));
                                }
                            }
                            if l.lamports != 0 || l.amount != 0 || *fee != 0 {
                                let v = vk_account(self.batch.ledger(), &l.account)?;
                                let moves = Moves { lamports: l.lamports, asset: l.asset, amount: l.amount };
                                let vk = narrow(&v.vk).ok_or("not a registered program key")?;
                                let pre = narrow(&v.commitment).ok_or("not a program commitment")?;
                                if *salt != below::program_salt(l.account, vk, pre, l.commitment, v.nonce, moves) {
                                    return Err("payment for another program transition".into());
                                }
                            }
                            proofs.push(Some(proof));
                            Auth::Claimed
                        }
                        AcrossProof::ShieldedPay(note_pays) => {
                            let pool = env.pool.as_ref().ok_or("no shielded account")?;
                            if l.account != pool.notes {
                                return Err("shielded payment leg must name the shielded account".into());
                            }
                            let (out, asset) = if l.lamports < 0 && l.amount == 0 && l.asset == NATIVE {
                                (l.lamports.unsigned_abs(), NATIVE)
                            } else if l.lamports == 0 && l.amount < 0 && l.asset == pool.shielded.asset {
                                (l.amount.unsigned_abs(), pool.shielded.asset)
                            } else {
                                return Err("shielded payment leg must debit NATIVE lamports or the pool asset".into());
                            };
                            let (pool_com, pool_proof) = self.from_note_asset(env, note_pays, asset, out, *salt, Opening { exits: vec![], keys: keys.clone() })?;
                            if l.commitment != [0; 4] && l.commitment != pool_com {
                                return Err("shielded payment commitment does not match the note state".into());
                            }
                            commitment = pool_com;
                            proofs.push(Some(pool_proof));
                            Auth::Claimed
                        }
                        AcrossProof::Pass { until, admission_hex } => {
                            let e = env.doors.as_ref().ok_or("this network has no credentials")?;
                            let b = Some(&e.bound).filter(|b| b.account == l.account).ok_or("a pass is of the account of the network's doors")?;
                            if legs.len() < 2 || legs.iter().filter(|x| x.account == l.account).count() != 1 {
                                return Err("a pass goes with what it lets in".into());
                            }
                            if (l.lamports, l.amount) != (0, 0) || passed.is_some() {
                                return Err("a pass pays nothing".into());
                            }
                            if !e.has_proved_credentials(self.batch.ledger()) {
                                return Err("credential door account is not bound to its pinned verifying key".into());
                            }
                            let held = vk_account(self.batch.ledger(), &b.account)?;
                            let place = panzk_zkvm::solana_squared::step::closing::Place { tx: tx_of(salt, &[], keys.iter().copied()), nonce: held.nonce, slot: self.slot(), key: b.account, inst: env.inst };
                            let doors = self.state.doors.as_ref().ok_or("this network has no credentials")?;
                            passed = Some((proofs.len(), doors.pass(e, place, *until, admission_hex, &*crate::core::credential_descriptor()?)?));
                            commitment = doors.leg_commitment(b);
                            proofs.push(None);
                            Auth::Claimed
                        }
                        AcrossProof::Mosaic(_) if !env.venues => return Err("the vault has no Mosaic venue key".into()),
                        _ => {
                            proofs.push(Some(l.proof()?));
                            Auth::Claimed
                        }
                    };
                    let moves = Moves { lamports: l.lamports, asset: l.asset, amount: l.amount };
                    steps.push(StepLeg { key: l.account, commitment, moves, auth });
                }
                let at = self.proofs.len();
                self.run_shown(&Transaction { salt: *salt, legs: steps, fee: *fee, ..Transaction::default() }, proofs)?;
                if let Some((n, pass)) = passed {
                    self.mark_recursive();
                    self.pending_doors.push((at + n, Arc::new(pass)));
                }
                self.state.proven_contracts.extend(moved);
                none
            }
            MempoolAction::ShieldedFaucet { payment_address_hex } => self.faucet(env, payment_address_hex, beside),
            MempoolAction::Shield { from, from_new_commitment, notes, records, fee, auth_hex, signer_pubkey_hex } => {
                let p = env.pool.as_ref().ok_or("no shielded account")?;
                if notes.is_empty() || notes.len() > MOST_PAID || records.len() > notes.len() {
                    return Err(format!("a payment into notes makes from one to {MOST_PAID}, with a record for each at most"));
                }
                let made = notes.iter().map(PaidNote::note).collect::<Result<Vec<_>, _>>()?;
                let sum = |asset| made.iter().filter(|n| n.asset_id == amm::note_asset(asset)).try_fold(0u64, |s, n| s.checked_add(n.amount)).filter(|n| *n < LIMIT).ok_or("an amount");
                let (lamports, tokens) = (sum(NATIVE)?, sum(p.shielded.asset)?);
                // Its salt has the payer's number in it: whoever signs signs these notes, once.
                let nonce = vk_account(self.batch.ledger(), from)?.nonce;
                let (salt, keys) = (amm::shield_salt(&made, nonce), vec![*from, p.notes]);
                let cms: Vec<Hash> = made.iter().map(DrgPool5Note::commitment).collect();
                let m = self.state.notes.as_ref().ok_or("no shielded account")?.shield(made, nonce, Opening { exits: vec![], keys }, self.slot())?;
                let (auth, shown) = authority(auth_hex, signer_pubkey_hex.as_deref())?;
                let gone = signed(lamports.checked_add(*fee).ok_or("an amount")?)?;
                let legs = vec![
                    // As its holder signs any update: one of lamports alone names no asset.
                    leg(*from, *from_new_commitment, -gone, if tokens == 0 { (NATIVE, 0) } else { (p.shielded.asset, -signed(tokens)?) }, auth),
                    leg(p.notes, m.after.commitment(), m.moved[0], (p.shielded.asset, m.moved[1]), Auth::Claimed),
                ];
                self.notes_made(m.after, cms.clone(), records.clone());
                self.run(&Transaction { salt, legs, fee: *fee, ..Transaction::default() }, shown.into_iter().chain([Proof::Shielded(Box::new(m.leg))]).collect())?;
                Ok(json!({ "commitments": cms.iter().map(hex::encode).collect::<Vec<_>>() }))
            }
            MempoolAction::FlowSelfSettle { money_record, goods_record, .. } => {
                let p = env.pool.as_ref().ok_or("no shielded account")?;
                let notes = self.state.notes.as_deref().ok_or("no shielded account")?;
                // Only this exact predecessor can spend the pending entry.
                let account = vk_account(self.batch.ledger(), &p.notes)?;
                if account.vk != wide(&vk_of(&VkDesc::Shielded(p.shielded))) || account.commitment != wide(&notes.commitment()) {
                    return Err("the pending escrow is not under this ledger's notes account".into());
                }
                let payment = checked_payment(env, notes, action, account.nonce)?;
                let FlowSelfSettle { escrow_cm, notes: [money_cm, goods_cm], salt, .. } = payment;
                let m = notes.self_settled(payment, self.slot())?;
                let legs = vec![leg(p.notes, m.after.commitment(), 0, (p.shielded.asset, 0), Auth::Claimed)];
                self.notes_made(m.after, [money_cm, goods_cm], vec![money_record.clone(), goods_record.clone()]);
                self.run(&Transaction { salt, legs, ..Transaction::default() }, vec![Proof::Shielded(Box::new(m.leg))])?;
                Ok(json!({ "escrow_cm": hex::encode(escrow_cm), "money": hex::encode(money_cm), "goods": hex::encode(goods_cm) }))
            }
            MempoolAction::ShieldedRenew { kept, rest, .. } => {
                let p = env.pool.as_ref().ok_or("no shielded account")?;
                let spend = *beside.spend.ok_or("not a spend")?;
                let notes = self.state.notes.as_deref().ok_or("no shielded account")?;
                recorded(Some(kept), &spend.made[0])?;
                recorded(Some(rest), &spend.made[1])?;
                let account = vk_account(self.batch.ledger(), &p.notes)?;
                let salt = [account.nonce, RENEW_SALT, 0, 0];
                let (made, nfs) = (spend.made, spend.nullifiers);
                let binding = renew_binding(&notes.scope());
                let (after, proof) = if p.shielded.is_masp() {
                    if !env.proved || env.code_below().is_err() || account.vk != wide(&private_notes::masp_vk(&p.shielded)?) {
                        return Err("the notes account is not registered under this MASP program".into());
                    }
                    if nfs.iter().any(|nf| self.is_spent(nf)) || !notes.anchors().contains(&spend.anchor) {
                        return Err("spent MASP note or expired anchor".into());
                    }
                    spend.check_machine(&notes.scope(), (&[0; 32], 0), &binding)?;
                    let place = panzk_zkvm::solana_squared::step::closing::Place {
                        nonce: account.nonce, tx: tx_of(&salt, &[], [p.notes].into_iter()),
                        inst: env.inst, key: p.notes, slot: self.slot(),
                    };
                    let m = notes.renewed(spend.clone(), salt, place.slot)?;
                    let seed = env.seed(b"masp-renew/v1", &[&spend.to_bytes(), &account.nonce.to_le_bytes()]);
                    let (view, leg) = private_notes::masp_renew(notes.view(), &p.shielded, place, salt, &spend, &m.leg.routed, seed)?;
                    if view.commitment() != m.after.commitment() {
                        return Err("MASP renewal disagrees with the note archive".into());
                    }
                    (m.after, leg.proof()?)
                } else {
                    fresh(env, self, notes, &spend, 0, &binding)?;
                    let m = notes.renewed(spend, salt, self.slot())?;
                    (m.after, Proof::Shielded(Box::new(m.leg)))
                };
                let legs = vec![leg(p.notes, after.commitment(), 0, (p.shielded.asset, 0), Auth::Claimed)];
                self.notes_made(after, made, vec![kept.clone(), rest.clone()]);
                self.spent(&p.shielded, nfs);
                self.run(&Transaction { salt, legs, ..Transaction::default() }, vec![proof])?;
                Ok(json!({ "commitment": hex::encode(made[0]) }))
            }
            MempoolAction::ShieldedConsolidate { kept, .. } => {
                let p = env.pool.as_ref().ok_or("no shielded account")?;
                let consolidation = *beside.merge.ok_or("not a consolidation")?;
                let notes = self.state.notes.as_deref().ok_or("no shielded account")?;
                recorded(Some(kept), &consolidation.out_cm)?;
                fresh_consolidate(env, self, notes, &consolidation, &consolidate_binding(&notes.scope()))?;
                let salt = [vk_account(self.batch.ledger(), &p.notes)?.nonce, CONSOLIDATE_SALT, 0, 0];
                let out_cm = consolidation.out_cm;
                let nfs = consolidation.active_nullifiers();
                let m = notes.consolidated(consolidation, salt, self.slot())?;
                let legs = vec![leg(p.notes, m.after.commitment(), 0, (p.shielded.asset, 0), Auth::Claimed)];
                self.notes_made(m.after, [out_cm], vec![kept.clone()]);
                self.spent(&p.shielded, nfs);
                self.run(&Transaction { salt, legs, ..Transaction::default() }, vec![Proof::Shielded(Box::new(m.leg))])?;
                Ok(json!({ "commitment": hex::encode(out_cm) }))
            }
            MempoolAction::PayWordOpen { channel_record, change_record, .. } => {
                let p = env.pool.as_ref().ok_or("no shielded account")?;
                let spend = *beside.spend.ok_or("not a spend")?;
                let notes = self.state.notes.as_deref().ok_or("no shielded account")?;
                if let Some(r) = channel_record {
                    recorded(Some(r), &spend.made[0])?;
                }
                if let Some(r) = change_record {
                    recorded(Some(r), &spend.made[1])?;
                }
                fresh(env, self, notes, &spend, 0, &renew_binding(&notes.scope()))?;
                let salt = [vk_account(self.batch.ledger(), &p.notes)?.nonce, RENEW_SALT, 0, 0];
                let (made, nfs) = (spend.made, spend.nullifiers);
                let m = notes.renewed(spend, salt, self.slot())?;
                let legs = vec![leg(p.notes, m.after.commitment(), 0, (p.shielded.asset, 0), Auth::Claimed)];
                let recs = channel_record.iter().chain(change_record).cloned().collect();
                let leaf_start = self.state.leaves.len() + self.history.added.leaves.len();
                self.notes_made(m.after, made, recs);
                self.spent(&p.shielded, nfs);
                self.run(&Transaction { salt, legs, ..Transaction::default() }, vec![Proof::Shielded(Box::new(m.leg))])?;
                Ok(json!({
                    "channelCommitment": hex::encode(made[0]),
                    "changeCommitment": hex::encode(made[1]),
                    "channelLeafIndex": dec(leaf_start as u64),
                }))
            }
            MempoolAction::PayWordSettle { payee_record, refund_record, .. } => {
                let p = env.pool.as_ref().ok_or("no shielded account")?;
                let settlement = *beside.payword.ok_or("not a PayWord settlement")?;
                let notes = self.state.notes.as_deref().ok_or("no shielded account")?;
                for (cm, r) in [(&settlement.payee_proceeds_cm, payee_record), (&settlement.payer_refund_cm, refund_record)] {
                    if *cm != [0; 32] {
                        recorded(r.as_ref(), cm)?;
                    } else if r.is_some() {
                        return Err("unexpected record for an empty PayWord output".into());
                    }
                }
                if self.is_spent(&settlement.nullifier) {
                    return Err("a channel already settled or refunded".into());
                }
                if !notes.anchors().contains(&settlement.anchor) {
                    return Err("a PayWord settlement under a root the account does not keep".into());
                }
                let slot = self.slot();
                let scope = notes.scope();
                let binding = payword_binding(&scope);
                let on_l1 = p.shielded.on_l1();
                env.checked(|| settlement.check_at(&scope, &binding, slot, env.profile(), on_l1))?;
                let salt = [vk_account(self.batch.ledger(), &p.notes)?.nonce, PAYWORD_SALT, 0, 0];
                let nf = settlement.nullifier;
                let payee_cm = settlement.payee_proceeds_cm;
                let refund_cm = settlement.payer_refund_cm;
                let mode = settlement.settle_mode;
                let made = settlement.output_commitments();
                let m = notes.payword_settled(settlement, salt, slot)?;
                let legs = vec![leg(p.notes, m.after.commitment(), 0, (p.shielded.asset, 0), Auth::Claimed)];
                let recs = payee_record.iter().chain(refund_record).cloned().collect();
                self.notes_made(m.after, made, recs);
                self.spent(&p.shielded, [nf]);
                self.run(&Transaction { salt, legs, ..Transaction::default() }, vec![Proof::Shielded(Box::new(m.leg))])?;
                Ok(json!({
                    "nullifier": hex::encode(nf),
                    "payeeCommitment": hex::encode(payee_cm),
                    "refundCommitment": hex::encode(refund_cm),
                    "settleMode": dec(mode),
                }))
            }
            MempoolAction::BridgeMint { mint_hex, decimals } => {
                let mint = key_of(&decode_hex_exact("mint_hex", mint_hex)?);
                self.batch.register_bridge(mint, *decimals).map_err(why)?;
                Ok(json!({ "asset": dec(l1_asset(&mint, *decimals)) }))
            }
            MempoolAction::TokensOut { salt, from, from_new_commitment, mint_hex, decimals, amount, to_hex, fee, auth_hex, signer_pubkey_hex } => {
                let (exit, asset) = tokens_up(mint_hex, *decimals, *amount, to_hex)?;
                let (auth, shown) = authority(auth_hex, signer_pubkey_hex.as_deref())?;
                let legs = vec![leg(*from, *from_new_commitment, -signed(*fee)?, (asset, -signed(*amount)?), auth)];
                self.run(&Transaction { salt: *salt, legs, exits: vec![exit], fee: *fee, writes: vec![] }, shown.into_iter().collect())?;
                none
            }
            MempoolAction::ShieldedTokensOut { salt, mint_hex, decimals, amount, to_hex, change, .. } => {
                let p = env.pool.as_ref().ok_or("no shielded account")?;
                let (exit, asset) = tokens_up(mint_hex, *decimals, *amount, to_hex)?;
                if !p.shielded.allows_asset(asset) || asset == NATIVE {
                    return Err("the shielded account has no notes of this mint".into());
                }
                let spend = *beside.spend.ok_or("not a spend")?;
                let notes = self.state.notes.as_deref().ok_or("no shielded account")?;
                recorded(change.as_ref(), &spend.made[0])?;
                let tx = tx_of(salt, &[exit], std::iter::once(p.notes));
                fresh_of(env, self, notes, &spend, (asset, *amount), &panzk_zkvm::solana_squared::shielded_note::pay_binding(&notes.scope(), &tx, *amount))?;
                let (made, nfs) = (spend.made, spend.nullifiers);
                let m = if p.shielded.is_masp() {
                    notes.paid_asset(asset, spend, *amount, *salt, Opening { exits: vec![exit], keys: vec![p.notes] }, self.slot())?
                } else {
                    notes.paid_right(spend, *amount, *salt, Opening { exits: vec![exit], keys: vec![p.notes] }, self.slot())?
                };
                let delta_asset = m.deltas.iter().find(|d| d.asset == asset).map_or(m.moved[1], |d| d.delta);
                let legs = vec![leg(p.notes, m.after.commitment(), m.moved[0], (asset, delta_asset), Auth::Claimed)];
                self.notes_made(m.after, made, change.iter().cloned().collect());
                self.spent(&p.shielded, nfs);
                self.run(&Transaction { salt: *salt, legs, exits: vec![exit], ..Transaction::default() }, vec![Proof::Shielded(Box::new(m.leg))])?;
                Ok(json!({ "commitments": made.map(hex::encode) }))
            }
            MempoolAction::ShieldedExit { to_hex, lamports, fee, change, .. } => {
                let p = env.pool.as_ref().ok_or("no shielded account")?;
                let (to, spend) = (decode_hex_exact::<32>("to_hex", to_hex)?, *beside.spend.ok_or("not a spend")?);
                let out = lamports.checked_add(*fee).filter(|n| *n < LIMIT && *lamports != 0).ok_or("an amount")?;
                let notes = self.state.notes.as_deref().ok_or("no shielded account")?;
                recorded(change.as_ref(), &spend.made[0])?;
                fresh(env, self, notes, &spend, out, &exit_binding(&notes.scope(), &key_of(&to), *lamports, *fee))?;
                let salt = [vk_account(self.batch.ledger(), &p.notes)?.nonce, EXIT_SALT, 0, 0];
                let (made, nfs) = (spend.made, spend.nullifiers);
                let m = notes.exited(spend, key_of(&to), *lamports, *fee, salt, self.slot())?;
                let legs = vec![leg(p.notes, m.after.commitment(), m.moved[0], (p.shielded.asset, m.moved[1]), Auth::Claimed)];
                self.notes_made(m.after, made, change.iter().cloned().collect());
                self.spent(&p.shielded, nfs);
                let t = Transaction { salt, legs, exits: vec![Crossing::value(key_of(&to), *lamports)], fee: *fee, writes: vec![] };
                self.run(&t, vec![Proof::Shielded(Box::new(m.leg))])?;
                Ok(json!({ "lamports": dec(*lamports), "seq": dec(self.state.seq) }))
            }
            MempoolAction::SettleChild { child, above, arrivals, calls, batch_hex, l1_proof_hex } => {
                self.settle_child(env, *child, above, arrivals, calls, batch_hex, l1_proof_hex.as_deref()).map(|()| Value::Null)
            }
            MempoolAction::SettleBelow(s) => self.settle_below(env, s),
            MempoolAction::TreasuryCreate { owner_pubkey_hex, floor_hex, circuit_code_hex, statement_words, zolean_cert_hex } => {
                if env.proved {
                    return Err("committee-checked Proof::Floor contract creation is disabled on L1ZkProof; register a bound ProvenKey contract (`AcrossProof::Contract` / `AcrossProof::Proven`) or Mosaic venue".into());
                }
                let desc = VkDesc::Vault {
                    floor: decode_hex_exact("floor_hex", floor_hex)?,
                    circuit: circuit_of(circuit_code_hex)?,
                    owner: decode_hex_exact("owner_pubkey_hex", owner_pubkey_hex)?,
                };
                let VkDesc::Vault { floor, circuit, .. } = &desc else { unreachable!("a treasury's key") };
                self.state.admitted.insert((*floor, *circuit));
                let (vk, floor) = (vk_of(&desc), short(floor));
                self.register(vk);
                let key = self.batch.create(vk, Some(floor), short(&vault::commitment(0)), 0).map_err(why)?;
                self.proofs.push(Some(Proof::Floor { desc, admission: Some((statement_words.clone(), unhex("zolean_cert_hex", zolean_cert_hex)?)) }));
                Ok(json!({ "address_hex": hex::encode(address_of(&key)) }))
            }
            MempoolAction::TreasuryPay { address_hex, payouts, vault_proof_wire_hex, .. } => {
                let raw = unhex("a treasury's proof", vault_proof_wire_hex)?;
                let Some(Proof::Vault(p)) = read_claim_proof(&mut BinReader::new(&raw)) else { return Err("not a treasury's proof".into()) };
                if !self.state.admitted.contains(&(p.floor, p.circuit)) {
                    return Err("a circuit not admitted for the floor".into());
                }
                let exits = payouts.iter().map(|(to, n)| Ok(Crossing::value(key_of(&decode_hex_exact("a recipient", to)?), *n))).collect::<Result<Vec<_>, String>>()?;
                let total = exits.iter().try_fold(0u64, |s, e| s.checked_add(e.n)).ok_or("an amount")?;
                let key = key_of(&decode_hex_exact("address_hex", address_hex)?);
                let salt = [vk_account(self.batch.ledger(), &key)?.nonce, 0, 0, 0];
                let legs = vec![leg(key, short(&vault::commitment(p.after)), -signed(total)?, (NATIVE, 0), Auth::Claimed)];
                self.run(&Transaction { salt, legs, exits, ..Transaction::default() }, vec![Proof::Vault(p)])?;
                none
            }
            MempoolAction::TreasuryUpgrade {
                address_hex, current_desc_wire_hex, next_circuit_code_hex, next_floor_hex, owner_pubkey_hex, consent_signature_hex, statement_words, zolean_cert_hex,
            } => {
                let raw = unhex("a treasury's key", current_desc_wire_hex)?;
                let now = read_vk_desc(&mut BinReader::new(&raw)).ok_or("not a treasury's key")?;
                let next = VkDesc::Vault {
                    floor: decode_hex_exact("next_floor_hex", next_floor_hex)?,
                    circuit: circuit_of(next_circuit_code_hex)?,
                    owner: decode_hex_exact("owner_pubkey_hex", owner_pubkey_hex)?,
                };
                let (vk, key) = (vk_of(&next), key_of(&decode_hex_exact("address_hex", address_hex)?));
                let floor = vk_account(self.batch.ledger(), &key)?.floor.is_some();
                self.register(vk);
                self.batch.upgrade(key, vk, Auth::Claimed).map_err(why)?;
                self.proofs.push(Some(Proof::Signed { desc: now, signature: decode_hex_exact("consent_signature_hex", consent_signature_hex)? }));
                if floor {
                    if let VkDesc::Vault { floor, circuit, .. } = &next {
                        self.state.admitted.insert((*floor, *circuit));
                    }
                    let cert = zolean_cert_hex.as_deref().map(|c| unhex("zolean_cert_hex", c)).transpose()?;
                    self.proofs.push(Some(Proof::Floor { desc: next, admission: statement_words.clone().zip(cert) }));
                }
                none
            }
            MempoolAction::AgileCreate { first_hex } => {
                if env.proved {
                    return Err("committee-checked Proof::Floor contract creation is disabled on L1ZkProof; register a bound ProvenKey contract (`AcrossProof::Contract` / `AcrossProof::Proven`) or Mosaic venue".into());
                }
                let first = agile::First::from_bytes(&unhex("how an account begins", first_hex)?).ok_or("not how an account begins")?;
                let held = first.held()?;
                let vk = vk_of(&VkDesc::Agile(Box::new(first.terms.clone())));
                self.register(vk);
                let key = self.batch.create(vk, Some(short(&first.terms.floor_digest())), short(&held.commitment()), 0).map_err(why)?;
                self.state.cells.insert(key, Evolving { terms: first.terms.clone(), held, state: (first.terms.store == agile::Store::Opened).then(|| first.state.clone()) });
                self.proofs.push(Some(Proof::AgileFirst(Box::new(first))));
                Ok(json!({ "address_hex": hex::encode(address_of(&key)) }))
            }
            MempoolAction::AgileMove { address_hex, salt, move_hex, shown_hex, exits, fee, other, other_new_commitment, auth_hex, signer_pubkey_hex } => {
                let action = agile::Move::from_bytes(&unhex("a move", move_hex)?).ok_or("not a move of such an account")?;
                let key = key_of(&decode_hex_exact("address_hex", address_hex)?);
                let c = self.state.cells.get(&key).cloned().ok_or("no such account there")?;
                let shown = c.state.or(crate::agile::state_of(shown_hex)?);
                let after = c.held.after(&c.terms, shown.as_deref(), &action)?;
                let amount = |n: i128| i64::try_from(n).ok().filter(|n| n.unsigned_abs() < LIMIT).ok_or("an amount");
                let lamports = amount(net(&after.gains, NATIVE))?;
                let mut tokens = after.gains.iter().filter(|g| g.0 != NATIVE && g.1 != 0);
                let token = tokens.next().map_or(Ok((NATIVE, 0)), |g| amount(g.1).map(|n| (g.0, n)))?;
                if tokens.next().is_some() {
                    return Err("two assets beside lamports in one step".into());
                }
                let mut legs = vec![leg(key, short(&after.held.commitment()), lamports, token, Auth::Claimed)];
                let mut proofs = vec![Proof::Agile(Box::new(AgileLeg { terms: c.terms.clone(), before: c.held, state: shown, action }))];
                let gone = exits.iter().map(|e| e.1 as i128).sum::<i128>() + *fee as i128;
                if let Some(k) = other {
                    let (auth, shown) = authority(auth_hex, signer_pubkey_hex.as_deref())?;
                    let theirs = amount(-(lamports as i128) - gone)?;
                    // Claimed legs consume proofs in transaction order. A one-time
                    // signature travels on the leg itself and consumes no proof.
                    let at = usize::from(theirs >= 0);
                    legs.insert(at, leg(*k, *other_new_commitment, theirs, (token.0, -token.1), auth));
                    if let Some(proof) = shown {
                        proofs.insert(at, proof);
                    }
                }
                let exits = exits.iter().map(|(to, n)| Ok(Crossing::value(key_of(&decode_hex_exact("an exit's address", to)?), *n))).collect::<Result<Vec<_>, String>>()?;
                self.run(&Transaction { salt: *salt, legs, exits, fee: *fee, ..Transaction::default() }, proofs)?;
                self.state.cells.insert(key, Evolving { terms: c.terms, held: after.held, state: after.state });
                Ok(json!({ "gained": lamports.to_string() }))
            }
            MempoolAction::BountyCreate { terms_hex, circuit_code_hex, statement_words, zolean_cert_hex } => {
                if env.proved {
                    return Err("committee-checked Proof::Floor contract creation is disabled on L1ZkProof; register a bound ProvenKey contract (`AcrossProof::Contract` / `AcrossProof::Proven`) or Mosaic venue".into());
                }
                let raw = unhex("a contract's terms", terms_hex)?;
                let mut r = BinReader::new(&raw);
                let terms = read_bounty_terms(&mut r).filter(|_| r.is_empty()).ok_or("not a contract's terms")?;
                let first = Contract::new(circuit("the first circuit", circuit_code_hex)?);
                if first.commitment() != terms.first() {
                    return Err("another circuit than the contract's terms name".into());
                }
                let (desc, floor) = (VkDesc::Bounty(terms), short(&terms.floor_digest()));
                let vk = vk_of(&desc);
                self.register(vk);
                let key = self.batch.create(vk, Some(floor), short(&first.commitment()), 0).map_err(why)?;
                self.proofs.push(Some(Proof::Floor { desc, admission: Some((statement_words.clone(), unhex("zolean_cert_hex", zolean_cert_hex)?)) }));
                self.state.contracts.insert(key, (terms, first));
                Ok(json!({ "address_hex": hex::encode(address_of(&key)) }))
            }
            MempoolAction::BountyFund { address_hex, salt, principal, bounty, fee, from, from_new_commitment, auth_hex, signer_pubkey_hex } => {
                let gone = principal.checked_add(*bounty).and_then(|n| n.checked_add(*fee)).ok_or("an amount")?;
                let (terms, now) = self.state.contracts.get(&key_of(&decode_hex_exact("address_hex", address_hex)?)).ok_or("no contract there")?;
                crate::bounty::may_fund(&terms.floor, terms.reward, now, *principal, *bounty)?;
                let (auth, shown) = authority(auth_hex, signer_pubkey_hex.as_deref())?;
                let (theirs, proof, _) = self.contract(address_hex, bounty::Move::Fund { principal: *principal, bounty: *bounty })?;
                let legs = vec![leg(*from, *from_new_commitment, -signed(gone)?, (NATIVE, 0), auth), theirs];
                self.run(&Transaction { salt: *salt, legs, fee: *fee, ..Transaction::default() }, shown.into_iter().chain([proof]).collect())?;
                none
            }
            MempoolAction::BountyPay { address_hex, to_hex, lamports, wires_hex, signature_hex } => {
                let key = key_of(&decode_hex_exact("address_hex", address_hex)?);
                let wires = match wires_hex {
                    Some(w) => unhex("wires", w)?,
                    None => self.state.contracts.get(&key).ok_or("no contract there")?.1.wires(*lamports)?,
                };
                let action = bounty::Move::Pay { lamports: *lamports, wires, signature: decode_hex_exact("signature_hex", signature_hex)? };
                let (theirs, proof, _) = self.contract(address_hex, action)?;
                let salt = [vk_account(self.batch.ledger(), &key)?.nonce, 0, 0, 0];
                let exits = vec![Crossing::value(key_of(&decode_hex_exact("to_hex", to_hex)?), *lamports)];
                self.run(&Transaction { salt, legs: vec![theirs], exits, ..Transaction::default() }, vec![proof])?;
                none
            }
            MempoolAction::BountyImprove { address_hex, salt, next_circuit_code_hex, zolean_cert_hex, to, to_new_commitment, auth_hex, signer_pubkey_hex } => {
                let action = bounty::Move::Improve { next: circuit("the next circuit", next_circuit_code_hex)?, cert: unhex("zolean_cert_hex", zolean_cert_hex)? };
                let (auth, shown) = authority(auth_hex, signer_pubkey_hex.as_deref())?;
                let (theirs, proof, gain) = self.contract(address_hex, action)?;
                let legs = vec![theirs, leg(*to, *to_new_commitment, -gain, (NATIVE, 0), auth)];
                self.run(&Transaction { salt: *salt, legs, ..Transaction::default() }, [proof].into_iter().chain(shown).collect())?;
                Ok(json!({ "prize": dec(gain.unsigned_abs()) }))
            }
            MempoolAction::KernelBountyCreate { terms_hex, slbc_hex, slrn_hex } => {
                if env.proved && env.closes_nothing() {
                    return Err("a proved kernel bounty requires a recursive proof vault".into());
                }
                let raw = unhex("a kernel contract's terms", terms_hex)?;
                let mut r = BinReader::new(&raw);
                let terms = read_kernel_bounty_terms(&mut r).filter(|_| r.is_empty()).ok_or("not a kernel contract's terms")?;
                if !terms.fits() {
                    return Err("invalid kernel bounty terms".into());
                }
                let first = KernelContract::new(unhex("slbc_hex", slbc_hex)?, unhex("slrn_hex", slrn_hex)?);
                first.direct(&terms)?;
                let key = if env.proved {
                    panzk_zkvm::solana_squared::bounty::port::lane18_compatible(&first.slbc, &first.slrn)?;
                    let vk = crate::kernel_bounty_proved::vk(&terms)?;
                    self.register(vk);
                    self.batch.create(vk, None, short(&first.commitment(&terms)?), 0).map_err(why)?
                } else {
                    let (desc, floor) = (VkDesc::KernelBounty(terms), short(&terms.floor_digest()));
                    let vk = vk_of(&desc);
                    self.register(vk);
                    let key = self.batch.create(vk, Some(floor), short(&first.commitment(&terms)?), 0).map_err(why)?;
                    self.proofs.push(Some(Proof::Floor { desc, admission: None }));
                    key
                };
                self.state.kernel_contracts.insert(key, (terms, first));
                Ok(json!({ "address_hex": hex::encode(address_of(&key)) }))
            }
            MempoolAction::KernelBountyFund { address_hex, salt, principal, bounty, fee, from, from_new_commitment, auth_hex, signer_pubkey_hex } => {
                let gone = principal.checked_add(*bounty).and_then(|n| n.checked_add(*fee)).ok_or("an amount")?;
                let (auth, shown) = authority(auth_hex, signer_pubkey_hex.as_deref())?;
                let key = key_of(&decode_hex_exact("address_hex", address_hex)?);
                let bound = self.state.kernel_contracts.get(&key).is_some_and(|(t, _)| crate::kernel_bounty_proved::is_bound(self.batch.ledger(), &key, t));
                if bound {
                    if !env.proved || env.closes_nothing() {
                        return Err("a proved kernel bounty requires a recursive proof vault".into());
                    }
                    let (terms, before) = self.state.kernel_contracts.get(&key).cloned().ok_or("no kernel contract there")?;
                    let tx = tx_of(salt, &[], [*from, key].into_iter());
                    let transition = crate::kernel_bounty_proved::check_fund(self, env, key, terms, &before, *principal, *bounty, tx)?;
                    let after = transition.after().clone();
                    let gain = transition.gain();
                    let theirs = leg(key, short(&after.commitment(&terms)?), gain, (NATIVE, 0), Auth::Claimed);
                    let legs = vec![leg(*from, *from_new_commitment, -signed(gone)?, (NATIVE, 0), auth), theirs];
                    let start = self.batch.claims().len();
                    let mut proofs: Vec<Option<Proof>> = shown.into_iter().map(Some).collect();
                    let pending_idx = start + proofs.len();
                    proofs.push(None);
                    self.run_shown(&Transaction { salt: *salt, legs, fee: *fee, ..Transaction::default() }, proofs)?;
                    if self.batch.claims().get(pending_idx) != Some(&transition.claim()) {
                        return Err("mismatched kernel bounty fund claim".into());
                    }
                    self.state.kernel_contracts.insert(key, (terms, after));
                    crate::kernel_bounty_proved::stage(self, pending_idx, terms, transition);
                    none
                } else {
                    let (theirs, proof, _) = self.kernel_contract(address_hex, KernelMove::Fund { principal: *principal, bounty: *bounty }, *salt, KernelPayout::Above, None)?;
                    let legs = vec![leg(*from, *from_new_commitment, -signed(gone)?, (NATIVE, 0), auth), theirs];
                    self.run(&Transaction { salt: *salt, legs, fee: *fee, ..Transaction::default() }, shown.into_iter().chain([proof]).collect())?;
                    none
                }
            }
            MempoolAction::KernelBountyPay { address_hex, to_hex, lamports, signature_hex } => {
                self.kernel_release(env, true, address_hex, to_hex, *lamports, signature_hex)?;
                none
            }
            MempoolAction::KernelBountyRefund { address_hex, to_hex, lamports, signature_hex } => {
                self.kernel_release(env, false, address_hex, to_hex, *lamports, signature_hex)?;
                none
            }
            MempoolAction::KernelBountyImprove { address_hex, salt, slbc_hex, slrn_hex, certificate_hex, finder_hex, to, to_new_commitment, auth_hex, signer_pubkey_hex } => {
                let finder = decode_hex_exact("finder_hex", finder_hex)?;
                let key = key_of(&decode_hex_exact("address_hex", address_hex)?);
                let bound = self.state.kernel_contracts.get(&key).is_some_and(|(t, _)| crate::kernel_bounty_proved::is_bound(self.batch.ledger(), &key, t));
                if bound {
                    if !env.proved || env.closes_nothing() {
                        return Err("a proved kernel bounty requires a recursive proof vault".into());
                    }
                    let (terms, before) = self.state.kernel_contracts.get(&key).cloned().ok_or("no kernel contract there")?;
                    let slbc = unhex("slbc_hex", slbc_hex)?;
                    let slrn = unhex("slrn_hex", slrn_hex)?;
                    let certificate = unhex("certificate_hex", certificate_hex)?;
                    match *to {
                        Some(to_key) => {
                            let auth_s = auth_hex.as_deref().ok_or("missing auth_hex for L2 finder payout")?;
                            let (auth, shown) = authority(auth_s, signer_pubkey_hex.as_deref())?;
                            let transition = crate::kernel_bounty_proved::check_improve(
                                self, env, key, terms, &before, slbc, slrn, &certificate, finder, *salt, KernelPayout::Here(to_key),
                            )?;
                            let after = transition.after().clone();
                            let gain = transition.gain();
                            let theirs = leg(key, short(&after.commitment(&terms)?), gain, (NATIVE, 0), Auth::Claimed);
                            let legs = vec![theirs, leg(to_key, to_new_commitment.unwrap_or(PLAIN), -gain, (NATIVE, 0), auth)];
                            let pending_idx = self.batch.claims().len();
                            let proofs: Vec<Option<Proof>> = std::iter::once(None).chain(shown.into_iter().map(Some)).collect();
                            self.run_shown(&Transaction { salt: *salt, legs, ..Transaction::default() }, proofs)?;
                            if self.batch.claims().get(pending_idx) != Some(&transition.claim()) {
                                return Err("mismatched kernel bounty improve claim".into());
                            }
                            self.state.kernel_contracts.insert(key, (terms, after));
                            crate::kernel_bounty_proved::stage(self, pending_idx, terms, transition);
                            Ok(json!({ "prize": dec(gain.unsigned_abs()), "finder": hex::encode(finder) }))
                        }
                        None => {
                            let transition = crate::kernel_bounty_proved::check_improve(
                                self, env, key, terms, &before, slbc, slrn, &certificate, finder, *salt, KernelPayout::Above,
                            )?;
                            let after = transition.after().clone();
                            let gain = transition.gain();
                            let prize = gain.unsigned_abs();
                            let theirs = leg(key, short(&after.commitment(&terms)?), gain, (NATIVE, 0), Auth::Claimed);
                            let exits = if prize > 0 { vec![Crossing::value(key_of(&finder), prize)] } else { vec![] };
                            let pending_idx = self.batch.claims().len();
                            self.run_shown(&Transaction { salt: *salt, legs: vec![theirs], exits, ..Transaction::default() }, vec![None])?;
                            if self.batch.claims().get(pending_idx) != Some(&transition.claim()) {
                                return Err("mismatched kernel bounty improve claim".into());
                            }
                            self.state.kernel_contracts.insert(key, (terms, after));
                            crate::kernel_bounty_proved::stage(self, pending_idx, terms, transition);
                            Ok(json!({ "prize": dec(prize), "finder": hex::encode(finder) }))
                        }
                    }
                } else {
                    let action = KernelMove::Improve {
                        slbc: unhex("slbc_hex", slbc_hex)?,
                        slrn: unhex("slrn_hex", slrn_hex)?,
                        certificate: unhex("certificate_hex", certificate_hex)?,
                        finder,
                    };
                    match *to {
                        Some(to_key) => {
                            let auth_s = auth_hex.as_deref().ok_or("missing auth_hex for L2 finder payout")?;
                            let (auth, shown) = authority(auth_s, signer_pubkey_hex.as_deref())?;
                            let (theirs, proof, gain) = self.kernel_contract(address_hex, action, *salt, KernelPayout::Here(to_key), None)?;
                            let legs = vec![theirs, leg(to_key, to_new_commitment.unwrap_or(PLAIN), -gain, (NATIVE, 0), auth)];
                            self.run(&Transaction { salt: *salt, legs, ..Transaction::default() }, [proof].into_iter().chain(shown).collect())?;
                            Ok(json!({ "prize": dec(gain.unsigned_abs()), "finder": hex::encode(finder) }))
                        }
                        None => {
                            let (theirs, proof, gain) = self.kernel_contract(address_hex, action, *salt, KernelPayout::Above, None)?;
                            let prize = gain.unsigned_abs();
                            let exits = if prize > 0 { vec![Crossing::value(key_of(&finder), prize)] } else { vec![] };
                            self.run(&Transaction { salt: *salt, legs: vec![theirs], exits, ..Transaction::default() }, vec![proof])?;
                            Ok(json!({ "prize": dec(prize), "finder": hex::encode(finder) }))
                        }
                    }
                }
            }
            MempoolAction::AgentCreate { terms_hex, mind_hex, number, brain } => {
                let terms = agent::Terms::from_bytes(&unhex("an agent's terms", terms_hex)?).filter(agent::Terms::fits).ok_or("not an agent's terms")?;
                if !terms.beacon.takes_cut(self.state.tip.slot) {
                    return Err("the agent's beacon has already reached its last slot".into());
                }
                let first = Agent::new(Mind::from_bytes(&unhex("a mind", mind_hex)?).ok_or("not a mind")?);
                if !terms.suits(&first.mind) {
                    return Err("terms under which a brain cannot read every letter, or nobody has the time to prove what it says".into());
                }
                if let Mind::Vk(key) = &first.mind {
                    if env.proved && env.world.agents.brain_shape.is_none() {
                        return Err("no verifier.desc for agents with a brain on this network".into());
                    }
                    if env.world.agents.brain_shape.is_some() {
                        if !env.proved || !env.claimless {
                            return Err("a hiding brain needs a proof network".into());
                        }
                        if brain.is_none() && !self.state.brains.contains_key(key) {
                            let local = crate::agent::rebalancer()?;
                            if local.digest() != *key || self.state.brains.len() >= MOST_BRAINS {
                                return Err("no room or no installed brain for this pin".into());
                            }
                            self.state.brains.insert(*key, local);
                        }
                    } else if brain.as_ref().is_some_and(|b| b.slbc_hex.get(..16).is_some_and(|h| h.eq_ignore_ascii_case("5353514248443031"))) {
                        return Err("a hiding brain needs a proof network".into());
                    }
                }
                self.keep_brain(brain.as_ref(), &first.mind)?;
                self.has_brain(env, &first.mind)?;
                let shape = env.world.agents.shape_of(&first.mind);
                if env.claimless && shape.is_none() {
                    return Err("this network settles by proofs, and its manifest names no proof of an agent's moves".into());
                }
                let desc = VkDesc::Agent(terms.clone(), first.mind.clone(), shape);
                let vk = vk_of(&desc);
                self.register(vk);
                // The key of an agent whose moves proofs show takes no other leg, so it needs no floor, which only a committee could check.
                let floor = if shape.is_some() {
                    let brain = if let Mind::Vk(k) = &first.mind { self.state.brains.get(k).or_else(|| env.world.agents.brain(k)) } else { None };
                    agent::provable(&terms, &first.mind, brain.map(|b| &**b))?;
                    None
                } else {
                    Some(short(&terms.floor_digest()))
                };
                let key = self.batch.create(vk, floor, short(&first.commitment()), *number).map_err(why)?;
                if floor.is_some() {
                    self.proofs.push(Some(Proof::Floor { desc, admission: None }));
                }
                self.state.agents.insert(key, AgentKept { terms, agent: first, last: None });
                Ok(json!({ "address_hex": hex::encode(address_of(&key)) }))
            }
            MempoolAction::AgentMove { address_hex, what, number, with } => self.agent(env, key_of(&decode_hex_exact("address_hex", address_hex)?), what, *number, with.as_ref()),
            MempoolAction::Message { .. } if env.proves_runs => Err(POST_IT.into()),
            MempoolAction::Message { message_hex, signatures_hex } => {
                let signatures = signatures_hex.iter().map(|s| decode_hex_exact("a signature", s)).collect::<Result<_, _>>()?;
                self.message(env, &unhex("a message", message_hex)?, signatures, None, |b, t| b.transaction(t))?;
                none
            }
            MempoolAction::DeployProgram { elf_hex, number, fee, payer, payer_new_commitment, auth_hex, signer_pubkey_hex, at } => self.deploy(env, &deployments::Asked {
                elf_hex, number: *number, fee: *fee, payer: *payer, payer_new_commitment: *payer_new_commitment, auth_hex, signer_pubkey_hex: signer_pubkey_hex.as_deref(), at: at.as_ref(),
            }),
            MempoolAction::Market { act } => self.market(env, act, beside.paid),
            MempoolAction::FissionOrder { .. } | MempoolAction::FlowCurveOrder { .. } => Err("trades run together".into()),
            MempoolAction::SealedGgEnvelope { .. } => Err("single-use GGM envelopes open in phase 3".into()),
            MempoolAction::Name { tx_hex } => {
                let payload = unhex("a name's transaction", tx_hex)?;
                self.apply_v2_name(env, &payload, false)?;
                Ok(Value::Null)
            }
            MempoolAction::WalletAuthority { turn_hex } => custody::run(self, env, unhex("wallet turn", turn_hex)?),
            MempoolAction::PortTurn { account, commitment, nonce, debit, fee, payee, salt, proof_hex } => {
                if !env.proved || env.code_below().is_err() {
                    return Err("the vault takes no program proofs".into());
                }
                let exits = port::exits(*debit, *fee, payee.as_ref())?;
                let shown = Proof::Proven(Box::new(panzk_zkvm::solana_squared::step::closing::ProgramCall::from_node_bytes(&unhex("a port's proof", proof_hex)?)?));
                // For the count that its devices signed: the account's, or a later one where a turn missed its slot.
                let legs = vec![leg(*account, *commitment, -signed(*debit)?, (NATIVE, 0), Auth::ClaimedFor(*nonce))];
                self.run(&Transaction { salt: *salt, legs, exits, fee: *fee, ..Transaction::default() }, vec![shown]).map(|()| Value::Null)
            }
            MempoolAction::Piece { given_hex, word_proof_hex } => {
                let raw = unhex("a piece", given_hex)?;
                if self.book.pending_studio.len() >= names::MOST_PIECES {
                    return Err("this batch has all the pieces it can: no room left for it in this one, send it for the next".into());
                }
                let (number, body, pending) = names::studio_bound::prepare_studio(
                    &env.bound_names,
                    &env.inst,
                    &self.state.names,
                    &mut self.state.studio,
                    &raw,
                    word_proof_hex.as_deref(),
                    env.of.profile,
                    &mut self.batch,
                    self.state.seq,
                )?;
                self.proofs.push(None);
                self.mark_recursive();
                self.book.record_studio(body, pending);
                self.run_check()?;
                Ok(json!({ "piece": number.to_string() }))
            }
            MempoolAction::Door { act } => {
                self.apply_credential(env, act)
            }
            MempoolAction::ReserveBlindTicket { .. } | MempoolAction::SubmitBlindOrder { .. } => Err("not an action of the ledger".into()),
        }
    }

    /// Apply the word or presentation now, including in an opened ticket.
    /// A later spend must see the issuer standing at its own position.
    fn apply_credential(&mut self, env: &Env, act: &doors::DoorAct) -> Result<Value, String> {
        if !env.proved || env.code_below().is_err() {
            return Err("bound credential doors require a proof-settled network with recursive roots".into());
        }
        let e = env.doors.as_ref().ok_or("this network has no credentials")?;
        let b = &e.bound;
        if !e.has_proved_credentials(self.batch.ledger()) {
            return Err("credential door account is not bound to its pinned verifying key".into());
        }
        let acc = vk_account(self.batch.ledger(), &b.account)?;
        let nonce = acc.nonce;
        let slot = self.slot();
        let cred_desc = crate::core::credential_descriptor()?;
        let cur_doors = self.state.doors.as_ref().ok_or("this network has no credentials")?;
        let mut next_doors = Doors::clone(cur_doors);
        let (entry, told, prepared) = next_doors.act(e, act, env.inst, nonce, slot, &cred_desc)?;
        match &prepared {
            doors::BoundDoorPrepared::Word(cand, auth) => {
                if let (Some(next_vk_hex), Some(change_sig_hex)) = (&auth.next_vk_hex, &auth.change_sig_hex) {
                    let next_vk = key_of(&decode_hex_exact::<32>("next_vk_hex", next_vk_hex)?);
                    let change_sig = Signature::from_bytes(&unhex("change_sig_hex", change_sig_hex)?)
                        .ok_or("malformed issuer step key rotation signature")?;
                    self.batch.change_key(b.issuer_acct, next_vk, change_sig).map_err(why)?;
                } else if auth.next_vk_hex.is_some() || auth.change_sig_hex.is_some() {
                    return Err("incomplete issuer step key rotation fields".into());
                }
                let sig = Signature::from_bytes(&unhex("signature_hex", &auth.signature_hex)?)
                    .ok_or("malformed issuer word step signature")?;
                let legs = vec![
                    StepLeg { key: b.account, commitment: cand.after.commitment(), moves: Moves::lamports(0), auth: Auth::Claimed },
                    StepLeg { key: b.issuer_acct, commitment: doors::ISSUER_FRESH, moves: Moves::lamports(0), auth: Auth::SignedUntil(sig, auth.until) },
                ];
                self.run_shown(&Transaction { salt: cand.salt, legs, ..Transaction::default() }, vec![None])?;
                self.run_check()?;
            }
            doors::BoundDoorPrepared::Pass(_) => return Err("a pass goes with what it lets in".into()),
            doors::BoundDoorPrepared::Act(cand, salt) => {
                let legs = vec![
                    StepLeg { key: b.account, commitment: cand.after.commitment(), moves: Moves::lamports(0), auth: Auth::Claimed },
                ];
                if self.first_programs != 0 {
                    return Err(format!("{NO_ROOM} for more than one credential action in a batch: send it for the next batch"));
                }
                self.run_shown(&Transaction { salt: *salt, legs, ..Transaction::default() }, vec![None])?;
                self.first_programs += 1;
            }
        }
        self.mark_recursive();
        let idx = self.batch.claims().len().checked_sub(1).ok_or("missing credential claim")?;
        self.pending_doors.push((idx, Arc::new(prepared)));
        self.book.push_door_entry(entry)?;
        self.state.doors = Some(Arc::new(next_doors));
        Ok(told)
    }

    /// Run the registration of an upload that L1 ordered, on a directory under proof, and say what came of it. It runs whole or not at all, and one that is good for nothing
    /// stops no batch. A lease is paid by the transaction that registers the name, so a name that is not registered has cost its payer nothing.
    ///
    /// **A batch without room is no refusal.** Whoever makes the batch says how many entries it takes in, and could crowd a name out by the ones before it: so that is an error of the
    /// batch, which is then made of fewer entries. An upload that has no room in a batch where nothing is before it never has.
    fn ordered_name(&mut self, env: &Env, op: &[u8]) -> Result<names::Outcome, String> {
        use panzk_zkvm::solana_squared::oblivious_directory_account::Refusal;
        let most = dsig_solana_wire::bridge_vault::MAX_EXITS.min(dsig_solana_wire::bridge_vault::MAX_EXITS_V3);
        // The deposit for this entry has already moved the inbox. Even
        // earlier entries with no claims consume space in the step proof.
        let alone = self.state.ledger.inbox.checked_add(1) == Some(self.batch.ledger().inbox);
        let full = std::cell::Cell::new(self.batch.exits().len() >= most);
        let refusals = self.state.names.v2.machine.receipts().len();
        let ran = self.try_append(|w| {
            w.apply_v2_name(env, op, true)?;
            w.fits(env).inspect_err(|_| full.set(true))
        });
        match ran {
            Ok(()) => Ok(match self.state.names.v2.machine.receipts().get(refusals).map(|r| r.reason) {
                None => names::Outcome::Done,
                Some(Refusal::KeyTaken) => names::Outcome::Taken,
                Some(Refusal::FeeSpent) => names::Outcome::FeeSpent,
                Some(_) => names::Outcome::Refused,
            }),
            Err(why) if full.get() && !alone => Err(format!("{NO_ROOM} for a name that L1 ordered: take in fewer of its entries ({why})")),
            // A lease that runs as a direct registration has no receipt where the name is somebody's.
            Err(_) if self.state.names.v2.has(op) => Ok(names::Outcome::Taken),
            Err(_) => Ok(names::Outcome::Refused),
        }
    }

    /// Set the directory up, register a name, change its record, or renew its lease. Each change is a claim of the batch, which the directory's program has run on here and the proposer proves
    /// at the end of the batch. A lease is paid in the transaction that registers the name. `ordered` is whether L1's queue brought it.
    fn apply_v2_name(&mut self, env: &Env, payload: &[u8], ordered: bool) -> Result<(), String> {
        use names::v2::{LeasePayment, Op};
        use panzk_zkvm::solana_squared::step::closing::directory::{EditWitness, lease_paid_tx, lease_pay_salt};

        if env.code_below().is_err() {
            return Err("the vault takes no program proofs".into());
        }
        let op = Op::decode(payload)?;
        let lease_payment: Option<LeasePayment> = match op {
            Op::Configure { ref setup, .. } => {
                self.state.names.v2.check_setup_pins(&env.directory_pins, setup)?;
                None
            }
            Op::Register { lease_payment, .. } => lease_payment,
        };

        // P4: enforce batch L1 exit cap before admitting another paid lease.
        if lease_payment.is_some() {
            let exit_cap = dsig_solana_wire::bridge_vault::MAX_EXITS
                .min(dsig_solana_wire::bridge_vault::MAX_EXITS_V3);
            if self.batch.exits().len() >= exit_cap {
                return Err(format!(
                    "batch L1 exit cap ({exit_cap}) reached: send lease for the next batch"
                ));
            }
        }

        let slot = self.slot();
        let bound = &env.bound_names;
        // The directory first: what it refuses has charged nobody.
        let edits = self.book.v2(&mut self.state.names, &env.naming_authority, slot, payload, ordered)?;
        let roster = self.state.names.v2.receipt_roster()?;
        let paid_edit_count = edits.iter().filter(|e| e.paid_stmt.is_some()).count();
        match (&lease_payment, paid_edit_count) {
            (Some(_), 1) | (None, 0) => {}
            (Some(_), 0) => {
                return Err("unexpected lease_payment on an unpaid directory operation".into());
            }
            (None, _) => {
                return Err("paid global handle operation requires lease_payment".into());
            }
            (Some(_), _) => {
                return Err("at most one paid edit per directory operation".into());
            }
        }

        let dir_key = names::account();
        let studio = self.state.studio.clone();
        let seq = self.state.seq;
        let run_vm = !env.is_told();

        for edit in edits {
            let before_frame = bound.frame_for(&edit.before_dir, &edit.before_meta, &studio);
            let after_frame = bound.frame_for(&edit.after_dir, &edit.after_meta, &studio);
            let (payer_key, pay_salt_seed, tx) = if let Some(stmt) = edit.paid_stmt {
                let lp = lease_payment
                    .as_ref()
                    .ok_or("missing lease_payment for paid directory edit")?;
                // P3: treasury, price, max_term, and grace_slots come STRICTLY from pinned dir_authority.
                let lease = bound.lease;
                if lease.treasury == panzk_zkvm::solana_squared::step::ZERO
                    || lease.price < names::v2::MIN_DIRECTORY_LEASE_LAMPORTS
                    || lease.max_term == 0
                {
                    return Err("pinned bound directory lease is disabled or below L1 exit rent floor".into());
                }
                if lease.treasury == key_of(&env.instance) {
                    return Err("directory treasury cannot be the vault address".into());
                }
                let payer = key_of(&decode_hex_exact::<32>("lease_payment.payer", &lp.payer)?);
                if payer == dir_key {
                    return Err("lease payer cannot be the directory account".into());
                }
                let pay_salt_seed = key_of(&decode_hex_exact::<32>(
                    "lease_payment.pay_salt_seed",
                    &lp.pay_salt_seed,
                )?);
                if lp.auth.len() != 1 {
                    return Err("lease_payment.auth must contain exactly one payer signature".into());
                }
                let (payer_auth, proof_opt) = authority(&lp.auth[0], None)?;
                if proof_opt.is_some() {
                    return Err("lease_payment requires a one-time signature".into());
                }
                match payer_auth {
                    Auth::SignedUntil(_, until) if until == lp.until => {}
                    _ => {
                        return Err("lease_payment.auth must encode Auth::SignedUntil matching until".into());
                    }
                }
                if let Some(chg) = &lp.change {
                    let next_vk = key_of(&decode_hex_exact::<32>(
                        "lease_payment.change.next",
                        &chg.next,
                    )?);
                    let chg_sig = Signature::from_bytes(&unhex("lease_payment.change.auth", &chg.auth)?)
                        .ok_or("invalid lease_payment.change.auth signature")?;
                    if vk_account(self.batch.ledger(), &payer)?.floor.is_some() {
                        return Err("cannot roll key of an account with a floor inside lease_payment".into());
                    }
                    if !self.batch.may_change(&payer, &next_vk, chg_sig.nonce) {
                        return Err(TAKEN.into());
                    }
                    self.batch.change_key(payer, next_vk, chg_sig).map_err(why)?;
                }
                let payer_acc = vk_account(self.batch.ledger(), &payer)?;
                let payer_com = narrow(&payer_acc.commitment).ok_or("invalid payer commitment")?;
                let salt = lease_pay_salt(&stmt, pay_salt_seed);
                let tx = Transaction {
                    salt,
                    exits: vec![Crossing::value(lease.treasury, lease.price)],
                    legs: vec![
                        StepLeg {
                            key: payer,
                            commitment: payer_com,
                            moves: Moves::lamports(-signed(lease.price)?),
                            auth: payer_auth,
                        },
                        // P2: directory leg MUST carry Moves::lamports(0) (0 lamports, 0 asset).
                        StepLeg {
                            key: dir_key,
                            commitment: after_frame.commitment(),
                            moves: Moves::lamports(0),
                            auth: Auth::Claimed,
                        },
                    ],
                    fee: 0,
                    writes: vec![],
                };
                if tx.digest() != lease_paid_tx(&stmt, lease, payer, dir_key, pay_salt_seed) {
                    return Err("lease payment transaction digest disagrees with lease_paid_tx".into());
                }
                (payer, pay_salt_seed, tx)
            } else {
                let held = vk_account(self.batch.ledger(), &dir_key)?;
                let salt = names::bound::unpaid_salt(seq, held.nonce, slot, 1);
                let tx = Transaction {
                    salt,
                    legs: vec![StepLeg {
                        key: dir_key,
                        commitment: after_frame.commitment(),
                        moves: Moves::lamports(0),
                        auth: Auth::Claimed,
                    }],
                    ..Transaction::default()
                };
                (panzk_zkvm::solana_squared::step::ZERO, panzk_zkvm::solana_squared::step::ZERO, tx)
            };

            self.run_shown(&tx, vec![None])?;
            self.mark_recursive();
            let claim_idx = self.batch.claims().len() - 1;
            let claim = self.batch.claims()[claim_idx].clone();
            let witness = EditWitness::from_action(
                &edit.before_dir,
                &edit.after_dir,
                &edit.action,
                bound.home,
                bound.lease,
                roster.clone(),
                payer_key,
                pay_salt_seed,
            )
            .map_err(|e| format!("directory edit witness: {e:?}"))?;
            let pending = names::bound::prepare_edit(
                bound,
                &env.inst,
                claim_idx,
                &claim,
                before_frame,
                after_frame,
                edit.before_meta,
                edit.after_meta,
                edit.replay,
                witness,
                run_vm,
            )?;
            self.book.pending_bound.push(pending);
        }

        // Verify StepBook tape immediately so bad payer signatures / balances roll back atomically.
        self.run_check()?;
        Ok(())
    }

    /// Trade `asked` with the pool of one-time keys, and what each is paid. The orders' legs are before the pool's, as the proof that takes them in has them ([`crate::core::inside`]).
    fn trade_proved(&mut self, env: &Env, asked: &[Asked], prove: bool) -> Result<Vec<u64>, String> {
        let market = asked.first().ok_or("no orders")?.order.order.market;
        if asked.iter().any(|a| a.order.order.market != market) { return Err("orders for different markets".into()); }
        let asks: Vec<_> = asked.iter().map(|a| request(&a.order)).collect();
        let o = self.fill_proved(env, market, &asks, prove)?;
        if o.paid.len() != asked.len() { return Err("missing order payouts".into()); }
        let (mut legs, mut proofs, mut fee) = (Vec::new(), Vec::new(), 0u64);
        for (a, paid) in asked.iter().zip(&o.paid) {
            let commitment = narrow(&vk_account(self.batch.ledger(), &a.order.key)?.commitment).ok_or("a commitment")?;
            let f = orders::Filled { commitment, paid: *paid, slot: self.slot(), ..a.order.clone() };
            legs.push(StepLeg { key: f.key, commitment, moves: f.order.moves(*paid).ok_or("an amount")?, auth: Auth::Claimed });
            fee = fee.checked_add(f.order.fee).ok_or("an amount")?;
            proofs.push(Some(Proof::Ordered(Box::new(f))));
        }
        legs.push(StepLeg { key: market, commitment: o.commitment, moves: o.moves, auth: Auth::Claimed });
        proofs.push(o.proof.map(|l| Proof::ProvedPool(Box::new(l))));
        self.run_shown(&Transaction { salt: [self.state.seq, PROVED_SALT, 0, 0], legs, fee, ..Transaction::default() }, proofs)?;
        self.fits(env)?;
        Ok(o.paid)
    }

    /// What shows each claim, by its place.
    fn shown(&self) -> Vec<Option<&Proof>> {
        self.proofs.iter().map(Option::as_ref).collect()
    }

    /// Whether one proof takes this batch, with what it leaves of its names at its end.
    fn fits(&mut self, env: &Env) -> Result<(), String> {
        env.checked(|| self.admission(env, |_, _| ()).map_err(plan::Refusal::message))
    }

    /// Keep the brain that came with `mind`, which is its key.
    fn keep_brain(&mut self, brain: Option<&BrainWire>, mind: &Mind) -> Result<(), String> {
        let Some(b) = brain else { return Ok(()) };
        let b = crate::agent::load_parts(unhex("a circuit", &b.slbc_hex)?, unhex("a run order", &b.slrn_hex)?)?;
        if *mind != Mind::Vk(b.digest()) {
            return Err("a brain that the mind is not the key of".into());
        }
        if self.state.brains.len() >= MOST_BRAINS && !self.state.brains.contains_key(&b.digest()) {
            return Err("the network keeps no more brains".into());
        }
        self.state.brains.insert(b.digest(), b);
        Ok(())
    }

    /// Keep the brain that comes in force for `me` in place of the one that it has. A network that keeps no more gives up that one, if nobody else thinks with it.
    fn keep_better(&mut self, me: &Root, brain: &BrainWire, mind: &Mind) -> Result<(), String> {
        if let Mind::Vk(old) = self.state.agents.get(me).ok_or("no agent there")?.agent.mind
            && self.state.brains.len() >= MOST_BRAINS
            && !self.state.agents.iter().any(|(k, a)| (k != me && a.agent.mind == Mind::Vk(old)) || a.agent.next.is_some_and(|n| n.0 == Mind::Vk(old).digest()))
        {
            self.state.brains.remove(&old);
        }
        self.keep_brain(Some(brain), mind)
    }

    /// Whether anybody here could prove what `mind` thinks.
    fn has_brain(&self, env: &Env, mind: &Mind) -> Result<(), String> {
        match mind {
            Mind::Vk(key) if !self.state.brains.contains_key(key) && env.world.agents.brain(key).is_none() => Err("a brain that the network does not have".into()),
            _ => Ok(()),
        }
    }

    /// The leg by which the contract at `address` makes the move `action`, its proof, and the lamports the contract gains.
    fn contract(&mut self, address: &str, action: bounty::Move) -> Result<(StepLeg, Proof, i64), String> {
        let key = key_of(&decode_hex_exact("address_hex", address)?);
        let (terms, before) = self.state.contracts.get(&key).cloned().ok_or("no contract there")?;
        let (after, gain) = before.after(&terms, &action)?;
        let gain = i64::try_from(gain).ok().filter(|n| n.unsigned_abs() < LIMIT).ok_or("an amount")?;
        let leg = leg(key, short(&after.commitment()), gain, (NATIVE, 0), Auth::Claimed);
        self.state.contracts.insert(key, (terms, after));
        Ok((leg, Proof::Bounty(Box::new(BountyLeg { terms, before, action })), gain))
    }

    /// The leg by which the `(SLBC, SLRN)` kernel bounty contract at `address` makes `action`, its proof, and lamports gained.
    fn kernel_contract(&mut self, address: &str, action: KernelMove, salt: Root, payout: KernelPayout, signature: Option<[u8; 64]>) -> Result<(StepLeg, Proof, i64), String> {
        let key = key_of(&decode_hex_exact("address_hex", address)?);
        let (terms, current) = self.state.kernel_contracts.get_mut(&key).ok_or("no kernel contract there")?;
        let terms = *terms;
        let (after, gain, _, commitment) = current.after_with_commitment(&terms, &action)?;
        let gain = i64::try_from(gain).ok().filter(|n| n.unsigned_abs() < LIMIT).ok_or("an amount")?;
        let leg = leg(key, short(&commitment), gain, (NATIVE, 0), Auth::Claimed);
        let before = std::mem::replace(current, after);
        Ok((leg, Proof::KernelBounty(Box::new(KernelLeg { terms, before, action, salt, payout, signature })), gain))
    }

    /// The owner of the kernel bounty contract at `address` takes `lamports` of its principal (`pay`), or its sponsor what no prize can reach, to `to` above.
    ///
    /// Of a bound account the transaction is of that account and of the signer account that the owner (the sponsor) has here, made now if it was not. That account's
    /// leg moves nothing, and `signature` is of it: it names the transaction, so the exit too.
    fn kernel_release(&mut self, env: &Env, pay: bool, address: &str, to: &str, lamports: u64, signature: &str) -> Result<(), String> {
        let key = key_of(&decode_hex_exact("address_hex", address)?);
        let to = key_of(&decode_hex_exact("to_hex", to)?);
        let signature = decode_hex_exact("signature_hex", signature)?;
        let salt = [vk_account(self.batch.ledger(), &key)?.nonce, 0, 0, 0];
        let exits = vec![Crossing::value(to, lamports)];
        let (terms, before) = self.state.kernel_contracts.get(&key).cloned().ok_or("no kernel contract there")?;
        if !crate::kernel_bounty_proved::is_bound(self.batch.ledger(), &key, &terms) {
            let action = if pay { KernelMove::Pay { lamports } } else { KernelMove::Refund { lamports } };
            let (theirs, proof, _) = self.kernel_contract(address, action, salt, KernelPayout::Above, Some(signature))?;
            return self.run(&Transaction { salt, legs: vec![theirs], exits, ..Transaction::default() }, vec![proof]);
        }
        if !env.proved || env.closes_nothing() {
            return Err("a proved kernel bounty requires a recursive proof vault".into());
        }
        use panzk_zkvm::solana_squared::bounty::port::{Entry, signer_home};
        let (entry, holder) = if pay { (Entry::Pay, terms.owner) } else { (Entry::Refund, terms.sponsor) };
        let transition = crate::kernel_bounty_proved::check_release(self, env, entry, key, terms, &before, lamports, to, salt)?;
        let desc = VkDesc::Signer(holder);
        let home = signer_home(&holder, &PLAIN);
        if self.batch.ledger().get(&home).and_then(Account::as_vk).is_none() {
            self.register(vk_of(&desc));
            self.batch.create(vk_of(&desc), None, PLAIN, 0).map_err(why)?;
        }
        let theirs = narrow(&vk_account(self.batch.ledger(), &home)?.commitment).ok_or("not a signer's account")?;
        let after = transition.after().clone();
        let legs = vec![
            leg(key, short(&after.commitment(&terms)?), transition.gain(), (NATIVE, 0), Auth::Claimed),
            leg(home, theirs, 0, (NATIVE, 0), Auth::Claimed),
        ];
        let at = self.batch.claims().len();
        self.run_shown(&Transaction { salt, legs, exits, ..Transaction::default() }, vec![None, Some(Proof::Signed { desc, signature })])?;
        if self.batch.claims().get(at) != Some(&transition.claim()) {
            return Err("mismatched kernel bounty release claim".into());
        }
        self.state.kernel_contracts.insert(key, (terms, after));
        crate::kernel_bounty_proved::stage(self, at, terms, transition);
        Ok(())
    }

    /// Make a move of the agent at `me`, in a transaction with the accounts that the move is with: `with`, or another agent that a letter is for.
    fn agent(&mut self, env: &Env, me: Root, what: &AgentAct, number: u64, with: Option<&AgentParty>) -> Result<Value, String> {
        let before = self.state.agents.get(&me).ok_or("no agent there")?.agent.clone();
        let party = || with.map(|w| wide(&w.account)).ok_or("the move is with another account, which this does not name");
        let action = match what {
            AgentAct::Mail { words, fee } => Move::Mail(Letter { sender: party()?, words: words.clone(), fee: *fee }),
            AgentAct::Fund { lamports } => Move::Fund { from: party()?, lamports: *lamports },
            AgentAct::Cut => Move::Cut,
            AgentAct::Crank { opening_hex, shown_hex } => {
                let opening = opening_hex.as_deref().ok_or("an episode needs the secrets of the slot after the cut, and this has none")?;
                let opening = agent::Opening::from_bytes(&unhex("the secrets of a slot", opening)?).ok_or("not the secrets of a slot")?;
                let shown = shown_hex.as_deref().map(|h| Shown::from_bytes(&unhex("a thought", h)?).ok_or_else(|| "not a brain's thought".to_string())).transpose()?;
                Move::Crank { keeper: party()?, opening, shown }
            }
            AgentAct::Pass => Move::Pass,
            AgentAct::Fulfil { receipt_hex } => Move::Fulfil { keeper: party()?, receipt: Receipt(unhex("a receipt", receipt_hex)?) },
            AgentAct::Collect { place } => Move::Collect { place: *place },
            AgentAct::Lapse { place } => Move::Lapse { place: *place },
            AgentAct::Adopt { mind_hex, .. } => Move::Adopt(Mind::from_bytes(&unhex("a mind", mind_hex)?).ok_or("not a mind")?),
            AgentAct::FundVec { deltas } => Move::FundVec { from: party()?, deltas: deltas.clone() },
            AgentAct::CollectAsset { place } | AgentAct::CollectAssetInto { place, .. } => Move::CollectAsset { place: *place },
            AgentAct::LapseAsset { place } => Move::LapseAsset { place: *place },
            AgentAct::Improve { brain, certificate_hex, finder_hex, least } => {
                if env.proved {
                    return Err("a proof-settled network refuses Mind::Vk BrainAsks improvement offers (no program shows the check of a certificate)".into());
                }
                let parts = agent::Parts::of(&unhex("a circuit", &brain.slbc_hex)?, &unhex("a run order", &brain.slrn_hex)?);
                let (certificate, finder) = (unhex("a certificate", certificate_hex)?, decode_hex_exact("finder_hex", finder_hex)?);
                if parts.slbc.0.len() + parts.slrn.0.len() + certificate.len() > MOST_AGENT / 2 {
                    return Err("an improvement longer than a leg can be".into());
                }
                let terms = &self.state.agents.get(&me).ok_or("no agent there")?.terms;
                let prize = before.prize(terms, self.slot(), &env.world.agents, &parts, &certificate, &finder)?;
                if prize < *least {
                    return Err(format!("the agent can pay {prize} lamports for this now, and {least} are asked"));
                }
                self.keep_better(&me, brain, &Mind::Vk(parts.load()?.digest()))?;
                Move::Improve { brain: parts, certificate: Receipt(certificate), finder, prize }
            }
        };
        if let (Move::Adopt(mind), AgentAct::Adopt { brain, .. }) = (&action, what) {
            self.keep_brain(brain.as_ref(), mind)?;
            self.has_brain(env, mind)?;
        }
        let receiver = match what {
            AgentAct::CollectAssetInto { receiver, .. } => Some(receiver),
            _ => None,
        };
        let into = receiver.map(|r| wide(&r.account));
        let asks = action.step_asks(&wide(&me), &before, number, into)?;
        let store = action.step_store(&wide(&me), &before)?;
        let (mut mine, proof) = self.agent_leg(env, me, action.clone(), number, into)?;
        let gain = mine.moves;
        if store.is_some() {
            mine.moves = Moves::lamports(gain.lamports);
        }
        let credit = Moves { lamports: -gain.lamports, asset: gain.asset, amount: -gain.amount };
        let (mut mine, mut with) = (Some((mine, proof)), with);
        let (mut legs, mut proofs) = (Vec::new(), Vec::new());
        for k in asks.touched.iter().map(short) {
            if k == me {
                let (l, p) = mine.take().ok_or("an agent has nothing to do with itself")?;
                legs.push(l);
                proofs.push(p);
            } else if let Some((store, _)) = store.filter(|(s, _)| agent::store_key(s) == k) {
                if self.batch.ledger().get(&k).is_none() {
                    let vk = short(&store.digest());
                    self.register(vk);
                    self.batch.create(vk, None, [0; 4], 0).map_err(why)?;
                }
                legs.push(StepLeg { key: k, commitment: [0; 4], moves: gain, auth: Auth::Claimed });
                proofs.push(Proof::BasketStore(store));
            } else if let Some(w) = with.take_if(|w| w.account == k).or_else(|| receiver.filter(|r| r.account == k)) {
                let (auth, shown) = authority(&w.auth_hex, w.signer_pubkey_hex.as_deref())?;
                let moves = if receiver.is_some_and(|r| r.account != k) { Moves::default() } else { credit };
                legs.push(StepLeg { key: k, commitment: w.new_commitment, moves, auth });
                proofs.extend(shown);
            } else if let (Move::Collect { place }, true) = (&action, self.state.agents.contains_key(&k)) {
                let Way::Letter(words) = &before.dues[*place as usize].way else { return Err("a payment to an agent that is no letter".into()) };
                let (l, p) = self.agent_leg(env, k, Move::Mail(Letter { sender: wide(&me), words: words.clone(), fee: gain.lamports.unsigned_abs() }), number, None)?;
                legs.push(l);
                proofs.push(p);
            } else {
                return Err(format!("the word of the account {} is not here", hex::encode(address_of(&k))));
            }
        }
        if with.is_some() {
            return Err("the move is with no other account".into());
        }
        self.run(&Transaction { salt: asks.salt, legs, exits: asks.exits, ..Transaction::default() }, proofs)?;
        let mut said = json!({ "lamports": dec(gain.lamports.unsigned_abs()) });
        if gain.amount != 0 {
            (said["asset"], said["amount"]) = (dec(gain.asset), dec(gain.amount.unsigned_abs()));
        }
        Ok(said)
    }

    /// The leg by which the agent at `key` makes the move `action`, with what the agent gains, and its proof.
    fn agent_leg(&mut self, env: &Env, key: Root, action: Move, number: u64, receiver: Option<[u8; 50]>) -> Result<(StepLeg, Proof), String> {
        let slot = self.slot();
        let kept = self.state.agents.get_mut(&key).ok_or("no agent there")?;
        if matches!(kept.agent.mind, Mind::Vk(_)) && env.world.agents.brain_shape.is_some()
            && !matches!(action, Move::Mail(_) | Move::Fund { .. } | Move::Cut | Move::Crank { .. } | Move::Pass | Move::Collect { .. } | Move::Lapse { .. }) {
            return Err("no brain book region for this move".into());
        }
        let (after, gain, made) = kept.agent.step_told(&kept.terms, &wide(&key), slot, &env.world.agents, &action)?;
        let gain = i64::try_from(gain).ok().filter(|n| n.unsigned_abs() < LIMIT).ok_or("an amount")?;
        let leg = StepLeg { key, commitment: short(&after.commitment()), moves: crate::agent::moves_of(gain, &action.gains(&kept.agent))?, auth: Auth::Claimed };
        kept.last = made.or(kept.last.take());
        let before = std::mem::replace(&mut kept.agent, after);
        let made = Box::new(AgentLeg { terms: kept.terms.clone(), before, action, number, receiver });
        let proof = if env.world.agents.shape_of(&made.before.mind).is_some() {
            Proof::ProvedAgent(made)
        } else if env.proved {
            return Err("this network has no proof of this move".into());
        } else { Proof::Agent(made) };
        Ok((leg, proof))
    }

    /// Register a key that may be there already. An account under one that is not is refused when it is made.
    pub(crate) fn register(&mut self, vk: Root) {
        // Batch::register checks the entry and its place before writing either tree or tape.
        let _ = self.batch.register(vk);
    }

    fn transfer(&mut self, action: &MempoolAction) -> Result<(), String> {
        let MempoolAction::TransferOrExit {
            salt, from, from_new_commitment, to, to_new_commitment, to_new_vk, exit_recipient_hex, lamports, asset, token_amount, fee, auth_hex, signer_pubkey_hex,
        } = action
        else {
            return Err("not a transfer".into());
        };
        let exits = match exit_recipient_hex {
            Some(r) if *token_amount == 0 && *lamports != 0 => vec![Crossing::value(key_of(&decode_hex_exact("exit_recipient_hex", r)?), *lamports)],
            Some(_) => return Err("lamports alone leave".into()),
            None => vec![],
        };
        let (gone, tokens) = (signed(lamports.checked_add(*fee).ok_or("an amount")?)?, signed(*token_amount)?);
        if tokens != 0 && *asset == NATIVE {
            return Err("tokens of no asset".into());
        }
        // Two accounts, two authorities: the sender's and the receiver's, with a comma between them.
        let (mut auths, mut signers) = (auth_hex.split(','), signer_pubkey_hex.as_deref().unwrap_or("").split(','));
        let mut next = || authority(auths.next().ok_or("an account that does not sign")?, signers.next());
        let (auth, proof) = next()?;
        let mut legs = vec![leg(*from, *from_new_commitment, -gone, (*asset, -tokens), auth)];
        let mut proofs: Vec<Proof> = proof.into_iter().collect();
        match (to, exits.is_empty()) {
            (Some(to), true) => {
                let com = to_new_commitment.ok_or("the receiver's commitment")?;
                if let Some(vk) = to_new_vk {
                    deployments::is_not_given(vk)?;
                    self.register(*vk);
                    if self.batch.create(*vk, None, com, 0).map_err(why)? != *to {
                        return Err("the receiver's address is not of that key and state".into());
                    }
                }
                let (auth, proof) = next()?;
                legs.push(leg(*to, com, signed(*lamports)?, (*asset, tokens), auth));
                proofs.extend(proof);
            }
            (None, false) => {}
            _ => return Err("one receiver, here or above".into()),
        }
        self.run(&Transaction { salt: *salt, legs, exits, fee: *fee, writes: vec![] }, proofs)
    }

    fn faucet_pays(&self, env: &Env, address: &str, seed: [u8; 32]) -> Result<FaucetPays, String> {
        let p = env.pool.as_ref().ok_or("no shielded account")?;
        let to = Payee(<[u8; ADDRESS_BYTES]>::try_from(&unhex("an address", address)?[..]).map_err(|_| "not a payment address")?);
        let (mut notes, mut records) = (Vec::new(), Vec::new());
        for (i, (asset, n)) in [NATIVE, p.shielded.asset].into_iter().zip(p.pays).enumerate() {
            let m = digest50_framed(b"solana-squared.faucet-note/v1", &[&seed, &[i as u8]]);
            let (note, r) = amm::pay_to(&to, asset, n, m[..32].try_into().expect("32 bytes"))?;
            records.push(ShieldedRecordWire {
                commitment_hex: hex::encode(r.cm),
                leaf_index: 0,
                ciphertext_hex: hex::encode(&r.kem[..]),
                body_hex: hex::encode(r.body),
                sealed_hex: None,
            });
            notes.push(note);
        }
        let payer = key_of(&p.faucet);
        let (nonce, com) = {
            let v = vk_account(self.batch.ledger(), &payer)?;
            (v.nonce, narrow(&v.commitment).ok_or("the faucet's commitment")?)
        };
        let (salt, keys) = (amm::shield_salt(&notes, nonce), vec![payer, p.notes]);
        let tx = tx_of(&salt, &[], keys.iter().copied());
        let leg = leg(payer, com, -signed(p.pays[0])?, (p.shielded.asset, -signed(p.pays[1])?), Auth::Claimed);
        let digest = wide(&self.batch.leg_digest(&tx, &payer, &com, &leg.moves).ok_or("the faucet's account")?);
        Ok(FaucetPays { notes, records, nonce, keys, salt, leg, digest })
    }

    fn faucet(&mut self, env: &Env, address: &str, beside: Beside) -> Result<Value, String> {
        let FaucetPays { notes, records, nonce, keys, salt, leg: pays, .. } = self.faucet_pays(env, address, beside.seed.ok_or("a faucet's randomness")?)?;
        let (p, signature) = (env.pool.as_ref().ok_or("no shielded account")?, beside.paid.ok_or("a payment that the faucet did not sign")?);
        let cms: Vec<Hash> = notes.iter().map(DrgPool5Note::commitment).collect();
        let m = self.state.notes.as_ref().ok_or("no shielded account")?.shield(notes, nonce, Opening { exits: vec![], keys }, self.slot())?;
        let legs = vec![pays, leg(p.notes, m.after.commitment(), m.moved[0], (p.shielded.asset, m.moved[1]), Auth::Claimed)];
        self.notes_made(m.after, cms, records);
        let proofs = vec![Proof::Signed { desc: VkDesc::Signer(p.faucet), signature }, Proof::Shielded(Box::new(m.leg))];
        self.run(&Transaction { salt, legs, ..Transaction::default() }, proofs)?;
        Ok(json!({ "lamports": dec(p.pays[0]), "tokens": dec(p.pays[1]) }))
    }

    /// Settle a batch of the child `n`. Its messages are done here too, so this ledger's nodes have its state whoever made the batch.
    #[allow(clippy::too_many_arguments)]
    fn settle_child(&mut self, env: &Env, n: u32, above: &SignedMessage, arrivals: &[[String; 2]], calls: &[SignedMessage], batch_hex: &str, l1_proof_hex: Option<&str>) -> Result<(), String> {
        let (c, (message, signatures)) = (env.child(n)?, above.read()?);
        let raw = unhex("a child's batch", batch_hex)?;
        let mut r = BinReader::new(&raw);
        let batch = read_batch_zk(&mut r).filter(|_| r.is_empty()).ok_or("not a child's batch")?;
        let l1_proof = l1_proof_hex
            .map(|h| -> Result<Vec<u64>, String> {
                let bytes = unhex("a child's L1 proof", h)?;
                if bytes.len() % 8 != 0 {
                    return Err("a child's L1 proof is not whole words".into());
                }
                Ok(bytes.chunks_exact(8).map(|w| u64::from_le_bytes(w.try_into().expect("8 bytes"))).collect())
            })
            .transpose()?;
        let arrivals = arrivals.iter().map(|[o, d]| Ok((decode_hex_exact("a program", o)?, unhex("an account's data", d)?))).collect::<Result<Vec<Brought>, String>>()?;
        let kept = self.state.children.get(&n).cloned().unwrap_or_default();
        if narrow(&vk_account(self.batch.ledger(), &c.key)?.commitment) != Some(kept.ledger.root()) {
            return Err("the child is in another state here".into());
        }
        let next = kept.next(&c, &message, &arrivals, calls, |k| self.state.svm.get(k).and_then(Held::came))?;
        if batch.post != next.after.ledger.root() {
            return Err("the child's messages do not come to the state that its proof is of".into());
        }
        let gained = i64::try_from(next.gained).map_err(|_| "an amount")?;
        let leg = leg(c.key, batch.post, gained, (NATIVE, 0), Auth::Claimed);
        let shown = StepProof { chain: c.code, message: message.clone(), called: vec![c.key], batch, claims: child::bundle(next.proofs), l1_proof };
        self.message_with(env, &message, signatures, None, Some((leg, Proof::Step(Box::new(shown)), next.gone)), |b, t| b.transaction(t))?;
        self.state.children.insert(n, next.after);
        Ok(())
    }

    /// Settle a batch of a ledger inside this one, by the proof it brings.
    fn settle_below(&mut self, env: &Env, s: &below::Settle) -> Result<Value, String> {
        // Whoever has something deeper could not take it out of a frozen vault.
        if s.depth() > dsig_solana_wire::wind_out::MAX_WAY {
            return Err(format!("a ledger {} deep: {} at most", s.depth(), dsig_solana_wire::wind_out::MAX_WAY));
        }
        if s.fee < below::PROOF_FEE {
            return Err(format!("a prover takes its proof in, and the fee for that is {} lamports: it offers {}", below::PROOF_FEE, s.fee));
        }
        // Each is a proof more to be made before L1 has the batch.
        if self.proofs.iter().flatten().filter(|p| matches!(p, Proof::Child(_))).count() >= below::MOST_INSIDE {
            return Err(format!("{NO_ROOM} for a ledger inside: send it for the next"));
        }
        let mut shown = vec![];
        s.run(&env.of, env.code_below()?, &mut self.batch, &mut shown, &mut self.state.below)?;
        self.proofs.extend(shown.into_iter().map(Some));
        let kept = &self.state.below[&s.account];
        Ok(json!({ "batches": dec(kept.batches), "commitment": hex::encode(wide(&kept.ledger.root())) }))
    }
}

/// The circuit with this code.
pub fn circuit(what: &str, code_hex: &str) -> Result<CircuitDesc, String> {
    CircuitDesc::from_code(&unhex(what, code_hex)?).filter(|c| c.code().len() <= MOST_CIRCUIT).ok_or_else(|| format!("{what}: not the code of one"))
}

/// The digest of a circuit by its code.
fn circuit_of(code_hex: &str) -> Result<Digest, String> {
    Ok(digest50_framed(b"panzk.vk-refine.circuit", &[&unhex("a circuit's code", code_hex)?]))
}

/// The box that pays for `note` and `fee` in this ledger's account of notes, and the note.
fn note_box(env: &Env, note: &PaidNote, fee: u64, memo: Hash) -> Result<(NoteBox, DrgPool5Note), String> {
    let p = env.pool.as_ref().ok_or("no shielded account")?;
    if note.asset != NATIVE {
        return Err("a box is of lamports".into());
    }
    let n = note.note()?;
    Ok((NoteBox { notes: p.notes, note: n.commitment(), lamports: n.amount, fee, memo }, n))
}

fn reverse_terms(h: &str) -> Result<reverse_order::Terms, String> {
    Ok(reverse_order::Terms::from_bytes(&decode_hex_exact("terms_hex", h)?))
}

fn reverse_leg(h: &str) -> Result<ReverseLeg, String> {
    ReverseLeg::from_bytes(&unhex("an order's leg", h)?).ok_or_else(|| "not the leg of an order".into())
}

/// The records of notes that come with an action.
fn records_of(a: &MempoolAction) -> Vec<&ShieldedRecordWire> {
    match a {
        MempoolAction::Launchpad { request } => request.records(),
        MempoolAction::FlowCurveOrder { payout, change, .. } => std::iter::once(payout).chain(change).collect(),
        MempoolAction::FlowSelfSettle { money_record, goods_record, .. } => vec![money_record, goods_record],
        MempoolAction::ShieldedExit { change, .. } | MempoolAction::ShieldedTokensOut { change, .. } => change.iter().collect(),
        MempoolAction::Shield { records, .. } => records.iter().collect(),
        MempoolAction::LandNote { record, .. } | MempoolAction::ReverseOrderSettle { record, .. } => record.iter().collect(),
        MempoolAction::ReverseOrderFund { pays, .. } => pays.change.iter().collect(),
        MempoolAction::PayWordOpen { channel_record, change_record, .. } => channel_record.iter().chain(change_record).collect(),
        MempoolAction::PayWordSettle { payee_record, refund_record, .. } => payee_record.iter().chain(refund_record).collect(),
        MempoolAction::ShieldedRenew { kept, rest, .. } => vec![kept, rest],
        MempoolAction::ShieldedConsolidate { kept, .. } => vec![kept],
        MempoolAction::Market { act: MarketAct::Basket { note: Some(n), .. } } => n.change.iter().collect(),
        MempoolAction::AcrossInstances { legs, .. } => legs
            .iter()
            .filter_map(|l| match &l.shown {
                AcrossProof::ShieldedPay(n) => n.change.as_ref(),
                _ => None,
            })
            .collect(),
        _ => vec![],
    }
}

/// Check the owner's public request against this account's pending table.
/// The Solana slab binds the market and the three commitments. The scope
/// and verification key come from the network. A prepared order can use
/// this check before publication. Admission still needs the matching
/// ledger predecessor, nonce, transaction and claim proof in the draft.
pub(crate) fn checked_payment(env: &Env, notes: &Shielded, action: &MempoolAction, nonce: u64) -> Result<FlowSelfSettle, String> {
    read_payment(env, notes, action, nonce, CollectionProof::Account)
}

enum CollectionProof {
    Account,
    #[cfg(test)]
    Machine,
}

/// A candidate for the recursive closing book, outside draft admission.
#[cfg(test)]
pub(crate) fn checked_machine_payment(env: &Env, notes: &Shielded, action: &MempoolAction, nonce: u64) -> Result<FlowSelfSettle, String> {
    if notes.key.on_l1() || notes.key.is_masp() || notes.key.out.is_none() {
        return Err("expected deferred two-asset notes".into());
    }
    read_payment(env, notes, action, nonce, CollectionProof::Machine)
}

fn read_payment(env: &Env, notes: &Shielded, action: &MempoolAction, nonce: u64, expected: CollectionProof) -> Result<FlowSelfSettle, String> {
    let MempoolAction::FlowSelfSettle { escrow_cm_hex, money_record, goods_record, proof_hex } = action else {
        return Err("expected an owner collection".into());
    };
    let p = env.pool.as_ref().ok_or("no shielded account")?;
    if notes.key != p.shielded || notes.scope() != amm::scope(&env.inst, &p.notes) {
        return Err("the pending escrow is not under this ledger's notes account".into());
    }
    if !money_record.sized() || !goods_record.sized() {
        return Err("malformed owner payout record".into());
    }
    let escrow_cm = decode_hex_exact::<32>("escrow_cm_hex", escrow_cm_hex)?;
    let money_cm = decode_hex_exact::<32>("money_record.commitment_hex", &money_record.commitment_hex)?;
    let goods_cm = decode_hex_exact::<32>("goods_record.commitment_hex", &goods_record.commitment_hex)?;
    let decode_memo = |what: &str, r: &ShieldedRecordWire| -> Result<[u8; 24], String> {
        let h = r.sealed_hex.as_deref().ok_or_else(|| format!("{what}: missing sealed amount memo"))?;
        decode_hex_exact::<24>(what, h)
    };
    let amounts = [
        decode_memo("money_record.sealed_hex", money_record)?,
        decode_memo("goods_record.sealed_hex", goods_record)?,
    ];
    let proof = amm::Proven::from_bytes(&unhex("proof_hex", proof_hex)?)
        .ok_or("malformed flow self-settlement proof")?;
    let clear = notes
        .pending()
        .get(&escrow_cm)
        .copied()
        .ok_or("no pending cleared flow escrow with this commitment")?;
    if FlowClear::new(&p.ladder, clear.tick, clear.k_buy, clear.k_sell) != Some(clear) {
        return Err("the pending clearing differs from the account ladder".into());
    }
    let terms = SelfTerms {
        venue: amm::flow_venue(&p.shielded),
        money: amm::note_asset(NATIVE),
        goods: amm::note_asset(p.shielded.asset),
        clear,
    };
    let binding = flow_self_settle_binding(&notes.scope());
    let inputs = [escrow_cm, money_cm, goods_cm];
    match expected {
        CollectionProof::Account => env.checked(|| terms.check_for(&inputs, &binding, env.profile(), &proof, p.shielded.on_l1()))?,
        #[cfg(test)]
        CollectionProof::Machine => terms.check_machine(&inputs, &binding, &proof)?,
    }
    let salt = [nonce, SELF_SETTLE_SALT, 0, 0];
    Ok(FlowSelfSettle { escrow_cm, notes: [money_cm, goods_cm], amounts, proof, salt })
}

/// Verify a `KeeperFillCap` opens the order's escrow commitment (`spend.made[0]`), belongs to `venue_id`, and is funded on the pool's ladder.
fn validate_flow_cap(p: &PoolEnv, venue_id: &[u8; 32], escrow_cm: &Hash, cap: &KeeperFillCap) -> Result<(), String> {
    cap.funded(&p.ladder).map_err(|e| format!("an escrow that does not pay for its order: {e:?}"))?;
    let cm = cap.escrow(&amm::note_asset(NATIVE), &amm::note_asset(p.shielded.asset)).commitment();
    if cm != *escrow_cm || cap.venue_id != *venue_id || cap.venue_id != amm::flow_venue(&p.shielded) {
        return Err("a keeper's capability of another order".into());
    }
    Ok(())
}

/// The change of a spend, whose commitment is `cm`, comes with its record, also when nothing is left. Everybody reads the commitments and which of them have a record: a
/// spend without one would say that its note was of just what it paid.
pub(crate) fn recorded(change: Option<&ShieldedRecordWire>, cm: &Hash) -> Result<(), String> {
    let good = change.is_some_and(|r| r.commitment_hex.eq_ignore_ascii_case(&hex::encode(cm)));
    good.then_some(()).ok_or_else(|| "the note's change comes without its record, and everybody would see that nothing is left of the note: send one for a change of nothing too".into())
}

/// A record that says nothing, of the note `cm`.
#[cfg(test)]
pub(crate) fn a_record(cm: &Hash) -> ShieldedRecordWire {
    let bytes = dsig_realcrypto::mlkem_diversified::CT_BYTES;
    ShieldedRecordWire { commitment_hex: hex::encode(cm), leaf_index: 0, ciphertext_hex: "11".repeat(bytes), body_hex: "22".repeat(40), sealed_hex: None }
}

/// The spend is of notes that are there and not spent, and its proof is of it.
pub(crate) fn fresh(env: &Env, w: &Work, notes: &Shielded, spend: &Spend, out: u64, binding: &Hash) -> Result<(), String> {
    fresh_of(env, w, notes, spend, (NATIVE, out), binding)
}

/// Tokens of the mint for an address of L1, as a transaction pays them, and the id of their asset. Whether the mint is registered the ledger says.
fn tokens_up(mint_hex: &str, decimals: u8, amount: u64, to_hex: &str) -> Result<(Crossing, u64), String> {
    let mint = key_of(&decode_hex_exact("mint_hex", mint_hex)?);
    if amount == 0 {
        return Err("an exit of no tokens".into());
    }
    Ok((Crossing::token_back(key_of(&decode_hex_exact("to_hex", to_hex)?), amount, decimals, mint), l1_asset(&mint, decimals)))
}

/// The same of a spend that pays `out` of the asset.
fn fresh_of(env: &Env, w: &Work, notes: &Shielded, spend: &Spend, (asset, out): (u64, u64), binding: &Hash) -> Result<(), String> {
    if spend.nullifiers.iter().any(|n| w.is_spent(n)) {
        return Err("a note spent before".into());
    }
    if !notes.anchors().contains(&spend.anchor) {
        return Err("a spend under a root the account does not keep".into());
    }
    let grown = !notes.key.on_l1() && notes.note_depth() > dreggference_wire::pool5::POOL5_QUAD_DEPTH;
    env.checked(|| spend.check_of_depth(&notes.scope(), (&amm::note_asset(asset), out), binding, env.profile(), notes.key.on_l1(), grown).map_err(|_| "the proof is not of this spend".into()))
}

/// The `8-to-1` consolidation is of 2..=8 fresh unspent notes under a kept anchor, and its proof verifies.
pub(crate) fn fresh_consolidate(
    env: &Env,
    w: &Work,
    notes: &Shielded,
    consolidation: &Consolidation,
    binding: &Hash,
) -> Result<(), String> {
    if notes.key.on_l1() {
        return Err("L1 shielded legs do not yet support 8-to-1 consolidation".into());
    }
    let active = consolidation.active_nullifiers();
    if active.len() < 2 {
        return Err("a consolidation must merge at least two notes".into());
    }
    if active.iter().any(|n| w.is_spent(n)) {
        return Err("a note spent before".into());
    }
    if !notes.anchors().contains(&consolidation.anchor) {
        return Err("a consolidation under a root the account does not keep".into());
    }
    env.checked(|| {
        consolidation
            .check(&notes.scope(), binding, env.profile())
            .map_err(|_| "the proof is not of this consolidation".into())
    })
}

/// Every account an action names whose nonce it moves.
pub(crate) fn touches(env: &Env, mut a: &MempoolAction) -> Vec<Root> {
    // A change has a single continuation. Accumulate its prefix once,
    // preserving order and repeated accounts, even for an action that
    // later turns out not to fit the batch.
    let mut changes = Vec::new();
    while let MempoolAction::ChangeKey { account, then, .. } = a {
        changes.push(*account);
        let Some(next) = then.as_deref() else { return changes };
        a = next;
    }
    let address = |s: &str| decode_hex_exact::<32>("", s).ok().map(|k| key_of(&k));
    let tail: Vec<Root> = match a {
        MempoolAction::Launchpad { request } => vec![request.home],
        MempoolAction::AgentMove { address_hex, what, with, .. } => {
            // The agent serializes its own stores. A separate receiver has an
            // independent nonce and must also be reserved by the sequencer.
            let into = match what {
                AgentAct::CollectAssetInto { receiver, .. } => Some(receiver.account),
                _ => None,
            };
            address(address_hex).into_iter().chain(with.iter().map(|w| w.account)).chain(into).collect()
        }
        MempoolAction::TreasuryOpen(p) => env.proven_contract.as_ref().and_then(|pins| p.open(pins).ok()).map(|c| crate::treasury::address(&c)).into_iter().collect(),
        MempoolAction::CreateAccount { vk, commitment, number, .. } => vec![home_of(vk, None, commitment, *number)],
        MempoolAction::TransferOrExit { from, to, .. } => std::iter::once(*from).chain(*to).collect(),
        MempoolAction::AcrossInstances { legs, .. } => legs
            .iter()
            .filter(|l| !matches!(l.shown, AcrossProof::ShieldedPay(_)))
            .map(|l| l.account)
            .collect(),
        MempoolAction::SettleBelow(s) => s.touches(),
        MempoolAction::FissionOrder { owner_key, .. } => vec![*owner_key],
        MempoolAction::Market { act } => markets::touches(env, act),
        MempoolAction::ShieldedFaucet { .. } => env.pool.iter().map(|p| key_of(&p.faucet)).collect(),
        MempoolAction::Shield { from, .. } | MempoolAction::TokensOut { from, .. } => vec![*from],
        MempoolAction::WalletAuthority { turn_hex } => custody::address(&env.inst, turn_hex).into_iter().collect(),
        MempoolAction::Name { tx_hex } => unhex("", tx_hex)
            .ok()
            .and_then(|b| names::v2::Op::decode(&b).ok())
            .and_then(|op| match op {
                names::v2::Op::Register { lease_payment: Some(lp), .. } => address(&lp.payer),
                _ => None,
            })
            .into_iter()
            .collect(),
        MempoolAction::PortTurn { account, .. } => vec![*account],
        MempoolAction::DeployProgram { payer, at, .. } => std::iter::once(*payer).chain(at.iter().map(|r| r.account)).collect(),
        MempoolAction::ReverseOrderFund { terms_hex, .. } => reverse_terms(terms_hex).map(|t| t.address()).into_iter().collect(),
        MempoolAction::ReverseOrderSettle { leg_hex, .. } => reverse_leg(leg_hex).map(|l| l.terms.address()).into_iter().collect(),
        MempoolAction::LandNote { note, fee, memo, .. } => note_box(env, note, *fee, *memo).map(|(b, _)| b.address()).into_iter().collect(),
        MempoolAction::TreasuryPay { address_hex, .. }
        | MempoolAction::TreasuryUpgrade { address_hex, .. }
        | MempoolAction::BountyPay { address_hex, .. }
        | MempoolAction::KernelBountyPay { address_hex, .. }
        | MempoolAction::KernelBountyRefund { address_hex, .. } => {
            address(address_hex).into_iter().collect()
        }
        MempoolAction::AgileMove { address_hex, other, .. } => address(address_hex).into_iter().chain(*other).collect(),
        MempoolAction::BountyFund { address_hex, from: k, .. }
        | MempoolAction::BountyImprove { address_hex, to: k, .. }
        | MempoolAction::KernelBountyFund { address_hex, from: k, .. } => {
            address(address_hex).into_iter().chain([*k]).collect()
        }
        MempoolAction::KernelBountyImprove { address_hex, to, .. } => {
            address(address_hex).into_iter().chain(*to).collect()
        }
        _ => vec![],
    };
    if changes.is_empty() { return tail; }
    changes.extend(tail);
    changes
}

/// Whoever checks what is done after `state` has what everybody has beside it.
fn knows(env: &mut Env, state: &DeskState) {
    // What this node remembers beside the state is not everybody's: a circuit of a draft that came to nothing, or a brain that the ledger let go of. An action that only such a node takes would be in its batch
    // and in nobody else's.
    env.world.agents.brains = state.brains.clone();
    env.runs(&state.programs);
    env.world.doors.clear();
    state.shown_to(env);
}

static DRAFT_RUNS_BEGUN: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// Total number of [`Draft::new`] batch runs begun across the process (used to verify bounded binary-search queue handling).
pub fn draft_runs_begun() -> usize {
    DRAFT_RUNS_BEGUN.load(std::sync::atomic::Ordering::Relaxed)
}

#[cfg(test)]
thread_local! {
    /// How many drafts this thread has begun, each a run of a batch.
    pub(crate) static BEGUN: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

impl Draft {
    pub(crate) fn has_offered_ticket(&self, at: (u32, u32)) -> bool {
        self.offered_tickets.contains(&at)
    }

    /// Begin the batch after `state`, with L1's next `entries`. It first draws the fees that the batches before it collected, if they come to enough.
    pub fn new(env: &mut Env, state: &DeskState, entries: &[Entry]) -> Result<Self, String> {
        DRAFT_RUNS_BEGUN.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        #[cfg(test)]
        BEGUN.set(BEGUN.get() + 1);
        let mut batch = Batch::new(env.inst, &state.ledger).with_ledgers(env.below.as_ref().map(Code::vk));
        batch.tick();
        match env.draws(&state.ledger) {
            0 => {}
            due => batch.draw(due).map_err(why)?,
        }
        let mut state = state.clone();
        state.records = BatchNotes::default();
        knows(env, &state);
        if let Some(m) = &mut state.markets {
            crate::claims::follow(env, m, &state.contracts, &state.ledger)?;
        }
        let opening_fees = batch.ledger().fees;
        let inbox = state.ledger.inbox;
        let mut w = Work { history: DraftHistory::default(), batch, proofs: vec![], finality: vec![], kernel_bounty: vec![], state, gone: vec![], svm_undo: vec![], book: names::Book::default(), unsigned: None, recursive: false, first_programs: 0, units: 0, pending_doors: vec![] };
        let slot = w.slot();
        w.book.unfinished(&mut w.state.names, inbox);
        w.book.expire(&w.state.names, slot);
        for (index, e) in (inbox..).zip(entries) {
            w.take_in(env, index, e)?;
        }
        // What the venues do by themselves is tried as an action is. One that cannot be shown stops no batch of the ledger: the deposits of the hall go back when its batch is dead.
        let mut goes_on = false;
        if env.markets.is_some() && !env.claimless {
            if w.isolated(|then| then.resolve(env)).is_ok_and(|n| n != 0) {
                goes_on = tried(env, &mut w, |env, w| w.resolve(env)).is_ok();
            }
            goes_on |= env.markets.as_ref().zip(w.state.markets.as_ref()).is_some_and(|(e, m)| m.waits(e, w.slot()));
        } else if env.proved && !env.closes_nothing() && crate::claims::finality::waits(&w) {
            if w.isolated(|then| crate::claims::finality::due(then, env)).is_ok_and(|b| b) {
                goes_on = tried(env, &mut w, |env, w| crate::claims::finality::due(w, env)).is_ok();
            }
        }
        w.fits(env)?;
        let deposits = entries.iter().map(|e| e.of.clone()).collect();
        Ok(Draft {
            prove_shared: false,
            w,
            opening_fees,
            deposits,
            swaps: flow_orders::Orders::new(),
            last_flow: None,
            renewed: BTreeSet::new(),
            paid_flow: BTreeSet::new(),
            opened_unpaid: BTreeSet::new(),
            flow_paid: None,
            flow_owed: false,
            flow_used: false,
            offered_tickets: BTreeSet::new(),
            spent_ggm_serials: BTreeSet::new(),
            named: BTreeSet::new(),
            orders: vec![],
            ladders: vec![],
            dealers: vec![],
            goes_on,
            opened: 0,
            held: BTreeSet::new(),
            unjudged: None,
            items: vec![],
            bytes: 0,
            results: vec![],
        })
    }

    /// The same, with what the batch opens of sealed entries, `opened`: their messages run in their order, before anything of the maker's choice. What the ledger refuses of them does nothing. A batch opens
    /// no more than it has room for (`Err`, which begins with [`NO_ROOM`], also where a count is full or an account moves already: [`wants_the_next`]): its maker leaves the last ones shut, or takes in fewer of L1's entries. A message that has no room where there is nothing beside it
    /// fits no batch, and does nothing either.
    pub(crate) fn begin(env: &mut Env, state: &DeskState, entries: &[Entry], opened: &Opened) -> Result<Self, String> {
        let mut d = Self::new(env, state, entries)?;
        d.opened = opened.gone.len() + opened.pieces.len();
        for n in &opened.gone {
            d.w.state.sealed.remove(n);
        }
        for (n, p) in &opened.pieces {
            if let Some(of) = d.w.state.sealed.get_mut(n) {
                of.piece = Some(p.clone());
            }
        }
        let mut alone = entries.is_empty();
        for holds in &opened.messages {
            // What is no message says so in its own words, and is not looked at further.
            if SealedPayload::from_bytes(holds).is_err() {
                // Not every node can say at once what a treasury's payment does, and what an entry holds nobody may leave out.
                match serde_json::from_slice::<MempoolAction>(holds) {
                    Ok(a) if !matches!(a.does(), MempoolAction::TreasuryPay { .. }) => {}
                    _ => continue,
                }
            }
            let r = d.run_opened_ggm_bytes(env, holds, None);
            d.unjudged = None;
            match r {
                Ok(()) => alone = false,
                // A count that is full, or an account that moves already, is as much no room as the proof's tiles: what came before it could have taken it.
                Err(e) if !alone && wants_the_next(&e) => {
                    return Err(if e.starts_with(NO_ROOM) { e } else { format!("{NO_ROOM} for what a sealed entry holds, beside what was opened before it: {e}") });
                }
                Err(_) => {}
            }
        }
        Ok(d)
    }

    /// How many sealed entries it opens.
    pub(crate) fn opens(&self) -> usize {
        self.opened
    }

    pub fn is_empty(&self) -> bool {
        self.results.is_empty() && self.deposits.is_empty() && self.opened == 0 && !self.goes_on
    }

    pub fn deposits(&self) -> usize {
        self.deposits.len()
    }

    /// The ledger as the actions so far leave it, but for the trades.
    pub fn ledger(&self) -> &Ledger {
        self.w.batch.ledger()
    }

    pub fn items(&self) -> &[PublicItem] {
        &self.items
    }

    /// Keep `key` for something that runs later in this batch.
    pub fn hold(&mut self, key: Root) -> Result<(), String> {
        if self.held.insert(key) { Ok(()) } else { Err("the account already moves in this batch: send it for the next".into()) }
    }

    /// Lamports that `n` of the pool's token are worth at the pool's price.
    fn worth(&self, n: u64) -> u64 {
        let at = |p: &Pool| (u128::from(n) * u128::from(p.lamports)).checked_div(u128::from(p.tokens)).unwrap_or(0);
        self.w.state.pool.as_ref().map_or(0, at).min(u128::from(LIMIT)) as u64
    }

    /// What is at risk if the promise of `a` is broken, in lamports.
    pub fn at_risk(&self, a: &MempoolAction) -> u64 {
        match a {
            MempoolAction::Launchpad { request } => request.at_risk(),
            MempoolAction::TransferOrExit { lamports, token_amount, fee, .. } => lamports.saturating_add(self.worth(*token_amount)).saturating_add(*fee),
            MempoolAction::ChangeKey { then, .. } => then.as_ref().map_or(0, |a| self.at_risk(a)),
            MempoolAction::FissionOrder { sell, amount, fee, .. } => (if *sell { self.worth(*amount) } else { *amount }).saturating_add(*fee),
            MempoolAction::FlowCurveOrder { .. } => 0,
            MempoolAction::SealedGgEnvelope { fee, .. } => *fee,
            MempoolAction::ShieldedExit { lamports, fee, .. } => lamports.saturating_add(*fee),
            MempoolAction::TokensOut { amount, fee, .. } => self.worth(*amount).saturating_add(*fee),
            MempoolAction::ShieldedTokensOut { amount, .. } => self.worth(*amount),
            MempoolAction::Shield { notes, fee, .. } => notes.iter().fold(*fee, |s, n| s.saturating_add(if n.asset == NATIVE { n.amount } else { self.worth(n.amount) })),
            MempoolAction::LandNote { note, fee, .. } => note.amount.saturating_add(*fee),
            MempoolAction::ReverseOrderFund { terms_hex, fee, .. } => reverse_terms(terms_hex).map_or(0, |t| t.lamports.saturating_add(*fee)),
            MempoolAction::ReverseOrderSettle { leg_hex, .. } => reverse_leg(leg_hex).map_or(0, |l| l.terms.lamports),
            MempoolAction::AgileMove { exits, fee, .. } => exits.iter().fold(*fee, |s, e| s.saturating_add(e.1)),
            MempoolAction::PortTurn { debit, .. } => *debit,
            MempoolAction::DeployProgram { fee, .. } => *fee,
            MempoolAction::BountyPay { lamports, .. }
            | MempoolAction::KernelBountyPay { lamports, .. }
            | MempoolAction::KernelBountyRefund { lamports, .. } => *lamports,
            MempoolAction::SettleBelow(s) => s.entries.iter().fold(s.fee, |n, e| n.saturating_add(e.lamports)),
            MempoolAction::TreasuryPay { payouts, .. } => payouts.iter().fold(0, |s, p| s.saturating_add(p.1)),
            MempoolAction::Market { act: MarketAct::Order { sell, amount, fee, .. } } => (if *sell { self.worth(*amount) } else { *amount }).saturating_add(*fee),
            // Nothing is promised of the hall: what an order there comes to is known when its batch is over.
            MempoolAction::Market { .. } => u64::MAX,
            // All that the accounts it names have.
            MempoolAction::Message { message_hex, .. } | MempoolAction::SettleChild { above: SignedMessage { message_hex, .. }, .. } => {
                let named = unhex("a message", message_hex).and_then(|m| message_accounts(&m)).unwrap_or_default();
                let has = |k: &[u8; 32]| self.ledger().get(&key_of(k)).map_or(0, |a| net(&a.holds(), NATIVE) as u64);
                named.iter().fold(0, |s, k| s.saturating_add(has(k)))
            }
            _ => 0,
        }
    }

    /// The item for `action` where it comes next in this batch. What the faucet or the house pays is signed here, by the node that has the key.
    pub fn item(&self, env: &Env, action: MempoolAction, seed_hex: Option<String>) -> Result<PublicItem, String> {
        let signs = |k: &SigningKey, d: &[u8]| hex::encode(k.sign(d).to_bytes());
        let paid_hex = match &action {
            MempoolAction::ShieldedFaucet { payment_address_hex } => {
                let key = env.faucet.as_ref().ok_or("this node has no faucet")?;
                let seed = decode_hex_exact("a seed", seed_hex.as_deref().ok_or("a faucet's randomness")?)?;
                Some(signs(key, &self.w.faucet_pays(env, payment_address_hex, seed)?.digest))
            }
            MempoolAction::Market { act: MarketAct::Fund { signer_pubkey_hex, .. } } => {
                let key = env.house.as_ref().ok_or("this node gives no test money")?;
                Some(signs(key, &self.w.gift(env, &decode_hex_exact("signer_pubkey_hex", signer_pubkey_hex)?)?.digest))
            }
            _ => None,
        };
        Ok(PublicItem { action, seed_hex, paid_hex })
    }

    /// Take an action into the batch, or say why it cannot be and change nothing.
    /// What pays an order of the flow curve is kept here and is not in the draft: it reads the order.
    pub fn offer(&mut self, env: &mut Env, item: PublicItem) -> Result<(), String> {
        if let MempoolAction::FlowCurveOrder { keeper_cap_hex, flow_admit_hex, .. } = &item.action
            && !self.waited(&item.action)
        {
            if flow_admit_hex.is_none() {
                return Err("flow order requires a flow admission proof".into());
            }
            if keeper_cap_hex.is_none() && env.keeps_caps() {
                return Err(ASKS_A_KEEPER.into());
            }
        }
        self.apply_item(env, Cow::Owned(item)).map_err(|e| {
            if self.capacity(&e) == Some(plan::Capacity::TooLargeAlone) {
                let why = e.split_once(": send it for the next").map_or(e.as_str(), |(why, _)| why);
                format!("{why} even on its own in the current configuration")
            } else {
                e
            }
        })
    }

    /// A proposer keeps the items it takes. Replay already has them in
    /// PublicPart and needs only their compact result positions.
    fn apply_item(&mut self, env: &mut Env, mut item: Cow<'_, PublicItem>) -> Result<(), String> {
        let proposing = matches!(&item, Cow::Owned(_));
        let cap = env.read_cap(&item.action, self.w.slot())?;
        if cap.is_some() && let MempoolAction::FlowCurveOrder { keeper_cap_hex, .. } = &mut item.to_mut().action {
            *keeper_cap_hex = None;
        }
        let size = item_size(&item)?;
        if self.bytes + size > MOST_ITEMS {
            return Err(format!("{NO_ROOM} for its bytes: send it for the next"));
        }
        let step = self.read(env, &item)?;
        // Moves already passed this check inside the rollback boundary.
        if !matches!(step, Step::Moves { .. } | Step::GgEnvelope(_)) {
            env.takes()?;
        }
        if let Some((cm, cap, until)) = cap {
            env.flow_caps.keep(self.w.slot(), cm, cap, until);
        }
        // Use the removal chosen by read() from both spend nullifiers.
        // This is past the renewal's proof and transaction rollback boundary,
        // just before take_in consumes the live order at that position.
        if let (MempoolAction::ShieldedRenew { .. }, Step::Moves { back: Some(at), .. }) = (&item.action, &step)
            && let Some(i) = self.swaps[*at].item
        {
            self.renewed.insert(i);
        }
        self.take_in(step);
        if proposing {
            self.items.push(item.into_owned());
        }
        self.bytes += size;
        Ok(())
    }

    /// What is asked of every action before it is read, whether it comes in the open or an envelope held it.
    fn may_take(&self, env: &Env, a: &MempoolAction) -> Result<(), String> {
        if !records_of(a).iter().all(|r| r.sized()) {
            return Err("a note's record of another size than one has".into());
        }
        if touches(env, a).iter().any(|k| self.held.contains(k)) {
            return Err("the account already moves in this batch: send it for the next".into());
        }
        env.trades_here(a)
    }

    /// Check an action, committing any immediate moves only once every check passes.
    fn shared_order(&mut self, env: &mut Env, act: &MarketAct) -> Result<Value,String> {
        env.code_below()?;
        let prove = self.prove_shared;
        // This is a two-leg, no-exit transaction. Run it at its actual
        // position, including earlier makers and takers in this batch.
        let r = self.w.try_append(|w| {
            let response = w.shared_fill(env,act,prove)?;
            w.fits(env)?;
            env.checked(|| w.run_check())?;
            env.takes()?;
            Ok(response)
        })?;
        self.w.state.shown_to(env);
        Ok(r)
    }

    fn read(&mut self, env: &mut Env, item: &PublicItem) -> Result<Step, String> {
        self.may_take(env, &item.action)?;
        match &item.action {
            MempoolAction::FlowCurveOrder { .. } => match self.flow_order(env, &item.action, Some(self.results.len())) {
                // One that waited and is good no more leaves the window by this batch.
                Err(e) if self.waited(&item.action) => Ok(Step::Lost(e)),
                r => r.map(Step::FlowSwap),
            },
            MempoolAction::SealedGgEnvelope { envelope_wire_hex, payer_pubkey_hex, fee, fee_signature_hex } => {
                let wire = unhex("a GGM envelope", envelope_wire_hex)?;
                let pkt = SingleUseTicketEnvelope::from_bytes(&wire)
                    .map_err(|e| format!("malformed single-use GGM envelope: {e:?}"))?;
                if self.has_offered_ticket(tickets::ticket_of(&pkt)) || pkt.to_bytes() != wire {
                    return Err("duplicate ticket or noncanonical GGM envelope".into());
                }
                if let Some(tok) = &pkt.blind_token
                    && self.spent_ggm_serials.contains(&(pkt.epoch, pkt.slab_id, tok.serial))
                {
                    return Err("pre-fetched Chaumian GGM ticket serial already spent".into());
                }
                // Anonymous envelopes have no sponsor fields. A fee offer is
                // indivisible and debited before the inner action can use a nonce.
                match (payer_pubkey_hex, *fee, fee_signature_hex) {
                    (None, 0, None) => env.takes()?,
                    (Some(pk), amount, Some(sig)) if amount != 0 => {
                        let payer = decode_hex_exact("envelope fee payer", pk)?;
                        let signature = decode_hex_exact("envelope fee signature", sig)?;
                        let key = account_of(self.ledger(), &payer);
                        if self.held.contains(&key) {
                            return Err("the envelope payer already trades in this batch".into());
                        }
                        let message = envelope_fee_message(&env.inst, self.ledger(), self.w.slot(), &payer, &wire, amount)?;
                        if !signed_by(&payer, &message, &signature) {
                            return Err("invalid envelope fee signature".into());
                        }
                        let salt = envelope_fee_salt(&wire);
                        tried_with(env, &mut self.w, (), |_, w, ()| {
                            let v = vk_account(w.batch.ledger(), &key)?;
                            let com = narrow(&v.commitment).ok_or("a commitment")?;
                            let legs = vec![leg(key, com, -signed(amount)?, (NATIVE, 0), Auth::Claimed)];
                            let proof = Proof::Signed { desc: VkDesc::Signer(payer), signature };
                            w.run(&Transaction { salt, legs, fee: amount, ..Transaction::default() }, vec![proof])
                        }, Env::takes)?;
                    }
                    _ => return Err("an envelope fee requires a payer, a positive amount and its signature together".into()),
                }
                Ok(Step::GgEnvelope(pkt))
            }
            MempoolAction::Market { act } if env.markets.as_ref().is_some_and(|e| e.shared_act(act)) => {
                let told = self.shared_order(env,act)?;
                Ok(Step::Moves { told, back: None })
            }
            MempoolAction::Market { act } if env.markets.as_ref().is_some_and(|e| e.personal(act)) => {
                let told = tried_with(env, &mut self.w, act, |env, w, act| w.personal_fill(env, act), Env::takes)?;
                Ok(Step::Moves { told, back: None })
            }
            MempoolAction::Market { act: act @ (MarketAct::DealerFill { .. } | MarketAct::Margin { .. } | MarketAct::VenueOrder { .. } | MarketAct::PublishFeed { .. } | MarketAct::ResolveFeed { .. }) } => {
                self.w.isolated(|w| { w.issue_claim(env, act, false)?; w.run_check() })?;
                Ok(Step::Deal(Box::new(act.clone())))
            }
            MempoolAction::Market { act: act @ MarketAct::DarkLadderSweep { .. } } => {
                markets::LadderSweep::read(env, &mut self.w, &self.ladders, Some(self.results.len()), act).map(Step::Ladder)
            }
            MempoolAction::FissionOrder { .. } | MempoolAction::Market { act: MarketAct::Order { .. } } => self.order(env, &item.action, Some(self.results.len())).map(Step::Order),
            a @ (MempoolAction::Name { .. } | MempoolAction::Piece { .. } | MempoolAction::Door { .. }) => {
                let told = self.w.try_append(|w| {
                    let told = w.act(env, a, Beside::default())?;
                    w.fits(env)?;
                    env.takes()?;
                    Ok(told)
                })?;
                Ok(Step::Moves { told, back: None })
            }
            a => {
                let beside = Beside {
                    seed: item.seed_hex.as_deref().map(|s| decode_hex_exact("a seed", s)).transpose()?,
                    paid: item.paid_hex.as_deref().map(|s| decode_hex_exact("a signature", s)).transpose()?,
                    ..Beside::read(a)?
                };
                // An owner that spends its note otherwise takes back the intent of it.
                let back = beside.spend.as_ref().and_then(|s| self.swaps.spending(&s.nullifiers))
                    .or_else(|| beside.merge.as_ref().and_then(|m| self.swaps.spending(&m.active_nullifiers())));
                let told = tried_with(env, &mut self.w, beside, |env, w, b| w.act(env, a, b), Env::takes)?;
                Ok(Step::Moves { told, back })
            }
        }
    }

    fn take_in(&mut self, step: Step) {
        let told = match step {
            Step::FlowSwap(s) => {
                self.last_flow = s.item.map(|at| (at, s.intent));
                self.swaps.push(s.intent.nullifiers, s);
                Ok(Value::Null)
            }
            Step::GgEnvelope(pkt) => {
                let (slab_id, ticket_j) = (pkt.slab_id, pkt.ticket_j);
                if let Some(tok) = &pkt.blind_token {
                    self.spent_ggm_serials.insert((pkt.epoch, pkt.slab_id, tok.serial));
                }
                self.offered_tickets.insert((slab_id, ticket_j));
                Ok(json!({ "opened": false, "slab_id": slab_id, "ticket_j": ticket_j }))
            }
            Step::Lost(e) => Err(e),
            Step::Order(a) => {
                self.held.insert(a.order.key);
                self.orders.push(a);
                Ok(Value::Null)
            }
            Step::Deal(act) => {
                match &*act {
                    MarketAct::DealerFill { owner_key, market, .. } => self.held.extend([*owner_key, *market]),
                    MarketAct::PublishFeed { issuer, .. } | MarketAct::ResolveFeed { issuer, .. } => { self.held.insert(*issuer); }
                    MarketAct::Margin { order, .. } => self.held.extend(order.touches()),
                    MarketAct::VenueOrder { order, .. } => self.held.extend(std::iter::once(order.owner_key).chain(order.home())),
                    _ => unreachable!(),
                }
                self.dealers.push((Some(self.results.len()), act));
                Ok(Value::Null)
            }
            Step::Ladder(s) => {
                self.held.insert(s.owner_key);
                self.ladders.push(s);
                Ok(Value::Null)
            }
            Step::Moves { told, back } => {
                if let Some(at) = back {
                    self.drop_swap(at, "its owner took the note back");
                }
                Ok(told)
            }
        };
        self.results.push(told);
    }

    /// Whether `a` is an intent of the window.
    fn waited(&self, a: &MempoolAction) -> bool {
        intent_of(a).is_some_and(|x| self.w.state.window.iter().any(|r| r.intent == x))
    }

    /// Whether something here may clear: orders enough for a sum of them, trades with the pool, or envelopes.
    pub fn clears(&self, _env: &Env) -> bool {
        let crowds: Vec<FlowOrderCrowd> = self.swaps.iter().map(|s| s.intent.crowd).collect();
        flow_crowd_allows_any(&crowds) || !self.orders.is_empty() || !self.ladders.is_empty() || !self.dealers.is_empty() || !self.offered_tickets.is_empty()
    }

    /// The items whose orders are to be summed: all that wait, or where a keeper pays them in the batch ([`Env::keeps_caps`]) those that this node can pay; and none that is in a sum of `before`.
    /// Enforces `K = 3` non-public orders (standing maker excluded): if `Private` orders wait with fewer than 3 non-public orders, only an explicit `TradeNow` + `PublicMaker` subset may clear while `Private` orders keep waiting safely.
    pub(crate) fn flow_items(&self, env: &Env, before: &BTreeSet<Hash>) -> Vec<u32> {
        let on_l1 = env.keeps_caps();
        let good = |s: &&FlowSwap| (!on_l1 || env.flow_caps.contains_key(&s.intent.note)) && !before.contains(&s.intent.note);
        let mut all: Vec<(u32, FlowOrderCrowd)> = self.swaps.iter().filter(good).filter_map(|s| Some((s.item? as u32, s.intent.crowd))).collect();
        all.sort_unstable_by_key(|(i, _)| *i);
        // The others wait for the next batch.
        if let Some(notes) = self.w.state.notes.as_ref().filter(|_| on_l1) {
            all.truncate(env.orders_to_open(notes, self.w.slot()).unwrap_or(0));
        }
        if flow_crowd_allows(all.iter().map(|(_, c)| *c)) {
            return all.into_iter().map(|(i, _)| i).collect();
        }
        let non_private: Vec<(u32, FlowOrderCrowd)> = all.into_iter().filter(|(_, c)| *c != FlowOrderCrowd::Private).collect();
        if flow_crowd_allows(non_private.iter().map(|(_, c)| *c)) {
            non_private.into_iter().map(|(i, _)| i).collect()
        } else {
            vec![]
        }
    }

    /// Take the flow swap at `at` out of the batch and tell who waits for it `why`. Its note is not spent.
    fn drop_swap(&mut self, at: usize, why: &str) {
        let s = self.swaps.take(at);
        if let Some(idx) = s.item
            && let Some(slot) = self.results.get_mut(idx)
        {
            *slot = Err(why.into());
        }
    }

    fn flow_order(&mut self, env: &Env, a: &MempoolAction, item_idx: Option<usize>) -> Result<FlowSwap, String> {
        let MempoolAction::FlowCurveOrder {
            venue_id_hex,
            until,
            spend_wire_hex,
            flow_ciphertext_wire_hex,
            flow_admit_hex,
            payout,
            change,
            keeper_cap_hex,
            crowd,
        } = a
        else {
            return Err("not a confidential flow-curve order".into());
        };
        // As the batch's inputs are read ([`crate::inputs`]), which take capitals and no spaces: an order admitted with one would be in a proposal
        // that its own maker cannot launch. An order that is paid is read here again whenever its batch is.
        for (what, s) in [("spend_wire_hex", spend_wire_hex), ("flow_ciphertext_wire_hex", flow_ciphertext_wire_hex)] {
            hex::decode(s).map_err(|e| format!("{what}: {e}"))?;
        }
        let (p, notes) = env.pool.as_ref().zip(self.w.state.notes.as_deref()).ok_or("no shielded account")?;
        if p.flow_key.is_none() {
            return Err("this network has no key that orders of a flow curve are encrypted to".into());
        }
        let default_venue = address_of(&p.pool);
        let venue_id = if venue_id_hex.trim().is_empty() {
            default_venue
        } else {
            decode_hex_exact("venue_id_hex", venue_id_hex)?
        };
        let spend = Spend::from_bytes(&unhex("a spend", spend_wire_hex)?).ok_or("not a spend")?;
        // Whatever comes of it, the batch has named it.
        self.named.insert(spend.made[0]);
        let wire = unhex("flow_ciphertext_wire_hex", flow_ciphertext_wire_hex)?;
        let ciphertext = FlowOrderCiphertext::from_bytes(&wire)
            .map_err(|e| format!("malformed Hint-MLWE FlowOrderCiphertext: {e:?}"))?;
        if ciphertext.escrow_note_cm != spend.made[0] {
            return Err("flow ciphertext escrow_note_cm does not match spend's first output note".into());
        }
        if venue_id != amm::flow_venue(&notes.key) {
            return Err("the shielded account trades with its pool alone, and the order is of another venue".into());
        }
        if ciphertext.venue_id != venue_id {
            return Err("flow ciphertext venue_id does not match venue_id_hex".into());
        }
        if self.w.slot() > *until {
            return Err("an offer past its last slot".into());
        }
        if env.orders_that_fit(notes, self.w.slot())? < crate::inputs::LEAST_ORDERS {
            return Err(env.lane_is_full(self.w.slot()));
        }
        if !payout.sized()
            || payout.sealed_hex.is_some()
            || !payout.commitment_hex.eq_ignore_ascii_case(&hex::encode(spend.made[0]))
        {
            return Err("flow order payout record must match spend's escrow commitment with no pre-filled sealed memo".into());
        }
        if let Some(cap_hex) = keeper_cap_hex {
            let cap = KeeperFillCap::from_bytes(&unhex("keeper_cap_hex", cap_hex)?)
                .map_err(|e| format!("a keeper's capability: {e:?}"))?;
            validate_flow_cap(p, &venue_id, &spend.made[0], &cap)?;
        } else if let Some((cap, _)) = env.flow_caps.get(&spend.made[0]) {
            validate_flow_cap(p, &venue_id, &spend.made[0], cap)?;
        }
        // An escrow is recorded under its commitment when its batch clears. Two orders of one commitment (one owner's, by the same salt and terms) would be one record, and the batch that is locked with
        // the second could not be run: it is refused here, where it costs nobody anything.
        if notes.pending().contains_key(&spend.made[0]) {
            return Err("an order with this escrow cleared and waits for its owner: settle it, or make the new order's note with another salt".into());
        }
        if self.w.state.opened_notes.iter().flatten().any(|n| spend.nullifiers.contains(n)) {
            return Err(crate::inputs::IN_A_SUM.into());
        }
        if self.swaps.iter().any(|s| s.intent.note == spend.made[0] && s.intent.nullifiers != spend.nullifiers) {
            return Err("another order of this batch has this escrow".into());
        }
        env.checked(|| crate::inputs::check_flow_admission(env, &ciphertext, &spend.made[2], flow_admit_hex.as_deref()))?;
        recorded(change.as_ref(), &spend.made[1])?;
        let ciphertext = flow_order_digest(&wire, *crowd);
        fresh(env, &self.w, notes, &spend, 0, &flow_order_binding_of(&notes.scope(), &venue_id, *until, &ciphertext))?;
        env.takes()?;
        let limit = notes.key.slots() * 64;
        // Replacing an earlier flow order on the same note requires a strictly later expiry slot.
        if let Some(at) = self.swaps.spending(&spend.nullifiers) {
            if self.swaps[at].intent.until >= *until {
                return Err("another intent of this note is in the batch: one that replaces it is good for longer".into());
            }
            self.drop_swap(at, "a later intent of the same note took its place");
        }
        if self.swaps.len() >= limit {
            return Err("the batch's flow-curve window is full: your note is not spent".into());
        }
        Ok(FlowSwap {
            item: item_idx,
            intent: Intent { anchor: spend.anchor, nullifiers: spend.nullifiers, note: spend.made[0], until: *until, crowd: *crowd },
            fill: Some(Box::new(Fill { spend, ciphertext, payout: payout.clone(), change: change.clone() })),
        })
    }

    /// An order that a one-time key signed, for the pool whose orders the proof of a batch takes in.
    fn order(&self, env: &Env, a: &MempoolAction, item: Option<usize>) -> Result<Asked, String> {
        let p = env.pool.as_ref().and_then(|p| p.proved.as_ref()).ok_or(NO_PROVED_POOL)?;
        let (market, asset, owner_key, sell, amount, least, limit, fee, until, signature_hex) = match a {
            MempoolAction::FissionOrder { owner_key, sell, amount, least, fee, until, signature_hex, .. } =>
                (p.at, p.key.asset, owner_key, sell, amount, least, None, fee, until, signature_hex),
            MempoolAction::Market { act: MarketAct::Order { venue, owner_key, sell, amount, least, limit, fee, until, once, signature_hex, .. } } => {
                if once.is_some() {
                    return Err("once is for personal books alone".into());
                }
                let e = env.markets.as_ref().filter(|e| e.proved_market(venue).is_some()).ok_or(UNREAD)?;
                let price = limit.as_deref().map(|p| p.parse::<u128>().map_err(|_| "invalid price limit")).transpose()?;
                if *venue == e.book && price.is_some_and(|p| p > u128::from(u64::MAX)) {
                    return Err("the book price limit must fit one word".into());
                }
                (*venue, e.asset, owner_key, sell, amount, least, price, fee, until, signature_hex)
            }
            _ => return Err("not a signed order".into()),
        };
        let (l, signature) = (self.ledger(), Signature::from_bytes(&unhex("signature_hex", signature_hex)?).ok_or("not a one-time signature")?);
        let v = vk_account(l, owner_key)?;
        let (vk, commitment) = narrow(&v.vk).zip(narrow(&v.commitment)).ok_or("an account that the ledger does not keep so")?;
        let order = orders::Order { market, asset, sell: *sell, amount: *amount, least: *least, fee: *fee, last: *until };
        if l.slot > *until {
            return Err("an order past its last slot".into());
        }
        let order = orders::Filled { key: *owner_key, commitment, vk, order, limit, paid: 0, slot: l.slot, signature };
        if order.signature.nonce != v.nonce || !order.good(&env.inst) {
            return Err("the owner's signature of an order, by the one-time key of its account's number".into());
        }
        if self.orders.len() >= orders::ORDERS {
            return Err("this batch has all the orders it can: send it for the next".into());
        }
        // After the orders that this batch has already: the pool takes them in their order, all or none.
        let asks: Vec<_> = self.orders.iter().map(|a| &a.order).filter(|o| o.order.market == market).chain([&order]).map(request).collect();
        self.w.can_fill(env, market, &asks)?;
        let needs = if *sell { [*fee, *amount] } else { [amount.checked_add(*fee).ok_or("an amount")?, 0] };
        if order.order.moves(0).is_none() || net(&v.port, NATIVE) < i128::from(needs[0]) || net(&v.port, asset) < i128::from(needs[1]) {
            return Err("more than the account has".into());
        }
        has_room_for(v, asset)?;
        Ok(Asked { item, order })
    }

    /// The order at `i` waits for another batch. Its note is not spent.
    fn rest(&mut self, i: usize) {
        let s = &self.swaps[i];
        self.w.state.window.push(Resting { intent: s.intent.note, until: s.intent.until, crowd: s.intent.crowd });
        if let Some(r) = s.item.and_then(|at| self.results.get_mut(at)) {
            *r = Ok(json!({ "waits": true, "until": dec(s.intent.until), "met": false }));
        }
    }

    /// Clear the orders `of` a flow curve that opened to `opened`, all of them, in one transaction with the pool (or resting `DarkLadder` liquidity).
    ///
    /// The clearing is a function of the sum, the ladder and the state here, and nobody chooses: each order's escrow is recorded beside what the batch cleared at, and its owner settles it. A batch that says another
    /// clearing, or none where there is one, is no batch. Where nobody's order meets another's the clearing gives every order nothing and all of its escrow back. `None`: some would meet, and the venue
    /// pays for no crossing of theirs. Then no order was made: its note is unspent.
    ///
    /// Where Solana follows every leg ([`Env::keeps_caps`]) the orders are paid in the batch by whoever can open them.
    fn pay_flow(&mut self, env: &Env, public: &PublicPart, prove: bool, p: &PoolEnv, of: &[usize], opened: &OpenedFlow) -> Result<Option<(FlowClear, FlowFees)>, String> {
        let (notes, pool) = self.w.state.notes.as_deref().zip(self.w.state.pool).ok_or("no shielded account")?;
        let clears = opened.candidates(notes.key.on_l1());
        // A bound shared book can close inside the batch, leaving the notes' claim to L1. Elsewhere quote only the
        // ladder whose terms and current book the account in this batch commits to.
        // The registered LP can take a fully paid two-account crossing on a proof vault too.
        let markets = self.w.state.markets.as_ref().filter(|_| !notes.key.on_l1());
        let ledger = self.w.batch.ledger();
        let shared_ctx = env.markets.as_ref().zip(self.w.state.markets.as_ref()).filter(|(e,m)| {
            env.proved && !env.custody_room && notes.key.on_l1() && e.asset == p.shielded.asset &&
                e.shared.is_some_and(|(k,_)| e.known_shared(&k,m,ledger))
        });
        let dl_ctx = env.markets.as_ref().zip(markets).filter(|(e, m)| {
            e.dark_ladder_key.asset == p.shielded.asset
                && ledger.get(&e.dark_ladder).and_then(Account::as_vk).is_some_and(|v| {
                    v.vk == wide(&short(&e.dark_ladder_key.digest()))
                        && v.commitment == wide(&short(&vault_commitment(&m.dark_ladder)))
                        && has_room_for(v, p.shielded.asset).is_ok()
                })
        });
        let reserve = notes.reserve();
        let slot = self.w.slot();
        // What the pool, resting `DarkLadder` liquidity or a self-funding venue pays for an order, the best of the three, and which it is. Where they pay alike the venue comes
        // before the ladder and the ladder before the pool.
        let top = p.ladder.price(127).ok_or("flow ladder overflow")?;
        let venue = |crossing: &amm::FlowCrossing| -> Option<(u64, FlowWay)> {
            let ask = &crossing.ask;
            let pool_paid = fission::run(&p.amm, &pool, &[*ask]).ok().and_then(|(o, _)| o.paid.first().copied()).filter(|paid| *paid >= ask.least);
            // Only the public pool can receive a reserve subsidy. Other venues
            // must pay the orders in full, even if the same trader owns the venue.
            let full = Ask { least: crossing.owed, ..*ask };
            let ladder_paid = dl_ctx.and_then(|(e, m)| markets::clear_dark_ladder_for_flow_ask(e, &m.dark_ladder, full)).map(|(_, paid, ..)| paid);
            let venue_paid = if notes.key.on_l1() && env.proved && env.venues {
                env.markets.as_ref().zip(self.w.state.markets.as_ref()).and_then(|(e, m)| {
                    let home = dsig_solana_wire::claim_run::shielded::residual_home(e.residual_pool?, p.shielded.asset);
                    let open = m.venues.get(&home)?;
                    if !markets::bearer::lp_keyed(e, ledger, &home, open) { return None; }
                    let fill = open.before.flow_fill(&open.key, slot, p.shielded.asset, &full)?;
                    // Only exact whole lots can cross directly. No price
                    // remainder may become a fee on the two-party path.
                    (fill.gave == full.amount).then_some((home, fill))
                })
            } else { markets.and_then(|m| markets::venue_for_flow_ask(m, ledger, slot, p.shielded.asset, &full)) };
            let shared_paid = shared_ctx.and_then(|(e,m)| e.cross(m,p.notes,full,self.w.state.seq))
                .and_then(|(_,f)| if let panzk_zkvm::solana_squared::fission_lob::Answer::Paid(n) = f.answer { Some(n) } else { None });
            let ways = [shared_paid.map(|n| (n,FlowWay::Shared)), pool_paid.map(|n| (n, FlowWay::Pool)), ladder_paid.map(|n| (n, FlowWay::Ladder)), venue_paid.map(|(home, fill)| (fill.paid, FlowWay::Venue(home)))];
            ways.into_iter().flatten().filter(|(paid, way)| *way == FlowWay::Pool || *paid >= crossing.owed).max_by_key(|w| w.0)
        };
        // The clearing that is paid, and the grains that cross by it: nobody chooses ([`amm::flow_route`]).
        // The reserve gives to orders that paid for their clearing, and to no others.
        let lends = opened.lends(&p.shielded, reserve)?;
        let route = amm::flow_route_opened(&clears, opened, lends, top, venue);
        self.flow_owed = route.is_some();
        let by_rule = (!notes.key.on_l1())
            .then(|| route.as_ref().map(|(clear, crossing)| FlowPaid::waiting_opened(*clear, opened, crossing.as_ref().map(|x| x.1), of.iter().map(|i| self.swaps[*i].intent.note).collect())))
            .flatten()
            .transpose()?;
        let paid = match &public.flow_paid_hex {
            _ if !notes.key.on_l1() => match (by_rule, &public.flow_paid_hex) {
                (Some(paid), Some(h)) if h.trimmed()? == paid.to_bytes() => paid,
                (Some(paid), None) if prove => paid,
                (None, None) => return Ok(None),
                (Some(_), None) => return Err("a batch that opens a sum and does not say what it cleared at".into()),
                (_, Some(_)) => return Err("a clearing that is not what the sums and the venue make it".into()),
            },
            Some(h) => FlowPaid::from_bytes(h.trimmed()?).ok_or("not how orders are paid")?,
            None if prove => {
                let mut kept_caps = Vec::new();
                for &i in of {
                    let s = &self.swaps[i];
                    let Some((cap, _)) = env.flow_caps.get(&s.intent.note) else { return Ok(None) };
                    kept_caps.push(cap.clone());
                }
                let Some((clear, crossing)) = route else { return Ok(None) };
                let pool_paid = crossing.map(|(_, paid, _)| paid);
                let seed = env.seed(b"flow", &[&self.w.state.ledger.commitment(), &self.w.state.seq.to_le_bytes()]);
                FlowPaid::prove(&p.shielded, &notes.scope(), clear, &kept_caps, pool_paid, env.profile(), seed)?
            }
            None => return Ok(None),
        };
        let waiting_set: BTreeSet<Hash> = paid.waiting_escrows.iter().copied().collect();
        if waiting_set.len() != paid.waiting_escrows.len() {
            return Err("duplicate waiting escrow in flow_paid".into());
        }
        let mut kept_of = Vec::new();
        let mut waiting_of = Vec::new();
        for &i in of {
            let s = &self.swaps[i];
            if waiting_set.contains(&s.intent.note) {
                waiting_of.push(i);
            } else {
                kept_of.push(i);
            }
        }
        if waiting_of.len() != paid.waiting_escrows.len() {
            return Err("waiting escrow in flow_paid is not among the summed orders".into());
        }
        if waiting_of.is_empty() && paid.waiting_crossed != [0, 0] {
            return Err("waiting crossed grains without waiting orders".into());
        }
        // The clearing is what the sums make of it, and so are the grains that cross: an order whose ciphertext says something else than its escrow pays nobody.
        let clear = paid.clear;
        let [into, out] = paid.crossed();
        let (clear_bought, clear_sold) = opened
            .bought(&clear)
            .zip(opened.sold(&clear))
            .ok_or("orders that are not paid as their sums say")?;
        if !clears.contains(&clear) || into + clear_sold != out + clear_bought {
            return Err("orders that are not paid as their sums say".into());
        }
        let crossing = match route {
            Some((c, crossing)) if c == clear => crossing,
            // Another of the sums' clearings is taken where the venue pays it the batch's price by itself. The reserve gives for one alone, the one that takes least of it.
            _ => match amm::FlowCrossing::new(&clear, clear_bought, clear_sold, lends, top)? {
                None => None,
                Some(x) => {
                    let (paid, way) = venue(&x).ok_or("a pool that does not pay the batch's price")?;
                    if paid < x.owed {
                        return Err("the venue's reserve gives for a clearing where another takes less of it".into());
                    }
                    Some((x, paid, way))
                }
            },
        };
        let (ask, pool_paid, way) = crossing.map_or((None, None, FlowWay::Pool), |(x, paid, way)| (Some(x.ask), Some(paid), way));
        let use_ladder = way == FlowWay::Ladder;
        if paid.pool_paid != pool_paid {
            return Err("the pool pays something else".into());
        }
        let mut fees = FlowFees {
            crossed: [into, out].map(|n| u64::try_from(n.saturating_sub(into.min(out))).unwrap_or(u64::MAX)),
            ladder: use_ladder,
            clearing_fee: if p.shielded.on_l1() { paid.charged()? } else { opened.fee(&p.shielded)? },
            gave: ask.map_or(0, |a| a.amount),
            paid: pool_paid.unwrap_or(0),
            owed: crossing.map_or(0, |(x, ..)| x.owed),
            ..FlowFees::default()
        };
        let made_here = public.flow_paid_hex.is_none().then(|| paid.to_bytes());
        let to_spend = |i: &usize| {
            let s = &self.swaps[*i];
            let f = s.fill.as_ref().ok_or("a replay receipt cannot pay an order")?;
            Ok::<_, String>(FlowSpend { spend: f.spend.clone(), until: s.intent.until, ciphertext: f.ciphertext })
        };
        let orders: Vec<FlowSpend> = kept_of.iter().map(to_spend).collect::<Result<_, _>>()?;
        let waiting: Vec<FlowSpend> = waiting_of.iter().map(to_spend).collect::<Result<_, _>>()?;
        let f = FlowBatch { orders, waiting, paid };
        env.checked(|| f.check(&p.shielded, &notes.scope(), env.profile(), Some(opened)))?;
        // It is paid as the route says. What goes wrong from here on does for everybody.
        (self.flow_owed, self.flow_used) = (route.is_some_and(|r| r.0 != clear), true);
        let (cms, nfs, pairs, amounts) = (f.made(&p.shielded), f.nullifiers(), f.paid.notes.clone(), f.paid.amounts.clone());
        let m = notes.flowed(f, self.w.slot(), Some(opened))?;
        let asset = p.shielded.asset;
        let bound_lp = matches!(way, FlowWay::Venue(_)) && p.shielded.on_l1();
        let mut salt = if bound_lp { dsig_solana_wire::claim_run::shielded::residual_salt(slot, vk_account(self.w.batch.ledger(), &p.notes)?.nonce) }
            else { [self.w.state.seq, FLOW_SALT, 0, 0] };
        let mut bound_run = None;
        let mut legs = vec![leg(p.notes, m.after.commitment(), m.moved[0], (asset, m.moved[1]), Auth::Claimed)];
        let mut proofs = vec![Some(Proof::Shielded(Box::new(m.leg)))];
        let mut tx_fee = 0u64;
        if let Some(ask) = ask {
            if way == FlowWay::Shared {
                let (e,markets) = shared_ctx.ok_or("missing shared order book")?;
                let at = markets.shared.as_ref().ok_or("missing receipt tree")?;
                let full = Ask { least:fees.owed,..ask };
                let (a,fill) = e.cross(markets,p.notes,full,self.w.state.seq).ok_or("shared book no longer fills the residual")?;
                if fill.answer != panzk_zkvm::solana_squared::fission_lob::Answer::Paid(fees.paid) { return Err("shared residual price changed".into()); }
                let (first,proof) = self.w.shared_leg(env,e,at,a,&fill,prove)?;
                fees.shared_book = Some(hex::encode(address_of(&a.market)));
                salt = fill.salt;
                legs.insert(0,first);
                proofs.insert(0,proof);
                fees.pool_fee = fill.after.reserves.fees - at.reserves.fees;
                fees.withheld = fill.after.reserves.withheld - at.reserves.withheld;
                self.w.state.markets.as_mut().ok_or("no markets")?.shared = Some(fill.after);
                self.w.mark_recursive();
            } else if let FlowWay::Venue(home) = way {
                // One trade of the venue's, shown by its account's leg as any other: its fee is the shares' and the two pots', and of a purchase's lamports what its whole
                // lots do not take is the proposer's, as with the dark ladder.
                let venues = &mut self.w.state.markets.as_mut().ok_or("no venue")?.venues;
                let open = venues.get(&home).cloned().ok_or("no such venue")?;
                let fill = open.before.flow_fill(&open.key, slot, asset, &ask).filter(|f| Some(f.paid) == pool_paid).ok_or("the venue does not fill the flow residual as the batch says")?;
                let (lamports, tokens) = if ask.sell { (-signed(fill.paid)?, signed(fill.gave)?) } else { (signed(fill.gave)?, -signed(fill.paid)?) };
                if bound_lp {
                    use panzk_zkvm::solana_squared::{step::closing::Place, venue_circuit::general::autopoietic};
                    let account = vk_account(self.w.batch.ledger(), &home)?;
                    let at = Place { tx: [0; 4], nonce: account.nonce, slot, key: home, inst: env.inst };
                    let (_, plan) = autopoietic::pay_flow(&open.key, &open.before, at, p.notes, salt, &ask)?;
                    if (plan.moves.lamports, plan.moves.amount) != (lamports, tokens) || plan.after != fill.after {
                        return Err("residual gains differ from the venue".into());
                    }
                    legs.push(leg(home, plan.after_root(), lamports, (asset, tokens), Auth::Claimed));
                    proofs.push(None);
                    bound_run = Some(plan.run);
                } else {
                    legs.push(leg(home, short(&fill.after.commitment()), lamports, (asset, tokens), Auth::Claimed));
                    let action = AutopoieticMove::TradeWithFeeSplit { route: fill.route.clone() };
                    proofs.push(Some(Proof::AutopoieticVenue(Box::new(AutopoieticLeg { key: open.key.clone(), before: open.before.clone(), action }))));
                }
                venues.insert(home, Arc::new(AutopoieticLeg { key: open.key.clone(), before: fill.after, action: AutopoieticMove::TickGauge }));
                tx_fee = ask.amount.checked_sub(fill.gave).ok_or("venue overdraw")?;
                if bound_lp && tx_fee != 0 { return Err("nonzero LP routing fee".into()); }
                (fees.venue, fees.venue_fee, fees.venue_back) = (Some(hex::encode(address_of(&home))), fill.fee, fill.back);
            } else if use_ladder {
                let (me, markets_state) = env.markets.as_ref().zip(self.w.state.markets.as_mut()).ok_or("no dark ladder venue")?;
                let (after_dl, paid_dl, surplus_fee, dl_leg, dl_res) =
                    markets::clear_dark_ladder_for_flow_ask(me, &markets_state.dark_ladder, ask).ok_or("dark ladder did not clear flow residual")?;
                let (dl_lamports, dl_tokens) = if ask.sell {
                    (-signed(paid_dl)?, signed(ask.amount)?)
                } else {
                    (signed(ask.amount - surplus_fee)?, -signed(paid_dl)?)
                };
                legs.push(leg(me.dark_ladder, short(&vault_commitment(&after_dl)), dl_lamports, (asset, dl_tokens), Auth::Claimed));
                proofs.push(Some(Proof::DarkLadder(Box::new(dl_leg))));
                markets_state.dark_ladder = after_dl;
                markets_state.dark_ladder_last = Some((self.w.state.seq, dl_res));
                tx_fee = surplus_fee;
            } else {
                let o = if prove {
                    let seed = env.seed(b"flow pool", &[&self.w.state.ledger.commitment(), &self.w.state.seq.to_le_bytes()]);
                    let (o, l) = fission::prove(&p.amm, &pool, &[ask], env.profile(), seed).map_err(why)?;
                    proofs.push(Some(Proof::FissionedPool(Box::new(l))));
                    o
                } else {
                    proofs.push(None);
                    fission::run(&p.amm, &pool, &[ask]).map_err(why)?.0
                };
                legs.push(leg(p.pool, o.after.commitment(), o.gained[0], (asset, o.gained[1]), Auth::Claimed));
                (fees.pool_fee, fees.withheld) = (o.after.fees - pool.fees, o.after.withheld - pool.withheld);
                self.w.state.pool = Some(o.after);
            }
        }
        tx_fee = tx_fee.checked_add(fees.clearing_fee).filter(|f| *f < LIMIT).ok_or("flow fee overflow")?;
        fees.settler_fee = tx_fee;
        fees.reserve = m.after.reserve();
        fees.reserve_gain = [0, 1].map(|i| (i128::from(fees.reserve[i]) - i128::from(reserve[i])).clamp(i64::MIN.into(), i64::MAX.into()) as i64);
        fees.unclaimed = fees.paid.saturating_sub(fees.owed).saturating_sub(fees.reserve_gain.iter().map(|g| (*g).max(0) as u64).sum());
        // An owner finds both of its notes by one record: they have one salt.
        let mut records = Vec::new();
        for (order, (i, pair)) in kept_of.iter().zip(&pairs).enumerate() {
            let s = &self.swaps[*i];
            let f = s.fill.as_ref().ok_or("missing paid order")?;
            records.extend(pair.iter().enumerate().map(|(asset, cm)| ShieldedRecordWire {
                commitment_hex: hex::encode(cm),
                sealed_hex: Some(hex::encode(amounts[order][asset])),
                ..f.payout.clone()
            }));
            records.extend(f.change.clone());
            if let Some(r) = s.item.and_then(|at| self.results.get_mut(at)) {
                *r = Ok(json!({ "money": hex::encode(pair[0]), "goods": hex::encode(pair[1]), "clearing_tick": clear.tick, "price": dec(clear.price), "size": dec(clear.size), "k_buy": clear.k_buy, "k_sell": clear.k_sell }));
            }
        }
        for &i in &waiting_of {
            let s = &self.swaps[i];
            let f = s.fill.as_ref().ok_or("missing pending order")?;
            records.extend(f.change.clone());
            if let Some(r) = s.item.and_then(|at| self.results.get_mut(at)) {
                *r = Ok(json!({ "pendingSelfSettle": true, "escrowCm": hex::encode(s.intent.note), "clearing_tick": clear.tick, "price": dec(clear.price), "size": dec(clear.size), "k_buy": clear.k_buy, "k_sell": clear.k_sell }));
            }
        }
        self.w.notes_made(m.after, cms, records);
        self.w.spent(&p.shielded, nfs);
        self.w.run_shown(&Transaction { salt, legs, fee: tx_fee, ..Transaction::default() }, proofs)?;
        if let Some(run) = bound_run {
            use panzk_zkvm::solana_squared::{step::closing::ProgramCall, venue_circuit::general::autopoietic};
            self.w.mark_recursive();
            let i = self.w.batch.claims().len() - 1;
            let claim = &self.w.batch.claims()[i];
            let desc = crate::core::bearer_descriptor(autopoietic::SHAPE)?;
            run.check_leg(&env.inst, claim, desc.digest())?;
            if !panzk_zkvm::sem_vm::SemTileCounts::of(&run.execute()?).fits(autopoietic::room()) {
                return Err("residual exceeds venue proof room".into());
            }
            if prove {
                let seed = env.seed(b"LP residual", &[&address_of(&claim.digest(&env.inst).ok_or("missing flow claim")?)]);
                let leg = run.bound(&env.inst, claim, &desc, autopoietic::room(), seed)?;
                let call = ProgramCall::from_node_bytes(&leg.node_bytes().map_err(why)?)?;
                call.check_node(&env.inst, claim)?;
                self.w.set_proof(i, Proof::Proven(Box::new(call)));
            }
        }
        self.flow_paid = made_here;
        Ok(Some((clear, fees)))
    }

    /// What the batch opens the sum of its orders to, if it does.
    fn opened_here(&self, env: &Env, public: &PublicPart) -> Option<Arc<OpenedFlow>> {
        env.world.flow.clone().or_else(|| env.opened_flow(public)).filter(|o| o.seq() == self.w.state.seq)
    }

    /// The orders that the batch names as summed, by their places here, and the authenticated opening of their sum. `None`: nothing is opened, or one of them is not good any more.
    fn summed(&self, env: &Env, public: &PublicPart) -> Option<(Vec<usize>, Arc<OpenedFlow>)> {
        let opened = self.opened_here(env, public)?;
        let mut first = BTreeMap::new();
        for (i, swap) in self.swaps.iter().enumerate() {
            first.entry(swap.intent.note).or_insert(i);
        }
        let of = opened.notes().iter().map(|n| first.get(n).copied()).collect::<Option<Vec<_>>>()?;
        Some((of, opened))
    }

    /// The trade of the flow curve's orders with the pool.
    fn net(&mut self, env: &mut Env, public: &PublicPart, prove: bool) -> Result<(), String> {
        let slot = self.w.slot();
        self.w.state.window.retain(|r| r.until >= slot && !self.named.contains(&r.intent));
        if self.swaps.is_empty() {
            return Ok(());
        }
        let p = env.pool.clone().ok_or("no pool")?;
        let there: Vec<(Hash, usize)> = self.swaps.iter().filter_map(|s| Some((s.intent.note, s.item?))).collect();

        // Drop any flow orders whose anchor aged out or whose nullifier was spent earlier in Phase (2)/(3).
        if !self.swaps.is_empty() {
            let notes = self.w.state.notes.as_ref().ok_or("no shielded account")?;
            let good = |s: &FlowSwap| {
                notes.anchors().contains(&s.intent.anchor)
                    && s.intent.nullifiers.iter().all(|n| !self.w.is_spent(n))
            };
            let bad: Vec<usize> = self.swaps.places().filter(|i| !good(&self.swaps[*i])).collect();
            bad.into_iter()
                .for_each(|i| self.drop_swap(i, "the account no longer keeps the root of this intent: your note is not spent"));
            // No order comes or goes after this: each is at its number among those that are left.
            self.swaps.close();
        }

        // The orders of which the seats opened the sum, where all of them are still good, and what it is. The others wait.
        let summed = self.summed(env, public);
        // Whatever comes of it, the sum is in the open. Those of its orders that are not paid below wait for no other ([`DeskState::opened_notes`]), also where one of them is not good any more.
        if let Some(opened) = self.opened_here(env, public) {
            let notes: BTreeSet<Hash> = opened.notes().iter().copied().collect();
            self.opened_unpaid.extend(there.iter().filter(|x| notes.contains(&x.0)).map(|x| x.1));
        }
        let mut clear = None;
        if let Some((of, opened)) = &summed {
            let flow = FlowClearedSummary::from_opened(opened, of.len() as u32);
            // A sum of more orders than L1 can be shown was chosen by a maker that is not honest: nobody settles a batch that clears it, so none does.
            let fits = of.len() <= env.orders_that_fit(self.w.state.notes.as_ref().ok_or("no shielded account")?, slot)?;
            if fits && (flow.matched_lots > 0 || !env.keeps_caps()) {
                // Every order that the sums are of is paid, whether it was filled or not. So the block says nothing of who was.
                clear = self.pay_flow(env, public, prove, &p, of, opened)?.map(|(c, fees)| {
                    (c, FlowClearedSummary { fee: fees.pool_fee.saturating_add(fees.settler_fee).saturating_add(fees.venue_fee - fees.venue_back), fees, ..flow })
                });
            }
            if let Some((c, flow)) = &clear {
                let left_out = std::mem::take(&mut self.w.state.window).into_iter().map(|r| r.intent).collect();
                // What the account traded with the venue: the grains that crossed, in units of what it gave and of what it was paid.
                self.w.state.cleared = Some(Cleared {
                    seq: self.w.state.seq,
                    sell: flow.fees.crossed[1] != 0,
                    amount: flow.fees.gave,
                    paid: flow.fees.paid,
                    fee: flow.fee,
                    rate: [c.price, c.size, c.price, c.size],
                    filled: of.len(),
                    passed: vec![],
                    left_out,
                    flow_curve: Some(flow.clone()),
                });
            }
        }
        let mut included = vec![false; self.swaps.len()];
        if let Some((indices, _)) = summed {
            for i in indices {
                included[i] = true;
                if let Some(at) = self.swaps[i].item {
                    if clear.is_some() {
                        self.opened_unpaid.remove(&at);
                        self.paid_flow.insert(at);
                    }
                }
            }
        }
        for (i, summed) in included.into_iter().enumerate() {
            if !summed && !self.swaps[i].item.is_some_and(|at| self.opened_unpaid.contains(&at)) {
                self.rest(i);
            } else if clear.is_none()
                && let Some(r) = self.swaps[i].item.and_then(|at| self.results.get_mut(at))
            {
                // It is in no other sum, and neither is its note, which is not spent ([`crate::inputs`]).
                *r = Ok(json!({ "waits": false, "met": false, "again": crate::inputs::IN_A_SUM }));
            }
        }
        Ok(())
    }

    /// The trades of one-time keys with their pool, a transaction. What fails here is nobody else's.
    fn trade_proved(&mut self, env: &Env, prove: bool) {
        let mut by = BTreeMap::<Root, Vec<Asked>>::new();
        for a in std::mem::take(&mut self.orders) {
            by.entry(a.order.order.market).or_default().push(a);
        }
        for asked in by.into_values() {
            let r = self.w.try_append(|w| w.trade_proved(env, &asked, prove));
            for (i, a) in asked.iter().enumerate() {
                if let Some(slot) = a.item.and_then(|at| self.results.get_mut(at)) {
                    *slot = match &r {
                        Ok(paid) => Ok(json!({ "paid": dec(paid[i]), "proofMode": "l1_proof" })),
                        Err(e) => Err(format!("the pool did not trade: {e}")),
                    };
                }
            }
        }
    }

    /// Sweeps of the proved `DarkLadder` vault, each as its own bound-proof transaction.
    fn trade_ladders(&mut self, env: &Env, prove: bool) {
        for sweep in std::mem::take(&mut self.ladders) {
            let r = self.w.try_append(|w| {
                let told = w.sweep_proved(env, &sweep, prove)?;
                w.fits(env)?;
                Ok(told)
            });
            if let Some(slot) = sweep.item.and_then(|at| self.results.get_mut(at)) {
                *slot = r;
            }
        }
    }

    /// What the house does next in this batch, if anything.
    pub fn house_next(&self, env: &Env, sealed: bool) -> Option<MempoolAction> {
        markets::house_next(env, &self.w, sealed).map(|act| MempoolAction::Market { act })
    }

    /// The fee of a sealed order, paid by its payer's leg. `Err` when the payer cannot, or signed another.
    pub fn pay_blind(&mut self, env: &mut Env, prices: &Prices, o: &SealedOrder, void: bool) -> Result<u64, String> {
        let (lamports, message, signature) = match &o.void {
            None => (blind_fee(prices, o.ciphertext.len(), o.bits, o.tip).ok_or("an amount")?, &o.fee, o.fee_signature),
            Some((m, s)) => {
                let [fee, all] = slot_fees(prices, env.key_set, o.ciphertext.len(), o.bits, o.tip).ok_or("an amount")?;
                if void { (all, m, *s) } else { (fee, &o.fee, o.fee_signature) }
            }
        };
        // A trade that its account signed is for the nonce that the account has now, and the pool trades with all of the batch's trades or with none.
        let key = account_of(self.ledger(), &o.payer);
        if self.held.contains(&key) {
            return Err("the account already trades in this batch".into());
        }
        let pay = |env: &Env, w: &mut Work| {
            let v = vk_account(w.batch.ledger(), &key)?;
            let com = narrow(&v.commitment).ok_or("a commitment")?;
            if blind_fee_message(&env.inst, key, &o.payer, &com, v.nonce, w.slot(), &o.ciphertext, lamports) != *message {
                return Err("the fee is not of this ciphertext, price, slot and nonce".to_string());
            }
            let legs = vec![leg(key, com, -signed(lamports)?, (NATIVE, 0), Auth::Claimed)];
            let proof = Proof::Signed { desc: VkDesc::Signer(o.payer), signature };
            w.run(&Transaction { salt: SealedOrder::fee_salt(&o.ciphertext), legs, fee: lamports, ..Transaction::default() }, vec![proof])
        };
        tried(env, &mut self.w, pay)?;
        Ok(lamports)
    }

    /// Phase (3): Execute an opened single-use GGM [`SealedPayload`] or blind [`Payload`] BEFORE Phase (4)
    /// venue clearing (`FlowCurve` `AggregateExcessDemand` + `DarkLadder` / `ScoringDealer` / AMM).
    fn run_opened_ggm_bytes(&mut self, env: &mut Env, raw: &[u8], bits: Option<u64>) -> Result<(), String> {
        let paid_for = |takes: u64| if bits.is_some_and(|b| takes > b) { Err("more trace bits than it paid for".to_string()) } else { Ok(()) };
        if let Ok(sp) = SealedPayload::from_bytes(raw) {
            // The contract's or the agent's leg, and the prize that leaves; a letter's leg; and the directory's for a name.
            paid_for(match &sp {
                SealedPayload::CombinatorialIntent { .. } => 0,
                SealedPayload::ZoleanSupercompilerBounty { .. } => transfer_bits(1, 1),
                SealedPayload::SovereignAgentTurn { .. } | SealedPayload::ObliviousHandleClaim { .. } => transfer_bits(1, 0),
            })?;
            return match sp {
                // Saying that it was taken would be a lie: nothing here clears one.
                SealedPayload::CombinatorialIntent { .. } => Err("no venue of this ledger clears an intent on several markets yet".into()),
                SealedPayload::ZoleanSupercompilerBounty {
                    bounty_account,
                    submitter_owner,
                    slbc_bytes,
                    slrn_bytes,
                    ratchet_cert_bytes,
                    ..
                } => {
                    let h = *blake3::Hasher::new_derive_key("solana-squared.kernel-bounty-open/v1")
                        .update(&self.w.state.seq.to_le_bytes())
                        .update(&bounty_account)
                        .update(&submitter_owner)
                        .update(&ratchet_cert_bytes)
                        .finalize()
                        .as_bytes();
                    let salt: Root = std::array::from_fn(|i| u64::from_le_bytes(h[8 * i..8 * i + 8].try_into().expect("8 bytes")));
                    let agent = self.w.state.agents.contains_key(&key_of(&bounty_account));
                    let act = if agent {
                        MempoolAction::AgentMove {
                            address_hex: hex::encode(bounty_account),
                            what: AgentAct::Improve {
                                brain: BrainWire { slbc_hex: hex::encode(slbc_bytes), slrn_hex: hex::encode(slrn_bytes) },
                                certificate_hex: hex::encode(ratchet_cert_bytes),
                                finder_hex: hex::encode(submitter_owner),
                                least: 0,
                            },
                            number: salt[0],
                            with: None,
                        }
                    } else { MempoolAction::KernelBountyImprove {
                        address_hex: hex::encode(bounty_account),
                        salt,
                        slbc_hex: hex::encode(slbc_bytes),
                        slrn_hex: hex::encode(slrn_bytes),
                        certificate_hex: hex::encode(ratchet_cert_bytes),
                        finder_hex: hex::encode(submitter_owner),
                        to: None,
                        to_new_commitment: None,
                        auth_hex: None,
                        signer_pubkey_hex: None,
                    } };
                    tried(env, &mut self.w, |env, w| w.act(env, &act, Beside::default()))?;
                    Ok(())
                }
                SealedPayload::SovereignAgentTurn {
                    agent_key,
                    episode_nonce,
                    message_bytes,
                    ..
                } => {
                    let words: Vec<u64> = message_bytes
                        .chunks(8)
                        .map(|c| {
                            let mut b = [0u8; 8];
                            b[..c.len()].copy_from_slice(c);
                            u64::from_le_bytes(b)
                        })
                        .collect();
                    let act = MempoolAction::AgentMove {
                        address_hex: hex::encode(agent_key),
                        what: AgentAct::Mail { words, fee: 0 },
                        number: episode_nonce,
                        with: None,
                    };
                    tried(env, &mut self.w, |env, w| w.act(env, &act, Beside::default()))?;
                    Ok(())
                }
                SealedPayload::ObliviousHandleClaim { claim_witness, .. } => {
                    let act = MempoolAction::Name { tx_hex: hex::encode(claim_witness) };
                    self.w.try_append(|w| {
                        w.act(env, &act, Beside::default())?;
                        w.fits(env)
                    })
                }
            };
        }
        let a: MempoolAction = serde_json::from_slice(raw).map_err(why)?;
        if bits.is_some() {
            paid_for(match &a {
                MempoolAction::TransferOrExit { .. } => crate::inclusion::usage(&a, 0).bits,
                MempoolAction::Market { act } => markets::sealed_bits(env, act, self.w.slot())?,
                MempoolAction::FissionOrder { .. } | MempoolAction::FlowCurveOrder { .. } => trace_bits(4, 0),
                _ => return Err("not a supported sealed action".into()),
            })?;
        }
        if let Err(e) = env.judges(&a, &self.w.state.admitted) {
            self.unjudged = Some(e.clone());
            return Err(e);
        }
        self.may_take(env, &a)?;
        match &a {
            // The seats sum the orders of the inputs that they sealed, and what an envelope holds is in none of those.
            MempoolAction::FlowCurveOrder { .. } => Err("an order of the flow curve in an envelope: it is encrypted as it is, so send it by itself".into()),
            MempoolAction::Market { act } if env.markets.as_ref().is_some_and(|e| e.shared_act(act)) => {
                self.shared_order(env,act)?;
                Ok(())
            }
            MempoolAction::Market { act } if env.markets.as_ref().is_some_and(|e| e.personal(act)) => {
                tried_with(env, &mut self.w, act, |env, w, act| w.personal_fill(env, act), |_| Ok(()))?;
                Ok(())
            }
            MempoolAction::Market { act: act @ (MarketAct::DealerFill { .. } | MarketAct::Margin { .. } | MarketAct::VenueOrder { .. } | MarketAct::PublishFeed { .. } | MarketAct::ResolveFeed { .. }) } => {
                self.w.isolated(|w| { w.issue_claim(env, act, false)?; w.run_check() })?;
                self.held.extend(markets::touches(env, act));
                self.dealers.push((None, Box::new(act.clone())));
                Ok(())
            }
            MempoolAction::Market { act: act @ MarketAct::DarkLadderSweep { .. } } => {
                let s = markets::LadderSweep::read(env, &mut self.w, &self.ladders, None, act)?;
                self.held.insert(s.owner_key);
                self.ladders.push(s);
                Ok(())
            }
            MempoolAction::FissionOrder { .. } | MempoolAction::Market { act: MarketAct::Order { .. } } => {
                let o = self.order(env, &a, None)?;
                self.held.insert(o.order.key);
                self.orders.push(o);
                Ok(())
            }
            _ => {
                tried_with(env, &mut self.w, Beside::read(&a), |env, w, b| w.act(env, &a, b?), |_| Ok(()))?;
                Ok(())
            }
        }
    }

    /// What an opened order holds. Runs in Phase (3) BEFORE Phase (4) venue clearing.
    fn run_blind(&mut self, env: &mut Env, bits: u64, p: &Payload) -> Result<(), String> {
        self.run_opened_ggm_bytes(env, &p.message, Some(bits))
    }
}

/// Check the action alone, then append it under a checkpoint of the accepted prefix.
fn tried<R>(env: &mut Env, w: &mut Work, f: impl Fn(&Env, &mut Work) -> Result<R, String>) -> Result<R, String> {
    tried_with(env, w, (), |env, w, ()| f(env, w), |_| Ok(()))
}

/// Public actions have one more check after the room check, still inside the trial.
fn tried_with<R, T: Clone>(
    env: &mut Env, w: &mut Work, input: T, f: impl Fn(&Env, &mut Work, T) -> Result<R, String>, finish: impl FnOnce(&Env) -> Result<(), String>,
) -> Result<R, String> {
    let alone = |env: &mut Env| w.isolated(|alone| {
        f(env, alone, input.clone())?;
        // The vault program pays no exit to the vault itself (`bridge::claim`), so whoever sent lamports there would have lost them, and the batch's settler the rent of its record. That is so whatever
        // kind of action it is that they leave by.
        if alone.batch.exits().iter().any(|x| x.to == key_of(&env.instance)) {
            return Err("that is the vault's own address, and nobody could ever have Solana pay it: name an address of yours".into());
        }
        // A finality action has one bound claim and no other legs. Its
        // registered book has just run on this exact pre-state and Place.
        // The maker must fill this same slot before finish_proofs. Members
        // verify the transmitted proof against the assembled claim.
        if !alone.finality.is_empty() {
            let ([pending], [claim], [None]) = (alone.finality.as_slice(), alone.batch.claims(), alone.proofs.as_slice()) else {
                return Err("unexpected claims alongside a finality action".into());
            };
            env.custody_claims(alone.batch.claims(), &[])?;
            env.code_below()?;
            if !env.proved || !alone.recursive || !pending.matches(0, claim) {
                return Err("a finality proof for another action".into());
            }
            alone.state.shown_to(env);
            alone.batch.run().map_err(|e| format!("the ledger refuses it: {e:?}"))?;
            return Ok(());
        }
        // Bound lane-18 kernel bounty legs have executed their SemVM book and
        // checked their room bounds; any companion leg (e.g. sponsor's Signed
        // leg in KernelBountyFund) is checked by env.shows + all_shown here.
        if !alone.kernel_bounty.is_empty() {
            env.custody_claims(alone.batch.claims(), &alone.shown())?;
            env.code_below()?;
            if !env.proved || !alone.recursive {
                return Err("a kernel bounty proof for another action".into());
            }
            let claims = alone.batch.claims();
            let mut deferred = vec![false; claims.len()];
            for pending in &alone.kernel_bounty {
                let idx = pending.index();
                let Some(claim) = claims.get(idx) else {
                    return Err("a kernel bounty proof for a missing claim".into());
                };
                if deferred[idx] || alone.proofs.get(idx).and_then(|p| p.as_ref()).is_some() || !pending.matches(idx, claim) {
                    return Err("a kernel bounty proof for another claim".into());
                }
                deferred[idx] = true;
            }
            let mut other_claims = Vec::new();
            let mut other_proofs = Vec::new();
            for (idx, (claim, proof)) in claims.iter().zip(std::mem::take(&mut alone.proofs)).enumerate() {
                if deferred[idx] {
                    continue;
                }
                other_claims.push(claim.clone());
                other_proofs.push(proof.ok_or("an action that leaves a claim to its maker")?);
            }
            if !other_claims.is_empty() {
                env.shows(&other_claims, &other_proofs)?;
            }
            alone.state.shown_to(env);
            alone.batch.run().map_err(|e| alone.unsigned.take().unwrap_or_else(|| format!("the ledger refuses it: {e:?}")))?;
            if !other_claims.is_empty() {
                all_shown(env, &other_claims, &other_proofs)?;
            }
            return Ok(());
        }
        // An action by itself brings all of its proofs: what a maker's alone can show is made where the batch is. Of a pass here is what its program read, as in a batch.
        alone.show_doors(env)?;
        let shown = std::mem::take(&mut alone.proofs).into_iter().collect::<Option<Vec<_>>>().ok_or("an action that leaves a claim to its maker")?;
        env.shows(alone.batch.claims(), &shown)?;
        alone.state.shown_to(env);
        alone.batch.run().map_err(|e| alone.unsigned.take().unwrap_or_else(|| format!("the ledger refuses it: {e:?}")))?;
        all_shown(env, alone.batch.claims(), &shown)
    });
    let good = if env.is_told() {
        Ok(())
    } else {
        // What an action brings when it is tried is not there yet.
        let had = env.world.doors.clone();
        let good = env.unnoted(alone);
        env.world.doors = had;
        good
    };
    env.checked(|| good)?;
    env.takes()?;
    let r = w.try_append(|next| {
        let r = f(env, next, input)?;
        // The append still has its rollback snapshot here. An indirect call
        // may have created an account without going through the HTTP surface.
        if let Ok(of) = launchpad::program(env) {
            let homes: BTreeSet<Root> = next.batch.claims().iter().filter_map(|c| match c { Claim::Leg { vk, key, .. } if *vk == of => Some(*key), _ => None }).collect();
            if !homes.iter().all(|k| next.state.launchpad.opens(next.batch.ledger(), k)) {
                return Err("a launch account moved outside the launchpad".into());
            }
        }
        next.fits(env)?;
        finish(env)?;
        Ok(r)
    })?;
    w.state.shown_to(env);
    Ok(r)
}

/// Whether `proofs` show the claims, as whoever receives the proved batch asks it: from the bytes that go to the others.
fn all_shown(env: &mut Env, claims: &[Claim], proofs: &[Proof]) -> Result<(), String> {
    let read = |p: &Proof| {
        let mut w = BinWriter::new();
        crate::wire::write_claim_proof(&mut w, p)?;
        let b = w.finish();
        let mut r = BinReader::new(&b);
        read_claim_proof(&mut r).filter(|_| r.is_empty()).ok_or_else(|| "a proof that nobody else can read".to_string())
    };
    let proofs = proofs.iter().map(read).collect::<Result<Vec<Proof>, String>>()?;
    env.prepare(claims.iter().zip(&proofs))?;
    if stripped(&env.world, &env.of, claims, &proofs)?.is_empty() { Ok(()) } else { Err("a signature that nothing shows".into()) }
}

// --- A whole batch ---

/// What a batch's claims are checked by, beside the batch: the doors that were open in the course of it, and the brains and the other chains as its state had them. Its proof comes when the next
/// batches are made, and by then the issuer may have spoken.
#[derive(Clone)]
struct Known {
    programs: Deployments,
    doors: BTreeMap<Digest, Vec<OpenDoor>>,
    brains: BTreeMap<Digest, Arc<Brain>>,
    seen: panzk_zkvm::solana_squared::market_evidence::Seen,
}

impl Known {
    fn of(env: &Env) -> Self {
        let world = &env.world;
        Known { programs: env.deployed.clone(), doors: world.doors.clone(), brains: world.agents.brains.clone(), seen: world.seen.clone() }
    }

    fn put(self, env: &mut Env) -> Self {
        let programs = env.deployed.clone();
        env.runs(&self.programs);
        let world = &mut env.world;
        Known {
            programs,
            doors: std::mem::replace(&mut world.doors, self.doors),
            brains: std::mem::replace(&mut world.agents.brains, self.brains),
            seen: std::mem::replace(&mut world.seen, self.seen),
        }
    }
}

/// A batch with its header, before it is proved.
pub struct Assembled {
    /// None where it leaves nothing to be shown.
    known: Option<Known>,
    /// Only when the replay script omits idle orders. Settlement still
    /// names exactly the inputs the seats saw, never the replay receipts.
    original_inputs: Option<Vec<u8>>,
    /// Public positions withdrawn by renewal. Local receipt metadata only.
    withdrawn: BTreeSet<usize>,
    pub place: Place,
    /// The number of the first deposit it takes.
    pub inbox: u64,
    pub header: Header,
    pub batch: Batch,
    pub tape: ProvingTape,
    pub data: Vec<u8>,
    pub availability: Availability,
    /// What shows the claims. All of them at the maker of the batch; a member lacks those that are the maker's alone.
    pub proofs: Vec<Proof>,
    pub deposits: Vec<Deposit>,
    pub exits: Vec<Exit>,
    pub after: DeskState,
    /// What makes `after` again from the state before.
    pub script: Script,
    /// For each public item, as [`Draft::results`].
    pub results: Vec<Result<Value, String>>,
    /// Whether each blind order's transaction ran.
    pub ran: Vec<bool>,
    pub meter: FeeMeter,
    /// How this batch pays the orders of the flow curve, where its public part does not say it yet ([`PublicPart::flow_paid_hex`]).
    pub flow_paid: Option<Vec<u8>>,
    /// Whether the sum of its orders was opened and clears, and they are not paid by that clearing: whoever made it had not what pays all of them. No member signs the header of such a batch.
    pub flow_owed: bool,
    /// Whether the payment in the public part ([`PublicPart::flow_paid_hex`]) was read, and is good. One that nothing reads would still be in the state that is signed.
    pub flow_used: bool,
}

impl Assembled {
    /// What a member asks of a payment that somebody else brings: there is one where the orders were opened to be paid, and none where nothing reads it.
    pub(crate) fn pays_as_opened(&self, public: &PublicPart) -> Result<(), String> {
        if self.flow_owed {
            return Err("a batch whose orders were opened and are not paid as their sum clears".into());
        }
        if public.flow_paid_hex.is_some() && !self.flow_used {
            return Err("a batch with a payment that pays nobody".into());
        }
        Ok(())
    }

    /// Slot, rotation, deposits and ticket selection survive both replay encodings.
    /// Idle orders may be receipts here. Only `signed_inputs` gives the bytes to seal.
    pub(crate) fn settlement_public(&self) -> Result<PublicPart, String> {
        Ok(Idle::read(&self.script.public)?.0)
    }

    pub(crate) fn withdrawn_orders(&self, public: &PublicPart) -> BTreeSet<usize> {
        if !self.withdrawn.is_empty() && self.original_inputs.as_ref().is_some_and(|b| *b == public.inputs()) {
            self.withdrawn.clone()
        } else {
            BTreeSet::new()
        }
    }

    /// A failed clearing can still have consumed the orders' one opening.
    /// Use the original public positions and the replay receipts made at
    /// admission. The compact script alone has placeholders at those positions.
    pub(crate) fn rolled_back_orders(&self, pre: &DeskState, public: &PublicPart) -> BTreeSet<usize> {
        let mut found = BTreeSet::new();
        let Some(inputs) = &self.original_inputs else { return found };
        if self.header.seq != pre.seq || !public.flow_items.iter().any(|i| self.results.get(*i as usize).is_some_and(Result::is_err)) {
            return found;
        }
        let Ok((_, idle)) = Idle::read(&self.script.public) else { return found };
        if idle.rolled_back.is_none() || *inputs != public.inputs() {
            return found;
        }
        // Count uses across the entire batch. Even a rejected second use
        // must not inherit another item's outcome through a shared input.
        let mut seen = BTreeSet::new();
        let mut repeated = BTreeSet::new();
        for nf in public.items.iter().flat_map(|it| spent_nullifiers(&it.action)) {
            if !seen.insert(nf) {
                repeated.insert(nf);
            }
        }
        for &index in &public.flow_items {
            let i = index as usize;
            let Some(row) = idle.orders.get(&i) else { continue };
            let Some(intent) = row.intent else { continue };
            let Some(it) = public.items.get(i) else { continue };
            let pair = intent.nullifiers;
            // run retains a pair in opened_notes only while both inputs are
            // unspent. Reject any overlap with a previously opened order.
            if row.at.is_some() && row.opened && row.named == Some(intent.note)
                && intent_of(&it.action) == Some(intent.note) && spends(&it.action) == Some(pair)
                && self.results.get(i).is_some_and(Result::is_err)
                && self.after.opened_notes.contains(&pair)
                && !pair.iter().any(|n| repeated.contains(n))
                && !pre.opened_notes.iter().flatten().any(|n| pair.contains(n))
            {
                found.insert(i);
            }
        }
        found
    }

    fn signed_inputs(&self) -> Result<std::borrow::Cow<'_, [u8]>, String> {
        match &self.original_inputs {
            Some(b) => Ok(std::borrow::Cow::Borrowed(b)),
            None => Ok(std::borrow::Cow::Owned(PublicPart::from_bytes(&self.script.public)?.inputs())),
        }
    }

    /// Whether this batch, made with its proposer's proofs of `public`, can be proved: the ledger's program takes all of it, and each claim that it leaves is shown, by a proof that
    /// the others can read. Nobody signs the header of one that cannot, so it is asked before a batch is proposed, and before it is promised.
    pub fn provable(&self, env: &mut Env, public: &PublicPart) -> Result<(), String> {
        self.tape.run().map_err(|e| format!("the ledger refuses it: {e:?}"))?;
        self.as_made(env, public, |env| all_shown(env, self.batch.claims(), &self.proofs))
    }

    /// Whether a member, which makes none of the maker's own proofs, makes this batch of `public` again, and whoever follows makes the state after it from its script. Compares what is signed
    /// ([`After`]) plus every side-state field via [`DeskState::same_side_state`] on every batch (without serializing the ledger on non-checkpoint batches), and compares serialized
    /// [`DeskState::to_bytes`] directly on every `every`th checkpoint batch without building redundant `Parts::of` Merkle trees.
    pub fn replays(&self, env: &mut Env, pre: &DeskState, public: &PublicPart, blind: &[Unsealed], every: NonZeroU64) -> Result<(), String> {
        let read = PublicPart::from_bytes(&public.to_bytes())?;
        let had = std::mem::replace(env.checks.get_mut(), Checks::Noted(vec![]));
        let made = env.with_tables(&read, |env| run(env, pre, &read, blind, false, None, &Idle::default()));
        let Checks::Noted(checks) = std::mem::replace(env.checks.get_mut(), had) else { unreachable!("they are noted") };
        let made = made.map_err(|e| format!("member replay failed: {e}"))?;
        if made.flow_owed != self.flow_owed {
            return Err("member replay disagreed on flow clearing".into());
        }
        if made.data != self.data {
            return Err("member replay made different published data".into());
        }
        let header = made.header(pre, self.header.zoda)?;
        if header != self.header {
            return Err("member replay made a different header".into());
        }
        if checks != self.script.checks {
            return Err("member replay recorded different proof checks".into());
        }
        let (public_bytes, _) = made.idle.script(&read, made.flow.as_ref())?;
        let script = Script { public: public_bytes, opened: blind.to_vec(), checks, epoch_openings: made.epoch_openings };
        let next = after(env, pre, &read, made.state, &header, &script, made.flow.as_ref(), &made.idle);
        let signed = After::of(&self.after, NonZeroU64::MAX).0;
        let whole = self.after.seq.is_multiple_of(every.get()).then(|| self.after.to_bytes());
        self.after.same_side_state(&next, env).map_err(|f| format!("member replay made a different state ({f})"))?;
        if let Some(expected) = &whole && next.to_bytes() != *expected {
            return Err("member replay made different checkpoint state bytes".into());
        }
        let told = Script::from_bytes(&self.script.to_bytes()).ok_or("batch script does not round-trip")?;
        let replayed = again(env, pre, &told, &self.header).map_err(|e| format!("script replay failed: {e}"))?;
        if After::of(&replayed, NonZeroU64::MAX).0 != signed || replayed.ledger.commitment() != self.header.post_state {
            return Err("script replay made a different state".into());
        }
        self.after.same_side_state(&replayed, env).map_err(|f| format!("script replay made a different state ({f})"))?;
        if let Some(expected) = &whole && replayed.to_bytes() != *expected {
            return Err("script replay made different checkpoint state bytes".into());
        }
        Ok(())
    }

    /// Do `f`, which checks what this batch of `public` leaves to be shown, with what the node knew when the batch was made, whatever it made since.
    pub(crate) fn as_made<R>(&self, env: &mut Env, public: &PublicPart, f: impl FnOnce(&mut Env) -> R) -> R {
        let Some(known) = &self.known else { return env.with_tables(public, f) };
        let now = known.clone().put(env);
        let r = env.with_tables(public, f);
        now.put(env);
        r
    }

    /// The chain of the unified log up to this batch: L1's entries that it takes, and then its inputs as the seats seal them ([`batch_seal`]).
    pub fn inputs_chain(&self) -> Result<UnifiedInputsChain, String> {
        let mut chain = UnifiedInputsChain::from_cursor(self.place.inbox_chain, self.inbox);
        for d in &self.deposits {
            let what = crate::anchor::words4_to_bytes32(&d.what);
            match d.kind {
                KIND_SEAL => chain.append_seal(d.amount, d.to[..32].try_into().expect("32 bytes"), &d.back, &what),
                VALUE => chain.append_deposit(d.amount, &d.to),
                _ => chain.append_post(d.amount, &d.to, d.kind, &what),
            };
        }
        // Neither root is of the vault.
        let seal = batch_seal(&[0; 32], self.header.seq, &self.signed_inputs()?)?;
        chain.append_anchor(&seal.inputs_root, &seal.zoda_da_root);
        Ok(chain)
    }

    /// Have `committee` check its certificate on this batch's own inputs: what a statement that names the
    /// committee, or hands over to the next one, is made from.
    pub fn certified(&self, committee: &crate::l1::clean::QAxCommittee, wire: &crate::anchor::SealWire) -> Result<crate::l1::clean::Certified, String> {
        let inputs = self.signed_inputs()?;
        committee.certify(wire, &self.header.instance, self.header.seq, &inputs)
    }

    /// The public statement of a proof vault. The client reads the actual
    /// SSQINBOX prefix, independent of the ledger's internal deposit chain.
    ///
    /// A batch whose inputs name a successor committee has a statement only with the certificate of the
    /// committee that hands over, checked on these inputs: the vault then installs both successors.
    pub fn root_public_frame<R: crate::l1::L1Rpc>(
        &self,
        l1: &crate::l1::VaultClient<R>,
        certified: Option<&crate::l1::clean::Certified>,
    ) -> Result<crate::l1::clean::Frame, String> {
        self.frame_of(l1, Some(certified))
    }

    /// The settlement of this batch that the members of a committee sign whose word the proof carries ([`crate::quorum_seat`]), with the successors that the batch's inputs name.
    pub fn settlement_to_sign<R: crate::l1::L1Rpc>(&self, l1: &crate::l1::VaultClient<R>) -> Result<crate::l1::clean::Frame, String> {
        self.frame_of(l1, None)
    }

    /// `by`: the certificate that is shown for the committee, if any; `None` where the members are to sign what comes back.
    fn frame_of<R: crate::l1::L1Rpc>(&self, l1: &crate::l1::VaultClient<R>, by: Option<Option<&crate::l1::clean::Certified>>) -> Result<crate::l1::clean::Frame, String> {
        use crate::l1::clean::leaves;
        let h = &self.header;
        if h.instance != l1.vault_address {
            return Err("batch belongs to another vault".into());
        }
        let public = self.settlement_public()?;
        let post = *h.post_state.first_chunk::<32>().expect("state");
        let head = l1.head()?;
        match by {
            None => {}
            Some(None) if public.rotation.is_some() => return Err("a batch that hands over needs the certificate of its committee".into()),
            Some(None) => {}
            Some(Some(c)) => {
                if *c.seal() != batch_seal(&h.instance, h.seq, &self.signed_inputs()?)? || c.rotation() != public.rotation {
                    return Err("the certificate is of other inputs".into());
                }
                // The ledger's epoch and the vault's go together, or a late batch would hand over twice.
                if h.epoch != head.epoch {
                    return Err("batch does not belong to the current vault epoch".into());
                }
            }
        }
        if self.inbox != head.consumed || self.inbox.checked_add(self.deposits.len() as u64) != Some(h.inbox) {
            return Err("batch does not consume the next inbox prefix".into());
        }
        for (seq, deposit) in (self.inbox..).zip(&self.deposits) {
            if l1.inbox_record(seq)?.wire_in(head.allow_forced_public_tx).to_entry()?.of != *deposit {
                return Err(format!("entry {seq} differs from the posted inbox record"));
            }
        }
        let exits = leaves(&self.exits)?;
        let f = match by {
            Some(certified) => l1.frame_at(&head, post, &exits, h.inbox, certified)?,
            None => l1.frame_to_sign(&head, post, &exits, h.inbox, public.rotation)?,
        };
        if f.statement.pre_root != h.prev_state[..32] || f.statement.exits_sol_total != h.exits_total || f.batch != h.seq {
            return Err("batch does not follow the settled state".into());
        }
        Ok(f)
    }

    /// Build the locked 5-digest [`RootPublicFrame`] `(pre_root, post_root, inputs_chain, exits_root, roster_or_qax_root)`
    /// verified by the Direct Lean sBPF Binary Decider (`TAKE_DECIDER = 100`) and `SETTLE (34)`.
    pub fn legacy_root_public_frame(&self, roster_or_qax_root: &[u8; 32]) -> Result<RootPublicFrame, String> {
        let [pre_root, post_root] = [&self.header.prev_state, &self.header.post_state].map(|s| *s.first_chunk::<32>().expect("32 bytes"));
        let chain = self.inputs_chain()?;
        Ok(chain.into_root_public_frame(&pre_root, &post_root, &self.header.exits_root, self.header.exits_total, self.exits.len() as u64, roster_or_qax_root))
    }
}

/// Make the batch after `pre`. With `prove`, the proposer's proofs of its own legs are made too; the header is the same without. While proofs wait for their checks it is the batch that comes of it if they are
/// good, and nobody may sign or keep anything of it ([`checked::pending`]).
pub fn assemble(env: &mut Env, pre: &DeskState, public: &PublicPart, blind: &[Unsealed], prove: bool) -> Result<Assembled, String> {
    assemble_coded(env, pre, public, blind, prove).map(|(made, _)| made)
}

/// Keep the encoder's trees available to a seat until it has checked the batch and persisted its assigned rows.
pub(crate) fn assemble_coded(env: &mut Env, pre: &DeskState, public: &PublicPart, blind: &[Unsealed], prove: bool)
    -> Result<(Assembled, dsig_binfield::zoda::ZodaProverState), String> {
    *env.checks.get_mut() = Checks::Noted(vec![]);
    let made = env.with_tables(public, |env| run(env, pre, public, blind, prove, None, &Idle::default()));
    let Checks::Noted(checks) = std::mem::take(env.checks.get_mut()) else { unreachable!("they are noted") };
    let made = made?;
    let (zoda, coded) = publish(&made.data).map_err(why)?;
    let header = made.header(pre, zoda)?;
    let availability = Availability::open(&header, &made.data, &coded).map_err(why)?;
    let (public_bytes, original_inputs) = made.idle.script(public, made.flow.as_ref())?;
    let Run { idle, withdrawn, place, batch, tape, data, proofs, deposits, exits, state, results, ran, meter, flow_paid, flow_owed, flow_used, flow, epoch_openings } = made;
    let script = Script { public: public_bytes, opened: blind.to_vec(), checks, epoch_openings };
    let after = after(env, pre, public, state, &header, &script, flow.as_ref(), &idle);
    let known = (!batch.claims().is_empty()).then(|| Known::of(env));
    Ok((Assembled { known, original_inputs, withdrawn, place, inbox: pre.ledger.inbox, header, batch, tape, data, availability, proofs, deposits, exits, after, script, results, ran, meter, flow_paid, flow_owed, flow_used }, coded))
}

/// The state after the batch with the certified header `h`, by its script: what [`assemble`] made, with none of its checks. Who has it from somebody else compares its [`DeskState::made`] with the one
/// that the committee signed.
pub fn again(env: &mut Env, pre: &DeskState, script: &Script, h: &Header) -> Result<DeskState, String> {
    again_metered(env, pre, script, h).map(|(state, _, _)| state)
}

/// Keep the meter of the same replay that checks the certified header.
/// Only paid legs enter it. The order list alone cannot identify them.
pub(crate) fn again_metered(env: &mut Env, pre: &DeskState, script: &Script, h: &Header) -> Result<(DeskState, FeeMeter, u64), String> {
    let (public, idle) = Idle::read(&script.public)?;
    *env.checks.get_mut() = Checks::Told(script.checks.iter().copied().collect());
    let made = env.with_tables(&public, |env| run(env, pre, &public, &script.opened, false, Some(&script.epoch_openings), &idle));
    let told = std::mem::take(env.checks.get_mut());
    let made = made?;
    if !matches!(told, Checks::Told(l) if l.is_empty()) || made.header(pre, h.zoda)? != *h {
        return Err("a script that does not make the batch".into());
    }
    let inside = made.proofs.iter().filter(|p| matches!(p, Proof::Child(_))).count() as u64;
    Ok((after(env, pre, &public, made.state, h, script, made.flow.as_ref(), &idle), made.meter, inside))
}

/// The state that a batch leaves, when its header is known.
fn after(env: &Env, pre: &DeskState, public: &PublicPart, mut state: DeskState, h: &Header, script: &Script, flow: Option<&Digest>, idle: &Idle) -> DeskState {
    (state.seq, state.inbox_chain, state.tip, state.trail) = (pre.seq + 1, h.inbox_chain, h.tip, h.leaves(&HostKeccak256));
    state.seats.give(env, pre.seq, &public.seats);
    state.seats.take(env, pre.seq, &public.keys);
    state.seats.take_steps(env, pre.seq, &public.step_keys);
    let l1_slot = env.l1_slot(h.tip.slot);
    // The run has read the same entries of the same public part, so this reads.
    let taken = env.sealed_of(public, l1_slot).unwrap_or_default();
    let took = pre.ledger.inbox..state.ledger.inbox;
    state.sealed.extend(taken.into_iter().filter(|(n, _)| took.contains(n)).filter_map(|(n, p)| Some((n, p?))));
    state.sealed.retain(|_, p| l1_slot <= p.until(env.lease()));
    let shut = state.sealed.values().map(|p| p.at.0).collect();
    state.seats.take_windows(env, pre.seq, h.tip.slot, &public.window_roots, &shut);
    state.seats.take_slabs(env, pre.seq, &public.slabs, public.tickets_given, public.tickets_without.map(|w| (w, &public.silent_words[..])), &public.open_tickets);
    state.seats.take_window(public.slot_window.as_ref());
    if let Some(desc) = &public.epoch_key_descriptor
        && desc.vault() == env.instance
        && desc.key_hash().is_ok()
    {
        state.epoch_keys.insert(desc.epoch(), desc.clone());
        while state.epoch_keys.len() > crate::l1::clean::MAX_PERSISTED_EPOCH_KEYS {
            state.epoch_keys.pop_first();
        }
    }
    for rec in &public.consumed_inbox {
        if rec.payload.len() <= dsig_solana_wire::bridge_vault::MAX_INBOX_V3_PAYLOAD {
            state.consumed_inbox.insert(rec.seq, rec.clone());
            while state.consumed_inbox.len() > crate::l1::clean::MAX_PERSISTED_CONSUMED_INBOX {
                state.consumed_inbox.pop_first();
            }
        }
    }
    state.made = if idle.orders.is_empty() {
        script.follows_public(&pre.made, h, flow, Some(public.with_items(&public.items)))
    } else {
        script.follows_public(&pre.made, h, flow, Some(idle.replay(public)))
    };
    state
}

/// Replay data for orders which made no transfer. These receipts are
/// created only after normal execution. Only `again` reads them, under the
/// script commitment in the signed After. The live path never consumes one.
#[derive(Default, Serialize, Deserialize)]
struct Idle {
    orders: BTreeMap<usize, IdleOrder>,
    rolled_back: Option<usize>,
    /// What the sum of the orders opened to ([`Run::flow`]), where they met no price and the shares that opened it are left out.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    opened_hex: Option<String>,
}

#[derive(Serialize, Deserialize)]
struct IdleOrder {
    at: Option<usize>,
    charge: usize,
    checks: usize,
    named: Option<Hash>,
    intent: Option<Intent>,
    opened: bool,
}

fn noted(env: &Env) -> usize {
    match &*env.checks.borrow() {
        Checks::Noted(v) => v.len(),
        _ => 0,
    }
}

fn consume(env: &Env, count: usize) -> Result<(), String> {
    let mut checks = env.checks.borrow_mut();
    let Checks::Told(v) = &mut *checks else { return Err("order receipt outside replay".into()) };
    if count > v.len() {
        return Err("missing order checks".into());
    }
    v.drain(..count);
    Ok(())
}

impl IdleOrder {
    fn apply(&self, d: &mut Draft, env: &Env) -> Result<Result<(), String>, String> {
        consume(env, self.checks)?;
        d.named.extend(self.named);
        let Some(at) = self.at else { return Ok(Err("order refused".into())) };
        if at != d.results.len() || self.charge > MOST_ITEMS - d.bytes {
            return Err("inconsistent order receipt".into());
        }
        d.bytes += self.charge;
        let step = if let Some(intent) = self.intent {
            if let Some(earlier) = d.swaps.spending(&intent.nullifiers) {
                d.drop_swap(earlier, "a later intent of the same note took its place");
            }
            if self.opened {
                d.opened_unpaid.insert(at);
            }
            Step::FlowSwap(FlowSwap { item: Some(at), intent, fill: None })
        } else {
            Step::Lost("an intent no longer good".into())
        };
        d.take_in(step);
        Ok(Ok(()))
    }
}

/// The receipts of a script's public part, up to where the actions begin, and the actions ([`Idle::script`]). A script without receipts has the actions alone.
pub(crate) fn script_parts(bytes: &[u8]) -> (&[u8], &[u8]) {
    let actions = || {
        let mut r = BinReader::new(bytes.strip_prefix(b"SSQIDLE1")?);
        r.fixed::<32>()?;
        r.slice(MOST_ITEMS)?;
        r.slice(64 << 20)
    };
    // They are the last field, so what is before them is the rest.
    actions().map_or((&[], bytes), |a| (&bytes[..bytes.len() - a.len() - 4], a))
}

/// The optional epoch-opening suffix of a script is bounded by the
/// deposit count in either encoding.
pub(crate) fn script_deposits(bytes: &[u8]) -> Option<usize> {
    Some(Idle::read(bytes).ok()?.0.deposits.len())
}

impl Idle {
    /// The same action projection is committed at assembly and replay. During
    /// replay the positions occupied by receipts hold placeholder actions.
    fn replay<'a>(&self, public: &'a PublicPart) -> PublicView<'a, Vec<&'a PublicItem>> {
        let kept: Vec<_> = public.items.iter().enumerate().filter_map(|(i, item)| (!self.orders.contains_key(&i)).then_some(item)).collect();
        let mut view = public.with_items(kept);
        if public.flow_items.iter().any(|i| self.orders.contains_key(&(*i as usize))) {
            view.flow_items = &[];
            view.flow_shares_hex = &[];
            view.flow_clearing_hex = None;
            view.flow_paid_hex = None;
        }
        view
    }

    fn script(&self, public: &PublicPart, flow: Option<&Digest>) -> Result<(Vec<u8>, Option<Vec<u8>>), String> {
        if self.orders.is_empty() {
            return Ok((public.to_bytes(), None));
        }
        let replay = self.replay(public);
        let opened_hex = if replay.flow_items.is_empty() && !public.flow_items.is_empty() { flow.map(hex::encode) } else { None };
        let inputs = public.inputs();
        let mut w = BinWriter::new();
        w.raw(b"SSQIDLE1");
        w.fixed(blake3::hash(&inputs).as_bytes());
        let mut receipts = serde_json::to_value(self).map_err(why)?;
        if let Some(opened) = opened_hex {
            receipts["opened_hex"] = opened.into();
        }
        w.bytes(&serde_json::to_vec(&receipts).map_err(why)?);
        w.bytes(&replay.to_bytes());
        Ok((w.finish(), Some(inputs)))
    }

    fn read(bytes: &[u8]) -> Result<(PublicPart, Self), String> {
        let Some(bytes) = bytes.strip_prefix(b"SSQIDLE1") else {
            return Ok((PublicPart::from_bytes(bytes)?, Self::default()));
        };
        let mut r = BinReader::new(bytes);
        r.fixed::<32>().ok_or("no input commitment")?;
        let idle: Self = serde_json::from_slice(r.slice(MOST_ITEMS).ok_or("no order receipts")?).map_err(why)?;
        let mut p = PublicPart::from_bytes(r.slice(64 << 20).ok_or("no script actions")?)?;
        if !r.is_empty() || idle.orders.is_empty() {
            return Err("malformed order receipts".into());
        }
        // Restore the positions of later actions and ticket results.
        // The placeholder cannot pass admission or supply a payment.
        let count = p.items.len() + idle.orders.len();
        let mut items = std::mem::take(&mut p.items).into_iter();
        for i in 0..count {
            let item = match idle.orders.get(&i) {
                None => items.next().ok_or("order receipt out of range")?,
                Some(_) => MempoolAction::FlowCurveOrder {
                    venue_id_hex: String::new(), until: 0, spend_wire_hex: String::new(),
                    flow_ciphertext_wire_hex: String::new(), flow_admit_hex: None,
                    payout: ShieldedRecordWire { commitment_hex: String::new(), leaf_index: 0, ciphertext_hex: String::new(), body_hex: String::new(), sealed_hex: None },
                    change: None, keeper_cap_hex: None, crowd: FlowOrderCrowd::Private,
                }.into(),
            };
            p.items.push(item);
        }
        Ok((p, idle))
    }
}

/// A batch that ran, before its data is published.
struct Run {
    idle: Idle,
    withdrawn: BTreeSet<usize>,
    epoch_openings: Vec<Option<Vec<u8>>>,
    place: Place,
    batch: Batch,
    tape: ProvingTape,
    data: Vec<u8>,
    proofs: Vec<Proof>,
    deposits: Vec<Deposit>,
    exits: Vec<Exit>,
    state: DeskState,
    results: Vec<Result<Value, String>>,
    ran: Vec<bool>,
    meter: FeeMeter,
    flow_paid: Option<Vec<u8>>,
    flow_owed: bool,
    flow_used: bool,
    /// The digest of the orders that were summed and of what their sum opened to, where it was opened.
    flow: Option<Digest>,
}

impl Run {
    fn header(&self, pre: &DeskState, zoda: [u8; 144]) -> Result<Header, String> {
        header_of(&self.place, pre.ledger.inbox, &pre.ledger.commitment(), &wide(&self.tape.post), &self.tape.deposits, &self.exits, zoda).map_err(why)
    }
}

fn run(env: &mut Env, pre: &DeskState, public: &PublicPart, blind: &[Unsealed], prove: bool, replay: Option<&[Option<Vec<u8>>]>, receipts: &Idle) -> Result<Run, String> {
    public.check_rotation(env, pre.seq)?;
    if env.seated.is_some() && public.rotation != pre.seats.rotation(env, pre.seq)? {
        return Err("a batch that hands the vault to somebody else than its members' next keys, or does not hand it over when its epoch ends".into());
    }
    if replay.is_none() {
        env.check_custody_openings(pre.seq, public)?;
    }
    // A node that cannot check a payment says so. If it left the payment out, it would make another batch than the others. What is sealed is asked the same when it is opened.
    public.items.iter().try_for_each(|i| env.judges(&i.action, &pre.admitted))?;
    // Deterministic total `TurnSys` batch execution order:
    // (1) L1 inbox entries in the order they were posted.
    let next = public.entries().ok().filter(|_| public.inbox == pre.ledger.inbox).unwrap_or_default();
    // And before them all what is opened of those that earlier batches took in.
    if env.custody.is_none() {
        env.knows_windows(&pre.seats, pre.seq);
        env.sealed_of(public, 0)?;
    }
    let opened = env.opened_by(&pre.sealed, &public.windows)?;
    // A batch that opens something is made as it is or not at all: whoever makes it again from its script does not know why what was refused was.
    let mut d = match Draft::begin(env, pre, &next, &opened) {
        Err(_) if public.windows.is_empty() => Draft::begin(env, pre, &[], &opened)?,
        d => d?,
    };
    d.prove_shared = prove;

    // (2) Public actions, preserving exact 1-to-1 `results` indices without carrier lag
    let mut results: Vec<Result<Value, String>> = Vec::with_capacity(public.items.len());
    let mut placed = Vec::with_capacity(public.items.len());
    // Only the first envelope under a ticket can open. Do not charge a
    // second one after a refused first one, or charge for an absent opening.
    let mut opening: BTreeSet<_> = public.open_tickets.iter().take(public.opened_ggm_hex.len()).copied().collect();
    let mut idle = Idle::default();
    for (index, item) in public.items.iter().enumerate() {
        let r = if envelope_of(&item.action).is_some_and(|e| !opening.remove(&tickets::number(tickets::ticket_of(&e)))) {
            Err("duplicate or unopened ticket".into())
        } else if let Some(receipt) = receipts.orders.get(&index) {
            receipt.apply(&mut d, env)?
        } else if replay.is_none() && matches!(item.action, MempoolAction::FlowCurveOrder { .. }) {
            let (at, bytes, checks) = (d.results.len(), d.bytes, noted(env));
            let r = d.apply_item(env, Cow::Borrowed(item));
            let intent = d.last_flow.filter(|entry| entry.0 == at).map(|entry| entry.1);
            idle.orders.insert(index, IdleOrder {
                at: r.is_ok().then_some(at), charge: d.bytes - bytes, checks: noted(env) - checks,
                named: intent_of(&item.action).filter(|n| d.named.contains(n)), intent, opened: false,
            });
            r
        } else {
            d.apply_item(env, Cow::Borrowed(item))
        };
        placed.push(r.is_ok());
        results.push(r.map(|()| Value::Null));
    }
    let placed_public_count = d.results.len();

    // (3) Only the consumed prefix can contribute an epoch plaintext.
    // A missing quorum is pending. A malformed envelope has a definite void.
    let mut epoch_openings = Vec::new();
    for (index, entry) in (public.inbox..).zip(next.iter().take(d.deposits())).filter(|(_, e)| e.of.kind == KIND_SEAL) {
        let hash = entry.epoch_digest().ok_or("uncommitted inbox payload")?;
        let outcome = if let Some(recorded) = replay {
            let there = recorded.get(epoch_openings.len()).ok_or("missing epoch opening in script")?.clone();
            if is_forced(&entry.brings) && there.is_some() {
                return Err("an opening of an entry that is not sealed".into());
            }
            there
        // Those that the state keeps shut are no business of this batch's script: a later batch brings what opens them.
        } else if is_forced(&entry.brings) || env.custody.is_none() {
            None
        } else {
            env.epoch_openings.get(&(index, hash)).ok_or("waiting for a finalized inbox opening")?.clone()
        };
        if let Some(raw) = &outcome {
            let _ = d.run_opened_ggm_bytes(env, raw, None);
        }
        epoch_openings.push(outcome);
    }
    if replay.is_some_and(|r| r.len() != epoch_openings.len()) {
        return Err("extra epoch opening in script".into());
    }
    // Off-chain single-use GGM envelopes and blind orders are also
    // executed BEFORE Phase (4) venue clearing so sealed `CombinatorialIntent`s, `FlowCurveOrder`s,
    // `Market` orders, and `FissionOrder`s enter this batch's clearing!
    let mut receipt_at = if public.open_tickets.is_empty() || public.opened_ggm_hex.is_empty() {
        BTreeMap::new()
    } else {
        ticket_results(&public.items, &placed)
    };
    for (j, holds) in public.open_tickets.iter().zip(&public.opened_ggm_hex) {
        // A refused fee must also refuse the payload. Consume the receipt
        // once, even on local replay of a malformed public part.
        let Some(Some(i)) = receipt_at.remove(j) else { continue };
        let r = match holds.trimmed()? {
            b if b.is_empty() => Err("the envelope holds nothing".to_string()),
            b => d.run_opened_ggm_bytes(env, b, None),
        };
        // Whoever sent it is told, where it came with the batch's items.
        if let Some(told) = d.results.get_mut(i) {
            *told = r.map(|()| json!({ "opened": true, "ticket_j": tickets::place(*j).1 }));
        }
    }
    let prices = public.prices();
    let paid: Vec<bool> = blind.iter().map(|b| d.pay_blind(env, &prices, &b.order, b.void).is_ok()).collect();
    let mut meter = FeeMeter { opening_fees: d.opening_fees, ..Default::default() };
    for (item, ok) in public.items.iter().zip(&placed) {
        if *ok {
            meter.add(&prices, crate::inclusion::usage(&item.action, item_size(item)? as u64))?;
        }
    }
    meter.blind(&prices, env.key_set, blind, &paid)?;
    let ran: Vec<bool> = blind
        .iter()
        .zip(paid)
        .map(|(b, paid)| paid && b.holds.as_ref().is_some_and(|p| d.run_blind(env, b.order.bits, p).is_ok()))
        .collect();

    if let Some(e) = d.unjudged.take() {
        return Err(e);
    }

    // (4) FlowCurve homomorphic `AggregateExcessDemand` reconstruction + venue clearing (`DarkLadder` / `ScoringDealer` / AMM)
    let rollback = (!d.swaps.is_empty()).then(|| (d.w.clone(), d.results.clone()));
    // The trades are the last that comes into the batch, and nothing looks at its room after them: they have to fit as every action does, for a batch that no proof takes never settles.
    let before_net = noted(env);
    let offered: Vec<(usize, [Hash; 2])> = d.swaps.iter().filter_map(|s| Some((s.item?, s.intent.nullifiers))).collect();
    let netted = if let Some(n) = receipts.rolled_back {
        consume(env, n)
    } else {
        d.net(env, public, prove).and_then(|()| if rollback.is_some() { env.unnoted(|env| d.w.fits(env)) } else { Ok(()) })
    };
    if receipts.rolled_back.is_some() {
        netted?;
    } else if let Err(e) = netted {
        idle.rolled_back = Some(noted(env) - before_net);
        // Their sum was opened all the same.
        let unpaid = std::mem::take(&mut d.paid_flow);
        d.opened_unpaid.extend(unpaid);
        let Some((w, results)) = rollback else { return Err(e) };
        (d.w, d.results) = (w, results);
        for idx in d.swaps.iter().filter_map(|s| s.item) {
            if let Some(slot) = d.results.get_mut(idx) {
                *slot = Err(format!("the pool did not trade: {e}"));
            }
        }
    }
    let mut all = std::mem::take(&mut d.w.state.opened_notes);
    all.extend(offered.into_iter().filter(|x| d.opened_unpaid.contains(&x.0)).map(|x| x.1));
    all.retain(|x| x.iter().all(|n| !d.w.is_spent(n)));
    d.w.state.opened_notes = all;
    idle.orders.retain(|_, r| {
        r.opened = r.at.is_some_and(|i| d.opened_unpaid.contains(&i));
        !r.at.is_some_and(|i| d.paid_flow.contains(&i))
    });
    d.trade_proved(env, prove);
    d.trade_ladders(env, prove);
    if prove { d.w.show_doors(env)?; }
    for (at, act) in std::mem::take(&mut d.dealers) {
        let result = d.w.try_append(|w| {
            let told = w.issue_claim(env, &act, prove)?;
            w.fits(env)?;
            Ok(told)
        });
        if let Some(slot) = at.and_then(|i| d.results.get_mut(i)) { *slot = result; }
    }
    // Resolve a published observation in the first batch with room for
    // both proofs. A full batch leaves it pending until the next slot.
    if env.proved && env.venues {
        if let Some((e, m)) = env.markets.as_ref().zip(d.w.state.markets.as_ref()) {
            for issuer in markets::bearer::pending(e, m, d.w.slot()) {
                let number = d.w.slot();
                let action = MarketAct::ResolveFeed { issuer, number };
                if d.w.isolated(|w| {
                    w.feed_action(env, &action, false)?;
                    w.run_check()
                }).is_err() { continue; }
                let mut fits = false;
                let _ = d.w.try_append(|w| {
                    w.feed_action(env, &action, false)?;
                    fits = w.fits(env).is_ok();
                    Err::<(), String>("preview".into())
                });
                if fits {
                    d.w.try_append(|w| w.feed_action(env, &action, prove))?;
                }
            }
        }
    }
    let told = std::mem::take(&mut d.results);
    results
        .iter_mut()
        .zip(&placed)
        .filter(|(_, p)| **p)
        .zip(told.into_iter().take(placed_public_count))
        .for_each(|((r, _), t)| *r = t);

    // A refused item has no draft position. Translate back through the
    // admission receipts before returning any original public positions.
    let mut withdrawn = BTreeSet::new();
    if !d.renewed.is_empty() {
        for (&i, row) in &idle.orders {
            let (Some(at), Some(intent)) = (row.at, row.intent) else { continue };
            if d.renewed.contains(&at) && !row.opened && !public.flow_items.contains(&(i as u32))
                && results[i].is_err() && row.named == Some(intent.note)
                && intent_of(&public.items[i].action) == Some(intent.note)
                && spends(&public.items[i].action) == Some(intent.nullifiers)
                && intent.nullifiers.iter().any(|nf| d.w.is_spent(nf))
                && !pre.opened_notes.iter().flatten().any(|nf| intent.nullifiers.contains(nf))
            {
                withdrawn.insert(i);
            }
        }
    }
    let (deposits, flow_paid, flow_owed, flow_used) = (d.deposits, d.flow_paid, d.flow_owed, d.flow_used);
    if prove {
        for pending in std::mem::take(&mut d.w.finality) {
            pending.prove(env, &mut d.w)?;
        }
        for pending in std::mem::take(&mut d.w.kernel_bounty) {
            pending.prove(env, &mut d.w)?;
        }
    }
    let Work { history, mut batch, mut proofs, mut state, gone, book, mut recursive, first_programs, .. } = d.w;
    book.seal(
        &mut state.names,
        &state.studio,
        &mut batch,
        &mut proofs,
        &mut recursive,
        &env.bound_names,
        pre.seq,
        prove,
        env.seed(b"bound-names", &[&pre.seq.to_le_bytes()]),
    )?;
    let mut tape = batch.proving_tape();
    // The run is given them with the rest of its advice, and nothing in the tape points to them.
    let accounts = accounts_beside(&tape, &state.svm, &gone)?;
    if first_programs > 1 {
        return Err("at most one credential action proof per batch".into());
    }
    // The recovery readers locate names and account images from the end.
    // Keep those trailers last. Recursive jobs use the ordinary step tape.
    // Include claims introduced outside an individual action trial before the seats see a header.
    env.custody_claims(&tape.claims, &proofs.iter().map(Option::as_ref).collect::<Vec<_>>())?;
    let proofs = finish_proofs(prove, env.venues, recursive, &mut tape, proofs)?;
    history.finish(&mut state);
    tape.far.extend(crate::da::recovery::beside(pre, &state)?);
    let after_advice = tape.far.len();
    tape.far.extend(book.published());
    tape.far.extend(accounts);
    let mut data = tape.published();
    // The seal and any edits are proved as before. No tape
    // pointer refers to the publication trailers. A setup can exceed
    // the entire arena, so send those trailers in the prover job's
    // beside_hex, in their original order. Keep the complete data for
    // ZODA, header certification, member replay and recovery.
    if book.configures() {
        tape.far.truncate(after_advice);
    }
    // A program's file goes to whoever reads the batch and not to whoever proves it: the proof has its name, and a room for a proof has no place for a file.
    data.extend(programs_beside(&tape, &state.programs)?);
    let exits: Vec<Exit> = tape.exits.iter().map(Exit::of).collect();
    let place = pre.place(env, public.slot).ok_or("a batch in a slot that is over")?;
    state.ledger = batch.ledger().clone();
    let flow = env.world.flow.as_ref().map(|o| o.canonical_digest());
    Ok(Run { idle, withdrawn, place, batch, tape, data, proofs, deposits, exits, state, results, ran, meter, flow_paid, flow_owed, flow_used, flow, epoch_openings })
}

/// Enforce claim-to-proof slot alignment, refuse missing producer proofs or
/// orphan `ProvedPool` legs, and attach Mosaic venue witnesses when needed.
fn finish_proofs(prove: bool, venues: bool, recursive: bool, tape: &mut ProvingTape, proofs: Vec<Option<Proof>>) -> Result<Vec<Proof>, String> {
    if prove {
        let proofs: Vec<Proof> = proofs
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .ok_or_else(|| "missing proof for a claim".to_string())?;
        if proofs.len() != tape.claims.len() {
            return Err(format!("{} proofs for {} claims", proofs.len(), tape.claims.len()));
        }
        if proofs.iter().filter(|p| match p { Proof::Proven(c) => c.requires_first(), Proof::Door(w) => w.requires_first(), _ => false }).count() > 1 {
            return Err("at most one credential action proof per batch".into());
        }
        // `Proof::ProvedPool` is the only `is_taken_in` variant that becomes `None` on
        // `prove == false` without setting `Work::recursive`; `core::inside` requires a
        // `Proof::Ordered` leg beside it, and `Proof::Ordered` stays `Some` on members so
        // both paths agree on `mosaic::attach`.
        if proofs.iter().any(|p| matches!(p, Proof::ProvedPool(_)))
            && !proofs.iter().any(|p| matches!(p, Proof::Ordered(_)))
        {
            return Err("a pool's leg without its orders".into());
        }
        if recursive && !proofs.iter().any(crate::core::is_taken_in) {
            return Err("a recursive batch without a taken-in proof".into());
        }
        if venues && !recursive && !proofs.iter().any(crate::core::is_taken_in) {
            let shown: Vec<_> = proofs.iter().map(Some).collect();
            mosaic::attach(tape, &shown)?;
        }
        Ok(proofs)
    } else {
        if proofs.len() != tape.claims.len() {
            return Err(format!("{} proof slots for {} claims", proofs.len(), tape.claims.len()));
        }
        let shown: Vec<_> = proofs.iter().map(Option::as_ref).collect();
        if venues && !recursive && !shown.iter().flatten().any(|p| crate::core::is_taken_in(p)) {
            mosaic::attach(tape, &shown)?;
        }
        Ok(proofs.into_iter().flatten().collect())
    }
}

/// The deposits and exits of a batch, read from its published data: what whoever settles it for its operator tells L1. The caller
/// compares them with the header.
pub fn flows_of(data: &[u8]) -> Option<(Vec<Crossing>, Vec<Exit>)> {
    told_of(data).map(|t| (t.deposits, t.exits))
}

/// What a batch's tape says of the world outside its ledger.
struct Told {
    deposits: Vec<Crossing>,
    exits: Vec<Exit>,
    /// The accounts whose data came or changed, and the exits that are accounts: each with the digest it has then.
    accounts: Vec<(Root, Root)>,
    /// The programs that it deployed: each address with the program's name.
    programs: Vec<(Root, Root)>,
}

fn told_of(data: &[u8]) -> Option<Told> {
    let words: Vec<u64> = data.as_chunks::<8>().0.iter().map(|c| u64::from_le_bytes(*c)).collect();
    let (told, rest) = told_items(&words)?;
    // Publication appends a four-word halt block before the advice.
    (rest.len() >= 4 && rest[0] == 3).then_some(told)
}

/// The draft ends at the last item. Published data has a halt block and
/// more words after it. No account or crossing field follows a relocated
/// pointer, so both representations have the same item reader.
fn told_items(words: &[u64]) -> Option<(Told, &[u64])> {
    // Past the header's cells, each item is its tag's block and its own words.
    // The header has how many entries the ledger had taken in.
    let (mut t, first) = (words.get(20..)?, *words.get(14)?);
    let (mut deposits, mut exits) = (Vec::new(), Vec::new());
    let (mut there, mut gone, mut programs) = (BTreeMap::new(), Vec::new(), Vec::new());
    let deployed = panzk_zkvm::solana_squared::deployed::vk();
    let root = |w: &[u64], at: usize| -> Option<Root> { w.get(at..at + 4)?.try_into().ok() };
    while let Some(&tag) = t.first() {
        let w = t.get(4..)?;
        let entry = |to: usize, n: usize, kind: u64, data: Root| Some(Crossing { to: root(w, to)?, n: *w.get(n)?, kind, data });
        let mut back = |x: Crossing, at: usize| {
            let (back, what) = (root(w, at)?, root(w, at + 4)?);
            exits.push(Exit::of(&Crossing::given_back(back, x.n, first + deposits.len() as u64)));
            deposits.push(Crossing { data: carried(&back, &what), ..x });
            Some(())
        };
        let len = match tag {
            3 => break,
            4 => 0,
            5 => {
                deposits.push(entry(0, 24, VALUE, root(w, 28)?)?);
                32
            }
            6 => 12,
            7 => {
                let (key, was, is) = (root(w, 0)?, root(w, 4)?, root(w, 12)?);
                if is == EMPTY_DATA {
                    there.remove(&key);
                } else if is != was {
                    there.insert(key, is);
                }
                24
            }
            8 => 36,
            9 => {
                let x = Crossing { to: root(w, 0)?, n: *w.get(12)?, kind: *w.get(13)?, data: root(w, 8)? };
                gone.extend((x.kind == ACCOUNT).then_some((x.to, x.data)));
                exits.push(Exit::of(&x));
                16
            }
            10 => 4,
            11 => {
                if root(w, 24)? == deployed {
                    programs.push((root(w, 0)?, root(w, 16)?));
                }
                36
            }
            12 => {
                deposits.push(entry(0, 12, VALUE, root(w, 16)?)?);
                20
            }
            13 => {
                let (to, what) = (root(w, 0)?, root(w, 12)?);
                there.insert(to, what);
                deposits.push(entry(0, 4, ACCOUNT, carried(&root(w, 8)?, &what))?);
                16
            }
            16 => {
                deposits.push(entry(0, 12, CALL, carried(&root(w, 16)?, &root(w, 20)?))?);
                32
            }
            17 => {
                back(entry(0, 12, *w.get(13)?, [0; 4])?, 4)?;
                16
            }
            18 => {
                let (back, mint, x) = (root(w, 24)?, root(w, 28)?, entry(0, 32, *w.get(33)?, [0; 4])?);
                exits.push(Exit::of(&Crossing { to: back, data: mint, ..x }));
                deposits.push(Crossing { data: carried(&back, &mint), ..x });
                44
            }
            19 => {
                deposits.push(entry(0, 32, *w.get(33)?, carried(&root(w, 24)?, &root(w, 28)?))?);
                36
            }
            20 => {
                exits.push(Exit::of(&entry(0, 12, *w.get(13)?, root(w, 8)?)?));
                16
            }
            14 => {
                let (vk, name) = (root(w, 0)?, root(w, 8)?);
                if vk == deployed {
                    programs.push((home_of(&vk, None, &name, *w.get(15)?), name));
                }
                20
            }
            15 => 8,
            21 => {
                exits.push(Exit::of(&Crossing::value(settler(), *w.first()?)));
                4
            }
            _ => return None,
        };
        t = w.get(len..)?;
    }
    Some((Told { deposits, exits, accounts: there.into_iter().chain(gone).collect(), programs }, t))
}

/// What goes after the tape in a batch's published data: the bytes of each account that came down, changed or went home in it, so that whoever has
/// the data can run the ledger on, or land the account on L1. Nothing for a batch without any. Else they are in blocks of four words, and the last
/// word of all counts the words before it.
fn accounts_beside(tape: &ProvingTape, svm: &BTreeMap<[u8; 32], Held>, gone: &[([u8; 32], Held)]) -> Result<Vec<Root>, String> {
    let (told, []) = told_items(&tape.tape).ok_or("a tape that does not read")? else {
        return Err("extra words in the item tape".into());
    };
    if told.accounts.is_empty() {
        return Ok(vec![]);
    }
    let mut returned = BTreeMap::new();
    for (k, h) in gone {
        returned.entry((*k, h.digest())).or_insert(h);
    }
    let mut w = BinWriter::new();
    w.u32(told.accounts.len() as u32);
    for (k, what) in &told.accounts {
        let k = address_of(k);
        let h = svm.get(&k).filter(|h| h.digest() == *what).or_else(|| returned.get(&(k, *what)).copied());
        w.fixed(&k);
        h.ok_or("an account whose bytes nobody has")?.write(&mut w);
    }
    let mut b = w.finish();
    b.resize((b.len() + 8).next_multiple_of(32) - 8, 0);
    b.extend((b.len() as u64 / 8).to_le_bytes());
    let words: Vec<u64> = b.as_chunks::<8>().0.iter().map(|w| u64::from_le_bytes(*w)).collect();
    Ok(words.as_chunks::<4>().0.to_vec())
}

/// What goes after all that: the file of each program that was deployed in the batch, by its address. Nothing for a batch without any. Else they are in blocks of four words, and the last word of all counts
/// the words before it. It is no part of the tape that is proved.
fn programs_beside(tape: &ProvingTape, deployed: &Deployments) -> Result<Vec<u8>, String> {
    let (told, _) = told_items(&tape.tape).ok_or("a tape that does not read")?;
    if told.programs.is_empty() {
        return Ok(vec![]);
    }
    let mut w = BinWriter::new();
    w.u32(told.programs.len() as u32);
    for (k, name) in &told.programs {
        let k = address_of(k);
        let p = deployed.get(&k).filter(|p| p.checked.name == *name).ok_or("a program whose file nobody has")?;
        w.fixed(&k);
        w.bytes(&p.elf);
    }
    let mut b = w.finish();
    b.resize((b.len() + 8).next_multiple_of(32) - 8, 0);
    b.extend((b.len() as u64 / 8).to_le_bytes());
    Ok(b)
}

/// A batch's published data without the programs' files, and those: whatever else is read from its end is read from the end of the first. `None` for what is no batch's data.
pub(crate) fn without_programs(data: &[u8]) -> Option<(&[u8], &[u8])> {
    if told_of(data)?.programs.is_empty() {
        return Some((data, &[]));
    }
    let (rest, count) = data.split_last_chunk::<8>()?;
    let from = rest.len().checked_sub(usize::try_from(u64::from_le_bytes(*count)).ok()?.checked_mul(8)?)?;
    Some(rest.split_at(from))
}

/// The programs that were deployed in a batch, by its published data: each address with the program's file. `None` when they are not the ones its tape has the names of.
pub fn programs_of(data: &[u8]) -> Option<Vec<([u8; 32], Vec<u8>)>> {
    use panzk_zkvm::solana_squared::deployed;
    let told = told_of(data)?.programs;
    if told.is_empty() {
        return Some(vec![]);
    }
    let mut r = BinReader::new(without_programs(data)?.1);
    let all = (0..r.u32()?).map(|_| Some((r.fixed()?, r.vec(deployed::MOST_ELF)?))).collect::<Option<Vec<([u8; 32], Vec<u8>)>>>()?;
    let named = |(k, elf): &([u8; 32], Vec<u8>)| Some((key_of(k), deployed::check(elf).ok()?.name));
    (all.iter().map(named).collect::<Option<Vec<_>>>()? == told).then_some(all)
}

/// The accounts that came down, changed or went home in a batch, by its published data. `None` when they are not the ones its tape has the digests of.
pub fn accounts_of(data: &[u8]) -> Option<Vec<([u8; 32], Held)>> {
    let told = told_of(data)?.accounts;
    if told.is_empty() {
        return Some(vec![]);
    }
    let (rest, count) = without_programs(data)?.0.split_last_chunk::<8>()?;
    let from = rest.len().checked_sub(usize::try_from(u64::from_le_bytes(*count)).ok()?.checked_mul(8)?)?;
    let mut r = BinReader::new(&rest[from..]);
    let all = (0..r.u32()?).map(|_| Some((r.fixed()?, Held::read(&mut r)?))).collect::<Option<Vec<([u8; 32], Held)>>>()?;
    told.iter().copied().eq(all.iter().map(|(k, h)| (key_of(k), h.digest()))).then_some(all)
}

/// The names that a batch registered or changed, as it left them, the letters in it, and its pieces, by its published data. `None` for data that is no batch's.
pub fn names_of(data: &[u8]) -> Option<names::Published> {
    let none = told_of(data)?.accounts.is_empty();
    let data = without_programs(data)?.0;
    let after = if none { 0 } else { usize::try_from(u64::from_le_bytes(*data.last_chunk::<8>()?)).ok()?.checked_add(1)? };
    names::published_in(data, after)
}

#[cfg(all(test, feature = "litesvm-backend"))]
mod tests;
