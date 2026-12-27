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
//! A network whose manifest names Solana programs runs them. Their accounts come down from L1 with their bytes, which the state keeps beside
//! the ledger's digests of them ([`Held`]), and a message changes them as it would there. Nobody proves the run: whoever makes the batch again has
//! the message and the accounts, and runs it. An entry of the queue that cannot be taken in goes back to who sent it, and that it cannot is a claim
//! like the others ([`stuck`](panzk_zkvm::solana_squared::step::stuck)): who makes a batch does not choose which those are.

mod flow_orders;
mod note_log;
pub use note_log::NoteLog;

use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle};
use panzk_zkvm::solana_squared::slot_encrypt::{
    L1EnvelopeError, L1EpochEnvelope, L1EpochPublicKey, L1InboxDecryptionShare, combine_l1_inbox_opening,
};
use dsig_solana_wire::samasika::Tip;
use dsig_solana_wire::crossing::marked;
use dsig_solana_wire::ledger_run::{ACCOUNT, CALL, Crossing, EMPTY_DATA, VALUE, carried, is_token};
use std::borrow::Cow;
use std::cell::RefCell;
pub mod custody;

use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};
use std::io;
use std::num::NonZeroU64;
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};

use dreggference_wire::pool5::DrgPool5Note;
use dsig_binfield::BinZkProfile;
use dsig_field::keccak::digest50_framed;
use dsig_realcrypto::mlkem_diversified::{ADDRESS_BYTES, Address as Payee};
use dsig_slab::slab_circuit::LoadedSlabCircuit;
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
use panzk_zkvm::solana_squared::economics::{Prices, Usage, quote, sealed_fee, trace_bits};
use panzk_zkvm::solana_squared::evm_vk_account::{self, EvmAccountLeg, EvmProof, Vault as EvmVault};
use panzk_zkvm::solana_squared::evidence::OpenDoor;
use panzk_zkvm::solana_squared::evidence::{Aside, Chain, Exit, Proof, StepChain, StepProof, VkDesc, World, ledger_accounts, message_accounts};
use panzk_zkvm::solana_squared::fission::{self, Ask, Filled, Order, Pool, PoolKey, Rate, Terms};
use panzk_zkvm::solana_squared::fission_child;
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
use panzk_zkvm::solana_squared::private_l3::{self, Pays, PrivateLeg};
use panzk_zkvm::solana_squared::routed_nullifiers::Bucket;
use panzk_zkvm::solana_squared::self_upgrade;
use panzk_zkvm::solana_squared::shielded_amm::{self as amm, Buy, Consolidation, FlowBatch, FlowPaid, FlowSelfSettle, FlowSpend, Hash, OpenedFlow, Opening, Shielded, ShieldedKey, Spend};
use panzk_zkvm::solana_squared::shielded_note::{consolidate_binding, exit_binding, flow_ciphertext_digest, flow_order_binding_of, flow_self_settle_binding, renew_binding};
use panzk_zkvm::solana_squared::slot_encrypt::{SealedPayload, SingleUseTicketEnvelope, TicketSlab};
use panzk_zkvm::solana_squared::step::child::Code;
use panzk_zkvm::solana_squared::step::claims::{Claim, key_of, solana_run, stripped_in_draft, vk_of};
#[cfg(test)]
use panzk_zkvm::solana_squared::step::claims::stripped;
use panzk_zkvm::solana_squared::step::l1_claims;
use panzk_zkvm::solana_squared::step::orders;
use panzk_zkvm::solana_squared::step::settle::header_of;
use panzk_zkvm::solana_squared::step::stuck::{StuckProof, taken};
use panzk_zkvm::solana_squared::autopoietic_venue::{AutopoieticLeg, AutopoieticMove};
use panzk_zkvm::solana_squared::step::closed::mosaic;
use panzk_zkvm::solana_squared::step::{Auth, Batch, LIMIT, Ledger, Moves, ProvingTape, Root, Signature, StepError, StepLeg, Transaction, home_of, l1_asset, narrow, short, sig_ok, tx_of, wide};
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
use crate::inputs::{LEAST_ORDERS, admitted_flow};
#[cfg(test)]
use crate::inputs::sum_of;
use crate::names::{self, Names, is_names};
use oblivious_naming::forced::is_forced;
use panzk_zkvm::solana_squared::collection::Book as Studio;
use crate::markets::{self, MarketAct, Markets, MarketsEnv, NotePays};
use crate::quorum_seat::{NextKey, Quorum, Seated};
use crate::seats::{Gift, Holder, MOST_ENDPOINT};
use crate::tickets::{self, Later, SlabKeys};
use crate::slots::slot_fees;
use crate::below;
use crate::child::{self, Brought, Kept};
use crate::terms::Shares;
use crate::wire::{
    AcrossProof, AgentAct, AgentParty, BrainWire, BatchNotes, BinReader, BinWriter, MOST_AGENT, MOST_CIRCUIT, MOST_PAID, MOST_VERIFIER, MempoolAction, PaidNote, ShieldedRecordWire, decode_registration, SignedMessage, read_batch_zk, read_bounty_terms, read_claim_proof, read_contract, read_vk_desc,
    write_bounty_terms, write_contract, read_kernel_bounty_terms, read_kernel_contract, write_kernel_bounty_terms, write_kernel_contract,
};

/// Lamports per buy lot spent on a reserve-bearing Flow account.
pub use panzk_zkvm::solana_squared::flow_keeper::CLEARING_FEE;
/// Brains that a network keeps, but for those that every node has.
const MOST_BRAINS: usize = 64;
/// Most orders of one transaction with the pool.
const MOST_ORDERS: usize = 64;
#[cfg(test)]
use crate::wire::{EvmPayerWire, EvmPoolSpendWire};
/// Admitted `Weth9BlockCircuit` artifacts kept in state.
const MOST_EVM_CIRCUITS: usize = 16;
/// Maximum byte length of a serialized `Weth9BlockCircuit` (`SLCL`/`SLBC`).
const MOST_EVM_SLCL: usize = 64 << 20;
/// Why an order of the first pool by an Ed25519 key, or one of another venue, is refused where L1 checks proofs. The legs of their accounts are shown by proofs that neither L1's program nor the proof of a batch
/// reads, so a batch with one would never settle, nor any after it.
const UNSIGNED: &str = "sign the order with the one-time key of the account and leave signer_pubkey_hex empty";
const UNREAD: &str = "the batch proof cannot settle this action. Use provedPool or a taker venue marked l1_proof";
const NO_PROVED_POOL: &str = "this network settles by proofs and has no pool whose orders the proof of a batch takes in: its pool takes the orders of private notes alone, and there are no other markets";
/// Said of a private order on a custody vault: the proof of its batches leaves no claim, and its book has no lane that checks a spend of private notes.
const NOTES_UNSHOWN: &str = "this network settles by a proof that does not read private notes, so an order of one could never settle: nothing of it was taken";
pub(crate) const CUSTODY_CLAIM: &str = "the custody prover has no closed witness for this claim";
/// Why a vault that L1 runs the batches of refuses an action that leaves a claim.
pub const CLAIMLESS: &str = "L1 runs this vault's batches itself, and nobody would show it what this action leaves to be shown";
/// The salts of the transactions the proposer makes itself.
const NET_SALT: u64 = u64::from_le_bytes(*b"ssq-net\0");
const EXIT_SALT: u64 = u64::from_le_bytes(*b"ssq-exit");
const PROVED_SALT: u64 = u64::from_le_bytes(*b"ssq-prov");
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

/// What the faucet pays at once, of what the genesis gives it: 5 SOL, and 1,000 of a token of six decimals.
const FAUCET_PAYS: [u64; 2] = [5_000_000_000, 1_000_000_000];

/// The accounts and keys of the public pool and the shielded account.
#[derive(Clone, Debug)]
pub struct PoolEnv {
    pub amm: PoolKey,
    pub shielded: ShieldedKey,
    /// Their addresses, and the ledger's keys of them.
    pub pool: Root,
    pub notes: Root,
    pub notes_address: [u8; 32],
    pub faucet: [u8; 32],
    /// What the faucet pays at once: lamports, and the token.
    pub pays: [u64; 2],
    /// The prices of the pool's flow curve.
    pub ladder: FlowLadder,
    pub flow_key: Option<FlowEpochKey>,
    /// The members' keys by which their shares of a sum are checked, where the manifest has them.
    pub flow_checks: Option<panzk_zkvm::solana_squared::flow_share_proof::FlowShareKeys>,
    /// True when flow clearing runs the `(t, N)` zero-depth-leak clamped price-only MPC instead of full 256-tick `flow_shares_hex`.
    pub zero_leak_clearing: bool,
    /// The pool of the accounts under one-time keys, where L1 checks proofs.
    pub proved: Option<ProvedPoolEnv>,
}

/// A pool whose account's key names the shape of the proofs of its orders ([`fission_child`]). Whoever proves a batch takes that proof in, with one of the orders' legs ([`crate::core::prove_span`]), and L1 checks the one
/// that comes of it. Its orders are signed with one-time keys, which that proof reads.
#[derive(Clone, Copy, Debug)]
pub struct ProvedPoolEnv {
    pub key: PoolKey,
    pub shape: Root,
    pub at: Root,
    pub begins: Pool,
}

impl ProvedPoolEnv {
    pub fn vk(&self) -> Root {
        fission_child::key_of(&self.key, self.shape).vk()
    }
}

impl PoolEnv {
    pub(crate) fn proved_of(g: &GenesisPoolConfig) -> Result<Option<ProvedPoolEnv>, String> {
        let Some(p) = &g.proved else { return Ok(None) };
        let terms = Terms { fee: Rate { parts: g.pool_fee_parts, cap: LIMIT }, transfer: Rate { parts: 0, cap: 0 } };
        Ok(Some(ProvedPoolEnv {
            key: PoolKey { terms, asset: g.usd_asset },
            shape: dsig_solana_wire::claim_run::dg(&decode_hex_exact::<32>("shape_hex", &p.shape_hex)?),
            at: key_of(&decode_hex_exact("address_hex", &p.address_hex)?),
            begins: Pool { lamports: p.lamports, tokens: p.tokens, fees: 0, withheld: 0 },
        }))
    }

    pub(crate) fn quote_flow(&self, pool: &Pool, sell: bool, amount: u64) -> Result<Value, String> {
        use panzk_zkvm::solana_squared::flow_curve::FlowSide;
        if amount >= LIMIT {
            return Err("an amount".into());
        }
        // Quote a whole-lot Flow order at the pool's indicative tick. The
        // actual tick comes from the batch. The fee depends only on submitted lots.
        if self.flow_key.is_none() || pool.tokens == 0 || pool.lamports == 0 {
            return Err("no flow market".into());
        }
        let ladder = self.ladder;
        let spot = u128::from(pool.lamports) * u128::from(ladder.size);
        let ticks = 0..128u8;
        let at = |t| ladder.price(t).map(|price| u128::from(price) * u128::from(pool.tokens));
        let tick = if sell {
            ticks.rev().find(|&t| at(t).is_some_and(|v| v <= spot))
        } else {
            ticks.into_iter().find(|&t| at(t).is_some_and(|v| v >= spot))
        }.ok_or("the pool price lies outside the ladder")?;
        let money = ladder.collateral(FlowSide::Buy, tick).ok_or("a price")?;
        let goods = ladder.collateral(FlowSide::Sell, tick).ok_or("a lot")?;
        let rate = if sell || self.shielded.on_l1() { 0 } else { CLEARING_FEE };
        let (cost, pays) = if sell { (goods, money) } else { (money.checked_add(rate).ok_or("a price")?, goods) };
        let lots = amount.checked_div(cost).filter(|v| *v > 0 && *v <= panzk_zkvm::solana_squared::flow_admit::FLOW_ADMIT_MAX_LOTS)
            .ok_or("the budget must fund a whole lot and fit the order limit")?;
        if sell && !amount.is_multiple_of(goods) {
            return Err("a sale must be in whole lots".into());
        }
        let pays = lots.checked_mul(pays).filter(|v| *v < LIMIT).ok_or("an amount")?;
        Ok(json!({ "pays": pays.to_string(), "lots": lots.to_string(), "tick": tick, "indicative": true,
            "fee": (lots * rate).to_string(), "feePerLot": rate.to_string() }))
    }

    pub fn of(m: &NetworkManifest) -> Result<Option<Self>, String> {
        let Some(g) = &m.genesis_pool else { return Ok(None) };
        let pool: [u8; 32] = decode_hex_exact("pool_address_hex", &g.pool_address_hex)?;
        let notes_address = decode_hex_exact("notes_address_hex", &g.notes_address_hex)?;
        let terms = Terms { fee: Rate { parts: g.pool_fee_parts, cap: LIMIT }, transfer: Rate { parts: 0, cap: 0 } };
        Ok(Some(PoolEnv {
            amm: PoolKey { terms, asset: g.usd_asset },
            shielded: ShieldedKey {
                asset: g.usd_asset,
                pool: solana_key(&pool),
                slack: g.shielded_slack,
                floor: g.shielded_floor,
                epoch_slots: g.epoch_slots,
                out: Some(g.way_out()?),
            },
            pool: key_of(&pool),
            notes: key_of(&notes_address),
            notes_address,
            faucet: decode_hex_exact("faucet_pubkey_hex", &g.faucet_pubkey_hex)?,
            pays: [FAUCET_PAYS[0].min(g.faucet_lamports), FAUCET_PAYS[1].min(g.faucet_tokens)],
            ladder: FlowLadder::around(g.pool_lamports, g.pool_tokens),
            flow_key: g.flow_key()?,
            flow_checks: g.flow_share_keys()?,
            zero_leak_clearing: g.zero_leak_clearing,
            proved: Self::proved_of(g)?,
        }))
    }
}

/// What a node knows of the instance beside its state.
pub struct Env {
    naming_authority: [u8; 32],
    pub of: StepChain,
    pub inst: Root,
    /// The vault's address, its first committee, whose numbers every later one has, its members, and which batches each has. Who has the seats later is in the state ([`Seats`]).
    pub instance: [u8; 32],
    /// Checked outcomes from this vault's finalized inbox reader, until settlement.
    epoch_openings: BTreeMap<(u64, Hash), Option<Vec<u8>>>,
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
    /// The draw of the block before the batch that is being made, where the network has blocks and this node has that one.
    pub drawn: Option<Root>,
    /// The Solana programs that run here, if any do.
    pub solana: Option<Chain>,
    pub pool: Option<PoolEnv>,
    /// The doors that take a credential.
    pub doors: Option<DoorsEnv>,
    /// The other venues, and the key of their house where this node has it.
    pub markets: Option<MarketsEnv>,
    /// Step asset id of the network’s bond mint.
    pub dregg_asset: u64,
    pub house: Option<SigningKey>,
    /// L1 runs this vault's batches or checks their proofs, and takes nobody's word for what they leave to be shown: an action leaves nothing, or what L1 can be shown
    /// ([`Self::shows`]).
    pub claimless: bool,
    /// L1 checks proofs of the batches, and then what they leave as well ([`crate::l1_shown`]).
    pub proved: bool,
    /// This room proves the closed batch itself. A separate L1 claim check cannot discharge a claim in it.
    custody_room: bool,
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
    /// The vault pins the venue book, which checks the four public relations.
    pub(crate) venues: bool,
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
}

/// Why an order without what opens it is refused where a keeper pays it in the batch.
pub(crate) const ASKS_A_KEEPER: &str = "Solana follows every leg of this network's private account and reads no order that waits for its owner: an order here names what pays it (keeper_cap_hex)";
/// How an error begins that says that L1's account of claims has no room for a private action.
pub(crate) const LANE_FULL: &str = "the private lane is full";
/// Bytes that whoever chooses the orders of a sum leaves free, for the nullifiers of what the batch's envelopes turn out to hold.
const SPARE_CLAIMS: usize = 12 << 10;
/// How an error begins that says that a draft is full.
pub(crate) const NO_ROOM: &str = "the batch has no room left";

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
    let beside = std::env::var_os(crate::core::ROOMS_DIR).and_then(|d| Some(PathBuf::from(d).parent()?.to_path_buf())).filter(|d| d.join(STATEMENTS[0]).exists());
    beside.unwrap_or_else(|| concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm/artifacts").into())
}

impl Env {
    /// The private opening service calls this with the authenticated entry,
    /// its index and the vault's key digest at enqueue time. No share or
    /// unverified plaintext is accepted from the public part of a batch.
    pub fn open_finalized_epoch_entry(
        &mut self, index: u64, entry: &Entry, pinned_key: &Hash, pk: &L1EpochPublicKey, shares: &[L1InboxDecryptionShare],
    ) -> Result<(), L1EnvelopeError> {
        if &pk.key_hash() != pinned_key {
            return Err(L1EnvelopeError::InvalidKey);
        }
        let digest = entry.epoch_digest().ok_or(L1EnvelopeError::Unfinalized)?;
        let result = L1EpochEnvelope::from_bytes(&entry.brings)
            .and_then(|e| combine_l1_inbox_opening(pk, &self.instance, index, &e, shares));
        let outcome = match result {
            Ok(m) => Some(m),
            Err(L1EnvelopeError::MalformedCiphertextVoid) => None,
            Err(e) => return Err(e),
        };
        self.epoch_openings.insert((index, digest), outcome);
        Ok(())
    }

    pub(crate) fn record_window(&mut self, index: u64, entry: &Entry, outcome: Option<Vec<u8>>) -> Result<(), String> {
        let digest = entry.epoch_digest().ok_or("uncommitted window payload")?;
        self.epoch_openings.insert((index, digest), outcome);
        Ok(())
    }

    /// Only the finalized consumed prefix can be discarded. Its certified
    /// scripts carry outcomes, so catch-up requires no retired key.
    pub fn forget_settled_openings(&mut self, consumed_seq: u64) {
        self.epoch_openings.retain(|(index, _), _| *index >= consumed_seq);
    }

    pub fn new(m: &NetworkManifest, floors: Option<&Path>, dir: &Path) -> Result<Self, String> {
        let of = m.step_chain()?;
        let mut world = World::default();
        world.add_step(of);
        world.wallet_authority = Some(custody::verify);
        let solana = m.solana_chain()?;
        world.chains.extend(solana.iter().map(|c| (c.digest(), c.clone())));
        let pool = PoolEnv::of(m)?;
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
        }
        if world.market.is_some() && !m.execution.takes_roots() {
            return Err("a pool whose orders the proof of a batch takes in, on a network whose vault takes no such proof".into());
        }
        let has = |p: &Path| p.join(STATEMENTS[0]).is_file();
        let floors = floors.filter(|p| has(p)).map(Path::to_path_buf).or_else(|| std::env::var_os("SSQ_FLOOR_DIR").map(PathBuf::from));
        Ok(Env {
            naming_authority: m.authority_pubkey()?,
            inst: of.instance(),
            of,
            instance: m.vault_address()?,
            epoch_openings: BTreeMap::new(),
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
            drawn: None,
            solana,
            doors: match &m.genesis_credentials {
                Some(c) => Some(DoorsEnv::of(c, &of.instance(), pool.as_ref().map(|p| p.notes).as_ref())?),
                None => None,
            },
            pool,
            dregg_asset: panzk_zkvm::solana_squared::step::asset_of(&short(&solana_key(&m.dregg_mint()?))),
            markets: m.genesis_markets.as_ref().map(|c| MarketsEnv::of(c).map(|e| MarketsEnv { inst: of.instance(), ..e })).transpose()?,
            house: None,
            claimless: m.execution != L1ExecutionKind::CommitteeFastPath,
            proved: matches!(m.execution, L1ExecutionKind::L1ZkProof { .. }),
            custody_room: m.execution.custody_room(),
            most_claims: crate::l1_shown::MOST_OF_CLAIMS,
            slot_ms: m.slot_len.saturating_mul(400),
            below: m.execution.tree()?.map(|tree| Code { tree }),
            key_set: 0,
            venues: matches!(&m.execution, L1ExecutionKind::L1ZkProof { room, .. } if crate::l1::room_name(room) == mosaic::ROOM),
            room: match &m.execution {
                L1ExecutionKind::L1ZkProof { room, .. } if crate::l1::room_name(room) == mosaic::ROOM => Some(mosaic::step_room().map_err(why)?),
                L1ExecutionKind::L1ZkProof { room, .. } => Some(crate::core::room(crate::l1::room_name(room))?),
                _ => None,
            },
            faucet: None,
            flow_caps: flow_orders::Caps::default(),
            checks: RefCell::default(),
            entropy: panzk_zkvm::fresh_zk_seed(b"solana-squared/node-entropy/v1", [0; 32]).map_err(|e| format!("the system's randomness: {e}"))?,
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
            MempoolAction::FissionOrder { .. } | MempoolAction::Market { .. } if self.custody_room => Err(CUSTODY_CLAIM.into()),
            // It is cleared inside the batch ([`Draft::pay_flow`]), where nothing asks [`Self::shows`] any more, so it is refused before it is taken.
            MempoolAction::FlowCurveOrder { .. } if self.claimless && self.pool.as_ref().is_some_and(|p| !p.shielded.on_l1()) => Err(NOTES_UNSHOWN.into()),
            MempoolAction::FissionOrder { .. } | MempoolAction::Market { .. } if self.claimless && !self.proved => Err(CLAIMLESS.into()),
            MempoolAction::FissionOrder { .. } | MempoolAction::Market { .. } if self.proved && self.pool.as_ref().is_none_or(|p| p.proved.is_none()) => Err(NO_PROVED_POOL.into()),
            MempoolAction::Market { act: MarketAct::Order { venue, signer_pubkey_hex, limit, .. } }
                if self.proved && self.markets.as_ref().and_then(|e| e.proved_market(venue)).is_some() => {
                if limit.is_some() { return Err("the signed order proof supports a minimum payout but no price limit".into()); }
                if !signer_pubkey_hex.is_empty() { return Err(UNSIGNED.into()); }
                Ok(())
            }
            MempoolAction::Market { act: MarketAct::Quote { .. } | MarketAct::MintRange { .. } | MarketAct::BurnRange { .. } | MarketAct::CollectRange { .. } }
                if self.proved => Err("the batch proof covers takers only. Maker and range changes cannot settle here".into()),
            MempoolAction::Market { act: MarketAct::RootBookSettle { .. } }
                if self.proved && self.world.root_clearing.is_some() => Ok(()),
            MempoolAction::Market { .. } if self.proved => Err(UNREAD.into()),
            MempoolAction::FissionOrder { signer_pubkey_hex, .. } if self.proved && !signer_pubkey_hex.trim().is_empty() => Err(UNSIGNED.into()),
            _ => Ok(()),
        }
    }

    /// The node currently builds this room's closed batch with no claim witnesses.
    fn custody_claims(&self, claims: &[Claim]) -> Result<(), String> {
        if self.custody_room && !claims.is_empty() { Err(CUSTODY_CLAIM.into()) } else { Ok(()) }
    }

    /// Whether L1 can be shown the claims `claims`, where it takes nobody's word for them.
    fn shows(&self, claims: &[Claim], proofs: &[Proof]) -> Result<(), String> {
        if !self.claimless || claims.is_empty() {
            return Ok(());
        }
        if !self.proved {
            return Err(CLAIMLESS.into());
        }
        self.custody_claims(claims)?;
        let shown = crate::l1_shown::Shown::and_over(self, claims, proofs).map_err(|e| format!("L1 cannot be shown it: {e}"))?;
        if shown.is_none_or(|s| s.1 == 0) {
            return Ok(());
        }
        let slot = claims.iter().find_map(|c| if let Claim::Leg { slot, .. } = c { Some(*slot) } else { None });
        Err(self.lane_is_full(slot.unwrap_or(0)))
    }

    /// What an owner is told whose private action L1's account of claims has no room for at `slot`. The nullifiers of an epoch are in it until the next is over.
    fn lane_is_full(&self, slot: u64) -> String {
        let of = self.pool.as_ref().map_or(1, |p| p.shielded.epoch_slots.max(1));
        let left = (slot / of + 2).saturating_mul(of) - slot;
        format!("{LANE_FULL}: so many private notes were spent of late that Solana has no room to be shown another now. There is room again in {} minutes at the latest, and sooner if others spend less. Your note is not spent, and nothing of yours is locked", left.saturating_mul(self.slot_ms).div_ceil(60_000))
    }

    /// How many orders of a flow curve one leg of `notes` can clear at `slot`, for L1 to be shown it in the account whose rent every settler has. Any number where L1 is shown no leg.
    pub(crate) fn orders_that_fit(&self, notes: &Shielded, slot: u64) -> Result<usize, String> {
        self.orders_beside(notes, slot, 0)
    }

    /// How many a sum may be opened of, that is asked for at `slot` and clears in a later one or never. By then an envelope can have held a spend, and an epoch can have ended, after which each spend is
    /// shown to be new in one block more.
    pub(crate) fn orders_to_open(&self, notes: &Shielded, slot: u64) -> Result<usize, String> {
        let next = slot.saturating_add(notes.key.epoch_slots);
        Ok(self.orders_beside(notes, slot, SPARE_CLAIMS)?.min(self.orders_beside(notes, next, SPARE_CLAIMS)?))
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
            let cert = panzk_zkvm::solana_squared::flow_zero_leak::ZeroLeakClearingCert::from_bytes(&hex::decode(cert_hex).ok()?)?;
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
            .map(|h| FlowBatchShare::from_bytes(&hex::decode(h).ok()?).ok())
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
    pub fn tables_in(&self, items: &[PublicItem]) -> Vec<(u64, String)> {
        let legs = items.iter().flat_map(|i| if let MempoolAction::AcrossInstances { legs, .. } = &i.action { &legs[..] } else { &[] });
        let epochs: BTreeSet<u64> = legs
            .filter_map(|l| match l.proof().ok()? {
                Proof::Book(b) => if let BookMove::Table { epoch, .. } = b.action { Some(epoch) } else { None },
                _ => None,
            })
            .collect();
        epochs.into_iter().filter_map(|e| Some((e, hex::encode(self.world.tables.get(&e)?.to_bytes())))).collect()
    }

    /// The extra blocks are unreferenced advice. Each adds four arena words.
    pub(crate) fn has_room(&self, batch: &mut Batch, beside: usize) -> Result<(), String> {
        let Some(room) = &self.room else { return Ok(()) };
        self.custody_claims(batch.claims())?;
        let mut counts = batch.tile_counts().map_err(|e| format!("the ledger refuses it: {e:?}"))?;
        counts.arena_words += 4 * beside;
        if counts.fits(room) { Ok(()) } else { Err(format!("{NO_ROOM} for it in its proof: send it for the next")) }
    }

    /// Randomness for one use, which `parts` name. It is the same when it is asked for again: a step that waits for the check of a proof is done once more, and has to make that proof.
    pub fn seed(&self, what: &[u8], parts: &[&[u8]]) -> [u8; 32] {
        let d = digest50_framed(b"solana-squared.node-seed/v1", &[&[&self.entropy[..], what][..], parts].concat());
        d[..32].try_into().expect("32 bytes")
    }

    /// A child ledger of private programs, by its account here.
    pub fn child_of(&self, account: &Root) -> StepChain {
        StepChain { id: self.of.child_id(&wide(account)), profile: self.of.profile, solana: None, floors: None }
    }

    /// Know what the proofs `of` claims name: a private child, and the floors of treasuries.
    pub fn prepare<'a>(&mut self, claims: impl IntoIterator<Item = (&'a Claim, &'a Proof)>) -> Result<(), String> {
        for (c, p) in claims {
            match (c, p) {
                (Claim::Leg { key, .. }, Proof::PrivateStep(leg)) => {
                    let child = self.child_of(key);
                    if child.code(&self.world) == Some(leg.chain) {
                        self.world.add_step(child);
                    }
                }
                (Claim::Leg { key, .. }, Proof::Step(_)) => self.know_child(key),
                (Claim::Leg { .. }, Proof::Child(_)) => self.know_tree()?,
                (_, Proof::Vault(_)) => self.know_floors()?,
                (_, Proof::Bounty(_)) => self.know_ratchets()?,
                (_, Proof::Agile(_) | Proof::AgileFirst(_)) => self.know_verifiers()?,
                // An agent's or kernel bounty's floor is its rule, which every node has without extra files.
                (_, Proof::Floor { desc: VkDesc::Agent(..) | VkDesc::KernelBounty(_), .. }) => {}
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

/// A Solana account that came down, but for its lamports, which the ledger has with a digest of the rest: the program whose it is, its data, and its number.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Held {
    pub owner: [u8; 32],
    pub data: Vec<u8>,
    pub mark: u64,
}

impl Held {
    pub fn digest(&self) -> Root {
        marked(self.mark, &self.owner, &self.data)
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

/// An agent without a key, as the ledger has it, and the draw that its episode waited for once the block with it is there. The draw is kept with it, so a node that comes
/// late and does not have that block can check the episode. No commitment of the ledger has it, and [`DeskState::made`] does.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AgentKept {
    pub terms: agent::Terms,
    pub agent: Agent,
    pub draw: Option<Root>,
    /// The last episode that was made.
    pub last: Option<Episode>,
}

/// State kept by a node for a `VkDesc::EvmAccount` Ethereum-state account.
#[derive(Clone, Debug)]
pub struct EvmAccountKept {
    pub terms: evm_vk_account::Terms,
    pub root: [u8; 32],
    pub seq: u64,
    pub vault: Option<EvmVault>,
}

impl EvmAccountKept {
    pub fn commitment(&self) -> Digest {
        self.terms.commit(&self.root, self.seq)
    }

    fn write(&self, w: &mut BinWriter) {
        w.bytes(&self.terms.to_bytes());
        w.fixed(&self.root);
        w.u64(self.seq);
        w.opt(self.vault.as_ref(), |w, v| w.bytes(&v.to_bytes()));
    }

    fn read(r: &mut BinReader<'_>) -> Option<Self> {
        let terms = evm_vk_account::Terms::from_bytes(r.slice(256)?)?;
        let root = r.fixed::<32>()?;
        let seq = r.u64()?;
        let vault = r.opt(|r| EvmVault::from_bytes(r.slice(32 << 20)?))?;
        Some(EvmAccountKept { terms, root, seq, vault })
    }

    pub fn view(&self, key: &Root, ledger: &Ledger) -> Value {
        let port = ledger.get(key).and_then(Account::as_vk).map(|v| {
            v.port.iter().map(|(a, n)| json!({ "asset": dec(*a), "amount": n.to_string() })).collect::<Vec<_>>()
        });
        json!({
            "address": hex::encode(address_of(key)),
            "account": key,
            "chain": dec(self.terms.chain),
            "token": hex::encode(self.terms.token),
            "reserve": hex::encode(self.terms.reserve),
            "asset": dec(self.terms.asset),
            "unit": dec(self.terms.unit),
            "law": self.terms.law().map(|l| l.name()),
            "vk": hex::encode(self.terms.vk()),
            "root": hex::encode(self.root),
            "seq": dec(self.seq),
            "hasLocalVault": self.vault.is_some(),
            "port": port.unwrap_or_default(),
        })
    }
}

fn load_evm_circuit(bytes: &[u8]) -> Result<LoadedSlabCircuit, String> {
    if bytes.len() > MOST_EVM_SLCL {
        return Err("EVM circuit exceeds size limit".into());
    }
    let c = if bytes.starts_with(b"SLCL") {
        LoadedSlabCircuit::from_slcl_bytes(bytes)
    } else {
        LoadedSlabCircuit::from_slbc_bytes(bytes)
    };
    c.map_err(|e| format!("invalid EVM SLCL/SLBC circuit: {e:?}"))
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
    /// The circuits of treasuries admitted so far. Whether a treasury may pay is judged by this and not by what a node happens to have
    /// checked: a batch has to come out the same at all of them.
    pub admitted: BTreeSet<Admission>,
    /// The agents without keys, whose commitments the ledger has.
    pub agents: BTreeMap<Root, AgentKept>,
    /// The brains that came with agents, by the keys that minds have them by.
    pub brains: BTreeMap<Digest, Arc<Brain>>,
    /// The accounts that came down and are here, by address.
    pub svm: BTreeMap<[u8; 32], Held>,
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
    /// Accounts whose state is an Ethereum token MPT root (`VkDesc::EvmAccount`), settled by
    /// `Weth9BlockCircuit` zero-knowledge proofs or direct MPT transition steps.
    pub evm_accounts: BTreeMap<Root, EvmAccountKept>,
    /// Admitted Lean-emitted `Weth9BlockCircuit` circuits keyed by `LoadedSlabCircuit::digest50`.
    pub evm_circuits: BTreeMap<Digest, Arc<LoadedSlabCircuit>>,
    /// The accounts whose verifier can be replaced, and the state that the root of each opens to.
    pub cells: BTreeMap<Root, Evolving>,
    /// The intents that no batch has filled so far, by their notes' commitments. What they ask is with whoever makes and checks batches, and not here: a
    /// state goes to everybody.
    pub window: Vec<Resting>,
    /// Cleanliness flags (for `Doors`) carried by cleared keeperless flow escrows awaiting `FlowSelfSettle`.
    pub pending_flow_clean: BTreeMap<Hash, bool>,
    /// The nullifiers of each note that an order of an opened sum would have spent and that no batch has spent since, the two of an order together. No sum takes such a note again
    /// ([`crate::inputs`], Lean `LockOpens.exchanged_orders_open_alike`): its owner makes a new note of it first.
    pub opened_notes: BTreeSet<[Hash; 2]>,
    /// What came of the last clearing.
    pub cleared: Option<Cleared>,
    /// The concentrated pool, the order books and the hall of baskets.
    pub markets: Option<Markets>,
    /// The members' keys of the epochs after the first.
    pub seats: Seats,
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
    pub(crate) fn give(&mut self, env: &Env, seq: u64, gifts: &[String]) {
        let now = env.shares.epoch_of(seq);
        let cap = self.holders(env, now + 1).len().max(env.members.len()).min(MAX_MEMBERS);
        for g in gifts.iter().take(cap).filter_map(|g| Gift::from_bytes(&hex::decode(g).ok()?)) {
            if self.gives(env, now, &g) {
                let mut then = self.holders(env, now + 2);
                then[g.member as usize] = g.offer.to;
                Arc::make_mut(&mut self.held).insert(now + 2, Arc::new(then));
            }
        }
    }

    /// Take what batch `seq` brings: a registration for its own epoch or the next, by a member that has none there. Anything else is passed over, or no batch would follow one that a proposer
    /// put it in.
    pub(crate) fn take(&mut self, env: &Env, seq: u64, keys: &[String]) {
        let now = env.shares.epoch_of(seq);
        for k in keys.iter().take(2 * MAX_MEMBERS) {
            let Some((b, r)) = hex::decode(k).ok().and_then(|b| decode_registration(&b).map(|r| (b, r))) else { continue };
            let (epoch, member) = (r.schedule.epoch, r.schedule.member);
            if epoch == 0 || !(now..=now + 1).contains(&epoch) || self.has(epoch, member) || !env.registers(self, &r) {
                continue;
            }
            Arc::make_mut(&mut self.keys).insert((epoch, member), (b.into(), epoch > now));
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
            None => s.epoch_key_hash,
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

    pub(crate) fn take_steps(&mut self, env: &Env, seq: u64, words: &[String]) {
        let Some(s) = &env.seated else { return };
        let next = s.shares.epoch_of(seq) + 1;
        let cap = self.members(env, next).len().max(env.members.len()).min(MAX_MEMBERS);
        for k in words.iter().take(cap).filter_map(|w| NextKey::from_bytes(&hex::decode(w).ok()?)) {
            if self.takes_step(env, seq, &k) {
                self.steps.insert((k.epoch, k.member), k.key);
            }
        }
        // The committees of this epoch and the one before are still asked for. Of each member the last key before those stays.
        let kept = s.shares.epoch_of(seq + 1).saturating_sub(1);
        let last: BTreeMap<u32, u64> = self.steps.keys().filter(|k| k.0 <= kept).map(|k| (k.1, k.0)).collect();
        self.steps.retain(|k, _| last.get(&k.1).is_none_or(|e| k.0 >= *e));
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
            && tickets::bears(&self.roster(env, now), &self.stakes_of(env, now).0, &left) && self.suffice_for(env, now, left.into_iter())
    }

    /// Whether the batch `seq` drops the seat of `word`: it can, and members with more than two thirds of the stake, or as many as open an envelope where they have a vote each, signed that the seat did
    /// not answer them. A seat that answers is dropped by no maker, whoever helps it (Lean `SilentSeat.a_seat_that_answers_has_no_good_claim`), and no vote hangs on what a member knows of the seat by then.
    pub fn drops(&self, env: &Env, seq: u64, word: (u32, u32, u32), by: &[(u32, String)]) -> bool {
        by.len() <= MAX_MEMBERS && self.can_drop(env, seq, word) && {
            let good: BTreeSet<u32> = by.iter().filter(|(i, s)| hex::decode(s).ok().and_then(|s| s.try_into().ok()).is_some_and(|s| self.is_silent_word(env, word, *i, &s))).map(|x| x.0).collect();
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
        self.slabs.values().any(|s| s.epoch == epoch && !s.made && self.suffice_for(env, epoch, s.words.keys().copied()))
    }

    /// Take what batch `seq` brings of the slabs: the members' words, and what its maker says it has given. A word that does not hold is passed over. A slab is made when every member has
    /// registered it. One that as many have as open an envelope is made without the others when its epoch runs or begins with the next batch, [`GRACE`] batches after the last of those words at
    /// the earliest: nobody who is away keeps the others from sealing, and whoever is up has had the time.
    pub(crate) fn take_slabs(&mut self, env: &Env, seq: u64, words: &[String], given: Option<(u32, u32)>, without: Option<((u32, u32, u32), &[(u32, String)])>, used: &[u64]) {
        for w in words.iter().take(2 * MAX_MEMBERS) {
            let Some((b, k)) = hex::decode(w).ok().and_then(|b| SlabKeys::from_bytes(&b).map(|k| (b, k))) else { continue };
            if self.takes_slab(env, seq, &k) {
                let slab = Arc::make_mut(&mut self.slabs).entry(k.slab).or_insert_with(|| Arc::new(Slab { epoch: k.epoch, ..Slab::default() }));
                Arc::make_mut(slab).words.insert(k.member, b);
                self.made = self.made.max(k.slab + 1);
            }
        }
        let begins = env.shares.epoch_of(seq + 1);
        let updates: Vec<(u32, Option<u64>, bool)> = self
            .slabs
            .iter()
            .filter_map(|(&id, s)| {
                let all = self.members(env, s.epoch).len();
                let enough = s.enough.or_else(|| self.suffice_for(env, s.epoch, s.words.keys().copied()).then_some(seq));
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
            "selfFundingVenue": x.venue, "venueFee": dec(x.venue_fee), "venueBack": dec(x.venue_back),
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
        let s = DeskState { seq: 0, inbox_chain: [0; 32], tip: Tip::GENESIS, trail: [0; 32], made: wide(&env.inst), ledger, pool, proved_pool: env.pool.as_ref().and_then(|p| p.proved).map(|p| p.begins), notes, leaves: Arc::default(), spent: Arc::default(), records: BatchNotes::default(), admitted: BTreeSet::new(), agents: BTreeMap::new(), brains: BTreeMap::new(), svm: BTreeMap::new(), children: BTreeMap::new(), below: BTreeMap::new(), contracts: BTreeMap::new(), kernel_contracts: BTreeMap::new(), evm_accounts: BTreeMap::new(), evm_circuits: BTreeMap::new(), cells: BTreeMap::new(), window: vec![], pending_flow_clean: BTreeMap::new(), opened_notes: BTreeSet::new(), cleared: None, seats: Seats::default(), names: Arc::new(Names::new(&env.inst)?), studio: Arc::new(names::studio()), doors: env.doors.as_ref().map(Doors::new).transpose()?.map(Arc::new), markets: None };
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
        let with_data = self.ledger.accounts().filter_map(|(k, a)| match a {
            Account::Svm { token: None, data, .. } if *data != wide(&EMPTY_DATA) => Some((address_of(k), *data)),
            _ => None,
        });
        if !with_data.eq(sorted(&self.svm)) {
            return Err("the data of an account is not the ledger's".into());
        }
        let closed = match &env.doors {
            Some(e) => Doors::new(e)?.digest(e),
            None => doors::NONE,
        };
        if self.names.v2.setup.as_ref().is_some_and(|s| s.authority != env.naming_authority)
            || self.doors.is_some() != env.doors.is_some() || self.studio.key != names::studio().key || !names::held_by(&self.names, &self.studio, &self.doors_digest(env), &closed, &env.inst, &self.ledger) {
            return Err("the directory of names, the studio or the doors are not the ledger's".into());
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
                self.ledger.get(k).and_then(Account::as_vk).is_some_and(|v| v.vk == wide(&vk_of(&VkDesc::KernelBounty(*t))) && v.commitment == wide(&short(&com)))
            })
        };
        if !self.kernel_contracts.iter().all(is_kernel) {
            return Err("a kernel contract is not the ledger's".into());
        }
        let is_evm = |(k, e): (&Root, &EvmAccountKept)| {
            self.ledger.get(k).and_then(Account::as_vk).is_some_and(|v| {
                v.vk == wide(&vk_of(&VkDesc::EvmAccount(Box::new(e.terms))))
                    && v.commitment == wide(&short(&e.commitment()))
            })
        };
        if !self.evm_accounts.iter().all(is_evm) {
            return Err("an Ethereum-state account is not the ledger's".into());
        }
        let is = |(k, c): (&Root, &Evolving)| {
            self.ledger.get(k).and_then(Account::as_vk).is_some_and(|v| v.vk == wide(&vk_of(&VkDesc::Agile(Box::new(c.terms.clone())))) && v.commitment == wide(&short(&c.held.commitment())))
        };
        if !self.cells.iter().all(is) {
            return Err("an account with a verifier is not the ledger's".into());
        }
        let is = |(k, a): (&Root, &AgentKept)| {
            self.ledger.get(k).and_then(Account::as_vk).is_some_and(|v| v.vk == wide(&short(&a.terms.digest())) && v.commitment == wide(&short(&a.agent.commitment())))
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

    /// Whoever checks legs of Ethereum-state accounts has their circuits, and the doors as they are now beside those that were open before in this batch ([`draws`]). Its claims are checked once more when it is
    /// whole, and the issuer may have spoken after the first of them. An action itself is held to the doors of its moment ([`Work::act`]).
    fn shown_to(&self, env: &mut Env) {
        for (k, c) in &self.evm_circuits {
            env.world.evm_circuits.entry(*k).or_insert_with(|| c.clone());
        }
        let says = |d: &OpenDoor| (d.era, d.heartbeats.iter().map(|h| h.heartbeat_digest).collect::<Vec<_>>());
        for d in self.open_doors(env) {
            let seen = env.world.doors.entry(d.venue.digest()).or_default();
            if seen.last().is_none_or(|l| says(l) != says(&d)) {
                seen.push(d);
            }
        }
    }

    /// What the directory's account has of the doors.
    pub(crate) fn doors_digest(&self, env: &Env) -> [u8; 32] {
        self.doors.as_ref().zip(env.doors.as_ref()).map_or(doors::NONE, |(d, e)| d.digest(e))
    }

    /// The Solana account at `k`, where `ledger` is the one this state goes with: `None` where nothing is.
    fn image(&self, ledger: &Ledger, k: &[u8; 32]) -> Result<Option<AccountInfoSnapshot>, String> {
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
        let n = self.notes.as_ref().ok_or("no shielded account")?.nullifiers();
        let to = to.min(n.epoch());
        if from < n.start() || from > to {
            return Err(format!("the account's epochs are {} to {}", n.start(), n.epoch()));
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

    /// JSON view of live `VkDesc::EvmAccount` Ethereum-state accounts and the digests of the circuits admitted for them.
    pub fn evm_view(&self) -> Value {
        json!({
            "slot": dec(self.ledger.slot),
            "seq": dec(self.seq),
            "accounts": self.evm_accounts.iter().map(|(k, e)| e.view(k, &self.ledger)).collect::<Vec<_>>(),
            "admittedCircuits": self.evm_circuits.keys().map(hex::encode).collect::<Vec<_>>(),
        })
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
            w.u64(n.nullifiers().epoch());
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
                w.u8(u8::from(*self.pending_flow_clean.get(cm).unwrap_or(&true)));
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
            w.opt(a.draw.as_ref(), |w, d| w.root(d));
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
        w.u32(self.evm_accounts.len() as u32);
        for (k, e) in &self.evm_accounts {
            w.root(k);
            e.write(&mut w);
        }
        w.u32(self.evm_circuits.len() as u32);
        for c in self.evm_circuits.values() {
            w.bytes(c.source_bytes());
        }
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
                        let clean = r.u8()? != 0;
                        Some((cm, clear, clean))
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
                Some(AgentKept { terms, agent, draw: r.opt(BinReader::root)?, last: r.opt(|r| Episode::from_bytes(r.slice(MOST_AGENT)?))? })
            };
            let agents = (0..r.u32()?).map(|_| Some((r.root()?, agent(&mut r)?))).collect::<Option<_>>()?;
            let brain = |r: &mut BinReader<'_>| Brain::load(r.vec(agent::brain::MOST_BRAIN)?, r.vec(agent::brain::MOST_BRAIN)?).ok().map(|b| (b.digest(), Arc::new(b)));
            let brains = (0..r.u32()?).map(|_| brain(&mut r)).collect::<Option<_>>()?;
            let svm = (0..r.u32()?).map(|_| Some((r.fixed()?, Held::read(&mut r)?))).collect::<Option<_>>()?;
            let children = (0..r.u32()?).map(|_| Some((r.u32()?, Kept::read(&mut r)?))).collect::<Option<_>>()?;
            let below = below::Kept::read_all(&mut r)?;
            let contracts = (0..r.u32()?).map(|_| Some((r.root()?, (read_bounty_terms(&mut r)?, read_contract(&mut r)?)))).collect::<Option<_>>()?;
            let kernel_contracts = (0..r.u32()?).map(|_| Some((r.root()?, (read_kernel_bounty_terms(&mut r)?, read_kernel_contract(&mut r)?)))).collect::<Option<_>>()?;
            let evm_accounts = (0..r.u32()?).map(|_| Some((r.root()?, EvmAccountKept::read(&mut r)?))).collect::<Option<_>>()?;
            let evm_circuits = (0..r.u32()?)
                .map(|_| {
                    let raw = r.slice(MOST_EVM_SLCL)?;
                    let c = load_evm_circuit(raw).ok()?;
                    Some((*c.digest50(), Arc::new(c)))
                })
                .collect::<Option<_>>()?;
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
            let seats = Seats { slot_windows, keys: Arc::new(keys), held: Arc::new(held), slabs: Arc::new(slabs), made: made_slabs, given, without, used, steps, fault_bounds, stakes };
            let names = Arc::new(Names::from_bytes(&env.inst, r.slice(MOST)?)?);
            let studio = Arc::new(Studio::from_bytes(r.slice(MOST)?)?);
            let leaves = notes.as_ref().map_or(&[][..], |n| &n.2);
            let doors = r.opt(|r| Doors::from_bytes(env.doors.as_ref()?, r.slice(MOST)?, leaves).map(Arc::new))?;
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
            r.is_empty().then_some((seq, inbox_chain, tip, trail, made, ledger, pool, notes, records, admitted, agents, brains, svm, children, below, contracts, kernel_contracts, evm_accounts, evm_circuits, cells, trades, seats, names, studio, doors, markets))
        };
        let (seq, inbox_chain, tip, trail, made, ledger, (pool, proved_pool), parts, records, admitted, agents, brains, svm, children, below, contracts, kernel_contracts, evm_accounts, evm_circuits, cells, (window, cleared), seats, names, studio, doors, markets) = read().ok_or("not a state")?;
        let mut s = DeskState { seq, inbox_chain, tip, trail, made, ledger, pool, proved_pool, notes: None, leaves: Arc::default(), spent: Arc::default(), records, admitted, agents, brains, svm, children, below, contracts, kernel_contracts, evm_accounts, evm_circuits, cells, window, pending_flow_clean: BTreeMap::new(), opened_notes: BTreeSet::new(), cleared, seats, names, studio, doors, markets };
        if let (Some((epoch, anchors, leaves, spent, pending, reserve, opened)), Some(p)) = (parts, &env.pool) {
            s.opened_notes = opened;
            let mut sh = Shielded::restore(p.shielded, env.inst, p.notes, 0, &leaves, anchors, &spent, epoch)?;
            let mut p_map = BTreeMap::new();
            for (cm, clear, clean) in pending {
                if cm == [0; 32] || !clear.well_formed() || p_map.insert(cm, clear).is_some() {
                    return Err("not a state".into());
                }
                s.pending_flow_clean.insert(cm, clean);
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

impl Entry {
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
}

impl Beside {
    /// The same proof supplies the cancellation lookup and both trials.
    fn read(action: &MempoolAction) -> Result<Self, String> {
        let mut b = Self::default();
        match action {
            MempoolAction::ShieldedExit { spend_wire_hex: x, .. } | MempoolAction::ShieldedTokensOut { spend_wire_hex: x, .. } | MempoolAction::ShieldedRenew { spend_wire_hex: x, .. } => {
                b.spend = Some(Box::new(Spend::from_bytes(&unhex("a spend", x)?).ok_or("not a spend")?));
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

/// What a batch does in public. Its bytes are under the blind batch's `public` digest, which the committee locks.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct PublicPart {
    /// The slot of the ledger that the batch is the block of.
    pub slot: u64,
    /// The number of the first entry it takes from L1's queue.
    #[serde(default)]
    pub inbox: u64,
    /// L1's next entries, each [`Entry::to_bytes`] in hex.
    pub deposits: Vec<String>,
    pub items: Vec<PublicItem>,
    /// Prices of a byte, a bit and the margin, by which blind orders pay.
    pub prices: [u64; 3],
    /// The committee root and epoch key hash that the vault holds from the next batch on, in the batch that closes an epoch.
    /// They are part of the inputs, so the committee that hands over seals them.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rotation: Option<crate::l1::clean::Rotation>,
    /// Members' keys of the epoch that comes, and of this one from who was late: [`encode_registration`](crate::wire::encode_registration) in hex.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub keys: Vec<String>,
    /// Seats that go to somebody else: [`Gift`] in hex.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub seats: Vec<String>,
    /// Members' words of their keys of the slabs of tickets that are to be next ([`SlabKeys`] in hex).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub slabs: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub slot_window: Option<crate::slots::windows::Plan>,
    /// Members' words of their one-time keys for the vault's next epoch ([`NextKey`] in hex).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub step_keys: Vec<String>,
    /// The slab that the maker of this batch gives tickets of, and how far it has come in it: by this the members make the next one in time.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tickets_given: Option<(u32, u32)>,
    /// A seat that sends no key of a ticket: the slab, the ticket and the seat. The slab's further tickets are sealed without that seat, if `silent_words` are enough ([`Seats::drops`]; Lean `SilentSeat.Good`).
    /// Everybody who reads the batch finds the same of that, whatever the seat did since. Without enough words it says nothing.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tickets_without: Option<(u32, u32, u32)>,
    /// The members that this seat did not answer, each with its signature of that ([`tickets::silent_word`]).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub silent_words: Vec<(u32, String)>,
    /// The tables of stakes that its actions write in the instance's book, each with its epoch (`Weights` in hex). Who votes for the batch compares them with L1 first: once
    /// it is locked everybody takes them from here, or two nodes that see L1 at two moments would make two batches of it.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub tables: Vec<(u64, String)>,
    /// The items that are orders of the flow curve and are summed, ascending: two or more, or none.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub flow_items: Vec<u32>,
    /// The tickets whose off-chain envelopes are opened, each as one number ([`tickets::number`]).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub open_tickets: Vec<u64>,
    /// The members' shares of the sum of those orders (`FlowBatchShare::to_bytes` in hex), given once the batch with all that is above was locked ([`Self::inputs`], [`Self::locked`]).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub flow_shares_hex: Vec<String>,
    /// Quorum-certified zero-depth-leak clamped price-only clearing (`ZeroLeakClearingCert::to_bytes` in hex), replacing `flow_shares_hex` in dark clearing mode.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub flow_clearing_hex: Option<String>,
    /// How the orders of the flow curve that clear in this batch are paid ([`FlowPaid::to_bytes`] in hex): two notes each, and the proof. Who makes the batch makes it, from the orders'
    /// capabilities; everybody else checks it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub flow_paid_hex: Option<String>,
    /// What the envelopes of those tickets hold (`SealedPayload::to_bytes` in hex), in their order; nothing for one that holds nothing.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub opened_ggm_hex: Vec<String>,
}

#[cfg(test)]
thread_local! {
    pub(crate) static PUBLIC_READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Same field order and omissions as PublicPart, borrowing the actions
/// kept by a lock, the replay script, or the commitment to that script.
#[derive(Serialize)]
pub(crate) struct PublicView<'a, Items> {
    slot: u64,
    inbox: u64,
    deposits: &'a [String],
    items: Items,
    prices: [u64; 3],
    #[serde(skip_serializing_if = "Option::is_none")]
    rotation: Option<crate::l1::clean::Rotation>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    keys: &'a Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    seats: &'a Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    slabs: &'a Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    slot_window: &'a Option<crate::slots::windows::Plan>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    step_keys: &'a Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    tickets_given: Option<(u32, u32)>,
    #[serde(skip_serializing_if = "Option::is_none")]
    tickets_without: Option<(u32, u32, u32)>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    silent_words: &'a Vec<(u32, String)>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    tables: &'a Vec<(u64, String)>,
    #[serde(skip_serializing_if = "<[u32]>::is_empty")]
    flow_items: &'a [u32],
    #[serde(skip_serializing_if = "Vec::is_empty")]
    open_tickets: &'a Vec<u64>,
    #[serde(skip_serializing_if = "<[String]>::is_empty")]
    pub(crate) flow_shares_hex: &'a [String],
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) flow_clearing_hex: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) flow_paid_hex: Option<&'a str>,
    #[serde(skip_serializing_if = "<[String]>::is_empty")]
    opened_ggm_hex: &'a [String],
}

impl<Items: Serialize> PublicView<'_, Items> {
    pub(crate) fn to_bytes(&self) -> Vec<u8> {
        serde_json::to_vec(self).expect("a public part is JSON")
    }
}

impl PublicPart {
    /// A successor is named only in the last batch of an epoch. Asked before a seat seals inputs, when a batch is made of them and when its script runs again.
    pub(crate) fn check_rotation(&self, env: &Env, seq: u64) -> Result<(), String> {
        let shares = env.seated.as_ref().map_or(&env.shares, |s| &s.shares);
        if let Some(next) = self.rotation {
            let following = seq.checked_add(1).ok_or("batch number exhausted")?;
            if next.committee == [0; 32] || shares.epoch_of(seq) == shares.epoch_of(following) {
                return Err("a committee rotation requires an epoch-closing batch and a nonzero successor".into());
            }
        }
        Ok(())
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        serde_json::to_vec(self).expect("a public part is JSON")
    }

    pub fn from_bytes(b: &[u8]) -> Result<Self, String> {
        #[cfg(test)]
        PUBLIC_READS.set(PUBLIC_READS.get() + 1);
        serde_json::from_slice(b).map_err(|e| format!("a public part: {e}"))
    }

    pub fn digest(bytes: &[u8]) -> Digest {
        digest50_framed(b"solana-squared.public-part/v1", &[bytes])
    }

    /// The digest that a batch names of the public part `bytes`: of its inputs, which the committee locks. What the lock opens of them comes after, and is beside them ([`crate::inputs`]).
    pub fn locked(bytes: &[u8]) -> Result<Digest, String> {
        let p = Self::from_bytes(bytes)?;
        Ok(Self::digest(&p.locked_bytes(bytes)))
    }

    /// Preserve the original bytes until something opens. Afterwards the lock
    /// names the canonical projection without the openings.
    pub(crate) fn locked_bytes<'a>(&self, bytes: &'a [u8]) -> std::borrow::Cow<'a, [u8]> {
        if self.opens() || self.flow_paid_hex.is_some() { self.inputs().into() } else { bytes.into() }
    }

    /// The orders that it sums, by their escrow notes.
    pub fn summed(&self) -> Vec<Hash> {
        self.flow_items.iter().filter_map(|i| intent_of(&self.items.get(*i as usize)?.action)).collect()
    }

    /// Whether it has something sealed, which the batch's lock opens.
    pub fn sealed(&self) -> bool {
        !self.flow_items.is_empty() || !self.open_tickets.is_empty()
    }

    /// Whether it opens something of its inputs.
    pub fn opens(&self) -> bool {
        !self.flow_shares_hex.is_empty() || self.flow_clearing_hex.is_some() || !self.opened_ggm_hex.is_empty()
    }

    /// All that the batch takes in, without what was opened of it and what follows from that: the bytes that the committee locks ([`crate::inputs`]).
    pub fn inputs(&self) -> Vec<u8> {
        let mut view = self.with_items(&self.items);
        view.flow_shares_hex = &[];
        view.flow_clearing_hex = None;
        view.flow_paid_hex = None;
        view.opened_ggm_hex = &[];
        view.to_bytes()
    }

    pub(crate) fn with_items<Items>(&self, items: Items) -> PublicView<'_, Items> {
        let Self {
            slot, inbox, deposits, items: _, prices, rotation, keys, seats, slabs, slot_window, step_keys, tickets_given, tickets_without, silent_words, tables, flow_items, open_tickets,
            flow_shares_hex, flow_clearing_hex, flow_paid_hex, opened_ggm_hex,
        } = self;
        PublicView {
            slot: *slot, inbox: *inbox, deposits, items, prices: *prices, rotation: *rotation, keys, seats, slabs, slot_window, step_keys,
            tickets_given: *tickets_given, tickets_without: *tickets_without, silent_words, tables, flow_items, open_tickets, flow_shares_hex, flow_clearing_hex: flow_clearing_hex.as_deref(), flow_paid_hex: flow_paid_hex.as_deref(), opened_ggm_hex,
        }
    }

    /// Only off-chain items can spend the roster's single-use tickets.
    pub fn envelopes(&self) -> Result<Vec<SingleUseTicketEnvelope>, String> {
        Ok(self.items.iter().filter_map(|i| envelope_of(&i.action)).collect())
    }

    pub fn entries(&self) -> Result<Vec<Entry>, String> {
        self.deposits.iter().map(|d| Entry::from_bytes(&unhex("an entry", d)?).ok_or("an entry cut short".into())).collect()
    }

    pub fn tables(&self) -> Result<BTreeMap<u64, Weights>, String> {
        self.tables.iter().map(|(e, t)| Ok((*e, Weights::from_bytes(&unhex("a table of stakes", t)?).ok_or("not a table of stakes")?))).collect()
    }

    fn prices(&self) -> Prices {
        let [byte, bit, margin] = self.prices;
        Prices { byte, bit, margin }
    }
}

// --- Blind orders ---

/// Lamports a sealed order pays: its bytes and the trace bits it asks for, a margin and the tip.
pub fn blind_fee(prices: &Prices, ciphertext: usize, bits: u64, tip: u64) -> Option<u64> {
    sealed_fee(prices, ciphertext, bits, tip).filter(|n| *n < LIMIT)
}

/// An order of a locked batch, opened.
#[derive(Clone, Debug)]
pub struct Unsealed {
    pub order: SealedOrder,
    /// `None`: what was sealed is no payload.
    pub holds: Option<Payload>,
    /// Nothing makes its ciphertext, and the batch's key set was published to show it: it pays for that.
    pub void: bool,
}

/// Meter only placements and paid reservations. The quote rounds each
/// request independently, just as it did when its payer signed.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FeeMeter {
    /// Fees retained from earlier batches after any opening draw, before
    /// deposits or public and sealed actions contribute to this batch.
    pub opening_fees: u64,
    pub usage: Usage,
    pub data: u64,
    pub proving: u64,
    pub void_cost: u64,
    pub refunds: BTreeMap<[u8; 32], u64>,
}

impl FeeMeter {
    fn add(&mut self, prices: &Prices, usage: Usage) -> Result<(), String> {
        let q = quote(prices, &usage, 0).ok_or("fee quote overflow")?;
        self.usage.bytes = self.usage.bytes.checked_add(usage.bytes).ok_or("batch size overflow")?;
        self.usage.bits = self.usage.bits.checked_add(usage.bits).ok_or("batch trace overflow")?;
        self.data = self.data.checked_add(q.data).ok_or("data quote overflow")?;
        self.proving = self.proving.checked_add(q.proving).ok_or("proving quote overflow")?;
        Ok(())
    }

    fn blind(&mut self, prices: &Prices, key_set: u64, blind: &[Unsealed], paid: &[bool]) -> Result<(), String> {
        use panzk_zkvm::solana_squared::slot_encrypt::{Entry, settle_entries};
        let mut spoilers = BTreeMap::new();
        for (b, _) in blind.iter().zip(paid).filter(|(_, ok)| **ok) {
            let o = &b.order;
            self.add(prices, Usage { bytes: o.ciphertext.len() as u64 + 256, bits: o.bits })?;
            // An opened order used the smaller signature. Its entire reserve
            // stayed with it, even when the transaction itself was refused.
            if b.void && o.void.is_some() && spoilers.insert(o.ticket, o.payer).is_some() {
                return Err("duplicate void ticket".into());
            }
        }
        if !spoilers.is_empty() {
            self.void_cost = prices.byte.checked_mul(key_set).ok_or("key set cost overflow")?;
            let entries = spoilers.keys().map(|&ticket| Entry::Void { ticket }).collect::<Vec<_>>();
            // Each void leg authorized the whole reserve. Return its excess
            // over its share of the one published key set through the Till.
            for (ticket, part) in settle_entries(&entries, self.void_cost, self.void_cost) {
                let refund = self.refunds.entry(spoilers[&ticket]).or_default();
                *refund = refund.checked_add(part.refunded).ok_or("void refund overflow")?;
            }
        }
        Ok(())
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
    // Survives the isolated trial, but never enters DeskState or an assembled batch.
    batches: evm_vk_account::BatchMemo,
    history: DraftHistory,
    pub(crate) batch: Batch,
    /// What shows each claim of `batch`, in their order. A place is empty where the proof is its maker's alone and this node makes the batch again without it: a pool's or a book's of the orders it took.
    /// So the maker and the members have as many places, and whatever is a function of them is the same at both.
    proofs: Vec<Option<Proof>>,
    pub(crate) state: DeskState,
    /// The accounts that went home, as they left.
    gone: Vec<([u8; 32], Held)>,
    /// Previous images of Solana accounts touched by the current trial, in write order.
    svm_undo: Vec<([u8; 32], Option<Held>)>,
    /// Names registered, letters left, and pieces minted and moved.
    book: names::Book,
    /// The first signature that was not of what it came with, for whoever is told that the ledger refuses it.
    unsigned: Option<String>,
}

/// With whom the grains cross that a batch's orders of the flow curve do not have of each other.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FlowWay {
    Pool,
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
    let (MempoolAction::FlowCurveOrder { spend_wire_hex: x, .. } | MempoolAction::ShieldedExit { spend_wire_hex: x, .. } | MempoolAction::ShieldedTokensOut { spend_wire_hex: x, .. } | MempoolAction::ShieldedRenew { spend_wire_hex: x, .. }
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
    clean: bool,
}

/// What an action does in a draft once that takes it.
enum Step {
    FlowSwap(FlowSwap),
    GgEnvelope(SingleUseTicketEnvelope),
    /// An intent of the window that is good no more, and why.
    Lost(String),
    Trade(Trade),
    /// An order for the pool of one-time keys.
    Order(Asked),
    /// An order of a hall, with the accounts that it moves.
    Venue(markets::Trade, Vec<Root>),
    /// Already committed to the draft after the last check. What its sender is told, and which intent it takes back.
    Moves { told: Value, back: Option<usize> },
}

struct Trade {
    item: Option<usize>,
    owner: Root,
    signer: [u8; 32],
    order: Order,
    signature: [u8; 64],
}

/// An order for the pool whose orders a batch's proof takes in, before anybody knows what it is paid.
struct Asked {
    item: Option<usize>,
    order: orders::Filled,
}

/// Bytes of a batch's actions, as the public part has them. The public part goes in hex in one message to each member with what the batch's receiver needs beside it
/// ([`crate::net::MAX_PEER_BODY`]), and in one record of the sequencer's log. An improvement of a contract is the largest action, with 8 MiB.
pub const MOST_ITEMS: usize = 16 << 20;

pub struct Draft {
    w: Work,
    opening_fees: u64,
    deposits: Vec<Deposit>,
    swaps: flow_orders::Orders<FlowSwap>,
    /// Draft positions, after refused items have been skipped.
    last_flow: Option<(usize, Intent)>,
    paid_flow: BTreeSet<usize>,
    opened_unpaid: BTreeSet<usize>,
    /// How this draft paid the orders of the flow curve, where it was not told ([`PublicPart::flow_paid_hex`]).
    flow_paid: Option<Vec<u8>>,
    /// Whether the orders whose sum was opened are to be paid, and are not by the one clearing that the sum, the state and the reserve make ([`amm::flow_route`]).
    flow_owed: bool,
    offered_tickets: BTreeSet<(u32, u32)>,
    spent_ggm_serials: BTreeSet<(u64, u32, [u8; 32])>,
    /// The intents that were offered to this batch, those it refused as well.
    named: BTreeSet<Hash>,
    trades: Vec<Trade>,
    /// Those with the pool of one-time keys.
    orders: Vec<Asked>,
    /// Those with the other venues.
    venues: Vec<markets::Trade>,
    /// Whether the batch goes on without anybody's action: it resolved a batch of the hall, or an order there waits.
    goes_on: bool,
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
        let (proofs, gone) = (self.proofs.len(), self.gone.len());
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
            (self.state, self.history, self.book, self.unsigned) = (state, history, book, unsigned);
            self.proofs.truncate(proofs);
            self.gone.truncate(gone);
        } else {
            self.svm_undo.clear();
        }
        result
    }

    /// Append in place under the batch's checkpoint. Swap the batch back into Work
    /// while the action runs so even a partial write is covered by the checkpoint.
    fn try_append<R>(&mut self, f: impl FnOnce(&mut Self) -> Result<R, String>) -> Result<R, String> {
        let mut batch = Batch::new(*self.batch.instance(), self.batch.ledger());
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
    fn isolated<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        let alone = Batch::new(*self.batch.instance(), self.batch.ledger());
        let batch = std::mem::replace(&mut self.batch, alone);
        let (proofs, gone, unsigned) = (std::mem::take(&mut self.proofs), std::mem::take(&mut self.gone), self.unsigned.take());
        let result = self.with_state(|w| Err::<(), _>(f(w))).unwrap_err();
        (self.batch, self.proofs, self.gone, self.unsigned) = (batch, proofs, gone, unsigned);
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
        self.proofs.extend(proofs);
        if self.proofs.len() != self.batch.claims().len() {
            return Err(format!("{} proof slots for {} claims", self.proofs.len(), self.batch.claims().len()));
        }
        Ok(())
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
        let chain = env.solana.as_ref().ok_or("this network runs no Solana programs")?;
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
            aside.marks.extend(self.state.svm.get(&k).map(|h| (k, h.mark)));
        }
        let (t, proof, did) = solana_run(chain, message.to_vec(), signatures, before, &aside, legs)?;
        enter(&mut self.batch, &t).map_err(why)?;
        self.proofs.push(Some(proof));
        for a in did.after {
            match did.marks.get(&a.pubkey) {
                Some(mark) => self.update_svm(a.pubkey, Some(Held { owner: a.owner, data: a.data, mark: *mark })),
                None if a.owner == SYSTEM_PROGRAM_ID && a.data.is_empty() => self.update_svm(a.pubkey, None),
                None => return Err("an account with data that did not come down".into()),
            }
        }
        self.gone.extend(did.gone.into_iter().map(|(mark, a)| (a.pubkey, Held { owner: a.owner, data: a.data, mark })));
        Ok(())
    }

    /// What shows that the call of `lamports` for `to` with this message does not run here; `None` where it does.
    fn stays_out(&self, env: &Env, to: &Root, lamports: u64, message: &[u8]) -> Option<StuckProof> {
        let ledger = self.batch.ledger();
        let named = env.solana.as_ref().and_then(|c| ledger_accounts(c, message, &[]).ok()).unwrap_or_default();
        // An account of a key among them has no image, and is why the message does not run.
        let before: Vec<_> = named.iter().filter_map(|k| self.state.image(ledger, k).ok().flatten()).collect();
        let marks = named.iter().filter_map(|k| Some((*k, self.state.svm.get(k)?.mark))).collect();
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
                if message_salt(brings) != d.what {
                    return Err("another message than the entry's".into());
                }
                let paid = Some((address_of(&to), d.amount));
                let run = |env: &Env, w: &mut Work| w.message(env, brings, vec![], paid, |b, t| b.call(to, d.amount, back, t));
                if let Err(e) = tried(env, self, run) {
                    let p = self.stays_out(env, &to, d.amount, brings).ok_or_else(|| format!("entry {index} runs on L1 and not here: {e}"))?;
                    self.batch.bounce(to, d.amount, back, d.what).map_err(why)?;
                    self.proofs.push(Some(Proof::Stuck(Box::new(p))));
                }
            }
            ACCOUNT => {
                let h = e.held(index).ok_or("another account than the entry's")?;
                // L1 lets the accounts of this ledger's programs come and no others, and here one of any program is let in where there is room.
                match self.batch.arrive(to, d.amount, back, d.what) {
                    Ok(()) => drop(self.state.svm.insert(address_of(&to), h)),
                    Err(StepError::Place) => {
                        let p = taken(self.batch.ledger(), &to, d.amount, &d.what).ok_or("a place that is taken by nothing")?;
                        self.batch.send_back(to, d.amount, back, d.what).map_err(why)?;
                        self.proofs.push(Some(Proof::Stuck(Box::new(p))));
                    }
                    Err(e) => return Err(why(e)),
                }
            }
            KIND_SEAL => {
                e.epoch_digest().ok_or("another payload than the inbox record commits")?;
                // Even a zero-value forced message consumes one inbox position.
                self.batch.deposit_back(to, d.amount, back).map_err(why)?;
                if is_forced(brings) {
                    let slot = self.slot();
                    self.book.ordered(&mut self.state.names, brings, index, slot, env.of.profile, (to, d.amount));
                }
            }
            _ if !brings.is_empty() => return Err("lamports that bring something".into()),
            _ => self.batch.deposit_back(to, d.amount, back).map_err(why)?,
        }
        Ok(())
    }

    /// Take the shielded account after a leg, and the notes and records that the leg made. `clean` is whether a gated pool may take them: what a spend that showed nothing makes is not
    /// ([`Self::passes`]).
    pub(crate) fn notes_made(&mut self, env: &Env, after: Shielded, made: impl IntoIterator<Item = Hash>, records: Vec<ShieldedRecordWire>, clean: bool) {
        let leaves = &mut Arc::make_mut(&mut self.history.added).leaves;
        let start = leaves.len();
        let from = self.state.leaves.len() + start;
        leaves.extend(made);
        let made = &leaves[start..];
        if let Some((d, e)) = self.state.doors.as_mut().zip(env.doors.as_ref()) {
            self.book.notes(d, e, from as u64, made, clean);
        }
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

    /// Whether the notes that `spend` makes are clean, by its admission ([`Doors::passes`]).
    pub(crate) fn passes(&self, env: &Env, spend: &Spend, admission: Option<&str>, trades: bool) -> Result<bool, String> {
        self.state.doors.as_ref().zip(env.doors.as_ref()).map_or(Ok(true), |(d, e)| d.passes(e, spend, admission, trades))
    }

    /// Whether the note that `merged` makes is clean, by its admission ([`Doors::passes_merge`]).
    pub(crate) fn passes_merge(&self, env: &Env, merged: &Consolidation, admission: Option<&str>) -> Result<bool, String> {
        self.state.doors.as_ref().zip(env.doors.as_ref()).map_or(Ok(true), |(d, e)| d.passes_merge(e, merged, admission))
    }

    pub(crate) fn spent(&mut self, key: &ShieldedKey, nfs: impl IntoIterator<Item = Hash>) {
        let epoch = key.epoch(self.slot());
        self.history.spend(nfs, epoch);
    }

    fn is_spent(&self, nf: &Hash) -> bool {
        self.history.contains(&self.state.spent, nf)
    }

    /// Run one action. `prove` is whether the proposer's own proofs are wanted.
    fn land(&mut self, env: &Env, note: &PaidNote, fee: u64, record: &Option<ShieldedRecordWire>, memo: Hash, salt: Root,
            escrow: Option<(&names::v2::Lock, Root)>) -> Result<Value, String> {
        let (mut b, n) = note_box(env, note, fee, memo)?;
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
        if let Some((lock, _)) = escrow {
            let invoice = lock.invoice(&self.state.names.dir.directory_scope(), b.notes)?;
            if b.memo != lock.memo || b != (NoteBox { memo: lock.memo, ..invoice }) {
                return Err("the payout differs from the locked note".into());
            }
            b = invoice;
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
        if let Some((_, prior)) = escrow {
            let pool = vk_account(self.batch.ledger(), &b.notes)?;
            let before = narrow(&pool.commitment).ok_or("invalid pool commitment")?;
            if before != m.leg.before.commitment() {
                return Err("payout from another pool state".into());
            }
            self.book.bind_payout(prior, &self.state.names.v2, &b, nonce, pool.nonce, before, m.after.commitment(), &tx)?;
        }
        self.notes_made(env, m.after, [b.note], record.iter().cloned().collect(), true);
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
                self.notes_made(env, m.after, [t.refund], record.cloned().into_iter().collect(), true);
                self.run(&Transaction { salt, legs, fee: t.fee, ..Transaction::default() }, vec![Proof::ReverseOrder(Box::new(l)), Proof::Shielded(Box::new(m.leg))])?;
                Ok(json!({ "commitment": hex::encode(t.refund), "lamports": dec(n) }))
            }
        }
    }

    fn onboard(&mut self, env: &Env, payload: &[u8]) -> Result<Value, String> {
        use names::v2::Op;
        let scope = self.state.names.dir.directory_scope();
        let notes = env.pool.as_ref().ok_or("no shielded pool")?.notes;
        match Op::decode(payload)? {
            Op::Lock { lock, .. } => {
                let b = lock.invoice(&scope, notes)?;
                let amount = b.takes().filter(|n| (*n as u64) < LIMIT).ok_or("invalid note amount")?;
                if self.batch.ledger().get(&b.address()).map_or(0, |a| net(&a.holds(), NATIVE)) < i128::from(amount) {
                    return Err("unfunded pre-onboarding invoice".into());
                }
            }
            Op::Approve { .. } | Op::Graduate { .. } | Op::Refund { .. } => {}
            _ => return Err("expected an onboarding action".into()),
        }
        let slot = self.slot();
        let prior = self.state.names.v2.action_root();
        let Some((lock, discovery)) = self.book.v2(&mut self.state.names, &env.naming_authority, slot, payload, None)? else {
            return Ok(Value::Null);
        };
        let at = lock.invoice(&scope, notes)?.address();
        let nonce = self.batch.ledger().get(&at).and_then(Account::as_vk).map_or(0, |a| a.nonce);
        let salt = amm::shield_salt(&[lock.note.note()?], nonce);
        self.land(env, &lock.note, 0, &Some(discovery), lock.memo, salt, Some((&lock, prior)))
    }

    fn act(&mut self, env: &Env, action: &MempoolAction, beside: Beside) -> Result<Value, String> {
        let none = Ok(Value::Null);
        // Everybody has that account's keys: its state is a batch's to make, and nobody's to sign for.
        if touches(env, action).iter().any(is_names) {
            return Err("the directory's account is nobody's to move".into());
        }
        match action {
            MempoolAction::CreateAccount { vk, commitment, number, signer_pubkey_hex } => {
                if let Some(pk) = signer_pubkey_hex {
                    if vk_of(&VkDesc::Signer(decode_hex_exact("signer_pubkey_hex", pk)?)) != *vk {
                        return Err("the key is not the signer's".into());
                    }
                }
                self.register(*vk);
                let key = self.batch.create(*vk, None, *commitment, *number).map_err(why)?;
                Ok(json!({ "address_hex": hex::encode(address_of(&key)) }))
            }
            MempoolAction::LandNote { note, fee, record, memo, salt } => self.land(env, note, *fee, record, *memo, *salt, None),
            MempoolAction::ReverseOrderFund { terms_hex, salt, pays, fee } => self.reverse_fund(env, reverse_terms(terms_hex)?, *salt, pays, *fee),
            MempoolAction::ReverseOrderSettle { leg_hex, refund, record } => self.reverse_settle(env, reverse_leg(leg_hex)?, refund.as_ref(), record.as_ref()),
            MempoolAction::TransferOrExit { .. } => self.transfer(action).map(|()| Value::Null),
            MempoolAction::ChangeKey { account, next, auth_hex, then } => {
                let by = Signature::from_bytes(&unhex("a signature", auth_hex)?).ok_or("not a one-time signature")?;
                if vk_account(self.batch.ledger(), account)?.floor.is_some() {
                    return Err("an account with a floor changes its key by what its floor asks".into());
                }
                if !self.batch.may_change(account, next, by.nonce) {
                    return Err(TAKEN.into());
                }
                self.batch.change_key(*account, *next, by).map_err(why)?;
                match then.as_deref() {
                    None => none,
                    // The kinds that run as they come. What waits for the batch's end is signed for an account as it was.
                    Some(
                        a @ (MempoolAction::ChangeKey { .. } | MempoolAction::CreateAccount { .. } | MempoolAction::TransferOrExit { .. } | MempoolAction::AgentMove { .. } | MempoolAction::AgileMove { .. }
                        | MempoolAction::BountyFund { .. } | MempoolAction::BountyImprove { .. }
                        | MempoolAction::KernelBountyFund { .. } | MempoolAction::KernelBountyImprove { .. }
                        | MempoolAction::Shield { .. }),
                    ) => self.act(env, a, beside),
                    Some(_) => Err("this does not go in one action with a change of key: send the change first".into()),
                }
            }
            MempoolAction::AcrossInstances { salt, legs, fee } => {
                let mut proofs = Vec::new();
                let mut steps = Vec::with_capacity(legs.len());
                for l in legs {
                    let auth = match &l.shown {
                        AcrossProof::OneTime(s) => authority(s, None)?.0,
                        AcrossProof::Proven(_) => {
                            if !env.proved || env.code_below().is_err() {
                                return Err("the vault takes no program proofs".into());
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
                            proofs.push(l.proof()?);
                            Auth::Claimed
                        }
                        AcrossProof::Mosaic(_) if !env.venues => return Err("the vault has no Mosaic venue key".into()),
                        _ => {
                            proofs.push(l.proof()?);
                            Auth::Claimed
                        }
                    };
                    let moves = Moves { lamports: l.lamports, asset: l.asset, amount: l.amount };
                    steps.push(StepLeg { key: l.account, commitment: l.commitment, moves, auth });
                }
                self.run(&Transaction { salt: *salt, legs: steps, fee: *fee, ..Transaction::default() }, proofs).map(|()| Value::Null)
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
                self.notes_made(env, m.after, cms.clone(), records.clone(), true);
                self.run(&Transaction { salt, legs, fee: *fee, ..Transaction::default() }, shown.into_iter().chain([Proof::Shielded(Box::new(m.leg))]).collect())?;
                Ok(json!({ "commitments": cms.iter().map(hex::encode).collect::<Vec<_>>() }))
            }
            MempoolAction::FlowSelfSettle { escrow_cm_hex, money_record, goods_record, proof_hex } => {
                let p = env.pool.as_ref().ok_or("no shielded account")?;
                let notes = self.state.notes.clone().ok_or("no shielded account")?;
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
                let terms = SelfTerms {
                    venue: amm::flow_venue(&p.shielded),
                    money: amm::note_asset(NATIVE),
                    goods: amm::note_asset(p.shielded.asset),
                    clear,
                };
                env.checked(|| terms.check_for(&[escrow_cm, money_cm, goods_cm], &flow_self_settle_binding(&notes.scope()), env.profile(), &proof, p.shielded.on_l1()))?;
                let salt = [vk_account(self.batch.ledger(), &p.notes)?.nonce, SELF_SETTLE_SALT, 0, 0];
                let m = notes.self_settled(FlowSelfSettle { escrow_cm, notes: [money_cm, goods_cm], amounts, proof, salt }, self.slot())?;
                let clean = self.state.pending_flow_clean.remove(&escrow_cm).unwrap_or(true);
                let legs = vec![leg(p.notes, m.after.commitment(), 0, (p.shielded.asset, 0), Auth::Claimed)];
                self.notes_made(env, m.after, [money_cm, goods_cm], vec![money_record.clone(), goods_record.clone()], clean);
                self.run(&Transaction { salt, legs, ..Transaction::default() }, vec![Proof::Shielded(Box::new(m.leg))])?;
                Ok(json!({ "escrow_cm": hex::encode(escrow_cm), "money": hex::encode(money_cm), "goods": hex::encode(goods_cm) }))
            }
            MempoolAction::ShieldedRenew { kept, admission_hex, .. } => {
                let p = env.pool.as_ref().ok_or("no shielded account")?;
                let spend = *beside.spend.ok_or("not a spend")?;
                let notes = self.state.notes.as_deref().ok_or("no shielded account")?;
                recorded(Some(kept), &spend.made[0])?;
                fresh(env, self, notes, &spend, 0, &renew_binding(&notes.scope()))?;
                let clean = self.passes(env, &spend, admission_hex.as_deref(), false)?;
                let salt = [vk_account(self.batch.ledger(), &p.notes)?.nonce, RENEW_SALT, 0, 0];
                let (made, nfs) = (spend.made, spend.nullifiers);
                let m = notes.renewed(spend, salt, self.slot())?;
                let legs = vec![leg(p.notes, m.after.commitment(), 0, (p.shielded.asset, 0), Auth::Claimed)];
                self.notes_made(env, m.after, made, vec![kept.clone()], clean);
                self.spent(&p.shielded, nfs);
                self.run(&Transaction { salt, legs, ..Transaction::default() }, vec![Proof::Shielded(Box::new(m.leg))])?;
                Ok(json!({ "commitment": hex::encode(made[0]) }))
            }
            MempoolAction::ShieldedConsolidate { kept, admission_hex, .. } => {
                let p = env.pool.as_ref().ok_or("no shielded account")?;
                let consolidation = *beside.merge.ok_or("not a consolidation")?;
                let notes = self.state.notes.as_deref().ok_or("no shielded account")?;
                recorded(Some(kept), &consolidation.out_cm)?;
                fresh_consolidate(env, self, notes, &consolidation, &consolidate_binding(&notes.scope()))?;
                let clean = self.passes_merge(env, &consolidation, admission_hex.as_deref())?;
                let salt = [vk_account(self.batch.ledger(), &p.notes)?.nonce, CONSOLIDATE_SALT, 0, 0];
                let out_cm = consolidation.out_cm;
                let nfs = consolidation.active_nullifiers();
                let m = notes.consolidated(consolidation, salt, self.slot())?;
                let legs = vec![leg(p.notes, m.after.commitment(), 0, (p.shielded.asset, 0), Auth::Claimed)];
                self.notes_made(env, m.after, [out_cm], vec![kept.clone()], clean);
                self.spent(&p.shielded, nfs);
                self.run(&Transaction { salt, legs, ..Transaction::default() }, vec![Proof::Shielded(Box::new(m.leg))])?;
                Ok(json!({ "commitment": hex::encode(out_cm) }))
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
            MempoolAction::ShieldedTokensOut { salt, mint_hex, decimals, amount, to_hex, change, admission_hex, .. } => {
                let p = env.pool.as_ref().ok_or("no shielded account")?;
                let (exit, asset) = tokens_up(mint_hex, *decimals, *amount, to_hex)?;
                if asset != p.shielded.asset {
                    return Err("the shielded account has no notes of this mint".into());
                }
                let spend = *beside.spend.ok_or("not a spend")?;
                let notes = self.state.notes.as_deref().ok_or("no shielded account")?;
                recorded(change.as_ref(), &spend.made[0])?;
                let tx = tx_of(salt, &[exit], std::iter::once(p.notes));
                fresh_of(env, self, notes, &spend, (asset, *amount), &panzk_zkvm::solana_squared::shielded_note::pay_binding(&notes.scope(), &tx, *amount))?;
                let clean = self.passes(env, &spend, admission_hex.as_deref(), false)?;
                let (made, nfs) = (spend.made, spend.nullifiers);
                let m = notes.paid_right(spend, *amount, *salt, Opening { exits: vec![exit], keys: vec![p.notes] }, self.slot())?;
                let legs = vec![leg(p.notes, m.after.commitment(), m.moved[0], (asset, m.moved[1]), Auth::Claimed)];
                self.notes_made(env, m.after, made, change.iter().cloned().collect(), clean);
                self.spent(&p.shielded, nfs);
                self.run(&Transaction { salt: *salt, legs, exits: vec![exit], ..Transaction::default() }, vec![Proof::Shielded(Box::new(m.leg))])?;
                Ok(json!({ "commitments": made.map(hex::encode) }))
            }
            MempoolAction::ShieldedExit { to_hex, lamports, fee, change, admission_hex, .. } => {
                let p = env.pool.as_ref().ok_or("no shielded account")?;
                let (to, spend) = (decode_hex_exact::<32>("to_hex", to_hex)?, *beside.spend.ok_or("not a spend")?);
                let out = lamports.checked_add(*fee).filter(|n| *n < LIMIT && *lamports != 0).ok_or("an amount")?;
                let notes = self.state.notes.as_deref().ok_or("no shielded account")?;
                recorded(change.as_ref(), &spend.made[0])?;
                fresh(env, self, notes, &spend, out, &exit_binding(&notes.scope(), &key_of(&to), *lamports, *fee))?;
                let clean = self.passes(env, &spend, admission_hex.as_deref(), false)?;
                let salt = [vk_account(self.batch.ledger(), &p.notes)?.nonce, EXIT_SALT, 0, 0];
                let (made, nfs) = (spend.made, spend.nullifiers);
                let m = notes.exited(spend, key_of(&to), *lamports, *fee, salt, self.slot())?;
                let legs = vec![leg(p.notes, m.after.commitment(), m.moved[0], (p.shielded.asset, m.moved[1]), Auth::Claimed)];
                self.notes_made(env, m.after, made, change.iter().cloned().collect(), clean);
                self.spent(&p.shielded, nfs);
                let t = Transaction { salt, legs, exits: vec![Crossing::value(key_of(&to), *lamports)], fee: *fee, writes: vec![] };
                self.run(&t, vec![Proof::Shielded(Box::new(m.leg))])?;
                Ok(json!({ "lamports": dec(*lamports), "seq": dec(self.state.seq) }))
            }
            MempoolAction::PrivateL3Settle { child_account, funder_account, funder_auth_hex, funder_signer_pubkey_hex, private_leg_wire_hex } => {
                let raw = unhex("a private leg", private_leg_wire_hex)?;
                let Some(Proof::PrivateStep(l)) = read_claim_proof(&mut BinReader::new(&raw)) else { return Err("not a private child's leg".into()) };
                let auth = funder_auth_hex.as_deref().map(|a| authority(a, funder_signer_pubkey_hex.as_deref())).transpose()?;
                self.private(env, *child_account, funder_account.zip(auth), *l).map(|()| Value::Null)
            }
            MempoolAction::SettleChild { child, above, arrivals, calls, batch_hex } => self.settle_child(env, *child, above, arrivals, calls, batch_hex).map(|()| Value::Null),
            MempoolAction::SettleBelow(s) => self.settle_below(env, s),
            MempoolAction::TreasuryCreate { owner_pubkey_hex, floor_hex, circuit_code_hex, statement_words, zolean_cert_hex } => {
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
                let raw = unhex("a kernel contract's terms", terms_hex)?;
                let mut r = BinReader::new(&raw);
                let terms = read_kernel_bounty_terms(&mut r).filter(|_| r.is_empty()).ok_or("not a kernel contract's terms")?;
                if !terms.fits() {
                    return Err("invalid kernel bounty terms".into());
                }
                let first = KernelContract::new(unhex("slbc_hex", slbc_hex)?, unhex("slrn_hex", slrn_hex)?);
                first.direct(&terms)?;
                let (desc, floor) = (VkDesc::KernelBounty(terms), short(&terms.floor_digest()));
                let vk = vk_of(&desc);
                self.register(vk);
                let key = self.batch.create(vk, Some(floor), short(&first.commitment(&terms)?), 0).map_err(why)?;
                self.proofs.push(Some(Proof::Floor { desc, admission: None }));
                self.state.kernel_contracts.insert(key, (terms, first));
                Ok(json!({ "address_hex": hex::encode(address_of(&key)) }))
            }
            MempoolAction::KernelBountyFund { address_hex, salt, principal, bounty, fee, from, from_new_commitment, auth_hex, signer_pubkey_hex } => {
                let gone = principal.checked_add(*bounty).and_then(|n| n.checked_add(*fee)).ok_or("an amount")?;
                let (auth, shown) = authority(auth_hex, signer_pubkey_hex.as_deref())?;
                let (theirs, proof, _) = self.kernel_contract(address_hex, KernelMove::Fund { principal: *principal, bounty: *bounty }, *salt, KernelPayout::Above, None)?;
                let legs = vec![leg(*from, *from_new_commitment, -signed(gone)?, (NATIVE, 0), auth), theirs];
                self.run(&Transaction { salt: *salt, legs, fee: *fee, ..Transaction::default() }, shown.into_iter().chain([proof]).collect())?;
                none
            }
            MempoolAction::KernelBountyPay { address_hex, to_hex, lamports, signature_hex } => {
                let key = key_of(&decode_hex_exact("address_hex", address_hex)?);
                let salt = [vk_account(self.batch.ledger(), &key)?.nonce, 0, 0, 0];
                let sig = decode_hex_exact("signature_hex", signature_hex)?;
                let (theirs, proof, _) = self.kernel_contract(address_hex, KernelMove::Pay { lamports: *lamports }, salt, KernelPayout::Above, Some(sig))?;
                let exits = vec![Crossing::value(key_of(&decode_hex_exact("to_hex", to_hex)?), *lamports)];
                self.run(&Transaction { salt, legs: vec![theirs], exits, ..Transaction::default() }, vec![proof])?;
                none
            }
            MempoolAction::KernelBountyRefund { address_hex, to_hex, lamports, signature_hex } => {
                let key = key_of(&decode_hex_exact("address_hex", address_hex)?);
                let salt = [vk_account(self.batch.ledger(), &key)?.nonce, 0, 0, 0];
                let sig = decode_hex_exact("signature_hex", signature_hex)?;
                let (theirs, proof, _) = self.kernel_contract(address_hex, KernelMove::Refund { lamports: *lamports }, salt, KernelPayout::Above, Some(sig))?;
                let exits = vec![Crossing::value(key_of(&decode_hex_exact("to_hex", to_hex)?), *lamports)];
                self.run(&Transaction { salt, legs: vec![theirs], exits, ..Transaction::default() }, vec![proof])?;
                none
            }
            MempoolAction::KernelBountyImprove { address_hex, salt, slbc_hex, slrn_hex, certificate_hex, finder_hex, to, to_new_commitment, auth_hex, signer_pubkey_hex } => {
                let finder = decode_hex_exact("finder_hex", finder_hex)?;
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
            MempoolAction::EvmAccountCreate { .. } | MempoolAction::EvmAccountStep { .. } if env.claimless => {
                Err("a registered EVM account requires a circuit and a recursive program proof".into())
            }
            MempoolAction::EvmAccountCreate { terms_hex, initial_supply_hex, initial_root_hex, circuit_slcl_hex, number } => {
                let terms = evm_vk_account::Terms::from_bytes(&unhex("terms_hex", terms_hex)?).ok_or("not valid EVM account terms")?;
                terms.law().ok_or("nothing is proved of this token's code")?;
                let mut admitted_digest: Option<Digest> = None;
                if let Some(slcl_hex) = circuit_slcl_hex {
                    if self.state.evm_circuits.len() >= MOST_EVM_CIRCUITS {
                        return Err("the network keeps no more EVM circuits".into());
                    }
                    let circuit = load_evm_circuit(&unhex("circuit_slcl_hex", slcl_hex)?)?;
                    if circuit.pub_io_len() != 17 {
                        return Err("the circuit of a batch has exactly 17 public words".into());
                    }
                    let d = *circuit.digest50();
                    if terms.circuit != Some(d) {
                        return Err("the account terms do not pin this circuit".into());
                    }
                    self.state.evm_circuits.insert(d, Arc::new(circuit));
                    admitted_digest = Some(d);
                }
                let (root, vault) = if let Some(root_hex) = initial_root_hex {
                    (decode_hex_exact::<32>("initial_root_hex", root_hex)?, None)
                } else {
                    let supply = match initial_supply_hex {
                        Some(h) => decode_hex_exact::<32>("initial_supply_hex", h)?,
                        None => [0u8; 32],
                    };
                    let v = EvmVault::new(terms, supply).map_err(|e| format!("evm vault init: {e:?}"))?;
                    (v.root(), Some(v))
                };
                let kept = EvmAccountKept { terms, root, seq: 0, vault };
                let desc = VkDesc::EvmAccount(Box::new(terms));
                let vk = vk_of(&desc);
                self.register(vk);
                let key = self.batch.create(vk, None, short(&kept.commitment()), *number).map_err(why)?;
                self.state.evm_accounts.insert(key, kept);
                Ok(json!({
                    "address_hex": hex::encode(address_of(&key)),
                    "account": key,
                    "vk_hex": hex::encode(terms.vk()),
                    "root_hex": hex::encode(root),
                    "circuit_digest_hex": admitted_digest.map(hex::encode),
                }))
            }
            MempoolAction::EvmAccountStep { account, salt, fee, moved, after_root_hex, evm_proof_hex, payer, pool_spend } => {
                let kept = self.state.evm_accounts.get(account).cloned().ok_or("no such EVM account")?;
                let after_root: [u8; 32] = decode_hex_exact("after_root_hex", after_root_hex)?;
                let evm_proof = EvmProof::from_bytes(&unhex("evm_proof_hex", evm_proof_hex)?).ok_or("malformed evm_proof_hex")?;
                let next_seq = kept.seq.checked_add(1).ok_or("evm account sequence overflow")?;
                let mut keys = Vec::with_capacity(3);
                if let Some(p) = payer {
                    keys.push(p.account);
                }
                keys.push(*account);
                if pool_spend.is_some() {
                    let pool = env.pool.as_ref().ok_or("no shielded account")?;
                    keys.push(pool.notes);
                }
                let tx = tx_of(salt, &[], keys.iter().copied());
                let mut legs = Vec::with_capacity(keys.len());
                let mut proofs = Vec::with_capacity(keys.len());
                if let Some(p) = payer {
                    let signer = decode_hex_exact::<32>("signer_pubkey_hex", &p.signer_pubkey_hex)?;
                    let sig = decode_hex_exact::<64>("signature_hex", &p.signature_hex)?;
                    let (l_delta, tok) = if kept.terms.asset == NATIVE {
                        (p.amount_delta.checked_sub(signed(*fee)?).ok_or("payer lamports delta")?, (NATIVE, 0))
                    } else {
                        (p.lamports_delta.checked_sub(signed(*fee)?).ok_or("payer lamports delta")?, (kept.terms.asset, p.amount_delta))
                    };
                    legs.push(leg(p.account, p.new_commitment, l_delta, tok, Auth::Claimed));
                    proofs.push(Proof::Signed { desc: VkDesc::Signer(signer), signature: sig });
                }
                let after_com = short(&kept.terms.commit(&after_root, next_seq));
                let evm_acc = vk_account(self.batch.ledger(), account)?;
                let evm_leg_st = panzk_zkvm::solana_squared::LegStatement {
                    tx: wide(&tx),
                    key: wide(account),
                    nonce: evm_acc.nonce,
                    slot: self.slot(),
                    before: wide(&short(&kept.commitment())),
                    after: wide(&after_com),
                    deltas: vec![panzk_zkvm::solana_squared::Delta { asset: kept.terms.asset, delta: *moved }],
                };
                let mut circuits = env.world.evm_circuits.clone();
                for (k, c) in &self.state.evm_circuits {
                    circuits.entry(*k).or_insert_with(|| c.clone());
                }
                let doors = self.state.open_doors(env);
                let door = kept.terms.venue.and_then(|v| doors.iter().find(|d| d.venue.digest() == v)).map(|d| d.at(evm_leg_st.slot));
                let ran = evm_proof
                    .check_in_draft(&kept.terms, &evm_leg_st, door, &circuits, &|d| wide(&short(d)), Some(&self.batches))
                    .map_err(|e| format!("evm account proof refused: {e:?}"))?;
                if ran.root != after_root {
                    return Err("after_root_hex does not match verified EVM state root".into());
                }
                let (evm_l, evm_tok) = if kept.terms.asset == NATIVE { (*moved, (NATIVE, 0)) } else { (0, (kept.terms.asset, *moved)) };
                legs.push(leg(*account, after_com, evm_l, evm_tok, Auth::Claimed));
                proofs.push(Proof::EvmAccount(Box::new(EvmAccountLeg { terms: kept.terms, proof: evm_proof.clone() })));
                if let Some(ps) = pool_spend {
                    let pool = env.pool.as_ref().ok_or("no shielded account")?;
                    let note_pays = NotePays {
                        spend_wire_hex: ps.spend_wire_hex.clone(),
                        change: ps.change.clone(),
                        admission_hex: ps.admission_hex.clone(),
                    };
                    let (pool_com, pool_proof) = self.from_note(env, &note_pays, ps.out, *salt, Opening { exits: vec![], keys })?;
                    legs.push(leg(pool.notes, pool_com, -signed(ps.out)?, (pool.shielded.asset, 0), Auth::Claimed));
                    proofs.push(pool_proof);
                }
                self.run(&Transaction { salt: *salt, legs, fee: *fee, ..Transaction::default() }, proofs)?;
                let mut next_kept = kept;
                next_kept.root = after_root;
                next_kept.seq = next_seq;
                if let Some(v) = next_kept.vault.take() {
                    let xfers = match &evm_proof.zk {
                        Some(zk) => evm_vk_account::decode_posted(&zk.posted).ok(),
                        None => Some(evm_proof.step.transfers.clone()),
                    };
                    next_kept.vault = xfers.and_then(|ts| v.follow(&ts).ok());
                }
                self.state.evm_accounts.insert(*account, next_kept);
                Ok(json!({
                    "seq": dec(next_seq),
                    "root_hex": hex::encode(after_root),
                    "moved": moved.to_string(),
                    "zk": evm_proof.zk.is_some(),
                }))
            }
            MempoolAction::AgentCreate { terms_hex, mind_hex, number, brain } => {
                let terms = agent::Terms::from_bytes(&unhex("an agent's terms", terms_hex)?).filter(agent::Terms::fits).ok_or("not an agent's terms")?;
                let first = Agent::new(Mind::from_bytes(&unhex("a mind", mind_hex)?).ok_or("not a mind")?);
                if !terms.suits(&first.mind) {
                    return Err("terms under which a brain cannot read every letter, or nobody has the time to prove what it says".into());
                }
                self.keep_brain(brain.as_ref(), &first.mind)?;
                self.has_brain(env, &first.mind)?;
                let (desc, floor) = (VkDesc::Agent(terms.clone(), first.mind.clone()), short(&terms.floor_digest()));
                let vk = vk_of(&desc);
                self.register(vk);
                let key = self.batch.create(vk, Some(floor), short(&first.commitment()), *number).map_err(why)?;
                self.proofs.push(Some(Proof::Floor { desc, admission: None }));
                self.state.agents.insert(key, AgentKept { terms, agent: first, draw: None, last: None });
                Ok(json!({ "address_hex": hex::encode(address_of(&key)) }))
            }
            MempoolAction::AgentMove { address_hex, what, number, with } => self.agent(env, key_of(&decode_hex_exact("address_hex", address_hex)?), what, *number, with.as_ref()),
            MempoolAction::Message { message_hex, signatures_hex } => {
                let signatures = signatures_hex.iter().map(|s| decode_hex_exact("a signature", s)).collect::<Result<_, _>>()?;
                self.message(env, &unhex("a message", message_hex)?, signatures, None, |b, t| b.transaction(t))?;
                none
            }
            MempoolAction::Market { act } => self.market(env, act, beside.paid),
            MempoolAction::FissionOrder { .. } | MempoolAction::FlowCurveOrder { .. } => Err("trades run together".into()),
            MempoolAction::SealedGgEnvelope { .. } => Err("single-use GGM envelopes open in phase 3".into()),
            MempoolAction::Name { tx_hex } => {
                let payload = unhex("a name's transaction", tx_hex)?;
                if payload.starts_with(names::v2::MAGIC) {
                    use names::v2::Op;
                    if !matches!(Op::decode(&payload)?, Op::Configure { .. } | Op::Register { .. }) {
                        return Err("onboarding needs a ledger action".into());
                    }
                    let slot = self.slot();
                    self.book.v2(&mut self.state.names, &env.naming_authority, slot, &payload, None)?;
                } else {
                    self.book.name(&mut self.state.names, &payload, env.of.profile)?;
                }
                Ok(Value::Null)
            }
            MempoolAction::NameV2 { tx_hex } => {
                let mut next = self.clone();
                let result = next.onboard(env, &unhex("an onboarding action", tx_hex)?)?;
                *self = next;
                Ok(result)
            }
            MempoolAction::WalletAuthority { turn_hex } => custody::run(self, env, unhex("wallet turn", turn_hex)?),
            MempoolAction::NameLetter { envelope_hex } => {
                let number = self.book.letter(&mut self.state.names, &unhex("a letter", envelope_hex)?)?;
                Ok(json!({ "letter": number.to_string() }))
            }
            MempoolAction::Piece { given_hex } => {
                let number = self.book.piece(&mut self.state.studio, &env.inst, &unhex("a piece", given_hex)?, env.of.profile)?;
                Ok(json!({ "piece": number.to_string() }))
            }
            MempoolAction::Door { act } => {
                let e = env.doors.as_ref().ok_or("this network has no credentials")?;
                self.book.door(self.state.doors.as_mut().ok_or("this network has no credentials")?, e, act)
            }
            MempoolAction::ReserveBlindTicket { .. } | MempoolAction::SubmitBlindOrder { .. } => Err("not an action of the ledger".into()),
        }
    }

    /// Trade `asked` with the pool of one-time keys, and what each is paid. The orders' legs are before the pool's, as the proof that takes them in has them ([`crate::core::inside`]).
    fn trade_proved(&mut self, env: &Env, asked: &[Asked], prove: bool) -> Result<Vec<u64>, String> {
        let market = asked.first().ok_or("no orders")?.order.order.market;
        if asked.iter().any(|a| a.order.order.market != market) { return Err("orders for different markets".into()); }
        let asks: Vec<Ask> = asked.iter().map(|a| Ask { sell: a.order.order.sell, amount: a.order.order.amount, least: a.order.order.least }).collect();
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
        env.checked(|| {
            // Retain the measurement before the temporary seal. The next
            // action then extends this prefix even when names are present.
            if env.venues {
                let shown = self.shown();
                // A claim without a place, or a place without a claim, would come out where the batch is made for good, and that is after its lock.
                if shown.len() != self.batch.claims().len() {
                    return Err("a claim that nothing in the batch shows".into());
                }
                let direct = shown.iter().flatten().any(|p| matches!(p, Proof::Mosaic(_)));
                let recursive = shown.iter().flatten().any(|p| crate::core::is_taken_in(p));
                if (direct && recursive) || (!recursive && !mosaic::fits(&shown)) {
                    return Err(format!("{NO_ROOM} for this combination of claims: send it for the next batch"));
                }
            }
            env.has_room(&mut self.batch, 0)?;
            if self.book.is_empty() {
                return Ok(());
            }
            let doors = self.state.doors_digest(env);
            // A preview always rolls back, including when the sealed batch fits.
            self.batch.try_append(|batch| {
                let sealed = self.book.preview_seal(&self.state.names, &self.state.studio, &doors, batch, self.state.seq);
                Err(sealed.and_then(|()| {
                    if env.room.is_none() { Ok(()) } else { env.has_room(batch, self.book.published().len()) }
                }))
            }).unwrap_err()
        })
    }

    /// Keep the brain that came with `mind`, which is its key.
    fn keep_brain(&mut self, brain: Option<&BrainWire>, mind: &Mind) -> Result<(), String> {
        let Some(b) = brain else { return Ok(()) };
        let b = Brain::load(unhex("a circuit", &b.slbc_hex)?, unhex("a run order", &b.slrn_hex)?)?;
        if *mind != Mind::Vk(b.digest()) {
            return Err("a brain that the mind is not the key of".into());
        }
        if self.state.brains.len() >= MOST_BRAINS && !self.state.brains.contains_key(&b.digest()) {
            return Err("the network keeps no more brains".into());
        }
        self.state.brains.insert(b.digest(), Arc::new(b));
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

    /// Make a move of the agent at `me`, in a transaction with the accounts that the move is with: `with`, or another agent that a letter is for.
    fn agent(&mut self, env: &Env, me: Root, what: &AgentAct, number: u64, with: Option<&AgentParty>) -> Result<Value, String> {
        let before = self.state.agents.get(&me).ok_or("no agent there")?.agent.clone();
        let party = || with.map(|w| wide(&w.account)).ok_or("the move is with another account, which this does not name");
        let action = match what {
            AgentAct::Mail { words, fee } => Move::Mail(Letter { sender: party()?, words: words.clone(), fee: *fee }),
            AgentAct::Fund { lamports } => Move::Fund { from: party()?, lamports: *lamports },
            // After a cut no batch is made without the draw of the block that follows it, and one operator draws none: such a network would stand still for good.
            AgentAct::Cut if !env.stakers => return Err("an agent's episode waits for the draw of a block, and this network's blocks have none: that takes producers".into()),
            AgentAct::Cut => Move::Cut,
            AgentAct::Crank { shown_hex } => {
                let shown = shown_hex.as_deref().map(|h| Shown::from_bytes(&unhex("a thought", h)?).ok_or_else(|| "not a brain's thought".to_string())).transpose()?;
                Move::Crank { keeper: party()?, shown }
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
        let (after, gain, made) = kept.agent.step_told(&kept.terms, &wide(&key), slot, &env.world.agents, &action)?;
        let gain = i64::try_from(gain).ok().filter(|n| n.unsigned_abs() < LIMIT).ok_or("an amount")?;
        let leg = StepLeg { key, commitment: short(&after.commitment()), moves: crate::agent::moves_of(gain, &action.gains(&kept.agent))?, auth: Auth::Claimed };
        kept.draw = kept.draw.filter(|_| after.cut.is_some());
        kept.last = made.or(kept.last.take());
        let before = std::mem::replace(&mut kept.agent, after);
        Ok((leg, Proof::Agent(Box::new(AgentLeg { terms: kept.terms.clone(), before, action, number, receiver }))))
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
        self.notes_made(env, m.after, cms, records, true);
        let proofs = vec![Proof::Signed { desc: VkDesc::Signer(p.faucet), signature }, Proof::Shielded(Box::new(m.leg))];
        self.run(&Transaction { salt, legs, ..Transaction::default() }, proofs)?;
        Ok(json!({ "lamports": dec(p.pays[0]), "tokens": dec(p.pays[1]) }))
    }

    /// Settle a batch of the child `n`. Its messages are done here too, so this ledger's nodes have its state whoever made the batch.
    fn settle_child(&mut self, env: &Env, n: u32, above: &SignedMessage, arrivals: &[[String; 2]], calls: &[SignedMessage], batch_hex: &str) -> Result<(), String> {
        let (c, (message, signatures)) = (env.child(n)?, above.read()?);
        let raw = unhex("a child's batch", batch_hex)?;
        let mut r = BinReader::new(&raw);
        let batch = read_batch_zk(&mut r).filter(|_| r.is_empty()).ok_or("not a child's batch")?;
        let arrivals = arrivals.iter().map(|[o, d]| Ok((decode_hex_exact("a program", o)?, unhex("an account's data", d)?))).collect::<Result<Vec<Brought>, String>>()?;
        let kept = self.state.children.get(&n).cloned().unwrap_or_default();
        if narrow(&vk_account(self.batch.ledger(), &c.key)?.commitment) != Some(kept.ledger.root()) {
            return Err("the child is in another state here".into());
        }
        let next = kept.next(&c, &message, &arrivals, calls, |k| self.state.svm.get(k).map(|h| h.mark))?;
        if batch.post != next.after.ledger.root() {
            return Err("the child's messages do not come to the state that its proof is of".into());
        }
        let gained = i64::try_from(next.gained).map_err(|_| "an amount")?;
        let leg = leg(c.key, batch.post, gained, (NATIVE, 0), Auth::Claimed);
        let shown = StepProof { chain: c.code, message: message.clone(), called: vec![c.key], batch, claims: child::bundle(next.proofs) };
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

    /// Settle a batch of a private child: its account, who pays its deposits, and the pool and the notes where it buys.
    fn private(&mut self, env: &Env, child: Root, funder: Option<(Root, (Auth, Option<Proof>))>, l: PrivateLeg) -> Result<(), String> {
        let sum = |i: &mut dyn Iterator<Item = u64>| i.map(i128::from).sum::<i128>();
        let paid = l.pays.iter().map(Pays::exit).collect::<Option<Vec<_>>>().ok_or("an amount")?;
        let taken = sum(&mut l.deposits.iter().map(|d| d.n));
        let small = |n: i128| i64::try_from(n).ok().filter(|n| n.unsigned_abs() < LIMIT).ok_or("an amount".to_string());
        let gained = small(taken - sum(&mut paid.iter().map(|e| e.n)))?;
        let buys: Vec<Buy> = l.pays.iter().filter_map(|p| if let Pays::Order(b) = p { Some(*b) } else { None }).collect();
        let asks: Vec<Ask> = buys.iter().map(Buy::ask).collect();
        let fee = buys.iter().try_fold(0u64, |s, b| s.checked_add(b.fee)).ok_or("an amount")?;
        let bought = match (asks.is_empty(), &env.pool, self.state.pool) {
            (true, ..) => None,
            (false, Some(p), Some(pool)) => {
                let seed = env.seed(b"child-orders", &[&wide(&l.batch.post)]);
                let (o, proof) = fission::prove(&p.amm, &pool, &asks, env.profile(), seed).map_err(why)?;
                // It is this node's, and another one each time that the leg is tried.
                checked::here(|| proof.verify(&pool.commitment(), &o.after.commitment(), &o.gained, env.profile())).map_err(why)?;
                let made = buys.iter().zip(&o.paid).map(|(b, n)| (*b, *n)).collect::<Vec<_>>();
                let cms: Vec<Hash> =
                    made.iter().map(|(b, n)| DrgPool5Note::standard(amm::note_asset(b.asset), *n, b.owner, b.salt).commitment()).collect();
                let m = self.state.notes.as_ref().ok_or("no shielded account")?.bought(made, self.slot())?;
                Some((p, o, proof, m, cms))
            }
            _ => return Err("orders for a ledger without a pool".into()),
        };
        let (salt, exits, keys) = (private_l3::settle_salt(&l.deposits, l.nonce), l.opening.exits.clone(), l.opening.keys.clone());
        let (mut legs, mut proofs) = (Vec::new(), Vec::new());
        let (mut funder, mut private, mut bought) = (funder, Some(l), bought);
        let (mut pool_leg, mut notes_leg) = (None, None);
        if let Some((p, o, proof, m, cms)) = bought.take() {
            pool_leg = Some((p.pool, o, proof, p.shielded.asset));
            notes_leg = Some((p.notes, m, cms, p.shielded.asset));
        }
        for key in keys {
            if key == child {
                let l = private.take().ok_or("the child twice")?;
                legs.push(leg(key, l.batch.post, gained, (NATIVE, 0), Auth::Claimed));
                proofs.push(Proof::PrivateStep(Box::new(l)));
            } else if funder.as_ref().is_some_and(|f| f.0 == key) {
                let (_, (auth, proof)) = funder.take().expect("a funder");
                let com = narrow(&vk_account(self.batch.ledger(), &key)?.commitment).ok_or("a commitment")?;
                legs.push(leg(key, com, -small(taken)?, (NATIVE, 0), auth));
                proofs.extend(proof);
            } else if pool_leg.as_ref().is_some_and(|x| x.0 == key) {
                let (_, o, proof, asset) = pool_leg.take().expect("the pool");
                legs.push(leg(key, o.after.commitment(), o.gained[0], (asset, o.gained[1]), Auth::Claimed));
                self.state.pool = Some(o.after);
                proofs.push(Proof::FissionedPool(Box::new(proof)));
            } else if notes_leg.as_ref().is_some_and(|x| x.0 == key) {
                let (_, m, cms, asset) = notes_leg.take().expect("the notes");
                legs.push(leg(key, m.after.commitment(), m.moved[0], (asset, m.moved[1]), Auth::Claimed));
                self.notes_made(env, m.after, cms, vec![], true);
                proofs.push(Proof::Shielded(Box::new(m.leg)));
            } else {
                return Err("an account the settlement does not move".into());
            }
        }
        if private.is_some() || funder.is_some() || pool_leg.is_some() || notes_leg.is_some() {
            return Err("the settlement leaves out an account".into());
        }
        self.run(&Transaction { salt, legs, exits, fee, writes: vec![] }, proofs)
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
        MempoolAction::FlowCurveOrder { payout, change, .. } => std::iter::once(payout).chain(change).collect(),
        MempoolAction::FlowSelfSettle { money_record, goods_record, .. } => vec![money_record, goods_record],
        MempoolAction::ShieldedExit { change, .. } | MempoolAction::ShieldedTokensOut { change, .. } => change.iter().collect(),
        MempoolAction::Shield { records, .. } => records.iter().collect(),
        MempoolAction::LandNote { record, .. } | MempoolAction::ReverseOrderSettle { record, .. } => record.iter().collect(),
        MempoolAction::ReverseOrderFund { pays, .. } => pays.change.iter().collect(),
        MempoolAction::ShieldedRenew { kept, .. } | MempoolAction::ShieldedConsolidate { kept, .. } => vec![kept],
        MempoolAction::Market { act: MarketAct::Basket { note: Some(n), .. } } => n.change.iter().collect(),
        MempoolAction::EvmAccountStep { pool_spend: Some(ps), .. } => ps.change.iter().collect(),
        _ => vec![],
    }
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
    env.checked(|| spend.check_of(&notes.scope(), (&amm::note_asset(asset), out), binding, env.profile(), notes.key.on_l1()).map_err(|_| "the proof is not of this spend".into()))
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
pub(crate) fn touches(env: &Env, a: &MempoolAction) -> Vec<Root> {
    let address = |s: &str| decode_hex_exact::<32>("", s).ok().map(|k| key_of(&k));
    match a {
        MempoolAction::AgentMove { address_hex, what, with, .. } => {
            // The agent serializes its own stores. A separate receiver has an
            // independent nonce and must also be reserved by the sequencer.
            let into = match what {
                AgentAct::CollectAssetInto { receiver, .. } => Some(receiver.account),
                _ => None,
            };
            address(address_hex).into_iter().chain(with.iter().map(|w| w.account)).chain(into).collect()
        }
        MempoolAction::CreateAccount { vk, commitment, number, .. } => vec![home_of(vk, None, commitment, *number)],
        MempoolAction::TransferOrExit { from, to, .. } => std::iter::once(*from).chain(*to).collect(),
        MempoolAction::ChangeKey { account, then, .. } => std::iter::once(*account).chain(then.iter().flat_map(|a| touches(env, a))).collect(),
        MempoolAction::AcrossInstances { legs, .. } => legs.iter().map(|l| l.account).collect(),
        MempoolAction::SettleBelow(s) => s.touches(),
        MempoolAction::FissionOrder { owner_key, .. } => vec![*owner_key],
        MempoolAction::Market { act } => markets::touches(env, act),
        MempoolAction::ShieldedFaucet { .. } => env.pool.iter().map(|p| key_of(&p.faucet)).collect(),
        MempoolAction::Shield { from, .. } | MempoolAction::TokensOut { from, .. } => vec![*from],
        MempoolAction::WalletAuthority { turn_hex } => custody::address(&env.inst, turn_hex).into_iter().collect(),
        MempoolAction::NameV2 { .. } => env.pool.iter().map(|p| p.notes).collect(),
        MempoolAction::ReverseOrderFund { terms_hex, .. } => reverse_terms(terms_hex).map(|t| t.address()).into_iter().collect(),
        MempoolAction::ReverseOrderSettle { leg_hex, .. } => reverse_leg(leg_hex).map(|l| l.terms.address()).into_iter().collect(),
        MempoolAction::LandNote { note, fee, memo, .. } => note_box(env, note, *fee, *memo).map(|(b, _)| b.address()).into_iter().collect(),
        MempoolAction::PrivateL3Settle { child_account, funder_account, .. } => std::iter::once(*child_account).chain(*funder_account).collect(),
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
        MempoolAction::EvmAccountStep { account, payer, .. } => {
            std::iter::once(*account).chain(payer.iter().map(|p| p.account)).collect()
        }
        _ => vec![],
    }
}

/// The agents whose episodes wait for the draw of the last block have it from now on. The block's batch was the ledger's slot `state.ledger.slot`.
fn draws(env: &mut Env, state: &mut DeskState) -> Result<(), String> {
    /// Draws that a node remembers, for batches whose legs are still to be checked.
    const DRAWS: usize = 1 << 12;
    let last = state.ledger.slot;
    for a in state.agents.values_mut() {
        let Some(c) = &a.agent.cut else { continue };
        if c.slot + 1 == last {
            a.draw = Some(env.drawn.ok_or("an agent waits for a block's draw, which this node does not have")?);
        }
        if let Some(d) = &a.draw {
            env.world.agents.draws.insert(c.slot + 1, wide(d));
        }
    }
    while env.world.agents.draws.len() > DRAWS {
        env.world.agents.draws.pop_first();
    }
    // What this node remembers beside the state is not everybody's: a circuit of a draft that came to nothing, or a brain that the ledger let go of. An action that only such a node takes would be in its batch
    // and in nobody else's.
    env.world.agents.brains = state.brains.clone();
    env.world.evm_circuits = state.evm_circuits.clone();
    env.world.doors.clear();
    state.shown_to(env);
    Ok(())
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

    /// Begin the batch after `state`, with L1's next `entries`.
    pub fn new(env: &mut Env, state: &DeskState, entries: &[Entry]) -> Result<Self, String> {
        DRAFT_RUNS_BEGUN.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        #[cfg(test)]
        BEGUN.set(BEGUN.get() + 1);
        let mut batch = Batch::new(env.inst, &state.ledger);
        batch.tick();
        let mut state = state.clone();
        state.records = BatchNotes::default();
        draws(env, &mut state)?;
        if let Some(m) = &mut state.markets {
            crate::claims::follow(env, m, &state.contracts, &state.ledger)?;
        }
        let opening_fees = batch.ledger().fees;
        let inbox = state.ledger.inbox;
        let mut w = Work { batches: Default::default(), history: DraftHistory::default(), batch, proofs: vec![], state, gone: vec![], svm_undo: vec![], book: names::Book::default(), unsigned: None };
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
        }
        w.fits(env)?;
        let deposits = entries.iter().map(|e| e.of.clone()).collect();
        Ok(Draft {
            w,
            opening_fees,
            deposits,
            swaps: flow_orders::Orders::new(),
            last_flow: None,
            paid_flow: BTreeSet::new(),
            opened_unpaid: BTreeSet::new(),
            flow_paid: None,
            flow_owed: false,
            offered_tickets: BTreeSet::new(),
            spent_ggm_serials: BTreeSet::new(),
            named: BTreeSet::new(),
            trades: vec![],
            orders: vec![],
            venues: vec![],
            goes_on,
            held: BTreeSet::new(),
            unjudged: None,
            items: vec![],
            bytes: 0,
            results: vec![],
        })
    }

    pub fn is_empty(&self) -> bool {
        self.results.is_empty() && self.deposits.is_empty() && !self.goes_on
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
        self.apply_item(env, Cow::Owned(item))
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
            MempoolAction::FissionOrder { .. } | MempoolAction::Market { act: MarketAct::Order { .. } } if env.proved => self.order(env, &item.action, Some(self.results.len())).map(Step::Order),
            MempoolAction::FissionOrder { .. } => self.trade(env, &item.action, Some(self.results.len())).map(Step::Trade),
            // They move nothing in the ledger until the batch ends.
            a @ (MempoolAction::Name { .. } | MempoolAction::NameLetter { .. } | MempoolAction::Piece { .. } | MempoolAction::Door { .. }) => {
                let told = self.w.try_append(|w| {
                    let told = w.act(env, a, Beside::default())?;
                    w.fits(env)?;
                    env.takes()?;
                    Ok(told)
                })?;
                Ok(Step::Moves { told, back: None })
            }
            MempoolAction::Market { act: act @ (MarketAct::Order { .. } | MarketAct::Quote { .. }) } => {
                let at = match act {
                    MarketAct::Order { venue, .. } => venue,
                    MarketAct::Quote { book, .. } => book,
                    _ => unreachable!("an order or a quote"),
                };
                let there = self.venues.iter().filter(|t| t.venue() == *at).count();
                let t = markets::Trade::read(env, &self.w, self.results.len(), there, act)?;
                Ok(Step::Venue(t, touches(env, &item.action)))
            }
            a => {
                let trades = matches!(a, MempoolAction::PrivateL3Settle { .. }) && !(self.swaps.is_empty() && self.trades.is_empty());
                if trades {
                    // The pool has one leg a transaction and the trades' prices are made: a child may buy in the next batch.
                    return Err("the pool already trades in this batch: send it for the next".into());
                }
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
            Step::Trade(t) => {
                self.held.insert(t.owner);
                self.trades.push(t);
                Ok(Value::Null)
            }
            Step::Order(a) => {
                self.held.insert(a.order.key);
                self.orders.push(a);
                Ok(Value::Null)
            }
            Step::Venue(t, moves) => {
                self.held.extend(moves);
                self.venues.push(t);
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
        self.swaps.len() >= LEAST_ORDERS || !self.trades.is_empty() || !self.orders.is_empty() || !self.offered_tickets.is_empty()
    }

    /// The items whose orders are to be summed: all that wait, or where a keeper pays them in the batch ([`Env::keeps_caps`]) those that this node can pay; and none that is in a sum of `before`.
    pub(crate) fn flow_items(&self, env: &Env, before: &BTreeSet<Hash>) -> Vec<u32> {
        let on_l1 = env.keeps_caps();
        let good = |s: &&FlowSwap| (!on_l1 || env.flow_caps.contains_key(&s.intent.note)) && !before.contains(&s.intent.note);
        let mut all: Vec<u32> = self.swaps.iter().filter(good).filter_map(|s| Some(s.item? as u32)).collect();
        all.sort_unstable();
        // The others wait for the next batch.
        if let Some(notes) = self.w.state.notes.as_ref().filter(|_| on_l1) {
            all.truncate(env.orders_to_open(notes, self.w.slot()).unwrap_or(0));
        }
        if all.len() < LEAST_ORDERS { vec![] } else { all }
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
            admission_hex,
            keeper_cap_hex,
        } = a
        else {
            return Err("not a confidential flow-curve order".into());
        };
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
        let ciphertext = flow_ciphertext_digest(&wire);
        fresh(env, &self.w, notes, &spend, 0, &flow_order_binding_of(&notes.scope(), &venue_id, *until, &ciphertext))?;
        let clean = self.w.passes(env, &spend, admission_hex.as_deref(), true)?;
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
            intent: Intent { anchor: spend.anchor, nullifiers: spend.nullifiers, note: spend.made[0], until: *until },
            fill: Some(Box::new(Fill { spend, ciphertext, payout: payout.clone(), change: change.clone(), clean })),
        })
    }

    fn trade(&self, env: &Env, a: &MempoolAction, item_idx: Option<usize>) -> Result<Trade, String> {
        let MempoolAction::FissionOrder { owner_key, signer_pubkey_hex, sell, amount, least, fee, until, signature_hex } = a else {
            return Err("not an order".into());
        };
        let (p, pool) = env.pool.as_ref().zip(self.w.state.pool.as_ref()).ok_or("no pool")?;
        let signer = decode_hex_exact("signer_pubkey_hex", signer_pubkey_hex)?;
        let signature = decode_hex_exact("signature_hex", signature_hex)?;
        let order = Order { pool: wide(&p.pool), asset: p.amm.asset, ask: Ask { sell: *sell, amount: *amount, least: *least }, fee: *fee, until: *until };
        let l = self.ledger();
        let v = vk_account(l, owner_key)?;
        if v.vk != wide(&vk_of(&VkDesc::Signer(signer))) || !signed_by(&signer, &order.signed_digest(&env.inst, owner_key, v.nonce), &signature) {
            return Err("the owner's signature of an order".into());
        }
        if l.slot > *until {
            return Err("an order past its last slot".into());
        }
        if self.trades.len() >= MOST_ORDERS {
            return Err("this batch has all the orders it can: send it for the next".into());
        }
        fission::replay(&p.amm, pool, &[order.ask]).ok_or("an order the pool has no lane for")?;
        let needs = if *sell { [*fee, *amount] } else { [amount.checked_add(*fee).ok_or("an amount")?, 0] };
        if net(&v.port, NATIVE) < i128::from(needs[0]) || net(&v.port, p.amm.asset) < i128::from(needs[1]) {
            return Err("more than the account has".into());
        }
        has_room_for(v, p.amm.asset)?;
        Ok(Trade { item: item_idx, owner: *owner_key, signer, order, signature })
    }

    /// An order that a one-time key signed, for the pool whose orders the proof of a batch takes in.
    fn order(&self, env: &Env, a: &MempoolAction, item: Option<usize>) -> Result<Asked, String> {
        let p = env.pool.as_ref().and_then(|p| p.proved.as_ref()).ok_or(NO_PROVED_POOL)?;
        let (market, asset, owner_key, sell, amount, least, fee, until, signature_hex) = match a {
            MempoolAction::FissionOrder { owner_key, sell, amount, least, fee, until, signature_hex, .. } =>
                (p.at, p.key.asset, owner_key, sell, amount, least, fee, until, signature_hex),
            MempoolAction::Market { act: MarketAct::Order { venue, owner_key, sell, amount, least, limit: None, fee, until, signature_hex, .. } } => {
                let e = env.markets.as_ref().filter(|e| e.proved_market(venue).is_some()).ok_or(UNREAD)?;
                (*venue, e.asset, owner_key, sell, amount, least, fee, until, signature_hex)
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
        let order = orders::Filled { key: *owner_key, commitment, vk, order, paid: 0, slot: l.slot, signature };
        if order.signature.nonce != v.nonce || !order.good(&env.inst) {
            return Err("the owner's signature of an order, by the one-time key of its account's number".into());
        }
        if self.orders.len() >= orders::ORDERS {
            return Err("this batch has all the orders it can: send it for the next".into());
        }
        // After the orders that this batch has already: the pool takes them in their order, all or none.
        let asks: Vec<Ask> = self.orders.iter().map(|a| &a.order.order).filter(|o| o.market == market).chain([&order.order]).map(|o| Ask { sell: o.sell, amount: o.amount, least: o.least }).collect();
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
        self.w.state.window.push(Resting { intent: s.intent.note, until: s.intent.until });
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
        // L1 follows a residual with a pool proof alone. Elsewhere quote only the
        // ladder whose terms and current book the account in this batch commits to.
        let markets = self.w.state.markets.as_ref().filter(|_| !notes.key.on_l1());
        let ledger = self.w.batch.ledger();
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
            let venue_paid = markets.and_then(|m| markets::venue_for_flow_ask(m, ledger, slot, p.shielded.asset, &full));
            let ways = [pool_paid.map(|n| (n, FlowWay::Pool)), ladder_paid.map(|n| (n, FlowWay::Ladder)), venue_paid.map(|(home, fill)| (fill.paid, FlowWay::Venue(home)))];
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
                (Some(paid), Some(h)) if unhex("flow_paid_hex", h)? == paid.to_bytes() => paid,
                (Some(paid), None) if prove => paid,
                (None, None) => return Ok(None),
                (Some(_), None) => return Err("a batch that opens a sum and does not say what it cleared at".into()),
                (_, Some(_)) => return Err("a clearing that is not what the sums and the venue make it".into()),
            },
            Some(h) => FlowPaid::from_bytes(&unhex("flow_paid_hex", h)?).ok_or("not how orders are paid")?,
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
            clearing_fee: opened.fee(&p.shielded)?,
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
        self.flow_owed = route.is_some_and(|r| r.0 != clear);
        let (cms, nfs, pairs, amounts) = (f.made(&p.shielded), f.nullifiers(), f.paid.notes.clone(), f.paid.amounts.clone());
        let m = notes.flowed(f, self.w.slot(), Some(opened))?;
        let asset = p.shielded.asset;
        let salt = [self.w.state.seq, FLOW_SALT, 0, 0];
        let mut legs = vec![leg(p.notes, m.after.commitment(), m.moved[0], (asset, m.moved[1]), Auth::Claimed)];
        let mut proofs = vec![Some(Proof::Shielded(Box::new(m.leg)))];
        let mut tx_fee = 0u64;
        if let Some(ask) = ask {
            if let FlowWay::Venue(home) = way {
                // One trade of the venue's, shown by its account's leg as any other: its fee is the shares' and the two pots', and of a purchase's lamports what its whole
                // lots do not take is the proposer's, as with the dark ladder.
                let venues = &mut self.w.state.markets.as_mut().ok_or("no venue")?.venues;
                let open = venues.get(&home).cloned().ok_or("no such venue")?;
                let fill = open.before.flow_fill(&open.key, slot, asset, &ask).filter(|f| Some(f.paid) == pool_paid).ok_or("the venue does not fill the flow residual as the batch says")?;
                let (lamports, tokens) = if ask.sell { (-signed(fill.paid)?, signed(fill.gave)?) } else { (signed(fill.gave)?, -signed(fill.paid)?) };
                legs.push(leg(home, short(&fill.after.commitment()), lamports, (asset, tokens), Auth::Claimed));
                let action = AutopoieticMove::TradeWithFeeSplit { route: fill.route.clone() };
                proofs.push(Some(Proof::AutopoieticVenue(Box::new(AutopoieticLeg { key: open.key.clone(), before: open.before.clone(), action }))));
                venues.insert(home, Arc::new(AutopoieticLeg { key: open.key.clone(), before: fill.after, action: AutopoieticMove::TickGauge }));
                tx_fee = ask.amount - fill.gave;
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
        let (mut records, mut clean) = (Vec::new(), true);
        for (order, (i, pair)) in kept_of.iter().zip(&pairs).enumerate() {
            let s = &self.swaps[*i];
            let f = s.fill.as_ref().ok_or("missing paid order")?;
            records.extend(pair.iter().enumerate().map(|(asset, cm)| ShieldedRecordWire {
                commitment_hex: hex::encode(cm),
                sealed_hex: Some(hex::encode(amounts[order][asset])),
                ..f.payout.clone()
            }));
            records.extend(f.change.clone());
            clean &= f.clean;
            if let Some(r) = s.item.and_then(|at| self.results.get_mut(at)) {
                *r = Ok(json!({ "money": hex::encode(pair[0]), "goods": hex::encode(pair[1]), "clearing_tick": clear.tick, "price": dec(clear.price), "size": dec(clear.size), "k_buy": clear.k_buy, "k_sell": clear.k_sell }));
            }
        }
        for &i in &waiting_of {
            let s = &self.swaps[i];
            let f = s.fill.as_ref().ok_or("missing pending order")?;
            records.extend(f.change.clone());
            clean &= f.clean;
            self.w.state.pending_flow_clean.insert(s.intent.note, f.clean);
            if let Some(r) = s.item.and_then(|at| self.results.get_mut(at)) {
                *r = Ok(json!({ "pendingSelfSettle": true, "escrowCm": hex::encode(s.intent.note), "clearing_tick": clear.tick, "price": dec(clear.price), "size": dec(clear.size), "k_buy": clear.k_buy, "k_sell": clear.k_sell }));
            }
        }
        self.w.notes_made(env, m.after, cms, records, clean);
        self.w.spent(&p.shielded, nfs);
        self.w.run_shown(&Transaction { salt, legs, fee: tx_fee, ..Transaction::default() }, proofs)?;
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

    /// The trades of the batch with the pool, public ones and those of the flow curve.
    fn net(&mut self, env: &mut Env, public: &PublicPart, prove: bool) -> Result<(), String> {
        let slot = self.w.slot();
        self.w.state.window.retain(|r| r.until >= slot && !self.named.contains(&r.intent));
        if self.swaps.is_empty() && self.trades.is_empty() {
            return Ok(());
        }
        let p = env.pool.clone().ok_or("no pool")?;
        let asset = p.shielded.asset;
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
        let pool = self.w.state.pool.ok_or("no pool")?;

        if self.trades.is_empty() {
            return Ok(());
        }
        let asks: Vec<Ask> = self.trades.iter().map(|t| t.order.ask).collect();
        let w = &mut self.w;
        let seed = |what: &[u8]| env.seed(what, &[&w.state.ledger.commitment(), &w.state.seq.to_le_bytes()]);
        let (o, pool_proof) = if prove {
            let (o, l) = fission::prove(&p.amm, &pool, &asks, env.profile(), seed(b"pool")).map_err(why)?;
            (o, Some(l))
        } else {
            (fission::run(&p.amm, &pool, &asks).map_err(why)?.0, None)
        };
        let salt = [w.state.seq, NET_SALT, 0, 0];
        let mut legs = Vec::with_capacity(1 + self.trades.len());
        let mut proofs = Vec::new();
        let mut fee = 0u64;
        legs.push(leg(p.pool, o.after.commitment(), o.gained[0], (asset, o.gained[1]), Auth::Claimed));
        proofs.push(pool_proof.map(|l| Proof::FissionedPool(Box::new(l))));
        for (t, paid) in self.trades.iter().zip(&o.paid) {
            let m = t.order.moves(*paid).ok_or("an amount")?;
            let com = narrow(&vk_account(w.batch.ledger(), &t.owner)?.commitment).ok_or("a commitment")?;
            legs.push(leg(t.owner, com, m[0], (asset, m[1]), Auth::Claimed));
            proofs.push(Some(Proof::Filled(Box::new(Filled { signer: t.signer, order: t.order, signature: t.signature, paid: *paid }))));
            fee = fee.checked_add(t.order.fee).ok_or("an amount")?;
        }
        w.state.pool = Some(o.after);
        w.run_shown(&Transaction { salt, legs, fee, ..Transaction::default() }, proofs)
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

    /// What the house does next in this batch, if anything.
    pub fn house_next(&self, env: &Env, sealed: bool) -> Option<MempoolAction> {
        markets::house_next(env, &self.w, sealed).map(|act| MempoolAction::Market { act })
    }

    /// The trades with each of the other venues, a transaction each. One venue's failure is its own.
    fn trade_venues(&mut self, env: &mut Env, prove: bool) {
        let mut by: BTreeMap<Root, Vec<markets::Trade>> = BTreeMap::new();
        std::mem::take(&mut self.venues).into_iter().for_each(|t| by.entry(t.venue()).or_default().push(t));
        for (venue, trades) in by {
            let traded = self.w.try_append(|w| {
                let told = markets::trade(env, w, venue, &trades, prove)?;
                env.unnoted(|env| w.fits(env))?;
                Ok(told)
            });
            match traded {
                Ok(told) => {
                    for (i, v) in told {
                        if let Some(slot) = self.results.get_mut(i) {
                            *slot = Ok(v);
                        }
                    }
                }
                Err(e) => {
                    for t in trades {
                        if let Some(slot) = self.results.get_mut(t.item) {
                            *slot = Err(format!("the venue did not trade: {e}"));
                        }
                    }
                }
            }
        }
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
            MempoolAction::FissionOrder { .. } | MempoolAction::Market { act: MarketAct::Order { .. } } if env.proved => {
                let o = self.order(env, &a, None)?;
                self.held.insert(o.order.key);
                self.orders.push(o);
                Ok(())
            }
            MempoolAction::FissionOrder { .. } => {
                let t = self.trade(env, &a, None)?;
                self.held.insert(t.owner);
                self.trades.push(t);
                Ok(())
            }
            MempoolAction::Market { act: act @ (MarketAct::Order { .. } | MarketAct::Quote { .. }) } => {
                let at = match act {
                    MarketAct::Order { venue, .. } => venue,
                    MarketAct::Quote { book, .. } => book,
                    _ => unreachable!("an order or a quote"),
                };
                let there = self.venues.iter().filter(|t| t.venue() == *at).count();
                // Use an out-of-range sentinel index so `trade_venues` only updates `self.results` for public items.
                let t = markets::Trade::read(env, &self.w, usize::MAX, there, act)?;
                self.held.extend(touches(env, &a));
                self.venues.push(t);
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
        // An action by itself brings all of its proofs: what a maker's alone can show is made where the batch is.
        let shown = std::mem::take(&mut alone.proofs).into_iter().collect::<Option<Vec<_>>>().ok_or("an action that leaves a claim to its maker")?;
        env.shows(alone.batch.claims(), &shown)?;
        alone.state.shown_to(env);
        alone.batch.run().map_err(|e| alone.unsigned.take().unwrap_or_else(|| format!("the ledger refuses it: {e:?}")))?;
        all_shown(env, alone.batch.claims(), &shown, Some(&alone.batches))
    });
    let good = if env.is_told() {
        Ok(())
    } else {
        // What an action brings when it is tried is not there yet.
        let had = (env.world.doors.clone(), env.world.evm_circuits.clone());
        let good = env.unnoted(alone);
        (env.world.doors, env.world.evm_circuits) = had;
        good
    };
    env.checked(|| good)?;
    env.takes()?;
    let r = w.try_append(|next| {
        let r = f(env, next, input)?;
        next.fits(env)?;
        finish(env)?;
        Ok(r)
    })?;
    w.state.shown_to(env);
    Ok(r)
}

/// Whether `proofs` show the claims, as whoever receives the proved batch asks it: from the bytes that go to the others.
fn all_shown(env: &mut Env, claims: &[Claim], proofs: &[Proof], memo: Option<&evm_vk_account::BatchMemo>) -> Result<(), String> {
    let read = |p: &Proof| {
        let mut w = BinWriter::new();
        crate::wire::write_claim_proof(&mut w, p)?;
        let b = w.finish();
        let mut r = BinReader::new(&b);
        read_claim_proof(&mut r).filter(|_| r.is_empty()).ok_or_else(|| "a proof that nobody else can read".to_string())
    };
    let proofs = proofs.iter().map(read).collect::<Result<Vec<Proof>, String>>()?;
    env.prepare(claims.iter().zip(&proofs))?;
    if stripped_in_draft(&env.world, &env.of, claims, &proofs, memo)?.is_empty() { Ok(()) } else { Err("a signature that nothing shows".into()) }
}

// --- A whole batch ---

/// What a batch's claims are checked by, beside the batch: the doors that were open in the course of it, and the circuits, the brains and the other chains as its state had them. Its proof comes when the next
/// batches are made, and by then the issuer may have spoken.
#[derive(Clone)]
struct Known {
    doors: BTreeMap<Digest, Vec<OpenDoor>>,
    evm_circuits: BTreeMap<Digest, Arc<LoadedSlabCircuit>>,
    brains: BTreeMap<Digest, Arc<Brain>>,
    seen: panzk_zkvm::solana_squared::market_evidence::Seen,
}

impl Known {
    fn of(world: &World) -> Self {
        Known { doors: world.doors.clone(), evm_circuits: world.evm_circuits.clone(), brains: world.agents.brains.clone(), seen: world.seen.clone() }
    }

    fn put(self, world: &mut World) -> Self {
        Known {
            doors: std::mem::replace(&mut world.doors, self.doors),
            evm_circuits: std::mem::replace(&mut world.evm_circuits, self.evm_circuits),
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
}

impl Assembled {
    /// Slot, rotation, deposits and ticket selection survive both replay encodings.
    /// Idle orders may be receipts here. Only `signed_inputs` gives the bytes to seal.
    pub(crate) fn settlement_public(&self) -> Result<PublicPart, String> {
        Ok(Idle::read(&self.script.public)?.0)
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
        self.as_made(env, public, |env| all_shown(env, self.batch.claims(), &self.proofs, None))
    }

    /// Whether a member, which makes none of the maker's own proofs, makes this batch of `public` again, and whoever follows makes the state after it from its script. Each compares what it
    /// comes to with what is signed ([`After`], where every `every`th state is signed whole); so does this, and it costs what the batch does and not what the ledger holds.
    pub fn replays(&self, env: &mut Env, pre: &DeskState, public: &PublicPart, blind: &[Unsealed], every: NonZeroU64) -> Result<(), String> {
        let read = PublicPart::from_bytes(&public.to_bytes())?;
        let drawn = std::mem::replace(&mut env.drawn, self.script.drawn);
        let had = std::mem::replace(env.checks.get_mut(), Checks::Noted(vec![]));
        let made = env.with_tables(&read, |env| run(env, pre, &read, blind, false, None, &Idle::default()));
        let Checks::Noted(checks) = std::mem::replace(env.checks.get_mut(), had) else { unreachable!("they are noted") };
        env.drawn = drawn;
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
        let script = Script { public: public_bytes, opened: blind.to_vec(), drawn: self.script.drawn, checks, epoch_openings: made.epoch_openings };
        let next = after(env, pre, &read, made.state, &header, &script, made.flow.as_ref(), &made.idle);
        let signed = After::of(&self.after, every).0;
        if After::of(&next, every).0 != signed {
            return Err("member replay made a different state".into());
        }
        let told = Script::from_bytes(&self.script.to_bytes()).ok_or("batch script does not round-trip")?;
        let replayed = again(env, pre, &told, &self.header).map_err(|e| format!("script replay failed: {e}"))?;
        if After::of(&replayed, every).0 != signed || replayed.ledger.commitment() != self.header.post_state {
            return Err("script replay made a different state".into());
        }
        Ok(())
    }

    /// Do `f`, which checks what this batch of `public` leaves to be shown, with what the node knew when the batch was made, whatever it made since.
    pub(crate) fn as_made<R>(&self, env: &mut Env, public: &PublicPart, f: impl FnOnce(&mut Env) -> R) -> R {
        let Some(known) = &self.known else { return env.with_tables(public, f) };
        let now = known.clone().put(&mut env.world);
        let r = env.with_tables(public, f);
        now.put(&mut env.world);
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
            if l1.inbox_record(seq)?.wire().to_entry()?.of != *deposit {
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
    // Include claims introduced outside an individual action trial before the seats see a header.
    env.custody_claims(made.batch.claims())?;
    let (zoda, coded) = publish(&made.data).map_err(why)?;
    let header = made.header(pre, zoda)?;
    let availability = Availability::open(&header, &made.data, &coded).map_err(why)?;
    let (public_bytes, original_inputs) = made.idle.script(public, made.flow.as_ref())?;
    let Run { idle, place, batch, tape, data, proofs, deposits, exits, state, results, ran, meter, flow_paid, flow_owed, flow, epoch_openings } = made;
    let script = Script { public: public_bytes, opened: blind.to_vec(), drawn: env.drawn, checks, epoch_openings };
    let after = after(env, pre, public, state, &header, &script, flow.as_ref(), &idle);
    let known = (!batch.claims().is_empty()).then(|| Known::of(&env.world));
    Ok((Assembled { known, original_inputs, place, inbox: pre.ledger.inbox, header, batch, tape, data, availability, proofs, deposits, exits, after, script, results, ran, meter, flow_paid, flow_owed }, coded))
}

/// The state after the batch with the certified header `h`, by its script: what [`assemble`] made, with none of its checks. Who has it from somebody else compares its [`DeskState::made`] with the one
/// that the committee signed.
pub fn again(env: &mut Env, pre: &DeskState, script: &Script, h: &Header) -> Result<DeskState, String> {
    let (public, idle) = Idle::read(&script.public)?;
    let drawn = std::mem::replace(&mut env.drawn, script.drawn);
    *env.checks.get_mut() = Checks::Told(script.checks.iter().copied().collect());
    let made = env.with_tables(&public, |env| run(env, pre, &public, &script.opened, false, Some(&script.epoch_openings), &idle));
    let told = std::mem::take(env.checks.get_mut());
    env.drawn = drawn;
    let made = made?;
    if !matches!(told, Checks::Told(l) if l.is_empty()) || made.header(pre, h.zoda)? != *h {
        return Err("a script that does not make the batch".into());
    }
    Ok(after(env, pre, &public, made.state, h, script, made.flow.as_ref(), &idle))
}

/// The state that a batch leaves, when its header is known.
fn after(env: &Env, pre: &DeskState, public: &PublicPart, mut state: DeskState, h: &Header, script: &Script, flow: Option<&Digest>, idle: &Idle) -> DeskState {
    (state.seq, state.inbox_chain, state.tip, state.trail) = (pre.seq + 1, h.inbox_chain, h.tip, h.leaves(&HostKeccak256));
    state.seats.give(env, pre.seq, &public.seats);
    state.seats.take(env, pre.seq, &public.keys);
    state.seats.take_steps(env, pre.seq, &public.step_keys);
    state.seats.take_slabs(env, pre.seq, &public.slabs, public.tickets_given, public.tickets_without.map(|w| (w, &public.silent_words[..])), &public.open_tickets);
    state.seats.take_window(public.slot_window.as_ref());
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
                    change: None, keeper_cap_hex: None, admission_hex: None,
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
    let mut d = Draft::new(env, pre, &next).or_else(|_| Draft::new(env, pre, &[]))?;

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
        } else if is_forced(&entry.brings) || env.custody.is_none() && L1EpochEnvelope::from_bytes(&entry.brings).is_err() {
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
        let r = match unhex("opened_ggm_hex", holds)? {
            b if b.is_empty() => Err("the envelope holds nothing".to_string()),
            b => d.run_opened_ggm_bytes(env, &b, None),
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
    let rollback = (!d.swaps.is_empty() || !d.trades.is_empty()).then(|| (d.w.clone(), d.results.clone()));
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
        for idx in d.swaps.iter().filter_map(|s| s.item).chain(d.trades.iter().filter_map(|t| t.item)) {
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
    d.trade_venues(env, prove);
    let told = std::mem::take(&mut d.results);
    results
        .iter_mut()
        .zip(&placed)
        .filter(|(_, p)| **p)
        .zip(told.into_iter().take(placed_public_count))
        .for_each(|((r, _), t)| *r = t);

    let (deposits, flow_paid, flow_owed) = (d.deposits, d.flow_paid, d.flow_owed);
    let Work { history, mut batch, proofs, mut state, gone, book, .. } = d.w;
    let doors = state.doors_digest(env);
    book.seal(&mut state.names, &state.studio, &doors, &mut batch, pre.seq)?;
    let mut tape = batch.proving_tape();
    // The run is given them with the rest of its advice, and nothing in the tape points to them.
    let accounts = accounts_beside(&tape, &state.svm, &gone)?;
    // The recovery readers locate names and account images from the end.
    // Keep those trailers last. Recursive jobs use the ordinary step tape.
    let proofs = if prove {
        let proofs: Vec<Proof> = proofs
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .ok_or_else(|| "missing proof for a claim".to_string())?;
        if proofs.len() != tape.claims.len() {
            return Err(format!("{} proofs for {} claims", proofs.len(), tape.claims.len()));
        }
        if env.venues && !proofs.iter().any(crate::core::is_taken_in) {
            let shown: Vec<_> = proofs.iter().map(Some).collect();
            mosaic::attach(&mut tape, &shown)?;
        }
        proofs
    } else {
        if proofs.len() != tape.claims.len() {
            return Err(format!("{} proof slots for {} claims", proofs.len(), tape.claims.len()));
        }
        let shown: Vec<_> = proofs.iter().map(Option::as_ref).collect();
        if env.venues && !shown.iter().flatten().any(|p| crate::core::is_taken_in(p)) {
            mosaic::attach(&mut tape, &shown)?;
        }
        proofs.into_iter().flatten().collect()
    };
    history.finish(&mut state);
    tape.far.extend(crate::da::recovery::beside(pre, &state)?);
    tape.far.extend(book.published());
    tape.far.extend(accounts);
    let data = tape.published();
    let exits: Vec<Exit> = tape.exits.iter().map(Exit::of).collect();
    let place = pre.place(env, public.slot).ok_or("a batch in a slot that is over")?;
    state.ledger = batch.ledger().clone();
    let flow = env.world.flow.as_ref().map(|o| o.canonical_digest());
    Ok(Run { idle, place, batch, tape, data, proofs, deposits, exits, state, results, ran, meter, flow_paid, flow_owed, flow, epoch_openings })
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
    let (mut there, mut gone) = (BTreeMap::new(), Vec::new());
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
            11 => 36,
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
            14 => 20,
            15 => 8,
            _ => return None,
        };
        t = w.get(len..)?;
    }
    Some((Told { deposits, exits, accounts: there.into_iter().chain(gone).collect() }, t))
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

/// The accounts that came down, changed or went home in a batch, by its published data. `None` when they are not the ones its tape has the digests of.
pub fn accounts_of(data: &[u8]) -> Option<Vec<([u8; 32], Held)>> {
    let told = told_of(data)?.accounts;
    if told.is_empty() {
        return Some(vec![]);
    }
    let (rest, count) = data.split_last_chunk::<8>()?;
    let from = rest.len().checked_sub(usize::try_from(u64::from_le_bytes(*count)).ok()?.checked_mul(8)?)?;
    let mut r = BinReader::new(&rest[from..]);
    let all = (0..r.u32()?).map(|_| Some((r.fixed()?, Held::read(&mut r)?))).collect::<Option<Vec<([u8; 32], Held)>>>()?;
    told.iter().copied().eq(all.iter().map(|(k, h)| (key_of(k), h.digest()))).then_some(all)
}

/// The names that a batch registered or changed, as it left them, the letters in it, and its pieces, by its published data. `None` for data that is no batch's.
pub fn names_of(data: &[u8]) -> Option<names::Published> {
    let after = if told_of(data)?.accounts.is_empty() { 0 } else { usize::try_from(u64::from_le_bytes(*data.last_chunk::<8>()?)).ok()?.checked_add(1)? };
    names::published_in(data, after)
}

#[cfg(all(test, feature = "litesvm-backend"))]
mod tests {
    use super::*;

    mod across_tests;
    mod epoch_rotation;
    mod child_tests;
    mod naming;
    mod doors_tests;
    mod flow_orders_tests;
    mod locked_generated;
    mod locked_tests;
    mod private_lane;
    mod proved_tests;
    mod sweep;
    mod venues_replay;
    mod work_parity;
    use crate::cli::{KeygenOptions, generate_cluster_configs};
    use crate::config::load_ed25519_signing_key;
    use dreggference_wire::pool5::pool5_pk_prf;
    use panzk_zkvm::solana_squared::flow_curve::{FlowKeyDeal, FlowSeatSecret};
    use dsig_realcrypto::mlkem_diversified::Wallet;
    use panzk_zkvm::solana_squared::shielded_amm::NoteRecord;

    use crate::holder::Holder;
    use panzk_zkvm::solana_squared::shielded_note::flow_order_binding;
    use panzk_zkvm::solana_squared::step::{HiddenBatch, Keys};

    const SOL: u64 = 1_000_000_000;

    #[test]
    fn note_history_shares_completed_pages_and_seeks_across_epochs() {
        let rows: Vec<_> = (0u64..4353).map(|i| {
            let mut nf = [0u8; 32];
            nf[..8].copy_from_slice(&i.to_le_bytes());
            (nf, i / 163)
        }).collect();
        let mut log = Arc::new(NoteLog::default());
        for chunk in rows.chunks(119) {
            let prefix = log.clone();
            Arc::make_mut(&mut log).append(chunk);
            assert!(prefix.iter().eq(rows[..prefix.len()].iter()));
            assert!(log.iter().eq(rows[..log.len()].iter()));
            if prefix.len() >= 128 {
                assert!(std::ptr::eq(prefix.iter().next().unwrap(), log.iter().next().unwrap()));
            }
            for offset in [0, 127, 128, 511, 4095, log.len(), usize::MAX] {
                assert!(log.iter().skip(offset).eq(rows[..log.len()].iter().skip(offset)));
            }
            for epoch in 0..30 {
                let before = |x: &(Hash, u64)| x.1 < epoch;
                assert_eq!(log.partition_point(before), rows[..log.len()].partition_point(before));
            }
        }
    }

    #[test]
    fn draft_membership_matches_ordered_spends_across_rollback_and_epochs() {
        let prefix = vec![([1; 32], 0), ([2; 32], 0), ([3; 32], 1)];
        let existing = NoteLog::from(prefix.clone());
        let mut accepted = DraftHistory::default();
        let mut trial = accepted.clone();
        assert!(trial.prefix.get().is_none());
        let check = |history: &DraftHistory, log: &[(Hash, u64)]| {
            for n in 0..=9 {
                let nf = [n; 32];
                assert_eq!(history.contains(&existing, &nf), log.iter().any(|x| x.0 == nf));
            }
        };
        check(&trial, &prefix);
        let index = Arc::clone(&accepted.prefix);
        assert!(index.get().is_some());
        trial.spend([[4; 32], [5; 32]], 1);
        let mut log = prefix.clone();
        log.extend([([4; 32], 1), ([5; 32], 1)]);
        check(&trial, &log);
        check(&accepted, &prefix);
        accepted = trial;
        let mut discarded = accepted.clone();
        discarded.spend([[6; 32], [7; 32]], 2);
        assert!(discarded.contains(&existing, &[7; 32]));
        drop(discarded);
        check(&accepted, &log);
        accepted.spend([[8; 32], [9; 32]], 2);
        log.extend([([8; 32], 2), ([9; 32], 2)]);
        check(&accepted, &log);
        assert!(Arc::ptr_eq(&index, &accepted.prefix));
        assert_eq!(accepted.added.spent, log[prefix.len()..]);
    }

    #[test]
    fn ordinary_trials_share_history_and_idle_net_still_prunes() {
        let dir = tempfile::tempdir().unwrap();
        let options = KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, pool: true, ..KeygenOptions::new(dir.path().join("net")) };
        let m = generate_cluster_configs(&options).unwrap().manifest;
        let mut env = Env::new(&m, None, dir.path()).unwrap();
        let mut pre = DeskState::genesis(&env, &m).unwrap();
        pre.window.push(Resting { intent: [9; 32], until: 0 });
        let mut d = Draft::new(&mut env, &pre, &[]).unwrap();
        let shared = |w: &Work| {
            assert!(Arc::ptr_eq(w.state.notes.as_ref().unwrap(), pre.notes.as_ref().unwrap()));
            assert!(Arc::ptr_eq(&w.state.leaves, &pre.leaves));
            assert!(Arc::ptr_eq(&w.state.spent, &pre.spent));
            assert!(w.history.prefix.get().is_none());
        };
        tried(&mut env, &mut d.w, |_, w| {
            shared(w);
            w.batch.tick();
            Ok(())
        }).unwrap();
        shared(&d.w);
        assert_eq!(d.w.state.window.len(), 1);
        d.net(&mut env, &PublicPart::default(), false).unwrap();
        assert!(d.w.state.window.is_empty());
        assert_eq!(pre.window.len(), 1);

        // Exercise the log boundary with synthetic commitments and nullifiers.
        // The state before clearing keeps its own prefix and its accepted draft tail.
        let mut w = d.w;
        w.state.leaves = Arc::new(vec![[1; 32]].into());
        w.state.spent = Arc::new(vec![([2; 32], 0)].into());
        let original = w.state.clone();
        let before = original.to_bytes();
        let append = |w: &mut Work, n: u8| {
            let cm = [n; 32];
            let notes = w.state.notes.as_deref().unwrap().clone();
            w.notes_made(&env, notes, [cm], vec![a_record(&cm)], true);
            w.history.spend([[n + 1; 32]], 1);
        };
        append(&mut w, 3);
        let mut clearing = w.clone();
        append(&mut clearing, 5);
        assert!(clearing.is_spent(&[6; 32]));
        drop(clearing);
        append(&mut w, 7);
        assert!(!w.is_spent(&[6; 32]));
        assert_eq!(w.state.records.pool.iter().map(|r| r.leaf_index).collect::<Vec<_>>(), [1, 2]);
        let mut expected = w.state.clone();
        expected.leaves = Arc::new(vec![[1; 32], [3; 32], [7; 32]].into());
        expected.spent = Arc::new(vec![([2; 32], 0), ([4; 32], 1), ([8; 32], 1)].into());
        w.history.finish(&mut w.state);
        assert_eq!(w.state.to_bytes(), expected.to_bytes());
        assert_eq!(original.to_bytes(), before);
    }

    #[test]
    fn envelope_fee_is_signed_debited_once_and_required_before_execution() {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
        let env = |n: u8| Env::new(&made.manifest, None, &dir.path().join(n.to_string())).unwrap();
        let member = env(2);
        let state = DeskState::genesis(&member, &made.manifest).unwrap();
        let mut t = Two::new(env(1), member, state);
        let signer = SigningKey::from_bytes(&[0x31; 32]);
        let payer = signer.verifying_key().to_bytes();
        let vk = vk_of(&VkDesc::Signer(payer));
        let key = home_of(&vk, None, &PLAIN, 0);
        let create = MempoolAction::CreateAccount { vk, commitment: PLAIN, number: 0, signer_pubkey_hex: Some(hex::encode(payer)) };
        t.batch(&[(address_of(&key), SOL)], vec![create], &[]);
        let pre = &t.state;
        let wire = SingleUseTicketEnvelope { epoch: 1, slab_id: 0, ticket_j: 4, blind_token: None, ciphertext: vec![42; 32], owned: None }.to_bytes();
        let message = |slot, fee| envelope_fee_message(&t.member.inst, &pre.ledger, slot, &payer, &wire, fee);
        let fee = 7_001;
        let slot = pre.ledger.slot + 1;
        let sig = hex::encode(signer.sign(&message(slot, fee).unwrap()).to_bytes());
        let pk = hex::encode(payer);
        let envelope = |bytes: &[u8], payer_pubkey_hex, fee, fee_signature_hex| PublicItem::from(MempoolAction::SealedGgEnvelope {
            envelope_wire_hex: hex::encode(bytes), payer_pubkey_hex, fee, fee_signature_hex,
        });
        let item = envelope(&wire, Some(pk.clone()), fee, Some(sig.clone()));
        let recipient = [0x74; 32];
        let new_vk = vk_of(&VkDesc::Signer(recipient));
        let new_key = home_of(&new_vk, None, &PLAIN, 0);
        let inner = MempoolAction::CreateAccount { vk: new_vk, commitment: PLAIN, number: 0, signer_pubkey_hex: Some(hex::encode(recipient)) };
        let public = PublicPart {
            slot: pre.tip.slot + 1, inbox: pre.ledger.inbox, items: vec![item.clone()], open_tickets: vec![4],
            opened_ggm_hex: vec![hex::encode(serde_json::to_vec(&inner).unwrap())], ..PublicPart::default()
        };
        let balance = |state: &DeskState| {
            let a = vk_account(&state.ledger, &key).unwrap();
            (net(&a.port, NATIVE), a.nonce, state.ledger.fees)
        };
        let mut other = wire.clone();
        *other.last_mut().unwrap() ^= 1;
        let wrong = hex::encode(signer.sign(&message(slot + 1, fee).unwrap()).to_bytes());
        for bad in [
            envelope(&wire, None, fee, Some(sig.clone())),
            envelope(&wire, Some(pk.clone()), fee, None),
            envelope(&wire, Some(pk.clone()), 0, Some(sig.clone())),
            envelope(&wire, Some(pk.clone()), fee + 1, Some(sig.clone())),
            envelope(&wire, Some(pk.clone()), SOL + 1, Some(sig.clone())),
            envelope(&wire, Some(pk.clone()), fee, Some(wrong)),
            envelope(&other, Some(pk.clone()), fee, Some(sig.clone())),
        ] {
            let p = PublicPart { items: vec![bad, item.clone()], ..public.clone() };
            let rejected = assemble(&mut t.sequencer, pre, &p, &[], true).unwrap();
            assert!(rejected.results.iter().all(Result::is_err));
            assert_eq!(balance(&rejected.after), balance(pre));
            assert!(rejected.after.ledger.get(&new_key).is_none());
        }
        assert!(message(slot, SOL + 1).is_err());
        let anonymous: MempoolAction = serde_json::from_value(json!({
            "kind": "sealed_gg_envelope", "envelope_wire_hex": hex::encode(&wire)
        })).unwrap();
        let legacy = PublicPart { items: vec![anonymous.into()], ..public.clone() };
        let free = assemble(&mut t.sequencer, pre, &legacy, &[], true).unwrap();
        assert!(free.results[0].is_ok() && free.after.ledger.get(&new_key).is_some());
        assert_eq!(balance(&free.after), balance(pre));
        let absent = PublicPart { opened_ggm_hex: vec![], ..public.clone() };
        assert_eq!(balance(&assemble(&mut t.sequencer, pre, &absent, &[], true).unwrap().after), balance(pre));
        let empty = PublicPart { opened_ggm_hex: vec![String::new()], ..public.clone() };
        let void = assemble(&mut t.sequencer, pre, &empty, &[], true).unwrap();
        assert!(void.results[0].is_err());
        assert_eq!(fees_collected(pre, &void.after), fee, "opening consumes the fee even for an empty payload");
        let paid = assemble(&mut t.sequencer, pre, &public, &[], true).unwrap();
        assert!(paid.results[0].is_ok(), "{:?}", paid.results);
        assert!(paid.after.ledger.get(&new_key).is_some());
        let (before, nonce, fees) = balance(pre);
        assert_eq!(balance(&paid.after), (before - i128::from(fee), nonce + 1, fees + fee));
        let replay = assemble(&mut t.member, pre, &public, &[], false).unwrap();
        assert_eq!(paid.header, replay.header);
        let next = PublicPart { slot: paid.after.tip.slot + 1, ..public };
        let stale = assemble(&mut t.sequencer, &paid.after, &next, &[], true).unwrap();
        assert!(stale.results[0].is_err());
        assert_eq!(balance(&stale.after), balance(&paid.after));
    }

    #[test]
    fn snapshot_changes_only_detach_the_edited_slab() {
        let mut old = Seats::default();
        for id in [1, 2] {
            Arc::make_mut(&mut old.slabs).insert(id, Arc::new(Slab { words: [(0, vec![7; 128])].into(), ..Default::default() }));
        }
        let mut next = old.clone();
        assert!(Arc::ptr_eq(&old.slabs, &next.slabs));
        Arc::make_mut(Arc::make_mut(&mut next.slabs).get_mut(&1).unwrap()).words.insert(1, vec![9; 128]);
        assert!(Arc::ptr_eq(&old.slabs[&2], &next.slabs[&2]));
        assert!(!old.has_slab(1, 1) && next.has_slab(1, 1));
    }

    #[test]
    fn offered_tickets_track_the_current_draft() {
        let dir = tempfile::tempdir().unwrap();
        let options = KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) };
        let manifest = generate_cluster_configs(&options).unwrap().manifest;
        let mut env = Env::new(&manifest, None, dir.path()).unwrap();
        let pre = DeskState::genesis(&env, &manifest).unwrap();
        let mut draft = Draft::new(&mut env, &pre, &[]).unwrap();
        for ticket_j in 0..1000 {
            let e = SingleUseTicketEnvelope { epoch: 1, slab_id: 2, ticket_j, blind_token: None, ciphertext: vec![42; 2471], owned: None };
            let bytes = e.to_bytes();
            assert_eq!(bytes.len(), 2500);
            let item = MempoolAction::SealedGgEnvelope {
                envelope_wire_hex: hex::encode(bytes), payer_pubkey_hex: None, fee: 0, fee_signature_hex: None,
            };
            assert!(!draft.has_offered_ticket((2, ticket_j)));
            draft.offer(&mut env, item.into()).unwrap();
            assert!(draft.has_offered_ticket((2, ticket_j)));
        }
        assert!(draft.has_offered_ticket((2, 417)));
        assert!(!draft.has_offered_ticket((1, 417)));
        let mut rebuilt = Draft::new(&mut env, &pre, &[]).unwrap();
        for item in draft.items().iter().step_by(2) {
            rebuilt.offer(&mut env, item.clone()).unwrap();
        }
        for j in 0..1000 {
            assert_eq!(rebuilt.has_offered_ticket((2, j)), j % 2 == 0);
        }
        let mut replay = Draft::new(&mut env, &pre, &[]).unwrap();
        for item in draft.items() {
            replay.apply_item(&mut env, Cow::Borrowed(item)).unwrap();
        }
        assert!(!replay.is_empty());
        assert!(replay.items().is_empty());
        assert_eq!(replay.results, draft.results);
        assert_eq!(replay.bytes, draft.bytes);
    }

    #[test]
    fn ticket_receipts_and_json_lengths_match_the_wire_oracles() {
        let envelope = |slab_id, ticket_j| {
            let e = SingleUseTicketEnvelope { epoch: 1, slab_id, ticket_j, blind_token: None, ciphertext: vec![42; 32], owned: None };
            PublicItem::from(MempoolAction::SealedGgEnvelope {
                envelope_wire_hex: hex::encode(e.to_bytes()), payer_pubkey_hex: None, fee: 0, fee_signature_hex: None,
            })
        };
        let mut plain = PublicItem::from(MempoolAction::CreateAccount { vk: [1; 4], commitment: [2; 4], number: 3, signer_pubkey_hex: None });
        plain.seed_hex = Some(String::from("escaped\n\"雪"));
        plain.paid_hex = Some(String::new());
        let items = vec![plain.clone(), envelope(0, 1), plain, envelope(2, 1), envelope(0, 1), envelope(2, 1), envelope(0, 4)];
        let placed = [false, false, true, true, true, true, true];
        let map = ticket_results(&items, &placed);
        assert_eq!(map.get(&1), Some(&None));
        for ticket in [4, tickets::number((2, 1)), 1, 7] {
            let old = items.iter().position(|i| envelope_of(&i.action).is_some_and(|e| tickets::number(tickets::ticket_of(&e)) == ticket));
            assert_eq!(map.get(&ticket).copied(), old.map(|i| placed[i].then(|| placed[..i].iter().filter(|p| **p).count())));
        }
        for item in &items {
            assert_eq!(item_size(item).unwrap(), serde_json::to_vec(item).unwrap().len());
        }
        let all = PublicPart {
            slot: 1, inbox: 2, deposits: vec!["ab".into()], items, prices: [3, 4, 5],
            rotation: Some(crate::l1::clean::Rotation { committee: [6; 32], epoch_key_hash: [7; 32] }),
            keys: vec!["cd".into()], seats: vec!["ef".into()], slabs: vec!["01".into()], tickets_given: Some((8, 9)),
            tables: vec![(10, "23".into())], flow_items: vec![1, 2], open_tickets: vec![4, 5],
            ..PublicPart::default()
        };
        for mut p in [PublicPart::default(), all] {
            let sealed = p.to_bytes();
            assert_eq!(p.inputs(), sealed);
            p.flow_paid_hex = Some("45".into());
            assert_eq!(p.inputs(), sealed);
            p.flow_shares_hex.push("67".into());
            p.opened_ggm_hex.push("89".into());
            assert_eq!(p.inputs(), sealed);
        }
    }

    /// The sequencer, which proves, and a member, which has neither the faucet's key nor the proofs, make the same header of a batch; its
    /// data says what it took in and paid; and its state reads back.
    struct Two {
        sequencer: Env,
        member: Env,
        state: DeskState,
        /// Of every batch so far, as a wallet's server has them.
        records: Vec<ShieldedRecordWire>,
        /// The members' shares of the key that orders of the flow curve are encrypted to.
        seats: Vec<FlowSeatSecret>,
    }

    impl Two {
        fn new(mut sequencer: Env, mut member: Env, state: DeskState) -> Self {
            let deal = FlowKeyDeal::deal_seeded([0x42; 32], 4, 3, 0, 0).unwrap();
            [&mut sequencer, &mut member].into_iter().filter_map(|e| e.pool.as_mut()).for_each(|p| p.flow_key = Some(deal.epoch_key.clone()));
            Two { sequencer, member, state, records: vec![], seats: deal.seat_secrets }
        }

        fn batch(&mut self, deposits: &[([u8; 32], u64)], actions: Vec<MempoolAction>, blind: &[Unsealed]) -> Assembled {
            self.take(deposits.iter().map(|(to, n)| Entry { of: Deposit::value(*n, solana_key(to)), brings: vec![] }).collect(), actions, blind)
        }

        fn take(&mut self, entries: Vec<Entry>, actions: Vec<MempoolAction>, blind: &[Unsealed]) -> Assembled {
            // The faucet signs for its payment's place among the others.
            let faucet = |a: &MempoolAction| matches!(a, MempoolAction::ShieldedFaucet { .. });
            let flows = |a: &MempoolAction| matches!(a, MempoolAction::FlowCurveOrder { .. });
            let mut draft = actions.iter().any(|a| faucet(a) || flows(a)).then(|| Draft::new(&mut self.sequencer, &self.state, &entries).unwrap());
            // The places in the batch of what the draft took: a sequencer's batch has nothing else.
            let (mut items, mut placed) = (Vec::new(), Vec::new());
            for action in actions {
                let seed = faucet(&action).then(|| hex::encode([3; 32]));
                let item = draft.as_ref().map_or_else(|| Ok(action.clone().into()), |d| d.item(&self.sequencer, action.clone(), seed)).unwrap();
                // One that is refused is in the batch all the same, where it does nothing.
                match draft.as_mut().map(|d| d.offer(&mut self.sequencer, item.clone())) {
                    Some(Ok(())) => placed.push(items.len() as u32),
                    Some(Err(e)) => println!("item {} is refused: {e}", items.len()),
                    None => {}
                }
                items.push(item);
            }
            // What the owners gave the sequencer to pay them by, no batch has.
            let slot = self.state.tip.slot + 1;
            items.iter_mut().for_each(|i| drop(self.sequencer.keep_cap(&mut i.action, slot)));
            assert!(items.iter().all(|i| !matches!(&i.action, MempoolAction::FlowCurveOrder { keeper_cap_hex: Some(_), .. })));
            let mut public = PublicPart {
                slot,
                inbox: self.state.ledger.inbox,
                deposits: entries.iter().map(|e| hex::encode(e.to_bytes())).collect(),
                prices: [1, 1, 1_000],
                keys: vec![],
                seats: vec![],
                tables: self.sequencer.tables_in(&items),
                items,
                ..PublicPart::default()
            };
            // Three of the four seats open the sum of the orders that can be paid.
            public.flow_items = draft.as_ref().map(|d| d.flow_items(&self.sequencer, &BTreeSet::new())).unwrap_or_default().into_iter().map(|i| placed[i as usize]).collect();
            if let Some((sum, _)) = sum_of(&self.member, &public).unwrap() {
                let pool_env = self.member.pool.as_ref().unwrap();
                if pool_env.zero_leak_clearing {
                    let deal = FlowKeyDeal::deal_seeded([0x42; 32], 4, 3, 0, 0).unwrap();
                    let reserve = !pool_env.shielded.on_l1();
                    let (cert, _, _) = panzk_zkvm::solana_squared::flow_zero_leak::run_zero_leak_clearing(
                        &deal,
                        &[1, 2, 3],
                        &sum,
                        self.state.seq,
                        &pool_env.ladder,
                        reserve,
                        &[0xA1; 32],
                    )
                    .unwrap();
                    assert!(public.flow_shares_hex.is_empty());
                    public.flow_clearing_hex = Some(hex::encode(cert.to_bytes()));
                    public.flow_paid_hex = assemble(&mut self.sequencer, &self.state, &public, blind, true).unwrap().flow_paid.map(hex::encode);
                } else {
                    public.flow_shares_hex = self.seats[1..].iter().map(|s| hex::encode(s.partial_decrypt(&sum, self.state.seq).unwrap().to_bytes())).collect();
                    let shares: Vec<_> = self.seats[1..].iter().map(|s| s.partial_decrypt(&sum, self.state.seq).unwrap()).collect();
                    let demand = reconstruct_excess_demand(pool_env.flow_key.as_ref().unwrap(), &sum, self.state.seq, &shares).unwrap();
                    println!("{} orders, lots at the clearing tick: {}", public.flow_items.len(), FlowClearedSummary::from_excess_demand(&demand, 0).matched_lots);
                    public.flow_paid_hex = assemble(&mut self.sequencer, &self.state, &public, blind, true).unwrap().flow_paid.map(hex::encode);
                }
            }
            // The member has its proofs checked beside it: it comes to all of them in one pass, and makes the batch in the next.
            let read = PublicPart::from_bytes(&public.to_bytes()).unwrap();
            let mut pass = || checked::deferring(|| assemble(&mut self.member, &self.state, &read, blind, false));
            let b = pass().or_else(|jobs| {
                jobs.into_iter().for_each(checked::Job::run);
                pass()
            });
            let b = b.expect("the first pass comes to every proof").unwrap();
            let a = assemble(&mut self.sequencer, &self.state, &public, blind, true).unwrap();
            assert_eq!(a.header, b.header);
            if self.sequencer.venues {
                let began = std::time::Instant::now();
                a.replays(&mut self.sequencer, &self.state, &public, blind, NonZeroU64::MAX).unwrap();
                println!("made again by both ways in {:?}", began.elapsed());
            }
            // The member has the whole state after it, though it proved nothing, and so has whoever is told what the checks came to.
            let told = Script::from_bytes(&a.script.to_bytes()).unwrap();
            let c = again(&mut self.member, &self.state, &told, &a.header).unwrap();
            assert_eq!((b.after.to_bytes(), c.to_bytes()), (a.after.to_bytes(), a.after.to_bytes()));
            // Whoever opened the sum with other members' shares, and has randomness of its own, has the same state after it. Where a keeper pays the orders its proof is another; and where their owners settle them
            // there is none, and what the batch cleared at is the same to the byte.
            if !public.flow_shares_hex.is_empty() {
                let (sum, _) = sum_of(&self.member, &public).unwrap().unwrap();
                let mut other = PublicPart { flow_paid_hex: None, ..public.clone() };
                other.flow_shares_hex = self.seats[..3].iter().map(|s| hex::encode(s.partial_decrypt(&sum, self.state.seq).unwrap().to_bytes())).collect();
                let own = std::mem::replace(&mut self.sequencer.entropy, [0x5A; 32]);
                other.flow_paid_hex = assemble(&mut self.sequencer, &self.state, &other, blind, true).unwrap().flow_paid.map(hex::encode);
                let o = assemble(&mut self.sequencer, &self.state, &other, blind, true).unwrap();
                self.sequencer.entropy = own;
                assert!(other.flow_shares_hex != public.flow_shares_hex && (public.flow_paid_hex.is_none() || (other.flow_paid_hex != public.flow_paid_hex) == self.member.keeps_caps()));
                assert_eq!((o.header, o.after.to_bytes()), (a.header, a.after.to_bytes()));
                // Without the shares it is another state, or none.
                let shut = PublicPart { flow_shares_hex: vec![], ..public.clone() };
                let bare = Script { public: shut.to_bytes(), ..told.clone() };
                assert!(again(&mut self.member, &self.state, &bare, &a.header).map_or(true, |s| s.made != a.after.made));
            }
            if public.flow_clearing_hex.is_some() {
                let (sum, _) = sum_of(&self.member, &public).unwrap().unwrap();
                let pool_env = self.member.pool.as_ref().unwrap();
                let deal = FlowKeyDeal::deal_seeded([0x42; 32], 4, 3, 0, 0).unwrap();
                let reserve = !pool_env.shielded.on_l1();
                let (other_cert, _, _) = panzk_zkvm::solana_squared::flow_zero_leak::run_zero_leak_clearing(
                    &deal,
                    &[0, 1, 2],
                    &sum,
                    self.state.seq,
                    &pool_env.ladder,
                    reserve,
                    &[0xB2; 32],
                )
                .unwrap();
                let mut other = PublicPart { flow_paid_hex: None, flow_clearing_hex: Some(hex::encode(other_cert.to_bytes())), ..public.clone() };
                let own = std::mem::replace(&mut self.sequencer.entropy, [0x5A; 32]);
                other.flow_paid_hex = assemble(&mut self.sequencer, &self.state, &other, blind, true).unwrap().flow_paid.map(hex::encode);
                let o = assemble(&mut self.sequencer, &self.state, &other, blind, true).unwrap();
                self.sequencer.entropy = own;
                assert_ne!(other.flow_clearing_hex, public.flow_clearing_hex);
                assert_eq!((o.header, o.after.to_bytes()), (a.header, a.after.to_bytes()));
                // Without the zero-leak certificate it is another state, or none.
                let shut = PublicPart { flow_clearing_hex: None, ..public.clone() };
                let bare = Script { public: shut.to_bytes(), ..told.clone() };
                assert!(again(&mut self.member, &self.state, &bare, &a.header).map_or(true, |s| s.made != a.after.made));
            }
            // Another script makes another state, or none.
            let bends: [fn(&mut Script); 3] = [|s| s.checks.push(true), |s| s.checks.iter_mut().for_each(|c| *c = !*c), |s| s.drawn = Some([7; 4])];
            for bend in bends {
                let mut other = told.clone();
                bend(&mut other);
                assert!(again(&mut self.member, &self.state, &other, &a.header).map_or(true, |s| s.made != a.after.made));
            }
            assert_eq!(a.meter, b.meter);
            assert_eq!((&a.ran, a.results.iter().map(Result::is_ok).collect::<Vec<_>>()), (&b.ran, b.results.iter().map(Result::is_ok).collect()));
            assert_eq!(flows_of(&a.data).unwrap(), (a.tape.deposits.clone(), a.exits.clone()));
            let bytes = a.after.to_bytes();
            let again = DeskState::from_bytes(&self.member, &bytes).unwrap();
            assert_eq!((again.to_bytes(), again.ledger.commitment()), (bytes, a.header.post_state));
            // Whoever has the data has the accounts that the batch changed, as the state has them.
            let accounts = accounts_of(&a.data).unwrap();
            assert!(accounts.iter().all(|(k, h)| a.after.svm.get(k) == Some(h) || a.exits.iter().any(|x| x.recipient == *k && x.data == h.digest())));
            // The claims of the batch have their proofs, as the others read them: each is of the kind that was written, and writes itself again.
            let written: Vec<Vec<u8>> = a.proofs.iter().map(|p| crate::wire::encode_claim_proof(p).unwrap()).collect();
            let proofs: Vec<Proof> = written.iter().map(|b| crate::wire::decode_claim_proof(b).expect("a proof that reads back")).collect();
            assert!(proofs.iter().zip(&written).all(|(p, b)| crate::wire::encode_claim_proof(p).unwrap() == *b));
            self.member.prepare(a.batch.claims().iter().zip(&proofs)).unwrap();
            assert!(self.member.with_tables(&read, |env| stripped(&env.world, &env.of, a.batch.claims(), &proofs)).unwrap().is_empty());
            self.state = a.after.clone();
            self.records.extend(a.after.records.pool.clone());
            a
        }

        fn commitment(&self, k: &Root) -> Digest {
            self.state.ledger.get(k).unwrap().as_vk().unwrap().commitment
        }
    }

    const COUNTERS: [u8; 32] = [0xC0; 32];
    const COUNTER: [u8; 32] = [0xC1; 32];
    const HELD: u64 = 5_000_000;

    /// The counter goes down, is counted on by messages of a signer here and of L1's queue, and leaves. What the program or the ledger refuses changes
    /// nothing, and an entry that cannot be here goes back.
    /// Whoever is paid by a link has no account: it is made with the payment, and so is that of whoever takes it. A payment to an account that is there asks for none.
    #[test]
    fn an_account_is_made_with_the_payment_into_it() {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, pool: false, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
        let env = |n: u8| Env::new(&made.manifest, None, &dir.path().join(n.to_string())).unwrap();
        let (sequencer, member) = (env(1), env(2));
        let state = DeskState::genesis(&member, &made.manifest).unwrap();
        let mut t = Two::new(sequencer, member, state);
        let (inst, plain) = (t.member.inst, [1, 0, 0, 0]);
        let of = |n: u8| {
            let k = Keys::new([n; 32]);
            (home_of(&k.vk(), None, &plain, 0), k)
        };
        let (a, link, b) = (of(1), of(2), of(3));
        let pays = |from: &(Root, Keys), to: &(Root, Keys), nonces: [u64; 2], slot: u64, n: u64, made: bool| {
            let (salt, keys) = ([n, slot, 7, 7], [from.0, to.0]);
            let tx = tx_of(&salt, &[], keys.into_iter());
            let sign = |k: &(Root, Keys), nonce: u64, n: i64| {
                let leg = Claim::Leg { tx, key: k.0, commitment: plain, moves: Moves::lamports(n), before: plain, vk: k.1.vk(), nonce, slot };
                hex::encode(k.1.sign(nonce, &leg.digest(&inst).unwrap()).unwrap().to_bytes())
            };
            MempoolAction::TransferOrExit {
                salt, from: from.0, from_new_commitment: plain, to: Some(to.0), to_new_commitment: Some(plain), to_new_vk: made.then(|| to.1.vk()), exit_recipient_hex: None,
                lamports: n, asset: NATIVE, token_amount: 0, fee: 0, auth_hex: [sign(from, nonces[0], -(n as i64)), sign(to, nonces[1], n as i64)].join(","), signer_pubkey_hex: None,
            }
        };
        let create = MempoolAction::CreateAccount { vk: a.1.vk(), commitment: plain, number: 0, signer_pubkey_hex: None };
        t.batch(&[], vec![create], &[]);
        let slot = t.state.ledger.slot + 1;
        t.batch(&[(address_of(&a.0), 9_000)], vec![pays(&a, &link, [0, 0], slot, 5_000, true), pays(&link, &b, [1, 0], slot, 5_000, true)], &[]);
        let holds = |t: &Two, k: &Root| panzk_zkvm::solana_squared::net(&t.state.ledger.get(k).unwrap().holds(), NATIVE);
        assert_eq!([&a, &link, &b].map(|k| holds(&t, &k.0)), [4_000, 0, 5_000]);
        // An account that is there is not made again, so nobody's key is put in the place of another's.
        let slot = t.state.ledger.slot + 1;
        t.batch(&[], vec![pays(&a, &b, [1, 1], slot, 1_000, false)], &[]);
        assert_eq!([&a, &b].map(|k| holds(&t, &k.0)), [3_000, 6_000]);
        let slot = t.state.ledger.slot + 1;
        let public = PublicPart { slot: t.state.tip.slot + 1, inbox: t.state.ledger.inbox, deposits: vec![], items: vec![pays(&a, &b, [2, 2], slot, 1_000, true).into()], prices: [1, 1, 1_000], ..PublicPart::default() };
        let refused = assemble(&mut t.sequencer, &t.state, &public, &[], true).expect("the batch containing the duplicate create must assemble");
        assert!(matches!(refused.results.as_slice(), [Err(_)]));
        for key in [&a.0, &b.0] {
            assert_eq!(refused.after.ledger.get(key), t.state.ledger.get(key));
        }
        // Nor does anything leave for the vault itself, which Solana would never pay.
        let mut out = pays(&a, &b, [2, 2], slot, 1_000, false);
        if let MempoolAction::TransferOrExit { to, to_new_commitment, exit_recipient_hex, .. } = &mut out {
            (*to, *to_new_commitment, *exit_recipient_hex) = (None, None, Some(hex::encode(made.manifest.vault_address().unwrap())));
        }
        let public = PublicPart { items: vec![out.into()], ..public };
        let why = match assemble(&mut t.sequencer, &t.state, &public, &[], true) {
            Ok(a) => a.results[0].clone().unwrap_err(),
            Err(e) => e,
        };
        assert!(why.contains("the vault's own address"), "{why}");

        // A blind payment making a new receiver reserves the same steps as
        // a public one, including registration and creation.
        let c = of(4);
        let fresh = pays(&a, &c, [2, 0], slot, 1_000, true);
        let bits = crate::inclusion::usage(&fresh, 0).bits;
        assert_eq!(bits, transfer_bits(2, 0) + trace_bits(2, 0));
        let payload = Payload { message: serde_json::to_vec(&fresh).unwrap(), signatures: vec![] };
        let mut d = Draft::new(&mut t.sequencer, &t.state, &[]).unwrap();
        assert!(d.run_blind(&mut t.sequencer, bits - 1, &payload).unwrap_err().contains("trace bits"));
        assert!(d.ledger().get(&c.0).is_none());
        d.run_blind(&mut t.sequencer, bits, &payload).unwrap();
        assert!(d.ledger().get(&c.0).is_some());
    }

    /// **A payment that is signed once is taken while the ledger goes on.** Its signatures name the last slot that they are good in. Whichever of the next batches it comes to would take it, and
    /// four go by before one has it: that one takes it, and each account has used one one-time key. It is not taken again in a slot that it still names. One that names a slot which is over is
    /// refused, and so is one whose action names a later slot than was signed.
    #[test]
    fn a_payment_signed_once_is_taken_in_a_later_batch() {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, pool: false, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
        let env = |n: u8| Env::new(&made.manifest, None, &dir.path().join(n.to_string())).unwrap();
        let (sequencer, member) = (env(1), env(2));
        let state = DeskState::genesis(&member, &made.manifest).unwrap();
        let mut t = Two::new(sequencer, member, state);
        let (inst, plain) = (t.member.inst, [1, 0, 0, 0]);
        let of = |n: u8| {
            let k = Keys::new([n; 32]);
            (home_of(&k.vk(), None, &plain, 0), k)
        };
        let (a, b) = (of(1), of(3));
        // `a` pays `b`, each for its nonce. The signatures are of the slot `signed`: the one batch's, or with `names` the last that they are good in, which the action then says.
        let pays = |nonces: [u64; 2], signed: u64, names: Option<u64>, n: u64, made: bool| {
            let (salt, keys) = ([n, signed, 7, 9], [a.0, b.0]);
            let tx = tx_of(&salt, &[], keys.into_iter());
            let sign = |k: &(Root, Keys), nonce: u64, n: i64| {
                let leg = Claim::Leg { tx, key: k.0, commitment: plain, moves: Moves::lamports(n), before: plain, vk: k.1.vk(), nonce, slot: signed };
                let s = k.1.sign(nonce, &leg.digest(&inst).unwrap()).unwrap();
                hex::encode(names.map_or_else(|| s.to_bytes(), |last| s.to_bytes_until(last)))
            };
            MempoolAction::TransferOrExit {
                salt, from: a.0, from_new_commitment: plain, to: Some(b.0), to_new_commitment: Some(plain), to_new_vk: made.then(|| b.1.vk()), exit_recipient_hex: None,
                lamports: n, asset: NATIVE, token_amount: 0, fee: 0, auth_hex: [sign(&a, nonces[0], -(n as i64)), sign(&b, nonces[1], n as i64)].join(","), signer_pubkey_hex: None,
            }
        };
        // What the next batch would say of `action`, were it the one to have it. Nothing is kept.
        let would = |t: &mut Two, action: &MempoolAction| {
            let public = PublicPart { slot: t.state.tip.slot + 1, inbox: t.state.ledger.inbox, deposits: vec![], items: vec![action.clone().into()], prices: [1, 1, 1_000], ..PublicPart::default() };
            match assemble(&mut t.sequencer, &t.state, &public, &[], true) {
                Ok(a) => a.results[0].clone().map(drop),
                Err(e) => Err(e),
            }
        };
        let stands = |t: &Two| {
            let at = |k: &Root| t.state.ledger.get(k).unwrap();
            [&a.0, &b.0].map(|k| (panzk_zkvm::solana_squared::net(&at(k).holds(), NATIVE), at(k).as_vk().unwrap().nonce))
        };
        let create = MempoolAction::CreateAccount { vk: a.1.vk(), commitment: plain, number: 0, signer_pubkey_hex: None };
        t.batch(&[], vec![create], &[]);
        let slot = t.state.ledger.slot + 1;
        t.batch(&[(address_of(&a.0), 9_000)], vec![pays([0, 0], slot, None, 1_000, true)], &[]);
        assert_eq!(stands(&t), [(8_000, 1), (1_000, 1)]);
        // Signed now, once: good in the next five slots.
        let last = t.state.ledger.slot + 5;
        let once = pays([1, 1], last, Some(last), 2_000, false);
        // What is signed for the next batch alone is over when that has gone by.
        let exact = pays([1, 1], slot + 1, None, 2_000, false);
        assert_eq!(would(&mut t, &exact), Ok(()));
        for gone in 0..4 {
            assert_eq!(would(&mut t, &once), Ok(()), "after {gone} batches");
            t.batch(&[], vec![], &[]);
            assert!(would(&mut t, &exact).is_err());
        }
        assert_eq!((t.state.ledger.slot + 1, stands(&t)), (last, [(8_000, 1), (1_000, 1)]));
        // The fifth batch, of the last slot that it names, has it.
        let took = t.batch(&[], vec![once.clone()], &[]);
        assert!(took.results.iter().all(Result::is_ok), "{:?}", took.results);
        assert_eq!(stands(&t), [(6_000, 2), (3_000, 2)]);
        // A second, good for five slots, goes into the next batch; in the slots that it still names it is not taken again.
        let far = t.state.ledger.slot + 5;
        let second = pays([2, 2], far, Some(far), 500, false);
        let took = t.batch(&[], vec![second.clone()], &[]);
        assert!(took.results.iter().all(Result::is_ok), "{:?}", took.results);
        assert_eq!(stands(&t), [(5_500, 3), (3_500, 3)]);
        for _ in 0..2 {
            assert!(would(&mut t, &second).is_err());
            let again = t.batch(&[], vec![second.clone()], &[]);
            assert!(again.results.iter().all(Result::is_err));
            assert_eq!(stands(&t), [(5_500, 3), (3_500, 3)]);
        }
        // One slot after the last that it names, a signature is none; and an action that names a later slot than was signed is refused by the program, which reads the signature.
        let short = t.state.ledger.slot + 1;
        let late = pays([3, 3], short, Some(short), 500, false);
        let stretched = pays([3, 3], short, Some(short + 4), 500, false);
        assert_eq!(would(&mut t, &late), Ok(()));
        t.batch(&[], vec![], &[]);
        let over = would(&mut t, &late).unwrap_err();
        assert!(over.contains("a slot that is over"), "{over}");
        let none = would(&mut t, &stretched).unwrap_err();
        assert!(none.contains("is not one of the account"), "{none}");
        assert_eq!(stands(&t), [(5_500, 3), (3_500, 3)]);
    }

    /// What L1 deposits to a note's box becomes that note by an action that nobody signs, once, for the fee in the box's address. The account need not be there before.
    #[test]
    fn a_box_lands_its_note_and_nobody_signs() {
        let dir = tempfile::tempdir().unwrap();
        let m = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap().manifest;
        let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
        let (sequencer, member) = (env(1), env(2));
        let state = DeskState::genesis(&member, &m).unwrap();
        let mut t = Two::new(sequencer, member, state);
        let (note, fee) = (DrgPool5Note::standard([0; 32], SOL, [0x21; 32], [0x43; 24]), 5_000);
        let b = NoteBox { notes: t.member.pool.as_ref().unwrap().notes, note: note.commitment(), lamports: SOL, fee, memo: [0; 32] };
        let land = |fee| MempoolAction::LandNote {
            salt: amm::shield_salt(&[note], 0), memo: b.memo,
            note: PaidNote { asset: 0, amount: SOL, owner_hex: hex::encode(note.owner_root), salt_hex: hex::encode(note.salt) }, fee, record: None,
        };
        let finds = |t: &Two| t.state.notes.as_ref().unwrap().find(&b.note);
        let begins: Vec<([u8; 32], u64)> = m.genesis_pool.as_ref().unwrap().deposits().unwrap().iter().map(|(k, n)| (k[..32].try_into().unwrap(), *n)).collect();
        assert!(t.batch(&begins, vec![land(fee)], &[]).results[0].is_err());
        t.batch(&[(address_of(&b.address()), SOL + fee)], vec![], &[]);
        assert_eq!(finds(&t), None);
        // Another fee is another box, which has nothing.
        let mut wrong_salt = land(fee);
        let MempoolAction::LandNote { salt, .. } = &mut wrong_salt else { unreachable!() };
        salt[0] ^= 1;
        let mut missing_memo = land(fee);
        let MempoolAction::LandNote { memo, .. } = &mut missing_memo else { unreachable!() };
        memo[0] = 1;
        let bad = t.batch(&[], vec![wrong_salt, missing_memo], &[]);
        assert!(bad.results[0].as_ref().is_err_and(|e| e.contains("salt")), "{:?}", bad.results);
        assert!(bad.results[1].as_ref().is_err_and(|e| e.contains("memo")), "{:?}", bad.results);
        let a = t.batch(&[], vec![land(fee + 1), land(fee)], &[]);
        assert_eq!(a.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [false, true], "{:?}", a.results);
        assert!(finds(&t).is_some());
        assert_eq!(net(&t.state.ledger.get(&b.address()).unwrap().holds(), NATIVE), 0);
        assert!(t.batch(&[], vec![land(fee)], &[]).results[0].is_err());
    }

    #[test]
    fn land_note_preserves_recipient_discovery() {
        let dir = tempfile::tempdir().unwrap();
        let m = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap().manifest;
        let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
        let (sequencer, member) = (env(1), env(2));
        let state = DeskState::genesis(&member, &m).unwrap();
        let mut t = Two::new(sequencer, member, state);
        let mut recipient = Trader::new(7);
        let (note, r) = amm::pay_to(&recipient.payee(), NATIVE, SOL, &[0x43; 32]).unwrap();
        let memo = panzk_zkvm::solana_squared::evm_onboarding::memo_digest(&r.kem[..], &r.body);
        let b = NoteBox { notes: t.member.pool.as_ref().unwrap().notes, note: note.commitment(), lamports: SOL, fee: 5_000, memo };
        let mut deposits: Vec<([u8; 32], u64)> = m.genesis_pool.as_ref().unwrap().deposits().unwrap().iter().map(|(k, n)| (k[..32].try_into().unwrap(), *n)).collect();
        deposits.push((address_of(&b.address()), SOL + b.fee));
        t.batch(&deposits, vec![], &[]);
        let land = |memo, record| MempoolAction::LandNote {
            salt: amm::shield_salt(&[note], 0), memo, fee: b.fee, record,
            note: PaidNote { asset: NATIVE, amount: SOL, owner_hex: hex::encode(note.owner_root), salt_hex: hex::encode(note.salt) },
        };
        let mut changed = r.clone();
        changed.kem[0] ^= 1;
        let mut wrong_body = r.clone();
        wrong_body.body[0] ^= 1;
        let swap = ShieldedRecordWire { sealed_hex: Some("00".repeat(16)), ..wired(&r) };
        let bad = t.batch(&[], vec![
            land(memo, None), land(memo, Some(wired(&changed))), land(memo, Some(wired(&wrong_body))),
            land(memo, Some(a_record(&[9; 32]))), land(memo, Some(swap)), land([0; 32], None),
        ], &[]);
        assert!(bad.results.iter().all(Result::is_err), "{:?}", bad.results);
        assert_eq!(net(&t.state.ledger.get(&b.address()).unwrap().holds(), NATIVE), i128::from(SOL + b.fee));
        assert!(t.state.notes.as_ref().unwrap().find(&b.note).is_none() && t.records.is_empty());
        let good = t.batch(&[], vec![land(memo, Some(wired(&r)))], &[]);
        assert!(good.results[0].is_ok(), "{:?}", good.results);
        assert_eq!(t.records.len(), 1);
        assert_eq!(t.records[0].leaf_index, t.state.notes.as_ref().unwrap().find(&b.note).unwrap() as u64);
        assert_eq!(recipient.notes(&t, NATIVE)[0].note, note);
    }

    #[cfg(feature = "last-proof")]
    #[test]
    fn custody_refuses_a_leg_that_only_the_separate_claim_checker_takes() {
        use panzk_zkvm::solana_squared::step::account;
        let payer = SigningKey::from_bytes(&[0x31; 32]);
        let desc = VkDesc::Signer(payer.verifying_key().to_bytes());
        let vk = vk_of(&desc);
        let key = home_of(&vk, None, &PLAIN, 0);
        let ledger = Ledger::genesis(vec![(key, account(&vk, &PLAIN))], &[]).unwrap();
        for (room, custody) in [("open", false), ("custody", true)] {
            let dir = tempfile::tempdir().unwrap();
            let execution = L1ExecutionKind::in_room(format!("{room}:{}", hex::encode([7; 32])));
            let made = generate_cluster_configs(&KeygenOptions {
                custody, execution, pool: false, max_seqs: 4, ticket_bits: 0, tickets: 0, relays: Some(0),
                ..KeygenOptions::new(dir.path().join("net"))
            }).unwrap();
            let env = Env::new(&made.manifest, None, &made.keys_dir).unwrap();
            let mut b = Batch::new(env.inst, &ledger);
            b.tick();
            b.deposit(key, 9_000).unwrap();
            env.has_room(&mut b, 0).unwrap();
            b.transaction(&Transaction {
                salt: [4; 4], legs: vec![leg(key, PLAIN, -1_000, (NATIVE, 0), Auth::Claimed)],
                exits: vec![Crossing::value([7; 4], 1_000)], ..Transaction::default()
            }).unwrap();
            let [claim @ Claim::Leg { .. }] = b.claims() else { panic!("expected one payment leg") };
            let signature = payer.sign(&wide(&claim.digest(&env.inst).unwrap())).to_bytes();
            let proofs = [Proof::Signed { desc: desc.clone(), signature }];
            assert!(crate::l1_shown::Shown::of(&env, b.claims(), &proofs).unwrap().is_some());
            let expected = if custody { Err(CUSTODY_CLAIM.to_owned()) } else { Ok(()) };
            assert_eq!(env.shows(b.claims(), &proofs), expected);
            assert_eq!(env.has_room(&mut b, 0), expected);
        }
    }

    /// A change of key and the payment that the next key signs are one action, on a vault whose batches Solana checks by proof: both are in the batch, without a claim, or neither. Afterwards the
    /// account is where it was and its next key signs for it.
    #[test]
    fn a_change_of_key_goes_with_what_it_signs() {
        let dir = tempfile::tempdir().unwrap();
        let execution = L1ExecutionKind::in_room(crate::cli::ROOM);
        let options = KeygenOptions { max_seqs: 4, max_rounds: 1, ticket_bits: 0, pool: false, execution, ..KeygenOptions::new(dir.path().join("net")) };
        let m = generate_cluster_configs(&options).unwrap().manifest;
        let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
        let (sequencer, member) = (env(1), env(2));
        let state = DeskState::genesis(&member, &m).unwrap();
        let mut t = Two::new(sequencer, member, state);
        assert!(t.member.claimless);
        let (inst, first, to) = (t.member.inst, Keys::new([1; 32]), [0xE1; 32]);
        let at = home_of(&first.vk(), None, &PLAIN, 0);
        // Lamports out to L1, by `keys` for `nonce`.
        let leaves = |keys: &Keys, nonce: u64, slot: u64, n: u64| {
            let salt = [n, slot, nonce, 7];
            let tx = tx_of(&salt, &[Crossing::value(key_of(&to), n)], std::iter::once(at));
            let leg = Claim::Leg { tx, key: at, commitment: PLAIN, moves: Moves::lamports(-(n as i64)), before: PLAIN, vk: keys.vk(), nonce, slot };
            MempoolAction::TransferOrExit {
                salt, from: at, from_new_commitment: PLAIN, to: None, to_new_commitment: None, to_new_vk: None, exit_recipient_hex: Some(hex::encode(to)), lamports: n, asset: NATIVE, token_amount: 0,
                fee: 0, auth_hex: hex::encode(keys.sign(nonce, &leg.digest(&inst).unwrap()).unwrap().to_bytes()), signer_pubkey_hex: None,
            }
        };
        let change = |from: &Keys, next: &Keys, nonce: u64, then: Option<MempoolAction>| MempoolAction::ChangeKey {
            account: at, next: next.vk(), auth_hex: hex::encode(from.changes(&at, &next.vk(), nonce, &inst).unwrap().to_bytes()), then: then.map(Box::new),
        };
        t.batch(&[], vec![MempoolAction::CreateAccount { vk: first.vk(), commitment: PLAIN, number: 0, signer_pubkey_hex: None }], &[]);
        let slot = t.state.ledger.slot + 1;
        t.batch(&[(address_of(&at), 9_000)], vec![leaves(&first, 0, slot, 1_000)], &[]);
        let has = |t: &Two| {
            let v = t.state.ledger.get(&at).unwrap().as_vk().unwrap();
            (narrow(&v.vk).unwrap(), v.nonce, net(&v.port, NATIVE))
        };
        assert_eq!(has(&t), (first.vk(), 1, 8_000));
        let next = first.next(1, 0).unwrap();
        // More than there is, or signed by the old key: the change is not made either.
        let slot = t.state.ledger.slot + 1;
        let bad = [change(&first, &next, 1, Some(leaves(&next, 1_024, slot, 8_001))), change(&first, &next, 1, Some(leaves(&first, 1, slot, 10)))];
        // And one with something that waits for the batch's end.
        let waits = change(&first, &next, 1, Some(MempoolAction::NameLetter { envelope_hex: String::new() }));
        let a = t.batch(&[], bad.into_iter().chain([waits]).collect(), &[]);
        assert!(a.results.iter().all(Result::is_err), "{:?}", a.results);
        assert_eq!(has(&t), (first.vk(), 1, 8_000));
        let slot = t.state.ledger.slot + 1;
        let a = t.batch(&[], vec![change(&first, &next, 1, Some(leaves(&next, 1_024, slot, 3_000)))], &[]);
        assert!(a.results.iter().all(Result::is_ok) && a.batch.claims().is_empty(), "{:?}", a.results);
        assert_eq!((a.exits.len(), has(&t)), (1, (next.vk(), 1_025, 5_000)));
        // What whoever settles the batch reads of its data has the exit after the change.
        assert_eq!(flows_of(&a.data).unwrap().1.len(), 1);
        // The next one alone; and the old key signs no more.
        let (slot, third) = (t.state.ledger.slot + 1, next.next(1_025, 3).unwrap());
        let a = t.batch(&[], vec![leaves(&next, 1_025, slot, 5), change(&next, &third, 1_026, None)], &[]);
        assert!(a.results.iter().all(Result::is_ok), "{:?}", a.results);
        assert_eq!(has(&t), (third.vk(), 2_048, 4_995));
        let slot = t.state.ledger.slot + 1;
        assert!(t.batch(&[], vec![leaves(&first, 1, slot, 5)], &[]).results[0].is_err());
    }

    /// **A payment into a note is taken after signatures that were lost, and after a change of key**: the salt of its transaction has the account's number in it, and those leave the account where it was.
    /// One that is signed for another slot says so.
    #[test]
    fn a_payment_into_a_note_is_taken_after_a_lost_signature() {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
        let env = |n: u8| Env::new(&made.manifest, None, &dir.path().join(n.to_string())).unwrap();
        let (sequencer, member) = (env(1), env(2));
        let state = DeskState::genesis(&member, &made.manifest).unwrap();
        let mut t = Two::new(sequencer, member, state);
        let (inst, pool, mut w) = (t.member.inst, t.member.pool.as_ref().unwrap().notes, Trader::new(9));
        let h = Holder::new([9; 32], &inst);
        h.opened().unwrap();
        t.batch(&[], vec![MempoolAction::CreateAccount { vk: h.first, commitment: PLAIN, number: 0, signer_pubkey_hex: None }], &[]);
        t.batch(&[(address_of(&h.account), SOL)], vec![], &[]);
        let account = |t: &Two| t.state.ledger.get(&h.account).unwrap().as_vk().unwrap().clone();
        let mut pays = |t: &Two, by: &Holder, slot: u64| {
            let (note, record) = amm::pay_to(&w.payee(), NATIVE, 1_000, &[slot as u8; 32]).unwrap();
            by.turn(&account(t), 0).unwrap().shields(&inst, pool, (&note, &record), 9, slot).unwrap()
        };
        // Good until the batch before: it had closed when this came.
        let slot = t.state.ledger.slot;
        let late = pays(&t, &h, slot);
        let a = t.batch(&[], vec![late], &[]);
        assert!(a.results[0].as_ref().is_err_and(|e| e.contains("a signature of a slot that is over")), "{:?}", a.results);
        let next = pays(&t, &h, t.state.ledger.slot + 1);
        assert!(matches!(next, MempoolAction::Shield { .. }));
        let a = t.batch(&[], vec![next], &[]);
        assert!(a.results[0].is_ok(), "{:?}", a.results);
        assert_eq!((account(&t).nonce, net(&account(&t).port, NATIVE)), (2, i128::from(SOL - 1_009)));
        // Another device with the secret does not know what was signed, and goes over to another key first, of which it takes any.
        let next = pays(&t, &Holder::new([9; 32], &inst), t.state.ledger.slot + 1);
        assert!(matches!(next, MempoolAction::ChangeKey { .. }));
        let a = t.batch(&[], vec![next], &[]);
        assert!(a.results[0].is_ok(), "{:?}", a.results);
        assert!(account(&t).nonce > 1_024 && net(&account(&t).port, NATIVE) == i128::from(SOL - 2_018));
        assert_eq!(net(&t.state.ledger.get(&pool).unwrap().holds(), NATIVE), 2_000);
    }

    /// Names on a vault whose batches Solana checks by proof: a batch that registers some leaves nothing to be shown, its proof has room, a member that makes it again gets
    /// the same root, and a ledger with another directory beside it does not read.
    #[test]
    fn a_batch_that_registers_names_leaves_their_root_and_no_claim() {
        use oblivious_naming::job::Job;
        use oblivious_naming::{ZeroRevealProofBackend, ZeroRevealTx};
        let dir = tempfile::tempdir().unwrap();
        let execution = L1ExecutionKind::in_room(crate::cli::ROOM);
        let options = KeygenOptions { max_seqs: 4, max_rounds: 1, ticket_bits: 0, pool: false, execution, ..KeygenOptions::new(dir.path().join("net")) };
        let m = generate_cluster_configs(&options).unwrap().manifest;
        let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
        let (sequencer, member) = (env(1), env(2));
        let state = DeskState::genesis(&member, &m).unwrap();
        let mut t = Two::new(sequencer, member, state);
        assert!(t.member.claimless);
        let scope = t.state.names.dir.directory_scope();
        use dsig_slab::micro_voleith::MicroVoleithProfile::{Fast128, Qrom128};
        let by = |tier, name: &str, n: u8, replaces: Option<u64>| {
            let job = Job { secret: [n; 32], random: [n ^ 0x40; 32], scope, guardians: [0; 32], replaces, account: [n; 32], solana: [n; 32], payment: payment(n), name: name.into() };
            let tx = ZeroRevealTx::of_job(&job, ZeroRevealProofBackend::MicroVoleith(tier)).unwrap();
            MempoolAction::Name { tx_hex: hex::encode(tx.to_bytes()) }
        };
        let name = |name: &str, n: u8, replaces: Option<u64>| by(Qrom128, name, n, replaces);
        let before = t.state.names.clone();
        // Deposits to addresses that begin like the directory's account, before anybody has a name, do not take its place.
        let like = |n: u8| {
            let mut a = [0; 32];
            a[..4].copy_from_slice(&crate::book::address_of(&names::account())[..4]);
            a[31] = n;
            a
        };
        t.batch(&[(like(1), 1), (like(2), 1)], vec![], &[]);
        let funded = |t: &Two| {
            for n in [1, 2] {
                let held = t.state.ledger.get(&key_of(&like(n))).unwrap().holds();
                assert_eq!(net(&held, NATIVE), 1);
            }
        };
        funded(&t);
        let a = t.batch(&[], vec![name("alice", 1, None), name("alice", 2, None), name("bob", 2, None), by(Fast128, "carol", 3, None)], &[]);
        assert_eq!(a.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [true, false, true, false], "a name is one owner's, and its proof is as strong as the network's");
        assert!(a.results[3].as_ref().unwrap_err().contains("Fast128"));
        assert!(a.batch.claims().is_empty());
        let entries = names_of(&a.data).unwrap().entries;
        assert_eq!(entries.len(), 2);
        funded(&t);
        let key = names::account();
        assert_eq!(t.commitment(&key), wide(&names::commitment(&t.state.names, &t.state.studio, &doors::NONE)));
        // A batch without names keeps the root, and the next with some moves it again.
        let kept = t.commitment(&key);
        t.batch(&[([9; 32], 7_000)], vec![], &[]);
        assert_eq!(t.commitment(&key), kept);
        t.batch(&[], vec![name("alice", 1, Some(0))], &[]);
        assert_ne!(t.commitment(&key), kept);
        let mut other = t.state.clone();
        other.names = before;
        assert!(DeskState::from_bytes(&t.member, &other.to_bytes()).is_err());
    }

    /// A name that no sequencer takes in goes by L1's queue. It is there before any action of the batch that takes in its last part, so nobody who sees it come has the name first, and a member
    /// that has the state between the two batches goes on from it.
    #[test]
    fn a_name_by_l1s_queue_comes_before_the_batchs_own() {
        use oblivious_naming::forced::upload;
        use oblivious_naming::job::Job;
        use oblivious_naming::{ZeroRevealProofBackend, ZeroRevealTx};
        let dir = tempfile::tempdir().unwrap();
        let execution = L1ExecutionKind::in_room(crate::cli::ROOM);
        let options = KeygenOptions { max_seqs: 4, max_rounds: 1, ticket_bits: 0, pool: false, execution, ..KeygenOptions::new(dir.path().join("net")) };
        let m = generate_cluster_configs(&options).unwrap().manifest;
        let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
        let (sequencer, member) = (env(1), env(2));
        let state = DeskState::genesis(&member, &m).unwrap();
        let mut t = Two::new(sequencer, member, state);
        let scope = t.state.names.dir.directory_scope();
        let tx = |n: u8| {
            let job = Job { secret: [n; 32], random: [n ^ 0x40; 32], scope, guardians: [0; 32], replaces: None, account: [n; 32], solana: [n; 32], payment: payment(n), name: "alice".into() };
            ZeroRevealTx::of_job(&job, ZeroRevealProofBackend::UniformPlan(BinZkProfile::Standard128)).unwrap()
        };
        let (alice, eve) = (tx(1), tx(2));
        let (id, parts) = upload(&alice.to_bytes()).unwrap();
        let entries: Vec<Entry> = parts.into_iter().map(|brings| {
            let what = dsig_solana_wire::claim_run::dg(&HostKeccak256.keccak256_slices(&[b"SSQPLD01", &brings]));
            Entry { of: Deposit { asset: NATIVE, amount: 0, to: solana_key(&[8; 32]), kind: KIND_SEAL, back: [8; 32], what }, brings }
        }).collect();
        let (last, before) = entries.split_last().unwrap();
        let first = t.state.ledger.inbox;
        // As many at once as a sequencer finds room for in a batch's proof.
        let (mut rest, mut batches) = (before, 0);
        while !rest.is_empty() {
            let mut n = rest.len();
            while let Err(e) = Draft::new(&mut t.sequencer, &t.state, &rest[..n]) {
                println!("{n} entries: {e}");
                n = n.checked_sub(1).filter(|n| *n > 0).expect("a batch takes in one");
            }
            let at = t.state.ledger.inbox;
            let a = t.take(rest[..n].to_vec(), vec![], &[]);
            assert_eq!(t.state.ledger.inbox, at + n as u64);
            assert!(names_of(&a.data).unwrap().ordered.is_empty());
            println!("a batch took {n}");
            (rest, batches) = (&rest[n..], batches + 1);
            t.state = DeskState::from_bytes(&t.member, &t.state.to_bytes()).unwrap();
        }
        println!("{batches} batches before the one with the last part");
        let theirs = MempoolAction::Name { tx_hex: hex::encode(eve.to_bytes()) };
        let a = t.take(vec![last.clone()], vec![theirs], &[]);
        assert!(a.results[0].as_ref().unwrap_err().contains("NameAlreadyRegistered"), "{:?}", a.results);
        let told = names_of(&a.data).unwrap();
        assert_eq!(told.ordered, [(id, names::Outcome::Done)]);
        assert_eq!(told.entries.iter().map(|e| e.owner_auth_root).collect::<Vec<_>>(), [alice.statement.new_owner_auth_root]);
        assert_eq!(t.state.ledger.inbox, first + entries.len() as u64);
        assert!(a.script.epoch_openings.iter().all(Option::is_none));
        assert_eq!(t.commitment(&names::account()), wide(&names::commitment(&t.state.names, &t.state.studio, &doors::NONE)));
    }

    /// The same through the vault's own program, the one that Lean compiles and a proof network deploys: each entry is a transaction to it, and what the batches take in is read from the
    /// accounts that it wrote. Others' entries are among the parts, and the parts are not in their order. The batch with the last part registers the name before the sequencer's own for
    /// the same handle, says so in its data, and the first batch is the next prefix of the vault's queue as the vault has it.
    #[cfg(feature = "litesvm-backend")]
    #[test]
    fn a_name_through_the_vaults_program_comes_before_the_sequencers() {
        use crate::l1::L1Adapter as _;
        use crate::l1::clean::Kind;
        use oblivious_naming::forced::{PAYLOAD, upload};
        use oblivious_naming::job::Job;
        use oblivious_naming::{ZeroRevealProofBackend, ZeroRevealTx};
        let dir = tempfile::tempdir().unwrap();
        let execution = L1ExecutionKind::in_room(crate::cli::ROOM);
        // Keep the whole upload in the first custody epoch, even when it takes several batches.
        let options = KeygenOptions { max_rounds: 1, ticket_bits: 0, pool: false, custody: true, execution, ..KeygenOptions::new(dir.path().join("net")) };
        let mut made = generate_cluster_configs(&options).unwrap();
        // The vault asks for two circuits with two names. No batch is settled here, so the names are of none.
        let p = made.manifest.custody.as_mut().unwrap();
        (p.batch_circuit, p.escape_circuit, p.epoch_key_hash) = ([0x77; 32], [0xE3; 32], [0x5E; 32]);
        let m = &made.manifest;
        let so = crate::vault_program::of(m, None).unwrap();
        assert!(*so == *crate::vault_program::LEAN, "a proof network's vault is Lean's program");
        let checker = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../dsig-v2/crates/dsig-lastproof/artifacts/wired-9.so")).unwrap();
        let l = crate::cli::bootstrap_l1_with_verifier(m, &so, &made.keys_dir, Some(&checker)).unwrap();

        let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
        let (sequencer, member) = (env(1), env(2));
        let state = DeskState::genesis(&member, m).unwrap();
        let mut t = Two::new(sequencer, member, state);
        let scope = t.state.names.dir.directory_scope();
        let tx = |n: u8| {
            let job = Job { secret: [n; 32], random: [n ^ 0x40; 32], scope, guardians: [0; 32], replaces: None, account: [n; 32], solana: [n; 32], payment: payment(n), name: "alice".into() };
            ZeroRevealTx::of_job(&job, ZeroRevealProofBackend::UniformPlan(BinZkProfile::Standard128)).unwrap()
        };
        let (alice, eve) = (tx(1), tx(2));
        let (id, mut parts) = upload(&alice.to_bytes()).unwrap();
        assert!(parts.len() > 40 && parts.iter().all(|p| p.len() <= PAYLOAD));
        // The manifest, then the parts from the last to the first, so that the one with the statement comes last of all.
        parts[1..].reverse();
        let first = l.head().unwrap().total;
        assert_eq!((first, t.state.ledger.inbox), (0, 0));
        let sends = |payload: &[u8]| l.enqueue(Kind::EpochEnvelope, [8; 32], 0, None, payload, None).unwrap();
        for (i, part) in parts.iter().enumerate() {
            sends(part);
            match i {
                // Somebody's deposit, a part that is not what the manifest says, and a manifest of nothing.
                3 => drop(l.deposit(1_000, &solana_key(&[9; 32]), None).unwrap()),
                7 => {
                    let mut spoilt = parts[5].clone();
                    *spoilt.last_mut().unwrap() ^= 1;
                    drop(sends(&spoilt));
                }
                11 => drop(sends(&[&b"DRGNFRM1"[..], &[0x5A; 32]].concat())),
                _ => {}
            }
        }
        let sent = parts.len() as u64 + 3;
        // What the program wrote: the vault's count, and an account an entry with the bytes that were sent.
        let on_l1 = l.observe_vault().unwrap();
        assert_eq!((l.head().unwrap().total, on_l1.pending_deposits.len() as u64), (sent, sent));
        let entries: Vec<Entry> = on_l1.pending_deposits.iter().map(|d| d.to_entry().unwrap()).collect();
        assert_eq!(entries.iter().filter(|e| e.of.kind == KIND_SEAL).map(|e| e.brings.clone()).filter(|b| parts.contains(b)).collect::<Vec<_>>(), parts);
        assert!(entries.iter().all(|e| e.of.kind != KIND_SEAL || e.epoch_digest().is_some()));

        let (last, before) = entries.split_last().unwrap();
        let (mut rest, mut batches) = (before, 0);
        while !rest.is_empty() {
            let mut n = rest.len();
            while let Err(e) = Draft::new(&mut t.sequencer, &t.state, &rest[..n]) {
                println!("{n} entries: {e}");
                n = n.checked_sub(1).filter(|n| *n > 0).expect("a batch takes in one");
            }
            let at = t.state.ledger.inbox;
            let a = t.take(rest[..n].to_vec(), vec![], &[]);
            assert_eq!((a.inbox, t.state.ledger.inbox), (at, at + n as u64));
            assert!(names_of(&a.data).unwrap().ordered.is_empty());
            // Every entry that the batch took is the vault's record at that place.
            for (seq, d) in (at..).zip(&a.deposits) {
                assert!(l.inbox_record(seq).unwrap().wire().to_entry().unwrap().of == *d, "entry {seq}");
            }
            if batches == 0 {
                // The vault has settled nothing, so this batch is the one that it takes next, and its statement names the prefix that the vault's chain has there.
                let f = a.root_public_frame(&l, None).unwrap();
                assert_eq!((f.statement.consumed_to, f.statement.consumed_inbox_chain), (n as u64, l.inbox_record(n as u64 - 1).unwrap().chain));
            }
            println!("a batch took {n}");
            (rest, batches) = (&rest[n..], batches + 1);
            t.state = DeskState::from_bytes(&t.member, &t.state.to_bytes()).unwrap();
        }
        assert_eq!((t.state.names.dir.uploads(), t.state.names.dir.registered_count()), (2, 0), "the name's upload and the manifest of nothing wait");

        let theirs = MempoolAction::Name { tx_hex: hex::encode(eve.to_bytes()) };
        let a = t.take(vec![last.clone()], vec![theirs], &[]);
        assert!(a.results[0].as_ref().unwrap_err().contains("NameAlreadyRegistered"), "{:?}", a.results);
        // The batch's data is what its header commits to, and it says what came of the upload.
        assert_eq!(publish(&a.data).unwrap().0, a.header.zoda);
        let told = names_of(&a.data).unwrap();
        assert_eq!(told.ordered, [(id, names::Outcome::Done)]);
        assert_eq!(told.entries.iter().map(|e| e.owner_auth_root).collect::<Vec<_>>(), [alice.statement.new_owner_auth_root]);
        assert_eq!((t.state.ledger.inbox, a.header.inbox), (sent, sent));
        assert_eq!((t.state.names.dir.uploads(), t.state.names.dir.registered_count()), (1, 1));
        assert_eq!(t.commitment(&names::account()), wide(&names::commitment(&t.state.names, &t.state.studio, &doors::NONE)));
    }

    /// Pieces of the studio on a vault whose batches Solana checks by proof: they leave no claim, a batch's proof has room for as many as one takes, with a name beside
    /// them, and the root of both is in the one account.
    #[test]
    fn a_batch_that_mints_pieces_has_room_in_its_proof_and_leaves_no_claim() {
        use oblivious_naming::job::Job;
        use oblivious_naming::{ZeroRevealProofBackend, ZeroRevealTx};
        use panzk_zkvm::solana_squared::collection::{CollectionKey, Given, NewPiece, STUDIO, Secret};
        let dir = tempfile::tempdir().unwrap();
        let execution = L1ExecutionKind::in_room(crate::cli::ROOM);
        let options = KeygenOptions { max_seqs: 4, max_rounds: 1, ticket_bits: 0, pool: false, execution, ..KeygenOptions::new(dir.path().join("net")) };
        let m = generate_cluster_configs(&options).unwrap().manifest;
        let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
        let (sequencer, member) = (env(1), env(2));
        let state = DeskState::genesis(&member, &m).unwrap();
        let mut t = Two::new(sequencer, member, state);
        assert!(t.member.claimless);
        let (key, of, profile) = (CollectionKey::new(STUDIO), names::studio_of(&t.member.inst), t.member.of.profile);
        let mint = |k: u8| {
            let to = dsig_realcrypto::mlkem_diversified::Address(payment(k));
            let p = NewPiece::make(&key, &of, k % 3, &Secret { seed: [k.into(), 2, 3, 4], settings: 0x68 }, k % 2 == 0, &to, profile, &[k; 32], [k ^ 0x55; 32]).unwrap();
            MempoolAction::Piece { given_hex: hex::encode(Given::New(Box::new(p)).to_bytes()) }
        };
        let job = Job { secret: [1; 32], random: [2; 32], scope: t.state.names.dir.directory_scope(), guardians: [0; 32], replaces: None, account: [1; 32], solana: [1; 32], payment: payment(1), name: "alice".into() };
        let name = MempoolAction::Name { tx_hex: hex::encode(ZeroRevealTx::of_job(&job, ZeroRevealProofBackend::MicroVoleith(dsig_slab::micro_voleith::MicroVoleithProfile::Qrom128)).unwrap().to_bytes()) };
        let all: Vec<_> = (0..=names::MOST_PIECES as u8).map(mint).chain([name]).collect();
        let a = t.batch(&[], all, &[]);
        // The last mint is one too many for a batch, and goes with the next.
        assert_eq!(a.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [true, true, true, true, false, true], "{:?}", a.results);
        assert!(a.batch.claims().is_empty());
        let told = names_of(&a.data).unwrap();
        assert_eq!((told.pieces.len(), told.entries.len(), t.state.studio.records.len()), (names::MOST_PIECES, 1, names::MOST_PIECES));
        let at = names::account();
        assert_eq!(t.commitment(&at), wide(&names::commitment(&t.state.names, &t.state.studio, &doors::NONE)));
        // A ledger with another studio beside it does not read.
        let mut other = t.state.clone();
        other.studio = Arc::new(names::studio());
        assert!(DeskState::from_bytes(&t.member, &other.to_bytes()).is_err());
    }

    fn payment(n: u8) -> [u8; ADDRESS_BYTES] {
        let w = Wallet::from_seed(&[n; 32], &[n; 32]);
        w.address(&w.index(&[0; 8])).0
    }

    #[test]
    fn account_blocks_are_read_before_the_tape_is_published() {
        let mut b = Batch::new([1; 4], &Ledger::default());
        b.tick();
        let mut tape = b.proving_tape();
        let mut svm = BTreeMap::new();
        assert!(accounts_beside(&tape, &svm, &[]).unwrap().is_empty());
        assert_eq!(tape.published().len(), 224);
        let address = [5; 32];
        let account = Held { owner: [4; 32], data: vec![3, 2, 1], mark: 0 };
        b.arrive(key_of(&address), 55, [6; 4], account.digest()).unwrap();
        tape = b.proving_tape();
        let mut bytes = tape.published();
        let (items, rest) = told_items(&tape.tape).unwrap();
        assert!(rest.is_empty());
        assert_eq!(items.accounts, told_of(&bytes).unwrap().accounts);
        assert_eq!(items.accounts, [(key_of(&address), account.digest())]);
        assert_eq!(bytes.len(), 1440);
        assert!(told_of(&bytes[..8 * tape.tape.len()]).is_none());
        svm.insert(address, account.clone());
        let blocks = accounts_beside(&tape, &svm, &[]).unwrap();
        let gone = [(address, Held { mark: 1, ..account.clone() }), (address, account.clone())];
        assert_eq!(accounts_beside(&tape, &BTreeMap::new(), &gone).unwrap(), blocks);
        bytes.extend(blocks.as_flattened().iter().flat_map(|w| w.to_le_bytes()));
        tape.far.extend(blocks);
        assert_eq!(tape.published(), bytes);
        assert_eq!(accounts_of(&bytes).unwrap(), [(address, account)]);
        assert_eq!(flows_of(&bytes).unwrap(), (tape.deposits, vec![]));
        assert!(names_of(&bytes).unwrap().entries.is_empty());
    }

    #[test]
    fn an_account_comes_down_is_changed_by_messages_and_leaves() {
        use panzk_zkvm::solana_squared::evidence::{BRIDGE_PROGRAM, Instruction, message, release_data};
        let dir = tempfile::tempdir().unwrap();
        let built = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so");
        let elf = std::fs::read(built).expect("scripts/emit-all panzk/crossing-counter-sbf");
        let programs = vec![crate::config::ProgramEntry { address_hex: hex::encode(COUNTERS), elf_hex: hex::encode(elf) }];
        // This fixture loads guest programs. The proof vault does not accept them yet.
        let options = KeygenOptions {
            max_seqs: 1, max_rounds: 1, ticket_bits: 0, programs,
            execution: L1ExecutionKind::CommitteeFastPath, ..KeygenOptions::new(dir.path().join("net"))
        };
        let m = generate_cluster_configs(&options).unwrap().manifest;
        let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
        let (sequencer, member) = (env(1), env(2));
        let state = DeskState::genesis(&member, &m).unwrap();
        let chain = member.solana.clone().unwrap();
        let mut t = Two::new(sequencer, member, state);
        let alice = SigningKey::from_bytes(&[0x61; 32]);
        let hers = alice.verifying_key().to_bytes();
        let counted = |n: u64| [&hers[..], &n.to_le_bytes()].concat();
        // Entry number `index`: an account of the program `owner` at the address `to`, whose shell has it back.
        let account = |index: u64, to: [u8; 32], owner: [u8; 32], data: Vec<u8>| {
            let what = marked(index, &owner, &data);
            let of = Deposit { asset: NATIVE, amount: HELD, to: solana_key(&to), kind: ACCOUNT, back: [0x5e; 32], what };
            Entry { of, brings: [&owner[..], &data].concat() }
        };
        let count = |n: u8| Instruction { program: COUNTERS, accounts: vec![(COUNTER, false, true), (hers, true, false)], data: vec![n] };
        let signed = |m: Vec<u8>, by: &SigningKey| MempoolAction::Message { signatures_hex: vec![hex::encode(by.sign(&m).to_bytes())], message_hex: hex::encode(m) };

        // The counter at 3; and another account at its address, which goes back as it came.
        let purse = Entry { of: Deposit::value(100_000, solana_key(&hers)), brings: vec![] };
        let five = message(&chain, 0, &hers, &[count(5)]);
        let a = t.take(vec![purse, account(1, COUNTER, COUNTERS, counted(3)), account(2, COUNTER, [9; 32], vec![1])], vec![
            signed(five.clone(), &alice),
            signed(five, &alice),
            signed(message(&chain, 1, &hers, &[count(1)]), &SigningKey::from_bytes(&[0x62; 32])),
        ], &[]);
        assert_eq!(a.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [true, false, false], "once, and by its holder: {:?}", a.results);
        assert_eq!(a.exits, [Exit::of(&Crossing::given_back(key_of(&[0x5e; 32]), HELD, 2))]);
        assert_eq!(t.state.svm, BTreeMap::from([(COUNTER, Held { owner: COUNTERS, data: counted(8), mark: 1 })]));
        // Its evidence is what a member reads from the network, and no proof is in it.
        let crossed = |a: &Assembled| -> Vec<Proof> {
            let read = |p: &Proof| {
                let mut w = BinWriter::new();
                crate::wire::write_claim_proof(&mut w, p).unwrap();
                let b = w.finish();
                println!("evidence on the network: {} bytes", b.len());
                let mut r = BinReader::new(&b);
                read_claim_proof(&mut r).filter(|_| r.is_empty()).unwrap()
            };
            a.proofs.iter().map(read).collect()
        };
        assert!(matches!(a.batch.claims(), [Claim::Stuck { kind: ACCOUNT, .. }, Claim::Evidence { .. }]));
        assert!(stripped(&t.member.world, &t.member.of, a.batch.claims(), &crossed(&a)).unwrap().is_empty());

        // L1's queue orders a message, which its signer signed there; and one that the program refuses.
        let post = |m: Vec<u8>| Entry { of: Deposit { asset: NATIVE, amount: 50_000, to: solana_key(&hers), kind: CALL, back: hers, what: message_salt(&m) }, brings: m };
        let a = t.take(vec![post(message(&chain, 2, &hers, &[count(2)])), post(message(&chain, 3, &hers, &[count(0)]))], vec![], &[]);
        assert_eq!((a.exits.len(), &t.state.svm[&COUNTER].data), (1, &counted(10)), "the counter is made already, so the second goes back");
        assert_eq!(a.exits[0], Exit::of(&Crossing::given_back(key_of(&hers), 50_000, 4)));
        // That the second does not run is shown to a member, and what shows it shows nothing about the first.
        let [ran @ Claim::Evidence { .. }, Claim::Stuck { root, to, what, lamports, kind: CALL }] = a.batch.claims() else { panic!("{:?}", a.batch.claims()) };
        let proofs = crossed(&a);
        assert!(stripped(&t.member.world, &t.member.of, a.batch.claims(), &proofs).unwrap().is_empty());
        let lie = Claim::Stuck { root: *root, to: *to, what: message_salt(&message(&chain, 2, &hers, &[count(2)])), lamports: *lamports, kind: CALL };
        assert!(stripped(&t.member.world, &t.member.of, &[ran.clone(), lie], &proofs).is_err());

        // It leaves with what it became, and its bytes are in the data that names it.
        let data = t.state.svm[&COUNTER].data.clone();
        let (signs, bump) = solana_address::Address::find_program_address(&[dsig_solana_wire::crossing::SIGNER_SEED], &solana_address::Address::new_from_array(COUNTERS));
        let none = (SYSTEM_PROGRAM_ID, false, false);
        let accounts = vec![(COUNTER, false, true), (signs.to_bytes(), false, false), (hers, true, true), none, (BRIDGE_PROGRAM, false, false), none, none, none, (BRIDGE_PROGRAM, false, false), (hers, true, true)];
        let leave = Instruction { program: COUNTERS, accounts, data: [&b"SSQcross"[..], &[0, bump]].concat() };
        let home = marked(1, &COUNTERS, &data);
        let release = Instruction { program: BRIDGE_PROGRAM, accounts: vec![(COUNTER, false, true)], data: release_data(HELD, &home) };
        let a = t.batch(&[], vec![signed(message(&chain, 4, &hers, &[leave, release]), &alice)], &[]);
        assert_eq!(a.exits, [Exit { recipient: COUNTER, amount: HELD, kind: ACCOUNT, data: home }], "{:?}", a.results);
        assert_eq!(accounts_of(&a.data).unwrap(), [(COUNTER, Held { owner: COUNTERS, data, mark: 1 })]);
        assert!(t.state.svm.is_empty());

        // Other bytes than L1's chain has are no entry, and a state with other bytes than its ledger's does not read.
        let mut wrong = account(5, COUNTER, COUNTERS, counted(3));
        *wrong.brings.last_mut().unwrap() ^= 1;
        assert!(Draft::new(&mut t.member, &t.state, &[wrong]).is_err());
        t.take(vec![account(5, COUNTER, COUNTERS, counted(3))], vec![], &[]);

        // A message that makes a large account, at an address that came down for it, and then stops: that it does is shown with as much room.
        let place = [0xC3; 32];
        let large = Instruction { program: SYSTEM_PROGRAM_ID, accounts: vec![(place, true, true)], data: [&8u32.to_le_bytes()[..], &100_000u64.to_le_bytes()].concat() };
        let more = Instruction { program: SYSTEM_PROGRAM_ID, accounts: vec![(hers, true, true), (COUNTER, false, true)], data: [&2u32.to_le_bytes()[..], &(1u64 << 40).to_le_bytes()].concat() };
        let a = t.take(vec![account(6, place, SYSTEM_PROGRAM_ID, vec![]), post(message(&chain, 5, &hers, &[large, more]))], vec![], &[]);
        assert_eq!(a.exits, [Exit::of(&Crossing::given_back(key_of(&hers), 50_000, 7))]);
        let [Proof::Stuck(p)] = &a.proofs[..] else { panic!("what shows it") };
        assert!(p.accounts.len() > 100_000);
        assert!(stripped(&t.member.world, &t.member.of, a.batch.claims(), &crossed(&a)).unwrap().is_empty());
        let mut other = t.state.clone();
        other.svm.get_mut(&COUNTER).unwrap().data[33] ^= 1;
        assert!(DeskState::from_bytes(&t.member, &other.to_bytes()).is_err());
        other.svm.clear();
        assert!(DeskState::from_bytes(&t.member, &other.to_bytes()).is_err());
    }

    /// Somebody with shielded notes.
    struct Trader {
        sk: [u8; 32],
        wallet: Wallet,
        nonce: u8,
        /// Of its last offer: the note, what the spend makes, the offer's last slot, and the seed of its proof.
        last: Option<(amm::Owned, [DrgPool5Note; 3], u64, [u8; 32])>,
        /// What the spend of its last offer is bound to.
        binding: Hash,
    }

    impl Trader {
        fn new(i: u8) -> Self {
            let sk = [0x20 + i; 32];
            Trader { sk, wallet: Wallet::from_seed(&[0x60 + i; 32], &pool5_pk_prf(&sk)), nonce: 0, last: None, binding: [0; 32] }
        }

        fn payee(&mut self) -> dsig_realcrypto::mlkem_diversified::Address {
            self.nonce += 1;
            self.wallet.address(&self.wallet.index(&[self.nonce; 8]))
        }

        /// The guardian root of its address with this owner root.
        fn guard_of(&self, owner: &Hash) -> Hash {
            (1..=self.nonce).map(|n| self.wallet.guardian_root(&self.wallet.index(&[n; 8]))).find(|g| amm::owner_of(&self.sk, g) == *owner).expect("an address of its own")
        }

        /// Its unspent notes of `asset`.
        fn notes(&self, t: &Two, asset: u64) -> Vec<amm::Owned> {
            let (usd, notes) = (t.member.pool.as_ref().unwrap().shielded.asset, t.state.notes.as_ref().unwrap());
            let mine = t.records.iter().flat_map(|r| {
                let of = NoteRecord {
                    kem: Box::new(decode_hex_exact("", &r.ciphertext_hex).unwrap()),
                    body: decode_hex_exact("", &r.body_hex).unwrap(),
                    cm: decode_hex_exact("", &r.commitment_hex).unwrap(),
                };
                match &r.sealed_hex {
                    None => of.open(&self.wallet, &self.sk).into_iter().collect(),
                    Some(s) => of.open_payout(&self.wallet, &self.sk, &hex::decode(s).unwrap(), [NATIVE, usd]),
                }
            });
            mine.filter(|o: &amm::Owned| o.note.asset_id == amm::note_asset(asset) && t.state.spent.iter().all(|s| Some(s.0) != notes.nullifier(o))).collect()
        }

        /// Confidential Hint-MLWE `FlowCurveOrder` (`0` plaintext `(sell, amount, least, owner, salt)` on the wire!):
        /// returns `(MempoolAction::FlowCurveOrder, Spend, FlowOrderCiphertext)`.
        fn offer(&mut self, t: &Two, sell: bool, amount: u64, limit_tick: u64, until: u64) -> (MempoolAction, Spend) {
            use panzk_zkvm::solana_squared::flow_curve::{FlowOrderSpec, FlowSide};
            use panzk_zkvm::solana_squared::flow_keeper::FlowPayee;
            let usd = t.member.pool.as_ref().unwrap().shielded.asset;
            let gives = if sell { usd } else { NATIVE };
            let owned = *self.notes(t, gives).iter().find(|o| o.note.amount >= amount).expect("a note that has as much");
            let (to, back, m) = (self.payee(), self.payee(), self.nonce);
            let venue_id = address_of(&t.member.pool.as_ref().unwrap().pool);
            let key = t.member.pool.as_ref().unwrap().flow_key.as_ref().unwrap();
            let limit_tick = limit_tick.min(127) as u8;
            let side = if sell { FlowSide::Sell } else { FlowSide::Buy };
            let ladder = t.member.pool.as_ref().unwrap().ladder;
            let collateral_per_lot = ladder.collateral(side, limit_tick).unwrap();
            let spec = FlowOrderSpec { side, lot_qty: amount / collateral_per_lot, limit_tick };
            // The record that finds the escrow's owner finds both of its notes: they have the salt of it.
            let (paid, mut payout_rec) = amm::pay_to(&to, gives, amount, &[m; 32]).unwrap();
            let payee = FlowPayee { money_owner: paid.owner_root, goods_owner: paid.owner_root, salt: paid.salt };
            let cap = KeeperFillCap { venue_id, spec, collateral_per_lot, amount, owner: paid.owner_root, salt: [m ^ 0x33; 24], to: payee };
            let escrow = cap.escrow(&amm::note_asset(NATIVE), &amm::note_asset(usd));
            payout_rec.cm = escrow.commitment();
            let third = cap.third_output(&escrow, t.member.pool.as_ref().unwrap().shielded.on_l1()).unwrap();
            let (change, kept) = amm::pay_to(&back, gives, owned.note.amount - amount - third.amount, &[m ^ 0x80; 32]).unwrap();
            let made = [escrow, change, third];
            let (ct, admission) = crate::demo_seed::admitted_order(t.member.pool.as_ref().unwrap(), key, &cap, t.member.profile()).unwrap();
            let notes = t.state.notes.as_ref().unwrap();
            let spend = notes.escrow(&owned, made, until, flow_ciphertext_digest(&ct), t.member.profile(), [m; 32]).unwrap().spend;
            assert_eq!(spend.made[0], escrow.commitment());
            assert_eq!(spend.made[1], change.commitment());
            self.last = Some((owned, made, until, [m; 32]));
            self.binding = flow_order_binding(&notes.scope(), &venue_id, until, &ct);
            let action = MempoolAction::FlowCurveOrder {
                venue_id_hex: hex::encode(venue_id),
                until,
                spend_wire_hex: hex::encode(spend.to_bytes()),
                flow_ciphertext_wire_hex: hex::encode(ct),
                flow_admit_hex: Some(admission),
                payout: wired(&payout_rec),
                change: Some(wired(&kept)),
                keeper_cap_hex: Some(hex::encode(cap.to_bytes())),
                admission_hex: None,
            };
            (action, spend)
        }

        /// Take the note of `x` back: all of it becomes a new note.
        fn renew(&mut self, t: &Two, owned: &amm::Owned) -> MempoolAction {
            let (to, m) = (self.payee(), self.nonce);
            let usd = t.member.pool.as_ref().unwrap().shielded.asset;
            let asset = if owned.note.asset_id == amm::note_asset(NATIVE) { NATIVE } else { usd };
            let (note, kept) = amm::pay_to(&to, asset, owned.note.amount, &[m; 32]).unwrap();
            let notes = t.state.notes.as_ref().unwrap();
            let made = notes.renew(owned, owned.note.amount, (note.owner_root, note.salt), (note.owner_root, [m; 24]), [0; 4], t.state.tip.slot + 1, t.member.profile(), [m; 32]);
            let amm::Op::Renew { spend, .. } = made.unwrap().leg.op else { panic!("a renewal") };
            MempoolAction::ShieldedRenew { spend_wire_hex: hex::encode(spend.to_bytes()), kept: wired(&kept), admission_hex: None }
        }
    }

    fn wired(r: &NoteRecord) -> ShieldedRecordWire {
        ShieldedRecordWire { commitment_hex: hex::encode(r.cm), leaf_index: 0, ciphertext_hex: hex::encode(&r.kem[..]), body_hex: hex::encode(r.body), sealed_hex: None }
    }

    // These batches have no deposits or user exits. Any vault withdrawal
    // pays out previously accrued fees and reduces the fee balance equally.
    fn fees_collected(before: &DeskState, after: &DeskState) -> u64 {
        let drawn = before.ledger.vault.checked_sub(after.ledger.vault).unwrap();
        after.ledger.fees - (before.ledger.fees - drawn)
    }

    /// Every unit of a flow curve's clearing, from the record that everybody is shown ([`FlowFees`]). The escrows of `caps`, what the venue paid and the
    /// reserve before are the notes that the rule makes of them at `clear`, what the venue was given and the reserve after, in both assets (Lean
    /// `FlowReserve.bought_crossing_conserves`). The pool's account has what the notes' account gave, and gave what that was paid. The fee is what the
    /// pool keeps beside its reserves and what the ledger collected, and nothing else was taken. Returns the record.
    fn flow_audit(pool: &PoolEnv, before: &DeskState, after: &DeskState, clear: &FlowClear, caps: &[KeeperFillCap]) -> FlowFees {
        use panzk_zkvm::solana_squared::flow_curve::FlowSide;
        let held = |s: &DeskState| {
            let v = s.ledger.get(&pool.notes).unwrap().as_vk().unwrap().clone();
            [net(&v.port, NATIVE), net(&v.port, pool.shielded.asset)]
        };
        let cleared = after.cleared.clone().unwrap();
        let fc = cleared.flow_curve.clone().expect("a flow curve's clearing");
        let x = fc.fees.clone();
        let (money, goods) = (amm::note_asset(NATIVE), amm::note_asset(pool.shielded.asset));
        let (mut got, mut gave) = ([0i128; 2], [0i128; 2]);
        for c in caps {
            let m = c.mint(clear, &money, &goods).unwrap();
            got[0] += i128::from(m.money.amount);
            got[1] += i128::from(m.goods.amount);
            gave[usize::from(c.spec.side == FlowSide::Sell)] += i128::from(c.amount);
        }
        let moved = [0, 1].map(|i| held(after)[i] - held(before)[i]);
        let crossed = match x.crossed {
            [0, 0] => [0, 0],
            [_, 0] => [-i128::from(x.gave), i128::from(x.paid)],
            _ => [i128::from(x.paid), -i128::from(x.gave)],
        };
        let lots: u64 = caps.iter().filter(|c| c.spec.side == FlowSide::Buy).map(|c| c.spec.lot_qty).sum();
        assert_eq!(x.clearing_fee, if pool.shielded.on_l1() { 0 } else { lots * 5000 });
        assert_eq!(fc.view()["clearingFee"], dec(x.clearing_fee));
        assert_eq!(moved, [crossed[0] - i128::from(x.clearing_fee), crossed[1]]);
        gave[0] += i128::from(x.clearing_fee);
        for cap in caps {
            let fee = cap.fee_note(&cap.escrow(&money, &goods)).unwrap();
            assert!(!after.leaves.iter().any(|cm| cm == &fee.commitment()));
        }
        let (pools, reserves) = ([before, after].map(|s| s.pool.unwrap()), [before, after].map(|s| s.notes.as_ref().unwrap().reserve()));
        for i in 0..2 {
            assert_eq!(gave[i] + moved[i] + i128::from(reserves[0][i]), got[i] + i128::from(reserves[1][i]), "asset {i}");
            assert_eq!(i128::from(x.reserve_gain[i]), i128::from(reserves[1][i]) - i128::from(reserves[0][i]), "asset {i}");
            assert_eq!(i128::from(pools[1].holds()[i]) - i128::from(pools[0].holds()[i]), if x.ladder || x.venue.is_some() { 0 } else { -crossed[i] }, "asset {i}");
        }
        assert_eq!((x.reserve, x.unclaimed), (reserves[1], 0));
        let taken = (pools[1].fees - pools[0].fees, pools[1].withheld - pools[0].withheld, fees_collected(before, after));
        assert_eq!((x.pool_fee, x.withheld, x.settler_fee), taken);
        let fee = x.pool_fee + x.settler_fee + x.venue_fee - x.venue_back;
        assert_eq!((fc.fee, cleared.fee), (fee, fee));
        // The record of what crossed is the one the web shows as traded with the pool.
        assert_eq!((cleared.sell, cleared.amount, cleared.paid), (x.crossed[1] != 0, x.gave, x.paid));
        x
    }

    /// A batch whose orders bought more than they sold crosses with a self-funding venue that sells the pool's asset out of its ladder, where that pays the orders more than
    /// the pool (Lean `VenueFlowCrossing`). The fill is one trade of the venue's, in the batch's own transaction: the venue's account takes the lamports of whole lots and gives
    /// the tokens, the orders' notes are the grains at the batch's price, the reserve keeps what the venue gave beyond that, the proposer has the lamports that no whole lot
    /// took, and the fee is in the venue's books, for its shares and its two pots. A node that starts again and one that follows come to the same. A batch that says the venue
    /// paid a token more is none.
    #[test]
    fn a_batchs_residual_crosses_with_a_self_funding_venue_and_its_fee_is_the_venues() {
        use crate::demo_seed::market_seed::{House, venue};
        use crate::markets::holding;
        use panzk_zkvm::solana_squared::autopoietic_venue::{AutopoieticVenue, Route};
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions { execution: L1ExecutionKind::CommitteeFastPath, max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
        let m = &made.manifest;
        let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
        let (mut sequencer, member) = (env(1), env(2));
        sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
        let signer = load_ed25519_signing_key(made.keys_dir.join("house.key")).unwrap();
        let state = DeskState::genesis(&member, m).unwrap();
        let mut t = Two::new(sequencer, member, state);
        let pool = t.member.pool.clone().unwrap();
        let me = t.member.markets.clone().unwrap();
        assert_eq!(me.asset, pool.shielded.asset, "the venue's ladder sells what the flow curve trades");
        let first = m.genesis_markets.as_ref().unwrap().deposits().unwrap();
        t.batch(&[&first[..], &[(pool.faucet, 1 << 44), (address_of(&pool.pool), m.genesis_pool.as_ref().unwrap().pool_lamports)]].concat(), vec![], &[]);
        let mut who: Vec<Trader> = (0..2).map(Trader::new).collect();
        let pays = who.iter_mut().map(|w| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) }).collect();
        assert!(t.batch(&[], pays, &[]).results.iter().all(Result::is_ok));

        // The house founds the venue: 64 shares of a ladder of three bins that begins in the second, and an endowment.
        let start = venue(&me).unwrap();
        let home = short(&start.key.home());
        for _ in 0..2 {
            let account = t.state.ledger.get(&holding(&me.house, 0)).unwrap().as_vk().unwrap().clone();
            let h = House { inst: t.member.inst, signer: &signer, account: &account, slot: t.state.ledger.slot + 1 };
            let opening = t.state.markets.as_ref().unwrap().venues.get(&home).map_or(&start, |l| &**l).clone();
            let a = t.batch(&[], vec![MempoolAction::Market { act: h.liquidity(opening).unwrap().unwrap() }], &[]);
            assert!(a.results.iter().all(Result::is_ok), "{:?}", a.results);
        }
        let open = |s: &DeskState| s.markets.as_ref().unwrap().venues[&home].before.clone();
        let key = start.key.clone();
        assert_eq!((open(&t.state).vault.depth(), open(&t.state).vault.fee_pot), (64, 0));
        let port = |s: &DeskState, of: &Root| {
            let v = s.ledger.get(of).unwrap().as_vk().unwrap().clone();
            [net(&v.port, NATIVE), net(&v.port, pool.shielded.asset)]
        };

        // The batch of orders a quarter above the pool's price: 80 grains bought of whoever sells them cheapest. The pool would give 412,827 tokens for the 1,840,320
        // lamports. The venue sells whole lots of 100,000 tokens at 120,000 lamports and its fee.
        let until = t.state.tip.slot + 3;
        let orders = [who[0].offer(&t, false, 3 * SOL, 80, until), who[1].offer(&t, true, 300_000_000, 50, until)];
        let before = t.state.clone();
        let slot = before.ledger.slot + 1;
        let ask = Ask { sell: false, amount: 1_840_320, least: 327_680 };
        let (at, fill) = markets::venue_for_flow_ask(before.markets.as_ref().unwrap(), &before.ledger, slot, pool.shielded.asset, &ask).unwrap();
        assert_eq!((at, fill.route.clone(), fill.paid), (home, Route::Ladder { delta_lots: 15 }, 1_500_000));
        // Fifteen lots cost 1,800,000 lamports, and the fee is two parts in a hundred of that and one lamport; of it as many lamports come back as slots went by, ten at the most.
        assert!(fill.paid > 412_827 && fill.gave <= ask.amount && fill.fee == 36_001 && fill.back <= 10);
        assert_eq!(fill.gave, 1_800_000 + fill.fee - fill.back);
        let a = t.batch(&[], orders.iter().map(|o| o.0.clone()).collect(), &[]);
        assert!(a.results.iter().all(|r| r.as_ref().is_ok_and(|r| r["pendingSelfSettle"] == json!(true))), "{:?}", a.results);
        a.tape.run().unwrap();
        let clear = FlowPaid::from_bytes(&hex::decode(PublicPart::from_bytes(&a.script.public).unwrap().flow_paid_hex.as_ref().unwrap()).unwrap()).unwrap().clear;
        let x = flow_audit(&pool, &before, &t.state, &clear, &caps_of(&orders));
        assert_eq!((x.crossed, x.ladder, x.gave, x.owed, x.paid), ([80, 0], false, ask.amount, ask.least, fill.paid));
        assert_eq!((x.venue.as_deref(), x.venue_fee, x.venue_back, x.pool_fee), (Some(&hex::encode(address_of(&home))[..]), fill.fee, fill.back, 0));
        // The venue's account took what its whole lots cost with the fee, and gave the tokens; what was left of the grains' price is the proposer's.
        let moved = [0, 1].map(|i| port(&t.state, &home)[i] - port(&before, &home)[i]);
        assert_eq!(moved, [i128::from(fill.gave), -i128::from(fill.paid)]);
        assert_eq!(x.settler_fee, ask.amount - fill.gave + x.clearing_fee);
        // The reserve has what the venue gave beyond the batch's price, and the pool had no part in it.
        assert_eq!((x.reserve_gain, t.state.pool), ([0, (fill.paid - ask.least) as i64], before.pool));
        // The venue's books are those of the trade: the fee is its shares' and its two pots', less what came back.
        let (was, is) = (open(&before), open(&t.state));
        assert_eq!(is, fill.after);
        let pots = |v: &AutopoieticVenue| v.vault.fee_pot + v.gauge.kernel.bounty + v.gauge.keeper_pot;
        assert_eq!(pots(&is) - pots(&was) + fill.back, fill.fee);
        assert!(is.vault.fee_pot > was.vault.fee_pot && is.vault.cum_fee > was.vault.cum_fee);
        // And its account holds what its books say, in both assets.
        let says = is.holds(&key);
        assert_eq!(port(&t.state, &home), [net(&says, NATIVE), net(&says, pool.shielded.asset)]);

        // A node that follows the batch from its public part comes to the same venue and the same record. `Two::batch` has had a member make the batch without proving it, a
        // node make its state again from the script, and one start again from the state's bytes.
        let public = PublicPart::from_bytes(&a.script.public).unwrap();
        let mut another = env(3);
        another.pool.as_mut().unwrap().flow_key = t.member.pool.as_ref().unwrap().flow_key.clone();
        let followed = assemble(&mut another, &before, &public, &[], false).unwrap();
        assert_eq!((open(&followed.after), &followed.after.cleared), (fill.after.clone(), &t.state.cleared));
        // Whoever says that the venue gave a token more makes no batch.
        let mut paid = FlowPaid::from_bytes(&hex::decode(public.flow_paid_hex.as_ref().unwrap()).unwrap()).unwrap();
        assert_eq!(paid.pool_paid, Some(fill.paid));
        paid.pool_paid = Some(fill.paid + 1);
        let other = PublicPart { flow_paid_hex: Some(hex::encode(paid.to_bytes())), ..public.clone() };
        let b = assemble(&mut another, &before, &other, &[], false).unwrap();
        assert!(b.results.iter().all(Result::is_err), "{:?}", b.results);
    }

    /// The proof that a custody vault settles by reads no private notes. An order of one that got into a batch would stop the vault at that batch, so it is refused before it is in any.
    #[test]
    fn a_custody_vault_takes_no_private_order() {
        use panzk_zkvm::solana_squared::flow_curve::FlowSide;
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions {
            pool: true, custody: true, max_seqs: 8, max_rounds: 1, ticket_bits: 0, tickets: 0, relays: Some(0),
            execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
            ..KeygenOptions::new(dir.path().join("net"))
        }).unwrap();
        let m = &made.manifest;
        let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
        let (mut sequencer, member) = (env(1), env(2));
        assert!(member.claimless && member.proved);
        sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
        let state = DeskState::genesis(&member, m).unwrap();
        let mut t = Two::new(sequencer, member, state);
        let pool = t.member.pool.clone().unwrap();
        // No note gets there either, so the rule is lifted until there is one to offer.
        let rule = |t: &mut Two, on: bool| (t.sequencer.claimless, t.member.claimless) = (on, on);
        rule(&mut t, false);
        t.batch(&[(pool.faucet, 1 << 44), (address_of(&pool.pool), m.genesis_pool.as_ref().unwrap().pool_lamports)], vec![], &[]);
        let mut alice = Trader::new(0);
        let pay = MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(alice.payee().0) };
        assert!(t.batch(&[], vec![pay], &[]).results[0].is_ok());
        let until = t.state.tip.slot + 3;
        let order = alice.offer(&t, false, 3 * pool.ladder.collateral(FlowSide::Buy, 63).unwrap(), 63, until).0;

        rule(&mut t, true);
        let notes = |s: &DeskState| (s.notes.as_ref().unwrap().commitment(), s.opened_notes.clone());
        let before = notes(&t.state);
        let mut d = Draft::new(&mut t.sequencer, &t.state, &[]).unwrap();
        assert_eq!(d.offer(&mut t.sequencer, order.clone().into()).err(), Some(NOTES_UNSHOWN.to_string()));
        assert!(d.swaps.is_empty());
        // Also a batch that somebody made with it in it: there it does nothing, for a member as for the sequencer.
        let refused = t.batch(&[], vec![order.clone()], &[]);
        assert_eq!(refused.results, [Err(NOTES_UNSHOWN.to_string())]);
        assert!(refused.proofs.is_empty());
        assert_eq!(notes(&t.state), before);

        // The order was good: without the rule it is taken.
        rule(&mut t, false);
        let mut d = Draft::new(&mut t.sequencer, &t.state, &[]).unwrap();
        d.offer(&mut t.sequencer, order.into()).unwrap();
        assert_eq!(d.swaps.len(), 1);
    }

    /// At tick 75 one grain on each of 456 buy lots leaves 200 grains beyond the
    /// seller's 256. The first ladder bin beats the pool, but only off L1.
    #[test]
    fn dark_ladder_flow_is_paid_once_and_l1_uses_the_pool() {
        use panzk_zkvm::solana_squared::flow_curve::FlowSide;
        for on_l1 in [false, true] {
            let dir = tempfile::tempdir().unwrap();
            let mut made = generate_cluster_configs(&KeygenOptions { execution: L1ExecutionKind::CommitteeFastPath, max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
            let m = &mut made.manifest;
            // Give the same market an account whose legs L1 follows, including its ledger key.
            if on_l1 {
                m.genesis_pool.as_mut().unwrap().shown_to_l1 = true;
                let p = PoolEnv::of(m).unwrap().unwrap();
                let accounts = m.genesis_ledger().unwrap().accounts().map(|(&k, a)| {
                    let mut a = a.clone();
                    if k == p.notes && let Account::Vk(v) = &mut a {
                        v.vk = wide(&vk_of(&VkDesc::Shielded(p.shielded)));
                    }
                    (k, a)
                }).collect();
                let ledger = Ledger::genesis(accounts, &[panzk_zkvm::solana_squared::note_box::note_box_vk()]).unwrap();
                m.genesis_ledger_hex = hex::encode(ledger.to_snapshot_bytes());
            }
            let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
            let (mut sequencer, member) = (env(1), env(2));
            sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
            let state = DeskState::genesis(&member, m).unwrap();
            let mut t = Two::new(sequencer, member, state);
            let pool = t.member.pool.clone().unwrap();
            let me = t.member.markets.clone().unwrap();
            assert_eq!(pool.shielded.on_l1(), on_l1);
            t.batch(&[(pool.faucet, 1 << 44), (address_of(&pool.pool), m.genesis_pool.as_ref().unwrap().pool_lamports)], vec![], &[]);
            let mut who = [Trader::new(0), Trader::new(1)];
            let pays = who.iter_mut().map(|w| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) }).collect();
            assert!(t.batch(&[], pays, &[]).results.iter().all(Result::is_ok));
            let before = t.state.clone();
            let until = before.tip.slot + 3;
            let orders = [
                who[0].offer(&t, false, 456 * pool.ladder.collateral(FlowSide::Buy, 75).unwrap(), 75, until),
                who[1].offer(&t, true, pool.ladder.collateral(FlowSide::Sell, 50).unwrap(), 50, until),
            ];
            let ask = Ask { sell: false, amount: 4_316_800, least: 819_200 };
            let pool_fill = fission::run(&pool.amm, &before.pool.unwrap(), &[ask]).unwrap().0;
            let (after, paid, surplus, _, _) = markets::clear_dark_ladder_for_flow_ask(&me, &before.markets.as_ref().unwrap().dark_ladder, ask).unwrap();
            assert!(paid > pool_fill.paid[0] && pool_fill.paid[0] >= ask.least && surplus > 0);
            // Two::batch also checks the wire proofs together with stripped -> Book::settle.
            let a = t.batch(&[], orders.iter().map(|o| o.0.clone()).collect(), &[]);
            assert_eq!(a.results.len(), 2);
            assert!(
                a.results.iter().all(|r| r.as_ref().is_ok_and(|r| if on_l1 { r["money"].is_string() } else { r["pendingSelfSettle"] == json!(true) })),
                "{:?}",
                a.results,
            );
            a.tape.run().unwrap();
            let x = &t.state.cleared.as_ref().unwrap().flow_curve.as_ref().unwrap().fees;
            assert_eq!((x.crossed, x.gave, x.owed, x.ladder, &x.venue), ([200, 0], ask.amount, ask.least, !on_l1, &None));
            let ladder = a.proofs.iter().position(|p| matches!(p, Proof::DarkLadder(_)));
            if on_l1 {
                assert!(ladder.is_none());
                assert_eq!(t.state.ledger.get(&me.dark_ladder), before.ledger.get(&me.dark_ladder));
                assert_eq!((t.state.pool, x.paid), (Some(pool_fill.after), pool_fill.paid[0]));
                assert_eq!((x.clearing_fee, x.settler_fee, x.reserve, fees_collected(&before, &t.state)), (0, 0, [0; 2], 0));
                continue;
            }
            let public = PublicPart::from_bytes(&a.script.public).unwrap();
            let clear = FlowPaid::from_bytes(&hex::decode(public.flow_paid_hex.as_ref().unwrap()).unwrap()).unwrap().clear;
            let x = flow_audit(&pool, &before, &t.state, &clear, &caps_of(&orders));
            assert_eq!((x.paid, x.reserve_gain, x.pool_fee), (paid, [0, (paid - ask.least) as i64], 0));
            assert_eq!((x.clearing_fee, x.settler_fee), (456 * 5_000, 456 * 5_000 + surplus));
            assert_eq!(t.state.markets.as_ref().unwrap().dark_ladder, after);
            let port = |s: &DeskState| vk_account(&s.ledger, &me.dark_ladder).unwrap().port.clone();
            let moved = [NATIVE, pool.shielded.asset].map(|asset| net(&port(&t.state), asset) - net(&port(&before), asset));
            assert_eq!(moved, [i128::from(ask.amount - surplus), -i128::from(paid)]);
            assert_eq!(a.proofs.iter().filter(|p| matches!(p, Proof::DarkLadder(_))).count(), 1);

            // Real trade, wrong transaction: its evidence cannot pay this residual.
            let mut claims = a.batch.claims().to_vec();
            let Claim::Leg { tx, key, .. } = &mut claims[ladder.unwrap()] else { panic!("a ladder leg") };
            assert_eq!(*key, me.dark_ladder);
            tx[0] ^= 1;
            let err = t.member.with_tables(&public, |env| stripped(&env.world, &env.of, &claims, &a.proofs)).unwrap_err();
            assert!(err.contains("orders of a pool's proof"), "{err}");

            // Bearer proof of the same sweep in the same transaction: bearer_vk adds nothing to Book::traded.
            let mut bearer_claims = a.batch.claims().to_vec();
            let Claim::Leg { key, vk, .. } = &mut bearer_claims[ladder.unwrap()] else { panic!("a ladder leg") };
            *key = short(&me.dark_ladder_key.bearer_home(true));
            *vk = short(&me.dark_ladder_key.bearer_vk());
            let err = t.member.with_tables(&public, |env| stripped(&env.world, &env.of, &bearer_claims, &a.proofs)).unwrap_err();
            assert!(err.contains("orders of a pool's proof"), "{err}");

            // Replay the same payment with a different ladder number or asset.
            // Neither key may quote the real ladder's better fill.
            for wrong_asset in [false, true] {
                let mut other = me.clone();
                if wrong_asset { other.dark_ladder_key.asset += 1 } else { other.dark_ladder_key.number += 1 }
                t.member.markets = Some(other);
                let b = assemble(&mut t.member, &before, &public, &[], false).unwrap();
                assert_eq!(b.results.len(), 2);
                assert!(
                    b.results.iter().all(|r| r.as_ref().is_err_and(|e| e.contains("a clearing that is not what the sums and the venue make it"))),
                    "{:?}",
                    b.results,
                );
                for k in [pool.notes, pool.pool, me.dark_ladder] {
                    assert_eq!(b.after.ledger.get(&k), before.ledger.get(&k));
                }
                assert_eq!(fees_collected(&before, &b.after), 0);
                assert_eq!(b.after.notes.as_ref().unwrap().reserve(), before.notes.as_ref().unwrap().reserve());
                assert_eq!(b.after.markets.as_ref().unwrap().dark_ladder, before.markets.as_ref().unwrap().dark_ladder);
            }
            t.member.markets = Some(me);
            let settle = settlements(&t, &orders, &clear);
            assert!(t.batch(&[], settle, &[]).results.iter().all(Result::is_ok));
            assert!(t.state.notes.as_ref().unwrap().pending().is_empty());
        }
    }

    /// The keepers' openings of orders made by [`Trader::offer`].
    fn caps_of(orders: &[(MempoolAction, Spend)]) -> Vec<KeeperFillCap> {
        let cap = |a: &MempoolAction| {
            let MempoolAction::FlowCurveOrder { keeper_cap_hex: Some(c), .. } = a else { unreachable!() };
            KeeperFillCap::from_bytes(&hex::decode(c).unwrap()).unwrap()
        };
        orders.iter().map(|o| cap(&o.0)).collect()
    }

    /// Each owner of `orders`, which cleared at `clear` and wait, settles its own: the actions, in their order.
    fn settlements(t: &Two, orders: &[(MempoolAction, Spend)], clear: &FlowClear) -> Vec<MempoolAction> {
        let pool = t.member.pool.as_ref().unwrap();
        let terms = SelfTerms { venue: address_of(&pool.pool), money: amm::note_asset(NATIVE), goods: amm::note_asset(pool.shielded.asset), clear: *clear };
        let bound = flow_self_settle_binding(&t.state.notes.as_ref().unwrap().scope());
        let settle = |((action, spend), cap): (&(MempoolAction, Spend), KeeperFillCap)| {
            let MempoolAction::FlowCurveOrder { payout, .. } = action else { unreachable!() };
            let (made, amounts, proof) = panzk_zkvm::solana_squared::flow_settle::prove_self_settle(&terms, &cap, &bound, t.member.profile(), [0x91; 32]).unwrap();
            assert_eq!(made[0], spend.made[0]);
            let of = |i: usize| ShieldedRecordWire { commitment_hex: hex::encode(made[i + 1]), sealed_hex: Some(hex::encode(amounts[i])), ..payout.clone() };
            MempoolAction::FlowSelfSettle { escrow_cm_hex: hex::encode(made[0]), money_record: of(0), goods_record: of(1), proof_hex: hex::encode(proof.to_bytes()) }
        };
        orders.iter().zip(caps_of(orders)).map(settle).collect()
    }

    /// A batch at the pool's own price, whose odd grain the pool pays a little under that price because it takes a fee. Nobody is paid while the venue's
    /// reserve is empty, as it was before there was one. Once a crossing away from the pool's price has left the reserve something, a batch of the same
    /// orders is paid: the reserve gives the nineteen tokens that are missing, the pool has its fee of 55 lamports, and every unit is where the record says.
    #[test]
    fn a_batch_at_the_pools_own_price_is_paid_from_the_venues_reserve() {
        use panzk_zkvm::solana_squared::flow_curve::FlowSide;
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions { execution: L1ExecutionKind::CommitteeFastPath, max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
        let m = &made.manifest;
        let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
        let (mut sequencer, member) = (env(1), env(2));
        sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
        let state = DeskState::genesis(&member, m).unwrap();
        let mut t = Two::new(sequencer, member, state);
        let pool = t.member.pool.clone().unwrap();
        let venue_id = address_of(&pool.pool);
        t.batch(&[(pool.faucet, 1 << 44), (venue_id, m.genesis_pool.as_ref().unwrap().pool_lamports)], vec![], &[]);
        let mut who: Vec<Trader> = (0..6).map(Trader::new).collect();
        let pays = who.iter_mut().map(|w| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) }).collect();
        assert!(t.batch(&[], pays, &[]).results.iter().all(Result::is_ok));

        // Tick 63 of the pool's ladder is the pool's own price to a sixth of a hundredth, and the pool's fee is three tenths of one.
        let (lot_money, lot_goods) = (pool.ladder.collateral(FlowSide::Buy, 63).unwrap(), pool.ladder.collateral(FlowSide::Sell, 63).unwrap());
        assert_eq!((pool.ladder.price(63), pool.amm.terms.fee.parts, lot_money, lot_goods), (Some(18_176), 30, 4_653_056, 1_048_576));
        let clear_of = |a: &Assembled| {
            let public = PublicPart::from_bytes(&a.script.public).unwrap();
            FlowPaid::from_bytes(&hex::decode(public.flow_paid_hex.as_ref().unwrap()).unwrap()).unwrap().clear
        };
        let paid_all = |a: &Assembled| a.results.iter().all(|r| r.as_ref().is_ok_and(|r| r["pendingSelfSettle"] == json!(true)));
        let held = |s: &DeskState| s.ledger.get(&pool.notes).unwrap().as_vk().unwrap().port.clone();

        let spot = Pool { lamports: lot_money, tokens: lot_goods, ..t.state.pool.unwrap() };
        let quote = pool.quote_flow(&spot, false, 3 * (lot_money + 5_000)).unwrap();
        assert_eq!((quote["lots"].clone(), quote["fee"].clone(), quote["pays"].clone()), (dec(3), dec(15_000), dec(3 * lot_goods)));
        assert_eq!(pool.quote_flow(&spot, true, 2 * lot_goods).unwrap()["fee"], dec(0));
        assert!(pool.quote_flow(&spot, false, lot_money + 4_999).is_err());
        assert!(pool.quote_flow(&spot, true, lot_goods + 1).is_err());
        let mut l1 = pool.clone();
        l1.shielded.out.as_mut().unwrap().legs = true;
        assert_eq!(l1.quote_flow(&spot, false, lot_money).unwrap()["fee"], dec(0));

        // 1. Three lots bought and two sold at the tick: 510 or 513 grains for 512, so two grains are sold to the pool or one is bought of it. The pool pays
        // 36,298 lamports where 36,352 are owed, or 4,077 tokens where 4,096 are. Nobody is paid, and nothing has moved.
        let until = t.state.tip.slot + 3;
        let orders = [who[0].offer(&t, false, 3 * lot_money, 63, until), who[1].offer(&t, true, 2 * lot_goods, 63, until)];
        let before = t.state.clone();
        let mut unpaid = orders[0].0.clone();
        if let MempoolAction::FlowCurveOrder { spend_wire_hex, .. } = &mut unpaid {
            let mut spend = orders[0].1.clone();
            spend.made[2][0] ^= 1;
            *spend_wire_hex = hex::encode(spend.to_bytes());
        }
        let mut draft = Draft::new(&mut t.sequencer, &before, &[]).unwrap();
        assert!(draft.offer(&mut t.sequencer, unpaid.clone().into()).unwrap_err().contains("fee commitment"));
        let other = PublicPart { items: vec![unpaid.into(), orders[1].0.clone().into()], flow_items: vec![0, 1], ..PublicPart::default() };
        assert!(sum_of(&t.member, &other).unwrap_err().contains("fee commitment"));
        let a = t.batch(&[], orders.iter().map(|o| o.0.clone()).collect(), &[]);
        assert!(a.results.iter().all(|r| r.as_ref().is_ok_and(|r| r["met"] == json!(false) && r["waits"] == json!(false))), "{:?}", a.results);
        let (_, idle) = Idle::read(&a.script.public).unwrap();
        assert_eq!(idle.orders.values().map(|r| r.at).collect::<Vec<_>>(), [Some(0), Some(1)]);
        let locked = PublicPart::from_bytes(&a.signed_inputs().unwrap()).unwrap();
        let settlement = a.settlement_public().unwrap();
        assert_eq!((settlement.slot, settlement.rotation, settlement.deposits, settlement.open_tickets),
                   (locked.slot, locked.rotation, locked.deposits, locked.open_tickets));
        assert_eq!(locked.flow_items, [0, 1]);
        assert!(settlement.flow_items.is_empty());
        assert!(a.script.public.len() * 5 < a.signed_inputs().unwrap().len());
        assert!(t.state.cleared.is_none() && t.state.pool == before.pool && held(&t.state) == held(&before));
        assert_eq!(before.ledger.fees, t.state.ledger.fees, "an unspent order pays nothing");
        assert_eq!(t.state.notes.as_ref().unwrap().reserve(), [0, 0]);
        let plain = t.state.to_bytes();
        assert_eq!(DeskState::from_bytes(&t.member, &plain).unwrap().notes.as_ref().unwrap().reserve(), [0, 0]);
        // The sum was opened, so their notes are in no other, also for a node that starts again.
        let notes: BTreeSet<[Hash; 2]> = orders.iter().map(|o| o.1.nullifiers).collect();
        assert_eq!((&t.state.opened_notes, &DeskState::from_bytes(&t.member, &plain).unwrap().opened_notes), (&notes, &notes));

        // 2. A batch a quarter above the pool's price buys 80 grains of the pool, which pays 412,827 tokens where the orders are owed 327,680.
        let until = t.state.tip.slot + 3;
        let orders = [who[2].offer(&t, false, 3 * SOL, 80, until), who[3].offer(&t, true, 300_000_000, 50, until)];
        let before = t.state.clone();
        let a = t.batch(&[], orders.iter().map(|o| o.0.clone()).collect(), &[]);
        assert!(paid_all(&a), "{:?}", a.results);
        let x = flow_audit(&pool, &before, &t.state, &clear_of(&a), &caps_of(&orders));
        assert_eq!((x.crossed, x.ladder, x.gave, x.owed, x.paid, x.pool_fee), ([80, 0], false, 1_840_320, 327_680, 412_827, 5_521));
        assert_eq!((x.reserve_gain, x.reserve), ([0, 85_147], [0, 85_147]));

        // 3. Now the same trader is on both sides. Of the two clearings the reserve can help the one that buys a grain: it has tokens and no lamports.
        let until = t.state.tip.slot + 3;
        let orders = [who[4].offer(&t, false, 3 * lot_money, 63, until), who[4].offer(&t, true, 2 * lot_goods, 63, until)];
        let before = t.state.clone();
        let a = t.batch(&[], orders.iter().map(|o| o.0.clone()).collect(), &[]);
        assert!(paid_all(&a), "{:?}", a.results);
        let clear = clear_of(&a);
        assert_eq!((clear.tick, clear.k_buy, clear.k_sell), (63, 171, 256));
        let x = flow_audit(&pool, &before, &t.state, &clear, &caps_of(&orders));
        assert_eq!((x.crossed, x.ladder, x.gave, x.owed, x.paid, x.pool_fee), ([1, 0], false, 18_176, 4_096, 4_077, 55));
        assert_eq!((x.reserve_gain, x.reserve), ([0, -19], [0, 85_128]));
        assert_eq!((x.clearing_fee, x.settler_fee, t.state.cleared.as_ref().unwrap().fee), (15_000, 15_000, 15_055));
        assert!(19 * pool.ladder.price(127).unwrap() < x.clearing_fee * clear.size);
        assert_eq!(quote["fee"], dec(x.clearing_fee));
        assert_eq!(fees_collected(&before, &t.state), 15_000);

        // The reserve is in the account's state: a node that restarts has it, and one that follows the batch from its public part comes to the same account
        // and the same record.
        let again = DeskState::from_bytes(&t.member, &t.state.to_bytes()).unwrap();
        assert_eq!((again.notes.as_ref().unwrap().reserve(), again.notes.as_ref().unwrap().commitment()), ([0, 85_128], t.state.notes.as_ref().unwrap().commitment()));
        let public = PublicPart::from_bytes(&a.script.public).unwrap();
        let mut another = env(3);
        another.pool.as_mut().unwrap().flow_key = t.member.pool.as_ref().unwrap().flow_key.clone();
        let followed = assemble(&mut another, &before, &public, &[], false).unwrap();
        assert_eq!(followed.after.notes.as_ref().unwrap().commitment(), t.state.notes.as_ref().unwrap().commitment());
        assert_eq!(followed.after.cleared, t.state.cleared);
        // Whoever says that the pool paid the batch's price, and so that the reserve gave nothing, makes no batch.
        let mut paid = FlowPaid::from_bytes(&hex::decode(public.flow_paid_hex.as_ref().unwrap()).unwrap()).unwrap();
        assert_eq!(paid.pool_paid, Some(4_077));
        paid.pool_paid = Some(4_096);
        let other = PublicPart { flow_paid_hex: Some(hex::encode(paid.to_bytes())), ..public.clone() };
        let b = assemble(&mut another, &before, &other, &[], false).unwrap();
        assert!(b.results.iter().all(Result::is_err), "{:?}", b.results);

        // A completely internal trade has no odd grain, but still pays the ledger.
        let until = t.state.tip.slot + 3;
        let orders = [who[5].offer(&t, false, lot_money, 63, until), who[5].offer(&t, true, lot_goods, 63, until)];
        let before = t.state.clone();
        let a = t.batch(&[], orders.iter().map(|o| o.0.clone()).collect(), &[]);
        assert!(paid_all(&a), "{:?}", a.results);
        let x = flow_audit(&pool, &before, &t.state, &clear_of(&a), &caps_of(&orders));
        assert_eq!((x.crossed, x.reserve_gain, x.settler_fee, x.pool_fee), ([0, 0], [0, 0], 5_000, 0));
        assert_eq!(before.pool, t.state.pool);
    }

    /// These tests require deferred collection by each owner. The proof vault
    /// currently pays out in the clearing batch, so opt in to the old fixture
    /// here until it can carry outstanding escrows across batches.
    fn owner_collection_network(dir: &std::path::Path) -> crate::cli::GeneratedCluster {
        let made = generate_cluster_configs(&KeygenOptions {
            max_seqs: 1, max_rounds: 1, ticket_bits: 0,
            execution: L1ExecutionKind::CommitteeFastPath, ..KeygenOptions::new(dir.join("net"))
        }).unwrap();
        assert!(!made.manifest.genesis_pool.as_ref().unwrap().shown_to_l1);
        made
    }

    /// The last of the public network's members is dropped from a slab by the signed words of members with more than two thirds of the stake that it did not answer them, and by nothing less: not by its own
    /// word, nor by words of another ticket, of another seat, of another network, or that somebody else signed. A member that the others would not bear to lose is dropped by no words at all.
    #[test]
    fn a_seat_is_dropped_by_the_words_of_a_quorum_and_by_nothing_less() {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions { max_seqs: 4, max_rounds: 1, ticket_bits: 0, producers: vec![30, 25, 20, 15, 10], ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
        let env = Env::new(&made.manifest, None, &dir.path().join("env")).unwrap();
        let s = DeskState::genesis(&env, &made.manifest).unwrap().seats;
        let keys: Vec<SigningKey> = (0..5).map(|i| load_ed25519_signing_key(made.keys_dir.join(format!("committee-{i}.ed25519.key"))).unwrap()).collect();
        let (word, epoch) = ((tickets::SLAB, 7, 4), env.roster.epoch);
        let says = |by: usize, of: (u32, u32, u32), instance: &[u8; 32]| hex::encode(keys[by].sign(&tickets::silent_word(instance, epoch, (of.0, of.1), of.2)).to_bytes());
        let of = |who: &[usize], w| who.iter().map(|i| (*i as u32, says(*i, w, &env.instance))).collect::<Vec<_>>();
        let drops = |by: &[(u32, String)]| s.drops(&env, 0, word, by);
        assert!(drops(&of(&[0, 1, 2], word)) && drops(&of(&[0, 1, 3], word)) && drops(&of(&[0, 1, 2, 3], word)));
        // 65, and 60 of 100.
        assert!(!drops(&of(&[0, 2, 3], word)) && !drops(&of(&[1, 2, 3], word)) && !drops(&[]));
        assert!(!drops(&of(&[0, 1, 4], word)), "a seat's word of itself");
        assert!(!drops(&of(&[0, 1, 2], (tickets::SLAB, 8, 4))) && !drops(&of(&[0, 1, 2], (tickets::SLAB, 7, 3))));
        let two = of(&[0, 1], word);
        let and = |x: (u32, String)| [two.clone(), vec![x]].concat();
        assert!(!drops(&and((2, says(2, word, &[9; 32])))) && !drops(&and((2, says(3, word, &env.instance)))) && !drops(&and(two[1].clone())));
        // The one with 15: two of the others may lie, and then two are left where three open.
        let fourth = (tickets::SLAB, 7, 3);
        assert!(!s.drops(&env, 0, fourth, &of(&[0, 1, 2, 4], fourth)));
    }

    /// **Nobody is read by the difference of two sums.** Alice and Bob trade at the pool's own price, their sum is opened and nobody is paid. Both offer the same note again, unchanged, and Carol comes in.
    /// With all three in the next sum everybody has Carol's order from the two public ones: her side, her price and how many lots. It is computed here from the public parts alone, and what the ledger does is
    /// that no such batch is made: whoever offers a note of an opened sum again is told to make a new one of it first, and then trades as anybody.
    #[test]
    fn an_order_offered_again_unchanged_reads_nobody_elses() {
        use dreggference_wire::pool5::{POOL5_QUAD_DEPTH, SparsePool5Tree};
        use panzk_zkvm::solana_squared::flow_curve::FlowSide;
        let dir = tempfile::tempdir().unwrap();
        let made = owner_collection_network(dir.path());
        let m = &made.manifest;
        let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
        let (mut sequencer, member) = (env(1), env(2));
        sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
        let state = DeskState::genesis(&member, m).unwrap();
        let mut t = Two::new(sequencer, member, state);
        let pool = t.member.pool.clone().unwrap();
        t.batch(&[(pool.faucet, 1 << 44), (address_of(&pool.pool), m.genesis_pool.as_ref().unwrap().pool_lamports)], vec![], &[]);
        let mut who: Vec<Trader> = (0..5).map(Trader::new).collect();
        let pays = who.iter_mut().map(|w| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) }).collect();
        assert!(t.batch(&[], pays, &[]).results.iter().all(Result::is_ok));
        let lot = [FlowSide::Buy, FlowSide::Sell].map(|s| pool.ladder.collateral(s, 63).unwrap());
        let until = t.state.tip.slot + 3;
        let first = [who[0].offer(&t, false, 3 * lot[0], 63, until), who[1].offer(&t, true, 2 * lot[1], 63, until)];
        let a = t.batch(&[], first.iter().map(|o| o.0.clone()).collect(), &[]);
        assert!(a.results.iter().all(|r| r.as_ref().is_ok_and(|r| r["met"] == json!(false) && r["again"] == json!(crate::inputs::IN_A_SUM))), "{:?}", a.results);

        // What anybody has of a batch, who has no key and no order in it: its sum at each price, by the orders and the members' shares that its public part has.
        let shows = |t: &Two, seq: u64, orders: &[MempoolAction]| {
            let mut p = PublicPart { items: orders.iter().cloned().map(Into::into).collect(), flow_items: (0..orders.len() as u32).collect(), ..PublicPart::default() };
            let sum = sum_of(&t.member, &p).unwrap().unwrap().0;
            p.flow_shares_hex = t.seats[1..].iter().map(|s| hex::encode(s.partial_decrypt(&sum, seq).unwrap().to_bytes())).collect();
            let opened = t.member.opened_flow(&p).expect("a quorum's shares open it");
            let demand = opened.demand_opt().expect("legacy full-curve mode carries demand curve");
            assert_eq!(
                opened.canonical_digest(),
                dsig_field::keccak::digest50_framed(b"solana-squared.opened-sum/v1", &[&demand.to_bytes(), opened.notes().as_flattened()]),
                "legacy v1 canonical_digest must match digest50_framed byte-for-byte"
            );
            demand.clone()
        };
        let before = t.state.clone();
        let until = t.state.tip.slot + 3;
        let again = [who[0].offer(&t, false, 3 * lot[0], 63, until), who[1].offer(&t, true, 2 * lot[1], 63, until)];
        // The second of the two is of no note, where an order spends one, and new each time.
        let nullifiers = |o: &[(MempoolAction, Spend)]| o.iter().map(|o| o.1.nullifiers[0]).collect::<Vec<_>>();
        assert_eq!(nullifiers(&again), nullifiers(&first), "offered again unchanged, the note is the same");
        assert_ne!(intent_of(&again[0].0), intent_of(&first[0].0), "and the order is another");
        let carol = who[2].offer(&t, false, 5 * pool.ladder.collateral(FlowSide::Buy, 70).unwrap(), 70, until);
        let all: Vec<MempoolAction> = [&again[0], &again[1], &carol].iter().map(|o| o.0.clone()).collect();
        let b = t.batch(&[], all.clone(), &[]);
        let public = PublicPart::from_bytes(&b.signed_inputs().unwrap()).unwrap();
        if public.flow_items == [0, 1, 2] {
            let [one, two] = [shows(&t, before.seq - 1, &first.each_ref().map(|o| o.0.clone())), shows(&t, before.seq, &all)];
            let more = |a: &[u64], b: &[u64]| a.iter().zip(b).map(|(a, b)| a - b).collect::<Vec<_>>();
            let (buys, sells) = (more(&two.buy_demand_by_tick, &one.buy_demand_by_tick), more(&two.sell_supply_by_tick, &one.sell_supply_by_tick));
            let tick = buys.iter().rposition(|n| *n != 0).unwrap();
            assert!(sells.iter().all(|n| *n == 0));
            panic!("everybody reads Carol's order in two public sums: she buys {} lots at tick {tick} or below", buys[tick]);
        }
        assert!(public.flow_items.is_empty());
        let told: Vec<_> = b.results.iter().map(|r| r.as_ref().err().map(String::as_str)).collect();
        assert_eq!(told[..2], [Some(crate::inputs::IN_A_SUM); 2], "{:?}", b.results);
        assert_eq!(b.results[2].as_ref().unwrap()["waits"], json!(true), "hers waits for somebody new");
        // A batch that somebody else makes with them has them waiting for nobody either.
        let other = PublicPart { flow_items: vec![0, 1, 2], ..public };
        let run = assemble(&mut t.member, &before, &other, &[], false).unwrap();
        assert!(run.results[..2].iter().all(Result::is_err));

        // They take their notes back, and what they offer then is nobody's of the first sum as far as anybody can see. The old ones are forgotten, for they are spent.
        let shown = json!({ "openedNotes": t.state.opened_notes.iter().flatten().map(hex::encode).collect::<Vec<_>>() });
        let (scope, mut tree) = (t.state.notes.as_ref().unwrap().scope(), SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap());
        t.state.leaves.iter().for_each(|l| drop(tree.insert(*l).unwrap()));
        let back: Vec<MempoolAction> = (0..2).map(|i| {
            let (owned, to) = (who[i].last.unwrap().0, who[i].payee());
            let at = t.state.leaves.iter().position(|l| *l == owned.note.commitment()).unwrap() as u32;
            assert!(crate::flow_claim::was_in_a_sum(&shown, &scope, &owned, at));
            let asset = [NATIVE, pool.shielded.asset][i];
            let (spending, kept) = crate::flow_claim::renewal(&scope, (&owned, at), asset, &tree, &to).unwrap();
            let spend = spending.prove_for(t.member.profile(), [7 + i as u8; 32], pool.shielded.on_l1()).unwrap();
            MempoolAction::ShieldedRenew { spend_wire_hex: hex::encode(spend.to_bytes()), kept: wired(&kept), admission_hex: None }
        }).collect();
        assert!(t.batch(&[], back, &[]).results.iter().all(Result::is_ok));
        assert!(t.state.opened_notes.is_empty());
        let until = t.state.tip.slot + 3;
        let anew = who[1].offer(&t, true, 2 * lot[1], 50, until);
        assert!(first.iter().all(|o| o.1.nullifiers.iter().all(|n| !anew.1.nullifiers.contains(n))));
        let c = t.batch(&[], vec![anew.0, carol.0], &[]);
        assert!(c.results[0].as_ref().is_ok_and(|r| r["pendingSelfSettle"] == json!(true)), "Carol waited, and is met: {:?}", c.results);
    }

    /// Confidential Hint-MLWE `FlowCurveOrder`s sum homomorphically across buyers and sellers,
    /// opening ONLY to [`AggregateExcessDemand`] via `> 2/3` `4 kB` [`FlowBatchShare`]s (`0` individual
    /// orders ever decrypted and `0` plaintext `(sell, amount, least)` on the wire!), while unsealed
    /// resting orders stay unspent in the window and can be cancelled by owner renewal.
    #[test]
    fn compact_commitment_uses_recorded_actions_without_reparsing() {
        use dsig_solana_wire::bridge_vault::{Header, HEADER_BYTES};
        let header = Header::from_bytes(&[0; HEADER_BYTES]);
        let mut idle = Idle::default();
        idle.orders.insert(1, IdleOrder { at: None, charge: 0, checks: 0, named: None, intent: None, opened: false });
        let item = |s: &str| MempoolAction::Name { tx_hex: s.into() }.into();
        for summed in [vec![], vec![1]] {
            let p = PublicPart {
                items: vec![item("01"), item("02"), item("03")], flow_items: summed, tickets_without: Some((2, 13, 4)),
                flow_shares_hex: vec!["04".into()], flow_paid_hex: Some("05".into()), opened_ggm_hex: vec!["06".into()],
                ..Default::default()
            };
            let flow = [7; 50];
            let (public, _) = idle.script(&p, Some(&flow)).unwrap();
            let (receipts, actions) = script_parts(&public);
            assert!(!receipts.is_empty());
            let mut expected = p.clone();
            expected.items.remove(1);
            if !p.flow_items.is_empty() {
                expected.flow_items.clear();
                expected.flow_shares_hex.clear();
                expected.flow_paid_hex = None;
            }
            assert_eq!(actions, expected.to_bytes());
            let (rebuilt, positions) = Idle::read(&public).unwrap();
            let script = Script { public, opened: vec![], drawn: None, checks: vec![], epoch_openings: vec![] };
            let digest = script.follows(&[0; 50], &header, Some(&flow));
            let reads = PUBLIC_READS.get();
            for view in [idle.replay(&p), positions.replay(&rebuilt)] {
                assert_eq!(script.follows_public(&[0; 50], &header, Some(&flow), Some(view)), digest);
            }
            assert_eq!(PUBLIC_READS.get(), reads);
        }
    }

    #[test]
    fn compact_flow_script_keeps_epoch_opening_positions_and_original_seal() {
        let action = MempoolAction::FlowCurveOrder {
            venue_id_hex: String::new(), until: 1, spend_wire_hex: "fa".repeat(1 << 20),
            flow_ciphertext_wire_hex: "01".into(), flow_admit_hex: Some("cd".repeat(1 << 20)),
            payout: ShieldedRecordWire { commitment_hex: String::new(), leaf_index: 0, ciphertext_hex: String::new(), body_hex: String::new(), sealed_hex: None },
            change: None, keeper_cap_hex: None, admission_hex: None,
        };
        let kept = MempoolAction::CreateAccount { vk: [1; 4], commitment: [2; 4], number: 3, signer_pubkey_hex: None };
        let mut part = PublicPart {
            items: vec![action.into(), kept.into()], deposits: vec!["01".into()], step_keys: vec!["02".into()],
            tickets_without: Some((2, 5, 1)), open_tickets: vec![3], opened_ggm_hex: vec!["04".into()], ..Default::default()
        };
        let mut idle = Idle::default();
        idle.orders.insert(0, IdleOrder { at: None, charge: 0, checks: 0, named: None, intent: None, opened: false });
        let (public, inputs) = idle.script(&part, None).unwrap();
        assert_eq!(inputs.unwrap(), part.inputs());
        part.items.remove(0);
        assert_eq!(script_parts(&public).1, part.to_bytes());
        let mut script = Script { public, opened: vec![], drawn: None, checks: vec![], epoch_openings: vec![Some(vec![1, 2])] };
        let b = script.to_bytes();
        assert!(b.len() < 1024);
        assert_eq!(Script::from_bytes(&b).unwrap().to_bytes(), b);
        script.epoch_openings.push(None);
        assert!(Script::from_bytes(&script.to_bytes()).is_none());
    }

    #[test]
    fn private_offers_cross_and_only_the_rest_meets_the_pool() {
        let dir = tempfile::tempdir().unwrap();
        let made = owner_collection_network(dir.path());
        let m = &made.manifest;
        let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
        let (mut sequencer, member) = (env(1), env(2));
        sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
        let state = DeskState::genesis(&member, m).unwrap();
        let mut t = Two::new(sequencer, member, state);
        let pool = t.member.pool.clone().unwrap();
        let venue_id = address_of(&pool.pool);
        t.batch(&[(pool.faucet, 1 << 44), (venue_id, m.genesis_pool.as_ref().unwrap().pool_lamports)], vec![], &[]);
        let mut who: Vec<Trader> = (0..5).map(Trader::new).collect();
        let pays = who.iter_mut().map(|w| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) }).collect();
        assert!(t.batch(&[], pays, &[]).results.iter().all(Result::is_ok));

        // Buyers at 80 and at 70, a buyer at 20 whom no price serves, and sellers at 50 and at 60.
        let gives: [(bool, u64, u64); 5] = [(false, 3 * SOL, 80), (false, 4 * SOL, 70), (false, SOL, 20), (true, 300_000_000, 50), (true, 200_000_000, 60)];
        let until = t.state.tip.slot + 3;
        let mut orders: Vec<(MempoolAction, Spend)> = gives.iter().zip(&mut who).map(|(&(sell, amt, tick), w)| w.offer(&t, sell, amt, tick, until)).collect();
        let caps: Vec<KeeperFillCap> = orders
            .iter()
            .map(|(a, _)| {
                let MempoolAction::FlowCurveOrder { keeper_cap_hex: Some(c), .. } = a else { unreachable!() };
                KeeperFillCap::from_bytes(&hex::decode(c).unwrap()).unwrap()
            })
            .collect();
        let actions: Vec<MempoolAction> = orders.iter_mut().map(|o| o.0.clone()).collect();

        assert_eq!((intent_of(&orders[0].0), spends(&orders[0].0)), (Some(orders[0].1.made[0]), Some(orders[0].1.nullifiers)));
        let held = |t: &Two| {
            let v = t.state.ledger.get(&pool.notes).unwrap().as_vk().unwrap().clone();
            [net(&v.port, NATIVE), net(&v.port, pool.shielded.asset)]
        };
        let (before, leaves, pre_flow) = (held(&t), t.state.leaves.len(), t.state.clone());
        let a = t.batch(&[], actions.clone(), &[]);
        assert!(a.results.iter().all(Result::is_ok), "{:?}", a.results);
        let public = PublicPart::from_bytes(&a.script.public).unwrap();
        // Nothing public has an order, or the salt by which an owner knows its notes.
        let text = serde_json::to_string(&public).unwrap();
        assert!(caps.iter().all(|c| !text.contains(&hex::encode(c.to_bytes())) && !text.contains(&hex::encode(c.to.salt))));
        let paid = FlowPaid::from_bytes(&hex::decode(public.flow_paid_hex.as_ref().unwrap()).unwrap()).unwrap();
        let fc = t.state.cleared.clone().unwrap().flow_curve.expect("the sums of the batch");
        assert_eq!((fc.order_count, fc.clearing_tick), (5, paid.clear.tick));
        assert!(fc.matched_lots > 0);

        // Each order's escrow waits beside the clearing, by which its owner works out what it has, filled or not; and the block has the change of each spend and no more: the third output is the fee. No proof of a payment is in it, and nobody was
        // sent what opens an order: what a wallet sent of it was dropped where it came in.
        assert_eq!(t.state.leaves.len() - leaves, caps.len());
        assert!(paid.notes.is_empty() && paid.runs.is_empty() && t.sequencer.flow_caps.is_empty());
        let waits: Vec<Hash> = orders.iter().map(|o| o.1.made[0]).collect();
        assert_eq!(t.state.notes.as_ref().unwrap().pending().iter().map(|(cm, c)| (*cm, *c)).collect::<BTreeMap<_, _>>(), waits.iter().map(|cm| (*cm, paid.clear)).collect());
        let (money, goods) = (amm::note_asset(NATIVE), amm::note_asset(pool.shielded.asset));
        let mut got = [0i128; 2];
        for ((c, r), cm) in caps.iter().zip(&a.results).zip(&waits) {
            let m = c.mint(&paid.clear, &money, &goods).unwrap();
            assert_eq!(r.as_ref().unwrap()["escrowCm"], json!(hex::encode(cm)));
            got[0] += i128::from(m.money.amount);
            got[1] += i128::from(m.goods.amount);
        }
        assert_eq!(caps[2].mint(&paid.clear, &money, &goods).unwrap().money.amount, SOL, "who was not filled has its money back");
        let share = |i: usize| paid.clear.share(caps[i].spec.side, caps[i].spec.limit_tick);
        assert!(share(2) == 0 && (0..2).any(|i| share(i) != 0) && (3..5).any(|i| share(i) != 0));
        // The account holds what its notes do: what moved is what crossed to the pool, at the batch's price or better.
        let after = held(&t);
        let gave = [i128::from(8 * SOL + fc.fees.clearing_fee), 500_000_000];
        for i in 0..2 {
            assert!(after[i] - before[i] >= got[i] - gave[i], "asset {i}: {after:?} {before:?} {got:?}");
        }
        // And to the unit: what the pool paid beyond the batch's price is the venue's reserve, the pool has its fee of the lamports that crossed, and the
        // clearing's fee is that fee.
        let x = flow_audit(&pool, &pre_flow, &t.state, &paid.clear, &caps);
        assert_eq!((x.crossed, x.ladder, x.gave, x.owed, x.paid), ([304, 0], false, 6_993_216, 1_245_184, 1_568_725));
        assert_eq!((x.pool_fee, x.settler_fee, x.reserve_gain, x.reserve), (20_980, x.clearing_fee, [0, 323_541], [0, 323_541]));
        assert_eq!((fc.fee, x.pool_fee), (20_980 + x.clearing_fee, (x.gave * pool.amm.terms.fee.parts).div_ceil(fission::PARTS)));
        for i in 0..2 {
            assert_eq!(after[i] - before[i], got[i] - gave[i] + i128::from(x.reserve_gain[i]), "asset {i}");
        }
        // The owners settle, in a later batch and in any order: each has its two notes.
        let (there, mut settle) = (t.state.leaves.len(), settlements(&t, &orders, &paid.clear));
        settle.reverse();
        let b = t.batch(&[], settle, &[]);
        assert!(b.results.iter().all(Result::is_ok), "{:?}", b.results);
        assert_eq!((t.state.leaves.len() - there, t.state.notes.as_ref().unwrap().pending().len(), held(&t)), (2 * caps.len(), 0, after));
        for c in &caps {
            let m = c.mint(&paid.clear, &money, &goods).unwrap();
            assert!([m.money, m.goods].iter().all(|n| t.state.leaves.iter().skip(there).any(|cm| *cm == n.commitment())));
        }
        // An owner spends what it was paid, as any note.
        let usd = pool.shielded.asset;
        let m = caps[0].mint(&paid.clear, &money, &goods).unwrap();
        assert_ne!(m.goods.amount, 0);
        let bought = amm::Owned { note: m.goods, ..who[0].last.unwrap().0 };
        let bought = amm::Owned { guard: who[0].guard_of(&bought.note.owner_root), ..bought };
        let back = who[0].renew(&t, &bought);
        assert!(t.batch(&[], vec![back], &[]).results[0].is_ok(), "{usd}");

        // Another clearing of the same orders is no batch: one that the sums do not make, other grains, the escrows in another order or one left out, and none at all.
        let mut another = env(3);
        another.pool.as_mut().unwrap().flow_key = t.member.pool.as_ref().unwrap().flow_key.clone();
        assert!(assemble(&mut another, &pre_flow, &public, &[], false).unwrap().results.iter().all(|r| r.as_ref().is_ok_and(|r| r["pendingSelfSettle"] == json!(true))), "and the clearing as it was is one");
        let silent = PublicPart { flow_paid_hex: None, ..public.clone() };
        let refused = assemble(&mut another, &pre_flow, &silent, &[], false).unwrap();
        assert!(refused.results.iter().all(Result::is_err), "a sum that is opened is cleared");
        // Whoever follows by the script comes to the same state where the orders were refused.
        assert_eq!(again(&mut another, &pre_flow, &refused.script, &refused.header).unwrap().made, refused.after.made);
        let bends: [fn(&mut FlowPaid); 6] = [
            |p| p.clear.tick ^= 1, |p| p.clear.k_buy ^= 1, |p| p.waiting_crossed[0] += 1, |p| p.waiting_escrows.swap(0, 1), |p| drop(p.waiting_escrows.pop()), |p| p.pool_paid = p.pool_paid.map(|n| n - 1),
        ];
        for bend in bends {
            let mut p = paid.clone();
            bend(&mut p);
            let mut other = public.clone();
            other.flow_paid_hex = Some(hex::encode(p.to_bytes()));
            let b = assemble(&mut another, &pre_flow, &other, &[], false).unwrap();
            assert!(b.results.iter().all(Result::is_err), "{:?}", b.results);
        }

        // The sum of one order would be that order, so nobody opens it: it waits, and its owner takes the note back.
        let until_rest = t.state.tip.slot + 6;
        let (resting_order, resting_spend) = who[0].offer(&t, false, SOL / 2, 60, until_rest);
        let a_rest = t.batch(&[], vec![resting_order.clone()], &[]);
        assert_eq!(a_rest.results[0].as_ref().unwrap()["waits"], json!(true));
        let (part, idle) = Idle::read(&a_rest.script.public).unwrap();
        assert_eq!((part.items.len(), idle.orders.len()), (1, 1));
        assert!(a_rest.script.public.len() * 5 < a_rest.signed_inputs().unwrap().len());
        assert!(!a_rest.script.public.windows(16).any(|s| s == b"flow_curve_order"));
        eprintln!("resting order: {} input bytes, {} permanent script bytes", a_rest.signed_inputs().unwrap().len(), a_rest.script.to_bytes().len());
        assert_eq!(t.state.window, [Resting { intent: resting_spend.made[0], until: until_rest }]);

        let note = *who[0]
            .notes(&t, NATIVE)
            .iter()
            .find(|o| t.state.notes.as_ref().unwrap().nullifier(o) == Some(resting_spend.nullifiers[0]))
            .unwrap();
        let back = who[0].renew(&t, &note);
        let a_cancel = t.batch(&[], vec![resting_order.clone(), back, resting_order], &[]);
        assert_eq!(a_cancel.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [false, true, false]);
        assert!(a_cancel.results[0].as_ref().unwrap_err().contains("took the note back"));
        assert!(t.state.window.is_empty());
    }

    /// Tampered `FlowCurveOrder` payout records or `KeeperFillCap`s are rejected at ingress
    /// (`Draft::offer` / `flow_order`) without poisoning `env.flow_caps` or stalling honest orders
    /// clearing in the same batch.
    #[test]
    fn tampered_flow_payout_or_cap_is_rejected_at_ingress_without_harming_honest_orders() {
        let dir = tempfile::tempdir().unwrap();
        let made = owner_collection_network(dir.path());
        let m = &made.manifest;
        let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
        let (mut sequencer, member) = (env(1), env(2));
        sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
        let state = DeskState::genesis(&member, m).unwrap();
        let mut t = Two::new(sequencer, member, state);
        let pool = t.member.pool.clone().unwrap();
        let venue_id = address_of(&pool.pool);
        t.batch(&[(pool.faucet, 1 << 44), (venue_id, m.genesis_pool.as_ref().unwrap().pool_lamports)], vec![], &[]);
        let mut who: Vec<Trader> = (0..4).map(Trader::new).collect();
        let pays = who.iter_mut().map(|w| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) }).collect();
        assert!(t.batch(&[], pays, &[]).results.iter().all(Result::is_ok));

        let until = t.state.tip.slot + 3;
        let (honest_buy, _) = who[0].offer(&t, false, 3 * SOL, 80, until);
        let (honest_sell, _) = who[1].offer(&t, true, 300_000_000, 50, until);
        let (template, template_spend) = who[2].offer(&t, false, 2 * SOL, 75, until);

        // 1. Payout commitment mismatch against `spend.made[0]`.
        let mut bad_payout_cm = template.clone();
        if let MempoolAction::FlowCurveOrder { payout, .. } = &mut bad_payout_cm {
            let mut cm = template_spend.made[0];
            cm[0] ^= 1;
            payout.commitment_hex = hex::encode(cm);
        }
        // 2. Pre-filled `payout.sealed_hex` at ingress.
        let mut bad_payout_sealed = template.clone();
        if let MempoolAction::FlowCurveOrder { payout, .. } = &mut bad_payout_sealed {
            payout.sealed_hex = Some("00".repeat(16));
        }
        // 3. Truncated / malformed `keeper_cap_hex`.
        let mut bad_cap_bytes = template.clone();
        if let MempoolAction::FlowCurveOrder { keeper_cap_hex, .. } = &mut bad_cap_bytes {
            *keeper_cap_hex = Some("deadbeef".into());
        }
        // 4. Validly encoded `KeeperFillCap` mutated to open a different escrow commitment.
        let mut bad_cap_escrow = template.clone();
        if let MempoolAction::FlowCurveOrder { keeper_cap_hex, .. } = &mut bad_cap_escrow {
            let mut cap = KeeperFillCap::from_bytes(&hex::decode(keeper_cap_hex.as_ref().unwrap()).unwrap()).unwrap();
            cap.salt[0] ^= 0xff;
            *keeper_cap_hex = Some(hex::encode(cap.to_bytes()));
        }
        // 5. Valid `KeeperFillCap` paired with a corrupted `flow_ciphertext_wire_hex` — must fail
        //    atomically without leaving the rejected capability behind in `env.flow_caps`.
        let mut bad_ct_with_good_cap = template.clone();
        if let MempoolAction::FlowCurveOrder { flow_ciphertext_wire_hex, .. } = &mut bad_ct_with_good_cap {
            let mut bytes = hex::decode(&*flow_ciphertext_wire_hex).unwrap();
            bytes[0] ^= 0xff;
            *flow_ciphertext_wire_hex = hex::encode(bytes);
        }

        // A valid keeper capability cannot stand in for a proof. Nor can
        // the proof of another funded order, including at a voting seat.
        let mut missing = template.clone();
        let mut wrong = template.clone();
        if let MempoolAction::FlowCurveOrder { flow_admit_hex, .. } = &mut missing {
            *flow_admit_hex = None;
        }
        if let (MempoolAction::FlowCurveOrder { flow_admit_hex, .. }, MempoolAction::FlowCurveOrder { flow_admit_hex: other, .. }) = (&mut wrong, &honest_buy) {
            *flow_admit_hex = other.clone();
        }
        for bad in [&missing, &wrong] {
            let batch = PublicPart {
                items: vec![bad.clone().into(), honest_sell.clone().into()],
                flow_items: vec![0, 1],
                ..Default::default()
            };
            assert!(crate::inputs::sum_of(&t.member, &batch).is_err());
        }
        let mut draft = Draft::new(&mut t.sequencer, &t.state, &[]).unwrap();
        for bad in [&missing, &wrong, &bad_payout_cm, &bad_payout_sealed, &bad_ct_with_good_cap] {
            assert!(draft.offer(&mut t.sequencer, bad.clone().into()).is_err(), "tampered order must fail at ingress");
            assert!(!t.sequencer.flow_caps.contains_key(&template_spend.made[0]), "rejected order must not pollute flow_caps");
        }
        assert!(draft.swaps.is_empty());

        // What opens an order is dropped and not read, whatever it is: no order here is paid by whoever has it.
        for sent in [&template, &bad_cap_bytes, &bad_cap_escrow] {
            let mut stripped = sent.clone();
            t.sequencer.keep_cap(&mut stripped, t.state.tip.slot + 1).unwrap();
            assert!(matches!(stripped, MempoolAction::FlowCurveOrder { keeper_cap_hex: None, .. }) && t.sequencer.flow_caps.is_empty());
        }

        // Now run a real batch mixing honest orders with tampered ones: tampered items are rejected
        // by both sequencer and member while the two honest orders clear cleanly via `Op::Flow`.
        let mixed = vec![bad_payout_cm, bad_payout_sealed, bad_ct_with_good_cap, honest_buy, honest_sell];
        let a = t.batch(&[], mixed, &[]);
        assert_eq!(a.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [false, false, false, true, true], "{:?}", a.results);
        let fc = t.state.cleared.clone().unwrap().flow_curve.expect("honest orders clear cleanly");
        assert_eq!(fc.order_count, 2);
        assert!(fc.matched_lots > 0);
    }

    /// Orders of the flow curve on an account with a vault behind it, as every network has. Each comes with its admission proof (`flow_admit_hex`) and is refused without it, at the draft and in the sum. The
    /// batch clears them by the sum that the seats opened and records each escrow beside the clearing; the state that has them reads back and is followed; and each owner settles once.
    #[test]
    fn keeperless_flow_orders_require_admission_proof_and_self_settle_end_to_end() {
        use panzk_zkvm::solana_squared::flow_admit::prove_flow_admission;
        use panzk_zkvm::solana_squared::flow_curve::{FlowOrderSpec, FlowSide, encrypt_flow_limit_order};
        use panzk_zkvm::solana_squared::flow_keeper::FlowPayee;
        use panzk_zkvm::solana_squared::flow_settle::prove_self_settle;

        let dir = tempfile::tempdir().unwrap();
        let made = owner_collection_network(dir.path());
        let m = &made.manifest;
        let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
        let (mut sequencer, member) = (env(1), env(2));
        sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
        let state = DeskState::genesis(&member, m).unwrap();
        let mut t = Two::new(sequencer, member, state);
        let pool = t.member.pool.clone().unwrap();
        // A pool with a vault behind it, as every one that keygen makes.
        assert!(pool.shielded.out.is_some() && !t.member.keeps_caps());
        let venue_id = address_of(&pool.pool);
        t.batch(&[(pool.faucet, 1 << 44), (venue_id, m.genesis_pool.as_ref().unwrap().pool_lamports)], vec![], &[]);
        let mut who: Vec<Trader> = (0..3).map(Trader::new).collect();
        let pays = who.iter_mut().map(|w| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) }).collect();
        assert!(t.batch(&[], pays, &[]).results.iter().all(Result::is_ok));

        let usd = pool.shielded.asset;
        let (money_asset, goods_asset) = (amm::note_asset(NATIVE), amm::note_asset(usd));
        let key = pool.flow_key.as_ref().unwrap();
        let ladder = pool.ladder;
        let admit_st = AdmitStatement { venue: venue_id, money: money_asset, goods: goods_asset, ladder, most: FLOW_ADMIT_MAX_LOTS };
        let until = t.state.tip.slot + 4;

        let make_keeperless = |w: &mut Trader, sell: bool, amount: u64, limit_tick: u8| -> (MempoolAction, KeeperFillCap, ShieldedRecordWire) {
            let gives = if sell { usd } else { NATIVE };
            let owned = *w.notes(&t, gives).iter().find(|o| o.note.amount >= amount).expect("note");
            let (to, back, n) = (w.payee(), w.payee(), w.nonce);
            let side = if sell { FlowSide::Sell } else { FlowSide::Buy };
            let collateral_per_lot = ladder.collateral(side, limit_tick).unwrap();
            let spec = FlowOrderSpec { side, lot_qty: amount / collateral_per_lot, limit_tick };
            let (paid, mut payout_rec) = amm::pay_to(&to, gives, amount, &[n; 32]).unwrap();
            let payee = FlowPayee { money_owner: paid.owner_root, goods_owner: paid.owner_root, salt: paid.salt };
            let cap = KeeperFillCap { venue_id, spec, collateral_per_lot, amount, owner: paid.owner_root, salt: [n ^ 0x33; 24], to: payee };
            let escrow = cap.escrow(&money_asset, &goods_asset);
            payout_rec.cm = escrow.commitment();
            let third = cap.third_output(&escrow, t.member.pool.as_ref().unwrap().shielded.on_l1()).unwrap();
            let (change, kept) = amm::pay_to(&back, gives, owned.note.amount - amount - third.amount, &[n ^ 0x80; 32]).unwrap();
            let (ct, wit) = encrypt_flow_limit_order(key, venue_id, spec, collateral_per_lot, escrow, payee, &[n ^ 0x55; 32]).unwrap();
            let admit = prove_flow_admission(&admit_st, &cap, key, &ct, &wit.r_o[..], t.member.profile(), [n ^ 0x66; 32]).unwrap();
            let notes = t.state.notes.as_ref().unwrap();
            let spend = notes.escrow(&owned, [escrow, change, third], until, flow_ciphertext_digest(&ct.to_bytes()), t.member.profile(), [n; 32]).unwrap().spend;
            let action = MempoolAction::FlowCurveOrder {
                venue_id_hex: hex::encode(venue_id),
                until,
                spend_wire_hex: hex::encode(spend.to_bytes()),
                flow_ciphertext_wire_hex: hex::encode(ct.to_bytes()),
                flow_admit_hex: Some(hex::encode(admit.to_bytes())),
                payout: wired(&payout_rec),
                change: Some(wired(&kept)),
                keeper_cap_hex: None,
                admission_hex: None,
            };
            (action, cap, wired(&payout_rec))
        };

        let (buy_kl, buy_cap, buy_rec) = make_keeperless(&mut who[0], false, 3 * SOL, 80);
        let (sell_kl, sell_cap, sell_rec) = make_keeperless(&mut who[1], true, 300_000_000, 50);
        let (buy_keeper, keeper_spend) = who[2].offer(&t, false, 2 * SOL, 75, until);

        // 1. Missing flow_admit_hex MUST be refused on BOTH keeperless and keeper-backed orders, at ingress AND in `inputs::sum_of`.
        let mut bare_no_admit = buy_kl.clone();
        if let MempoolAction::FlowCurveOrder { flow_admit_hex, .. } = &mut bare_no_admit {
            *flow_admit_hex = None;
        }
        let mut keeper_no_admit = buy_keeper.clone();
        if let MempoolAction::FlowCurveOrder { flow_admit_hex, .. } = &mut keeper_no_admit {
            *flow_admit_hex = None;
        }
        let unproved_public = PublicPart {
            slot: 1,
            items: vec![keeper_no_admit.clone().into(), sell_kl.clone().into()],
            flow_items: vec![0, 1],
            ..PublicPart::default()
        };
        assert!(crate::inputs::sum_of(&t.member, &unproved_public).is_err(), "inputs::sum_of must reject missing flow_admit_hex");

        // 2. Poisoned ciphertext with original flow_admit_hex MUST be refused at ingress.
        let mut poisoned = buy_kl.clone();
        if let MempoolAction::FlowCurveOrder { flow_ciphertext_wire_hex, .. } = &mut poisoned {
            let mut raw = hex::decode(&*flow_ciphertext_wire_hex).unwrap();
            let last = raw.len() - 1;
            raw[last] ^= 1;
            *flow_ciphertext_wire_hex = hex::encode(raw);
        }
        let mut draft = Draft::new(&mut t.sequencer, &t.state, &[]).unwrap();
        assert!(draft.offer(&mut t.sequencer, bare_no_admit.into()).is_err());
        assert!(draft.offer(&mut t.sequencer, keeper_no_admit.into()).is_err());
        assert!(draft.offer(&mut t.sequencer, poisoned.into()).is_err());
        assert!(draft.swaps.is_empty());

        // 3. The batch clears all three: each waits for its owner, and the one whose wallet sent what opens it as well.
        let pre_hybrid = t.state.clone();
        let buy_keeper_order = buy_keeper.clone();
        let cleared = t.batch(&[], vec![buy_kl, sell_kl, buy_keeper], &[]);
        assert!(cleared.results.iter().all(Result::is_ok), "{:?}", cleared.results);
        assert_eq!(cleared.results[0].as_ref().unwrap()["pendingSelfSettle"], json!(true));
        assert_eq!(cleared.results[1].as_ref().unwrap()["pendingSelfSettle"], json!(true));
        assert_eq!(cleared.results[2].as_ref().unwrap()["pendingSelfSettle"], json!(true));

        // Step-proof verification WITHOUT authenticated `World::flow` MUST reject deferred `Op::Flow` legs!
        assert!(stripped(&t.member.world, &t.member.of, cleared.batch.claims(), &cleared.proofs).is_err());

        let buy_escrow = buy_cap.escrow(&money_asset, &goods_asset).commitment();
        let sell_escrow = sell_cap.escrow(&money_asset, &goods_asset).commitment();
        let keeper_escrow = keeper_spend.made[0];
        let notes_after_clear = t.state.notes.as_ref().unwrap();
        assert_eq!(notes_after_clear.pending().len(), 3);
        let clear = *notes_after_clear.pending().get(&buy_escrow).expect("buy escrow pending");
        assert_eq!(notes_after_clear.pending().get(&sell_escrow), Some(&clear));
        assert_eq!(notes_after_clear.pending().get(&keeper_escrow), Some(&clear));

        // Every unit, with no order settled yet: what their owners will be paid by the rule is in the account beside the reserve. Eighty grains were bought of the pool, which has its fee.
        let MempoolAction::FlowCurveOrder { keeper_cap_hex: Some(kept), .. } = &buy_keeper_order else { unreachable!() };
        let all_caps = [buy_cap.clone(), sell_cap.clone(), KeeperFillCap::from_bytes(&hex::decode(kept).unwrap()).unwrap()];
        let x = flow_audit(&pool, &pre_hybrid, &t.state, &clear, &all_caps);
        assert_eq!((x.crossed, x.ladder, x.gave, x.owed, x.paid, x.pool_fee), ([80, 0], false, 1_840_320, 327_680, 412_827, 5_521));
        // The buyers of 870 lots paid for them, the one whose order is not settled yet as well.
        assert_eq!((x.reserve, x.clearing_fee, t.state.cleared.as_ref().unwrap().fee), ([0, 85_147], 870 * 5_000, 870 * 5_000 + 5_521));

        // Verify `flow_pending_base` authenticates `View::shown()[..50]`.
        let leaves: Vec<_> = notes_after_clear.pending().iter().map(|(cm, c)| panzk_zkvm::solana_squared::shielded_note::pending_leaf(cm, &c.to_bytes())).collect();
        let expected_growing = panzk_zkvm::solana_squared::shielded_note::pending_growing(&notes_after_clear.flow_pending_base(), &leaves);
        assert_eq!(&notes_after_clear.shown()[..50], &expected_growing[..]);

        // 4. DeskState::to_bytes / from_bytes preserves `pending` and `View::commitment()` across restart,
        //    and an independent follower replays the hybrid PublicPart identically.
        let roundtrip = DeskState::from_bytes(&t.member, &t.state.to_bytes()).unwrap();
        assert_eq!(roundtrip.notes.as_ref().unwrap().commitment(), notes_after_clear.commitment());
        assert_eq!(roundtrip.notes.as_ref().unwrap().pending(), notes_after_clear.pending());
        let public = PublicPart::from_bytes(&cleared.script.public).unwrap();
        let mut follower = env(3);
        follower.pool.as_mut().unwrap().flow_key = t.member.pool.as_ref().unwrap().flow_key.clone();
        let replayed = assemble(&mut follower, &pre_hybrid, &public, &[], false).unwrap();
        assert_eq!(replayed.after.notes.as_ref().unwrap().commitment(), notes_after_clear.commitment());

        // 5. Each keeperless owner self-settles via `MempoolAction::FlowSelfSettle`.
        let scope = notes_after_clear.scope();
        let self_terms = SelfTerms { venue: venue_id, money: money_asset, goods: goods_asset, clear };
        let make_settle = |cap: &KeeperFillCap, base_rec: &ShieldedRecordWire, seed: [u8; 32]| {
            let (settled, amounts, proof) = prove_self_settle(&self_terms, cap, &flow_self_settle_binding(&scope), t.member.profile(), seed).unwrap();
            let money_record = ShieldedRecordWire { commitment_hex: hex::encode(settled[1]), sealed_hex: Some(hex::encode(amounts[0])), ..base_rec.clone() };
            let goods_record = ShieldedRecordWire { commitment_hex: hex::encode(settled[2]), sealed_hex: Some(hex::encode(amounts[1])), ..base_rec.clone() };
            MempoolAction::FlowSelfSettle {
                escrow_cm_hex: hex::encode(settled[0]),
                money_record,
                goods_record,
                proof_hex: hex::encode(proof.to_bytes()),
            }
        };
        let settle_buy = make_settle(&buy_cap, &buy_rec, [0x91; 32]);
        let settle_sell = make_settle(&sell_cap, &sell_rec, [0x92; 32]);

        let s_batch = t.batch(&[], vec![settle_buy.clone(), settle_sell], &[]);
        assert!(s_batch.results.iter().all(Result::is_ok), "{:?}", s_batch.results);
        assert_eq!(t.state.notes.as_ref().unwrap().pending().keys().collect::<Vec<_>>(), [&keeper_escrow]);

        // 6. Double-claim of an already self-settled escrow MUST be refused.
        let replay = t.batch(&[], vec![settle_buy], &[]);
        assert!(replay.results[0].is_err(), "double self-settle must fail");

        // The third settles much later, and nothing waits any more.
        t.batch(&[], vec![], &[]);
        let last = settlements(&t, &[(buy_keeper_order, keeper_spend)], &clear);
        assert!(t.batch(&[], last, &[]).results[0].is_ok());
        assert!(t.state.notes.as_ref().unwrap().pending().is_empty());
        assert_eq!(&t.state.notes.as_ref().unwrap().shown()[..50], &t.state.notes.as_ref().unwrap().flow_pending_base()[..]);

        // 7. An escrow that does not wait is settled by nobody.
        let fake_keeper_settle = MempoolAction::FlowSelfSettle {
            escrow_cm_hex: hex::encode(keeper_escrow),
            money_record: ShieldedRecordWire { sealed_hex: Some("00".repeat(24)), ..buy_rec.clone() },
            goods_record: ShieldedRecordWire { sealed_hex: Some("00".repeat(24)), ..buy_rec },
            proof_hex: "00".into(),
        };
        let bad_keeper_claim = t.batch(&[], vec![fake_keeper_settle], &[]);
        assert!(bad_keeper_claim.results[0].is_err(), "an escrow that does not wait");
    }

    /// Orders of which none meets another clear as well: each waits with a clearing that gives it nothing and all of its escrow back, no more and no less, and the pool is not asked. And an escrow that waits is not made
    /// again: a second order with it is refused where it comes in, and not in the batch that is locked with it.
    #[test]
    fn orders_that_meet_nobody_have_all_of_it_back_and_an_escrow_waits_once() {
        let dir = tempfile::tempdir().unwrap();
        let made = owner_collection_network(dir.path());
        let m = &made.manifest;
        let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
        let (mut sequencer, member) = (env(1), env(2));
        sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
        let state = DeskState::genesis(&member, m).unwrap();
        let mut t = Two::new(sequencer, member, state);
        let pool = t.member.pool.clone().unwrap();
        t.batch(&[(pool.faucet, 1 << 44), (address_of(&pool.pool), m.genesis_pool.as_ref().unwrap().pool_lamports)], vec![], &[]);
        let mut who: Vec<Trader> = (0..4).map(Trader::new).collect();
        let pays = who.iter_mut().map(|w| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) }).collect();
        assert!(t.batch(&[], pays, &[]).results.iter().all(Result::is_ok));
        // Buyers alone, buyers under the sellers, and sellers alone.
        for (sides, ticks) in [([false, false], [80, 20]), ([false, true], [20, 80]), ([true, true], [10, 90])] {
            let until = t.state.tip.slot + 3;
            let amount = |sell: bool| if sell { 300_000_000 } else { 2 * SOL };
            let orders = [0, 1].map(|i| who[i].offer(&t, sides[i], amount(sides[i]), ticks[i], until));
            let (before, caps) = (t.state.clone(), caps_of(&orders));
            let a = t.batch(&[], orders.iter().map(|o| o.0.clone()).collect(), &[]);
            assert!(a.results.iter().all(|r| r.as_ref().is_ok_and(|r| r["pendingSelfSettle"] == json!(true))), "{sides:?} {:?}", a.results);
            let clear = *t.state.notes.as_ref().unwrap().pending().get(&orders[0].1.made[0]).unwrap();
            assert_eq!((clear.k_buy, clear.k_sell), (0, 0));
            let x = flow_audit(&pool, &before, &t.state, &clear, &caps);
            assert_eq!((x.crossed, x.gave, x.paid, x.pool_fee), ([0, 0], 0, 0, 0));
            let back = |c: &KeeperFillCap| { let m = c.mint(&clear, &amm::note_asset(NATIVE), &amm::note_asset(pool.shielded.asset)).unwrap(); (m.money.amount, m.goods.amount) };
            for (c, sell) in caps.iter().zip(sides) {
                assert_eq!(back(c), if sell { (0, c.amount) } else { (c.amount, 0) });
            }
            // The same escrow again, by another note of its owner: it waits already.
            let mut draft = Draft::new(&mut t.sequencer, &t.state, &[]).unwrap();
            assert!(draft.offer(&mut t.sequencer, orders[0].0.clone().into()).is_err());
            assert!(draft.swaps.is_empty());
            drop(draft);
            let settle = settlements(&t, &orders, &clear);
            assert!(t.batch(&[], settle, &[]).results.iter().all(Result::is_ok));
            assert!(t.state.notes.as_ref().unwrap().pending().is_empty());
        }
    }

    #[test]
    fn turn_sys_runs_finalized_epoch_envelopes_without_ticket_or_replay_key() {
        use panzk_zkvm::solana_squared::slot_encrypt::{seal_l1_epoch_envelope, partial_decrypt_l1_inbox_entry};
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, tickets: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
        let member = Env::new(&made.manifest, None, &dir.path().join("1")).unwrap();
        let sequencer = Env::new(&made.manifest, None, &dir.path().join("2")).unwrap();
        let genesis = DeskState::genesis(&member, &made.manifest).unwrap();
        let mut t = Two::new(sequencer, member, genesis);
        let pool = t.member.pool.clone().unwrap();
        let signer = SigningKey::from_bytes(&[0x31; 32]);
        let owner = signer.verifying_key().to_bytes();
        let vk = vk_of(&VkDesc::Signer(owner));
        let key = home_of(&vk, None, &PLAIN, 0);
        let create = MempoolAction::CreateAccount { vk, commitment: PLAIN, number: 0, signer_pubkey_hex: Some(hex::encode(owner)) };
        t.batch(&[(address_of(&pool.pool), made.manifest.genesis_pool.as_ref().unwrap().pool_lamports), (address_of(&key), 20 * SOL)], vec![create], &[]);
        let Two { mut member, state, .. } = t;
        let until = state.ledger.slot + 1;
        let order = Order { pool: wide(&pool.pool), asset: pool.shielded.asset, ask: Ask { sell: false, amount: 2 * SOL, least: 1 }, fee: 500, until };
        let message = serde_json::to_vec(&MempoolAction::FissionOrder {
            owner_key: key, signer_pubkey_hex: hex::encode(owner), sell: false, amount: 2 * SOL, least: 1, fee: 500, until,
            signature_hex: hex::encode(signer.sign(&order.signed_digest(&member.inst, &key, 0)).to_bytes()),
        }).unwrap();
        let first = state.ledger.inbox;
        let (pk, mut seats) = L1EpochPublicKey::deal(1, 2, &[1, 1, 1], &[9; 32]).unwrap();
        let vault = member.instance;
        let env = seal_l1_epoch_envelope(&pk, &vault, &message, &[77; 32]).unwrap();
        let entry = |brings: Vec<u8>| {
            let hash = HostKeccak256.keccak256_slices(&[b"SSQPLD01", &brings]);
            let of = Deposit { asset: NATIVE, amount: 0, to: solana_key(&[8; 32]), kind: KIND_SEAL, back: [8; 32], what: dsig_solana_wire::claim_run::dg(&hash) };
            Entry { of, brings }
        };
        let good = entry(env.to_bytes());
        let bad = entry(vec![2; 16]);
        let public = PublicPart { slot: state.tip.slot + 1, inbox: first, prices: [1, 1, 1000],
            deposits: vec![hex::encode(bad.to_bytes()), hex::encode(good.to_bytes())], ..PublicPart::default() };
        assert!(public.envelopes().unwrap().is_empty());
        let seq = first + 1;
        assert!(assemble(&mut member, &state, &public, &[], false).is_err());
        let shares: Vec<_> = seats.iter_mut().map(|s| {
            s.record_finalized(&vault, seq, &env.envelope_hash()).unwrap();
            partial_decrypt_l1_inbox_entry(s, &vault, seq, &env).unwrap()
        }).collect();
        assert_eq!(member.open_finalized_epoch_entry(first, &good, &pk.key_hash(), &pk, &shares), Err(L1EnvelopeError::InvalidShare));
        assert_eq!(member.open_finalized_epoch_entry(seq, &good, &pk.key_hash(), &pk, &shares[..1]), Err(L1EnvelopeError::InsufficientWeight));
        member.open_finalized_epoch_entry(seq, &good, &pk.key_hash(), &pk, &shares).unwrap();
        let a = assemble(&mut member, &state, &public, &[], false).unwrap();
        assert_eq!(a.after.ledger.inbox, first + 2);
        assert_eq!(a.script.epoch_openings, [None, Some(message)]);
        assert!(a.after.pool.unwrap().lamports > state.pool.unwrap().lamports);
        a.tape.run().unwrap();
        member.forget_settled_openings(first + 2);
        for seat in &mut seats { seat.erase_for_settled_epoch(); }
        let mut script = Script::from_bytes(&a.script.to_bytes()).unwrap();
        assert_eq!(again(&mut member, &state, &script, &a.header).unwrap().made, a.after.made);
        let mut changed = script.clone();
        changed.epoch_openings[1] = None;
        assert_ne!(changed.follows(&state.made, &a.header, None), a.after.made);
        assert!(again(&mut member, &state, &changed, &a.header).is_err());
        script.epoch_openings.pop();
        assert!(again(&mut member, &state, &script, &a.header).is_err());
    }

    #[test]
    fn binary_blind_payload_pays_for_trace_and_only_void_pays_for_keys() {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
        let m = &made.manifest;
        let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
        let (sequencer, member) = (env(1), env(2));
        let state = DeskState::genesis(&member, m).unwrap();
        let mut t = Two::new(sequencer, member, state);
        let pool = t.member.pool.clone().unwrap();
        let alice = SigningKey::from_bytes(&[0x31; 32]);
        let alice_pk = alice.verifying_key().to_bytes();
        let (vk, plain) = (vk_of(&VkDesc::Signer(alice_pk)), PLAIN);
        let alice_key = home_of(&vk, None, &plain, 0);
        let create = MempoolAction::CreateAccount {
            vk,
            commitment: plain,
            number: 0,
            signer_pubkey_hex: Some(hex::encode(alice_pk)),
        };
        t.batch(
            &[(address_of(&pool.pool), m.genesis_pool.as_ref().unwrap().pool_lamports), (address_of(&alice_key), 20 * SOL)],
            vec![create],
            &[],
        );

        // The blind fee takes nonce zero, then the order uses nonce one.
        let slot = t.state.ledger.slot + 1;
        t.member.key_set = 101;
        t.sequencer.key_set = 101;
        let raw = SealedPayload::SovereignAgentTurn {
            agent_key: [9; 32], episode_nonce: 0, reply_encrypt_pk: [2; 32], message_bytes: vec![3; 24],
        }.to_bytes();
        let bits = transfer_bits(1, 0);
        let mut draft = Draft::new(&mut t.sequencer, &t.state, &[]).unwrap();
        let payload = Payload { message: raw, signatures: vec![] };
        assert!(draft.run_blind(&mut t.sequencer, bits - 1, &payload).unwrap_err().contains("trace bits"));
        let prices = Prices { byte: 1, bit: 1, margin: 1_000 };
        let [normal, most] = slot_fees(&prices, 101, 320, bits, 5).unwrap();
        assert!(normal > blind_fee(&prices, 320, 0, 5).unwrap());
        assert_eq!(most, normal + 101);
        let inst = t.member.inst;
        let make = |nonce: u64, void: bool| {
            let ciphertext = vec![nonce as u8; 320];
            let pair = |n| {
                let m = blind_fee_message(&inst, alice_key, &alice_pk, &plain, nonce, slot + nonce, &ciphertext, n);
                let sig = alice.sign(&m).to_bytes();
                (m, sig)
            };
            let (fee, fee_signature) = pair(normal);
            let other = pair(most);
            Unsealed {
                order: SealedOrder { ticket: 1 << 31, payer: alice_pk, ciphertext, bits, tip: 5,
                    fee_signature, fee, void: Some(other), signature: [0; 64] },
                holds: (!void).then(|| payload.clone()), void,
            }
        };
        // An opened letter to an absent agent still pays the normal fee only.
        let opened = t.batch(&[], vec![], &[make(0, false)]);
        assert_eq!(opened.meter.usage, Usage { bytes: 576, bits });
        assert_eq!(opened.meter.void_cost, 0);
        assert_eq!(net(&t.state.ledger.get(&alice_key).unwrap().as_vk().unwrap().port, NATIVE), i128::from(20 * SOL - normal));
        let spoiled = t.batch(&[], vec![], &[make(1, true)]);
        assert_eq!(spoiled.meter.void_cost, 101);
        assert_eq!(spoiled.after.ledger.fees - spoiled.meter.opening_fees, most);
        assert_eq!(net(&t.state.ledger.get(&alice_key).unwrap().as_vk().unwrap().port, NATIVE), i128::from(20 * SOL - normal - most));
        let mut second = make(2, true);
        second.order.ticket += 1;
        second.order.payer = [42; 32];
        let mut meter = FeeMeter::default();
        meter.blind(&prices, 101, &[second, make(1, true)], &[true; 2]).unwrap();
        assert_eq!((meter.void_cost, meter.refunds[&alice_pk], meter.refunds[&[42; 32]]), (101, 50, 51));
    }

    #[test]
    fn turn_sys_runs_a_blind_order_after_its_fee_and_before_clearing() {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
        let m = &made.manifest;
        let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
        let (sequencer, member) = (env(1), env(2));
        let state = DeskState::genesis(&member, m).unwrap();
        let mut t = Two::new(sequencer, member, state);
        let pool = t.member.pool.clone().unwrap();
        let usd = pool.shielded.asset;

        let alice = SigningKey::from_bytes(&[0x31; 32]);
        let alice_pk = alice.verifying_key().to_bytes();
        let (vk, plain) = (vk_of(&VkDesc::Signer(alice_pk)), PLAIN);
        let alice_key = home_of(&vk, None, &plain, 0);
        let create = MempoolAction::CreateAccount {
            vk,
            commitment: plain,
            number: 0,
            signer_pubkey_hex: Some(hex::encode(alice_pk)),
        };
        t.batch(
            &[(address_of(&pool.pool), m.genesis_pool.as_ref().unwrap().pool_lamports), (address_of(&alice_key), 20 * SOL)],
            vec![create],
            &[],
        );

        // The blind fee takes nonce zero, then the order uses nonce one.
        let slot = t.state.ledger.slot + 1;
        let order = Order {
            pool: wide(&pool.pool),
            asset: usd,
            ask: Ask { sell: false, amount: 2 * SOL, least: 1 },
            fee: 500,
            until: slot,
        };
        let sig = alice.sign(&order.signed_digest(&t.member.inst, &alice_key, 1)).to_bytes();
        let sealed_trade = MempoolAction::FissionOrder {
            owner_key: alice_key,
            signer_pubkey_hex: hex::encode(alice_pk),
            sell: false,
            amount: 2 * SOL,
            least: 1,
            fee: 500,
            until: slot,
            signature_hex: hex::encode(sig),
        };
        let payload_bytes = blind_payload(&sealed_trade);
        let ciphertext = vec![0xAB; 320];
        let bits = trace_bits(4, 0);
        let lamports = blind_fee(&Prices { byte: 1, bit: 1, margin: 1_000 }, ciphertext.len(), bits, 5).unwrap();
        let fee_msg = blind_fee_message(&t.member.inst, alice_key, &alice_pk, &plain, 0, slot, &ciphertext, lamports);
        let unsealed = Unsealed {
            order: SealedOrder {
                ticket: 0,
                payer: alice_pk,
                ciphertext,
                bits,
                tip: 5,
                fee_signature: alice.sign(&fee_msg).to_bytes(),
                fee: fee_msg,
                void: None,
                signature: [0; 64],
            },
            holds: Payload::from_bytes(&payload_bytes),
            void: false,
        };
        let pool_before = t.state.pool.unwrap();
        let assembled = t.batch(&[], vec![], &[unsealed]);
        assert_eq!(assembled.ran, [true], "the blind order must enter pool clearing");
        assert!(t.state.pool.unwrap().lamports > pool_before.lamports);
        let frame = assembled.legacy_root_public_frame(&[0x77; 32]).unwrap();
        assert_ne!(frame.inputs_chain, [0; 4]);
        // It has the roots that the seats seal, whatever is opened later.
        let public = PublicPart::from_bytes(&assembled.script.public).unwrap();
        let opened = PublicPart { flow_shares_hex: vec!["00".into()], opened_ggm_hex: vec!["01".into()], ..public.clone() };
        assert_eq!(opened.inputs(), public.to_bytes());
        let seal = batch_seal(&t.member.instance, assembled.header.seq, &opened.inputs()).unwrap();
        let mut chain = UnifiedInputsChain::from_cursor(assembled.place.inbox_chain, assembled.inbox);
        chain.append_anchor(&seal.inputs_root, &seal.zoda_da_root);
        assert_eq!(chain.words(), frame.inputs_chain);
    }

    /// A child's order is bought with a proof of the pool's that each node makes itself, a new one at every try. What waits is the child's proofs and never that one, or the order would wait for ever; and
    /// nothing is in the draft before they are checked.
    #[test]
    fn a_childs_order_waits_for_the_childs_proofs_alone() {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
        let m = &made.manifest;
        let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
        let (sequencer, member) = (env(1), env(2));
        let state = DeskState::genesis(&member, m).unwrap();
        let mut t = Two::new(sequencer, member, state);
        let pool = t.member.pool.clone().unwrap();
        let code = t.member.child_of(&[0; 4]).code(&World::default()).unwrap();
        let (vk, plain) = (vk_of(&VkDesc::PrivateStep(code)), PLAIN);
        let child = home_of(&vk, None, &plain, 0);
        let create = MempoolAction::CreateAccount { vk, commitment: plain, number: 0, signer_pubkey_hex: None };
        t.batch(&[(address_of(&pool.pool), m.genesis_pool.as_ref().unwrap().pool_lamports)], vec![create], &[]);
        t.batch(&[(address_of(&child), SOL)], vec![], &[]);

        let buy = Buy {
            pool: pool.shielded.pool, asset: pool.shielded.asset, lamports: 600_000, least: 1, fee: 5_000, until: t.state.ledger.slot + 5, owner: [9; 32], salt: [3; 24], shielded: pool.notes,
        };
        // Proofs of something else, which nobody knows before they are checked.
        let proof = fission::prove(&pool.amm, &t.state.pool.unwrap(), &[buy.ask()], t.member.profile(), [5; 32]).unwrap().1.proof;
        let of = |n: u64| private_l3::Hidden { root: [n; 4], proof: proof.clone() };
        let runs = private_l3::tier::TIERS[0].runs;
        let leg = PrivateLeg {
            chain: code,
            tier: 0,
            batch: HiddenBatch { post: [8, 0, 0, 0], claims: [0; 4], proof: proof.clone() },
            runs: (0..runs as u64).map(of).collect(),
            runtime: of(100),
            host: of(101),
            deposits: vec![],
            pays: vec![Pays::Order(buy)],
            nonce: 1,
            opening: Opening { exits: vec![], keys: vec![child, pool.notes, pool.pool] },
        };
        let mut w = BinWriter::new();
        crate::wire::write_claim_proof(&mut w, &Proof::PrivateStep(Box::new(leg))).unwrap();
        let settle = MempoolAction::PrivateL3Settle {
            child_account: child, funder_account: None, funder_auth_hex: None, funder_signer_pubkey_hex: None, private_leg_wire_hex: hex::encode(w.finish()),
        };
        let mut draft = Draft::new(&mut t.member, &t.state, &[]).unwrap();
        let jobs = checked::deferring(|| assert_eq!(draft.offer(&mut t.member, settle.clone().into()), Err(checked::WAITS.into()))).unwrap_err();
        // The child's batch, its runs and the runtime. The host's is of other runs than these, which shows without a check.
        assert_eq!((jobs.len(), draft.items().len()), (1 + runs + 1, 0));
        jobs.into_iter().for_each(checked::Job::run);
        let why = checked::deferring(|| draft.offer(&mut t.member, settle.into())).unwrap().unwrap_err();
        assert_eq!(draft.items().len(), 0);
        assert!(why.contains("the child's batch"), "{why}");
    }

    #[test]
    fn a_member_makes_the_sequencers_header_without_its_proofs() {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
        let m = &made.manifest;
        let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
        let (mut sequencer, member) = (env(1), env(2));
        sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
        let state = DeskState::genesis(&member, m).unwrap();
        let mut t = Two::new(sequencer, member, state);
        let pool = t.member.pool.clone().unwrap();
        let (pool_address, usd) = (address_of(&pool.pool), pool.shielded.asset);

        // A user's account, and the genesis lamports.
        let user = SigningKey::from_bytes(&[0x61; 32]);
        let me = user.verifying_key().to_bytes();
        let (vk, plain) = (vk_of(&VkDesc::Signer(me)), PLAIN);
        let key = home_of(&vk, None, &plain, 0);
        let create = MempoolAction::CreateAccount { vk, commitment: plain, number: 0, signer_pubkey_hex: Some(hex::encode(me)) };
        let g = m.genesis_pool.as_ref().unwrap();
        let first = t.batch(&[(pool.faucet, 1 << 44), (pool_address, g.pool_lamports)], vec![create.clone(), create], &[]);
        assert!(first.results[0].is_ok() && first.results[1].is_err(), "an account is made once");

        // The faucet pays two notes to a confidential trader.
        let mut trader = Trader::new(0x71);
        let mut seller = Trader::new(0x72);
        let pays = [&mut trader, &mut seller].map(|w| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) });
        t.batch(&[(address_of(&key), 100 * SOL)], pays.into(), &[]);
        let owned_notes = trader.notes(&t, NATIVE);
        assert_eq!(owned_notes[0].note.amount, pool.pays[0]);

        // A confidential `FlowCurveOrder`, a public `FissionOrder`, and a sealed order that holds nothing, in one batch.
        let slot = t.state.ledger.slot + 1;
        let (flow_swap, flow_spend) = trader.offer(&t, false, SOL, 80, slot + 5);
        let sale = seller.offer(&t, true, 200_000_000, 50, slot + 5).0;
        let record = a_record;
        let order = Order { pool: wide(&pool.pool), asset: usd, ask: Ask { sell: false, amount: 2 * SOL, least: 1 }, fee: 500, until: slot + 1 };
        let trade = |signature: [u8; 64]| MempoolAction::FissionOrder {
            owner_key: key,
            signer_pubkey_hex: hex::encode(me),
            sell: false,
            amount: 2 * SOL,
            least: 1,
            fee: 500,
            until: slot + 1,
            signature_hex: hex::encode(signature),
        };
        let signature = user.sign(&order.signed_digest(&t.member.inst, &key, 1)).to_bytes();
        let sealed = |nonce, slot, inst: &Root| {
            let (ciphertext, bits) = (vec![0xEE; 300], transfer_bits(1, 1));
            let lamports = blind_fee(&Prices { byte: 1, bit: 1, margin: 1_000 }, 300, bits, 7).unwrap();
            let fee = blind_fee_message(inst, key, &me, &plain, nonce, slot, &ciphertext, lamports);
            (SealedOrder { ticket: 0, payer: me, ciphertext, bits, tip: 7, fee_signature: user.sign(&fee).to_bytes(), fee, void: None, signature: [0; 64] }, lamports)
        };
        let inst = t.member.inst;
        // Whoever sends a longer record would have every node keep it.
        let grown: [fn(&mut ShieldedRecordWire); 3] = [|r| r.ciphertext_hex.push_str("00"), |r| r.body_hex.push_str("00"), |r| r.sealed_hex = Some("00".repeat(17))];
        for grow in grown {
            let mut long = flow_swap.clone();
            let MempoolAction::FlowCurveOrder { change: Some(r), .. } = &mut long else { unreachable!() };
            grow(r);
            assert!(Draft::new(&mut t.sequencer, &t.state, &[]).unwrap().offer(&mut t.sequencer, long.into()).unwrap_err().contains("record"));
        }
        // One more swap of the same note, and an order with another's signature, are refused and change nothing.
        // What holds nothing pays for its place. In a batch with a trade of the same account it does not, or the trade would be signed for another nonce and the pool would trade with nobody.
        let garbage = |order| Unsealed { order, holds: None, void: false };
        let (first_one, fee) = sealed(0, slot, &inst);
        assert_eq!(t.batch(&[], vec![], &[garbage(first_one)]).ran, [false]);
        assert_eq!(t.state.ledger.get(&key).unwrap().as_vk().unwrap().nonce, 1);
        let beside = sealed(1, slot + 1, &inst).0;
        let a = t.batch(&[], vec![flow_swap.clone(), flow_swap.clone(), trade([1; 64]), trade(signature), sale], &[garbage(beside)]);
        assert_eq!(a.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [true, false, false, true, true]);
        assert_eq!(a.ran, [false]);
        let v = t.state.ledger.get(&key).unwrap().as_vk().unwrap().clone();
        assert_eq!((v.nonce, v.commitment), (2, wide(&plain)), "the sealed fee leg (nonce 0) and the order's leg (nonce 1)");
        assert_eq!(net(&v.port, NATIVE), i128::from(98 * SOL - 500 - fee));
        assert!(net(&v.port, usd) > 0 && t.state.pool.unwrap() != first.after.pool.unwrap());
        assert_eq!(t.commitment(&pool.notes), wide(&t.state.notes.as_ref().unwrap().commitment()));

        // Out of the shielded account: the change note of the flow-curve spend pays an L1 exit.
        let (_, last_made, _, _) = trader.last.unwrap();
        let change = amm::Owned { note: last_made[1], guard: trader.guard_of(&last_made[1].owner_root), ..owned_notes[0] };
        assert_eq!(change.note.commitment(), flow_spend.made[1]);
        let notes = t.state.notes.clone().unwrap();
        let to = [0x77; 32];
        let exits = |to: [u8; 32]| {
            let spend = notes.exit(&change, key_of(&to), SOL, 9, [0; 4], [5; 24], slot + 2, t.member.profile(), [6; 32]).unwrap();
            let amm::Op::Exit { spend, .. } = spend.leg.op else { panic!("an exit") };
            (MempoolAction::ShieldedExit { to_hex: hex::encode(to), lamports: SOL, fee: 9, spend_wire_hex: hex::encode(spend.to_bytes()), change: Some(record(&spend.made[0])), admission_hex: None }, spend)
        };
        let ((exit, spend), lost) = (exits(to), exits(t.member.instance).0);
        let bare = |with: Option<ShieldedRecordWire>| {
            let mut e = exit.clone();
            let MempoolAction::ShieldedExit { change, .. } = &mut e else { unreachable!() };
            *change = with;
            e
        };
        let a = t.batch(&[], vec![bare(None), bare(Some(record(&spend.made[1]))), lost, exit.clone(), exit, flow_swap], &[]);
        assert_eq!(a.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [false, false, false, true, false, false]);
        assert!(a.results[0].as_ref().unwrap_err().contains("without its record"));
        assert!(a.results[2].as_ref().unwrap_err().contains("the vault's own address"));
        assert_eq!(a.exits, [Exit::pay(to, SOL)]);

        // A state that says something else than its ledger does not read.
        let mut other = t.state.clone();
        other.spent = Arc::new(other.spent.iter().take(other.spent.len() - 1).copied().collect::<Vec<_>>().into());
        assert!(DeskState::from_bytes(&t.member, &other.to_bytes()).is_err());
        let mut other = t.state.clone();
        other.pool.as_mut().unwrap().fees += 1;
        assert!(DeskState::from_bytes(&t.member, &other.to_bytes()).is_err());
    }

    /// End-to-end sealed `ZoleanSupercompilerBounty` envelope opened in a live node batch:
    /// creates & funds a `(SLBC, SLRN)` `KernelContract` (`c*a + c*b`), supercompiles it to `c*(a+b)`,
    /// seals with `bounty_hunter::seal` into a `SingleUseTicketEnvelope`, opens via GGM ticket releases
    /// into Phase 3 (`run_opened_ggm_bytes`), upgrades the live contract, verifies `Proof::KernelBounty`
    /// across wire round-trip and `stripped()`, and pays `prize` to `finder` via L1 exit.
    #[test]
    fn sealed_kernel_bounty_upgrades_circuit_and_credits_finder_in_node_batch() {
        use panzk_zkvm::solana_squared::bounty::{KernelMove, KernelTerms};
        use panzk_zkvm::solana_squared::bounty_hunter::{Ticket, Weights, seal, supercompile_slbc_slrn};
        use panzk_zkvm::solana_squared::slot_encrypt::{GgmTicketMaster, Release, Setup, open_single_use_ticket, verify_all_ticket_columns};

        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, pool: false, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
        let m = &made.manifest;
        let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
        let (sequencer, member) = (env(1), env(2));
        let state = DeskState::genesis(&member, m).unwrap();
        let mut t = Two::new(sequencer, member, state);

        // `x = c * a + c * b` on words `c, a, b, lo, hi, lo, hi, x`.
        let u = |xs: &[u32]| xs.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>();
        let form = |ts: &[(u32, bool)]| {
            let terms = ts.iter().flat_map(|(w, d)| [&w.to_le_bytes()[..], if *d { &[1, 1] } else { &[0, 0] }].concat());
            [vec![0; 8], u(&[ts.len() as u32]), terms.collect()].concat()
        };
        let bare = |w: u32| form(&[(w, false)]);
        let sum = [form(&[(5, true), (7, true)]), form(&[(3, true), (7, true)]), form(&[(3, true), (5, true), (3, false), (5, false), (7, true), (7, false)])].concat();
        let muls: Vec<u8> = [0, 1, 3, 4, 0, 2, 5, 6].into_iter().flat_map(bare).collect();
        let old_slbc = [b"SLBC".to_vec(), u(&[1, 8, 4, 1, 2, 0, 0]), u(&[0, 1, 2, 7]), sum, muls].concat();
        let old_slrn = [b"SLRN".to_vec(), u(&[1, 3, 0, 0, 1, 1, 2, 2, 3, 5, 3, 4, 0, 5, 5, 6, 1, 12, 7, 0])].concat();

        let sponsor = SigningKey::from_bytes(&[0x41; 32]);
        let owner = SigningKey::from_bytes(&[0x42; 32]);
        let sponsor_pk = sponsor.verifying_key().to_bytes();
        let owner_pk = owner.verifying_key().to_bytes();
        let sponsor_vk = vk_of(&VkDesc::Signer(sponsor_pk));
        let sponsor_acc = home_of(&sponsor_vk, None, &PLAIN, 0);

        let terms = KernelTerms {
            owner: owner_pk,
            sponsor: sponsor_pk,
            given: 3,
            weights: Weights::default(),
            reward: 10,
            max_steps: 256,
            max_nodes: 256,
            number: 0,
        };
        let mut tw = BinWriter::new();
        crate::wire::write_kernel_bounty_terms(&mut tw, &terms);
        let terms_hex = hex::encode(tw.finish());

        // Batch 1: create sponsor account + create `(SLBC, SLRN)` kernel bounty contract.
        let create_sponsor = MempoolAction::CreateAccount { vk: sponsor_vk, commitment: PLAIN, number: 0, signer_pubkey_hex: Some(hex::encode(sponsor_pk)) };
        let create_bounty = MempoolAction::KernelBountyCreate { terms_hex, slbc_hex: hex::encode(&old_slbc), slrn_hex: hex::encode(&old_slrn) };
        let b1 = t.batch(&[(address_of(&sponsor_acc), 500_000)], vec![create_sponsor, create_bounty], &[]);
        assert!(b1.results[0].is_ok() && b1.results[1].is_ok(), "{:?}", b1.results);
        let addr_hex = b1.results[1].as_ref().unwrap()["address_hex"].as_str().unwrap().to_string();
        let bounty_addr: [u8; 32] = decode_hex_exact("address_hex", &addr_hex).unwrap();
        let bounty_key = key_of(&bounty_addr);

        // Batch 2: fund the kernel bounty with principal = 5_000 and bounty = 200_000.
        let fund_salt = [1, 2, 3, 4];
        let fund_slot = t.state.ledger.slot + 1;
        let fund_tx = tx_of(&fund_salt, &[], [sponsor_acc, bounty_key].into_iter());
        let fund_leg = Claim::Leg {
            tx: fund_tx,
            key: sponsor_acc,
            commitment: PLAIN,
            moves: Moves::lamports(-205_000),
            before: PLAIN,
            vk: sponsor_vk,
            nonce: 0,
            slot: fund_slot,
        };
        let fund_sig = sponsor.sign(&wide(&fund_leg.digest(&t.member.inst).unwrap())).to_bytes();
        let fund = MempoolAction::KernelBountyFund {
            address_hex: addr_hex.clone(),
            salt: fund_salt,
            principal: 5_000,
            bounty: 200_000,
            fee: 0,
            from: sponsor_acc,
            from_new_commitment: PLAIN,
            auth_hex: hex::encode(fund_sig),
            signer_pubkey_hex: Some(hex::encode(sponsor_pk)),
        };
        let b2 = t.batch(&[], vec![fund], &[]);
        assert!(b2.results[0].is_ok(), "{:?}", b2.results);
        assert_eq!(t.state.kernel_contracts[&bounty_key].1.bounty, 200_000);

        // Supercompile `c*a + c*b -> c*(a+b)` and seal as a real `SingleUseTicketEnvelope` (`ZoleanSupercompilerBounty`).
        let finder = [0x99; 32];
        let up = supercompile_slbc_slrn(&old_slbc, &old_slrn, &terms.weights).unwrap().expect("factors two products");
        let setup = Setup::new_single_use([0x55; 32], 4).unwrap();
        let mut masters: Vec<_> = (0..4).map(|i| GgmTicketMaster::from_seed(i, 1, [i as u8 + 1; 32])).collect();
        let trees: Vec<_> = masters.iter().map(|m| m.build_slab_tree(&setup, 0, 8).unwrap()).collect();
        let roots: Vec<_> = trees.iter().map(|tr| tr.root()).collect();
        let cols: Vec<_> = trees.iter().map(|tr| tr.open_column(0).unwrap()).collect();
        let ticket_keys = verify_all_ticket_columns(&setup, 1, 0, 0, 8, &roots, &cols).unwrap();
        let envelope = seal(
            &up,
            (&old_slbc, &old_slrn),
            bounty_addr,
            finder,
            &terms.weights,
            Ticket { setup: &setup, epoch: 1, slab: 0, index: 0, threshold: 3, keys: &ticket_keys, token: None },
            &[0x77; 32],
        )
        .unwrap();
        let releases: Vec<Release> = masters.iter_mut().take(3).map(|m| m.release_and_puncture(&setup, 0, 0).unwrap().into_release()).collect();
        let (_, opened_bytes) = open_single_use_ticket(&setup, 3, &ticket_keys, &envelope, &releases).unwrap();

        // Batch 3: open the sealed GGM envelope in Phase 3 (`open_tickets` + `opened_ggm_hex`).
        let expected_prize = (up.before.weigh(&terms.weights) - up.after.weigh(&terms.weights))
            .saturating_mul(u128::from(terms.reward))
            .min(200_000) as u64;
        assert!(expected_prize > 0);
        let public = PublicPart {
            slot: t.state.tip.slot + 1,
            inbox: t.state.ledger.inbox,
            prices: [1, 1, 1_000],
            items: vec![MempoolAction::SealedGgEnvelope {
                envelope_wire_hex: hex::encode(envelope.to_bytes()),
                payer_pubkey_hex: None,
                fee: 0,
                fee_signature_hex: None,
            }.into()],
            open_tickets: vec![0],
            opened_ggm_hex: vec![hex::encode(&opened_bytes)],
            ..PublicPart::default()
        };
        let mut draft = Draft::new(&mut t.sequencer, &t.state, &[]).unwrap();
        let at = (envelope.slab_id, envelope.ticket_j);
        let mut malformed = public.items[0].clone();
        let MempoolAction::SealedGgEnvelope { envelope_wire_hex, .. } = &mut malformed.action else { unreachable!() };
        envelope_wire_hex.clear();
        assert!(draft.offer(&mut t.sequencer, malformed).is_err());
        assert!(!draft.has_offered_ticket(at));
        draft.offer(&mut t.sequencer, public.items[0].clone()).unwrap();
        assert!(draft.has_offered_ticket(at));
        assert!(!Draft::new(&mut t.sequencer, &t.state, &[]).unwrap().has_offered_ticket(at));
        let a = assemble(&mut t.sequencer, &t.state, &public, &[], true).unwrap();
        let b = assemble(&mut t.member, &t.state, &PublicPart::from_bytes(&public.to_bytes()).unwrap(), &[], false).unwrap();
        assert_eq!(a.header, b.header);
        assert!(a.results[0].is_ok(), "{:?}", a.results);
        assert_eq!(a.exits, vec![Exit::pay(finder, expected_prize)], "finder must be paid via L1 exit");
        let after_contract = &a.after.kernel_contracts[&bounty_key].1;
        assert_eq!(after_contract.slbc, up.slbc);
        assert_eq!(after_contract.slrn, up.slrn);
        assert_eq!(after_contract.bounty, 200_000 - expected_prize);
        // Round-trip `DeskState`, `Script`, and `Proof::KernelBounty` through wire & `stripped()`.
        let told = Script::from_bytes(&a.script.to_bytes()).unwrap();
        assert_eq!(again(&mut t.member, &t.state, &told, &a.header).unwrap().to_bytes(), a.after.to_bytes());
        assert_eq!(DeskState::from_bytes(&t.member, &a.after.to_bytes()).unwrap().to_bytes(), a.after.to_bytes());
        let proofs: Vec<Proof> = a.proofs.iter().map(|p| crate::wire::decode_claim_proof(&crate::wire::encode_claim_proof(p).unwrap()).unwrap()).collect();
        assert!(proofs.iter().any(|p| matches!(p, Proof::KernelBounty(_))));
        assert!(stripped(&t.member.world, &t.member.of, a.batch.claims(), &proofs).unwrap().is_empty());

        // Tampering with the persisted kernel contract fails `DeskState::from_bytes`.
        let mut tampered = a.after.clone();
        tampered.kernel_contracts.get_mut(&bounty_key).unwrap().1.bounty += 1;
        assert!(DeskState::from_bytes(&t.member, &tampered.to_bytes()).is_err());

        // Batch 4: owner-signed `KernelBountyPay` pays principal out; wrong signer is refused.
        t.state = a.after;
        let nonce = t.state.ledger.get(&bounty_key).unwrap().as_vk().unwrap().nonce;
        let pay_salt = [nonce, 0, 0, 0];
        let pay_to = [0xAA; 32];
        let pay_tx = tx_of(&pay_salt, &[Crossing::value(key_of(&pay_to), 3_000)], std::iter::once(bounty_key));
        let before_pay = t.state.kernel_contracts[&bounty_key].1.clone();
        let (after_pay, _, _) = before_pay.after(&terms, &KernelMove::Pay { lamports: 3_000 }).unwrap();
        let pay_digest = Claim::Leg {
            tx: pay_tx,
            key: bounty_key,
            commitment: short(&after_pay.commitment(&terms).unwrap()),
            moves: Moves::lamports(-3_000),
            before: short(&before_pay.commitment(&terms).unwrap()),
            vk: vk_of(&VkDesc::KernelBounty(terms)),
            nonce,
            slot: t.state.ledger.slot + 1,
        }
        .digest(&t.member.inst)
        .unwrap();
        let pay_digest = wide(&pay_digest);
        let bad_pay = MempoolAction::KernelBountyPay {
            address_hex: addr_hex.clone(),
            to_hex: hex::encode(pay_to),
            lamports: 3_000,
            signature_hex: hex::encode(sponsor.sign(&pay_digest).to_bytes()),
        };
        let good_pay = MempoolAction::KernelBountyPay {
            address_hex: addr_hex,
            to_hex: hex::encode(pay_to),
            lamports: 3_000,
            signature_hex: hex::encode(owner.sign(&pay_digest).to_bytes()),
        };
        let b4 = t.batch(&[], vec![bad_pay, good_pay], &[]);
        assert!(b4.results[0].is_err() && b4.results[1].is_ok(), "{:?}", b4.results);
        assert_eq!(b4.exits, vec![Exit::pay(pay_to, 3_000)]);
        assert_eq!(t.state.kernel_contracts[&bounty_key].1.principal, 2_000);
    }

    /// A sealed offer whose bounty is an agent: the envelope is opened in a batch, the agent takes the brain and pays the finder on L1 out of its treasury. The agent has no key, and nobody signs. One that
    /// names another finder than its certificate does nothing.
    #[test]
    fn a_sealed_offer_puts_a_cheaper_brain_in_an_agent_and_pays_its_finder() {
        use panzk_zkvm::solana_squared::agent::{BrainAsks, Terms as AgentTerms};
        use panzk_zkvm::solana_squared::bounty_hunter::{Ticket, Weights, seal, supercompile_slbc_slrn};
        use panzk_zkvm::solana_squared::slot_encrypt::{GgmTicketMaster, Release, Setup, open_single_use_ticket, verify_all_ticket_columns};

        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, pool: false, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
        let m = &made.manifest;
        let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
        let (sequencer, member) = (env(1), env(2));
        let state = DeskState::genesis(&member, m).unwrap();
        let mut t = Two::new(sequencer, member, state);

        let read = |name: &str| std::fs::read(format!("{}/../panzk-zkvm/artifacts/agent_mind/{name}", env!("CARGO_MANIFEST_DIR"))).unwrap();
        let old = Brain::load(read("quote.slbc"), read("quote.slrn")).unwrap();
        let (slbc, slrn) = old.parts();
        let asks = BrainAsks { reward: 1_000, weights: Weights::default() };
        let terms = AgentTerms {
            least: 5_000, reserve: 100_000, epoch_cap: 50_000, epoch_slots: 1_000, bounty: 5_000, room: 8, words: 16, lapse: 100, delay: 100, asset_caps: vec![], soon_vks: vec![], asks: Some(asks),
        };
        let mind = Mind::Vk(old.digest());
        let me = crate::agent::home(&terms, &mind, 0);
        let brain = BrainWire { slbc_hex: hex::encode(slbc), slrn_hex: hex::encode(slrn) };
        let patron = SigningKey::from_bytes(&[0x41; 32]);
        let (patron_pk, patron_vk) = (patron.verifying_key().to_bytes(), vk_of(&VkDesc::Signer(patron.verifying_key().to_bytes())));
        let account = home_of(&patron_vk, None, &PLAIN, 0);
        let b1 = t.batch(&[(address_of(&account), 500_000)], vec![
            MempoolAction::CreateAccount { vk: patron_vk, commitment: PLAIN, number: 0, signer_pubkey_hex: Some(hex::encode(patron_pk)) },
            MempoolAction::AgentCreate { terms_hex: hex::encode(terms.to_bytes()), mind_hex: hex::encode(mind.to_bytes()), number: 0, brain: Some(brain) },
        ], &[]);
        assert!(b1.results.iter().all(Result::is_ok), "{:?}", b1.results);

        let lamports = 140_000;
        let (fund, slot) = (Move::Fund { from: wide(&account), lamports }, t.state.ledger.slot + 1);
        let word = crate::agent::word(&t.member.inst, &me, &t.state.agents[&me].agent, &fund, 1, &account, -(lamports as i64), (PLAIN, 0, slot), patron_vk).unwrap();
        let with = AgentParty { account, new_commitment: PLAIN, auth_hex: hex::encode(patron.sign(&wide(&word)).to_bytes()), signer_pubkey_hex: Some(hex::encode(patron_pk)) };
        let b2 = t.batch(&[], vec![MempoolAction::AgentMove { address_hex: hex::encode(address_of(&me)), what: AgentAct::Fund { lamports }, number: 1, with: Some(with) }], &[]);
        assert!(b2.results[0].is_ok(), "{:?}", b2.results);
        // What `hunt-bounties` reads: the brain, and what the agent can pay over its reserve.
        let told = crate::agent::brain_offered(&me, &t.state.agents[&me], &t.state.brains, t.state.ledger.slot + 1).unwrap();
        assert_eq!((told["bounty"].as_str(), told["given"].as_str(), told["slbc"].as_str()), (Some("40000"), Some("224"), Some(&hex::encode(slbc)[..])));

        let (finder, thief) = ([0x99; 32], [0x98; 32]);
        let up = supercompile_slbc_slrn(slbc, slrn, &asks.weights).unwrap().expect("one product for two");
        let setup = Setup::new_single_use([0x55; 32], 4).unwrap();
        let mut masters: Vec<_> = (0..4).map(|i| GgmTicketMaster::from_seed(i, 1, [i as u8 + 1; 32])).collect();
        let trees: Vec<_> = masters.iter().map(|m| m.build_slab_tree(&setup, 0, 8).unwrap()).collect();
        let roots: Vec<_> = trees.iter().map(|tr| tr.root()).collect();
        let mut sealed = |index: u32, named: [u8; 32]| {
            let cols: Vec<_> = trees.iter().map(|tr| tr.open_column(index).unwrap()).collect();
            let keys = verify_all_ticket_columns(&setup, 1, 0, index, 8, &roots, &cols).unwrap();
            let ticket = Ticket { setup: &setup, epoch: 1, slab: 0, index, threshold: 3, keys: &keys, token: None };
            let envelope = seal(&up, (slbc, slrn), address_of(&me), finder, &asks.weights, ticket, &[0x77 + index as u8; 32]).unwrap();
            let releases: Vec<Release> = masters.iter_mut().take(3).map(|m| m.release_and_puncture(&setup, 0, index).unwrap().into_release()).collect();
            let (_, open) = open_single_use_ticket(&setup, 3, &keys, &envelope, &releases).unwrap();
            let SealedPayload::ZoleanSupercompilerBounty { bounty_account, claimed_wcet_cycles, slbc_bytes, slrn_bytes, ratchet_cert_bytes, .. } = SealedPayload::from_bytes(&open).unwrap() else { unreachable!() };
            let payload = SealedPayload::ZoleanSupercompilerBounty { bounty_account, submitter_owner: named, claimed_wcet_cycles, slbc_bytes, slrn_bytes, ratchet_cert_bytes };
            (envelope, payload.to_bytes())
        };
        let mut offer = |t: &mut Two, index: u32, named: [u8; 32]| {
            let (envelope, open) = sealed(index, named);
            let public = PublicPart {
                slot: t.state.tip.slot + 1, inbox: t.state.ledger.inbox, prices: [1, 1, 1_000],
                items: vec![MempoolAction::SealedGgEnvelope { envelope_wire_hex: hex::encode(envelope.to_bytes()), payer_pubkey_hex: None, fee: 0, fee_signature_hex: None }.into()],
                open_tickets: vec![index.into()], opened_ggm_hex: vec![hex::encode(open)], ..PublicPart::default()
            };
            let a = assemble(&mut t.sequencer, &t.state, &public, &[], true).unwrap();
            let b = assemble(&mut t.member, &t.state, &PublicPart::from_bytes(&public.to_bytes()).unwrap(), &[], false).unwrap();
            assert_eq!(a.header, b.header);
            a
        };
        let stolen = offer(&mut t, 0, thief);
        assert!(stolen.exits.is_empty());
        assert_eq!(stolen.after.agents[&me].agent, t.state.agents[&me].agent, "an offer under another name does nothing");

        let a = offer(&mut t, 1, finder);
        assert_eq!(a.exits, vec![Exit::pay(finder, 40_000)], "all that is over the reserve, and to the finder");
        let new = Brain::load(up.slbc.clone(), up.slrn.clone()).unwrap();
        let after = &a.after.agents[&me].agent;
        assert_eq!((&after.mind, after.treasury, after.spent), (&Mind::Vk(new.digest()), terms.reserve, 40_000));
        // Everybody who checks the batch has the new brain from it, and the state is the same after a restart.
        let told = Script::from_bytes(&a.script.to_bytes()).unwrap();
        assert_eq!(again(&mut t.member, &t.state, &told, &a.header).unwrap().to_bytes(), a.after.to_bytes());
        assert_eq!(DeskState::from_bytes(&t.member, &a.after.to_bytes()).unwrap().brains[&new.digest()].parts(), new.parts());
        let proofs: Vec<Proof> = a.proofs.iter().map(|p| crate::wire::decode_claim_proof(&crate::wire::encode_claim_proof(p).unwrap()).unwrap()).collect();
        assert!(stripped(&t.member.world, &t.member.of, a.batch.claims(), &proofs).unwrap().is_empty());
    }

    fn weth9_node_words(bytes: &[u8]) -> Vec<u64> {
        assert_eq!(bytes.len() % 8, 0, "partial WETH9 fixture word");
        bytes.chunks_exact(8).map(|b| u64::from_le_bytes(b.try_into().unwrap())).collect()
    }

    /// End-to-end atomic `zkSVM × zkEVM (EvmVkAccount Weth9BlockCircuit ZK proof) × DRGPOOL5`
    /// transaction settling on a live `solana-squared-node`, plus deterministic atomic reversion
    /// on 1-unit imbalance, bad signature, or spoofed non-WETH9 token semantics.
    #[test]
    fn atomic_zksvm_zkevm_drgpool5_transaction_settles_and_refuses_imbalance_or_spoofed_token() {
        use panzk_zkvm::solana_squared::evm_vk_account::{
            EvmProof, Terms as EvmTerms, Transfer as EvmTransfer, Vault as EvmVault, BatchZkProof, posted as evm_posted,
        };
        use panzk_zkvm::solana_squared::shielded_note::{Owned as OwnedNote, note_asset, owner_of};

        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
        let m = &made.manifest;
        let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
        let (sequencer, member) = (env(1), env(2));
        let state = DeskState::genesis(&member, m).unwrap();
        let mut t = Two::new(sequencer, member, state);
        let payer = SigningKey::from_bytes(&[0x31; 32]);
        let payer_pk = payer.verifying_key().to_bytes();
        let payer_vk = vk_of(&VkDesc::Signer(payer_pk));
        let payer_acc = home_of(&payer_vk, None, &PLAIN, 0);

        // scripts/emit-all dregg/weth9-node runs Weth9BlockCircuit.receive on the key,
        // then serializes the circuit from the returned plan and lanes. Pin both files here
        // before using the resulting circuit digest in the account terms.
        use sha2::{Digest as _, Sha256};
        let key = include_bytes!("../../../../dreggference/crates/dreggference-sdk/artifacts/evm/weth9_node.key");
        let slcl = include_bytes!("../../../../dreggference/crates/dreggference-sdk/artifacts/evm/weth9_node.slcl");
        assert_eq!(hex::encode(Sha256::digest(key)), "8cd10e4e27289b4b07f65b8b87238f205dbd4744088c16032ff2689d61733744");
        assert_eq!(hex::encode(Sha256::digest(slcl)), "9f81ca4ff419dc34aa3f845f682448cfeed370a3b7d16e054de4a1403c50fea4");
        let circuit = load_evm_circuit(slcl).unwrap();
        let pub_io: [u64; 17] = weth9_node_words(include_bytes!("../../../../dreggference/crates/dreggference-sdk/artifacts/evm/weth9_node.pub")).try_into().unwrap();
        let witness = weth9_node_words(include_bytes!("../../../../dreggference/crates/dreggference-sdk/artifacts/evm/weth9_node.wit"));
        let posted = weth9_node_words(include_bytes!("../../../../dreggference/crates/dreggference-sdk/artifacts/evm/weth9_node.posted"));
        circuit.check_witness(&pub_io, &witness).expect("emitted witness satisfies the batch and its calls");

        let token = decode_hex_exact("WETH9", "c02aaa39b223fe8d0a0e5c4f27ead9083c756cc2").unwrap();
        let reserve = [0x10u8; 20];
        let alice = [0xA1u8; 20];
        let gwei = 1_000_000_000u64;
        let mut evm_terms = EvmTerms::weth9(1, token, reserve, NATIVE, gwei);
        let mut supply = [0u8; 32];
        supply[16..].copy_from_slice(&(1_000_000u128 * u128::from(gwei)).to_be_bytes());

        // The Lean receiver supplies the circuit pin, the full account digests and their step names.
        let names: &[u8; 350] = include_bytes!("../../../../dreggference/crates/dreggference-sdk/artifacts/evm/weth9_node.names");
        let [pin, vk, named_vk, before, named_before, after, named_after]: [Digest; 7] = names.as_chunks::<50>().0.try_into().unwrap();
        assert_eq!(*circuit.digest50(), pin);
        evm_terms.circuit = Some(pin);
        assert_eq!(evm_terms.vk(), vk);
        assert_eq!(wide(&short(&vk)), named_vk);

        // Batch 1 funds the payer and admits the emitted WETH9 circuit for the EVM account.
        let create_payer = MempoolAction::CreateAccount {
            vk: payer_vk,
            commitment: PLAIN,
            number: 0,
            signer_pubkey_hex: Some(hex::encode(payer_pk)),
        };
        let create_evm = MempoolAction::EvmAccountCreate {
            terms_hex: hex::encode(evm_terms.to_bytes()),
            initial_supply_hex: Some(hex::encode(supply)),
            initial_root_hex: None,
            circuit_slcl_hex: Some(hex::encode(slcl)),
            number: 0,
        };
        let mut unpinned = create_evm.clone();
        let MempoolAction::EvmAccountCreate { terms_hex, .. } = &mut unpinned else { unreachable!() };
        *terms_hex = hex::encode(EvmTerms { circuit: None, ..evm_terms }.to_bytes());
        let refused = t.batch(&[], vec![unpinned], &[]);
        assert!(refused.results[0].as_ref().is_err_and(|e| e.contains("pin")), "{:?}", refused.results);
        assert!(t.state.evm_circuits.is_empty());
        let b1 = t.batch(&[(address_of(&payer_acc), 20_000)], vec![create_payer, create_evm], &[]);
        assert!(b1.results[0].is_ok() && b1.results[1].is_ok(), "{:?}", b1.results);
        let evm_key: Root = serde_json::from_value(b1.results[1].as_ref().unwrap()["account"].clone()).unwrap();
        assert_eq!(t.state.evm_circuits[&pin].source_bytes(), slcl.as_slice());
        assert_eq!(t.state.ledger.get(&evm_key).unwrap().as_vk().unwrap().vk, named_vk);
        let pool_notes_key = t.member.pool.as_ref().unwrap().notes;

        // Batch 2: shield a 1_000-lamport DRGPOOL5 note from payer.
        let (sk, guard) = ([0x51; 32], [0x62; 32]);
        let note_salt = [0x09; 24];
        let note = DrgPool5Note::standard(note_asset(NATIVE), 1_000, owner_of(&sk, &guard), note_salt);
        let owned = OwnedNote { note, key: sk, guard };
        let shield_salt = amm::shield_salt(&[note], 0);
        let shield_tx = tx_of(&shield_salt, &[], [payer_acc, pool_notes_key].into_iter());
        let shield_leg = Claim::Leg {
            tx: shield_tx,
            key: payer_acc,
            commitment: PLAIN,
            moves: Moves::lamports(-1_000),
            before: PLAIN,
            vk: payer_vk,
            nonce: 0,
            slot: t.state.tip.slot + 1,
        };
        let shield_sig = payer.sign(&wide(&shield_leg.digest(&t.member.inst).unwrap())).to_bytes();
        let shield_act = MempoolAction::Shield {
            from: payer_acc,
            from_new_commitment: PLAIN,
            notes: vec![PaidNote { asset: NATIVE, amount: 1_000, owner_hex: hex::encode(owner_of(&sk, &guard)), salt_hex: hex::encode(note_salt) }],
            records: vec![a_record(&note.commitment())],
            fee: 0,
            auth_hex: hex::encode(shield_sig),
            signer_pubkey_hex: Some(hex::encode(payer_pk)),
        };
        let b2 = t.batch(&[], vec![shield_act], &[]);
        assert!(b2.results[0].is_ok(), "{:?}", b2.results);

        // Batch 3: ONE atomic 3-leg zkSVM (70 + 5 fee) + DRGPOOL5 (530) -> zkEVM Weth9 (+600) transaction!
        let mut amt = [0u8; 32];
        amt[16..].copy_from_slice(&(600u128 * u128::from(gwei)).to_be_bytes());
        let xfers = vec![EvmTransfer { from: reserve, to: alice, amount: amt }];
        let v0 = EvmVault::new(evm_terms, supply).unwrap();
        let v1 = v0.follow(&xfers).unwrap();
        let step = v0.step(xfers.clone());
        let ran = step.run(&evm_terms).unwrap();
        assert_eq!((ran.root, ran.moved), (v1.root(), 600));
        // Independently replay the transfer through the direct MPT branch. All 17 public
        // words (including both roots) and all posted words must match the Lean fixture.
        assert_eq!(posted, evm_posted(&xfers).unwrap());
        assert_eq!(pub_io.as_slice(), step.public_words(&evm_terms, &ran));
        assert_eq!(v0.commitment(), before);
        assert_eq!(wide(&short(&before)), named_before);
        assert_eq!(t.commitment(&evm_key), named_before);
        let zk = BatchZkProof::prove(&circuit, pub_io, &witness, posted, 0, t.member.profile(), [0x44; 32]).unwrap();
        let evm_proof = EvmProof::from_zk(zk.clone(), vec![], vec![]);

        let atomic_salt = [0xAA, 0xBB, 0xCC, 0xDD];
        let atomic_slot = t.state.tip.slot + 1;
        let atomic_tx = tx_of(&atomic_salt, &[], [payer_acc, evm_key, pool_notes_key].into_iter());
        let payer_leg = Claim::Leg {
            tx: atomic_tx,
            key: payer_acc,
            commitment: PLAIN,
            moves: Moves::lamports(-75),
            before: PLAIN,
            vk: payer_vk,
            nonce: 1,
            slot: atomic_slot,
        };
        let payer_sig = payer.sign(&wide(&payer_leg.digest(&t.member.inst).unwrap())).to_bytes();
        let spend = t.state.notes.as_ref().unwrap().pay_out(&owned, 530, &atomic_tx, [0x33; 24], t.member.profile(), [0x88; 32]).unwrap();
        let change_rec = a_record(&spend.made[0]);
        let good_step = MempoolAction::EvmAccountStep {
            account: evm_key,
            salt: atomic_salt,
            fee: 5,
            moved: 600,
            after_root_hex: hex::encode(v1.root()),
            evm_proof_hex: hex::encode(evm_proof.to_bytes()),
            payer: Some(EvmPayerWire {
                account: payer_acc,
                new_commitment: PLAIN,
                amount_delta: -70,
                lamports_delta: 0,
                signer_pubkey_hex: hex::encode(payer_pk),
                signature_hex: hex::encode(payer_sig),
            }),
            pool_spend: Some(EvmPoolSpendWire {
                spend_wire_hex: hex::encode(spend.to_bytes()),
                out: 530,
                change: Some(change_rec),
                admission_hex: None,
            }),
        };

        // Refusal checks BEFORE settlement: 1-unit imbalance and wrong signature must atomically revert all 3 accounts.
        let mut imbalanced = good_step.clone();
        if let MempoolAction::EvmAccountStep { payer: Some(ref mut p), .. } = imbalanced {
            p.amount_delta = -69;
        }
        let mut bad_sig = good_step.clone();
        if let MempoolAction::EvmAccountStep { payer: Some(ref mut p), .. } = bad_sig {
            let mut raw = hex::decode(&p.signature_hex).unwrap();
            raw[0] ^= 1;
            p.signature_hex = hex::encode(raw);
        }
        let public_bad = PublicPart {
            slot: t.state.tip.slot + 1,
            inbox: t.state.ledger.inbox,
            prices: [1, 1, 1_000],
            items: vec![imbalanced.into(), bad_sig.into()],
            ..PublicPart::default()
        };
        let bad_a = assemble(&mut t.sequencer, &t.state, &public_bad, &[], true).unwrap();
        assert!(bad_a.results[0].is_err() && bad_a.results[1].is_err());
        assert_eq!(bad_a.after.evm_accounts[&evm_key].seq, 0);
        assert_eq!(net(&bad_a.after.ledger.get(&payer_acc).unwrap().holds(), NATIVE), 19_000);

        // Now settle the valid atomic 3-leg zkSVM × zkEVM × DRGPOOL5 transaction on sequencer + committee member!
        let public_ok = PublicPart {
            slot: t.state.tip.slot + 1,
            inbox: t.state.ledger.inbox,
            prices: [1, 1, 1_000],
            items: vec![good_step.into()],
            ..PublicPart::default()
        };
        let a = assemble(&mut t.sequencer, &t.state, &public_ok, &[], true).unwrap();
        let b = assemble(&mut t.member, &t.state, &PublicPart::from_bytes(&public_ok.to_bytes()).unwrap(), &[], false).unwrap();
        assert_eq!(a.header, b.header);
        assert!(a.results[0].is_ok(), "{:?}", a.results);
        assert_eq!(a.results[0].as_ref().unwrap()["zk"], json!(true));
        assert_eq!(net(&a.after.ledger.get(&payer_acc).unwrap().holds(), NATIVE), 18_925);
        assert_eq!(net(&a.after.ledger.get(&evm_key).unwrap().holds(), NATIVE), 600);
        assert_eq!(net(&a.after.ledger.get(&pool_notes_key).unwrap().holds(), NATIVE), 470);
        assert_eq!(a.after.evm_accounts[&evm_key].seq, 1);
        assert_eq!(a.after.evm_accounts[&evm_key].root, v1.root());
        assert_eq!(v1.commitment(), after);
        assert_eq!(wide(&short(&after)), named_after);
        assert_eq!(a.after.ledger.get(&evm_key).unwrap().as_vk().unwrap().commitment, named_after);
        assert_eq!(a.after.evm_accounts[&evm_key].vault.as_ref().unwrap().balance(&alice), Ok(amt));

        // Wire roundtrips: Script + again(), DeskState, Proof::EvmAccount (tag 25), and stripped() verification.
        let told = Script::from_bytes(&a.script.to_bytes()).unwrap();
        assert_eq!(again(&mut t.member, &t.state, &told, &a.header).unwrap().to_bytes(), a.after.to_bytes());
        assert_eq!(DeskState::from_bytes(&t.member, &a.after.to_bytes()).unwrap().to_bytes(), a.after.to_bytes());
        let proofs: Vec<Proof> = a.proofs.iter().map(|p| crate::wire::decode_claim_proof(&crate::wire::encode_claim_proof(p).unwrap()).unwrap()).collect();
        assert!(proofs.iter().any(|p| matches!(p, Proof::EvmAccount(_))));
        assert!(stripped(&t.member.world, &t.member.of, a.batch.claims(), &proofs).unwrap().is_empty());

        // No account is of a code that nothing is proved of, and an account of USDC does not move by a proof of WETH9's.
        t.state = a.after;
        let spoof_terms = EvmTerms { code: [0xEE; 32], ..evm_terms };
        let spoof_create = MempoolAction::EvmAccountCreate {
            terms_hex: hex::encode(spoof_terms.to_bytes()),
            initial_supply_hex: None,
            initial_root_hex: Some(hex::encode(v0.root())),
            circuit_slcl_hex: None,
            number: 1,
        };
        let usdc_create = MempoolAction::EvmAccountCreate {
            terms_hex: hex::encode(EvmTerms { circuit: Some(pin), ..EvmTerms::usdc_on_base(reserve, NATIVE, [0xAD; 20]) }.to_bytes()),
            initial_supply_hex: None,
            initial_root_hex: Some(hex::encode(v0.root())),
            circuit_slcl_hex: None,
            number: 1,
        };
        let b4 = t.batch(&[], vec![spoof_create, usdc_create], &[]);
        assert!(b4.results[0].as_ref().is_err_and(|e| e.contains("nothing is proved")), "{:?}", b4.results);
        assert!(b4.results[1].is_ok(), "{:?}", b4.results);
        let spoof_key: Root = serde_json::from_value(b4.results[1].as_ref().unwrap()["account"].clone()).unwrap();
        let spoof_step = MempoolAction::EvmAccountStep {
            account: spoof_key,
            salt: [1, 1, 1, 1],
            fee: 0,
            moved: 600,
            after_root_hex: hex::encode(v1.root()),
            evm_proof_hex: hex::encode(EvmProof::from_zk(zk, vec![], vec![]).to_bytes()),
            payer: None,
            pool_spend: None,
        };
        let b5 = t.batch(&[], vec![spoof_step], &[]);
        assert!(
            b5.results[0].as_ref().is_err_and(|e| e.contains("evm account proof refused")),
            "{:?}",
            b5.results[0]
        );
    }

    /// USDC on Base, from the state that Base's settlement contract had confirmed: an account here pays the network's dollars, a shielded note pays lamports to
    /// that account, and the reserve's USDC moves on Base's state by the proof of a circuit that Lean made of the token's deployed bytes. The three are one
    /// transaction: with any part of it off, no account, note or root of any of them changes.
    #[test]
    fn dollars_a_shielded_note_and_usdc_on_base_move_in_one_transaction() {
        use panzk_zkvm::solana_squared::evm_vk_account::{BatchZkProof, Terms as EvmTerms};
        use panzk_zkvm::solana_squared::shielded_note::{Owned as OwnedNote, note_asset, owner_of};

        let artifact = |ext: &str| {
            let path = format!("{}/../../../dreggference/crates/dreggference-sdk/artifacts/evm/usdc_base.{ext}", env!("CARGO_MANIFEST_DIR"));
            std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e} (run scripts/emit-all dregg/usdc-base)"))
        };
        let slcl = artifact("slcl");
        let circuit = load_evm_circuit(&slcl).unwrap();
        let public: [u64; 17] = weth9_node_words(&artifact("pub")).try_into().unwrap();
        let (witness, posted) = (weth9_node_words(&artifact("wit")), weth9_node_words(&artifact("posted")));
        circuit.check_witness(&public, &witness).unwrap();
        let fixture: Value = serde_json::from_str(include_str!("../../../../dreggference/fixtures/evm/base-usdc-transfer.json")).unwrap();
        let bytes = |v: &Value| hex::decode(format!("{:0>40}", v.as_str().unwrap().trim_start_matches("0x"))).unwrap();
        let address = |v: &Value| -> [u8; 20] { bytes(v).try_into().unwrap() };
        let root: [u8; 32] = bytes(&fixture["stateRoot"]).try_into().unwrap();
        let after_root: [u8; 32] = public[4..8].iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>().try_into().unwrap();
        assert_eq!(public[..4].iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>(), root);
        let admin = address(&fixture["accounts"][0]["storageProof"][0]["value"]);

        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
        let m = &made.manifest;
        let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
        let (sequencer, member) = (env(1), env(2));
        let state = DeskState::genesis(&member, m).unwrap();
        let mut t = Two::new(sequencer, member, state);
        let pool = t.member.pool.clone().unwrap();
        let dollars = pool.shielded.asset;
        let terms = EvmTerms { circuit: Some(*circuit.digest50()), ..EvmTerms::usdc_on_base(address(&fixture["sender"]), dollars, admin) };

        // The payer has lamports, changes some for dollars and shields a note.
        let payer = SigningKey::from_bytes(&[0x31; 32]);
        let pk = payer.verifying_key().to_bytes();
        let vk = vk_of(&VkDesc::Signer(pk));
        let me = home_of(&vk, None, &PLAIN, 0);
        let create = MempoolAction::CreateAccount { vk, commitment: PLAIN, number: 0, signer_pubkey_hex: Some(hex::encode(pk)) };
        let create_evm = MempoolAction::EvmAccountCreate {
            terms_hex: hex::encode(terms.to_bytes()),
            initial_supply_hex: None,
            initial_root_hex: Some(hex::encode(root)),
            circuit_slcl_hex: Some(hex::encode(&slcl)),
            number: 0,
        };
        let lamports = m.genesis_pool.as_ref().unwrap().pool_lamports;
        let b = t.batch(&[(address_of(&pool.pool), lamports), (address_of(&me), 20 * SOL)], vec![create, create_evm], &[]);
        assert!(b.results.iter().all(Result::is_ok), "{:?}", b.results);
        let base: Root = serde_json::from_value(b.results[1].as_ref().unwrap()["account"].clone()).unwrap();
        assert_eq!(t.commitment(&base), wide(&short(&terms.commit(&root, 0))));

        let until = t.state.ledger.slot + 1;
        let order = Order { pool: wide(&pool.pool), asset: dollars, ask: Ask { sell: false, amount: 2 * SOL, least: 1_250_000 }, fee: 500, until };
        let trade = MempoolAction::FissionOrder {
            owner_key: me, signer_pubkey_hex: hex::encode(pk), sell: false, amount: 2 * SOL, least: 1_250_000, fee: 500, until,
            signature_hex: hex::encode(payer.sign(&order.signed_digest(&t.member.inst, &me, 0)).to_bytes()),
        };
        let b = t.batch(&[], vec![trade], &[]);
        assert!(b.results[0].is_ok(), "{:?}", b.results);

        let sign = |t: &Two, tx: Root, moves: Moves| {
            let nonce = t.state.ledger.get(&me).unwrap().as_vk().unwrap().nonce;
            let leg = Claim::Leg { tx, key: me, commitment: PLAIN, moves, before: PLAIN, vk, nonce, slot: t.state.tip.slot + 1 };
            hex::encode(payer.sign(&wide(&leg.digest(&t.member.inst).unwrap())).to_bytes())
        };
        let (sk, guard) = ([0x51; 32], [0x62; 32]);
        let note = DrgPool5Note::standard(note_asset(NATIVE), 1_000, owner_of(&sk, &guard), [0x09; 24]);
        let shield = MempoolAction::Shield {
            from: me,
            from_new_commitment: PLAIN,
            notes: vec![PaidNote { asset: NATIVE, amount: 1_000, owner_hex: hex::encode(owner_of(&sk, &guard)), salt_hex: hex::encode([0x09; 24]) }],
            records: vec![a_record(&note.commitment())],
            fee: 0,
            auth_hex: sign(&t, tx_of(&amm::shield_salt(&[note], 1), &[], [me, pool.notes].into_iter()), Moves::lamports(-1_000)),
            signer_pubkey_hex: Some(hex::encode(pk)),
        };
        let b = t.batch(&[], vec![shield], &[]);
        assert!(b.results[0].is_ok(), "{:?}", b.results);

        // 1.25 dollars to the reserve's holder on Base, 530 lamports out of the note to the payer, and 5 for the ledger.
        let (salt, slot) = ([0xAA, 0xBB, 0xCC, 0xDD], t.state.tip.slot + 1);
        let tx = tx_of(&salt, &[], [me, base, pool.notes].into_iter());
        let owned = OwnedNote { note, key: sk, guard };
        let spend = t.state.notes.as_ref().unwrap().pay_out(&owned, 530, &tx, [0x33; 24], t.member.profile(), [0x88; 32]).unwrap();
        let zk = BatchZkProof::prove(&circuit, public, &witness, posted, 0, t.member.profile(), [0x44; 32]).unwrap();
        // The parts that a transaction may get wrong.
        #[derive(Clone)]
        struct Parts { zk: BatchZkProof, spend: amm::Spend, paid: i64, lamports: i64, out: u64, moved: i64, after: [u8; 32], signature: String }
        let good = Parts {
            signature: sign(&t, tx, Moves { lamports: 525, asset: dollars, amount: -1_250_000 }),
            zk, spend, paid: -1_250_000, lamports: 530, out: 530, moved: 1_250_000, after: after_root,
        };
        let action = |p: &Parts| MempoolAction::EvmAccountStep {
            account: base,
            salt,
            fee: 5,
            moved: p.moved,
            after_root_hex: hex::encode(p.after),
            evm_proof_hex: hex::encode(EvmProof::from_zk(p.zk.clone(), vec![], vec![]).to_bytes()),
            payer: Some(EvmPayerWire {
                account: me, new_commitment: PLAIN, amount_delta: p.paid, lamports_delta: p.lamports, signer_pubkey_hex: hex::encode(pk), signature_hex: p.signature.clone(),
            }),
            pool_spend: Some(EvmPoolSpendWire { spend_wire_hex: hex::encode(p.spend.to_bytes()), out: p.out, change: Some(a_record(&p.spend.made[0])), admission_hex: None }),
        };

        // One part wrong at a time, each signed for what it says where the payer's part is.
        let signed = |mut p: Parts| {
            p.signature = sign(&t, tx, Moves { lamports: p.lamports - 5, asset: dollars, amount: p.paid });
            p
        };
        let mut wrong = vec![
            signed(Parts { paid: -1_249_999, ..good.clone() }),
            signed(Parts { lamports: 531, ..good.clone() }),
            Parts { signature: sign(&t, tx, Moves::lamports(525)), ..good.clone() },
            Parts { out: 531, ..good.clone() },
            Parts { moved: 1_250_001, ..good.clone() },
            Parts { after: root, ..good.clone() },
        ];
        let mut p = good.clone();
        p.spend.nullifiers.swap(0, 1);
        wrong.push(p);
        let mut p = good.clone();
        p.zk.pub_io[4] ^= 1;
        p.after[0] ^= 1;
        wrong.push(p);
        let mut p = good.clone();
        *p.zk.posted.last_mut().unwrap() ^= 1;
        wrong.push(p);
        let public = |items: Vec<MempoolAction>| PublicPart {
            slot, inbox: t.state.ledger.inbox, prices: [1, 1, 1_000], items: items.into_iter().map(Into::into).collect(), ..PublicPart::default()
        };
        let nothing = assemble(&mut t.sequencer, &t.state, &public(vec![]), &[], true).unwrap();
        let bad = assemble(&mut t.sequencer, &t.state, &public(wrong.iter().map(action).collect()), &[], true).unwrap();
        for (i, r) in bad.results.iter().enumerate() {
            println!("part {i}: {}", r.as_ref().expect_err("a transaction with a part that is wrong"));
        }
        assert_eq!(bad.results.len(), wrong.len());
        // The state is that of a batch that nobody asked anything of, so no leg of any was done.
        for k in [me, base, pool.notes] {
            assert_eq!(bad.after.ledger.get(&k), t.state.ledger.get(&k));
        }
        assert_eq!((bad.after.evm_accounts[&base].root, bad.after.evm_accounts[&base].seq), (root, 0));
        assert_eq!(bad.after.ledger.commitment(), nothing.after.ledger.commitment());
        assert_eq!(bad.after.notes.as_ref().unwrap().commitment(), t.state.notes.as_ref().unwrap().commitment());

        // The whole of it is done, by whoever makes the batch again and whoever reads its proofs too.
        let held = |s: &DeskState, k: &Root, a| net(&s.ledger.get(k).unwrap().holds(), a);
        let before = t.state.clone();
        let b = t.batch(&[], vec![action(&good)], &[]);
        assert_eq!(b.results[0].as_ref().unwrap()["zk"], json!(true));
        let change = |k: &Root, a| held(&t.state, k, a) - held(&before, k, a);
        assert_eq!((change(&me, dollars), change(&me, NATIVE)), (-1_250_000, 525));
        assert_eq!((change(&base, dollars), change(&base, NATIVE)), (1_250_000, 0));
        assert_eq!((change(&pool.notes, dollars), change(&pool.notes, NATIVE)), (0, -530));
        assert_eq!((t.state.evm_accounts[&base].root, t.state.evm_accounts[&base].seq), (after_root, 1));
        assert_eq!(t.commitment(&base), wide(&short(&terms.commit(&after_root, 1))));
        assert_eq!(t.state.evm_view()["accounts"][0]["law"], json!("usdc"));
        // And once.
        let b = t.batch(&[], vec![action(&good)], &[]);
        assert!(b.results[0].is_err());
        assert_eq!(held(&t.state, &base, dollars), 1_250_000);
    }

    /// `MempoolAction::ShieldedConsolidate` merges fragmented diversified notes across `sequencer` +
    /// `member`, round-trips `ShieldedOp::Consolidate` (wire tag 8), credits the single merged note,
    /// and rejects replay of any burned nullifier.
    #[test]
    fn shielded_consolidate_merges_fragmented_notes_in_a_batch() {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
        let m = &made.manifest;
        let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
        let (mut sequencer, member) = (env(1), env(2));
        sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
        let state = DeskState::genesis(&member, m).unwrap();
        let mut t = Two::new(sequencer, member, state);
        let pool = t.member.pool.clone().unwrap();
        t.batch(&[(pool.faucet, 1 << 44), (address_of(&pool.pool), m.genesis_pool.as_ref().unwrap().pool_lamports)], vec![], &[]);

        // Fund one trader twice at two distinct diversified addresses -> 2 fragmented SOL notes.
        let mut w = Trader::new(9);
        let p1 = MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) };
        let p2 = MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) };
        assert!(t.batch(&[], vec![p1, p2], &[]).results.iter().all(Result::is_ok));
        let sol_notes = w.notes(&t, NATIVE);
        assert_eq!(sol_notes.len(), 2);
        let total = sol_notes[0].note.amount + sol_notes[1].note.amount;

        // Consolidate both SOL notes into a third fresh diversified address!
        let out_addr = w.payee();
        let out_guard = w.guard_of(&out_addr.owner_root());
        let (out_note, kept) = amm::pay_to(&out_addr, NATIVE, total, &[0x77; 32]).unwrap();
        let notes_acc = t.state.notes.as_ref().unwrap();
        let made = notes_acc
            .consolidate(&[&sol_notes[0], &sol_notes[1]], out_guard, out_note.salt, [0; 4], t.state.tip.slot + 1, t.member.profile(), [0x88; 32])
            .unwrap();
        let amm::Op::Consolidate { consolidation, .. } = made.leg.op else { panic!("expected Op::Consolidate") };
        let action = MempoolAction::ShieldedConsolidate {
            consolidation_wire_hex: hex::encode(consolidation.to_bytes()),
            kept: wired(&kept),
            admission_hex: None,
        };
        let b = t.batch(&[], vec![action.clone()], &[]);
        assert!(b.results[0].is_ok(), "{:?}", b.results);
        assert_eq!(b.results[0].as_ref().unwrap()["commitment"], json!(hex::encode(out_note.commitment())));

        // Wire roundtrip of Proof::Shielded(Op::Consolidate) (tag 8)!
        let proofs: Vec<Proof> = b.proofs.iter().map(|p| {
            let mut bw = BinWriter::new();
            crate::wire::write_claim_proof(&mut bw, p).unwrap();
            let bytes = bw.finish();
            let mut br = BinReader::new(&bytes);
            let out = read_claim_proof(&mut br).unwrap();
            assert!(br.is_empty());
            out
        }).collect();
        assert!(proofs.iter().any(|p| matches!(p, Proof::Shielded(l) if matches!(l.op, amm::Op::Consolidate { .. }))));

        // Trader now holds 1 unspent SOL note with the exact merged amount; replay is refused.
        let after_notes = w.notes(&t, NATIVE);
        assert_eq!(after_notes.len(), 1);
        assert_eq!(after_notes[0].note.amount, total);
        let replay = t.batch(&[], vec![action], &[]);
        assert!(replay.results[0].as_ref().is_err_and(|e| e.contains("spent before")), "{:?}", replay.results[0]);
    }

    /// End-to-end multi-seat zero-depth-leak clamped price-only dark clearing + `FlowSelfSettle`:
    /// 1. Two whales place massive resting depth away from `p*` (`BuyWhale` strictly below `p*`,
    ///    `SellWhale` strictly above `p*`) alongside two crossing flow traders (`Buyer` & `Seller`);
    /// 2. All 4 submit keeperless `FlowCurveOrder`s (`keeper_cap_hex: None`, verified `FlowOrderAdmission`);
    /// 3. The `(3, 4)` committee runs `flow_zero_leak` MPC: `PublicPart::flow_shares_hex` is EMPTY,
    ///    `FlowClearedSummary::{buy_demand_by_tick, sell_supply_by_tick}` are EMPTY (zero off-tick
    ///    demand numbers published!), and bi-directional mode isolation is enforced (zero-leak network
    ///    refuses `flow_shares_hex` AND legacy network refuses `flow_clearing_hex`!);
    /// 4. All 4 owners self-settle exact `DRGPOOL5` `(money, goods)` payouts via `FlowSelfSettle`
    ///    (crossing traders receive exact fills at `p*`, both massive resting whales receive 100% refunds);
    /// 5. A formal distinguisher / bijection check on two zero-fee proof-mode batches with identical
    ///    `(p*, fill)` and wildly different off-tick whale walls confirms bit-for-bit identical MPC transcripts.
    #[test]
    fn zero_leak_clamped_dark_clearing_whales_and_owner_self_settle_end_to_end() {
        use panzk_zkvm::solana_squared::flow_admit::prove_flow_admission;
        use panzk_zkvm::solana_squared::flow_curve::{FlowOrderSpec, FlowSide, encrypt_flow_limit_order};
        use panzk_zkvm::solana_squared::flow_keeper::FlowPayee;
        use panzk_zkvm::solana_squared::flow_settle::prove_self_settle;
        use panzk_zkvm::solana_squared::flow_zero_leak::{
            ZeroLeakClearingCert, retarget_deal_for_transcript, run_zero_leak_clearing,
            run_zero_leak_clearing_with_tape,
        };

        let dir = tempfile::tempdir().unwrap();
        let mut made = owner_collection_network(dir.path());
        made.manifest.genesis_pool.as_mut().unwrap().zero_leak_clearing = true;
        let m = &made.manifest;
        let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
        let (mut sequencer, member) = (env(1), env(2));
        sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
        let state = DeskState::genesis(&member, m).unwrap();
        let mut t = Two::new(sequencer, member, state);
        let pool = t.member.pool.clone().unwrap();
        assert!(pool.zero_leak_clearing && !t.member.keeps_caps());
        let venue_id = address_of(&pool.pool);
        t.batch(&[(pool.faucet, 1 << 46), (venue_id, m.genesis_pool.as_ref().unwrap().pool_lamports)], vec![], &[]);

        // Fund 4 traders: crossing buyer, crossing seller, massive resting buy whale, massive resting sell whale.
        let mut traders: Vec<Trader> = (0..4).map(Trader::new).collect();
        for _ in 0..3 {
            let pays: Vec<_> = traders.iter_mut().map(|w| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) }).collect();
            assert!(t.batch(&[], pays, &[]).results.iter().all(Result::is_ok));
        }

        let usd = pool.shielded.asset;
        let (money_asset, goods_asset) = (amm::note_asset(NATIVE), amm::note_asset(usd));
        let key = pool.flow_key.as_ref().unwrap();
        let ladder = pool.ladder;
        let admit_st = AdmitStatement { venue: venue_id, money: money_asset, goods: goods_asset, ladder, most: FLOW_ADMIT_MAX_LOTS };
        let until = t.state.tip.slot + 6;

        let make_order = |t: &Two, w: &mut Trader, side: FlowSide, lots: u64, limit_tick: u8| -> (MempoolAction, KeeperFillCap, ShieldedRecordWire) {
            let sell = side == FlowSide::Sell;
            let gives = if sell { usd } else { NATIVE };
            let collateral_per_lot = ladder.collateral(side, limit_tick).unwrap();
            let amount = lots * collateral_per_lot;
            let fee_amt = if sell { 0 } else { lots * panzk_zkvm::solana_squared::flow_keeper::CLEARING_FEE };
            let owned = *w
                .notes(t, gives)
                .iter()
                .find(|o| o.note.amount >= amount + fee_amt)
                .expect("trader holds funded note");
            let (to, back, n) = (w.payee(), w.payee(), w.nonce);
            let spec = FlowOrderSpec { side, lot_qty: lots, limit_tick };
            let (paid, mut payout_rec) = amm::pay_to(&to, gives, amount, &[n; 32]).unwrap();
            let payee = FlowPayee { money_owner: paid.owner_root, goods_owner: paid.owner_root, salt: paid.salt };
            let cap = KeeperFillCap { venue_id, spec, collateral_per_lot, amount, owner: paid.owner_root, salt: [n ^ 0x33; 24], to: payee };
            let escrow = cap.escrow(&money_asset, &goods_asset);
            payout_rec.cm = escrow.commitment();
            let third = cap.third_output(&escrow, false).unwrap();
            let (change, kept) = amm::pay_to(&back, gives, owned.note.amount - amount - third.amount, &[n ^ 0x80; 32]).unwrap();
            let (ct, wit) = encrypt_flow_limit_order(key, venue_id, spec, collateral_per_lot, escrow, payee, &[n ^ 0x55; 32]).unwrap();
            let admit = prove_flow_admission(&admit_st, &cap, key, &ct, &wit.r_o[..], t.member.profile(), [n ^ 0x66; 32]).unwrap();
            let notes = t.state.notes.as_ref().unwrap();
            let spend = notes.escrow(&owned, [escrow, change, third], until, flow_ciphertext_digest(&ct.to_bytes()), t.member.profile(), [n; 32]).unwrap().spend;
            let action = MempoolAction::FlowCurveOrder {
                venue_id_hex: hex::encode(venue_id),
                until,
                spend_wire_hex: hex::encode(spend.to_bytes()),
                flow_ciphertext_wire_hex: hex::encode(ct.to_bytes()),
                flow_admit_hex: Some(hex::encode(admit.to_bytes())),
                payout: wired(&payout_rec),
                change: Some(wired(&kept)),
                keeper_cap_hex: None,
                admission_hex: None,
            };
            (action, cap, wired(&payout_rec))
        };

        // Crossing flow around tick 60 (10 lots buy at tick 80 vs 10 lots sell at tick 50),
        // PLUS two massive resting off-tick whale walls:
        // - BuyWhale: 60 lots resting way below p* at tick 12 (unfilled!)
        // - SellWhale: 80 lots resting way above p* at tick 118 (unfilled!)
        let (a0, cap0, rec0) = make_order(&t, &mut traders[0], FlowSide::Buy, 10, 80);
        let (a1, cap1, rec1) = make_order(&t, &mut traders[1], FlowSide::Sell, 10, 50);
        let (a2, cap2, rec2) = make_order(&t, &mut traders[2], FlowSide::Buy, 60, 12);
        let (a3, cap3, rec3) = make_order(&t, &mut traders[3], FlowSide::Sell, 80, 118);

        let cleared_batch = t.batch(&[], vec![a0, a1, a2, a3], &[]);
        assert!(cleared_batch.results.iter().all(Result::is_ok), "{:?}", cleared_batch.results);

        // Verify ZERO off-tick demand numbers in BOTH PublicPart and FlowClearedSummary!
        let pub_part = PublicPart::from_bytes(&cleared_batch.script.public).unwrap();
        assert!(pub_part.flow_shares_hex.is_empty(), "zero-leak mode must NEVER emit 256-tick flow_shares_hex");
        let cert_hex = pub_part.flow_clearing_hex.as_ref().expect("zero-leak cert present");
        let cert = ZeroLeakClearingCert::from_bytes(&hex::decode(cert_hex).unwrap()).unwrap();
        assert_eq!(cert.outcome.matched_lots, 10);
        assert!(cert.outcome.tick >= 50 && cert.outcome.tick <= 80, "clearing tick {}", cert.outcome.tick);

        // Bi-directional mode-isolation checks:
        // 1. Zero-leak network MUST refuse legacy 256-tick `flow_shares_hex`.
        let (sum, _) = sum_of(&t.member, &pub_part).unwrap().unwrap();
        let legacy_deal = FlowKeyDeal::deal_seeded([0x42; 32], 4, 3, 0, 0).unwrap();
        let legacy_shares: Vec<String> = legacy_deal.seat_secrets[1..]
            .iter()
            .map(|s| hex::encode(s.partial_decrypt(&sum, cleared_batch.header.seq).unwrap().to_bytes()))
            .collect();
        let downgrade = PublicPart { flow_clearing_hex: None, flow_shares_hex: legacy_shares.clone(), ..pub_part.clone() };
        assert!(t.member.opened_flow(&downgrade).is_none(), "zero-leak network must refuse legacy 256-tick flow_shares_hex");
        // 2. Simultaneous `flow_shares_hex` + `flow_clearing_hex` MUST be refused.
        let both = PublicPart { flow_shares_hex: legacy_shares.clone(), ..pub_part.clone() };
        assert!(t.member.opened_flow(&both).is_none(), "batch carrying both opening modes must be refused");
        // 3. Legacy network (`zero_leak_clearing == false`) MUST refuse `flow_clearing_hex` and accept v1 shares with exact `digest50_framed`.
        let mut legacy_manifest = made.manifest.clone();
        legacy_manifest.genesis_pool.as_mut().unwrap().zero_leak_clearing = false;
        let mut legacy_env = Env::new(&legacy_manifest, None, &dir.path().join("legacy-check")).unwrap();
        legacy_env.pool.as_mut().unwrap().flow_key = Some(legacy_deal.epoch_key.clone());
        assert!(legacy_env.opened_flow(&pub_part).is_none(), "legacy network must refuse flow_clearing_hex");
        let legacy_opened = legacy_env.opened_flow(&downgrade).expect("legacy network accepts legacy v1 shares");
        let legacy_demand = legacy_opened.demand_opt().expect("legacy mode carries curve");
        assert_eq!(
            legacy_opened.canonical_digest(),
            dsig_field::keccak::digest50_framed(b"solana-squared.opened-sum/v1", &[&legacy_demand.to_bytes(), legacy_opened.notes().as_flattened()]),
            "legacy v1 canonical_digest must match digest50_framed byte-for-byte"
        );

        let cleared = t.state.cleared.clone().expect("batch cleared");
        let summary = cleared.flow_curve.expect("flow summary");
        assert!(summary.buy_demand_by_tick.is_empty(), "summary must contain ZERO off-tick buy depth");
        assert!(summary.sell_supply_by_tick.is_empty(), "summary must contain ZERO off-tick sell depth");
        assert_eq!(summary.clearing_tick, cert.outcome.tick);
        assert_eq!(summary.matched_lots, 10);

        // Every owner (both crossing traders AND both massive resting whales) self-settles exact DRGPOOL5 notes!
        let clear = cert.outcome.candidates[0].clear;
        let scope = panzk_zkvm::solana_squared::shielded_note::scope(&t.member.inst, &pool.notes);
        let settle_terms = panzk_zkvm::solana_squared::flow_settle::SelfTerms {
            venue: venue_id,
            money: money_asset,
            goods: goods_asset,
            clear,
        };
        let binding = panzk_zkvm::solana_squared::shielded_note::flow_self_settle_binding(&scope);
        for (idx, (cap, rec)) in [(cap0, rec0), (cap1, rec1), (cap2, rec2), (cap3, rec3)].into_iter().enumerate() {
            let escrow_cm = cap.escrow(&money_asset, &goods_asset).commitment();
            let expected = cap.mint(&clear, &money_asset, &goods_asset).unwrap();
            if idx == 2 {
                assert_eq!((expected.money.amount, expected.goods.amount), (cap.amount, 0));
            } else if idx == 3 {
                assert_eq!((expected.money.amount, expected.goods.amount), (0, cap.amount));
            } else {
                assert!(expected.goods.amount > 0 || expected.money.amount > 0);
            }
            let (made_pair, amounts, proof) = prove_self_settle(&settle_terms, &cap, &binding, t.member.profile(), [idx as u8 + 1; 32]).unwrap();
            assert_eq!(made_pair[0], escrow_cm);
            assert_eq!(made_pair[1], expected.money.commitment());
            assert_eq!(made_pair[2], expected.goods.commitment());
            let mut money_record = rec.clone();
            money_record.commitment_hex = hex::encode(made_pair[1]);
            money_record.sealed_hex = Some(hex::encode(amounts[0]));
            let mut goods_record = rec;
            goods_record.commitment_hex = hex::encode(made_pair[2]);
            goods_record.sealed_hex = Some(hex::encode(amounts[1]));
            let settle_act = MempoolAction::FlowSelfSettle {
                escrow_cm_hex: hex::encode(escrow_cm),
                money_record,
                goods_record,
                proof_hex: hex::encode(proof.to_bytes()),
            };
            let settled = t.batch(&[], vec![settle_act], &[]);
            assert!(settled.results[0].is_ok(), "owner {idx} self-settle failed: {:?}", settled.results);
        }

        // Formal distinguisher / bijection check: in zero-fee mode (`reserve = false`), two batches
        // with identical `(p*, fill)` and wildly different off-tick whale walls (`100_000` / `250_000`
        // lots vs `1` / `2` lots at shifted ticks) produce BIT-FOR-BIT IDENTICAL MPC transcripts!
        let deal_1 = FlowKeyDeal::deal_seeded([0x51; 32], 4, 3, 0, 0).unwrap();
        let deal_2 = FlowKeyDeal::deal_seeded([0x51; 32], 4, 3, 0, 0).unwrap();
        let encrypt_agg = |specs: &[FlowOrderSpec]| {
            let mut acc = panzk_zkvm::solana_squared::flow_curve::FlowBatchAccumulator::new();
            for (i, &spec) in specs.iter().enumerate() {
                let col = ladder.collateral(spec.side, spec.limit_tick).unwrap();
                let payee = FlowPayee { money_owner: [i as u8; 32], goods_owner: [i as u8; 32], salt: [i as u8; 24] };
                let cap = KeeperFillCap { venue_id, spec, collateral_per_lot: col, amount: spec.lot_qty * col, owner: [i as u8; 32], salt: [i as u8; 24], to: payee };
                let (ct, _) = encrypt_flow_limit_order(&deal_1.epoch_key, venue_id, spec, col, cap.escrow(&money_asset, &goods_asset), payee, &[i as u8 + 9; 32]).unwrap();
                acc.push(&ct).unwrap();
            }
            acc.finish(specs.len() as u32).unwrap()
        };
        let agg_whales = encrypt_agg(&[
            FlowOrderSpec { side: FlowSide::Buy, limit_tick: 12, lot_qty: 100_000 },
            FlowOrderSpec { side: FlowSide::Sell, limit_tick: 118, lot_qty: 250_000 },
            FlowOrderSpec { side: FlowSide::Buy, limit_tick: 80, lot_qty: 10 },
            FlowOrderSpec { side: FlowSide::Sell, limit_tick: 50, lot_qty: 10 },
        ]);
        let agg_decoys = encrypt_agg(&[
            FlowOrderSpec { side: FlowSide::Buy, limit_tick: 30, lot_qty: 1 },
            FlowOrderSpec { side: FlowSide::Sell, limit_tick: 95, lot_qty: 2 },
            FlowOrderSpec { side: FlowSide::Buy, limit_tick: 120, lot_qty: 10 },
            FlowOrderSpec { side: FlowSide::Sell, limit_tick: 50, lot_qty: 10 },
        ]);
        let roster = [0u16, 1, 2];
        let (c1, t1, tape1) = run_zero_leak_clearing(&deal_1, &roster, &agg_whales, 99, &ladder, false, &[0xE1; 32]).unwrap();
        let (c2, _, _) = run_zero_leak_clearing(&FlowKeyDeal::deal_seeded([0x51; 32], 4, 3, 0, 0).unwrap(), &roster, &agg_decoys, 99, &ladder, false, &[0xE2; 32]).unwrap();
        assert_eq!(c1.outcome, c2.outcome);
        assert_eq!(c1.search_bits, c2.search_bits);
        assert_eq!(c1.outcome.fee_lots, None);
        let deal_retarget = FlowKeyDeal::deal_seeded([0x51; 32], 4, 3, 0, 0).unwrap();
        let tape_bijected = retarget_deal_for_transcript(
            &deal_retarget,
            &roster,
            &agg_decoys,
            99,
            &ladder,
            false,
            &t1,
            tape1.delta_mac,
            tape1.alpha_q1,
        )
        .unwrap();
        let (c2_same, t2_same) =
            run_zero_leak_clearing_with_tape(&deal_2, &roster, &agg_decoys, 99, &ladder, false, &[0xE3; 32], &tape_bijected).unwrap();
        assert_eq!(c2_same.outcome, c1.outcome);
        assert_eq!(t2_same, t1);
    }

    /// Dynamic committee sizing in `Seats` (`4 -> 7 -> 16 -> 28` crossing the 27-seat QAx boundary,
    /// and shrinking `7 -> 5`), preserving the 2-epoch lead (`the_next_roster_stands`), round-tripping
    /// through `DeskState::to_bytes`/`from_bytes`, giving passive keyless stake `0` active voting weight,
    /// and strictly refusing `Seats::rotation` whenever `<= 2/3` of total stake is key-ready.
    #[test]
    fn dynamic_seats_grow_4_to_28_qax_shrink_7_to_5_and_refuse_sub_two_thirds_ready() {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions {
            pool: false,
            custody: true,
            max_seqs: 4,
            first_epoch: Some(2),
            max_rounds: 1,
            ticket_bits: 0,
            tickets: 8,
            relays: Some(0),
            execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
            ..KeygenOptions::new(dir.path().join("net"))
        }).unwrap();
        let m = &made.manifest;
        let env = Env::new(m, None, &made.keys_dir).unwrap();
        let mut state = DeskState::genesis(&env, m).unwrap();

        let mk_holders = |from: u8, n: usize| -> (Vec<SigningKey>, Vec<crate::seats::Holder>) {
            let ks: Vec<_> = (0..n).map(|i| SigningKey::from_bytes(&[from.wrapping_add(i as u8); 32])).collect();
            let hs = ks.iter().enumerate().map(|(i, k)| crate::seats::Holder {
                key: k.verifying_key().to_bytes(),
                endpoint: format!("https://seat-{from}-{i}.example"),
            }).collect();
            (ks, hs)
        };

        // 1) Schedule epoch 2 (now=0 -> target=2): grow 4 -> 7 with unequal stakes + passive keyless stake.
        //    First verify a schedule whose active stake is <= 2/3 of total stake is refused immediately.
        let (ks7, hs7) = mk_holders(10, 7);
        let stakes7 = vec![20, 15, 15, 10, 10, 5, 5]; // sum = 80
        assert!(state.seats.schedule_roster(&env, 0, hs7.clone(), 2, stakes7.clone(), 40).is_err(), "80/120 = 2/3 must refuse");
        let r_e2 = state.seats.schedule_roster(&env, 0, hs7.clone(), 2, stakes7.clone(), 20).unwrap(); // 80/100 = 80% > 2/3
        assert_eq!((r_e2.epoch, r_e2.committee_size, r_e2.fault_bound, r_e2.quorum), (2, 7, 2, 5));
        // 2-epoch lead (`the_next_roster_stands`): epochs 0 and 1 stay 4 seats!
        assert_eq!((state.seats.roster(&env, 0).committee_size, state.seats.roster(&env, 1).committee_size), (4, 4));
        assert_eq!(state.seats.roster(&env, 2), r_e2);

        // 2) Schedule epoch 3 (now=1 -> target=3): grow 7 -> 16; epoch 4 (now=2 -> target=4): grow 16 -> 28 (> 27 QAx!).
        let (_ks16, hs16) = mk_holders(30, 16);
        let r_e3 = state.seats.schedule_roster(&env, 1, hs16, 5, vec![], 0).unwrap();
        assert_eq!((r_e3.epoch, r_e3.committee_size, r_e3.fault_bound, r_e3.quorum), (3, 16, 5, 11));
        assert!(r_e3.committee_size as usize <= dsig_solana_wire::bridge_vault::MAX_L1_ANCHOR_SEATS);

        let (_ks28, hs28) = mk_holders(60, 28);
        let r_e4 = state.seats.schedule_roster(&env, 2, hs28, 9, vec![], 0).unwrap();
        assert_eq!((r_e4.epoch, r_e4.committee_size, r_e4.fault_bound, r_e4.quorum), (4, 28, 9, 19));
        assert!(r_e4.committee_size as usize > dsig_solana_wire::bridge_vault::MAX_L1_ANCHOR_SEATS);

        // 3) Schedule epoch 5 (now=3 -> target=5): shrink 28 -> 7 -> 5!
        let (_ks5, hs5) = mk_holders(120, 5);
        let r_e5 = state.seats.schedule_roster(&env, 3, hs5, 1, vec![], 0).unwrap();
        assert_eq!((r_e5.epoch, r_e5.committee_size, r_e5.fault_bound, r_e5.quorum), (5, 5, 1, 4));

        // DeskState binary serialization preserves resized rosters, fault_bounds, and stakes verbatim!
        let restored = DeskState::from_bytes(&env, &state.to_bytes()).unwrap();
        assert_eq!(restored.seats, state.seats);
        assert_eq!(restored.seats.roster(&env, 4), r_e4);
        assert_eq!(restored.seats.roster(&env, 5), r_e5);

        // 4) Key-ready rotation gate at epoch 1 -> epoch 2 (closing batch seq = 5):
        //    Epoch 2 has active stakes [20, 15, 15, 10, 10, 5, 5] (sum 80) + passive keyless stake 20 (total 100).
        //    - Seats 0,1,2,3 register step keys -> ready = 20+15+15+10 = 60 <= 66.67 -> REFUSE rotation!
        let step_words = |indices: &[usize]| -> Vec<String> {
            indices.iter().map(|&i| {
                let k = [i as u64 + 100, 0, 0, 0];
                hex::encode(NextKey::sign(&ks7[i], &env.instance, 2, i as u32, &k).to_bytes())
            }).collect()
        };
        // Batch seq=2 is in epoch 1 (first=2, each=4 -> epoch 1 is 2..6, closing batch is seq=5).
        state.seats.take_steps(&env, 2, &step_words(&[0, 1, 2, 3]));
        assert_eq!(state.seats.key_ready_ok(&env, 2, |_| false), (false, 60, 100));
        assert!(state.seats.rotation(&env, 5).unwrap_err().contains("at most two thirds"));
        assert!(state.seats.quorum(&env, 2).is_none());

        //    - Seat 5 (stake 5) registers -> ready = 65 <= 66.67 -> STILL REFUSE!
        state.seats.take_steps(&env, 3, &step_words(&[5]));
        assert_eq!(state.seats.key_ready_ok(&env, 2, |_| false), (false, 65, 100));
        assert!(state.seats.rotation(&env, 5).is_err());

        //    - Seat 4 (stake 10) registers -> ready = 75 > 66.67 -> ROTATION SUCCEEDS!
        //      Passive keyless stake (20) + unready seat 6 (5) have 0 active voting weight!
        state.seats.take_steps(&env, 4, &step_words(&[4]));
        assert_eq!(state.seats.key_ready_ok(&env, 2, |_| false), (true, 75, 100));
        let q2 = state.seats.quorum(&env, 2).expect("valid active quorum for epoch 2");
        assert_eq!(q2.members.len(), 6, "unready seat 6 and passive stake get 0 active weight");
        let rot = state.seats.rotation(&env, 5).unwrap().expect("rotation at closing batch");
        assert_eq!(rot.committee, q2.root());
    }

    /// Independent review Finding #1: changing `f/q` without changing `N` (e.g. `(7,0,4) -> (7,2,5)`)
    /// must NOT take the `s.first` shortcut and install the old threshold `4`.
    #[test]
    fn same_size_fault_bound_change_preserves_the_new_quorum() {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions {
            committee_size: 7,
            fault_bound: 0,
            pool: false,
            custody: true,
            max_seqs: 4,
            first_epoch: Some(2),
            max_rounds: 1,
            ticket_bits: 0,
            tickets: 8,
            relays: Some(0),
            execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
            ..KeygenOptions::new(dir.path().join("net"))
        }).unwrap();
        let m = &made.manifest;
        let env = Env::new(m, None, &made.keys_dir).unwrap();
        let mut state = DeskState::genesis(&env, m).unwrap();
        assert_eq!((env.roster.committee_size, env.roster.fault_bound, env.roster.quorum), (7, 0, 4));
        assert_eq!(env.seated.as_ref().unwrap().first.threshold, 4);
        let ks7: Vec<_> = (0..7).map(|i| load_ed25519_signing_key(made.keys_dir.join(format!("committee-{i}.ed25519.key"))).unwrap()).collect();
        let hs7 = state.seats.holders(&env, 0);

        // Same 7 holders, raise fault bound 0 -> 2 so two_thirds_rule(7, 2) = 5 > s.first.threshold (4).
        let r2 = state.seats.schedule_roster(&env, 0, hs7, 2, vec![], 0).unwrap();
        assert_eq!((r2.committee_size, r2.fault_bound, r2.quorum), (7, 2, 5));
        assert_eq!(state.seats.roster(&env, 2).quorum, 5);

        // Only 4 of 7 keys ready (== s.first.threshold): must refuse rotation!
        let step_words = |indices: &[usize]| -> Vec<String> {
            indices.iter().map(|&i| {
                let k = [i as u64 + 200, 0, 0, 0];
                hex::encode(NextKey::sign(&ks7[i], &env.instance, 2, i as u32, &k).to_bytes())
            }).collect()
        };
        state.seats.take_steps(&env, 2, &step_words(&[0, 1, 2, 3]));
        assert_eq!(state.seats.key_ready_ok(&env, 2, |_| false), (false, 4, 7));
        assert!(state.seats.quorum(&env, 2).is_none());
        assert!(state.seats.rotation(&env, 5).is_err());

        // 5 of 7 ready: quorum threshold MUST be 5 (not 4 from s.first)!
        state.seats.take_steps(&env, 3, &step_words(&[4]));
        assert_eq!(state.seats.key_ready_ok(&env, 2, |_| false), (true, 5, 7));
        let q = state.seats.quorum(&env, 2).unwrap();
        assert_eq!((q.members.len(), q.threshold), (5, 5));
        assert_eq!(state.seats.rotation(&env, 5).unwrap().unwrap().committee, q.root());
    }

    /// Independent review Finding #2: a resized, partially key-ready equal-weight committee
    /// honors `max(roster.quorum, 2*N/3 + 1)` and never lowers the threshold below `roster.quorum`
    /// or installs a `<= 2/3` threshold.
    #[test]
    fn resized_equal_weight_committee_does_not_lower_the_roster_quorum() {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions {
            pool: false,
            custody: true,
            max_seqs: 4,
            first_epoch: Some(2),
            max_rounds: 1,
            ticket_bits: 0,
            tickets: 8,
            relays: Some(0),
            execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
            ..KeygenOptions::new(dir.path().join("net"))
        }).unwrap();
        let m = &made.manifest;
        let env = Env::new(m, None, &made.keys_dir).unwrap();
        let mut state = DeskState::genesis(&env, m).unwrap();

        // 1) Grow 4 -> 8 with f=2 (two_thirds_rule(8, 2) = 6):
        let ks8: Vec<_> = (0..8).map(|i| SigningKey::from_bytes(&[40 + i as u8; 32])).collect();
        let hs8: Vec<_> = ks8.iter().enumerate().map(|(i, k)| crate::seats::Holder {
            key: k.verifying_key().to_bytes(),
            endpoint: format!("https://seat8-{i}.example"),
        }).collect();
        let r2 = state.seats.schedule_roster(&env, 0, hs8, 2, vec![], 0).unwrap();
        assert_eq!((r2.committee_size, r2.fault_bound, r2.quorum), (8, 2, 6));

        let step_words = |epoch: u64, ks: &[SigningKey], base: u64, indices: &[usize]| -> Vec<String> {
            indices.iter().map(|&i| {
                let k = [i as u64 + base, 0, 0, 0];
                hex::encode(NextKey::sign(&ks[i], &env.instance, epoch, i as u32, &k).to_bytes())
            }).collect()
        };
        // 5 of 8 ready (< 6): must refuse!
        state.seats.take_steps(&env, 2, &step_words(2, &ks8, 300, &[0, 1, 2, 3, 4]));
        assert_eq!(state.seats.key_ready_ok(&env, 2, |_| false), (false, 5, 8));
        assert!(state.seats.quorum(&env, 2).is_none());
        assert!(state.seats.rotation(&env, 5).is_err());

        // 6 of 8 ready (partial: seats 6 & 7 unready -> 0 active weight): installs 6 active seats with threshold 6 == r2.quorum!
        state.seats.take_steps(&env, 3, &step_words(2, &ks8, 300, &[5]));
        assert_eq!(state.seats.key_ready_ok(&env, 2, |_| false), (true, 6, 8));
        let q2 = state.seats.quorum(&env, 2).unwrap();
        assert_eq!((q2.members.len(), q2.threshold), (6, 6));
        assert_eq!(state.seats.rotation(&env, 5).unwrap().unwrap().committee, q2.root());

        // 2) Also verify (7, 0, 4) where two_thirds_rule(7,0)=4 < 2*7/3+1=5:
        //    4 ready is <= 2/3 so refused; 5 ready installs threshold 5 = max(roster.quorum, 2*7/3+1)!
        let ks7: Vec<_> = (0..7).map(|i| SigningKey::from_bytes(&[70 + i as u8; 32])).collect();
        let hs7: Vec<_> = ks7.iter().enumerate().map(|(i, k)| crate::seats::Holder {
            key: k.verifying_key().to_bytes(),
            endpoint: format!("https://seat7-{i}.example"),
        }).collect();
        let r3 = state.seats.schedule_roster(&env, 1, hs7, 0, vec![], 0).unwrap();
        assert_eq!((r3.committee_size, r3.fault_bound, r3.quorum), (7, 0, 4));
        state.seats.take_steps(&env, 6, &step_words(3, &ks7, 400, &[0, 1, 2, 3]));
        assert_eq!(state.seats.key_ready_ok(&env, 3, |_| false), (false, 4, 7));
        assert!(state.seats.quorum(&env, 3).is_none());
        state.seats.take_steps(&env, 7, &step_words(3, &ks7, 400, &[4]));
        assert_eq!(state.seats.key_ready_ok(&env, 3, |_| false), (true, 5, 7));
        let q3 = state.seats.quorum(&env, 3).unwrap();
        assert_eq!((q3.members.len(), q3.threshold), (5, 5));
        assert_eq!(state.seats.rotation(&env, 9).unwrap().unwrap().committee, q3.root());
    }
}
