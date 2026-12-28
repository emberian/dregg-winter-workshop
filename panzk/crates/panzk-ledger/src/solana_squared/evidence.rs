// SPDX-License-Identifier: AGPL-3.0-or-later
//! The verifiers [`State::apply`](super::State::apply) calls ([`Verifier`], Lean `Backend`).
//!
//! **Solana transactions** ([`SolanaProof`]): a legacy message, its signatures and the accounts it
//! names as they were. The receiver walks the message itself ([`walk`]): the fee, then each
//! instruction, by a conservation step of a built-in program (`solana_slot::partial_zk`, all steps of
//! the transaction under one proof) or by a proved run of deployed bytecode with what it invokes
//! (`sbpf_zk_exec::cpi`). The accounts after are what the walk leaves, so nothing about them is taken
//! from the prover. A network of `solana-squared-node` sends no such proof: each member of its committee gets the message with the accounts as they
//! were, and runs the programs again itself ([`SolanaProof::run`]). An account the message names must be among the action's writes, changed or not:
//! that is how its state before is known to be the ledger's.
//!
//! An account that is a verifier key's cannot sign. A message moves lamports out of one all the same
//! when the action has a leg of that account, whose proof names the transaction, and what the message
//! moves in and out of it must be the leg's lamports. Tokens in a leg are refused here: only an action
//! of legs alone moves them.
//!
//! **Proofs under an account's key** ([`VkDesc`]): the key's digest is of one of
//! * a signature key: its holder may put anything in the commitment;
//! * a program with a circuit admitted for it (`vk_registry`) and an owner's signature key. The
//!   commitment holds a 64-bit state ([`cell_commitment`]), a leg is a proof that the program takes the
//!   old state to the new one, and the owner signs what the leg states;
//! * a treasury's circuit, admitted for its floor ([`vault`]), and an owner's signature key. The commitment holds the count of
//!   lamports released, and what a leg moves out is what it adds to the count;
//! * an instance of SolanaSquared, by its code ([`Chain::code`]). Which instance of that code it is, its account says ([`child_id`]). The commitment is its
//!   state, a leg is a batch of it ([`InstanceProof`]), and the lamports the leg moves are the change
//!   of the child's vault. The parent's message must pay the child's exits to the accounts they name,
//!   and its deposits are the ones the child took in. The parent runs the child's actions again;
//! * an instance whose batches are one proof ([`StepChain::code`], [`step`](super::step)). The leg is a
//!   [`StepProof`], held to the same lamports, deposits and exits. The parent sees none of the child's
//!   actions, and checks a proof whose size does not follow their number. It does not publish the
//!   child's data either: whoever holds an account there needs the child's operator, or its own copy, to
//!   learn the ledger's siblings. What the batch leaves to be checked ([`step::claims`]) comes beside it: the parent checks
//!   each, and so takes a child whose accounts are Solana's or under any key here;
//! * a post-quantum wallet's keyset ([`Keyset`], [`pq_wallet`]): a leg is signed by a quorum of its
//!   ML-DSA-65 devices, with the signatures in the leg ([`Proof::PqSigned`]) or left to one proof of the
//!   whole batch ([`Proof::PqStripped`], [`pq_wallet::Aggregate`]);
//! * a policy of guardians over devices ([`guarded_wallet`](super::guarded_wallet)): a leg shows the wallet's state and one move
//!   of it, signed by a quorum of the devices in force, or by releases of the guardians when it replaces them;
//! * the wallets' book ([`wallet_book`](super::wallet_book)), in a step ledger: the same machine, and the policy is in the commitment beside the state, so that one key serves every wallet and a proof of the book
//!   shows a leg to L1;
//! * a house's owner and authors ([`home`](super::home)), in a step ledger: a leg shows the house and its calls, whose callers' accounts sign
//!   the transaction, or posts that their authors signed;
//! * a payment channel's terms ([`payword`](super::payword)): the commitment counts the ticks settled, and one leg settles any
//!   number of them by one string of the payer's hash chain;
//! * a gate's three circuits ([`gate`]): the commitment is a withdrawal, and a leg is a proof of one move of the gate
//!   machine. Nobody signs: the circuit that pays says to whom, by the transaction's digest;
//! * a gate of many withdrawals under a language model ([`qwen_gate`]): a leg shows the gate's state and one move of the
//!   machine, with a receipt of the model, a quorum's signatures or neither, as the move asks;
//! * the terms of an account whose verifier can be replaced ([`agile`](super::agile)), in a step ledger: the commitment is of the verifier in force and
//!   the root of its state, and a leg is a proof that this verifier takes, or puts another in force on two `.zolean` proofs;
//! * the terms of a contract that pays whoever makes its circuit cheaper ([`bounty`](super::bounty)): the commitment is of its circuit,
//!   its principal and its bounty, and a leg funds it, pays by the circuit's wires, or puts a cheaper one in force on a `.zolean` proof;
//! * an agent's terms ([`agent`](super::agent)), in a step ledger: the commitment is of its mind, its letters and its money, and a leg is one of its moves,
//!   which nobody signs and every receiver makes;
//! * what a party gives in a step across instances, and the book in which an instance records its word for others ([`atomic`](super::atomic));
//! * a pool's terms ([`fission`]), in a step ledger: one leg is a proof of all the orders a transaction brings to the pool. The
//!   legs of the orders' owners ([`Proof::Filled`]) show their signed orders, and the orders are the proof's;
//! * the shape of the proofs of such a pool's orders and its terms ([`fission_child`]), in a step ledger: the proof of the batch takes this one in, and that of the owners' legs, whose
//!   orders are signed with one-time keys ([`Proof::Ordered`]). So it settles where no committee's word is taken;
//! * a concentrated-liquidity pool's terms ([`fission_clmm`](super::fission_clmm)) or an order book's, with its ring of makers
//!   ([`fission_lob`](super::fission_lob)), in the same way: an order for either may have a price limit ([`Proof::Limited`]), and a leg of
//!   a maker's account shows its signed quote ([`Proof::LobMaker`]);
//! * a shielded account's asset and pool ([`shielded_amm`](super::shielded_amm)), in a step ledger: the commitment is of its notes,
//!   and a leg makes notes, spends them, or trades many owners' notes with the public pool by one order;
//! * a child ledger under keys ([`step::child`](super::step::child)), in a step ledger: a leg is a proof of its batch that L1 checks itself, so it settles where no
//!   committee's word is taken, and so do its own children in it.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use dsig_binfield::BinZkProfile;
use dsig_field::rng::XofRng;
use dsig_slab::SlabCircuitProof;
use dsig_slab::slab_circuit::LoadedSlabCircuit;

use super::agent::{self, AgentLeg};
use super::atomic::panel::PanelLeg;
use super::atomic::{self, BookLeg, LaneKey, LaneLeg};
use super::autopoietic_venue::{AutopoieticLeg, VenueKey};
use super::basket_market::{MarketKey, MarketLeg, Store};
use super::batch::{BatchProof, receive};
use super::certified::Weights;
use super::collection::{CollectionKey, CollectionLeg};
use super::agile::{self, AgileLeg, First, Statements};
use super::bounty::{BountyLeg, KernelLeg, KernelTerms, Ratchets, Terms};
use super::slbc_upgrade::{FloorLeg, FloorTerms};
use super::dark_ladder::{DarkLadderKey, DarkLadderLeg};
use super::evm_vk_account::{self, EvmAccountLeg};
use super::fission::{self, Filled, Limited, PoolKey, PoolLeg};
use super::fission_child::{self, ProvedPool};
use super::fission_clmm::ClmmKey;
use super::fission_clmm::ranges::{OrdersLeg, RangeLeg};
use super::fission_lob::{LobKey, LobLeg, MakerFilled};
use super::gate::{self, GateProof};
use super::guarded_wallet::{Move as WalletMove, Policy, WalletLeg};
use super::home::{HouseKey, HouseLeg};
use super::operator::signed_by;
use super::partition_market::{self, MarketKey as PartitionKey};
use super::payword::{Channel, PayLeg};
use super::pq_wallet::{self, DeviceKeys, Keyset, Proven, SigClaim, SignedApproval, StrippedApproval};
use super::qwen_gate::{self, GateKey, GateLeg, Opening, Screens};
use super::scoring_dealer::{DealerKey, ScoringDealerLeg};
use super::note_box::NoteBox;
use super::reverse_order::ReverseLeg;
use super::shielded_amm::{HidingKey, HidingLeg, ShieldedKey, ShieldedLeg, hiding::HidingAccounts};
use super::shielded_dispatch::{CellKey, CellLeg};
use super::step::claims::{ClaimBundle, discharge};
use super::step::child::{self, ChildLeg};
use super::step::{self, BatchZk, Root};
use super::vault::{self, Checker, FloorRegistry, VaultProof};
use super::wallet_book::Shown;
use super::{Account, Asset, Backend, Delta, Deposit, Digest, Key, LegStatement, NATIVE, SvmStatement, solana_key};
use crate::bushel_host::digest50;
use dsig_solana_wire::bridge_vault::{Call, call_digest, message_salt, message_signers};
use dsig_solana_wire::claim_run::dg;
use dsig_solana_wire::crossing::{SEND_TOKEN, SIGNER_SEED, System, TAKE, content, ends, kept, may_own, per_byte, signing, stays_token};
use dsig_solana_wire::ledger_run::{ACCOUNT, CALL, Crossing, VALUE, bytes};
use crate::sbpf_zk_exec::cpi::{self, Instr, InstrAccount, Programs, RunProof, Txn};
use crate::solana_slot::account_proof::AccountInfoSnapshot;
use crate::solana_slot::partial_zk::{
    Act, BatchedConservationZkProof, DecodedTokenAccount, HeldAccounts, Known, ParsedSolanaMessage, Ports, Running,
    SPL_TOKEN_PROGRAM_ID, SYSTEM_PROGRAM_ID, TOKEN_2022_PROGRAM_ID, advance, check_conservation_steps, instruction_act, parse_solana_message,
    prove_batched_conservation_zk, step_ports, transaction_fee, verify_batched_conservation_zk,
};
use crate::vk_registry::AdmittedVkRegistry;

pub use panzk_sequencing::solana_squared::evidence::Address;

/// The kernel's own program: deposits into a child instance and exits to the one above.
pub const BRIDGE_PROGRAM: Address = *b"SolanaSquared bridge program v1.";

/// Compute units an instruction of a transaction may use.
pub const INSTRUCTION_UNITS: u64 = 200_000;

/// The digest a transaction is done under.
pub fn tx_digest(message: &[u8]) -> Digest {
    digest50(b"solana-squared.tx/v1", &[message])
}

/// The configuration of an instance.
#[derive(Clone, Debug)]
pub struct Chain {
    /// Tells apart instances with one configuration: the L1 vault's address, or for a child [`child_id`].
    pub id: Digest,
    /// The mints whose tokens the ledger knows, by the asset id each was registered with.
    pub assets: BTreeMap<Address, Asset>,
    /// Assets that come from above. Lamports always do.
    pub bridged: BTreeSet<Asset>,
    pub programs: Programs,
    pub profile: BinZkProfile,
}

/// The identity of the child whose account is at `key` of the instance `parent` (Lean `childOf`). An account's address is of its key, so its key cannot name it
/// (Lean `tooth_a_key_that_names_its_account`): a key names a child's code, and the account it is on says which child of that code it is. No two accounts are one child, here or under
/// another parent, so what an owner signs in one is good in no other.
pub fn child_id(parent: &Root, key: &Key) -> Digest {
    step::wide(&step::chain(&[*parent, step::short(key), [13, 0, 0, 0]]))
}

impl Chain {
    pub fn digest(&self) -> Digest {
        self.named(b"solana-squared.chain/v1", &self.id)
    }

    /// All of the configuration but which instance it is: what the key of a child's account names.
    pub fn code(&self) -> Digest {
        self.named(b"solana-squared.chain-code/v1", &[])
    }

    /// The identity of a child of this instance, by its account here.
    pub fn child_id(&self, key: &Key) -> Digest {
        child_id(&step::short(&self.digest()), key)
    }

    fn named(&self, what: &[u8], id: &[u8]) -> Digest {
        let [assets, bridged, programs, token, profile, rent] = &self.parts();
        digest50(what, &[id, assets, bridged, programs, token, profile, rent])
    }

    /// The same instance with `here` beside its own programs, which were deployed on it ([`super::deployed`]). Its name stays: what shows them is the root of its state.
    pub fn with_deployed(&self, here: impl Iterator<Item = (Address, cpi::Program)>) -> Self {
        let mut c = self.clone();
        c.programs.deployed.retain(|p| !p.1.is_native());
        c.programs.deployed.extend(here.filter(|p| p.1.is_native()));
        c.programs.reserved.native = Arc::new(c.programs.deployed.iter().filter(|p| p.1.is_native()).map(|p| p.0).collect());
        c
    }

    /// Whether the program at `k` was deployed on this instance.
    pub fn is_deployed_here(&self, k: &Address) -> bool {
        self.programs.reserved.native.contains(k)
    }

    /// The text whose digest the chain's name is.
    pub(crate) fn name_text(&self) -> Vec<u8> {
        let parts = self.parts();
        let framed = [&b"solana-squared.chain/v1"[..], &self.id].into_iter().chain(parts.iter().map(Vec::as_slice));
        framed.flat_map(|p| [&(p.len() as u64).to_le_bytes()[..], p].concat()).collect()
    }

    /// What its digests are of but which instance it is: the assets, those that are bridged, the digest of each program, the token program, the profile, the rent.
    pub(crate) fn parts(&self) -> [Vec<u8>; 6] {
        let assets: Vec<u8> = self.assets.iter().flat_map(|(k, a)| [&k[..], &a.to_le_bytes()].concat()).collect();
        let bridged: Vec<u8> = self.bridged.iter().flat_map(|a| a.to_le_bytes()).collect();
        let programs: Vec<u8> = self
            .programs
            .deployed
            .iter()
            .filter(|p| !p.1.is_native())
            .flat_map(|(k, p)| step::sbpf_evidence_book::ProgramEntry::of(p).digest(k))
            .collect();
        [assets, bridged, programs, self.programs.token.to_vec(), vec![self.profile.id()], self.programs.rent.to_vec()]
    }

    /// What a message for this instance has in place of a recent blockhash: 24 bytes of the instance's
    /// digest, and a number the sender picks so that two equal transfers are two transactions.
    pub fn lifetime(&self, nonce: u64) -> [u8; 32] {
        let mut l = [0; 32];
        l[..24].copy_from_slice(&self.digest()[..24]);
        l[24..].copy_from_slice(&nonce.to_le_bytes());
        l
    }

    /// The digest of an account of the System program without data.
    pub fn empty_account(&self) -> Digest {
        account_digest(&SYSTEM_PROGRAM_ID, false, &[])
    }

    /// Whether `message` was written for this instance: a transaction of another, or of Solana, does
    /// not run here.
    pub fn names(&self, message: &[u8]) -> bool {
        let Ok(msg) = parse(message) else { return false };
        let n = msg.static_keys.len();
        let at = if n < 0x80 { 4 } else { 5 } + 32 * n;
        message.get(at..at + 24) == Some(&self.digest()[..24])
    }

    pub fn is_bridged(&self, a: Asset) -> bool {
        a == NATIVE || self.bridged.contains(&a)
    }

    /// The asset a mint at `k` was registered with.
    pub fn asset_of(&self, k: &Key) -> Option<Asset> {
        let (address, pad) = k.split_first_chunk::<32>()?;
        if pad.iter().any(|&b| b != 0) { None } else { self.assets.get(address).copied() }
    }

    /// The account of the ledger a Solana account is. The digest of a token account or a mint leaves out
    /// the amount, which the ledger has beside it and a deposit changes.
    pub fn account_of(&self, a: &AccountInfoSnapshot) -> Result<Account, String> {
        read_account(a, &|mint| self.assets.get(mint).copied())
    }
}

fn account_digest(owner: &Address, executable: bool, data: &[u8]) -> Digest {
    digest50(b"solana-squared.account/v1", &[owner, &[executable as u8], data])
}

/// The account of a ledger that a Solana account is, `asset` being the ids of mints.
fn read_account(a: &AccountInfoSnapshot, asset: &dyn Fn(&Address) -> Option<Asset>) -> Result<Account, String> {
    let digest = |amount: std::ops::Range<usize>| {
        let mut d = a.data.clone();
        d[amount].fill(0);
        account_digest(&a.owner, a.executable, &d)
    };
    let lamports = a.lamports;
    if a.owner != SPL_TOKEN_PROGRAM_ID && a.owner != TOKEN_2022_PROGRAM_ID {
        return Ok(Account::Svm { lamports, token: None, data: digest(0..0) });
    }
    let registered = |mint: &Address| asset(mint).ok_or("a mint nobody registered");
    let kind = if a.data.len() == 82 { 1 } else { *a.data.get(165).unwrap_or(&2) };
    if kind == 1 {
        let supply = u64::from_le_bytes(a.data[36..44].try_into().expect("8 bytes"));
        return Ok(Account::Mint { lamports, asset: registered(&a.pubkey)?, supply, data: digest(36..44) });
    }
    let t = DecodedTokenAccount::decode(a)?;
    // A fee withheld in an account is the mint's to collect; the ledger has no place for it.
    if t.withheld_amount != 0 {
        return Err("a token account with withheld fees".into());
    }
    if t.state == 0 || t.is_native {
        return Ok(Account::Svm { lamports, token: None, data: digest(0..0) });
    }
    Ok(Account::Svm { lamports, token: Some((registered(&t.mint)?, t.balance)), data: digest(64..72) })
}

/// The account of a step ledger that a Solana account is: its digest in 32 bytes, and each mint's asset the one of its
/// entry ([`step::asset_of`]). Whether a mint is registered the ledger's program checks.
pub fn step_account(a: &AccountInfoSnapshot) -> Result<Account, String> {
    let mut read = read_account(a, &|mint| Some(step::asset_of(&step::short(&solana_key(mint)))))?;
    if let Account::Svm { data, .. } | Account::Mint { data, .. } = &mut read {
        *data = step::wide(&step::short(data));
    }
    Ok(read)
}

/// The digest that a step ledger keeps of the owner and the data of an account that was made in it.
pub fn born(owner: &Address, data: &[u8]) -> Root {
    step::short(&account_digest(owner, false, data))
}

/// The numbers of the accounts that came down from the layer above, by address ([`dsig_solana_wire::crossing`]). The ledger's digest of such an
/// account has its number.
pub type Marks = BTreeMap<Address, u64>;

/// What a transaction is given besides the accounts it names: the numbers of those that came down, and the owner and the data of those that come back up from an
/// instance below in it, by address. The message has the digest of the two, or the ledger has.
#[derive(Clone, Debug, Default)]
pub struct Aside {
    pub marks: Marks,
    pub brought: BTreeMap<Address, (Address, Vec<u8>)>,
}

impl From<Marks> for Aside {
    fn from(marks: Marks) -> Self {
        Aside { marks, brought: BTreeMap::new() }
    }
}

/// The account of a step ledger that a Solana account is, given the numbers of those that came down.
pub fn step_account_of(a: &AccountInfoSnapshot, marks: &Marks) -> Result<Account, String> {
    let Some(mark) = marks.get(&a.pubkey) else { return step_account(a) };
    if a.executable {
        return Err("a program that came down".into());
    }
    Ok(Account::Svm { lamports: a.lamports, token: None, data: step::wide(&dsig_solana_wire::crossing::marked(*mark, &a.owner, &a.data)) })
}

/// What an account's key is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VkDesc {
    Signer(Address),
    Program { prog: Digest, circuit: Digest, owner: Address },
    /// A treasury's, whose circuit is admitted for `floor`.
    Vault { floor: Digest, circuit: Digest, owner: Address },
    /// A child, by its [`Chain::code`].
    Instance(Digest),
    /// A child whose batches are one proof, by its [`StepChain::code`].
    Step(Digest),
    PqWallet(Keyset),
    GuardedWallet(Policy),
    /// The immutable ledger key derived by the wallet charter.
    WalletAuthority(Digest),
    /// The wallets' book, by the digest of its sealed key. Who the devices are is in the account's commitment ([`wallet_book`](super::wallet_book)).
    WalletBook(Address),
    House(HouseKey),
    PayWord(Channel),
    /// A market whose legs divide one hoard.
    Partition(Box<PartitionKey>),
    /// A cell where providers serve a demand together.
    Dispatch(Box<CellKey>),
    /// An agent's key names its terms. Admission also shows the mind it begins with. Where proofs show its moves, the key is a bound one that names their shape too ([`agent::book::key`]).
    Agent(agent::Terms, agent::Mind, Option<Root>),
    BasketMarket(Box<MarketKey>),
    /// What a market of baskets holds of one good.
    BasketStore(Store),
    Gate,
    QwenGate(GateKey),
    FissionedPool(PoolKey),
    FissionedClmm(ClmmKey),
    FissionedOrderbook(LobKey),
    Shielded(ShieldedKey),
    HidingShielded(HidingKey),
    /// An account whose lamports go into one note and nowhere else.
    NoteBox,
    /// An order whose lamports are for a payment on an EVM chain. Its terms are in the account's commitment.
    ReverseOrder,
    Collection(CollectionKey),
    /// A child ledger under keys, whose batches L1 checks by their own proofs.
    Child(child::Code),
    /// What a party gives in a step across instances.
    Lane(LaneKey),
    /// What the instance records for others.
    Book,
    /// A contract that pays whoever makes its circuit cheaper.
    Bounty(Terms),
    /// A contract that pays whoever supercompiles its `(SLBC, SLRN)` 64-bit word kernel.
    KernelBounty(KernelTerms),
    /// A contract whose kernel may be replaced by one that keeps its floor for less.
    KernelFloor(Box<FloorTerms>),
    /// A keyless Q62 hull-projected `ScoringDealer` quoting for a claims market.
    ScoringDealer(DealerKey),
    /// A keyless reversible min-plus tap-out `DarkLadder` liquidity vault.
    DarkLadder(DarkLadderKey),
    /// A venue that notes hold shares of, and that pays for what it depends on.
    AutopoieticVenue(Box<VenueKey>),
    /// An account whose state is an Ethereum token MPT root (`evm_vk_account::Terms`), settled
    /// by the proof of a batch's circuit or by the nodes of its tries.
    EvmAccount(Box<evm_vk_account::Terms>),
    /// An account whose verifier can be replaced.
    Agile(Box<agile::Terms>),
}

impl VkDesc {
    pub fn digest(&self) -> Digest {
        match self {
            VkDesc::Signer(pk) => digest50(b"solana-squared.vk.signer/v1", &[pk]),
            VkDesc::Program { prog, circuit, owner } => digest50(b"solana-squared.vk.program/v1", &[prog, circuit, owner]),
            VkDesc::Vault { floor, circuit, owner } => digest50(b"solana-squared.vk.vault/v1", &[floor, circuit, owner]),
            VkDesc::Instance(chain) => digest50(b"solana-squared.vk.instance/v1", &[chain]),
            VkDesc::Step(chain) => digest50(b"solana-squared.vk.step/v1", &[chain]),
            VkDesc::PqWallet(keyset) => keyset.digest(),
            VkDesc::GuardedWallet(policy) => policy.digest(),
            VkDesc::WalletAuthority(key) => *key,
            VkDesc::WalletBook(key) => step::wide(&dsig_solana_wire::claim_run::book_vk(key)),
            VkDesc::House(key) => key.digest(),
            VkDesc::PayWord(channel) => channel.digest(),
            VkDesc::Partition(key) => key.digest(),
            VkDesc::Dispatch(key) => key.digest(),
            VkDesc::Agent(terms, _, shape) => agent_vk(terms, *shape),
            VkDesc::BasketMarket(key) => key.digest(),
            VkDesc::BasketStore(key) => key.digest(),
            VkDesc::Gate => gate::key_digest(),
            VkDesc::QwenGate(key) => key.digest(),
            VkDesc::FissionedPool(key) => key.digest(),
            VkDesc::FissionedClmm(key) => key.digest(),
            VkDesc::FissionedOrderbook(key) => key.digest(),
            VkDesc::Shielded(key) => key.digest(),
            VkDesc::HidingShielded(key) => key.digest(),
            VkDesc::NoteBox => super::note_box::note_box_digest(),
            VkDesc::ReverseOrder => super::reverse_order::reverse_order_digest(),
            VkDesc::Collection(key) => key.digest(),
            VkDesc::Child(code) => code.digest(),
            VkDesc::Lane(key) => key.digest(),
            VkDesc::Book => atomic::book::key_digest(),
            VkDesc::Bounty(terms) => terms.digest(),
            VkDesc::KernelBounty(terms) => terms.digest(),
            VkDesc::KernelFloor(terms) => terms.digest(),
            VkDesc::ScoringDealer(key) => key.digest(),
            VkDesc::DarkLadder(key) => key.digest(),
            VkDesc::AutopoieticVenue(key) => key.digest(),
            VkDesc::EvmAccount(terms) => terms.vk(),
            VkDesc::Agile(terms) => terms.digest(),
        }
    }

    /// Whose Ed25519 signature gives the account another key. An instance has nobody; a wallet's
    /// devices sign together ([`Proof::PqSigned`]).
    fn authority(&self) -> Option<&Address> {
        match self {
            VkDesc::Signer(pk) | VkDesc::Program { owner: pk, .. } | VkDesc::Vault { owner: pk, .. } => Some(pk),
            VkDesc::Instance(_)
            | VkDesc::Step(_)
            | VkDesc::PqWallet(_)
            | VkDesc::GuardedWallet(_)
            | VkDesc::WalletAuthority(_)
            | VkDesc::WalletBook(_)
            | VkDesc::House(_)
            | VkDesc::PayWord(_)
            | VkDesc::Partition(_)
            | VkDesc::Dispatch(_)
            | VkDesc::Agent(..)
            | VkDesc::BasketMarket(_)
            | VkDesc::BasketStore(_)
            | VkDesc::Gate
            | VkDesc::QwenGate(_)
            | VkDesc::FissionedPool(_)
            | VkDesc::FissionedClmm(_)
            | VkDesc::FissionedOrderbook(_)
            | VkDesc::Shielded(_)
            | VkDesc::HidingShielded(_)
            | VkDesc::NoteBox
            | VkDesc::ReverseOrder
            | VkDesc::Collection(_)
            | VkDesc::Lane(_)
            | VkDesc::Book
            | VkDesc::Child(_)
            | VkDesc::Bounty(_)
            | VkDesc::KernelBounty(_)
            | VkDesc::KernelFloor(_)
            | VkDesc::ScoringDealer(_)
            | VkDesc::DarkLadder(_)
            | VkDesc::AutopoieticVenue(_)
            | VkDesc::EvmAccount(_)
            | VkDesc::Agile(_) => None,
        }
    }
}

/// The commitment of a program account in state `v`.
pub fn cell_commitment(v: u64) -> Digest {
    digest50(b"solana-squared.cell/v1", &[&v.to_le_bytes()])
}

/// The transaction that gives an account the key `next`, which its present authority signs. The kernel makes it
/// of what the upgrade does ([`super::Rules::handover_tx`]), so none uses up the digest of anybody's transaction.
pub fn handover_tx(chain: &Digest, key: &Key, nonce: u64, next: &Digest) -> Digest {
    digest50(b"solana-squared.handover/v1", &[chain, key, &nonce.to_le_bytes(), next])
}

/// The address of an account that is made ([`super::Rules::home`]): 32 bytes, as those of Solana's accounts are, so that a deposit can name it.
pub fn home(vk: &Digest, floor: Option<&Digest>, commitment: &Digest, number: u64) -> Key {
    let of = digest50(b"solana-squared.home/v1", &[vk, floor.map_or(&[], |f| &f[..]), commitment, &number.to_le_bytes()]);
    solana_key(of[..32].try_into().expect("32 bytes"))
}

/// A single posting of collateral. The node binds `cover` to the payer, position,
/// markets and checked certificate. The initial credit and the one release
/// have distinct commitments and nonces. Only the whole transaction can
/// establish a release (see `step::claims::stripped`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PolytopeEscrow {
    pub cover: Root,
    pub posted: u64,
}

impl PolytopeEscrow {
    pub fn vk(&self) -> Root {
        step::short(&digest50(b"solana-squared.vk.polytope-escrow/v1", &[]))
    }

    pub fn commitment(&self) -> Root {
        step::short(&digest50(b"solana-squared.polytope-escrow/v1", &[&step::wide(&self.cover), &self.posted.to_le_bytes()]))
    }

    pub fn address(&self) -> Root {
        step::home_of(&self.vk(), None, &self.commitment(), 0)
    }

    pub fn closed(&self, paid: super::polytope_margin::Settlement, extra: u64) -> Root {
        step::short(&digest50(b"solana-squared.polytope-closed/v1", &[
            &step::wide(&self.commitment()), &paid.liability_owed.to_le_bytes(), &paid.excess_collateral_refund.to_le_bytes(), &extra.to_le_bytes(),
        ]))
    }

    fn check(&self, st: &LegStatement) -> Result<(), String> {
        let amount = i64::try_from(self.posted).map_err(|_| "polytope deposit too large")?;
        if st.key != step::wide(&self.address()) || st.nonce != 0
            || st.before != step::wide(&self.commitment()) || st.after != st.before
            || st.deltas.as_slice() != [Delta { asset: NATIVE, delta: amount }]
        {
            return Err("not the initial polytope cover deposit".into());
        }
        Ok(())
    }
}

#[derive(Clone, Debug)]
pub enum Proof {
    /// A registered program proof taken into the recursive closing.
    Proven(Box<step::closing::ProgramCall>),
    /// A leg of the credential doors, whose proof a prover makes when it proves the batch.
    Door(Box<step::closing::credential_door::DoorWork>),
    /// A leg of the shared bound directory/studio account, whose proof a prover makes in `prove_span`.
    Directory(Box<step::closing::directory::DirectoryWork>),
    /// A bound issuer, one signed holder, their two cells and the rights terminator.
    Issued(Box<step::rights_proof::Issue>),
    IssuePart,
    /// A public witness for a fixed venue. Checked against the exact step claim, including both ports.
    Mosaic(Box<step::closed::mosaic::Transition>),
    /// A signed bearer cell, checked together with its owner's leg in step::claims.
    OwingPort(Box<step::OwingPort>),
    /// The signer accepts all accounts in one contiguous root-book settlement.
    RootFill(Box<super::blind_combinatorial::funded::RootFill>),
    /// One of the signatures on a complete, proof-settled account clearing.
    RootPayment(Box<step::Signature>),
    /// Last in claim order, after every payment authorized for the receipt.
    RootClearing(Box<super::blind_combinatorial::funded::ClearingReport>),
    Solana(Box<SolanaProof>),
    /// The authority of `desc` signs: a leg of a signature key, or a handover.
    Signed { desc: VkDesc, signature: [u8; 64] },
    Program(Box<ProgramProof>),
    Vault(Box<VaultProof>),
    Instance(Box<InstanceProof>),
    Step(Box<StepProof>),
    /// `desc` is a circuit admitted for the floor. The statement's public words and its `.zolean`
    /// certificate, unless the receiver's registry has the circuit already.
    Floor { desc: VkDesc, admission: Option<(Vec<u64>, Vec<u8>)> },
    /// A quorum of a wallet's devices signs: a leg, or a handover.
    PqSigned { desc: VkDesc, approval: SignedApproval },
    /// A quorum of a wallet's devices signed a leg, and the batch's aggregate proves it.
    PqStripped { desc: VkDesc, approval: StrippedApproval },
    /// A move of a wallet of devices and guardians.
    GuardedWallet(Box<WalletLeg>),
    /// Encoded state opening, approvals and turn. The receiver supplies
    /// the verifier, never the party presenting this evidence.
    WalletAuthority(Vec<u8>),
    /// The same of a wallet under the wallets' book. The receiver makes the step that a proof of the book would be of.
    WalletBook(Box<WalletLeg>),
    /// Calls of a house, or posts on its board, in a step ledger.
    House(Box<HouseLeg>),
    /// A move of a payment channel.
    PayWord(Box<PayLeg>),
    /// A leg of a market whose legs divide one hoard.
    Partition(Box<partition_market::MarketLeg>),
    Dispatch(Box<CellLeg>),
    /// A move of an agent.
    Agent(Box<AgentLeg>),
    /// The same where proofs show agents' moves: a receiver makes the move and runs the program, and whoever proves the batch proves it ([`agent::book`]).
    ProvedAgent(Box<AgentLeg>),
    /// A move of a market of baskets.
    BasketMarket(Box<MarketLeg>),
    /// A leg of a store, by the leg of its market in the same transaction.
    BasketStore(Store),
    /// A move of a gate.
    Gate(Box<GateProof>),
    /// A move of a gate under a language model.
    QwenGate(Box<GateLeg>),
    /// The orders a pool took.
    FissionedPool(Box<PoolLeg>),
    /// The leg of a signature key's account by an order its owner signed.
    Filled(Box<Filled>),
    /// The orders a concentrated-liquidity pool took.
    FissionedClmm(Box<OrdersLeg>),
    /// A range of a concentrated pool that is made, or that its owner takes something out of.
    ClmmRange(Box<RangeLeg>),
    /// The orders that a pool took, by a proof that the proof of the batch takes in.
    ProvedPool(Box<ProvedPool>),
    /// The leg of an account under one-time keys by an order that its holder signed, which goes in with the pool's.
    Ordered(Box<step::orders::Filled>),
    /// The operations an order book took.
    FissionedOrderbook(Box<LobLeg>),
    /// [`Proof::Filled`] by an order with a price limit.
    Limited(Box<Limited>),
    /// The leg of a signature key's account by a quote it signed for an order book.
    LobMaker(Box<MakerFilled>),
    /// A leg of an account of shielded notes.
    Shielded(Box<ShieldedLeg>),
    /// An opt-in routed account. Its receiver already holds the public trees.
    HidingShielded(Box<HidingLeg>),
    /// The leg of a [`NoteBox`], by the note that the same transaction makes.
    NoteBox(NoteBox),
    /// The leg of an order for a payment on an EVM chain, by what that chain's final state shows.
    ReverseOrder(Box<ReverseLeg>),
    /// A mint or a move of a collection of generative pieces.
    Collection(Box<CollectionLeg>),
    /// The leg of a ledger inside this one, by the proof of what it did.
    Child(Box<ChildLeg>),
    /// A move of what a party gives in a step across instances.
    Lane(Box<LaneLeg>),
    /// The same of an account whose key is the panel's program, which the proof of the closed step book runs too.
    Panel(Box<PanelLeg>),
    /// An entry of the instance's book.
    Book(Box<BookLeg>),
    /// A move of a contract with a bounty.
    Bounty(Box<BountyLeg>),
    /// A move of a `(SLBC, SLRN)` supercompiler kernel bounty contract.
    KernelBounty(Box<KernelLeg>),
    /// A move of a [`VkDesc::KernelFloor`].
    KernelFloor(Box<FloorLeg>),
    /// A keyless Q62 hull-projected `ScoringDealer` transition.
    ScoringDealer(Box<ScoringDealerLeg>),
    /// The single credit of a cross-market collateral account.
    PolytopeCover(PolytopeEscrow),
    /// No standalone leg authorizes this debit. Its market and payout legs are checked together.
    PolytopeSettle(Box<super::polytope_margin::settlement::Release>),
    /// A keyless reversible min-plus tap-out `DarkLadder` transition.
    DarkLadder(Box<DarkLadderLeg>),
    /// A move of a venue that notes hold shares of.
    AutopoieticVenue(Box<AutopoieticLeg>),
    /// A transition of an Ethereum-state account (a batch's proof, or its nodes).
    EvmAccount(Box<EvmAccountLeg>),
    /// How an account whose verifier can be replaced begins, in place of [`Proof::Floor`]; and a move of one.
    AgileFirst(Box<First>),
    Agile(Box<AgileLeg>),
    /// That a call of the queue does not run.
    Stuck(Box<step::stuck::StuckProof>),
}

#[derive(Clone, Debug)]
pub struct SolanaProof {
    pub message: Vec<u8>,
    /// Of the message's signers, in its order.
    pub signatures: Vec<[u8; 64]>,
    /// The written accounts that were there before.
    pub before: Vec<AccountInfoSnapshot>,
    pub aside: Aside,
    /// The runs, by the instruction each is of.
    pub runs: BTreeMap<usize, RunProof>,
    /// All conservation steps, the fee's first. `None`, and then no runs either: whoever gets this runs the message again itself, for which it
    /// has all it needs here.
    pub steps: Option<BatchedConservationZkProof>,
}

#[derive(Clone, Debug)]
pub struct ProgramProof {
    pub prog: Digest,
    pub circuit: Digest,
    pub owner: Address,
    pub before: u64,
    pub after: u64,
    pub proof: SlabCircuitProof,
    pub signature: [u8; 64],
}

#[derive(Clone, Debug)]
pub struct InstanceProof {
    /// The child's [`Chain::code`].
    pub chain: Digest,
    /// The parent's transaction.
    pub message: Vec<u8>,
    pub batch: BatchProof,
}

/// The configuration of an instance whose batches are one proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StepChain {
    /// The L1 vault's address, or for a child [`child_id`].
    pub id: Digest,
    pub profile: BinZkProfile,
    /// The digest of the [`Chain`] whose Solana programs its ledger runs. `None`: its accounts are keys' alone, and evidence
    /// of a write is refused.
    pub solana: Option<Digest>,
    /// The digest of the [`Checker`] by which L1 establishes that a treasury's circuit is admitted for its floor ([`vault`]). `None`: L1
    /// establishes no such floor.
    pub floors: Option<Digest>,
}

impl StepChain {
    /// Names the program too: an instance of another program is another instance.
    pub fn digest(&self) -> Digest {
        let solana = self.solana.as_ref().map_or(&[][..], |d| d);
        let floors = self.floors.as_ref().map_or(&[][..], |d| d);
        digest50(b"solana-squared.step-chain/v3", &[&self.id, step::step_book().book_digest(), &[self.profile.id()], solana, floors])
    }

    /// All of the configuration but which instance it is: what the key of a child's account names. `None` where `world` does not know the Solana programs it runs.
    pub fn code(&self, world: &World) -> Option<Digest> {
        let solana = match &self.solana {
            Some(d) => Some(world.chains.get(d)?.code()),
            None => None,
        };
        let (solana, floors) = (solana.as_ref().map_or(&[][..], |d| d), self.floors.as_ref().map_or(&[][..], |d| d));
        Some(digest50(b"solana-squared.step-code/v1", &[step::step_book().book_digest(), &[self.profile.id()], solana, floors]))
    }

    /// What it is made of beside its vault, as the vault's program reads it (`dsig_solana_wire::ledger_name::Parts`). `None` where `world` does not know the Solana
    /// programs it runs.
    pub fn shown(&self, world: &World) -> Option<Vec<u8>> {
        let long = |b: &[u8]| [&(b.len() as u32).to_le_bytes()[..], b].concat();
        let mut w = [&step::step_book().book_digest()[..], &[self.profile.id()]].concat();
        w.push(self.solana.is_some() as u8);
        if let Some(d) = &self.solana {
            let [assets, bridged, programs, token, _, rent] = world.chains.get(d)?.parts();
            w.extend([long(&assets), long(&bridged), long(&programs), token, rent].concat());
        }
        w.push(self.floors.is_some() as u8);
        w.extend(self.floors.iter().flatten());
        Some(w)
    }

    /// The identity of a child of this instance, by its account here.
    pub fn child_id(&self, key: &Key) -> Digest {
        child_id(&self.instance(), key)
    }

    /// The instance's name in what its accounts' owners sign.
    pub fn instance(&self) -> Root {
        if let (Some(name), None, None) = (child::name_of(&self.id), &self.solana, &self.floors) {
            return name;
        }
        let mut id = self.id;
        if let Some(chain) = &self.solana {
            id = digest50(b"solana-squared.step-solana/v1", &[&id, chain]);
        }
        if let Some(checker) = &self.floors {
            id = digest50(b"solana-squared.step-floors/v1", &[&id, checker]);
        }
        step::instance_of(&id)
    }

    /// Check a batch that takes in `deposits` and pays `exits`, and each claim it leaves by what `bundle` shows of it (Lean
    /// `settles_with_claims`, `settles_with_callbook`).
    pub fn verify(
        &self, world: &World, before: &Digest, after: &Digest, deposits: &[Deposit], exits: &[Exit], b: &BatchZk, bundle: &ClaimBundle,
    ) -> Result<(), String> {
        let root = |d: &Digest| step::narrow(d).ok_or("a digest of more than 32 bytes");
        let deposits = deposits
            .iter()
            .map(|d| d.taken().ok_or("a deposit of an asset that this ledger does not have, or to a digest of more than 32 bytes"))
            .collect::<Result<Vec<_>, _>>()?;
        let exits: Vec<Crossing> = exits.iter().map(Exit::crossing).collect();
        if step::wide(&b.post) != *after {
            return Err("the child's state after".into());
        }
        step::verify_batch_zk(&self.instance(), &root(before)?, &deposits, &exits, self.profile, b).map_err(|e| format!("the child's batch: {e:?}"))?;
        discharge(world, self, &b.claims, bundle).map_err(|e| format!("a claim of the child's batch: {e}"))
    }
}

/// A batch of a child instance as one proof.
#[derive(Clone, Debug)]
pub struct StepProof {
    /// The child's [`StepChain::code`].
    pub chain: Digest,
    /// The parent's transaction.
    pub message: Vec<u8>,
    /// The accounts with a leg in it, in its order, where the parent is a step ledger, whose digest of a transaction has them.
    pub called: Vec<Root>,
    pub batch: BatchZk,
    /// What shows the claims the batch leaves.
    pub claims: ClaimBundle,
    /// Transparent L1 batch proof words for settling this child on an `L1ZkProof` vault (`CLAIMS_STEP`).
    pub l1_proof: Option<Vec<u64>>,
}

// --- Messages ---

/// What leaves an instance: lamports to a Solana address above, and what comes along ([`Crossing`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Exit {
    pub recipient: Address,
    pub amount: u64,
    pub kind: u64,
    pub data: Root,
}

impl Exit {
    /// Lamports alone.
    pub fn pay(recipient: Address, amount: u64) -> Self {
        Exit { recipient, amount, kind: VALUE, data: step::ZERO }
    }

    /// The lamports that leave: none with tokens.
    pub fn lamports(&self) -> u64 {
        self.crossing().lamports()
    }

    /// As the ledger's digests have it.
    pub fn crossing(&self) -> Crossing {
        Crossing { to: step::short(&solana_key(&self.recipient)), n: self.amount, kind: self.kind, data: self.data }
    }

    pub fn of(x: &Crossing) -> Self {
        Exit { recipient: bytes(&x.to), amount: x.n, kind: x.kind, data: x.data }
    }
}

/// The lamports a message moves by the System program's and the bridge's instructions.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Move {
    Transfer { src: Address, dst: Address, amount: u64 },
    Deposit { src: Address, child: Address, entry: Deposit },
    Exit { src: Address, exit: Exit },
    /// An instance below gives an entry of its back, to whoever paid it in.
    Back { src: Address, exit: Exit },
    /// An account that its program gave to the bridge leaves.
    Release { exit: Exit },
    /// An account that its program gave to the bridge goes on into an instance below.
    Down { child: Address, entry: Deposit },
    /// It comes back from there, as the exit of that instance says.
    Up { child: Address, exit: Exit },
}

impl Move {
    fn source(&self) -> &Address {
        match self {
            Move::Transfer { src, .. } | Move::Deposit { src, .. } | Move::Exit { src, .. } | Move::Back { src, .. } => src,
            Move::Release { exit } => &exit.recipient,
            Move::Down { entry, .. } => &entry.back,
            Move::Up { child, .. } => child,
        }
    }
}

fn le_u64(b: &[u8]) -> u64 {
    u64::from_le_bytes(b.try_into().expect("8 bytes"))
}

/// The move instruction `ix` is, if it is one.
fn move_of(msg: &ParsedSolanaMessage<'_>, ix: usize) -> Result<Option<Move>, String> {
    let ix = &msg.instructions[ix];
    let at = |k: usize| ix.accounts.get(k).and_then(|&i| msg.static_keys.get(i as usize)).copied().ok_or("the instruction names too few accounts");
    let program = msg.static_keys.get(ix.program_idx as usize).ok_or("the instruction's program is not among the message's keys")?;
    Ok(match (*program, ix.data) {
        (SYSTEM_PROGRAM_ID, [2, 0, 0, 0, amount @ ..]) if amount.len() == 8 => {
            Some(Move::Transfer { src: at(0)?, dst: at(1)?, amount: le_u64(amount) })
        }
        (BRIDGE_PROGRAM, [0, rest @ ..]) if rest.len() == 58 => Some(Move::Deposit {
            src: at(0)?,
            child: at(1)?,
            entry: Deposit::value_back(le_u64(&rest[..8]), rest[8..].try_into().expect("50 bytes"), at(0)?),
        }),
        (BRIDGE_PROGRAM, [1, rest @ ..]) if rest.len() == 40 => {
            Some(Move::Exit { src: at(0)?, exit: Exit::pay(rest[8..].try_into().expect("32 bytes"), le_u64(&rest[..8])) })
        }
        // A call above, by the account that pays its lamports.
        (BRIDGE_PROGRAM, [2, rest @ ..]) if rest.len() > 40 && le_u64(&rest[..8]) != 0 && Call::read_trampoline(&rest[40..]).is_some_and(|c| {
            c.sweep.is_none() || c.accounts().next().is_some_and(|(k, _)| k[..] == rest[8..40])
        }) => {
            let (src, recipient) = (at(0)?, rest[8..40].try_into().expect("32 bytes"));
            Some(Move::Exit { src, exit: Exit { recipient, amount: le_u64(&rest[..8]), kind: CALL, data: call_digest(&src, &rest[40..]) } })
        }
        (BRIDGE_PROGRAM, [7, rest @ ..]) if rest.len() == 16 => {
            let back = step::short(&solana_key(&at(1)?));
            Some(Move::Back { src: at(0)?, exit: Exit::of(&Crossing::given_back(back, le_u64(&rest[..8]), le_u64(&rest[8..]))) })
        }
        // A message into an instance below: whoever signs this one signs that.
        (BRIDGE_PROGRAM, [3, rest @ ..]) if rest.len() > 8 => {
            let signers = message_signers(&rest[8..]).ok_or("a message below of no known form")?;
            if !signers.iter().all(|k| msg.static_keys[..msg.num_required_signatures].contains(k)) {
                return Err("a message below by who does not sign this one".into());
            }
            let (src, child, amount) = (at(0)?, at(1)?, le_u64(&rest[..8]));
            let what = message_salt(&rest[8..]);
            Some(Move::Deposit { src, child, entry: Deposit { asset: NATIVE, amount, to: solana_key(&signers[0]), kind: CALL, back: src, what } })
        }
        // An account that its program gave to the bridge goes home, as the digest says it is.
        (BRIDGE_PROGRAM, [4, rest @ ..]) if rest.len() == 40 => {
            let exit = Exit { recipient: at(0)?, amount: le_u64(&rest[..8]), kind: ACCOUNT, data: dg(&rest[8..]) };
            Some(Move::Release { exit })
        }
        // It goes on into an instance below, under the number and so with the digest that it has here.
        (BRIDGE_PROGRAM, [5, rest @ ..]) if rest.len() == 40 => {
            let (back, child) = (at(0)?, at(1)?);
            let entry = Deposit { asset: NATIVE, amount: le_u64(&rest[..8]), to: solana_key(&back), kind: ACCOUNT, back, what: dg(&rest[8..]) };
            Some(Move::Down { child, entry })
        }
        // It comes back from there: as what it is now, or as it left, where its place there was taken.
        (BRIDGE_PROGRAM, [6, rest @ ..]) if rest.len() == 40 || rest.len() == 16 => {
            let (key, child, amount) = (at(0)?, at(1)?, le_u64(&rest[..8]));
            let exit = if rest.len() == 40 {
                Exit { recipient: key, amount, kind: ACCOUNT, data: dg(&rest[8..]) }
            } else {
                Exit::of(&Crossing::given_back(step::short(&solana_key(&key)), amount, le_u64(&rest[8..])))
            };
            Some(Move::Up { child, exit })
        }
        // An empty address leaves, or a token account, which moves nothing yet ([`cpi::rule`]).
        (BRIDGE_PROGRAM, [TAKE | SEND_TOKEN]) => None,
        (BRIDGE_PROGRAM, _) => return Err("not an instruction of the bridge".into()),
        _ => None,
    })
}

/// Only legacy messages: a versioned one may name accounts by lookup table.
fn parse(message: &[u8]) -> Result<ParsedSolanaMessage<'_>, String> {
    if message.first().is_none_or(|b| b & 0x80 != 0) {
        return Err("not a legacy message".into());
    }
    let msg = parse_solana_message(message)?;
    if msg.static_keys.iter().collect::<BTreeSet<_>>().len() != msg.static_keys.len() {
        return Err("the message names an account twice".into());
    }
    Ok(msg)
}

fn moves(msg: &ParsedSolanaMessage<'_>) -> Result<Vec<Move>, String> {
    (0..msg.instructions.len()).filter_map(|i| move_of(msg, i).transpose()).collect()
}

/// Whether an instruction of `message` for a deployed program names the account at `key` and has data that ends in `end`.
pub(super) fn instructs(chain: &Chain, message: &[u8], key: &Key, end: &[u8; 32]) -> Result<bool, String> {
    let msg = parse(message)?;
    let at = |i: u8| msg.static_keys.get(i as usize);
    Ok(msg.instructions.iter().any(|ix| {
        at(ix.program_idx).is_some_and(|p| chain.programs.deployed.iter().any(|d| d.0 == *p))
            && ix.accounts.iter().any(|&a| at(a).is_some_and(|k| solana_key(k) == *key))
            && ix.data.ends_with(end)
    }))
}

/// Who signs a message.
pub(super) fn signers_of(message: &[u8]) -> Result<Vec<Key>, String> {
    let msg = parse(message)?;
    Ok(msg.static_keys[..msg.num_required_signatures].iter().map(solana_key).collect())
}

/// The exits a message asks for.
pub fn exits_of(message: &[u8]) -> Result<Vec<Exit>, String> {
    let exit = |m| if let Move::Exit { exit, .. } | Move::Release { exit } = m { Some(exit) } else { None };
    Ok(moves(&parse(message)?)?.into_iter().filter_map(exit).collect())
}

/// Data of the bridge's deposit into a child instance, for its account `to`.
pub fn deposit_data(amount: u64, to: &Key) -> Vec<u8> {
    [&[0][..], &amount.to_le_bytes(), to].concat()
}

/// Data of the bridge's call above: `amount` lamports for `recipient`, then the instruction `call` ([`Call::read_trampoline`]) made for the account that asks.
pub fn call_data(amount: u64, recipient: &Address, call: &[u8]) -> Vec<u8> {
    [&[2][..], &amount.to_le_bytes(), recipient, call].concat()
}

/// The bytes of a call: the program, whether it is told whose the call is, its accounts and which it writes, its data.
pub fn call_bytes(program: &Address, told: bool, accounts: &[(Address, bool)], data: &[u8]) -> Vec<u8> {
    let accounts: Vec<u8> = accounts.iter().flat_map(|(k, w)| [&k[..], &[*w as u8]].concat()).collect();
    [&program[..], &[told as u8, (accounts.len() / 33) as u8], &accounts, data].concat()
}

/// Data of the bridge's return of the entry number `index` of a child instance, `amount` lamports from its account to who paid them in.
pub fn give_back_data(amount: u64, index: u64) -> Vec<u8> {
    [&[7][..], &amount.to_le_bytes(), &index.to_le_bytes()].concat()
}

/// Data of the bridge's message into a child instance, with `amount` lamports for the account that pays for it there.
pub fn post_data(amount: u64, message: &[u8]) -> Vec<u8> {
    [&[3][..], &amount.to_le_bytes(), message].concat()
}

/// Data of the bridge's instruction by which an account that its program gave to the bridge goes home with its `amount` lamports, `x` being its
/// marked digest ([`dsig_solana_wire::crossing::marked`]). Its one account is that account, and anybody may send it.
pub fn release_data(amount: u64, x: &Root) -> Vec<u8> {
    [&[4][..], &amount.to_le_bytes(), bytes(x).as_slice()].concat()
}

/// Data of the bridge's instruction by which an account that its program gave to the bridge, to go to an instance below, goes there, with its `amount`
/// lamports and `x` its marked digest. Its accounts are that account and the instance's, and anybody may send it.
pub fn down_data(amount: u64, x: &Root) -> Vec<u8> {
    [&[5][..], &amount.to_le_bytes(), bytes(x).as_slice()].concat()
}

/// Data of the bridge's instruction by which an account comes back from an instance below, as that instance's exit with its marked digest `x`; the
/// same accounts, and anybody may send it. The transaction is given its data ([`Aside`]).
pub fn up_data(amount: u64, x: &Root) -> Vec<u8> {
    [&[6][..], &amount.to_le_bytes(), bytes(x).as_slice()].concat()
}

/// The same for an account whose place there was taken, entry `index` of that instance.
pub fn turned_data(amount: u64, index: u64) -> Vec<u8> {
    [&[6][..], &amount.to_le_bytes(), &index.to_le_bytes()].concat()
}

/// Data of the bridge's exit to `recipient` above.
pub fn exit_data(amount: u64, recipient: &Address) -> Vec<u8> {
    [&[1][..], &amount.to_le_bytes(), recipient].concat()
}

/// The instances that `message` gives accounts to or takes them back from.
pub(super) fn below_of(message: &[u8]) -> Result<Vec<Address>, String> {
    let child = |m| if let Move::Down { child, .. } | Move::Up { child, .. } = m { Some(child) } else { None };
    Ok(moves(&parse(message)?)?.into_iter().filter_map(child).collect())
}

/// What `message` pays account `child` as deposits, and what it pays out of it.
pub fn bridged_with(message: &[u8], child: &Address) -> Result<(Vec<Deposit>, Vec<Exit>), String> {
    let (mut deposits, mut paid) = (Vec::new(), Vec::new());
    for m in moves(&parse(message)?)? {
        match m {
            Move::Deposit { child: k, entry, .. } | Move::Down { child: k, entry } if k == *child => deposits.push(entry),
            Move::Up { child: k, exit } if k == *child => paid.push(exit),
            Move::Transfer { src, dst, amount } if src == *child => paid.push(Exit::pay(dst, amount)),
            Move::Back { src, exit } if src == *child => paid.push(exit),
            Move::Back { exit, .. } if exit.recipient == *child => return Err("lamports into an instance with no account to take them".into()),
            Move::Transfer { dst, .. } if dst == *child => return Err("lamports into an instance with no account to take them".into()),
            Move::Deposit { src, .. } | Move::Exit { src, .. } if src == *child => return Err("an instance pays accounts alone".into()),
            _ => {}
        }
    }
    Ok((deposits, paid))
}

// --- A transaction, walked ---

/// What a message does to the accounts it writes.
pub struct Walked {
    /// The accounts of the statement after the transaction, in its order.
    pub after: Vec<AccountInfoSnapshot>,
    /// The words of each conservation step.
    pub ports: Vec<Ports>,
    pub fee: u64,
    pub exits: Vec<Exit>,
    /// The numbers of the accounts after that came down: those before, but for what went home.
    pub marks: Marks,
    /// What went home, as its program left it, with its number.
    pub gone: Vec<(u64, AccountInfoSnapshot)>,
    /// The most bytes that each account had between two instructions, in the order of the statement.
    pub most: Vec<usize>,
    /// The compute units that its programs used, where the message was run here ([`SolanaProof::run`]).
    pub units: u64,
}

type RunStep<'a> = dyn FnMut(usize, &Txn, &Instr) -> Result<Txn, String> + 'a;

fn absent(k: &Address) -> AccountInfoSnapshot {
    AccountInfoSnapshot { pubkey: *k, lamports: 0, owner: SYSTEM_PROGRAM_ID, executable: false, data: Vec::new() }
}

/// Write what steps left of an account into its image.
fn settle_image(image: &mut AccountInfoSnapshot, now: &Running) -> Result<(), String> {
    image.lamports = now.lamports;
    match (&now.token, DecodedTokenAccount::decode(image).ok()) {
        (Some(t), Some(was)) => {
            if t.withheld_amount != was.withheld_amount {
                return Err("a token transfer with a fee".into());
            }
            image.data[64..72].copy_from_slice(&t.balance.to_le_bytes());
            image.data[121..129].copy_from_slice(&t.delegated_amount.to_le_bytes());
            if t.delegate.is_none() && was.delegate.is_some() {
                image.data[72..76].fill(0);
                if t.is_token_2022 {
                    image.data[76..108].fill(0);
                }
            }
        }
        // Closed.
        (None, Some(_)) => *image = AccountInfoSnapshot { lamports: now.lamports, ..absent(&image.pubkey) },
        _ => {}
    }
    Ok(())
}

/// Whether an instruction is one of the System program or the bridge that is not a move ([`move_of`]): it makes an account, or takes an empty address ([`cpi::rule`]).
fn is_rule(program: &Address, data: &[u8]) -> bool {
    *program == BRIDGE_PROGRAM || *program == SYSTEM_PROGRAM_ID && System::read(data).is_some()
}

/// Carry out `message` on `images` (the accounts it may name, by address). `calls` are the accounts
/// with a leg in the action and the lamports each leg moves in; `run` answers for an instruction of a
/// deployed program.
pub fn walk(
    chain: &Chain, message: &[u8], images: &[AccountInfoSnapshot], aside: &Aside, calls: &BTreeMap<Address, i128>, run: &mut RunStep<'_>,
) -> Result<Walked, String> {
    walk_images(chain, message, images.into(), aside, calls, run)
}

// The prover, verifier and size rehearsal already own an ordered set of working images.
// A caller with a borrowed slice needs one copy, after the message has parsed.
fn walk_images(
    chain: &Chain, message: &[u8], images: std::borrow::Cow<'_, [AccountInfoSnapshot]>, aside: &Aside, calls: &BTreeMap<Address, i128>, run: &mut RunStep<'_>,
) -> Result<Walked, String> {
    let msg = parse(message)?;
    let (ro_signed, ro_unsigned) = (message[1] as usize, message[2] as usize);
    let (signers, n) = (msg.num_required_signatures, msg.static_keys.len());
    let writable = |i: usize| if i < signers { i + ro_signed < signers } else { i + ro_unsigned < n };
    let mut images = images.into_owned();
    let place = |images: &[AccountInfoSnapshot], k: &Address| images.iter().position(|a| a.pubkey == *k);
    let held = HeldAccounts::default();
    let mut ports = Vec::new();
    let mut flows: BTreeMap<Address, i128> = calls.keys().map(|k| (*k, 0)).collect();

    // One conservation step. An account of a leg is not a Solana account: the step sees it with what it
    // pays, or with nothing.
    let mut step = |images: &mut Vec<AccountInfoSnapshot>, act: Act, amount: u64| -> Result<(), String> {
        let seen = images.as_slice();
        let known = Known::new(&held, seen.iter(), 1, 0);
        let [s, d] = act.accounts().unwrap_or([[0; 32]; 2]);
        let start = |k: &Address, pays: bool| -> Result<Running, String> {
            if act.accounts().is_none() || (!pays && s != d && k == &BRIDGE_PROGRAM) {
                return Ok(Running::of(None));
            }
            if flows.contains_key(k) {
                let mut r = Running::of(None);
                r.lamports = if pays { amount } else { 0 };
                return Ok(r);
            }
            let i = place(seen, k).ok_or("an account the action does not write")?;
            Ok(Running::of(Some(&seen[i])))
        };
        let mut all = if s == d { vec![start(&s, true)?] } else { vec![start(&s, true)?, start(&d, false)?] };
        let p = step_ports(&act, &all[0], all.last().expect("an account"), &known)?;
        ports.push(p);
        if act.accounts().is_none() {
            return Ok(());
        }
        let last = all.len() - 1;
        advance(&act, &p, &mut all, 0, last);
        for (k, now, sign) in [(s, &all[0], -1), (d, &all[last], 1)] {
            if let Some(f) = flows.get_mut(&k) {
                *f += sign * amount as i128;
            } else if let Some(i) = place(images, &k) {
                settle_image(&mut images[i], now)?;
            }
        }
        Ok(())
    };

    let fee = transaction_fee(&msg)?;
    let payer = msg.static_keys[0];
    if !writable(0) {
        return Err("the payer is read-only".into());
    }
    step(&mut images, Act::Fee { payer, amount: fee }, fee)?;
    let (mut exits, mut gone) = (Vec::new(), Vec::new());
    let (mut marks, mut brought) = (aside.marks.clone(), aside.brought.clone());
    let mut trace = 0;
    // What an account that came down has to have when it is left, or leaves.
    let rent = per_byte([le_u64(&chain.programs.rent[..8]), le_u64(&chain.programs.rent[8..16])]).ok_or("a rent of a threshold that Solana never had")?;
    let mut was: Vec<_> = images.iter().map(|a| (content(&a.owner, &a.data), a.lamports)).collect();
    let stays = |a: &AccountInfoSnapshot, was: (Option<u64>, u64)| if kept(rent, &a.owner, &a.data, a.lamports, was) { Ok(()) } else { Err("an account left with less than its rent") };
    let mut owners = Vec::new();
    let mut most: Vec<usize> = images.iter().map(|a| a.data.len()).collect();
    let see = |most: &mut Vec<usize>, images: &[AccountInfoSnapshot]| most.iter_mut().zip(images).for_each(|(m, a)| *m = a.data.len().max(*m));
    let native = &chain.programs.reserved.native;
    let is_native = |k: &Address| native.contains(k);
    for (i, ix) in msg.instructions.iter().enumerate() {
        see(&mut most, &images);
        let program = *msg.static_keys.get(ix.program_idx as usize).ok_or("the instruction's program is not among the message's keys")?;
        if let Some(m) = move_of(&msg, i)? {
            let (src, dst, amount) = match m {
                Move::Transfer { src, dst, amount } => (src, dst, amount),
                Move::Back { src, exit } => {
                    if !calls.contains_key(&src) {
                        return Err("an entry given back by who is no instance that settles here".into());
                    }
                    (src, exit.recipient, exit.amount)
                }
                Move::Deposit { src, child, entry } => {
                    if !calls.contains_key(&child) {
                        return Err("a deposit into an instance that settles nothing here".into());
                    }
                    (src, child, entry.amount)
                }
                Move::Exit { src, exit } => {
                    exits.push(exit);
                    (src, BRIDGE_PROGRAM, exit.amount)
                }
                Move::Release { exit } => {
                    use dsig_solana_wire::crossing::{SEALED, marked};
                    let k = exit.recipient;
                    let i = place(&images, &k).ok_or("an account the action does not write")?;
                    let (a, mark) = (&images[i], marks.remove(&k).ok_or("an account that did not come down")?);
                    let (head, data) = a.data.split_at_checked(SEALED).ok_or("an account its program did not give up")?;
                    let owner: Address = head[32..].try_into().expect("32 bytes");
                    if a.owner != BRIDGE_PROGRAM || head[..32] != BRIDGE_PROGRAM || marked(mark, &owner, data) != exit.data || a.lamports != exit.amount {
                        return Err("not the account the exit is of".into());
                    }
                    if ix.accounts.len() != 1 || !writable(ix.accounts[0] as usize) {
                        return Err("an account that leaves is read-only".into());
                    }
                    stays(a, was[i])?;
                    let empty = AccountInfoSnapshot { lamports: a.lamports, ..absent(&k) };
                    let mut released = std::mem::replace(&mut images[i], empty);
                    released.owner = owner;
                    released.data.drain(..SEALED);
                    gone.push((mark, released));
                    exits.push(exit);
                    step(&mut images, Act::System { src: k, dst: BRIDGE_PROGRAM, amount: exit.amount }, exit.amount)?;
                    continue;
                }
                Move::Down { child, entry } => {
                    use dsig_solana_wire::crossing::{BELOW, SEALED, marked};
                    let (k, amount) = (entry.back, entry.amount);
                    let i = place(&images, &k).ok_or("an account the action does not write")?;
                    let (a, mark) = (&images[i], *marks.get(&k).ok_or("an account that did not come down")?);
                    let (head, data) = a.data.split_at_checked(SEALED).ok_or("an account its program did not give up")?;
                    let owner = head[32..].try_into().expect("32 bytes");
                    if a.owner != BRIDGE_PROGRAM || head[..32] != child || marked(mark, owner, data) != entry.what || a.lamports != amount {
                        return Err("not the account that goes down".into());
                    }
                    if !calls.contains_key(&child) || ix.accounts.len() != 2 || !ix.accounts.iter().all(|i| writable(*i as usize)) {
                        return Err("an account into an instance that settles nothing here".into());
                    }
                    stays(a, was[i])?;
                    let shell = [&child[..], &owner[..], &bytes(&entry.what)].concat();
                    images[i] = AccountInfoSnapshot { lamports: a.lamports, ..absent(&k) };
                    step(&mut images, Act::System { src: k, dst: child, amount }, amount)?;
                    // Its number stays with the shell, which is no program's: nothing changes it until the account is back.
                    (images[i].owner, images[i].data) = (BELOW, shell);
                    continue;
                }
                Move::Up { child, exit } => {
                    use dsig_solana_wire::crossing::{AWAY_LEN, BELOW, marked};
                    let k = exit.recipient;
                    let i = place(&images, &k).ok_or("an account the action does not write")?;
                    let (a, mark) = (&images[i], *marks.get(&k).ok_or("an account that did not come down")?);
                    if a.owner != BELOW || a.data.len() != AWAY_LEN || a.data[..32] != child {
                        return Err("an account that is not away there".into());
                    }
                    let (owner, data) = brought.remove(&k).ok_or("an account that comes back without its data")?;
                    // As the exit has it; or, given back, as it left.
                    let is = if exit.kind == ACCOUNT { exit.data } else { dg(&a.data[64..]) };
                    if marked(mark, &owner, &data) != is || !(may_own(&owner) || a.data[32..64] == owner) {
                        return Err("not the account that comes back".into());
                    }
                    if !calls.contains_key(&child) || ix.accounts.len() != 2 || !ix.accounts.iter().all(|i| writable(*i as usize)) {
                        return Err("an account from an instance that settles nothing here".into());
                    }
                    was[i] = (content(&owner, &data), a.lamports.saturating_add(exit.amount));
                    (images[i].owner, images[i].data) = (owner, data);
                    step(&mut images, Act::System { src: child, dst: k, amount: exit.amount }, exit.amount)?;
                    continue;
                }
            };
            // The payer of a move signs, or has a leg that names this transaction.
            let from = ix.accounts[0] as usize;
            if !calls.contains_key(&src) && (from >= signers || !writable(from)) {
                return Err("the source of a transfer does not sign".into());
            }
            if dst != BRIDGE_PROGRAM && (!writable(ix.accounts[1] as usize) || src == dst) {
                return Err("a transfer to a read-only account or to itself".into());
            }
            step(&mut images, Act::System { src, dst, amount }, amount)?;
            continue;
        }
        let deployed = chain.programs.deployed.iter().any(|p| p.0 == program);
        if deployed || is_rule(&program, ix.data) {
            let mut accounts = Vec::new();
            for &a in ix.accounts {
                let a = a as usize;
                let key = msg.static_keys.get(a).ok_or("the instruction names an account the message does not")?;
                if place(&images, key).is_none() && !chain.programs.deployed.iter().any(|p| p.0 == *key) && ![SYSTEM_PROGRAM_ID, BRIDGE_PROGRAM].contains(key) && !calls.contains_key(key) {
                    return Err("a run reads an account the action does not write".into());
                }
                accounts.push(InstrAccount { index: a, writable: writable(a), signer: a < signers });
            }
            let instr = Instr { program: ix.program_idx as usize, accounts, data: ix.data.to_vec() };
            // Of one address that lives above the crossing's own instruction speaks, the program's signing address. The program is told that the bridge has it, which says nothing
            // of what is there. Any other is refused ([`cpi::Program::start`]).
            let aside = ix.accounts.get(1).filter(|a| **a != ix.accounts[0]).map(|a| *a as usize).filter(|&a| {
                let k = &msg.static_keys[a];
                let own = |bump| cpi::derive_address(&[SIGNER_SEED.to_vec(), vec![bump]], &program) == Some(*k);
                deployed && !writable(a) && !marks.contains_key(k) && signing(ix.data).is_some_and(own) && place(&images, k).is_some_and(|i| images[i].owner == SYSTEM_PROGRAM_ID && images[i].data.is_empty())
            });
            let aside = aside.map(|a| msg.static_keys[a]);
            // The parser requires distinct keys. Move each payload into the invocation once,
            // leaving the image metadata in place until the executor returns its new state.
            let state = |k: &Address| match place(&images, k) {
                Some(_) if aside == Some(*k) => cpi::Account { lamports: 0, data: Vec::new(), owner: BRIDGE_PROGRAM, executable: false },
                Some(i) => {
                    let a = &mut images[i];
                    cpi::Account { lamports: a.lamports, data: std::mem::take(&mut a.data), owner: a.owner, executable: a.executable }
                }
                // An account of a key is the bridge's to a program: it may name one, sees nothing of it and changes nothing of it.
                None if calls.contains_key(k) => cpi::Account { lamports: 0, data: Vec::new(), owner: BRIDGE_PROGRAM, executable: false },
                None => cpi::Account { lamports: 1, data: Vec::new(), owner: [2; 32], executable: true },
            };
            let mut txn = Txn {
                keys: msg.static_keys.clone(),
                accounts: msg.static_keys.iter().map(state).collect(),
                stack: Vec::new(),
                trace,
                resize: 0,
                came: Some(cpi::Came { down: msg.static_keys.iter().map(|k| marks.contains_key(k)).collect(), native: native.clone() }),
            };
            txn.push(&instr).map_err(|e| format!("{e:?}"))?;
            let mut after = if deployed { run(i, &txn, &instr)? } else { cpi::rule(&txn, &instr, INSTRUCTION_UNITS).map_err(|e| format!("{e:?}"))?.0 };
            after.pop().map_err(|e| format!("{e:?}"))?;
            trace = after.trace;
            // push changes only the stack and trace. The invocation still has the before-images,
            // including any trailing accounts omitted by a custom executor.
            let mut returned = after.accounts.into_iter();
            for (k, was) in msg.static_keys.iter().zip(txn.accounts) {
                let Some(a) = returned.next() else {
                    if aside != Some(*k) && let Some(i) = place(&images, k) {
                        images[i].data = was.data;
                    }
                    continue;
                };
                match place(&images, k) {
                    Some(_) if aside == Some(*k) => {
                        if was != a {
                            return Err("a run changed what the bridge has".into());
                        }
                    }
                    // An account is given to a program only at an address that came down, empty or not: one made at another would be a second account of
                    // an address that lives above (Lean `AccountHomes.Homed`, `tooth_empty_in_two_places`). One that was deployed here has no accounts above, and gets one only where nothing came
                    // down, so that none of its accounts ever leaves.
                    Some(_) if marks.contains_key(k) && !stays_token(&was.owner, &a.owner) => return Err("a token account that came down made another's".into()),
                    Some(_) if was.owner != a.owner && ![SYSTEM_PROGRAM_ID, BRIDGE_PROGRAM].contains(&a.owner) && !(may_own(&a.owner) && marks.contains_key(k) != is_native(&a.owner)) => {
                        return Err("an account given to a program".into());
                    }
                    Some(i) => {
                        images[i] = AccountInfoSnapshot { pubkey: *k, lamports: a.lamports, owner: a.owner, executable: a.executable, data: a.data };
                    }
                    None if was == a => {}
                    None => return Err("a run changed an account the action does not write".into()),
                }
            }
            continue;
        }
        let act = instruction_act(&msg, i, &Known::new(&held, images.iter(), 1, 0))?;
        if let Some(both) = act.accounts() {
            if both.iter().any(|k| calls.contains_key(k)) {
                return Err("a token instruction on an account that is a key's".into());
            }
            let named = |k: &Address| msg.static_keys.iter().position(|x| x == k).is_some_and(writable);
            if !both.iter().all(named) {
                return Err("a token instruction on a read-only account".into());
            }
        }
        // Settlement preserves image order. Only ownership is compared across this step.
        owners.clear();
        owners.extend(images.iter().map(|a| a.owner));
        step(&mut images, act, 0)?;
        if owners.iter().zip(&images).any(|(was, a)| marks.contains_key(&a.pubkey) && !stays_token(was, &a.owner)) {
            return Err("a token account that came down made another's".into());
        }
    }
    see(&mut most, &images);
    if !brought.is_empty() {
        return Err("data of an account that does not come back".into());
    }
    if flows != *calls {
        return Err("the legs do not move what the message does".into());
    }
    for (a, was) in images.iter().zip(&was).filter(|(a, _)| marks.contains_key(&a.pubkey) || is_native(&a.owner)) {
        stays(a, *was)?;
    }
    // Data may be allotted before it is given to the program that asked for it, and no further.
    if !native.is_empty() && images.iter().any(|a| a.owner == SYSTEM_PROGRAM_ID && !a.data.is_empty() && !marks.contains_key(&a.pubkey)) {
        return Err("data that was given to no program".into());
    }
    for a in images.iter_mut().filter(|a| ends(a.lamports, &a.owner)) {
        *a = absent(&a.pubkey);
    }
    Ok(Walked { after: images, ports, fee, exits, marks, gone, most, units: 0 })
}

/// The most bytes that each account a message names has in it while it is carried out, `before` being those that were there. Whoever runs it again in a place with fixed
/// room needs to know ([`super::step::l1_claims`]).
pub fn sizes(
    chain: &Chain, message: &[u8], written: &[Address], before: &[AccountInfoSnapshot], aside: &Aside, calls: &BTreeMap<Address, i128>,
) -> Result<BTreeMap<Address, usize>, String> {
    let most = RefCell::new(BTreeMap::<Address, usize>::new());
    let see = |k: &Address, n: usize| {
        let mut m = most.borrow_mut();
        let e = m.entry(*k).or_default();
        *e = n.max(*e);
    };
    let seen = |t: &Txn| t.keys.iter().zip(&t.accounts).for_each(|(k, a)| see(k, a.data.len()));
    let mut run = |_: usize, txn: &Txn, instr: &Instr| {
        let programs = &chain.programs;
        let program = &programs.deployed.iter().find(|p| p.0 == txn.keys[instr.program]).ok_or("no such program")?.1;
        let mut callee = |t: &Txn, i: &Instr, u: u64| {
            seen(t);
            let o = cpi::execute(programs, t, i, u).map_err(|_| cpi::CpiError::Callee("its run fails"))?;
            seen(&o.0);
            Ok(o)
        };
        seen(txn);
        let (_, after, _) = cpi::run_program(program, txn, instr, INSTRUCTION_UNITS, (&programs.reserved, Some(&programs.rent)), &mut callee).map_err(|e| format!("{e:?}"))?;
        seen(&after);
        Ok(after)
    };
    let images: Vec<_> = written.iter().map(|k| before.iter().find(|a| a.pubkey == *k).cloned().unwrap_or(absent(k))).collect();
    let w = walk_images(chain, message, images.into(), aside, calls, &mut run)?;
    // What a message's own instructions of the bridge and the System program make of an account no run has seen.
    written.iter().zip(&w.most).for_each(|(k, n)| see(k, *n));
    Ok(most.into_inner())
}

/// The lamports each called account's leg moves in, by its Solana address.
fn native_calls<'a>(calls: impl Iterator<Item = (&'a Key, &'a [Delta])>) -> Result<BTreeMap<Address, i128>, String> {
    let mut m = BTreeMap::new();
    for (k, deltas) in calls {
        if deltas.iter().any(|d| d.asset != NATIVE && d.delta != 0) {
            return Err("a leg of tokens beside writes".into());
        }
        let address: Address = k[..32].try_into().expect("32 bytes");
        if solana_key(&address) != *k {
            return Err("a leg's account has no Solana address".into());
        }
        let sum: i128 = deltas.iter().map(|d| d.delta as i128).sum();
        *m.entry(address).or_insert(0) += sum;
    }
    Ok(m)
}

/// Runs of deployed programs, without proofs.
fn executed(chain: &Chain) -> impl FnMut(usize, &Txn, &Instr) -> Result<Txn, String> {
    |_, txn, instr| cpi::execute(&chain.programs, txn, instr, INSTRUCTION_UNITS).map(|o| o.0).map_err(|e| format!("{e:?}"))
}

fn conservation_error(e: String) -> String {
    format!("conservation steps: {e}")
}

impl SolanaProof {
    /// Prove that `message` takes the accounts `images` where [`walk`] does. `images` are the accounts
    /// the message names, absent ones left out; `named` all their addresses. Returns the accounts after.
    pub fn prove(
        chain: &Chain, message: Vec<u8>, signatures: Vec<[u8; 64]>, named: &[Address], before: Vec<AccountInfoSnapshot>,
        aside: &Aside, calls: &[(Key, Vec<Delta>)], seed: [u8; 32],
    ) -> Result<(Self, Walked), String> {
        let calls = native_calls(calls.iter().map(|c| (&c.0, &c.1[..])))?;
        let images = images_of(named.iter().copied(), &before)?;
        let mut runs = BTreeMap::new();
        let mut run = |i: usize, txn: &Txn, instr: &Instr| {
            let entropy = *digest50(b"solana-squared.run-seed/v1", &[&seed, &(i as u64).to_le_bytes()]).first_chunk::<32>().expect("32 bytes");
            let (p, (after, _)) =
                cpi::prove_run(&chain.programs, txn, instr, INSTRUCTION_UNITS, chain.profile, entropy).map_err(|e| format!("{e:?}"))?;
            runs.insert(i, p);
            Ok(after)
        };
        let walked = walk_images(chain, &message, images.into(), aside, &calls, &mut run)?;
        let mut rng = XofRng::bound(seed, b"solana-squared/conservation/v1", &[&message], &[]);
        let steps = prove_batched_conservation_zk(&walked.ports, &[], chain.profile, &mut rng).map_err(conservation_error)?;
        Ok((SolanaProof { message, signatures, before, aside: aside.clone(), runs, steps: Some(steps) }, walked))
    }

    /// [`Self::prove`] without the proofs: the message is run, here and by whoever gets this.
    pub fn run(
        chain: &Chain, message: Vec<u8>, signatures: Vec<[u8; 64]>, named: &[Address], before: Vec<AccountInfoSnapshot>, aside: &Aside, calls: &[(Key, Vec<Delta>)],
    ) -> Result<(Self, Walked), String> {
        let calls = native_calls(calls.iter().map(|c| (&c.0, &c.1[..])))?;
        let images = images_of(named.iter().copied(), &before)?;
        let mut units = 0;
        let mut run = |_: usize, txn: &Txn, instr: &Instr| {
            let (after, used) = cpi::execute(&chain.programs, txn, instr, INSTRUCTION_UNITS).map_err(|e| format!("{e:?}"))?;
            units += used;
            Ok(after)
        };
        let walked = walk_images(chain, &message, images.into(), aside, &calls, &mut run)?;
        let walked = Walked { units, ..walked };
        check_conservation_steps(&walked.ports).map_err(conservation_error)?;
        Ok((SolanaProof { message, signatures, before, aside: aside.clone(), runs: BTreeMap::new(), steps: None }, walked))
    }

    /// Check the proof of `st`, and return why not.
    pub fn verify(&self, chain: &Chain, st: &SvmStatement) -> Result<(), String> {
        if self.steps.is_none() {
            return Err("a transaction without its proof".into());
        }
        self.verify_as(chain, st, &|a, _| chain.account_of(a), false)
    }

    /// [`Self::verify`] for a ledger that reads a Solana account by `read`. `ordered`: the message comes from the ledger's queue, where its signers signed
    /// it above, and has no signatures here.
    pub fn verify_as(
        &self, chain: &Chain, st: &SvmStatement, read: &dyn Fn(&AccountInfoSnapshot, &Marks) -> Result<Account, String>, ordered: bool,
    ) -> Result<(), String> {
        let mut used = 0;
        let mut run = |i: usize, txn: &Txn, instr: &Instr| {
            used += 1;
            let p = self.runs.get(&i).ok_or("an instruction with no run")?;
            cpi::verify_run(&chain.programs, txn, instr, INSTRUCTION_UNITS, chain.profile, p).map(|o| o.0).map_err(|e| format!("{e:?}"))
        };
        if ordered && !self.signatures.is_empty() {
            return Err("signatures of a message that the queue ordered".into());
        }
        let signatures = (!ordered).then_some(&self.signatures[..]);
        let Some(steps) = &self.steps else {
            if !self.runs.is_empty() {
                return Err("proofs of runs without one of the rest".into());
            }
            let w = rerun(chain, st, &self.message, signatures, (&self.before, &self.aside), read, &mut executed(chain))?;
            return check_conservation_steps(&w.ports).map_err(conservation_error);
        };
        let w = rerun(chain, st, &self.message, signatures, (&self.before, &self.aside), read, &mut run)?;
        if used != self.runs.len() {
            return Err("a run of no instruction".into());
        }
        verify_batched_conservation_zk(&w.ports, &[], chain.profile, steps).map_err(conservation_error)
    }
}

/// Check that `message`, signed, takes the accounts `st` has before to the ones it has after, `run` answering for the
/// instructions of deployed programs. `images` are of the accounts that were there.
pub(super) fn rerun(
    chain: &Chain, st: &SvmStatement, message: &[u8], signatures: Option<&[[u8; 64]]>, (images, aside): (&[AccountInfoSnapshot], &Aside),
    read: &dyn Fn(&AccountInfoSnapshot, &Marks) -> Result<Account, String>, run: &mut RunStep<'_>,
) -> Result<Walked, String> {
    if tx_digest(message) != st.tx {
        return Err("another transaction".into());
    }
    if !chain.names(message) {
        return Err("a transaction of another instance".into());
    }
    let msg = parse(message)?;
    if signatures.is_some_and(|s| s.len() != msg.num_required_signatures) {
        return Err("the number of signatures".into());
    }
    if signatures.is_some_and(|s| !msg.static_keys.iter().zip(s).all(|(k, s)| signed_by(k, message, s))) {
        return Err("a signature of the message".into());
    }
    // The accounts before are the ledger's.
    let address = |k: &Key| -> Result<Address, String> {
        let a: Address = k[..32].try_into().expect("32 bytes");
        if solana_key(&a) == *k { Ok(a) } else { Err("a write at no Solana address".into()) }
    };
    let named = st.before.iter().map(|b| address(&b.0)).collect::<Result<Vec<_>, _>>()?;
    if named.iter().collect::<BTreeSet<_>>().len() != named.len() || st.after.len() != named.len() {
        return Err("an account written twice".into());
    }
    let there = images;
    if !aside.marks.keys().all(|k| there.iter().any(|b| b.pubkey == *k)) {
        return Err("a number of an account that is not there".into());
    }
    let images = images_of(named.into_iter(), there)?;
    for ((_, was), image) in st.before.iter().zip(&images) {
        let there = there.iter().any(|b| b.pubkey == image.pubkey);
        let ok = match was {
            Some(a) => there && read(image, &aside.marks)? == *a,
            None => !there,
        };
        if !ok {
            return Err("an account before is not the ledger's".into());
        }
    }
    let calls = native_calls(st.calls.iter().map(|c| (&c.0, &c.2[..])))?;
    let w = walk_images(chain, message, images.into(), aside, &calls, run)?;
    let exits: Vec<(Asset, u64)> = w.exits.iter().map(|e| (NATIVE, e.amount)).collect();
    if (w.fee, &exits) != (st.fee, &st.exits) {
        return Err("the fee or the exits".into());
    }
    for (image, (k, a)) in w.after.iter().zip(&st.after) {
        if solana_key(&image.pubkey) != *k || read(image, &w.marks)? != *a {
            return Err("an account after".into());
        }
    }
    Ok(w)
}

/// The images of `named`, in order, empty where `before` has none. `before` may hold no other.
fn images_of(named: impl Iterator<Item = Address>, before: &[AccountInfoSnapshot]) -> Result<Vec<AccountInfoSnapshot>, String> {
    let images: Vec<_> = named.map(|k| before.iter().find(|a| a.pubkey == k).cloned().unwrap_or(absent(&k))).collect();
    if before.iter().any(|b| b.executable || images.iter().filter(|i| *i == b).count() != 1) {
        return Err("an image of an account the action does not write, or of a program".into());
    }
    Ok(images)
}

// --- The backend ---

/// The key of an agent under these terms: of the terms alone where receivers make its moves themselves, and of `shape` too where proofs show them.
pub fn agent_vk(terms: &agent::Terms, shape: Option<Root>) -> Digest {
    shape.map_or_else(|| terms.digest(), |s| step::wide(&agent::book::key(terms, s).bound_vk()))
}

/// What a receiver knows: the instances it may meet, and the circuits admitted for programs.
#[derive(Default)]
pub struct World {
    /// Public snapshots at the start of this batch. Speculative verification leaves them intact.
    pub hiding: HidingAccounts,
    /// wallet-authority depends on this engine. Register its checker at
    /// the node boundary, failing closed in receivers without that crate.
    pub wallet_authority: Option<fn(&Verifier<'_>, &Root, &Digest, &LegStatement, &[u8]) -> Result<(), String>>,
    /// The signed sum verified against this batch's admitted orders, scoped like the stake tables.
    pub flow: Option<Arc<super::shielded_amm::OpenedFlow>>,
    /// The local custody instance whose posted CALL refunds require a completed
    /// nonzero sparse execution. Absent on ordinary and legacy L1 receivers.
    pub posted_refunds: Option<Root>,
    pub chains: BTreeMap<Digest, Chain>,
    /// The same with the programs that were deployed on the instance ([`super::deployed`]), by the chain's digest: what signed messages run by. A message that L1's queue orders runs, or is shown not to, by
    /// [`Self::chains`], for L1 knows of no others.
    pub deployed: BTreeMap<Digest, Chain>,
    /// Receiver-approved DRGRIGHT openings, by instance digest and asset. Independent of proof order.
    pub sub_assets: BTreeMap<(Digest, Asset), (Key, u64)>,
    pub registry: Option<RefCell<AdmittedVkRegistry>>,
    /// The circuits admitted for treasuries' floors.
    pub floors: Option<RefCell<FloorRegistry>>,
    /// The statement by which a circuit replaces another in a contract with a bounty.
    pub ratchets: Option<RefCell<Ratchets>>,
    /// The statements by which a verifier is put in force in an account.
    pub verifiers: Option<RefCell<Statements>>,
    /// The brains that agents have, and the shape of the proofs of their moves where proofs show them.
    pub agents: agent::Host,
    /// The checkers of floors that instances name, by their digests.
    pub checkers: BTreeMap<Digest, Checker>,
    /// The instances whose batches are one proof.
    pub steps: BTreeMap<Digest, StepChain>,
    /// The keys of the proofs that show what ledgers inside a ledger did ([`child`]).
    pub tree: Option<Arc<super::step::fold::Keys>>,
    /// The name of the shape of the proofs of markets' orders that a batch's proof takes in ([`fission_child`]).
    pub market: Option<Root>,
    /// Independently pinned descriptor digests for CLMM and taker-only orderbook, in that order.
    pub venue_shapes: Option<[Root; 2]>,
    /// The receiver's shared book, its bound verifier key, the notes account
    /// and the token whose residual may close against it.
    pub shared_clob: Option<(Root, Root, Root, Asset)>,
    /// Descriptor of the public three-good clearing book, pinned by the receiver.
    pub root_clearing: Option<Root>,
    /// The wallets' device keys.
    pub devices: DeviceKeys,
    /// The digest of the sealed key of the wallets' book, whose steps this receiver makes itself.
    pub wallet_book: Option<Address>,
    /// The language models gates ask, by their commitments.
    pub screens: Screens,
    /// The tables of stakes of the receiver's own instance as L1 has them, by their epochs: what its book may say of them.
    pub tables: BTreeMap<u64, Weights>,
    /// The chains that the receiver follows, by which it reads what a market's number is.
    pub seen: super::market_evidence::Seen,
    /// The circuits of batches admitted for [`Proof::EvmAccount`], by `LoadedSlabCircuit::digest50`.
    pub evm_circuits: BTreeMap<Digest, Arc<LoadedSlabCircuit>>,
    /// The doors at which receivers of an Ethereum-state account's token come in, by their venues' digests: each as it was in the course of the batch, the last as it is now. The issuer may speak
    /// between two legs, and whoever came in before that came in.
    pub doors: BTreeMap<Digest, Vec<OpenDoor>>,
}

/// A venue, with its issuer's words for the era.
#[derive(Clone, Debug)]
pub struct OpenDoor {
    pub venue: super::credentials::Venue,
    pub heartbeats: Vec<crate::uniform_blind_vc::IssuerEraHeartbeat>,
    pub era: u64,
}

impl OpenDoor {
    /// The door as whoever checks a leg of `slot` has it.
    pub fn at(&self, slot: u64) -> evm_vk_account::Door<'_> {
        let standing = super::credentials::Standing { heartbeats: &self.heartbeats, wheel: None, era: self.era, slot, sets: None };
        evm_vk_account::Door { venue: &self.venue, standing }
    }
}

impl World {
    /// Register a single home and kind. A bearer right cannot also name an ordinary mint.
    pub fn register_sub_asset(&mut self, chain: &Chain, home: Key, kind: u64) -> Result<Asset, String> {
        let a = super::scoring_dealer::derive_drg_right_sub_asset(&home, kind);
        let key = (chain.digest(), a);
        if chain.is_bridged(a) || chain.assets.values().any(|&mint| mint == a)
            || self.sub_assets.get(&key).is_some_and(|previous| *previous != (home, kind))
        {
            return Err("the asset already has another issuer".into());
        }
        self.sub_assets.insert(key, (home, kind));
        Ok(a)
    }

    /// Know the door `d`, and return the digest its venue goes by.
    pub fn add_door(&mut self, d: OpenDoor) -> Digest {
        let of = d.venue.digest();
        self.doors.insert(of, vec![d]);
        of
    }

    /// Admit the circuit of a batch for [`Proof::EvmAccount`].
    pub fn add_evm_circuit(&mut self, circuit: LoadedSlabCircuit) -> Digest {
        let d = *circuit.digest50();
        self.evm_circuits.insert(d, Arc::new(circuit));
        d
    }

    /// Know `chain`, and return the digest it goes by.
    pub fn add(&mut self, chain: Chain) -> Digest {
        let d = chain.digest();
        self.chains.insert(d, chain);
        d
    }

    /// Know the checker of floors `c`, and return the digest it goes by.
    pub fn add_checker(&mut self, c: Checker) -> Digest {
        let d = c.digest();
        self.checkers.insert(d, c);
        d
    }

    /// Know `chain`, whose batches are one proof, and return the digest it goes by.
    pub fn add_step(&mut self, chain: StepChain) -> Digest {
        let d = chain.digest();
        self.steps.insert(d, chain);
        d
    }

    /// The child `id`, if its code is `code`.
    fn child(&self, id: &Digest, code: &Digest) -> Result<&Chain, String> {
        self.chains.values().find(|c| c.id == *id && c.code() == *code).ok_or_else(|| "an instance this receiver does not know".into())
    }

    /// The child `id` whose batches are one proof, if its code is `code`.
    fn step_child(&self, id: &Digest, code: &Digest) -> Result<&StepChain, String> {
        self.steps.values().find(|c| c.id == *id && c.code(self) == Some(*code)).ok_or_else(|| "an instance this receiver does not know".into())
    }
}

/// The verifiers of one instance's kernel.
pub struct Verifier<'a> {
    pub(super) batches: Option<&'a evm_vk_account::BatchMemo>,
    /// Successive legs in this batch see the preceding verified state.
    pub(super) hiding: RefCell<HidingAccounts>,
    pub world: &'a World,
    pub form: Form<'a>,
    /// Why the last proof was refused.
    pub why: RefCell<Option<String>>,
    pub stripped: Stripped,
    /// The orders seen so far, which whoever uses the verifier of a step ledger settles.
    pub orders: fission::Book,
}

/// Whose ledger the statements are of.
#[derive(Clone, Copy)]
pub enum Form<'a> {
    Kernel(&'a Chain),
    /// A step ledger's. It knows a digest by its first 32 bytes, and a statement by the digest its program makes of it, which
    /// names the instance.
    Step(&'a StepChain),
}

/// What a verifier does with a leg whose signatures are stripped ([`Proof::PqStripped`]).
pub enum Stripped {
    /// No aggregate is at hand: the leg is no proof.
    Refuse,
    /// Accept it and keep what it claims, for an aggregate checked afterwards.
    Collect(RefCell<Vec<SigClaim>>),
    /// Accept it when an aggregate already proved every signature it claims.
    Proven(Proven),
}

/// What the holder of a key signs in the step ledger `inst` to give its account another, done under `tx`.
pub(super) fn step_consent(inst: &Root, tx: &Digest) -> Digest {
    digest50(b"solana-squared.step-consent/v1", &[&step::wide(inst), tx])
}

impl<'a> Verifier<'a> {
    pub fn new(world: &'a World, chain: &'a Chain) -> Self {
        Self::of(world, Form::Kernel(chain), Stripped::Refuse)
    }

    pub fn of(world: &'a World, form: Form<'a>, stripped: Stripped) -> Self {
        let mut orders = fission::Book::default();
        orders.flow = RefCell::new(world.flow.clone());
        Verifier { batches: None, hiding: RefCell::new(world.hiding.clone()), world, form, why: RefCell::default(), stripped, orders }
    }

    /// A digest of the engine as the ledger names it.
    fn name(&self, d: &Digest) -> Digest {
        match self.form {
            Form::Kernel(_) => *d,
            Form::Step(_) => step::wide(&step::short(d)),
        }
    }

    /// The ledger, for what is signed of it and of no one statement.
    fn ledger(&self) -> Digest {
        match self.form {
            Form::Kernel(chain) => chain.digest(),
            Form::Step(of) => step::wide(&of.instance()),
        }
    }

    /// What the holder of the key `vk` signs of the statement of a leg.
    fn usage(&self, vk: &Digest, st: &LegStatement) -> Digest {
        match self.form {
            Form::Kernel(_) => st.digest(),
            Form::Step(of) => step::claims::leg_usage(&of.instance(), vk, st),
        }
    }

    /// What the holder of a key signs to give its account another, done under `tx`.
    pub fn consent(&self, tx: &Digest) -> Digest {
        match self.form {
            Form::Kernel(_) => *tx,
            Form::Step(of) => step_consent(&of.instance(), tx),
        }
    }

    /// The identity of the child whose account is at `key`.
    fn child_id(&self, key: &Key) -> Digest {
        match self.form {
            Form::Kernel(chain) => chain.child_id(key),
            Form::Step(of) => of.child_id(key),
        }
    }

    /// The step ledger whose claims these are: only there are orders settled.
    fn step_ledger(&self) -> Result<&'a StepChain, String> {
        match self.form {
            Form::Step(of) => Ok(of),
            Form::Kernel(_) => Err("orders are settled with a step ledger's claims".into()),
        }
    }

    fn solana(&self, st: &SvmStatement, p: &SolanaProof) -> Result<(), String> {
        match self.form {
            Form::Kernel(chain) => p.verify(chain, st),
            Form::Step(_) => Err("a step ledger's evidence is a claim".into()),
        }
    }

    /// A verifier that accepts stripped legs and collects their claims: whoever uses it must check an
    /// aggregate of them before it accepts what the kernel did ([`super::batch::receive`]).
    pub fn collecting(world: &'a World, chain: &'a Chain) -> Self {
        Self::of(world, Form::Kernel(chain), Stripped::Collect(RefCell::default()))
    }

    /// A verifier for one step of a batch whose aggregate proved `proven`
    /// ([`pq_wallet::Aggregate::proven`]): what a court judges a step of a stripped batch with
    /// ([`super::refutes`]).
    pub fn proven(world: &'a World, chain: &'a Chain, proven: Proven) -> Self {
        Self::of(world, Form::Kernel(chain), Stripped::Proven(proven))
    }

    fn ok(&self, r: Result<(), String>) -> bool {
        r.map_err(|e| *self.why.borrow_mut() = Some(e)).is_ok()
    }

    /// Leave the signatures a stripped leg claims to the batch's aggregate.
    fn leave(&self, mut claims: Vec<SigClaim>) -> Result<(), String> {
        match &self.stripped {
            _ if claims.is_empty() => Ok(()),
            Stripped::Collect(kept) => {
                kept.borrow_mut().append(&mut claims);
                Ok(())
            }
            Stripped::Proven(proven) if claims.iter().all(|x| proven.holds(x)) => Ok(()),
            Stripped::Proven(_) => Err("a stripped leg the aggregate does not prove".into()),
            Stripped::Refuse => Err("a stripped leg where no aggregate is checked".into()),
        }
    }

    fn check_program(&self, vk: &Digest, st: &LegStatement, p: &ProgramProof) -> Result<(), String> {
        let desc = VkDesc::Program { prog: p.prog, circuit: p.circuit, owner: p.owner };
        if self.name(&desc.digest()) != *vk {
            return Err("a proof under another key".into());
        }
        if [p.before, p.after].map(|v| self.name(&cell_commitment(v))) != [st.before, st.after] {
            return Err("the program's states are not the commitments".into());
        }
        let usage = self.usage(vk, st);
        if !signed_by(&p.owner, &usage, &p.signature) {
            return Err("the owner's signature".into());
        }
        let registry = self.world.registry.as_ref().ok_or("no registry of circuits")?.borrow();
        let a = registry.key(&p.prog, &p.circuit).ok_or("a circuit not admitted for the program")?;
        a.key().verify_for(&usage, p.before, p.after, registry.profile(), &p.proof).map_err(|e| format!("{e:?}"))
    }

    fn check_vault(&self, vk: &Digest, st: &LegStatement, p: &VaultProof) -> Result<(), String> {
        if self.name(&p.desc().digest()) != *vk {
            return Err("a proof under another key".into());
        }
        if [p.before, p.after].map(|v| self.name(&vault::commitment(v))) != [st.before, st.after] {
            return Err("the counts are not the commitments".into());
        }
        let moved: i128 = st.deltas.iter().map(|d| d.delta as i128).sum();
        if st.deltas.iter().any(|d| d.asset != NATIVE && d.delta != 0) || moved != p.before as i128 - p.after as i128 {
            return Err("the leg does not move what the count does".into());
        }
        let usage = self.usage(vk, st);
        if !signed_by(&p.owner, &usage, &p.signature) {
            return Err("the owner's signature".into());
        }
        self.world.floors.as_ref().ok_or("no registry of floors")?.borrow().verify(p, &usage)
    }

    fn check_instance(&self, vk: &Digest, st: &LegStatement, p: &InstanceProof) -> Result<(), String> {
        if VkDesc::Instance(p.chain).digest() != *vk {
            return Err("a batch of another instance".into());
        }
        if tx_digest(&p.message) != st.tx {
            return Err("a batch settled in another transaction".into());
        }
        let child = self.world.child(&self.child_id(&st.key), &p.chain)?;
        let got = receive(self.world, child, &p.batch, &st.before).map_err(|e| format!("the child's batch: {e:?}"))?;
        if got.post.commitment() != st.after {
            return Err("the child's state after".into());
        }
        // What the leg moves is what the child's vault gained.
        let assets: BTreeSet<Asset> =
            st.deltas.iter().map(|d| d.asset).chain(p.batch.pre.vault.iter().chain(&got.post.vault).map(|e| e.0)).collect();
        for a in assets {
            let moved: i128 = st.deltas.iter().filter(|d| d.asset == a).map(|d| d.delta as i128).sum();
            if moved != super::net(&got.post.vault, a) - super::net(&p.batch.pre.vault, a) {
                return Err("the leg does not move what the child's vault gained".into());
            }
        }
        let address: Address = st.key[..32].try_into().expect("32 bytes");
        if bridged_with(&p.message, &address)? != (p.batch.deposits.clone(), got.exits) {
            return Err("the transaction does not make the child's deposits and pay its exits".into());
        }
        Ok(())
    }

    fn check_step(&self, vk: &Digest, st: &LegStatement, p: &StepProof) -> Result<(), String> {
        if self.name(&VkDesc::Step(p.chain).digest()) != *vk {
            return Err("a batch of another instance".into());
        }
        let tx = match self.form {
            Form::Kernel(_) => tx_digest(&p.message),
            Form::Step(of) => {
                let solana = of.solana.as_ref().and_then(|d| self.world.chains.get(d)).ok_or("a parent that runs no messages")?;
                step::wide(&step::claims::message_tx(solana, &p.message, &p.called)?)
            }
        };
        if tx != st.tx {
            return Err("a batch settled in another transaction".into());
        }
        let child = self.world.step_child(&self.child_id(&st.key), &p.chain)?;
        let address: Address = st.key[..32].try_into().expect("32 bytes");
        // The parent's own message is what the child took in and paid.
        let (deposits, exits) = bridged_with(&p.message, &address)?;
        let sum = |l: &mut dyn Iterator<Item = u64>| l.map(|n| n as i128).sum::<i128>();
        let gained = sum(&mut deposits.iter().map(|d| d.amount)) - sum(&mut exits.iter().map(|e| e.amount));
        if st.deltas.iter().any(|d| d.asset != NATIVE) || st.deltas.iter().map(|d| d.delta as i128).sum::<i128>() != gained {
            return Err("the leg does not move what the child's vault gained".into());
        }
        child.verify(self.world, &st.before, &st.after, &deposits, &exits, &p.batch, &p.claims)
    }

    fn check_qwen_gate(&self, vk: &Digest, st: &LegStatement, p: &GateLeg) -> Result<(), String> {
        if self.name(&p.key.digest()) != *vk {
            return Err("a move of another gate".into());
        }
        if self.name(&p.before.commitment()) != st.before {
            return Err("not the gate's state".into());
        }
        let ledger = match self.form {
            Form::Kernel(chain) => &chain.id,
            Form::Step(of) => &of.id,
        };
        let at = qwen_gate::Place { ledger: qwen_gate::address_of(ledger)?, gate: qwen_gate::address_of(&st.key)? };
        let (after, flow) = p.before.step(&p.key, &at, st.slot, &self.world.screens, &p.action)?;
        if self.name(&after.commitment()) != st.after {
            return Err("the gate's state after".into());
        }
        let moved = flow.taken as i128 - flow.paid.iter().map(|e| e.1 as i128).sum::<i128>();
        if st.deltas.iter().any(|d| d.asset != NATIVE && d.delta != 0) || st.deltas.iter().map(|d| d.delta as i128).sum::<i128>() != moved {
            return Err("the leg does not move what the gate does".into());
        }
        if !flow.paid.is_empty() && !self.pays(st, &at.gate, &flow.paid, &p.opening)? {
            return Err("the transaction pays somebody else".into());
        }
        match qwen_gate::signer(&p.key, &p.action) {
            Some(devices) => pq_wallet::check_signed(&self.world.devices, devices, &self.usage(vk, st), &p.approval),
            None => Ok(()),
        }
    }

    /// Whether what leaves the account at `gate` in the leg's transaction are the exits `paid`, in order (Lean `Gate.pays`).
    fn pays(&self, st: &LegStatement, gate: &Address, paid: &[(Address, u64)], opening: &Opening) -> Result<bool, String> {
        match (self.form, opening) {
            // The gate is the only account the transaction touches, so none shares its exits.
            (Form::Step(_), Opening::Salt(salt)) => {
                let exits: Vec<_> = paid.iter().map(|(to, n)| Exit::pay(*to, *n).crossing()).collect();
                Ok(step::wide(&step::tx_of(salt, &exits, std::iter::once(step::short(&st.key)))) == st.tx)
            }
            (Form::Kernel(_), Opening::Message(m)) if tx_digest(m) == st.tx => {
                let out = moves(&parse(m)?)?.into_iter().filter(|m| m.source() == gate);
                let exits = out.map(|m| if let Move::Exit { exit, .. } = m { Some((exit.recipient, exit.amount)) } else { None });
                Ok(exits.collect::<Option<Vec<_>>>().is_some_and(|l| l == paid))
            }
            _ => Err("not the transaction".into()),
        }
    }

    /// Whether the first circuit of a contract with these terms is admitted for their floor, on a certificate that is there: one that this
    /// receiver remembers is not one that all of them do.
    fn check_first(&self, floor: &Digest, vk: &Digest, terms: &Terms, admission: Option<&(Vec<u64>, Vec<u8>)>) -> Result<(), String> {
        if self.name(&terms.digest()) != *vk || self.name(&terms.floor_digest()) != *floor {
            return Err("a proof of another floor or key".into());
        }
        if self.world.ratchets.as_ref().ok_or("no interface of improvements")?.borrow().digest() != terms.ratchets {
            return Err("terms with a statement of improvements that this receiver does not have".into());
        }
        let mut floors = self.world.floors.as_ref().ok_or("no registry of floors")?.borrow_mut();
        let (statement, cert) = admission.ok_or("a contract without the certificate of its first circuit")?;
        let (of, circuit) = floors.interface().claim_of_statement(statement).map_err(|e| format!("{e:?}"))?;
        if floors.interface().digest() != terms.admits || of != terms.floor || super::bounty::circuit_name(&circuit) != terms.genesis {
            return Err("a certificate of another circuit or floor".into());
        }
        super::bounty::direct(&circuit)?;
        floors.admit(&of, &circuit, cert).map(|_| ()).map_err(|e| format!("{e:?}"))
    }

    /// Whether the account of the leg `st` began with the commitment `first`. An account's address has what it began with in it, and nobody makes one at
    /// another's, so this is how a leg knows: what is claimed when an account is made is its key and its floor, and not its commitment.
    fn began(&self, st: &LegStatement, vk: &Digest, floor: &Digest, first: &Digest) -> Result<(), String> {
        self.step_ledger()?;
        let home = step::home_of(&step::short(vk), Some(&step::short(floor)), &step::short(first), 0);
        if st.key == step::wide(&home) { Ok(()) } else { Err("an account that did not begin as its terms say".into()) }
    }

    fn check_floor(&self, floor: &Digest, vk: &Digest, p: Option<&Proof>) -> Result<(), String> {
        if let Some(Proof::AgileFirst(first)) = p {
            if self.name(&first.terms.digest()) != *vk || self.name(&first.terms.floor_digest()) != *floor {
                return Err("a proof of another floor or key".into());
            }
            return first.check(&mut self.world.verifiers.as_ref().ok_or("no statements about verifiers")?.borrow_mut());
        }
        let Some(Proof::Floor { desc, admission }) = p else { return Err("no proof of the floor".into()) };
        if let VkDesc::Agent(terms, mind, None) = desc {
            // Every update is the rule's: there is nothing to prove of a key that is the rule's name and its terms.
            let same = self.name(&terms.digest()) == *vk && self.name(&terms.floor_digest()) == *floor;
            return if same && terms.fits() && terms.suits(mind) { Ok(()) } else { Err("not the terms of an agent".into()) };
        }
        if let VkDesc::KernelBounty(terms) = desc {
            let same = self.name(&terms.digest()) == *vk && self.name(&terms.floor_digest()) == *floor;
            return if same && terms.fits() { Ok(()) } else { Err("not the terms of a kernel bounty".into()) };
        }
        if let VkDesc::KernelFloor(terms) = desc {
            let same = self.name(&terms.digest()) == *vk && self.name(&terms.floor_digest()) == *floor;
            return if same && terms.kernel.fits() { Ok(()) } else { Err("not the terms of a kernel under a floor".into()) };
        }
        if let VkDesc::Bounty(terms) = desc {
            return self.check_first(floor, vk, terms, admission.as_ref());
        }
        let (VkDesc::Program { prog: of, circuit, .. } | VkDesc::Vault { floor: of, circuit, .. }) = desc else {
            return Err("no proof of the floor".into());
        };
        if self.name(&desc.digest()) != *vk || self.name(of) != *floor {
            return Err("a proof of another floor or key".into());
        }
        if matches!(desc, VkDesc::Vault { .. }) {
            let floors = self.world.floors.as_ref().ok_or("no registry of floors")?;
            if let Some((statement, cert)) = admission {
                floors.borrow_mut().admit_statement(statement, cert).map_err(|e| format!("{e:?}"))?;
            }
            return floors.borrow().key(of, circuit).map(|_| ()).ok_or("the circuit is not admitted for the floor".into());
        }
        let registry = self.world.registry.as_ref().ok_or("no registry of circuits")?;
        if let Some((statement, cert)) = admission {
            registry.borrow_mut().admit_statement(statement, cert).map_err(|e| format!("{e:?}"))?;
        }
        registry.borrow().key(of, circuit).map(|_| ()).ok_or("the circuit is not admitted for the floor".into())
    }
}

impl Backend<Proof> for Verifier<'_> {
    fn sub_asset_owner(&self, a: Asset) -> Option<(Key, u64)> {
        let Form::Kernel(chain) = self.form else { return None };
        let owner = self.world.sub_assets.get(&(chain.digest(), a))?;
        (!chain.is_bridged(a) && !chain.assets.values().any(|&mint| mint == a)).then_some(*owner)
    }

    fn builtin(&self, st: &SvmStatement, p: &Proof) -> bool {
        self.ok(match p {
            Proof::Solana(p) if p.runs.is_empty() => self.solana(st, p),
            _ => Err("not conservation steps alone".into()),
        })
    }

    fn bytecode(&self, st: &SvmStatement, p: &Proof) -> bool {
        self.ok(match p {
            Proof::Solana(p) => self.solana(st, p),
            _ => Err("not a Solana transaction's proof".into()),
        })
    }

    fn leg(&self, vk: &Digest, st: &LegStatement, p: &Proof) -> bool {
        // Whose holder signs what the leg states, and so its transaction. An order, a quote, a recovery and a voucher are good in any.
        let signs = match p {
            Proof::Signed { .. } | Proof::Program(_) | Proof::Vault(_) | Proof::PqSigned { .. } | Proof::PqStripped { .. } => true,
            Proof::GuardedWallet(p) | Proof::WalletBook(p) => p.action == WalletMove::Spend,
            _ => false,
        };
        let ok = self.ok(match p {
            Proof::Signed { desc: desc @ VkDesc::Signer(pk), signature } if self.name(&desc.digest()) == *vk => {
                if signed_by(pk, &self.usage(vk, st), signature) { Ok(()) } else { Err("the key's signature".into()) }
            }
            Proof::Program(p) => self.check_program(vk, st, p),
            Proof::Vault(p) => self.check_vault(vk, st, p),
            // A child of actions has states of 50 bytes, which a step ledger's commitments are not.
            Proof::Instance(_) if matches!(self.form, Form::Step(_)) => Err("a child of actions of a step ledger".into()),
            Proof::Instance(p) => self.check_instance(vk, st, p),
            Proof::Step(p) => self.check_step(vk, st, p),
            Proof::Gate(p) if gate::key_digest() == *vk => match self.form {
                Form::Kernel(chain) => gate::verify(st, p, chain.profile),
                Form::Step(_) => Err("a step ledger's transactions have no message for a gate to pay by".into()),
            },
            Proof::QwenGate(p) => self.check_qwen_gate(vk, st, p),
            Proof::FissionedPool(p) if self.name(&p.key.digest()) == *vk => self.step_ledger().and_then(|of| self.orders.pool(st, p, of.profile)),
            Proof::ProvedPool(p) if step::wide(&fission_child::key_of(&p.key, p.shape).vk()) == *vk => {
                self.step_ledger().and_then(|_| self.orders.proved(st, p, self.world.market, self.world.venue_shapes))
            }
            Proof::Ordered(f) if step::wide(&f.vk) == *vk => self.step_ledger().and_then(|of| self.orders.ordered(&of.instance(), vk, st, f)),
            Proof::FissionedClmm(p) if self.name(&p.proof.key.digest()) == *vk => self.step_ledger().and_then(|of| self.orders.clmm(st, p, of.profile)),
            Proof::ClmmRange(p) if self.name(&p.key.digest()) == *vk => self.step_ledger().and_then(|of| p.verify(&step::wide(&of.instance()), st)),
            Proof::FissionedOrderbook(p) if self.name(&p.key.digest()) == *vk => {
                self.step_ledger().and_then(|of| self.orders.orderbook(st, p, of.profile))
            }
            Proof::Limited(l) if self.name(&VkDesc::Signer(l.filled.signer).digest()) == *vk => {
                self.step_ledger().and_then(|of| self.orders.limited(&step::wide(&of.instance()), st, l))
            }
            Proof::LobMaker(m) if self.name(&VkDesc::Signer(m.signer).digest()) == *vk => {
                self.step_ledger().and_then(|of| self.orders.quoted(&step::wide(&of.instance()), st, m))
            }
            Proof::HidingShielded(p) => self.step_ledger().and_then(|of| {
                self.hiding.borrow_mut().verify(of, vk, st, p)
            }),
            Proof::Shielded(p) if self.name(&p.key.digest()) == *vk => {
                let (inst, profile) = match self.form {
                    Form::Step(of) => (of.instance(), of.profile),
                    Form::Kernel(chain) => (step::short(&chain.digest()), chain.profile),
                };
                super::note_box::verify_shield(p, &inst, st, &self.orders, profile)
            }
            Proof::NoteBox(b) if self.name(&super::note_box::note_box_digest()) == *vk => self.step_ledger().and_then(|_| b.verify(st, &self.orders)),
            Proof::ReverseOrder(p) if self.name(&super::reverse_order::reverse_order_digest()) == *vk => {
                self.step_ledger().and_then(|of| p.verify(&of.instance(), st, &self.world.seen, &self.orders))
            }
            Proof::Collection(p) if self.name(&p.key.digest()) == *vk => {
                self.step_ledger().and_then(|of| p.verify(&|d| self.name(d), st, of.profile))
            }
            Proof::Child(p) if p.code.digest() == *vk => self.step_ledger().and_then(|of| p.verify(self.world, of, vk, st)),
            Proof::Lane(p) if self.name(&p.key.digest()) == *vk => self.step_ledger().and_then(|of| p.check(&of.instance(), st, &self.usage(vk, st))),
            Proof::Panel(p) if step::wide(&p.terms.vk()) == *vk => self.step_ledger().and_then(|_| p.check(st, &step::narrow(&self.usage(vk, st)).ok_or("not a leg's digest")?)),
            Proof::Book(p) if self.name(&VkDesc::Book.digest()) == *vk => self.step_ledger().and_then(|of| p.check(&of.instance(), st, &self.world.tables)),
            Proof::Filled(f) if self.name(&VkDesc::Signer(f.signer).digest()) == *vk => {
                self.step_ledger().and_then(|of| self.orders.filled(&step::wide(&of.instance()), st, f))
            }
            Proof::PqSigned { desc: desc @ VkDesc::PqWallet(keyset), approval } if self.name(&desc.digest()) == *vk => {
                pq_wallet::check_signed(&self.world.devices, keyset, &self.usage(vk, st), approval)
            }
            Proof::PqStripped { desc: desc @ VkDesc::PqWallet(keyset), approval } if self.name(&desc.digest()) == *vk => {
                pq_wallet::claims_of(&self.world.devices, keyset, &self.usage(vk, st), approval).and_then(|c| self.leave(c))
            }
            Proof::Agile(p) if self.name(&p.terms.digest()) == *vk => self.began(st, &p.terms.digest(), &p.terms.floor_digest(), &p.terms.first).and_then(|()| {
                let mut verifiers = self.world.verifiers.as_ref().map(RefCell::borrow_mut);
                p.check(verifiers.as_deref_mut(), &|d| self.name(d), st, &self.usage(vk, st))
            }),
            Proof::Bounty(p) if self.name(&p.terms.digest()) == *vk => {
                self.began(st, &p.terms.digest(), &p.terms.floor_digest(), &p.terms.first()).and_then(|()| {
                    let mut ratchets = self.world.ratchets.as_ref().map(RefCell::borrow_mut);
                    p.check(ratchets.as_deref_mut(), &|d| self.name(d), st, &self.usage(vk, st))
                })
            }
            Proof::KernelBounty(p) if self.name(&p.terms.digest()) == *vk => {
                self.step_ledger().and_then(|_| p.check(&|d| self.name(d), st, &self.usage(vk, st)))
            }
            Proof::KernelFloor(p) if self.name(&p.terms().digest()) == *vk => {
                self.step_ledger().and_then(|_| p.check(&|d| self.name(d), st, &self.usage(vk, st)))
            }
            Proof::PolytopeCover(p) if self.name(&p.bearer_vk()) == *vk => p.check_bearer(st, matches!(self.form, Form::Step(_))),
            Proof::DarkLadder(p) if self.name(&p.key.bearer_vk()) == *vk => p.check_bearer(st, matches!(self.form, Form::Step(_))),
            Proof::PolytopeCover(p) if step::wide(&p.vk()) == *vk => self.step_ledger().and_then(|_| p.check(st)),
            Proof::ScoringDealer(p) if self.name(&p.key.digest()) == *vk => p.check(&|d| self.name(d), st),
            Proof::DarkLadder(p) if self.name(&p.key.digest()) == *vk => {
                p.checked_trade(&|d| self.name(d), st, &self.usage(vk, st)).map(|trade| {
                    if let (Form::Step(_), Some((asset, lamports, tokens))) = (&self.form, trade) {
                        self.orders.traded(st.tx, asset, lamports, tokens);
                    }
                })
            }
            Proof::AutopoieticVenue(p) if self.name(&p.key.digest()) == *vk => match self.form {
                // A trade of the venue's may be what a flow curve's batch crossed its residual with: a step ledger's receiver looks at a transaction's legs together.
                Form::Step(of) => p.check(&|d| self.name(d), st, &of.instance(), &self.world.seen).map(|()| {
                    if let Some((asset, lamports, tokens)) = p.trade_of(st) {
                        self.orders.traded(st.tx, asset, lamports, tokens);
                    }
                }),
                Form::Kernel(chain) => p.check_kernel(st, &step::short(&chain.digest()), &self.world.seen),
            },
            Proof::EvmAccount(p) if self.name(&p.terms.vk()) == *vk => {
                let doors = p.terms.venue.and_then(|v| self.world.doors.get(&v)).map_or(&[][..], Vec::as_slice);
                let at = |door: Option<&OpenDoor>| {
                    p.proof.check_in_draft(&p.terms, st, door.map(|d| d.at(st.slot)), &self.world.evm_circuits, &|d| self.name(d), self.batches)
                        .map(|_| ())
                        .map_err(|e| format!("evm account leg: {e:?}"))
                };
                let now = at(doors.last());
                doors.iter().rev().skip(1).fold(now, |said, before| said.or_else(|e| at(Some(before)).map_err(|_| e)))
            }
            Proof::BasketMarket(p) if self.name(&p.key.digest()) == *vk => p.verify(&self.ledger(), &|d| self.name(d), st).and_then(|rest| {
                // Only a step ledger's receiver looks at a transaction's legs together.
                match self.form {
                    Form::Step(_) => Ok(self.orders.stores_owe(st, &rest)),
                    Form::Kernel(_) if rest.is_empty() => Ok(()),
                    Form::Kernel(_) => Err("the leg does not move what the deposits do".into()),
                }
            }),
            Proof::BasketStore(s) if self.name(&s.digest()) == *vk => self.step_ledger().and_then(|_| self.orders.store(st, s)),
            Proof::ProvedAgent(p) if self.world.agents.shape_of(&p.before.mind).is_some_and(|s| self.name(&agent_vk(&p.terms, Some(s))) == *vk) => self.step_ledger().and_then(|of| {
                p.check_step(&|d| self.name(d), &self.world.agents, st)?;
                // A move that nobody could prove would keep its batch, and all after it, from being settled.
                let brain = match &p.before.mind {
                    agent::Mind::Vk(k) => self.world.agents.brain(k),
                    _ => None,
                };
                agent::provable(&p.terms, &p.before.mind, brain.map(AsRef::as_ref))?;
                p.run_shown(&step::closing::Place { tx: step::short(&st.tx), nonce: st.nonce, slot: st.slot, key: step::short(&st.key), inst: of.instance() }, brain).map(|_| ())
            }),
            Proof::Agent(p) if self.name(&p.terms.digest()) == *vk => self.step_ledger().and_then(|_| {
                let rest = p.check_step(&|d| self.name(d), &self.world.agents, st)?;
                self.orders.stores_owe(st, &rest);
                Ok(())
            }),
            Proof::Partition(p) if self.name(&p.key.digest()) == *vk => self.step_ledger().and_then(|of| p.verify(&of.instance(), st, &self.world.seen, of.profile)),
            Proof::Dispatch(p) if self.name(&p.key.digest()) == *vk => self.step_ledger().and_then(|of| p.verify(&of.instance(), st, of.profile)),
            Proof::PayWord(p) if self.name(&p.channel.digest()) == *vk => p.check(&|d| self.name(d), st, &self.usage(vk, st)),
            Proof::WalletAuthority(bytes) => self.step_ledger().and_then(|of| {
                let verify = self.world.wallet_authority.ok_or("no native wallet verifier")?;
                verify(self, &of.instance(), vk, st, bytes)
            }),
            Proof::GuardedWallet(p) if self.name(&p.policy.digest()) == *vk => {
                p.check(&self.world.devices, &|d| self.name(d), st, &self.usage(vk, st)).and_then(|c| self.leave(c))
            }
            Proof::WalletBook(p) if self.world.wallet_book.is_some_and(|k| VkDesc::WalletBook(k).digest() == *vk) => {
                let shown = self.step_ledger().map(|of| Shown::live(&of.instance(), vk, st, (**p).clone()));
                shown.and_then(|s| s.check(&self.world.devices)).and_then(|c| self.leave(c))
            }
            Proof::House(p) if self.name(&p.key.digest()) == *vk => {
                self.step_ledger().and_then(|of| p.check(&of.instance(), of.solana.as_ref().and_then(|d| self.world.chains.get(d)), &self.world.devices, &self.orders, st))
            }
            _ => Err("not a proof under the account's key".into()),
        });
        if ok && signs {
            self.orders.signs(st.tx, st.key);
        }
        ok
    }

    fn handover(&self, vk: &Digest, tx: &Digest, _: &Key, _: u64, _: &Digest, p: &Proof) -> bool {
        // The digest signed is of the account, its nonce and the next key.
        let signed = self.consent(tx);
        match p {
            Proof::Signed { desc, signature } => {
                self.name(&desc.digest()) == *vk && desc.authority().is_some_and(|pk| signed_by(pk, &signed, signature))
            }
            Proof::PqSigned { desc: desc @ VkDesc::PqWallet(keyset), approval } => {
                self.name(&desc.digest()) == *vk && pq_wallet::check_signed(&self.world.devices, keyset, &signed, approval).is_ok()
            }
            _ => false,
        }
    }

    fn floor(&self, floor: &Digest, vk: &Digest, p: Option<&Proof>) -> bool {
        self.ok(self.check_floor(floor, vk, p))
    }
}

/// An instruction before it is in a message: its program, its accounts (address, signer, writable),
/// its data.
#[derive(Clone, Debug)]
pub struct Instruction {
    pub program: Address,
    pub accounts: Vec<(Address, bool, bool)>,
    pub data: Vec<u8>,
}

/// The legacy message `payer` signs first to run `instructions` in the instance `chain`.
pub fn message(chain: &Chain, nonce: u64, payer: &Address, instructions: &[Instruction]) -> Vec<u8> {
    let mut keys: Vec<(Address, bool, bool)> = vec![(*payer, true, true)];
    let programs = instructions.iter().map(|i| (i.program, false, false));
    for (k, signer, writable) in instructions.iter().flat_map(|i| i.accounts.iter().copied()).chain(programs) {
        match keys.iter_mut().find(|e| e.0 == k) {
            Some(e) => (e.1, e.2) = (e.1 | signer, e.2 | writable),
            None => keys.push((k, signer, writable)),
        }
    }
    // Signers first, the writable ones first among each; the payer stays at the head.
    keys.sort_by_key(|e| (!e.1, !e.2));
    let count = |f: &dyn Fn(&(Address, bool, bool)) -> bool| keys.iter().filter(|e| f(e)).count() as u8;
    let at = |k: &Address| keys.iter().position(|e| e.0 == *k).expect("a named account") as u8;
    let len = |out: &mut Vec<u8>, n: usize| {
        assert!(n < 1 << 14, "a list of a message");
        if n < 0x80 { out.push(n as u8) } else { out.extend([n as u8 | 0x80, (n >> 7) as u8]) }
    };
    let mut out = vec![count(&|e| e.1), count(&|e| e.1 && !e.2), count(&|e| !e.1 && !e.2)];
    len(&mut out, keys.len());
    keys.iter().for_each(|e| out.extend(e.0));
    out.extend(chain.lifetime(nonce));
    len(&mut out, instructions.len());
    for i in instructions {
        out.push(at(&i.program));
        len(&mut out, i.accounts.len());
        out.extend(i.accounts.iter().map(|a| at(&a.0)));
        len(&mut out, i.data.len());
        out.extend(&i.data);
    }
    out
}

/// The accounts a message names, in its order.
pub fn message_accounts(message: &[u8]) -> Result<Vec<Address>, String> {
    Ok(parse(message)?.static_keys.to_vec())
}

/// The accounts a message names that are Solana accounts of the ledger: not programs, and not the
/// accounts of `calls`.
pub fn ledger_accounts(chain: &Chain, message: &[u8], calls: &[Key]) -> Result<Vec<Address>, String> {
    let msg = parse(message)?;
    let programs: BTreeSet<Address> =
        msg.instructions.iter().filter_map(|i| msg.static_keys.get(i.program_idx as usize)).copied().collect();
    let other = |k: &Address| {
        programs.contains(k) || [SYSTEM_PROGRAM_ID, BRIDGE_PROGRAM].contains(k) || chain.programs.deployed.iter().any(|p| p.0 == *k) || calls.contains(&solana_key(k))
    };
    Ok(msg.static_keys.iter().filter(|k| !other(k)).copied().collect())
}
