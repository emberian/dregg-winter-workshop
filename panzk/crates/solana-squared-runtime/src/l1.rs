// SPDX-License-Identifier: AGPL-3.0-or-later
//! The vault on L1: what is seen of it ([`L1VaultSnapshot`]) and what is done there ([`L1Action`]), by transactions for `solana_squared_sbf.so`. They go over
//! Solana's JSON-RPC to a cluster ([`HttpRpc`]), or to LiteSVM in this process.

use dsig_solana_wire::finality::{self, Final};
use dsig_solana_wire::ledger_run::Crossing;
use std::collections::BTreeMap;
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use base64::Engine as _;
use base64::engine::general_purpose::STANDARD as BASE64;
use dsig_solana_wire::samasika::{self, Block, Preconf, Staker, Tip};
use dsig_solana_wire::bridge_vault::{self as vault, Handoff, Header, cert_message};
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle as _};
use dsig_solana_wire::ledger_run::{self, RUN_SEED};
use dsig_solana_wire::semvm::{machine, pieces, settle};
use dsig_solana_wire::claim_run::BRIDGE;
use dsig_solana_wire::crossing;
use dsig_solana_wire::{wind_out, wire};
use panzk_zkvm::solana_slot::partial_zk::SPL_TOKEN_PROGRAM_ID;
use panzk_zkvm::solana_squared::samasika::{StakeTable, VrfPublicKey};
use panzk_zkvm::solana_squared::batch::{ExitTreeV3, Place, claim_data, claim_data_with_path, exit_tree};
use panzk_zkvm::solana_squared::evidence::{Address, Exit};
use panzk_zkvm::solana_squared::operator::{Certificate, signed_by};
use panzk_zkvm::solana_squared::step::{Keys, Root, wide};
use panzk_zkvm::solana_squared::{Deposit, Digest, NATIVE};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use solana_address::Address as Pubkey;
use solana_compute_budget_interface::ComputeBudgetInstruction;
use solana_hash::Hash;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::{Message, VersionedMessage, v1};
use solana_signature::Signature;
use solana_signer::Signer as _;
use solana_transaction::versioned::VersionedTransaction;

use crate::book::Entry;
#[cfg(test)]
use crate::config::L1ExecutionKind;
use crate::config::{NetworkManifest, load_solana_keypair};
use crate::l1_shown::{self, Shown};

/// Live L1 vault state & clock observed from Solana RPC or `LiteSVM`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct L1VaultSnapshot {
    pub slot: u64,
    pub vault_lamports: u64,
    pub rent_exempt_minimum: u64,
    pub roster: BridgeHandoffWire,
    pub state: Vec<u8>, // 50-byte Digest
    /// The batches that it settled ([`vault::trail`]).
    pub trail: [u8; 32],
    pub seq: u64,
    /// The digests of the last settled batches that the vault keeps, up to that of `seq - 1`.
    pub settled: Vec<[u8; 32]>,
    pub deposits_total_count: u64,
    pub inbox: u64,
    pub inbox_chain: [u8; 32],
    pub lease_slots: u64,
    /// The number that the next entry of the vault's log has (`ANCHOR`, `SEAL`).
    pub log_seq: u64,
    /// The slot of L1 in which the ledger's slot 0 begins, and how many of L1's slots one of the ledger's has.
    pub genesis: u64,
    pub slot_len: u64,
    /// The chain's tip, and its least window density as L1 worked it out.
    pub tip_hex: String,
    pub density: u32,
    pub min_bond: u64,
    /// All that is staked, and the root of the table of it.
    pub staked: u64,
    /// Everybody in the table of stakes, and the tables of the last epochs that have begun, where there are many producers. The list may be of a moment
    /// before or after the rest: whoever goes by it compares its root with `table_root`.
    pub stakers: Vec<Stake>,
    pub tables: Vec<EpochTable>,
    /// What the stakers' accounts say of who was in each of those tables. It makes the table unless somebody who was in it has given its place up or paid for another's conviction since:
    /// whoever goes by it compares the root.
    pub stood: Vec<(u64, Vec<Stake>)>,
    /// Whose certificates count for how much, by those tables, and the last statement that the stake certified on L1 with the epoch whose table certifies the
    /// next. `None`: the vault goes by a committee.
    pub voters: Vec<Voter>,
    pub certified: Option<CertifiedWire>,
    /// Whose stake `bonded`, `unbonding`, `release_slot` and `convicted` are of: the client's own, or the manifest's operator's for one that has none.
    pub staker: Address,
    pub table_root: [u8; 32],
    /// The manifest's operator as a staker: in the table, on its way out, and until when.
    pub bonded: u64,
    pub unbonding: u64,
    pub release_slot: u64,
    pub convicted: bool,
    pub wind_slots: u64,
    /// Slots that an entry may wait: the vault takes no batch that leaves an older one behind.
    pub window: u64,
    /// Immutable creation-time vault flag gating native (`mint == [0; 32]`) forced public calls (`kind == 1`).
    #[serde(default)]
    pub allow_forced_public_tx: bool,
    pub last_settled_slot: u64,
    /// Slot from which permissionless inbox advancement is timed.
    #[serde(default)]
    pub last_inbox_progress_slot: u64,
    /// The slot of L1 that a custody vault's last settlement was of. The next is of no earlier one.
    #[serde(default)]
    pub last_ref: u64,
    /// So many slots after that anybody may settle a batch that takes an entry in. Zero: the vault is not the one beside a verifier, and has no such window.
    #[serde(default)]
    pub force_slots: u64,
    /// The slot of L1's finalized clock and how many entries the vault's queue has there, where a sealed entry waits in it: what is over by that clock is over, and an entry has its place for good.
    #[serde(default)]
    pub final_slot: u64,
    #[serde(default)]
    pub final_total: u64,
    /// The epoch of a vault beside a verifier, also where its committee is the producers and `roster` stays the first.
    #[serde(default)]
    pub vault_epoch: u64,
    pub frozen: bool,
    pub reclaimed: u64,
    pub escaped: u64,
    pub execution: [u8; 32],
    pub dregg_supply: u64,
    pub finder_dregg: u64,
    pub pending_deposits: Vec<L1DepositWire>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BridgeHandoffWire {
    pub bytes_hex: String,
}

impl BridgeHandoffWire {
    pub fn from_handoff(h: &Handoff) -> Self {
        BridgeHandoffWire { bytes_hex: hex::encode(h.to_bytes()) }
    }

    pub fn to_handoff(&self) -> Result<Handoff, String> {
        let raw = crate::config::decode_hex_exact::<{ dsig_solana_wire::bridge_vault::HANDOFF_BYTES }>("handoff", &self.bytes_hex)?;
        let instance: [u8; 32] = raw[8..40].try_into().expect("32 bytes");
        let body: &[u8; dsig_solana_wire::bridge_vault::HANDOFF_BODY] = raw[40..].try_into().expect("body");
        Ok(Handoff::from_body(instance, body))
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct L1DepositWire {
    pub index: u64,
    pub asset: u64,
    pub amount: u64,
    pub to_hex: String,
    pub back_pubkey: [u8; 32],
    /// What comes along (`ledger_run::Crossing`), and its bytes ([`Entry::brings`]): a call's message, an account's owner and data.
    pub kind: u64,
    pub brings_hex: String,
    /// The slot that its waiting is counted from.
    pub since: u64,
    /// The mint of a deposit of tokens, and its decimals; zero with lamports. What an entry is of is read here, and never from `asset`, which is short enough for two mints, or a mint and
    /// lamports, to have in common.
    #[serde(default)]
    pub mint: [u8; 32],
    #[serde(default)]
    pub decimals: u8,
    /// The original InboxRecordV3 tag. Different records can enter as the same crossing.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub custody_kind: Option<u32>,
    /// The inbox's chain up to this entry, in a custody vault; zero in the others.
    #[serde(default)]
    pub chain: [u8; 32],
}

impl L1DepositWire {
    pub fn is_token(&self) -> bool {
        self.mint != [0; 32]
    }

    /// The lamports of the entry: none with tokens.
    pub fn lamports(&self) -> u64 {
        if self.is_token() { 0 } else { self.amount }
    }

    /// The exact record for the custody proof, including payloads that the ledger does not execute.
    pub fn custody_record(&self) -> Result<vault::InboxRecordV3, String> {
        let kind = self.custody_kind.ok_or("missing custody inbox kind")?;
        if kind > vault::INBOX_KIND_FORCED_EPOCH_ENVELOPE {
            return Err("unknown custody inbox kind".into());
        }
        let to = crate::config::decode_hex_exact::<50>("deposit.to_hex", &self.to_hex)?;
        let payload = hex::decode(&self.brings_hex).map_err(|e| format!("custody payload: {e}"))?;
        Ok(vault::InboxRecordV3 {
            seq: self.index, posted_slot: self.since, mint: self.mint, amount: self.amount, refund_to: self.back_pubkey,
            l2_recipient: *to.first_chunk().expect("32 bytes"), kind, decimals: self.decimals,
            payload_hash: vault::inbox_payload_hash_v3(&HostKeccak256, &payload), chain: self.chain,
        })
    }

    /// Tokens are an entry of tokens whatever they came with: nothing of it runs (`Batch::tokens`).
    pub fn to_entry(&self) -> Result<Entry, String> {
        let brings = hex::decode(&self.brings_hex).map_err(|e| format!("what an entry brings: {e}"))?;
        let of = Deposit {
            asset: self.asset,
            amount: self.amount,
            to: crate::config::decode_hex_exact::<50>("deposit.to_hex", &self.to_hex)?,
            kind: if self.is_token() { ledger_run::token_kind(self.decimals) } else { self.kind },
            back: self.back_pubkey,
            what: match self.kind {
                _ if self.is_token() => dsig_solana_wire::claim_run::dg(&self.mint),
                ledger_run::CALL if self.custody_kind.is_some() => dsig_solana_wire::claim_run::dg(&vault::inbox_payload_hash_v3(&HostKeccak256, &brings)),
                ledger_run::CALL => vault::message_salt(&brings),
                ledger_run::ACCOUNT => {
                    let (owner, data) = brings.split_first_chunk().ok_or("an account without its owner")?;
                    crossing::marked(self.index, owner, data)
                }
                vault::KIND_SEAL => dsig_solana_wire::claim_run::dg(&vault::inbox_payload_hash_v3(&HostKeccak256, &brings)),
                _ => [0; 4],
            },
        };
        // SettleV3.EntersAs credits native records as lamports. Only the window machinery
        // needs envelope bytes (take_in still calls deposit_back). Legacy entries keep their bytes.
        let brings = if self.custody_kind.is_some() && of.kind == ledger_run::VALUE { vec![] } else { brings };
        Ok(Entry { of, brings })
    }
}

/// The loaders of Solana's programs: the first two never replace one, and the third does on the word of the authority in the program's data.
const FINAL: [Pubkey; 2] = [Pubkey::from_str_const("BPFLoader1111111111111111111111111111111111"), Pubkey::from_str_const("BPFLoader2111111111111111111111111111111111")];
const UPGRADEABLE: Pubkey = Pubkey::from_str_const("BPFLoaderUpgradeab1e11111111111111111111111");

/// Who may replace a program that `loader` owns, by its program data. What this cannot read is an error, and never nobody.
fn authority_of(loader: &Address, held: Option<&[u8]>) -> Result<Option<Pubkey>, String> {
    if FINAL.iter().any(|l| l.to_bytes() == *loader) {
        return Ok(None);
    }
    if *loader != UPGRADEABLE.to_bytes() {
        return Err(format!("its loader {} is not one that this program knows, so who may replace it is not known", Pubkey::new_from_array(*loader)));
    }
    // The tag of program data, the slot of the last deployment, and then the authority if there is one.
    match held.and_then(|d| d.strip_prefix(&3u32.to_le_bytes())).and_then(|d| d.get(8..41)) {
        Some([0, ..]) => Ok(None),
        Some([1, key @ ..]) => Ok(Some(Pubkey::new_from_array(key.try_into().expect("32 bytes")))),
        _ => Err("its program data does not read".into()),
    }
}

impl L1VaultSnapshot {
    /// The numbers of the batches in `settled`.
    pub fn kept(&self) -> std::ops::Range<u64> {
        self.seq.saturating_sub(self.settled.len() as u64)..self.seq
    }

    /// Whether L1 settled another batch than `p` promises, and still has its digest.
    pub fn breaks(&self, p: &Preconf) -> bool {
        self.kept().contains(&p.seq) && self.settled[(p.seq - self.kept().start) as usize] != p.digest
    }

    /// The last slot in which nobody may freeze the vault, however it goes on without a batch; none where nobody ever may. The vault beside a verifier counts the wind time from its last batch
    /// (Lean `Clean.checkFrozenOrPastWind`), and every other one the lease and then the wind time (`Vault.windOut`).
    pub fn freezes_after(&self) -> Option<u64> {
        let lease = if self.force_slots == 0 { self.lease_slots } else { 0 };
        (self.wind_slots != 0).then(|| self.last_settled_slot.saturating_add(lease).saturating_add(self.wind_slots))
    }

    /// Whether an entry that no batch took can be had back now. The vault beside a verifier has no instruction that only freezes it: the first entry or account that leaves it past its time does.
    pub fn gives_back(&self) -> bool {
        self.frozen || self.force_slots != 0 && self.freezes_after().is_some_and(|at| self.slot > at)
    }

    /// The last slot in which only the committee's word settles a batch, where entries wait and the vault has such a window.
    pub fn forced_after(&self) -> Option<u64> {
        (self.force_slots != 0 && !self.frozen && self.inbox < self.deposits_total_count).then(|| self.last_inbox_progress_slot.saturating_add(self.force_slots))
    }

    /// How many slots the oldest entry from number `inbox` on has waited by the slot `now`, which is less than nothing for one that is counted from a later slot; none where nothing waits.
    pub fn waited(&self, inbox: u64, now: u64) -> Option<i64> {
        self.pending_deposits.iter().find(|d| d.index >= inbox).map(|d| now as i64 - d.since as i64)
    }

    /// How many entries a batch has to have taken in, of all that there ever were, for the vault to take it at the slot `now`: it leaves none behind that has waited for longer than the window.
    pub fn asks(&self, now: u64) -> u64 {
        self.pending_deposits.iter().filter(|d| now > d.since.saturating_add(self.window)).map(|d| d.index + 1).max().unwrap_or(0)
    }

    /// The chain's tip.
    pub fn tip(&self) -> Result<Tip, String> {
        crate::config::decode_hex_exact("tip_hex", &self.tip_hex).map(|b| Tip::from_bytes(&b))
    }

    /// The ledger's slot at the slot `now` of L1; none before its genesis.
    pub fn slot_at(&self, now: u64) -> Option<u64> {
        samasika::slot_at(self.genesis, self.slot_len, now)
    }

    pub fn state_digest(&self) -> Result<Digest, String> {
        self.state.as_slice().try_into().map_err(|_| "vault state is not 50 bytes".into())
    }

    /// Where the next batch settles, whose blocks end in `tip`.
    pub fn place(&self, vault_address: [u8; 32], tip: Tip) -> Result<Place, String> {
        let epoch = self.roster.to_handoff()?.epoch;
        Ok(Place {
            instance: vault_address,
            epoch,
            seq: self.seq,
            inbox_chain: self.inbox_chain,
            tip,
            trail: self.trail,
        })
    }
}

/// All exits paid by one settlement, in order. Custody records bind
/// exits but omit header numbers. In that case first..=last is the
/// range common to every matching placement of those exits.
#[derive(Clone, Debug, PartialEq)]
pub struct Payout {
    /// Settlement record address index. Custody counts one per proof.
    pub outbox: u64,
    pub first: u64,
    pub last: u64,
    pub exits: Vec<Exit>,
    /// Which of them the batch pays that was asked for.
    pub own: std::ops::Range<usize>,
}

/// The settled list and its immutable proofs travel together. The custody
/// tree is needed to check the settlement. For a legacy record we need paths
/// only on the first actual claim, after checking rent and the bitmap.
pub(crate) struct PreparedPayout<'a, R> {
    client: &'a VaultClient<R>,
    all: Payout,
    tree: PayoutTree,
}

type LegacyPaths = std::cell::OnceCell<(Address, Vec<[Address; vault::EXIT_DEPTH]>)>;

enum PayoutTree {
    Clean(ExitTreeV3<'static>),
    // The prefix through B_PAYER is immutable while the record is live.
    Legacy { paths: LegacyPaths, identity: Option<[u8; vault::B_LEFT]>, next: u64 },
}

impl<R: L1Rpc> PreparedPayout<'_, R> {
    pub(crate) fn client(&self) -> &VaultClient<R> {
        self.client
    }

    pub(crate) fn payout(&self) -> &Payout {
        &self.all
    }

    pub(crate) fn lands_accounts(&self) -> bool {
        matches!(self.tree, PayoutTree::Legacy { .. })
    }

    /// Units for a successful submission, or None when the finalized record
    /// shows the exit claimed after a failed attempt. We do not know by whom.
    pub(crate) fn pay_lamports(&self, index: usize) -> Result<Option<u64>, String> {
        match self.pay(index, None) {
            Err(_) if self.claimed(index) => Ok(None),
            result => result.map(Some),
        }
    }

    fn claimed(&self, index: usize) -> bool {
        let PayoutTree::Legacy { paths, identity: Some(expected), next } = &self.tree else { return false };
        let Some((root, _)) = paths.get() else { return false };
        if !self.all.exits.get(index).is_some_and(|e| matches!(e.kind, ledger_run::VALUE | ledger_run::BACK))
            || expected[vault::B_EXITS..vault::B_SETTLER] != root[..]
        {
            return false;
        }
        // One finalized bank, even when the original submission was unanswered.
        // The last claim erases the bitmap. A missing record cannot confirm it.
        let l = self.client;
        let keys = [l.vault(), l.record(vault::BATCH_SEED, self.all.first)];
        let Ok(read) = l.rpc.finalized_accounts(&keys) else { return false };
        let Ok([Some(v), Some(b)]): Result<[_; 2], _> = read.try_into() else { return false };
        if v.executable || v.lamports == 0 || l.batch_identity(&b).as_ref() != Some(expected) {
            return false;
        }
        let Ok(v) = l.of_vault(Some(v)) else { return false };
        u64_at(&v, vault::V_SEQ).is_ok_and(|seq| seq >= *next)
            && vault::settled_digest(&v, self.all.last).is_some_and(|d| d[..] == expected[vault::B_DIGEST..vault::B_EXITS])
            && b.data[vault::B_CLAIMED + index / 8] & (1 << (index % 8)) != 0
    }

    pub(crate) fn pay(&self, index: usize, landing: Option<(&Address, &[u8])>) -> Result<u64, String> {
        match &self.tree {
            PayoutTree::Clean(_) if landing.is_some() => Err("this action requires the legacy vault".into()),
            PayoutTree::Clean(tree) => self.client.claim_prepared_exit(tree, index, None),
            PayoutTree::Legacy { paths, .. } => self.client.legacy_exit(self.all.first, &self.all.exits, index, paths, landing),
        }
    }
}

/// A staker in L1's table.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Stake {
    pub key: Address,
    pub vrf: [u64; 4],
    pub bonded: u64,
    pub place: u32,
}

/// What stood behind `s` when epoch `e` began, whether or not it was convicted since: its account keeps the weights it had up to then.
fn had(s: &Staker, e: u64) -> Option<u64> {
    if !s.convicted {
        return s.weight_at(e);
    }
    s.convicted_in.checked_sub(e).filter(|i| *i < samasika::SNAPSHOTS).map(|_| s.weights[(e % samasika::SNAPSHOTS) as usize])
}

/// Everybody in the table of stakes, the weights by the tables of the last epochs, and who was in each of those.
type Staked = (Vec<Stake>, Vec<Voter>, Vec<(u64, Vec<Stake>)>);

pub fn table_of(stakers: &[Stake]) -> StakeTable {
    let mut t = StakeTable::default();
    // A place is below 2^20 by the program that gave it.
    stakers.iter().filter(|s| s.place >> samasika::LEVELS == 0).for_each(|s| t.set(s.place, VrfPublicKey(s.vrf), s.bonded));
    t
}

/// What stood behind a staker when each of the last epochs began: nothing, of one that was convicted since.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Voter {
    pub key: Address,
    pub weights: Vec<(u64, u64)>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CertifiedWire {
    pub statement_hex: String,
    pub table_epoch: u64,
}

impl CertifiedWire {
    pub fn statement(&self) -> Option<Final> {
        Final::from_bytes(&hex::decode(&self.statement_hex).ok()?)
    }
}

/// What certifies the batch beside its proof. The committee signs, or the stakers certify on L1 beforehand ([`L1Action::Certify`]).
#[derive(Clone, Debug)]
pub enum Warrant {
    Committee(Certificate),
    /// What the producer of its block signed.
    Stake { block: [u8; 32] },
}

impl From<Certificate> for Warrant {
    fn from(c: Certificate) -> Self {
        Warrant::Committee(c)
    }
}

/// The table of stakes when an epoch began.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct EpochTable {
    pub epoch: u64,
    pub root: [u64; 4],
    pub total: u64,
    /// The total without the stake of those that were convicted since: what a quorum is measured against. The slots are drawn with the whole of it.
    pub left: u64,
}

/// What convicts a staker: its own signatures.
#[derive(Clone, Debug)]
pub enum Evidence {
    /// Two blocks for one slot.
    TwoBlocks([(Block, [u8; 64]); 2]),
    /// Two statements of one number, and the one that both follow, where they do and who shows them has it: then all that stood behind the staker shares its conviction.
    TwoStatements([(Final, [u8; 64]); 2], Option<Final>),
    /// Two promises that cannot both be kept.
    Equivocation([(Preconf, [u8; 64]); 2]),
    /// One promise, where L1 settled another batch.
    Broken((Preconf, [u8; 64])),
    /// Two conflicting `SSQRTFY1` Witness `Seal` votes at the same `(vault, log_seq)` (`DoubleSeal`).
    DoubleSeal([(finality::AnchorSeal, [u8; 64]); 2]),
}

impl Evidence {
    /// The signed bytes, each with its signature.
    fn signed(&self) -> Vec<(Vec<u8>, [u8; 64])> {
        let promise = |(p, s): &(Preconf, [u8; 64])| (p.to_bytes().to_vec(), *s);
        match self {
            Evidence::TwoBlocks(said) => said.iter().map(|(b, s)| (b.to_bytes().to_vec(), *s)).collect(),
            Evidence::TwoStatements(said, _) => said.iter().map(|(f, s)| (f.to_bytes().to_vec(), *s)).collect(),
            Evidence::Equivocation(said) => said.iter().map(promise).collect(),
            Evidence::Broken(said) => vec![promise(said)],
            Evidence::DoubleSeal(said) => said.iter().map(|(a, s)| (a.to_bytes().to_vec(), *s)).collect(),
        }
    }
}

/// Outbound L1 transaction intent emitted by `NodeCore` and executed by `L1Adapter`.
#[derive(Clone, Debug)]
pub enum L1Action {
    /// Only the in-process consensus simulator can supply this fixture.
    #[cfg(feature = "node-tests")]
    SimulatedCheck { header: Header, cert: Warrant },
    /// Look for a checked permissionless inbox advance after the force window.
    SettlePending,
    /// An external proof already includes its public frame, including any
    /// permissionless inbox advance. No committee warrant is required here.
    SettleExternal { frame: clean::Frame, proof: Vec<u8>, state_size: usize, pair: Option<vault::SettleKeyV3> },
    SettleReceipt { frame: clean::Frame, receipt: Address },
    EscapeFrozen { receipt: Address, destination: Option<Address> },
    /// Append an Alpenglow `< 150 ms` micro-batch `ANCHOR (41)` `(inputs_root, zoda_da_root)` to the unified `fall`-free log
    /// under `> 2/3` raw unmasked stake (`SSQRTFY1` Ed25519 up to 27 seats, or pinned `roster_or_qax_root` when `signers` is empty).
    AnchorMicroBatch {
        seal: finality::AnchorSeal,
        signers: Vec<(u16, Address, [u8; 64])>,
    },
    /// Show L1 the stake's certificate of the next block (`CERTIFY`): its signers in ascending order of their keys.
    Certify {
        statement: Final,
        signatures: Vec<(Address, [u8; 64])>,
    },
    /// Have the next block certified by the stakes of these days, when L1 takes no certificate by those of the last block any more (`CERTIFY` with no data).
    Remeasure,
    /// Check the certified span after the still unsettled headers in `prefix`.
    /// No flows or settlement authority. The ordinary action must read the vault afresh.
    PrepareTrustlessProof {
        prefix: Vec<[u8; 32]>,
        /// Digests within the proof, excluding the last header itself.
        between: Vec<[u8; 32]>,
        header: Header,
        cert: Warrant,
        vk_words: Vec<u64>,
        book_words: Vec<u64>,
        proof_words: Vec<u64>,
        shown: Option<Shown>,
    },
    /// Trustless L1 proof check (`seal_vk` if needed + `CHECK_OPEN`/`WRITE`/`CRANK`/`FLOWS`/`SETTLE`) + `SETTLE`.
    SettleTrustlessProof {
        /// Of the last batch that it settles.
        header: Header,
        cert: Warrant,
        /// The digests of the batches before it that settle with it, in order: the proof is a root over them all, and what they took in and paid and the claims are of all of them.
        between: Vec<[u8; 32]>,
        vk_words: Vec<u64>,
        /// The rows of the circuits the key runs over.
        book_words: Vec<u64>,
        proof_words: Vec<u64>,
        deposits: Vec<Crossing>,
        exits: Vec<Crossing>,
        /// What shows L1 the claims it leaves (`CLAIMS_*`).
        shown: Option<Shown>,
        /// Whether this payer settles the next batch as well, and has the account of the check stay for it.
        keep: bool,
    },
    /// Settle a batch by a last proof that says its proof's runs accept ([`last_proof`], and what it does not say).
    SettleLastProof {
        header: Header,
        cert: Warrant,
        proof: LastProof,
        deposits: Vec<Crossing>,
        exits: Vec<Crossing>,
    },
    /// Close what an attempt that was stopped after its batch settled left on L1: the account of its work, and the records of deposits taken in. Only when this
    /// payer has no settlement to go on with, whose work the account may be.
    Tidy,
    /// Claim exit `index` of those that L1 settled at once from batch `first` on (`CLAIM`): most often that one's alone ([`VaultClient::settled_with`]).
    ClaimExit {
        first: u64,
        exits: Vec<Exit>,
        index: usize,
    },
    /// Land exit `index` of a settled batch, an account, at its address on L1 with the owner and the bytes it went home with, which its program can then fetch
    /// (`crossing::LAND`). One that found its place below taken is landed the same way by the exit that gives it back, and L1 has its bytes.
    LandAccount {
        first: u64,
        exits: Vec<Exit>,
        index: usize,
        owner: Address,
        data: Vec<u8>,
    },
    /// Pay a token account that was landed its tokens, out of the vault's reserve, and make it its owner's again (`crossing::FETCH_TOKEN`). Anybody's call; it fails while
    /// the mint's authority has the account frozen.
    FetchToken {
        account: Address,
    },
    /// Take a staker's bond for what it signed (`STAKER_SLASH`).
    Slash {
        staker: Address,
        evidence: Evidence,
    },
    /// Freeze a vault whose committee has gone silent past `V_LEASE_SLOTS + V_WIND_SLOTS` (`WIND_OUT`).
    WindOut,
    /// Land an account out of the last settled state of a frozen vault, as it last was there (`crossing::ESCAPE`). All of it is in what
    /// `GET /light/account/<key>` answers: `escape_data` is `escape.self`, `owner` and `data` are `owner_hex` and `data_hex`.
    LandEscaped {
        account: Address,
        escape_data: Vec<u8>,
        owner: Address,
        data: Vec<u8>,
    },
    /// Give back entry `index` of a frozen vault's queue, which no batch took: lamports to `recipient` (`RECLAIM`), or an account to its address,
    /// which `recipient` is then (`crossing::RECLAIM`).
    ReclaimDeposit {
        index: u64,
        recipient: Address,
    },
    /// Escape a settled L2 account's lamports from a frozen vault (`ESCAPE`, with `ESCAPE_CONSENT` or an Ed25519 signature). A Solana address signs for its own: [`VaultClient::escape_itself`].
    EscapeAccount {
        key: Address,
        recipient: Address,
        escape_data: Vec<u8>,
        ed25519_consent: Option<((Address, [u8; 64], Vec<u8>), Vec<u8>)>,
        onetime_consent_run: Option<Address>,
    },
    /// Pay what waits in a frozen vault at the address of an account of a key that was not made (`ESCAPE_UNMADE`), by what [`Self::EscapeAccount`] shows for the account.
    /// `escape_data` is `Ledger::escape`'s for the address and the key's kind, then what the address is made of ([`wind_out::Unmade::bytes`]).
    EscapeUnmade {
        key: Address,
        recipient: Address,
        escape_data: Vec<u8>,
        ed25519_consent: Option<((Address, [u8; 64], Vec<u8>), Vec<u8>)>,
        onetime_consent_run: Option<Address>,
    },
    /// Pay an account of a ledger below the vault's out of the frozen vault (`ESCAPE_BELOW`). `way` is the addresses that lead to that ledger, each in the one before, and `escape_data` what the ledgers give for the account
    /// (`Ledger::escape_below`). The holder's consent names the ledger ([`crossing::name_along`]).
    EscapeAccountBelow {
        way: Vec<Address>,
        account: Address,
        recipient: Address,
        escape_data: Vec<u8>,
        ed25519_consent: Option<((Address, [u8; 64], Vec<u8>), Vec<u8>)>,
        onetime_consent_run: Option<Address>,
    },
    /// Advance committee epoch on L1 (`HANDOFF`).
    HandoffCommittee {
        next: Handoff,
        cert: Certificate,
    },
}

/// Pluggable L1 driver implemented identically against `SolanaRpcL1Client` (real HTTP JSON-RPC)
/// and `InMemoryLiteSvmL1` (in-process real `solana_squared_sbf.so` for discrete-event tests).
pub trait L1Adapter: Send + Sync {
    /// Observe the current L1 slot, vault account layout, `$DREGG` bond balances, and pending deposit queue.
    fn observe_vault(&self) -> Result<L1VaultSnapshot, String>;

    /// Submit a user L1 deposit (`DEPOSIT`) into the vault. If no batch takes it, `refund_to` has it back, or whoever pays: the account it is for may have no key that Solana knows.
    fn deposit(&self, amount: u64, to: &Digest, refund_to: Option<Address>) -> Result<u64, String>;

    /// Execute an [`L1Action`] emitted by `NodeCore`, returning compute units consumed (or `0` when unreported by RPC).
    fn execute_action(&self, action: &L1Action) -> Result<u64, String>;

    /// Record a one-time hash-tree signature consent on L1 (`ESCAPE_CONSENT` + `RUN_ITEMS`) for frozen-vault escape,
    /// returning the L1 run account address to pass to `L1Action::EscapeAccount`; or, for an account of the ledger below that `way` leads
    /// to, to `L1Action::EscapeAccountBelow`.
    fn record_onetime_escape_consent(
        &self,
        salt: u64,
        account_key: &Root,
        keys: &Keys,
        recipient: Address,
        way: &[Address],
    ) -> Result<Address, String>;

    /// Balance in lamports of an L1 address.
    fn balance(&self, pubkey: &Address) -> Result<u64, String>;
}


// --- Transactions ---

const ED25519: Pubkey = Pubkey::from_str_const("Ed25519SigVerify111111111111111111111111111");
const SYSVAR_INSTRUCTIONS: Pubkey = Pubkey::from_str_const("Sysvar1nstructions1111111111111111111111111");
const SYSVAR_CLOCK: Pubkey = Pubkey::from_str_const("SysvarC1ock11111111111111111111111111111111");
const ASSOCIATED_TOKEN: Pubkey = Pubkey::from_str_const("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
const TOKEN: Pubkey = Pubkey::new_from_array(SPL_TOKEN_PROGRAM_ID);
const SYSTEM: Pubkey = Pubkey::new_from_array([0; 32]);

/// Bytes a legacy transaction may have on the wire.
const LEGACY_BYTES: usize = wire::SOLANA_LEGACY_TX_MAX_BYTES;
/// Bytes of a proof or a key in one transaction.
const CHUNK: usize = 3_600;
/// How often a piece of those may fail with nothing of it written.
const STANDS: u32 = 5;
/// Those of them that go out together: each is waited for, and sent again until a block has it.
const PIECES_AT_ONCE: usize = 256;
/// Steps by which an account grows in one transaction. Solana runs 64 instructions in one.
const STEPS_AT_ONCE: usize = 48;
/// Compute units of a transaction that writes one piece.
const PIECE_UNITS: u32 = 30_000;
/// Compute units of an ordinary call, of one that hashes a lot, and of one that checks a proof.
const CALL_UNITS: u32 = 400_000;
/// How long before slot 0 a vault of many producers is opened.
const STAKING_SLOTS: u64 = 300;
/// Slots of L1 between two entries of the queue, from which each one's waiting is counted: a batch in the room `open` takes four of any kind, so the vault never asks for
/// more than such a batch in 80 slots, whoever sends whatever.
const ENTRY_GAP: u64 = 20;
const HEAVY_UNITS: u32 = 1_400_000;
/// Transactions that are read of those that named one entry of the log.
const MOST_SHOWN: usize = 32;
const CRANK_UNITS: u32 = 1_350_000;
/// Bytes of an account that a transaction has room for beside the path of its exit.
const LANDED_INLINE: usize = 2_560;
/// Bytes of an account and its opening that one has room for.
const ESCAPED_INLINE: usize = 3_340;
/// Values of a consent's signature in one transaction, which is then a legacy one.
const CONSENT_SHOWN: usize = 16;
/// Accounts asked for in one `getMultipleAccounts`.
pub(crate) const MOST_ACCOUNTS: usize = 100;

fn rw(k: Pubkey) -> AccountMeta {
    AccountMeta::new(k, false)
}

fn ro(k: Pubkey) -> AccountMeta {
    AccountMeta::new_readonly(k, false)
}

fn signer(k: &Keypair) -> AccountMeta {
    AccountMeta::new(k.pubkey(), true)
}

fn le(words: &[u64]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_le_bytes()).collect()
}

fn u64_at(d: &[u8], at: usize) -> Result<u64, String> {
    d.get(at..at + 8).map(|b| u64::from_le_bytes(b.try_into().expect("8 bytes"))).ok_or_else(|| "an account shorter than its layout".into())
}

fn bytes_at<const N: usize>(d: &[u8], at: usize) -> Result<[u8; N], String> {
    d.get(at..at + N).map(|b| b.try_into().expect("N bytes")).ok_or_else(|| "an account shorter than its layout".into())
}

/// Where a call of the crossing finds `len` bytes: `at` bytes into what [`VaultClient::with_written`] wrote.
fn brought_from(at: usize, len: usize) -> Vec<u8> {
    [&[1][..], &((wire::VK_HEADER_BYTES + at) as u32).to_le_bytes(), &(len as u32).to_le_bytes()].concat()
}

/// The associated token account of `owner` for `mint`, where wallets look for it.
pub fn associated_token_address(owner: &Address, mint: &Address) -> Address {
    Pubkey::find_program_address(&[owner, TOKEN.as_ref(), mint], &ASSOCIATED_TOKEN).0.to_bytes()
}

/// The address of the vault that `authority` opens under `namespace`: the instance's identity before there is a vault.
pub fn vault_address(program_id: &Address, authority: &Address, namespace: &Address) -> Address {
    Pubkey::find_program_address(&[vault::VAULT_SEED, authority, namespace], &Pubkey::new_from_array(*program_id)).0.to_bytes()
}

/// The digest a vault knows the sealed key `vk_words` by.
pub fn sealed_key_digest(vk_words: &[u64]) -> [u8; 32] {
    HostKeccak256.keccak256(&sealed(vk_words))
}

fn sealed(vk_words: &[u64]) -> Vec<u8> {
    [&[0xFF; 4][..], machine::bytes(vk_words)].concat()
}

/// The name in `step::l1::ROOMS` of a manifest's `room`, without the digest of its sealed key.
pub fn room_name(room: &str) -> &str {
    room.split_once(':').map_or(room, |(name, _)| name)
}

/// The ledger and its sealed proof keys determine the nonzero execution name in the vault.
pub fn execution_name(manifest: &NetworkManifest) -> Result<[u8; 32], String> {
    let instance = manifest.step_chain()?.instance();
    let name = settle::name(&HostKeccak256, &instance, manifest.execution.keys()?.as_flattened());
    if name == [0; 32] {
        return Err("a vault needs a nonzero execution name".into());
    }
    Ok(name)
}

/// That the vault `on_l1` was opened under the [`execution_name`] `name`: for this ledger, and for proofs under this key.
pub fn is_opened_for(name: &[u8; 32], on_l1: &L1VaultSnapshot) -> Result<(), String> {
    check_execution(name, &on_l1.execution)
}

fn check_execution(name: &[u8; 32], execution: &[u8; 32]) -> Result<(), String> {
    if execution == name && *execution != [0; 32] {
        return Ok(());
    }
    Err(format!(
        "the vault on L1 is another ledger's: it was opened for {}, and this network's ledger, with the key of its proofs, is {}",
        hex::encode(execution),
        hex::encode(name)
    ))
}

/// The signatures that a transaction has the Ed25519 precompile check: by whom, and on what. The precompile takes no transaction with one that is not as it says, and whoever goes by one from a list looks for itself.
fn ed25519_said(tx: &VersionedTransaction) -> Vec<(Address, [u8; 64], Vec<u8>)> {
    let (keys, all) = (tx.message.static_account_keys(), tx.message.instructions());
    let of = |i: &solana_message::compiled_instruction::CompiledInstruction| {
        let half = |at: usize| Some(u16::from_le_bytes(*i.data.get(at..)?.first_chunk()?) as usize);
        let from = |which: usize, at: usize, len: usize| if which == 0xffff { &i.data } else { &all.get(which)?.data }.get(at..at + len);
        let one = |n: usize| {
            let w = |k: usize| half(2 + 14 * n + 2 * k);
            let (signature, key) = (from(w(1)?, w(0)?, 64)?, from(w(3)?, w(2)?, 32)?);
            Some((key.try_into().ok()?, signature.try_into().ok()?, from(w(6)?, w(4)?, w(5)?)?.to_vec()))
        };
        (0..usize::from(i.data.first().copied().unwrap_or(0))).filter_map(one).collect::<Vec<_>>()
    };
    all.iter().filter(|i| keys.get(usize::from(i.program_id_index)) == Some(&ED25519)).flat_map(of).collect()
}

/// The Ed25519 precompile's instruction for signatures on messages. A message signed by several keys is carried once.
pub fn ed25519_ix(signed: &[(Address, [u8; 64], Vec<u8>)]) -> Result<Instruction, String> {
    let start = 2 + 14 * signed.len();
    let mut body = Vec::new();
    let mut offsets = Vec::with_capacity(14 * signed.len());
    let mut messages: BTreeMap<&[u8], usize> = BTreeMap::new();
    for (key, signature, message) in signed {
        let sig_at = start + body.len();
        body.extend([&signature[..], key].concat());
        let message_at = *messages.entry(message).or_insert_with(|| {
            let at = start + body.len();
            body.extend(message);
            at
        });
        for v in [sig_at, 0xffff, sig_at + 64, 0xffff, message_at, message.len(), 0xffff] {
            offsets.extend(u16::try_from(v).map_err(|_| "signed messages of more than 64 KiB")?.to_le_bytes());
        }
    }
    let n = u8::try_from(signed.len()).map_err(|_| "more than 255 signatures")?;
    Ok(Instruction { program_id: ED25519, accounts: vec![], data: [vec![n, 0], offsets, body].concat() })
}

/// A transaction as a cluster takes it on the wire.
pub fn encode_transaction(tx: &VersionedTransaction) -> Result<Vec<u8>, String> {
    let (message, signatures) = (tx.message.serialize(), tx.signatures.iter().flat_map(|s| s.as_ref().to_vec()).collect::<Vec<u8>>());
    let (bytes, most) = match tx.message {
        VersionedMessage::V1(_) => ([message, signatures].concat(), v1::MAX_TRANSACTION_SIZE),
        _ => {
            let n = u8::try_from(tx.signatures.len()).ok().filter(|n| *n < 128).ok_or("too many signatures")?;
            ([vec![n], signatures, message].concat(), LEGACY_BYTES)
        }
    };
    if bytes.len() > most {
        return Err(format!("a transaction of {} bytes, and the cluster takes {most}", bytes.len()));
    }
    Ok(bytes)
}

/// The reverse of [`encode_transaction`]; bytes that are not what a transaction encodes to are refused.
pub fn decode_transaction(b: &[u8]) -> Result<VersionedTransaction, String> {
    let tx = if b.first() == Some(&v1::V1_PREFIX) {
        let signatures = 64 * *b.get(1).ok_or("an empty transaction")? as usize;
        let split = b.len().checked_sub(signatures).filter(|n| *n > 1).ok_or("a transaction shorter than its signatures")?;
        let message = v1::deserialize(&b[1..split]).map_err(|e| format!("a v1 message: {e:?}"))?;
        let signatures = b[split..].chunks_exact(64).map(|s| Signature::from(<[u8; 64]>::try_from(s).expect("64 bytes"))).collect();
        VersionedTransaction { signatures, message: VersionedMessage::V1(message) }
    } else {
        bincode::deserialize(b).map_err(|e| format!("a transaction: {e}"))?
    };
    if encode_transaction(&tx)? != b {
        return Err("a transaction with bytes that are not its own".into());
    }
    Ok(tx)
}

/// A signed transaction of `instructions`, paid by the first of `by`. It is a legacy one, which every cluster takes, where it fits in
/// 1,232 bytes, and a v1 one of up to 4,096 otherwise: a certificate or a path under a state is longer than a legacy packet.
pub(crate) fn signed_tx(instructions: &[Instruction], by: &[&Keypair], units: u32, blockhash: Hash) -> Result<VersionedTransaction, String> {
    tipped_tx(instructions, by, units, 0, blockhash)
}

/// [`signed_tx`] with `tip` lamports for the leader, who takes those that give more for a unit before others that wait for the same account.
fn tipped_tx(instructions: &[Instruction], by: &[&Keypair], units: u32, tip: u64, blockhash: Hash) -> Result<VersionedTransaction, String> {
    let payer = by.first().ok_or("a transaction nobody pays for")?.pubkey();
    // Last, so that an instruction that names another by its place, and an error that does, mean the same in both forms.
    let mut budgeted = instructions.to_vec();
    budgeted.push(ComputeBudgetInstruction::set_compute_unit_limit(units));
    if tip != 0 {
        budgeted.push(ComputeBudgetInstruction::set_compute_unit_price(tip * 1_000_000 / u64::from(units)));
    }
    let legacy = Message::new_with_blockhash(&budgeted, Some(&payer), &blockhash);
    let message = if 1 + 64 * by.len() + legacy.serialize().len() <= LEGACY_BYTES {
        VersionedMessage::Legacy(legacy)
    } else {
        let mut config = v1::TransactionConfig::empty().with_compute_unit_limit(units).with_loaded_accounts_data_size_limit(64 << 20);
        config.priority_fee = (tip != 0).then_some(tip);
        VersionedMessage::V1(v1::Message::try_compile_with_config(&payer, instructions, blockhash, config).map_err(|e| format!("{e:?}"))?)
    };
    VersionedTransaction::try_new(message, by).map_err(|e| format!("signing: {e:?}"))
}

// --- What the driver needs of a cluster ---

/// An account of L1.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct L1Account {
    pub lamports: u64,
    pub owner: Address,
    pub executable: bool,
    pub data: Vec<u8>,
}

/// Why a transaction is not known to have done its work. The two call for different things: after a refusal the client goes on
/// to what follows from it, and without an answer it stops, and finds out from L1 when it begins again.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Unlanded {
    /// L1 will not have it.
    Refused(String),
    /// It may have landed, or may yet.
    Unanswered(String),
    /// No block has it, and none can: its blockhash is too old.
    Expired(String),
}

/// What became of a transaction that was sent.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fate {
    Landed,
    /// It is in a block and failed, or it is in none and can be in none any more.
    Never,
    /// It may land yet, or is in a block that is not confirmed.
    Open,
}

impl std::fmt::Display for Unlanded {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let (Unlanded::Refused(why) | Unlanded::Unanswered(why) | Unlanded::Expired(why)) = self;
        f.write_str(why)
    }
}

impl From<Unlanded> for String {
    fn from(u: Unlanded) -> String {
        u.to_string()
    }
}

/// The calls a [`VaultClient`] makes: [`HttpRpc`] sends them to a cluster, and `LiteSvmRpc` answers them in this process.
pub trait L1Rpc: Send + Sync {
    /// Accounts as they are in one slot.
    fn accounts(&self, keys: &[Pubkey]) -> Result<Vec<Option<L1Account>>, String>;
    /// One rooted bank. Never downgrade to `accounts` on transports without finality.
    fn finalized_accounts(&self, _keys: &[Pubkey]) -> Result<Vec<Option<L1Account>>, String> {
        Err("this L1 transport does not support finalized reads".into())
    }
    /// The same with the first `len` bytes of their data. For addresses that a stranger chose: an account may have ten megabytes.
    fn heads(&self, keys: &[Pubkey], len: usize) -> Result<Vec<Option<L1Account>>, String>;
    /// The first `len` bytes of an account's data.
    fn data_prefix(&self, key: &Pubkey, len: usize) -> Result<Option<Vec<u8>>, String> {
        Ok(self.heads(std::slice::from_ref(key), len)?.pop().flatten().map(|a| a.data))
    }
    /// The accounts of a program whose data are `len` bytes.
    fn owned(&self, program: &Pubkey, len: usize) -> Result<Vec<(Pubkey, L1Account)>, String>;
    /// Receipts may carry verifier scratch beyond the public prefix.
    fn receipts(&self, program: &Pubkey, _vault: &Address) -> Result<Vec<(Pubkey, L1Account)>, String> {
        self.owned(program, vault::VERIFIED_RECEIPT_V3_MIN_LEN)
    }
    /// The accounts of the slab verifier's program at `program` in which `payer` has proofs checked, or had.
    fn stages(&self, program: &Pubkey, payer: &Pubkey) -> Result<Vec<Pubkey>, String> {
        let _ = (program, payer);
        Err("this L1 lists no accounts of proofs".into())
    }
    fn rent_exempt_minimum(&self, len: usize) -> Result<u64, String>;
    fn latest_blockhash(&self) -> Result<Hash, String>;
    /// Send a transaction and wait until it is confirmed: the compute units it took, zero where the cluster does not say.
    fn submit(&self, tx: &VersionedTransaction) -> Result<u64, Unlanded>;
    /// What became of the transaction with this signature, whose blockhash was `hash`. An L1 in this process answers when it is sent one, and leaves none open.
    fn fate(&self, signature: &str, hash: &Hash) -> Result<Fate, String> {
        let _ = (signature, hash);
        Ok(Fate::Open)
    }
    /// Send transactions that may land in any order, all at once, and wait until a block has each, or until each is confirmed (`sure`). They are not tried out
    /// before they are sent, so each may count on what is in no confirmed block yet; and what only a block has may be gone with it. A refusal is a
    /// confirmed one, of any of them.
    fn submit_all(&self, txs: &[VersionedTransaction], until: Until) -> Result<Landed, Unlanded> {
        let _ = until;
        txs.iter().try_fold(Landed::default(), |l, tx| Ok(Landed { units: l.units + self.submit(tx)?, slot: 0 }))
    }
    /// Send `last` and wait until it is confirmed. Those of `before` were sent and may still be on their way: what no block has of them is sent again meanwhile, and what comes of
    /// them is for the caller to see.
    fn submit_behind(&self, last: &VersionedTransaction, before: &[VersionedTransaction]) -> Result<Landed, Unlanded> {
        let _ = before;
        self.submit_all(std::slice::from_ref(last), Until::Confirmed)
    }
    /// The transactions that named `key`, the last first and `most` of them at most; also those that failed, whose signatures are no worse for it. An L1 that keeps no
    /// transactions has none.
    fn naming(&self, key: &Pubkey, most: usize) -> Result<Vec<VersionedTransaction>, String> {
        let _ = (key, most);
        Ok(vec![])
    }
    /// Finalized, succeeded transactions that named `key` along with their block slot and observed SPL/Token-2022 reserve balance deltas.
    /// Used only as an untrusted candidate source whose output is authenticated against finalized `VaultV3.inbox_chain`.
    fn finalized_naming(&self, _key: &Pubkey, _most: usize) -> Result<Vec<FinalizedTx>, String> {
        Ok(vec![])
    }
    /// Send transactions that nothing waits for.
    fn submit_unwatched(&self, txs: &[VersionedTransaction]) {
        txs.iter().for_each(|tx| drop(self.submit(tx)));
    }
    /// The account at `key`, with the first `len` bytes of its data, in the last block there is, which is of slot `since` or later.
    fn latest_head(&self, key: &Pubkey, len: usize, since: u64) -> Result<Option<L1Account>, String> {
        let _ = since;
        Ok(self.heads(std::slice::from_ref(key), len)?.pop().flatten())
    }
}

/// What is waited for of transactions that go out together.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Until {
    /// That a block has each of the first `ahead`, which the others do nothing without, and so many of the others.
    Block { ahead: usize, behind: usize },
    /// That each is confirmed.
    Confirmed,
}

/// Finalized transaction returned by [`L1Rpc::finalized_naming`], including any net SPL/Token-2022
/// token balance increases (`post - pre`) observed in transaction metadata for static account indices.
#[derive(Clone, Debug)]
pub struct FinalizedTx {
    pub slot: u64,
    pub tx: VersionedTransaction,
    pub token_deltas: BTreeMap<usize, u64>,
}

/// What came of several transactions.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Landed {
    /// Compute units, zero where the cluster does not say.
    pub units: u64,
    /// The last slot with one of them.
    pub slot: u64,
}

// --- The driver ---

/// Drives one vault of `solana_squared_sbf.so` through an [`L1Rpc`]. Every action is made of the same transactions whichever that is.
pub struct VaultClient<R> {
    clean: Option<clean::Settings>,
    pub rpc: Arc<R>,
    pub program_id: Address,
    pub trampoline_program_id: Option<Address>,
    pub vault_address: Address,
    mint: Pubkey,
    bond_account: Pubkey,
    operator_tokens: Pubkey,
    /// The key that opened the vault.
    authority: Address,
    /// The staker whose stake a snapshot tells of.
    staker: Address,
    /// Where there are many producers: who was in the table with this root.
    stakers: Option<Mutex<(([u8; 32], u64), Staked)>>,
    finder_tokens: Pubkey,
    /// Pays for transactions and signs the ones anybody may send.
    payer: Option<Arc<Keypair>>,
    /// Signs what only a staker may of its own stake.
    operator: Option<Arc<Keypair>>,
    /// [`NetworkManifest::sealer`].
    sealer: Option<Pubkey>,
    /// The digests of the keys that the vault takes proofs under, one after another.
    proven_by: Vec<u8>,
    /// Keys of proofs that are sealed, by the program and the digest. Held while one is written, so that it is written once.
    keys: Mutex<BTreeMap<(Address, [u8; 32]), Pubkey>>,
    /// Durable archive of epoch key descriptors and consumed inbox records (authenticated against finalized L1 before use).
    pub(crate) inbox_archive: Arc<clean::FinalizedInboxArchive>,
    /// The last slot in which it asks for the finalized clock when it looks at the vault: sealed entries may wait for that. Zero before it looked.
    looks_for_sealed: AtomicU64,
    /// The slab verifier's program, where L1 is shown the proofs about private notes.
    verifier: Option<Address>,
    /// The accounts in which this payer has such proofs checked, or had, each with its program; `None` before L1 was asked for those of an earlier process ([`Self::begins_with`]).
    stages: Mutex<Option<BTreeMap<Pubkey, Address>>>,
    /// Sealed-word encodings of deployed Solana programs for `CLAIMS_PROGRAM` / `CLAIMS_GO` settlement.
    pub(crate) programs: Vec<Vec<u64>>,
    /// Vault execution digest (`V_EXECUTION`), room name, and profile for child `CLAIMS_STEP` settlement.
    pub(crate) execution_digest: [u8; 32],
    pub(crate) room_name: String,
    pub(crate) profile: dsig_binfield::BinZkProfile,
    /// Cached `(sealed_program_pda, record_pda)` pairs for deployed programs once sealed and hashed on L1.
    sealed_programs: Mutex<Option<Vec<(Pubkey, Pubkey)>>>,
}

/// L1 over HTTP: `solana-test-validator`, Solana Devnet, `emberdancer` or a [`LiteSvmRpcServer`].
pub type SolanaRpcL1Client = VaultClient<HttpRpc>;

impl<R: L1Rpc> VaultClient<R> {
    /// A driver of the manifest's vault. Without a payer it only observes.
    pub fn new(rpc: Arc<R>, manifest: &NetworkManifest, payer: Option<Arc<Keypair>>, operator: Option<Arc<Keypair>>) -> Result<Self, String> {
        // Whoever stakes does it under its own key, and out of its own tokens.
        let mint = manifest.dregg_mint()?;
        let own = operator.as_ref().map(|k| k.pubkey().to_bytes());
        let staker = own.map_or_else(|| manifest.operator_pubkey(), Ok)?;
        let tokens = own.map_or_else(|| manifest.operator_tokens(), |k| Ok(associated_token_address(&k, &mint)))?;
        let clean = match manifest.proof_programs() {
            Some(p) => Some(clean::Settings {
                programs: p.clone(),
                handoff: if manifest.producers.is_some() { Handoff::from_body(manifest.vault_address()?, &[0; vault::HANDOFF_BODY]) } else { manifest.handoff()? },
                committee: manifest.roster_or_qax_root()?,
                unbond: manifest.unbond_slots,
                minimum: manifest.min_bond,
                producers: manifest.producers.as_ref().map(|p| p.keys()).transpose()?.unwrap_or_default(),
                slot_len: manifest.slot_len,
                begins: manifest.l1_begins,
                execution: execution_name(manifest)?,
            }),
            None => None,
        };
        Ok(VaultClient {
            clean,
            rpc,
            program_id: manifest.program_id()?,
            trampoline_program_id: manifest.trampoline_program_id()?,
            vault_address: manifest.vault_address()?,
            mint: Pubkey::new_from_array(mint),
            bond_account: Pubkey::new_from_array(manifest.bond_account()?),
            operator_tokens: Pubkey::new_from_array(tokens),
            authority: manifest.authority_pubkey()?,
            staker,
            stakers: manifest.producers.as_ref().map(|_| Mutex::default()),
            verifier: slab::circuits_verifier(manifest)?,
            stages: Mutex::default(),
            finder_tokens: Pubkey::new_from_array(manifest.finder_tokens()?),
            payer,
            operator,
            sealer: manifest.sealer()?.map(Pubkey::new_from_array),
            proven_by: manifest.execution.keys()?.concat(),
            keys: Mutex::new(BTreeMap::new()),
            inbox_archive: Arc::new(clean::FinalizedInboxArchive::default()),
            looks_for_sealed: AtomicU64::new(0),
            programs: manifest
                .solana_chain()?
                .map(|c| panzk_zkvm::solana_squared::step::l1_claims::programs(&c))
                .unwrap_or_default(),
            execution_digest: execution_name(manifest)?,
            room_name: {
                let crate::config::L1ExecutionKind::L1ZkProof { room, .. } = &manifest.execution;
                room_name(room).to_owned()
            },
            profile: manifest.bin_profile(),
            sealed_programs: Mutex::new(None),
        })
    }

    /// Attach a durable finalized inbox & epoch-key descriptor archive (for example loaded from certified batch
    /// ZODA payloads, `After` checkpoints, or disk WAL) for replay across `close_consumed`.
    pub fn with_inbox_archive(mut self, archive: Arc<clean::FinalizedInboxArchive>) -> Self {
        self.inbox_archive = archive;
        self
    }

    /// What the account has that pays for this client's transactions. `None`: it only observes.
    pub fn payer_lamports(&self) -> Option<Result<u64, String>> {
        self.payer.as_ref().map(|p| self.balance(&p.pubkey().to_bytes()))
    }

    /// In one view, what is liquid and what this very payer is lending
    /// to the vault for checks. A kept check can outlive its settlement.
    pub(crate) fn settler_funds(&self) -> Result<(u64, u64), String> {
        let stages = self.stages_known()?;
        let mut keys = vec![self.payer()?.pubkey(), self.check_address()?.0, self.claims_address()?.0];
        keys.extend(stages.iter().map(|s| s.0));
        let accounts = self.rpc.heads(&keys, 0)?;
        let (payer, others) = accounts.split_first().filter(|_| accounts.len() == keys.len()).ok_or("incomplete payer balances")?;
        let owners = [self.program_id; 2].into_iter().chain(stages.iter().map(|s| s.1));
        let held = others.iter().zip(owners).filter_map(|(a, by)| a.as_ref().filter(|a| a.owner == by)).fold(0u64, |s, a| s.saturating_add(a.lamports));
        Ok((payer.as_ref().map_or(0, |a| a.lamports), held))
    }

    fn payer(&self) -> Result<&Keypair, String> {
        self.payer.as_deref().ok_or_else(|| "no payer key: this L1 client only observes".into())
    }

    fn operator(&self) -> Result<&Keypair, String> {
        self.operator.as_deref().ok_or_else(|| "no operator key: this L1 client is not the sequencer's".into())
    }

    fn program(&self) -> Pubkey {
        Pubkey::new_from_array(self.program_id)
    }

    pub(crate) fn vault(&self) -> Pubkey {
        Pubkey::new_from_array(self.vault_address)
    }

    fn pda(&self, seeds: &[&[u8]]) -> Pubkey {
        Pubkey::find_program_address(seeds, &self.program()).0
    }

    fn record(&self, seed: &[u8; 8], n: u64) -> Pubkey {
        self.pda(&[seed, &self.vault_address, &n.to_le_bytes()])
    }

    fn staker_address(&self, staker: &Address) -> Pubkey {
        self.pda(&[samasika::STAKER_SEED, &self.vault_address, staker])
    }

    /// The accounts of the table of stakes above a place.
    fn pages(&self, place: u32) -> [AccountMeta; samasika::PAGES] {
        std::array::from_fn(|l| rw(self.pda(&[samasika::PAGE_SEED, &self.vault_address, &[l as u8], &samasika::page_of(place, l).to_le_bytes()])))
    }

    /// The same for a call that takes no account more than it needs, of a staker who has that place: none, where the vault's program keeps no pages (Lean's `vault_node.so`; the Rust one makes the first
    /// of them with a staker's first bond).
    fn pages_there(&self, place: u32) -> Result<Vec<AccountMeta>, String> {
        let pages = self.pages(place);
        let kept = self.account(&pages[0].pubkey)?.is_some_and(|a| a.owner == self.program_id);
        Ok(if kept { pages.to_vec() } else { vec![] })
    }

    /// The accounts of those `s` stood behind in the last epochs: what moves its stake shows that it owes nothing for them.
    fn stood_behind(&self, s: &Staker) -> Vec<AccountMeta> {
        s.stood_behind().map(|b| ro(self.staker_address(&b.to))).collect()
    }

    /// What the vault has of a staker.
    pub fn staker(&self, staker: &Address) -> Result<Option<Staker>, String> {
        if self.clean.is_some() { return self.clean_staker(staker); }
        let of = |a: L1Account| Staker::from_bytes(&a.data).filter(|_| a.owner == self.program_id).ok_or("an account that is no staker's");
        self.account(&self.staker_address(staker))?.map(of).transpose().map_err(str::to_owned)
    }

    /// Everybody who has an account as a staker of this vault, with a stake in the table or on its way out.
    pub fn everybody(&self) -> Result<Vec<Staker>, String> {
        if self.clean.is_some() { return self.clean_stakers(); }
        let all = self.rpc.owned(&self.program(), samasika::STAKER_LEN)?;
        // The program has other vaults' stakers too.
        Ok(all.iter().filter_map(|(at, a)| Staker::from_bytes(&a.data).filter(|s| self.staker_address(&s.key) == *at)).collect())
    }

    /// Everybody whose stake is in the table, which has the root `root`, and the weights by the tables of `epochs`. They are looked up when the root or the last epoch is
    /// another than last time: a stake that moves behind another counts there from the next epoch on.
    fn stakers(&self, root: &[u8; 32], epochs: &std::ops::Range<u64>) -> Result<Staked, String> {
        let Some(last) = &self.stakers else { return Ok(Staked::default()) };
        let mut last = last.lock().map_err(|_| "a thread stopped while it read the stakers")?;
        if last.0 == (*root, epochs.end) {
            return Ok(last.1.clone());
        }
        let (mut all, mut voters) = (vec![], vec![]);
        let mut stood: Vec<(u64, Vec<Stake>)> = epochs.clone().map(|e| (e, vec![])).collect();
        for (at, a) in self.rpc.owned(&self.program(), samasika::STAKER_LEN)? {
            // The program has other vaults' stakers too.
            let Some(s) = Staker::from_bytes(&a.data).filter(|s| self.staker_address(&s.key) == at) else { continue };
            let with = |bonded: u64| Stake { key: s.key, vrf: s.vrf, bonded, place: s.place };
            if s.bonded > 0 {
                all.push(with(s.bonded));
            }
            for (e, list) in &mut stood {
                list.extend(s.stood_at(*e).filter(|b| b.stake > 0).map(|b| with(b.stake)));
            }
            voters.push(Voter { key: s.key, weights: epochs.clone().filter_map(|e| Some((e, s.weight_at(e)?))).collect() });
        }
        let found = (all, voters, stood);
        if ledger_run::bytes(&table_of(&found.0).root()) == *root {
            *last = ((*root, epochs.end), found.clone());
        }
        Ok(found)
    }

    /// Stake `amount` more of the client's `$DREGG` under its key, for wins drawn with `vrf`, all of its stake behind `to`: whose certificates it counts for. Another staker may take the place a new one asked for: then it asks again.
    pub fn stake_behind(&self, amount: u64, vrf: &[u64; 4], to: &Address) -> Result<u64, String> {
        if self.clean.is_some() { return self.bond(amount, vrf, to); }
        let key = self.operator()?;
        let me = key.pubkey().to_bytes();
        let data = [&[vault::STAKER_BOND][..], &amount.to_le_bytes(), &ledger_run::bytes(vrf), to].concat();
        let place = || -> Result<u32, String> {
            match self.staker(&me)? {
                Some(s) => Ok(s.place),
                None => samasika::next_place(&self.vault_data()?).ok_or_else(|| "the table of stakes is full".into()),
            }
        };
        let was = self.staker(&me)?;
        let left = was.map_or(me, |s| s.to);
        let stood = was.map_or(vec![], |s| self.stood_behind(&s));
        let mut at = place()?;
        loop {
            let tokens = self.operator_tokens;
            let holders = [&left, to].map(|k| rw(self.staker_address(k)));
            let mut accounts = vec![signer(key), rw(self.vault()), rw(self.staker_address(&me))];
            accounts.extend(holders);
            accounts.extend([rw(tokens), ro(tokens), rw(self.bond_account), ro(TOKEN), ro(SYSTEM)]);
            accounts.extend(self.pages(at));
            accounts.extend(stood.iter().cloned());
            match self.send(&[self.ix(accounts, data.clone())], &[key], CALL_UNITS) {
                Ok(units) => return Ok(units),
                Err(e) => {
                    let now = place()?;
                    if now == at {
                        return Err(e);
                    }
                    at = now;
                }
            }
        }
    }

    /// The same, behind itself.
    pub fn stake(&self, amount: u64, vrf: &[u64; 4]) -> Result<u64, String> {
        self.stake_behind(amount, vrf, &self.operator()?.pubkey().to_bytes())
    }

    /// The entry of the vault's queue by which `from` pays `lamports` into the account at `account`. They come back to `back`, and not to `from`, if no batch can take them in.
    fn paid_in(&self, from: AccountMeta, index: u64, lamports: u64, account: &Address, back: &Address) -> Instruction {
        if self.clean.is_some() {
            return self.payment_ix(from, index, lamports, account, back);
        }
        let data = [&[vault::DEPOSIT][..], &lamports.to_le_bytes(), &panzk_zkvm::solana_squared::solana_key(account), back].concat();
        self.ix(vec![from, rw(self.vault()), rw(self.record(vault::DEPOSIT_SEED, index)), ro(SYSTEM)], data)
    }

    /// The number that the next entry of the vault's queue has.
    fn next_entry(&self) -> Result<u64, String> {
        if self.clean.is_some() { return Ok(self.head()?.total); }
        self.vault_data().and_then(|v| u64_at(&v, vault::V_DEPOSITS))
    }

    /// A transaction by which `by` pays `lamports` into the account at `account`, for `by` to sign. It is good until somebody else's entry takes the number in the queue that it names.
    pub fn asks_for(&self, by: &Address, account: &Address, lamports: u64) -> Result<Vec<u8>, String> {
        let from = Pubkey::new_from_array(*by);
        let pays = self.paid_in(AccountMeta::new(from, true), self.next_entry()?, lamports, account, by);
        let message = Message::new_with_blockhash(&[pays], Some(&from), &self.rpc.latest_blockhash()?);
        let unsigned = VersionedTransaction { signatures: vec![Signature::default()], message: VersionedMessage::Legacy(message) };
        bincode::serialize(&unsigned).map_err(|e| format!("a transaction: {e}"))
    }

    /// Give lamports to somebody: `here` for their account of the ledger at `account`, and `above` to their address `to`. The transaction's signature. `sends` is told the
    /// signature and the blockhash of each transaction before it is sent, and of several only the last can land.
    pub fn give(&self, account: &Address, to: &Address, here: u64, above: u64, mut sends: impl FnMut(&str, &Hash) -> Result<(), &'static str>) -> Result<String, Unlanded> {
        let payer = self.payer().map_err(Unlanded::Refused)?;
        let who = Pubkey::new_from_array(*to);
        let next = || self.next_entry().map_err(Unlanded::Refused);
        let mut index = next()?;
        loop {
            let deposit = self.paid_in(signer(payer), index, here, account, to);
            let gift = solana_system_interface::instruction::transfer(&payer.pubkey(), &who, above);
            let blockhash = self.rpc.latest_blockhash().map_err(Unlanded::Refused)?;
            let tx = signed_tx(&[gift, deposit], &[payer], CALL_UNITS, blockhash).map_err(Unlanded::Refused)?;
            sends(&tx.signatures[0].to_string(), &blockhash).map_err(|e| Unlanded::Refused(e.into()))?;
            match self.rpc.submit(&tx) {
                Ok(_) => return Ok(tx.signatures[0].to_string()),
                // Another entry took the number.
                Err(Unlanded::Refused(e)) => match next()? {
                    now if now == index => return Err(Unlanded::Refused(e)),
                    now => index = now,
                },
                Err(e) => return Err(e),
            }
        }
    }

    /// Where `of` has its `$DREGG`.
    pub fn tokens_of(&self, of: &Address) -> Address {
        associated_token_address(of, &self.mint.to_bytes())
    }

    /// How much `$DREGG` is in that account. `None`: there is no such account yet.
    pub fn dregg(&self, of: &Address) -> Result<Option<u64>, String> {
        let at = Pubkey::new_from_array(self.tokens_of(of));
        self.account(&at)?.map(|a| if a.owner == TOKEN.to_bytes() { u64_at(&a.data, 64) } else { Err(format!("{at} is no token account")) }).transpose()
    }

    /// Open the token account of the client's payer, which pays its rent.
    pub fn open_tokens(&self) -> Result<(), String> {
        let payer = self.payer()?;
        let me = payer.pubkey();
        let accounts = vec![signer(payer), rw(Pubkey::new_from_array(self.tokens_of(&me.to_bytes()))), ro(me), ro(self.mint), ro(SYSTEM), ro(TOKEN)];
        // The one of the two that is good also when the account is there.
        self.send(&[Instruction { program_id: ASSOCIATED_TOKEN, accounts, data: vec![1] }], &[payer], CALL_UNITS).map(drop)
    }

    /// Give `amount` of the payer's `$DREGG` to `to`, which has an account for it. `sends` as in [`Self::give`].
    pub fn give_dregg_to(&self, to: &Address, amount: u64, mut sends: impl FnMut(&str, &Hash) -> Result<(), &'static str>) -> Result<String, Unlanded> {
        let payer = self.payer().map_err(Unlanded::Refused)?;
        let at = |k: &Address| rw(Pubkey::new_from_array(self.tokens_of(k)));
        // SPL Token `Transfer`.
        let pays = Instruction { program_id: TOKEN, accounts: vec![at(&payer.pubkey().to_bytes()), at(to), signer(payer)], data: [&[3][..], &amount.to_le_bytes()].concat() };
        let blockhash = self.rpc.latest_blockhash().map_err(Unlanded::Refused)?;
        let tx = signed_tx(&[pays], &[payer], CALL_UNITS, blockhash).map_err(Unlanded::Refused)?;
        sends(&tx.signatures[0].to_string(), &blockhash).map_err(|e| Unlanded::Refused(e.into()))?;
        self.rpc.submit(&tx).map(|_| tx.signatures[0].to_string())
    }

    /// Take `amount` of the client's stake out of the table.
    pub fn unstake(&self, amount: u64) -> Result<u64, String> {
        if self.clean.is_some() { return self.unbond(amount); }
        let key = self.operator()?;
        let me = key.pubkey().to_bytes();
        let s = self.staker(&me)?.ok_or("no stake")?;
        let mut accounts = vec![signer(key), rw(self.vault()), rw(self.staker_address(&me)), rw(self.staker_address(&s.to))];
        accounts.extend(self.pages(s.place));
        accounts.extend(self.stood_behind(&s));
        self.send(&[self.ix(accounts, [&[vault::STAKER_UNBOND][..], &amount.to_le_bytes()].concat())], &[key], CALL_UNITS)
    }

    /// Have a staker paid back what waited out its window: anybody may.
    pub fn release_stake(&self, staker: &Address) -> Result<u64, String> {
        if self.clean.is_some() { return self.withdraw(staker); }
        let s = self.staker(staker)?.ok_or("no stake")?;
        let [leaves, ..] = self.pages(s.place);
        let (who, to) = (Pubkey::new_from_array(*staker), Pubkey::new_from_array(s.payout));
        let mut accounts = vec![rw(who), rw(self.vault()), rw(self.staker_address(staker)), rw(to), rw(self.bond_account), ro(TOKEN), leaves];
        accounts.extend(self.stood_behind(&s));
        self.send(&[self.ix(accounts, vec![vault::STAKER_RELEASE])], &[self.payer()?], CALL_UNITS)
    }

    /// Take from a stake what it shares of the conviction of `guilty`, behind whom it stood in a table by which that one signed twice: anybody may, and has a tenth.
    pub fn share_conviction(&self, staker: &Address, guilty: &Address) -> Result<u64, String> {
        let s = self.staker(staker)?.ok_or("no stake")?;
        let of = |k: &Address| rw(self.staker_address(k));
        let mut accounts = vec![rw(self.vault()), of(staker), of(guilty), of(&s.to), rw(self.bond_account), rw(self.mint), rw(self.finder_tokens), ro(TOKEN)];
        accounts.extend(self.pages_there(s.place)?);
        self.send(&[self.ix(accounts, vec![vault::STAKER_SHARE])], &[self.payer()?], CALL_UNITS)
    }

    fn ix(&self, accounts: Vec<AccountMeta>, data: Vec<u8>) -> Instruction {
        Instruction { program_id: self.program(), accounts, data }
    }

    pub(crate) fn send(&self, instructions: &[Instruction], by: &[&Keypair], units: u32) -> Result<u64, String> {
        Ok(self.try_send(instructions, by, units)?)
    }

    /// A transaction that pays each of `to` so many lamports.
    pub(crate) fn payment(&self, to: &[(Address, u64)]) -> Result<VersionedTransaction, String> {
        let by = self.payer()?;
        let all: Vec<Instruction> = to.iter().map(|(k, n)| solana_system_interface::instruction::transfer(&by.pubkey(), &Pubkey::new_from_array(*k), *n)).collect();
        signed_tx(&all, &[by], CALL_UNITS, self.rpc.latest_blockhash()?)
    }

    fn try_send(&self, instructions: &[Instruction], by: &[&Keypair], units: u32) -> Result<u64, Unlanded> {
        let blockhash = self.rpc.latest_blockhash().map_err(Unlanded::Unanswered)?;
        self.rpc.submit(&signed_tx(instructions, by, units, blockhash).map_err(Unlanded::Refused)?)
    }

    pub(crate) fn account(&self, key: &Pubkey) -> Result<Option<L1Account>, String> {
        Ok(self.rpc.accounts(std::slice::from_ref(key))?.pop().flatten())
    }

    /// The bytes of the program at `id`, with whatever is behind them in its account. One that can be replaced names the account with them (the state `Program` of Solana's loader), where they are
    /// behind 45 others.
    pub(crate) fn program_bytes(&self, id: &Pubkey) -> Result<Vec<u8>, String> {
        let a = self.account(id)?.filter(|a| a.executable).ok_or_else(|| format!("there is none at {id}"))?;
        let Some(at) = a.data.strip_prefix(&2u32.to_le_bytes()).and_then(|at| <[u8; 32]>::try_from(at).ok()) else { return Ok(a.data) };
        let held = self.account(&Pubkey::new_from_array(at))?.ok_or_else(|| format!("{id} is closed"))?;
        Ok(held.data.get(45..).unwrap_or_default().to_vec())
    }

    /// Inspect only the header, without reading the deposit queue or any payer.
    /// A custody header binds both circuit pins in `head`. A legacy header
    /// binds the ledger and its sealed key digests through V_EXECUTION.
    pub(crate) fn check_vault(&self, m: &NetworkManifest) -> Result<(), String> {
        let frozen = if self.clean.is_some() {
            self.head()?.frozen
        } else {
            let v = self.vault_data()?;
            check_execution(&execution_name(m)?, &bytes_at(&v, vault::V_EXECUTION)?)?;
            v[vault::V_FROZEN] == 1
        };
        if frozen { Err("the vault is frozen".into()) } else { Ok(()) }
    }

    /// Whose signature replaces the program at `id`: `None` is nobody's, for good.
    pub(crate) fn replaced_by(&self, id: &Pubkey) -> Result<Option<Pubkey>, String> {
        let a = self.account(id)?.filter(|a| a.executable).ok_or_else(|| format!("there is no program at {id}"))?;
        let held = match a.data.strip_prefix(&2u32.to_le_bytes()).and_then(|at| <[u8; 32]>::try_from(at).ok()) {
            Some(at) if a.owner == UPGRADEABLE.to_bytes() => self.account(&Pubkey::new_from_array(at))?.map(|p| p.data),
            _ => None,
        };
        authority_of(&a.owner, held.as_deref()).map_err(|e| format!("{id}: {e}"))
    }

    pub(crate) fn vault_data(&self) -> Result<Vec<u8>, String> {
        self.of_vault(self.account(&self.vault())?)
    }

    /// The vault's bytes, of an account that is a vault.
    fn of_vault(&self, a: Option<L1Account>) -> Result<Vec<u8>, String> {
        let a = a.ok_or_else(|| format!("no vault at {} on this L1", self.vault()))?;
        if a.owner != self.program_id || a.data.len() != self.clean.as_ref().map_or(vault::VAULT_SPACE, |_| clean::VAULT_LEN) || !a.data.starts_with(vault::VAULT_SEED) {
            return Err(format!("the account at {} is not a vault of {}", self.vault(), self.program()));
        }
        Ok(a.data)
    }

    /// Derive a fixed window from a finalized vault, then read it together
    /// with the vault again in one bank. A concurrent change of window retries.
    pub(crate) fn settled_whole(&self) -> Result<(Vec<u8>, crate::l1_snapshot::proof::Records, crate::l1_snapshot::proof::Records), String> {
        use crate::l1_snapshot::proof::window;
        let mut head = window(&self.of_vault(self.rpc.finalized_accounts(&[self.vault()])?.pop().flatten())?)?;
        for _ in 0..5 {
            let inbox = head.inbox_from..head.deposits;
            let payouts = head.first..head.settled;
            let out = if head.clean { vault::OUTBOX_V3_SEED } else { vault::BATCH_SEED };
            let keys: Vec<_> = std::iter::once(self.vault())
                .chain(inbox.clone().map(|i| self.record(vault::INBOX_V3_SEED, i)))
                .chain(payouts.clone().map(|i| self.record(out, i))).collect();
            let accounts = self.rpc.finalized_accounts(&keys)?;
            if accounts.len() != keys.len() {
                return Err("incomplete L1 snapshot".into());
            }
            let mut read = accounts.into_iter();
            let data = self.of_vault(read.next().flatten())?;
            let now = window(&data)?;
            if now != head {
                head = now;
                continue;
            }
            let mut records = |range: std::ops::Range<u64>| {
                let mut rows = Vec::new();
                for i in range {
                    if let Some(a) = read.next().flatten() {
                        if a.owner != self.program_id || a.executable {
                            return Err("wrong program for a snapshot record");
                        }
                        rows.push((i, a.data));
                    }
                }
                Ok(rows)
            };
            return Ok((data, records(inbox)?, records(payouts)?));
        }
        Err("the vault moves faster than it is read".into())
    }

    /// Accounts of entries that wait in the queue of the vault `v`, in a slot in which the same ones wait. `None`: in the slot of the answer they do not. A batch took some in, a frozen
    /// vault gave one back, or the node that answered is behind the one that had `v`. Entries that came after those of `v` change nothing about them.
    fn beside(&self, v: &[u8], keys: &[Pubkey]) -> Result<Option<Vec<Option<L1Account>>>, String> {
        let mut read = self.rpc.accounts(&[&[self.vault()][..], keys].concat())?.into_iter();
        let now = self.of_vault(read.next().flatten())?;
        let same = |from: usize, to: usize| now[from..to] == v[from..to];
        let there = u64_at(&now, vault::V_DEPOSITS)? >= u64_at(v, vault::V_DEPOSITS)?;
        Ok((there && same(vault::V_INBOX, vault::V_INBOX_CHAIN) && same(vault::V_FROZEN, vault::V_ESCAPED)).then(|| read.collect()))
    }

    /// The entries that wait in the queue of the vault `v`, with what they bring; `None` when the queue moved before all were read.
    fn waiting(&self, v: &[u8]) -> Result<Option<Vec<L1DepositWire>>, String> {
        let frozen = v[vault::V_FROZEN] == 1;
        // The entries that are accounts, whose bytes are in their shells.
        let mut shells: Vec<(usize, Pubkey, Vec<u8>)> = Vec::new();
        let mut pending = Vec::new();
        let waiting: Vec<u64> = (u64_at(v, vault::V_INBOX)?..u64_at(v, vault::V_DEPOSITS)?).collect();
        for some in waiting.chunks(MOST_ACCOUNTS - 1) {
            let records: Vec<Pubkey> = some.iter().map(|i| self.record(vault::DEPOSIT_SEED, *i)).collect();
            let Some(read) = self.beside(v, &records)? else { return Ok(None) };
            for (index, r) in some.iter().zip(read) {
                let r = match r {
                    Some(r) if r.owner == self.program_id && r.data.len() >= vault::DEPOSIT_LEN => r.data,
                    // Given back already.
                    _ if frozen => continue,
                    _ => return Err(format!("deposit {index} has no record")),
                };
                let (kind, back) = (u64_at(&r, vault::D_KIND)?, bytes_at(&r, vault::D_BACK)?);
                if kind == ledger_run::ACCOUNT {
                    shells.push((pending.len(), Pubkey::new_from_array(back), r[vault::DEPOSIT_LEN..].to_vec()));
                }
                pending.push(L1DepositWire {
                    index: *index,
                    asset: NATIVE,
                    amount: u64_at(&r, vault::D_AMOUNT)?,
                    to_hex: hex::encode(bytes_at::<50>(&r, vault::D_TO)?),
                    back_pubkey: back,
                    kind,
                    brings_hex: hex::encode(&r[vault::DEPOSIT_LEN..]),
                    since: u64_at(&r, vault::D_SLOT)?,
                    mint: [0; 32],
                    decimals: 0,
                    custody_kind: None,
                    chain: [0; 32],
                });
            }
        }
        for some in shells.chunks(MOST_ACCOUNTS - 1) {
            let keys: Vec<Pubkey> = some.iter().map(|s| s.1).collect();
            let Some(read) = self.beside(v, &keys)? else { return Ok(None) };
            for ((at, key, digest), shell) in some.iter().zip(read) {
                let shell = shell.filter(|s| s.owner == self.program_id && s.data.len() >= crossing::S_DATA);
                let d = &mut pending[*at];
                if let Some(s) = shell {
                    d.brings_hex = hex::encode([&s.data[crossing::S_OWNER..crossing::S_PAYER], &s.data[crossing::S_DATA..]].concat());
                }
                if d.to_entry()?.of.what != dsig_solana_wire::claim_run::dg(digest) {
                    return Err(format!("deposit {}: its account is not in its shell {key}", d.index));
                }
            }
        }
        Ok(Some(pending))
    }

    /// Open the manifest's vault in its genesis state, stake the operator's least bond, and let the accounts of the manifest's programs cross. The token accounts and the programs are there already.
    pub fn open_and_bond(&self, manifest: &NetworkManifest, authority: &Keypair) -> Result<u64, String> {
        let namespace = manifest.namespace()?;
        if vault_address(&self.program_id, &authority.pubkey().to_bytes(), &namespace) != self.vault_address {
            return Err("the manifest's vault is not the one this authority opens under this namespace".into());
        }
        let operator = self.operator()?;
        if operator.pubkey().to_bytes() != manifest.operator_pubkey()? {
            return Err("the operator's key is not the manifest's".into());
        }
        if self.clean.is_some() {
            return self.initialize(manifest, authority);
        }
        let (execution, genesis) = (execution_name(manifest)?, manifest.genesis_ledger()?.commitment());
        // The first two epochs are drawn with the table as slot 0 begins, so where there are many producers they have some time to stake before it.
        let begins = match &manifest.producers {
            Some(_) => u64_at(&self.account(&SYSVAR_CLOCK)?.ok_or("no clock on this L1")?.data, 0)? + STAKING_SLOTS,
            None => 0,
        };
        // The ledger is a step ledger, whoever vouches for it, so the vault can end without its committee.
        // An entry of the queue may wait as long as a batch is waited for: then none settles without it. The ledger's clock is L1's, from `begins` or now on.
        let numbers = [manifest.lease_slots, manifest.unbond_slots, manifest.min_bond, manifest.wind_slots].map(u64::to_le_bytes).concat();
        let data = [&[vault::OPEN][..], &namespace, self.mint.as_ref(), &genesis, &manifest.vault_committee()?, &numbers, &execution, &manifest.lease_slots.to_le_bytes(), &vault::Mempool::default().to_bytes(), &begins.to_le_bytes(), &manifest.slot_len.to_le_bytes(), &ENTRY_GAP.min(manifest.lease_slots).to_le_bytes()].concat();
        let accounts = vec![signer(authority), rw(self.vault()), ro(self.bond_account), ro(SYSTEM)];
        // Begun again after it was stopped, it goes on from what is there.
        let mut units = 0;
        if self.account(&self.vault())?.is_none_or(|a| a.owner != self.program_id) {
            units += self.send(&[self.ix(accounts, data)], &[authority], CALL_UNITS).map_err(|e| format!("opening the vault: {e}"))?;
        }
        if self.staker(&operator.pubkey().to_bytes())?.is_none() {
            let bond = manifest.producers.as_ref().and_then(|p| p.list.first()).map_or(manifest.min_bond, |p| p.stake);
            units += self.stake(bond, &manifest.operator_vrf()?).map_err(|e| format!("bonding the operator: {e}"))?;
        }
        Ok(units + self.let_cross(manifest)?)
    }

    /// Have the producers after the first stake what the manifest says they do, in its order: `keys` are theirs. One that has a stake keeps it.
    pub fn stake_producers(&self, manifest: &NetworkManifest, keys: Vec<Keypair>) -> Result<(), String> {
        let Some(p) = &manifest.producers else { return Ok(()) };
        for (e, key) in p.list.iter().skip(1).zip(keys) {
            let one = Self::new(self.rpc.clone(), manifest, self.payer.clone(), Some(Arc::new(key)))?;
            if hex::encode(one.staker) != e.ed25519_pubkey_hex.to_ascii_lowercase() {
                return Err("a key that is not the producer's in the manifest".into());
            }
            if one.staker(&one.staker)?.is_none() {
                let vrf = dsig_solana_wire::claim_run::dg(&crate::config::decode_hex_exact::<32>("vrf_pubkey_hex", &e.vrf_pubkey_hex)?);
                one.stake(e.stake, &vrf).map_err(|x| format!("the stake of producer {}: {x}", e.ed25519_pubkey_hex))?;
            }
        }
        Ok(())
    }

    /// What whoever settles a batch has to have, whatever is in it: fees, and in a vault that checks proofs the rent of all that is there at one time, which it has back afterwards.
    pub fn needs_to_settle(&self, _execution: &crate::config::L1ExecutionKind) -> Result<u64, String> {
        let lent = self.rpc.rent_exempt_minimum(MOST_LENT)?;
        Ok(lent + SETTLING_FEES)
    }

    /// Whether the account that `by` sealed for `digest` is there and holds `payload`. L1 goes by the digest that it took when the account was frozen and not by whose it is; the bytes are looked at here
    /// because whoever sealed it is somebody else.
    fn sealed_by(&self, by: &Pubkey, digest: &[u8; 32], payload: &[u8]) -> Result<Option<Pubkey>, String> {
        let at = self.pda(&[wire::VK_SEED, by.as_ref(), digest]);
        let held = self.rpc.accounts(&[at])?.into_iter().next().flatten().filter(|a| a.owner == self.program_id);
        let good = held.is_some_and(|a| a.data.get(wire::VK_PHASE) == Some(&wire::PHASE_FROZEN) && a.data.get(wire::VK_DIGEST..wire::VK_PHASE) == Some(&digest[..]) && a.data.get(wire::VK_HEADER_BYTES..) == Some(payload));
        Ok(good.then_some(at))
    }

    /// The account of the sealed key, or rows of circuits, `vk_words`: the payer's own, or the one that the manifest's sealer has. Where neither is there it is written and frozen. A key half written by
    /// a client that stopped is written to its end.
    pub fn seal_key(&self, vk_words: &[u64]) -> Result<Pubkey, String> {
        if self.clean.is_some() { return Err("proof vault keys are pinned at initialization".into()); }
        let payer = self.payer()?;
        let (payload, digest) = (sealed(vk_words), sealed_key_digest(vk_words));
        let mut keys = self.keys.lock().map_err(|_| "a thread stopped while it sealed a key")?;
        if let Some(k) = keys.get(&(self.program_id, digest)) {
            return Ok(*k);
        }
        let account = self.pda(&[wire::VK_SEED, payer.pubkey().as_ref(), &digest]);
        let head = self.rpc.data_prefix(&account, wire::VK_HEADER_BYTES)?.filter(|h| !h.is_empty());
        if head.is_none()
            && let Some(by) = self.sealer.filter(|k| *k != payer.pubkey())
            && let Some(theirs) = self.sealed_by(&by, &digest, &payload)?
        {
            keys.insert((self.program_id, digest), theirs);
            return Ok(theirs);
        }
        match &head {
            Some(h) if h.get(wire::VK_PHASE) == Some(&wire::PHASE_FROZEN) => {
                keys.insert((self.program_id, digest), account);
                return Ok(account);
            }
            Some(_) => {}
            None => {
                self.begin_bytes(account, &digest, payload.len())?;
            }
        }
        self.write_bytes(self.program(), account, &payload)?;
        self.send(&[self.ix(vec![signer(payer), rw(account)], vec![wire::OP_FREEZE_VK])], &[payer], HEAVY_UNITS)?;
        keys.insert((self.program_id, digest), account);
        Ok(account)
    }

    /// Seal every deployed Solana program and crank `CLAIMS_PROGRAM` until its `RECORD_SEED` PDA is
    /// hashed (`done == 1`), returning `(sealed_account, record_pda)` pairs in chain order.
    pub fn seal_programs_cached(&self, keep: bool) -> Result<Vec<(Pubkey, Pubkey)>, String> {
        if self.programs.is_empty() {
            return Ok(Vec::new());
        }
        {
            let guard = self.sealed_programs.lock().map_err(|_| "program sealing lock poisoned")?;
            if let Some(cached) = &*guard {
                return Ok(cached.clone());
            }
        }
        let payer = self.payer()?;
        let mut out = Vec::with_capacity(self.programs.len());
        for w in &self.programs {
            let account = self.seal_key(w)?;
            if keep {
                self.keep_sealed(&self.program_id, &account)?;
            }
            let digest = sealed_key_digest(w);
            let record = self.pda(&[dsig_solana_wire::claim_run::RECORD_SEED, &digest]);
            loop {
                let done = self
                    .rpc
                    .accounts(&[record])?
                    .into_iter()
                    .next()
                    .flatten()
                    .and_then(|a| dsig_solana_wire::claim_run::record(&a.data).map(|r| r.done == 1))
                    .unwrap_or(false);
                if done {
                    break;
                }
                let ix = self.ix(
                    vec![signer(payer), ro(account), rw(record), ro(Pubkey::default())],
                    [&[vault::CLAIMS_PROGRAM][..], &1_200_000u32.to_le_bytes()].concat(),
                );
                self.send(&[ix], &[payer], HEAVY_UNITS)?;
            }
            out.push((account, record));
        }
        let mut guard = self.sealed_programs.lock().map_err(|_| "program sealing lock poisoned")?;
        *guard = Some(out.clone());
        Ok(out)
    }

    /// The custody vault counts proofs. Its live outboxes are indexed by
    /// that counter, while headers count batches. Recover a payout only if
    /// the ordered leaves reproduce an actual outbox of this vault.
    fn custody_payout(
        &self, seq: u64, mut batch: impl FnMut(u64) -> Result<(Header, Vec<Exit>), String>,
    ) -> Result<Option<PreparedPayout<'_, R>>, String> {
        const WIDTH: u64 = panzk_zkvm::solana_squared::step::closed::custody_span::MAX_BATCHES as u64;
        let h = self.head()?;
        if seq >= h.batch.saturating_mul(WIDTH) { return Err(format!("batch {seq} is not settled")); }
        let mut seen = BTreeMap::new();
        let mut get = |n| -> Result<(Header, Vec<Exit>), String> {
            if let std::collections::btree_map::Entry::Vacant(e) = seen.entry(n) {
                let (header, exits) = batch(n)?;
                if header.seq != n || header.instance != self.vault_address {
                    return Err("a header of another batch or vault".into());
                }
                e.insert((header, exits));
            }
            Ok(seen[&n].clone())
        };
        let (asked, own) = get(seq)?;
        let at_head = |b: &Header| b.post_state[..32] == h.state && b.inbox == h.consumed;
        let last_header = if seq >= h.batch - 1 && at_head(&asked) { seq } else {
            // The first h.batch headers must exist. With only singleton
            // settlements this first probe identifies the exact record.
            let mut n = h.batch - 1;
            loop {
                if at_head(&get(n)?.0) { break n; }
                n += 1;
                if n >= h.batch.saturating_mul(WIDTH) { return Err("vault state missing from the batch history".into()); }
            }
        };
        if seq > last_header { return Err(format!("batch {seq} is not settled")); }
        if own.is_empty() { return Ok(None); }
        let extra = last_header + 1 - h.batch;
        // A settlement covering seq is at most seq and at least floor(seq / WIDTH).
        // Read the newest addresses first, stopping at the first matching tree.
        let mut end = h.batch.min(seq + 1);
        let floor = if seq == last_header { h.batch - 1 } else { (seq / WIDTH).max(seq.saturating_sub(extra)) };
        while end > floor {
            let start = end.saturating_sub(MOST_ACCOUNTS as u64).max(floor);
            let keys: Vec<_> = (start..end).rev().map(|i| self.record(vault::OUTBOX_V3_SEED, i)).collect();
            let records = self.rpc.accounts(&keys)?;
            if records.len() != keys.len() { return Err("incomplete outbox response".into()); }
            for (id, a) in (start..end).rev().zip(records) {
                let Some(a) = a else { continue };
                if a.owner != self.program_id { return Err("wrong outbox owner".into()); }
                let r = vault::BatchOutboxV3::from_bytes(&a.data).ok_or("invalid outbox")?;
                // A V3 outbox binds the leaves but no batch numbers. Check
                // every possible placement of this record, including ones
                // that do not contain the requested batch.
                let mut found: Option<PreparedPayout<'_, R>> = None;
                let mut other = false;
                // The later proofs cover between one and WIDTH headers each.
                // Extend each possible start once, including non-dyadic lengths.
                let later = h.batch - id - 1;
                let earliest = last_header.saturating_sub(later.saturating_mul(WIDTH));
                let latest = last_header - later;
                let from = id.max(earliest.saturating_sub(WIDTH - 1));
                let to = id.saturating_mul(WIDTH).min(latest);
                for first in (from..=to).rev() {
                    let mut all = Payout { first, last: first, outbox: id, own: 0..0, exits: vec![] };
                    let mut prior: Option<Header> = None;
                    for n in first..=latest.min(first.saturating_add(WIDTH - 1)) {
                        let (b, exits) = get(n)?;
                        if prior.is_some_and(|p| p.post_state != b.prev_state || p.epoch != b.epoch) { break }
                        if n == seq { all.own = all.exits.len()..all.exits.len() + exits.len(); }
                        all.exits.extend(exits);
                        if all.exits.len() as u64 > r.exits_count { break }
                        prior = Some(b);
                        if n < earliest || all.exits.len() as u64 != r.exits_count || later == 0 && !at_head(&b) { continue }
                        // A longer placement can only add empty headers. The
                        // requested header has exits, so neither inclusion nor
                        // its bit can change. Keep the shortest matching end.
                        let tree = clean::payout_tree(&self.vault_address, id, &all.exits)?;
                        if tree.root() != r.exits_merkle_root { break }
                        all.last = n;
                        if all.own.is_empty() {
                            other = true;
                        } else if let Some(p) = &mut found {
                            other |= p.all.own != all.own || p.all.exits != all.exits;
                            p.all.first = p.all.first.max(first);
                            p.all.last = p.all.last.min(n);
                        } else {
                            found = Some(PreparedPayout { client: self, all, tree: PayoutTree::Clean(tree) });
                        }
                        break;
                    }
                }
                if found.is_some() {
                    if other { return Err("ambiguous batch range for custody outbox".into()); }
                    return Ok(found);
                }
                if extra == 0 || seq == last_header {
                    return Err("exits do not match the outbox".into());
                }
            }
            end = start;
        }
        Ok(None)
    }

    /// Return the ordered exits and claim record of the settlement covering the requested batch.
    pub fn settled_with(&self, seq: u64, batch: impl FnMut(u64) -> Result<(Header, Vec<Exit>), String>) -> Result<Option<Payout>, String> {
        Ok(self.settled_payout(seq, batch)?.map(|p| p.all))
    }

    pub(crate) fn is_direct_vault(&self) -> bool {
        self.clean.is_none()
    }

    fn batch_identity(&self, b: &L1Account) -> Option<[u8; vault::B_LEFT]> {
        if b.owner != self.program_id || b.executable || b.lamports == 0 || b.data.len() != vault::BATCH_LEN
            || !b.data.starts_with(vault::BATCH_SEED) || u64_at(&b.data, vault::B_LEFT).ok()? == 0
        {
            return None;
        }
        b.data[..vault::B_LEFT].try_into().ok()
    }

    pub(crate) fn settled_payout(
        &self, seq: u64, mut batch: impl FnMut(u64) -> Result<(Header, Vec<Exit>), String>,
    ) -> Result<Option<PreparedPayout<'_, R>>, String> {
        if self.clean.is_some() {
            return self.custody_payout(seq, batch);
        }
        let from = seq.saturating_sub(vault::MOST_AT_ONCE as u64 - 1);
        let records: Vec<Pubkey> = (from..=seq).rev().map(|n| self.record(vault::BATCH_SEED, n)).collect();
        // In one slot: a node that is behind has no record yet of a batch that another says is settled.
        let mut read = self.rpc.accounts(&[&[self.vault()][..], &records].concat())?.into_iter();
        let next = u64_at(&self.of_vault(read.next().flatten())?, vault::V_SEQ)?;
        if next <= seq {
            return Err(format!("batch {seq} is not settled"));
        }
        // No two have a batch in common, so it is the last of those at or before it, or none.
        let Some((first, record)) = (from..=seq).rev().zip(read).find_map(|(n, a)| Some((n, a.filter(|r| r.data.len() == vault::BATCH_LEN)?))) else { return Ok(None) };
        let mut all = Payout { first, outbox: first, last: first, exits: vec![], own: 0..0 };
        for n in first..next.min(first + vault::MOST_AT_ONCE as u64) {
            let (header, exits) = batch(n)?;
            if n == seq {
                all.own = all.exits.len()..all.exits.len() + exits.len();
            }
            all.exits.extend(exits);
            if header.digest(&HostKeccak256)[..] == record.data[vault::B_DIGEST..vault::B_EXITS] {
                all.last = n;
                if all.exits.len() > vault::MAX_EXITS { return Err("more exits than a settlement has".into()); }
                let identity = self.batch_identity(&record).filter(|_| header.instance == self.vault_address && header.seq == n);
                let tree = PayoutTree::Legacy { paths: LegacyPaths::new(), identity, next };
                return Ok((n >= seq).then_some(PreparedPayout { client: self, all, tree }));
            }
        }
        Err(format!("L1 settled batch {first} with another one than these"))
    }

    /// Which of the `n` exits that L1 settled at once from batch `seq` on nobody has claimed. L1 closes their record when all are.
    pub fn unclaimed(&self, seq: u64, n: usize) -> Result<Vec<usize>, String> {
        if self.clean.is_some() {
            if seq >= self.head()?.batch { return Err(format!("batch {seq} is not settled")); }
            let Some(r) = self.outbox(seq)? else { return Ok(vec![]); };
            return Ok((0..n.min(r.exits_count as usize)).filter(|i| !r.is_claimed(*i)).collect());
        }
        // In one slot: a node that is behind has no record yet of a batch that another says is settled.
        let mut read = self.rpc.accounts(&[self.vault(), self.record(vault::BATCH_SEED, seq)])?.into_iter();
        if u64_at(&self.of_vault(read.next().flatten())?, vault::V_SEQ)? <= seq {
            return Err(format!("batch {seq} is not settled"));
        }
        let Some(r) = read.next().flatten().map(|a| a.data).filter(|r| r.len() == vault::BATCH_LEN) else { return Ok(vec![]) };
        Ok((0..n.min(vault::MAX_EXITS)).filter(|i| r[vault::B_CLAIMED + i / 8] >> (i % 8) & 1 == 0).collect())
    }

    /// The address of the account that is away in `shell`.
    pub fn shell_address(&self, shell: &Address) -> Result<Address, String> {
        let held = self.rpc.data_prefix(&Pubkey::new_from_array(*shell), crossing::S_OWNER)?.filter(|s| s.starts_with(crossing::SHELL_SEED));
        bytes_at(&held.ok_or("no account is away there")?, crossing::S_KEY)
    }

    fn legacy_exit(
        &self, first: u64, exits: &[Exit], index: usize, paths: &LegacyPaths, landing: Option<(&Address, &[u8])>,
    ) -> Result<u64, String> {
        let payer = self.payer()?;
        let exit = exits.get(index).ok_or("no exit of that number")?;
        if exits.len() > vault::MAX_EXITS {
            return Err("more exits than a batch has".into());
        }
        let (_, paths) = paths.get_or_init(|| exit_tree(&self.vault_address, first, exits));
        let claim = claim_data_with_path(first, exit, index, &paths[index]);
        let Some((owner, data)) = landing else {
            // The batch's current record chooses the payee for a settler exit.
            let record = self.record(vault::BATCH_SEED, first);
            let batch = self.rpc.data_prefix(&record, vault::BATCH_LEN)?.ok_or("the batch is not settled, or all it pays is claimed")?;
            let to = vault::paid_to(batch.as_slice().try_into().map_err(|_| "not a batch's record")?, &exit.recipient);
            let (recipient, paid) = (Pubkey::new_from_array(to), Pubkey::new_from_array(bytes_at(&batch, vault::B_PAYER)?));
            let accounts = vec![rw(self.vault()), rw(record), rw(recipient), rw(paid)];
            return self.send(&[self.ix(accounts, [&[vault::CLAIM][..], &claim].concat())], &[payer], CALL_UNITS);
        };
        // The exit is to the account's address, or, given back, to its shell, which has that.
        let (key, shell) = match exit.kind {
            ledger_run::ACCOUNT => (Pubkey::new_from_array(exit.recipient), self.pda(&[crossing::SHELL_SEED, &exit.recipient])),
            _ => {
                let key = self.shell_address(&exit.recipient)?;
                (Pubkey::new_from_array(key), Pubkey::new_from_array(exit.recipient))
            }
        };
        let batch = self.record(vault::BATCH_SEED, first);
        let record = self.rpc.data_prefix(&batch, vault::BATCH_LEN)?.ok_or("the batch is not settled, or all it pays is claimed")?;
        let paid = Pubkey::new_from_array(bytes_at(&record, vault::B_PAYER)?);
        let send = |from: Pubkey, brings: Vec<u8>| {
            // The record that the accounts of its owner cross, which one made below needs.
            let mover = self.pda(&[crossing::MOVER_SEED, &self.vault_address, owner]);
            let accounts = vec![signer(payer), rw(self.vault()), rw(batch), rw(paid), rw(key), rw(shell), ro(SYSTEM), ro(from), ro(mover)];
            let data = [&[crossing::LAND][..], &claim, &brings].concat();
            self.send(&[self.ix(accounts, data)], &[payer], CALL_UNITS)
        };
        if exit.kind != ledger_run::ACCOUNT {
            return send(SYSTEM, vec![]);
        }
        if data.len() <= LANDED_INLINE {
            return send(SYSTEM, [&owner[..], &[0], data].concat());
        }
        self.with_written(data, |held| send(held, [&owner[..], &brought_from(0, data.len())].concat()))
    }

    /// The lamports of the Solana key `k` to its own address, out of the last state of a frozen vault, or of the ledger that `way` leads to: `k` signs the transaction. `escape_data` is `Ledger::escape`'s, or
    /// `Ledger::escape_below`'s, for `wind_out::SELF`.
    pub fn escape_itself(&self, way: &[Address], k: &Keypair, escape_data: &[u8]) -> Result<u64, String> {
        let (payer, key) = (self.payer()?, k.pubkey());
        let who: Vec<&Keypair> = if key == payer.pubkey() { vec![payer] } else { vec![payer, k] };
        let home = AccountMeta::new(key, true);
        if way.is_empty() {
            let marks = self.pda(&[vault::ESCAPE_SEED, &self.vault_address, key.as_ref()]);
            let accounts = vec![signer(payer), rw(self.vault()), rw(marks), home, ro(SYSTEM)];
            return self.send(&[self.ix(accounts, [&[vault::ESCAPE][..], escape_data].concat())], &who, HEAVY_UNITS);
        }
        let records = self.records_below(way, key.as_array());
        self.with_written(escape_data, |held| {
            let accounts = [vec![signer(payer), rw(self.vault()), home.clone(), ro(SYSTEM), ro(held)], records].concat();
            self.send(&[self.ix(accounts, [&[vault::ESCAPE_BELOW][..], &brought_from(0, escape_data.len())].concat())], &who, HEAVY_UNITS)
        })
    }

    /// Where what left `account`, in the ledger that `way` leads to, is counted: the first ledger's is under its address, and each other's, and the account's, under its name.
    fn records_below(&self, way: &[Address], account: &Address) -> Vec<AccountMeta> {
        let lies: Vec<Address> = way.iter().chain([account]).copied().collect();
        let first = rw(self.pda(&[vault::WENT_SEED, &self.vault_address, &lies[0]]));
        [first].into_iter().chain((2..=lies.len()).map(|n| rw(self.pda(&[crossing::PORT_SEED, &self.vault_address, &crossing::name_along(&self.vault_address, &lies[..n])])))).collect()
    }

    /// Land an account out of the last state of a frozen vault. The network has no instances below it, so the account is in the vault's own ledger.
    fn land_escaped(&self, key: &Address, escape_data: &[u8], owner: &Address, data: &[u8]) -> Result<u64, String> {
        let payer = self.payer()?;
        let opening = escape_data.split_first().filter(|e| *e.0 == wind_out::SELF).ok_or("not the opening of a Solana account")?.1;
        // What its program had given up to go elsewhere the bridge has, with where to, whose it was, and its data.
        let (given, owner, data) = if *owner == BRIDGE {
            let (head, data) = data.split_at_checked(crossing::SEALED).ok_or("an account given up, cut short")?;
            ([&[1][..], &head[..32]].concat(), &head[32..], data)
        } else {
            (vec![0], &owner[..], data)
        };
        // The record that the accounts of its owner cross, which one made below needs.
        let mover = self.pda(&[crossing::MOVER_SEED, &self.vault_address, owner]);
        let paid = self.pda(&[vault::ESCAPE_SEED, &self.vault_address, key]);
        let (key, shell) = (Pubkey::new_from_array(*key), self.pda(&[crossing::SHELL_SEED, key]));
        let send = |from: Pubkey, brings: Vec<u8>| {
            let accounts = vec![signer(payer), rw(self.vault()), rw(paid), rw(key), rw(shell), ro(SYSTEM), ro(from), ro(mover)];
            self.send(&[self.ix(accounts, [&[crossing::ESCAPE][..], &brings].concat())], &[payer], HEAVY_UNITS)
        };
        // Zero instances further down, the opening, whether it was given up, whose it is; then the data.
        let head = [&[0][..], opening, &given, owner].concat();
        if head.len() + data.len() <= ESCAPED_INLINE {
            return send(SYSTEM, [&[0][..], &head, &[0], data].concat());
        }
        let head = [&head[..], &brought_from(head.len() + 9, data.len())].concat();
        self.with_written(&[&head[..], data].concat(), |held| send(held, brought_from(0, head.len())))
    }

    /// Send the token account `account` of `owner` into the vault's ledger, where it has its tokens at the same address (`crossing::SEND_TOKEN`). The payer lends it its rent there.
    pub fn send_token(&self, account: &Address, owner: &Keypair) -> Result<u64, String> {
        if self.clean.is_some() { return Err("use enqueue with a mint and source token account".into()); }
        let payer = self.payer()?;
        let key = Pubkey::new_from_array(*account);
        let held = self.account(&key)?.ok_or_else(|| format!("no account at {key}"))?;
        let mint = crossing::TokenAccount::read(&held.data).filter(|_| crossing::is_token(&held.owner)).ok_or("not a token account without extensions")?.mint;
        let record = self.record(vault::DEPOSIT_SEED, u64_at(&self.vault_data()?, vault::V_DEPOSITS)?);
        let accounts = vec![
            rw(key), AccountMeta::new_readonly(owner.pubkey(), true), signer(payer), rw(self.pda(&[crossing::SHELL_SEED, account])), rw(self.vault()), rw(record),
            ro(SYSTEM), ro(Pubkey::new_from_array(mint)), rw(self.reserve(&mint)), ro(Pubkey::new_from_array(held.owner)),
        ];
        let mut by = vec![payer];
        by.extend((owner.pubkey() != payer.pubkey()).then_some(owner));
        self.send(&[self.ix(accounts, vec![crossing::SEND_TOKEN])], &by, CALL_UNITS)
    }

    fn fetch_token(&self, account: &Address) -> Result<u64, String> {
        let shell = self.pda(&[crossing::SHELL_SEED, account]);
        let s = self.rpc.data_prefix(&shell, crossing::S_DATA + crossing::TOKEN_LEN)?.filter(|s| s.len() == crossing::S_DATA + crossing::TOKEN_LEN).ok_or("no token account that is home")?;
        let at = |i: usize| bytes_at::<32>(&s, i).map(Pubkey::new_from_array);
        let mint = crossing::TokenAccount::read(&s[crossing::S_DATA..]).expect("its length").mint;
        let accounts = vec![rw(Pubkey::new_from_array(*account)), rw(shell), rw(at(crossing::S_PAYER)?), rw(self.vault()), rw(self.reserve(&mint)), ro(at(crossing::S_OWNER)?)];
        self.send(&[self.ix(accounts, vec![crossing::FETCH_TOKEN])], &[self.payer()?], CALL_UNITS)
    }

    /// Where the vault keeps the tokens of the accounts of `mint` that are away.
    fn reserve(&self, mint: &Address) -> Pubkey {
        self.pda(&[crossing::RESERVE_SEED, &self.vault_address, mint])
    }

    /// Call `f` with an account that has `data` after a header, for a call that has no room for it ([`brought_from`]). The payer has its rent back.
    fn with_written(&self, data: &[u8], f: impl FnOnce(Pubkey) -> Result<u64, String>) -> Result<u64, String> {
        let digest = HostKeccak256.keccak256(data);
        let held = self.pda(&[wire::VK_SEED, self.payer()?.pubkey().as_ref(), &digest]);
        let mut units = 0;
        if self.rpc.data_prefix(&held, wire::VK_HEADER_BYTES)?.is_none_or(|h| h.is_empty()) {
            units += self.begin_bytes(held, &digest, data.len())?;
        }
        units += self.write_bytes(self.program(), held, data)?;
        let done = f(held);
        let closed = self.close_bytes(held).unwrap_or(0);
        Ok(done? + units + closed)
    }

    /// Make the payer's account for `len` bytes with this digest, at `account`.
    fn begin_bytes(&self, account: Pubkey, digest: &[u8; 32], len: usize) -> Result<u64, String> {
        let payer = self.payer()?;
        let data = [&[wire::OP_INIT_VK][..], digest, &(len as u32).to_le_bytes()].concat();
        self.send(&[self.ix(vec![signer(payer), rw(account), ro(SYSTEM)], data)], &[payer], CALL_UNITS)
    }

    /// Write `bytes` into it, an account of `program`: what it does not have of them. The program takes the pieces in any order, so they go out together, some hundreds at a time.
    ///
    /// Of a piece whose transaction failed the account says whether it is there: one that nobody answered may have landed. So this goes on from what the account has, and fails when that stays as it was.
    fn write_bytes(&self, program: Pubkey, account: Pubkey, bytes: &[u8]) -> Result<u64, String> {
        let payer = self.payer()?;
        let whole = wire::VK_HEADER_BYTES + bytes.len();
        let write = |at: usize, piece: &[u8]| Instruction { program_id: program, accounts: vec![signer(payer), rw(account)], data: [&[wire::OP_WRITE_VK][..], &(at as u32).to_le_bytes(), piece].concat() };
        let (mut units, mut slot, mut stood, mut least, mut why) = (0, 0, 0, usize::MAX, String::from("nothing of it is written"));
        loop {
            let has = self.rpc.latest_head(&account, whole, slot)?.map(|a| a.data).filter(|d| d.len() >= wire::VK_HEADER_BYTES).ok_or_else(|| format!("no account at {account} to write into: {why}"))?;
            // How much is still to be done, and what does some of it. A step by which it grows has a number, so that no two transactions are one.
            let (left, calls): (usize, Vec<(Vec<Instruction>, u32)>) = if has.len() < whole {
                let steps: Vec<Instruction> = (has.len() / wire::MAX_RESIZE_STEP..whole.div_ceil(wire::MAX_RESIZE_STEP)).map(|i| write(i, &[])).collect();
                (bytes.len() + steps.len(), steps.chunks(STEPS_AT_ONCE).map(|s| (s.to_vec(), CALL_UNITS)).collect())
            } else {
                let (end, body) = (u32::from_le_bytes(bytes_at(&has, wire::VK_WRITTEN)?) as usize, &has[wire::VK_HEADER_BYTES..]);
                let last = bytes.len().div_ceil(CHUNK) - 1;
                let missing: Vec<(usize, &[u8])> = bytes.chunks(CHUNK).enumerate().map(|(i, p)| (i * CHUNK, p)).filter(|(at, p)| body[*at..][..p.len()] != **p || at / CHUNK == last && end < bytes.len()).collect();
                if missing.is_empty() {
                    return Ok(units);
                }
                (missing.len(), missing.iter().take(PIECES_AT_ONCE).map(|(at, p)| (vec![write(*at, p)], PIECE_UNITS)).collect())
            };
            stood = if left < least { 0 } else { stood + 1 };
            if stood > STANDS {
                return Err(why);
            }
            least = left.min(least);
            let hash = self.rpc.latest_blockhash()?;
            let txs = calls.iter().map(|(all, units)| tipped_tx(all, &[payer], *units, 0, hash)).collect::<Result<Vec<_>, _>>()?;
            match self.rpc.submit_all(&txs, Until::Confirmed) {
                Ok(l) => (units, slot) = (units + l.units, slot.max(l.slot)),
                Err(Unlanded::Refused(e) | Unlanded::Unanswered(e) | Unlanded::Expired(e)) => {
                    why = e;
                    std::thread::sleep(LOOK_EVERY);
                }
            }
        }
    }

    fn close_bytes(&self, account: Pubkey) -> Result<u64, String> {
        let payer = self.payer()?;
        self.send(&[self.ix(vec![signer(payer), rw(account)], vec![wire::OP_CLOSE_VK])], &[payer], CALL_UNITS)
    }

    fn run_address(&self, salt: u64) -> Result<Pubkey, String> {
        Ok(self.pda(&[RUN_SEED, &self.vault_address, self.payer()?.pubkey().as_ref(), &salt.to_le_bytes()]))
    }

    fn add_items(&self, run: Pubkey, items: &[u8]) -> Result<u64, String> {
        let payer = self.payer()?;
        let data = [&[vault::RUN_ITEMS][..], items].concat();
        self.send(&[self.ix(vec![signer(payer), rw(run)], data)], &[payer], HEAVY_UNITS)
    }

    fn slash(&self, staker: &Address, evidence: &Evidence) -> Result<u64, String> {
        if self.clean.is_some() { return self.slash_equivocation(staker, evidence); }
        let s = self.staker(staker)?.ok_or("no stake to take")?;
        let signed: Vec<_> = evidence.signed().into_iter().map(|(m, sig)| (*staker, sig, m)).collect();
        let mut accounts = vec![rw(self.vault()), rw(self.staker_address(staker)), rw(self.staker_address(&s.to)), rw(self.bond_account), rw(self.mint), rw(self.finder_tokens), ro(TOKEN), ro(SYSVAR_INSTRUCTIONS)];
        accounts.extend(self.pages_there(s.place)?);
        let mut data = vec![vault::STAKER_SLASH, 0];
        if let Evidence::DoubleSeal([(seal, _), _]) = evidence {
            // Found liable for the table that the log's entry was sealed by: then those who stood behind it there share its conviction.
            let table = self.sealed_in(seal.log_seq)?.filter(|e| had(&s, *e).is_some_and(|w| w > 0) && !s.liable_for(*e));
            data.extend(table.iter().flat_map(|e| e.to_le_bytes()));
            let mut units = 0;
            if table.is_some() || !s.convicted {
                units += self.send(&[ed25519_ix(&signed)?, self.ix(accounts, data)], &[self.payer()?], CALL_UNITS)?;
            }
            return Ok(units + self.share_all(staker)?);
        }
        let Evidence::TwoStatements(said, before) = evidence else {
            return self.send(&[ed25519_ix(&signed)?, self.ix(accounts, data)], &[self.payer()?], CALL_UNITS);
        };
        // By which table: of those that measure what follows `before`, one in which it had weight and by which it is not convicted yet.
        let v = self.vault_data()?;
        let before = before.filter(|b| said.iter().all(|f| b.followed_by(&HostKeccak256, &f.0)));
        let table = before.and_then(|b| {
            let mut all = finality::certified_with(&b)..=finality::table_epoch(&v);
            all.find(|e| finality::measured_by(&v, &b, *e) && had(&s, *e).is_some_and(|w| w > 0) && !s.liable_for(*e)).map(|e| (b, e))
        });
        if let Some((b, epoch)) = &table {
            data.extend([&b.to_bytes()[..], &epoch.to_le_bytes()].concat());
        }
        let mut units = 0;
        if table.is_some() || !s.convicted {
            units += self.send(&[ed25519_ix(&signed)?, self.ix(accounts, data)], &[self.payer()?], CALL_UNITS)?;
        }
        Ok(units + self.share_all(staker)?)
    }

    /// The epoch in which entry `log_seq` of the log was sealed, by whose table its seals counted: that of the slot in which L1 wrote it down, and the present one where L1 has none of that number yet or
    /// its record is closed. None before the first.
    fn sealed_in(&self, log_seq: u64) -> Result<Option<u64>, String> {
        let read = self.rpc.accounts(&[self.vault(), SYSVAR_CLOCK, self.record(vault::ULOG_SEED, log_seq)])?;
        let [v, clock, record] = &read[..] else { return Err("not an account for each address".into()) };
        let v = &v.as_ref().ok_or("no vault on this L1")?.data;
        let slot = match record.as_ref().filter(|r| r.owner == self.program_id) {
            Some(r) => u64_at(&r.data, vault::D_SLOT)?,
            None => u64_at(&clock.as_ref().ok_or("no clock on this L1")?.data, 0)?,
        };
        Ok(samasika::slot_at(u64_at(v, vault::V_GENESIS)?, u64_at(v, vault::V_SLOT_LEN)?, slot).map(samasika::epoch_of))
    }

    /// The seals of entry `log_seq` of the log that anybody has shown L1, each with who signed it. The ones of transactions that failed are among them: of two that were sent for one number the second always fails.
    pub fn seals_shown(&self, log_seq: u64) -> Result<Vec<(finality::AnchorSeal, Vec<(Address, [u8; 64])>)>, String> {
        let mut all: Vec<(finality::AnchorSeal, Vec<(Address, [u8; 64])>)> = vec![];
        for (key, signature, message) in self.rpc.naming(&self.record(vault::ULOG_SEED, log_seq), MOST_SHOWN)?.iter().flat_map(ed25519_said) {
            let Some(seal) = finality::AnchorSeal::from_bytes(&message).filter(|s| s.vault == self.vault_address && s.log_seq == log_seq) else { continue };
            match all.iter_mut().find(|a| a.0 == seal) {
                Some((_, by)) => by.push((key, signature)),
                None => all.push((seal, vec![(key, signature)])),
            }
        }
        Ok(all)
    }

    /// Take from every stake what it shares of the conviction of `guilty`.
    fn share_all(&self, guilty: &Address) -> Result<u64, String> {
        let (by, mut units, mut left) = (self.staker(guilty)?.ok_or("no such staker")?, 0, vec![]);
        for (at, a) in self.rpc.owned(&self.program(), samasika::STAKER_LEN)? {
            let Some(s) = Staker::from_bytes(&a.data).filter(|s| s.owes(&by) > 0 && self.staker_address(&s.key) == at) else { continue };
            match self.share_conviction(&s.key, guilty) {
                Ok(n) => units += n,
                Err(e) => left.push(e),
            }
        }
        if left.is_empty() { Ok(units) } else { Err(format!("{} stakes have not shared a conviction yet: {}", left.len(), left[0])) }
    }

    /// Submit a single-tx zero-lamport `SEAL (84)` (`1..=2496` bytes silent GGM envelope or Hint-MLWE flow commitment)
    /// directly into the vault's `SSQULOG1` input log (`V_LOG_SEQ` / `V_INPUTS_CHAIN`), keeping `SSQDEPST` strictly for
    /// crossing entries (`100%` censorship-free L1 path).
    pub fn seal_envelope(
        &self,
        amount: u64,
        commitment: &[u8; 32],
        envelope_wire: &[u8],
        refund_to: Option<Address>,
    ) -> Result<u64, String> {
        if amount != 0 {
            return Err("SEAL (84) appends to the zero-lamport SSQULOG1 input log (amount must be 0)".into());
        }
        if self.clean.is_some() {
            return self.enqueue(clean::Kind::EpochEnvelope, *commitment, amount, refund_to, envelope_wire, None);
        }
        if envelope_wire.is_empty() || envelope_wire.len() > 2496 {
            return Err(format!("SEAL (84) envelope must be 1..=2496 bytes (got {})", envelope_wire.len()));
        }
        let payer = self.payer()?;
        let back = refund_to.unwrap_or_else(|| payer.pubkey().to_bytes());
        let data = [&[vault::SEAL][..], &amount.to_le_bytes(), &back, commitment, envelope_wire].concat();
        let mut index = u64_at(&self.vault_data()?, vault::V_LOG_SEQ)?;
        loop {
            let accounts = vec![
                signer(payer),
                rw(self.vault()),
                rw(self.record(vault::ULOG_SEED, index)),
                ro(SYSTEM),
                signer(payer),
            ];
            match self.send(&[self.ix(accounts, data.clone())], &[payer], CALL_UNITS) {
                Ok(units) => return Ok(units),
                Err(e) => {
                    let now = u64_at(&self.vault_data()?, vault::V_LOG_SEQ)?;
                    if now == index {
                        return Err(e);
                    }
                    index = now;
                }
            }
        }
    }

    /// Execute a settled `kCall` exit through stateless `trampoline.so` (`TRAMPOLINE_OP = 81`, PDA `[SSQTRAMP, vault]`),
    /// eliminating any self-CPI inside `vault_node.so`.
    ///
    /// Account layout matching `SolanaLift/Vault/Trampoline.lean`:
    /// `[0: vault (rw), 1: batch record (rw), 2: recipient (rw), 3: paid (rw), 4: [SSQTRAMP, vault] PDA (ro), 5: vault_node.so pid (ro), 6: external target pid (ro), 7..: call accounts]`.
    pub fn invoke_call_exit(
        &self,
        first: u64,
        exits: &[Exit],
        index: usize,
        from_account: &Address,
        call_bytes: &[u8],
        target_program: Address,
        extra_accounts: Vec<AccountMeta>,
    ) -> Result<u64, String> {
        let payer = self.payer()?;
        if self.clean.is_some() {
            return self.invoke_exit(first, &clean::leaves(exits)?, index, from_account, call_bytes, target_program, extra_accounts);
        }
        let tramp_id = self
            .trampoline_program_id
            .map(Pubkey::new_from_array)
            .ok_or("network manifest has no trampoline_program_id_hex configured for external call-exits")?;
        let exit = exits.get(index).ok_or("no exit of that number")?;
        if exits.len() > vault::MAX_EXITS {
            return Err("more exits than a batch has".into());
        }
        let record = self.record(vault::BATCH_SEED, first);
        let batch = self.rpc.data_prefix(&record, vault::BATCH_LEN)?.ok_or("the batch is not settled, or all it pays is claimed")?;
        let to = vault::paid_to(batch.as_slice().try_into().map_err(|_| "not a batch's record")?, &exit.recipient);
        let (recipient, paid) = (Pubkey::new_from_array(to), Pubkey::new_from_array(bytes_at(&batch, vault::B_PAYER)?));
        let tramp_pda = Pubkey::find_program_address(&[vault::TRAMPOLINE_SEED, &self.vault_address], &tramp_id).0;
        let mut accounts = vec![
            rw(self.vault()),
            rw(record),
            rw(recipient),
            rw(paid),
            ro(tramp_pda),
            ro(self.program()),
            ro(Pubkey::new_from_array(target_program)),
        ];
        accounts.extend(clean::call_accounts(call_bytes, target_program, extra_accounts)?);
        let data = [
            &[vault::TRAMPOLINE_OP][..],
            &claim_data(&self.vault_address, first, exits, index),
            from_account,
            call_bytes,
        ]
        .concat();
        self.send(&[Instruction { program_id: tramp_id, accounts, data }], &[payer], HEAVY_UNITS)
    }
}

/// The first `quorum` good signatures of `cert` on `message`, by different members, as the precompile takes them. The program refuses a
/// transaction with a bad one, and every one more is bytes.
fn signatures_of(cert: &Certificate, message: &[u8], quorum: usize) -> Result<Instruction, String> {
    let mut signed = BTreeMap::new();
    for (i, s) in &cert.signatures {
        if let Some(k) = cert.members.get(*i as usize)
            && signed.len() < quorum
            && signed_by(k, message, s)
        {
            signed.insert(*k, *s);
        }
    }
    if signed.len() < quorum {
        return Err(format!("{} good signatures of a quorum of {quorum}", signed.len()));
    }
    ed25519_ix(&signed.into_iter().map(|(k, s)| (k, s, message.to_vec())).collect::<Vec<_>>())
}

impl<R: L1Rpc> L1Adapter for VaultClient<R> {
    fn observe_vault(&self) -> Result<L1VaultSnapshot, String> {
        if self.clean.is_some() { return self.observe_clean(); }
        let keys = [self.vault(), SYSVAR_CLOCK, self.mint, self.bond_account, self.finder_tokens, self.staker_address(&self.staker)];
        let mut looks = 1;
        let (vault_lamports, v, pending_deposits, mut read) = loop {
            let mut read = self.rpc.accounts(&keys)?.into_iter();
            let vault_account = read.next().flatten();
            let lamports = vault_account.as_ref().map_or(0, |a| a.lamports);
            let v = self.of_vault(vault_account)?;
            if let Some(waiting) = self.waiting(&v)? {
                break (lamports, v, waiting, read);
            }
            if looks == LOOKS {
                return Err(format!("the vault's queue moved each of the {LOOKS} times that its entries were read"));
            }
            looks += 1;
            std::thread::sleep(LOOK_AGAIN);
        };
        let mut next = || read.next().flatten();
        let (clock, mint, bond, finder, staker) = (next(), next(), next(), next(), next());
        let slot = u64_at(&clock.ok_or("no clock on this L1")?.data, 0)?;
        let word = |at| u64_at(&v, at);
        let seq = word(vault::V_SEQ)?;
        let staker = staker.and_then(|a| Staker::from_bytes(&a.data).filter(|_| a.owner == self.program_id)).unwrap_or_default();
        let now = samasika::slot_at(word(vault::V_GENESIS)?, word(vault::V_SLOT_LEN)?, slot).map(samasika::epoch_of).filter(|_| self.stakers.is_some());
        let begun = now.map_or(0..0, |e| (e + 1).saturating_sub(samasika::SNAPSHOTS)..e + 1);
        let (stakers, voters, stood) = self.stakers(&ledger_run::bytes(&samasika::table(&v).root), &begun)?;
        let certified = vault::of_stakers(&v).then(|| CertifiedWire { statement_hex: hex::encode(finality::last(&v, self.vault_address).to_bytes()), table_epoch: finality::table_epoch(&v) });
        let tables = begun.filter_map(|epoch| samasika::table_at(&v, epoch).map(|t| EpochTable { epoch, root: t.root, total: t.total, left: samasika::left_at(&v, epoch).unwrap_or(t.total) })).collect();
        let (staked, held) = (samasika::table(&v), u64_at(&bond.ok_or("no bond account on this L1")?.data, 64)?);
        if held < staked.total {
            return Err(format!("the bond account holds {held} $DREGG and the vault counts {} staked", staked.total));
        }
        let frozen = v[vault::V_FROZEN] == 1;
        let (inbox, total) = (word(vault::V_INBOX)?, word(vault::V_DEPOSITS)?);
        Ok(L1VaultSnapshot {
            slot,
            vault_lamports,
            rent_exempt_minimum: self.rpc.rent_exempt_minimum(vault::VAULT_SPACE)?,
            roster: BridgeHandoffWire::from_handoff(&Handoff::from_body(self.vault_address, &bytes_at(&v, vault::V_COMMITTEE)?)),
            state: v[vault::V_STATE..vault::V_LAST_BATCH].to_vec(),
            trail: bytes_at(&v, vault::V_LAST_BATCH)?,
            seq,
            settled: (seq.saturating_sub(vault::HISTORY as u64)..seq).filter_map(|s| vault::settled_digest(&v, s)).collect(),
            deposits_total_count: total,
            inbox,
            inbox_chain: bytes_at(&v, vault::V_INBOX_CHAIN)?,
            lease_slots: word(vault::V_LEASE_SLOTS)?,
            // A vault with a committee keeps no log, and has that committee there: how many are in it is the last of it.
            log_seq: if v[vault::V_STATE - 12..vault::V_STATE] == [0; 12] { word(vault::V_LOG_SEQ)? } else { 0 },
            genesis: word(vault::V_GENESIS)?,
            slot_len: word(vault::V_SLOT_LEN)?,
            tip_hex: hex::encode(samasika::tip(&v).to_bytes()),
            density: samasika::density(&v),
            min_bond: word(vault::V_MIN_BOND)?,
            staked: staked.total,
            stakers,
            tables,
            stood,
            voters,
            certified,
            staker: self.staker,
            table_root: ledger_run::bytes(&staked.root),
            bonded: staker.bonded,
            unbonding: staker.unbonding,
            release_slot: staker.release,
            convicted: staker.convicted,
            wind_slots: word(vault::V_WIND_SLOTS)?,
            window: word(vault::V_WINDOW)?,
            allow_forced_public_tx: false,
            last_settled_slot: word(vault::V_SETTLED)?,
            last_inbox_progress_slot: word(vault::V_SETTLED)?,
            last_ref: 0,
            force_slots: 0,
            final_slot: 0,
            final_total: 0,
            vault_epoch: 0,
            frozen,
            reclaimed: word(vault::V_RECLAIMED)?,
            escaped: word(vault::V_ESCAPED)?,
            execution: bytes_at(&v, vault::V_EXECUTION)?,
            dregg_supply: u64_at(&mint.ok_or("no $DREGG mint on this L1")?.data, 36)?,
            finder_dregg: finder.map_or(Ok(0), |a| u64_at(&a.data, 64))?,
            pending_deposits,
        })
    }

    fn deposit(&self, amount: u64, to: &Digest, refund_to: Option<Address>) -> Result<u64, String> {
        let payer = self.payer()?;
        if self.clean.is_some() {
            if to[32..] != [0; 18] { return Err("recipient does not fit an L2 account key".into()); }
            return self.enqueue(clean::Kind::Deposit, bytes_at(to, 0)?, amount, refund_to, &[], None);
        }
        let back = refund_to.unwrap_or_else(|| payer.pubkey().to_bytes());
        let data = [&[vault::DEPOSIT][..], &amount.to_le_bytes(), to, &back[..]].concat();
        let mut index = u64_at(&self.vault_data()?, vault::V_DEPOSITS)?;
        loop {
            let accounts = vec![signer(payer), rw(self.vault()), rw(self.record(vault::DEPOSIT_SEED, index)), ro(SYSTEM)];
            match self.try_send(&[self.ix(accounts, data.clone())], &[payer], CALL_UNITS) {
                Ok(units) => return Ok(units),
                // It may have landed, and then the count has moved by this very deposit: at the next number it would be paid twice.
                Err(Unlanded::Unanswered(e)) => {
                    let there = self.rpc.data_prefix(&self.record(vault::DEPOSIT_SEED, index), vault::DEPOSIT_LEN)?;
                    let mine = |r: &[u8]| Ok::<_, String>(u64_at(r, vault::D_AMOUNT)? == amount && bytes_at::<50>(r, vault::D_TO)? == *to && bytes_at::<32>(r, vault::D_BACK)? == back && bytes_at::<32>(r, vault::D_PAYER)? == payer.pubkey().to_bytes());
                    return match there.map(|r| mine(&r)).transpose()? {
                        Some(true) => Ok(0),
                        _ => Err(format!("{e}: the deposit may land yet. Look at the vault's queue before it is made again")),
                    };
                }
                Err(e) => {
                    let e = String::from(e);
                    // Another deposit took the number. It is tried at the next one, and an error at an unchanged number is the deposit's. The count can be seen a little later than the refusal of a number that is taken.
                    let mut now = u64_at(&self.vault_data()?, vault::V_DEPOSITS)?;
                    for _ in 0..20 {
                        if now != index || !e.contains("InvalidSeeds") {
                            break;
                        }
                        std::thread::sleep(Duration::from_millis(250));
                        now = u64_at(&self.vault_data()?, vault::V_DEPOSITS)?;
                    }
                    if now == index {
                        return Err(e);
                    }
                    index = now;
                }
            }
        }
    }

    fn execute_action(&self, action: &L1Action) -> Result<u64, String> {
        if self.clean.is_some() {
            match action {
                L1Action::ClaimExit { first, exits, index } => return self.claim_exit(*first, &clean::leaves(exits)?, *index, None),
                L1Action::ReclaimDeposit { index, recipient } => {
                    if self.inbox_record(*index)?.refund != *recipient { return Err("wrong refund address".into()); }
                    return self.reclaim(*index, None);
                }
                L1Action::SettlePending => return self.settle_pending(),
                L1Action::Tidy => return self.tidy_inbox(),
                L1Action::WindOut => return self.wind_out(),
                L1Action::Slash { .. } | L1Action::SettleTrustlessProof { .. }
                    | L1Action::SettleExternal { .. } | L1Action::SettleReceipt { .. } | L1Action::EscapeFrozen { .. } => {}
                L1Action::SettleLastProof { .. } => {}
                _ => return Err("this action requires the legacy vault".into()),
            }
        }
        match action {
            #[cfg(feature = "node-tests")]
            L1Action::SimulatedCheck { .. } => Err("a simulated check cannot be submitted to L1".into()),
            L1Action::SettlePending => Ok(0),
            L1Action::SettleExternal { frame, proof, state_size, pair } => self.verify_and_settle_at(frame, proof, *state_size, None, *pair),
            L1Action::SettleReceipt { frame, receipt } => self.settle_receipt(*receipt, frame),
            L1Action::EscapeFrozen { receipt, destination } => self.escape_frozen(*receipt, *destination),
            L1Action::AnchorMicroBatch { seal, signers } => {
                if signers.is_empty() || signers.len() > vault::MAX_L1_ANCHOR_SEATS {
                    return Err(format!("ANCHOR requires 1..={} Ed25519 seats (got {})", vault::MAX_L1_ANCHOR_SEATS, signers.len()));
                }
                let record = self.record(vault::ULOG_SEED, seal.log_seq);
                let payer = self.payer()?;
                let mut accounts = vec![signer(payer), rw(self.vault()), rw(record), ro(SYSTEM), ro(SYSVAR_INSTRUCTIONS)];
                // Sort voter keys strictly ascending so `SSQSTAKE` PDAs appear in ascending key order as required by `vault_node.so`.
                let mut ordered = signers.clone();
                ordered.sort_by_key(|(_, pk, _)| *pk);
                let msg = seal.to_bytes().to_vec();
                accounts.extend(ordered.iter().map(|(_, pk, _)| ro(self.staker_address(pk))));
                let ixs = vec![
                    ed25519_ix(&ordered.iter().map(|(_, pk, sig)| (*pk, *sig, msg.clone())).collect::<Vec<_>>())?,
                    // Exact 66-byte instruction data: `[41, sig_ix_idx, inputs_root[32], zoda_da_root[32]]`.
                    self.ix(accounts, [&[vault::ANCHOR, 0][..], &seal.inputs_root, &seal.zoda_da_root].concat()),
                ];
                self.send(&ixs, &[payer], CALL_UNITS)
            }
            L1Action::Certify { statement, signatures } => {
                let (signed, mut accounts) = (statement.to_bytes().to_vec(), vec![rw(self.vault()), ro(SYSVAR_INSTRUCTIONS)]);
                accounts.extend(signatures.iter().map(|s| ro(self.staker_address(&s.0))));
                let by = ed25519_ix(&signatures.iter().map(|(k, s)| (*k, *s, signed.clone())).collect::<Vec<_>>())?;
                self.send(&[by, self.ix(accounts, [&[vault::CERTIFY, 0][..], &signed].concat())], &[self.payer()?], CALL_UNITS)
            }
            L1Action::Remeasure => self.send(&[self.ix(vec![rw(self.vault())], vec![vault::CERTIFY])], &[self.payer()?], CALL_UNITS),
            L1Action::PrepareTrustlessProof { prefix, between, header, cert, vk_words, book_words, proof_words, shown } => {
                let check = Check { between, vk_words, book_words, proof_words, flows: [&[], &[]], shown: shown.as_ref() };
                self.prepare(header, cert, check, prefix)
            }
            L1Action::SettleTrustlessProof { header, cert, between, vk_words, book_words, proof_words, deposits, exits, shown, keep } => {
                self.settle(header, cert, Work::Check(Check { between, vk_words, book_words, proof_words, flows: [deposits, exits], shown: shown.as_ref() }), *keep)
            }
            L1Action::SettleLastProof { header, cert, proof, deposits, exits } => {
                self.settle(header, cert, Work::Last(settling::LastCheck { proof, flows: [deposits, exits] }), false)
            }
            L1Action::Tidy => self.tidy(),
            L1Action::ClaimExit { first, exits, index } => self.legacy_exit(*first, exits, *index, &LegacyPaths::new(), None),
            L1Action::LandAccount { first, exits, index, owner, data } => {
                self.legacy_exit(*first, exits, *index, &LegacyPaths::new(), Some((owner, data)))
            }
            L1Action::LandEscaped { account, escape_data, owner, data } => self.land_escaped(account, escape_data, owner, data),
            L1Action::FetchToken { account } => self.fetch_token(account),
            L1Action::Slash { staker, evidence } => self.slash(staker, evidence),
            L1Action::WindOut => self.send(&[self.ix(vec![rw(self.vault())], vec![vault::WIND_OUT])], &[self.payer()?], CALL_UNITS),
            L1Action::ReclaimDeposit { index, recipient } => {
                let record = self.record(vault::DEPOSIT_SEED, *index);
                let held = self.rpc.data_prefix(&record, vault::DEPOSIT_LEN)?.ok_or("the deposit has no record")?;
                let (paid, to) = (Pubkey::new_from_array(bytes_at(&held, vault::D_PAYER)?), Pubkey::new_from_array(*recipient));
                let (op, accounts) = if u64_at(&held, vault::D_KIND)? == ledger_run::ACCOUNT {
                    // Whom the record names is the account's shell.
                    let shell = Pubkey::new_from_array(bytes_at(&held, vault::D_BACK)?);
                    (crossing::RECLAIM, vec![rw(self.vault()), rw(record), rw(paid), rw(to), rw(shell)])
                } else {
                    (vault::RECLAIM, vec![rw(self.vault()), rw(record), rw(to), rw(paid)])
                };
                self.send(&[self.ix(accounts, vec![op])], &[self.payer()?], CALL_UNITS)
            }
            L1Action::EscapeAccount { key, recipient, escape_data, ed25519_consent, onetime_consent_run }
            | L1Action::EscapeUnmade { key, recipient, escape_data, ed25519_consent, onetime_consent_run } => {
                let payer = self.payer()?;
                // What left an account of a key is written. What waits for a key is there as a Solana account is, whose leaving is marked, and may leave in parts as a key's does.
                let marks = self.pda(&[vault::ESCAPE_SEED, &self.vault_address, key]);
                let went = self.pda(&[vault::WENT_SEED, &self.vault_address, key]);
                let (op, records) = match action {
                    L1Action::EscapeUnmade { .. } => (vault::ESCAPE_UNMADE, vec![marks, went]),
                    _ if escape_data.first() == Some(&wind_out::SELF) => return Err("a Solana address signs for what is its own".into()),
                    _ => (vault::ESCAPE, vec![went]),
                };
                let mut accounts = vec![signer(payer), rw(self.vault())];
                accounts.extend(records.into_iter().map(rw));
                accounts.extend([rw(Pubkey::new_from_array(*recipient)), ro(SYSTEM)]);
                accounts.extend(onetime_consent_run.map(|r| ro(Pubkey::new_from_array(r))));
                let mut data = [&[op][..], escape_data].concat();
                let mut all = Vec::new();
                if let Some((signed, desc)) = ed25519_consent {
                    accounts.push(ro(SYSVAR_INSTRUCTIONS));
                    data.push(0);
                    data.extend(desc);
                    all.push(ed25519_ix(std::slice::from_ref(signed))?);
                }
                all.push(self.ix(accounts, data));
                self.send(&all, &[payer], HEAVY_UNITS)
            }
            L1Action::EscapeAccountBelow { way, account, recipient, escape_data, ed25519_consent, onetime_consent_run } => {
                let payer = self.payer()?;
                if way.is_empty() {
                    return Err("an account of the vault's own ledger leaves by another call".into());
                }
                let records = self.records_below(way, account);
                let mut data = escape_data.clone();
                let mut shown = Vec::new();
                shown.extend(onetime_consent_run.map(|r| ro(Pubkey::new_from_array(r))));
                let mut first = Vec::new();
                if let Some((signed, desc)) = ed25519_consent {
                    shown.push(ro(SYSVAR_INSTRUCTIONS));
                    data.push(0);
                    data.extend(desc);
                    first.push(ed25519_ix(std::slice::from_ref(signed))?);
                }
                // The openings have no room in a transaction beside a signature.
                self.with_written(&data, |held| {
                    let mut accounts = vec![signer(payer), rw(self.vault()), rw(Pubkey::new_from_array(*recipient)), ro(SYSTEM), ro(held)];
                    accounts.extend(records);
                    accounts.extend(shown);
                    let ix = self.ix(accounts, [&[vault::ESCAPE_BELOW][..], &brought_from(0, data.len())].concat());
                    self.send(&first.into_iter().chain([ix]).collect::<Vec<_>>(), &[payer], HEAVY_UNITS)
                })
            }
            L1Action::HandoffCommittee { next, cert } => {
                let quorum = Handoff::from_body(self.vault_address, &bytes_at(&self.vault_data()?, vault::V_COMMITTEE)?).quorum as usize;
                let signatures = signatures_of(cert, &next.to_bytes(), quorum)?;
                let data = [&[vault::HANDOFF][..], &next.body(), &[0], cert.members.as_flattened()].concat();
                let ix = self.ix(vec![rw(self.vault()), ro(SYSVAR_INSTRUCTIONS)], data);
                self.send(&[signatures, ix], &[self.payer()?], CALL_UNITS)
            }
        }
    }

    fn record_onetime_escape_consent(&self, salt: u64, account_key: &Root, keys: &Keys, recipient: Address, way: &[Address]) -> Result<Address, String> {
        let (payer, run) = (self.payer()?, self.run_address(salt)?);
        // The holder of an account below signs for the ledger it is in.
        let name = crossing::name_along(&self.vault_address, way);
        let message = wind_out::consent(&name, account_key, &recipient);
        let signature = keys.sign_last(&message);
        let data = [
            &[vault::ESCAPE_CONSENT][..], &salt.to_le_bytes(), &le(account_key), &le(&keys.vk()), &recipient, &signature.salt.to_le_bytes(), &keys.generation().to_le_bytes(),
            way.as_flattened(),
        ].concat();
        self.send(&[self.ix(vec![signer(payer), ro(self.vault()), rw(run), ro(SYSTEM)], data)], &[payer], CALL_UNITS)?;
        for some in signature.shown.chunks(CONSENT_SHOWN) {
            self.add_items(run, &[&[ledger_run::SHOWN, some.len() as u8][..], &le(some.as_flattened())].concat())?;
        }
        self.add_items(run, &[&[ledger_run::KEY_PATH][..], &le(signature.path.as_flattened())].concat())?;
        Ok(run.to_bytes())
    }

    fn balance(&self, pubkey: &Address) -> Result<u64, String> {
        Ok(self.rpc.heads(&[Pubkey::new_from_array(*pubkey)], 0)?.pop().flatten().map_or(0, |a| a.lamports))
    }
}

// --- Settling a batch ---

#[path = "l1_clean.rs"]
pub mod clean;
#[path = "l1_external.rs"]
mod external;
pub use external::custody_span::CustodySpanProver;
#[path = "l1_settle.rs"]
mod settling;
pub use settling::{most_at_once, word_fits};
pub(crate) use settling::Ahead;
use settling::{Check, Work};

#[path = "l1_slab.rs"]
mod slab;
pub(crate) use slab::Rent;
#[path = "l1_notes.rs"]
mod notes;
pub use notes::NoteOut;
#[path = "l1_way_out.rs"]
pub mod way_out;

#[path = "l1_last_proof.rs"]
pub mod last_proof;
use last_proof::LastProof;

// --- A cluster over HTTP ---

/// How long a transaction may take to be confirmed: past that its blockhash is too old for it to land.
const CONFIRM_WITHIN: Duration = Duration::from_secs(120);
/// How often one that no block has yet is sent again: a leader that had no room for it dropped it, and told nobody. The next leader's turn comes after four slots.
const RESEND_EVERY: Duration = Duration::from_secs(1);
/// The same for one that others wait for, once a block has some that went out with it: two slots. Those that a leader has room for it takes at once, so by then this one was dropped.
const RESEND_AHEAD: Duration = Duration::from_millis(500);
/// How often a transaction is looked for, at most.
const LOOK_EVERY: Duration = Duration::from_millis(100);
/// Requests under way at once.
const AT_ONCE: usize = 32;
/// Signatures that one call asks after.
const STATUSES: usize = 256;
/// The longest that a call waits before it is made again.
const LONGEST_WAIT: Duration = Duration::from_secs(5);
/// How long a node may be behind the one that said a transaction landed.
const BEHIND: Duration = Duration::from_secs(5);
/// How often a vault is read again whose queue moved while its entries were read, and how long after.
const LOOKS: usize = 10;
const LOOK_AGAIN: Duration = Duration::from_millis(100);
/// When to begin to ask whether its blockhash is still good.
const ASK_AFTER: Duration = Duration::from_secs(20);
/// How long an account's least balance is taken to be what it was: the price of a byte changes a few times a year.
const RENT_FOR: Duration = Duration::from_secs(600);

/// Bytes that the account of a proof's check has rent for at most: the check's own state is 139,792, a full batch's proof 238,000 and a root's, which is as long whatever is under it, 393,000. One that
/// stays has room for a longer proof, which makes 552,960 for a root.
pub const MOST_CHECK: usize = 560 << 10;
/// The same of a proof about private notes that is shown beside a batch: one has 726,356 bytes.
const MOST_OF_NOTES: usize = 720 << 10;
// The same of the claims of a batch, which no batch has more of.
use crate::l1_shown::MOST_OF_CLAIMS;
/// Bytes of accounts that whoever settles lends L1 at one time: the claims, with one proof about private notes, or with the check of its own proof. The account of the claims holds the nullifiers of all
/// who spent of late, so it is as long as the ledger lets it be and not as one batch makes it. Each proof about notes has its account for as long as
/// the claims' account has not read it, no two of them are there at once unless the settler has the rent of both, and the check's account is made when all are read ([`SettlementOp::Make`]). So this is
/// enough for every batch, however many proofs it has, but one: the first with private notes after days without any, in which L1 ends every epoch since. A settler with less can be stopped by whoever swaps in private; one with more settles such a batch sooner.
pub const MOST_LENT: usize = MOST_OF_NOTES + MOST_OF_CLAIMS;
const _: () = assert!(MOST_CHECK + MOST_OF_CLAIMS <= MOST_LENT);
/// Fees of some batches in a row: one has cost 1,750,000 lamports at most.
const SETTLING_FEES: u64 = 20_000_000;
/// How the part of an error begins that says that whoever settles has too few lamports for it. A node raises an alarm for it at once ([`crate::health::L1Watch::ends`]).
pub(crate) const SHORT: &str = "the settler's purse is too small";

/// Names the file with the key of an RPC provider that wants one. `~/.helius-key` when it is not set.
pub const PROVIDER_KEY_FILE: &str = "HELIUS_API_KEY_FILE";
/// Hosts whose calls carry that key. A manifest names the host alone: it is public, and the key is its operator's.
const PROVIDER: &str = ".helius-rpc.com";

/// Names the RPC that this machine's nodes ask, in place of the manifest's: that one is for everybody, wallets too.
pub const RPC_URL: &str = "SOLANA_SQUARED_L1_RPC_URL";

/// Where this machine asks the L1 of `manifest`.
pub fn rpc_url(manifest: &NetworkManifest) -> String {
    std::env::var(RPC_URL).ok().filter(|u| !u.is_empty()).unwrap_or_else(|| manifest.l1_rpc_url.clone())
}

/// Whether the RPC at `url` is this machine's own, which may be asked as often as one likes.
pub fn is_local(url: &str) -> bool {
    host_of(url).is_some_and(|h| h == "localhost" || h == "[::1]" || h.starts_with("127."))
}

fn host_of(url: &str) -> Option<&str> {
    let rest = url.strip_prefix("https://").or_else(|| url.strip_prefix("http://"))?;
    let authority = rest.split(['/', '?', '#']).next()?;
    let host = authority.rsplit_once('@').map_or(authority, |(_, h)| h);
    Some(if host.starts_with('[') { host.split_inclusive(']').next()? } else { host.split(':').next()? })
}

/// The key that calls to `url` carry, if its host wants one.
fn provider_key(url: &str) -> Result<Option<String>, String> {
    if !host_of(url).is_some_and(|h| h.ends_with(PROVIDER)) {
        return Ok(None);
    }
    if !url.starts_with("https://") {
        return Err("the provider's key goes over https alone".into());
    }
    let file = std::env::var_os(PROVIDER_KEY_FILE)
        .map(std::path::PathBuf::from)
        .or_else(|| Some(std::path::PathBuf::from(std::env::var_os("HOME")?).join(".helius-key")))
        .ok_or_else(|| format!("{PROVIDER_KEY_FILE} names no file"))?;
    let key = std::fs::read_to_string(&file).map_err(|e| format!("the key for {url}, in the file that {PROVIDER_KEY_FILE} names: {e}"))?;
    let key = key.trim();
    if key.is_empty() || !key.chars().all(|c| c.is_ascii_alphanumeric() || c == '-') {
        return Err(format!("the file that {PROVIDER_KEY_FILE} names holds no key"));
    }
    Ok(Some(key.into()))
}

/// Whether `sendTransaction`'s error is of the transaction: it was run on a state of the cluster and failed, or it is malformed or wrongly signed. A
/// node that is behind or has not seen the blockhash says nothing of it.
fn ran_and_failed(e: &str) -> bool {
    // Size errors may carry an Agave hint after the RPC code. An unsupported
    // version has its own code. Neither will turn up on a status poll.
    !not_seen(e) && (["(-32002)", "(-32003)", "(-32602)"].iter().any(|code| e.ends_with(code)) || slab::packet_refused(e))
}

/// What a number that the vault's or the verifier's program fails with stands for. Each kind of refusal has numbers of its own.
fn meaning(code: u32) -> Option<String> {
    use dsig_solana_wire::{claim_run::Refused as Claim, note_out::Refused as Note};
    use crossing::Unfit;
    use machine::Refused as Check;
    macro_rules! named {
        ($what:literal, $($of:path),*) => { [$($of),*].into_iter().find(|e| *e as u32 == code).map(|e| format!(concat!($what, ": {:?}"), e)) };
    }
    let slab = [
        (wire::ERR_INVALID_VK, "a key that is none"), (wire::ERR_FROZEN, "it is sealed, or being checked, and takes nothing more"), (wire::ERR_NOT_FROZEN, "it is not sealed yet"),
        (wire::ERR_INCOMPLETE_UPLOAD, "not all of it is written"), (wire::ERR_PROOF_FORMAT, "a proof that does not read"), (wire::ERR_PUBLIC_IO_MISMATCH, "a proof of another statement"),
        (wire::ERR_NOT_VERIFIED, "a proof whose check is not done"), (wire::ERR_VK_MISMATCH, "a proof under another key"), (wire::ERR_TIER_DOWNGRADE, "a proof of a lower tier"),
    ];
    named!("the check of the batch's proof", Check::State, Check::Length, Check::Program, Check::Grinding, Check::Root, Check::Final, Check::Key, Check::Flows, Check::Claims)
        .or_else(|| {
            named!(
                "a claim that the batch leaves", Claim::State, Claim::Shape, Claim::Signature, Claim::Chain, Claim::Program, Claim::Message, Claim::Account, Claim::Amount, Claim::Fault, Claim::Memory, Claim::Syscall,
                Claim::Rule, Claim::Numeral, Claim::Runs, Claim::Floor
            )
        })
        .or_else(|| named!("a token account that does not cross", Unfit::Extended, Unfit::Frozen, Unfit::Native, Unfit::Delegated, Unfit::Closable))
        .or_else(|| {
            named!(
                "a note that does not leave", Note::Shape, Note::Account, Note::Key, Note::State, Note::Anchor, Note::Block, Note::Spent, Note::Amount, Note::Order, Note::Receipt, Note::Twice, Note::Ledger
            )
        })
        .or_else(|| slab.iter().find(|s| s.0 == code).map(|s| s.1.into()))
        .or_else(|| (wire::ERR_OUTER_SUMCHECK..wire::ERR_NOT_VERIFIED).contains(&code).then(|| "a proof that does not check".into()))
}

/// Solana's own program for accounts and lamports, whose numbers are others than the vault's.
const BY_SYSTEM: &str = "Program 11111111111111111111111111111111 failed: ";

/// Which programs failed in the transaction that the error `e` of `sendTransaction` is about, and what they said just before: the end of its log.
fn who_refused(e: &Value) -> String {
    let log: Vec<&str> = e["data"]["logs"].as_array().into_iter().flatten().filter_map(Value::as_str).collect();
    let Some(first) = log.iter().position(|l| l.contains(" failed: ")) else { return String::new() };
    let end: String = log[first.saturating_sub(2)..].join("; ").chars().take(600).collect();
    format!(" [{end}]")
}

/// Solana's reason `e`, and what its number stands for: `{"Custom":301}` where a transaction ran, and `custom program error: 0x12d` where it was tried before.
fn explained(e: String) -> String {
    let digits = |from: &str, radix| e.split_once(from).and_then(|(_, r)| u32::from_str_radix(&r[..r.find(|c: char| !c.is_digit(radix)).unwrap_or(r.len())], radix).ok());
    if e.contains(BY_SYSTEM) {
        return e;
    }
    match digits("\"Custom\":", 10).or_else(|| digits("custom program error: 0x", 16)).and_then(meaning) {
        Some(m) => format!("{e} ({m})"),
        None => e,
    }
}

pub(crate) fn landed_before(e: &str) -> bool {
    e.contains("AlreadyProcessed") || e.contains("already been processed")
}

fn not_seen(e: &str) -> bool {
    e.contains("BlockhashNotFound") || e.contains("Blockhash not found")
}

/// Solana's JSON-RPC over HTTP.
pub struct HttpRpc {
    pub rpc_url: String,
    retry: bool,
    /// The provider's key, or why there is none. It is in no error and no log.
    key: Result<Option<String>, String>,
    rents: Mutex<BTreeMap<usize, (u64, Instant)>>,
    agent: ureq::Agent,
    id: AtomicU64,
}

impl HttpRpc {
    /// L1's slot now.
    pub fn slot(&self) -> Result<u64, String> {
        self.call("getSlot", json!([{ "commitment": "confirmed" }]))?.as_u64().ok_or_else(|| "getSlot: not a number".into())
    }

    fn transaction(&self, signature: &Value) -> Result<(VersionedTransaction, bool), String> {
        let config = json!({ "encoding": "base64", "commitment": "confirmed", "maxSupportedTransactionVersion": 1 });
        let t = self.call("getTransaction", json!([signature, config]))?;
        let bytes = t["transaction"][0].as_str().and_then(|b| BASE64.decode(b).ok()).ok_or("getTransaction: no transaction")?;
        Ok((decode_transaction(&bytes)?, t["meta"].get("err") == Some(&Value::Null)))
    }

    fn program_accounts(&self, program: &Pubkey, config: Value) -> Result<Vec<(Pubkey, L1Account)>, String> {
        let r = self.call("getProgramAccounts", json!([program.to_string(), config]))?;
        let of = |v: &Value| {
            let key = v["pubkey"].as_str().and_then(|s| Pubkey::try_from(s).ok()).ok_or("getProgramAccounts: not an address")?;
            Ok((key, Self::account_of(&v["account"])?.ok_or("getProgramAccounts: no account")?))
        };
        r.as_array().ok_or("getProgramAccounts: not a list")?.iter().map(of).collect()
    }


    pub fn new(rpc_url: impl Into<String>) -> Self {
        let agent = ureq::AgentBuilder::new().timeout(Duration::from_secs(30)).build();
        let rpc_url = rpc_url.into();
        HttpRpc { key: provider_key(&rpc_url), rpc_url, rents: Mutex::default(), agent, id: AtomicU64::new(1), retry: true }
    }

    /// One attempt per request. An operator checking reachability needs to
    /// hear about a timeout or an overloaded provider on the first call.
    pub(crate) fn probe(m: &NetworkManifest) -> Self {
        let agent = ureq::AgentBuilder::new().timeout(Duration::from_secs(5)).build();
        Self { agent, retry: false, ..Self::new(rpc_url(m)) }
    }

    /// Whether this cluster's provider has a list of whole transactions, by address (`getTransactionsForAddress`), which Solana's own RPC has not.
    pub fn lists_transactions(&self) -> bool {
        host_of(&self.rpc_url).is_some_and(|h| h.ends_with(PROVIDER))
    }

    /// One call: its result, or the cluster's error. A call the cluster did not answer, or had no room for, is made again: five times in all, or eight while what it says is that it was
    /// asked too often. Whatever order its failures come in, it ends.
    pub fn call(&self, method: &str, params: Value) -> Result<Value, String> {
        let id = self.id.fetch_add(1, Ordering::Relaxed);
        let body = json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params });
        let key = self.key.as_ref().map_err(Clone::clone)?;
        let mut wait = Duration::from_millis(100);
        let mut tried = 0;
        loop {
            let request = self.agent.post(&self.rpc_url);
            let request = match key {
                Some(k) => request.query("api-key", k),
                None => request,
            };
            let mut most = 5;
            let why = match request.send_json(&body) {
                Ok(r) => {
                    // Read whole first: a parser on the stream takes it a byte at a time, and every node asks this many times a second.
                    let mut b = Vec::new();
                    std::io::Read::read_to_end(&mut r.into_reader(), &mut b).map_err(|e| format!("{method}: {e}"))?;
                    let mut reply: Value = serde_json::from_slice(&b).map_err(|e| format!("{method}: not a JSON reply: {e}"))?;
                    if let Some(e) = reply.get("error").filter(|e| !e.is_null()) {
                        let text = e["message"].as_str().map_or_else(|| e.to_string(), str::to_owned);
                        // A Solana from before the transactions of 4,096 bytes says only that one is too large.
                        let old = if text.contains("too large") && text.contains("1232") { ". This Solana does not take transactions of 4,096 bytes, which the vault needs: Agave 4.5 does" } else { "" };
                        return Err(format!("{method}: {text}{} ({}){old}", who_refused(e), e["code"]));
                    }
                    return reply.get_mut("result").map(Value::take).ok_or_else(|| format!("{method}: a reply without a result"));
                }
                Err(ureq::Error::Status(413, _)) => return Err(format!("{method}: HTTP 413 Payload Too Large")),
                Err(ureq::Error::Status(429, _)) => {
                    // Asked too often: it answers again after some seconds.
                    most = 8;
                    "HTTP 429".into()
                }
                Err(ureq::Error::Status(code, _)) if code >= 500 => format!("HTTP {code}"),
                Err(ureq::Error::Status(code, _)) => return Err(format!("{method}: HTTP {code}")),
                // Its text has the whole URL in it, with the key.
                Err(ureq::Error::Transport(t)) => match t.message() {
                    Some(m) if key.as_ref().is_none_or(|k| !m.contains(k.as_str())) => format!("{}: {m}", t.kind()),
                    _ => t.kind().to_string(),
                },
            };
            tried += 1;
            if !self.retry || tried >= most {
                return Err(format!("{method}: {why}"));
            }
            std::thread::sleep(wait);
            wait = (2 * wait).min(LONGEST_WAIT);
        }
    }

    /// Send the transactions of these encodings, as they are, to whoever leads: why the cluster would not take one of them at all.
    fn broadcast(&self, bodies: &[&str]) -> Option<String> {
        let next = std::sync::atomic::AtomicUsize::new(0);
        let one = || {
            while let Some(body) = bodies.get(next.fetch_add(1, Ordering::Relaxed)) {
                match self.call("sendTransaction", json!([body, { "encoding": "base64", "skipPreflight": true, "maxRetries": 0 }])) {
                    Err(e) if ran_and_failed(&e) && !landed_before(&e) => return Some(e),
                    // Anything else it says is no news of the transaction: its status is.
                    _ => {}
                }
            }
            None
        };
        std::thread::scope(|s| {
            let all: Vec<_> = (0..bodies.len().min(AT_ONCE)).map(|_| s.spawn(one)).collect();
            all.into_iter().filter_map(|t| t.join().ok().flatten()).next()
        })
    }

    /// Wait for what `until` says of the transactions `signatures`, or say how one failed: the last slot with one. With `None` it is the last of them that is to be confirmed, and
    /// nothing is said of the others. `sent` is their encodings and the blockhash of the last, to be sent again until a block has them.
    fn confirm(&self, signatures: &[String], sent: Option<(&[String], &Hash)>, until: Option<Until>) -> Result<u64, Unlanded> {
        let (begun, mut wait) = (Instant::now(), Duration::from_millis(5));
        let (mut again, mut expired) = (begun + RESEND_EVERY, false);
        let (mut left, mut slot) = ((0..signatures.len()).collect::<Vec<_>>(), 0);
        let last = signatures.len().saturating_sub(1);
        // How many others wait for, and when those are sent again.
        let (ahead, mut soon) = (if let Some(Until::Block { ahead, .. }) = until { ahead } else { 0 }, None);
        loop {
            let (mut waiting, mut unseen) = (Vec::new(), Vec::new());
            for some in left.chunks(STATUSES) {
                let names: Vec<&String> = some.iter().map(|i| &signatures[*i]).collect();
                let r = self.call("getSignatureStatuses", json!([names])).map_err(Unlanded::Unanswered)?;
                for (n, i) in some.iter().enumerate() {
                    let s = &r["value"][n];
                    let confirmed = matches!(s["confirmationStatus"].as_str(), Some("confirmed" | "finalized"));
                    let watched = until.is_some() || *i == last;
                    if watched && confirmed && !s["err"].is_null() {
                        return Err(Unlanded::Refused(explained(format!("transaction {}: {}", signatures[*i], s["err"]))));
                    }
                    if s.is_null() {
                        unseen.push(*i);
                    } else if soon.is_none() {
                        soon = Some(Instant::now() + RESEND_AHEAD);
                    }
                    let sure = watched && !matches!(until, Some(Until::Block { .. }));
                    if confirmed || (!sure && !s.is_null() && (s["err"].is_null() || !watched)) {
                        slot = slot.max(s["slot"].as_u64().unwrap_or(0));
                    } else {
                        waiting.push(*i);
                    }
                }
            }
            left = waiting;
            let done = match until {
                Some(Until::Block { ahead, behind }) => left.iter().all(|i| *i >= ahead) && signatures.len() - ahead - left.len() >= behind,
                Some(Until::Confirmed) => left.is_empty(),
                None => !left.contains(&last),
            };
            if done {
                return Ok(slot);
            }
            // Its blockhash was too old before this last look, and no block has it.
            if let Some(i) = unseen.iter().find(|i| expired && (until.is_some() || **i == last)) {
                return Err(Unlanded::Expired(format!("transaction {} did not land before its blockhash was too old", signatures[*i])));
            }
            if let Some((bodies, hash)) = sent {
                let (now, all) = (Instant::now(), Instant::now() >= again);
                let late: Vec<&str> = unseen.iter().filter(|i| all || (**i < ahead && soon.is_some_and(|t| now >= t))).map(|i| bodies[*i].as_str()).collect();
                if !late.is_empty() {
                    self.broadcast(&late);
                    soon = Some(Instant::now() + RESEND_AHEAD);
                }
                if all && !late.is_empty() {
                    if begun.elapsed() > ASK_AFTER {
                        let valid = self.call("isBlockhashValid", json!([hash.to_string(), { "commitment": "confirmed" }]));
                        expired = valid.is_ok_and(|v| v["value"] == json!(false));
                    }
                    again = Instant::now() + RESEND_EVERY;
                }
            }
            if begun.elapsed() > CONFIRM_WITHIN {
                return Err(Unlanded::Unanswered(format!("transaction {} was not confirmed within {CONFIRM_WITHIN:?}", signatures[*left.last().unwrap_or(&last)])));
            }
            std::thread::sleep(wait);
            wait = (wait * 2).min(LOOK_EVERY);
        }
    }

    /// The signature of each of the transactions, and its encoding.
    fn encoded(txs: &[VersionedTransaction]) -> Result<(Vec<String>, Vec<String>), Unlanded> {
        let one = |tx: &VersionedTransaction| {
            let signature = tx.signatures.first().ok_or("a transaction nobody signed")?.to_string();
            Ok((signature, BASE64.encode(encode_transaction(tx)?)))
        };
        txs.iter().map(one).collect::<Result<Vec<_>, String>>().map(|all| all.into_iter().unzip()).map_err(Unlanded::Refused)
    }

    fn accounts_by(&self, keys: &[Pubkey], config: Value) -> Result<Vec<Option<L1Account>>, String> {
        let names: Vec<String> = keys.iter().map(|k| k.to_string()).collect();
        let r = self.call("getMultipleAccounts", json!([names, config]))?;
        let list = r["value"].as_array().filter(|l| l.len() == keys.len()).ok_or("getMultipleAccounts: not an account for each key")?;
        list.iter().map(Self::account_of).collect()
    }

    fn account_of(v: &Value) -> Result<Option<L1Account>, String> {
        if v.is_null() {
            return Ok(None);
        }
        let no = || "an account in a form that is not Solana's".to_string();
        let owner = bs58::decode(v["owner"].as_str().ok_or_else(no)?).into_vec().map_err(|_| no())?;
        Ok(Some(L1Account {
            lamports: v["lamports"].as_u64().ok_or_else(no)?,
            owner: owner.try_into().map_err(|_| no())?,
            executable: v["executable"].as_bool().ok_or_else(no)?,
            data: BASE64.decode(v["data"][0].as_str().ok_or_else(no)?).map_err(|_| no())?,
        }))
    }
}

impl L1Rpc for HttpRpc {
    fn accounts(&self, keys: &[Pubkey]) -> Result<Vec<Option<L1Account>>, String> {
        self.accounts_by(keys, json!({ "encoding": "base64", "commitment": "confirmed" }))
    }

    fn finalized_accounts(&self, keys: &[Pubkey]) -> Result<Vec<Option<L1Account>>, String> {
        self.accounts_by(keys, json!({ "encoding": "base64", "commitment": "finalized" }))
    }

    fn heads(&self, keys: &[Pubkey], len: usize) -> Result<Vec<Option<L1Account>>, String> {
        self.accounts_by(keys, json!({ "encoding": "base64", "commitment": "confirmed", "dataSlice": { "offset": 0, "length": len } }))
    }

    fn receipts(&self, program: &Pubkey, vault: &Address) -> Result<Vec<(Pubkey, L1Account)>, String> {
        let config = json!({ "encoding": "base64", "commitment": "confirmed", "dataSlice": {"offset": 0, "length": 448},
            "filters": [{"memcmp": {"offset": 136, "bytes": bs58::encode(vault).into_string()}}] });
        self.program_accounts(program, config)
    }

    fn owned(&self, program: &Pubkey, len: usize) -> Result<Vec<(Pubkey, L1Account)>, String> {
        let config = json!({ "encoding": "base64", "commitment": "confirmed", "filters": [{ "dataSize": len }] });
        self.program_accounts(program, config)
    }

    fn stages(&self, program: &Pubkey, payer: &Pubkey) -> Result<Vec<Pubkey>, String> {
        let at = |offset: usize, b: &[u8]| json!({ "memcmp": { "offset": offset, "bytes": bs58::encode(b).into_string() } });
        let filters = [at(0, wire::STAGE_MAGIC), at(wire::STAGE_WRITER, payer.as_ref())];
        let config = json!({ "encoding": "base64", "commitment": "confirmed", "filters": filters, "dataSlice": { "offset": 0, "length": 0 } });
        Ok(self.program_accounts(program, config)?.into_iter().map(|a| a.0).collect())
    }

    fn rent_exempt_minimum(&self, len: usize) -> Result<u64, String> {
        if let Some((rent, _)) = self.rents.lock().map_err(|_| "a thread stopped here")?.get(&len).filter(|r| r.1.elapsed() < RENT_FOR) {
            return Ok(*rent);
        }
        let r = self.call("getMinimumBalanceForRentExemption", json!([len]))?;
        let rent = r.as_u64().ok_or("getMinimumBalanceForRentExemption: not a number")?;
        self.rents.lock().map_err(|_| "a thread stopped here")?.insert(len, (rent, Instant::now()));
        Ok(rent)
    }

    fn latest_blockhash(&self) -> Result<Hash, String> {
        let r = self.call("getLatestBlockhash", json!([{ "commitment": "confirmed" }]))?;
        let bytes = r["value"]["blockhash"].as_str().and_then(|s| bs58::decode(s).into_vec().ok());
        let hash: Option<[u8; 32]> = bytes.and_then(|b| b.try_into().ok());
        hash.map(Hash::new_from_array).ok_or_else(|| "getLatestBlockhash: not a blockhash".into())
    }

    fn fate(&self, signature: &str, hash: &Hash) -> Result<Fate, String> {
        // First whether it can still land, then whether it did: the other way round it could land in between.
        let valid = self.call("isBlockhashValid", json!([hash.to_string(), { "commitment": "confirmed" }]))?["value"].as_bool().ok_or("isBlockhashValid: neither")?;
        let r = self.call("getSignatureStatuses", json!([[signature], { "searchTransactionHistory": true }]))?;
        let s = r["value"].get(0).ok_or("getSignatureStatuses: not a status for each signature")?;
        Ok(match s["confirmationStatus"].as_str() {
            Some("confirmed" | "finalized") if s["err"].is_null() => Fate::Landed,
            Some("confirmed" | "finalized") => Fate::Never,
            None if s.is_null() && !valid => Fate::Never,
            _ => Fate::Open,
        })
    }

    fn naming(&self, key: &Pubkey, most: usize) -> Result<Vec<VersionedTransaction>, String> {
        let listed = self.call("getSignaturesForAddress", json!([key.to_string(), { "limit": most, "commitment": "confirmed" }]))?;
        let one = |s: &Value| self.transaction(&s["signature"]).map(|(tx, _)| tx);
        listed.as_array().ok_or("getSignaturesForAddress: not a list")?.iter().map(one).collect()
    }

    fn finalized_naming(&self, key: &Pubkey, most: usize) -> Result<Vec<FinalizedTx>, String> {
        let listed = self.call("getSignaturesForAddress", json!([key.to_string(), { "limit": most, "commitment": "finalized" }]))?;
        let mut out = Vec::new();
        let config = json!({ "encoding": "base64", "commitment": "finalized", "maxSupportedTransactionVersion": 1 });
        for s in listed.as_array().ok_or("getSignaturesForAddress: not a list")? {
            if !s["err"].is_null() {
                continue;
            }
            let t = self.call("getTransaction", json!([&s["signature"], &config]))?;
            if t.is_null() || !t["meta"]["err"].is_null() {
                continue;
            }
            let slot = t["slot"].as_u64().or_else(|| s["slot"].as_u64()).ok_or("getTransaction: no slot")?;
            let bytes = t["transaction"][0].as_str().and_then(|b| BASE64.decode(b).ok()).ok_or("getTransaction: no transaction")?;
            let mut pre: BTreeMap<usize, u64> = BTreeMap::new();
            if let Some(arr) = t["meta"]["preTokenBalances"].as_array() {
                for b in arr {
                    if let (Some(idx), Some(amt)) = (
                        b["accountIndex"].as_u64().and_then(|n| usize::try_from(n).ok()),
                        b["uiTokenAmount"]["amount"].as_str().and_then(|a| a.parse::<u64>().ok()),
                    ) {
                        pre.insert(idx, amt);
                    }
                }
            }
            let mut token_deltas = BTreeMap::new();
            if let Some(arr) = t["meta"]["postTokenBalances"].as_array() {
                for b in arr {
                    if let (Some(idx), Some(post)) = (
                        b["accountIndex"].as_u64().and_then(|n| usize::try_from(n).ok()),
                        b["uiTokenAmount"]["amount"].as_str().and_then(|a| a.parse::<u64>().ok()),
                    ) {
                        let before = pre.get(&idx).copied().unwrap_or(0);
                        if post >= before {
                            token_deltas.insert(idx, post - before);
                        }
                    }
                }
            }
            out.push(FinalizedTx { slot, tx: decode_transaction(&bytes)?, token_deltas });
        }
        Ok(out)
    }

    fn submit(&self, tx: &VersionedTransaction) -> Result<u64, Unlanded> {
        let signature = tx.signatures.first().ok_or_else(|| Unlanded::Refused("a transaction nobody signed".into()))?.to_string();
        let body = BASE64.encode(encode_transaction(tx).map_err(Unlanded::Refused)?);
        match self.call("sendTransaction", json!([body, { "encoding": "base64", "preflightCommitment": "confirmed" }])) {
            Ok(_) => {}
            // It landed when it was sent before, and its reply was lost.
            Err(e) if landed_before(&e) => {}
            Err(e) => return Err(if ran_and_failed(&e) { Unlanded::Refused(explained(e)) } else { Unlanded::Unanswered(e) }),
        }
        let signature = [signature];
        self.confirm(&signature, Some((&[body], tx.message.recent_blockhash())), Some(Until::Confirmed))?;
        let [signature] = signature;
        let config = json!({ "encoding": "base64", "commitment": "confirmed", "maxSupportedTransactionVersion": 1 });
        let units = self.call("getTransaction", json!([signature, config])).ok().and_then(|r| r["meta"]["computeUnitsConsumed"].as_u64());
        Ok(units.unwrap_or(0))
    }

    fn submit_all(&self, txs: &[VersionedTransaction], until: Until) -> Result<Landed, Unlanded> {
        let Some(tx) = txs.last() else { return Ok(Landed::default()) };
        let (signatures, bodies) = Self::encoded(txs)?;
        if let Some(why) = self.broadcast(&bodies.iter().map(String::as_str).collect::<Vec<_>>()) {
            return Err(Unlanded::Refused(why));
        }
        Ok(Landed { units: 0, slot: self.confirm(&signatures, Some((&bodies, tx.message.recent_blockhash())), Some(until))? })
    }

    fn submit_behind(&self, last: &VersionedTransaction, before: &[VersionedTransaction]) -> Result<Landed, Unlanded> {
        let (signatures, bodies) = Self::encoded(&[before, std::slice::from_ref(last)].concat())?;
        if let Some(why) = bodies.last().and_then(|b| self.broadcast(&[b.as_str()])) {
            return Err(Unlanded::Refused(why));
        }
        Ok(Landed { units: 0, slot: self.confirm(&signatures, Some((&bodies, last.message.recent_blockhash())), None)? })
    }

    fn submit_unwatched(&self, txs: &[VersionedTransaction]) {
        if let Ok((_, bodies)) = Self::encoded(txs) {
            self.broadcast(&bodies.iter().map(String::as_str).collect::<Vec<_>>());
        }
    }

    fn latest_head(&self, key: &Pubkey, len: usize, since: u64) -> Result<Option<L1Account>, String> {
        let config = json!({ "encoding": "base64", "commitment": "processed", "minContextSlot": since, "dataSlice": { "offset": 0, "length": len } });
        let begun = Instant::now();
        loop {
            match self.call("getAccountInfo", json!([key.to_string(), config])) {
                Ok(r) => return Self::account_of(&r["value"]),
                // The node that was asked is behind the one that said the transaction landed.
                Err(e) if e.ends_with("(-32016)") && begun.elapsed() < BEHIND => std::thread::sleep(Duration::from_millis(50)),
                Err(e) => return Err(e),
            }
        }
    }
}

impl VaultClient<HttpRpc> {
    /// Exclusive end of the confirmed settlement starting at `first`. Even a batch
    /// with no exits, or one whose last claim closed its record, names that PDA
    /// in the transaction. The header is that of the last batch under the proof.
    // Used by the node payment journal, which lives above the runtime.
    pub fn settlement_end(&self, first: u64) -> Result<u64, String> {
        let record = self.record(vault::BATCH_SEED, first);
        let mut config = json!({ "limit": 64, "commitment": "confirmed" });
        loop {
            let list = self.rpc.call("getSignaturesForAddress", json!([record.to_string(), config]))?;
            let page = list.as_array().ok_or("getSignaturesForAddress: not a list")?;
            for row in page.iter().filter(|s| s.get("err") == Some(&Value::Null)) {
                let (tx, success) = self.rpc.transaction(&row["signature"])?;
                if !success {
                    continue;
                }
                let keys = tx.message.static_account_keys();
                for ix in tx.message.instructions() {
                    if ix.data.first() != Some(&vault::SETTLE) || keys.get(ix.program_id_index as usize) != Some(&self.program()) {
                        continue;
                    }
                    let account = |n: usize| ix.accounts.get(n).and_then(|&i| keys.get(i as usize));
                    if account(1) != Some(&self.vault()) || account(2) != Some(&record) {
                        continue;
                    }
                    let header = Header::from_bytes(ix.data[1..].first_chunk().ok_or("short settlement header")?);
                    if header.instance == self.vault_address && header.seq >= first {
                        return header.seq.checked_add(1).ok_or_else(|| "settlement frontier overflow".into());
                    }
                }
            }
            if page.len() < 64 {
                return Err(format!("no confirmed settlement history for batch {first}"));
            }
            config["before"] = page[63]["signature"].clone();
        }
    }

    /// A client of the manifest's cluster. The key files are 32 bytes in hex or the Solana CLI's JSON; without them it only observes.
    pub fn from_manifest(manifest: &NetworkManifest, payer_key_file: Option<&Path>, operator_key_file: Option<&Path>) -> Result<Self, String> {
        let load = |p: Option<&Path>| p.map(|p| load_solana_keypair(p).map(Arc::new)).transpose();
        Self::new(Arc::new(HttpRpc::new(rpc_url(manifest))), manifest, load(payer_key_file)?, load(operator_key_file)?)
    }

    /// Move an embedded L1's clock on: the slot it is at then. A real cluster has no such call.
    pub fn warp_slots_rpc(&self, slots: u64) -> Result<u64, String> {
        self.rpc.call("solanasquared_warpSlots", json!([slots]))?.as_u64().ok_or_else(|| "solanasquared_warpSlots: not a slot".into())
    }

    /// Ask the cluster's faucet for lamports, and wait for them.
    pub fn airdrop_rpc(&self, pubkey: &Address, lamports: u64) -> Result<(), String> {
        let r = self.rpc.call("requestAirdrop", json!([Pubkey::new_from_array(*pubkey).to_string(), lamports]))?;
        self.rpc.confirm(&[r.as_str().ok_or("requestAirdrop: not a signature")?.into()], None, Some(Until::Confirmed))?;
        Ok(())
    }
}

// --- L1 in this process ---

#[cfg(feature = "litesvm-backend")]
#[path = "l1_litesvm.rs"]
mod litesvm_backend;
#[cfg(feature = "litesvm-backend")]
pub use litesvm_backend::first_slot;
/// The slot that a Solana begins in which begins with the network.
#[cfg(not(feature = "litesvm-backend"))]
pub fn first_slot() -> u64 {
    0
}
#[cfg(feature = "litesvm-backend")]
pub use litesvm_backend::{InMemoryLiteSvmL1, LiteSvmRpc, LiteSvmRpcServer, RpcServerHandle};

#[cfg(all(test, feature = "litesvm-backend"))]
#[path = "l1_tests.rs"]
pub(crate) mod tests;

/// Simulate a restart between writing and submitting a payment, on the test vault only.
#[cfg(all(feature = "node-tests", feature = "litesvm-backend"))]
pub trait PendingTestPayment {
    fn payment(&self, to: &[(Address, u64)]) -> Result<VersionedTransaction, String>;
}
#[cfg(all(feature = "node-tests", feature = "litesvm-backend"))]
impl PendingTestPayment for InMemoryLiteSvmL1 {
    fn payment(&self, to: &[(Address, u64)]) -> Result<VersionedTransaction, String> {
        VaultClient::payment(self, to)
    }
}

#[cfg(test)]
#[path = "l1_http_tests.rs"]
mod http_tests;
