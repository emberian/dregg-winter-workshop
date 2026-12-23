// SPDX-License-Identifier: AGPL-3.0-or-later
//! Pluggable L1 Backend (`L1Adapter`) executing real `solana_squared_sbf.so` (`dsig_solana_wire::bridge_vault`)
//! over standard Solana HTTP JSON-RPC (`solana-test-validator`, Solana Devnet, `emberdancer`, or an embedded
//! multi-client `LiteSvmRpcServer`), plus `InMemoryLiteSvmL1` for deterministic `chaos_netsim` testing.

use dsig_solana_wire::ledger_run::Crossing;
use std::collections::BTreeMap;
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use base64::Engine as _;
use base64::engine::general_purpose::STANDARD as BASE64;
use dsig_solana_wire::bridge_vault::{self as vault, Handoff, Header, Preconf, cert_message};
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle as _};
use dsig_solana_wire::ledger_run::{self, RUN_SEED};
use dsig_solana_wire::semvm::{machine, settle};
use dsig_solana_wire::claim_run::BRIDGE;
use dsig_solana_wire::crossing;
use dsig_solana_wire::{wind_out, wire};
use panzk_zkvm::solana_slot::partial_zk::SPL_TOKEN_PROGRAM_ID;
use panzk_zkvm::solana_squared::batch::{Place, claim_data};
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
use crate::config::{L1ExecutionKind, NetworkManifest, load_solana_keypair};

/// Live L1 vault state & clock observed from Solana RPC or `LiteSVM`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct L1VaultSnapshot {
    pub slot: u64,
    pub vault_lamports: u64,
    pub rent_exempt_minimum: u64,
    pub seated: bool,
    pub operator: Address,
    pub roster: BridgeHandoffWire,
    pub state: Vec<u8>, // 50-byte Digest
    pub last_batch: [u8; 32],
    pub seq: u64,
    pub deposits_total_count: u64,
    pub inbox: u64,
    pub inbox_chain: [u8; 32],
    pub lease_slots: u64,
    pub deadline: u64,
    pub late: bool,
    pub min_bond: u64,
    pub bonded: u64,
    pub unbonding: u64,
    pub release_slot: u64,
    pub wind_slots: u64,
    pub last_settled_slot: u64,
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
}

impl L1DepositWire {
    pub fn to_entry(&self) -> Result<Entry, String> {
        let brings = hex::decode(&self.brings_hex).map_err(|e| format!("what an entry brings: {e}"))?;
        let of = Deposit {
            asset: self.asset,
            amount: self.amount,
            to: crate::config::decode_hex_exact::<50>("deposit.to_hex", &self.to_hex)?,
            kind: self.kind,
            back: self.back_pubkey,
            what: match self.kind {
                ledger_run::CALL => vault::message_salt(&brings),
                ledger_run::ACCOUNT => {
                    let (owner, data) = brings.split_first_chunk().ok_or("an account without its owner")?;
                    crossing::marked(self.index, owner, data)
                }
                _ => [0; 4],
            },
        };
        Ok(Entry { of, brings })
    }
}

impl L1VaultSnapshot {
    pub fn state_digest(&self) -> Result<Digest, String> {
        self.state.as_slice().try_into().map_err(|_| "vault state is not 50 bytes".into())
    }

    pub fn place(&self, vault_address: [u8; 32]) -> Result<Place, String> {
        let epoch = self.roster.to_handoff()?.epoch;
        Ok(Place {
            instance: vault_address,
            epoch,
            seq: self.seq,
            inbox_chain: self.inbox_chain,
        })
    }
}

/// Outbound L1 transaction intent emitted by `NodeCore` and executed by `L1Adapter`.
#[derive(Clone, Debug)]
pub enum L1Action {
    /// Committee-quorum settlement (`SETTLE`), optionally referencing an on-chain verified proof `check` account.
    SettleBatch {
        header: Header,
        cert: Certificate,
        as_operator: bool,
        check_account: Option<Address>,
    },
    /// Trustless L1 proof check (`seal_vk` if needed + `CHECK_OPEN`/`WRITE`/`CRANK`/`FLOWS`/`SETTLE`) + `SETTLE`.
    SettleTrustlessProof {
        header: Header,
        cert: Certificate,
        as_operator: bool,
        vk_words: Vec<u64>,
        /// The rows of the circuits the key runs over.
        book_words: Vec<u64>,
        proof_words: Vec<u64>,
        deposits: Vec<Crossing>,
        exits: Vec<Crossing>,
    },
    /// Settle a batch of a vault that names a step ledger by running its items on L1 (`RUN_OPEN`, `RUN_ITEMS`, `SETTLE`, `RUN_CLOSE`).
    SettleLedgerRun {
        header: Header,
        cert: Certificate,
        as_operator: bool,
        /// `Ledger::l1_opening` of the ledger the batch starts from.
        opening: Vec<u8>,
        /// `Batch::l1_items` with [`RUN_PAIRS`] pairs of a signature to an item.
        items: Vec<Vec<u8>>,
    },
    /// Claim exit `index` from a settled batch (`CLAIM`).
    ClaimExit {
        header: Header,
        exits: Vec<Exit>,
        index: usize,
    },
    /// Land exit `index` of a settled batch, an account, at its address on L1 with the owner and the bytes it went home with, which its program can then fetch
    /// (`crossing::LAND`). One that found its place below taken is landed the same way by the exit that gives it back, and L1 has its bytes.
    LandAccount {
        header: Header,
        exits: Vec<Exit>,
        index: usize,
        owner: Address,
        data: Vec<u8>,
    },
    /// Slash an equivocating operator on two conflicting signed `Preconf` promises (`SLASH_EQUIVOCATION`).
    SlashEquivocation {
        evidence: [(Preconf, [u8; 64]); 2],
    },
    /// Slash an operator whose lease on the next batch lapsed (`SLASH_LEASE`).
    SlashLease,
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
    /// Escape a settled L2 account's lamports from a frozen vault (`ESCAPE`, with optional `ESCAPE_CONSENT` or Ed25519 sig).
    EscapeAccount {
        place: u32,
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

    /// Submit a user L1 deposit (`DEPOSIT`) into the vault.
    fn deposit(&self, amount: u64, to: &Digest, refund_to: Option<Address>) -> Result<u64, String>;

    /// Execute an [`L1Action`] emitted by `NodeCore`, returning compute units consumed (or `0` when unreported by RPC).
    fn execute_action(&self, action: &L1Action) -> Result<u64, String>;

    /// Record a one-time hash-tree signature consent on L1 (`ESCAPE_CONSENT` + `RUN_ITEMS`) for frozen-vault escape,
    /// returning the L1 run account address to pass to `L1Action::EscapeAccount`.
    fn record_onetime_escape_consent(
        &self,
        salt: u64,
        account_key: &Root,
        keys: &Keys,
        recipient: Address,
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
/// Bytes of a proof, a key or a run's items in one transaction.
const CHUNK: usize = 3_600;
/// Compute units of an ordinary call, of one that hashes a lot, and of one that checks a proof.
const CALL_UNITS: u32 = 400_000;
const HEAVY_UNITS: u32 = 1_400_000;
const CRANK_UNITS: u32 = 1_350_000;
/// Deposits or exits told in one `CHECK_FLOWS`.
const FLOWS: usize = 20;
/// Calls a check may take after its proof is written. The largest rooms take some fifty.
const MAX_CRANKS: usize = 512;
/// Bytes of an account that a transaction has room for beside the path of its exit.
const LANDED_INLINE: usize = 2_560;
/// Bytes of an account and its opening that one has room for.
const ESCAPED_INLINE: usize = 3_340;
/// Pairs of a one-time signature in one item of a run ([`L1Action::SettleLedgerRun`]).
pub const RUN_PAIRS: usize = 27;
/// Pairs of a consent's signature in one transaction, which is then a legacy one.
const CONSENT_PAIRS: usize = 8;
/// Compute units a run's item takes for each hash it makes, rounded up, and what a transaction of items may use.
const HASH_UNITS: usize = 6_000;
const ITEM_UNITS: usize = 1_250_000;
/// Records of deposits closed by one transaction.
const CLOSED_AT_ONCE: usize = 16;
/// Accounts asked for in one `getMultipleAccounts`.
const MOST_ACCOUNTS: usize = 100;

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

/// What the vault is opened with as `V_EXECUTION`: zero for one that takes its committee's word, the step ledger's name for one that
/// runs batches, and the name of that and the room's sealed key for one that checks proofs. A proving vault is named by its key, so
/// its manifest's `room` is `<room>:<the key's digest in hex>` ([`sealed_key_digest`]).
pub fn execution_name(manifest: &NetworkManifest) -> Result<[u8; 32], String> {
    let instance = manifest.step_chain()?.instance();
    match &manifest.execution {
        L1ExecutionKind::CommitteeFastPath => Ok([0; 32]),
        L1ExecutionKind::StepLedgerRun => Ok(wide(&instance)[..32].try_into().expect("32 bytes")),
        L1ExecutionKind::L1ZkProof { room, .. } => {
            let (_, digest) = room.split_once(':').ok_or_else(|| {
                format!("execution.room {room:?} does not name its sealed key: write `<room>:<64 hex digits of the key's Keccak-256 digest>`")
            })?;
            let digest = crate::config::decode_hex_exact::<32>("execution.room key digest", digest)?;
            Ok(settle::name(&HostKeccak256, &instance, &digest))
        }
    }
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
fn signed_tx(instructions: &[Instruction], by: &[&Keypair], units: u32, blockhash: Hash) -> Result<VersionedTransaction, String> {
    let payer = by.first().ok_or("a transaction nobody pays for")?.pubkey();
    // Last, so that an instruction that names another by its place, and an error that does, mean the same in both forms.
    let mut budgeted = instructions.to_vec();
    budgeted.push(ComputeBudgetInstruction::set_compute_unit_limit(units));
    let legacy = Message::new_with_blockhash(&budgeted, Some(&payer), &blockhash);
    let message = if 1 + 64 * by.len() + legacy.serialize().len() <= LEGACY_BYTES {
        VersionedMessage::Legacy(legacy)
    } else {
        let config = v1::TransactionConfig::empty().with_compute_unit_limit(units).with_loaded_accounts_data_size_limit(64 << 20);
        VersionedMessage::V1(v1::Message::try_compile_with_config(&payer, instructions, blockhash, config).map_err(|e| format!("{e:?}"))?)
    };
    VersionedTransaction::try_new(message, by).map_err(|e| format!("signing: {e:?}"))
}

/// The hashes an item of a run makes, by its tag.
fn item_hashes(item: &[u8]) -> usize {
    match item.first() {
        Some(&ledger_run::DEPOSIT) => 71,
        Some(&(ledger_run::CREDIT | ledger_run::REFUND | ledger_run::CREATE)) => 76,
        Some(&(ledger_run::REGISTER | ledger_run::END)) => 64,
        Some(&(ledger_run::BEGIN | ledger_run::EXIT)) => 4,
        Some(&ledger_run::LEG) => 83,
        Some(&ledger_run::PAIRS) => 3 * item.get(1).copied().unwrap_or(0) as usize,
        Some(&ledger_run::KEY_PATH) => 10,
        _ => 1,
    }
}

/// `items` in as few transactions' data as they fit, in order.
fn pack_items(items: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let (mut out, mut data, mut units) = (Vec::new(), Vec::new(), 0);
    for item in items {
        let cost = item_hashes(item) * HASH_UNITS;
        if !data.is_empty() && (data.len() + item.len() > CHUNK || units + cost > ITEM_UNITS) {
            out.push(std::mem::take(&mut data));
            units = 0;
        }
        data.extend(item);
        units += cost;
    }
    if !data.is_empty() {
        out.push(data);
    }
    out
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

/// The calls a [`VaultClient`] makes: [`HttpRpc`] sends them to a cluster, and `LiteSvmRpc` answers them in this process.
pub trait L1Rpc: Send + Sync {
    /// Accounts as they are in one slot.
    fn accounts(&self, keys: &[Pubkey]) -> Result<Vec<Option<L1Account>>, String>;
    /// The first `len` bytes of an account's data.
    fn data_prefix(&self, key: &Pubkey, len: usize) -> Result<Option<Vec<u8>>, String>;
    fn rent_exempt_minimum(&self, len: usize) -> Result<u64, String>;
    fn latest_blockhash(&self) -> Result<Hash, String>;
    /// Send a transaction and wait until it is confirmed: the compute units it took, zero where the cluster does not say.
    fn submit(&self, tx: &VersionedTransaction) -> Result<u64, String>;
}

// --- The driver ---

/// Drives one vault of `solana_squared_sbf.so` through an [`L1Rpc`]. Every action is made of the same transactions whichever that is.
pub struct VaultClient<R> {
    pub rpc: Arc<R>,
    pub program_id: Address,
    pub vault_address: Address,
    mint: Pubkey,
    bond_account: Pubkey,
    operator_tokens: Pubkey,
    finder_tokens: Pubkey,
    /// Pays for transactions and signs the ones anybody may send.
    payer: Option<Arc<Keypair>>,
    /// Signs what only the bonded operator may.
    operator: Option<Arc<Keypair>>,
    /// Keys of proofs sealed by the payer, by digest. Held while one is written, so that it is written once.
    keys: Mutex<BTreeMap<[u8; 32], Pubkey>>,
}

/// L1 over HTTP: `solana-test-validator`, Solana Devnet, `emberdancer` or a [`LiteSvmRpcServer`].
pub type SolanaRpcL1Client = VaultClient<HttpRpc>;

impl<R: L1Rpc> VaultClient<R> {
    /// A driver of the manifest's vault. Without a payer it only observes.
    pub fn new(rpc: Arc<R>, manifest: &NetworkManifest, payer: Option<Arc<Keypair>>, operator: Option<Arc<Keypair>>) -> Result<Self, String> {
        Ok(VaultClient {
            rpc,
            program_id: manifest.program_id()?,
            vault_address: manifest.vault_address()?,
            mint: Pubkey::new_from_array(manifest.dregg_mint()?),
            bond_account: Pubkey::new_from_array(manifest.bond_account()?),
            operator_tokens: Pubkey::new_from_array(manifest.operator_tokens()?),
            finder_tokens: Pubkey::new_from_array(manifest.finder_tokens()?),
            payer,
            operator,
            keys: Mutex::new(BTreeMap::new()),
        })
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

    fn vault(&self) -> Pubkey {
        Pubkey::new_from_array(self.vault_address)
    }

    fn pda(&self, seeds: &[&[u8]]) -> Pubkey {
        Pubkey::find_program_address(seeds, &self.program()).0
    }

    fn record(&self, seed: &[u8; 8], n: u64) -> Pubkey {
        self.pda(&[seed, &self.vault_address, &n.to_le_bytes()])
    }

    fn conviction(&self, operator: &Address) -> Pubkey {
        self.pda(&[vault::CONVICTED_SEED, &self.vault_address, operator])
    }

    fn ix(&self, accounts: Vec<AccountMeta>, data: Vec<u8>) -> Instruction {
        Instruction { program_id: self.program(), accounts, data }
    }

    fn send(&self, instructions: &[Instruction], by: &[&Keypair], units: u32) -> Result<u64, String> {
        self.rpc.submit(&signed_tx(instructions, by, units, self.rpc.latest_blockhash()?)?)
    }

    fn account(&self, key: &Pubkey) -> Result<Option<L1Account>, String> {
        Ok(self.rpc.accounts(std::slice::from_ref(key))?.pop().flatten())
    }

    fn vault_data(&self) -> Result<Vec<u8>, String> {
        self.of_vault(self.account(&self.vault())?)
    }

    /// The vault's bytes, of an account that is a vault.
    fn of_vault(&self, a: Option<L1Account>) -> Result<Vec<u8>, String> {
        let a = a.ok_or_else(|| format!("no vault at {} on this L1", self.vault()))?;
        if a.owner != self.program_id || a.data.len() != vault::VAULT_LEN || a.data[..8] != vault::VAULT_SEED[..] {
            return Err(format!("the account at {} is not a vault of {}", self.vault(), self.program()));
        }
        Ok(a.data)
    }

    /// Open the manifest's vault in its genesis state, seat the operator on its least bond, and let the accounts of the manifest's programs cross
    /// where the committee vouches for the ledger. The token accounts and the programs are there already.
    pub fn open_and_bond(&self, manifest: &NetworkManifest, authority: &Keypair) -> Result<u64, String> {
        let namespace = manifest.namespace()?;
        if vault_address(&self.program_id, &authority.pubkey().to_bytes(), &namespace) != self.vault_address {
            return Err("the manifest's vault is not the one this authority opens under this namespace".into());
        }
        let operator = self.operator()?;
        if operator.pubkey().to_bytes() != manifest.operator_pubkey()? {
            return Err("the operator's key is not the manifest's".into());
        }
        let (execution, genesis) = (execution_name(manifest)?, manifest.genesis_ledger()?.commitment());
        // The ledger is a step ledger, whoever vouches for it, so the vault can end without its committee.
        // An entry of the queue may wait as long as the operator may take over a batch: then no batch settles without it.
        let numbers = [manifest.lease_slots, manifest.unbond_slots, manifest.min_bond, manifest.wind_slots].map(u64::to_le_bytes).concat();
        let data = [&[vault::OPEN][..], &namespace, self.mint.as_ref(), &genesis, &manifest.handoff()?.body(), &numbers, &execution, &manifest.lease_slots.to_le_bytes()].concat();
        let accounts = vec![signer(authority), rw(self.vault()), ro(self.bond_account), ro(SYSTEM)];
        let opened = self.send(&[self.ix(accounts, data)], &[authority], CALL_UNITS).map_err(|e| format!("opening the vault: {e}"))?;
        let data = [&[vault::BOND][..], &manifest.min_bond.to_le_bytes()].concat();
        let convicted = self.conviction(&operator.pubkey().to_bytes());
        let accounts = vec![signer(operator), rw(self.vault()), rw(self.operator_tokens), rw(self.bond_account), ro(TOKEN), ro(convicted)];
        let bonded = self.send(&[self.ix(accounts, data)], &[operator], CALL_UNITS).map_err(|e| format!("bonding the operator: {e}"))?;
        let mut units = opened + bonded;
        if execution == [0; 32] {
            for p in &manifest.programs {
                let address = crate::config::decode_hex_exact("programs.address_hex", &p.address_hex)?;
                units += self.let_cross(&address, authority).map_err(|e| format!("the accounts of {}: {e}", p.address_hex))?;
            }
        }
        Ok(units)
    }

    fn settle(&self, h: &Header, cert: &Certificate, as_operator: bool, shown: Option<Pubkey>) -> Result<u64, String> {
        let by = if as_operator { self.operator()? } else { self.payer()? };
        let v = self.vault_data()?;
        let quorum = Handoff::from_body(self.vault_address, &bytes_at(&v, vault::V_COMMITTEE)?).quorum as usize;
        let signatures = signatures_of(cert, &cert_message(&h.digest(&HostKeccak256)), quorum)?;
        let data = [&[vault::SETTLE][..], &h.to_bytes(), &[0], cert.members.as_flattened()].concat();
        let last = if h.inbox == 0 { SYSTEM } else { self.record(vault::DEPOSIT_SEED, h.inbox - 1) };
        let batch = self.record(vault::BATCH_SEED, h.seq);
        let mut accounts = vec![signer(by), rw(self.vault()), rw(batch), ro(last), ro(self.record(vault::DEPOSIT_SEED, h.inbox)), ro(SYSVAR_INSTRUCTIONS), ro(SYSTEM)];
        accounts.extend(shown.map(ro));
        let units = self.send(&[signatures, self.ix(accounts, data)], &[by], CALL_UNITS)?;
        // The batch is settled whether the records of its deposits go or not.
        Ok(units + self.close_deposits(u64_at(&v, vault::V_INBOX)?..h.inbox).unwrap_or(0))
    }

    /// Close the records of deposits that batches took in: their rent goes back to who paid it. One that is gone already is passed over.
    fn close_deposits(&self, taken: std::ops::Range<u64>) -> Result<u64, String> {
        let (taken, mut units): (Vec<u64>, u64) = (taken.collect(), 0);
        for some in taken.chunks(CLOSED_AT_ONCE) {
            let records: Vec<Pubkey> = some.iter().map(|i| self.record(vault::DEPOSIT_SEED, *i)).collect();
            let mut closing = Vec::new();
            for (record, held) in records.iter().zip(self.rpc.accounts(&records)?) {
                let Some(held) = held.filter(|r| r.owner == self.program_id && r.data.len() >= vault::DEPOSIT_LEN) else { continue };
                let payer = Pubkey::new_from_array(bytes_at(&held.data, vault::D_PAYER)?);
                closing.push(self.ix(vec![ro(self.vault()), rw(*record), rw(payer)], vec![vault::DEPOSIT_CLOSE]));
            }
            if !closing.is_empty() {
                units += self.send(&closing, &[self.payer()?], HEAVY_UNITS)?;
            }
        }
        Ok(units)
    }

    /// The account of the sealed key, or rows of circuits, `vk_words`, written and frozen unless it is there. A key half written by a client that stopped is
    /// written to its end.
    fn seal_key(&self, vk_words: &[u64]) -> Result<Pubkey, String> {
        let payer = self.payer()?;
        let (payload, digest) = (sealed(vk_words), sealed_key_digest(vk_words));
        let mut keys = self.keys.lock().map_err(|_| "a thread stopped while it sealed a key")?;
        if let Some(k) = keys.get(&digest) {
            return Ok(*k);
        }
        let account = self.pda(&[wire::VK_SEED, payer.pubkey().as_ref(), &digest]);
        let head = self.rpc.data_prefix(&account, wire::VK_HEADER_BYTES)?.filter(|h| !h.is_empty());
        let mut written = 0;
        match &head {
            Some(h) if h.get(wire::VK_PHASE) == Some(&wire::PHASE_FROZEN) => {
                keys.insert(digest, account);
                return Ok(account);
            }
            Some(h) => written = u32::from_le_bytes(bytes_at(h, wire::VK_WRITTEN)?) as usize,
            None => {
                self.begin_bytes(account, &digest, payload.len())?;
            }
        }
        self.write_bytes(account, &payload, written)?;
        self.send(&[self.ix(vec![signer(payer), rw(account)], vec![wire::OP_FREEZE_VK])], &[payer], HEAVY_UNITS)?;
        keys.insert(digest, account);
        Ok(account)
    }

    /// Make the account of a check of `proof_words` and begin it.
    fn open_check(&self, vk: Pubkey, vk_words: &[u64], proof_words: &[u64]) -> Result<(Pubkey, u64), String> {
        let (payer, new) = (self.payer()?, Keypair::new());
        let space = 8 * (machine::state_words(vk_words).ok_or("the words are not a proof's key")? + proof_words.len());
        let rent = self.rpc.rent_exempt_minimum(space)?;
        let make = solana_system_interface::instruction::create_account(&payer.pubkey(), &new.pubkey(), rent, space as u64, &self.program());
        let open = self.ix(vec![signer(payer), ro(vk), rw(new.pubkey())], vec![vault::CHECK_OPEN]);
        let units = self.send(&[make, open], &[payer, &new], CALL_UNITS)?;
        Ok((new.pubkey(), units))
    }

    /// Write the proof and check it, call by call, then tell what its batch took in and paid.
    fn run_check(
        &self, check: Pubkey, [vk, book]: [Pubkey; 2], vk_words: &[u64], proof_words: &[u64], deposits: &[Crossing], exits: &[Crossing],
    ) -> Result<u64, String> {
        let payer = self.payer()?;
        // The words before are the key's, and the check takes them from it.
        let from = 8 * machine::written_from(vk_words);
        let bytes = machine::bytes(proof_words).get(from..).ok_or("a proof shorter than its header")?;
        let mut rest = bytes.chunks(CHUNK).enumerate().map(|(i, c)| (from + i * CHUNK, c));
        let (mut units, mut cranks) = (0, 0);
        loop {
            let head = self.rpc.data_prefix(&check, 8 * machine::c::LEN)?.ok_or("the check's account is gone")?;
            if u64_at(&head, 8 * machine::c::PHASE)? == machine::DONE {
                break;
            }
            let more = rest.next();
            if more.is_none() {
                cranks += 1;
                if cranks > MAX_CRANKS {
                    return Err(format!("the check of the proof is not done after {MAX_CRANKS} calls"));
                }
            }
            let there = more.map_or(proof_words.len(), |(at, c)| (at + c.len()) / 8);
            let write = more.map(|(at, c)| {
                let data = [&[vault::CHECK_WRITE][..], &(at as u32).to_le_bytes(), c].concat();
                self.ix(vec![signer(payer), rw(check)], data)
            });
            let data = [&[vault::CHECK_CRANK][..], &CRANK_UNITS.to_le_bytes(), &(there as u32).to_le_bytes()].concat();
            let crank = self.ix(vec![signer(payer), ro(vk), ro(book), rw(check)], data);
            units += self.send(&write.into_iter().chain([crank]).collect::<Vec<_>>(), &[payer], CRANK_UNITS)?;
        }
        let accounts = vec![signer(payer), ro(self.vault()), rw(check)];
        for (kind, list) in [(settle::DEPOSIT, deposits), (settle::EXIT, exits)] {
            // The first call names the vault's batch, so a batch of no flows has one too.
            let parts: Vec<&[Crossing]> = if list.is_empty() { vec![list] } else { list.chunks(FLOWS).collect() };
            for part in parts {
                let flows = part.iter().flat_map(Crossing::to_bytes);
                let data = [vault::CHECK_FLOWS, kind].into_iter().chain(flows).collect();
                units += self.send(&[self.ix(accounts.clone(), data)], &[payer], HEAVY_UNITS)?;
            }
        }
        let data = [&[vault::CHECK_SETTLE][..], &sealed_key_digest(vk_words)].concat();
        Ok(units + self.send(&[self.ix(accounts, data)], &[payer], CALL_UNITS)?)
    }

    /// Close an account of the payer's work, a check or a run, for its rent.
    fn close(&self, op: u8, account: Pubkey) -> Result<u64, String> {
        let payer = self.payer()?;
        self.send(&[self.ix(vec![signer(payer), rw(account)], vec![op])], &[payer], CALL_UNITS)
    }

    fn land(&self, header: &Header, exits: &[Exit], index: usize, owner: &Address, data: &[u8]) -> Result<u64, String> {
        let payer = self.payer()?;
        let exit = exits.get(index).ok_or("no exit of that number")?;
        if exits.len() > vault::MAX_EXITS {
            return Err("more exits than a batch has".into());
        }
        // The exit is to the account's address, or, given back, to its shell, which has that.
        let (key, shell) = match exit.kind {
            ledger_run::ACCOUNT => (Pubkey::new_from_array(exit.recipient), self.pda(&[crossing::SHELL_SEED, &exit.recipient])),
            _ => {
                let shell = Pubkey::new_from_array(exit.recipient);
                let held = self.rpc.data_prefix(&shell, crossing::S_OWNER)?.filter(|s| s.starts_with(crossing::SHELL_SEED)).ok_or("an exit that is no account")?;
                (Pubkey::new_from_array(bytes_at(&held, crossing::S_KEY)?), shell)
            }
        };
        let batch = self.record(vault::BATCH_SEED, header.seq);
        let record = self.rpc.data_prefix(&batch, vault::BATCH_LEN)?.ok_or("the batch is not settled, or all it pays is claimed")?;
        let paid = Pubkey::new_from_array(bytes_at(&record, vault::B_PAYER)?);
        let send = |from: Pubkey, brings: Vec<u8>| {
            // The record that the accounts of its owner cross, which one made below needs.
            let mover = self.pda(&[crossing::MOVER_SEED, &self.vault_address, owner]);
            let accounts = vec![signer(payer), rw(self.vault()), rw(batch), rw(paid), rw(key), rw(shell), ro(SYSTEM), ro(from), ro(mover)];
            let data = [&[crossing::LAND][..], &claim_data(header, exits, index), &brings].concat();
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
        let place = u32::from_le_bytes(key[..4].try_into().expect("4 bytes"));
        let paid = self.pda(&[vault::ESCAPE_SEED, &self.vault_address, &(place >> vault::ESCAPE_BITS).to_le_bytes()]);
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

    /// Call `f` with an account that has `data` after a header, for a call that has no room for it ([`brought_from`]). The payer has its rent back.
    fn with_written(&self, data: &[u8], f: impl FnOnce(Pubkey) -> Result<u64, String>) -> Result<u64, String> {
        let digest = HostKeccak256.keccak256(data);
        let held = self.pda(&[wire::VK_SEED, self.payer()?.pubkey().as_ref(), &digest]);
        let mut units = 0;
        let written = match self.rpc.data_prefix(&held, wire::VK_HEADER_BYTES)?.filter(|h| !h.is_empty()) {
            Some(h) => u32::from_le_bytes(bytes_at(&h, wire::VK_WRITTEN)?) as usize,
            None => {
                units += self.begin_bytes(held, &digest, data.len())?;
                0
            }
        };
        units += self.write_bytes(held, data, written)?;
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

    /// Write `bytes` into it from `written` on.
    fn write_bytes(&self, account: Pubkey, bytes: &[u8], mut written: usize) -> Result<u64, String> {
        let (payer, mut units) = (self.payer()?, 0);
        for chunk in bytes.get(written..).ok_or("bytes that end before what is written")?.chunks(CHUNK) {
            let data = [&[wire::OP_WRITE_VK][..], &(written as u32).to_le_bytes(), chunk].concat();
            units += self.send(&[self.ix(vec![signer(payer), rw(account)], data)], &[payer], CALL_UNITS)?;
            written += chunk.len();
        }
        Ok(units)
    }

    fn close_bytes(&self, account: Pubkey) -> Result<u64, String> {
        let payer = self.payer()?;
        self.send(&[self.ix(vec![signer(payer), rw(account)], vec![wire::OP_CLOSE_VK])], &[payer], CALL_UNITS)
    }

    /// Let the accounts of `program` cross to the vault (`crossing::MOVER`): that its ledger has the program is the word of whoever opened it.
    fn let_cross(&self, program: &Address, authority: &Keypair) -> Result<u64, String> {
        let program = Pubkey::new_from_array(*program);
        let loader = self.account(&program)?.ok_or_else(|| format!("no program at {program} on this L1"))?.owner;
        let code = Pubkey::find_program_address(&[program.as_ref()], &Pubkey::new_from_array(loader)).0;
        let record = self.pda(&[crossing::MOVER_SEED, &self.vault_address, program.as_ref()]);
        let accounts = vec![signer(authority), ro(self.vault()), ro(SYSTEM), ro(SYSTEM), ro(program), ro(code), rw(record), ro(SYSTEM)];
        self.send(&[self.ix(accounts, vec![crossing::MOVER])], &[authority], CALL_UNITS)
    }

    fn run_address(&self, salt: u64) -> Result<Pubkey, String> {
        Ok(self.pda(&[RUN_SEED, &self.vault_address, self.payer()?.pubkey().as_ref(), &salt.to_le_bytes()]))
    }

    fn add_items(&self, run: Pubkey, items: &[u8]) -> Result<u64, String> {
        let payer = self.payer()?;
        let data = [&[vault::RUN_ITEMS][..], items].concat();
        self.send(&[self.ix(vec![signer(payer), rw(run)], data)], &[payer], HEAVY_UNITS)
    }

    fn settle_run(&self, h: &Header, cert: &Certificate, as_operator: bool, opening: &[u8], items: &[Vec<u8>]) -> Result<u64, String> {
        let (payer, run) = (self.payer()?, self.run_address(h.seq)?);
        let mut units = 0;
        // A run this payer began and did not finish.
        if self.account(&run)?.is_some_and(|a| a.owner == self.program_id) {
            units += self.close(vault::RUN_CLOSE, run)?;
        }
        let data = [&[vault::RUN_OPEN][..], &h.seq.to_le_bytes(), opening].concat();
        let accounts = vec![signer(payer), ro(self.vault()), rw(run), ro(SYSTEM)];
        units += self.send(&[self.ix(accounts, data)], &[payer], CALL_UNITS)?;
        let settled = (|| {
            for data in pack_items(items) {
                units += self.add_items(run, &data)?;
            }
            self.settle(h, cert, as_operator, Some(run))
        })();
        // The rent comes back whether or not the batch settled; that it did not is the error to report.
        let closed = self.close(vault::RUN_CLOSE, run).unwrap_or(0);
        Ok(settled? + units + closed)
    }

    fn slash_accounts(&self) -> Vec<AccountMeta> {
        vec![rw(self.vault()), rw(self.bond_account), rw(self.mint), rw(self.finder_tokens), ro(TOKEN)]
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
        let keys = [self.vault(), SYSVAR_CLOCK, self.mint, self.bond_account, self.finder_tokens];
        let mut read = self.rpc.accounts(&keys)?.into_iter();
        let mut next = || read.next().flatten();
        let (vault_account, clock, mint, bond, finder) = (next(), next(), next(), next(), next());
        let vault_lamports = vault_account.as_ref().map_or(0, |a| a.lamports);
        let v = self.of_vault(vault_account)?;
        let slot = u64_at(&clock.ok_or("no clock on this L1")?.data, 0)?;
        let word = |at| u64_at(&v, at);
        let (bonded, unbonding) = (word(vault::V_BONDED)?, word(vault::V_UNBONDING)?);
        let held = u64_at(&bond.ok_or("no bond account on this L1")?.data, 64)?;
        if held < bonded.saturating_add(unbonding) {
            return Err(format!("the bond account holds {held} $DREGG and the vault counts {bonded} bonded and {unbonding} unbonding"));
        }
        let frozen = v[vault::V_FROZEN] == 1;
        // The entries that are accounts, whose bytes are in their shells.
        let mut shells: Vec<(usize, Pubkey, Vec<u8>)> = Vec::new();
        let (inbox, total) = (word(vault::V_INBOX)?, word(vault::V_DEPOSITS)?);
        let mut pending_deposits = Vec::new();
        let waiting: Vec<u64> = (inbox..total).collect();
        for some in waiting.chunks(MOST_ACCOUNTS) {
            let records: Vec<Pubkey> = some.iter().map(|i| self.record(vault::DEPOSIT_SEED, *i)).collect();
            for (index, r) in some.iter().zip(self.rpc.accounts(&records)?) {
                let r = match r {
                    Some(r) if r.owner == self.program_id && r.data.len() >= vault::DEPOSIT_LEN => r.data,
                    // Given back already.
                    _ if frozen => continue,
                    _ => return Err(format!("deposit {index} has no record")),
                };
                let (kind, back) = (u64_at(&r, vault::D_KIND)?, bytes_at(&r, vault::D_BACK)?);
                if kind == ledger_run::ACCOUNT {
                    shells.push((pending_deposits.len(), Pubkey::new_from_array(back), r[vault::DEPOSIT_LEN..].to_vec()));
                }
                pending_deposits.push(L1DepositWire {
                    index: *index,
                    asset: NATIVE,
                    amount: u64_at(&r, vault::D_AMOUNT)?,
                    to_hex: hex::encode(bytes_at::<50>(&r, vault::D_TO)?),
                    back_pubkey: back,
                    kind,
                    brings_hex: hex::encode(&r[vault::DEPOSIT_LEN..]),
                });
            }
        }
        for some in shells.chunks(MOST_ACCOUNTS) {
            let keys: Vec<Pubkey> = some.iter().map(|s| s.1).collect();
            for ((at, key, digest), shell) in some.iter().zip(self.rpc.accounts(&keys)?) {
                let shell = shell.filter(|s| s.owner == self.program_id && s.data.len() >= crossing::S_DATA);
                let d = &mut pending_deposits[*at];
                if let Some(s) = shell {
                    d.brings_hex = hex::encode([&s.data[crossing::S_OWNER..crossing::S_PAYER], &s.data[crossing::S_DATA..]].concat());
                }
                // Another account than the entry's is there when the vault moved on since its records were read.
                if d.to_entry()?.of.what != dsig_solana_wire::claim_run::dg(digest) {
                    return Err(format!("deposit {}: its account is no longer in its shell {key}", d.index));
                }
            }
        }
        Ok(L1VaultSnapshot {
            slot,
            vault_lamports,
            rent_exempt_minimum: self.rpc.rent_exempt_minimum(vault::VAULT_LEN)?,
            seated: v[vault::V_SEATED] == 1,
            operator: bytes_at(&v, vault::V_OPERATOR)?,
            roster: BridgeHandoffWire::from_handoff(&Handoff::from_body(self.vault_address, &bytes_at(&v, vault::V_COMMITTEE)?)),
            state: v[vault::V_STATE..vault::V_LAST_BATCH].to_vec(),
            last_batch: bytes_at(&v, vault::V_LAST_BATCH)?,
            seq: word(vault::V_SEQ)?,
            deposits_total_count: total,
            inbox,
            inbox_chain: bytes_at(&v, vault::V_INBOX_CHAIN)?,
            lease_slots: word(vault::V_LEASE_SLOTS)?,
            deadline: word(vault::V_DEADLINE)?,
            late: v[vault::V_LATE] == 1,
            min_bond: word(vault::V_MIN_BOND)?,
            bonded,
            unbonding,
            release_slot: word(vault::V_RELEASE_SLOT)?,
            wind_slots: word(vault::V_WIND_SLOTS)?,
            last_settled_slot: word(vault::V_SETTLED)?,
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
        let back = refund_to.map_or_else(Vec::new, |k| k.to_vec());
        let data = [&[vault::DEPOSIT][..], &amount.to_le_bytes(), to, &back].concat();
        let mut index = u64_at(&self.vault_data()?, vault::V_DEPOSITS)?;
        loop {
            let accounts = vec![signer(payer), rw(self.vault()), rw(self.record(vault::DEPOSIT_SEED, index)), ro(SYSTEM)];
            match self.send(&[self.ix(accounts, data.clone())], &[payer], CALL_UNITS) {
                Ok(units) => return Ok(units),
                Err(e) => {
                    // Another deposit took the number. It is tried at the next one, and an error at an unchanged number is the deposit's.
                    let now = u64_at(&self.vault_data()?, vault::V_DEPOSITS)?;
                    if now == index {
                        return Err(e);
                    }
                    index = now;
                }
            }
        }
    }

    fn execute_action(&self, action: &L1Action) -> Result<u64, String> {
        match action {
            L1Action::SettleBatch { header, cert, as_operator, check_account } => {
                self.settle(header, cert, *as_operator, check_account.map(Pubkey::new_from_array))
            }
            L1Action::SettleTrustlessProof { header, cert, as_operator, vk_words, book_words, proof_words, deposits, exits } => {
                let (vk, book) = (self.seal_key(vk_words)?, self.seal_key(book_words)?);
                let (check, opened) = self.open_check(vk, vk_words, proof_words)?;
                let settled = self
                    .run_check(check, [vk, book], vk_words, proof_words, deposits, exits)
                    .and_then(|n| Ok(n + self.settle(header, cert, *as_operator, Some(check))?));
                // As for a run: the rent comes back either way.
                let closed = self.close(vault::CHECK_CLOSE, check).unwrap_or(0);
                Ok(settled? + opened + closed)
            }
            L1Action::SettleLedgerRun { header, cert, as_operator, opening, items } => {
                self.settle_run(header, cert, *as_operator, opening, items)
            }
            L1Action::ClaimExit { header, exits, index } => {
                let payer = self.payer()?;
                let exit = exits.get(*index).ok_or("no exit of that number")?;
                if exits.len() > vault::MAX_EXITS {
                    return Err("more exits than a batch has".into());
                }
                let data = [&[vault::CLAIM][..], &claim_data(header, exits, *index)].concat();
                // One addressed to the batch's settler is paid to the key that the batch's record has.
                let record = self.record(vault::BATCH_SEED, header.seq);
                let batch = self.rpc.data_prefix(&record, vault::BATCH_LEN)?.ok_or("the batch is not settled, or all it pays is claimed")?;
                let to = vault::paid_to(batch.as_slice().try_into().map_err(|_| "not a batch's record")?, &exit.recipient);
                let (recipient, paid) = (Pubkey::new_from_array(to), Pubkey::new_from_array(bytes_at(&batch, vault::B_PAYER)?));
                let accounts = vec![rw(self.vault()), rw(record), rw(recipient), rw(paid)];
                // An account that would be left with less than its rent is refused: the payer makes up what is missing.
                let (rent, has) = (self.rpc.rent_exempt_minimum(0)?, self.balance(&to)?);
                let missing = rent.saturating_sub(has.saturating_add(exit.amount));
                let top_up = (missing > 0).then(|| solana_system_interface::instruction::transfer(&payer.pubkey(), &recipient, missing));
                let all: Vec<Instruction> = top_up.into_iter().chain([self.ix(accounts, data)]).collect();
                self.send(&all, &[payer], CALL_UNITS)
            }
            L1Action::LandAccount { header, exits, index, owner, data } => self.land(header, exits, *index, owner, data),
            L1Action::LandEscaped { account, escape_data, owner, data } => self.land_escaped(account, escape_data, owner, data),
            L1Action::SlashEquivocation { evidence } => {
                let payer = self.payer()?;
                let operator: Address = bytes_at(&self.vault_data()?, vault::V_OPERATOR)?;
                let signed = evidence.map(|(p, s)| (operator, s, p.to_bytes().to_vec()));
                let mut accounts = self.slash_accounts();
                accounts.extend([ro(SYSVAR_INSTRUCTIONS), signer(payer), rw(self.conviction(&operator)), ro(SYSTEM)]);
                self.send(&[ed25519_ix(&signed)?, self.ix(accounts, vec![vault::SLASH_EQUIVOCATION, 0])], &[payer], CALL_UNITS)
            }
            L1Action::SlashLease => self.send(&[self.ix(self.slash_accounts(), vec![vault::SLASH_LEASE])], &[self.payer()?], CALL_UNITS),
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
            L1Action::EscapeAccount { place, recipient, escape_data, ed25519_consent, onetime_consent_run } => {
                let payer = self.payer()?;
                let chunk = place >> vault::ESCAPE_BITS;
                let paid = self.pda(&[vault::ESCAPE_SEED, &self.vault_address, &chunk.to_le_bytes()]);
                let mut accounts = vec![signer(payer), rw(self.vault()), rw(paid), rw(Pubkey::new_from_array(*recipient)), ro(SYSTEM)];
                accounts.extend(onetime_consent_run.map(|r| ro(Pubkey::new_from_array(r))));
                let mut data = [&[vault::ESCAPE][..], escape_data].concat();
                let mut all = Vec::new();
                if let Some((signed, desc)) = ed25519_consent {
                    accounts.push(ro(SYSVAR_INSTRUCTIONS));
                    if escape_data.first() == Some(&wind_out::TREASURY) {
                        accounts.push(rw(self.pda(&[vault::TREASURY_SEED, &self.vault_address, &place.to_le_bytes()])));
                    }
                    data.push(0);
                    data.extend(desc);
                    all.push(ed25519_ix(std::slice::from_ref(signed))?);
                }
                all.push(self.ix(accounts, data));
                self.send(&all, &[payer], HEAVY_UNITS)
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

    fn record_onetime_escape_consent(&self, salt: u64, account_key: &Root, keys: &Keys, recipient: Address) -> Result<Address, String> {
        let (payer, run) = (self.payer()?, self.run_address(salt)?);
        let message = wind_out::consent(&self.vault_address, account_key, &recipient);
        let signature = keys.sign(ledger_run::LAST_KEY, &message).ok_or("the account's one-time keys have no last one")?;
        let data = [&[vault::ESCAPE_CONSENT][..], &salt.to_le_bytes(), &le(account_key), &le(&keys.vk()), &recipient].concat();
        self.send(&[self.ix(vec![signer(payer), ro(self.vault()), rw(run), ro(SYSTEM)], data)], &[payer], CALL_UNITS)?;
        for some in signature.pairs.chunks(CONSENT_PAIRS) {
            let words: Vec<u64> = some.iter().flat_map(|(x, y)| [*x, *y].concat()).collect();
            self.add_items(run, &[&[ledger_run::PAIRS, some.len() as u8][..], &le(&words)].concat())?;
        }
        self.add_items(run, &[&[ledger_run::KEY_PATH][..], &le(signature.path.as_flattened())].concat())?;
        Ok(run.to_bytes())
    }

    fn balance(&self, pubkey: &Address) -> Result<u64, String> {
        Ok(self.account(&Pubkey::new_from_array(*pubkey))?.map_or(0, |a| a.lamports))
    }
}

// --- A cluster over HTTP ---

/// How long a transaction may take to be confirmed: past that its blockhash is too old for it to land.
const CONFIRM_WITHIN: Duration = Duration::from_secs(90);

/// Solana's JSON-RPC over HTTP.
pub struct HttpRpc {
    pub rpc_url: String,
    agent: ureq::Agent,
    id: AtomicU64,
}

impl HttpRpc {
    pub fn new(rpc_url: impl Into<String>) -> Self {
        let agent = ureq::AgentBuilder::new().timeout(Duration::from_secs(30)).build();
        HttpRpc { rpc_url: rpc_url.into(), agent, id: AtomicU64::new(1) }
    }

    /// One call: its result, or the cluster's error. A call the cluster did not answer, or had no room for, is made again.
    pub fn call(&self, method: &str, params: Value) -> Result<Value, String> {
        let id = self.id.fetch_add(1, Ordering::Relaxed);
        let body = json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params });
        let mut wait = Duration::from_millis(100);
        for left in (0..5).rev() {
            let why = match self.agent.post(&self.rpc_url).send_json(&body) {
                Ok(r) => {
                    let mut reply: Value = r.into_json().map_err(|e| format!("{method}: not a JSON reply: {e}"))?;
                    if let Some(e) = reply.get("error").filter(|e| !e.is_null()) {
                        let text = e["message"].as_str().map_or_else(|| e.to_string(), str::to_owned);
                        return Err(format!("{method}: {text} ({})", e["code"]));
                    }
                    return reply.get_mut("result").map(Value::take).ok_or_else(|| format!("{method}: a reply without a result"));
                }
                Err(ureq::Error::Status(code, _)) if code == 429 || code >= 500 => format!("HTTP {code}"),
                Err(ureq::Error::Status(code, _)) => return Err(format!("{method}: HTTP {code}")),
                Err(ureq::Error::Transport(t)) => t.to_string(),
            };
            if left == 0 {
                return Err(format!("{method}: {why}"));
            }
            std::thread::sleep(wait);
            wait *= 2;
        }
        unreachable!("the last call returns")
    }

    /// Wait until the transaction `signature` is confirmed, or say how it failed.
    fn confirm(&self, signature: &str) -> Result<(), String> {
        let (begun, mut wait) = (Instant::now(), Duration::from_millis(5));
        loop {
            let r = self.call("getSignatureStatuses", json!([[signature]]))?;
            let s = &r["value"][0];
            if !s["err"].is_null() {
                return Err(format!("transaction {signature}: {}", s["err"]));
            }
            if matches!(s["confirmationStatus"].as_str(), Some("confirmed" | "finalized")) {
                return Ok(());
            }
            if begun.elapsed() > CONFIRM_WITHIN {
                return Err(format!("transaction {signature} was not confirmed within {CONFIRM_WITHIN:?}"));
            }
            std::thread::sleep(wait);
            wait = (wait * 2).min(Duration::from_millis(500));
        }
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
        let names: Vec<String> = keys.iter().map(|k| k.to_string()).collect();
        let r = self.call("getMultipleAccounts", json!([names, { "encoding": "base64", "commitment": "confirmed" }]))?;
        let list = r["value"].as_array().filter(|l| l.len() == keys.len()).ok_or("getMultipleAccounts: not an account for each key")?;
        list.iter().map(Self::account_of).collect()
    }

    fn data_prefix(&self, key: &Pubkey, len: usize) -> Result<Option<Vec<u8>>, String> {
        let config = json!({ "encoding": "base64", "commitment": "confirmed", "dataSlice": { "offset": 0, "length": len } });
        let r = self.call("getAccountInfo", json!([key.to_string(), config]))?;
        Ok(Self::account_of(&r["value"])?.map(|a| a.data))
    }

    fn rent_exempt_minimum(&self, len: usize) -> Result<u64, String> {
        let r = self.call("getMinimumBalanceForRentExemption", json!([len]))?;
        r.as_u64().ok_or_else(|| "getMinimumBalanceForRentExemption: not a number".into())
    }

    fn latest_blockhash(&self) -> Result<Hash, String> {
        let r = self.call("getLatestBlockhash", json!([{ "commitment": "confirmed" }]))?;
        let bytes = r["value"]["blockhash"].as_str().and_then(|s| bs58::decode(s).into_vec().ok());
        let hash: Option<[u8; 32]> = bytes.and_then(|b| b.try_into().ok());
        hash.map(Hash::new_from_array).ok_or_else(|| "getLatestBlockhash: not a blockhash".into())
    }

    fn submit(&self, tx: &VersionedTransaction) -> Result<u64, String> {
        let signature = tx.signatures.first().ok_or("a transaction nobody signed")?.to_string();
        let body = BASE64.encode(encode_transaction(tx)?);
        match self.call("sendTransaction", json!([body, { "encoding": "base64", "preflightCommitment": "confirmed" }])) {
            Ok(_) => {}
            // It landed when it was sent before, and its reply was lost.
            Err(e) if e.contains("AlreadyProcessed") || e.contains("already been processed") => {}
            Err(e) => return Err(e),
        }
        self.confirm(&signature)?;
        let config = json!({ "encoding": "base64", "commitment": "confirmed", "maxSupportedTransactionVersion": 1 });
        let units = self.call("getTransaction", json!([signature, config])).ok().and_then(|r| r["meta"]["computeUnitsConsumed"].as_u64());
        Ok(units.unwrap_or(0))
    }
}

impl VaultClient<HttpRpc> {
    /// A client of the manifest's cluster. The key files are 32 bytes in hex or the Solana CLI's JSON; without them it only observes.
    pub fn from_manifest(manifest: &NetworkManifest, payer_key_file: Option<&Path>, operator_key_file: Option<&Path>) -> Result<Self, String> {
        let load = |p: Option<&Path>| p.map(|p| load_solana_keypair(p).map(Arc::new)).transpose();
        Self::new(Arc::new(HttpRpc::new(manifest.l1_rpc_url.clone())), manifest, load(payer_key_file)?, load(operator_key_file)?)
    }

    /// Move an embedded L1's clock on: the slot it is at then. A real cluster has no such call.
    pub fn warp_slots_rpc(&self, slots: u64) -> Result<u64, String> {
        self.rpc.call("solanasquared_warpSlots", json!([slots]))?.as_u64().ok_or_else(|| "solanasquared_warpSlots: not a slot".into())
    }

    /// Ask the cluster's faucet for lamports, and wait for them.
    pub fn airdrop_rpc(&self, pubkey: &Address, lamports: u64) -> Result<(), String> {
        let r = self.rpc.call("requestAirdrop", json!([Pubkey::new_from_array(*pubkey).to_string(), lamports]))?;
        self.rpc.confirm(r.as_str().ok_or("requestAirdrop: not a signature")?)
    }
}

// --- L1 in this process ---

#[cfg(feature = "litesvm-backend")]
#[path = "l1_litesvm.rs"]
mod litesvm_backend;
#[cfg(feature = "litesvm-backend")]
pub use litesvm_backend::{InMemoryLiteSvmL1, LiteSvmRpc, LiteSvmRpcServer, RpcServerHandle};

#[cfg(all(test, feature = "litesvm-backend"))]
#[path = "l1_tests.rs"]
mod tests;
