// SPDX-License-Identifier: AGPL-3.0-or-later
//! Solana² custody. The reference slot and the consumed prefix belong to the proof.
//! The two boundary accounts are selected later, immediately before submission.

use super::*;
#[path = "l1_bond_approval.rs"]
mod bond_approval;
#[path = "l1_kept.rs"]
mod retained;
#[path = "l1_stake_epoch.rs"]
pub mod stake_epoch;
use panzk_zkvm::solana_squared::slot_encrypt::{
    L1WindowEpoch, L1WindowKeys, SingleUseTicketColumn, l1_entry_header, l1_window_key_hash,
    l1_window_of_slot, l1_window_payload_overhead, seal_l1_window_ticket,
};
use zeroize::Zeroize as _;

use crate::anchor::{AnchorRoster, QAX_ANCHOR_KIND, SealWire, WitnessSeal};
use dsig_agg::qax::{Kinds, Params};
use std::collections::BTreeSet;
use std::path::PathBuf;
use std::sync::atomic::Ordering;

pub use vault::{ExitV3 as ExitLeaf, VAULT_V3_LEN as VAULT_LEN};
use vault::{INBOX_V3_SEED as INBOX, OUTBOX_V3_SEED as OUTBOX, V3AccountMeta};
pub(super) const TOKEN_2022: Pubkey = Pubkey::from_str_const("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");

fn metas<const N: usize>(a: [V3AccountMeta; N]) -> Vec<AccountMeta> {
    a.map(|m| AccountMeta { pubkey: m.pubkey.into(), is_signer: m.is_signer, is_writable: m.is_writable }).into()
}

/// Entries that are tried, at most, to find one that goes back and freezes the vault.
const FREEZE_TRIES: usize = 16;

fn is_zero<T: Default + PartialEq>(x: &T) -> bool {
    *x == T::default()
}

/// Canonical `SSQWKEY1` wire preimage of [`L1WindowKeys`], matching [`l1_window_key_hash`].
pub fn encode_window_keys(keys: &L1WindowKeys) -> Vec<u8> {
    let mut out = Vec::with_capacity(74 + 32 * keys.roots.len());
    out.extend_from_slice(b"SSQWKEY1");
    out.extend_from_slice(&keys.epoch.to_le_bytes());
    out.extend_from_slice(&u64::from(keys.threshold).to_le_bytes());
    out.extend_from_slice(&(keys.roots.len() as u64).to_le_bytes());
    out.extend_from_slice(&[keys.tickets_log2, keys.slabs_log2]);
    out.extend_from_slice(&u64::from(keys.first_slab).to_le_bytes());
    out.extend_from_slice(&keys.seed);
    for root in &keys.roots {
        out.extend_from_slice(root);
    }
    out
}

/// Decode a canonical `SSQWKEY1` preimage into [`L1WindowKeys`].
pub fn decode_window_keys(key: &[u8]) -> Result<L1WindowKeys, String> {
    if key.len() < 74 || !key.starts_with(b"SSQWKEY1") {
        return Err("invalid SSQWKEY1 window key prefix".into());
    }
    let word = |at: usize| u64::from_le_bytes(key[at..at + 8].try_into().expect("8 bytes"));
    let epoch = word(8);
    let threshold = u32::try_from(word(16)).map_err(|_| "invalid SSQWKEY1 threshold")?;
    let n = word(24);
    if !(4..=2048).contains(&n) || key.len() != 74 + 32 * n as usize {
        return Err("invalid SSQWKEY1 window key length".into());
    }
    let tickets_log2 = key[32];
    let slabs_log2 = key[33];
    let first_slab = u32::try_from(word(34)).map_err(|_| "invalid SSQWKEY1 first_slab")?;
    let seed: Address = key[42..74].try_into().expect("32 bytes");
    let roots = key[74..]
        .chunks_exact(32)
        .map(|r| r.try_into().expect("32 bytes"))
        .collect();
    let keys = L1WindowKeys { seed, epoch, threshold, tickets_log2, slabs_log2, first_slab, roots };
    L1WindowEpoch::new(keys.clone()).map_err(|e| format!("invalid L1WindowKeys: {e:?}"))?;
    Ok(keys)
}

/// Self-verifying clock-window encryption key descriptor committed inside certified batch ZODA payloads
/// and `After` checkpoints, pinned directly against finalized L1 `VaultV3.epoch_enc_key_hash`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum EpochKeyDescriptor {
    /// Timed (`seal_window_log2 in 1..=8`): `L1WindowKeys` (`SSQWKEY1` preimage).
    Windowed {
        vault: Address,
        epoch: u64,
        seal_window_log2: u8,
        seed: Address,
        threshold: u32,
        tickets_log2: u8,
        slabs_log2: u8,
        first_slab: u32,
        roots: Vec<Address>,
    },
}

impl EpochKeyDescriptor {
    pub fn from_window_keys(vault: Address, seal_window_log2: u8, keys: &L1WindowKeys) -> Result<Self, String> {
        if !(1..=vault::MAX_SEAL_WINDOW_LOG2_V3).contains(&seal_window_log2) {
            return Err("windowed epoch descriptor requires seal_window_log2 in 1..=8".into());
        }
        L1WindowEpoch::new(keys.clone()).map_err(|e| format!("invalid L1WindowKeys: {e:?}"))?;
        Ok(Self::Windowed {
            vault,
            epoch: keys.epoch,
            seal_window_log2,
            seed: keys.seed,
            threshold: keys.threshold,
            tickets_log2: keys.tickets_log2,
            slabs_log2: keys.slabs_log2,
            first_slab: keys.first_slab,
            roots: keys.roots.clone(),
        })
    }

    pub fn vault(&self) -> Address {
        match self {
            Self::Windowed { vault, .. } => *vault,
        }
    }

    pub fn epoch(&self) -> u64 {
        match self {
            Self::Windowed { epoch, .. } => *epoch,
        }
    }

    pub fn seal_window_log2(&self) -> u8 {
        match self {
            Self::Windowed { seal_window_log2, .. } => *seal_window_log2,
        }
    }

    pub fn as_window_keys(&self) -> Result<L1WindowKeys, String> {
        match self {
            Self::Windowed { epoch, seal_window_log2, seed, threshold, tickets_log2, slabs_log2, first_slab, roots, .. } => {
                if !(1..=vault::MAX_SEAL_WINDOW_LOG2_V3).contains(seal_window_log2) {
                    return Err("invalid seal_window_log2 in epoch key descriptor".into());
                }
                let keys = L1WindowKeys {
                    seed: *seed,
                    epoch: *epoch,
                    threshold: *threshold,
                    tickets_log2: *tickets_log2,
                    slabs_log2: *slabs_log2,
                    first_slab: *first_slab,
                    roots: roots.clone(),
                };
                L1WindowEpoch::new(keys.clone()).map_err(|e| format!("invalid L1WindowKeys: {e:?}"))?;
                Ok(keys)
            }
        }
    }

    pub fn key_hash(&self) -> Result<Address, String> {
        Ok(l1_window_key_hash(&self.as_window_keys()?))
    }

    /// Authenticate this descriptor directly against finalized L1 vault fields (`VaultV3.epoch_enc_key_hash`).
    pub fn verify_against(&self, vault: &Address, epoch: u64, epoch_enc_key_hash: &Address, seal_window_log2: u8) -> Result<(), String> {
        if self.vault() != *vault || self.epoch() != epoch || self.seal_window_log2() != seal_window_log2 {
            return Err("epoch key descriptor vault, epoch or seal_window_log2 differs from finalized L1".into());
        }
        if self.key_hash()? != *epoch_enc_key_hash {
            return Err("epoch key descriptor hash does not match finalized VaultV3.epoch_enc_key_hash".into());
        }
        Ok(())
    }

    pub fn verify_against_head(&self, vault: &Address, head: &Head) -> Result<(), String> {
        self.verify_against(vault, head.epoch, &head.epoch_key_hash, head.seal_window_log2)
    }
}

/// Serializable consumed inbox record carried in certified batch ZODA payloads, `After` checkpoints,
/// and durable local archives so fresh/restarting seats can replay across `close_consumed` without
/// keeping historical inbox PDAs open forever on Solana L1.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConsumedInboxRecord {
    pub seq: u64,
    pub posted_slot: u64,
    pub mint: Address,
    pub amount: u64,
    pub refund: Address,
    pub recipient: Address,
    pub kind: u32,
    pub decimals: u8,
    pub chain: Address,
    pub payload: Vec<u8>,
}

impl ConsumedInboxRecord {
    pub fn from_record(r: &Record) -> Self {
        Self {
            seq: r.seq,
            posted_slot: r.posted_slot,
            mint: r.mint,
            amount: r.amount,
            refund: r.refund,
            recipient: r.recipient,
            kind: r.kind as u32,
            decimals: r.decimals,
            chain: r.chain,
            payload: r.payload.clone(),
        }
    }

    pub fn to_record(&self) -> Result<Record, String> {
        if self.payload.len() > vault::MAX_INBOX_V3_PAYLOAD {
            return Err("oversized consumed inbox payload".into());
        }
        let kind = match self.kind {
            vault::INBOX_KIND_DEPOSIT => Kind::Deposit,
            vault::INBOX_KIND_FORCED_PUBLIC_TX => Kind::Public,
            vault::INBOX_KIND_FORCED_FLOW_ORDER => Kind::FlowOrder,
            vault::INBOX_KIND_FORCED_EPOCH_ENVELOPE => Kind::EpochEnvelope,
            _ => return Err("unknown consumed inbox kind".into()),
        };
        Ok(Record {
            seq: self.seq,
            posted_slot: self.posted_slot,
            mint: self.mint,
            amount: self.amount,
            refund: self.refund,
            recipient: self.recipient,
            kind,
            decimals: self.decimals,
            chain: self.chain,
            payload: self.payload.clone(),
        })
    }

    pub fn computed_chain(&self, prev_chain: &Address) -> Address {
        let payload_hash = vault::inbox_payload_hash_v3(&HostKeccak256, &self.payload);
        vault::inbox_chain_link_v3(
            &HostKeccak256,
            prev_chain,
            self.seq,
            self.posted_slot,
            &self.mint,
            self.amount,
            &self.refund,
            &self.recipient,
            self.kind,
            self.decimals,
            &payload_hash,
        )
    }

    pub fn verify_link(&self, prev_chain: &Address) -> Result<Address, String> {
        let expected = self.computed_chain(prev_chain);
        if self.chain != [0; 32] && self.chain != expected {
            return Err(format!("consumed inbox record {} chain mismatch", self.seq));
        }
        Ok(expected)
    }
}

/// So many slots after a sealed entry was seen in the queue its members may still have to open it: some hours.
const SEALED_WAITS: u64 = 40_000;
/// Maximum epoch key descriptors retained in a serialized `DeskState` checkpoint (active + recent epochs).
pub(crate) const MAX_PERSISTED_EPOCH_KEYS: usize = 8;
/// Maximum consumed inbox records retained in a serialized `DeskState` checkpoint (bounded checkpoint growth).
pub(crate) const MAX_PERSISTED_CONSUMED_INBOX: usize = 256;

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
struct ArchiveInner {
    descriptors: BTreeMap<u64, EpochKeyDescriptor>,
    records: BTreeMap<u64, ConsumedInboxRecord>,
    #[serde(default)]
    verified_epochs: BTreeSet<u64>,
    #[serde(default)]
    verified_seqs: BTreeSet<u64>,
    #[serde(skip)]
    path: Option<PathBuf>,
}

/// Durable archive of epoch key descriptors and consumed inbox records, backed optionally by a JSON file
/// on disk (and seeded from certified batch ZODA `PublicPart`s / `DeskState` `After` checkpoints).
/// Entries from this archive are NEVER trusted blindly: unverified entries are strictly replaceable hints
/// that cannot overwrite finalized-verified records and are evicted on chain mismatch before falling back
/// to authoritative finalized L1 sources.
#[derive(Default)]
pub struct FinalizedInboxArchive {
    inner: Mutex<ArchiveInner>,
}

impl FinalizedInboxArchive {
    pub fn open(path: impl Into<PathBuf>) -> Result<Self, String> {
        let path = path.into();
        let mut inner = if path.exists() {
            let raw = std::fs::read(&path).map_err(|e| format!("read inbox archive {}: {e}", path.display()))?;
            serde_json::from_slice::<ArchiveInner>(&raw).map_err(|e| format!("decode inbox archive {}: {e}", path.display()))?
        } else {
            ArchiveInner::default()
        };
        inner.path = Some(path);
        Ok(Self { inner: Mutex::new(inner) })
    }

    fn persist_locked(inner: &ArchiveInner) -> Result<(), String> {
        let Some(path) = &inner.path else { return Ok(()) };
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).map_err(|e| format!("create archive dir: {e}"))?;
        }
        let tmp = path.with_extension("tmp");
        let bytes = serde_json::to_vec(inner).map_err(|e| format!("encode inbox archive: {e}"))?;
        std::fs::write(&tmp, bytes).map_err(|e| format!("write inbox archive: {e}"))?;
        std::fs::rename(&tmp, path).map_err(|e| format!("rename inbox archive: {e}"))
    }

    /// Persist a finalized-authenticated epoch key descriptor (never overwritten by unauthenticated hints).
    pub fn record_descriptor(&self, desc: EpochKeyDescriptor) -> Result<(), String> {
        let mut g = self.inner.lock().map_err(|_| "inbox archive lock poisoned")?;
        let epoch = desc.epoch();
        g.descriptors.insert(epoch, desc);
        g.verified_epochs.insert(epoch);
        Self::persist_locked(&g)
    }

    pub fn descriptor(&self, epoch: u64) -> Option<EpochKeyDescriptor> {
        self.inner.lock().ok()?.descriptors.get(&epoch).cloned()
    }

    /// Record an unauthenticated consumed-inbox hint (does not overwrite a finalized-verified record).
    pub fn record_inbox(&self, rec: ConsumedInboxRecord) -> Result<(), String> {
        self.record_inboxes_batch(std::slice::from_ref(&rec), false)
    }

    /// Record a batch of consumed inbox records in a single lock & single disk flush (`O(1)` flush).
    /// When `verified == false`, records already authenticated against finalized L1 are preserved.
    pub fn record_inboxes_batch(&self, records: &[ConsumedInboxRecord], verified: bool) -> Result<(), String> {
        if records.is_empty() {
            return Ok(());
        }
        let mut g = self.inner.lock().map_err(|_| "inbox archive lock poisoned")?;
        let mut changed = false;
        for rec in records {
            if !verified && g.verified_seqs.contains(&rec.seq) {
                continue;
            }
            if verified {
                g.verified_seqs.insert(rec.seq);
            }
            if g.records.get(&rec.seq) != Some(rec) {
                g.records.insert(rec.seq, rec.clone());
                changed = true;
            }
        }
        if changed || verified {
            Self::persist_locked(&g)?;
        }
        Ok(())
    }

    pub fn inbox(&self, seq: u64) -> Option<ConsumedInboxRecord> {
        self.inner.lock().ok()?.records.get(&seq).cloned()
    }

    pub fn is_inbox_verified(&self, seq: u64) -> bool {
        self.inner.lock().ok().is_some_and(|g| g.verified_seqs.contains(&seq))
    }

    /// Evict unverified hint records after a finalized-chain mismatch so authoritative L1 recovery can proceed.
    pub fn evict_unverified_inboxes(&self, seqs: &[u64]) -> Result<(), String> {
        if seqs.is_empty() {
            return Ok(());
        }
        let mut g = self.inner.lock().map_err(|_| "inbox archive lock poisoned")?;
        let mut changed = false;
        for &seq in seqs {
            if !g.verified_seqs.contains(&seq) && g.records.remove(&seq).is_some() {
                changed = true;
            }
        }
        if changed {
            Self::persist_locked(&g)?;
        }
        Ok(())
    }

    pub fn seed_from_public_part(&self, part: &crate::book::PublicPart) -> Result<(), String> {
        let mut g = self.inner.lock().map_err(|_| "inbox archive lock poisoned")?;
        if let Some(d) = &part.epoch_key_descriptor
            && !g.verified_epochs.contains(&d.epoch())
        {
            g.descriptors.insert(d.epoch(), d.clone());
        }
        for r in &part.consumed_inbox {
            if !g.verified_seqs.contains(&r.seq) {
                g.records.insert(r.seq, r.clone());
            }
        }
        Self::persist_locked(&g)
    }

    pub fn seed_from_desk_state(&self, state: &crate::book::DeskState) -> Result<(), String> {
        let mut g = self.inner.lock().map_err(|_| "inbox archive lock poisoned")?;
        for (epoch, d) in &state.epoch_keys {
            if !g.verified_epochs.contains(epoch) {
                g.descriptors.insert(*epoch, d.clone());
            }
        }
        for (seq, r) in &state.consumed_inbox {
            if !g.verified_seqs.contains(seq) {
                g.records.insert(*seq, r.clone());
            }
        }
        Self::persist_locked(&g)
    }
}

/// Extract a candidate [`ConsumedInboxRecord`] from a finalized `OP_ENQUEUE` transaction targeting `(program, vault, inbox_pda)`.
/// For SPL / Token-2022 deposits (`mint != 0`), uses the actual net reserve delta observed in finalized transaction metadata
/// (`token_deltas` at `ix.accounts[6]`, the reserve ATA) when available so Token-2022 transfer-fee withholding is preserved.
pub(crate) fn enqueue_record_from_tx(
    program: &Address,
    vault_addr: &Address,
    inbox_pda: &Pubkey,
    seq: u64,
    ftx: &FinalizedTx,
) -> Option<ConsumedInboxRecord> {
    let keys = ftx.tx.message.static_account_keys();
    for ix in ftx.tx.message.instructions() {
        let pid = keys.get(usize::from(ix.program_id_index))?;
        if pid.as_array() != program || ix.data.len() < vault::ENQUEUE_V3_HEADER_IX_LEN || ix.data[0] != vault::OP_ENQUEUE {
            continue;
        }
        let v_key = ix.accounts.get(1).and_then(|&i| keys.get(usize::from(i)))?;
        let r_key = ix.accounts.get(2).and_then(|&i| keys.get(usize::from(i)))?;
        if v_key.as_array() != vault_addr || r_key != inbox_pda {
            continue;
        }
        let d = &ix.data;
        let mint: Address = d[1..33].try_into().ok()?;
        let raw_amount = u64::from_le_bytes(d[33..41].try_into().ok()?);
        let amount = if mint != [0; 32] {
            ix.accounts
                .get(6)
                .and_then(|&reserve_idx| ftx.token_deltas.get(&usize::from(reserve_idx)))
                .copied()
                .unwrap_or(raw_amount)
        } else {
            raw_amount
        };
        let refund: Address = d[41..73].try_into().ok()?;
        let recipient: Address = d[73..105].try_into().ok()?;
        let kind = u32::from_le_bytes(d[105..109].try_into().ok()?);
        let decimals = d[109];
        if d[110..113] != [0; 3] {
            continue;
        }
        let payload = d[vault::ENQUEUE_V3_HEADER_IX_LEN..].to_vec();
        if payload.len() > vault::MAX_INBOX_V3_PAYLOAD {
            continue;
        }
        return Some(ConsumedInboxRecord {
            seq,
            posted_slot: ftx.slot,
            mint,
            amount,
            refund,
            recipient,
            kind,
            decimals,
            chain: [0; 32],
            payload,
        });
    }
    None
}

/// Program addresses and circuit names for a proof network. A circuit name is
/// the 32 bytes the verifier writes at offset 8, before domain separation.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct Programs {
    pub stake: Address,
    pub decider: Address,
    pub batch_circuit: Address,
    /// Additional (verifier program, circuit name) pairs, in commitment order.
    /// The primary pair is always first. Absence preserves the original singleton wire format.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub batch_verifiers: Vec<vault::SettleKeyV3>,
    pub escape_circuit: Address,
    pub epoch_key_hash: Address,
    pub force_window: u64,
    /// Lamports that a forced entry pays beside what it deposits, for whoever closes its record once a batch took it in.
    #[serde(default, skip_serializing_if = "is_zero")]
    pub forced_fee: u64,
    /// A sealed entry begins with the window `slot >> seal_window_log2` that it is of and the vault's epoch. Zero asks for neither.
    #[serde(default, skip_serializing_if = "is_zero")]
    pub seal_window_log2: u8,
    /// The program that has the accounts of Solana's programs while they are in the ledger (`crossing.so`). The vault has no
    /// instruction for them. `None` where the ledger runs no program of Solana.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub crossing: Option<Address>,
    /// The program that writes the receipts of the way out of a frozen vault. The program of a last proof is of one circuit, so it is not
    /// the one that writes those of a batch. `None` where one program writes both.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub escape_verifier: Option<Address>,
    /// Whether `OP_ENQUEUE` admits native (`mint == [0; 32]`) forced public calls (`kind == 1`).
    /// Closed (`false`) by default until a closing lane discharges `Claim::Stuck` for calls that do not run.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub allow_forced_public_tx: bool,
}

impl Programs {
    pub fn pool(&self, vault: &Address, mint: &Address) -> Pubkey {
        Pubkey::find_program_address(&[b"SSQSTPOL", vault, mint], &self.stake.into()).0
    }
    pub fn bonds(&self, vault: &Address, mint: &Address) -> Pubkey {
        let pool = self.pool(vault, mint);
        Pubkey::find_program_address(&[b"SSQSTBND", pool.as_ref()], &self.stake.into()).0
    }
    /// The program whose receipts the vault takes for a batch, or for the way out of it frozen.
    pub fn verifier(&self, escape: bool) -> Address {
        self.escape_verifier.filter(|_| escape).unwrap_or(self.decider)
    }
    pub(crate) fn batch_keys(&self) -> impl Iterator<Item = vault::SettleKeyV3> + '_ {
        std::iter::once((self.decider, self.batch_circuit)).chain(self.batch_verifiers.iter().copied())
    }

    pub(crate) fn validate_batch_keys(&self) -> Result<(), String> {
        if self.batch_verifiers.len() >= vault::MAX_SETTLE_KEYS_V3 {
            return Err("a custody vault accepts at most eight batch verifiers".into());
        }
        let mut seen = std::collections::BTreeSet::new();
        for (program, circuit) in self.batch_keys() {
            if program == [0; 32] || circuit == [0; 32] || circuit == self.escape_circuit || !seen.insert((program, circuit)) {
                return Err("zero, duplicate or escape key in the batch verifier set".into());
            }
        }
        Ok(())
    }

    fn batch_pin(&self, vault: &Address, pair: vault::SettleKeyV3) -> Result<vault::SettlePinV3, String> {
        self.validate_batch_keys()?;
        vault::SettlePinV3::new(&HostKeccak256, vault, &self.batch_keys().collect::<Vec<_>>(), pair)
            .ok_or_else(|| "unapproved batch verifier or circuit".into())
    }

    pub(crate) fn pin(&self, vault: &Address, escape: bool) -> Result<Address, String> {
        if escape {
            Ok(vault::escape_vk_hash_v3(&HostKeccak256, &self.verifier(true), &self.escape_circuit, vault))
        } else {
            Ok(self.batch_pin(vault, (self.decider, self.batch_circuit))?.root)
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum Kind {
    Deposit = 0,
    Public = 1,
    FlowOrder = 2,
    EpochEnvelope = 3,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Record {
    pub seq: u64,
    pub posted_slot: u64,
    pub mint: Address,
    pub amount: u64,
    pub refund: Address,
    pub recipient: Address,
    pub kind: Kind,
    pub decimals: u8,
    pub chain: Address,
    pub payload: Vec<u8>,
}

impl Record {
    /// As the ledger takes it in. In a vault that `runs` messages a public one without a mint is a call, and everywhere else its lamports are a deposit
    /// (Lean `spanCrossing`, `custodyCrossing`).
    pub fn wire_in(self, runs: bool) -> L1DepositWire {
        let call = runs && self.kind == Kind::Public && self.mint == [0; 32];
        let w = self.wire();
        if call { L1DepositWire { kind: ledger_run::CALL, ..w } } else { w }
    }

    pub fn wire(self) -> L1DepositWire {
        use panzk_zkvm::solana_squared::{solana_key, step::l1_asset};
        let asset = if self.mint == [0; 32] { NATIVE } else { l1_asset(&dsig_solana_wire::claim_run::dg(&self.mint), self.decimals) };
        let kind = match self.kind {
            Kind::Deposit | Kind::Public | Kind::FlowOrder => ledger_run::VALUE,
            Kind::EpochEnvelope => vault::KIND_SEAL,
        };
        L1DepositWire {
            index: self.seq,
            asset,
            amount: self.amount,
            to_hex: hex::encode(solana_key(&self.recipient)),
            back_pubkey: self.refund,
            kind,
            brings_hex: hex::encode(self.payload),
            since: self.posted_slot,
            mint: self.mint,
            decimals: self.decimals,
            custody_kind: Some(self.kind as u32),
            chain: self.chain,
        }
    }

    fn read(seq: u64, data: &[u8]) -> Result<Self, String> {
        let (r, payload) = vault::InboxRecordV3::from_account_bytes(data).ok_or("invalid inbox record")?;
        if r.seq != seq || r.payload_hash != vault::inbox_payload_hash_v3(&HostKeccak256, payload) {
            return Err(format!("wrong index or payload hash in inbox record {seq}"));
        }
        let kind = match r.kind {
            vault::INBOX_KIND_DEPOSIT => Kind::Deposit,
            vault::INBOX_KIND_FORCED_PUBLIC_TX => Kind::Public,
            vault::INBOX_KIND_FORCED_FLOW_ORDER => Kind::FlowOrder,
            vault::INBOX_KIND_FORCED_EPOCH_ENVELOPE => Kind::EpochEnvelope,
            _ => return Err("unknown inbox kind".into()),
        };
        Ok(Self {
            seq,
            posted_slot: r.posted_slot,
            mint: r.mint,
            amount: r.amount,
            refund: r.refund_to,
            recipient: r.l2_recipient,
            kind,
            decimals: r.decimals,
            chain: r.chain,
            payload: payload.to_vec(),
        })
    }
}

/// The custody leaf of each exit, in order. The ledger debited lamports for every one of them, whatever came along,
/// so every one has a leaf: a batch with an exit that had none could never settle, and no batch after it.
/// Tokens leave from their mint's reserve, and no more of them than came (Lean `Reserve.tokens_covered`).
/// A call keeps its preimage's digest. An entry given back and an account that leaves are paid as lamports.
pub fn leaves(exits: &[Exit]) -> Result<Vec<ExitLeaf>, String> {
    Ok(exits
        .iter()
        .map(|x| {
            if ledger_run::is_token(x.kind) {
                return ExitLeaf { mint: ledger_run::bytes(&x.data), amount: x.amount, decimals: x.kind >> 8, recipient: x.recipient, call_hash: [0; 32] };
            }
            let call_hash = if x.kind == ledger_run::CALL { ledger_run::bytes(&x.data) } else { [0; 32] };
            let recipient =
                if x.recipient == vault::SETTLER && x.kind == ledger_run::VALUE { vault::SETTLER_SENTINEL_V3 } else { x.recipient };
            ExitLeaf { mint: [0; 32], amount: x.amount, decimals: 0, recipient, call_hash }
        })
        .collect())
}

fn validate_exits(exits: &[ExitLeaf]) -> Result<(), String> {
    if exits.len() > vault::MAX_EXITS_V3
        || exits.iter().any(|x| x.decimals > 255 || if x.mint == [0; 32] { x.decimals != 0 } else { x.call_hash != [0; 32] })
    {
        return Err("invalid custody exits".into());
    }
    Ok(())
}

pub(crate) fn root(vault: &Address, exits: &[ExitLeaf]) -> Result<Address, String> {
    validate_exits(exits)?;
    Ok(vault::exit_v3_root(&HostKeccak256, vault, exits))
}

pub(super) fn payout_tree(vault: &Address, seq: u64, exits: &[Exit]) -> Result<ExitTreeV3<'static>, String> {
    let xs = leaves(exits)?;
    validate_exits(&xs)?;
    ExitTreeV3::new(vault, seq, xs).ok_or_else(|| "invalid custody exits".into())
}

fn claim_for_record(
    vault: &Address,
    outbox: Address,
    tree: &ExitTreeV3<'_>,
    index: usize,
    record: &vault::BatchOutboxV3,
) -> Result<(Vec<AccountMeta>, [u8; vault::CLAIM_EXIT_V3_IX_LEN]), String> {
    let x = tree.exits().get(index).ok_or("no such exit")?;
    if record.exits_count != tree.exits().len() as u64 {
        return Err("wrong exit count".into());
    }
    if tree.vault() != vault || record.exits_merkle_root != tree.root() {
        return Err("exit list does not match outbox".into());
    }
    if record.is_claimed(index) {
        return Err("exit already claimed".into());
    }
    let path = tree.path(index).ok_or("no such exit")?;
    let to = if x.recipient == vault::SETTLER_SENTINEL_V3 { record.opener } else { x.recipient };
    let accounts = metas(vault::claim_exit_sol_v3_accounts(*vault, outbox, to, record.opener));
    Ok((accounts, vault::encode_claim_exit_v3(tree.batch_seq(), index as u64, x, &path)))
}

/// A complete table of QAx voters with the root that a vault holds for it.
///
/// The vault's committee root is one of two commitments, and a committee is made for one of them:
/// * [`QAxCommittee::direct`]: the vault holds the table's own commitment, the hash of the ordered keys and raw
///   stakes that a certificate's statement names. The hash alone ties the table to the vault.
/// * [`VaultClient::staked_qax_committee`]: the vault holds the head of the stake pool's `SSQROSTR` chain, a hash
///   of every bond, unbond and conviction so far, which does not open to a table. The table is tied to that head
///   by reading the pool and every staker record of it on L1 while the head stands. Keep the value for the epoch:
///   the next bond moves the pool's head, and the table of the old one can no longer be read.
///
/// The two are hashes under different tags, so a root of one kind is never taken for the other.
pub struct QAxCommittee {
    roster: AnchorRoster,
    params: Params,
    kinds: Kinds,
    root: Address,
}

/// More than two thirds of a committee's raw stake sealed one batch's inputs. Only [`QAxCommittee::certify`]
/// makes one, after it has checked the certificate, so a statement that names a committee or hands over to the
/// next is made from nothing else.
#[derive(Clone, Debug)]
pub struct Certified {
    root: Address,
    vault: Address,
    seal: finality::AnchorSeal,
    rotation: Option<Rotation>,
}

impl Certified {
    /// The committee root that the vault must hold.
    pub fn root(&self) -> Address {
        self.root
    }

    pub fn seal(&self) -> &finality::AnchorSeal {
        &self.seal
    }

    /// The successor that the sealed inputs name, if the batch closes an epoch.
    pub fn rotation(&self) -> Option<Rotation> {
        self.rotation
    }
}

impl QAxCommittee {
    /// The committee of a vault that holds the table's own commitment.
    /// The epoch's signature parameters must come from the verifier, not the wire.
    pub fn direct(roster: AnchorRoster, params: Params, kinds: Kinds) -> Result<Self, String> {
        if !roster.uses_qax() || roster.others != 0 || kinds.is_zero_bit(u64::from(QAX_ANCHOR_KIND)) {
            return Err("expected a complete large roster with payload-signing QAx keys".into());
        }
        let mut voters = std::collections::BTreeSet::new();
        let mut keys = std::collections::BTreeSet::new();
        let mut total = 0u64;
        for (i, seat) in roster.seats.iter().enumerate() {
            let key = seat.qax_key.as_deref().ok_or("missing QAx epoch key")?;
            if usize::from(seat.seat) != i
                || seat.stake == 0
                || !voters.insert(seat.voter_ed25519)
                || Some(key.len()) != params.n.checked_mul(2)
                || !keys.insert(key)
            {
                return Err("invalid or duplicate QAx seat, voter or key, or a seat without stake".into());
            }
            // The quorum is measured against a sum that cannot wrap or saturate.
            total = total.checked_add(seat.stake).ok_or("QAx stake overflow")?;
        }
        let root = roster.roster_or_qax_root();
        if total == 0 || root == [0; 32] {
            return Err("empty QAx committee".into());
        }
        Ok(Self { root, roster, params, kinds })
    }

    pub fn root(&self) -> Address {
        self.root
    }

    pub fn roster(&self) -> &AnchorRoster {
        &self.roster
    }

    fn verify(&self, wire: &SealWire, seal: &finality::AnchorSeal) -> Result<(), String> {
        let witness = wire.to_witness_seal(&self.roster)?;
        match &witness {
            WitnessSeal::QAx { stmt, .. } if stmt.params == self.params && stmt.kinds == self.kinds && (stmt.num, stmt.den) == (2, 3) => {}
            _ => return Err("expected a QAx certificate with the epoch's parameters".into()),
        }
        witness.verify(seal, &self.roster).map_err(|e| e.to_string())
    }

    /// Check the certificate on the seal of batch `seq` of `vault` with exactly these inputs. The successor,
    /// if any, is read from the same bytes that the quorum sealed.
    pub fn certify(&self, wire: &SealWire, vault: &Address, seq: u64, inputs: &[u8]) -> Result<Certified, String> {
        let public = crate::book::PublicPart::from_bytes(inputs)?;
        if !public.matches_inputs(inputs) {
            return Err("not the inputs that a quorum seals".into());
        }
        let seal = crate::anchor::batch_seal(vault, seq, inputs)?;
        self.verify(wire, &seal)?;
        Ok(Certified { root: self.root, vault: *vault, seal, rotation: public.rotation })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Rotation {
    pub committee: Address,
    pub epoch_key_hash: Address,
}
impl Rotation {
    pub fn commitment(&self) -> Address {
        vault::rotation_update_hash_v3(&HostKeccak256, &self.committee, &self.epoch_key_hash)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Frame {
    /// The batch whose outbox the exits go to. The exit tree does not depend on it; the client
    /// compares it with the vault's counter before it submits.
    pub batch: u64,
    pub statement: vault::SettleStatementV3,
    pub rotation: Option<Rotation>,
}

impl Frame {
    pub fn bytes(&self) -> [u8; 256] {
        self.statement.to_bytes()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Head {
    pub state: Address,
    pub committee: Address,
    pub epoch_key_hash: Address,
    pub epoch: u64,
    pub batch: u64,
    pub total: u64,
    pub tip: Address,
    pub consumed: u64,
    pub last_ref: u64,
    pub last_settle: u64,
    pub last_inbox_progress_slot: u64,
    pub lag: u64,
    /// Immutable creation-time flag (bit 63 of `v3LagSlots`) gating native `kind == 1` posts.
    pub allow_forced_public_tx: bool,
    pub force: u64,
    pub wind: u64,
    pub reserve: u64,
    pub forced_fee: u64,
    pub seal_window_log2: u8,
    /// Latched by reclaim or escape. Passing the wind deadline alone does not freeze the vault.
    pub frozen: bool,
    pub slot: u64,
}

impl Head {
    /// The slots of a window of sealed entries, as a power of two: 64 where the vault names no size, as no vault that `keygen` makes does.
    pub fn window_log2(&self) -> u8 {
        if self.seal_window_log2 == 0 { panzk_zkvm::solana_squared::slot_encrypt::L1_WINDOW_LOG2_DEFAULT } else { self.seal_window_log2 }
    }

    pub(crate) fn closed_ticket_window(&self, posted_slot: u64) -> Result<u64, String> {
        use panzk_zkvm::solana_squared::slot_encrypt::l1_window_of_slot;
        let k = self.window_log2();
        let window = l1_window_of_slot(posted_slot, k);
        if window >= l1_window_of_slot(self.slot, k) {
            return Err("window is still open".into());
        }
        Ok(window)
    }

    pub fn can_wind_out(&self) -> bool {
        self.frozen || self.slot.saturating_sub(self.last_settle) > self.wind
    }

    pub fn can_self_propose(&self) -> bool {
        !self.frozen && self.consumed < self.total && self.slot.saturating_sub(self.last_inbox_progress_slot) > self.force
    }

    fn reference(&self, next: Option<u64>) -> Result<u64, String> {
        let slot = next.map_or(self.slot, |p| self.slot.min(p.saturating_add(self.lag - 1)));
        if slot < self.last_ref {
            return Err("the prefix leaves an overdue inbox entry".into());
        }
        Ok(slot)
    }

    pub fn frame(
        &self,
        vault: Address,
        post: Address,
        exits: &[ExitLeaf],
        consumed_to: u64,
        consumed_chain: Address,
        next_slot: Option<u64>,
        certified: Option<&Certified>,
    ) -> Result<Frame, String> {
        // Without a certificate the statement hands over to nobody. With one it names the committee
        // that signed, also past the force window, and that must be the vault's for this very batch.
        let rotation = certified.and_then(Certified::rotation);
        if let Some(c) = certified {
            if c.root == [0; 32] || c.root != self.committee || c.seal.log_seq != self.batch || c.vault != vault {
                return Err("the certificate is of another committee, vault or batch".into());
            }
        }
        if rotation.is_some_and(|r| self.epoch == u64::MAX || r.committee == [0; 32]) {
            return Err("invalid committee or exhausted vault epoch".into());
        }
        if self.lag == 0
            || self.state == post
            || (consumed_to == self.consumed && consumed_chain != [0; 32])
            || self.frozen
            || !(self.consumed..=self.total).contains(&consumed_to)
            || (consumed_to < self.total) != next_slot.is_some()
        {
            return Err("invalid settlement prefix or frozen vault".into());
        }
        let exits_sol =
            exits.iter().filter(|e| e.mint == [0; 32]).try_fold(0u64, |s, e| s.checked_add(e.amount)).ok_or("SOL exit total overflow")?;
        if exits_sol > self.reserve {
            return Err("SOL exits exceed custody".into());
        }
        Ok(Frame {
            batch: self.batch,
            rotation,
            statement: vault::SettleStatementV3 {
                instance_id: vault,
                pre_root: self.state,
                post_root: post,
                next_committee_or_enc_update: rotation.map_or([0; 32], |r| r.commitment()),
                exits_merkle_root: root(&vault, exits)?,
                exits_count: exits.len() as u32,
                exits_sol_total: exits_sol,
                proved_committee_root: if certified.is_none() && self.can_self_propose() && consumed_to > self.consumed { [0; 32] } else { self.committee },
                consumed_to,
                consumed_inbox_chain: consumed_chain,
                l1_ref_slot: self.reference(next_slot)?,
            },
        })
    }
}

impl Head {
    /// The settlement that this vault's committee signs, where a proof carries its word ([`crate::quorum_seat`]): it names the committee that the vault has, also past the force window, and hands over to
    /// `rotation`. It settles by a proof whose program has read a quorum's signatures of these very words, so nothing is shown for it here.
    #[allow(clippy::too_many_arguments)]
    pub fn to_sign(&self, vault: Address, post: Address, exits: &[ExitLeaf], consumed_to: u64, consumed_chain: Address, next_slot: Option<u64>, rotation: Option<Rotation>) -> Result<Frame, String> {
        if self.committee == [0; 32] || rotation.is_some_and(|r| self.epoch == u64::MAX || r.committee == [0; 32]) {
            return Err("no committee, or an exhausted vault epoch".into());
        }
        let mut f = self.frame(vault, post, exits, consumed_to, consumed_chain, next_slot, None)?;
        f.rotation = rotation;
        f.statement.next_committee_or_enc_update = rotation.map_or([0; 32], |r| r.commitment());
        f.statement.proved_committee_root = self.committee;
        Ok(f)
    }
}

#[derive(Clone, Debug)]
pub(super) struct Settings {
    pub programs: Programs,
    pub handoff: Handoff,
    /// The committee that the vault opened with, as its 32 bytes there: the roster of `handoff`, or a key of the same members ([`crate::quorum_seat`]).
    pub committee: Address,
    pub unbond: u64,
    pub minimum: u64,
    pub producers: Vec<Address>,
    pub slot_len: u64,
    /// L1's slot at the ledger's slot 0 ([`crate::config::NetworkManifest::l1_begins`]).
    pub begins: u64,
    pub execution: Address,
}

#[derive(Clone, Copy)]
pub(super) struct Token {
    pub(super) mint: Pubkey,
    pub(super) program: Pubkey,
    pub(super) reserve: Pubkey,
    pub(super) decimals: u8,
}

impl Token {
    pub(super) fn ata(&self, owner: &Address) -> Pubkey {
        Pubkey::find_program_address(&[owner, self.program.as_ref(), self.mint.as_ref()], &ASSOCIATED_TOKEN).0
    }
}

impl<R: L1Rpc> VaultClient<R> {
    pub(super) fn settings(&self) -> Result<&Settings, String> {
        self.clean.as_ref().ok_or_else(|| "this manifest has no proof vault programs".into())
    }

    pub(super) fn token(&self, mint: &Address) -> Result<Token, String> {
        let key = Pubkey::new_from_array(*mint);
        let a = self.account(&key)?.ok_or("no mint")?;
        let program = Pubkey::new_from_array(a.owner);
        if !matches!(program, TOKEN | TOKEN_2022) || a.data.len() < 82 || a.data[45] != 1 {
            return Err("not an initialized SPL mint".into());
        }
        Ok(Token { program, mint: key, reserve: self.pda(&[b"SSQRESRV", &self.vault_address, mint]), decimals: a.data[44] })
    }

    pub(super) fn initialize(&self, m: &NetworkManifest, authority: &Keypair) -> Result<u64, String> {
        let p = &self.settings()?.programs;
        if m.producers.is_some() && self.settings()?.producers.first() != Some(&self.staker) {
            return Err("the operator must be the first producer".into());
        }
        let tramp = self.trampoline_program_id.ok_or("missing trampoline program")?;
        let ids: Vec<Address> = [self.program_id, tramp, p.stake, p.decider].into_iter().chain(p.escape_verifier).chain(p.crossing).collect();
        if ids.iter().enumerate().any(|(i, k)| *k == [0; 32] || ids[..i].contains(k))
            || p.batch_verifiers.iter().any(|(program, _)| *program != p.decider && ids.contains(program))
            || p.batch_circuit == [0; 32]
            || p.escape_circuit == [0; 32]
            || p.batch_circuit == p.escape_circuit
        {
            return Err("proof vault requires distinct program IDs and distinct batch and escape circuits".into());
        }
        if p.forced_fee > vault::MAX_FORCED_FEE_V3 || p.seal_window_log2 > vault::MAX_SEAL_WINDOW_LOG2_V3 {
            return Err("a forced entry pays at most 2^32 lamports, and a seal window is at most 2^8 slots".into());
        }
        let mut units = 0;
        if self.account(&self.vault())?.is_none_or(|a| a.owner != self.program_id) {
            let genesis = m.genesis_ledger()?.commitment();
            let data = vault::encode_init_vault_v3_with_flags(
                &m.namespace()?,
                &p.decider,
                &tramp,
                &p.pin(&self.vault_address, false)?,
                &p.pin(&self.vault_address, true)?,
                &m.roster_or_qax_root()?,
                &p.epoch_key_hash,
                genesis.first_chunk().expect("state"),
                m.lease_slots,
                p.allow_forced_public_tx,
                p.force_window,
                m.wind_slots,
                p.forced_fee,
                p.seal_window_log2,
            );
            let ix =
                self.ix(metas(vault::init_vault_v3_accounts(authority.pubkey().to_bytes(), self.vault_address, [0; 32])), data.to_vec());
            units += self.send(&[ix], &[authority], HEAVY_UNITS)?;
        }
        let head = self.head()?;
        if head.lag != m.lease_slots
            || head.allow_forced_public_tx != p.allow_forced_public_tx
            || head.wind != m.wind_slots
            || head.force != p.force_window
            || head.epoch == 0 && (head.committee != m.roster_or_qax_root()? || head.epoch_key_hash != p.epoch_key_hash)
        {
            return Err("vault parameters differ from the manifest".into());
        }
        if self.staker(&self.staker)?.is_none() {
            let amount = m.producers.as_ref().and_then(|v| v.list.first()).map_or(m.min_bond, |s| s.stake);
            units += self.bond_signed(amount, &m.operator_vrf()?, &self.staker, None, Some(authority))?;
        }
        Ok(units)
    }

    pub fn head(&self) -> Result<Head, String> {
        let mut read = self.rpc.accounts(&[self.vault(), SYSVAR_CLOCK])?.into_iter();
        let v = self.of_vault(read.next().flatten())?;
        let clock = read.next().flatten().ok_or("no clock")?;
        self.decode_head(&v, u64_at(&clock.data, 0)?)
    }

    /// Only a finalized bank can authorize releasing a window or destroying an epoch secret.
    /// Read the clock, vault, and (when requested) its immutable inbox PDA in one RPC.
    pub(crate) fn finalized_custody(&self, seq: Option<u64>) -> Result<(Head, Option<Record>), String> {
        let mut keys = vec![self.vault(), SYSVAR_CLOCK];
        keys.extend(seq.map(|i| self.record(INBOX, i)));
        let mut read = self.rpc.finalized_accounts(&keys)?.into_iter();
        let v = self.of_vault(read.next().flatten())?;
        let clock = read.next().flatten().ok_or("no finalized clock")?;
        let head = self.decode_head(&v, u64_at(&clock.data, 0)?)?;
        let entry = seq.map(|i| {
            if !(head.consumed..head.total).contains(&i) {
                return Err("outside the pending finalized inbox".into());
            }
            let a = read.next().flatten().filter(|a| a.owner == self.program_id).ok_or("missing finalized inbox record")?;
            Record::read(i, &a.data)
        }).transpose()?;
        Ok((head, entry))
    }

    fn decode_head(&self, v: &[u8], slot: u64) -> Result<Head, String> {
        let p = &self.settings()?.programs;
        let v = vault::VaultV3::from_bytes(v).ok_or("invalid custody account")?;
        if v.authority != self.authority
            || vault_address(&self.program_id, &v.authority, &v.namespace) != self.vault_address
            || (v.forced_fee, v.seal_window_log2) != (p.forced_fee, p.seal_window_log2)
            || v.decider_program != p.decider
            || Some(v.trampoline_program) != self.trampoline_program_id
            || v.vk_hash != p.pin(&self.vault_address, false)?
            || v.escape_vk_hash != p.pin(&self.vault_address, true)?
        {
            return Err("custody account does not match manifest or pinned circuits".into());
        }
        let head = Head {
            state: v.state_root,
            committee: v.committee_root,
            epoch_key_hash: v.epoch_enc_key_hash,
            epoch: v.epoch,
            batch: v.batch_seq,
            total: v.inbox_seq,
            tip: v.inbox_chain,
            consumed: v.consumed_seq,
            last_ref: v.last_l1_ref_slot,
            last_settle: v.last_settle_slot,
            last_inbox_progress_slot: v.last_inbox_progress_slot,
            lag: v.lag_slots,
            allow_forced_public_tx: v.allow_forced_public_tx,
            force: v.force_window,
            wind: v.wind_slots,
            reserve: v.sol_reserve,
            forced_fee: v.forced_fee,
            seal_window_log2: v.seal_window_log2,
            frozen: v.frozen,
            slot,
        };
        if head.consumed > head.total || head.lag == 0 || head.force == 0 || head.force > head.wind || head.last_ref > slot {
            return Err("invalid custody counters or windows".into());
        }
        Ok(head)
    }

    /// Authenticate an [`EpochKeyDescriptor`] directly against finalized L1 `VaultV3.epoch_enc_key_hash`,
    /// persisting it into this client's archive upon verification.
    pub fn verify_and_record_epoch_descriptor(&self, descriptor: &EpochKeyDescriptor) -> Result<Head, String> {
        let (head, _) = self.finalized_custody(None)?;
        descriptor.verify_against_head(&self.vault_address, &head)?;
        self.inbox_archive.record_descriptor(descriptor.clone())?;
        Ok(head)
    }

    /// Return this client's archived descriptor for the finalized vault's current epoch, re-verified
    /// directly against finalized L1 `VaultV3.epoch_enc_key_hash`.
    pub fn verified_epoch_descriptor(&self) -> Result<(Head, EpochKeyDescriptor), String> {
        let (head, _) = self.finalized_custody(None)?;
        let desc = self
            .inbox_archive
            .descriptor(head.epoch)
            .ok_or_else(|| format!("missing epoch key descriptor for finalized epoch {}", head.epoch))?;
        desc.verify_against_head(&self.vault_address, &head)?;
        Ok((head, desc))
    }

    fn fetch_authoritative_finalized_record(&self, i: u64) -> Result<ConsumedInboxRecord, String> {
        let pda = self.record(INBOX, i);
        if let Some(a) = self
            .rpc
            .finalized_accounts(&[pda])?
            .into_iter()
            .next()
            .flatten()
            .filter(|a| a.owner == self.program_id)
        {
            return Ok(ConsumedInboxRecord::from_record(&Record::read(i, &a.data)?));
        }
        let txs = self.rpc.finalized_naming(&pda, MOST_SHOWN)?;
        txs.iter()
            .find_map(|ftx| enqueue_record_from_tx(&self.program_id, &self.vault_address, &pda, i, ftx))
            .ok_or_else(|| "missing finalized inbox record".into())
    }

    fn verify_consumed_chain(&self, v: &vault::VaultV3, records: &mut [ConsumedInboxRecord], use_hints: bool) -> Result<(), String> {
        let mut prev = [0u8; 32];
        for rec in records.iter_mut() {
            let next_chain = rec.verify_link(&prev)?;
            rec.chain = next_chain;
            prev = next_chain;
        }
        if v.consumed_seq == v.inbox_seq {
            if prev != v.inbox_chain {
                return Err("consumed inbox chain does not match finalized VaultV3.inbox_chain".into());
            }
            return Ok(());
        }
        let next_pda = self.record(INBOX, v.consumed_seq);
        if let Some(a) = self
            .rpc
            .finalized_accounts(&[next_pda])?
            .into_iter()
            .next()
            .flatten()
            .filter(|a| a.owner == self.program_id)
        {
            let next = Record::read(v.consumed_seq, &a.data)?;
            let linked = ConsumedInboxRecord::from_record(&next).computed_chain(&prev);
            if linked != next.chain {
                return Err("consumed inbox chain does not match finalized pending inbox record".into());
            }
            return Ok(());
        }
        // Only reachable if the vault froze and unconsumed entries were reclaimed; walk to `v.inbox_seq`.
        let mut tail_prev = prev;
        for i in v.consumed_seq..v.inbox_seq {
            let rec = if use_hints
                && let Some(cached) = self.inbox_archive.inbox(i)
            {
                cached
            } else {
                self.fetch_authoritative_finalized_record(i)?
            };
            tail_prev = rec.verify_link(&tail_prev)?;
        }
        if tail_prev != v.inbox_chain {
            return Err("consumed inbox chain does not match finalized VaultV3.inbox_chain".into());
        }
        Ok(())
    }

    /// Recover and cryptographically authenticate a closed consumed inbox record (`seq < v.consumed_seq`)
    /// against the finalized L1 `VaultV3.inbox_chain` (or the finalized next pending inbox PDA's `chain`).
    /// Archive entries are strictly replaceable hints: if a stale-fork or poisoned archive hint fails
    /// finalized chain verification, it is evicted and recovery retries from authoritative finalized L1 sources.
    pub fn finalized_consumed_record(&self, v: &vault::VaultV3, seq: u64) -> Result<Record, String> {
        if seq >= v.consumed_seq || v.consumed_seq > v.inbox_seq {
            return Err("missing finalized inbox record".into());
        }
        let mut records: Vec<ConsumedInboxRecord> = Vec::with_capacity(v.consumed_seq as usize);
        let mut unverified_hint_seqs = Vec::new();
        for i in 0..v.consumed_seq {
            if let Some(cached) = self.inbox_archive.inbox(i) {
                if !self.inbox_archive.is_inbox_verified(i) {
                    unverified_hint_seqs.push(i);
                }
                records.push(cached);
            } else {
                records.push(self.fetch_authoritative_finalized_record(i)?);
            }
        }
        if let Err(err) = self.verify_consumed_chain(v, &mut records, true) {
            if unverified_hint_seqs.is_empty() && v.consumed_seq == v.inbox_seq {
                return Err(err);
            }
            let _ = self.inbox_archive.evict_unverified_inboxes(&unverified_hint_seqs);
            for &i in &unverified_hint_seqs {
                records[i as usize] = self.fetch_authoritative_finalized_record(i)?;
            }
            self.verify_consumed_chain(v, &mut records, false)?;
        }
        let _ = self.inbox_archive.record_inboxes_batch(&records, true);
        records[seq as usize].to_record()
    }

    /// Read a finalized timed kind-3 clock-window inbox record (`seal_window_log2 in 1..=8`)
    /// from one finalized bank. If `seq < v.consumed_seq` and the PDA was already closed via
    /// `close_consumed`, authenticate and replay the record from the certified archive / finalized
    /// L1 history pinned to finalized `VaultV3.inbox_chain` and `VaultV3.epoch_enc_key_hash`.
    pub fn finalized_window_record(&self, seq: u64) -> Result<(vault::VaultV3, Record), String> {
        let keys = [self.vault(), self.record(INBOX, seq)];
        let mut read = self.rpc.finalized_accounts(&keys)?.into_iter();
        let data = self.of_vault(read.next().flatten())?;
        let v = vault::VaultV3::from_bytes(&data).ok_or("invalid finalized vault")?;
        if v.authority != self.authority
            || vault_address(&self.program_id, &v.authority, &v.namespace) != self.vault_address
            || seq >= v.inbox_seq
        {
            return Err("entry is outside the finalized vault inbox".into());
        }
        let r = match read.next().flatten().filter(|a| a.owner == self.program_id) {
            Some(a) => {
                let r = Record::read(seq, &a.data)?;
                let _ = self.inbox_archive.record_inbox(ConsumedInboxRecord::from_record(&r));
                r
            }
            None if seq < v.consumed_seq => self.finalized_consumed_record(&v, seq)?,
            None => return Err("missing finalized inbox record".into()),
        };
        if r.kind != Kind::EpochEnvelope {
            return Err("expected a finalized window ticket envelope".into());
        }
        if v.seal_window_log2 == 0 || v.seal_window_log2 > vault::MAX_SEAL_WINDOW_LOG2_V3 {
            return Err("vault requires clock-window tickets (seal_window_log2 in 1..=8)".into());
        }
        if r.payload.len() < l1_window_payload_overhead(4, 2) || r.payload.len() > vault::MAX_INBOX_V3_PAYLOAD {
            return Err("invalid window ticket payload length".into());
        }
        let window = l1_window_of_slot(r.posted_slot, v.seal_window_log2);
        let payload_window = u64::from_le_bytes(r.payload[..8].try_into().unwrap());
        let payload_epoch = u64::from_le_bytes(r.payload[8..16].try_into().unwrap());
        if payload_window != window || payload_epoch != v.epoch {
            return Err("window ticket prefix disagrees with finalized vault epoch or clock window".into());
        }
        Ok((v, r))
    }

    /// Ordinary observations and settlement boundaries carry no authority to spend a seat hint.
    pub fn inbox_record(&self, seq: u64) -> Result<Record, String> {
        let a = self
            .account(&self.record(INBOX, seq))?
            .filter(|a| a.owner == self.program_id)
            .ok_or_else(|| format!("missing inbox record {seq}"))?;
        Record::read(seq, &a.data)
    }

    pub(super) fn payment_ix(&self, from: AccountMeta, seq: u64, amount: u64, to: &Address, refund: &Address) -> Instruction {
        self.enqueue_ix(from, seq, amount, to, refund, Kind::Deposit, &[], None)
    }

    fn enqueue_ix(
        &self,
        from: AccountMeta,
        seq: u64,
        amount: u64,
        to: &Address,
        refund: &Address,
        kind: Kind,
        payload: &[u8],
        token: Option<(Token, Pubkey)>,
    ) -> Instruction {
        let payer = from.pubkey.to_bytes();
        let record = self.record(INBOX, seq).to_bytes();
        let (accounts, mint, decimals) = if let Some((t, source)) = token {
            (
                metas(vault::enqueue_spl_v3_accounts(
                    payer,
                    self.vault_address,
                    record,
                    [0; 32],
                    source.to_bytes(),
                    t.mint.to_bytes(),
                    t.reserve.to_bytes(),
                    t.program.to_bytes(),
                )),
                t.mint,
                t.decimals,
            )
        } else {
            (metas(vault::enqueue_sol_v3_accounts(payer, self.vault_address, record, [0; 32])), SYSTEM, 0)
        };
        self.ix(accounts, vault::encode_enqueue_v3(mint.as_array(), amount, refund, to, kind as u32, decimals, payload))
    }

    /// Return the compute units used by the confirmed transaction.
    /// For an SPL deposit, supply the mint and the payer's source token account.
    pub fn enqueue(
        &self,
        kind: Kind,
        recipient: Address,
        amount: u64,
        refund: Option<Address>,
        payload: &[u8],
        spl: Option<(Address, Address)>,
    ) -> Result<u64, String> {
        self.enqueue_with_position(kind, recipient, amount, refund, payload, spl).map(|(_, units)| units)
    }

    /// Return (inbox position, compute units). Each attempt names the record
    /// for its own position. Only the confirmed attempt determines the receipt.
    pub(crate) fn enqueue_with_position(
        &self,
        kind: Kind,
        recipient: Address,
        amount: u64,
        refund: Option<Address>,
        payload: &[u8],
        spl: Option<(Address, Address)>,
    ) -> Result<(u64, u64), String> {
        let payer = self.payer()?;
        if payload.len() > vault::MAX_INBOX_V3_PAYLOAD || kind != Kind::Deposit && payload.is_empty() {
            return Err("invalid inbox payload length".into());
        }
        let token = spl.map(|(mint, source)| self.token(&mint).map(|t| (t, source.into()))).transpose()?;
        let refund = refund.unwrap_or(payer.pubkey().to_bytes());
        let mut seq = self.head()?.total;
        loop {
            let ix = self.enqueue_ix(signer(payer), seq, amount, &recipient, &refund, kind, payload, token);
            match self.try_send(&[ix], &[payer], HEAVY_UNITS) {
                Ok(units) => return Ok((seq, units)),
                Err(Unlanded::Refused(e)) => {
                    let next = self.head()?.total;
                    if next <= seq {
                        return Err(e);
                    }
                    seq = next;
                }
                // Retrying an ambiguous submission with a new sequence could pay twice.
                Err(e) => return Err(e.into()),
            }
        }
    }

    /// Seal `plaintext` to the vault's current clock window (`Clock::slot >> seal_window_log2`, `K in 1..=8`)
    /// using [`seal_l1_window_ticket`] and enqueue it as a kind-3 forced entry on L1.
    /// Returns `(inbox_seq, window, sealed_payload)`.
    #[allow(clippy::too_many_arguments)]
    pub fn seal_window_ticket(
        &self,
        keys: &L1WindowKeys,
        columns: &[SingleUseTicketColumn],
        recipient: Address,
        amount: u64,
        refund: Option<Address>,
        plaintext: &[u8],
        raw_seed: &[u8; 32],
        spl: Option<(Address, Address)>,
    ) -> Result<(u64, u64, Vec<u8>), String> {
        let payer = self.payer()?;
        let h = self.head()?;
        if h.frozen {
            return Err("vault is frozen".into());
        }
        if keys.epoch != h.epoch || l1_window_key_hash(keys) != h.epoch_key_hash {
            return Err("window keys do not match vault epoch or epoch_enc_key_hash".into());
        }
        let window = l1_window_of_slot(h.slot, h.window_log2());
        if !keys.covers(window) {
            return Err(format!("window {window} is outside the epoch's window key range"));
        }
        let epoch = L1WindowEpoch::new(keys.clone()).map_err(|e| format!("invalid window epoch keys: {e:?}"))?;
        let ticket = epoch.ticket(window, columns).map_err(|e| format!("invalid window ticket columns: {e:?}"))?;
        let token = spl.map(|(mint, source)| self.token(&mint).map(|t| (t, source.into()))).transpose()?;
        let (mint, decimals) = token.map_or(([0u8; 32], 0u8), |(t, _)| (t.mint.to_bytes(), t.decimals));
        let refund = refund.unwrap_or(payer.pubkey().to_bytes());
        let entry_header = l1_entry_header(&mint, amount, &refund, &recipient, Kind::EpochEnvelope as u32, decimals);
        let (payload, mut tape) = seal_l1_window_ticket(&ticket, &self.vault_address, &entry_header, plaintext, raw_seed)
            .map_err(|e| format!("seal_l1_window_ticket: {e:?}"))?;
        tape.zeroize();
        if payload.len() > vault::MAX_INBOX_V3_PAYLOAD {
            return Err(format!("sealed window ticket payload {} exceeds {}", payload.len(), vault::MAX_INBOX_V3_PAYLOAD));
        }
        let mut seq = h.total;
        loop {
            let ix = self.enqueue_ix(signer(payer), seq, amount, &recipient, &refund, Kind::EpochEnvelope, &payload, token);
            match self.try_send(&[ix], &[payer], HEAVY_UNITS) {
                Ok(_) => return Ok((seq, window, payload)),
                Err(Unlanded::Refused(e)) => {
                    let next_h = self.head()?;
                    if next_h.total <= seq || l1_window_of_slot(next_h.slot, next_h.window_log2()) != window || next_h.epoch != h.epoch {
                        return Err(e);
                    }
                    seq = next_h.total;
                }
                Err(e) => return Err(e.into()),
            }
        }
    }

    /// Seal and enqueue a timed kind-3 entry from a certified [`EpochKeyDescriptor::Windowed`],
    /// authenticating the descriptor against the **finalized** vault's `epoch_enc_key_hash` first
    /// and requiring the current sealing head to match that finalized epoch and key hash.
    #[allow(clippy::too_many_arguments)]
    pub fn seal_window_ticket_with_descriptor(
        &self,
        descriptor: &EpochKeyDescriptor,
        columns: &[SingleUseTicketColumn],
        recipient: Address,
        amount: u64,
        refund: Option<Address>,
        plaintext: &[u8],
        raw_seed: &[u8; 32],
        spl: Option<(Address, Address)>,
    ) -> Result<(u64, u64, Vec<u8>), String> {
        let (finalized, _) = self.finalized_custody(None)?;
        descriptor.verify_against_head(&self.vault_address, &finalized)?;
        let h = self.head()?;
        if h.epoch != finalized.epoch
            || h.epoch_key_hash != finalized.epoch_key_hash
            || h.seal_window_log2 != finalized.seal_window_log2
        {
            return Err("current vault head epoch key diverges from finalized vault anchor".into());
        }
        let keys = descriptor.as_window_keys()?;
        self.seal_window_ticket(&keys, columns, recipient, amount, refund, plaintext, raw_seed, spl)
    }

    /// Choose the prefix once. Later arrivals may require another account at
    /// submission, but must never change what the proof says.
    pub fn settlement_frame(&self, post: Address, exits: &[ExitLeaf], to: u64, certified: Option<&Certified>) -> Result<Frame, String> {
        self.frame_at(&self.head()?, post, exits, to, certified)
    }

    pub(crate) fn frame_at(&self, h: &Head, post: Address, exits: &[ExitLeaf], to: u64, certified: Option<&Certified>) -> Result<Frame, String> {
        let (chain, next) = self.prefix(h, to)?;
        h.frame(self.vault_address, post, exits, to, chain, next, certified)
    }

    /// [`Head::to_sign`] over the inbox as L1 has it.
    pub(crate) fn frame_to_sign(&self, h: &Head, post: Address, exits: &[ExitLeaf], to: u64, rotation: Option<Rotation>) -> Result<Frame, String> {
        let (chain, next) = self.prefix(h, to)?;
        h.to_sign(self.vault_address, post, exits, to, chain, next, rotation)
    }

    /// The inbox's chain at the entry before `to`, zero where the vault has taken that already, and the slot of the entry at `to`.
    fn prefix(&self, h: &Head, to: u64) -> Result<(Address, Option<u64>), String> {
        if !(h.consumed..=h.total).contains(&to) {
            return Err("invalid settlement prefix".into());
        }
        let chain = if to == h.consumed {
            [0; 32]
        } else if to == h.total {
            h.tip
        } else {
            self.inbox_record(to - 1)?.chain
        };
        let next = if to < h.total { Some(self.inbox_record(to)?.posted_slot) } else { None };
        Ok((chain, next))
    }

    fn batch_receipts(&self) -> Result<Vec<(Pubkey, L1Account)>, String> {
        let p = &self.settings()?.programs;
        p.validate_batch_keys()?;
        let mut programs = std::collections::BTreeSet::new();
        let mut found = Vec::new();
        for (program, _) in p.batch_keys() {
            if programs.insert(program) {
                let rows = self.rpc.receipts(&program.into(), &self.vault_address)?;
                found.extend(rows.into_iter().filter(|(_, a)| a.owner == program && a.data.len() >= 448
                    && p.batch_keys().any(|(owner, name)| owner == program && a.data[8..40] == name)));
            }
        }
        Ok(found)
    }

    fn receipt(&self, at: Address, escape: bool, head: &Head) -> Result<L1Account, String> {
        let p = &self.settings()?.programs;
        let a = self
            .account(&at.into())?
            .filter(|a| a.data.len() >= 448)
            .ok_or("missing or short verifier receipt")?;
        let d = &a.data;
        let pair = (a.owner, bytes_at(d, 8)?);
        let approved = if escape { pair == (p.verifier(true), p.escape_circuit) } else { p.batch_keys().any(|k| k == pair) };
        if u64_at(d, 0)? != 2
            || !approved
            || d[136..168] != self.vault_address
            || d[168..200] != head.state
            || d[392..448] != [0; 56]
        {
            return Err("receipt not checked for this circuit, vault and state".into());
        }
        Ok(a)
    }

    /// Settle the batch AND atomically close consumed inbox records in the same Solana transaction
    /// (for up to 48 extra unique accounts within Solana's 64-account V1 transaction ceiling, prioritizing
    /// forced `V3_FORCED_FEE` entries first; any overflow records beyond one transaction are closed in
    /// immediate follow-up batched transactions).
    pub fn settle_receipt(&self, receipt: Address, frame: &Frame) -> Result<u64, String> {
        let h = self.head()?;
        let ix = self.settlement_ix(receipt, frame)?;
        let (closes, overflow, _skipped_grief) = self.atomic_close_instructions(&h, frame.statement.consumed_to)?;
        self.send_settlement_bundle(ix, &closes, &overflow, frame)
    }

    /// Settle the batch without bundling `close_consumed` (useful for testing standalone / third-party closes).
    pub fn settle_receipt_only(&self, receipt: Address, frame: &Frame) -> Result<u64, String> {
        let ix = self.settlement_ix(receipt, frame)?;
        self.send_settlement_bundle(ix, &[], &[], frame)
    }

    fn close_consumed_ix(&self, seq: u64, refund: Address, taker: Address) -> Instruction {
        let accounts = vault::close_consumed_inbox_v3_accounts(
            self.vault_address,
            self.record(INBOX, seq).to_bytes(),
            refund,
            taker,
        );
        self.ix(metas(accounts), vault::encode_close_consumed_inbox_v3().to_vec())
    }

    /// Build grief-repellent `OP_CLOSE_CONSUMED_INBOX` instructions for consumed records `h.consumed..to`,
    /// prioritizing forced entries (`V3_FORCED_FEE`) first and batch-caching every record into `self.inbox_archive`
    /// in a single flush. Returns `(atomic_bundle_closes, overflow_closes, skipped_grief_forced_seqs)`.
    pub(crate) fn atomic_close_instructions(
        &self,
        h: &Head,
        to: u64,
    ) -> Result<(Vec<Instruction>, Vec<Instruction>, Vec<u64>), String> {
        if to <= h.consumed {
            return Ok((vec![], vec![], vec![]));
        }
        let taker = self.payer()?.pubkey().to_bytes();
        let outbox = self.record(OUTBOX, h.batch).to_bytes();
        let decider = self.settings()?.programs.decider;
        let mut records = Vec::new();
        for start in (h.consumed..to).step_by(MOST_ACCOUNTS) {
            let end = start.saturating_add(MOST_ACCOUNTS as u64).min(to);
            let keys: Vec<_> = (start..end).map(|i| self.record(INBOX, i)).collect();
            for (seq, acct) in (start..end).zip(self.rpc.accounts(&keys)?) {
                if let Some(a) = acct.filter(|a| a.owner == self.program_id)
                    && let Ok(r) = Record::read(seq, &a.data)
                {
                    records.push(r);
                }
            }
        }
        if records.is_empty() {
            return Ok((vec![], vec![], vec![]));
        }
        let batch_hints: Vec<ConsumedInboxRecord> = records.iter().map(ConsumedInboxRecord::from_record).collect();
        let _ = self.inbox_archive.record_inboxes_batch(&batch_hints, false);
        // Forced entries (kind != Deposit) carry `V3_FORCED_FEE`; close them first so settler captures fees atomically.
        records.sort_by_key(|r| (usize::from(r.kind == Kind::Deposit), r.seq));
        // Skip any malformed/griefing `refund_to` (executable program, vault, outbox, self record) that would revert OP_SETTLE.
        let mut candidate_refunds = Vec::new();
        let mut seen_refunds = BTreeSet::new();
        for r in &records {
            if seen_refunds.insert(r.refund) {
                candidate_refunds.push(r.refund);
            }
        }
        let mut executable_refunds = BTreeSet::new();
        for chunk in candidate_refunds.chunks(MOST_ACCOUNTS) {
            let keys: Vec<Pubkey> = chunk.iter().copied().map(Into::into).collect();
            for (&addr, acct) in chunk.iter().zip(self.rpc.accounts(&keys)?) {
                if acct.is_some_and(|a| a.executable) {
                    executable_refunds.insert(addr);
                }
            }
        }
        // Keep unique extra accounts safely within Solana's 64-account transaction limit (OP_SETTLE uses <= 8 incl. ComputeBudget).
        const MAX_EXTRA_ACCOUNTS: usize = 48;
        let mut added_accounts = BTreeSet::new();
        let mut atomic = Vec::new();
        let mut overflow = Vec::new();
        let mut skipped_grief_forced = Vec::new();
        for r in records {
            let rec_addr = self.record(INBOX, r.seq).to_bytes();
            if taker == self.vault_address
                || taker == rec_addr
                || r.refund == self.vault_address
                || r.refund == rec_addr
                || r.refund == outbox
                || r.refund == SYSTEM.to_bytes()
                || r.refund == self.program_id
                || r.refund == decider
                || executable_refunds.contains(&r.refund)
            {
                if r.kind != Kind::Deposit {
                    skipped_grief_forced.push(r.seq);
                }
                continue;
            }
            let ix = self.close_consumed_ix(r.seq, r.refund, taker);
            let new_rec = usize::from(!added_accounts.contains(&rec_addr));
            let new_ref = usize::from(r.refund != taker && !added_accounts.contains(&r.refund));
            if added_accounts.len() + new_rec + new_ref > MAX_EXTRA_ACCOUNTS {
                overflow.push(ix);
                continue;
            }
            added_accounts.insert(rec_addr);
            if r.refund != taker {
                added_accounts.insert(r.refund);
            }
            atomic.push(ix);
        }
        Ok((atomic, overflow, skipped_grief_forced))
    }

    fn settlement_ix(&self, receipt: Address, frame: &Frame) -> Result<Instruction, String> {
        let payer = self.payer()?;
        let h = self.head()?;
        let checked = self.receipt(receipt, false, &h)?;
        let d = &checked.data;
        let pin = self.settings()?.programs.batch_pin(&self.vault_address, (checked.owner, bytes_at(d, 8)?))?;
        let f = &frame.statement;
        let to = f.consumed_to;
        if h.frozen
            || frame.batch != h.batch
            || f.pre_root == f.post_root
            || d[136..392] != frame.bytes()
            || !(h.consumed..=h.total).contains(&to)
            || !(h.last_ref..=h.slot).contains(&f.l1_ref_slot)
            || to == h.consumed && f.consumed_inbox_chain != [0; 32]
            || frame.rotation.is_some_and(|r| h.epoch == u64::MAX || r.committee == [0; 32] || f.proved_committee_root == [0; 32])
            || f.next_committee_or_enc_update != frame.rotation.map_or([0; 32], |r| r.commitment())
            || f.exits_count > 2048
            || f.exits_sol_total > h.reserve
            || !(f.proved_committee_root == h.committee || f.proved_committee_root == [0; 32] && h.can_self_propose() && to > h.consumed)
        {
            return Err("receipt does not settle the current vault prefix".into());
        }
        let mut boundary = self.vault();
        let mut next = self.vault();
        if to < h.total {
            next = self.record(INBOX, to);
            if f.l1_ref_slot.saturating_sub(self.inbox_record(to)?.posted_slot) >= h.lag {
                return Err("receipt leaves an overdue inbox entry".into());
            }
            if to > h.consumed {
                boundary = self.record(INBOX, to - 1);
                if f.consumed_inbox_chain != self.inbox_record(to - 1)?.chain {
                    return Err("wrong inbox boundary".into());
                }
            }
        } else if to > h.consumed && f.consumed_inbox_chain != h.tip {
            return Err("wrong inbox tip".into());
        }
        let accounts = metas(vault::settle_v3_accounts(
            payer.pubkey().to_bytes(),
            self.vault_address,
            receipt,
            self.record(OUTBOX, h.batch).to_bytes(),
            [0; 32],
            boundary.to_bytes(),
            next.to_bytes(),
        ));
        let data = pin.encode(frame.rotation.map(|r| (r.committee, r.epoch_key_hash)));
        Ok(self.ix(accounts, data))
    }

    fn send_settlement_bundle(
        &self,
        settle_ix: Instruction,
        close_ixs: &[Instruction],
        overflow_ixs: &[Instruction],
        frame: &Frame,
    ) -> Result<u64, String> {
        let payer = self.payer()?;
        let hash = self.rpc.latest_blockhash()?;
        // Trim trailing closes only if the bundled transaction would exceed Solana's V1 packet size or 64-account cap.
        let mut count = close_ixs.len();
        let tx = loop {
            let mut ixs = Vec::with_capacity(1 + count);
            ixs.push(settle_ix.clone());
            ixs.extend_from_slice(&close_ixs[..count]);
            match signed_tx(&ixs, &[payer], HEAVY_UNITS, hash).and_then(|tx| {
                encode_transaction(&tx)?;
                if tx.message.static_account_keys().len() > 64 {
                    return Err("transaction exceeds 64 static account keys".into());
                }
                Ok(tx)
            }) {
                Ok(tx) => break tx,
                Err(_) if count > 0 => count -= 1,
                Err(e) => return Err(e),
            }
        };
        let landed_units = match self.rpc.submit(&tx) {
            Ok(units) => units,
            Err(Unlanded::Unanswered(e)) => {
                // A lost acknowledgement must not produce a second settlement.
                // Only confirmation of this exact signature settles the ambiguity.
                if matches!(self.rpc.fate(&tx.signatures[0].to_string(), &hash), Ok(Fate::Landed)) {
                    0
                } else {
                    return Err(format!("batch {} settlement {} is unconfirmed: {e}", frame.batch, tx.signatures[0]));
                }
            }
            Err(e) => return Err(e.into()),
        };
        // Immediately follow up with batched closes for any records trimmed/overflowed past Solana's 64-account tx cap.
        let remaining: Vec<Instruction> = close_ixs[count..].iter().chain(overflow_ixs.iter()).cloned().collect();
        let mut extra_units = 0u64;
        if !remaining.is_empty() {
            for chunk in remaining.chunks(20) {
                if let Ok(u) = self.send(chunk, &[payer], HEAVY_UNITS) {
                    extra_units = extra_units.saturating_add(u);
                }
            }
        }
        Ok(landed_units.saturating_add(extra_units))
    }

    /// Close the record of an entry that a batch took in. Its rent goes to whom the entry names, and the fee of a forced one to this client's payer.
    pub fn close_consumed(&self, seq: u64) -> Result<u64, String> {
        if seq >= self.head()?.consumed {
            return Err("inbox record has not been consumed".into());
        }
        let r = self.inbox_record(seq)?;
        let _ = self.inbox_archive.record_inbox(ConsumedInboxRecord::from_record(&r));
        let payer = self.payer()?;
        let ix = self.close_consumed_ix(seq, r.refund, payer.pubkey().to_bytes());
        self.send(&[ix], &[payer], CALL_UNITS)
    }

    /// Freeze the vault once its wind time is over. It has no instruction that does only that: the first entry or account to leave does it. So an entry that no batch took goes back to whoever
    /// paid it in, and the vault is frozen with it. One that cannot go back, whose owner has closed the account that it goes to, stands in nobody's way.
    pub(super) fn wind_out(&self) -> Result<u64, String> {
        let h = self.head()?;
        if h.frozen {
            return Ok(0);
        }
        if !h.can_wind_out() {
            return Err(format!("nobody may freeze the vault up to slot {}, and it is {}", h.last_settle.saturating_add(h.wind), h.slot));
        }
        let mut why = "no entry waits in the vault's queue: the first account that leaves by a proof of the last state freezes it".to_string();
        for seq in (h.consumed..h.total).take(FREEZE_TRIES) {
            match self.reclaim(seq, None) {
                Ok(units) => return Ok(units),
                Err(e) => why = format!("entry {seq} does not go back: {e}"),
            }
        }
        Err(why)
    }

    pub fn reclaim(&self, seq: u64, destination: Option<Address>) -> Result<u64, String> {
        let h = self.head()?;
        if !h.can_wind_out() || !(h.consumed..h.total).contains(&seq) {
            return Err("only a frozen, unconsumed inbox record can be reclaimed".into());
        }
        let r = self.inbox_record(seq)?;
        let record = self.record(INBOX, seq).to_bytes();
        let accounts = if r.mint != [0; 32] {
            let t = self.token(&r.mint)?;
            metas(vault::reclaim_unconsumed_spl_v3_accounts(
                self.vault_address,
                record,
                r.refund,
                t.reserve.to_bytes(),
                r.mint,
                destination.unwrap_or_else(|| t.ata(&r.refund).to_bytes()),
                t.program.to_bytes(),
            ))
        } else {
            metas(vault::reclaim_unconsumed_sol_v3_accounts(self.vault_address, record, r.refund))
        };
        self.send(&[self.ix(accounts, vault::encode_reclaim_unconsumed_inbox_v3().to_vec())], &[self.payer()?], HEAVY_UNITS)
    }

    pub fn escape_frozen(&self, receipt: Address, destination: Option<Address>) -> Result<u64, String> {
        let payer = self.payer()?;
        let h = self.head()?;
        let d = self.receipt(receipt, true, &h)?.data;
        if !h.can_wind_out() || d[312..392] != [0; 80] {
            return Err("escape requires a frozen vault and an escape receipt".into());
        }
        let (mint, recipient): (Address, Address) = (bytes_at(&d, 232)?, bytes_at(&d, 264)?);
        let decimals = u64_at(&d, 296)?;
        if decimals > 255 || (mint == [0; 32] && decimals != 0) {
            return Err("invalid escape decimals".into());
        }
        let nullifier = self.pda(&[b"SSQESCAP", &self.vault_address, &d[200..232]]);
        let by = payer.pubkey().to_bytes();
        let accounts = if mint != [0; 32] {
            let t = self.token(&mint)?;
            if decimals != u64::from(t.decimals) {
                return Err("wrong escape decimals".into());
            }
            metas(vault::escape_frozen_spl_v3_accounts(
                by,
                self.vault_address,
                receipt,
                nullifier.to_bytes(),
                destination.unwrap_or_else(|| t.ata(&recipient).to_bytes()),
                [0; 32],
                t.reserve.to_bytes(),
                mint,
                t.program.to_bytes(),
            ))
        } else {
            metas(vault::escape_frozen_sol_v3_accounts(by, self.vault_address, receipt, nullifier.to_bytes(), recipient, [0; 32]))
        };
        self.send(&[self.ix(accounts, vault::encode_escape_frozen_v3().to_vec())], &[payer], HEAVY_UNITS)
    }

    pub(super) fn outbox(&self, seq: u64) -> Result<Option<vault::BatchOutboxV3>, String> {
        let Some(a) = self.account(&self.record(OUTBOX, seq))? else {
            return Ok(None);
        };
        if a.owner != self.program_id {
            return Err("wrong outbox owner".into());
        }
        vault::BatchOutboxV3::from_bytes(&a.data).map(Some).ok_or_else(|| "invalid outbox".into())
    }

    fn tree_for_exit<'a>(&self, seq: u64, exits: &'a [ExitLeaf], index: usize) -> Result<ExitTreeV3<'a>, String> {
        exits.get(index).ok_or("no such exit")?;
        ExitTreeV3::new(&self.vault_address, seq, exits).ok_or_else(|| "wrong exit count".into())
    }

    fn claim_parts(
        &self,
        tree: &ExitTreeV3<'_>,
        index: usize,
    ) -> Result<(Vec<AccountMeta>, [u8; vault::CLAIM_EXIT_V3_IX_LEN]), String> {
        let seq = tree.batch_seq();
        tree.exits().get(index).ok_or("no such exit")?;
        // Never retain the outbox with the tree. Another claimant can change
        // the bitmap or close the outbox between consecutive submissions.
        let record = self.outbox(seq)?.ok_or("no outstanding exits")?;
        claim_for_record(&self.vault_address, self.record(OUTBOX, seq).to_bytes(), tree, index, &record)
    }

    /// For a call, recover only its SOL, from a frozen vault. Calls of a vault that may still settle use `invoke_exit`.
    pub fn claim_exit(&self, seq: u64, exits: &[ExitLeaf], index: usize, destination: Option<Address>) -> Result<u64, String> {
        let tree = self.tree_for_exit(seq, exits, index)?;
        self.claim_prepared_exit(&tree, index, destination)
    }

    /// Pay a single exit while reusing the immutable paths of a settlement.
    pub fn claim_prepared_exit(&self, tree: &ExitTreeV3<'_>, index: usize, destination: Option<Address>) -> Result<u64, String> {
        let (mut accounts, data) = self.claim_parts(tree, index)?;
        let x = &tree.exits()[index];
        if x.call_hash != [0; 32] && (x.mint != [0; 32] || x.decimals != 0 || !self.head()?.frozen) {
            return Err("only native call exits of a frozen vault can bypass the trampoline".into());
        }
        if x.mint != [0; 32] {
            let t = self.token(&x.mint)?;
            if x.decimals != u64::from(t.decimals) {
                return Err("wrong exit decimals".into());
            }
            let owner = accounts[2].pubkey;
            let dest = destination.unwrap_or_else(|| t.ata(owner.as_array()).to_bytes());
            accounts = metas(vault::claim_exit_spl_v3_accounts(
                self.vault_address,
                accounts[1].pubkey.to_bytes(),
                dest,
                accounts[3].pubkey.to_bytes(),
                t.reserve.to_bytes(),
                x.mint,
                t.program.to_bytes(),
            ));
        }
        self.send(&[self.ix(accounts, data.to_vec())], &[self.payer()?], HEAVY_UNITS)
    }

    /// The caller PDA, when used, is already among the accounts named by the call.
    pub fn invoke_exit(
        &self,
        seq: u64,
        exits: &[ExitLeaf],
        index: usize,
        from: &Address,
        call: &[u8],
        target: Address,
        extra: Vec<AccountMeta>,
    ) -> Result<u64, String> {
        let tree = self.tree_for_exit(seq, exits, index)?;
        self.invoke_prepared_exit(&tree, index, from, call, target, extra)
    }

    /// Invoke a settled call using the same paths as native and token claims.
    pub fn invoke_prepared_exit(
        &self,
        tree: &ExitTreeV3<'_>,
        index: usize,
        from: &Address,
        call: &[u8],
        target: Address,
        extra: Vec<AccountMeta>,
    ) -> Result<u64, String> {
        let (mut accounts, claim) = self.claim_parts(tree, index)?;
        let tramp = Pubkey::new_from_array(self.trampoline_program_id.ok_or("no trampoline")?);
        let extra = call_accounts(call, target, extra)?;
        if ledger_run::bytes(&vault::call_digest(from, call)) != tree.exits()[index].call_hash {
            return Err("call does not match the settled preimage".into());
        }
        let signer = Pubkey::find_program_address(&[vault::TRAMPOLINE_SEED, &self.vault_address], &tramp).0;
        accounts.extend([ro(signer), ro(self.program()), ro(target.into())]);
        accounts.extend(extra);
        let data = vault::encode_trampoline_v3(&claim, from, call);
        self.send(&[Instruction { program_id: tramp, accounts, data }], &[self.payer()?], HEAVY_UNITS)
    }
}

impl<R: L1Rpc> VaultClient<R> {
    /// The committee of a vault that holds the stake pool's `SSQROSTR` head. That head is a chain over every
    /// bond, unbond and conviction, and `stake.so` moves it whenever a voter's key or bonded stake changes. So
    /// the pool read alike before and after one scan of its staker records is one state of the table. Each
    /// seat must be a staker that is not convicted, with the same key and the same bonded stake, and each such
    /// staker with a bond must be a seat: the certificate's denominator is then the pool's whole active stake.
    pub fn staked_qax_committee(&self, roster: AnchorRoster, params: Params, kinds: Kinds) -> Result<QAxCommittee, String> {
        let mut committee = QAxCommittee::direct(roster, params, kinds)?;
        let pool = self.stake_pool()?;
        let program = self.settings()?.programs.stake;
        let snapshot = || -> Result<vault::StakePoolV3, String> {
            self.account(&pool)?
                .filter(|a| a.owner == program)
                .and_then(|a| vault::StakePoolV3::from_bytes(&a.data))
                .filter(|p| p.vault == self.vault_address && p.mint == self.mint.to_bytes())
                .ok_or_else(|| "invalid QAx stake pool".into())
        };
        let before = snapshot()?;
        let records: BTreeMap<_, _> = self.clean_stakers()?.into_iter().map(|s| (s.key, s)).collect();
        if before != snapshot()? || before.committee_root == [0; 32] {
            return Err("the stake pool moved while it was read, or has no bond".into());
        }
        let seats = &committee.roster.seats;
        for seat in seats {
            let record = records.get(&seat.voter_ed25519).ok_or("unbonded QAx voter")?;
            if record.convicted || record.bonded != seat.stake || seat.qax_key.as_deref() != Some(ledger_run::bytes(&record.vrf).as_slice()) {
                return Err("QAx key or stake differs from the voter's bond".into());
            }
        }
        // Voters are distinct, so the seats are as many records. Any other bonded record is a voter left out.
        let bonded = records.values().filter(|r| !r.convicted && r.bonded != 0).count();
        if bonded != seats.len() || before.total_active_stake != committee.roster.active_stake() {
            return Err("the QAx table leaves out bonded stake".into());
        }
        committee.root = before.committee_root;
        Ok(committee)
    }

    fn stake_pool(&self) -> Result<Pubkey, String> {
        Ok(self.settings()?.programs.pool(&self.vault_address, self.mint.as_array()))
    }

    fn seat(&self, key: &Address) -> Result<Pubkey, String> {
        Ok(Pubkey::find_program_address(&[b"SSQSTAKR", self.stake_pool()?.as_ref(), key], &self.settings()?.programs.stake.into()).0)
    }

    fn decode_seat(&self, at: Pubkey, a: &L1Account) -> Result<Staker, String> {
        let r = vault::StakerRecordV3::from_bytes(&a.data).ok_or("invalid stake account")?;
        let key = r.voter_ed25519;
        if a.owner != self.settings()?.programs.stake || r.stake_pool != self.stake_pool()?.to_bytes() || at != self.seat(&key)? {
            return Err("wrong stake record".into());
        }
        Ok(Staker {
            key,
            to: key,
            bonded: r.bonded_amount,
            behind: r.bonded_amount,
            payout: associated_token_address(&r.operator_owner, self.mint.as_array()),
            vrf: dsig_solana_wire::claim_run::dg(&r.qax_or_enc_pubkey),
            unbonding: r.unbonding_amount,
            release: r.release_slot,
            convicted: r.convicted,
            ..Staker::default()
        })
    }

    pub(super) fn clean_staker(&self, key: &Address) -> Result<Option<Staker>, String> {
        let at = self.seat(key)?;
        self.account(&at)?.map(|a| self.decode_seat(at, &a)).transpose()
    }

    pub(super) fn clean_stakers(&self) -> Result<Vec<Staker>, String> {
        let pool = self.stake_pool()?;
        let mut all = vec![];
        for (at, a) in self.rpc.owned(&self.settings()?.programs.stake.into(), 184)? {
            if a.data.get(8..40) == Some(pool.as_ref()) {
                all.push(self.decode_seat(at, &a)?);
            }
        }
        let keys = &self.settings()?.producers;
        all.sort_by_key(|s| (keys.iter().position(|k| k == &s.key).unwrap_or(usize::MAX), s.key));
        let mut extra = keys.len();
        for s in &mut all {
            s.place = keys.iter().position(|k| k == &s.key).unwrap_or_else(|| {
                extra += 1;
                extra - 1
            }) as u32;
        }
        Ok(all)
    }

    pub(super) fn tidy_inbox(&self) -> Result<u64, String> {
        let end = self.head()?.consumed;
        let mut units = 0;
        for seq in end.saturating_sub(MOST_ACCOUNTS as u64)..end {
            if self.account(&self.record(INBOX, seq))?.is_some() {
                units += self.close_consumed(seq)?;
            }
        }
        Ok(units)
    }

    fn pending(&self, h: &Head) -> Result<Vec<L1DepositWire>, String> {
        let mut waiting = vec![];
        for start in (h.consumed..h.total).step_by(MOST_ACCOUNTS) {
            let keys: Vec<_> = (start..start.saturating_add(MOST_ACCOUNTS as u64).min(h.total)).map(|i| self.record(INBOX, i)).collect();
            for (seq, account) in (start..).zip(self.rpc.accounts(&keys)?) {
                if h.frozen && account.is_none() {
                    continue;
                }
                let a = account.filter(|a| a.owner == self.program_id).ok_or("missing pending inbox entry")?;
                let r = Record::read(seq, &a.data)?;
                waiting.push(r.wire_in(h.allow_forced_public_tx));
            }
        }
        Ok(waiting)
    }

    pub(super) fn observe_clean(&self) -> Result<L1VaultSnapshot, String> {
        use panzk_zkvm::solana_squared::solana_key;
        let settings = self.settings()?;
        let keys = [self.vault(), SYSVAR_CLOCK, self.stake_pool()?, self.bond_account, self.mint, self.finder_tokens];
        for _ in 0..LOOKS {
            let mut read = self.rpc.accounts(&keys)?.into_iter();
            let vault = read.next().flatten().ok_or("missing vault")?;
            let vault_lamports = vault.lamports;
            let v = self.of_vault(Some(vault))?;
            let clock = read.next().flatten().ok_or("missing clock")?;
            let h = self.decode_head(&v, u64_at(&clock.data, 0)?)?;
            let pool = read
                .next()
                .flatten()
                .filter(|a| a.owner == settings.programs.stake)
                .and_then(|a| vault::StakePoolV3::from_bytes(&a.data))
                .filter(|p| {
                    p.vault == self.vault_address
                        && p.mint == self.mint.to_bytes()
                        && p.unbond_slots == settings.unbond
                        && p.min_bond == settings.minimum
                })
                .ok_or("stake pool differs from the manifest")?;
            let staked = pool.total_active_stake;
            let bonds = read.next().flatten().ok_or("missing bond escrow")?;
            let mint = read.next().flatten().ok_or("missing stake mint")?;
            if bonds.owner != mint.owner
                || !matches!(Pubkey::new_from_array(mint.owner), TOKEN | TOKEN_2022)
                || bonds.data.len() < 165
                || bonds.data[..32] != pool.mint
                || bonds.data[32..64] != self.stake_pool()?.to_bytes()
                || u64_at(&bonds.data, 64)? < staked
            {
                return Err("wrong or underfunded bond escrow".into());
            }
            let finder = read.next().flatten();
            let seats = self.clean_stakers()?;
            let staker = seats.iter().find(|s| s.key == self.staker).copied().unwrap_or_default();
            // A conviction leaves the record there for good, with nothing in it and no way to bond under its key again. It is no stake any more: a voter that is in this list still has something that
            // the program can take, also one that unbonds and waits for its release.
            let stakers: Vec<_> =
                seats.iter().filter(|s| !s.convicted).map(|s| Stake { key: s.key, vrf: s.vrf, bonded: s.bonded, place: s.place }).collect();
            // Count every bond against escrow. The rolling pool head also catches
            // two changes that cancel in the sum while we scan the accounts.
            let after = self.account(&keys[2])?.filter(|a| a.owner == settings.programs.stake)
                .and_then(|a| vault::StakePoolV3::from_bytes(&a.data));
            if after.as_ref() != Some(&pool) || stakers.iter().try_fold(0u64, |sum, s| sum.checked_add(s.bonded)) != Some(staked) {
                continue;
            }
            let table = table_of(&stakers);
            let epoch = samasika::epoch_of(h.slot.saturating_sub(settings.begins) / settings.slot_len.max(1));
            // stake.so checks the voter signature on record creation. Only
            // registered producers can use those records to vote. Preserve
            // every record above for withdrawals and watchtower evidence.
            let (active, voters, stood) = if self.stakers.is_some() {
                let roster = &settings.producers;
                let (weights, total) = panzk_zkvm::solana_squared::operator::voting_stakes(roster, stakers.iter().map(|s| (s.key, s.bonded)))
                    .ok_or("duplicate producer, duplicate stake record or stake overflow")?;
                let eligible: Vec<_> = stakers.iter().filter(|s| roster.get(s.place as usize) == Some(&s.key)).cloned().collect();
                let active = EpochTable { epoch, root: table_of(&eligible).root(), total, left: total };
                let voters = eligible.iter().map(|s| Voter { key: s.key, weights: vec![(epoch, weights[s.place as usize])] }).collect();
                (active, voters, vec![(epoch, eligible)])
            } else {
                let active = EpochTable { epoch, root: table.root(), total: staked, left: staked };
                let voters = stakers.iter().map(|s| Voter { key: s.key, weights: vec![(epoch, s.bonded)] }).collect();
                (active, voters, vec![])
            };
            let pending_deposits = match self.pending(&h) {
                Ok(records) => records,
                Err(_) if self.head()?.consumed != h.consumed => continue,
                Err(e) => return Err(e),
            };
            let mut handoff = settings.handoff;
            if self.stakers.is_none() {
                handoff.epoch = h.epoch;
                // Another key of the same members is the same roster to who goes by that.
                if h.committee != settings.committee {
                    handoff.members_root = h.committee;
                }
            }
            // A key of a window goes out only by a finalized clock. This is one question more, so it is asked while an entry may wait for that: some hours after the last one was seen, or since the start.
            let looks = &self.looks_for_sealed;
            if looks.load(Ordering::Relaxed) == 0 || pending_deposits.iter().any(|d| d.kind == vault::KIND_SEAL) {
                looks.store(h.slot.saturating_add(SEALED_WAITS), Ordering::Relaxed);
            }
            let (final_slot, final_total) = if h.slot <= looks.load(Ordering::Relaxed) {
                self.finalized_custody(None).map_or((0, 0), |(f, _)| (f.slot, f.total))
            } else {
                (0, 0)
            };
            // v3 keeps no header history, epoch tables or separate certified tip.
            return Ok(L1VaultSnapshot {
                slot: h.slot,
                vault_lamports,
                rent_exempt_minimum: self.rpc.rent_exempt_minimum(VAULT_LEN)?,
                roster: BridgeHandoffWire::from_handoff(&handoff),
                state: solana_key(&h.state).to_vec(),
                trail: [0; 32],
                seq: h.batch,
                settled: vec![],
                deposits_total_count: h.total,
                inbox: h.consumed,
                inbox_chain: if h.total == h.consumed { h.tip } else { [0; 32] },
                lease_slots: h.lag,
                log_seq: 0,
                genesis: settings.begins,
                slot_len: settings.slot_len,
                tip_hex: hex::encode(Tip::GENESIS.to_bytes()),
                density: 0,
                min_bond: pool.min_bond,
                staked,
                stakers,
                tables: vec![active],
                stood,
                voters,
                certified: None,
                staker: self.staker,
                table_root: ledger_run::bytes(&table.root()),
                bonded: staker.bonded,
                unbonding: staker.unbonding,
                release_slot: staker.release,
                convicted: staker.convicted,
                wind_slots: h.wind,
                window: h.lag,
                allow_forced_public_tx: h.allow_forced_public_tx,
                last_settled_slot: h.last_settle,
                last_inbox_progress_slot: h.last_inbox_progress_slot,
                last_ref: h.last_ref,
                force_slots: h.force,
                final_slot,
                final_total,
                vault_epoch: h.epoch,
                frozen: h.frozen,
                reclaimed: 0,
                escaped: 0,
                execution: settings.execution,
                dregg_supply: u64_at(&mint.data, 36)?,
                finder_dregg: finder.map_or(Ok(0), |a| u64_at(&a.data, 64))?,
                pending_deposits,
            });
        }
        Err("inbox or stake pool moved during every read".into())
    }
}

impl<R: L1Rpc> VaultClient<R> {
    fn stake_ix<const N: usize>(&self, accounts: [V3AccountMeta; N], data: impl Into<Vec<u8>>) -> Result<Instruction, String> {
        Ok(Instruction { program_id: self.settings()?.programs.stake.into(), accounts: metas(accounts), data: data.into() })
    }

    pub(super) fn bond(&self, amount: u64, vrf: &[u64; 4], voter: &Address) -> Result<u64, String> {
        self.bond_signed(amount, vrf, voter, None, None)
    }

    /// A separate voter approves creation of its own record. Later
    /// transactions from the same operator may add to that record.
    pub fn bond_for(&self, amount: u64, vrf: &[u64; 4], voter: &Keypair) -> Result<u64, String> {
        self.bond_signed(amount, vrf, voter.pubkey().as_array(), Some(voter), None)
    }

    /// Open a pool on behalf of a voter when the operator, voter and
    /// authorized vault opener are three distinct signers.
    pub fn open_stake_pool(&self, amount: u64, vrf: &[u64; 4], voter: &Keypair, authority: &Keypair) -> Result<u64, String> {
        self.bond_signed(amount, vrf, voter.pubkey().as_array(), Some(voter), Some(authority))
    }

    pub(crate) fn bond_ix(&self, owner: Pubkey, voter: &Address, amount: u64, vrf: &[u64; 4]) -> Result<Instruction, String> {
        let s = self.settings()?;
        let token = self.token(self.mint.as_array())?;
        let accounts = vault::stake_bond_v3_accounts(
            owner.to_bytes(),
            self.vault_address,
            self.stake_pool()?.to_bytes(),
            self.seat(voter)?.to_bytes(),
            token.ata(owner.as_array()).to_bytes(),
            self.bond_account.to_bytes(),
            self.mint.to_bytes(),
            token.program.to_bytes(),
            SYSTEM.to_bytes(),
        );
        let data = vault::encode_stake_bond_v3(amount, s.unbond, s.minimum, voter, &ledger_run::bytes(vrf), &[0; 16]);
        self.stake_ix(accounts, data)
    }

    fn bond_signed(
        &self,
        amount: u64,
        vrf: &[u64; 4],
        voter: &Address,
        approval: Option<&Keypair>,
        authority: Option<&Keypair>,
    ) -> Result<u64, String> {
        let key = self.operator()?;
        let mut ix = self.bond_ix(key.pubkey(), voter, amount, vrf)?;
        let mut by = vec![key];
        if approval.is_none() && voter != key.pubkey().as_array() && self.clean_staker(voter)?.is_none() {
            return Err("a new voter must sign its first bond with bond_for".into());
        }
        for k in [approval, authority].into_iter().flatten() {
            if !by.iter().any(|s| s.pubkey() == k.pubkey()) {
                ix.accounts.push(AccountMeta::new_readonly(k.pubkey(), true));
                by.push(k);
            }
        }
        self.send(&[ix], &by, HEAVY_UNITS)
    }

    pub(super) fn unbond(&self, amount: u64) -> Result<u64, String> {
        self.unbond_for(&self.staker, amount)
    }

    pub fn unbond_for(&self, voter: &Address, amount: u64) -> Result<u64, String> {
        let key = self.operator()?;
        let accounts =
            vault::stake_unbond_v3_accounts(key.pubkey().to_bytes(), self.stake_pool()?.to_bytes(), self.seat(voter)?.to_bytes());
        self.send(&[self.stake_ix(accounts, vault::encode_stake_unbond_v3(amount))?], &[key], CALL_UNITS)
    }

    pub(super) fn withdraw(&self, voter: &Address) -> Result<u64, String> {
        self.withdraw_to(voter, None)
    }

    /// The cold operator signs both the recipient and the exact token
    /// account. The voter has no role in selecting either.
    pub fn withdraw_to(&self, voter: &Address, payee: Option<&Address>) -> Result<u64, String> {
        self.send(&[self.withdrawal_ix(voter, payee)?], &[self.operator()?], HEAVY_UNITS)
    }

    pub(crate) fn withdrawal_ix(&self, voter: &Address, payee: Option<&Address>) -> Result<Instruction, String> {
        self.withdrawal_from(self.operator()?.pubkey(), voter, payee)
    }

    fn withdrawal_from(&self, owner: Pubkey, voter: &Address, payee: Option<&Address>) -> Result<Instruction, String> {
        let data = match payee {
            None => vault::encode_stake_withdraw_v3().to_vec(),
            Some(recipient) if *recipient == [0; 32] => return Err("a zero withdrawal payee".into()),
            Some(recipient) => vault::encode_stake_withdraw_to_v3(recipient).to_vec(),
        };
        let token = self.token(self.mint.as_array())?;
        let accounts = vault::stake_withdraw_v3_accounts(
            owner.to_bytes(),
            self.stake_pool()?.to_bytes(),
            self.seat(voter)?.to_bytes(),
            self.bond_account.to_bytes(),
            token.ata(payee.unwrap_or(owner.as_array())).to_bytes(),
            self.mint.to_bytes(),
            token.program.to_bytes(),
        );
        self.stake_ix(accounts, data)
    }

    /// Take the bond of `voter` for two seals of one number, of the vault's log or of a batch. The record is by the key that votes, whoever paid for the bond, and the pool's own escrow pays the finder
    /// and burns the rest: nothing of the vault's custody is named. The two signatures are the first instruction, which the program reads by that place, and the limit on units comes after both.
    pub(super) fn slash_equivocation(&self, voter: &Address, evidence: &Evidence) -> Result<u64, String> {
        let Evidence::DoubleSeal(pair) = evidence else {
            return Err("the stake program requires DoubleSeal evidence".into());
        };
        // The program takes a record once. Whoever shows it the same again, as two watchtowers that both saw it do, would pay for a transaction that fails.
        if self.clean_staker(voter)?.ok_or("no stake to take")?.convicted {
            return Err("the bond of this voter was taken before".into());
        }
        let signed = pair.each_ref().map(|(seal, sig)| (*voter, *sig, seal.to_bytes().to_vec()));
        let token = self.token(self.mint.as_array())?;
        let accounts = vault::stake_slash_equivocation_v3_accounts(
            self.stake_pool()?.to_bytes(),
            self.seat(voter)?.to_bytes(),
            self.bond_account.to_bytes(),
            self.finder_tokens.to_bytes(),
            self.mint.to_bytes(),
            token.program.to_bytes(),
            SYSVAR_INSTRUCTIONS.to_bytes(),
        );
        self.send(
            &[ed25519_ix(&signed)?, self.stake_ix(accounts, vault::encode_stake_slash_equivocation_v3(0))?],
            &[self.payer()?],
            HEAVY_UNITS,
        )
    }
}

pub(super) fn call_accounts(bytes: &[u8], target: Address, extra: Vec<AccountMeta>) -> Result<Vec<AccountMeta>, String> {
    let call = vault::Call::read(bytes).ok_or("malformed call exit")?;
    let named: Vec<_> = call.accounts().map(|(key, w)| if w { rw((*key).into()) } else { ro((*key).into()) }).collect();
    if *call.program != target || (!extra.is_empty() && extra != named) {
        return Err("target or accounts differ from the call".into());
    }
    Ok(named)
}

impl<R: L1Rpc> VaultClient<R> {
    /// Submit a permissionless proof even when the committee stopped
    /// publishing headers. The verifier and the vault authorize the advance.
    pub fn settle_pending(&self) -> Result<u64, String> {
        let h = self.head()?;
        if !h.can_self_propose() {
            return Ok(0);
        }
        let records = self.batch_receipts()?;
        let mut candidates: Vec<_> = records
            .into_iter()
            .filter_map(|(key, a)| {
                let d = &a.data;
                if u64_at(d, 0).ok()? != 2 || d[392..448] != [0; 56]
                {
                    return None;
                }
                let f = vault::SettleStatementV3::from_bytes(d[136..392].try_into().ok()?)?;
                (f.instance_id == self.vault_address
                    && f.pre_root == h.state
                    && f.post_root != h.state
                    && f.proved_committee_root == [0; 32]
                    && f.next_committee_or_enc_update == [0; 32]
                    && f.consumed_to > h.consumed
                    && f.consumed_to <= h.total
                    && (h.last_ref..=h.slot).contains(&f.l1_ref_slot))
                .then_some((key, f))
            })
            .collect();
        candidates.sort_unstable_by_key(|(_, f)| std::cmp::Reverse((f.consumed_to, f.l1_ref_slot)));
        // A receipt might leave a record past its lag limit. Try the other
        // prefixes before giving up, but submit at most one transaction.
        let mut last = None;
        for (key, statement) in candidates {
            let frame = Frame { batch: h.batch, statement, rotation: None };
            match self.settlement_ix(key.to_bytes(), &frame) {
                Ok(ix) => {
                    let (closes, overflow, _skipped) = self.atomic_close_instructions(&h, frame.statement.consumed_to)?;
                    return self.send_settlement_bundle(ix, &closes, &overflow, &frame);
                }
                Err(e) => last = Some(e),
            }
        }
        last.map_or(Ok(0), Err)
    }

    /// Settle a batch that the committee certified, by a receipt that an external prover left for its
    /// statement. The receipt carries only the commitment of a handover: the two successors are read from
    /// the inputs that the quorum sealed.
    pub fn settle_certified(&self, batch: &crate::book::Assembled, committee: &QAxCommittee, wire: &SealWire) -> Result<u64, String> {
        let certified = batch.certified(committee, wire)?;
        self.settle_prepared(&batch.root_public_frame(self, Some(&certified))?)
    }

    /// A proof may have been checked by another node. Submit its exact slot,
    /// after matching every other public word against our batch.
    pub(super) fn settle_prepared(&self, frame: &Frame) -> Result<u64, String> {
        let receipts = self.batch_receipts()?;
        let head = self.head()?;
        for (key, a) in receipts {
            let d = &a.data;
            if u64_at(d, 0)? != 2 || d[392..448] != [0; 56] {
                continue;
            }
            let mut expected = *frame;
            expected.statement.l1_ref_slot = u64_at(d, 384)?;
            if expected.statement.proved_committee_root == [0; 32] && d[312..344] == head.committee {
                expected.statement.proved_committee_root = head.committee;
            }
            if d[136..392] == expected.bytes() && (head.last_ref..=frame.statement.l1_ref_slot).contains(&expected.statement.l1_ref_slot) {
                return self.settle_receipt(key.to_bytes(), &expected);
            }
        }
        Err(format!(
            "waiting for a checked external proof for batch {} ({} inbox entries consumed)",
            head.batch, frame.statement.consumed_to
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn custody_inbox_kinds_keep_the_original_link() {
        let mut prev = [0; 32];
        for kind in 0..=3 {
            let payload = [7, 8, 9];
            let hash = vault::inbox_payload_hash_v3(&HostKeccak256, &payload);
            let seq = u64::from(kind);
            let chain = vault::inbox_chain_link_v3(&HostKeccak256, &prev, seq, 17, &[0; 32], 9, &[3; 32], &[4; 32], kind, 0, &hash);
            let r = vault::InboxRecordV3 {
                seq, posted_slot: 17, mint: [0; 32], amount: 9, refund_to: [3; 32], l2_recipient: [4; 32],
                kind, decimals: 0, payload_hash: hash, chain,
            };
            let data = [r.header_to_bytes().as_slice(), &payload].concat();
            let wire = Record::read(seq, &data).unwrap().wire();
            let saved = serde_json::to_vec(&wire).unwrap();
            let restored: L1DepositWire = serde_json::from_slice(&saved).unwrap();
            assert_eq!(restored.custody_record().unwrap(), r);
            prev = chain;
        }
    }

    #[test]
    fn prepared_exit_uses_the_latest_outbox_and_the_same_wire_bytes() {
        let address = [1; 32];
        let exits = [Exit::pay(vault::SETTLER, 111), Exit::pay([3; 32], 222)];
        let tree = payout_tree(&address, 7, &exits).unwrap();
        let mut record = vault::BatchOutboxV3 {
            exits_merkle_root: tree.root(),
            opener: [4; 32],
            exits_count: 2,
            claimed_count: 0,
            claimed_bitmap: [0; 256],
        };
        let parts = |i, r: &vault::BatchOutboxV3| claim_for_record(&address, [2; 32], &tree, i, r);
        for (i, x) in tree.exits().iter().enumerate() {
            let (accounts, bytes) = parts(i, &record).unwrap();
            let (_, path) = vault::exit_v3_proof(&HostKeccak256, &address, tree.exits(), i);
            assert_eq!(bytes, vault::encode_claim_exit_v3(7, i as u64, x, &path));
            assert_eq!(accounts[2].pubkey.to_bytes(), if i == 0 { record.opener } else { x.recipient });
        }
        assert!(parts(2, &record).is_err());
        assert!(claim_for_record(&[8; 32], [2; 32], &tree, 0, &record).is_err());
        // The same leaves in another batch have the same root. The outbox
        // account and the batch encoded in the claim must both change.
        let later = payout_tree(&address, 8, &exits).unwrap();
        assert_eq!(later.root(), tree.root());
        let (accounts, bytes) = claim_for_record(&address, [6; 32], &later, 0, &record).unwrap();
        assert_eq!(accounts[1].pubkey.to_bytes(), [6; 32]);
        assert_eq!(bytes[1..9], 8u64.to_le_bytes());
        assert_eq!(bytes[9..], parts(0, &record).unwrap().1[9..]);
        record.opener = [5; 32];
        assert_eq!(parts(0, &record).unwrap().0[2].pubkey.to_bytes(), record.opener);
        record.claimed_bitmap[0] = 1;
        record.claimed_count = 1;
        assert!(parts(0, &record).is_err());
        assert!(parts(1, &record).is_ok());
        record.exits_count = 3;
        assert!(parts(1, &record).is_err());
        record.exits_count = 2;
        record.exits_merkle_root[31] ^= 1;
        assert!(parts(1, &record).is_err());
    }

    #[test]
    fn prefix_time_is_chosen_before_proving() {
        let h = Head {
            state: [1; 32],
            committee: [2; 32],
            epoch_key_hash: [0; 32],
            epoch: 1,
            batch: 5,
            total: 9,
            tip: [5; 32],
            consumed: 7,
            last_ref: 30,
            last_settle: 54,
            last_inbox_progress_slot: 35,
            lag: 5,
            allow_forced_public_tx: false,
            force: 20,
            wind: 100,
            reserve: 700,
            forced_fee: 0,
            seal_window_log2: 0,
            frozen: false,
            slot: 55,
        };
        let frame = |head: Head, to, next| head.frame([3; 32], [4; 32], &[], to, if to == 7 { [0; 32] } else { [5; 32] }, next, None);
        let a = frame(h, 8, Some(33)).unwrap();
        assert_eq!(a.statement.l1_ref_slot, 37);
        assert_eq!(a.statement.proved_committee_root, h.committee);
        assert_eq!(a.statement.to_bytes()[240..248], 8u64.to_le_bytes());
        assert_eq!(a.statement.to_bytes()[248..], 37u64.to_le_bytes());
        assert!(frame(h, 8, Some(25)).is_err());
        assert!(frame(h, 8, None).is_err());
        assert!(frame(h, 10, None).is_err());
        let late = Head { slot: 56, ..h };
        assert_eq!(frame(late, 8, Some(33)).unwrap().statement.proved_committee_root, [0; 32]);
        assert_eq!(frame(late, 7, Some(33)).unwrap().statement.proved_committee_root, h.committee);
        assert_eq!(frame(late, 9, None).unwrap().statement.l1_ref_slot, 56);
        let seal = |seq| finality::AnchorSeal { vault: [1; 32], log_seq: seq, inputs_root: [8; 32], zoda_da_root: [9; 32] };
        let certified = |root, seq, committee| Certified { root, vault: [3; 32], seal: seal(seq), rotation: Some(Rotation { committee, epoch_key_hash: [7; 32] }) };
        let rotate = |head: Head, c: &Certified| head.frame([3; 32], [4; 32], &[], 9, head.tip, None, Some(c));
        // Past the force window a certified batch still names its committee, and commits to both successors.
        let handed = rotate(late, &certified(late.committee, late.batch, [4; 32])).unwrap();
        assert_eq!(handed.statement.proved_committee_root, late.committee);
        assert_eq!(handed.rotation, Some(Rotation { committee: [4; 32], epoch_key_hash: [7; 32] }));
        assert_eq!(handed.statement.next_committee_or_enc_update, vault::rotation_update_hash_v3(&HostKeccak256, &[4; 32], &[7; 32]));
        assert!(rotate(late, &certified(late.committee, late.batch, [0; 32])).is_err());
        assert!(rotate(Head { epoch: u64::MAX, ..late }, &certified(late.committee, late.batch, [4; 32])).is_err());
        // A certificate of another committee, another batch or another vault makes no statement.
        assert!(rotate(late, &certified([6; 32], late.batch, [4; 32])).is_err());
        assert!(rotate(late, &certified(late.committee, late.batch + 1, [4; 32])).is_err());
        assert!(late.frame([5; 32], [4; 32], &[], 9, late.tip, None, Some(&certified(late.committee, late.batch, [4; 32]))).is_err());
        assert!(rotate(Head { committee: [0; 32], ..late }, &certified([0; 32], late.batch, [4; 32])).is_err());
        // Without one nothing hands over, whatever the vault's clock says.
        assert_eq!(frame(late, 9, None).unwrap().rotation, None);
        assert_eq!(frame(late, 9, None).unwrap().statement.next_committee_or_enc_update, [0; 32]);
        // Equal windows must leave a chance to make progress until a reclaim freezes the vault.
        let expired = Head { wind: h.force, last_settle: h.last_inbox_progress_slot, ..late };
        assert!(expired.can_wind_out() && expired.can_self_propose());
        assert!(!Head { frozen: true, ..expired }.can_self_propose());
        assert!(frame(Head { frozen: true, ..h }, 8, Some(33)).is_err());
        assert!(frame(Head { state: [4; 32], ..h }, 8, Some(33)).is_err());
    }

    #[test]
    fn every_exit_of_a_batch_has_a_custody_leaf() {
        use dsig_solana_wire::ledger_run::Crossing;
        let (back, to) = ([9; 32], [7; 32]);
        let given_back = Exit::of(&Crossing::given_back(dsig_solana_wire::claim_run::dg(&back), 1_000, 41));
        assert_eq!(given_back.kind, ledger_run::BACK);
        let call = Exit { recipient: to, amount: 5, kind: ledger_run::CALL, data: [1, 2, 3, 4] };
        let account = Exit { recipient: to, amount: 6, kind: ledger_run::ACCOUNT, data: [5, 6, 7, 8] };
        let settler = Exit::pay(vault::SETTLER, 3);
        let mint = [0x4d; 32];
        let tokens = Exit::of(&Crossing::token_back(dsig_solana_wire::claim_run::dg(&vault::SETTLER), 70_000, 6, dsig_solana_wire::claim_run::dg(&mint)));
        let l = leaves(&[given_back, call, account, settler, Exit::pay(to, 2), tokens]).unwrap();
        // What the place of another key sent back is lamports for whom the entry named.
        assert_eq!(l[0], ExitLeaf { mint: [0; 32], amount: 1_000, decimals: 0, recipient: back, call_hash: [0; 32] });
        assert_eq!(l[1].call_hash, ledger_run::bytes(&[1, 2, 3, 4]));
        assert_eq!(l[2], ExitLeaf { mint: [0; 32], amount: 6, decimals: 0, recipient: to, call_hash: [0; 32] });
        assert_eq!(l[3].recipient, vault::SETTLER_SENTINEL_V3);
        // Tokens are for whom the entry named, whoever that is.
        assert_eq!(l[5], ExitLeaf { mint, amount: 70_000, decimals: 6, recipient: vault::SETTLER, call_hash: [0; 32] });
        // The settlement's lamports are the sum over all of them but the tokens, and the tree has them all.
        let head = Head {
            state: [1; 32],
            committee: [2; 32],
            epoch_key_hash: [0; 32],
            epoch: 1,
            batch: 5,
            total: 7,
            tip: [5; 32],
            consumed: 7,
            last_ref: 30,
            last_settle: 54,
            last_inbox_progress_slot: 35,
            lag: 5,
            allow_forced_public_tx: false,
            force: 20,
            wind: 100,
            reserve: 1_016,
            forced_fee: 0,
            seal_window_log2: 0,
            frozen: false,
            slot: 55,
        };
        let f = head.frame([3; 32], [4; 32], &l, 7, [0; 32], None, None).unwrap();
        assert_eq!((f.statement.exits_count, f.statement.exits_sol_total), (6, 1_016));
        assert_eq!(f.statement.exits_merkle_root, root(&[3; 32], &l).unwrap());
        // The tree is the same whichever batch settles it: a proof cannot know L1's counter.
        let later = Head { batch: 6, ..head }.frame([3; 32], [4; 32], &l, 7, [0; 32], None, None).unwrap();
        assert_eq!((later.batch, later.statement.exits_merkle_root), (6, f.statement.exits_merkle_root));
        assert!(Head { reserve: 1_015, ..head }.frame([3; 32], [4; 32], &l, 7, [0; 32], None, None).is_err());
    }

    #[test]
    fn call_accounts_come_only_from_the_preimage() {
        let target = [7; 32];
        let call = [&target[..], &[0, 2], &[2; 32], &[0], &[1; 32], &[1]].concat();
        let want = vec![ro([2; 32].into()), rw([1; 32].into())];
        assert_eq!(call_accounts(&call, target, vec![]).unwrap(), want);
        assert_eq!(call_accounts(&call, target, want.clone()).unwrap(), want);
        assert!(call_accounts(&call, target, vec![rw([1; 32].into())]).is_err());
        assert!(call_accounts(&call, [3; 32], vec![]).is_err());
    }
}

#[cfg(all(test, feature = "litesvm-backend"))]
#[path = "l1_clean_tokens.rs"]
mod token_entries;

#[cfg(all(test, feature = "litesvm-backend"))]
#[path = "l1_clean_bridged.rs"]
mod bridged;

#[cfg(all(test, feature = "litesvm-backend"))]
#[path = "l1_clean_qax_tests.rs"]
pub(crate) mod qax_tests;

#[cfg(all(test, feature = "litesvm-backend"))]
#[path = "l1_clean_quorum_tests.rs"]
mod quorum_tests;


#[cfg(test)]
pub(crate) fn check_rotation_instruction(l1: &crate::l1::InMemoryLiteSvmL1, receipt: Address, frame: &Frame) {
    let mut ix = l1.settlement_ix(receipt, frame).unwrap();
    if let Some(next) = frame.rotation {
        assert_eq!(ix.data, [&[3][..], &next.committee, &next.epoch_key_hash].concat());
        // A previously valid receipt cannot be used with another window key.
        ix.data[33] ^= 1;
        qax_tests::refused(l1, ix, 331);
    } else {
        assert_eq!(ix.data, [3]);
    }
}
