// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Off-chain payment sessions of a `DRGTAB01` `PayWord` escrow, the node's only payment channel:
//! - [`PqTabPayer`]: derives the escrow address and `chain_id`, commits the `PayWord` root in
//!   `OPEN_PQ_TAB`, verifies each stream answer before any secret is read
//!   ([`PqTabPayer::accept_stream`]) and only then releases `108 B` `DTIK0001` ticks. Its secret
//!   seed and progress live in a mode-`0600` session file that is rewritten durably before a tick
//!   leaves the process.
//! - [`PqTabWorker`]: pins a [`TabTickVerifier`] to the `416 B` escrow account read back from the
//!   chain and turns its highest voucher into permissionless `CLAIM_PQ_TAB_TICKS` checkpoints.
//! - [`AnonPoolLedger`]: the `DRGPOOL4` anonymous-pool coordinator, which funds such an escrow with
//!   `OPEN_ANON_POOL_TAB`.

use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};
use std::str::FromStr;

use dark_pouw::stream_reinspire::{
    ksk_upload_dispute58_root, DirectStreamSketch, KskUpload, StreamLayerParams, StreamMaskPublic,
    StreamPending, StreamQuery, StreamResponse,
};
use dreggference_sdk::pool_tab::{ix_open_anon_pool_tab, pool_payword_chain, pool_tab_address};
use dreggference_sdk::pq_tab::{
    ix_claim_pq_tab_ticks, ix_open_pq_tab, pq_tab_chain_id, pq_tab_claim_checkpoints, pq_tab_pda,
    TabPayees, TabToken,
};
use dreggference_sdk::{
    anon_pool_pda, anon_pool_vault_pda, ix_deposit_anon_pool_leaf,
    ix_deposit_anon_pool_leaf_qsag_1tx, pool_nullifier_pda,
};
use dreggference_wire::anon_pool::{
    decode_qsag_spend_atomic_1tx, spend_ticket_nonce, AnonPoolError, AnonPoolParams, AnonPoolState,
    OpenAnonPoolTabArgs, PoolNullifierRecord, PoolOpenClaim, PoolSpendGate, PoolVaultState,
    CHECKPOINT_INTERVAL, CHECKPOINT_ROOTS_CAP, RECENT_ROOTS_CAP,
};
use dreggference_wire::pool_spend::{QuadStep, SparseQuadPoolTree, POOL_QUAD_DEPTH};
use dreggference_wire::protocol::NATIVE_SOL_MINT;
use dreggference_wire::receipt::{sha256, TabPayerProof};
use dreggference_wire::tab_escrow::{
    OpenPqTabArgs, PoolTabTerms, TabEscrow, TabEscrowError, MAX_CLAIM_STEP_TICKS,
};
use dreggference_wire::tab_voucher::{
    keccak256_single_block, CheckpointedTabPayer, TabTickFrame, TabTickVerifier, TabTickVoucher,
    TabVoucherError,
};
use ed25519_dalek::VerifyingKey;
use panzk_passkey::delegation::{
    delegation_challenge_in, DelegationDeployment, PoolDelegationBundle, DEFAULT_STATEMENT_BASE,
};
use panzk_passkey::glue_gen::MAX_CDJ_LEN as MAX_ZK_CDJ_LEN;
use panzk_passkey::zk_passkey::PasskeyProfile;
use qsag_core::baggy::{baggy_verify, BaggyKeyBinding, BaggyParams, BaggyPublicKey, BaggySig};
use serde::{Deserialize, Serialize};
use solana_address::Address;
use solana_instruction::Instruction;
use thiserror::Error;
use zeroize::{Zeroize, Zeroizing};

use crate::inference::stream_mask_digest;
use crate::stream_dispute::SignedStreamReceipt;

pub(crate) fn hex_encode(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        use std::fmt::Write;
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

pub(crate) fn hex_decode_fixed<const N: usize>(s: &str) -> Result<[u8; N], String> {
    let clean = s.strip_prefix("0x").unwrap_or(s);
    if clean.len() != N * 2 {
        return Err(format!("expected {} hex chars, got {}", N * 2, clean.len()));
    }
    let mut out = [0u8; N];
    for i in 0..N {
        out[i] = u8::from_str_radix(&clean[2 * i..2 * i + 2], 16)
            .map_err(|e| format!("bad hex: {e}"))?;
    }
    Ok(out)
}

// ---------------------------------------------------------------------------
// Post-quantum `DRGTAB01` tab sessions
// ---------------------------------------------------------------------------

/// Slots a worker's `issued_slot` may sit above the `min_slot` the payer asked for.
pub const RECEIPT_MAX_SLOT_SKEW: u64 = 150;

/// Errors of the payer / worker `PayWord` tab sessions.
#[derive(Debug, Error)]
pub enum PqTabSessionError {
    #[error("tab stream: {0}")]
    Stream(TabVoucherError),
    #[error("escrow account is not a DRGTAB01 tab, or its chain_id does not match its terms")]
    EscrowMismatch,
    #[error("stream receipt rejected: {0}")]
    BadReceipt(&'static str),
    #[error("response does not answer the request sent on this tab")]
    WrongStatement,
    #[error("fee {fee} exceeds the agreed {max}")]
    FeeTooHigh { fee: u64, max: u64 },
    #[error("compact b*-only pre-decrypt check failed on row {row}; no tick was released")]
    CompactCheckFailed { row: u32 },
    #[error("invalid tab terms: {0}")]
    InvalidTerms(&'static str),
    #[error("tab deposit exhausted: {owed} atoms owed, {deposit} deposited")]
    Exhausted { owed: u64, deposit: u64 },
    #[error("tab needs {needed} new ticks in one release, over the window limit {limit}")]
    WindowTooSmall { needed: u32, limit: u32 },
    #[error("tab release budget replenishes in {0:?}")]
    RefillPending(std::time::Duration),
    #[error("tab session file {path}: {reason}")]
    SessionFile { path: PathBuf, reason: String },
    #[error("voucher does not settle against the escrow terms: {0:?}")]
    Settlement(TabEscrowError),
}

/// `OPEN_PQ_TAB` terms chosen by the payer (everything except the derived `pay_root`).
#[derive(Clone, Copy, Debug)]
pub struct PqTabTerms {
    pub nonce: [u8; 32],
    pub allowance_id: [u8; 32],
    pub max_ticks: u32,
    pub unit_price: u64,
    pub expiry_slot: u64,
    pub claim_grace_slots: u64,
    pub payer_pq_root: [u8; 32],
    pub worker_ed448_id: [u8; 32],
    pub model_id: u64,
    pub payment_decimals: u8,
}

/// One stream answer as the payer sees it: what it sent (`pending`, `query`, `ksk`, `min_slot`),
/// the public layer it queried, and what the worker returned (`receipt`, `resp`).
pub struct StreamAnswer<'a> {
    pub pending: &'a StreamPending,
    pub query: &'a StreamQuery,
    pub lp: &'a StreamLayerParams,
    pub mask: &'a StreamMaskPublic,
    pub sketch: &'a DirectStreamSketch,
    pub ksk: &'a [KskUpload],
    pub min_slot: u64,
    /// Most the payer accepts to owe for this answer.
    pub max_fee: u64,
    pub receipt: &'a SignedStreamReceipt,
    pub resp: &'a StreamResponse,
}

/// On-disk payer session (JSON, mode `0600`): the secret `PayWord` seed, the escrow terms, and
/// how much of the chain has been released.
#[derive(Serialize, Deserialize)]
struct PqTabSessionFile {
    version: u32,
    program: String,
    payer: String,
    worker: String,
    tab: String,
    open_args_hex: String,
    pay_seed_hex: String,
    mint: Option<String>,
    token_program: Option<String>,
    payer_token: Option<String>,
    /// Pool the escrow is funded from, for a pool-funded session.
    #[serde(default)]
    pool_id: Option<String>,
    /// Exact position at the write; `lease` is a separate upper bound of frames that may have
    /// left before a hard crash. Neither value is folded into the other on disk.
    released_ticks: u32,
    accepted_fee: u64,
    next_seq: u64,
    lease: u32,
    /// Every client `QAUTH` sequence number below this may already have been signed on this
    /// escrow's channel; a resumed session continues from here (absent in older files: `0`).
    #[serde(default)]
    qauth_seq_reserved: u64,
}

impl Drop for PqTabSessionFile {
    fn drop(&mut self) {
        self.pay_seed_hex.zeroize();
    }
}

// Version 1 folded an unused lease into `released_ticks`, so its exact crash position is
// ambiguous. Refuse it rather than silently re-releasing ticks the worker may never have earned.
pub const MAX_TAB_SYNC_LEASE_TICKS: u32 = 16;
/// `QAUTH` sequence numbers one session-file write reserves ahead ([`PqTabPayer::reserve_qauth_seqs`]).
pub const QAUTH_SEQ_RESERVE_BLOCK: u64 = 256;
const PQ_TAB_SESSION_VERSION: u32 = 2;

/// Write `bytes` to `path` with mode `0600` through a sibling temp file, `fsync`, and `rename`,
/// then `fsync` the directory, so a reader sees either the old or the new session.
pub(crate) fn write_private_atomic(path: &Path, bytes: &[u8]) -> std::io::Result<()> {
    let dir = match path.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        _ => Path::new("."),
    };
    let name = path
        .file_name()
        .ok_or_else(|| std::io::Error::other("session path has no file name"))?;
    let tmp = dir.join(format!(".{}.{}.tmp", name.to_string_lossy(), std::process::id()));
    match std::fs::remove_file(&tmp) {
        Err(e) if e.kind() != std::io::ErrorKind::NotFound => return Err(e),
        _ => {}
    }
    let mut file = std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(&tmp)?;
    let written = file.write_all(bytes).and_then(|()| file.sync_all());
    drop(file);
    if let Err(e) = written.and_then(|()| std::fs::rename(&tmp, path)) {
        let _ = std::fs::remove_file(&tmp);
        return Err(e);
    }
    std::fs::File::open(dir)?.sync_all()
}

/// Stable sidecar used for the session's advisory lock. Locking the JSON inode itself would not
/// survive `write_private_atomic`'s rename: another process could lock the replacement inode.
struct SessionFileLock {
    _file: std::fs::File,
}

impl SessionFileLock {
    fn acquire(path: &Path) -> Result<Self, PqTabSessionError> {
        use std::os::unix::io::AsRawFd;

        let mut lock_name = path.as_os_str().to_os_string();
        lock_name.push(".lock");
        let lock_path = PathBuf::from(lock_name);
        let error = |reason: String| PqTabSessionError::SessionFile {
            path: path.to_path_buf(),
            reason,
        };
        let file = std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .mode(0o600)
            .open(&lock_path)
            .map_err(|e| error(format!("open session lock {}: {e}", lock_path.display())))?;
        let rc = unsafe { libc::flock(file.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) };
        if rc != 0 {
            let e = std::io::Error::last_os_error();
            return Err(error(format!(
                "session lock {} is already held or could not be acquired: {e}",
                lock_path.display()
            )));
        }
        Ok(Self { _file: file })
    }
}

/// Local release policy. Each new tick becomes available again one period
/// after issuance. When the queue fills, delaying the newest refill to the
/// later timestamp can only make admission more conservative.
struct ReleaseWindow {
    limit: u32,
    period: std::time::Duration,
    used: u32,
    events: std::collections::VecDeque<(std::time::Instant, u32)>,
}

impl ReleaseWindow {
    fn check(&mut self, now: std::time::Instant, needed: u32) -> Result<(), PqTabSessionError> {
        if needed > self.limit {
            return Err(PqTabSessionError::WindowTooSmall { needed, limit: self.limit });
        }
        while let Some(&(at, amount)) = self.events.front() {
            if now.duration_since(at) < self.period {
                break;
            }
            self.used -= amount;
            self.events.pop_front();
        }
        let mut free = self.limit - self.used;
        if needed > free {
            for &(at, amount) in &self.events {
                free += amount;
                if free >= needed {
                    return Err(PqTabSessionError::RefillPending(self.period - now.duration_since(at)));
                }
            }
            unreachable!("queue sums to the used budget");
        }
        Ok(())
    }

    fn record(&mut self, now: std::time::Instant, amount: u32) {
        if amount == 0 {
            return;
        }
        self.used += amount;
        let full = self.events.len() == 64;
        if let Some((at, ticks)) = self.events.back_mut() {
            if full || *at == now {
                *at = now;
                *ticks += amount;
                return;
            }
        }
        self.events.push_back((now, amount));
    }
}

/// Payer side of a `DRGTAB01` escrow.
pub struct PqTabPayer {
    program: Address,
    payer: Address,
    worker: Address,
    tab: Address,
    /// The `tab_id` PayWord ticks (`DTIK0001`) and vouchers (`DVCH0001`) of this escrow carry:
    /// `tab` itself for a direct escrow, or the pool-derived id of a pool-funded escrow. Queries,
    /// `QAUTH`, and `StreamReceipt.tab` always carry [`Self::tab`] (`tab_pda`) so pool payers can
    /// open `StreamReceipt.tab` with [`TabPayerProof::PqTab`] for the 10% slash finder share.
    payword_id: [u8; 32],
    /// Pool a pool-funded escrow spends from.
    pool_id: Option<[u8; 32]>,
    open: OpenPqTabArgs,
    token: Option<(TabToken, Address)>,
    stream: CheckpointedTabPayer,
    pay_seed: Zeroizing<[u8; 32]>,
    accepted_fee: u64,
    next_seq: u64,
    session_path: Option<PathBuf>,
    _session_lock: Option<SessionFileLock>,
    /// Ticks and sequence numbers the session file may record ahead of the last release
    /// ([`Self::with_release_lease`]); `0` writes the file on every release.
    release_lease: u32,
    /// Exact `(released_ticks, accepted_fee, next_seq)` at the last durable write.
    durable: Option<(u32, u64, u64)>,
    /// Additional ticks the durable write allowed to be released without another write.
    durable_lease: u32,
    /// Next client `QAUTH` sequence number on this escrow's channel.
    qauth_next: u64,
    /// Durable bound: the session file records that every `QAUTH` seq below it may be spent.
    qauth_reserved: u64,
    release_window: Option<ReleaseWindow>,
}

impl Drop for PqTabPayer {
    /// Hand an unused lease back: the file then records exactly what was released.
    fn drop(&mut self) {
        let _ = self.sync_session();
    }
}

impl PqTabPayer {
    /// A session for the escrow `payer` opens to `worker` under `terms`, funded in lamports or,
    /// with `token = (mint + token program, payer token account)`, in that SPL / Token-2022 mint.
    pub fn new(
        program: Address,
        payer: &Address,
        worker: Address,
        terms: PqTabTerms,
        token: Option<(TabToken, Address)>,
        pay_seed: [u8; 32],
    ) -> Result<Self, PqTabSessionError> {
        if terms.unit_price == 0 {
            return Err(PqTabSessionError::InvalidTerms("unit_price must be positive"));
        }
        u64::from(terms.max_ticks)
            .checked_mul(terms.unit_price)
            .ok_or(PqTabSessionError::InvalidTerms("max_ticks * unit_price overflows u64"))?;
        let pay_seed = Zeroizing::new(pay_seed);
        let tab = pq_tab_pda(&program, payer, &terms.nonce).0;
        let chain_id = pq_tab_chain_id(
            &tab,
            &terms.allowance_id,
            &terms.payer_pq_root,
            &worker,
            &terms.worker_ed448_id,
        );
        let (stream, pay_root) = CheckpointedTabPayer::new(
            *tab.as_array(),
            terms.allowance_id,
            chain_id,
            terms.max_ticks,
            *pay_seed,
        )
        .map_err(PqTabSessionError::Stream)?;
        let open = OpenPqTabArgs {
            nonce: terms.nonce,
            allowance_id: terms.allowance_id,
            pay_root,
            max_ticks: terms.max_ticks,
            unit_price: terms.unit_price,
            expiry_slot: terms.expiry_slot,
            claim_grace_slots: terms.claim_grace_slots,
            payer_pq_root: terms.payer_pq_root,
            worker_ed448_id: terms.worker_ed448_id,
            model_id: terms.model_id,
            payment_decimals: terms.payment_decimals,
        };
        Ok(Self {
            program,
            payer: *payer,
            worker,
            tab,
            payword_id: *tab.as_array(),
            pool_id: None,
            open,
            token,
            stream,
            pay_seed,
            accepted_fee: 0,
            next_seq: 1,
            session_path: None,
            _session_lock: None,
            release_lease: 0,
            qauth_next: 1,
            qauth_reserved: 1,
            release_window: None,
            durable: None,
            durable_lease: 0,
        })
    }

    /// A session for the lamport escrow an `OPEN_ANON_POOL_TAB` creates for `refund_owner` out of
    /// pool `pool_id` with spend `nullifier` and `amount` lamports. `terms.pay_root` is ignored:
    /// the root is derived here from `pay_seed`, over the pool-derived `payword_id` (the escrow
    /// address commits to the root, so the chain cannot be bound to the address).
    /// [`Self::pool_terms`] are the terms to submit and [`Self::tab`] the address the pool claim
    /// and delegation proof must name.
    #[allow(clippy::too_many_arguments)]
    pub fn for_pool(
        program: Address,
        pool_id: [u8; 32],
        nullifier: [u8; 32],
        amount: u64,
        refund_owner: &Address,
        worker: Address,
        worker_ed448_id: [u8; 32],
        terms: PoolTabTerms,
        pay_seed: [u8; 32],
    ) -> Result<Self, PqTabSessionError> {
        let pay_seed = Zeroizing::new(pay_seed);
        let (payword_id, chain_id) = pool_payword_chain(
            &pool_id,
            &nullifier,
            &terms.payer_pq_root,
            &worker,
            &worker_ed448_id,
        );
        let (stream, pay_root) =
            CheckpointedTabPayer::new(payword_id, nullifier, chain_id, terms.max_ticks, *pay_seed)
                .map_err(PqTabSessionError::Stream)?;
        let (open, tab) = pool_tab_address(
            &program,
            &PoolTabTerms { pay_root, ..terms },
            amount,
            &nullifier,
            &worker_ed448_id,
            refund_owner,
        )
        .ok_or(PqTabSessionError::Stream(TabVoucherError::InvalidConfig))?;
        if open.unit_price == 0 {
            return Err(PqTabSessionError::InvalidTerms("unit_price must be positive"));
        }
        u64::from(open.max_ticks)
            .checked_mul(open.unit_price)
            .ok_or(PqTabSessionError::InvalidTerms("max_ticks * unit_price overflows u64"))?;
        Ok(Self {
            program,
            payer: *refund_owner,
            worker,
            tab,
            payword_id,
            pool_id: Some(pool_id),
            open,
            token: None,
            stream,
            pay_seed,
            accepted_fee: 0,
            next_seq: 1,
            session_path: None,
            _session_lock: None,
            release_lease: 0,
            qauth_next: 1,
            qauth_reserved: 1,
            release_window: None,
            durable: None,
            durable_lease: 0,
        })
    }

    /// The compact terms an `OPEN_ANON_POOL_TAB` for this session carries (`None` unless the
    /// session is pool-funded).
    pub fn pool_terms(&self) -> Option<PoolTabTerms> {
        self.pool_id.map(|_| PoolTabTerms {
            pay_root: self.open.pay_root,
            payer_pq_root: self.open.payer_pq_root,
            max_ticks: self.open.max_ticks,
            expiry_slot: self.open.expiry_slot,
            claim_grace_slots: self.open.claim_grace_slots,
            model_id: self.open.model_id,
        })
    }

    /// The `tab_id` this escrow's PayWord ticks (`DTIK0001`) and vouchers (`DVCH0001`) carry:
    /// [`Self::tab`], or the pool-derived id of a pool-funded escrow. Queries and `StreamReceipt.tab`
    /// carry [`Self::tab`] (`tab_pda`) so pool payers satisfy `TabPayerProof` on slash.
    pub fn payword_id(&self) -> [u8; 32] {
        self.payword_id
    }

    /// `TabPayerProof::PqTab` opening [`Self::tab`] (`tab_pda`) to this escrow's payer
    /// (`refund_owner` for a pool-funded escrow), unlocking the `10%` slash finder share in
    /// `SETTLE_BOND_SLASH` and `INSTANT_SCAN_COLUMN_SLASH`.
    pub fn tab_payer_proof(&self) -> TabPayerProof {
        let (_, bump) = pq_tab_pda(&self.program, &self.payer, &self.open.nonce);
        TabPayerProof::PqTab {
            payer: *self.payer.as_array(),
            nonce: self.open.nonce,
            bump,
        }
    }

    /// Bind this session to `path`, take its exclusive advisory lock, and write it there. Every
    /// later release rewrites the file before the tick is returned. The lock is held until drop.
    pub fn persist_to(mut self, path: impl Into<PathBuf>) -> Result<Self, PqTabSessionError> {
        let path = path.into();
        let session_lock = SessionFileLock::acquire(&path)?;
        let exact = (self.stream.ticks_emitted(), self.accepted_fee, self.next_seq);
        self.write_session(&path, exact.0, exact.1, exact.2, 0)?;
        self.durable = Some(exact);
        self.durable_lease = 0;
        self.session_path = Some(path);
        self._session_lock = Some(session_lock);
        Ok(self)
    }

    /// Let one session-file write cover the next `ticks` releases. The file records the exact
    /// position and the lease separately: after a hard crash, resume starts at the exact position
    /// and only a worker that proves it already received a tick inside that lease can advance it.
    pub fn with_release_lease(mut self, ticks: u32) -> Self {
        self.release_lease = ticks.min(MAX_TAB_SYNC_LEASE_TICKS);
        self
    }

    /// See [`Self::with_release_lease`].
    pub fn set_release_lease(&mut self, ticks: u32) {
        self.release_lease = ticks.min(MAX_TAB_SYNC_LEASE_TICKS);
    }

    /// Rewrite the session file, if it is ahead, to exactly what was released. Call it where a
    /// barrier or a token step ends and the session goes idle.
    pub fn sync_session(&mut self) -> Result<(), PqTabSessionError> {
        let exact = (self.stream.ticks_emitted(), self.accepted_fee, self.next_seq);
        if let Some(path) = &self.session_path {
            if self.durable != Some(exact) || self.durable_lease != 0 {
                self.write_session(path, exact.0, exact.1, exact.2, 0)?;
                self.durable = Some(exact);
                self.durable_lease = 0;
            }
        }
        Ok(())
    }

    /// Reload the session written at `path`, positioned after the ticks it already released.
    /// A second live session owning the same path is refused before the file is read.
    pub fn resume(path: impl Into<PathBuf>) -> Result<Self, PqTabSessionError> {
        let path = path.into();
        let session_lock = SessionFileLock::acquire(&path)?;
        let bad = |reason: String| PqTabSessionError::SessionFile {
            path: path.clone(),
            reason,
        };
        let raw = Zeroizing::new(std::fs::read(&path).map_err(|e| bad(e.to_string()))?);
        let file: PqTabSessionFile =
            serde_json::from_slice(&raw).map_err(|e| bad(e.to_string()))?;
        if file.version != PQ_TAB_SESSION_VERSION {
            return Err(bad(format!("unsupported session version {}", file.version)));
        }
        let addr = |s: &str| Address::from_str(s).map_err(|e| bad(format!("address {s}: {e}")));
        let open_bytes = hex_decode_fixed::<{ OpenPqTabArgs::LEN }>(&file.open_args_hex)
            .map_err(&bad)?;
        let open = OpenPqTabArgs::decode(&open_bytes)
            .ok_or_else(|| bad("malformed OPEN_PQ_TAB terms".into()))?;
        let pay_seed = Zeroizing::new(hex_decode_fixed::<32>(&file.pay_seed_hex).map_err(&bad)?);
        let token = match (&file.mint, &file.token_program, &file.payer_token) {
            (None, None, None) => None,
            (Some(mint), Some(token_program), Some(payer_token)) => Some((
                TabToken {
                    mint: addr(mint)?,
                    token_program: addr(token_program)?,
                },
                addr(payer_token)?,
            )),
            _ => return Err(bad("mint, token_program and payer_token go together".into())),
        };
        let (program, payer, worker) = (addr(&file.program)?, addr(&file.payer)?, addr(&file.worker)?);
        let mut session = if let Some(pool_hex) = &file.pool_id {
            let amount = u64::from(open.max_ticks)
                .checked_mul(open.unit_price)
                .ok_or_else(|| bad("escrow deposit overflows".into()))?;
            Self::for_pool(
                program,
                hex_decode_fixed::<32>(pool_hex).map_err(&bad)?,
                open.allowance_id,
                amount,
                &payer,
                worker,
                open.worker_ed448_id,
                PoolTabTerms {
                    pay_root: open.pay_root,
                    payer_pq_root: open.payer_pq_root,
                    max_ticks: open.max_ticks,
                    expiry_slot: open.expiry_slot,
                    claim_grace_slots: open.claim_grace_slots,
                    model_id: open.model_id,
                },
                *pay_seed,
            )?
        } else {
            Self::new(
            program,
            &payer,
            worker,
            PqTabTerms {
                nonce: open.nonce,
                allowance_id: open.allowance_id,
                max_ticks: open.max_ticks,
                unit_price: open.unit_price,
                expiry_slot: open.expiry_slot,
                claim_grace_slots: open.claim_grace_slots,
                payer_pq_root: open.payer_pq_root,
                worker_ed448_id: open.worker_ed448_id,
                model_id: open.model_id,
                payment_decimals: open.payment_decimals,
            },
            token,
            *pay_seed,
        )?
        };
        if session.open != open || session.tab != addr(&file.tab)? {
            return Err(bad("seed and terms do not reproduce the recorded escrow".into()));
        }
        if file.lease > MAX_TAB_SYNC_LEASE_TICKS
            || file
                .released_ticks
                .checked_add(file.lease)
                .is_none_or(|covered| covered > open.max_ticks)
        {
            return Err(bad("session lease exceeds its bound or the escrow".into()));
        }
        if file.released_ticks > 0 {
            session
                .stream
                .issue_tick(file.released_ticks)
                .map_err(PqTabSessionError::Stream)?;
        }
        session.accepted_fee = file.accepted_fee;
        session.next_seq = file.next_seq;
        session.qauth_next = file.qauth_seq_reserved.max(1);
        session.qauth_reserved = session.qauth_next;
        session.durable = Some((file.released_ticks, file.accepted_fee, file.next_seq));
        session.durable_lease = file.lease;
        session.release_lease = file.lease;
        session.session_path = Some(path);
        session._session_lock = Some(session_lock);
        Ok(session)
    }

    fn write_session(
        &self,
        path: &Path,
        released_ticks: u32,
        accepted_fee: u64,
        next_seq: u64,
        lease: u32,
    ) -> Result<(), PqTabSessionError> {
        let file = PqTabSessionFile {
            version: PQ_TAB_SESSION_VERSION,
            program: self.program.to_string(),
            payer: self.payer.to_string(),
            worker: self.worker.to_string(),
            tab: self.tab.to_string(),
            open_args_hex: hex_encode(&self.open.encode()),
            pay_seed_hex: hex_encode(&*self.pay_seed),
            mint: self.token.map(|(t, _)| t.mint.to_string()),
            token_program: self.token.map(|(t, _)| t.token_program.to_string()),
            payer_token: self.token.map(|(_, a)| a.to_string()),
            pool_id: self.pool_id.map(|p| hex_encode(&p)),
            released_ticks,
            accepted_fee,
            next_seq,
            lease,
            qauth_seq_reserved: self.qauth_reserved,
        };
        let err = |reason: String| PqTabSessionError::SessionFile {
            path: path.to_path_buf(),
            reason,
        };
        let bytes =
            Zeroizing::new(serde_json::to_vec_pretty(&file).map_err(|e| err(e.to_string()))?);
        write_private_atomic(path, &bytes).map_err(|e| err(e.to_string()))
    }

    pub fn program(&self) -> Address {
        self.program
    }

    pub fn payer(&self) -> Address {
        self.payer
    }

    pub fn worker(&self) -> Address {
        self.worker
    }

    /// The escrow PDA.
    pub fn tab(&self) -> Address {
        self.tab
    }

    pub fn open_args(&self) -> &OpenPqTabArgs {
        &self.open
    }

    /// The SPL / Token-2022 funding of the escrow and the payer's token account, if not lamports.
    pub fn token(&self) -> Option<(TabToken, Address)> {
        self.token
    }

    /// Ticks released so far.
    pub fn released_ticks(&self) -> u32 {
        self.stream.ticks_emitted()
    }

    /// Fees of every answer accepted so far.
    pub fn accepted_fee(&self) -> u64 {
        self.accepted_fee
    }

    /// Sequence number the next query carries.
    pub fn next_seq(&self) -> u64 {
        self.next_seq
    }

    /// The next client `QAUTH` sequence number on this escrow's channel.
    pub fn qauth_next_seq(&self) -> u64 {
        self.qauth_next
    }

    /// Take `n` consecutive `QAUTH` sequence numbers and return the first. They stay monotonic
    /// across reconnects and restarts: before handing out a number the session file has not
    /// covered, it records a bound [`QAUTH_SEQ_RESERVE_BLOCK`] further, and a resumed session
    /// continues above every number that bound allowed (skipping unused ones).
    pub fn reserve_qauth_seqs(&mut self, n: u64) -> Result<u64, PqTabSessionError> {
        let first = self.qauth_next;
        let end = first
            .checked_add(n)
            .ok_or(PqTabSessionError::Stream(TabVoucherError::StaleOrReplayTick))?;
        if end > self.qauth_reserved {
            let prev = self.qauth_reserved;
            self.qauth_reserved = end.saturating_add(QAUTH_SEQ_RESERVE_BLOCK);
            if let Some(path) = &self.session_path {
                let (t, f, s) = self.durable.unwrap_or((self.stream.ticks_emitted(), self.accepted_fee, self.next_seq));
                if let Err(e) = self.write_session(path, t, f, s, self.durable_lease) {
                    self.qauth_reserved = prev;
                    return Err(e);
                }
            }
        }
        self.qauth_next = end;
        Ok(first)
    }

    /// Atomic units of the deposit not yet owed to the worker.
    pub fn remaining_budget(&self) -> u64 {
        (u64::from(self.open.max_ticks) * self.open.unit_price).saturating_sub(self.accepted_fee)
    }

    /// `OPEN_PQ_TAB` signed and funded by the payer.
    pub fn open_ix(&self) -> Option<Instruction> {
        self.pool_id.is_none().then(|| {
            ix_open_pq_tab(&self.program, &self.payer, &self.worker, &self.open, self.token)
        })
    }

    /// The pre-decrypt gate: everything a stream answer must satisfy before the payer reads a
    /// secret or owes anything. Checks the worker's signed receipt (worker, escrow, sequence,
    /// model, matrix, the exact query and KSK sent, slot freshness, and the `b*` returned), the
    /// public mask, and the direct relation `b* = B_in W + H' ksk_b` on every row. Returns the
    /// fee the receipt bills.
    pub fn verify_stream(&self, a: &StreamAnswer<'_>) -> Result<u64, PqTabSessionError> {
        let r = &a.receipt.receipt;
        if r.worker != *self.worker.as_array() || !a.receipt.verify_worker_sig() {
            return Err(PqTabSessionError::BadReceipt("not signed by the tab's worker"));
        }
        let m = r.m_rows as usize;
        let (n, k) = (a.lp.n_cols, a.lp.k);
        let blocks = a.lp.blocks();
        if r.tab != *self.tab.as_array()
            || r.seq != self.next_seq
            || r.model_id != self.open.model_id
            || u64::from(r.matrix_idx) != a.lp.layer
            || m == 0
            || a.ksk.len() != m
            || (a.query.rows, a.query.k) != (m, k)
            || (a.resp.rows, a.resp.n_cols) != (m, n)
            || a.resp.b_star.len() != m * n
            || a.pending.centered().len() != m * k
            || a.lp.check_ranges().is_err()
            || !a.mask.is_canonical(a.lp.params.n, blocks)
            || stream_mask_digest(&a.lp.params, &a.lp.seed, a.lp.layer, &a.lp.w_digest, a.mask)
                != a.lp.mask_digest
        {
            return Err(PqTabSessionError::WrongStatement);
        }
        let query_root = a
            .query
            .dispute58_query_root()
            .ok_or(PqTabSessionError::WrongStatement)?;
        let ksk_root =
            ksk_upload_dispute58_root(a.ksk).ok_or(PqTabSessionError::WrongStatement)?;
        r.verify_client_acceptance(
            &query_root,
            &ksk_root,
            a.min_slot,
            a.min_slot,
            RECEIPT_MAX_SLOT_SKEW,
        )
        .map_err(PqTabSessionError::BadReceipt)?;
        if a.resp.dispute58_b_star_root() != Some(r.b_star_root) {
            return Err(PqTabSessionError::BadReceipt("b_star_root does not commit to the b* returned"));
        }
        if r.fee > a.max_fee {
            return Err(PqTabSessionError::FeeTooHigh {
                fee: r.fee,
                max: a.max_fee,
            });
        }
        for row in 0..m {
            if !a.sketch.verify_row(
                a.lp,
                &a.pending.centered()[row * k..(row + 1) * k],
                &a.resp.b_star[row * n..(row + 1) * n],
                &a.ksk[row],
            ) {
                return Err(PqTabSessionError::CompactCheckFailed { row: row as u32 });
            }
        }
        Ok(r.fee)
    }

    /// Run [`Self::verify_stream`] and, only if it holds, pay for the answer. A failed check
    /// releases nothing and leaves the session where it was.
    pub fn accept_stream(
        &mut self,
        a: &StreamAnswer<'_>,
    ) -> Result<Vec<TabTickFrame>, PqTabSessionError> {
        let fee = self.verify_stream(a)?;
        self.pay_at(a.receipt.receipt.seq, fee)
    }

    /// Commit a previously verified answer at its original sequence. On a
    /// lost delivery, reconcile the worker's authenticated position through
    /// [`Self::released_frames_after`]. Never retry with a new sequence.
    /// This checks ordering only. It does not verify the receipt or fee.
    pub fn pay_at(&mut self, seq: u64, fee: u64) -> Result<Vec<TabTickFrame>, PqTabSessionError> {
        if seq != self.next_seq {
            return Err(PqTabSessionError::Stream(TabVoucherError::StaleOrReplayTick));
        }
        self.release_for(fee, true)
    }

    /// Owe the worker `fee` more atomic units and release the ticks that cover everything owed
    /// (`ceil(accepted_fee / unit_price)`), in frames of at most `MAX_CLAIM_STEP_TICKS` steps.
    /// The session file, if any, covers the release before a frame is returned: it is written
    /// here unless an earlier write under [`Self::with_release_lease`] already covers it.
    /// Every call is a fresh debit. Use [`Self::pay_at`] for sequenced answers.
    pub fn pay(&mut self, fee: u64) -> Result<Vec<TabTickFrame>, PqTabSessionError> {
        self.release_for(fee, true)
    }

    /// Release, before the query is sent, the ticks that cover one more answer of `fee`. A worker
    /// extends no credit to an escrow it paid to open from an anonymous pool, so that escrow's
    /// first tick precedes its first answer. The session owes nothing more and its sequence does
    /// not move; the [`Self::pay`] of the same fee that follows the answer releases no further
    /// tick. What is released here is spent whether or not the answer arrives.
    pub fn prepay(&mut self, fee: u64) -> Result<Vec<TabTickFrame>, PqTabSessionError> {
        self.release_for(fee, false)
    }

    /// Opt into a local rolling cap on newly issued ticks. Reapply on every
    /// resume. Treat prior releases and the crash lease as recent, so restarting
    /// cannot refill the budget early. The escrow and its terms are unchanged.
    pub fn with_release_window(mut self, limit: u32, period: std::time::Duration) -> Result<Self, PqTabSessionError> {
        if limit == 0 || period.is_zero() || self.release_window.is_some() {
            return Err(PqTabSessionError::InvalidTerms("set one positive tab release budget and period"));
        }
        let mut window = ReleaseWindow {
            limit, period, used: 0, events: Default::default(),
        };
        window.record(std::time::Instant::now(), self.released_ticks().saturating_add(self.durable_lease).min(limit));
        self.release_window = Some(window);
        Ok(self)
    }

    /// Check admission before asking the worker for a response. Neither
    /// prepayment nor the sequence advances here. A single mutable payer
    /// serializes queries, so the budget cannot shrink while awaiting delivery.
    pub fn check_release(&mut self, fee: u64) -> Result<(), PqTabSessionError> {
        self.release_target(fee).map(|_| ())
    }

    fn release_target(&mut self, fee: u64) -> Result<(u64, u32), PqTabSessionError> {
        let deposit = u64::from(self.open.max_ticks) * self.open.unit_price;
        let owed = self
            .accepted_fee
            .checked_add(fee)
            .filter(|&owed| owed <= deposit)
            .ok_or(PqTabSessionError::Exhausted {
                owed: self.accepted_fee.saturating_add(fee),
                deposit,
            })?;
        let target = owed.div_ceil(self.open.unit_price) as u32;
        let ticks = target.max(self.stream.ticks_emitted());
        if let Some(window) = &mut self.release_window {
            window.check(std::time::Instant::now(), ticks - self.stream.ticks_emitted())?;
        }
        Ok((owed, ticks))
    }

    fn release_for(&mut self, fee: u64, accept: bool) -> Result<Vec<TabTickFrame>, PqTabSessionError> {
        let (owed, ticks) = self.release_target(fee)?;
        let before = self.released_ticks();
        let seq = if accept {
            self.next_seq
                .checked_add(1)
                .ok_or(PqTabSessionError::Stream(TabVoucherError::StaleOrReplayTick))?
        } else {
            self.next_seq
        };
        if let Some(path) = &self.session_path {
            let covered = self.durable.is_some_and(|(t, f, s)| {
                let lease = u64::from(self.durable_lease);
                ticks <= t.saturating_add(self.durable_lease)
                    && (!accept
                        || (owed <= f.saturating_add(lease.saturating_mul(self.open.unit_price))
                            && seq <= s.saturating_add(lease)))
            });
            if !covered {
                let lease = self.release_lease.min(self.open.max_ticks.saturating_sub(ticks));
                // A prepay releases ticks but does not accept an answer. Persisting `owed` here
                // would bill the same fee again when a crashed session retries that answer.
                let (durable_fee, durable_seq) =
                    if accept { (owed, seq) } else { (self.accepted_fee, self.next_seq) };
                self.write_session(path, ticks, durable_fee, durable_seq, lease)?;
                self.durable = Some((ticks, durable_fee, durable_seq));
                self.durable_lease = lease;
            }
        }
        if accept {
            self.accepted_fee = owed;
            self.next_seq = seq;
        }
        let mut frames = Vec::new();
        while self.stream.ticks_emitted() < ticks {
            let step = (ticks - self.stream.ticks_emitted()).min(MAX_CLAIM_STEP_TICKS);
            frames.push(
                self.stream
                    .advance_by(step)
                    .map_err(PqTabSessionError::Stream)?,
            );
        }
        if let Some(window) = &mut self.release_window {
            window.record(std::time::Instant::now(), ticks - before);
        }
        Ok(frames)
    }

    /// The `PayWord` `chain_id` the escrow commits to.
    pub fn chain_id(&self) -> [u8; 32] {
        self.stream.chain_id()
    }

    /// A second emitter over this session's chain, positioned before tick 1. It only ever
    /// re-derives ticks [`Self::released_ticks`] already covers.
    fn chain_from_root(&self) -> Result<CheckpointedTabPayer, PqTabSessionError> {
        CheckpointedTabPayer::new(
            self.stream.tab_id(),
            self.stream.allowance_id(),
            self.stream.chain_id(),
            self.open.max_ticks,
            *self.pay_seed,
        )
        .map(|(chain, _)| chain)
        .map_err(PqTabSessionError::Stream)
    }

    /// Frames that bring a verifier holding `verifier_tick` up to the exact released position.
    /// A worker ahead of that position is accepted only through the still-durable lease: its
    /// signed registration is evidence that those frames were delivered before the crash. That
    /// advances the in-memory position without re-sending frames; any higher claim is rejected.
    pub fn released_frames_after(
        &mut self,
        verifier_tick: u32,
    ) -> Result<Vec<TabTickFrame>, PqTabSessionError> {
        let released = self.released_ticks();
        let durable = self.durable.unwrap_or((released, self.accepted_fee, self.next_seq));
        let covered = durable
            .0
            .checked_add(self.durable_lease)
            .ok_or(PqTabSessionError::Stream(TabVoucherError::StaleOrReplayTick))?;
        if verifier_tick > covered {
            return Err(PqTabSessionError::Stream(TabVoucherError::StaleOrReplayTick));
        }
        let mut frames = Vec::new();
        if verifier_tick < released {
            let mut chain = self.chain_from_root()?;
            let mut at = verifier_tick;
            while at < released {
                at += (released - at).min(MAX_CLAIM_STEP_TICKS);
                frames.push(chain.issue_tick(at).map_err(PqTabSessionError::Stream)?);
            }
        } else if verifier_tick > released {
            self.stream
                .issue_tick(verifier_tick)
                .map_err(PqTabSessionError::Stream)?;
            self.accepted_fee = self
                .accepted_fee
                .max(u64::from(verifier_tick).saturating_mul(self.open.unit_price));
            let leased_seq = durable
                .2
                .saturating_add(u64::from(verifier_tick.saturating_sub(durable.0)));
            self.next_seq = self.next_seq.max(leased_seq);
        }
        Ok(frames)
    }

    /// Every tick released so far as the `DVCH0001` voucher a worker that verified them holds
    /// (`None` before the first release).
    pub fn released_voucher(&self) -> Result<Option<TabTickVoucher>, PqTabSessionError> {
        let released = self.released_ticks();
        if released == 0 {
            return Ok(None);
        }
        let frame = self
            .chain_from_root()?
            .issue_tick(released)
            .map_err(PqTabSessionError::Stream)?;
        Ok(Some(TabTickVoucher {
            tab_id: frame.tab_id,
            allowance_id: frame.allowance_id,
            tick: frame.tick,
            preimage: frame.preimage,
        }))
    }

    /// Run `voucher` through the escrow state machine as `CLAIM_PQ_TAB_TICKS` would on the escrow
    /// these terms open (nothing settled yet): one [`TabEscrow::claim`] per checkpoint. Returns
    /// the gross payout. No chain is contacted; whether the escrow is funded is not checked.
    pub fn claim_voucher_at_open(
        &self,
        voucher: &TabTickVoucher,
    ) -> Result<u64, PqTabSessionError> {
        if voucher.tab_id != self.payword_id || voucher.allowance_id != self.open.allowance_id {
            return Err(PqTabSessionError::WrongStatement);
        }
        let mut escrow = TabEscrow::opened(
            sha256,
            &self.payword_id,
            *self.payer.as_array(),
            *self.worker.as_array(),
            &self.open,
            self.token.map_or(NATIVE_SOL_MINT, |(t, _)| *t.mint.as_array()),
            0,
            0,
        );
        let mut payout = 0u64;
        for checkpoint in pq_tab_claim_checkpoints(&escrow.chain_id, 0, voucher) {
            payout += escrow
                .claim(&checkpoint, |block| {
                    keccak256_single_block(block).expect("104 B fits one block")
                })
                .map_err(PqTabSessionError::Settlement)?;
        }
        if escrow.settled_tick != voucher.tick {
            return Err(PqTabSessionError::Settlement(TabEscrowError::StaleOrOutOfRange));
        }
        Ok(payout)
    }
}

/// Worker side of a `DRGTAB01` escrow, pinned to the terms read back from the chain: verifies
/// streamed ticks and turns its highest voucher into permissionless `CLAIM_PQ_TAB_TICKS`
/// checkpoints.
pub struct PqTabWorker {
    program: Address,
    tab: Address,
    worker: Address,
    escrow: TabEscrow,
    verifier: TabTickVerifier,
}

impl PqTabWorker {
    /// Pin a verifier to the `416 B` escrow account bytes at `tab`. Refuses an escrow paying
    /// another worker, and recomputes `chain_id` from the committed terms.
    pub fn from_escrow(
        program: Address,
        tab: Address,
        worker: Address,
        account_data: &[u8],
    ) -> Result<Self, PqTabSessionError> {
        let escrow = TabEscrow::unpack(account_data).ok_or(PqTabSessionError::EscrowMismatch)?;
        let chain_id = pq_tab_chain_id(
            &Address::new_from_array(escrow.payword_id),
            &escrow.allowance_id,
            &escrow.payer_pq_root,
            &worker,
            &escrow.worker_ed448_id,
        );
        if escrow.worker != *worker.as_array()
            || escrow.chain_id != chain_id
            || escrow.settled_tick >= escrow.max_ticks
        {
            return Err(PqTabSessionError::EscrowMismatch);
        }
        // Keep the escrow's tick numbers throughout. Only the credit earned by this worker
        // starts at zero when it takes over at the on-chain checkpoint.
        let verifier = TabTickVerifier::resume(
            escrow.payword_id,
            escrow.allowance_id,
            chain_id,
            escrow.pay_root,
            escrow.max_ticks,
            escrow.unit_price,
            MAX_CLAIM_STEP_TICKS,
            escrow.settled_tick,
            escrow.last_preimage,
        )
        .map_err(PqTabSessionError::Stream)?;
        Ok(Self {
            program,
            tab,
            worker,
            escrow,
            verifier,
        })
    }

    pub fn tab(&self) -> Address {
        self.tab
    }

    /// The escrow account this session was pinned to.
    pub fn escrow(&self) -> &TabEscrow {
        &self.escrow
    }

    /// The verifier uses absolute ticks. Its `base_tick()` is the checkpoint at registration.
    pub fn verifier(&self) -> &TabTickVerifier {
        &self.verifier
    }

    /// Verify one tick from the payer; returns the ticks newly paid.
    pub fn verify_tick(&mut self, tick: &TabTickFrame) -> Result<u32, PqTabSessionError> {
        self.verifier.verify_tick(tick).map_err(PqTabSessionError::Stream)
    }

    /// Highest tick verified so far (absolute, including the on-chain checkpoint).
    pub fn highest_tick(&self) -> u32 {
        self.verifier.highest_tick()
    }

    /// The highest verified tick as an absolute voucher.
    pub fn voucher(&self) -> TabTickVoucher {
        self.verifier.current_voucher()
    }

    /// `CLAIM_PQ_TAB_TICKS` instructions settling every verified tick above `settled_tick`
    /// (one per `MAX_CLAIM_STEP_TICKS` steps, in order) to `payees`.
    pub fn claim_ixs(&self, payees: &TabPayees, token: Option<TabToken>) -> Vec<Instruction> {
        pq_tab_claim_checkpoints(&self.escrow.chain_id, self.escrow.settled_tick, &self.voucher())
            .iter()
            .map(|c| {
                ix_claim_pq_tab_ticks(
                    &self.program,
                    &self.tab,
                    &self.worker,
                    self.escrow.model_id,
                    payees,
                    token,
                    c,
                )
            })
            .collect()
    }
}

// -----------------------------------------------------------------------------------------------
// `DRGPOOL4` Anonymous Merkle Pool Coordinator (`AnonPoolState` + `PoolNullifierRecord` + `panzk-passkey`)
// -----------------------------------------------------------------------------------------------

/// Maximum serialized `DRGDEL02` v4 [`PoolDelegationBundle`] accepted over HTTP (`768 KiB`).
pub const MAX_POOL_BUNDLE_BYTES: usize = 768 << 10;
/// Maximum wire-encoded `Baggy` (`SHA3_128F`) conjunctive PQ signature length (`96 KiB`).
pub const MAX_POOL_PQ_SIG_BYTES: usize = 96 << 10;
/// Fixed `Baggy` parameter set for anonymous-pool conjunctive post-quantum authorization.
pub const ANON_POOL_PQ_PARAMS: BaggyParams = BaggyParams::SHA3_128F;
/// Domain tag of the conjunctive post-quantum `Baggy` leg message (matching `keygate-solana-policy`).
pub const ANON_POOL_PQ_LEG_DOMAIN: &[u8] = b"DRGPOOL/ANON-PQ-LEG/v1";

/// Canonical message signed by the per-deposit `Baggy` key for an anonymous-pool open:
/// `"DRGPOOL/ANON-PQ-LEG/v1" || pool_id || pq_key_id || nullifier || action_digest`.
pub fn anon_pool_pq_leg_message(
    pool_id: &[u8; 32],
    pq_key_id: &[u8; 32],
    nullifier: &[u8; 32],
    action_digest: &[u8; 32],
) -> Vec<u8> {
    let mut m = Vec::with_capacity(ANON_POOL_PQ_LEG_DOMAIN.len() + 128);
    m.extend_from_slice(ANON_POOL_PQ_LEG_DOMAIN);
    m.extend_from_slice(pool_id);
    m.extend_from_slice(pq_key_id);
    m.extend_from_slice(nullifier);
    m.extend_from_slice(action_digest);
    m
}

/// Encode a `BaggyPublicKey` into canonical 64 bytes (`pk_seed || pk_root`).
pub fn encode_baggy_pk(pk: &BaggyPublicKey) -> [u8; 64] {
    let mut out = [0u8; 64];
    out[..32].copy_from_slice(&pk.pk_seed);
    out[32..].copy_from_slice(&pk.pk_root);
    out
}

/// Decode canonical 64 bytes (`pk_seed || pk_root`) into a `BaggyPublicKey`.
pub fn decode_baggy_pk(bytes: &[u8; 64]) -> BaggyPublicKey {
    BaggyPublicKey {
        pk_seed: bytes[..32].try_into().unwrap(),
        pk_root: bytes[32..].try_into().unwrap(),
    }
}

/// Lamports a serving worker spends on one `OPEN_ANON_POOL_TAB` it submits: the rent of the
/// `416 B` escrow (which expiry refunds to the opener, not to the worker), the rent of the `152 B`
/// nullifier record, and the signature fee of the open. The fees of staging and cranking the
/// spend proof in the verifier program are not counted here: they scale with the proof of the
/// pool's pinned spend circuit.
pub const POOL_OPEN_WORKER_COST_LAMPORTS: u64 = (416 + 128) * 6_960 + (152 + 128) * 6_960 + 5_000;
/// A worker submits a pool open only for a deposit of at least this many times
/// [`POOL_OPEN_WORKER_COST_LAMPORTS`].
pub const MIN_POOL_TAB_DEPOSIT_COST_MULTIPLE: u64 = 4;
/// A worker submits a pool open only if the escrow stays open at least this many slots past the
/// chain's current slot (about an hour).
pub const MIN_POOL_TAB_TERM_SLOTS: u64 = 9_000;

/// The serving worker's minimum terms for an open it pays to submit. `chain_slot` is the slot the
/// worker read from its own RPC. An opener that never pays still costs the worker
/// [`POOL_OPEN_WORKER_COST_LAMPORTS`]; these terms make each such open lock
/// [`MIN_POOL_TAB_DEPOSIT_COST_MULTIPLE`] times that for [`MIN_POOL_TAB_TERM_SLOTS`] plus the
/// claim grace.
pub fn pool_open_worker_terms(
    denomination: u64,
    terms: &PoolTabTerms,
    chain_slot: u64,
) -> Result<(), String> {
    let min_deposit = POOL_OPEN_WORKER_COST_LAMPORTS * MIN_POOL_TAB_DEPOSIT_COST_MULTIPLE;
    if denomination < min_deposit {
        return Err(format!(
            "deposit {denomination} is below the {min_deposit} lamports this worker opens an escrow for"
        ));
    }
    let term = terms.expiry_slot.saturating_sub(chain_slot);
    if term < MIN_POOL_TAB_TERM_SLOTS {
        return Err(format!(
            "escrow expires {term} slots after chain slot {chain_slot}: this worker opens an escrow for at least {MIN_POOL_TAB_TERM_SLOTS}"
        ));
    }
    Ok(())
}

/// Configuration for hosting a `DRGPOOL4` anonymous Merkle pool on a `dreggference-node`.
#[derive(Clone, Debug)]
pub struct AnonPoolPolicyConfig {
    pub pool_id: [u8; 32],
    pub depth: u8,
    pub denomination: u64,
    pub qsag_vault: [u8; 32],
    pub qsag_program_id: Option<Address>,
    pub rp_id: Vec<u8>,
    pub origin: String,
    pub require_uv: bool,
    pub min_epoch: u64,
    /// The pool's pinned zero-knowledge spend gate (mirrors the on-chain `DRGPVLT4` vault): the
    /// verifier program and the digest of the spend verifying key.
    pub spend_gate: PoolSpendGate,
    /// `OperatorNodeIdentity::operator_id` of the worker this node serves as: the on-chain open
    /// reads it from the worker's identity account, and every escrow this pool opens commits it.
    pub worker_ed448_id: [u8; 32],
}

/// A `DRGTAB01` escrow opened from a `DRGPOOL4` anonymous pool: its address, the full terms it
/// was opened with (from which the serving worker builds its `TabTickVerifier`), and the spend
/// that funded it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AnonPoolTabBinding {
    pub pool_id: [u8; 32],
    pub chan_nym: [u8; 32],
    pub nullifier: [u8; 32],
    pub tab: [u8; 32],
    pub open: OpenPqTabArgs,
    pub refund_owner: [u8; 32],
    pub epoch: u64,
    pub denomination: u64,
    pub spent_slot: u64,
}

#[derive(Debug, Error)]
pub enum AnonPoolOpenError {
    #[error("NullifierAlreadySpent: pool nullifier has already been spent")]
    NullifierAlreadySpent,
    #[error("DepthMismatch: pool bundle depth {got} does not match expected {expected}")]
    DepthMismatch { expected: u8, got: usize },
    #[error("UnknownRoot: pool_root is not held in the DRGPOOL4 / delegation root rings")]
    UnknownRoot,
    #[error("PoolIdMismatch: bundle pool_id does not match pinned pool")]
    PoolIdMismatch,
    #[error("InvalidSpendTicketNonce: ticket_nonce must match canonical spend_ticket_nonce(pool_id)")]
    InvalidSpendTicketNonce,
    #[error("DenominationMismatch: amount {got} does not match pool denomination {expected}")]
    DenominationMismatch { expected: u64, got: u64 },
    #[error("InvalidFunding: {0}")]
    InvalidFunding(String),
    #[error("InsufficientVaultFunds: pool vault lacks denomination lamports")]
    InsufficientVaultFunds,
    #[error("InvalidBundle: {0}")]
    InvalidBundle(String),
    #[error("PolicyRejected: {0}")]
    PolicyRejected(String),
    #[error("ZkProofRejected: {0}")]
    ZkProofRejected(String),
    #[error("PqLegMissing: anonymous-pool open requires a conjunctive Baggy post-quantum signature")]
    PqLegMissing,
    #[error("PqLegMalformed: conjunctive Baggy post-quantum signature is malformed")]
    PqLegMalformed,
    #[error("PqLegBadSignature: conjunctive Baggy post-quantum key or signature does not verify")]
    PqLegBadSignature,
    #[error("PoolError: {0:?}")]
    Pool(AnonPoolError),
}

impl AnonPoolOpenError {
    pub fn http_status(&self) -> &'static str {
        match self {
            Self::NullifierAlreadySpent => "409 Conflict",
            Self::PolicyRejected(_)
            | Self::ZkProofRejected(_)
            | Self::PqLegMissing
            | Self::PqLegBadSignature => "403 Forbidden",
            Self::DepthMismatch { .. }
            | Self::UnknownRoot
            | Self::PoolIdMismatch
            | Self::InvalidSpendTicketNonce
            | Self::DenominationMismatch { .. }
            | Self::InvalidFunding(_)
            | Self::InsufficientVaultFunds
            | Self::InvalidBundle(_)
            | Self::PqLegMalformed
            | Self::Pool(_) => "400 Bad Request",
        }
    }
}

/// Prepared, verified `OPEN_ANON_POOL_TAB` transition ready to commit locally and/or submit
/// on-chain ([`AnonPoolLedger::open_ix`]) against a verified spend-proof stage.
#[derive(Clone, Debug)]
pub struct PreparedAnonPoolOpen {
    pub claim: PoolOpenClaim,
    pub binding: AnonPoolTabBinding,
    pub nullifier_record: PoolNullifierRecord,
    pub open_args: OpenAnonPoolTabArgs,
}

/// A bundle that verified for one open: its claim and the escrow it opens.
struct VerifiedPoolBundle {
    claim: PoolOpenClaim,
    terms: PoolTabTerms,
    open: OpenPqTabArgs,
    refund_owner: [u8; 32],
    epoch: u64,
}

/// Inclusion proof returned by [`AnonPoolLedger::merkle_proof_detailed`], automatically targeting
/// [`AnonPoolState::checkpoint_root_covering`] once available (`4,096`-deposit eviction protection)
/// and falling back to [`AnonPoolState::current_root`] before the next `64`-deposit checkpoint.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnonPoolMerkleProof {
    pub merkle_sibs: Vec<[u8; 32]>,
    pub merkle_dirs: Vec<bool>,
    pub pool_root: [u8; 32],
    pub is_checkpoint_root: bool,
    pub checkpoint_root: Option<[u8; 32]>,
    pub current_root: [u8; 32],
}

/// Inclusion proof against the on-chain 4-ary `TurboSHAKE256` `DRGPOOL4` tree, automatically
/// targeting [`AnonPoolState::checkpoint_root_covering`] once available and falling back to
/// [`AnonPoolState::current_root`] before the next `64`-deposit checkpoint.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnonPoolQuadMerkleProof {
    pub path: Vec<QuadStep>,
    pub pool_root: [u8; 32],
    pub is_checkpoint_root: bool,
    pub checkpoint_root: Option<[u8; 32]>,
    pub current_root: [u8; 32],
}

/// Maximum depth of the host-only binary `BLAKE3` passkey delegation tree (`DRGDEL02`).
const MAX_DELEGATION_TREE_DEPTH: usize = 20;

/// Single-chunk `BLAKE3` compression of `left || right` matching `panzk-passkey` `DRGDEL02`.
fn blake3_pair(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut cat = [0u8; 64];
    cat[..32].copy_from_slice(left);
    cat[32..].copy_from_slice(right);
    *blake3::hash(&cat).as_bytes()
}

/// Host-only binary `BLAKE3` sparse Merkle tree with fast (`RECENT_ROOTS_CAP`) and checkpoint
/// (`CHECKPOINT_ROOTS_CAP` every `CHECKPOINT_INTERVAL` deposits) root rings for off-chain
/// `panzk-passkey` `DRGDEL02` delegation bundles. Authoritative on-chain pool state lives
/// exclusively in the canonical 4-ary `TurboSHAKE256` `DRGPOOL4` [`AnonPoolState`].
#[derive(Clone)]
struct PasskeyDelegationTree {
    depth: usize,
    next_leaf_index: u32,
    zeros: [[u8; 32]; MAX_DELEGATION_TREE_DEPTH + 1],
    nodes: BTreeMap<(usize, u32), [u8; 32]>,
    recent_roots: Vec<[u8; 32]>,
    recent_head: usize,
    checkpoint_roots: Vec<[u8; 32]>,
    checkpoint_head: usize,
}

impl PasskeyDelegationTree {
    fn new(depth: usize) -> Result<Self, AnonPoolError> {
        if depth == 0 || depth > MAX_DELEGATION_TREE_DEPTH {
            return Err(AnonPoolError::InvalidDepth);
        }
        let mut zeros = [[0u8; 32]; MAX_DELEGATION_TREE_DEPTH + 1];
        for lvl in 1..=depth {
            zeros[lvl] = blake3_pair(&zeros[lvl - 1], &zeros[lvl - 1]);
        }
        let empty_root = zeros[depth];
        Ok(Self {
            depth,
            next_leaf_index: 0,
            zeros,
            nodes: BTreeMap::new(),
            recent_roots: vec![empty_root],
            recent_head: 0,
            checkpoint_roots: Vec::new(),
            checkpoint_head: 0,
        })
    }

    fn depth_u8(&self) -> u8 {
        self.depth as u8
    }

    fn node(&self, level: usize, index: u32) -> [u8; 32] {
        self.nodes
            .get(&(level, index))
            .copied()
            .unwrap_or(self.zeros[level])
    }

    fn current_root(&self) -> [u8; 32] {
        self.recent_roots[self.recent_head]
    }

    fn insert(&mut self, leaf: [u8; 32]) -> Result<(u32, [u8; 32]), AnonPoolError> {
        let cap = 1u64 << self.depth;
        if u64::from(self.next_leaf_index) >= cap {
            return Err(AnonPoolError::PoolFull);
        }
        let idx = self.next_leaf_index;
        self.nodes.insert((0, idx), leaf);
        let mut cur = leaf;
        let mut pos = idx;
        for lvl in 0..self.depth {
            let sib = self.node(lvl, pos ^ 1);
            cur = if (pos & 1) == 0 {
                blake3_pair(&cur, &sib)
            } else {
                blake3_pair(&sib, &cur)
            };
            pos >>= 1;
            self.nodes.insert((lvl + 1, pos), cur);
        }
        self.next_leaf_index = idx + 1;
        if self.recent_roots.len() < RECENT_ROOTS_CAP {
            self.recent_head = self.recent_roots.len();
            self.recent_roots.push(cur);
        } else {
            self.recent_head = (self.recent_head + 1) % RECENT_ROOTS_CAP;
            self.recent_roots[self.recent_head] = cur;
        }
        if self.next_leaf_index % CHECKPOINT_INTERVAL == 0 {
            if self.checkpoint_roots.len() < CHECKPOINT_ROOTS_CAP {
                self.checkpoint_head = self.checkpoint_roots.len();
                self.checkpoint_roots.push(cur);
            } else {
                self.checkpoint_head = (self.checkpoint_head + 1) % CHECKPOINT_ROOTS_CAP;
                self.checkpoint_roots[self.checkpoint_head] = cur;
            }
        }
        Ok((idx, cur))
    }

    fn is_known_root(&self, root: &[u8; 32]) -> bool {
        if *root == [0u8; 32] {
            return false;
        }
        self.recent_roots.iter().any(|r| r == root)
            || self.checkpoint_roots.iter().any(|r| r == root)
    }

    fn checkpoint_deposit_count_covering(&self, leaf_index: u32) -> Option<u32> {
        let n = self.next_leaf_index;
        let made = n / CHECKPOINT_INTERVAL;
        if leaf_index >= n || leaf_index / CHECKPOINT_INTERVAL + 1 > made {
            return None;
        }
        Some(made * CHECKPOINT_INTERVAL)
    }

    fn checkpoint_root_covering(&self, leaf_index: u32) -> Option<[u8; 32]> {
        self.checkpoint_deposit_count_covering(leaf_index)?;
        Some(self.checkpoint_roots[self.checkpoint_head])
    }

    fn opening(&self, index: u32) -> Option<(Vec<[u8; 32]>, Vec<bool>)> {
        if index >= self.next_leaf_index {
            return None;
        }
        let mut sibs = Vec::with_capacity(self.depth);
        let mut dirs = Vec::with_capacity(self.depth);
        let mut pos = index;
        for lvl in 0..self.depth {
            sibs.push(self.node(lvl, pos ^ 1));
            dirs.push((pos & 1) == 1);
            pos >>= 1;
        }
        Some((sibs, dirs))
    }

    fn node_at_prefix(&self, prefix_len: u32, level: usize, index: u32) -> [u8; 32] {
        let p = u64::from(prefix_len);
        let start = u64::from(index) << level;
        if start >= p {
            return self.zeros[level];
        }
        let end = (u64::from(index) + 1) << level;
        if end <= p {
            return self.node(level, index);
        }
        let left = self.node_at_prefix(prefix_len, level - 1, index * 2);
        let right = self.node_at_prefix(prefix_len, level - 1, index * 2 + 1);
        blake3_pair(&left, &right)
    }

    fn opening_at(
        &self,
        index: u32,
        prefix_len: u32,
    ) -> Option<(Vec<[u8; 32]>, Vec<bool>, [u8; 32])> {
        if prefix_len > self.next_leaf_index || index >= prefix_len {
            return None;
        }
        let mut sibs = Vec::with_capacity(self.depth);
        let mut dirs = Vec::with_capacity(self.depth);
        let mut pos = index;
        for lvl in 0..self.depth {
            sibs.push(self.node_at_prefix(prefix_len, lvl, pos ^ 1));
            dirs.push((pos & 1) == 1);
            pos >>= 1;
        }
        let root = self.node_at_prefix(prefix_len, self.depth, 0);
        Some((sibs, dirs, root))
    }
}

#[test]
fn deposit_refusal_preserves_both_trees_and_vault() {
    let policy = AnonPoolPolicyConfig {
        pool_id: [1; 32], depth: 1, denomination: 10,
        qsag_vault: [0; 32], qsag_program_id: None,
        rp_id: b"example.org".to_vec(), origin: "https://example.org".into(),
        require_uv: true, min_epoch: 1, worker_ed448_id: [2; 32],
        spend_gate: PoolSpendGate { verifier_program: [3; 32], spend_vk_digest: [4; 32] },
    };
    let address = Address::new_from_array([5; 32]);
    let mut pool = AnonPoolLedger::new(address, [6; 32], address, 1, address, policy).unwrap();
    let snapshot = |p: &AnonPoolLedger| (
        p.state.as_bytes().to_vec(), p.vault.as_bytes().to_vec(),
        p.quad_tree.len(), p.quad_tree.root(),
        p.delegation_tree.next_leaf_index, p.delegation_tree.current_root(),
    );
    pool.vault.set_liability_lamports(u64::MAX);
    let before = snapshot(&pool);
    assert!(pool.deposit_leaf([1; 32], 10, None).is_err());
    assert_eq!(snapshot(&pool), before);
    pool.vault.set_liability_lamports(0);
    for i in 0..2 {
        assert_eq!(pool.deposit_leaf([i + 1; 32], 10, None).unwrap().0, u32::from(i));
    }
    let before = snapshot(&pool);
    assert!(matches!(pool.deposit_leaf([3; 32], 10, None),
        Err(AnonPoolOpenError::Pool(AnonPoolError::PoolFull))));
    assert_eq!(snapshot(&pool), before);
}

/// Authoritative off-chain anonymous pool coordinator mirroring the canonical on-chain 4-ary
/// `TurboSHAKE256` `DRGPOOL4` account (`state` + `SparseQuadPoolTree`), alongside the host-only
/// binary `BLAKE3` `DRGDEL02` passkey delegation index, `PoolVaultState` conservation tracking,
/// and `PoolNullifierRecord` double-spend protection.
#[derive(Clone)]
pub struct AnonPoolLedger {
    program_id: Address,
    cluster_genesis: [u8; 32],
    worker: Address,
    model_id: u64,
    payer: Address,
    policy: AnonPoolPolicyConfig,
    rp_id_hash: [u8; 32],
    /// Canonical mirror of the on-chain `DRGPOOL4` 4-ary `TurboSHAKE256` account (`10,006 B`,
    /// `depth == POOL_QUAD_DEPTH`).
    state: AnonPoolState<Box<[u8]>>,
    /// Sparse 4-ary `TurboSHAKE256` mirror producing `DRGPOOL4` `QuadStep` openings for `op 19`.
    quad_tree: SparseQuadPoolTree,
    /// Host-only binary `BLAKE3` tree & root rings for off-chain `panzk-passkey` `DRGDEL02`
    /// delegation bundles.
    delegation_tree: PasskeyDelegationTree,
    vault: PoolVaultState<Box<[u8]>>,
    spent_nullifiers: BTreeMap<[u8; 32], PoolNullifierRecord>,
    in_flight_nullifiers: BTreeSet<[u8; 32]>,
    tabs_by_nym: BTreeMap<[u8; 32], AnonPoolTabBinding>,
}

/// Pre-checked anonymous-pool open carrying the decoded `DRGDEL02` bundle and derived claim/ix,
/// ready for lock-free zero-knowledge proof verification outside the `AnonPoolLedger` mutex.
pub struct PendingPoolOpen {
    bundle: PoolDelegationBundle,
    depth: usize,
    pool_id: [u8; 32],
    deployment: DelegationDeployment,
    pub prepared: PreparedAnonPoolOpen,
}

impl PendingPoolOpen {
    /// Run the CPU-intensive `panzk-passkey` zero-knowledge verification with NO ledger lock held.
    pub fn verify_zk_proof(self) -> Result<PreparedAnonPoolOpen, AnonPoolOpenError> {
        self.bundle
            .verify_in(self.depth, &self.pool_id, &self.deployment)
            .map_err(|e| AnonPoolOpenError::ZkProofRejected(format!("{e:?}")))?;
        Ok(self.prepared)
    }
}

impl AnonPoolLedger {
    fn deployment(&self) -> DelegationDeployment {
        DelegationDeployment::new(self.program_id.to_bytes(), self.cluster_genesis)
    }

    pub fn new(
        program_id: Address,
        cluster_genesis: [u8; 32],
        worker: Address,
        model_id: u64,
        payer: Address,
        policy: AnonPoolPolicyConfig,
    ) -> Result<Self, AnonPoolError> {
        let (_, pool_bump) = anon_pool_pda(&program_id, &policy.pool_id);
        let (_, vault_bump) = anon_pool_vault_pda(&program_id, &policy.pool_id);
        let qsag_program = policy
            .qsag_program_id
            .map_or([0u8; 32], |program| program.to_bytes());
        let state = AnonPoolState::new_boxed(&AnonPoolParams {
            pool_id: policy.pool_id,
            payment_mint: NATIVE_SOL_MINT,
            denomination: policy.denomination,
            qsag_vault: policy.qsag_vault,
            qsag_program,
            depth: POOL_QUAD_DEPTH as u8,
            bump: pool_bump,
        })?;
        let quad_tree =
            SparseQuadPoolTree::new(POOL_QUAD_DEPTH).ok_or(AnonPoolError::InvalidDepth)?;
        debug_assert_eq!(state.current_root(), quad_tree.root());
        let delegation_tree = PasskeyDelegationTree::new(usize::from(policy.depth))?;
        let vault = PoolVaultState::new_boxed(&policy.pool_id, vault_bump, &policy.spend_gate)?;
        let rp_id_hash = sha256(&[&policy.rp_id]);
        Ok(Self {
            program_id,
            cluster_genesis,
            worker,
            model_id,
            payer,
            policy,
            rp_id_hash,
            state,
            quad_tree,
            delegation_tree,
            vault,
            spent_nullifiers: BTreeMap::new(),
            in_flight_nullifiers: BTreeSet::new(),
            tabs_by_nym: BTreeMap::new(),
        })
    }

    /// The `OPEN_ANON_POOL_TAB` instruction of `prepared`, paid by this ledger's payer and
    /// consuming `zk_stage`: a proof stage in the pool's pinned verifier program, written by that
    /// payer, whose spend proof for `prepared.claim` has been cranked to verified.
    pub fn open_ix(&self, prepared: &PreparedAnonPoolOpen, zk_stage: &Address) -> Instruction {
        ix_open_anon_pool_tab(
            &self.program_id,
            &self.payer,
            &self.worker,
            &Address::new_from_array(self.policy.spend_gate.verifier_program),
            zk_stage,
            &prepared.open_args,
        )
    }

    /// Release an in-flight nullifier reservation after a failed/aborted open attempt.
    pub fn release_in_flight(&mut self, nullifier: &[u8; 32]) {
        self.in_flight_nullifiers.remove(nullifier);
    }

    pub fn pool_id(&self) -> [u8; 32] {
        *self.state.pool_id()
    }

    /// Canonical 4-ary `TurboSHAKE256` `DRGPOOL4` state matching on-chain op `17`/`18`/`19`.
    pub fn state(&self) -> &AnonPoolState<Box<[u8]>> {
        &self.state
    }

    /// Alias for [`Self::state`] (the canonical 4-ary `TurboSHAKE256` `DRGPOOL4` state).
    pub fn quad_state(&self) -> &AnonPoolState<Box<[u8]>> {
        &self.state
    }

    /// Configured depth of the off-chain binary `DRGDEL02` passkey delegation tree.
    pub fn delegation_depth(&self) -> u8 {
        self.delegation_tree.depth_u8()
    }

    /// Live head root of the off-chain binary `DRGDEL02` passkey delegation tree.
    pub fn delegation_current_root(&self) -> [u8; 32] {
        self.delegation_tree.current_root()
    }

    /// Validate live on-chain RPC account bytes of `pool_pda` against this ledger's canonical
    /// 4-ary `TurboSHAKE256` `DRGPOOL4` header and root rings (refusing legacy `DRGPOOL2`
    /// accounts, mismatched parameters, wrong leaf index, or mismatched root history).
    pub fn confirm_onchain_quad_state(&self, account_data: &[u8]) -> bool {
        let Some(chain) = AnonPoolState::load_strict(account_data) else {
            return false;
        };
        if chain.header() != self.state.header() {
            return false;
        }
        let expected_root = self.state.current_root();
        chain.current_root() == expected_root
            && chain.is_known_root(&expected_root)
            && chain.root_count() == self.state.root_count()
            && chain.checkpoint_count() == self.state.checkpoint_count()
            && chain.recent_roots().eq(self.state.recent_roots())
            && chain.checkpoint_roots().eq(self.state.checkpoint_roots())
    }

    pub fn vault(&self) -> &PoolVaultState<Box<[u8]>> {
        &self.vault
    }

    pub fn policy(&self) -> &AnonPoolPolicyConfig {
        &self.policy
    }

    /// [`pool_open_worker_terms`] for an open of this pool's denomination.
    pub fn check_worker_open_terms(
        &self,
        terms: &PoolTabTerms,
        chain_slot: u64,
    ) -> Result<(), AnonPoolOpenError> {
        pool_open_worker_terms(self.state.denomination(), terms, chain_slot)
            .map_err(AnonPoolOpenError::PolicyRejected)
    }

    pub fn nullifier_record(&self, nullifier: &[u8; 32]) -> Option<&PoolNullifierRecord> {
        self.spent_nullifiers.get(nullifier)
    }

    pub fn binding_by_nym(&self, chan_nym: &[u8; 32]) -> Option<&AnonPoolTabBinding> {
        self.tabs_by_nym.get(chan_nym)
    }

    /// Record a fixed-denomination deposit leaf (direct signer or verified `qsag` `SPEND_ATOMIC_1TX`
    /// payload) and return `(leaf_index, new_root, deposit_ix)`.
    pub fn deposit_leaf(
        &mut self,
        id_leaf: [u8; 32],
        amount: u64,
        qsag_funding: Option<(u8, &[u8])>,
    ) -> Result<(u32, [u8; 32], Instruction), AnonPoolOpenError> {
        let denomination = self.state.denomination();
        let pool_id = *self.state.pool_id();
        let qsag_vault = *self.state.qsag_vault();
        if amount != denomination {
            return Err(AnonPoolOpenError::DenominationMismatch {
                expected: denomination,
                got: amount,
            });
        }
        let deposit_ix = match qsag_funding {
            Some((profile, ix_bytes)) => {
                if qsag_vault == [0u8; 32] {
                    return Err(AnonPoolOpenError::InvalidFunding(
                        "pool has no configured qsag_vault".into(),
                    ));
                }
                let decoded = decode_qsag_spend_atomic_1tx(ix_bytes, profile).ok_or_else(|| {
                    AnonPoolOpenError::InvalidFunding(
                        "invalid qsag SPEND_ATOMIC_1TX_POOL instruction payload".into(),
                    )
                })?;
                if decoded.amount != denomination {
                    return Err(AnonPoolOpenError::DenominationMismatch {
                        expected: denomination,
                        got: decoded.amount,
                    });
                }
                if decoded.pool_id != pool_id || decoded.id_leaf != id_leaf {
                    return Err(AnonPoolOpenError::InvalidFunding(
                        "qsag spend is signed for another pool or leaf".into(),
                    ));
                }
                let qsag_prog = Address::new_from_array(*self.state.qsag_program());
                ix_deposit_anon_pool_leaf_qsag_1tx(
                    &self.program_id,
                    &pool_id,
                    &qsag_prog,
                    &Address::new_from_array(qsag_vault),
                    id_leaf,
                )
            }
            None => ix_deposit_anon_pool_leaf(
                &self.program_id,
                &self.payer,
                &pool_id,
                id_leaf,
            ),
        };

        let (index, root) = self.record_deposit(id_leaf)?;
        Ok((index, root, deposit_ix))
    }

    fn record_deposit(&mut self, id_leaf: [u8; 32]) -> Result<(u32, [u8; 32]), AnonPoolOpenError> {
        // The binary delegation tree can fill before the canonical quad tree.
        // Check every later refusal before the first append, without copying
        // either sparse tree. insert_leaf checks the canonical capacity and leaf.
        let idx = self.state.next_leaf_index();
        if idx != self.quad_tree.len() || idx != self.delegation_tree.next_leaf_index {
            return Err(AnonPoolOpenError::InvalidBundle("inconsistent deposit indices".into()));
        }
        if u64::from(idx) >= 1u64 << self.delegation_tree.depth
            || u64::from(idx) >= 1u64 << (2 * self.quad_tree.depth())
        {
            return Err(AnonPoolOpenError::Pool(AnonPoolError::PoolFull));
        }
        let liability = self
            .vault
            .liability_lamports()
            .checked_add(self.state.denomination())
            .ok_or_else(|| AnonPoolOpenError::InvalidBundle("vault liability overflow".into()))?;
        let (idx_q, root_q) = self
            .state
            .insert_leaf(id_leaf)
            .map_err(AnonPoolOpenError::Pool)?;
        let (idx_qt, root_qt) = self
            .quad_tree
            .insert(id_leaf)
            .ok_or(AnonPoolOpenError::Pool(AnonPoolError::PoolFull))?;
        debug_assert_eq!(idx_q, idx_qt);
        debug_assert_eq!(root_q, root_qt);
        let (idx_d, root_d) = self
            .delegation_tree
            .insert(id_leaf)
            .map_err(AnonPoolOpenError::Pool)?;
        debug_assert_eq!(idx_d, idx_q);
        self.vault.set_liability_lamports(liability);
        self.vault
            .set_total_deposits(self.vault.total_deposits().saturating_add(1));
        Ok((idx_d, root_d))
    }

    /// Generate the `O(D)` binary `BLAKE3` Merkle inclusion proof for `leaf_index` against the
    /// off-chain `DRGDEL02` delegation tree, automatically targeting the covering `64`-deposit
    /// checkpoint root once available (`4,096`-deposit eviction resistance) and falling back to
    /// the current head root otherwise.
    pub fn merkle_proof_detailed(&self, leaf_index: u32) -> Option<AnonPoolMerkleProof> {
        let current_root = self.delegation_tree.current_root();
        if let (Some(ckpt_n), Some(ckpt_root)) = (
            self.delegation_tree
                .checkpoint_deposit_count_covering(leaf_index),
            self.delegation_tree.checkpoint_root_covering(leaf_index),
        ) {
            let (merkle_sibs, merkle_dirs, opened_root) =
                self.delegation_tree.opening_at(leaf_index, ckpt_n)?;
            debug_assert_eq!(opened_root, ckpt_root);
            Some(AnonPoolMerkleProof {
                merkle_sibs,
                merkle_dirs,
                pool_root: ckpt_root,
                is_checkpoint_root: true,
                checkpoint_root: Some(ckpt_root),
                current_root,
            })
        } else {
            let (merkle_sibs, merkle_dirs) = self.delegation_tree.opening(leaf_index)?;
            Some(AnonPoolMerkleProof {
                merkle_sibs,
                merkle_dirs,
                pool_root: current_root,
                is_checkpoint_root: false,
                checkpoint_root: None,
                current_root,
            })
        }
    }

    /// Generate the `O(D)` binary `BLAKE3` Merkle inclusion proof `(merkle_sibs, merkle_dirs, root)`
    /// for `leaf_index` (preferring `checkpoint_root_covering(leaf_index)` once available).
    pub fn merkle_proof(&self, leaf_index: u32) -> Option<(Vec<[u8; 32]>, Vec<bool>, [u8; 32])> {
        let p = self.merkle_proof_detailed(leaf_index)?;
        Some((p.merkle_sibs, p.merkle_dirs, p.pool_root))
    }

    /// Generate the 4-ary `TurboSHAKE256` `DRGPOOL4` inclusion proof for `leaf_index`, targeting
    /// [`AnonPoolState::checkpoint_root_covering`] on `state` once available and falling back
    /// to [`AnonPoolState::current_root`].
    pub fn quad_merkle_proof_detailed(&self, leaf_index: u32) -> Option<AnonPoolQuadMerkleProof> {
        let current_root = self.state.current_root();
        if let (Some(ckpt_n), Some(ckpt_root)) = (
            self.state.checkpoint_deposit_count_covering(leaf_index),
            self.state.checkpoint_root_covering(leaf_index),
        ) {
            let (path, opened_root) = self.quad_tree.opening_at(leaf_index, ckpt_n)?;
            debug_assert_eq!(opened_root, ckpt_root);
            Some(AnonPoolQuadMerkleProof {
                path,
                pool_root: ckpt_root,
                is_checkpoint_root: true,
                checkpoint_root: Some(ckpt_root),
                current_root,
            })
        } else {
            let (path, opened_root) = self.quad_tree.opening(leaf_index)?;
            debug_assert_eq!(opened_root, current_root);
            Some(AnonPoolQuadMerkleProof {
                path,
                pool_root: current_root,
                is_checkpoint_root: false,
                checkpoint_root: None,
                current_root,
            })
        }
    }

    /// Cheap metadata + policy + root + nullifier check of a `DRGDEL02` v3
    /// [`PoolDelegationBundle`] opening an escrow with `terms` under the ledger lock, atomically
    /// reserving `nullifier` in `in_flight_nullifiers` so concurrent double-opens cannot race
    /// quorum fan-out or submit duplicate on-chain transactions. Call
    /// [`PendingPoolOpen::verify_zk_proof`] AFTER dropping the ledger mutex, and call
    /// [`Self::release_in_flight`] if the open aborts before [`Self::commit_open_tab`].
    #[allow(clippy::too_many_arguments)]
    pub fn precheck_and_reserve_open_tab(
        &mut self,
        bundle_bytes: &[u8],
        pq_key: Option<&BaggyPublicKey>,
        pq_signature: Option<&[u8]>,
        terms: &PoolTabTerms,
        refund_owner: Option<[u8; 32]>,
        current_slot: u64,
    ) -> Result<PendingPoolOpen, AnonPoolOpenError> {
        let (bundle, v) = self.precheck_own_open(
            bundle_bytes,
            pq_key,
            pq_signature,
            terms,
            refund_owner,
            current_slot,
        )?;
        let claim = v.claim;
        let pool_id = claim.pool_id;
        if self.in_flight_nullifiers.contains(&claim.nullifier) {
            return Err(AnonPoolOpenError::NullifierAlreadySpent);
        }
        if self.vault.liability_lamports() < claim.amount {
            return Err(AnonPoolOpenError::InsufficientVaultFunds);
        }
        let prepared = self.prepared_open(&v, current_slot);
        self.in_flight_nullifiers.insert(claim.nullifier);
        Ok(PendingPoolOpen {
            bundle,
            depth: usize::from(self.delegation_tree.depth_u8()),
            pool_id,
            deployment: self.deployment(),
            prepared,
        })
    }

    /// Fully verify (policy, conjunctive Baggy PQ leg, claim, and zero-knowledge proof) a bundle
    /// opening an escrow with `terms`, without mutating state.
    #[allow(clippy::too_many_arguments)]
    pub fn prepare_open_tab(
        &self,
        bundle_bytes: &[u8],
        pq_key: Option<&BaggyPublicKey>,
        pq_signature: Option<&[u8]>,
        terms: &PoolTabTerms,
        refund_owner: Option<[u8; 32]>,
        current_slot: u64,
    ) -> Result<PreparedAnonPoolOpen, AnonPoolOpenError> {
        let (bundle, v) = self.precheck_own_open(
            bundle_bytes,
            pq_key,
            pq_signature,
            terms,
            refund_owner,
            current_slot,
        )?;
        let claim = v.claim;
        let pool_id = claim.pool_id;
        if self.vault.liability_lamports() < claim.amount {
            return Err(AnonPoolOpenError::InsufficientVaultFunds);
        }
        bundle
            .verify_in(
                usize::from(self.delegation_tree.depth_u8()),
                &pool_id,
                &self.deployment(),
            )
            .map_err(|e| AnonPoolOpenError::ZkProofRejected(format!("{e:?}")))?;
        Ok(self.prepared_open(&v, current_slot))
    }

    /// [`Self::precheck_open_bundle`] for an open this node serves itself, on its own model.
    #[allow(clippy::too_many_arguments)]
    fn precheck_own_open(
        &self,
        bundle_bytes: &[u8],
        pq_key: Option<&BaggyPublicKey>,
        pq_signature: Option<&[u8]>,
        terms: &PoolTabTerms,
        refund_owner: Option<[u8; 32]>,
        current_slot: u64,
    ) -> Result<(PoolDelegationBundle, VerifiedPoolBundle), AnonPoolOpenError> {
        if terms.model_id != self.model_id {
            return Err(AnonPoolOpenError::PolicyRejected(format!(
                "escrow terms name model {} but this worker serves model {}",
                terms.model_id, self.model_id
            )));
        }
        self.precheck_open_bundle(
            bundle_bytes,
            pq_key,
            pq_signature,
            terms,
            refund_owner,
            current_slot,
            self.worker,
            &self.policy.worker_ed448_id,
        )
    }

    /// The open arguments, nullifier record and escrow binding of a verified bundle.
    fn prepared_open(&self, v: &VerifiedPoolBundle, current_slot: u64) -> PreparedAnonPoolOpen {
        let claim = v.claim;
        let (_, null_bump) = pool_nullifier_pda(&self.program_id, &claim.pool_id, &claim.nullifier);
        let open_args = OpenAnonPoolTabArgs {
            claim,
            terms: v.terms,
            refund_owner: v.refund_owner,
        };
        PreparedAnonPoolOpen {
            claim,
            binding: AnonPoolTabBinding {
                pool_id: claim.pool_id,
                chan_nym: claim.chan_nym,
                nullifier: claim.nullifier,
                tab: claim.channel_pda,
                open: v.open,
                refund_owner: v.refund_owner,
                epoch: v.epoch,
                denomination: claim.amount,
                spent_slot: current_slot,
            },
            nullifier_record: PoolNullifierRecord {
                pool_id: claim.pool_id,
                nullifier: claim.nullifier,
                chan_nym: claim.chan_nym,
                channel_pda: claim.channel_pda,
                spent_slot: current_slot,
                bump: null_bump,
            },
            open_args,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn precheck_open_bundle(
        &self,
        bundle_bytes: &[u8],
        pq_key: Option<&BaggyPublicKey>,
        pq_signature: Option<&[u8]>,
        terms: &PoolTabTerms,
        refund_owner: Option<[u8; 32]>,
        current_slot: u64,
        worker: Address,
        worker_ed448_id: &[u8; 32],
    ) -> Result<(PoolDelegationBundle, VerifiedPoolBundle), AnonPoolOpenError> {
        let pq_key = pq_key.ok_or(AnonPoolOpenError::PqLegMissing)?;
        let raw_pq_sig = pq_signature.ok_or(AnonPoolOpenError::PqLegMissing)?;
        if raw_pq_sig.len() > MAX_POOL_PQ_SIG_BYTES {
            return Err(AnonPoolOpenError::PqLegMalformed);
        }
        let pq_sig = BaggySig::from_wire_bytes(&ANON_POOL_PQ_PARAMS, raw_pq_sig)
            .ok_or(AnonPoolOpenError::PqLegMalformed)?;
        if bundle_bytes.len() > MAX_POOL_BUNDLE_BYTES {
            return Err(AnonPoolOpenError::InvalidBundle(
                "DRGDEL02 pool bundle exceeds 768 KiB limit".into(),
            ));
        }
        let bundle = PoolDelegationBundle::from_bytes(bundle_bytes)
            .map_err(|e| AnonPoolOpenError::InvalidBundle(format!("{e:?}")))?;

        if !matches!(
            bundle.profile,
            PasskeyProfile::Everyday80 | PasskeyProfile::Standard128
        ) {
            return Err(AnonPoolOpenError::PolicyRejected(
                "unsupported passkey proof profile".into(),
            ));
        }
        if bundle.base != DEFAULT_STATEMENT_BASE {
            return Err(AnonPoolOpenError::PolicyRejected(
                "bundle statement base does not match DEFAULT_STATEMENT_BASE".into(),
            ));
        }
        if bundle.cdj_len == 0 || bundle.cdj_len > MAX_ZK_CDJ_LEN {
            return Err(AnonPoolOpenError::PolicyRejected(
                "bundle clientDataJSON length out of bounds".into(),
            ));
        }
        if bundle.stored_sign_count != 0 {
            return Err(AnonPoolOpenError::PolicyRejected(
                "anonymous pool bundle must use canonical stored_sign_count == 0".into(),
            ));
        }
        if self.policy.require_uv && !bundle.require_uv {
            return Err(AnonPoolOpenError::PolicyRejected(
                "bundle does not prove user verification (UV)".into(),
            ));
        }
        if sha256(&[&bundle.rp_id]) != self.rp_id_hash {
            return Err(AnonPoolOpenError::PolicyRejected(
                "bundle rp_id does not match pinned relying party".into(),
            ));
        }
        if bundle.origin != self.policy.origin {
            return Err(AnonPoolOpenError::PolicyRejected(
                "bundle origin does not match pinned origin".into(),
            ));
        }
        if bundle.epoch < self.policy.min_epoch {
            return Err(AnonPoolOpenError::PolicyRejected(format!(
                "bundle epoch {} is below min_epoch {}",
                bundle.epoch, self.policy.min_epoch
            )));
        }
        bundle
            .scope
            .check_live(bundle.epoch)
            .map_err(|e| AnonPoolOpenError::InvalidBundle(format!("{e:?}")))?;

        // Fail-closed pool pinning checks BEFORE expensive proof verification.
        let pool_id = *self.state.pool_id();
        let depth = self.delegation_tree.depth_u8();
        let denomination = self.state.denomination();
        let qsag_vault = *self.state.qsag_vault();
        if bundle.pool.pool_id != pool_id {
            return Err(AnonPoolOpenError::PoolIdMismatch);
        }
        if bundle.pool.depth != usize::from(depth) {
            return Err(AnonPoolOpenError::DepthMismatch {
                expected: depth,
                got: bundle.pool.depth,
            });
        }
        let expected_spend_nonce = spend_ticket_nonce(&pool_id);
        if bundle.pool.ticket_nonce != expected_spend_nonce
            || bundle.pool.ticket_nonce == bundle.pool.channel_pda
        {
            return Err(AnonPoolOpenError::InvalidSpendTicketNonce);
        }
        if !self.delegation_tree.is_known_root(&bundle.pool.pool_root) {
            return Err(AnonPoolOpenError::UnknownRoot);
        }
        if self.spent_nullifiers.contains_key(&bundle.pool.nullifier) {
            return Err(AnonPoolOpenError::NullifierAlreadySpent);
        }
        if bundle.pool.pq_key_id == [0u8; 32] {
            return Err(AnonPoolOpenError::PolicyRejected(
                "bundle pool.pq_key_id must be non-zero".into(),
            ));
        }
        if terms.payer_pq_root != bundle.pool.pq_key_id {
            return Err(AnonPoolOpenError::PolicyRejected(
                "escrow terms.payer_pq_root does not match leaf-committed pq_key_id".into(),
            ));
        }
        let presented_pq_id = BaggyKeyBinding::new(&ANON_POOL_PQ_PARAMS, pq_key).identity();
        if presented_pq_id != bundle.pool.pq_key_id {
            return Err(AnonPoolOpenError::PqLegBadSignature);
        }
        let action_digest = delegation_challenge_in(
            &self.deployment(),
            &bundle.pk_chan,
            bundle.epoch,
            &bundle.scope,
        );
        let pq_msg = anon_pool_pq_leg_message(
            &pool_id,
            &bundle.pool.pq_key_id,
            &bundle.pool.nullifier,
            &action_digest,
        );
        if !baggy_verify(&ANON_POOL_PQ_PARAMS, pq_key, &pq_msg, &pq_sig) {
            return Err(AnonPoolOpenError::PqLegBadSignature);
        }
        // The channel's grant spends a positive part of the deposit: a debit of `spend_cap` from a
        // fresh meter on the deposit's slice `[0, denomination)` (`debit64_ne_zero_iff`).
        if !dregg_authmesh::Meter::default().debit_within(denomination, bundle.scope.spend_cap) {
            return Err(AnonPoolOpenError::DenominationMismatch {
                expected: denomination,
                got: bundle.scope.spend_cap,
            });
        }

        let refund_owner_arr = refund_owner.unwrap_or(bundle.pk_chan);
        if bundle.pk_chan == [0u8; 32]
            || bundle.pk_chan == worker.to_bytes()
            || VerifyingKey::from_bytes(&bundle.pk_chan).is_err()
            || refund_owner_arr == [0u8; 32]
            || (qsag_vault != [0u8; 32] && refund_owner_arr == qsag_vault)
        {
            return Err(AnonPoolOpenError::InvalidBundle(
                "invalid pk_chan or refund_owner".into(),
            ));
        }

        // The escrow address commits every term, the worker identity and the refund recipient
        // through its nonce, and the bundle's statement commits the escrow address.
        let (open, tab) = pool_tab_address(
            &self.program_id,
            terms,
            denomination,
            &bundle.pool.nullifier,
            worker_ed448_id,
            &Address::new_from_array(refund_owner_arr),
        )
        .ok_or_else(|| {
            AnonPoolOpenError::InvalidBundle(
                "escrow max_ticks does not divide the pool denomination".into(),
            )
        })?;
        open.validate(current_slot, &NATIVE_SOL_MINT)
            .map_err(|e| AnonPoolOpenError::InvalidBundle(format!("escrow terms: {e:?}")))?;
        let channel_pda = tab.to_bytes();
        if bundle.scope.channel_id != channel_pda || bundle.pool.channel_pda != channel_pda {
            return Err(AnonPoolOpenError::InvalidBundle(
                "bundle scope.channel_id / pool.channel_pda does not match the DRGTAB01 escrow of these terms"
                    .into(),
            ));
        }

        let claim = PoolOpenClaim {
            pool_id,
            depth: bundle.pool.depth as u8,
            pool_root: bundle.pool.pool_root,
            ticket_nonce: bundle.pool.ticket_nonce,
            nullifier: bundle.pool.nullifier,
            chan_nym: bundle.pool.chan_nym,
            channel_pda,
            amount: denomination,
        };
        self.verify_delegation_open_claim(
            &claim,
            self.spent_nullifiers.contains_key(&claim.nullifier),
        )?;

        let verified = VerifiedPoolBundle {
            claim,
            terms: *terms,
            open,
            refund_owner: refund_owner_arr,
            epoch: bundle.epoch,
        };
        Ok((bundle, verified))
    }

    fn verify_delegation_open_claim(
        &self,
        claim: &PoolOpenClaim,
        already_spent: bool,
    ) -> Result<(), AnonPoolOpenError> {
        if already_spent {
            return Err(AnonPoolOpenError::NullifierAlreadySpent);
        }
        let pool_id = *self.state.pool_id();
        if claim.pool_id != pool_id {
            return Err(AnonPoolOpenError::PoolIdMismatch);
        }
        let depth = self.delegation_tree.depth_u8();
        if claim.depth != depth {
            return Err(AnonPoolOpenError::DepthMismatch {
                expected: depth,
                got: usize::from(claim.depth),
            });
        }
        if !self.delegation_tree.is_known_root(&claim.pool_root) {
            return Err(AnonPoolOpenError::UnknownRoot);
        }
        let expected_nonce = spend_ticket_nonce(&pool_id);
        if claim.ticket_nonce != expected_nonce || claim.ticket_nonce == claim.channel_pda {
            return Err(AnonPoolOpenError::InvalidSpendTicketNonce);
        }
        if claim.nullifier == [0u8; 32] {
            return Err(AnonPoolOpenError::Pool(AnonPoolError::ZeroNullifier));
        }
        if claim.chan_nym == [0u8; 32] {
            return Err(AnonPoolOpenError::Pool(AnonPoolError::ZeroChanNym));
        }
        if claim.channel_pda == [0u8; 32] {
            return Err(AnonPoolOpenError::Pool(AnonPoolError::ZeroChannelPda));
        }
        let denomination = self.state.denomination();
        if claim.amount != denomination {
            return Err(AnonPoolOpenError::DenominationMismatch {
                expected: denomination,
                got: claim.amount,
            });
        }
        Ok(())
    }

    /// Atomically commit a [`PreparedAnonPoolOpen`] into the pool nullifier set & vault ledger.
    pub fn commit_open_tab(
        &mut self,
        prepared: &PreparedAnonPoolOpen,
    ) -> Result<(), AnonPoolOpenError> {
        let already_spent = self
            .spent_nullifiers
            .contains_key(&prepared.claim.nullifier);
        self.verify_delegation_open_claim(&prepared.claim, already_spent)?;
        let liability = self
            .vault
            .liability_lamports()
            .checked_sub(prepared.claim.amount)
            .ok_or(AnonPoolOpenError::InsufficientVaultFunds)?;
        self.vault.set_liability_lamports(liability);
        self.vault
            .set_total_opens(self.vault.total_opens().saturating_add(1));
        self.in_flight_nullifiers.remove(&prepared.claim.nullifier);
        self.spent_nullifiers
            .insert(prepared.claim.nullifier, prepared.nullifier_record);
        self.tabs_by_nym
            .insert(prepared.binding.chan_nym, prepared.binding);
        Ok(())
    }

    /// Convenience helper combining [`Self::prepare_open_tab`] and [`Self::commit_open_tab`].
    #[allow(clippy::too_many_arguments)]
    pub fn verify_and_open_tab(
        &mut self,
        bundle_bytes: &[u8],
        pq_key: Option<&BaggyPublicKey>,
        pq_signature: Option<&[u8]>,
        terms: &PoolTabTerms,
        refund_owner: Option<[u8; 32]>,
        current_slot: u64,
    ) -> Result<PreparedAnonPoolOpen, AnonPoolOpenError> {
        let prepared = self.prepare_open_tab(
            bundle_bytes,
            pq_key,
            pq_signature,
            terms,
            refund_owner,
            current_slot,
        )?;
        self.commit_open_tab(&prepared)?;
        Ok(prepared)
    }
}

#[cfg(feature = "litesvm-harness")]
/// Parse instruction `ix_idx`'s raw data slice from a serialized Solana `Instructions` sysvar.
fn sysvar_ix_data(sysvar: &[u8], ix_idx: usize) -> Option<&[u8]> {
    let n = u16::from_le_bytes(sysvar.get(0..2)?.try_into().ok()?) as usize;
    if ix_idx >= n {
        return None;
    }
    let off = u16::from_le_bytes(sysvar.get(2 + ix_idx * 2..4 + ix_idx * 2)?.try_into().ok()?)
        as usize;
    let num_accts = u16::from_le_bytes(sysvar.get(off..off + 2)?.try_into().ok()?) as usize;
    let p = off.checked_add(2)?.checked_add(num_accts.checked_mul(33)?)?.checked_add(32)?;
    let dlen = u16::from_le_bytes(sysvar.get(p..p + 2)?.try_into().ok()?) as usize;
    sysvar.get(p + 2..p + 2 + dlen)
}

#[cfg(feature = "litesvm-harness")]
fn verify_full_ed25519_precompile(data: &[u8], sysvar: Option<&[u8]>) -> Result<(), ()> {
    if data.len() < 2 {
        return Err(());
    }
    let num_sigs = data[0] as usize;
    if num_sigs == 0 || data[1] != 0 {
        return Err(());
    }
    let header_end = 2usize
        .checked_add(num_sigs.checked_mul(14).ok_or(())?)
        .ok_or(())?;
    if data.len() < header_end {
        return Err(());
    }
    let slice_from = |ix: u16, off: usize, len: usize| -> Result<&[u8], ()> {
        let src = if ix == u16::MAX {
            data
        } else {
            let sv = sysvar.ok_or(())?;
            sysvar_ix_data(sv, usize::from(ix)).ok_or(())?
        };
        src.get(off..off.checked_add(len).ok_or(())?).ok_or(())
    };
    for i in 0..num_sigs {
        let base = 2 + i * 14;
        let sig_off = u16::from_le_bytes(data[base..base + 2].try_into().unwrap()) as usize;
        let sig_ix = u16::from_le_bytes(data[base + 2..base + 4].try_into().unwrap());
        let pk_off = u16::from_le_bytes(data[base + 4..base + 6].try_into().unwrap()) as usize;
        let pk_ix = u16::from_le_bytes(data[base + 6..base + 8].try_into().unwrap());
        let msg_off = u16::from_le_bytes(data[base + 8..base + 10].try_into().unwrap()) as usize;
        let msg_len = u16::from_le_bytes(data[base + 10..base + 12].try_into().unwrap()) as usize;
        let msg_ix = u16::from_le_bytes(data[base + 12..base + 14].try_into().unwrap());
        let sig_bytes: [u8; 64] = slice_from(sig_ix, sig_off, 64)?.try_into().map_err(|_| ())?;
        let pk_bytes: [u8; 32] = slice_from(pk_ix, pk_off, 32)?.try_into().map_err(|_| ())?;
        let msg = slice_from(msg_ix, msg_off, msg_len)?;
        let vk = ed25519_dalek::VerifyingKey::from_bytes(&pk_bytes).map_err(|_| ())?;
        let sig = ed25519_dalek::Signature::from_bytes(&sig_bytes);
        vk.verify_strict(msg, &sig).map_err(|_| ())?;
    }
    Ok(())
}

#[cfg(feature = "litesvm-harness")]
solana_program_runtime::declare_process_instruction!(
    FullEd25519SigVerifyPrecompile,
    2_280,
    |invoke_context| {
        let ix_ctx = invoke_context
            .transaction_context
            .get_current_instruction_context()?;
        let data = ix_ctx.get_instruction_data().to_vec();
        use solana_account::ReadableAccount;
        let sysvar_key = dreggference_sdk::instructions_sysvar_address();
        let sysvar_bytes = invoke_context
            .transaction_context
            .find_index_of_account(&sysvar_key)
            .and_then(|idx| {
                invoke_context
                    .transaction_context
                    .accounts()
                    .try_borrow(idx)
                    .ok()
                    .map(|acc| acc.data().to_vec())
            });
        verify_full_ed25519_precompile(&data, sysvar_bytes.as_deref())
            .map_err(|_| solana_program_runtime::__private::InstructionError::Custom(1))
    }
);

#[cfg(feature = "litesvm-harness")]
/// Install a spec-compliant `Ed25519SigVerify` precompile into `svm` supporting both inline
/// (`0xFFFF`) and cross-instruction (`Instructions` sysvar) pubkey/signature/message offsets.
pub fn install_full_ed25519_precompile(svm: &mut litesvm::LiteSVM) {
    use solana_program_runtime::solana_sbpf::program::BuiltinFunctionDefinition;
    svm.add_builtin(
        dreggference_sdk::ed25519_program_address(),
        FullEd25519SigVerifyPrecompile::register,
    );
}


#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::tab_escrow::{ix as tab_ix, ClaimPqTabArgs};
    use std::os::unix::fs::PermissionsExt;

    fn terms() -> PqTabTerms {
        PqTabTerms {
            nonce: [1; 32],
            allowance_id: [2; 32],
            max_ticks: 9_000,
            unit_price: 10,
            expiry_slot: 1_000,
            claim_grace_slots: 300,
            payer_pq_root: [6; 32],
            worker_ed448_id: [7; 32],
            model_id: 11,
            payment_decimals: 9,
        }
    }

    fn payees() -> TabPayees {
        TabPayees {
            worker: Address::new_from_array([5; 32]),
            treasury: Address::new_from_array([0xE1; 32]),
            royalty: Address::new_from_array([0xE2; 32]),
        }
    }

    #[test]
    fn pq_tab_payer_rejects_zero_price_and_deposit_overflow() {
        let program = Address::new_from_array([3; 32]);
        let payer = Address::new_from_array([4; 32]);
        let worker = Address::new_from_array([5; 32]);
        for bad in [
            PqTabTerms { unit_price: 0, ..terms() },
            PqTabTerms { unit_price: u64::MAX, ..terms() },
        ] {
            assert!(matches!(
                PqTabPayer::new(program, &payer, worker, bad, None, [8; 32]),
                Err(PqTabSessionError::InvalidTerms(_))
            ));
        }
        let base = terms();
        assert!(matches!(
            PqTabPayer::for_pool(
                program,
                [0xA1; 32],
                [0xA2; 32],
                0,
                &payer,
                worker,
                base.worker_ed448_id,
                PoolTabTerms {
                    pay_root: [0; 32],
                    payer_pq_root: base.payer_pq_root,
                    max_ticks: base.max_ticks,
                    expiry_slot: base.expiry_slot,
                    claim_grace_slots: base.claim_grace_slots,
                    model_id: base.model_id,
                },
                [8; 32],
            ),
            Err(PqTabSessionError::InvalidTerms(_))
        ));
    }

    #[test]
    fn release_window_counts_only_new_ticks_and_survives_reopen() {
        use std::time::Duration;
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("bounded.session");
        let addr = Address::new_from_array;
        let period = Duration::from_secs(60);
        let mut p = PqTabPayer::new(addr([3; 32]), &addr([4; 32]), addr([5; 32]), terms(), None, [8; 32])
            .unwrap().persist_to(&path).unwrap().with_release_window(2, period).unwrap();
        assert!(matches!(p.check_release(21), Err(PqTabSessionError::WindowTooSmall { .. })));
        assert_eq!(p.prepay(11).unwrap()[0].tick, 2);
        assert!(p.pay(11).unwrap().is_empty());
        assert!(p.pay(9).unwrap().is_empty());
        let image = std::fs::read(&path).unwrap();
        assert!(matches!(p.pay(1), Err(PqTabSessionError::RefillPending(_))));
        assert_eq!((p.released_ticks(), p.accepted_fee()), (2, 20));
        assert_eq!(std::fs::read(&path).unwrap(), image);
        drop(p);
        let mut resumed = PqTabPayer::resume(&path).unwrap().with_release_window(2, period).unwrap();
        assert!(matches!(resumed.check_release(1), Err(PqTabSessionError::RefillPending(_))));
        assert_eq!(resumed.released_frames_after(0).unwrap().last().unwrap().tick, 2);
    }

    #[test]
    fn release_window_refills_at_exact_ages_and_coalesces_late() {
        use std::time::{Duration, Instant};
        let start = Instant::now();
        let ms = Duration::from_millis;
        let mut window = ReleaseWindow { limit: 66, period: ms(100), used: 0, events: Default::default() };
        for i in 0..66 {
            window.check(start + ms(i), 1).unwrap();
            window.record(start + ms(i), 1);
        }
        assert_eq!(window.events.len(), 64);
        assert!(matches!(window.check(start + ms(99), 2), Err(PqTabSessionError::RefillPending(d)) if d == ms(2)));
        window.check(start + ms(100), 1).unwrap();
        window.record(start + ms(100), 1);
        assert!(window.check(start + ms(164), 63).is_err());
        window.check(start + ms(165), 65).unwrap();
        window.check(start + ms(200), 66).unwrap();
    }

    #[test]
    fn prepay_crash_image_does_not_bill_an_unanswered_fee_twice() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("tab.session");
        let crash_path = dir.path().join("tab-crashed.session");
        let program = Address::new_from_array([3; 32]);
        let payer = Address::new_from_array([4; 32]);
        let worker = Address::new_from_array([5; 32]);
        let mut session = PqTabPayer::new(program, &payer, worker, terms(), None, [8; 32])
            .unwrap()
            .persist_to(&path)
            .unwrap();
        assert_eq!(session.prepay(30).unwrap().last().unwrap().tick, 3);
        // Copy the write-ahead image before Drop can reconcile any lease, emulating a hard crash.
        std::fs::copy(&path, &crash_path).unwrap();
        let raw: serde_json::Value =
            serde_json::from_slice(&std::fs::read(&crash_path).unwrap()).unwrap();
        assert_eq!(raw["accepted_fee"], 0);
        assert_eq!(raw["next_seq"], 1);
        drop(session);

        let mut resumed = PqTabPayer::resume(&crash_path).unwrap();
        assert_eq!(
            (resumed.released_ticks(), resumed.accepted_fee(), resumed.next_seq()),
            (3, 0, 1)
        );
        assert!(resumed.prepay(30).unwrap().is_empty());
        assert_eq!((resumed.accepted_fee(), resumed.next_seq()), (0, 1));
        assert!(resumed.pay(30).unwrap().is_empty());
        assert_eq!((resumed.accepted_fee(), resumed.next_seq()), (30, 2));
    }

    #[test]
    fn file_backed_payer_has_one_exclusive_session_owner() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("tab.session");
        let program = Address::new_from_array([3; 32]);
        let payer = Address::new_from_array([4; 32]);
        let worker = Address::new_from_array([5; 32]);
        let first = PqTabPayer::new(program, &payer, worker, terms(), None, [8; 32])
            .unwrap()
            .persist_to(&path)
            .unwrap();
        let before = std::fs::read(&path).unwrap();

        let error = PqTabPayer::resume(&path).err().expect("second resume must fail");
        assert!(matches!(
            error,
            PqTabSessionError::SessionFile { ref reason, .. } if reason.contains("lock")
        ));
        let second = PqTabPayer::new(program, &payer, worker, terms(), None, [8; 32]).unwrap();
        assert!(matches!(
            second.persist_to(&path),
            Err(PqTabSessionError::SessionFile { .. })
        ));
        assert_eq!(std::fs::read(&path).unwrap(), before);
        drop(first);
        assert!(PqTabPayer::resume(&path).is_ok());
    }

    #[test]
    fn pool_open_worker_terms_refuse_short_and_tiny_escrows() {
        let pool_terms = |expiry_slot| PoolTabTerms {
            pay_root: [1; 32],
            payer_pq_root: [2; 32],
            max_ticks: 1,
            expiry_slot,
            claim_grace_slots: 150,
            model_id: 1,
        };
        let deposit = POOL_OPEN_WORKER_COST_LAMPORTS * MIN_POOL_TAB_DEPOSIT_COST_MULTIPLE;
        let slot = 1_000_000;
        assert!(pool_open_worker_terms(deposit, &pool_terms(slot + MIN_POOL_TAB_TERM_SLOTS), slot).is_ok());
        // The rent-farming open: one tick, expiring two slots from now.
        assert!(pool_open_worker_terms(deposit, &pool_terms(slot + 2), slot).is_err());
        assert!(pool_open_worker_terms(deposit, &pool_terms(slot - 1), slot).is_err());
        assert!(
            pool_open_worker_terms(deposit - 1, &pool_terms(slot + MIN_POOL_TAB_TERM_SLOTS), slot).is_err()
        );
        // A term measured from a slot the opener claims is not the term the chain enforces.
        assert!(pool_open_worker_terms(deposit, &pool_terms(slot + MIN_POOL_TAB_TERM_SLOTS), slot + 1).is_err());
    }

    #[test]
    fn pq_tab_payer_worker_settle_from_on_chain_terms_and_resume_after_checkpoint() {
        let program = Address::new_from_array([3; 32]);
        let payer = Address::new_from_array([4; 32]);
        let worker = Address::new_from_array([5; 32]);
        let terms = terms();
        let mut payer_s = PqTabPayer::new(program, &payer, worker, terms, None, [8; 32]).unwrap();
        let (tab, bump) = pq_tab_pda(&program, &payer, &terms.nonce);
        assert_eq!(payer_s.tab(), tab);
        let open_ix = payer_s.open_ix().expect("payer-funded session");
        assert_eq!(open_ix.data[0], tab_ix::OPEN_PQ_TAB);
        assert_eq!(
            OpenPqTabArgs::decode(&open_ix.data[1..]).map(|a| (a.model_id, a.payment_decimals)),
            Some((11, 9))
        );

        // What OPEN_PQ_TAB writes on chain.
        let mut escrow = TabEscrow::opened(
            sha256,
            tab.as_array(),
            *payer.as_array(),
            *worker.as_array(),
            payer_s.open_args(),
            NATIVE_SOL_MINT,
            bump,
            0,
        );
        let mut data = vec![0u8; TabEscrow::LEN];
        escrow.pack(&mut data).unwrap();
        assert_eq!(data.len(), 416);

        // An escrow naming another worker is refused, and so is a truncated account.
        assert!(PqTabWorker::from_escrow(program, tab, Address::new_from_array([9; 32]), &data).is_err());
        assert!(PqTabWorker::from_escrow(program, tab, worker, &data[..383]).is_err());

        let mut worker_s = PqTabWorker::from_escrow(program, tab, worker, &data).unwrap();
        assert_eq!(worker_s.escrow().model_id, 11);
        // 5,000 ticks of 10 atoms, paid as fees of 25,000 atoms: each payment is one frame.
        for paid in 1..=2u64 {
            let frames = payer_s.pay(25_000).unwrap();
            assert_eq!(frames.len(), 1);
            assert_eq!(worker_s.verify_tick(&frames[0]).unwrap(), 2_500);
            assert_eq!(payer_s.accepted_fee(), paid * 25_000);
        }
        assert_eq!((payer_s.released_ticks(), payer_s.next_seq()), (5_000, 3));
        let claims = worker_s.claim_ixs(&payees(), None);
        assert_eq!(claims.len(), 2);
        let host = |i: &[u8; 104]| keccak256_single_block(i).unwrap();
        for ix in &claims {
            let args = ClaimPqTabArgs::decode(&ix.data[1..]).unwrap();
            escrow.claim(&args, host).unwrap();
        }
        assert_eq!(escrow.settled_tick, 5_000);

        // A worker restarted from the checkpointed account keeps verifying the same stream.
        escrow.pack(&mut data).unwrap();
        let mut resumed = PqTabWorker::from_escrow(program, tab, worker, &data).unwrap();
        assert_eq!(resumed.verifier().base_tick(), 5_000);
        assert_eq!(resumed.verifier().pay_root(), escrow.pay_root);
        assert_eq!(resumed.verifier().max_ticks(), escrow.max_ticks);
        assert_eq!(resumed.voucher(), worker_s.voucher());
        assert_eq!(resumed.verifier().accrued_payout(), Ok(0));
        assert!(resumed.claim_ixs(&payees(), None).is_empty());
        let t = payer_s.pay(10).unwrap();
        assert_eq!(resumed.verify_tick(&t[0]).unwrap(), 1);
        assert!(resumed.verify_tick(&t[0]).is_err());
        assert_eq!(resumed.verifier().accrued_payout(), Ok(10));
        assert_eq!(resumed.highest_tick(), 5_001);
        let tail = resumed.claim_ixs(&payees(), None);
        assert_eq!(tail.len(), 1);
        let args = ClaimPqTabArgs::decode(&tail[0].data[1..]).unwrap();
        assert_eq!(escrow.claim(&args, host), Ok(10));
    }

    #[test]
    fn sequenced_payment_restart_redelivers_tick_six_without_rebilling() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("payer");
        let program = Address::new_from_array([3; 32]);
        let owner = Address::new_from_array([4; 32]);
        let worker = Address::new_from_array([5; 32]);
        let mut payer = PqTabPayer::new(program, &owner, worker, terms(), None, [8; 32])
            .unwrap()
            .persist_to(&path)
            .unwrap();
        let (tab, bump) = pq_tab_pda(&program, &owner, &terms().nonce);
        let mut escrow = TabEscrow::opened(
            sha256, tab.as_array(), *owner.as_array(), *worker.as_array(),
            payer.open_args(), NATIVE_SOL_MINT, bump, 0,
        );
        let mut data = vec![0; TabEscrow::LEN];
        escrow.pack(&mut data).unwrap();
        let seq = payer.next_seq();
        let original = payer.pay_at(seq, 51).unwrap();
        assert_eq!(original.len(), 1);
        assert_eq!(original[0].tick, 6);
        drop(payer); // Durable debit, no frame delivered yet.

        let mut payer = PqTabPayer::resume(&path).unwrap();
        for retry in [seq, seq + 2] {
            assert!(matches!(
                payer.pay_at(retry, 51),
                Err(PqTabSessionError::Stream(TabVoucherError::StaleOrReplayTick))
            ));
        }
        let mut receiver = PqTabWorker::from_escrow(program, tab, worker, &data).unwrap();
        let frames = payer.released_frames_after(receiver.highest_tick()).unwrap();
        assert_eq!(frames.len(), 1);
        assert_eq!(frames[0].to_wire_bytes(), original[0].to_wire_bytes());
        assert_eq!(receiver.verify_tick(&frames[0]).unwrap(), 6);
        assert!(receiver.verify_tick(&frames[0]).is_err());
        assert!(payer.released_frames_after(receiver.highest_tick()).unwrap().is_empty());
        assert_eq!((payer.accepted_fee(), payer.next_seq(), payer.released_ticks()), (51, seq + 1, 6));

        let claims = receiver.claim_ixs(&payees(), None);
        assert_eq!(claims.len(), 1);
        let claim = ClaimPqTabArgs::decode(&claims[0].data[1..]).unwrap();
        let host = |i: &[u8; 104]| keccak256_single_block(i).unwrap();
        assert_eq!(escrow.claim(&claim, host), Ok(60));
        assert!(escrow.claim(&claim, host).is_err());
        escrow.pack(&mut data).unwrap();
        let restarted = PqTabWorker::from_escrow(program, tab, worker, &data).unwrap();
        assert!(restarted.claim_ixs(&payees(), None).is_empty());
        // The next genuine answer consumes the already covered nine atoms.
        assert!(payer.pay_at(seq + 1, 9).unwrap().is_empty());
        assert_eq!(payer.released_ticks(), 6);
    }

    #[test]
    fn pq_tab_payer_pays_the_ceiling_of_what_it_owes_and_never_past_the_deposit() {
        let program = Address::new_from_array([3; 32]);
        let payer = Address::new_from_array([4; 32]);
        let worker = Address::new_from_array([5; 32]);
        let terms = PqTabTerms { max_ticks: 10_000, ..terms() };
        let mut s = PqTabPayer::new(program, &payer, worker, terms, None, [8; 32]).unwrap();
        // 15 atoms at 10 per tick is two ticks; the next 5 atoms are already covered.
        assert_eq!(s.pay(15).unwrap().iter().map(|f| f.tick).collect::<Vec<_>>(), vec![2]);
        assert!(s.pay(5).unwrap().is_empty());
        assert_eq!((s.released_ticks(), s.accepted_fee(), s.next_seq()), (2, 20, 3));
        // A fee spanning more than one claim step is split into verifiable frames.
        let big = s.pay(u64::from(MAX_CLAIM_STEP_TICKS) * 10 + 30).unwrap();
        assert_eq!(
            big.iter().map(|f| f.tick).collect::<Vec<_>>(),
            vec![2 + MAX_CLAIM_STEP_TICKS, 5 + MAX_CLAIM_STEP_TICKS]
        );
        // The deposit is 100,000 atoms: owing one atom more is refused and releases nothing.
        let before = (s.released_ticks(), s.accepted_fee(), s.next_seq());
        assert_eq!(s.remaining_budget(), 100_000 - s.accepted_fee());
        assert!(matches!(
            s.pay(s.remaining_budget() + 1),
            Err(PqTabSessionError::Exhausted { deposit: 100_000, .. })
        ));
        assert_eq!((s.released_ticks(), s.accepted_fee(), s.next_seq()), before);
        assert_eq!(s.pay(s.remaining_budget()).unwrap().last().unwrap().tick, 10_000);
    }

    #[test]
    fn pq_tab_release_lease_writes_once_covers_every_tick_and_trims_on_sync() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("tab.session");
        let program = Address::new_from_array([3; 32]);
        let payer = Address::new_from_array([4; 32]);
        let worker = Address::new_from_array([5; 32]);
        let on_disk = |path: &Path| -> (u64, u64, u64) {
            let v: serde_json::Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
            (
                v["released_ticks"].as_u64().unwrap(),
                v["accepted_fee"].as_u64().unwrap(),
                v["next_seq"].as_u64().unwrap(),
            )
        };
        let mut s = PqTabPayer::new(program, &payer, worker, terms(), None, [8; 32])
            .unwrap()
            .persist_to(&path)
            .unwrap()
            .with_release_lease(8);
        let unit = s.open_args().unit_price;

        // The first release writes the exact position plus a lease; the next eight ride on it.
        assert_eq!(s.pay(unit).unwrap().last().unwrap().tick, 1);
        let leased = on_disk(&path);
        assert_eq!(leased, (1, unit, 2));
        let raw: serde_json::Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
        assert_eq!(raw["lease"].as_u64(), Some(8));
        for tick in 2..=9u32 {
            assert_eq!(s.pay(unit).unwrap().last().unwrap().tick, tick);
            assert_eq!(on_disk(&path), leased, "tick {tick} is inside the lease");
            assert!(u64::from(s.released_ticks()) <= on_disk(&path).0 + 8);
        }
        // The tenth is outside it: the file moves first.
        assert_eq!(s.pay(unit).unwrap().last().unwrap().tick, 10);
        assert_eq!(on_disk(&path), (10, 10 * unit, 11));

        // A hard crash resumes at tick 10, not at tick 18: unused lease ticks are not gifted.
        // Resume a copied crash image while the live session still owns the original lock.
        let crash_path = dir.path().join("tab-crashed.session");
        std::fs::copy(&path, &crash_path).unwrap();
        let crashed = PqTabPayer::resume(&crash_path).unwrap();
        assert_eq!(crashed.released_ticks(), 10);
        drop(crashed);

        // If the worker did receive leased ticks before that crash, its registration advances the
        // exact position through the lease; a claim beyond the lease remains invalid.
        let reconciled_path = dir.path().join("tab-reconciled.session");
        std::fs::copy(&path, &reconciled_path).unwrap();
        let mut reconciled = PqTabPayer::resume(&reconciled_path).unwrap();
        assert!(reconciled.released_frames_after(18).unwrap().is_empty());
        assert_eq!(reconciled.released_ticks(), 18);
        assert!(reconciled.released_frames_after(19).is_err());
        drop(reconciled);

        // A clean stop hands the unused lease back.
        s.sync_session().unwrap();
        assert_eq!(on_disk(&path), (10, 10 * unit, 11));
        s.pay(unit).unwrap();
        drop(s);
        assert_eq!(on_disk(&path), (11, 11 * unit, 12));
        assert_eq!(PqTabPayer::resume(&path).unwrap().released_ticks(), 11);
    }

    /// Fable #9 (client): `QAUTH` seqs on one escrow's channel never repeat across reconnects or
    /// restarts, and a session-file write covers a whole block of them.
    #[test]
    fn pq_tab_qauth_seq_is_monotonic_across_resume() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("tab.session");
        let worker = Address::new_from_array([5; 32]);
        let mut s = PqTabPayer::new(Address::new_from_array([3; 32]), &Address::new_from_array([4; 32]), worker, terms(), None, [8; 32])
            .unwrap()
            .persist_to(&path)
            .unwrap();
        assert_eq!(s.reserve_qauth_seqs(1).unwrap(), 1);
        assert_eq!(s.reserve_qauth_seqs(3).unwrap(), 2);
        assert_eq!(s.qauth_next_seq(), 5);
        let on_disk: serde_json::Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
        assert_eq!(on_disk["qauth_seq_reserved"], 2 + QAUTH_SEQ_RESERVE_BLOCK);
        drop(s);

        // A restart (or a crash after any number of in-block seqs) resumes above the whole block.
        let mut resumed = PqTabPayer::resume(&path).unwrap();
        let next = resumed.reserve_qauth_seqs(1).unwrap();
        assert_eq!(next, 2 + QAUTH_SEQ_RESERVE_BLOCK);
        assert!(next > 4, "no seq signed before the restart is reused");
        drop(resumed);
        assert!(PqTabPayer::resume(&path).unwrap().reserve_qauth_seqs(1).unwrap() > next);
    }

    #[test]
    fn pq_tab_session_file_is_private_durable_before_release_and_resumes() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("tab.session");
        let program = Address::new_from_array([3; 32]);
        let payer = Address::new_from_array([4; 32]);
        let worker = Address::new_from_array([5; 32]);
        let token = Some((
            TabToken {
                mint: Address::new_from_array([0xD0; 32]),
                token_program: Address::new_from_array([0xD1; 32]),
            },
            Address::new_from_array([0xD2; 32]),
        ));
        let mut s = PqTabPayer::new(program, &payer, worker, terms(), token, [8; 32])
            .unwrap()
            .persist_to(&path)
            .unwrap();
        assert_eq!(std::fs::metadata(&path).unwrap().permissions().mode() & 0o777, 0o600);
        let mut verifier = TabTickVerifier::new(
            *s.tab().as_array(),
            s.open_args().allowance_id,
            pq_tab_chain_id(&s.tab(), &[2; 32], &[6; 32], &worker, &[7; 32]),
            s.open_args().pay_root,
            9_000,
            10,
            MAX_CLAIM_STEP_TICKS,
        )
        .unwrap();

        let first = s.pay(30).unwrap();
        assert_eq!(verifier.verify_tick(&first[0]).unwrap(), 3);
        // The file already records the release the frame above carries.
        let on_disk: serde_json::Value =
            serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
        assert_eq!(on_disk["released_ticks"], 3);
        assert_eq!(on_disk["accepted_fee"], 30);
        assert_eq!(on_disk["next_seq"], 2);
        assert_eq!(std::fs::metadata(&path).unwrap().permissions().mode() & 0o777, 0o600);
        // No temp file is left behind; the stable sidecar lock is intentionally retained.
        assert!(std::fs::read_dir(dir.path()).unwrap().all(|entry| {
            !entry.unwrap().file_name().to_string_lossy().ends_with(".tmp")
        }));
        drop(s);

        let mut resumed = PqTabPayer::resume(&path).unwrap();
        assert_eq!(resumed.tab().as_array(), &verifier.tab_id());
        assert_eq!(resumed.token(), token);
        assert_eq!(
            (resumed.released_ticks(), resumed.accepted_fee(), resumed.next_seq()),
            (3, 30, 2)
        );
        let next = resumed.pay(10).unwrap();
        assert_eq!(next[0].tick, 4);
        assert_eq!(verifier.verify_tick(&next[0]).unwrap(), 1);

        // A verifier that restarted from the root is brought back to tick 4 by re-presenting
        // released ticks only; the voucher for them settles through the escrow state machine.
        let mut restarted = TabTickVerifier::new(
            verifier.tab_id(),
            verifier.allowance_id(),
            resumed.chain_id(),
            resumed.open_args().pay_root,
            9_000,
            10,
            MAX_CLAIM_STEP_TICKS,
        )
        .unwrap();
        assert!(resumed.released_frames_after(4).unwrap().is_empty());
        assert!(resumed.released_frames_after(5).is_err());
        let catch_up = resumed.released_frames_after(0).unwrap();
        assert_eq!(catch_up.len(), 1);
        assert_eq!(restarted.verify_tick(&catch_up[0]).unwrap(), 4);
        let voucher = resumed.released_voucher().unwrap().unwrap();
        assert_eq!(voucher, restarted.current_voucher());
        assert_eq!(voucher, verifier.current_voucher());
        assert_eq!(resumed.claim_voucher_at_open(&voucher).unwrap(), 40);
        let forged = TabTickVoucher { tick: 5, ..voucher };
        assert!(matches!(
            resumed.claim_voucher_at_open(&forged),
            Err(PqTabSessionError::Settlement(TabEscrowError::InvalidPreimage))
        ));
        // Past one claim step, both the catch-up and the settlement split into checkpoints.
        let far = resumed.pay(u64::from(MAX_CLAIM_STEP_TICKS) * 10 + 20).unwrap();
        assert_eq!(far.last().unwrap().tick, MAX_CLAIM_STEP_TICKS + 6);
        let catch_up = resumed.released_frames_after(4).unwrap();
        assert_eq!(catch_up.len(), 2);
        for frame in &catch_up {
            restarted.verify_tick(frame).unwrap();
        }
        let voucher = resumed.released_voucher().unwrap().unwrap();
        assert_eq!(voucher, restarted.current_voucher());
        assert_eq!(
            resumed.claim_voucher_at_open(&voucher).unwrap(),
            u64::from(MAX_CLAIM_STEP_TICKS + 6) * 10
        );

        // A session whose seed does not reproduce the recorded escrow is refused.
        let mut tampered: serde_json::Value =
            serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
        tampered["pay_seed_hex"] = serde_json::Value::String(hex_encode(&[9u8; 32]));
        let bad = dir.path().join("bad.session");
        std::fs::write(&bad, serde_json::to_vec(&tampered).unwrap()).unwrap();
        assert!(matches!(
            PqTabPayer::resume(&bad),
            Err(PqTabSessionError::SessionFile { .. })
        ));
    }
}
