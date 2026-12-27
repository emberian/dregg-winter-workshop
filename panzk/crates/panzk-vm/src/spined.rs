//! `panzk-spined`: a [`LayerlessSpineHost`] and its [`BushelHost`] as one network process.
//!
//! **Wire.** One TCP connection carries frames `u32 LE length || body`. A request body is an
//! opcode byte and its arguments; a response body is a status byte (`0` ok, `1` error) and the
//! result or a UTF-8 reason. All integers are little-endian.
//!
//! | opcode | request                                   | result                       |
//! |--------|-------------------------------------------|------------------------------|
//! | `1`    | `QUERY_STATE`                             | [`SpineStateView`]           |
//! | `2`    | `MMR_PEAKS`                               | leaf count, peaks            |
//! | `3`    | `SUBMIT_TURN`: one [`SignedCall`]         | [`TurnOutcome`]              |
//! | `4`    | `SETTLE_PAYWORD_VOUCHER`: target, `DVCH0001` | [`TurnOutcome`]           |
//! | `5`    | `QUERY_TAB`: target                       | [`TabView`], if the tab is open |
//! | `6`    | `ACCEPT_CO_RECEIPT`: [`AssembledCoReceipt`] | [`TurnOutcome`]              |
//! | `7`    | `ACCEPT_BATCH_CO_RECEIPT`: [`BatchCoReceipt`] | [`TurnOutcome`]            |
//! | `8`    | `APPLY_CHECKPOINT_BLOCK`: block, optional batch | [`AppliedCheckpoint`]      |
//! | `9`    | `VAULT_OP`: one [`SignedVaultOp`]         | [`VaultOutcome`]             |
//! | `10`   | `QUERY_VAULT`: vault id                   | [`UserVault`], if open       |
//! | `11`   | `QUERY_PAY_CHANNEL`: vault id, channel id | [`PayChannel`], if open      |
//! | `12`   | `QUERY_VAULT_BALANCE`: account id         | balance                      |
//! | `13`   | `QUERY_VAULT_NONCE`: principal            | next sequence number         |
//! | `14`   | `BOND_OPERATOR`: one [`SignedBondOp`] that bonds, unbonds or withdraws | [`BondOutcome`] |
//! | `15`   | `SUBMIT_SCAN_SLASH`: one [`SignedBondOp`] carrying a scan-slash claim | [`BondOutcome`] |
//! | `16`   | `QUERY_OPERATOR_BOND`: account id         | [`OperatorBond`], if bonded  |
//! | `17`   | `SUBMIT_SHEETPAN_CHECKPOINT`: `SSC1` proof of the last block's nullifier insertion | empty |
//! | `18`   | `EXPORT_SHEETPAN_TIP`                     | [`SheetpanTipExport`]        |
//! | `19`   | `SUBMIT_TRANSITION`: next block count, state, public advice, cycle receipt | empty |
//! | `20`   | `EXPORT_TRANSITION`                       | optional [`TransitionTip`] |
//! | `21`   | `SUBMIT_FOLDED` (delegated deployment only) | [`TurnOutcome`] |
//! | `22`   | `OPEN_AGENT`: owner, target, tag, boundary | empty |
//! | `23`   | `SUSPEND_AGENT`: tag, pending read-only CallTree form | hole digest |
//! | `24`   | `PARK_AGENT`: target, hole, signed CallTree evidence | output digest |
//! | `25`   | `RESUME_AGENT`: target, hole, owner tag | [`TurnOutcome`] |
//! | `26`   | `QUERY_AGENT`: target, hole | optional [`AgentView`] |
//!
//! With `cap-fold`, `delegation::Deployment` opens a fixed-policy private
//! node. It admits mutations 3 and 21. Every principal of either node tags
//! under MLDSA44_AUTH_CONTEXT, over messages bound to the genesis chain id.
//!
//! A registered transition has an independent application tip. The daemon
//! replays the next block from its public advice and its local tip, and
//! accepts the cycle receipt only if it proves the replayed state and digest.
//! Compact journal records and two alternating proof files preserve the
//! latest receipt across restarts. This stream grants no vault or checkpoint
//! authority.
//!
//! `SUBMIT_TURN` takes every [`HostOp`] under a clear delegation chain or a capability slot,
//! including discharges carrying canonical zkTLS transcripts. Opcodes 6–8 carry the bounded
//! canonical settlement encodings from `settlement_wire`.
//!
//! **Sheetpan tip.** The host moves a [`SheetpanCursor`] with every checkpoint block
//! ([`crate::spine_sheetpan`]). Anyone may submit the `dsig-sheetpan` proof of the last block's
//! step; the daemon verifies it outside the host lock against the cursors before and after the
//! block and keeps it until the next block. [`verify_sheetpan_tip`] is the light client's check
//! of an exported tip. Proofs are not journaled: after a restart the tip has none until one is
//! submitted again.
//!
//! **State file.** `DRGSPNJ2`, then frames `u32 LE length || body || tag`, the first the genesis
//! and each later one a state-changing request in the order it was taken. The 50-byte tag of a
//! frame is a digest of the previous frame's tag and the body, so the last tag
//! ([`Spined::journal_head`]) commits to the whole history and a damaged frame anywhere before
//! the last fails to open. A mutation is verified on a staged host outside the state lock, then
//! appended and synced before the staged host replaces the live one, so an acknowledged turn
//! survives a crash. The live state is what the file replays to: a vault or bond operation that is
//! refused has used its signer's sequence number, and is journaled and kept like an accepted one;
//! a request refused at the cost of nothing leaves no frame, and a file with one does not open. A torn last frame (short, or with a tag that does not match) is never
//! acknowledged and is cut off on open. An append that fails is truncated back out of the file
//! and stops the daemon: nothing is appended after a partial frame. A request that panics while
//! staged is never journaled; a state file that holds a panicking request anyway fails to open.
//! `DRGSPNJ1` files (untagged frames) still open and keep their format.
//!
//! **Snapshots.** Every [`DEFAULT_SNAPSHOT_EVERY`] mutations (configurable, or on an explicit
//! [`Spined::checkpoint`]), the daemon atomically writes `DRGSPNS1` to `<journal>.snap`: the host
//! state, its absolute frame index and the journal chain head at that frame, with a checksum.
//! Opening hash-checks the journal, validates a snapshot against the corresponding head, and
//! replays only later frames. A missing or invalid snapshot falls back to complete replay.
//!
//! Up to [`MAX_CONCURRENT_CLIENTS`] connections are served independently. Heavy proof
//! verification runs outside the host/journal mutex; the lock serializes only snapshots of the
//! host, sequence checks, and durable commits, never socket reads or writes.
//! An idle connection is closed after [`CONNECTION_IDLE`].

use std::collections::BTreeMap;
use std::fmt;
use std::fs::{File, OpenOptions};
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::net::{TcpListener, TcpStream, ToSocketAddrs};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering as AtomicOrdering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, mpsc};
use std::thread::JoinHandle;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use dark_pouw::chain::BondedWorkerSet;
use dregg_tab::TAB_VOUCHER_WIRE_BYTES;
use dregg_tab::vault::{PayChannel, UserVault};
use dreggference_wire::mldsa44::MLDSA44_PK_LEN;
use dsig_binfield::{BinTarget, BinZkProfile};
use dsig_field::keccak::digest50_framed;
use dsig_slab::slab_circuit::SlabBatchProof;

use crate::bushel_host::{
    Amplification, AmplifyRule, AnchorView, AuthGrant, BushelHost, BushelId, CallAuthenticator, CallAuthority,
    CallEvidence, DelegationLink, Digest50, DischargeToken, FloorChecker, GrantScope, HostOp, InstanceId, LogEntry,
    META_FLAG_DEFAULT_DOMAIN, META_FLAG_RATCHET, MetaOp, MetaState, MethodEntry, OrderingDomain, PAYWORD_PAYOUT_LEDGER, PaywordPayout, PrincipalId, SignedCall,
    SignedDischarge, SignedVaultOp, Submitted, TabOp, TabParams, TabPaywordParams, ThirdPartyCaveat, VaultOutcome,
    table_digest,
};
use crate::bushel_host::{BondOp, BondOutcome, OperatorBond, SignedBondOp};
use crate::co_receipt::{AssembledCoReceipt, BatchCoReceipt};
use crate::floor_checker::{ZkLeanFloor, ZkLeanFloorChecker};
use crate::layerless_spine::{
    AppliedCheckpoint, BlockProofCertificate, CheckpointBlock, DEFAULT_MORTAL_BUCKET_STRIDE,
    DEFAULT_MORTAL_WINDOW_ERAS, LayerlessSpineHost, SpineParams, VerifiedDpwtCheckpoint,
};
use crate::sorted_gap_nft::nft_state_digest;
use crate::spine_sheetpan::{
    SHEETPAN_CURSOR_BYTES, SheetpanCursor, SpineSheetpanCheckpoint, verify_spine_sheetpan_checkpoint,
};

#[cfg(feature = "cap-fold")]
pub mod delegation;
#[cfg(feature = "cap-fold")]
type NodeProof = crate::uniform_blind_vc::UniformBlindVcPresentation;
#[cfg(not(feature = "cap-fold"))]
type NodeProof = core::convert::Infallible;
mod agent;
pub use agent::AgentView;
mod journal;
mod snapshot;
mod transition;
pub use transition::{TransitionRegistration, TransitionTip};

/// First eight bytes of a state file this daemon creates.
pub const JOURNAL_MAGIC: &[u8; 8] = b"DRGSPNJ2";
/// First eight bytes of an untagged state file of the first format.
pub const JOURNAL_MAGIC_V1: &[u8; 8] = b"DRGSPNJ1";
/// Byte length of the tag closing every `DRGSPNJ2` frame.
pub const JOURNAL_TAG_BYTES: usize = 50;
/// First eight bytes of a companion snapshot file.
pub const SNAPSHOT_MAGIC: &[u8; 8] = b"DRGSPNS1";
/// Default number of journaled mutations between automatic snapshots. Zero disables automation.
pub const DEFAULT_SNAPSHOT_EVERY: u64 = 256;
/// The `BinTarget` every sheetpan checkpoint the daemon keeps is verified at.
pub const SHEETPAN_TIP_TARGET: BinTarget = BinTarget::Qrom128;
/// Largest frame body either side sends or accepts.
pub const MAX_FRAME_BYTES: usize = 16 << 20;
/// How long a connection may sit between frames before the daemon closes it.
pub const CONNECTION_IDLE: Duration = Duration::from_secs(30);
/// Maximum number of simultaneously accepted client connections.
pub const MAX_CONCURRENT_CLIENTS: usize = 64;
/// FIPS 204 context for every principal signature the daemon verifies, and the keyring that
/// verifies them.
pub use dregg_authmesh::{MLDSA44_AUTH_CONTEXT, Mldsa44Keyring};

pub const OP_QUERY_STATE: u8 = 1;
pub const OP_MMR_PEAKS: u8 = 2;
pub const OP_SUBMIT_TURN: u8 = 3;
pub const OP_SETTLE_PAYWORD_VOUCHER: u8 = 4;
pub const OP_QUERY_TAB: u8 = 5;
pub const OP_ACCEPT_CO_RECEIPT: u8 = 6;
pub const OP_ACCEPT_BATCH_CO_RECEIPT: u8 = 7;
pub const OP_APPLY_CHECKPOINT_BLOCK: u8 = 8;
pub const OP_VAULT_OP: u8 = 9;
pub const OP_QUERY_VAULT: u8 = 10;
pub const OP_QUERY_PAY_CHANNEL: u8 = 11;
pub const OP_QUERY_VAULT_BALANCE: u8 = 12;
pub const OP_QUERY_VAULT_NONCE: u8 = 13;
pub const OP_BOND_OPERATOR: u8 = 14;
pub const OP_SUBMIT_SCAN_SLASH: u8 = 15;
pub const OP_QUERY_OPERATOR_BOND: u8 = 16;
pub const OP_SUBMIT_SHEETPAN_CHECKPOINT: u8 = 17;
pub const OP_EXPORT_SHEETPAN_TIP: u8 = 18;
pub const OP_SUBMIT_TRANSITION: u8 = 19;
pub const OP_EXPORT_TRANSITION: u8 = 20;
pub const OP_SUBMIT_FOLDED: u8 = 21;
pub const OP_OPEN_AGENT: u8 = 22;
pub const OP_SUSPEND_AGENT: u8 = 23;
pub const OP_PARK_AGENT: u8 = 24;
pub const OP_RESUME_AGENT: u8 = 25;
pub const OP_QUERY_AGENT: u8 = 26;

const STATUS_OK: u8 = 0;
const STATUS_ERR: u8 = 1;

#[derive(Debug)]
pub enum SpinedError {
    Io(io::Error),
    /// Bytes that are not a frame, request, response or state file of this wire.
    Malformed(&'static str),
    /// A value this wire has no byte form for.
    Unencodable(&'static str),
    Genesis(String),
    /// The daemon answered a request with an error.
    Remote(String),
}

impl fmt::Display for SpinedError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(e) => write!(f, "i/o: {e}"),
            Self::Malformed(what) => write!(f, "malformed: {what}"),
            Self::Unencodable(what) => write!(f, "no wire form: {what}"),
            Self::Genesis(what) => write!(f, "genesis: {what}"),
            Self::Remote(what) => write!(f, "daemon refused the request: {what}"),
        }
    }
}

impl std::error::Error for SpinedError {}

impl From<io::Error> for SpinedError {
    fn from(e: io::Error) -> Self {
        Self::Io(e)
    }
}

// ---------------------------------------------------------------------------------------------
// Byte codec
// ---------------------------------------------------------------------------------------------

pub(crate) fn put_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

pub(crate) fn put_u64(out: &mut Vec<u8>, v: u64) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn put_bytes(out: &mut Vec<u8>, b: &[u8]) {
    put_u32(out, b.len() as u32);
    out.extend_from_slice(b);
}

pub(crate) struct Dec<'a>(pub(crate) &'a [u8]);

impl<'a> Dec<'a> {
    pub(crate) fn take(&mut self, n: usize) -> Result<&'a [u8], SpinedError> {
        if self.0.len() < n {
            return Err(SpinedError::Malformed("truncated"));
        }
        let (head, tail) = self.0.split_at(n);
        self.0 = tail;
        Ok(head)
    }

    pub(crate) fn arr<const N: usize>(&mut self) -> Result<[u8; N], SpinedError> {
        Ok(self.take(N)?.try_into().expect("N bytes"))
    }

    pub(crate) fn u8(&mut self) -> Result<u8, SpinedError> {
        Ok(self.take(1)?[0])
    }

    pub(crate) fn flag(&mut self) -> Result<bool, SpinedError> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(SpinedError::Malformed("flag is not 0 or 1")),
        }
    }

    pub(crate) fn u32(&mut self) -> Result<u32, SpinedError> {
        Ok(u32::from_le_bytes(self.arr()?))
    }

    pub(crate) fn u64(&mut self) -> Result<u64, SpinedError> {
        Ok(u64::from_le_bytes(self.arr()?))
    }

    pub(crate) fn bytes(&mut self) -> Result<Vec<u8>, SpinedError> {
        let n = self.u32()? as usize;
        Ok(self.take(n)?.to_vec())
    }

    pub(crate) fn remaining(&self) -> usize {
        self.0.len()
    }

    /// A count of items of at least `min_item` bytes each; refuses one the input cannot hold.
    pub(crate) fn count(&mut self, min_item: usize) -> Result<usize, SpinedError> {
        let n = self.u32()? as usize;
        if n > 65_536 || n.saturating_mul(min_item) > self.0.len() {
            return Err(SpinedError::Malformed("count exceeds wire limit or input"));
        }
        Ok(n)
    }

    pub(crate) fn end(&self) -> Result<(), SpinedError> {
        if self.0.is_empty() { Ok(()) } else { Err(SpinedError::Malformed("trailing bytes")) }
    }
}

fn put_scope(out: &mut Vec<u8>, s: &GrantScope) {
    out.extend_from_slice(&s.bytes());
}

fn get_scope(d: &mut Dec<'_>) -> Result<GrantScope, SpinedError> {
    let bytes = d.take(dregg_authmesh::SCOPE_BYTES)?.try_into().expect("length taken");
    GrantScope::from_bytes(bytes).ok_or(SpinedError::Malformed("grant scope"))
}

pub(crate) fn put_domain(out: &mut Vec<u8>, dom: &OrderingDomain) {
    match dom {
        OrderingDomain::LocalPeer => out.push(0),
        OrderingDomain::Federation { root_id, stale_grace_eras } => {
            out.push(1);
            out.extend_from_slice(root_id);
            put_u64(out, *stale_grace_eras);
        }
        OrderingDomain::CheckpointSpine { domain_id } => {
            out.push(2);
            out.extend_from_slice(domain_id);
        }
    }
}

pub(crate) fn get_domain(d: &mut Dec<'_>) -> Result<OrderingDomain, SpinedError> {
    match d.u8()? {
        0 => Ok(OrderingDomain::LocalPeer),
        1 => Ok(OrderingDomain::Federation { root_id: d.arr()?, stale_grace_eras: d.u64()? }),
        2 => Ok(OrderingDomain::CheckpointSpine { domain_id: d.arr()? }),
        _ => Err(SpinedError::Malformed("ordering domain tag")),
    }
}

pub(crate) fn put_grant(out: &mut Vec<u8>, g: &AuthGrant) {
    put_u64(out, g.root);
    put_u64(out, g.holder);
    put_scope(out, &g.scope);
    put_u64(out, g.ops_mask);
    put_u64(out, g.offset);
    put_u64(out, g.cap);
    put_u64(out, g.expiry_era);
    put_u32(out, g.caveats.len() as u32);
    for c in &g.caveats {
        put_u64(out, c.verifier);
        put_u64(out, c.caveat_id);
    }
}

pub(crate) fn get_grant(d: &mut Dec<'_>) -> Result<AuthGrant, SpinedError> {
    let root = d.u64()?;
    let holder = d.u64()?;
    let scope = get_scope(d)?;
    let ops_mask = d.u64()?;
    let offset = d.u64()?;
    let cap = d.u64()?;
    let expiry_era = d.u64()?;
    let n = d.count(16)?;
    let mut caveats = Vec::with_capacity(n);
    for _ in 0..n {
        caveats.push(ThirdPartyCaveat { verifier: d.u64()?, caveat_id: d.u64()? });
    }
    Ok(AuthGrant { root, holder, scope, ops_mask, offset, cap, expiry_era, caveats })
}

fn put_links(out: &mut Vec<u8>, links: &[DelegationLink]) {
    put_u32(out, links.len() as u32);
    for l in links {
        put_grant(out, &l.grant);
        put_bytes(out, &l.tag);
    }
}

fn get_links(d: &mut Dec<'_>) -> Result<Vec<DelegationLink>, SpinedError> {
    let n = d.count(61)?;
    let mut links = Vec::with_capacity(n);
    for _ in 0..n {
        links.push(DelegationLink { grant: get_grant(d)?, tag: d.bytes()? });
    }
    Ok(links)
}

pub(crate) fn put_evidence(out: &mut Vec<u8>, ev: &CallEvidence) -> Result<(), SpinedError> {
    match &ev.amplifier {
        None => out.push(0),
        Some(a) => {
            out.push(1);
            put_u64(out, a.rule.root);
            put_u32(out, a.rule.sealer);
            put_u32(out, a.rule.unsealer);
            put_u32(out, a.rule.yields);
            put_bytes(out, &a.rule_tag);
            put_links(out, &a.companion);
        }
    }
    put_u32(out, ev.discharges.len() as u32);
    for s in &ev.discharges {
        let t = &s.token;
        put_u64(out, t.verifier);
        put_u64(out, t.caveat_id);
        put_u64(out, t.subject);
        put_scope(out, &t.target_scope);
        put_u64(out, t.discharge_nonce);
        match &t.call_bind {
            None => out.push(0),
            Some(bind) => {
                out.push(1);
                out.extend_from_slice(bind);
            }
        }
        put_u64(out, t.expiry_era);
        put_bytes(out, &s.tag);
        out.push(u8::from(s.transcript.is_some()));
        if let Some(transcript) = &s.transcript {
            put_bytes(out, &transcript.to_wire_bytes());
        }
    }
    Ok(())
}

pub(crate) fn get_evidence(d: &mut Dec<'_>) -> Result<CallEvidence, SpinedError> {
    let amplifier = if d.flag()? {
        let rule = AmplifyRule { root: d.u64()?, sealer: d.u32()?, unsealer: d.u32()?, yields: d.u32()? };
        Some(Amplification { rule, rule_tag: d.bytes()?, companion: get_links(d)? })
    } else {
        None
    };
    let n = d.count(46)?;
    let mut discharges = Vec::with_capacity(n);
    for _ in 0..n {
        let verifier = d.u64()?;
        let caveat_id = d.u64()?;
        let subject = d.u64()?;
        let target_scope = get_scope(d)?;
        let discharge_nonce = d.u64()?;
        let call_bind = if d.flag()? { Some(d.arr()?) } else { None };
        let expiry_era = d.u64()?;
        let token =
            DischargeToken { verifier, caveat_id, subject, target_scope, discharge_nonce, call_bind, expiry_era };
        let tag = d.bytes()?;
        let transcript = if d.flag()? {
            let encoded = d.bytes()?;
            Some(Box::new(
                crate::zktls_oracle::ZkTlsDischargeTranscript::from_wire_bytes(&encoded)
                    .map_err(|_| SpinedError::Malformed("zkTLS transcript"))?,
            ))
        } else {
            None
        };
        discharges.push(SignedDischarge { token, tag, transcript });
    }
    Ok(CallEvidence { amplifier, discharges })
}

pub(crate) fn put_table(out: &mut Vec<u8>, table: &[MethodEntry]) {
    put_u32(out, table.len() as u32);
    for m in table {
        put_u64(out, m.selector);
        out.extend_from_slice(&m.circuit);
        out.push(m.confluent as u8);
        out.push(m.reads_era as u8);
    }
}

pub(crate) fn get_table(d: &mut Dec<'_>) -> Result<Vec<MethodEntry>, SpinedError> {
    let n = d.count(60)?;
    let mut table = Vec::with_capacity(n);
    for _ in 0..n {
        table.push(MethodEntry {
            selector: d.u64()?,
            circuit: d.arr()?,
            confluent: d.flag()?,
            reads_era: d.flag()?,
        });
    }
    Ok(table)
}

fn put_cert_grade(out: &mut Vec<u8>, g: &crate::bushel_host::CertGrade) {
    match *g {
        crate::bushel_host::CertGrade::ImmediateZk => out.push(0),
        crate::bushel_host::CertGrade::OptimisticWindow { min_bond, window_slots } => {
            out.push(1);
            put_u64(out, min_bond);
            put_u64(out, window_slots);
        }
    }
}

fn get_cert_grade(d: &mut Dec<'_>) -> Result<crate::bushel_host::CertGrade, SpinedError> {
    match d.u8()? {
        0 => Ok(crate::bushel_host::CertGrade::ImmediateZk),
        1 => Ok(crate::bushel_host::CertGrade::OptimisticWindow {
            min_bond: d.u64()?,
            window_slots: d.u64()?,
        }),
        _ => Err(SpinedError::Malformed("cert grade tag")),
    }
}

pub(crate) fn put_meta_state(out: &mut Vec<u8>, m: &MetaState) {
    out.extend_from_slice(&m.vk);
    out.extend_from_slice(&m.floor_spec);
    put_u64(out, m.controller);
    out.push(m.flag_byte());
    if let Some(dom) = &m.default_domain {
        put_domain(out, dom);
    }
    put_cert_grade(out, &m.min_conservation_grade);
    out.push(u8::from(m.transfer_hook.is_some()));
    if let Some(hook) = &m.transfer_hook {
        out.extend_from_slice(hook);
    }
    put_table(out, &m.method_table);
    out.extend_from_slice(&m.layout);
    put_u64(out, m.layout_epoch);
    if m.has_ratchet_fields() {
        out.push(u8::from(m.ratchet_min_drop.is_some()));
        if let Some(drop) = m.ratchet_min_drop {
            put_u64(out, drop);
        }
        put_u64(out, m.current_measure);
    }
}

/// Decodes the encoding of [`put_meta_state`]. The flag byte after `controller` carries
/// [`META_FLAG_DEFAULT_DOMAIN`] and [`META_FLAG_RATCHET`]; a journal written before ratchets has
/// only bit `0` and decodes as before.
pub(crate) fn get_meta_state(d: &mut Dec<'_>) -> Result<MetaState, SpinedError> {
    let vk = d.arr()?;
    let floor_spec = d.arr()?;
    let controller = d.u64()?;
    let flags = d.u8()?;
    if flags & !(META_FLAG_DEFAULT_DOMAIN | META_FLAG_RATCHET) != 0 {
        return Err(SpinedError::Malformed("unknown class flag bits"));
    }
    let default_domain = if flags & META_FLAG_DEFAULT_DOMAIN != 0 { Some(get_domain(d)?) } else { None };
    let min_conservation_grade = get_cert_grade(d)?;
    let transfer_hook = if d.flag()? { Some(d.arr()?) } else { None };
    let method_table = get_table(d)?;
    let layout = d.arr()?;
    let layout_epoch = d.u64()?;
    let (ratchet_min_drop, current_measure) = if flags & META_FLAG_RATCHET != 0 {
        let drop = if d.flag()? { Some(d.u64()?) } else { None };
        let measure = d.u64()?;
        // A tail that encodes the defaults would give the class two encodings.
        if drop.is_none() && measure == 0 {
            return Err(SpinedError::Malformed("ratchet tail carries only defaults"));
        }
        (drop, measure)
    } else {
        (None, 0)
    };
    Ok(MetaState {
        vk,
        floor_spec,
        controller,
        default_domain,
        min_conservation_grade,
        transfer_hook,
        method_table,
        layout,
        layout_epoch,
        ratchet_min_drop,
        current_measure,
    })
}

pub(crate) fn put_op(out: &mut Vec<u8>, op: &HostOp) {
    match op {
        HostOp::Register { genesis, cert } => {
            out.push(0);
            put_meta_state(out, genesis);
            put_bytes(out, cert);
        }
        HostOp::Meta(MetaOp::UpgradeVk { new_table, new_layout, cert }) => {
            out.push(1);
            put_table(out, new_table);
            out.extend_from_slice(new_layout);
            put_bytes(out, cert);
        }
        HostOp::Meta(MetaOp::SetDefaultDomain { to }) => {
            out.push(2);
            out.push(u8::from(to.is_some()));
            if let Some(dom) = to {
                put_domain(out, dom);
            }
        }
        HostOp::OpenTab(p) => {
            out.push(3);
            for w in [p.asset, p.budget, p.grace, p.expiry, p.payer, p.payee] {
                put_u64(out, w);
            }
        }
        HostOp::Tab(TabOp::Settle { tick }) => {
            out.push(4);
            put_u64(out, *tick);
        }
        HostOp::Tab(TabOp::Roll { new_expiry }) => {
            out.push(5);
            put_u64(out, *new_expiry);
        }
        HostOp::Tab(TabOp::Expire) => out.push(6),
        HostOp::Hold => out.push(7),
        HostOp::Freeze { to } => {
            out.push(8);
            put_domain(out, to);
        }
        HostOp::PinPayword(p) => {
            out.push(9);
            out.extend_from_slice(&p.payword_id);
            out.extend_from_slice(&p.allowance_id);
            out.extend_from_slice(&p.chain_id);
            out.extend_from_slice(&p.pay_root);
            put_u32(out, p.max_ticks);
            put_u64(out, p.fee_per_tick);
            put_u32(out, p.max_step_ticks);
            put_u64(out, p.worker);
        }
        HostOp::SettlePaywordVoucher { voucher_bytes } => {
            out.push(10);
            out.extend_from_slice(voucher_bytes);
        }
        HostOp::PeerExit { cell, value, salt } => {
            out.push(11);
            put_u64(out, *cell);
            put_u64(out, *value);
            out.extend_from_slice(salt);
        }
        HostOp::Meta(MetaOp::SetTransferHook { hook }) => {
            out.push(12);
            out.push(u8::from(hook.is_some()));
            if let Some(h) = hook {
                out.extend_from_slice(h);
            }
        }
        HostOp::Meta(MetaOp::SetMinConservationGrade { grade }) => {
            out.push(13);
            put_cert_grade(out, grade);
        }
        HostOp::MigrateCell { to } => {
            out.push(14);
            put_domain(out, to);
        }
        HostOp::Meta(MetaOp::RatchetOptimize { new_table, new_layout, cert }) => {
            out.push(15);
            put_table(out, new_table);
            out.extend_from_slice(new_layout);
            put_bytes(out, cert);
        }
    }
}

pub(crate) fn get_op(d: &mut Dec<'_>) -> Result<HostOp, SpinedError> {
    Ok(match d.u8()? {
        0 => HostOp::Register { genesis: get_meta_state(d)?, cert: d.bytes()? },
        1 => HostOp::Meta(MetaOp::UpgradeVk { new_table: get_table(d)?, new_layout: d.arr()?, cert: d.bytes()? }),
        2 => HostOp::Meta(MetaOp::SetDefaultDomain { to: if d.flag()? { Some(get_domain(d)?) } else { None } }),
        3 => HostOp::OpenTab(TabParams {
            asset: d.u64()?,
            budget: d.u64()?,
            grace: d.u64()?,
            expiry: d.u64()?,
            payer: d.u64()?,
            payee: d.u64()?,
        }),
        4 => HostOp::Tab(TabOp::Settle { tick: d.u64()? }),
        5 => HostOp::Tab(TabOp::Roll { new_expiry: d.u64()? }),
        6 => HostOp::Tab(TabOp::Expire),
        7 => HostOp::Hold,
        8 => HostOp::Freeze { to: get_domain(d)? },
        9 => HostOp::PinPayword(TabPaywordParams {
            payword_id: d.arr()?,
            allowance_id: d.arr()?,
            chain_id: d.arr()?,
            pay_root: d.arr()?,
            max_ticks: d.u32()?,
            fee_per_tick: d.u64()?,
            max_step_ticks: d.u32()?,
            worker: d.u64()?,
        }),
        10 => HostOp::SettlePaywordVoucher { voucher_bytes: d.arr()? },
        11 => HostOp::PeerExit { cell: d.u64()?, value: d.u64()?, salt: d.arr()? },
        12 => HostOp::Meta(MetaOp::SetTransferHook { hook: if d.flag()? { Some(d.arr()?) } else { None } }),
        13 => HostOp::Meta(MetaOp::SetMinConservationGrade { grade: get_cert_grade(d)? }),
        14 => HostOp::MigrateCell { to: get_domain(d)? },
        15 => HostOp::Meta(MetaOp::RatchetOptimize { new_table: get_table(d)?, new_layout: d.arr()?, cert: d.bytes()? }),
        _ => return Err(SpinedError::Malformed("host op tag")),
    })
}

/// The canonical bytes of a call, including any zkTLS-carrying discharge.
pub fn encode_signed_call(call: &SignedCall) -> Result<Vec<u8>, SpinedError> {
    let mut out = Vec::new();
    put_u64(&mut out, call.caller);
    put_u64(&mut out, call.root);
    match &call.authority {
        CallAuthority::Chain(links) => {
            out.push(0);
            put_links(&mut out, links);
        }
        CallAuthority::Folded(never) => match *never {},
        CallAuthority::Slot(slot) => {
            out.push(2);
            put_u32(&mut out, *slot);
        }
    }
    put_evidence(&mut out, &call.evidence)?;
    put_u64(&mut out, call.bushel_id);
    put_u64(&mut out, call.instance_id);
    put_u64(&mut out, call.seq);
    put_op(&mut out, &call.op);
    put_bytes(&mut out, &call.tag);
    Ok(out)
}

fn get_signed_call(d: &mut Dec<'_>) -> Result<SignedCall, SpinedError> {
    let caller = d.u64()?;
    let root = d.u64()?;
    let authority = match d.u8()? {
        0 => CallAuthority::Chain(get_links(d)?),
        2 => CallAuthority::Slot(d.u32()?),
        _ => return Err(SpinedError::Malformed("call authority tag")),
    };
    let evidence = get_evidence(d)?;
    let bushel_id = d.u64()?;
    let instance_id = d.u64()?;
    let seq = d.u64()?;
    let op = get_op(d)?;
    let tag = d.bytes()?;
    Ok(SignedCall { caller, root, authority, evidence, bushel_id, instance_id, seq, op, tag })
}

/// Inverse of [`encode_signed_call`].
pub fn decode_signed_call(bytes: &[u8]) -> Result<SignedCall, SpinedError> {
    let mut d = Dec(bytes);
    let call = get_signed_call(&mut d)?;
    d.end()?;
    Ok(call)
}

// ---------------------------------------------------------------------------------------------
// Views
// ---------------------------------------------------------------------------------------------

/// What `QUERY_STATE` returns: the pruned spine state and the head of the bushel journal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpineStateView {
    pub height: u64,
    pub era: u64,
    pub cum_work: u128,
    pub fee_excess: i64,
    pub nft_next_free: u64,
    pub tct_root: Digest50,
    pub nft_root: Digest50,
    pub weight_registry_root: Digest50,
    pub mortal_ring_digest: Digest50,
    pub tip_hash: Digest50,
    pub bushel_log_head: Digest50,
    pub bushel_log_len: u64,
}

impl SpineStateView {
    fn put(&self, out: &mut Vec<u8>) {
        put_u64(out, self.height);
        put_u64(out, self.era);
        out.extend_from_slice(&self.cum_work.to_le_bytes());
        out.extend_from_slice(&self.fee_excess.to_le_bytes());
        put_u64(out, self.nft_next_free);
        for digest in [
            &self.tct_root,
            &self.nft_root,
            &self.weight_registry_root,
            &self.mortal_ring_digest,
            &self.tip_hash,
            &self.bushel_log_head,
        ] {
            out.extend_from_slice(digest);
        }
        put_u64(out, self.bushel_log_len);
    }

    fn get(d: &mut Dec<'_>) -> Result<Self, SpinedError> {
        Ok(Self {
            height: d.u64()?,
            era: d.u64()?,
            cum_work: u128::from_le_bytes(d.arr()?),
            fee_excess: i64::from_le_bytes(d.arr()?),
            nft_next_free: d.u64()?,
            tct_root: d.arr()?,
            nft_root: d.arr()?,
            weight_registry_root: d.arr()?,
            mortal_ring_digest: d.arr()?,
            tip_hash: d.arr()?,
            bushel_log_head: d.arr()?,
            bushel_log_len: d.u64()?,
        })
    }
}

/// How the host took a turn.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TurnVerdict {
    Accepted { nullifier: Digest50, next_commit: Digest50, deltas: Vec<(BushelId, u64)> },
    /// The two-byte code of the refusal ([`crate::bushel_host::Refusal::code`]).
    Refused { code: [u8; 2] },
    CapTurn,
}

/// The journal entry a turn produced: its index, what it says, and the journal head after it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TurnOutcome {
    pub index: u64,
    pub verdict: TurnVerdict,
    pub log_head: Digest50,
}

impl TurnOutcome {
    fn of(sub: &Submitted, log_head: Digest50) -> Self {
        let verdict = match &sub.entry {
            LogEntry::Accepted(r) => TurnVerdict::Accepted {
                nullifier: r.nullifier,
                next_commit: r.next_commit,
                deltas: r.deltas.iter().map(|d| (d.asset, d.delta)).collect(),
            },
            LogEntry::Refused(r) => TurnVerdict::Refused { code: r.reason.code() },
            LogEntry::CapTurn(_) => TurnVerdict::CapTurn,
        };
        Self { index: sub.index as u64, verdict, log_head }
    }

    pub fn accepted(&self) -> bool {
        matches!(self.verdict, TurnVerdict::Accepted { .. })
    }

    fn put(&self, out: &mut Vec<u8>) {
        put_u64(out, self.index);
        match &self.verdict {
            TurnVerdict::Accepted { nullifier, next_commit, deltas } => {
                out.push(0);
                out.extend_from_slice(nullifier);
                out.extend_from_slice(next_commit);
                put_u32(out, deltas.len() as u32);
                for (asset, delta) in deltas {
                    put_u64(out, *asset);
                    put_u64(out, *delta);
                }
            }
            TurnVerdict::Refused { code } => {
                out.push(1);
                out.extend_from_slice(code);
            }
            TurnVerdict::CapTurn => out.push(2),
        }
        out.extend_from_slice(&self.log_head);
    }

    fn get(d: &mut Dec<'_>) -> Result<Self, SpinedError> {
        let index = d.u64()?;
        let verdict = match d.u8()? {
            0 => {
                let nullifier = d.arr()?;
                let next_commit = d.arr()?;
                let n = d.count(16)?;
                let mut deltas = Vec::with_capacity(n);
                for _ in 0..n {
                    deltas.push((d.u64()?, d.u64()?));
                }
                TurnVerdict::Accepted { nullifier, next_commit, deltas }
            }
            1 => TurnVerdict::Refused { code: d.arr()? },
            2 => TurnVerdict::CapTurn,
            _ => return Err(SpinedError::Malformed("turn verdict tag")),
        };
        Ok(Self { index, verdict, log_head: d.arr()? })
    }
}

fn put_applied_checkpoint(out: &mut Vec<u8>, applied: &AppliedCheckpoint) {
    out.extend_from_slice(&applied.tip_hash);
    put_u64(out, applied.height);
    put_u64(out, applied.era);
    out.extend_from_slice(&applied.fee_excess.to_le_bytes());
    out.extend_from_slice(&applied.cum_work.to_le_bytes());
    out.extend_from_slice(&applied.work_delta.to_le_bytes());
    out.push(u8::from(applied.is_idle));
    for count in [
        applied.turns_verified,
        applied.nullifiers_inserted,
        applied.mortal_nullifiers_inserted,
        applied.ephemeral_cuts_eliminated,
        applied.evicted_mortal_buckets,
        applied.commitments_appended,
    ] {
        put_u64(out, count as u64);
    }
    let dpwt = &applied.dpwt;
    out.extend_from_slice(&dpwt.block_hash);
    put_u64(out, dpwt.height);
    put_u64(out, dpwt.timestamp_ms);
    out.extend_from_slice(&dpwt.miner_id);
    out.extend_from_slice(&dpwt.work_delta.to_le_bytes());
    out.extend_from_slice(&dpwt.next_cum_work.to_le_bytes());
    out.push(u8::from(dpwt.is_idle));
    put_u64(out, dpwt.fee_burned);
    put_u64(out, applied.proofs.height);
    out.push(applied.proofs.profile.id());
    out.extend_from_slice(&applied.proofs.transcript);
    put_u64(out, applied.proofs.turns as u64);
    put_u64(out, applied.proofs.batched_turns as u64);
    put_u32(out, applied.proofs.lattice_turns.len() as u32);
    for &turn in &applied.proofs.lattice_turns {
        put_u64(out, turn as u64);
    }
    put_u32(out, applied.chain_operands.len() as u32);
    for &word in &applied.chain_operands {
        put_u64(out, word);
    }
}

fn get_applied_checkpoint(d: &mut Dec<'_>) -> Result<AppliedCheckpoint, SpinedError> {
    let tip_hash = d.arr()?;
    let height = d.u64()?;
    let era = d.u64()?;
    let fee_excess = i64::from_le_bytes(d.arr()?);
    let cum_work = u128::from_le_bytes(d.arr()?);
    let work_delta = u128::from_le_bytes(d.arr()?);
    let is_idle = d.flag()?;
    let turns_verified = d.u64()? as usize;
    let nullifiers_inserted = d.u64()? as usize;
    let mortal_nullifiers_inserted = d.u64()? as usize;
    let ephemeral_cuts_eliminated = d.u64()? as usize;
    let evicted_mortal_buckets = d.u64()? as usize;
    let commitments_appended = d.u64()? as usize;
    let dpwt = VerifiedDpwtCheckpoint {
        block_hash: d.arr()?,
        height: d.u64()?,
        timestamp_ms: d.u64()?,
        miner_id: d.arr()?,
        work_delta: u128::from_le_bytes(d.arr()?),
        next_cum_work: u128::from_le_bytes(d.arr()?),
        is_idle: d.flag()?,
        fee_burned: d.u64()?,
    };
    let proof_height = d.u64()?;
    let profile = BinZkProfile::from_id(d.u8()?).ok_or(SpinedError::Malformed("proof profile"))?;
    let transcript = d.arr()?;
    let turns = d.u64()? as usize;
    let batched_turns = d.u64()? as usize;
    let n_lattice = d.count(8)?;
    let mut lattice_turns = Vec::with_capacity(n_lattice);
    for _ in 0..n_lattice {
        lattice_turns.push(d.u64()? as usize);
    }
    let n_operands = d.count(8)?;
    let chain_operands = (0..n_operands).map(|_| d.u64()).collect::<Result<Vec<_>, _>>()?;
    Ok(AppliedCheckpoint {
        tip_hash,
        height,
        era,
        fee_excess,
        cum_work,
        work_delta,
        is_idle,
        turns_verified,
        nullifiers_inserted,
        mortal_nullifiers_inserted,
        ephemeral_cuts_eliminated,
        evicted_mortal_buckets,
        commitments_appended,
        dpwt,
        proofs: BlockProofCertificate {
            height: proof_height,
            profile,
            transcript,
            turns,
            batched_turns,
            lattice_turns,
        },
        chain_operands,
    })
}

/// The PayWord anchor of a tab, as `QUERY_TAB` reports it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PaywordView {
    pub settled_ticks: u32,
    pub max_ticks: u32,
    pub fee_per_tick: u64,
    pub last_tip: [u8; 32],
}

/// What `QUERY_TAB` returns for an open tab: its cells in `TabState` order, the sequence number
/// its next call must carry, and its PayWord anchor if one is pinned.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TabView {
    pub cells: [u64; 8],
    pub seq: u64,
    pub payword: Option<PaywordView>,
}

// ---------------------------------------------------------------------------------------------
// Genesis
// ---------------------------------------------------------------------------------------------

/// A [`FloorChecker`] over a fixed set of ZkLean floors, shared by the host and its clones.
#[derive(Clone)]
pub struct SharedZkLeanFloors(Arc<ZkLeanFloorChecker>);

impl FloorChecker for SharedZkLeanFloors {
    fn check(&self, vk: &Digest50, floor: &Digest50, cert: &[u8]) -> bool {
        self.0.check(vk, floor, cert)
    }

    fn check_layout(&self, old: &Digest50, new: &Digest50, cert: &[u8]) -> bool {
        self.0.check_layout(old, new, cert)
    }
}

/// The ordinary host returned by SpinedGenesis::build_host.
pub type SpinedHost = LayerlessSpineHost<Mldsa44Keyring, SharedZkLeanFloors>;

/// The authenticator of an ordinary node, or of a delegated deployment, which also checks folded
/// presentations. Both hold the genesis principals' keys and check the same tags.
#[derive(Clone)]
pub enum NodeAuthenticator {
    Ordinary(Mldsa44Keyring),
    #[cfg(feature = "cap-fold")]
    Delegated(Arc<crate::bushel_cap_fold::ZkUniformBlindVcAuthenticator>),
}

impl CallAuthenticator for NodeAuthenticator {
    type Folded = NodeProof;

    fn verify_folded(&self, root: PrincipalId, caller: PrincipalId, msg: &Digest50, proof: &NodeProof) -> Option<AuthGrant> {
        match self {
            Self::Ordinary(_) => {
                let _ = (root, caller, msg, proof);
                None
            },
            #[cfg(feature = "cap-fold")]
            Self::Delegated(auth) => auth.verify_folded(root, caller, msg, proof),
        }
    }

    fn verify(&self, principal: PrincipalId, message: &[u8], tag: &[u8]) -> bool {
        match self {
            Self::Ordinary(keys) => keys.verify(principal, message, tag),
            #[cfg(feature = "cap-fold")]
            Self::Delegated(auth) => auth.verify(principal, message, tag),
        }
    }

    fn key_commit(&self, principal: PrincipalId) -> Option<dregg_authmesh::IdCommit> {
        match self {
            Self::Ordinary(keys) => keys.key_commit(principal),
            #[cfg(feature = "cap-fold")]
            Self::Delegated(auth) => auth.key_commit(principal),
        }
    }
}

pub type DaemonHost = LayerlessSpineHost<NodeAuthenticator, SharedZkLeanFloors>;

/// A worker that may mine the daemon's DPWT checkpoints. Nobody else may: no turn registers one, and
/// `bond` is a number here that no account pays and nothing takes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpinedGenesisWorker {
    pub miner_pk: [u8; 57],
    pub mldsa44_pk: Vec<u8>,
    pub bond: u64,
}

/// Everything a daemon's genesis state is a function of. The proof profile is fixed at
/// [`BinZkProfile::Standard128`] over `ZKU1`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpinedGenesis {
    /// Optional public, permissionless WPRG application selected at node creation.
    pub transition: Option<TransitionRegistration>,
    pub chain_id: [u8; 32],
    pub weight_registry_root: [u8; 32],
    /// Controller of the meta class: the principal that may register bushels.
    pub controller: PrincipalId,
    pub meta_floor_spec: Digest50,
    pub meta_layout: Digest50,
    pub anchor_domain: OrderingDomain,
    /// The ML-DSA-44 verifying keys of the enrolled principals. Each key is the principal its
    /// bytes name ([`dregg_authmesh::PrincipalGenesis::of_key`], [`SpinedGenesis::enroll`]); no
    /// index is chosen. The genesis frame is the complete persistent authenticator registry; it
    /// contains no signing or symmetric key material.
    pub principals: Vec<[u8; MLDSA44_PK_LEN]>,
    /// `ZLFACE` interfaces whose floors class registrations and upgrades are checked against. A checker has to
    /// know which statement a certified table's circuit names, and it knows that for the codes of
    /// `PanZk.ZkLean.UpgradeFloor` alone: a genesis with another interface is refused ([`Self::floor_checker`]).
    pub zklean_faces: Vec<String>,
    /// Workers bonded at era zero and eligible from the first checkpoint.
    pub genesis_workers: Vec<SpinedGenesisWorker>,
    pub native_asset: u64,
    pub target_gas: i64,
    pub small_weight: i64,
    pub large_weight: i64,
    pub small_factor: u64,
    pub large_factor: u64,
    pub fee_den: u64,
    pub era_len: u64,
    pub era_window: u64,
    pub mortal_window_eras: u64,
    pub mortal_bucket_stride: u64,
    pub nft_depth: u64,
    pub tct_log2_capacity: u32,
    pub initial_target: u64,
    pub genesis_time_ms: u64,
    pub min_bond: u64,
    pub asert_target_spacing_ms: u64,
    pub asert_halflife_ms: u64,
    pub asert_min_target: u64,
    pub asert_max_target: u64,
}

impl SpinedGenesis {
    /// A genesis for `chain_id` under `controller` with the fee curve of the reference spine
    /// (`target_gas = 2`, weights `1 / 4`, factors `10 / 40`, `fee_den = 800`), `32`-block eras
    /// and a `2^32` nullifier and commitment capacity. Every field is public.
    pub fn new(chain_id: [u8; 32], controller: PrincipalId) -> Self {
        Self {
            chain_id,
            transition: None,
            weight_registry_root: [0u8; 32],
            controller,
            meta_floor_spec: [0u8; 50],
            meta_layout: [0u8; 50],
            anchor_domain: OrderingDomain::LocalPeer,
            principals: Vec::new(),
            zklean_faces: Vec::new(),
            genesis_workers: Vec::new(),
            native_asset: 0,
            target_gas: 2,
            small_weight: 1,
            large_weight: 4,
            small_factor: 10,
            large_factor: 40,
            fee_den: 800,
            era_len: 32,
            era_window: 8,
            mortal_window_eras: DEFAULT_MORTAL_WINDOW_ERAS,
            mortal_bucket_stride: DEFAULT_MORTAL_BUCKET_STRIDE,
            nft_depth: 32,
            tct_log2_capacity: 32,
            initial_target: u64::MAX / 2,
            genesis_time_ms: 0,
            min_bond: 0,
            asert_target_spacing_ms: 1_000,
            asert_halflife_ms: 4_000,
            asert_min_target: 1,
            asert_max_target: u64::MAX,
        }
    }

    /// Enroll `key` as the principal its bytes name, and say which that is. A key already
    /// enrolled is not listed twice.
    pub fn enroll(&mut self, key: [u8; MLDSA44_PK_LEN]) -> PrincipalId {
        if !self.principals.contains(&key) {
            self.principals.push(key);
        }
        dregg_authmesh::PrincipalGenesis::of_key(&key).id()
    }

    pub fn spine_params(&self) -> SpineParams {
        SpineParams {
            native_asset: self.native_asset,
            target_gas: self.target_gas,
            small_weight: self.small_weight,
            large_weight: self.large_weight,
            small_factor: self.small_factor,
            large_factor: self.large_factor,
            fee_den: self.fee_den,
            era_len: self.era_len,
            era_window: self.era_window as usize,
            mortal_window_eras: self.mortal_window_eras,
            mortal_bucket_stride: self.mortal_bucket_stride,
            nft_depth: self.nft_depth as usize,
            tct_log2_capacity: self.tct_log2_capacity,
            zk_profile: BinZkProfile::Standard128,
        }
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&self.chain_id);
        out.extend_from_slice(&self.weight_registry_root);
        put_u64(&mut out, self.controller);
        out.extend_from_slice(&self.meta_floor_spec);
        out.extend_from_slice(&self.meta_layout);
        put_domain(&mut out, &self.anchor_domain);
        put_u32(&mut out, self.principals.len() as u32);
        for key in &self.principals {
            out.extend_from_slice(key);
        }
        put_u32(&mut out, self.zklean_faces.len() as u32);
        for face in &self.zklean_faces {
            put_bytes(&mut out, face.as_bytes());
        }
        put_u32(&mut out, self.genesis_workers.len() as u32);
        for worker in &self.genesis_workers {
            out.extend_from_slice(&worker.miner_pk);
            out.extend_from_slice(&worker.mldsa44_pk);
            put_u64(&mut out, worker.bond);
        }
        put_u64(&mut out, self.native_asset);
        for w in [self.target_gas, self.small_weight, self.large_weight] {
            out.extend_from_slice(&w.to_le_bytes());
        }
        for w in [
            self.small_factor,
            self.large_factor,
            self.fee_den,
            self.era_len,
            self.era_window,
            self.mortal_window_eras,
            self.mortal_bucket_stride,
            self.nft_depth,
        ] {
            put_u64(&mut out, w);
        }
        put_u32(&mut out, self.tct_log2_capacity);
        for w in [
            self.initial_target,
            self.genesis_time_ms,
            self.min_bond,
            self.asert_target_spacing_ms,
            self.asert_halflife_ms,
            self.asert_min_target,
            self.asert_max_target,
        ] {
            put_u64(&mut out, w);
        }
        if let Some(config) = &self.transition {
            config.put(&mut out);
        }
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, SpinedError> {
        let mut d = Dec(bytes);
        let chain_id = d.arr()?;
        let weight_registry_root = d.arr()?;
        let controller = d.u64()?;
        let meta_floor_spec = d.arr()?;
        let meta_layout = d.arr()?;
        let anchor_domain = get_domain(&mut d)?;
        let n = d.count(MLDSA44_PK_LEN)?;
        let mut principals = Vec::with_capacity(n);
        for _ in 0..n {
            principals.push(d.arr()?);
        }
        let n = d.count(4)?;
        let mut zklean_faces = Vec::with_capacity(n);
        for _ in 0..n {
            let face = String::from_utf8(d.bytes()?).map_err(|_| SpinedError::Malformed("face is not UTF-8"))?;
            zklean_faces.push(face);
        }
        let n = d.count(57 + MLDSA44_PK_LEN + 8)?;
        let mut genesis_workers = Vec::with_capacity(n);
        for _ in 0..n {
            genesis_workers.push(SpinedGenesisWorker {
                miner_pk: d.arr()?,
                mldsa44_pk: d.take(MLDSA44_PK_LEN)?.to_vec(),
                bond: d.u64()?,
            });
        }
        let genesis = Self {
            chain_id,
            weight_registry_root,
            controller,
            meta_floor_spec,
            meta_layout,
            anchor_domain,
            principals,
            zklean_faces,
            genesis_workers,
            native_asset: d.u64()?,
            target_gas: i64::from_le_bytes(d.arr()?),
            small_weight: i64::from_le_bytes(d.arr()?),
            large_weight: i64::from_le_bytes(d.arr()?),
            small_factor: d.u64()?,
            large_factor: d.u64()?,
            fee_den: d.u64()?,
            era_len: d.u64()?,
            era_window: d.u64()?,
            mortal_window_eras: d.u64()?,
            mortal_bucket_stride: d.u64()?,
            nft_depth: d.u64()?,
            tct_log2_capacity: d.u32()?,
            initial_target: d.u64()?,
            genesis_time_ms: d.u64()?,
            min_bond: d.u64()?,
            asert_target_spacing_ms: d.u64()?,
            asert_halflife_ms: d.u64()?,
            asert_min_target: d.u64()?,
            asert_max_target: d.u64()?,
            transition: if d.remaining() == 0 { None } else { Some(TransitionRegistration::get(&mut d)?) },
        };
        d.end()?;
        Ok(genesis)
    }

    /// The genesis host: the meta class under `controller`, no bushel, and the declared workers.
    ///
    /// `chain_id` becomes the object host's id: every tag a principal sends this daemon is over
    /// [`host_bound_message`](crate::bushel_host::host_bound_message) of `chain_id`, so the zero
    /// id, which binds nothing, is refused.
    pub fn build_host(&self) -> Result<SpinedHost, SpinedError> {
        self.build_at(BinZkProfile::Standard128, |keys| keys)
    }

    /// The checker of [`Self::zklean_faces`].
    pub fn floor_checker(&self) -> Result<ZkLeanFloorChecker, SpinedError> {
        let mut floors = ZkLeanFloorChecker::new();
        for face in &self.zklean_faces {
            if face != crate::zklean::FLOOR_FACE {
                return Err(SpinedError::Genesis("ZLFACE: no certificate could be checked against this interface".into()));
            }
            floors.add(ZkLeanFloor::upgrade_gate().map_err(|e| SpinedError::Genesis(format!("ZLFACE: {e:?}")))?);
        }
        Ok(floors)
    }

    fn build_at<A: CallAuthenticator + Clone>(&self, profile: BinZkProfile, wrap: impl FnOnce(Mldsa44Keyring) -> A)
        -> Result<LayerlessSpineHost<A, SharedZkLeanFloors>, SpinedError> {
        if self.chain_id == crate::bushel_host::UNBOUND_HOST_ID {
            return Err(SpinedError::Genesis("chain_id is zero: it names no deployment".into()));
        }
        let mut keyring = Mldsa44Keyring::new();
        for key in &self.principals {
            keyring
                .enroll_key(*key)
                .ok_or_else(|| SpinedError::Genesis("two principal keys name one index".into()))?;
        }
        let floors = self.floor_checker()?;
        let meta = MetaState {
            vk: table_digest(&[]),
            floor_spec: self.meta_floor_spec,
            controller: self.controller,
            default_domain: Some(self.anchor_domain),
            min_conservation_grade: crate::bushel_host::CertGrade::ImmediateZk,
            transfer_hook: None,
            method_table: Vec::new(),
            layout: self.meta_layout,
            layout_epoch: 0,
            ratchet_min_drop: None,
            current_measure: 0,
        };
        let mut bushel_host = BushelHost::new(
            wrap(keyring),
            SharedZkLeanFloors(Arc::new(floors)),
            meta,
            AnchorView { root_era: 1, now_era: 1 },
        );
        bushel_host.bind_pay_vaults(self.chain_id);
        let mut params = self.spine_params();
        params.zk_profile = profile;
        let rules = crate::chain_cell::ChainRules::new(
            self.asert_target_spacing_ms,
            self.asert_halflife_ms,
            self.asert_min_target,
            self.asert_max_target,
        );
        let mut workers = BondedWorkerSet::new(params.era_len, self.min_bond);
        for worker in &self.genesis_workers {
            workers
                .register_genesis_worker(worker.miner_pk, &worker.mldsa44_pk, worker.bond)
                .map_err(|e| SpinedError::Genesis(format!("genesis worker: {e}")))?;
        }
        LayerlessSpineHost::new(
            self.chain_id,
            params,
            self.weight_registry_root,
            self.initial_target,
            self.genesis_time_ms,
            rules,
            workers,
            bushel_host,
        )
        .map_err(|e| SpinedError::Genesis(format!("{e:?}")))
    }
}

// ---------------------------------------------------------------------------------------------
// Frames
// ---------------------------------------------------------------------------------------------

fn write_frame<W: Write>(w: &mut W, body: &[u8]) -> io::Result<()> {
    if body.len() > MAX_FRAME_BYTES {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "frame exceeds MAX_FRAME_BYTES"));
    }
    w.write_all(&(body.len() as u32).to_le_bytes())?;
    w.write_all(body)?;
    w.flush()
}

/// The next frame body, or `None` if the stream ended cleanly before one began.
fn read_frame<R: Read>(r: &mut R) -> io::Result<Option<Vec<u8>>> {
    let mut len = [0u8; 4];
    let mut got = 0;
    while got < len.len() {
        match r.read(&mut len[got..])? {
            0 if got == 0 => return Ok(None),
            0 => return Err(io::ErrorKind::UnexpectedEof.into()),
            n => got += n,
        }
    }
    let n = u32::from_le_bytes(len) as usize;
    if n > MAX_FRAME_BYTES {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "frame exceeds MAX_FRAME_BYTES"));
    }
    let mut body = vec![0u8; n];
    r.read_exact(&mut body)?;
    Ok(Some(body))
}

fn ok_response(payload: Vec<u8>) -> Vec<u8> {
    let mut out = Vec::with_capacity(1 + payload.len());
    out.push(STATUS_OK);
    out.extend_from_slice(&payload);
    out
}

fn err_response(reason: &str) -> Vec<u8> {
    let mut out = Vec::with_capacity(1 + reason.len());
    out.push(STATUS_ERR);
    out.extend_from_slice(reason.as_bytes());
    out
}

// ---------------------------------------------------------------------------------------------
// Daemon
// ---------------------------------------------------------------------------------------------

fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

struct ClientSlots {
    active: Mutex<usize>,
    released: Condvar,
}

impl ClientSlots {
    fn new() -> Self {
        Self { active: Mutex::new(0), released: Condvar::new() }
    }

    fn acquire(self: &Arc<Self>) -> ClientPermit {
        let mut active = lock(&self.active);
        while *active >= MAX_CONCURRENT_CLIENTS {
            active = self.released.wait(active).unwrap_or_else(|poisoned| poisoned.into_inner());
        }
        *active += 1;
        ClientPermit(self.clone())
    }
}

struct ClientPermit(Arc<ClientSlots>);

impl Drop for ClientPermit {
    fn drop(&mut self) {
        let mut active = lock(&self.0.active);
        *active -= 1;
        drop(active);
        self.0.released.notify_one();
    }
}

/// Which frame format a state file is in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JournalFormat {
    /// `DRGSPNJ1`: `u32 LE length || body`.
    Untagged,
    /// `DRGSPNJ2`: `u32 LE length || body || tag`, each tag chained over the previous one.
    Tagged,
}

/// The tag closing a `DRGSPNJ2` frame whose predecessor's tag is `prev`.
pub fn journal_frame_tag(prev: &Digest50, body: &[u8]) -> Digest50 {
    digest50_framed(b"panzk-spined/journal-frame/v2", &[prev, body])
}

/// The frame bytes of `body` in `format`, after a frame tagged `prev`, and its tag.
fn journal_frame(format: JournalFormat, prev: &Digest50, body: &[u8]) -> io::Result<(Vec<u8>, Digest50)> {
    if body.len() > MAX_FRAME_BYTES {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "frame exceeds MAX_FRAME_BYTES"));
    }
    let tag = journal_frame_tag(prev, body);
    let mut frame = Vec::with_capacity(4 + body.len() + JOURNAL_TAG_BYTES);
    frame.extend_from_slice(&(body.len() as u32).to_le_bytes());
    frame.extend_from_slice(body);
    if format == JournalFormat::Tagged {
        frame.extend_from_slice(&tag);
    }
    Ok((frame, tag))
}

/// A `dsig-sheetpan` proof of the last block's sheetpan step the daemon verified.
struct ProvenSheetpanTip {
    cursor: SheetpanCursor,
    checkpoint: Vec<u8>,
}

struct SpinedState {
    host: Arc<DaemonHost>,
    journal: File,
    path: PathBuf,
    format: JournalFormat,
    /// Tag of the last frame and number of frames, the genesis included.
    head: Digest50,
    frames: u64,
    snapshot_every: u64,
    mutations_since_snapshot: u64,
    /// Set when an append/snapshot failed or a request panicked. Later mutations fail closed.
    poisoned: bool,
    sheetpan_tip: Option<ProvenSheetpanTip>,
}

impl SpinedState {
    /// Append `body` as one frame and sync it. On any error the file is cut back to its length
    /// before, and the state is poisoned. Returns the length before and the previous head.
    fn append(&mut self, body: &[u8]) -> io::Result<(u64, Digest50)> {
        if self.poisoned {
            return Err(io::Error::other("state file poisoned by a failed append or a panicking request"));
        }
        let (frame, tag) = journal_frame(self.format, &self.head, body)?;
        let pre_len = match self.journal.seek(SeekFrom::End(0)) {
            Ok(n) => n,
            Err(e) => {
                self.poisoned = true;
                return Err(e);
            }
        };
        if let Err(e) = self.journal.write_all(&frame).and_then(|()| self.journal.sync_data()) {
            self.rollback(pre_len, self.head);
            return Err(e);
        }
        let prev = self.head;
        self.head = tag;
        self.frames += 1;
        Ok((pre_len, prev))
    }

    /// Cut the file back to `len`, restore the head, and refuse every later append.
    fn rollback(&mut self, len: u64, head: Digest50) {
        self.poisoned = true;
        if self.head != head {
            self.head = head;
            self.frames -= 1;
        }
        let _ = self.journal.set_len(len);
        let _ = self.journal.seek(SeekFrom::Start(len));
        let _ = self.journal.sync_data();
    }

    /// Write a verified host-state checkpoint bound to the current journal frame and head.
    fn checkpoint(&mut self) -> Result<(), SpinedError> {
        let frame_idx = self.frames.checked_sub(1).ok_or(SpinedError::Malformed("journal has no genesis"))?;
        snapshot::write(&self.path, frame_idx, &self.head, &self.host)?;
        self.mutations_since_snapshot = 0;
        Ok(())
    }

    fn maybe_checkpoint(&mut self) -> io::Result<()> {
        if self.snapshot_every != 0 && self.mutations_since_snapshot >= self.snapshot_every {
            if let Err(error) = self.checkpoint() {
                self.poisoned = true;
                return Err(io::Error::other(error));
            }
        }
        Ok(())
    }

    /// Queries and tip exports take the lock, but all mutation verification is staged outside it.
    fn handle_query(&mut self, request: &[u8]) -> io::Result<Vec<u8>> {
        match request.first() {
            Some(&OP_EXPORT_SHEETPAN_TIP) => Ok(match Dec(&request[1..]).end() {
                Ok(()) => {
                    let mut payload = Vec::new();
                    self.sheetpan_tip_export().put(&mut payload);
                    ok_response(payload)
                }
                Err(e) => err_response(&e.to_string()),
            }),
            _ => Ok(match catch_unwind(AssertUnwindSafe(|| query(&self.host, request))) {
                Ok(Ok(payload)) => ok_response(payload),
                Ok(Err(e)) => err_response(&e.to_string()),
                Err(_) => err_response("query panicked"),
            }),
        }
    }

    fn sheetpan_tip_export(&self) -> SheetpanTipExport {
        let cursor = *self.host.sheetpan_cursor();
        SheetpanTipExport {
            prev: *self.host.sheetpan_prev_cursor(),
            cursor,
            spine_tip: self.host.tip_hash(),
            checkpoint: self
                .sheetpan_tip
                .as_ref()
                .filter(|tip| tip.cursor == cursor)
                .map(|tip| tip.checkpoint.clone()),
        }
    }
}

/// What `EXPORT_SHEETPAN_TIP` returns: the sheetpan cursors before and after the last block, the
/// spine tip they belong to, and the verified proof of that step, if one was submitted.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SheetpanTipExport {
    pub prev: SheetpanCursor,
    pub cursor: SheetpanCursor,
    pub spine_tip: Digest50,
    /// `SSC1` bytes of a [`SpineSheetpanCheckpoint`].
    pub checkpoint: Option<Vec<u8>>,
}

impl SheetpanTipExport {
    fn put(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.prev.to_bytes());
        out.extend_from_slice(&self.cursor.to_bytes());
        out.extend_from_slice(&self.spine_tip);
        match &self.checkpoint {
            None => out.push(0),
            Some(bytes) => {
                out.push(1);
                put_bytes(out, bytes);
            }
        }
    }

    fn get(d: &mut Dec<'_>) -> Result<Self, SpinedError> {
        let cursor = |d: &mut Dec<'_>| {
            SheetpanCursor::from_bytes(d.take(SHEETPAN_CURSOR_BYTES)?).ok_or(SpinedError::Malformed("sheetpan cursor"))
        };
        Ok(Self {
            prev: cursor(d)?,
            cursor: cursor(d)?,
            spine_tip: d.arr()?,
            checkpoint: if d.flag()? { Some(d.bytes()?) } else { None },
        })
    }
}

/// A light client's check of an exported sheetpan tip against the state view of the same
/// daemon, for a spine whose native asset is `native_asset`: the tip is the view's, its cursor
/// names the view's eternal nullifier tree, and the carried proof takes `prev` to `cursor`.
/// Returns the cursor. A client that follows every block also checks `prev` is the cursor it
/// accepted last.
pub fn verify_sheetpan_tip(
    view: &SpineStateView,
    tip: &SheetpanTipExport,
    native_asset: u64,
) -> Result<SheetpanCursor, SpinedError> {
    if tip.spine_tip != view.tip_hash || tip.cursor.spine_height != view.height {
        return Err(SpinedError::Remote("sheetpan tip is not the state view's".into()));
    }
    if tip.cursor.nft_state != nft_state_digest(&view.nft_root, view.nft_next_free) {
        return Err(SpinedError::Remote("sheetpan cursor does not name the view's nullifier tree".into()));
    }
    let bytes = tip.checkpoint.as_ref().ok_or(SpinedError::Remote("no sheetpan proof for the last block".into()))?;
    let checkpoint = SpineSheetpanCheckpoint::from_bytes(bytes).ok_or(SpinedError::Malformed("sheetpan checkpoint"))?;
    let post = verify_spine_sheetpan_checkpoint(&tip.prev, native_asset, &checkpoint, SHEETPAN_TIP_TARGET)
        .map_err(|e| SpinedError::Remote(format!("sheetpan checkpoint: {e:?}")))?;
    if post != tip.cursor {
        return Err(SpinedError::Remote("sheetpan proof ends at another cursor".into()));
    }
    Ok(post)
}

/// A read-only host borrow. The guard also protects the paired journal from concurrent mutation.
pub struct SpinedHostGuard<'a> {
    state: MutexGuard<'a, SpinedState>,
}

impl std::ops::Deref for SpinedHostGuard<'_> {
    type Target = DaemonHost;

    fn deref(&self) -> &Self::Target {
        &self.state.host
    }
}

#[cfg(test)]
struct ApplyTestGate {
    entered: mpsc::Sender<()>,
    open: Mutex<bool>,
    condvar: Condvar,
}

#[cfg(test)]
impl ApplyTestGate {
    fn enter(&self) {
        let _ = self.entered.send(());
        let mut open = lock(&self.open);
        while !*open {
            open = self.condvar.wait(open).unwrap_or_else(|poisoned| poisoned.into_inner());
        }
    }

    fn release(&self) {
        *lock(&self.open) = true;
        self.condvar.notify_all();
    }
}

/// A spine host and the state file it is a replay of, shared by independent connection workers.
#[derive(Clone)]
pub struct Spined {
    #[cfg(feature = "cap-fold")]
    advance: Option<Arc<delegation::Advance>>,
    transition: Arc<Mutex<Option<transition::Stream>>>,
    state: Arc<Mutex<SpinedState>>,
    #[cfg(test)]
    test_apply_gate: Option<Arc<ApplyTestGate>>,
    #[cfg(test)]
    test_panic_apply: Arc<AtomicBool>,
    #[cfg(test)]
    replayed_frames: usize,
}

impl Spined {
    /// Write a new `DRGSPNJ2` state file holding `genesis`. Fails if `path` exists or the genesis
    /// does not build.
    pub fn create(path: &Path, genesis: &SpinedGenesis) -> Result<(), SpinedError> {
        let _ = genesis.build_host()?;
        if let Some(config) = &genesis.transition {
            config.compile()?;
            transition::check_empty_paths(path)?;
        }
        let (frame, _) = journal_frame(JournalFormat::Tagged, &[0u8; JOURNAL_TAG_BYTES], &genesis.to_bytes())?;
        journal::publish(path, &frame)?;
        Ok(())
    }

    /// Open with the default periodic snapshot interval.
    pub fn open(path: &Path) -> Result<Self, SpinedError> {
        Self::open_with_snapshot_every(path, DEFAULT_SNAPSHOT_EVERY)
    }

    /// Open a state file, load its verified snapshot when possible, and replay only the tail.
    /// A torn last frame is cut off; a damaged earlier frame, or a request that panics when
    /// replayed, fails the open. `snapshot_every = 0` disables automatic checkpoints.
    pub fn open_with_snapshot_every(path: &Path, snapshot_every: u64) -> Result<Self, SpinedError> {
        // Verify the skipped prefix incrementally. Application records cross
        // host checkpoints and must always be replayed from genesis.
        let mut scan = journal::Scan::new(OpenOptions::new().read(true).write(true).open(path)?)?;
        let genesis = scan.next()?.ok_or(SpinedError::Malformed("state file has no genesis"))?;
        let config = SpinedGenesis::from_bytes(genesis)?;
        let base = config.build_at(BinZkProfile::Standard128, NodeAuthenticator::Ordinary)?;
        let begin = || config.transition.clone().map(transition::Stream::begin_restore).transpose();
        let mut transition = begin()?;
        let restore_record = |stream: &mut Option<transition::Stream>, frame: &[u8]| {
            stream.as_mut().ok_or(SpinedError::Malformed("missing transition registration"))?
                .restore_record(frame)
        };
        let mut scanned_prefix = false;
        let loaded = match snapshot::read(path, &base, |frame_idx| {
            scanned_prefix = frame_idx > 0;
            while scan.count <= frame_idx {
                let Some(frame) = scan.next()? else { return Ok(None) };
                if frame.first() == Some(&OP_SUBMIT_TRANSITION) {
                    restore_record(&mut transition, frame)?;
                }
            }
            Ok(Some(scan.head))
        }) {
            Ok(loaded) => loaded,
            Err(SpinedError::Malformed(_) | SpinedError::Unencodable(_)) => None,
            Err(error) => return Err(error),
        };
        let mut host = match loaded {
            Some(loaded) => {
                debug_assert_eq!(loaded.frame_idx, scan.count - 1);
                loaded.host
            }
            None => {
                if scanned_prefix {
                    // A stale snapshot consumed a prefix before its head or
                    // state failed validation. Retry on the same open file.
                    let mut file = scan.finish();
                    file.rewind()?;
                    scan = journal::Scan::new(file)?;
                    scan.next()?.ok_or(SpinedError::Malformed("state file has no genesis"))?;
                    transition = begin()?;
                }
                base
            }
        };
        let replay_from = scan.count;
        while let Some(turn) = scan.next()? {
            if turn.first() == Some(&OP_SUBMIT_TRANSITION) {
                restore_record(&mut transition, turn)?;
                continue;
            }
            let used = numbers_used(&host);
            match catch_unwind(AssertUnwindSafe(|| apply(&mut host, turn))) {
                Err(_) => return Err(SpinedError::Malformed("a journaled request panics when replayed")),
                // The daemon answered it when it wrote it. To go on would lose what it did, and all that follows from it.
                Ok(Err(_)) if numbers_used(&host) == used => {
                    return Err(SpinedError::Malformed("a journaled request is refused when replayed"));
                }
                Ok(_) => {}
            }
        }
        if let Some(stream) = &mut transition {
            stream.finish_restore(path)?;
        }
        let replayed_frames = usize::try_from(scan.count - replay_from)
            .map_err(|_| SpinedError::Malformed("journal frame count exceeds usize"))?;
        Self::resume(path, scan, host, transition, snapshot_every, replayed_frames)
    }

    fn resume(path: &Path, scan: journal::Scan, host: DaemonHost, transition: Option<transition::Stream>,
              snapshot_every: u64, replayed_frames: usize) -> Result<Self, SpinedError> {
        let (format, head, frames, valid) = (scan.format, scan.head, scan.count, scan.valid);
        let mut journal = scan.finish();
        journal.set_len(valid)?;
        journal.seek(SeekFrom::End(0))?;
        let state = SpinedState {
            host: Arc::new(host),
            journal,
            path: path.to_path_buf(),
            format,
            head,
            frames,
            snapshot_every,
            mutations_since_snapshot: replayed_frames as u64,
            poisoned: false,
            sheetpan_tip: None,
        };
        let spined = Self {
            #[cfg(feature = "cap-fold")]
            advance: None,
            transition: Arc::new(Mutex::new(transition)),
            state: Arc::new(Mutex::new(state)),
            #[cfg(test)]
            test_apply_gate: None,
            #[cfg(test)]
            test_panic_apply: Arc::new(AtomicBool::new(false)),
            #[cfg(test)]
            replayed_frames,
        };
        if snapshot_every != 0 && replayed_frames as u64 >= snapshot_every {
            spined.checkpoint()?;
        }
        Ok(spined)
    }

    pub fn host(&self) -> SpinedHostGuard<'_> {
        SpinedHostGuard { state: lock(&self.state) }
    }

    /// Write `<journal>.snap` at the current frame, regardless of the automatic interval.
    pub fn checkpoint(&self) -> Result<(), SpinedError> {
        self.state
            .lock()
            .map_err(|_| SpinedError::Io(io::Error::other("spine host/journal lock poisoned")))?
            .checkpoint()
    }

    #[cfg(test)]
    fn install_apply_gate(&mut self, gate: Arc<ApplyTestGate>) {
        self.test_apply_gate = Some(gate);
    }

    #[cfg(test)]
    fn panic_next_apply(&self) {
        self.test_panic_apply.store(true, AtomicOrdering::Release);
    }

    #[cfg(test)]
    fn replayed_frames(&self) -> usize {
        self.replayed_frames
    }

    /// The state file's format, frame count (the genesis included) and last frame tag. For a
    /// `DRGSPNJ2` file the tag commits to every frame; a `DRGSPNJ1` file's is computed the same
    /// way on open but is not stored in it.
    pub fn journal_head(&self) -> (JournalFormat, u64, Digest50) {
        let state = lock(&self.state);
        (state.format, state.frames, state.head)
    }

    /// Stage one mutation against a host clone without holding the global state lock. The commit
    /// is optimistic: a concurrent frame invalidates the clone and causes a retry from the new
    /// head. Only the Arc pin, version check, durable append and checkpoint are serialized.
    /// Deep copying and reclaiming the old host both occur outside the lock.
    fn handle_mutation(&self, request: &[u8]) -> io::Result<Vec<u8>> {
        #[cfg(feature = "cap-fold")]
        if self.advance.is_none() && request.first() == Some(&OP_SUBMIT_FOLDED) {
            return Ok(err_response("no folded deployment"));
        }
        #[cfg(feature = "cap-fold")]
        if self.advance.is_some() && !delegation::is_turn(request) {
            return Ok(err_response("fixed delegated deployment accepts only Bushel turns"));
        }
        if let Err(error) = parse_mutation(request) {
            return Ok(err_response(&error.to_string()));
        }
        #[cfg(test)]
        let mut first_attempt = true;
        loop {
            let (version, base) = {
                let state = self.state.lock().map_err(|_| io::Error::other("spine host/journal lock poisoned"))?;
                if state.poisoned {
                    return Err(io::Error::other("state file poisoned by a failed append, snapshot, or panicking request"));
                }
                (state.frames, Arc::clone(&state.host))
            };
            #[cfg(test)]
            if first_attempt {
                if let Some(gate) = &self.test_apply_gate {
                    gate.enter();
                }
            }
            let applied = catch_unwind(AssertUnwindSafe(|| {
                #[cfg(test)]
                if self.test_panic_apply.swap(false, AtomicOrdering::AcqRel) {
                    panic!("injected spined apply panic");
                }
                let mut staged_host = (*base).clone();
                let result = apply(&mut staged_host, request);
                (result, staged_host)
            }));
            let mut state = self.state.lock().map_err(|_| io::Error::other("spine host/journal lock poisoned"))?;
            let (applied, staged_host) = match applied {
                Ok(applied) => applied,
                Err(_) => {
                    state.poisoned = true;
                    return Err(io::Error::other(
                        "a request panicked while staged: it was not journaled and the daemon stops",
                    ));
                }
            };
            if state.frames != version {
                #[cfg(test)]
                {
                    first_attempt = false;
                }
                continue;
            }
            let response = mutation_response(&applied);
            if applied.is_err() && numbers_used(&staged_host) == numbers_used(&base) {
                return Ok(response);
            }
            let (_len, _previous) = state.append(request)?;
            #[cfg(feature = "cap-fold")]
            if let Some(advance) = &self.advance {
                // A failed publication may have succeeded remotely. Keep the
                // synced frame for recovery and never acknowledge or fork it.
                if let Err(error) = advance(_previous, state.head) {
                    state.poisoned = true;
                    return Err(error);
                }
            }
            state.mutations_since_snapshot = state.mutations_since_snapshot.saturating_add(1);
            state.host = Arc::new(staged_host);
            state.maybe_checkpoint()?;
            return Ok(response);
        }
    }

    /// Handle exactly one decoded request. Mutations and sheetpan proofs are verified outside
    /// the shared host/journal lock; queries take it only for their read.
    pub fn handle(&self, request: &[u8]) -> io::Result<Vec<u8>> {
        if matches!(request.first(), Some(&OP_SUBMIT_TRANSITION | &OP_EXPORT_TRANSITION)) {
            return self.handle_transition(request);
        }
        if request.first() == Some(&OP_SUBMIT_SHEETPAN_CHECKPOINT) {
            return Ok(self.submit_sheetpan_checkpoint(&request[1..]));
        }
        if matches!(
            request.first(),
            Some(
                &OP_SUBMIT_TURN
                    | &OP_SUBMIT_FOLDED
                    | &OP_OPEN_AGENT
                    | &OP_SUSPEND_AGENT
                    | &OP_PARK_AGENT
                    | &OP_RESUME_AGENT
                    | &OP_SETTLE_PAYWORD_VOUCHER
                    | &OP_ACCEPT_CO_RECEIPT
                    | &OP_ACCEPT_BATCH_CO_RECEIPT
                    | &OP_APPLY_CHECKPOINT_BLOCK
                    | &OP_VAULT_OP
                    | &OP_BOND_OPERATOR
                    | &OP_SUBMIT_SCAN_SLASH
            )
        ) {
            return self.handle_mutation(request);
        }
        let mut state = self
            .state
            .lock()
            .map_err(|_| io::Error::other("spine host/journal lock poisoned"))?;
        #[cfg(feature = "cap-fold")]
        if self.advance.is_some() && state.poisoned {
            return Err(io::Error::other("reconcile the delegated journal before reading state"));
        }
        state.handle_query(request)
    }

    /// Verify `bytes` as the `SSC1` proof of the last block's sheetpan step and keep it. The
    /// cursors are read under the lock, the proof is checked without it, and it is kept only if
    /// no block was applied meanwhile.
    fn submit_sheetpan_checkpoint(&self, bytes: &[u8]) -> Vec<u8> {
        let Some(checkpoint) = SpineSheetpanCheckpoint::from_bytes(bytes) else {
            return err_response("malformed sheetpan checkpoint");
        };
        let (prev, cursor, native_asset) = {
            let state = lock(&self.state);
            (*state.host.sheetpan_prev_cursor(), *state.host.sheetpan_cursor(), state.host.params().native_asset)
        };
        let verified = catch_unwind(AssertUnwindSafe(|| {
            verify_spine_sheetpan_checkpoint(&prev, native_asset, &checkpoint, SHEETPAN_TIP_TARGET)
        }));
        match verified {
            Ok(Ok(post)) if post == cursor => {
                let mut state = lock(&self.state);
                if *state.host.sheetpan_cursor() != cursor {
                    return err_response("a block was applied while the sheetpan checkpoint was verified");
                }
                state.sheetpan_tip = Some(ProvenSheetpanTip { cursor, checkpoint: bytes.to_vec() });
                ok_response(Vec::new())
            }
            Ok(Ok(_)) => err_response("sheetpan checkpoint ends at another cursor than the host's"),
            Ok(Err(e)) => err_response(&format!("sheetpan checkpoint refused: {e:?}")),
            Err(_) => err_response("sheetpan checkpoint verification panicked"),
        }
    }

    fn serve_connection(&self, mut stream: TcpStream, shutdown: &AtomicBool) -> io::Result<()> {
        stream.set_nonblocking(false)?;
        stream.set_read_timeout(Some(CONNECTION_IDLE))?;
        stream.set_write_timeout(Some(CONNECTION_IDLE))?;
        stream.set_nodelay(true)?;
        loop {
            if shutdown.load(AtomicOrdering::Acquire) {
                return Ok(());
            }
            // A peer that goes quiet, sends garbage or hangs up ends its own connection only.
            let request = match read_frame(&mut stream) {
                Ok(Some(body)) => body,
                Ok(None) | Err(_) => return Ok(()),
            };
            if shutdown.load(AtomicOrdering::Acquire) {
                return Ok(());
            }
            let response = self.handle(&request)?;
            if write_frame(&mut stream, &response).is_err() {
                return Ok(());
            }
        }
    }

    fn reap(workers: &mut Vec<JoinHandle<()>>) -> io::Result<()> {
        let mut i = 0;
        while i < workers.len() {
            if workers[i].is_finished() {
                if workers.swap_remove(i).join().is_err() {
                    return Err(io::Error::other("client connection worker panicked"));
                }
            } else {
                i += 1;
            }
        }
        Ok(())
    }

    fn serve_inner(
        &self,
        listener: &TcpListener,
        stop: Option<&AtomicBool>,
        accepted: Option<mpsc::Sender<()>>,
    ) -> io::Result<()> {
        const ACCEPT_POLL: Duration = Duration::from_millis(5);

        let slots = Arc::new(ClientSlots::new());
        let (fatal_tx, fatal_rx) = mpsc::channel::<io::Error>();
        let mut workers = Vec::new();
        // Told to every worker when the daemon stops, with each open connection shut down, so no
        // worker keeps journaling behind a fatal error.
        let shutdown = Arc::new(AtomicBool::new(false));
        let live: Arc<Mutex<BTreeMap<u64, TcpStream>>> = Arc::new(Mutex::new(BTreeMap::new()));
        let mut next_id = 0u64;
        listener.set_nonblocking(true)?;
        let mut result = Ok(());
        loop {
            if stop.is_some_and(|flag| flag.load(AtomicOrdering::Relaxed)) {
                break;
            }
            match fatal_rx.try_recv() {
                Ok(error) => {
                    result = Err(error);
                    break;
                }
                Err(mpsc::TryRecvError::Empty | mpsc::TryRecvError::Disconnected) => {}
            }
            if let Err(error) = Self::reap(&mut workers) {
                result = Err(error);
                break;
            }
            match listener.accept() {
                Ok((stream, _)) => {
                    let permit = slots.acquire();
                    let daemon = self.clone();
                    let fatal = fatal_tx.clone();
                    let (id, worker_shutdown, worker_live) = (next_id, shutdown.clone(), live.clone());
                    next_id += 1;
                    if let Ok(handle) = stream.try_clone() {
                        lock(&live).insert(id, handle);
                    }
                    match std::thread::Builder::new().name("panzk-spined-client".to_string()).spawn(move || {
                        let _permit = permit;
                        let served = daemon.serve_connection(stream, &worker_shutdown);
                        lock(&worker_live).remove(&id);
                        if let Err(error) = served {
                            worker_shutdown.store(true, AtomicOrdering::Release);
                            let _ = fatal.send(error);
                        }
                    }) {
                        Ok(worker) => workers.push(worker),
                        Err(error) => {
                            result = Err(error);
                            break;
                        }
                    }
                    if let Some(notice) = &accepted {
                        let _ = notice.send(());
                    }
                }
                Err(error) if error.kind() == io::ErrorKind::WouldBlock => {
                    match fatal_rx.recv_timeout(ACCEPT_POLL) {
                        Ok(error) => {
                            result = Err(error);
                            break;
                        }
                        Err(mpsc::RecvTimeoutError::Timeout | mpsc::RecvTimeoutError::Disconnected) => {}
                    }
                }
                Err(error) if error.kind() == io::ErrorKind::Interrupted => {}
                Err(error) => {
                    result = Err(error);
                    break;
                }
            }
        }
        shutdown.store(true, AtomicOrdering::Release);
        for stream in lock(&live).values() {
            let _ = stream.shutdown(std::net::Shutdown::Both);
        }
        if result.is_ok() {
            result = listener.set_nonblocking(false);
        } else {
            let _ = listener.set_nonblocking(false);
        }
        for worker in workers {
            if worker.join().is_err() && result.is_ok() {
                result = Err(io::Error::other("client connection worker panicked"));
            }
        }
        result
    }

    /// Serve up to [`MAX_CONCURRENT_CLIENTS`] independent connections until an accept, worker, or
    /// state-file error stops the daemon.
    pub fn serve(&self, listener: &TcpListener) -> io::Result<()> {
        self.serve_inner(listener, None, None)
    }

    #[cfg(test)]
    fn serve_until(
        &self,
        listener: &TcpListener,
        stop: &AtomicBool,
        accepted: mpsc::Sender<()>,
    ) -> io::Result<()> {
        self.serve_inner(listener, Some(stop), Some(accepted))
    }
}

/// A state-changing request, parsed.
enum Mutation {
    Agent(Box<agent::Request>),
    Call(Box<SignedCall<NodeProof>>),
    Voucher {
        bushel_id: BushelId,
        instance_id: InstanceId,
        voucher: [u8; TAB_VOUCHER_WIRE_BYTES],
        worker_tag: Vec<u8>,
    },
    CoReceipt(Box<AssembledCoReceipt>),
    BatchCoReceipt(Box<BatchCoReceipt>),
    Checkpoint { block: Box<CheckpointBlock>, batch: Option<Box<SlabBatchProof>> },
    Vault(Box<SignedVaultOp>),
    Bond(Box<SignedBondOp>),
}

enum MutationOutcome {
    Agent(Option<Digest50>),
    Turn(TurnOutcome),
    Checkpoint(AppliedCheckpoint),
    Vault(VaultOutcome),
    Bond(BondOutcome),
}

/// What a refused request may have changed ([`crate::bushel_host::VaultLedger::numbers_used`]).
fn numbers_used(host: &DaemonHost) -> u128 {
    host.bushel_host().pay_vaults().numbers_used()
}

fn mutation_response(applied: &Result<MutationOutcome, SpinedError>) -> Vec<u8> {
    match applied {
        Ok(MutationOutcome::Agent(None)) => ok_response(Vec::new()),
        Ok(MutationOutcome::Agent(Some(digest))) => ok_response(digest.to_vec()),
        Ok(MutationOutcome::Turn(outcome)) => {
            let mut payload = Vec::new();
            outcome.put(&mut payload);
            ok_response(payload)
        }
        Ok(MutationOutcome::Checkpoint(applied)) => {
            let mut payload = Vec::new();
            put_applied_checkpoint(&mut payload, applied);
            ok_response(payload)
        }
        Ok(MutationOutcome::Vault(outcome)) => ok_response(outcome.bytes()),
        Ok(MutationOutcome::Bond(outcome)) => ok_response(outcome.bytes()),
        Err(error) => err_response(&error.to_string()),
    }
}

fn malformed_settlement(error: crate::wire::WireError) -> SpinedError {
    SpinedError::Remote(format!("malformed settlement: {error}"))
}

fn node_call(mut call: SignedCall) -> SignedCall<NodeProof> {
    let authority = match std::mem::replace(&mut call.authority, CallAuthority::Chain(Vec::new())) {
        CallAuthority::Chain(chain) => CallAuthority::Chain(chain),
        CallAuthority::Slot(slot) => CallAuthority::Slot(slot),
        CallAuthority::Folded(never) => match never {},
    };
    call.with_authority(authority)
}

fn parse_mutation(request: &[u8]) -> Result<Mutation, SpinedError> {
    let mut d = Dec(request);
    let mutation = match d.u8()? {
        op @ (OP_OPEN_AGENT | OP_SUSPEND_AGENT | OP_PARK_AGENT | OP_RESUME_AGENT) => {
            Mutation::Agent(Box::new(agent::Request::parse(op, &mut d)?))
        }
        OP_SUBMIT_TURN => Mutation::Call(Box::new(node_call(get_signed_call(&mut d)?))),
        #[cfg(feature = "cap-fold")]
        OP_SUBMIT_FOLDED => {
            let call = crate::uniform_blind_vc::decode_folded_call(d.0).map_err(malformed_settlement)?;
            d.0 = &[];
            Mutation::Call(Box::new(call))
        }
        OP_SETTLE_PAYWORD_VOUCHER => {
            Mutation::Voucher {
                bushel_id: d.u64()?,
                instance_id: d.u64()?,
                voucher: d.arr()?,
                worker_tag: d.bytes()?,
            }
        }
        OP_ACCEPT_CO_RECEIPT => {
            let receipt = AssembledCoReceipt::from_wire_bytes(d.0).map_err(malformed_settlement)?;
            d.0 = &[];
            Mutation::CoReceipt(Box::new(receipt))
        }
        OP_ACCEPT_BATCH_CO_RECEIPT => {
            let batch = BatchCoReceipt::from_wire_bytes(d.0).map_err(malformed_settlement)?;
            d.0 = &[];
            Mutation::BatchCoReceipt(Box::new(batch))
        }
        OP_APPLY_CHECKPOINT_BLOCK => {
            let block = CheckpointBlock::from_wire_bytes(&d.bytes()?).map_err(malformed_settlement)?;
            let batch = if d.flag()? {
                Some(Box::new(
                    SlabBatchProof::from_wire_bytes(&d.bytes()?)
                        .map_err(|e| SpinedError::Remote(format!("malformed batch proof: {e:?}")))?,
                ))
            } else {
                None
            };
            Mutation::Checkpoint { block: Box::new(block), batch }
        }
        OP_VAULT_OP => {
            let op = SignedVaultOp::from_bytes(d.0).ok_or(SpinedError::Malformed("vault operation"))?;
            d.0 = &[];
            Mutation::Vault(Box::new(op))
        }
        opcode @ (OP_BOND_OPERATOR | OP_SUBMIT_SCAN_SLASH) => {
            let op = SignedBondOp::from_bytes(d.0).ok_or(SpinedError::Malformed("bond operation"))?;
            // Each opcode carries only its own kind of operation.
            if matches!(op.op, BondOp::ScanSlash(_)) != (opcode == OP_SUBMIT_SCAN_SLASH) {
                return Err(SpinedError::Malformed("bond operation under the wrong opcode"));
            }
            d.0 = &[];
            Mutation::Bond(Box::new(op))
        }
        _ => return Err(SpinedError::Malformed("not a state-changing request")),
    };
    d.end()?;
    Ok(mutation)
}

fn apply(host: &mut DaemonHost, request: &[u8]) -> Result<MutationOutcome, SpinedError> {
    match parse_mutation(request)? {
        Mutation::Agent(command) => command.apply(host),
        Mutation::Checkpoint { block, batch } => {
            #[cfg(feature = "cap-fold")]
            let block = delegation::lift_block(*block);
            // The wire carries the producer's `block.now_ms` only as block metadata. Timestamp
            // validity is checked against this validator's own system clock (`F11-POW-F3`).
            let validator_now_ms = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap_or_default()
                .as_millis()
                .min(u128::from(u64::MAX)) as u64;
            host.set_validator_clock(validator_now_ms);
            let applied = match batch {
                Some(batch) => host.apply_checkpoint_block_batched(&block, &batch),
                None => host.apply_checkpoint_block(&block),
            }
            .map_err(|e| SpinedError::Remote(format!("{e:?}")))?;
            Ok(MutationOutcome::Checkpoint(applied))
        }
        Mutation::Vault(op) => host
            .bushel_host_mut()
            .apply_vault_op(&op)
            .map(MutationOutcome::Vault)
            .map_err(|refusal| SpinedError::Remote(format!("vault operation refused: {refusal:?}"))),
        Mutation::Bond(op) => host
            .bushel_host_mut()
            .apply_bond_op(&op)
            .map(MutationOutcome::Bond)
            .map_err(|refusal| SpinedError::Remote(format!("bond operation refused: {refusal:?}"))),
        mutation => {
            let bushels = host.bushel_host_mut();
            let submitted = match mutation {
                Mutation::Call(call) => bushels.submit(&call),
                Mutation::Voucher { bushel_id, instance_id, voucher, worker_tag } => {
                    let payout = PaywordPayout { binding: PAYWORD_PAYOUT_LEDGER, worker_tag };
                    bushels.settle_payword_voucher(bushel_id, instance_id, &voucher, &payout)
                }
                Mutation::CoReceipt(receipt) => bushels.accept_co_receipt(&receipt),
                Mutation::BatchCoReceipt(batch) => bushels.accept_batch_co_receipt(&batch),
                Mutation::Checkpoint { .. } | Mutation::Vault(_) | Mutation::Bond(_) | Mutation::Agent(_) => {
                    unreachable!("handled above")
                }
            }
            .map_err(|e| SpinedError::Remote(format!("{e:?}")))?;
            Ok(MutationOutcome::Turn(TurnOutcome::of(&submitted, bushels.log_head())))
        }
    }
}

fn state_view(host: &DaemonHost) -> SpineStateView {
    let s = host.state();
    SpineStateView {
        height: s.height,
        era: s.era_ring.era,
        cum_work: s.cum_work,
        fee_excess: s.fee_excess,
        nft_next_free: s.nft_next_free,
        tct_root: s.tct_root,
        nft_root: s.nft_root,
        weight_registry_root: s.weight_registry_root,
        mortal_ring_digest: s.mortal_ring.digest(),
        tip_hash: host.tip_hash(),
        bushel_log_head: host.bushel_host().log_head(),
        bushel_log_len: host.bushel_host().log().len() as u64,
    }
}

fn query(host: &DaemonHost, request: &[u8]) -> Result<Vec<u8>, SpinedError> {
    let mut d = Dec(request);
    let mut out = Vec::new();
    match d.u8()? {
        OP_QUERY_AGENT => agent::query(host, &mut d, &mut out)?,
        OP_QUERY_STATE => {
            d.end()?;
            state_view(host).put(&mut out);
        }
        OP_MMR_PEAKS => {
            d.end()?;
            let tct = host.tct();
            put_u64(&mut out, tct.len());
            put_u32(&mut out, tct.peaks().len() as u32);
            for (height, peak) in tct.peaks() {
                put_u32(&mut out, *height);
                out.extend_from_slice(peak);
            }
        }
        OP_QUERY_TAB => {
            let (bushel_id, instance_id) = (d.u64()?, d.u64()?);
            d.end()?;
            let bushels = host.bushel_host();
            match (bushels.tab(bushel_id, instance_id), bushels.tab_seq(bushel_id, instance_id)) {
                (Some(tab), Some(seq)) => {
                    out.push(1);
                    for cell in tab.cells() {
                        put_u64(&mut out, cell);
                    }
                    put_u64(&mut out, seq);
                    match bushels.tab_payword(bushel_id, instance_id) {
                        None => out.push(0),
                        Some(a) => {
                            out.push(1);
                            put_u32(&mut out, a.settled_ticks);
                            put_u32(&mut out, a.max_ticks);
                            put_u64(&mut out, a.fee_per_tick);
                            out.extend_from_slice(&a.last_tip);
                        }
                    }
                }
                _ => out.push(0),
            }
        }
        OP_QUERY_VAULT => {
            let vault_id: [u8; 32] = d.arr()?;
            d.end()?;
            match host.bushel_host().pay_vaults().vault(&vault_id) {
                None => out.push(0),
                Some(vault) => {
                    out.push(1);
                    let mut bytes = [0u8; UserVault::LEN];
                    vault.pack(&mut bytes).expect("UserVault::LEN bytes");
                    out.extend_from_slice(&bytes);
                }
            }
        }
        OP_QUERY_PAY_CHANNEL => {
            let (vault_id, channel_id): ([u8; 32], [u8; 32]) = (d.arr()?, d.arr()?);
            d.end()?;
            match host.bushel_host().pay_vaults().channel(&vault_id, &channel_id) {
                None => out.push(0),
                Some(channel) => {
                    out.push(1);
                    let mut bytes = [0u8; PayChannel::LEN];
                    channel.pack(&mut bytes).expect("PayChannel::LEN bytes");
                    out.extend_from_slice(&bytes);
                }
            }
        }
        OP_QUERY_VAULT_BALANCE => {
            let account: [u8; 32] = d.arr()?;
            d.end()?;
            put_u64(&mut out, host.bushel_host().pay_vaults().balance(&account));
        }
        OP_QUERY_VAULT_NONCE => {
            let principal = d.u64()?;
            d.end()?;
            put_u64(&mut out, host.bushel_host().pay_vaults().nonce(principal));
        }
        OP_QUERY_OPERATOR_BOND => {
            let operator: [u8; 32] = d.arr()?;
            d.end()?;
            match host.bushel_host().op_bonds().bond(&operator) {
                None => out.push(0),
                Some(bond) => {
                    out.push(1);
                    out.extend_from_slice(&bond.bytes());
                }
            }
        }
        _ => return Err(SpinedError::Malformed("unknown opcode")),
    }
    Ok(out)
}

// ---------------------------------------------------------------------------------------------
// Client
// ---------------------------------------------------------------------------------------------

/// A client of one `panzk-spined` process.
pub struct SpineRpcClient {
    stream: TcpStream,
}

impl SpineRpcClient {
    pub fn connect<A: ToSocketAddrs>(addr: A) -> io::Result<Self> {
        let stream = TcpStream::connect(addr)?;
        stream.set_nodelay(true)?;
        Ok(Self { stream })
    }

    fn call(&mut self, request: &[u8]) -> Result<Vec<u8>, SpinedError> {
        write_frame(&mut self.stream, request)?;
        let response = read_frame(&mut self.stream)?.ok_or(SpinedError::Malformed("daemon closed the connection"))?;
        match response.split_first() {
            Some((&STATUS_OK, payload)) => Ok(payload.to_vec()),
            Some((&STATUS_ERR, reason)) => Err(SpinedError::Remote(String::from_utf8_lossy(reason).into_owned())),
            _ => Err(SpinedError::Malformed("response status")),
        }
    }

    fn turn(&mut self, request: &[u8]) -> Result<TurnOutcome, SpinedError> {
        let payload = self.call(request)?;
        let mut d = Dec(&payload);
        let outcome = TurnOutcome::get(&mut d)?;
        d.end()?;
        Ok(outcome)
    }

    pub fn query_state(&mut self) -> Result<SpineStateView, SpinedError> {
        let payload = self.call(&[OP_QUERY_STATE])?;
        let mut d = Dec(&payload);
        let view = SpineStateView::get(&mut d)?;
        d.end()?;
        Ok(view)
    }

    /// The sheetpan cursors around the last block and the proof of that step, if the daemon holds
    /// one. Check it with [`verify_sheetpan_tip`] against [`Self::query_state`].
    pub fn export_sheetpan_tip(&mut self) -> Result<SheetpanTipExport, SpinedError> {
        let payload = self.call(&[OP_EXPORT_SHEETPAN_TIP])?;
        let mut d = Dec(&payload);
        let tip = SheetpanTipExport::get(&mut d)?;
        d.end()?;
        Ok(tip)
    }

    /// Hand the daemon the proof of the last block's sheetpan step.
    pub fn submit_sheetpan_checkpoint(&mut self, checkpoint: &SpineSheetpanCheckpoint) -> Result<(), SpinedError> {
        let mut request = vec![OP_SUBMIT_SHEETPAN_CHECKPOINT];
        request.extend_from_slice(&checkpoint.to_bytes());
        let payload = self.call(&request)?;
        Dec(&payload).end()
    }

    /// The commitment accumulator: its leaf count and its peaks `(height, digest)`, oldest first.
    pub fn mmr_peaks(&mut self) -> Result<(u64, Vec<(u32, Digest50)>), SpinedError> {
        let payload = self.call(&[OP_MMR_PEAKS])?;
        let mut d = Dec(&payload);
        let leaves = d.u64()?;
        let n = d.count(54)?;
        let mut peaks = Vec::with_capacity(n);
        for _ in 0..n {
            peaks.push((d.u32()?, d.arr()?));
        }
        d.end()?;
        Ok((leaves, peaks))
    }

    /// Submit one call to the daemon's [`BushelHost`]. A refused call is an `Ok` outcome: the
    /// host journaled the refusal.
    pub fn submit_turn(&mut self, call: &SignedCall) -> Result<TurnOutcome, SpinedError> {
        let mut request = vec![OP_SUBMIT_TURN];
        request.extend_from_slice(&encode_signed_call(call)?);
        self.turn(&request)
    }

    /// Settle a `108 B` `DVCH0001` PayWord voucher on the PayWord-anchored tab
    /// `(bushel_id, instance_id)`. `worker_tag` is the anchor's worker's tag over
    /// [`payword_payout_message`](crate::bushel_host::payword_payout_message) with the binding
    /// [`PAYWORD_PAYOUT_LEDGER`]; the host refuses the voucher without it.
    pub fn settle_payword_voucher(
        &mut self,
        bushel_id: BushelId,
        instance_id: InstanceId,
        voucher: &[u8; TAB_VOUCHER_WIRE_BYTES],
        worker_tag: &[u8],
    ) -> Result<TurnOutcome, SpinedError> {
        let mut request = vec![OP_SETTLE_PAYWORD_VOUCHER];
        put_u64(&mut request, bushel_id);
        put_u64(&mut request, instance_id);
        request.extend_from_slice(voucher);
        put_bytes(&mut request, worker_tag);
        self.turn(&request)
    }

    pub fn accept_co_receipt(&mut self, receipt: &AssembledCoReceipt) -> Result<TurnOutcome, SpinedError> {
        let mut request = vec![OP_ACCEPT_CO_RECEIPT];
        request.extend_from_slice(&receipt.to_wire_bytes());
        self.turn(&request)
    }

    pub fn accept_batch_co_receipt(&mut self, batch: &BatchCoReceipt) -> Result<TurnOutcome, SpinedError> {
        let mut request = vec![OP_ACCEPT_BATCH_CO_RECEIPT];
        request.extend_from_slice(&batch.to_wire_bytes());
        self.turn(&request)
    }

    fn checkpoint(
        &mut self,
        block: &CheckpointBlock,
        batch: Option<&SlabBatchProof>,
    ) -> Result<AppliedCheckpoint, SpinedError> {
        let mut request = vec![OP_APPLY_CHECKPOINT_BLOCK];
        put_bytes(&mut request, &block.to_wire_bytes());
        request.push(u8::from(batch.is_some()));
        if let Some(batch) = batch {
            put_bytes(&mut request, &batch.to_wire_bytes());
        }
        let payload = self.call(&request)?;
        let mut d = Dec(&payload);
        let applied = get_applied_checkpoint(&mut d)?;
        d.end()?;
        Ok(applied)
    }

    pub fn apply_checkpoint_block(&mut self, block: &CheckpointBlock) -> Result<AppliedCheckpoint, SpinedError> {
        self.checkpoint(block, None)
    }

    pub fn apply_checkpoint_block_batched(
        &mut self,
        block: &CheckpointBlock,
        batch: &SlabBatchProof,
    ) -> Result<AppliedCheckpoint, SpinedError> {
        self.checkpoint(block, Some(batch))
    }

    /// Submit one vault operation. A refusal comes back as [`SpinedError::Remote`].
    pub fn vault_op(&mut self, op: &SignedVaultOp) -> Result<VaultOutcome, SpinedError> {
        let mut request = vec![OP_VAULT_OP];
        request.extend_from_slice(&op.to_bytes().ok_or(SpinedError::Malformed("vault operation tag too long"))?);
        let payload = self.call(&request)?;
        VaultOutcome::from_bytes(&payload).ok_or(SpinedError::Malformed("vault outcome"))
    }

    /// Submit one bond operation: [`BondOp::ScanSlash`] as `SUBMIT_SCAN_SLASH`, any other as
    /// `BOND_OPERATOR`. A refusal comes back as [`SpinedError::Remote`].
    pub fn bond_op(&mut self, op: &SignedBondOp) -> Result<BondOutcome, SpinedError> {
        let opcode = if matches!(op.op, BondOp::ScanSlash(_)) { OP_SUBMIT_SCAN_SLASH } else { OP_BOND_OPERATOR };
        let mut request = vec![opcode];
        request.extend_from_slice(&op.to_bytes().ok_or(SpinedError::Unencodable("bond operation"))?);
        let payload = self.call(&request)?;
        BondOutcome::from_bytes(&payload).ok_or(SpinedError::Malformed("bond outcome"))
    }

    /// The bond of the operator `account`, if it holds one.
    pub fn query_operator_bond(&mut self, account: &[u8; 32]) -> Result<Option<OperatorBond>, SpinedError> {
        let payload = self.call(&[&[OP_QUERY_OPERATOR_BOND][..], &account[..]].concat())?;
        match payload.split_first() {
            Some((&0, [])) => Ok(None),
            Some((&1, bytes)) => OperatorBond::from_bytes(bytes).map(Some).ok_or(SpinedError::Malformed("operator bond")),
            _ => Err(SpinedError::Malformed("operator bond")),
        }
    }

    pub fn query_vault(&mut self, vault_id: &[u8; 32]) -> Result<Option<UserVault>, SpinedError> {
        let payload = self.call(&[&[OP_QUERY_VAULT][..], &vault_id[..]].concat())?;
        match payload.split_first() {
            Some((&0, [])) => Ok(None),
            Some((&1, bytes)) if bytes.len() == UserVault::LEN => {
                UserVault::unpack(bytes).map(Some).ok_or(SpinedError::Malformed("vault"))
            }
            _ => Err(SpinedError::Malformed("vault")),
        }
    }

    pub fn query_pay_channel(
        &mut self,
        vault_id: &[u8; 32],
        channel_id: &[u8; 32],
    ) -> Result<Option<PayChannel>, SpinedError> {
        let payload = self.call(&[&[OP_QUERY_PAY_CHANNEL][..], &vault_id[..], &channel_id[..]].concat())?;
        match payload.split_first() {
            Some((&0, [])) => Ok(None),
            Some((&1, bytes)) if bytes.len() == PayChannel::LEN => {
                PayChannel::unpack(bytes).map(Some).ok_or(SpinedError::Malformed("pay channel"))
            }
            _ => Err(SpinedError::Malformed("pay channel")),
        }
    }

    fn query_u64(&mut self, request: &[u8]) -> Result<u64, SpinedError> {
        let payload = self.call(request)?;
        let mut d = Dec(&payload);
        let value = d.u64()?;
        d.end()?;
        Ok(value)
    }

    /// The ledger balance of `account`.
    pub fn query_vault_balance(&mut self, account: &[u8; 32]) -> Result<u64, SpinedError> {
        self.query_u64(&[&[OP_QUERY_VAULT_BALANCE][..], &account[..]].concat())
    }

    /// The sequence number `principal`'s next tagged vault operation must carry.
    pub fn query_vault_nonce(&mut self, principal: PrincipalId) -> Result<u64, SpinedError> {
        self.query_u64(&[&[OP_QUERY_VAULT_NONCE][..], &principal.to_le_bytes()[..]].concat())
    }

    pub fn query_tab(&mut self, bushel_id: BushelId, instance_id: InstanceId) -> Result<Option<TabView>, SpinedError> {
        let mut request = vec![OP_QUERY_TAB];
        put_u64(&mut request, bushel_id);
        put_u64(&mut request, instance_id);
        let payload = self.call(&request)?;
        let mut d = Dec(&payload);
        let view = if d.flag()? {
            let mut cells = [0u64; 8];
            for cell in &mut cells {
                *cell = d.u64()?;
            }
            let seq = d.u64()?;
            let payword = if d.flag()? {
                Some(PaywordView {
                    settled_ticks: d.u32()?,
                    max_ticks: d.u32()?,
                    fee_per_tick: d.u64()?,
                    last_tip: d.arr()?,
                })
            } else {
                None
            };
            Some(TabView { cells, seq, payword })
        } else {
            None
        };
        d.end()?;
        Ok(view)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bushel_host::{AuthFailure, Refusal, VaultOp, host_bound_message, principal_account};
    use dsig_mldsa::{MlDsaLevel, MlDsaSigningKey, ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic};

    fn pq_principal(seed: u8) -> ([u8; MLDSA44_PK_LEN], MlDsaSigningKey) {
        let (public_key, signing_key) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[seed; 32]);
        (public_key.try_into().expect("ML-DSA-44 public key length"), signing_key)
    }

    fn pq_sign(signing_key: &MlDsaSigningKey, chain_id: &[u8; 32], message: &Digest50) -> Vec<u8> {
        ml_dsa_sign_deterministic(
            signing_key,
            &host_bound_message(chain_id, message),
            MLDSA44_AUTH_CONTEXT,
        )
        .expect("ML-DSA-44 signature")
    }

    fn vault_credit_request(
        signing_key: &MlDsaSigningKey,
        chain_id: &[u8; 32],
        principal: PrincipalId,
        seq: u64,
        amount: u64,
    ) -> Vec<u8> {
        vault_request(signing_key, chain_id, principal, seq, VaultOp::Credit { account: principal_account(principal), amount })
    }

    fn vault_request(signing_key: &MlDsaSigningKey, chain_id: &[u8; 32], principal: PrincipalId, seq: u64, op: VaultOp) -> Vec<u8> {
        let message = SignedVaultOp::message_of(principal, seq, &op);
        let signed = SignedVaultOp { principal, seq, op, tag: pq_sign(signing_key, chain_id, &message) };
        let mut request = vec![OP_VAULT_OP];
        request.extend_from_slice(&signed.to_bytes().expect("vault operation wire"));
        request
    }

    fn open_call(caller: PrincipalId) -> SignedCall {
        SignedCall {
            caller,
            root: caller,
            authority: CallAuthority::Chain(Vec::new()),
            evidence: CallEvidence::default(),
            bushel_id: 7,
            instance_id: 1,
            seq: 0,
            op: HostOp::OpenTab(TabParams {
                asset: 0,
                budget: 1000,
                grace: 2,
                expiry: 10,
                payer: caller,
                payee: 2,
            }),
            tag: Vec::new(),
        }
    }

    fn sample_call() -> SignedCall {
        let grant = AuthGrant {
            root: 1,
            holder: 2,
            scope: GrantScope::Object(7, dregg_authmesh::ObjectName::index(1)),
            ops_mask: 0b101,
            offset: 3,
            cap: 40,
            expiry_era: 9,
            caveats: vec![ThirdPartyCaveat { verifier: 5, caveat_id: 11 }],
        };
        let token = DischargeToken {
            verifier: 5,
            caveat_id: 11,
            subject: 2,
            target_scope: GrantScope::Bushel(7),
            discharge_nonce: 77,
            call_bind: Some([0xAB; 50]),
            expiry_era: 12,
        };
        SignedCall {
            caller: 2,
            root: 1,
            authority: CallAuthority::Chain(vec![DelegationLink { grant: grant.clone(), tag: vec![1, 2, 3] }]),
            evidence: CallEvidence {
                amplifier: Some(Amplification {
                    rule: AmplifyRule { root: 1, sealer: 0, unsealer: 2, yields: 1 },
                    rule_tag: vec![9; 32],
                    companion: vec![DelegationLink { grant, tag: vec![4; 32] }],
                }),
                discharges: vec![SignedDischarge { token, tag: vec![7; 32], transcript: None }],
            },
            bushel_id: 7,
            instance_id: 1,
            seq: 4,
            op: HostOp::PinPayword(TabPaywordParams {
                payword_id: [1; 32],
                allowance_id: [2; 32],
                chain_id: [3; 32],
                pay_root: [4; 32],
                max_ticks: 20,
                fee_per_tick: 15,
                max_step_ticks: 10,
                worker: 2,
            }),
            tag: vec![0xEE; 32],
        }
    }

    #[test]
    fn signed_call_codec_round_trips_every_op() {
        let table = vec![MethodEntry { selector: 3, circuit: [8; 50], confluent: true, reads_era: false }];
        let meta = MetaState {
            vk: table_digest(&table),
            floor_spec: [3; 50],
            controller: 10,
            default_domain: Some(OrderingDomain::Federation { root_id: [6; 50], stale_grace_eras: 2 }),
            min_conservation_grade: crate::bushel_host::CertGrade::OptimisticWindow { min_bond: 100, window_slots: 12 },
            transfer_hook: Some([9; 50]),
            method_table: table.clone(),
            layout: [1; 50],
            layout_epoch: 0,
            ratchet_min_drop: None,
            current_measure: 0,
        };
        let ops = vec![
            HostOp::Register { genesis: meta, cert: vec![3; 50] },
            HostOp::Meta(MetaOp::UpgradeVk { new_table: table, new_layout: [2; 50], cert: vec![5; 9] }),
            HostOp::Meta(MetaOp::SetDefaultDomain { to: Some(OrderingDomain::CheckpointSpine { domain_id: [4; 50] }) }),
            HostOp::Meta(MetaOp::SetTransferHook { hook: Some([7; 50]) }),
            HostOp::Meta(MetaOp::SetMinConservationGrade { grade: crate::bushel_host::CertGrade::ImmediateZk }),
            HostOp::MigrateCell { to: OrderingDomain::CheckpointSpine { domain_id: [4; 50] } },
            HostOp::OpenTab(TabParams { asset: 0, budget: 1000, grace: 2, expiry: 10, payer: 1, payee: 2 }),
            HostOp::Tab(TabOp::Settle { tick: 5 }),
            HostOp::Tab(TabOp::Roll { new_expiry: 12 }),
            HostOp::Tab(TabOp::Expire),
            HostOp::Hold,
            HostOp::Freeze { to: OrderingDomain::LocalPeer },
            sample_call().op,
            HostOp::SettlePaywordVoucher { voucher_bytes: [0x5A; TAB_VOUCHER_WIRE_BYTES] },
            HostOp::PeerExit { cell: 3, value: 99, salt: [7; 32] },
        ];
        for op in ops {
            let call = SignedCall { op, ..sample_call() };
            let bytes = encode_signed_call(&call).unwrap();
            let back = decode_signed_call(&bytes).unwrap();
            assert_eq!(back, call);
            assert_eq!(back.message(), call.message());
            assert!(decode_signed_call(&bytes[..bytes.len() - 1]).is_err());
        }
        let slot = SignedCall { authority: CallAuthority::Slot(6), ..sample_call() };
        assert_eq!(decode_signed_call(&encode_signed_call(&slot).unwrap()).unwrap(), slot);
    }

    #[test]
    fn signed_call_codec_carries_a_key_committed_zktls_discharge() {
        let (_caveat, session) = crate::zktls_oracle::tests::session::discharge(9, 78, 2, 3);
        let mut call = sample_call();
        call.evidence.discharges[0].transcript = Some(Box::new(session.into()));
        let bytes = encode_signed_call(&call).unwrap();
        let decoded = decode_signed_call(&bytes).unwrap();
        match decoded.evidence.discharges[0].transcript.as_deref() {
            Some(crate::zktls_oracle::ZkTlsDischargeTranscript::Session(transcript)) => {
                assert_eq!(
                    transcript.receipt.request_body_reveal,
                    Some((0, crate::zktls_oracle::tests::session::POST_BODY.to_vec()))
                );
                let bearer = crate::zktls_oracle::tests::session::BEARER;
                assert!(!transcript.receipt.request_header_template.windows(bearer.len()).any(|w| w == bearer));
            }
            _ => panic!("session transcript changed kind"),
        }
        assert_eq!(decoded, call);
        assert!(decode_signed_call(&bytes[..bytes.len() - 1]).is_err());
        let mut trailing = bytes;
        trailing.push(0);
        assert!(decode_signed_call(&trailing).is_err());
    }

    #[test]
    fn pq_signed_tcp_round_trip_rejects_forgery_and_replays() {
        let dir = std::env::temp_dir().join(format!("panzk-spined-test-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("state.drgspn");
        let _ = std::fs::remove_file(&path);

        let (controller_pk, controller_sk) = pq_principal(10);
        let (payer_pk, payer_sk) = pq_principal(1);
        let (payee_pk, _) = pq_principal(2);
        let mut genesis = SpinedGenesis::new([0x51; 32], 0);
        genesis.controller = genesis.enroll(controller_pk);
        let payer = genesis.enroll(payer_pk);
        genesis.enroll(payee_pk);
        genesis.nft_depth = 6;
        genesis.tct_log2_capacity = 8;
        assert_eq!(SpinedGenesis::from_bytes(&genesis.to_bytes()).unwrap(), genesis);
        Spined::create(&path, &genesis).unwrap();
        assert!(Spined::create(&path, &genesis).is_err(), "a state file is never overwritten");

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let server_path = path.clone();
        let server = std::thread::spawn(move || {
            let spined = Spined::open(&server_path).unwrap();
            // One client connection, then stop.
            let (stream, _) = listener.accept().unwrap();
            spined.serve_connection(stream, &AtomicBool::new(false)).unwrap();
        });

        let mut client = SpineRpcClient::connect(addr).unwrap();
        let genesis_view = client.query_state().unwrap();
        assert_eq!((genesis_view.height, genesis_view.era, genesis_view.bushel_log_len), (0, 1, 0));
        assert_eq!(client.mmr_peaks().unwrap(), (0, Vec::new()));
        assert_eq!(client.query_tab(7, 1).unwrap(), None);

        // An accepted vault mutation proves the full signing, framing, verification, journaling
        // and response path, not just the authenticator in isolation.
        let credit = VaultOp::Credit { account: principal_account(payer), amount: 7 };
        let credit_message = SignedVaultOp::message_of(genesis.controller, 0, &credit);
        let signed_credit = SignedVaultOp {
            principal: genesis.controller,
            seq: 0,
            op: credit,
            tag: pq_sign(&controller_sk, &genesis.chain_id, &credit_message),
        };
        assert_eq!(client.vault_op(&signed_credit).unwrap(), VaultOutcome::Credited);
        assert_eq!(client.query_vault_balance(&principal_account(payer)).unwrap(), 7);

        // No bushel 7 is registered, so a validly signed call reaches the host and is refused as
        // an unknown target rather than as a bad signature.
        let mut open = open_call(payer);
        let bare_tag = ml_dsa_sign_deterministic(&payer_sk, &open.message(), MLDSA44_AUTH_CONTEXT).unwrap();
        open.tag = pq_sign(&payer_sk, &genesis.chain_id, &open.message());
        assert_ne!(open.tag, bare_tag, "the daemon's principals sign for its chain");
        let outcome = client.submit_turn(&open).unwrap();
        assert_eq!(
            outcome.verdict,
            TurnVerdict::Refused { code: Refusal::Auth(AuthFailure::UnknownTarget).code() }
        );

        // Neither a modified signature nor a valid signature under another context authenticates.
        let bad_call = TurnVerdict::Refused { code: Refusal::Auth(AuthFailure::BadCallTag).code() };
        let mut forged = open.clone();
        forged.tag[0] ^= 1;
        assert_eq!(client.submit_turn(&forged).unwrap().verdict, bad_call);
        let mut wrong_context = open;
        wrong_context.tag = ml_dsa_sign_deterministic(
            &payer_sk,
            &host_bound_message(&genesis.chain_id, &wrong_context.message()),
            b"panzk-spined/auth/wrong",
        )
        .unwrap();
        let last = client.submit_turn(&wrong_context).unwrap();
        assert_eq!(last.verdict, bad_call);

        let after = client.query_state().unwrap();
        assert_eq!(after.bushel_log_len, 3);
        assert_eq!(after.bushel_log_head, last.log_head);
        assert!(matches!(client.call(&[0xFF]), Err(SpinedError::Remote(_))));
        drop(client);
        server.join().unwrap();

        // A restart replays the journal to the same journal head; a torn tail is dropped.
        let mut torn = OpenOptions::new().append(true).open(&path).unwrap();
        torn.write_all(&[9, 0, 0, 0, OP_SUBMIT_TURN]).unwrap();
        drop(torn);
        let reopened = Spined::open(&path).unwrap();
        assert_eq!(state_view(&reopened.host()), after);
        drop(reopened);
        let reopened = Spined::open(&path).unwrap();
        assert_eq!(state_view(&reopened.host()), after);
        assert_eq!(reopened.host().bushel_host().pay_vaults().balance(&principal_account(payer)), 7);

        // The tag chain commits to the history: the head survives a reopen, a damaged frame
        // before the last fails the open, and a last frame whose tag does not match is cut off.
        let (format, frames, head) = reopened.journal_head();
        assert_eq!(format, JournalFormat::Tagged);
        drop(reopened);
        let pristine = std::fs::read(&path).unwrap();
        let mut damaged = pristine.clone();
        damaged[JOURNAL_MAGIC.len() + 5] ^= 1;
        std::fs::write(&path, &damaged).unwrap();
        assert!(matches!(Spined::open(&path), Err(SpinedError::Malformed("state file frame fails its tag"))));
        let mut bad_tail = pristine.clone();
        *bad_tail.last_mut().unwrap() ^= 1;
        std::fs::write(&path, &bad_tail).unwrap();
        let cut = Spined::open(&path).unwrap();
        assert_eq!(cut.journal_head().1, frames - 1);
        drop(cut);
        std::fs::write(&path, &pristine).unwrap();
        assert_eq!(Spined::open(&path).unwrap().journal_head(), (JournalFormat::Tagged, frames, head));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn a_rolled_back_append_leaves_no_frame_and_the_sheetpan_tip_is_exported() {
        let dir = std::env::temp_dir().join(format!("panzk-spined-rollback-test-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("state.drgspn");
        let _ = std::fs::remove_file(&path);
        let mut genesis = SpinedGenesis::new([0x53; 32], 10);
        genesis.nft_depth = 6;
        genesis.tct_log2_capacity = 8;
        Spined::create(&path, &genesis).unwrap();
        let spined = Spined::open(&path).unwrap();

        // At genesis the tip names the empty tree, carries no proof, and a light client says so.
        let tip = spined.handle(&[OP_EXPORT_SHEETPAN_TIP]).unwrap();
        assert_eq!(tip[0], STATUS_OK);
        let tip = SheetpanTipExport::get(&mut Dec(&tip[1..])).unwrap();
        let view = state_view(&spined.host());
        assert_eq!((tip.prev, tip.checkpoint.as_ref()), (tip.cursor, None));
        assert_eq!(tip.cursor.nft_state, nft_state_digest(&view.nft_root, view.nft_next_free));
        assert!(matches!(verify_sheetpan_tip(&view, &tip, 1), Err(SpinedError::Remote(_))));
        assert_eq!(spined.handle(&[OP_SUBMIT_SHEETPAN_CHECKPOINT, 1, 2]).unwrap()[0], STATUS_ERR);
        // A checkpoint for a block the spine has not taken is refused and nothing is kept.
        let early = SpineSheetpanCheckpoint { spine_height: 1, fee_burned: 0, blocks: Vec::new() };
        let mut submit = vec![OP_SUBMIT_SHEETPAN_CHECKPOINT];
        submit.extend_from_slice(&early.to_bytes());
        assert_eq!(spined.handle(&submit).unwrap()[0], STATUS_ERR);

        // An append taken back leaves the file as it was and refuses every later append.
        let before = spined.journal_head();
        let len = std::fs::metadata(&path).unwrap().len();
        {
            let mut state = lock(&spined.state);
            let (pre_len, prev) = state.append(&[OP_SUBMIT_TURN, 1, 2, 3]).unwrap();
            assert_eq!(pre_len, len);
            assert!(std::fs::metadata(&path).unwrap().len() > len);
            state.rollback(pre_len, prev);
            assert!(state.append(&[OP_SUBMIT_TURN]).is_err());
        }
        assert_eq!(std::fs::metadata(&path).unwrap().len(), len);
        assert_eq!(spined.journal_head(), before);
        drop(spined);
        assert_eq!(Spined::open(&path).unwrap().journal_head(), before);
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn pq_idle_client_does_not_block_query_or_submit() {
        let dir = std::env::temp_dir().join(format!("panzk-spined-concurrent-test-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("state.drgspn");
        let _ = std::fs::remove_file(&path);

        let (payer_pk, payer_sk) = pq_principal(1);
        let mut genesis = SpinedGenesis::new([0x52; 32], 10);
        let payer = genesis.enroll(payer_pk);
        genesis.nft_depth = 6;
        genesis.tct_log2_capacity = 8;
        Spined::create(&path, &genesis).unwrap();

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let stop = Arc::new(AtomicBool::new(false));
        let server_stop = stop.clone();
        let (accepted_tx, accepted_rx) = mpsc::channel();
        let server_path = path.clone();
        let server = std::thread::spawn(move || {
            let spined = Spined::open(&server_path).unwrap();
            spined.serve_until(&listener, &server_stop, accepted_tx)
        });

        // Wait until the daemon owns the idle socket before opening the second connection. This
        // makes a sequential server fail the two-second socket deadlines below, without sleeping
        // for CONNECTION_IDLE or relying on a timing delay to order the accepts.
        let idle = TcpStream::connect(addr).unwrap();
        accepted_rx.recv_timeout(Duration::from_secs(2)).unwrap();
        let mut client = SpineRpcClient::connect(addr).unwrap();
        client.stream.set_read_timeout(Some(Duration::from_secs(2))).unwrap();
        client.stream.set_write_timeout(Some(Duration::from_secs(2))).unwrap();
        accepted_rx.recv_timeout(Duration::from_secs(2)).unwrap();

        let started = std::time::Instant::now();
        assert_eq!(client.query_state().unwrap().bushel_log_len, 0);
        let mut open = open_call(payer);
        open.tag = pq_sign(&payer_sk, &genesis.chain_id, &open.message());
        let outcome = client.submit_turn(&open).unwrap();
        assert_eq!(
            outcome.verdict,
            TurnVerdict::Refused { code: Refusal::Auth(AuthFailure::UnknownTarget).code() }
        );
        assert_eq!(client.query_state().unwrap().bushel_log_len, 1);
        assert!(started.elapsed() < CONNECTION_IDLE);

        drop(client);
        drop(idle);
        stop.store(true, AtomicOrdering::Release);
        server.join().unwrap().unwrap();
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn staged_mutations_verify_concurrently_outside_the_state_lock() {
        let dir = std::env::temp_dir().join(format!("panzk-spined-staged-concurrent-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("state.drgspn");
        let _ = std::fs::remove_file(&path);
        let _ = std::fs::remove_file(snapshot::path_for(&path));
        let (payer_pk, payer_sk) = pq_principal(1);
        let mut genesis = SpinedGenesis::new([0x60; 32], 0);
        let payer = genesis.enroll(payer_pk);
        genesis.controller = payer;
        genesis.nft_depth = 6;
        genesis.tct_log2_capacity = 8;
        Spined::create(&path, &genesis).unwrap();
        let mut spined = Spined::open_with_snapshot_every(&path, 0).unwrap();

        let (entered_tx, entered_rx) = mpsc::channel();
        let gate = Arc::new(ApplyTestGate {
            entered: entered_tx,
            open: Mutex::new(false),
            condvar: Condvar::new(),
        });
        spined.install_apply_gate(gate.clone());
        let mut call = open_call(payer);
        call.tag = pq_sign(&payer_sk, &genesis.chain_id, &call.message());
        let mut request = vec![OP_SUBMIT_TURN];
        request.extend_from_slice(&encode_signed_call(&call).unwrap());
        let mut workers = Vec::new();
        for _ in 0..2 {
            let daemon = spined.clone();
            let request = request.clone();
            workers.push(std::thread::spawn(move || daemon.handle(&request)));
        }
        // Both workers must reach the proof/application section before either is released. If
        // the old global-lock verify path remains, the second receive times out.
        let entered: Result<Vec<_>, _> = (0..2).map(|_| entered_rx.recv_timeout(Duration::from_secs(2))).collect();
        gate.release();
        for worker in workers {
            let response = worker.join().unwrap().unwrap();
            assert_eq!(response[0], STATUS_OK);
        }
        entered.unwrap();
        assert_eq!(spined.journal_head().1, 3);
        assert_eq!(state_view(&spined.host()).bushel_log_len, 2);
        drop(spined);
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn injected_apply_panic_is_not_journaled_and_restarts_cleanly() {
        let dir = std::env::temp_dir().join(format!("panzk-spined-panic-quarantine-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("state.drgspn");
        let _ = std::fs::remove_file(&path);
        let _ = std::fs::remove_file(snapshot::path_for(&path));
        let (controller_pk, controller_sk) = pq_principal(1);
        let mut genesis = SpinedGenesis::new([0x61; 32], 0);
        let controller = genesis.enroll(controller_pk);
        genesis.controller = controller;
        genesis.nft_depth = 6;
        genesis.tct_log2_capacity = 8;
        Spined::create(&path, &genesis).unwrap();
        let spined = Spined::open_with_snapshot_every(&path, 0).unwrap();
        let before = std::fs::read(&path).unwrap();
        let head = spined.journal_head();
        let request = vault_credit_request(&controller_sk, &genesis.chain_id, controller, 0, 7);

        spined.panic_next_apply();
        assert!(spined.handle(&request).is_err());
        assert_eq!(std::fs::read(&path).unwrap(), before);
        assert_eq!(spined.journal_head(), head);
        assert!(spined.handle(&request).is_err(), "the poisoned daemon fails closed");
        drop(spined);

        let reopened = Spined::open_with_snapshot_every(&path, 0).unwrap();
        assert_eq!(reopened.replayed_frames(), 0);
        assert_eq!(reopened.journal_head(), head);
        assert_eq!(reopened.host().bushel_host().pay_vaults().balance(&principal_account(controller)), 0);
        drop(reopened);
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// A payer is refused once, and goes on. What it did afterwards is there when the daemon starts again, from the journal and
    /// from a snapshot: the ledger is the one it had, to the byte. What cost nobody a sequence number is not in the file, and a
    /// file that has a request which its replay refuses does not open.
    #[test]
    fn a_restart_has_the_ledger_that_the_daemon_had_whatever_was_refused() {
        let dir = std::env::temp_dir().join(format!("panzk-spined-refusal-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("state.drgspn");
        let _ = std::fs::remove_file(&path);
        let _ = std::fs::remove_file(snapshot::path_for(&path));
        let ((controller_pk, controller_sk), (payer_pk, payer_sk)) = (pq_principal(10), pq_principal(1));
        let mut genesis = SpinedGenesis::new([0x63; 32], 0);
        genesis.controller = genesis.enroll(controller_pk);
        let payer = genesis.enroll(payer_pk);
        genesis.nft_depth = 6;
        genesis.tct_log2_capacity = 8;
        Spined::create(&path, &genesis).unwrap();
        let ledger = |s: &Spined| s.host().bushel_host().pay_vaults().snapshot_bytes();
        let account = principal_account(payer);
        let by_payer = |seq, op| vault_request(&payer_sk, &genesis.chain_id, payer, seq, op);

        let spined = Spined::open_with_snapshot_every(&path, 0).unwrap();
        // Nobody but the controller makes units. The refusal uses the payer's first number.
        let refused = by_payer(0, VaultOp::Credit { account, amount: 1 });
        assert_eq!(spined.handle(&refused).unwrap()[0], STATUS_ERR);
        assert_eq!(spined.host().bushel_host().pay_vaults().nonce(payer), 1);
        assert_eq!(spined.journal_head().1, 2);
        // The same bytes again, and a stranger's signature under the payer's name, use nothing.
        let strangers = vault_request(&controller_sk, &genesis.chain_id, payer, 1, VaultOp::Credit { account, amount: 1 });
        for nothing in [&refused, &strangers] {
            assert_eq!(spined.handle(nothing).unwrap()[0], STATUS_ERR);
            assert_eq!(spined.journal_head().1, 2);
        }
        let credit = vault_request(&controller_sk, &genesis.chain_id, genesis.controller, 0, VaultOp::Credit { account, amount: 60 });
        assert_eq!(spined.handle(&credit).unwrap()[0], STATUS_OK);
        let open = by_payer(1, VaultOp::OpenVault { nonce: [7; 32], deposit: 50 });
        assert_eq!(spined.handle(&open).unwrap()[0], STATUS_OK);
        assert_eq!(spined.host().bushel_host().pay_vaults().balance(&account), 10);
        let (had, head) = (ledger(&spined), spined.journal_head());
        drop(spined);

        for from_snapshot in [false, true] {
            let again = Spined::open_with_snapshot_every(&path, 0).unwrap();
            assert_eq!(again.replayed_frames(), if from_snapshot { 0 } else { 3 });
            assert_eq!((ledger(&again), again.journal_head()), (had.clone(), head));
            again.checkpoint().unwrap();
        }

        let again = Spined::open_with_snapshot_every(&path, 0).unwrap();
        lock(&again.state).append(&open).unwrap();
        drop(again);
        assert!(matches!(
            Spined::open_with_snapshot_every(&path, 0),
            Err(SpinedError::Malformed("a journaled request is refused when replayed"))
        ));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn snapshot_replays_only_tail_and_recovers_a_torn_tail() {
        let dir = std::env::temp_dir().join(format!("panzk-spined-snapshot-tail-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("state.drgspn");
        let snapshot_path = snapshot::path_for(&path);
        let _ = std::fs::remove_file(&path);
        let _ = std::fs::remove_file(&snapshot_path);
        let (controller_pk, controller_sk) = pq_principal(1);
        let mut genesis = SpinedGenesis::new([0x62; 32], 0);
        let controller = genesis.enroll(controller_pk);
        genesis.controller = controller;
        genesis.nft_depth = 6;
        genesis.tct_log2_capacity = 8;
        Spined::create(&path, &genesis).unwrap();
        let spined = Spined::open_with_snapshot_every(&path, 2).unwrap();
        for (seq, amount) in [(0, 5), (1, 7)] {
            let request = vault_credit_request(&controller_sk, &genesis.chain_id, controller, seq, amount);
            assert_eq!(spined.handle(&request).unwrap()[0], STATUS_OK);
        }
        assert_eq!(&std::fs::read(&snapshot_path).unwrap()[..8], SNAPSHOT_MAGIC);
        let request = vault_credit_request(&controller_sk, &genesis.chain_id, controller, 2, 11);
        assert_eq!(spined.handle(&request).unwrap()[0], STATUS_OK);
        let expected_view = state_view(&spined.host());
        let expected_head = spined.journal_head();
        drop(spined);

        // The snapshot is at frame 2, frame 3 is the valid tail, and this partial frame is torn.
        let mut torn = OpenOptions::new().append(true).open(&path).unwrap();
        torn.write_all(&[9, 0, 0, 0, OP_VAULT_OP]).unwrap();
        drop(torn);
        let reopened = Spined::open_with_snapshot_every(&path, 2).unwrap();
        assert_eq!(reopened.replayed_frames(), 1);
        assert_eq!(state_view(&reopened.host()), expected_view);
        assert_eq!(reopened.journal_head(), expected_head);
        assert_eq!(reopened.host().bushel_host().pay_vaults().balance(&principal_account(controller)), 23);
        reopened.checkpoint().unwrap();
        drop(reopened);

        let at_snapshot = Spined::open_with_snapshot_every(&path, 2).unwrap();
        assert_eq!(at_snapshot.replayed_frames(), 0);
        assert_eq!(state_view(&at_snapshot.host()), expected_view);
        drop(at_snapshot);

        // A snapshot from a different journal may have a valid checksum and
        // the right frame index. The streaming prefix must rewind on mismatch.
        let other_path = dir.join("other.drgspn");
        Spined::create(&other_path, &genesis).unwrap();
        let other = Spined::open_with_snapshot_every(&other_path, 0).unwrap();
        for (seq, amount) in [(0, 6), (1, 7), (2, 11)] {
            let request = vault_credit_request(&controller_sk, &genesis.chain_id, controller, seq, amount);
            assert_eq!(other.handle(&request).unwrap()[0], STATUS_OK);
        }
        other.checkpoint().unwrap();
        drop(other);
        std::fs::copy(snapshot::path_for(&other_path), &snapshot_path).unwrap();
        let rewound = Spined::open_with_snapshot_every(&path, 2).unwrap();
        assert_eq!(rewound.replayed_frames(), 3);
        assert_eq!(state_view(&rewound.host()), expected_view);
        assert_eq!(rewound.journal_head(), expected_head);
        drop(rewound);

        // A corrupt companion is never trusted: the authoritative journal replays from genesis.
        let mut corrupt = std::fs::read(&snapshot_path).unwrap();
        *corrupt.last_mut().unwrap() ^= 1;
        std::fs::write(&snapshot_path, &corrupt).unwrap();
        let full = Spined::open_with_snapshot_every(&path, 2).unwrap();
        assert_eq!(full.replayed_frames(), 3);
        assert_eq!(state_view(&full.host()), expected_view);
        assert_eq!(full.journal_head(), expected_head);
        drop(full);
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn settlement_rpcs_round_trip_and_replay_a_nonempty_checkpoint() {
        use dark_pouw::bonsai_ternary_pouw::IntWeight;
        use dark_pouw::chain::{
            WeightRegistry, mine_block_lpn_cpu_one_pass, miner_pk_digest,
            sign_dpwt_checkpoint,
        };
        use dark_pouw::lpn_pouw::LpnJob;
        use dark_pouw::pouw::{DigestMode, Dims};
        use dark_pouw::vulkan_miner::{Ptq1Weight, TILE};
        use dark_pouw::weight_binding::Ptq1WeightTree;
        use dregg_id::ed448::{Ed448SigningKey, SECRET_KEY_LEN};
        use dsig_mldsa::{MlDsaLevel, ml_dsa_keygen_from_seed};

        use crate::co_receipt::{
            assemble_batch_co_receipts, assemble_co_receipt_turn, four_party_ring_edges,
        };
        use crate::layerless_spine::{
            EnvelopeBucket, NftBatchProof, PermutedBatchMember, PermutedRawLeg, TurnEnvelope,
            TurnProof, output_nf, prove_permuted_conservation_k4_batch,
        };

        let (k, n) = (256usize, 128usize);
        let mut seed = 0xCAFEu64;
        let mut next = || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) as u32
        };
        let codes: Vec<i8> = (0..n * k).map(|_| (next() % 3) as i8 - 1).collect();
        let scales = vec![0.01f32; n * k / TILE];
        let int_weight = IntWeight::from_ternary("spined_settlement_test", &codes, &scales, n, k, 10);
        let ptq = Ptq1Weight::from_int_weight(&int_weight.w, k, n).unwrap();
        let weight_tree = Ptq1WeightTree::commit(&ptq);
        let dims = Dims { m: 16, k, n, r: TILE };
        let a_pad: Vec<u32> = (0..dims.m * k)
            .map(|i| ((i as u64 * 1_000_003 + 19) % dark_pouw::lpn_mask::P31) as u32)
            .collect();
        let job = LpnJob::commit_raw(a_pad, 16, dims, weight_tree.record.root);
        let registry = WeightRegistry::commit(vec![weight_tree.record.clone()]);
        let registry_proof = registry.proof_for(&weight_tree.record).unwrap();
        let signing_key = Ed448SigningKey::from_seed([0x11; SECRET_KEY_LEN]);
        let miner_pk = *signing_key.verifying_key().as_bytes();
        let miner_id = miner_pk_digest(&miner_pk);
        let pq = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[0x11; 32]);

        let mut genesis = SpinedGenesis::new([0x5A; 32], 10);
        genesis.weight_registry_root = registry.root();
        genesis.genesis_workers = vec![SpinedGenesisWorker {
            miner_pk,
            mldsa44_pk: pq.0.clone(),
            bond: 200,
        }];
        genesis.min_bond = 100;
        genesis.genesis_time_ms = 1_000;
        genesis.nft_depth = 6;
        genesis.tct_log2_capacity = 8;
        assert_eq!(SpinedGenesis::from_bytes(&genesis.to_bytes()).unwrap(), genesis);

        let dir = std::env::temp_dir().join(format!("panzk-spined-settlement-test-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("state.drgspn");
        let _ = std::fs::remove_file(&path);
        Spined::create(&path, &genesis).unwrap();
        let initial_host = genesis.build_host().unwrap();

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let server_path = path.clone();
        let server = std::thread::spawn(move || {
            let spined = Spined::open(&server_path).unwrap();
            let (stream, _) = listener.accept().unwrap();
            spined.serve_connection(stream, &AtomicBool::new(false)).unwrap();
        });
        let mut client = SpineRpcClient::connect(addr).unwrap();

        let (edges, clearing) = four_party_ring_edges(
            7,
            None,
            BinZkProfile::Standard128,
            |tag| crate::bushel_host::digest50(b"spined.test.commit", &[&[tag]]),
        );
        let single_edges = four_party_ring_edges(
            1,
            Some(2),
            BinZkProfile::Standard128,
            |tag| crate::bushel_host::digest50(b"spined.test.single", &[&[tag]]),
        )
        .0;
        let single_env: TurnEnvelope = assemble_co_receipt_turn(
            single_edges[0].co_receipt.clone(),
            single_edges[0].fill.clone(),
            [0xAA; 50],
            1,
            0,
            0,
            50,
            [0x51; 32],
        )
        .unwrap();
        let TurnProof::CoReceipt(single) = single_env.proof else {
            panic!("expected co-receipt");
        };
        let single_wire = single.to_wire_bytes();
        assert_eq!(AssembledCoReceipt::from_wire_bytes(&single_wire).unwrap(), *single);
        let mut trailing = single_wire.clone();
        trailing.push(0);
        assert!(AssembledCoReceipt::from_wire_bytes(&trailing).is_err());
        assert!(client.accept_co_receipt(&single).unwrap().accepted());
        // Tooth H-2: Replaying the ordinary co-receipt through DaemonHost MUST be rejected!
        assert!(client.accept_co_receipt(&single).is_err());
        // Tooth H-1: Corrupted conservation proof on co-receipt through DaemonHost MUST be rejected!
        let mut bad_cons = (*single).clone();
        bad_cons.conservation.fee ^= 1;
        assert!(client.accept_co_receipt(&bad_cons).is_err());

        let batch_env: TurnEnvelope = assemble_batch_co_receipts(
            edges,
            clearing,
            [0xAA; 50],
            1,
            0,
            0,
            [0x52; 32],
        )
        .unwrap();
        let TurnProof::BatchCoReceipt(batch) = batch_env.proof else {
            panic!("expected batch co-receipt");
        };
        let batch_wire = batch.to_wire_bytes();
        assert_eq!(BatchCoReceipt::from_wire_bytes(&batch_wire).unwrap(), *batch);
        let mut trailing = batch_wire.clone();
        trailing.push(0);
        assert!(BatchCoReceipt::from_wire_bytes(&trailing).is_err());
        assert!(client.accept_batch_co_receipt(&batch).unwrap().accepted());
        let after_receipts = client.query_state().unwrap();
        assert_eq!(after_receipts.bushel_log_len, 5);

        let anchor = initial_host.state().tct_root;
        let era_idx = 1;
        let fee = initial_host.current_fee(EnvelopeBucket::Small);
        let nfs = vec![output_nf(&[0x31; 50], &[0x32; 50], 0), output_nf(&[0x31; 50], &[0x32; 50], 1)];
        let cms = vec![[0x41; 50], [0x42; 50]];
        let legs = [
            PermutedRawLeg { asset: 0, amount: 50, is_output: false },
            PermutedRawLeg { asset: 0, amount: 40, is_output: true },
            PermutedRawLeg { asset: 9, amount: 100, is_output: false },
            PermutedRawLeg { asset: 9, amount: 100, is_output: true },
            PermutedRawLeg { asset: 7, amount: 0, is_output: false },
            PermutedRawLeg { asset: 7, amount: 0, is_output: true },
            PermutedRawLeg { asset: 8, amount: 0, is_output: false },
            PermutedRawLeg { asset: 8, amount: 0, is_output: true },
        ];
        let members = [PermutedBatchMember {
            anchor_tct_root: anchor,
            era_idx,
            bucket: EnvelopeBucket::Small,
            nfs: &nfs,
            cms: &cms,
            expiry_era: None,
            target: [0, 0, fee],
            unsorted_legs: legs,
        }];
        let shared_proof = prove_permuted_conservation_k4_batch(
            &members,
            BinZkProfile::Standard128,
            [0x53; 32],
        )
        .unwrap();
        let turn = TurnEnvelope {
            nfs: nfs.clone(),
            cms: cms.clone(),
            era_idx,
            bucket: EnvelopeBucket::Small,
            expiry_era: None,
            proof: TurnProof::PureHashSlabBatch(Box::new(members[0].claim())),
        };
        let nft_proof = initial_host.prepare_nft_witness(std::slice::from_ref(&turn)).unwrap();
        let post_nft_root = match &nft_proof {
            NftBatchProof::MerkleWitness(w) => w.post_root,
            _ => panic!("expected MerkleWitness"),
        };
        let payload_digest = job.a_root();
        let template = initial_host
            .template_for(&miner_id, Some((101, payload_digest)), std::slice::from_ref(&turn), &[])
            .unwrap();
        assert_eq!(
            initial_host.block_content(std::slice::from_ref(&turn), &[]).unwrap().1,
            post_nft_root,
            "the template binds the nullifier root the witness reaches"
        );
        let mined = mine_block_lpn_cpu_one_pass(
            &template,
            1_500,
            &job,
            &ptq,
            &int_weight.w,
            &weight_tree,
            DigestMode::TurboShake256,
        )
        .unwrap();
        let dpwt = sign_dpwt_checkpoint(
            &genesis.chain_id,
            dark_pouw::chain::DpwtTicketKind::UsefulBounty {
                job_id: 101,
                payload_digest,
                miner_pk,
            },
            dark_pouw::chain::DpwtProofPayload::LpnM31 {
                block: mined.block,
                dims,
                dm: DigestMode::TurboShake256,
            },
            weight_tree.record.clone(),
            registry_proof,
            &signing_key,
            &pq.1,
            &pq.0,
        )
        .unwrap();
        let block = CheckpointBlock {
            turns: vec![turn],
            nft_proof,
            mortal_proofs: Vec::new(),
            ephemeral_links: Vec::new(),
            dpwt,
            now_ms: 2_000,
        };
        let block_wire = block.to_wire_bytes();
        let decoded_block = CheckpointBlock::from_wire_bytes(&block_wire).unwrap();
        assert_eq!(decoded_block.to_wire_bytes(), block_wire);
        let mut trailing = block_wire.clone();
        trailing.push(0);
        assert!(CheckpointBlock::from_wire_bytes(&trailing).is_err());
        let applied = client.apply_checkpoint_block_batched(&block, &shared_proof).unwrap();
        assert_eq!(applied.height, 1);
        assert_eq!(applied.nullifiers_inserted, 2);
        assert_eq!(applied.commitments_appended, 2);
        assert_eq!(applied.proofs.batched_turns, 1);
        let after = client.query_state().unwrap();
        assert_eq!(after.height, 1);
        assert_eq!(after.nft_next_free, 3);
        assert_eq!(after.bushel_log_head, after_receipts.bushel_log_head);
        let peaks = client.mmr_peaks().unwrap();
        assert_eq!(peaks.0, 2);
        drop(client);
        server.join().unwrap();

        let reopened = Spined::open(&path).unwrap();
        assert_eq!(state_view(&reopened.host()), after);
        assert_eq!(reopened.host().tct().peaks(), peaks.1.as_slice());
        assert_eq!(reopened.host().tct(), &crate::mmr::MmrPeaks::from_leaves(&cms));
        for nf in &nfs {
            assert!(reopened.host().nft_tree().contains_nullifier(nf));
        }
        drop(reopened);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
