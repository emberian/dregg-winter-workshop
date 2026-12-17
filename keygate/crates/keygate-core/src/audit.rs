//! The audit log: append-only JSON lines in a `0600` file, each one
//! `fdatasync`ed before `append` returns.
//!
//! The broker appends `Begin` *before* any upstream I/O and refuses the call
//! if that append fails, so there is no upstream effect without a durable
//! record of who caused it. Records of what happened afterwards, whose
//! outcome the journal already holds durably, go through `append_trailing`:
//! written at once and made durable by the next `append`'s `fdatasync` (or
//! when the writer is dropped), so they never hold up a reply.
//!
//! With a [`BrokerIdentity`] attached, every record ends in a `receipt`
//! field: the hex of a [`BrokerEd448Receipt`] over the record's bytes up to
//! that field, chained to the previous record's receipt. Reopening checks
//! the whole chain's digests and links and the newest signature;
//! [`verify_receipts`] checks every signature against the broker's
//! published descriptor.

use crate::journal::{ErrorClass, StreamSummary, TicketId};
use crate::receipt::{
    agent_subject, record_digest, BrokerEd448Receipt, BrokerIdentity, ReceiptBody, ReceiptError,
    ReceiptKind,
};
use crate::Namespace;
use dregg_id::node::NodeDescriptor;
use serde::Serialize;
use std::fs::{File, OpenOptions};
use std::io::{self, BufRead, BufReader, Read, Seek, SeekFrom, Write};
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

#[derive(Debug, Serialize)]
#[serde(tag = "event", rename_all = "snake_case")]
pub enum AuditEvent<'a> {
    /// About to transmit an upstream request.
    Begin {
        ticket: TicketId,
        seat: &'a str,
        uid: Option<u32>,
        namespace: Namespace,
        row: &'a str,
        method: &'a str,
        path: &'a str,
        stream: bool,
        generation: u64,
        request_digest: String,
        request_bytes: usize,
    },
    /// A buffered exchange finished.
    End {
        ticket: TicketId,
        status: u16,
        bytes: u64,
        withheld: bool,
    },
    /// A stream closed.
    StreamEnd {
        ticket: TicketId,
        summary: &'a StreamSummary,
    },
    /// An exchange ended without a usable reply. `error_class` is set when
    /// the HTTP client reported a transport failure.
    Failed {
        ticket: TicketId,
        reason: &'a str,
        #[serde(skip_serializing_if = "Option::is_none")]
        error_class: Option<ErrorClass>,
    },
    /// About to release a row's credential into one witnessed tool call
    /// (`dregg_toolcall`): the agent principal, the capability's digest, the
    /// digest of the call's authorization (`CallAuth::digest`, which the
    /// notary's statement context commits to), and the context itself.
    ToolCall {
        agent: &'a str,
        row: &'a str,
        capability: &'a str,
        auth: &'a str,
        context: &'a str,
        generation: u64,
        request_bytes: usize,
    },
    /// A tool call ended: its record's digest (`CallRecord::digest`), with the
    /// witnessed statement's digest, or the refusal's clause code.
    ToolCallEnd {
        agent: &'a str,
        record: &'a str,
        #[serde(skip_serializing_if = "Option::is_none")]
        statement: Option<&'a str>,
        #[serde(skip_serializing_if = "Option::is_none")]
        clause: Option<u8>,
        #[serde(skip_serializing_if = "Option::is_none")]
        failed: Option<&'a str>,
    },
    /// Operator action (`set`, `revoke`, `mint`, `revoke-seat`).
    Admin {
        action: &'a str,
        uid: Option<u32>,
        namespace: Option<Namespace>,
        target: &'a str,
        detail: &'a str,
    },
}

/// `Admin` actions that record an agent's signing or PayWord tick-release request being admitted.
pub const ACTION_SOLANA_VAULT_SIGN: &str = "solana_vault_sign";
pub const ACTION_TAB_TICK_RELEASE: &str = "tab_tick_release";

fn uid_bytes(uid: Option<u32>) -> Vec<u8> {
    uid.map(|u| u.to_le_bytes().to_vec()).unwrap_or_default()
}

impl AuditEvent<'_> {
    /// `Begin` and the vault signing and `DRGTAB01` tick-release records are admissions of
    /// an agent's effect; every other record is an audit record.
    pub fn receipt_kind(&self) -> ReceiptKind {
        match self {
            AuditEvent::Begin { .. } | AuditEvent::ToolCall { .. } => ReceiptKind::Admission,
            AuditEvent::Admin { action, .. }
                if *action == ACTION_SOLANA_VAULT_SIGN || *action == ACTION_TAB_TICK_RELEASE =>
            {
                ReceiptKind::Admission
            }
            _ => ReceiptKind::Audit,
        }
    }

    /// The receipt's `agent` field: who the record is about. `Begin` names
    /// the seat and peer uid, outcomes name the ticket their `Begin`
    /// opened, and `Admin` records name the peer uid that asked.
    pub fn receipt_agent(&self) -> [u8; 32] {
        match self {
            AuditEvent::Begin { seat, uid, .. } => {
                agent_subject(&[b"seat", seat.as_bytes(), &uid_bytes(*uid)])
            }
            AuditEvent::End { ticket, .. }
            | AuditEvent::StreamEnd { ticket, .. }
            | AuditEvent::Failed { ticket, .. } => {
                agent_subject(&[b"ticket", ticket.to_string().as_bytes()])
            }
            AuditEvent::Admin { uid, .. } => agent_subject(&[b"uid", &uid_bytes(*uid)]),
            AuditEvent::ToolCall { agent, .. } | AuditEvent::ToolCallEnd { agent, .. } => {
                agent_subject(&[b"principal", agent.as_bytes()])
            }
        }
    }
}

/// `,"receipt":"<hex>"}`: how a signed record ends.
const RECEIPT_FIELD: &[u8] = b",\"receipt\":\"";
const RECEIPT_SUFFIX_LEN: usize = RECEIPT_FIELD.len() + BrokerEd448Receipt::HEX_LEN + 2;

/// Split a signed record (without its newline) into the bytes its receipt
/// signs (the record up to the field, closed with `}`) and the receipt.
fn split_receipt(line: &[u8]) -> Result<(Vec<u8>, BrokerEd448Receipt), String> {
    let malformed = || "malformed receipt field".to_owned();
    if line.len() < RECEIPT_SUFFIX_LEN + 1 || !line.ends_with(b"\"}") {
        return Err(malformed());
    }
    let start = line.len() - RECEIPT_SUFFIX_LEN;
    let field_end = start + RECEIPT_FIELD.len();
    if &line[start..field_end] != RECEIPT_FIELD {
        return Err(malformed());
    }
    let hex = std::str::from_utf8(&line[field_end..line.len() - 2]).map_err(|_| malformed())?;
    let receipt = BrokerEd448Receipt::from_hex(hex).map_err(|e| e.to_string())?;
    let mut signed = line[..start].to_vec();
    signed.push(b'}');
    Ok((signed, receipt))
}

/// Walks the receipt chain of an audit log: digests, sequence numbers,
/// links and a single operator. Signatures are the caller's business.
#[derive(Default)]
struct ChainWalk {
    last: Option<BrokerEd448Receipt>,
    unsigned_prefix: u64,
    admissions: u64,
    signed: u64,
}

impl ChainWalk {
    /// `line` excludes the newline; `record` is its parsed JSON.
    fn step(
        &mut self,
        line: &[u8],
        record: &serde_json::Value,
    ) -> Result<Option<BrokerEd448Receipt>, String> {
        if record.get("receipt").is_none() {
            if self.last.is_some() {
                return Err("unsigned record after the receipt chain began".to_owned());
            }
            self.unsigned_prefix += 1;
            return Ok(None);
        }
        let (signed, receipt) = split_receipt(line)?;
        let body = &receipt.body;
        if body.digest != record_digest(&signed) {
            return Err("receipt does not match its record".to_owned());
        }
        if Some(body.ts_unix_ms) != record.get("ts_unix_ms").and_then(|v| v.as_u64()) {
            return Err("receipt time does not match its record".to_owned());
        }
        let (seq, prev) = match &self.last {
            Some(p) => {
                if p.body.operator_id != body.operator_id {
                    return Err("receipt chain changes broker operator".to_owned());
                }
                let seq = p
                    .body
                    .seq
                    .checked_add(1)
                    .ok_or("receipt sequence overflow")?;
                (seq, p.chain_hash())
            }
            None => (0, [0u8; 32]),
        };
        if body.seq != seq || body.prev != prev {
            return Err(format!(
                "receipt chain broken at sequence {} (expected {seq})",
                body.seq
            ));
        }
        if body.kind == ReceiptKind::Admission {
            self.admissions += 1;
        }
        self.signed += 1;
        self.last = Some(receipt);
        Ok(Some(receipt))
    }
}

/// What [`verify_receipts`] found.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReceiptLogSummary {
    /// Records written before receipts were enabled (a log never mixes the
    /// two after its first receipt).
    pub unsigned_prefix: u64,
    pub signed: u64,
    pub admissions: u64,
    /// The newest receipt, which an auditor can pin to detect truncation.
    pub head: Option<BrokerEd448Receipt>,
}

#[derive(Debug, thiserror::Error)]
pub enum ReceiptLogError {
    #[error("audit record {line}: {why}")]
    Chain { line: u64, why: String },
    #[error("audit record {line}: {err}")]
    Receipt { line: u64, err: ReceiptError },
    #[error("broker descriptor: {0}")]
    Descriptor(ReceiptError),
}

/// Verify every receipt in the contents of an `audit.log` against the
/// broker's descriptor: the descriptor's self-signature and `OperatorId`,
/// each record's digest, the chain's sequence and links, and each Ed448
/// signature. A torn final record (no newline) is ignored, as on reopen.
pub fn verify_receipts(
    log: &[u8],
    broker: &NodeDescriptor,
) -> Result<ReceiptLogSummary, ReceiptLogError> {
    broker
        .verify_descriptor()
        .map_err(|e| ReceiptLogError::Descriptor(ReceiptError::Descriptor(e)))?;
    let mut walk = ChainWalk::default();
    for (i, line) in log.split_inclusive(|b| *b == b'\n').enumerate() {
        let n = i as u64 + 1;
        let Some(line) = line.strip_suffix(b"\n") else {
            break;
        };
        let record: serde_json::Value =
            serde_json::from_slice(line).map_err(|e| ReceiptLogError::Chain {
                line: n,
                why: e.to_string(),
            })?;
        let receipt = walk
            .step(line, &record)
            .map_err(|why| ReceiptLogError::Chain { line: n, why })?;
        if let Some(receipt) = receipt {
            receipt
                .verify_with_verified_descriptor(broker)
                .map_err(|err| ReceiptLogError::Receipt { line: n, err })?;
        }
    }
    Ok(ReceiptLogSummary {
        unsigned_prefix: walk.unsigned_prefix,
        signed: walk.signed,
        admissions: walk.admissions,
        head: walk.last,
    })
}

#[derive(Serialize)]
struct Line<'a> {
    ts_unix_ms: u64,
    #[serde(flatten)]
    event: &'a AuditEvent<'a>,
}

pub struct AuditLog {
    inner: Mutex<Inner>,
}

/// Maximum serialized audit record, including its trailing newline. Bounds
/// recovery memory as well; larger records are refused before modifying disk.
const MAX_RECORD_BYTES: usize = 128 << 10;

struct Inner {
    file: File,
    /// File length after the last complete write.
    good_len: u64,
    /// Set when rollback or `fdatasync` leaves durability uncertain.
    poisoned: Option<String>,
    faults: Option<Arc<AuditFaults>>,
    /// Records written by `append_trailing` since the last `fdatasync`.
    trailing: bool,
    /// Signs each record when attached.
    identity: Option<BrokerIdentity>,
    /// The newest receipt on disk. Once there is one, unsigned appends are
    /// refused: they would break the chain.
    chain: Option<BrokerEd448Receipt>,
}

/// Fault injection for the audit log's storage calls (tests only).
#[doc(hidden)]
#[derive(Debug)]
pub struct AuditFaults {
    /// Write only this many bytes of the next record, then fail with
    /// `ENOSPC`. One-shot; `u64::MAX` means off.
    pub short_write_after: AtomicU64,
    pub fail_sync: AtomicBool,
    pub fail_truncate: AtomicBool,
    /// Counts the `fdatasync`s appends issue.
    pub syncs: AtomicU64,
}

impl Default for AuditFaults {
    fn default() -> Self {
        AuditFaults {
            short_write_after: AtomicU64::new(u64::MAX),
            fail_sync: AtomicBool::new(false),
            fail_truncate: AtomicBool::new(false),
            syncs: AtomicU64::new(0),
        }
    }
}

fn injected(what: &str) -> io::Error {
    io::Error::other(format!("injected audit {what} failure"))
}

fn truncate_file(file: &File, len: u64, faults: Option<&AuditFaults>) -> io::Result<()> {
    if faults.is_some_and(|f| f.fail_truncate.load(Ordering::SeqCst)) {
        return Err(injected("ftruncate"));
    }
    file.set_len(len)
}

fn sync_all_file(file: &File, faults: Option<&AuditFaults>) -> io::Result<()> {
    if faults.is_some_and(|f| f.fail_sync.load(Ordering::SeqCst)) {
        return Err(injected("fsync"));
    }
    file.sync_all()
}

/// Validate complete records from byte 0, truncate an unterminated final
/// record (crash mid-append), and sync before allowing new effects. A
/// newline-terminated malformed line is corruption, including at EOF: never
/// silently discard a complete record.
fn recover(
    file: &mut File,
    faults: Option<&AuditFaults>,
) -> io::Result<(u64, Option<BrokerEd448Receipt>)> {
    file.seek(SeekFrom::Start(0))?;
    let mut good_len = 0u64;
    let mut truncated = false;
    let mut walk = ChainWalk::default();
    {
        let mut reader = BufReader::new(&mut *file);
        let mut line = Vec::new();
        loop {
            line.clear();
            let n = (&mut reader)
                .take((MAX_RECORD_BYTES + 1) as u64)
                .read_until(b'\n', &mut line)?;
            if n == 0 {
                break;
            }
            if n > MAX_RECORD_BYTES {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "audit record exceeds recovery size bound",
                ));
            }
            if line.last() != Some(&b'\n') {
                truncated = true;
                break;
            }
            let record: serde_json::Value = serde_json::from_slice(&line).map_err(|e| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("corrupt audit record at byte {good_len}: {e}"),
                )
            })?;
            let valid_envelope = record.is_object()
                && record.get("event").and_then(|v| v.as_str()).is_some()
                && record.get("ts_unix_ms").and_then(|v| v.as_u64()).is_some();
            if !valid_envelope {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("invalid audit envelope at byte {good_len}"),
                ));
            }
            walk.step(&line[..n - 1], &record).map_err(|why| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("audit receipt chain at byte {good_len}: {why}"),
                )
            })?;
            good_len += n as u64;
        }
    }
    if truncated {
        truncate_file(file, good_len, faults)?;
    }
    // Persist any tail truncation and resolve any prior unsynced tail before
    // acknowledging new audit-before-effect appends.
    sync_all_file(file, faults)?;
    file.seek(SeekFrom::Start(good_len))?;
    Ok((good_len, walk.last))
}

impl AuditLog {
    /// Open (creating `0600`) for readable append, recover any crash-torn
    /// tail, and sync both the file and its parent directory entry. An
    /// existing log readable by group or other is refused.
    pub fn open(path: &Path) -> io::Result<Self> {
        AuditLog::open_with_faults(path, None)
    }

    #[doc(hidden)]
    pub fn open_with_faults(path: &Path, faults: Option<Arc<AuditFaults>>) -> io::Result<Self> {
        let mut file = OpenOptions::new()
            .read(true)
            .append(true)
            .create(true)
            .mode(0o600)
            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
            .open(path)?;
        crate::seal::require_regular(path, &file)?;
        let mode = file.metadata()?.mode() & 0o777;
        if mode & 0o077 != 0 {
            return Err(io::Error::new(
                io::ErrorKind::PermissionDenied,
                format!(
                    "{}: mode {mode:o} is accessible to group/other; expected 0600",
                    path.display()
                ),
            ));
        }
        let (good_len, chain) = recover(&mut file, faults.as_deref())?;
        // File fsync alone does not persist a newly created directory entry.
        // Sync unconditionally in case an earlier creator died before doing so.
        crate::seal::sync_parent(path)?;
        Ok(AuditLog {
            inner: Mutex::new(Inner {
                file,
                good_len,
                poisoned: None,
                faults,
                trailing: false,
                identity: None,
                chain,
            }),
        })
    }

    /// Adopt an already-open descriptor. Recovery failures poison this writer
    /// so subsequent appends fail closed; also used by deliberately failing
    /// read-only test descriptors.
    pub fn from_file(mut file: File) -> Self {
        let recovered = crate::seal::require_regular(Path::new("audit descriptor"), &file)
            .and_then(|()| recover(&mut file, None));
        let (good_len, chain, poisoned) = match recovered {
            Ok((len, chain)) => (len, chain, None),
            Err(e) => (
                0,
                None,
                Some(format!("audit descriptor recovery failed: {e}")),
            ),
        };
        AuditLog {
            inner: Mutex::new(Inner {
                file,
                good_len,
                poisoned,
                faults: None,
                trailing: false,
                identity: None,
                chain,
            }),
        }
    }

    /// Sign every later record with `identity`, continuing the chain on
    /// disk. Refused if the newest receipt on disk does not verify under
    /// this identity: the log belongs to another broker or was altered.
    pub fn attach_receipts(&self, identity: BrokerIdentity) -> io::Result<()> {
        let mut inner = self
            .inner
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        if let Some(head) = &inner.chain {
            head.verify(identity.descriptor()).map_err(|e| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("audit receipt chain head does not verify under this broker: {e}"),
                )
            })?;
        }
        inner.identity = Some(identity);
        Ok(())
    }

    /// The newest receipt written or recovered, if any.
    pub fn receipt_head(&self) -> Option<BrokerEd448Receipt> {
        self.inner
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
            .chain
    }

    /// Why appends are being refused, if this writer is poisoned.
    pub fn poisoned(&self) -> Option<String> {
        self.inner
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
            .poisoned
            .clone()
    }

    /// Append one event and force it to stable storage. Failed writes are
    /// rolled back and synced; an uncertain rollback or failed `fdatasync`
    /// poisons all subsequent appends until reopen.
    pub fn append(&self, event: &AuditEvent<'_>) -> io::Result<()> {
        self.write_record(event, true)
    }

    /// Append one event after the fact without waiting for stable storage:
    /// the next `append` syncs it along with its own record. A failed write
    /// is rolled back exactly as in `append`.
    pub fn append_trailing(&self, event: &AuditEvent<'_>) -> io::Result<()> {
        let outcome = matches!(
            event,
            AuditEvent::End { .. } | AuditEvent::Failed { .. } | AuditEvent::StreamEnd { .. }
        );
        self.write_record(event, !outcome)
    }

    fn write_record(&self, event: &AuditEvent<'_>, sync: bool) -> io::Result<()> {
        let ts_unix_ms = crate::unix_time_ms().map_err(io::Error::other)?;
        let mut line = serde_json::to_vec(&Line { ts_unix_ms, event })?;
        if line.len() + RECEIPT_SUFFIX_LEN + 1 > MAX_RECORD_BYTES {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "audit record exceeds size bound",
            ));
        }
        let mut inner = self
            .inner
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        if let Some(why) = &inner.poisoned {
            return Err(io::Error::other(format!(
                "audit log is poisoned and refuses appends until restart: {why}"
            )));
        }
        // Sequence numbers and links are assigned under the lock, so the
        // chain follows file order.
        let receipt = match &inner.identity {
            Some(identity) => {
                let (seq, prev) = match &inner.chain {
                    Some(p) => (
                        p.body
                            .seq
                            .checked_add(1)
                            .ok_or_else(|| io::Error::other("audit receipt sequence exhausted"))?,
                        p.chain_hash(),
                    ),
                    None => (0, [0u8; 32]),
                };
                let receipt = identity.sign(ReceiptBody {
                    kind: event.receipt_kind(),
                    operator_id: identity.operator_id(),
                    agent: event.receipt_agent(),
                    digest: record_digest(&line),
                    seq,
                    ts_unix_ms,
                    prev,
                });
                debug_assert_eq!(line.last(), Some(&b'}'));
                line.pop();
                line.extend_from_slice(RECEIPT_FIELD);
                line.extend_from_slice(receipt.to_hex().as_bytes());
                line.extend_from_slice(b"\"}");
                Some(receipt)
            }
            None if inner.chain.is_some() => {
                return Err(io::Error::other(
                    "audit log carries broker receipts; an unsigned record would break the chain",
                ));
            }
            None => None,
        };
        line.push(b'\n');
        if let Err(e) = inner.write(&line) {
            // Do not leave half a line for the next event to be glued to; if
            // rollback cannot be guaranteed, poison the writer.
            if let Err(cut) = inner.rollback() {
                inner.poison(format!(
                    "append failed ({e}) and the partial record could not be removed ({cut})"
                ));
            }
            return Err(e);
        }
        if sync {
            if let Err(e) = inner.sync() {
                inner.poison(format!("fdatasync failed: {e}"));
                return Err(e);
            }
            inner.trailing = false;
        } else {
            inner.trailing = true;
        }
        inner.good_len += line.len() as u64;
        if receipt.is_some() {
            inner.chain = receipt;
        }
        Ok(())
    }
}

impl Drop for Inner {
    fn drop(&mut self) {
        if self.trailing && self.poisoned.is_none() {
            if let Err(e) = self.sync() {
                eprintln!("keygate: audit log could not sync its trailing records: {e}");
            }
        }
    }
}

impl Inner {
    fn poison(&mut self, why: String) {
        eprintln!("keygate: audit log poisoned: {why}");
        self.poisoned.get_or_insert(why);
    }

    fn write(&mut self, line: &[u8]) -> io::Result<()> {
        if let Some(faults) = &self.faults {
            let cut = faults.short_write_after.swap(u64::MAX, Ordering::SeqCst);
            if cut != u64::MAX {
                let cut = (cut as usize).min(line.len());
                self.file.write_all(&line[..cut])?;
                return Err(io::Error::from_raw_os_error(libc::ENOSPC));
            }
        }
        self.file.write_all(line)
    }

    fn sync(&self) -> io::Result<()> {
        if let Some(faults) = &self.faults {
            if faults.fail_sync.load(Ordering::SeqCst) {
                return Err(injected("fdatasync"));
            }
            faults.syncs.fetch_add(1, Ordering::SeqCst);
        }
        self.file.sync_data()
    }

    fn rollback(&mut self) -> io::Result<()> {
        truncate_file(&self.file, self.good_len, self.faults.as_deref())?;
        self.sync()?;
        self.file.seek(SeekFrom::Start(self.good_len))?;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// #tooth: a trailing record costs no `fdatasync` of its own; the next
    /// `append` makes it durable. Sync in `append_trailing` and the count
    /// after the two records is 2.
    #[test]
    fn tooth_trailing_record_rides_the_next_sync() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("audit.log");
        let faults = Arc::new(AuditFaults::default());
        let log = AuditLog::open_with_faults(&path, Some(faults.clone())).unwrap();
        let synced = faults.syncs.load(Ordering::SeqCst);
        let end = AuditEvent::End {
            ticket: TicketId::from_bytes([2; 16]),
            status: 200,
            bytes: 3,
            withheld: false,
        };
        log.append_trailing(&end).unwrap();
        assert_eq!(faults.syncs.load(Ordering::SeqCst), synced);
        assert!(
            std::fs::read_to_string(&path)
                .unwrap()
                .contains(r#""event":"end""#),
            "readable at once"
        );
        log.append(&AuditEvent::Failed {
            ticket: TicketId::from_bytes([3; 16]),
            reason: "x",
            error_class: None,
        })
        .unwrap();
        assert_eq!(faults.syncs.load(Ordering::SeqCst), synced + 1);
        log.append_trailing(&end).unwrap();
        drop(log);
        assert_eq!(
            faults.syncs.load(Ordering::SeqCst),
            synced + 2,
            "dropping the writer syncs what trails"
        );
        assert_eq!(std::fs::read_to_string(&path).unwrap().lines().count(), 3);
    }

    #[test]
    fn appends_durable_lines_at_0600() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("audit.log");
        let log = AuditLog::open(&path).unwrap();
        log.append(&AuditEvent::Admin {
            action: "set",
            uid: Some(1),
            namespace: Some(Namespace::Service),
            target: "gh",
            detail: "",
        })
        .unwrap();
        log.append(&AuditEvent::Failed {
            ticket: TicketId::from_bytes([1; 16]),
            reason: "x",
            error_class: None,
        })
        .unwrap();
        drop(log);
        let text = std::fs::read_to_string(&path).unwrap();
        let lines: Vec<serde_json::Value> = text
            .lines()
            .map(|l| serde_json::from_str(l).unwrap())
            .collect();
        assert_eq!(lines.len(), 2);
        assert_eq!(lines[0]["event"], "admin");
        assert_eq!(lines[1]["ticket"], "01010101010101010101010101010101");
        assert!(lines[0]["ts_unix_ms"].as_u64().unwrap() > 0);
        assert_eq!(std::fs::metadata(&path).unwrap().mode() & 0o777, 0o600);

        // Reopening appends; it never truncates.
        AuditLog::open(&path)
            .unwrap()
            .append(&AuditEvent::Failed {
                ticket: TicketId::from_bytes([2; 16]),
                reason: "y",
                error_class: None,
            })
            .unwrap();
        assert_eq!(std::fs::read_to_string(&path).unwrap().lines().count(), 3);
    }

    #[test]
    fn read_only_descriptor_fails_append() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("audit.log");
        drop(AuditLog::open(&path).unwrap());
        let log = AuditLog::from_file(File::open(&path).unwrap());
        assert!(log
            .append(&AuditEvent::Failed {
                ticket: TicketId::from_bytes([0; 16]),
                reason: "x",
                error_class: None,
            })
            .is_err());
    }

    #[test]
    fn loose_mode_is_refused() {
        use std::os::unix::fs::PermissionsExt;
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("audit.log");
        drop(AuditLog::open(&path).unwrap());
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o640)).unwrap();
        assert!(AuditLog::open(&path).is_err());
    }

    /// #tooth: opening an audit symlink cannot append into its target.
    #[test]
    fn tooth_audit_refuses_symlinks() {
        let dir = tempfile::tempdir().unwrap();
        let target = dir.path().join("target");
        drop(AuditLog::open(&target).unwrap());
        let link = dir.path().join("audit.log");
        std::os::unix::fs::symlink(&target, &link).unwrap();
        assert!(AuditLog::open(&link).is_err());
        assert!(std::fs::read(&target).unwrap().is_empty());
    }

    /// #tooth (K-A4, K-A6): reopen truncates and syncs an unterminated crash
    /// tail so the next `Begin` starts on a clean line; complete malformed
    /// lines (mid-file or at EOF) fail closed; short writes roll back cleanly
    /// unless rollback or `fdatasync` fails, which poisons the writer; and
    /// initial open syncs the parent directory.
    #[test]
    fn tooth_audit_torn_tail_recovery_poisoning_and_parent_sync() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("audit.log");

        // Parent sync is performed on creation and its failure fails open.
        crate::seal::durability_probe::take();
        let log = AuditLog::open(&path).unwrap();
        assert_eq!(
            crate::seal::durability_probe::take(),
            vec![dir.path().to_path_buf()]
        );
        log.append(&AuditEvent::Admin {
            action: "init",
            uid: Some(0),
            namespace: None,
            target: "root",
            detail: "",
        })
        .unwrap();
        drop(log);
        let intact = std::fs::read(&path).unwrap();

        crate::seal::durability_probe::fail_dir(Some(dir.path().to_path_buf()));
        let parent_fail = AuditLog::open(&path);
        crate::seal::durability_probe::fail_dir(None);
        assert!(parent_fail.is_err());

        // Crash mid-append: unterminated tail is truncated before next Begin.
        OpenOptions::new()
            .append(true)
            .open(&path)
            .unwrap()
            .write_all(br#"{"ts_unix_ms":1,"event":"begin","ticket":"torn"#)
            .unwrap();
        let log = AuditLog::open(&path).unwrap();
        assert_eq!(std::fs::read(&path).unwrap(), intact);
        log.append(&AuditEvent::Begin {
            ticket: TicketId::from_bytes([1; 16]),
            seat: "a",
            uid: None,
            namespace: Namespace::Provider,
            row: "llm",
            method: "POST",
            path: "/v1/responses",
            stream: false,
            generation: 1,
            request_digest: "fixture".into(),
            request_bytes: 2,
        })
        .unwrap();
        drop(log);
        let parsed: Vec<serde_json::Value> = std::fs::read_to_string(&path)
            .unwrap()
            .lines()
            .map(|l| serde_json::from_str(l).unwrap())
            .collect();
        assert_eq!(parsed.len(), 2);
        assert_eq!(parsed[1]["event"], "begin");

        // Complete malformed records (mid-file or at EOF) are never silently truncated.
        let two_lines = std::fs::read(&path).unwrap();
        let mut bad_eof = two_lines.clone();
        bad_eof.extend_from_slice(b"not-json\n");
        std::fs::write(&path, &bad_eof).unwrap();
        assert!(AuditLog::open(&path).is_err());
        let mut bad_mid = b"{\"broken\":true}\n".to_vec();
        bad_mid.extend_from_slice(&two_lines);
        std::fs::write(&path, &bad_mid).unwrap();
        assert!(AuditLog::open(&path).is_err());
        std::fs::write(&path, &two_lines).unwrap();

        // Short write rolls back cleanly; unremovable short write or failed sync poisons.
        let faults = Arc::new(AuditFaults::default());
        let log = AuditLog::open_with_faults(&path, Some(faults.clone())).unwrap();
        faults.short_write_after.store(12, Ordering::SeqCst);
        let err = log
            .append(&AuditEvent::Failed {
                ticket: TicketId::from_bytes([2; 16]),
                reason: "short",
                error_class: None,
            })
            .unwrap_err();
        assert_eq!(err.raw_os_error(), Some(libc::ENOSPC));
        assert!(log.poisoned().is_none());
        assert_eq!(std::fs::read(&path).unwrap(), two_lines);

        faults.short_write_after.store(12, Ordering::SeqCst);
        faults.fail_truncate.store(true, Ordering::SeqCst);
        assert!(log
            .append(&AuditEvent::Failed {
                ticket: TicketId::from_bytes([3; 16]),
                reason: "unremovable",
                error_class: None,
            })
            .is_err());
        faults.fail_truncate.store(false, Ordering::SeqCst);
        assert!(log.poisoned().is_some());
        assert!(log
            .append(&AuditEvent::Failed {
                ticket: TicketId::from_bytes([4; 16]),
                reason: "blocked-by-poison",
                error_class: None,
            })
            .is_err());
        drop(log);

        // Reopen cuts the unremoved 12-byte tail; then fdatasync failure poisons too.
        let faults = Arc::new(AuditFaults::default());
        let log = AuditLog::open_with_faults(&path, Some(faults.clone())).unwrap();
        assert_eq!(std::fs::read(&path).unwrap(), two_lines);
        faults.fail_sync.store(true, Ordering::SeqCst);
        assert!(log
            .append(&AuditEvent::Failed {
                ticket: TicketId::from_bytes([5; 16]),
                reason: "unsynced",
                error_class: None,
            })
            .is_err());
        faults.fail_sync.store(false, Ordering::SeqCst);
        assert!(log.poisoned().unwrap().contains("fdatasync"));
        assert!(log
            .append(&AuditEvent::Failed {
                ticket: TicketId::from_bytes([6; 16]),
                reason: "still-poisoned",
                error_class: None,
            })
            .is_err());

        // `from_file` with a non-zero seek offset still validates from byte 0.
        let mut cursor_at_end = OpenOptions::new()
            .read(true)
            .append(true)
            .open(&path)
            .unwrap();
        cursor_at_end.seek(SeekFrom::End(0)).unwrap();
        let adopted = AuditLog::from_file(cursor_at_end);
        assert!(adopted.poisoned().is_none());
    }
    fn identity(n: u8) -> BrokerIdentity {
        BrokerIdentity::from_root(&[n; 32])
    }

    fn admin(target: &str) -> AuditEvent<'_> {
        AuditEvent::Admin {
            action: "set",
            uid: Some(0),
            namespace: Some(Namespace::Service),
            target,
            detail: "",
        }
    }

    fn begin(seat: &str) -> AuditEvent<'_> {
        AuditEvent::Begin {
            ticket: TicketId::from_bytes([9; 16]),
            seat,
            uid: Some(4242),
            namespace: Namespace::Provider,
            row: "llm",
            method: "POST",
            path: "/v1/messages",
            stream: false,
            generation: 1,
            request_digest: "d".into(),
            request_bytes: 2,
        }
    }

    /// #tooth: with an identity attached every record carries a chained
    /// Ed448 receipt; `Begin` is an admission bound to its seat and uid;
    /// reopening continues the chain; a legacy unsigned prefix is allowed.
    #[test]
    fn receipt_chain_signs_records_and_survives_reopen() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("audit.log");
        let log = AuditLog::open(&path).unwrap();
        log.append(&admin("legacy")).unwrap();
        log.attach_receipts(identity(1)).unwrap();
        log.append(&begin("alice")).unwrap();
        log.append_trailing(&AuditEvent::End {
            ticket: TicketId::from_bytes([9; 16]),
            status: 200,
            bytes: 1,
            withheld: false,
        })
        .unwrap();
        drop(log);

        let log = AuditLog::open(&path).unwrap();
        let head = log.receipt_head().unwrap();
        assert_eq!(head.body.seq, 1);
        log.attach_receipts(identity(1)).unwrap();
        log.append(&admin("after-reopen")).unwrap();
        drop(log);

        let bytes = std::fs::read(&path).unwrap();
        let desc = *identity(1).descriptor();
        let summary = verify_receipts(&bytes, &desc).unwrap();
        assert_eq!(summary.unsigned_prefix, 1);
        assert_eq!(summary.signed, 3);
        assert_eq!(summary.admissions, 1);
        assert_eq!(summary.head.unwrap().body.seq, 2);

        let text = String::from_utf8(bytes).unwrap();
        let lines: Vec<&str> = text.lines().collect();
        let rec: serde_json::Value = serde_json::from_str(lines[1]).unwrap();
        assert_eq!(rec["event"], "begin");
        let receipt = BrokerEd448Receipt::from_hex(rec["receipt"].as_str().unwrap()).unwrap();
        assert_eq!(receipt.body.kind, ReceiptKind::Admission);
        assert_eq!(receipt.body.seq, 0);
        assert_eq!(receipt.body.prev, [0; 32]);
        assert_eq!(receipt.body.operator_id, desc.operator_id);
        assert_eq!(
            receipt.body.agent,
            agent_subject(&[b"seat", b"alice", &4242u32.to_le_bytes()])
        );
        receipt.verify(&desc).unwrap();
    }

    /// #tooth: altering any signed record breaks reopen and verification;
    /// a log signed by another broker is refused at attach and by the
    /// verifier; an unsigned append after the chain began is refused.
    #[test]
    fn receipt_chain_rejects_tamper_other_brokers_and_unsigned_appends() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("audit.log");
        let log = AuditLog::open(&path).unwrap();
        log.attach_receipts(identity(1)).unwrap();
        for seat in ["a", "b", "c"] {
            log.append(&begin(seat)).unwrap();
        }
        drop(log);
        let good = std::fs::read(&path).unwrap();
        let desc = *identity(1).descriptor();
        verify_receipts(&good, &desc).unwrap();

        // Another broker's descriptor.
        assert!(matches!(
            verify_receipts(&good, identity(2).descriptor()),
            Err(ReceiptLogError::Receipt {
                err: ReceiptError::OperatorMismatch,
                ..
            })
        ));
        let log = AuditLog::open(&path).unwrap();
        assert!(log.attach_receipts(identity(2)).is_err());
        // Without an identity the signed log takes no unsigned records.
        assert!(log.append(&admin("x")).is_err());
        drop(log);
        assert_eq!(std::fs::read(&path).unwrap(), good);

        // Record content changed (seat "b" -> "x" keeps the length).
        let text = String::from_utf8(good.clone()).unwrap();
        let tampered = text.replacen(r#""seat":"b""#, r#""seat":"x""#, 1);
        assert_ne!(tampered, text);
        std::fs::write(&path, &tampered).unwrap();
        assert!(AuditLog::open(&path).is_err());
        assert!(verify_receipts(tampered.as_bytes(), &desc).is_err());

        // A record deleted from the middle breaks the links.
        let mut lines: Vec<&str> = text.lines().collect();
        lines.remove(1);
        let dropped = lines.join("\n") + "\n";
        std::fs::write(&path, &dropped).unwrap();
        assert!(AuditLog::open(&path).is_err());
        assert!(verify_receipts(dropped.as_bytes(), &desc).is_err());

        // A receipt's signature altered: links and digests still hold (the
        // chain hash is over the whole receipt, so alter the last one), but
        // the signature does not.
        let last = text.lines().last().unwrap();
        let sig_at = last.len() - 3;
        let mut bad_last = last.to_owned();
        let flipped = if &last[sig_at..sig_at + 1] == "0" {
            "1"
        } else {
            "0"
        };
        bad_last.replace_range(sig_at..sig_at + 1, flipped);
        let forged = text.replacen(last, &bad_last, 1);
        assert!(matches!(
            verify_receipts(forged.as_bytes(), &desc),
            Err(ReceiptLogError::Receipt { line: 3, .. })
        ));
        std::fs::write(&path, &forged).unwrap();
        let log = AuditLog::open(&path).unwrap();
        assert!(log.attach_receipts(identity(1)).is_err());
    }
}
