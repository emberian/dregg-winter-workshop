// SPDX-License-Identifier: AGPL-3.0-or-later
//! `signer-daemon`: the operator's signing keys in their own process, reached by the worker over a
//! Unix domain socket.
//!
//! The serving worker (`dreggference-node serve --signer-socket PATH`) parses untrusted HTTP and
//! `DRGBIN01` input and runs GPU work; with this daemon it holds no private key. The daemon holds
//! the operator Solana / Ed25519 key, the `ML-DSA-44` receipt key and the persistent
//! [`WorkerEd448Signer`](crate::worker_ed448::WorkerEd448Signer) with its crash-persistent
//! anti-equivocation journal, so the journal's decisions (burning a `(channel, matrix_idx, seq)`
//! commitment slot, refusing a second body for it) are made where the key is.
//!
//! # Socket
//!
//! The socket is bound under a private staging name, given mode `0600`, and renamed into place. Its
//! directory must be owned by the daemon's user (or root) and writable by nobody else. A lock file
//! `<socket>.lock` is held exclusively for the daemon's lifetime: a socket already at the path is
//! replaced only when that lock is free (no daemon serves it) and the socket is owned by this user;
//! anything else at the path is an error. Every accepted connection's peer uid is read from the
//! kernel (`SO_PEERCRED` on Linux, `getpeereid` elsewhere) and must be in the allow list (the
//! daemon's own euid unless configured otherwise); the worker checks the daemon's uid the same way.
//!
//! # Protocol
//!
//! Frames are `u32 LE length || payload`, at most [`MAX_REQUEST_FRAME`] / [`MAX_RESPONSE_FRAME`]
//! bytes. A request payload is `"DRGSGRQ1" || version || op || body`; a response is
//! `"DRGSGRS1" || version || status || body`. Every op is a semantic statement
//! ([`crate::worker_signer::WorkerSigner`]): the daemon decodes it, checks that it names the
//! daemon's own keys, and derives the signed bytes and their domain itself. Solana transaction
//! messages are signed only as fee payer and only when every instruction is one a serving worker
//! sends ([`SolanaTxPolicy`]). A peer that announces an oversized frame, or does not complete a
//! frame within the frame deadline, is dropped.

use std::collections::BTreeSet;
use std::fs::{File, OpenOptions};
use std::io::{self, Read, Write};
use std::os::unix::fs::{FileTypeExt, MetadataExt, OpenOptionsExt, PermissionsExt};
use std::os::unix::io::AsRawFd;
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

use bincode::Options as _;
use dregg_id::ed448::{Ed448Signature, Ed448VerifyingKey, PUBLIC_KEY_LEN, SIGNATURE_LEN};
use dreggference_wire::col_dispute::dispute58::host::sha256v;
use dreggference_wire::col_dispute::dispute58::{op as d58_op, open_statement_message, OPEN_STMT_BODY_LEN};
use dreggference_wire::mldsa44::{MLDSA44_PK_LEN, MLDSA44_SIG_LEN};
use dreggference_wire::pq_receipt::PqAttestation;
use dreggference_wire::receipt::StreamReceipt;
use ed25519_dalek::{Signature as EdSignature, VerifyingKey as EdVerifyingKey};
use solana_address::Address;
use solana_message::Message;
use solana_signature::Signature;
use solana_signer::{Signer, SignerError};

use crate::stream_dispute::{SignedStreamReceipt, SIGNED_STREAM_RECEIPT_WIRE_BYTES};
use crate::worker_discovery::{SignedWorkerAdvert, WorkerAdvertPayload};
use crate::worker_ed448::{WorkerSignerError, WorkerStreamReceipt, WORKER_STREAM_RECEIPT_WIRE_BYTES};
use crate::worker_signer::{
    Ed448Identity, LocalWorkerSigner, WorkerPublicKeys, WorkerSigner,
};

pub const SIGNER_PROTOCOL_VERSION: u8 = 1;
const REQUEST_MAGIC: &[u8; 8] = b"DRGSGRQ1";
const RESPONSE_MAGIC: &[u8; 8] = b"DRGSGRS1";
const HEADER_LEN: usize = 8 + 1 + 1;
/// Largest request payload the daemon reads; a peer announcing more is dropped unread.
pub const MAX_REQUEST_FRAME: usize = 1 << 20;
/// Largest response payload the worker reads.
pub const MAX_RESPONSE_FRAME: usize = 1 << 20;
/// Row-open statements per request (`2,048 x 274 B` fits one request frame).
pub const MAX_ROW_OPENS_PER_REQUEST: usize = 2_048;
/// Solana's packet limit bounds a serialized transaction, so it bounds its message.
pub const MAX_SOLANA_MESSAGE_BYTES: usize = 1_232;
const MAX_ADVERT_BYTES: u64 = 4_096;
const MAX_ERROR_TEXT: usize = 512;
/// Default ceiling on the compute-unit price the daemon signs (`micro-lamports / CU`).
pub const DEFAULT_MAX_COMPUTE_UNIT_PRICE: u64 = 1_000_000;

mod op {
    pub const PUBLIC_KEYS: u8 = 1;
    pub const STREAM_RECEIPT: u8 = 2;
    pub const ROW_OPENS: u8 = 3;
    pub const WORKER_ADVERT: u8 = 4;
    pub const RECEIPT_AND_COMMITMENT: u8 = 5;
    pub const COMMITMENT: u8 = 6;
    pub const SOLANA_MESSAGE: u8 = 7;
}

const STATUS_OK: u8 = 0;
const STATUS_ERR: u8 = 1;

// -----------------------------------------------------------------------------------------------
// Peer credentials and socket setup
// -----------------------------------------------------------------------------------------------

pub fn effective_uid() -> u32 {
    // SAFETY: `geteuid` has no preconditions and cannot fail.
    unsafe { libc::geteuid() }
}

/// The uid of the process at the other end of `stream`, as the kernel recorded it at connect.
#[cfg(any(target_os = "linux", target_os = "android"))]
pub fn peer_uid(stream: &UnixStream) -> io::Result<u32> {
    let mut cred = libc::ucred { pid: 0, uid: 0, gid: 0 };
    let mut len = std::mem::size_of::<libc::ucred>() as libc::socklen_t;
    // SAFETY: `cred` and `len` are valid for writes of the sizes passed.
    let rc = unsafe {
        libc::getsockopt(
            stream.as_raw_fd(),
            libc::SOL_SOCKET,
            libc::SO_PEERCRED,
            &mut cred as *mut libc::ucred as *mut libc::c_void,
            &mut len,
        )
    };
    if rc != 0 {
        return Err(io::Error::last_os_error());
    }
    if len as usize != std::mem::size_of::<libc::ucred>() {
        return Err(io::Error::other("SO_PEERCRED returned a short credential"));
    }
    Ok(cred.uid)
}

/// The uid of the process at the other end of `stream`, as the kernel recorded it at connect.
#[cfg(not(any(target_os = "linux", target_os = "android")))]
pub fn peer_uid(stream: &UnixStream) -> io::Result<u32> {
    let mut uid: libc::uid_t = 0;
    let mut gid: libc::gid_t = 0;
    // SAFETY: `uid` and `gid` are valid for writes.
    let rc = unsafe { libc::getpeereid(stream.as_raw_fd(), &mut uid, &mut gid) };
    if rc != 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(uid)
}

fn lock_path(socket: &Path) -> PathBuf {
    let mut s = socket.as_os_str().to_owned();
    s.push(".lock");
    PathBuf::from(s)
}

/// The socket's directory must be a directory owned by `euid` (or root) that nobody else can
/// write: otherwise another user could swap the socket for one of their own.
fn check_socket_dir(socket: &Path, euid: u32) -> io::Result<()> {
    let parent = match socket.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        _ => Path::new("."),
    };
    let meta = std::fs::metadata(parent)?;
    if !meta.is_dir() {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "socket parent is not a directory"));
    }
    if meta.uid() != euid && meta.uid() != 0 {
        return Err(io::Error::new(
            io::ErrorKind::PermissionDenied,
            format!("{} is owned by uid {}, not this user", parent.display(), meta.uid()),
        ));
    }
    if meta.mode() & 0o022 != 0 {
        return Err(io::Error::new(
            io::ErrorKind::PermissionDenied,
            format!(
                "{} is group- or world-writable (mode {:o}); put the signer socket in a private directory",
                parent.display(),
                meta.mode() & 0o7777
            ),
        ));
    }
    Ok(())
}

fn try_lock_exclusive(file: &File) -> io::Result<bool> {
    // SAFETY: `file` is an open descriptor for the duration of the call.
    let rc = unsafe { libc::flock(file.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) };
    if rc == 0 {
        return Ok(true);
    }
    let err = io::Error::last_os_error();
    if err.kind() == io::ErrorKind::WouldBlock || err.raw_os_error() == Some(libc::EWOULDBLOCK) {
        Ok(false)
    } else {
        Err(err)
    }
}

struct BoundSocket {
    listener: UnixListener,
    /// Held exclusively for the daemon's lifetime; dropping it frees the socket path.
    _lock: File,
    ino: u64,
}

fn bind_socket(path: &Path) -> io::Result<BoundSocket> {
    let euid = effective_uid();
    check_socket_dir(path, euid)?;
    let lock = OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .mode(0o600)
        .custom_flags(libc::O_NOFOLLOW)
        .open(lock_path(path))?;
    if !try_lock_exclusive(&lock)? {
        return Err(io::Error::new(
            io::ErrorKind::AddrInUse,
            format!("another signer-daemon holds {}", lock_path(path).display()),
        ));
    }
    match std::fs::symlink_metadata(path) {
        Ok(meta) if meta.file_type().is_socket() => {
            if meta.uid() != euid {
                return Err(io::Error::new(
                    io::ErrorKind::PermissionDenied,
                    format!("{} is a socket owned by uid {}", path.display(), meta.uid()),
                ));
            }
            // The lock is ours, so no daemon serves this socket.
            std::fs::remove_file(path)?;
        }
        Ok(_) => {
            return Err(io::Error::new(
                io::ErrorKind::AlreadyExists,
                format!("{} exists and is not a socket", path.display()),
            ));
        }
        Err(e) if e.kind() == io::ErrorKind::NotFound => {}
        Err(e) => return Err(e),
    }
    let mut nonce = [0u8; 4];
    rand_core::RngCore::fill_bytes(&mut rand_core::OsRng, &mut nonce);
    let mut staging = path.as_os_str().to_owned();
    staging.push(format!(".{:08x}", u32::from_le_bytes(nonce)));
    let staging = PathBuf::from(staging);
    let listener = UnixListener::bind(&staging)?;
    let installed = std::fs::set_permissions(&staging, std::fs::Permissions::from_mode(0o600))
        .and_then(|()| std::fs::rename(&staging, path))
        .and_then(|()| std::fs::symlink_metadata(path));
    match installed {
        Ok(meta) => Ok(BoundSocket { listener, _lock: lock, ino: meta.ino() }),
        Err(e) => {
            let _ = std::fs::remove_file(&staging);
            Err(e)
        }
    }
}

// -----------------------------------------------------------------------------------------------
// Framing
// -----------------------------------------------------------------------------------------------

fn read_exact_by(stream: &mut UnixStream, buf: &mut [u8], deadline: Instant) -> io::Result<()> {
    let mut got = 0;
    while got < buf.len() {
        let left = deadline.saturating_duration_since(Instant::now());
        if left.is_zero() {
            return Err(io::Error::new(io::ErrorKind::TimedOut, "frame deadline passed"));
        }
        stream.set_read_timeout(Some(left))?;
        match stream.read(&mut buf[got..]) {
            Ok(0) => return Err(io::Error::new(io::ErrorKind::UnexpectedEof, "peer closed mid-frame")),
            Ok(n) => got += n,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
            Err(e) => return Err(e),
        }
    }
    Ok(())
}

/// Read one frame. `Ok(None)` is a clean close (or idle timeout) before the first byte; the frame
/// deadline runs from its first byte; a length above `max` is an error before anything is
/// allocated for the body.
fn read_frame(
    stream: &mut UnixStream,
    max: usize,
    idle: Duration,
    frame_deadline: Duration,
) -> io::Result<Option<Vec<u8>>> {
    let mut len = [0u8; 4];
    stream.set_read_timeout(Some(idle))?;
    let first = loop {
        match stream.read(&mut len[..1]) {
            Ok(n) => break n,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
            Err(e) if matches!(e.kind(), io::ErrorKind::WouldBlock | io::ErrorKind::TimedOut) => {
                return Ok(None)
            }
            Err(e) => return Err(e),
        }
    };
    if first == 0 {
        return Ok(None);
    }
    let deadline = Instant::now() + frame_deadline;
    read_exact_by(stream, &mut len[1..], deadline)?;
    let n = u32::from_le_bytes(len) as usize;
    if n > max {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("frame of {n} B exceeds the {max} B limit"),
        ));
    }
    let mut body = vec![0u8; n];
    read_exact_by(stream, &mut body, deadline)?;
    Ok(Some(body))
}

fn write_frame(stream: &mut UnixStream, payload: &[u8]) -> io::Result<()> {
    let mut out = Vec::with_capacity(4 + payload.len());
    out.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    out.extend_from_slice(payload);
    stream.write_all(&out)?;
    stream.flush()
}

struct Reader<'a> {
    buf: &'a [u8],
    pos: usize,
}

fn malformed(what: &str) -> WorkerSignerError {
    WorkerSignerError::Refused(format!("malformed {what}"))
}

impl<'a> Reader<'a> {
    fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }
    fn take(&mut self, n: usize) -> Result<&'a [u8], WorkerSignerError> {
        let end = self.pos.checked_add(n).filter(|&e| e <= self.buf.len()).ok_or_else(|| malformed("frame"))?;
        let s = &self.buf[self.pos..end];
        self.pos = end;
        Ok(s)
    }
    fn arr<const N: usize>(&mut self) -> Result<[u8; N], WorkerSignerError> {
        Ok(self.take(N)?.try_into().expect("length checked"))
    }
    fn u8(&mut self) -> Result<u8, WorkerSignerError> {
        Ok(self.take(1)?[0])
    }
    fn u16(&mut self) -> Result<u16, WorkerSignerError> {
        Ok(u16::from_le_bytes(self.arr()?))
    }
    fn u32(&mut self) -> Result<u32, WorkerSignerError> {
        Ok(u32::from_le_bytes(self.arr()?))
    }
    fn u64(&mut self) -> Result<u64, WorkerSignerError> {
        Ok(u64::from_le_bytes(self.arr()?))
    }
    fn rest(&mut self) -> &'a [u8] {
        let s = &self.buf[self.pos..];
        self.pos = self.buf.len();
        s
    }
    fn finish(&self) -> Result<(), WorkerSignerError> {
        if self.pos == self.buf.len() {
            Ok(())
        } else {
            Err(malformed("frame (trailing bytes)"))
        }
    }
}

fn put_text(out: &mut Vec<u8>, s: &str) {
    let mut end = s.len().min(MAX_ERROR_TEXT);
    while !s.is_char_boundary(end) {
        end -= 1;
    }
    out.extend_from_slice(&(end as u16).to_le_bytes());
    out.extend_from_slice(&s.as_bytes()[..end]);
}

fn encode_error(e: &WorkerSignerError, out: &mut Vec<u8>) {
    let (tag, channel, seq, retired, text): (u8, [u8; 32], u64, u64, &str) = match e {
        WorkerSignerError::WorkerKeyMismatch => (0, [0; 32], 0, 0, ""),
        WorkerSignerError::EquivocationRefused { channel, seq } => (1, *channel, *seq, 0, ""),
        WorkerSignerError::SlotRetired { channel, seq, retired_through } => {
            (2, *channel, *seq, *retired_through, "")
        }
        WorkerSignerError::ZeroCapacity => (3, [0; 32], 0, 0, ""),
        WorkerSignerError::Io(m) => (4, [0; 32], 0, 0, m),
        WorkerSignerError::JournalLocked => (5, [0; 32], 0, 0, ""),
        WorkerSignerError::CorruptJournal => (6, [0; 32], 0, 0, ""),
        WorkerSignerError::SignerNotConfigured => (7, [0; 32], 0, 0, ""),
        WorkerSignerError::Refused(m) => (8, [0; 32], 0, 0, m),
        WorkerSignerError::Transport(m) => (9, [0; 32], 0, 0, m),
        WorkerSignerError::TrackedSlotsFull { channel, tracked, max } => {
            (10, *channel, *tracked as u64, *max as u64, "")
        }
    };
    out.push(tag);
    out.extend_from_slice(&channel);
    out.extend_from_slice(&seq.to_le_bytes());
    out.extend_from_slice(&retired.to_le_bytes());
    put_text(out, text);
}

fn decode_error(r: &mut Reader<'_>) -> Result<WorkerSignerError, WorkerSignerError> {
    let tag = r.u8()?;
    let channel = r.arr::<32>()?;
    let seq = r.u64()?;
    let retired_through = r.u64()?;
    let len = r.u16()? as usize;
    let text = String::from_utf8_lossy(r.take(len)?).into_owned();
    r.finish()?;
    Ok(match tag {
        0 => WorkerSignerError::WorkerKeyMismatch,
        1 => WorkerSignerError::EquivocationRefused { channel, seq },
        2 => WorkerSignerError::SlotRetired { channel, seq, retired_through },
        3 => WorkerSignerError::ZeroCapacity,
        4 => WorkerSignerError::Io(text),
        5 => WorkerSignerError::JournalLocked,
        6 => WorkerSignerError::CorruptJournal,
        7 => WorkerSignerError::SignerNotConfigured,
        8 => WorkerSignerError::Refused(text),
        9 => WorkerSignerError::Transport(text),
        10 => WorkerSignerError::TrackedSlotsFull {
            channel,
            tracked: usize::try_from(seq).map_err(|_| malformed("error code"))?,
            max: usize::try_from(retired_through).map_err(|_| malformed("error code"))?,
        },
        _ => return Err(malformed("error code")),
    })
}

fn encode_public_keys(keys: &WorkerPublicKeys, out: &mut Vec<u8>) {
    out.extend_from_slice(&keys.ed25519);
    out.extend_from_slice(&keys.mldsa44_pk);
    match &keys.ed448 {
        Some(id) => {
            out.push(1);
            out.extend_from_slice(id.verifying_key.as_bytes());
            out.extend_from_slice(&id.epoch.to_le_bytes());
            out.extend_from_slice(&id.pq_root);
        }
        None => out.push(0),
    }
}

fn decode_public_keys(r: &mut Reader<'_>) -> Result<WorkerPublicKeys, WorkerSignerError> {
    let ed25519 = r.arr::<32>()?;
    EdVerifyingKey::from_bytes(&ed25519).map_err(|_| malformed("Ed25519 public key"))?;
    let mldsa44_pk = r.arr::<MLDSA44_PK_LEN>()?;
    let ed448 = match r.u8()? {
        0 => None,
        1 => Some(Ed448Identity {
            verifying_key: Ed448VerifyingKey::from_bytes(r.arr::<PUBLIC_KEY_LEN>()?)
                .map_err(|_| malformed("Ed448 public key"))?,
            epoch: r.u64()?,
            pq_root: r.arr()?,
        }),
        _ => return Err(malformed("public keys")),
    };
    r.finish()?;
    Ok(WorkerPublicKeys { ed25519, mldsa44_pk, ed448 })
}

fn advert_codec() -> impl bincode::Options {
    bincode::DefaultOptions::new()
        .with_fixint_encoding()
        .with_limit(MAX_ADVERT_BYTES)
}

// -----------------------------------------------------------------------------------------------
// Solana transaction policy
// -----------------------------------------------------------------------------------------------

/// Which Solana transaction messages the daemon signs with the operator key.
///
/// The key is only ever the fee payer (account `0`). Every instruction must be one a serving
/// worker sends: on the dreggference program `CLAIM_PQ_TAB_TICKS`, `SETTLE_PAY_CHANNEL`,
/// `RELEASE_BOND_DISPUTE` and `OPEN_ANON_POOL_TAB`; on a `Dispute58` court program the worker's
/// own moves (`WORKER_OPEN_Y`, `WORKER_POST_COARSE`, `WORKER_POST_FINE`) and `CLAIM_TIMEOUT` /
/// `CLOSE_DISPUTE`; compute-budget instructions with the unit price at most
/// `max_compute_unit_price`; and associated-token-account `CreateIdempotent` for payout
/// recipients, only beside a `CLAIM_PQ_TAB_TICKS` (the claim fails, and with it the rent, unless it
/// pays out). Everything else (system transfers, other programs, the operator's bond, unbond and
/// registration instructions) is refused.
#[derive(Clone, Debug)]
pub struct SolanaTxPolicy {
    pub program_id: Address,
    pub court_programs: Vec<Address>,
    pub max_compute_unit_price: u64,
}

impl SolanaTxPolicy {
    pub fn new(program_id: Address, court_programs: Vec<Address>) -> Self {
        Self { program_id, court_programs, max_compute_unit_price: DEFAULT_MAX_COMPUTE_UNIT_PRICE }
    }

    /// Accept `message` (a serialized legacy message) for signing by `fee_payer`, or say why not.
    pub fn check(&self, fee_payer: &Address, message: &[u8]) -> Result<(), String> {
        if message.len() > MAX_SOLANA_MESSAGE_BYTES {
            return Err(format!("message of {} B exceeds {MAX_SOLANA_MESSAGE_BYTES} B", message.len()));
        }
        let msg: Message = bincode::DefaultOptions::new()
            .with_fixint_encoding()
            .with_limit(MAX_SOLANA_MESSAGE_BYTES as u64)
            .deserialize(message)
            .map_err(|e| format!("not a legacy Solana message: {e}"))?;
        if msg.serialize() != message {
            return Err("message bytes are not canonical".into());
        }
        let keys = &msg.account_keys;
        let h = &msg.header;
        let n = keys.len();
        if n == 0
            || h.num_required_signatures == 0
            || usize::from(h.num_required_signatures) > n
            || h.num_readonly_signed_accounts >= h.num_required_signatures
            || usize::from(h.num_required_signatures) + usize::from(h.num_readonly_unsigned_accounts) > n
        {
            return Err("inconsistent message header".into());
        }
        if keys[0] != *fee_payer {
            return Err("the operator key signs only as the fee payer".into());
        }
        if keys.iter().collect::<BTreeSet<_>>().len() != n {
            return Err("duplicate account keys".into());
        }
        if msg.instructions.is_empty() || msg.instructions.len() > 64 {
            return Err("instruction count out of range".into());
        }
        let budget = solana_compute_budget_interface::id();
        let ata_program = dreggference_sdk::associated_token_program_address();
        let mut creates_atas = false;
        let mut claims = false;
        for ix in &msg.instructions {
            let pidx = usize::from(ix.program_id_index);
            if pidx == 0 || pidx >= n || ix.accounts.iter().any(|&a| usize::from(a) >= n) {
                return Err("instruction index out of range".into());
            }
            let program = &keys[pidx];
            let opcode = *ix.data.first().ok_or("instruction without data")?;
            if *program == budget {
                match (opcode, ix.data.len()) {
                    (1, 5) | (2, 5) | (4, 5) => {}
                    (3, 9) => {
                        let price = u64::from_le_bytes(ix.data[1..9].try_into().expect("9 B"));
                        if price > self.max_compute_unit_price {
                            return Err(format!(
                                "compute-unit price {price} exceeds {}",
                                self.max_compute_unit_price
                            ));
                        }
                    }
                    _ => return Err("compute-budget instruction not allowed".into()),
                }
            } else if *program == ata_program {
                if ix.data != [1] {
                    return Err("associated-token instruction other than CreateIdempotent".into());
                }
                creates_atas = true;
            } else if *program == self.program_id {
                use dreggference_wire::{pay_channel, protocol, receipt, tab_escrow};
                claims |= opcode == tab_escrow::ix::CLAIM_PQ_TAB_TICKS;
                if ![
                    tab_escrow::ix::CLAIM_PQ_TAB_TICKS,
                    pay_channel::ix::SETTLE_PAY_CHANNEL,
                    receipt::ix::RELEASE_BOND_DISPUTE,
                    protocol::ix::OPEN_ANON_POOL_TAB,
                ]
                .contains(&opcode)
                {
                    return Err(format!("dreggference instruction {opcode} is not a worker instruction"));
                }
            } else if self.court_programs.contains(program) {
                if ![
                    d58_op::WORKER_OPEN_Y,
                    d58_op::WORKER_POST_COARSE,
                    d58_op::WORKER_POST_FINE,
                    d58_op::CLAIM_TIMEOUT,
                    d58_op::CLOSE_DISPUTE,
                ]
                .contains(&opcode)
                {
                    return Err(format!("court instruction {opcode} is not a worker move"));
                }
            } else {
                return Err(format!("program {program} is not on the signing allow list"));
            }
        }
        if creates_atas && !claims {
            return Err("token accounts are created only for a CLAIM_PQ_TAB_TICKS payout".into());
        }
        Ok(())
    }
}

// -----------------------------------------------------------------------------------------------
// Daemon
// -----------------------------------------------------------------------------------------------

/// How a [`SignerDaemon`] serves its socket.
#[derive(Clone, Debug)]
pub struct SignerDaemonConfig {
    pub socket_path: PathBuf,
    /// Peer uids served. [`Self::new`] admits only the daemon's own euid.
    pub allowed_uids: BTreeSet<u32>,
    pub solana_policy: SolanaTxPolicy,
    /// A frame must arrive whole within this time of its first byte.
    pub frame_timeout: Duration,
    /// A connection idle this long between requests is closed.
    pub idle_timeout: Duration,
    pub max_connections: usize,
    /// Solana transactions signed in any sliding minute: each costs the operator a fee whether
    /// or not it lands.
    pub max_solana_signatures_per_minute: usize,
}

impl SignerDaemonConfig {
    pub fn new(socket_path: impl Into<PathBuf>, solana_policy: SolanaTxPolicy) -> Self {
        Self {
            socket_path: socket_path.into(),
            allowed_uids: BTreeSet::from([effective_uid()]),
            solana_policy,
            frame_timeout: Duration::from_secs(5),
            idle_timeout: Duration::from_secs(120),
            max_connections: 64,
            max_solana_signatures_per_minute: 240,
        }
    }
}

struct DaemonCtx {
    signer: LocalWorkerSigner,
    cfg: SignerDaemonConfig,
    active: AtomicUsize,
    stop: AtomicBool,
    solana_signed: Mutex<std::collections::VecDeque<Instant>>,
}

impl DaemonCtx {
    fn admit_solana_signature(&self) -> Result<(), WorkerSignerError> {
        let now = Instant::now();
        let mut window = self.solana_signed.lock().unwrap_or_else(|e| e.into_inner());
        while window.front().is_some_and(|t| now.duration_since(*t) >= Duration::from_secs(60)) {
            window.pop_front();
        }
        if window.len() >= self.cfg.max_solana_signatures_per_minute {
            return Err(WorkerSignerError::Refused("Solana signing rate limit reached".into()));
        }
        window.push_back(now);
        Ok(())
    }
}

/// A bound signer daemon. [`Self::serve`] runs it on the calling thread; [`Self::spawn`] on a
/// background thread until the handle drops.
pub struct SignerDaemon {
    ctx: Arc<DaemonCtx>,
    socket: BoundSocket,
}

impl SignerDaemon {
    pub fn bind(cfg: SignerDaemonConfig, signer: LocalWorkerSigner) -> io::Result<Self> {
        if cfg.allowed_uids.is_empty() || cfg.max_connections == 0 {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "empty uid allow list or connection budget"));
        }
        let socket = bind_socket(&cfg.socket_path)?;
        Ok(Self {
            ctx: Arc::new(DaemonCtx {
                signer,
                cfg,
                active: AtomicUsize::new(0),
                stop: AtomicBool::new(false),
                solana_signed: Mutex::new(std::collections::VecDeque::new()),
            }),
            socket,
        })
    }

    pub fn public_keys(&self) -> &WorkerPublicKeys {
        self.ctx.signer.public_keys()
    }

    pub fn socket_path(&self) -> &Path {
        &self.ctx.cfg.socket_path
    }

    /// Serve until the process exits.
    pub fn serve(self) -> io::Result<()> {
        accept_loop(&self.ctx, &self.socket.listener);
        Ok(())
    }

    pub fn spawn(self) -> io::Result<SignerDaemonHandle> {
        let ctx = Arc::clone(&self.ctx);
        let path = self.ctx.cfg.socket_path.clone();
        let thread = std::thread::Builder::new()
            .name("signer-daemon".into())
            .spawn(move || {
                let daemon = self;
                accept_loop(&daemon.ctx, &daemon.socket.listener);
                daemon.remove_socket();
            })?;
        Ok(SignerDaemonHandle { ctx, path, thread: Some(thread) })
    }

    fn remove_socket(&self) {
        let path = &self.ctx.cfg.socket_path;
        if std::fs::symlink_metadata(path).is_ok_and(|m| m.ino() == self.socket.ino) {
            let _ = std::fs::remove_file(path);
        }
    }
}

/// A daemon running on a background thread; dropping it stops the daemon, removes its socket and
/// releases its journal and socket locks.
pub struct SignerDaemonHandle {
    ctx: Arc<DaemonCtx>,
    path: PathBuf,
    thread: Option<JoinHandle<()>>,
}

impl SignerDaemonHandle {
    pub fn public_keys(&self) -> &WorkerPublicKeys {
        self.ctx.signer.public_keys()
    }

    pub fn socket_path(&self) -> &Path {
        &self.path
    }
}

impl Drop for SignerDaemonHandle {
    fn drop(&mut self) {
        self.ctx.stop.store(true, Ordering::SeqCst);
        // Wake the blocking accept.
        let _ = UnixStream::connect(&self.path);
        if let Some(t) = self.thread.take() {
            let _ = t.join();
        }
        // Connection threads hold the signer (and with it the journal lock) until they see the
        // stop flag at their next read.
        let deadline = Instant::now() + Duration::from_secs(10);
        while Arc::strong_count(&self.ctx) > 1 && Instant::now() < deadline {
            std::thread::sleep(Duration::from_millis(5));
        }
    }
}

fn accept_loop(ctx: &Arc<DaemonCtx>, listener: &UnixListener) {
    for conn in listener.incoming() {
        if ctx.stop.load(Ordering::SeqCst) {
            break;
        }
        let stream = match conn {
            Ok(s) => s,
            Err(e) => {
                eprintln!("signer-daemon: accept failed: {e}");
                std::thread::sleep(Duration::from_millis(50));
                continue;
            }
        };
        if ctx.active.fetch_add(1, Ordering::SeqCst) >= ctx.cfg.max_connections {
            ctx.active.fetch_sub(1, Ordering::SeqCst);
            continue;
        }
        let ctx = Arc::clone(ctx);
        let spawned = std::thread::Builder::new()
            .name("signer-daemon-conn".into())
            .spawn(move || {
                serve_connection(&ctx, stream);
                ctx.active.fetch_sub(1, Ordering::SeqCst);
            });
        if let Err(e) = spawned {
            eprintln!("signer-daemon: cannot spawn a connection thread: {e}");
        }
    }
}

fn serve_connection(ctx: &DaemonCtx, mut stream: UnixStream) {
    let uid = match peer_uid(&stream) {
        Ok(uid) => uid,
        Err(e) => {
            eprintln!("signer-daemon: peer credentials unavailable: {e}");
            return;
        }
    };
    if !ctx.cfg.allowed_uids.contains(&uid) {
        eprintln!("signer-daemon: refused a connection from uid {uid}");
        return;
    }
    if stream.set_write_timeout(Some(ctx.cfg.frame_timeout)).is_err() {
        return;
    }
    // The idle wait is sliced so a stopping daemon releases its connections promptly.
    let slice = ctx.cfg.idle_timeout.min(Duration::from_millis(250));
    let mut idle_since = Instant::now();
    loop {
        if ctx.stop.load(Ordering::SeqCst) {
            return;
        }
        let frame = match read_frame(&mut stream, MAX_REQUEST_FRAME, slice, ctx.cfg.frame_timeout) {
            Ok(Some(f)) => f,
            Ok(None) => {
                if idle_since.elapsed() >= ctx.cfg.idle_timeout || peer_closed(&stream) {
                    return;
                }
                continue;
            }
            Err(_) => return,
        };
        let reply = dispatch(ctx, &frame);
        if write_frame(&mut stream, &reply).is_err() {
            return;
        }
        idle_since = Instant::now();
    }
}

/// Whether the peer has closed its end (a zero-byte peek).
fn peer_closed(stream: &UnixStream) -> bool {
    let mut b = [0u8; 1];
    if stream.set_nonblocking(true).is_err() {
        return true;
    }
    // SAFETY: `b` is valid for a one-byte write; `MSG_PEEK` leaves the byte queued.
    let n = unsafe {
        libc::recv(stream.as_raw_fd(), b.as_mut_ptr() as *mut libc::c_void, 1, libc::MSG_PEEK)
    };
    let closed = n == 0;
    let _ = stream.set_nonblocking(false);
    closed
}

fn response(status: u8, body: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(HEADER_LEN + body.len());
    out.extend_from_slice(RESPONSE_MAGIC);
    out.push(SIGNER_PROTOCOL_VERSION);
    out.push(status);
    out.extend_from_slice(body);
    out
}

fn dispatch(ctx: &DaemonCtx, frame: &[u8]) -> Vec<u8> {
    match handle_request(ctx, frame) {
        Ok(body) => response(STATUS_OK, &body),
        Err(e) => {
            let mut body = Vec::new();
            encode_error(&e, &mut body);
            response(STATUS_ERR, &body)
        }
    }
}

fn handle_request(ctx: &DaemonCtx, frame: &[u8]) -> Result<Vec<u8>, WorkerSignerError> {
    let mut r = Reader::new(frame);
    if r.take(8)? != REQUEST_MAGIC {
        return Err(malformed("request magic"));
    }
    if r.u8()? != SIGNER_PROTOCOL_VERSION {
        return Err(WorkerSignerError::Refused("unsupported signer protocol version".into()));
    }
    let signer = &ctx.signer;
    let keys = signer.public_keys();
    let mut out = Vec::new();
    match r.u8()? {
        op::PUBLIC_KEYS => {
            r.finish()?;
            encode_public_keys(keys, &mut out);
        }
        op::STREAM_RECEIPT => {
            let receipt = StreamReceipt::decode(r.take(StreamReceipt::LEN)?)
                .ok_or_else(|| malformed("stream receipt"))?;
            r.finish()?;
            out.extend_from_slice(&signer.sign_stream_receipt(receipt)?.to_bytes());
        }
        op::ROW_OPENS => {
            let court = Address::new_from_array(r.arr()?);
            let count = r.u32()? as usize;
            if count == 0 || count > MAX_ROW_OPENS_PER_REQUEST {
                return Err(malformed("row-open count"));
            }
            let mut bodies = Vec::with_capacity(count);
            for _ in 0..count {
                bodies.push(r.arr::<OPEN_STMT_BODY_LEN>()?);
            }
            r.finish()?;
            let sigs = signer.sign_packed_row_opens(&court, &bodies)?;
            out.extend_from_slice(&(sigs.len() as u32).to_le_bytes());
            for s in sigs {
                out.extend_from_slice(&s);
            }
        }
        op::WORKER_ADVERT => {
            let payload: WorkerAdvertPayload = advert_codec()
                .deserialize(r.rest())
                .map_err(|_| malformed("worker advert"))?;
            let advert = signer.sign_worker_advert(payload)?;
            out.extend_from_slice(&advert.ed448_signature);
            out.extend_from_slice(&advert.mldsa44_signature);
        }
        op::RECEIPT_AND_COMMITMENT => {
            let receipt = decode_bound_receipt(&mut r, keys)?;
            let (signed, commit_sig, commit_pq) = signer.sign_receipt_and_commitment(receipt)?;
            out.extend_from_slice(&signed.to_bytes());
            out.extend_from_slice(commit_sig.as_bytes());
            let mut pq = [0u8; PqAttestation::LEN];
            commit_pq.write(&mut pq);
            out.extend_from_slice(&pq);
        }
        op::COMMITMENT => {
            let receipt = decode_bound_receipt(&mut r, keys)?;
            out.extend_from_slice(signer.sign_commitment(&receipt)?.as_bytes());
        }
        op::SOLANA_MESSAGE => {
            let message = r.rest();
            ctx.cfg
                .solana_policy
                .check(&keys.address(), message)
                .map_err(WorkerSignerError::Refused)?;
            ctx.admit_solana_signature()?;
            let sig = signer
                .solana_signer()
                .try_sign_message(message)
                .map_err(|e| WorkerSignerError::Refused(e.to_string()))?;
            out.extend_from_slice(sig.as_ref());
        }
        other => return Err(WorkerSignerError::Refused(format!("unknown signer op {other}"))),
    }
    Ok(out)
}

/// A full-wire Ed448 receipt that already carries this daemon's Ed448 and `ML-DSA-44` keys, so its
/// digest is the one the worker bound its defenses to.
fn decode_bound_receipt(
    r: &mut Reader<'_>,
    keys: &WorkerPublicKeys,
) -> Result<WorkerStreamReceipt, WorkerSignerError> {
    let receipt = WorkerStreamReceipt::from_bytes(r.take(WORKER_STREAM_RECEIPT_WIRE_BYTES)?)
        .ok_or_else(|| malformed("Ed448 stream receipt"))?;
    r.finish()?;
    let id = keys.ed448.ok_or(WorkerSignerError::SignerNotConfigured)?;
    if receipt.worker != id.verifying_key || receipt.pq.pk != keys.mldsa44_pk {
        return Err(WorkerSignerError::WorkerKeyMismatch);
    }
    Ok(receipt)
}

// -----------------------------------------------------------------------------------------------
// Worker side
// -----------------------------------------------------------------------------------------------

struct RemoteConn {
    path: PathBuf,
    daemon_uid: u32,
    timeout: Duration,
    idle: Mutex<Vec<UnixStream>>,
}

const MAX_IDLE_CONNECTIONS: usize = 8;

fn transport(e: impl std::fmt::Display) -> WorkerSignerError {
    WorkerSignerError::Transport(e.to_string())
}

impl RemoteConn {
    fn connect(&self) -> Result<UnixStream, WorkerSignerError> {
        let meta = std::fs::symlink_metadata(&self.path)
            .map_err(|e| transport(format!("{}: {e}", self.path.display())))?;
        if !meta.file_type().is_socket() {
            return Err(transport(format!("{} is not a socket", self.path.display())));
        }
        let stream = UnixStream::connect(&self.path)
            .map_err(|e| transport(format!("connect {}: {e}", self.path.display())))?;
        let uid = peer_uid(&stream).map_err(transport)?;
        if uid != self.daemon_uid {
            return Err(transport(format!(
                "signer socket is served by uid {uid}, expected {}",
                self.daemon_uid
            )));
        }
        stream.set_write_timeout(Some(self.timeout)).map_err(transport)?;
        Ok(stream)
    }

    fn roundtrip(&self, stream: &mut UnixStream, request: &[u8]) -> io::Result<Vec<u8>> {
        write_frame(stream, request)?;
        read_frame(stream, MAX_RESPONSE_FRAME, self.timeout, self.timeout)?
            .ok_or_else(|| io::Error::new(io::ErrorKind::UnexpectedEof, "signer closed the connection"))
    }

    /// One request; a failure on a pooled connection (which the daemon may have closed while
    /// idle) is retried once on a fresh one. Every op is deterministic or journal-idempotent, so a
    /// retried request signs nothing new.
    fn call(&self, op: u8, body: &[u8]) -> Result<Vec<u8>, WorkerSignerError> {
        let mut request = Vec::with_capacity(HEADER_LEN + body.len());
        request.extend_from_slice(REQUEST_MAGIC);
        request.push(SIGNER_PROTOCOL_VERSION);
        request.push(op);
        request.extend_from_slice(body);
        if request.len() > MAX_REQUEST_FRAME {
            return Err(WorkerSignerError::Refused("signer request exceeds the frame limit".into()));
        }
        let pooled = self.idle.lock().unwrap_or_else(|e| e.into_inner()).pop();
        let (stream, raw) = match pooled {
            Some(mut s) => match self.roundtrip(&mut s, &request) {
                Ok(raw) => (s, raw),
                Err(_) => {
                    let mut s = self.connect()?;
                    let raw = self.roundtrip(&mut s, &request).map_err(transport)?;
                    (s, raw)
                }
            },
            None => {
                let mut s = self.connect()?;
                let raw = self.roundtrip(&mut s, &request).map_err(transport)?;
                (s, raw)
            }
        };
        let mut r = Reader::new(&raw);
        if r.take(8).map_err(|_| transport("short response"))? != RESPONSE_MAGIC
            || r.u8().map_err(|_| transport("short response"))? != SIGNER_PROTOCOL_VERSION
        {
            return Err(transport("bad signer response header"));
        }
        let status = r.u8().map_err(|_| transport("short response"))?;
        let body = r.rest().to_vec();
        {
            let mut idle = self.idle.lock().unwrap_or_else(|e| e.into_inner());
            if idle.len() < MAX_IDLE_CONNECTIONS {
                idle.push(stream);
            }
        }
        match status {
            STATUS_OK => Ok(body),
            STATUS_ERR => Err(decode_error(&mut Reader::new(&body)).map_err(|_| transport("bad signer error"))?),
            _ => Err(transport("bad signer response status")),
        }
    }
}

/// A [`WorkerSigner`] whose keys live in a `signer-daemon` reached over a Unix socket. The worker
/// learns the public keys once, at connect, and checks every signature it is handed against them.
pub struct RemoteUnixWorkerSigner {
    conn: Arc<RemoteConn>,
    public: WorkerPublicKeys,
    solana: Arc<RemoteSolanaSigner>,
}

impl RemoteUnixWorkerSigner {
    /// Connect to a daemon running as this process's own user.
    pub fn connect(path: impl Into<PathBuf>) -> Result<Self, WorkerSignerError> {
        Self::connect_as(path, effective_uid())
    }

    /// Connect to a daemon that must run as `daemon_uid`.
    pub fn connect_as(path: impl Into<PathBuf>, daemon_uid: u32) -> Result<Self, WorkerSignerError> {
        let conn = Arc::new(RemoteConn {
            path: path.into(),
            daemon_uid,
            timeout: Duration::from_secs(30),
            idle: Mutex::new(Vec::new()),
        });
        let raw = conn.call(op::PUBLIC_KEYS, &[])?;
        let public = decode_public_keys(&mut Reader::new(&raw)).map_err(|e| transport(e.to_string()))?;
        let solana = Arc::new(RemoteSolanaSigner { conn: Arc::clone(&conn), pubkey: public.address() });
        Ok(Self { conn, public, solana })
    }
}

fn bad_reply(what: &str) -> WorkerSignerError {
    WorkerSignerError::Transport(format!("signer returned an invalid {what}"))
}

impl WorkerSigner for RemoteUnixWorkerSigner {
    fn public_keys(&self) -> &WorkerPublicKeys {
        &self.public
    }

    fn sign_stream_receipt(
        &self,
        receipt: StreamReceipt,
    ) -> Result<SignedStreamReceipt, WorkerSignerError> {
        let raw = self.conn.call(op::STREAM_RECEIPT, &receipt.encode())?;
        let signed = (raw.len() == SIGNED_STREAM_RECEIPT_WIRE_BYTES)
            .then(|| SignedStreamReceipt::from_bytes(&raw))
            .flatten()
            .ok_or_else(|| bad_reply("stream receipt"))?;
        if signed.receipt != receipt || signed.pq.pk != self.public.mldsa44_pk || !signed.verify_worker_sig() {
            return Err(bad_reply("stream receipt signature"));
        }
        Ok(signed)
    }

    fn sign_packed_row_opens(
        &self,
        court: &Address,
        bodies: &[[u8; OPEN_STMT_BODY_LEN]],
    ) -> Result<Vec<[u8; 64]>, WorkerSignerError> {
        let vk = EdVerifyingKey::from_bytes(&self.public.ed25519).map_err(|_| bad_reply("key"))?;
        let mut sigs = Vec::with_capacity(bodies.len());
        for chunk in bodies.chunks(MAX_ROW_OPENS_PER_REQUEST) {
            let mut body = Vec::with_capacity(36 + chunk.len() * OPEN_STMT_BODY_LEN);
            body.extend_from_slice(court.as_array());
            body.extend_from_slice(&(chunk.len() as u32).to_le_bytes());
            for b in chunk {
                body.extend_from_slice(b);
            }
            let raw = self.conn.call(op::ROW_OPENS, &body)?;
            let mut r = Reader::new(&raw);
            let n = r.u32().map_err(|_| bad_reply("row-open reply"))? as usize;
            if n != chunk.len() {
                return Err(bad_reply("row-open count"));
            }
            for open_body in chunk {
                let sig: [u8; 64] = r.arr().map_err(|_| bad_reply("row-open reply"))?;
                let msg = open_statement_message(sha256v, court.as_array(), open_body);
                vk.verify_strict(&msg, &EdSignature::from_bytes(&sig))
                    .map_err(|_| bad_reply("row-open signature"))?;
                sigs.push(sig);
            }
            r.finish().map_err(|_| bad_reply("row-open reply"))?;
        }
        Ok(sigs)
    }

    fn sign_worker_advert(
        &self,
        payload: WorkerAdvertPayload,
    ) -> Result<SignedWorkerAdvert, WorkerSignerError> {
        let id = self.public.ed448.ok_or(WorkerSignerError::SignerNotConfigured)?;
        let body = advert_codec()
            .serialize(&payload)
            .map_err(|e| WorkerSignerError::Refused(format!("worker advert: {e}")))?;
        let raw = self.conn.call(op::WORKER_ADVERT, &body)?;
        let mut r = Reader::new(&raw);
        let ed448_signature = r.arr::<SIGNATURE_LEN>().map_err(|_| bad_reply("advert"))?;
        let mldsa44_signature = r.arr::<MLDSA44_SIG_LEN>().map_err(|_| bad_reply("advert"))?;
        r.finish().map_err(|_| bad_reply("advert"))?;
        let advert = SignedWorkerAdvert::from_parts(
            payload,
            id.verifying_key.0,
            self.public.mldsa44_pk,
            ed448_signature,
            mldsa44_signature,
        )
        .map_err(|e| WorkerSignerError::Refused(format!("worker advert: {e:?}")))?;
        advert.verify_signatures().map_err(|_| bad_reply("advert signature"))?;
        Ok(advert)
    }

    fn sign_receipt_and_commitment(
        &self,
        receipt: WorkerStreamReceipt,
    ) -> Result<(WorkerStreamReceipt, Ed448Signature, PqAttestation), WorkerSignerError> {
        let raw = self.conn.call(op::RECEIPT_AND_COMMITMENT, &receipt.to_bytes())?;
        let mut r = Reader::new(&raw);
        let signed = WorkerStreamReceipt::from_bytes(
            r.take(WORKER_STREAM_RECEIPT_WIRE_BYTES).map_err(|_| bad_reply("receipt"))?,
        )
        .ok_or_else(|| bad_reply("receipt"))?;
        let commit_sig = Ed448Signature(r.arr().map_err(|_| bad_reply("commitment"))?);
        let commit_pq = PqAttestation::read(r.take(PqAttestation::LEN).map_err(|_| bad_reply("commitment"))?)
            .ok_or_else(|| bad_reply("commitment"))?;
        r.finish().map_err(|_| bad_reply("commitment"))?;
        if signed.body() != receipt.body() || !signed.verify_worker_sig() {
            return Err(bad_reply("receipt signature"));
        }
        Ok((signed, commit_sig, commit_pq))
    }

    fn sign_commitment(
        &self,
        receipt: &WorkerStreamReceipt,
    ) -> Result<Ed448Signature, WorkerSignerError> {
        let raw = self.conn.call(op::COMMITMENT, &receipt.to_bytes())?;
        let sig: [u8; SIGNATURE_LEN] = raw.try_into().map_err(|_| bad_reply("commitment"))?;
        Ok(Ed448Signature(sig))
    }

    fn solana_signer(&self) -> Arc<dyn Signer + Send + Sync> {
        Arc::clone(&self.solana) as Arc<dyn Signer + Send + Sync>
    }
}

/// The operator's Solana key as the daemon holds it: [`Signer::try_sign_message`] sends the
/// serialized message to the daemon, which signs it only under its [`SolanaTxPolicy`].
pub struct RemoteSolanaSigner {
    conn: Arc<RemoteConn>,
    pubkey: Address,
}

impl Signer for RemoteSolanaSigner {
    fn try_pubkey(&self) -> Result<Address, SignerError> {
        Ok(self.pubkey)
    }

    fn try_sign_message(&self, message: &[u8]) -> Result<Signature, SignerError> {
        let raw = self
            .conn
            .call(op::SOLANA_MESSAGE, message)
            .map_err(|e| SignerError::Custom(e.to_string()))?;
        let sig: [u8; 64] = raw
            .try_into()
            .map_err(|_| SignerError::Custom("signer returned a malformed signature".into()))?;
        EdVerifyingKey::from_bytes(self.pubkey.as_array())
            .and_then(|vk| vk.verify_strict(message, &EdSignature::from_bytes(&sig)))
            .map_err(|_| SignerError::Custom("signer returned an invalid signature".into()))?;
        Ok(Signature::from(sig))
    }

    fn is_interactive(&self) -> bool {
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::worker_signer::WorkerEd448PersistentConfig;
    use dregg_id::ed448::Ed448SigningKey;
    use dreggference_wire::col_dispute::dispute58::{open_statement_body, ScaleMode};
    use ed25519_dalek::Signer as _;
    use solana_instruction::{AccountMeta, Instruction};
    use solana_keypair::Keypair;
    use solana_transaction::Transaction;

    const PROGRAM: [u8; 32] = [0x0D; 32];
    const COURT: [u8; 32] = [0xC0; 32];
    const ED448_SEED: [u8; 57] = [0x71; 57];

    fn private_dir() -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        std::fs::set_permissions(dir.path(), std::fs::Permissions::from_mode(0o700)).unwrap();
        dir
    }

    fn policy() -> SolanaTxPolicy {
        SolanaTxPolicy::new(Address::new_from_array(PROGRAM), vec![Address::new_from_array(COURT)])
    }

    fn local_signer(dir: &Path, kp: &Keypair) -> LocalWorkerSigner {
        LocalWorkerSigner::open(
            kp.insecure_clone(),
            Some(WorkerEd448PersistentConfig {
                signing_key: Ed448SigningKey::from_seed(ED448_SEED),
                epoch: 3,
                pq_root: [0x9A; 32],
                journal_path: dir.join("signer.log"),
                max_entries: 64,
            }),
        )
        .unwrap()
    }

    fn spawn_with(dir: &Path, kp: &Keypair, edit: impl FnOnce(&mut SignerDaemonConfig)) -> SignerDaemonHandle {
        let mut cfg = SignerDaemonConfig::new(dir.join("signer.sock"), policy());
        edit(&mut cfg);
        SignerDaemon::bind(cfg, local_signer(dir, kp)).unwrap().spawn().unwrap()
    }

    fn request(op_code: u8, body: &[u8]) -> Vec<u8> {
        let mut req = REQUEST_MAGIC.to_vec();
        req.push(SIGNER_PROTOCOL_VERSION);
        req.push(op_code);
        req.extend_from_slice(body);
        req
    }

    /// Read until the daemon closes the connection; the bytes it sent before closing.
    fn read_to_close(stream: &mut UnixStream, within: Duration) -> Vec<u8> {
        stream.set_read_timeout(Some(within)).unwrap();
        let mut got = Vec::new();
        match stream.read_to_end(&mut got) {
            Ok(_) => got,
            Err(e) if e.kind() == io::ErrorKind::ConnectionReset => got,
            Err(e) => panic!("daemon kept the connection open past {within:?}: {e}"),
        }
    }

    fn ed448_receipt(keys: &WorkerPublicKeys, matrix_idx: u32, seq: u64, y: u8) -> WorkerStreamReceipt {
        keys.bind_receipt_keys(WorkerStreamReceipt {
            channel: [0xC7; 32],
            worker: Ed448SigningKey::from_seed([0x01; 57]).verifying_key(),
            model_id: 9,
            matrix_idx,
            m_rows: 4,
            seq,
            issued_slot: 10_000,
            query_root: [0x11; 32],
            ksk_root: [0x22; 32],
            y_root: [y; 32],
            b_star_root: [0x44; 32],
            fee: 1_000,
            signature: Ed448Signature([0u8; SIGNATURE_LEN]),
            pq: PqAttestation::UNSIGNED,
        })
        .unwrap()
    }

    /// The socket is `0600` in a private directory. Deleting the `set_permissions(0o600)` in
    /// `bind_socket` leaves it at `0777 & !umask`; deleting the directory check admits the
    /// world-writable directory; deleting the lock makes the second bind replace a live socket.
    #[test]
    fn signer_daemon_socket_is_0600_and_refuses_live_squatted_and_shared_paths() {
        let dir = private_dir();
        let kp = Keypair::new();
        let sock = dir.path().join("signer.sock");
        let handle = spawn_with(dir.path(), &kp, |_| {});
        let meta = std::fs::symlink_metadata(&sock).unwrap();
        assert!(meta.file_type().is_socket());
        assert_eq!(meta.mode() & 0o777, 0o600);
        assert_eq!(meta.uid(), effective_uid());

        let unkeyed = || LocalWorkerSigner::open(Keypair::new(), None).unwrap();
        let live = SignerDaemon::bind(SignerDaemonConfig::new(&sock, policy()), unkeyed());
        assert_eq!(live.err().unwrap().kind(), io::ErrorKind::AddrInUse, "a live daemon's socket was replaced");
        let ino = meta.ino();
        assert_eq!(std::fs::symlink_metadata(&sock).unwrap().ino(), ino);

        drop(handle);
        assert!(std::fs::symlink_metadata(&sock).is_err(), "a stopped daemon removes its socket");
        // A socket left by a dead daemon (lock free, owned by us) is replaced: nobody listens on the old one, and
        // somebody does on the new. Its inode number says nothing, since a file system may give it out again.
        drop(UnixListener::bind(&sock).unwrap());
        assert_eq!(UnixStream::connect(&sock).err().unwrap().kind(), io::ErrorKind::ConnectionRefused);
        let again = SignerDaemon::bind(SignerDaemonConfig::new(&sock, policy()), unkeyed()).unwrap();
        UnixStream::connect(&sock).unwrap();
        drop(again);

        let file = dir.path().join("plain.sock");
        std::fs::write(&file, b"not a socket").unwrap();
        let err = SignerDaemon::bind(SignerDaemonConfig::new(&file, policy()), unkeyed()).err().unwrap();
        assert_eq!(err.kind(), io::ErrorKind::AlreadyExists);
        assert_eq!(std::fs::read(&file).unwrap(), b"not a socket");

        let shared = tempfile::tempdir().unwrap();
        std::fs::set_permissions(shared.path(), std::fs::Permissions::from_mode(0o777)).unwrap();
        let err = SignerDaemon::bind(SignerDaemonConfig::new(shared.path().join("s.sock"), policy()), unkeyed())
            .err()
            .unwrap();
        assert_eq!(err.kind(), io::ErrorKind::PermissionDenied);
    }

    /// A peer whose kernel-reported uid is not on the allow list gets no byte back. Deleting the
    /// `allowed_uids.contains` check in `serve_connection` serves it the public keys.
    #[test]
    fn signer_daemon_drops_a_peer_whose_uid_is_not_allowed() {
        let dir = private_dir();
        let handle = spawn_with(dir.path(), &Keypair::new(), |cfg| {
            cfg.allowed_uids = BTreeSet::from([effective_uid().wrapping_add(1)]);
        });
        let mut raw = UnixStream::connect(handle.socket_path()).unwrap();
        assert_eq!(peer_uid(&raw).unwrap(), effective_uid());
        write_frame(&mut raw, &request(op::PUBLIC_KEYS, &[])).unwrap();
        assert!(read_to_close(&mut raw, Duration::from_secs(5)).is_empty());
        assert!(matches!(
            RemoteUnixWorkerSigner::connect(handle.socket_path()),
            Err(WorkerSignerError::Transport(_))
        ));
        // The worker refuses a daemon running as an unexpected user.
        let ok_dir = private_dir();
        let ok = spawn_with(ok_dir.path(), &Keypair::new(), |_| {});
        let err = RemoteUnixWorkerSigner::connect_as(ok.socket_path(), effective_uid().wrapping_add(1)).err().unwrap();
        assert!(matches!(err, WorkerSignerError::Transport(ref m) if m.contains("served by uid")), "{err}");
    }

    /// An announced frame above the limit and a frame stalled past the deadline both drop the
    /// peer without a reply; the daemon keeps serving. The oversized peer faces a 60 s frame
    /// deadline, so only the `n > max` check closes it within the 3 s window; deleting the frame
    /// deadline leaves the stalled peer open past its window.
    #[test]
    fn signer_daemon_drops_oversized_and_stalled_frames() {
        let patient_dir = private_dir();
        let patient = spawn_with(patient_dir.path(), &Keypair::new(), |cfg| {
            cfg.frame_timeout = Duration::from_secs(60);
        });
        let mut big = UnixStream::connect(patient.socket_path()).unwrap();
        big.write_all(&((MAX_REQUEST_FRAME as u32) + 1).to_le_bytes()).unwrap();
        assert!(read_to_close(&mut big, Duration::from_secs(3)).is_empty());

        let dir = private_dir();
        let handle = spawn_with(dir.path(), &Keypair::new(), |cfg| {
            cfg.frame_timeout = Duration::from_millis(300);
        });

        let mut slow = UnixStream::connect(handle.socket_path()).unwrap();
        let req = request(op::PUBLIC_KEYS, &[]);
        let mut framed = (req.len() as u32).to_le_bytes().to_vec();
        framed.extend_from_slice(&req);
        slow.write_all(&framed[..6]).unwrap();
        let started = Instant::now();
        assert!(read_to_close(&mut slow, Duration::from_secs(3)).is_empty());
        assert!(started.elapsed() < Duration::from_secs(2));

        // A malformed request is answered with a refusal and the connection stays usable.
        let mut ok = UnixStream::connect(handle.socket_path()).unwrap();
        write_frame(&mut ok, &request(0xEE, &[])).unwrap();
        let reply = read_frame(&mut ok, MAX_RESPONSE_FRAME, Duration::from_secs(3), Duration::from_secs(3))
            .unwrap()
            .unwrap();
        assert_eq!(&reply[..8], RESPONSE_MAGIC);
        assert_eq!(reply[9], STATUS_ERR);
        write_frame(&mut ok, &request(op::PUBLIC_KEYS, &[])).unwrap();
        let reply = read_frame(&mut ok, MAX_RESPONSE_FRAME, Duration::from_secs(3), Duration::from_secs(3))
            .unwrap()
            .unwrap();
        assert_eq!(reply[9], STATUS_OK);
        let keys = decode_public_keys(&mut Reader::new(&reply[HEADER_LEN..])).unwrap();
        assert_eq!(&keys, handle.public_keys());
    }

    /// The anti-equivocation decision is the daemon's: a second body for one `(channel,
    /// matrix_idx, seq)` is refused, before and after a daemon restart on the same journal; an
    /// identical retry gets the cached signature; another matrix of the same seq is its own slot.
    #[test]
    fn signer_daemon_refuses_equivocation_across_a_restart() {
        let dir = private_dir();
        let kp = Keypair::new();
        let handle = spawn_with(dir.path(), &kp, |_| {});
        let remote = RemoteUnixWorkerSigner::connect(handle.socket_path()).unwrap();
        let keys = remote.public_keys().clone();
        assert_eq!(&keys, handle.public_keys());
        assert_eq!(keys.ed448.unwrap().verifying_key, Ed448SigningKey::from_seed(ED448_SEED).verifying_key());
        assert_eq!(keys.address(), kp.pubkey());

        let rc = ed448_receipt(&keys, 2, 42, 0x33);
        let (signed, sig, pq) = remote.sign_receipt_and_commitment(rc).unwrap();
        assert!(signed.verify_worker_sig());
        assert_eq!(signed.digest(), rc.digest());
        assert_eq!(pq.pk, keys.mldsa44_pk);
        assert_eq!(remote.sign_receipt_and_commitment(rc).unwrap().1, sig);
        let equivocation = ed448_receipt(&keys, 2, 42, 0x34);
        let refused = Err(WorkerSignerError::EquivocationRefused { channel: rc.channel, seq: 42 });
        assert_eq!(remote.sign_receipt_and_commitment(equivocation).map(|r| r.1), refused);
        assert_eq!(remote.sign_commitment(&equivocation), refused);
        remote.sign_receipt_and_commitment(ed448_receipt(&keys, 3, 42, 0x34)).unwrap();

        drop(remote);
        drop(handle);
        let handle = spawn_with(dir.path(), &kp, |_| {});
        let remote = RemoteUnixWorkerSigner::connect(handle.socket_path()).unwrap();
        assert_eq!(remote.sign_receipt_and_commitment(equivocation).map(|r| r.1), refused);
        assert_eq!(remote.sign_receipt_and_commitment(rc).unwrap().1, sig);
    }

    /// Each op signs only a statement naming the daemon's own keys, and the worker verifies what it
    /// gets back.
    #[test]
    fn signer_daemon_signs_only_statements_naming_its_own_keys() {
        let dir = private_dir();
        let kp = Keypair::new();
        let handle = spawn_with(dir.path(), &kp, |_| {});
        let remote = RemoteUnixWorkerSigner::connect(handle.socket_path()).unwrap();
        let keys = remote.public_keys().clone();

        let receipt = StreamReceipt {
            tab: [0x10; 32],
            worker: keys.ed25519,
            model_id: 1,
            matrix_idx: 0,
            m_rows: 1,
            seq: 7,
            issued_slot: 500,
            query_root: [1; 32],
            ksk_root: [2; 32],
            y_root: [3; 32],
            b_star_root: [4; 32],
            fee: 10,
        };
        let signed = remote.sign_stream_receipt(receipt).unwrap();
        assert!(signed.verify_worker_sig());
        assert_eq!(signed.pq.pk_hash(dreggference_wire::receipt::sha256), keys.mldsa44_pk_hash());
        let foreign = StreamReceipt { worker: Keypair::new().pubkey().to_bytes(), ..receipt };
        assert_eq!(remote.sign_stream_receipt(foreign), Err(WorkerSignerError::WorkerKeyMismatch));

        let court = Address::new_from_array(COURT);
        let body = |worker: &[u8; 32]| {
            open_statement_body(ScaleMode::ColMaxNorm7Int, 0, &[5; 32], worker, &[6; 32], &[7; 32], &[8; 32], &[9; 32], &[10; 32], &[11; 32], 1, 128, 128, 64)
        };
        let sigs = remote.sign_packed_row_opens(&court, &[body(&keys.ed25519), body(&keys.ed25519)]).unwrap();
        let vk = EdVerifyingKey::from_bytes(&keys.ed25519).unwrap();
        let msg = open_statement_message(sha256v, court.as_array(), &body(&keys.ed25519));
        vk.verify_strict(&msg, &EdSignature::from_bytes(&sigs[1])).unwrap();
        let stranger = Keypair::new().pubkey().to_bytes();
        assert!(matches!(
            remote.sign_packed_row_opens(&court, &[body(&keys.ed25519), body(&stranger)]),
            Err(WorkerSignerError::Refused(_))
        ));

        let payload = WorkerAdvertPayload {
            cluster_genesis: [0; 32],
            program_id: PROGRAM,
            operator_pubkey: keys.ed25519,
            endpoint_url: "http://127.0.0.1:9".into(),
            model_id: 1,
            manifest_root: [0x21; 32],
            hosted_layers: crate::worker_discovery::HostedLayers::full_range(1),
            col_shard_assignment: None,
            min_unit_price: 0,
            max_packed_rows: 4,
            load_permille: 0,
            announced_slot: 1,
        };
        remote.sign_worker_advert(payload.clone()).unwrap().verify_signatures().unwrap();
        let other = WorkerAdvertPayload { operator_pubkey: stranger, ..payload };
        assert!(matches!(remote.sign_worker_advert(other), Err(WorkerSignerError::Refused(_))));

        let mut foreign_ed448 = ed448_receipt(&keys, 0, 1, 0x55);
        foreign_ed448.worker = Ed448SigningKey::from_seed([0x02; 57]).verifying_key();
        assert_eq!(
            remote.sign_receipt_and_commitment(foreign_ed448).map(|r| r.1),
            Err(WorkerSignerError::WorkerKeyMismatch)
        );
    }

    fn claim_ix(payer: &Address) -> Instruction {
        Instruction {
            program_id: Address::new_from_array(PROGRAM),
            accounts: vec![AccountMeta::new(Address::new_unique(), false), AccountMeta::new(*payer, true)],
            data: vec![dreggference_wire::tab_escrow::ix::CLAIM_PQ_TAB_TICKS, 1, 2, 3],
        }
    }

    fn message(payer: &Address, ixs: &[Instruction]) -> Vec<u8> {
        Message::new(ixs, Some(payer)).serialize()
    }

    /// The operator key signs only worker transactions as fee payer. Each refused case below is
    /// what the matching branch of `SolanaTxPolicy::check` guards: deleting the program allow list
    /// signs the system transfer, deleting the opcode lists signs `OPEN_PQ_TAB` / `OPEN_DISPUTE`,
    /// deleting the price cap signs the 10^9 price, and so on.
    #[test]
    fn signer_daemon_solana_policy_signs_worker_transactions_only() {
        let p = policy();
        let me = Address::new_unique();
        let budget = |data: Vec<u8>| Instruction {
            program_id: solana_compute_budget_interface::id(),
            accounts: vec![],
            data,
        };
        let limit = dreggference_sdk::ix_compute_unit_limit(200_000);
        let ata = dreggference_sdk::ix_create_associated_token_account_idempotent(
            &me,
            &Address::new_unique(),
            &Address::new_unique(),
            &Address::new_unique(),
        );
        let court_ix = |op_code: u8| Instruction {
            program_id: Address::new_from_array(COURT),
            accounts: vec![AccountMeta::new(Address::new_unique(), false), AccountMeta::new_readonly(me, true)],
            data: vec![op_code],
        };
        for ok in [
            vec![limit.clone(), claim_ix(&me)],
            vec![budget([3].into_iter().chain(50_000u64.to_le_bytes()).collect()), ata.clone(), claim_ix(&me)],
            vec![court_ix(d58_op::WORKER_OPEN_Y)],
            vec![court_ix(d58_op::CLOSE_DISPUTE)],
        ] {
            p.check(&me, &message(&me, &ok)).unwrap();
        }
        let transfer = solana_system_interface::instruction::transfer(&me, &Address::new_unique(), 1);
        let mut open_tab = claim_ix(&me);
        open_tab.data[0] = dreggference_wire::tab_escrow::ix::OPEN_PQ_TAB;
        let stranger = Address::new_unique();
        for (bad, why) in [
            (message(&me, &[transfer]), "allow list"),
            (message(&me, &[open_tab]), "not a worker instruction"),
            (message(&me, &[court_ix(d58_op::OPEN_DISPUTE)]), "not a worker move"),
            (message(&me, &[budget([3].into_iter().chain(1_000_000_000u64.to_le_bytes()).collect())]), "price"),
            (message(&me, &[ata.clone()]), "only for a CLAIM_PQ_TAB_TICKS"),
            (message(&stranger, &[claim_ix(&me)]), "fee payer"),
            ([message(&me, &[claim_ix(&me)]), vec![0]].concat(), "legacy Solana message"),
        ] {
            let err = p.check(&me, &bad).unwrap_err();
            assert!(err.contains(why), "{why}: {err}");
        }

        // Through the daemon: a real transaction signs, a transfer is refused, and the sliding
        // signing budget holds.
        let dir = private_dir();
        let kp = Keypair::new();
        let handle = spawn_with(dir.path(), &kp, |cfg| cfg.max_solana_signatures_per_minute = 2);
        let remote = RemoteUnixWorkerSigner::connect(handle.socket_path()).unwrap();
        let sol = remote.solana_signer();
        let payer = kp.pubkey();
        let mut tx = Transaction::new_unsigned(Message::new(&[limit, claim_ix(&payer)], Some(&payer)));
        tx.try_sign(&[&*sol], solana_hash::Hash::new_from_array([7; 32])).unwrap();
        tx.verify().unwrap();
        let theft = message(&payer, &[solana_system_interface::instruction::transfer(&payer, &stranger, 1)]);
        let err = sol.try_sign_message(&theft).unwrap_err().to_string();
        assert!(err.contains("allow list"), "{err}");
        sol.try_sign_message(&message(&payer, &[claim_ix(&payer)])).unwrap();
        let err = sol.try_sign_message(&message(&payer, &[claim_ix(&payer)])).unwrap_err().to_string();
        assert!(err.contains("rate limit"), "{err}");
        // The local key signs the same bytes to the same signature.
        let local = ed25519_dalek::SigningKey::from_bytes(&kp.to_bytes()[..32].try_into().unwrap());
        assert_eq!(tx.signatures[0].as_ref(), local.sign(&tx.message_data()).to_bytes());
    }

    fn lcg(s: &mut u64) -> u64 {
        *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        *s >> 33
    }

    /// A real `WorkerHttpServer` signing through `signer-daemon` over the Unix socket serves paid
    /// packed `DRGBIN01` queries. The client pins the daemon's Ed448, Ed25519 and `ML-DSA-44` keys
    /// and accepts every receipt (`VerifiedReceipt::verify` with the `ML-DSA-44` pin, the journaled
    /// commitment, every row's `DRGD58OP1` open signature), and pays a tick per answer. The
    /// worker's advert and commitment API also go through the daemon, which keeps refusing an
    /// equivocating commitment.
    #[test]
    fn signer_daemon_backed_worker_serves_receipts_the_client_verifies() {
        use crate::bonsai_engine::{
            ptq1_workers_from_bonsai_weights, BonsaiProjectionBackend, BonsaiPtq1Weight, BonsaiRunConfig,
            BonsaiWeightQuant, DrgBinPackedConfig, DrgBinTabPayer, TcpDarkPouwWorkerBackend,
        };
        use crate::http_node::{WorkerHttpServer, WorkerServeConfig, STREAM_CRS};
        use crate::inference::SecurityTier;
        use dark_pouw::stream_reinspire::StreamParams;

        const DIM_K: usize = 256;
        const DIM_N: usize = 128;
        const ROWS: usize = 4;
        let mut seed = 0xC0_DE_FE_ED;
        let mut raw = Vec::with_capacity(DIM_N * (DIM_K / 128) * 28);
        for col in 0..DIM_N {
            for _ in 0..DIM_K / 128 {
                raw.extend((0..26).map(|_| (lcg(&mut seed) % 243) as u8));
                raw.extend_from_slice(&[0x3000u16, 0x3400, 0x3600][col % 3].to_le_bytes());
            }
        }
        let w = BonsaiPtq1Weight {
            name: "blk.0.ffn_up.weight".into(),
            k: DIM_K,
            n: DIM_N,
            rotated: true,
            quant: BonsaiWeightQuant::Ptq1_0,
            raw_blocks: raw,
        };

        let dir = private_dir();
        let kp = Keypair::new();
        let daemon = spawn_with(dir.path(), &kp, |_| {});
        let signer = Arc::new(RemoteUnixWorkerSigner::connect(daemon.socket_path()).unwrap());
        let keys = signer.public_keys().clone();
        let params = StreamParams::insecure_test(128);
        let srv = WorkerHttpServer::start_with_signer(
            "127.0.0.1:0",
            WorkerServeConfig {
                program_id: Address::new_from_array(PROGRAM),
                model_id: 2,
                weights: ptq1_workers_from_bonsai_weights(&[&w]).unwrap().remove(0),
                extra_matrices: Vec::new(),
                security: SecurityTier::Everyday80,
                stream_params_override: Some(params),
                cluster_genesis: [0u8; 32],
                crs_epoch: 0,
                fee_per_prompt: 250,
                rpc_url: None,
                defense_cache_capacity: 4096,
                journal_base: Some(dir.path().join("worker.log")),
            },
            signer,
        )
        .unwrap();
        assert_eq!(srv.worker_ed25519_pubkey(), kp.pubkey().to_bytes());
        assert_eq!(srv.ed448_verifying_key(), Some(Ed448SigningKey::from_seed(ED448_SEED).verifying_key()));
        srv.prepare_packed_layers(ROWS).unwrap();

        let (tab_payer, tab_verifier) = DrgBinTabPayer::ephemeral_os_seeded(256, 1_000).unwrap();
        srv.register_tab_verifier(tab_verifier, tab_payer.session_payer()).unwrap();
        let mut client = TcpDarkPouwWorkerBackend::connect_drgbin(
            &srv.base_url(),
            BonsaiRunConfig {
                security: SecurityTier::Everyday80,
                stream_params_override: Some(params),
                chunk_w: 8,
                decayed_ef: true,
                act_bits: 10,
                stream_lm_head: false,
                crs_seed: STREAM_CRS,
                max_session_rows: 64,
                packed_batch_rows: ROWS,
            },
            keys.ed448.unwrap().verifying_key.0,
            keys.ed25519,
            Some(srv.manifest_root()),
            DrgBinPackedConfig {
                channel: [0xCA; 32],
                user_pk: [0xD2; 32],
                deposit_cap: 1_000_000,
                fee_per_query: 1_000,
                court_id: Address::new_from_array(COURT),
                client_ed448_sk: Ed448SigningKey::from_seed([0x92; 57]),
                current_slot: 50_000,
                max_slot_skew: 32,
                expected_mldsa44_pk_hash: Some(keys.mldsa44_pk_hash()),
                retain_honest_evidence: true,
            },
        )
        .unwrap();
        client.enable_drgbin_tab_payer(tab_payer).unwrap();
        client.register_drgbin_weights(&[&w]).unwrap();
        client.prepare_all_parallel(&[&w]).unwrap();
        let mut x_seed = 0x5EED_0001;
        for _ in 0..2 {
            client.begin_step(ROWS).unwrap();
            let x: Vec<f32> = (0..ROWS * DIM_K)
                .map(|_| (lcg(&mut x_seed) % 2_401) as f32 / 1_000.0 - 1.2)
                .collect();
            client.project_rotated(&w, &x, ROWS).unwrap();
        }
        let stats = client.stats();
        assert!(stats.packed_queries >= 2, "{stats:?}");
        assert_eq!(stats.verified_stream_receipts, stats.packed_queries);
        assert_eq!((stats.rejected_queries, stats.tab_ticks_blocked), (0, 0));
        assert_eq!(stats.tab_ticks_released as usize, stats.packed_queries);
        let evidence = client.honest_packed_evidence();
        let ev = &evidence[0];
        assert_eq!(ev.worker_receipt.worker, keys.ed448.unwrap().verifying_key);
        assert_eq!(ev.worker_receipt.mldsa44_pk_hash(), keys.mldsa44_pk_hash());
        assert_eq!(ev.attested_fraud_proof(&[]).verify(), Ok(()));
        assert_eq!(ev.per_row_d58_open_sigs.len(), ROWS);

        let advert = srv.signed_worker_advert().unwrap();
        advert.verify_signatures().unwrap();
        assert_eq!(advert.payload.operator_pubkey, keys.ed25519);

        // The worker's own commitment API reaches the same journal: the answered receipt is
        // idempotent, a second body for its slot is refused.
        let rc = ev.worker_receipt;
        assert_eq!(srv.sign_ed448_commitment(&rc).unwrap().0, ev.ed448_commitment_sig);
        let mut forged = rc;
        forged.y_root[0] ^= 1;
        assert_eq!(
            srv.sign_ed448_commitment(&forged),
            Err(WorkerSignerError::EquivocationRefused { channel: rc.channel, seq: rc.seq })
        );
    }
}
