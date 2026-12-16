//! Process mesh: three custodians fully connected, each linked to the client (parent) and, in Mode B, to the
//! miner. Every frame is length-prefixed; every byte written and read is counted per link and attributed to the
//! current protocol stage as online or offline (dealer correlations) traffic.
//!
//! A [`Link`] is a pair of frame halves. Over `UnixStream` (same host) the halves are the plain length-prefixed
//! framing; over TCP ([`tcp`], separate hosts) they are the directional ChaCha20-Poly1305 channels set up by a
//! mutually authenticated handshake. Both count the same logical bytes (`8 + payload` per frame), so [`StageStat`]
//! and [`Mesh::peer_bytes`] do not depend on the transport.

use dark_nonlin::aes_ggm::Aes128;
use dark_nonlin::field61::fp61_reduce128;
use dark_nonlin::turboshake::turboshake256;
use std::collections::BTreeMap;
use std::io::Read;
#[cfg(unix)]
use std::io::{IoSlice, Write};
#[cfg(unix)]
use std::os::unix::net::{UnixListener, UnixStream};
#[cfg(unix)]
use std::path::Path;
use std::sync::mpsc::{self, Receiver, SyncSender};
use std::sync::{Mutex, OnceLock};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

pub const MAX_FRAME: usize = 64 << 20;

pub mod tcp;

/// Write an 8-byte little-endian length prefix followed by `payload` using `write_vectored` (1 syscall in the common
/// case, handling partial writes and `EINTR`).
#[cfg(unix)]
fn write_framed<W: Write>(w: &mut W, payload: &[u8]) -> std::io::Result<()> {
    if payload.len() > MAX_FRAME { return Err(std::io::Error::new(std::io::ErrorKind::InvalidInput, "oversized frame")); }
    let hdr = (payload.len() as u64).to_le_bytes();
    let total = 8 + payload.len();
    let mut off = 0usize;
    while off < total {
        let n = if off < 8 {
            let bufs = [IoSlice::new(&hdr[off..]), IoSlice::new(payload)];
            w.write_vectored(&bufs)
        } else {
            w.write(&payload[off - 8..])
        };
        match n {
            Ok(0) => return Err(std::io::Error::new(std::io::ErrorKind::WriteZero, "failed to write framed payload")),
            Ok(k) => off += k,
            Err(ref e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(e),
        }
    }
    Ok(())
}

/// Process-wide OS-seeded CSPRNG (`AES-128-CTR` keyed once from `/dev/urandom`): avoids reopening `/dev/urandom` on
/// every PCG sacrifice or ephemeral coin call.
pub fn os_random_32() -> [u8; 32] {
    static RNG: OnceLock<Mutex<Stream>> = OnceLock::new();
    let mut g = RNG
        .get_or_init(|| {
            let mut seed = [0u8; 32];
            std::fs::File::open("/dev/urandom").and_then(|mut f| f.read_exact(&mut seed)).expect("urandom");
            Mutex::new(Stream::new(&seed, "bonsai3proc/os-csprng/v1", 0))
        })
        .lock()
        .unwrap();
    let mut out = [0u8; 32];
    out[..16].copy_from_slice(&g.block());
    out[16..].copy_from_slice(&g.block());
    out
}

/// Receiving half of a link: returns one whole frame payload (at most [`MAX_FRAME`] bytes).
pub trait FrameRead: Send + Sync {
    fn read_frame(&mut self) -> std::io::Result<Vec<u8>>;
}

/// Sending half of a link: writes one whole frame payload (at most [`MAX_FRAME`] bytes).
pub trait FrameWrite: Send + Sync {
    fn write_frame(&mut self, payload: &[u8]) -> std::io::Result<()>;
}

#[cfg(unix)]
impl FrameRead for UnixStream {
    fn read_frame(&mut self) -> std::io::Result<Vec<u8>> {
        let mut l = [0u8; 8];
        self.read_exact(&mut l)?;
        let len = u64::from_le_bytes(l);
        if len > MAX_FRAME as u64 { return Err(std::io::Error::new(std::io::ErrorKind::InvalidData, "oversized frame")); }
        let mut buf = vec![0u8; len as usize];
        self.read_exact(&mut buf)?;
        Ok(buf)
    }
}

#[cfg(unix)]
impl FrameWrite for UnixStream {
    fn write_frame(&mut self, payload: &[u8]) -> std::io::Result<()> {
        write_framed(self, payload)
    }
}

pub struct Link {
    r: Box<dyn FrameRead>,
    w: Option<Box<dyn FrameWrite>>,
    /// Authenticated links abort the session through [`run_wire_session`] ([`WireError::Transport`]) on a failed
    /// read or write instead of panicking.
    authenticated: bool,
    pub sent: u64,
    pub recv: u64,
}

impl Link {
    #[cfg(unix)]
    pub fn new(s: UnixStream) -> std::io::Result<Self> {
        Ok(Self::from_halves(Box::new(s.try_clone()?), Box::new(s), false))
    }

    pub fn from_halves(w: Box<dyn FrameWrite>, r: Box<dyn FrameRead>, authenticated: bool) -> Self {
        Self { r, w: Some(w), authenticated, sent: 0, recv: 0 }
    }

    pub fn is_authenticated(&self) -> bool {
        self.authenticated
    }

    pub fn send(&mut self, payload: &[u8]) -> std::io::Result<()> {
        self.w.as_mut().expect("link writer moved").write_frame(payload)?;
        self.sent += 8 + payload.len() as u64;
        Ok(())
    }

    pub fn recv(&mut self) -> std::io::Result<Vec<u8>> {
        let buf = self.r.read_frame()?;
        self.recv += 8 + buf.len() as u64;
        Ok(buf)
    }
}

struct WriteJob {
    payload: Vec<u8>,
    delay_us: u64,
}

/// Persistent writer worker for one peer link: spawned once in [`Mesh::start`] and joined in [`Drop`], avoiding
/// per-round `std::thread::scope` OS thread creation while still writing concurrently with reads so large frames
/// never deadlock on small `AF_UNIX` socket buffers.
struct PeerWriter {
    tx: Option<SyncSender<WriteJob>>,
    done: Mutex<Receiver<std::io::Result<()>>>,
    handle: Option<JoinHandle<()>>,
}

impl PeerWriter {
    fn spawn(mut w: Box<dyn FrameWrite>) -> Self {
        let (tx, rx) = mpsc::sync_channel::<WriteJob>(1);
        let (done_tx, done_rx) = mpsc::sync_channel::<std::io::Result<()>>(1);
        let handle = std::thread::spawn(move || {
            while let Ok(job) = rx.recv() {
                if job.delay_us > 0 {
                    std::thread::sleep(Duration::from_micros(job.delay_us));
                }
                let res = w.write_frame(&job.payload);
                if done_tx.send(res).is_err() {
                    break;
                }
            }
        });
        Self { tx: Some(tx), done: Mutex::new(done_rx), handle: Some(handle) }
    }
}

impl Drop for PeerWriter {
    fn drop(&mut self) {
        drop(self.tx.take());
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

#[cfg(unix)]
fn connect_retry(path: &Path) -> std::io::Result<UnixStream> {
    let t = Instant::now();
    loop {
        match UnixStream::connect(path) {
            Ok(s) => return Ok(s),
            Err(e) if t.elapsed() < Duration::from_secs(60) => {
                let _ = e;
                std::thread::sleep(Duration::from_millis(5));
            }
            Err(e) => return Err(e),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Traffic {
    Online,
    Offline,
}

#[derive(Clone, Debug, Default)]
pub struct StageStat {
    pub online_sent: u64,
    pub offline_sent: u64,
    pub rounds: u64,
    pub ms: f64,
    pub calls: u64,
    /// Every exchange that sends or receives, online or offline (`rounds` counts the online ones only).
    pub exchanges: u64,
}

/// Injected one-way latency per message, in microseconds, read once from `BONSAI3P_DELAY_ONLINE_US` and
/// `BONSAI3P_DELAY_OFFLINE_US` (default 0): the writer sleeps before sending, so a round costs at least the delay. For
/// timing under a network latency on loopback; it does not change any message.
pub fn injected_delay_us(kind: Traffic) -> u64 {
    static D: std::sync::OnceLock<(u64, u64)> = std::sync::OnceLock::new();
    let (on, off) = *D.get_or_init(|| {
        let r = |k: &str| std::env::var(k).ok().map(|v| v.parse().expect("delay in microseconds")).unwrap_or(0);
        (r("BONSAI3P_DELAY_ONLINE_US"), r("BONSAI3P_DELAY_OFFLINE_US"))
    });
    match kind {
        Traffic::Online => on,
        Traffic::Offline => off,
    }
}

/// The messages of independent sub-protocol steps that share one network round: each step queues what it sends
/// ([`RoundFrames::send`]) and announces what it receives ([`RoundFrames::expect`]); [`Mesh::exchange_frames`] then
/// moves all of them in one exchange. Every custodian queues the steps in the same order, so the `k`-th message a
/// peer packs for us is the `k`-th we expect from it.
#[derive(Default)]
pub struct RoundFrames {
    out: [Vec<Vec<u8>>; 3],
    want: [usize; 3],
}

impl RoundFrames {
    pub fn send(&mut self, j: usize, msg: Vec<u8>) {
        self.out[j].push(msg);
    }

    /// One more message from peer `j`; the returned ticket redeems it in [`RoundReplies::take`].
    pub fn expect(&mut self, j: usize) -> (usize, usize) {
        self.want[j] += 1;
        (j, self.want[j] - 1)
    }

    pub fn is_empty(&self) -> bool {
        self.out.iter().all(Vec::is_empty) && self.want.iter().all(|&w| w == 0)
    }

    /// `len (u64 LE) || bytes` per message.
    fn pack(parts: &[Vec<u8>]) -> Vec<u8> {
        let mut f = Vec::with_capacity(parts.iter().map(|p| 8 + p.len()).sum());
        for p in parts {
            f.extend_from_slice(&(p.len() as u64).to_le_bytes());
            f.extend_from_slice(p);
        }
        f
    }

    /// Exactly `count` length-prefixed messages filling the whole frame.
    fn unpack(frame: &[u8], count: usize) -> Result<Vec<Vec<u8>>, WireError> {
        let mut out = Vec::with_capacity(count);
        let mut at = 0usize;
        for _ in 0..count {
            let head = frame.get(at..at + 8).ok_or(WireError::InvalidLength)?;
            let len = u64::from_le_bytes(head.try_into().unwrap());
            let end = usize::try_from(len).ok().and_then(|l| (at + 8).checked_add(l)).ok_or(WireError::InvalidLength)?;
            out.push(frame.get(at + 8..end).ok_or(WireError::InvalidLength)?.to_vec());
            at = end;
        }
        if at != frame.len() {
            return Err(WireError::InvalidLength);
        }
        Ok(out)
    }
}

/// The messages received by [`Mesh::exchange_frames`].
pub struct RoundReplies {
    parts: [Vec<Option<Vec<u8>>>; 3],
}

impl RoundReplies {
    /// The message of a ticket from [`RoundFrames::expect`] (each ticket once).
    pub fn take(&mut self, (j, k): (usize, usize)) -> Vec<u8> {
        self.parts[j][k].take().expect("RoundReplies::take: ticket redeemed twice")
    }
}

/// One custodian's endpoints.
pub struct Mesh {
    pub id: usize,
    writers: [Option<PeerWriter>; 3],
    pub peers: [Option<Link>; 3],
    pub client: Link,
    pub miner: Option<Link>,
    pub stats: BTreeMap<String, StageStat>,
    pub stage: String,
    stage_t0: Instant,
}

impl Mesh {
    /// Three role-local meshes connected by Unix socket pairs for the in-process protocol.
    #[cfg(unix)]
    pub fn local_three() -> std::io::Result<(Vec<Mesh>, Vec<Link>)> {
        let mut roles = Vec::new();
        let mut clients = Vec::new();
        for id in 0..3 {
            let (left, right) = UnixStream::pair()?;
            clients.push(Link::new(left)?);
            roles.push(Self { id, writers: Default::default(), peers: Default::default(),
                client: Link::new(right)?, miner: None, stats: BTreeMap::new(),
                stage: "setup".into(), stage_t0: Instant::now() });
        }
        for a in 0..3 {
            for b in a+1..3 {
                let (left, right) = UnixStream::pair()?;
                for (i, j, socket) in [(a,b,left), (b,a,right)] {
                    let mut link = Link::new(socket)?;
                    roles[i].writers[j] = Some(PeerWriter::spawn(link.w.take().unwrap()));
                    roles[i].peers[j] = Some(link);
                }
            }
        }
        Ok((roles, clients))
    }

    /// Bind `peer{id}.sock`, connect to lower ids, accept higher ids, then connect to the client and, if
    /// `miner` is set, to the miner.
    #[cfg(unix)]
    pub fn start(id: usize, dir: &Path, miner: bool) -> std::io::Result<Self> {
        let peer_l = UnixListener::bind(dir.join(format!("peer{id}.sock")))?;
        let mut peers: [Option<Link>; 3] = [None, None, None];
        for j in 0..id {
            let mut l = Link::new(connect_retry(&dir.join(format!("peer{j}.sock")))?)?;
            l.send(&[id as u8])?;
            peers[j] = Some(l);
        }
        for _ in id + 1..3 {
            let (s, _) = peer_l.accept()?;
            let mut l = Link::new(s)?;
            let peer = l.recv()?;
            if peer.len() != 1 || peer[0] as usize <= id || peer[0] >= 3 || peers[peer[0] as usize].is_some() {
                return Err(std::io::Error::new(std::io::ErrorKind::InvalidData, "invalid peer id"));
            }
            let j = peer[0] as usize;
            peers[j] = Some(l);
        }
        let mut client = Link::new(connect_retry(&dir.join("client.sock"))?)?;
        client.send(&[id as u8])?;
        let miner = if miner {
            let mut m = Link::new(connect_retry(&dir.join("miner.sock"))?)?;
            m.send(&[id as u8])?;
            Some(m)
        } else {
            None
        };
        Ok(Self::assemble(id, peers, client, miner))
    }

    /// Spawn the persistent writer of every peer link.
    fn assemble(id: usize, mut peers: [Option<Link>; 3], client: Link, miner: Option<Link>) -> Self {
        let mut writers: [Option<PeerWriter>; 3] = [None, None, None];
        for j in 0..3 {
            if let Some(l) = peers[j].as_mut() {
                writers[j] = Some(PeerWriter::spawn(l.w.take().unwrap()));
            }
        }
        Self { id, peers, writers, client, miner, stats: BTreeMap::new(), stage: "setup".into(), stage_t0: Instant::now() }
    }

    pub fn set_stage(&mut self, s: &str) {
        let ms = self.stage_t0.elapsed().as_secs_f64() * 1e3;
        let prev = std::mem::replace(&mut self.stage, s.to_string());
        let e = self.stats.entry(prev).or_default();
        e.ms += ms;
        e.calls += 1;
        self.stage_t0 = Instant::now();
    }

    fn account(&mut self, bytes: u64, kind: Traffic) {
        let e = self.stats.entry(self.stage.clone()).or_default();
        match kind {
            Traffic::Online => e.online_sent += bytes,
            Traffic::Offline => e.offline_sent += bytes,
        }
    }

    pub fn round(&mut self) {
        self.stats.entry(self.stage.clone()).or_default().rounds += 1;
    }

    /// Each member commits before either opens its OS contribution.
    pub fn pair_seeds(&mut self) -> Result<[[u8; 32]; 3], String> {
        let mut seeds = [[0; 32]; 3];
        for peer in 0..3 {
            if peer == self.id { continue; }
            let me = self.id;
            let mine = os_random_32();
            let hash = |label: &[u8], id: usize, coins: &[u8]| {
                let mut bytes = label.to_vec();
                bytes.extend([peer.min(me) as u8, peer.max(me) as u8, id as u8]);
                bytes.extend(coins);
                let mut digest = [0; 32];
                turboshake256(&bytes, 0x1f, &mut digest);
                digest
            };
            let commit = hash(b"custody/pair-commit/v1", self.id, &mine);
            let mut swap = |msg: &[u8]| self.exchange(vec![(peer, msg.to_vec())], &[peer], Traffic::Offline).pop().unwrap();
            let commitment = swap(&commit);
            let other = swap(&mine);
            if other.len() != 32 || commitment != hash(b"custody/pair-commit/v1", peer, &other) {
                return Err("pair contribution failed authentication".into());
            }
            let mut combined = mine;
            for (out,x) in combined.iter_mut().zip(other) { *out ^= x; }
            seeds[peer] = hash(b"custody/pair-seed/v1", 3, &combined);
        }
        Ok(seeds)
    }


    /// Send to some peers and receive from some peers concurrently (no deadlock on large frames), reusing the
    /// persistent per-peer writer threads spawned in [`Mesh::start`].
    pub fn exchange(&mut self, sends: Vec<(usize, Vec<u8>)>, recv_from: &[usize], kind: Traffic) -> Vec<Vec<u8>> {
        let total: u64 = sends.iter().map(|(_, b)| 8 + b.len() as u64).sum();
        self.account(total, kind);
        if !sends.is_empty() || !recv_from.is_empty() {
            self.stats.entry(self.stage.clone()).or_default().exchanges += 1;
            if kind == Traffic::Online {
                self.round();
            }
        }
        let delay = injected_delay_us(kind);
        let id = self.id;
        let mut dispatched = [false; 3];
        for (j, payload) in sends {
            assert!(!dispatched[j], "Mesh::exchange: duplicate send to peer {j}");
            let link = self.peers[j].as_mut().expect("missing peer link");
            link.sent += 8 + payload.len() as u64;
            let w = self.writers[j].as_ref().expect("missing peer writer");
            w.tx.as_ref().unwrap().send(WriteJob { payload, delay_us: delay }).expect("peer writer send");
            dispatched[j] = true;
        }
        let mut out: [Option<Vec<u8>>; 3] = [None, None, None];
        for &j in recv_from {
            let link = self.peers[j].as_mut().expect("missing peer link");
            out[j] = Some(match link.recv() {
                Ok(b) => b,
                // a forged, replayed, reordered or truncated frame, or a dead peer past the read timeout
                Err(_) if link.is_authenticated() => std::panic::resume_unwind(Box::new(WireError::Transport)),
                Err(e) => panic!("custodian {id}: read from {j}: {e}"),
            });
        }
        for j in 0..3 {
            if dispatched[j] {
                let res = self.writers[j].as_ref().unwrap().done.lock().unwrap().recv().expect("peer writer exited");
                if let Err(e) = res {
                    if self.peers[j].as_ref().is_some_and(Link::is_authenticated) {
                        std::panic::resume_unwind(Box::new(WireError::Transport));
                    }
                    panic!("peer write: {e:?}");
                }
            }
        }
        recv_from.iter().map(|&j| out[j].take().unwrap()).collect()
    }

    pub fn send_to(&mut self, j: usize, b: Vec<u8>, kind: Traffic) {
        self.exchange(vec![(j, b)], &[], kind);
    }

    pub fn recv_from(&mut self, j: usize, kind: Traffic) -> Vec<u8> {
        self.exchange(Vec::new(), &[j], kind).pop().unwrap()
    }

    /// One [`Mesh::exchange`] carrying every message queued in `frames`: one frame per peer holding that peer's
    /// messages in queue order, and one frame received from every peer that `frames` expects messages from.
    pub fn exchange_frames(&mut self, frames: RoundFrames, kind: Traffic) -> RoundReplies {
        let RoundFrames { out, want } = frames;
        let sends: Vec<(usize, Vec<u8>)> = out.into_iter().enumerate().filter(|(_, parts)| !parts.is_empty()).map(|(j, parts)| (j, RoundFrames::pack(&parts))).collect();
        let from: Vec<usize> = (0..3).filter(|&j| want[j] > 0).collect();
        let got = self.exchange(sends, &from, kind);
        let mut parts: [Vec<Option<Vec<u8>>>; 3] = Default::default();
        for (&j, frame) in from.iter().zip(got) {
            parts[j] = wire_value(RoundFrames::unpack(&frame, want[j])).into_iter().map(Some).collect();
        }
        RoundReplies { parts }
    }

    pub fn peer_bytes(&self) -> [(u64, u64); 3] {
        std::array::from_fn(|j| self.peers[j].as_ref().map(|l| (l.sent, l.recv)).unwrap_or((0, 0)))
    }
}

// ------------------------------------------------------------------------------------------------------
// Byte codecs
// ------------------------------------------------------------------------------------------------------

pub fn enc_u64(v: &[u64]) -> Vec<u8> {
    let mut o = Vec::with_capacity(8 * v.len());
    for x in v {
        o.extend_from_slice(&x.to_le_bytes());
    }
    o
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WireError {
    InvalidLength,
    UnreducedElement,
    /// An authenticated link failed: frame authentication, sequence, length bound, timeout or close.
    Transport,
}

impl From<WireError> for String {
    fn from(error: WireError) -> Self { format!("invalid protocol frame ({error:?})") }
}

pub fn dec_words(b: &[u8]) -> Result<Vec<u64>, WireError> {
    if b.len() % 8 != 0 { return Err(WireError::InvalidLength); }
    Ok(b.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect())
}

pub fn dec_u64(b: &[u8]) -> Result<Vec<u64>, WireError> {
    let words = dec_words(b)?;
    if words.iter().any(|&x| x >= dark_nonlin::field61::P61) { return Err(WireError::UnreducedElement); }
    Ok(words)
}

/// Canonical `Fp61` wire decoder (`x < P61`).
pub fn dec_fp61(b: &[u8]) -> Result<Vec<u64>, WireError> {
    dec_u64(b)
}

/// Canonical `Fm61` (`M61 = 2^61 - 1`) wire decoder (`x < M61`).
pub fn dec_m61(b: &[u8]) -> Result<Vec<u64>, WireError> {
    let words = dec_words(b)?;
    if words.iter().any(|&x| x >= dark_nonlin::rns_trunc::M61) { return Err(WireError::UnreducedElement); }
    Ok(words)
}

/// Read 32 fresh bytes from `/dev/urandom`.
pub fn urandom32() -> [u8; 32] {
    let mut b = [0u8; 32];
    std::fs::File::open("/dev/urandom").and_then(|mut f| f.read_exact(&mut b)).expect("urandom");
    b
}

/// Parse `--flag VALUE` from a CLI argument slice.
pub fn arg(args: &[String], k: &str) -> Option<String> {
    args.iter().position(|a| a == k).and_then(|i| args.get(i + 1)).cloned()
}

/// Apply comma-separated `--weaken` check overrides (compiled ONLY under `fault-injection`).
#[cfg(feature = "fault-injection")]
pub fn apply_weaken_flags(checks: &mut crate::mpc::Checks, ws: &str) -> Result<(), String> {
    for w in ws.split(',') {
        match w {
            "mac" => checks.mac = false,
            "sacrifice" => checks.sacrifice = false,
            "dual" => checks.dual = false,
            "range" => checks.range = false,
            "bind" => checks.bind = false,
            "bits" => checks.bits = false,
            "freivalds" => checks.freivalds = false,
            "fingerprint" => checks.fingerprint = false,
            "settle" => checks.settle = false,
            "msg" => checks.msg = false,
            "digest" | "digest_labels" => checks.digest_labels = false,
            "pcg_verify" => checks.pcg_verify = false,
            "rss_mask" => checks.rss_mask = false,
            "pcg_order" => checks.pcg_order = false,
            _ => return Err(format!("unknown --weaken {w}")),
        }
    }
    Ok(())
}

// The synchronous MPC primitives run in one dedicated worker per session.
// On invalid input unwind the complete worker, dropping its channels before reporting the error.
pub fn wire_value<T>(result: Result<T, WireError>) -> T {
    result.unwrap_or_else(|error| std::panic::resume_unwind(Box::new(error)))
}

/// Reject diagnostic command lines before loading a model or opening any sockets.
pub fn fault_flags_disabled(args: &[String]) -> bool {
    !cfg!(feature = "fault-injection") && args.iter().any(|a| matches!(a.as_str(),
        "--compare-test-key" | "--tamper" | "--weaken" | "--tamper-layer" | "--tamper-onehot" | "--deviate" | "--suite" | "--suite-modeb"))
}

pub fn run_wire_session<T>(f: impl FnOnce() -> Result<T, String>) -> Result<T, String> {
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)) {
        Ok(result) => result,
        Err(payload) => match payload.downcast::<WireError>() {
            Ok(error) => Err((*error).into()),
            Err(other) => std::panic::resume_unwind(other),
        }
    }
}

pub fn enc_u128(v: &[u128]) -> Vec<u8> {
    let mut o = Vec::with_capacity(16 * v.len());
    for x in v {
        o.extend_from_slice(&x.to_le_bytes());
    }
    o
}

pub fn dec_u128(b: &[u8]) -> Vec<u128> {
    if b.len() % 16 != 0 { return wire_value(Err(WireError::InvalidLength)); }
    b.chunks_exact(16).map(|c| u128::from_le_bytes(c.try_into().unwrap())).collect()
}

/// Fixed-width little-endian packing of values below `2^(8 w)`.
pub fn enc_w(v: &[u64], w: usize) -> Vec<u8> {
    if !(1..=8).contains(&w) { return wire_value(Err(WireError::InvalidLength)); }
    let mut o = Vec::with_capacity(w * v.len());
    for x in v {
        o.extend_from_slice(&x.to_le_bytes()[..w]);
    }
    o
}

pub fn dec_w(b: &[u8], w: usize) -> Vec<u64> {
    if !(1..=8).contains(&w) || b.len() % w != 0 { return wire_value(Err(WireError::InvalidLength)); }
    b.chunks_exact(w).map(|c| {
        let mut a = [0u8; 8];
        a[..w].copy_from_slice(c);
        u64::from_le_bytes(a)
    }).collect()
}

pub fn enc_bits(v: &[bool]) -> Vec<u8> {
    let mut o = vec![0u8; v.len().div_ceil(8)];
    for (i, &b) in v.iter().enumerate() {
        if b {
            o[i / 8] |= 1 << (i % 8);
        }
    }
    o
}

pub fn dec_bits(b: &[u8], n: usize) -> Vec<bool> {
    if b.len() != n.div_ceil(8) { return wire_value(Err(WireError::InvalidLength)); }
    (0..n).map(|i| (b[i / 8] >> (i % 8)) & 1 == 1).collect()
}

// ------------------------------------------------------------------------------------------------------
// AES-CTR streams keyed from pairwise / private seeds
// ------------------------------------------------------------------------------------------------------

/// `AES-128-CTR` under `TurboSHAKE256(seed || label || call)`; both holders of `seed` draw the same sequence.
pub struct Stream {
    aes: Aes128,
    ctr: u64,
    buf: Vec<[u8; 16]>,
    pos: usize,
}

impl Stream {
    pub fn new(seed: &[u8; 32], label: &str, call: u64) -> Self {
        let mut inp = Vec::with_capacity(64 + label.len());
        inp.extend_from_slice(b"bonsai3proc/stream/v1");
        inp.extend_from_slice(seed);
        inp.extend_from_slice(label.as_bytes());
        inp.extend_from_slice(&call.to_le_bytes());
        let mut k = [0u8; 16];
        turboshake256(&inp, 0x1F, &mut k);
        Self { aes: Aes128::new(&k), ctr: 0, buf: vec![[0u8; 16]; 256], pos: 256 }
    }

    fn refill(&mut self) {
        for b in self.buf.iter_mut() {
            *b = [0u8; 16];
            b[..8].copy_from_slice(&self.ctr.to_le_bytes());
            self.ctr += 1;
        }
        self.aes.encrypt_blocks(&mut self.buf);
        self.pos = 0;
    }

    #[inline]
    pub fn block(&mut self) -> [u8; 16] {
        if self.pos == self.buf.len() {
            self.refill();
        }
        self.pos += 1;
        self.buf[self.pos - 1]
    }

    #[inline]
    pub fn u128(&mut self) -> u128 {
        u128::from_le_bytes(self.block())
    }

    /// Uniform `Fp61` (bias `< 2^-67`).
    #[inline]
    pub fn fp(&mut self) -> u64 {
        fp61_reduce128(self.u128())
    }

    /// Uniform below `q < 2^62` (bias `< 2^-66`).
    #[inline]
    pub fn below(&mut self, q: u64) -> u64 {
        (self.u128() % q as u128) as u64
    }

    pub fn seed16(&mut self) -> [u8; 16] {
        self.block()
    }

    pub fn fps(&mut self, n: usize) -> Vec<u64> {
        (0..n).map(|_| self.fp()).collect()
    }
}

#[cfg(test)]
mod frame_length_tests {
    use super::*;

    #[test]
    fn malformed_word_and_bit_frames_abort_the_session() {
        assert!(run_wire_session(|| Ok(dec_u128(&[0; 15]))).is_err());
        assert!(run_wire_session(|| Ok(dec_w(&[0; 6], 5))).is_err());
        assert!(run_wire_session(|| Ok(dec_w(&[], 0))).is_err());
        assert!(run_wire_session(|| Ok(dec_bits(&[0], 9))).is_err());
        assert!(run_wire_session(|| Ok(dec_bits(&[0, 0], 8))).is_err());
        assert_eq!(dec_fp61(&dark_nonlin::field61::P61.to_le_bytes()), Err(WireError::UnreducedElement));
        assert_eq!(dec_m61(&dark_nonlin::rns_trunc::M61.to_le_bytes()), Err(WireError::UnreducedElement));
        assert_eq!(dec_fp61(&(dark_nonlin::field61::P61 - 1).to_le_bytes()), Ok(vec![dark_nonlin::field61::P61 - 1]));
        assert_eq!(dec_m61(&(dark_nonlin::rns_trunc::M61 - 1).to_le_bytes()), Ok(vec![dark_nonlin::rns_trunc::M61 - 1]));
    }
}
