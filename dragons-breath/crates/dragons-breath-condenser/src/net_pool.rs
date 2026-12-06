//! Real strip workers over TCP.
//!
//! A `dragon_worker` process holds only its own coded strips, answers `q C_task` for incoming droplet
//! queries and signs every answer with its own Ed25519 key. [`TcpStripPool`] is the client side: it
//! implements [`StripDevice`], fans each droplet out to all workers at once over persistent
//! `TCP_NODELAY` sockets and stops waiting on stragglers at a per-droplet deadline (or shortly after
//! it already holds enough answers to decode), so a dead or hung process never stalls ignition.
//!
//! Wire format: every frame is `b"DRGWKR02" | kind u8 | len u32 LE | payload`, integers little endian.
//!
//! | kind | name   | direction | payload |
//! |------|--------|-----------|---------|
//! | 1    | HELLO  | w -> c    | task u32, verifying key 32 B |
//! | 2    | LOAD   | c -> w    | key u64, rows u32, cols u32, values u32* (immutable write-once per key) |
//! | 3    | LOADED | w -> c    | key u64 |
//! | 4    | QUERY  | c -> w    | key u64, context 32 B, rows u32, cols u32, values u32* |
//! | 5    | ANSWER | w -> c    | task u32, context 32 B, strip_digest 32 B, rows u32, cols u32, values u32*, signature 64 B |
//! | 6    | ERROR  | w -> c    | context 32 B, UTF-8 message |
//!
//! The worker's verifying key is taken from its HELLO (trust on first use).

use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream, ToSocketAddrs};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{sync_channel, Receiver, RecvTimeoutError, SyncSender};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use dragons_breath_core::column_fountain::{strip_digest, ColumnFountain, SignedResponse};
use dragons_breath_core::field::{fadd, Mat, Xof};
use dragons_breath_core::grid::{FleetProvider, StripDevice};
use ed25519_dalek::{SigningKey, VerifyingKey};

pub const MAGIC: &[u8; 8] = b"DRGWKR02";
/// Maximum wire frame payload size (`16 MiB`), bounding per-frame memory allocation.
pub const MAX_FRAME: usize = 16 * 1024 * 1024;
/// Incremental read chunk size so a hostile peer advertising `len <= MAX_FRAME` cannot force an
/// upfront allocation before payload bytes actually arrive.
const READ_CHUNK: usize = 64 * 1024;

const HELLO: u8 = 1;
const LOAD: u8 = 2;
const LOADED: u8 = 3;
const QUERY: u8 = 4;
const ANSWER: u8 = 5;
const ERROR: u8 = 6;

fn bad(msg: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, msg.to_string())
}

fn write_frame(w: &mut impl Write, kind: u8, payload: &[u8]) -> io::Result<()> {
    if payload.len() > MAX_FRAME {
        return Err(bad("frame too large"));
    }
    let mut buf = Vec::with_capacity(13 + payload.len());
    buf.extend_from_slice(MAGIC);
    buf.push(kind);
    buf.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    buf.extend_from_slice(payload);
    w.write_all(&buf)
}

fn read_frame(r: &mut impl Read) -> io::Result<(u8, Vec<u8>)> {
    let mut head = [0u8; 13];
    r.read_exact(&mut head)?;
    if &head[..8] != MAGIC {
        return Err(bad("bad magic"));
    }
    let len = u32::from_le_bytes(head[9..13].try_into().unwrap()) as usize;
    if len > MAX_FRAME {
        return Err(bad("frame too large"));
    }
    let mut payload = Vec::with_capacity(len.min(READ_CHUNK));
    let mut remaining = len;
    let mut buf = [0u8; READ_CHUNK];
    while remaining > 0 {
        let want = remaining.min(READ_CHUNK);
        let got = r.read(&mut buf[..want])?;
        if got == 0 {
            return Err(io::Error::new(io::ErrorKind::UnexpectedEof, "truncated frame"));
        }
        payload.extend_from_slice(&buf[..got]);
        remaining -= got;
    }
    Ok((head[8], payload))
}

/// Cursor over a payload.
struct Rd<'a>(&'a [u8]);

impl<'a> Rd<'a> {
    fn take(&mut self, n: usize) -> io::Result<&'a [u8]> {
        if self.0.len() < n {
            return Err(bad("short payload"));
        }
        let (a, b) = self.0.split_at(n);
        self.0 = b;
        Ok(a)
    }
    fn u32(&mut self) -> io::Result<u32> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }
    fn u64(&mut self) -> io::Result<u64> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }
    fn arr<const N: usize>(&mut self) -> io::Result<[u8; N]> {
        Ok(self.take(N)?.try_into().unwrap())
    }
    /// `rows u32, cols u32, values`, rejecting entries outside the field.
    fn mat(&mut self) -> io::Result<Mat> {
        let (r, c) = (self.u32()? as usize, self.u32()? as usize);
        let n = r.checked_mul(c).ok_or_else(|| bad("shape overflow"))?;
        let raw = self.take(n.checked_mul(4).ok_or_else(|| bad("shape overflow"))?)?;
        let d: Vec<u32> = raw.chunks_exact(4).map(|b| u32::from_le_bytes(b.try_into().unwrap())).collect();
        if d.iter().any(|&v| v >= dragons_breath_core::field::P) {
            return Err(bad("value outside the field"));
        }
        Ok(Mat::from_vec(r, c, d))
    }
}

fn put_mat(out: &mut Vec<u8>, m: &Mat) {
    out.extend_from_slice(&(m.r as u32).to_le_bytes());
    out.extend_from_slice(&(m.c as u32).to_le_bytes());
    for v in &m.d {
        out.extend_from_slice(&v.to_le_bytes());
    }
}

fn encode_answer(a: &SignedResponse) -> Vec<u8> {
    let mut out = Vec::with_capacity(a.bytes());
    out.extend_from_slice(&a.task.to_le_bytes());
    out.extend_from_slice(&a.context);
    out.extend_from_slice(&a.strip_digest);
    out.extend_from_slice(&a.rows.to_le_bytes());
    out.extend_from_slice(&a.cols.to_le_bytes());
    for v in &a.values {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out.extend_from_slice(&a.signature);
    out
}

fn decode_answer(payload: &[u8]) -> io::Result<SignedResponse> {
    let mut r = Rd(payload);
    let task = r.u32()?;
    let context = r.arr::<32>()?;
    let strip_digest = r.arr::<32>()?;
    let (rows, cols) = (r.u32()?, r.u32()?);
    let n = (rows as usize).checked_mul(cols as usize).ok_or_else(|| bad("shape overflow"))?;
    let raw = r.take(n.checked_mul(4).ok_or_else(|| bad("shape overflow"))?)?;
    let values = raw.chunks_exact(4).map(|b| u32::from_le_bytes(b.try_into().unwrap())).collect();
    let signature = r.arr::<64>()?;
    Ok(SignedResponse { task, context, strip_digest, rows, cols, values, signature })
}

// ---------------------------------------------------------------------------------------------
// Worker
// ---------------------------------------------------------------------------------------------

/// What one worker process is and how it misbehaves (for adversarial tests).
#[derive(Clone, Debug)]
pub struct WorkerConfig {
    pub task: u32,
    pub key: SigningKey,
    /// Probability of staying silent on a query.
    pub drop_prob: f64,
    /// Probability of signing a corrupted answer.
    pub corrupt_prob: f64,
    /// Sleep before every answer.
    pub delay: Duration,
}

type Strips = Arc<Mutex<BTreeMap<u64, (Arc<Mat>, [u8; 32])>>>;

fn serve_conn(mut s: TcpStream, cfg: WorkerConfig, strips: Strips, conn_id: u64) -> io::Result<()> {
    s.set_nodelay(true)?;
    let mut hello = cfg.task.to_le_bytes().to_vec();
    hello.extend_from_slice(cfg.key.verifying_key().as_bytes());
    write_frame(&mut s, HELLO, &hello)?;
    let mut rng = Xof::new(&[b"dragon-worker/faults", &cfg.key.to_bytes(), &conn_id.to_le_bytes()]);
    let mut reader = BufReader::new(s.try_clone()?);
    loop {
        let (kind, payload) = read_frame(&mut reader)?;
        let mut r = Rd(&payload);
        match kind {
            LOAD => {
                let key = r.u64()?;
                let strip = r.mat()?;
                let digest = strip_digest(&strip);
                let mut map = strips.lock().unwrap();
                match map.get(&key) {
                    Some((_, existing)) if *existing == digest => {
                        drop(map);
                        write_frame(&mut s, LOADED, &key.to_le_bytes())?;
                    }
                    Some(_) => {
                        // Immutable write-once key binding: refuse overwriting an existing strip key!
                        drop(map);
                        let mut err = [0u8; 32].to_vec();
                        err[..8].copy_from_slice(&key.to_le_bytes());
                        err.extend_from_slice(b"strip key already bound to a different digest");
                        write_frame(&mut s, ERROR, &err)?;
                    }
                    None => {
                        map.insert(key, (Arc::new(strip), digest));
                        drop(map);
                        write_frame(&mut s, LOADED, &key.to_le_bytes())?;
                    }
                }
            }
            QUERY => {
                let key = r.u64()?;
                let context = r.arr::<32>()?;
                let q = r.mat()?;
                let entry = strips.lock().unwrap().get(&key).cloned();
                let reply_err = |s: &mut TcpStream, msg: &str| {
                    let mut p = context.to_vec();
                    p.extend_from_slice(msg.as_bytes());
                    write_frame(s, ERROR, &p)
                };
                let Some((strip, digest)) = entry else {
                    reply_err(&mut s, "unknown strip key")?;
                    continue;
                };
                if q.c != strip.r {
                    reply_err(&mut s, "query width does not match the strip")?;
                    continue;
                }
                if rng.unit_f64() < cfg.drop_prob {
                    continue;
                }
                if !cfg.delay.is_zero() {
                    std::thread::sleep(cfg.delay);
                }
                let mut answer = ColumnFountain::respond(&strip, &q);
                if rng.unit_f64() < cfg.corrupt_prob {
                    for v in answer.d.iter_mut() {
                        *v = fadd(*v, rng.m31_nonzero());
                    }
                }
                let signed = SignedResponse::sign(cfg.task, context, digest, &answer, &cfg.key);
                write_frame(&mut s, ANSWER, &encode_answer(&signed))?;
            }
            _ => return Err(bad("unexpected frame kind")),
        }
    }
}

/// Accept connections forever, one thread each. All connections share the worker's strips.
pub fn serve(listener: TcpListener, cfg: WorkerConfig) -> io::Result<()> {
    let strips: Strips = Arc::new(Mutex::new(BTreeMap::new()));
    for (conn_id, conn) in listener.incoming().enumerate() {
        let s = conn?;
        let (cfg, strips) = (cfg.clone(), strips.clone());
        std::thread::spawn(move || {
            let _ = serve_conn(s, cfg, strips, conn_id as u64);
        });
    }
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// Client pool
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct PoolOptions {
    /// Longest a droplet waits for answers.
    pub deadline: Duration,
    /// Once a droplet has `quorum` answers, how much longer to wait for the rest.
    pub grace: Duration,
    /// Longest to wait for strip-load acknowledgements.
    pub load_timeout: Duration,
    pub connect_timeout: Duration,
}

impl Default for PoolOptions {
    fn default() -> Self {
        PoolOptions {
            deadline: Duration::from_secs(10),
            grace: Duration::from_millis(40),
            load_timeout: Duration::from_secs(60),
            connect_timeout: Duration::from_secs(5),
        }
    }
}

enum Event {
    Frame { task: u32, kind: u8, payload: Vec<u8> },
    Closed { task: u32 },
}

struct Conn {
    writer: Mutex<TcpStream>,
    ctl: TcpStream,
    alive: AtomicBool,
    key: VerifyingKey,
}

struct Inner {
    conns: Vec<Conn>,
    rx: Mutex<Receiver<Event>>,
    loaded: Mutex<BTreeSet<u64>>,
    faulty: Mutex<BTreeSet<u32>>,
    /// Workers that had not answered when the previous droplet was released. Once a quorum is in, the
    /// pool does not wait out the grace period for them again.
    suspects: Mutex<BTreeSet<u32>>,
    opts: PoolOptions,
}

impl Drop for Inner {
    fn drop(&mut self) {
        for c in &self.conns {
            let _ = c.ctl.shutdown(std::net::Shutdown::Both);
        }
    }
}

/// Counters for one pool, summed over all droplets.
#[derive(Clone, Debug, Default)]
pub struct PoolStats {
    pub droplets: usize,
    pub answers: usize,
    /// Droplets that ended at the deadline rather than with all answers or a quorum plus grace.
    pub deadline_hits: usize,
}

/// A fleet of `dragon_worker` processes as one [`StripDevice`]. Cloning shares the connections; a clone
/// made by [`FleetProvider::open`] addresses one weight key.
#[derive(Clone)]
pub struct TcpStripPool {
    inner: Arc<Inner>,
    key: u64,
    stats: Arc<Mutex<PoolStats>>,
}

impl TcpStripPool {
    /// Connect to every endpoint. The endpoints' tasks (from their HELLO) must be exactly `0..len`.
    pub fn connect<A: ToSocketAddrs>(endpoints: &[A], opts: PoolOptions) -> io::Result<Self> {
        let event_cap = endpoints.len().saturating_mul(4).clamp(64, 4096);
        let (tx, rx) = sync_channel::<Event>(event_cap);
        let mut found: BTreeMap<u32, (TcpStream, VerifyingKey)> = BTreeMap::new();
        for ep in endpoints {
            let addr = ep.to_socket_addrs()?.next().ok_or_else(|| bad("endpoint resolves to nothing"))?;
            let s = TcpStream::connect_timeout(&addr, opts.connect_timeout)?;
            s.set_nodelay(true)?;
            s.set_read_timeout(Some(opts.connect_timeout))?;
            let mut rd = s.try_clone()?;
            let (kind, payload) = read_frame(&mut rd)?;
            if kind != HELLO {
                return Err(bad("expected HELLO"));
            }
            let mut r = Rd(&payload);
            let task = r.u32()?;
            let key = VerifyingKey::from_bytes(&r.arr::<32>()?).map_err(|_| bad("bad verifying key"))?;
            s.set_read_timeout(None)?;
            if found.insert(task, (s, key)).is_some() {
                return Err(bad("two endpoints claim the same task"));
            }
        }
        if found.keys().copied().ne(0..found.len() as u32) {
            return Err(bad("endpoint tasks are not exactly 0..N"));
        }
        let mut conns = Vec::new();
        for (task, (s, key)) in found {
            let mut rd = s.try_clone()?;
            let ctl = s.try_clone()?;
            s.set_write_timeout(Some(opts.deadline))?;
            let alive = AtomicBool::new(true);
            conns.push(Conn { writer: Mutex::new(s), ctl, alive, key });
            let tx: SyncSender<Event> = tx.clone();
            std::thread::spawn(move || {
                loop {
                    match read_frame(&mut rd) {
                        Ok((kind, payload)) => {
                            if tx.send(Event::Frame { task, kind, payload }).is_err() {
                                return;
                            }
                        }
                        Err(_) => {
                            let _ = tx.send(Event::Closed { task });
                            return;
                        }
                    }
                }
            });
        }
        let inner = Inner {
            conns,
            rx: Mutex::new(rx),
            loaded: Mutex::new(BTreeSet::new()),
            faulty: Mutex::new(BTreeSet::new()),
            suspects: Mutex::new(BTreeSet::new()),
            opts,
        };
        Ok(TcpStripPool { inner: Arc::new(inner), key: 0, stats: Arc::new(Mutex::new(PoolStats::default())) })
    }

    pub fn len(&self) -> usize {
        self.inner.conns.len()
    }

    pub fn is_empty(&self) -> bool {
        self.inner.conns.is_empty()
    }

    /// Tasks whose connection is still open.
    pub fn alive(&self) -> BTreeSet<u32> {
        (0..self.len() as u32).filter(|&t| self.inner.conns[t as usize].alive.load(Ordering::Relaxed)).collect()
    }

    pub fn stats(&self) -> PoolStats {
        self.stats.lock().unwrap().clone()
    }

    /// Declare the tasks a test or benchmark made faulty, so the engine can tell honest blames from earned ones.
    pub fn set_known_faulty(&self, faulty: BTreeSet<u32>) {
        *self.inner.faulty.lock().unwrap() = faulty;
    }

    fn send(&self, task: u32, kind: u8, payload: &[u8]) -> bool {
        let c = &self.inner.conns[task as usize];
        if !c.alive.load(Ordering::Relaxed) {
            return false;
        }
        let ok = write_frame(&mut *c.writer.lock().unwrap(), kind, payload).is_ok();
        if !ok {
            // A failed or timed-out write may have left half a frame on the wire.
            c.alive.store(false, Ordering::Relaxed);
            let _ = c.ctl.shutdown(std::net::Shutdown::Both);
        }
        ok
    }

    /// Hand every live worker its strip for weight `key` and wait for the acknowledgements.
    fn load(&self, key: u64, strips: &[Mat]) -> Result<(), String> {
        if strips.len() != self.len() {
            return Err(format!("{} strips for {} workers", strips.len(), self.len()));
        }
        let suspects = self.inner.suspects.lock().unwrap().clone();
        let mut waiting = BTreeSet::new();
        for (task, strip) in strips.iter().enumerate() {
            let mut p = key.to_le_bytes().to_vec();
            put_mat(&mut p, strip);
            // A suspect is sent its strip too (it may recover) but is not waited for.
            if self.send(task as u32, LOAD, &p) && !suspects.contains(&(task as u32)) {
                waiting.insert(task as u32);
            }
        }
        let end = Instant::now() + self.inner.opts.load_timeout;
        let rx = self.inner.rx.lock().unwrap();
        while !waiting.is_empty() {
            let left = end.saturating_duration_since(Instant::now());
            match rx.recv_timeout(left) {
                Ok(Event::Frame { task, kind: LOADED, payload }) if payload == key.to_le_bytes() => {
                    waiting.remove(&task);
                }
                Ok(Event::Frame { task, kind: ERROR, payload })
                    if payload.len() >= 32 && payload[..8] == key.to_le_bytes() =>
                {
                    let msg = String::from_utf8_lossy(&payload[32..]);
                    return Err(format!("worker {task} refused LOAD for key {key}: {msg}"));
                }
                Ok(Event::Closed { task }) => {
                    self.inner.conns[task as usize].alive.store(false, Ordering::Relaxed);
                    waiting.remove(&task);
                }
                Ok(_) => {}
                Err(_) => break,
            }
        }
        // Workers that never acknowledged are stragglers like any other.
        Ok(())
    }
}

impl StripDevice for TcpStripPool {
    fn answer(&mut self, task: u32, context: [u8; 32], query: &Mat) -> Option<SignedResponse> {
        if task as usize >= self.len() {
            return None;
        }
        self.fan_out(&[task], context, query, 1).pop()
    }

    fn answer_subset(
        &mut self,
        tasks: &[u32],
        context: [u8; 32],
        query: &Mat,
        quorum: usize,
    ) -> Vec<SignedResponse> {
        let valid: Vec<u32> = tasks.iter().copied().filter(|&t| (t as usize) < self.len()).collect();
        self.fan_out(&valid, context, query, quorum)
    }

    fn answer_all(&mut self, n: u32, context: [u8; 32], query: &Mat, quorum: usize) -> Vec<SignedResponse> {
        let tasks: Vec<u32> = (0..n.min(self.len() as u32)).collect();
        self.fan_out(&tasks, context, query, quorum)
    }
}

impl TcpStripPool {
    /// Send one query to `tasks` at once and collect answers until all have replied or died, the
    /// deadline passes, or `quorum` answers are in and the grace period has run out.
    fn fan_out(&self, tasks: &[u32], context: [u8; 32], query: &Mat, quorum: usize) -> Vec<SignedResponse> {
        let mut payload = self.key.to_le_bytes().to_vec();
        payload.extend_from_slice(&context);
        put_mat(&mut payload, query);
        let mut pending: BTreeSet<u32> = tasks.iter().copied().filter(|&t| self.send(t, QUERY, &payload)).collect();
        let opts = &self.inner.opts;
        let end = Instant::now() + opts.deadline;
        let mut quorum_at: Option<Instant> = None;
        let mut answers: BTreeMap<u32, SignedResponse> = BTreeMap::new();
        let rx = self.inner.rx.lock().unwrap();
        let mut hit_deadline = false;
        let suspects = self.inner.suspects.lock().unwrap().clone();
        while !pending.is_empty() {
            if quorum_at.is_some() && pending.is_subset(&suspects) {
                break;
            }
            let now = Instant::now();
            let stop = match quorum_at {
                Some(t) => end.min(t + opts.grace),
                None => end,
            };
            if now >= stop {
                hit_deadline = quorum_at.is_none();
                break;
            }
            match rx.recv_timeout(stop - now) {
                Ok(Event::Frame { task, kind: ANSWER, payload }) => {
                    let Ok(a) = decode_answer(&payload) else { continue };
                    if a.context != context || a.task != task || !pending.remove(&task) {
                        continue;
                    }
                    answers.insert(task, a);
                    if quorum_at.is_none() && answers.len() >= quorum {
                        quorum_at = Some(Instant::now());
                    }
                }
                Ok(Event::Frame { task, kind: ERROR, payload }) => {
                    if payload.get(..32) == Some(&context[..]) {
                        pending.remove(&task);
                    }
                }
                Ok(Event::Closed { task }) => {
                    self.inner.conns[task as usize].alive.store(false, Ordering::Relaxed);
                    pending.remove(&task);
                }
                Ok(_) => {}
                Err(RecvTimeoutError::Timeout) => {}
                Err(RecvTimeoutError::Disconnected) => break,
            }
        }
        drop(rx);
        {
            let mut susp = self.inner.suspects.lock().unwrap();
            for &t in tasks {
                if pending.contains(&t) {
                    susp.insert(t);
                } else {
                    susp.remove(&t);
                }
            }
        }
        let mut st = self.stats.lock().unwrap();
        st.droplets += 1;
        st.answers += answers.len();
        st.deadline_hits += hit_deadline as usize;
        answers.into_values().collect()
    }
}

impl FleetProvider for TcpStripPool {
    fn size(&self) -> usize {
        self.len()
    }

    fn keys(&self) -> BTreeMap<u32, VerifyingKey> {
        self.inner.conns.iter().enumerate().map(|(t, c)| (t as u32, c.key)).collect()
    }

    fn open(&mut self, key: u64, strips: &dyn Fn() -> Vec<Mat>) -> Result<Box<dyn StripDevice>, String> {
        if !self.inner.loaded.lock().unwrap().contains(&key) {
            self.load(key, &strips())?;
            self.inner.loaded.lock().unwrap().insert(key);
        }
        Ok(Box::new(TcpStripPool { inner: self.inner.clone(), key, stats: self.stats.clone() }))
    }

    fn known_faulty(&self) -> BTreeSet<u32> {
        self.inner.faulty.lock().unwrap().clone()
    }
}

// ---------------------------------------------------------------------------------------------
// Local worker processes
// ---------------------------------------------------------------------------------------------

/// Fault injection for one spawned worker.
#[derive(Clone, Copy, Debug, Default)]
pub struct WorkerFaults {
    pub drop_prob: f64,
    pub corrupt_prob: f64,
    pub delay_ms: u64,
}

impl WorkerFaults {
    pub fn is_faulty(&self) -> bool {
        self.drop_prob > 0.0 || self.corrupt_prob > 0.0 || self.delay_ms > 0
    }
}

/// Child `dragon_worker` processes on loopback. Dropping kills and reaps every child.
pub struct LocalWorkers {
    children: Vec<Child>,
    pub addrs: Vec<String>,
}

/// The `dragon_worker` binary next to the running executable.
pub fn sibling_worker_exe() -> io::Result<PathBuf> {
    let exe = std::env::current_exe()?;
    let p = exe.parent().ok_or_else(|| bad("executable has no directory"))?.join("dragon_worker");
    if p.exists() {
        Ok(p)
    } else {
        Err(io::Error::new(io::ErrorKind::NotFound, format!("{} not found; build the dragon_worker binary", p.display())))
    }
}

impl LocalWorkers {
    /// Start one worker per entry of `faults`, task `i` for entry `i`, each on an ephemeral loopback port.
    pub fn spawn(exe: &Path, faults: &[WorkerFaults]) -> io::Result<Self> {
        let mut me = LocalWorkers { children: Vec::new(), addrs: Vec::new() };
        for (task, f) in faults.iter().enumerate() {
            let mut child = Command::new(exe)
                .args(["--listen", "127.0.0.1:0", "--task", &task.to_string(), "--exit-on-stdin-eof"])
                .args(["--drop-prob", &f.drop_prob.to_string()])
                .args(["--corrupt-prob", &f.corrupt_prob.to_string()])
                .args(["--delay-ms", &f.delay_ms.to_string()])
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::inherit())
                .spawn()?;
            let stdout = child.stdout.take().ok_or_else(|| bad("no worker stdout"))?;
            me.children.push(child);
            let mut line = String::new();
            BufReader::new(stdout).read_line(&mut line)?;
            let addr = line.trim().strip_prefix("LISTENING ").ok_or_else(|| bad("worker did not report its address"))?;
            me.addrs.push(addr.to_string());
        }
        Ok(me)
    }

    pub fn len(&self) -> usize {
        self.children.len()
    }

    pub fn is_empty(&self) -> bool {
        self.children.is_empty()
    }

    /// Kill worker `task` and reap it.
    pub fn kill(&mut self, task: usize) {
        let _ = self.children[task].kill();
        let _ = self.children[task].wait();
    }

    pub fn pids(&self) -> Vec<u32> {
        self.children.iter().map(Child::id).collect()
    }
}

impl Drop for LocalWorkers {
    fn drop(&mut self) {
        for c in &mut self.children {
            let _ = c.kill();
            let _ = c.wait();
        }
    }
}

/// Spawn `faults.len()` local workers and connect a pool to them.
pub fn spawn_local_pool(faults: &[WorkerFaults], opts: PoolOptions) -> Result<(LocalWorkers, TcpStripPool), String> {
    let exe = sibling_worker_exe().map_err(|e| e.to_string())?;
    let workers = LocalWorkers::spawn(&exe, faults).map_err(|e| format!("spawning workers: {e}"))?;
    let pool = TcpStripPool::connect(&workers.addrs, opts).map_err(|e| format!("connecting to workers: {e}"))?;
    pool.set_known_faulty(faults.iter().enumerate().filter(|(_, f)| f.is_faulty()).map(|(t, _)| t as u32).collect());
    Ok((workers, pool))
}

#[cfg(test)]
mod tests {
    use super::*;
    use dragons_breath_core::column_fountain::query_context;

    #[test]
    fn write_once_load_refuses_overwrite_and_binds_strip_digest() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let sk = SigningKey::from_bytes(&[0x55u8; 32]);
        let vk = sk.verifying_key();
        let cfg = WorkerConfig {
            task: 0,
            key: sk,
            drop_prob: 0.0,
            corrupt_prob: 0.0,
            delay: Duration::ZERO,
        };
        std::thread::spawn(move || {
            let _ = serve(listener, cfg);
        });

        let mut xof = Xof::new(&[b"net-pool-write-once"]);
        let s1 = Mat::rand(4, 4, &mut xof);
        let s2 = Mat::rand(4, 4, &mut xof);
        assert_ne!(s1, s2);
        let q = Mat::rand(2, 4, &mut xof);
        let key = 42u64;

        // Client 1 loads `s1` under `key = 42`.
        let mut c1 = TcpStream::connect(addr).unwrap();
        let (kind, _) = read_frame(&mut c1).unwrap();
        assert_eq!(kind, HELLO);
        let mut load1 = key.to_le_bytes().to_vec();
        put_mat(&mut load1, &s1);
        write_frame(&mut c1, LOAD, &load1).unwrap();
        let (k1, p1) = read_frame(&mut c1).unwrap();
        assert_eq!(k1, LOADED);
        assert_eq!(p1, key.to_le_bytes());

        // Idempotent reload of identical `s1` succeeds.
        write_frame(&mut c1, LOAD, &load1).unwrap();
        let (k1b, _) = read_frame(&mut c1).unwrap();
        assert_eq!(k1b, LOADED);

        // Attacker on Client 2 tries to overwrite `key = 42` with garbage `s2`: MUST be refused!
        let mut c2 = TcpStream::connect(addr).unwrap();
        let (kind, _) = read_frame(&mut c2).unwrap();
        assert_eq!(kind, HELLO);
        let mut load2 = key.to_le_bytes().to_vec();
        put_mat(&mut load2, &s2);
        write_frame(&mut c2, LOAD, &load2).unwrap();
        let (k2, p2) = read_frame(&mut c2).unwrap();
        assert_eq!(k2, ERROR, "overwrite of existing key with different strip must return ERROR");
        assert!(String::from_utf8_lossy(&p2[32..]).contains("already bound"));

        // Client 1 queries `key = 42`: worker still evaluates `s1` and signs `strip_digest(&s1)`.
        let ctx = query_context(7, &q);
        let mut qpay = key.to_le_bytes().to_vec();
        qpay.extend_from_slice(&ctx);
        put_mat(&mut qpay, &q);
        write_frame(&mut c1, QUERY, &qpay).unwrap();
        let (ka, pa) = read_frame(&mut c1).unwrap();
        assert_eq!(ka, ANSWER);
        let ans = decode_answer(&pa).unwrap();
        ans.verify(&vk).unwrap();
        assert_eq!(ans.strip_digest, strip_digest(&s1));
        assert_eq!(ans.to_mat(), ColumnFountain::respond(&s1, &q));
    }

    #[test]
    fn frame_reader_caps_at_16mib_and_rejects_truncated_headers() {
        let mut oversized = Vec::new();
        oversized.extend_from_slice(MAGIC);
        oversized.push(ANSWER);
        oversized.extend_from_slice(&((MAX_FRAME as u32) + 1).to_le_bytes());
        let mut cursor = io::Cursor::new(oversized);
        let err = read_frame(&mut cursor).unwrap_err();
        assert_eq!(err.kind(), io::ErrorKind::InvalidData);
        assert!(err.to_string().contains("frame too large"));

        // Header claims exact 16 MiB but sends 0 payload bytes -> EOF without 16 MiB allocation.
        let mut trunc = Vec::new();
        trunc.extend_from_slice(MAGIC);
        trunc.push(ANSWER);
        trunc.extend_from_slice(&(MAX_FRAME as u32).to_le_bytes());
        let mut cursor = io::Cursor::new(trunc);
        let err = read_frame(&mut cursor).unwrap_err();
        assert_eq!(err.kind(), io::ErrorKind::UnexpectedEof);
    }
}
