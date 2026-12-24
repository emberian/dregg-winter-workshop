//! One isolated Vulkan worker per funded lease. Bank admission precedes
//! GPU reservation. A published lease is never reopened after a restart.
//!
//! The supervisor listens on loopback only: buyers on `--port`, the Solana
//! sponsor on `--sponsor-port`. Remote callers reach it through
//! an iroh bridge, which publishes the worker's
//! iroh endpoint and carries each stream to one of these ports; see the
//! runbook's "Reaching a worker". `--origin` names the sites whose pages may
//! open the inference streams.
use anyhow::{bail, ensure, Context, Result};
use dreggference_lease::{
    capture::{hello_request, Capture, Frame},
    eth::MODEL_SHA,
    sponsor,
};
use futures_util::{SinkExt, StreamExt};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::VecDeque,
    env,
    fs::{self, File, OpenOptions},
    io,
    net::Ipv4Addr,
    os::unix::{
        fs::{DirBuilderExt, MetadataExt, OpenOptionsExt},
        io::{AsRawFd, OwnedFd},
    },
    path::{Path, PathBuf},
    process::Stdio,
    sync::{
        atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering::SeqCst},
        Arc, Mutex,
    },
    time::{Duration, SystemTime, UNIX_EPOCH},
};
use subtle::ConstantTimeEq;
use tokio::{
    io::{AsyncReadExt, AsyncWriteExt},
    net::{TcpListener, TcpStream, UnixStream},
    process::{Child, Command},
    sync::{oneshot, Semaphore},
    time::{sleep, timeout},
};
use tokio_tungstenite::{
    accept_hdr_async_with_config,
    tungstenite::{
        handshake::server::{ErrorResponse, Request, Response},
        protocol::{frame::coding::CloseCode, CloseFrame, WebSocketConfig},
        Message,
    },
    WebSocketStream,
};
#[path = "supervisor/answer.rs"]
mod answer;
#[path = "supervisor/ethereum.rs"]
mod ethereum;
#[path = "supervisor/offer.rs"]
mod offer;
#[path = "supervisor/solana.rs"]
mod solana;
#[cfg(test)]
#[path = "supervisor/tests.rs"]
mod tests;

const TICK_CAPS: [u8; 4] = [4, 8, 12, 16];
const TICKS_PER_TOKEN: u8 = 4;
const WS_LIMIT: usize = 65_536;
type Ws = WebSocketStream<TcpStream>;
const SEC: Duration = Duration::from_secs(1);
/// Prefix of the sponsor's routes, served only on the sponsor port.
const SPONSOR_ROUTES: &str = "/v1/inference/sponsor/";

fn now() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_secs()
}
fn channel(s: &str) -> bool {
    s.len() == 64
        && s.bytes()
            .all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))
}
fn private(meta: &fs::Metadata) -> Result<()> {
    ensure!(
        meta.uid() == unsafe { libc::getuid() } && meta.mode() & 0o077 == 0,
        "expected owner-only permissions"
    );
    Ok(())
}
fn private_dir(path: &Path) -> Result<()> {
    let meta = path.symlink_metadata()?;
    ensure!(meta.is_dir(), "expected private directory");
    private(&meta)
}
fn make_dir(path: &Path) -> Result<()> {
    if !path.try_exists()? {
        fs::DirBuilder::new().mode(0o700).create(path)?;
        File::open(path.parent().context("missing directory parent")?)?.sync_all()?;
    }
    private_dir(path)
}
fn private_file(path: &Path, size: u64) -> Result<()> {
    let meta = path.symlink_metadata()?;
    private(&meta)?;
    ensure!(
        meta.is_file() && meta.len() == size,
        "expected private file"
    );
    Ok(())
}

// Deployment, model, bank and worker must agree with the startup checks.
// Only the Solana proof secret is hard-linked during normal operation.
#[derive(PartialEq, Eq)]
struct Fingerprint(u64, u64, u64, u32, u32, i64, i64);
fn fingerprint(path: &Path) -> Result<Fingerprint> {
    let m = path.metadata()?;
    ensure!(m.is_file(), "expected regular file");
    let (s, ns) = if path.file_name() == Some("owner.prf".as_ref()) {
        (m.mtime(), m.mtime_nsec())
    } else {
        (m.ctime(), m.ctime_nsec())
    };
    Ok(Fingerprint(
        m.dev(),
        m.ino(),
        m.len(),
        m.mode(),
        m.uid(),
        s,
        ns,
    ))
}

struct Worker {
    binary: PathBuf,
    model: PathBuf,
    key: PathBuf,
    // A probe of the GPU lock holds it for a moment. This keeps a probe
    // on one thread from refusing a reservation on another.
    probe: Mutex<()>,
}
// The worker already receives the worker key. Keep its read-only descriptor
// and associated flock alive across exec, even if the supervisor exits.
fn inherit_gpu(cmd: &mut Command, gpu: &File) -> Result<()> {
    let lock = gpu.try_clone()?;
    // SAFETY: the child only calls async-signal-safe fcntl on a descriptor
    // owned by this closure. CLOEXEC remains set in the parent.
    unsafe {
        cmd.pre_exec(move || {
            if libc::fcntl(lock.as_raw_fd(), libc::F_SETFD, 0) == -1 {
                return Err(io::Error::last_os_error());
            }
            Ok(())
        });
    }
    Ok(())
}
impl Worker {
    fn spawn(&self, lease: Option<(&Path, u8)>, gpu: Option<&File>) -> Result<(Child, UnixStream)> {
        let (host, child) = std::os::unix::net::UnixStream::pair()?;
        host.set_nonblocking(true)?;
        let mut cmd = Command::new(&self.binary);
        if let Some(lock) = gpu {
            inherit_gpu(&mut cmd, lock)?;
        } else {
            ensure!(lease.is_none(), "missing GPU reservation");
        }
        cmd.arg("--private-socket")
            .arg("--model")
            .arg(&self.model)
            .arg("--key-file")
            .arg(&self.key)
            .args([
                "--mode",
                "stream",
                "--model-id",
                "1",
                "--threads",
                "2",
                "--max-packed-groups",
                "96",
                "--max-frame-mb",
                "8",
                "--handshake-timeout-ms",
                "60000",
            ]);
        if let Some((dir, ticks)) = lease {
            ensure!(TICK_CAPS.contains(&ticks), "unsupported lease length");
            cmd.arg("--pool5-window")
                .arg(dir.join("credit"))
                .arg("--pool5-ticks")
                .arg(ticks.to_string());
        }
        let child = cmd
            .kill_on_drop(true)
            .stdin(Stdio::from(OwnedFd::from(child)))
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()?;
        Ok((child, UnixStream::from_std(host)?))
    }
    async fn identify(&self) -> Result<Value> {
        let before = fingerprint(&self.model)?;
        let mut hash = Sha256::new();
        io::copy(&mut File::open(&self.model)?, &mut hash)?;
        ensure!(
            hex::encode(hash.finalize()) == MODEL_SHA && fingerprint(&self.model)? == before,
            "unexpected model"
        );
        let gpu = if self.key.try_exists()? {
            private_file(&self.key, 57)?;
            Some(self.reserve()?)
        } else {
            None
        };
        let (mut child, mut stream) = self.spawn(None, gpu.as_ref())?;
        let pins = timeout(30 * SEC, hello(&mut stream)).await??;
        drop(stream);
        stop(&mut child).await;
        private_file(&self.key, 57)?;
        Ok(pins)
    }
    /// Closing the returned file lets go of the GPU only when no other copy of
    /// its descriptor is open. That keeps the GPU with a running worker, and
    /// `release` takes it back once the worker has stopped.
    fn reserve(&self) -> Result<File> {
        let _one = self.probe.lock().unwrap();
        let gpu = File::open(&self.key)?;
        gpu.try_lock()?;
        Ok(gpu)
    }
    /// Lets go of a reservation whose worker has stopped or never started.
    /// Any program this process starts holds a copy of every descriptor from
    /// fork to exec, close-on-exec or not, so a close alone can leave the GPU
    /// reserved for that long. An unlock takes effect for all copies.
    fn release(gpu: File) -> io::Result<()> {
        gpu.unlock()
    }
    fn free(&self) -> bool {
        let _one = self.probe.lock().unwrap();
        File::open(&self.key)
            .is_ok_and(|gpu| gpu.try_lock_shared().is_ok() && Self::release(gpu).is_ok())
    }
}

async fn stop(child: &mut Child) {
    if timeout(2 * SEC, child.wait()).await.is_err() {
        let _ = child.kill().await;
    }
}
async fn hello(worker: &mut UnixStream) -> Result<Value> {
    let mut capture = Capture::new();
    let frame = hello_request();
    capture.request(&frame)?;
    let mut wire = Vec::new();
    frame.write(&mut wire)?;
    worker.write_all(&wire).await?;
    let mut head = [0u8; 16];
    worker.read_exact(&mut head).await?;
    let size = frame_size(&head)?;
    ensure!((1437..=4096).contains(&size), "bad HELLO length");
    let mut payload = vec![0; size];
    worker.read_exact(&mut payload).await?;
    let reply = Frame {
        opcode: u32::from_le_bytes(head[4..8].try_into()?),
        payload,
    };
    capture.reply(&reply)?;
    let n = size - 1437;
    ensure!(
        reply.payload[4..4 + n]
            .windows(6)
            .any(|s| s.eq_ignore_ascii_case(b"vulkan"))
            && reply.payload[4 + n + 57..4 + n + 57 + 32] == [0u8; 32],
        "wrong worker profile"
    );
    let (ed, hash) = capture.identity()?;
    Ok(json!({"worker_ed448_pk":hex::encode(ed),"worker_mldsa44_hash":hex::encode(hash)}))
}

fn frame_size(header: &[u8; 16]) -> Result<usize> {
    let n = usize::try_from(u64::from_le_bytes(header[8..].try_into()?))?;
    ensure!(
        header[..4] == *b"DPW1" && (1..=8 << 20).contains(&n),
        "bad DPW frame"
    );
    Ok(n)
}

// Frames can span websocket messages or be coalesced. Only the opt-in
// local custodian needs frame bodies. No query body goes to disk.
#[derive(Default)]
struct Frames {
    header: [u8; 16],
    filled: usize,
    remaining: usize,
    capture: bool,
    body: Vec<u8>,
}
impl Frames {
    fn feed(
        &mut self,
        mut data: &[u8],
        mut finished: impl FnMut(Frame) -> Result<()>,
    ) -> Result<()> {
        while !data.is_empty() {
            if self.filled < 16 {
                let n = data.len().min(16 - self.filled);
                self.header[self.filled..self.filled + n].copy_from_slice(&data[..n]);
                self.filled += n;
                data = &data[n..];
                if self.filled < 16 {
                    return Ok(());
                }
                self.remaining = frame_size(&self.header)?;
            }
            let n = self.remaining.min(data.len());
            if self.capture {
                self.body.extend_from_slice(&data[..n]);
            }
            self.remaining -= n;
            data = &data[n..];
            if self.remaining == 0 {
                finished(Frame {
                    opcode: u32::from_le_bytes(self.header[4..8].try_into()?),
                    payload: std::mem::take(&mut self.body),
                })?;
                self.filled = 0;
            }
        }
        Ok(())
    }
}

#[derive(Default)]
struct Progress {
    pending: Mutex<VecDeque<u32>>,
    answered: AtomicU32,
    custody: Option<Mutex<answer::Custody>>,
}
impl Progress {
    fn frames(&self) -> Frames {
        Frames {
            capture: self.custody.is_some(),
            ..Frames::default()
        }
    }
    fn in_flight(&self) -> bool {
        self.custody
            .as_ref()
            .is_some_and(|c| c.lock().unwrap().in_flight())
    }
    fn request(&self, op: u32) -> Result<()> {
        let mut queue = self.pending.lock().unwrap();
        ensure!(
            matches!(op, 1 | 14 | 18 | 19) && queue.len() < 128,
            "unexpected request"
        );
        queue.push_back(op);
        Ok(())
    }
    fn replies(&self, frames: &mut Frames, bytes: &[u8]) -> Result<u32> {
        let mut queue = self.pending.lock().unwrap();
        let mut count = 0;
        frames.feed(bytes, |frame| {
            ensure!(frame.opcode == 100, "worker rejected request");
            if let Some(c) = &self.custody {
                c.lock().unwrap().reply(&frame)?;
            }
            if queue.pop_front().context("unsolicited reply")? == 19 {
                count += 1;
            }
            Ok(())
        })?;
        Ok(count)
    }
    fn at_tick(&self, tick: u8) -> Result<u32> {
        let n = self.answered.load(SeqCst);
        ensure!(n == 24 * u32::from(tick), "voucher does not match progress");
        Ok(n)
    }
}
async fn bridge(ws: Ws, worker: UnixStream, ticks: u8, progress: &Progress) -> Result<()> {
    let tokens = usize::from(ticks / TICKS_PER_TOKEN);
    let (mut send, mut recv) = ws.split();
    let (mut read, mut write) = worker.into_split();
    let up = async {
        let mut budget = (4 << 20) * tokens;
        let mut frames = progress.frames();
        while let Some(msg) = recv.next().await {
            match msg? {
                Message::Binary(data) => {
                    ensure!(!data.is_empty() && data.len() <= budget, "request limit");
                    budget -= data.len();
                    frames.feed(&data, |frame| {
                        progress.request(frame.opcode)?;
                        if let Some(c) = &progress.custody {
                            c.lock()
                                .unwrap()
                                .request(&frame, progress.answered.load(SeqCst))?;
                        }
                        Ok(())
                    })?;
                    let last = progress.in_flight();
                    ensure!(!last || frames.filled == 0, "bytes after final request");
                    write.write_all(&data).await?;
                    if last {
                        // There is nothing more to read from this browser.
                        // Preserve the worker read even if the socket closes.
                        return Ok(());
                    }
                }
                Message::Ping(_) | Message::Pong(_) => continue,
                Message::Close(_) => break,
                _ => bail!("binary requests required"),
            }
        }
        Ok(())
    };
    let down = async {
        let mut budget = (8 << 20) * tokens;
        let mut frames = progress.frames();
        let mut buffer = vec![0; WS_LIMIT];
        let mut tail = Vec::new();
        loop {
            let n = read.read(&mut buffer).await?;
            if n == 0 {
                return Ok(());
            }
            ensure!(n <= budget, "reply limit");
            budget -= n;
            let last = progress.in_flight();
            let completed = progress.replies(&mut frames, &buffer[..n])?;
            if last {
                // Do not let an early EPIPE discard the rest of this reply.
                // The final signed R1 frame fits in one WebSocket message.
                ensure!(tail.len() + n <= WS_LIMIT, "oversized final reply");
                tail.extend_from_slice(&buffer[..n]);
                if completed == 0 {
                    continue;
                }
                ensure!(completed == 1 && frames.filled == 0, "invalid final reply");
                send.send(Message::binary(tail)).await?;
                progress.answered.fetch_add(1, SeqCst);
                return Ok(());
            }
            send.send(Message::binary(buffer[..n].to_vec())).await?;
            // Backpressure or a failed write must not unlock a voucher.
            progress.answered.fetch_add(completed, SeqCst);
        }
    };
    tokio::pin!(down);
    tokio::select! {
        r=up=>{
            r?;
            if progress.in_flight() { timeout(answer::DRAIN, down).await??; }
            Ok(())
        },
        r=&mut down=>r
    }
}
async fn binary(ws: &mut Ws) -> Result<Vec<u8>> {
    while let Some(msg) = ws.next().await {
        match msg? {
            Message::Binary(v) => return Ok(v.to_vec()),
            Message::Ping(_) | Message::Pong(_) => continue,
            _ => bail!("binary message required"),
        }
    }
    bail!("closed")
}
fn verify_credit(dir: &Path, tick: u8) -> Result<()> {
    let name = dir
        .file_name()
        .and_then(|n| n.to_str())
        .filter(|s| channel(s))
        .context("invalid lease path")?;
    let mut expected = hex::decode(name)?;
    expected.push(tick);
    ensure!(fs::read(dir.join("credit"))? == expected, "credit mismatch");
    Ok(())
}

enum Backend {
    Solana(solana::Backend),
    Eth(ethereum::Backend),
}
impl Backend {
    fn open(root: &Path, eth: bool) -> Result<Self> {
        if eth {
            Ok(Self::Eth(ethereum::Backend::open(root.to_owned())?))
        } else {
            Ok(Self::Solana(solana::Backend::open(root.to_owned())?))
        }
    }
    // Cold recovery requires the operator lock and payment state, but no
    // model, GPU identity, listener, or new grant. The count is a scan
    // count, never proof that a payment settled.
    async fn recover(&self, root: &Path) -> Result<usize> {
        let leases = root.join("leases");
        private_dir(&leases)?;
        let mut scanned = 0;
        for lease in leases.read_dir()? {
            let path = lease?.path();
            if path
                .file_name()
                .and_then(|s| s.to_str())
                .is_some_and(channel)
            {
                private_dir(&path)?;
                self.collect(&path).await?;
                scanned += 1;
            }
        }
        Ok(scanned)
    }
    fn status(&self) -> &'static str {
        match self {
            Self::Solana(b) => b.status(),
            Self::Eth(b) => b.status(),
        }
    }
    // Only the Solana bank has a separate fee sponsor.
    fn sponsored(&self) -> Option<&solana::Backend> {
        match self {
            Self::Solana(b) => Some(b),
            Self::Eth(_) => None,
        }
    }
    fn terms(&self) -> Result<offer::BankTerms> {
        match self {
            Self::Solana(b) => b.terms(),
            Self::Eth(b) => b.terms(),
        }
    }
    async fn check(&self) -> Result<()> {
        match self {
            Self::Solana(b) => b.check().await,
            Self::Eth(b) => b.check().await,
        }
    }
    async fn collect(&self, dir: &Path) -> Result<()> {
        match self {
            Self::Solana(b) => b.collect(dir).await,
            Self::Eth(b) => b.collect(dir).await,
        }
    }
    async fn stage(&self, grant: &[u8], temp: &Path) -> Result<(String, u8)> {
        match self {
            Self::Solana(b) => b.stage(grant, temp).await,
            Self::Eth(b) => b.stage(grant, temp).await,
        }
    }
    async fn deliver(&self, dir: &Path, voucher: &[u8], tick: u8, answered: u32) -> Result<()> {
        match self {
            Self::Solana(b) => b.deliver(dir, voucher, tick).await,
            Self::Eth(b) => b.deliver(dir, voucher, tick, answered).await,
        }
    }
}

struct Attachment {
    nonce: [u8; 32],
    sender: oneshot::Sender<Ws>,
}
/// The loopback listener a connection arrived on. The supervisor never
/// listens elsewhere and never looks at a caller's address: remote callers
/// arrive through an iroh bridge, whose endpoint is the worker's
/// public identity, and the bridge in front of the sponsor port admits only
/// the sponsor's endpoint key. What a buyer can do is what its funded grant
/// and lease nonce allow; what the sponsor can do, its signature.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Door {
    Buyer,
    Sponsor,
}
struct Service {
    keep_final_reply: bool,
    /// Browser origins whose pages may open the inference streams.
    origins: Vec<String>,
    root: PathBuf,
    worker: Worker,
    files: Vec<(PathBuf, Fingerprint)>,
    pins: Value,
    seller: offer::Seller,
    bank: Backend,
    /// One permit: an admission, a lease, a bank check or a recovery. The
    /// status report reads the count and never takes the permit, so an offer
    /// request cannot turn an order away.
    job: Semaphore,
    pending: Mutex<Option<Attachment>>,
    recovering: AtomicBool,
    checked: AtomicU64,
}

impl Service {
    async fn prepare(root: PathBuf, worker: Worker, eth: bool) -> Result<Self> {
        private_file(&worker.key, 57)?;
        make_dir(&root.join("leases"))?;
        let mut paths = vec![
            worker.binary.clone(),
            worker.key.clone(),
            worker.model.clone(),
            root.join("deployment.json"),
            root.join("offer.json"),
            root.join("serve.grant"),
        ];
        if eth {
            paths.push(root.join("signer.key"));
        } else {
            paths.push(root.join("owner.prf"));
            paths.push(root.parent().unwrap().join("bin/inference-tab"));
        }
        let files = paths
            .into_iter()
            .map(|p| Ok((p.clone(), fingerprint(&p)?)))
            .collect::<Result<_>>()?;
        let bank = Backend::open(&root, eth)?;
        let pins = worker.identify().await?;
        let seller = offer::Seller::open(&root, &worker.key)?;
        ensure!(seller.matches(&pins), "worker.key does not hold the keys the worker reports");
        let service = Self {
            keep_final_reply: false,
            origins: Vec::new(),
            root,
            worker,
            files,
            pins,
            seller,
            bank,
            job: Semaphore::new(1),
            pending: Mutex::new(None),
            recovering: AtomicBool::new(true),
            checked: AtomicU64::new(0),
        };
        service.intact()?;
        Ok(service)
    }
    fn intact(&self) -> Result<()> {
        for (path, pin) in &self.files {
            ensure!(fingerprint(path)? == *pin, "operator files changed");
        }
        Ok(())
    }
    fn status(&self) -> &'static str {
        if self.intact().is_err() {
            return "offline";
        }
        if self.job.available_permits() == 0 || !self.worker.free() {
            return "busy";
        }
        if self.recovering.load(SeqCst) {
            return "settlement_pending";
        }
        let state = self.bank.status();
        if state != "ready" {
            return state;
        }
        if now()
            .checked_sub(self.checked.load(SeqCst))
            .is_some_and(|s| s < 60)
        {
            "ready"
        } else {
            "offline"
        }
    }
    /// The public availability report. A `ready` report carries the signed `DRGOFFR1` offer (hex)
    /// issued at the last bank check and the serving grant that covers it (`serve_grant`, hex);
    /// every other status is an unsigned availability word that
    /// can never enable funding.
    fn offer(&self) -> Value {
        let status = self.status();
        let signed = (status == "ready")
            .then(|| self.bank.terms().and_then(|t| self.seller.signed(self.checked.load(SeqCst), t)))
            .and_then(Result::ok);
        let status = if status == "ready" && signed.is_none() { "offline" } else { status };
        let mut offer = json!({"version":2,"status":status,"available":signed.is_some(),"observed_unix_s":now()});
        if let Some(wire) = signed {
            offer["offer"] = json!(wire);
            offer["serve_grant"] = json!(self.seller.serve_grant());
        }
        offer
    }
    async fn refresh(&self) -> Result<()> {
        // No check or recovery races an admission or voucher publication.
        let _idle = self.job.acquire().await?;
        self.intact()?;
        if self.recovering.load(SeqCst) {
            self.bank.recover(&self.root).await?;
            self.recovering.store(false, SeqCst);
        }
        ensure!(self.bank.status() == "ready", "waiting for bank");
        self.bank.check().await?;
        self.intact()?;
        self.checked.store(now(), SeqCst);
        Ok(())
    }
    async fn refresh_loop(&self) {
        loop {
            if self.refresh().await.is_err() {
                self.checked.store(0, SeqCst);
                sleep(5 * SEC).await;
            } else {
                sleep(30 * SEC).await;
            }
        }
    }
    async fn admit(&self, grant: &[u8]) -> Result<(PathBuf, u8, File)> {
        let temp = tempfile::tempdir_in(&self.root)?;
        let (name, ticks) = self.bank.stage(grant, temp.path()).await?;
        self.publish(temp.path(), name, ticks)
    }
    fn publish(&self, temp: &Path, name: String, ticks: u8) -> Result<(PathBuf, u8, File)> {
        ensure!(
            channel(&name) && TICK_CAPS.contains(&ticks),
            "invalid lease"
        );
        let dir = temp.join(&name);
        let leases = self.root.join("leases");
        let dest = leases.join(&name);
        private_dir(&dir)?;
        verify_credit(&dir, 0)?;
        self.intact()?;
        // A slow wallet check can outlast the sponsor's capacity signal.
        ensure!(
            self.bank.status() == "ready",
            "bank unavailable at publication"
        );
        ensure!(!dest.try_exists()?, "already admitted");
        let gpu = self.worker.reserve()?;
        self.intact()?;
        File::open(&dir)?.sync_all()?;
        // From this point even an fsync failure closes the admission gate
        // until the next successful recovery pass.
        self.recovering.store(true, SeqCst);
        fs::rename(dir, &dest)?;
        File::open(leases)?.sync_all()?;
        File::open(temp)?.sync_all()?;
        Ok((dest, ticks, gpu))
    }
    async fn control(&self, ws: &mut Ws) -> Result<()> {
        let request = timeout(15 * SEC, binary(ws)).await??;
        ensure!(
            (33..=16_416).contains(&request.len()),
            "invalid grant length"
        );
        let (grant, suffix) = request.split_at(request.len() - 32);
        let nonce = suffix.try_into()?;
        ensure!(
            nonce != [0u8; 32] && self.status() == "ready",
            "unavailable"
        );
        let _job = self.job.try_acquire()?;
        ensure!(
            !self.recovering.load(SeqCst) && self.bank.status() == "ready",
            "unavailable"
        );
        let (dir, ticks, gpu) = self.admit(grant).await?;
        let result = self.run_worker(ws, &dir, ticks, nonce, &gpu).await;
        self.pending.lock().unwrap().take();
        let released = Worker::release(gpu);
        self.intact()?;
        self.bank.collect(&dir).await?;
        released?;
        self.recovering.store(false, SeqCst);
        result
    }
    async fn run_worker(
        &self,
        ws: &mut Ws,
        dir: &Path,
        ticks: u8,
        nonce: [u8; 32],
        gpu: &File,
    ) -> Result<()> {
        let deadline = tokio::time::Instant::now() + 600 * SEC;
        let (mut child, mut stream) = self.worker.spawn(Some((dir, ticks)), Some(gpu))?;
        let result = async {
            ensure!(
                timeout(30 * SEC, hello(&mut stream)).await?? == self.pins,
                "worker changed"
            );
            let (sender, receive) = oneshot::channel();
            *self.pending.lock().unwrap() = Some(Attachment { nonce, sender });
            timeout(5 * SEC, ws.send(Message::binary(vec![0]))).await??;
            let compute = tokio::select! {
                incoming=timeout(300*SEC,receive)=>incoming??,
                _=binary(ws)=>bail!("control closed or early voucher"),
            };
            self.stream(ws, dir, ticks, compute, stream, deadline).await
        }
        .await;
        stop(&mut child).await;
        result
    }
    async fn stream(
        &self,
        ws: &mut Ws,
        dir: &Path,
        ticks: u8,
        compute: Ws,
        stream: UnixStream,
        deadline: tokio::time::Instant,
    ) -> Result<()> {
        let mut progress = Progress::default();
        if self.keep_final_reply && ticks == TICKS_PER_TOKEN {
            progress.custody = Some(Mutex::new(answer::Custody::new(dir)?));
        }
        let pump = bridge(compute, stream, ticks, &progress);
        tokio::pin!(pump);
        let mut closed = false;
        for tick in 1..=ticks {
            ensure!(!closed, "compute stream closed");
            let voucher = {
                let wait = tokio::time::timeout_at(
                    deadline.min(tokio::time::Instant::now() + 300 * SEC),
                    binary(ws),
                );
                tokio::pin!(wait);
                tokio::select! {
                    result=&mut wait=>match result {
                        Ok(Ok(voucher)) => voucher,
                        lost => {
                            // Never accept a voucher after control disconnect.
                            // Only finish preserving an already forwarded reply.
                            if progress.in_flight() {
                                let _ = timeout(answer::DRAIN, &mut pump).await;
                            }
                            lost??
                        }
                    },
                    // Compute may close just before the final voucher.
                    result=&mut pump=>{
                        result?;
                        // A clean disconnect can only leave the current
                        // completed group collectible. Never wait for one
                        // that the closed compute stream cannot finish.
                        progress.at_tick(tick)?;
                        closed=true;
                        wait.await??
                    }
                }
            };
            ensure!(voucher.len() == 108, "invalid voucher length");
            ensure!(tokio::time::Instant::now() < deadline, "lease expired");
            let answered = progress.at_tick(tick)?;
            self.intact()?;
            // Never race collection against a detached blocking delivery.
            self.bank.deliver(dir, &voucher, tick, answered).await?;
            verify_credit(dir, tick)?;
            timeout(5 * SEC, ws.send(Message::binary(vec![tick]))).await??;
        }
        Ok(())
    }
    fn attach(&self, nonce: &[u8], ws: Ws) -> Result<()> {
        let mut pending = self.pending.lock().unwrap();
        let slot = pending.as_ref().context("no pending lease")?;
        ensure!(
            bool::from(slot.nonce.as_slice().ct_eq(nonce)),
            "wrong nonce"
        );
        ensure!(
            pending.take().unwrap().sender.send(ws).is_ok(),
            "lease expired"
        );
        Ok(())
    }

    fn routes(&self) -> [&'static str; 3] {
        match self.bank {
            Backend::Solana(_) => ["/v1/inference/offer", "/bonsai/control", "/bonsai/compute"],
            Backend::Eth(_) => [
                "/v1/eth/inference/offer",
                "/eth/bonsai/control",
                "/eth/bonsai/compute",
            ],
        }
    }
    // The sponsor routes are ordinary HTTP with a short signed body.
    async fn sponsor(&self, mut stream: TcpStream, head: usize) -> Result<()> {
        let mut request = vec![0; head];
        stream.read_exact(&mut request).await?;
        let mut headers = [httparse::EMPTY_HEADER; 32];
        let mut parsed = httparse::Request::new(&mut headers);
        ensure!(
            matches!(parsed.parse(&request), Ok(httparse::Status::Complete(n)) if n == head),
            "invalid request"
        );
        let (mut length, mut signature) = (0, None);
        for header in parsed.headers.iter() {
            let value = std::str::from_utf8(header.value)?.trim();
            if header.name.eq_ignore_ascii_case("Content-Length") {
                length = value.parse::<usize>()?;
            } else if header.name.eq_ignore_ascii_case("Transfer-Encoding") {
                bail!("unsupported framing");
            } else if header.name.eq_ignore_ascii_case(sponsor::SIGNATURE_HEADER) {
                signature = Some(value);
            }
        }
        ensure!(length <= sponsor::BODY_LIMIT, "oversized sponsor request");
        let mut body = vec![0; length];
        stream.read_exact(&mut body).await?;
        let Some(bank) = self.bank.sponsored() else {
            return http(&mut stream, "404 Not Found", b"{}").await;
        };
        let (method, route) = (parsed.method.unwrap(), parsed.path.unwrap());
        let reply = bank.sponsor(method, route, signature, &body).await;
        let status = match reply.status {
            200 => "200 OK",
            400 => "400 Bad Request",
            401 => "401 Unauthorized",
            404 => "404 Not Found",
            _ => "500 Internal Server Error",
        };
        http(&mut stream, status, &reply.body).await
    }
    async fn handshake(
        &self,
        mut stream: TcpStream,
        (method, path, head): (&str, &str, usize),
    ) -> Result<Option<(Ws, bool)>> {
        let [offer, control, compute] = self.routes();
        ensure!(method == "GET", "expected GET");
        let is_control = path == control;
        let reply = if path == offer || path == "/offer" {
            Some(("200 OK", self.offer().to_string()))
        } else if !is_control && path != compute {
            Some(("404 Not Found", "{}".to_owned()))
        } else {
            None
        };
        if let Some((status, body)) = reply {
            // Take the request off the socket so the reply is not cut short
            // by a reset. Upgrade paths leave it for tungstenite.
            stream.read_exact(&mut vec![0; head]).await?;
            http(&mut stream, status, body.as_bytes()).await?;
            return Ok(None);
        }
        let callback =
            |req: &Request, res: Response| -> std::result::Result<Response, ErrorResponse> {
                let refuse = |code| {
                    tokio_tungstenite::tungstenite::http::Response::builder()
                        .status(code)
                        .body(None)
                        .unwrap()
                };
                if !origin_ok(&self.origins, req) {
                    return Err(refuse(403));
                }
                let ready = if is_control {
                    self.status() == "ready"
                } else {
                    self.pending.lock().unwrap().is_some()
                };
                if !ready {
                    return Err(refuse(503));
                }
                Ok(res)
            };
        let config = WebSocketConfig::default()
            .max_message_size(Some(WS_LIMIT))
            .max_frame_size(Some(WS_LIMIT));
        let ws = accept_hdr_async_with_config(stream, callback, Some(config)).await?;
        Ok(Some((ws, is_control)))
    }
    async fn handle(&self, mut stream: TcpStream, door: Door) -> Result<()> {
        let (method, path, head) = timeout(5 * SEC, request_line(&stream)).await??;
        match (door, path.starts_with(SPONSOR_ROUTES)) {
            // A sponsor report waits for one wallet inspection of the chain.
            (Door::Sponsor, true) => return timeout(60 * SEC, self.sponsor(stream, head)).await?,
            (Door::Buyer, false) => {}
            _ => {
                stream.read_exact(&mut vec![0; head]).await?;
                return http(&mut stream, "404 Not Found", b"{}").await;
            }
        }
        let upgrade = self.handshake(stream, (&method, &path, head));
        let Some((mut ws, is_control)) = timeout(5 * SEC, upgrade).await?? else {
            return Ok(());
        };
        if is_control {
            let result = self.control(&mut ws).await;
            let frame = result.is_err().then(|| CloseFrame {
                code: CloseCode::Policy,
                reason: "Request refused".into(),
            });
            let _ = timeout(3 * SEC, ws.close(frame)).await;
            result
        } else {
            let supplied = timeout(15 * SEC, binary(&mut ws)).await??;
            self.attach(&supplied, ws)
        }
    }
    async fn serve(self: Arc<Self>, port: u16, sponsor_port: Option<u16>) -> Result<()> {
        let buyer = TcpListener::bind((Ipv4Addr::LOCALHOST, port)).await?;
        let sponsor = match (self.bank.sponsored(), sponsor_port) {
            (Some(_), Some(p)) => Some(TcpListener::bind((Ipv4Addr::LOCALHOST, p)).await?),
            (None, None) => None,
            _ => bail!("a sponsor port belongs to the Solana bank alone"),
        };
        let serve_sponsor = async {
            match sponsor {
                Some(listener) => self.listen(listener, Door::Sponsor).await,
                None => std::future::pending().await,
            }
        };
        let mut term = tokio::signal::unix::signal(tokio::signal::unix::SignalKind::terminate())?;
        tokio::select! {
            result=self.listen(buyer,Door::Buyer)=>result,
            result=serve_sponsor=>result,
            _=self.refresh_loop()=>bail!("readiness task exited"),
            _=term.recv()=>Ok(()),
            _=tokio::signal::ctrl_c()=>Ok(()),
        }
    }
    async fn listen(self: &Arc<Self>, listener: TcpListener, door: Door) -> Result<()> {
        let slots = Arc::new(Semaphore::new(64));
        loop {
            let (stream, _) = listener.accept().await?;
            let Ok(slot) = slots.clone().try_acquire_owned() else {
                continue;
            };
            let service = self.clone();
            tokio::spawn(async move {
                let _slot = slot;
                // No request data or diagnostic text enters access logs.
                let _ = service.handle(stream, door).await;
            });
        }
    }
}
// A native client sends no Origin. A browser page may open the streams only
// from a site the operator named with --origin.
fn origin_ok(allowed: &[String], req: &Request) -> bool {
    let mut origins = req.headers().get_all("origin").iter();
    match origins.next() {
        None => true,
        Some(site) => allowed.iter().any(|a| site == a.as_str()) && origins.next().is_none(),
    }
}
// An origin as a browser sends it: scheme, host and port, nothing else.
fn origin(text: String) -> Result<String> {
    let url = url::Url::parse(&text)?;
    ensure!(
        matches!(url.scheme(), "https" | "http") && url.origin().ascii_serialization() == text,
        "expected an origin such as https://fi-demo.dregg.pro"
    );
    Ok(text)
}
// Offer reads and sponsor requests are ordinary HTTP, never websocket
// upgrades. Peek, so the exact original bytes remain for tungstenite to
// verify on upgrade paths. Returns the method, the path and the length of
// the header block.
async fn request_line(stream: &TcpStream) -> Result<(String, String, usize)> {
    let mut buf = [0u8; 8192];
    loop {
        let n = stream.peek(&mut buf).await?;
        if let Some(end) = buf[..n].windows(4).position(|w| w == b"\r\n\r\n") {
            let line = std::str::from_utf8(buf[..n].split(|&c| c == b'\r').next().unwrap())?;
            let (method, path) = line
                .strip_suffix(" HTTP/1.1")
                .or_else(|| line.strip_suffix(" HTTP/1.0"))
                .and_then(|l| l.split_once(' '))
                .context("expected an HTTP/1 request")?;
            return Ok((method.into(), path.into(), end + 4));
        }
        ensure!(n > 0 && n < buf.len(), "invalid request");
        sleep(Duration::from_millis(10)).await;
    }
}
async fn http(stream: &mut TcpStream, status: &str, body: &[u8]) -> Result<()> {
    let head=format!("HTTP/1.1 {status}\r\nContent-Type: application/json\r\nCache-Control: no-store\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",body.len());
    stream.write_all(head.as_bytes()).await?;
    stream.write_all(body).await?;
    stream.shutdown().await?;
    Ok(())
}

const USAGE: &str = "supervisor identity|check|serve --root DIR --model MODEL [--port PORT] [--sponsor-port PORT] [--origin ORIGIN]... [--eth] [--keep-final-reply]\nsupervisor recover --root DIR [--eth]\nsupervisor answer --root DIR --channel HEX --request HEX --output FILE";
#[tokio::main(worker_threads = 2)]
async fn main() -> Result<()> {
    unsafe {
        libc::umask(0o077);
        let limit = libc::rlimit {
            rlim_cur: 0,
            rlim_max: 0,
        };
        ensure!(
            libc::setrlimit(libc::RLIMIT_CORE, &limit) == 0,
            "cannot disable core dumps"
        );
    }
    let mut args = env::args().skip(1);
    let action = args.next().context(USAGE)?;
    if action == "answer" {
        return answer::export(args);
    }
    let mut keep_final_reply = false;
    let mut eth = false;
    let (mut sponsor_port, mut origins) = (None, Vec::new());
    let (mut root, mut model, mut port) = (None, None, None);
    while let Some(flag) = args.next() {
        match flag.as_str() {
            "--eth" => eth = true,
            "--sponsor-port" => sponsor_port = Some(args.next().context(USAGE)?.parse::<u16>()?),
            "--origin" => origins.push(origin(args.next().context(USAGE)?)?),
            "--keep-final-reply" => keep_final_reply = true,
            "--root" => root = Some(fs::canonicalize(args.next().context(USAGE)?)?),
            "--model" => model = Some(fs::canonicalize(args.next().context(USAGE)?)?),
            "--port" => port = Some(args.next().context(USAGE)?.parse::<u16>()?),
            _ => bail!(USAGE),
        }
    }
    let root = root.context(USAGE)?;
    // A kept reply is the operator's copy of a buyer's answer: only for a
    // service no public site's pages reach.
    ensure!(
        !keep_final_reply || (action == "serve" && origins.is_empty()),
        "answer retention is for a service without a public site"
    );
    private_dir(&root)?;
    let lock = OpenOptions::new()
        .create(true)
        .append(true)
        .mode(0o600)
        .custom_flags(libc::O_NOFOLLOW)
        .open(root.join("operator.lock"))?;
    lock.try_lock()?;
    if action == "recover" {
        ensure!(
            model.is_none() && port.is_none() && sponsor_port.is_none() && origins.is_empty(),
            USAGE
        );
        let bank = Backend::open(&root, eth)?;
        let scanned = bank.recover(&root).await?;
        println!("{}", json!({"scanned_leases":scanned}));
        return Ok(());
    }
    let worker = Worker {
        binary: root
            .parent()
            .context("missing bin path")?
            .join("bin/llama-dark-pouw-worker"),
        key: root.join("worker.key"),
        model: model.context(USAGE)?,
        probe: Mutex::default(),
    };
    match action.as_str() {
        "identity" => println!("{}", worker.identify().await?),
        "check" | "serve" => {
            let mut service = Service::prepare(root, worker, eth).await?;
            service.keep_final_reply = keep_final_reply;
            service.origins = origins;
            if action == "check" {
                // Checking capacity never submits outstanding collections.
                service.bank.check().await?;
                service.intact()?;
                println!("{}", service.pins);
            } else {
                let sponsor_port = match eth {
                    true => sponsor_port,
                    false => Some(sponsor_port.unwrap_or(47926)),
                };
                Arc::new(service)
                    .serve(port.unwrap_or(if eth { 47925 } else { 47924 }), sponsor_port)
                    .await?;
            }
        }
        _ => bail!(USAGE),
    }
    Ok(())
}
