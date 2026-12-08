//! Framed TCP and `DRGNET01` hybrid post-quantum (`X448` + `ML-KEM-768` + `Ed448` +
//! `ChaCha20-Poly1305`) authenticated duplex transport for the condenser triad and worker pools.

use std::collections::VecDeque;
use std::io::{self, Read, Write};
use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream};
use std::sync::mpsc::{self, Receiver, SyncSender, TrySendError};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

use dragons_breath_core::field::Mat;
use dregg_id::ed448::{Ed448SigningKey, Ed448VerifyingKey};
use dregg_id::error::IdError;
use dregg_id::node::{
    ExecutionDomain, NodeDescriptor, OperatorId, TeeVendorTag, ROLE_QUORUM_SHARD,
};
use dregg_id::transport::{
    accept_server, connect_pinned, AuthenticatedChannel, ClientAuth, ClientVerifyPolicy,
};
use dregg_id::x448::{X448Public, X448Secret};

pub const MAX_FRAME: usize = 256 << 20;
/// A peer that stays silent this long is treated as dead.
pub const IO_TIMEOUT: Duration = Duration::from_secs(120);

const DRGNET_AEAD_TAG_LEN: usize = 16;

/// Decrypted frames a [`Channel`] holds for a consumer that has not called `recv` yet. Once full,
/// the actor stops reading the socket and TCP flow control pushes back on the peer.
pub const RX_QUEUE_FRAMES: usize = 4;

/// Ciphertext bytes the feeder may buffer: exactly one maximal `DRGNET01` frame
/// (`u32` length, body of at most `max_frame_bytes + 1` bytes, AEAD tag).
fn rx_buf_cap(max_frame_bytes: usize) -> usize {
    4usize
        .saturating_add(max_frame_bytes)
        .saturating_add(1)
        .saturating_add(DRGNET_AEAD_TAG_LEN)
}

fn invalid(m: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, m.to_string())
}

/// Map a [`dregg_id::IdError`] to an [`io::Error`] with clear fail-closed `ErrorKind` semantics.
pub fn map_id_error(e: IdError) -> io::Error {
    match e {
        IdError::AuthenticationFailed => io::Error::new(
            io::ErrorKind::InvalidData,
            "DRGNET01 AEAD frame authentication failed",
        ),
        IdError::FrameTooLarge => {
            io::Error::new(io::ErrorKind::InvalidData, "DRGNET01 frame too large")
        }
        IdError::UnexpectedEof => {
            io::Error::new(io::ErrorKind::UnexpectedEof, "DRGNET01 unexpected EOF")
        }
        IdError::PeerMismatch
        | IdError::InvalidSignature
        | IdError::OperatorIdMismatch
        | IdError::UnknownOperator
        | IdError::UnbondedOperator
        | IdError::MissingRequiredRole
        | IdError::OperatorConcentrationExceeded
        | IdError::DomainConcentrationExceeded
        | IdError::DuplicateOperator
        | IdError::InsufficientCohortSize
        | IdError::SmallOrderPoint
        | IdError::NonCanonicalScalar
        | IdError::NonCanonicalFieldElement => {
            io::Error::new(io::ErrorKind::PermissionDenied, format!("DRGNET01: {e}"))
        }
        other => io::Error::new(io::ErrorKind::InvalidData, format!("DRGNET01: {other}")),
    }
}

/// 32 bytes from the operating system.
pub fn os_random() -> [u8; 32] {
    let mut b = [0u8; 32];
    getrandom::getrandom(&mut b).expect("operating system entropy source");
    b
}

pub fn configure(s: &TcpStream) -> io::Result<()> {
    s.set_nodelay(true)?;
    s.set_read_timeout(Some(IO_TIMEOUT))?;
    s.set_write_timeout(Some(IO_TIMEOUT))
}

pub fn connect(addr: SocketAddr) -> io::Result<TcpStream> {
    let s = TcpStream::connect_timeout(&addr, Duration::from_secs(20))?;
    configure(&s)?;
    Ok(s)
}

/// `accept` that gives up after [`IO_TIMEOUT`].
pub fn accept(l: &TcpListener) -> io::Result<TcpStream> {
    l.set_nonblocking(true)?;
    let t = Instant::now();
    let out = loop {
        match l.accept() {
            Ok((s, _)) => break Ok(s),
            Err(e) if e.kind() == io::ErrorKind::WouldBlock && t.elapsed() < IO_TIMEOUT => {
                std::thread::sleep(Duration::from_millis(2));
            }
            Err(e) => break Err(e),
        }
    };
    l.set_nonblocking(false)?;
    let s = out?;
    s.set_nonblocking(false)?;
    configure(&s)?;
    Ok(s)
}

pub fn write_frame(w: &mut impl Write, body: &[u8]) -> io::Result<()> {
    if body.len() > MAX_FRAME {
        return Err(invalid("oversized frame"));
    }
    let mut out = Vec::with_capacity(4 + body.len());
    out.extend_from_slice(&(body.len() as u32).to_le_bytes());
    out.extend_from_slice(body);
    w.write_all(&out)
}

pub fn read_frame(r: &mut impl Read) -> io::Result<Vec<u8>> {
    let mut l = [0u8; 4];
    r.read_exact(&mut l)?;
    let n = u32::from_le_bytes(l) as usize;
    if n > MAX_FRAME {
        return Err(invalid("oversized frame"));
    }
    let mut b = Vec::new();
    r.take(n as u64).read_to_end(&mut b)?;
    if b.len() != n {
        return Err(io::ErrorKind::UnexpectedEof.into());
    }
    Ok(b)
}

// ---------------------------------------------------------------------------------------------
// Safe Duplex Adapter over `dregg_id::transport::AuthenticatedChannel` (`DRGNET01`)
// ---------------------------------------------------------------------------------------------

struct OutboundFrame {
    tag: u8,
    payload: Vec<u8>,
    done: Option<SyncSender<io::Result<()>>>,
}

struct ActorState {
    rx_buf: VecDeque<u8>,
    /// Upper bound on `rx_buf.len()`; the feeder parks on the condvar instead of reading past it.
    rx_cap: usize,
    rx_eof: bool,
    rx_err: Option<io::ErrorKind>,
    outbound: VecDeque<OutboundFrame>,
    tx_closed: bool,
    rx_closed: bool,
}

impl ActorState {
    fn new(rx_cap: usize) -> Self {
        Self {
            rx_buf: VecDeque::new(),
            rx_cap,
            rx_eof: false,
            rx_err: None,
            outbound: VecDeque::new(),
            tx_closed: false,
            rx_closed: false,
        }
    }

    /// True once either a complete `DRGNET01` frame is buffered in `rx_buf`, a malformed/oversized
    /// length header is present, or the underlying TCP stream reached EOF / errored.
    fn has_rx_ready(&self, max_frame_bytes: usize) -> bool {
        if self.rx_buf.len() >= 4 {
            let body_len = u32::from_le_bytes([
                self.rx_buf[0],
                self.rx_buf[1],
                self.rx_buf[2],
                self.rx_buf[3],
            ]) as usize;
            if body_len == 0 || body_len - 1 > max_frame_bytes {
                return true;
            }
            let total = 4usize
                .saturating_add(body_len)
                .saturating_add(DRGNET_AEAD_TAG_LEN);
            if self.rx_buf.len() >= total {
                return true;
            }
        }
        self.rx_eof || self.rx_err.is_some()
    }
}

enum RxSource {
    Direct(TcpStream),
    Buffered(Arc<(Mutex<ActorState>, Condvar)>),
}

/// `Read + Write` TCP wrapper that runs the synchronous `DRGNET01` handshake directly on the
/// socket and then switches its read half to a background feeder so `AuthenticatedChannel`
/// operates full-duplex without ever blocking sends behind reads.
pub struct BufferedTcpStream {
    tx: TcpStream,
    rx: RxSource,
}

impl BufferedTcpStream {
    pub fn new(stream: TcpStream) -> io::Result<Self> {
        let rx_stream = stream.try_clone()?;
        Ok(Self {
            tx: stream,
            rx: RxSource::Direct(rx_stream),
        })
    }

    pub fn try_clone_ctl(&self) -> io::Result<TcpStream> {
        self.tx.try_clone()
    }

    pub fn set_read_timeout(&self, dur: Option<Duration>) -> io::Result<()> {
        self.tx.set_read_timeout(dur)
    }

    pub fn set_write_timeout(&self, dur: Option<Duration>) -> io::Result<()> {
        self.tx.set_write_timeout(dur)
    }

    fn promote_to_buffered(
        &mut self,
        max_frame_bytes: usize,
    ) -> io::Result<Arc<(Mutex<ActorState>, Condvar)>> {
        let rx_cap = rx_buf_cap(max_frame_bytes);
        let shared = Arc::new((Mutex::new(ActorState::new(rx_cap)), Condvar::new()));
        let prev = std::mem::replace(&mut self.rx, RxSource::Buffered(shared.clone()));
        let mut rx_stream = match prev {
            RxSource::Direct(s) => s,
            RxSource::Buffered(_) => return Err(invalid("stream already promoted")),
        };
        let reader_shared = shared.clone();
        std::thread::spawn(move || {
            let mut chunk = vec![0u8; (64 * 1024).min(rx_cap)];
            loop {
                // Backpressure: never hold more than one maximal frame of ciphertext.
                let room = {
                    let mut st = reader_shared.0.lock().unwrap();
                    loop {
                        if st.rx_closed {
                            return;
                        }
                        let room = st.rx_cap.saturating_sub(st.rx_buf.len());
                        if room > 0 {
                            break room;
                        }
                        st = reader_shared.1.wait(st).unwrap();
                    }
                };
                let want = room.min(chunk.len());
                match rx_stream.read(&mut chunk[..want]) {
                    Ok(0) => {
                        let mut st = reader_shared.0.lock().unwrap();
                        st.rx_eof = true;
                        reader_shared.1.notify_all();
                        return;
                    }
                    Ok(n) => {
                        let mut st = reader_shared.0.lock().unwrap();
                        if st.rx_closed {
                            return;
                        }
                        st.rx_buf.extend(&chunk[..n]);
                        reader_shared.1.notify_all();
                    }
                    Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                    Err(e) => {
                        let mut st = reader_shared.0.lock().unwrap();
                        st.rx_err = Some(e.kind());
                        reader_shared.1.notify_all();
                        return;
                    }
                }
            }
        });
        Ok(shared)
    }
}

impl Read for BufferedTcpStream {
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
        if out.is_empty() {
            return Ok(0);
        }
        match &mut self.rx {
            RxSource::Direct(s) => s.read(out),
            RxSource::Buffered(shared) => {
                let mut st = shared.0.lock().unwrap();
                while st.rx_buf.is_empty() && !st.rx_eof && st.rx_err.is_none() {
                    st = shared.1.wait(st).unwrap();
                }
                if !st.rx_buf.is_empty() {
                    let n = out.len().min(st.rx_buf.len());
                    for (slot, b) in out.iter_mut().zip(st.rx_buf.drain(..n)) {
                        *slot = b;
                    }
                    // Room freed: wake a feeder parked on `rx_cap`.
                    shared.1.notify_all();
                    return Ok(n);
                }
                if let Some(kind) = st.rx_err {
                    return Err(io::Error::from(kind));
                }
                Ok(0)
            }
        }
    }
}

impl Write for BufferedTcpStream {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.tx.write(buf)
    }
    fn flush(&mut self) -> io::Result<()> {
        self.tx.flush()
    }
}

// ---------------------------------------------------------------------------------------------
// Enclave Session Keypair (`X448` + `Ed448`) & `DRGNET01` Channel Construction
// ---------------------------------------------------------------------------------------------

/// Compute the 32-byte `pq_root` binding a session nonce and ephemeral `X448` public key.
/// Combined with `Ed448VerifyingKey` via `OperatorId::derive`, this cryptographically binds BOTH
/// the enclave's `X448` and `Ed448` session keys into hardware TEE `report_data`.
pub fn x448_session_binding(nonce: &[u8; 32], x448_pk: &X448Public) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(b"DRAGONSBREATH/CONDENSER/X448_BIND/v1");
    h.update(nonce);
    h.update(x448_pk.as_bytes());
    *h.finalize().as_bytes()
}

/// Ephemeral enclave session identity (`X448` + `Ed448`), bound into TEE `report_data` via
/// `OperatorId::derive(&ed448_verifying, &x448_session_binding(nonce, &x448_public))`.
pub struct Keypair {
    _x448_secret: X448Secret,
    pub x448_public: X448Public,
    ed448_signing: Ed448SigningKey,
    pub ed448_verifying: Ed448VerifyingKey,
    pub pq_root: [u8; 32],
    pub operator_id: OperatorId,
    /// 32-byte `OperatorId` placed into `EnclaveOffer::shard_pubkey` and attested in TEE `report_data`.
    pub public: [u8; 32],
}

impl Keypair {
    /// Generate fresh OS-CSPRNG ephemeral `X448` + `Ed448` keys bound to `nonce`.
    pub fn generate_for_session(nonce: &[u8; 32]) -> Keypair {
        let x448_secret = X448Secret::generate();
        let x448_public = x448_secret.public_key();
        let ed448_signing = Ed448SigningKey::generate();
        let ed448_verifying = ed448_signing.verifying_key();
        let pq_root = x448_session_binding(nonce, &x448_public);
        let operator_id = OperatorId::derive(&ed448_verifying, &pq_root);
        Keypair {
            _x448_secret: x448_secret,
            x448_public,
            ed448_signing,
            ed448_verifying,
            pq_root,
            operator_id,
            public: operator_id.0,
        }
    }

    /// Sign a self-authenticated `ROLE_QUORUM_SHARD` [`NodeDescriptor`] binding this enclave's
    /// `Ed448`, `X448`, TEE vendor, measurement, and quote digest.
    pub fn sign_enclave_descriptor(
        &self,
        vendor: TeeVendorTag,
        measurement: [u8; 48],
        quote_digest: [u8; 32],
    ) -> NodeDescriptor {
        NodeDescriptor::sign_descriptor(
            &self.ed448_signing,
            self.x448_public,
            [0u8; 32],
            self.pq_root,
            ExecutionDomain::Enclave {
                vendor,
                measurement,
                quote_digest,
            },
            ROLE_QUORUM_SHARD,
            0,
        )
    }

    pub fn client_auth<'a>(&'a self, descriptor: &'a NodeDescriptor) -> ClientAuth<'a> {
        ClientAuth {
            signing_key: &self.ed448_signing,
            descriptor,
        }
    }

    /// Accept a `DRGNET01` (`X448 + ML-KEM-768 + Ed448`) channel as an attested enclave shard.
    /// When `expected_peer_nonce` is `Some(nonce)`, also enforces that the mutually authenticated
    /// peer descriptor advertises `ROLE_QUORUM_SHARD` and binds its `X448` key to `nonce`.
    pub fn accept_enclave_channel(
        &self,
        stream: TcpStream,
        descriptor: &NodeDescriptor,
        client_policy: ClientVerifyPolicy<'_>,
        expected_peer_nonce: Option<&[u8; 32]>,
    ) -> io::Result<Channel> {
        let wrapped = BufferedTcpStream::new(stream)?;
        let mut chan = accept_server(wrapped, &self.ed448_signing, descriptor, client_policy)
            .map_err(map_id_error)?;
        if let Some(nonce) = expected_peer_nonce {
            let peer_desc = chan
                .peer_descriptor()
                .ok_or_else(|| io::Error::new(io::ErrorKind::PermissionDenied, "missing peer descriptor"))?;
            verify_enclave_peer_descriptor(peer_desc, nonce)?;
        }
        chan.set_max_frame_bytes(MAX_FRAME);
        Channel::from_authenticated(chan)
    }
}

fn verify_enclave_peer_descriptor(desc: &NodeDescriptor, nonce: &[u8; 32]) -> io::Result<()> {
    if (desc.roles_mask & ROLE_QUORUM_SHARD) != ROLE_QUORUM_SHARD {
        return Err(io::Error::new(
            io::ErrorKind::PermissionDenied,
            "peer NodeDescriptor missing ROLE_QUORUM_SHARD",
        ));
    }
    let expected_pq = x448_session_binding(nonce, &desc.x448_pk);
    if desc.pq_root != expected_pq {
        return Err(io::Error::new(
            io::ErrorKind::PermissionDenied,
            "peer X448 key is not bound to session nonce in TEE report_data",
        ));
    }
    Ok(())
}

/// Connect to an attested enclave shard over `DRGNET01` (`X448 + ML-KEM-768 + Ed448`), pinning
/// the shard's TEE-attested `OperatorId` (`EnclaveOffer::shard_pubkey`) and verifying its
/// `ROLE_QUORUM_SHARD` + `X448` session binding.
pub fn connect_enclave_channel(
    stream: TcpStream,
    expected_operator: OperatorId,
    nonce: &[u8; 32],
    client_auth: Option<ClientAuth<'_>>,
) -> io::Result<Channel> {
    let wrapped = BufferedTcpStream::new(stream)?;
    let mut chan =
        connect_pinned(wrapped, expected_operator, None, client_auth).map_err(map_id_error)?;
    let peer_desc = chan
        .peer_descriptor()
        .ok_or_else(|| io::Error::new(io::ErrorKind::PermissionDenied, "missing shard descriptor"))?;
    verify_enclave_peer_descriptor(peer_desc, nonce)?;
    chan.set_max_frame_bytes(MAX_FRAME);
    Channel::from_authenticated(chan)
}

pub struct Sealer {
    shared: Arc<(Mutex<ActorState>, Condvar)>,
    ctl: TcpStream,
}

impl Sealer {
    /// Send a tagged `DRGNET01` encrypted frame synchronously (waiting until flushed to the socket).
    pub fn send_tagged(&mut self, tag: u8, body: &[u8]) -> io::Result<()> {
        let (done_tx, done_rx) = mpsc::sync_channel(1);
        {
            let mut st = self.shared.0.lock().unwrap();
            if st.tx_closed {
                return Err(io::Error::new(io::ErrorKind::BrokenPipe, "channel closed"));
            }
            st.outbound.push_back(OutboundFrame {
                tag,
                payload: body.to_vec(),
                done: Some(done_tx),
            });
            self.shared.1.notify_all();
        }
        done_rx
            .recv()
            .unwrap_or_else(|_| Err(io::Error::new(io::ErrorKind::BrokenPipe, "channel actor exited")))
    }

    pub fn send(&mut self, body: &[u8]) -> io::Result<()> {
        self.send_tagged(0, body)
    }

    pub fn try_clone_stream(&self) -> io::Result<TcpStream> {
        self.ctl.try_clone()
    }
}

impl Drop for Sealer {
    fn drop(&mut self) {
        let mut st = self.shared.0.lock().unwrap();
        st.tx_closed = true;
        if st.rx_closed {
            let _ = self.ctl.shutdown(Shutdown::Read);
        }
        self.shared.1.notify_all();
    }
}

pub struct Opener {
    rx: Receiver<io::Result<(u8, Vec<u8>)>>,
    shared: Arc<(Mutex<ActorState>, Condvar)>,
    ctl: TcpStream,
}

impl Opener {
    /// Receive the next decrypted `(tag, payload)` frame from the `DRGNET01` channel.
    pub fn recv_tagged(&mut self) -> io::Result<(u8, Vec<u8>)> {
        let out = self
            .rx
            .recv()
            .unwrap_or_else(|_| Err(io::Error::from(io::ErrorKind::UnexpectedEof)));
        // A queue slot is free: wake an actor holding a frame it could not deliver.
        let _st = self.shared.0.lock().unwrap();
        self.shared.1.notify_all();
        out
    }

    pub fn recv(&mut self) -> io::Result<Vec<u8>> {
        self.recv_tagged().map(|(_, payload)| payload)
    }
}

impl Drop for Opener {
    fn drop(&mut self) {
        let mut st = self.shared.0.lock().unwrap();
        st.rx_closed = true;
        let _ = self.ctl.shutdown(Shutdown::Read);
        self.shared.1.notify_all();
    }
}

/// An authenticated, post-quantum hybrid (`DRGNET01`) duplex link whose `tx` and `rx` halves
/// can be driven concurrently from separate threads.
pub struct Channel {
    pub tx: Sealer,
    pub rx: Opener,
    peer_descriptor: Option<NodeDescriptor>,
}

impl Channel {
    /// Wrap an already-handshaken `DRGNET01` [`AuthenticatedChannel`] into a full-duplex [`Channel`].
    pub fn from_authenticated(
        mut chan: AuthenticatedChannel<BufferedTcpStream>,
    ) -> io::Result<Self> {
        let peer_descriptor = chan.peer_descriptor().copied();
        let max_frame_bytes = chan.max_frame_bytes();
        let ctl_tx = chan.stream_ref().try_clone_ctl()?;
        let ctl_rx = chan.stream_ref().try_clone_ctl()?;
        let ctl_actor = chan.stream_ref().try_clone_ctl()?;
        let shared = chan.stream_mut().promote_to_buffered(max_frame_bytes)?;
        let (rx_tx, rx_rx) = mpsc::sync_channel::<io::Result<(u8, Vec<u8>)>>(RX_QUEUE_FRAMES);

        let actor_shared = shared.clone();
        // A decrypted frame the consumer's full queue could not take yet. While it is held the
        // actor reads nothing more, but still serves outbound sends, so a consumer that sends
        // before it receives never deadlocks against a peer that floods it.
        let mut undelivered: Option<io::Result<(u8, Vec<u8>)>> = None;
        std::thread::spawn(move || loop {
            enum Work {
                Send(OutboundFrame),
                Recv,
                Stop,
            }
            let work = {
                let mut st = actor_shared.0.lock().unwrap();
                loop {
                    if let Some(frame) = st.outbound.pop_front() {
                        break Work::Send(frame);
                    }
                    if let Some(msg) = undelivered.take() {
                        match rx_tx.try_send(msg) {
                            Ok(()) => {}
                            Err(TrySendError::Full(msg)) => undelivered = Some(msg),
                            Err(TrySendError::Disconnected(_)) => {
                                st.rx_closed = true;
                                actor_shared.1.notify_all();
                            }
                        }
                    }
                    if undelivered.is_none() && !st.rx_closed && st.has_rx_ready(max_frame_bytes) {
                        break Work::Recv;
                    }
                    if st.tx_closed
                        && undelivered.is_none()
                        && (st.rx_closed || st.rx_eof || st.rx_err.is_some())
                    {
                        break Work::Stop;
                    }
                    st = actor_shared.1.wait(st).unwrap();
                }
            };
            match work {
                Work::Send(frame) => {
                    let res = chan
                        .send_frame(frame.tag, &frame.payload)
                        .map_err(map_id_error);
                    let failed = res.is_err();
                    if let Some(done) = frame.done {
                        let _ = done.send(res);
                    }
                    if failed {
                        let _ = ctl_actor.shutdown(Shutdown::Both);
                        let mut st = actor_shared.0.lock().unwrap();
                        st.tx_closed = true;
                        while let Some(rem) = st.outbound.pop_front() {
                            if let Some(done) = rem.done {
                                let _ = done.send(Err(io::Error::new(
                                    io::ErrorKind::BrokenPipe,
                                    "channel send failed",
                                )));
                            }
                        }
                        if st.rx_closed {
                            break;
                        }
                    }
                }
                Work::Recv => match chan.recv_frame() {
                    Ok(msg) => undelivered = Some(Ok(msg)),
                    Err(e) => {
                        undelivered = Some(Err(map_id_error(e)));
                        let mut st = actor_shared.0.lock().unwrap();
                        st.rx_closed = true;
                        let _ = ctl_actor.shutdown(Shutdown::Read);
                        actor_shared.1.notify_all();
                    }
                },
                Work::Stop => break,
            }
        });

        Ok(Channel {
            tx: Sealer {
                shared: shared.clone(),
                ctl: ctl_tx,
            },
            rx: Opener {
                rx: rx_rx,
                shared,
                ctl: ctl_rx,
            },
            peer_descriptor,
        })
    }

    pub fn peer_descriptor(&self) -> Option<&NodeDescriptor> {
        self.peer_descriptor.as_ref()
    }

    pub fn send(&mut self, body: &[u8]) -> io::Result<()> {
        self.tx.send(body)
    }

    pub fn recv(&mut self) -> io::Result<Vec<u8>> {
        self.rx.recv()
    }
}

// ---------------------------------------------------------------------------------------------
// Byte codec
// ---------------------------------------------------------------------------------------------

#[derive(Default)]
pub struct Writer(pub Vec<u8>);

impl Writer {
    pub fn tagged(tag: u8) -> Writer {
        Writer(vec![tag])
    }
    pub fn u8(&mut self, v: u8) {
        self.0.push(v);
    }
    pub fn u64(&mut self, v: u64) {
        self.0.extend_from_slice(&v.to_le_bytes());
    }
    pub fn raw(&mut self, v: &[u8]) {
        self.0.extend_from_slice(v);
    }
    pub fn bytes(&mut self, v: &[u8]) {
        self.u64(v.len() as u64);
        self.raw(v);
    }
    pub fn u32s(&mut self, v: &[u32]) {
        self.u64(v.len() as u64);
        v.iter()
            .for_each(|x| self.0.extend_from_slice(&x.to_le_bytes()));
    }
    pub fn mat(&mut self, m: &Mat) {
        self.u64(m.r as u64);
        self.u64(m.c as u64);
        m.d.iter()
            .for_each(|x| self.0.extend_from_slice(&x.to_le_bytes()));
    }
}

pub struct Reader<'a>(pub &'a [u8]);

impl<'a> Reader<'a> {
    pub fn raw(&mut self, n: usize) -> io::Result<&'a [u8]> {
        if n > self.0.len() {
            return Err(invalid("message truncated"));
        }
        let (a, b) = self.0.split_at(n);
        self.0 = b;
        Ok(a)
    }
    pub fn array<const N: usize>(&mut self) -> io::Result<[u8; N]> {
        Ok(self.raw(N)?.try_into().unwrap())
    }
    pub fn u8(&mut self) -> io::Result<u8> {
        Ok(self.raw(1)?[0])
    }
    pub fn u64(&mut self) -> io::Result<u64> {
        Ok(u64::from_le_bytes(self.array()?))
    }
    pub fn size(&mut self) -> io::Result<usize> {
        let v = self.u64()?;
        if v > MAX_FRAME as u64 {
            return Err(invalid("length out of range"));
        }
        Ok(v as usize)
    }
    pub fn bytes(&mut self) -> io::Result<&'a [u8]> {
        let n = self.size()?;
        self.raw(n)
    }
    fn words(&mut self, n: usize) -> io::Result<Vec<u32>> {
        let b = self.raw(
            n.checked_mul(4)
                .ok_or_else(|| invalid("length overflow"))?,
        )?;
        Ok(b.chunks_exact(4)
            .map(|c| u32::from_le_bytes(c.try_into().unwrap()))
            .collect())
    }
    pub fn u32s(&mut self) -> io::Result<Vec<u32>> {
        let n = self.size()?;
        self.words(n)
    }
    /// A matrix of canonical `M31` elements.
    pub fn mat(&mut self) -> io::Result<Mat> {
        let (r, c) = (self.size()?, self.size()?);
        let d = self.words(
            r.checked_mul(c)
                .ok_or_else(|| invalid("shape overflow"))?,
        )?;
        if d.iter().any(|&v| v >= dragons_breath_core::field::P) {
            return Err(invalid("element outside the field"));
        }
        Ok(Mat { r, c, d })
    }
    /// Bytes not yet consumed.
    pub fn remaining(&self) -> usize {
        self.0.len()
    }
    pub fn end(self) -> io::Result<()> {
        if self.0.is_empty() {
            Ok(())
        } else {
            Err(invalid("trailing bytes"))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    use dregg_id::ed448::SECRET_KEY_LEN;
    use dregg_id::node::ROLE_DROPLET_STRIP;

    const SMALL_FRAME: usize = 4096;

    /// A duplex `DRGNET01` pair over loopback whose receive side caps frames at `SMALL_FRAME`.
    fn duplex_pair() -> (Channel, Channel) {
        let sk = Ed448SigningKey::from_seed([0x5Au8; SECRET_KEY_LEN]);
        let vk = sk.verifying_key();
        let desc = NodeDescriptor::sign_descriptor(
            &sk,
            X448Secret::generate().public_key(),
            [0u8; 32],
            [0u8; 32],
            ExecutionDomain::BareMetal { asn: 64512, operator_tag: [7u8; 16] },
            ROLE_DROPLET_STRIP,
            0,
        );
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let server = std::thread::spawn(move || {
            let (s, _) = listener.accept().unwrap();
            let mut chan = accept_server(
                BufferedTcpStream::new(s).unwrap(),
                &sk,
                &desc,
                ClientVerifyPolicy::ServerAuthOnly,
            )
            .unwrap();
            chan.set_max_frame_bytes(SMALL_FRAME);
            Channel::from_authenticated(chan).unwrap()
        });
        let s = TcpStream::connect(addr).unwrap();
        let mut chan = connect_pinned(
            BufferedTcpStream::new(s).unwrap(),
            OperatorId::derive(&vk, &[0u8; 32]),
            Some(vk),
            None,
        )
        .unwrap();
        chan.set_max_frame_bytes(SMALL_FRAME);
        let client = Channel::from_authenticated(chan).unwrap();
        (server.join().unwrap(), client)
    }

    /// WP-2: a peer that streams frames faster than the consumer reads must be throttled by TCP
    /// flow control, not absorbed into `rx_buf` / the decrypted-frame queue. The slow side keeps
    /// sending while flooded, and every frame still arrives in order once it reads.
    #[test]
    fn drgnet_rx_buffer_and_frame_queue_stay_bounded_under_a_flooding_peer() {
        let (mut slow, flood) = duplex_pair();
        const FRAMES: usize = 20_000;
        let frame_len = SMALL_FRAME - 64;
        let sent = Arc::new(AtomicUsize::new(0));
        let sent_bg = sent.clone();
        let Channel { tx: mut flood_tx, rx: mut flood_rx, .. } = flood;
        let blaster = std::thread::spawn(move || {
            for i in 0..FRAMES {
                let mut body = vec![0u8; frame_len];
                body[..8].copy_from_slice(&(i as u64).to_le_bytes());
                flood_tx.send_tagged(9, &body).unwrap();
                sent_bg.store(i + 1, Ordering::Relaxed);
            }
            flood_tx
        });
        std::thread::sleep(Duration::from_millis(1500));

        // The unbounded design read all ~80 MB into memory in this window.
        let in_flight = sent.load(Ordering::Relaxed) * frame_len;
        assert!(
            in_flight < 32 << 20,
            "peer pushed {in_flight} bytes into a non-reading consumer"
        );
        {
            let st = slow.rx.shared.0.lock().unwrap();
            assert!(st.rx_buf.len() <= rx_buf_cap(SMALL_FRAME));
            assert_eq!(st.rx_cap, rx_buf_cap(SMALL_FRAME));
        }

        // The flooded side still sends synchronously while its receive queue is completely full:
        // its actor is not wedged on `undelivered`. (`flood`'s own actor is currently parked in
        // kernel `write_all` against `slow`'s closed TCP window, so `flood_rx` decrypts it as soon
        // as `slow` reopens the window below.)
        slow.tx.send_tagged(3, b"still-alive").unwrap();

        for i in 0..FRAMES {
            let (tag, body) = slow.rx.recv_tagged().unwrap();
            assert_eq!(tag, 9);
            assert_eq!(body.len(), frame_len);
            assert_eq!(u64::from_le_bytes(body[..8].try_into().unwrap()), i as u64);
        }
        let (tag, body) = flood_rx.recv_tagged().unwrap();
        assert_eq!((tag, body.as_slice()), (3, &b"still-alive"[..]));
        drop(blaster.join().unwrap());
    }
}
