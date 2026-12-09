//! Cross-host custodian mesh over TCP.
//!
//! Three custodians run by three operators on separate hosts, plus the client (and, in Mode B, the miner), each with
//! a pinned long-term hybrid identity (Ed448 and ML-DSA-87, both must verify). A [`Roster`] fixes the identity and
//! operator of every seat and refuses any two seats sharing an operator or a key, so one operator cannot hold two
//! of the three custodian seats under different names.
//!
//! # Link handshake
//!
//! For each link the higher seat (initiator `a`) connects to the lower one (responder `b`; custodians connect to the
//! client and miner as initiators). With `D = "dark-3pc-core/tcp-mesh/v3"`, `sid` the session id and `R` the roster
//! digest:
//!
//! ```text
//! M1  a -> b : body = "H3" || sid || R || a || b || eA || nA || ek_A ;  body || Sig_a(D || "hello" || h1)
//! M2  b -> a : eB || nB || ct_kem || Sig_b(D || "resp" || th)
//! M3  a -> b : Sig_a(D || "init" || th)
//! keys       : TurboSHAKE256(D || "keys/pq-hybrid-v2" || mlkem1024_ss || x448_ss || th)[0..64]
//! M4  b -> a : AEAD_{k_ba}(seq 0, "confirm")                     key confirmation, before any session frame
//! ```
//!
//! `eA`/`eB` are fresh 56-byte X448 ephemerals, `ek_A` is a fresh ML-KEM-1024 encapsulation key, and `ct_kem`
//! encapsulates `mlkem1024_ss` to it. `h1 = TurboSHAKE256(D || "h1" || body)` and `th = TurboSHAKE256(D || "th" ||
//! M1 || eB || nB || ct_kem)` with `M1` including its signature, so `th` binds every handshake value. `Sig_s` is the
//! pair (Ed448 and ML-DSA-87, both with RFC 8032 / FIPS 204 context `D`) under seat `s`'s pinned keys; the three
//! labels `hello`, `resp`, `init` keep the roles apart.
//!
//! Every primitive sits at NIST category 5 or the 224-bit classical level: ML-KEM-1024 and ML-DSA-87 are the
//! CNSA 2.0 KEM and signature, and X448 / Ed448 replace X25519 / Ed25519, which the December 2026 NSA advisory
//! (PP-26-4956) flags along with every other 256-bit curve. The classical legs stay so that the mesh remains
//! secure if either lattice scheme falls; the combiner is a hash over fixed-length secrets and the full transcript,
//! so breaking it needs both legs of the KEX (and both signatures for the identities).
//!
//! The initiator signs first: the responder verifies `Sig_a` on `M1` against the pinned seat before it encapsulates
//! or signs anything, so a stranger who learns `sid` (it travels in clear) cannot make a responder spend an ML-DSA-87
//! signature. A replayed `M1` from a real initiator passes that check, which is why the responder still requires
//! `M3`: `th` covers the responder's fresh `eB`, `nB` and `ct_kem`, so only the holder of `a`'s long-term keys can
//! sign it, and only the holder of `eA`'s and `ek_A`'s secrets could use the resulting keys. A replayed `M1` is
//! additionally refused before signing when the same accept loop has already verified it once.
//!
//! The all-zero (low-order) X448 result, small-order or non-canonical Ed448 keys and non-canonical ML-KEM keys are
//! refused; decapsulation keeps FIPS 203 implicit rejection with a full-length constant-time ciphertext comparison. Both shared secrets, the decapsulation key and the derived key material are zeroized. `M4` tells the
//! initiator that its own identity was accepted, so a refused initiator fails at setup rather than at its first
//! read. Handshake frames are at most [`HS_MAX`] bytes; handshake bytes are not counted in [`Link::sent`] /
//! [`Link::recv`].
//!
//! # Setup deadlines and strangers
//!
//! Every handshake read and write gets only the time left before an absolute deadline, recomputed per syscall, so
//! a peer dribbling one byte at a time cannot stretch it. A listener runs its handshakes concurrently (at most
//! [`MAX_PENDING_HANDSHAKES`] at once), each capped at [`HANDSHAKE_BUDGET`] and at the setup deadline. A connection
//! whose handshake fails, times out or claims a seat that is already filled is dropped alone; the listener keeps
//! accepting until every wanted seat holds an authenticated link or the setup deadline passes. Handshakes still in
//! flight when setup ends are shut down.
//!
//! # Frames
//!
//! After the handshake each direction is a ChaCha20-Poly1305 channel under its own key: a frame is
//! `len (u64 LE) || ct || tag`, with `len <= MAX_FRAME` the plaintext length, the 8-byte header as associated data and
//! the 96-bit nonce `seq (u64 LE) || 0^32`, `seq` counting frames from zero. A dropped, replayed, reordered, truncated
//! or modified frame fails authentication; the receiving half is then dead and the session aborts with
//! [`WireError::Transport`](super::WireError::Transport). The body is read incrementally, so an unauthenticated
//! sender cannot make the receiver allocate more than it actually sends. Each frame has an absolute deadline of
//! [`TcpEndpoint::io_timeout`] plus `len` at [`MIN_FRAME_RATE`] bytes per second, so a dead or dribbling peer ends
//! the session instead of hanging it.

use super::{urandom32, FrameRead, FrameWrite, Link, Mesh, MAX_FRAME};
use chacha20poly1305::aead::{AeadInPlace, KeyInit};
use chacha20poly1305::{ChaCha20Poly1305, Key, Nonce, Tag};
use dark_nonlin::turboshake::turboshake256;
use dregg_id::ed448::{Ed448Signature, Ed448SigningKey, Ed448VerifyingKey};
use dregg_id::x448::{X448Public, X448Secret, X448_LEN};
use dsig_realcrypto::mlkem1024::{self, MlKem1024DecapsKey};
use ml_dsa::{EncodedSignature, EncodedVerifyingKey, ExpandedSigningKey, MlDsa87};
use std::collections::HashSet;
use std::io::{Error, ErrorKind, Read, Write};
use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream};
use std::sync::{mpsc, Arc, Mutex};
use std::time::{Duration, Instant};
use zeroize::{Zeroize, Zeroizing};

pub const DOMAIN: &[u8] = b"dark-3pc-core/tcp-mesh/v3";
/// Custodian seats are `0..3`.
pub const CUSTODIANS: usize = 3;
pub const CLIENT_SEAT: usize = 3;
pub const MINER_SEAT: usize = 4;
pub const SEATS: usize = 5;
/// Largest handshake frame.
pub const HS_MAX: usize = 16 << 10;
pub const MAX_OPERATOR_ID: usize = 64;
pub const ED448_SEED_BYTES: usize = dregg_id::ed448::SECRET_KEY_LEN;
pub const ED448_PK_BYTES: usize = dregg_id::ed448::PUBLIC_KEY_LEN;
pub const ED448_SIG_BYTES: usize = dregg_id::ed448::SIGNATURE_LEN;
pub const MLDSA87_PK_BYTES: usize = 2592;
pub const MLDSA87_SIG_BYTES: usize = 4627;
pub const HYBRID_SIG_BYTES: usize = ED448_SIG_BYTES + MLDSA87_SIG_BYTES;
pub const MLKEM1024_EK_BYTES: usize = mlkem1024::EK_BYTES;
pub const MLKEM1024_CT_BYTES: usize = mlkem1024::CT_BYTES;
/// Bytes of an X448 ephemeral public key.
pub const X448_BYTES: usize = X448_LEN;
pub const TAG_BYTES: usize = 16;
/// Longest a listener spends on one inbound handshake, whatever is left of the setup deadline.
pub const HANDSHAKE_BUDGET: Duration = Duration::from_secs(10);
/// Inbound handshakes a listener runs at once; further connections wait in the kernel backlog.
pub const MAX_PENDING_HANDSHAKES: usize = 16;
/// Throughput floor for session frames: a frame of `len` bytes gets `io_timeout + len / MIN_FRAME_RATE` seconds.
pub const MIN_FRAME_RATE: u64 = 1 << 20;
/// `"H3" || sid || R || a || b`, then `eA` starts.
const M1_EPH_OFFSET: usize = 2 + 32 + 32 + 1 + 1;
const M1_FIXED_BYTES: usize = M1_EPH_OFFSET + X448_BYTES + 32;
const M1_BODY_BYTES: usize = M1_FIXED_BYTES + MLKEM1024_EK_BYTES;
const M1_BYTES: usize = M1_BODY_BYTES + HYBRID_SIG_BYTES;
/// `eB || nB`, then `ct_kem` starts.
const M2_CT_OFFSET: usize = X448_BYTES + 32;
const M2_BYTES: usize = M2_CT_OFFSET + MLKEM1024_CT_BYTES + HYBRID_SIG_BYTES;
const _: () = assert!(M1_BYTES <= HS_MAX && M2_BYTES <= HS_MAX);
const CONFIRM: &[u8] = b"confirm";

fn err(kind: ErrorKind, msg: &'static str) -> Error {
    Error::new(kind, msg)
}

fn ts(parts: &[&[u8]], out: &mut [u8]) {
    let mut buf = Vec::with_capacity(parts.iter().map(|p| p.len()).sum());
    for p in parts {
        buf.extend_from_slice(p);
    }
    turboshake256(&buf, 0x1F, out);
    buf.zeroize();
}

// ------------------------------------------------------------------------------------------------------
// Identities and roster
// ------------------------------------------------------------------------------------------------------

/// A seat's pinned public identity.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SeatPublic {
    /// The operator running the seat (1 to [`MAX_OPERATOR_ID`] bytes).
    pub operator_id: Vec<u8>,
    pub ed448: [u8; ED448_PK_BYTES],
    pub mldsa87: Vec<u8>,
}

/// A seat's long-term signing keys (zeroized on drop by both key types).
pub struct SeatSecret {
    ed: Ed448SigningKey,
    mldsa: ExpandedSigningKey<MlDsa87>,
    /// Hybrid signatures produced so far.
    #[cfg(test)]
    signs: std::sync::atomic::AtomicUsize,
}

impl SeatSecret {
    /// Keys from an RFC 8032 Ed448 seed and a FIPS 204 ML-DSA-87 seed `xi`.
    pub fn from_seeds(ed448_seed: &[u8; ED448_SEED_BYTES], mldsa87_seed: &[u8; 32]) -> Self {
        let seed = ml_dsa::Seed::from(*mldsa87_seed);
        Self {
            ed: Ed448SigningKey::from_seed(*ed448_seed),
            mldsa: ExpandedSigningKey::from_seed(&seed),
            #[cfg(test)]
            signs: Default::default(),
        }
    }

    /// Fresh keys from `/dev/urandom`.
    pub fn generate() -> Self {
        let mut ed = Zeroizing::new([0u8; ED448_SEED_BYTES]);
        let (mut a, mut b) = (urandom32(), urandom32());
        ed[..32].copy_from_slice(&a);
        ed[32..].copy_from_slice(&b[..ED448_SEED_BYTES - 32]);
        a.zeroize();
        b.zeroize();
        let mut ml = urandom32();
        let s = Self::from_seeds(&ed, &ml);
        ml.zeroize();
        s
    }

    pub fn public(&self, operator_id: &[u8]) -> SeatPublic {
        SeatPublic {
            operator_id: operator_id.to_vec(),
            ed448: *self.ed.verifying_key().as_bytes(),
            mldsa87: self.mldsa.verifying_key().encode().to_vec(),
        }
    }

    fn sign(&self, msg: &[u8]) -> Vec<u8> {
        #[cfg(test)]
        self.signs.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let mut out = self.ed.sign_ctx(DOMAIN, msg).expect("Ed448 context within 255 bytes").to_bytes().to_vec();
        let sig = self.mldsa.sign_deterministic(msg, DOMAIN).expect("ML-DSA context within 255 bytes");
        out.extend_from_slice(&sig.encode());
        out
    }
}

/// Why a roster was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RosterError {
    /// A custodian seat or the client seat is empty.
    MissingSeat(usize),
    /// Operator id empty or longer than [`MAX_OPERATOR_ID`].
    BadOperatorId(usize),
    /// A public key does not decode, or is a non-canonical or small-order Ed448 key.
    BadKey(usize),
    /// Two seats share an operator id.
    SharedOperator(usize, usize),
    /// Two seats share a public key.
    SharedKey(usize, usize),
}

/// Pinned identities of every seat: custodians `0..3`, the client [`CLIENT_SEAT`], optionally the miner
/// [`MINER_SEAT`].
#[derive(Clone, Debug)]
pub struct Roster {
    seats: [Option<SeatPublic>; SEATS],
    digest: [u8; 32],
}

fn ml_vk(pk: &[u8]) -> Option<ml_dsa::VerifyingKey<MlDsa87>> {
    let enc = EncodedVerifyingKey::<MlDsa87>::try_from(pk).ok()?;
    Some(ml_dsa::VerifyingKey::decode(&enc))
}

impl Roster {
    pub fn new(seats: [Option<SeatPublic>; SEATS]) -> Result<Self, RosterError> {
        for i in 0..=CLIENT_SEAT {
            if seats[i].is_none() {
                return Err(RosterError::MissingSeat(i));
            }
        }
        for (i, s) in seats.iter().enumerate() {
            let Some(s) = s else { continue };
            if s.operator_id.is_empty() || s.operator_id.len() > MAX_OPERATOR_ID {
                return Err(RosterError::BadOperatorId(i));
            }
            // strict decoding refuses non-canonical encodings and the 4-torsion (small-order) points
            Ed448VerifyingKey::from_bytes(s.ed448).map_err(|_| RosterError::BadKey(i))?;
            if s.mldsa87.len() != MLDSA87_PK_BYTES || ml_vk(&s.mldsa87).is_none() {
                return Err(RosterError::BadKey(i));
            }
        }
        for i in 0..SEATS {
            for j in i + 1..SEATS {
                let (Some(a), Some(b)) = (&seats[i], &seats[j]) else { continue };
                if a.operator_id == b.operator_id {
                    return Err(RosterError::SharedOperator(i, j));
                }
                if a.ed448 == b.ed448 || a.mldsa87 == b.mldsa87 {
                    return Err(RosterError::SharedKey(i, j));
                }
            }
        }
        let mut enc = DOMAIN.to_vec();
        enc.extend_from_slice(b"roster");
        for s in &seats {
            match s {
                None => enc.push(0),
                Some(s) => {
                    enc.push(1);
                    enc.push(s.operator_id.len() as u8);
                    enc.extend_from_slice(&s.operator_id);
                    enc.extend_from_slice(&s.ed448);
                    enc.extend_from_slice(&s.mldsa87);
                }
            }
        }
        let mut digest = [0u8; 32];
        turboshake256(&enc, 0x1F, &mut digest);
        Ok(Self { seats, digest })
    }

    pub fn digest(&self) -> [u8; 32] {
        self.digest
    }

    pub fn seat(&self, i: usize) -> Option<&SeatPublic> {
        self.seats.get(i).and_then(Option::as_ref)
    }

    fn verify(&self, seat: usize, msg: &[u8], sig: &[u8]) -> bool {
        let Some(s) = self.seat(seat) else { return false };
        if sig.len() != HYBRID_SIG_BYTES {
            return false;
        }
        let (ed_sig, ml_sig) = sig.split_at(ED448_SIG_BYTES);
        let ed_ok = Ed448VerifyingKey::from_bytes(s.ed448)
            .and_then(|vk| vk.verify_ctx_strict(DOMAIN, msg, &Ed448Signature::from_bytes(ed_sig.try_into().unwrap())))
            .is_ok();
        let ml_ok = (|| {
            let vk = ml_vk(&s.mldsa87)?;
            let sig = ml_dsa::Signature::<MlDsa87>::decode(&EncodedSignature::<MlDsa87>::try_from(ml_sig).ok()?)?;
            Some(vk.verify_with_context(msg, DOMAIN, &sig))
        })()
        .unwrap_or(false);
        ed_ok & ml_ok
    }
}

/// One seat's view of a session: who it is, the session, the pinned roster and its timeouts.
pub struct TcpEndpoint {
    pub seat: usize,
    pub session_id: [u8; 32],
    pub roster: Arc<Roster>,
    pub secret: Arc<SeatSecret>,
    /// Per-frame deadline of every established link: a frame of `len` bytes must be fully read or written within
    /// `io_timeout + len / MIN_FRAME_RATE` seconds of starting, so a silent or dribbling peer ends the session.
    pub io_timeout: Duration,
    /// Absolute deadline for connecting to, accepting and handshaking with every peer of the mesh; one inbound
    /// handshake additionally gets at most [`HANDSHAKE_BUDGET`].
    pub setup_timeout: Duration,
}

// ------------------------------------------------------------------------------------------------------
// Handshake
// ------------------------------------------------------------------------------------------------------

/// Time left before `deadline`, or `TimedOut` once it has passed.
fn left(deadline: Instant) -> std::io::Result<Duration> {
    let d = deadline.saturating_duration_since(Instant::now());
    if d.is_zero() {
        return Err(err(ErrorKind::TimedOut, "deadline passed"));
    }
    Ok(d)
}

/// `start + span`, with `span` clamped so an absurd timeout cannot overflow `Instant`.
fn after(start: Instant, span: Duration) -> Instant {
    start + span.min(Duration::from_secs(1 << 30))
}

/// Some platforms report an expired socket timeout as `WouldBlock`.
fn timed_out(e: Error) -> Error {
    if e.kind() == ErrorKind::WouldBlock {
        err(ErrorKind::TimedOut, "socket timeout")
    } else {
        e
    }
}

/// A socket whose every read and write syscall gets only the time left before one absolute `deadline`, so a peer
/// moving one byte per syscall cannot extend the operation past it.
struct Timed<'a> {
    s: &'a TcpStream,
    deadline: Instant,
}

impl Read for Timed<'_> {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        self.s.set_read_timeout(Some(left(self.deadline)?))?;
        let mut s = self.s;
        s.read(buf).map_err(timed_out)
    }
}

impl Write for Timed<'_> {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        self.s.set_write_timeout(Some(left(self.deadline)?))?;
        let mut s = self.s;
        s.write(buf).map_err(timed_out)
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

fn hs_send(s: &TcpStream, deadline: Instant, b: &[u8]) -> std::io::Result<()> {
    debug_assert!(b.len() <= HS_MAX);
    let mut f = (b.len() as u64).to_le_bytes().to_vec();
    f.extend_from_slice(b);
    Timed { s, deadline }.write_all(&f)
}

fn hs_recv(s: &TcpStream, deadline: Instant) -> std::io::Result<Vec<u8>> {
    let mut t = Timed { s, deadline };
    let mut l = [0u8; 8];
    t.read_exact(&mut l)?;
    let n = u64::from_le_bytes(l);
    if n > HS_MAX as u64 {
        return Err(err(ErrorKind::InvalidData, "oversized handshake frame"));
    }
    let mut b = vec![0u8; n as usize];
    t.read_exact(&mut b)?;
    Ok(b)
}

/// A fresh X448 ephemeral (its secret zeroized on drop by [`X448Secret`]) and the hello/response nonce.
struct Ephemeral {
    sk: X448Secret,
    pk: [u8; X448_BYTES],
    nonce: [u8; 32],
}

impl Ephemeral {
    fn new() -> Self {
        let mut raw = [0u8; X448_BYTES];
        let (mut a, mut b) = (urandom32(), urandom32());
        raw[..32].copy_from_slice(&a);
        raw[32..].copy_from_slice(&b[..X448_BYTES - 32]);
        a.zeroize();
        b.zeroize();
        let sk = X448Secret::from_bytes(raw);
        raw.zeroize();
        Self { pk: sk.public_key().0, sk, nonce: urandom32() }
    }

    /// `(k_ab, k_ba)` from both confidentialities and the transcript hash; refuses a low-order peer ephemeral
    /// (the all-zero X448 result, RFC 7748 §6.2).
    fn keys(
        self,
        peer: &[u8; X448_BYTES],
        mut mlkem1024_ss: [u8; mlkem1024::SHARED_SECRET_BYTES],
        th: &[u8; 32],
    ) -> std::io::Result<([u8; 32], [u8; 32])> {
        let dh = self.sk.diffie_hellman(&X448Public::from_bytes(*peer));
        drop(self);
        let Ok(x448_ss) = dh else {
            mlkem1024_ss.zeroize();
            return Err(err(ErrorKind::InvalidData, "low-order ephemeral"));
        };
        let x448_ss = Zeroizing::new(x448_ss);
        let mut k = [0u8; 64];
        ts(&[DOMAIN, b"keys/pq-hybrid-v2", &mlkem1024_ss, &x448_ss[..], th], &mut k);
        mlkem1024_ss.zeroize();
        let (mut ab, mut ba) = ([0u8; 32], [0u8; 32]);
        ab.copy_from_slice(&k[..32]);
        ba.copy_from_slice(&k[32..]);
        k.zeroize();
        Ok((ab, ba))
    }
}

fn transcript(m1: &[u8], e_b: &[u8], n_b: &[u8], ct_kem: &[u8]) -> [u8; 32] {
    let mut th = [0u8; 32];
    ts(&[DOMAIN, b"th", m1, e_b, n_b, ct_kem], &mut th);
    th
}

/// `h1`, the digest of the unsigned part of `M1` that the initiator's hello signature covers.
fn hello_hash(body: &[u8]) -> [u8; 32] {
    let mut h1 = [0u8; 32];
    ts(&[DOMAIN, b"h1", body], &mut h1);
    h1
}

fn signed(role: &[u8], th: &[u8; 32]) -> Vec<u8> {
    [DOMAIN, role, th].concat()
}

/// Run the initiator side as `ep.seat` towards responder seat `b`, returning the authenticated link.
fn initiate(ep: &TcpEndpoint, s: TcpStream, b: usize, deadline: Instant) -> std::io::Result<Link> {
    s.set_nodelay(true)?;
    let eph = Ephemeral::new();
    let kem_dk = MlKem1024DecapsKey::generate();
    let mut m1 = Vec::with_capacity(M1_BYTES);
    m1.extend_from_slice(b"H3");
    m1.extend_from_slice(&ep.session_id);
    m1.extend_from_slice(&ep.roster.digest);
    m1.extend_from_slice(&[ep.seat as u8, b as u8]);
    m1.extend_from_slice(&eph.pk);
    m1.extend_from_slice(&eph.nonce);
    m1.extend_from_slice(kem_dk.encapsulation_key());
    let h1 = hello_hash(&m1);
    m1.extend_from_slice(&ep.secret.sign(&signed(b"hello", &h1)));
    hs_send(&s, deadline, &m1)?;
    let m2 = hs_recv(&s, deadline)?;
    if m2.len() != M2_BYTES {
        return Err(err(ErrorKind::InvalidData, "malformed handshake response"));
    }
    let (e_b, n_b) = (&m2[..X448_BYTES], &m2[X448_BYTES..M2_CT_OFFSET]);
    let ct_end = M2_CT_OFFSET + MLKEM1024_CT_BYTES;
    let ct_kem = &m2[M2_CT_OFFSET..ct_end];
    let th = transcript(&m1, e_b, n_b, ct_kem);
    if !ep.roster.verify(b, &signed(b"resp", &th), &m2[ct_end..]) {
        return Err(err(ErrorKind::PermissionDenied, "responder identity signature rejected"));
    }
    hs_send(&s, deadline, &ep.secret.sign(&signed(b"init", &th)))?;
    let mlkem1024_ss = Zeroizing::new(
        kem_dk
            .decapsulate(ct_kem.try_into().unwrap())
            .map_err(|_| err(ErrorKind::InvalidData, "ML-KEM-1024 decapsulation failed"))?,
    );
    drop(kem_dk);
    let (k_ab, k_ba) = eph.keys(e_b.try_into().unwrap(), *mlkem1024_ss, &th)?;
    finish(s, k_ab, k_ba, ep.io_timeout, deadline, false)
}

fn lock<T>(m: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    m.lock().unwrap_or_else(std::sync::PoisonError::into_inner)
}

/// The inbound seats one accept loop still waits for, shared by its concurrent handshakes.
struct Seats {
    /// `open[a]`: initiator seat `a` may still claim a link.
    open: Mutex<[bool; SEATS]>,
    /// `h1` of every hello whose signature verified in this accept loop.
    hellos: Mutex<HashSet<[u8; 32]>>,
}

impl Seats {
    fn new(want: impl Fn(usize) -> bool) -> Self {
        Self { open: Mutex::new(std::array::from_fn(want)), hellos: Mutex::default() }
    }

    fn is_open(&self, a: usize) -> bool {
        lock(&self.open)[a]
    }

    /// Close seat `a` for this handshake; false if another handshake already holds it.
    fn claim(&self, a: usize) -> bool {
        std::mem::replace(&mut lock(&self.open)[a], false)
    }

    fn reopen(&self, a: usize) {
        lock(&self.open)[a] = true;
    }

    /// Record a verified hello; false if this exact hello was verified before.
    fn first_hello(&self, h1: [u8; 32]) -> bool {
        lock(&self.hellos).insert(h1)
    }
}

/// Run the responder side as `ep.seat` for one inbound connection, admitting only an initiator whose seat is open
/// in `seats`, with every read and write done by `deadline`. Returns the initiator's seat and the authenticated link.
fn respond(ep: &TcpEndpoint, s: TcpStream, seats: &Seats, deadline: Instant) -> std::io::Result<(usize, Link)> {
    s.set_nodelay(true)?;
    let m1 = hs_recv(&s, deadline)?;
    if m1.len() != M1_BYTES || &m1[..2] != b"H3" {
        return Err(err(ErrorKind::InvalidData, "malformed handshake hello"));
    }
    if m1[2..34] != ep.session_id || m1[34..66] != ep.roster.digest {
        return Err(err(ErrorKind::PermissionDenied, "handshake for another session or roster"));
    }
    let (a, b) = (m1[66] as usize, m1[67] as usize);
    if b != ep.seat || a == b || a >= SEATS || ep.roster.seat(a).is_none() || !seats.is_open(a) {
        return Err(err(ErrorKind::PermissionDenied, "unexpected handshake seats"));
    }
    let (body, sig_a) = m1.split_at(M1_BODY_BYTES);
    let h1 = hello_hash(body);
    // Encapsulation and the responder's own signature run only for a hello signed by seat `a`'s pinned keys.
    if !ep.roster.verify(a, &signed(b"hello", &h1), sig_a) {
        return Err(err(ErrorKind::PermissionDenied, "initiator hello signature rejected"));
    }
    // A recorded hello still verifies; refusing a repeat here keeps it from buying a second responder signature.
    // A first-seen replay gets M2 but cannot produce M3 over the fresh `th`, nor derive the keys.
    if !seats.first_hello(h1) {
        return Err(err(ErrorKind::PermissionDenied, "replayed handshake hello"));
    }
    let e_a: [u8; X448_BYTES] = body[M1_EPH_OFFSET..M1_EPH_OFFSET + X448_BYTES].try_into().unwrap();
    let ek_a: [u8; MLKEM1024_EK_BYTES] = body[M1_FIXED_BYTES..].try_into().unwrap();
    mlkem1024::validate_ek(&ek_a).map_err(|_| err(ErrorKind::InvalidData, "invalid ML-KEM-1024 encapsulation key"))?;
    let (ct_kem, ss_kem) = mlkem1024::encapsulate(&ek_a)
        .map_err(|_| err(ErrorKind::InvalidData, "ML-KEM-1024 encapsulation failed"))?;
    let mlkem1024_ss = Zeroizing::new(ss_kem);
    let eph = Ephemeral::new();
    let th = transcript(&m1, &eph.pk, &eph.nonce, &ct_kem);
    let mut m2 = Vec::with_capacity(M2_BYTES);
    m2.extend_from_slice(&eph.pk);
    m2.extend_from_slice(&eph.nonce);
    m2.extend_from_slice(&ct_kem);
    m2.extend_from_slice(&ep.secret.sign(&signed(b"resp", &th)));
    hs_send(&s, deadline, &m2)?;
    let m3 = hs_recv(&s, deadline)?;
    if !ep.roster.verify(a, &signed(b"init", &th), &m3) {
        return Err(err(ErrorKind::PermissionDenied, "initiator identity signature rejected"));
    }
    let (k_ab, k_ba) = eph.keys(&e_a, *mlkem1024_ss, &th)?;
    // Only an initiator that produced M3 can claim, so two claims for one seat mean the seat's own keys connected
    // twice; the second is refused before M4, so its initiator fails setup instead of holding a dead link.
    if !seats.claim(a) {
        return Err(err(ErrorKind::PermissionDenied, "seat already holds a link"));
    }
    match finish(s, k_ba, k_ab, ep.io_timeout, deadline, true) {
        Ok(link) => Ok((a, link)),
        Err(e) => {
            seats.reopen(a);
            Err(e)
        }
    }
}

/// Build the frame halves and run `M4` by `hs_deadline`: the responder sends the confirmation, the initiator
/// requires it.
fn finish(
    s: TcpStream,
    mut k_send: [u8; 32],
    mut k_recv: [u8; 32],
    io_timeout: Duration,
    hs_deadline: Instant,
    responder: bool,
) -> std::io::Result<Link> {
    let mut w = AeadWriter { s: s.try_clone()?, aead: ChaCha20Poly1305::new(Key::from_slice(&k_send)), seq: 0, dead: false, io_timeout };
    let mut r = AeadReader { s, aead: ChaCha20Poly1305::new(Key::from_slice(&k_recv)), seq: 0, dead: false, io_timeout };
    k_send.zeroize();
    k_recv.zeroize();
    if responder {
        w.write_by(CONFIRM, Some(hs_deadline))?;
    } else if r.read_by(Some(hs_deadline))? != CONFIRM {
        return Err(err(ErrorKind::InvalidData, "bad key confirmation"));
    }
    Ok(Link::from_halves(Box::new(w), Box::new(r), true))
}

// ------------------------------------------------------------------------------------------------------
// AEAD frame halves
// ------------------------------------------------------------------------------------------------------

fn nonce(seq: u64) -> Nonce {
    let mut n = [0u8; 12];
    n[..8].copy_from_slice(&seq.to_le_bytes());
    *Nonce::from_slice(&n)
}

/// Deadline of a frame of `len` bytes started at `start`: `io_timeout` plus `len` at [`MIN_FRAME_RATE`], never past
/// `cap`.
fn frame_deadline(start: Instant, io_timeout: Duration, len: usize, cap: Option<Instant>) -> Instant {
    let allowance = Duration::from_micros((len as u64).saturating_mul(1_000_000) / MIN_FRAME_RATE);
    let d = after(start, io_timeout.saturating_add(allowance));
    cap.map_or(d, |c| d.min(c))
}

struct AeadWriter {
    s: TcpStream,
    aead: ChaCha20Poly1305,
    seq: u64,
    dead: bool,
    io_timeout: Duration,
}

impl AeadWriter {
    fn write_inner(&mut self, payload: &[u8], cap: Option<Instant>) -> std::io::Result<()> {
        if payload.len() > MAX_FRAME {
            return Err(err(ErrorKind::InvalidInput, "oversized frame"));
        }
        if self.seq == u64::MAX {
            return Err(err(ErrorKind::Other, "frame sequence exhausted"));
        }
        let deadline = frame_deadline(Instant::now(), self.io_timeout, payload.len(), cap);
        let hdr = (payload.len() as u64).to_le_bytes();
        let mut f = Vec::with_capacity(8 + payload.len() + TAG_BYTES);
        f.extend_from_slice(&hdr);
        f.extend_from_slice(payload);
        let tag = self
            .aead
            .encrypt_in_place_detached(&nonce(self.seq), &hdr, &mut f[8..])
            .map_err(|_| err(ErrorKind::Other, "frame encryption failed"))?;
        f.extend_from_slice(&tag);
        Timed { s: &self.s, deadline }.write_all(&f)?;
        self.seq += 1;
        Ok(())
    }

    fn write_by(&mut self, payload: &[u8], cap: Option<Instant>) -> std::io::Result<()> {
        if self.dead {
            return Err(err(ErrorKind::BrokenPipe, "link closed after an earlier failure"));
        }
        let r = self.write_inner(payload, cap);
        if r.is_err() {
            self.dead = true;
            let _ = self.s.shutdown(Shutdown::Both);
        }
        r
    }
}

impl FrameWrite for AeadWriter {
    fn write_frame(&mut self, payload: &[u8]) -> std::io::Result<()> {
        self.write_by(payload, None)
    }
}

struct AeadReader {
    s: TcpStream,
    aead: ChaCha20Poly1305,
    seq: u64,
    dead: bool,
    io_timeout: Duration,
}

impl AeadReader {
    fn read_inner(&mut self, cap: Option<Instant>) -> std::io::Result<Vec<u8>> {
        let start = Instant::now();
        let mut hdr = [0u8; 8];
        Timed { s: &self.s, deadline: frame_deadline(start, self.io_timeout, 0, cap) }.read_exact(&mut hdr)?;
        let len = u64::from_le_bytes(hdr);
        if len > MAX_FRAME as u64 {
            return Err(err(ErrorKind::InvalidData, "oversized frame"));
        }
        let total = len as usize + TAG_BYTES;
        let deadline = frame_deadline(start, self.io_timeout, len as usize, cap);
        // grows with the bytes actually received, never ahead of them by more than 1 MiB
        let mut buf = Vec::with_capacity(total.min(1 << 20));
        Timed { s: &self.s, deadline }.take(total as u64).read_to_end(&mut buf)?;
        if buf.len() != total {
            return Err(err(ErrorKind::UnexpectedEof, "truncated frame"));
        }
        let tag = Tag::clone_from_slice(&buf[len as usize..]);
        buf.truncate(len as usize);
        self.aead
            .decrypt_in_place_detached(&nonce(self.seq), &hdr, &mut buf, &tag)
            .map_err(|_| err(ErrorKind::InvalidData, "frame authentication failed"))?;
        self.seq += 1;
        Ok(buf)
    }

    fn read_by(&mut self, cap: Option<Instant>) -> std::io::Result<Vec<u8>> {
        if self.dead {
            return Err(err(ErrorKind::BrokenPipe, "link closed after an earlier failure"));
        }
        let r = self.read_inner(cap);
        if r.is_err() {
            self.dead = true;
            let _ = self.s.shutdown(Shutdown::Both);
        }
        r
    }
}

impl FrameRead for AeadReader {
    fn read_frame(&mut self) -> std::io::Result<Vec<u8>> {
        self.read_by(None)
    }
}

// ------------------------------------------------------------------------------------------------------
// Mesh setup
// ------------------------------------------------------------------------------------------------------

/// How long the accept loop sleeps between listener polls when nothing is pending.
const ACCEPT_POLL: Duration = Duration::from_millis(2);

fn connect_until(addr: SocketAddr, deadline: Instant) -> std::io::Result<TcpStream> {
    loop {
        let left = deadline.saturating_duration_since(Instant::now());
        if left.is_zero() {
            return Err(err(ErrorKind::TimedOut, "mesh setup deadline passed while connecting"));
        }
        match TcpStream::connect_timeout(&addr, left.min(Duration::from_secs(5))) {
            Ok(s) => return Ok(s),
            Err(_) => std::thread::sleep(Duration::from_millis(10).min(left)),
        }
    }
}

/// One handshake's outcome, tagged with the accept loop's connection number.
type Inbound = (u64, std::io::Result<(usize, Link)>);

/// Accept on `l` until every seat `want` admits holds an authenticated link, or fail with `TimedOut` at `deadline`.
///
/// Handshakes run concurrently, at most [`MAX_PENDING_HANDSHAKES`] at a time, each by
/// `min(deadline, accepted + HANDSHAKE_BUDGET)`. A failed handshake costs only its own connection. Handshakes still in
/// flight when the loop ends are shut down, so a stalled stranger does not hold up the return.
fn accept_seats(ep: &TcpEndpoint, l: &TcpListener, deadline: Instant, want: impl Fn(usize) -> bool) -> std::io::Result<[Option<Link>; SEATS]> {
    let need = (0..SEATS).filter(|&a| want(a)).count();
    let seats = Seats::new(want);
    l.set_nonblocking(true)?;
    let out = std::thread::scope(|sc| {
        let (tx, rx) = mpsc::channel::<Inbound>();
        let mut links: [Option<Link>; SEATS] = std::array::from_fn(|_| None);
        let mut got = 0usize;
        let mut inflight: Vec<(u64, TcpStream)> = Vec::new();
        let mut next = 0u64;
        let r = loop {
            if got == need {
                break Ok(());
            }
            let now = Instant::now();
            if now >= deadline {
                break Err(err(ErrorKind::TimedOut, "mesh setup deadline passed while accepting"));
            }
            if inflight.len() < MAX_PENDING_HANDSHAKES {
                match l.accept() {
                    Ok((s, _)) => {
                        // a socket that cannot be prepared is dropped alone
                        let Ok(handle) = s.set_nonblocking(false).and_then(|()| s.try_clone()) else { continue };
                        let (id, tx, seats) = (next, tx.clone(), &seats);
                        next += 1;
                        inflight.push((id, handle));
                        let hs_deadline = deadline.min(after(now, HANDSHAKE_BUDGET));
                        sc.spawn(move || {
                            let _ = tx.send((id, respond(ep, s, seats, hs_deadline)));
                        });
                        continue;
                    }
                    Err(e) if matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::Interrupted | ErrorKind::ConnectionAborted | ErrorKind::ConnectionReset) => {}
                    Err(e) => break Err(e),
                }
            }
            if let Ok((id, res)) = rx.recv_timeout(ACCEPT_POLL.min(deadline.saturating_duration_since(now))) {
                inflight.retain(|(i, _)| *i != id);
                if let Ok((a, link)) = res {
                    links[a] = Some(link);
                    got += 1;
                }
            }
        };
        for (_, s) in &inflight {
            let _ = s.shutdown(Shutdown::Both);
        }
        r.map(|()| links)
    });
    let restore = l.set_nonblocking(false);
    let links = out?;
    restore?;
    Ok(links)
}

impl TcpEndpoint {
    /// Custodian side: connect to every lower custodian at `addrs[j]`, accept every higher custodian on `listener`
    /// (required for seats 0 and 1), then connect to the client at `addrs[CLIENT_SEAT]` and, if `miner`, to the miner
    /// at `addrs[MINER_SEAT]`. Every link is authenticated against the roster. A failed outbound handshake aborts
    /// setup; a failed inbound one drops only that connection, and setup fails if the higher custodians have not all
    /// connected by the setup deadline.
    pub fn start_mesh(&self, listener: Option<&TcpListener>, addrs: &[Option<SocketAddr>; SEATS], miner: bool) -> std::io::Result<Mesh> {
        let id = self.seat;
        if id >= CUSTODIANS {
            return Err(err(ErrorKind::InvalidInput, "not a custodian seat"));
        }
        if miner && self.roster.seat(MINER_SEAT).is_none() {
            return Err(err(ErrorKind::InvalidInput, "roster has no miner seat"));
        }
        let deadline = after(Instant::now(), self.setup_timeout);
        let addr = |j: usize| addrs[j].ok_or_else(|| err(ErrorKind::InvalidInput, "missing peer address"));
        let mut peers: [Option<Link>; 3] = [None, None, None];
        for j in 0..id {
            peers[j] = Some(initiate(self, connect_until(addr(j)?, deadline)?, j, deadline)?);
        }
        if id + 1 < CUSTODIANS {
            let l = listener.ok_or_else(|| err(ErrorKind::InvalidInput, "custodian seat needs a listener"))?;
            let mut inbound = accept_seats(self, l, deadline, |a| a > id && a < CUSTODIANS)?;
            for a in id + 1..CUSTODIANS {
                peers[a] = inbound[a].take();
            }
        }
        let client = initiate(self, connect_until(addr(CLIENT_SEAT)?, deadline)?, CLIENT_SEAT, deadline)?;
        let miner = if miner { Some(initiate(self, connect_until(addr(MINER_SEAT)?, deadline)?, MINER_SEAT, deadline)?) } else { None };
        Ok(Mesh::assemble(id, peers, client, miner))
    }

    /// Client or miner side: accept the three custodians on `listener`, returning their links indexed by custodian.
    /// Connections that fail their handshake are dropped and the listener keeps accepting until the setup deadline.
    pub fn accept_custodians(&self, listener: &TcpListener) -> std::io::Result<Vec<Link>> {
        if self.seat != CLIENT_SEAT && self.seat != MINER_SEAT {
            return Err(err(ErrorKind::InvalidInput, "not a client or miner seat"));
        }
        let deadline = after(Instant::now(), self.setup_timeout);
        let mut links = accept_seats(self, listener, deadline, |a| a < CUSTODIANS)?;
        Ok(links[..CUSTODIANS].iter_mut().map(|l| l.take().expect("every custodian seat is filled")).collect())
    }
}

#[cfg(test)]
mod tests;
