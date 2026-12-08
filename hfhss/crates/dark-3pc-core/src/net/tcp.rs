//! Cross-host custodian mesh over TCP.
//!
//! Three custodians run by three operators on separate hosts, plus the client (and, in Mode B, the miner), each with
//! a pinned long-term hybrid identity (Ed25519 and ML-DSA-44, both must verify). A [`Roster`] fixes the identity and
//! operator of every seat and refuses any two seats sharing an operator or a key, so one operator cannot hold two
//! of the three custodian seats under different names.
//!
//! # Link handshake
//!
//! For each link the higher seat (initiator `a`) connects to the lower one (responder `b`; custodians connect to the
//! client and miner as initiators). With `D = "dark-3pc-core/tcp-mesh/v1"`, `sid` the session id and `R` the roster
//! digest:
//!
//! ```text
//! M1  a -> b : "H1" || sid || R || a || b || eA || nA || ek_A
//! M2  b -> a : eB || nB || ct_kem || Sig_b(D || "resp" || th)
//! M3  a -> b : Sig_a(D || "init" || th)
//! keys       : TurboSHAKE256(D || "keys/pq-hybrid-v1" || x25519_ss || mlkem768_ss || th)[0..64]
//! M4  b -> a : AEAD_{k_ba}(seq 0, "confirm")                     key confirmation, before any session frame
//! ```
//!
//! `eA`/`eB` are fresh X25519 ephemerals, `ek_A` is a fresh ML-KEM-768 encapsulation key, and `ct_kem` encapsulates
//! `mlkem768_ss` to it. `th = TurboSHAKE256(D || "th" || M1 || eB || nB || ct_kem)` binds every handshake value.
//! `Sig_s` is the pair (Ed25519, ML-DSA-44 with context `D`) under seat `s`'s pinned keys. Both signatures cover
//! `th`, so a recorded handshake cannot be replayed into another link, seat, session or roster. The all-zero X25519
//! result and non-canonical ML-KEM keys are refused; decapsulation keeps FIPS 203 implicit rejection. Both shared
//! secrets, the decapsulation key and the derived key material are zeroized. `M4` tells the initiator that its own
//! identity was accepted, so a refused initiator fails at setup rather than at its first read. Handshake frames are
//! at most [`HS_MAX`] bytes; handshake bytes are not counted in [`Link::sent`] / [`Link::recv`].
//!
//! # Frames
//!
//! After the handshake each direction is a ChaCha20-Poly1305 channel under its own key: a frame is
//! `len (u64 LE) || ct || tag`, with `len <= MAX_FRAME` the plaintext length, the 8-byte header as associated data and
//! the 96-bit nonce `seq (u64 LE) || 0^32`, `seq` counting frames from zero. A dropped, replayed, reordered, truncated
//! or modified frame fails authentication; the receiving half is then dead and the session aborts with
//! [`WireError::Transport`](super::WireError::Transport). The body is read incrementally, so an unauthenticated
//! sender cannot make the receiver allocate more than it actually sends. Reads and writes carry a timeout, so a dead
//! peer ends the session instead of hanging it.

use super::{urandom32, FrameRead, FrameWrite, Link, Mesh, MAX_FRAME};
use chacha20poly1305::aead::{AeadInPlace, KeyInit};
use chacha20poly1305::{ChaCha20Poly1305, Key, Nonce, Tag};
use curve25519_dalek::montgomery::MontgomeryPoint;
use dark_nonlin::turboshake::turboshake256;
use dsig_realcrypto::mlkem768::{self, MlKem768DecapsKey};
use ed25519_dalek::Signer as _;
use ml_dsa::{EncodedSignature, EncodedVerifyingKey, ExpandedSigningKey, MlDsa44};
use std::io::{Error, ErrorKind, Read, Write};
use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream};
use std::sync::Arc;
use std::time::{Duration, Instant};
use zeroize::{Zeroize, Zeroizing};

pub const DOMAIN: &[u8] = b"dark-3pc-core/tcp-mesh/v1";
/// Custodian seats are `0..3`.
pub const CUSTODIANS: usize = 3;
pub const CLIENT_SEAT: usize = 3;
pub const MINER_SEAT: usize = 4;
pub const SEATS: usize = 5;
/// Largest handshake frame.
pub const HS_MAX: usize = 16 << 10;
pub const MAX_OPERATOR_ID: usize = 64;
pub const ED25519_PK_BYTES: usize = 32;
pub const ED25519_SIG_BYTES: usize = 64;
pub const MLDSA44_PK_BYTES: usize = 1312;
pub const MLDSA44_SIG_BYTES: usize = 2420;
pub const HYBRID_SIG_BYTES: usize = ED25519_SIG_BYTES + MLDSA44_SIG_BYTES;
pub const MLKEM768_EK_BYTES: usize = mlkem768::EK_BYTES;
pub const MLKEM768_CT_BYTES: usize = mlkem768::CT_BYTES;
pub const TAG_BYTES: usize = 16;
const M1_FIXED_BYTES: usize = 2 + 32 + 32 + 1 + 1 + 32 + 32;
const M1_BYTES: usize = M1_FIXED_BYTES + MLKEM768_EK_BYTES;
const M2_BYTES: usize = 64 + MLKEM768_CT_BYTES + HYBRID_SIG_BYTES;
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
    pub ed25519: [u8; ED25519_PK_BYTES],
    pub mldsa44: Vec<u8>,
}

/// A seat's long-term signing keys (zeroized on drop by both key types).
pub struct SeatSecret {
    ed: ed25519_dalek::SigningKey,
    mldsa: ExpandedSigningKey<MlDsa44>,
}

impl SeatSecret {
    pub fn from_seeds(ed_seed: &[u8; 32], mldsa_seed: &[u8; 32]) -> Self {
        let seed = ml_dsa::Seed::from(*mldsa_seed);
        Self { ed: ed25519_dalek::SigningKey::from_bytes(ed_seed), mldsa: ExpandedSigningKey::from_seed(&seed) }
    }

    /// Fresh keys from `/dev/urandom`.
    pub fn generate() -> Self {
        let (mut a, mut b) = (urandom32(), urandom32());
        let s = Self::from_seeds(&a, &b);
        a.zeroize();
        b.zeroize();
        s
    }

    pub fn public(&self, operator_id: &[u8]) -> SeatPublic {
        SeatPublic {
            operator_id: operator_id.to_vec(),
            ed25519: self.ed.verifying_key().to_bytes(),
            mldsa44: self.mldsa.verifying_key().encode().to_vec(),
        }
    }

    fn sign(&self, msg: &[u8]) -> Vec<u8> {
        let mut out = self.ed.sign(msg).to_bytes().to_vec();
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
    /// A public key does not decode, or is a weak (small-order) Ed25519 key.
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

fn ml_vk(pk: &[u8]) -> Option<ml_dsa::VerifyingKey<MlDsa44>> {
    let enc = EncodedVerifyingKey::<MlDsa44>::try_from(pk).ok()?;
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
            let ed = ed25519_dalek::VerifyingKey::from_bytes(&s.ed25519).map_err(|_| RosterError::BadKey(i))?;
            if ed.is_weak() || s.mldsa44.len() != MLDSA44_PK_BYTES || ml_vk(&s.mldsa44).is_none() {
                return Err(RosterError::BadKey(i));
            }
        }
        for i in 0..SEATS {
            for j in i + 1..SEATS {
                let (Some(a), Some(b)) = (&seats[i], &seats[j]) else { continue };
                if a.operator_id == b.operator_id {
                    return Err(RosterError::SharedOperator(i, j));
                }
                if a.ed25519 == b.ed25519 || a.mldsa44 == b.mldsa44 {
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
                    enc.extend_from_slice(&s.ed25519);
                    enc.extend_from_slice(&s.mldsa44);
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
        let (ed_sig, ml_sig) = sig.split_at(ED25519_SIG_BYTES);
        let ed_ok = ed25519_dalek::VerifyingKey::from_bytes(&s.ed25519)
            .map(|vk| vk.verify_strict(msg, &ed25519_dalek::Signature::from_bytes(ed_sig.try_into().unwrap())).is_ok())
            .unwrap_or(false);
        let ml_ok = (|| {
            let vk = ml_vk(&s.mldsa44)?;
            let sig = ml_dsa::Signature::<MlDsa44>::decode(&EncodedSignature::<MlDsa44>::try_from(ml_sig).ok()?)?;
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
    /// Read and write timeout of every established link (a peer silent this long ends the session).
    pub io_timeout: Duration,
    /// Deadline for connecting to, accepting and handshaking with every peer of the mesh.
    pub setup_timeout: Duration,
}

// ------------------------------------------------------------------------------------------------------
// Handshake
// ------------------------------------------------------------------------------------------------------

fn hs_send(s: &mut TcpStream, b: &[u8]) -> std::io::Result<()> {
    debug_assert!(b.len() <= HS_MAX);
    let mut f = (b.len() as u64).to_le_bytes().to_vec();
    f.extend_from_slice(b);
    s.write_all(&f)
}

fn hs_recv(s: &mut TcpStream) -> std::io::Result<Vec<u8>> {
    let mut l = [0u8; 8];
    s.read_exact(&mut l)?;
    let n = u64::from_le_bytes(l);
    if n > HS_MAX as u64 {
        return Err(err(ErrorKind::InvalidData, "oversized handshake frame"));
    }
    let mut b = vec![0u8; n as usize];
    s.read_exact(&mut b)?;
    Ok(b)
}

struct Ephemeral {
    sk: [u8; 32],
    pk: [u8; 32],
    nonce: [u8; 32],
}

impl Drop for Ephemeral {
    fn drop(&mut self) {
        self.sk.zeroize();
    }
}

impl Ephemeral {
    fn new() -> Self {
        let sk = urandom32();
        Self { pk: MontgomeryPoint::mul_base_clamped(sk).to_bytes(), sk, nonce: urandom32() }
    }

    /// `(k_ab, k_ba)` from both confidentialities and the transcript hash; refuses the all-zero X25519 secret.
    fn keys(
        mut self,
        peer: &[u8; 32],
        mut mlkem768_ss: [u8; mlkem768::SHARED_SECRET_BYTES],
        th: &[u8; 32],
    ) -> std::io::Result<([u8; 32], [u8; 32])> {
        let mut x25519_ss = MontgomeryPoint(*peer).mul_clamped(self.sk).to_bytes();
        self.sk.zeroize();
        let low_order = x25519_ss == [0u8; 32];
        let mut k = [0u8; 64];
        ts(&[DOMAIN, b"keys/pq-hybrid-v1", &x25519_ss, &mlkem768_ss, th], &mut k);
        x25519_ss.zeroize();
        mlkem768_ss.zeroize();
        if low_order {
            k.zeroize();
            return Err(err(ErrorKind::InvalidData, "low-order ephemeral"));
        }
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

fn signed(role: &[u8], th: &[u8; 32]) -> Vec<u8> {
    [DOMAIN, role, th].concat()
}

fn configure(s: &TcpStream, t: Duration) -> std::io::Result<()> {
    s.set_nodelay(true)?;
    s.set_read_timeout(Some(t))?;
    s.set_write_timeout(Some(t))
}

/// Run the initiator side as `ep.seat` towards responder seat `b`, returning the authenticated link.
fn initiate(ep: &TcpEndpoint, mut s: TcpStream, b: usize) -> std::io::Result<Link> {
    configure(&s, ep.setup_timeout)?;
    let eph = Ephemeral::new();
    let kem_dk = MlKem768DecapsKey::generate();
    let mut m1 = Vec::with_capacity(M1_BYTES);
    m1.extend_from_slice(b"H1");
    m1.extend_from_slice(&ep.session_id);
    m1.extend_from_slice(&ep.roster.digest);
    m1.extend_from_slice(&[ep.seat as u8, b as u8]);
    m1.extend_from_slice(&eph.pk);
    m1.extend_from_slice(&eph.nonce);
    m1.extend_from_slice(kem_dk.encapsulation_key());
    hs_send(&mut s, &m1)?;
    let m2 = hs_recv(&mut s)?;
    if m2.len() != M2_BYTES {
        return Err(err(ErrorKind::InvalidData, "malformed handshake response"));
    }
    let (e_b, n_b) = (&m2[..32], &m2[32..64]);
    let ct_end = 64 + MLKEM768_CT_BYTES;
    let ct_kem = &m2[64..ct_end];
    let th = transcript(&m1, e_b, n_b, ct_kem);
    if !ep.roster.verify(b, &signed(b"resp", &th), &m2[ct_end..]) {
        return Err(err(ErrorKind::PermissionDenied, "responder identity signature rejected"));
    }
    hs_send(&mut s, &ep.secret.sign(&signed(b"init", &th)))?;
    let mlkem768_ss = Zeroizing::new(
        kem_dk
            .decapsulate(ct_kem.try_into().unwrap())
            .map_err(|_| err(ErrorKind::InvalidData, "ML-KEM-768 decapsulation failed"))?,
    );
    drop(kem_dk);
    let (k_ab, k_ba) = eph.keys(e_b.try_into().unwrap(), *mlkem768_ss, &th)?;
    finish(s, k_ab, k_ba, ep.io_timeout, false)
}

/// Run the responder side as `ep.seat`; `accept_seat` decides which initiator seats may connect. Returns the
/// initiator's seat and the authenticated link.
fn respond(ep: &TcpEndpoint, mut s: TcpStream, accept_seat: impl Fn(usize) -> bool) -> std::io::Result<(usize, Link)> {
    configure(&s, ep.setup_timeout)?;
    let m1 = hs_recv(&mut s)?;
    if m1.len() != M1_BYTES || &m1[..2] != b"H1" {
        return Err(err(ErrorKind::InvalidData, "malformed handshake hello"));
    }
    if m1[2..34] != ep.session_id || m1[34..66] != ep.roster.digest {
        return Err(err(ErrorKind::PermissionDenied, "handshake for another session or roster"));
    }
    let (a, b) = (m1[66] as usize, m1[67] as usize);
    if b != ep.seat || a == b || a >= SEATS || ep.roster.seat(a).is_none() || !accept_seat(a) {
        return Err(err(ErrorKind::PermissionDenied, "unexpected handshake seats"));
    }
    let e_a: [u8; 32] = m1[68..100].try_into().unwrap();
    let ek_a: [u8; MLKEM768_EK_BYTES] = m1[M1_FIXED_BYTES..].try_into().unwrap();
    mlkem768::validate_ek(&ek_a).map_err(|_| err(ErrorKind::InvalidData, "invalid ML-KEM-768 encapsulation key"))?;
    let (ct_kem, ss_kem) = mlkem768::encapsulate(&ek_a)
        .map_err(|_| err(ErrorKind::InvalidData, "ML-KEM-768 encapsulation failed"))?;
    let mlkem768_ss = Zeroizing::new(ss_kem);
    let eph = Ephemeral::new();
    let th = transcript(&m1, &eph.pk, &eph.nonce, &ct_kem);
    let mut m2 = Vec::with_capacity(M2_BYTES);
    m2.extend_from_slice(&eph.pk);
    m2.extend_from_slice(&eph.nonce);
    m2.extend_from_slice(&ct_kem);
    m2.extend_from_slice(&ep.secret.sign(&signed(b"resp", &th)));
    hs_send(&mut s, &m2)?;
    let m3 = hs_recv(&mut s)?;
    if !ep.roster.verify(a, &signed(b"init", &th), &m3) {
        return Err(err(ErrorKind::PermissionDenied, "initiator identity signature rejected"));
    }
    let (k_ab, k_ba) = eph.keys(&e_a, *mlkem768_ss, &th)?;
    Ok((a, finish(s, k_ba, k_ab, ep.io_timeout, true)?))
}

/// Build the frame halves and run `M4`: the responder sends the confirmation, the initiator requires it.
fn finish(s: TcpStream, mut k_send: [u8; 32], mut k_recv: [u8; 32], io_timeout: Duration, responder: bool) -> std::io::Result<Link> {
    let mut w = AeadWriter { s: s.try_clone()?, aead: ChaCha20Poly1305::new(Key::from_slice(&k_send)), seq: 0, dead: false };
    let mut r = AeadReader { s, aead: ChaCha20Poly1305::new(Key::from_slice(&k_recv)), seq: 0, dead: false };
    k_send.zeroize();
    k_recv.zeroize();
    if responder {
        w.write_frame(CONFIRM)?;
    } else if r.read_frame()? != CONFIRM {
        return Err(err(ErrorKind::InvalidData, "bad key confirmation"));
    }
    configure(&r.s, io_timeout)?;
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

struct AeadWriter {
    s: TcpStream,
    aead: ChaCha20Poly1305,
    seq: u64,
    dead: bool,
}

impl AeadWriter {
    fn write_inner(&mut self, payload: &[u8]) -> std::io::Result<()> {
        if payload.len() > MAX_FRAME {
            return Err(err(ErrorKind::InvalidInput, "oversized frame"));
        }
        if self.seq == u64::MAX {
            return Err(err(ErrorKind::Other, "frame sequence exhausted"));
        }
        let hdr = (payload.len() as u64).to_le_bytes();
        let mut f = Vec::with_capacity(8 + payload.len() + TAG_BYTES);
        f.extend_from_slice(&hdr);
        f.extend_from_slice(payload);
        let tag = self
            .aead
            .encrypt_in_place_detached(&nonce(self.seq), &hdr, &mut f[8..])
            .map_err(|_| err(ErrorKind::Other, "frame encryption failed"))?;
        f.extend_from_slice(&tag);
        self.s.write_all(&f)?;
        self.seq += 1;
        Ok(())
    }
}

impl FrameWrite for AeadWriter {
    fn write_frame(&mut self, payload: &[u8]) -> std::io::Result<()> {
        if self.dead {
            return Err(err(ErrorKind::BrokenPipe, "link closed after an earlier failure"));
        }
        let r = self.write_inner(payload);
        if r.is_err() {
            self.dead = true;
            let _ = self.s.shutdown(Shutdown::Both);
        }
        r
    }
}

struct AeadReader {
    s: TcpStream,
    aead: ChaCha20Poly1305,
    seq: u64,
    dead: bool,
}

impl AeadReader {
    fn read_inner(&mut self) -> std::io::Result<Vec<u8>> {
        let mut hdr = [0u8; 8];
        self.s.read_exact(&mut hdr)?;
        let len = u64::from_le_bytes(hdr);
        if len > MAX_FRAME as u64 {
            return Err(err(ErrorKind::InvalidData, "oversized frame"));
        }
        let total = len as usize + TAG_BYTES;
        // grows with the bytes actually received, never ahead of them by more than 1 MiB
        let mut buf = Vec::with_capacity(total.min(1 << 20));
        (&mut self.s).take(total as u64).read_to_end(&mut buf)?;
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
}

impl FrameRead for AeadReader {
    fn read_frame(&mut self) -> std::io::Result<Vec<u8>> {
        if self.dead {
            return Err(err(ErrorKind::BrokenPipe, "link closed after an earlier failure"));
        }
        let r = self.read_inner();
        if r.is_err() {
            self.dead = true;
            let _ = self.s.shutdown(Shutdown::Both);
        }
        r
    }
}

// ------------------------------------------------------------------------------------------------------
// Mesh setup
// ------------------------------------------------------------------------------------------------------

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

fn accept_until(l: &TcpListener, deadline: Instant) -> std::io::Result<TcpStream> {
    l.set_nonblocking(true)?;
    let r = loop {
        match l.accept() {
            Ok((s, _)) => break Ok(s),
            Err(e) if e.kind() == ErrorKind::WouldBlock => {
                if Instant::now() >= deadline {
                    break Err(err(ErrorKind::TimedOut, "mesh setup deadline passed while accepting"));
                }
                std::thread::sleep(Duration::from_millis(2));
            }
            Err(e) if e.kind() == ErrorKind::Interrupted => {}
            Err(e) => break Err(e),
        }
    };
    l.set_nonblocking(false)?;
    let s = r?;
    s.set_nonblocking(false)?;
    Ok(s)
}

impl TcpEndpoint {
    /// Custodian side: connect to every lower custodian at `addrs[j]`, accept every higher custodian on `listener`
    /// (required for seats 0 and 1), then connect to the client at `addrs[CLIENT_SEAT]` and, if `miner`, to the miner
    /// at `addrs[MINER_SEAT]`. Every link is authenticated against the roster; any failed handshake aborts setup.
    pub fn start_mesh(&self, listener: Option<&TcpListener>, addrs: &[Option<SocketAddr>; SEATS], miner: bool) -> std::io::Result<Mesh> {
        let id = self.seat;
        if id >= CUSTODIANS {
            return Err(err(ErrorKind::InvalidInput, "not a custodian seat"));
        }
        if miner && self.roster.seat(MINER_SEAT).is_none() {
            return Err(err(ErrorKind::InvalidInput, "roster has no miner seat"));
        }
        let deadline = Instant::now() + self.setup_timeout;
        let addr = |j: usize| addrs[j].ok_or_else(|| err(ErrorKind::InvalidInput, "missing peer address"));
        let mut peers: [Option<Link>; 3] = [None, None, None];
        for j in 0..id {
            peers[j] = Some(initiate(self, connect_until(addr(j)?, deadline)?, j)?);
        }
        if id + 1 < CUSTODIANS {
            let l = listener.ok_or_else(|| err(ErrorKind::InvalidInput, "custodian seat needs a listener"))?;
            for _ in id + 1..CUSTODIANS {
                let s = accept_until(l, deadline)?;
                let (a, link) = respond(self, s, |a| a > id && a < CUSTODIANS && peers[a].is_none())?;
                peers[a] = Some(link);
            }
        }
        let client = initiate(self, connect_until(addr(CLIENT_SEAT)?, deadline)?, CLIENT_SEAT)?;
        let miner = if miner { Some(initiate(self, connect_until(addr(MINER_SEAT)?, deadline)?, MINER_SEAT)?) } else { None };
        Ok(Mesh::assemble(id, peers, client, miner))
    }

    /// Client or miner side: accept the three custodians on `listener`, returning their links indexed by custodian.
    pub fn accept_custodians(&self, listener: &TcpListener) -> std::io::Result<Vec<Link>> {
        if self.seat != CLIENT_SEAT && self.seat != MINER_SEAT {
            return Err(err(ErrorKind::InvalidInput, "not a client or miner seat"));
        }
        let deadline = Instant::now() + self.setup_timeout;
        let mut links: [Option<Link>; CUSTODIANS] = [None, None, None];
        for _ in 0..CUSTODIANS {
            let s = accept_until(listener, deadline)?;
            let (a, link) = respond(self, s, |a| a < CUSTODIANS && links[a].is_none())?;
            links[a] = Some(link);
        }
        Ok(links.into_iter().map(Option::unwrap).collect())
    }
}

#[cfg(test)]
mod tests;
