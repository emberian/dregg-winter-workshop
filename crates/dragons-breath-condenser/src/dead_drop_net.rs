//! The dead drop over the network: a [`Board`] replica behind a small HTTP/1.1 server
//! (`dragon_dead_drop serve`), and the clients that post to it and pick up from it privately.
//!
//! | route | request body | response body |
//! |---|---|---|
//! | `GET /epoch-meta` | | JSON [`EpochMeta`] |
//! | `POST /post` | payload | [`Receipt`] (48 bytes) |
//! | `POST /pir-xor` | selection bit-vector | board digest (32) then the XOR of the selected slots |
//! | `GET /hint` | | `filled`, `lwe_dim` (`u64`), `A` seed (32), `H` (`u32` LE) |
//! | `POST /pir-lwe` | `filled` (`u64`) then `n_slots` `u32` | `slot_bytes` `u32`; `409` if the board moved |
//!
//! ## What a server learns about the wanted slot
//! [`pickup_xor_tcp`]: nothing, information-theoretically, as long as the two replicas do not pool their
//! queries. [`pickup_lwe_tcp`]: nothing under decisional LWE at [`LWE_DIM`]. The client derives the public
//! matrix seed itself ([`lwe_a_seed`]) and refuses any other seed or a smaller dimension, so the server
//! cannot choose weak parameters. Both still reveal that a pickup happened, when, and from where. A server
//! that corrupts chosen slots and watches whether the client comes back learns something from the client's
//! reaction; the transport here neither authenticates servers nor encrypts traffic.
//!
//! Payloads are sealed ([`seal`]) under a per-result key carried, with the receipt, in a [`Ticket`] that
//! travels over the owner's private channel.

use std::fs::File;
use std::io::{self, BufRead, BufReader, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use chacha20poly1305::aead::{Aead, KeyInit, Payload};
use chacha20poly1305::{ChaCha20Poly1305, Nonce};
use dragons_breath_core::field::Xof;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};

use crate::dead_drop::{
    open_slot, xor_answer, xor_query, xor_reconstruct, Board, DeadDropError, LweHint, LweParams, LwePirClient, LwePirServer,
    LweQuery, Receipt, XorQuery, LWE_DIM,
};
use crate::wire::os_random;

const TIMEOUT: Duration = Duration::from_secs(60);
const MAX_HEADER: u64 = 8 << 10;
const MAX_RESPONSE: usize = 1 << 30;

#[derive(Debug)]
pub enum DropError {
    Io(io::Error),
    Board(DeadDropError),
    Http { status: u16, body: String },
    Protocol(&'static str),
    /// The two replicas answered from different board contents.
    ReplicaMismatch,
}

impl std::fmt::Display for DropError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for DropError {}
impl From<io::Error> for DropError {
    fn from(e: io::Error) -> Self {
        DropError::Io(e)
    }
}
impl From<DeadDropError> for DropError {
    fn from(e: DeadDropError) -> Self {
        DropError::Board(e)
    }
}

/// The public matrix seed for single-server pickup: a function of the epoch and board shape only.
pub fn lwe_a_seed(epoch: u64, n_slots: usize, slot_bytes: usize) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(b"DRAGONSBREATH/DEADDROP/LWE-A-SEED/v1");
    h.update(epoch.to_le_bytes());
    h.update((n_slots as u64).to_le_bytes());
    h.update((slot_bytes as u64).to_le_bytes());
    h.finalize().into()
}

// ---------------------------------------------------------------------------------------------
// Server
// ---------------------------------------------------------------------------------------------

struct Snapshot {
    filled: usize,
    pir: LwePirServer,
    hint: Vec<u8>,
}

/// One replica's state.
pub struct Replica {
    board: Mutex<Board>,
    snapshot: Mutex<Option<Arc<Snapshot>>>,
    /// Every PIR query exactly as received: `kind` (1 XOR, 2 LWE), `u32` length, bytes.
    query_log: Option<Mutex<File>>,
}

struct Reply {
    status: u16,
    body: Vec<u8>,
}

fn ok(body: Vec<u8>) -> Reply {
    Reply { status: 200, body }
}

fn fail(status: u16, m: impl std::fmt::Display) -> Reply {
    Reply { status, body: m.to_string().into_bytes() }
}

impl Replica {
    pub fn new(board: Board, query_log: Option<File>) -> Replica {
        Replica { board: Mutex::new(board), snapshot: Mutex::new(None), query_log: query_log.map(Mutex::new) }
    }

    fn log(&self, kind: u8, q: &[u8]) -> io::Result<()> {
        let Some(f) = &self.query_log else { return Ok(()) };
        let mut rec = vec![kind];
        rec.extend_from_slice(&(q.len() as u32).to_le_bytes());
        rec.extend_from_slice(q);
        f.lock().expect("query log lock").write_all(&rec)
    }

    /// The LWE server and encoded hint for the board's current contents.
    fn snapshot(&self) -> Result<Arc<Snapshot>, DeadDropError> {
        let mut cache = self.snapshot.lock().expect("snapshot lock");
        let board = self.board.lock().expect("board lock").clone();
        if let Some(s) = cache.as_ref() {
            if s.filled == board.filled() {
                return Ok(s.clone());
            }
        }
        let seed = lwe_a_seed(board.epoch(), board.n_slots(), board.slot_bytes());
        let (pir, h) = LwePirServer::new(&board, seed, LWE_DIM)?;
        let mut hint = (board.filled() as u64).to_le_bytes().to_vec();
        hint.extend_from_slice(&(h.params.lwe_dim as u64).to_le_bytes());
        hint.extend_from_slice(&h.a_seed);
        h.h.iter().for_each(|v| hint.extend_from_slice(&v.to_le_bytes()));
        let s = Arc::new(Snapshot { filled: board.filled(), pir, hint });
        *cache = Some(s.clone());
        Ok(s)
    }

    fn route(&self, method: &str, path: &str, body: &[u8]) -> Reply {
        match (method, path) {
            ("GET", "/epoch-meta") => {
                let b = self.board.lock().expect("board lock");
                let digest: String = b.digest().iter().map(|x| format!("{x:02x}")).collect();
                let v = json!({"epoch": b.epoch(), "n_slots": b.n_slots(), "slot_bytes": b.slot_bytes(),
                    "filled": b.filled(), "digest": digest});
                ok(v.to_string().into_bytes())
            }
            ("POST", "/post") => match self.board.lock().expect("board lock").post(body) {
                Ok(r) => ok(r.to_bytes().to_vec()),
                Err(e @ DeadDropError::PayloadTooLarge { .. }) => fail(413, e),
                Err(e) => fail(409, e),
            },
            ("POST", "/pir-xor") => {
                if let Err(e) = self.log(1, body) {
                    return fail(500, e);
                }
                let b = self.board.lock().expect("board lock");
                match xor_answer(&b, &XorQuery(body.to_vec())) {
                    Ok(a) => ok([&b.digest()[..], &a].concat()),
                    Err(e) => fail(400, e),
                }
            }
            ("GET", "/hint") => match self.snapshot() {
                Ok(s) => ok(s.hint.clone()),
                Err(e) => fail(500, e),
            },
            ("POST", "/pir-lwe") => {
                if body.len() < 8 || (body.len() - 8) % 4 != 0 {
                    return fail(400, "malformed query");
                }
                if let Err(e) = self.log(2, &body[8..]) {
                    return fail(500, e);
                }
                let s = match self.snapshot() {
                    Ok(s) => s,
                    Err(e) => return fail(500, e),
                };
                if u64::from_le_bytes(body[..8].try_into().unwrap()) != s.filled as u64 {
                    return fail(409, "the board changed since the hint was fetched");
                }
                let q = LweQuery(body[8..].chunks_exact(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect());
                match s.pir.answer(&q) {
                    Ok(a) => ok(a.iter().flat_map(|v| v.to_le_bytes()).collect()),
                    Err(e) => fail(400, e),
                }
            }
            _ => fail(404, "no such route"),
        }
    }

    fn handle(&self, stream: TcpStream) -> io::Result<()> {
        stream.set_nodelay(true)?;
        stream.set_read_timeout(Some(TIMEOUT))?;
        stream.set_write_timeout(Some(TIMEOUT))?;
        let max_body = {
            let b = self.board.lock().expect("board lock");
            (8 + 4 * b.n_slots()).max(b.slot_bytes())
        };
        let mut r = BufReader::new(stream.try_clone()?);
        let reply = match read_head(&mut r) {
            Ok((line, len)) if len <= max_body => {
                let mut body = vec![0; len];
                r.read_exact(&mut body)?;
                let mut parts = line.split_whitespace();
                match (parts.next(), parts.next()) {
                    (Some(m), Some(p)) => self.route(m, p, &body),
                    _ => fail(400, "malformed request line"),
                }
            }
            Ok(_) => fail(413, "request body too large"),
            Err(e) => fail(400, e),
        };
        let mut w = stream;
        let head = format!(
            "HTTP/1.1 {} X\r\nContent-Length: {}\r\nContent-Type: application/octet-stream\r\nConnection: close\r\n\r\n",
            reply.status,
            reply.body.len()
        );
        w.write_all(&[head.as_bytes(), &reply.body].concat())
    }

    /// Accept connections forever, one thread each.
    pub fn serve(self: Arc<Self>, listener: TcpListener) -> io::Result<()> {
        for stream in listener.incoming() {
            let stream = stream?;
            let me = self.clone();
            std::thread::spawn(move || {
                if let Err(e) = me.handle(stream) {
                    eprintln!("dead drop connection: {e}");
                }
            });
        }
        Ok(())
    }
}

/// The first line and the `Content-Length` of an HTTP message.
fn read_head(r: &mut impl BufRead) -> io::Result<(String, usize)> {
    let bad = |m: &str| io::Error::new(io::ErrorKind::InvalidData, m.to_string());
    let mut head = r.take(MAX_HEADER);
    let mut first = String::new();
    head.read_line(&mut first)?;
    let mut len = 0usize;
    loop {
        let mut line = String::new();
        if head.read_line(&mut line)? == 0 {
            return Err(bad("headers truncated"));
        }
        if line == "\r\n" || line == "\n" {
            break;
        }
        if let Some((k, v)) = line.split_once(':') {
            if k.eq_ignore_ascii_case("content-length") {
                len = v.trim().parse().map_err(|_| bad("bad content length"))?;
            }
        }
    }
    Ok((first, len))
}

// ---------------------------------------------------------------------------------------------
// Client
// ---------------------------------------------------------------------------------------------

fn request(addr: SocketAddr, method: &str, path: &str, body: &[u8]) -> Result<Vec<u8>, DropError> {
    let mut s = TcpStream::connect_timeout(&addr, Duration::from_secs(20))?;
    s.set_nodelay(true)?;
    s.set_read_timeout(Some(TIMEOUT))?;
    s.set_write_timeout(Some(TIMEOUT))?;
    let head = format!("{method} {path} HTTP/1.1\r\nHost: {addr}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n", body.len());
    s.write_all(&[head.as_bytes(), body].concat())?;
    let mut r = BufReader::new(s);
    let (line, len) = read_head(&mut r)?;
    let status: u16 = line.split_whitespace().nth(1).and_then(|c| c.parse().ok()).ok_or(DropError::Protocol("bad status line"))?;
    if len > MAX_RESPONSE {
        return Err(DropError::Protocol("response too large"));
    }
    let mut out = Vec::new();
    r.take(len as u64).read_to_end(&mut out)?;
    if out.len() != len {
        return Err(DropError::Protocol("response truncated"));
    }
    if status != 200 {
        return Err(DropError::Http { status, body: String::from_utf8_lossy(&out).into_owned() });
    }
    Ok(out)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EpochMeta {
    pub epoch: u64,
    pub n_slots: usize,
    pub slot_bytes: usize,
    pub filled: usize,
    /// Hex of [`Board::digest`].
    pub digest: String,
}

pub fn epoch_meta(addr: SocketAddr) -> Result<EpochMeta, DropError> {
    let v: Value = serde_json::from_slice(&request(addr, "GET", "/epoch-meta", &[])?).map_err(|_| DropError::Protocol("bad metadata"))?;
    let n = |k: &str| v[k].as_u64().ok_or(DropError::Protocol("bad metadata"));
    Ok(EpochMeta {
        epoch: n("epoch")?,
        n_slots: n("n_slots")? as usize,
        slot_bytes: n("slot_bytes")? as usize,
        filled: n("filled")? as usize,
        digest: v["digest"].as_str().ok_or(DropError::Protocol("bad metadata"))?.to_string(),
    })
}

pub fn post(addr: SocketAddr, payload: &[u8]) -> Result<Receipt, DropError> {
    Receipt::from_bytes(&request(addr, "POST", "/post", payload)?).ok_or(DropError::Protocol("bad receipt"))
}

/// Post to both replicas and require identical receipts. There must be a single poster per epoch: two posting
/// concurrently can interleave differently on the replicas, which this reports as a mismatch.
pub fn post_replicated(replicas: [SocketAddr; 2], payload: &[u8]) -> Result<Receipt, DropError> {
    let a = post(replicas[0], payload)?;
    let b = post(replicas[1], payload)?;
    if a != b {
        return Err(DropError::ReplicaMismatch);
    }
    Ok(a)
}

fn meta_for(addr: SocketAddr, receipt: &Receipt) -> Result<EpochMeta, DropError> {
    let m = epoch_meta(addr)?;
    if m.epoch != receipt.epoch || receipt.slot >= m.n_slots {
        return Err(DropError::Protocol("the receipt is not for this board"));
    }
    Ok(m)
}

/// Two-server XOR PIR over TCP.
pub fn pickup_xor_tcp(replicas: [SocketAddr; 2], receipt: &Receipt, rng: &mut Xof) -> Result<Vec<u8>, DropError> {
    let m = meta_for(replicas[0], receipt)?;
    let other = meta_for(replicas[1], receipt)?;
    if (m.n_slots, m.slot_bytes) != (other.n_slots, other.slot_bytes) {
        return Err(DropError::ReplicaMismatch);
    }
    let queries = xor_query(m.n_slots, receipt.slot, rng)?;
    let mut answers = Vec::new();
    for (addr, q) in replicas.iter().zip(&queries) {
        let a = request(*addr, "POST", "/pir-xor", &q.0)?;
        if a.len() != 32 + m.slot_bytes {
            return Err(DropError::Protocol("answer has the wrong length"));
        }
        answers.push(a);
    }
    if answers[0][..32] != answers[1][..32] {
        return Err(DropError::ReplicaMismatch);
    }
    Ok(open_slot(&xor_reconstruct(&answers[0][32..], &answers[1][32..]), receipt)?)
}

/// Single-server LWE PIR over TCP.
pub fn pickup_lwe_tcp(replica: SocketAddr, receipt: &Receipt, rng: &mut Xof) -> Result<Vec<u8>, DropError> {
    let m = meta_for(replica, receipt)?;
    let params = LweParams::standard(m.n_slots, m.slot_bytes)?;
    let raw = request(replica, "GET", "/hint", &[])?;
    if raw.len() != 48 + params.hint_bytes() {
        return Err(DropError::Protocol("hint has the wrong length"));
    }
    let a_seed: [u8; 32] = raw[16..48].try_into().unwrap();
    if u64::from_le_bytes(raw[8..16].try_into().unwrap()) != params.lwe_dim as u64
        || a_seed != lwe_a_seed(m.epoch, m.n_slots, m.slot_bytes)
    {
        return Err(DropError::Protocol("server proposed parameters other than the standard ones"));
    }
    let h = raw[48..].chunks_exact(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect();
    let client = LwePirClient::new(LweHint { params, a_seed, h });
    let (q, state) = client.query(receipt.slot, rng)?;
    let mut body = raw[..8].to_vec();
    q.0.iter().for_each(|v| body.extend_from_slice(&v.to_le_bytes()));
    let a = request(replica, "POST", "/pir-lwe", &body)?;
    if a.len() != params.answer_bytes() {
        return Err(DropError::Protocol("answer has the wrong length"));
    }
    let ans: Vec<u32> = a.chunks_exact(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect();
    Ok(open_slot(&client.recover(&state, &ans)?, receipt)?)
}

// ---------------------------------------------------------------------------------------------
// Sealed results
// ---------------------------------------------------------------------------------------------

/// Bytes [`seal`] adds to a plaintext.
pub const SEAL_OVERHEAD: usize = 12 + 16;

/// `nonce || ChaCha20-Poly1305(key, plaintext)`, bound to the epoch.
pub fn seal(key: &[u8; 32], epoch: u64, plaintext: &[u8]) -> Vec<u8> {
    let nonce: [u8; 12] = os_random()[..12].try_into().unwrap();
    let ct = ChaCha20Poly1305::new(key.into())
        .encrypt(Nonce::from_slice(&nonce), Payload { msg: plaintext, aad: &epoch.to_le_bytes() })
        .expect("plaintext within the cipher's limit");
    [&nonce[..], &ct].concat()
}

pub fn unseal(key: &[u8; 32], epoch: u64, sealed: &[u8]) -> Result<Vec<u8>, DropError> {
    if sealed.len() < SEAL_OVERHEAD {
        return Err(DropError::Protocol("sealed result too short"));
    }
    ChaCha20Poly1305::new(key.into())
        .decrypt(Nonce::from_slice(&sealed[..12]), Payload { msg: &sealed[12..], aad: &epoch.to_le_bytes() })
        .map_err(|_| DropError::Protocol("sealed result failed authentication"))
}

/// What the owner of a result needs to fetch and read it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ticket {
    pub receipt: Receipt,
    pub key: [u8; 32],
}

impl Ticket {
    pub const BYTES: usize = Receipt::BYTES + 32;
    pub fn to_bytes(&self) -> Vec<u8> {
        [&self.receipt.to_bytes()[..], &self.key].concat()
    }
    pub fn from_bytes(b: &[u8]) -> Option<Ticket> {
        if b.len() != Self::BYTES {
            return None;
        }
        Some(Ticket { receipt: Receipt::from_bytes(&b[..Receipt::BYTES])?, key: b[Receipt::BYTES..].try_into().ok()? })
    }
}

/// Seal `result` under a fresh key and post it to both replicas.
pub fn submit(replicas: [SocketAddr; 2], result: &[u8]) -> Result<Ticket, DropError> {
    let epoch = epoch_meta(replicas[0])?.epoch;
    let key = os_random();
    let receipt = post_replicated(replicas, &seal(&key, epoch, result))?;
    Ok(Ticket { receipt, key })
}
