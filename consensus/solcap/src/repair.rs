//! Fetching a block's data shreds from mainnet validators with the repair protocol.
//!
//! The wire format follows Agave's `core/src/repair/serve_repair.rs` (master at 51f3a357,
//! December 2026): a request is the wincode (bincode-compatible) encoding of
//! `RepairProtocol`, a `u32` variant index followed by the fields. The signed variants carry a
//! `RepairRequestHeader { signature, sender, recipient, timestamp_ms, nonce }`; the signature
//! covers the whole encoding except its own 64 bytes. A server answers only senders that have
//! answered its ping: the first request from an unknown `(sender, address)` pair draws a
//! `RepairResponse::Ping { from, token, signature }`, which is answered with
//! `RepairProtocol::Pong { from, sha256("SOLANA_PING_PONG" ‖ token), signature }`, after which
//! the request is sent again. A served shred arrives as its payload followed by the request's
//! nonce (`u32`, little endian).
//!
//! Nothing here needs stake or a gossip presence: the sender is a fresh key made per run.

use ed25519_dalek::{Signer, SigningKey, Verifier, VerifyingKey};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashMap};
use std::io::Read;
use std::net::{SocketAddr, UdpSocket};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use crate::shred::Shred;

const PONG: u32 = 7;
const WINDOW_INDEX: u32 = 8;
const HIGHEST_WINDOW_INDEX: u32 = 9;
/// `RepairResponse::Ping` with a 32-byte token: variant, from, token, signature.
const PING_BYTES: usize = 4 + 32 + 32 + 64;

#[derive(Clone, Debug)]
pub struct Peer {
    pub id: [u8; 32],
    pub addr: SocketAddr,
}

pub struct Client {
    sock: UdpSocket,
    key: SigningKey,
    next_nonce: u32,
    /// Peers whose ping we answered, so a dropped request can be sent again at once.
    ponged: HashMap<SocketAddr, Instant>,
    pub stats: Stats,
}

#[derive(Default, Debug)]
pub struct Stats {
    pub requests: usize,
    pub pings: usize,
    pub shreds: usize,
    pub other: usize,
}

fn now_ms() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_millis() as u64).unwrap_or(0)
}

fn fresh_key() -> Result<SigningKey, String> {
    let mut seed = [0u8; 32];
    std::fs::File::open("/dev/urandom")
        .and_then(|mut f| f.read_exact(&mut seed))
        .map_err(|e| format!("reading /dev/urandom: {e}"))?;
    Ok(SigningKey::from_bytes(&seed))
}

impl Client {
    pub fn new() -> Result<Client, String> {
        let sock = UdpSocket::bind("0.0.0.0:0").map_err(|e| format!("binding a UDP socket: {e}"))?;
        sock.set_read_timeout(Some(Duration::from_millis(50))).map_err(|e| e.to_string())?;
        Ok(Client { sock, key: fresh_key()?, next_nonce: 1, ponged: HashMap::new(), stats: Stats::default() })
    }

    pub fn identity(&self) -> [u8; 32] {
        self.key.verifying_key().to_bytes()
    }

    /// The signed encoding of a `WindowIndex` or `HighestWindowIndex` request.
    fn encode(&mut self, variant: u32, peer: &Peer, slot: u64, index: u64) -> (Vec<u8>, u32) {
        let nonce = self.next_nonce;
        self.next_nonce = self.next_nonce.wrapping_add(1);
        let mut b = Vec::with_capacity(160);
        b.extend_from_slice(&variant.to_le_bytes());
        b.extend_from_slice(&[0u8; 64]);
        b.extend_from_slice(&self.identity());
        b.extend_from_slice(&peer.id);
        b.extend_from_slice(&now_ms().to_le_bytes());
        b.extend_from_slice(&nonce.to_le_bytes());
        b.extend_from_slice(&slot.to_le_bytes());
        b.extend_from_slice(&index.to_le_bytes());
        let signable = [&b[..4], &b[68..]].concat();
        let sig = self.key.sign(&signable).to_bytes();
        b[4..68].copy_from_slice(&sig);
        (b, nonce)
    }

    pub fn request(&mut self, highest: bool, peer: &Peer, slot: u64, index: u64) -> u32 {
        let variant = if highest { HIGHEST_WINDOW_INDEX } else { WINDOW_INDEX };
        let (bytes, nonce) = self.encode(variant, peer, slot, index);
        self.stats.requests += 1;
        let _ = self.sock.send_to(&bytes, peer.addr);
        nonce
    }

    /// Answer a ping if `packet` is one whose signature verifies. Returns whether it was a ping.
    fn answer_ping(&mut self, packet: &[u8], from: SocketAddr) -> bool {
        if packet.len() != PING_BYTES || packet[..4] != [0, 0, 0, 0] {
            return false;
        }
        let who: [u8; 32] = packet[4..36].try_into().unwrap();
        let token = &packet[36..68];
        let sig = ed25519_dalek::Signature::from_bytes(packet[68..132].try_into().unwrap());
        let Ok(vk) = VerifyingKey::from_bytes(&who) else { return true };
        if vk.verify(token, &sig).is_err() {
            return true;
        }
        let hash: [u8; 32] = Sha256::new().chain_update(b"SOLANA_PING_PONG").chain_update(token).finalize().into();
        let mut pong = Vec::with_capacity(132);
        pong.extend_from_slice(&PONG.to_le_bytes());
        pong.extend_from_slice(&self.identity());
        pong.extend_from_slice(&hash);
        pong.extend_from_slice(&self.key.sign(&hash).to_bytes());
        let _ = self.sock.send_to(&pong, from);
        self.ponged.insert(from, Instant::now());
        self.stats.pings += 1;
        true
    }

    /// Receive for `wait`, answering pings. Returns the shreds with their nonces and senders,
    /// and the addresses that pinged us (their pending requests were dropped).
    pub fn receive(&mut self, wait: Duration) -> (Vec<(Vec<u8>, u32, SocketAddr)>, Vec<SocketAddr>) {
        let end = Instant::now() + wait;
        let mut buf = [0u8; 2048];
        let mut out = Vec::new();
        let mut pinged = Vec::new();
        while Instant::now() < end {
            match self.sock.recv_from(&mut buf) {
                Ok((n, from)) => {
                    let p = &buf[..n];
                    if self.answer_ping(p, from) {
                        pinged.push(from);
                    } else if n > 4 + 88 {
                        let nonce = u32::from_le_bytes(p[n - 4..].try_into().unwrap());
                        out.push((p[..n - 4].to_vec(), nonce, from));
                        self.stats.shreds += 1;
                    } else {
                        self.stats.other += 1;
                    }
                }
                Err(_) => continue,
            }
        }
        (out, pinged)
    }
}

/// The data shreds of one slot, by index.
#[derive(Default)]
pub struct SlotShreds {
    pub slot: u64,
    pub data: BTreeMap<u32, Shred>,
    pub last: Option<u32>,
    /// Peers that served at least one shred of the slot.
    pub servers: Vec<SocketAddr>,
}

impl SlotShreds {
    pub fn missing(&self) -> Vec<u32> {
        let top = match self.last {
            Some(l) => l,
            None => self.data.keys().next_back().copied().unwrap_or(0),
        };
        (0..=top).filter(|i| !self.data.contains_key(i)).collect()
    }

    pub fn complete(&self) -> bool {
        self.last.is_some() && self.missing().is_empty()
    }

    fn take(&mut self, payload: Vec<u8>, from: SocketAddr) {
        let Ok(s) = Shred::parse(payload) else { return };
        if s.slot != self.slot || !s.is_data() {
            return;
        }
        if s.last_in_slot() {
            self.last = Some(s.index);
        }
        if !self.servers.contains(&from) {
            self.servers.push(from);
        }
        self.data.entry(s.index).or_insert(s);
    }
}

/// Fetch every data shred of `slot`. Asks `HighestWindowIndex` of many peers to find the last
/// index and which peers hold the slot, then `WindowIndex` for each missing index, spread over
/// the peers that answered, for at most `rounds` rounds.
pub fn fetch_slot(client: &mut Client, peers: &[Peer], slot: u64, rounds: usize, log: &mut dyn FnMut(String)) -> SlotShreds {
    let mut got = SlotShreds { slot, ..Default::default() };
    let by_addr: HashMap<SocketAddr, &Peer> = peers.iter().map(|p| (p.addr, p)).collect();
    // Probe: every peer twice, the second time after its ping has been answered.
    for pass in 0..2 {
        for p in peers {
            client.request(true, p, slot, 0);
        }
        let (shreds, pinged) = client.receive(Duration::from_millis(1500));
        for (payload, _, from) in shreds {
            got.take(payload, from);
        }
        log(format!(
            "probe {pass}: {} peers pinged, {} served, last index {:?}, {} data shreds",
            pinged.len(),
            got.servers.len(),
            got.last,
            got.data.len()
        ));
    }
    let mut round = 0;
    while !got.complete() && round < rounds && !got.servers.is_empty() {
        round += 1;
        let missing = got.missing();
        let servers = got.servers.clone();
        if got.last.is_none() {
            for a in &servers {
                if let Some(p) = by_addr.get(a) {
                    client.request(true, p, slot, 0);
                }
            }
        }
        for (k, i) in missing.iter().enumerate() {
            // Each missing index from two different servers, to ride over loss.
            for j in 0..2 {
                let a = servers[(k + j + round) % servers.len()];
                if let Some(p) = by_addr.get(&a) {
                    client.request(false, p, slot, *i as u64);
                }
            }
            if k % 64 == 63 {
                std::thread::sleep(Duration::from_millis(5));
            }
        }
        let (shreds, _) = client.receive(Duration::from_millis(1200));
        for (payload, _, from) in shreds {
            got.take(payload, from);
        }
        log(format!(
            "round {round}: asked {} indices, have {} data shreds, last {:?}, {} still missing",
            missing.len(),
            got.data.len(),
            got.last,
            got.missing().len()
        ));
    }
    got
}
