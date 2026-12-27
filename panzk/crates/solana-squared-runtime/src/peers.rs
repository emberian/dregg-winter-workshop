// SPDX-License-Identifier: AGPL-3.0-or-later
//! Peers that are no processes of one operator.
//!
//! The nodes of one operator know each other by a token, which is in the file of each. Who has a seat of the committee and is somebody else has none, and nobody gives it one: it signs each message with the
//! key of its seat, and the sequencer signs what it sends to such a member with the operator's key, as every member does with its own. A node takes a signed message for what it says when the key is one that the
//! state names ([`crate::seats::Sitting`]), and as that seat's alone.
//!
//! A signature is of one vault, sender, receiver, body and time, so nobody who sees a message can bring it to another node, and the node that had it takes it once ([`Heard`]). Whoever sends the same again
//! signs it again.
//!
//! What is asked for without a signature a node outside answers only where everybody may ask it ([`is_open`]): published batches, states and hand-overs, all of which the front shows to strangers as well.

use std::collections::{BTreeMap, BTreeSet};
use std::net::{IpAddr, SocketAddr};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use dsig_field::keccak::digest50_framed;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::operator::signed_by;
use reqwest::dns::{Addrs, Name, Resolve, Resolving};
use serde::Serialize;

use crate::config::decode_hex_exact;
use crate::wire::{PeerId, WireMsg};

pub const SCHEME: &str = "SolanaSquared-Peer ";
/// How far two clocks may be apart, in microseconds, as all times here.
pub(crate) const SKEW: u64 = 60_000_000;
/// The messages of one peer that a node remembers one by one.
const REMEMBERED: usize = 4_096;

/// The body of `POST /peer` as it is sent.
#[derive(Serialize)]
pub(crate) struct Out<'a> {
    pub from: PeerId,
    pub msg: &'a WireMsg,
}

fn message(vault: &[u8; 32], from: PeerId, to: PeerId, at: u64, body: &[u8; 32]) -> [u8; 50] {
    let name = |p: PeerId| format!("{p:?}");
    digest50_framed(b"solana-squared.peer/v2", &[vault, name(from).as_bytes(), name(to).as_bytes(), &at.to_le_bytes(), body])
}

pub(crate) fn now() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |d| d.as_micros() as u64)
}

/// The time to sign with: later than every one before it in this process, so what is sent twice is two messages.
fn stamp() -> u64 {
    static LAST: AtomicU64 = AtomicU64::new(0);
    let now = now();
    let last = LAST.try_update(Ordering::Relaxed, Ordering::Relaxed, |last| Some(now.max(last + 1))).expect("always some");
    now.max(last + 1)
}

/// The `Authorization` of `body`, which `from` sends to `to`.
pub fn sign(key: &SigningKey, vault: &[u8; 32], from: PeerId, to: PeerId, body: &[u8]) -> String {
    sign_at(key, vault, from, to, body, stamp())
}

fn sign_at(key: &SigningKey, vault: &[u8; 32], from: PeerId, to: PeerId, body: &[u8], at: u64) -> String {
    let body = blake3::hash(body);
    let sig = key.sign(&message(vault, from, to, at, body.as_bytes())).to_bytes();
    let (mut pk_hex, mut sig_hex) = ([0; 64], [0; 128]);
    hex::encode_to_slice(key.verifying_key().to_bytes(), &mut pk_hex).expect("32 bytes");
    hex::encode_to_slice(sig, &mut sig_hex).expect("64 bytes");
    format!("{SCHEME}{}:{at}:{}:{}", std::str::from_utf8(&pk_hex).unwrap(), body.to_hex(), std::str::from_utf8(&sig_hex).unwrap())
}

/// Who signed, and the digest that the body has to have.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Signed {
    pub from: PeerId,
    key: [u8; 32],
    at: u64,
    body: [u8; 32],
}

impl Signed {
    pub fn sent(&self, body: &[u8]) -> bool {
        *blake3::hash(body).as_bytes() == self.body
    }
}

/// Whose signature `authorization` is, of those in `known`: read before the body is. A key may have a seat now and another later, and the signature says which it speaks for.
pub fn signer(known: &[(PeerId, [u8; 32])], vault: &[u8; 32], me: PeerId, authorization: &str) -> Result<Signed, String> {
    signer_at(known, vault, me, authorization, now())
}

fn signer_at(known: &[(PeerId, [u8; 32])], vault: &[u8; 32], me: PeerId, authorization: &str, now: u64) -> Result<Signed, String> {
    authenticate(vault, me, authorization, now, |key| known.iter().filter(move |k| k.1 == key).map(|k| k.0))
}

/// All roles for each key in registration order. A seat handover replaces
/// committee roles only, even when a producer signs with the same key.
#[derive(Default)]
pub(crate) struct Directory(BTreeMap<[u8; 32], Vec<PeerId>>);

impl Directory {
    pub(crate) fn add(&mut self, peer: PeerId, key: [u8; 32]) {
        self.0.entry(key).or_default().push(peer);
    }

    pub(crate) fn committee(&mut self, members: impl Iterator<Item = (u32, [u8; 32])>) {
        self.0.retain(|_, peers| {
            peers.retain(|p| !matches!(p, PeerId::Committee(_)));
            !peers.is_empty()
        });
        for (i, key) in members {
            self.add(PeerId::Committee(i), key);
        }
    }

    pub(crate) fn signer(&self, vault: &[u8; 32], me: PeerId, authorization: &str) -> Result<Signed, String> {
        self.signer_at(vault, me, authorization, now())
    }

    fn signer_at(&self, vault: &[u8; 32], me: PeerId, authorization: &str, now: u64) -> Result<Signed, String> {
        authenticate(vault, me, authorization, now, |key| self.0.get(&key).into_iter().flatten().copied())
    }
}

fn authenticate<I: Iterator<Item = PeerId>>(vault: &[u8; 32], me: PeerId, authorization: &str, now: u64, peers: impl FnOnce([u8; 32]) -> I) -> Result<Signed, String> {
    let mut parts = authorization.strip_prefix(SCHEME).ok_or("a peer signs its messages")?.split(':');
    let (Some(key), Some(at), Some(body), Some(sig), None) = (parts.next(), parts.next(), parts.next(), parts.next(), parts.next())
        else { return Err("not a peer's signature".into()) };
    let (key, at) = (decode_hex_exact::<32>("the key", key)?, at.parse::<u64>().map_err(|_| "not a time")?);
    if now.abs_diff(at) > SKEW {
        return Err(format!("signed {} s away from this clock", now.abs_diff(at) / 1_000_000));
    }
    let (body, sig) = (decode_hex_exact("the body's digest", body)?, decode_hex_exact("the signature", sig)?);
    let mut of = peers(key).peekable();
    if of.peek().is_none() {
        return Err("no peer of this network has this key, in this epoch or the two that come".into());
    }
    of.find(|p| signed_by(&key, &message(vault, *p, me, at, &body), &sig)).map(|from| Signed { from, key, at, body }).ok_or_else(|| "not the key's signature of this message to this node".into())
}

/// The signed messages that a node has taken, so that it takes none twice.
///
/// Of each peer it remembers the last [`REMEMBERED`] by their times, and one time (`floor`) before which it takes nothing: whatever is forgotten, because it is old or because there are too many, is at or before it. So a
/// message that was taken is remembered or too early, whatever the clocks do and however many a peer sends, and a peer that signs many shuts out nobody's but its own.
///
/// It is not on the disk. A node that starts takes nothing that was signed before it did, by its clock. What a peer whose clock is ahead had sent just before that can be brought once more; what such a message makes a
/// member sign is in its log, which has it once.
#[derive(Debug)]
pub struct Heard {
    since: u64,
    /// By the key too: who has a seat next does not wait for the times of who had it.
    of: BTreeMap<(PeerId, [u8; 32]), Window>,
}

#[derive(Debug, Default)]
struct Window {
    floor: u64,
    seen: BTreeSet<(u64, [u8; 32])>,
}

impl Default for Heard {
    fn default() -> Self {
        Heard::since(now())
    }
}

impl Heard {
    fn since(since: u64) -> Self {
        Heard { since, of: BTreeMap::new() }
    }

    /// Take `s`, whose body has come and is the one that is signed. An error when it was taken before, or may have been.
    pub fn take(&mut self, s: &Signed) -> Result<(), &'static str> {
        self.take_at(s, now())
    }

    fn take_at(&mut self, s: &Signed, now: u64) -> Result<(), &'static str> {
        // What is older than this the clock refuses by itself.
        let old = now.saturating_sub(SKEW);
        let since = &mut self.since;
        self.of.retain(|_, w| {
            while let Some(first) = w.seen.first().filter(|m| m.0 < old) {
                w.floor = w.floor.max(first.0);
                w.seen.pop_first();
            }
            let stays = !w.seen.is_empty() || w.floor >= old;
            if !stays {
                *since = (*since).max(w.floor);
            }
            stays
        });
        if s.at <= *since {
            return Err("signed before this node began to listen: sign it again");
        }
        let w = self.of.entry((s.from, s.key)).or_default();
        if s.at <= w.floor {
            return Err("signed before others of this peer that are forgotten already: sign it again");
        }
        if !w.seen.insert((s.at, s.body)) {
            return Err("this message was taken already: sign it again to send it again");
        }
        if w.seen.len() > REMEMBERED
            && let Some(first) = w.seen.pop_first()
        {
            w.floor = first.0;
        }
        Ok(())
    }
}

/// What a node outside answers to anybody, signed or not: all of it is public.
pub fn is_open(m: &WireMsg) -> bool {
    matches!(m, WireMsg::SampleDa { .. } | WireMsg::FetchWhole { .. } | WireMsg::FetchStatePart { .. } | WireMsg::FetchHandoffs { .. })
}

/// Send one message to `url` from outside every node, and wait until it is taken.
pub fn post(url: &str, key: &SigningKey, vault: &[u8; 32], from: PeerId, to: PeerId, msg: &WireMsg) -> Result<(), String> {
    let body = serde_json::to_vec(&Out { from, msg }).map_err(|e| e.to_string())?;
    let sent = ureq::post(url).timeout(Duration::from_secs(30)).set("Content-Type", "application/json").set("Authorization", &sign(key, vault, from, to, &body)).send_bytes(&body);
    match sent {
        Ok(_) => Ok(()),
        Err(ureq::Error::Status(s, r)) => Err(format!("{s}: {}", r.into_string().unwrap_or_default())),
        Err(e) => Err(e.to_string()),
    }
}

/// Whether somebody on the open network can be at `ip`: it is not this machine's, its own network's, or a carrier's.
fn is_public(ip: IpAddr) -> bool {
    match ip {
        IpAddr::V4(a) => {
            let [x, y, ..] = a.octets();
            !(a.is_loopback() || a.is_private() || a.is_link_local() || a.is_broadcast() || a.is_multicast() || x == 0 || (x, y & 0xC0) == (100, 64))
        }
        // The v4 address in a mapped, a compatible or a translated one is where it leads.
        IpAddr::V6(a) => match a.segments() {
            [0, 0, 0, 0, 0, 0 | 0xFFFF, ..] | [0x64, 0xFF9B, ..] | [0x2002, ..] => false,
            [first, ..] => !(first & 0xFE00 == 0xFC00 || first & 0xFFC0 == 0xFE80 || a.is_multicast()),
        },
    }
}

/// Whether a node of a network whose Solana is not on this machine may be sent to `url`, an address that somebody else named: not to what only this machine or its own network has. The host is read as the HTTP
/// client reads it, for which `127.1` and `0x7f000001` are addresses too. Where a name leads is seen when it is looked up ([`client`]).
pub fn is_outside(url: &str) -> bool {
    let Ok(url) = reqwest::Url::parse(url) else { return false };
    let Some(host) = url.host_str() else { return false };
    if let Ok(ip) = host.trim_matches(['[', ']']).parse::<IpAddr>() {
        return is_public(ip);
    }
    let host = host.trim_end_matches('.');
    host.contains('.') && ![".localhost", ".local", ".internal"].iter().any(|end| host.ends_with(end))
}

/// Finds only addresses outside.
struct Outside;

impl Resolve for Outside {
    fn resolve(&self, name: Name) -> Resolving {
        Box::pin(async move {
            let all: Vec<SocketAddr> = tokio::net::lookup_host((name.as_str(), 0)).await?.filter(|a| is_public(a.ip())).collect();
            if all.is_empty() {
                return Err(format!("{} is nowhere outside", name.as_str()).into());
            }
            Ok(Box::new(all.into_iter()) as Addrs)
        })
    }
}

/// The client by which a node goes to addresses that others named. It goes to no name that leads into its own network, and nowhere that an answer sends it on to.
pub fn client(connect: Duration, answer: Duration) -> Result<reqwest::Client, String> {
    let c = reqwest::Client::builder().connect_timeout(connect).timeout(answer).redirect(reqwest::redirect::Policy::none()).no_proxy().dns_resolver(Arc::new(Outside));
    c.build().map_err(|e| format!("the HTTP client: {e}"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_message_is_its_seats_to_one_node() {
        let (key, vault, now) = (SigningKey::from_bytes(&[7; 32]), [3; 32], 1_000_000_000);
        let me = key.verifying_key().to_bytes();
        // It has seat 2 now and seat 1 in an epoch that comes.
        let known = [(PeerId::Sequencer, [9; 32]), (PeerId::Committee(2), me), (PeerId::Committee(1), me)];
        for i in [1, 2] {
            let a = sign_at(&key, &vault, PeerId::Committee(i), PeerId::Sequencer, b"vote", now);
            let s = signer_at(&known, &vault, PeerId::Sequencer, &a, now + SKEW).unwrap();
            assert!(s.from == PeerId::Committee(i) && s.sent(b"vote") && !s.sent(b"other"));
            let no = |k: &[(PeerId, [u8; 32])], v, to, now| signer_at(k, v, to, &a, now).unwrap_err();
            assert!(no(&known, &vault, PeerId::LightClient(0), now).contains("to this node"));
            assert!(no(&known, &[4; 32], PeerId::Sequencer, now).contains("signature"));
            assert!(no(&known, &vault, PeerId::Sequencer, now + SKEW + 1).contains("clock"));
            assert!(no(&known[..1], &vault, PeerId::Sequencer, now).contains("no peer"));
        }
        // Another's seat, or the sequencer's word, it cannot speak for.
        for from in [PeerId::Committee(0), PeerId::Sequencer] {
            let a = sign_at(&key, &vault, from, PeerId::Sequencer, b"vote", now);
            assert!(signer_at(&known, &vault, PeerId::Sequencer, &a, now).is_err());
        }
    }

    #[test]
    fn indexed_signers_keep_roles_and_authorization_bytes_across_handover() {
        let (key, vault, at) = (SigningKey::from_bytes(&[8; 32]), [5; 32], 77);
        let pk = key.verifying_key().to_bytes();
        let mut directory = Directory::default();
        directory.add(PeerId::Producer(0), pk);
        let me = PeerId::Sequencer;
        for roles in [vec![(2, pk), (3, pk), (4, [6; 32])], vec![(2, [6; 32])], vec![]] {
            directory.committee(roles.iter().copied());
            let known: Vec<_> = std::iter::once((PeerId::Producer(0), pk)).chain(roles.into_iter().map(|(i, k)| (PeerId::Committee(i), k))).collect();
            for from in [PeerId::Producer(0), PeerId::Committee(2), PeerId::Committee(3)] {
                let a = sign_at(&key, &vault, from, me, b"vote", at);
                let hash = blake3::hash(b"vote");
                let sig = key.sign(&message(&vault, from, me, at, hash.as_bytes()));
                assert_eq!(a, format!("{SCHEME}{}:{at}:{}:{}", hex::encode(pk), hash.to_hex(), hex::encode(sig.to_bytes())));
                assert_eq!(directory.signer_at(&vault, me, &a, at), signer_at(&known, &vault, me, &a, at));
                assert!(directory.signer_at(&vault, me, &(a + ":"), at).is_err());
            }
        }
    }

    #[test]
    fn a_message_is_taken_once() {
        const S: u64 = 1_000_000;
        let (key, start) = ([1; 32], 1_000 * S);
        let of = |from, key, at, body| Signed { from, key, at, body: [body; 32] };
        let (a, b) = (PeerId::Committee(0), PeerId::Committee(1));
        let mut h = Heard::since(start);
        let m = of(a, key, start + 5, 1);
        h.take_at(&m, start + 5).unwrap();
        // For as long as its signature is good, and when the clock is put back.
        for now in [start + 5, start + 30 * S, start + 5 + SKEW, start, start + 5 + 3 * SKEW, start + 5] {
            assert!(h.take_at(&m, now).is_err(), "{now}");
        }
        assert!(h.of.is_empty(), "nothing is remembered of who has been silent");
        let mut h = Heard::since(start);
        h.take_at(&m, start + 5).unwrap();
        // Another body, time, seat or key is another message, also when it comes later than one that was signed after it.
        for other in [of(a, key, start + 5, 2), of(a, key, start + 9, 1), of(a, key, start + 7, 1), of(b, key, start + 5, 1), of(a, [2; 32], start + 5, 1)] {
            h.take_at(&other, start + 9).unwrap();
            assert!(h.take_at(&other, start + 9).is_err());
        }
        // Signed before the node was there: it does not know whether the life before took it.
        assert!(h.take_at(&of(a, key, start, 3), start + 9).is_err());
    }

    /// A peer that signs without end has no more of a node's memory than any other, brings none of its messages twice, and takes nobody else's place.
    #[test]
    fn a_flood_shuts_out_its_sender_alone() {
        let start = 1_000_000_000;
        let of = |from, at| Signed { from, key: [1; 32], at, body: [7; 32] };
        let (loud, quiet) = (PeerId::Committee(0), PeerId::Committee(1));
        let mut h = Heard::since(start);
        h.take_at(&of(quiet, start + 1), start).unwrap();
        let most = 3 * REMEMBERED as u64;
        // The later half comes first.
        for i in (most / 2..most).chain(0..most / 2) {
            let taken = h.take_at(&of(loud, start + 1 + i), start).is_ok();
            assert!(taken || i < most / 2);
            assert!(h.of[&(loud, [1; 32])].seen.len() <= REMEMBERED);
        }
        for i in 0..most {
            assert!(h.take_at(&of(loud, start + 1 + i), start).is_err(), "{i}");
        }
        h.take_at(&of(loud, start + 1 + most), start).unwrap();
        assert!(h.take_at(&of(quiet, start + 1), start).is_err());
        h.take_at(&of(quiet, start + 2), start).unwrap();
    }

    #[test]
    fn what_is_sent_twice_is_signed_twice() {
        let (key, vault) = (SigningKey::from_bytes(&[7; 32]), [3; 32]);
        let known = [(PeerId::Committee(2), key.verifying_key().to_bytes())];
        let mut h = Heard::since(now() - 1);
        for _ in 0..100 {
            let a = sign(&key, &vault, PeerId::Committee(2), PeerId::Sequencer, b"the same");
            let s = signer(&known, &vault, PeerId::Sequencer, &a).unwrap();
            h.take(&s).unwrap();
            assert!(h.take(&s).is_err());
        }
    }

    #[test]
    fn nobody_sends_a_node_into_its_own_network() {
        for u in ["https://a.example", "http://203.0.113.4:18910", "https://[2001:db8::1]:443/x"] {
            assert!(is_outside(u), "{u}");
        }
        for u in ["http://127.0.0.1:18901", "http://localhost:1", "http://10.0.0.2", "http://192.168.1.4:80/x", "http://169.254.169.254", "http://[::1]:3", "http://[fd00::1]", "http://[::ffff:127.0.0.1]", "http://db", "http://a.local",
            "http://127.1", "http://0x7f.0.0.1", "http://2130706433", "http://0177.0.0.1", "http://localhost.", "http://a.local.", "http://a.example@127.0.0.1", "http://0.0.0.1", "http://100.64.0.1", "http://[::127.0.0.1]",
            "http://[64:ff9b::7f00:1]", "http://[2002:7f00:1::]", "http://", "a.example"] {
            assert!(!is_outside(u), "{u}");
        }
    }
    /// A name may lead anywhere, and whoever is there may send on to anywhere.
    #[tokio::test]
    async fn no_name_and_no_answer_leads_a_node_into_its_own_network() {
        use tokio::io::{AsyncReadExt as _, AsyncWriteExt as _};
        let l = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let port = l.local_addr().unwrap().port();
        let came = tokio::spawn(async move {
            let mut n = 0;
            while let Ok(Ok((mut s, _))) = tokio::time::timeout(Duration::from_secs(2), l.accept()).await {
                n += 1;
                let _ = s.read(&mut [0; 1024]).await;
                let to = format!("HTTP/1.1 307 Temporary Redirect\r\nLocation: http://127.0.0.1:{port}/on\r\nContent-Length: 0\r\nConnection: close\r\n\r\n");
                let _ = s.write_all(to.as_bytes()).await;
            }
            n
        });
        let c = client(Duration::from_secs(1), Duration::from_secs(1)).unwrap();
        assert!(c.post(format!("http://localhost:{port}/peer")).send().await.is_err());
        // An address is judged before anybody goes there. This one stands for a node outside that answers with another.
        assert_eq!(c.post(format!("http://127.0.0.1:{port}/peer")).send().await.unwrap().status(), 307);
        assert_eq!(came.await.unwrap(), 1);
    }
}
