// SPDX-License-Identifier: AGPL-3.0-or-later
//! Peers that are no processes of one operator.
//!
//! The nodes of one operator know each other by a token, which is in the file of each. Who has a seat of the committee and is somebody else has none, and nobody gives it one: it signs each message with the
//! key of its seat, and the sequencer signs what it sends to such a member with the operator's key, as every member does with its own. A node takes a signed message for what it says when the key is one that the
//! state names ([`crate::seats::Sitting`]), and as that seat's alone.
//!
//! A signature is of one vault, sender, receiver, body and time, so nobody who sees a message can bring it to another node.
//!
//! What is asked for without a signature a node outside answers only where everybody may ask it ([`is_open`]): published batches, states and hand-overs, all of which the front shows to strangers as well.

use std::time::{Duration, SystemTime, UNIX_EPOCH};

use dsig_field::keccak::digest50_framed;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::operator::signed_by;
use serde::Serialize;

use crate::config::decode_hex_exact;
use crate::wire::{PeerId, WireMsg};

pub const SCHEME: &str = "SolanaSquared-Peer ";
/// How far two clocks may be apart.
const SKEW_MS: u64 = 60_000;

/// The body of `POST /peer` as it is sent.
#[derive(Serialize)]
pub(crate) struct Out<'a> {
    pub from: PeerId,
    pub msg: &'a WireMsg,
}

fn message(vault: &[u8; 32], from: PeerId, to: PeerId, at: u64, body: &[u8; 32]) -> [u8; 50] {
    let name = |p: PeerId| format!("{p:?}");
    digest50_framed(b"solana-squared.peer/v1", &[vault, name(from).as_bytes(), name(to).as_bytes(), &at.to_le_bytes(), body])
}

fn now_ms() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |d| d.as_millis() as u64)
}

/// The `Authorization` of `body`, which `from` sends to `to`.
pub fn sign(key: &SigningKey, vault: &[u8; 32], from: PeerId, to: PeerId, body: &[u8]) -> String {
    sign_at(key, vault, from, to, body, now_ms())
}

fn sign_at(key: &SigningKey, vault: &[u8; 32], from: PeerId, to: PeerId, body: &[u8], at: u64) -> String {
    let body = blake3::hash(body);
    let sig = key.sign(&message(vault, from, to, at, body.as_bytes())).to_bytes();
    format!("{SCHEME}{}:{at}:{}:{}", hex::encode(key.verifying_key().to_bytes()), body.to_hex(), hex::encode(sig))
}

/// Who signed, and the digest that the body has to have.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Signed {
    pub from: PeerId,
    body: [u8; 32],
}

impl Signed {
    pub fn sent(&self, body: &[u8]) -> bool {
        *blake3::hash(body).as_bytes() == self.body
    }
}

/// Whose signature `authorization` is, of those in `known`: read before the body is. A key may have a seat now and another later, and the signature says which it speaks for.
pub fn signer(known: &[(PeerId, [u8; 32])], vault: &[u8; 32], me: PeerId, authorization: &str) -> Result<Signed, String> {
    signer_at(known, vault, me, authorization, now_ms())
}

fn signer_at(known: &[(PeerId, [u8; 32])], vault: &[u8; 32], me: PeerId, authorization: &str, now: u64) -> Result<Signed, String> {
    let parts: Vec<&str> = authorization.strip_prefix(SCHEME).ok_or("a peer signs its messages")?.split(':').collect();
    let [key, at, body, sig] = parts[..] else { return Err("not a peer's signature".into()) };
    let (key, at) = (decode_hex_exact::<32>("the key", key)?, at.parse::<u64>().map_err(|_| "not a time")?);
    if now.abs_diff(at) > SKEW_MS {
        return Err(format!("signed {} s away from this clock", now.abs_diff(at) / 1_000));
    }
    let (body, sig) = (decode_hex_exact("the body's digest", body)?, decode_hex_exact("the signature", sig)?);
    let mut of = known.iter().filter(|k| k.1 == key).peekable();
    if of.peek().is_none() {
        return Err("no peer of this network has this key, in this epoch or the two that come".into());
    }
    of.find(|k| signed_by(&key, &message(vault, k.0, me, at, &body), &sig)).map(|k| Signed { from: k.0, body }).ok_or_else(|| "not the key's signature of this message to this node".into())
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

/// Whether a node of a network whose Solana is not on this machine may be sent to `url`, an address that somebody else named: not to what only this machine or its own network has.
pub fn is_outside(url: &str) -> bool {
    let host = url.split_once("://").map_or(url, |u| u.1).split('/').next().unwrap_or_default();
    let host = host.strip_prefix('[').and_then(|h| h.split_once(']')).map_or_else(|| host.split(':').next().unwrap_or_default(), |h| h.0);
    match host.parse::<std::net::IpAddr>() {
        Ok(std::net::IpAddr::V4(a)) => !(a.is_loopback() || a.is_private() || a.is_link_local() || a.is_unspecified()),
        Ok(std::net::IpAddr::V6(a)) => !(a.is_loopback() || a.is_unspecified() || a.segments()[0] & 0xFE00 == 0xFC00 || a.segments()[0] & 0xFFC0 == 0xFE80 || a.to_ipv4_mapped().is_some()),
        Err(_) => host.contains('.') && !host.ends_with(".localhost") && !host.ends_with(".local") && !host.ends_with(".internal"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_message_is_its_seats_to_one_node() {
        let (key, vault, now) = (SigningKey::from_bytes(&[7; 32]), [3; 32], 1_000_000);
        let me = key.verifying_key().to_bytes();
        // It has seat 2 now and seat 1 in an epoch that comes.
        let known = [(PeerId::Sequencer, [9; 32]), (PeerId::Committee(2), me), (PeerId::Committee(1), me)];
        for i in [1, 2] {
            let a = sign_at(&key, &vault, PeerId::Committee(i), PeerId::Sequencer, b"vote", now);
            let s = signer_at(&known, &vault, PeerId::Sequencer, &a, now + SKEW_MS).unwrap();
            assert!(s.from == PeerId::Committee(i) && s.sent(b"vote") && !s.sent(b"other"));
            let no = |k: &[(PeerId, [u8; 32])], v, to, now| signer_at(k, v, to, &a, now).unwrap_err();
            assert!(no(&known, &vault, PeerId::LightClient(0), now).contains("to this node"));
            assert!(no(&known, &[4; 32], PeerId::Sequencer, now).contains("signature"));
            assert!(no(&known, &vault, PeerId::Sequencer, now + SKEW_MS + 1).contains("clock"));
            assert!(no(&known[..1], &vault, PeerId::Sequencer, now).contains("no peer"));
        }
        // Another's seat, or the sequencer's word, it cannot speak for.
        for from in [PeerId::Committee(0), PeerId::Sequencer] {
            let a = sign_at(&key, &vault, from, PeerId::Sequencer, b"vote", now);
            assert!(signer_at(&known, &vault, PeerId::Sequencer, &a, now).is_err());
        }
    }

    #[test]
    fn nobody_sends_a_node_into_its_own_network() {
        for u in ["https://a.example", "http://203.0.113.4:18910", "https://[2001:db8::1]:443/x"] {
            assert!(is_outside(u), "{u}");
        }
        for u in ["http://127.0.0.1:18901", "http://localhost:1", "http://10.0.0.2", "http://192.168.1.4:80/x", "http://169.254.169.254", "http://[::1]:3", "http://[fd00::1]", "http://[::ffff:127.0.0.1]", "http://db", "http://a.local"] {
            assert!(!is_outside(u), "{u}");
        }
    }
}
