// SPDX-License-Identifier: AGPL-3.0-or-later
//! Seats of the committee that change hands (Lean `PanZk.Zkvm.CommitteeSeats`).
//!
//! A seat goes to whom its holder names, and nobody else is asked. The new holder makes a key on its own machine and signs that it takes a seat of this vault, reached at its address ([`Offer`]). The
//! holder signs that the seat is that one's from an epoch on ([`Gift`]), and a batch brings that into the state ([`crate::book::Seats`]): two epochs ahead, so that the roster of the epoch that comes is known when
//! this one begins, and members register their keys under it.
//!
//! Who has a seat and is none of the operator's own processes runs its node [outside](crate::config::RoleConfig::outside): it has the network's public manifest and its own key, and no token
//! ([`crate::peers`]). It leaves by giving the seat away, or back.

use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use clap::Subcommand;
use dsig_field::keccak::digest50_framed;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::operator::signed_by;
use serde_json::{Value, json};

use crate::config::{NetworkManifest, RoleConfig, RoleKind, load_ed25519_signing_key, write_secret_0600};
use crate::wire::{BinReader, BinWriter, PeerId, WireMsg};

/// The longest address of a node.
pub const MOST_ENDPOINT: usize = 200;

/// Who has a seat.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Holder {
    pub key: [u8; 32],
    /// Where its node takes messages: `<endpoint>/peer`. Empty for those of the manifest, whose addresses are the operator's business.
    pub endpoint: String,
}

/// Whether nodes can be told to reach somebody at `u`. Every node judges a state by this, so it asks nothing of the machine that it runs on.
pub fn is_endpoint(u: &str) -> bool {
    let rest = u.strip_prefix("https://").or_else(|| u.strip_prefix("http://"));
    u.len() <= MOST_ENDPOINT && !u.ends_with('/') && rest.is_some_and(|r| !r.is_empty() && !r.starts_with('/')) && u.bytes().all(|c| c.is_ascii_graphic() && !matches!(c, b'?' | b'#' | b'@' | b'\\' | b'"'))
}

/// A key's word that it takes a seat of the vault, whichever is given to it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Offer {
    pub to: Holder,
    pub signature: [u8; 64],
}

impl Offer {
    fn message(vault: &[u8; 32], to: &Holder) -> [u8; 50] {
        digest50_framed(b"solana-squared.seat-taken/v1", &[vault, &to.key, to.endpoint.as_bytes()])
    }

    pub fn sign(key: &SigningKey, vault: &[u8; 32], endpoint: &str) -> Result<Self, String> {
        if !is_endpoint(endpoint) {
            return Err(format!("{endpoint:?}: the address of a node is http(s)://<host>[:<port>][/<path>], of {MOST_ENDPOINT} letters at most and without a slash at its end"));
        }
        let to = Holder { key: key.verifying_key().to_bytes(), endpoint: endpoint.into() };
        let signature = key.sign(&Self::message(vault, &to)).to_bytes();
        Ok(Offer { to, signature })
    }

    pub fn holds(&self, vault: &[u8; 32]) -> bool {
        is_endpoint(&self.to.endpoint) && signed_by(&self.to.key, &Self::message(vault, &self.to), &self.signature)
    }

    fn write(&self, w: &mut BinWriter) {
        w.fixed(&self.to.key);
        w.bytes(self.to.endpoint.as_bytes());
        w.fixed(&self.signature);
    }

    fn read(r: &mut BinReader<'_>) -> Option<Self> {
        let key = r.fixed()?;
        let endpoint = String::from_utf8(r.vec(MOST_ENDPOINT)?).ok()?;
        Some(Offer { to: Holder { key, endpoint }, signature: r.fixed()? })
    }

    /// As people hand it on: one word.
    pub fn to_text(&self) -> String {
        let mut w = BinWriter::new();
        self.write(&mut w);
        bs58::encode(w.finish()).into_string()
    }

    pub fn from_text(s: &str) -> Option<Self> {
        let b = bs58::decode(s.trim()).into_vec().ok()?;
        let mut r = BinReader::new(&b);
        Self::read(&mut r).filter(|_| r.is_empty())
    }
}

/// "From the epoch `term` on the seat `member` is this one's."
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Gift {
    pub term: u64,
    pub member: u32,
    pub offer: Offer,
    pub signature: [u8; 64],
}

impl Gift {
    fn message(vault: &[u8; 32], term: u64, member: u32, to: &Holder) -> [u8; 50] {
        digest50_framed(b"solana-squared.seat-given/v1", &[vault, &term.to_le_bytes(), &member.to_le_bytes(), &to.key, to.endpoint.as_bytes()])
    }

    pub fn sign(key: &SigningKey, vault: &[u8; 32], term: u64, member: u32, offer: Offer) -> Self {
        let signature = key.sign(&Self::message(vault, term, member, &offer.to)).to_bytes();
        Gift { term, member, offer, signature }
    }

    /// Whether `holder` gave it, and who it names took it.
    pub fn is_of(&self, vault: &[u8; 32], holder: &[u8; 32]) -> bool {
        self.offer.holds(vault) && signed_by(holder, &Self::message(vault, self.term, self.member, &self.offer.to), &self.signature)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = BinWriter::new();
        w.u64(self.term);
        w.u32(self.member);
        self.offer.write(&mut w);
        w.fixed(&self.signature);
        w.finish()
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = BinReader::new(b);
        let g = Gift { term: r.u64()?, member: r.u32()?, offer: Offer::read(&mut r)?, signature: r.fixed()? };
        r.is_empty().then_some(g)
    }
}

/// Who the members' nodes are, as far as that is not the manifest's: what a node sends by, and whose signature it takes.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Sitting {
    /// Seats of this epoch that went to somebody with an address of its own.
    pub at: Vec<(u32, Holder)>,
    /// The keys that speak for a seat, in this epoch or one of the two that come: who is to have a seat follows the ledger before.
    pub keys: Vec<(u32, [u8; 32])>,
}

// --- The commands ---

#[derive(Clone, Debug, Subcommand)]
pub enum SeatCmd {
    /// Make the key of a seat on this machine, if there is none in `--dir`, and print what its next holder hands to the present one: one word, and nothing secret in it.
    Key {
        /// The network: its public address (`https://<host>/node`), or its manifest's file.
        #[arg(long)]
        manifest: PathBuf,
        #[arg(long)]
        dir: PathBuf,
        /// Where the other nodes reach this one: `https://<host>` of a proxy that ends TLS, or `http://<address>:<port>`.
        #[arg(long)]
        endpoint: String,
    },
    /// Give a seat to whom made the word `--to`: from the epoch after next on. The holder signs, and nobody else is asked.
    Give {
        #[arg(long)]
        manifest: PathBuf,
        /// The holder's key: `keys/committee-<i>.ed25519.key` of the operator's, or `member.key` in the directory of `seat key`.
        #[arg(long)]
        key_file: PathBuf,
        /// What `seat key` printed.
        #[arg(long)]
        to: String,
    },
    /// Write the configuration of the node of the seat that was given to the key in `--dir`. Then `solana-squared node --config <dir>/member.toml` runs it.
    Take {
        #[arg(long)]
        manifest: PathBuf,
        #[arg(long)]
        dir: PathBuf,
        /// Where this node listens, on this machine.
        #[arg(long, default_value = "127.0.0.1:18910")]
        bind_addr: String,
    },
    /// Who has the seats, in this epoch and in the two that come.
    Show {
        #[arg(long)]
        manifest: PathBuf,
    },
}

const KEY: &str = "member.key";

/// Who has the seats, as a node says: the epoch of the next batch first, and the two after it.
fn shown(m: &NetworkManifest) -> Result<Vec<(u64, Vec<(String, String)>)>, String> {
    let url = m.light_client_url.trim_end_matches('/');
    let v: Value = ureq::get(&format!("{url}/status")).timeout(Duration::from_secs(20)).call().map_err(|e| format!("{url}: {e}"))?.into_json().map_err(|e| e.to_string())?;
    let v = v.get("ok").unwrap_or(&v);
    let holder = |h: &Value| Some((h["key"].as_str()?.to_string(), h["endpoint"].as_str()?.to_string()));
    let term = |t: &Value| Some((t["epoch"].as_u64()?, t["holders"].as_array()?.iter().map(holder).collect::<Option<Vec<_>>>()?));
    let all: Option<Vec<_>> = v["seats"].as_array().ok_or("this network has no committee whose seats change hands")?.iter().map(term).collect();
    all.filter(|a| a.len() == 3).ok_or_else(|| "a status that does not read".into())
}

fn seat_of(holders: &[(String, String)], key: &str) -> Option<u32> {
    holders.iter().position(|h| h.0 == key).map(|i| i as u32)
}

pub fn run(cmd: SeatCmd) -> Result<(), String> {
    match cmd {
        SeatCmd::Key { manifest, dir, endpoint } => {
            let (m, file) = (NetworkManifest::load(&manifest)?, dir.join(KEY));
            if !file.exists() {
                write_secret_0600(&file, &crate::cli::fresh_secret()?)?;
            }
            let offer = Offer::sign(&load_ed25519_signing_key(&file)?, &m.vault_address()?, &endpoint)?;
            println!("the key {} is in {}, and stays on this machine", hex::encode(offer.to.key), file.display());
            println!("who has a seat gives it to you with:");
            println!("  solana-squared seat give --manifest <the network> --key-file <the key of the seat> --to {}", offer.to_text());
            Ok(())
        }
        SeatCmd::Give { manifest, key_file, to } => {
            let (m, key) = (NetworkManifest::load(&manifest)?, load_ed25519_signing_key(&key_file)?);
            let offer = Offer::from_text(&to).ok_or("--to is not what `seat key` prints")?;
            println!("{}", give(&m, &key, offer, Duration::from_secs(300))?);
            Ok(())
        }
        SeatCmd::Take { manifest, dir, bind_addr } => take(&manifest, &dir, &bind_addr).map(|s| println!("{s}")),
        SeatCmd::Show { manifest } => {
            for (epoch, holders) in shown(&NetworkManifest::load(&manifest)?)? {
                println!("epoch {epoch}");
                holders.iter().enumerate().for_each(|(i, (k, at))| println!("  seat {i}  {k}  {}", if at.is_empty() { "at the address that the network's operator has for it" } else { at }));
            }
            Ok(())
        }
    }
}

/// Give the seat of `key` to who made `offer`, and wait until a batch has brought it.
pub fn give(m: &NetworkManifest, key: &SigningKey, offer: Offer, patience: Duration) -> Result<String, String> {
    let vault = m.vault_address()?;
    if !offer.holds(&vault) {
        return Err("who made this word did not sign it for this network's vault".into());
    }
    let (me, them) = (hex::encode(key.verifying_key().to_bytes()), hex::encode(offer.to.key));
    let begin = Instant::now();
    let mut last = String::new();
    while begin.elapsed() < patience {
        // The batch may come after the epoch's end, and then the seat goes an epoch later.
        let terms = shown(m)?;
        let (term, coming, then) = (terms[2].0, &terms[1].1, &terms[2].1);
        let given = |h: &(String, String)| h.0 == them && h.1 == offer.to.endpoint;
        if let Some(i) = then.iter().position(given) {
            let first = terms.iter().find(|t| t.1.get(i).is_some_and(given)).map_or(term, |t| t.0);
            return Ok(format!("seat {i} is {them}'s from epoch {first} on. Until then its present holder keeps its node running; the new one writes its configuration with `seat take` and starts its own now"));
        }
        let member = seat_of(coming, &me).ok_or_else(|| format!("the key {me} has no seat in epoch {}", terms[1].0))?;
        let gift = Gift::sign(key, &vault, term, member, offer.clone());
        let msg = WireMsg::SeatGiven { gift_hex: hex::encode(gift.to_bytes()) };
        match crate::peers::post(&format!("{}/peer", m.sequencer_url.trim_end_matches('/')), key, &vault, PeerId::Committee(member), PeerId::Sequencer, &msg) {
            Ok(()) => {}
            Err(e) => last = e,
        }
        std::thread::sleep(Duration::from_secs(2));
    }
    Err(format!("no batch has brought it in {} s{}{last}", patience.as_secs(), if last.is_empty() { "" } else { ": " }))
}

/// Write what the node of the seat runs with.
pub fn take(manifest: &Path, dir: &Path, bind_addr: &str) -> Result<String, String> {
    let m = NetworkManifest::load(manifest)?;
    let file = dir.join(KEY);
    let key = hex::encode(load_ed25519_signing_key(&file)?.verifying_key().to_bytes());
    let terms = shown(&m)?;
    let (term, i) = terms.iter().find_map(|(e, h)| Some((*e, seat_of(h, &key)?))).ok_or_else(|| format!("nobody has given a seat to the key {key} yet"))?;
    let dir = std::fs::canonicalize(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let network = dir.join("network.toml");
    m.save(&network)?;
    let c = RoleConfig { secret_key_file: Some(dir.join(KEY)), member_index: Some(i), outside: true, ..RoleConfig::bare(RoleKind::Committee, bind_addr, dir.join("wal"), network) };
    let config = dir.join("member.toml");
    c.save(&config)?;
    Ok(format!("seat {i}, from epoch {term} on. Run its node from now on, and keep its directory: its log is as precious as its key.\n  solana-squared node --config {}", config.display()))
}

/// The seats of three epochs, for a status.
pub fn to_json(terms: impl Iterator<Item = (u64, Vec<Holder>)>) -> Value {
    json!(terms.map(|(e, all)| json!({ "epoch": e, "holders": all.iter().map(|h| json!({ "key": hex::encode(h.key), "endpoint": h.endpoint })).collect::<Vec<_>>() })).collect::<Vec<_>>())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_gift_is_its_holders_for_one_vault_epoch_and_seat() {
        let (a, b, vault) = (SigningKey::from_bytes(&[1; 32]), SigningKey::from_bytes(&[2; 32]), [7; 32]);
        let offer = Offer::sign(&b, &vault, "https://b.example").unwrap();
        assert_eq!(Offer::from_text(&offer.to_text()).as_ref(), Some(&offer));
        assert!(offer.holds(&vault) && !offer.holds(&[8; 32]));
        assert!(!Offer { to: Holder { endpoint: "https://c.example".into(), ..offer.to.clone() }, ..offer.clone() }.holds(&vault));
        let g = Gift::sign(&a, &vault, 5, 2, offer);
        assert_eq!(Gift::from_bytes(&g.to_bytes()).as_ref(), Some(&g));
        let holder = a.verifying_key().to_bytes();
        assert!(g.is_of(&vault, &holder) && !g.is_of(&vault, &b.verifying_key().to_bytes()) && !g.is_of(&[8; 32], &holder));
        assert!(!Gift { term: 6, ..g.clone() }.is_of(&vault, &holder) && !Gift { member: 1, ..g.clone() }.is_of(&vault, &holder));
        assert!(Gift::from_bytes(&g.to_bytes()[1..]).is_none());
    }

    #[test]
    fn an_endpoint_is_an_address_and_nothing_more() {
        for u in ["https://a.example", "http://203.0.113.4:18910", "https://a.example/member"] {
            assert!(is_endpoint(u), "{u}");
        }
        for u in ["", "https://", "https:///x", "ftp://a", "a.example", "https://a/", "https://a?x", "https://u:p@a", "https://a b", "https://a#b", &format!("https://{}", "a".repeat(MOST_ENDPOINT))] {
            assert!(!is_endpoint(u), "{u}");
        }
    }

    /// Lean `CommitteeSeats`: the roster that members register under does not move, a seat goes once and by its holder's word, no key has two, and everybody reads the same from a state's bytes.
    #[test]
    fn a_seat_goes_two_epochs_on_and_once() {
        use crate::book::{DeskState, Env, Seats};
        let dir = tempfile::tempdir().unwrap();
        let o = crate::cli::KeygenOptions { pool: false, first_epoch: Some(2), max_seqs: 3, ticket_bits: 0, ..crate::cli::KeygenOptions::new(dir.path()) };
        let m = crate::cli::generate_cluster_configs(&o).unwrap().manifest;
        let env = Env::new(&m, [1; 32], None, dir.path()).unwrap();
        let (vault, first) = (m.vault_address().unwrap(), m.member_pubkeys().unwrap());
        let own = |i: u32| load_ed25519_signing_key(dir.path().join(format!("keys/committee-{i}.ed25519.key"))).unwrap();
        let new = |n: u8| SigningKey::from_bytes(&[n; 32]);
        let offer = |k: &SigningKey, at: &str| Offer::sign(k, &vault, at).unwrap();
        let hex = |g: &Gift| hex::encode(g.to_bytes());
        let mut s = Seats::default();
        let good = Gift::sign(&own(2), &vault, 2, 2, offer(&new(9), "https://nine.example"));
        for bad in [
            Gift::sign(&own(1), &vault, 2, 2, offer(&new(9), "https://nine.example")),
            Gift::sign(&own(2), &vault, 1, 2, offer(&new(9), "https://nine.example")),
            Gift::sign(&own(2), &vault, 3, 2, offer(&new(9), "https://nine.example")),
            Gift::sign(&own(2), &vault, 2, 7, offer(&new(9), "https://nine.example")),
            Gift::sign(&own(2), &vault, 2, 2, offer(&own(3), "https://three.example")),
            Gift { offer: Offer { signature: [1; 64], ..good.offer.clone() }, ..good.clone() },
        ] {
            assert!(!s.gives(&env, 0, &bad), "{bad:?}");
        }
        // In one batch: two gifts of one seat, and one to a key that has just got another.
        let again = Gift::sign(&own(2), &vault, 2, 2, offer(&new(8), "https://eight.example"));
        let twice = Gift::sign(&own(1), &vault, 2, 1, offer(&new(9), "https://nine.example"));
        s.give(&env, 1, &[hex(&good), hex(&again), hex(&twice)]);
        let nine = new(9).verifying_key().to_bytes();
        let then = vec![first[0], first[1], nine, first[3]];
        assert_eq!([0, 1, 2, 5].map(|e| s.members(&env, e)), [first.clone(), first.clone(), then.clone(), then.clone()]);
        assert_eq!(s.holders(&env, 2)[2].endpoint, "https://nine.example");
        // The next epoch: the new holder gives it back before its time began, and the old one cannot.
        let back = |by: &SigningKey| Gift::sign(by, &vault, 3, 2, offer(&own(2), "https://back.example"));
        assert!(s.gives(&env, 1, &back(&new(9))) && !s.gives(&env, 1, &back(&own(2))));
        s.give(&env, 2, &[hex(&back(&new(9)))]);
        assert_eq!([1, 2, 3].map(|e| s.members(&env, e)), [first.clone(), then, first.clone()]);
        let state = DeskState { seats: s, ..DeskState::genesis(&env, &m).unwrap() };
        assert_eq!(DeskState::from_bytes(&env, &state.to_bytes()).unwrap().seats, state.seats);
        // What nobody asks for any more goes: the last roster before an epoch that is over stays.
        let mut s = state.seats;
        s.take(&env, 10, &[]);
        assert_eq!([3, 4, 9].map(|e| s.members(&env, e)), [first.clone(), first.clone(), first]);
    }
}
