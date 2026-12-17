// SPDX-License-Identifier: Apache-2.0 OR MIT
//! The worker host's desk for its Solana fee sponsor, and the wire both
//! sides speak.
//!
//! A sponsor on another host pays the network costs of a worker's PayWord
//! collection. It reaches the supervisor's own listener over HTTP:
//!
//! | Request | Body | Reply |
//! | --- | --- | --- |
//! | `GET /v1/inference/sponsor/challenge` | none | `{"nonce": HEX32}` |
//! | `POST /v1/inference/sponsor/claims` | `{"nonce","worker_owner","capacity","fetch"}` | `{"pending":[CLAIM,..]}`, or the package when `fetch` names one |
//! | `POST /v1/inference/sponsor/settled` | `{"nonce","worker_owner","claim","signature"}` | `{"settled": BOOL}` |
//!
//! A claim is named by the SHA-256 of its `settlement.json`, so the sponsor
//! can check the bytes it receives against the name and never learns which
//! funded commitment a claim spends. The read set is `leases/*/settlement.json`
//! and the presence of `leases/*/settled.signature`. No lease opening, seed,
//! owner secret or journal is read here.
//!
//! Both `POST` routes carry `X-Sponsor-Signature`, an Ed25519 signature by
//! the sponsor's fee payer over [`signing_bytes`] of the route and the exact
//! body. The body names a nonce this desk issued in the last 60 seconds and
//! has not yet accepted, and the worker owner the sponsor is configured for.
//! The desk holds the fee payer's public key and nothing else of the sponsor.
//!
//! A `claims` request with `capacity: true` and no `fetch` is the sponsor's
//! statement that it can take another claim. The time of the last such
//! request is the sponsor's liveness. `settled` is a request to look: the
//! caller of [`Desk::request`] reads the chain and passes what it found to
//! [`Desk::observed`], which writes `settled.signature` only when the
//! transaction that executed this lease's claim is the reported one, and then
//! requires a later capacity statement.
//!
//! This file is also compiled into `payword-settlement` in dreggference-node
//! by path, so it uses only crates both packages name: ed25519-dalek, sha2,
//! serde_json, libc and tempfile.
use ed25519_dalek::{Signature, VerifyingKey};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::{HashMap, VecDeque},
    fs::{self, File, OpenOptions},
    io::{Read, Write},
    os::unix::fs::{MetadataExt, OpenOptionsExt},
    path::{Path, PathBuf},
    sync::Mutex,
    time::{Duration, Instant, SystemTime},
};

pub const CHALLENGE: &str = "/v1/inference/sponsor/challenge";
pub const CLAIMS: &str = "/v1/inference/sponsor/claims";
pub const SETTLED: &str = "/v1/inference/sponsor/settled";
pub const SIGNATURE_HEADER: &str = "X-Sponsor-Signature";
/// Largest `settlement.json` either side handles.
pub const PACKAGE_LIMIT: usize = 4 << 20;
/// Most claims the desk lists at once.
pub const QUEUE_LIMIT: usize = 32;
/// Largest signed request body.
pub const BODY_LIMIT: usize = 1024;
/// Lifetime of a nonce and of a capacity statement.
pub const FRESH: Duration = Duration::from_secs(60);

// The leading byte keeps these bytes from parsing as a Solana transaction
// message, which the same key also signs.
const DOMAIN: &[u8] = b"\xffdreggfi/sponsor/v1\0";
const BASE58: &[u8] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";

/// What the sponsor signs for one request.
pub fn signing_bytes(route: &str, body: &[u8]) -> Vec<u8> {
    [DOMAIN, route.as_bytes(), &[0], body].concat()
}

pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// Exactly `2 * N` lowercase hexadecimal digits.
pub fn unhex<const N: usize>(text: &str) -> Option<[u8; N]> {
    let digits = text.as_bytes();
    if digits.len() != 2 * N {
        return None;
    }
    let digit = |c: u8| match c {
        b'0'..=b'9' => Some(c - b'0'),
        b'a'..=b'f' => Some(c - b'a' + 10),
        _ => None,
    };
    let mut out = [0; N];
    for (byte, pair) in out.iter_mut().zip(digits.chunks(2)) {
        *byte = digit(pair[0])? << 4 | digit(pair[1])?;
    }
    Some(out)
}

/// A 32-byte value as the wire writes it.
pub fn word(text: &str) -> bool {
    unhex::<32>(text).is_some()
}

/// The printed form of a Solana transaction signature.
pub fn transaction_signature(text: &str) -> bool {
    (80..=88).contains(&text.len()) && text.bytes().all(|c| BASE58.contains(&c))
}

/// The name of a claim: the SHA-256 of its package bytes.
pub fn claim_id(package: &[u8]) -> String {
    hex(&Sha256::digest(package))
}

pub struct Reply {
    pub status: u16,
    pub body: Vec<u8>,
}

impl Reply {
    fn json(status: u16, value: Value) -> Self {
        Self {
            status,
            body: value.to_string().into_bytes(),
        }
    }
    fn refused(status: u16) -> Self {
        let error = match status {
            400 => "malformed sponsor request",
            401 => "unauthenticated sponsor request",
            404 => "unknown sponsor route or claim",
            _ => "operator state unavailable",
        };
        Self::json(status, json!({ "error": error }))
    }
}

/// What [`Desk::request`] asks of its caller.
pub enum Step {
    Reply(Reply),
    /// Read the chain for this lease, then call [`Desk::observed`].
    Read { lease: PathBuf, signature: String },
}

/// The worker host's own reading of the chain for one lease directory.
pub trait ClaimReader {
    /// Signature of the confirmed transaction in which this lease's worker
    /// collection executed, when the reader's RPC shows one.
    fn executed(&self, lease: &Path) -> Option<String>;
}

struct Package {
    len: u64,
    modified: SystemTime,
    id: String,
}

#[derive(Default)]
struct State {
    issued: u64,
    // Nonces already accepted from the sponsor, by their issue time. Only a
    // correctly signed request adds one, so its size follows the sponsor's
    // own request rate, never an unauthenticated caller's.
    used: VecDeque<([u8; 16], Instant)>,
    capacity: Option<Instant>,
    packages: HashMap<PathBuf, Package>,
}

pub struct Desk {
    root: PathBuf,
    key: VerifyingKey,
    owner: String,
    seed: [u8; 32],
    epoch: Instant,
    state: Mutex<State>,
}

fn fresh(at: Instant, now: Instant) -> bool {
    now.saturating_duration_since(at) < FRESH
}

fn package(path: &Path) -> Result<(Vec<u8>, fs::Metadata), String> {
    let file = OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(path)
        .map_err(|e| e.to_string())?;
    let meta = file.metadata().map_err(|e| e.to_string())?;
    if !meta.is_file()
        || meta.uid() != unsafe { libc::getuid() }
        || meta.mode() & 0o077 != 0
        || !(1..=PACKAGE_LIMIT as u64).contains(&meta.len())
    {
        return Err("expected a private settlement package".into());
    }
    let mut bytes = Vec::new();
    file.take(meta.len() + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| e.to_string())?;
    if bytes.len() as u64 != meta.len() {
        return Err("settlement package changed while read".into());
    }
    Ok((bytes, meta))
}

impl Desk {
    /// `root` is the operator directory. `key` is the sponsor fee payer's
    /// Ed25519 public key and `owner` the worker owner both sides pin.
    /// `seed` is 32 fresh random bytes; nonces are derived from it.
    pub fn new(root: PathBuf, key: [u8; 32], owner: &str, seed: [u8; 32]) -> Result<Self, String> {
        if !word(owner) {
            return Err("invalid worker owner".into());
        }
        Ok(Self {
            root,
            key: VerifyingKey::from_bytes(&key).map_err(|_| "invalid sponsor key")?,
            owner: owner.into(),
            seed,
            epoch: Instant::now(),
            state: Mutex::default(),
        })
    }

    /// Whether the sponsor stated capacity in the last [`FRESH`] interval
    /// and after the last settlement this desk recorded.
    pub fn live(&self) -> bool {
        self.live_at(Instant::now())
    }

    /// [`Desk::live`] as of `now`.
    pub fn live_at(&self, now: Instant) -> bool {
        let state = self.state.lock().unwrap();
        state.capacity.is_some_and(|at| fresh(at, now))
    }

    // A nonce is its issue time in milliseconds since this desk started, a
    // serial, and a tag only this desk's seed produces. Issuing one stores
    // nothing, so challenges from any caller cannot displace the sponsor's.
    fn tag(&self, head: &[u8; 16]) -> [u8; 16] {
        let mut hash = Sha256::new();
        hash.update(b"dreggfi/sponsor/nonce\0");
        hash.update(self.seed);
        hash.update(head);
        hash.finalize()[..16].try_into().unwrap()
    }

    fn challenge(&self, now: Instant) -> Reply {
        let issued = {
            let mut state = self.state.lock().unwrap();
            state.issued += 1;
            state.issued
        };
        let ms = now.saturating_duration_since(self.epoch).as_millis() as u64;
        let mut nonce = [0; 32];
        nonce[..8].copy_from_slice(&ms.to_le_bytes());
        nonce[8..16].copy_from_slice(&issued.to_le_bytes());
        let head: [u8; 16] = nonce[..16].try_into().unwrap();
        nonce[16..].copy_from_slice(&self.tag(&head));
        Reply::json(200, json!({ "nonce": hex(&nonce) }))
    }

    // The signature covers the route and the exact body. Only then is the
    // body parsed, and its nonce accepted at most once.
    fn authenticate(
        &self,
        now: Instant,
        route: &str,
        signature: Option<&str>,
        body: &[u8],
    ) -> Option<Value> {
        let signature = Signature::from_bytes(&unhex::<64>(signature?)?);
        if body.len() > BODY_LIMIT {
            return None;
        }
        self.key
            .verify_strict(&signing_bytes(route, body), &signature)
            .ok()?;
        let request: Value = serde_json::from_slice(body).ok()?;
        if request["worker_owner"].as_str()? != self.owner {
            return None;
        }
        let nonce = unhex::<32>(request["nonce"].as_str()?)?;
        let head: [u8; 16] = nonce[..16].try_into().unwrap();
        if self.tag(&head) != nonce[16..] {
            return None;
        }
        let ms = u64::from_le_bytes(head[..8].try_into().unwrap());
        let at = self.epoch.checked_add(Duration::from_millis(ms))?;
        if at > now || !fresh(at, now) {
            return None;
        }
        let mut state = self.state.lock().unwrap();
        state.used.retain(|(_, issued)| fresh(*issued, now));
        if state.used.iter().any(|(seen, _)| *seen == head) {
            return None;
        }
        state.used.push_back((head, at));
        Some(request)
    }

    /// Every lease with a prepared claim and no settlement record, by claim
    /// name.
    fn pending(&self) -> Result<Vec<(String, PathBuf)>, String> {
        let mut found = Vec::new();
        for entry in self
            .root
            .join("leases")
            .read_dir()
            .map_err(|e| e.to_string())?
        {
            let lease = entry.map_err(|e| e.to_string())?.path();
            let named = lease.file_name().and_then(|n| n.to_str()).is_some_and(word);
            let is = |path: &Path, dir: bool| {
                path.symlink_metadata()
                    .is_ok_and(|m| if dir { m.is_dir() } else { m.is_file() })
            };
            if !named
                || !is(&lease, true)
                || !is(&lease.join("settlement.json"), false)
                || is(&lease.join("settled.signature"), false)
            {
                continue;
            }
            if found.len() == QUEUE_LIMIT {
                return Err("too many unsettled claims".into());
            }
            found.push(lease);
        }
        let mut state = self.state.lock().unwrap();
        state.packages.retain(|lease, _| found.contains(lease));
        let mut claims = Vec::new();
        for lease in found {
            let path = lease.join("settlement.json");
            let meta = path.symlink_metadata().map_err(|e| e.to_string())?;
            let modified = meta.modified().map_err(|e| e.to_string())?;
            let known = state
                .packages
                .get(&lease)
                .filter(|p| p.len == meta.len() && p.modified == modified)
                .map(|p| p.id.clone());
            let id = match known {
                Some(id) => id,
                None => {
                    let (bytes, meta) = package(&path)?;
                    let id = claim_id(&bytes);
                    let cached = Package {
                        len: meta.len(),
                        modified: meta.modified().map_err(|e| e.to_string())?,
                        id: id.clone(),
                    };
                    state.packages.insert(lease.clone(), cached);
                    id
                }
            };
            claims.push((id, lease));
        }
        claims.sort();
        Ok(claims)
    }

    fn claims(&self, now: Instant, request: &Value) -> Reply {
        let (Some(capacity), fetch) = (request["capacity"].as_bool(), &request["fetch"]) else {
            return Reply::refused(400);
        };
        let Ok(pending) = self.pending() else {
            return Reply::refused(500);
        };
        if fetch.is_null() {
            if capacity {
                self.state.lock().unwrap().capacity = Some(now);
            }
            let names: Vec<_> = pending.iter().map(|(id, _)| id).collect();
            return Reply::json(200, json!({ "pending": names }));
        }
        let Some(lease) = fetch
            .as_str()
            .and_then(|id| pending.iter().find(|(known, _)| known == id))
            .map(|(_, lease)| lease)
        else {
            return Reply::refused(404);
        };
        match package(&lease.join("settlement.json")) {
            Ok((bytes, _)) if Some(claim_id(&bytes).as_str()) == fetch.as_str() => Reply {
                status: 200,
                body: bytes,
            },
            _ => Reply::refused(500),
        }
    }

    fn settled(&self, request: &Value) -> Step {
        let (Some(claim), Some(signature)) =
            (request["claim"].as_str(), request["signature"].as_str())
        else {
            return Step::Reply(Reply::refused(400));
        };
        if !word(claim) || !transaction_signature(signature) {
            return Step::Reply(Reply::refused(400));
        }
        let Ok(pending) = self.pending() else {
            return Step::Reply(Reply::refused(500));
        };
        match pending.into_iter().find(|(id, _)| id == claim) {
            Some((_, lease)) => Step::Read {
                lease,
                signature: signature.into(),
            },
            None => Step::Reply(Reply::json(200, json!({ "settled": false }))),
        }
    }

    /// One HTTP request on a sponsor route. `signature` is the value of
    /// [`SIGNATURE_HEADER`] when the request carried one.
    pub fn request(&self, method: &str, route: &str, signature: Option<&str>, body: &[u8]) -> Step {
        self.request_at(Instant::now(), method, route, signature, body)
    }

    /// [`Desk::request`] as of `now`.
    pub fn request_at(
        &self,
        now: Instant,
        method: &str,
        route: &str,
        signature: Option<&str>,
        body: &[u8],
    ) -> Step {
        if (method, route) == ("GET", CHALLENGE) {
            return Step::Reply(self.challenge(now));
        }
        if method != "POST" || ![CLAIMS, SETTLED].contains(&route) {
            return Step::Reply(Reply::refused(404));
        }
        let Some(request) = self.authenticate(now, route, signature, body) else {
            return Step::Reply(Reply::refused(401));
        };
        if route == CLAIMS {
            Step::Reply(self.claims(now, &request))
        } else {
            self.settled(&request)
        }
    }

    /// Finish a [`Step::Read`]. `executed` is what the caller's own chain
    /// read returned for `lease`. The lease is recorded as settled only when
    /// that is the signature the sponsor reported.
    pub fn observed(&self, lease: &Path, signature: &str, executed: Option<&str>) -> Reply {
        if executed != Some(signature) {
            return Reply::json(200, json!({ "settled": false }));
        }
        let record = || -> std::io::Result<()> {
            let mut file = tempfile::NamedTempFile::new_in(lease)?;
            file.write_all(format!("{signature}\n").as_bytes())?;
            file.as_file().sync_all()?;
            file.persist(lease.join("settled.signature"))?;
            File::open(lease)?.sync_all()
        };
        if record().is_err() {
            return Reply::refused(500);
        }
        let mut state = self.state.lock().unwrap();
        state.capacity = None;
        state.packages.remove(lease);
        Reply::json(200, json!({ "settled": true }))
    }

    /// [`Desk::request`] and [`Desk::observed`] around a synchronous reader.
    pub fn serve(
        &self,
        reader: &dyn ClaimReader,
        method: &str,
        route: &str,
        signature: Option<&str>,
        body: &[u8],
    ) -> Reply {
        match self.request(method, route, signature, body) {
            Step::Reply(reply) => reply,
            Step::Read { lease, signature } => {
                let executed = reader.executed(&lease);
                self.observed(&lease, &signature, executed.as_deref())
            }
        }
    }
}
