// SPDX-License-Identifier: AGPL-3.0-or-later
//! Provers outside the network.
//!
//! A prover of the network's own is a peer and has the peers' token. One outside, on a rented GPU or behind somebody's NAT, has a key of its
//! own and nothing else: no log, no address, no L1 and no token. It asks the sequencer for a job over a connection it opens, proves, and
//! sends the proof back:
//!
//! * `GET /v1/prover/lease?wait_ms=N&book=B` answers `{"ok": Lease}`, at once when there is a job and otherwise within `N` ms ([`MOST_WAIT`] at most). `B` is the
//!   digest of the prover's step book in hex: a prover of another book makes no proof of this ledger, and gets no job but an error that names both;
//! * `POST /v1/prover/submit` takes a [`ProverOutput`] and answers `{"ok": …}` when the proof is accepted, or `{"error": …}` with what is wrong with it.
//!
//! With `start_seq=a&end_seq=b` a prover says itself which batches of the log it wants to prove: it gets the job of just `[a, b)` if there is one, and otherwise one inside. `to_prove` in the sequencer's `/status` has
//! all jobs there are. With `beside=1` it says that it is at a long proof already, and gets only one that a batch's members wait for: nothing is certified before that, and it takes a second.
//!
//! **Who may.** The provers in the sequencer's `prover_keys` are the operator's, and share the jobs among them: what one has the others are not given until its lease is over. Every
//! other key may prove as well. Such a stranger may be at any job, whoever else is, and no lease keeps its proof out: the first good one is taken ([`crate::prover_market`]). So strangers make a batch sooner or leave it
//! as it is, and one of the operator's provers that is gone holds up nothing that a stranger proves.
//!
//! The sequencer checks what it gets as the committee and L1 do ([`crate::l1_proof`]), so the worst that a prover can do is to waste its own
//! lease; it is then passed over for that batch while others ask.
//!
//! Every request is signed ([`sign_request`]) for one vault, method, target and body, at one time. The answers are not encrypted here: a job
//! has the batch before it is published, so whoever runs the sequencer outside one machine puts TLS or an SSH tunnel in front.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ops::Range;
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use dsig_binfield::BinZkProfile;
use dsig_field::keccak::digest50_framed;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::operator::signed_by;
use panzk_zkvm::solana_squared::step::l1::ROOMS;
use panzk_zkvm::solana_squared::step::{ProvingTape, step_book};
use serde::{Deserialize, Serialize};

use crate::config::{decode_hex_exact, load_ed25519_signing_key, profile_named};
use crate::core::{execute_prover_job, l1_opening, prove_batch};
use crate::wire::{PeerId, ProverJob, ProverOutput};

pub const LEASE_PATH: &str = "/v1/prover/lease";
pub const SUBMIT_PATH: &str = "/v1/prover/submit";
/// The number of the first prover outside. The network's own have the numbers of its cluster.
pub const OUTSIDE: u32 = 1 << 16;
/// The number of the first prover that nobody named: those in a sequencer's `prover_keys` have the ones before it.
pub const STRANGE: u32 = 1 << 20;
/// Strangers whose numbers are remembered.
const MOST_STRANGERS: usize = 4_096;
/// What a stranger is told whose proof this node has no room to check now. It may send it again.
pub const BUSY: &str = "as many proofs of strangers as this node checks at once are being checked: send it again";
/// How long the sequencer holds a request for which there is no job.
pub const MOST_WAIT: Duration = Duration::from_secs(25);
/// How often a prover that is at a long proof asks for a batch's own beside it.
const BESIDE_EVERY: Duration = Duration::from_millis(500);
/// How far the clocks of a prover and the sequencer may be apart.
const SKEW_MS: u64 = 60_000;
/// Signed requests remembered per prover key within the replay window.
const REMEMBERED_PER_KEY: usize = 4_096;
/// Distinct prover keys tracked in the replay window at once.
const MOST_SEEN_KEYS: usize = 4_096;
const SCHEME: &str = "SolanaSquared-Prover ";
/// The largest job taken.
const MAX_JOB: u64 = 64 << 20;

/// The answer to a request for a job.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Lease {
    /// Who the prover is to the sequencer.
    pub prover_id: u32,
    /// The network's, as its manifest names it.
    pub profile: String,
    pub job: Option<ProverJob>,
}

/// Whether nobody named this prover. The sequencer gives it any job, first one that none of the network's own has, waits for nobody because of it, and gives the same job to other strangers too.
pub fn is_stranger(id: u32) -> bool {
    id >= STRANGE
}

fn message(vault: &[u8; 32], method: &str, target: &str, at_ms: u64, body: &[u8; 32]) -> [u8; 50] {
    digest50_framed(b"solana-squared.prover-request/v1", &[vault, method.as_bytes(), target.as_bytes(), &at_ms.to_le_bytes(), body])
}

fn now_ms() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |d| d.as_millis() as u64)
}

/// Monotonic millisecond timestamp so rapid requests from one prover never reuse the same signature.
fn stamp_ms() -> u64 {
    static LAST: AtomicU64 = AtomicU64::new(0);
    let now = now_ms();
    let last = LAST.try_update(Ordering::Relaxed, Ordering::Relaxed, |last| Some(now.max(last + 1))).expect("always some");
    now.max(last + 1)
}

/// The `Authorization` of a request with `body` to the sequencer of `vault`.
pub fn sign_request(key: &SigningKey, vault: &[u8; 32], method: &str, target: &str, body: &[u8]) -> String {
    sign_at(key, vault, method, target, body, stamp_ms())
}

fn sign_at(key: &SigningKey, vault: &[u8; 32], method: &str, target: &str, body: &[u8], at: u64) -> String {
    let body = blake3::hash(body);
    let sig = key.sign(&message(vault, method, target, at, body.as_bytes())).to_bytes();
    format!("{SCHEME}{}:{at}:{}:{}", hex::encode(key.verifying_key().to_bytes()), body.to_hex(), hex::encode(sig))
}

/// The provers outside that a sequencer takes proofs from.
#[derive(Clone, Debug, Default)]
pub struct Outsiders {
    pub vault: [u8; 32],
    /// Those it knows, by their keys.
    pub keys: Vec<[u8; 32]>,
    strangers: Arc<Mutex<Strangers>>,
    seen: Arc<Mutex<ReplayGuard>>,
}

/// Bounded per-key replay guard inside the `SKEW_MS` timestamp window: each signed request is taken once.
#[derive(Debug, Default)]
struct ReplayGuard {
    of: BTreeMap<[u8; 32], ReplayWindow>,
}

#[derive(Debug, Default)]
struct ReplayWindow {
    floor: u64,
    seen: BTreeSet<(u64, [u8; 32])>,
}

impl ReplayGuard {
    fn take(&mut self, key: [u8; 32], at: u64, digest: [u8; 32], now: u64) -> Result<(), String> {
        let cutoff = now.saturating_sub(SKEW_MS);
        if self.of.len() >= MOST_SEEN_KEYS && !self.of.contains_key(&key) {
            self.of.retain(|_, w| w.seen.last().is_some_and(|&(t, _)| t >= cutoff));
            if self.of.len() >= MOST_SEEN_KEYS
                && let Some(oldest) = self.of.iter().min_by_key(|(_, w)| w.seen.last().map_or(w.floor, |&(t, _)| t)).map(|(k, _)| *k)
            {
                self.of.remove(&oldest);
            }
        }
        let w = self.of.entry(key).or_default();
        while let Some(&(t, _)) = w.seen.first() {
            if t >= cutoff {
                break;
            }
            w.seen.pop_first();
            w.floor = w.floor.max(t);
        }
        if at <= w.floor || w.seen.contains(&(at, digest)) {
            return Err("replayed prover request".into());
        }
        if w.seen.len() >= REMEMBERED_PER_KEY
            && let Some((t, _)) = w.seen.pop_first()
        {
            w.floor = w.floor.max(t);
            if at <= w.floor {
                return Err("replayed prover request".into());
            }
        }
        w.seen.insert((at, digest));
        Ok(())
    }
}

/// Numbers for keys that nobody named, in the order in which they came.
#[derive(Debug, Default)]
struct Strangers {
    of: HashMap<[u8; 32], u32>,
    came: u32,
}

impl Strangers {
    fn number(&mut self, key: [u8; 32]) -> u32 {
        if let Some(n) = self.of.get(&key) {
            return *n;
        }
        if self.of.len() >= MOST_STRANGERS {
            // The older half is forgotten: one of them that asks again is somebody new.
            let from = STRANGE + self.came - MOST_STRANGERS as u32 / 2;
            self.of.retain(|_, n| *n >= from);
        }
        let n = STRANGE + self.came;
        self.came = (self.came + 1) % (u32::MAX - STRANGE);
        self.of.insert(key, n);
        n
    }
}

/// Who asks, and the BLAKE3 digest that the body has to have.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Asker {
    pub id: u32,
    /// The authenticated payee, kept through asynchronous proof checks even
    /// when the bounded table has since forgotten the prover number.
    pub key: [u8; 32],
    pub body: [u8; 32],
}

impl Asker {
    pub fn peer(&self) -> PeerId {
        PeerId::Prover(self.id)
    }

    pub fn sent(&self, body: &[u8]) -> bool {
        *blake3::hash(body).as_bytes() == self.body
    }
}

impl Outsiders {
    /// Those a sequencer's configuration names: Ed25519 keys, in hex or as a Solana address.
    pub fn of(vault: [u8; 32], keys: &[String]) -> Result<Self, String> {
        let one = |s: &String| {
            let s = s.trim();
            let b58 = || bs58::decode(s).into_vec().ok().and_then(|v| v.try_into().ok());
            decode_hex_exact("prover_keys", s).ok().or_else(b58).ok_or_else(|| format!("prover_keys: {s:?} is no public key"))
        };
        Ok(Outsiders { vault, keys: keys.iter().map(one).collect::<Result<_, _>>()?, strangers: Arc::default(), seen: Arc::default() })
    }

    /// A currently known key. Use the signed request for payment, since this table can evict a key.
    pub fn key_of(&self, id: u32) -> Option<[u8; 32]> {
        if is_stranger(id) {
            return self.strangers.lock().unwrap_or_else(|e| e.into_inner()).of.iter().find(|s| *s.1 == id).map(|s| *s.0);
        }
        self.keys.get(id.checked_sub(OUTSIDE)? as usize).copied()
    }

    /// Read before the body is: a stranger's is not taken.
    pub fn asker(&self, authorization: Option<&str>, method: &str, target: &str) -> Result<Asker, String> {
        self.asker_at(authorization, method, target, now_ms())
    }

    fn asker_at(&self, authorization: Option<&str>, method: &str, target: &str, now: u64) -> Result<Asker, String> {
        let mut parts = authorization.and_then(|a| a.strip_prefix(SCHEME)).ok_or("a prover signs its requests")?.split(':');
        let [Some(key), Some(at), Some(body), Some(sig), None] = std::array::from_fn(|_| parts.next()) else {
            return Err("not a prover's signature".into());
        };
        let key: [u8; 32] = decode_hex_exact("the key", key)?;
        let named = self.keys.iter().position(|k| *k == key);
        let at: u64 = at.parse().map_err(|_| "not a time")?;
        if now.abs_diff(at) > SKEW_MS {
            return Err(format!("signed {} s away from this clock", now.abs_diff(at) / 1_000));
        }
        let (body, sig) = (decode_hex_exact("the body's digest", body)?, decode_hex_exact("the signature", sig)?);
        if !signed_by(&key, &message(&self.vault, method, target, at, &body), &sig) {
            return Err("not the key's signature of this request".into());
        }
        let mut h = blake3::Hasher::new();
        h.update(&self.vault);
        h.update(method.as_bytes());
        h.update(target.as_bytes());
        h.update(&at.to_le_bytes());
        h.update(&body);
        h.update(&sig);
        self.seen.lock().unwrap_or_else(|e| e.into_inner()).take(key, at, *h.finalize().as_bytes(), now)?;
        let id = named.map_or_else(|| self.strangers.lock().unwrap_or_else(|e| e.into_inner()).number(key), |i| OUTSIDE + i as u32);
        Ok(Asker { id, key, body })
    }
}

// --- The prover ---

/// A prover outside: where the sequencer is, and whose vault its batches are for.
pub struct Outside {
    url: String,
    vault: [u8; 32],
    key: SigningKey,
    agent: ureq::Agent,
}

/// What became of one request for a job.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Turn {
    Idle,
    /// The job's name, and how long its proof took.
    Proved(String, Duration),
    /// The proof was made and not accepted, or not made.
    Failed(String),
}

pub(crate) fn name_of(j: &ProverJob) -> String {
    match j {
        ProverJob::Custody { seq, .. } => format!("custody batch {seq} for L1"),
        ProverJob::OffchainStepBatch { seq, .. } => format!("batch {seq}"),
        ProverJob::L1TransparentSpan { first_seq, room_name, .. } => format!("batch {first_seq} for L1 in {}", crate::l1::room_name(room_name)),
        ProverJob::PermissionlessDaFallback { seq, .. } => format!("lapsed batch {seq}"),
        ProverJob::Child { seq, .. } => format!("batch {seq} to be folded"),
        ProverJob::Fold { first_seq, last_seq, .. } => format!("batches {first_seq} to {last_seq} folded"),
        ProverJob::Root { first_seq, last_seq, .. } if first_seq == last_seq => format!("batch {first_seq} for L1, with the ledgers inside it"),
        ProverJob::Root { first_seq, last_seq, .. } => format!("batches {first_seq} to {last_seq} for L1, as one"),
    }
}

impl Outside {
    pub fn new(url: &str, vault: [u8; 32], key: &Path) -> Result<Self, String> {
        let agent = ureq::AgentBuilder::new().timeout_connect(Duration::from_secs(10)).timeout(Duration::from_secs(180)).build();
        Ok(Outside { url: url.trim_end_matches('/').to_string(), vault, key: load_ed25519_signing_key(key)?, agent })
    }

    /// Its public key, for the sequencer's `prover_keys`.
    pub fn address(&self) -> String {
        bs58::encode(self.key.verifying_key().to_bytes()).into_string()
    }

    fn ask<T: serde::de::DeserializeOwned>(&self, method: &str, target: &str, body: &[u8]) -> Result<T, String> {
        use std::io::Read as _;
        let req = self.agent.request(method, &format!("{}{target}", self.url)).set("Authorization", &sign_request(&self.key, &self.vault, method, target, body));
        let sent = if method == "GET" { req.call() } else { req.set("Content-Type", "application/json").send_bytes(body) };
        let r = match sent {
            Ok(r) | Err(ureq::Error::Status(_, r)) => r,
            Err(e) => return Err(e.to_string()),
        };
        let status = r.status();
        let mut b = Vec::new();
        r.into_reader().take(MAX_JOB).read_to_end(&mut b).map_err(|e| e.to_string())?;
        if status == 404 {
            return Err("takes no proofs from outside: it is not a network's address (https://<host>/node) or its sequencer's, or its front does not name the sequencer, or its nodes are of a version from before 24 December 2026".into());
        }
        #[derive(Deserialize)]
        struct Response<T> {
            ok: Option<T>,
            error: Option<String>,
        }
        let response: Response<T> = serde_json::from_slice(&b).map_err(|e| format!("HTTP {status}: {e}"))?;
        response.ok.ok_or_else(|| response.error.unwrap_or_else(|| format!("HTTP {status}")))
    }

    /// Ask for a job. An error is of the connection or of who this is.
    pub fn lease(&self, wait: Duration) -> Result<Lease, String> {
        self.lease_in(None, wait)
    }

    /// Ask for the job of just these batches, or for one inside them.
    pub fn lease_in(&self, span: Option<Range<u64>>, wait: Duration) -> Result<Lease, String> {
        self.lease_with(&span.map_or_else(String::new, |s| format!("&start_seq={}&end_seq={}", s.start, s.end)), wait)
    }

    fn lease_with(&self, span: &str, wait: Duration) -> Result<Lease, String> {
        self.ask("GET", &format!("{LEASE_PATH}?wait_ms={}&book={}{span}", wait.as_millis(), hex::encode(step_book().book_digest())), &[])
    }

    pub fn submit(&self, output: &ProverOutput) -> Result<(), String> {
        let body = serde_json::to_vec(output).map_err(|e| e.to_string())?;
        // The proof is worth more than one connection. It is the same proof, however often it comes.
        let mut tried = 0;
        loop {
            match self.ask::<String>("POST", SUBMIT_PATH, &body) {
                Err(e) if tried < 3 && (e.contains("Network Error") || e.contains(BUSY)) => {
                    tried += 1;
                    std::thread::sleep(Duration::from_secs(1 << tried));
                }
                r => return r.map(drop),
            }
        }
    }

    /// Ask for a job, and do it: what is submitted has been checked here ([`execute_prover_job`]).
    pub fn turn(&self, wait: Duration, gpu: bool) -> Result<Turn, String> {
        let l = self.lease(wait)?;
        if l.job.as_ref().is_none_or(|j| matches!(j, ProverJob::OffchainStepBatch { .. })) {
            return self.does(l, gpu);
        }
        let done = AtomicBool::new(false);
        std::thread::scope(|s| {
            // Members sign nothing before a batch's own proof: it does not wait for this long one.
            let beside = s.spawn(|| {
                while !done.load(Ordering::Acquire) {
                    match self.lease_with("&beside=1", Duration::ZERO) {
                        // A sequencer from before this question answers it with the long job again.
                        Ok(l) if l.job.as_ref().is_some_and(|j| !matches!(j, ProverJob::OffchainStepBatch { .. })) => return,
                        // The device is the long proof's.
                        Ok(l) if l.job.is_some() => match self.does(l, false) {
                            Ok(Turn::Proved(what, took)) => println!("{what}: proved in {:.2} s and accepted, beside a longer one", took.as_secs_f64()),
                            Ok(Turn::Failed(e)) | Err(e) => eprintln!("beside a longer proof: {e}"),
                            Ok(Turn::Idle) => {}
                        },
                        Ok(_) => {}
                        Err(e) => eprintln!("beside a longer proof: {e}"),
                    }
                    std::thread::park_timeout(BESIDE_EVERY);
                }
            });
            let made = self.does(l, gpu);
            done.store(true, Ordering::Release);
            beside.thread().unpark();
            made
        })
    }

    /// Do the job of `l`, and send the proof.
    fn does(&self, l: Lease, gpu: bool) -> Result<Turn, String> {
        let Some(job) = l.job else { return Ok(Turn::Idle) };
        let (what, start) = (name_of(&job), Instant::now());
        let made = execute_prover_job(&job, profile_named(&l.profile)?, l.prover_id, gpu);
        let took = start.elapsed();
        Ok(match made.and_then(|o| self.submit(&o)) {
            Ok(()) => Turn::Proved(what, took),
            Err(e) => Turn::Failed(format!("{what}: {e}")),
        })
    }
}

/// Prove for `all`, asked in turn, until `idle` passes without a job (never, without one), or the process is stopped. One that does not answer does
/// not hold up the others, and is asked again.
pub fn run(all: &[Outside], gpu: bool, idle: Option<Duration>) -> Result<(), String> {
    let gpu = gpu || crate::core::card_here();
    let each = MOST_WAIT.min(idle.unwrap_or(MOST_WAIT)) / all.len().max(1) as u32;
    let (mut last, mut wait) = (Instant::now(), 1);
    // A network whose vault takes no roots asks for no fold, and this does not know yet which kind it is.
    if let Err(e) = crate::core::folding() {
        eprintln!("this prover can fold no proofs, and wastes such a job of a network that settles many batches by one: {e}");
    } else if let Some(s) = crate::core::folds_slowly() {
        eprintln!("{s}");
    }
    loop {
        let mut answered = false;
        for p in all {
            match p.turn(each, gpu) {
                Ok(Turn::Idle) => answered = true,
                Ok(Turn::Proved(what, took)) => {
                    println!("{what}: proved in {:.2} s and accepted", took.as_secs_f64());
                    (last, answered) = (Instant::now(), true);
                }
                Ok(Turn::Failed(e)) => {
                    eprintln!("{e}");
                    answered = true;
                    std::thread::sleep(Duration::from_secs(1));
                }
                Err(e) => eprintln!("{} {e}", p.url),
            }
        }
        if idle.is_some_and(|i| last.elapsed() >= i) {
            println!("no job for {} s", last.elapsed().as_secs());
            return Ok(());
        }
        if answered {
            wait = 1;
        } else {
            std::thread::sleep(Duration::from_secs(wait));
            wait = (2 * wait).min(30);
        }
    }
}

// --- What a machine is good for ---

/// Prove a batch that fills `room`, for the committee and for L1, `runs` times each, as a network of `profile` asks for them, and print how long each took: with its
/// check, as a job does.
pub fn bench(room: &str, profile: BinZkProfile, gpu: bool, runs: u32) -> Result<(), String> {
    use panzk_zkvm::solana_squared::step::closed::mosaic;
    let tape = if room == mosaic::ROOM {
        mosaic::sizing_tape()?
    } else {
        ROOMS.iter().find(|r| r.0 == room).ok_or_else(|| format!("{room}: no such room"))?.1.full().map_err(|e| format!("{e:?}"))?.proving_tape()
    };
    let ms = |f: &dyn Fn() -> Result<usize, String>| -> Result<(), String> {
        for _ in 0..runs {
            let start = Instant::now();
            let size = f()?;
            println!("    {:>8.0} ms, {size} bytes", 1e3 * start.elapsed().as_secs_f64());
        }
        Ok(())
    };
    let (opening, threads) = (l1_opening(profile, room), dsig_field::par::threads());
    println!("{room}: {} actions, in a network of the profile {profile:?}, on {threads} threads{}", tape.acts, if gpu { " and the GPU" } else { "" });
    println!("  for the committee");
    ms(&|| prove_batch(&tape, profile, gpu).map(|p| p.proof.to_bytes().len()))?;
    println!("  for L1, {:?} at rate 2^-{} (the first has the room's counts to make)", opening.target, opening.shape.log_inv_rate);
    ms(&|| prove_l1(room, &tape, profile, gpu))
}

/// Do the job of proving `tape` for L1 in `room`: the bytes of the proof.
fn prove_l1(room: &str, tape: &ProvingTape, profile: BinZkProfile, gpu: bool) -> Result<usize, String> {
    let tape_wire_hex = hex::encode(crate::wire::encode_proving_tape(tape));
    let job = ProverJob::L1TransparentSpan { job_id: 0, first_seq: 0, last_seq: 0, room_name: room.into(), tape_wire_hex };
    match execute_prover_job(&job, profile, 0, gpu)? {
        ProverOutput::L1TransparentSpan { proof_words, .. } => Ok(8 * proof_words.len()),
        _ => Err("another job's proof".into()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mosaic_venues_benchmark_preserves_bounced_entries() {
        use panzk_zkvm::solana_squared::step::closed::mosaic;
        let tape = mosaic::sizing_tape().unwrap();
        assert!(!tape.claims.is_empty());
        assert!(mosaic::has_walk(&tape.published()));
        let plain = ROOMS.iter().find(|r| r.0 == "open").unwrap().1.full().unwrap().proving_tape();
        assert!(!mosaic::has_walk(&plain.published()));
        assert_eq!(plain.claims, tape.claims);
        let proof = mosaic::prove(mosaic::node_book(&crate::core::rooms_dir()).unwrap(), &tape.inst, tape.pre, tape.arena(), l1_opening(BinZkProfile::Everyday80, mosaic::ROOM), [1; 32]).unwrap();
        assert_eq!(proof.statement.outs, plain.run().unwrap().statement.outs);
        println!("full venues room: {} proof bytes", proof.words().unwrap().len() * 8);
    }

    /// The historical open-room measurement stays within a twentieth of today's proof size.
    #[test]
    fn the_guide_has_the_size_of_the_proof_that_a_network_asks_for() {
        let guide = include_str!("../../../../docs/guide/provers.md");
        let row = guide.lines().find(|l| l.starts_with("| `open` | for Solana |")).expect("a row of the room");
        let said: usize = row.split('|').find_map(|c| c.trim().strip_suffix(" KB")).and_then(|n| n.parse().ok()).expect("a size in KB");
        let tape = ROOMS.iter().find(|r| r.0 == "open").unwrap().1.full().unwrap().proving_tape();
        let made = prove_l1("open", &tape, BinZkProfile::Everyday80, false).unwrap();
        assert!(made.abs_diff(1_000 * said) <= made / 20, "docs/guide/provers.md says {said} KB, and the proof is {made} bytes: `solana-squared prove-bench` has the table");
    }

    #[test]
    fn a_request_is_its_signers_for_one_vault_target_body_and_time() {
        let (key, vault, now) = (SigningKey::from_bytes(&[7; 32]), [3; 32], 1_000_000);
        let all = Outsiders::of(vault, &[hex::encode([9; 32]), bs58::encode(key.verifying_key().to_bytes()).into_string()]).unwrap();
        let a = sign_at(&key, &vault, "POST", SUBMIT_PATH, b"proof", now);
        let who = all.asker_at(Some(&a), "POST", SUBMIT_PATH, now + SKEW_MS).unwrap();
        assert_eq!(who.id, OUTSIDE + 1);
        assert!(who.sent(b"proof") && !who.sent(b"other"));
        let no = |o: &Outsiders, a: Option<&str>, method, target, now| o.asker_at(a, method, target, now).unwrap_err();
        // Replaying the exact captured request inside the 60-second window is refused.
        assert!(no(&all, Some(&a), "POST", SUBMIT_PATH, now + SKEW_MS).contains("replayed"));
        assert!(no(&all, Some(&a), "POST", SUBMIT_PATH, now).contains("replayed"));
        assert!(no(&all, Some(&a), "GET", SUBMIT_PATH, now).contains("signature"));
        assert!(no(&all, Some(&a), "POST", LEASE_PATH, now).contains("signature"));
        assert!(no(&all, Some(&a), "POST", SUBMIT_PATH, now + SKEW_MS + 1).contains("clock"));
        assert!(no(&all, Some(&a), "POST", SUBMIT_PATH, now - SKEW_MS - 1).contains("clock"));
        assert!(no(&Outsiders { vault: [4; 32], seen: Arc::default(), ..all.clone() }, Some(&a), "POST", SUBMIT_PATH, now).contains("signature"));
        // Another body's digest under the same signature.
        let other = a.replace(&*blake3::hash(b"proof").to_hex(), &blake3::hash(b"other").to_hex());
        assert!(no(&all, Some(&other), "POST", SUBMIT_PATH, now).contains("signature"));
        assert!(no(&all, None, "POST", SUBMIT_PATH, now).contains("signs"));
        assert!(Outsiders::of(vault, &["not a key".into()]).is_err());
        // One that nobody named has a number of its own, the same each time, and still signs for itself.
        let open = Outsiders { keys: vec![[9; 32]], strangers: Arc::default(), seen: Arc::default(), ..all.clone() };
        let stranger = open.asker_at(Some(&a), "POST", SUBMIT_PATH, now).unwrap();
        let b = sign_at(&SigningKey::from_bytes(&[8; 32]), &vault, "POST", SUBMIT_PATH, b"proof", now);
        let next = open.asker_at(Some(&b), "POST", SUBMIT_PATH, now).unwrap();
        assert!(is_stranger(stranger.id) && is_stranger(next.id) && next.id != stranger.id && !is_stranger(who.id));
        assert!(no(&open, Some(&a), "POST", SUBMIT_PATH, now).contains("replayed"));
        let a_next = sign_at(&key, &vault, "POST", SUBMIT_PATH, b"proof", now + 1);
        assert_eq!(open.asker_at(Some(&a_next), "POST", SUBMIT_PATH, now + 1), Ok(stranger));
        // Each is paid at its own key.
        assert_eq!([who.id, stranger.id, next.id].map(|n| if n == who.id { all.key_of(n) } else { open.key_of(n) }), [Some(key.verifying_key().to_bytes()), Some(key.verifying_key().to_bytes()), Some(SigningKey::from_bytes(&[8; 32]).verifying_key().to_bytes())]);
        assert_eq!([0, OUTSIDE + 2, STRANGE + 2].map(|n| open.key_of(n)), [None; 3]);
        assert!(no(&open, Some(&a_next), "GET", SUBMIT_PATH, now + 1).contains("signature"));
    }

    /// Reconstruct the same L1 proof under a second signed request after
    /// losing the sequencer's in-memory proofs. Both submissions use the real
    /// prover, whose conversion to L1 words runs the native verifier.
    #[test]
    fn only_the_first_signed_submission_earns_the_range() {
        use crate::core::Task;
        use crate::prover_market::Event;
        use crate::till::Till;

        let dir = tempfile::tempdir().unwrap();
        let vault = [3; 32];
        let open = Outsiders::of(vault, &[]).unwrap();
        let keys = [7, 8].map(|n| SigningKey::from_bytes(&[n; 32]));
        let tape = ROOMS.iter().find(|r| r.0 == "small").unwrap().1.full().unwrap().proving_tape();
        let job = ProverJob::L1TransparentSpan {
            job_id: 1, first_seq: 0, last_seq: 0, room_name: "small".into(),
            tape_wire_hex: hex::encode(crate::wire::encode_proving_tape(&tape)),
        };
        for key in &keys {
            let id = open.strangers.lock().unwrap().number(key.verifying_key().to_bytes());
            let output = execute_prover_job(&job, BinZkProfile::Everyday80, id, false).unwrap();
            let body = serde_json::to_vec(&output).unwrap();
            let sig = sign_at(key, &vault, "POST", SUBMIT_PATH, &body, 100);
            let asker = open.asker_at(Some(&sig), "POST", SUBMIT_PATH, 100).unwrap();
            assert!(asker.sent(&body));
            let ProverOutput::L1TransparentSpan { first_seq, last_seq, prover_id, .. } = output else { unreachable!() };
            assert_eq!((first_seq, last_seq, prover_id), (0, 0, asker.id));
            // Eviction during verification must not lose the authenticated key.
            open.strangers.lock().unwrap().of.clear();
            let till = Till::open(dir.path()).unwrap();
            let (writer, _wake) = till.recorder(37);
            writer.record(Event::Proved { by: asker.id, task: Task::Alone(first_seq) }, Some(asker)).unwrap();
        }
        let mut till = Till::open(dir.path()).unwrap();
        till.hears(Event::Settled { next: 1 }, 37).unwrap();
        assert_eq!(keys.map(|k| till.owes(&k.verifying_key().to_bytes())), [37, 0]);
    }

    #[test]
    fn a_crowd_of_strangers_is_forgotten_from_its_oldest() {
        let mut s = Strangers::default();
        let key = |n: u32| std::array::from_fn(|i| if i < 4 { n.to_le_bytes()[i] } else { 0 });
        let numbers: std::collections::BTreeSet<u32> = (0..3 * MOST_STRANGERS as u32).map(|n| s.number(key(n))).collect();
        assert_eq!(numbers.len(), 3 * MOST_STRANGERS, "no number twice");
        assert!(s.of.len() <= MOST_STRANGERS && s.number(key(3 * MOST_STRANGERS as u32 - 1)) == *numbers.last().unwrap());
        assert!(!numbers.contains(&s.number(key(0))));
    }
}
