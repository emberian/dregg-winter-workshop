// SPDX-License-Identifier: AGPL-3.0-or-later
//! The issuer of this network's credentials, for tests, and what a node answers under `/credentials`. The doors themselves are the ledger's ([`crate::doors`]).
//!
//! **The issuer** is a part of one node that makes batches. It has one era a day, enrolls anybody under any attributes, and has room for [`MOST_PEOPLE`]. A real issuer would check a
//! document once and enroll nobody twice. Its list goes into the ledger by its signed word ([`Word`]), after each enrollment and each day, so every node has the list, and a holder
//! finds its own path in it and asks for nothing that is its own. It is given a hash of a holder's blinding factor, and cannot tell whose a tag is (Lean `unlinkable_by_issuer`).
//!
//! **The faucet** is another process ([`crate::faucet`]) with the key that pays. A claim is an action of the ledger, which takes it once for each credential and day and writes down whom
//! the faucet owes. The faucet is then told the tag, reads in the ledger whom to pay, and pays each tag once. A payment that failed is asked for again by the same claim.
//!
//! **What is kept** is a journal in [`CredentialsConfig::dir`], a line for each thing that happened, durable before anybody is told of it. The operator's commands are lines of a file
//! beside it.

use std::fs::{File, OpenOptions};
use std::io::{Read as _, Write as _};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use clap::Subcommand;
use dsig_solana_wire::ledger_run::{next_first, place_of};
use panzk_zkvm::solana_squared::credentials::{Admission, Issuer, Refused, scope_id};
use panzk_zkvm::solana_squared::shielded_note::words;
use panzk_zkvm::solana_squared::step::claims::Claim as StepClaim;
use panzk_zkvm::solana_squared::step::closing::credential_door;
use panzk_zkvm::solana_squared::step::{self, CHOICES, Moves, Root, due};
use panzk_zkvm::tab::PqVerifierKey;
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::book::{address_of, unhex};
use crate::claims;
use crate::markets::MarketAct;
use crate::config::{NetworkManifest, RoleConfig, decode_hex_exact, load_secret_32, write_secret_0600};
use crate::doors::{Attributes, DoorAct, ISSUER_FRESH, ISSUER_POP_LEAF, IssuerWordAuth, MOST_BAD, MOST_PEOPLE, SCHEMA, Told, ToldBound, Word, issuer_step_keys};
use crate::net::Num;
use crate::wire::MempoolAction;

type Hash = [u8; 32];

pub use panzk_zkvm::solana_squared::credentials::{claim_subject, vote_subject};

const DAY: u64 = 86_400;
/// How long the faucet may take to say what it offers, and to pay.
const OFFERS: Duration = Duration::from_secs(2);
const PAYS: Duration = Duration::from_secs(280);

/// `[credentials]` in the configuration of the node that has the issuer.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CredentialsConfig {
    /// The issuer's seed, of the key that the network's manifest names (`solana-squared credentials issuer-key`).
    pub issuer_key_file: PathBuf,
    /// Where the journal and the operator's commands are.
    pub dir: PathBuf,
    /// The faucet's process, as `http://<host>:<port>`.
    #[serde(default)]
    pub faucet: Option<String>,
}

// --- The journal ---

/// Something that happened, a line of JSON each.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "is", rename_all = "snake_case")]
enum Entry {
    Enrolled { attrs: Attributes, hold: Hash },
    Revoked { slot: u64 },
}

/// A file that lines are added to. A line counts once it is whole, so one that a stop cut short did not happen.
struct Journal {
    file: File,
    len: u64,
    /// Why nothing more is written.
    broken: Option<String>,
}

impl Journal {
    fn open(path: &Path) -> Result<(Self, Vec<Entry>), String> {
        let bad = |e: std::io::Error| format!("{}: {e}", path.display());
        let mut open = OpenOptions::new();
        open.create(true).read(true).append(true);
        #[cfg(unix)]
        std::os::unix::fs::OpenOptionsExt::mode(&mut open, 0o600);
        let mut file = open.open(path).map_err(bad)?;
        file.try_lock().map_err(|_| format!("{}: another process has it", path.display()))?;
        let mut text = Vec::new();
        file.read_to_end(&mut text).map_err(bad)?;
        text.truncate(text.iter().rposition(|b| *b == b'\n').map_or(0, |i| i + 1));
        file.set_len(text.len() as u64).and_then(|()| file.sync_all()).map_err(bad)?;
        // A file whose name is not durable is not there after a power cut.
        if let Some(dir) = path.parent() {
            File::open(dir).and_then(|d| d.sync_all()).map_err(bad)?;
        }
        let read = |(i, l): (usize, &[u8])| serde_json::from_slice(l).map_err(|e| format!("{}, line {}: {e}", path.display(), i + 1));
        let entries = text.split(|b| *b == b'\n').filter(|l| !l.is_empty()).enumerate().map(read).collect::<Result<_, _>>()?;
        Ok((Journal { file, len: text.len() as u64, broken: None }, entries))
    }

    /// Write `e` down. On an error it did not happen.
    fn add(&mut self, e: &Entry) -> Result<(), String> {
        if let Some(why) = &self.broken {
            return Err(why.clone());
        }
        let mut line = serde_json::to_vec(e).map_err(|e| e.to_string())?;
        line.push(b'\n');
        if let Err(e) = self.file.write_all(&line).and_then(|()| self.file.sync_data()) {
            let why = format!("the journal of credentials cannot be written: {e}");
            // What was written of the line may not stay before the next one.
            if self.file.set_len(self.len).and_then(|()| self.file.sync_data()).is_err() {
                self.broken = Some(why.clone());
            }
            return Err(why);
        }
        self.len += line.len() as u64;
        Ok(())
    }
}

// --- The issuer ---

/// Persisted in-flight signed `credential_word` action for one one-time `issuer_nonce`.
/// Retries at the same `issuer_nonce` reuse this exact signed action so a one-time leaf
/// never signs two distinct digests even if enrollments arrive or slots advance mid-flight.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct PendingWord {
    issuer_nonce: u64,
    door_era: u64,
    door_cred_root: Hash,
    door_faucet_scope: Hash,
    word_hex: String,
    issuer_auth: IssuerWordAuth,
}

/// The issuer as its node keeps it. `day` is the Unix day, which is the issuer's era.
pub struct Office {
    issuer: Issuer,
    /// Raw 32-byte issuer seed, used to sign on-ledger `issuer_acct` one-time legs for `credential_word`.
    secret: [u8; 32],
    /// What each of its people gave of the blinding factor.
    holds: Vec<Hash>,
    /// The places of notes that the operator holds bad.
    bad: Vec<u64>,
    journal: Journal,
    /// The operator's commands, and how many of them were carried out.
    orders: PathBuf,
    done: usize,
    /// Durable path holding the last unsigned-off bound word at the current `issuer_nonce`.
    pending_path: PathBuf,
    pending_word: Option<PendingWord>,
}

impl Office {
    pub fn open(c: &CredentialsConfig, day: u64) -> Result<Self, String> {
        std::fs::create_dir_all(&c.dir).map_err(|e| format!("{}: {e}", c.dir.display()))?;
        let (journal, entries) = Journal::open(&c.dir.join("journal"))?;
        let secret = load_secret_32(&c.issuer_key_file)?;
        let issuer = Issuer::new(secret, SCHEMA, day)?;
        let pending_path = c.dir.join("pending-word.json");
        let pending_word = match std::fs::read(&pending_path) {
            Ok(bytes) => Some(serde_json::from_slice(&bytes).map_err(|e| format!("{}: {e}", pending_path.display()))?),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
            Err(e) => return Err(format!("{}: {e}", pending_path.display())),
        };
        let mut o = Office {
            issuer,
            secret,
            holds: vec![],
            bad: vec![],
            journal,
            orders: c.dir.join("operator"),
            done: 0,
            pending_path,
            pending_word,
        };
        for e in entries {
            match e {
                Entry::Enrolled { attrs, hold } => {
                    o.issuer.enroll(attrs, hold)?;
                    o.holds.push(hold);
                }
                Entry::Revoked { slot } => o.issuer.revoke(slot)?,
            }
        }
        o.obey()?;
        Ok(o)
    }

    pub fn key(&self) -> Vec<u8> {
        let PqVerifierKey::MlDsa44 { public_key } = self.issuer.key() else { unreachable!("an issuer signs with ML-DSA-44") };
        public_key
    }

    /// Carry out what the operator's file has that was not carried out.
    fn obey(&mut self) -> Result<(), String> {
        let text = match std::fs::read_to_string(&self.orders) {
            Ok(t) => t,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
            Err(e) => return Err(format!("{}: {e}", self.orders.display())),
        };
        for line in text.split_inclusive('\n').filter(|l| l.ends_with('\n')).skip(self.done) {
            match line.trim().split_once(' ').and_then(|(what, n)| Some((what, n.parse::<u64>().ok()?))) {
                Some(("bad", place)) if self.bad.contains(&place) => {}
                Some(("bad", place)) if place < 1 << 32 && self.bad.len() < MOST_BAD => self.bad.push(place),
                Some(("bad", place)) => eprintln!("the bad set has no room for the place {place}"),
                // After a restart its file has what the journal has.
                Some(("revoke", slot)) => match self.issuer.leaves().get(slot as usize) {
                    Some(l) if *l != crate::doors::NOBODY => {
                        self.journal.add(&Entry::Revoked { slot })?;
                        self.issuer.revoke(slot)?;
                    }
                    Some(_) => {}
                    None => eprintln!("the operator revokes no credential: {slot}"),
                },
                _ => eprintln!("{}: {:?} is no command", self.orders.display(), line.trim()),
            }
            self.done += 1;
        }
        Ok(())
    }

    pub fn enroll(&mut self, attrs: Attributes, hold: Hash) -> Result<u64, String> {
        if self.holds.contains(&hold) {
            return Err("this blinding factor is enrolled: take a fresh one".into());
        }
        if self.holds.len() >= MOST_PEOPLE {
            return Err(format!("the issuer has enrolled the {MOST_PEOPLE} that its tree has room for"));
        }
        self.journal.add(&Entry::Enrolled { attrs, hold })?;
        self.holds.push(hold);
        self.issuer.enroll(attrs, hold)
    }

    /// What the issuer has to say on `day` to the ledger `inst`, which has `at` of it. A clock that was set back does not bring an era back.
    pub fn next(&mut self, at: &Told, inst: &Root, day: u64) -> Result<Option<Word>, String> {
        self.obey()?;
        let day = day.max(at.era);
        if day > self.issuer.era() {
            self.issuer.advance(day)?;
        }
        let list = self.issuer.leaves();
        Word::next(&mut self.issuer, at, inst, &list, &self.bad)
    }

    /// Sign the co-signed `issuer_acct` one-time step leg for `credential_word` when `at.bound` is present.
    pub fn sign_word_auth(&self, tb: &ToldBound, inst: &Root, new_era: u64, new_root: &Hash) -> Result<IssuerWordAuth, String> {
        let new_faucet_scope = scope_id(&tb.faucet_venue, b"faucet", new_era);
        let door_acct = words(&tb.door_account);
        let issuer_acct = words(&tb.issuer_account);
        let salt = credential_door::word_salt(
            door_acct,
            tb.door_era,
            new_era,
            words(&tb.door_cred_root),
            words(&tb.door_faucet_scope),
            words(new_root),
            words(&new_faucet_scope),
        );
        let tx = credential_door::word_tx(door_acct, issuer_acct, salt);
        let cur_vk = words(&tb.issuer_vk);
        let now = (0..CHOICES)
            .map(|c| issuer_step_keys(&self.secret, tb.issuer_nonce, c))
            .find(|k| k.vk() == cur_vk)
            .ok_or("issuer step account is not under a key of this issuer")?;
        // Long validity window (far < 2^53 in `leg_how`) so a persisted pending Word
        // cannot expire before landing across stalls or restarts; replay is prevented
        // by `issuer_acct`'s one-time nonce advancing on commit.
        let until = tb.slot.saturating_add(1_000_000);
        let (signer, auth_nonce, next_vk_hex, change_sig_hex) = if due(tb.issuer_nonce) {
            let next_nonce = next_first(tb.issuer_nonce).ok_or("issuer step account generation exhausted")?;
            let next_key = issuer_step_keys(&self.secret, next_nonce, 0);
            let next_vk = next_key.vk();
            let change_sig = now
                .changes(&issuer_acct, &next_vk, tb.issuer_nonce, inst)
                .ok_or("issuer step account has no change of key left")?;
            (
                next_key,
                next_nonce,
                Some(hex::encode(address_of(&next_vk))),
                Some(hex::encode(change_sig.to_bytes())),
            )
        } else {
            (now, tb.issuer_nonce, None, None)
        };
        if place_of(auth_nonce) >= ISSUER_POP_LEAF {
            return Err("issuer step account leaf reserved for genesis proof-of-possession".into());
        }
        let leg = StepClaim::Leg {
            tx,
            key: issuer_acct,
            commitment: ISSUER_FRESH,
            moves: Moves::lamports(0),
            before: ISSUER_FRESH,
            vk: signer.vk(),
            nonce: auth_nonce,
            slot: until,
        };
        let digest = leg.digest(inst).ok_or("issuer word leg digest")?;
        let sig = signer.sign(auth_nonce, &digest).ok_or("issuer step account signature exhausted")?;
        Ok(IssuerWordAuth { until, signature_hex: hex::encode(sig.to_bytes()), next_vk_hex, change_sig_hex })
    }

    fn save_pending(&mut self, pending: Option<PendingWord>) -> Result<(), String> {
        match &pending {
            Some(p) => {
                let bytes = serde_json::to_vec(p).map_err(|e| e.to_string())?;
                let tmp = self.pending_path.with_extension("json.tmp");
                let mut f = OpenOptions::new().create(true).write(true).truncate(true).open(&tmp)
                    .map_err(|e| format!("{}: {e}", tmp.display()))?;
                f.write_all(&bytes).and_then(|()| f.sync_all()).map_err(|e| format!("{}: {e}", tmp.display()))?;
                std::fs::rename(&tmp, &self.pending_path).map_err(|e| format!("{}: {e}", self.pending_path.display()))?;
                if let Some(dir) = self.pending_path.parent() {
                    let _ = File::open(dir).and_then(|d| d.sync_all());
                }
            }
            None => match std::fs::remove_file(&self.pending_path) {
                Ok(()) => {}
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                Err(e) => return Err(format!("{}: {e}", self.pending_path.display())),
            },
        }
        self.pending_word = pending;
        Ok(())
    }

    /// Build a complete `DoorAct::Word` (including `issuer_auth` on bound L1-proved doors).
    /// On a bound door, retries at the same `issuer_nonce` reuse the persisted signed `Word`
    /// so no one-time leaf ever signs two distinct digests.
    pub fn next_act(&mut self, at: &Told, inst: &Root, day: u64) -> Result<Option<DoorAct>, String> {
        if let Some(tb) = &at.bound {
            if let Some(p) = self.pending_word.clone() {
                if tb.issuer_nonce > p.issuer_nonce {
                    self.save_pending(None)?;
                } else if tb.issuer_nonce == p.issuer_nonce {
                    if (p.door_era, p.door_cred_root, p.door_faucet_scope)
                        == (tb.door_era, tb.door_cred_root, tb.door_faucet_scope)
                    {
                        return Ok(Some(DoorAct::Word {
                            word_hex: p.word_hex,
                            issuer_auth: Some(p.issuer_auth),
                        }));
                    }
                    return Err("bound door state moved without advancing issuer_nonce; refusing to re-sign one-time leaf".into());
                } else {
                    return Err("ledger issuer_nonce is behind persisted pending word; refusing to re-sign one-time leaf".into());
                }
            }
        }
        let Some(w) = self.next(at, inst, day)? else {
            return Ok(None);
        };
        let word_hex = hex::encode(w.to_bytes());
        let issuer_auth = match &at.bound {
            Some(tb) => {
                let auth = self.sign_word_auth(tb, inst, w.era, &w.root)?;
                self.save_pending(Some(PendingWord {
                    issuer_nonce: tb.issuer_nonce,
                    door_era: tb.door_era,
                    door_cred_root: tb.door_cred_root,
                    door_faucet_scope: tb.door_faucet_scope,
                    word_hex: word_hex.clone(),
                    issuer_auth: auth.clone(),
                }))?;
                Some(auth)
            }
            None => None,
        };
        Ok(Some(DoorAct::Word { word_hex, issuer_auth }))
    }
}

// --- Its HTTP ---

pub(crate) fn today() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |d| d.as_secs() / DAY)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct EnrollRequest {
    attrs: [Num; 6],
    /// `uniform_blind_vc::vc_hold` of the blinding factor, which stays with its holder.
    hold: String,
}

/// A claim, as the browser sends it.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ClaimRequest {
    kind: String,
    window: Num,
    to: String,
    admission: String,
}

/// What the faucet is told: a tag that the ledger owes a payment.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Owed {
    pub tag: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct VoteRequest {
    poll: Num,
    choice: Num,
    admission: String,
}

fn read<T: DeserializeOwned>(b: &[u8]) -> Result<T, String> {
    serde_json::from_slice(b).map_err(|e| format!("the request: {e}"))
}

/// The vote that `POST /credentials/vote` asks for.
pub(crate) fn vote(b: &[u8]) -> Result<MempoolAction, String> {
    let r: VoteRequest = read(b)?;
    Ok(MempoolAction::Door { act: DoorAct::Vote { poll: r.poll.0, choice: r.choice.0, admission_hex: r.admission } })
}

/// A claim, with its tag and whom it names.
pub(crate) struct Claim {
    pub action: MempoolAction,
    pub tag: String,
    pub to: String,
}

pub(crate) fn claim(b: &[u8]) -> Result<Claim, String> {
    let r: ClaimRequest = read(b)?;
    if r.kind != "faucet" {
        return Err("nothing is paid for such a claim here".into());
    }
    let a = Admission::from_bytes(&unhex("admission", &r.admission)?).ok_or("not an admission")?;
    let to = hex::encode(decode_hex_exact::<32>("to", &r.to)?);
    let act = DoorAct::Claim { window: r.window.0, to_hex: to.clone(), admission_hex: r.admission };
    Ok(Claim { action: MempoolAction::Door { act }, tag: hex::encode(a.presentation.outputs().0), to })
}

/// Whether the ledger refused a claim because its credential has acted.
pub(crate) fn acted(why: &str) -> bool {
    why == Refused::AlreadyActed.to_string()
}

/// The issuer behind a node's HTTP, and the way to the faucet.
pub struct Desk {
    office: Arc<Mutex<Office>>,
    /// One word at a time: the next one is said when the ledger has the last.
    pub(crate) speaks: tokio::sync::Mutex<()>,
    inst: Root,
    faucet: Option<String>,
    http: reqwest::Client,
}

impl Desk {
    pub fn open(c: &CredentialsConfig, m: &NetworkManifest, http: reqwest::Client) -> Result<Arc<Self>, String> {
        let of = m.genesis_credentials.as_ref().ok_or("credentials: the network's manifest names no issuer (genesis_credentials)")?;
        let office = Office::open(c, today())?;
        if !hex::encode(office.key()).eq_ignore_ascii_case(of.issuer_pubkey_hex.trim()) {
            return Err(format!("{}: another key than the issuer's in the network's manifest", c.issuer_key_file.display()));
        }
        let faucet = c.faucet.as_ref().map(|u| u.trim_end_matches('/').to_string());
        Ok(Arc::new(Desk { office: Arc::new(Mutex::new(office)), speaks: Default::default(), inst: m.step_chain()?.instance(), faucet, http }))
    }

    /// What touches the journal is not done where connections are served.
    async fn with<T: Send + 'static>(&self, f: impl FnOnce(&mut Office) -> Result<T, String> + Send + 'static) -> Result<T, String> {
        let of = self.office.clone();
        tokio::task::spawn_blocking(move || f(&mut of.lock().unwrap_or_else(|e| e.into_inner()))).await.unwrap_or_else(|e| Err(format!("credentials: {e}")))
    }

    /// Enroll whom `POST /credentials/enroll` names: the place in the list, which the ledger has after the issuer's next word.
    pub(crate) async fn enroll(&self, body: Vec<u8>) -> Result<u64, String> {
        self.with(move |o| {
            let r: EnrollRequest = read(&body)?;
            o.enroll(r.attrs.map(|n| n.0), decode_hex_exact("hold", &r.hold)?)
        })
        .await
    }

    /// What the issuer has to say to a ledger that has `at` of it.
    pub(crate) async fn next(&self, at: Told) -> Result<Option<MempoolAction>, String> {
        let inst = self.inst;
        let act = self.with(move |o| o.next_act(&at, &inst, today())).await?;
        Ok(act.map(|act| MempoolAction::Door { act }))
    }

    /// Whether there is a faucet for claims.
    pub(crate) fn pays_claims(&self) -> bool {
        self.faucet.is_some()
    }

    /// What the faucet pays an account at once, if it answers.
    pub(crate) async fn pays(&self) -> Value {
        let ask = async {
            let r = self.http.get(format!("{}/faucet", self.faucet.as_ref()?)).timeout(OFFERS).send().await.ok()?;
            serde_json::from_slice::<Value>(&r.bytes().await.ok()?).ok()?.pointer("/ok/lamports").cloned()
        };
        ask.await.unwrap_or(Value::Null)
    }

    /// Have the faucet pay what the ledger owes under `tag`.
    pub(crate) async fn pay(&self, tag: String) -> Result<Value, String> {
        let faucet = self.faucet.as_ref().ok_or("nothing is paid for claims here")?;
        let body = serde_json::to_vec(&Owed { tag }).map_err(|e| e.to_string())?;
        let sent = self.http.post(format!("{faucet}/credentials/claim")).timeout(PAYS).header("content-type", "application/json").body(body).send().await;
        let told = sent.map_err(|_| "the faucet does not answer: claim again")?.bytes().await.map_err(|_| "the faucet's answer broke off")?;
        let mut told: Value = serde_json::from_slice(&told).map_err(|_| "the faucet's answer is none")?;
        match told["error"].as_str() {
            Some(e) => Err(e.into()),
            None => Ok(told.get_mut("ok").map(Value::take).unwrap_or_default()),
        }
    }
}

/// The body of an action without its `admission`, and that.
fn split(body: &[u8]) -> (Vec<u8>, Option<String>) {
    const FIELD: &[u8] = b"\"admission\"";
    if body.windows(FIELD.len()).any(|w| w == FIELD)
        && let Ok(Value::Object(mut o)) = serde_json::from_slice::<Value>(body)
        && let Some(a) = o.remove("admission").filter(|a| !a.is_null())
    {
        // One that is no text is none that verifies, and it is not taken for none.
        return (Value::Object(o).to_string().into_bytes(), Some(a.as_str().unwrap_or_default().into()));
    }
    (body.to_vec(), None)
}

/// The action that `read` makes of a request to spend a note, with the `admission` that is a field beside its others.
pub(crate) fn admitted(body: &[u8], read: impl FnOnce(&[u8]) -> Result<MempoolAction, String>) -> Result<MempoolAction, String> {
    let (plain, admission) = split(body);
    let mut action = read(&plain)?;
    if let Some(a) = admission {
        with_admission(&mut action, a);
    }
    Ok(action)
}

/// Put the admission that came beside `a` into it. An action that no gate looks at drops it.
pub(crate) fn with_admission(a: &mut MempoolAction, admission: String) {
    match a {
        MempoolAction::FlowCurveOrder { admission_hex, .. }
        | MempoolAction::ShieldedRenew { admission_hex, .. }
        | MempoolAction::ShieldedExit { admission_hex, .. }
        | MempoolAction::ShieldedTokensOut { admission_hex, .. }
        | MempoolAction::ShieldedConsolidate { admission_hex, .. } => {
            *admission_hex = Some(admission);
        }
        MempoolAction::Market { act: MarketAct::Basket { note: Some(n), .. } }
        | MempoolAction::Market {
            act: MarketAct::Claims {
                of: claims::Act::Split { payer: claims::Payer::Note(n), .. }
                    | claims::Act::Bid { payer: claims::Payer::Note(n), .. }
                    | claims::Act::DealerTrade { payer: claims::Payer::Note(n), .. },
            },
        } => {
            n.admission_hex = Some(admission);
        }
        _ => {}
    }
}

// --- The operator ---

#[derive(Debug, Subcommand)]
pub enum CredentialsCmd {
    /// Make the issuer's key, or read the one there is, and print what a network's manifest has of it (`genesis_credentials.issuer_pubkey_hex`).
    IssuerKey {
        #[arg(long)]
        file: PathBuf,
    },
    /// Mark the note at a place of the shielded account bad: whoever has it can show it innocent no more. The issuer says so to the ledger within seconds.
    MarkBad {
        /// The configuration of the node that has the issuer.
        #[arg(long)]
        config: PathBuf,
        #[arg(long)]
        place: u64,
    },
    /// Revoke the credential in a slot of the issuer's tree. Whoever made a proof by an earlier list makes it again.
    Revoke {
        /// The configuration of the node that has the issuer.
        #[arg(long)]
        config: PathBuf,
        #[arg(long)]
        slot: u64,
    },
}

/// Add a command to the operator's file, durably.
pub(crate) fn order(c: &CredentialsConfig, command: &str) -> Result<(), String> {
    let path = c.dir.join("operator");
    let bad = |e: std::io::Error| format!("{}: {e}", path.display());
    std::fs::create_dir_all(&c.dir).map_err(bad)?;
    let mut f = OpenOptions::new().create(true).append(true).open(&path).map_err(bad)?;
    f.write_all(format!("{command}\n").as_bytes()).and_then(|()| f.sync_all()).map_err(bad)
}

/// The issuer's public key in hex, whose seed is in `file`, or is made there.
pub(crate) fn issuer_key(file: &Path) -> Result<String, String> {
    if !file.exists() {
        write_secret_0600(file, &crate::cli::fresh_secret()?)?;
    }
    let PqVerifierKey::MlDsa44 { public_key } = Issuer::new(load_secret_32(file)?, SCHEMA, 0)?.key() else { unreachable!("an issuer signs with ML-DSA-44") };
    Ok(hex::encode(public_key))
}

/// Both the issuer's ML-DSA-44 public key hex and its dedicated on-ledger step account `(account, first_keys)`.
pub(crate) fn issuer_keys(file: &Path) -> Result<(String, Root, step::Keys), String> {
    let pk_hex = issuer_key(file)?;
    let secret = load_secret_32(file)?;
    let (acct, first) = crate::doors::issuer_account(&secret);
    Ok((pk_hex, acct, first))
}

pub fn run(cmd: CredentialsCmd) -> Result<(), String> {
    let of = |config: &Path| RoleConfig::load(config)?.credentials.ok_or_else(|| format!("{}: no [credentials]", config.display()));
    match cmd {
        CredentialsCmd::IssuerKey { file } => {
            println!("{}", issuer_key(&file)?);
            Ok(())
        }
        CredentialsCmd::MarkBad { config, place } => {
            if NetworkManifest::load(RoleConfig::load(&config)?.network_manifest)?.genesis_credentials.is_none_or(|c| !c.gated_pool) {
                return Err("no pool is gated here".into());
            }
            order(&of(&config)?, &format!("bad {place}"))
        }
        CredentialsCmd::Revoke { config, slot } => order(&of(&config)?, &format!("revoke {slot}")),
    }
}

#[cfg(test)]
#[path = "credentials_tests.rs"]
mod tests;
