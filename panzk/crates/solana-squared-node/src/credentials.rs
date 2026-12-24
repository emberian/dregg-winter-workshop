// SPDX-License-Identifier: AGPL-3.0-or-later
//! Credentials at this network's doors ([`panzk_zkvm::solana_squared::credentials`]), as the sequencer keeps them: an issuer that enrolls whoever asks, for tests;
//! a faucet that pays each credential once a day, whatever address it names; a poll with one vote a credential; and a door before the shielded pool.
//!
//! **The issuer** has one era a day. Its tree is published in full, so a holder finds its own path in it and asks for nothing that is its own. A real issuer
//! would check a document once and enroll nobody twice; this one enrolls anybody under any attributes, and has room for [`MOST_PEOPLE`].
//!
//! **The faucet** is another process ([`crate::faucet`]) with the key that pays. It is passed the claim, asks back at `/credentials/check` whether it is good,
//! and writes the credential's tag down before it pays. What is kept of it here is only for the count, and to refuse early.
//!
//! **The gated pool.** With [`CredentialsConfig::gated_pool`] the sequencer takes an intent of a swap only with an admission: a credential, and a proof that the note
//! that is spent is in the clean set and not in the bad one. **This check is the sequencer's alone, made before it takes the intent into a batch. Whoever
//! receives the ledger, the committee and L1 among them, checks the batch as any other and does not check admissions again.** The clean set has every note of the account at its
//! place, but for those that a renewal or an exit without an admission made. So it has what is shielded, what the public pool pays a private child's owners, and what
//! admitted spends make; and of the notes from before the door was put up, all. An operator marks a place bad with `solana-squared credentials mark-bad`.
//!
//! **What is kept** is a journal in [`CredentialsConfig::dir`], a line for each thing that happened, durable before anybody is told of it. The trees, the book and the
//! tally are made from it at the start, and the association sets from the ledger's notes. The operator's commands are lines of a file beside it.

use std::collections::{HashMap, VecDeque};
use std::fs::{File, OpenOptions};
use std::io::{Read as _, Write as _};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use clap::Subcommand;
use dsig_binfield::BinZkProfile;
use dsig_field::keccak::digest50_framed;
use hyper::{Method, StatusCode};
use panzk_zkvm::pool5_joinsplit_poi::{BadDepositGapTree, CleanAssociationTree};
use panzk_zkvm::solana_squared::credentials::{
    Admission, CredentialPolicy, Issuer, Refused, ScopedActionBook, Sets, Standing, admit_spend, claim, door_scope, scope_id,
};
use panzk_zkvm::solana_squared::shielded_amm::{Frontier, Spend};
use panzk_zkvm::solana_squared::shielded_note;
use panzk_zkvm::solana_squared::step::Root;
use panzk_zkvm::tab::{PqSignature, PqVerifierKey};
use panzk_zkvm::uniform_blind_vc::{IssuerEraHeartbeat, IssuerRootAttestation, UNIFORM_CRED_DEPTH, UNIFORM_VC_ATTRS, issuer_pk_digest, vc_attr_leaf};
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::book::{PoolEnv, unhex};
use crate::config::{NetworkManifest, RoleConfig, decode_hex_exact, load_secret_32, write_secret_0600};
use crate::net::{Num, Reply, refuse, reply};
use crate::wire::MempoolAction;

type Hash = [u8; 32];

/// The schema of the demo issuer: age, region (ISO 3166-1), whether a person, whether accredited, the day of issue, and a serial number.
pub const SCHEMA: u64 = 0x5351_4944_0000_0001;
/// The leaves of the issuer's tree.
pub const MOST_PEOPLE: usize = 1 << (2 * UNIFORM_CRED_DEPTH);
/// The depth of the association sets, each of which has room for 4,096.
pub const SETS_DEPTH: usize = 6;
/// The issuer's words of an era that a presentation may be against: each enrollment makes a new tree.
const WORDS: usize = 256;
/// Roots of the clean set that an admission may be by. The set only grows, so an earlier root is of fewer notes.
const ROOTS: usize = 64;
const PROFILE: BinZkProfile = BinZkProfile::Everyday80;
const DAY: u64 = 86_400;
/// How long the faucet may take to say what it offers, and to pay.
const OFFERS: Duration = Duration::from_secs(2);
const PAYS: Duration = Duration::from_secs(280);
/// The largest claim that is passed on to the faucet.
pub(crate) const CLAIM_BYTES: usize = 1 << 20;

/// `[credentials]` of the sequencer's configuration.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CredentialsConfig {
    /// The issuer's seed (`solana-squared credentials issuer-key`).
    pub issuer_key_file: PathBuf,
    /// Where the journal and the operator's commands are.
    pub dir: PathBuf,
    /// The faucet's process, as `http://<host>:<port>`.
    #[serde(default)]
    pub faucet: Option<String>,
    /// Whether the shielded pool takes a trade only with an admission.
    #[serde(default)]
    pub gated_pool: bool,
    /// The region whose adults may trade in the gated pool.
    #[serde(default = "default_region")]
    pub region: u64,
    #[serde(default)]
    pub poll: PollConfig,
}

fn default_region() -> u64 {
    756
}

/// One question. Another question has another `id`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PollConfig {
    pub id: u64,
    pub question: String,
    pub options: Vec<String>,
}

impl Default for PollConfig {
    fn default() -> Self {
        PollConfig { id: 1, question: "Which should this network add next?".into(), options: vec!["A second pool".into(), "Another token".into()] }
    }
}

// --- The journal ---

/// Something that happened, a line of JSON each.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "is", rename_all = "snake_case")]
enum Entry {
    Enrolled { attrs: [u64; UNIFORM_VC_ATTRS], blind: [u64; 3] },
    Revoked { era: u64, slot: u64 },
    /// The faucet paid the credential with this tag.
    Paid { day: u64, tag: String },
    Voted { poll: u64, choice: usize, tag: String },
    /// Notes that a spend without an admission makes, if the ledger takes it: from the place `from` on, they are not clean.
    Apart { from: u64, notes: Vec<String> },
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

// --- The state ---

/// The ledger that the doors are of: its instance, and its shielded account if it has one.
#[derive(Clone, Copy, Debug)]
pub struct Ledger {
    pub inst: Root,
    pub notes: Option<Root>,
}

struct Person {
    attrs: [u64; UNIFORM_VC_ATTRS],
    blind: [u64; 3],
    /// The era in which it was revoked. The tree of that era still has it, and no later one.
    gone: Option<u64>,
}

/// The door before the shielded pool.
struct Gate {
    policy: CredentialPolicy,
    /// The shielded account's.
    scope: Hash,
    clean: CleanAssociationTree,
    bad: BadDepositGapTree,
    clean_list: Vec<(u64, Hash)>,
    bad_list: Vec<u64>,
    roots: VecDeque<Hash>,
    /// Notes that are not clean at a place from this one on.
    apart: HashMap<Hash, u64>,
    /// The account's tree, of the notes read so far.
    tree: Frontier,
    read: u64,
}

impl Gate {
    fn new(policy: CredentialPolicy, scope: Hash) -> Result<Self, String> {
        let (clean, bad) = (CleanAssociationTree::new(SETS_DEPTH).map_err(why)?, BadDepositGapTree::new(SETS_DEPTH).map_err(why)?);
        let roots = [clean.root()].into();
        Ok(Gate { policy, scope, clean, bad, clean_list: vec![], bad_list: vec![], roots, apart: HashMap::new(), tree: Frontier::default(), read: 0 })
    }

    fn take(&mut self, cm: Hash) -> Result<(), String> {
        let at = self.read;
        self.tree.push(&cm).ok_or("the account's tree has no room for its note")?;
        self.read += 1;
        if self.apart.get(&cm).is_some_and(|from| at >= *from) {
            return Ok(());
        }
        match self.clean.insert_clean(at, cm) {
            Ok(_) => {
                self.clean_list.push((at, cm));
                self.roots.push_back(self.clean.root());
                if self.roots.len() > ROOTS {
                    self.roots.pop_front();
                }
            }
            // Its owner cannot trade behind the door, and everybody else can.
            Err(e) => eprintln!("the note at {at} is not in the clean set: {e:?}"),
        }
        Ok(())
    }
}

fn why<E: std::fmt::Debug>(e: E) -> String {
    format!("{e:?}")
}

fn subject(label: &[u8], parts: &[&[u8]]) -> Hash {
    digest50_framed(label, parts)[..32].try_into().expect("32 bytes")
}

/// The spend of a shielded note that `action` has, and whether it is a trade in the pool. An order of the hall that a note pays for takes lamports out of
/// the pool as an exit does, and leaves change there.
fn spend_of(action: &MempoolAction) -> Option<(&str, bool)> {
    match action {
        MempoolAction::ShieldedSwap { spend_wire_hex, .. } => Some((spend_wire_hex, true)),
        MempoolAction::ShieldedRenew { spend_wire_hex, .. } | MempoolAction::ShieldedExit { spend_wire_hex, .. } => Some((spend_wire_hex, false)),
        MempoolAction::Market { act: crate::markets::MarketAct::Basket { note: Some(n), .. } } => Some((&n.spend_wire_hex, false)),
        _ => None,
    }
}

/// What a claim's proof is for: the kind, the window and whom it pays.
pub fn claim_subject(kind: &[u8], window: u64, to: &Hash) -> Hash {
    subject(b"solana-squared.credential-claim/v1", &[kind, &window.to_le_bytes(), to])
}

pub fn vote_subject(poll: u64, choice: u64) -> Hash {
    subject(b"solana-squared.credential-vote/v1", &[&poll.to_le_bytes(), &choice.to_le_bytes()])
}

fn dec(n: u64) -> Value {
    n.to_string().into()
}

fn signature_hex(s: &PqSignature) -> String {
    match s {
        PqSignature::MlDsa44(b) => hex::encode(b),
        PqSignature::WotsFanout64(_) => unreachable!("an issuer signs with ML-DSA-44"),
    }
}

/// All of it but the HTTP. `day` is the Unix day, which is the issuer's era.
pub struct Service {
    issuer: Issuer,
    key: Vec<u8>,
    people: Vec<Person>,
    attestation: IssuerRootAttestation,
    heartbeats: Vec<IssuerEraHeartbeat>,
    faucet: CredentialPolicy,
    polls: CredentialPolicy,
    poll: PollConfig,
    votes: Vec<u64>,
    book: ScopedActionBook,
    gate: Option<Gate>,
    journal: Journal,
    /// The operator's commands, and how many of them were carried out.
    orders: PathBuf,
    done: usize,
}

impl Service {
    pub fn open(c: &CredentialsConfig, of: Ledger, day: u64) -> Result<Self, String> {
        if !(2..=16).contains(&c.poll.options.len()) {
            return Err("credentials.poll: a poll has 2 to 16 options".into());
        }
        std::fs::create_dir_all(&c.dir).map_err(|e| format!("{}: {e}", c.dir.display()))?;
        let (journal, entries) = Journal::open(&c.dir.join("journal"))?;
        let revoked = entries.iter().filter_map(|e| if let Entry::Revoked { era, .. } = e { Some(*era) } else { None }).max();
        // A clock that was set back does not bring an era back.
        let day = day.max(revoked.unwrap_or(0));
        let before = day.checked_sub(1).ok_or("the clock is at 1970")?;
        let mut issuer = Issuer::new(load_secret_32(&c.issuer_key_file)?, SCHEMA, before)?;
        let PqVerifierKey::MlDsa44 { public_key: key } = issuer.key() else { return Err("an issuer signs with ML-DSA-44".into()) };
        let inst: Vec<u8> = of.inst.iter().flat_map(|w| w.to_le_bytes()).collect();
        let policy = |name: &[u8], must_show, shown, association| CredentialPolicy {
            venue: subject(b"solana-squared.credential-venue/v1", &[&inst, name]),
            issuer: issuer.key(),
            schema_id: SCHEMA,
            must_show,
            shown,
            range: (18, 150),
            association,
            profile: PROFILE,
        };
        let person = [0, 0, 1, 0, 0, 0];
        let (faucet, polls) = (policy(b"faucet", 0b100, person, None), policy(b"poll", 0b100, person, None));
        let gate = if c.gated_pool {
            let notes = of.notes.ok_or("credentials.gated_pool: this network has no shielded pool")?;
            Some(Gate::new(policy(b"pool", 0b110, [0, c.region, 1, 0, 0, 0], Some(SETS_DEPTH)), shielded_note::scope(&of.inst, &notes))?)
        } else {
            None
        };
        let attestation = issuer.word()?.0;
        let mut s = Service {
            issuer, key, people: vec![], attestation, heartbeats: vec![], faucet, polls, poll: c.poll.clone(), votes: vec![0; c.poll.options.len()],
            book: ScopedActionBook::default(), gate, journal, orders: c.dir.join("operator"), done: 0,
        };
        s.replay(entries, day)?;
        s.obey()?;
        Ok(s)
    }

    /// Make the state that the journal's entries left, in the era `day`.
    fn replay(&mut self, entries: Vec<Entry>, day: u64) -> Result<(), String> {
        let tag = |t: &str| decode_hex_exact::<32>("a tag of the journal", t);
        for e in entries {
            match e {
                Entry::Enrolled { attrs, blind } => {
                    self.issuer.enroll(attrs, blind)?;
                    self.people.push(Person { attrs, blind, gone: None });
                }
                Entry::Revoked { era, slot } => self.person(slot)?.gone = Some(era),
                Entry::Paid { day: d, tag: t } if d == day => self.book.act(&self.faucet_scope(d), &tag(&t)?).map_err(|e| e.to_string())?,
                Entry::Voted { poll, choice, tag: t } if poll == self.poll.id => {
                    *self.votes.get_mut(choice).ok_or("credentials.poll: a vote for an option that is gone: a changed poll has another id")? += 1;
                    self.book.act(&self.poll_scope(), &tag(&t)?).map_err(|e| e.to_string())?;
                }
                Entry::Paid { .. } | Entry::Voted { .. } => {}
                Entry::Apart { from, notes } => {
                    for n in notes {
                        let n = decode_hex_exact("a note of the journal", &n)?;
                        if let Some(g) = &mut self.gate {
                            g.apart.entry(n).or_insert(from);
                        }
                    }
                }
            }
        }
        let gone = |s: &Self, today: bool| -> Vec<u64> {
            (0u64..).zip(&s.people).filter(|(_, p)| p.gone.is_some_and(|era| (era >= day) == today)).map(|(i, _)| i).collect()
        };
        for slot in gone(self, false) {
            self.issuer.revoke(slot, &[])?;
        }
        self.issuer.advance(day)?;
        let scopes = self.scopes();
        for slot in gone(self, true) {
            self.issuer.revoke(slot, &scopes)?;
        }
        self.word()
    }

    fn person(&mut self, slot: u64) -> Result<&mut Person, String> {
        usize::try_from(slot).ok().and_then(|i| self.people.get_mut(i)).ok_or_else(|| format!("no credential {slot}"))
    }

    fn faucet_scope(&self, day: u64) -> Hash {
        scope_id(&self.faucet.venue, b"faucet", day)
    }

    fn poll_scope(&self) -> Hash {
        scope_id(&self.polls.venue, b"poll", self.poll.id)
    }

    /// Where a credential can still act in this era.
    fn scopes(&self) -> Vec<Hash> {
        let door = self.gate.as_ref().map(|g| door_scope(&g.policy, self.issuer.era()));
        [self.faucet_scope(self.issuer.era()), self.poll_scope()].into_iter().chain(door).collect()
    }

    /// Have the issuer's word for the tree as it is now.
    fn word(&mut self) -> Result<(), String> {
        let (attestation, heartbeat) = self.issuer.word()?;
        self.attestation = attestation;
        self.heartbeats.push(heartbeat);
        if self.heartbeats.len() > WORDS {
            self.heartbeats.remove(0);
        }
        Ok(())
    }

    /// Begin the era of `day`, if it is a later one.
    pub fn turn(&mut self, day: u64) -> Result<(), String> {
        let was = self.issuer.era();
        if day <= was {
            return Ok(());
        }
        self.issuer.advance(day)?;
        self.book.close(&self.faucet_scope(was));
        self.heartbeats.clear();
        self.word()
    }

    /// Carry out what the operator's file has that was not carried out.
    pub fn obey(&mut self) -> Result<(), String> {
        let text = match std::fs::read_to_string(&self.orders) {
            Ok(t) => t,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
            Err(e) => return Err(format!("{}: {e}", self.orders.display())),
        };
        for line in text.split_inclusive('\n').filter(|l| l.ends_with('\n')).skip(self.done) {
            match line.trim().split_once(' ').and_then(|(what, n)| Some((what, n.parse::<u64>().ok()?))) {
                Some(("bad", place)) => match &mut self.gate {
                    Some(g) => match g.bad.sanction_deposit(place) {
                        Ok(()) => g.bad_list.push(place),
                        // It says so too of a place that is marked.
                        Err(e) => eprintln!("the place {place} is not marked now: {e:?}"),
                    },
                    None => eprintln!("no pool is gated here: the place {place} is not marked"),
                },
                // After a restart its file has what the journal has.
                Some(("revoke", slot)) => match self.person(slot).map(|p| p.gone) {
                    Ok(None) => self.revoke(slot)?,
                    Ok(Some(_)) => {}
                    Err(e) => eprintln!("the operator revokes {e}"),
                },
                _ => eprintln!("{}: {:?} is no command", self.orders.display(), line.trim()),
            }
            self.done += 1;
        }
        Ok(())
    }

    fn revoke(&mut self, slot: u64) -> Result<(), String> {
        let era = self.issuer.era();
        self.journal.add(&Entry::Revoked { era, slot })?;
        self.person(slot)?.gone = Some(era);
        self.issuer.revoke(slot, &self.scopes())
    }

    pub fn enroll(&mut self, attrs: [u64; UNIFORM_VC_ATTRS], blind: [u64; 3]) -> Result<(u64, u64), String> {
        if self.people.iter().any(|p| p.blind == blind) {
            return Err("this blinding factor is enrolled: take a fresh one".into());
        }
        if self.people.len() >= MOST_PEOPLE {
            return Err(format!("the issuer has enrolled the {MOST_PEOPLE} that its tree has room for"));
        }
        self.journal.add(&Entry::Enrolled { attrs, blind })?;
        let slot = self.issuer.enroll(attrs, blind)?;
        self.people.push(Person { attrs, blind, gone: None });
        self.word()?;
        Ok((slot, self.issuer.era()))
    }

    fn standing(&self, sets: Option<Sets>) -> Standing<'_> {
        // The capability of a venue's door has no last slot, so no slot is asked for.
        Standing { heartbeats: &self.heartbeats, wheel: Some(self.issuer.wheel()), era: self.issuer.era(), slot: 0, sets }
    }

    /// Whether the faucet may pay `to` for this claim: the credential's tag of the day. Nothing is written down.
    pub fn check(&self, window: u64, to: &Hash, a: &Admission) -> Result<Hash, String> {
        if window != self.issuer.era() {
            return Err("the claim is for another day than this".into());
        }
        let took = claim(&self.faucet, &self.standing(None), &mut self.book.clone(), b"faucet", window, &claim_subject(b"faucet", window, to), a);
        took.map(|t| t.tag).map_err(|e| e.to_string())
    }

    /// The faucet has paid the credential with this tag.
    pub fn paid(&mut self, day: u64, tag: Hash) -> Result<(), String> {
        let scope = self.faucet_scope(day);
        if self.book.has(&scope, &tag) || day != self.issuer.era() {
            return Ok(());
        }
        self.journal.add(&Entry::Paid { day, tag: hex::encode(tag) })?;
        self.book.act(&scope, &tag).map_err(|e| e.to_string())
    }

    /// One vote of a credential: its tag in the poll, and the tally with it.
    pub fn vote(&mut self, poll: u64, choice: u64, a: &Admission) -> Result<(Hash, Vec<u64>), String> {
        if poll != self.poll.id {
            return Err("this poll is not open".into());
        }
        let at = usize::try_from(choice).ok().filter(|c| *c < self.votes.len()).ok_or("the poll has no such option")?;
        let mut book = self.book.clone();
        let tag = claim(&self.polls, &self.standing(None), &mut book, b"poll", poll, &vote_subject(poll, choice), a).map_err(|e| e.to_string())?.tag;
        self.journal.add(&Entry::Voted { poll, choice: at, tag: hex::encode(tag) })?;
        self.book = book;
        self.votes[at] += 1;
        Ok((tag, self.votes.clone()))
    }

    /// Put the account's notes since the last time into the clean set. `leaves` is all of them, in order.
    pub fn notes(&mut self, leaves: &[Value]) -> Result<(), String> {
        let Some(g) = &mut self.gate else { return Ok(()) };
        for l in leaves.iter().skip(g.read as usize) {
            g.take(decode_hex_exact("a note", l.as_str().ok_or("a note that is no text")?)?)?;
        }
        Ok(())
    }

    /// Whether the gated pool takes `action` with this admission. A swap has to have one. A renewal and an exit may: without one, what they make is not clean.
    pub fn admit(&mut self, action: &MempoolAction, admission: Option<&[u8]>) -> Result<(), String> {
        let Some((wire, trades)) = spend_of(action) else { return Ok(()) };
        let Some(g) = &self.gate else { return Ok(()) };
        let spend = Spend::from_bytes(&unhex("a spend", wire)?).ok_or("not a spend")?;
        if let Some(b) = admission {
            let a = Admission::from_bytes(b).ok_or("not an admission")?;
            // By which of the last roots it is, it says itself. The bad set is always the one of now.
            let by = a.innocence.as_ref().map(|i| i.association[0].0.clean_assoc_root).filter(|r| g.roots.contains(r));
            let sets = Sets { clean_root: by.unwrap_or_else(|| g.clean.root()), bad_gap_root: g.bad.root() };
            return admit_spend(&g.policy, &self.standing(Some(sets)), &g.scope, &spend, &a).map(drop).map_err(|e| e.to_string());
        }
        if trades {
            return Err("This pool takes a trade only with a credential's admission.".into());
        }
        let (from, notes) = (g.read, spend.made.into_iter().filter(|n| !g.apart.contains_key(n)).collect::<Vec<_>>());
        if !notes.is_empty() {
            self.journal.add(&Entry::Apart { from, notes: notes.iter().map(hex::encode).collect() })?;
        }
        if let Some(g) = &mut self.gate {
            g.apart.extend(notes.into_iter().map(|n| (n, from)));
        }
        Ok(())
    }

    // --- What everybody may see ---

    /// `GET /credentials`, but for what the faucet pays.
    pub fn describe(&self) -> Value {
        let policy = |p: &CredentialPolicy| {
            json!({
                "venue": hex::encode(p.venue), "schema": dec(p.schema_id), "must_show": dec(p.must_show), "shown": p.shown.map(dec),
                "range": [dec(p.range.0), dec(p.range.1)], "association": p.association, "profile": "everyday80",
            })
        };
        let era = self.issuer.era();
        let h = self.heartbeats.last().expect("the issuer has given its word for the tree there is");
        let revoked = self.people.iter().any(|p| p.gone == Some(era)).then(|| hex::encode(self.issuer.wheel().commit().root));
        json!({
            "issuer": hex::encode(&self.key), "schema": dec(SCHEMA), "era": dec(era), "enrolled": self.issuer.enrolled(),
            "heartbeat": {
                "era": dec(h.era), "cred_root": hex::encode(h.cred_root), "reg_root": hex::encode(h.reg_root), "digest": hex::encode(h.heartbeat_digest),
                "signature": signature_hex(&h.signature),
            },
            "revoked_commit": revoked,
            "venues": { "faucet": policy(&self.faucet), "poll": policy(&self.polls), "pool": self.gate.as_ref().map(|g| policy(&g.policy)) },
            "faucet": { "window": dec(era), "lamports": null, "acted": self.book.count(&self.faucet_scope(era)) },
            "poll": {
                "id": dec(self.poll.id), "question": self.poll.question, "options": self.poll.options, "tally": self.votes,
                "acted": self.book.count(&self.poll_scope()),
            },
        })
    }

    /// `GET /credentials/tree`: every leaf, from which a holder makes its own path.
    pub fn tree(&self) -> Value {
        let (era, issuer) = (self.issuer.era(), issuer_pk_digest(&self.issuer.key()));
        let leaf = |p: &Person| if p.gone.is_some_and(|g| g < era) { [0; 32] } else { vc_attr_leaf(SCHEMA, era, &issuer, &p.attrs, &p.blind) };
        let mut leaves: Vec<Hash> = self.people.iter().map(leaf).collect();
        leaves.truncate(leaves.iter().rposition(|l| *l != [0; 32]).map_or(0, |i| i + 1));
        let a = &self.attestation;
        json!({
            "era": dec(era), "leaves": leaves.iter().map(hex::encode).collect::<Vec<_>>(),
            "attestation": { "issuer_epoch": dec(a.issuer_epoch), "cred_root": hex::encode(a.cred_root), "signature": signature_hex(&a.signature) },
        })
    }

    /// `GET /credentials/sets`: the association sets, each in the order it was made in.
    pub fn sets(&self) -> Result<Value, String> {
        let g = self.gate.as_ref().ok_or("no pool of this network asks for an admission")?;
        Ok(json!({
            "depth": SETS_DEPTH, "clean": g.clean_list.iter().map(|(at, cm)| json!([dec(*at), hex::encode(cm)])).collect::<Vec<_>>(),
            "bad": g.bad_list.iter().map(|n| dec(*n)).collect::<Vec<_>>(), "clean_root": hex::encode(g.clean.root()), "bad_gap_root": hex::encode(g.bad.root()),
            "scope": hex::encode(g.scope), "anchor": hex::encode(g.tree.root()),
        }))
    }
}

// --- Its HTTP ---

fn today() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |d| d.as_secs() / DAY)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct EnrollRequest {
    attrs: [Num; UNIFORM_VC_ATTRS],
    blind: String,
}

/// A claim, as the browser sends it and as the faucet asks about it.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct ClaimRequest {
    pub kind: String,
    pub window: Num,
    pub to: String,
    pub admission: String,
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

fn admission(hex: &str) -> Result<Admission, String> {
    Admission::from_bytes(&unhex("admission", hex)?).ok_or_else(|| "not an admission".into())
}

/// The body of an action without its `admission`, and that.
pub(crate) fn split(body: &[u8]) -> (Vec<u8>, Option<String>) {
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

/// The service behind the sequencer's HTTP.
pub struct Desk {
    of: Arc<Mutex<Service>>,
    gated: bool,
    faucet: Option<String>,
    http: reqwest::Client,
}

impl Desk {
    pub fn open(c: &CredentialsConfig, m: &NetworkManifest, http: reqwest::Client) -> Result<Arc<Self>, String> {
        if m.producers.is_some() {
            return Err("credentials: their book is one sequencer's, and this network has many".into());
        }
        let of = Ledger { inst: m.step_chain()?.instance(), notes: PoolEnv::of(m)?.map(|p| p.notes) };
        let faucet = c.faucet.as_ref().map(|u| u.trim_end_matches('/').to_string());
        Ok(Arc::new(Desk { of: Arc::new(Mutex::new(Service::open(c, of, today())?)), gated: c.gated_pool, faucet, http }))
    }

    /// Whether `a` is something the gated pool looks at.
    pub(crate) fn gates(&self, a: &MempoolAction) -> bool {
        self.gated && spend_of(a).is_some()
    }

    /// Checking a proof takes a while, so it is not done where connections are served.
    async fn with<T: Send + 'static>(&self, f: impl FnOnce(&mut Service) -> Result<T, String> + Send + 'static) -> Result<T, String> {
        let of = self.of.clone();
        let run = move || {
            let mut s = of.lock().unwrap_or_else(|e| e.into_inner());
            s.turn(today())?;
            s.obey()?;
            f(&mut s)
        };
        tokio::task::spawn_blocking(run).await.unwrap_or_else(|e| Err(format!("credentials: {e}")))
    }

    /// Take the notes of the ledger's state, as `/state` has it.
    pub(crate) async fn notes(&self, mut state: Value) -> Result<(), String> {
        let leaves = state["of"]["leaves"].take();
        self.with(move |s| s.notes(leaves.as_array().ok_or("the state has no notes")?)).await
    }

    pub(crate) async fn admit(&self, a: MempoolAction, admission: Option<String>) -> Result<(), String> {
        let bytes = admission.map(|h| unhex("admission", &h)).transpose()?;
        self.with(move |s| s.admit(&a, bytes.as_deref())).await
    }

    /// What the faucet pays an account at once, if it answers.
    async fn pays(&self) -> Value {
        let ask = async {
            let r = self.http.get(format!("{}/faucet", self.faucet.as_ref()?)).timeout(OFFERS).send().await.ok()?;
            serde_json::from_slice::<Value>(&r.bytes().await.ok()?).ok()?.pointer("/ok/lamports").cloned()
        };
        ask.await.unwrap_or(Value::Null)
    }

    async fn claim(&self, body: Vec<u8>) -> Result<Value, String> {
        let r: ClaimRequest = read(&body)?;
        let faucet = self.faucet.as_ref().filter(|_| r.kind == "faucet").ok_or("nothing is paid for such a claim here")?;
        let (a, window) = (admission(&r.admission)?, r.window.0);
        // Whoever was paid is told so before the faucet is asked.
        self.with(move |s| if s.book.has(&s.faucet_scope(window), &a.presentation.statement.scope_tag) { Err(Refused::AlreadyActed.to_string()) } else { Ok(()) }).await?;
        let sent = self.http.post(format!("{faucet}/credentials/claim")).timeout(PAYS).header("content-type", "application/json").body(body).send().await;
        let told = sent.map_err(|_| "the faucet does not answer")?.bytes().await.map_err(|_| "the faucet's answer broke off")?;
        let mut told: Value = serde_json::from_slice(&told).map_err(|_| "the faucet's answer is none")?;
        if let Some(e) = told["error"].as_str() {
            return Err(e.into());
        }
        let tag = decode_hex_exact("the faucet's answer", told["ok"]["tag"].as_str().unwrap_or(""))?;
        self.with(move |s| s.paid(window, tag)).await?;
        Ok(told.get_mut("ok").map(Value::take).unwrap_or_default())
    }

    /// Answer a request under `/credentials`. For the association sets the ledger's notes have to be there first ([`Self::notes`]).
    pub(crate) async fn route(self: &Arc<Self>, method: &Method, path: &str, body: Vec<u8>) -> Reply {
        let done = match (method, path) {
            (&Method::GET, "/credentials") => {
                let (told, pays) = tokio::join!(self.with(|s| Ok(s.describe())), self.pays());
                told.map(|mut v| {
                    v["faucet"]["lamports"] = pays;
                    v
                })
            }
            (&Method::GET, "/credentials/tree") => self.with(|s| Ok(s.tree())).await,
            (&Method::GET, "/credentials/sets") => self.with(|s| s.sets()).await,
            (&Method::POST, "/credentials/enroll") => {
                let enroll = move |s: &mut Service| {
                    let r: EnrollRequest = read(&body)?;
                    let blind = decode_hex_exact::<24>("blind", &r.blind)?;
                    let blind = std::array::from_fn(|i| u64::from_le_bytes(blind[8 * i..8 * i + 8].try_into().expect("8 bytes")));
                    let (slot, era) = s.enroll(r.attrs.map(|n| n.0), blind)?;
                    Ok(json!({ "slot": dec(slot), "era": dec(era) }))
                };
                self.with(enroll).await
            }
            // The faucet's question. Its answer binds nobody.
            (&Method::POST, "/credentials/check") => {
                let check = move |s: &mut Service| {
                    let r: ClaimRequest = read(&body)?;
                    if r.kind != "faucet" {
                        return Err("nothing is paid for such a claim here".into());
                    }
                    Ok(json!({ "tag": hex::encode(s.check(r.window.0, &decode_hex_exact("to", &r.to)?, &admission(&r.admission)?)?) }))
                };
                self.with(check).await
            }
            (&Method::POST, "/credentials/claim") => {
                // It goes on when whoever asked is gone: the faucet may have paid.
                let desk = self.clone();
                tokio::spawn(async move { desk.claim(body).await }).await.unwrap_or_else(|e| Err(e.to_string()))
            }
            (&Method::POST, "/credentials/vote") => {
                let vote = move |s: &mut Service| {
                    let r: VoteRequest = read(&body)?;
                    let (tag, tally) = s.vote(r.poll.0, r.choice.0, &admission(&r.admission)?)?;
                    Ok(json!({ "tag": hex::encode(tag), "tally": tally }))
                };
                self.with(vote).await
            }
            _ => return refuse(StatusCode::NOT_FOUND, "no such thing here"),
        };
        match done {
            Ok(v) => reply(StatusCode::OK, json!({ "ok": v }).to_string().into_bytes(), true),
            Err(e) => refuse(StatusCode::BAD_REQUEST, &e),
        }
    }
}

// --- The operator ---

#[derive(Debug, Subcommand)]
pub enum CredentialsCmd {
    /// Make the key of the demo issuer.
    IssuerKey {
        #[arg(long)]
        file: PathBuf,
    },
    /// Mark the note at a place of the shielded account bad: whoever has it can show it innocent no more. The sequencer goes by it from the next request on.
    MarkBad {
        /// The sequencer's configuration.
        #[arg(long)]
        config: PathBuf,
        #[arg(long)]
        place: u64,
    },
    /// Revoke the credential in a slot of the issuer's tree, for the rest of the day and for good.
    Revoke {
        /// The sequencer's configuration.
        #[arg(long)]
        config: PathBuf,
        #[arg(long)]
        slot: u64,
    },
}

/// Add a command to the operator's file, durably.
fn order(c: &CredentialsConfig, command: &str) -> Result<(), String> {
    let path = c.dir.join("operator");
    let bad = |e: std::io::Error| format!("{}: {e}", path.display());
    std::fs::create_dir_all(&c.dir).map_err(bad)?;
    let mut f = OpenOptions::new().create(true).append(true).open(&path).map_err(bad)?;
    f.write_all(format!("{command}\n").as_bytes()).and_then(|()| f.sync_all()).map_err(bad)
}

pub fn run(cmd: CredentialsCmd) -> Result<(), String> {
    let of = |config: &Path| RoleConfig::load(config)?.credentials.ok_or_else(|| format!("{}: no [credentials]", config.display()));
    match cmd {
        CredentialsCmd::IssuerKey { file } => {
            if file.exists() {
                return Err(format!("{}: there is a key", file.display()));
            }
            write_secret_0600(&file, &crate::cli::fresh_secret()?)
        }
        CredentialsCmd::MarkBad { config, place } => {
            let c = of(&config)?;
            if !c.gated_pool {
                return Err("no pool is gated here".into());
            }
            order(&c, &format!("bad {place}"))
        }
        CredentialsCmd::Revoke { config, slot } => order(&of(&config)?, &format!("revoke {slot}")),
    }
}

#[cfg(test)]
#[path = "credentials_tests.rs"]
mod tests;
