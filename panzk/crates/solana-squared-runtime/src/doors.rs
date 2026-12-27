// SPDX-License-Identifier: AGPL-3.0-or-later
//! Credentials at the ledger's doors ([`panzk_zkvm::solana_squared::credentials`]), as every node keeps them: the issuer's list, the tags that acted, a poll's votes, whom the
//! faucet owes, and which notes are clean before a gated pool.
//!
//! **Who checks.** A claim, a vote and an admission to the gated pool are actions of a batch, and whoever makes the batch again checks each of them by this state: every producer,
//! every member of the committee and every node that follows. A batch that let somebody in whom the policy does not let in has another header than theirs, and gets no certificate.
//! So a credential acts once in a scope whichever node it goes to, though the book of a day that is over is forgotten (Lean `CredentialLedger.tag_once_in_history`, `day_sybil_bound`). L1's proof does not speak of admissions: it says what
//! [`crate::names`] says of the directory.
//!
//! **Where the root is.** The digest of all of it ([`Doors::digest`]) is in the state of the directory's account, beside the names and the studio, so a state that somebody hands on
//! is checked against the ledger. Of the clean set only the places that are not clean are in it: the notes are the shielded account's.
//!
//! **The issuer** speaks by a [`Word`], which it signs and anybody may bring: more leaves of its list, those it has revoked, or the list of a new era, and the places of notes that it
//! holds bad. After a revocation no list from before it counts, so whoever has a proof by one makes it again (`CredentialLedger.revoked_stays_out`).
//!
//! **The gated pool** takes a swap only with an admission. A spend without one is let through where it is no trade, and the notes it makes are not clean; nor are the change of a
//! payment out of a note, and any other note that comes without somebody having said that it is clean ([`Doors::notes`]). Notes that are merged make a clean one when the
//! merge comes with an admission that shows each of them innocent ([`Doors::passes_merge`]).

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use dsig_binfield::BinZkProfile;
use dsig_field::keccak::digest50_framed;
use panzk_zkvm::pool5_joinsplit_poi::{BadDepositGapTree, CleanAssociationTree};
use panzk_zkvm::solana_squared::credentials::{
    Admission, CredentialPolicy, Innocence, Issuer, MergeAdmission, ScopedActionBook, Sets, Standing, Venue, admit_merge, admit_spend, claim, claim_subject, no_grants, scope_id,
    vote_subject,
};
use panzk_zkvm::solana_squared::evidence::OpenDoor;
use panzk_zkvm::solana_squared::shielded_amm::{Consolidation, Spend};
use panzk_zkvm::solana_squared::shielded_note;
use panzk_zkvm::solana_squared::step::Root;
use panzk_zkvm::tab::{PqSignature, PqVerifierKey};
use panzk_zkvm::uniform_blind_vc::{IssuerEraHeartbeat, IssuerRootAttestation, QuadMerkleTree, UNIFORM_CRED_DEPTH, UNIFORM_VC_ATTRS, vc_era_heartbeat_digest, issuer_pk_digest};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::book::unhex;
use crate::config::decode_hex_exact;
use crate::wire::{BinReader, BinWriter};

type Hash = [u8; 32];

/// The schema of the issuer's credentials: age, region (ISO 3166-1), whether a person, whether accredited, the day of issue, and a serial number.
pub const SCHEMA: u64 = 0x5351_4944_0000_0001;
/// The leaves of the issuer's tree.
pub const MOST_PEOPLE: usize = 1 << (2 * UNIFORM_CRED_DEPTH);
/// The depth of the association sets, each of which has room for 4,096.
pub const SETS_DEPTH: usize = 6;
/// Places that the bad set has room for: each cuts a gap in two, and it begins with one.
pub const MOST_BAD: usize = (1 << (2 * SETS_DEPTH)) - 1;
/// The issuer's lists of an era that a presentation may be by: each enrollment makes another.
const LISTS: usize = 32;
/// Roots of the clean set that an admission may be by. The set only grows, so an earlier root is of fewer notes.
const ROOTS: usize = 64;
pub const PROFILE: BinZkProfile = BinZkProfile::Standard128;
/// An ML-DSA-44 signature.
const SIGNATURE: usize = 2_420;
const WORD: &[u8] = b"solana-squared.issuer-word/v1";
/// Bytes of an entry of a batch's data, at most ([`Doors::apply`]).
pub const MOST_ENTRY: usize = 1 << 17;

/// `[genesis_credentials]` of a network's manifest.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DoorsConfig {
    /// The issuer's ML-DSA-44 key.
    pub issuer_pubkey_hex: String,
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

/// One question.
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

/// What the network's doors ask. It is the same for all batches.
pub struct DoorsEnv {
    pub key: Vec<u8>,
    issuer: PqVerifierKey,
    inst: Hash,
    pub faucet: Venue,
    pub polls: Venue,
    /// The door before the shielded pool, and that account's scope.
    pub pool: Option<(Venue, Hash)>,
    poll: PollConfig,
}

fn short(label: &[u8], parts: &[&[u8]]) -> Hash {
    digest50_framed(label, parts)[..32].try_into().expect("32 bytes")
}

fn why<E: std::fmt::Debug>(e: E) -> String {
    format!("{e:?}")
}

fn dec(n: u64) -> Value {
    n.to_string().into()
}

impl DoorsEnv {
    /// Those of the ledger `inst`, whose shielded account is `notes`.
    pub fn of(c: &DoorsConfig, inst: &Root, notes: Option<&Root>) -> Result<Self, String> {
        if !(2..=16).contains(&c.poll.options.len()) {
            return Err("genesis_credentials.poll: a poll has 2 to 16 options".into());
        }
        let key = unhex("genesis_credentials.issuer_pubkey_hex", &c.issuer_pubkey_hex)?;
        let issuer = PqVerifierKey::mldsa44(key.clone()).map_err(|e| format!("genesis_credentials.issuer_pubkey_hex: {e:?}"))?;
        let words: Vec<u8> = inst.iter().flat_map(|w| w.to_le_bytes()).collect();
        let venue = |name: &[u8], must_show, shown, association| {
            Venue::from(CredentialPolicy {
                venue: short(b"solana-squared.credential-venue/v1", &[&words, name]),
                issuer: issuer.clone(),
                schema_id: SCHEMA,
                must_show,
                shown,
                range: (18, 150),
                association,
                profile: PROFILE,
            })
        };
        let person = [0, 0, 1, 0, 0, 0];
        let (faucet, polls) = (venue(b"faucet", 0b100, person, None), venue(b"poll", 0b100, person, None));
        let pool = if c.gated_pool {
            let notes = notes.ok_or("genesis_credentials.gated_pool: this network has no shielded pool")?;
            Some((venue(b"pool", 0b110, [0, c.region, 1, 0, 0, 0], Some(SETS_DEPTH)), shielded_note::scope(inst, notes)))
        } else {
            None
        };
        Ok(DoorsEnv { key, issuer, inst: words.try_into().expect("32 bytes"), faucet, polls, pool, poll: c.poll.clone() })
    }

    pub fn faucet_scope(&self, day: u64) -> Hash {
        scope_id(&self.faucet.policy.venue, b"faucet", day)
    }

    pub fn poll_scope(&self) -> Hash {
        scope_id(&self.polls.policy.venue, b"poll", self.poll.id)
    }

    /// Of all that is asked. The venues' names are of the ledger.
    fn digest(&self) -> Hash {
        let poll = serde_json::to_vec(&self.poll).expect("a poll is JSON");
        let pool = self.pool.as_ref().map_or(vec![], |p| [&p.0.digest()[..], &p.1].concat());
        short(b"solana-squared.doors-policy/v1", &[&self.faucet.digest(), &self.polls.digest(), &pool, &poll])
    }
}

// --- What the issuer says ---

/// The issuer's word: what changed since its last one, signed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Word {
    /// How many it gave before this one.
    pub number: u64,
    /// Its day since 1970. A later one than the last begins a new list.
    pub era: u64,
    /// How many leaves the list had, and those that come after them.
    pub from: u64,
    pub leaves: Vec<Hash>,
    /// The places in the list of those who are in it no longer.
    pub gone: Vec<u64>,
    /// The places in the shielded account's tree of notes that are bad.
    pub bad: Vec<u64>,
    /// The root of the list after this, by the signature that a holder's proof carries and by the one that a venue asks for.
    pub root: Hash,
    pub attested: Vec<u8>,
    pub heartbeat: Vec<u8>,
    pub signature: Vec<u8>,
}

fn signed(s: PqSignature) -> Vec<u8> {
    match s {
        PqSignature::MlDsa44(b) => b.to_vec(),
        PqSignature::WotsFanout64(_) => unreachable!("an issuer signs with ML-DSA-44"),
    }
}

/// The tree of a list. A zero is nobody.
fn tree_of(leaves: &[Hash]) -> Result<QuadMerkleTree, String> {
    let mut t = QuadMerkleTree::new(UNIFORM_CRED_DEPTH);
    leaves.iter().enumerate().filter(|(_, l)| **l != [0; 32]).try_for_each(|(i, l)| t.set_leaf(i, *l)).map_err(why)?;
    Ok(t)
}

impl Word {
    /// The digest that the issuer signs, for the ledger `inst`.
    fn digest(&self, inst: &Hash) -> Hash {
        let mut w = BinWriter::new();
        self.write(&mut w);
        short(WORD, &[inst, &w.finish()])
    }

    fn write(&self, w: &mut BinWriter) {
        [self.number, self.era, self.from].into_iter().for_each(|n| w.u64(n));
        w.bytes(self.leaves.as_flattened());
        w.u64_slice(&self.gone);
        w.u64_slice(&self.bad);
        w.fixed(&self.root);
        w.bytes(&self.attested);
        w.bytes(&self.heartbeat);
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = BinWriter::new();
        self.write(&mut w);
        w.bytes(&self.signature);
        w.finish()
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = BinReader::new(b);
        let (number, era, from) = (r.u64()?, r.u64()?, r.u64()?);
        let (leaves, rest) = r.slice(32 * MOST_PEOPLE)?.as_chunks::<32>();
        let w = Word {
            number, era, from, leaves: rest.is_empty().then(|| leaves.to_vec())?, gone: r.u64_vec(MOST_PEOPLE)?, bad: r.u64_vec(1 << (2 * SETS_DEPTH))?, root: r.fixed()?,
            attested: r.vec(SIGNATURE)?, heartbeat: r.vec(SIGNATURE)?, signature: r.vec(SIGNATURE)?,
        };
        r.is_empty().then_some(w)
    }

    /// The word with which `issuer` has the ledger's list be `list` in its era, and `bad` be bad beside what is. `None` where that is so.
    pub fn next(issuer: &mut Issuer, at: &Told, inst: &Root, list: &[Hash], bad: &[u64]) -> Result<Option<Self>, String> {
        let era = issuer.era();
        let same = era == at.era;
        if era < at.era {
            return Err("the ledger is in a later era than the issuer".into());
        }
        let had = if same { &at.leaves[..] } else { &[] };
        if list.len() < had.len() {
            return Err("the ledger's list has more in it than the issuer's".into());
        }
        let mut gone = Vec::new();
        for (i, (h, l)) in had.iter().zip(list).enumerate().filter(|(_, (h, l))| h != l) {
            if *l != [0; 32] || *h == [0; 32] {
                return Err(format!("the ledger's list has another credential in place {i} than the issuer's"));
            }
            gone.push(i as u64);
        }
        let bad: Vec<u64> = bad.iter().copied().filter(|n| !at.bad.contains(n)).collect();
        if same && at.words != 0 && gone.is_empty() && bad.is_empty() && list.len() == had.len() {
            return Ok(None);
        }
        let root = tree_of(list)?.root();
        let (attestation, heartbeat) = issuer.word_for(root)?;
        let mut w = Word {
            number: at.words, era, from: had.len() as u64, leaves: list[had.len()..].to_vec(), gone, bad, root, attested: signed(attestation.signature), heartbeat: signed(heartbeat.signature),
            signature: vec![],
        };
        let inst: Vec<u8> = inst.iter().flat_map(|w| w.to_le_bytes()).collect();
        w.signature = signed(issuer.sign(WORD, &w.digest(&inst.try_into().expect("32 bytes")))?);
        Ok(Some(w))
    }
}

/// Of the ledger's state, what the issuer goes on from.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Told {
    pub words: u64,
    pub era: u64,
    pub leaves: Vec<Hash>,
    pub bad: Vec<u64>,
}

// --- What somebody does at a door ---

/// An action at a door.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "is", rename_all = "snake_case")]
pub enum DoorAct {
    /// [`Word::to_bytes`]
    Word { word_hex: String },
    /// Have the faucet owe `to_hex` its payment of the day `window`.
    Claim { window: u64, to_hex: String, admission_hex: String },
    Vote { poll: u64, choice: u64, admission_hex: String },
}

/// What an action or a batch changed here, without the proofs: whoever has these and the ledger's notes has the state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Entry {
    Word(Box<Word>),
    Claimed { window: u64, to: Hash, tag: Hash },
    Voted { choice: u64, tag: Hash },
    /// The note at this place is not clean.
    Unclean(u64),
}

impl Entry {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = BinWriter::new();
        match self {
            Entry::Word(x) => {
                w.u8(0);
                w.0.extend(x.to_bytes());
            }
            Entry::Claimed { window, to, tag } => {
                w.u8(1);
                w.u64(*window);
                w.fixed(to);
                w.fixed(tag);
            }
            Entry::Voted { choice, tag } => {
                w.u8(2);
                w.u64(*choice);
                w.fixed(tag);
            }
            Entry::Unclean(at) => {
                w.u8(3);
                w.u64(*at);
            }
        }
        w.finish()
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = BinReader::new(b);
        let e = match r.u8()? {
            0 => return Some(Entry::Word(Box::new(Word::from_bytes(r.0)?))),
            1 => Entry::Claimed { window: r.u64()?, to: r.fixed()?, tag: r.fixed()? },
            2 => Entry::Voted { choice: r.u64()?, tag: r.fixed()? },
            3 => Entry::Unclean(r.u64()?),
            _ => return None,
        };
        r.is_empty().then_some(e)
    }
}

/// A list of the issuer's that a presentation may be by.
#[derive(Clone, Debug, PartialEq, Eq)]
struct List {
    root: Hash,
    heartbeat: Vec<u8>,
}

/// What of the notes is made from the ledger's and [`Doors::unclean`].
#[derive(Clone, Debug)]
struct Clean {
    set: CleanAssociationTree,
    list: Vec<(u64, Hash)>,
    roots: VecDeque<Hash>,
}

/// The doors between two batches.
#[derive(Clone, Debug)]
pub struct Doors {
    words: u64,
    era: u64,
    leaves: Vec<Hash>,
    attested: Vec<u8>,
    lists: VecDeque<List>,
    book: ScopedActionBook,
    votes: Vec<u64>,
    /// Whom the faucet pays for which tag, of this era and the one before.
    claims: BTreeMap<Hash, (u64, Hash)>,
    bad: BadDepositGapTree,
    bad_list: Vec<u64>,
    unclean: BTreeSet<u64>,
    clean: Clean,
}

impl Doors {
    pub fn new(env: &DoorsEnv) -> Result<Self, String> {
        let (set, bad) = (CleanAssociationTree::new(SETS_DEPTH).map_err(why)?, BadDepositGapTree::new(SETS_DEPTH).map_err(why)?);
        let clean = Clean { roots: VecDeque::from([set.root()]), set, list: vec![] };
        Ok(Doors {
            words: 0, era: 0, leaves: vec![], attested: vec![], lists: VecDeque::new(), book: ScopedActionBook::default(), votes: vec![0; env.poll.options.len()], claims: BTreeMap::new(), bad,
            bad_list: vec![], unclean: BTreeSet::new(), clean,
        })
    }

    /// The part of the directory's account that is of the doors.
    pub fn digest(&self, env: &DoorsEnv) -> Hash {
        let mut lists = BinWriter::new();
        self.write_lists(&mut lists);
        let mut acts = BinWriter::new();
        self.write_acts(&mut acts);
        short(b"solana-squared.doors/v1", &[&env.digest(), &lists.finish(), &self.book.digest(), &acts.finish()])
    }

    fn write_lists(&self, w: &mut BinWriter) {
        w.u64(self.words);
        w.u64(self.era);
        w.bytes(self.leaves.as_flattened());
        w.bytes(&self.attested);
        w.u32(self.lists.len() as u32);
        for l in &self.lists {
            w.fixed(&l.root);
            w.bytes(&l.heartbeat);
        }
    }

    fn write_acts(&self, w: &mut BinWriter) {
        w.u64_slice(&self.votes);
        w.u32(self.claims.len() as u32);
        for (tag, (window, to)) in &self.claims {
            w.fixed(tag);
            w.u64(*window);
            w.fixed(to);
        }
        w.u64_slice(&self.bad_list);
        w.u64_slice(&self.unclean.iter().copied().collect::<Vec<_>>());
    }

    /// All but what the ledger's notes make.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = BinWriter::new();
        self.write_lists(&mut w);
        w.bytes(&self.book.to_bytes());
        self.write_acts(&mut w);
        w.finish()
    }

    /// Read [`Self::to_bytes`], where `notes` are the shielded account's.
    pub fn from_bytes(env: &DoorsEnv, b: &[u8], notes: &[Hash]) -> Option<Self> {
        const MOST: usize = 64 << 20;
        let mut r = BinReader::new(b);
        let mut d = Doors::new(env).ok()?;
        (d.words, d.era) = (r.u64()?, r.u64()?);
        let (leaves, rest) = r.slice(32 * MOST_PEOPLE)?.as_chunks::<32>();
        d.leaves = rest.is_empty().then(|| leaves.to_vec())?;
        d.attested = r.vec(SIGNATURE)?;
        d.lists = (0..r.u32()?).map(|_| Some(List { root: r.fixed()?, heartbeat: r.vec(SIGNATURE)? })).collect::<Option<_>>()?;
        d.book = ScopedActionBook::from_bytes(r.slice(MOST)?)?;
        d.votes = r.u64_vec(16).filter(|v| v.len() == d.votes.len())?;
        d.claims = (0..r.u32()?).map(|_| Some((r.fixed()?, (r.u64()?, r.fixed()?)))).collect::<Option<_>>()?;
        for at in r.u64_vec(1 << (2 * SETS_DEPTH))? {
            d.bad.sanction_deposit(at).ok()?;
            d.bad_list.push(at);
        }
        d.unclean = r.u64_vec(MOST / 8)?.into_iter().collect();
        if !r.is_empty() {
            return None;
        }
        if env.pool.is_some() {
            (0u64..).zip(notes).filter(|(i, _)| !d.unclean.contains(i)).for_each(|(i, cm)| d.clean.take(i, *cm));
        }
        Some(d)
    }

    pub fn told(&self) -> Told {
        Told { words: self.words, era: self.era, leaves: self.leaves.clone(), bad: self.bad_list.clone() }
    }

    // --- The rules ---

    /// The doors, open for this era, by which the ledger's other accounts can ask for a credential.
    pub fn open(&self, env: &DoorsEnv) -> Vec<OpenDoor> {
        let venues = [&env.faucet, &env.polls].into_iter().chain(env.pool.as_ref().map(|p| &p.0));
        venues.map(|v| OpenDoor { venue: v.clone(), heartbeats: self.heartbeats(env), era: self.era }).collect()
    }

    fn heartbeats(&self, env: &DoorsEnv) -> Vec<IssuerEraHeartbeat> {
        let (issuer, none) = (issuer_pk_digest(&env.issuer), no_grants());
        let of = |l: &List| IssuerEraHeartbeat {
            issuer_vk: env.issuer.clone(),
            era: self.era,
            lease_expiry_era: self.era,
            cred_root: l.root,
            reg_root: none,
            heartbeat_digest: vc_era_heartbeat_digest(&issuer, self.era, self.era, &l.root, &none),
            signature: PqSignature::MlDsa44(l.heartbeat.clone()),
        };
        self.lists.iter().map(of).collect()
    }

    /// The word is the issuer's next, and good after this state.
    fn is_next(&self, env: &DoorsEnv, w: &Word) -> Result<(), String> {
        if w.number != self.words {
            return Err("not the issuer's next word".into());
        }
        if !env.issuer.verify(WORD, &w.digest(&env.inst), &PqSignature::MlDsa44(w.signature.clone())) {
            return Err("a word that the issuer did not sign".into());
        }
        let had = if w.era > self.era { 0 } else { self.leaves.len() };
        if w.era < self.era || w.from != had as u64 || had + w.leaves.len() > MOST_PEOPLE || (w.era > self.era && !w.gone.is_empty()) {
            return Err("a word that does not follow the issuer's last".into());
        }
        let mut gone = BTreeSet::new();
        if !w.gone.iter().all(|i| usize::try_from(*i).ok().and_then(|i| self.leaves.get(i)).is_some_and(|l| *l != [0; 32]) && gone.insert(*i)) {
            return Err("the issuer revokes nobody's credential".into());
        }
        if env.pool.is_none() && !w.bad.is_empty() {
            return Err("no pool is gated here".into());
        }
        Ok(())
    }

    /// Do what `e` says, whose proofs were checked, or are not to be had any more.
    pub fn apply(&mut self, env: &DoorsEnv, e: &Entry) -> Result<(), String> {
        match e {
            Entry::Word(w) => {
                self.is_next(env, w)?;
                let mut next = self.clone();
                if w.era > self.era {
                    self.claims.iter().filter(|(_, c)| c.0 < w.era).for_each(|(_, c)| next.book.close(&env.faucet_scope(c.0)));
                    next.claims.retain(|_, c| c.0 + 1 >= w.era);
                    next.leaves.clear();
                    next.lists.clear();
                }
                for i in &w.gone {
                    next.leaves[*i as usize] = [0; 32];
                    next.lists.clear();
                }
                next.leaves.extend(&w.leaves);
                if tree_of(&next.leaves)?.root() != w.root {
                    return Err("the issuer signed another list".into());
                }
                for at in &w.bad {
                    next.bad.sanction_deposit(*at).map_err(|e| format!("the place {at} cannot be marked: {e:?}"))?;
                    next.bad_list.push(*at);
                }
                let attested = IssuerRootAttestation { issuer_vk: env.issuer.clone(), issuer_epoch: w.era, cred_root: w.root, signature: PqSignature::MlDsa44(w.attested.clone()) };
                attested.verify(&env.issuer).map_err(why)?;
                next.lists.push_back(List { root: w.root, heartbeat: w.heartbeat.clone() });
                (next.words, next.era, next.attested) = (self.words + 1, w.era, w.attested.clone());
                next.heartbeats(env).last().expect("it was pushed").verify(&env.issuer, None).map_err(why)?;
                if next.lists.len() > LISTS {
                    next.lists.pop_front();
                }
                *self = next;
            }
            Entry::Claimed { window, to, tag } => {
                self.book.act(&env.faucet_scope(*window), tag).map_err(|e| e.to_string())?;
                self.claims.insert(*tag, (*window, *to));
            }
            Entry::Voted { choice, tag } => {
                let votes = usize::try_from(*choice).ok().and_then(|c| self.votes.get_mut(c)).ok_or("the poll has no such option")?;
                self.book.act(&env.poll_scope(), tag).map_err(|e| e.to_string())?;
                *votes += 1;
            }
            Entry::Unclean(at) => drop(self.unclean.insert(*at)),
        }
        Ok(())
    }

    /// Do what somebody asks for, if its proof is good now: what changed, and what they are told.
    pub fn act(&mut self, env: &DoorsEnv, a: &DoorAct) -> Result<(Entry, Value), String> {
        // The capability of a venue's door has no last slot, so no slot is asked for.
        let claims = |venue: &Venue, kind: &[u8], window: u64, subject: &Hash, admission: &str| {
            let a = Admission::from_bytes(&unhex("admission", admission)?).ok_or("not an admission")?;
            let s = Standing { heartbeats: &self.heartbeats(env), wheel: None, era: self.era, slot: 0, sets: None };
            // The book is written by `apply`.
            claim(venue, &s, &mut self.book.clone(), kind, window, subject, &a).map(|a| a.tag).map_err(|e| e.to_string())
        };
        let (e, tag) = match a {
            DoorAct::Word { word_hex } => (Entry::Word(Box::new(Word::from_bytes(&unhex("a word", word_hex)?).ok_or("not an issuer's word")?)), None),
            DoorAct::Claim { window, to_hex, admission_hex } => {
                if *window != self.era {
                    return Err("the claim is for another day than this".into());
                }
                let to = decode_hex_exact("to", to_hex)?;
                let tag = claims(&env.faucet, b"faucet", *window, &claim_subject(b"faucet", *window, &to), admission_hex)?;
                (Entry::Claimed { window: *window, to, tag }, Some(tag))
            }
            DoorAct::Vote { poll, choice, admission_hex } => {
                if *poll != env.poll.id {
                    return Err("this poll is not open".into());
                }
                if *choice >= self.votes.len() as u64 {
                    return Err("the poll has no such option".into());
                }
                let tag = claims(&env.polls, b"poll", *poll, &vote_subject(*poll, *choice), admission_hex)?;
                (Entry::Voted { choice: *choice, tag }, Some(tag))
            }
        };
        self.apply(env, &e)?;
        let told = match (&e, tag) {
            (Entry::Voted { .. }, Some(t)) => json!({ "tag": hex::encode(t), "tally": self.votes }),
            (_, Some(t)) => json!({ "tag": hex::encode(t) }),
            _ => json!({ "era": dec(self.era) }),
        };
        Ok((e, told))
    }

    /// Whether what `spend` makes is clean: before a gated pool, with an admission. An admission that is no good is an error, and none is one for whoever `trades`.
    pub fn passes(&self, env: &DoorsEnv, spend: &Spend, admission: Option<&str>, trades: bool) -> Result<bool, String> {
        let Some((venue, scope)) = &env.pool else { return Ok(true) };
        let Some(hex) = admission else {
            return if trades { Err("This pool takes a trade only with a credential's admission.".into()) } else { Ok(false) };
        };
        let a = Admission::from_bytes(&unhex("admission", hex)?).ok_or("not an admission")?;
        let s = Standing { heartbeats: &self.heartbeats(env), wheel: None, era: self.era, slot: 0, sets: Some(self.sets_by(a.innocence.as_ref())) };
        admit_spend(venue, &s, scope, spend, &a).map(|_| true).map_err(|e| e.to_string())
    }

    /// Whether what `merged` makes is clean: before a gated pool, with an admission that shows every note it takes innocent ([`admit_merge`]). An admission
    /// that is no good is an error. Without one the notes are merged, and what they make is not clean.
    pub fn passes_merge(&self, env: &DoorsEnv, merged: &Consolidation, admission: Option<&str>) -> Result<bool, String> {
        let Some((venue, scope)) = &env.pool else { return Ok(true) };
        let Some(hex) = admission else { return Ok(false) };
        let a = MergeAdmission::from_bytes(&unhex("admission", hex)?).ok_or("not an admission of a merge")?;
        let s = Standing { heartbeats: &self.heartbeats(env), wheel: None, era: self.era, slot: 0, sets: Some(self.sets_by(a.innocence.first())) };
        admit_merge(venue, &s, scope, &merged.anchor, &merged.active_nullifiers(), &a).map(|_| true).map_err(|e| e.to_string())
    }

    /// The sets an admission is checked by. By which of the last roots of the clean set it is, it says itself. The bad set is always the one of now.
    fn sets_by(&self, i: Option<&Innocence>) -> Sets {
        let by = i.map(|i| i.association[0].0.clean_assoc_root).filter(|r| self.clean.roots.contains(r));
        Sets { clean_root: by.unwrap_or_else(|| self.clean.set.root()), bad_gap_root: self.bad.root() }
    }

    /// Take the notes that came to the shielded account at the places from `from` on: into the clean set, or down as not clean. What of it is for the batch's data.
    pub fn notes(&mut self, env: &DoorsEnv, from: u64, made: &[Hash], clean: bool) -> Vec<Entry> {
        if env.pool.is_none() {
            return vec![];
        }
        if clean {
            (from..).zip(made).for_each(|(at, cm)| self.clean.take(at, *cm));
            return vec![];
        }
        self.unclean.extend((from..).zip(made).map(|x| x.0));
        (from..).zip(made).map(|x| Entry::Unclean(x.0)).collect()
    }

    // --- What everybody may see ---

    /// `GET /credentials`, but for what the faucet pays.
    pub fn describe(&self, env: &DoorsEnv) -> Value {
        let policy = |p: &CredentialPolicy| {
            json!({
                "venue": hex::encode(p.venue), "schema": dec(p.schema_id), "must_show": dec(p.must_show), "shown": p.shown.map(dec),
                "range": [dec(p.range.0), dec(p.range.1)], "association": p.association,
                "profile": if p.profile == BinZkProfile::Standard128 { "standard128" } else { "everyday80" },
            })
        };
        json!({
            "issuer": hex::encode(&env.key), "schema": dec(SCHEMA), "era": dec(self.era), "enrolled": self.leaves.iter().filter(|l| **l != [0; 32]).count(),
            "venues": { "faucet": policy(&env.faucet.policy), "poll": policy(&env.polls.policy), "pool": env.pool.as_ref().map(|p| policy(&p.0.policy)) },
            "faucet": { "window": dec(self.era), "lamports": null, "acted": self.book.count(&env.faucet_scope(self.era)) },
            "poll": {
                "id": dec(env.poll.id), "question": env.poll.question, "options": env.poll.options, "tally": self.votes, "acted": self.book.count(&env.poll_scope()),
            },
        })
    }

    /// `GET /credentials/tree`: every leaf, from which a holder makes its own path.
    pub fn tree(&self) -> Result<Value, String> {
        let last = self.lists.back().ok_or("the issuer has said nothing yet")?;
        Ok(json!({
            "era": dec(self.era), "leaves": self.leaves.iter().map(hex::encode).collect::<Vec<_>>(),
            "attestation": { "issuer_epoch": dec(self.era), "cred_root": hex::encode(last.root), "signature": hex::encode(&self.attested) },
        }))
    }

    /// `GET /credentials/sets`: the association sets, each in the order it was made in, at the certified note root.
    pub fn sets(&self, env: &DoorsEnv, anchor: Hash) -> Result<Value, String> {
        let scope = env.pool.as_ref().ok_or("no pool of this network asks for an admission")?.1;
        Ok(json!({
            "depth": SETS_DEPTH, "clean": self.clean.list.iter().map(|(at, cm)| json!([dec(*at), hex::encode(cm)])).collect::<Vec<_>>(),
            "bad": self.bad_list.iter().map(|n| dec(*n)).collect::<Vec<_>>(), "clean_root": hex::encode(self.clean.set.root()), "bad_gap_root": hex::encode(self.bad.root()),
            "scope": hex::encode(scope), "anchor": hex::encode(anchor),
        }))
    }

    /// `GET /credentials/claim/<tag>`: whom the faucet owes for a tag.
    pub fn claimed(&self, tag: &Hash) -> Result<Value, String> {
        let (window, to) = self.claims.get(tag).ok_or("nobody claimed under this tag")?;
        Ok(json!({ "window": dec(*window), "to": hex::encode(to) }))
    }
}

impl Clean {
    fn take(&mut self, at: u64, cm: Hash) {
        // Where the set is full its owner cannot trade behind the door, and everybody else can.
        if self.set.insert_clean(at, cm).is_ok() {
            self.list.push((at, cm));
            self.roots.push_back(self.set.root());
            if self.roots.len() > ROOTS {
                self.roots.pop_front();
            }
        }
    }
}

/// Of a ledger without doors, in the directory's account.
pub const NONE: Hash = [0; 32];

/// The leaf of nobody, for a list ([`Word::next`]).
pub const NOBODY: Hash = [0; 32];

/// The attributes of a credential, as the issuer's schema has them.
pub type Attributes = [u64; UNIFORM_VC_ATTRS];

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::pool5::DrgPool5Note;
    use panzk_zkvm::solana_squared::shielded_amm::{Frontier, Opening, Shielded, ShieldedKey};

    #[test]
    fn sets_match_the_leaf_fold_at_carries_and_after_restore() {
        let (inst, address) = ([7; 4], [8; 4]);
        let PqVerifierKey::MlDsa44 { public_key } = Issuer::new([3; 32], SCHEMA, 0).unwrap().key() else { unreachable!() };
        let config = DoorsConfig { issuer_pubkey_hex: hex::encode(public_key), gated_pool: true, region: 756, poll: PollConfig::default() };
        let env = DoorsEnv::of(&config, &inst, Some(&address)).unwrap();
        let mut doors = Doors::new(&env).unwrap();
        let key = ShieldedKey { asset: 1, pool: [1; 50], slack: [0; 2], floor: 1, epoch_slots: 10, out: None };
        let mut notes = Shielded::new(key, inst, address, 0);
        let mut leaves = Vec::new();
        for n in 0..=16u8 {
            if n != 0 {
                let note = DrgPool5Note { asset_id: [0; 32], amount: 1, owner_root: [5; 32], app_tag: [0; 32], salt: [n; 24] };
                let cm = note.commitment();
                doors.notes(&env, leaves.len() as u64, &[cm], n % 3 != 0);
                leaves.push(cm);
                notes = notes.shield(vec![note], n.into(), Opening { exits: vec![], keys: vec![address] }, 0).unwrap().after;
            }
            if !matches!(n, 0 | 3 | 4 | 15 | 16) {
                continue;
            }
            let mut oracle = Frontier::default();
            for cm in &leaves {
                oracle.push(cm).unwrap();
            }
            let mut clean = CleanAssociationTree::new(SETS_DEPTH).unwrap();
            let mut list = vec![];
            for (i, cm) in leaves.iter().enumerate() {
                if (i + 1) % 3 != 0 {
                    clean.insert_clean(i as u64, *cm).unwrap();
                    list.push(json!([i.to_string(), hex::encode(cm)]));
                }
            }
            let expected = serde_json::to_vec(&json!({
                "depth": SETS_DEPTH, "clean": list, "bad": [],
                "clean_root": hex::encode(clean.root()),
                "bad_gap_root": hex::encode(BadDepositGapTree::new(SETS_DEPTH).unwrap().root()),
                "scope": hex::encode(shielded_note::scope(&inst, &address)),
                "anchor": hex::encode(oracle.root()),
            })).unwrap();
            let restored = Shielded::restore(key, inst, address, 0, &leaves, notes.anchors().to_vec(), &[], 0).unwrap();
            let reopened = Doors::from_bytes(&env, &doors.to_bytes(), &leaves).unwrap();
            for (d, account) in [(&doors, &notes), (&reopened, &restored)] {
                assert_eq!(account.note_root(), oracle.root());
                assert_eq!(serde_json::to_vec(&d.sets(&env, account.note_root()).unwrap()).unwrap(), expected, "at {n}");
            }
        }
    }
}
