// SPDX-License-Identifier: AGPL-3.0-or-later
//! Credentials at the ledger's doors ([`panzk_zkvm::solana_squared::credentials`]), as every node keeps them: the issuer's list, the tags that acted, a poll's votes, and whom the
//! faucet owes.
//!
//! **Who checks.** The doors are an account of the ledger under a key of three programs: `credential_word`, `credential_leg` and `credential_pass`. The issuer's word, a vote, a claim and
//! a pass are each a leg of it, whose proof the closing of the batch takes in, so whoever checks the batch's proof has checked them. A credential acts once in a scope whichever node it
//! goes to (Lean `duplicate_refused`). The account commits to all that is here but for whom a claim names: the claims' log has it, and the entries of a batch say it.
//!
//! **The issuer** speaks by a [`Word`], which it signs and anybody may bring: more leaves of its list, those it has revoked, or the list of a new era. After a revocation no list from
//! before it counts, so whoever has a proof by one makes it again (`revoked_root_refused`).
//!
//! **A pass** lets one transaction in ([`Doors::pass`]). A program that finds the doors' account beside its own in its transaction has let in somebody with a credential
//! (`accompanied_only_by_pass`), and no setting of the network is for it.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use dsig_binfield::BinZkProfile;
use dsig_field::keccak::digest50_framed;
use dsig_solana_wire::ledger_run::{GENERATION, ZERO, compress};
use panzk_zkvm::solana_squared::Account;
use panzk_zkvm::solana_squared::credentials::{
    Admission, CredentialPolicy, Issuer, Presentation, ScopedActionBook, Standing, Venue, claim_machine, claim_subject, door, no_grants, pass_machine, pass_subject, scope_id,
    vote_subject,
};
use panzk_zkvm::solana_squared::evidence::OpenDoor;
use panzk_zkvm::solana_squared::shielded_note::{bytes, words};
use panzk_zkvm::solana_squared::step::closing::credential_door::{
    self, CredentialActCandidate, CredentialDoorMove, CredentialDoorState, CredentialDoorTerms,
    CredentialPassCandidate, CredentialWordCandidate, TAG_CRED_CLAIM, TAG_CRED_DOOR, credential_act_program,
    credential_pass_program, credential_word_program,
};
use panzk_zkvm::solana_squared::step::closing::directory::TagSet;
use panzk_zkvm::solana_squared::step::closing::{Place, ProvenKey};
use panzk_zkvm::solana_squared::step::{self, Keys, Ledger, Root, chain, home_of, narrow, tx_of, wide};
use panzk_zkvm::tab::{PqSignature, PqVerifierKey};
use panzk_zkvm::uniform_blind_vc::{IssuerEraHeartbeat, IssuerRootAttestation, QuadMerkleTree, UNIFORM_CRED_DEPTH, UNIFORM_VC_ATTRS, UniformBlindVcCircuit, vc_era_heartbeat_digest, issuer_pk_digest};
use panzk_zkvm::verifier_machine::Descriptor;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::book::{address_of, unhex};
use crate::config::decode_hex_exact;
use crate::wire::{BinReader, BinWriter};

type Hash = [u8; 32];

/// The schema of the issuer's credentials: age, region (ISO 3166-1), whether a person, whether accredited, the day of issue, and a serial number.
pub const SCHEMA: u64 = 0x5351_4944_0000_0001;
/// The leaves of the issuer's tree.
pub const MOST_PEOPLE: usize = 1 << (2 * UNIFORM_CRED_DEPTH);
/// The issuer's lists of an era that a presentation may be by: each enrollment makes another.
const LISTS: usize = 32;
pub const PROFILE: BinZkProfile = BinZkProfile::Standard128;
/// An ML-DSA-44 signature.
const SIGNATURE: usize = 2_420;
const WORD: &[u8] = b"solana-squared.issuer-word/v1";
/// Bytes of an entry of a batch's data, at most ([`Doors::apply`]).
pub const MOST_ENTRY: usize = 1 << 17;
/// Initial (and constant) commitment of the issuer's dedicated on-ledger one-time-key account.
pub const ISSUER_FRESH: Root = [u64::from_le_bytes(*b"ssqissur"), 0, 0, 0];

/// Deterministic seed for the issuer's on-ledger step one-time-key tree, derived from `issuer.key`.
pub fn issuer_step_seed(issuer_secret: &[u8; 32]) -> [u8; 32] {
    short(b"solana-squared.issuer-step-key/v1", &[issuer_secret])
}

/// First key and ledger address of the issuer's dedicated on-ledger step account.
pub fn issuer_account(issuer_secret: &[u8; 32]) -> (Root, Keys) {
    let first = Keys::new(issuer_step_seed(issuer_secret));
    let account = home_of(&first.vk(), None, &ISSUER_FRESH, 0);
    (account, first)
}

/// Generation keys of `issuer_acct` at `nonce`.
pub fn issuer_step_keys(issuer_secret: &[u8; 32], nonce: u64, choice: u32) -> Keys {
    Keys::of_generation(issuer_step_seed(issuer_secret), nonce / GENERATION, choice)
}

/// `[genesis_credentials]` of a network's manifest.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DoorsConfig {
    /// The issuer's ML-DSA-44 key.
    pub issuer_pubkey_hex: String,
    #[serde(default)]
    pub poll: PollConfig,
    /// Dedicated on-ledger one-time-key account of the issuer (co-signs `credential_word` moves).
    pub issuer_account_hex: String,
    /// Genesis one-time verifying key of `issuer_account_hex` (proven not a `ProvenKey` via `issuer_vk_pop_hex`).
    pub issuer_first_vk_hex: String,
    /// Leaf-1006 one-time proof-of-possession signature under `issuer_first_vk_hex` over
    /// `issuer_vk_pop_digest(issuer_acct, issuer_pk, inst)`, proving via Lean `provenKey_is_not_one`
    /// that `issuer_acct` is under a genuine signature key and never a `ProvenKey` (strictly
    /// between `CHANGE_FROM = 768` and `CHANGE_PLACES = 1007..=1022` / wind-out `LAST_KEY = 1023`).
    pub issuer_vk_pop_hex: String,
    /// Pinned 32-byte digest of `verifier/credential/verifier.desc`.
    pub cred_desc_hex: String,
    /// Pinned 32-byte digest of `verifier/credential_word/verifier.desc`.
    pub word_shape_hex: String,
    /// Pinned 32-byte digest of `verifier/credential_leg/verifier.desc`.
    pub act_shape_hex: String,
    /// Pinned 32-byte digest of `verifier/credential_pass/verifier.desc`.
    pub pass_shape_hex: String,
}

/// Maximum historical nullifier tags stored in a bound L1-proved credential door.
/// Enforced identically on admission (`act_bound`), replay (`apply`), serialization (`to_bytes`),
/// and deserialization (`from_bytes`) so a node can never write a state it cannot reload.
pub const MAX_BOUND_TAGS: usize = 1 << 16;

/// Leaf index used once off-ledger for proof-of-possession of `issuer_acct`'s genesis signature key
/// (strictly above `CHANGE_FROM = 768` so `issuer_acct` rotates before ever reaching it, and
/// strictly below `CHANGE_PLACES = 1007..=1022` and wind-out `LAST_KEY = 1023`).
pub const ISSUER_POP_LEAF: u64 = 1006;

/// Digest signed by `issuer_acct`'s genesis one-time key at leaf [`ISSUER_POP_LEAF`] to prove
/// `issuer_acct` is under a signature key (not a `ProvenKey`) for `(issuer_pk, inst)`.
pub fn issuer_vk_pop_digest(issuer_acct: &Root, issuer_pk: &Root, inst: &Root) -> Root {
    chain(&[[credential_door::TAG_CRED_WORD, ISSUER_POP_LEAF, 0, 0], *issuer_acct, *issuer_pk, *inst])
}

/// Pinned lane-18 bound credential door configuration (`ClosingBook` lane 18).
#[derive(Clone, Debug)]
pub struct BoundCredentials {
    pub terms: CredentialDoorTerms,
    pub word_shape: Root,
    pub act_shape: Root,
    pub pass_shape: Root,
    pub key: ProvenKey,
    pub account: Root,
    pub issuer_acct: Root,
    pub issuer_first_vk: Root,
    pub genesis_faucet_scope: Root,
    pub initial_commitment: Root,
}

impl BoundCredentials {
    pub fn initial_state(&self) -> CredentialDoorState {
        CredentialDoorState::genesis(self.terms, self.genesis_faucet_scope)
    }

    pub fn genesis_account(&self) -> (Root, Account) {
        (self.account, step::account(&self.key.bound_vk(), &self.initial_commitment))
    }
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
    pub poll: PollConfig,
    /// The doors' account and its key.
    pub bound: BoundCredentials,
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
    /// Those of the ledger `inst`.
    pub fn of(c: &DoorsConfig, inst: &Root) -> Result<Self, String> {
        if !(2..=16).contains(&c.poll.options.len()) {
            return Err("genesis_credentials.poll: a poll has 2 to 16 options".into());
        }
        let key = unhex("genesis_credentials.issuer_pubkey_hex", &c.issuer_pubkey_hex)?;
        let issuer = PqVerifierKey::mldsa44(key.clone()).map_err(|e| format!("genesis_credentials.issuer_pubkey_hex: {e:?}"))?;
        let words_bytes: Vec<u8> = inst.iter().flat_map(|w| w.to_le_bytes()).collect();
        let venue = |name: &[u8], must_show, shown| {
            Venue::from(CredentialPolicy {
                venue: short(b"solana-squared.credential-venue/v1", &[&words_bytes, name]),
                issuer: issuer.clone(),
                schema_id: SCHEMA,
                must_show,
                shown,
                range: (18, 150),
                association: None,
                profile: PROFILE,
            })
        };
        let person = [0, 0, 1, 0, 0, 0];
        let (faucet, polls) = (venue(b"faucet", 0b100, person), venue(b"poll", 0b100, person));
        let issuer_acct = words(&decode_hex_exact::<32>("genesis_credentials.issuer_account_hex", &c.issuer_account_hex)?);
        let issuer_first_vk = words(&decode_hex_exact::<32>("genesis_credentials.issuer_first_vk_hex", &c.issuer_first_vk_hex)?);
        let pop_sig = step::Signature::from_bytes(&unhex("genesis_credentials.issuer_vk_pop_hex", &c.issuer_vk_pop_hex)?)
            .ok_or("genesis_credentials.issuer_vk_pop_hex: malformed one-time signature")?;
        let issuer_pk = words(&issuer_pk_digest(&issuer));
        if home_of(&issuer_first_vk, None, &ISSUER_FRESH, 0) != issuer_acct {
            return Err("genesis_credentials.issuer_account_hex does not match issuer_first_vk_hex".into());
        }
        let pop_digest = issuer_vk_pop_digest(&issuer_acct, &issuer_pk, inst);
        if pop_sig.nonce != ISSUER_POP_LEAF || !step::sig_ok(&issuer_first_vk, ISSUER_POP_LEAF, &pop_digest, &pop_sig) {
            return Err("genesis_credentials.issuer_vk_pop_hex: issuer account key is not a valid one-time signature key".into());
        }
        let cred_desc = words(&decode_hex_exact::<32>("genesis_credentials.cred_desc_hex", &c.cred_desc_hex)?);
        let word_shape = words(&decode_hex_exact::<32>("genesis_credentials.word_shape_hex", &c.word_shape_hex)?);
        let act_shape = words(&decode_hex_exact::<32>("genesis_credentials.act_shape_hex", &c.act_shape_hex)?);
        let pass_shape = words(&decode_hex_exact::<32>("genesis_credentials.pass_shape_hex", &c.pass_shape_hex)?);
        if cred_desc != crate::core::credential_descriptor()?.digest()
            || word_shape != crate::core::credential_word_descriptor()?.digest()
            || act_shape != crate::core::credential_leg_descriptor()?.digest()
            || pass_shape != crate::core::credential_pass_descriptor()?.digest()
        {
            return Err("installed credential door verifier descriptors do not match network manifest".into());
        }
        panzk_zkvm::solana_squared::step::closing::ProgramCall::credential_registry(&[word_shape, act_shape, pass_shape])?;
        let poll_scope = scope_id(&polls.policy.venue, b"poll", c.poll.id);
        let genesis_faucet_scope = words(&scope_id(&faucet.policy.venue, b"faucet", 0));
        let terms = CredentialDoorTerms {
            schema_id: SCHEMA,
            must_show: polls.policy.must_show,
            range_lo: polls.policy.range.0,
            range_hi: polls.policy.range.1,
            num_options: c.poll.options.len() as u64,
            poll_id: c.poll.id,
            shown: polls.policy.shown,
            cred_desc,
            issuer_pk,
            issuer_acct,
            poll_scope: words(&poll_scope),
            poll_cap_root: words(&door(&polls.policy.venue).cap.cap_id()),
            faucet_cap_root: words(&door(&faucet.policy.venue).cap.cap_id()),
            reg_root: words(&no_grants()),
        };
        if !terms.valid() {
            return Err("invalid bound credential door terms".into());
        }
        let program_key = terms.proven_key([word_shape, act_shape, pass_shape]);
        let initial_commitment = CredentialDoorState::genesis(terms, genesis_faucet_scope).commitment();
        let account = home_of(&program_key.bound_vk(), None, &initial_commitment, 0);
        let bound = BoundCredentials {
            terms,
            word_shape,
            act_shape,
            pass_shape,
            key: program_key,
            account,
            issuer_acct,
            issuer_first_vk,
            genesis_faucet_scope,
            initial_commitment,
        };
        Ok(DoorsEnv { key, issuer, inst: words_bytes.try_into().expect("32 bytes"), faucet, polls, poll: c.poll.clone(), bound })
    }

    pub fn has_proved_credentials(&self, ledger: &Ledger) -> bool {
        ledger.get(&self.bound.account).and_then(Account::as_vk).is_some_and(|a| a.vk == wide(&self.bound.key.bound_vk()))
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
        short(b"solana-squared.doors-policy/v1", &[&self.faucet.digest(), &self.polls.digest(), &poll])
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
            number, era, from, leaves: rest.is_empty().then(|| leaves.to_vec())?, gone: r.u64_vec(MOST_PEOPLE)?, root: r.fixed()?,
            attested: r.vec(SIGNATURE)?, heartbeat: r.vec(SIGNATURE)?, signature: r.vec(SIGNATURE)?,
        };
        r.is_empty().then_some(w)
    }

    /// The word with which `issuer` has the ledger's list be `list` in its era. `None` where that is so.
    pub fn next(issuer: &mut Issuer, at: &Told, inst: &Root, list: &[Hash]) -> Result<Option<Self>, String> {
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
        if same && at.words != 0 && gone.is_empty() && list.len() == had.len() {
            return Ok(None);
        }
        let root = tree_of(list)?.root();
        let (attestation, heartbeat) = issuer.word_for(root)?;
        let mut w = Word {
            number: at.words, era, from: had.len() as u64, leaves: list[had.len()..].to_vec(), gone, root, attested: signed(attestation.signature), heartbeat: signed(heartbeat.signature),
            signature: vec![],
        };
        let inst: Vec<u8> = inst.iter().flat_map(|w| w.to_le_bytes()).collect();
        w.signature = signed(issuer.sign(WORD, &w.digest(&inst.try_into().expect("32 bytes")))?);
        Ok(Some(w))
    }
}

/// Bound on-ledger door and issuer-account metadata for `Office` to co-sign `credential_word`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ToldBound {
    pub door_account: Hash,
    pub door_era: u64,
    pub door_cred_root: Hash,
    pub door_faucet_scope: Hash,
    pub faucet_venue: Hash,
    pub issuer_account: Hash,
    pub issuer_nonce: u64,
    pub issuer_vk: Hash,
    pub slot: u64,
}

/// Of the ledger's state, what the issuer goes on from.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Told {
    pub words: u64,
    pub era: u64,
    pub leaves: Vec<Hash>,
    pub bound: ToldBound,
}

/// One-time step signature of `issuer_acct` co-signing `credential_word` (`[door_acct, issuer_acct]`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IssuerWordAuth {
    pub until: u64,
    pub signature_hex: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub next_vk_hex: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub change_sig_hex: Option<String>,
}

// --- What somebody does at a door ---

/// An action at a door.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "is", rename_all = "snake_case")]
pub enum DoorAct {
    /// [`Word::to_bytes`], and what the issuer's account signs of the leg beside the doors'.
    Word { word_hex: String, issuer_auth: IssuerWordAuth },
    /// Have the faucet owe `to_hex` its payment of the day `window`.
    Claim { window: u64, to_hex: String, admission_hex: String },
    Vote { poll: u64, choice: u64, admission_hex: String },
}

/// What an action or a batch changed here, without the proofs: whoever has these has the state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Entry {
    Word(Box<Word>),
    Claimed { window: u64, to: Hash, tag: Hash },
    Voted { choice: u64, tag: Hash },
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
        }
        w.finish()
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = BinReader::new(b);
        let e = match r.u8()? {
            0 => return Some(Entry::Word(Box::new(Word::from_bytes(r.0)?))),
            1 => Entry::Claimed { window: r.u64()?, to: r.fixed()?, tag: r.fixed()? },
            2 => Entry::Voted { choice: r.u64()?, tag: r.fixed()? },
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

/// The doors between two batches.
#[derive(Clone)]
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
    /// On-ledger bound `CredentialDoorState` mirror (`ClosingBook` lane 18).
    leg_claims_count: u64,
    leg_cred_root: Root,
    leg_faucet_scope: Root,
    leg_claims_root: Root,
    leg_tags: TagSet,
    leg_tag_keys: Vec<(Root, Root)>,
}

impl std::fmt::Debug for Doors {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Doors")
            .field("words", &self.words)
            .field("era", &self.era)
            .field("leaves_len", &self.leaves.len())
            .field("votes", &self.votes)
            .field("leg_claims_count", &self.leg_claims_count)
            .finish()
    }
}

impl Doors {
    pub fn new(env: &DoorsEnv) -> Result<Self, String> {
        Ok(Doors {
            words: 0, era: 0, leaves: vec![], attested: vec![], lists: VecDeque::new(), book: ScopedActionBook::default(), votes: vec![0; env.poll.options.len()], claims: BTreeMap::new(),
            leg_claims_count: 0,
            leg_cred_root: ZERO,
            leg_faucet_scope: words(&env.faucet_scope(0)),
            leg_claims_root: ZERO,
            leg_tags: TagSet::default(),
            leg_tag_keys: vec![],
        })
    }

    pub fn door_state(&self, b: &BoundCredentials) -> CredentialDoorState {
        let mut tally = [0u64; 16];
        for (i, &v) in self.votes.iter().enumerate() {
            tally[i] = v;
        }
        CredentialDoorState {
            terms: b.terms,
            era: self.era,
            claims_count: self.leg_claims_count,
            cred_root: self.leg_cred_root,
            faucet_scope: self.leg_faucet_scope,
            tally,
            claims_root: self.leg_claims_root,
            tags: self.leg_tags.clone(),
        }
    }

    pub fn leg_commitment(&self, b: &BoundCredentials) -> Root {
        self.door_state(b).commitment()
    }

    /// Of all that is here (`DeskState::same_as`).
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
    }

    /// All of it.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = BinWriter::new();
        self.write_lists(&mut w);
        w.bytes(&self.book.to_bytes());
        self.write_acts(&mut w);
        assert!(self.leg_tag_keys.len() <= MAX_BOUND_TAGS, "bound credential door exceeded MAX_BOUND_TAGS");
        w.u64(self.leg_claims_count);
        w.fixed(&bytes(&self.leg_cred_root));
        w.fixed(&bytes(&self.leg_faucet_scope));
        w.fixed(&bytes(&self.leg_claims_root));
        w.u32(self.leg_tag_keys.len() as u32);
        for (scope, tag) in &self.leg_tag_keys {
            w.fixed(&bytes(scope));
            w.fixed(&bytes(tag));
        }
        w.finish()
    }

    /// Read [`Self::to_bytes`].
    pub fn from_bytes(env: &DoorsEnv, b: &[u8]) -> Option<Self> {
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
        d.leg_claims_count = r.u64()?;
        d.leg_cred_root = words(&r.fixed()?);
        d.leg_faucet_scope = words(&r.fixed()?);
        d.leg_claims_root = words(&r.fixed()?);
        let count = r.u32()? as usize;
        if count > MAX_BOUND_TAGS {
            return None;
        }
        let mut tags = TagSet::default();
        let mut keys = Vec::with_capacity(count);
        for _ in 0..count {
            let scope = words(&r.fixed()?);
            let tag = words(&r.fixed()?);
            let (next, _) = tags.insert(scope, tag).ok()?;
            tags = next;
            keys.push((scope, tag));
        }
        d.leg_tags = tags;
        d.leg_tag_keys = keys;
        r.is_empty().then_some(d)
    }

    /// What the issuer goes on from, where the ledger has its account and the doors'.
    pub fn told(&self, env: &DoorsEnv, ledger: &Ledger) -> Result<Told, String> {
        let b = &env.bound;
        let issuer = ledger.get(&b.issuer_acct).and_then(Account::as_vk).filter(|_| env.has_proved_credentials(ledger)).ok_or("the ledger has no account of the doors")?;
        let st = self.door_state(b);
        Ok(Told {
            words: self.words,
            era: self.era,
            leaves: self.leaves.clone(),
            bound: ToldBound {
                door_account: address_of(&b.account),
                door_era: st.era,
                door_cred_root: bytes(&st.cred_root),
                door_faucet_scope: bytes(&st.faucet_scope),
                faucet_venue: env.faucet.policy.venue,
                issuer_account: address_of(&b.issuer_acct),
                issuer_nonce: issuer.nonce,
                issuer_vk: address_of(&narrow(&issuer.vk).ok_or("the issuer's key")?),
                slot: ledger.slot,
            },
        })
    }

    // --- The rules ---

    /// The doors, open for this era, by which the ledger's other accounts can ask for a credential.
    pub fn open(&self, env: &DoorsEnv) -> Vec<OpenDoor> {
        let venues = [&env.faucet, &env.polls].into_iter();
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
                let attested = IssuerRootAttestation { issuer_vk: env.issuer.clone(), issuer_epoch: w.era, cred_root: w.root, signature: PqSignature::MlDsa44(w.attested.clone()) };
                attested.verify(&env.issuer).map_err(why)?;
                next.lists.push_back(List { root: w.root, heartbeat: w.heartbeat.clone() });
                (next.words, next.era, next.attested) = (self.words + 1, w.era, w.attested.clone());
                next.heartbeats(env).last().expect("it was pushed").verify(&env.issuer, None).map_err(why)?;
                if next.lists.len() > LISTS {
                    next.lists.pop_front();
                }
                next.leg_cred_root = words(&w.root);
                next.leg_faucet_scope = words(&env.faucet_scope(w.era));
                *self = next;
            }
            Entry::Claimed { window, to, tag } => {
                if self.leg_tag_keys.len() >= MAX_BOUND_TAGS {
                    return Err("the credential door has reached its tag capacity".into());
                }
                let scope = env.faucet_scope(*window);
                self.book.act(&scope, tag).map_err(|e| e.to_string())?;
                self.claims.insert(*tag, (*window, *to));
                let tag_w = self.spend(&scope, tag)?;
                self.leg_claims_count = self.leg_claims_count.checked_add(1).ok_or("claims counter overflow")?;
                let entry = chain(&[[TAG_CRED_CLAIM, *window, 0, 0], words(to), tag_w]);
                self.leg_claims_root = compress(&self.leg_claims_root, &entry);
            }
            Entry::Voted { choice, tag } => {
                if self.leg_tag_keys.len() >= MAX_BOUND_TAGS {
                    return Err("the credential door has reached its tag capacity".into());
                }
                let votes = usize::try_from(*choice).ok().and_then(|c| self.votes.get_mut(c)).ok_or("the poll has no such option")?;
                let scope = env.poll_scope();
                self.book.act(&scope, tag).map_err(|e| e.to_string())?;
                *votes = votes.checked_add(1).ok_or("vote tally overflow")?;
                self.spend(&scope, tag)?;
            }
        }
        Ok(())
    }

    /// Write down that the credential of `tag` has acted in `scope`.
    fn spend(&mut self, scope: &Hash, tag: &Hash) -> Result<Root, String> {
        let (scope, tag) = (words(scope), words(tag));
        self.leg_tags = self.leg_tags.insert(scope, tag).map_err(|_| "This credential has already acted in this scope")?.0;
        self.leg_tag_keys.push((scope, tag));
        Ok(tag)
    }

    /// Prepared lane-18 bound credential door transition (`credential_word` or `credential_leg`).
    pub fn act(
        &mut self,
        env: &DoorsEnv,
        a: &DoorAct,
        inst: Root,
        nonce: u64,
        slot: u64,
        cred_desc: &Descriptor,
    ) -> Result<(Entry, Value, BoundDoorPrepared), String> {
        let b = &env.bound;
        let before_state = self.door_state(b);
        match a {
            DoorAct::Word { word_hex, issuer_auth } => {
                let auth = issuer_auth.clone();
                let w = Word::from_bytes(&unhex("a word", word_hex)?).ok_or("not an issuer's word")?;
                let cand = CredentialWordCandidate::prepare(
                    &before_state,
                    b.account,
                    inst,
                    nonce,
                    slot,
                    w.era,
                    words(&w.root),
                    words(&env.faucet_scope(w.era)),
                )
                .map_err(|e| format!("credential_word candidate: {e:?}"))?;
                cand.execute(credential_word_program()).map_err(|e| format!("credential_word execute: {e:?}"))?;
                let e = Entry::Word(Box::new(w));
                self.apply(env, &e)?;
                if self.leg_commitment(b) != cand.after.commitment() {
                    return Err("credential_word post-state mismatch".into());
                }
                let told = json!({ "era": dec(self.era) });
                Ok((e, told, BoundDoorPrepared::Word(Box::new(cand), auth)))
            }
            DoorAct::Claim { window, to_hex, admission_hex } => {
                if self.leg_tag_keys.len() >= MAX_BOUND_TAGS {
                    return Err("the credential door has reached its tag capacity".into());
                }
                if *window != self.era {
                    return Err("the claim is for another day than this".into());
                }
                let to = decode_hex_exact("to", to_hex)?;
                let subject = claim_subject(b"faucet", *window, &to);
                let scope = env.faucet_scope(*window);
                let binding = credential_door::claim_binding(inst, b.account, *window, words(&to), words(&scope));
                let a_dec = Admission::from_bytes(&unhex("admission", admission_hex)?).ok_or("not an admission")?;
                let latest: Vec<IssuerEraHeartbeat> = self.heartbeats(env).into_iter().last().into_iter().collect();
                let s = Standing { heartbeats: &latest, wheel: None, era: self.era, slot, sets: None };
                let admitted = claim_machine(&env.faucet, &s, &mut self.book.clone(), b"faucet", *window, &subject, &bytes(&binding), &a_dec)
                    .map_err(|e| e.to_string())?;
                let Presentation::UniformBlindMachine(pres) = &a_dec.presentation else {
                    return Err("bound credential doors require a Common128 machine presentation".into());
                };
                let salt = chain(&[[TAG_CRED_DOOR, nonce, 0, 0], binding]);
                let tx = tx_of(&salt, &[], std::iter::once(b.account));
                let place = Place { tx, nonce, slot, key: b.account, inst };
                let circuit = UniformBlindVcCircuit::load().map_err(|e| format!("{e:?}"))?;
                let cand = CredentialActCandidate::prepare(
                    &before_state,
                    place,
                    salt,
                    CredentialDoorMove::Claim { to: words(&to) },
                    &circuit,
                    &pres.statement,
                    &pres.proof,
                    cred_desc,
                )
                .map_err(|e| format!("credential_leg claim candidate: {e:?}"))?;
                cand.execute(credential_act_program()).map_err(|e| format!("credential_leg claim execute: {e:?}"))?;
                let e = Entry::Claimed { window: *window, to, tag: admitted.tag };
                self.apply(env, &e)?;
                if self.leg_commitment(b) != cand.after.commitment() {
                    return Err("credential_leg claim post-state mismatch".into());
                }
                let told = json!({ "tag": hex::encode(admitted.tag) });
                Ok((e, told, BoundDoorPrepared::Act(Box::new(cand), salt)))
            }
            DoorAct::Vote { poll, choice, admission_hex } => {
                if self.leg_tag_keys.len() >= MAX_BOUND_TAGS {
                    return Err("the credential door has reached its tag capacity".into());
                }
                if *poll != env.poll.id {
                    return Err("this poll is not open".into());
                }
                if *choice >= self.votes.len() as u64 {
                    return Err("the poll has no such option".into());
                }
                let subject = vote_subject(*poll, *choice);
                let scope = env.poll_scope();
                let binding = credential_door::vote_binding(inst, b.account, *poll, *choice, words(&scope));
                let a_dec = Admission::from_bytes(&unhex("admission", admission_hex)?).ok_or("not an admission")?;
                let latest: Vec<IssuerEraHeartbeat> = self.heartbeats(env).into_iter().last().into_iter().collect();
                let s = Standing { heartbeats: &latest, wheel: None, era: self.era, slot, sets: None };
                let admitted = claim_machine(&env.polls, &s, &mut self.book.clone(), b"poll", *poll, &subject, &bytes(&binding), &a_dec)
                    .map_err(|e| e.to_string())?;
                let Presentation::UniformBlindMachine(pres) = &a_dec.presentation else {
                    return Err("bound credential doors require a Common128 machine presentation".into());
                };
                let salt = chain(&[[TAG_CRED_DOOR, nonce, 0, 0], binding]);
                let tx = tx_of(&salt, &[], std::iter::once(b.account));
                let place = Place { tx, nonce, slot, key: b.account, inst };
                let circuit = UniformBlindVcCircuit::load().map_err(|e| format!("{e:?}"))?;
                let cand = CredentialActCandidate::prepare(
                    &before_state,
                    place,
                    salt,
                    CredentialDoorMove::Vote { choice: *choice },
                    &circuit,
                    &pres.statement,
                    &pres.proof,
                    cred_desc,
                )
                .map_err(|e| format!("credential_leg vote candidate: {e:?}"))?;
                cand.execute(credential_act_program()).map_err(|e| format!("credential_leg vote execute: {e:?}"))?;
                let e = Entry::Voted { choice: *choice, tag: admitted.tag };
                self.apply(env, &e)?;
                if self.leg_commitment(b) != cand.after.commitment() {
                    return Err("credential_leg vote post-state mismatch".into());
                }
                let told = json!({ "tag": hex::encode(admitted.tag), "tally": self.votes });
                Ok((e, told, BoundDoorPrepared::Act(Box::new(cand), salt)))
            }
        }
    }

    /// The leg of the doors in the transaction at `place`, which a holder of a credential approves until `until` ([`crate::wire::AcrossProof::Pass`]). It changes nothing here.
    pub fn pass(&self, env: &DoorsEnv, place: Place, until: u64, admission_hex: &str, cred_desc: &Descriptor) -> Result<BoundDoorPrepared, String> {
        let a = Admission::from_bytes(&unhex("a pass", admission_hex)?).ok_or("not a pass")?;
        let latest: Vec<IssuerEraHeartbeat> = self.heartbeats(env).into_iter().last().into_iter().collect();
        let s = Standing { heartbeats: &latest, wheel: None, era: self.era, slot: place.slot, sets: None };
        let binding = credential_door::pass_binding(place.inst, place.key, place.tx, until);
        pass_machine(&env.polls, &s, &pass_subject(&bytes(&place.tx), until), &bytes(&binding), &a).map_err(|e| e.to_string())?;
        let Presentation::UniformBlindMachine(shown) = &a.presentation else {
            return Err("a pass is a recursive Common128 presentation".into());
        };
        let circuit = UniformBlindVcCircuit::load().map_err(|e| format!("{e:?}"))?;
        let cand = CredentialPassCandidate::prepare(&self.door_state(&env.bound), place, until, &circuit, &shown.statement, &shown.proof, cred_desc)
            .map_err(|e| format!("the pass is of another transaction or its slot is over: {e:?}"))?;
        cand.execute(credential_pass_program()).map_err(|e| format!("credential_pass execute: {e:?}"))?;
        Ok(BoundDoorPrepared::Pass(Box::new(cand)))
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
            "account": hex::encode(address_of(&env.bound.account)), "issuer": hex::encode(&env.key), "schema": dec(SCHEMA), "era": dec(self.era), "enrolled": self.leaves.iter().filter(|l| **l != [0; 32]).count(),
            "venues": { "faucet": policy(&env.faucet.policy), "poll": policy(&env.polls.policy) },
            "faucet": { "window": dec(self.era), "lamports": null, "acted": self.book.count(&env.faucet_scope(self.era)) },
            "poll": {
                "id": dec(env.poll.id), "question": env.poll.question, "options": env.poll.options, "tally": self.votes, "acted": self.book.count(&env.poll_scope()),
            },
        })
    }

    /// Find our own leaf locally after replaying the published entries. No
    /// address, leaf index or blinding factor goes to the node for a pass.
    pub(crate) fn held(&self, env: &DoorsEnv, attrs: Attributes, blind: [u64; 3]) -> Result<panzk_zkvm::solana_squared::credentials::Credential, String> {
        use panzk_zkvm::uniform_blind_vc::{vc_held_leaf, vc_hold};
        let tree = tree_of(&self.leaves)?;
        let attestation = IssuerRootAttestation {
            issuer_vk: env.issuer.clone(), issuer_epoch: self.era, cred_root: tree.root(), signature: PqSignature::MlDsa44(self.attested.clone()),
        };
        attestation.verify(&env.issuer).map_err(why)?;
        let leaf = vc_held_leaf(SCHEMA, self.era, &issuer_pk_digest(&env.issuer), &attrs, &vc_hold(&blind));
        let i = self.leaves.iter().position(|l| *l == leaf).ok_or("credential absent from the settled issuer list")?;
        Ok(panzk_zkvm::solana_squared::credentials::Credential {
            schema_id: SCHEMA, attrs, blind, slot: i as u64, path: tree.path(i).map_err(why)?, attestation,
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

    /// `GET /credentials/claim/<tag>`: whom the faucet owes for a tag.
    pub fn claimed(&self, tag: &Hash) -> Result<Value, String> {
        let (window, to) = self.claims.get(tag).ok_or("nobody claimed under this tag")?;
        Ok(json!({ "window": dec(*window), "to": hex::encode(to) }))
    }
}

/// Prepared lane-18 proof candidate emitted by [`Doors::act`].
pub enum BoundDoorPrepared {
    Word(Box<CredentialWordCandidate>, IssuerWordAuth),
    Act(Box<CredentialActCandidate>, Root),
    /// A leg among others of somebody's transaction, which leaves the account as it is.
    Pass(Box<CredentialPassCandidate>),
}

/// The leaf of nobody, for a list ([`Word::next`]).
pub const NOBODY: Hash = [0; 32];

/// The attributes of a credential, as the issuer's schema has them.
pub type Attributes = [u64; UNIFORM_VC_ATTRS];
