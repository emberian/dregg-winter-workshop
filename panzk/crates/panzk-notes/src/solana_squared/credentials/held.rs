// SPDX-License-Identifier: AGPL-3.0-or-later
//! A credential as its holder keeps it, what a venue asks of it, and what a holder's prover is given.
//!
//! The browser wallet (`dreggference/web/wallet-ext/wallet-wasm`) includes this file, so the scopes, the tags and the bindings it shows
//! its user are those a receiver checks. It needs hashes alone. `proofs.rs` makes the proofs, on the same device
//! (`prover-wasm`), from a [`Presenting`], a [`GatedSpend`], a [`GatedMerge`] or [`HeldNotes`] in bytes.

use dsig_binfield::BinZkProfile;
use zeroize::Zeroizing;

use super::Digest;
use super::shielded_note::{ConsolidateJob, Hash, Job};
use crate::bushel_host::digest50;
use crate::tab::{PqSignature, PqVerifierKey};
use crate::uniform_blind_vc::{IssuerRootAttestation, QuadAuthStep, UNIFORM_CRED_DEPTH, UNIFORM_VC_ATTRS, issuer_pk_digest, vc_held_leaf, vc_hold, vc_scope_nullifier};
use crate::wire::{WireError, WireReader, WireWriter};

pub(super) fn short(d: &Digest) -> Hash {
    d[..32].try_into().expect("32 bytes")
}

// --- What a venue asks ---

/// What a venue asks of whoever comes to it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CredentialPolicy {
    /// The venue's name: its capability and its scopes come from it.
    pub venue: Hash,
    pub issuer: PqVerifierKey,
    pub schema_id: u64,
    /// The attributes that must be shown, a bit each, and what each of them must be.
    pub must_show: u64,
    pub shown: [u64; UNIFORM_VC_ATTRS],
    /// Bounds the first attribute must be proved within.
    pub range: (u64, u64),
    /// The depth of the venue's association sets, if a spend must show its note innocent by them.
    pub association: Option<usize>,
    pub profile: BinZkProfile,
}

impl CredentialPolicy {
    pub fn digest(&self) -> Digest {
        let PqVerifierKey::MlDsa44 { public_key } = &self.issuer else { return [0; 50] };
        let shown: Vec<u8> = self.shown.iter().flat_map(|a| a.to_le_bytes()).collect();
        let numbers = [self.schema_id, self.must_show, self.range.0, self.range.1, self.association.map_or(0, |d| d as u64 + 1), self.profile.id().into()];
        let numbers: Vec<u8> = numbers.iter().flat_map(|n| n.to_le_bytes()).collect();
        digest50(b"solana-squared.credential-policy/v1", &[&self.venue, public_key, &shown, &numbers])
    }
}

/// Trade presentations use zero scope and publish no credential-specific tag. A door that permits one act per credential uses a nonzero scope.
pub const UNLINKABLE_TRADE_SCOPE: Hash = [0u8; 32];

/// A venue's name for one thing that a credential does once: `kind` in the window `window`.
pub fn scope_id(venue: &Hash, kind: &[u8], window: u64) -> Hash {
    short(&digest50(b"solana-squared.credential-scope/v1", &[venue, kind, &window.to_le_bytes()]))
}

/// What a presentation's proof and signature are bound to: the policy, the scope and what it is for.
pub fn context(policy: &CredentialPolicy, scope: &Hash, subject: &Hash) -> Vec<u8> {
    [&b"solana-squared.credential/v1"[..], &policy.digest(), scope, subject].concat()
}

/// What the proof of a claim is for: what is done once, `kind` in the window `window`, and the address that is paid.
pub fn claim_subject(kind: &[u8], window: u64, to: &Hash) -> Hash {
    short(&digest50(b"solana-squared.credential-claim/v1", &[kind, &window.to_le_bytes(), to]))
}

/// Domain tags for bound `SolanaSquaredCredentialLeg` (`CredentialDoor`) action bindings.
pub const TAG_CRED_VOTE: u64 = 0x5353_5143_564f_5431;  // "SSQCVOT1"
pub const TAG_CRED_CLAIM: u64 = 0x5353_5143_434c_4d31; // "SSQCCLM1"

/// What the proof of a vote is for: the poll, and the option that is chosen, by its place.
pub fn vote_subject(poll: u64, choice: u64) -> Hash {
    short(&digest50(b"solana-squared.credential-vote/v1", &[&poll.to_le_bytes(), &choice.to_le_bytes()]))
}

// --- A credential ---

/// A credential as its holder keeps it. All of it but the roots stays on the holder's device.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Credential {
    pub schema_id: u64,
    pub attrs: [u64; UNIFORM_VC_ATTRS],
    pub blind: [u64; 3],
    pub slot: u64,
    pub path: Vec<QuadAuthStep>,
    /// The issuer's word that the tree with this root is its tree of the epoch.
    pub attestation: IssuerRootAttestation,
}

impl Credential {
    /// The tag of this credential in `scope` (`[0; 32]` in [`UNLINKABLE_TRADE_SCOPE`]).
    pub fn tag(&self, scope: &Hash) -> Hash {
        if *scope == UNLINKABLE_TRADE_SCOPE {
            UNLINKABLE_TRADE_SCOPE
        } else {
            vc_scope_nullifier(self.schema_id, &self.blind, scope)
        }
    }

    pub fn leaf(&self) -> Hash {
        vc_held_leaf(self.schema_id, self.attestation.issuer_epoch, &issuer_pk_digest(&self.attestation.issuer_vk), &self.attrs, &vc_hold(&self.blind))
    }
}

/// The roots of a venue's association sets, as their publisher has them now.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sets {
    pub clean_root: Hash,
    pub bad_gap_root: Hash,
}

/// A venue's association sets in full, in the order their publisher made them: who has them makes the paths of a note alone, and
/// asks nobody about it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SetLists {
    pub depth: usize,
    /// The place in the account's tree and the commitment of each note that is clean.
    pub clean: Vec<(u64, Hash)>,
    /// The places of the notes that are bad.
    pub bad: Vec<u64>,
}

// --- What a holder's prover is given ---

/// Make a presentation (`present` or `present_machine`) without a port.
#[derive(Clone, Debug)]
pub struct Presenting {
    pub policy: CredentialPolicy,
    pub credential: Credential,
    pub scope: Hash,
    pub subject: Hash,
    /// The proof's randomness.
    pub entropy: Hash,
    /// When `Some`, prove under `Common128` (`CanopyPaths`, `BinExt192`) bound to
    /// `UniformBlindVcCircuit::machine_context(&binding)` for L1-proved `ClosingBook` lane 18.
    pub bound_binding: Option<Hash>,
}

/// Prove a spend and what a gated venue asks with it (`admission_for_spend`). The randomness of all is the spend's seed.
#[derive(Clone, Debug)]
pub struct GatedSpend {
    pub policy: CredentialPolicy,
    pub credential: Credential,
    pub sets: Option<SetLists>,
    pub spend: Job,
}

/// Prove a consolidation and what a gated venue asks with it (`admission_for_merge`). The randomness of all is the consolidation's seed.
#[derive(Clone, Debug)]
pub struct GatedMerge {
    pub policy: CredentialPolicy,
    pub credential: Credential,
    pub sets: Option<SetLists>,
    pub merge: ConsolidateJob,
}

/// Show notes that are held innocent (`Innocence::prove`) to who knows `memo`. Each is a spend under the reader's scope that is of nothing and is
/// never made.
#[derive(Clone, Debug)]
pub struct HeldNotes {
    pub memo: Hash,
    pub sets: SetLists,
    pub notes: Vec<Job>,
    /// Whole-note openings proved against their singleton `(leaf_index, commitment)` depth-2 association tree.
    pub opened: Vec<Job>,
    /// Proof-of-Innocence mode: `0` = CleanInclusion, `1` = BadGapExclusion, `2` = Both (default).
    pub mode: u8,
}

/// What a reader who has an innocence of a held note has its proofs checked by (`Innocence::check_held`). Nothing in it is secret.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HeldCheck {
    pub profile: BinZkProfile,
    pub depth: usize,
    pub sets: Sets,
    pub scope: Hash,
    pub anchor: Hash,
    pub memo: Hash,
    /// The note's name under the scope.
    pub name: Hash,
    /// `Innocence::to_bytes`.
    pub innocence: Vec<u8>,
    /// Proof-of-Innocence mode: `0` = CleanInclusion, `1` = BadGapExclusion, `2` = Both (default).
    pub mode: u8,
}

/// The most items of an association set: those of a tree of depth 12.
const MOST: usize = 1 << 24;

/// A writer with room for all of it at once: no copy with a secret is left behind.
fn writer(tag: &[u8; 8], room: usize) -> WireWriter {
    let mut w = WireWriter { bytes: Vec::with_capacity(room) };
    w.raw(tag);
    w
}

fn reader<'a>(tag: &[u8; 8], b: &'a [u8]) -> Result<WireReader<'a>, WireError> {
    WireReader::new(b.strip_prefix(tag).ok_or(WireError::Invalid("the kind of job"))?)
}

fn put_profile(w: &mut WireWriter, p: BinZkProfile) {
    w.u8(p.id());
}

fn get_profile(r: &mut WireReader<'_>) -> Result<BinZkProfile, WireError> {
    BinZkProfile::from_id(r.u8()?).ok_or(WireError::Invalid("a proof profile"))
}

fn put_key(w: &mut WireWriter, k: &PqVerifierKey) {
    // A key of another scheme is written as none, and read as no key.
    w.blob(if let PqVerifierKey::MlDsa44 { public_key } = k { public_key } else { &[] });
}

fn get_key(r: &mut WireReader<'_>) -> Result<PqVerifierKey, WireError> {
    PqVerifierKey::mldsa44(r.blob(1 << 12)?.to_vec()).map_err(|_| WireError::Invalid("an ML-DSA-44 key"))
}

fn words<const N: usize>(r: &mut WireReader<'_>) -> Result<[u64; N], WireError> {
    Ok(r.words(N)?.try_into().expect("as many words"))
}

fn put_policy(w: &mut WireWriter, p: &CredentialPolicy) {
    w.raw(&p.venue);
    put_key(w, &p.issuer);
    w.words(&[p.schema_id, p.must_show]);
    w.words(&p.shown);
    w.words(&[p.range.0, p.range.1, p.association.map_or(0, |d| d as u64 + 1)]);
    put_profile(w, p.profile);
}

fn get_policy(r: &mut WireReader<'_>) -> Result<CredentialPolicy, WireError> {
    let (venue, issuer) = (r.arr()?, get_key(r)?);
    let [schema_id, must_show] = words(r)?;
    let shown = words(r)?;
    let [low, high, depth] = words(r)?;
    let association = depth.checked_sub(1).map(|d| usize::try_from(d).map_err(|_| WireError::Limit("the depth of a set"))).transpose()?;
    Ok(CredentialPolicy { venue, issuer, schema_id, must_show, shown, range: (low, high), association, profile: get_profile(r)? })
}

fn put_credential(w: &mut WireWriter, c: &Credential) {
    w.u64(c.schema_id);
    w.words(&c.attrs);
    w.words(&c.blind);
    w.u64(c.slot);
    w.u32(c.path.len() as u32);
    for s in &c.path {
        w.u8(s.pos);
        w.raw(s.children.as_flattened());
    }
    put_key(w, &c.attestation.issuer_vk);
    w.u64(c.attestation.issuer_epoch);
    w.raw(&c.attestation.cred_root);
    w.blob(if let PqSignature::MlDsa44(s) = &c.attestation.signature { s } else { &[] });
}

fn get_credential(r: &mut WireReader<'_>) -> Result<Credential, WireError> {
    let (schema_id, attrs, blind, slot) = (r.u64()?, words(r)?, words(r)?, r.u64()?);
    let step = |r: &mut WireReader<'_>| Ok(QuadAuthStep { pos: r.u8()?, children: [r.arr()?, r.arr()?, r.arr()?, r.arr()?] });
    let path = (0..r.count(129, UNIFORM_CRED_DEPTH)?).map(|_| step(r)).collect::<Result<_, WireError>>()?;
    let attestation =
        IssuerRootAttestation { issuer_vk: get_key(r)?, issuer_epoch: r.u64()?, cred_root: r.arr()?, signature: PqSignature::MlDsa44(r.blob(1 << 12)?.to_vec()) };
    Ok(Credential { schema_id, attrs, blind, slot, path, attestation })
}

fn put_sets(w: &mut WireWriter, s: &SetLists) {
    w.usize(s.depth);
    w.u32(s.clean.len() as u32);
    for (at, cm) in &s.clean {
        w.u64(*at);
        w.raw(cm);
    }
    w.u32(s.bad.len() as u32);
    w.words(&s.bad);
}

fn get_sets(r: &mut WireReader<'_>) -> Result<SetLists, WireError> {
    let depth = r.usize()?;
    let clean = (0..r.count(40, MOST)?).map(|_| Ok((r.u64()?, r.arr()?))).collect::<Result<_, WireError>>()?;
    let n = r.count(8, MOST)?;
    Ok(SetLists { depth, clean, bad: r.words(n)? })
}

/// Room for a policy, a credential and a spend.
const ROOM: usize = 16 << 10;

impl SetLists {
    fn room(&self) -> usize {
        40 * self.clean.len() + 8 * self.bad.len() + 16
    }
}

fn put_job(w: &mut WireWriter, j: &Job) -> Option<()> {
    w.blob(&j.to_bytes()?);
    Some(())
}

fn get_job(r: &mut WireReader<'_>) -> Result<Job, WireError> {
    Job::from_bytes(r.blob(1 << 12)?).ok_or(WireError::Invalid("a spend to prove"))
}

impl Presenting {
    pub const TAG: &'static [u8; 8] = b"SSQPRES1";
    pub const MACHINE_TAG: &'static [u8; 8] = b"SSQPRSM1";

    pub fn to_bytes(&self) -> Zeroizing<Vec<u8>> {
        let tag = if self.bound_binding.is_some() { Self::MACHINE_TAG } else { Self::TAG };
        let mut w = writer(tag, ROOM);
        put_policy(&mut w, &self.policy);
        put_credential(&mut w, &self.credential);
        [self.scope, self.subject, self.entropy].iter().for_each(|h| w.raw(h));
        if let Some(binding) = &self.bound_binding {
            w.raw(binding);
        }
        Zeroizing::new(w.finish())
    }

    pub fn from_bytes(b: &[u8]) -> Result<Self, WireError> {
        let (machine, mut r) = if let Ok(r) = reader(Self::MACHINE_TAG, b) {
            (true, r)
        } else {
            (false, reader(Self::TAG, b)?)
        };
        let p = Presenting {
            policy: get_policy(&mut r)?,
            credential: get_credential(&mut r)?,
            scope: r.arr()?,
            subject: r.arr()?,
            entropy: r.arr()?,
            bound_binding: if machine { Some(r.arr()?) } else { None },
        };
        r.end().map(|()| p)
    }
}

impl GatedSpend {
    pub const TAG: &'static [u8; 8] = b"SSQGATE1";

    /// `None` when the spend asks for a profile that no ledger has ([`Job::to_bytes`]).
    pub fn to_bytes(&self) -> Option<Zeroizing<Vec<u8>>> {
        let mut w = writer(Self::TAG, ROOM + self.sets.as_ref().map_or(0, SetLists::room));
        put_policy(&mut w, &self.policy);
        put_credential(&mut w, &self.credential);
        w.flag(self.sets.is_some());
        if let Some(s) = &self.sets {
            put_sets(&mut w, s);
        }
        put_job(&mut w, &self.spend)?;
        Some(Zeroizing::new(w.finish()))
    }

    pub fn from_bytes(b: &[u8]) -> Result<Self, WireError> {
        let mut r = reader(Self::TAG, b)?;
        let (policy, credential) = (get_policy(&mut r)?, get_credential(&mut r)?);
        let sets = if r.flag()? { Some(get_sets(&mut r)?) } else { None };
        let g = GatedSpend { policy, credential, sets, spend: get_job(&mut r)? };
        r.end().map(|()| g)
    }
}

impl GatedMerge {
    pub const TAG: &'static [u8; 8] = b"SSQGMRG1";

    /// `None` when the consolidation asks for a profile that no ledger has, or is of other than two to eight notes ([`ConsolidateJob::to_bytes`]).
    pub fn to_bytes(&self) -> Option<Zeroizing<Vec<u8>>> {
        let merge = self.merge.to_bytes()?;
        let mut w = writer(Self::TAG, ROOM + self.sets.as_ref().map_or(0, SetLists::room) + merge.len());
        put_policy(&mut w, &self.policy);
        put_credential(&mut w, &self.credential);
        w.flag(self.sets.is_some());
        if let Some(s) = &self.sets {
            put_sets(&mut w, s);
        }
        w.blob(&merge);
        Some(Zeroizing::new(w.finish()))
    }

    pub fn from_bytes(b: &[u8]) -> Result<Self, WireError> {
        let mut r = reader(Self::TAG, b)?;
        let (policy, credential) = (get_policy(&mut r)?, get_credential(&mut r)?);
        let sets = if r.flag()? { Some(get_sets(&mut r)?) } else { None };
        let merge = ConsolidateJob::from_bytes(r.blob(1 << 16)?).ok_or(WireError::Invalid("a consolidation to prove"))?;
        r.end().map(|()| GatedMerge { policy, credential, sets, merge })
    }
}

impl HeldNotes {
    pub const TAG: &'static [u8; 8] = b"SSQHELD2";
    pub const TAG_MODE: &'static [u8; 8] = b"SSQHELD3";
    /// The most notes of one job.
    pub const MOST: usize = 64;

    pub fn to_bytes(&self) -> Option<Zeroizing<Vec<u8>>> {
        if self.mode > 2 {
            return None;
        }
        let total = self.notes.len() + self.opened.len();
        let tag = if self.mode == 2 { Self::TAG } else { Self::TAG_MODE };
        let mut w = writer(tag, ROOM + self.sets.room() + (4 + (4 << 10)) * total + 8);
        if self.mode != 2 {
            w.u8(self.mode);
        }
        w.raw(&self.memo);
        put_sets(&mut w, &self.sets);
        w.u32(self.notes.len() as u32);
        self.notes.iter().try_for_each(|n| put_job(&mut w, n))?;
        w.u32(self.opened.len() as u32);
        self.opened.iter().try_for_each(|n| put_job(&mut w, n))?;
        Some(Zeroizing::new(w.finish()))
    }

    pub fn from_bytes(b: &[u8]) -> Result<Self, WireError> {
        let (mode, mut r) = if let Some(rest) = b.strip_prefix(Self::TAG_MODE) {
            let mut r = WireReader::new(rest)?;
            let m = r.u8()?;
            if m > 2 {
                return Err(WireError::Invalid("a PoI mode"));
            }
            (m, r)
        } else {
            (2u8, reader(Self::TAG, b)?)
        };
        let (memo, sets) = (r.arr()?, get_sets(&mut r)?);
        let notes: Vec<Job> = (0..r.count(1 << 10, Self::MOST)?).map(|_| get_job(&mut r)).collect::<Result<_, _>>()?;
        let left = Self::MOST.saturating_sub(notes.len());
        let opened: Vec<Job> = (0..r.count(1 << 10, left)?).map(|_| get_job(&mut r)).collect::<Result<_, _>>()?;
        r.end().map(|()| HeldNotes { memo, sets, notes, opened, mode })
    }
}

impl HeldCheck {
    pub const TAG: &'static [u8; 8] = b"SSQCHCK1";
    pub const TAG_MODE: &'static [u8; 8] = b"SSQCHCK2";

    pub fn to_bytes(&self) -> Vec<u8> {
        let tag = if self.mode == 2 { Self::TAG } else { Self::TAG_MODE };
        let mut w = writer(tag, ROOM + self.innocence.len() + 1);
        if self.mode != 2 {
            w.u8(self.mode);
        }
        put_profile(&mut w, self.profile);
        w.usize(self.depth);
        [self.sets.clean_root, self.sets.bad_gap_root, self.scope, self.anchor, self.memo, self.name].iter().for_each(|h| w.raw(h));
        w.blob(&self.innocence);
        w.finish()
    }

    pub fn from_bytes(b: &[u8]) -> Result<Self, WireError> {
        let (mode, mut r) = if let Some(rest) = b.strip_prefix(Self::TAG_MODE) {
            let mut r = WireReader::new(rest)?;
            let m = r.u8()?;
            if m > 2 {
                return Err(WireError::Invalid("a PoI mode"));
            }
            (m, r)
        } else {
            (2u8, reader(Self::TAG, b)?)
        };
        let (profile, depth) = (get_profile(&mut r)?, r.usize()?);
        let sets = Sets { clean_root: r.arr()?, bad_gap_root: r.arr()? };
        let c = HeldCheck { profile, depth, sets, scope: r.arr()?, anchor: r.arr()?, memo: r.arr()?, name: r.arr()?, innocence: r.blob(1 << 23)?.to_vec(), mode };
        r.end().map(|()| c)
    }
}
