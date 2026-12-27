// SPDX-License-Identifier: AGPL-3.0-or-later
//! Credentials at a venue's door, and one act a credential a scope (Lean `PanZk.Zkvm.CredentialGate`).
//!
//! A venue of a ledger (a pool of shielded cash, a batch auction, a faucet, a poll, an agent's quota) names a [`CredentialPolicy`]:
//! an issuer and a schema, the attributes that must be shown with what they must be, bounds on the first attribute, and whether the
//! note that is spent must be innocent by the venue's association sets. A [`Venue`] is that with the kinds of credential it takes. Whoever comes hands in
//! an [`Admission`], and [`admit`] is what a receiver checks of it (Lean `Door.Admits`, `door_sound`):
//!
//! * a [`Presentation`] of one of the kinds. All of them come to one [`Admitted`]: a tag that is one a credential a scope, and a port that commits to the
//!   credential's attributes.
//! * of the venue's own issuer, a [`UniformBlindVcPresentation`], a hiding proof of Lean `uniformBlindVcCircuit 5 5 2`: a credential of the issuer's tree of
//!   this era, with the attributes the policy asks for, and its tag for the venue's scope, which the issuer has not revoked. Of an
//!   attribute that the policy does not ask to see the statement has a zero (Lean `hidden_attributes_not_in_statement`);
//! * of an issuer that does nothing new, a `standard_vc` presentation of an SD-JWT or an mDL: a document of the policy's form that the issuer signed, whose
//!   own key signed for this venue, scope and subject, with the claims asked for and good in the venue's era ([`StandardPolicy`], Lean
//!   `admitted_holds_standard`). No length of anything that is hidden is in the statement (Lean `lengths_hidden`);
//! * with association ([`Innocence`]), for a spend of a shielded note: a JoinSplit proof of the spend's own nullifiers, whose memo
//!   is the presentation's `DRGLINK/BUS/v1` port, and an association proof of each of its links. The note that is spent is then in
//!   the clean set and outside the bad one, and its owner named the credential (Lean `gated_trade_sound`). Nobody learns which note.
//!   A consolidation of up to eight notes comes with a [`MergeAdmission`], which has such a proof for the notes two by two ([`admit_merge`],
//!   Lean `gated_merge_innocent`): what it makes is clean when every note it takes is.
//!
//! **Everybody presents under the venue's own capability** ([`door`]): its key comes from the venue's name, so its holder and its
//! signature are the same for all and say nothing of who presents. The proof is bound to what it is for by its context
//! ([`context`]): the policy, the scope and a subject, which is the nullifier of the spend, the digest of the deposits or of the claim.
//!
//! **One act a credential a scope** ([`ScopedActionBook`], Lean `sybil_bound_by_enrolled_humans`). A scope is a venue's name for
//! one thing done once ([`scope_id`]): a faucet's day, a poll, an agent's window of slots. The tag of a credential in a scope is a hash of
//! its blinding factor and the scope, the same from whatever address it comes; the book takes a tag once. Two scopes' tags of one
//! credential are as two credentials' (Lean `unlinkable_across_scopes`).
//!
//! **Whom to trust for what.** The issuer decides who is enrolled, once each, and knows every credential's attributes. It is given a hash of the
//! blinding factor and never that ([`vc_hold`](crate::uniform_blind_vc::vc_hold)), so it cannot tell whose a tag is any more than a venue can (Lean
//! `unlinkable_by_issuer`), and it revokes a credential by its place in the tree. An issuer of a standard credential wrote the salt that the tag is
//! made of, and can. Whoever publishes the association sets decides which deposits are clean. The receiver's checks are these functions.
//!
//! `credentials/held.rs` is the holder's side in hashes and `credentials/proofs.rs` the proofs. The browser wallet includes both, so a
//! visitor's own device makes them. This file is the issuer's side and the venue's.

use std::collections::{BTreeMap, BTreeSet};

use super::shielded_spend::Spend;
use super::{Digest, shielded_note, shielded_spend};
use crate::bushel_host::digest50;
use crate::standard_vc::{self, Claim, Format, ITEMS, Num, Profile, Request};
use crate::tab::{PqSignature, PqVerifierKey, TabSigner};
use crate::uniform_blind_vc::{
    EmergencyRevocationWheel, EraLeaseVerificationPolicy, IssuerEraHeartbeat,
    IssuerRootAttestation, QuadMerkleTree, UNIFORM_CRED_DEPTH, UNIFORM_VC_ATTRS, UniformBlindVcCircuit, UniformBlindVcError, UniformBlindVcMachinePresentation, UniformBlindVcPresentation, issuer_pk_digest, vc_held_leaf, vc_hold,
};
use shielded_note::Hash;

mod held;
mod proofs;
pub use held::*;
pub use proofs::*;

// --- The issuer ---

/// An issuer of credentials of one schema: whom it enrolled, and its tree of the era.
pub struct Issuer {
    signer: TabSigner,
    schema_id: u64,
    era: u64,
    /// By slot, the attributes and what the holder gave of the blinding factor. `None` once revoked.
    people: Vec<Option<([u64; UNIFORM_VC_ATTRS], Hash)>>,
    tree: QuadMerkleTree,
    active: BTreeSet<Hash>,
    issuer_digest: Hash,
}

impl Issuer {
    pub fn new(seed: [u8; 32], schema_id: u64, era: u64) -> Result<Self, String> {
        let signer = TabSigner::mldsa44(seed);
        let issuer_digest = issuer_pk_digest(&signer.verifier_key());
        Ok(Issuer {
            signer,
            schema_id,
            era,
            people: Vec::new(),
            tree: QuadMerkleTree::new(UNIFORM_CRED_DEPTH),
            active: BTreeSet::new(),
            issuer_digest,
        })
    }

    pub fn key(&self) -> PqVerifierKey {
        self.signer.verifier_key()
    }

    pub fn era(&self) -> u64 {
        self.era
    }

    /// How many credentials are in the tree.
    pub fn enrolled(&self) -> usize {
        self.active.len()
    }

    /// The leaves of the tree in their places. Whoever was revoked has a zero.
    pub fn leaves(&self) -> Vec<Hash> {
        self.people.iter().map(|p| p.as_ref().map_or([0; 32], |(attrs, hold)| self.leaf(attrs, hold))).collect()
    }

    fn leaf(&self, attrs: &[u64; UNIFORM_VC_ATTRS], hold: &Hash) -> Hash {
        vc_held_leaf(self.schema_id, self.era, &self.issuer_digest, attrs, hold)
    }

    /// Enroll somebody with `attrs`, who has given [`vc_hold`](crate::uniform_blind_vc::vc_hold) of the blinding factor they chose: the slot of their credential.
    pub fn enroll(&mut self, attrs: [u64; UNIFORM_VC_ATTRS], hold: Hash) -> Result<u64, String> {
        if self.active.contains(&hold) {
            return Err("a blinding factor that is enrolled".into());
        }
        let slot = self.people.len();
        self.tree.set_leaf(slot, self.leaf(&attrs, &hold)).map_err(|_| "the issuer's tree is full")?;
        self.people.push(Some((attrs, hold)));
        self.active.insert(hold);
        Ok(slot as u64)
    }

    /// The issuer's word for the tree as it is: a holder's presentation carries the first, a receiver takes the second.
    pub fn word(&mut self) -> Result<(IssuerRootAttestation, IssuerEraHeartbeat), String> {
        self.word_for(self.tree.root())
    }

    /// The same for the tree with this root.
    pub fn word_for(&mut self, root: Hash) -> Result<(IssuerRootAttestation, IssuerEraHeartbeat), String> {
        let attestation = IssuerRootAttestation::sign(&mut self.signer, self.era, root).map_err(|e| format!("{e:?}"))?;
        let heartbeat = IssuerEraHeartbeat::issue(&mut self.signer, self.era, self.era, root, no_grants()).map_err(|e| format!("{e:?}"))?;
        Ok((attestation, heartbeat))
    }

    /// The issuer's signature of `digest` under `domain`.
    pub fn sign(&mut self, domain: &[u8], digest: &Hash) -> Result<PqSignature, String> {
        self.signer.sign(domain, digest).map_err(|e| format!("{e:?}"))
    }

    /// The credential at `slot` as its holder keeps it now, who has the blinding factor `blind`. `None` if it was revoked, or is another's.
    pub fn credential(&mut self, slot: u64, blind: [u64; 3]) -> Result<Option<Credential>, String> {
        let Some((attrs, _)) = self.people.get(slot as usize).copied().flatten().filter(|p| p.1 == vc_hold(&blind)) else { return Ok(None) };
        let path = self.tree.path(slot as usize).map_err(|e| format!("{e:?}"))?;
        let attestation = self.word()?.0;
        Ok(Some(Credential { schema_id: self.schema_id, attrs, blind, slot, path, attestation }))
    }

    /// Take the credential at `slot` out of the tree. A receiver that has the issuer's next word takes none of its earlier ones any more.
    pub fn revoke(&mut self, slot: u64) -> Result<(), String> {
        let i = usize::try_from(slot).map_err(|_| "no such credential")?;
        let (_, hold) = self.people.get(i).copied().flatten()
            .ok_or("no such credential")?;
        self.tree.set_leaf(i, [0; 32]).map_err(|e| format!("{e:?}"))?;
        self.people[i] = None;
        self.active.remove(&hold);
        Ok(())
    }

    /// Begin the era `era`: the tree of those who are still enrolled, under the new epoch.
    pub fn advance(&mut self, era: u64) -> Result<(), String> {
        if era <= self.era {
            return Err("an era that is not later".into());
        }
        (self.era, self.tree) = (era, QuadMerkleTree::new(UNIFORM_CRED_DEPTH));
        for slot in 0..self.people.len() {
            if let Some((attrs, hold)) = self.people[slot] {
                self.tree.set_leaf(slot, self.leaf(&attrs, &hold)).map_err(|e| format!("{e:?}"))?;
            }
        }
        Ok(())
    }
}

// --- What a receiver checks ---

/// What a receiver knows when it checks an admission. `wheel` has tags that the issuer revoked one by one, which only one that knows them can.
#[derive(Clone, Copy)]
pub struct Standing<'a> {
    /// The issuer's words for trees of this era: the last one, and earlier ones a presentation may still be against.
    pub heartbeats: &'a [IssuerEraHeartbeat],
    pub wheel: Option<&'a EmergencyRevocationWheel>,
    pub era: u64,
    pub slot: u64,
    pub sets: Option<Sets>,
}

/// What a receiver keeps of an admission it took.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Admitted {
    /// The credential's tag in the scope.
    pub tag: Hash,
    /// Its `DRGLINK/BUS/v1` port, or zeros.
    pub port: Hash,
}

/// What a venue asks of whoever comes with a credential of a standard format (Lean `StandardPolicy`): an issuer that does nothing new, whose key and
/// whose documents' form are the profile. *Enrolled* are the credentials it has signed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StandardPolicy {
    pub profile: Profile,
    /// The claims to open. The salt of the first makes the credential's tags, so a venue opens the same first claim always.
    pub claims: [Claim; ITEMS],
    /// The cell of the first claim's form with the issuer's salt.
    pub salt: String,
    /// The cells of the document with its last and its first moment. The credential has to be good in some moment of the venue's era.
    pub until: String,
    pub from: Option<String>,
    /// Tags that the issuer or the venue has revoked, in their scopes. The issuer can compute a credential's.
    pub revoked: BTreeSet<Hash>,
}

const DAY: u64 = 86_400;

/// The day `days` after 1970-01-01, as the number `YYYYMMDD`.
fn date(days: u64) -> u64 {
    // Howard Hinnant's `civil_from_days`.
    let z = days + 719_468;
    let (era, doe) = (z / 146_097, z % 146_097);
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let (d, m) = (doy - (153 * mp + 2) / 5 + 1, if mp < 10 { mp + 3 } else { mp - 9 });
    (yoe + era * 400 + u64::from(m <= 2)) * 10_000 + m * 100 + d
}

impl StandardPolicy {
    /// What a presentation at `venue` in `scope` for `subject` is asked, in the era `era`, which is a day since 1970. Whoever comes that day is asked
    /// the same.
    pub fn request(&self, venue: &Venue, scope: &Hash, subject: &Hash, era: u64) -> Option<Request> {
        let doc = &self.profile.doc;
        let nums = |cell: &str, last: bool| match self.profile.format {
            Format::SdJwt if last => Num::numeral(doc, cell, era * DAY, 9_999_999_999),
            Format::SdJwt => Num::numeral(doc, cell, 0, era * DAY + DAY - 1),
            Format::Mdl if last => Num::date(doc, cell, date(era) * 1_000_000, 9999_12_31_23_59_59),
            Format::Mdl => Num::date(doc, cell, 0, date(era) * 1_000_000 + 23_59_59),
        };
        Some(Request {
            claims: self.claims.clone(),
            nums: [nums(&self.until, true)?, self.from.as_ref().map_or(Some(Num::none()), |c| nums(c, false))?, Num::none()],
            salt: self.salt.clone(),
            issuer_epoch: 0,
            scope: *scope,
            leaf_holder: venue.policy.venue,
            eff_budget: u64::MAX,
            eff_ops: u64::MAX,
            bus_schema: PORT_SCHEMA,
            context: [&b"solana-squared.credential/standard/v1"[..], &venue.digest(), scope, subject].concat(),
        })
    }

    /// Bind the full profile, claim forms, validity cells and sorted revocations.
    pub fn digest(&self) -> Digest {
        let mut w = crate::wire::WireWriter::new();
        w.raw(&self.profile.digest());
        for claim in &self.claims {
            claim.form.put_wire(&mut w);
            claim.num.put_wire(&mut w);
        }
        w.blob(self.salt.as_bytes());
        w.blob(self.until.as_bytes());
        w.flag(self.from.is_some());
        if let Some(from) = &self.from {
            w.blob(from.as_bytes());
        }
        w.u64(self.revoked.len() as u64);
        for tag in &self.revoked {
            w.raw(tag);
        }
        digest50(b"solana-squared.standard-policy/v2", &[&w.finish()])
    }
}

/// Policy for post-quantum FIPS 204 `ML-DSA-65` Dovetail credential presentations (`SVP2`).
#[derive(Clone, Debug)]
pub struct DovetailPolicy {
    pub issuer_key: std::sync::Arc<dsig_realcrypto::mldsa65_dovetail::KeyData>,
    pub standard: StandardPolicy,
}

impl PartialEq for DovetailPolicy {
    fn eq(&self, other: &Self) -> bool {
        self.issuer_key.pk.bytes == other.issuer_key.pk.bytes && self.standard == other.standard
    }
}

impl Eq for DovetailPolicy {}

impl DovetailPolicy {
    fn digest(&self) -> Digest {
        digest50(
            b"solana-squared.dovetail-policy/v1",
            &[&self.issuer_key.pk.bytes, &self.standard.digest()],
        )
    }
}

/// A venue's door (Lean `Door`): what it asks, and of which kinds of credential. The policy's name, association sets and proof profile are those of
/// every kind; the rest of it is asked of a credential of its own issuer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Venue {
    pub policy: CredentialPolicy,
    /// Whether it takes credentials of the policy's issuer.
    pub uniform_blind: bool,
    pub sd_jwt: Option<StandardPolicy>,
    pub mdl: Option<StandardPolicy>,
    pub dovetail: Option<DovetailPolicy>,
}

impl From<CredentialPolicy> for Venue {
    /// A venue that takes its own issuer's credentials alone.
    fn from(policy: CredentialPolicy) -> Self {
        Venue { policy, uniform_blind: true, sd_jwt: None, mdl: None, dovetail: None }
    }
}

impl Venue {
    pub fn digest(&self) -> Digest {
        let one = |p: &Option<StandardPolicy>| p.as_ref().map_or(Vec::new(), |p| p.digest().to_vec());
        if let Some(dp) = &self.dovetail {
            digest50(
                b"solana-squared.venue/v1",
                &[
                    &self.policy.digest(),
                    &[self.uniform_blind as u8],
                    &one(&self.sd_jwt),
                    &one(&self.mdl),
                    &dp.digest(),
                ],
            )
        } else {
            digest50(
                b"solana-squared.venue/v1",
                &[&self.policy.digest(), &[self.uniform_blind as u8], &one(&self.sd_jwt), &one(&self.mdl)],
            )
        }
    }

    /// What a holder of an SD-JWT or an mDL hands in, once the presentation is proved.
    pub fn standard(format: Format, p: &standard_vc::Presentation) -> Presentation {
        let shown = StandardShown { scope_tag: p.scope_tag, bus_port_commit: p.bus_port_commit, proof: p.to_bytes() };
        match format {
            Format::SdJwt => Presentation::StandardSdJwt(shown),
            Format::Mdl => Presentation::StandardMdl(shown),
        }
    }

    /// What a holder of a post-quantum `ML-DSA-65` Dovetail credential hands in once proved (`SVP2`).
    pub fn dovetail(p: &standard_vc::DovetailPresentation) -> Presentation {
        Presentation::DovetailMlDsa65(StandardShown {
            scope_tag: p.scope_tag,
            bus_port_commit: p.bus_port_commit,
            proof: p.to_bytes(),
        })
    }

    /// What a holder of a blinded-challenge post-quantum `ML-DSA-65` Dovetail credential hands in (`SVP3`).
    /// Its issuer proof is zero-knowledge (`MLDZ1`), so this is the `ML-DSA-65` presentation that
    /// [`UNLINKABLE_TRADE_SCOPE`] admits: `SVP2` carries `c_tilde` and is refused there.
    pub fn dovetail_blind(p: &standard_vc::DovetailBlindPresentation) -> Presentation {
        Presentation::DovetailMlDsa65(StandardShown {
            scope_tag: p.scope_tag,
            bus_port_commit: p.bus_port_commit,
            proof: p.to_bytes(),
        })
    }
}

/// What a receiver checks of `a`, handed in at a venue for `subject` in `scope` (Lean `Door.Admits`, `door_sound`). `spent` is the spend it
/// comes with, if the venue's spends are gated.
pub fn admit(venue: &Venue, s: &Standing<'_>, scope: &Hash, subject: &Hash, a: &Admission, spent: Option<Spent<'_>>) -> Result<Admitted, Refused> {
    let admitted = shown(venue, s, scope, subject, &a.presentation)?;
    if let Some(depth) = venue.policy.association {
        let no = Refused::Innocence;
        let (sets, spent, i) = (s.sets.ok_or(no("the venue has no association sets"))?, spent.ok_or(no("no spend"))?, a.innocence.as_ref().ok_or(no("none was handed in"))?);
        i.check(depth, &sets, &spent, &admitted.port, venue.policy.profile)?;
    }
    Ok(admitted)
}

/// The presentation's part of [`admit`]: the credential, and nothing of a note.
fn shown(venue: &Venue, s: &Standing<'_>, scope: &Hash, subject: &Hash, presentation: &Presentation) -> Result<Admitted, Refused> {
    match presentation {
        Presentation::UniformBlind(p) if venue.uniform_blind => shown_uniform_blind(&venue.policy, s, scope, subject, p),
        Presentation::StandardSdJwt(p) => shown_standard(venue, Format::SdJwt, s, scope, subject, p),
        Presentation::StandardMdl(p) => shown_standard(venue, Format::Mdl, s, scope, subject, p),
        Presentation::DovetailMlDsa65(p) => shown_dovetail(venue, s, scope, subject, p),
        Presentation::UniformBlind(_) | Presentation::UniformBlindMachine(_) => Err(Refused::Kind),
    }
}

/// A recursive `Common128` (`CanopyPaths`) presentation of the policy's own issuer, bound to `binding`.
fn shown_uniform_blind_machine(
    policy: &CredentialPolicy, s: &Standing<'_>, scope: &Hash, subject: &Hash, binding: &Hash, p: &UniformBlindVcMachinePresentation,
) -> Result<Admitted, Refused> {
    let st = &p.statement;
    let heartbeat = s.heartbeats.iter().rev().find(|h| h.era == s.era && h.cred_root == st.cred_root).ok_or(Refused::Stale)?;
    // A pass has no scope and so no tag. An act has both.
    if st.scope != *scope || (st.scope_tag == [0; 32]) != (*scope == UNLINKABLE_TRADE_SCOPE) {
        return Err(Refused::Scope);
    }
    if st.schema_id != policy.schema_id {
        return Err(Refused::Credential("another schema".into()));
    }
    if st.range_lo != policy.range.0 || st.range_hi != policy.range.1 {
        return Err(Refused::Range);
    }
    if st.disclose_mask != policy.must_show || st.disclosed_attrs != policy.shown {
        let bad = (0..UNIFORM_VC_ATTRS).find(|&i| st.disclosed_attrs[i] != policy.shown[i]).unwrap_or(0);
        return Err(Refused::Attribute(bad));
    }
    let circuit = UniformBlindVcCircuit::load().map_err(|e| Refused::Credential(format!("{e:?}")))?;
    let (cap, bound) = (door(&policy.venue).cap.cap_id(), context(policy, scope, subject));
    let lease = EraLeaseVerificationPolicy {
        expected_issuer_vk: &policy.issuer,
        heartbeat,
        pinned_heartbeat_digest: None,
        expected_cap_root_digest: &cap,
        current_era: s.era,
        current_slot: s.slot,
        emergency_wheel: s.wheel,
        context: &bound,
        expected_profile: dsig_binfield::BinZkProfile::Common128,
    };
    circuit.verify_machine_with_era_lease(p, &lease, binding).map_err(|e| match e {
        UniformBlindVcError::EmergencyRevoked { .. } => Refused::Revoked,
        e => Refused::Credential(format!("{e:?}")),
    })?;
    Ok(Admitted { tag: st.scope_tag, port: st.bus_port_commit })
}

/// A credential of the policy's own issuer (Lean `Admits`, `admitted_holds_credential`).
fn shown_uniform_blind(policy: &CredentialPolicy, s: &Standing<'_>, scope: &Hash, subject: &Hash, p: &UniformBlindVcPresentation) -> Result<Admitted, Refused> {
    let st = &p.statement;
    let heartbeat = s.heartbeats.iter().rev().find(|h| h.era == s.era && h.cred_root == st.cred_root).ok_or(Refused::Stale)?;
    if *scope == UNLINKABLE_TRADE_SCOPE {
        if st.scope != UNLINKABLE_TRADE_SCOPE || st.scope_tag != UNLINKABLE_TRADE_SCOPE {
            return Err(Refused::Scope);
        }
    } else if st.scope != *scope || st.scope_tag == [0; 32] {
        return Err(Refused::Scope);
    }
    if st.schema_id != policy.schema_id {
        return Err(Refused::Credential("another schema".into()));
    }
    if st.range_lo < policy.range.0 || st.range_hi > policy.range.1 {
        return Err(Refused::Range);
    }
    for i in (0..UNIFORM_VC_ATTRS).filter(|i| policy.must_show >> i & 1 == 1) {
        if st.disclose_mask >> i & 1 == 0 || st.disclosed_attrs[i] != policy.shown[i] {
            return Err(Refused::Attribute(i));
        }
    }
    let circuit = UniformBlindVcCircuit::load().map_err(|e| Refused::Credential(format!("{e:?}")))?;
    let (cap, bound) = (door(&policy.venue).cap.cap_id(), context(policy, scope, subject));
    let lease = EraLeaseVerificationPolicy {
        expected_issuer_vk: &policy.issuer,
        heartbeat,
        pinned_heartbeat_digest: None,
        expected_cap_root_digest: &cap,
        current_era: s.era,
        current_slot: s.slot,
        emergency_wheel: s.wheel,
        context: &bound,
        expected_profile: policy.profile,
    };
    circuit.verify_with_era_lease(p, &lease).map_err(|e| match e {
        UniformBlindVcError::EmergencyRevoked { .. } => Refused::Revoked,
        e => Refused::Credential(format!("{e:?}")),
    })?;
    Ok(Admitted { tag: st.scope_tag, port: st.bus_port_commit })
}

/// A credential of a standard format (Lean `AdmitsStandard`, `admitted_holds_standard`): the statement is made here, of the venue's own request, and all of
/// the presentation is checked, the circuit, both signatures and the links between them.
fn shown_standard(venue: &Venue, format: Format, s: &Standing<'_>, scope: &Hash, subject: &Hash, p: &StandardShown) -> Result<Admitted, Refused> {
    let policy = match format {
        Format::SdJwt => &venue.sd_jwt,
        Format::Mdl => &venue.mdl,
    };
    let policy = policy.as_ref().filter(|p| p.profile.format == format).ok_or(Refused::Kind)?;
    // A hidden tag cannot discharge a policy requiring a comparison with revoked tags.
    if (*scope == UNLINKABLE_TRADE_SCOPE && !policy.revoked.is_empty()) || policy.revoked.contains(&p.scope_tag) {
        return Err(Refused::Revoked);
    }
    let bad = |e: String| Refused::Credential(e);
    let request = policy.request(venue, scope, subject, s.era).ok_or_else(|| bad("the venue's policy names a cell that its form does not have".into()))?;
    let presentation = standard_vc::Presentation::from_bytes(&p.proof, p.scope_tag, p.bus_port_commit).map_err(|e| bad(e.to_string()))?;
    let out = standard_vc::verify(&policy.profile, &request, venue.policy.profile, &presentation).map_err(|e| bad(format!("{e:?}")))?;
    let tag = if *scope == UNLINKABLE_TRADE_SCOPE { UNLINKABLE_TRADE_SCOPE } else { out.scope_tag };
    Ok(Admitted { tag, port: out.bus_port_commit })
}

fn shown_dovetail(venue: &Venue, s: &Standing<'_>, scope: &Hash, subject: &Hash, p: &StandardShown) -> Result<Admitted, Refused> {
    let dp = venue.dovetail.as_ref().ok_or(Refused::Kind)?;
    let policy = &dp.standard;
    // A hidden tag cannot discharge a policy requiring a comparison with revoked tags.
    if (*scope == UNLINKABLE_TRADE_SCOPE && !policy.revoked.is_empty()) || policy.revoked.contains(&p.scope_tag) {
        return Err(Refused::Revoked);
    }
    let bad = |e: String| Refused::Credential(e);
    let request = policy
        .request(venue, scope, subject, s.era)
        .ok_or_else(|| bad("the venue's policy names a cell that its form does not have".into()))?;
    let out = if p.proof.starts_with(b"SVP3") {
        let presentation = standard_vc::DovetailBlindPresentation::from_bytes(&p.proof, p.scope_tag, p.bus_port_commit)
            .map_err(|e| bad(e.to_string()))?;
        standard_vc::verify_dovetail_blind(&policy.profile, &dp.issuer_key, &request, venue.policy.profile, &presentation)
            .map_err(|e| bad(format!("{e:?}")))?
    } else {
        let presentation = standard_vc::DovetailPresentation::from_bytes(&p.proof, p.scope_tag, p.bus_port_commit)
            .map_err(|e| bad(e.to_string()))?;
        standard_vc::verify_dovetail(&policy.profile, &dp.issuer_key, &request, venue.policy.profile, &presentation)
            .map_err(|e| bad(format!("{e:?}")))?
    };
    let tag = if *scope == UNLINKABLE_TRADE_SCOPE { UNLINKABLE_TRADE_SCOPE } else { out.scope_tag };
    Ok(Admitted { tag, port: out.bus_port_commit })
}

// --- One act a credential a scope ---

/// The tags that have acted, by scope (Lean `Book`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ScopedActionBook {
    acted: BTreeMap<Hash, BTreeSet<Hash>>,
}

impl ScopedActionBook {
    /// Write `tag` down for `scope`, unless it is there (Lean `Book.act`).
    /// Unlinkable zero-scope presentations (`scope == [0; 32]` or `tag == [0; 32]`) are forbidden in action books.
    pub fn act(&mut self, scope: &Hash, tag: &Hash) -> Result<(), Refused> {
        if *scope == UNLINKABLE_TRADE_SCOPE || *tag == UNLINKABLE_TRADE_SCOPE {
            return Err(Refused::Scope);
        }
        if self.acted.entry(*scope).or_default().insert(*tag) { Ok(()) } else { Err(Refused::AlreadyActed) }
    }

    pub fn has(&self, scope: &Hash, tag: &Hash) -> bool {
        self.acted.get(scope).is_some_and(|t| t.contains(tag))
    }

    /// How many have acted in `scope`.
    pub fn count(&self, scope: &Hash) -> usize {
        self.acted.get(scope).map_or(0, BTreeSet::len)
    }

    /// Forget a scope whose window is over and takes no more acts.
    pub fn close(&mut self, scope: &Hash) {
        self.acted.remove(scope);
    }

    /// Every scope with its tags, in order: 32 bytes, a count of 8, and the tags.
    pub fn to_bytes(&self) -> Vec<u8> {
        self.acted.iter().flat_map(|(s, tags)| [&s[..], &(tags.len() as u64).to_le_bytes(), &tags.iter().flatten().copied().collect::<Vec<u8>>()].concat()).collect()
    }

    pub fn from_bytes(mut b: &[u8]) -> Option<Self> {
        let mut acted = BTreeMap::new();
        while !b.is_empty() {
            let (scope, rest) = b.split_first_chunk::<32>()?;
            let (n, rest) = rest.split_first_chunk::<8>()?;
            let n = usize::try_from(u64::from_le_bytes(*n)).ok().filter(|n| *n <= rest.len() / 32)?;
            let (tags, rest) = rest.split_at(32 * n);
            let tags: BTreeSet<Hash> = tags.chunks_exact(32).map(|t| t.try_into().expect("32 bytes")).collect();
            if tags.len() != n || acted.insert(*scope, tags).is_some() {
                return None;
            }
            b = rest;
        }
        Some(ScopedActionBook { acted })
    }

    pub fn digest(&self) -> Digest {
        digest50(b"solana-squared.credential-book/v1", &[&self.to_bytes()])
    }
}

/// An act that a credential does once in the window `window` of `kind` at the venue: a faucet's payment, a vote, a call of an agent.
/// `subject` is what is done and for whom, and the proof is bound to it. The book has the tag afterwards.
pub fn claim(
    venue: &Venue, s: &Standing<'_>, book: &mut ScopedActionBook, kind: &[u8], window: u64, subject: &Hash, a: &Admission,
) -> Result<Admitted, Refused> {
    let scope = scope_id(&venue.policy.venue, kind, window);
    // Before the proof is checked: whoever sends one that acted is told so, and costs a lookup.
    if book.has(&scope, &a.presentation.outputs().0) {
        return Err(Refused::AlreadyActed);
    }
    let admitted = shown(venue, s, &scope, subject, &a.presentation)?;
    book.act(&scope, &admitted.tag)?;
    Ok(admitted)
}

/// Scoped credential act requiring a recursive `Common128` (`CanopyPaths`) presentation bound to `binding`.
/// Refuses non-machine (`Standard128` / `Everyday80`) presentations so bound L1-proved doors never downgrade.
pub fn claim_machine(
    venue: &Venue, s: &Standing<'_>, book: &mut ScopedActionBook, kind: &[u8], window: u64, subject: &Hash, binding: &Hash, a: &Admission,
) -> Result<Admitted, Refused> {
    let scope = scope_id(&venue.policy.venue, kind, window);
    if book.has(&scope, &a.presentation.outputs().0) {
        return Err(Refused::AlreadyActed);
    }
    let Presentation::UniformBlindMachine(p) = &a.presentation else {
        return Err(Refused::Kind);
    };
    if !venue.uniform_blind {
        return Err(Refused::Kind);
    }
    let admitted = shown_uniform_blind_machine(&venue.policy, s, &scope, subject, binding, p)?;
    book.act(&scope, &admitted.tag)?;
    Ok(admitted)
}

/// What a pass is asked for: the transaction `tx`, whatever it does, until the slot `until`.
pub fn pass_subject(tx: &Hash, until: u64) -> Hash {
    digest50(b"solana-squared.credential-pass/v1", &[tx, &until.to_le_bytes()])[..32].try_into().expect("32 bytes")
}

/// Whether the holder of a credential that the venue lets in approves what `subject` and `binding` name. Nothing is written down: a pass has no tag, and what it is of ends it.
pub fn pass_machine(venue: &Venue, s: &Standing<'_>, subject: &Hash, binding: &Hash, a: &Admission) -> Result<Admitted, Refused> {
    let Presentation::UniformBlindMachine(p) = &a.presentation else {
        return Err(Refused::Kind);
    };
    if !venue.uniform_blind {
        return Err(Refused::Kind);
    }
    shown_uniform_blind_machine(&venue.policy, s, &UNLINKABLE_TRADE_SCOPE, subject, binding, p)
}

/// Admit a spend of a shielded note at a gated venue: an intent of a swap, or any other spend the venue takes. The subject is the
/// spend's first nullifier, and the scope is [`UNLINKABLE_TRADE_SCOPE`] (`[0u8; 32]`) so gated trades emit zero linkable daily tags.
pub fn admit_spend(venue: &Venue, s: &Standing<'_>, scope: &Hash, spend: &Spend, a: &Admission) -> Result<Admitted, Refused> {
    admit(venue, s, &UNLINKABLE_TRADE_SCOPE, &spend.nullifiers[0], a, Some(Spent { scope, spend }))
}

/// Admit a merge of shielded notes at a gated venue (Lean `gated_merge_innocent`): a consolidation under the account's `scope` and the root `anchor` whose
/// active nullifiers are `nullifiers`. The subject is the first of them and the scope is [`UNLINKABLE_TRADE_SCOPE`], as for a spend. Where the venue asks
/// for innocence, every proof that is handed in is of notes of that tree under that scope, whose owner names the presentation's port, and every merged
/// note's nullifier is one of theirs: so each note that the consolidation takes is in the clean set and outside the bad one, and what it makes is clean.
pub fn admit_merge(venue: &Venue, s: &Standing<'_>, scope: &Hash, anchor: &Hash, nullifiers: &[Hash], a: &MergeAdmission) -> Result<Admitted, Refused> {
    let no = Refused::Innocence;
    let subject = nullifiers.first().ok_or(no("no note is merged"))?;
    let admitted = shown(venue, s, &UNLINKABLE_TRADE_SCOPE, subject, &a.presentation)?;
    if let Some(depth) = venue.policy.association {
        let sets = s.sets.ok_or(no("the venue has no association sets"))?;
        // Each proof is of two notes at most, and a receiver checks no more of them than the merged notes ask for.
        if a.innocence.len() > nullifiers.len().div_ceil(2) {
            return Err(no("more proofs than the merged notes ask for"));
        }
        let mut innocent = Vec::with_capacity(2 * a.innocence.len());
        for i in &a.innocence {
            i.check_held(depth, &sets, scope, anchor, &admitted.port, venue.policy.profile)?;
            innocent.extend([i.ownership.nf0, i.ownership.nf1]);
        }
        if !nullifiers.iter().all(|n| innocent.contains(n)) {
            return Err(no("a merged note is not shown innocent"));
        }
    }
    Ok(admitted)
}
