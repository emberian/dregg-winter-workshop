// SPDX-License-Identifier: AGPL-3.0-or-later
//! Credentials at a venue's door, and one act a credential a scope (Lean `PanZk.Zkvm.CredentialGate`).
//!
//! A venue of a ledger (a pool of shielded cash, a batch auction, a faucet, a poll, an agent's quota) names a [`CredentialPolicy`]:
//! an issuer and a schema, the attributes that must be shown with what they must be, bounds on the first attribute, and whether the
//! note that is spent must be innocent by the venue's association sets. Whoever comes hands in an [`Admission`], and [`admit`] is what
//! a receiver checks of it (Lean `Admits`, `admitted_holds_credential`):
//!
//! * a [`UniformBlindVcPresentation`], a hiding proof of Lean `uniformBlindVcCircuit 5 5 2`: a credential of the issuer's tree of
//!   this era, with the attributes the policy asks for, and its tag for the venue's scope, which the issuer has not revoked. Of an
//!   attribute that the policy does not ask to see the statement has a zero (Lean `hidden_attributes_not_in_statement`);
//! * with association ([`Innocence`]), for a spend of a shielded note: a JoinSplit proof of the spend's own nullifiers, whose memo
//!   is the presentation's `DRGLINK/BUS/v1` port, and an association proof of each of its links. The note that is spent is then in
//!   the clean set and outside the bad one, and its owner named the credential (Lean `gated_trade_sound`). Nobody learns which note.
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
//! **Whom to trust for what.** The issuer decides who is enrolled, once each, and knows every credential's attributes and
//! blinding factor: it can compute a credential's tags, which is how it revokes one within an era ([`Issuer::revoke`]). Venues
//! and observers cannot. Whoever publishes the association sets decides which deposits are clean. The receiver's checks are these
//! functions.
//!
//! `credentials/held.rs` is the holder's side in hashes and `credentials/proofs.rs` the proofs. The browser wallet includes both, so a
//! visitor's own device makes them. This file is the issuer's side and the venue's.

use std::collections::{BTreeMap, BTreeSet};

use super::shielded_spend::Spend;
use super::{Digest, shielded_note, shielded_spend};
use crate::bushel_host::digest50;
use crate::tab::{PqVerifierKey, TabSigner};
use crate::uniform_blind_vc::{
    DEFAULT_EMERGENCY_REVOCATION_DEPTH, EmergencyRevocationTicket, EmergencyRevocationWheel, EraLeaseVerificationPolicy, IssuerEraHeartbeat,
    IssuerRootAttestation, QuadMerkleTree, UNIFORM_CRED_DEPTH, UNIFORM_VC_ATTRS, UniformBlindVcCircuit, UniformBlindVcError, issuer_pk_digest, vc_attr_leaf,
    vc_scope_nullifier,
};
use shielded_note::Hash;

mod held;
mod proofs;
pub use held::*;
pub use proofs::*;

// --- The issuer ---

/// An issuer of credentials of one schema: whom it enrolled, its tree of the era, and what it revoked in it.
pub struct Issuer {
    signer: TabSigner,
    schema_id: u64,
    era: u64,
    /// By slot. `None` once revoked.
    people: Vec<Option<([u64; UNIFORM_VC_ATTRS], [u64; 3])>>,
    tree: QuadMerkleTree,
    wheel: EmergencyRevocationWheel,
}

impl Issuer {
    pub fn new(seed: [u8; 32], schema_id: u64, era: u64) -> Result<Self, String> {
        let signer = TabSigner::mldsa44(seed);
        let wheel = EmergencyRevocationWheel::new(&signer.verifier_key(), era, DEFAULT_EMERGENCY_REVOCATION_DEPTH).map_err(|e| format!("{e:?}"))?;
        Ok(Issuer { signer, schema_id, era, people: Vec::new(), tree: QuadMerkleTree::new(UNIFORM_CRED_DEPTH), wheel })
    }

    pub fn key(&self) -> PqVerifierKey {
        self.signer.verifier_key()
    }

    pub fn era(&self) -> u64 {
        self.era
    }

    /// How many credentials are in the tree.
    pub fn enrolled(&self) -> usize {
        self.people.iter().flatten().count()
    }

    pub fn wheel(&self) -> &EmergencyRevocationWheel {
        &self.wheel
    }

    fn leaf(&self, attrs: &[u64; UNIFORM_VC_ATTRS], blind: &[u64; 3]) -> Hash {
        vc_attr_leaf(self.schema_id, self.era, &issuer_pk_digest(&self.key()), attrs, blind)
    }

    /// Enroll somebody with `attrs`, under the blinding factor they chose: the slot of their credential.
    pub fn enroll(&mut self, attrs: [u64; UNIFORM_VC_ATTRS], blind: [u64; 3]) -> Result<u64, String> {
        if self.people.iter().flatten().any(|p| p.1 == blind) {
            return Err("a blinding factor that is enrolled".into());
        }
        let slot = self.people.len();
        self.tree.set_leaf(slot, self.leaf(&attrs, &blind)).map_err(|_| "the issuer's tree is full")?;
        self.people.push(Some((attrs, blind)));
        Ok(slot as u64)
    }

    /// The issuer's word for the tree as it is: a holder's presentation carries the first, a receiver takes the second.
    pub fn word(&mut self) -> Result<(IssuerRootAttestation, IssuerEraHeartbeat), String> {
        let root = self.tree.root();
        let attestation = IssuerRootAttestation::sign(&mut self.signer, self.era, root).map_err(|e| format!("{e:?}"))?;
        let heartbeat = IssuerEraHeartbeat::issue(&mut self.signer, self.era, self.era, root, no_grants()).map_err(|e| format!("{e:?}"))?;
        Ok((attestation, heartbeat))
    }

    /// The credential at `slot` as its holder keeps it now. `None` if it was revoked.
    pub fn credential(&mut self, slot: u64) -> Result<Option<Credential>, String> {
        let Some(Some((attrs, blind))) = self.people.get(slot as usize).copied() else { return Ok(None) };
        let path = self.tree.path(slot as usize).map_err(|e| format!("{e:?}"))?;
        let attestation = self.word()?.0;
        Ok(Some(Credential { schema_id: self.schema_id, attrs, blind, slot, path, attestation }))
    }

    /// Revoke the credential at `slot` now: its tag in each of `scopes` is refused for the rest of the era, and the next era's tree
    /// is without it.
    pub fn revoke(&mut self, slot: u64, scopes: &[Hash]) -> Result<(), String> {
        let (_, blind) = self.people.get(slot as usize).copied().flatten().ok_or("no such credential")?;
        let key = self.key();
        for scope in scopes {
            let tag = vc_scope_nullifier(self.schema_id, &blind, scope);
            let ticket = EmergencyRevocationTicket::sign(&mut self.signer, self.era, tag).map_err(|e| format!("{e:?}"))?;
            self.wheel.admit_emergency_revoke(&ticket, &key).map_err(|e| format!("{e:?}"))?;
        }
        self.people[slot as usize] = None;
        Ok(())
    }

    /// Begin the era `era`: the tree of those who are still enrolled, under the new epoch, and nothing revoked in it yet.
    pub fn advance(&mut self, era: u64) -> Result<(), String> {
        if era <= self.era {
            return Err("an era that is not later".into());
        }
        self.wheel.advance_era(era).map_err(|e| format!("{e:?}"))?;
        (self.era, self.tree) = (era, QuadMerkleTree::new(UNIFORM_CRED_DEPTH));
        for slot in 0..self.people.len() {
            if let Some((attrs, blind)) = self.people[slot] {
                self.tree.set_leaf(slot, self.leaf(&attrs, &blind)).map_err(|e| format!("{e:?}"))?;
            }
        }
        Ok(())
    }
}

// --- What a receiver checks ---

/// What a receiver knows when it checks an admission.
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

/// What a receiver checks of `a`, handed in at a venue under `policy` for `subject` in `scope` (Lean `Admits`). `spent` is the spend it
/// comes with, if the venue's spends are gated.
pub fn admit(policy: &CredentialPolicy, s: &Standing<'_>, scope: &Hash, subject: &Hash, a: &Admission, spent: Option<Spent<'_>>) -> Result<Admitted, Refused> {
    let admitted = shown(policy, s, scope, subject, a)?;
    if let Some(depth) = policy.association {
        let no = Refused::Innocence;
        let (sets, spent, i) = (s.sets.ok_or(no("the venue has no association sets"))?, spent.ok_or(no("no spend"))?, a.innocence.as_ref().ok_or(no("none was handed in"))?);
        i.check(depth, &sets, &spent, &admitted.port, policy.profile)?;
    }
    Ok(admitted)
}

/// The presentation's part of [`admit`]: the credential, and nothing of a note.
fn shown(policy: &CredentialPolicy, s: &Standing<'_>, scope: &Hash, subject: &Hash, a: &Admission) -> Result<Admitted, Refused> {
    let st = &a.presentation.statement;
    let heartbeat = s.heartbeats.iter().rev().find(|h| h.era == s.era && h.cred_root == st.cred_root).ok_or(Refused::Stale)?;
    if st.scope != *scope || st.scope_tag == [0; 32] {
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
    circuit.verify_with_era_lease(&a.presentation, &lease).map_err(|e| match e {
        UniformBlindVcError::EmergencyRevoked { .. } => Refused::Revoked,
        e => Refused::Credential(format!("{e:?}")),
    })?;
    Ok(Admitted { tag: st.scope_tag, port: st.bus_port_commit })
}

// --- One act a credential a scope ---

/// The tags that have acted, by scope (Lean `Book`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ScopedActionBook {
    acted: BTreeMap<Hash, BTreeSet<Hash>>,
}

impl ScopedActionBook {
    /// Write `tag` down for `scope`, unless it is there (Lean `Book.act`).
    pub fn act(&mut self, scope: &Hash, tag: &Hash) -> Result<(), Refused> {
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
    policy: &CredentialPolicy, s: &Standing<'_>, book: &mut ScopedActionBook, kind: &[u8], window: u64, subject: &Hash, a: &Admission,
) -> Result<Admitted, Refused> {
    let scope = scope_id(&policy.venue, kind, window);
    // Before the proof is checked: whoever sends one that acted is told so, and costs a lookup.
    if book.has(&scope, &a.presentation.statement.scope_tag) {
        return Err(Refused::AlreadyActed);
    }
    let admitted = shown(policy, s, &scope, subject, a)?;
    book.act(&scope, &admitted.tag)?;
    Ok(admitted)
}

/// Admit a spend of a shielded note at a gated venue: an intent of a swap, or any other spend the venue takes. The subject is the
/// spend's first nullifier.
pub fn admit_spend(policy: &CredentialPolicy, s: &Standing<'_>, scope: &Hash, spend: &Spend, a: &Admission) -> Result<Admitted, Refused> {
    admit(policy, s, &door_scope(policy, s.era), &spend.nullifiers[0], a, Some(Spent { scope, spend }))
}
