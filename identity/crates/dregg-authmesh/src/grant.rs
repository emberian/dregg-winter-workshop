//! Grants and what a call presents with one (`PanZk.Bushel.Authmesh`), with the bytes principals
//! tag. Every yes-or-no here is a call into [`crate::decide`]; the lists are walked with `all`,
//! `any` and `contains`, as `PanZk.Authmesh.DecisionSound` states each list-level decision.

use dsig_field::keccak::digest50_framed;

use crate::decide;

pub type PrincipalId = u64;
pub type BushelId = u64;
pub type InstanceId = u64;
pub type Digest50 = [u8; 50];

/// `TurboSHAKE256` over a label and length-prefixed parts, 50 bytes.
pub fn digest50(label: &[u8], parts: &[&[u8]]) -> Digest50 {
    digest50_framed(label, parts)
}

/// The little-endian bytes of a run of words.
pub fn words_bytes(words: &[u64]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_le_bytes()).collect()
}

/// The object a call is on (`PanZk.Bushel.Target`).
pub type Target = (BushelId, InstanceId);

/// The objects a grant is about (`PanZk.Bushel.GrantScope`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GrantScope {
    /// Every object: the scope of the grant a principal holds on itself.
    Any,
    /// Every instance of one bushel.
    Bushel(BushelId),
    /// One instance of one bushel.
    Object(BushelId, InstanceId),
}

impl GrantScope {
    /// `GrantScope.covers` (`covers64_eq`).
    pub fn covers(&self, target: Target) -> bool {
        decide::covers(self, target)
    }

    /// `GrantScope.narrows`: this scope contains no target `parent` does not (`narrows64_eq`).
    pub fn narrows(&self, parent: &GrantScope) -> bool {
        decide::narrows(self, parent)
    }

    /// The 17 bytes of a scope in every tagged message: its tag, then its two words.
    pub fn bytes(&self) -> [u8; 17] {
        let [tag, b, i] = decide::scope_words(self);
        let mut out = [tag as u8; 17];
        out[1..9].copy_from_slice(&b.to_le_bytes());
        out[9..].copy_from_slice(&i.to_le_bytes());
        out
    }
}

/// A condition a grant waits on (`PanZk.Bushel.ThirdPartyCaveat`): `verifier` must have
/// discharged `caveat_id` for the holder.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ThirdPartyCaveat {
    pub verifier: PrincipalId,
    pub caveat_id: u64,
}

/// A verifier's word that it discharged a caveat for `subject` on targets covered by
/// `target_scope`, identified by one-shot `discharge_nonce`, optionally bound to a specific call
/// action digest (`call_bind`), good until `expiry_era` (`PanZk.Bushel.DischargeToken`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DischargeToken {
    pub verifier: PrincipalId,
    pub caveat_id: u64,
    pub subject: PrincipalId,
    /// Targets this discharge applies to (`DischargeToken.targetScope`).
    pub target_scope: GrantScope,
    /// Per-discharge one-shot nonce the verifier's embedder tracks as consumed (`dischargeNonce`).
    pub discharge_nonce: u64,
    /// Optional binding to the action digest of one call (`callBind`).
    pub call_bind: Option<Digest50>,
    pub expiry_era: u64,
}

impl DischargeToken {
    /// Replay-tracking key `(verifier, discharge_nonce)` (`DischargeToken.key`).
    pub fn key(&self) -> (PrincipalId, u64) {
        (self.verifier, self.discharge_nonce)
    }

    /// `DischargeToken.discharges` (`dischargesWords_eq`): the token answers `caveat` for
    /// `holder` on `target`, and is bound to no call or to the call whose action digest is
    /// `call_digest`.
    pub fn discharges(&self, caveat: &ThirdPartyCaveat, holder: PrincipalId, target: Target, call_digest: Option<&Digest50>) -> bool {
        // `bindOf`: how the token is bound to the call being decided.
        let bind = match (&self.call_bind, call_digest) {
            (None, _) => 0,
            (Some(b), Some(d)) if b == d => 1,
            _ => 2,
        };
        decide::discharges(self, caveat, holder, target, bind)
    }

    pub fn bytes(&self) -> Vec<u8> {
        let mut v = words_bytes(&[self.verifier, self.caveat_id, self.subject, self.discharge_nonce, self.expiry_era]);
        v.extend_from_slice(&self.target_scope.bytes());
        match &self.call_bind {
            Some(b) => {
                v.push(1);
                v.extend_from_slice(b);
            }
            None => v.push(0),
        }
        v
    }
}

/// The message a verifier tags to issue a discharge.
pub fn discharge_message(token: &DischargeToken) -> Digest50 {
    digest50(b"bushel.authmesh.discharge", &[&token.bytes()])
}

/// The transcript type of a verifier whose discharges carry none.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoTranscript {}

/// A discharge as a call carries it: the token, tagged by its verifier. A verifier whose caveats
/// are answered by evidence (a notarized session, a proof) puts that evidence in `transcript`;
/// what the tag then covers is that verifier's own message, checked by the embedder
/// ([`crate::Standing::discharge_issued`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedDischarge<X = NoTranscript> {
    pub token: DischargeToken,
    pub tag: Vec<u8>,
    pub transcript: Option<Box<X>>,
}

/// The public statement of an authority proof (`PanZk.Bushel.AuthGrant`): on the targets of
/// `scope`, `holder` may act for `root` on the operations of `ops_mask`, spending the units
/// `[offset, offset + cap)`, until `expiry_era`, once every caveat is discharged.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AuthGrant {
    pub root: PrincipalId,
    pub holder: PrincipalId,
    pub scope: GrantScope,
    pub ops_mask: u64,
    pub offset: u64,
    pub cap: u64,
    pub expiry_era: u64,
    pub caveats: Vec<ThirdPartyCaveat>,
}

impl AuthGrant {
    /// The grant a principal holds on itself (`AuthGrant.self`).
    pub fn own(p: PrincipalId) -> Self {
        Self { root: p, holder: p, scope: GrantScope::Any, ops_mask: u64::MAX, offset: 0, cap: u64::MAX, expiry_era: u64::MAX, caveats: Vec::new() }
    }

    /// `AuthGrant.permits` (`permits64_grant`).
    pub fn permits(&self, bit: u32) -> bool {
        decide::permits(self.ops_mask, bit as u64)
    }

    /// Whether the grant is still good at `era`.
    pub fn live(&self, era: u64) -> bool {
        decide::live(era, self.expiry_era)
    }

    /// One past the last unit of the slice (`AuthGrant.sliceHi`), or `None` when it does not
    /// fit a word (`sliceFits64_iff`).
    pub fn slice_end(&self) -> Option<u64> {
        decide::slice_fits(self.offset, self.cap).then(|| self.offset.wrapping_add(self.cap))
    }

    /// `PanZk.Bushel.Attenuates self parent` with both slices inside a word
    /// (`attenuatesWords_iff`): same root, a scope no wider, a sub-mask, a slice inside the
    /// parent's, no later expiry, no caveat dropped.
    pub fn attenuates(&self, parent: &AuthGrant) -> bool {
        decide::attenuates_words(self, parent) && parent.caveats.iter().all(|c| self.caveats.contains(c))
    }

    /// `AuthGrant.discharged` (`discharged_eq`): every caveat is answered for `holder` on
    /// `target` by one of the tokens.
    pub fn discharged(&self, holder: PrincipalId, target: Target, call_digest: Option<&Digest50>, discharges: &[DischargeToken]) -> bool {
        self.caveats.iter().all(|c| discharges.iter().any(|d| d.discharges(c, holder, target, call_digest)))
    }

    pub fn bytes(&self) -> Vec<u8> {
        let mut v = words_bytes(&[self.root, self.holder, self.ops_mask, self.offset, self.cap, self.expiry_era]);
        v.extend_from_slice(&self.scope.bytes());
        v.extend_from_slice(&(self.caveats.len() as u64).to_le_bytes());
        for c in &self.caveats {
            v.extend_from_slice(&words_bytes(&[c.verifier, c.caveat_id]));
        }
        v
    }
}

/// Merging two grants of one root to one holder. This transcribes `PanZk.Bushel.UmemPcm`
/// (`SliceDisjoint`, `SlicesAdjacent`, `combineGrant`) by hand: nothing links it to the Lean, and
/// no verifier path calls it.
impl AuthGrant {
    /// `PanZk.Bushel.SliceDisjoint`: the two slices share no unit.
    pub fn slice_disjoint(&self, other: &AuthGrant) -> bool {
        let end = |g: &AuthGrant| g.offset as u128 + g.cap as u128;
        end(self) <= other.offset as u128 || end(other) <= self.offset as u128
    }

    /// `UmemPcm.SlicesAdjacent`: one slice ends exactly where the other starts, both fit a
    /// word, and so does the sum of the caps.
    pub fn slices_adjacent(&self, other: &AuthGrant) -> bool {
        let (Some(end), Some(other_end)) = (self.slice_end(), other.slice_end()) else {
            return false;
        };
        (end == other.offset || other_end == self.offset) && self.cap.checked_add(other.cap).is_some()
    }

    /// `UmemPcm.combineGrant` under the side conditions of `says_sep_combine`: the one grant
    /// two grants of one root to one holder amount to, when their slices are adjacent and their
    /// scopes meet. The merged slice is exactly the union of the two, the scope is the meet,
    /// the mask the intersection, the expiry the earlier one, and every caveat of both is kept.
    ///
    /// `None` for slices with a gap or an overlap: the convex hull of `[0, 30)` and `[50, 80)`
    /// holds unit `35`, which neither grant does (`tooth_gapped_slice_hull_forges_units`), and
    /// overlapping slices would count their common units once while both were spendable.
    pub fn combine_adjacent(&self, other: &AuthGrant) -> Option<AuthGrant> {
        if self.root != other.root || self.holder != other.holder || !self.slices_adjacent(other) {
            return None;
        }
        let scope = if self.scope.narrows(&other.scope) {
            self.scope
        } else if other.scope.narrows(&self.scope) {
            other.scope
        } else {
            return None;
        };
        let offset = if self.slice_end() == Some(other.offset) { self.offset } else { other.offset };
        let mut caveats = self.caveats.clone();
        caveats.extend(other.caveats.iter().copied());
        Some(AuthGrant {
            root: self.root,
            holder: self.holder,
            scope,
            ops_mask: self.ops_mask & other.ops_mask,
            offset,
            cap: self.cap.checked_add(other.cap)?,
            expiry_era: self.expiry_era.min(other.expiry_era),
            caveats,
        })
    }
}

/// A rule its root declares (`PanZk.Bushel.AmplifyRule`): a caller who holds a grant from
/// `root` permitting `sealer` and presents a second grant from `root` permitting `unsealer`
/// may do `yields` for the root.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AmplifyRule {
    pub root: PrincipalId,
    pub sealer: u32,
    pub unsealer: u32,
    pub yields: u32,
}

/// The message a root tags to declare a rule.
pub fn rule_message(rule: &AmplifyRule) -> Digest50 {
    digest50(b"bushel.authmesh.rule", &[&words_bytes(&[rule.root, rule.sealer as u64, rule.unsealer as u64, rule.yields as u64])])
}

/// A rule as a call carries it: tagged by its root, with the chain of the second grant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Amplification {
    pub rule: AmplifyRule,
    pub rule_tag: Vec<u8>,
    /// The delegation chain, from the call's root to the caller, of the companion grant.
    pub companion: Vec<DelegationLink>,
}

/// What a call presents besides the authority of its grant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallEvidence<X = NoTranscript> {
    pub amplifier: Option<Amplification>,
    pub discharges: Vec<SignedDischarge<X>>,
}

impl<X> Default for CallEvidence<X> {
    fn default() -> Self {
        Self { amplifier: None, discharges: Vec::new() }
    }
}

impl<X> CallEvidence<X> {
    /// The bytes of the evidence in the message a caller tags. A discharge's own tag and
    /// transcript are not among them: its verifier tagged the token.
    pub fn bytes(&self) -> Vec<u8> {
        let mut v = Vec::new();
        match &self.amplifier {
            None => v.push(0u8),
            Some(a) => {
                v.push(1);
                v.extend_from_slice(&rule_message(&a.rule));
                v.extend_from_slice(&(a.companion.len() as u64).to_le_bytes());
                for l in &a.companion {
                    let g = l.grant.bytes();
                    v.extend_from_slice(&(g.len() as u64).to_le_bytes());
                    v.extend_from_slice(&g);
                }
            }
        }
        v.extend_from_slice(&(self.discharges.len() as u64).to_le_bytes());
        for d in &self.discharges {
            v.extend_from_slice(&d.token.bytes());
        }
        v
    }
}

/// One hop of a delegation chain: a grant, tagged by the holder of the grant before it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DelegationLink {
    pub grant: AuthGrant,
    pub tag: Vec<u8>,
}

/// The message the issuer of a delegation link tags (`linkMsg` of `TagsBind`).
pub fn link_message(parent: &AuthGrant, child: &AuthGrant) -> Digest50 {
    digest50(b"bushel.authmesh.link", &[&parent.bytes(), &child.bytes()])
}

/// The deployment a verifier answers for: for a Bushel host, the genesis `chain_id` of the
/// spine that owns it.
pub type HostId = [u8; 32];

/// Deterministic domain of a standalone local host. Unlike [`UNBOUND_HOST_ID`], tags made for
/// this host are still domain-bound; deployment code should select its own.
pub const DEFAULT_LOCAL_HOST_ID: HostId = *b"bushel-local-host-id-v1.........";

/// The id of a verifier that names no deployment. Its principals tag the bare messages, so it
/// shares every tag with every other unbound verifier: it is for tests.
pub const UNBOUND_HOST_ID: HostId = [0u8; 32];

/// The bytes a principal tags for the deployment `host_id`: `message` under that deployment's
/// domain. Every tag a verifier checks is over these bytes, so a tag made for one deployment is
/// not a tag on another. For [`UNBOUND_HOST_ID`] these are the bytes of `message` itself.
pub fn host_bound_message(host_id: &HostId, message: &Digest50) -> Digest50 {
    if host_id == &UNBOUND_HOST_ID {
        return *message;
    }
    digest50(b"bushel.host.bind.v1", &[host_id, message])
}

/// The `50 B` commitment of a genesis: the identity itself.
pub type IdCommit = Digest50;

/// The index of a commitment: its first eight bytes, little-endian.
pub fn compact_index(commit: &IdCommit) -> u64 {
    u64::from_le_bytes(commit[..8].try_into().expect("eight bytes"))
}

/// A principal: the hash of its verifying key. Its [`PrincipalId`] is the index of its
/// commitment, so no one chooses the id of a key and a name that resolves to a key resolves to
/// one principal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PrincipalGenesis {
    pub key_hash: Digest50,
}

impl PrincipalGenesis {
    /// The principal of the verifying key with canonical bytes `key`.
    pub fn of_key(key: &[u8]) -> Self {
        Self { key_hash: digest50(b"bushel.id.principal.key.v1", &[key]) }
    }

    pub fn commit(&self) -> IdCommit {
        digest50(b"bushel.id.principal.v1", &[&self.key_hash])
    }

    pub fn id(&self) -> PrincipalId {
        compact_index(&self.commit())
    }
}
