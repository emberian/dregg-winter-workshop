//! A runnable host for bushels (`lean/PanZk/Bushel`).
//!
//! > "a bushel is more like a class than an object iykwim. (but in a weird metaprogrammable system
//! > where a class itself is an instance of something and that something is maybedistributed)"
//! > — Ember, 2026-12-07
//!
//! The host holds two kinds of object and one journal.
//!
//! * **Class objects.** A bushel is an instance of `MetaBushel` (bushel id `0`): its state is a
//!   [`MetaState`] (`vk`, `floor_spec`, controller, advisory `default_domain`, `min_conservation_grade`,
//!   `transfer_hook`, and method table). Mutable ordering custody lives strictly per-cell in
//!   `anchors: BTreeMap<CellId, AnchorSlot>`. A class is created by [`BushelHost::register_bushel`]
//!   and changed by [`BushelHost::upgrade_bushel_vk`] and [`BushelHost::set_bushel_transfer_hook`],
//!   while individual cells migrate independently via [`BushelHost::migrate_cell`] and two-phase
//!   `HostOp::Freeze` + [`BushelHost::activate_on_target`]. The bushel's id is
//!   the instance id of its class object and never depends on `vk`, so an upgrade leaves the id,
//!   and the id of every asset the bushel issues, where it was.
//! * **Tab escrows.** Instances of the tab escrow bushel, stepped by [`tab_step`], which
//!   evaluates the circuit Lean emits for the whole step, refusal reason included
//!   (`PanZk.Bushel.TabStepEmit`, [`TAB_STEP_WPROG_BYTES`]) and decodes its cells; the host
//!   holds no transcription of `PanZk.Bushel.Examples.tabStep`.
//! * **The journal.** Every submitted call appends one entry: an [`AcceptedReceipt`] (nullifier,
//!   next commitment, deltas, ordering domain) or a [`RefusalReceipt`] with a typed reason. A
//!   refused call changes no state and advances no sequence number. Entries are hash-chained;
//!   [`BushelHost::verify_log`] recomputes the chain.
//!
//! **Authority.** A step takes an [`AuthCtx`], and an `AuthCtx` can only be made by
//! [`BushelHost`] from a [`SignedCall`]: the caller's tag on the call is checked, the call's
//! [`CallAuthority`] yields its grant, and the grant must not have expired at the verified era.
//! The context names the object the call is on, and a grant counts only on an object its
//! [`GrantScope`] covers: an allowance on one escrow is nothing on its sibling, and nothing on a
//! class object, whatever its operation bits say. A grant's budget is the interval
//! `[offset, offset + cap)` of its root's units, and a child's interval lies inside its
//! parent's, so children with disjoint intervals never spend the same unit. A grant may wait on
//! third parties ([`ThirdPartyCaveat`]); it counts only when the call carries each verifier's
//! [`SignedDischarge`] for the caller. One thing widens what a caller may do, as its root
//! declared: a root-tagged [`AmplifyRule`] lets a caller holding the rule's `sealer` and
//! presenting a second grant with its `unsealer` do the operation the rule `yields`
//! ([`CallEvidence`]).
//! A [`CallAuthority::Chain`] shows every link, each checked to be issued by the previous holder
//! and to attenuate the previous grant. A [`CallAuthority::Folded`] shows none: the
//! authenticator checks a proof that the chain exists ([`CallAuthenticator::verify_folded`]);
//! with the `cap-fold` feature, `bushel_cap_fold::ZkCapFoldAuthenticator` checks a
//! zero-knowledge folded capability presentation that hides every intermediate holder, caveat,
//! registry slot and the hop count. The verified era is
//! the era of the anchor root the host holds for the bushel's ordering domain
//! ([`OrderingDomain::judge`]); no call carries an era.
//!
//! **Off-spine sessions.** The two parties of an escrow can hold it off-spine
//! ([`HostOp::Hold`]) and then step it on their own hosts, touching no anchor: one party makes a
//! step ([`BushelHost::offspine_propose`]) and hands the other a [`PeerTurn`], which the other
//! checks against its own copy and applies ([`BushelHost::offspine_accept`]). A turn may carry a
//! `ZkSlab` proof of the step and a filled residual membrane
//! ([`crate::residual_membrane`]) the session has pinned. Only calls that need no anchor
//! ([`tab_needs_anchor`], the transcription of `PubLeg.needsAnchor`) are stepped this way. The
//! session folds into one [`Settlement`] that both parties sign; the anchor checks the
//! signatures and the escrow's invariant and applies it as one entry
//! ([`BushelHost::settle_offspine`]). Without the other party's signature, either one exits by
//! showing the anchor the signed calls of the chain ([`BushelHost::exit_contested`]); a shorter
//! chain is a prefix, and the rest can be shown after it. While an instance is held the anchor
//! takes nothing else on it but a call that reads a deadline.
//!
//! **Leaving a live anchor.** A bushel moves between two hosts in two phases, the transcription
//! of `PanZk.Bushel.migStep`: [`HostOp::Freeze`] on the source, after which the source refuses
//! every call on the bushel and has a [`FinalityReceipt`]; then
//! [`BushelHost::activate_on_target`] on the host whose home is the receipt's target, which asks
//! a [`FinalityOracle`] whether the source issued the receipt and refuses an epoch it has seen.
//! How a target learns that a source is final is the oracle's business; the one here reads the
//! source host.
//!
//! What this file does not do. Tags are checked through [`CallAuthenticator`]. The
//! [`MacKeyring`] here is a symmetric test authenticator whose keys the host holds;
//! [`crate::spined::Mldsa44Keyring`] instead verifies public signatures without holding user
//! secrets. The floor
//! check of an upgrade is a [`FloorChecker`] the embedder supplies: it answers for the new code
//! refining the floor, for the new code leaving no live instance without a way on, and for a
//! new layout reading every commitment the old one reads. Only the tab escrow has a
//! circuit: when [`BushelHost::set_tab_circuit`] has loaded the `WPRG` bytes Lean emits for
//! `PanZk.Bushel.Examples.tabProg` (the proving circuit), every tab call is also run through
//! that circuit and the host refuses to proceed if it and [`tab_step`] disagree. Both are
//! Lean-emitted: `tabProg` reports accept or refuse and the cells, and the total-step circuit
//! [`tab_step`] evaluates also reports the reason (`tab_step_circuit_refines`).

use crate::bundle::{
    BinZkProfile, WordBundle, WordBundleSpec, WordBundleStatement, WordBundleZkProof,
    prove_word_bundle_zk, prove_word_bundle_zk_with_context, verify_word_bundle_zk,
    verify_word_bundle_zk_with_context,
};
use crate::residual_membrane::{
    MembraneFillProof, MembraneFillStatement, ResidualCircuitVk, SemDslMembraneVk,
    verify_membrane_fill, verify_semdsl_membrane_fill_with_mode,
};
use dsig_field::keccak::{digest50_framed, turboshake256};
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::sha256;
use dsig_slab::blinded_port::{digest50_pub_words, salt_words, turboshake12_commit_trace};
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit};
use dsig_slab::zk::ZkPcsMode;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, OnceLock};

pub use dregg_tab::{
    AllowanceId as PaywordAllowanceId, DEFAULT_MAX_STEP_TICKS as PAYWORD_DEFAULT_MAX_STEP_TICKS,
    Digest32 as PaywordDigest32, MAX_ALLOWANCE_TICKS as PAYWORD_MAX_ALLOWANCE_TICKS,
    TAB_VOUCHER_WIRE_BYTES, TAB_VOUCHER_WIRE_MAGIC, TabId as PaywordTabId, TabTickVoucher,
};

mod agent;
pub mod identity;
mod op_bond;
mod pay_vault;
mod snapshot;
pub use agent::{
    AgentCallStatus, EXPIRY_BUCKET_STRIDE, agent_handler_message, agent_open_message, agent_twist_message, tool_call_tree_message,
};
pub use op_bond::{
    BOND_SLASH_BPS, BOND_UNBOND_ERAS, BondLedger, BondOp, BondOutcome, BondRefusal, OperatorBond, ScanSlashClaim,
    ScanSlashed, ServedModel, SignedBondOp,
};
pub use pay_vault::{
    AccountId, SignedVaultOp, VAULT_CLOSE_GRACE_ERAS, VaultLedger, VaultOp, VaultOutcome, VaultRefusal,
    principal_account,
};

pub type PrincipalId = u64;
pub type BushelId = u64;
pub type InstanceId = u64;
pub type Digest50 = [u8; 50];

/// The id of `MetaBushel`, the bushel whose instances are bushels.
pub const META_BUSHEL_ID: BushelId = 0;

/// Bits of the operations in a grant's mask.
pub const TAB_SETTLE_BIT: u32 = 0;
pub const TAB_ROLL_BIT: u32 = 1;
pub const TAB_EXPIRE_BIT: u32 = 2;
pub const META_UPGRADE_BIT: u32 = 0;
pub const META_MIGRATE_BIT: u32 = 1;
pub const META_TRANSFER_HOOK_BIT: u32 = 2;
pub const META_MIN_GRADE_BIT: u32 = 3;
pub const META_RATCHET_BIT: u32 = 4;

/// Canonical per-cell identifier `(BushelId, InstanceId)` (`PanZk.Bushel.CellId`).
/// Mutable ordering custody and two-phase anchor migration live strictly per `CellId`.
pub type CellId = (BushelId, InstanceId);

/// Single-source certification taint lattice (`PanZk.Bushel.CertGrade`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CertGrade {
    /// A zero-knowledge proof checked before the step takes effect.
    ImmediateZk,
    /// A bonded optimistic claim, final after `window_slots` unless refuted.
    OptimisticWindow { min_bond: u64, window_slots: u64 },
}

impl Default for CertGrade {
    fn default() -> Self {
        Self::ImmediateZk
    }
}

impl CertGrade {
    pub fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::ImmediateZk, g) | (g, Self::ImmediateZk) => g,
            (
                Self::OptimisticWindow { min_bond: b1, window_slots: w1 },
                Self::OptimisticWindow { min_bond: b2, window_slots: w2 },
            ) => Self::OptimisticWindow { min_bond: b1.min(b2), window_slots: w1.max(w2) },
        }
    }

    pub fn admits(self, value_at_risk: u64) -> bool {
        match self {
            Self::ImmediateZk => true,
            Self::OptimisticWindow { min_bond, .. } => value_at_risk <= min_bond,
        }
    }

    pub fn final_after(self) -> u64 {
        match self {
            Self::ImmediateZk => 0,
            Self::OptimisticWindow { window_slots, .. } => window_slots,
        }
    }

    pub(crate) fn bytes(self) -> Vec<u8> {
        match self {
            Self::ImmediateZk => vec![0u8],
            Self::OptimisticWindow { min_bond, window_slots } => {
                let mut v = Vec::with_capacity(17);
                v.push(1u8);
                v.extend_from_slice(&min_bond.to_le_bytes());
                v.extend_from_slice(&window_slots.to_le_bytes());
                v
            }
        }
    }
}

/// seL4-asymmetric notification capability rights (`PanZk.Bushel.IdealVat.NotifyRights`):
/// permits ONLY `{reset, receive, notify}` — NEVER `Call`, `Reply`, or `Grant`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NotifyRights {
    pub can_reset: bool,
    pub can_receive: bool,
    pub can_notify: bool,
}

/// General capability rights distinguishing notification rights from endpoint call/grant rights.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CapRight {
    Reset,
    Receive,
    Notify,
    Call,
    Reply,
    Grant,
}

impl NotifyRights {
    pub const NOTIFY_ONLY: Self = Self { can_reset: false, can_receive: false, can_notify: true };
    pub const ALL_NOTIFY: Self = Self { can_reset: true, can_receive: true, can_notify: true };

    /// `NotifyRights.confers`: `Call`, `Reply`, and `Grant` are unconditionally `false`.
    pub fn confers(self, right: CapRight) -> bool {
        match right {
            CapRight::Reset => self.can_reset,
            CapRight::Receive => self.can_receive,
            CapRight::Notify => self.can_notify,
            CapRight::Call | CapRight::Reply | CapRight::Grant => false,
        }
    }

    /// Bit-subset attenuation order (`child <= parent`).
    pub fn attenuates(self, parent: Self) -> bool {
        (!self.can_reset || parent.can_reset)
            && (!self.can_receive || parent.can_receive)
            && (!self.can_notify || parent.can_notify)
    }
}

/// seL4-asymmetric `NotifyCap` (`PanZk.Bushel.IdealVat.NotifyCap`): authorizes depositing
/// `badge` bits covered by `badge_mask` into `target`'s `@confluent` mailbox with `0` anchor
/// touches, and NEVER confers `Call`, `Reply`, or `Grant`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NotifyCap {
    pub target: CellId,
    pub rights: NotifyRights,
    pub badge_mask: u64,
}

impl NotifyCap {
    pub fn attenuates(&self, parent: &Self) -> bool {
        self.target == parent.target
            && self.rights.attenuates(parent.rights)
            && (self.badge_mask & parent.badge_mask) == self.badge_mask
    }

    /// Attenuate this `NotifyCap` by narrowing rights and masking `badge_mask` (never amplifies).
    pub fn attenuate(&self, rights: NotifyRights, badge_mask: u64) -> Option<Self> {
        let child = Self { target: self.target, rights, badge_mask };
        if child.attenuates(self) { Some(child) } else { None }
    }

    pub fn confers(&self, right: CapRight) -> bool {
        self.rights.confers(right)
    }

    pub fn admits_signal(&self, target: CellId, badge: u64) -> bool {
        self.target == target && self.rights.can_notify && (badge & self.badge_mask) == badge
    }
}

const HASH_DOMAIN: u8 = 0x1F;

/// `TurboSHAKE256` over a label and length-prefixed parts, 50 bytes.
pub(crate) fn digest50(label: &[u8], parts: &[&[u8]]) -> Digest50 {
    digest50_framed(label, parts)
}

pub(crate) fn words_bytes(words: &[u64]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_le_bytes()).collect()
}

// ---------------------------------------------------------------------------------------------
// Authmesh
// ---------------------------------------------------------------------------------------------

/// The object a call is on (`PanZk.Bushel.Target`).
pub type Target = (BushelId, InstanceId);

/// The objects a grant is about (`PanZk.Bushel.GrantScope`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GrantScope {
    /// Every object: the scope of the grant a principal holds on itself.
    Any,
    /// Every instance of one bushel.
    Bushel(BushelId),
    /// One instance of one bushel. The class object of bushel `b` is `Object(META_BUSHEL_ID, b)`.
    Object(BushelId, InstanceId),
}

impl GrantScope {
    /// `GrantScope.covers`.
    pub fn covers(&self, target: Target) -> bool {
        match *self {
            GrantScope::Any => true,
            GrantScope::Bushel(b) => target.0 == b,
            GrantScope::Object(b, i) => target == (b, i),
        }
    }

    /// `GrantScope.narrows`: this scope contains no target `parent` does not.
    pub fn narrows(&self, parent: &GrantScope) -> bool {
        match (*self, *parent) {
            (_, GrantScope::Any) => true,
            (GrantScope::Bushel(b), GrantScope::Bushel(p)) => b == p,
            (GrantScope::Object(b, _), GrantScope::Bushel(p)) => b == p,
            (GrantScope::Object(b, i), GrantScope::Object(p, j)) => (b, i) == (p, j),
            _ => false,
        }
    }

    fn bytes(&self) -> [u8; 17] {
        let (tag, b, i) = match *self {
            GrantScope::Any => (0u8, 0, 0),
            GrantScope::Bushel(b) => (1, b, 0),
            GrantScope::Object(b, i) => (2, b, i),
        };
        let mut out = [tag; 17];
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
    /// Per-discharge one-shot nonce tracked as consumed by [`BushelHost`] (`dischargeNonce`).
    pub discharge_nonce: u64,
    /// Optional cryptographic binding to [`SignedCall::action_digest`] (`callBind`).
    pub call_bind: Option<Digest50>,
    pub expiry_era: u64,
}

impl DischargeToken {
    /// Replay-tracking key `(verifier, discharge_nonce)` (`DischargeToken.key`).
    pub fn key(&self) -> (PrincipalId, u64) {
        (self.verifier, self.discharge_nonce)
    }

    /// `DischargeToken.discharges`: matches verifier, caveat id, holder, target scope, and
    /// optional call action digest.
    pub fn discharges(
        &self,
        caveat: &ThirdPartyCaveat,
        holder: PrincipalId,
        target: Target,
        call_digest: Option<&Digest50>,
    ) -> bool {
        self.verifier == caveat.verifier
            && self.caveat_id == caveat.caveat_id
            && self.subject == holder
            && self.target_scope.covers(target)
            && self.call_bind.as_ref().is_none_or(|b| call_digest == Some(b))
    }

    fn bytes(&self) -> Vec<u8> {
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

/// A discharge as a call carries it: the token, tagged by its verifier.
///
/// The discharge of a key-committed zkTLS session caveat ([`crate::zktls_oracle`]) also carries
/// both records and their quorum-attested opening proof; its `tag` is then over
/// [`crate::zktls_oracle::zktls_session_discharge_message`] instead of [`discharge_message`].
/// Legacy free-key transcripts can be decoded for wire compatibility but never authorize a host call.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedDischarge {
    pub token: DischargeToken,
    pub tag: Vec<u8>,
    pub zktls: Option<Box<crate::zktls_oracle::ZkTlsDischargeTranscript>>,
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
    /// The grant a principal holds on itself.
    pub fn own(p: PrincipalId) -> Self {
        Self { root: p, holder: p, scope: GrantScope::Any, ops_mask: u64::MAX, offset: 0, cap: u64::MAX, expiry_era: u64::MAX, caveats: Vec::new() }
    }

    pub fn permits(&self, bit: u32) -> bool {
        bit < 64 && (self.ops_mask >> bit) & 1 == 1
    }

    /// One past the last unit of the slice (`AuthGrant.sliceHi`), or `None` when it does not
    /// fit a word.
    pub fn slice_end(&self) -> Option<u64> {
        self.offset.checked_add(self.cap)
    }

    /// `PanZk.Bushel.Attenuates self parent`: same root, a scope no wider, a sub-mask, a slice
    /// inside the parent's, no later expiry, no caveat dropped. A slice that does not fit a
    /// word attenuates nothing.
    pub fn attenuates(&self, parent: &AuthGrant) -> bool {
        let (Some(end), Some(parent_end)) = (self.slice_end(), parent.slice_end()) else {
            return false;
        };
        self.root == parent.root
            && self.scope.narrows(&parent.scope)
            && self.ops_mask & parent.ops_mask == self.ops_mask
            && parent.offset <= self.offset
            && end <= parent_end
            && self.expiry_era <= parent.expiry_era
            && parent.caveats.iter().all(|c| self.caveats.contains(c))
    }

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
    /// scopes meet. The merged slice is exactly the union of the two (no unit is gained, none
    /// lost), the scope is the meet, the mask the intersection, the expiry the earlier one, and
    /// every caveat of both is kept.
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

    /// `AuthGrant.discharged`: every caveat is answered for `holder` on `target` by one of the
    /// tokens (respecting any call action binding).
    pub fn discharged(
        &self,
        holder: PrincipalId,
        target: Target,
        call_digest: Option<&Digest50>,
        discharges: &[DischargeToken],
    ) -> bool {
        self.caveats.iter().all(|c| { discharges.iter().any(|d| d.discharges(c, holder, target, call_digest))
        })
    }

    pub(crate) fn bytes(&self) -> Vec<u8> {
        let mut v = words_bytes(&[self.root, self.holder, self.ops_mask, self.offset, self.cap, self.expiry_era]);
        v.extend_from_slice(&self.scope.bytes());
        v.extend_from_slice(&(self.caveats.len() as u64).to_le_bytes());
        for c in &self.caveats {
            v.extend_from_slice(&words_bytes(&[c.verifier, c.caveat_id]));
        }
        v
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
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CallEvidence {
    pub amplifier: Option<Amplification>,
    pub discharges: Vec<SignedDischarge>,
}

impl CallEvidence {
    fn bytes(&self) -> Vec<u8> {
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

/// The message the issuer of a delegation link tags.
pub fn link_message(parent: &AuthGrant, child: &AuthGrant) -> Digest50 {
    digest50(b"bushel.authmesh.link", &[&parent.bytes(), &child.bytes()])
}

/// The deployment a [`BushelHost`] answers for: the genesis `chain_id` of the spine that owns it.
pub type HostId = [u8; 32];

/// Deterministic domain of a standalone local host. Unlike [`UNBOUND_HOST_ID`], tags made for this
/// host are still domain-bound; deployment code should select its own genesis with `with_host_id`.
pub const DEFAULT_LOCAL_HOST_ID: HostId = *b"bushel-local-host-id-v1.........";

/// The id of a host that names no deployment. Its principals tag the bare messages, so it shares
/// every tag with every other unbound host: it is for tests and for a host that is not deployed.
pub const UNBOUND_HOST_ID: HostId = [0u8; 32];

/// The bytes a principal tags for the host `host_id`: `message` under that host's domain. Every
/// tag a [`BushelHost`] checks is over these bytes (calls, delegation links, rules, discharges,
/// capability turns, settlements, cohort checkpoints, vault operations, voucher payouts and
/// oracle caveats), so a tag made for one deployment is not a tag on another. For
/// [`UNBOUND_HOST_ID`] these are the bytes of `message` itself.
pub fn host_bound_message(host_id: &HostId, message: &Digest50) -> Digest50 {
    if host_id == &UNBOUND_HOST_ID {
        return *message;
    }
    digest50(b"bushel.host.bind.v1", &[host_id, message])
}

/// Checks a principal's tag on a message, and the folded authority proofs it understands.
pub trait CallAuthenticator {
    /// A proof that a root granted a caller some grant through hops it does not show
    /// ([`CallAuthority::Folded`]). An authenticator without one uses
    /// [`core::convert::Infallible`], so no folded call can be built for it.
    type Folded;

    fn verify(&self, principal: PrincipalId, message: &[u8], tag: &[u8]) -> bool;

    /// The grant `root` gave `caller`, if `proof` proves it for the call message `message`
    /// ([`SignedCall::message`]); `None` if it does not.
    fn verify_folded(&self, root: PrincipalId, caller: PrincipalId, message: &Digest50, proof: &Self::Folded)
    -> Option<AuthGrant>;
}

/// A keyed-hash authenticator for lightweight in-memory unit tests: the host holds one symmetric
/// key per principal, so its tags convince this host only. It accepts no folded proof.
#[derive(Clone, Debug, Default)]
pub struct MacKeyring {
    keys: BTreeMap<PrincipalId, [u8; 32]>,
}

impl MacKeyring {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn enroll(&mut self, principal: PrincipalId, key: [u8; 32]) {
        self.keys.insert(principal, key);
    }

    /// The tag `principal` puts on `message`, if the principal is enrolled.
    pub fn tag(&self, principal: PrincipalId, message: &[u8]) -> Option<Vec<u8>> {
        let key = self.keys.get(&principal)?;
        Some(digest50(b"bushel.authmesh.mac", &[key, message])[..32].to_vec())
    }
}

impl CallAuthenticator for MacKeyring {
    type Folded = core::convert::Infallible;

    fn verify_folded(&self, _: PrincipalId, _: PrincipalId, _: &Digest50, proof: &Self::Folded) -> Option<AuthGrant> {
        match *proof {}
    }

    fn verify(&self, principal: PrincipalId, message: &[u8], tag: &[u8]) -> bool {
        match self.tag(principal, message) {
            // Constant-time comparison of equal-length tags.
            Some(want) => { want.len() == tag.len() && want.iter().zip(tag).fold(0u8, |a, (x, y)| a | (x ^ y)) == 0
            }
            None => false,
        }
    }
}

/// A verified call context (`PanZk.Bushel.AuthCtx`): the caller, the object the call is on, the
/// grant the caller holds, what it presented with it, and the era all of it was checked
/// against. Only [`BushelHost`] constructs one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AuthCtx {
    caller: PrincipalId,
    grant: AuthGrant,
    target: Target,
    verified_era: u64,
    amplifier: Option<(AmplifyRule, AuthGrant)>,
    discharges: Vec<DischargeToken>,
    call_digest: Option<Digest50>,
}

impl AuthCtx {
    pub fn caller(&self) -> PrincipalId {
        self.caller
    }

    pub fn grant(&self) -> &AuthGrant {
        &self.grant
    }

    pub fn target(&self) -> Target {
        self.target
    }

    pub fn verified_era(&self) -> u64 {
        self.verified_era
    }

    pub fn call_digest(&self) -> Option<Digest50> {
        self.call_digest
    }

    /// The word one past the last unit of the grant's slice (`AuthCtx.sliceEnd`). The slice of
    /// a context's grant fits a word: the host builds no context from one that does not.
    pub fn slice_end(&self) -> u64 {
        self.grant.offset.wrapping_add(self.grant.cap)
    }

    /// `AuthCtx.applies`: the scope of `grant` covers `target` and each of its caveats is
    /// discharged for the caller on `target` (respecting any call action binding).
    fn applies(&self, grant: &AuthGrant, target: Target) -> bool {
        grant.scope.covers(target) && grant.discharged(self.caller, target, self.call_digest.as_ref(), &self.discharges)
    }

    /// `AuthCtx.amplified`.
    fn amplified(&self, target: Target, bit: u32) -> bool {
        self.amplifier.as_ref().is_some_and(|(rule, companion)| {
            rule.yields == bit
                && rule.root == self.grant.root
                && companion.root == self.grant.root
                && self.grant.permits(rule.sealer)
                && companion.permits(rule.unsealer)
                && self.applies(&self.grant, target)
                && self.applies(companion, target)
        })
    }

    /// The principal operation `bit` on `target` is done for (`AuthCtx.actsForOn`): the root of
    /// the grant when the grant confers the operation on that target, directly or by
    /// amplification; the caller otherwise.
    pub fn acts_for_on(&self, target: Target, bit: u32) -> PrincipalId {
        let direct = self.applies(&self.grant, target) && self.grant.permits(bit);
        if direct || self.amplified(target, bit) { self.grant.root } else { self.caller }
    }

    /// The principal operation `bit` is done for on the object the call is on
    /// (`AuthCtx.actsFor`).
    pub fn acts_for(&self, bit: u32) -> PrincipalId {
        self.acts_for_on(self.target, bit)
    }

    /// Self-bound authority check (`AuthCtx.actsForSelf`): confers authority on `self_target`
    /// only when `self.target == self_target`, refusing spoofed contexts.
    pub fn acts_for_self(&self, self_target: Target, bit: u32) -> PrincipalId {
        if self.target == self_target { self.acts_for_on(self_target, bit) } else { self.caller }
    }

    /// Whether presented discharge token `d` belongs to `self.caller` (`d.subject == self.caller`)
    /// AND actually answers at least one caveat of `self.grant` or `self.amplifier`'s companion
    /// grant on `target` (`AUDIT_W5_05 H21` & `AUDIT_W5_06 H-7`).
    pub fn discharge_used_by_call(&self, target: Target, d: &DischargeToken) -> bool {
        if d.subject != self.caller {
            return false;
        }
        let cd = self.call_digest.as_ref();
        let in_primary = self
            .grant
            .caveats
            .iter()
            .any(|c| d.discharges(c, self.caller, target, cd));
        if in_primary {
            return true;
        }
        self.amplifier.as_ref().is_some_and(|(_, comp)| {
            comp.caveats
                .iter()
                .any(|c| d.discharges(c, self.caller, target, cd))
        })
    }

    /// Exact `(verifier, discharge_nonce)` keys of presented discharges actually used by this
    /// call's caveats on `target` (`H-7`).
    pub fn used_discharge_keys(&self, target: Target) -> Vec<(PrincipalId, u64)> {
        self.discharges
            .iter()
            .filter(|d| self.discharge_used_by_call(target, d))
            .map(DischargeToken::key)
            .collect()
    }

    /// True iff every presented discharge in `self.discharges` belongs to `self.caller` and
    /// actually answers a caveat of this call (blocking victim-token grief-burning!).
    pub fn all_discharges_used(&self, target: Target) -> bool {
        self.discharges
            .iter()
            .all(|d| self.discharge_used_by_call(target, d))
    }
}

/// Why a call never reached a step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AuthFailure {
    BadCallTag,
    BadLinkTag,
    NotAnAttenuation,
    GrantExpired,
    /// The sequence number of the call is not the target's current one.
    WrongSequence,
    /// The host holds no usable anchor root for the target's ordering domain.
    AnchorExpired,
    UnknownTarget,
    /// A folded authority proof the authenticator does not accept.
    BadAuthorityProof,
    /// An amplification rule that is not the call's root's, or not tagged by it.
    BadRuleTag,
    /// A discharge its verifier did not tag.
    BadDischargeTag,
    /// A discharge of a zkTLS oracle caveat without a transcript whose proof verifies for the
    /// caveat's terms, or a transcript on a discharge of a caveat that asks for none.
    BadOracleTranscript,
    /// Oracle caveat terms their notary did not tag, or that differ from the registered ones.
    BadOracleCaveat,
    DischargeExpired,
    /// A one-shot discharge `(verifier, discharge_nonce)` was already consumed or duplicated.
    DischargeReplayed,
    /// Context target did not match the invoked object's own target identity.
    TargetMismatch,
    /// The caller's slot is empty, or holds no capability to the call's root.
    NoCapability,
    /// On a content-addressed host: the caller, the root or the target has no bound identity.
    UnboundIdentity,
    /// On a content-addressed host: the object being created is not the one its identity's
    /// genesis commits to (another class key or another initial state).
    GenesisMismatch,
    /// A presented one-shot discharge token belonged to another subject or answered no caveat of
    /// the call (`H-7` / `H21`: refused instead of burning a victim's token).
    UnusedOrForeignDischarge,
}

// ---------------------------------------------------------------------------------------------
// Ordering domains
// ---------------------------------------------------------------------------------------------

/// Where the ordered history of an object is anchored (`PanZk.Bushel.OrderingDomain`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OrderingDomain {
    LocalPeer,
    Federation { root_id: Digest50, stale_grace_eras: u64 },
    CheckpointSpine { domain_id: Digest50 },
}

/// What a verifier concludes about the root it holds (`PanZk.Bushel.Freshness`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Freshness {
    Fresh,
    /// Accepted, this many eras behind. The receipt of a call verified this way says so.
    Stale { lag_eras: u64 },
    Expired,
}

impl OrderingDomain {
    /// `PanZk.Bushel.OrderingDomain.judge`.
    pub fn judge(&self, root_era: u64, now_era: u64) -> Freshness {
        match self {
            OrderingDomain::LocalPeer => Freshness::Fresh,
            OrderingDomain::CheckpointSpine { .. } => {
                if now_era <= root_era { Freshness::Fresh } else { Freshness::Expired }
            }
            OrderingDomain::Federation { stale_grace_eras, .. } => {
                if now_era <= root_era {
                    Freshness::Fresh
                } else if now_era - root_era <= *stale_grace_eras {
                    Freshness::Stale { lag_eras: now_era - root_era }
                } else {
                    Freshness::Expired
                }
            }
        }
    }

    fn bytes(&self) -> Vec<u8> {
        match self {
            OrderingDomain::LocalPeer => vec![0],
            OrderingDomain::Federation { root_id, stale_grace_eras } => {
                let mut v = vec![1];
                v.extend_from_slice(root_id);
                v.extend_from_slice(&stale_grace_eras.to_le_bytes());
                v
            }
            OrderingDomain::CheckpointSpine { domain_id } => {
                let mut v = vec![2];
                v.extend_from_slice(domain_id);
                v
            }
        }
    }
}

/// The anchor the host holds: the era of the latest root it has, and its own era.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AnchorView {
    pub root_era: u64,
    pub now_era: u64,
}

// ---------------------------------------------------------------------------------------------
// Steps
// ---------------------------------------------------------------------------------------------

/// `PanZk.Bushel.StepOutcome`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StepOutcome<A, R> {
    Accepted(A),
    Refused(R),
}

/// A signed change of one asset; `delta` is two's complement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AssetDelta {
    pub asset: BushelId,
    pub delta: u64,
}

/// `PanZk.Bushel.Examples.TabState`, in cell order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TabState {
    pub asset: u64,
    pub budget: u64,
    pub grace: u64,
    pub expiry: u64,
    pub settled: u64,
    pub closed: u64,
    pub payer: PrincipalId,
    pub payee: PrincipalId,
}

impl TabState {
    pub fn cells(&self) -> [u64; 8] {
        [self.asset, self.budget, self.grace, self.expiry, self.settled, self.closed, self.payer, self.payee]
    }
}

/// The parameters an escrow is opened with (`TabParams`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TabParams {
    pub asset: u64,
    pub budget: u64,
    pub grace: u64,
    pub expiry: u64,
    pub payer: PrincipalId,
    pub payee: PrincipalId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TabOp {
    Settle { tick: u64 },
    Roll { new_expiry: u64 },
    Expire,
}

impl TabOp {
    pub fn bit(&self) -> u32 {
        match self {
            TabOp::Settle { .. } => TAB_SETTLE_BIT,
            TabOp::Roll { .. } => TAB_ROLL_BIT,
            TabOp::Expire => TAB_EXPIRE_BIT,
        }
    }

    /// The argument words of the call (`tabArgs`): tag, operand, caller, actor, the first unit
    /// and the end of the slice of the caller's grant, era.
    pub fn args(&self, ctx: &AuthCtx) -> [u64; TAB_NARGS] {
        let (tag, x) = match self {
            TabOp::Settle { tick } => (0, *tick),
            TabOp::Roll { new_expiry } => (1, *new_expiry),
            TabOp::Expire => (2, 0),
        };
        [tag, x, ctx.caller, ctx.acts_for(self.bit()), ctx.grant.offset, ctx.slice_end(), ctx.verified_era]
    }
}

/// `PanZk.Bushel.Examples.TabRefusal`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TabRefusal {
    UnauthorizedCaller,
    BudgetExceeded,
    GraceNotElapsed,
    AlreadyClosed,
    StaleTick,
    ExpiryRegress,
}

impl TabRefusal {
    /// The reason with code `w` in the `why` cell (`PanZk.Bushel.Examples.tabWhyDecode`).
    pub fn from_code(w: u64) -> Option<Self> {
        match w {
            1 => Some(Self::UnauthorizedCaller),
            2 => Some(Self::BudgetExceeded),
            3 => Some(Self::GraceNotElapsed),
            4 => Some(Self::AlreadyClosed),
            5 => Some(Self::StaleTick),
            6 => Some(Self::ExpiryRegress),
            _ => None,
        }
    }
}

/// The outcome the twelve output cells of the Lean total tab step from state `s` report
/// (`PanZk.Bushel.Examples.tabDecode`): `why = 0` is an accepted call with the state in cells
/// `0 .. 7` and, when `nDeltas = 1`, the delta in cells `8, 9` (both `0` when `nDeltas = 0`);
/// any other `why` is the refusal with that code, the cells holding `s` and an empty delta port.
/// Canonical: `None` for cells no total step from `s` produces, so no cell is ignored.
pub fn tab_decode(s: &TabState, cells: &[u64; TAB_STEP_NCELLS]) -> Option<StepOutcome<(TabState, Vec<AssetDelta>), TabRefusal>> {
    let state = TabState {
        asset: cells[0],
        budget: cells[1],
        grace: cells[2],
        expiry: cells[3],
        settled: cells[4],
        closed: cells[5],
        payer: cells[6],
        payee: cells[7],
    };
    let (port, why, n_deltas) = ((cells[8], cells[9]), cells[10], cells[11]);
    match (why, n_deltas) {
        (0, 0) if port == (0, 0) => Some(StepOutcome::Accepted((state, Vec::new()))),
        (0, 1) => Some(StepOutcome::Accepted((state, vec![AssetDelta { asset: port.0, delta: port.1 }]))),
        (0, _) => None,
        (why, 0) if state == *s && port == (0, 0) => TabRefusal::from_code(why).map(StepOutcome::Refused),
        _ => None,
    }
}

/// `PanZk.Bushel.Examples.tabStep`, computed by the circuit Lean emits for the total step
/// ([`TabStepCircuit::pinned`], `panzk-zkvm-emit bushel-tab-step`) and decoded by
/// [`tab_decode`]. `tab_step_circuit_refines` proves that every satisfying trace of that
/// circuit carrying the encoded call returns `1` and has output cells whose `tabDecode` is
/// `tabStep`; `tabTotalStep_accepted` that the step is total. Nothing of `tabStep` is written
/// in Rust: the argument words are [`TabOp::args`] (`tabArgs`) and the cells [`TabState::cells`]
/// (`tabCells`).
pub fn tab_step(ctx: &AuthCtx, s: &TabState, op: &TabOp) -> StepOutcome<(TabState, Vec<AssetDelta>), TabRefusal> {
    let circuit = TabStepCircuit::pinned();
    let mut cells = [0u64; TAB_STEP_NCELLS];
    cells[..8].copy_from_slice(&s.cells());
    let out = circuit
        .run(&op.args(ctx), &cells)
        .expect("the pinned Lean total tab step accepts every call (tabTotalStep_accepted)");
    tab_decode(s, &out).expect("the output cells of the Lean total tab step decode (tab_step_decode)")
}

/// Self-bound tab step (`TabEscrowBushel.stepOn`): refuses any context whose `target` does not
/// equal `self_target` before executing [`tab_step`].
pub fn tab_step_on(
    self_target: Target,
    ctx: &AuthCtx,
    s: &TabState,
    op: &TabOp,
) -> StepOutcome<(TabState, Vec<AssetDelta>), TabRefusal> {
    if ctx.target() != self_target {
        return StepOutcome::Refused(TabRefusal::UnauthorizedCaller);
    }
    tab_step(ctx, s, op)
}

/// One method of a class (`MethodEntry`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MethodEntry {
    pub selector: u64,
    pub circuit: Digest50,
    pub confluent: bool,
    pub reads_era: bool,
}

/// The digest of a method table: the `vk` of a class.
pub fn table_digest(table: &[MethodEntry]) -> Digest50 {
    let mut data = Vec::with_capacity(table.len() * 60);
    for m in table {
        data.extend_from_slice(&m.selector.to_le_bytes());
        data.extend_from_slice(&m.circuit);
        data.push(m.confluent as u8);
        data.push(m.reads_era as u8);
    }
    digest50(b"bushel.meta.table", &[&data])
}

/// The state of a class object (`PanZk.Bushel.MetaState`).
/// Strictly anchor-free: mutable ordering custody lives per-cell in `BushelHost::anchors`
/// keyed by `CellId = (BushelId, InstanceId)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MetaState {
    pub vk: Digest50,
    pub floor_spec: Digest50,
    pub controller: PrincipalId,
    /// Advisory default ordering domain for newly created cells of this class.
    pub default_domain: Option<OrderingDomain>,
    /// Minimum certification grade required for conservation turns of this class.
    pub min_conservation_grade: CertGrade,
    /// Optional pinned `SVB6` residual membrane book digest (`IssuerHook` / Token Hook)
    /// discharged on `DRGLINK/BUS/v1` whenever any `MixedJoint` / `CoReceipt` moves non-zero
    /// delta for this `AssetId`.
    pub transfer_hook: Option<Digest50>,
    pub method_table: Vec<MethodEntry>,
    /// The digest of the schema the states of the class's instances are committed under.
    pub layout: Digest50,
    /// How many times the layout has changed.
    pub layout_epoch: u64,
    /// `AuthPolicy.ratchetMinDrop`: `Some(d)` with `d > 0` opens [`MetaOp::RatchetOptimize`] to
    /// every principal; `None` or `Some(0)` keeps it the controller's.
    pub ratchet_min_drop: Option<u64>,
    /// `MetaState.currentMeasure`: [`FloorChecker::measure_of`] of the current code. Every
    /// accepted change of code sets it; a ratchet must bring it down.
    pub current_measure: u64,
}

/// Bit `0` of the leading flag byte of an encoded [`MetaState`]: a default domain follows.
pub const META_FLAG_DEFAULT_DOMAIN: u8 = 1;
/// Bit `1`: the ratchet tail (`ratchet_min_drop`, `current_measure`) follows `layout_epoch`.
/// A class with no ratchet policy and measure `0` sets neither the bit nor the tail, so its
/// encoding, and every commitment and signature over it, is the one it had before ratchets.
pub const META_FLAG_RATCHET: u8 = 2;

impl MetaState {
    /// Whether the encoding carries the ratchet tail ([`META_FLAG_RATCHET`]).
    pub fn has_ratchet_fields(&self) -> bool {
        self.ratchet_min_drop.is_some() || self.current_measure != 0
    }

    /// The leading flag byte of the encoding.
    pub fn flag_byte(&self) -> u8 {
        let mut f = 0u8;
        if self.default_domain.is_some() {
            f |= META_FLAG_DEFAULT_DOMAIN;
        }
        if self.has_ratchet_fields() {
            f |= META_FLAG_RATCHET;
        }
        f
    }

    /// `AuthPolicy.openRatchet`.
    pub fn open_ratchet(&self) -> bool {
        matches!(self.ratchet_min_drop, Some(d) if d > 0)
    }

    /// `AuthPolicy.ratchetDrop`: the policy's least drop, never less than one.
    pub fn ratchet_drop(&self) -> u64 {
        self.ratchet_min_drop.unwrap_or(0).max(1)
    }

    fn bytes(&self) -> Vec<u8> {
        let mut v = Vec::new();
        v.extend_from_slice(&self.vk);
        v.extend_from_slice(&self.floor_spec);
        v.extend_from_slice(&self.controller.to_le_bytes());
        v.push(self.flag_byte());
        if let Some(dom) = self.default_domain {
            v.extend_from_slice(&dom.bytes());
        }
        v.extend_from_slice(&self.min_conservation_grade.bytes());
        match self.transfer_hook {
            Some(hook) => {
                v.push(1);
                v.extend_from_slice(&hook);
            }
            None => v.push(0),
        }
        v.extend_from_slice(&table_digest(&self.method_table));
        v.extend_from_slice(&self.layout);
        v.extend_from_slice(&self.layout_epoch.to_le_bytes());
        if self.has_ratchet_fields() {
            match self.ratchet_min_drop {
                Some(d) => {
                    v.push(1);
                    v.extend_from_slice(&d.to_le_bytes());
                }
                None => v.push(0),
            }
            v.extend_from_slice(&self.current_measure.to_le_bytes());
        }
        v
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MetaOp {
    /// Replace the method table and name the layout its instances are committed under.
    UpgradeVk { new_table: Vec<MethodEntry>, new_layout: Digest50, cert: Vec<u8> },
    /// Update the advisory default ordering domain for future cells (never freezes live cells).
    SetDefaultDomain { to: Option<OrderingDomain> },
    /// Pin or clear the class's `SVB6` `IssuerHook` (Token Hook) verifying key digest.
    SetTransferHook { hook: Option<Digest50> },
    /// Update the class's minimum certification grade for conservation turns.
    SetMinConservationGrade { grade: CertGrade },
    /// Replace the method table by cheaper code that refines the floor, keeps it live and shows
    /// every behaviour of the current code (`MetaOp.ratchetOptimize`). Open to every principal
    /// when the class's `ratchet_min_drop` is positive.
    RatchetOptimize { new_table: Vec<MethodEntry>, new_layout: Digest50, cert: Vec<u8> },
}

/// `PanZk.Bushel.MetaRefusal`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MetaRefusal {
    UnauthorizedCaller,
    /// The certificate does not show that the new code refines the floor and keeps it live.
    FloorRegression,
    /// The upgrade names another layout and the certificate does not show that it reads every
    /// commitment the current one reads, or the layout epoch is exhausted.
    LayoutIncompatible,
    /// The ratchet's code is not at least the policy's drop cheaper than the current code.
    MeasureNotReduced,
    /// The certificate does not show that the ratchet's code keeps every behaviour of the
    /// current code.
    GoodhartFeatureLoss,
    /// A live continuation requires a method absent from the proposed table.
    PendingHandler,
}

/// The certificate checks of a class upgrade (`PanZk.Bushel.FloorTheory`).
pub trait FloorChecker {
    /// `FloorTheory.check`: the certificate shows that code `vk` refines the floor (every
    /// behaviour of the code is one the floor permits) and keeps it live (out of every
    /// situation the floor counts as live, the code admits a behaviour that makes progress).
    /// Refinement alone is not enough to return `true`: code that refuses every call refines
    /// every floor, and accepting it strands every instance.
    fn check(&self, vk: &Digest50, floor: &Digest50, cert: &[u8]) -> bool;

    /// `FloorTheory.checkLayout`: the certificate shows that layout `new` reads every state
    /// commitment layout `old` reads. A checker that certifies no layout change says `false`.
    fn check_layout(&self, _old: &Digest50, _new: &Digest50, _cert: &[u8]) -> bool {
        false
    }

    /// `FloorTheory.measureOf`: what running code `vk` costs (rows, multiplications,
    /// constraints). A checker that does not measure leaves every code at `0`, and no ratchet is
    /// accepted.
    fn measure_of(&self, _vk: &Digest50) -> u64 {
        0
    }

    /// `FloorTheory.checkPreserves`: the certificate shows that code `new` shows every behaviour
    /// code `old` shows. Without it a measure that counts rows rewards code that refuses calls.
    fn check_preserves(&self, _old: &Digest50, _new: &Digest50, _cert: &[u8]) -> bool {
        false
    }
}

/// The layout epoch after a change of code to `new_layout`, or `None` when the layout changes and
/// the certificate does not show it compatible or the epoch is exhausted (`MetaState.upgraded`).
fn next_layout_epoch<F: FloorChecker>(floor: &F, s: &MetaState, new_layout: &Digest50, cert: &[u8]) -> Option<u64> {
    if *new_layout == s.layout {
        return Some(s.layout_epoch);
    }
    match s.layout_epoch.checked_add(1) {
        Some(next) if floor.check_layout(&s.layout, new_layout, cert) => Some(next),
        _ => None,
    }
}

/// `PanZk.Bushel.metaStep`.
pub fn meta_step<F: FloorChecker>(floor: &F, ctx: &AuthCtx, s: &MetaState, op: &MetaOp) -> StepOutcome<MetaState, MetaRefusal> {
    match op {
        MetaOp::UpgradeVk { new_table, new_layout, cert } => {
            if ctx.acts_for(META_UPGRADE_BIT) != s.controller {
                return StepOutcome::Refused(MetaRefusal::UnauthorizedCaller);
            }
            let vk = table_digest(new_table);
            if !floor.check(&vk, &s.floor_spec, cert) {
                return StepOutcome::Refused(MetaRefusal::FloorRegression);
            }
            let Some(layout_epoch) = next_layout_epoch(floor, s, new_layout, cert) else {
                return StepOutcome::Refused(MetaRefusal::LayoutIncompatible);
            };
            let current_measure = floor.measure_of(&vk);
            StepOutcome::Accepted(MetaState {
                vk,
                method_table: new_table.clone(),
                layout: *new_layout,
                layout_epoch,
                current_measure,
                ..s.clone()
            })
        }
        MetaOp::RatchetOptimize { new_table, new_layout, cert } => {
            if ctx.acts_for(META_RATCHET_BIT) != s.controller && !s.open_ratchet() {
                return StepOutcome::Refused(MetaRefusal::UnauthorizedCaller);
            }
            let vk = table_digest(new_table);
            let new_measure = floor.measure_of(&vk);
            match new_measure.checked_add(s.ratchet_drop()) {
                Some(bound) if bound <= s.current_measure => {}
                _ => return StepOutcome::Refused(MetaRefusal::MeasureNotReduced),
            }
            if !floor.check(&vk, &s.floor_spec, cert) {
                return StepOutcome::Refused(MetaRefusal::FloorRegression);
            }
            if !floor.check_preserves(&s.vk, &vk, cert) {
                return StepOutcome::Refused(MetaRefusal::GoodhartFeatureLoss);
            }
            let Some(layout_epoch) = next_layout_epoch(floor, s, new_layout, cert) else {
                return StepOutcome::Refused(MetaRefusal::LayoutIncompatible);
            };
            StepOutcome::Accepted(MetaState {
                vk,
                method_table: new_table.clone(),
                layout: *new_layout,
                layout_epoch,
                current_measure: new_measure,
                ..s.clone()
            })
        }
        MetaOp::SetDefaultDomain { to } => {
            if ctx.acts_for(META_MIGRATE_BIT) != s.controller {
                return StepOutcome::Refused(MetaRefusal::UnauthorizedCaller);
            }
            StepOutcome::Accepted(MetaState { default_domain: *to, ..s.clone() })
        }
        MetaOp::SetTransferHook { hook } => {
            if ctx.acts_for(META_TRANSFER_HOOK_BIT) != s.controller {
                return StepOutcome::Refused(MetaRefusal::UnauthorizedCaller);
            }
            StepOutcome::Accepted(MetaState { transfer_hook: *hook, ..s.clone() })
        }
        MetaOp::SetMinConservationGrade { grade } => {
            if ctx.acts_for(META_MIN_GRADE_BIT) != s.controller {
                return StepOutcome::Refused(MetaRefusal::UnauthorizedCaller);
            }
            StepOutcome::Accepted(MetaState { min_conservation_grade: *grade, ..s.clone() })
        }
    }
}

/// Self-bound meta step (`MetaBushel.stepOn`): refuses any context whose `target` does not
/// equal `self_target` before executing [`meta_step`].
pub fn meta_step_on<F: FloorChecker>(
    floor: &F,
    self_target: Target,
    ctx: &AuthCtx,
    s: &MetaState,
    op: &MetaOp,
) -> StepOutcome<MetaState, MetaRefusal> {
    if ctx.target() != self_target {
        return StepOutcome::Refused(MetaRefusal::UnauthorizedCaller);
    }
    meta_step(floor, ctx, s, op)
}

/// A method whose selector has this bit set is an exit of its class: a turn that moves an
/// instance's holdings out to their owners. Under the floor only exits are admitted.
pub const EXIT_METHOD_BIT: u64 = 1 << 63;

/// `PanZk.Bushel.admitsTurnVk`: a verifier admits a turn proved under the class's current method
/// table, and an exit proved under the floor. The floor never changes
/// (`unilateral_floor_exit_survives_any_upgrade`), so an exit stays provable when the current
/// table names circuits nobody was given. The exit does not depend on the host either: a user
/// can carry the floor table and exit circuit with the turn
/// ([`BushelHost::submit_floor_exit_with_witness_circuit`]).
pub fn admits_turn_vk(ms: &MetaState, is_exit: bool, turn_vk: &Digest50) -> bool {
    *turn_vk == ms.vk || (is_exit && *turn_vk == ms.floor_spec)
}

/// A turn on an instance of a class, proved under one method circuit of the method table whose
/// digest is `under_vk`: the class's current `vk`, or its `floor_spec` for an exit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClassTurn {
    pub bushel_id: BushelId,
    pub instance_id: InstanceId,
    pub under_vk: Digest50,
    pub method_circuit: Digest50,
    pub nullifier: Digest50,
    pub next_commit: Digest50,
    pub pub_io: Vec<u64>,
    pub profile: BinZkProfile,
    pub mode: ZkPcsMode,
    pub proof: SlabCircuitProof,
}

/// Transcript binding of a class turn: the instance, the table and circuit it is proved under
/// and the commitments it consumes and creates.
#[allow(clippy::too_many_arguments)]
fn class_turn_context(
    bushel_id: BushelId,
    instance_id: InstanceId,
    under_vk: &Digest50,
    method_circuit: &Digest50,
    nullifier: &Digest50,
    next_commit: &Digest50,
) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(b"bushel.class_turn.v1");
    out.extend_from_slice(&words_bytes(&[bushel_id, instance_id]));
    out.extend_from_slice(under_vk);
    out.extend_from_slice(method_circuit);
    out.extend_from_slice(nullifier);
    out.extend_from_slice(next_commit);
    out
}

/// Deterministic witness-bound RNG helper (used directly by unit tests and wrapped by
/// [`proof_rng`] with fresh OS CSPRNG entropy for all production provers).
fn proof_rng_fixed(label: &[u8], seed: &[u8; 32], context: &[u8], pub_io: &[u64], witness: &[u64]) -> XofRng {
    let d = digest50_framed(label, &[seed, context, &words_bytes(pub_io), &words_bytes(witness)]);
    let mut mixed = [0u8; 32];
    mixed.copy_from_slice(&d[..32]);
    XofRng::from_seed(mixed)
}

/// The prover's randomness for one proof: 32 bytes of fresh OS CSPRNG entropy mixed with
/// `caller_entropy` ([`crate::fresh_zk_seed`]), then bound to the transcript context, public
/// words, and witness.
fn proof_rng(
    label: &[u8],
    caller_entropy: &[u8; 32],
    context: &[u8],
    pub_io: &[u64],
    witness: &[u64],
) -> Result<XofRng, HostError> {
    let fresh = crate::fresh_zk_seed(label, *caller_entropy)
        .map_err(|e| HostError::Circuit(format!("operating-system entropy unavailable: {e}")))?;
    Ok(proof_rng_fixed(label, &fresh, context, pub_io, witness))
}

/// Prove a [`ClassTurn`] on `circuit` with public words `pub_io` and witness `witness`. The
/// proof's randomness mixes fresh OS CSPRNG entropy with `seed` ([`proof_rng`]).
#[allow(clippy::too_many_arguments)]
pub fn prove_class_turn(
    circuit: &LoadedSlabCircuit,
    bushel_id: BushelId,
    instance_id: InstanceId,
    under_vk: Digest50,
    nullifier: Digest50,
    next_commit: Digest50,
    pub_io: Vec<u64>,
    witness: &[u64],
    profile: BinZkProfile,
    mode: ZkPcsMode,
    seed: [u8; 32],
) -> Result<ClassTurn, HostError> {
    let method_circuit = *circuit.digest50();
    let ctx = class_turn_context(bushel_id, instance_id, &under_vk, &method_circuit, &nullifier, &next_commit);
    let mut rng = proof_rng(b"bushel.class_turn.rng.v1", &seed, &ctx, &pub_io, witness)?;
    let proof = prove_slab_circuit(circuit, &pub_io, witness, &ctx, profile, mode, &mut rng)
        .map_err(|e| HostError::Circuit(format!("class turn prove: {e:?}")))?;
    Ok(ClassTurn { bushel_id, instance_id, under_vk, method_circuit, nullifier, next_commit, pub_io, profile, mode, proof })
}

/// Why a host refuses a [`ClassTurn`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClassTurnRefusal {
    UnknownClass,
    Frozen,
    /// On a content-addressed host: the instance has no bound identity, or its genesis commits
    /// to another initial state.
    GenesisMismatch,
    /// `under_vk` is neither the current table nor a registered floor table of the class.
    TableNotAdmitted,
    /// The method is not in the table the turn names.
    MethodNotInTable,
    /// The turn is proved under the floor and its method is not an exit (`admitsTurnVk`).
    FloorAdmitsExitsOnly,
    /// The host does not hold the circuit the method names.
    CircuitWithheld,
    /// A floor exit carried its own circuit bytes and they do not load, or load to another
    /// circuit than the method names ([`BushelHost::submit_floor_exit_with_witness_circuit`]).
    SuppliedCircuitMismatch,
    /// The nullifier was consumed before.
    Replayed,
    /// The turn is proved at another profile than the host's ([`BushelHost::zk_profile`]).
    ProfileMismatch,
    /// The turn is proved under another commitment backend than the host's
    /// ([`BushelHost::zk_pcs_mode`]).
    ModeMismatch,
    /// The instance was never opened ([`BushelHost::open_class_instance`]).
    UnknownInstance,
    /// The proof's public words do not carry the instance's recorded state as their pre-state,
    /// carry a non-canonical state digest, or carry another post-state than `next_commit`.
    StateNotBound,
    BadProof,
}

/// The last `2 * 7` public words of every method circuit a [`ClassTurn`] is proved on: the
/// instance's state commitment before the turn, then after it, each a `Digest50` in
/// [`digest50_pub_words`] form. The salted cell operation (`[debit, credit] ++ oldLeaf ++
/// newLeaf`) has this shape.
pub const CLASS_TURN_STATE_WORDS: usize = 14;

/// The `(pre, post)` state commitments a class turn's public words carry, or `None` when there
/// are too few words or a digest's last word has bits above its 16.
pub fn class_turn_states(pub_io: &[u64]) -> Option<(Digest50, Digest50)> {
    let tail = pub_io.len().checked_sub(CLASS_TURN_STATE_WORDS).map(|at| &pub_io[at..])?;
    let digest = |w: &[u64]| -> Option<Digest50> {
        let words: [u64; 7] = w.try_into().ok()?;
        (words[6] >> 16 == 0).then(|| dsig_field::keccak::words_to_digest50(&words))
    };
    Some((digest(&tail[..7])?, digest(&tail[7..])?))
}

// ---------------------------------------------------------------------------------------------
// Calls and receipts
// ---------------------------------------------------------------------------------------------

/// The 32-byte PayWord `chain_id` of a `BushelHost` tab escrow, domain-separated from Solana
/// `DRGTAB/CHAIN/v1` while using the same `dregg-tab` `DVCH0001` voucher wire format. It is the
/// only `chain_id` [`HostOp::PinPayword`] accepts for that escrow on the host `host_id`
/// ([`BushelHost::host_id`]), so a chain anchored on another deployment or another
/// ledger is never also payable here.
pub fn bushel_tab_chain_id(
    host_id: &HostId,
    bushel_id: BushelId,
    instance_id: InstanceId,
    payword_id: &PaywordTabId,
    allowance_id: &PaywordAllowanceId,
    payer: PrincipalId,
    worker: PrincipalId,
) -> PaywordDigest32 {
    let mut pre = Vec::with_capacity(16 + 32 + 16 + 32 + 32 + 16);
    pre.extend_from_slice(b"DRGTAB/BUSHEL/v2");
    pre.extend_from_slice(host_id);
    pre.extend_from_slice(&bushel_id.to_le_bytes());
    pre.extend_from_slice(&instance_id.to_le_bytes());
    pre.extend_from_slice(payword_id);
    pre.extend_from_slice(allowance_id);
    pre.extend_from_slice(&payer.to_le_bytes());
    pre.extend_from_slice(&worker.to_le_bytes());
    sha256(&pre)
}

/// Parameters pinning a `dregg-tab` 24-round `Keccak-256` PayWord stream onto an open `Tab`
/// escrow on [`BushelHost`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TabPaywordParams {
    /// 32-byte `PayWord` `tab_id` carried in every `DTIK0001` / `DVCH0001` frame.
    pub payword_id: PaywordTabId,
    /// 32-byte `allowance_id` carried in every `DTIK0001` / `DVCH0001` frame.
    pub allowance_id: PaywordAllowanceId,
    /// 32-byte domain `chain_id` used inside `H(x) = Keccak256("DTABPW01" || payword_id || chain_id || x)`:
    /// [`bushel_tab_chain_id`] of the escrow, its payer and `worker`.
    pub chain_id: PaywordDigest32,
    /// Commitment root `H^{max_ticks}(pay_seed)`.
    pub pay_root: PaywordDigest32,
    /// Total ticks funded by this PayWord chain (`1..=PAYWORD_MAX_ALLOWANCE_TICKS`).
    pub max_ticks: u32,
    /// Atomic units paid per PayWord tick (`max_ticks * fee_per_tick <= remaining tab budget`).
    pub fee_per_tick: u64,
    /// Per-claim DoS bound on `delta = tick - settled_ticks` (`>= 1`).
    pub max_step_ticks: u32,
    /// Worker receiving `delta * fee_per_tick` (must equal `tab.payee`).
    pub worker: PrincipalId,
}

impl TabPaywordParams {
    fn bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(32 * 4 + 4 + 8 + 4 + 8);
        out.extend_from_slice(&self.payword_id);
        out.extend_from_slice(&self.allowance_id);
        out.extend_from_slice(&self.chain_id);
        out.extend_from_slice(&self.pay_root);
        out.extend_from_slice(&self.max_ticks.to_le_bytes());
        out.extend_from_slice(&self.fee_per_tick.to_le_bytes());
        out.extend_from_slice(&self.max_step_ticks.to_le_bytes());
        out.extend_from_slice(&self.worker.to_le_bytes());
        out
    }
}

/// Live `dregg-tab` `DVCH0001` PayWord checkpoint state anchored to a `Tab` escrow on [`BushelHost`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TabPaywordAnchor {
    pub payword_id: PaywordTabId,
    pub allowance_id: PaywordAllowanceId,
    pub chain_id: PaywordDigest32,
    pub pay_root: PaywordDigest32,
    /// Last settled tip preimage (`pay_root` while `settled_ticks == 0`).
    pub last_tip: PaywordDigest32,
    pub settled_ticks: u32,
    pub max_ticks: u32,
    pub fee_per_tick: u64,
    pub max_step_ticks: u32,
    pub worker: PrincipalId,
}

impl TabPaywordAnchor {
    fn bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(32 * 5 + 4 + 4 + 8 + 4 + 8);
        out.extend_from_slice(&self.payword_id);
        out.extend_from_slice(&self.allowance_id);
        out.extend_from_slice(&self.chain_id);
        out.extend_from_slice(&self.pay_root);
        out.extend_from_slice(&self.last_tip);
        out.extend_from_slice(&self.settled_ticks.to_le_bytes());
        out.extend_from_slice(&self.max_ticks.to_le_bytes());
        out.extend_from_slice(&self.fee_per_tick.to_le_bytes());
        out.extend_from_slice(&self.max_step_ticks.to_le_bytes());
        out.extend_from_slice(&self.worker.to_le_bytes());
        out
    }
}

/// The payout binding of a voucher settled on the host alone: it moves the escrow and directs
/// no output.
pub const PAYWORD_PAYOUT_LEDGER: Digest50 = [0u8; 50];

/// The message the anchor's worker tags to settle `voucher_bytes` on `(bushel_id, instance_id)`
/// and direct the payout to `binding`.
pub fn payword_payout_message(
    bushel_id: BushelId,
    instance_id: InstanceId,
    voucher_bytes: &[u8; TAB_VOUCHER_WIRE_BYTES],
    binding: &Digest50,
) -> Digest50 {
    digest50(
        b"bushel.payword.payout",
        &[&words_bytes(&[bushel_id, instance_id])[..], &voucher_bytes[..], &binding[..]],
    )
}

/// Where the payout of one voucher settlement goes, as the worker the anchor records directs it.
/// A `DVCH0001` voucher names no recipient, so the voucher alone moves nothing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PaywordPayout {
    /// [`PAYWORD_PAYOUT_LEDGER`], or a digest of the outputs of the turn that carries the
    /// settlement.
    pub binding: Digest50,
    /// The tag of [`TabPaywordAnchor::worker`] over [`payword_payout_message`].
    pub worker_tag: Vec<u8>,
}

/// Who a voucher settlement pays.
enum PaywordPayee<'a> {
    /// The authenticated caller of a signed call.
    Caller(PrincipalId),
    Directed(&'a PaywordPayout),
}

/// Typed refusals for `dregg-tab` `DVCH0001` PayWord anchoring and voucher settlement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PaywordRefusal {
    /// The settlement is not the anchor's worker's: its payout would go to someone else.
    PayeeNotWorker,
    /// The pinned `chain_id` is not [`bushel_tab_chain_id`] of the escrow.
    ForeignChainId,
    InvalidParams,
    AlreadyPinned,
    NotPinned,
    MalformedVoucher,
    TabIdMismatch,
    AllowanceIdMismatch,
    StaleOrOutOfRange,
    StepTooLarge,
    InvalidPreimage,
    BudgetExceeded,
    AlreadyClosed,
}

/// What a call asks for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HostOp {
    /// Create the class object of a new bushel.
    Register { genesis: MetaState, cert: Vec<u8> },
    Meta(MetaOp),
    /// Create an escrow instance of the target bushel.
    OpenTab(TabParams),
    Tab(TabOp),
    /// Hold the target escrow off-spine. One of its two parties asks.
    Hold,
    /// Phase one of leaving this anchor: stop ordering ONLY the target cell `(bushel_id, instance_id)`
    /// and release it to `to` (never freezes sibling cells or the class!).
    Freeze { to: OrderingDomain },
    /// Move a single cell `(bushel_id, instance_id)` to another ordering domain without touching
    /// sibling cells or class-level `MetaState`.
    MigrateCell { to: OrderingDomain },
    /// Pin a `dregg-tab` 24-round `Keccak-256` PayWord root onto an open tab escrow.
    PinPayword(TabPaywordParams),
    /// Settle an aggregated `108 B` `DVCH0001` PayWord voucher on a PayWord-anchored tab escrow.
    SettlePaywordVoucher { voucher_bytes: [u8; TAB_VOUCHER_WIRE_BYTES] },
    /// Pay one cell of a bonded cohort's object to its owner, on the owner's opening of the
    /// cell's salted leaf. Taken by [`BushelHost::contested_peer_cell_exit`].
    PeerExit { cell: u64, value: u64, salt: LeafSalt },
}

impl HostOp {
    fn bytes(&self) -> Vec<u8> {
        match self {
            HostOp::Register { genesis, cert } => [&[0u8][..], &genesis.bytes(), cert].concat(),
            HostOp::Meta(MetaOp::UpgradeVk { new_table, new_layout, cert }) => [&[1u8][..], &table_digest(new_table), new_layout, cert].concat(),
            HostOp::Meta(MetaOp::SetDefaultDomain { to }) => match to {
                Some(dom) => [&[2u8, 1u8][..], &dom.bytes()].concat(),
                None => vec![2u8, 0u8],
            },
            HostOp::OpenTab(p) => [&[3u8][..], &words_bytes(&[p.asset, p.budget, p.grace, p.expiry, p.payer, p.payee])].concat(),
            HostOp::Tab(TabOp::Settle { tick }) => [&[4u8][..], &tick.to_le_bytes()].concat(),
            HostOp::Tab(TabOp::Roll { new_expiry }) => { [&[5u8][..], &new_expiry.to_le_bytes()].concat()
            }
            HostOp::Tab(TabOp::Expire) => vec![6u8],
            HostOp::Hold => vec![7u8],
            HostOp::Freeze { to } => [&[8u8][..], &to.bytes()].concat(),
            HostOp::PinPayword(p) => [&[9u8][..], &p.bytes()].concat(),
            HostOp::SettlePaywordVoucher { voucher_bytes } => { [&[10u8][..], &voucher_bytes[..]].concat()
            }
            HostOp::PeerExit { cell, value, salt } => { [&[11u8][..], &words_bytes(&[*cell, *value]), &salt[..]].concat()
            }
            HostOp::Meta(MetaOp::SetTransferHook { hook }) => match hook {
                Some(h) => [&[12u8, 1u8][..], &h[..]].concat(),
                None => vec![12u8, 0u8],
            },
            HostOp::Meta(MetaOp::SetMinConservationGrade { grade }) => [&[13u8][..], &grade.bytes()].concat(),
            HostOp::MigrateCell { to } => [&[14u8][..], &to.bytes()].concat(),
            HostOp::Meta(MetaOp::RatchetOptimize { new_table, new_layout, cert }) => {
                [&[15u8][..], &table_digest(new_table), new_layout, cert].concat()
            }
        }
    }
}

/// How a call shows the authority it acts under.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CallAuthority<P> {
    /// A delegation chain in the clear, each link tagged by the holder of the grant before it.
    /// Empty: the caller acts on its own authority.
    Chain(Vec<DelegationLink>),
    /// A proof, checked by [`CallAuthenticator::verify_folded`], that the root granted the caller
    /// a grant through hops it does not show. It proves over [`SignedCall::message`], which
    /// commits to the mode but not to the proof.
    Folded(P),
    /// The capability in this slot of the caller's node in the host's [`CapTable`]. The host put
    /// it there on a turn it checked, so the call shows no chain.
    Slot(u32),
}

/// A call as it arrives: who, on what, at which sequence number of the target, under what
/// authority, tagged by the caller.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedCall<P = core::convert::Infallible> {
    pub caller: PrincipalId,
    /// The root authority the grant comes from. With an empty chain this is the caller.
    pub root: PrincipalId,
    pub authority: CallAuthority<P>,
    /// A rule with a second grant, and the discharges of the caveats the grants wait on.
    pub evidence: CallEvidence,
    pub bushel_id: BushelId,
    pub instance_id: InstanceId,
    /// The sequence number of the target this call is for. A call is good for one state.
    pub seq: u64,
    pub op: HostOp,
    pub tag: Vec<u8>,
}

impl<P> SignedCall<P> {
    /// Canonical 50-byte digest of the call's action core `(caller, root, target, seq, op)`,
    /// independent of `evidence` and `tag`, so a verifier can bind a [`DischargeToken::call_bind`]
    /// to this exact call without a hash cycle.
    pub fn action_digest(&self) -> Digest50 {
        digest50(
            b"bushel.authmesh.call_action",
            &[&words_bytes(&[self.caller, self.root, self.bushel_id, self.instance_id, self.seq]), &self.op.bytes()],
        )
    }

    /// The message the caller tags.
    pub fn message(&self) -> Digest50 {
        let authority = match &self.authority {
            CallAuthority::Chain(links) => {
                let mut bytes = vec![0u8];
                for l in links {
                    bytes.extend_from_slice(&l.grant.bytes());
                }
                bytes
            }
            CallAuthority::Folded(_) => vec![1u8],
            CallAuthority::Slot(slot) => [&[2u8][..], &slot.to_le_bytes()].concat(),
        };
        digest50(
            b"bushel.authmesh.call",
            &[&words_bytes(&[self.caller, self.root, self.bushel_id, self.instance_id, self.seq]), &authority, &self.evidence.bytes(), &self.op.bytes()],
        )
    }

    /// The same call under another authority of the same mode leaves [`Self::message`] as it
    /// was; a folded proof is made over the message of a draft call and then put in.
    pub fn with_authority<Q>(self, authority: CallAuthority<Q>) -> SignedCall<Q> {
        let Self { caller, root, evidence, bushel_id, instance_id, seq, op, tag, .. } = self;
        SignedCall { caller, root, authority, evidence, bushel_id, instance_id, seq, op, tag }
    }
}

/// A typed reason a call was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    Auth(AuthFailure),
    Tab(TabRefusal),
    Meta(MetaRefusal),
    /// Registration of an id that is taken, or of a genesis whose code does not refine its floor.
    Register(RegisterRefusal),
    OffSpine(OffSpineRefusal),
    Migration(MigrationRefusal),
    Payword(PaywordRefusal),
}

impl Refusal {
    /// The two-byte code of a reason in a journal entry's digest: its kind, then its case.
    pub fn code(&self) -> [u8; 2] {
        match self {
            Refusal::Auth(f) => [0, *f as u8],
            Refusal::Tab(r) => [1, *r as u8],
            Refusal::Meta(r) => [2, *r as u8],
            Refusal::Register(r) => [3, *r as u8],
            Refusal::OffSpine(r) => [4, *r as u8],
            Refusal::Migration(r) => [5, *r as u8],
            Refusal::Payword(r) => [6, *r as u8],
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RegisterRefusal {
    IdTaken,
    FloorRegression,
    VkNotTableDigest,
    NotController,
    /// The genesis `current_measure` is not the floor checker's measure of its code.
    MeasureMismatch,
}

/// What an accepted call publishes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AcceptedReceipt {
    pub bushel_id: BushelId,
    pub instance_id: InstanceId,
    /// The commitment of the state the call consumed.
    pub nullifier: Digest50,
    pub next_commit: Digest50,
    pub deltas: Vec<AssetDelta>,
    pub domain: OrderingDomain,
    /// Set when the call was verified against a stale root: how many eras behind.
    pub stale_lag_eras: Option<u64>,
}

/// What a refused call publishes: the commitment of the unchanged state and the reason.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RefusalReceipt {
    pub bushel_id: BushelId,
    pub instance_id: InstanceId,
    pub commit: Digest50,
    pub caller: PrincipalId,
    pub era: u64,
    pub reason: Refusal,
}

/// What an accepted capability turn publishes in the host's hash-chained audit log
/// (`PanZk.Bushel.CapSys.CapLogEntry`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CapTurnReceipt {
    pub actor: PrincipalId,
    pub seq: u64,
    pub turn: CapTurn,
    /// The node whose slot tree changed (`actor` for `Mint`/`Revoke`/`Drop`; recipient for `Delegate`).
    pub affected_node: PrincipalId,
    /// Commitment before the turn (`node_root(affected_node)`, or `table_root()` for `Revoke`).
    pub pre_root: Digest50,
    /// Commitment after the turn (`node_root(affected_node)`, or `table_root()` for `Revoke`).
    pub post_root: Digest50,
    /// Digest of the placed capability (`Mint`/`Delegate`) or revoked parent capability (`Revoke`).
    pub cap_digest: Option<Digest50>,
    /// Number of descendant slots emptied (non-zero on `Revoke` when derivations existed).
    pub revoked_count: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LogEntry {
    Accepted(AcceptedReceipt),
    Refused(RefusalReceipt),
    CapTurn(CapTurnReceipt),
}

impl LogEntry {
    fn digest(&self) -> Digest50 {
        match self {
            LogEntry::Accepted(r) => {
                let mut deltas = Vec::new();
                for d in &r.deltas {
                    deltas.extend_from_slice(&d.asset.to_le_bytes());
                    deltas.extend_from_slice(&d.delta.to_le_bytes());
                }
                let lag = r.stale_lag_eras.map_or(vec![0u8], |l| [&[1u8][..], &l.to_le_bytes()].concat());
                digest50(
                    b"bushel.log.accepted",
                    &[&words_bytes(&[r.bushel_id, r.instance_id]), &r.nullifier, &r.next_commit, &deltas, &r.domain.bytes(), &lag],
                )
            }
            LogEntry::Refused(r) => digest50(
                b"bushel.log.refused",
                &[&words_bytes(&[r.bushel_id, r.instance_id, r.caller, r.era]), &r.commit, &r.reason.code()],
            ),
            LogEntry::CapTurn(r) => {
                let cap_d = r.cap_digest.map_or(vec![0u8], |d| [&[1u8][..], &d[..]].concat());
                digest50(
                    b"bushel.log.cap_turn",
                    &[
                        &words_bytes(&[r.actor, r.seq, r.affected_node, r.revoked_count as u64]),
                        &cap_turn_body(&r.turn),
                        &r.pre_root,
                        &r.post_root,
                        &cap_d,
                    ],
                )
            }
        }
    }
}

/// The commitment of a state at a sequence number (`H (n, s)` of `BushelSpec.trace`).
fn state_commit(bushel_id: BushelId, instance_id: InstanceId, seq: u64, state: &[u8]) -> Digest50 {
    digest50(b"bushel.state", &[&words_bytes(&[bushel_id, instance_id, seq]), state])
}

/// The commitment of a target that does not exist yet.
fn vacant_commit(bushel_id: BushelId, instance_id: InstanceId) -> Digest50 {
    digest50(b"bushel.vacant", &[&words_bytes(&[bushel_id, instance_id])])
}

// ---------------------------------------------------------------------------------------------
// The compiled circuit of the tab escrow
// ---------------------------------------------------------------------------------------------

/// `tag x caller actor floor ceil era` (`tabSg`).
pub const TAB_NARGS: usize = 7;
const TAB_NCELLS: usize = 10;
pub(crate) const TAB_FUEL: u64 = 4;

/// Exact Lean-emitted `WPRG` v1 bytes for `PanZk.Bushel.Examples.tabProg` (`645,622 B`),
/// emitted by `panzk-zkvm-emit bushel-tab`.
pub const TAB_ESCROW_WPROG_BYTES: &[u8] = include_bytes!("../artifacts/tab_escrow.wprog");

/// Pinned SHA-256 hex digest of [`TAB_ESCROW_WPROG_BYTES`].
pub const TAB_ESCROW_WPROG_SHA256: &str =
    "f462638668cfd194fec939b386f4d3ea22e88144414ddc59c4b1e12cd5f07262";

static DEFAULT_TAB_CIRCUIT: OnceLock<Result<TabCircuit, HostError>> = OnceLock::new();

/// The cells of the total tab step (`tabStepSg`): the escrow, the delta port, `why` and
/// `nDeltas`.
pub const TAB_STEP_NCELLS: usize = 12;

/// The variable slots of the total tab step (`tabStepSrc.L.nvars`): the seven argument words of
/// `tabArgs` and the fifteen temporaries of its `.small` bucket. The cells start at this port, so
/// a loader pins it rather than inferring it from the port count.
pub const TAB_STEP_NVARS: usize = 22;

/// Exact Lean-emitted `WPRG` v1 bytes for `PanZk.Bushel.Examples.tabStepProg`, the whole tab
/// escrow step with its refusal reason (`1,031,380 B`), emitted by
/// `panzk-zkvm-emit bushel-tab-step`.
pub const TAB_STEP_WPROG_BYTES: &[u8] = include_bytes!("../artifacts/tab_step.wprog");

/// Pinned SHA-256 hex digest of [`TAB_STEP_WPROG_BYTES`].
pub const TAB_STEP_WPROG_SHA256: &str =
    "36edd308bf5525979638f3591c3d7fa15fecb33377df2d81d88018494921ce8e";

static TAB_STEP_CIRCUIT: OnceLock<TabStepCircuit> = OnceLock::new();

/// The `WPRG` circuit Lean emits for the total tab step (`tabStepSrc`), with the port layout of
/// `PanZk.Compile.encodeP`: variable slots, the twelve cells, clock, ok, ret, rv, brk, cnt.
/// This is the step semantics of the tab escrow on this host ([`tab_step`]).
#[derive(Clone, Debug)]
pub struct TabStepCircuit {
    bundle: WordBundle,
    nvars: usize,
}

impl TabStepCircuit {
    /// The SHA-256-pinned Lean-emitted `tab_step.wprog`, loaded once.
    ///
    /// # Panics
    /// If the bytes compiled into this crate are not the pinned ones or do not load, which no
    /// input can cause; `pinned_tab_step_circuit_loads` checks it.
    pub fn pinned() -> &'static Self {
        TAB_STEP_CIRCUIT.get_or_init(|| {
            let got_sha = hex_lower(&sha256(TAB_STEP_WPROG_BYTES));
            assert_eq!(got_sha, TAB_STEP_WPROG_SHA256, "tab_step.wprog SHA-256");
            Self::from_wprg_bytes(TAB_STEP_WPROG_BYTES).expect("the pinned Lean tab_step.wprog loads")
        })
    }

    /// Load Lean-emitted `WPRG` v1 bytes of a total tab step (36-byte header).
    pub fn from_wprg_bytes(bytes: &[u8]) -> Result<Self, HostError> {
        if bytes.len() < 36 || &bytes[0..4] != b"WPRG" {
            return Err(HostError::Circuit("not a Lean WPRG v1 program".into()));
        }
        let u32_at = |off: usize| u32::from_le_bytes([bytes[off], bytes[off + 1], bytes[off + 2], bytes[off + 3]]) as usize;
        let (inputs, out_off, outputs) = (u32_at(12), u32_at(16), u32_at(20));
        if inputs != outputs || inputs != TAB_STEP_NVARS + TAB_STEP_NCELLS + 6 {
            return Err(HostError::Circuit(format!(
                "not the total tab step layout ({TAB_STEP_NVARS} slots, {TAB_STEP_NCELLS} cells): {inputs} inputs, {outputs} outputs"
            )));
        }
        let spec = WordBundleSpec {
            name: "tab_step".into(),
            pub_input_words: (0..inputs).collect(),
            sec_input_words: Vec::new(),
            pub_output_words: (out_off..out_off + outputs).collect(),
            muls: Vec::new(),
        };
        let bundle = WordBundle::from_wprg_bytes(spec, bytes).map_err(|e| HostError::Circuit(format!("{e:?}")))?;
        Ok(Self { bundle, nvars: TAB_STEP_NVARS })
    }

    /// Number of variable slots (`nargs + ntmp`) in the compiled circuit layout.
    pub fn nvars(&self) -> usize {
        self.nvars
    }

    /// Run the circuit on a call at `clock = TAB_FUEL` and return its twelve output cells. The
    /// total step accepts every call, so a returned word other than `1`, or a clock or ok flag
    /// other than the bucket's, is an error.
    pub fn run(&self, args: &[u64; TAB_NARGS], cells: &[u64; TAB_STEP_NCELLS]) -> Result<[u64; TAB_STEP_NCELLS], HostError> {
        let nports = self.nvars + TAB_STEP_NCELLS + 2;
        let mut input = vec![0u64; nports + 4];
        input[..TAB_NARGS].copy_from_slice(args);
        input[self.nvars..self.nvars + TAB_STEP_NCELLS].copy_from_slice(cells);
        input[self.nvars + TAB_STEP_NCELLS] = TAB_FUEL;
        input[self.nvars + TAB_STEP_NCELLS + 1] = 1;
        let (_, out) = self.bundle.evaluate(&input, &[]).map_err(|e| HostError::Circuit(format!("{e:?}")))?;
        if out[self.nvars + TAB_STEP_NCELLS] != 0 || out[self.nvars + TAB_STEP_NCELLS + 1] != 1 {
            return Err(HostError::CircuitDisagrees { what: "clock or ok flag" });
        }
        if out[nports + 1] != 1 {
            return Err(HostError::CircuitDisagrees { what: "the total tab step refused a call" });
        }
        let mut cells_out = [0u64; TAB_STEP_NCELLS];
        cells_out.copy_from_slice(&out[self.nvars..self.nvars + TAB_STEP_NCELLS]);
        Ok(cells_out)
    }
}

fn hex_lower(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

/// The `WPRG` circuit Lean emits for `tabProg`, with the port layout of
/// `PanZk.Compile.encodeP`: variable slots, memory cells, clock, ok, ret, rv, brk, cnt.
#[derive(Clone, Debug)]
pub struct TabCircuit {
    // Host snapshots share the immutable circuit, never the mutable escrow state.
    bundle: Arc<WordBundle>,
    nvars: usize,
    out_off: usize,
}

/// Why a host operation could not be carried out. None of these is a refusal: nothing is
/// logged and nothing changes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HostError {
    Circuit(String),
    /// The compiled circuit and `tab_step` disagree on a call.
    CircuitDisagrees { what: &'static str },
    /// The call is not of the kind the method takes.
    WrongOp,
    /// A turn a peer handed over is not what this host computes or cannot be checked here.
    PeerDisagrees { what: &'static str },
}

impl TabCircuit {
    /// Load and SHA-256-verify the canonical Lean-emitted `tab_escrow.wprog` circuit.
    pub fn default_pinned() -> Result<Self, HostError> {
        // Both the bytes and the expected hash are compiled in. Verify and
        // decode once, including when several validators initialize at once.
        DEFAULT_TAB_CIRCUIT.get_or_init(|| {
            let got_sha = hex_lower(&sha256(TAB_ESCROW_WPROG_BYTES));
            if got_sha != TAB_ESCROW_WPROG_SHA256 {
                return Err(HostError::Circuit(format!(
                    "tab_escrow.wprog SHA-256 mismatch: expected {TAB_ESCROW_WPROG_SHA256}, got {got_sha}"
                )));
            }
            Self::from_wprg_bytes(TAB_ESCROW_WPROG_BYTES)
        }).clone()
    }

    /// Load the Lean-emitted `WPRG` v1 bytes (36-byte header).
    pub fn from_wprg_bytes(bytes: &[u8]) -> Result<Self, HostError> {
        if bytes.len() < 36 || &bytes[0..4] != b"WPRG" {
            return Err(HostError::Circuit("not a Lean WPRG v1 program".into()));
        }
        let u32_at = |off: usize| { u32::from_le_bytes([bytes[off], bytes[off + 1], bytes[off + 2], bytes[off + 3]]) as usize
        };
        let (inputs, out_off, outputs) = (u32_at(12), u32_at(16), u32_at(20));
        if inputs != outputs || inputs < TAB_NARGS + TAB_NCELLS + 6 {
            return Err(HostError::Circuit(format!("unexpected port counts: {inputs} inputs, {outputs} outputs")));
        }
        let spec = WordBundleSpec {
            name: "tab_escrow".into(),
            pub_input_words: (0..inputs).collect(),
            sec_input_words: Vec::new(),
            pub_output_words: (out_off..out_off + outputs).collect(),
            muls: Vec::new(),
        };
        let bundle = WordBundle::from_wprg_bytes(spec, bytes).map_err(|e| HostError::Circuit(format!("{e:?}")))?;
        Ok(Self { bundle: Arc::new(bundle), nvars: inputs - TAB_NCELLS - 6, out_off })
    }

    /// Number of variable slots (`nargs + ntmp`) in the compiled circuit layout.
    pub fn nvars(&self) -> usize {
        self.nvars
    }

    /// Underlying [`WordBundle`] decoded from `tab_escrow.wprog`.
    pub fn bundle(&self) -> &WordBundle {
        &self.bundle
    }

    /// Assemble the canonical `encodeP` input port vector for `(args, cells)` at `clock = TAB_FUEL`.
    pub fn input_vector(&self, args: &[u64; TAB_NARGS], cells: &[u64; TAB_NCELLS]) -> Vec<u64> {
        let nports = self.nvars + TAB_NCELLS + 2;
        let mut input = vec![0u64; nports + 4];
        input[..TAB_NARGS].copy_from_slice(args);
        input[self.nvars..self.nvars + TAB_NCELLS].copy_from_slice(cells);
        input[self.nvars + TAB_NCELLS] = TAB_FUEL;
        input[self.nvars + TAB_NCELLS + 1] = 1;
        input
    }

    /// Run the circuit on a call and return its accept word and its ten output cells.
    pub fn run(&self, args: &[u64; TAB_NARGS], cells: &[u64; TAB_NCELLS]) -> Result<(u64, [u64; TAB_NCELLS]), HostError> {
        let nports = self.nvars + TAB_NCELLS + 2;
        let input = self.input_vector(args, cells);
        let (_, out) = self.bundle.evaluate(&input, &[]).map_err(|e| HostError::Circuit(format!("{e:?}")))?;
        if out[self.nvars + TAB_NCELLS] != 0 || out[self.nvars + TAB_NCELLS + 1] != 1 {
            return Err(HostError::CircuitDisagrees { what: "clock or ok flag" });
        }
        let mut cells_out = [0u64; TAB_NCELLS];
        cells_out.copy_from_slice(&out[self.nvars..self.nvars + TAB_NCELLS]);
        Ok((out[nports + 1], cells_out))
    }

    /// Evaluate and generate a hiding `ZkSlab` [`WordBundleZkProof`] for one `TabEscrowBushel` step.
    pub fn prove_step_zk(
        &self,
        args: &[u64; TAB_NARGS],
        cells: &[u64; TAB_NCELLS],
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<(u64, [u64; TAB_NCELLS], WordBundleStatement, WordBundleZkProof), HostError> {
        let nports = self.nvars + TAB_NCELLS + 2;
        let input = self.input_vector(args, cells);
        let (wit, out) = self.bundle.evaluate(&input, &[]).map_err(|e| HostError::Circuit(format!("{e:?}")))?;
        if out[self.nvars + TAB_NCELLS] != 0 || out[self.nvars + TAB_NCELLS + 1] != 1 {
            return Err(HostError::CircuitDisagrees { what: "clock or ok flag" });
        }
        let mut cells_out = [0u64; TAB_NCELLS];
        cells_out.copy_from_slice(&out[self.nvars..self.nvars + TAB_NCELLS]);
        let rv = out[nports + 1];
        let stmt = WordBundleStatement { pub_inputs: input, pub_outputs: out };
        let proof = prove_word_bundle_zk(&self.bundle, &stmt, &wit, profile, seed)
            .map_err(|e| HostError::Circuit(format!("zk prove: {e:?}")))?;
        Ok((rv, cells_out, stmt, proof))
    }

    /// Verify a hiding `ZkSlab` [`WordBundleZkProof`] asserting that `(args, cells_in)` steps
    /// through the pinned `tab_escrow.wprog` circuit to `(expected_rv, expected_cells_out)` with
    /// exact public fuel consumption (`clock: TAB_FUEL -> 0, ok: 1 -> 1`).
    pub fn verify_step_zk(
        &self,
        args: &[u64; TAB_NARGS],
        cells_in: &[u64; TAB_NCELLS],
        expected_rv: u64,
        expected_cells_out: &[u64; TAB_NCELLS],
        stmt: &WordBundleStatement,
        profile: BinZkProfile,
        proof: &WordBundleZkProof,
    ) -> Result<(), HostError> {
        let nports = self.nvars + TAB_NCELLS + 2;
        let expected_in = self.input_vector(args, cells_in);
        if stmt.pub_inputs != expected_in || stmt.pub_outputs.len() != nports + 4 {
            return Err(HostError::Circuit("statement port vector mismatch".into()));
        }
        if stmt.pub_outputs[self.nvars + TAB_NCELLS] != 0 || stmt.pub_outputs[self.nvars + TAB_NCELLS + 1] != 1 {
            return Err(HostError::CircuitDisagrees { what: "clock or ok flag" });
        }
        if stmt.pub_outputs[nports + 1] != expected_rv {
            return Err(HostError::CircuitDisagrees { what: "accept word" });
        }
        if &stmt.pub_outputs[self.nvars..self.nvars + TAB_NCELLS] != expected_cells_out {
            return Err(HostError::CircuitDisagrees { what: "cells" });
        }
        verify_word_bundle_zk(&self.bundle, stmt, profile, proof)
            .map_err(|e| HostError::Circuit(format!("zk verify: {e:?}")))
    }

    /// Build a hiding sparse [`WordBundle`] over the pinned `tab_escrow.wprog` [`WordSystem`]
    /// whose public I/O exposes ONLY:
    /// - input args selected by `revealed_arg_mask` (all other args + `tmp` slots live in
    ///   `sec_input_words` and remain hidden inside the ZK proof!),
    /// - the `TAB_NCELLS` opened input cells and canonical control inputs `(clock, ok, ret, rv, brk, cnt)`,
    /// - the `TAB_WRITTEN_CELLS` output cells plus `(clock_out, ok_out, rv_out)`.
    fn sparse_word_bundle(&self, revealed_arg_mask: u64) -> Result<WordBundle, HostError> {
        if (revealed_arg_mask >> TAB_NARGS) != 0 {
            return Err(HostError::Circuit("revealed_arg_mask exceeds TAB_NARGS".into()));
        }
        let nports = self.nvars + TAB_NCELLS + 2;
        let mut pub_input_words = Vec::with_capacity(TAB_NARGS + TAB_NCELLS + 6);
        let mut sec_input_words = Vec::with_capacity(self.nvars);
        for i in 0..TAB_NARGS {
            if (revealed_arg_mask >> i) & 1 == 1 {
                pub_input_words.push(i);
            } else {
                sec_input_words.push(i);
            }
        }
        // Temporary scratch variables remain private inputs (never leaked in Wiring).
        for i in TAB_NARGS..self.nvars {
            sec_input_words.push(i);
        }
        // Opened input cells and canonical machine control ports are public inputs.
        for k in 0..TAB_NCELLS {
            pub_input_words.push(self.nvars + k);
        }
        for c in 0..6 {
            pub_input_words.push(self.nvars + TAB_NCELLS + c);
        }
        // Only the written output cells + (clock_out, ok_out, rv_out) are public outputs;
        // output copies of hidden args and intermediate `tmp` registers stay completely hidden!
        let mut pub_output_words = Vec::with_capacity(TAB_WRITTEN_CELLS.len() + 3);
        for &j in &TAB_WRITTEN_CELLS {
            pub_output_words.push(self.out_off + self.nvars + j);
        }
        pub_output_words.push(self.out_off + self.nvars + TAB_NCELLS);
        pub_output_words.push(self.out_off + self.nvars + TAB_NCELLS + 1);
        pub_output_words.push(self.out_off + nports + 1);

        let spec = WordBundleSpec {
            name: format!("tab_escrow_sparse_m{revealed_arg_mask:02x}"),
            pub_input_words,
            sec_input_words,
            pub_output_words,
            muls: Vec::new(),
        };
        WordBundle::from_system(spec, self.bundle.system.clone())
            .map_err(|e| HostError::Circuit(format!("sparse bundle: {e:?}")))
    }
}

/// The ten cells of a step's image: the state, then the delta port (`deltaPort`).
pub fn tab_image_cells(state: &TabState, deltas: &[AssetDelta]) -> [u64; TAB_NCELLS] {
    let mut cells = [0u64; TAB_NCELLS];
    cells[..8].copy_from_slice(&state.cells());
    if let [d] = deltas {
        cells[8] = d.asset;
        cells[9] = d.delta;
    }
    cells
}

// ---------------------------------------------------------------------------------------------
// The host
// ---------------------------------------------------------------------------------------------

/// The result of a submitted call: the index of its journal entry and the entry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Submitted {
    pub index: usize,
    pub entry: LogEntry,
}

impl Submitted {
    pub fn accepted(&self) -> Option<&AcceptedReceipt> {
        match &self.entry {
            LogEntry::Accepted(r) => Some(r),
            LogEntry::Refused(_) | LogEntry::CapTurn(_) => None,
        }
    }

    pub fn refusal(&self) -> Option<Refusal> {
        match &self.entry {
            LogEntry::Refused(r) => Some(r.reason),
            LogEntry::Accepted(_) | LogEntry::CapTurn(_) => None,
        }
    }

    pub fn cap_turn(&self) -> Option<&CapTurnReceipt> {
        match &self.entry {
            LogEntry::CapTurn(r) => Some(r),
            LogEntry::Accepted(_) | LogEntry::Refused(_) => None,
        }
    }
}

/// Optional spine-anchor pin enforced on every direct [`BushelHost::accept_co_receipt`] /
/// [`BushelHost::accept_batch_co_receipt`] call (`H-1` / `F-2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoReceiptAnchorPin {
    pub tct_root: Digest50,
    pub era_idx: u8,
    pub native_asset: u64,
    pub expected_fee: u64,
}

/// Class objects, escrow instances and their journal.
#[derive(Clone)]
pub struct BushelHost<A: CallAuthenticator, F: FloorChecker> {
    auth: A,
    floor: F,
    classes: BTreeMap<BushelId, (MetaState, u64)>,
    tabs: BTreeMap<(BushelId, InstanceId), (TabState, u64)>,
    anchor: AnchorView,
    tab_circuit: Option<TabCircuit>,
    log: Vec<LogEntry>,
    heads: Vec<Digest50>,
    /// The escrows held off-spine, with what this host has seen of each session.
    holds: BTreeMap<(BushelId, InstanceId), OffSpineSession>,
    /// Per-cell ordering domain, migration epoch, and freeze phase (`PanZk.Bushel.CellAnchorRecord`),
    /// strictly keyed by `CellId = (BushelId, InstanceId)` so freezing/migrating one cell NEVER
    /// freezes sibling cells or the class.
    anchors: BTreeMap<CellId, AnchorSlot>,
    /// Verified `SVB6` `SemDsl` issuer transfer-hook books indexed by `vk_digest` (`MetaState.transfer_hook`).
    issuer_hooks: BTreeMap<Digest50, SemDslMembraneVk>,
    /// The ordering domain this host is the anchor of.
    home: OrderingDomain,
    /// The capabilities each object holds in its slots.
    caps: CapTable,
    /// One-shot caveat discharge keys `(verifier, discharge_nonce)` already consumed by accepted calls.
    consumed_discharges: BTreeSet<(PrincipalId, u64)>,
    /// Real input commitments (`pre_commit_a`, `pre_commit_b`) consumed by accepted co-receipts and
    /// batch co-receipts (`H-2`: prevents replay even without `cap_handoff` or `dark_fba`!).
    consumed_co_receipt_nullifiers: BTreeSet<Digest50>,
    /// Consumed one-shot dedicated `IssuerHookDischarge` keys `(asset, commit48)` (`H-8`).
    consumed_issuer_hooks: BTreeSet<(BushelId, dsig_binfield::BinDigest)>,
    /// Optional explicit anchor pin enforced by `accept_co_receipt` / `accept_batch_co_receipt` (`H-1`).
    co_receipt_anchor: Option<CoReceiptAnchorPin>,
    /// Default conservation-proof `era_idx` used when standalone callers invoke `accept_co_receipt`
    /// without an explicit spine pin (defaults to `1`, matching canonical standalone fixtures).
    co_receipt_era_idx: u8,
    /// `(auction id, slot)` of every dark auction fill an accepted batch settled.
    dark_settled_slots: BTreeSet<(Digest50, u32)>,
    /// Key-committed `(t, n)` session zkTLS caveat terms `(notary, caveat_id)` its notary registered.
    zktls_caveats: BTreeMap<(PrincipalId, u64), crate::zktls_oracle::ZkTlsSessionOracleCaveat>,
    /// Post-quantum `pqtlsn` `(t, N)` deferred-release zkTLS caveat terms `(notary, caveat_id)`.
    pqtlsn_caveats: BTreeMap<(PrincipalId, u64), crate::zktls_oracle::PqTlsnOracleCaveat>,
    /// The terms and public layer specs of each `zkML` Bonsai caveat `(verifier, caveat_id)`.
    zkml_caveats: BTreeMap<(PrincipalId, u64), crate::zkml_oracle::RegisteredZkMlBonsaiCaveat>,
    /// Deployment requirements on delegated signed calls, independent of how the grant was proved.
    delegated_oracles: BTreeMap<(PrincipalId, Target), Vec<ThirdPartyCaveat>>,
    /// Optional `dregg-tab` `DVCH0001` PayWord anchors pinned to open tab escrows.
    paywords: BTreeMap<(BushelId, InstanceId), TabPaywordAnchor>,
    /// Lean-emitted `LoadedSlabCircuit` bytecodes indexed by canonical 50-byte `digest50()`,
    /// serving parametric `MetaBushel`-registered `CoReceipt` legs.
    method_circuits: BTreeMap<Digest50, LoadedSlabCircuit>,
    /// Method tables of floors by digest ([`Self::register_floor_table`]): the exits every class
    /// with that `floor_spec` keeps through every upgrade.
    floor_tables: BTreeMap<Digest50, Vec<MethodEntry>>,
    /// Nullifiers consumed by accepted [`ClassTurn`]s.
    class_turn_nullifiers: BTreeSet<Digest50>,
    /// The state commitment of every opened class instance: the post-state of its last accepted
    /// [`ClassTurn`], or the commitment it was opened at.
    class_instances: BTreeMap<(BushelId, InstanceId), Digest50>,
    /// The shared objects of bonded cohorts under this anchor.
    peer_cohorts: BTreeMap<(BushelId, InstanceId), PeerCohortHold>,
    /// `UserVault` deposits and their `PayChannel`s, settled on this host's own ledger.
    pay_vaults: VaultLedger,
    /// Operator bonds, slashed by column-scan fraud proofs against the receipts they back.
    op_bonds: BondLedger,
    /// Agents with a umem boundary on this host, their pending tool calls and the kernels a
    /// tool call may name ([`crate::agent_continuation`]).
    agents: agent::AgentTable,
    /// The deployment every tag this host accepts is made for ([`host_bound_message`]).
    host_id: HostId,
    /// The one profile this host verifies co-receipt, batch, class-turn and off-spine step
    /// proofs at. A proof that names another is refused before it is verified.
    zk_profile: BinZkProfile,
    /// The one commitment backend this host verifies class-turn proofs under.
    zk_pcs_mode: ZkPcsMode,
    /// The genesis bound to each principal, bushel and instance index ([`identity`]).
    identities: identity::IdentityRegistry,
    /// Whether indices must be those of bound genesis commitments
    /// ([`Self::with_content_addressed_ids`]).
    content_addressed: bool,
}

impl<A: CallAuthenticator, F: FloorChecker> BushelHost<A, F> {
    /// A host in the deterministic [`DEFAULT_LOCAL_HOST_ID`] domain whose only class object is
    /// `MetaBushel`'s own: instance `0` of bushel `0`. Use [`Self::with_host_id`] for a deployment.
    /// Loads [`TabCircuit::default_pinned`] automatically so every `TabEscrowBushel` step is
    /// cross-checked against the real Lean-emitted `tab_escrow.wprog` bytes.
    pub fn new(auth: A, floor: F, meta_genesis: MetaState, anchor: AnchorView) -> Self {
        let mut classes = BTreeMap::new();
        classes.insert(META_BUSHEL_ID, (meta_genesis, 0));
        let tab_circuit = Some(
            TabCircuit::default_pinned()
                .expect("pinned Lean-emitted tab_escrow.wprog artifact must decode and match SHA-256"),
        );
        Self {
            auth,
            floor,
            classes,
            tabs: BTreeMap::new(),
            anchor,
            tab_circuit,
            log: Vec::new(),
            heads: Vec::new(),
            holds: BTreeMap::new(),
            anchors: BTreeMap::new(),
            issuer_hooks: BTreeMap::new(),
            home: OrderingDomain::LocalPeer,
            caps: CapTable::new(),
            consumed_discharges: BTreeSet::new(),
            consumed_co_receipt_nullifiers: BTreeSet::new(),
            consumed_issuer_hooks: BTreeSet::new(),
            co_receipt_anchor: None,
            co_receipt_era_idx: 1,
            dark_settled_slots: BTreeSet::new(),
            zktls_caveats: BTreeMap::new(),
            pqtlsn_caveats: BTreeMap::new(),
            zkml_caveats: BTreeMap::new(),
            delegated_oracles: BTreeMap::new(),
            paywords: BTreeMap::new(),
            method_circuits: BTreeMap::new(),
            floor_tables: BTreeMap::new(),
            class_turn_nullifiers: BTreeSet::new(),
            class_instances: BTreeMap::new(),
            peer_cohorts: BTreeMap::new(),
            pay_vaults: VaultLedger::new([0u8; 32]),
            op_bonds: BondLedger::default(),
            agents: agent::AgentTable::default(),
            host_id: DEFAULT_LOCAL_HOST_ID,
            zk_profile: BinZkProfile::Standard128,
            zk_pcs_mode: ZkPcsMode::Uniform,
            identities: identity::IdentityRegistry::default(),
            content_addressed: false,
        }
    }

    /// This host with content-addressed identities ([`identity`]): a call is taken only from a
    /// caller, for a root and on a target whose genesis is bound, its tag covers their `50 B`
    /// commitments ([`Self::call_signing_message`]), and a bushel or an instance is created only
    /// as its genesis commits. Set it before the first call.
    pub fn with_content_addressed_ids(mut self) -> Self {
        self.content_addressed = true;
        self
    }

    pub fn identities(&self) -> &identity::IdentityRegistry {
        &self.identities
    }

    /// Bind a principal at the index of its commitment. Anyone may: the index is the
    /// commitment's, and the key that tags for it is the authenticator's business.
    pub fn bind_principal_identity(&mut self, genesis: identity::PrincipalGenesis) -> Result<PrincipalId, identity::IdRefusal> {
        self.identities.bind_principal(genesis)
    }

    pub fn bind_bushel_identity(&mut self, genesis: identity::BushelGenesis) -> Result<BushelId, identity::IdRefusal> {
        self.identities.bind_bushel(genesis)
    }

    pub fn bind_instance_identity(&mut self, bushel_id: BushelId, genesis: identity::InstanceGenesis) -> Result<InstanceId, identity::IdRefusal> {
        self.identities.bind_instance(bushel_id, genesis)
    }

    /// The message of `call` this host authenticates: [`SignedCall::message`], and on a
    /// content-addressed host that message bound to the commitments of the call's caller, root,
    /// bushel and target.
    fn call_message(&self, call: &SignedCall<A::Folded>) -> Result<Digest50, AuthFailure> {
        let message = call.message();
        if !self.content_addressed {
            return Ok(message);
        }
        let ids = self
            .identities
            .call_binding(call.caller, call.root, call.bushel_id, call.instance_id)
            .ok_or(AuthFailure::UnboundIdentity)?;
        Ok(identity::call_binding(&message, &ids))
    }

    /// The bytes `call`'s caller tags so that this host takes the call: `None` on a
    /// content-addressed host when the caller, the root or the target is not bound.
    pub fn call_signing_message(&self, call: &SignedCall<A::Folded>) -> Option<Digest50> {
        self.call_message(call).ok().map(|m| self.signing_message(&m))
    }

    /// On a content-addressed host, whether the object `(bushel_id, instance_id)` being created
    /// with initial state commitment `init` is the one its bound genesis commits to.
    fn genesis_admits(&self, bushel_id: BushelId, instance_id: InstanceId, spec_vk: Option<&Digest50>, init: &Digest50) -> bool {
        if !self.content_addressed {
            return true;
        }
        if bushel_id == META_BUSHEL_ID {
            self.identities.bushel(instance_id).is_some_and(|g| Some(&g.spec_vk_digest) == spec_vk && g.init_state_commit == *init)
        } else {
            self.identities.instance(bushel_id, instance_id).is_some_and(|g| g.init_state_commit == *init)
        }
    }

    /// Pin the exact spine anchor `(tct_root, era_idx, native_asset, expected_fee)` enforced by
    /// direct [`Self::accept_co_receipt`] / [`Self::accept_batch_co_receipt`] calls (`H-1` / `F-2`).
    pub fn with_co_receipt_anchor(mut self, pin: CoReceiptAnchorPin) -> Self {
        self.co_receipt_anchor = Some(pin);
        self
    }

    pub fn set_co_receipt_anchor(&mut self, pin: Option<CoReceiptAnchorPin>) {
        self.co_receipt_anchor = pin;
    }

    pub fn set_co_receipt_era_idx(&mut self, era_idx: u8) {
        self.co_receipt_era_idx = era_idx;
    }

    /// The spine supplies the complete anchor to the same verifier used by direct calls.
    /// Preserve the host's own pin too. Without an explicit pin only its era is local.
    pub(crate) fn permits_co_receipt_anchor(&self, pin: CoReceiptAnchorPin) -> bool {
        match self.co_receipt_anchor {
            Some(required) => required == pin,
            None => self.co_receipt_era_idx == pin.era_idx,
        }
    }

    /// Whether a real co-receipt input commitment (`pre_commit_a` / `pre_commit_b`) has been consumed.
    pub fn co_receipt_nullifier_consumed(&self, nf: &Digest50) -> bool {
        self.consumed_co_receipt_nullifiers.contains(nf)
    }

    /// Enforce single typed cell namespace per `(BushelId, InstanceId)` (`H-11`).
    fn cell_occupied(&self, bushel_id: BushelId, instance_id: InstanceId) -> bool {
        let key = (bushel_id, instance_id);
        self.tabs.contains_key(&key)
            || self.class_instances.contains_key(&key)
            || self.peer_cohorts.contains_key(&key)
            || self.agents.contains(key)
    }

    /// This host as the host of deployment `host_id`. Tags it took before were made for the id
    /// it had then, so set it before the first call.
    pub fn with_host_id(mut self, host_id: HostId) -> Self {
        self.host_id = host_id;
        self
    }

    /// This host verifying at `profile` instead of `Standard128`. `Everyday80` is for tests that
    /// need small, fast proofs.
    pub fn with_zk_profile(mut self, profile: BinZkProfile) -> Self {
        self.zk_profile = profile;
        self
    }

    /// This host verifying class-turn proofs under `mode` instead of `Ligero`.
    pub fn with_zk_pcs_mode(mut self, mode: ZkPcsMode) -> Self {
        self.zk_pcs_mode = mode;
        self
    }

    /// Put this host under the spine of `chain_id` that verifies at `profile` under `mode`.
    pub(crate) fn adopt_spine_domain(&mut self, chain_id: HostId, profile: BinZkProfile, mode: ZkPcsMode) {
        self.host_id = chain_id;
        self.zk_profile = profile;
        self.zk_pcs_mode = mode;
    }

    pub fn host_id(&self) -> &HostId {
        &self.host_id
    }

    pub fn zk_profile(&self) -> BinZkProfile {
        self.zk_profile
    }

    pub fn zk_pcs_mode(&self) -> ZkPcsMode {
        self.zk_pcs_mode
    }

    /// The bytes a principal tags so that this host takes `message` from it.
    pub fn signing_message(&self, message: &Digest50) -> Digest50 {
        host_bound_message(&self.host_id, message)
    }

    /// `principal`'s tag on `message`, made for this host.
    pub(crate) fn verify_tag(&self, principal: PrincipalId, message: &Digest50, tag: &[u8]) -> bool {
        self.auth.verify(principal, &self.signing_message(message), tag)
    }

    /// Register a Lean-emitted `SLBC` circuit bytecode by its canonical 50-byte `digest50()` so
    /// any bushel whose `MetaState.method_table` authorizes that `vk` can use it as a parametric
    /// [`crate::co_receipt::CoReceipt`] / [`crate::co_receipt::CounterpartyFill`] leg.
    pub fn register_method_circuit(&mut self, circuit: LoadedSlabCircuit) -> Digest50 {
        let vk = *circuit.digest50();
        self.method_circuits.insert(vk, circuit);
        vk
    }

    /// Look up a registered `SLBC` circuit by its canonical 50-byte `vk` digest.
    pub fn method_circuit(&self, vk: &Digest50) -> Option<&LoadedSlabCircuit> {
        self.method_circuits.get(vk)
    }

    /// Resolve a `CoReceipt` leg circuit `vk` for `bushel_id`:
    /// * When `bushel_id` has a registered `MetaState` with a non-empty `method_table`, `vk` MUST
    ///   appear in `MetaState.method_table` (`MethodEntry.circuit == *vk`), and its bytecode is
    ///   resolved from `self.method_circuits` (or the canonical pinned buyer/seller defaults if
    ///   their exact `digest50()` matches `vk`).
    /// * Otherwise (legacy/test bushels with empty `method_table`), only the canonical pinned
    ///   default `BUYER_LEG_SLBC` / `SELLER_LEG_SLBC` circuits matching their exact `digest50()`
    ///   are permitted.
    pub fn resolve_bushel_leg_circuit(
        &self,
        bushel_id: BushelId,
        vk: &Digest50,
    ) -> Result<&LoadedSlabCircuit, HostError> {
        let has_method_table = self
            .classes
            .get(&bushel_id)
            .is_some_and(|(ms, _)| !ms.method_table.is_empty());
        if has_method_table {
            let ms = &self.classes.get(&bushel_id).unwrap().0;
            if !ms.method_table.iter().any(|m| &m.circuit == vk) {
                return Err(HostError::PeerDisagrees {
                    what: "co-receipt leg vk not registered in bushel MetaState",
                });
            }
            if let Some(c) = self.method_circuits.get(vk) {
                return Ok(c);
            }
            if let Ok(buyer) = crate::co_receipt::pinned_buyer_leg_circuit() {
                if buyer.digest50() == vk {
                    return Ok(buyer);
                }
            }
            if let Ok(seller) = crate::co_receipt::pinned_seller_leg_circuit() {
                if seller.digest50() == vk {
                    return Ok(seller);
                }
            }
            return Err(HostError::PeerDisagrees {
                what: "co-receipt leg circuit bytecode not loaded on host",
            });
        }
        // Empty method table: accept only canonical pinned buyer/seller defaults.
        if let Ok(buyer) = crate::co_receipt::pinned_buyer_leg_circuit() {
            if buyer.digest50() == vk {
                return Ok(buyer);
            }
        }
        if let Ok(seller) = crate::co_receipt::pinned_seller_leg_circuit() {
            if seller.digest50() == vk {
                return Ok(seller);
            }
        }
        Err(HostError::PeerDisagrees {
            what: "unregistered custom co-receipt leg vk requires MetaState method_table entry",
        })
    }

    /// Inspect the pinned `dregg-tab` PayWord anchor on an open tab escrow, if any.
    pub fn tab_payword(&self, bushel_id: BushelId, instance_id: InstanceId) -> Option<&TabPaywordAnchor> {
        self.paywords.get(&(bushel_id, instance_id))
    }

    fn tab_commit_bytes(&self, bushel_id: BushelId, instance_id: InstanceId, ts: &TabState) -> Vec<u8> {
        let mut bytes = words_bytes(&ts.cells());
        if let Some(pw) = self.paywords.get(&(bushel_id, instance_id)) {
            bytes.extend_from_slice(&pw.bytes());
        }
        bytes
    }

    /// Register a key-committed `(t, n)` session zkTLS caveat, tagged by its notary over
    /// [`crate::zktls_oracle::ZkTlsSessionOracleCaveat::digest`]. From then on a discharge of
    /// `(notary, caveat_id)` counts only with a [`crate::zktls_oracle::ZkTlsSessionTranscript`]
    /// whose threshold quorum and TLS 1.3 key-committed proofs verify for these terms
    /// ([`crate::zktls_oracle::verify_zktls_session_discharge`]). The terms never change:
    /// registering the same terms again is accepted, other terms are refused.
    pub fn register_zktls_session_oracle_caveat(
        &mut self,
        caveat: crate::zktls_oracle::ZkTlsSessionOracleCaveat,
        tag: &[u8],
    ) -> Result<(), AuthFailure> {
        if !self.verify_tag(caveat.notary, &caveat.digest(), tag) {
            return Err(AuthFailure::BadOracleCaveat);
        }
        let key = (caveat.notary, caveat.caveat_id);
        if self.zkml_caveats.contains_key(&key) || self.pqtlsn_caveats.contains_key(&key) {
            return Err(AuthFailure::BadOracleCaveat);
        }
        match self.zktls_caveats.get(&key) {
            Some(registered) if *registered != caveat => Err(AuthFailure::BadOracleCaveat),
            Some(_) => Ok(()),
            None => {
                self.zktls_caveats.insert(key, caveat);
                Ok(())
            }
        }
    }

    /// The registered key-committed session caveat `(notary, caveat_id)`, if any.
    pub fn zktls_session_oracle_caveat(&self, notary: PrincipalId, caveat_id: u64) -> Option<&crate::zktls_oracle::ZkTlsSessionOracleCaveat> {
        self.zktls_caveats.get(&(notary, caveat_id))
    }

    /// Register a post-quantum `pqtlsn` `(t, N)` oracle caveat (`MLKEM1024` / `X25519MLKEM768`),
    /// tagged by its notary over [`crate::zktls_oracle::PqTlsnOracleCaveat::digest`]. From then
    /// on, `(notary, caveat_id)` can only be discharged by a
    /// [`crate::zktls_oracle::ZkTlsDischargeTranscript::PqTlsn`] transcript verified by
    /// [`crate::zktls_oracle::verify_pqtlsn_discharge`].
    pub fn register_pqtlsn_oracle_caveat(
        &mut self,
        caveat: crate::zktls_oracle::PqTlsnOracleCaveat,
        tag: &[u8],
    ) -> Result<(), AuthFailure> {
        if !self.verify_tag(caveat.notary, &caveat.digest(), tag) {
            return Err(AuthFailure::BadOracleCaveat);
        }
        let key = (caveat.notary, caveat.caveat_id);
        if self.zkml_caveats.contains_key(&key) || self.zktls_caveats.contains_key(&key) {
            return Err(AuthFailure::BadOracleCaveat);
        }
        match self.pqtlsn_caveats.get(&key) {
            Some(registered) if *registered != caveat => Err(AuthFailure::BadOracleCaveat),
            Some(_) => Ok(()),
            None => {
                self.pqtlsn_caveats.insert(key, caveat);
                Ok(())
            }
        }
    }

    /// The registered post-quantum `pqtlsn` oracle caveat `(notary, caveat_id)`, if any.
    pub fn pqtlsn_oracle_caveat(
        &self,
        notary: PrincipalId,
        caveat_id: u64,
    ) -> Option<&crate::zktls_oracle::PqTlsnOracleCaveat> {
        self.pqtlsn_caveats.get(&(notary, caveat_id))
    }

    /// Register the terms and public `TernaryGroupMatrix` (plus optional `Optic + Shout` nonlinear
    /// lookup hypergraph) of a `zkML` Bonsai tool-call caveat, tagged by its verifier over
    /// [`crate::zkml_oracle::ZkMlBonsaiCaveat::digest`]. From then on, `(verifier, caveat_id)` can
    /// only be discharged via [`Self::submit_with_zkml`] carrying a verified
    /// [`crate::zkml_oracle::VerifiedBonsaiLayerReceipt`].
    pub fn register_zkml_bonsai_caveat(
        &mut self,
        caveat: crate::zkml_oracle::ZkMlBonsaiCaveat,
        layer: dsig_hypergraph::TernaryGroupMatrix,
        nonlinear_graph: Option<dsig_hypergraph::OpenHypergraph>,
        tag: &[u8],
    ) -> Result<(), AuthFailure> {
        if caveat.validate_spec(&layer, nonlinear_graph.as_ref()).is_err() {
            return Err(AuthFailure::BadOracleCaveat);
        }
        if !self.verify_tag(caveat.verifier, &caveat.digest(), tag) {
            return Err(AuthFailure::BadOracleCaveat);
        }
        let key = (caveat.verifier, caveat.caveat_id);
        if self.zktls_caveats.contains_key(&key) || self.pqtlsn_caveats.contains_key(&key) {
            return Err(AuthFailure::BadOracleCaveat);
        }
        let reg = crate::zkml_oracle::RegisteredZkMlBonsaiCaveat { caveat, layer, nonlinear_graph };
        match self.zkml_caveats.get(&key) {
            Some(existing) if *existing != reg => Err(AuthFailure::BadOracleCaveat),
            Some(_) => Ok(()),
            None => {
                self.zkml_caveats.insert(key, reg);
                Ok(())
            }
        }
    }

    /// The registered terms of the `zkML` Bonsai caveat `(verifier, caveat_id)`, if any.
    pub fn zkml_bonsai_caveat(
        &self,
        verifier: PrincipalId,
        caveat_id: u64,
    ) -> Option<&crate::zkml_oracle::ZkMlBonsaiCaveat> {
        self.zkml_caveats.get(&(verifier, caveat_id)).map(|r| &r.caveat)
    }

    /// Require a registered oracle on every delegated `SignedCall` for this root and object.
    /// The embedder pins the exact terms independently of the presenter. Registration alone
    /// only tells the host how to check a discharge. This makes presenting one mandatory.
    ///
    /// Requirements accumulate. Each needs a verified, one-shot token bound to this action.
    /// The owner's own calls remain independent. Configure before accepting calls, alongside
    /// the oracle registrations. Like those registrations, this is local deployment policy.
    pub fn require_delegated_oracle(
        &mut self,
        root: PrincipalId,
        target: Target,
        condition: ThirdPartyCaveat,
        expected_terms: &Digest50,
    ) -> Result<(), AuthFailure> {
        let key = (condition.verifier, condition.caveat_id);
        let terms = self.pqtlsn_caveats.get(&key).map(|c| c.digest())
            .or_else(|| self.zktls_caveats.get(&key).map(|c| c.digest()))
            .or_else(|| self.zkml_caveats.get(&key).map(|c| c.caveat.digest()));
        if terms.as_ref() != Some(expected_terms) {
            return Err(AuthFailure::BadOracleCaveat);
        }
        let required = self.delegated_oracles.entry((root, target)).or_default();
        if !required.contains(&condition) {
            required.push(condition);
        }
        Ok(())
    }

    /// Whether an accepted batch settled the fill of `slot` of the dark auction `auction_id`.
    pub fn dark_fill_settled(&self, auction_id: &Digest50, slot: u32) -> bool {
        self.dark_settled_slots.contains(&(*auction_id, slot))
    }

    /// Whether a one-shot caveat discharge `(verifier, discharge_nonce)` has already been consumed.
    pub fn discharge_consumed(&self, verifier: PrincipalId, discharge_nonce: u64) -> bool {
        self.consumed_discharges.contains(&(verifier, discharge_nonce))
    }

    /// Access the currently attached Lean-emitted tab escrow circuit, if any.
    pub fn tab_circuit(&self) -> Option<&TabCircuit> {
        self.tab_circuit.as_ref()
    }

    /// Authenticate a [`SignedCall`] against the host's current state without mutating state.
    pub fn authenticate_call(&self, call: &SignedCall<A::Folded>) -> Result<(AuthCtx, Option<u64>), AuthFailure> {
        let (seq, _) = self.target(call);
        let domain = self.domain_of(call);
        self.authenticate(call, seq, &domain)
    }

    /// Current commitment digest of a target `(bushel_id, instance_id)` at its live sequence number.
    pub fn target_commit(&self, bushel_id: BushelId, instance_id: InstanceId) -> Digest50 {
        self.cell_target(bushel_id, instance_id).1
    }

    /// The authenticator, for an embedder to update what it trusts (keys, pinned roots, the
    /// registry root of folded proofs).
    pub fn authenticator_mut(&mut self) -> &mut A {
        &mut self.auth
    }

    /// Check every later tab call against the Lean-compiled circuit as well.
    pub fn set_tab_circuit(&mut self, circuit: TabCircuit) {
        self.tab_circuit = Some(circuit);
    }

    /// Tell the host the era of the latest anchor root it holds and its own era.
    pub fn set_anchor(&mut self, anchor: AnchorView) {
        self.anchor = anchor;
    }

    pub fn class(&self, id: BushelId) -> Option<&MetaState> {
        self.classes.get(&id).map(|c| &c.0)
    }

    pub fn class_seq(&self, id: BushelId) -> Option<u64> {
        self.classes.get(&id).map(|c| c.1)
    }

    /// The checker this host certifies changes of code with.
    pub fn floor_checker(&self) -> &F {
        &self.floor
    }

    pub fn tab(&self, bushel_id: BushelId, instance_id: InstanceId) -> Option<&TabState> {
        self.tabs.get(&(bushel_id, instance_id)).map(|t| &t.0)
    }

    pub fn tab_seq(&self, bushel_id: BushelId, instance_id: InstanceId) -> Option<u64> {
        self.tabs.get(&(bushel_id, instance_id)).map(|t| t.1)
    }

    pub fn log(&self) -> &[LogEntry] {
        &self.log
    }

    /// The head of the journal's hash chain.
    pub fn log_head(&self) -> Digest50 {
        self.heads.last().copied().unwrap_or([0u8; 50])
    }

    /// Recompute the journal's hash chain from its entries.
    pub fn verify_log(&self) -> bool {
        let mut head = [0u8; 50];
        for (entry, want) in self.log.iter().zip(&self.heads) {
            head = digest50(b"bushel.log.chain", &[&head, &entry.digest()]);
            if &head != want {
                return false;
            }
        }
        self.log.len() == self.heads.len()
    }

    fn append(&mut self, entry: LogEntry) -> Submitted {
        let head = digest50(b"bushel.log.chain", &[&self.log_head(), &entry.digest()]);
        self.log.push(entry.clone());
        self.heads.push(head);
        Submitted { index: self.log.len() - 1, entry }
    }

    /// The current sequence number and commitment of a call's target.
    fn target(&self, call: &SignedCall<A::Folded>) -> (u64, Digest50) {
        self.cell_target(call.bushel_id, call.instance_id)
    }

    // Class turns and agent resumes have their own state commitments. A signed host
    // operation on either kind uses the durable migration epoch as its sequence.
    fn cell_target(&self, b: BushelId, i: InstanceId) -> (u64, Digest50) {
        if b == META_BUSHEL_ID {
            if let Some((ms, seq)) = self.classes.get(&i) {
                return (*seq, state_commit(b, i, *seq, &ms.bytes()));
            }
        } else if let Some((ts, seq)) = self.tabs.get(&(b, i)) {
            return (*seq, state_commit(b, i, *seq, &self.tab_commit_bytes(b, i, ts)));
        }
        if b != META_BUSHEL_ID {
            let state = if let Some(ci) = self.class_instances.get(&(b, i)) {
                Some(digest50(b"bushel.host.class.v1", &[ci]))
            } else {
                self.agent_boundary(b, i).map(|boundary| {
                    digest50(b"bushel.host.agent.v1", &[&boundary.root()])
                })
            };
            if let Some(state) = state {
                // Freeze reserves the successor epoch, installed upon activation.
                let seq = self.anchor_epoch(b, i).saturating_add(u64::from(self.frozen_cell(b, i)));
                return (seq, state_commit(b, i, seq, &state));
            }
        }
        (0, vacant_commit(b, i))
    }

    /// Register a verified `SVB6` `SemDsl` issuer transfer-hook book (`MetaState.transfer_hook`),
    /// returning its canonical `50 B` verifying-key digest.
    pub fn register_issuer_hook(&mut self, vk: SemDslMembraneVk) -> Digest50 {
        let digest = vk.vk_digest;
        self.issuer_hooks.insert(digest, vk);
        digest
    }

    /// Look up a registered `SVB6` issuer transfer-hook book by its `50 B` digest.
    pub fn issuer_hook(&self, digest: &Digest50) -> Option<&SemDslMembraneVk> {
        self.issuer_hooks.get(digest)
    }

    /// Effective ordering domain of cell `(bushel_id, instance_id)`: per-cell `AnchorSlot.domain`
    /// if bound, falling back to the class's advisory `default_domain` (or `LocalPeer`).
    pub fn cell_domain(&self, bushel_id: BushelId, instance_id: InstanceId) -> OrderingDomain {
        if let Some(slot) = self.anchors.get(&(bushel_id, instance_id)) {
            return slot.domain;
        }
        let class_id = if bushel_id == META_BUSHEL_ID { instance_id } else { bushel_id };
        self.classes
            .get(&class_id)
            .and_then(|c| c.0.default_domain)
            .unwrap_or(OrderingDomain::LocalPeer)
    }

    /// The ordering domain a call on this target is verified against: strictly per-cell for
    /// instance operations, and `LocalPeer` for registration, class metadata updates, or leaving
    /// a domain (`MigrateCell`). Leaving a domain never waits on the domain being left.
    fn domain_of(&self, call: &SignedCall<A::Folded>) -> OrderingDomain {
        if matches!(
            call.op,
            HostOp::Register { .. }
                | HostOp::Meta(MetaOp::SetDefaultDomain { .. })
                | HostOp::MigrateCell { .. }
        ) {
            return OrderingDomain::LocalPeer;
        }
        self.cell_domain(call.bushel_id, call.instance_id)
    }

    /// Build the verified context of a call at the live anchor era, or say why there is none.
    fn authenticate(&self, call: &SignedCall<A::Folded>, seq: u64, domain: &OrderingDomain) -> Result<(AuthCtx, Option<u64>), AuthFailure> {
        self.authenticate_at_era_with_zkml(call, seq, domain, self.anchor.root_era, &[])
    }

    /// Build the verified context of a call, evaluating grant / companion / discharge expiry
    /// against `expiry_eval_era` (the live `anchor.root_era` for normal calls, or the frozen
    /// hold/contest initiation era for [`Self::exit_contested`]).
    fn authenticate_at_era(
        &self,
        call: &SignedCall<A::Folded>,
        seq: u64,
        domain: &OrderingDomain,
        expiry_eval_era: u64,
    ) -> Result<(AuthCtx, Option<u64>), AuthFailure> {
        self.authenticate_at_era_with_zkml(call, seq, domain, expiry_eval_era, &[])
    }

    fn authenticate_at_era_with_zkml(
        &self,
        call: &SignedCall<A::Folded>,
        seq: u64,
        domain: &OrderingDomain,
        expiry_eval_era: u64,
        zkml_receipts: &[((PrincipalId, u64), &crate::zkml_oracle::VerifiedBonsaiLayerReceipt)],
    ) -> Result<(AuthCtx, Option<u64>), AuthFailure> {
        let message = self.call_message(call)?;
        if !self.verify_tag(call.caller, &message, &call.tag) {
            return Err(AuthFailure::BadCallTag);
        }
        if call.seq != seq {
            return Err(AuthFailure::WrongSequence);
        }
        let stale = match domain.judge(self.anchor.root_era, self.anchor.now_era) {
            Freshness::Fresh => None,
            Freshness::Stale { lag_eras } => Some(lag_eras),
            Freshness::Expired => return Err(AuthFailure::AnchorExpired),
        };
        let mut grant = match &call.authority {
            CallAuthority::Chain(links) => self.walk_chain(call.root, links)?,
            CallAuthority::Folded(proof) => {
                let grant = self
                    .auth
                    .verify_folded(call.root, call.caller, &self.signing_message(&message), proof)
                    .ok_or(AuthFailure::BadAuthorityProof)?;
                if !grant.attenuates(&AuthGrant::own(call.root)) {
                    return Err(AuthFailure::BadAuthorityProof);
                }
                grant
            }
            CallAuthority::Slot(slot) => {
                let cap = self.caps.slot(call.caller, *slot).ok_or(AuthFailure::NoCapability)?;
                if cap.grant.root != call.root {
                    return Err(AuthFailure::NoCapability);
                }
                // `CapGraph.slotCtx` builds a context only from a grant whose slice ends within a
                // word (`AuthCtx.no_wrap`); every grant of a chain or a folded proof attenuates
                // the root's own grant, and so must the grant of a slot.
                if !cap.grant.attenuates(&AuthGrant::own(call.root)) {
                    return Err(AuthFailure::NotAnAttenuation);
                }
                cap.grant.clone()
            }
        };
        if grant.holder != call.caller {
            return Err(AuthFailure::BadLinkTag);
        }
        let verified_era = expiry_eval_era;
        if verified_era > grant.expiry_era {
            return Err(AuthFailure::GrantExpired);
        }
        let amplifier = match &call.evidence.amplifier {
            None => None,
            Some(a) => {
                if a.rule.root != call.root || !self.verify_tag(a.rule.root, &rule_message(&a.rule), &a.rule_tag) {
                    return Err(AuthFailure::BadRuleTag);
                }
                let companion = self.walk_chain(call.root, &a.companion)?;
                if companion.holder != call.caller {
                    return Err(AuthFailure::BadLinkTag);
                }
                if verified_era > companion.expiry_era {
                    return Err(AuthFailure::GrantExpired);
                }
                Some((a.rule, companion))
            }
        };
        let mut discharges = Vec::with_capacity(call.evidence.discharges.len());
        let mut seen_discharges = BTreeSet::new();
        for d in &call.evidence.discharges {
            let caveat_key = (d.token.verifier, d.token.caveat_id);
            let zkml_attached = zkml_receipts.iter().find(|(k, _)| *k == caveat_key).map(|(_, r)| *r);
            if let Some(reg) = self.zkml_caveats.get(&caveat_key) {
                if d.zktls.is_some() {
                    return Err(AuthFailure::BadOracleTranscript);
                }
                let receipt = zkml_attached.ok_or(AuthFailure::BadOracleTranscript)?;
                use crate::zkml_oracle::{ZkMlOracleError, verify_zkml_discharge};
                verify_zkml_discharge(
                    &reg.caveat,
                    &reg.layer,
                    reg.nonlinear_graph.as_ref(),
                    &d.token,
                    &d.tag,
                    receipt,
                    |p, m, t| <&Digest50>::try_from(m).is_ok_and(|m| self.verify_tag(p, m, t)),
                )
                .map_err(|e| match e {
                    ZkMlOracleError::BadVerifierTag => AuthFailure::BadDischargeTag,
                    _ => AuthFailure::BadOracleTranscript,
                })?;
            } else if zkml_attached.is_some() {
                return Err(AuthFailure::BadOracleTranscript);
            } else {
                match (
                    self.zktls_caveats.get(&caveat_key),
                    self.pqtlsn_caveats.get(&caveat_key),
                    d.zktls.as_deref(),
                ) {
                    (None, None, None) => {
                        if !self.verify_tag(d.token.verifier, &discharge_message(&d.token), &d.tag) {
                            return Err(AuthFailure::BadDischargeTag);
                        }
                    }
                    (
                        Some(caveat),
                        None,
                        Some(crate::zktls_oracle::ZkTlsDischargeTranscript::Session(transcript)),
                    ) => {
                        use crate::zktls_oracle::{ZkTlsOracleError, verify_zktls_session_discharge};
                        verify_zktls_session_discharge(caveat, &d.token, &d.tag, transcript, |p, m, t| {
                            <&Digest50>::try_from(m).is_ok_and(|m| self.verify_tag(p, m, t))
                        })
                        .map_err(|e| match e {
                            ZkTlsOracleError::BadNotaryTag => AuthFailure::BadDischargeTag,
                            ZkTlsOracleError::CaveatMismatch | ZkTlsOracleError::Proof(_) => {
                                AuthFailure::BadOracleTranscript
                            }
                        })?;
                    }
                    (
                        None,
                        Some(caveat),
                        Some(crate::zktls_oracle::ZkTlsDischargeTranscript::PqTlsn(transcript)),
                    ) => {
                        use crate::zktls_oracle::{ZkTlsOracleError, verify_pqtlsn_discharge};
                        verify_pqtlsn_discharge(caveat, &d.token, &d.tag, transcript, |p, m, t| {
                            <&Digest50>::try_from(m).is_ok_and(|m| self.verify_tag(p, m, t))
                        })
                        .map_err(|e| match e {
                            ZkTlsOracleError::BadNotaryTag => AuthFailure::BadDischargeTag,
                            ZkTlsOracleError::CaveatMismatch | ZkTlsOracleError::Proof(_) => {
                                AuthFailure::BadOracleTranscript
                            }
                        })?;
                    }
                    _ => return Err(AuthFailure::BadOracleTranscript),
                }
            }
            if verified_era > d.token.expiry_era {
                return Err(AuthFailure::DischargeExpired);
            }
            let key = d.token.key();
            if self.consumed_discharges.contains(&key) || !seen_discharges.insert(key) {
                return Err(AuthFailure::DischargeReplayed);
            }
            discharges.push(d.token);
        }
        let target = (call.bushel_id, call.instance_id);
        let call_digest = Some(call.action_digest());
        if call.caller != call.root
            && let Some(required) = self.delegated_oracles.get(&(call.root, target))
        {
            // Only verified tokens reach here. Carry these obligations into the ordinary
            // grant so the same acceptance path accounts for and consumes their nonces.
            for condition in required {
                if !discharges.iter().any(|d| {
                    d.call_bind.is_some() && d.discharges(condition, call.caller, target, call_digest.as_ref())
                }) {
                    return Err(AuthFailure::BadOracleTranscript);
                }
                if !grant.caveats.contains(condition) {
                    grant.caveats.push(*condition);
                }
            }
        }
        Ok((AuthCtx { caller: call.caller, grant, target, verified_era, amplifier, discharges, call_digest }, stale))
    }

    /// The grant a delegation chain from `root` ends in: each link is tagged by the holder of
    /// the grant before it and attenuates that grant (`chainValid`).
    fn walk_chain(&self, root: PrincipalId, links: &[DelegationLink]) -> Result<AuthGrant, AuthFailure> {
        let mut grant = AuthGrant::own(root);
        for link in links {
            if !self.verify_tag(grant.holder, &link_message(&grant, &link.grant), &link.tag) {
                return Err(AuthFailure::BadLinkTag);
            }
            if !link.grant.attenuates(&grant) {
                return Err(AuthFailure::NotAnAttenuation);
            }
            grant = link.grant.clone();
        }
        Ok(grant)
    }

    /// Submit a call. Exactly one journal entry is appended, accepted or refused, unless the
    /// compiled circuit disagrees with the host's step, in which case nothing happens.
    pub fn submit(&mut self, call: &SignedCall<A::Folded>) -> Result<Submitted, HostError> {
        self.submit_with_zkml(call, &[])
    }

    /// Submit a call accompanied by verifiable `zkML` Bonsai inference receipts discharging any
    /// registered [`crate::zkml_oracle::ZkMlBonsaiCaveat`]s referenced by `call.evidence.discharges`.
    pub fn submit_with_zkml(
        &mut self,
        call: &SignedCall<A::Folded>,
        zkml_receipts: &[((PrincipalId, u64), &crate::zkml_oracle::VerifiedBonsaiLayerReceipt)],
    ) -> Result<Submitted, HostError> {
        self.submit_with_meta_precommit(call, zkml_receipts, |_| Ok(()))
    }

    /// Run the hook only for an accepted meta step, after all possible refusals and before
    /// changing the class, consuming discharges, or appending the acceptance to the journal.
    fn submit_with_meta_precommit<E: From<HostError>>(
        &mut self,
        call: &SignedCall<A::Folded>,
        zkml_receipts: &[((PrincipalId, u64), &crate::zkml_oracle::VerifiedBonsaiLayerReceipt)],
        before_commit: impl FnOnce(&MetaState) -> Result<(), E>,
    ) -> Result<Submitted, E> {
        let (seq, commit) = self.target(call);
        let domain = self.domain_of(call);
        let (b, i) = (call.bushel_id, call.instance_id);
        let refuse = |host: &mut Self, caller, era, reason| {
            Ok(host.append(LogEntry::Refused(RefusalReceipt { bushel_id: b, instance_id: i, commit, caller, era, reason })))
        };
        let root_era = self.anchor.root_era;
        let (ctx, stale) = match self.authenticate_at_era_with_zkml(call, seq, &domain, root_era, zkml_receipts) {
            Ok(v) => v,
            Err(f) => return refuse(self, call.caller, root_era, Refusal::Auth(f)),
        };
        let era = ctx.verified_era;
        if b != META_BUSHEL_ID && self.frozen_cell(b, i) {
            return refuse(self, ctx.caller, era, Refusal::Migration(MigrationRefusal::Frozen));
        }
        let target = (b, i);
        let used_discharges = ctx.used_discharge_keys(target);
        let all_discharges_used = used_discharges.len() == ctx.discharges.len();
        // Reject any accepted call carrying an unused or other-subject discharge token BEFORE
        // mutating host state or consuming discharges (`H-7` / `H21`).
        let ensure_discharges_used = |host: &mut Self| -> Option<Submitted> {
            if all_discharges_used {
                None
            } else {
                Some(host.append(LogEntry::Refused(RefusalReceipt {
                    bushel_id: b,
                    instance_id: i,
                    commit,
                    caller: ctx.caller,
                    era,
                    reason: Refusal::Auth(AuthFailure::UnusedOrForeignDischarge),
                })))
            }
        };
        if matches!(&call.op, HostOp::Hold | HostOp::Freeze { .. }
            | HostOp::MigrateCell { .. } | HostOp::PinPayword(_))
        {
            if let Some(sub) = ensure_discharges_used(self) {
                return Ok(sub);
            }
        }
        let accept = |host: &mut Self, next_commit, deltas, domain| {
            for key in &used_discharges {
                host.consumed_discharges.insert(*key);
            }
            Ok(host.append(LogEntry::Accepted(AcceptedReceipt {
                bushel_id: b,
                instance_id: i,
                nullifier: commit,
                next_commit,
                deltas,
                domain,
                stale_lag_eras: stale,
            })))
        };
        match &call.op {
            HostOp::Register { genesis, cert } => {
                let reason = if b != META_BUSHEL_ID {
                    Some(Refusal::Auth(AuthFailure::UnknownTarget))
                } else if self.classes.contains_key(&i) {
                    Some(Refusal::Register(RegisterRefusal::IdTaken))
                } else if ctx.acts_for_self((META_BUSHEL_ID, i), META_UPGRADE_BIT) != genesis.controller {
                    Some(Refusal::Register(RegisterRefusal::NotController))
                } else if genesis.vk != table_digest(&genesis.method_table) {
                    Some(Refusal::Register(RegisterRefusal::VkNotTableDigest))
                } else if !self.floor.check(&genesis.vk, &genesis.floor_spec, cert) {
                    Some(Refusal::Register(RegisterRefusal::FloorRegression))
                } else if genesis.current_measure != self.floor.measure_of(&genesis.vk) {
                    Some(Refusal::Register(RegisterRefusal::MeasureMismatch))
                } else if !self.genesis_admits(b, i, Some(&genesis.vk), &identity::class_init_commit(genesis)) {
                    Some(Refusal::Auth(AuthFailure::GenesisMismatch))
                } else {
                    None
                };
                if let Some(reason) = reason {
                    return refuse(self, ctx.caller, era, reason);
                }
                if let Some(sub) = ensure_discharges_used(self) {
                    return Ok(sub);
                }
                let next = state_commit(b, i, 1, &genesis.bytes());
                let dom = genesis.default_domain.unwrap_or(OrderingDomain::LocalPeer);
                self.classes.insert(i, (genesis.clone(), 1));
                accept(self, next, Vec::new(), dom)
            }
            HostOp::Meta(op) => {
                let Some((ms, _)) = self.classes.get(&i).filter(|_| b == META_BUSHEL_ID) else {
                    return refuse(self, ctx.caller, era, Refusal::Auth(AuthFailure::UnknownTarget));
                };
                match meta_step_on(&self.floor, (META_BUSHEL_ID, i), &ctx, ms, op) {
                    StepOutcome::Refused(r) => refuse(self, ctx.caller, era, Refusal::Meta(r)),
                    StepOutcome::Accepted(ms2) => {
                        if matches!(op, MetaOp::UpgradeVk { .. } | MetaOp::RatchetOptimize { .. })
                            && self.missing_agent_handler(i, &ms2.method_table).is_some()
                        {
                            return refuse(self, ctx.caller, era, Refusal::Meta(MetaRefusal::PendingHandler));
                        }
                        if let Some(sub) = ensure_discharges_used(self) {
                            return Ok(sub);
                        }
                        let next = state_commit(b, i, seq + 1, &ms2.bytes());
                        let dom = ms2.default_domain.unwrap_or(OrderingDomain::LocalPeer);
                        before_commit(&ms2)?;
                        self.classes.insert(i, (ms2, seq + 1));
                        accept(self, next, Vec::new(), dom)
                    }
                }
            }
            HostOp::OpenTab(p) => {
                // The payer escrows its own budget: opening is the payer's, or a delegate's.
                // Enforce single typed cell namespace across tabs, class instances, cohorts & agents (`H-11`).
                if b == META_BUSHEL_ID
                    || !self.classes.contains_key(&b)
                    || self.cell_occupied(b, i)
                {
                    return refuse(self, ctx.caller, era, Refusal::Auth(AuthFailure::UnknownTarget));
                }
                if ctx.acts_for_self((b, i), TAB_ROLL_BIT) != p.payer || p.budget >= 1 << 63 {
                    return refuse(self, ctx.caller, era, Refusal::Tab(TabRefusal::UnauthorizedCaller));
                }
                if !self.genesis_admits(b, i, None, &identity::tab_init_commit(p)) {
                    return refuse(self, ctx.caller, era, Refusal::Auth(AuthFailure::GenesisMismatch));
                }
                if let Some(sub) = ensure_discharges_used(self) {
                    return Ok(sub);
                }
                let ts = TabState {
                    asset: p.asset,
                    budget: p.budget,
                    grace: p.grace,
                    expiry: p.expiry,
                    settled: 0,
                    closed: 0,
                    payer: p.payer,
                    payee: p.payee,
                };
                let next = state_commit(b, i, 1, &words_bytes(&ts.cells()));
                let cell_dom = self.classes.get(&b).and_then(|c| c.0.default_domain).unwrap_or(self.home);
                self.tabs.insert((b, i), (ts, 1));
                self.anchors.entry((b, i)).or_insert(AnchorSlot { domain: cell_dom, epoch: 0, frozen_to: None });
                accept(self, next, vec![AssetDelta { asset: p.asset, delta: p.budget }], cell_dom)
            }
            HostOp::PeerExit { .. } => Err(HostError::WrongOp.into()),
            HostOp::Hold => {
                let Some((ts, _)) = self.tabs.get(&(b, i)).copied() else {
                    return refuse(self, ctx.caller, era, Refusal::Auth(AuthFailure::UnknownTarget));
                };
                if !(ctx.caller == ts.payer || ctx.caller == ts.payee) {
                    return refuse(self, ctx.caller, era, Refusal::Tab(TabRefusal::UnauthorizedCaller));
                }
                if self.holds.contains_key(&(b, i)) {
                    return refuse(self, ctx.caller, era, Refusal::OffSpine(OffSpineRefusal::HeldOffSpine));
                }
                // Off-spine receipts commit only TabState. They cannot carry a PayWord
                // anchor, just as PinPayword cannot change a held tab.
                if self.paywords.contains_key(&(b, i)) {
                    return refuse(self, ctx.caller, era, Refusal::Payword(PaywordRefusal::AlreadyPinned));
                }
                // The state is as it was at the next sequence number, so the call is good once.
                // Record `era` so any contested exit evaluates expiry against hold initiation era.
                let next = state_commit(b, i, seq + 1, &self.tab_commit_bytes(b, i, &ts));
                self.tabs.insert((b, i), (ts, seq + 1));
                self.holds.insert((b, i), OffSpineSession::at(seq + 1, next, era));
                accept(self, next, Vec::new(), domain)
            }
            HostOp::Freeze { to } => {
                let Some((ms, _)) = self.classes.get(&b).filter(|_| b != META_BUSHEL_ID) else {
                    return refuse(self, ctx.caller, era, Refusal::Auth(AuthFailure::UnknownTarget));
                };
                let tab_opt = self.tabs.get(&(b, i)).copied();
                let is_known_cell = tab_opt.is_some()
                    || self.class_instances.contains_key(&(b, i))
                    || self.agents.contains((b, i));
                if !is_known_cell {
                    return refuse(self, ctx.caller, era, Refusal::Auth(AuthFailure::UnknownTarget));
                }
                let acting = ctx.acts_for_self((b, i), META_MIGRATE_BIT);
                let authorized = acting == ms.controller || tab_opt.is_some_and(|(ts, _)| acting == ts.payer);
                if !authorized {
                    return refuse(self, ctx.caller, era, Refusal::Meta(MetaRefusal::UnauthorizedCaller));
                }
                // CellSnapshot cannot carry live agent reservations or PayWord state.
                // Keep those cells local until the target can restore the complete state.
                if self.agents.contains((b, i)) || self.paywords.contains_key(&(b, i)) {
                    return refuse(self, ctx.caller, era, Refusal::Migration(MigrationRefusal::SnapshotMismatch));
                }
                if seq == u64::MAX || self.anchor_epoch(b, i) == u64::MAX {
                    return refuse(self, ctx.caller, era, Refusal::Migration(MigrationRefusal::StaleEpoch));
                }
                let dom = self.cell_domain(b, i);
                if let Some((ts, tseq)) = tab_opt {
                    self.tabs.insert((b, i), (ts, tseq + 1));
                }
                let slot = self
                    .anchors
                    .entry((b, i))
                    .or_insert(AnchorSlot { domain: dom, epoch: 0, frozen_to: None });
                slot.domain = dom;
                slot.frozen_to = Some(*to);
                let next = self.target_commit(b, i);
                accept(self, next, Vec::new(), dom)
            }
            HostOp::MigrateCell { to } => {
                let Some((ms, _)) = self.classes.get(&b).filter(|_| b != META_BUSHEL_ID) else {
                    return refuse(self, ctx.caller, era, Refusal::Auth(AuthFailure::UnknownTarget));
                };
                let tab_opt = self.tabs.get(&(b, i)).copied();
                let is_known_cell = tab_opt.is_some()
                    || self.class_instances.contains_key(&(b, i))
                    || self.agents.contains((b, i));
                if !is_known_cell {
                    return refuse(self, ctx.caller, era, Refusal::Auth(AuthFailure::UnknownTarget));
                }
                let acting = ctx.acts_for_self((b, i), META_MIGRATE_BIT);
                let authorized = acting == ms.controller || tab_opt.is_some_and(|(ts, _)| acting == ts.payer);
                if !authorized {
                    return refuse(self, ctx.caller, era, Refusal::Meta(MetaRefusal::UnauthorizedCaller));
                }
                let Some(next_seq) = seq.checked_add(1) else {
                    return refuse(self, ctx.caller, era, Refusal::Migration(MigrationRefusal::StaleEpoch));
                };
                if let Some((ts, _)) = tab_opt {
                    self.tabs.insert((b, i), (ts, next_seq));
                }
                let slot = self
                    .anchors
                    .entry((b, i))
                    .or_insert(AnchorSlot { domain: *to, epoch: 0, frozen_to: None });
                slot.domain = *to;
                if tab_opt.is_none() {
                    slot.epoch = next_seq;
                }
                let next = self.target_commit(b, i);
                accept(self, next, Vec::new(), *to)
            }
            HostOp::PinPayword(p) => {
                let Some((ts, _)) = self.tabs.get(&(b, i)).copied() else {
                    return refuse(self, ctx.caller, era, Refusal::Auth(AuthFailure::UnknownTarget));
                };
                if self.holds.contains_key(&(b, i)) {
                    return refuse(self, ctx.caller, era, Refusal::OffSpine(OffSpineRefusal::HeldOffSpine));
                }
                if ctx.acts_for_self((b, i), TAB_ROLL_BIT) != ts.payer {
                    return refuse(self, ctx.caller, era, Refusal::Tab(TabRefusal::UnauthorizedCaller));
                }
                if ts.closed != 0 {
                    return refuse(self, ctx.caller, era, Refusal::Payword(PaywordRefusal::AlreadyClosed));
                }
                if self.paywords.contains_key(&(b, i)) {
                    return refuse(self, ctx.caller, era, Refusal::Payword(PaywordRefusal::AlreadyPinned));
                }
                let total_cost = u64::from(p.max_ticks).checked_mul(p.fee_per_tick);
                let fits_budget = total_cost
                    .and_then(|c| ts.settled.checked_add(c))
                    .is_some_and(|end| end <= ts.budget);
                if p.chain_id != bushel_tab_chain_id(&self.host_id, b, i, &p.payword_id, &p.allowance_id, ts.payer, p.worker) {
                    return refuse(self, ctx.caller, era, Refusal::Payword(PaywordRefusal::ForeignChainId));
                }
                if p.payword_id == [0u8; 32]
                    || p.allowance_id == [0u8; 32]
                    || p.pay_root == [0u8; 32]
                    || p.max_ticks == 0
                    || p.max_ticks > PAYWORD_MAX_ALLOWANCE_TICKS
                    || p.fee_per_tick == 0
                    || p.max_step_ticks == 0
                    || p.worker != ts.payee
                    || !fits_budget
                {
                    return refuse(self, ctx.caller, era, Refusal::Payword(PaywordRefusal::InvalidParams));
                }
                let anchor = TabPaywordAnchor {
                    payword_id: p.payword_id,
                    allowance_id: p.allowance_id,
                    chain_id: p.chain_id,
                    pay_root: p.pay_root,
                    last_tip: p.pay_root,
                    settled_ticks: 0,
                    max_ticks: p.max_ticks,
                    fee_per_tick: p.fee_per_tick,
                    max_step_ticks: p.max_step_ticks,
                    worker: p.worker,
                };
                self.paywords.insert((b, i), anchor);
                let next = state_commit(b, i, seq + 1, &self.tab_commit_bytes(b, i, &ts));
                self.tabs.insert((b, i), (ts, seq + 1));
                accept(self, next, Vec::new(), domain)
            }
            HostOp::SettlePaywordVoucher { voucher_bytes } => {
                if let Some(sub) = ensure_discharges_used(self) {
                    return Ok(sub);
                }
                let payee = PaywordPayee::Caller(ctx.caller);
                match self.apply_payword_voucher_inner(b, i, payee, voucher_bytes, stale, domain)? {
                    Ok(sub) => {
                        for key in &used_discharges {
                            self.consumed_discharges.insert(*key);
                        }
                        Ok(sub)
                    }
                    Err(reason) => refuse(self, ctx.caller, era, reason),
                }
            }
            HostOp::Tab(op) => {
                let Some((ts, _)) = self.tabs.get(&(b, i)).copied() else {
                    return refuse(self, ctx.caller, era, Refusal::Auth(AuthFailure::UnknownTarget));
                };
                if self.holds.contains_key(&(b, i)) && !matches!(op, TabOp::Expire) {
                    return refuse(self, ctx.caller, era, Refusal::OffSpine(OffSpineRefusal::HeldOffSpine));
                }
                let outcome = self.checked_tab_step_on((b, i), &ctx, &ts, op)?;
                match outcome {
                    StepOutcome::Refused(r) => refuse(self, ctx.caller, era, Refusal::Tab(r)),
                    StepOutcome::Accepted((s2, deltas)) => {
                        if let Some(sub) = ensure_discharges_used(self) {
                            return Ok(sub);
                        }
                        let next = state_commit(b, i, seq + 1, &self.tab_commit_bytes(b, i, &s2));
                        self.tabs.insert((b, i), (s2, seq + 1));
                        accept(self, next, deltas, domain)
                    }
                }
            }
        }
    }

    /// Register a new bushel: create its class object as an instance of `MetaBushel`.
    pub fn register_bushel(&mut self, call: &SignedCall<A::Folded>) -> Result<Submitted, HostError> {
        match call.op {
            HostOp::Register { .. } => self.submit(call),
            _ => Err(HostError::WrongOp),
        }
    }

    /// Replace a bushel's method table. The bushel's id, and so the id of its assets and the
    /// membership of its instances, are untouched.
    pub fn upgrade_bushel_vk(&mut self, call: &SignedCall<A::Folded>) -> Result<Submitted, HostError> {
        match call.op {
            HostOp::Meta(MetaOp::UpgradeVk { .. }) => self.submit(call),
            _ => Err(HostError::WrongOp),
        }
    }

    /// Replace a bushel's method table by cheaper code that keeps every behaviour
    /// (`MetaOp::RatchetOptimize`). Anyone may submit it when the class's policy opens ratchets.
    pub fn ratchet_bushel_vk(&mut self, call: &SignedCall<A::Folded>) -> Result<Submitted, HostError> {
        self.ratchet_bushel_vk_with(call, |_| Ok(()))
    }

    /// Let the Lair finalize a stapled bounty at the ratchet's commit point. A hook error
    /// aborts the submission entirely. A host refusal is still journaled and skips the hook.
    pub(crate) fn ratchet_bushel_vk_with<E: From<HostError>>(
        &mut self,
        call: &SignedCall<A::Folded>,
        before_commit: impl FnOnce(&MetaState) -> Result<(), E>,
    ) -> Result<Submitted, E> {
        match call.op {
            HostOp::Meta(MetaOp::RatchetOptimize { .. }) => self.submit_with_meta_precommit(call, &[], before_commit),
            _ => Err(HostError::WrongOp.into()),
        }
    }

    /// Move a single cell `(bushel_id, instance_id)` to another ordering domain.
    pub fn migrate_cell(&mut self, call: &SignedCall<A::Folded>) -> Result<Submitted, HostError> {
        match call.op {
            HostOp::MigrateCell { .. } => self.submit(call),
            _ => Err(HostError::WrongOp),
        }
    }

    /// Pin or clear a class's `SVB6` `IssuerHook` (Token Hook) book digest (`MetaOp::SetTransferHook`).
    pub fn set_bushel_transfer_hook(&mut self, call: &SignedCall<A::Folded>) -> Result<Submitted, HostError> {
        match call.op {
            HostOp::Meta(MetaOp::SetTransferHook { .. }) => self.submit(call),
            _ => Err(HostError::WrongOp),
        }
    }

    /// Settle a canonical `108 B` `dregg-tab` `DVCH0001` PayWord voucher against a
    /// PayWord-anchored `Tab` escrow `(bushel_id, instance_id)`, paying where the anchor's worker
    /// directs (`payout`): anyone may carry the settlement, only that worker can aim it.
    /// Verifies `H^delta(tip_preimage) == last_tip` (24-round `Keccak-256`, byte-identical to
    /// Solana `sol_keccak256` `DRGTAB01`), advances `TabState.settled` by `delta * fee_per_tick`
    /// (cross-checked against Lean's `tab_escrow.wprog`), and emits the exact payout delta to
    /// `worker`.
    pub fn settle_payword_voucher(
        &mut self,
        bushel_id: BushelId,
        instance_id: InstanceId,
        voucher_bytes: &[u8; TAB_VOUCHER_WIRE_BYTES],
        payout: &PaywordPayout,
    ) -> Result<Submitted, HostError> {
        let commit = self.target_commit(bushel_id, instance_id);
        let caller = self.paywords.get(&(bushel_id, instance_id)).map_or(0, |a| a.worker);
        if self.frozen_cell(bushel_id, instance_id) {
            return Ok(self.refused(bushel_id, instance_id, commit, caller, Refusal::Migration(MigrationRefusal::Frozen)));
        }
        let domain = self.cell_domain(bushel_id, instance_id);
        let stale = match domain.judge(self.anchor.root_era, self.anchor.now_era) {
            Freshness::Fresh => None,
            Freshness::Stale { lag_eras } => Some(lag_eras),
            Freshness::Expired => {
                return Ok(self.refused(bushel_id, instance_id, commit, caller, Refusal::Auth(AuthFailure::AnchorExpired)));
            }
        };
        let payee = PaywordPayee::Directed(payout);
        match self.apply_payword_voucher_inner(bushel_id, instance_id, payee, voucher_bytes, stale, domain)? {
            Ok(sub) => Ok(sub),
            Err(reason) => Ok(self.refused(bushel_id, instance_id, commit, caller, reason)),
        }
    }

    fn apply_payword_voucher_inner(
        &mut self,
        b: BushelId,
        i: InstanceId,
        payee: PaywordPayee<'_>,
        voucher_bytes: &[u8; TAB_VOUCHER_WIRE_BYTES],
        stale: Option<u64>,
        domain: OrderingDomain,
    ) -> Result<Result<Submitted, Refusal>, HostError> {
        let Some((ts, seq)) = self.tabs.get(&(b, i)).copied() else {
            return Ok(Err(Refusal::Auth(AuthFailure::UnknownTarget)));
        };
        if self.holds.contains_key(&(b, i)) {
            return Ok(Err(Refusal::OffSpine(OffSpineRefusal::HeldOffSpine)));
        }
        if ts.closed != 0 {
            return Ok(Err(Refusal::Payword(PaywordRefusal::AlreadyClosed)));
        }
        let Some(anchor) = self.paywords.get(&(b, i)).copied() else {
            return Ok(Err(Refusal::Payword(PaywordRefusal::NotPinned)));
        };
        // Checked before any hashing: a voucher is settled only for the worker the anchor records.
        let pays_worker = match payee {
            PaywordPayee::Caller(principal) => principal == anchor.worker,
            PaywordPayee::Directed(payout) => self.verify_tag(
                anchor.worker,
                &payword_payout_message(b, i, voucher_bytes, &payout.binding),
                &payout.worker_tag,
            ),
        };
        if !pays_worker {
            return Ok(Err(Refusal::Payword(PaywordRefusal::PayeeNotWorker)));
        }
        let Ok(voucher) = TabTickVoucher::from_wire_bytes(voucher_bytes) else {
            return Ok(Err(Refusal::Payword(PaywordRefusal::MalformedVoucher)));
        };
        if !dregg_tab::ct_eq_32(&voucher.tab_id, &anchor.payword_id) {
            return Ok(Err(Refusal::Payword(PaywordRefusal::TabIdMismatch)));
        }
        if !dregg_tab::ct_eq_32(&voucher.allowance_id, &anchor.allowance_id) {
            return Ok(Err(Refusal::Payword(PaywordRefusal::AllowanceIdMismatch)));
        }
        if voucher.tick <= anchor.settled_ticks || voucher.tick > anchor.max_ticks {
            return Ok(Err(Refusal::Payword(PaywordRefusal::StaleOrOutOfRange)));
        }
        let delta = voucher.tick - anchor.settled_ticks;
        if delta > anchor.max_step_ticks {
            return Ok(Err(Refusal::Payword(PaywordRefusal::StepTooLarge)));
        }
        // Single-block 24-round Keccak-256 PayWord verification: H^delta(preimage) == last_tip.
        let reached = dregg_tab::payword_iterate(&anchor.payword_id, &anchor.chain_id, voucher.preimage, delta);
        if !dregg_tab::ct_eq_32(&reached, &anchor.last_tip) {
            return Ok(Err(Refusal::Payword(PaywordRefusal::InvalidPreimage)));
        }
        let Some(payout) = u64::from(delta).checked_mul(anchor.fee_per_tick) else {
            return Ok(Err(Refusal::Payword(PaywordRefusal::BudgetExceeded)));
        };
        let Some(new_settled) = ts.settled.checked_add(payout) else {
            return Ok(Err(Refusal::Payword(PaywordRefusal::BudgetExceeded)));
        };
        if new_settled > ts.budget {
            return Ok(Err(Refusal::Payword(PaywordRefusal::BudgetExceeded)));
        }
        // The verified PayWord preimage acts as the payer's bearer authorization for `worker`
        // (`ts.payee`) to draw `[ts.settled, new_settled)`; cross-check through Lean's `tab_escrow.wprog`.
        let synth_grant = AuthGrant {
            root: ts.payer,
            holder: anchor.worker,
            scope: GrantScope::Object(b, i),
            ops_mask: 1u64 << TAB_SETTLE_BIT,
            offset: ts.settled,
            cap: payout,
            expiry_era: u64::MAX,
            caveats: Vec::new(),
        };
        let synth_ctx = AuthCtx {
            caller: anchor.worker,
            grant: synth_grant,
            target: (b, i),
            verified_era: self.anchor.root_era,
            amplifier: None,
            discharges: Vec::new(),
            call_digest: None,
        };
        let op = TabOp::Settle { tick: new_settled };
        match self.checked_tab_step_on((b, i), &synth_ctx, &ts, &op)? {
            StepOutcome::Refused(r) => Ok(Err(Refusal::Tab(r))),
            StepOutcome::Accepted((s2, deltas)) => {
                let commit = state_commit(b, i, seq, &self.tab_commit_bytes(b, i, &ts));
                let updated_anchor = TabPaywordAnchor {
                    last_tip: voucher.preimage,
                    settled_ticks: voucher.tick,
                    ..anchor
                };
                self.paywords.insert((b, i), updated_anchor);
                let next = state_commit(b, i, seq + 1, &self.tab_commit_bytes(b, i, &s2));
                self.tabs.insert((b, i), (s2, seq + 1));
                Ok(Ok(self.append(LogEntry::Accepted(AcceptedReceipt {
                    bushel_id: b,
                    instance_id: i,
                    nullifier: commit,
                    next_commit: next,
                    deltas,
                    domain,
                    stale_lag_eras: stale,
                }))))
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Off-spine sessions of a bonded cohort
// ---------------------------------------------------------------------------------------------

/// `PubLeg.needsAnchor` of a tab call. Every tab operation is ordered, so a call needs the
/// anchor when its caller is outside the escrow's two parties or the operation reads the
/// verified era.
pub fn tab_needs_anchor(ctx: &AuthCtx, s: &TabState, op: &TabOp) -> bool {
    !(ctx.caller == s.payer || ctx.caller == s.payee) || matches!(op, TabOp::Expire)
}

/// Why an off-spine step, a settlement or an exit was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OffSpineRefusal {
    /// The call is a stranger's or reads a deadline.
    NeedsAnchor,
    /// The escrow is held off-spine: the anchor takes a settlement, an exit or a deadline call.
    HeldOffSpine,
    NotHeld,
    /// A party's signature on the settlement is missing or wrong.
    NotUnanimous,
    /// The settlement does not start at this host's commitment, does not fold to the state it
    /// names, or leaves the escrow's invariant.
    BrokenChain,
    /// No checkpoint of the cohort has been shown, or the challenge window of the one shown is
    /// still open.
    ChallengeOpen,
    /// The call does not act for the owner of the cell.
    CellNotOwned,
    /// The cell has been paid out.
    CellExited,
    /// The value and salt do not open the cell's leaf.
    BadCellOpening,
    /// The payout would exceed what the cohort escrowed.
    EscrowExceeded,
}

/// Why a call on a migrating bushel, or an activation, was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MigrationRefusal {
    /// This anchor has released the bushel.
    Frozen,
    /// The source did not issue the receipt.
    NoFinality,
    /// This host has seen the receipt's epoch.
    StaleEpoch,
    /// The snapshot is not the one the receipt commits to.
    SnapshotMismatch,
    /// The receipt names another anchor.
    WrongTarget,
}

fn tab_commit(bushel_id: BushelId, instance_id: InstanceId, seq: u64, state: &TabState) -> Digest50 {
    state_commit(bushel_id, instance_id, seq, &words_bytes(&state.cells()))
}

fn deltas_bytes(deltas: &[AssetDelta]) -> Vec<u8> {
    deltas.iter().flat_map(|d| [d.asset.to_le_bytes(), d.delta.to_le_bytes()].concat()).collect()
}

/// The net change of each asset, in asset order. An asset that nets to zero is left out.
fn net_deltas(deltas: &[AssetDelta]) -> Vec<AssetDelta> {
    let mut net: BTreeMap<BushelId, u64> = BTreeMap::new();
    for d in deltas {
        let e = net.entry(d.asset).or_insert(0);
        *e = e.wrapping_add(d.delta);
    }
    net.into_iter().filter(|(_, delta)| *delta != 0).map(|(asset, delta)| AssetDelta { asset, delta }).collect()
}

/// The residual membrane a session's turns may fill.
#[derive(Clone)]
struct PinnedMembrane {
    vk: ResidualCircuitVk,
    c_membrane: Digest50,
    profile: BinZkProfile,
}

/// What a host has seen of a session: where it started, the frozen hold/contest era, and the fold
/// of its steps so far.
#[derive(Clone)]
struct OffSpineSession {
    base_seq: u64,
    base_commit: Digest50,
    /// Verified anchor era at which `HostOp::Hold` was accepted (freezes contested-exit expiry!).
    held_at_era: u64,
    /// Anchor era at which a contested exit was first initiated on this held session, if any.
    contest_initiated_era: Option<u64>,
    deltas: Vec<AssetDelta>,
    turns: u64,
    /// The hash chain of the session's receipts and membrane fills.
    chain: Digest50,
    membrane: Option<PinnedMembrane>,
}

impl OffSpineSession {
    fn at(base_seq: u64, base_commit: Digest50, held_at_era: u64) -> Self {
        Self {
            base_seq,
            base_commit,
            held_at_era,
            contest_initiated_era: None,
            deltas: Vec::new(),
            turns: 0,
            chain: [0u8; 50],
            membrane: None,
        }
    }
}

/// One step of an off-spine session, as the party that made it hands it to the other: the call,
/// the receipt its own host journaled, and what rides on the turn.
#[derive(Clone, Debug)]
pub struct PeerTurn<P = core::convert::Infallible> {
    pub call: SignedCall<P>,
    pub receipt: AcceptedReceipt,
    /// A `ZkSlab` proof of the step through the compiled circuit.
    pub step_proof: Option<(BinZkProfile, WordBundleStatement, WordBundleZkProof)>,
    /// A fill of the session's pinned residual membrane.
    pub membrane: Option<(MembraneFillStatement, MembraneFillProof)>,
}

// A peer turn's step proof hides the hidden argument words of the call and the membrane fill
// the hidden budget: both are hiding proofs.
const _: () = dsig_slab::zk::assert_hiding::<WordBundleZkProof>();
const _: () = dsig_slab::zk::assert_hiding::<MembraneFillProof>();

/// The one entry an off-spine session folds into (`BushelSpec.settlement`): the commitment the
/// session started from, the commitment and state it ended in, and the net deltas of its steps.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Settlement {
    pub bushel_id: BushelId,
    pub instance_id: InstanceId,
    pub nullifier: Digest50,
    pub next_commit: Digest50,
    pub base_seq: u64,
    pub turns: u64,
    pub final_state: TabState,
    pub deltas: Vec<AssetDelta>,
    pub chain: Digest50,
}

impl Settlement {
    /// The message each party signs.
    pub fn message(&self) -> Digest50 {
        digest50(
            b"bushel.offspine.settlement",
            &[
                &words_bytes(&[self.bushel_id, self.instance_id, self.base_seq, self.turns]),
                &self.nullifier,
                &self.next_commit,
                &words_bytes(&self.final_state.cells()),
                &deltas_bytes(&self.deltas),
                &self.chain,
            ],
        )
    }
}

// ---------------------------------------------------------------------------------------------
// Leaving a live anchor
// ---------------------------------------------------------------------------------------------

/// `PanZk.Bushel.CellAnchorRecord`: the per-cell ordering domain, migration epoch this host
/// last saw of `(bushel_id, instance_id)`, and whether this host has released ONLY that cell.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct AnchorSlot {
    domain: OrderingDomain,
    epoch: u64,
    frozen_to: Option<OrderingDomain>,
}

impl Default for AnchorSlot {
    fn default() -> Self {
        Self { domain: OrderingDomain::LocalPeer, epoch: 0, frozen_to: None }
    }
}

/// `PanZk.Bushel.FinalityReceipt`: what a frozen anchor issues for one migrated cell `CellId`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FinalityReceipt {
    pub bushel_id: BushelId,
    pub instance_id: InstanceId,
    pub source: OrderingDomain,
    pub target: OrderingDomain,
    /// The commitment of the single frozen cell `(bushel_id, instance_id)`.
    pub commit: Digest50,
    pub epoch: u64,
}

/// A single cell `(bushel_id, instance_id)` as it leaves an anchor: its class descriptor (to
/// bootstrap an anchor that has not seen the class yet) and ONLY this cell's state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CellSnapshot {
    pub bushel_id: BushelId,
    pub instance_id: InstanceId,
    pub class: MetaState,
    pub class_seq: u64,
    pub tab: Option<(TabState, u64, bool)>,
    pub class_instance: Option<Digest50>,
}

impl CellSnapshot {
    pub fn commit(&self) -> Digest50 {
        let mut cell_bytes = Vec::new();
        if let Some((state, seq, held)) = &self.tab {
            cell_bytes.push(1);
            cell_bytes.extend_from_slice(&words_bytes(&[*seq, *held as u64]));
            cell_bytes.extend_from_slice(&words_bytes(&state.cells()));
        } else {
            cell_bytes.push(0);
        }
        if let Some(ci) = &self.class_instance {
            cell_bytes.push(1);
            cell_bytes.extend_from_slice(ci);
        } else {
            cell_bytes.push(0);
        }
        digest50(
            b"bushel.migrate.cell_snapshot.v1",
            &[
                &words_bytes(&[self.bushel_id, self.instance_id, self.class_seq]),
                &self.class.bytes(),
                &cell_bytes,
            ],
        )
    }
}

/// Whether a source anchor issued a finality receipt. This is the one thing a target cannot
/// check from the receipt itself.
pub trait FinalityOracle {
    fn finalized(&self, receipt: &FinalityReceipt) -> bool;
}

/// A host answers for itself: the receipt is the one its frozen cell slot has now.
impl<A: CallAuthenticator, F: FloorChecker> FinalityOracle for BushelHost<A, F> {
    fn finalized(&self, receipt: &FinalityReceipt) -> bool {
        self.finality_receipt(receipt.bushel_id, receipt.instance_id) == Some(*receipt)
    }
}

impl<A: CallAuthenticator, F: FloorChecker> BushelHost<A, F> {
    /// Say which ordering domain this host is the anchor of.
    pub fn set_home(&mut self, home: OrderingDomain) {
        self.home = home;
    }

    pub fn home(&self) -> OrderingDomain {
        self.home
    }

    /// The number of accepted journal entries on a domain other than a party's own log
    /// (`spineTouches`).
    pub fn spine_touches(&self) -> usize {
        self.log.iter().filter(|e| matches!(e, LogEntry::Accepted(r) if r.domain != OrderingDomain::LocalPeer)).count()
    }

    pub fn is_held(&self, bushel_id: BushelId, instance_id: InstanceId) -> bool {
        self.holds.contains_key(&(bushel_id, instance_id))
    }

    /// Anchor era at which a held escrow's off-spine session began (the frozen clock used for
    /// grant/discharge expiry during [`Self::exit_contested`]).
    pub fn hold_era(&self, bushel_id: BushelId, instance_id: InstanceId) -> Option<u64> {
        self.holds.get(&(bushel_id, instance_id)).map(|s| s.held_at_era)
    }

    /// Anchor era at which a contested exit was first initiated on a held escrow, if any.
    pub fn contest_initiated_era(&self, bushel_id: BushelId, instance_id: InstanceId) -> Option<u64> {
        self.holds.get(&(bushel_id, instance_id)).and_then(|s| s.contest_initiated_era)
    }

    /// Explicitly record contest initiation on a held escrow (idempotent: once recorded, later
    /// calls keep the earlier initiation era). Returns the frozen expiry-evaluation era.
    pub fn initiate_contested_exit(&mut self, bushel_id: BushelId, instance_id: InstanceId) -> Option<u64> {
        let now_era = self.anchor.root_era;
        let session = self.holds.get_mut(&(bushel_id, instance_id))?;
        let init_era = *session.contest_initiated_era.get_or_insert(now_era);
        Some(session.held_at_era.min(init_era).min(now_era))
    }

    pub(super) fn frozen_cell(&self, bushel_id: BushelId, instance_id: InstanceId) -> bool {
        self.anchors
            .get(&(bushel_id, instance_id))
            .is_some_and(|a| a.frozen_to.is_some())
    }

    /// Enforce `MetaState.transfer_hook` (`IssuerHook` / Token Hooks) over every non-zero delta
    /// moved by a `MixedJoint` or `CoReceipt` turn, binding exact `action_digest`, `traded_amount`,
    /// and one-shot non-replay (`H-8`, `M-8`)!
    ///
    /// A SemBus predicate discharge proves a fill condition. It carries neither an
    /// asset nor an action digest, so it cannot substitute for an issuer hook.
    /// Returns the list of dedicated `(asset, commit48)` keys to consume atomically upon acceptance.
    #[allow(clippy::too_many_arguments)]
    pub fn verify_issuer_hooks_for_action(
        &self,
        deltas: &[AssetDelta],
        expected_action_digest: &Digest50,
        expected_traded_amount: u64,
        discharges: &[crate::co_receipt::IssuerHookDischarge],
        profile: BinZkProfile,
        mode: ZkPcsMode,
    ) -> Result<Vec<(BushelId, dsig_binfield::BinDigest)>, HostError> {
        let mut checked_assets = BTreeSet::new();
        let mut used_dedicated = Vec::new();
        for d in deltas {
            if d.delta == 0 || !checked_assets.insert(d.asset) {
                continue;
            }
            let Some(hook_digest) = self.classes.get(&d.asset).and_then(|c| c.0.transfer_hook) else {
                continue;
            };
            let Some(vk) = self.issuer_hooks.get(&hook_digest) else {
                return Err(HostError::PeerDisagrees {
                    what: "issuer transfer hook book not registered on host",
                });
            };
            let matched_dedicated = discharges.iter().find(|h| {
                h.asset == d.asset
                    && h.stmt.vk_digest == hook_digest
                    && h.stmt.bus_commit48 == h.commit48
                    && &h.action_digest == expected_action_digest
                    && h.traded_amount == expected_traded_amount
            });
            if let Some(h) = matched_dedicated {
                if self.consumed_issuer_hooks.contains(&(h.asset, h.commit48)) {
                    return Err(HostError::PeerDisagrees {
                        what: "issuer transfer hook discharge already consumed (replay)",
                    });
                }
                if h.stmt.bus_schema == crate::defeasible_intent::SCHEMA_DEFEASIBLE_POLICY_V1 {
                    let win = crate::defeasible_intent::PolicyWindowInput::unpack_raw(
                        h.stmt.sem_statement.arg1,
                    );
                    if u64::from(win.fill_amount) != expected_traded_amount {
                        return Err(HostError::PeerDisagrees {
                            what: "issuer transfer hook fill_amount does not match traded_amount",
                        });
                    }
                }
                verify_semdsl_membrane_fill_with_mode(vk, &h.stmt, profile, mode, &h.proof)
                    .map_err(|_| HostError::PeerDisagrees {
                        what: "invalid issuer transfer hook SVB6 residual membrane proof",
                    })?;
                used_dedicated.push((h.asset, h.commit48));
                continue;
            }
            return Err(HostError::PeerDisagrees {
                what: "missing issuer transfer hook discharge for hook-pinned asset",
            });
        }
        Ok(used_dedicated)
    }

    /// Backwards-compatible wrapper delegating directly to [`Self::verify_issuer_hooks_for_action`]
    /// with derived canonical action digest & absolute delta amount.
    pub fn verify_issuer_hooks_for_deltas(
        &self,
        deltas: &[AssetDelta],
        discharges: &[crate::co_receipt::IssuerHookDischarge],
        profile: BinZkProfile,
        mode: ZkPcsMode,
    ) -> Result<(), HostError> {
        let mut raw = Vec::with_capacity(deltas.len() * 16);
        let mut amt = 0u64;
        for d in deltas {
            raw.extend_from_slice(&words_bytes(&[d.asset, d.delta]));
            if amt == 0 && d.delta != 0 {
                let s = d.delta as i64;
                amt = s.unsigned_abs();
            }
        }
        let action_digest = digest50(b"bushel.issuer_hook.deltas_action.v1", &[&raw]);
        self.verify_issuer_hooks_for_action(
            deltas,
            &action_digest,
            amt,
            discharges,
            profile,
            mode,
        )?;
        Ok(())
    }

    fn refused(&mut self, bushel_id: BushelId, instance_id: InstanceId, commit: Digest50, caller: PrincipalId, reason: Refusal) -> Submitted {
        let era = self.anchor.root_era;
        self.append(LogEntry::Refused(RefusalReceipt { bushel_id, instance_id, commit, caller, era, reason }))
    }

    /// Self-bound [`tab_step_on`], checked against the compiled circuit when one is attached.
    fn checked_tab_step_on(&self, self_target: Target, ctx: &AuthCtx, ts: &TabState, op: &TabOp) -> Result<StepOutcome<(TabState, Vec<AssetDelta>), TabRefusal>, HostError> {
        let outcome = tab_step_on(self_target, ctx, ts, op);
        if let Some(circuit) = &self.tab_circuit {
            let (rv, cells) = circuit.run(&op.args(ctx), &tab_image_cells(ts, &[]))?;
            let (want_rv, want_cells) = match &outcome {
                StepOutcome::Accepted((s2, ds)) => (1, tab_image_cells(s2, ds)),
                StepOutcome::Refused(_) => (0, tab_image_cells(ts, &[])),
            };
            if rv != want_rv {
                return Err(HostError::CircuitDisagrees { what: "accept word" });
            }
            if cells != want_cells {
                return Err(HostError::CircuitDisagrees { what: "cells" });
            }
        }
        Ok(outcome)
    }

    /// What an off-spine step of `call` would do on this host, without doing it: the new state,
    /// its sequence number and the receipt, or the commitment and reason of a refusal. The call
    /// is verified against the parties' own log, so no anchor root is consulted.
    #[allow(clippy::type_complexity)]
    fn offspine_check(&self, call: &SignedCall<A::Folded>) -> Result<Result<(TabState, u64, AcceptedReceipt), (Digest50, Refusal)>, HostError> {
        let (b, i) = (call.bushel_id, call.instance_id);
        let (seq, commit) = self.target(call);
        let HostOp::Tab(op) = &call.op else {
            return Err(HostError::WrongOp);
        };
        let ctx = match self.authenticate(call, seq, &OrderingDomain::LocalPeer) {
            Ok((ctx, _)) => ctx,
            Err(f) => return Ok(Err((commit, Refusal::Auth(f)))),
        };
        let Some((ts, _)) = self.tabs.get(&(b, i)).copied() else {
            return Ok(Err((commit, Refusal::Auth(AuthFailure::UnknownTarget))));
        };
        if self.frozen_cell(b, i) {
            return Ok(Err((commit, Refusal::Migration(MigrationRefusal::Frozen))));
        }
        if !self.holds.contains_key(&(b, i)) {
            return Ok(Err((commit, Refusal::OffSpine(OffSpineRefusal::NotHeld))));
        }
        if tab_needs_anchor(&ctx, &ts, op) {
            return Ok(Err((commit, Refusal::OffSpine(OffSpineRefusal::NeedsAnchor))));
        }
        match self.checked_tab_step_on((b, i), &ctx, &ts, op)? {
            StepOutcome::Refused(r) => Ok(Err((commit, Refusal::Tab(r)))),
            StepOutcome::Accepted((s2, deltas)) => {
                if !ctx.all_discharges_used((b, i)) {
                    return Ok(Err((commit, Refusal::Auth(AuthFailure::UnusedOrForeignDischarge))));
                }
                let receipt = AcceptedReceipt {
                    bushel_id: b,
                    instance_id: i,
                    nullifier: commit,
                    next_commit: tab_commit(b, i, seq + 1, &s2),
                    deltas,
                    domain: OrderingDomain::LocalPeer,
                    stale_lag_eras: None,
                };
                Ok(Ok((s2, seq + 1, receipt)))
            }
        }
    }

    /// Apply a checked off-spine step: the state, consumed discharges, the session's fold, and the journal.
    fn offspine_commit(
        &mut self,
        state: TabState,
        seq: u64,
        receipt: AcceptedReceipt,
        discharges: &[SignedDischarge],
        fill: Option<&MembraneFillStatement>,
    ) -> Submitted {
        let key = (receipt.bushel_id, receipt.instance_id);
        self.tabs.insert(key, (state, seq));
        for d in discharges {
            self.consumed_discharges.insert(d.token.key());
        }
        let entry = LogEntry::Accepted(receipt);
        if let Some(session) = self.holds.get_mut(&key) {
            session.chain = digest50(b"bushel.offspine.chain", &[&session.chain, &entry.digest()]);
            if let Some(stmt) = fill {
                session.chain = digest50(b"bushel.offspine.fill", &[&session.chain, &stmt.to_bytes()]);
            }
            if let LogEntry::Accepted(r) = &entry {
                session.deltas.extend_from_slice(&r.deltas);
            }
            session.turns += 1;
        }
        self.append(entry)
    }

    /// Check a fill of the membrane the session has pinned.
    fn check_fill(&self, key: (BushelId, InstanceId), stmt: &MembraneFillStatement, proof: &MembraneFillProof) -> Result<(), HostError> {
        let Some(pinned) = self.holds.get(&key).and_then(|s| s.membrane.as_ref()) else {
            return Err(HostError::PeerDisagrees { what: "no membrane is pinned" });
        };
        if stmt.c_membrane != pinned.c_membrane {
            return Err(HostError::PeerDisagrees { what: "membrane commitment" });
        }
        verify_membrane_fill(&pinned.vk, stmt, pinned.profile, proof).map_err(|_| { HostError::PeerDisagrees { what: "membrane fill proof"
            } })
    }

    /// Pin the residual membrane the turns of a held session may fill: its circuit and the
    /// commitment of the owner's hidden state. Returns whether the escrow is held.
    pub fn pin_membrane(&mut self, bushel_id: BushelId, instance_id: InstanceId, vk: ResidualCircuitVk, c_membrane: Digest50, profile: BinZkProfile) -> bool {
        match self.holds.get_mut(&(bushel_id, instance_id)) {
            Some(session) => {
                session.membrane = Some(PinnedMembrane { vk, c_membrane, profile });
                true
            }
            None => false,
        }
    }

    /// Prove the step `call` is about to take through the compiled circuit. Call it before
    /// [`Self::offspine_propose`] and put the result in the turn.
    pub fn offspine_prove_step(&self, call: &SignedCall<A::Folded>, profile: BinZkProfile, seed: [u8; 32]) -> Result<(BinZkProfile, WordBundleStatement, WordBundleZkProof), HostError> {
        let (seq, _) = self.target(call);
        let (HostOp::Tab(op), Some(circuit), Some((ts, _))) = (&call.op, &self.tab_circuit, self.tabs.get(&(call.bushel_id, call.instance_id))) else {
            return Err(HostError::WrongOp);
        };
        let (ctx, _) = self.authenticate(call, seq, &OrderingDomain::LocalPeer).map_err(|_| HostError::WrongOp)?;
        let (_, _, stmt, proof) = circuit.prove_step_zk(&op.args(&ctx), &tab_image_cells(ts, &[]), profile, seed)?;
        Ok((profile, stmt, proof))
    }

    /// Take one step of a held escrow on this host, touching no anchor. One journal entry is
    /// appended. An accepted step also returns the [`PeerTurn`] to hand the other party.
    #[allow(clippy::type_complexity)]
    pub fn offspine_propose(
        &mut self,
        call: &SignedCall<A::Folded>,
        membrane: Option<(MembraneFillStatement, MembraneFillProof)>,
    ) -> Result<(Submitted, Option<PeerTurn<A::Folded>>), HostError>
    where
        A::Folded: Clone,
    {
        let key = (call.bushel_id, call.instance_id);
        match self.offspine_check(call)? {
            Err((commit, reason)) => Ok((self.refused(key.0, key.1, commit, call.caller, reason), None)),
            Ok((state, seq, receipt)) => {
                if let Some((stmt, proof)) = &membrane {
                    self.check_fill(key, stmt, proof)?;
                }
                let submitted = self.offspine_commit(
                    state,
                    seq,
                    receipt.clone(),
                    &call.evidence.discharges,
                    membrane.as_ref().map(|m| &m.0),
                );
                Ok((submitted, Some(PeerTurn { call: call.clone(), receipt, step_proof: None, membrane })))
            }
        }
    }

    /// Apply a turn the other party made. The call is authenticated and stepped on this host's
    /// own copy, and the receipt must be the one the turn carries; a step proof and a membrane
    /// fill, when present, must verify. If anything differs nothing changes and nothing is
    /// journaled.
    pub fn offspine_accept(&mut self, turn: &PeerTurn<A::Folded>) -> Result<Submitted, HostError> {
        let key = (turn.call.bushel_id, turn.call.instance_id);
        let Ok((state, seq, receipt)) = self.offspine_check(&turn.call)? else {
            return Err(HostError::PeerDisagrees { what: "the step is refused here" });
        };
        if receipt != turn.receipt {
            return Err(HostError::PeerDisagrees { what: "receipt" });
        }
        if let Some((profile, stmt, proof)) = &turn.step_proof {
            if *profile != self.zk_profile {
                return Err(HostError::PeerDisagrees { what: "step proof profile" });
            }
            let (HostOp::Tab(op), Some(circuit), Some((ts, _))) = (&turn.call.op, &self.tab_circuit, self.tabs.get(&key)) else {
                return Err(HostError::PeerDisagrees { what: "a step proof needs the circuit" });
            };
            let (ctx, _) = self
                .authenticate(&turn.call, seq - 1, &OrderingDomain::LocalPeer)
                .map_err(|_| HostError::PeerDisagrees { what: "call authority" })?;
            circuit
                .verify_step_zk(&op.args(&ctx), &tab_image_cells(ts, &[]), 1, &tab_image_cells(&state, &receipt.deltas), stmt, *profile, proof)
                .map_err(|_| HostError::PeerDisagrees { what: "step proof" })?;
        }
        if let Some((stmt, proof)) = &turn.membrane {
            self.check_fill(key, stmt, proof)?;
        }
        Ok(self.offspine_commit(
            state,
            seq,
            receipt,
            &turn.call.evidence.discharges,
            turn.membrane.as_ref().map(|m| &m.0),
        ))
    }

    /// Canonical full acceptance path for a 2-party [`crate::co_receipt::AssembledCoReceipt`]
    /// (`H-1`, `H-2`, `H-8`, `F-2`):
    /// 1. Enforces mortal expiry, unfrozen cell, exact `zk_profile`, and persistent non-replay of
    ///    BOTH real input commitments (`pre_commit_a`, `pre_commit_b`) in `consumed_co_receipt_nullifiers`;
    /// 2. Calls the FULL [`crate::co_receipt::verify_assembled_co_receipt_with_circuits`] verifier
    ///    checking leg proofs, residual membrane, exact delta cancellation, AND the `conservation_k4`
    ///    proof against `(pinned_tct_root, era_idx, current_era, native_asset, expected_fee)`;
    /// 3. Verifies action-bound & amount-bound `IssuerHookDischarge` proofs (with one-shot replay
    ///    tracking) and enforces `MetaState.min_conservation_grade`;
    /// 4. Atomically applies optional `CapHandoff`, consumes both input commitments + used hooks,
    ///    and journals the accepted receipt.
    #[allow(clippy::too_many_arguments)]
    pub fn accept_co_receipt_with_anchor(
        &mut self,
        assembled: &crate::co_receipt::AssembledCoReceipt,
        pinned_tct_root: &Digest50,
        era_idx: u8,
        native_asset: u64,
        expected_fee: u64,
    ) -> Result<Submitted, HostError> {
        let co = &assembled.co_receipt;
        let fill = &assembled.fill;
        if let Some(exp) = co.expiry_era {
            if self.anchor.root_era > exp {
                return Err(HostError::PeerDisagrees { what: "co-receipt expired" });
            }
        }
        if self.frozen_cell(co.bushel_id, co.instance_id) {
            return Err(HostError::PeerDisagrees { what: "cell frozen" });
        }
        if co.profile != self.zk_profile {
            return Err(HostError::PeerDisagrees { what: "co-receipt proof profile" });
        }
        if co.pre_commit_a == fill.pre_commit_b
            || self.consumed_co_receipt_nullifiers.contains(&co.pre_commit_a)
            || self.consumed_co_receipt_nullifiers.contains(&fill.pre_commit_b)
        {
            return Err(HostError::PeerDisagrees { what: "co-receipt input commitment already consumed (replay)" });
        }
        let leg_a_circuit = self.resolve_bushel_leg_circuit(co.bushel_id, &co.leg_a_vk)?;
        let leg_b_circuit = self.resolve_bushel_leg_circuit(co.bushel_id, &fill.leg_b_vk)?;
        let nfs = assembled.nfs();
        let cms = assembled.cms();
        let (_traded_asset, traded_amount) =
            crate::co_receipt::verify_assembled_co_receipt_with_circuits(
                assembled,
                leg_a_circuit,
                leg_b_circuit,
                pinned_tct_root,
                era_idx,
                self.anchor.root_era,
                native_asset,
                expected_fee,
                &nfs,
                &cms,
            )
            .map_err(|_| HostError::PeerDisagrees {
                what: "co-receipt leg, membrane, conservation proof, anchor, or fee invalid",
            })?;

        let mut all_deltas = Vec::with_capacity(co.delta_a.len() + fill.delta_b.len());
        all_deltas.extend_from_slice(&co.delta_a);
        all_deltas.extend_from_slice(&fill.delta_b);
        let action_digest = crate::co_receipt::co_receipt_action_digest(co, fill);
        let used_hooks = self.verify_issuer_hooks_for_action(
            &all_deltas,
            &action_digest,
            traded_amount,
            &fill.issuer_hook_discharges,
            co.profile,
            co.mode,
        )?;

        // Pre-validate optional CapHandoff before mutating any state or journal (all-or-nothing atomicity).
        if let Some(handoff) = &co.cap_handoff {
            if handoff.child.holder != fill.owner_b {
                return Err(HostError::PeerDisagrees { what: "cap handoff recipient mismatch" });
            }
            let turn = handoff.as_cap_turn();
            if !self.verify_tag(co.owner_a, &cap_turn_message(co.owner_a, handoff.cap_turn_seq, &turn), &handoff.cap_turn_tag) {
                return Err(HostError::PeerDisagrees { what: "cap handoff turn tag" });
            }
            if self.cap_turn_seq(co.owner_a) != handoff.cap_turn_seq {
                return Err(HostError::PeerDisagrees { what: "cap handoff sequence" });
            }
            self.caps
                .check_delegate_slot(co.owner_a, handoff.cap_slot, handoff.via_slot, &handoff.child, handoff.dst_slot)
                .map_err(|_| HostError::PeerDisagrees { what: "cap handoff delegation refused" })?;
        }

        // Atomically apply & journal the capability slot introduction alongside the payment receipt.
        if let Some(handoff) = &co.cap_handoff {
            let turn = handoff.as_cap_turn();
            self.cap_turn_logged(co.owner_a, handoff.cap_turn_seq, &turn, &handoff.cap_turn_tag)
                .map_err(|_| HostError::PeerDisagrees { what: "cap handoff apply failed" })?;
        }
        self.consumed_co_receipt_nullifiers.insert(co.pre_commit_a);
        self.consumed_co_receipt_nullifiers.insert(fill.pre_commit_b);
        for hk in used_hooks {
            self.consumed_issuer_hooks.insert(hk);
        }

        let receipt = AcceptedReceipt {
            bushel_id: co.bushel_id,
            instance_id: co.instance_id,
            nullifier: co.pre_commit_a,
            next_commit: co.post_commit_a,
            deltas: net_deltas(&all_deltas),
            domain: self.home,
            stale_lag_eras: None,
        };
        Ok(self.append(LogEntry::Accepted(receipt)))
    }

    /// Verify and journal against the host's configured anchor. With no pin, only
    /// the era index is local. The receipt supplies its root, native asset and fee.
    /// For independent settlement use [`Self::with_co_receipt_anchor`] or pass
    /// trusted inputs to [`Self::accept_co_receipt_with_anchor`].
    pub fn accept_co_receipt(
        &mut self,
        assembled: &crate::co_receipt::AssembledCoReceipt,
    ) -> Result<Submitted, HostError> {
        let (tct_root, era_idx, native_asset, expected_fee) = match self.co_receipt_anchor {
            Some(pin) => (pin.tct_root, pin.era_idx, pin.native_asset, pin.expected_fee),
            None => (
                assembled.conservation.anchor_tct_root,
                self.co_receipt_era_idx,
                assembled.conservation.native_asset,
                assembled.conservation.fee,
            ),
        };
        self.accept_co_receipt_with_anchor(assembled, &tct_root, era_idx, native_asset, expected_fee)
    }

    /// Open instance `instance_id` of class `bushel_id` at state commitment `genesis`: the
    /// pre-state its first [`ClassTurn`] must prove from. Enforces single typed cell namespace (`H-11`).
    pub fn open_class_instance(
        &mut self,
        bushel_id: BushelId,
        instance_id: InstanceId,
        genesis: Digest50,
    ) -> Result<(), ClassTurnRefusal> {
        if !self.classes.contains_key(&bushel_id) {
            return Err(ClassTurnRefusal::UnknownClass);
        }
        if self.frozen_cell(bushel_id, instance_id) {
            return Err(ClassTurnRefusal::Frozen);
        }
        if self.cell_occupied(bushel_id, instance_id) {
            return Err(ClassTurnRefusal::Replayed);
        }
        if !self.genesis_admits(bushel_id, instance_id, None, &genesis) {
            return Err(ClassTurnRefusal::GenesisMismatch);
        }
        let cell_dom = self
            .classes
            .get(&bushel_id)
            .and_then(|c| c.0.default_domain)
            .unwrap_or(self.home);
        match self.class_instances.entry((bushel_id, instance_id)) {
            std::collections::btree_map::Entry::Occupied(_) => Err(ClassTurnRefusal::Replayed),
            std::collections::btree_map::Entry::Vacant(slot) => {
                slot.insert(genesis);
                self.anchors
                    .entry((bushel_id, instance_id))
                    .or_insert(AnchorSlot { domain: cell_dom, epoch: 0, frozen_to: None });
                Ok(())
            }
        }
    }

    /// The recorded state commitment of an opened class instance.
    pub fn class_instance_state(&self, bushel_id: BushelId, instance_id: InstanceId) -> Option<&Digest50> {
        self.class_instances.get(&(bushel_id, instance_id))
    }

    /// Register the method table of a floor. It serves every class whose `floor_spec` is its
    /// digest: exits proved under it stay admitted whatever the class upgrades to. Floor tables
    /// are keyed by their digest and never removed: the host has no call that drops one.
    pub fn register_floor_table(&mut self, table: Vec<MethodEntry>) -> Digest50 {
        let d = table_digest(&table);
        self.floor_tables.entry(d).or_insert(table);
        d
    }

    /// The registered floor table with digest `floor_spec`.
    pub fn floor_table(&self, floor_spec: &Digest50) -> Option<&[MethodEntry]> {
        self.floor_tables.get(floor_spec).map(Vec::as_slice)
    }

    /// A unilateral exit under the floor that does not depend on what the host holds
    /// (`unilateral_floor_exit_survives_any_upgrade`). The exiting user carries the floor's
    /// method table and the exit circuit's `SLBC` bytes with the turn. The host admits them only
    /// when the turn is proved under the class's `floor_spec`, the table hashes to that
    /// `floor_spec`, the named method is in it with [`EXIT_METHOD_BIT`] set, and the bytes load
    /// to exactly the circuit the method names. Every other check of
    /// [`Self::accept_class_turn`] applies unchanged. Once the turn is accepted the table and
    /// circuit are kept (content-addressed, never removed), so later exits need not carry them.
    pub fn submit_floor_exit_with_witness_circuit(
        &mut self,
        turn: &ClassTurn,
        floor_table: Vec<MethodEntry>,
        floor_circuit_slbc: &[u8],
    ) -> Result<Submitted, ClassTurnRefusal> {
        let circuit =
            LoadedSlabCircuit::from_slbc_bytes(floor_circuit_slbc).map_err(|_| ClassTurnRefusal::SuppliedCircuitMismatch)?;
        self.verify_and_journal_class_turn(turn, Some((floor_table, circuit)))
    }

    /// Verify and journal a [`ClassTurn`] (`admitsTurnVk`). The turn names the table it is
    /// proved under: the class's current table admits any of its methods; the class's floor
    /// table, registered with [`Self::register_floor_table`], admits its exit methods
    /// ([`EXIT_METHOD_BIT`]) and nothing else. The circuit is the host's own copy, the proof is
    /// bound to the instance, table, circuit and commitments, and a nullifier is consumed once.
    ///
    /// The proof is checked at the host's profile and backend, never the turn's. Its public words
    /// end in the instance's state before and after ([`CLASS_TURN_STATE_WORDS`]): the pre-state
    /// must be the one the host records for the instance, the post-state must be `next_commit`,
    /// and it becomes the instance's recorded state.
    pub fn accept_class_turn(&mut self, turn: &ClassTurn) -> Result<Submitted, ClassTurnRefusal> {
        self.verify_and_journal_class_turn(turn, None)
    }

    /// [`Self::accept_class_turn`], with the floor table and exit circuit taken from `supplied`
    /// instead of the host's registries when the user carries them
    /// ([`Self::submit_floor_exit_with_witness_circuit`]).
    fn verify_and_journal_class_turn(
        &mut self,
        turn: &ClassTurn,
        supplied: Option<(Vec<MethodEntry>, LoadedSlabCircuit)>,
    ) -> Result<Submitted, ClassTurnRefusal> {
        let Some((ms, _)) = self.classes.get(&turn.bushel_id) else {
            return Err(ClassTurnRefusal::UnknownClass);
        };
        if self.frozen_cell(turn.bushel_id, turn.instance_id) {
            return Err(ClassTurnRefusal::Frozen);
        }
        let floor_spec = ms.floor_spec;
        let table: &[MethodEntry] = match &supplied {
            Some((floor_table, _)) => {
                if turn.under_vk != floor_spec || table_digest(floor_table) != floor_spec {
                    return Err(ClassTurnRefusal::TableNotAdmitted);
                }
                floor_table
            }
            None if turn.under_vk == ms.vk => &ms.method_table,
            None if turn.under_vk == floor_spec =>
                self.floor_tables.get(&floor_spec).ok_or(ClassTurnRefusal::TableNotAdmitted)?,
            None => return Err(ClassTurnRefusal::TableNotAdmitted),
        };
        let entry = table
            .iter()
            .find(|m| m.circuit == turn.method_circuit)
            .ok_or(ClassTurnRefusal::MethodNotInTable)?;
        let is_exit = entry.selector & EXIT_METHOD_BIT != 0;
        // Carried code serves exits only, even when the floor is also the current table.
        if supplied.is_some() && !is_exit {
            return Err(ClassTurnRefusal::FloorAdmitsExitsOnly);
        }
        if !admits_turn_vk(ms, is_exit, &turn.under_vk) {
            return Err(ClassTurnRefusal::FloorAdmitsExitsOnly);
        }
        let circuit = match &supplied {
            Some((_, c)) if c.digest50() == &turn.method_circuit => c,
            Some(_) => return Err(ClassTurnRefusal::SuppliedCircuitMismatch),
            None => match self.method_circuits.get(&turn.method_circuit) {
                Some(c) => c,
                None => match pinned_salted_cell_op_circuit() {
                    Ok(c) if c.digest50() == &turn.method_circuit => c,
                    _ => return Err(ClassTurnRefusal::CircuitWithheld),
                },
            },
        };
        if self.class_turn_nullifiers.contains(&turn.nullifier) {
            return Err(ClassTurnRefusal::Replayed);
        }
        if turn.profile != self.zk_profile {
            return Err(ClassTurnRefusal::ProfileMismatch);
        }
        if turn.mode != self.zk_pcs_mode {
            return Err(ClassTurnRefusal::ModeMismatch);
        }
        let key = (turn.bushel_id, turn.instance_id);
        let recorded = *self.class_instances.get(&key).ok_or(ClassTurnRefusal::UnknownInstance)?;
        let (pre, post) = class_turn_states(&turn.pub_io).ok_or(ClassTurnRefusal::StateNotBound)?;
        if pre != recorded || post != turn.next_commit {
            return Err(ClassTurnRefusal::StateNotBound);
        }
        let ctx = class_turn_context(turn.bushel_id, turn.instance_id, &turn.under_vk, &turn.method_circuit, &turn.nullifier, &turn.next_commit);
        if verify_slab_circuit(circuit, &turn.pub_io, &ctx, self.zk_profile, self.zk_pcs_mode, &turn.proof).is_err() {
            return Err(ClassTurnRefusal::BadProof);
        }
        self.class_turn_nullifiers.insert(turn.nullifier);
        self.class_instances.insert(key, post);
        if let Some((floor_table, circuit)) = supplied {
            self.floor_tables.entry(floor_spec).or_insert(floor_table);
            self.method_circuits.entry(*circuit.digest50()).or_insert(circuit);
        }
        let receipt = AcceptedReceipt {
            bushel_id: turn.bushel_id,
            instance_id: turn.instance_id,
            nullifier: turn.nullifier,
            next_commit: turn.next_commit,
            deltas: Vec::new(),
            domain: self.home,
            stale_lag_eras: None,
        };
        Ok(self.append(LogEntry::Accepted(receipt)))
    }

    /// Canonical full acceptance path for a `k`-party [`crate::co_receipt::BatchCoReceipt`]
    /// (`H-1`, `H-2`, `H-8`, `F-2`):
    /// verifies expiry, unfrozen cells, profile, persistent non-replay of EVERY real input
    /// commitment (`pre_commit_a`, `pre_commit_b`), full [`crate::co_receipt::verify_batch_co_receipt_with`]
    /// (including `permuted_conservation_k4`, `pinned_tct_root`, `era_idx`, `native_asset`, and
    /// `expected_fee`), action-bound issuer hooks, and dark-auction non-replay!
    #[allow(clippy::too_many_arguments)]
    pub fn accept_batch_co_receipt_with_anchor(
        &mut self,
        batch: &crate::co_receipt::BatchCoReceipt,
        pinned_tct_root: &Digest50,
        era_idx: u8,
        native_asset: u64,
        expected_fee: u64,
    ) -> Result<Submitted, HostError> {
        if let Some(exp) = batch.expiry_era() {
            if self.anchor.root_era > exp {
                return Err(HostError::PeerDisagrees { what: "batch co-receipt expired" });
            }
        }
        if batch.edges.is_empty() {
            return Err(HostError::PeerDisagrees { what: "empty batch" });
        }
        if batch.edges.iter().any(|e| self.frozen_cell(e.co_receipt.bushel_id, e.co_receipt.instance_id)) {
            return Err(HostError::PeerDisagrees { what: "cell frozen" });
        }
        if batch.edges.iter().any(|e| e.co_receipt.profile != self.zk_profile) {
            return Err(HostError::PeerDisagrees { what: "batch co-receipt proof profile" });
        }
        // Check EVERY real half-turn input commitment is distinct and unconsumed (`H-2`)!
        let mut batch_inputs = BTreeSet::new();
        for e in &batch.edges {
            for nf in [e.co_receipt.pre_commit_a, e.fill.pre_commit_b] {
                if self.consumed_co_receipt_nullifiers.contains(&nf) || !batch_inputs.insert(nf) {
                    return Err(HostError::PeerDisagrees {
                        what: "batch co-receipt input commitment already consumed or duplicated (replay)",
                    });
                }
            }
        }
        let nfs = batch.nfs();
        let cms = batch.cms();
        let trades = crate::co_receipt::verify_batch_co_receipt_with(
            batch,
            |b, vk| {
                self.resolve_bushel_leg_circuit(b, vk).map_err(|_| {
                    crate::co_receipt::CoReceiptError::InvalidWitness("batch leg vk not resolvable on host")
                })
            },
            pinned_tct_root,
            era_idx,
            self.anchor.root_era,
            native_asset,
            expected_fee,
            &nfs,
            &cms,
        )
        .map_err(|_| HostError::PeerDisagrees {
            what: "batch co-receipt proof, clearing, conservation, anchor, or fee invalid",
        })?;
        let mut used_hooks = BTreeSet::new();
        for (e, &(_asset, traded_amount)) in batch.edges.iter().zip(&trades) {
            let mut edge_deltas = e.co_receipt.delta_a.clone();
            edge_deltas.extend_from_slice(&e.fill.delta_b);
            let action_digest = crate::co_receipt::co_receipt_action_digest(&e.co_receipt, &e.fill);
            let hooks = self.verify_issuer_hooks_for_action(
                &edge_deltas,
                &action_digest,
                traded_amount,
                &e.fill.issuer_hook_discharges,
                e.co_receipt.profile,
                e.co_receipt.mode,
            )?;
            if hooks.into_iter().any(|key| !used_hooks.insert(key)) {
                return Err(HostError::PeerDisagrees { what: "issuer transfer hook reused within batch" });
            }
        }
        let dark = batch
            .verify_dark_fba()
            .map_err(|_| HostError::PeerDisagrees { what: "dark auction settlement" })?;
        if let Some(settled) = &dark {
            if settled.slots.iter().any(|slot| self.dark_settled_slots.contains(&(settled.auction_id, *slot))) {
                return Err(HostError::PeerDisagrees { what: "dark auction fill already settled" });
            }
        }
        if let Some(settled) = dark {
            self.dark_settled_slots.extend(settled.slots.iter().map(|slot| (settled.auction_id, *slot)));
        }
        self.consumed_co_receipt_nullifiers.extend(batch_inputs);
        for hk in used_hooks {
            self.consumed_issuer_hooks.insert(hk);
        }
        let mut last = None;
        for e in &batch.edges {
            let co = &e.co_receipt;
            let mut combined = co.delta_a.clone();
            combined.extend_from_slice(&e.fill.delta_b);
            let receipt = AcceptedReceipt {
                bushel_id: co.bushel_id,
                instance_id: co.instance_id,
                nullifier: co.pre_commit_a,
                next_commit: co.post_commit_a,
                deltas: net_deltas(&combined),
                domain: self.home,
                stale_lag_eras: None,
            };
            last = Some(self.append(LogEntry::Accepted(receipt)));
        }
        last.ok_or(HostError::PeerDisagrees { what: "empty batch" })
    }

    /// Verify and journal against the host's configured anchor. With no pin, only
    /// the era index is local. The receipt supplies its root, native asset and fee.
    /// For independent settlement use [`Self::with_co_receipt_anchor`] or pass
    /// trusted inputs to [`Self::accept_batch_co_receipt_with_anchor`].
    pub fn accept_batch_co_receipt(
        &mut self,
        batch: &crate::co_receipt::BatchCoReceipt,
    ) -> Result<Submitted, HostError> {
        let (tct_root, era_idx, native_asset, expected_fee) = match self.co_receipt_anchor {
            Some(pin) => (pin.tct_root, pin.era_idx, pin.native_asset, pin.expected_fee),
            None => (
                batch.conservation.anchor_tct_root,
                self.co_receipt_era_idx,
                batch.conservation.target[0],
                batch.conservation.target[2],
            ),
        };
        self.accept_batch_co_receipt_with_anchor(batch, &tct_root, era_idx, native_asset, expected_fee)
    }

    /// The settlement of the session this host has seen on a held escrow.
    pub fn fold_settlement(&self, bushel_id: BushelId, instance_id: InstanceId) -> Option<Settlement> {
        let session = self.holds.get(&(bushel_id, instance_id))?;
        let (state, seq) = self.tabs.get(&(bushel_id, instance_id))?;
        Some(Settlement {
            bushel_id,
            instance_id,
            nullifier: session.base_commit,
            next_commit: tab_commit(bushel_id, instance_id, *seq, state),
            base_seq: session.base_seq,
            turns: session.turns,
            final_state: *state,
            deltas: net_deltas(&session.deltas),
            chain: session.chain,
        })
    }

    /// Apply a settlement both parties signed, and release the hold. One journal entry is
    /// appended, accepted or refused; the caller of a refusal is the first signer.
    ///
    /// On a host still at the commitment the session started from (the anchor), the final state
    /// is installed after checking that it is the state the settlement commits to and that it
    /// keeps the escrow's invariant: the fixed fields are unchanged, the escrow is open, the
    /// expiry and the amount settled did not move back, the amount settled is within the budget,
    /// and the deltas pay out exactly the difference. The signatures are the authority for the
    /// steps in between; the invariant is checked whoever signed. On a host that took the steps
    /// itself, the settlement only releases the hold.
    pub fn settle_offspine(&mut self, s: &Settlement, cosigs: &[(PrincipalId, Vec<u8>)]) -> Submitted {
        let (b, i) = (s.bushel_id, s.instance_id);
        let commit = self.target_commit(b, i);
        let caller = cosigs.first().map_or(0, |c| c.0);
        let Some((ts, seq)) = self.tabs.get(&(b, i)).copied() else {
            return self.refused(b, i, commit, caller, Refusal::Auth(AuthFailure::UnknownTarget));
        };
        if self.frozen_cell(b, i) {
            return self.refused(b, i, commit, caller, Refusal::Migration(MigrationRefusal::Frozen));
        }
        let Some(base_commit) = self.holds.get(&(b, i)).map(|session| session.base_commit) else {
            return self.refused(b, i, commit, caller, Refusal::OffSpine(OffSpineRefusal::NotHeld));
        };
        let message = s.message();
        let unanimous = [ts.payer, ts.payee].iter().all(|p| { cosigs.iter().any(|(q, tag)| q == p && self.verify_tag(*p, &message, tag))
        });
        if !unanimous {
            return self.refused(b, i, commit, caller, Refusal::OffSpine(OffSpineRefusal::NotUnanimous));
        }
        let domain = self.cell_domain(b, i);
        let stale = match domain.judge(self.anchor.root_era, self.anchor.now_era) {
            Freshness::Fresh => None,
            Freshness::Stale { lag_eras } => Some(lag_eras),
            Freshness::Expired => { return self.refused(b, i, commit, caller, Refusal::Auth(AuthFailure::AnchorExpired));
            }
        };
        let f = &s.final_state;
        let installs = commit == s.nullifier;
        let ok = if installs {
            let paid = f.settled.wrapping_sub(ts.settled);
            let want = if paid == 0 { Vec::new() } else { vec![AssetDelta { asset: ts.asset, delta: 0u64.wrapping_sub(paid) }] };
            s.base_seq == seq
                && seq.checked_add(s.turns).is_some_and(|end| tab_commit(b, i, end, f) == s.next_commit)
                && (f.asset, f.budget, f.grace, f.payer, f.payee) == (ts.asset, ts.budget, ts.grace, ts.payer, ts.payee)
                && ts.closed == 0
                && f.closed == 0
                && ts.expiry <= f.expiry
                && ts.settled <= f.settled
                && f.settled <= f.budget
                && s.deltas == want
        } else {
            commit == s.next_commit && base_commit == s.nullifier && *f == ts
        };
        if !ok {
            return self.refused(b, i, commit, caller, Refusal::OffSpine(OffSpineRefusal::BrokenChain));
        }
        if installs {
            self.tabs.insert((b, i), (*f, seq + s.turns));
        }
        self.holds.remove(&(b, i));
        self.append(LogEntry::Accepted(AcceptedReceipt {
            bushel_id: b,
            instance_id: i,
            nullifier: s.nullifier,
            next_commit: s.next_commit,
            deltas: s.deltas.clone(),
            domain,
            stale_lag_eras: stale,
        }))
    }

    /// Leave a session without the other party: show the anchor the signed calls of the chain,
    /// in order, from its current sequence number. Each is authenticated and stepped here, and
    /// each must be a step that needs no anchor. All of them are applied as one journal entry,
    /// or none is. The hold stays, rebased on the new state, so a longer chain is shown by
    /// showing the rest.
    pub fn exit_contested(&mut self, calls: &[SignedCall<A::Folded>]) -> Result<Submitted, HostError> {
        let Some(first) = calls.first() else {
            return Err(HostError::WrongOp);
        };
        let (b, i) = (first.bushel_id, first.instance_id);
        if calls.iter().any(|c| (c.bushel_id, c.instance_id) != (b, i) || !matches!(c.op, HostOp::Tab(_))) {
            return Err(HostError::WrongOp);
        }
        let commit = self.target_commit(b, i);
        let caller = first.caller;
        let Some((ts0, seq0)) = self.tabs.get(&(b, i)).copied() else {
            return Ok(self.refused(b, i, commit, caller, Refusal::Auth(AuthFailure::UnknownTarget)));
        };
        if self.frozen_cell(b, i) {
            return Ok(self.refused(b, i, commit, caller, Refusal::Migration(MigrationRefusal::Frozen)));
        }
        let Some(session_snapshot) = self.holds.get(&(b, i)) else {
            return Ok(self.refused(b, i, commit, caller, Refusal::OffSpine(OffSpineRefusal::NotHeld)));
        };
        // Contested-exit clock freeze (`PanZk.Bushel.contestedExit_clockFreeze_griefRepellent`):
        // evaluate grant/companion/discharge expiry against the frozen hold/contest initiation era
        // rather than finalization era so a silent counterparty cannot stall past `expiry_era` to
        // brick an honest exit. Grants already expired before `held_at_era` are still refused.
        let freeze_era = session_snapshot
            .contest_initiated_era
            .map_or(session_snapshot.held_at_era, |c| { session_snapshot.held_at_era.min(c)
            })
            .min(self.anchor.root_era);
        let domain = self.cell_domain(b, i);
        let (mut ts, mut seq, mut deltas, mut stale) = (ts0, seq0, Vec::new(), None);
        let mut pending_discharges = BTreeSet::new();
        for call in calls {
            let ctx = match self.authenticate_at_era(call, seq, &domain, freeze_era) {
                Ok((ctx, lag)) => {
                    stale = lag;
                    ctx
                }
                Err(f) => return Ok(self.refused(b, i, commit, caller, Refusal::Auth(f))),
            };
            for d in &ctx.discharges {
                if !pending_discharges.insert(d.key()) {
                    return Ok(self.refused(b, i, commit, caller, Refusal::Auth(AuthFailure::DischargeReplayed)));
                }
            }
            let HostOp::Tab(op) = &call.op else {
                return Err(HostError::WrongOp);
            };
            if tab_needs_anchor(&ctx, &ts, op) {
                return Ok(self.refused(b, i, commit, caller, Refusal::OffSpine(OffSpineRefusal::NeedsAnchor)));
            }
            match self.checked_tab_step_on((b, i), &ctx, &ts, op)? {
                StepOutcome::Refused(r) => { return Ok(self.refused(b, i, commit, caller, Refusal::Tab(r)));
                }
                StepOutcome::Accepted((s2, ds)) => {
                    ts = s2;
                    seq += 1;
                    deltas.extend(ds);
                }
            }
        }
        let next_commit = state_commit(b, i, seq, &self.tab_commit_bytes(b, i, &ts));
        self.tabs.insert((b, i), (ts, seq));
        self.consumed_discharges.extend(pending_discharges);
        if let Some(session) = self.holds.get_mut(&(b, i)) {
            let membrane = session.membrane.take();
            let held_at_era = session.held_at_era;
            let contest_initiated_era = session.contest_initiated_era.or(Some(self.anchor.root_era));
            *session = OffSpineSession::at(seq, next_commit, held_at_era);
            session.contest_initiated_era = contest_initiated_era;
            session.membrane = membrane;
        }
        Ok(self.append(LogEntry::Accepted(AcceptedReceipt {
            bushel_id: b,
            instance_id: i,
            nullifier: commit,
            next_commit,
            deltas: net_deltas(&deltas),
            domain,
            stale_lag_eras: stale,
        })))
    }

    /// The migration epoch this host last saw of cell `(bushel_id, instance_id)`.
    pub fn anchor_epoch(&self, bushel_id: BushelId, instance_id: InstanceId) -> u64 {
        self.anchors.get(&(bushel_id, instance_id)).map_or(0, |a| a.epoch)
    }

    /// Whether this host has released cell `(bushel_id, instance_id)`.
    pub fn is_frozen(&self, bushel_id: BushelId, instance_id: InstanceId) -> bool {
        self.frozen_cell(bushel_id, instance_id)
    }

    fn cell_snapshot(&self, bushel_id: BushelId, instance_id: InstanceId) -> Option<CellSnapshot> {
        let (class, class_seq) = self.classes.get(&bushel_id)?;
        let tab = self
            .tabs
            .get(&(bushel_id, instance_id))
            .map(|&(state, seq)| (state, seq, self.holds.contains_key(&(bushel_id, instance_id))));
        let class_instance = self.class_instances.get(&(bushel_id, instance_id)).copied();
        if tab.is_none() && class_instance.is_none() && !self.agents.contains((bushel_id, instance_id)) {
            return None;
        }
        Some(CellSnapshot {
            bushel_id,
            instance_id,
            class: class.clone(),
            class_seq: *class_seq,
            tab,
            class_instance,
        })
    }

    /// The finality receipt of a cell `(bushel_id, instance_id)` this host has frozen
    /// (`AnchorWorld.finality`); `None` while the cell is live here.
    pub fn finality_receipt(&self, bushel_id: BushelId, instance_id: InstanceId) -> Option<FinalityReceipt> {
        let slot = self.anchors.get(&(bushel_id, instance_id))?;
        let target = slot.frozen_to?;
        let snapshot = self.cell_snapshot(bushel_id, instance_id)?;
        Some(FinalityReceipt {
            bushel_id,
            instance_id,
            source: slot.domain,
            target,
            commit: snapshot.commit(),
            epoch: slot.epoch,
        })
    }

    /// The state of a single cell this host has frozen, to carry to the target with the receipt.
    pub fn frozen_snapshot(&self, bushel_id: BushelId, instance_id: InstanceId) -> Option<CellSnapshot> {
        if self.frozen_cell(bushel_id, instance_id) {
            self.cell_snapshot(bushel_id, instance_id)
        } else {
            None
        }
    }

    /// Phase two of a per-cell migration (`multiCellMigStep` of `activateOnTarget`): start
    /// ordering ONLY cell `(receipt.bushel_id, receipt.instance_id)` that a source froze for this
    /// host, leaving all sibling cells on both anchors untouched!
    pub fn activate_on_target<O: FinalityOracle>(&mut self, receipt: &FinalityReceipt, snapshot: &CellSnapshot, source: &O) -> Submitted {
        let (b, i) = (receipt.bushel_id, receipt.instance_id);
        let commit = self.target_commit(b, i);
        let reason = if b == META_BUSHEL_ID || receipt.target != self.home {
            Some(MigrationRefusal::WrongTarget)
        } else if !source.finalized(receipt) {
            Some(MigrationRefusal::NoFinality)
        } else if receipt.epoch == u64::MAX || self.anchor_epoch(b, i) > receipt.epoch {
            Some(MigrationRefusal::StaleEpoch)
        } else if snapshot.tab.is_some() == snapshot.class_instance.is_some() {
            Some(MigrationRefusal::SnapshotMismatch)
        } else if self.cell_occupied(b, i)
            && (!self.frozen_cell(b, i)
                || snapshot.tab.is_some() != self.tabs.contains_key(&(b, i))
                || snapshot.class_instance.is_some() != self.class_instances.contains_key(&(b, i)))
        {
            // `H-11`: never overwrite an already LIVE cell on target host (even at epoch 0!),
            // and on returning round-trip migrations never swap Tab <-> ClassInstance kinds.
            Some(MigrationRefusal::SnapshotMismatch)
        } else if self
            .classes
            .get(&b)
            .is_some_and(|(existing, _)| existing.vk != snapshot.class.vk || existing.floor_spec != snapshot.class.floor_spec)
        {
            Some(MigrationRefusal::SnapshotMismatch)
        } else if snapshot.bushel_id != b || snapshot.instance_id != i || snapshot.commit() != receipt.commit {
            Some(MigrationRefusal::SnapshotMismatch)
        } else {
            None
        };
        if let Some(reason) = reason {
            return self.refused(b, i, commit, snapshot.class.controller, Refusal::Migration(reason));
        }
        // Bootstrap class metadata if target host hasn't seen class `b` yet (without clobbering existing class state).
        self.classes.entry(b).or_insert_with(|| (snapshot.class.clone(), snapshot.class_seq));
        if let Some((state, tab_seq, held)) = snapshot.tab {
            self.tabs.insert((b, i), (state, tab_seq));
            if held {
                self.holds.insert(
                    (b, i),
                    OffSpineSession::at(tab_seq, tab_commit(b, i, tab_seq, &state), self.anchor.root_era),
                );
            } else {
                self.holds.remove(&(b, i));
            }
        } else if let Some(ci) = snapshot.class_instance {
            self.class_instances.insert((b, i), ci);
        }
        self.anchors.insert(
            (b, i),
            AnchorSlot { domain: receipt.target, epoch: receipt.epoch + 1, frozen_to: None },
        );
        let next_commit = self.target_commit(b, i);
        self.append(LogEntry::Accepted(AcceptedReceipt {
            bushel_id: b,
            instance_id: i,
            nullifier: receipt.commit,
            next_commit,
            deltas: Vec::new(),
            domain: receipt.target,
            stale_lag_eras: None,
        }))
    }
}

// ---------------------------------------------------------------------------------------------
// Sparse objects: a compiled operation over a few cells of a tree of `2 ^ depth`
// ---------------------------------------------------------------------------------------------

/// The deepest cell tree a [`SparseMerkleObject`] commits.
pub const SPARSE_MAX_DEPTH: u32 = 40;

/// The cells `writtenCells tabSg tabProg` lists (`tab_written_cells`): `expiry`, `settled`,
/// `closed` and the two delta cells.
pub const TAB_WRITTEN_CELLS: [usize; 5] = [3, 4, 5, 8, 9];

/// `PanZk.Bushel.tabCellMap16`: where the ten cells of the escrow operation sit in an object
/// of `2 ^ 16` cells.
pub const TAB_CELL_MAP_16: [u64; TAB_NCELLS] = [5, 1000, 4097, 9000, 12345, 20000, 32768, 40000, 50001, 65535];

/// `PanZk.Bushel.tabCellMap20`: the same in an object of `2 ^ 20` cells.
pub const TAB_CELL_MAP_20: [u64; TAB_NCELLS] = [7, 65536, 100003, 262144, 300000, 524287, 524288, 700001, 999999, 1048575];

/// The leaf hash of a cell (`leaf` of `PanZk.Bushel.mroot`).
fn cell_leaf(value: u64) -> Digest50 {
    digest50(b"bushel.cell.leaf", &[&value.to_le_bytes()])
}

/// The node hash of two subtree roots (`node` of `PanZk.Bushel.mroot`).
fn cell_node(left: &Digest50, right: &Digest50) -> Digest50 {
    digest50(b"bushel.cell.node", &[left, right])
}

/// `PanZk.Bushel.mfold`: the root a cell, its word and a path determine. The path lists the
/// sibling roots from the top down. `None` when the path has the wrong length or the cell is
/// not one of the tree's.
pub fn sparse_fold(depth: u32, index: u64, value: u64, path: &[Digest50]) -> Option<Digest50> {
    if depth > SPARSE_MAX_DEPTH || path.len() != depth as usize || index >> depth != 0 {
        return None;
    }
    let mut h = cell_leaf(value);
    for (height, sibling) in path.iter().rev().enumerate() {
        h = if (index >> height) & 1 == 0 { cell_node(&h, sibling) } else { cell_node(sibling, &h) };
    }
    Some(h)
}

/// One cell opened against a root: its word and its path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SparseOpening {
    pub value: u64,
    pub path: Vec<Digest50>,
}

/// One entry of a partial update (`updateFields`): `old` opens at `index` against the running
/// root, which then advances to the root `new` and the same path determine.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SparseUpdate {
    pub index: u64,
    pub old: u64,
    pub new: u64,
    pub path: Vec<Digest50>,
}

/// What the holder of an object hands a verifier for one turn: an opening for each cell the
/// operation touches, in the order of the cell map, and an update for each cell it writes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SparseTurn {
    pub openings: Vec<SparseOpening>,
    pub updates: Vec<SparseUpdate>,
}

/// Why a verifier did not advance the root.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SparseRefusal {
    /// The cell map is not `ncells` distinct cells of the tree.
    BadCellMap,
    /// The opening of this slot of the operation does not verify against the root.
    BadOpening { slot: usize },
    /// The operation refused the call on the opened cells. The root stays.
    StepRefused,
    /// The updates are not exactly the cells the operation writes, with the words it left.
    WrongUpdates,
    /// This update does not open its old word against the running root.
    BadUpdate { entry: usize },
    /// The folded updates produced a root distinct from `SparseZkTurn::post_root`.
    PostRootMismatch,
    /// The hiding `WPRG` ZK proof, revealed arguments, or profile failed verification.
    BadZkProof,
}

/// A compiled operation over `ncells` cells (`compileBushelProg`).
pub trait CellCircuit {
    fn ncells(&self) -> usize;
    /// `writtenCells`, ascending.
    fn written_cells(&self) -> &[usize];
    /// The accept word and the output cells of the circuit on a call.
    fn run_cells(&self, args: &[u64], cells: &[u64]) -> Result<(u64, Vec<u64>), HostError>;
}

/// A compiled operation supporting hiding `ZkSlab` `WPRG` proofs over sparse cell openings,
/// keeping unrevealed arguments, `tmp` registers, and interior wires hidden from the verifier.
pub trait ZkCellCircuit: CellCircuit {
    /// Number of operation argument words.
    fn nargs(&self) -> usize;

    /// Canonical public asset deltas emitted from the `written_cells` output words.
    fn extract_deltas(&self, _written_cells_out: &[u64]) -> Vec<AssetDelta> {
        Vec::new()
    }

    /// Generate a hiding `WordBundleZkProof` bound to `context` over `(args, cells_in)`, exposing
    /// only the arguments selected by `revealed_arg_mask`, the opened input cells, the written
    /// output cells, and the accept/control ports.
    #[allow(clippy::too_many_arguments)]
    fn prove_sparse_cells_zk(
        &self,
        args: &[u64],
        revealed_arg_mask: u64,
        cells_in: &[u64],
        context: &[u8],
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<(u64, Vec<u64>, WordBundleZkProof), HostError>;

    /// Verify a hiding `WordBundleZkProof` bound to `context` without ever running the circuit
    /// in the clear or seeing unrevealed arguments or interior witness wires.
    #[allow(clippy::too_many_arguments)]
    fn verify_sparse_cells_zk(
        &self,
        revealed_args: &[u64],
        revealed_arg_mask: u64,
        cells_in: &[u64],
        written_cells_out: &[u64],
        expected_rv: u64,
        context: &[u8],
        profile: BinZkProfile,
        proof: &WordBundleZkProof,
    ) -> Result<(), HostError>;
}

impl CellCircuit for TabCircuit {
    fn ncells(&self) -> usize {
        TAB_NCELLS
    }

    fn written_cells(&self) -> &[usize] {
        &TAB_WRITTEN_CELLS
    }

    fn run_cells(&self, args: &[u64], cells: &[u64]) -> Result<(u64, Vec<u64>), HostError> {
        let args: &[u64; TAB_NARGS] = args.try_into().map_err(|_| HostError::Circuit("argument count".into()))?;
        let cells: &[u64; TAB_NCELLS] = cells.try_into().map_err(|_| HostError::Circuit("cell count".into()))?;
        let (rv, out) = self.run(args, cells)?;
        Ok((rv, out.to_vec()))
    }
}

impl ZkCellCircuit for TabCircuit {
    fn nargs(&self) -> usize {
        TAB_NARGS
    }

    fn extract_deltas(&self, written_cells_out: &[u64]) -> Vec<AssetDelta> {
        // `TAB_WRITTEN_CELLS = [3, 4, 5, 8, 9]` -> indices 3 and 4 are `dAsset` and `dDelta`.
        if written_cells_out.len() == TAB_WRITTEN_CELLS.len() && (written_cells_out[3] != 0 || written_cells_out[4] != 0) {
            vec![AssetDelta { asset: written_cells_out[3], delta: written_cells_out[4] }]
        } else {
            Vec::new()
        }
    }

    fn prove_sparse_cells_zk(
        &self,
        args: &[u64],
        revealed_arg_mask: u64,
        cells_in: &[u64],
        context: &[u8],
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<(u64, Vec<u64>, WordBundleZkProof), HostError> {
        let args: &[u64; TAB_NARGS] = args.try_into().map_err(|_| HostError::Circuit("argument count".into()))?;
        let cells_in: &[u64; TAB_NCELLS] = cells_in.try_into().map_err(|_| HostError::Circuit("cell count".into()))?;
        let sparse_bundle = self.sparse_word_bundle(revealed_arg_mask)?;
        let mut pub_inputs = Vec::with_capacity(TAB_NARGS + TAB_NCELLS + 6);
        let mut sec_inputs = Vec::with_capacity(self.nvars);
        for (i, &val) in args.iter().enumerate() {
            if (revealed_arg_mask >> i) & 1 == 1 {
                pub_inputs.push(val);
            } else {
                sec_inputs.push(val);
            }
        }
        // `tmp` scratchpad slots initialized to 0 in private inputs.
        sec_inputs.resize(sec_inputs.len() + (self.nvars - TAB_NARGS), 0);
        pub_inputs.extend_from_slice(cells_in);
        pub_inputs.extend_from_slice(&[TAB_FUEL, 1, 0, 0, 0, 0]);

        let (wit, pub_outputs) = sparse_bundle
            .evaluate(&pub_inputs, &sec_inputs)
            .map_err(|e| HostError::Circuit(format!("sparse eval: {e:?}")))?;
        let wlen = TAB_WRITTEN_CELLS.len();
        if pub_outputs.len() != wlen + 3 || pub_outputs[wlen] != 0 || pub_outputs[wlen + 1] != 1 {
            return Err(HostError::CircuitDisagrees { what: "clock or ok flag" });
        }
        let rv = pub_outputs[wlen + 2];
        let written_out = pub_outputs[..wlen].to_vec();
        let stmt = WordBundleStatement { pub_inputs, pub_outputs };
        let proof = prove_word_bundle_zk_with_context(&sparse_bundle, &stmt, &wit, context, profile, seed)
            .map_err(|e| HostError::Circuit(format!("sparse zk prove: {e:?}")))?;
        Ok((rv, written_out, proof))
    }

    fn verify_sparse_cells_zk(
        &self,
        revealed_args: &[u64],
        revealed_arg_mask: u64,
        cells_in: &[u64],
        written_cells_out: &[u64],
        expected_rv: u64,
        context: &[u8],
        profile: BinZkProfile,
        proof: &WordBundleZkProof,
    ) -> Result<(), HostError> {
        let cells_in: &[u64; TAB_NCELLS] = cells_in.try_into().map_err(|_| HostError::Circuit("cell count".into()))?;
        if (revealed_arg_mask >> TAB_NARGS) != 0
            || revealed_args.len() != revealed_arg_mask.count_ones() as usize
            || written_cells_out.len() != TAB_WRITTEN_CELLS.len()
        {
            return Err(HostError::Circuit("sparse zk statement shape mismatch".into()));
        }
        let sparse_bundle = self.sparse_word_bundle(revealed_arg_mask)?;
        let mut pub_inputs = Vec::with_capacity(revealed_args.len() + TAB_NCELLS + 6);
        pub_inputs.extend_from_slice(revealed_args);
        pub_inputs.extend_from_slice(cells_in);
        pub_inputs.extend_from_slice(&[TAB_FUEL, 1, 0, 0, 0, 0]);

        let mut pub_outputs = Vec::with_capacity(TAB_WRITTEN_CELLS.len() + 3);
        pub_outputs.extend_from_slice(written_cells_out);
        pub_outputs.extend_from_slice(&[0, 1, expected_rv]);

        let stmt = WordBundleStatement { pub_inputs, pub_outputs };
        verify_word_bundle_zk_with_context(&sparse_bundle, &stmt, context, profile, proof)
            .map_err(|e| HostError::Circuit(format!("sparse zk verify: {e:?}")))
    }
}

/// Canonical transcript binding bytes for a ZK-verified sparse Merkle turn: commits to `depth`,
/// `cell_map`, `pre_root`, `post_root`, public `deltas`, and `revealed_arg_mask` before round-0
/// challenges so proofs cannot be transplanted across objects, depths, or delta statements.
pub fn sparse_zk_context(
    depth: u32,
    cell_map: &[u64],
    pre_root: &Digest50,
    post_root: &Digest50,
    deltas: &[AssetDelta],
    revealed_arg_mask: u64,
) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(b"bushel.sparse.zk.v1");
    out.extend_from_slice(&depth.to_le_bytes());
    out.extend_from_slice(&(cell_map.len() as u64).to_le_bytes());
    out.extend_from_slice(&words_bytes(cell_map));
    out.extend_from_slice(pre_root);
    out.extend_from_slice(post_root);
    out.extend_from_slice(&deltas_bytes(deltas));
    out.extend_from_slice(&revealed_arg_mask.to_le_bytes());
    out
}

/// A ZK-verified sparse Merkle turn (`PanZk.Bushel.sparseVerifyZk` + `SparseZkWitness`):
/// opens the touched cells against `pre_root`, provides updates for `written_cells` advancing to
/// `post_root`, exposes only `revealed_args` selected by `revealed_arg_mask` (keeping unrevealed
/// arguments, `tmp` registers, and interior circuit wires private), and carries a hiding `ZkSlab`
/// [`WordBundleZkProof`] over the compiled `WPRG` [`WordSystem`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SparseZkTurn {
    pub openings: Vec<SparseOpening>,
    pub updates: Vec<SparseUpdate>,
    pub post_root: Digest50,
    pub revealed_arg_mask: u64,
    pub revealed_args: Vec<u64>,
    pub deltas: Vec<AssetDelta>,
    pub profile: BinZkProfile,
    pub proof: WordBundleZkProof,
}

/// `SparseBushelOp.hLen`, `hLt`, `hNodup`: `ncells` distinct cells of a tree of `2 ^ depth`.
fn cell_map_ok(ncells: usize, depth: u32, cell_map: &[u64]) -> bool {
    if depth > SPARSE_MAX_DEPTH || cell_map.len() != ncells {
        return false;
    }
    let mut sorted = cell_map.to_vec();
    sorted.sort_unstable();
    sorted.windows(2).all(|w| w[0] != w[1]) && cell_map.iter().all(|&k| k >> depth == 0)
}

fn checked_written_cells(written: &[usize], count: usize) -> Result<&[usize], HostError> {
    if written.iter().any(|&slot| slot >= count) {
        return Err(HostError::CircuitDisagrees { what: "cell count" });
    }
    Ok(written)
}

/// The state of an object of `2 ^ depth` word cells, committed by the Merkle root of
/// `PanZk.Bushel.mroot` under `TurboSHAKE256`. Cells never written are zero and cost nothing:
/// the object stores one root for each subtree that is not all zero.
#[derive(Clone, Debug)]
pub struct SparseMerkleObject {
    depth: u32,
    cells: BTreeMap<u64, u64>,
    /// The roots of the subtrees that were written, by height above the cells and position.
    nodes: BTreeMap<(u32, u64), Digest50>,
    /// `zero[h]`: the root of a subtree of height `h` whose cells are all zero.
    zero: Vec<Digest50>,
}

impl SparseMerkleObject {
    /// An object whose cells are all zero. `None` past [`SPARSE_MAX_DEPTH`].
    pub fn new(depth: u32) -> Option<Self> {
        if depth > SPARSE_MAX_DEPTH {
            return None;
        }
        let mut zero = vec![cell_leaf(0)];
        for h in 0..depth as usize {
            let z = cell_node(&zero[h], &zero[h]);
            zero.push(z);
        }
        Some(Self { depth, cells: BTreeMap::new(), nodes: BTreeMap::new(), zero })
    }

    pub fn depth(&self) -> u32 {
        self.depth
    }

    /// The word of a cell.
    pub fn get(&self, index: u64) -> u64 {
        self.cells.get(&index).copied().unwrap_or(0)
    }

    fn node(&self, height: u32, pos: u64) -> Digest50 {
        self.nodes.get(&(height, pos)).copied().unwrap_or(self.zero[height as usize])
    }

    /// The commitment of the object (`mroot`).
    pub fn root(&self) -> Digest50 {
        self.node(self.depth, 0)
    }

    /// Write one cell (`upd`), rehashing its path only. `false` for a cell the tree lacks.
    pub fn set(&mut self, index: u64, value: u64) -> bool {
        if index >> self.depth != 0 {
            return false;
        }
        if value == 0 {
            self.cells.remove(&index);
        } else {
            self.cells.insert(index, value);
        }
        self.nodes.insert((0, index), cell_leaf(value));
        for height in 0..self.depth {
            let pos = index >> (height + 1);
            let h = cell_node(&self.node(height, 2 * pos), &self.node(height, 2 * pos + 1));
            self.nodes.insert((height + 1, pos), h);
        }
        true
    }

    /// The opening of a cell (`mpath`): the sibling roots, from the top down.
    pub fn path(&self, index: u64) -> Option<Vec<Digest50>> {
        if index >> self.depth != 0 {
            return None;
        }
        Some((0..self.depth).rev().map(|height| self.node(height, (index >> height) ^ 1)).collect())
    }

    /// A cell's word with its path.
    pub fn open(&self, index: u64) -> Option<SparseOpening> {
        Some(SparseOpening { value: self.get(index), path: self.path(index)? })
    }

    /// The holder's side of a turn (`openCells`, `sparseEntries`): open the cells of
    /// `cell_map`, run `circuit` on their words and, when it accepts, write the cells it can
    /// write, each with its path against the object as the earlier writes left it. A refused
    /// call returns its openings and no update. `None` when `cell_map` is not `ncells` distinct
    /// cells of this object.
    pub fn execute_turn<C: CellCircuit>(&mut self, circuit: &C, cell_map: &[u64], args: &[u64]) -> Result<Option<SparseTurn>, HostError> {
        if !cell_map_ok(circuit.ncells(), self.depth, cell_map) {
            return Ok(None);
        }
        let openings: Vec<SparseOpening> = cell_map.iter().filter_map(|&k| self.open(k)).collect();
        let cells: Vec<u64> = openings.iter().map(|o| o.value).collect();
        let (rv, out) = circuit.run_cells(args, &cells)?;
        let written = checked_written_cells(circuit.written_cells(), cell_map.len())?;
        if out.len() != cell_map.len() {
            return Err(HostError::CircuitDisagrees { what: "cell count" });
        }
        let mut updates = Vec::new();
        if rv == 1 {
            for &j in written {
                let index = cell_map[j];
                let (old, path) = (self.get(index), self.path(index).unwrap_or_default());
                self.set(index, out[j]);
                updates.push(SparseUpdate { index, old, new: out[j], path });
            }
        }
        Ok(Some(SparseTurn { openings, updates }))
    }

    /// Holder's side of a ZK-verified sparse turn: opens `cell_map`, computes the updates and
    /// `post_root`, and produces a hiding [`WordBundleZkProof`] binding `(depth, cell_map,
    /// pre_root, post_root, deltas, revealed_arg_mask)` while keeping unrevealed arguments and
    /// interior witness wires private. Refused calls leave the object untouched.
    #[allow(clippy::too_many_arguments)]
    pub fn execute_turn_zk<C: ZkCellCircuit>(
        &mut self,
        circuit: &C,
        cell_map: &[u64],
        args: &[u64],
        revealed_arg_mask: u64,
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<Result<SparseZkTurn, SparseRefusal>, HostError> {
        if !cell_map_ok(circuit.ncells(), self.depth, cell_map) {
            return Ok(Err(SparseRefusal::BadCellMap));
        }
        if args.len() != circuit.nargs() || (circuit.nargs() < 64 && (revealed_arg_mask >> circuit.nargs()) != 0) {
            return Ok(Err(SparseRefusal::BadZkProof));
        }
        let pre_root = self.root();
        let openings: Vec<SparseOpening> = cell_map.iter().filter_map(|&k| self.open(k)).collect();
        let cells_in: Vec<u64> = openings.iter().map(|o| o.value).collect();
        let (rv, out) = circuit.run_cells(args, &cells_in)?;
        let written = checked_written_cells(circuit.written_cells(), cell_map.len())?;
        if out.len() != cell_map.len() {
            return Err(HostError::CircuitDisagrees { what: "cell count" });
        }
        if rv != 1 {
            return Ok(Err(SparseRefusal::StepRefused));
        }
        // Apply updates on a staged copy first so any proving error leaves `self` untouched.
        let mut staged = self.clone();
        let mut updates = Vec::with_capacity(written.len());
        let mut written_out = Vec::with_capacity(written.len());
        for &j in written {
            let index = cell_map[j];
            let (old, path) = (staged.get(index), staged.path(index).unwrap_or_default());
            staged.set(index, out[j]);
            updates.push(SparseUpdate { index, old, new: out[j], path });
            written_out.push(out[j]);
        }
        let post_root = staged.root();
        let deltas = circuit.extract_deltas(&written_out);
        let context = sparse_zk_context(self.depth, cell_map, &pre_root, &post_root, &deltas, revealed_arg_mask);
        let (zk_rv, zk_written, proof) =
            circuit.prove_sparse_cells_zk(args, revealed_arg_mask, &cells_in, &context, profile, seed)?;
        if zk_rv != 1 || zk_written != written_out {
            return Err(HostError::CircuitDisagrees { what: "sparse zk witness" });
        }
        let revealed_args: Vec<u64> = args
            .iter()
            .enumerate()
            .filter(|&(i, _)| (revealed_arg_mask >> i) & 1 == 1)
            .map(|(_, &v)| v)
            .collect();
        *self = staged;
        Ok(Ok(SparseZkTurn {
            openings,
            updates,
            post_root,
            revealed_arg_mask,
            revealed_args,
            deltas,
            profile,
            proof,
        }))
    }
}

/// The ZK verifier of a sparse turn (`PanZk.Bushel.sparseVerifyZk` + `sparseBushelOp_zk_turn_sound`).
///
/// Unlike [`apply_sparse_merkle_turn`], this verifier **never calls `CellCircuit::run_cells`** and
/// never sees unrevealed arguments or interior circuit wires. It folds the `O(k · depth)` Merkle
/// openings and updates from `pre_root` to `post_root`, checks the written cell indices and public
/// deltas, and verifies the hiding `WordBundleZkProof` bound to `(depth, cell_map, pre_root,
/// post_root, deltas, expected_revealed_mask)`.
#[allow(clippy::too_many_arguments)]
pub fn apply_sparse_merkle_turn_zk<C: ZkCellCircuit>(
    circuit: &C,
    depth: u32,
    cell_map: &[u64],
    pre_root: &Digest50,
    expected_revealed_mask: u64,
    expected_revealed_args: &[u64],
    expected_profile: BinZkProfile,
    turn: &SparseZkTurn,
) -> Result<Result<Digest50, SparseRefusal>, HostError> {
    if !cell_map_ok(circuit.ncells(), depth, cell_map) || turn.openings.len() != cell_map.len() {
        return Ok(Err(SparseRefusal::BadCellMap));
    }
    if (circuit.nargs() < 64 && (expected_revealed_mask >> circuit.nargs()) != 0)
        || expected_revealed_args.len() != expected_revealed_mask.count_ones() as usize
        || turn.profile != expected_profile
        || turn.revealed_arg_mask != expected_revealed_mask
        || turn.revealed_args != expected_revealed_args
    {
        return Ok(Err(SparseRefusal::BadZkProof));
    }
    for (slot, (index, o)) in cell_map.iter().zip(&turn.openings).enumerate() {
        if sparse_fold(depth, *index, o.value, &o.path).as_ref() != Some(pre_root) {
            return Ok(Err(SparseRefusal::BadOpening { slot }));
        }
    }
    let written = checked_written_cells(circuit.written_cells(), cell_map.len())?;
    if turn.updates.len() != written.len()
        || written.iter().zip(&turn.updates).any(|(&j, u)| u.index != cell_map[j])
    {
        return Ok(Err(SparseRefusal::WrongUpdates));
    }
    let written_out: Vec<u64> = turn.updates.iter().map(|u| u.new).collect();
    if turn.deltas != circuit.extract_deltas(&written_out) {
        return Ok(Err(SparseRefusal::WrongUpdates));
    }
    let mut root = *pre_root;
    for (entry, u) in turn.updates.iter().enumerate() {
        if sparse_fold(depth, u.index, u.old, &u.path) != Some(root) {
            return Ok(Err(SparseRefusal::BadUpdate { entry }));
        }
        match sparse_fold(depth, u.index, u.new, &u.path) {
            Some(next) => root = next,
            None => return Ok(Err(SparseRefusal::BadUpdate { entry })),
        }
    }
    if root != turn.post_root {
        return Ok(Err(SparseRefusal::PostRootMismatch));
    }
    let cells_in: Vec<u64> = turn.openings.iter().map(|o| o.value).collect();
    let context = sparse_zk_context(depth, cell_map, pre_root, &root, &turn.deltas, expected_revealed_mask);
    if circuit
        .verify_sparse_cells_zk(
            expected_revealed_args,
            expected_revealed_mask,
            &cells_in,
            &written_out,
            1,
            &context,
            expected_profile,
            &turn.proof,
        )
        .is_err()
    {
        return Ok(Err(SparseRefusal::BadZkProof));
    }
    Ok(Ok(root))
}

/// The verifier of a sparse turn (`PanZk.Bushel.sparseVerify`). It holds the root of an object
/// and none of its cells. Each cell of `cell_map` is opened against `pre_root`; `circuit` runs
/// on the opened words; the updates must name exactly the cells the operation writes, with the
/// words the circuit left; the root then advances update by update. By
/// `sparseBushelOp_wprg_merkle_sound` the root returned is the root of the object with the
/// operation's result written at `cell_map` and every other cell as it was, or two inputs of
/// the hash collide. The work is one path for each opened cell and two for each written cell,
/// whatever the size of the object.
pub fn apply_sparse_merkle_turn<C: CellCircuit>(
    circuit: &C,
    depth: u32,
    cell_map: &[u64],
    pre_root: &Digest50,
    args: &[u64],
    turn: &SparseTurn,
) -> Result<Result<Digest50, SparseRefusal>, HostError> {
    if !cell_map_ok(circuit.ncells(), depth, cell_map) || turn.openings.len() != cell_map.len() {
        return Ok(Err(SparseRefusal::BadCellMap));
    }
    for (slot, (index, o)) in cell_map.iter().zip(&turn.openings).enumerate() {
        if sparse_fold(depth, *index, o.value, &o.path).as_ref() != Some(pre_root) {
            return Ok(Err(SparseRefusal::BadOpening { slot }));
        }
    }
    let cells: Vec<u64> = turn.openings.iter().map(|o| o.value).collect();
    let (rv, out) = circuit.run_cells(args, &cells)?;
    let written = checked_written_cells(circuit.written_cells(), cell_map.len())?;
    if out.len() != cell_map.len() {
        return Err(HostError::CircuitDisagrees { what: "cell count" });
    }
    if rv != 1 {
        return Ok(Err(SparseRefusal::StepRefused));
    }
    if turn.updates.len() != written.len() || written.iter().zip(&turn.updates).any(|(&j, u)| u.index != cell_map[j] || u.new != out[j]) {
        return Ok(Err(SparseRefusal::WrongUpdates));
    }
    let mut root = *pre_root;
    for (entry, u) in turn.updates.iter().enumerate() {
        if sparse_fold(depth, u.index, u.old, &u.path) != Some(root) {
            return Ok(Err(SparseRefusal::BadUpdate { entry }));
        }
        match sparse_fold(depth, u.index, u.new, &u.path) {
            Some(next) => root = next,
            None => return Ok(Err(SparseRefusal::BadUpdate { entry })),
        }
    }
    Ok(Ok(root))
}

// ---------------------------------------------------------------------------------------------
// Shared objects: salted leaves and public sibling paths (`PanZk.Bushel.SparseCompile`, section
// `Salted`; `PanZk.Bushel.SaltedLeafSlab`)
// ---------------------------------------------------------------------------------------------

/// The domain tag of a salted leaf (`PanZk.Bushel.SaltedLeafSlab.sparseSaltLeafTag`).
pub const SPARSE_SALT_LEAF_TAG: &[u8] = b"SPARSE_SALT_LEAF_V1";

/// Lean-emitted `SLBC` bytes of `PanZk.Bushel.SaltedLeafSlab.cellOpLeg`: the balance operation
/// on one cell with its old and new values salted. Public words: `[debit, credit]`, then the
/// seven words of the old leaf, then the seven words of the new leaf.
pub const SALTED_CELL_OP_SLBC: &[u8] = include_bytes!("../artifacts/salted_cell_op.slbc");

/// SHA-256 of [`SALTED_CELL_OP_SLBC`].
pub const SALTED_CELL_OP_SLBC_SHA256: &str = "74d41a271dadaa67ad06087dabdf7fdff99291114eba58c160c1561c6badba5b";

/// Words of the `cellOpLeg` witness: the 5 inner words, then for each of the two leaves 4 salt
/// words and the 326 words of its in-circuit `TurboSHAKE256` commitment.
const SALTED_CELL_OP_WORDS: usize = 5 + 2 * (4 + 326);

/// A 256-bit leaf salt.
pub type LeafSalt = [u8; 32];

static PINNED_SALTED_CELL_OP: OnceLock<LoadedSlabCircuit> = OnceLock::new();

/// Load and SHA-256-verify the pinned `cellOpLeg` circuit.
pub fn pinned_salted_cell_op_circuit() -> Result<&'static LoadedSlabCircuit, HostError> {
    if let Some(c) = PINNED_SALTED_CELL_OP.get() {
        return Ok(c);
    }
    let got = hex_lower(&sha256(SALTED_CELL_OP_SLBC));
    if got != SALTED_CELL_OP_SLBC_SHA256 {
        return Err(HostError::Circuit(format!("salted_cell_op.slbc SHA-256 mismatch: got {got}")));
    }
    let parsed = LoadedSlabCircuit::from_slbc_bytes(SALTED_CELL_OP_SLBC)
        .map_err(|e| HostError::Circuit(format!("salted_cell_op.slbc decode: {e:?}")))?;
    Ok(PINNED_SALTED_CELL_OP.get_or_init(|| parsed))
}

/// `"SPARSE_SALT_LEAF_V1" ‖ LE(value) ‖ salt` (`leafPreimage`).
fn salted_leaf_preimage(value: u64, salt: &LeafSalt) -> Vec<u8> {
    let mut m = Vec::with_capacity(SPARSE_SALT_LEAF_TAG.len() + 8 + 32);
    m.extend_from_slice(SPARSE_SALT_LEAF_TAG);
    m.extend_from_slice(&value.to_le_bytes());
    m.extend_from_slice(salt);
    m
}

/// The salted leaf of a cell holding `value` (`cellLeafHash`): one-block `TurboSHAKE256` of the
/// preimage, 50 bytes.
pub fn salted_leaf(value: u64, salt: &LeafSalt) -> Digest50 {
    let mut out = [0u8; 50];
    turboshake256(&salted_leaf_preimage(value, salt), HASH_DOMAIN, &mut out);
    out
}

/// `mfold id node`: the root a leaf digest at `index` and a path determine.
pub fn salted_fold(depth: u32, index: u64, leaf: &Digest50, path: &[Digest50]) -> Option<Digest50> {
    if depth > SPARSE_MAX_DEPTH || path.len() != depth as usize || index >> depth != 0 {
        return None;
    }
    let mut h = *leaf;
    for (height, sibling) in path.iter().rev().enumerate() {
        h = if (index >> height) & 1 == 0 { cell_node(&h, sibling) } else { cell_node(sibling, &h) };
    }
    Some(h)
}

/// One written cell of a turn on a shared object, as published: its index and new leaf.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SaltedLeafDelta {
    pub index: u64,
    pub new_leaf: Digest50,
}

/// One entry of a turn on a shared object. Every field is a digest or an index: the entry is
/// public, the values and salts behind the leaves are not.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SaltedSparseEntry {
    pub index: u64,
    pub old_leaf: Digest50,
    pub new_leaf: Digest50,
    pub path: Vec<Digest50>,
}

/// `publicLeafDeltas`.
pub fn public_leaf_deltas(entries: &[SaltedSparseEntry]) -> Vec<SaltedLeafDelta> {
    entries.iter().map(|e| SaltedLeafDelta { index: e.index, new_leaf: e.new_leaf }).collect()
}

/// `saltedSparseVerify`: every entry names a cell of the tree, opens its old leaf against the
/// running root and advances it by its new leaf.
pub fn salted_sparse_verify(depth: u32, pre_root: &Digest50, entries: &[SaltedSparseEntry]) -> Option<Digest50> {
    if depth > SPARSE_MAX_DEPTH || entries.iter().any(|e| e.index >> depth != 0) {
        return None;
    }
    let mut root = *pre_root;
    for e in entries {
        if salted_fold(depth, e.index, &e.old_leaf, &e.path)? != root {
            return None;
        }
        root = salted_fold(depth, e.index, &e.new_leaf, &e.path)?;
    }
    Some(root)
}

/// The public part of a shared object of `2 ^ depth` cells: the leaf digests and the tree over
/// them. Every holder keeps a copy; no value or salt is in it. A cell never written holds the
/// salted leaf of `0` under the zero salt.
#[derive(Clone, Debug)]
pub struct SaltedSparseMerkleObject {
    depth: u32,
    /// The digests that are not the default, by height above the cells and position.
    nodes: BTreeMap<(u32, u64), Digest50>,
    zero: Vec<Digest50>,
}

impl SaltedSparseMerkleObject {
    /// An object whose cells all hold the default leaf. `None` past [`SPARSE_MAX_DEPTH`].
    pub fn new(depth: u32) -> Option<Self> {
        if depth > SPARSE_MAX_DEPTH {
            return None;
        }
        let mut zero = vec![salted_leaf(0, &[0u8; 32])];
        for h in 0..depth as usize {
            let z = cell_node(&zero[h], &zero[h]);
            zero.push(z);
        }
        Some(Self { depth, nodes: BTreeMap::new(), zero })
    }

    pub fn depth(&self) -> u32 {
        self.depth
    }

    fn node(&self, height: u32, pos: u64) -> Digest50 {
        self.nodes.get(&(height, pos)).copied().unwrap_or(self.zero[height as usize])
    }

    /// The leaf digest of a cell.
    pub fn leaf(&self, index: u64) -> Digest50 {
        self.node(0, index)
    }

    /// The commitment of the object (`mroot id node`).
    pub fn root(&self) -> Digest50 {
        self.node(self.depth, 0)
    }

    /// Write one leaf digest (`upd`), rehashing its path only. `false` for a cell the tree lacks.
    pub fn set_leaf(&mut self, index: u64, leaf: Digest50) -> bool {
        if index >> self.depth != 0 {
            return false;
        }
        self.nodes.insert((0, index), leaf);
        for height in 0..self.depth {
            let pos = index >> (height + 1);
            let h = cell_node(&self.node(height, 2 * pos), &self.node(height, 2 * pos + 1));
            self.nodes.insert((height + 1, pos), h);
        }
        true
    }

    /// The path of a cell (`mpath id node`): the sibling digests, from the top down.
    pub fn path(&self, index: u64) -> Option<Vec<Digest50>> {
        if index >> self.depth != 0 {
            return None;
        }
        Some((0..self.depth).rev().map(|height| self.node(height, (index >> height) ^ 1)).collect())
    }

    /// The holder's side of a hidden-value turn on one cell: `old + credit = new + debit` with
    /// no wrap, the old value and salt taken from `secrets`, the new value salted with
    /// `fresh_salt`. Publishes the entry `(index, oldLeaf, newLeaf, path)`, the new root, the
    /// public amounts and a hiding proof of `cellOpLeg`; the values and salts stay in
    /// `secrets`. A refused turn leaves the object and the secrets as they were.
    #[allow(clippy::too_many_arguments)]
    pub fn execute_salted_cell_turn_zk(
        &mut self,
        secrets: &mut SaltedCellSecrets,
        index: u64,
        debit: u64,
        credit: u64,
        fresh_salt: LeafSalt,
        profile: BinZkProfile,
        mode: ZkPcsMode,
        seed: [u8; 32],
    ) -> Result<Result<SaltedCellTurn, SparseRefusal>, HostError> {
        let Some(path) = self.path(index) else {
            return Ok(Err(SparseRefusal::BadCellMap));
        };
        let Some((value, salt)) = secrets.get(index) else {
            return Ok(Err(SparseRefusal::BadOpening { slot: 0 }));
        };
        let old_leaf = salted_leaf(value, &salt);
        if old_leaf != self.leaf(index) {
            return Ok(Err(SparseRefusal::BadOpening { slot: 0 }));
        }
        let Some((pub_io, witness, new_value)) = salted_cell_witness(value, &salt, debit, credit, &fresh_salt)? else {
            return Ok(Err(SparseRefusal::StepRefused));
        };
        let new_leaf = salted_leaf(new_value, &fresh_salt);
        let entry = SaltedSparseEntry { index, old_leaf, new_leaf, path };
        let mut staged = self.clone();
        staged.set_leaf(index, new_leaf);
        let post_root = staged.root();
        let circuit = pinned_salted_cell_op_circuit()?;
        let pre_root = self.root();
        let context = salted_cell_context(self.depth, &pre_root, &post_root, &entry, debit, credit);
        let mut rng = proof_rng(b"bushel.salted_cell_turn.rng.v1", &seed, &context, &pub_io, &witness)?;
        let proof = prove_slab_circuit(circuit, &pub_io, &witness, &context, profile, mode, &mut rng)
            .map_err(|e| HostError::Circuit(format!("salted cell prove: {e:?}")))?;
        *self = staged;
        secrets.insert(index, new_value, fresh_salt);
        Ok(Ok(SaltedCellTurn { entry, post_root, debit, credit, profile, mode, proof }))
    }
}

/// The public words and witness of `cellOpLeg` for a cell holding `value` under `salt` that
/// goes to `value + credit - debit` under `fresh_salt`, with the new value. `None` when the
/// operation wraps; the witness is checked against the pinned circuit.
pub fn salted_cell_witness(
    value: u64,
    salt: &LeafSalt,
    debit: u64,
    credit: u64,
    fresh_salt: &LeafSalt,
) -> Result<Option<(Vec<u64>, Vec<u64>, u64)>, HostError> {
    let Some(sum) = value.checked_add(credit) else {
        return Ok(None);
    };
    let Some(new_value) = sum.checked_sub(debit) else {
        return Ok(None);
    };
    let trace_old = turboshake12_commit_trace(&salted_leaf_preimage(value, salt), HASH_DOMAIN)
        .ok_or(HostError::CircuitDisagrees { what: "salted leaf preimage" })?;
    let trace_new = turboshake12_commit_trace(&salted_leaf_preimage(new_value, fresh_salt), HASH_DOMAIN)
        .ok_or(HostError::CircuitDisagrees { what: "salted leaf preimage" })?;
    let mut witness = Vec::with_capacity(SALTED_CELL_OP_WORDS);
    witness.extend_from_slice(&[value, new_value, debit, credit, sum]);
    witness.extend_from_slice(&salt_words(salt));
    witness.extend_from_slice(&trace_old);
    witness.extend_from_slice(&salt_words(fresh_salt));
    witness.extend_from_slice(&trace_new);
    let pub_io = salted_cell_pub_io(debit, credit, &salted_leaf(value, salt), &salted_leaf(new_value, fresh_salt));
    pinned_salted_cell_op_circuit()?
        .check_witness(&pub_io, &witness)
        .map_err(|e| HostError::Circuit(format!("salted cell witness: {e:?}")))?;
    Ok(Some((pub_io, witness, new_value)))
}

/// A peer's sync (`syncLeafDigests`, `publicLeafDeltas_reconstruct_all_paths`): write the
/// published leaves into its copy of the object. Accepted only when the result has the root the
/// verifier accepted; then every cell's path verifies against it. On refusal the copy is as it
/// was.
pub fn sync_from_public_leaf_deltas(
    object: &mut SaltedSparseMerkleObject,
    post_root: &Digest50,
    deltas: &[SaltedLeafDelta],
) -> Result<(), SparseRefusal> {
    *object = staged_public_leaf_deltas(object, post_root, deltas)?;
    Ok(())
}

fn staged_public_leaf_deltas(
    object: &SaltedSparseMerkleObject,
    post_root: &Digest50,
    deltas: &[SaltedLeafDelta],
) -> Result<SaltedSparseMerkleObject, SparseRefusal> {
    let mut staged = object.clone();
    for (entry, d) in deltas.iter().enumerate() {
        if !staged.set_leaf(d.index, d.new_leaf) {
            return Err(SparseRefusal::BadUpdate { entry });
        }
    }
    if staged.root() != *post_root {
        return Err(SparseRefusal::PostRootMismatch);
    }
    Ok(staged)
}

/// The values and salts a holder keeps for its own cells of a shared object.
#[derive(Clone, Debug, Default)]
pub struct SaltedCellSecrets {
    cells: BTreeMap<u64, (u64, LeafSalt)>,
}

impl SaltedCellSecrets {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn insert(&mut self, index: u64, value: u64, salt: LeafSalt) {
        self.cells.insert(index, (value, salt));
    }

    pub fn get(&self, index: u64) -> Option<(u64, LeafSalt)> {
        self.cells.get(&index).copied()
    }

    /// The salted leaf this holder's cell should have.
    pub fn leaf(&self, index: u64) -> Option<Digest50> {
        self.get(index).map(|(v, s)| salted_leaf(v, &s))
    }
}

/// A hidden-value turn on one cell of a shared object, as published.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SaltedCellTurn {
    pub entry: SaltedSparseEntry,
    pub post_root: Digest50,
    pub debit: u64,
    pub credit: u64,
    pub profile: BinZkProfile,
    pub mode: ZkPcsMode,
    pub proof: SlabCircuitProof,
}

impl SaltedCellTurn {
    /// What every other holder needs to keep its paths: the written cell and its new leaf.
    pub fn public_delta(&self) -> SaltedLeafDelta {
        SaltedLeafDelta { index: self.entry.index, new_leaf: self.entry.new_leaf }
    }

    /// The public words of the turn's proof.
    pub fn pub_io(&self) -> Vec<u64> {
        salted_cell_pub_io(self.debit, self.credit, &self.entry.old_leaf, &self.entry.new_leaf)
    }
}

/// `[debit, credit] ++ oldLeaf ++ newLeaf` as 16 public words.
fn salted_cell_pub_io(debit: u64, credit: u64, old_leaf: &Digest50, new_leaf: &Digest50) -> Vec<u64> {
    let mut v = Vec::with_capacity(16);
    v.extend_from_slice(&[debit, credit]);
    v.extend_from_slice(&digest50_pub_words(old_leaf));
    v.extend_from_slice(&digest50_pub_words(new_leaf));
    v
}

/// Transcript binding of a salted turn: the object's depth, both roots and the public entry, so
/// a proof cannot be moved to another cell, object or root.
fn salted_cell_context(
    depth: u32,
    pre_root: &Digest50,
    post_root: &Digest50,
    entry: &SaltedSparseEntry,
    debit: u64,
    credit: u64,
) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(b"bushel.salted.sparse.zk.v1");
    out.extend_from_slice(&depth.to_le_bytes());
    out.extend_from_slice(pre_root);
    out.extend_from_slice(post_root);
    out.extend_from_slice(&entry.index.to_le_bytes());
    out.extend_from_slice(&entry.old_leaf);
    out.extend_from_slice(&entry.new_leaf);
    out.extend_from_slice(&(entry.path.len() as u64).to_le_bytes());
    for p in &entry.path {
        out.extend_from_slice(p);
    }
    out.extend_from_slice(&words_bytes(&[debit, credit]));
    out
}

/// The verifier of a hidden-value turn on a shared object (`saltedSparseVerify` with
/// `cellOpTurn_sound`). It holds the root and nothing else: it folds the public entry from
/// `pre_root`, checks the result is the turn's `post_root`, and verifies the `cellOpLeg` proof
/// over `[debit, credit] ++ oldLeaf ++ newLeaf`. By `cellOpTurn_sound` the hidden value of the
/// cell went from `v` to `v + credit - debit` without wrap and the new root commits the store
/// with that value written, or a hash collides.
pub fn apply_salted_sparse_turn_zk(
    depth: u32,
    pre_root: &Digest50,
    turn: &SaltedCellTurn,
    expected_profile: BinZkProfile,
    expected_mode: ZkPcsMode,
) -> Result<Result<Digest50, SparseRefusal>, HostError> {
    if turn.profile != expected_profile || turn.mode != expected_mode {
        return Ok(Err(SparseRefusal::BadZkProof));
    }
    let Some(root) = salted_sparse_verify(depth, pre_root, std::slice::from_ref(&turn.entry)) else {
        return Ok(Err(SparseRefusal::BadUpdate { entry: 0 }));
    };
    if root != turn.post_root {
        return Ok(Err(SparseRefusal::PostRootMismatch));
    }
    let circuit = pinned_salted_cell_op_circuit()?;
    let context = salted_cell_context(depth, pre_root, &root, &turn.entry, turn.debit, turn.credit);
    if verify_slab_circuit(circuit, &turn.pub_io(), &context, expected_profile, expected_mode, &turn.proof).is_err() {
        return Ok(Err(SparseRefusal::BadZkProof));
    }
    Ok(Ok(root))
}

// ---------------------------------------------------------------------------------------------
// Bonded cohorts: one member's exit without the others (`PanZk.Bushel.PeerExitModel`)
// ---------------------------------------------------------------------------------------------

/// Bit of the cell exit in a grant's mask on a cohort's object.
pub const PEER_EXIT_BIT: u32 = 0;

/// What is fixed when a cohort puts its shared object under an anchor
/// (`PanZk.Bushel.PeerExitModel`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PeerCohortParams {
    /// The members. Every checkpoint carries a signature of each.
    pub cohort: Vec<PrincipalId>,
    pub asset: BushelId,
    /// The amount the object holds. The cells paid out never sum to more.
    pub escrow: u64,
    pub depth: u32,
    /// The owner of each cell that can be paid out.
    pub owners: BTreeMap<u64, PrincipalId>,
    /// How many eras a shown checkpoint can be replaced by a later one before cells are paid.
    pub challenge_eras: u64,
}

impl PeerCohortParams {
    fn bytes(&self) -> Vec<u8> {
        let mut out = words_bytes(&[
            self.asset,
            self.escrow,
            u64::from(self.depth),
            self.challenge_eras,
            self.cohort.len() as u64,
        ]);
        out.extend_from_slice(&words_bytes(&self.cohort));
        for (cell, owner) in &self.owners {
            out.extend_from_slice(&words_bytes(&[*cell, *owner]));
        }
        out
    }

    fn well_formed(&self) -> bool {
        let members: BTreeSet<PrincipalId> = self.cohort.iter().copied().collect();
        !self.cohort.is_empty()
            && members.len() == self.cohort.len()
            && self.depth <= SPARSE_MAX_DEPTH
            && self.escrow < 1 << 63
            && self.owners.iter().all(|(cell, owner)| *cell >> self.depth == 0 && members.contains(owner))
    }
}

/// A checkpoint of a cohort's object (`PanZk.Bushel.CohortCheckpoint`): the sequence number and
/// the root every member signs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CohortCheckpoint {
    pub bushel_id: BushelId,
    pub instance_id: InstanceId,
    pub seq: u64,
    pub root: Digest50,
}

impl CohortCheckpoint {
    /// The message each member signs. A member signs a root only after replaying the public leaf
    /// log to it ([`sync_from_public_leaf_deltas`]), so every signer holds the log and no member
    /// depends on another for the paths of its own cell.
    pub fn message(&self) -> Digest50 {
        digest50(
            b"bushel.peer.checkpoint",
            &[&words_bytes(&[self.bushel_id, self.instance_id, self.seq]), &self.root],
        )
    }
}

/// The message each member signs to put the object under an anchor: its first checkpoint and
/// the parameters.
pub fn peer_open_message(genesis: &CohortCheckpoint, params: &PeerCohortParams) -> Digest50 {
    digest50(b"bushel.peer.open", &[&genesis.message(), &params.bytes()])
}

/// What an anchor holds of a cohort's object (`PanZk.Bushel.PeerAnchor`).
#[derive(Clone)]
struct PeerCohortHold {
    params: PeerCohortParams,
    /// The anchor's copy of the public leaves.
    object: SaltedSparseMerkleObject,
    /// The sequence number of the checkpoint the copy is at.
    seq: u64,
    /// The era the latest checkpoint was shown; `None` while the cohort runs undisturbed.
    synced_at_era: Option<u64>,
    /// The era the first checkpoint was shown. Grants of exits are judged at it.
    contest_initiated_era: Option<u64>,
    exited: BTreeSet<u64>,
    paid: u64,
    /// The sequence number the next exit call on the object carries.
    calls: u64,
}

impl PeerCohortHold {
    fn commit(&self, bushel_id: BushelId, instance_id: InstanceId) -> Digest50 {
        let era = |e: Option<u64>| e.map_or([0, 0], |e| [1, e]);
        let (synced, contest) = (era(self.synced_at_era), era(self.contest_initiated_era));
        let exited: Vec<u64> = self.exited.iter().copied().collect();
        let mut bytes = self.object.root().to_vec();
        bytes.extend_from_slice(&words_bytes(&[self.seq, synced[0], synced[1], contest[0], contest[1], self.paid]));
        bytes.extend_from_slice(&digest50(b"bushel.peer.params", &[&self.params.bytes()]));
        bytes.extend_from_slice(&words_bytes(&exited));
        state_commit(bushel_id, instance_id, self.calls, &bytes)
    }
}

impl<A: CallAuthenticator, F: FloorChecker> BushelHost<A, F> {
    fn peer_commit(&self, bushel_id: BushelId, instance_id: InstanceId) -> Digest50 {
        self.peer_cohorts
            .get(&(bushel_id, instance_id))
            .map_or_else(|| vacant_commit(bushel_id, instance_id), |hold| hold.commit(bushel_id, instance_id))
    }

    /// `CohortWitness.unanimous`: every member's tag on `message` is among `cosigs`.
    fn cohort_signed(&self, cohort: &[PrincipalId], message: &Digest50, cosigs: &[(PrincipalId, Vec<u8>)]) -> bool {
        cohort.iter().all(|p| { cosigs.iter().any(|(q, tag)| q == p && self.verify_tag(*p, message, tag))
        })
    }

    /// The checkpoint sequence number and root this anchor holds of a cohort's object, and the
    /// amount it has paid out of it.
    pub fn peer_cohort(&self, bushel_id: BushelId, instance_id: InstanceId) -> Option<(u64, Digest50, u64)> {
        self.peer_cohorts.get(&(bushel_id, instance_id)).map(|h| (h.seq, h.object.root(), h.paid))
    }

    /// The sequence number the next [`HostOp::PeerExit`] call on a cohort's object carries.
    pub fn peer_call_seq(&self, bushel_id: BushelId, instance_id: InstanceId) -> Option<u64> {
        self.peer_cohorts.get(&(bushel_id, instance_id)).map(|h| h.calls)
    }

    /// Put a cohort's shared object under this anchor: the public leaves as they are at the
    /// first checkpoint, the parameters, and every member's tag on [`peer_open_message`]. The
    /// escrow enters the object. One journal entry is appended, accepted or refused; the caller
    /// of a refusal is the first signer.
    pub fn hold_peer_cohort(
        &mut self,
        genesis: &CohortCheckpoint,
        params: PeerCohortParams,
        object: SaltedSparseMerkleObject,
        cosigs: &[(PrincipalId, Vec<u8>)],
    ) -> Submitted {
        let (b, i) = (genesis.bushel_id, genesis.instance_id);
        let commit = self.peer_commit(b, i);
        let caller = cosigs.first().map_or(0, |c| c.0);
        if b == META_BUSHEL_ID
            || !self.classes.contains_key(&b)
            || self.cell_occupied(b, i)
        {
            return self.refused(b, i, commit, caller, Refusal::Auth(AuthFailure::UnknownTarget));
        }
        if self.frozen_cell(b, i) {
            return self.refused(b, i, commit, caller, Refusal::Migration(MigrationRefusal::Frozen));
        }
        if !params.well_formed() || object.depth() != params.depth || object.root() != genesis.root {
            return self.refused(b, i, commit, caller, Refusal::OffSpine(OffSpineRefusal::BrokenChain));
        }
        if !self.cohort_signed(&params.cohort, &peer_open_message(genesis, &params), cosigs) {
            return self.refused(b, i, commit, caller, Refusal::OffSpine(OffSpineRefusal::NotUnanimous));
        }
        let domain = self.cell_domain(b, i);
        let stale = match domain.judge(self.anchor.root_era, self.anchor.now_era) {
            Freshness::Fresh => None,
            Freshness::Stale { lag_eras } => Some(lag_eras),
            Freshness::Expired => { return self.refused(b, i, commit, caller, Refusal::Auth(AuthFailure::AnchorExpired));
            }
        };
        let deltas = if params.escrow == 0 { Vec::new() } else { vec![AssetDelta { asset: params.asset, delta: params.escrow }] };
        let hold = PeerCohortHold {
            params,
            object,
            seq: genesis.seq,
            synced_at_era: None,
            contest_initiated_era: None,
            exited: BTreeSet::new(),
            paid: 0,
            calls: 1,
        };
        let next_commit = hold.commit(b, i);
        self.peer_cohorts.insert((b, i), hold);
        self.append(LogEntry::Accepted(AcceptedReceipt {
            bushel_id: b,
            instance_id: i,
            nullifier: commit,
            next_commit,
            deltas,
            domain,
            stale_lag_eras: stale,
        }))
    }

    /// Show this anchor a checkpoint of a cohort's object and the public leaf log that leads to
    /// it from the anchor's copy (`PeerExitModel.syncCheckpoint`). Anyone can show it: the
    /// authority is the members' tags on the checkpoint. It is accepted when every member signed
    /// it, it is later than the one the anchor is at (or is that one, shown for the first time),
    /// no cell has been paid, and replaying the log gives its root
    /// ([`sync_from_public_leaf_deltas`]). The challenge window starts again from the accepted
    /// checkpoint, so a member who is shown an old state has the window to show a later one.
    /// One journal entry is appended, accepted or refused.
    pub fn sync_peer_checkpoint(
        &mut self,
        checkpoint: &CohortCheckpoint,
        cosigs: &[(PrincipalId, Vec<u8>)],
        deltas: &[SaltedLeafDelta],
    ) -> Submitted {
        let (b, i) = (checkpoint.bushel_id, checkpoint.instance_id);
        let commit = self.peer_commit(b, i);
        let caller = cosigs.first().map_or(0, |c| c.0);
        let Some(hold) = self.peer_cohorts.get(&(b, i)) else {
            return self.refused(b, i, commit, caller, Refusal::OffSpine(OffSpineRefusal::NotHeld));
        };
        let signed = self.cohort_signed(&hold.params.cohort, &checkpoint.message(), cosigs);
        let later = hold.seq < checkpoint.seq || (hold.seq == checkpoint.seq && hold.synced_at_era.is_none());
        let unpaid = hold.exited.is_empty();
        if !signed {
            return self.refused(b, i, commit, caller, Refusal::OffSpine(OffSpineRefusal::NotUnanimous));
        }
        if !later || !unpaid {
            return self.refused(b, i, commit, caller, Refusal::OffSpine(OffSpineRefusal::BrokenChain));
        }
        let domain = self.cell_domain(b, i);
        let stale = match domain.judge(self.anchor.root_era, self.anchor.now_era) {
            Freshness::Fresh => None,
            Freshness::Stale { lag_eras } => Some(lag_eras),
            Freshness::Expired => { return self.refused(b, i, commit, caller, Refusal::Auth(AuthFailure::AnchorExpired));
            }
        };
        let Ok(object) = staged_public_leaf_deltas(&hold.object, &checkpoint.root, deltas) else {
            return self.refused(b, i, commit, caller, Refusal::OffSpine(OffSpineRefusal::BrokenChain));
        };
        let now_era = self.anchor.root_era;
        let Some(hold) = self.peer_cohorts.get_mut(&(b, i)) else {
            return self.refused(b, i, commit, caller, Refusal::OffSpine(OffSpineRefusal::NotHeld));
        };
        hold.object = object;
        hold.seq = checkpoint.seq;
        hold.synced_at_era = Some(now_era);
        if hold.contest_initiated_era.is_none() {
            hold.contest_initiated_era = Some(now_era);
        }
        let next_commit = hold.commit(b, i);
        self.append(LogEntry::Accepted(AcceptedReceipt {
            bushel_id: b,
            instance_id: i,
            nullifier: commit,
            next_commit,
            deltas: Vec::new(),
            domain,
            stale_lag_eras: stale,
        }))
    }

    /// Pay one cell of a cohort's object to its owner without any other member
    /// (`PeerExitModel.exitCell`, `contestedPeerExit_unilateral_progress`). The call is a
    /// [`HostOp::PeerExit`] at the object's current call sequence number, by the owner of the
    /// cell or under a grant of the owner's that permits [`PEER_EXIT_BIT`]. The grant, a
    /// companion and the discharges are judged at the era the first checkpoint was shown, so no
    /// stalling through the challenge window expires them; one that had expired before is still
    /// refused. The cell is paid when the challenge window of the shown checkpoint has passed,
    /// the cell has not been paid, the value and salt open its leaf in the anchor's copy, and
    /// the payout stays within the escrow. One journal entry is appended, accepted or refused.
    ///
    /// The cohort's objects stay with the anchor they were put under: an exit is taken on an
    /// anchor that has since released the bushel as well.
    pub fn contested_peer_cell_exit(&mut self, call: &SignedCall<A::Folded>) -> Result<Submitted, HostError> {
        let HostOp::PeerExit { cell, value, salt } = &call.op else {
            return Err(HostError::WrongOp);
        };
        let (cell, value) = (*cell, *value);
        let (b, i) = (call.bushel_id, call.instance_id);
        let commit = self.peer_commit(b, i);
        let caller = call.caller;
        let now_era = self.anchor.root_era;
        let Some(hold) = self.peer_cohorts.get(&(b, i)) else {
            return Ok(self.refused(b, i, commit, caller, Refusal::OffSpine(OffSpineRefusal::NotHeld)));
        };
        let seq = hold.calls;
        let freeze_era = hold.contest_initiated_era.map_or(now_era, |c| c.min(now_era));
        // `M-10`: overflow-safe subtraction instead of `shown.checked_add(challenge_eras)`.
        let window_passed = hold
            .synced_at_era
            .is_some_and(|shown| now_era >= shown && (now_era - shown) >= hold.params.challenge_eras);
        let owner = hold.params.owners.get(&cell).copied();
        let exited = hold.exited.contains(&cell);
        let opens = salted_leaf(value, salt) == hold.object.leaf(cell);
        let within = hold.paid.checked_add(value).is_some_and(|paid| paid <= hold.params.escrow);
        let asset = hold.params.asset;
        let domain = self.cell_domain(b, i);
        let (ctx, stale) = match self.authenticate_at_era(call, seq, &domain, freeze_era) {
            Ok(v) => v,
            Err(f) => return Ok(self.refused(b, i, commit, caller, Refusal::Auth(f))),
        };
        let reason = if !window_passed {
            Some(OffSpineRefusal::ChallengeOpen)
        } else if owner != Some(ctx.acts_for_self((b, i), PEER_EXIT_BIT)) {
            Some(OffSpineRefusal::CellNotOwned)
        } else if exited {
            Some(OffSpineRefusal::CellExited)
        } else if !opens {
            Some(OffSpineRefusal::BadCellOpening)
        } else if !within {
            Some(OffSpineRefusal::EscrowExceeded)
        } else {
            None
        };
        if let Some(reason) = reason {
            return Ok(self.refused(b, i, commit, caller, Refusal::OffSpine(reason)));
        }
        if !ctx.all_discharges_used((b, i)) {
            return Ok(self.refused(b, i, commit, caller, Refusal::Auth(AuthFailure::UnusedOrForeignDischarge)));
        }
        let used_discharges = ctx.used_discharge_keys((b, i));
        let Some(hold) = self.peer_cohorts.get_mut(&(b, i)) else {
            return Ok(self.refused(b, i, commit, caller, Refusal::OffSpine(OffSpineRefusal::NotHeld)));
        };
        hold.exited.insert(cell);
        hold.paid = hold.paid.saturating_add(value);
        hold.calls = hold.calls.saturating_add(1);
        let next_commit = hold.commit(b, i);
        self.consumed_discharges.extend(used_discharges);
        let deltas = if value == 0 { Vec::new() } else { vec![AssetDelta { asset, delta: 0u64.wrapping_sub(value) }] };
        Ok(self.append(LogEntry::Accepted(AcceptedReceipt {
            bushel_id: b,
            instance_id: i,
            nullifier: commit,
            next_commit,
            deltas,
            domain,
            stale_lag_eras: stale,
        })))
    }
}

// ---------------------------------------------------------------------------------------------
// Capabilities in slots (`PanZk.Bushel.CapGraph`)
// ---------------------------------------------------------------------------------------------

/// The depth of the cell tree that commits a node's slots.
pub const CAP_NODE_DEPTH: u32 = 16;

/// The cells one slot occupies: 256 bits of the digest of its capability.
const CAP_SLOT_WORDS: usize = 4;

/// The slots of a node.
pub const CAP_NODE_SLOTS: u32 = 1 << (CAP_NODE_DEPTH - 2);

/// A capability in a slot (`PanZk.Bushel.CapSlot`): the grant, the identity of this derivation
/// and the identities of the capabilities it was derived from. The object the capability
/// points to is the root of the grant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CapSlot {
    pub id: u64,
    pub ancestors: Vec<u64>,
    pub grant: AuthGrant,
}

/// The digest a slot commits to.
pub fn cap_digest(cap: &CapSlot) -> Digest50 {
    digest50(b"bushel.cap.slot", &[&cap.id.to_le_bytes(), &words_bytes(&cap.ancestors), &cap.grant.bytes()])
}

/// The words of a slot's cells: zero when empty, else the first 256 bits of its digest.
fn cap_cells(cap: Option<&CapSlot>) -> [u64; CAP_SLOT_WORDS] {
    let mut words = [0u64; CAP_SLOT_WORDS];
    if let Some(cap) = cap {
        let d = cap_digest(cap);
        for (i, w) in words.iter_mut().enumerate() {
            let mut b = [0u8; 8];
            b.copy_from_slice(&d[8 * i..8 * i + 8]);
            *w = u64::from_le_bytes(b);
        }
    }
    words
}

/// The slots of one object (`PanZk.Bushel.CapNode`). Slot `s` is committed in cells
/// `4 s .. 4 s + 3` of a [`SparseMerkleObject`], so a holder shows one capability against the
/// node's root with four paths.
#[derive(Clone, Debug)]
pub struct CapNode {
    slots: BTreeMap<u32, CapSlot>,
    cells: SparseMerkleObject,
}

impl CapNode {
    fn new() -> Self {
        let cells = SparseMerkleObject::new(CAP_NODE_DEPTH).expect("the node depth is within the supported depth");
        Self { slots: BTreeMap::new(), cells }
    }

    fn write(&mut self, slot: u32, cap: Option<CapSlot>) {
        for (i, w) in cap_cells(cap.as_ref()).iter().enumerate() {
            self.cells.set((CAP_SLOT_WORDS as u64) * slot as u64 + i as u64, *w);
        }
        match cap {
            Some(c) => {
                self.slots.insert(slot, c);
            }
            None => {
                self.slots.remove(&slot);
            }
        }
    }

    /// The commitment of the node's slots.
    pub fn root(&self) -> Digest50 {
        self.cells.root()
    }

    pub fn slot(&self, slot: u32) -> Option<&CapSlot> {
        self.slots.get(&slot)
    }

    /// The openings of a slot's cells.
    pub fn open_slot(&self, slot: u32) -> Option<Vec<SparseOpening>> {
        if slot >= CAP_NODE_SLOTS {
            return None;
        }
        (0..CAP_SLOT_WORDS as u64).map(|i| self.cells.open((CAP_SLOT_WORDS as u64) * slot as u64 + i)).collect()
    }
}

/// Check that the node committed by `node_root` holds `cap` in `slot`.
pub fn verify_cap_slot(node_root: &Digest50, slot: u32, cap: &CapSlot, openings: &[SparseOpening]) -> bool {
    let words = cap_cells(Some(cap));
    slot < CAP_NODE_SLOTS
        && openings.len() == CAP_SLOT_WORDS
        && openings.iter().zip(words).enumerate().all(|(i, (o, w))| {
            o.value == w && sparse_fold(CAP_NODE_DEPTH, (CAP_SLOT_WORDS as u64) * slot as u64 + i as u64, o.value, &o.path).as_ref() == Some(node_root)
        })
}

/// A turn on the capability table (`PanZk.Bushel.CapTurn`), taken by one object on what its own
/// node holds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CapTurn {
    /// Put the grant the actor holds on itself in an empty slot of its own.
    Mint { slot: u32 },
    /// Put `child`, an attenuation of the capability in `cap_slot`, in the empty `dst_slot` of
    /// the object the capability in `via_slot` points to.
    Delegate { cap_slot: u32, via_slot: u32, child: AuthGrant, dst_slot: u32 },
    /// Empty every slot, of every node, derived from the capability in `slot`.
    Revoke { slot: u32 },
    /// Empty one of the actor's own slots.
    Drop { slot: u32 },
}

/// Canonical serialization of a [`CapTurn`] body (shared by [`cap_turn_message`] and journal digests).
fn cap_turn_body(turn: &CapTurn) -> Vec<u8> {
    match turn {
        CapTurn::Mint { slot } => [&[0u8][..], &slot.to_le_bytes()].concat(),
        CapTurn::Delegate { cap_slot, via_slot, child, dst_slot } =>
            [&[1u8][..], &cap_slot.to_le_bytes(), &via_slot.to_le_bytes(), &dst_slot.to_le_bytes(), &child.bytes()].concat(),
        CapTurn::Revoke { slot } => [&[2u8][..], &slot.to_le_bytes()].concat(),
        CapTurn::Drop { slot } => [&[3u8][..], &slot.to_le_bytes()].concat(),
    }
}

/// The message an actor tags to take its `seq`-th turn.
pub fn cap_turn_message(actor: PrincipalId, seq: u64, turn: &CapTurn) -> Digest50 {
    digest50(b"bushel.cap.turn", &[&words_bytes(&[actor, seq]), &cap_turn_body(turn)])
}

/// Why a turn or an invocation was refused. Nothing changed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CapRefusal {
    SlotEmpty,
    SlotTaken,
    SlotOutOfRange,
    NotAnAttenuation,
    /// The capability in the slot is not the actor's.
    NotHolder,
    /// The child names a holder other than the object the `via` capability points to.
    WrongRecipient,
    NotPermitted,
    OutOfScope,
    BadTurnTag,
    WrongSequence,
}

/// The slots of every object (`PanZk.Bushel.CapSys`). After [`CapTable::genesis`] it changes
/// by turns only, and a turn puts a capability in another object's slot only by
/// [`CapTable::delegate_slot`], which takes a capability to that object: an object with no path
/// to a target in the graph of [`CapTable::edge`] never comes to hold a capability to it
/// (`only_connectivity_begets_connectivity`, `isolated_component_never_connects`).
#[derive(Clone, Debug, Default)]
pub struct CapTable {
    nodes: BTreeMap<PrincipalId, CapNode>,
    next: u64,
    /// The turns each actor has had authenticated.
    turns: BTreeMap<PrincipalId, u64>,
}

impl CapTable {
    pub fn new() -> Self {
        Self::default()
    }

    /// The capabilities objects hold before any turn: each grant in a slot of its holder.
    /// `None` when a grant is not its node's, two share a slot, or a grant's slice does not end
    /// within a word. Turns keep that last property (`mint` puts the actor's own grant,
    /// `delegate` an attenuation), so every slot's grant can make a call context
    /// (`CapSys.run_slicesFit`, `CapGraph.slotCtx`).
    pub fn genesis(endowments: &[(PrincipalId, u32, AuthGrant)]) -> Option<Self> {
        let mut table = Self::new();
        for (holder, slot, grant) in endowments {
            if grant.holder != *holder
                || *slot >= CAP_NODE_SLOTS
                || table.slot(*holder, *slot).is_some()
                || grant.slice_end().is_none()
            {
                return None;
            }
            table.put(*holder, *slot, Vec::new(), grant.clone());
        }
        Some(table)
    }

    fn untouched(&self) -> bool {
        self.nodes.is_empty() && self.next == 0 && self.turns.is_empty()
    }

    fn put(&mut self, node: PrincipalId, slot: u32, ancestors: Vec<u64>, grant: AuthGrant) -> u64 {
        let id = self.next;
        self.next += 1;
        self.nodes.entry(node).or_insert_with(CapNode::new).write(slot, Some(CapSlot { id, ancestors, grant }));
        id
    }

    pub fn node(&self, node: PrincipalId) -> Option<&CapNode> {
        self.nodes.get(&node)
    }

    pub fn slot(&self, node: PrincipalId, slot: u32) -> Option<&CapSlot> {
        self.nodes.get(&node)?.slots.get(&slot)
    }

    /// The commitment of a node's slots.
    pub fn node_root(&self, node: PrincipalId) -> Digest50 {
        self.nodes.get(&node).map_or_else(|| CapNode::new().root(), CapNode::root)
    }

    /// Canonical commitment across every non-empty node in the capability table.
    pub fn table_root(&self) -> Digest50 {
        let empty = CapNode::new().root();
        let mut buf = Vec::new();
        for (&node_id, node) in &self.nodes {
            let r = node.root();
            if r != empty {
                buf.extend_from_slice(&node_id.to_le_bytes());
                buf.extend_from_slice(&r);
            }
        }
        digest50(b"bushel.cap.table", &[&buf])
    }

    /// Check whether [`Self::delegate_slot`] would succeed without mutating the table.
    pub fn check_delegate_slot(
        &self,
        actor: PrincipalId,
        cap_slot: u32,
        via_slot: u32,
        child: &AuthGrant,
        dst_slot: u32,
    ) -> Result<PrincipalId, CapRefusal> {
        let c = self.slot(actor, cap_slot).ok_or(CapRefusal::SlotEmpty)?;
        let v = self.slot(actor, via_slot).ok_or(CapRefusal::SlotEmpty)?;
        if !child.attenuates(&c.grant) {
            return Err(CapRefusal::NotAnAttenuation);
        }
        if c.grant.holder != actor {
            return Err(CapRefusal::NotHolder);
        }
        let dst = v.grant.root;
        if child.holder != dst {
            return Err(CapRefusal::WrongRecipient);
        }
        if dst_slot >= CAP_NODE_SLOTS {
            return Err(CapRefusal::SlotOutOfRange);
        }
        if self.slot(dst, dst_slot).is_some() {
            return Err(CapRefusal::SlotTaken);
        }
        Ok(dst)
    }

    /// `CapSys.edge`: `a` holds a capability to `b`.
    pub fn edge(&self, a: PrincipalId, b: PrincipalId) -> bool {
        self.nodes.get(&a).is_some_and(|n| n.slots.values().any(|c| c.grant.root == b))
    }

    /// `CapSys.mintSlot`. Returns the identity of the new capability.
    pub fn mint_slot(&mut self, actor: PrincipalId, slot: u32) -> Result<u64, CapRefusal> {
        if slot >= CAP_NODE_SLOTS {
            return Err(CapRefusal::SlotOutOfRange);
        }
        if self.slot(actor, slot).is_some() {
            return Err(CapRefusal::SlotTaken);
        }
        Ok(self.put(actor, slot, Vec::new(), AuthGrant::own(actor)))
    }

    /// `CapSys.delegateSlot`. Returns the identity of the new capability.
    pub fn delegate_slot(&mut self, actor: PrincipalId, cap_slot: u32, via_slot: u32, child: &AuthGrant, dst_slot: u32) -> Result<u64, CapRefusal> {
        let c = self.slot(actor, cap_slot).ok_or(CapRefusal::SlotEmpty)?;
        let v = self.slot(actor, via_slot).ok_or(CapRefusal::SlotEmpty)?;
        if !child.attenuates(&c.grant) {
            return Err(CapRefusal::NotAnAttenuation);
        }
        if c.grant.holder != actor {
            return Err(CapRefusal::NotHolder);
        }
        let dst = v.grant.root;
        if child.holder != dst {
            return Err(CapRefusal::WrongRecipient);
        }
        if dst_slot >= CAP_NODE_SLOTS {
            return Err(CapRefusal::SlotOutOfRange);
        }
        let mut ancestors = vec![c.id];
        ancestors.extend_from_slice(&c.ancestors);
        if self.slot(dst, dst_slot).is_some() {
            return Err(CapRefusal::SlotTaken);
        }
        Ok(self.put(dst, dst_slot, ancestors, child.clone()))
    }

    /// `CapSys.revokeSlot`. Returns the number of slots emptied. The actor's own capability
    /// stays.
    pub fn revoke_slot(&mut self, actor: PrincipalId, slot: u32) -> Result<usize, CapRefusal> {
        let id = self.slot(actor, slot).ok_or(CapRefusal::SlotEmpty)?.id;
        let mut emptied = 0;
        for node in self.nodes.values_mut() {
            let dead: Vec<u32> = node.slots.iter().filter(|(_, c)| c.ancestors.contains(&id)).map(|(s, _)| *s).collect();
            for s in dead {
                node.write(s, None);
                emptied += 1;
            }
        }
        Ok(emptied)
    }

    /// `CapSys.dropSlot`.
    pub fn drop_slot(&mut self, actor: PrincipalId, slot: u32) -> Result<(), CapRefusal> {
        match self.nodes.get_mut(&actor) {
            Some(node) if node.slots.contains_key(&slot) => {
                node.write(slot, None);
                Ok(())
            }
            _ => Err(CapRefusal::SlotEmpty),
        }
    }

    /// `CapSys.invokeViaSlot`: the grant in `actor`'s `slot`, when it is `actor`'s, permits
    /// operation `bit` and covers `target`.
    pub fn invoke_via_slot(&self, actor: PrincipalId, slot: u32, target: Target, bit: u32) -> Result<&AuthGrant, CapRefusal> {
        let c = self.slot(actor, slot).ok_or(CapRefusal::SlotEmpty)?;
        if c.grant.holder != actor {
            return Err(CapRefusal::NotHolder);
        }
        if !c.grant.permits(bit) {
            return Err(CapRefusal::NotPermitted);
        }
        if !c.grant.scope.covers(target) {
            return Err(CapRefusal::OutOfScope);
        }
        Ok(&c.grant)
    }

    /// `CapSys.step`, with the reason when the turn is not allowed.
    pub fn turn(&mut self, actor: PrincipalId, turn: &CapTurn) -> Result<(), CapRefusal> {
        match turn {
            CapTurn::Mint { slot } => self.mint_slot(actor, *slot).map(|_| ()),
            CapTurn::Delegate { cap_slot, via_slot, child, dst_slot } => self.delegate_slot(actor, *cap_slot, *via_slot, child, *dst_slot).map(|_| ()),
            CapTurn::Revoke { slot } => self.revoke_slot(actor, *slot).map(|_| ()),
            CapTurn::Drop { slot } => self.drop_slot(actor, *slot),
        }
    }

    /// A slot's capability with the openings of its cells against [`Self::node_root`].
    pub fn open_slot(&self, node: PrincipalId, slot: u32) -> Option<(CapSlot, Vec<SparseOpening>)> {
        let n = self.nodes.get(&node)?;
        Some((n.slot(slot)?.clone(), n.open_slot(slot)?))
    }
}

impl<A: CallAuthenticator, F: FloorChecker> BushelHost<A, F> {
    /// The capability table.
    pub fn caps(&self) -> &CapTable {
        &self.caps
    }

    /// Install the capabilities objects hold before any turn. Only a table no turn has touched
    /// takes one.
    pub fn install_cap_genesis(&mut self, table: CapTable) -> bool {
        if !self.caps.untouched() {
            return false;
        }
        self.caps = table;
        true
    }

    /// The sequence number of `actor`'s next capability turn.
    pub fn cap_turn_seq(&self, actor: PrincipalId) -> u64 {
        self.caps.turns.get(&actor).copied().unwrap_or(0)
    }

    /// Take a capability turn for `actor`, who tagged [`cap_turn_message`] at its current turn
    /// sequence number, and journal every accepted capability transition (`Mint`, `Delegate`,
    /// `Revoke`, `Drop`) into the host's hash-chained audit log (`verify_log`). An authenticated
    /// turn uses up its number whether or not it is allowed, so no tagged turn is ever taken twice.
    pub fn cap_turn_logged(
        &mut self,
        actor: PrincipalId,
        seq: u64,
        turn: &CapTurn,
        tag: &[u8],
    ) -> Result<Submitted, CapRefusal> {
        if !self.verify_tag(actor, &cap_turn_message(actor, seq, turn), tag) {
            return Err(CapRefusal::BadTurnTag);
        }
        let current = self.caps.turns.entry(actor).or_insert(0);
        if *current != seq {
            return Err(CapRefusal::WrongSequence);
        }
        *current += 1;
        let receipt = match turn {
            CapTurn::Mint { slot } => {
                let pre_root = self.caps.node_root(actor);
                self.caps.mint_slot(actor, *slot)?;
                let post_root = self.caps.node_root(actor);
                let cap_digest = self.caps.slot(actor, *slot).map(cap_digest);
                CapTurnReceipt {
                    actor,
                    seq,
                    turn: turn.clone(),
                    affected_node: actor,
                    pre_root,
                    post_root,
                    cap_digest,
                    revoked_count: 0,
                }
            }
            CapTurn::Delegate { cap_slot, via_slot, child, dst_slot } => {
                let dst = child.holder;
                let pre_root = self.caps.node_root(dst);
                self.caps.delegate_slot(actor, *cap_slot, *via_slot, child, *dst_slot)?;
                let post_root = self.caps.node_root(dst);
                let cap_digest = self.caps.slot(dst, *dst_slot).map(cap_digest);
                CapTurnReceipt {
                    actor,
                    seq,
                    turn: turn.clone(),
                    affected_node: dst,
                    pre_root,
                    post_root,
                    cap_digest,
                    revoked_count: 0,
                }
            }
            CapTurn::Revoke { slot } => {
                let pre_root = self.caps.table_root();
                let parent_digest = self.caps.slot(actor, *slot).map(cap_digest);
                let revoked_count = self.caps.revoke_slot(actor, *slot)?;
                let post_root = self.caps.table_root();
                CapTurnReceipt {
                    actor,
                    seq,
                    turn: turn.clone(),
                    affected_node: actor,
                    pre_root,
                    post_root,
                    cap_digest: parent_digest,
                    revoked_count,
                }
            }
            CapTurn::Drop { slot } => {
                let pre_root = self.caps.node_root(actor);
                self.caps.drop_slot(actor, *slot)?;
                let post_root = self.caps.node_root(actor);
                CapTurnReceipt {
                    actor,
                    seq,
                    turn: turn.clone(),
                    affected_node: actor,
                    pre_root,
                    post_root,
                    cap_digest: None,
                    revoked_count: 0,
                }
            }
        };
        Ok(self.append(LogEntry::CapTurn(receipt)))
    }

    /// Take a capability turn for `actor`, journaling accepted transitions in the host's audit log.
    pub fn cap_turn(&mut self, actor: PrincipalId, seq: u64, turn: &CapTurn, tag: &[u8]) -> Result<(), CapRefusal> {
        self.cap_turn_logged(actor, seq, turn, tag).map(|_| ())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Content-addressed identities: indices are those of bound genesis commitments, tags
    /// cover the commitments, and an index cannot be taken for another class or state.
    #[test]
    fn content_addressed_ids_bind_calls_and_refuse_squatting() {
        use identity::{BushelGenesis, IdRefusal, InstanceGenesis, PrincipalGenesis, call_binding, tab_init_commit};
        let key = |n: u8| [n; 32];
        let (admin_g, payer_g, payee_g) = (PrincipalGenesis::of_key(&key(1)), PrincipalGenesis::of_key(&key(2)), PrincipalGenesis::of_key(&key(3)));
        let (admin, payer, payee) = (admin_g.id(), payer_g.id(), payee_g.id());
        let mut k = MacKeyring::new();
        for (p, n) in [(admin, 1), (payer, 2), (payee, 3)] {
            k.enroll(p, key(n));
        }
        let class = |controller: PrincipalId| MetaState {
            vk: table_digest(&[]),
            floor_spec: [3u8; 50],
            controller,
            default_domain: Some(OrderingDomain::LocalPeer),
            min_conservation_grade: CertGrade::ImmediateZk,
            transfer_hook: None,
            method_table: Vec::new(),
            layout: [1u8; 50],
            layout_epoch: 0,
            ratchet_min_drop: None,
            current_measure: 0,
        };
        let meta = class(admin);
        let mut host = BushelHost::new(k.clone(), AnyFloor, meta.clone(), AnchorView { root_era: 0, now_era: 0 }).with_content_addressed_ids();
        let call = |host: &BushelHost<MacKeyring, AnyFloor>, caller: PrincipalId, target: Target, seq: u64, op: HostOp| {
            let mut c: SignedCall = SignedCall {
                caller,
                root: caller,
                authority: CallAuthority::Chain(Vec::new()),
                evidence: CallEvidence::default(),
                bushel_id: target.0,
                instance_id: target.1,
                seq,
                op,
                tag: Vec::new(),
            };
            // A caller that cannot name the bound identities tags the bare message.
            let m = host.call_signing_message(&c).unwrap_or_else(|| host.signing_message(&c.message()));
            c.tag = k.tag(caller, &m).unwrap();
            c
        };
        let refusal = |s: Submitted| s.refusal();

        let bushel_g = BushelGenesis::of_class(&meta, [7; 32]);
        let bushel = bushel_g.id();
        let register = HostOp::Register { genesis: meta.clone(), cert: vec![3u8; 50] };

        // Nothing is bound: the call is not taken.
        let c = call(&host, admin, (META_BUSHEL_ID, bushel), 0, register.clone());
        assert_eq!(refusal(host.submit(&c).unwrap()), Some(Refusal::Auth(AuthFailure::UnboundIdentity)));
        for g in [admin_g, payer_g, payee_g] {
            assert_eq!(host.bind_principal_identity(g), Ok(g.id()));
        }
        assert_eq!(host.bind_principal_identity(admin_g), Ok(admin));
        // The principal is bound, the bushel is not.
        let c = call(&host, admin, (META_BUSHEL_ID, bushel), 0, register.clone());
        assert_eq!(refusal(host.submit(&c).unwrap()), Some(Refusal::Auth(AuthFailure::UnboundIdentity)));
        assert_eq!(host.bind_bushel_identity(bushel_g), Ok(bushel));

        // A tag over the bare index message is refused: the tag must cover the commitments.
        let mut bare = call(&host, admin, (META_BUSHEL_ID, bushel), 0, register.clone());
        bare.tag = k.tag(admin, &host.signing_message(&bare.message())).unwrap();
        assert_eq!(refusal(host.submit(&bare).unwrap()), Some(Refusal::Auth(AuthFailure::BadCallTag)));

        // Squatting the index with another class: the genesis commits to this class state.
        let mut other = meta.clone();
        other.layout = [2u8; 50];
        let squat = call(&host, admin, (META_BUSHEL_ID, bushel), 0, HostOp::Register { genesis: other.clone(), cert: vec![3u8; 50] });
        assert_eq!(refusal(host.submit(&squat).unwrap()), Some(Refusal::Auth(AuthFailure::GenesisMismatch)));
        // The other class has its own commitment, hence its own index.
        assert_ne!(BushelGenesis::of_class(&other, [7; 32]).id(), bushel);
        assert_ne!(BushelGenesis::of_class(&meta, [8; 32]).id(), bushel);
        let c = call(&host, admin, (META_BUSHEL_ID, bushel), 0, register);
        assert!(host.submit(&c).unwrap().accepted().is_some());

        // An instance: bound to its bushel's commitment and its opening parameters.
        let params = TabParams { asset: bushel, budget: 1000, grace: 10, expiry: 100, payer, payee };
        let inst_g = InstanceGenesis { bushel: bushel_g.commit(), genesis_nonce: [1; 32], init_state_commit: tab_init_commit(&params) };
        let inst = inst_g.id();
        let stranger = InstanceGenesis { bushel: [9; 50], ..inst_g };
        assert_eq!(host.bind_instance_identity(bushel, stranger), Err(IdRefusal::UnknownBushel));
        assert_eq!(host.bind_instance_identity(bushel, inst_g), Ok(inst));
        // Opening it with other parameters (a smaller budget) is not the committed instance.
        let c = call(&host, payer, (bushel, inst), 0, HostOp::OpenTab(TabParams { budget: 1, ..params }));
        assert_eq!(refusal(host.submit(&c).unwrap()), Some(Refusal::Auth(AuthFailure::GenesisMismatch)));
        let open = call(&host, payer, (bushel, inst), 0, HostOp::OpenTab(params));
        assert!(host.submit(&open).unwrap().accepted().is_some());
        assert_eq!(host.tab(bushel, inst).unwrap().budget, 1000);

        // A replica of the same deployment that bound another principal at the payer's index
        // does not take the payer's tag: the tag names the payer's commitment.
        let ids = host.identities().call_binding(payer, payer, bushel, inst).unwrap();
        let mut swapped = ids;
        swapped[0] = PrincipalGenesis::of_key(&key(9)).commit();
        assert_ne!(call_binding(&open.message(), &ids), call_binding(&open.message(), &swapped));
        assert!(!k.verify(payer, &host.signing_message(&call_binding(&open.message(), &swapped)), &open.tag));

        // Class instances open only at their committed initial state.
        let ci_g = InstanceGenesis { bushel: bushel_g.commit(), genesis_nonce: [2; 32], init_state_commit: [5; 50] };
        assert_eq!(host.open_class_instance(bushel, ci_g.id(), [5; 50]), Err(ClassTurnRefusal::GenesisMismatch));
        host.bind_instance_identity(bushel, ci_g).unwrap();
        assert_eq!(host.open_class_instance(bushel, ci_g.id(), [6; 50]), Err(ClassTurnRefusal::GenesisMismatch));
        assert_eq!(host.open_class_instance(bushel, ci_g.id(), [5; 50]), Ok(()));

        // An index held by one commitment is refused to any other (shown on the registry with a
        // forced collision: two geneses cannot be made to collide here).
        let mut reg = identity::IdentityRegistry::default();
        assert_eq!(reg.bind_principal(admin_g), Ok(admin));
        assert_eq!(reg.principal_commit(admin), Some(admin_g.commit()));
        assert_eq!(reg.principal_commit(payer), None);
        assert!(host.verify_log());
    }

    #[test]
    fn grant_slices_merge_only_when_exactly_adjacent() {
        let g = |offset: u64, cap: u64| AuthGrant { root: 1, holder: 2, scope: GrantScope::Bushel(7), ops_mask: 0b11, offset, cap, expiry_era: 100, caveats: Vec::new() };
        // Adjacent in either order: the union, unit for unit.
        for (a, b) in [(g(0, 30), g(30, 50)), (g(30, 50), g(0, 30))] {
            let m = a.combine_adjacent(&b).unwrap();
            assert_eq!((m.offset, m.cap), (0, 80));
            assert!(a.attenuates(&m) && b.attenuates(&m));
        }
        // `tooth_gapped_slice_hull_forges_units`: [0, 30) and [50, 80) are disjoint but their hull
        // [0, 80) holds unit 35, which neither grant does.
        let (a, b) = (g(0, 30), g(50, 30));
        assert!(a.slice_disjoint(&b) && !a.slices_adjacent(&b));
        assert_eq!(a.combine_adjacent(&b), None);
        assert_eq!(b.combine_adjacent(&a), None);
        // Overlapping slices, and a slice that wraps past `2^64`.
        assert_eq!(g(0, 30).combine_adjacent(&g(29, 10)), None);
        assert_eq!(g(0, 30).combine_adjacent(&g(0, 30)), None);
        assert_eq!(g(u64::MAX - 5, 5).combine_adjacent(&g(u64::MAX, 1)), None);
        // The largest merge `UmemPcm.SlicesAdjacent` admits: `[0, 2^64 - 6)` and `[2^64 - 6, 2^64 - 1)`
        // abut, neither wraps, and the caps sum to `2^64 - 1 < 2^64`.
        let full = g(u64::MAX - 5, 5).combine_adjacent(&g(0, u64::MAX - 5)).unwrap();
        assert_eq!((full.offset, full.cap, full.slice_end()), (0, u64::MAX, Some(u64::MAX)));
        // Another root, another holder, scopes that do not meet.
        let other_root = AuthGrant { root: 9, ..g(30, 50) };
        let other_holder = AuthGrant { holder: 9, ..g(30, 50) };
        let other_scope = AuthGrant { scope: GrantScope::Bushel(8), ..g(30, 50) };
        for b in [other_root, other_holder, other_scope] {
            assert_eq!(g(0, 30).combine_adjacent(&b), None);
        }
        // The merge never widens: narrower scope, intersected mask, earlier expiry, all caveats.
        let c = ThirdPartyCaveat { verifier: 5, caveat_id: 1 };
        let narrow = AuthGrant { scope: GrantScope::Object(7, 3), ops_mask: 0b01, expiry_era: 40, caveats: vec![c], ..g(30, 50) };
        let m = g(0, 30).combine_adjacent(&narrow).unwrap();
        assert_eq!((m.scope, m.ops_mask, m.expiry_era, m.caveats.clone()), (GrantScope::Object(7, 3), 0b01, 40, vec![c]));
    }

    #[derive(Clone, Copy)]
    struct AnyFloor;
    impl FloorChecker for AnyFloor {
        /// A certificate is the floor digest itself.
        fn check(&self, _vk: &Digest50, floor: &Digest50, cert: &[u8]) -> bool {
            cert == floor
        }
    }

    /// A floor that pins one exit circuit. Code is live under it while its table has a method
    /// running that circuit, so a table without one has no certificate. A certificate is the
    /// table's methods, then the fields a new layout appends to the current one.
    struct ExitFloor;

    fn exit_floor(exit_circuit: &Digest50) -> Digest50 {
        digest50(b"test.floor.exit", &[exit_circuit])
    }

    fn appended_layout(old: &Digest50, fields: &[u8]) -> Digest50 {
        digest50(b"test.layout.append", &[old, fields])
    }

    fn exit_cert(table: &[MethodEntry], appended: &[u8]) -> Vec<u8> {
        let mut v = (table.len() as u32).to_le_bytes().to_vec();
        for m in table {
            v.extend_from_slice(&m.selector.to_le_bytes());
            v.extend_from_slice(&m.circuit);
        }
        v.extend_from_slice(appended);
        v
    }

    fn exit_cert_parts(cert: &[u8]) -> Option<(Vec<MethodEntry>, &[u8])> {
        let (n, mut rest) = cert.split_at_checked(4)?;
        let mut table = Vec::new();
        for _ in 0..u32::from_le_bytes(n.try_into().ok()?) {
            let (e, tail) = rest.split_at_checked(58)?;
            rest = tail;
            table.push(MethodEntry { selector: u64::from_le_bytes(e[..8].try_into().ok()?), circuit: e[8..].try_into().ok()?, confluent: false, reads_era: false });
        }
        Some((table, rest))
    }

    impl FloorChecker for ExitFloor {
        fn check(&self, vk: &Digest50, floor: &Digest50, cert: &[u8]) -> bool {
            exit_cert_parts(cert).is_some_and(|(table, _)| { table_digest(&table) == *vk && table.iter().any(|m| exit_floor(&m.circuit) == *floor)
            })
        }

        fn check_layout(&self, old: &Digest50, new: &Digest50, cert: &[u8]) -> bool {
            exit_cert_parts(cert).is_some_and(|(_, appended)| { !appended.is_empty() && appended_layout(old, appended) == *new
            })
        }
    }

    const ADMIN: PrincipalId = 10;
    const PAYER: PrincipalId = 1;
    const PAYEE: PrincipalId = 2;
    const STRANGER: PrincipalId = 9;
    const TAB_BUSHEL: BushelId = 7;

    fn keyring() -> MacKeyring {
        let mut k = MacKeyring::new();
        for p in [ADMIN, PAYER, PAYEE, STRANGER] {
            k.enroll(p, [p as u8; 32]);
        }
        k
    }

    fn local_tag(k: &MacKeyring, principal: PrincipalId, message: &Digest50) -> Option<Vec<u8>> {
        MacKeyring::tag(
            k,
            principal,
            &host_bound_message(&DEFAULT_LOCAL_HOST_ID, message),
        )
    }

    fn class(table: Vec<MethodEntry>) -> MetaState {
        MetaState {
            vk: table_digest(&table),
            floor_spec: [3u8; 50],
            controller: ADMIN,
            default_domain: Some(OrderingDomain::LocalPeer),
            min_conservation_grade: CertGrade::ImmediateZk,
            transfer_hook: None,
            method_table: table,
            layout: LAYOUT,
            layout_epoch: 0,
            ratchet_min_drop: None,
            current_measure: 0,
        }
    }

    const LAYOUT: Digest50 = [1u8; 50];

    #[allow(clippy::too_many_arguments)]
    fn signed_with(
        k: &MacKeyring,
        caller: PrincipalId,
        root: PrincipalId,
        chain: Vec<DelegationLink>,
        evidence: CallEvidence,
        target: (BushelId, InstanceId),
        seq: u64,
        op: HostOp,
    ) -> SignedCall {
        let mut c = SignedCall { caller, root, authority: CallAuthority::Chain(chain), evidence, bushel_id: target.0, instance_id: target.1, seq, op, tag: Vec::new() };
        c.tag = local_tag(& k,caller, &c.message()).unwrap();
        c
    }

    fn signed(k: &MacKeyring, caller: PrincipalId, root: PrincipalId, chain: Vec<DelegationLink>, target: (BushelId, InstanceId), seq: u64, op: HostOp) -> SignedCall {
        signed_with(k, caller, root, chain, CallEvidence::default(), target, seq, op)
    }

    /// A link to `grant`, tagged by the holder of `parent`.
    fn link(k: &MacKeyring, parent: &AuthGrant, grant: AuthGrant) -> DelegationLink {
        let tag = local_tag(& k,parent.holder, &link_message(parent, &grant)).unwrap();
        DelegationLink { grant, tag }
    }

    /// A grant from the payer to the payee on escrow `1`, with the slice `[offset, offset + cap)`.
    fn payee_grant(ops_mask: u64, offset: u64, cap: u64) -> AuthGrant {
        AuthGrant { root: PAYER, holder: PAYEE, scope: GrantScope::Object(TAB_BUSHEL, 1), ops_mask, offset, cap, expiry_era: u64::MAX, caveats: Vec::new() }
    }

    /// The payer's allowance to the payee on escrow `1`: `settle` only, the units `[0, cap)`.
    fn allowance(k: &MacKeyring, cap: u64) -> Vec<DelegationLink> {
        vec![link(k, &AuthGrant::own(PAYER), payee_grant(1 << TAB_SETTLE_BIT, 0, cap))]
    }

    fn host_with_tab(era: u64) -> (BushelHost<MacKeyring, AnyFloor>, MacKeyring) {
        let k = keyring();
        let mut h = BushelHost::new(k.clone(), AnyFloor, class(Vec::new()), AnchorView { root_era: era, now_era: era });
        let reg = signed(&k, ADMIN, ADMIN, Vec::new(), (META_BUSHEL_ID, TAB_BUSHEL), 0, HostOp::Register { genesis: class(Vec::new()), cert: vec![3u8; 50] });
        assert!(h.register_bushel(&reg).unwrap().accepted().is_some());
        let params = TabParams { asset: TAB_BUSHEL, budget: 1000, grace: 10, expiry: 100, payer: PAYER, payee: PAYEE };
        let open = signed(&k, PAYER, PAYER, Vec::new(), (TAB_BUSHEL, 1), 0, HostOp::OpenTab(params));
        assert!(h.submit(&open).unwrap().accepted().is_some());
        (h, k)
    }

    #[test]
    fn settle_needs_the_payee_and_the_payers_allowance() {
        let (mut h, k) = host_with_tab(0);
        let before = *h.tab(TAB_BUSHEL, 1).unwrap();
        // A stranger, on its own authority.
        let c = signed(&k, STRANGER, STRANGER, Vec::new(), (TAB_BUSHEL, 1), 1, HostOp::Tab(TabOp::Settle { tick: 5 }));
        assert_eq!(h.submit(&c).unwrap().refusal(), Some(Refusal::Tab(TabRefusal::UnauthorizedCaller)));
        // The payee without an allowance.
        let c = signed(&k, PAYEE, PAYEE, Vec::new(), (TAB_BUSHEL, 1), 1, HostOp::Tab(TabOp::Settle { tick: 5 }));
        assert_eq!(h.submit(&c).unwrap().refusal(), Some(Refusal::Tab(TabRefusal::UnauthorizedCaller)));
        // Refusals changed nothing and advanced nothing.
        assert_eq!(h.tab(TAB_BUSHEL, 1), Some(&before));
        assert_eq!(h.tab_seq(TAB_BUSHEL, 1), Some(1));
        // The payee with the payer's allowance, capped at 500.
        let c = signed(&k, PAYEE, PAYER, allowance(&k, 500), (TAB_BUSHEL, 1), 1, HostOp::Tab(TabOp::Settle { tick: 300 }));
        let r = h.submit(&c).unwrap();
        assert_eq!(r.accepted().unwrap().deltas, vec![AssetDelta { asset: TAB_BUSHEL, delta: 0u64.wrapping_sub(300) }]);
        assert_eq!(h.tab(TAB_BUSHEL, 1).unwrap().settled, 300);
        // Above the allowance's cap, within the escrow's budget.
        let c = signed(&k, PAYEE, PAYER, allowance(&k, 500), (TAB_BUSHEL, 1), 2, HostOp::Tab(TabOp::Settle { tick: 501 }));
        assert_eq!(h.submit(&c).unwrap().refusal(), Some(Refusal::Tab(TabRefusal::BudgetExceeded)));
        // A tick that does not advance.
        let c = signed(&k, PAYEE, PAYER, allowance(&k, 500), (TAB_BUSHEL, 1), 2, HostOp::Tab(TabOp::Settle { tick: 300 }));
        assert_eq!(h.submit(&c).unwrap().refusal(), Some(Refusal::Tab(TabRefusal::StaleTick)));
        assert!(h.verify_log());
    }

    #[test]
    fn a_forged_or_widened_chain_is_refused_before_any_step() {
        let (mut h, k) = host_with_tab(0);
        // A link tagged by the payee instead of the payer.
        let parent = AuthGrant::own(PAYER);
        let grant = payee_grant(1, 0, 1000);
        let tag = local_tag(& k,PAYEE, &link_message(&parent, &grant)).unwrap();
        let forged = vec![DelegationLink { grant, tag }];
        let c = signed(&k, PAYEE, PAYER, forged, (TAB_BUSHEL, 1), 1, HostOp::Tab(TabOp::Settle { tick: 5 }));
        assert_eq!(h.submit(&c).unwrap().refusal(), Some(Refusal::Auth(AuthFailure::BadLinkTag)));
        // A second hop that widens the first: the payee re-delegates `expire`, which it never had.
        let mut chain = allowance(&k, 500);
        let wide = AuthGrant { holder: STRANGER, ..payee_grant(1 << TAB_EXPIRE_BIT, 0, 500) };
        let hop = link(&k, &chain[0].grant, wide);
        chain.push(hop);
        let c = signed(&k, STRANGER, PAYER, chain, (TAB_BUSHEL, 1), 1, HostOp::Tab(TabOp::Expire));
        assert_eq!(h.submit(&c).unwrap().refusal(), Some(Refusal::Auth(AuthFailure::NotAnAttenuation)));
        // A replayed call: its sequence number is the target's old one.
        let c = signed(&k, PAYER, PAYER, Vec::new(), (TAB_BUSHEL, 1), 0, HostOp::Tab(TabOp::Roll { new_expiry: 200 }));
        assert_eq!(h.submit(&c).unwrap().refusal(), Some(Refusal::Auth(AuthFailure::WrongSequence)));
    }

    #[test]
    fn expire_reads_the_hosts_anchor_era_not_the_callers() {
        let (mut h, k) = host_with_tab(109);
        let c = signed(&k, PAYER, PAYER, Vec::new(), (TAB_BUSHEL, 1), 1, HostOp::Tab(TabOp::Expire));
        let r = h.submit(&c).unwrap();
        assert_eq!(r.refusal(), Some(Refusal::Tab(TabRefusal::GraceNotElapsed)));
        match &r.entry {
            LogEntry::Refused(rr) => assert_eq!((rr.caller, rr.era), (PAYER, 109)),
            LogEntry::Accepted(_) | LogEntry::CapTurn(_) => unreachable!(),
        }
        h.set_anchor(AnchorView { root_era: 110, now_era: 110 });
        let r = h.submit(&c).unwrap();
        assert_eq!(r.accepted().unwrap().deltas, vec![AssetDelta { asset: TAB_BUSHEL, delta: 0u64.wrapping_sub(1000) }]);
        // The payee cannot reclaim, and a closed escrow settles nothing.
        let c = signed(&k, PAYEE, PAYER, allowance(&k, 500), (TAB_BUSHEL, 1), 2, HostOp::Tab(TabOp::Settle { tick: 5 }));
        assert_eq!(h.submit(&c).unwrap().refusal(), Some(Refusal::Tab(TabRefusal::AlreadyClosed)));
    }

    #[test]
    fn an_upgrade_changes_vk_and_keeps_the_bushel_and_its_instances() {
        let (mut h, k) = host_with_tab(0);
        let old_vk = h.class(TAB_BUSHEL).unwrap().vk;
        let table = vec![MethodEntry { selector: 0, circuit: [8u8; 50], confluent: false, reads_era: false }];
        // Not the controller.
        let c = signed(&k, STRANGER, STRANGER, Vec::new(), (META_BUSHEL_ID, TAB_BUSHEL), 1, HostOp::Meta(MetaOp::UpgradeVk { new_table: table.clone(), new_layout: LAYOUT, cert: vec![3u8; 50] }));
        assert_eq!(h.upgrade_bushel_vk(&c).unwrap().refusal(), Some(Refusal::Meta(MetaRefusal::UnauthorizedCaller)));
        // The controller without a certificate for the floor.
        let c = signed(&k, ADMIN, ADMIN, Vec::new(), (META_BUSHEL_ID, TAB_BUSHEL), 1, HostOp::Meta(MetaOp::UpgradeVk { new_table: table.clone(), new_layout: LAYOUT, cert: vec![4u8; 50] }));
        assert_eq!(h.upgrade_bushel_vk(&c).unwrap().refusal(), Some(Refusal::Meta(MetaRefusal::FloorRegression)));
        assert_eq!(h.class(TAB_BUSHEL).unwrap().vk, old_vk);
        // The controller with one.
        let c = signed(&k, ADMIN, ADMIN, Vec::new(), (META_BUSHEL_ID, TAB_BUSHEL), 1, HostOp::Meta(MetaOp::UpgradeVk { new_table: table.clone(), new_layout: LAYOUT, cert: vec![3u8; 50] }));
        assert!(h.upgrade_bushel_vk(&c).unwrap().accepted().is_some());
        assert_ne!(h.class(TAB_BUSHEL).unwrap().vk, old_vk);
        assert_eq!(h.class(TAB_BUSHEL).unwrap().vk, table_digest(&table));
        // The escrow is still an instance of bushel 7 and its asset is still asset 7.
        assert_eq!(h.tab(TAB_BUSHEL, 1).unwrap().asset, TAB_BUSHEL);
        assert!(h.verify_log());
    }

    /// A floor checker for ratchets, mirroring `PanZk.Bushel.RatchetDemo`: each code's features
    /// and measure are looked up by its table digest. The floor `[3; 50]` permits the exit and the
    /// partial spend; the floor check asks for a subset of those with the exit in it, and the
    /// preservation check asks that the new code has every feature of the old.
    struct FeatureFloor {
        codes: BTreeMap<Digest50, (u8, u64)>,
    }

    const F_EXIT: u8 = 1;
    const F_SPEND_PARTIAL: u8 = 2;

    impl FloorChecker for FeatureFloor {
        fn check(&self, vk: &Digest50, floor: &Digest50, cert: &[u8]) -> bool {
            *floor == [3u8; 50]
                && cert == floor
                && self
                    .codes
                    .get(vk)
                    .is_some_and(|(f, _)| f & !(F_EXIT | F_SPEND_PARTIAL) == 0 && f & F_EXIT != 0)
        }

        fn measure_of(&self, vk: &Digest50) -> u64 {
            self.codes.get(vk).map_or(0, |c| c.1)
        }

        fn check_preserves(&self, old: &Digest50, new: &Digest50, _cert: &[u8]) -> bool {
            match (self.codes.get(old), self.codes.get(new)) {
                (Some((fo, _)), Some((fnew, _))) => fo & !fnew == 0,
                _ => false,
            }
        }
    }

    fn ratchet_tables() -> [Vec<MethodEntry>; 3] {
        let t = |c: u8| vec![MethodEntry { selector: 1, circuit: [c; 50], confluent: false, reads_era: false }];
        [t(0x21), t(0x22), t(0x23)]
    }

    /// The old code (both features, `1000`), the optimization (both, `600`), the lobotomy (exit
    /// only, `200`).
    fn ratchet_host() -> (BushelHost<MacKeyring, FeatureFloor>, MacKeyring) {
        let [old, opt, lob] = ratchet_tables();
        let mut codes = BTreeMap::new();
        codes.insert(table_digest(&old), (F_EXIT | F_SPEND_PARTIAL, 1000));
        codes.insert(table_digest(&opt), (F_EXIT | F_SPEND_PARTIAL, 600));
        codes.insert(table_digest(&lob), (F_EXIT, 200));
        let k = keyring();
        let h = BushelHost::new(k.clone(), FeatureFloor { codes }, class(Vec::new()), AnchorView { root_era: 0, now_era: 0 });
        (h, k)
    }

    fn ratchet_class(min_drop: Option<u64>, measure: u64) -> MetaState {
        let [old, _, _] = ratchet_tables();
        MetaState { ratchet_min_drop: min_drop, current_measure: measure, ..class(old) }
    }

    fn ratchet_op(table: &[MethodEntry]) -> HostOp {
        HostOp::Meta(MetaOp::RatchetOptimize { new_table: table.to_vec(), new_layout: LAYOUT, cert: vec![3u8; 50] })
    }

    #[test]
    fn a_stranger_ratchets_to_cheaper_code_but_not_by_dropping_a_feature() {
        let (mut h, k) = ratchet_host();
        let [old, opt, lob] = ratchet_tables();
        let reg = |k: &MacKeyring, id: BushelId, genesis: MetaState| {
            signed(k, ADMIN, ADMIN, Vec::new(), (META_BUSHEL_ID, id), 0, HostOp::Register { genesis, cert: vec![3u8; 50] })
        };
        // A genesis whose recorded measure is not its code's is refused.
        let c = reg(&k, 8, ratchet_class(Some(100), 999));
        assert_eq!(h.register_bushel(&c).unwrap().refusal(), Some(Refusal::Register(RegisterRefusal::MeasureMismatch)));
        let c = reg(&k, TAB_BUSHEL, ratchet_class(Some(100), 1000));
        assert!(h.register_bushel(&c).unwrap().accepted().is_some());
        let before = h.class(TAB_BUSHEL).unwrap().clone();

        // The lobotomy refines the floor, keeps the exit and is cheap enough: refused, it drops
        // the partial spend.
        assert!(h.floor_checker().check(&table_digest(&lob), &[3u8; 50], &[3u8; 50]));
        let c = signed(&k, STRANGER, STRANGER, Vec::new(), (META_BUSHEL_ID, TAB_BUSHEL), 1, ratchet_op(&lob));
        assert_eq!(h.ratchet_bushel_vk(&c).unwrap().refusal(), Some(Refusal::Meta(MetaRefusal::GoodhartFeatureLoss)));
        // A ratchet back to the current code lowers nothing.
        let c = signed(&k, STRANGER, STRANGER, Vec::new(), (META_BUSHEL_ID, TAB_BUSHEL), 1, ratchet_op(&old));
        assert_eq!(h.ratchet_bushel_vk(&c).unwrap().refusal(), Some(Refusal::Meta(MetaRefusal::MeasureNotReduced)));
        assert_eq!(h.class(TAB_BUSHEL), Some(&before));

        // The optimization, from a principal who is not the controller.
        let c = signed(&k, STRANGER, STRANGER, Vec::new(), (META_BUSHEL_ID, TAB_BUSHEL), 1, ratchet_op(&opt));
        assert!(h.ratchet_bushel_vk(&c).unwrap().accepted().is_some());
        let after = h.class(TAB_BUSHEL).unwrap();
        assert_eq!((after.vk, after.current_measure), (table_digest(&opt), 600));
        assert_eq!(after.controller, ADMIN);
        // `upgrade_bushel_vk` takes no ratchet, and `ratchet_bushel_vk` no upgrade.
        assert!(matches!(h.upgrade_bushel_vk(&c), Err(HostError::WrongOp)));
        assert!(h.verify_log());
    }

    #[test]
    fn a_closed_ratchet_is_the_controllers_and_never_a_no_op() {
        let (mut h, k) = ratchet_host();
        let [old, opt, _] = ratchet_tables();
        let c = signed(&k, ADMIN, ADMIN, Vec::new(), (META_BUSHEL_ID, TAB_BUSHEL), 0, HostOp::Register { genesis: ratchet_class(Some(0), 1000), cert: vec![3u8; 50] });
        assert!(h.register_bushel(&c).unwrap().accepted().is_some());
        let c = signed(&k, STRANGER, STRANGER, Vec::new(), (META_BUSHEL_ID, TAB_BUSHEL), 1, ratchet_op(&opt));
        assert_eq!(h.ratchet_bushel_vk(&c).unwrap().refusal(), Some(Refusal::Meta(MetaRefusal::UnauthorizedCaller)));
        // A least drop of `0` is still a drop of one for the controller.
        let c = signed(&k, ADMIN, ADMIN, Vec::new(), (META_BUSHEL_ID, TAB_BUSHEL), 1, ratchet_op(&old));
        assert_eq!(h.ratchet_bushel_vk(&c).unwrap().refusal(), Some(Refusal::Meta(MetaRefusal::MeasureNotReduced)));
        let c = signed(&k, ADMIN, ADMIN, Vec::new(), (META_BUSHEL_ID, TAB_BUSHEL), 1, ratchet_op(&opt));
        assert!(h.ratchet_bushel_vk(&c).unwrap().accepted().is_some());
        assert_eq!(h.class(TAB_BUSHEL).unwrap().current_measure, 600);
        // An upgrade sets the recorded measure to the new code's, cheaper or not.
        let c = signed(&k, ADMIN, ADMIN, Vec::new(), (META_BUSHEL_ID, TAB_BUSHEL), 2, HostOp::Meta(MetaOp::UpgradeVk { new_table: old.clone(), new_layout: LAYOUT, cert: vec![3u8; 50] }));
        assert!(h.upgrade_bushel_vk(&c).unwrap().accepted().is_some());
        assert_eq!(h.class(TAB_BUSHEL).unwrap().current_measure, 1000);
        assert!(h.verify_log());
    }

    #[test]
    fn a_class_without_ratchet_fields_encodes_as_before() {
        let ms = class(Vec::new());
        let mut old = Vec::new();
        old.extend_from_slice(&ms.vk);
        old.extend_from_slice(&ms.floor_spec);
        old.extend_from_slice(&ms.controller.to_le_bytes());
        old.push(1);
        old.extend_from_slice(&OrderingDomain::LocalPeer.bytes());
        old.extend_from_slice(&ms.min_conservation_grade.bytes());
        old.push(0);
        old.extend_from_slice(&table_digest(&ms.method_table));
        old.extend_from_slice(&ms.layout);
        old.extend_from_slice(&ms.layout_epoch.to_le_bytes());
        assert_eq!(ms.bytes(), old);
        // With ratchet fields the flag bit announces the tail, and the journal codec round-trips.
        for m in [ms.clone(), ratchet_class(Some(100), 1000), ratchet_class(None, 7), ratchet_class(Some(0), 0)] {
            let mut enc = Vec::new();
            crate::spined::put_meta_state(&mut enc, &m);
            let mut d = crate::spined::Dec(&enc);
            assert_eq!(crate::spined::get_meta_state(&mut d).unwrap(), m);
            assert!(d.0.is_empty());
            assert_eq!(m.bytes()[108] & META_FLAG_RATCHET != 0, m.has_ratchet_fields());
        }
        // A tail that only restates the defaults is refused: one class, one encoding.
        let mut enc = Vec::new();
        crate::spined::put_meta_state(&mut enc, &ms);
        enc[108] |= META_FLAG_RATCHET;
        enc.extend_from_slice(&[0u8; 9]);
        assert!(crate::spined::get_meta_state(&mut crate::spined::Dec(&enc)).is_err());
    }

    #[test]
    fn checkpoint_requires_disjoint_cell_kinds() {
        let (mut h, _) = host_with_tab(5);
        assert!(h.bind_pay_vaults(*h.host_id()));
        let state = [0xfa; 50];
        h.open_class_instance(TAB_BUSHEL, 2, state).unwrap();
        let mut image = h.snapshot_bytes().unwrap();
        assert!(BushelHost::from_snapshot_bytes(&h, &image).is_ok());

        // The class entry is (bushel, instance, digest). Change just the
        // instance to alias the live tab, leaving each map internally unique.
        let start = image.windows(state.len()).position(|w| w == state).unwrap();
        assert_eq!(&image[start - 8..start], &2u64.to_le_bytes());
        image[start - 8..start].copy_from_slice(&1u64.to_le_bytes());
        assert!(matches!(
            BushelHost::from_snapshot_bytes(&h, &image),
            Err(crate::spined::SpinedError::Malformed("incompatible cell states"))
        ));
        h.class_instances.insert((TAB_BUSHEL, 1), state);
        assert!(h.snapshot_bytes().is_err());
    }

    #[test]
    fn class_cell_migration_uses_the_epoch_and_live_commitment() {
        let (mut h, k) = host_with_tab(50);
        h.open_class_instance(TAB_BUSHEL, 2, [7; 50]).unwrap();
        let before = h.target_commit(TAB_BUSHEL, 2);
        assert_ne!(before, vacant_commit(TAB_BUSHEL, 2));
        let to = OrderingDomain::CheckpointSpine { domain_id: [8; 50] };
        let call = signed(&k, ADMIN, ADMIN, Vec::new(), (TAB_BUSHEL, 2), 0, HostOp::MigrateCell { to });
        let sub = h.submit(&call).unwrap();
        let receipt = sub.accepted().unwrap();
        assert_eq!(receipt.nullifier, before);
        assert_eq!(receipt.next_commit, h.target_commit(TAB_BUSHEL, 2));
        assert_ne!(before, receipt.next_commit);
        assert_eq!(h.anchor_epoch(TAB_BUSHEL, 2), 1);
        assert_eq!(h.submit(&call).unwrap().refusal(), Some(Refusal::Auth(AuthFailure::WrongSequence)));
    }

    #[test]
    fn a_federation_root_is_usable_within_its_grace_and_the_receipt_says_so() {
        let (mut h, k) = host_with_tab(50);
        // Open sibling cell `(TAB_BUSHEL, 2)` on `LocalPeer` to verify per-cell isolation!
        let params2 = TabParams { asset: TAB_BUSHEL, budget: 500, grace: 10, expiry: 100, payer: PAYER, payee: PAYEE };
        let open2 = signed(&k, PAYER, PAYER, Vec::new(), (TAB_BUSHEL, 2), 0, HostOp::OpenTab(params2));
        assert!(h.submit(&open2).unwrap().accepted().is_some());

        let fed = OrderingDomain::Federation { root_id: [5u8; 50], stale_grace_eras: 3 };
        let c = signed(&k, ADMIN, ADMIN, Vec::new(), (TAB_BUSHEL, 1), 1, HostOp::MigrateCell { to: fed });
        assert_eq!(h.migrate_cell(&c).unwrap().accepted().unwrap().domain, fed);
        assert_eq!(h.cell_domain(TAB_BUSHEL, 1), fed);
        assert_eq!(h.cell_domain(TAB_BUSHEL, 2), OrderingDomain::LocalPeer);

        // Two eras behind: cell 1 accepted with lag, while sibling cell 2 stays LocalPeer (no lag)!
        h.set_anchor(AnchorView { root_era: 50, now_era: 52 });
        let c = signed(&k, PAYER, PAYER, Vec::new(), (TAB_BUSHEL, 1), 2, HostOp::Tab(TabOp::Roll { new_expiry: 200 }));
        assert_eq!(h.submit(&c).unwrap().accepted().unwrap().stale_lag_eras, Some(2));
        // Four eras behind: cell 1's federation root is expired, yet sibling cell 2 STILL works!
        h.set_anchor(AnchorView { root_era: 50, now_era: 54 });
        let c = signed(&k, PAYER, PAYER, Vec::new(), (TAB_BUSHEL, 1), 3, HostOp::Tab(TabOp::Roll { new_expiry: 300 }));
        assert_eq!(h.submit(&c).unwrap().refusal(), Some(Refusal::Auth(AuthFailure::AnchorExpired)));
        let c2 = signed(&k, PAYER, PAYER, Vec::new(), (TAB_BUSHEL, 2), 1, HostOp::Tab(TabOp::Roll { new_expiry: 250 }));
        assert_eq!(h.submit(&c2).unwrap().accepted().unwrap().stale_lag_eras, None);

        // Cell 1 leaves the dead federation for LocalPeer, and works again!
        let c = signed(&k, ADMIN, ADMIN, Vec::new(), (TAB_BUSHEL, 1), 3, HostOp::MigrateCell { to: OrderingDomain::LocalPeer });
        assert_eq!(h.migrate_cell(&c).unwrap().accepted().unwrap().domain, OrderingDomain::LocalPeer);
        let c = signed(&k, PAYER, PAYER, Vec::new(), (TAB_BUSHEL, 1), 4, HostOp::Tab(TabOp::Roll { new_expiry: 300 }));
        assert_eq!(h.submit(&c).unwrap().accepted().unwrap().stale_lag_eras, None);
    }

    #[test]
    fn default_pinned_tab_circuit_matches_tab_step_and_proves_zk() {
        let circuit = TabCircuit::default_pinned().expect("load pinned Lean tab_escrow.wprog");
        assert_eq!(circuit.nvars(), 20);
        assert_eq!(circuit.bundle().system.word_count, 9_935);
        assert_eq!(circuit.bundle().system.num_rows(), 9_899);
        let cached = TabCircuit::default_pinned().unwrap();
        assert!(std::ptr::eq(circuit.bundle(), cached.bundle()));

        let (mut h, k) = host_with_tab(0);
        assert!(h.tab_circuit().is_some());

        // Settle through the real Lean-emitted circuit and verify full hiding ZkSlab proof.
        let ts_before = *h.tab(TAB_BUSHEL, 1).unwrap();
        let settle_call = signed(&k, PAYEE, PAYER, allowance(&k, 500), (TAB_BUSHEL, 1), 1, HostOp::Tab(TabOp::Settle { tick: 250 }));
        let (ctx, _) = h.authenticate_call(&settle_call).unwrap();
        let op = TabOp::Settle { tick: 250 };
        let args = op.args(&ctx);
        let cells_in = tab_image_cells(&ts_before, &[]);
        let (rv, cells_out, stmt, zk_proof) = circuit
            .prove_step_zk(&args, &cells_in, BinZkProfile::Everyday80, [0xA5; 32])
            .expect("prove Lean tab_escrow.wprog step in ZkSlab");
        assert_eq!(rv, 1);

        let submitted = h.submit(&settle_call).unwrap();
        let accepted = submitted.accepted().unwrap();
        let ts_after = *h.tab(TAB_BUSHEL, 1).unwrap();
        assert_eq!(cells_out, tab_image_cells(&ts_after, &accepted.deltas));
        circuit
            .verify_step_zk(&args, &cells_in, 1, &cells_out, &stmt, BinZkProfile::Everyday80, &zk_proof)
            .expect("verify Lean tab_escrow.wprog ZkSlab proof");

        // Tampering the expected output cells MUST fail verification!
        let mut bad_cells = cells_out;
        bad_cells[4] += 1;
        assert!(
            circuit
                .verify_step_zk(&args, &cells_in, 1, &bad_cells, &stmt, BinZkProfile::Everyday80, &zk_proof)
                .is_err()
        );

        // Unauthorized call returns rv == 0 and leaves all 10 memory cells unchanged.
        let unauth_call = signed(&k, STRANGER, STRANGER, Vec::new(), (TAB_BUSHEL, 1), 2, HostOp::Tab(TabOp::Settle { tick: 300 }));
        let (uctx, _) = h.authenticate_call(&unauth_call).unwrap();
        let (urv, ucells) = circuit.run(&TabOp::Settle { tick: 300 }.args(&uctx), &tab_image_cells(&ts_after, &[])).unwrap();
        assert_eq!(urv, 0);
        assert_eq!(ucells, tab_image_cells(&ts_after, &[]));
        assert_eq!(h.submit(&unauth_call).unwrap().refusal(), Some(Refusal::Tab(TabRefusal::UnauthorizedCaller)));
    }

    #[test]
    fn pinned_tab_step_circuit_loads() {
        assert_eq!(hex_lower(&sha256(TAB_STEP_WPROG_BYTES)), TAB_STEP_WPROG_SHA256);
        assert_eq!(TAB_STEP_WPROG_BYTES.len(), 1_031_380);
        let circuit = TabStepCircuit::pinned();
        // `panzk-zkvm-emit bushel-tab-step`: nvars = 22, ncells = 12, 40 ports, 15,796 rows.
        assert_eq!(circuit.nvars(), 22);
        assert_eq!(circuit.bundle.system.word_count, 15_836);
        assert_eq!(circuit.bundle.system.num_rows(), 15_796);
        // The proving circuit's bytes are not a total step (ten cells): refused at load.
        assert!(TabStepCircuit::from_wprg_bytes(TAB_ESCROW_WPROG_BYTES).is_err());
        assert!(TabStepCircuit::from_wprg_bytes(&TAB_STEP_WPROG_BYTES[..35]).is_err());
    }

    /// The reason codes of `PanZk.Bushel.Examples.tabWhy` and the shape `tabDecode` reads.
    #[test]
    fn tab_decode_reads_the_lean_codes_and_refuses_cells_no_total_step_produces() {
        let mut cells = [0u64; TAB_STEP_NCELLS];
        let s = open_tab_state();
        cells[..8].copy_from_slice(&s.cells());
        assert_eq!(tab_decode(&s, &cells), Some(StepOutcome::Accepted((s, Vec::new()))));
        cells[8] = TAB_BUSHEL;
        assert_eq!(tab_decode(&s, &cells), None, "no delta port without a delta");
        cells[9] = 0u64.wrapping_sub(5);
        cells[11] = 1;
        assert_eq!(
            tab_decode(&s, &cells),
            Some(StepOutcome::Accepted((s, vec![AssetDelta { asset: TAB_BUSHEL, delta: 0u64.wrapping_sub(5) }])))
        );
        cells[11] = 2;
        assert_eq!(tab_decode(&s, &cells), None, "a total step emits at most one delta");
        let codes = [
            (1, TabRefusal::UnauthorizedCaller),
            (2, TabRefusal::BudgetExceeded),
            (3, TabRefusal::GraceNotElapsed),
            (4, TabRefusal::AlreadyClosed),
            (5, TabRefusal::StaleTick),
            (6, TabRefusal::ExpiryRegress),
        ];
        let (mut refused, moved) = ([0u64; TAB_STEP_NCELLS], TabState { settled: 1, ..s });
        refused[..8].copy_from_slice(&s.cells());
        for (code, r) in codes {
            refused[10] = code;
            assert_eq!(tab_decode(&s, &refused), Some(StepOutcome::Refused(r)));
            assert_eq!(tab_decode(&moved, &refused), None, "a refusal leaves the state as it was");
        }
        for bad in [7, 0x100, u64::MAX] {
            refused[10] = bad;
            assert_eq!(tab_decode(&s, &refused), None, "no reason has code {bad}");
        }
    }

    /// The retired hand transcription of `tabStep`, kept only as a regression oracle for the
    /// Lean-emitted step: the host does not call it.
    fn retired_tab_step_oracle(ctx: &AuthCtx, s: &TabState, op: &TabOp) -> StepOutcome<(TabState, Vec<AssetDelta>), TabRefusal> {
        use StepOutcome::{Accepted, Refused};
        let open = |bit| ctx.acts_for(bit) == s.payer;
        match *op {
            TabOp::Settle { .. } if !(ctx.caller == s.payee && open(TAB_SETTLE_BIT)) => Refused(TabRefusal::UnauthorizedCaller),
            TabOp::Roll { .. } if !open(TAB_ROLL_BIT) => Refused(TabRefusal::UnauthorizedCaller),
            TabOp::Expire if !open(TAB_EXPIRE_BIT) => Refused(TabRefusal::UnauthorizedCaller),
            _ if s.closed != 0 => Refused(TabRefusal::AlreadyClosed),
            TabOp::Settle { tick } if s.settled >= tick => Refused(TabRefusal::StaleTick),
            TabOp::Settle { tick } if !(tick <= s.budget && ctx.grant.offset <= s.settled && tick <= ctx.slice_end()) => {
                Refused(TabRefusal::BudgetExceeded)
            }
            TabOp::Settle { tick } => Accepted((
                TabState { settled: tick, ..*s },
                vec![AssetDelta { asset: s.asset, delta: 0u64.wrapping_sub(tick.wrapping_sub(s.settled)) }],
            )),
            TabOp::Roll { new_expiry } if s.expiry > new_expiry => Refused(TabRefusal::ExpiryRegress),
            TabOp::Roll { new_expiry } => Accepted((TabState { expiry: new_expiry, ..*s }, Vec::new())),
            TabOp::Expire if !(s.expiry <= ctx.verified_era && s.grace <= ctx.verified_era.wrapping_sub(s.expiry)) => {
                Refused(TabRefusal::GraceNotElapsed)
            }
            TabOp::Expire => Accepted((
                TabState { closed: 1, ..*s },
                vec![AssetDelta { asset: s.asset, delta: 0u64.wrapping_sub(s.budget.wrapping_sub(s.settled)) }],
            )),
        }
    }

    /// Law #1 parity: the Lean-emitted total step agrees with the retired transcription on a
    /// grid that reaches every arm of `tabStep` (every refusal reason, every accepting arm, the
    /// unsigned-compare and wrap-around corners), and with the proving circuit `tabProg` on the
    /// accept word and cells.
    #[test]
    fn lean_emitted_tab_step_matches_the_retired_transcription_and_the_proving_circuit() {
        let proving = TabCircuit::default_pinned().unwrap();
        let ctx = |caller: PrincipalId, root: PrincipalId, ops_mask: u64, offset: u64, cap: u64, era: u64| AuthCtx {
            caller,
            grant: AuthGrant { root, holder: caller, scope: GrantScope::Object(TAB_BUSHEL, 1), ops_mask, offset, cap, expiry_era: u64::MAX, caveats: Vec::new() },
            target: (TAB_BUSHEL, 1),
            verified_era: era,
            amplifier: None,
            discharges: Vec::new(),
            call_digest: None,
        };
        let ctxs = [
            ctx(PAYEE, PAYER, 1 << TAB_SETTLE_BIT, 0, 500, 0),
            ctx(PAYEE, PAYER, 1 << TAB_SETTLE_BIT, 100, 50, 0),
            ctx(PAYEE, PAYER, u64::MAX, 0, u64::MAX, 115),
            ctx(PAYEE, PAYEE, u64::MAX, 0, 1000, 200),
            ctx(PAYER, PAYER, u64::MAX, 0, u64::MAX, 109),
            ctx(PAYER, PAYER, u64::MAX, 0, u64::MAX, 110),
            ctx(PAYER, PAYER, u64::MAX, 0, u64::MAX, 99),
            ctx(PAYER, PAYER, u64::MAX, 0, u64::MAX, u64::MAX),
            ctx(STRANGER, STRANGER, u64::MAX, 0, u64::MAX, 500),
            ctx(STRANGER, PAYER, 1 << TAB_ROLL_BIT, 0, 0, 500),
            ctx(STRANGER, PAYER, 1 << TAB_EXPIRE_BIT, 0, 0, 500),
        ];
        let base = open_tab_state();
        let states = [
            base,
            TabState { settled: 100, ..base },
            TabState { settled: 1000, ..base },
            TabState { closed: 1, ..base },
            TabState { closed: u64::MAX, settled: 7, ..base },
            TabState { expiry: u64::MAX - 3, grace: 2, ..base },
            TabState { budget: u64::MAX, settled: u64::MAX - 1, ..base },
        ];
        let ops = [
            TabOp::Settle { tick: 0 },
            TabOp::Settle { tick: 1 },
            TabOp::Settle { tick: 100 },
            TabOp::Settle { tick: 150 },
            TabOp::Settle { tick: 500 },
            TabOp::Settle { tick: 501 },
            TabOp::Settle { tick: 1000 },
            TabOp::Settle { tick: 1001 },
            TabOp::Settle { tick: u64::MAX },
            TabOp::Roll { new_expiry: 0 },
            TabOp::Roll { new_expiry: 100 },
            TabOp::Roll { new_expiry: 101 },
            TabOp::Roll { new_expiry: u64::MAX },
            TabOp::Expire,
        ];
        let mut seen = BTreeSet::new();
        for c in &ctxs {
            for s in &states {
                for op in &ops {
                    let lean = tab_step(c, s, op);
                    assert_eq!(lean, retired_tab_step_oracle(c, s, op), "ctx {c:?} state {s:?} op {op:?}");
                    let (rv, cells) = proving.run(&op.args(c), &tab_image_cells(s, &[])).unwrap();
                    match &lean {
                        StepOutcome::Accepted((s2, ds)) => {
                            assert_eq!((rv, cells), (1, tab_image_cells(s2, ds)));
                            seen.insert(format!("accept-{}", op.bit()));
                        }
                        StepOutcome::Refused(r) => {
                            assert_eq!((rv, cells), (0, tab_image_cells(s, &[])));
                            seen.insert(format!("{r:?}"));
                        }
                    }
                }
            }
        }
        // Every arm of `tabStep` was reached.
        for arm in [
            "accept-0", "accept-1", "accept-2", "UnauthorizedCaller", "BudgetExceeded", "GraceNotElapsed", "AlreadyClosed",
            "StaleTick", "ExpiryRegress",
        ] {
            assert!(seen.contains(arm), "arm {arm} not reached");
        }
    }

    /// Soundness of the decoding: no single-bit change of any of the twelve output cells decodes
    /// to the honest outcome (`tabDecode` is canonical), so a host cannot be fed another outcome
    /// than the one the circuit computed without the decode visibly changing or failing.
    #[test]
    fn tampered_total_step_cells_never_decode_to_the_honest_outcome() {
        let c = payee_ctx(500);
        let circuit = TabStepCircuit::pinned();
        let s = open_tab_state();
        for op in [TabOp::Settle { tick: 250 }, TabOp::Settle { tick: 600 }, TabOp::Expire, TabOp::Roll { new_expiry: 50 }] {
            let mut cells = [0u64; TAB_STEP_NCELLS];
            cells[..8].copy_from_slice(&s.cells());
            let out = circuit.run(&op.args(&c), &cells).unwrap();
            let honest = tab_decode(&s, &out).unwrap();
            assert_eq!(honest, tab_step(&c, &s, &op));
            for cell in 0..TAB_STEP_NCELLS {
                for bit in 0..64 {
                    let mut bad = out;
                    bad[cell] ^= 1 << bit;
                    assert_ne!(tab_decode(&s, &bad), Some(honest.clone()), "op {op:?} cell {cell} bit {bit}");
                }
            }
        }
    }

    #[test]
    fn an_allowance_on_one_escrow_is_nothing_on_its_sibling_or_on_the_class() {
        let (mut h, k) = host_with_tab(0);
        // A second escrow of the same bushel, with the same payer and payee.
        let params = TabParams { asset: TAB_BUSHEL, budget: 1000, grace: 10, expiry: 100, payer: PAYER, payee: PAYEE };
        let open = signed(&k, PAYER, PAYER, Vec::new(), (TAB_BUSHEL, 2), 0, HostOp::OpenTab(params));
        assert!(h.submit(&open).unwrap().accepted().is_some());
        // The allowance is on escrow 1. Presented on escrow 2 it settles nothing.
        let c = signed(&k, PAYEE, PAYER, allowance(&k, 500), (TAB_BUSHEL, 2), 1, HostOp::Tab(TabOp::Settle { tick: 5 }));
        assert_eq!(h.submit(&c).unwrap().refusal(), Some(Refusal::Tab(TabRefusal::UnauthorizedCaller)));
        assert_eq!(h.tab(TAB_BUSHEL, 2).unwrap().settled, 0);
        let c = signed(&k, PAYEE, PAYER, allowance(&k, 500), (TAB_BUSHEL, 1), 1, HostOp::Tab(TabOp::Settle { tick: 5 }));
        assert!(h.submit(&c).unwrap().accepted().is_some());
        // A link cannot widen the scope from one escrow to the bushel.
        let narrow = payee_grant(1 << TAB_SETTLE_BIT, 0, 500);
        let widened = AuthGrant { holder: STRANGER, scope: GrantScope::Bushel(TAB_BUSHEL), ..narrow.clone() };
        let chain = vec![link(&k, &AuthGrant::own(PAYER), narrow.clone()), link(&k, &narrow, widened)];
        let c = signed(&k, STRANGER, PAYER, chain, (TAB_BUSHEL, 2), 1, HostOp::Tab(TabOp::Settle { tick: 5 }));
        assert_eq!(h.submit(&c).unwrap().refusal(), Some(Refusal::Auth(AuthFailure::NotAnAttenuation)));

        // Bit 0 is `settle` on an escrow and `upgradeVk` on a class object. The controller's
        // grant of bit 0 on the bushel's instances is no authority over the bushel's class.
        assert_eq!(TAB_SETTLE_BIT, META_UPGRADE_BIT);
        let table = vec![MethodEntry { selector: 0, circuit: [8u8; 50], confluent: false, reads_era: false }];
        let upgrade = HostOp::Meta(MetaOp::UpgradeVk { new_table: table.clone(), new_layout: LAYOUT, cert: vec![3u8; 50] });
        let on_instances = AuthGrant {
            root: ADMIN,
            holder: STRANGER,
            scope: GrantScope::Bushel(TAB_BUSHEL),
            ops_mask: 1 << META_UPGRADE_BIT,
            offset: 0,
            cap: 0,
            expiry_era: u64::MAX,
            caveats: Vec::new(),
        };
        let chain = vec![link(&k, &AuthGrant::own(ADMIN), on_instances.clone())];
        let c = signed(&k, STRANGER, ADMIN, chain, (META_BUSHEL_ID, TAB_BUSHEL), 1, upgrade.clone());
        assert_eq!(h.upgrade_bushel_vk(&c).unwrap().refusal(), Some(Refusal::Meta(MetaRefusal::UnauthorizedCaller)));
        assert!(h.class(TAB_BUSHEL).unwrap().method_table.is_empty());
        // The same bit on the class object itself is.
        let on_class = AuthGrant { scope: GrantScope::Object(META_BUSHEL_ID, TAB_BUSHEL), ..on_instances };
        let chain = vec![link(&k, &AuthGrant::own(ADMIN), on_class)];
        let c = signed(&k, STRANGER, ADMIN, chain, (META_BUSHEL_ID, TAB_BUSHEL), 1, upgrade);
        assert!(h.upgrade_bushel_vk(&c).unwrap().accepted().is_some());
        assert_eq!(h.class(TAB_BUSHEL).unwrap().method_table, table);
        assert!(h.verify_log());
    }

    #[test]
    fn disjoint_slices_of_an_allowance_never_draw_the_same_unit() {
        let (mut h, k) = host_with_tab(0);
        let slice = |offset: u64, cap: u64| { vec![link(&k, &AuthGrant::own(PAYER), payee_grant(1 << TAB_SETTLE_BIT, offset, cap))]
        };
        let settle = |h: &mut BushelHost<MacKeyring, AnyFloor>, chain: Vec<DelegationLink>, seq: u64, tick: u64| {
            h.submit(&signed(&k, PAYEE, PAYER, chain, (TAB_BUSHEL, 1), seq, HostOp::Tab(TabOp::Settle { tick }))).unwrap()
        };
        let over = Some(Refusal::Tab(TabRefusal::BudgetExceeded));
        assert!(payee_grant(1, 0, 300).slice_disjoint(&payee_grant(1, 300, 200)));
        assert!(!payee_grant(1, 0, 300).slice_disjoint(&payee_grant(1, 0, 300)));
        // `[300, 500)` does not hold unit 0.
        assert_eq!(settle(&mut h, slice(300, 200), 1, 1).refusal(), over);
        // `[0, 300)` draws its 300 units and not one more.
        assert!(settle(&mut h, slice(0, 300), 1, 300).accepted().is_some());
        assert_eq!(settle(&mut h, slice(0, 300), 2, 301).refusal(), over);
        // Now `[300, 500)` draws its own 200, and not one more.
        assert!(settle(&mut h, slice(300, 200), 2, 500).accepted().is_some());
        assert_eq!(settle(&mut h, slice(300, 200), 3, 501).refusal(), over);
        assert_eq!(h.tab(TAB_BUSHEL, 1).unwrap().settled, 500);

        // A child's slice lies inside its parent's: `[400, 600)` is not inside `[0, 500)`.
        let parent = payee_grant(1 << TAB_SETTLE_BIT, 0, 500);
        let outside = AuthGrant { holder: STRANGER, offset: 400, cap: 200, ..parent.clone() };
        let chain = vec![link(&k, &AuthGrant::own(PAYER), parent.clone()), link(&k, &parent, outside)];
        let c = signed(&k, STRANGER, PAYER, chain, (TAB_BUSHEL, 1), 3, HostOp::Tab(TabOp::Settle { tick: 501 }));
        assert_eq!(h.submit(&c).unwrap().refusal(), Some(Refusal::Auth(AuthFailure::NotAnAttenuation)));
        // A slice that does not fit a word is no slice.
        assert_eq!(settle(&mut h, slice(u64::MAX, 2), 3, 501).refusal(), Some(Refusal::Auth(AuthFailure::NotAnAttenuation)));
        assert!(h.verify_log());
    }

    #[test]
    fn an_amplified_operation_takes_both_grants_under_the_roots_rule() {
        let (mut h, k) = host_with_tab(0);
        // The payer's rule: a holder of operation 3 who presents operation 4 may `roll`.
        // Neither grant permits `roll`.
        let rule = AmplifyRule { root: PAYER, sealer: 3, unsealer: 4, yields: TAB_ROLL_BIT };
        let own = AuthGrant::own(PAYER);
        let chain = |mask: u64| vec![link(&k, &own, payee_grant(mask, 0, 0))];
        let amplifier = |tagger: PrincipalId, companion: Vec<DelegationLink>| CallEvidence {
            amplifier: Some(Amplification { rule, rule_tag: local_tag(& k,tagger, &rule_message(&rule)).unwrap(), companion }),
            discharges: Vec::new(),
        };
        let call = |evidence: CallEvidence, seq: u64, op: TabOp| { signed_with(&k, PAYEE, PAYER, chain(1 << 3), evidence, (TAB_BUSHEL, 1), seq, HostOp::Tab(op))
        };
        let roll = TabOp::Roll { new_expiry: 200 };
        let unauthorized = Some(Refusal::Tab(TabRefusal::UnauthorizedCaller));
        // The sealer alone.
        assert_eq!(h.submit(&call(CallEvidence::default(), 1, roll)).unwrap().refusal(), unauthorized);
        // The sealer twice: the companion does not hold the unsealer.
        assert_eq!(h.submit(&call(amplifier(PAYER, chain(1 << 3)), 1, roll)).unwrap().refusal(), unauthorized);
        // A rule the root did not tag.
        assert_eq!(h.submit(&call(amplifier(PAYEE, chain(1 << 4)), 1, roll)).unwrap().refusal(), Some(Refusal::Auth(AuthFailure::BadRuleTag)));
        // A companion grant that is somebody else's.
        let foreign = vec![link(&k, &own, AuthGrant { holder: STRANGER, ..payee_grant(1 << 4, 0, 0) })];
        assert_eq!(h.submit(&call(amplifier(PAYER, foreign), 1, roll)).unwrap().refusal(), Some(Refusal::Auth(AuthFailure::BadLinkTag)));
        assert_eq!(h.tab(TAB_BUSHEL, 1).unwrap().expiry, 100);
        // Both, under the root's rule.
        assert!(h.submit(&call(amplifier(PAYER, chain(1 << 4)), 1, roll)).unwrap().accepted().is_some());
        assert_eq!(h.tab(TAB_BUSHEL, 1).unwrap().expiry, 200);
        // The rule yields `roll` and nothing else.
        assert_eq!(h.submit(&call(amplifier(PAYER, chain(1 << 4)), 2, TabOp::Expire)).unwrap().refusal(), unauthorized);
        assert!(h.verify_log());
    }

    #[test]
    fn a_grant_with_a_third_party_caveat_waits_for_the_verifiers_discharge() {
        let (mut h, k) = host_with_tab(5);
        // The allowance waits on the administrator's discharge of caveat 77.
        let grant = AuthGrant { caveats: vec![ThirdPartyCaveat { verifier: ADMIN, caveat_id: 77 }], ..payee_grant(1 << TAB_SETTLE_BIT, 0, 500) };
        let own = AuthGrant::own(PAYER);
        let discharge = |tagger: PrincipalId, subject: PrincipalId, nonce: u64, expiry_era: u64| {
            let token = DischargeToken {
                verifier: ADMIN,
                caveat_id: 77,
                subject,
                target_scope: GrantScope::Object(TAB_BUSHEL, 1),
                discharge_nonce: nonce,
                call_bind: None,
                expiry_era,
            };
            SignedDischarge { token, tag: local_tag(& k,tagger, &discharge_message(&token)).unwrap(), zktls: None }
        };
        let settle = |discharges: Vec<SignedDischarge>| {
            let evidence = CallEvidence { amplifier: None, discharges };
            signed_with(&k, PAYEE, PAYER, vec![link(&k, &own, grant.clone())], evidence, (TAB_BUSHEL, 1), 1, HostOp::Tab(TabOp::Settle { tick: 5 }))
        };
        let unauthorized = Some(Refusal::Tab(TabRefusal::UnauthorizedCaller));
        // No discharge.
        assert_eq!(h.submit(&settle(Vec::new())).unwrap().refusal(), unauthorized);
        // A discharge the verifier issued to somebody else.
        assert_eq!(h.submit(&settle(vec![discharge(ADMIN, STRANGER, 1, 9)])).unwrap().refusal(), unauthorized);
        // A discharge the holder wrote for itself.
        assert_eq!(h.submit(&settle(vec![discharge(PAYEE, PAYEE, 2, 9)])).unwrap().refusal(), Some(Refusal::Auth(AuthFailure::BadDischargeTag)));
        // A discharge that expired at era 4; the anchor is at era 5.
        assert_eq!(h.submit(&settle(vec![discharge(ADMIN, PAYEE, 3, 4)])).unwrap().refusal(), Some(Refusal::Auth(AuthFailure::DischargeExpired)));
        assert_eq!(h.tab(TAB_BUSHEL, 1).unwrap().settled, 0);
        // The verifier's discharge for the holder.
        assert!(h.submit(&settle(vec![discharge(ADMIN, PAYEE, 4, 9)])).unwrap().accepted().is_some());
        assert_eq!(h.tab(TAB_BUSHEL, 1).unwrap().settled, 5);
        assert!(h.discharge_consumed(ADMIN, 4));
        // A delegate cannot shed the caveat.
        let shed = AuthGrant { holder: STRANGER, caveats: Vec::new(), ..grant.clone() };
        let chain = vec![link(&k, &own, grant.clone()), link(&k, &grant, shed)];
        let c = signed(&k, STRANGER, PAYER, chain, (TAB_BUSHEL, 1), 2, HostOp::Tab(TabOp::Settle { tick: 6 }));
        assert_eq!(h.submit(&c).unwrap().refusal(), Some(Refusal::Auth(AuthFailure::NotAnAttenuation)));
        assert!(h.verify_log());
    }

    #[test]
    fn a_zktls_session_caveat_executes_only_for_a_key_committed_threshold_post() {
        use crate::zktls_oracle::tests::session::{BEARER, POST_BODY, discharge};
        use crate::zktls_oracle::{
            ZkTlsDischargeTranscript, ZkTlsSessionOracleCaveat, ZkTlsSessionTranscript,
            zktls_session_discharge_message};
        use panzk_zktls::{NotaryCommittee, request_commitment};

        let (mut h, k) = host_with_tab(5);
        let (caveat, honest) = discharge(ADMIN, 91, 2, 3);
        assert_eq!(honest.receipt.attestation.signatures.len(), 2);
        assert_eq!(
            honest.receipt.request_body_reveal,
            Some((0, POST_BODY.to_vec()))
        );
        assert!(
            !honest
                .receipt
                .request_header_template
                .windows(BEARER.len())
                .any(|w| w == BEARER)
        );
        assert!(
            honest
                .receipt
                .response_template
                .windows(b"187420000".len())
                .any(|w| w == b"187420000")
        );

        // Only the notary registers terms, and registered terms are immutable.
        let forged = local_tag(& k,PAYEE, &caveat.digest()).unwrap();
        assert_eq!(h.register_zktls_session_oracle_caveat(caveat.clone(), &forged), Err(AuthFailure::BadOracleCaveat));
        let reg = local_tag(& k,ADMIN, &caveat.digest()).unwrap();
        assert_eq!(h.register_zktls_session_oracle_caveat(caveat.clone(), &reg), Ok(()));
        assert_eq!(
            h.register_zktls_session_oracle_caveat(caveat.clone(), &reg),
            Ok(())
        );        let laxer = ZkTlsSessionOracleCaveat {
            request_body_reveal: None, ..caveat.clone() };
        let laxer_tag = local_tag(& k,ADMIN, &laxer.digest()).unwrap();
        assert_eq!(h.register_zktls_session_oracle_caveat(laxer, &laxer_tag), Err(AuthFailure::BadOracleCaveat));
        let repinned = ZkTlsSessionOracleCaveat {
            committee: NotaryCommittee::new(1, caveat.committee.member_key_hashes().to_vec())
                .unwrap(),
            ..caveat.clone()
        };
        let repinned_tag = local_tag(& k,ADMIN, &repinned.digest()).unwrap();
        assert_eq!(h.register_zktls_session_oracle_caveat(repinned, &repinned_tag), Err(AuthFailure::BadOracleCaveat));
        assert_eq!(h.zktls_session_oracle_caveat(ADMIN, 91), Some(&caveat));

        let grant = AuthGrant { caveats: vec![ThirdPartyCaveat { verifier: ADMIN, caveat_id: 91 }], ..payee_grant(1 << TAB_SETTLE_BIT, 0, 500) };
        let own = AuthGrant::own(PAYER);
        let token = |nonce: u64| DischargeToken {
            verifier: ADMIN,
            caveat_id: 91,
            subject: PAYEE,
            target_scope: GrantScope::Object(TAB_BUSHEL, 1),
            discharge_nonce: nonce,
            call_bind: None,
            expiry_era: 9,
        };
        let notarised = |nonce: u64, t: &ZkTlsSessionTranscript| {
            let message = zktls_session_discharge_message(&token(nonce), &t.wire_commitment());
            SignedDischarge { token: token(nonce), tag: local_tag(& k,ADMIN, &message).unwrap(), zktls: Some(Box::new(ZkTlsDischargeTranscript::Session(t.clone()))) }
        };
        let settle = |discharges: Vec<SignedDischarge>| {
            let evidence = CallEvidence { amplifier: None, discharges };
            signed_with(&k, PAYEE, PAYER, vec![link(&k, &own, grant.clone())], evidence, (TAB_BUSHEL, 1), 1, HostOp::Tab(TabOp::Settle { tick: 5 }))
        };
        let refused = |h: &mut BushelHost<MacKeyring, AnyFloor>, d: SignedDischarge| { h.submit(&settle(vec![d])).unwrap().refusal()
        };
        let bad_transcript = Some(Refusal::Auth(AuthFailure::BadOracleTranscript));

        // The notary's bare word, a self-vouched transcript, and a legacy free-key exchange do not suffice.
        let plain = SignedDischarge { token: token(1), tag: local_tag(& k,ADMIN, &discharge_message(&token(1))).unwrap(), zktls: None };
        assert_eq!(refused(&mut h, plain), bad_transcript);        let self_vouched = SignedDischarge {
            tag: local_tag(
                & k,PAYEE, &zktls_session_discharge_message(&token(2), &honest.wire_commitment())).unwrap(),
            ..notarised(2, &honest)
        };
        assert_eq!(refused(&mut h, self_vouched), Some(Refusal::Auth(AuthFailure::BadDischargeTag)));

        // One signer short of (2,3), and a record other than the two the quorum signed.
        let mut short = honest.clone();
        short.receipt.attestation.signatures.pop();
        assert_eq!(refused(&mut h, notarised(3, &short)), bad_transcript);
        let mut tampered = honest.clone();
        tampered.wire.response.ciphertext[0] ^= 1;
        assert_eq!(refused(&mut h, notarised(4, &tampered)), bad_transcript);
        let mut another_commitment = honest.clone();
        another_commitment
            .receipt
            .attestation
            .transcript
            .response_digest[0] ^= 1;
        let swapped_record = SignedDischarge { zktls: Some(Box::new(ZkTlsDischargeTranscript::Session(
                another_commitment))), ..notarised(5, &honest) };
        assert_eq!(refused(&mut h, swapped_record), Some(Refusal::Auth(AuthFailure::BadDischargeTag)));

        // The same proof cannot answer a caveat pinned to another request commitment.
        let wrong_request = ZkTlsSessionOracleCaveat {
            caveat_id: 92,
            expected_request_commitment: Some(request_commitment(b"POST /echo")),
            ..caveat.clone()
        };
        let wrong_reg = local_tag(&k, ADMIN, &wrong_request.digest()).unwrap();        assert_eq!(
            h.register_zktls_session_oracle_caveat(wrong_request.clone(), &wrong_reg),
            Ok(())
        );
        let wrong_grant = AuthGrant {
            caveats: vec![ThirdPartyCaveat {
                verifier: ADMIN,
                caveat_id: 92,
            }],
            ..grant.clone()
        };
        let wrong_token = DischargeToken {
            caveat_id: 92,
            ..token(6)
        };
        let wrong_discharge = SignedDischarge {
            tag: local_tag(&k,
                ADMIN, &zktls_session_discharge_message(&wrong_token, &honest.wire_commitment()),
            )
            .unwrap(),
            token: wrong_token,
            zktls: Some(Box::new(ZkTlsDischargeTranscript::Session(honest.clone()))),
        };
        let wrong_call = signed_with(
            &k,
            PAYEE,
            PAYER,
            vec![link(&k, &own, wrong_grant)],
            CallEvidence {
                amplifier: None,
                discharges: vec![wrong_discharge],
            },
            (TAB_BUSHEL, 1),
            1,
            HostOp::Tab(TabOp::Settle { tick: 5 }),
        );
        assert_eq!(h.submit(&wrong_call).unwrap().refusal(), bad_transcript);

        // Even a well-formed legacy exchange is not a host authorization path.
        let proxy = crate::zktls_oracle::tests::Proxy::new(0x71);
        let (plaintext, at) = crate::zktls_oracle::tests:: oracle_record("187.42", "", None, 0x17);
        let legacy = crate::zktls_oracle::tests:: transcript(&proxy, [0x44; 32], &plaintext, at);
        let legacy = SignedDischarge {
            token: token(7),
            tag: local_tag(
                &k,
                ADMIN,
                &zktls_session_discharge_message(&token(7), &honest.wire_commitment()))
            .unwrap(),
            zktls: Some(Box::new(ZkTlsDischargeTranscript::Legacy(legacy))),
        };
        assert_eq!(refused(&mut h, legacy), bad_transcript);
        assert_eq!(h.tab(TAB_BUSHEL, 1).unwrap().settled, 0);
        for nonce in [3, 4, 6, 7] {
        assert!(!h.discharge_consumed(ADMIN, nonce));
        }

        // The two-of-three, key-committed POST discharges the caveat and executes the guarded call once.
        assert!(h.submit(&settle(vec![notarised(8, &honest)])).unwrap().accepted().is_some());
        assert_eq!(h.tab(TAB_BUSHEL, 1).unwrap().settled, 5);
        assert!(h.discharge_consumed(ADMIN, 8));
        let again = {
            let evidence = CallEvidence { amplifier: None, discharges: vec![notarised(8, &honest)] };
            signed_with(&k, PAYEE, PAYER, vec![link(&k, &own, grant.clone())], evidence, (TAB_BUSHEL, 1), 2, HostOp::Tab(TabOp::Settle { tick: 6 }))
        };
        assert_eq!(h.submit(&again).unwrap().refusal(), Some(Refusal::Auth(AuthFailure::DischargeReplayed)));

        // A transcript attached to a caveat that registered none is refused, not ignored.
        let stray = DischargeToken { caveat_id: 77, ..token(9) };
        let stray = SignedDischarge { tag: local_tag(
                & k,ADMIN, &zktls_session_discharge_message(&stray, &honest.wire_commitment())).unwrap(),
            token: stray, zktls: Some(Box::new(ZkTlsDischargeTranscript::Session(honest))) };
        let evidence = CallEvidence { amplifier: None, discharges: vec![stray] };
        let c = signed_with(&k, PAYEE, PAYER, vec![link(&k, &own, grant.clone())], evidence, (TAB_BUSHEL, 1), 2, HostOp::Tab(TabOp::Settle { tick: 6 }));
        assert_eq!(h.submit(&c).unwrap().refusal(), bad_transcript);
        assert!(h.verify_log());
    }

    #[test]
    fn a_pqtlsn_oracle_caveat_executes_only_for_a_verified_pq_quorum_exchange() {
        use crate::zktls_oracle::tests::pqtlsn::discharge_pqtlsn;
        use crate::zktls_oracle::{
            PqTlsnOracleCaveat, PqTlsnOracleTranscript, ZkTlsDischargeTranscript,
            pqtlsn_discharge_message,
        };
        use panzk_zktls::{GROUP_MLKEM1024, GROUP_SECP256R1};

        let (mut h, k) = host_with_tab(5);
        let (caveat, honest) = discharge_pqtlsn(ADMIN, 191, GROUP_MLKEM1024, false);
        assert_eq!(honest.receipt.attestation.endorsements.len(), 2);

        // Only the notary registers terms, and registered terms are immutable.
        let forged = local_tag(&k, PAYEE, &caveat.digest()).unwrap();
        assert_eq!(h.register_pqtlsn_oracle_caveat(caveat.clone(), &forged), Err(AuthFailure::BadOracleCaveat));
        let reg = local_tag(&k, ADMIN, &caveat.digest()).unwrap();
        assert_eq!(h.register_pqtlsn_oracle_caveat(caveat.clone(), &reg), Ok(()));
        assert_eq!(h.register_pqtlsn_oracle_caveat(caveat.clone(), &reg), Ok(()));
        let mutated = PqTlsnOracleCaveat { expected_value: b"999".to_vec(), ..caveat.clone() };
        let mutated_tag = local_tag(&k, ADMIN, &mutated.digest()).unwrap();
        assert_eq!(h.register_pqtlsn_oracle_caveat(mutated, &mutated_tag), Err(AuthFailure::BadOracleCaveat));
        assert_eq!(h.pqtlsn_oracle_caveat(ADMIN, 191), Some(&caveat));

        let grant = AuthGrant {
            caveats: vec![ThirdPartyCaveat { verifier: ADMIN, caveat_id: 191 }],
            ..payee_grant(1 << TAB_SETTLE_BIT, 0, 500)
        };
        let own = AuthGrant::own(PAYER);
        let token = |nonce: u64| DischargeToken {
            verifier: ADMIN,
            caveat_id: 191,
            subject: PAYEE,
            target_scope: GrantScope::Object(TAB_BUSHEL, 1),
            discharge_nonce: nonce,
            call_bind: None,
            expiry_era: 9,
        };
        let notarised = |nonce: u64, t: &PqTlsnOracleTranscript| {
            let msg = pqtlsn_discharge_message(&token(nonce), &t.wire_commitment());
            SignedDischarge {
                token: token(nonce),
                tag: local_tag(&k, ADMIN, &msg).unwrap(),
                zktls: Some(Box::new(ZkTlsDischargeTranscript::PqTlsn(t.clone()))),
            }
        };
        let settle = |discharges: Vec<SignedDischarge>| {
            let evidence = CallEvidence { amplifier: None, discharges };
            signed_with(
                &k,
                PAYEE,
                PAYER,
                vec![link(&k, &own, grant.clone())],
                evidence,
                (TAB_BUSHEL, 1),
                1,
                HostOp::Tab(TabOp::Settle { tick: 5 }),
            )
        };
        let bad_transcript = Some(Refusal::Auth(AuthFailure::BadOracleTranscript));

        // Check group policy independently. The notaries themselves require PQ,
        // so changing the group below also invalidates their endorsements.
        assert!(caveat.group_policy.admits(GROUP_MLKEM1024).is_ok());
        assert!(caveat.group_policy.admits(GROUP_SECP256R1).is_err());
        // A changed transcript with a fresh outer notary tag is still refused.
        let mut downgraded = honest.clone();
        downgraded.receipt.attestation.transcript.named_group = GROUP_SECP256R1;
        assert_eq!(h.submit(&settle(vec![notarised(1, &downgraded)])).unwrap().refusal(), bad_transcript);

        // < t endorsements refused.
        let mut short = honest.clone();
        short.receipt.attestation.endorsements.pop();
        assert_eq!(h.submit(&settle(vec![notarised(2, &short)])).unwrap().refusal(), bad_transcript);

        // Duplicate-seat endorsements refused.
        let mut dup = honest.clone();
        dup.receipt.attestation.endorsements[1] = dup.receipt.attestation.endorsements[0].clone();
        assert_eq!(h.submit(&settle(vec![notarised(3, &dup)])).unwrap().refusal(), bad_transcript);

        // Valid MLKEM1024 2-of-4 ML-DSA-87 word-spine discharge executes the guarded Bushel call.
        assert!(h.submit(&settle(vec![notarised(4, &honest)])).unwrap().accepted().is_some());
        assert_eq!(h.tab(TAB_BUSHEL, 1).unwrap().settled, 5);
        assert!(h.discharge_consumed(ADMIN, 4));

        // The same object policy applies to a plain chain and a capability installed earlier.
        // Neither grant carries a condition of its own. A sibling's policy has no effect.
        let target = (TAB_BUSHEL, 1);
        let via_chain = signed(&k, PAYEE, PAYER, allowance(&k, 500), target, 2, HostOp::Tab(TabOp::Settle { tick: 6 }));
        let genesis = CapTable::genesis(&[(PAYEE, 0, payee_grant(1 << TAB_SETTLE_BIT, 0, 500))]).unwrap();
        assert!(h.install_cap_genesis(genesis));
        let mut via_slot = via_chain.clone().with_authority(CallAuthority::Slot(0));
        via_slot.tag = local_tag(&k, PAYEE, &via_slot.message()).unwrap();
        let condition = ThirdPartyCaveat { verifier: ADMIN, caveat_id: 191 };
        h.require_delegated_oracle(PAYER, (TAB_BUSHEL, 2), condition, &caveat.digest()).unwrap();
        for call in [&via_chain, &via_slot] {
            assert_eq!(h.authenticate_call(call).unwrap().0.acts_for(TAB_SETTLE_BIT), PAYER);
        }
        h.require_delegated_oracle(PAYER, target, condition, &caveat.digest()).unwrap();
        for call in [&via_chain, &via_slot] {
            assert_eq!(h.submit(call).unwrap().refusal(), bad_transcript);
        }
        assert_eq!(h.tab(TAB_BUSHEL, 1).unwrap().settled, 5);
        let owner = signed(&k, PAYER, PAYER, vec![], target, 2, HostOp::Tab(TabOp::Settle { tick: 6 }));
        assert!(h.authenticate_call(&owner).is_ok());
        assert!(h.verify_log());
    }

    #[test]
    fn a_discharge_is_target_scoped_call_bound_and_non_replayable() {
        let (mut h, k) = host_with_tab(5);
        // Open a sibling escrow (TAB_BUSHEL, 2) with the same payer and payee.
        let params = TabParams { asset: TAB_BUSHEL, budget: 1000, grace: 10, expiry: 100, payer: PAYER, payee: PAYEE };
        let open2 = signed(&k, PAYER, PAYER, Vec::new(), (TAB_BUSHEL, 2), 0, HostOp::OpenTab(params));
        assert!(h.submit(&open2).unwrap().accepted().is_some());

        // Bushel-wide grant waiting on verifier ADMIN for caveat 88.
        let bus_grant = AuthGrant {
            root: PAYER,
            holder: PAYEE,
            scope: GrantScope::Bushel(TAB_BUSHEL),
            ops_mask: 1 << TAB_SETTLE_BIT,
            offset: 0,
            cap: 500,
            expiry_era: u64::MAX,
            caveats: vec![ThirdPartyCaveat { verifier: ADMIN, caveat_id: 88 }],
        };
        let own = AuthGrant::own(PAYER);
        let chain = vec![link(&k, &own, bus_grant)];
        let mk_discharge = |scope: GrantScope, nonce: u64, call_bind: Option<Digest50>| {
            let token = DischargeToken {
                verifier: ADMIN,
                caveat_id: 88,
                subject: PAYEE,
                target_scope: scope,
                discharge_nonce: nonce,
                call_bind,
                expiry_era: 20,
            };
            SignedDischarge { token, tag: local_tag(& k,ADMIN, &discharge_message(&token)).unwrap(), zktls: None }
        };
        let settle_on = |inst: InstanceId, seq: u64, tick: u64, discharges: Vec<SignedDischarge>| {
            signed_with(
                &k,
                PAYEE,
                PAYER,
                chain.clone(),
                CallEvidence { amplifier: None, discharges },
                (TAB_BUSHEL, inst),
                seq,
                HostOp::Tab(TabOp::Settle { tick }),
            )
        };

        // 1. Cross-target refusal: a discharge scoped to escrow 1 CANNOT settle sibling escrow 2!
        let d_obj1 = mk_discharge(GrantScope::Object(TAB_BUSHEL, 1), 1001, None);
        assert_eq!(
            h.submit(&settle_on(2, 1, 10, vec![d_obj1.clone()])).unwrap().refusal(),
            Some(Refusal::Tab(TabRefusal::UnauthorizedCaller))
        );
        assert_eq!(h.tab(TAB_BUSHEL, 2).unwrap().settled, 0);
        // Refused call did NOT consume the discharge; it still works ONCE on escrow 1.
        assert!(!h.discharge_consumed(ADMIN, 1001));
        assert!(h.submit(&settle_on(1, 1, 10, vec![d_obj1.clone()])).unwrap().accepted().is_some());
        assert_eq!(h.tab(TAB_BUSHEL, 1).unwrap().settled, 10);
        assert!(h.discharge_consumed(ADMIN, 1001));

        // 2. Non-replayable: presenting the SAME discharge again on escrow 1 at seq 2 is refused!
        assert_eq!(
            h.submit(&settle_on(1, 2, 20, vec![d_obj1.clone()])).unwrap().refusal(),
            Some(Refusal::Auth(AuthFailure::DischargeReplayed))
        );
        assert_eq!(h.tab(TAB_BUSHEL, 1).unwrap().settled, 10);

        // 3. Duplicate nonce within a single call is refused!
        let d_dup = mk_discharge(GrantScope::Object(TAB_BUSHEL, 1), 1002, None);
        assert_eq!(
            h.submit(&settle_on(1, 2, 20, vec![d_dup.clone(), d_dup])).unwrap().refusal(),
            Some(Refusal::Auth(AuthFailure::DischargeReplayed))
        );

        // 4. Call-bound discharge: bound to the exact action_digest of `(escrow 1, seq 2, tick 25)`.
        let draft_tick25 = settle_on(1, 2, 25, Vec::new());
        let bind_digest = draft_tick25.action_digest();
        let d_call = mk_discharge(GrantScope::Object(TAB_BUSHEL, 1), 1003, Some(bind_digest));
        // Wrong tick (30 instead of 25) on the SAME escrow & seq is refused!
        assert_eq!(
            h.submit(&settle_on(1, 2, 30, vec![d_call.clone()])).unwrap().refusal(),
            Some(Refusal::Tab(TabRefusal::UnauthorizedCaller))
        );
        // Exact bound call succeeds ONCE, then replays fail with DischargeReplayed!
        assert!(h.submit(&settle_on(1, 2, 25, vec![d_call.clone()])).unwrap().accepted().is_some());
        assert_eq!(h.tab(TAB_BUSHEL, 1).unwrap().settled, 25);
        assert_eq!(
            h.submit(&settle_on(1, 3, 30, vec![d_call])).unwrap().refusal(),
            Some(Refusal::Auth(AuthFailure::DischargeReplayed))
        );

        // 5. Self-bound target check (Open Item #3): a context whose `target` names escrow 1
        //    is refused when dispatched directly onto sibling escrow 2 or onto the class object.
        let ctx_obj1 = payee_ctx(500);
        assert_eq!(ctx_obj1.acts_for_self((TAB_BUSHEL, 1), TAB_SETTLE_BIT), PAYER);
        assert_eq!(ctx_obj1.acts_for_self((TAB_BUSHEL, 2), TAB_SETTLE_BIT), PAYEE);
        assert_eq!(
            tab_step_on((TAB_BUSHEL, 2), &ctx_obj1, &open_tab_state(), &TabOp::Settle { tick: 10 }),
            StepOutcome::Refused(TabRefusal::UnauthorizedCaller)
        );
        assert_eq!(
            meta_step_on(&AnyFloor, (META_BUSHEL_ID, TAB_BUSHEL), &ctx_obj1, &class(Vec::new()), &MetaOp::SetDefaultDomain { to: Some(OrderingDomain::LocalPeer) }),
            StepOutcome::Refused(MetaRefusal::UnauthorizedCaller)
        );
        assert!(h.verify_log());
    }

    #[test]
    fn an_upgrade_that_bricks_instances_or_orphans_their_commitments_is_refused() {
        let k = keyring();
        let method = |selector: u64, circuit: Digest50| MethodEntry { selector, circuit, confluent: false, reads_era: false };
        let exit = [0xE1u8; 50];
        let genesis_table = vec![method(0, [0x51; 50]), method(9, exit)];
        let genesis = MetaState { vk: table_digest(&genesis_table), floor_spec: exit_floor(&exit), method_table: genesis_table.clone(), ..class(Vec::new()) };
        let mut h = BushelHost::new(k.clone(), ExitFloor, class(Vec::new()), AnchorView { root_era: 0, now_era: 0 });
        let reg = signed(&k, ADMIN, ADMIN, Vec::new(), (META_BUSHEL_ID, TAB_BUSHEL), 0, HostOp::Register { genesis: genesis.clone(), cert: exit_cert(&genesis_table, &[]) });
        assert!(h.register_bushel(&reg).unwrap().accepted().is_some());
        let upgrade = |seq: u64, table: &[MethodEntry], new_layout: Digest50, appended: &[u8]| {
            let op = MetaOp::UpgradeVk { new_table: table.to_vec(), new_layout, cert: exit_cert(table, appended) };
            signed(&k, ADMIN, ADMIN, Vec::new(), (META_BUSHEL_ID, TAB_BUSHEL), seq, HostOp::Meta(op))
        };
        let regression = Some(Refusal::Meta(MetaRefusal::FloorRegression));
        let incompatible = Some(Refusal::Meta(MetaRefusal::LayoutIncompatible));

        // A table with no method refuses every call. The controller cannot install it.
        assert_eq!(h.upgrade_bushel_vk(&upgrade(1, &[], LAYOUT, &[])).unwrap().refusal(), regression);
        // Nor a table that drops the exit and keeps something else.
        assert_eq!(h.upgrade_bushel_vk(&upgrade(1, &[method(0, [0x52; 50])], LAYOUT, &[])).unwrap().refusal(), regression);
        assert_eq!(h.class(TAB_BUSHEL), Some(&genesis));
        // New code that keeps the exit is installed; the layout and its epoch stay.
        let live = [method(0, [0x52; 50]), method(9, exit)];
        assert!(h.upgrade_bushel_vk(&upgrade(1, &live, LAYOUT, &[])).unwrap().accepted().is_some());
        let class_now = h.class(TAB_BUSHEL).unwrap();
        assert_eq!((class_now.vk, class_now.layout, class_now.layout_epoch), (table_digest(&live), LAYOUT, 0));

        // Another layout that the certificate does not derive from the current one.
        assert_eq!(h.upgrade_bushel_vk(&upgrade(2, &live, [2u8; 50], &[])).unwrap().refusal(), incompatible);
        assert_eq!(h.upgrade_bushel_vk(&upgrade(2, &live, [2u8; 50], b"memo")).unwrap().refusal(), incompatible);
        assert_eq!(h.class(TAB_BUSHEL).unwrap().layout_epoch, 0);
        // The current layout with a field appended: every old commitment still reads.
        let next = appended_layout(&LAYOUT, b"memo");
        assert!(h.upgrade_bushel_vk(&upgrade(2, &live, next, b"memo")).unwrap().accepted().is_some());
        assert_eq!((h.class(TAB_BUSHEL).unwrap().layout, h.class(TAB_BUSHEL).unwrap().layout_epoch), (next, 1));
        // An upgrade that keeps the layout keeps the epoch.
        assert!(h.upgrade_bushel_vk(&upgrade(3, &live, next, &[])).unwrap().accepted().is_some());
        assert_eq!(h.class(TAB_BUSHEL).unwrap().layout_epoch, 1);
        assert!(h.verify_log());
    }

    const SPINE: OrderingDomain = OrderingDomain::CheckpointSpine { domain_id: [0xA1; 50] };
    const FED: OrderingDomain = OrderingDomain::Federation { root_id: [5u8; 50], stale_grace_eras: 3 };

    fn class_on(domain: OrderingDomain) -> MetaState {
        MetaState { default_domain: Some(domain), ..class(Vec::new()) }
    }

    /// A host that is the anchor of `domain`, with the tab bushel registered on it and escrow
    /// `1` open at sequence number `1`.
    fn host_on(domain: OrderingDomain) -> (BushelHost<MacKeyring, AnyFloor>, MacKeyring) {
        let k = keyring();
        let mut h = BushelHost::new(k.clone(), AnyFloor, class(Vec::new()), AnchorView { root_era: 0, now_era: 0 })
            .with_zk_profile(BinZkProfile::Everyday80);
        h.set_home(domain);
        let reg = signed(&k, ADMIN, ADMIN, Vec::new(), (META_BUSHEL_ID, TAB_BUSHEL), 0, HostOp::Register { genesis: class_on(domain), cert: vec![3u8; 50] });
        assert!(h.register_bushel(&reg).unwrap().accepted().is_some());
        let params = TabParams { asset: TAB_BUSHEL, budget: 1000, grace: 10, expiry: 100, payer: PAYER, payee: PAYEE };
        let open = signed(&k, PAYER, PAYER, Vec::new(), (TAB_BUSHEL, 1), 0, HostOp::OpenTab(params));
        assert!(h.submit(&open).unwrap().accepted().is_some());
        (h, k)
    }

    /// [`host_on`], with the escrow held off-spine at sequence number `2`. Every host built this
    /// way has journaled the same three calls.
    fn held_host() -> (BushelHost<MacKeyring, AnyFloor>, MacKeyring) {
        let (mut h, k) = host_on(SPINE);
        let hold = signed(&k, PAYEE, PAYEE, Vec::new(), (TAB_BUSHEL, 1), 1, HostOp::Hold);
        assert!(h.submit(&hold).unwrap().accepted().is_some());
        assert!(h.is_held(TAB_BUSHEL, 1));
        (h, k)
    }

    fn settle_call(k: &MacKeyring, seq: u64, tick: u64) -> SignedCall {
        signed(k, PAYEE, PAYER, allowance(k, 500), (TAB_BUSHEL, 1), seq, HostOp::Tab(TabOp::Settle { tick }))
    }

    fn roll_call(k: &MacKeyring, seq: u64, new_expiry: u64) -> SignedCall {
        signed(k, PAYER, PAYER, Vec::new(), (TAB_BUSHEL, 1), seq, HostOp::Tab(TabOp::Roll { new_expiry }))
    }

    fn paid(amount: u64) -> Vec<AssetDelta> {
        vec![AssetDelta { asset: TAB_BUSHEL, delta: 0u64.wrapping_sub(amount) }]
    }

    #[test]
    fn two_sovereign_hosts_run_a_session_off_spine_and_settle_in_one_touch() {
        let (mut anchor, k) = held_host();
        let (mut payer_host, _) = held_host();
        let (mut payee_host, _) = held_host();
        // Registration, opening and the hold: three anchored entries on every host.
        let touches = anchor.spine_touches();
        assert_eq!(touches, 3);
        let anchor_entries = anchor.log().len();

        // The payee draws five ticks; the first turn carries a ZkSlab proof of its step.
        let mut seq = 2;
        for tick in [100u64, 250, 300, 420, 500] {
            let call = settle_call(&k, seq, tick);
            let proof = (tick == 100).then(|| { payee_host.offspine_prove_step(&call, BinZkProfile::Everyday80, [0xA5; 32]).unwrap()
            });
            let (made, turn) = payee_host.offspine_propose(&call, None).unwrap();
            assert_eq!(made.accepted().unwrap().domain, OrderingDomain::LocalPeer);
            let mut turn = turn.unwrap();
            turn.step_proof = proof;
            assert_eq!(payer_host.offspine_accept(&turn).unwrap().accepted(), Some(&turn.receipt));
            seq += 1;
        }
        // The payer extends the lease, the other way round.
        let (_, turn) = payer_host.offspine_propose(&roll_call(&k, seq, 400), None).unwrap();
        let turn = turn.unwrap();
        // A turn whose receipt claims another state is not applied.
        let mut lying = turn.clone();
        lying.receipt.next_commit = [9u8; 50];
        assert_eq!(payee_host.offspine_accept(&lying), Err(HostError::PeerDisagrees { what: "receipt" }));
        assert_eq!(payee_host.tab_seq(TAB_BUSHEL, 1), Some(7));
        assert!(payee_host.offspine_accept(&turn).unwrap().accepted().is_some());

        // Six steps, and no anchor saw any of them.
        assert_eq!(anchor.log().len(), anchor_entries);
        assert_eq!((payer_host.spine_touches(), payee_host.spine_touches()), (touches, touches));
        assert_eq!(payer_host.tab(TAB_BUSHEL, 1), payee_host.tab(TAB_BUSHEL, 1));
        assert_eq!(anchor.tab(TAB_BUSHEL, 1).unwrap().settled, 0);

        // Both parties fold the same settlement.
        let s = payee_host.fold_settlement(TAB_BUSHEL, 1).unwrap();
        assert_eq!(payer_host.fold_settlement(TAB_BUSHEL, 1).as_ref(), Some(&s));
        assert_eq!((s.turns, s.final_state.settled, s.final_state.expiry), (6, 500, 400));
        assert_eq!(s.deltas, paid(500));
        let cosign = |s: &Settlement, p: PrincipalId| (p, local_tag(& k,p, &s.message()).unwrap());

        // One party is not the cohort.
        assert_eq!(anchor.settle_offspine(&s, &[cosign(&s, PAYEE)]).refusal(), Some(Refusal::OffSpine(OffSpineRefusal::NotUnanimous)));
        // A signature on another settlement is not a signature on this one.
        let mut other = s.clone();
        other.turns = 7;
        assert_eq!(
            anchor.settle_offspine(&s, &[cosign(&s, PAYEE), cosign(&other, PAYER)]).refusal(),
            Some(Refusal::OffSpine(OffSpineRefusal::NotUnanimous))
        );
        // Both parties signing a state beyond the budget does not move the anchor.
        let mut greedy = s.clone();
        greedy.final_state.settled = 2000;
        greedy.next_commit = tab_commit(TAB_BUSHEL, 1, 8, &greedy.final_state);
        greedy.deltas = paid(2000);
        assert_eq!(
            anchor.settle_offspine(&greedy, &[cosign(&greedy, PAYER), cosign(&greedy, PAYEE)]).refusal(),
            Some(Refusal::OffSpine(OffSpineRefusal::BrokenChain))
        );
        assert_eq!(anchor.tab(TAB_BUSHEL, 1).unwrap().settled, 0);

        // The settlement: one anchored entry for the whole session.
        let cosigs = [cosign(&s, PAYER), cosign(&s, PAYEE)];
        let settled = anchor.settle_offspine(&s, &cosigs);
        assert_eq!(settled.accepted().map(|r| (r.deltas.clone(), r.domain)), Some((paid(500), SPINE)));
        assert_eq!(anchor.spine_touches(), touches + 1);
        assert_eq!(anchor.tab(TAB_BUSHEL, 1), payee_host.tab(TAB_BUSHEL, 1));
        assert_eq!(anchor.tab_seq(TAB_BUSHEL, 1), payee_host.tab_seq(TAB_BUSHEL, 1));
        // It is good once.
        assert_eq!(anchor.settle_offspine(&s, &cosigs).refusal(), Some(Refusal::OffSpine(OffSpineRefusal::NotHeld)));
        // The parties release their own holds with it, and the escrow is an ordinary one again.
        assert!(payer_host.settle_offspine(&s, &cosigs).accepted().is_some());
        assert!(payee_host.settle_offspine(&s, &cosigs).accepted().is_some());
        assert!(!payee_host.is_held(TAB_BUSHEL, 1));
        assert!(anchor.submit(&roll_call(&k, 8, 500)).unwrap().accepted().is_some());
        assert!(anchor.verify_log() && payer_host.verify_log() && payee_host.verify_log());
    }

    #[test]
    fn a_contested_exit_folds_the_chain_and_a_stale_exit_is_only_a_prefix() {
        let (mut anchor, k) = held_host();
        let (mut payee_host, _) = held_host();
        let calls: Vec<SignedCall> = [100u64, 250, 400].iter().enumerate().map(|(n, &tick)| settle_call(&k, 2 + n as u64, tick)).collect();
        for call in &calls {
            assert!(payee_host.offspine_propose(call, None).unwrap().1.is_some());
        }

        // While the escrow is held the anchor takes no single step that needs no anchor.
        assert_eq!(anchor.submit(&calls[0]).unwrap().refusal(), Some(Refusal::OffSpine(OffSpineRefusal::HeldOffSpine)));
        // A deadline is not read off-spine.
        let expire = signed(&k, PAYER, PAYER, Vec::new(), (TAB_BUSHEL, 1), 5, HostOp::Tab(TabOp::Expire));
        assert_eq!(payee_host.offspine_propose(&expire, None).unwrap().0.refusal(), Some(Refusal::OffSpine(OffSpineRefusal::NeedsAnchor)));
        // A stranger's call is not a step of the cohort.
        let stranger = signed(&k, STRANGER, STRANGER, Vec::new(), (TAB_BUSHEL, 1), 2, HostOp::Tab(TabOp::Settle { tick: 5 }));
        assert_eq!(anchor.exit_contested(&[stranger]).unwrap().refusal(), Some(Refusal::OffSpine(OffSpineRefusal::NeedsAnchor)));
        // A chain with a call left out is not a chain, and none of it is applied.
        let gap = [calls[0].clone(), calls[2].clone()];
        assert_eq!(anchor.exit_contested(&gap).unwrap().refusal(), Some(Refusal::Auth(AuthFailure::WrongSequence)));
        assert_eq!((anchor.tab(TAB_BUSHEL, 1).unwrap().settled, anchor.tab_seq(TAB_BUSHEL, 1)), (0, Some(2)));

        // An exit with only the first call is accepted: it is a prefix of the chain.
        let touches = anchor.spine_touches();
        assert_eq!(anchor.exit_contested(&calls[..1]).unwrap().accepted().unwrap().deltas, paid(100));
        // The payee shows the rest, and nothing is lost.
        assert_eq!(anchor.exit_contested(&calls[1..]).unwrap().accepted().unwrap().deltas, paid(300));
        assert_eq!(anchor.spine_touches(), touches + 2);
        assert_eq!(anchor.tab(TAB_BUSHEL, 1), payee_host.tab(TAB_BUSHEL, 1));
        assert_eq!(anchor.tab_seq(TAB_BUSHEL, 1), payee_host.tab_seq(TAB_BUSHEL, 1));
        // A call of the chain is good once.
        assert_eq!(anchor.exit_contested(&calls[..1]).unwrap().refusal(), Some(Refusal::Auth(AuthFailure::WrongSequence)));
        // The deadline call still goes to the anchor, and is refused before the grace has passed.
        assert_eq!(anchor.submit(&expire).unwrap().refusal(), Some(Refusal::Tab(TabRefusal::GraceNotElapsed)));
        assert!(anchor.verify_log());
    }

    #[test]
    fn a_filled_membrane_rides_an_off_spine_turn() {
        use crate::residual_membrane::{canonical_vault_caveat_spec, capture_membrane, prove_membrane_fill};
        let (mut payer_host, k) = held_host();
        let (mut payee_host, _) = held_host();
        // The payer's vault state stays with the payer: the payee gets the residual circuit and
        // a commitment.
        let (tables, spec) = canonical_vault_caveat_spec();
        let captured = capture_membrane(&tables, &spec, &[0, 0x3, 100], &[1000, 2], [9, 8, 7, 6]).unwrap();
        for host in [&mut payer_host, &mut payee_host] {
            assert!(host.pin_membrane(TAB_BUSHEL, 1, captured.vk_residual.clone(), captured.c_membrane, BinZkProfile::Everyday80));
        }
        // The payee's holes, filled by the payer and proved.
        let (stmt, proof) = prove_membrane_fill(&captured, &[100, 1, 2], BinZkProfile::Everyday80, [7u8; 32]).unwrap();
        assert_eq!(stmt.outputs, vec![1, 325]);
        let (_, turn) = payer_host.offspine_propose(&roll_call(&k, 2, 400), Some((stmt, proof))).unwrap();
        let turn = turn.unwrap();

        // A fill with another output is not the one proved.
        let mut forged = turn.clone();
        forged.membrane.as_mut().unwrap().0.outputs[1] = 1;
        assert_eq!(payee_host.offspine_accept(&forged), Err(HostError::PeerDisagrees { what: "membrane fill proof" }));
        assert_eq!(payee_host.tab_seq(TAB_BUSHEL, 1), Some(2));
        assert!(payee_host.offspine_accept(&turn).unwrap().accepted().is_some());
        // The fill is part of what both parties sign.
        let s = payer_host.fold_settlement(TAB_BUSHEL, 1).unwrap();
        assert_eq!(payee_host.fold_settlement(TAB_BUSHEL, 1).as_ref(), Some(&s));

        // The same step without the fill folds to another chain.
        let (mut bare, _) = held_host();
        assert!(bare.offspine_propose(&roll_call(&k, 2, 400), None).unwrap().1.is_some());
        let t = bare.fold_settlement(TAB_BUSHEL, 1).unwrap();
        assert_eq!((t.next_commit, t.final_state), (s.next_commit, s.final_state));
        assert_ne!(t.chain, s.chain);
        // No membrane pinned, no fill accepted.
        let (mut unpinned, _) = held_host();
        assert_eq!(unpinned.offspine_accept(&turn), Err(HostError::PeerDisagrees { what: "no membrane is pinned" }));
    }

    #[test]
    fn two_phase_migration_leaves_no_window_in_which_both_anchors_accept() {
        let (mut src, k) = host_on(SPINE);
        // Open a second sibling cell `(TAB_BUSHEL, 2)` on `src` to prove freezing/migrating cell 1
        // NEVER freezes sibling cell 2 or class `TAB_BUSHEL`!
        let params2 = TabParams { asset: TAB_BUSHEL, budget: 800, grace: 10, expiry: 100, payer: PAYER, payee: PAYEE };
        assert!(src.submit(&signed(&k, PAYER, PAYER, Vec::new(), (TAB_BUSHEL, 2), 0, HostOp::OpenTab(params2))).unwrap().accepted().is_some());

        let mut dst = BushelHost::new(k.clone(), AnyFloor, class(Vec::new()), AnchorView { root_era: 0, now_era: 0 });
        dst.set_home(FED);
        let freeze = |caller: PrincipalId, seq: u64, to: OrderingDomain| {
            signed(&k, caller, caller, Vec::new(), (TAB_BUSHEL, 1), seq, HostOp::Freeze { to })
        };

        // A live source has no finality receipt, and a made-up one activates nothing.
        assert_eq!(src.finality_receipt(TAB_BUSHEL, 1), None);
        let made_up = FinalityReceipt { bushel_id: TAB_BUSHEL, instance_id: 1, source: SPINE, target: FED, commit: [0u8; 50], epoch: 0 };
        let live = CellSnapshot {
            bushel_id: TAB_BUSHEL,
            instance_id: 1,
            class: src.class(TAB_BUSHEL).unwrap().clone(),
            class_seq: 1,
            tab: Some((*src.tab(TAB_BUSHEL, 1).unwrap(), 1, false)),
            class_instance: None,
        };
        assert_eq!(dst.activate_on_target(&made_up, &live, &src).refusal(), Some(Refusal::Migration(MigrationRefusal::NoFinality)));
        assert!(src.submit(&roll_call(&k, 1, 150)).unwrap().accepted().is_some());

        // Phase one on cell `(TAB_BUSHEL, 1)`, by the controller or cell payer only.
        assert_eq!(src.submit(&freeze(STRANGER, 2, FED)).unwrap().refusal(), Some(Refusal::Meta(MetaRefusal::UnauthorizedCaller)));
        assert!(src.submit(&freeze(ADMIN, 2, FED)).unwrap().accepted().is_some());
        let receipt = src.finality_receipt(TAB_BUSHEL, 1).unwrap();
        let snapshot = src.frozen_snapshot(TAB_BUSHEL, 1).unwrap();
        assert_eq!((receipt.bushel_id, receipt.instance_id, receipt.source, receipt.target, receipt.epoch), (TAB_BUSHEL, 1, SPINE, FED, 0));

        // Between phases: cell 1 is frozen on src and not yet live on dst...
        let next = roll_call(&k, 3, 200);
        assert_eq!(src.submit(&next).unwrap().refusal(), Some(Refusal::Migration(MigrationRefusal::Frozen)));
        assert!(dst.submit(&next).unwrap().accepted().is_none());
        // ...YET sibling cell `(TAB_BUSHEL, 2)` is STILL 100% live and accepts calls on `src`!
        assert!(!src.is_frozen(TAB_BUSHEL, 2));
        let sibling_roll = signed(&k, PAYER, PAYER, Vec::new(), (TAB_BUSHEL, 2), 1, HostOp::Tab(TabOp::Roll { new_expiry: 175 }));
        assert!(src.submit(&sibling_roll).unwrap().accepted().is_some());

        // The receipt activates the exact cell snapshot it commits to, on the anchor it names.
        let mut altered = snapshot.clone();
        altered.tab.as_mut().unwrap().0.settled = 999;
        assert_eq!(dst.activate_on_target(&receipt, &altered, &src).refusal(), Some(Refusal::Migration(MigrationRefusal::SnapshotMismatch)));
        let mut elsewhere = BushelHost::new(k.clone(), AnyFloor, class(Vec::new()), AnchorView { root_era: 0, now_era: 0 });
        assert_eq!(elsewhere.activate_on_target(&receipt, &snapshot, &src).refusal(), Some(Refusal::Migration(MigrationRefusal::WrongTarget)));

        // `H-11` tooth: migrating cell 1 onto a target host that ALREADY holds a LIVE cell
        // `(TAB_BUSHEL, 1)` MUST be refused (`SnapshotMismatch`) rather than clobbering it!
        let (mut occupied_dst, _) = host_on(FED);
        assert_eq!(
            occupied_dst.activate_on_target(&receipt, &snapshot, &src).refusal(),
            Some(Refusal::Migration(MigrationRefusal::SnapshotMismatch)),
            "H-11: activate_on_target must refuse overwriting an already-live target cell"
        );

        // Phase two: cell 1 activates on dst while cell 2 stays live on src!
        assert!(dst.activate_on_target(&receipt, &snapshot, &src).accepted().is_some());
        assert_eq!((dst.cell_domain(TAB_BUSHEL, 1), dst.anchor_epoch(TAB_BUSHEL, 1)), (FED, 1));
        assert_eq!(dst.tab(TAB_BUSHEL, 1), src.tab(TAB_BUSHEL, 1));
        assert!(dst.tab(TAB_BUSHEL, 2).is_none());
        assert_eq!(src.submit(&next).unwrap().refusal(), Some(Refusal::Migration(MigrationRefusal::Frozen)));
        assert!(dst.submit(&next).unwrap().accepted().is_some());
        // The receipt activates once.
        assert_eq!(dst.activate_on_target(&receipt, &snapshot, &src).refusal(), Some(Refusal::Migration(MigrationRefusal::StaleEpoch)));

        // And back again, at the next epoch (cell 1 now at seq 4 on dst).
        assert!(dst.submit(&freeze(ADMIN, 4, SPINE)).unwrap().accepted().is_some());
        let back = dst.finality_receipt(TAB_BUSHEL, 1).unwrap();
        assert_eq!((back.source, back.target, back.epoch), (FED, SPINE, 1));
        assert!(src.activate_on_target(&back, &dst.frozen_snapshot(TAB_BUSHEL, 1).unwrap(), &dst).accepted().is_some());
        assert_eq!((src.anchor_epoch(TAB_BUSHEL, 1), src.is_frozen(TAB_BUSHEL, 1), dst.is_frozen(TAB_BUSHEL, 1)), (2, false, true));
        // The first receipt does not bring the target back: its source is live again.
        assert_eq!(dst.activate_on_target(&receipt, &snapshot, &src).refusal(), Some(Refusal::Migration(MigrationRefusal::NoFinality)));
        let after = roll_call(&k, 5, 300);
        assert_eq!(dst.submit(&after).unwrap().refusal(), Some(Refusal::Migration(MigrationRefusal::Frozen)));
        assert!(src.submit(&after).unwrap().accepted().is_some());
        assert!(src.verify_log() && dst.verify_log());
    }

    // --- sparse objects ------------------------------------------------------------------

    /// `PanZk.Bushel.mroot` over a dense array of `2 ^ depth` cells.
    fn dense_mroot(cells: &[u64]) -> Digest50 {
        if cells.len() == 1 {
            return cell_leaf(cells[0]);
        }
        let (l, r) = cells.split_at(cells.len() / 2);
        cell_node(&dense_mroot(l), &dense_mroot(r))
    }

    fn payee_ctx(cap: u64) -> AuthCtx {
        AuthCtx {
            caller: PAYEE,
            grant: payee_grant(1 << TAB_SETTLE_BIT, 0, cap),
            target: (TAB_BUSHEL, 1),
            verified_era: 0,
            amplifier: None,
            discharges: Vec::new(),
            call_digest: None,
        }
    }

    fn open_tab_state() -> TabState {
        TabState { asset: TAB_BUSHEL, budget: 1000, grace: 10, expiry: 100, settled: 0, closed: 0, payer: PAYER, payee: PAYEE }
    }

    /// An object of `2 ^ depth` cells with an escrow at `cell_map` and other cells in use.
    fn sparse_object_with_tab(depth: u32, cell_map: &[u64; TAB_NCELLS]) -> SparseMerkleObject {
        let mut obj = SparseMerkleObject::new(depth).unwrap();
        for (k, v) in cell_map.iter().zip(tab_image_cells(&open_tab_state(), &[])) {
            assert!(obj.set(*k, v));
        }
        for (i, k) in [0u64, 6, 999, 12346, (1 << depth) - 2].into_iter().enumerate() {
            assert!(!cell_map.contains(&k));
            assert!(obj.set(k, 0xA000 + i as u64));
        }
        obj
    }

    #[test]
    fn a_sparse_object_commits_the_dense_merkle_root_and_opens_one_cell_by_one_path() {
        let mut obj = SparseMerkleObject::new(4).unwrap();
        let mut dense = [0u64; 16];
        assert_eq!(obj.root(), dense_mroot(&dense));
        for (k, v) in [(0u64, 7u64), (5, 11), (15, 13), (5, 0), (9, 3)] {
            assert!(obj.set(k, v));
            dense[k as usize] = v;
            assert_eq!(obj.root(), dense_mroot(&dense));
        }
        assert!(!obj.set(16, 1));
        for k in 0..16u64 {
            let o = obj.open(k).unwrap();
            assert_eq!(o.value, dense[k as usize]);
            assert_eq!(sparse_fold(4, k, o.value, &o.path), Some(obj.root()));
            assert_ne!(sparse_fold(4, k, o.value ^ 1, &o.path), Some(obj.root()));
            // The same word and path at the neighbouring cell verify only when the neighbour
            // holds that word too.
            assert_eq!(sparse_fold(4, k ^ 1, o.value, &o.path) == Some(obj.root()), dense[(k ^ 1) as usize] == o.value);
        }
        assert_eq!(sparse_fold(4, 16, 0, &obj.path(0).unwrap()), None);
    }

    fn sparse_settle_runs(depth: u32, cell_map: &[u64; TAB_NCELLS]) {
        let circuit = TabCircuit::default_pinned().unwrap();
        let mut obj = sparse_object_with_tab(depth, cell_map);
        let before = obj.clone();
        let pre_root = obj.root();
        let ctx = payee_ctx(1000);
        let op = TabOp::Settle { tick: 300 };
        let args = op.args(&ctx);

        let turn = obj.execute_turn(&circuit, cell_map, &args).unwrap().unwrap();
        assert_eq!(turn.openings.len(), TAB_NCELLS);
        assert!(turn.openings.iter().all(|o| o.path.len() == depth as usize));
        assert_eq!(turn.updates.len(), TAB_WRITTEN_CELLS.len());

        // The verifier holds the root only.
        let post_root = apply_sparse_merkle_turn(&circuit, depth, cell_map, &pre_root, &args, &turn).unwrap().unwrap();
        assert_eq!(post_root, obj.root());
        assert_ne!(post_root, pre_root);

        // The cells of the escrow are those of the host's own step.
        let StepOutcome::Accepted((s2, ds)) = tab_step(&ctx, &open_tab_state(), &op) else { panic!("the step is accepted") };
        assert_eq!(s2.settled, 300);
        for (k, v) in cell_map.iter().zip(tab_image_cells(&s2, &ds)) {
            assert_eq!(obj.get(*k), v);
        }
        // Every other cell is as it was.
        for k in [0u64, 6, 999, 12346, (1 << depth) - 2, 1, 2, 3] {
            assert_eq!(obj.get(k), before.get(k));
        }

        // The same turn does not apply twice: its openings are of the old root.
        assert_eq!(apply_sparse_merkle_turn(&circuit, depth, cell_map, &post_root, &args, &turn).unwrap(), Err(SparseRefusal::BadOpening { slot: 0 }));

        // A call the operation refuses moves nothing.
        let stale = TabOp::Settle { tick: 200 }.args(&ctx);
        let refused = obj.execute_turn(&circuit, cell_map, &stale).unwrap().unwrap();
        assert!(refused.updates.is_empty());
        assert_eq!(obj.root(), post_root);
        assert_eq!(apply_sparse_merkle_turn(&circuit, depth, cell_map, &post_root, &stale, &refused).unwrap(), Err(SparseRefusal::StepRefused));
    }

    #[test]
    fn a_sparse_turn_runs_the_pinned_escrow_circuit_over_ten_cells_of_2_16() {
        sparse_settle_runs(16, &TAB_CELL_MAP_16);
    }

    #[test]
    fn a_sparse_turn_runs_the_pinned_escrow_circuit_over_ten_cells_of_2_20() {
        sparse_settle_runs(20, &TAB_CELL_MAP_20);
    }

    #[test]
    fn a_forged_path_a_repeated_cell_and_a_stale_leaf_are_refused() {
        let circuit = TabCircuit::default_pinned().unwrap();
        let (depth, cell_map) = (16, TAB_CELL_MAP_16);
        let mut obj = sparse_object_with_tab(depth, &cell_map);
        let pre_root = obj.root();
        let ctx = payee_ctx(1000);
        let args = TabOp::Settle { tick: 300 }.args(&ctx);
        let verify = |map: &[u64], root: &Digest50, t: &SparseTurn| { apply_sparse_merkle_turn(&circuit, depth, map, root, &args, t).unwrap()
        };

        let mut holder = obj.clone();
        let turn = holder.execute_turn(&circuit, &cell_map, &args).unwrap().unwrap();
        assert_eq!(verify(&cell_map, &pre_root, &turn), Ok(holder.root()));

        // A forged sibling on the path of an opened cell.
        let mut forged = turn.clone();
        forged.openings[6].path[2][0] ^= 1;
        assert_eq!(verify(&cell_map, &pre_root, &forged), Err(SparseRefusal::BadOpening { slot: 6 }));

        // A forged sibling on the path of a written cell.
        let mut forged = turn.clone();
        forged.updates[1].path[15][7] ^= 0x80;
        assert_eq!(verify(&cell_map, &pre_root, &forged), Err(SparseRefusal::BadUpdate { entry: 1 }));

        // Two slots of the operation mapped to one cell.
        let mut repeated = cell_map;
        repeated[7] = repeated[6];
        assert_eq!(verify(&repeated, &pre_root, &turn), Err(SparseRefusal::BadCellMap));
        assert!(holder.clone().execute_turn(&circuit, &repeated, &args).unwrap().is_none());
        let mut outside = cell_map;
        outside[9] = 1 << depth;
        assert_eq!(verify(&outside, &pre_root, &turn), Err(SparseRefusal::BadCellMap));

        // A budget the object does not hold: the word no longer opens.
        let mut rich = turn.clone();
        rich.openings[1].value = 1_000_000;
        assert_eq!(verify(&cell_map, &pre_root, &rich), Err(SparseRefusal::BadOpening { slot: 1 }));

        // A stale leaf: the object moved on (`settled` is now 100) and the turn was made from
        // the state before.
        let first = obj.execute_turn(&circuit, &cell_map, &TabOp::Settle { tick: 100 }.args(&ctx)).unwrap().unwrap();
        assert_eq!(first.updates.len(), TAB_WRITTEN_CELLS.len());
        assert_eq!(verify(&cell_map, &obj.root(), &turn), Err(SparseRefusal::BadOpening { slot: 0 }));
        // A turn made from the current state, but with the old `settled` as the leaf it replaces.
        let mut current = obj.clone();
        let fresh = current.execute_turn(&circuit, &cell_map, &args).unwrap().unwrap();
        assert_eq!(verify(&cell_map, &obj.root(), &fresh), Ok(current.root()));
        let mut stale_leaf = fresh.clone();
        assert_eq!(stale_leaf.updates[1].old, 100);
        stale_leaf.updates[1].old = 0;
        assert_eq!(verify(&cell_map, &obj.root(), &stale_leaf), Err(SparseRefusal::BadUpdate { entry: 1 }));

        // Updates that leave out a written cell, or write a word the circuit did not leave.
        let mut short = turn.clone();
        short.updates.pop();
        assert_eq!(verify(&cell_map, &pre_root, &short), Err(SparseRefusal::WrongUpdates));
        let mut other = turn.clone();
        other.updates[1].new = 999;
        assert_eq!(verify(&cell_map, &pre_root, &other), Err(SparseRefusal::WrongUpdates));
    }

    fn sparse_zk_settle_runs(depth: u32, cell_map: &[u64; TAB_NCELLS], seed: [u8; 32]) {
        let circuit = TabCircuit::default_pinned().unwrap();
        let mut obj = sparse_object_with_tab(depth, cell_map);
        let before = obj.clone();
        let pre_root = obj.root();
        let ctx = payee_ctx(500);
        let op = TabOp::Settle { tick: 300 };
        let args = op.args(&ctx);

        // Reveal `(tag=0, x=1, caller=2, actor=3, era=6)` while keeping grant slice bounds
        // `(floor=4, ceil=5)` completely hidden inside the ZK witness!
        let revealed_mask: u64 = (1 << 0) | (1 << 1) | (1 << 2) | (1 << 3) | (1 << 6);
        let revealed_args = vec![args[0], args[1], args[2], args[3], args[6]];
        let profile = BinZkProfile::Everyday80;

        let turn = obj
            .execute_turn_zk(&circuit, cell_map, &args, revealed_mask, profile, seed)
            .unwrap()
            .expect("ZK sparse turn succeeds");
        assert_eq!(turn.openings.len(), TAB_NCELLS);
        assert_eq!(turn.updates.len(), TAB_WRITTEN_CELLS.len());
        assert_eq!(turn.post_root, obj.root());
        assert_eq!(turn.revealed_args, revealed_args);
        assert_eq!(turn.deltas, vec![AssetDelta { asset: TAB_BUSHEL, delta: 0u64.wrapping_sub(300) }]);

        // Verifier holds ONLY `pre_root` and `revealed_args` (NEVER sees `floor=0, ceil=500` or runs `run_cells`).
        let verified_root = apply_sparse_merkle_turn_zk(
            &circuit,
            depth,
            cell_map,
            &pre_root,
            revealed_mask,
            &revealed_args,
            profile,
            &turn,
        )
        .unwrap()
        .expect("ZK sparse turn verifies");
        assert_eq!(verified_root, obj.root());
        assert_ne!(verified_root, pre_root);

        // Untouched cells remain untouched.
        for k in [0u64, 6, 999, 12346, (1 << depth) - 2] {
            assert_eq!(obj.get(k), before.get(k));
        }

        // Tamper 1a: flip the wiring ZK sumcheck claimed value -> BadZkProof.
        let mut bad_wiring = turn.clone();
        bad_wiring.proof.wiring.tamper_for_test(|inner, _, _, _| {
            inner.parts[0].sum += dsig_binfield::BinExt::ONE;
        });
        assert_eq!(
            apply_sparse_merkle_turn_zk(
                &circuit,
                depth,
                cell_map,
                &pre_root,
                revealed_mask,
                &revealed_args,
                profile,
                &bad_wiring,
            )
            .unwrap(),
            Err(SparseRefusal::BadZkProof)
        );
        // Tamper 1b: flip the word-ops ZK segment evaluation -> BadZkProof.
        let mut bad_word = turn.clone();
        bad_word.proof.word.tamper_for_test(|inner, _, _, _| {
            inner.seg_val += dsig_binfield::BinExt::ONE;
        });
        assert_eq!(
            apply_sparse_merkle_turn_zk(
                &circuit,
                depth,
                cell_map,
                &pre_root,
                revealed_mask,
                &revealed_args,
                profile,
                &bad_word,
            )
            .unwrap(),
            Err(SparseRefusal::BadZkProof)
        );
        // Tamper 1c: profile downgrade (Everyday80 proof offered to Standard128 verifier) -> BadZkProof.
        assert_eq!(
            apply_sparse_merkle_turn_zk(
                &circuit,
                depth,
                cell_map,
                &pre_root,
                revealed_mask,
                &revealed_args,
                BinZkProfile::Standard128,
                &turn,
            )
            .unwrap(),
            Err(SparseRefusal::BadZkProof)
        );
        // Tamper 1d: mismatched revealed argument (tampered era) -> BadZkProof.
        let mut bad_arg_turn = turn.clone();
        let mut bad_revealed = revealed_args.clone();
        bad_revealed[4] = 99; // tampered era
        bad_arg_turn.revealed_args = bad_revealed.clone();
        assert_eq!(
            apply_sparse_merkle_turn_zk(
                &circuit,
                depth,
                cell_map,
                &pre_root,
                revealed_mask,
                &bad_revealed,
                profile,
                &bad_arg_turn,
            )
            .unwrap(),
            Err(SparseRefusal::BadZkProof)
        );

        // Tamper 2: forge an output update word WITH a valid recomputed Merkle path & post_root -> BadZkProof!
        let mut forged_obj = before.clone();
        let mut forged_turn = turn.clone();
        forged_turn.updates.clear();
        for (idx_u, &j) in TAB_WRITTEN_CELLS.iter().enumerate() {
            let cell_idx = cell_map[j];
            let old = forged_obj.get(cell_idx);
            let path = forged_obj.path(cell_idx).unwrap();
            let new_val = if idx_u == 1 { turn.updates[idx_u].new + 1 } else { turn.updates[idx_u].new };
            forged_obj.set(cell_idx, new_val);
            forged_turn.updates.push(SparseUpdate { index: cell_idx, old, new: new_val, path });
        }
        forged_turn.post_root = forged_obj.root();
        assert_eq!(
            apply_sparse_merkle_turn_zk(
                &circuit,
                depth,
                cell_map,
                &pre_root,
                revealed_mask,
                &revealed_args,
                profile,
                &forged_turn,
            )
            .unwrap(),
            Err(SparseRefusal::BadZkProof)
        );

        // Tamper 3: wrong deltas -> WrongUpdates.
        let mut bad_delta = turn.clone();
        bad_delta.deltas[0].delta = bad_delta.deltas[0].delta.wrapping_add(1);
        assert_eq!(
            apply_sparse_merkle_turn_zk(
                &circuit,
                depth,
                cell_map,
                &pre_root,
                revealed_mask,
                &revealed_args,
                profile,
                &bad_delta,
            )
            .unwrap(),
            Err(SparseRefusal::WrongUpdates)
        );

        // Tamper 4: wrong post_root -> PostRootMismatch.
        let mut bad_post = turn.clone();
        bad_post.post_root[0] ^= 0xFF;
        assert_eq!(
            apply_sparse_merkle_turn_zk(
                &circuit,
                depth,
                cell_map,
                &pre_root,
                revealed_mask,
                &revealed_args,
                profile,
                &bad_post,
            )
            .unwrap(),
            Err(SparseRefusal::PostRootMismatch)
        );

        // Tamper 5: cross-object transplant to a DIFFERENT cell_map with IDENTICAL opened cell values -> BadZkProof!
        let mut alt_map = *cell_map;
        alt_map[0] = 1; // unused cell in `before`, distinct from `cell_map`
        let mut alt_obj = sparse_object_with_tab(depth, &alt_map);
        let alt_pre = alt_obj.root();
        let alt_openings: Vec<SparseOpening> = alt_map.iter().map(|&k| alt_obj.open(k).unwrap()).collect();
        let mut alt_updates = Vec::new();
        for (idx_u, &j) in TAB_WRITTEN_CELLS.iter().enumerate() {
            let cell_idx = alt_map[j];
            let old = alt_obj.get(cell_idx);
            let path = alt_obj.path(cell_idx).unwrap();
            let new_val = turn.updates[idx_u].new;
            alt_obj.set(cell_idx, new_val);
            alt_updates.push(SparseUpdate { index: cell_idx, old, new: new_val, path });
        }
        let transplanted = SparseZkTurn {
            openings: alt_openings,
            updates: alt_updates,
            post_root: alt_obj.root(),
            ..turn.clone()
        };
        assert_eq!(
            apply_sparse_merkle_turn_zk(
                &circuit,
                depth,
                &alt_map,
                &alt_pre,
                revealed_mask,
                &revealed_args,
                profile,
                &transplanted,
            )
            .unwrap(),
            Err(SparseRefusal::BadZkProof)
        );

        // Refused step (tick past hidden slice ceil=500!) returns StepRefused and leaves object untouched.
        let over_args = TabOp::Settle { tick: 600 }.args(&ctx);
        let root_before_refusal = obj.root();
        assert_eq!(
            obj.execute_turn_zk(&circuit, cell_map, &over_args, revealed_mask, profile, seed).unwrap(),
            Err(SparseRefusal::StepRefused)
        );
        assert_eq!(obj.root(), root_before_refusal);
    }

    #[test]
    fn sparse_merkle_zk_turn_proves_and_verifies_tab_escrow_over_depth_16() {
        sparse_zk_settle_runs(16, &TAB_CELL_MAP_16, [0x41; 32]);
    }

    #[test]
    fn sparse_merkle_zk_turn_proves_and_verifies_tab_escrow_over_depth_20() {
        sparse_zk_settle_runs(20, &TAB_CELL_MAP_20, [0x42; 32]);
    }

    // --- capabilities in slots -------------------------------------------------------------

    const ALICE: PrincipalId = 21;
    const BOB: PrincipalId = 22;
    const CAROL: PrincipalId = 23;
    const DAVE: PrincipalId = 24;

    fn bob_tab_grant(holder: PrincipalId, cap: u64) -> AuthGrant {
        AuthGrant { root: BOB, holder, scope: GrantScope::Object(TAB_BUSHEL, 1), ops_mask: 1 << TAB_SETTLE_BIT, offset: 0, cap, expiry_era: u64::MAX, caveats: Vec::new() }
    }

    /// A capability that only points: no operation, no unit.
    fn pointer(root: PrincipalId, holder: PrincipalId) -> AuthGrant {
        AuthGrant { root, holder, scope: GrantScope::Any, ops_mask: 0, offset: 0, cap: 0, expiry_era: u64::MAX, caveats: Vec::new() }
    }

    /// Bob pays Carol through escrow `1`. Alice holds Bob's allowance of 500 units on it and a
    /// pointer to Carol. Carol and Dave hold nothing.
    fn cap_host() -> (BushelHost<MacKeyring, AnyFloor>, MacKeyring) {
        let mut k = MacKeyring::new();
        for p in [ADMIN, ALICE, BOB, CAROL, DAVE] {
            k.enroll(p, [p as u8; 32]);
        }
        let mut h = BushelHost::new(k.clone(), AnyFloor, class(Vec::new()), AnchorView { root_era: 0, now_era: 0 });
        let reg = signed(&k, ADMIN, ADMIN, Vec::new(), (META_BUSHEL_ID, TAB_BUSHEL), 0, HostOp::Register { genesis: class(Vec::new()), cert: vec![3u8; 50] });
        assert!(h.register_bushel(&reg).unwrap().accepted().is_some());
        let params = TabParams { asset: TAB_BUSHEL, budget: 1000, grace: 10, expiry: 100, payer: BOB, payee: CAROL };
        let open = signed(&k, BOB, BOB, Vec::new(), (TAB_BUSHEL, 1), 0, HostOp::OpenTab(params));
        assert!(h.submit(&open).unwrap().accepted().is_some());
        let genesis = CapTable::genesis(&[(ALICE, 0, bob_tab_grant(ALICE, 500)), (ALICE, 1, pointer(CAROL, ALICE))]).unwrap();
        assert!(h.install_cap_genesis(genesis));
        (h, k)
    }

    fn slot_settle(h: &BushelHost<MacKeyring, AnyFloor>, k: &MacKeyring, caller: PrincipalId, slot: u32, tick: u64) -> SignedCall {
        let seq = h.tab_seq(TAB_BUSHEL, 1).unwrap();
        let mut c = SignedCall {
            caller,
            root: BOB,
            authority: CallAuthority::Slot(slot),
            evidence: CallEvidence::default(),
            bushel_id: TAB_BUSHEL,
            instance_id: 1,
            seq,
            op: HostOp::Tab(TabOp::Settle { tick }),
            tag: Vec::new(),
        };
        c.tag = local_tag(& k,caller, &c.message()).unwrap();
        c
    }

    fn take(h: &mut BushelHost<MacKeyring, AnyFloor>, k: &MacKeyring, actor: PrincipalId, turn: CapTurn) -> Result<(), CapRefusal> {
        let seq = h.cap_turn_seq(actor);
        let tag = local_tag(& k,actor, &cap_turn_message(actor, seq, &turn)).unwrap();
        h.cap_turn(actor, seq, &turn, &tag)
    }

    #[test]
    fn alice_introduces_carol_to_a_slice_of_bobs_escrow_and_dave_is_refused() {
        let (mut h, k) = cap_host();
        let no_cap = Some(Refusal::Auth(AuthFailure::NoCapability));

        // Before the introduction Carol holds nothing on Bob.
        assert!(!h.caps().edge(CAROL, BOB) && !h.caps().edge(BOB, CAROL));
        let early = slot_settle(&h, &k, CAROL, 0, 60);
        assert_eq!(h.submit(&early).unwrap().refusal(), no_cap);

        // Alice hands Carol the units `[0, 100)` of the 500 she holds. Bob takes no turn.
        let bob_before = h.caps().node_root(BOB);
        let introduce = CapTurn::Delegate { cap_slot: 0, via_slot: 1, child: bob_tab_grant(CAROL, 100), dst_slot: 0 };
        assert_eq!(take(&mut h, &k, ALICE, introduce.clone()), Ok(()));
        assert!(h.caps().edge(CAROL, BOB) && !h.caps().edge(BOB, CAROL));
        assert_eq!(h.caps().node_root(BOB), bob_before);
        assert_eq!(h.caps().invoke_via_slot(CAROL, 0, (TAB_BUSHEL, 1), TAB_SETTLE_BIT).map(|g| g.cap), Ok(100));
        assert_eq!(h.caps().invoke_via_slot(CAROL, 0, (TAB_BUSHEL, 1), TAB_ROLL_BIT), Err(CapRefusal::NotPermitted));
        assert_eq!(h.caps().invoke_via_slot(CAROL, 0, (TAB_BUSHEL, 2), TAB_SETTLE_BIT), Err(CapRefusal::OutOfScope));

        // Carol invokes Bob's escrow through her slot, within the slice.
        let settle = slot_settle(&h, &k, CAROL, 0, 60);
        assert!(h.submit(&settle).unwrap().accepted().is_some());
        assert_eq!(h.tab(TAB_BUSHEL, 1).unwrap().settled, 60);
        // Past the slice the escrow refuses her: the slot confers 100 units, not Alice's 500.
        let over = slot_settle(&h, &k, CAROL, 0, 150);
        assert!(matches!(h.submit(&over).unwrap().refusal(), Some(Refusal::Tab(_))));
        assert_eq!(h.tab(TAB_BUSHEL, 1).unwrap().settled, 60);

        // Carol shows the capability in her slot against the commitment of her node.
        let carol_root = h.caps().node_root(CAROL);
        let (cap, openings) = h.caps().open_slot(CAROL, 0).unwrap();
        assert_eq!(cap.ancestors, vec![h.caps().slot(ALICE, 0).unwrap().id]);
        assert!(verify_cap_slot(&carol_root, 0, &cap, &openings));
        let mut wider = cap.clone();
        wider.grant.cap = 500;
        assert!(!verify_cap_slot(&carol_root, 0, &wider, &openings));
        assert!(!verify_cap_slot(&carol_root, 1, &cap, &openings));

        // She cannot widen it, nor hand on more than she holds.
        assert_eq!(take(&mut h, &k, CAROL, CapTurn::Mint { slot: 5 }), Ok(()));
        let widen = CapTurn::Delegate { cap_slot: 0, via_slot: 5, child: bob_tab_grant(CAROL, 500), dst_slot: 6 };
        assert_eq!(take(&mut h, &k, CAROL, widen), Err(CapRefusal::NotAnAttenuation));

        // Dave has no path to Bob: no slot, nothing to delegate from, and nobody who holds Bob
        // holds Dave.
        let dave = slot_settle(&h, &k, DAVE, 0, 70);
        assert_eq!(h.submit(&dave).unwrap().refusal(), no_cap);
        let grab = CapTurn::Delegate { cap_slot: 0, via_slot: 0, child: bob_tab_grant(DAVE, 100), dst_slot: 0 };
        assert_eq!(take(&mut h, &k, DAVE, grab.clone()), Err(CapRefusal::SlotEmpty));
        assert_eq!(take(&mut h, &k, DAVE, CapTurn::Mint { slot: 0 }), Ok(()));
        assert_eq!(take(&mut h, &k, DAVE, grab), Err(CapRefusal::NotAnAttenuation));
        assert_eq!(take(&mut h, &k, DAVE, CapTurn::Revoke { slot: 0 }), Ok(()));
        // Carol cannot hand hers to Dave either: she holds no capability to him.
        let leak = CapTurn::Delegate { cap_slot: 0, via_slot: 5, child: bob_tab_grant(DAVE, 50), dst_slot: 1 };
        assert_eq!(take(&mut h, &k, CAROL, leak), Err(CapRefusal::WrongRecipient));
        assert!(!h.caps().edge(DAVE, BOB));
        let dave = slot_settle(&h, &k, DAVE, 0, 70);
        assert_eq!(h.submit(&dave).unwrap().refusal(), no_cap);
        // A turn tagged by someone else is not Dave's to take for Alice.
        let forged_tag = local_tag(
            & k,DAVE, &cap_turn_message(ALICE, h.cap_turn_seq(ALICE), &introduce)).unwrap();
        assert_eq!(h.cap_turn(ALICE, h.cap_turn_seq(ALICE), &introduce, &forged_tag), Err(CapRefusal::BadTurnTag));

        // Alice revokes. Carol's slot is empty, her old opening is of a node that is gone, and
        // a replay of the introduction is refused.
        assert_eq!(take(&mut h, &k, ALICE, CapTurn::Revoke { slot: 0 }), Ok(()));
        assert!(h.caps().slot(ALICE, 0).is_some() && h.caps().slot(CAROL, 0).is_none());
        assert!(!h.caps().edge(CAROL, BOB));
        assert!(!verify_cap_slot(&h.caps().node_root(CAROL), 0, &cap, &openings));
        let late = slot_settle(&h, &k, CAROL, 0, 80);
        assert_eq!(h.submit(&late).unwrap().refusal(), no_cap);
        let replay_tag = local_tag(& k,ALICE, &cap_turn_message(ALICE, 0, &introduce)).unwrap();
        assert_eq!(h.cap_turn(ALICE, 0, &introduce, &replay_tag), Err(CapRefusal::WrongSequence));
        assert!(h.caps().slot(CAROL, 0).is_none());
        assert_eq!(h.tab(TAB_BUSHEL, 1).unwrap().settled, 60);
        assert!(h.verify_log());
    }

    /// Drift B-1 (`panzk/docs/DRIFT_LEDGER.md`): a slot's grant whose slice wraps past `2^64`
    /// makes no call context, as `CapGraph.slotCtx` requires `sliceHi < 2^64`.
    #[test]
    fn a_slot_grant_whose_slice_wraps_makes_no_call_context() {
        let wrapping = AuthGrant { offset: u64::MAX - 99, ..bob_tab_grant(CAROL, 200) };
        assert_eq!(wrapping.slice_end(), None);
        assert!(CapTable::genesis(&[(CAROL, 0, wrapping.clone())]).is_none());
        let fitting = AuthGrant { offset: u64::MAX - 200, ..bob_tab_grant(CAROL, 200) };
        assert!(CapTable::genesis(&[(CAROL, 0, fitting)]).is_some());

        // A table that holds one anyway (built past `genesis`) does not authorize through it.
        let (mut h, k) = cap_host();
        h.caps.put(CAROL, 3, Vec::new(), wrapping);
        let call = slot_settle(&h, &k, CAROL, 3, 60);
        assert_eq!(h.submit(&call).unwrap().refusal(), Some(Refusal::Auth(AuthFailure::NotAnAttenuation)));
        assert_eq!(h.tab(TAB_BUSHEL, 1).unwrap().settled, 0);

        // Nor does a snapshot carry one back in, while the same snapshot with a fitting grant in
        // that slot loads.
        let host_id = h.host_id;
        assert!(h.bind_pay_vaults(host_id));
        let fitting = AuthGrant { offset: u64::MAX - 200, ..bob_tab_grant(CAROL, 200) };
        let mut fits = h.clone();
        fits.caps.put(CAROL, 3, Vec::new(), fitting);
        assert!(BushelHost::from_snapshot_bytes(&fits, &fits.snapshot_bytes().unwrap()).is_ok());
        let loaded = BushelHost::from_snapshot_bytes(&h, &h.snapshot_bytes().unwrap()).map(|_| ());
        assert!(matches!(loaded, Err(crate::spined::SpinedError::Malformed("invalid capability slot"))));
    }

    #[test]
    fn a_capability_table_takes_its_genesis_once_and_a_slot_once() {
        let (mut h, k) = cap_host();
        assert!(!h.install_cap_genesis(CapTable::new()));
        assert!(CapTable::genesis(&[(ALICE, 0, bob_tab_grant(CAROL, 1))]).is_none());
        assert!(CapTable::genesis(&[(ALICE, 0, pointer(BOB, ALICE)), (ALICE, 0, pointer(CAROL, ALICE))]).is_none());
        // A recipient's slot that is taken is not overwritten.
        let first = CapTurn::Delegate { cap_slot: 0, via_slot: 1, child: bob_tab_grant(CAROL, 100), dst_slot: 0 };
        let second = CapTurn::Delegate { cap_slot: 0, via_slot: 1, child: bob_tab_grant(CAROL, 400), dst_slot: 0 };
        assert_eq!(take(&mut h, &k, ALICE, first), Ok(()));
        assert_eq!(take(&mut h, &k, ALICE, second), Err(CapRefusal::SlotTaken));
        assert_eq!(h.caps().slot(CAROL, 0).unwrap().grant.cap, 100);
        // Carol drops it; the slot is free again and her node commits to nothing.
        let empty = CapTable::new().node_root(CAROL);
        assert_ne!(h.caps().node_root(CAROL), empty);
        assert_eq!(take(&mut h, &k, CAROL, CapTurn::Drop { slot: 0 }), Ok(()));
        assert_eq!(h.caps().node_root(CAROL), empty);
        assert_eq!(take(&mut h, &k, CAROL, CapTurn::Drop { slot: 0 }), Err(CapRefusal::SlotEmpty));
        assert!(h.verify_log());
    }

    #[test]
    fn capability_turns_are_journaled_in_the_hash_chained_audit_log() {
        let (mut h, k) = cap_host();
        let take_logged = |h: &mut BushelHost<MacKeyring, AnyFloor>, actor: PrincipalId, turn: CapTurn| {
            let seq = h.cap_turn_seq(actor);
            let tag = local_tag(& k,actor, &cap_turn_message(actor, seq, &turn)).unwrap();
            h.cap_turn_logged(actor, seq, &turn, &tag)
        };

        // 1. Mint
        let carol_pre = h.caps().node_root(CAROL);
        let mint_sub = take_logged(&mut h, CAROL, CapTurn::Mint { slot: 5 }).unwrap();
        let mint_r = mint_sub.cap_turn().expect("Mint journaled as CapTurnReceipt");
        assert_eq!((mint_r.actor, mint_r.seq, mint_r.affected_node, mint_r.revoked_count), (CAROL, 0, CAROL, 0));
        assert_eq!(mint_r.pre_root, carol_pre);
        assert_eq!(mint_r.post_root, h.caps().node_root(CAROL));
        assert_eq!(mint_r.cap_digest, h.caps().slot(CAROL, 5).map(cap_digest));

        // 2. Delegate
        let carol_before_del = h.caps().node_root(CAROL);
        let del = CapTurn::Delegate { cap_slot: 0, via_slot: 1, child: bob_tab_grant(CAROL, 100), dst_slot: 0 };
        let del_sub = take_logged(&mut h, ALICE, del).unwrap();
        let del_r = del_sub.cap_turn().expect("Delegate journaled as CapTurnReceipt");
        assert_eq!((del_r.actor, del_r.affected_node, del_r.revoked_count), (ALICE, CAROL, 0));
        assert_eq!(del_r.pre_root, carol_before_del);
        assert_eq!(del_r.post_root, h.caps().node_root(CAROL));
        assert_eq!(del_r.cap_digest, h.caps().slot(CAROL, 0).map(cap_digest));

        // 3. Revoke
        let table_before_rev = h.caps().table_root();
        let rev_sub = take_logged(&mut h, ALICE, CapTurn::Revoke { slot: 0 }).unwrap();
        let rev_r = rev_sub.cap_turn().expect("Revoke journaled as CapTurnReceipt");
        assert_eq!((rev_r.actor, rev_r.affected_node, rev_r.revoked_count), (ALICE, ALICE, 1));
        assert_eq!(rev_r.pre_root, table_before_rev);
        assert_eq!(rev_r.post_root, h.caps().table_root());
        assert_ne!(rev_r.pre_root, rev_r.post_root);

        // 4. Drop
        let carol_before_drop = h.caps().node_root(CAROL);
        let drop_sub = take_logged(&mut h, CAROL, CapTurn::Drop { slot: 5 }).unwrap();
        let drop_r = drop_sub.cap_turn().expect("Drop journaled as CapTurnReceipt");
        assert_eq!((drop_r.actor, drop_r.affected_node, drop_r.cap_digest), (CAROL, CAROL, None));
        assert_eq!(drop_r.pre_root, carol_before_drop);
        assert_eq!(drop_r.post_root, h.caps().node_root(CAROL));
        assert!(h.verify_log());

        // Tampering ANY journaled CapTurnReceipt breaks verify_log()!
        let mut tampered = h.clone();
        if let LogEntry::CapTurn(ref mut r) = tampered.log[del_sub.index] {
            r.revoked_count = 99;
        } else {
            panic!("expected CapTurn entry");
        }
        assert!(!tampered.verify_log());
    }

    #[test]
    fn dvch0001_payword_voucher_settles_incrementally_on_bushel_host_and_rejects_forgeries() {
        use dregg_tab::{CheckpointedTabPayer, TabTickVerifier};

        let (mut h, k) = host_with_tab(10);
        let payword_id = [0x42u8; 32];
        let allowance_id = [0xA1u8; 32];
        let chain_id = bushel_tab_chain_id(&DEFAULT_LOCAL_HOST_ID, TAB_BUSHEL, 1, &payword_id, &allowance_id, PAYER, PAYEE);
        let max_ticks = 200u32;
        let fee_per_tick = 5u64; // 200 * 5 = 1000 == tab.budget

        let (mut payer_stream, pay_root) =
            CheckpointedTabPayer::new(payword_id, allowance_id, chain_id, max_ticks, [0x77u8; 32]).unwrap();
        let mut verifier = TabTickVerifier::new(
            payword_id,
            allowance_id,
            chain_id,
            pay_root,
            max_ticks,
            fee_per_tick,
            32,
        )
        .unwrap();

        let pw_params = TabPaywordParams {
            payword_id,
            allowance_id,
            chain_id,
            pay_root,
            max_ticks,
            fee_per_tick,
            max_step_ticks: 32,
            worker: PAYEE,
        };

        // Stranger cannot pin PayWord root onto payer's escrow.
        let bad_pin = signed(&k, STRANGER, STRANGER, Vec::new(), (TAB_BUSHEL, 1), 1, HostOp::PinPayword(pw_params));
        assert_eq!(h.submit(&bad_pin).unwrap().refusal(), Some(Refusal::Tab(TabRefusal::UnauthorizedCaller)));

        // A chain of another ledger (any `chain_id` but this escrow's own) is not pinned here.
        let foreign = TabPaywordParams { chain_id: [0x5Au8; 32], ..pw_params };
        let foreign_pin = signed(&k, PAYER, PAYER, Vec::new(), (TAB_BUSHEL, 1), 1, HostOp::PinPayword(foreign));
        assert_eq!(
            h.submit(&foreign_pin).unwrap().refusal(),
            Some(Refusal::Payword(PaywordRefusal::ForeignChainId))
        );
        assert!(h.tab_payword(TAB_BUSHEL, 1).is_none());

        // Payer pins `pay_root` onto open Tab escrow `(TAB_BUSHEL, 1)`.
        let pin = signed(&k, PAYER, PAYER, Vec::new(), (TAB_BUSHEL, 1), 1, HostOp::PinPayword(pw_params));
        assert!(h.submit(&pin).unwrap().accepted().is_some());
        assert_eq!(h.tab_payword(TAB_BUSHEL, 1).unwrap().last_tip, pay_root);

        let hold = signed(&k, PAYER, PAYER, Vec::new(), (TAB_BUSHEL, 1), 2, HostOp::Hold);
        let pinned = h.target_commit(TAB_BUSHEL, 1);
        assert_eq!(h.submit(&hold).unwrap().refusal(), Some(Refusal::Payword(PaywordRefusal::AlreadyPinned)));
        assert_eq!(h.target_commit(TAB_BUSHEL, 1), pinned);
        assert!(!h.holds.contains_key(&(TAB_BUSHEL, 1)));

        // Stream 10 ticks through `TabTickVerifier` and settle the single `108 B` `DVCH0001` voucher!
        for _ in 0..10 {
            verifier.verify_tick(&payer_stream.next_tick().unwrap()).unwrap();
        }
        let v10 = verifier.current_voucher();
        let v10_wire = v10.to_wire_bytes();
        assert_eq!(&v10_wire[0..8], &TAB_VOUCHER_WIRE_MAGIC);
        assert_eq!(v10_wire.len(), TAB_VOUCHER_WIRE_BYTES);

        // The worker the anchor records directs each settlement; nobody else can.
        let by = |who: PrincipalId, wire: &[u8; TAB_VOUCHER_WIRE_BYTES]| PaywordPayout {
            binding: PAYWORD_PAYOUT_LEDGER,
            worker_tag: local_tag(
                & k,who, &payword_payout_message(TAB_BUSHEL, 1, wire, &PAYWORD_PAYOUT_LEDGER))
                .unwrap(),
        };
        for thief in [STRANGER, PAYER] {
            assert_eq!(
                h.settle_payword_voucher(TAB_BUSHEL, 1, &v10_wire, &by(thief, &v10_wire)).unwrap().refusal(),
                Some(Refusal::Payword(PaywordRefusal::PayeeNotWorker))
            );
        }
        // The worker's tag aims one payout: carried with another binding it settles nothing.
        let redirected = PaywordPayout { binding: [7u8; 50], ..by(PAYEE, &v10_wire) };
        assert_eq!(
            h.settle_payword_voucher(TAB_BUSHEL, 1, &v10_wire, &redirected).unwrap().refusal(),
            Some(Refusal::Payword(PaywordRefusal::PayeeNotWorker))
        );
        let stolen = signed(
            &k,
            STRANGER,
            STRANGER,
            Vec::new(),
            (TAB_BUSHEL, 1),
            2,
            HostOp::SettlePaywordVoucher { voucher_bytes: v10_wire },
        );
        assert_eq!(
            h.submit(&stolen).unwrap().refusal(),
            Some(Refusal::Payword(PaywordRefusal::PayeeNotWorker))
        );
        assert_eq!(h.tab(TAB_BUSHEL, 1).unwrap().settled, 0);

        // Tampered magic, tampered preimage, and wrong tab_id MUST all be refused!
        let mut bad_magic = v10_wire;
        bad_magic[0] ^= 1;
        assert_eq!(
            h.settle_payword_voucher(TAB_BUSHEL, 1, &bad_magic, &by(PAYEE, &bad_magic)).unwrap().refusal(),
            Some(Refusal::Payword(PaywordRefusal::MalformedVoucher))
        );
        let mut bad_pre = v10_wire;
        bad_pre[90] ^= 1;
        assert_eq!(
            h.settle_payword_voucher(TAB_BUSHEL, 1, &bad_pre, &by(PAYEE, &bad_pre)).unwrap().refusal(),
            Some(Refusal::Payword(PaywordRefusal::InvalidPreimage))
        );
        let mut bad_tid = v10_wire;
        bad_tid[10] ^= 1;
        assert_eq!(
            h.settle_payword_voucher(TAB_BUSHEL, 1, &bad_tid, &by(PAYEE, &bad_tid)).unwrap().refusal(),
            Some(Refusal::Payword(PaywordRefusal::TabIdMismatch))
        );

        // Honest `108 B` `DVCH0001` settlement advances `settled` by `10 * 5 = 50` and emits `-50` delta!
        let sub10 = h.settle_payword_voucher(TAB_BUSHEL, 1, &v10_wire, &by(PAYEE, &v10_wire)).unwrap();
        assert_eq!(sub10.accepted().unwrap().deltas, paid(50));
        assert_eq!(h.tab(TAB_BUSHEL, 1).unwrap().settled, 50);
        assert_eq!(h.tab_payword(TAB_BUSHEL, 1).unwrap().settled_ticks, 10);
        assert_eq!(h.tab_payword(TAB_BUSHEL, 1).unwrap().last_tip, v10.preimage);

        // Replaying the same `v10` voucher is refused (`StaleOrOutOfRange`).
        assert_eq!(
            h.settle_payword_voucher(TAB_BUSHEL, 1, &v10_wire, &by(PAYEE, &v10_wire)).unwrap().refusal(),
            Some(Refusal::Payword(PaywordRefusal::StaleOrOutOfRange))
        );

        // Advance 40 more ticks (to tick 50): single jump `delta = 40 > max_step_ticks = 32` is
        // refused BEFORE hashing (`StepTooLarge`), while an intermediate checkpoint at tick 35
        // followed by tick 50 succeeds!
        let mut v35_wire = [0u8; TAB_VOUCHER_WIRE_BYTES];
        for t in 11..=50u32 {
            verifier.verify_tick(&payer_stream.next_tick().unwrap()).unwrap();
            if t == 35 {
                v35_wire = verifier.current_voucher().to_wire_bytes();
            }
        }
        let v50_wire = verifier.current_voucher().to_wire_bytes();
        assert_eq!(
            h.settle_payword_voucher(TAB_BUSHEL, 1, &v50_wire, &by(PAYEE, &v50_wire)).unwrap().refusal(),
            Some(Refusal::Payword(PaywordRefusal::StepTooLarge))
        );
        let sub35 = h.settle_payword_voucher(TAB_BUSHEL, 1, &v35_wire, &by(PAYEE, &v35_wire)).unwrap();
        assert_eq!(sub35.accepted().unwrap().deltas, paid(25 * fee_per_tick));
        let sub50 = h.settle_payword_voucher(TAB_BUSHEL, 1, &v50_wire, &by(PAYEE, &v50_wire)).unwrap();
        assert_eq!(sub50.accepted().unwrap().deltas, paid(15 * fee_per_tick));
        assert_eq!(h.tab(TAB_BUSHEL, 1).unwrap().settled, 50 * fee_per_tick);
        assert_eq!(h.tab_payword(TAB_BUSHEL, 1).unwrap().settled_ticks, 50);
        assert!(h.verify_log());
    }

    #[test]
    fn contested_exit_clock_freeze_beats_counterparty_stalling_but_rejects_pre_hold_expired_grants() {
        // Hold is initiated at era 10; payer gave payee a grant expiring at era 15.
        let (mut anchor, k) = host_on(SPINE);
        anchor.set_anchor(AnchorView { root_era: 10, now_era: 10 });
        let hold = signed(&k, PAYEE, PAYEE, Vec::new(), (TAB_BUSHEL, 1), 1, HostOp::Hold);
        assert!(anchor.submit(&hold).unwrap().accepted().is_some());
        assert_eq!(anchor.hold_era(TAB_BUSHEL, 1), Some(10));

        // Grant expiring at era 15 (live at hold era 10!), plus a second grant that had ALREADY
        // expired at era 9 (before hold era 10!).
        let own = AuthGrant::own(PAYER);
        let grant_exp15 = AuthGrant { expiry_era: 15, ..payee_grant(1 << TAB_SETTLE_BIT, 0, 500) };
        let chain_exp15 = vec![link(&k, &own, grant_exp15)];
        let grant_exp9 = AuthGrant { expiry_era: 9, ..payee_grant(1 << TAB_SETTLE_BIT, 0, 500) };
        let chain_exp9 = vec![link(&k, &own, grant_exp9)];

        let call1 = signed(&k, PAYEE, PAYER, chain_exp15.clone(), (TAB_BUSHEL, 1), 2, HostOp::Tab(TabOp::Settle { tick: 150 }));
        let call2 = signed(&k, PAYEE, PAYER, chain_exp15, (TAB_BUSHEL, 1), 3, HostOp::Tab(TabOp::Settle { tick: 350 }));
        let pre_expired = signed(&k, PAYEE, PAYER, chain_exp9, (TAB_BUSHEL, 1), 2, HostOp::Tab(TabOp::Settle { tick: 50 }));

        // Silent counterparty stalls well past grant expiry (era 15) all the way to era 40!
        anchor.set_anchor(AnchorView { root_era: 40, now_era: 40 });

        // 1. A grant that was ALREADY expired BEFORE the hold began (`9 < 10`) is STILL refused!
        assert_eq!(
            anchor.exit_contested(&[pre_expired]).unwrap().refusal(),
            Some(Refusal::Auth(AuthFailure::GrantExpired))
        );

        // 2. Honest contested exit (even split into prefix + suffix at eras 40 and 45!) SUCCEEDS
        //    because expiry is evaluated against the frozen hold era `10 <= 15`, NOT era `40`/`45`!
        let r1 = anchor.exit_contested(&[call1]).unwrap();
        assert_eq!(r1.accepted().unwrap().deltas, paid(150));
        assert_eq!(anchor.hold_era(TAB_BUSHEL, 1), Some(10));
        assert_eq!(anchor.contest_initiated_era(TAB_BUSHEL, 1), Some(40));

        anchor.set_anchor(AnchorView { root_era: 45, now_era: 45 });
        let r2 = anchor.exit_contested(&[call2]).unwrap();
        assert_eq!(r2.accepted().unwrap().deltas, paid(200));
        assert_eq!(anchor.tab(TAB_BUSHEL, 1).unwrap().settled, 350);
        assert!(anchor.verify_log());
    }

    /// Three members share an object off-spine. One stops signing. The last checkpoint all three
    /// signed and its public leaf log take each of the others' cells to the anchor: an old
    /// checkpoint is replaced inside the challenge window, a stalled grant is judged at the era
    /// the contest began, and no cell is paid twice or on another member's word.
    #[test]
    fn a_silent_cohort_member_cannot_hold_the_other_members_cells() {
        const COHORT: InstanceId = 5;
        let (alice, bob, carol) = (PAYER, PAYEE, STRANGER);
        let (mut anchor, k) = host_on(SPINE);
        anchor.set_anchor(AnchorView { root_era: 10, now_era: 10 });
        let depth = 8;
        let salts = [[0xA1u8; 32], [0xB1u8; 32], [0xC1u8; 32]];
        let mut object = SaltedSparseMerkleObject::new(depth).unwrap();
        for (cell, value) in [(0u64, 100u64), (1, 50), (2, 25)] {
            assert!(object.set_leaf(cell, salted_leaf(value, &salts[cell as usize])));
        }
        let params = PeerCohortParams {
            cohort: vec![alice, bob, carol],
            asset: TAB_BUSHEL,
            escrow: 175,
            depth,
            owners: [(0, alice), (1, bob), (2, carol)].into_iter().collect(),
            challenge_eras: 4,
        };
        let genesis = CohortCheckpoint { bushel_id: TAB_BUSHEL, instance_id: COHORT, seq: 0, root: object.root() };
        let sign = |who: &[PrincipalId], message: &Digest50| -> Vec<(PrincipalId, Vec<u8>)> {
            who.iter().map(|p| (*p, local_tag(& k,*p, message).unwrap())).collect()
        };
        let all = [alice, bob, carol];

        // Two of three tags do not put the object under the anchor; three do, and the escrow enters.
        let open = peer_open_message(&genesis, &params);
        let cell = (TAB_BUSHEL, COHORT);
        assert!(anchor.class_instances.insert(cell, [9; 50]).is_none());
        let occupied = anchor.hold_peer_cohort(&genesis, params.clone(), object.clone(), &sign(&all, &open));
        assert_eq!(occupied.refusal(), Some(Refusal::Auth(AuthFailure::UnknownTarget)));
        assert!(anchor.peer_cohort(TAB_BUSHEL, COHORT).is_none());
        assert_eq!(anchor.class_instances.remove(&cell), Some([9; 50]));
        let refused = anchor.hold_peer_cohort(&genesis, params.clone(), object.clone(), &sign(&[alice, bob], &open));
        assert_eq!(refused.refusal(), Some(Refusal::OffSpine(OffSpineRefusal::NotUnanimous)));
        let opened = anchor.hold_peer_cohort(&genesis, params, object.clone(), &sign(&all, &open));
        assert_eq!(opened.accepted().unwrap().deltas, vec![AssetDelta { asset: TAB_BUSHEL, delta: 175 }]);

        // Off-spine, Alice pays Bob 30. Both written leaves are public; all three sign the root.
        let (salt_a2, salt_b2) = ([0xA2u8; 32], [0xB2u8; 32]);
        let log = [
            SaltedLeafDelta { index: 0, new_leaf: salted_leaf(70, &salt_a2) },
            SaltedLeafDelta { index: 1, new_leaf: salted_leaf(80, &salt_b2) },
        ];
        let mut bob_view = object.clone();
        for d in &log {
            assert!(bob_view.set_leaf(d.index, d.new_leaf));
        }
        let cp1 = CohortCheckpoint { bushel_id: TAB_BUSHEL, instance_id: COHORT, seq: 1, root: bob_view.root() };
        let cp1_sigs = sign(&all, &cp1.message());
        // Carol signs nothing from here on, so no later step of the cohort is unanimous.
        let exit = |host: &BushelHost<MacKeyring, AnyFloor>, who: PrincipalId, cell: u64, value: u64, salt: LeafSalt| {
            let seq = host.peer_call_seq(TAB_BUSHEL, COHORT).unwrap();
            signed(&k, who, who, Vec::new(), (TAB_BUSHEL, COHORT), seq, HostOp::PeerExit { cell, value, salt })
        };
        let off_spine = |r: OffSpineRefusal| Some(Refusal::OffSpine(r));

        // Before any checkpoint is shown no cell is paid.
        let early = exit(&anchor, bob, 1, 50, salts[1]);
        assert_eq!(anchor.contested_peer_cell_exit(&early).unwrap().refusal(), off_spine(OffSpineRefusal::ChallengeOpen));

        // Alice shows the old state, in which she still has 100.
        anchor.set_anchor(AnchorView { root_era: 20, now_era: 20 });
        let stale_sigs = sign(&all, &genesis.message());
        assert!(anchor.sync_peer_checkpoint(&genesis, &stale_sigs, &[]).accepted().is_some());
        // Shown again it does not restart the window, and a checkpoint Carol never signed is none.
        assert_eq!(anchor.sync_peer_checkpoint(&genesis, &stale_sigs, &[]).refusal(), off_spine(OffSpineRefusal::BrokenChain));
        let cp2 = CohortCheckpoint { seq: 2, ..cp1 };
        assert_eq!(
            anchor.sync_peer_checkpoint(&cp2, &sign(&[alice, bob], &cp2.message()), &log).refusal(),
            off_spine(OffSpineRefusal::NotUnanimous)
        );

        // Bob shows the later checkpoint inside the window, with the log every signer holds. A
        // log that does not lead to the signed root is refused and leaves the anchor's copy.
        anchor.set_anchor(AnchorView { root_era: 22, now_era: 22 });
        assert_eq!(anchor.sync_peer_checkpoint(&cp1, &cp1_sigs, &log[..1]).refusal(), off_spine(OffSpineRefusal::BrokenChain));
        assert!(anchor.sync_peer_checkpoint(&cp1, &cp1_sigs, &log).accepted().is_some());
        assert_eq!(anchor.peer_cohort(TAB_BUSHEL, COHORT), Some((1, cp1.root, 0)));

        // The window runs from the later checkpoint: at era 25 it is open, at era 26 it is not.
        anchor.set_anchor(AnchorView { root_era: 25, now_era: 25 });
        let bob_exit = exit(&anchor, bob, 1, 80, salt_b2);
        assert_eq!(anchor.contested_peer_cell_exit(&bob_exit).unwrap().refusal(), off_spine(OffSpineRefusal::ChallengeOpen));
        anchor.set_anchor(AnchorView { root_era: 60, now_era: 60 });

        // Alice's old 100 no longer opens her cell, and Alice does not act for Bob's cell.
        let old = exit(&anchor, alice, 0, 100, salts[0]);
        assert_eq!(anchor.contested_peer_cell_exit(&old).unwrap().refusal(), off_spine(OffSpineRefusal::BadCellOpening));
        let theft = exit(&anchor, alice, 1, 80, salt_b2);
        assert_eq!(anchor.contested_peer_cell_exit(&theft).unwrap().refusal(), off_spine(OffSpineRefusal::CellNotOwned));

        // Bob's delegate holds a grant that expired at era 30: live when the contest began at
        // era 20, long expired at era 60 where the exit lands. It is judged at era 20.
        let own = AuthGrant::own(bob);
        let grant = AuthGrant {
            root: bob,
            holder: ADMIN,
            scope: GrantScope::Object(TAB_BUSHEL, COHORT),
            ops_mask: 1 << PEER_EXIT_BIT,
            offset: 0,
            cap: u64::MAX,
            expiry_era: 30,
            caveats: Vec::new(),
        };
        let pre_expired = AuthGrant { expiry_era: 19, ..grant.clone() };
        let seq = anchor.peer_call_seq(TAB_BUSHEL, COHORT).unwrap();
        let op = HostOp::PeerExit { cell: 1, value: 80, salt: salt_b2 };
        let dead = signed(&k, ADMIN, bob, vec![link(&k, &own, pre_expired)], (TAB_BUSHEL, COHORT), seq, op.clone());
        assert_eq!(anchor.contested_peer_cell_exit(&dead).unwrap().refusal(), Some(Refusal::Auth(AuthFailure::GrantExpired)));
        let delegated = signed(&k, ADMIN, bob, vec![link(&k, &own, grant)], (TAB_BUSHEL, COHORT), seq, op);
        let paid = anchor.contested_peer_cell_exit(&delegated).unwrap();
        assert_eq!(paid.accepted().unwrap().deltas, vec![AssetDelta { asset: TAB_BUSHEL, delta: 0u64.wrapping_sub(80) }]);

        // A cell is paid once; Alice's exit does not wait on Bob's or on Carol.
        let again = exit(&anchor, bob, 1, 80, salt_b2);
        assert_eq!(anchor.contested_peer_cell_exit(&again).unwrap().refusal(), off_spine(OffSpineRefusal::CellExited));
        let alice_exit = exit(&anchor, alice, 0, 70, salt_a2);
        let paid = anchor.contested_peer_cell_exit(&alice_exit).unwrap();
        assert_eq!(paid.accepted().unwrap().deltas, vec![AssetDelta { asset: TAB_BUSHEL, delta: 0u64.wrapping_sub(70) }]);
        assert_eq!(anchor.peer_cohort(TAB_BUSHEL, COHORT), Some((1, cp1.root, 150)));
        // Once a cell is paid the shown checkpoint is final.
        assert_eq!(
            anchor.sync_peer_checkpoint(&cp2, &sign(&all, &cp2.message()), &[]).refusal(),
            off_spine(OffSpineRefusal::BrokenChain)
        );
        assert!(anchor.verify_log());
    }

    const SALTED_PROFILE: BinZkProfile = BinZkProfile::Everyday80;
    const SALTED_MODE: ZkPcsMode = ZkPcsMode::Uniform;

    #[test]
    fn sparse_written_slots_stay_inside_the_cell_map() {
        assert_eq!(checked_written_cells(&[0], 1), Ok(&[0][..]));
        assert_eq!(checked_written_cells(&[], 0), Ok(&[][..]));
        for slot in [1, usize::MAX] {
            assert_eq!(
                checked_written_cells(&[slot], 1),
                Err(HostError::CircuitDisagrees { what: "cell count" })
            );
        }
    }

    #[test]
    fn public_leaf_sync_is_atomic_across_many_paths() {
        let mut local = SaltedSparseMerkleObject::new(16).unwrap();
        for j in 0..1024 {
            assert!(local.set_leaf(j, salted_leaf(j + 1, &[3; 32])));
        }
        let initial = local.root();
        let mut after = local.clone();
        let mut deltas = Vec::new();
        for index in [0, 513, 65535, 0] {
            let new_leaf = salted_leaf(index + deltas.len() as u64, &[4; 32]);
            deltas.push(SaltedLeafDelta { index, new_leaf });
            assert!(after.set_leaf(index, new_leaf));
        }
        let expected = after.root();
        let mut invalid = deltas.clone();
        invalid.push(SaltedLeafDelta { index: 65536, new_leaf: [1; 50] });
        assert_eq!(
            sync_from_public_leaf_deltas(&mut local, &expected, &invalid),
            Err(SparseRefusal::BadUpdate { entry: 4 })
        );
        assert_eq!(local.root(), initial);
        assert_eq!(
            sync_from_public_leaf_deltas(&mut local, &initial, &deltas),
            Err(SparseRefusal::PostRootMismatch)
        );
        assert_eq!(local.root(), initial);
        sync_from_public_leaf_deltas(&mut local, &expected, &deltas).unwrap();
        assert_eq!(local.nodes, after.nodes);
    }

    #[test]
    fn shared_salted_object_public_leaf_deltas_let_every_holder_keep_turning() {
        let depth = 16;
        let (salt_a, salt_b) = ([0xA1u8; 32], [0xB1u8; 32]);
        // Genesis: Alice holds 100 in cell 0, Bob 50 in cell 1. Only the salted leaves are public.
        let mut genesis = SaltedSparseMerkleObject::new(depth).unwrap();
        assert!(genesis.set_leaf(0, salted_leaf(100, &salt_a)));
        assert!(genesis.set_leaf(1, salted_leaf(50, &salt_b)));
        let (mut alice_view, mut bob_view) = (genesis.clone(), genesis.clone());
        let mut alice = SaltedCellSecrets::new();
        alice.insert(0, 100, salt_a);
        let mut bob = SaltedCellSecrets::new();
        bob.insert(1, 50, salt_b);
        let root0 = genesis.root();

        // Alice withdraws 30 from cell 0: her new balance 70 and both salts stay hers.
        let turn_a = alice_view
            .execute_salted_cell_turn_zk(&mut alice, 0, 30, 0, [0xA2; 32], SALTED_PROFILE, SALTED_MODE, [1; 32])
            .unwrap()
            .unwrap();
        let root1 = apply_salted_sparse_turn_zk(depth, &root0, &turn_a, SALTED_PROFILE, SALTED_MODE).unwrap().unwrap();
        assert_eq!(root1, turn_a.post_root);
        assert_eq!(alice.get(0).map(|(v, _)| v), Some(70));
        let public = turn_a.pub_io();
        assert_eq!(public[..2], [30, 0]);
        assert!(!public.contains(&70) && !public.contains(&100), "no value in the public words");

        // The withholding trap: from the new root alone Bob cannot open his untouched cell.
        let stale = bob_view.path(1).unwrap();
        assert_ne!(salted_fold(depth, 1, &bob_view.leaf(1), &stale), Some(root1));

        // A forged delta does not reach the accepted root, and Bob's copy is untouched.
        let forged = SaltedLeafDelta { index: 0, new_leaf: salted_leaf(70, &[0u8; 32]) };
        assert_eq!(sync_from_public_leaf_deltas(&mut bob_view, &root1, &[forged]), Err(SparseRefusal::PostRootMismatch));
        assert_eq!(bob_view.root(), root0);

        // The published `(0, newLeaf)` alone gives Bob every path against the new root.
        sync_from_public_leaf_deltas(&mut bob_view, &root1, &[turn_a.public_delta()]).unwrap();
        assert_eq!(bob_view.root(), root1);
        for j in [0u64, 1, 2, 4097, 65535] {
            assert_eq!(salted_fold(depth, j, &bob_view.leaf(j), &bob_view.path(j).unwrap()), Some(root1));
        }

        // Bob's own hidden turn on cell 1 against the new root: pays 5, receives 20.
        let turn_b = bob_view
            .execute_salted_cell_turn_zk(&mut bob, 1, 5, 20, [0xB2; 32], SALTED_PROFILE, SALTED_MODE, [2; 32])
            .unwrap()
            .unwrap();
        let root2 = apply_salted_sparse_turn_zk(depth, &root1, &turn_b, SALTED_PROFILE, SALTED_MODE).unwrap().unwrap();
        assert_eq!(bob.get(1).map(|(v, _)| v), Some(65));
        sync_from_public_leaf_deltas(&mut alice_view, &root2, &[turn_b.public_delta()]).unwrap();
        assert_eq!(alice_view.root(), root2);

        // Teeth. A turn replayed against a later root is refused.
        assert_eq!(apply_salted_sparse_turn_zk(depth, &root2, &turn_a, SALTED_PROFILE, SALTED_MODE).unwrap(), Err(SparseRefusal::BadUpdate { entry: 0 }));
        // A changed public amount does not verify.
        let mut forged_amount = turn_b.clone();
        forged_amount.debit = 0;
        assert_eq!(apply_salted_sparse_turn_zk(depth, &root1, &forged_amount, SALTED_PROFILE, SALTED_MODE).unwrap(), Err(SparseRefusal::BadZkProof));
        // A new leaf other than the proved one does not verify.
        let mut forged_leaf = turn_b.clone();
        forged_leaf.entry.new_leaf = salted_leaf(10_000, &[0xB2; 32]);
        let mut fake = bob_view.clone();
        fake.set_leaf(1, forged_leaf.entry.new_leaf);
        forged_leaf.post_root = fake.root();
        assert_eq!(apply_salted_sparse_turn_zk(depth, &root1, &forged_leaf, SALTED_PROFILE, SALTED_MODE).unwrap(), Err(SparseRefusal::BadZkProof));
        // An overdraft has no witness: the holder refuses it and keeps its state.
        let before = alice_view.root();
        assert_eq!(
            alice_view.execute_salted_cell_turn_zk(&mut alice, 0, 71, 0, [0xA3; 32], SALTED_PROFILE, SALTED_MODE, [3; 32]).unwrap(),
            Err(SparseRefusal::StepRefused)
        );
        assert_eq!((alice_view.root(), alice.get(0).map(|(v, _)| v)), (before, Some(70)));
    }

    #[test]
    fn a_floor_exit_survives_an_upgrade_to_withheld_code() {
        let k = keyring();
        let method = |selector: u64, circuit: Digest50| MethodEntry { selector, circuit, confluent: false, reads_era: false };
        let exit_circuit = *pinned_salted_cell_op_circuit().unwrap().digest50();
        let other_circuit = *crate::co_receipt::pinned_buyer_leg_circuit().unwrap().digest50();
        // The floor is the genesis table: a withdrawal exit and one ordinary method.
        let floor_table = vec![method(EXIT_METHOD_BIT | 1, exit_circuit), method(2, other_circuit)];
        let floor = table_digest(&floor_table);
        let genesis = MetaState { vk: floor, floor_spec: floor, method_table: floor_table.clone(), ..class(Vec::new()) };
        let mut h = BushelHost::new(k.clone(), AnyFloor, class(Vec::new()), AnchorView { root_era: 0, now_era: 0 });
        assert_eq!(h.register_floor_table(floor_table), floor);
        let reg = signed(&k, ADMIN, ADMIN, Vec::new(), (META_BUSHEL_ID, TAB_BUSHEL), 0, HostOp::Register { genesis, cert: floor.to_vec() });
        assert!(h.register_bushel(&reg).unwrap().accepted().is_some());

        // The controller upgrades to a table whose only circuit it never publishes.
        let withheld = [0x77u8; 50];
        let new_table = vec![method(EXIT_METHOD_BIT | 1, withheld)];
        let up = signed(&k, ADMIN, ADMIN, Vec::new(), (META_BUSHEL_ID, TAB_BUSHEL), 1, HostOp::Meta(MetaOp::UpgradeVk { new_table: new_table.clone(), new_layout: LAYOUT, cert: floor.to_vec() }));
        assert!(h.upgrade_bushel_vk(&up).unwrap().accepted().is_some());
        let ms = h.class(TAB_BUSHEL).unwrap().clone();
        assert_eq!((ms.vk, ms.floor_spec), (table_digest(&new_table), floor));
        assert!(admits_turn_vk(&ms, true, &floor) && !admits_turn_vk(&ms, false, &floor));

        // A user withdraws everything from a salted balance of 40 under the floor's exit circuit.
        let salt = [0x5Au8; 32];
        let (pub_io, witness, rest) = salted_cell_witness(40, &salt, 40, 0, &[0x5B; 32]).unwrap().unwrap();
        assert_eq!(rest, 0);
        let circuit = pinned_salted_cell_op_circuit().unwrap();
        // The proof's last words carry the instance's state before and after: the old and new leaf.
        let (pre, cm) = (salted_leaf(40, &salt), salted_leaf(0, &[0x5B; 32]));
        assert_eq!(class_turn_states(&pub_io), Some((pre, cm)));
        let nf = digest50(b"test.exit.nf", &[&[1]]);
        let exit = prove_class_turn(circuit, TAB_BUSHEL, 3, floor, nf, cm, pub_io.clone(), &witness, SALTED_PROFILE, SALTED_MODE, [9; 32]).unwrap();
        h.open_class_instance(TAB_BUSHEL, 3, pre).unwrap();
        assert_eq!(h.open_class_instance(TAB_BUSHEL, 3, cm), Err(ClassTurnRefusal::Replayed));

        // Under the current table nothing can be proved: its circuit was withheld.
        let current = ClassTurn { under_vk: ms.vk, method_circuit: withheld, ..exit.clone() };
        assert_eq!(h.accept_class_turn(&current).unwrap_err(), ClassTurnRefusal::CircuitWithheld);
        // The floor's circuit is not in the current table.
        let stale = ClassTurn { under_vk: ms.vk, ..exit.clone() };
        assert_eq!(h.accept_class_turn(&stale).unwrap_err(), ClassTurnRefusal::MethodNotInTable);
        // The floor is no bypass: its ordinary method is refused.
        let non_exit = ClassTurn { method_circuit: other_circuit, ..exit.clone() };
        assert_eq!(h.accept_class_turn(&non_exit).unwrap_err(), ClassTurnRefusal::FloorAdmitsExitsOnly);
        // Another table is refused outright.
        let elsewhere = ClassTurn { under_vk: [0x42; 50], ..exit.clone() };
        assert_eq!(h.accept_class_turn(&elsewhere).unwrap_err(), ClassTurnRefusal::TableNotAdmitted);
        // The host verifies at its own profile, `Standard128` unless built otherwise: a turn
        // that names another is refused, whatever its proof.
        assert_eq!(h.zk_profile(), BinZkProfile::Standard128);
        assert_eq!(h.accept_class_turn(&exit).unwrap_err(), ClassTurnRefusal::ProfileMismatch);
        let h = h.with_zk_profile(SALTED_PROFILE);
        let relabelled = ClassTurn { profile: BinZkProfile::Standard128, ..exit.clone() };
        assert_eq!(h.clone().accept_class_turn(&relabelled).unwrap_err(), ClassTurnRefusal::ProfileMismatch);
        // The backend is the host's (`Uniform`).
        assert_eq!(h.zk_pcs_mode(), ZkPcsMode::Uniform);
        let mut h = h.with_zk_pcs_mode(SALTED_MODE);
        // An instance nobody opened takes no turn; once opened, a proof moved to it does not verify.
        let moved = ClassTurn { instance_id: 4, ..exit.clone() };
        assert_eq!(h.accept_class_turn(&moved).unwrap_err(), ClassTurnRefusal::UnknownInstance);
        h.open_class_instance(TAB_BUSHEL, 4, pre).unwrap();
        assert_eq!(h.accept_class_turn(&moved).unwrap_err(), ClassTurnRefusal::BadProof);
        // The journaled commitment is the proof's post-state, not one the prover names.
        let renamed = ClassTurn { next_commit: [0x99; 50], ..exit.clone() };
        assert_eq!(h.accept_class_turn(&renamed).unwrap_err(), ClassTurnRefusal::StateNotBound);
        // A proof from a state the host does not record for the instance is refused.
        h.open_class_instance(TAB_BUSHEL, 5, cm).unwrap();
        let elsewhere_state = ClassTurn { instance_id: 5, ..exit.clone() };
        assert_eq!(h.accept_class_turn(&elsewhere_state).unwrap_err(), ClassTurnRefusal::StateNotBound);

        // The unilateral exit under the floor is accepted and journaled, once, and moves the
        // instance to the proved post-state.
        let acc = h.accept_class_turn(&exit).unwrap();
        assert_eq!(acc.accepted().map(|r| (r.nullifier, r.next_commit)), Some((nf, cm)));
        assert_eq!(h.class_instance_state(TAB_BUSHEL, 3), Some(&cm));
        assert_eq!(h.accept_class_turn(&exit).unwrap_err(), ClassTurnRefusal::Replayed);
        assert!(h.verify_log());
    }

    #[test]
    fn a_floor_exit_carries_its_own_floor_when_the_host_holds_none() {
        let k = keyring();
        let method = |selector: u64, circuit: Digest50| MethodEntry { selector, circuit, confluent: false, reads_era: false };
        let exit_circuit = *pinned_salted_cell_op_circuit().unwrap().digest50();
        let other_circuit = *crate::co_receipt::pinned_buyer_leg_circuit().unwrap().digest50();
        let floor_table = vec![method(EXIT_METHOD_BIT | 1, exit_circuit), method(2, other_circuit)];
        let floor = table_digest(&floor_table);
        let genesis = MetaState { vk: floor, floor_spec: floor, method_table: floor_table.clone(), ..class(Vec::new()) };
        // The host never registers the floor table nor any method circuit.
        let mut h = BushelHost::new(k.clone(), AnyFloor, class(Vec::new()), AnchorView { root_era: 0, now_era: 0 })
            .with_zk_profile(SALTED_PROFILE)
            .with_zk_pcs_mode(SALTED_MODE);
        let reg = signed(&k, ADMIN, ADMIN, Vec::new(), (META_BUSHEL_ID, TAB_BUSHEL), 0, HostOp::Register { genesis, cert: floor.to_vec() });
        assert!(h.register_bushel(&reg).unwrap().accepted().is_some());
        let withheld = [0x77u8; 50];
        let new_table = vec![method(EXIT_METHOD_BIT | 1, withheld)];
        let up = signed(&k, ADMIN, ADMIN, Vec::new(), (META_BUSHEL_ID, TAB_BUSHEL), 1, HostOp::Meta(MetaOp::UpgradeVk { new_table: new_table.clone(), new_layout: LAYOUT, cert: floor.to_vec() }));
        assert!(h.upgrade_bushel_vk(&up).unwrap().accepted().is_some());
        let ms = h.class(TAB_BUSHEL).unwrap().clone();
        assert_eq!((ms.vk, ms.floor_spec), (table_digest(&new_table), floor));
        assert!(h.floor_table(&floor).is_none() && h.floor_table(&ms.vk).is_none());
        assert!(h.method_circuit(&withheld).is_none() && h.method_circuit(&exit_circuit).is_none());

        let salt = [0x5Au8; 32];
        let (pub_io, witness, _) = salted_cell_witness(40, &salt, 40, 0, &[0x5B; 32]).unwrap().unwrap();
        let (pre, cm) = (salted_leaf(40, &salt), salted_leaf(0, &[0x5B; 32]));
        let nf = digest50(b"test.carried_exit.nf", &[&[1]]);
        let circuit = pinned_salted_cell_op_circuit().unwrap();
        let exit = prove_class_turn(circuit, TAB_BUSHEL, 3, floor, nf, cm, pub_io, &witness, SALTED_PROFILE, SALTED_MODE, [9; 32]).unwrap();
        h.open_class_instance(TAB_BUSHEL, 3, pre).unwrap();

        // The operator withholds both tables: the plain path is refused.
        assert_eq!(h.accept_class_turn(&exit).unwrap_err(), ClassTurnRefusal::TableNotAdmitted);
        let current = ClassTurn { under_vk: ms.vk, method_circuit: withheld, ..exit.clone() };
        assert_eq!(h.accept_class_turn(&current).unwrap_err(), ClassTurnRefusal::CircuitWithheld);

        // What a user may carry is pinned by the class's `floor_spec`, not by the user.
        let forged_table = vec![method(EXIT_METHOD_BIT | 1, exit_circuit)];
        assert_eq!(
            h.submit_floor_exit_with_witness_circuit(&exit, forged_table, SALTED_CELL_OP_SLBC).unwrap_err(),
            ClassTurnRefusal::TableNotAdmitted
        );
        // Carried code is for floor exits only: not for the current table, not for a non-exit.
        let under_current = ClassTurn { under_vk: ms.vk, ..exit.clone() };
        assert_eq!(
            h.submit_floor_exit_with_witness_circuit(&under_current, floor_table.clone(), SALTED_CELL_OP_SLBC).unwrap_err(),
            ClassTurnRefusal::TableNotAdmitted
        );
        let non_exit = ClassTurn { method_circuit: other_circuit, ..exit.clone() };
        assert_eq!(
            h.submit_floor_exit_with_witness_circuit(&non_exit, floor_table.clone(), SALTED_CELL_OP_SLBC).unwrap_err(),
            ClassTurnRefusal::FloorAdmitsExitsOnly
        );
        // The carried bytes must load to exactly the circuit the exit method names.
        assert_eq!(
            h.submit_floor_exit_with_witness_circuit(&exit, floor_table.clone(), crate::prefix_umem_circuit::PREFIX_SPINE_D4_SLBC).unwrap_err(),
            ClassTurnRefusal::SuppliedCircuitMismatch
        );
        assert_eq!(
            h.submit_floor_exit_with_witness_circuit(&exit, floor_table.clone(), &SALTED_CELL_OP_SLBC[..64]).unwrap_err(),
            ClassTurnRefusal::SuppliedCircuitMismatch
        );
        // A refused carry keeps nothing.
        assert!(h.floor_table(&floor).is_none() && h.method_circuit(&exit_circuit).is_none());
        // A carried exit is still a proof of this statement: moved to another instance it fails.
        h.open_class_instance(TAB_BUSHEL, 4, pre).unwrap();
        let moved = ClassTurn { instance_id: 4, ..exit.clone() };
        assert_eq!(
            h.submit_floor_exit_with_witness_circuit(&moved, floor_table.clone(), SALTED_CELL_OP_SLBC).unwrap_err(),
            ClassTurnRefusal::BadProof
        );

        // With the floor table and circuit it carries, the user exits unilaterally.
        let acc = h.submit_floor_exit_with_witness_circuit(&exit, floor_table.clone(), SALTED_CELL_OP_SLBC).unwrap();
        assert_eq!(acc.accepted().map(|r| (r.nullifier, r.next_commit)), Some((nf, cm)));
        assert_eq!(h.class_instance_state(TAB_BUSHEL, 3), Some(&cm));
        assert_eq!(
            h.submit_floor_exit_with_witness_circuit(&exit, floor_table.clone(), SALTED_CELL_OP_SLBC).unwrap_err(),
            ClassTurnRefusal::Replayed
        );
        // The carried floor is now kept: the next exit needs to carry nothing, and registering
        // the same table again does not drop or replace it.
        assert_eq!(h.floor_table(&floor), Some(floor_table.as_slice()));
        assert!(h.method_circuit(&exit_circuit).is_some());
        assert_eq!(h.register_floor_table(floor_table.clone()), floor);
        assert_eq!(h.floor_table(&floor), Some(floor_table.as_slice()));
        let (pub_io2, witness2, _) = salted_cell_witness(40, &salt, 40, 0, &[0x5C; 32]).unwrap().unwrap();
        let cm2 = salted_leaf(0, &[0x5C; 32]);
        let nf2 = digest50(b"test.carried_exit.nf", &[&[2]]);
        let second = prove_class_turn(circuit, TAB_BUSHEL, 4, floor, nf2, cm2, pub_io2, &witness2, SALTED_PROFILE, SALTED_MODE, [9; 32]).unwrap();
        assert_eq!(h.accept_class_turn(&second).unwrap().accepted().map(|r| r.next_commit), Some(cm2));
        assert!(h.verify_log());
    }

    #[test]
    fn one_seed_reused_across_two_turns_gives_independent_prover_randomness() {
        let draw_fixed = |ctx: &[u8], pub_io: &[u64], witness: &[u64]| {
            let mut rng = proof_rng_fixed(b"bushel.class_turn.rng.v1", &[9; 32], ctx, pub_io, witness);
            let mut out = [0u8; 64];
            rng.fill(&mut out);
            out
        };
        let base = draw_fixed(b"ctx", &[1, 2], &[3, 4]);
        // Fixed-seed derivation is deterministic for identical inputs and domain-separated across inputs.
        assert_eq!(base, draw_fixed(b"ctx", &[1, 2], &[3, 4]));
        assert_ne!(base, draw_fixed(b"ctx'", &[1, 2], &[3, 4]));
        assert_ne!(base, draw_fixed(b"ctx", &[1, 3], &[3, 4]));
        assert_ne!(base, draw_fixed(b"ctx", &[1, 2], &[3, 5]));
        assert_ne!(base, draw_fixed(b"ctx", &[1, 2, 3], &[4]));
        // Production `proof_rng` mixes fresh OS CSPRNG entropy on every call even for identical inputs.
        let mut r1 = proof_rng(b"bushel.class_turn.rng.v1", &[9; 32], b"ctx", &[1, 2], &[3, 4]).unwrap();
        let mut r2 = proof_rng(b"bushel.class_turn.rng.v1", &[9; 32], b"ctx", &[1, 2], &[3, 4]).unwrap();
        let (mut o1, mut o2) = ([0u8; 64], [0u8; 64]);
        r1.fill(&mut o1);
        r2.fill(&mut o2);
        assert_ne!(o1, o2, "OS entropy must randomize hiding prover coins across calls");
    }

    #[test]
    fn default_local_signed_call_is_bound_and_refused_by_a_foreign_host() {
        let k = keyring();
        let meta = || class(Vec::new());
        let anchor = || AnchorView {
            root_era: 0,
            now_era: 0,
        };
        let mut local = BushelHost::new(k.clone(), AnyFloor, meta(), anchor());
        let mut foreign =
            BushelHost::new(k.clone(), AnyFloor, meta(), anchor()).with_host_id([0xB2; 32]);
        assert_eq!(local.host_id(), &DEFAULT_LOCAL_HOST_ID);
        assert_ne!(DEFAULT_LOCAL_HOST_ID, UNBOUND_HOST_ID);

        let call = signed(
            &k,
            ADMIN,
            ADMIN,
            Vec::new(),
            (META_BUSHEL_ID, TAB_BUSHEL),
            0,
            HostOp::Register {
                genesis: meta(),
                cert: vec![3u8; 50],
            },
        );
        assert_ne!(
            host_bound_message(local.host_id(), &call.message()),
            call.message()
        );
        assert_eq!(
            foreign.register_bushel(&call).unwrap().refusal(),
            Some(Refusal::Auth(AuthFailure::BadCallTag))
        );
        assert!(local.register_bushel(&call).unwrap().accepted().is_some());
    }

    /// Two deployments that enrol the same principals under the same keys: a call tagged for one
    /// is no call on the other, the tab chain of one is foreign to the other, and the worker's
    /// payout tag for one settles nothing on the other.
    #[test]
    fn a_tag_or_tab_chain_made_for_one_host_is_refused_on_another() {
        use dregg_tab::{CheckpointedTabPayer, TabTickVerifier};

        const HOST_A: HostId = [0xA1; 32];
        const HOST_B: HostId = [0xB2; 32];
        let k = keyring();
        let call_for = |host: &HostId, caller: PrincipalId, target: (BushelId, InstanceId), seq: u64, op: HostOp| {
            let mut c: SignedCall = SignedCall {
                caller,
                root: caller,
                authority: CallAuthority::Chain(Vec::new()),
                evidence: CallEvidence::default(),
                bushel_id: target.0,
                instance_id: target.1,
                seq,
                op,
                tag: Vec::new(),
            };
            c.tag = k.tag(caller, &host_bound_message(host, &c.message())).unwrap();
            c
        };
        let host = |id: HostId| {
            BushelHost::new(k.clone(), AnyFloor, class(Vec::new()), AnchorView { root_era: 10, now_era: 10 }).with_host_id(id)
        };
        let (mut a, mut b) = (host(HOST_A), host(HOST_B));
        assert_eq!((a.host_id(), b.host_id()), (&HOST_A, &HOST_B));
        let bad_tag = Some(Refusal::Auth(AuthFailure::BadCallTag));

        // The same registration, tagged for A: accepted on A, a bad tag on B. A tag on the bare
        // message, which an unbound host would take, is a bad tag on both.
        let register = HostOp::Register { genesis: class(Vec::new()), cert: vec![3u8; 50] };
        let reg_a = call_for(&HOST_A, ADMIN, (META_BUSHEL_ID, TAB_BUSHEL), 0, register.clone());
        let mut bare = signed(&k, ADMIN, ADMIN, Vec::new(), (META_BUSHEL_ID, TAB_BUSHEL), 0, register.clone()
        );
        bare.tag = k.tag(ADMIN, &bare.message()).unwrap();
        assert_eq!(b.register_bushel(&reg_a).unwrap().refusal(), bad_tag);
        assert_eq!(a.register_bushel(&bare).unwrap().refusal(), bad_tag);
        assert_eq!(b.register_bushel(&bare).unwrap().refusal(), bad_tag);
        assert!(a.register_bushel(&reg_a).unwrap().accepted().is_some());
        let reg_b = call_for(&HOST_B, ADMIN, (META_BUSHEL_ID, TAB_BUSHEL), 0, register);
        assert!(b.register_bushel(&reg_b).unwrap().accepted().is_some());

        // Escrow `1` opens on both at the same sequence number, each with a tag of its own.
        let params = TabParams { asset: TAB_BUSHEL, budget: 1000, grace: 10, expiry: 100, payer: PAYER, payee: PAYEE };
        let open_a = call_for(&HOST_A, PAYER, (TAB_BUSHEL, 1), 0, HostOp::OpenTab(params));
        assert_eq!(b.submit(&open_a).unwrap().refusal(), bad_tag);
        assert!(a.submit(&open_a).unwrap().accepted().is_some());
        assert!(b.submit(&call_for(&HOST_B, PAYER, (TAB_BUSHEL, 1), 0, HostOp::OpenTab(params))).unwrap().accepted().is_some());

        // The PayWord chain of the escrow is the chain of one host.
        let (payword_id, allowance_id) = ([0x42u8; 32], [0xA1u8; 32]);
        let chain_of = |host: &HostId| { bushel_tab_chain_id(host, TAB_BUSHEL, 1, &payword_id, &allowance_id, PAYER, PAYEE)
        };
        let (chain_a, chain_b) = (chain_of(&HOST_A), chain_of(&HOST_B));
        assert_ne!(chain_a, chain_b);
        assert_ne!(chain_a, chain_of(&UNBOUND_HOST_ID));
        let (max_ticks, fee_per_tick) = (200u32, 5u64);
        let (mut stream_b, root_b) = CheckpointedTabPayer::new(payword_id, allowance_id, chain_b, max_ticks, [0x77u8; 32]).unwrap();
        let pin_b = TabPaywordParams {
            payword_id,
            allowance_id,
            chain_id: chain_b,
            pay_root: root_b,
            max_ticks,
            fee_per_tick,
            max_step_ticks: 32,
            worker: PAYEE,
        };
        let foreign = TabPaywordParams { chain_id: chain_a, ..pin_b };
        assert_eq!(
            b.submit(&call_for(&HOST_B, PAYER, (TAB_BUSHEL, 1), 1, HostOp::PinPayword(foreign))).unwrap().refusal(),
            Some(Refusal::Payword(PaywordRefusal::ForeignChainId))
        );
        assert!(b.submit(&call_for(&HOST_B, PAYER, (TAB_BUSHEL, 1), 1, HostOp::PinPayword(pin_b))).unwrap().accepted().is_some());

        // Ten ticks of B's chain, and the worker's payout tag: made for A it settles nothing on
        // B, made for B it settles the voucher.
        let mut verifier = TabTickVerifier::new(payword_id, allowance_id, chain_b, root_b, max_ticks, fee_per_tick, 32).unwrap();
        for _ in 0..10 {
            verifier.verify_tick(&stream_b.next_tick().unwrap()).unwrap();
        }
        let wire = verifier.current_voucher().to_wire_bytes();
        let payout_for = |host: &HostId| PaywordPayout {
            binding: PAYWORD_PAYOUT_LEDGER,
            worker_tag: k
                .tag(PAYEE, &host_bound_message(host, &payword_payout_message(TAB_BUSHEL, 1, &wire, &PAYWORD_PAYOUT_LEDGER)))
                .unwrap(),
        };
        for elsewhere in [HOST_A, UNBOUND_HOST_ID] {
            assert_eq!(
                b.settle_payword_voucher(TAB_BUSHEL, 1, &wire, &payout_for(&elsewhere)).unwrap().refusal(),
                Some(Refusal::Payword(PaywordRefusal::PayeeNotWorker))
            );
        }
        assert_eq!(b.tab(TAB_BUSHEL, 1).unwrap().settled, 0);
        assert!(b.settle_payword_voucher(TAB_BUSHEL, 1, &wire, &payout_for(&HOST_B)).unwrap().accepted().is_some());
        assert!(b.tab(TAB_BUSHEL, 1).unwrap().settled > 0);
        assert!(a.verify_log() && b.verify_log());
    }

    #[test]
    fn tooth_missing_issuer_hook_rejected_and_verified_semdsl_hook_accepted() {
        use crate::co_receipt::IssuerHookDischarge;
        use crate::defeasible_intent::{
            ATOM_KYC_TIER2, ATOM_MERKLE_ANCHOR_OK, ATOM_QUOTE_FRESH, DEFEASIBLE_POLICY_SEMBOOK,
            PolicyFactInput, PolicyWindowInput, SCHEMA_DEFEASIBLE_POLICY_V1, bit_of,
        };
        use crate::residual_membrane::{
            SemDslMembraneVk, capture_semdsl_membrane, prove_semdsl_membrane_fill_with_mode,
        };

        let k = keyring();
        let mut host = BushelHost::new(
            k.clone(),
            AnyFloor,
            class(Vec::new()),
            AnchorView { root_era: 10, now_era: 10 },
        )
        .with_zk_profile(BinZkProfile::Everyday80);

        // Register real Lean-emitted `SVB6` defeasible policy hook book on `BushelHost`.
        let hook_vk = SemDslMembraneVk::from_sembook_bytes(
            DEFEASIBLE_POLICY_SEMBOOK,
            0,
            64,
            SCHEMA_DEFEASIBLE_POLICY_V1,
        )
        .expect("decode Lean-emitted SVB6 hook book");
        let hook_digest = host.register_issuer_hook(hook_vk);

        // Register asset class `HOOKED_ASSET` pinning `transfer_hook = Some(hook_digest)`.
        const HOOKED_ASSET: BushelId = 77;
        const FREE_ASSET: BushelId = 78;
        let hooked_meta = MetaState {
            transfer_hook: Some(hook_digest),
            min_conservation_grade: CertGrade::ImmediateZk,
            ..class(Vec::new())
        };
        let reg = signed(
            &k,
            ADMIN,
            ADMIN,
            Vec::new(),
            (META_BUSHEL_ID, HOOKED_ASSET),
            0,
            HostOp::Register { genesis: hooked_meta, cert: vec![3u8; 50] },
        );
        assert!(host.register_bushel(&reg).unwrap().accepted().is_some());

        let balanced_hooked = vec![
            AssetDelta { asset: HOOKED_ASSET, delta: 0u64.wrapping_sub(100) },
            AssetDelta { asset: HOOKED_ASSET, delta: 100 },
        ];
        // 1. Negative tooth: missing discharge MUST be rejected!
        assert_eq!(
            host.verify_issuer_hooks_for_deltas(
                &balanced_hooked,
                &[],
                BinZkProfile::Everyday80,
                ZkPcsMode::Uniform,
            ),
            Err(HostError::PeerDisagrees {
                what: "missing issuer transfer hook discharge for hook-pinned asset",
            })
        );

        // 2. Unhooked asset or zero-delta transfer passes without a hook discharge.
        let free_deltas = vec![
            AssetDelta { asset: FREE_ASSET, delta: 0u64.wrapping_sub(50) },
            AssetDelta { asset: FREE_ASSET, delta: 50 },
            AssetDelta { asset: HOOKED_ASSET, delta: 0 },
        ];
        assert!(host
            .verify_issuer_hooks_for_deltas(
                &free_deltas,
                &[],
                BinZkProfile::Everyday80,
                ZkPcsMode::Uniform,
            )
            .is_ok());

        // 3. Prove a REAL hiding `SVB6` residual membrane discharge linked on `DRGLINK/BUS/v1`.
        let salt = [0x1111_2222_3333_4444u64, 0x5555_6666_7777_8888, 0x9999_AAAA_BBBB_CCCC, 0xDDDD_EEEE_FFFF_0001];
        let captured = capture_semdsl_membrane(
            DEFEASIBLE_POLICY_SEMBOOK,
            0,
            64,
            SCHEMA_DEFEASIBLE_POLICY_V1,
            [0u64; 4],
            &salt,
            salt,
        )
        .expect("capture SVB6 issuer hook membrane");
        let a0 = PolicyFactInput {
            base_facts: (bit_of(ATOM_KYC_TIER2) | bit_of(ATOM_QUOTE_FRESH) | bit_of(ATOM_MERKLE_ANCHOR_OK)) as u8,
            observed_slippage_bps: 20,
            max_slippage_bps: 50,
            now_slot_low: 100,
        }
        .pack();
        let a1 = PolicyWindowInput {
            expiry_slot_low: 200,
            fill_amount: 100,
            max_fill_amount: 500,
        }
        .pack();
        let (stmt, proof) = prove_semdsl_membrane_fill_with_mode(
            &captured,
            a0,
            a1,
            BinZkProfile::Everyday80,
            ZkPcsMode::Uniform,
            [0x42u8; 32],
        )
        .expect("prove SVB6 issuer hook fill");
        let mut raw_deltas = Vec::with_capacity(balanced_hooked.len() * 16);
        for d in &balanced_hooked {
            raw_deltas.extend_from_slice(&words_bytes(&[d.asset, d.delta]));
        }
        let expected_action_digest = digest50(b"bushel.issuer_hook.deltas_action.v1", &[&raw_deltas]);
        let discharge = IssuerHookDischarge {
            asset: HOOKED_ASSET,
            commit48: stmt.bus_commit48,
            action_digest: expected_action_digest,
            traded_amount: 100,
            stmt: stmt.clone(),
            proof: proof.clone(),
        };
        assert!(host
            .verify_issuer_hooks_for_deltas(
                &balanced_hooked,
                &[discharge.clone()],
                BinZkProfile::Everyday80,
                ZkPcsMode::Uniform,
            )
            .is_ok());

        // 4. Negative teeth (`H-8`): tampered commit48, wrong book, wrong action_digest, OR wrong
        //    traded_amount MUST all be strictly rejected!
        let mut wrong_action = discharge.clone();
        wrong_action.action_digest[0] ^= 0x01;
        assert!(host
            .verify_issuer_hooks_for_deltas(
                &balanced_hooked,
                &[wrong_action],
                BinZkProfile::Everyday80,
                ZkPcsMode::Uniform,
            )
            .is_err());

        let mut wrong_amount = discharge.clone();
        wrong_amount.traded_amount = 200;
        assert!(host
            .verify_issuer_hooks_for_deltas(
                &balanced_hooked,
                &[wrong_amount],
                BinZkProfile::Everyday80,
                ZkPcsMode::Uniform,
            )
            .is_err());

        let mut tampered_commit = discharge.clone();
        tampered_commit.commit48[0] ^= 0xFF;
        assert!(host
            .verify_issuer_hooks_for_deltas(
                &balanced_hooked,
                &[tampered_commit],
                BinZkProfile::Everyday80,
                ZkPcsMode::Uniform,
            )
            .is_err());

        let mut wrong_book = discharge.clone();
        wrong_book.stmt.vk_digest[0] ^= 0x01;
        assert!(host
            .verify_issuer_hooks_for_deltas(
                &balanced_hooked,
                &[wrong_book],
                BinZkProfile::Everyday80,
                ZkPcsMode::Uniform,
            )
            .is_err());

        host.consumed_issuer_hooks.insert((discharge.asset, discharge.commit48));
        assert_eq!(
            host.verify_issuer_hooks_for_deltas(
                &balanced_hooked,
                &[discharge],
                BinZkProfile::Everyday80,
                ZkPcsMode::Uniform,
            ),
            Err(HostError::PeerDisagrees {
                what: "issuer transfer hook discharge already consumed (replay)",
            })
        );
    }

    #[test]
    fn tooth_h7_victim_discharge_not_burned_by_unrelated_caveat_free_self_call() {
        let (mut h, k) = host_with_tab(5);
        // Victim (PAYEE) receives a fresh, valid one-shot discharge token from ADMIN.
        let victim_tok = DischargeToken {
            verifier: ADMIN,
            caveat_id: 99,
            subject: PAYEE,
            target_scope: GrantScope::Object(TAB_BUSHEL, 1),
            discharge_nonce: 7777,
            call_bind: None,
            expiry_era: 20,
        };
        let victim_signed = SignedDischarge {
            token: victim_tok,
            tag: local_tag(&k, ADMIN, &discharge_message(&victim_tok)).unwrap(),
            zktls: None,
        };
        // Attacker (PAYER, holding a caveat-free self-grant!) attaches the victim's valid token
        // to an otherwise-accepted self-call (OpenTab on instance 2) trying to burn nonce 7777!
        let params = TabParams {
            asset: TAB_BUSHEL,
            budget: 500,
            grace: 10,
            expiry: 100,
            payer: PAYER,
            payee: PAYEE,
        };
        let to = OrderingDomain::CheckpointSpine { domain_id: [8; 50] };
        let pin = TabPaywordParams {
            payword_id: [7; 32],
            allowance_id: [8; 32],
            chain_id: bushel_tab_chain_id(h.host_id(), TAB_BUSHEL, 1, &[7; 32], &[8; 32], PAYER, PAYEE),
            pay_root: [9; 32],
            max_ticks: 10,
            fee_per_tick: 1,
            max_step_ticks: 10,
            worker: PAYEE,
        };
        for op in [HostOp::Hold, HostOp::Freeze { to }, HostOp::MigrateCell { to }, HostOp::PinPayword(pin)] {
            let call = signed_with(
                &k, PAYER, PAYER, Vec::new(),
                CallEvidence { amplifier: None, discharges: vec![victim_signed.clone()] },
                (TAB_BUSHEL, 1), 1, op,
            );
            assert_eq!(h.submit(&call).unwrap().refusal(), Some(Refusal::Auth(AuthFailure::UnusedOrForeignDischarge)));
            assert_eq!(h.tab_seq(TAB_BUSHEL, 1), Some(1));
            assert!(!h.discharge_consumed(ADMIN, 7777));
        }
        let grief_call = signed_with(
            &k,
            PAYER,
            PAYER,
            Vec::new(),
            CallEvidence {
                amplifier: None,
                discharges: vec![victim_signed],
            },
            (TAB_BUSHEL, 2),
            0,
            HostOp::OpenTab(params),
        );
        assert_eq!(
            h.submit(&grief_call).unwrap().refusal(),
            Some(Refusal::Auth(AuthFailure::UnusedOrForeignDischarge))
        );
        // Victim's token MUST remain completely unconsumed!
        assert!(!h.discharge_consumed(ADMIN, 7777));
        assert!(h.tab(TAB_BUSHEL, 2).is_none());
    }

    #[test]
    fn notify_cap_attenuate_no_amplify_and_nonblocking_holes_with_bucket_eviction() {
        use crate::agent_continuation::{AgentPendingForm, ToolCallSpec, UmemBoundary};
        use crate::co_receipt::HolePredicate;
        use crate::prefix_umem::BitPrefix;

        // 1. seL4-asymmetric NotifyCap never confers Call, Reply, or Grant and never amplifies.
        let target = (TAB_BUSHEL, 1);
        let root_cap = NotifyCap {
            target,
            rights: NotifyRights::ALL_NOTIFY,
            badge_mask: 0x00FF,
        };
        assert!(!root_cap.confers(CapRight::Call));
        assert!(!root_cap.confers(CapRight::Reply));
        assert!(!root_cap.confers(CapRight::Grant));
        assert!(root_cap.confers(CapRight::Notify));
        assert!(root_cap.admits_signal(target, 0x0003));
        assert!(!root_cap.admits_signal(target, 0x0100));

        let child = root_cap
            .attenuate(NotifyRights::NOTIFY_ONLY, 0x000F)
            .expect("valid attenuation");
        assert!(child.attenuates(&root_cap));
        assert!(child.admits_signal(target, 0x0005));
        assert!(!child.admits_signal(target, 0x0010));
        // Widening badge_mask or rights MUST fail.
        assert!(child.attenuate(NotifyRights::ALL_NOTIFY, 0x000F).is_none());
        assert!(child.attenuate(NotifyRights::NOTIFY_ONLY, 0x00FF).is_none());

        // 2. Non-blocking PendingHoleMap + NotifyCap (0 anchor touches) + bucketed expiry_era eviction!
        let k = keyring();
        let mut host = BushelHost::new(
            k.clone(),
            AnyFloor,
            class(Vec::new()),
            AnchorView { root_era: 10, now_era: 10 },
        );
        host.set_home(SPINE);
        let reg = signed(
            &k,
            ADMIN,
            ADMIN,
            Vec::new(),
            (META_BUSHEL_ID, TAB_BUSHEL),
            0,
            HostOp::Register { genesis: class_on(SPINE), cert: vec![3u8; 50] },
        );
        assert!(host.register_bushel(&reg).unwrap().accepted().is_some());
        let genesis = UmemBoundary::genesis([0xABu8; 50]);
        let open_tag = local_tag(&k, PAYER, &agent_open_message(PAYER, TAB_BUSHEL, 1, &genesis)).unwrap();
        host.open_agent_instance(PAYER, TAB_BUSHEL, 1, genesis.clone(), &open_tag).unwrap();

        let mk_form = |id: &[u8], exp: u64| AgentPendingForm {
            owner: PAYER,
            bushel_id: TAB_BUSHEL,
            instance_id: 1,
            pre_boundary: genesis.clone(),
            tool_use_id: id.to_vec(),
            spec: ToolCallSpec::ModelReceipt {
                channel: [1u8; 32],
                model_id: 7,
                seq: 1,
                query_root: [2u8; 32],
                mldsa44_pk_hash: [3u8; 32],
            },
            result_cell: BitPrefix::from_bits([true, false]),
            membrane_vk: None,
            hole_predicate: HolePredicate::default(),
            bounds: None,
            expiry_era: Some(exp),
            parent: None,
            profile: BinZkProfile::Standard128,
            mode: ZkPcsMode::Uniform,
        };

        // Register TWO concurrent pending holes in different clock-wheel buckets (exp 20 -> bucket 0, exp 130 -> bucket 2)!
        let f1 = mk_form(b"hole-1", 20);
        let f2 = mk_form(b"hole-2", 130);
        let h1 = host
            .suspend_agent_turn(&f1, &local_tag(&k, PAYER, &f1.digest()).unwrap())
            .expect("register hole 1");
        let h2 = host
            .suspend_agent_turn(&f2, &local_tag(&k, PAYER, &f2.digest()).unwrap())
            .expect("non-blocking concurrent hole 2 must NOT be blocked by hole 1!");
        assert_eq!(host.agent_pending_holes(TAB_BUSHEL, 1).unwrap().len(), 2);
        // Duplicate hole registration is refused.
        assert!(host.suspend_agent_turn(&f1, &local_tag(&k, PAYER, &f1.digest()).unwrap()).is_err());

        // Deposit NotifyCap signals while BOTH holes are pending — 0 spine/anchor touches!
        let touches_before = host.spine_touches();
        assert_eq!(host.notify_agent(&child, 0x0001).unwrap(), 0x0001);
        assert_eq!(host.notify_agent(&child, 0x0004).unwrap(), 0x0005);
        // Disallowed badge bit rejected by NotifyCap.
        assert!(host.notify_agent(&child, 0x0010).is_err());
        assert_eq!(host.spine_touches(), touches_before);
        assert_eq!(host.agent_mailbox_bits(TAB_BUSHEL, 1), Some(0x0005));

        // Advance anchor era to 64 (past bucket 0 = [0..64), before bucket 2 = [128..192)):
        // evicting bucket 0 removes h1 while preserving live h2!
        host.set_anchor(AnchorView { root_era: 64, now_era: 64 });
        let evicted = host.evict_expired_agent_holes(TAB_BUSHEL, 1, 0);
        assert_eq!(evicted, vec![h1]);
        assert!(host.agent_pending_hole(TAB_BUSHEL, 1, &h1).is_none());
        assert!(host.agent_pending_hole(TAB_BUSHEL, 1, &h2).is_some());
    }
}
