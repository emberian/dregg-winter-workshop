//! A runnable host for bushels (`lean/PanZk/Bushel`).
//!
//! > "a bushel is more like a class than an object iykwim. (but in a weird metaprogrammable system
//! > where a class itself is an instance of something and that something is maybedistributed)"
//! > — Ember, 2026-12-07
//!
//! The host holds two kinds of object and one journal.
//!
//! * **Class objects.** A bushel is an instance of `MetaBushel` (bushel id `0`): its state is a
//!   [`MetaState`] (`vk`, `floor_spec`, controller, ordering domain, method table). It is
//!   created by [`BushelHost::register_bushel`] and changed by
//!   [`BushelHost::upgrade_bushel_vk`] and [`BushelHost::migrate_bushel`]. The bushel's id is
//!   the instance id of its class object and never depends on `vk`, so an upgrade leaves the id,
//!   and the id of every asset the bushel issues, where it was.
//! * **Tab escrows.** Instances of the tab escrow bushel, stepped by [`tab_step`], which is the
//!   Rust transcription of `PanZk.Bushel.Examples.tabStep`.
//! * **The journal.** Every submitted call appends one entry: an [`AcceptedReceipt`] (nullifier,
//!   next commitment, deltas, ordering domain) or a [`RefusalReceipt`] with a typed reason. A
//!   refused call changes no state and advances no sequence number. Entries are hash-chained;
//!   [`BushelHost::verify_log`] recomputes the chain.
//!
//! **Authority.** A step takes an [`AuthCtx`], and an `AuthCtx` can only be made by
//! [`BushelHost`] from a [`SignedCall`]: the caller's tag on the call is checked, every link of
//! the delegation chain is checked to be issued by the previous holder and to attenuate the
//! previous grant, and the grant must not have expired at the verified era. The verified era is
//! the era of the anchor root the host holds for the bushel's ordering domain
//! ([`OrderingDomain::judge`]); no call carries an era.
//!
//! What this file does not do. Tags are checked through [`CallAuthenticator`]; the one
//! implementation here, [`MacKeyring`], is a keyed hash whose keys the host holds, so its tags
//! convince this host and nobody else. The delegation chain is checked in the clear. The floor
//! check of an upgrade is a [`FloorChecker`] the embedder supplies. Only the tab escrow has a
//! circuit: when [`BushelHost::set_tab_circuit`] has loaded the `WPRG` bytes Lean emits for
//! `PanZk.Bushel.Examples.tabProg`, every tab call is also run through that circuit and the
//! host refuses to proceed if the circuit and [`tab_step`] disagree. The circuit reports accept
//! or refuse and the cells; the typed reason of a refusal is the host's.

use crate::bundle::{WordBundle, WordBundleSpec};
use dsig_field::keccak::turboshake256;
use std::collections::BTreeMap;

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

const HASH_DOMAIN: u8 = 0x1F;

/// `TurboSHAKE256` over a label and length-prefixed parts, 50 bytes.
fn digest50(label: &[u8], parts: &[&[u8]]) -> Digest50 {
    let mut data = Vec::with_capacity(16 + label.len() + parts.iter().map(|p| p.len() + 8).sum::<usize>());
    data.extend_from_slice(&(label.len() as u64).to_le_bytes());
    data.extend_from_slice(label);
    for p in parts {
        data.extend_from_slice(&(p.len() as u64).to_le_bytes());
        data.extend_from_slice(p);
    }
    let mut out = [0u8; 50];
    turboshake256(&data, HASH_DOMAIN, &mut out);
    out
}

fn words_bytes(words: &[u64]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_le_bytes()).collect()
}

// ---------------------------------------------------------------------------------------------
// Authmesh
// ---------------------------------------------------------------------------------------------

/// The public statement of an authority proof (`PanZk.Bushel.AuthGrant`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AuthGrant {
    pub root: PrincipalId,
    pub holder: PrincipalId,
    pub ops_mask: u64,
    pub budget: u64,
    pub expiry_era: u64,
}

impl AuthGrant {
    /// The grant a principal holds on itself.
    pub fn own(p: PrincipalId) -> Self {
        Self { root: p, holder: p, ops_mask: u64::MAX, budget: u64::MAX, expiry_era: u64::MAX }
    }

    pub fn permits(&self, bit: u32) -> bool {
        bit < 64 && (self.ops_mask >> bit) & 1 == 1
    }

    /// `PanZk.Bushel.Attenuates self parent`.
    pub fn attenuates(&self, parent: &AuthGrant) -> bool {
        self.root == parent.root
            && self.ops_mask & parent.ops_mask == self.ops_mask
            && self.budget <= parent.budget
            && self.expiry_era <= parent.expiry_era
    }

    fn bytes(&self) -> Vec<u8> {
        words_bytes(&[self.root, self.holder, self.ops_mask, self.budget, self.expiry_era])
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

/// Checks a principal's tag on a message.
pub trait CallAuthenticator {
    fn verify(&self, principal: PrincipalId, message: &[u8], tag: &[u8]) -> bool;
}

/// A keyed-hash authenticator: the host holds one key per principal. Its tags convince this
/// host only; it is the default so the host runs without a signature dependency.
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
    fn verify(&self, principal: PrincipalId, message: &[u8], tag: &[u8]) -> bool {
        match self.tag(principal, message) {
            // Constant-time comparison of equal-length tags.
            Some(want) => want.len() == tag.len() && want.iter().zip(tag).fold(0u8, |a, (x, y)| a | (x ^ y)) == 0,
            None => false,
        }
    }
}

/// A verified call context (`PanZk.Bushel.AuthCtx`). Only [`BushelHost`] constructs one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AuthCtx {
    caller: PrincipalId,
    grant: AuthGrant,
    verified_era: u64,
}

impl AuthCtx {
    pub fn caller(&self) -> PrincipalId {
        self.caller
    }

    pub fn grant(&self) -> &AuthGrant {
        &self.grant
    }

    pub fn verified_era(&self) -> u64 {
        self.verified_era
    }

    /// The principal operation `bit` is done for (`AuthCtx.actsFor`).
    pub fn acts_for(&self, bit: u32) -> PrincipalId {
        if self.grant.permits(bit) { self.grant.root } else { self.caller }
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

    /// The argument words of the call (`tabArgs`): tag, operand, caller, actor, cap, era.
    pub fn args(&self, ctx: &AuthCtx) -> [u64; 6] {
        let (tag, x) = match self {
            TabOp::Settle { tick } => (0, *tick),
            TabOp::Roll { new_expiry } => (1, *new_expiry),
            TabOp::Expire => (2, 0),
        };
        [tag, x, ctx.caller, ctx.acts_for(self.bit()), ctx.grant.budget, ctx.verified_era]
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

/// `PanZk.Bushel.Examples.tabStep`, branch for branch.
pub fn tab_step(ctx: &AuthCtx, s: &TabState, op: &TabOp) -> StepOutcome<(TabState, Vec<AssetDelta>), TabRefusal> {
    use StepOutcome::{Accepted, Refused};
    match *op {
        TabOp::Settle { tick } => {
            if !(ctx.caller == s.payee && ctx.acts_for(TAB_SETTLE_BIT) == s.payer) {
                return Refused(TabRefusal::UnauthorizedCaller);
            }
            if s.closed != 0 {
                return Refused(TabRefusal::AlreadyClosed);
            }
            if s.settled >= tick {
                return Refused(TabRefusal::StaleTick);
            }
            if !(tick <= s.budget && tick <= ctx.grant.budget) {
                return Refused(TabRefusal::BudgetExceeded);
            }
            let delta = 0u64.wrapping_sub(tick.wrapping_sub(s.settled));
            Accepted((TabState { settled: tick, ..*s }, vec![AssetDelta { asset: s.asset, delta }]))
        }
        TabOp::Roll { new_expiry } => {
            if ctx.acts_for(TAB_ROLL_BIT) != s.payer {
                return Refused(TabRefusal::UnauthorizedCaller);
            }
            if s.closed != 0 {
                return Refused(TabRefusal::AlreadyClosed);
            }
            if s.expiry > new_expiry {
                return Refused(TabRefusal::ExpiryRegress);
            }
            Accepted((TabState { expiry: new_expiry, ..*s }, Vec::new()))
        }
        TabOp::Expire => {
            if ctx.acts_for(TAB_EXPIRE_BIT) != s.payer {
                return Refused(TabRefusal::UnauthorizedCaller);
            }
            if s.closed != 0 {
                return Refused(TabRefusal::AlreadyClosed);
            }
            let era = ctx.verified_era;
            if !(s.expiry <= era && s.grace <= era.wrapping_sub(s.expiry)) {
                return Refused(TabRefusal::GraceNotElapsed);
            }
            let delta = 0u64.wrapping_sub(s.budget.wrapping_sub(s.settled));
            Accepted((TabState { closed: 1, ..*s }, vec![AssetDelta { asset: s.asset, delta }]))
        }
    }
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
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MetaState {
    pub vk: Digest50,
    pub floor_spec: Digest50,
    pub controller: PrincipalId,
    pub anchor_domain: OrderingDomain,
    pub method_table: Vec<MethodEntry>,
}

impl MetaState {
    fn bytes(&self) -> Vec<u8> {
        let mut v = Vec::new();
        v.extend_from_slice(&self.vk);
        v.extend_from_slice(&self.floor_spec);
        v.extend_from_slice(&self.controller.to_le_bytes());
        v.extend_from_slice(&self.anchor_domain.bytes());
        v.extend_from_slice(&table_digest(&self.method_table));
        v
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MetaOp {
    UpgradeVk { new_table: Vec<MethodEntry>, cert: Vec<u8> },
    Migrate { to: OrderingDomain },
}

/// `PanZk.Bushel.MetaRefusal`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MetaRefusal {
    UnauthorizedCaller,
    FloorRegression,
}

/// Decides whether a certificate shows that code `vk` refines the floor (`FloorTheory.check`).
pub trait FloorChecker {
    fn check(&self, vk: &Digest50, floor: &Digest50, cert: &[u8]) -> bool;
}

/// `PanZk.Bushel.metaStep`.
pub fn meta_step<F: FloorChecker>(floor: &F, ctx: &AuthCtx, s: &MetaState, op: &MetaOp) -> StepOutcome<MetaState, MetaRefusal> {
    match op {
        MetaOp::UpgradeVk { new_table, cert } => {
            if ctx.acts_for(META_UPGRADE_BIT) != s.controller {
                return StepOutcome::Refused(MetaRefusal::UnauthorizedCaller);
            }
            let vk = table_digest(new_table);
            if !floor.check(&vk, &s.floor_spec, cert) {
                return StepOutcome::Refused(MetaRefusal::FloorRegression);
            }
            StepOutcome::Accepted(MetaState { vk, method_table: new_table.clone(), ..s.clone() })
        }
        MetaOp::Migrate { to } => {
            if ctx.acts_for(META_MIGRATE_BIT) != s.controller {
                return StepOutcome::Refused(MetaRefusal::UnauthorizedCaller);
            }
            StepOutcome::Accepted(MetaState { anchor_domain: *to, ..s.clone() })
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Calls and receipts
// ---------------------------------------------------------------------------------------------

/// What a call asks for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HostOp {
    /// Create the class object of a new bushel.
    Register { genesis: MetaState, cert: Vec<u8> },
    Meta(MetaOp),
    /// Create an escrow instance of the target bushel.
    OpenTab(TabParams),
    Tab(TabOp),
}

impl HostOp {
    fn bytes(&self) -> Vec<u8> {
        match self {
            HostOp::Register { genesis, cert } => [&[0u8][..], &genesis.bytes(), cert].concat(),
            HostOp::Meta(MetaOp::UpgradeVk { new_table, cert }) => [&[1u8][..], &table_digest(new_table), cert].concat(),
            HostOp::Meta(MetaOp::Migrate { to }) => [&[2u8][..], &to.bytes()].concat(),
            HostOp::OpenTab(p) => [&[3u8][..], &words_bytes(&[p.asset, p.budget, p.grace, p.expiry, p.payer, p.payee])].concat(),
            HostOp::Tab(TabOp::Settle { tick }) => [&[4u8][..], &tick.to_le_bytes()].concat(),
            HostOp::Tab(TabOp::Roll { new_expiry }) => [&[5u8][..], &new_expiry.to_le_bytes()].concat(),
            HostOp::Tab(TabOp::Expire) => vec![6u8],
        }
    }
}

/// A call as it arrives: who, on what, at which sequence number of the target, with what
/// delegation chain, tagged by the caller.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedCall {
    pub caller: PrincipalId,
    /// The root authority the chain starts from. With an empty chain this is the caller.
    pub root: PrincipalId,
    pub chain: Vec<DelegationLink>,
    pub bushel_id: BushelId,
    pub instance_id: InstanceId,
    /// The sequence number of the target this call is for. A call is good for one state.
    pub seq: u64,
    pub op: HostOp,
    pub tag: Vec<u8>,
}

impl SignedCall {
    /// The message the caller tags.
    pub fn message(&self) -> Digest50 {
        let mut chain = Vec::new();
        for l in &self.chain {
            chain.extend_from_slice(&l.grant.bytes());
        }
        digest50(
            b"bushel.authmesh.call",
            &[&words_bytes(&[self.caller, self.root, self.bushel_id, self.instance_id, self.seq]), &chain, &self.op.bytes()],
        )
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
}

impl Refusal {
    /// The two-byte code of a reason in a journal entry's digest: its kind, then its case.
    pub fn code(&self) -> [u8; 2] {
        match self {
            Refusal::Auth(f) => [0, *f as u8],
            Refusal::Tab(r) => [1, *r as u8],
            Refusal::Meta(r) => [2, *r as u8],
            Refusal::Register(r) => [3, *r as u8],
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RegisterRefusal {
    IdTaken,
    FloorRegression,
    VkNotTableDigest,
    NotController,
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

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LogEntry {
    Accepted(AcceptedReceipt),
    Refused(RefusalReceipt),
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

const TAB_NARGS: usize = 6;
const TAB_NCELLS: usize = 10;
const TAB_FUEL: u64 = 4;

/// The `WPRG` circuit Lean emits for `tabProg`, with the port layout of
/// `PanZk.Compile.encodeP`: variable slots, memory cells, clock, ok, ret, rv, brk, cnt.
#[derive(Clone, Debug)]
pub struct TabCircuit {
    bundle: WordBundle,
    nvars: usize,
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
}

impl TabCircuit {
    /// Load the Lean-emitted `WPRG` v1 bytes (36-byte header).
    pub fn from_wprg_bytes(bytes: &[u8]) -> Result<Self, HostError> {
        if bytes.len() < 36 || &bytes[0..4] != b"WPRG" {
            return Err(HostError::Circuit("not a Lean WPRG v1 program".into()));
        }
        let u32_at = |off: usize| u32::from_le_bytes([bytes[off], bytes[off + 1], bytes[off + 2], bytes[off + 3]]) as usize;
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
        Ok(Self { bundle, nvars: inputs - TAB_NCELLS - 6 })
    }

    /// Run the circuit on a call and return its accept word and its ten output cells.
    pub fn run(&self, args: &[u64; 6], cells: &[u64; TAB_NCELLS]) -> Result<(u64, [u64; TAB_NCELLS]), HostError> {
        let nports = self.nvars + TAB_NCELLS + 2;
        let mut input = vec![0u64; nports + 4];
        input[..TAB_NARGS].copy_from_slice(args);
        input[self.nvars..self.nvars + TAB_NCELLS].copy_from_slice(cells);
        input[self.nvars + TAB_NCELLS] = TAB_FUEL;
        input[self.nvars + TAB_NCELLS + 1] = 1;
        let (_, out) = self.bundle.evaluate(&input, &[]).map_err(|e| HostError::Circuit(format!("{e:?}")))?;
        if out[self.nvars + TAB_NCELLS] != 0 || out[self.nvars + TAB_NCELLS + 1] != 1 {
            return Err(HostError::CircuitDisagrees { what: "clock or ok flag" });
        }
        let mut cells_out = [0u64; TAB_NCELLS];
        cells_out.copy_from_slice(&out[self.nvars..self.nvars + TAB_NCELLS]);
        Ok((out[nports + 1], cells_out))
    }
}

/// The ten cells of a step's image: the state, then the delta port (`deltaPort`).
fn tab_image_cells(state: &TabState, deltas: &[AssetDelta]) -> [u64; TAB_NCELLS] {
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
            LogEntry::Refused(_) => None,
        }
    }

    pub fn refusal(&self) -> Option<Refusal> {
        match &self.entry {
            LogEntry::Accepted(_) => None,
            LogEntry::Refused(r) => Some(r.reason),
        }
    }
}

/// Class objects, escrow instances and their journal.
pub struct BushelHost<A: CallAuthenticator, F: FloorChecker> {
    auth: A,
    floor: F,
    classes: BTreeMap<BushelId, (MetaState, u64)>,
    tabs: BTreeMap<(BushelId, InstanceId), (TabState, u64)>,
    anchor: AnchorView,
    tab_circuit: Option<TabCircuit>,
    log: Vec<LogEntry>,
    heads: Vec<Digest50>,
}

impl<A: CallAuthenticator, F: FloorChecker> BushelHost<A, F> {
    /// A host whose only class object is `MetaBushel`'s own: instance `0` of bushel `0`.
    pub fn new(auth: A, floor: F, meta_genesis: MetaState, anchor: AnchorView) -> Self {
        let mut classes = BTreeMap::new();
        classes.insert(META_BUSHEL_ID, (meta_genesis, 0));
        Self { auth, floor, classes, tabs: BTreeMap::new(), anchor, tab_circuit: None, log: Vec::new(), heads: Vec::new() }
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
    fn target(&self, call: &SignedCall) -> (u64, Digest50) {
        let (b, i) = (call.bushel_id, call.instance_id);
        if b == META_BUSHEL_ID {
            if let Some((ms, seq)) = self.classes.get(&i) {
                return (*seq, state_commit(b, i, *seq, &ms.bytes()));
            }
        } else if let Some((ts, seq)) = self.tabs.get(&(b, i)) {
            return (*seq, state_commit(b, i, *seq, &words_bytes(&ts.cells())));
        }
        (0, vacant_commit(b, i))
    }

    /// The ordering domain a call on this target is verified against: the class's own for an
    /// upgrade, the bushel's for one of its instances, and the host's own log for a registration
    /// and for a migration. Leaving a domain never waits on the domain being left.
    fn domain_of(&self, call: &SignedCall) -> OrderingDomain {
        if matches!(call.op, HostOp::Register { .. } | HostOp::Meta(MetaOp::Migrate { .. })) {
            return OrderingDomain::LocalPeer;
        }
        let class = if call.bushel_id == META_BUSHEL_ID { call.instance_id } else { call.bushel_id };
        self.classes.get(&class).map_or(OrderingDomain::LocalPeer, |c| c.0.anchor_domain)
    }

    /// Build the verified context of a call, or say why there is none.
    fn authenticate(&self, call: &SignedCall, seq: u64, domain: &OrderingDomain) -> Result<(AuthCtx, Option<u64>), AuthFailure> {
        if !self.auth.verify(call.caller, &call.message(), &call.tag) {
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
        let mut grant = AuthGrant::own(call.root);
        for link in &call.chain {
            if !self.auth.verify(grant.holder, &link_message(&grant, &link.grant), &link.tag) {
                return Err(AuthFailure::BadLinkTag);
            }
            if !link.grant.attenuates(&grant) {
                return Err(AuthFailure::NotAnAttenuation);
            }
            grant = link.grant;
        }
        if grant.holder != call.caller {
            return Err(AuthFailure::BadLinkTag);
        }
        let verified_era = self.anchor.root_era;
        if verified_era > grant.expiry_era {
            return Err(AuthFailure::GrantExpired);
        }
        Ok((AuthCtx { caller: call.caller, grant, verified_era }, stale))
    }

    /// Submit a call. Exactly one journal entry is appended, accepted or refused, unless the
    /// compiled circuit disagrees with the host's step, in which case nothing happens.
    pub fn submit(&mut self, call: &SignedCall) -> Result<Submitted, HostError> {
        let (seq, commit) = self.target(call);
        let domain = self.domain_of(call);
        let (b, i) = (call.bushel_id, call.instance_id);
        let refuse = |host: &mut Self, caller, era, reason| {
            Ok(host.append(LogEntry::Refused(RefusalReceipt { bushel_id: b, instance_id: i, commit, caller, era, reason })))
        };
        let root_era = self.anchor.root_era;
        let (ctx, stale) = match self.authenticate(call, seq, &domain) {
            Ok(v) => v,
            Err(f) => return refuse(self, call.caller, root_era, Refusal::Auth(f)),
        };
        let era = ctx.verified_era;
        let accept = |host: &mut Self, next_commit, deltas, domain| {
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
                } else if ctx.acts_for(META_UPGRADE_BIT) != genesis.controller {
                    Some(Refusal::Register(RegisterRefusal::NotController))
                } else if genesis.vk != table_digest(&genesis.method_table) {
                    Some(Refusal::Register(RegisterRefusal::VkNotTableDigest))
                } else if !self.floor.check(&genesis.vk, &genesis.floor_spec, cert) {
                    Some(Refusal::Register(RegisterRefusal::FloorRegression))
                } else {
                    None
                };
                if let Some(reason) = reason {
                    return refuse(self, ctx.caller, era, reason);
                }
                let next = state_commit(b, i, 1, &genesis.bytes());
                self.classes.insert(i, (genesis.clone(), 1));
                accept(self, next, Vec::new(), genesis.anchor_domain)
            }
            HostOp::Meta(op) => {
                let Some((ms, _)) = self.classes.get(&i).filter(|_| b == META_BUSHEL_ID) else {
                    return refuse(self, ctx.caller, era, Refusal::Auth(AuthFailure::UnknownTarget));
                };
                match meta_step(&self.floor, &ctx, ms, op) {
                    StepOutcome::Refused(r) => refuse(self, ctx.caller, era, Refusal::Meta(r)),
                    StepOutcome::Accepted(ms2) => {
                        let next = state_commit(b, i, seq + 1, &ms2.bytes());
                        let dom = ms2.anchor_domain;
                        self.classes.insert(i, (ms2, seq + 1));
                        accept(self, next, Vec::new(), dom)
                    }
                }
            }
            HostOp::OpenTab(p) => {
                // The payer escrows its own budget: opening is the payer's, or a delegate's.
                if b == META_BUSHEL_ID || !self.classes.contains_key(&b) || self.tabs.contains_key(&(b, i)) {
                    return refuse(self, ctx.caller, era, Refusal::Auth(AuthFailure::UnknownTarget));
                }
                if ctx.acts_for(TAB_ROLL_BIT) != p.payer || p.budget >= 1 << 63 {
                    return refuse(self, ctx.caller, era, Refusal::Tab(TabRefusal::UnauthorizedCaller));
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
                self.tabs.insert((b, i), (ts, 1));
                accept(self, next, vec![AssetDelta { asset: p.asset, delta: p.budget }], domain)
            }
            HostOp::Tab(op) => {
                let Some((ts, _)) = self.tabs.get(&(b, i)).copied() else {
                    return refuse(self, ctx.caller, era, Refusal::Auth(AuthFailure::UnknownTarget));
                };
                let outcome = tab_step(&ctx, &ts, op);
                if let Some(circuit) = &self.tab_circuit {
                    let (rv, cells) = circuit.run(&op.args(&ctx), &tab_image_cells(&ts, &[]))?;
                    let (want_rv, want_cells) = match &outcome {
                        StepOutcome::Accepted((s2, ds)) => (1, tab_image_cells(s2, ds)),
                        StepOutcome::Refused(_) => (0, tab_image_cells(&ts, &[])),
                    };
                    if rv != want_rv {
                        return Err(HostError::CircuitDisagrees { what: "accept word" });
                    }
                    if cells != want_cells {
                        return Err(HostError::CircuitDisagrees { what: "cells" });
                    }
                }
                match outcome {
                    StepOutcome::Refused(r) => refuse(self, ctx.caller, era, Refusal::Tab(r)),
                    StepOutcome::Accepted((s2, deltas)) => {
                        let next = state_commit(b, i, seq + 1, &words_bytes(&s2.cells()));
                        self.tabs.insert((b, i), (s2, seq + 1));
                        accept(self, next, deltas, domain)
                    }
                }
            }
        }
    }

    /// Register a new bushel: create its class object as an instance of `MetaBushel`.
    pub fn register_bushel(&mut self, call: &SignedCall) -> Result<Submitted, HostError> {
        match call.op {
            HostOp::Register { .. } => self.submit(call),
            _ => Err(HostError::WrongOp),
        }
    }

    /// Replace a bushel's method table. The bushel's id, and so the id of its assets and the
    /// membership of its instances, are untouched.
    pub fn upgrade_bushel_vk(&mut self, call: &SignedCall) -> Result<Submitted, HostError> {
        match call.op {
            HostOp::Meta(MetaOp::UpgradeVk { .. }) => self.submit(call),
            _ => Err(HostError::WrongOp),
        }
    }

    /// Move a bushel to another ordering domain.
    pub fn migrate_bushel(&mut self, call: &SignedCall) -> Result<Submitted, HostError> {
        match call.op {
            HostOp::Meta(MetaOp::Migrate { .. }) => self.submit(call),
            _ => Err(HostError::WrongOp),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct AnyFloor;
    impl FloorChecker for AnyFloor {
        /// A certificate is the floor digest itself.
        fn check(&self, _vk: &Digest50, floor: &Digest50, cert: &[u8]) -> bool {
            cert == floor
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

    fn class(table: Vec<MethodEntry>) -> MetaState {
        MetaState { vk: table_digest(&table), floor_spec: [3u8; 50], controller: ADMIN, anchor_domain: OrderingDomain::LocalPeer, method_table: table }
    }

    fn signed(k: &MacKeyring, caller: PrincipalId, root: PrincipalId, chain: Vec<DelegationLink>, target: (BushelId, InstanceId), seq: u64, op: HostOp) -> SignedCall {
        let mut c = SignedCall { caller, root, chain, bushel_id: target.0, instance_id: target.1, seq, op, tag: Vec::new() };
        c.tag = k.tag(caller, &c.message()).unwrap();
        c
    }

    /// The payer's allowance to the payee: `settle` only, capped.
    fn allowance(k: &MacKeyring, cap: u64) -> Vec<DelegationLink> {
        let parent = AuthGrant::own(PAYER);
        let grant = AuthGrant { root: PAYER, holder: PAYEE, ops_mask: 1 << TAB_SETTLE_BIT, budget: cap, expiry_era: u64::MAX };
        vec![DelegationLink { grant, tag: k.tag(PAYER, &link_message(&parent, &grant)).unwrap() }]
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
        let grant = AuthGrant { root: PAYER, holder: PAYEE, ops_mask: 1, budget: 1000, expiry_era: u64::MAX };
        let forged = vec![DelegationLink { grant, tag: k.tag(PAYEE, &link_message(&parent, &grant)).unwrap() }];
        let c = signed(&k, PAYEE, PAYER, forged, (TAB_BUSHEL, 1), 1, HostOp::Tab(TabOp::Settle { tick: 5 }));
        assert_eq!(h.submit(&c).unwrap().refusal(), Some(Refusal::Auth(AuthFailure::BadLinkTag)));
        // A second hop that widens the first: the payee re-delegates `expire`, which it never had.
        let mut chain = allowance(&k, 500);
        let wide = AuthGrant { root: PAYER, holder: STRANGER, ops_mask: 1 << TAB_EXPIRE_BIT, budget: 500, expiry_era: u64::MAX };
        chain.push(DelegationLink { grant: wide, tag: k.tag(PAYEE, &link_message(&chain[0].grant, &wide)).unwrap() });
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
            LogEntry::Accepted(_) => unreachable!(),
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
        let c = signed(&k, STRANGER, STRANGER, Vec::new(), (META_BUSHEL_ID, TAB_BUSHEL), 1, HostOp::Meta(MetaOp::UpgradeVk { new_table: table.clone(), cert: vec![3u8; 50] }));
        assert_eq!(h.upgrade_bushel_vk(&c).unwrap().refusal(), Some(Refusal::Meta(MetaRefusal::UnauthorizedCaller)));
        // The controller without a certificate for the floor.
        let c = signed(&k, ADMIN, ADMIN, Vec::new(), (META_BUSHEL_ID, TAB_BUSHEL), 1, HostOp::Meta(MetaOp::UpgradeVk { new_table: table.clone(), cert: vec![4u8; 50] }));
        assert_eq!(h.upgrade_bushel_vk(&c).unwrap().refusal(), Some(Refusal::Meta(MetaRefusal::FloorRegression)));
        assert_eq!(h.class(TAB_BUSHEL).unwrap().vk, old_vk);
        // The controller with one.
        let c = signed(&k, ADMIN, ADMIN, Vec::new(), (META_BUSHEL_ID, TAB_BUSHEL), 1, HostOp::Meta(MetaOp::UpgradeVk { new_table: table.clone(), cert: vec![3u8; 50] }));
        assert!(h.upgrade_bushel_vk(&c).unwrap().accepted().is_some());
        assert_ne!(h.class(TAB_BUSHEL).unwrap().vk, old_vk);
        assert_eq!(h.class(TAB_BUSHEL).unwrap().vk, table_digest(&table));
        // The escrow is still an instance of bushel 7 and its asset is still asset 7.
        assert_eq!(h.tab(TAB_BUSHEL, 1).unwrap().asset, TAB_BUSHEL);
        assert!(h.verify_log());
    }

    #[test]
    fn a_federation_root_is_usable_within_its_grace_and_the_receipt_says_so() {
        let (mut h, k) = host_with_tab(50);
        let fed = OrderingDomain::Federation { root_id: [5u8; 50], stale_grace_eras: 3 };
        let c = signed(&k, ADMIN, ADMIN, Vec::new(), (META_BUSHEL_ID, TAB_BUSHEL), 1, HostOp::Meta(MetaOp::Migrate { to: fed }));
        assert_eq!(h.migrate_bushel(&c).unwrap().accepted().unwrap().domain, fed);
        // Two eras behind: accepted, with the lag on the receipt.
        h.set_anchor(AnchorView { root_era: 50, now_era: 52 });
        let c = signed(&k, PAYER, PAYER, Vec::new(), (TAB_BUSHEL, 1), 1, HostOp::Tab(TabOp::Roll { new_expiry: 200 }));
        assert_eq!(h.submit(&c).unwrap().accepted().unwrap().stale_lag_eras, Some(2));
        // Four eras behind: no context can be built.
        h.set_anchor(AnchorView { root_era: 50, now_era: 54 });
        let c = signed(&k, PAYER, PAYER, Vec::new(), (TAB_BUSHEL, 1), 2, HostOp::Tab(TabOp::Roll { new_expiry: 300 }));
        assert_eq!(h.submit(&c).unwrap().refusal(), Some(Refusal::Auth(AuthFailure::AnchorExpired)));
        // The controller leaves the dead federation for its own log, and the escrow works again.
        let c = signed(&k, ADMIN, ADMIN, Vec::new(), (META_BUSHEL_ID, TAB_BUSHEL), 2, HostOp::Meta(MetaOp::Migrate { to: OrderingDomain::LocalPeer }));
        assert_eq!(h.migrate_bushel(&c).unwrap().accepted().unwrap().domain, OrderingDomain::LocalPeer);
        let c = signed(&k, PAYER, PAYER, Vec::new(), (TAB_BUSHEL, 1), 2, HostOp::Tab(TabOp::Roll { new_expiry: 300 }));
        assert_eq!(h.submit(&c).unwrap().accepted().unwrap().stale_lag_eras, None);
    }
}
