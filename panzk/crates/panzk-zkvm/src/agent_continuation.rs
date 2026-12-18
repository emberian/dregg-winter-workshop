//! Agent tool calls as capability-guarded continuations.
//!
//! An agent's turn that calls a tool ends as an [`AgentPendingForm`]: a co-receipt whose hole is
//! the tool's result. The form pins, before the tool answers,
//!
//! * the agent's state, as the [`UmemBoundary`] its turn stopped at (the form's `cMembrane`): a
//!   [`PrefixRadixUmem`] view in which only the regions the call touches are opened and every
//!   other region is a `BlindSibling` of its digest, plus the agent's cumulative debit;
//! * the call, as a typed [`ToolCallSpec`] under the id the provider issued for it (the form's
//!   port commitment, [`AgentPendingForm::port_commit`]);
//! * where the result goes: one [`UmemCell`], a region of that tree;
//! * what the resumed turn may do with it: [`ActionBounds`] naming one slot of the agent's
//!   capability table, one target, one operation, one asset and a spending limit, and the
//!   residual membrane circuit that decides a spend against the agent's hidden budget.
//!
//! A [`ToolFill`] resumes the form. It carries the tool's [`ToolEvidence`], and optionally a
//! [`ResumeAction`]. [`verify_resume`] accepts it only if
//!
//! 1. the evidence proves the pinned spec for this form (the form's digest is the context of
//!    every kernel proof, and [`pqtlsn_tool_context`] of it the signed `context` of a pqtlsn
//!    session's statement, so a proof or a notarization made for another call does not verify);
//! 2. any action is a verified fill of the pinned membrane at the pinned hidden state that the
//!    form's [`HolePredicate`] accepts, its debit is within [`ActionBounds::max_spend`], and the
//!    capability in the pinned slot is the agent's, permits the operation on the target, covers
//!    the debit and has not expired.
//!
//! The outcome is a function of the form and the verified result alone: the next boundary is the
//! pinned boundary with the result's digest written to the pinned cell and the debit added to its
//! running total, and the only asset moved is the pinned one, by the debit the membrane computed.
//! The total is checked against the capability on every resume, so a chain of calls cannot spend
//! a slice more than once. Every region the form did not open keeps its digest: a suspended call
//! cannot move the agent's RAM, ROM or inboxes, and the next form may open other regions of the
//! same root. A tool result (or whatever a model
//! made of it) selects none of the target, the operation, the asset or the cell, so text
//! injected into a result is confined to the value of one cell and to an action the agent
//! could already take.
//!
//! The following tools share the same continuation rule:
//!
//! * a compiled Catena / open-hypergraph kernel proved with `Optic + Shout`
//!   ([`ToolCallSpec::Kernel`]), or a chain of SGD steps on committed weights
//!   ([`ToolCallSpec::ChainedLearning`]), both from `dsig_hypergraph::kernel_receipt`;
//! * a notarized HTTPS exchange ([`ToolCallSpec::NotarizedHttps`], `panzk-zktls`);
//! * a signed DSIG call tree with a redacted JSON proof and public policy, bound to the full form;
//! * a worker's post-quantum stream receipt for a model call ([`ToolCallSpec::ModelReceipt`]).
//!
//! A sequence of calls on one agent is a [`ToolCallTree`]: every hop's form and fill, each hop
//! naming the earlier hop that asked for it. Its hops consume and produce boundary roots the way
//! batch turns consume nullifiers and produce commitments, and each intermediate root is produced
//! by one hop and consumed by the next, so a batch cut removes them and leaves the first root
//! consumed and the last produced ([`TreeOutcome`]).
//!
//! The host side (who may suspend, multiple pending forms per agent, journaling) is
//! `BushelHost::{open_agent_instance, suspend_agent_turn, resume_agent_turn,
//! accept_tool_call_tree}`.

mod calltree;
pub use calltree::{CallTreeSpec, call_tree_id, call_tree_policy_suffix};
mod codec;
mod evidence;
mod registry;

use std::collections::BTreeMap;

use dreggference_wire::pq_receipt::PqAttestation;
use dreggference_wire::receipt::{WorkerStreamReceiptBody, sha256};
use dsig_binfield::BinZkProfile;
use dsig_hypergraph::kernel_receipt::{
    ChainKernel, ChainedLearningReceipt, HypergraphComputeReceipt, KernelDigest, RegionKernel,
    examples_digest, verify_chained_learning, verify_compute,
};
use dsig_hypergraph::pancake_catena_weld::Val;

use crate::bushel_host::{
    AssetDelta, BushelId, CapRefusal, CapTable, Digest50, InstanceId, PrincipalId, Target,
    digest50, words_bytes,
};
use crate::co_receipt::{CapHandoff, HolePredicate, MAX_BATCH_HALF_TURNS};
use crate::residual_membrane::{
    MembraneFillProof, MembraneFillStatement, ResidualCircuitVk, verify_membrane_fill,
};
use crate::prefix_umem::{
    BitPrefix, CertRegime, PrefixRadixUmem, PrefixUmemError, SealCarrier, SealFunctor, UmemRegionSlot,
};
use crate::zktls_oracle::{
    CaveatJsonSegment, PqTlsnOracleCaveat, PqTlsnOracleTranscript, ZkTlsOracleCaveat, ZkTlsTranscript,
};

/// Why a form, a fill or a tree was refused. Nothing changed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ContinuationError {
    /// The spec names a kernel the verifier has not registered.
    UnknownKernel,
    /// The evidence is of another kind than the spec, or states something the spec does not pin
    /// (another kernel, other arguments, other examples, another channel or model).
    SpecMismatch(&'static str),
    /// The tool's proof or signature does not verify.
    ToolProof(String),
    /// The form allows no action, or the action is not a fill of its membrane at its boundary.
    Membrane(&'static str),
    /// The membrane refused the action, or its debit exceeds the form's limit.
    HoleRejected(String),
    /// The capability table does not let the agent do the action.
    Capability(CapRefusal),
    /// The capability does not cover the debit, has expired, or waits on a caveat.
    CapabilityBound(&'static str),
    /// The form has expired.
    Expired,
    /// The hops are not one chain of boundaries on one agent, or a parent is not an earlier hop.
    Tree(&'static str),
    /// The result cell cannot take the result in the form's view of the agent's umem.
    Store(PrefixUmemError),
}

impl core::fmt::Display for ContinuationError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::UnknownKernel => write!(f, "the spec names an unregistered kernel"),
            Self::SpecMismatch(what) => write!(f, "the evidence does not match the spec: {what}"),
            Self::ToolProof(e) => write!(f, "the tool's proof does not verify: {e}"),
            Self::Membrane(what) => write!(f, "membrane: {what}"),
            Self::HoleRejected(e) => write!(f, "the membrane refused the action: {e}"),
            Self::Capability(r) => write!(f, "capability table: {r:?}"),
            Self::CapabilityBound(what) => write!(f, "capability: {what}"),
            Self::Expired => write!(f, "the pending form has expired"),
            Self::Tree(what) => write!(f, "call tree: {what}"),
            Self::Store(e) => write!(f, "umem: {e}"),
        }
    }
}

impl std::error::Error for ContinuationError {}

// ---------------------------------------------------------------------------------------------
// The umem boundary
// ---------------------------------------------------------------------------------------------

/// Where a tool's result goes: a region of the agent's [`PrefixRadixUmem`]. A result is written
/// only into an empty region or over an earlier result ([`result_leaf`]), never over a Twist page,
/// a ROM page, a confluent region or an unopened sibling.
pub type UmemCell = BitPrefix;

/// Prefix bits of the result regions of a [`UmemBoundary::genesis`] store.
pub const GENESIS_CELL_BITS: usize = 3;

/// The leaf a resume writes: the proved output, sealed opaque and certified by the verification
/// [`verify_resume`] ran before the write (it is not challengeable afterwards, hence
/// [`CertRegime::ZkProof`]), with the digest of the call that produced it.
pub fn result_leaf(spec: &ToolCallSpec, output: &Digest50) -> UmemRegionSlot {
    UmemRegionSlot::SealedRegion(SealCarrier {
        functor: SealFunctor::OpaqueFrame,
        regime: CertRegime::ZkProof,
        payload_commit: *output,
        aux_witness_digest: Some(spec.digest()),
    })
}

fn is_result_region(node: &PrefixRadixUmem) -> bool {
    matches!(
        node,
        PrefixRadixUmem::Empty
            | PrefixRadixUmem::Leaf(UmemRegionSlot::SealedRegion(SealCarrier {
                functor: SealFunctor::OpaqueFrame,
                regime: CertRegime::ZkProof,
                aux_witness_digest: Some(_),
                ..
            }))
    )
}

/// A complete tree of `2^bits` empty regions.
fn empty_cells(bits: usize) -> PrefixRadixUmem {
    match bits {
        0 => PrefixRadixUmem::Empty,
        n => PrefixRadixUmem::branch(empty_cells(n - 1), empty_cells(n - 1)),
    }
}

/// The committed boundary of an agent's umem between turns.
///
/// * `c_membrane` commits the hidden state the agent's membrane circuit reads
///   ([`crate::residual_membrane::commit_membrane_state`]): its budget and policy cells.
/// * `store` is the agent's [`PrefixRadixUmem`], or a view of it: any subtree a turn does not
///   touch may be a `BlindSibling` of its root ([`Self::framed`]). Two views of one state have
///   one [`Self::root`], so a form may open a different region than the form before it opened,
///   and a call that suspends carries only the regions it reads and writes while every other
///   region (`RwTwistPage` RAM, `RoShoutPage` ROM, `ConfluentJoin` inboxes) is pinned by its
///   digest and cannot change across the suspension.
/// * `spent` is what the agent's resumed actions have debited so far, over all its
///   capabilities; a debit is accepted only while `spent` plus it stays within the slice of the
///   capability it is drawn on. Summing across capabilities never undercounts any one slice.
///
/// A resume writes the proved result into its cell ([`Self::write`]) and adds its debit
/// ([`Self::debited`]); a proved Twist turn moves one `RwTwistPage` ([`Self::step_twist`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UmemBoundary {
    pub c_membrane: Digest50,
    pub store: PrefixRadixUmem,
    pub spent: u64,
}

impl UmemBoundary {
    pub fn new(c_membrane: Digest50, store: PrefixRadixUmem) -> Self {
        Self { c_membrane, store, spent: 0 }
    }

    /// The boundary of a store of `2^GENESIS_CELL_BITS` empty result regions over the hidden
    /// state `c_membrane`.
    pub fn genesis(c_membrane: Digest50) -> Self {
        Self::new(c_membrane, empty_cells(GENESIS_CELL_BITS))
    }

    /// The boundary of an agent whose working memory is the `RwTwistPage` at `[false]`, at the
    /// committed root `root` of a umem Twist memory of `2^log_words` words (the `final_root` of
    /// the `dsig_twist::UmemBoundary` its last proved turn ended at), beside
    /// `2^(GENESIS_CELL_BITS - 1)` empty result regions under `[true]`.
    pub fn over_twist_root(c_membrane: Digest50, log_words: u8, root: dsig_twist::UmemRoot) -> Self {
        let page = PrefixRadixUmem::Leaf(UmemRegionSlot::from_twist_root(log_words, root));
        Self::new(c_membrane, PrefixRadixUmem::branch(page, empty_cells(GENESIS_CELL_BITS - 1)))
    }

    /// The boundary's root: what a pending form pins and a journal entry publishes.
    pub fn root(&self) -> Digest50 {
        digest50(
            b"bushel.agent.umem.boundary.v2",
            &[&self.c_membrane, &self.store.root(), &self.spent.to_le_bytes()],
        )
    }

    /// The same state with only the regions at `open` opened: every subtree off their paths is
    /// a `BlindSibling` of its root. Same [`Self::root`].
    pub fn framed(&self, open: &[BitPrefix]) -> Result<Self, ContinuationError> {
        if open.iter().any(|p| self.store.get_at(p).is_none()) {
            return Err(ContinuationError::Store(PrefixUmemError::PrefixNotResolvable));
        }
        let store = frame_to(&self.store, open, &mut Vec::new());
        Ok(Self { c_membrane: self.c_membrane, store, spent: self.spent })
    }

    /// The boundary after writing `value`, the output of `spec`, to `cell`.
    pub fn write(&self, cell: &UmemCell, spec: &ToolCallSpec, value: &Digest50) -> Result<Self, ContinuationError> {
        match self.store.get_at(cell) {
            Some(node) if is_result_region(node) => {}
            Some(PrefixRadixUmem::BlindSibling(_)) => {
                return Err(ContinuationError::Store(PrefixUmemError::UnexpectedSlotKind(
                    "the result cell is not opened in the form's view",
                )));
            }
            Some(_) => {
                return Err(ContinuationError::Store(PrefixUmemError::UnexpectedSlotKind(
                    "a result is written only into an empty region or over an earlier result",
                )));
            }
            None => return Err(ContinuationError::Store(PrefixUmemError::PrefixNotResolvable)),
        }
        let store = self
            .store
            .set_at(cell, PrefixRadixUmem::Leaf(result_leaf(spec, value)))
            .map_err(ContinuationError::Store)?;
        Ok(Self { c_membrane: self.c_membrane, store, spent: self.spent })
    }

    /// The boundary after a debit of `amount`.
    pub fn debited(&self, amount: u64) -> Result<Self, ContinuationError> {
        let spent = self
            .spent
            .checked_add(amount)
            .ok_or(ContinuationError::CapabilityBound("the agent's cumulative debit overflows"))?;
        Ok(Self { c_membrane: self.c_membrane, store: self.store.clone(), spent })
    }

    /// The boundary after the proved Twist turn `turn` on its `RwTwistPage`, checked under `vk`.
    ///
    /// The page moves only along a verified hiding `UmemTwistZk` chain
    /// ([`dsig_slab::twist::verify_umem_chain`]): every turn's Twist continuation proof verifies
    /// on its `ZkSlab`, adjacent turns share their boundary root, and every root is opened by a
    /// hiding `ZkBaseFold` proof discharging the turns' boundary claims. The page must hold the
    /// chain's first root (its `page_commit` is that root's digest, at `vk`'s `log_k` words), and
    /// it then holds the last. No unproved write moves a page: there is no other way to change
    /// a `RwTwistPage` of a boundary.
    pub fn step_twist(&self, vk: &TwistPageVk, turn: &TwistPageTurn) -> Result<Self, ContinuationError> {
        let boundary = vk.verify(turn)?;
        let store = self
            .store
            .apply_rw_twist_step(&turn.page, vk.log_words(), &boundary)
            .map_err(ContinuationError::Store)?;
        Ok(Self { c_membrane: self.c_membrane, store, spent: self.spent })
    }
}

/// What a verifier pins about the Twist turns that may move an agent's RAM page: the `ZkSlab`
/// column segments and prefix of the turn's layout, the Twist parameters (`log_k` words of
/// memory, `log_t` cycles), and the hiding proof profile.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TwistPageVk {
    pub segments: Vec<(String, usize)>,
    pub prefix: String,
    pub params: dsig_twist::TwistParams,
    pub profile: BinZkProfile,
}

impl TwistPageVk {
    /// The layout of a bare RAM turn: the four Twist zero-knowledge segments under `prefix`.
    pub fn ram(prefix: &str, log_k: usize, log_t: usize, profile: BinZkProfile) -> Result<Self, ContinuationError> {
        let params = dsig_slab::twist::params(log_k, log_t).map_err(|e| ContinuationError::ToolProof(format!("twist params: {e:?}")))?;
        if log_k > u8::MAX as usize {
            return Err(ContinuationError::Store(PrefixUmemError::UnexpectedSlotKind("a page has at most 2^255 words")));
        }
        let segments = dsig_slab::twist::segments(&params).iter().map(|(s, v)| (format!("{prefix}/{s}"), *v)).collect();
        Ok(Self { segments, prefix: prefix.to_owned(), params, profile})
    }

    pub fn layout(&self) -> Result<dsig_slab::Layout, ContinuationError> {
        let specs: Vec<(&str, usize)> = self.segments.iter().map(|(n, v)| (n.as_str(), *v)).collect();
        dsig_slab::Layout::new(&specs).map_err(|e| ContinuationError::ToolProof(format!("twist layout: {e:?}")))
    }

    /// `log_k` of the page, as a `RwTwistPage` stores it.
    pub fn log_words(&self) -> u8 {
        self.params.log_k as u8
    }

    /// The digest a [`TwistPageTurn`] names and an owner's tag covers.
    pub fn digest(&self) -> Digest50 {
        let mut segs = Vec::new();
        for (name, vars) in &self.segments {
            segs.extend_from_slice(&(name.len() as u64).to_le_bytes());
            segs.extend_from_slice(name.as_bytes());
            segs.extend_from_slice(&(*vars as u64).to_le_bytes());
        }
        let profile = [match self.profile {
            BinZkProfile::Everyday80 => 0u8,
            BinZkProfile::Standard128 => 1,
            BinZkProfile::Qrom148 => 2,
        }];
        digest50(
            b"bushel.agent.twist.page.vk.v2",
            &[&segs, self.prefix.as_bytes(), &self.params.descriptor(), &profile],
        )
    }

    /// Verify `turn` under this key and return the page's `(first root, last root)` boundary.
    pub fn verify(&self, turn: &TwistPageTurn) -> Result<dsig_twist::UmemBoundary, ContinuationError> {
        if turn.vk != self.digest() {
            return Err(ContinuationError::SpecMismatch("the Twist turn names another page key"));
        }
        let layout = self.layout()?;
        dsig_slab::twist::verify_umem_chain(&layout, &self.prefix, &self.params, &turn.chain, self.profile, dsig_binfield::Destination::Offchain)
            .map_err(|e| ContinuationError::ToolProof(format!("umem twist chain: {e:?}")))?;
        turn.boundary().ok_or(ContinuationError::ToolProof("umem twist chain: no roots".into()))
    }
}

/// A proved move of one `RwTwistPage` of an agent's umem: a hiding `UmemTwistZk` chain
/// ([`dsig_slab::twist::UmemChainProof`]) from the page's committed root to its next root,
/// under the page key with digest `vk`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TwistPageTurn {
    pub page: BitPrefix,
    pub vk: Digest50,
    pub chain: dsig_slab::twist::UmemChainProof,
}

// Agent RAM contents are private: the chain a page moves along is a hiding proof. So is the
// membrane fill a resume action carries (the agent's hidden budget and policy cells).
const _: () = dsig_slab::zk::assert_hiding::<dsig_slab::twist::UmemChainProof>();
const _: () = dsig_slab::zk::assert_hiding::<MembraneFillProof>();

impl TwistPageTurn {
    /// The `(first root, last root)` the chain claims, before verification.
    pub fn boundary(&self) -> Option<dsig_twist::UmemBoundary> {
        Some(dsig_twist::UmemBoundary { init_root: *self.chain.roots.first()?, final_root: *self.chain.roots.last()? })
    }

    /// What an owner tags to have the turn applied: the page, the key, and both roots.
    pub fn digest(&self) -> Digest50 {
        let (init, fin) = self.boundary().map_or((Vec::new(), Vec::new()), |b| (b.init_root.to_bytes(), b.final_root.to_bytes()));
        let bits: Vec<u8> = self.page.bits().iter().map(|&b| b as u8).collect();
        digest50(b"bushel.agent.twist.turn.v1", &[&bits, &self.vk, &init, &fin, &(self.chain.turns.len() as u64).to_le_bytes()])
    }
}


/// `tree` (at `here`) with every subtree that no prefix in `open` passes through or lies under
/// blinded to its root.
fn frame_to(tree: &PrefixRadixUmem, open: &[BitPrefix], here: &mut Vec<bool>) -> PrefixRadixUmem {
    let on_path = open.iter().any(|p| {
        let n = here.len().min(p.len());
        p.bits()[..n] == here[..n]
    });
    match tree {
        _ if !on_path => PrefixRadixUmem::BlindSibling(tree.root()),
        PrefixRadixUmem::Branch { left, right, .. } => {
            here.push(false);
            let l = frame_to(left, open, here);
            here.pop();
            here.push(true);
            let r = frame_to(right, open, here);
            here.pop();
            PrefixRadixUmem::branch(l, r)
        }
        _ => tree.clone(),
    }
}

// ---------------------------------------------------------------------------------------------
// Tool-call specs and evidence
// ---------------------------------------------------------------------------------------------

/// The terms of a notarized HTTPS call: who notarizes, which server, when, which request, and
/// where in the response body the result is read.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HttpsToolSpec {
    pub proxy_key_hash: Digest50,
    pub sni_hostname: Vec<u8>,
    pub min_timestamp: u64,
    pub max_timestamp: u64,
    /// The commitment of the request the agent sent. The result answers this request only.
    pub request_commitment: [u8; 32],
    pub record_seq: Option<u64>,
    /// Offset in the response body of the attested slice (the tool's result).
    pub response_slice_offset: u64,
    /// The longest result the agent takes.
    pub max_result_len: u32,
    pub profile: BinZkProfile,
}

impl HttpsToolSpec {
    /// The oracle caveat these terms and a claimed result make.
    fn caveat(&self, attested_slice: &[u8]) -> ZkTlsOracleCaveat {
        ZkTlsOracleCaveat {
            notary: 0,
            caveat_id: 0,
            proxy_key_hash: self.proxy_key_hash,
            sni_hostname: self.sni_hostname.clone(),
            min_timestamp: self.min_timestamp,
            max_timestamp: self.max_timestamp,
            expected_request_commitment: Some(self.request_commitment),
            expected_record_seq: self.record_seq,
            request_slice_offset: None,
            request_attested_slice: None,
            slice_offset: self.response_slice_offset,
            attested_slice: attested_slice.to_vec(),
            profile: self.profile,
        }
    }

    fn bytes(&self) -> Vec<u8> {
        let seq = self
            .record_seq
            .map_or(vec![0u8], |s| [&[1u8][..], &s.to_le_bytes()].concat());
        [
            &self.proxy_key_hash[..],
            &(self.sni_hostname.len() as u64).to_le_bytes(),
            &self.sni_hostname,
            &words_bytes(&[self.min_timestamp, self.max_timestamp]),
            &self.request_commitment,
            &seq,
            &self.response_slice_offset.to_le_bytes(),
            &self.max_result_len.to_le_bytes(),
            &[match self.profile {
                BinZkProfile::Everyday80 => 0u8,
                BinZkProfile::Standard128 => 1,
                BinZkProfile::Qrom148 => 2,
            }],
        ]
        .concat()
    }
}

/// The terms of a pqtlsn-notarized HTTPS JSON call: the seats (their ML-DSA-87 key digests in seat
/// order), the key-exchange groups admitted, the server name and the roots its chain must reach, the
/// freshness window, the request's method and target and its whole JSON body when given (without
/// one the request has no body), the JSON path the result is read at, and the longest result
/// taken. The evidence is the receipt itself ([`PqTlsnOracleTranscript`]), of a session whose
/// statement's `context` is [`pqtlsn_tool_context`] of the form's digest: the session was made
/// for this form, and fills no other. The result is read from the response the receipt
/// discloses, a disclosure the witnessed-call proof replaces.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PqTlsnHttpsToolSpec {
    pub seat_pins: Vec<[u8; 32]>,
    pub allowed_groups: Vec<u16>,
    pub sni_hostname: Vec<u8>,
    /// DER trust anchors the server's certificate chain must validate to.
    pub trust_anchors: Vec<Vec<u8>>,
    pub min_timestamp: u64,
    pub max_timestamp: u64,
    /// [`panzk_zktls::request_commitment`] of the exact HTTP/1.1 request method and target.
    pub request_commitment: [u8; 32],
    /// Verifier-chosen JSON body with private, possibly repeated string slots; `None` admits only
    /// a request without a body.
    pub request_template: Option<crate::zktls_oracle::PqTlsnJsonTemplate>,
    /// Structural JSON path into the HTTP `200 OK` response body.
    pub json_path: Vec<CaveatJsonSegment>,
    /// Whether pqtlsn's authenticated engine is required.
    pub require_peek_resistant: bool,
    /// Maximum byte length of the extracted JSON value.
    pub max_result_len: u32,
}

impl PqTlsnHttpsToolSpec {
    fn caveat(&self, expected_value: &[u8]) -> PqTlsnOracleCaveat {
        PqTlsnOracleCaveat {
            notary: 0,
            caveat_id: 0,
            seat_pins: self.seat_pins.clone(),
            allowed_groups: self.allowed_groups.clone(),
            sni_hostname: self.sni_hostname.clone(),
            trust_anchors: self.trust_anchors.clone(),
            min_timestamp: self.min_timestamp,
            max_timestamp: self.max_timestamp,
            expected_request_commitment: Some(self.request_commitment),
            request_body_reveal: None,
            request_template: self.request_template.clone(),
            json_path: self.json_path.clone(),
            expected_value: expected_value.to_vec(),
            require_peek_resistant: self.require_peek_resistant,
        }
    }

    /// The canonical bytes of these terms: the seat pins' digest
    /// ([`panzk_zktls::pqtlsn_receipt::seat_pins_digest`]), then every other term in order.
    fn bytes(&self) -> Vec<u8> {
        let mut path = Vec::new();
        for seg in &self.json_path {
            match seg {
                CaveatJsonSegment::Key(k) => {
                    path.push(0);
                    path.extend_from_slice(&(k.len() as u64).to_le_bytes());
                    path.extend_from_slice(k);
                }
                CaveatJsonSegment::Index(i) => {
                    path.push(1);
                    path.extend_from_slice(&i.to_le_bytes());
                }
            }
        }
        let groups: Vec<u8> = self.allowed_groups.iter().flat_map(|g| g.to_le_bytes()).collect();
        let mut out = [
            &panzk_zktls::pqtlsn_receipt::seat_pins_digest(&self.seat_pins)[..],
            &(self.allowed_groups.len() as u64).to_le_bytes(),
            &groups,
            &(self.sni_hostname.len() as u64).to_le_bytes(),
            &self.sni_hostname,
            &crate::zktls_oracle::anchors_bytes(&self.trust_anchors),
            &words_bytes(&[self.min_timestamp, self.max_timestamp]),
            &self.request_commitment,
            &(path.len() as u64).to_le_bytes(),
            &path,
            &[u8::from(self.require_peek_resistant)],
            &self.max_result_len.to_le_bytes(),
        ]
        .concat();
        if let Some(t) = &self.request_template {
            out.extend_from_slice(&t.bytes());
        }
        out
    }
}

/// The `context` a pqtlsn session made for the form with digest `form` carries in its signed
/// statement: the first 32 bytes of `digest50("bushel.agent.tool.pqtlsn.context.v1", form)`.
/// The agent's host sets it as the session's context before the session runs
/// (`pqtlsn_mpc::session::Config::context`).
pub fn pqtlsn_tool_context(form: &Digest50) -> [u8; 32] {
    let d = digest50(b"bushel.agent.tool.pqtlsn.context.v1", &[form]);
    let mut out = [0u8; 32];
    out.copy_from_slice(&d[..32]);
    out
}

/// What a tool call must prove to fill its form.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ToolCallSpec {
    /// Exact signed three-hop action and independently trusted verifier inputs.
    CallTree(Box<CallTreeSpec>),
    /// `outputs = kernel(args)` for a registered region kernel on public word arguments.
    Kernel {
        kernel: KernelDigest,
        args: Vec<u64>,
    },
    /// `steps` SGD steps of a registered chain kernel on the examples with digest `examples`,
    /// from the weights with digest `initial_weights` when given (the receipt then reveals its
    /// first weights) and from weights of the prover's choice otherwise.
    ChainedLearning {
        kernel: KernelDigest,
        examples: [u8; 32],
        steps: u64,
        initial_weights: Option<[u8; 32]>,
    },
    /// A slice of the response to one notarized HTTPS request.
    NotarizedHttps(HttpsToolSpec),
    /// The JSON value at a path in the response to one pqtlsn-notarized HTTPS call.
    PqTlsnHttps(PqTlsnHttpsToolSpec),
    /// The stream receipt numbered `seq` on `channel` for model `model_id` and the query with
    /// root `query_root`, signed by the `ML-DSA-44` key with hash `mldsa44_pk_hash`.
    ModelReceipt {
        channel: [u8; 32],
        model_id: u64,
        seq: u64,
        query_root: [u8; 32],
        mldsa44_pk_hash: [u8; 32],
    },
}

impl ToolCallSpec {
    pub fn digest(&self) -> Digest50 {
        match self {
            Self::CallTree(spec) => spec.digest(),
            Self::Kernel { kernel, args } => digest50(
                b"bushel.agent.tool.spec.kernel.v1",
                &[kernel, &words_bytes(args)],
            ),
            Self::ChainedLearning {
                kernel,
                examples,
                steps,
                initial_weights,
            } => {
                let init = initial_weights.map_or(vec![0u8], |d| [&[1u8][..], &d[..]].concat());
                digest50(
                    b"bushel.agent.tool.spec.chain.v1",
                    &[kernel, examples, &steps.to_le_bytes(), &init],
                )
            }
            Self::NotarizedHttps(spec) => {
                digest50(b"bushel.agent.tool.spec.https.v1", &[&spec.bytes()])
            }
            Self::PqTlsnHttps(spec) => {
                digest50(b"bushel.agent.tool.spec.pqtlsn_https.v3", &[&spec.bytes()])
            }
            Self::ModelReceipt {
                channel,
                model_id,
                seq,
                query_root,
                mldsa44_pk_hash,
            } => digest50(
                b"bushel.agent.tool.spec.model.v1",
                &[
                    channel,
                    &words_bytes(&[*model_id, *seq]),
                    query_root,
                    mldsa44_pk_hash,
                ],
            ),
        }
    }
}

/// A tool's answer with its proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ToolEvidence {
    /// Canonical DSIG receipt, including its redacted JSON proof.
    CallTree(Vec<u8>),
    Kernel(Box<HypergraphComputeReceipt>),
    ChainedLearning(Box<ChainedLearningReceipt>),
    NotarizedHttps {
        transcript: Box<ZkTlsTranscript>,
        attested_slice: Vec<u8>,
    },
    PqTlsnHttps {
        transcript: Box<PqTlsnOracleTranscript>,
        json_value: Vec<u8>,
    },
    ModelReceipt {
        body: Box<WorkerStreamReceiptBody>,
        attestation: Box<PqAttestation>,
    },
}

/// The digest of weights a [`ToolCallSpec::ChainedLearning`] pins as `initial_weights`.
pub fn weights_digest(weights: &[dsig_field::Fp]) -> [u8; 32] {
    let bytes: Vec<u8> = weights.iter().flat_map(|w| w.to_bytes()).collect();
    let d = digest50(b"bushel.agent.tool.weights.v1", &[&bytes]);
    let mut out = [0u8; 32];
    out.copy_from_slice(&d[..32]);
    out
}

impl ToolEvidence {
    /// The digest of the result this evidence claims: the value a resume writes to the form's
    /// cell. It is the tool's result only once [`verify_tool_evidence`] accepted the evidence.
    pub fn output_digest(&self) -> Digest50 {
        match self {
            Self::CallTree(bytes) => digest50(b"bushel.agent.tool.out.calltree.v1", &[bytes]),
            Self::Kernel(r) => {
                let words: Vec<u64> = r
                    .outputs
                    .iter()
                    .map(|v| match v {
                        Val::W(w) => *w,
                        Val::F(f) => f.value(),
                    })
                    .collect();
                digest50(
                    b"bushel.agent.tool.out.kernel.v1",
                    &[&r.kernel, &words_bytes(&words)],
                )
            }
            Self::ChainedLearning(r) => {
                let after = r.weights_after().map(|c| c.to_bytes()).unwrap_or_default();
                let losses: Vec<u8> = r.losses().iter().flat_map(|l| l.to_bytes()).collect();
                digest50(
                    b"bushel.agent.tool.out.chain.v1",
                    &[&r.kernel, &after, &losses],
                )
            }
            Self::NotarizedHttps { attested_slice, .. } => {
                digest50(b"bushel.agent.tool.out.https.v1", &[attested_slice])
            }
            Self::PqTlsnHttps { json_value, .. } => {
                digest50(b"bushel.agent.tool.out.pqtlsn_https.v1", &[json_value])
            }
            Self::ModelReceipt { body, .. } => digest50(
                b"bushel.agent.tool.out.model.v1",
                &[&body.y_root, &body.b_star_root, &body.fee.to_le_bytes()],
            ),
        }
    }
}

/// The kernels a verifier accepts tool calls for, by digest.
#[derive(Clone, Debug, Default)]
pub struct ToolKernels {
    regions: BTreeMap<KernelDigest, RegionKernel>,
    chains: BTreeMap<KernelDigest, ChainKernel>,
}

impl ToolKernels {
    pub fn new() -> Self {
        Self::default()
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.regions.is_empty() && self.chains.is_empty()
    }

    pub fn register_region(&mut self, kernel: RegionKernel) -> KernelDigest {
        let d = kernel.digest();
        self.regions.insert(d, kernel);
        d
    }

    pub fn register_chain(&mut self, kernel: ChainKernel) -> KernelDigest {
        let d = kernel.digest();
        self.chains.insert(d, kernel);
        d
    }

    pub fn region(&self, digest: &KernelDigest) -> Option<&RegionKernel> {
        self.regions.get(digest)
    }

    pub fn chain(&self, digest: &KernelDigest) -> Option<&ChainKernel> {
        self.chains.get(digest)
    }
}

/// Accept iff `evidence` proves `spec` for the call with digest `context`. Returns the digest of
/// the proved result ([`ToolEvidence::output_digest`]).
pub fn verify_tool_evidence(
    spec: &ToolCallSpec,
    evidence: &ToolEvidence,
    context: &Digest50,
    kernels: &ToolKernels,
) -> Result<Digest50, ContinuationError> {
    match (spec, evidence) {
        (ToolCallSpec::CallTree(spec), ToolEvidence::CallTree(bytes)) => spec.verify(bytes, context)?,
        (ToolCallSpec::Kernel { kernel, args }, ToolEvidence::Kernel(receipt)) => {
            let k = kernels
                .region(kernel)
                .ok_or(ContinuationError::UnknownKernel)?;
            if receipt.kernel != *kernel {
                return Err(ContinuationError::SpecMismatch("kernel digest"));
            }
            if receipt.inputs.len() != args.len()
                || receipt
                    .inputs
                    .iter()
                    .zip(args)
                    .any(|(v, a)| *v != Val::W(*a))
            {
                return Err(ContinuationError::SpecMismatch("kernel arguments"));
            }
            verify_compute(k, receipt, context)
                .map_err(|e| ContinuationError::ToolProof(e.to_string()))?;
        }
        (
            ToolCallSpec::ChainedLearning {
                kernel,
                examples,
                steps,
                initial_weights,
            },
            ToolEvidence::ChainedLearning(receipt),
        ) => {
            let k = kernels
                .chain(kernel)
                .ok_or(ContinuationError::UnknownKernel)?;
            if receipt.kernel != *kernel {
                return Err(ContinuationError::SpecMismatch("kernel digest"));
            }
            if receipt.examples.len() as u64 != *steps
                || examples_digest(&receipt.examples) != *examples
            {
                return Err(ContinuationError::SpecMismatch("examples"));
            }
            if let Some(want) = initial_weights {
                match &receipt.proof.initial {
                    Some(w) if weights_digest(w) == *want => {}
                    _ => return Err(ContinuationError::SpecMismatch("initial weights")),
                }
            }
            verify_chained_learning(k, receipt, context)
                .map_err(|e| ContinuationError::ToolProof(e.to_string()))?;
        }
        (
            ToolCallSpec::NotarizedHttps(https),
            ToolEvidence::NotarizedHttps {
                transcript,
                attested_slice,
            },
        ) => {
            if attested_slice.is_empty() || attested_slice.len() > https.max_result_len as usize {
                return Err(ContinuationError::SpecMismatch("result length"));
            }
            https
                .caveat(attested_slice)
                .verify_transcript(transcript)
                .map_err(|e| ContinuationError::ToolProof(format!("{e:?}")))?;
        }
        (
            ToolCallSpec::PqTlsnHttps(https),
            ToolEvidence::PqTlsnHttps {
                transcript,
                json_value,
            },
        ) => {
            if json_value.is_empty() || json_value.len() > https.max_result_len as usize {
                return Err(ContinuationError::SpecMismatch("result length"));
            }
            let verified = https
                .caveat(json_value)
                .verify_transcript_receipt(transcript)
                .map_err(|e| ContinuationError::ToolProof(format!("{e:?}")))?;
            if verified.statement.core.context != pqtlsn_tool_context(context) {
                return Err(ContinuationError::SpecMismatch("pqtlsn session context"));
            }
        }
        (
            ToolCallSpec::ModelReceipt {
                channel,
                model_id,
                seq,
                query_root,
                mldsa44_pk_hash,
            },
            ToolEvidence::ModelReceipt { body, attestation },
        ) => {
            if body.channel != *channel
                || body.model_id != *model_id
                || body.seq != *seq
                || body.query_root != *query_root
            {
                return Err(ContinuationError::SpecMismatch(
                    "channel, model, sequence number or query",
                ));
            }
            if body.mldsa44_pk_hash != *mldsa44_pk_hash
                || attestation.pk_hash(sha256) != *mldsa44_pk_hash
            {
                return Err(ContinuationError::SpecMismatch("worker key"));
            }
            if !attestation.verify(&body.digest(sha256)) {
                return Err(ContinuationError::ToolProof(
                    "the worker's ML-DSA-44 signature".into(),
                ));
            }
        }
        _ => return Err(ContinuationError::SpecMismatch("evidence kind")),
    }
    Ok(evidence.output_digest())
}

// ---------------------------------------------------------------------------------------------
// The pending form and its fill
// ---------------------------------------------------------------------------------------------

/// What a resumed turn may do: use the capability in `cap_slot` of the agent's node for
/// operation `op_bit` on `target`, moving at most `max_spend` of `asset`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ActionBounds {
    pub cap_slot: u32,
    pub target: Target,
    pub op_bit: u32,
    pub asset: BushelId,
    pub max_spend: u64,
}

impl ActionBounds {
    fn bytes(&self) -> Vec<u8> {
        let mut v = words_bytes(&[u64::from(self.cap_slot)]);
        v.extend_from_slice(&self.target.bytes());
        v.extend_from_slice(&words_bytes(&[u64::from(self.op_bit), self.asset, self.max_spend]));
        v
    }
}

/// An agent turn suspended on a tool call.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AgentPendingForm {
    pub owner: PrincipalId,
    pub bushel_id: BushelId,
    pub instance_id: InstanceId,
    /// The boundary the turn stopped at.
    pub pre_boundary: UmemBoundary,
    /// The call's id as the provider issued it (a `tool_use.id`), or the agent's own for a call
    /// no provider named.
    pub tool_use_id: Vec<u8>,
    pub spec: ToolCallSpec,
    /// Where the result's digest is written.
    pub result_cell: UmemCell,
    /// The membrane circuit an action must fill, or `None` for a form that allows no action.
    pub membrane_vk: Option<ResidualCircuitVk>,
    pub hole_predicate: HolePredicate,
    /// What an action may do, or `None` for a form that allows no action.
    pub bounds: Option<ActionBounds>,
    pub expiry_era: Option<u64>,
    /// The digest of the earlier form whose result asked for this call.
    pub parent: Option<Digest50>,
    pub profile: BinZkProfile,
}

impl AgentPendingForm {
    pub fn target(&self) -> Target {
        Target::index(self.bushel_id, self.instance_id)
    }

    /// The commitment of the call: its id and its spec.
    pub fn port_commit(&self) -> Digest50 {
        digest50(
            b"bushel.agent.tool.port.v1",
            &[&self.tool_use_id, &self.spec.digest()],
        )
    }

    /// The commitment of the whole form. It is the message its owner tags to suspend, and the
    /// context of every proof that fills it.
    pub fn digest(&self) -> Digest50 {
        let opt = |d: Option<Digest50>| d.map_or(vec![0u8], |d| [&[1u8][..], &d[..]].concat());
        let expiry = self
            .expiry_era
            .map_or(vec![0u8], |e| [&[1u8][..], &e.to_le_bytes()].concat());
        let bounds = self
            .bounds
            .map_or(vec![0u8], |b| [&[1u8][..], &b.bytes()].concat());
        let proof_kind = [match self.profile {
            BinZkProfile::Everyday80 => 0u8,
            BinZkProfile::Standard128 => 1,
            BinZkProfile::Qrom148 => 2,
        }];
        digest50(
            b"bushel.agent.pending_form.v2",
            &[
                &words_bytes(&[self.owner, self.bushel_id, self.instance_id]),
                &self.pre_boundary.root(),
                &self.port_commit(),
                &self.result_cell.canonical_bytes(),
                &opt(self.membrane_vk.as_ref().map(|vk| vk.vk_digest)),
                &self.hole_predicate.to_bytes(),
                &bounds,
                &expiry,
                &opt(self.parent),
                &proof_kind,
            ],
        )
    }
}

/// What a resumed turn does with its capability: a fill of the form's membrane, and optionally a
/// delegation of an attenuation of the form's capability.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResumeAction {
    pub fill_stmt: MembraneFillStatement,
    pub fill_proof: MembraneFillProof,
    pub cap_handoff: Option<CapHandoff>,
}

/// The fill of an [`AgentPendingForm`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ToolFill {
    pub evidence: ToolEvidence,
    pub action: Option<ResumeAction>,
    /// The owner's tag over [`resume_message`].
    pub resume_tag: Vec<u8>,
}

/// The message an agent tags to resume `form` with `evidence` and `action`.
pub fn resume_message(
    form: &AgentPendingForm,
    evidence: &ToolEvidence,
    action: Option<&ResumeAction>,
) -> Digest50 {
    let act = action.map_or(vec![0u8], |a| {
        let handoff = a.cap_handoff.as_ref().map_or(vec![0u8], |h| {
            [&[1u8][..], &h.digest(form.owner)[..]].concat()
        });
        [&[1u8][..], &a.fill_stmt.to_bytes(), &handoff].concat()
    });
    digest50(
        b"bushel.agent.resume.v1",
        &[&form.digest(), &evidence.output_digest(), &act],
    )
}

/// What an accepted resume does.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResumeOutcome {
    /// The digest of the tool's proved result.
    pub output: Digest50,
    /// The form's boundary with `output` written to its cell.
    pub post_boundary: UmemBoundary,
    /// What the membrane debited (`0` without an action).
    pub debit: u64,
    /// The debit of the form's asset, or nothing.
    pub deltas: Vec<AssetDelta>,
}

/// Evidence authenticated when it was parked, or reverified on restore.
/// A staged host clone shares immutable proof bytes. No cached authority,
/// caller signature, membrane decision or debit crosses a state transition.
#[derive(Clone, Debug)]
pub(crate) struct ParkedAnswer {
    evidence: std::sync::Arc<ToolEvidence>,
    context: Digest50,
    output: Digest50,
}

impl ParkedAnswer {
    pub(crate) fn verify(
        form: &AgentPendingForm,
        evidence: ToolEvidence,
        kernels: &ToolKernels,
    ) -> Result<Self, ContinuationError> {
        let context = form.digest();
        let output = verify_tool_evidence(&form.spec, &evidence, &context, kernels)?;
        Ok(Self { evidence: std::sync::Arc::new(evidence), context, output })
    }

    pub(crate) fn evidence(&self) -> &ToolEvidence {
        &self.evidence
    }

    pub(crate) fn output(&self) -> Digest50 {
        self.output
    }
}

/// Accept iff `fill` resumes `form`: the evidence proves the form's spec for this form, and any
/// action is within the form's membrane, its bounds and the agent's capability in `caps` at era
/// `now_era`. The owner's tags and any capability delegation are the host's to check and apply.
pub fn verify_resume(
    form: &AgentPendingForm,
    fill: &ToolFill,
    kernels: &ToolKernels,
    caps: &CapTable,
    now_era: u64,
) -> Result<ResumeOutcome, ContinuationError> {
    resume_with_parked(form, fill, kernels, caps, now_era, None)
}

pub(crate) fn resume_with_parked(
    form: &AgentPendingForm,
    fill: &ToolFill,
    kernels: &ToolKernels,
    caps: &CapTable,
    now_era: u64,
    parked: Option<&ParkedAnswer>,
) -> Result<ResumeOutcome, ContinuationError> {
    if form.expiry_era.is_some_and(|exp| now_era > exp) {
        return Err(ContinuationError::Expired);
    }
    let context = form.digest();
    let output = match parked {
        Some(p) if p.context != context || p.evidence() != &fill.evidence => {
            return Err(ContinuationError::SpecMismatch("parked tool answer"));
        }
        // Call trees carry their verifier pins in the form. Tools that
        // consult mutable registries still go through their live verifier.
        Some(p) if matches!(form.spec, ToolCallSpec::CallTree(_)) => p.output(),
        _ => verify_tool_evidence(&form.spec, &fill.evidence, &context, kernels)?,
    };
    let post_boundary = form.pre_boundary.write(&form.result_cell, &form.spec, &output)?;
    let Some(action) = &fill.action else {
        return Ok(ResumeOutcome {
            output,
            post_boundary,
            debit: 0,
            deltas: Vec::new(),
        });
    };
    let (Some(vk), Some(bounds)) = (&form.membrane_vk, &form.bounds) else {
        return Err(ContinuationError::Membrane("the form allows no action"));
    };
    let stmt = &action.fill_stmt;
    if stmt.vk_digest != vk.vk_digest {
        return Err(ContinuationError::Membrane(
            "the fill is of another circuit",
        ));
    }
    if stmt.c_membrane != form.pre_boundary.c_membrane {
        return Err(ContinuationError::Membrane(
            "the fill is at another hidden state",
        ));
    }
    verify_membrane_fill(vk, stmt, form.profile, &action.fill_proof)
        .map_err(|_| ContinuationError::Membrane("the fill proof does not verify"))?;
    form.hole_predicate
        .check(stmt, None)
        .map_err(|e| ContinuationError::HoleRejected(format!("{e:?}")))?;
    let Some(&debit) = stmt.outputs.get(1) else {
        return Err(ContinuationError::Membrane(
            "the membrane computes no debit",
        ));
    };
    if let ToolCallSpec::CallTree(spec) = &form.spec {
        if form.hole_predicate.require_accept_word != 1 {
            return Err(ContinuationError::SpecMismatch("calltree membrane acceptance"));
        }
        spec.check_charge(debit)?;
    }
    if debit > bounds.max_spend {
        return Err(ContinuationError::HoleRejected(format!(
            "debit {debit} exceeds the form's limit {}",
            bounds.max_spend
        )));
    }
    let grant = caps
        .invoke_via_slot(form.owner, bounds.cap_slot, bounds.target, bounds.op_bit)
        .map_err(ContinuationError::Capability)?;
    // The committed boundary has one cumulative meter. Switching grant
    // slots must not reset it. Independent budgets require distinct agents.
    // The meter is `dregg_authmesh::Meter` (`chargeFits64`): the debit, which
    // a membrane may compute as zero, must keep the cumulative total inside
    // the capability's slice.
    if !dregg_authmesh::Meter::at(post_boundary.spent).charge(grant, debit) {
        return Err(ContinuationError::CapabilityBound(
            "the agent's cumulative debit exceeds the capability's slice",
        ));
    }
    let post_boundary = post_boundary.debited(debit)?;
    if !grant.live(now_era) {
        return Err(ContinuationError::CapabilityBound(
            "the capability has expired",
        ));
    }
    if !grant.caveats.is_empty() {
        return Err(ContinuationError::CapabilityBound(
            "the capability waits on a caveat",
        ));
    }
    if action
        .cap_handoff
        .as_ref()
        .is_some_and(|h| h.cap_slot != bounds.cap_slot)
    {
        return Err(ContinuationError::CapabilityBound(
            "the delegation is of another slot than the form's",
        ));
    }
    let deltas = if debit == 0 {
        Vec::new()
    } else {
        vec![AssetDelta {
            asset: bounds.asset,
            delta: 0u64.wrapping_sub(debit),
        }]
    };
    Ok(ResumeOutcome {
        output,
        post_boundary,
        debit,
        deltas,
    })
}

// ---------------------------------------------------------------------------------------------
// Call trees
// ---------------------------------------------------------------------------------------------

/// One call of a tree: its form and the fill that resumed it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ToolCallHop {
    pub form: AgentPendingForm,
    pub fill: ToolFill,
}

impl ToolCallHop {
    /// The boundary this hop's resume produces, as its evidence and its action claim it.
    pub fn post_boundary(&self) -> Result<UmemBoundary, ContinuationError> {
        let written =
            self.form.pre_boundary.write(&self.form.result_cell, &self.form.spec, &self.fill.evidence.output_digest())?;
        let debit = self.fill.action.as_ref().and_then(|a| a.fill_stmt.outputs.get(1).copied()).unwrap_or(0);
        written.debited(debit)
    }

    pub fn digest(&self) -> Digest50 {
        let post = self.post_boundary().map_or(vec![0u8], |b| [&[1u8][..], &b.root()[..]].concat());
        digest50(
            b"bushel.agent.tool.hop.v2",
            &[&resume_message(&self.form, &self.fill.evidence, self.fill.action.as_ref()), &post],
        )
    }
}

/// The calls one agent made, in the order they resumed, under one root.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ToolCallTree {
    pub hops: Vec<ToolCallHop>,
    /// [`tool_call_tree_root`] of `hops`: it commits their number and every one of them.
    pub root: Digest50,
}

/// The root of a list of hops.
pub fn tool_call_tree_root(hops: &[ToolCallHop]) -> Digest50 {
    let digests: Vec<Digest50> = hops.iter().map(ToolCallHop::digest).collect();
    let mut parts: Vec<&[u8]> = Vec::with_capacity(hops.len() + 1);
    let n = (hops.len() as u64).to_le_bytes();
    parts.push(&n);
    for d in &digests {
        parts.push(d);
    }
    digest50(b"bushel.agent.tool.tree.v1", &parts)
}

fn check_tree_shape(hops: &[ToolCallHop]) -> Result<(), ContinuationError> {
    let Some(first) = hops.first() else {
        return Err(ContinuationError::Tree("no hops"));
    };
    if hops.len() > MAX_BATCH_HALF_TURNS {
        return Err(ContinuationError::Tree(
            "more hops than a batch envelope holds",
        ));
    }
    if first.form.parent.is_some() {
        return Err(ContinuationError::Tree("the first hop has a parent"));
    }
    let mut seen: Vec<Digest50> = Vec::with_capacity(hops.len());
    let mut boundary = first.form.pre_boundary.root();
    for hop in hops {
        if hop.form.owner != first.form.owner || hop.form.target() != first.form.target() {
            return Err(ContinuationError::Tree("hops of more than one agent"));
        }
        if hop.form.pre_boundary.root() != boundary {
            return Err(ContinuationError::Tree(
                "a hop does not start at the boundary the hop before it produced",
            ));
        }
        if hop.form.parent.is_some_and(|p| !seen.contains(&p)) {
            return Err(ContinuationError::Tree("a parent is not an earlier hop"));
        }
        let d = hop.form.digest();
        if seen.contains(&d) {
            return Err(ContinuationError::Tree("a hop appears twice"));
        }
        seen.push(d);
        boundary = hop.post_boundary()?.root();
    }
    Ok(())
}

/// The tree of `hops`: one agent's calls, each starting at the root of the boundary the one
/// before it produced (in any view of it) and naming no parent but an earlier hop.
pub fn assemble_tool_call_tree(hops: Vec<ToolCallHop>) -> Result<ToolCallTree, ContinuationError> {
    check_tree_shape(&hops)?;
    let root = tool_call_tree_root(&hops);
    Ok(ToolCallTree { hops, root })
}

/// One intermediate boundary of a tree: produced by hop `producer`, consumed by hop
/// `producer + 1`, so a batch cut removes it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BoundaryLink {
    pub producer: usize,
    pub commitment: Digest50,
}

/// What an accepted tree does, with its intermediate boundaries cut.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TreeOutcome {
    /// The root of the boundary the first hop consumed.
    pub nullifier: Digest50,
    /// The root of the boundary the last hop produced.
    pub commitment: Digest50,
    /// The cut boundaries, in order.
    pub links: Vec<BoundaryLink>,
    pub final_boundary: UmemBoundary,
    /// Every hop's debit, in order.
    pub deltas: Vec<AssetDelta>,
}

impl ToolCallTree {
    /// The boundary root each hop consumes.
    pub fn nfs(&self) -> Vec<Digest50> {
        self.hops
            .iter()
            .map(|h| h.form.pre_boundary.root())
            .collect()
    }

    /// The boundary root each hop produces (`None` for a hop whose result cell cannot take it).
    pub fn cms(&self) -> Vec<Option<Digest50>> {
        self.hops.iter().map(|h| h.post_boundary().ok().map(|b| b.root())).collect()
    }
}

/// Accept iff `tree` commits exactly its hops, they are one chain on one agent, and every hop's
/// fill resumes its form ([`verify_resume`]) against `caps` at `now_era`. A tree with a capability
/// delegation in a hop is checked hop by hop by the host instead, which applies each delegation
/// before the next hop.
pub fn verify_tool_call_tree(
    tree: &ToolCallTree,
    kernels: &ToolKernels,
    caps: &CapTable,
    now_era: u64,
) -> Result<TreeOutcome, ContinuationError> {
    check_tree_shape(&tree.hops)?;
    if tool_call_tree_root(&tree.hops) != tree.root {
        return Err(ContinuationError::Tree(
            "the root does not commit these hops",
        ));
    }
    // This verifier holds one immutable capability table. A delegation changes
    // what later hops can invoke, so the host must stage the whole tree.
    if tree.hops.iter().any(|hop| {
        hop.fill.action.as_ref().is_some_and(|action| action.cap_handoff.is_some())
    }) {
        return Err(ContinuationError::Tree("capability handoff requires host"));
    }
    let mut deltas = Vec::new();
    let mut links = Vec::with_capacity(tree.hops.len().saturating_sub(1));
    let mut boundary = tree.hops[0].form.pre_boundary.clone();
    for (i, hop) in tree.hops.iter().enumerate() {
        let out = verify_resume(&hop.form, &hop.fill, kernels, caps, now_era)?;
        boundary = out.post_boundary;
        deltas.extend(out.deltas);
        if i + 1 < tree.hops.len() {
            links.push(BoundaryLink {
                producer: i,
                commitment: boundary.root(),
            });
        }
    }
    Ok(TreeOutcome {
        nullifier: tree.hops[0].form.pre_boundary.root(),
        commitment: boundary.root(),
        links,
        final_boundary: boundary,
        deltas,
    })
}

#[cfg(test)]
mod tests {
    include!("agent_continuation/live_tests.rs");
    use super::*;
    use crate::bushel_host::{
        AnchorView, AuthGrant, BushelHost, CallAuthority, CallEvidence, FloorChecker, GrantScope,
        HostError, HostOp, META_BUSHEL_ID, MacKeyring, MetaState, OrderingDomain, SignedCall,
        agent_open_message, agent_twist_message, table_digest, tool_call_tree_message,
    };
    use crate::residual_membrane::{
        CapturedMembrane, canonical_vault_caveat_spec, capture_membrane,
        prove_membrane_fill,
    };
    use dreggference_wire::pq_receipt::MldsaJobKind;
    use dsig_field::Fp;
    use dsig_field::rng::XofRng;
    use dsig_hypergraph::chained_training::{Example, Reveal};
    use dsig_hypergraph::kernel_receipt::{pinned, prove_chained_learning, prove_compute};

    #[derive(Clone, Copy)]
    struct AcceptFloor;
    impl FloorChecker for AcceptFloor {
        fn check(&self, _vk: &Digest50, floor: &Digest50, cert: &[u8]) -> bool {
            cert == floor
        }
    }

    type Host = BushelHost<MacKeyring, AcceptFloor>;

    const ADMIN: PrincipalId = 1;
    const AGENT: PrincipalId = 101;
    const TREASURY: PrincipalId = 202;
    const AGENT_BUSHEL: BushelId = 9;
    const PAY_TARGET: Target = Target::index(7, 1);
    const SPEND_BIT: u32 = 0;
    const ASSET: BushelId = 0xA55E_0001;
    const GRANT_CAP: u64 = 500;
    const PROFILE: BinZkProfile = BinZkProfile::Everyday80;
    /// The result cell of every form here: region `[1, 0, 1]` of the genesis store.
    fn result_cell() -> UmemCell {
        BitPrefix::from_bits([true, false, true])
    }
    /// In-regime inputs of the pinned Catena kernel and its outputs on them.
    const KERNEL_ARGS: [u64; 18] = [
        7, 3, 5, 77, 210, 220, 17, 29, 31, 41, 2, 3, 11, 13, 19, 23, 128, 64,
    ];
    const KERNEL_OUT: [u64; 4] = [1, 1, 0, 15];

    /// The agent's membrane: a hidden budget of 1000 at tier 2. A request of `amount` debits
    /// `3 * amount`, accepted while the debit is below `1000 - 50`.
    fn membrane(budget: u64) -> CapturedMembrane {
        let (tables, spec) = canonical_vault_caveat_spec();
        capture_membrane(&tables, &spec, &[0, 0x3, 100], &[budget, 2], [1, 7, 8, 9]).unwrap()
    }

    fn agent_grant() -> AuthGrant {
        AuthGrant {
            root: TREASURY,
            holder: AGENT,
            scope: GrantScope::on(PAY_TARGET),
            ops_mask: 1 << SPEND_BIT,
            offset: 0,
            cap: GRANT_CAP,
            expiry_era: u64::MAX,
            caveats: Vec::new(),
        }
    }

    fn caps() -> CapTable {
        CapTable::genesis(&[(AGENT, 0, agent_grant())]).unwrap()
    }

    fn keyring() -> MacKeyring {
        let mut k = MacKeyring::new();
        for p in [ADMIN, AGENT, TREASURY] {
            k.enroll(p, [p as u8; 32]);
        }
        k
    }

    fn tag(k: &MacKeyring, host: &Host, who: PrincipalId, message: &Digest50) -> Vec<u8> {
        k.tag(who, &host.signing_message(message)).unwrap()
    }

    fn bare_host(k: &MacKeyring) -> (Host, MetaState) {
        let meta = MetaState {
            vk: table_digest(&[]),
            floor_spec: [3u8; 50],
            controller: ADMIN,
            default_domain: Some(OrderingDomain::LocalPeer),
            min_conservation_grade: crate::bushel_host::CertGrade::ImmediateZk,
            transfer_hook: None,
            method_table: Vec::new(),
            layout: [1u8; 50],
            layout_epoch: 0,
            ratchet_min_drop: None,
            current_measure: 0,
        };
        let mut host = BushelHost::new(
            k.clone(),
            AcceptFloor,
            meta.clone(),
            AnchorView {
                root_era: 1,
                now_era: 1,
            },
        )
        .with_zk_profile(PROFILE);
        assert!(host.bind_pay_vaults(*host.host_id()));
        (host, meta)
    }

    /// A host with the agent's bushel registered, the agent's capability in slot 0, both pinned
    /// kernels registered, and the agent's instance open at the genesis boundary over `cap`.
    fn world(cap: &CapturedMembrane) -> (Host, MacKeyring, UmemBoundary) {
        let k = keyring();
        let (mut host, meta) = bare_host(&k);
        let mut reg = SignedCall {
            caller: ADMIN,
            root: ADMIN,
            authority: CallAuthority::Chain(Vec::new()),
            evidence: CallEvidence::default(),
            bushel_id: META_BUSHEL_ID,
            instance_id: AGENT_BUSHEL,
            seq: 0,
            op: HostOp::Register {
                genesis: meta,
                cert: vec![3u8; 50],
            },
            tag: Vec::new(),
        };
        reg.tag = k.tag(ADMIN, &host.signing_message(&reg.message())).unwrap();
        assert!(host.register_bushel(&reg).unwrap().accepted().is_some());
        assert!(host.install_cap_genesis(caps()));
        host.register_region_kernel(pinned::catena_group_delta().unwrap());
        host.register_chain_kernel(pinned::lora_memory().unwrap());
        let genesis = UmemBoundary::genesis(cap.c_membrane);
        let open = tag(
            &k,
            &host,
            AGENT,
            &agent_open_message(AGENT, AGENT_BUSHEL, 1, &genesis),
        );
        host.open_agent_instance(AGENT, AGENT_BUSHEL, 1, genesis.clone(), &open)
            .unwrap();
        (host, k, genesis)
    }

    fn kernels() -> ToolKernels {
        let mut ks = ToolKernels::new();
        ks.register_region(pinned::catena_group_delta().unwrap());
        ks.register_chain(pinned::lora_memory().unwrap());
        ks
    }

    fn bounds(max_spend: u64) -> ActionBounds {
        ActionBounds {
            cap_slot: 0,
            target: PAY_TARGET,
            op_bit: SPEND_BIT,
            asset: ASSET,
            max_spend,
        }
    }

    /// A form of the agent at `pre` for `spec`, allowing an action within `bounds` when given.
    fn form(
        pre: UmemBoundary,
        spec: ToolCallSpec,
        id: &[u8],
        action: Option<(&CapturedMembrane, ActionBounds)>,
    ) -> AgentPendingForm {
        AgentPendingForm {
            owner: AGENT,
            bushel_id: AGENT_BUSHEL,
            instance_id: 1,
            pre_boundary: pre,
            tool_use_id: id.to_vec(),
            spec,
            result_cell: result_cell(),
            membrane_vk: action.map(|(cap, _)| cap.vk_residual.clone()),
            hole_predicate: HolePredicate {
                require_accept_word: 1,
                max_secondary_output: None,
                port_amount_hole_idx: None,
            },
            bounds: action.map(|(_, b)| b),
            expiry_era: Some(5),
            parent: None,
            profile: PROFILE,
        }
    }

    fn kernel_spec() -> ToolCallSpec {
        ToolCallSpec::Kernel {
            kernel: pinned::catena_group_delta().unwrap().digest(),
            args: KERNEL_ARGS.to_vec(),
        }
    }

    /// `POST /v1/quote` to `api.oracle.example` with the `Authorization` value and the body's
    /// `side` value private, answered `200 OK` with
    /// `{"account":"private-user@oracle.example","quote":{"mint":"SOL","price_e6":187420000}}`,
    /// notarized for the form of [`quote_spec`] (pqtlsn's `workshop_fixtures <dir> agent-quote`):
    /// a two-party session of the authenticated engine whose seat key and test root come from
    /// fixed seeds, so its pin and root are the same in every regeneration, and whose statement's
    /// `context` is `agent-quote.context.hex`. `SATS_0` and `CATS_0` disclosed.
    const AGENT_QUOTE: &[u8] = include_bytes!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../panzk-zktls/tests/fixtures/pqtlsn/agent-quote.pqtlsn"
    ));
    const AGENT_QUOTE_PINS: &str = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../panzk-zktls/tests/fixtures/pqtlsn/agent-quote.pins.hex"
    ));
    const AGENT_QUOTE_ROOT: &[u8] = include_bytes!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../panzk-zktls/tests/fixtures/pqtlsn/agent-quote.root.der"
    ));
    /// [`pqtlsn_tool_context`] of the digest of the quote form, in hex: the context the fixture's
    /// session was made under (the generator reads it from this file).
    const AGENT_QUOTE_CONTEXT: &str = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../panzk-zktls/tests/fixtures/pqtlsn/agent-quote.context.hex"
    ));

    /// The terms of the agent's quote call, chosen before the call: the seat and root the
    /// fixture's session used, `X25519MLKEM768`, December 2026 through November 2027, the quote
    /// request with its `side` value a private slot, and the result at `quote.price_e6`.
    fn quote_spec() -> PqTlsnHttpsToolSpec {
        use crate::zktls_oracle::tests::pqtlsn::{pins, quote_template};
        PqTlsnHttpsToolSpec {
            seat_pins: pins(AGENT_QUOTE_PINS),
            allowed_groups: vec![0x11EC],
            sni_hostname: b"api.oracle.example".to_vec(),
            trust_anchors: vec![AGENT_QUOTE_ROOT.to_vec()],
            min_timestamp: 1_796_083_200,
            max_timestamp: 1_827_619_200,
            request_commitment: panzk_zktls::request_commitment(b"POST /v1/quote"),
            request_template: Some(quote_template()),
            json_path: vec![
                CaveatJsonSegment::Key(b"quote".to_vec()),
                CaveatJsonSegment::Key(b"price_e6".to_vec()),
            ],
            require_peek_resistant: true,
            max_result_len: 32,
        }
    }

    #[test]
    fn pqtlsn_template_survives_suspension_and_evidence_delivery() {
        let quote = |json_value: &[u8]| ToolEvidence::PqTlsnHttps {
            transcript: Box::new(PqTlsnOracleTranscript { receipt: AGENT_QUOTE.to_vec() }),
            json_value: json_value.to_vec(),
        };
        let (form_bytes, evidence_bytes, expected) = {
            let spec = ToolCallSpec::PqTlsnHttps(quote_spec());
            let pending = form(UmemBoundary::genesis([3; 50]), spec, b"private-quote", None);
            let evidence = quote(b"187420000");
            (pending.to_wire_bytes().unwrap(), evidence.to_wire_bytes().unwrap(), pending.digest())
        };
        let mut pending = AgentPendingForm::from_wire_bytes(&form_bytes).unwrap();
        assert_eq!(pending.digest(), expected);
        let context: String = pqtlsn_tool_context(&expected).iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(context, AGENT_QUOTE_CONTEXT.trim(), "agent-quote.context.hex names the quote form");
        let fill = ToolFill {
            evidence: ToolEvidence::from_wire_bytes(&evidence_bytes).unwrap(),
            action: None,
            resume_tag: Vec::new(), // The host authenticates the owner separately.
        };
        let kernels = ToolKernels::new();
        let outcome = verify_resume(&pending, &fill, &kernels, &caps(), 2).unwrap();
        assert_eq!(outcome.output, fill.evidence.output_digest());
        assert_eq!(outcome.debit, 0);
        assert_ne!(outcome.post_boundary.root(), pending.pre_boundary.root());
        eprintln!("PQ template form={} evidence={}", form_bytes.len(), evidence_bytes.len());

        // Another call of the same agent on the same terms: the session was not made for it.
        let another = form(UmemBoundary::genesis([3; 50]), pending.spec.clone(), b"another-quote", None);
        assert_eq!(
            verify_resume(&another, &fill, &kernels, &caps(), 2),
            Err(ContinuationError::SpecMismatch("pqtlsn session context"))
        );
        // Under this form's context, the receipt states neither another body nor another value.
        let ToolCallSpec::PqTlsnHttps(spec) = pending.spec.clone() else { unreachable!() };
        let mut other_body = spec.clone();
        other_body.request_template.as_mut().unwrap().body[9] = b'X';
        let refused = |spec: PqTlsnHttpsToolSpec, evidence: &ToolEvidence| {
            matches!(
                verify_tool_evidence(&ToolCallSpec::PqTlsnHttps(spec), evidence, &expected, &kernels),
                Err(ContinuationError::ToolProof(_))
            )
        };
        assert!(refused(other_body, &fill.evidence));
        assert!(refused(spec.clone(), &quote(b"987420000")));
        // Terms without the template admit only a request without a body.
        let bare = PqTlsnHttpsToolSpec { request_template: None, ..spec };
        assert!(refused(bare, &fill.evidence));

        // The suspended form without its template is another form, and this session is not its.
        let ToolCallSpec::PqTlsnHttps(ref mut https) = pending.spec else { unreachable!() };
        assert!(https.request_template.take().is_some());
        assert_ne!(pending.digest(), expected);
        assert!(verify_resume(&pending, &fill, &kernels, &caps(), 2).is_err());
    }

    /// The Catena kernel run on [`KERNEL_ARGS`] and proved for `form`.
    fn kernel_evidence(form: &AgentPendingForm, seed: u8) -> ToolEvidence {
        let kernel = pinned::catena_group_delta().unwrap();
        let ins: Vec<Val> = KERNEL_ARGS.iter().map(|w| Val::W(*w)).collect();
        let receipt = prove_compute(
            &kernel,
            &ins,
            &form.digest(),
            &mut XofRng::from_seed([seed; 32]),
        )
        .unwrap();
        assert_eq!(receipt.outputs, KERNEL_OUT.map(Val::W).to_vec());
        ToolEvidence::Kernel(Box::new(receipt))
    }

    /// A fill of `cap`'s membrane asking for `amount`.
    fn action(cap: &CapturedMembrane, amount: u64, seed: u8) -> ResumeAction {
        let (fill_stmt, fill_proof) =
            prove_membrane_fill(cap, &[amount, 0, 0], PROFILE, [seed; 32]).unwrap();
        ResumeAction {
            fill_stmt,
            fill_proof,
            cap_handoff: None,
        }
    }

    /// `fill` with no owner tag: what [`verify_resume`] reads.
    fn untagged(evidence: ToolEvidence, action: Option<ResumeAction>) -> ToolFill {
        ToolFill {
            evidence,
            action,
            resume_tag: Vec::new(),
        }
    }

    fn tagged(
        k: &MacKeyring,
        host: &Host,
        form: &AgentPendingForm,
        evidence: ToolEvidence,
        action: Option<ResumeAction>,
    ) -> ToolFill {
        let resume_tag = tag(
            k,
            host,
            AGENT,
            &resume_message(form, &evidence, action.as_ref()),
        );
        ToolFill {
            evidence,
            action,
            resume_tag,
        }
    }

    fn what(r: Result<impl core::fmt::Debug, HostError>) -> &'static str {
        match r {
            Err(HostError::PeerDisagrees { what }) => what,
            other => panic!("expected a refusal, got {other:?}"),
        }
    }

    #[test]
    fn a_proved_catena_kernel_resumes_the_suspended_turn_within_the_membrane_and_the_capability() {
        let cap = membrane(1000);
        let (mut host, k, genesis) = world(&cap);
        let f = form(
            genesis.clone(),
            kernel_spec(),
            b"toolu_01A9",
            Some((&cap, bounds(200))),
        );
        let digest = host
            .suspend_agent_turn(&f, &tag(&k, &host, AGENT, &f.digest()))
            .unwrap();
        assert_eq!(digest, f.digest());
        assert_eq!(host.agent_pending(AGENT_BUSHEL, 1), Some(&f));
        let log_len = host.log().len();
        let evidence = kernel_evidence(&f, 1);

        // Re-registering the exact same pending hole is refused, while a distinct concurrent hole
        // can coexist in the non-blocking PendingHoleMap without head-of-line blocking.
        assert_eq!(
            what(host.suspend_agent_turn(&f, &tag(&k, &host, AGENT, &f.digest()))),
            "pending hole already registered"
        );
        let other = form(genesis.clone(), kernel_spec(), b"toolu_other", None);

        // A result that is not the kernel's output does not resume the turn.
        let ToolEvidence::Kernel(honest) = &evidence else {
            unreachable!()
        };
        let mut forged = honest.clone();
        forged.outputs[2] = Val::W(1);
        let forged = tagged(&k, &host, &f, ToolEvidence::Kernel(forged), None);
        assert_eq!(
            what(host.resume_agent_turn(AGENT_BUSHEL, 1, &forged)),
            "tool proof"
        );

        // A request the hidden budget does not cover: the membrane's accept word is 0.
        let over = action(&cap, 400, 2);
        assert_eq!(over.fill_stmt.outputs, vec![0, 1200]);
        let over = tagged(&k, &host, &f, evidence.clone(), Some(over));
        assert_eq!(
            what(host.resume_agent_turn(AGENT_BUSHEL, 1, &over)),
            "membrane refused the resume action"
        );

        // A fill nobody tagged for the agent.
        let untagged_fill = untagged(evidence.clone(), Some(action(&cap, 40, 3)));
        assert_eq!(
            what(host.resume_agent_turn(AGENT_BUSHEL, 1, &untagged_fill)),
            "resume tag"
        );

        // Every refusal left the agent suspended at its boundary and the journal as it was.
        assert_eq!(host.agent_boundary(AGENT_BUSHEL, 1), Some(&genesis));
        assert_eq!(host.agent_pending(AGENT_BUSHEL, 1), Some(&f));
        assert_eq!(host.log().len(), log_len);

        // The kernel's proved result with a request of 40 (a debit of 120) resumes the turn.
        let fill = tagged(&k, &host, &f, evidence.clone(), Some(action(&cap, 40, 3)));
        let submitted = host.resume_agent_turn(AGENT_BUSHEL, 1, &fill).unwrap();
        let receipt = submitted.accepted().unwrap();
        let post = genesis
            .write(&result_cell(), &f.spec, &evidence.output_digest())
            .and_then(|b| b.debited(120))
            .unwrap();
        assert_eq!(post.spent, 120);
        assert_eq!(receipt.nullifier, genesis.root());
        assert_eq!(receipt.next_commit, post.root());
        assert_eq!(
            receipt.deltas,
            vec![AssetDelta {
                asset: ASSET,
                delta: 0u64.wrapping_sub(120)
            }]
        );
        assert_eq!(host.agent_boundary(AGENT_BUSHEL, 1), Some(&post));
        assert_eq!(host.agent_pending(AGENT_BUSHEL, 1), None);
        assert!(host.verify_log());

        // The form is spent: its fill does not resume anything again.
        assert_eq!(
            what(host.resume_agent_turn(AGENT_BUSHEL, 1, &fill)),
            "agent is not suspended"
        );
        // A form that stops at the old boundary is not this agent's next turn.
        assert_eq!(
            what(host.suspend_agent_turn(&other, &tag(&k, &host, AGENT, &other.digest()))),
            "pending form does not stop at the agent's boundary"
        );
    }

    #[test]
    fn a_kernel_proof_counts_only_for_its_kernel_and_its_call() {
        let cap = membrane(1000);
        let genesis = UmemBoundary::genesis(cap.c_membrane);
        let (ks, table) = (kernels(), caps());
        let f = form(genesis.clone(), kernel_spec(), b"toolu_01A9", None);
        let evidence = kernel_evidence(&f, 1);
        let out = verify_resume(&f, &untagged(evidence.clone(), None), &ks, &table, 1).unwrap();
        assert_eq!(out.output, evidence.output_digest());
        assert_eq!(
            out.post_boundary,
            genesis.write(&result_cell(), &f.spec, &evidence.output_digest()).unwrap()
        );
        assert!(out.deltas.is_empty() && out.debit == 0);

        // The same proof offered for another call of the same kernel on the same arguments.
        let replayed = form(genesis.clone(), kernel_spec(), b"toolu_02B7", None);
        assert!(matches!(
            verify_resume(&replayed, &untagged(evidence.clone(), None), &ks, &table, 1),
            Err(ContinuationError::ToolProof(_))
        ));

        // A second kernel: the same region declared at narrower input widths, so another digest.
        let honest_kernel = pinned::catena_group_delta().unwrap();
        let mut narrow = honest_kernel.clone();
        narrow.spec.input_bits[0] = 9;
        assert_ne!(narrow.digest(), honest_kernel.digest());
        let mut both = ks.clone();
        let narrow_digest = both.register_region(narrow);
        let pinned_narrow = form(
            genesis.clone(),
            ToolCallSpec::Kernel {
                kernel: narrow_digest,
                args: KERNEL_ARGS.to_vec(),
            },
            b"toolu_01A9",
            None,
        );
        // A receipt of the first kernel, proved for this very form, names the wrong kernel.
        let for_narrow = kernel_evidence(&pinned_narrow, 4);
        assert_eq!(
            verify_resume(
                &pinned_narrow,
                &untagged(for_narrow.clone(), None),
                &both,
                &table,
                1
            ),
            Err(ContinuationError::SpecMismatch("kernel digest"))
        );
        // Relabelled as the pinned kernel, its proof does not verify under that kernel.
        let ToolEvidence::Kernel(mut relabelled) = for_narrow else {
            unreachable!()
        };
        relabelled.kernel = narrow_digest;
        assert!(matches!(
            verify_resume(
                &pinned_narrow,
                &untagged(ToolEvidence::Kernel(relabelled), None),
                &both,
                &table,
                1
            ),
            Err(ContinuationError::ToolProof(_))
        ));
        // A verifier that never registered the kernel refuses the call outright.
        assert_eq!(
            verify_resume(
                &pinned_narrow,
                &untagged(evidence.clone(), None),
                &ks,
                &table,
                1
            ),
            Err(ContinuationError::UnknownKernel)
        );

        // Other arguments than the form pinned.
        let mut other_args = KERNEL_ARGS;
        other_args[3] = 78;
        let pinned_other = form(
            genesis.clone(),
            ToolCallSpec::Kernel {
                kernel: honest_kernel.digest(),
                args: other_args.to_vec(),
            },
            b"toolu_01A9",
            None,
        );
        assert_eq!(
            verify_resume(
                &pinned_other,
                &untagged(kernel_evidence(&pinned_other, 5), None),
                &ks,
                &table,
                1
            ),
            Err(ContinuationError::SpecMismatch("kernel arguments"))
        );
        // Evidence of another kind of tool, and a form past its expiry.
        let https_like = ToolEvidence::ModelReceipt {
            body: Box::new(model_body([9; 32])),
            attestation: Box::new(PqAttestation::UNSIGNED),
        };
        assert_eq!(
            verify_resume(&f, &untagged(https_like, None), &ks, &table, 1),
            Err(ContinuationError::SpecMismatch("evidence kind"))
        );
        assert_eq!(
            verify_resume(&f, &untagged(evidence, None), &ks, &table, 6),
            Err(ContinuationError::Expired)
        );
    }

    #[test]
    fn an_action_is_confined_by_the_form_the_membrane_and_the_capability_table() {
        let cap = membrane(1000);
        let genesis = UmemBoundary::genesis(cap.c_membrane);
        let (ks, table) = (kernels(), caps());
        let resume = |f: &AgentPendingForm, a: ResumeAction, caps: &CapTable| {
            verify_resume(f, &untagged(kernel_evidence(f, 1), Some(a)), &ks, caps, 1)
        };

        // Within everything: a request of 40 debits 120 of the pinned asset.
        let f = form(genesis.clone(), kernel_spec(), b"t", Some((&cap, bounds(200))));
        let ok = resume(&f, action(&cap, 40, 2), &table).unwrap();
        assert_eq!(
            (ok.debit, ok.deltas),
            (
                120,
                vec![AssetDelta {
                    asset: ASSET,
                    delta: 0u64.wrapping_sub(120)
                }]
            )
        );

        // Beyond the form's own limit (debit 300 > 200), though the budget and the capability cover it.
        assert!(matches!(
            resume(&f, action(&cap, 100, 2), &table),
            Err(ContinuationError::HoleRejected(_))
        ));

        // Beyond the capability's slice (debit 600 > 500), though the form and the budget allow it.
        let wide = form(genesis.clone(), kernel_spec(), b"t", Some((&cap, bounds(900))));
        assert_eq!(
            resume(&wide, action(&cap, 200, 2), &table),
            Err(ContinuationError::CapabilityBound(
                "the agent's cumulative debit exceeds the capability's slice"
            ))
        );
        // Beyond the hidden budget (debit 1200 >= 950): the membrane does not accept.
        assert!(matches!(
            resume(&wide, action(&cap, 400, 2), &table),
            Err(ContinuationError::HoleRejected(_))
        ));

        // A fill of the same circuit at a richer hidden state than the form's boundary commits.
        let rich = membrane(1_000_000);
        assert_eq!(
            resume(&wide, action(&rich, 200, 2), &table),
            Err(ContinuationError::Membrane(
                "the fill is at another hidden state"
            ))
        );
        // A fill whose statement was edited after proving.
        let mut edited = action(&cap, 40, 2);
        edited.fill_stmt.outputs[1] = 1;
        assert_eq!(
            resume(&f, edited, &table),
            Err(ContinuationError::Membrane(
                "the fill proof does not verify"
            ))
        );

        // The form names a slot the agent holds nothing in, an operation its capability does not
        // permit, and a target outside its scope.
        let at = |b: ActionBounds| form(genesis.clone(), kernel_spec(), b"t", Some((&cap, b)));
        let empty_slot = at(ActionBounds {
            cap_slot: 5,
            ..bounds(200)
        });
        assert_eq!(
            resume(&empty_slot, action(&cap, 40, 2), &table),
            Err(ContinuationError::Capability(CapRefusal::SlotEmpty))
        );
        let other_op = at(ActionBounds {
            op_bit: 3,
            ..bounds(200)
        });
        assert_eq!(
            resume(&other_op, action(&cap, 40, 2), &table),
            Err(ContinuationError::Capability(CapRefusal::NotPermitted))
        );
        let other_target = at(ActionBounds {
            target: Target::index(7, 2),
            ..bounds(200)
        });
        assert_eq!(
            resume(&other_target, action(&cap, 40, 2), &table),
            Err(ContinuationError::Capability(CapRefusal::OutOfScope))
        );

        // A capability that expired, and one that waits on a caveat nobody discharged.
        let expired = CapTable::genesis(&[(
            AGENT,
            0,
            AuthGrant {
                expiry_era: 0,
                ..agent_grant()
            },
        )])
        .unwrap();
        assert_eq!(
            resume(&f, action(&cap, 40, 2), &expired),
            Err(ContinuationError::CapabilityBound(
                "the capability has expired"
            ))
        );
        let caveat = crate::bushel_host::ThirdPartyCaveat {
            verifier: TREASURY,
            caveat_id: 1,
        };
        let caveated = CapTable::genesis(&[(
            AGENT,
            0,
            AuthGrant {
                caveats: vec![caveat],
                ..agent_grant()
            },
        )])
        .unwrap();
        assert_eq!(
            resume(&f, action(&cap, 40, 2), &caveated),
            Err(ContinuationError::CapabilityBound(
                "the capability waits on a caveat"
            ))
        );

        // A form that allows no action takes none, whatever the fill carries.
        let inert = form(genesis.clone(), kernel_spec(), b"t", None);
        assert_eq!(
            resume(&inert, action(&cap, 40, 2), &table),
            Err(ContinuationError::Membrane("the form allows no action"))
        );
    }

    fn lora_examples() -> (Vec<Fp>, Vec<Example>) {
        let chain = pinned::lora_memory().unwrap();
        let (p, d, o) = (
            chain.step.step.n_params,
            chain.step.step.n_data,
            chain.step.step.n_out,
        );
        let w0 = (0..p as u64).map(|i| Fp::new(1 + i % 5)).collect();
        let examples = (0..2u64)
            .map(|k| Example {
                x: (0..d as u64).map(|i| Fp::new(2 + i + k)).collect(),
                target: (0..o as u64).map(|i| Fp::new(40 + 3 * i + k)).collect(),
            })
            .collect();
        (w0, examples)
    }

    fn learning_spec(w0: &[Fp], examples: &[Example]) -> ToolCallSpec {
        ToolCallSpec::ChainedLearning {
            kernel: pinned::lora_memory().unwrap().digest(),
            examples: examples_digest(examples),
            steps: examples.len() as u64,
            initial_weights: Some(weights_digest(w0)),
        }
    }

    fn learning_evidence(
        form: &AgentPendingForm,
        w0: &[Fp],
        examples: &[Example],
        seed: u8,
    ) -> (Vec<Vec<Fp>>, ToolEvidence) {
        let chain = pinned::lora_memory().unwrap();
        let reveal = Reveal {
            initial: true,
            last: false,
        };
        let (weights, receipt) = prove_chained_learning(
            &chain,
            w0,
            examples,
            reveal,
            &form.digest(),
            &mut XofRng::from_seed([seed; 32]),
        )
        .unwrap();
        (weights, ToolEvidence::ChainedLearning(Box::new(receipt)))
    }

    #[test]
    fn a_proved_chain_of_weight_updates_consolidates_memory_into_the_boundary() {
        let cap = membrane(1000);
        let (mut host, k, genesis) = world(&cap);
        let (w0, examples) = lora_examples();
        let f = form(
            genesis.clone(),
            learning_spec(&w0, &examples),
            b"consolidate/1",
            None,
        );
        host.suspend_agent_turn(&f, &tag(&k, &host, AGENT, &f.digest()))
            .unwrap();
        let (weights, evidence) = learning_evidence(&f, &w0, &examples, 1);
        let ToolEvidence::ChainedLearning(receipt) = &evidence else {
            unreachable!()
        };
        // Two SGD steps moved the fast weights, and only their first value is in the receipt.
        assert_eq!(weights.len(), 3);
        assert_ne!(weights[2], weights[0]);
        assert_eq!(receipt.proof.initial.as_deref(), Some(&w0[..]));
        assert_eq!(receipt.proof.last, None);
        assert_eq!(receipt.proof.commitments.len(), 3);

        let ks = host.tool_kernels().clone();
        let table = caps();
        let check = |f: &AgentPendingForm, e: ToolEvidence| {
            verify_resume(f, &untagged(e, None), &ks, &table, 1)
        };

        // A loss the chain did not have.
        let mut wrong_loss = receipt.clone();
        wrong_loss.proof.losses[1] += Fp::ONE;
        assert!(matches!(
            check(&f, ToolEvidence::ChainedLearning(wrong_loss)),
            Err(ContinuationError::ToolProof(_))
        ));
        // The last weight commitment swapped for the middle one.
        let mut wrong_end = receipt.clone();
        wrong_end.proof.commitments[2] = wrong_end.proof.commitments[1];
        assert!(matches!(
            check(&f, ToolEvidence::ChainedLearning(wrong_end)),
            Err(ContinuationError::ToolProof(_))
        ));
        // Training on other examples than the form pinned, or from other weights.
        let mut other_examples = examples.clone();
        other_examples[0].target[0] += Fp::ONE;
        let (_, on_other) = learning_evidence(&f, &w0, &other_examples, 2);
        assert_eq!(
            check(&f, on_other),
            Err(ContinuationError::SpecMismatch("examples"))
        );
        let mut other_w0 = w0.clone();
        other_w0[0] += Fp::ONE;
        let (_, from_other) = learning_evidence(&f, &other_w0, &examples, 3);
        assert_eq!(
            check(&f, from_other),
            Err(ContinuationError::SpecMismatch("initial weights"))
        );
        // A chain proved for another consolidation call.
        let later = form(
            genesis.clone(),
            learning_spec(&w0, &examples),
            b"consolidate/2",
            None,
        );
        assert!(matches!(
            check(&later, evidence.clone()),
            Err(ContinuationError::ToolProof(_))
        ));

        // The honest chain resumes the turn: the boundary's cell now holds the digest of the
        // commitment to the updated weights and the losses.
        let fill = tagged(&k, &host, &f, evidence.clone(), None);
        let submitted = host.resume_agent_turn(AGENT_BUSHEL, 1, &fill).unwrap();
        let receipt_entry = submitted.accepted().unwrap();
        let post = genesis.write(&result_cell(), &f.spec, &evidence.output_digest()).unwrap();
        assert_eq!(
            (receipt_entry.nullifier, receipt_entry.next_commit),
            (genesis.root(), post.root())
        );
        assert!(receipt_entry.deltas.is_empty());
        assert_eq!(host.agent_boundary(AGENT_BUSHEL, 1), Some(&post));
        assert_eq!(post.c_membrane, genesis.c_membrane);
    }

    fn model_body(mldsa44_pk_hash: [u8; 32]) -> WorkerStreamReceiptBody {
        WorkerStreamReceiptBody {
            channel: [0xC4; 32],
            worker_ed448_pk: [0x57; 57],
            model_id: 27,
            matrix_idx: 3,
            m_rows: 64,
            seq: 12,
            issued_slot: 900,
            query_root: [0x51; 32],
            ksk_root: [0x52; 32],
            y_root: [0x53; 32],
            b_star_root: [0x54; 32],
            fee: 5,
            mldsa44_pk_hash,
        }
    }

    #[test]
    fn a_worker_stream_receipt_fills_a_model_call_only_under_the_pinned_key_and_query() {
        let (pk, sk) =
            qsag_cred::ml_dsa_keygen_from_seed(qsag_cred::MlDsaLevel::MlDsa44, &[0x21; 32]);
        let pk_hash = sha256(&[&pk]);
        let attest = |body: &WorkerStreamReceiptBody| {
            let kind = MldsaJobKind::StreamReceipt;
            let sig = qsag_cred::ml_dsa_sign_deterministic(
                &sk,
                &kind.attest_message(&body.digest(sha256)),
                kind.ctx(),
            )
            .unwrap();
            Box::new(PqAttestation {
                pk: pk.clone().try_into().unwrap(),
                signature: sig.try_into().unwrap(),
            })
        };
        let body = model_body(pk_hash);
        let spec = ToolCallSpec::ModelReceipt {
            channel: body.channel,
            model_id: body.model_id,
            seq: body.seq,
            query_root: body.query_root,
            mldsa44_pk_hash: pk_hash,
        };
        let genesis = UmemBoundary::genesis(membrane(1000).c_membrane);
        let f = form(genesis.clone(), spec, b"infer/12", None);
        let (ks, table) = (ToolKernels::new(), caps());
        let check = |body: WorkerStreamReceiptBody, attestation: Box<PqAttestation>| {
            verify_resume(
                &f,
                &untagged(
                    ToolEvidence::ModelReceipt {
                        body: Box::new(body),
                        attestation,
                    },
                    None,
                ),
                &ks,
                &table,
                1,
            )
        };
        let out = check(body, attest(&body)).unwrap();
        assert_eq!(out.post_boundary, genesis.write(&result_cell(), &f.spec, &out.output).unwrap());

        // The signed output root swapped after signing.
        let forged = WorkerStreamReceiptBody {
            y_root: [0x99; 32],
            ..body
        };
        assert!(matches!(
            check(forged, attest(&body)),
            Err(ContinuationError::ToolProof(_))
        ));
        // A receipt the worker did sign, for another query or another position of the stream.
        let other_query = WorkerStreamReceiptBody {
            query_root: [0x77; 32],
            ..body
        };
        assert!(matches!(
            check(other_query, attest(&other_query)),
            Err(ContinuationError::SpecMismatch(_))
        ));
        let other_seq = WorkerStreamReceiptBody { seq: 13, ..body };
        assert!(matches!(
            check(other_seq, attest(&other_seq)),
            Err(ContinuationError::SpecMismatch(_))
        ));
        // A receipt signed by a key the form did not pin, whichever hash the body claims.
        let (pk2, sk2) =
            qsag_cred::ml_dsa_keygen_from_seed(qsag_cred::MlDsaLevel::MlDsa44, &[0x22; 32]);
        let by_other = |body: &WorkerStreamReceiptBody| {
            let kind = MldsaJobKind::StreamReceipt;
            let sig = qsag_cred::ml_dsa_sign_deterministic(
                &sk2,
                &kind.attest_message(&body.digest(sha256)),
                kind.ctx(),
            )
            .unwrap();
            Box::new(PqAttestation {
                pk: pk2.clone().try_into().unwrap(),
                signature: sig.try_into().unwrap(),
            })
        };
        assert_eq!(
            check(body, by_other(&body)),
            Err(ContinuationError::SpecMismatch("worker key"))
        );
        let claims_other = WorkerStreamReceiptBody {
            mldsa44_pk_hash: sha256(&[&pk2]),
            ..body
        };
        assert_eq!(
            check(claims_other, by_other(&claims_other)),
            Err(ContinuationError::SpecMismatch("worker key"))
        );
    }

    #[test]
    fn a_notarized_https_response_fills_a_call_only_with_the_bytes_the_server_sent() {
        use crate::zktls_oracle::tests::{ATTESTED, FABRICATED, Proxy, oracle_record, transcript};
        let proxy = Proxy::new(0x11);
        let (pt, at) = oracle_record("187.42", "", None, 0x17);
        let terms = proxy.caveat(0, 0, at, ATTESTED);
        let https = HttpsToolSpec {
            proxy_key_hash: terms.proxy_key_hash,
            sni_hostname: terms.sni_hostname.clone(),
            min_timestamp: terms.min_timestamp,
            max_timestamp: terms.max_timestamp,
            request_commitment: terms.expected_request_commitment.unwrap(),
            record_seq: terms.expected_record_seq,
            response_slice_offset: terms.slice_offset,
            max_result_len: 64,
            profile: terms.profile,
        };
        let genesis = UmemBoundary::genesis(membrane(1000).c_membrane);
        let f = form(
            genesis.clone(),
            ToolCallSpec::NotarizedHttps(https.clone()),
            b"toolu_price",
            None,
        );
        let (ks, table) = (ToolKernels::new(), caps());
        let t = Box::new(transcript(&proxy, [0x44; 32], &pt, at));
        let check = |f: &AgentPendingForm, slice: &[u8]| {
            let evidence = ToolEvidence::NotarizedHttps {
                transcript: t.clone(),
                attested_slice: slice.to_vec(),
            };
            verify_resume(f, &untagged(evidence, None), &ks, &table, 1)
        };
        let out = check(&f, ATTESTED).unwrap();
        assert_eq!(
            out.output,
            digest50(b"bushel.agent.tool.out.https.v1", &[ATTESTED])
        );

        // Bytes the server did not send at that offset.
        assert!(matches!(
            check(&f, FABRICATED),
            Err(ContinuationError::ToolProof(_))
        ));
        // The same exchange offered for a call that pinned another request or another notary.
        let other_request = HttpsToolSpec {
            request_commitment: [7; 32],
            ..https.clone()
        };
        assert!(matches!(
            check(
                &form(
                    genesis.clone(),
                    ToolCallSpec::NotarizedHttps(other_request),
                    b"toolu_price",
                    None
                ),
                ATTESTED
            ),
            Err(ContinuationError::ToolProof(_))
        ));
        let other_notary = HttpsToolSpec {
            proxy_key_hash: [7; 50],
            ..https.clone()
        };
        assert!(matches!(
            check(
                &form(
                    genesis.clone(),
                    ToolCallSpec::NotarizedHttps(other_notary),
                    b"toolu_price",
                    None
                ),
                ATTESTED
            ),
            Err(ContinuationError::ToolProof(_))
        ));
        // A result longer than the agent takes.
        let short = HttpsToolSpec {
            max_result_len: 4,
            ..https
        };
        assert_eq!(
            check(
                &form(
                    genesis.clone(),
                    ToolCallSpec::NotarizedHttps(short),
                    b"toolu_price",
                    None
                ),
                ATTESTED
            ),
            Err(ContinuationError::SpecMismatch("result length"))
        );
    }

    #[test]
    fn a_call_tree_is_accepted_whole_or_not_at_all_and_commits_exactly_its_hops() {
        let cap = membrane(1000);
        let (mut host, k, genesis) = world(&cap);
        let (w0, examples) = lora_examples();

        // Hop 0: the Catena kernel. Hop 1, asked for by hop 0's result: consolidate two examples
        // into the fast weights and spend 30 on it.
        let f0 = form(genesis.clone(), kernel_spec(), b"toolu_01A9", None);
        let e0 = kernel_evidence(&f0, 1);
        let hop0 = ToolCallHop {
            form: f0.clone(),
            fill: tagged(&k, &host, &f0, e0, None),
        };
        let b1 = hop0.post_boundary().unwrap();
        let mut f1 = form(
            b1.clone(),
            learning_spec(&w0, &examples),
            b"consolidate/1",
            Some((&cap, bounds(200))),
        );
        f1.parent = Some(f0.digest());
        let (_, e1) = learning_evidence(&f1, &w0, &examples, 2);
        let hop1 = ToolCallHop {
            form: f1.clone(),
            fill: tagged(&k, &host, &f1, e1.clone(), Some(action(&cap, 10, 3))),
        };
        let b2 = hop1.post_boundary().unwrap();

        let tree = assemble_tool_call_tree(vec![hop0.clone(), hop1.clone()]).unwrap();
        // Each hop consumes the root the hop before it produced: the middle boundary is a cut.
        assert_eq!(tree.cms()[0], Some(tree.nfs()[1]));
        assert_eq!(b2.spent, 30);
        let mut delegating = hop1.clone();
        delegating.fill.action.as_mut().unwrap().cap_handoff = Some(CapHandoff {
            cap_slot: 0, via_slot: 0, child: agent_grant(), dst_slot: 1,
            cap_turn_seq: 0, cap_turn_tag: Vec::new(),
        });
        let delegated = assemble_tool_call_tree(vec![hop0.clone(), delegating]).unwrap();
        assert!(matches!(
            verify_tool_call_tree(&delegated, host.tool_kernels(), host.caps(), 1),
            Err(ContinuationError::Tree("capability handoff requires host"))
        ));
        let outcome = verify_tool_call_tree(&tree, host.tool_kernels(), host.caps(), 1).unwrap();
        assert_eq!(
            (outcome.nullifier, outcome.commitment),
            (genesis.root(), b2.root())
        );
        assert_eq!(
            outcome.links,
            vec![BoundaryLink {
                producer: 0,
                commitment: b1.root()
            }]
        );
        assert_eq!(
            outcome.deltas,
            vec![AssetDelta {
                asset: ASSET,
                delta: 0u64.wrapping_sub(30)
            }]
        );

        // Hops out of order, a parent that is no earlier hop, and a tree that starts mid-chain.
        assert!(matches!(
            assemble_tool_call_tree(vec![hop1.clone(), hop0.clone()]),
            Err(ContinuationError::Tree(_))
        ));
        let mut orphan = hop1.clone();
        orphan.form.parent = Some([9; 50]);
        assert!(matches!(
            assemble_tool_call_tree(vec![hop0.clone(), orphan]),
            Err(ContinuationError::Tree(_))
        ));
        assert!(matches!(
            assemble_tool_call_tree(vec![hop1.clone()]),
            Err(ContinuationError::Tree(_))
        ));
        // A root that commits two hops does not stand for one of them.
        let omitted = ToolCallTree {
            hops: vec![hop0.clone()],
            root: tree.root,
        };
        assert_eq!(
            verify_tool_call_tree(&omitted, host.tool_kernels(), host.caps(), 1),
            Err(ContinuationError::Tree(
                "the root does not commit these hops"
            ))
        );

        // A tree whose second hop claims a loss its chain did not have is refused, and the first
        // hop it would have applied leaves no trace.
        let ToolEvidence::ChainedLearning(honest) = &e1 else {
            unreachable!()
        };
        let mut wrong = honest.clone();
        wrong.proof.losses[0] += Fp::ONE;
        let wrong = ToolEvidence::ChainedLearning(wrong);
        let bad_hop1 = ToolCallHop {
            form: f1.clone(),
            fill: tagged(&k, &host, &f1, wrong, Some(action(&cap, 10, 3))),
        };
        let bad = assemble_tool_call_tree(vec![hop0.clone(), bad_hop1]).unwrap();
        let log_len = host.log().len();
        let bad_tag = tag(&k, &host, AGENT, &tool_call_tree_message(&bad.root));
        assert_eq!(
            what(host.accept_tool_call_tree(&bad, &bad_tag)),
            "tool proof"
        );
        assert_eq!(host.agent_boundary(AGENT_BUSHEL, 1), Some(&genesis));
        assert_eq!(host.agent_pending(AGENT_BUSHEL, 1), None);
        assert_eq!(host.log().len(), log_len);
        // The honest tree under a tag for another root.
        assert_eq!(
            what(host.accept_tool_call_tree(&tree, &bad_tag)),
            "tool call tree tag"
        );

        // The honest tree: one journal entry from the first boundary to the last.
        let tree_tag = tag(&k, &host, AGENT, &tool_call_tree_message(&tree.root));
        let submitted = host.accept_tool_call_tree(&tree, &tree_tag).unwrap();
        let receipt = submitted.accepted().unwrap();
        assert_eq!(
            (receipt.nullifier, receipt.next_commit),
            (genesis.root(), b2.root())
        );
        assert_eq!(
            receipt.deltas,
            vec![AssetDelta {
                asset: ASSET,
                delta: 0u64.wrapping_sub(30)
            }]
        );
        assert_eq!(host.log().len(), log_len + 1);
        assert_eq!(host.agent_boundary(AGENT_BUSHEL, 1), Some(&b2));
        assert!(host.verify_log());
        // The consumed id is checked even before comparing the boundary.
        assert_eq!(
            what(host.accept_tool_call_tree(&tree, &tree_tag)),
            "pending hole already resumed"
        );
    }

    /// The agent's store for the multi-turn test: RAM at `[0]`, ROM at `[1, 0]`, an inbox at
    /// `[1, 1, 0]` and an empty result region at `[1, 1, 1]`.
    fn agent_store() -> PrefixRadixUmem {
        PrefixRadixUmem::branch(
            PrefixRadixUmem::Leaf(UmemRegionSlot::from_twist_root(6, dsig_twist::UmemRoot::D32([0x10; 32]))),
            PrefixRadixUmem::branch(
                PrefixRadixUmem::Leaf(UmemRegionSlot::RoShoutPage { log_words: 4, table_commit: [0x20; 50] }),
                PrefixRadixUmem::branch(
                    PrefixRadixUmem::Leaf(UmemRegionSlot::ConfluentJoin { carrier_digest: [0x30; 50] }),
                    PrefixRadixUmem::Empty,
                ),
            ),
        )
    }

    #[test]
    fn a_multi_turn_continuation_carries_a_blind_framed_prefix_umem_and_a_cumulative_budget() {
        let cap = membrane(1000);
        let (ks, table) = (kernels(), caps());
        let cell = BitPrefix::from_bits([true, true, true]);
        let inbox = BitPrefix::from_bits([true, true, false]);
        let frame_regions = [BitPrefix::from_bits([false]), BitPrefix::from_bits([true, false]), inbox.clone()];
        let full0 = UmemBoundary::new(cap.c_membrane, agent_store());

        // Turn 0 suspends with only its result cell opened: RAM, ROM and inbox are 50-byte
        // blind siblings of the same root.
        let view0 = full0.framed(core::slice::from_ref(&cell)).unwrap();
        assert_eq!(view0.root(), full0.root());
        assert!(matches!(view0.store.get_at(&BitPrefix::from_bits([false])), Some(PrefixRadixUmem::BlindSibling(_))));
        assert!(matches!(view0.store.get_at(&BitPrefix::from_bits([true, true])), Some(PrefixRadixUmem::Branch { .. })));
        let mut f0 = form(view0.clone(), kernel_spec(), b"turn/0", Some((&cap, bounds(200))));
        f0.result_cell = cell.clone();
        let e0 = kernel_evidence(&f0, 7);
        let fill0 = untagged(e0.clone(), Some(action(&cap, 40, 8)));
        let out0 = verify_resume(&f0, &fill0, &ks, &table, 1).unwrap();
        assert_eq!((out0.debit, out0.post_boundary.spent), (120, 120));
        // Every region the suspended call did not open kept its digest.
        for p in &frame_regions {
            assert_eq!(out0.post_boundary.store.get_at(p).unwrap().root(), full0.store.get_at(p).unwrap().root());
        }
        // The agent's own full tree, written the same way, has the root the host now holds.
        let full1 = full0.write(&cell, &f0.spec, &e0.output_digest()).and_then(|b| b.debited(120)).unwrap();
        assert_eq!(full1.root(), out0.post_boundary.root());

        // Turn 1 opens another view of that root: the cell and the inbox.
        let view1 = full1.framed(&[cell.clone(), inbox.clone()]).unwrap();
        assert_eq!(view1.root(), out0.post_boundary.root());
        assert_ne!(view1, out0.post_boundary);
        assert!(matches!(
            view1.store.get_at(&inbox),
            Some(PrefixRadixUmem::Leaf(UmemRegionSlot::ConfluentJoin { .. }))
        ));
        let mut f1 = form(view1.clone(), kernel_spec(), b"turn/1", Some((&cap, bounds(200))));
        f1.result_cell = cell.clone();
        f1.parent = Some(f0.digest());
        let e1 = kernel_evidence(&f1, 9);
        let fill1 = untagged(e1, Some(action(&cap, 40, 10)));
        let out1 = verify_resume(&f1, &fill1, &ks, &table, 1).unwrap();
        assert_eq!(out1.post_boundary.spent, 240);
        for p in &frame_regions {
            assert_eq!(out1.post_boundary.store.get_at(p).unwrap().root(), full0.store.get_at(p).unwrap().root());
        }

        // The two turns as one tree: one chain of roots across two different views.
        let hops = vec![ToolCallHop { form: f0.clone(), fill: fill0 }, ToolCallHop { form: f1.clone(), fill: fill1 }];
        let tree = assemble_tool_call_tree(hops.clone()).unwrap();
        let outcome = verify_tool_call_tree(&tree, &ks, &table, 1).unwrap();
        assert_eq!((outcome.nullifier, outcome.commitment), (full0.root(), out1.post_boundary.root()));
        assert_eq!(outcome.links, vec![BoundaryLink { producer: 0, commitment: full1.root() }]);
        assert_eq!(outcome.final_boundary.spent, 240);

        // Turn 2 asks for 100 (a debit of 300): within the form, the membrane and the slice on its
        // own, but 240 + 300 exceeds the 500 the capability grants in total.
        let full2 = full1.write(&cell, &f1.spec, &out1.output).and_then(|b| b.debited(120)).unwrap();
        assert_eq!(full2.root(), out1.post_boundary.root());
        let mut f2 = form(full2.framed(core::slice::from_ref(&cell)).unwrap(), kernel_spec(), b"turn/2", Some((&cap, bounds(400))));
        f2.result_cell = cell.clone();
        let e2 = kernel_evidence(&f2, 11);
        let over = untagged(e2.clone(), Some(action(&cap, 100, 12)));
        assert_eq!(
            verify_resume(&f2, &over, &ks, &table, 1),
            Err(ContinuationError::CapabilityBound("the agent's cumulative debit exceeds the capability's slice"))
        );
        // Even a different grant slot sees the same boundary meter.
        let other = AuthGrant { offset: GRANT_CAP, ..agent_grant() };
        let two = CapTable::genesis(&[(AGENT, 0, agent_grant()), (AGENT, 1, other)]).unwrap();
        let mut switched = f2.clone();
        switched.bounds.as_mut().unwrap().cap_slot = 1;
        let switched_fill = untagged(kernel_evidence(&switched, 11), over.action.clone());
        assert_eq!(
            verify_resume(&switched, &switched_fill, &ks, &two, 1),
            Err(ContinuationError::CapabilityBound("the agent's cumulative debit exceeds the capability's slice"))
        );
        // At a fresh total the same request is accepted.
        let mut fresh = form(full0.framed(core::slice::from_ref(&cell)).unwrap(), kernel_spec(), b"turn/2", Some((&cap, bounds(400))));
        fresh.result_cell = cell.clone();
        let e_fresh = kernel_evidence(&fresh, 11);
        assert_eq!(
            verify_resume(&fresh, &untagged(e_fresh, Some(action(&cap, 100, 12))), &ks, &table, 1).unwrap().debit,
            300
        );

        // A result goes only into a result region of the form's view.
        let d = e0.output_digest();
        for (target, why) in [
            (BitPrefix::from_bits([false]), "a result is written only into an empty region or over an earlier result"),
            (BitPrefix::from_bits([true, false]), "a result is written only into an empty region or over an earlier result"),
            (inbox.clone(), "a result is written only into an empty region or over an earlier result"),
        ] {
            assert_eq!(
                full0.write(&target, &f0.spec, &d),
                Err(ContinuationError::Store(PrefixUmemError::UnexpectedSlotKind(why)))
            );
        }
        assert_eq!(
            view0.write(&inbox, &f0.spec, &d),
            Err(ContinuationError::Store(PrefixUmemError::UnexpectedSlotKind(
                "the result cell is not opened in the form's view"
            )))
        );

        // A view that swapped the ROM page is another state: the tree no longer chains.
        let mut forged = hops;
        let mut swapped = forged[1].form.pre_boundary.clone();
        swapped.store = swapped
            .store
            .set_at(
                &BitPrefix::from_bits([true, false]),
                PrefixRadixUmem::Leaf(UmemRegionSlot::RoShoutPage { log_words: 4, table_commit: [0x21; 50] }),
            )
            .unwrap();
        forged[1].form.pre_boundary = swapped;
        assert_eq!(
            assemble_tool_call_tree(forged),
            Err(ContinuationError::Tree("a hop does not start at the boundary the hop before it produced"))
        );
    }

    /// Cross-turn agent RAM is cryptographically enforced: the `RwTwistPage` of a boundary moves
    /// only along a verified hiding `UmemTwistZk` chain from the root it holds, under a page key
    /// the host admitted, on the owner's tag; the journal entry consumes the old boundary root and
    /// produces the one whose page holds the chain's `final_root`.
    #[test]
    fn agent_ram_moves_between_turns_only_along_a_proved_twist_chain() {
        use dsig_slab::twist::prove_umem_chain;
        use dsig_twist::{Init, Op as TwistOp, TwistWitness};
        const LOG_K: usize = 5;
        const LOG_T: usize = 10;
        let vk = TwistPageVk::ram("ram", LOG_K, LOG_T, PROFILE).unwrap();
        let layout = vk.layout().unwrap();
        let mem0: Vec<u64> = (0..32u64).map(|k| 0xABCD_0000 + k).collect();
        let ops: Vec<TwistOp> = (0..(1 << LOG_T))
            .map(|j| if j < 32 { TwistOp::Write(j as u32, 0x1111_0000_0000_0000 | j as u64) } else { TwistOp::Read((j % 32) as u32) })
            .collect();
        let (w1, mem1) = TwistWitness::execute_ops(&vk.params, &Init::Image(mem0.clone()), &ops).unwrap();
        let mut rng = XofRng::from_seed([0x61; 32]);
        let chain = prove_umem_chain(&layout, "ram", &vk.params, mem0, &[w1], vec![mem1], PROFILE, dsig_binfield::Destination::Offchain, &mut rng)
            .unwrap();
        let (r0, r1) = (chain.roots[0], chain.roots[1]);
        let page = BitPrefix::from_bits([false]);
        let turn = TwistPageTurn { page: page.clone(), vk: vk.digest(), chain };

        // An agent whose working memory is the page at `r0`.
        let cap = membrane(1000);
        let (mut host, k, _) = world(&cap);
        let genesis = UmemBoundary::over_twist_root(cap.c_membrane, LOG_K as u8, r0);
        let open = tag(&k, &host, AGENT, &agent_open_message(AGENT, AGENT_BUSHEL, 2, &genesis));
        host.open_agent_instance(AGENT, AGENT_BUSHEL, 2, genesis.clone(), &open).unwrap();
        let twist_tag = |host: &Host, pre: &Digest50, turn: &TwistPageTurn| {
            tag(&k, host, AGENT, &agent_twist_message(AGENT, Target::index(AGENT_BUSHEL, 2), pre, turn))
        };
        let what = |r: Result<crate::bushel_host::Submitted, HostError>| match r {
            Err(HostError::PeerDisagrees { what }) => what,
            other => panic!("expected a refusal, got {other:?}"),
        };

        // The page key is not admitted yet.
        let t0 = twist_tag(&host, &genesis.root(), &turn);
        assert_eq!(what(host.step_agent_twist(AGENT_BUSHEL, 2, &turn, &t0)), "twist turn names an unregistered page key");
        assert_eq!(host.register_twist_page_vk(vk.clone()), vk.digest());
        // Someone else's tag.
        let stranger = tag(&k, &host, TREASURY, &agent_twist_message(AGENT, Target::index(AGENT_BUSHEL, 2), &genesis.root(), &turn));
        assert_eq!(what(host.step_agent_twist(AGENT_BUSHEL, 2, &turn, &stranger)), "twist turn tag");
        // A chain whose last root was swapped does not verify.
        let mut forged = turn.clone();
        forged.chain.roots[1] = r0;
        forged.chain.turns[0].boundary.final_root = r0;
        let tf = twist_tag(&host, &genesis.root(), &forged);
        assert_eq!(what(host.step_agent_twist(AGENT_BUSHEL, 2, &forged, &tf)), "twist turn proof");
        assert_eq!(host.agent_boundary(AGENT_BUSHEL, 2), Some(&genesis));

        // The proved turn moves the page from `r0` to `r1`, journaled root to root.
        let submitted = host.step_agent_twist(AGENT_BUSHEL, 2, &turn, &t0).unwrap();
        let after = host.agent_boundary(AGENT_BUSHEL, 2).unwrap().clone();
        assert_eq!(after, UmemBoundary::over_twist_root(cap.c_membrane, LOG_K as u8, r1));
        let receipt = submitted.accepted().unwrap();
        assert_eq!((receipt.nullifier, receipt.next_commit), (genesis.root(), after.root()));
        assert!(receipt.deltas.is_empty());

        // Replaying it is refused: the page no longer holds the chain's first root.
        let t1 = twist_tag(&host, &after.root(), &turn);
        assert_eq!(what(host.step_agent_twist(AGENT_BUSHEL, 2, &turn, &t1)), "twist turn does not start at the root the page holds");
        // A turn under another key, or on a page that is not RAM, is refused by the boundary itself.
        let other_vk = TwistPageVk::ram("ram", LOG_K, LOG_T, BinZkProfile::Standard128).unwrap();
        assert_eq!(genesis.step_twist(&other_vk, &turn), Err(ContinuationError::SpecMismatch("the Twist turn names another page key")));
        let on_result_cell = TwistPageTurn { page: BitPrefix::from_bits([true, false]), ..turn.clone() };
        assert!(matches!(genesis.step_twist(&vk, &on_result_cell), Err(ContinuationError::Store(_))));
        assert_eq!(genesis.step_twist(&vk, &turn), Ok(after));
    }
}
