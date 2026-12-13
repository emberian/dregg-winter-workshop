//! Prefix-radix spatial `Umem`: the state tree, its Iris-style resource PCM, and blind frames.
//!
//! Mirrors the Lean 4 formalizations in:
//! * `PanZk.Bushel.PrefixUmem` (`BitPrefix`, `UmemLeaf`, `UmemTree`, `Frameable`,
//!   `blindFrame_root_invariant`, `spatial_floor_exit_layout_free`);
//! * `PanZk.Bushel.UmemPcm` (`pcmOp`, the persistent core `pcmCore` = `!` = KeyKOS `Sensory`,
//!   `isDuplicableLeaf`, `reanchorFrame` and `exclusive_leaf_update_reanchored`);
//! * `PanZk.Bushel.CoreCalculus` (`SealFunctor`, `CertRegime`, `RegionScope`);
//! * `PanZk.Bushel.PrefixSpine` (`nodeHash`, `spineRoot`): a branch is hashed exactly as the
//!   hidden-prefix circuit hashes it ([`umem_node_digest`]), so a [`BlindFrameSpine`] checked here
//!   in the clear and one proved in zero knowledge ([`crate::prefix_umem_circuit`]) are about the
//!   same roots.
//!
//! Nothing here knows what a region is used for; applications (for example
//! [`crate::commons_mind`]) pin prefixes of a tree and give them meaning.

use std::sync::Arc;

use dsig_binfield::BinZkProfile;
use dsig_field::keccak::{DOMAIN_IDEAL_ORACLE, digest50_to_words, turboshake256};
use dsig_sheetpan::block::SheetpanSpineBlock;
use dsig_slab::slab_circuit::SlabCircuitProof;
use dsig_slab::zk::ZkPcsMode;
use dsig_twist::{UmemBoundary as TwistUmemBoundary, UmemRoot};

use crate::bushel_host::{
    AssetDelta, BushelId, Digest50, InstanceId, PrincipalId, Target, digest50, words_bytes,
};
use crate::prefix_umem_circuit::{PrivSpineCircuit, PrivSpineStatement};

// ---------------------------------------------------------------------------------------------
// BitPrefix and spatial orthogonality
// ---------------------------------------------------------------------------------------------

/// Errors of prefix-radix `Umem` navigation, PCM composition and framing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PrefixUmemError {
    /// Two prefixes are not orthogonal (one is a prefix of the other, or they are identical).
    PrefixesNotDisjoint,
    /// Prefix attempted to descend through an atomic leaf, blind sibling, or empty slot
    /// (forbids sub-page framing inside a single `RwTwistPage` polynomial commitment).
    PrefixNotResolvable,
    /// Two partial `PrefixRadixUmem` views cannot compose under the Iris PCM (`umemOp = none`:
    /// e.g. overlapping exclusive `RwTwistPage` ownership or root-hash mismatch).
    IncompatibleViews,
    /// Active prefix is blinded (`BlindSibling`) or holds a different leaf slot than expected.
    UnexpectedSlotKind(&'static str),
    /// Active `RwTwistPage` commitment or `log_words` did not match the claimed pre-state.
    PageCommitMismatch,
    /// Threshold `(t, N)` cohort parameters are invalid (`t == 0`, `t > N`, or duplicate operators).
    InvalidThresholdCohort,
    /// Blind-frame spine roots do not match the tree, or its siblings are not the active path's.
    RootMismatch(&'static str),
    /// An external blind-frame verifier rejected the frame.
    VerifierRejected(String),
}

impl core::fmt::Display for PrefixUmemError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::PrefixesNotDisjoint => write!(f, "prefixes are not spatially disjoint"),
            Self::PrefixNotResolvable => {
                write!(f, "prefix does not resolve to a whole subtree (sub-page framing forbidden)")
            }
            Self::IncompatibleViews => write!(f, "umem views are incompatible in the resource PCM"),
            Self::UnexpectedSlotKind(msg) => write!(f, "unexpected umem slot kind: {msg}"),
            Self::PageCommitMismatch => write!(f, "rwTwistPage log_words or commitment mismatch"),
            Self::InvalidThresholdCohort => write!(f, "invalid (t, N) threshold cohort"),
            Self::RootMismatch(msg) => write!(f, "prefix-radix root mismatch: {msg}"),
            Self::VerifierRejected(msg) => write!(f, "verifier rejected frame: {msg}"),
        }
    }
}

impl std::error::Error for PrefixUmemError {}

/// Binary radix path into a [`PrefixRadixUmem`] (`false` = left, `true` = right).
/// Mirrors `PanZk.Bushel.PrefixUmem.BitPrefix`.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BitPrefix(pub Vec<bool>);

impl BitPrefix {
    pub fn root() -> Self {
        Self(Vec::new())
    }

    pub fn from_bits(bits: impl Into<Vec<bool>>) -> Self {
        Self(bits.into())
    }

    pub fn bits(&self) -> &[bool] {
        &self.0
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn extend(&self, suffix: &[bool]) -> Self {
        let mut out = Vec::with_capacity(self.0.len() + suffix.len());
        out.extend_from_slice(&self.0);
        out.extend_from_slice(suffix);
        Self(out)
    }

    /// The prefix of the sibling subtree met at depth `i + 1` on the way down `self`:
    /// `self[..i] ++ [!self[i]]`. `None` when `i >= self.len()`.
    pub fn sibling_at(&self, i: usize) -> Option<Self> {
        let bit = *self.0.get(i)?;
        let mut out = self.0[..i].to_vec();
        out.push(!bit);
        Some(Self(out))
    }

    /// `BitPrefix.isPrefixB`: returns `true` iff `self` is an initial segment of `other`.
    pub fn is_prefix_of(&self, other: &Self) -> bool {
        self.0.len() <= other.0.len() && other.0[..self.0.len()] == self.0[..]
    }

    /// `BitPrefix.disjointB`: returns `true` iff `self` and `other` diverge at some bit index.
    pub fn is_disjoint_from(&self, other: &Self) -> bool {
        self.0.iter().zip(other.0.iter()).any(|(a, b)| a != b)
    }

    pub fn canonical_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(8 + self.0.len());
        out.extend_from_slice(&(self.0.len() as u64).to_le_bytes());
        out.extend(self.0.iter().map(|&b| u8::from(b)));
        out
    }
}

/// Region-aware capability scope extending [`crate::bushel_host::GrantScope`] with spatial
/// [`BitPrefix`] attenuation (`PanZk.Bushel.CoreCalculus.RegionScope`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RegionScope {
    Any,
    Bushel(BushelId),
    Object(BushelId, InstanceId),
    Region {
        bushel_id: BushelId,
        instance_id: InstanceId,
        prefix: BitPrefix,
    },
}

impl RegionScope {
    pub fn covers_region(&self, target: Target, prefix: &BitPrefix) -> bool {
        match self {
            Self::Any => true,
            Self::Bushel(b) => target.0 == *b,
            Self::Object(b, i) => target == (*b, *i),
            Self::Region { bushel_id, instance_id, prefix: scope_pfx } => {
                target == (*bushel_id, *instance_id) && scope_pfx.is_prefix_of(prefix)
            }
        }
    }

    pub fn narrows(&self, parent: &Self) -> bool {
        match (self, parent) {
            (_, Self::Any) => true,
            (Self::Bushel(b), Self::Bushel(p))
            | (Self::Object(b, _), Self::Bushel(p))
            | (Self::Region { bushel_id: b, .. }, Self::Bushel(p)) => b == p,
            (Self::Object(b, i), Self::Object(pb, pi))
            | (Self::Region { bushel_id: b, instance_id: i, .. }, Self::Object(pb, pi)) => {
                (b, i) == (pb, pi)
            }
            (
                Self::Region { bushel_id: b, instance_id: i, prefix: p_child },
                Self::Region { bushel_id: pb, instance_id: pi, prefix: p_parent },
            ) => (b, i) == (pb, pi) && p_parent.is_prefix_of(p_child),
            _ => false,
        }
    }

    /// Canonical byte serialization of `self` for `DRGRABE1` / `DRGWIBE1` policy ID binding.
    pub fn canonical_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        match self {
            Self::Any => out.push(0),
            Self::Bushel(b) => {
                out.push(1);
                out.extend_from_slice(&b.to_le_bytes());
            }
            Self::Object(b, i) => {
                out.push(2);
                out.extend_from_slice(&b.to_le_bytes());
                out.extend_from_slice(&i.to_le_bytes());
            }
            Self::Region { bushel_id, instance_id, prefix } => {
                out.push(3);
                out.extend_from_slice(&bushel_id.to_le_bytes());
                out.extend_from_slice(&instance_id.to_le_bytes());
                out.extend_from_slice(&prefix.canonical_bytes());
            }
        }
        out
    }

    /// Compute the canonical `32 B` `DRGRABE1` / `DRGWIBE1` `Authmesh` policy identifier binding
    /// `(root, self, required_ops, max_era)` — bit-identical to
    /// `panzk_passkey::prf_custody::compute_authmesh_policy_id`.
    pub fn authmesh_policy_id(&self, root: PrincipalId, required_ops: u64, max_era: u64) -> [u8; 32] {
        let scope_bytes = self.canonical_bytes();
        let mut pre = Vec::with_capacity(19 + 8 + 8 + scope_bytes.len() + 8 + 8);
        pre.extend_from_slice(b"DRG/AUTHMESH-POL/v1");
        pre.extend_from_slice(&root.to_le_bytes());
        pre.extend_from_slice(&(scope_bytes.len() as u64).to_le_bytes());
        pre.extend_from_slice(&scope_bytes);
        pre.extend_from_slice(&required_ops.to_le_bytes());
        pre.extend_from_slice(&max_era.to_le_bytes());
        let mut out = [0u8; 32];
        turboshake256(&pre, 0x1F, &mut out);
        out
    }
}

// ---------------------------------------------------------------------------------------------
// Functorial seals, certification regimes, and typed leaf slots
// ---------------------------------------------------------------------------------------------

/// Confidentiality / execution functor governing a sealed region (`PanZk.Bushel.PrefixUmem.SealFunctor`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SealFunctor {
    OpaqueFrame,
    LocalZk { prover: PrincipalId },
    FheGraded { owner: PrincipalId, noise_grade: u32 },
    MpcThreshold {
        threshold: u16,
        cohort: Vec<PrincipalId>,
    },
}

impl SealFunctor {
    pub fn validate(&self) -> Result<(), PrefixUmemError> {
        if let Self::MpcThreshold { threshold, cohort } = self {
            let t = usize::from(*threshold);
            if t == 0 || t > cohort.len() {
                return Err(PrefixUmemError::InvalidThresholdCohort);
            }
            for i in 0..cohort.len() {
                if cohort[i + 1..].contains(&cohort[i]) {
                    return Err(PrefixUmemError::InvalidThresholdCohort);
                }
            }
        }
        Ok(())
    }

    pub fn canonical_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        match self {
            Self::OpaqueFrame => out.push(0),
            Self::LocalZk { prover } => {
                out.push(1);
                out.extend_from_slice(&prover.to_le_bytes());
            }
            Self::FheGraded { owner, noise_grade } => {
                out.push(2);
                out.extend_from_slice(&owner.to_le_bytes());
                out.extend_from_slice(&noise_grade.to_le_bytes());
            }
            Self::MpcThreshold { threshold, cohort } => {
                out.push(3);
                out.extend_from_slice(&threshold.to_le_bytes());
                out.extend_from_slice(&(cohort.len() as u64).to_le_bytes());
                out.extend_from_slice(&words_bytes(cohort));
            }
        }
        out
    }
}

/// Certification regime backing a sealed payload (`PanZk.Bushel.CoreCalculus.CertRegime`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CertRegime {
    ZkProof,
    OptimisticCourt { bond_min: u64, challenge_eras: u64 },
}

impl CertRegime {
    pub fn canonical_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        match *self {
            Self::ZkProof => out.push(0),
            Self::OptimisticCourt { bond_min, challenge_eras } => {
                out.push(1);
                out.extend_from_slice(&words_bytes(&[bond_min, challenge_eras]));
            }
        }
        out
    }
}

/// Typed carrier for a cryptographically sealed `Umem` leaf region.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SealCarrier {
    pub functor: SealFunctor,
    pub regime: CertRegime,
    pub payload_commit: Digest50,
    pub aux_witness_digest: Option<Digest50>,
}

impl SealCarrier {
    pub fn digest(&self) -> Digest50 {
        let f_bytes = self.functor.canonical_bytes();
        let r_bytes = self.regime.canonical_bytes();
        let (aux_flag, aux_bytes) = match &self.aux_witness_digest {
            Some(d) => ([1u8], &d[..]),
            None => ([0u8], &[][..]),
        };
        digest50(
            b"bushel.umem.seal_carrier.v1",
            &[&f_bytes, &r_bytes, &self.payload_commit, &aux_flag, aux_bytes],
        )
    }
}

/// Lift a [`dsig_twist::UmemRoot`] into a canonical 50-byte `Digest50` page commitment.
pub fn digest50_of_umem_root(root: &UmemRoot) -> Digest50 {
    digest50(b"bushel.umem.twist_root.v1", &[&[root.tag()], root.as_bytes()])
}

/// Typed leaf regions occupying an atomic prefix of [`PrefixRadixUmem`].
/// Mirrors `PanZk.Bushel.PrefixUmem.UmemLeaf`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UmemRegionSlot {
    /// Dense `UmemTwistZk` read/write RAM (`2^log_words` 64-bit words, `0` hashes/op inside a turn).
    RwTwistPage {
        log_words: u8,
        page_commit: Digest50,
        twist_root: Option<UmemRoot>,
    },
    /// Read-only `Shout` ROM page (`!` exponential comonad / transitive KeyKOS `Sensory`).
    RoShoutPage { log_words: u8, table_commit: Digest50 },
    /// `@confluent` join-semilattice region (`Modality.IConfluent`, `0` spine touches).
    ConfluentJoin { carrier_digest: Digest50 },
    /// Fine-grained `O(m log K)` salted sparse dictionary (`SaltedLeafSlab`).
    SaltedSparseMap { map_root: Digest50 },
    /// Cryptographically sealed region parameterized by functorial strength and cert regime.
    SealedRegion(SealCarrier),
}

impl UmemRegionSlot {
    pub fn from_twist_root(log_words: u8, root: UmemRoot) -> Self {
        Self::RwTwistPage {
            log_words,
            page_commit: digest50_of_umem_root(&root),
            twist_root: Some(root),
        }
    }

    /// `UmemPcm.isDuplicableLeaf`: only a read-only `RoShoutPage` is shared by concurrent frames
    /// and survives the `!` sensory core; every other leaf is exclusive.
    pub fn is_persistent(&self) -> bool {
        matches!(self, Self::RoShoutPage { .. })
    }

    pub fn leaf_digest(&self) -> Digest50 {
        match self {
            Self::RwTwistPage { log_words, page_commit, .. } => {
                digest50(b"bushel.umem.leaf.rw_twist.v1", &[&[*log_words], page_commit])
            }
            Self::RoShoutPage { log_words, table_commit } => {
                digest50(b"bushel.umem.leaf.ro_shout.v1", &[&[*log_words], table_commit])
            }
            Self::ConfluentJoin { carrier_digest } => {
                digest50(b"bushel.umem.leaf.confluent.v1", &[carrier_digest])
            }
            Self::SaltedSparseMap { map_root } => {
                digest50(b"bushel.umem.leaf.salted_sparse.v1", &[map_root])
            }
            Self::SealedRegion(carrier) => {
                let d = carrier.digest();
                digest50(b"bushel.umem.leaf.sealed.v1", &[&d])
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------
// The branch hash shared with the hidden-prefix circuit
// ---------------------------------------------------------------------------------------------

/// Prefix of every branch preimage (Lean `PanZk.Bushel.PrefixSpine.nodeTag`).
pub const UMEM_NODE_TAG: &[u8] = b"PZK.UMEM.NODE/v1";
/// `TurboSHAKE256` domain byte of the branch hash (Lean `capDomain`).
pub const UMEM_HASH_DOMAIN: u8 = DOMAIN_IDEAL_ORACLE;

/// Little-endian bytes of `words`, the encoding the circuit's absorb rows read.
pub(crate) fn words_le(words: &[u64]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_le_bytes()).collect()
}

/// One-block `TurboSHAKE256(tag ++ LE bytes of the 7-word forms of digests, 0x1F)`, 50 bytes:
/// Lean `wordHash tag (d1 ++ d2 ++ ...)`.
pub(crate) fn word_hash50(tag: &[u8], parts: &[&[u64]]) -> Digest50 {
    let mut msg = tag.to_vec();
    for p in parts {
        msg.extend_from_slice(&words_le(p));
    }
    debug_assert!(msg.len() < 136, "word hash messages fit one TurboSHAKE256 block");
    let mut out = [0u8; 50];
    turboshake256(&msg, UMEM_HASH_DOMAIN, &mut out);
    out
}

/// The digest of a branch with children digests `left` and `right` (Lean `nodeHash`).
pub fn umem_node_digest(left: &Digest50, right: &Digest50) -> Digest50 {
    word_hash50(UMEM_NODE_TAG, &[&digest50_to_words(left), &digest50_to_words(right)])
}

/// The root reached from `region_root` at `prefix` through `siblings` (top level first): Lean
/// `spineRoot` with every level active.
pub fn climb_spine(prefix: &BitPrefix, siblings: &[Digest50], region_root: &Digest50) -> Option<Digest50> {
    if siblings.len() != prefix.len() {
        return None;
    }
    let mut cur = *region_root;
    for (&bit, sib) in prefix.bits().iter().zip(siblings).rev() {
        cur = if bit { umem_node_digest(sib, &cur) } else { umem_node_digest(&cur, sib) };
    }
    Some(cur)
}

// ---------------------------------------------------------------------------------------------
// PrefixRadixUmem state tree, Iris PCM (`umem_core`, `umem_op`), and blind framing
// ---------------------------------------------------------------------------------------------

/// Prefix-radix `Digest50` spatial `Umem` state tree (`PanZk.Bushel.PrefixUmem.UmemTree`).
///
/// Uses persistent `Arc`-shared branch children with cached `Digest50` roots so `root()` is
/// `O(1)` and path updates (`set_at`, `reanchor_frame`, `frame_view`) clone strictly `O(depth)`
/// nodes without deep-copying untouched subtrees.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PrefixRadixUmem {
    Empty,
    Leaf(UmemRegionSlot),
    /// `50 B` unopened sibling subtree (`BlindFrame`).
    BlindSibling(Digest50),
    Branch {
        left: Arc<PrefixRadixUmem>,
        right: Arc<PrefixRadixUmem>,
        cached_root: Digest50,
    },
}

/// One changed subtree/leaf reported by [`PrefixRadixUmem::diff_since`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UmemDiffEntry {
    pub prefix: BitPrefix,
    pub old_root: Digest50,
    pub new_root: Digest50,
    pub new_slot: Option<UmemRegionSlot>,
}

impl PrefixRadixUmem {
    pub fn branch(left: Self, right: Self) -> Self {
        Self::branch_arc(Arc::new(left), Arc::new(right))
    }

    /// Construct a `Branch` directly from persistent `Arc` children while caching its `Digest50` root.
    pub fn branch_arc(left: Arc<Self>, right: Arc<Self>) -> Self {
        let cached_root = umem_node_digest(&left.root(), &right.root());
        Self::Branch { left, right, cached_root }
    }

    pub fn root(&self) -> Digest50 {
        match self {
            Self::Empty => digest50(b"bushel.umem.empty.v1", &[]),
            Self::Leaf(slot) => slot.leaf_digest(),
            Self::BlindSibling(h) => *h,
            Self::Branch { cached_root, .. } => *cached_root,
        }
    }

    /// Mirrors `UmemPcm.pcmCore`: `!` persistent KeyKOS Sensory projection stripping every
    /// exclusive leaf down to `BlindSibling(leaf_digest)` while keeping `RoShoutPage` verbatim
    /// and preserving `self.root()`.
    pub fn sensory_core(&self) -> Self {
        match self {
            Self::Empty => Self::Empty,
            Self::BlindSibling(h) => Self::BlindSibling(*h),
            Self::Leaf(slot) if slot.is_persistent() => Self::Leaf(slot.clone()),
            Self::Leaf(slot) => Self::BlindSibling(slot.leaf_digest()),
            Self::Branch { left, right, .. } => Self::branch(left.sensory_core(), right.sensory_core()),
        }
    }

    /// Mirrors `UmemPcm.pcmOp`: Iris-style Partial Commutative Monoid composition of two partial
    /// views of a `PrefixRadixUmem` snapshot (root-preserving, exclusive on every leaf but
    /// `RoShoutPage`).
    pub fn pcm_op(&self, other: &Self) -> Result<Self, PrefixUmemError> {
        match (self, other) {
            (Self::BlindSibling(h), b) => {
                if b.root() == *h {
                    Ok(b.clone())
                } else {
                    Err(PrefixUmemError::IncompatibleViews)
                }
            }
            (a, Self::BlindSibling(h)) => {
                if a.root() == *h {
                    Ok(a.clone())
                } else {
                    Err(PrefixUmemError::IncompatibleViews)
                }
            }
            (Self::Empty, Self::Empty) => Ok(Self::Empty),
            (Self::Leaf(s1), Self::Leaf(s2)) => {
                if s1 == s2 && s1.is_persistent() {
                    Ok(Self::Leaf(s1.clone()))
                } else {
                    Err(PrefixUmemError::IncompatibleViews)
                }
            }
            (
                Self::Branch { left: l1, right: r1, .. },
                Self::Branch { left: l2, right: r2, .. },
            ) => Ok(Self::branch(l1.pcm_op(l2)?, r1.pcm_op(r2)?)),
            _ => Err(PrefixUmemError::IncompatibleViews),
        }
    }

    /// Mirrors `UmemPcm.reanchorFrame`: re-point the frame `self` (a view composing with the
    /// pre-state of an update along `active`) at the post-state `post`. Shares untouched sibling
    /// `Arc` subtrees in `O(1)` per level!
    pub fn reanchor_frame(&self, active: &BitPrefix, post: &Self) -> Option<Self> {
        fn go(f: &PrefixRadixUmem, bits: &[bool], post: &PrefixRadixUmem) -> Option<PrefixRadixUmem> {
            if let PrefixRadixUmem::BlindSibling(_) = f {
                return Some(PrefixRadixUmem::BlindSibling(post.root()));
            }
            match (bits.split_first(), f, post) {
                (
                    Some((&false, rest)),
                    PrefixRadixUmem::Branch { left: fl, right: fr, .. },
                    PrefixRadixUmem::Branch { left: pl, .. },
                ) => go(fl, rest, pl).map(|l| PrefixRadixUmem::branch_arc(Arc::new(l), Arc::clone(fr))),
                (
                    Some((&true, rest)),
                    PrefixRadixUmem::Branch { left: fl, right: fr, .. },
                    PrefixRadixUmem::Branch { right: pr, .. },
                ) => go(fr, rest, pr).map(|r| PrefixRadixUmem::branch_arc(Arc::clone(fl), Arc::new(r))),
                _ => None,
            }
        }
        go(self, active.bits(), post)
    }

    pub fn get_at(&self, prefix: &BitPrefix) -> Option<&Self> {
        let mut cur = self;
        for &bit in prefix.bits() {
            match cur {
                Self::Branch { left, right, .. } => {
                    cur = if bit { right } else { left };
                }
                Self::Empty | Self::Leaf(_) | Self::BlindSibling(_) => return None,
            }
        }
        Some(cur)
    }

    /// Persistent `O(depth)` path copy: clones only `Arc` handles of untouched sibling subtrees
    /// and caches the updated `Digest50` root at every ancestor along `prefix`.
    pub fn set_at(&self, prefix: &BitPrefix, replacement: Self) -> Result<Self, PrefixUmemError> {
        fn go(
            tree: &PrefixRadixUmem,
            bits: &[bool],
            replacement: PrefixRadixUmem,
        ) -> Result<PrefixRadixUmem, PrefixUmemError> {
            let Some((&bit, rest)) = bits.split_first() else {
                return Ok(replacement);
            };
            match tree {
                PrefixRadixUmem::Branch { left, right, .. } => {
                    if bit {
                        Ok(PrefixRadixUmem::branch_arc(
                            Arc::clone(left),
                            Arc::new(go(right, rest, replacement)?),
                        ))
                    } else {
                        Ok(PrefixRadixUmem::branch_arc(
                            Arc::new(go(left, rest, replacement)?),
                            Arc::clone(right),
                        ))
                    }
                }
                PrefixRadixUmem::Empty
                | PrefixRadixUmem::Leaf(_)
                | PrefixRadixUmem::BlindSibling(_) => Err(PrefixUmemError::PrefixNotResolvable),
            }
        }
        go(self, prefix.bits(), replacement)
    }

    pub fn blind_at(&self, prefix: &BitPrefix) -> Result<Self, PrefixUmemError> {
        let sub = self.get_at(prefix).ok_or(PrefixUmemError::PrefixNotResolvable)?;
        let h = sub.root();
        self.set_at(prefix, Self::BlindSibling(h))
    }

    /// The view of `self` that opens only the subtree at `active`: every sibling met on the way
    /// down is a `BlindSibling` of its cached `O(1)` root. Same root as `self`.
    pub fn frame_view(&self, active: &BitPrefix) -> Result<Self, PrefixUmemError> {
        fn go(tree: &PrefixRadixUmem, bits: &[bool]) -> Result<PrefixRadixUmem, PrefixUmemError> {
            let Some((&bit, rest)) = bits.split_first() else {
                return Ok(tree.clone());
            };
            let PrefixRadixUmem::Branch { left, right, .. } = tree else {
                return Err(PrefixUmemError::PrefixNotResolvable);
            };
            Ok(if bit {
                PrefixRadixUmem::branch(PrefixRadixUmem::BlindSibling(left.root()), go(right, rest)?)
            } else {
                PrefixRadixUmem::branch(go(left, rest)?, PrefixRadixUmem::BlindSibling(right.root()))
            })
        }
        go(self, active.bits())
    }

    /// The roots of the siblings met on the way down to `active`, top level first: what a
    /// [`BlindFrameSpine`] or a hidden-prefix proof carries instead of the rest of the tree.
    pub fn spine_siblings(&self, active: &BitPrefix) -> Result<Vec<Digest50>, PrefixUmemError> {
        let mut cur = self;
        let mut out = Vec::with_capacity(active.len());
        for &bit in active.bits() {
            let Self::Branch { left, right, .. } = cur else {
                return Err(PrefixUmemError::PrefixNotResolvable);
            };
            let (next, sib) = if bit { (right, left) } else { (left, right) };
            out.push(sib.root());
            cur = next;
        }
        Ok(out)
    }

    /// **`O(Δ · depth)` Spatial Merkle Diff (`diff_since`):**
    /// Compares `self` (old snapshot) against `new_tree` restricted to `frustum_scope` on `target`,
    /// returning `(diffs, nodes_visited)`:
    /// - Skips EVERY subtree whose cached 50-byte `Digest50` root is equal (`old.root() == new.root()`),
    ///   including unchanged 50 B `BlindSibling` subtrees and shared `Arc` pointers in `O(1)`!
    /// - Skips EVERY subtree spatially disjoint from `frustum_scope`'s prefix in `O(1)`!
    pub fn diff_since(
        &self,
        new_tree: &Self,
        frustum_scope: &RegionScope,
        target: Target,
    ) -> (Vec<UmemDiffEntry>, usize) {
        let scope_prefix: Option<&BitPrefix> = match frustum_scope {
            RegionScope::Any => None,
            RegionScope::Bushel(b) => {
                if target.0 != *b {
                    return (Vec::new(), 0);
                }
                None
            }
            RegionScope::Object(b, i) => {
                if target != (*b, *i) {
                    return (Vec::new(), 0);
                }
                None
            }
            RegionScope::Region { bushel_id, instance_id, prefix } => {
                if target != (*bushel_id, *instance_id) {
                    return (Vec::new(), 0);
                }
                Some(prefix)
            }
        };

        fn path_intersects_frustum(path: &[bool], scope_prefix: Option<&BitPrefix>) -> bool {
            let Some(sp) = scope_prefix else {
                return true;
            };
            let n = path.len().min(sp.len());
            path[..n] == sp.bits()[..n]
        }

        fn go(
            old: &PrefixRadixUmem,
            new: &PrefixRadixUmem,
            path: &mut Vec<bool>,
            scope_prefix: Option<&BitPrefix>,
            out: &mut Vec<UmemDiffEntry>,
            visited: &mut usize,
        ) {
            if !path_intersects_frustum(path, scope_prefix) {
                return;
            }
            *visited += 1;
            let old_r = old.root();
            let new_r = new.root();
            if old_r == new_r {
                return;
            }
            match (old, new) {
                (
                    PrefixRadixUmem::Branch { left: ol, right: or, .. },
                    PrefixRadixUmem::Branch { left: nl, right: nr, .. },
                ) => {
                    path.push(false);
                    if !Arc::ptr_eq(ol, nl) {
                        go(ol, nl, path, scope_prefix, out, visited);
                    }
                    path.pop();
                    path.push(true);
                    if !Arc::ptr_eq(or, nr) {
                        go(or, nr, path, scope_prefix, out, visited);
                    }
                    path.pop();
                }
                (_, PrefixRadixUmem::Leaf(slot)) => {
                    out.push(UmemDiffEntry {
                        prefix: BitPrefix(path.clone()),
                        old_root: old_r,
                        new_root: new_r,
                        new_slot: Some(slot.clone()),
                    });
                }
                _ => {
                    out.push(UmemDiffEntry {
                        prefix: BitPrefix(path.clone()),
                        old_root: old_r,
                        new_root: new_r,
                        new_slot: None,
                    });
                }
            }
        }

        let mut out = Vec::new();
        let mut visited = 0usize;
        let mut path = Vec::new();
        go(self, new_tree, &mut path, scope_prefix, &mut out, &mut visited);
        (out, visited)
    }

    pub fn check_frameable(
        &self,
        active: &BitPrefix,
        frame: &BitPrefix,
    ) -> Result<(), PrefixUmemError> {
        if !active.is_disjoint_from(frame) {
            return Err(PrefixUmemError::PrefixesNotDisjoint);
        }
        if self.get_at(active).is_none() || self.get_at(frame).is_none() {
            return Err(PrefixUmemError::PrefixNotResolvable);
        }
        Ok(())
    }

    pub fn apply_rw_twist_step(
        &self,
        page_prefix: &BitPrefix,
        log_words: u8,
        boundary: &TwistUmemBoundary,
    ) -> Result<Self, PrefixUmemError> {
        let expected_old = digest50_of_umem_root(&boundary.init_root);
        match self.get_at(page_prefix) {
            Some(Self::Leaf(UmemRegionSlot::RwTwistPage { log_words: lw, page_commit, .. })) => {
                if *lw != log_words || *page_commit != expected_old {
                    return Err(PrefixUmemError::PageCommitMismatch);
                }
                self.set_at(
                    page_prefix,
                    Self::Leaf(UmemRegionSlot::from_twist_root(log_words, boundary.final_root)),
                )
            }
            Some(Self::BlindSibling(_)) => {
                Err(PrefixUmemError::UnexpectedSlotKind("cannot step an unopened BlindSibling"))
            }
            Some(_) => Err(PrefixUmemError::UnexpectedSlotKind("expected RwTwistPage leaf")),
            None => Err(PrefixUmemError::PrefixNotResolvable),
        }
    }

    pub fn apply_blind_framed_floor_exit<F>(
        &self,
        floor_prefix: &BitPrefix,
        extension_prefix: &BitPrefix,
        exit_fn: F,
    ) -> Result<(Self, Vec<AssetDelta>), PrefixUmemError>
    where
        F: FnOnce(&PrefixRadixUmem) -> Result<(PrefixRadixUmem, Vec<AssetDelta>), PrefixUmemError>,
    {
        self.check_frameable(floor_prefix, extension_prefix)?;
        let blinded = self.blind_at(extension_prefix)?;
        let floor_sub = blinded
            .get_at(floor_prefix)
            .ok_or(PrefixUmemError::PrefixNotResolvable)?;
        let (next_floor, deltas) = exit_fn(floor_sub)?;
        let post_blinded = blinded.set_at(floor_prefix, next_floor)?;
        Ok((post_blinded, deltas))
    }
}

// ---------------------------------------------------------------------------------------------
// BlindFrameSpine — Bridge to UmemTwistZk and SheetpanSpineBlock
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlindSiblingOpening {
    pub sibling_prefix: BitPrefix,
    pub sibling_root: Digest50,
}

/// A step of one leaf at `active_prefix` with the rest of the tree shown only as the roots of
/// the siblings on its path (`PubLeg`: the prefix and the siblings are public; the hiding form
/// is [`crate::prefix_umem_circuit`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlindFrameSpine {
    pub target: Target,
    pub active_prefix: BitPrefix,
    pub pre_tree_root: Digest50,
    pub post_tree_root: Digest50,
    pub pre_active_slot: UmemRegionSlot,
    pub post_active_slot: UmemRegionSlot,
    pub active_twist_boundary: Option<TwistUmemBoundary>,
    /// The siblings of `active_prefix`, top level first: entry `i` is at
    /// `active_prefix.sibling_at(i)`.
    pub blind_siblings: Vec<BlindSiblingOpening>,
    pub spine_block: Option<Box<SheetpanSpineBlock>>,
}

impl BlindFrameSpine {
    /// The frame of the step from `pre` to `post` at `active` (both trees must resolve `active` to
    /// a leaf and agree everywhere off it).
    pub fn of_step(
        target: Target,
        active: &BitPrefix,
        pre: &PrefixRadixUmem,
        post: &PrefixRadixUmem,
        active_twist_boundary: Option<TwistUmemBoundary>,
    ) -> Result<Self, PrefixUmemError> {
        let leaf = |t: &PrefixRadixUmem| match t.get_at(active) {
            Some(PrefixRadixUmem::Leaf(s)) => Ok(s.clone()),
            Some(_) => Err(PrefixUmemError::UnexpectedSlotKind("active prefix is not a leaf")),
            None => Err(PrefixUmemError::PrefixNotResolvable),
        };
        let siblings = pre.spine_siblings(active)?;
        if post.spine_siblings(active)? != siblings {
            return Err(PrefixUmemError::RootMismatch("pre and post differ off the active prefix"));
        }
        let frame = Self {
            target,
            active_prefix: active.clone(),
            pre_tree_root: pre.root(),
            post_tree_root: post.root(),
            pre_active_slot: leaf(pre)?,
            post_active_slot: leaf(post)?,
            active_twist_boundary,
            blind_siblings: siblings
                .into_iter()
                .enumerate()
                .map(|(i, sibling_root)| BlindSiblingOpening {
                    sibling_prefix: active.sibling_at(i).expect("one sibling per bit"),
                    sibling_root,
                })
                .collect(),
            spine_block: None,
        };
        frame.validate_structure()?;
        Ok(frame)
    }

    pub fn statement_digest(&self) -> Digest50 {
        let pfx = self.active_prefix.canonical_bytes();
        let pre_leaf = self.pre_active_slot.leaf_digest();
        let post_leaf = self.post_active_slot.leaf_digest();
        let (tw_flag, tw_bytes) = match &self.active_twist_boundary {
            Some(b) => ([1u8], b.to_bytes()),
            None => ([0u8], Vec::new()),
        };
        let mut sib_bytes = Vec::new();
        sib_bytes.extend_from_slice(&(self.blind_siblings.len() as u64).to_le_bytes());
        for s in &self.blind_siblings {
            sib_bytes.extend_from_slice(&s.sibling_prefix.canonical_bytes());
            sib_bytes.extend_from_slice(&s.sibling_root);
        }
        let (sb_flag, sb_bytes): ([u8; 1], Vec<u8>) = match &self.spine_block {
            Some(b) => ([1u8], b.step.stmt.to_bytes().to_vec()),
            None => ([0u8], Vec::new()),
        };
        digest50(
            b"bushel.umem.blind_frame_spine.v1",
            &[
                &words_bytes(&[self.target.0, self.target.1]),
                &pfx,
                &self.pre_tree_root,
                &self.post_tree_root,
                &pre_leaf,
                &post_leaf,
                &tw_flag,
                &tw_bytes,
                &sib_bytes,
                &sb_flag,
                &sb_bytes,
            ],
        )
    }

    /// Accept iff the siblings are exactly those of `active_prefix` (one per bit, top level
    /// first), climbing the pre-slot and the post-slot through the SAME siblings gives
    /// `pre_tree_root` and `post_tree_root` (every unopened subtree is unchanged), and any Twist
    /// boundary moves the active `RwTwistPage` from its init root to its final root.
    pub fn validate_structure(&self) -> Result<(), PrefixUmemError> {
        if self.blind_siblings.len() != self.active_prefix.len() {
            return Err(PrefixUmemError::RootMismatch("one blind sibling per prefix bit"));
        }
        for (i, sib) in self.blind_siblings.iter().enumerate() {
            if !self.active_prefix.is_disjoint_from(&sib.sibling_prefix) {
                return Err(PrefixUmemError::PrefixesNotDisjoint);
            }
            if self.active_prefix.sibling_at(i).as_ref() != Some(&sib.sibling_prefix) {
                return Err(PrefixUmemError::RootMismatch("blind sibling is not on the active path"));
            }
        }
        let roots: Vec<Digest50> = self.blind_siblings.iter().map(|s| s.sibling_root).collect();
        let climb = |slot: &UmemRegionSlot| climb_spine(&self.active_prefix, &roots, &slot.leaf_digest());
        if climb(&self.pre_active_slot) != Some(self.pre_tree_root) {
            return Err(PrefixUmemError::RootMismatch("pre-slot does not climb to pre_tree_root"));
        }
        if climb(&self.post_active_slot) != Some(self.post_tree_root) {
            return Err(PrefixUmemError::RootMismatch("post-slot does not climb to post_tree_root"));
        }
        if let Some(boundary) = &self.active_twist_boundary {
            match (&self.pre_active_slot, &self.post_active_slot) {
                (
                    UmemRegionSlot::RwTwistPage { log_words: lw1, page_commit: c1, .. },
                    UmemRegionSlot::RwTwistPage { log_words: lw2, page_commit: c2, .. },
                ) => {
                    if lw1 != lw2
                        || *c1 != digest50_of_umem_root(&boundary.init_root)
                        || *c2 != digest50_of_umem_root(&boundary.final_root)
                    {
                        return Err(PrefixUmemError::PageCommitMismatch);
                    }
                }
                _ => {
                    return Err(PrefixUmemError::UnexpectedSlotKind(
                        "active_twist_boundary requires RwTwistPage pre/post slots",
                    ));
                }
            }
        }
        Ok(())
    }

    /// [`Self::validate_structure`] under its `PubLeg` name: the host-side climb.
    pub fn verify_climb(&self) -> Result<(), PrefixUmemError> {
        self.validate_structure()
    }
}

pub trait BlindFrameVerifier {
    fn verify_blind_frame(&self, frame: &BlindFrameSpine) -> Result<(), PrefixUmemError>;
}

/// Unified `Umem` Merkle transition certificate welding the public [`BlindFrameSpine`] path
/// and the zero-knowledge hidden-prefix [`PrivSpineCircuit`] (`prefix_spine_d4.slbc`) path
/// under ONE canonical verifier surface (closing `F-1`).
#[derive(Clone, Debug)]
pub enum VerifiedUmemTransition {
    PublicClimb(BlindFrameSpine),
    HiddenPrivSpine {
        target: Target,
        statement: PrivSpineStatement,
        context: Vec<u8>,
        profile: BinZkProfile,
        mode: ZkPcsMode,
        proof: Box<SlabCircuitProof>,
    },
}

impl VerifiedUmemTransition {
    pub fn target(&self) -> Target {
        match self {
            Self::PublicClimb(s) => s.target,
            Self::HiddenPrivSpine { target, .. } => *target,
        }
    }

    pub fn pre_root(&self) -> Digest50 {
        match self {
            Self::PublicClimb(s) => s.pre_tree_root,
            Self::HiddenPrivSpine { statement, .. } => statement.pre_tree_root,
        }
    }

    pub fn post_root(&self) -> Digest50 {
        match self {
            Self::PublicClimb(s) => s.post_tree_root,
            Self::HiddenPrivSpine { statement, .. } => statement.post_tree_root,
        }
    }

    /// Cryptographically verify the Merkle transition (host climb for `PublicClimb`, real
    /// `PrivSpineCircuit::verify` over `PREFIX_SPINE_D4_SLBC` for `HiddenPrivSpine`).
    pub fn verify(&self) -> Result<(), PrefixUmemError> {
        match self {
            Self::PublicClimb(spine) => spine.verify_climb(),
            Self::HiddenPrivSpine { statement, context, profile, mode, proof, .. } => {
                let circuit = PrivSpineCircuit::load()
                    .map_err(|e| PrefixUmemError::VerifierRejected(format!("{e}")))?;
                circuit
                    .verify(statement, context, *profile, *mode, proof)
                    .map_err(|e| PrefixUmemError::VerifierRejected(format!("{e}")))
            }
        }
    }
}

/// Concrete [`BlindFrameVerifier`] implementation verifying both `BlindFrameSpine::verify_climb`
/// and (via [`Self::verify_transition`]) hidden [`PrivSpineCircuit`] proofs.
#[derive(Clone, Copy, Debug, Default)]
pub struct CanonicalBlindFrameVerifier;

impl BlindFrameVerifier for CanonicalBlindFrameVerifier {
    fn verify_blind_frame(&self, frame: &BlindFrameSpine) -> Result<(), PrefixUmemError> {
        frame.verify_climb()
    }
}

impl CanonicalBlindFrameVerifier {
    pub fn verify_transition(
        &self,
        transition: &VerifiedUmemTransition,
    ) -> Result<(), PrefixUmemError> {
        transition.verify()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_tree() -> PrefixRadixUmem {
        let floor_ram = UmemRegionSlot::from_twist_root(10, UmemRoot::D32([0x11; 32]));
        let ext_inbox = UmemRegionSlot::ConfluentJoin { carrier_digest: [0x22; 50] };
        let ext_rom = UmemRegionSlot::RoShoutPage { log_words: 8, table_commit: [0x33; 50] };
        PrefixRadixUmem::branch(
            PrefixRadixUmem::Leaf(floor_ram),
            PrefixRadixUmem::branch(
                PrefixRadixUmem::Leaf(ext_inbox),
                PrefixRadixUmem::Leaf(ext_rom),
            ),
        )
    }

    fn boundary() -> TwistUmemBoundary {
        TwistUmemBoundary { init_root: UmemRoot::D32([0x11; 32]), final_root: UmemRoot::D32([0x44; 32]) }
    }

    #[test]
    fn iris_pcm_core_strips_exclusive_keeps_ro_and_preserves_root() {
        let tree = sample_tree();
        let core = tree.sensory_core();
        assert_eq!(core.root(), tree.root());
        assert_eq!(core.sensory_core(), core);
        assert_eq!(core.pcm_op(&tree).unwrap(), tree);
        assert!(matches!(
            core.get_at(&BitPrefix::from_bits([false])),
            Some(PrefixRadixUmem::BlindSibling(_))
        ));
        assert!(matches!(
            core.get_at(&BitPrefix::from_bits([true, true])),
            Some(PrefixRadixUmem::Leaf(UmemRegionSlot::RoShoutPage { .. }))
        ));
        // Duplicate exclusive ownership is rejected by the PCM.
        assert_eq!(tree.pcm_op(&tree), Err(PrefixUmemError::IncompatibleViews));
        // `isDuplicableLeaf`: an opaque sealed region is exclusive like every leaf but a ROM page.
        let sealed = PrefixRadixUmem::Leaf(UmemRegionSlot::SealedRegion(SealCarrier {
            functor: SealFunctor::OpaqueFrame,
            regime: CertRegime::ZkProof,
            payload_commit: [7; 50],
            aux_witness_digest: None,
        }));
        assert_eq!(sealed.pcm_op(&sealed), Err(PrefixUmemError::IncompatibleViews));
        assert!(matches!(sealed.sensory_core(), PrefixRadixUmem::BlindSibling(_)));
    }

    #[test]
    fn blind_frame_preserves_roots_and_forbids_subpage_framing() {
        let tree = sample_tree();
        let p_floor = BitPrefix::from_bits([false]);
        let p_ext = BitPrefix::from_bits([true]);
        let p_sub_ram = BitPrefix::from_bits([false, false]);

        assert!(tree.check_frameable(&p_floor, &p_ext).is_ok());
        assert_eq!(tree.check_frameable(&p_sub_ram, &p_ext), Err(PrefixUmemError::PrefixNotResolvable));
        let post_full = tree.apply_rw_twist_step(&p_floor, 10, &boundary()).unwrap();
        let (exit_tree, _) = tree
            .apply_blind_framed_floor_exit(&p_floor, &p_ext, |floor_sub| {
                let next = floor_sub.apply_rw_twist_step(&BitPrefix::root(), 10, &boundary())?;
                Ok((next, vec![AssetDelta { asset: 7, delta: 10 }]))
            })
            .unwrap();
        assert_eq!(exit_tree.root(), post_full.root());
    }

    #[test]
    fn reanchored_frame_composes_with_the_post_state_and_keeps_every_disjoint_region() {
        let tree = sample_tree();
        let p_floor = BitPrefix::from_bits([false]);
        // The owner of the floor page and a frame holding the extension, composing to `tree`.
        let owner = tree.blind_at(&BitPrefix::from_bits([true])).unwrap();
        let frame = tree.blind_at(&p_floor).unwrap();
        assert_eq!(owner.pcm_op(&frame).unwrap(), tree);

        let owner_post = owner.apply_rw_twist_step(&p_floor, 10, &boundary()).unwrap();
        // The stale frame no longer composes; the reanchored one does, to the full post-state.
        assert_eq!(owner_post.pcm_op(&frame), Err(PrefixUmemError::IncompatibleViews));
        let frame_post = frame.reanchor_frame(&p_floor, &owner_post).unwrap();
        assert_eq!(frame_post.root(), owner_post.root());
        let full_post = owner_post.pcm_op(&frame_post).unwrap();
        assert_eq!(full_post, tree.apply_rw_twist_step(&p_floor, 10, &boundary()).unwrap());
        for disjoint in [BitPrefix::from_bits([true]), BitPrefix::from_bits([true, false])] {
            assert_eq!(frame_post.get_at(&disjoint), frame.get_at(&disjoint));
            assert_eq!(full_post.get_at(&disjoint), tree.get_at(&disjoint));
        }
    }

    #[test]
    fn a_blind_frame_spine_climbs_both_slots_through_the_same_siblings() {
        let tree = sample_tree();
        let p_rom = BitPrefix::from_bits([true, false]);
        let view = tree.frame_view(&p_rom).unwrap();
        assert_eq!(view.root(), tree.root());
        let post = tree
            .set_at(&p_rom, PrefixRadixUmem::Leaf(UmemRegionSlot::ConfluentJoin { carrier_digest: [0x23; 50] }))
            .unwrap();
        let frame = BlindFrameSpine::of_step((9, 1), &p_rom, &tree, &post, None).unwrap();
        frame.verify_climb().unwrap();
        assert_eq!(frame.blind_siblings.len(), 2);

        // A sibling, a slot or a root that does not climb is refused.
        let mut bad = frame.clone();
        bad.blind_siblings[0].sibling_root[0] ^= 1;
        assert!(matches!(bad.verify_climb(), Err(PrefixUmemError::RootMismatch(_))));
        let mut bad = frame.clone();
        bad.post_tree_root = tree.root();
        assert!(matches!(bad.verify_climb(), Err(PrefixUmemError::RootMismatch(_))));
        let mut bad = frame.clone();
        bad.blind_siblings.swap(0, 1);
        assert!(bad.verify_climb().is_err());
        // A step that also changed a sibling has no frame.
        let both = post
            .set_at(&BitPrefix::from_bits([false]), PrefixRadixUmem::Empty)
            .unwrap();
        assert!(BlindFrameSpine::of_step((9, 1), &p_rom, &tree, &both, None).is_err());
    }

    #[test]
    fn arc_persistent_set_at_shares_subtrees_and_diff_since_is_o_delta_depth() {
        // Build a balanced depth-6 tree (64 leaves) and verify O(depth) Arc sharing + O(Δ·depth) diff.
        fn build_balanced(depth: usize, seed: u8) -> PrefixRadixUmem {
            if depth == 0 {
                PrefixRadixUmem::Leaf(UmemRegionSlot::ConfluentJoin {
                    carrier_digest: [seed; 50],
                })
            } else {
                PrefixRadixUmem::branch(
                    build_balanced(depth - 1, seed.wrapping_mul(3).wrapping_add(1)),
                    build_balanced(depth - 1, seed.wrapping_mul(5).wrapping_add(2)),
                )
            }
        }
        let tree0 = build_balanced(6, 7);
        let target_pfx = BitPrefix::from_bits([false, true, false, true, false, true]);
        let tree1 = tree0
            .set_at(
                &target_pfx,
                PrefixRadixUmem::Leaf(UmemRegionSlot::ConfluentJoin {
                    carrier_digest: [0xEE; 50],
                }),
            )
            .unwrap();

        // Untouched right half (`[true]`) MUST share the exact same `Arc` pointer (zero deep clone)!
        if let (
            PrefixRadixUmem::Branch { right: r0, .. },
            PrefixRadixUmem::Branch { right: r1, .. },
        ) = (&tree0, &tree1)
        {
            assert!(Arc::ptr_eq(r0, r1), "untouched sibling subtree must share Arc");
        } else {
            panic!("expected branches");
        }

        // `diff_since` over full scope visits strictly O(depth) nodes (~7), NOT 127!
        let (diffs, visited) = tree0.diff_since(&tree1, &RegionScope::Any, (1, 1));
        assert_eq!(diffs.len(), 1);
        assert_eq!(diffs[0].prefix, target_pfx);
        assert!(visited <= 14, "expected O(depth) visited nodes, got {visited}");

        // Frustum-scoped `diff_since` on disjoint right subtree (`[true]`) visits 0 changed entries!
        let right_frustum = RegionScope::Region {
            bushel_id: 1,
            instance_id: 1,
            prefix: BitPrefix::from_bits([true]),
        };
        let (right_diffs, right_visited) = tree0.diff_since(&tree1, &right_frustum, (1, 1));
        assert!(right_diffs.is_empty());
        assert!(right_visited <= 2);

        // BlindSibling unchanged subtree is skipped in O(1)!
        let blinded0 = tree0.blind_at(&BitPrefix::from_bits([true])).unwrap();
        let blinded1 = tree1.blind_at(&BitPrefix::from_bits([true])).unwrap();
        assert_eq!(blinded0.root(), tree0.root());
        assert_eq!(blinded1.root(), tree1.root());
        let (blind_diffs, blind_visited) = blinded0.diff_since(&blinded1, &RegionScope::Any, (1, 1));
        assert_eq!(blind_diffs.len(), 1);
        assert_eq!(blind_diffs[0].prefix, target_pfx);
        assert!(blind_visited <= 14);
    }
}
