//! Zero-Chain P2P CapTP / OCapN & Project Xanadu Multiverse Vat Mesh.
//!
//! Mirrors the mechanized Lean 4 theorems in `PanZk.Bushel.CapTpVatMesh` (`#assert_std_axioms`)
//! and composes four existing `panzk-zkvm` / `dreggference-wire` primitives with **zero
//! blockchain**:
//!
//! 1. **Positional-to-Epistemic Vat Boundary (`Φ`) & Transitive Revocable Membranes:**
//!    Each [`CapTpVat`] hosts multiple [`PrefixRadixUmem`] cells plus a positional [`CapTable`] so
//!    intra-vat calls run natively at bare-metal speed. Crossing a vat boundary applies `Φ` to
//!    produce self-certifying [`SwissCap`] descriptors bound to `48 B` `DRGLINK/BUS/v1` ports
//!    ([`crate::drglink_bus_commit48`]). Any capability exported, passed as an argument, returned
//!    out of an invocation, or handed off through a membrane automatically inherits the full
//!    transitive [`MembraneId`] stack; [`MembraneRegistry::revoke_membrane`] severs the entire
//!    transitive capability subgraph in `O(1)`. Three-party [`WormholeHandoffCert`] (CapTP
//!    `ThirdPartyHandoff`) lets Vat A introduce Vat B directly to Vat C via post-quantum
//!    `ML-DSA-44` signatures (plus optional `Qrom148` `DagPcd` binding) so Vat A drops out of the
//!    call path while preserving attenuation and all transitive membranes.
//! 2. **1-RTT [`ZkPromise`] Pipelining (`a <- b() <- c()`) Folded via `Qrom148` `DagPcd`:**
//!    [`CapTpVat::send_eventual`] immediately allocates an unresolved [`ZkPromise`] pinned to a
//!    `DRGLINK/BUS/v1` port without waiting for Vat B; [`CapTpVat::pipeline_send`] immediately
//!    emits an open-ingress turn to Vat C in the **same 1 RTT**. Once Vat B resolves `C_p1` and
//!    Vat C executes on the resolved port, [`DagPcdEngine`] under
//!    [`DagPcdSecurityBudget::ZERO_LOSS_128_1M`] (`Qrom148`, `>= 148`-bit per-node QROM headroom
//!    for `<= 2^20`-node causal cones) folds the 3-vat causal diamond into **one constant-size
//!    receipt** ([`PipelinedDiamondReceipt`]) verified locally by any 4th peer in milliseconds.
//! 3. **Project Xanadu Content-Addressed Transclusion & `TurboSHAKE12` `PayWord` Micro-Royalties:**
//!    A cell in Vat B transcludes immutable persistent (`PrefixRadixUmem::sensory_core`) subtrees
//!    authored by Vat A via `50 B` `Digest50` Merkle root sharing, automatically streaming `108 B`
//!    `DTIK0001` `DRGPAYW/v1` `TurboSHAKE12` (`Keccak-p[1600,12]`) micro-royalty ticks
//!    ([`ShieldedPayWordPayer`] / [`ShieldedPayWordVerifier`]).
//! 4. **`O(1)` Multiverse Timeline Fork (`50 B` Copy-on-Write) & Law-Checked Border Wormhole:**
//!    [`MultiverseStore::fork_universe`] forks any world `PrefixRadixUmem` root into independent
//!    timelines in `O(1)` (`50 B` root copy-on-write with structural sharing). A
//!    [`WormholeBorderMembrane`] admits an item/avatar from `Universe_B` into `Universe_A` **iff**
//!    the border membrane is live and the item's `Qrom148` `DagPcd` causal cone proves every
//!    ancestor turn back to the shared fork ancestor obeyed `ConservationOfMatterFloor`
//!    (`cumulative_violation == 0`, rejecting creative-mode infinite-spawn items and multi-hop
//!    laundering attempts deterministically at the border).

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use dreggference_wire::mldsa44::{MLDSA44_PK_LEN, MLDSA44_SIG_LEN, mldsa44_verify};
use dreggference_wire::pool5_payword::{
    Pool5PayWordChannelTerms, Pool5PayWordError, ShieldedPayWordVerifier, payword_step_ts12,
};
use dreggference_wire::tab_voucher::{TabTickFrame, TabTickVoucher};
use dsig_field::keccak::turboshake256;
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::sha256;

use crate::bushel_host::{
    AuthGrant, CapRefusal, CapTable, Digest50, PrincipalId, Target, words_bytes,
};
use crate::dag_pcd::{
    DAG_PCD_BUS_SCHEMA, DagPcdCertificate, DagPcdEngine, DagPcdError, DagPcdNode, DagPcdPayload,
    DagPcdPrivateOpening, DagPcdSecurityBudget, drglink_commit48,
};
use crate::prefix_umem::{
    BitPrefix, BlindFrameSpine, PrefixRadixUmem, PrefixUmemError, RegionScope, UmemRegionSlot,
    umem_node_digest,
};
use crate::soonvar::full_membrane_stack_root;
use crate::zolean::{BusPortDir, ZoleanBusPort, ZoleanBusWitness};
use crate::{drglink_bus_commit48, fresh_zk_seed, ts12};

/// Unique peer-to-peer Vat identifier (no global registry required).
pub type VatId = u64;
/// Cell identifier hosted inside a [`CapTpVat`].
pub type CellId = u64;
/// Identifier of a Mark Miller transitive revocable membrane.
pub type MembraneId = u64;
/// Identifier of a 1-RTT [`ZkPromise`] handle.
pub type PromiseId = u64;
/// Identifier of a copy-on-write multiverse timeline.
pub type UniverseId = u64;
/// 256-bit unguessable CapTP / OCapN Swiss number.
pub type SwissNumber = [u8; 32];

/// Canonical `DRGLINK/BUS/v1` schema for exported [`SwissCap`] boundary descriptors (`"SWISSCAP"` LE).
pub const CAPTP_SWISS_BUS_SCHEMA: u64 = 0x5041_4353_5349_5753;
/// Canonical `DRGLINK/BUS/v1` schema for 3-party [`WormholeHandoffCert`] descriptors (`"WRMHANDO"` LE).
pub const CAPTP_HANDOFF_BUS_SCHEMA: u64 = 0x4F44_4E41_484D_5257;
/// `DagPcd` verification domain for 1-RTT [`ZkPromise`] pipelining (`"ZKPROM01"` LE).
pub const CAPTP_PROMISE_VK_DOMAIN: u64 = 0x3130_4D4F_5250_4B5A;
/// `DagPcd` verification domain for `ConservationOfMatterFloor`-obeying multiverse timelines (`"CONSERV1"` LE).
pub const VK_CONSERVATION_FLOOR_DOMAIN: u64 = 0x3156_5245_534E_4F43;
/// `DagPcd` verification domain for creative-mode / non-conserving timelines (`"CREATIV1"` LE).
pub const VK_CREATIVE_SPAWN_DOMAIN: u64 = 0x3156_4954_4145_5243;
/// `DagPcd` verification domain for ZK-bound 3-party `WormholeHandoff` certificates (`"WHANDOF1"` LE).
pub const VK_WORMHOLE_HANDOFF_DOMAIN: u64 = 0x3146_4F44_4E41_4857;
/// Post-quantum FIPS 204 ML-DSA-44 context string for 3-party `WormholeHandoff` signatures.
pub const WORMHOLE_HANDOFF_MLDSA_CTX: &[u8] = b"panzk-captp/wormhole-handoff/v1";

const CAPTP_HASH_DOMAIN: u8 = 0x1F;

/// Errors raised by the P2P CapTP Vat mesh, transitive membranes, 1-RTT promise pipelining,
/// Project Xanadu transclusion, or multiverse wormhole borders.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CapTpError {
    Cap(CapRefusal),
    Umem(PrefixUmemError),
    DagPcd(DagPcdError),
    PayWord(Pool5PayWordError),
    CellNotFound(CellId),
    MembraneNotFound(MembraneId),
    MembraneAlreadyExists(MembraneId),
    MembraneRevoked(MembraneId),
    MembraneStripped(MembraneId),
    SwissCapUnknown,
    SwissCapBusMismatch,
    WrongHostVat { expected: VatId, got: VatId },
    AttenuationViolation(&'static str),
    RegionScopeViolation,
    HandoffRejected(&'static str),
    HandoffReplay,
    PromiseIdExhausted,
    PromiseUnknown(PromiseId),
    PromiseAlreadyResolved(PromiseId),
    PromisePortMismatch,
    PromiseOutputMismatch,
    PromiseNotResolved(PromiseId),
    TransclusionRequiresPersistentSensory,
    TransclusionDigestMismatch,
    TransclusionNotFound(Digest50),
    XanaduChannelTooLarge { requested: u64, max: u64 },
    WormholeRefused(WormholeRefusal),
    Entropy(String),
    SigningFailed,
}

/// Typed refusal reasons emitted by [`WormholeBorderMembrane::admit_crossing`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WormholeRefusal {
    BorderMembraneRevoked(MembraneId),
    ForeignPhysicsDomain { expected: u64, got: u64 },
    ConservationFloorViolated { cumulative_violation: u64 },
    AncestorAnchorMismatch,
    DisconnectedCausalCone,
    CrossingReplay,
    MissingOrSpentCraftInput,
    ItemBindingMismatch(&'static str),
    UnbalancedItemCraft { consumed_mass: u64, produced_mass: u64 },
    InvalidCausalCone(DagPcdError),
    InvalidBlindFrame(PrefixUmemError),
}

impl From<CapRefusal> for CapTpError {
    fn from(e: CapRefusal) -> Self {
        Self::Cap(e)
    }
}

impl From<PrefixUmemError> for CapTpError {
    fn from(e: PrefixUmemError) -> Self {
        Self::Umem(e)
    }
}

impl From<DagPcdError> for CapTpError {
    fn from(e: DagPcdError) -> Self {
        Self::DagPcd(e)
    }
}

impl From<Pool5PayWordError> for CapTpError {
    fn from(e: Pool5PayWordError) -> Self {
        Self::PayWord(e)
    }
}

fn sample_bytes32(domain: &[u8], caller_entropy: [u8; 32]) -> Result<[u8; 32], CapTpError> {
    fresh_zk_seed(domain, caller_entropy).map_err(|e| CapTpError::Entropy(e.to_string()))
}

fn sample_words4(domain: &[u8], caller_entropy: [u8; 32]) -> Result<[u64; 4], CapTpError> {
    let seed = sample_bytes32(domain, caller_entropy)?;
    let mut rng = XofRng::from_seed(seed);
    Ok(core::array::from_fn(|_| rng.next_u64()))
}

fn digest32_ts(tag: &[u8], parts: &[&[u8]]) -> [u8; 32] {
    let mut buf = Vec::with_capacity(tag.len() + 64);
    buf.extend_from_slice(&(tag.len() as u64).to_le_bytes());
    buf.extend_from_slice(tag);
    for p in parts {
        buf.extend_from_slice(&(p.len() as u64).to_le_bytes());
        buf.extend_from_slice(p);
    }
    let mut out = [0u8; 32];
    turboshake256(&buf, CAPTP_HASH_DOMAIN, &mut out);
    out
}

fn first_u64_le(bytes: &[u8]) -> u64 {
    let mut arr = [0u8; 8];
    arr.copy_from_slice(&bytes[..8]);
    u64::from_le_bytes(arr)
}

fn bytes32_to_words4(b: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
}

/// Deduplicated order-preserving union of membrane stacks (`a ∪ b`), ensuring no outer membrane is
/// ever dropped during boundary crossings, call returns, promise pipelining, or 3-party handoffs.
pub fn merge_membrane_stacks(base: &[MembraneId], added: &[MembraneId]) -> Vec<MembraneId> {
    let mut out = Vec::with_capacity(base.len() + added.len());
    for &m in base.iter().chain(added.iter()) {
        if !out.contains(&m) {
            out.push(m);
        }
    }
    out
}

/// Cryptographic signer abstraction for post-quantum FIPS 204 `ML-DSA-44` 3-party handoffs.
pub trait WormholeSigner {
    fn public_key(&self) -> [u8; MLDSA44_PK_LEN];
    fn sign(&self, msg: &[u8], ctx: &[u8]) -> Result<[u8; MLDSA44_SIG_LEN], CapTpError>;
}

/// Real post-quantum FIPS 204 `ML-DSA-44` vat signer backed by `dsig_mldsa`.
#[cfg(any(test, feature = "cap-fold"))]
pub struct MlDsa44VatSigner {
    pk: [u8; MLDSA44_PK_LEN],
    sk: dsig_mldsa::MlDsaSigningKey,
}

#[cfg(any(test, feature = "cap-fold"))]
impl MlDsa44VatSigner {
    pub fn from_seed(seed: [u8; 32]) -> Self {
        let (pk_vec, sk) =
            dsig_mldsa::ml_dsa_keygen_from_seed(dsig_mldsa::MlDsaLevel::MlDsa44, &seed);
        let pk: [u8; MLDSA44_PK_LEN] = pk_vec
            .try_into()
            .expect("FIPS 204 ML-DSA-44 public key is 1312 bytes");
        Self { pk, sk }
    }

    pub fn pk_hash(&self) -> [u8; 32] {
        sha256(&self.pk)
    }
}

#[cfg(any(test, feature = "cap-fold"))]
impl WormholeSigner for MlDsa44VatSigner {
    fn public_key(&self) -> [u8; MLDSA44_PK_LEN] {
        self.pk
    }

    fn sign(&self, msg: &[u8], ctx: &[u8]) -> Result<[u8; MLDSA44_SIG_LEN], CapTpError> {
        let sig_vec = dsig_mldsa::ml_dsa_sign_deterministic(&self.sk, msg, ctx)
            .ok_or(CapTpError::SigningFailed)?;
        sig_vec.try_into().map_err(|_| CapTpError::SigningFailed)
    }
}

// ================================================================================================
// 1. Positional-to-Epistemic Vat Boundary (Φ), Transitive Revocable Membranes, & WormholeHandoff
// ================================================================================================

/// Metadata record for a Mark Miller transitive revocable membrane.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MembraneRecord {
    pub membrane_id: MembraneId,
    pub controller_vat: VatId,
    pub revoked: bool,
    pub policy_digest: Digest50,
}

/// `O(1)` revocation registry for Mark Miller transitive membranes across peer vats.
///
/// Revoking a membrane flips a **single** boolean (`revoked = true`), immediately severing EVERY
/// capability, promise, and 3-party handoff carrying that [`MembraneId`] anywhere in its
/// transitive `membrane_stack`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MembraneRegistry {
    records: BTreeMap<MembraneId, MembraneRecord>,
}

impl MembraneRegistry {
    pub fn new() -> Self {
        Self::default()
    }

    /// Create a fresh active membrane controlled by `controller_vat`.
    pub fn create_membrane(
        &mut self,
        membrane_id: MembraneId,
        controller_vat: VatId,
        policy_digest: Digest50,
    ) -> Result<(), CapTpError> {
        if self.records.contains_key(&membrane_id) {
            return Err(CapTpError::MembraneAlreadyExists(membrane_id));
        }
        self.records.insert(
            membrane_id,
            MembraneRecord {
                membrane_id,
                controller_vat,
                revoked: false,
                policy_digest,
            },
        );
        Ok(())
    }

    /// Sever `membrane_id` and its entire transitive capability subgraph in **`O(1)`**!
    pub fn revoke_membrane(&mut self, membrane_id: MembraneId) -> Result<(), CapTpError> {
        let rec = self
            .records
            .get_mut(&membrane_id)
            .ok_or(CapTpError::MembraneNotFound(membrane_id))?;
        rec.revoked = true;
        Ok(())
    }

    /// True iff `membrane_id` exists and has not been revoked.
    pub fn is_live(&self, membrane_id: MembraneId) -> bool {
        self.records.get(&membrane_id).is_some_and(|r| !r.revoked)
    }

    /// Verify every membrane in `stack` is registered and live.
    pub fn check_stack_live(&self, stack: &[MembraneId]) -> Result<(), CapTpError> {
        for &m in stack {
            match self.records.get(&m) {
                None => return Err(CapTpError::MembraneNotFound(m)),
                Some(rec) if rec.revoked => return Err(CapTpError::MembraneRevoked(m)),
                Some(_) => {}
            }
        }
        Ok(())
    }

    pub fn get(&self, membrane_id: MembraneId) -> Option<&MembraneRecord> {
        self.records.get(&membrane_id)
    }
}

/// Self-certifying epistemic capability descriptor produced by the positional-to-epistemic boundary
/// functor `Φ` when a positional [`CapTable`] capability crosses a [`CapTpVat`] boundary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SwissCap {
    pub swiss_num: SwissNumber,
    pub host_vat: VatId,
    pub cell_id: CellId,
    pub target: Target,
    pub region_scope: RegionScope,
    pub grant: AuthGrant,
    /// Transitive chain of [`MembraneId`] boundaries crossed by this capability (never stripped).
    pub membrane_stack: Vec<MembraneId>,
    /// Salted `48 B` `DRGLINK/BUS/v1` `Export` commitment binding this capability descriptor.
    pub bus_port: ZoleanBusPort,
}

impl SwissCap {
    /// Domain-separated `32 B` hash of the secret Swiss number (used in handoff certificates so the
    /// raw Swiss number is never exposed to third parties).
    pub fn swiss_hash(&self) -> [u8; 32] {
        digest32_ts(b"captp.swiss_hash.v1", &[&self.host_vat.to_le_bytes(), &self.swiss_num])
    }

    /// Verify this capability's `DRGLINK/BUS/v1` port commitment against its private `bus_salt`
    /// over the COMPLETE canonical 256-bit descriptor hash (`M-1`: zero 64-bit truncation!).
    pub fn verify_bus_port(&self, bus_salt: [u64; 4]) -> bool {
        let payload = swiss_cap_bus_payload(
            self.host_vat,
            self.cell_id,
            self.target,
            &self.region_scope,
            &self.grant,
            &self.swiss_hash(),
            &self.membrane_stack,
        );
        let expected = drglink_bus_commit48(CAPTP_SWISS_BUS_SCHEMA, payload, bus_salt);
        self.bus_port.direction == BusPortDir::Export
            && self.bus_port.schema == CAPTP_SWISS_BUS_SCHEMA
            && self.bus_port.commit == expected
    }
}

/// Complete 256-bit (`4 x u64`) canonical `SwissCap` descriptor commitment binding `host_vat`,
/// `cell_id`, `target`, `region_scope`, `grant`, full 256-bit `swiss_hash`, AND full 256-bit
/// `full_membrane_stack_root` (closing `M-1` — zero 64-bit truncation or omitted authority fields!).
fn swiss_cap_bus_payload(
    host_vat: VatId,
    cell_id: CellId,
    target: Target,
    region_scope: &RegionScope,
    grant: &AuthGrant,
    swiss_hash: &[u8; 32],
    membranes: &[MembraneId],
) -> [u64; 4] {
    let scope_bytes = region_scope.canonical_bytes();
    let grant_bytes = grant.bytes();
    let mem_root = full_membrane_stack_root(membranes);
    let full_digest = digest32_ts(
        b"captp.swiss_cap.descriptor.v2",
        &[
            &host_vat.to_le_bytes(),
            &cell_id.to_le_bytes(),
            &target.bytes(),
            &scope_bytes,
            &grant_bytes,
            swiss_hash,
            &mem_root,
        ],
    );
    bytes32_to_words4(&full_digest)
}

/// Exporter-side record keeping the mapping from a public epistemic [`SwissCap`] back to the vat's
/// internal positional [`CapTable`] slot and private `DRGLINK/BUS/v1` opening salt.
#[derive(Clone, Debug, PartialEq, Eq)]
struct ExportEntry {
    local_actor: PrincipalId,
    local_slot: u32,
    cap: SwissCap,
    bus_salt: [u64; 4],
}

/// A cell hosted inside a [`CapTpVat`], backed by a spatial [`PrefixRadixUmem`] state tree.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VatCell {
    pub cell_id: CellId,
    pub target: Target,
    pub tree: PrefixRadixUmem,
    /// Mounted Project Xanadu content-addressed citations indexed by their disjoint [`BitPrefix`].
    pub mounted_xanadu: BTreeMap<BitPrefix, XanaduCitation>,
}

/// Signed `HandoffGive` certificate issued by Vat A (`introducer_vat`) to introduce Vat B
/// (`receiver_vat`) directly to Vat C (`target_vat`) under CapTP `ThirdPartyHandoff`.
#[derive(Clone, Debug)]
pub struct WormholeHandoffGive {
    pub handoff_id: [u8; 32],
    pub introducer_vat: VatId,
    pub receiver_vat: VatId,
    pub target_vat: VatId,
    pub source_swiss_hash: [u8; 32],
    pub attenuated_grant: AuthGrant,
    pub attenuated_scope: RegionScope,
    /// Union of `cap_ac.membrane_stack`, `cap_ab.membrane_stack`, and any extra membranes.
    pub inherited_membranes: Vec<MembraneId>,
    pub receiver_pk_hash: [u8; 32],
    pub handoff_bus_port: ZoleanBusPort,
    pub introducer_pk: [u8; MLDSA44_PK_LEN],
    pub introducer_sig: [u8; MLDSA44_SIG_LEN],
    /// Optional `Qrom148` `DagPcdCertificate` binding the handoff in zero knowledge.
    pub pcd_cert: Option<Box<DagPcdCertificate>>,
}

impl WormholeHandoffGive {
    /// Canonical byte message signed by `introducer_vat` under [`WORMHOLE_HANDOFF_MLDSA_CTX`].
    /// Uses single-source `RegionScope::canonical_bytes()` (`F-5`) and binds `handoff_bus_port`
    /// direction + schema + commit48 (`M-2`).
    pub fn sign_message(&self) -> Vec<u8> {
        let scope_bytes = self.attenuated_scope.canonical_bytes();
        let mem_bytes = words_bytes(&self.inherited_membranes);
        let dir_byte = match self.handoff_bus_port.direction {
            BusPortDir::ImportHyp => 0u8,
            BusPortDir::Export => 1u8,
        };
        let mut msg = Vec::with_capacity(256);
        msg.extend_from_slice(b"CAPTP.WORMHOLE.GIVE.V2");
        msg.extend_from_slice(&self.handoff_id);
        msg.extend_from_slice(&self.introducer_vat.to_le_bytes());
        msg.extend_from_slice(&self.receiver_vat.to_le_bytes());
        msg.extend_from_slice(&self.target_vat.to_le_bytes());
        msg.extend_from_slice(&self.source_swiss_hash);
        msg.extend_from_slice(&self.attenuated_grant.bytes());
        msg.extend_from_slice(&(scope_bytes.len() as u64).to_le_bytes());
        msg.extend_from_slice(&scope_bytes);
        msg.extend_from_slice(&(self.inherited_membranes.len() as u64).to_le_bytes());
        msg.extend_from_slice(&mem_bytes);
        msg.extend_from_slice(&self.receiver_pk_hash);
        msg.push(dir_byte);
        msg.extend_from_slice(&self.handoff_bus_port.schema.to_le_bytes());
        msg.extend_from_slice(&self.handoff_bus_port.commit);
        msg
    }

    /// Canonical `32 B` digest of the signed `Give` payload, countersigned by `receiver_vat`.
    pub fn digest(&self) -> [u8; 32] {
        digest32_ts(b"captp.wormhole.give.digest.v1", &[&self.sign_message()])
    }
}

/// Complete 3-party CapTP `ThirdPartyHandoff` certificate submitted directly by Vat B to Vat C
/// (Vat A drops out of the call path!).
#[derive(Clone, Debug)]
pub struct WormholeHandoffCert {
    pub give: WormholeHandoffGive,
    pub receiver_pk: [u8; MLDSA44_PK_LEN],
    pub receiver_sig: [u8; MLDSA44_SIG_LEN],
}

impl WormholeHandoffCert {
    /// Canonical byte message countersigned by `receiver_vat` under [`WORMHOLE_HANDOFF_MLDSA_CTX`].
    pub fn take_message(give: &WormholeHandoffGive, receiver_vat: VatId) -> Vec<u8> {
        let mut msg = Vec::with_capacity(80);
        msg.extend_from_slice(b"CAPTP.WORMHOLE.TAKE.V1");
        msg.extend_from_slice(&give.digest());
        msg.extend_from_slice(&receiver_vat.to_le_bytes());
        msg
    }
}

// ================================================================================================
// 2. 1-RTT ZkPromise / Soonvar Pipelining (a <- b() <- c()) Folded via Qrom148 DagPcd
// ================================================================================================

/// Canonical 256-bit origin-packet binding (`H-6`): commits `promise_id`, `origin_vat`,
/// `resolver_vat`, `target_cap_port`, complete `VatOp` (`op_bit`, `target_prefix`, all 4 `args`),
/// AND full 256-bit `full_membrane_stack_root` directly into the `DagPcd` origin `local_secret`!
fn promise_origin_binding_words(
    promise_id: PromiseId,
    origin_vat: VatId,
    resolver_vat: VatId,
    target_cap_port: &ZoleanBusPort,
    op: &VatOp,
    membranes: &[MembraneId],
) -> [u64; 4] {
    let mem_root = full_membrane_stack_root(membranes);
    let dig = digest32_ts(
        b"captp.promise.origin.v2",
        &[
            &promise_id.to_le_bytes(),
            &origin_vat.to_le_bytes(),
            &resolver_vat.to_le_bytes(),
            &target_cap_port.schema.to_le_bytes(),
            &target_cap_port.commit,
            &op.op_bit.to_le_bytes(),
            &op.target_prefix.canonical_bytes(),
            &words_bytes(&op.args),
            &mem_root,
        ],
    );
    bytes32_to_words4(&dig)
}

/// Canonical 256-bit binding committing `resolved_output` into Vat B's `DagPcd` `local_secret` (`C-4`).
fn promise_resolved_output_binding_words(
    promise_id: PromiseId,
    origin_port: &ZoleanBusPort,
    resolved_output: [u64; 4],
) -> [u64; 4] {
    let dig = digest32_ts(
        b"captp.promise.resolved_output.v2",
        &[
            &promise_id.to_le_bytes(),
            &origin_port.commit,
            &words_bytes(&resolved_output),
        ],
    );
    bytes32_to_words4(&dig)
}

/// Canonical 256-bit binding committing `final_output` into Vat C's folded diamond `DagPcd`
/// `local_secret` (`C-4`) so mutating `receipt.final_output` is deterministically rejected!
fn promise_final_output_binding_words(
    resolved_promise_port: &ZoleanBusPort,
    pipelined_ingress_port: &ZoleanBusPort,
    final_output: [u64; 4],
) -> [u64; 4] {
    let dig = digest32_ts(
        b"captp.promise.final_output.v2",
        &[
            &resolved_promise_port.commit,
            &pipelined_ingress_port.commit,
            &words_bytes(&final_output),
        ],
    );
    bytes32_to_words4(&dig)
}

/// Structured Vat operation sent across an eventual or pipelined message turn.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VatOp {
    pub op_bit: u32,
    pub target_prefix: BitPrefix,
    pub args: [u64; 4],
}

/// Resolution payload written by `resolver_vat` onto a [`ZkPromise`]'s `DRGLINK/BUS/v1` port.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResolvedPromisePort {
    pub promise_id: PromiseId,
    pub output: [u64; 4],
    pub resolved_bus_port: ZoleanBusPort,
}

/// Unresolved or resolved 1-RTT [`ZkPromise`] handle allocated immediately by
/// [`CapTpVat::send_eventual`] or [`CapTpVat::pipeline_send`] with zero wait for the remote vat.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkPromise {
    pub promise_id: PromiseId,
    pub origin_vat: VatId,
    pub resolver_vat: VatId,
    /// `48 B` `DRGLINK/BUS/v1` commitment of the origin `DagPcd` vertex (`C_a`).
    pub origin_bus_port: ZoleanBusPort,
    /// `48 B` `DRGLINK/BUS/v1` commitment of the target capability invoked.
    pub target_cap_port: ZoleanBusPort,
    /// Transitive membrane stack inherited from every capability feeding this promise.
    pub membrane_stack: Vec<MembraneId>,
    /// Populated once the remote vat resolves this promise's port `C_p1`.
    pub resolved: Option<ResolvedPromisePort>,
}

/// Message emitted immediately (RTT 0) by Vat A to Vat B for `p1 = a.send_eventual(cap_ab, op1)`.
#[derive(Clone, Debug)]
pub struct EventualSendPacket {
    pub promise: ZkPromise,
    pub target_cap: SwissCap,
    pub op: VatOp,
    pub origin_cert: DagPcdCertificate,
    pub origin_open: DagPcdPrivateOpening,
}

/// Open-ingress pipelined message emitted immediately (**same 1 RTT**, before Vat B executes!) by
/// Vat A to Vat C for `p2 = a.pipeline_send(p1, cap_ac, op2)`.
#[derive(Clone, Debug)]
pub struct PipelinedSendPacket {
    pub pipelined_promise: ZkPromise,
    pub awaited_promise_id: PromiseId,
    pub awaited_origin_port: ZoleanBusPort,
    /// Authenticated A->B target capability port, operation, and membrane stack committed inside
    /// `origin_open.payload.state_tag` (blocking `H-6` A->B membrane stripping!).
    pub awaited_resolver_vat: VatId,
    pub awaited_target_cap_port: ZoleanBusPort,
    pub awaited_op: VatOp,
    pub awaited_membrane_stack: Vec<MembraneId>,
    pub target_cap: SwissCap,
    pub op: VatOp,
    pub origin_cert: DagPcdCertificate,
    pub origin_open: DagPcdPrivateOpening,
}

/// Resolution packet sent directly from Vat B to Vat C carrying `C_p1` (`resolver_cert`'s
/// `DRGLINK/BUS/v1` export port) so Vat C can settle `p2` and fold the 3-vat causal diamond.
#[derive(Clone, Debug)]
pub struct PromiseResolutionPacket {
    pub promise_id: PromiseId,
    pub resolved_output: [u64; 4],
    pub resolver_cert: DagPcdCertificate,
    pub resolver_open: DagPcdPrivateOpening,
}

/// Constant-size folded 3-vat causal diamond receipt (`v_a -> {v_b, v_c_pre} -> v_c_merge`)
/// proved under [`DagPcdSecurityBudget::ZERO_LOSS_128_1M`] (`Qrom148`) and verifiable locally by
/// any 4th peer in milliseconds with **zero blockchain**.
///
/// Carries `folded_open`, `resolved_open`, and `c_pre_open` so [`verify_pipelined_diamond_receipt`]
/// cryptographically binds `final_output` to `folded_cert`'s `state_tag` (`C-4`).
#[derive(Clone, Debug)]
pub struct PipelinedDiamondReceipt {
    pub vk_domain: u64,
    pub budget: DagPcdSecurityBudget,
    pub origin_port: ZoleanBusPort,
    pub resolved_promise_port: ZoleanBusPort,
    pub pipelined_ingress_port: ZoleanBusPort,
    pub folded_cert: DagPcdCertificate,
    pub folded_open: DagPcdPrivateOpening,
    pub resolved_open: DagPcdPrivateOpening,
    pub c_pre_open: DagPcdPrivateOpening,
    pub final_output: [u64; 4],
    /// Optional full 4-node linked frontier `[v_a, v_b, v_c_pre, v_c_merge]` for frontier audits.
    pub diamond_frontier: Option<Vec<DagPcdCertificate>>,
}

/// Local succinct verification of a 3-vat [`PipelinedDiamondReceipt`] by any 4th peer (zero chain!).
///
/// Enforces `Qrom148` (`ZERO_LOSS_128_1M`), binds `final_output` directly into `folded_cert`'s
/// verified `DRGLINK/BUS/v1` `state_tag` (`C-4`: mutating `final_output` fails immediately!),
/// checks exact parent port binding `[resolved_promise_port, pipelined_ingress_port]`, and
/// (when `diamond_frontier` is attached) verifies the full linked 4-node reconvergent diamond!
pub fn verify_pipelined_diamond_receipt(
    receipt: &PipelinedDiamondReceipt,
) -> Result<(), CapTpError> {
    if receipt.vk_domain != CAPTP_PROMISE_VK_DOMAIN {
        return Err(CapTpError::PromisePortMismatch);
    }
    if receipt.budget != DagPcdSecurityBudget::ZERO_LOSS_128_1M {
        return Err(CapTpError::DagPcd(DagPcdError::StatementMismatch(
            "pipelined diamond receipt must use ZERO_LOSS_128_1M (Qrom148) budget",
        )));
    }
    if receipt.folded_cert.parent_bus_ports.len() != 2
        || receipt.folded_cert.parent_bus_ports[0] != receipt.resolved_promise_port
        || receipt.folded_cert.parent_bus_ports[1] != receipt.pipelined_ingress_port
    {
        return Err(CapTpError::PromisePortMismatch);
    }
    // 1. Verify exact `DRGLINK/BUS/v1` openings of `resolved`, `c_pre`, and `folded`, and bind
    //    `receipt.final_output` into `folded_open.payload.state_tag` (`C-4`)!
    let res_com = drglink_commit48(
        DAG_PCD_BUS_SCHEMA,
        receipt.resolved_open.payload.to_words(),
        receipt.resolved_open.export_salt,
    );
    let cpre_com = drglink_commit48(
        DAG_PCD_BUS_SCHEMA,
        receipt.c_pre_open.payload.to_words(),
        receipt.c_pre_open.export_salt,
    );
    let fold_com = drglink_commit48(
        DAG_PCD_BUS_SCHEMA,
        receipt.folded_open.payload.to_words(),
        receipt.folded_open.export_salt,
    );
    if receipt.resolved_promise_port.commit != res_com
        || receipt.pipelined_ingress_port.commit != cpre_com
        || receipt.folded_cert.export_bus_port.commit != fold_com
    {
        return Err(CapTpError::PromisePortMismatch);
    }
    let want_final_secret = promise_final_output_binding_words(
        &receipt.resolved_promise_port,
        &receipt.pipelined_ingress_port,
        receipt.final_output,
    );
    let want_final_tag = expected_dag_pcd_state_tag(
        receipt.vk_domain,
        &[receipt.resolved_open.payload, receipt.c_pre_open.payload],
        want_final_secret,
    );
    if receipt.folded_open.payload.state_tag != want_final_tag {
        return Err(CapTpError::PromiseOutputMismatch);
    }
    // 2. Succinct O(1) verification of the single constant-size folded `Qrom148` receipt.
    DagPcdEngine::verify_node_with_budget(
        receipt.vk_domain,
        receipt.budget,
        &receipt.folded_cert,
    )?;
    // 3. If full diamond frontier is attached, verify all 4 nodes & reconvergent edges `0 -> {1,2} -> 3`.
    if let Some(frontier) = &receipt.diamond_frontier {
        if frontier.len() != 4
            || frontier[0].export_bus_port != receipt.origin_port
            || frontier[1].export_bus_port != receipt.resolved_promise_port
            || frontier[2].export_bus_port != receipt.pipelined_ingress_port
            || frontier[3].export_bus_port != receipt.folded_cert.export_bus_port
        {
            return Err(CapTpError::PromisePortMismatch);
        }
        let edges = vec![vec![], vec![0], vec![0], vec![1, 2]];
        DagPcdEngine::verify_linked_dag_frontier_with_budget(
            receipt.vk_domain,
            receipt.budget,
            frontier,
            &edges,
        )?;
    }
    Ok(())
}

// ================================================================================================
// 3. Project Xanadu Content-Addressed Transclusion & 45 ns TurboSHAKE12 PayWord Micro-Royalties
// ================================================================================================

/// Content-addressed Project Xanadu transclusion citation (`50 B` Merkle root sharing).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct XanaduCitation {
    pub author_vat: VatId,
    pub author_owner_root: [u8; 32],
    /// Exact `50 B` `PrefixRadixUmem::root()` of the immutable persistent sensory subtree.
    pub content_root: Digest50,
    pub royalty_per_tick: u64,
    pub logical_words: u64,
}

/// Content-addressed store of immutable persistent (`sensory_core`) subtrees published for Project
/// Xanadu transclusion.
#[derive(Clone, Debug, Default)]
pub struct XanaduSubtreeBank {
    subtrees: BTreeMap<Digest50, PrefixRadixUmem>,
}

impl XanaduSubtreeBank {
    pub fn new() -> Self {
        Self::default()
    }

    /// Publish an immutable subtree for transclusion. Refuses any subtree containing an exclusive
    /// mutable leaf (`RwTwistPage`, `ConfluentJoin`, `SaltedSparseMap`, `SealedRegion`) — only
    /// persistent KeyKOS `Sensory` (`RoShoutPage` / `BlindSibling` / `Empty`) subtrees may be
    /// transcluded across vats!
    pub fn publish(&mut self, subtree: PrefixRadixUmem) -> Result<Digest50, CapTpError> {
        if subtree.sensory_core() != subtree {
            return Err(CapTpError::TransclusionRequiresPersistentSensory);
        }
        let root = subtree.root();
        self.subtrees.insert(root, subtree);
        Ok(root)
    }

    pub fn get(&self, root: &Digest50) -> Option<&PrefixRadixUmem> {
        self.subtrees.get(root)
    }
}

/// Deterministic `32 B` `DRGPAYW/v1` `pool_scope` binding a Xanadu transclusion channel to exact
/// `(author_vat, reader_vat, content_root)` so royalty ticks cannot be replayed across citations.
pub fn xanadu_payword_scope(
    author_vat: VatId,
    reader_vat: VatId,
    content_root: &Digest50,
) -> [u8; 32] {
    digest32_ts(
        b"CAPTP.XANADU.TRANSCLUDE/v1",
        &[&author_vat.to_le_bytes(), &reader_vat.to_le_bytes(), content_root],
    )
}

/// Checkpoint stride inside [`XanaduReaderChannel`] for `O(1)` amortized `TurboSHAKE12` tick emission.
const XANADU_PAYWORD_STRIDE: u32 = 64;

/// Upper bound on ticks per Xanadu channel open (`P-1`: prevents `u32::MAX` 2 GiB startup DoS).
pub const MAX_XANADU_CHANNEL_TICKS: u64 = 1 << 20;

/// Reader-side (`vat_b`) `O(1)` checkpointed streaming micro-royalty emitter backed by
/// `dreggference_wire::pool5_payword::payword_step_ts12` (`TurboSHAKE12` `Keccak-p[1600,12]` hash
/// chain, emitting canonical `108 B` `DTIK0001` wire frames verified by [`ShieldedPayWordVerifier`]).
pub struct XanaduReaderChannel {
    pub citation: XanaduCitation,
    pub reader_vat: VatId,
    pub scope: [u8; 32],
    terms: Pool5PayWordChannelTerms,
    chan_domain: [u8; 32],
    app_tag: [u8; 32],
    /// `checkpoints[c] = H_ts12^{c * XANADU_PAYWORD_STRIDE}(pay_seed)`.
    checkpoints: Vec<[u8; 32]>,
    /// Active reversed window of upcoming preimages (`O(1)` pop per emitted tick).
    window: Vec<[u8; 32]>,
    emitted_ticks: u32,
}

impl XanaduReaderChannel {
    fn open(
        citation: XanaduCitation,
        reader_vat: VatId,
        scope: [u8; 32],
        pay_seed: [u8; 32],
        max_ticks: u64,
        expiry_slot: u64,
        payer_refund_owner_root: [u8; 32],
    ) -> Result<Self, CapTpError> {
        if max_ticks > MAX_XANADU_CHANNEL_TICKS {
            return Err(CapTpError::XanaduChannelTooLarge {
                requested: max_ticks,
                max: MAX_XANADU_CHANNEL_TICKS,
            });
        }
        let terms = Pool5PayWordChannelTerms::open_from_seed(
            &pay_seed,
            max_ticks,
            citation.royalty_per_tick,
            expiry_slot,
            citation.author_owner_root,
            payer_refund_owner_root,
        )?;
        let chan_domain = terms.chan_domain();
        let app_tag = terms.app_tag();
        let max_u32 = u32::try_from(max_ticks).map_err(|_| Pool5PayWordError::InvalidTerms)?;
        let num_ckpts = (max_u32 / XANADU_PAYWORD_STRIDE) as usize + 1;
        let mut checkpoints = Vec::with_capacity(num_ckpts);
        let mut cur = pay_seed;
        checkpoints.push(cur);
        for step in 1..=max_u32 {
            cur = payword_step_ts12(&chan_domain, &cur);
            if step % XANADU_PAYWORD_STRIDE == 0 {
                checkpoints.push(cur);
            }
        }
        debug_assert_eq!(cur, terms.pay_root);
        Ok(Self {
            citation,
            reader_vat,
            scope,
            terms,
            chan_domain,
            app_tag,
            checkpoints,
            window: Vec::with_capacity(XANADU_PAYWORD_STRIDE as usize),
            emitted_ticks: 0,
        })
    }

    pub fn terms(&self) -> &Pool5PayWordChannelTerms {
        &self.terms
    }

    pub fn emitted_ticks(&self) -> u32 {
        self.emitted_ticks
    }

    fn refill_window_for(&mut self, next_tick: u32) {
        let max_u32 = self.terms.max_ticks as u32;
        let steps_hi = max_u32 - next_tick; // highest step index needed right now
        let ckpt_idx = (steps_hi / XANADU_PAYWORD_STRIDE) as usize;
        let base_step = (ckpt_idx as u32) * XANADU_PAYWORD_STRIDE;
        let count = (steps_hi - base_step + 1) as usize;
        self.window.clear();
        self.window.reserve(count);
        let mut cur = self.checkpoints[ckpt_idx];
        // Push `H^{base_step}`, `H^{base_step + 1}`, ..., `H^{steps_hi}` so `pop()` yields
        // `H^{steps_hi}` (`next_tick`), then `H^{steps_hi - 1}` (`next_tick + 1`), etc. in O(1)!
        self.window.push(cur);
        for _ in 1..count {
            cur = payword_step_ts12(&self.chan_domain, &cur);
            self.window.push(cur);
        }
    }

    /// Emit the next `108 B` `DTIK0001` `TurboSHAKE12` PayWord micro-royalty tick in amortized
    /// `O(1)` (`<= 1` `Keccak-p[1600,12]` step per tick!).
    pub fn emit_next_tick(&mut self) -> Result<[u8; 108], CapTpError> {
        let next = self
            .emitted_ticks
            .checked_add(1)
            .ok_or(Pool5PayWordError::Overflow)?;
        if u64::from(next) > self.terms.max_ticks {
            return Err(Pool5PayWordError::TickExceedsMax.into());
        }
        if self.window.is_empty() {
            self.refill_window_for(next);
        }
        let preimage = self.window.pop().expect("refilled window is non-empty");
        self.emitted_ticks = next;
        let frame = TabTickFrame {
            tab_id: self.app_tag,
            allowance_id: self.scope,
            tick: next,
            preimage,
        };
        Ok(frame.to_wire_bytes())
    }
}

/// Author-side (`vat_a`) streaming micro-royalty verifier checking `108 B` `DTIK0001` ticks in
/// `O(delta)` `TurboSHAKE12` permutations (`~45 ns/tick`, zero signatures per tick!).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct XanaduAuthorMeter {
    pub citation_root: Digest50,
    pub royalty_per_tick: u64,
    verifier: ShieldedPayWordVerifier,
    accepted_ticks: u64,
    total_royalties_earned: u64,
}

impl XanaduAuthorMeter {
    /// Failure-atomically verify an incoming `108 B` `DTIK0001` micro-royalty tick and credit the
    /// author's meter (`M-5`: stages verifier & arithmetic before mutating `self`!).
    pub fn accept_tick(&mut self, wire_tick: &[u8]) -> Result<u64, CapTpError> {
        let mut staged_verifier = self.verifier;
        let delta = staged_verifier.verify_wire_tick(wire_tick)?;
        let earned = u64::from(delta)
            .checked_mul(self.royalty_per_tick)
            .ok_or(Pool5PayWordError::Overflow)?;
        let next_ticks = self
            .accepted_ticks
            .checked_add(u64::from(delta))
            .ok_or(Pool5PayWordError::Overflow)?;
        let next_earned = self
            .total_royalties_earned
            .checked_add(earned)
            .ok_or(Pool5PayWordError::Overflow)?;
        self.verifier = staged_verifier;
        self.accepted_ticks = next_ticks;
        self.total_royalties_earned = next_earned;
        Ok(earned)
    }

    pub fn accepted_ticks(&self) -> u64 {
        self.accepted_ticks
    }

    pub fn total_royalties_earned(&self) -> u64 {
        self.total_royalties_earned
    }

    /// Snapshot the highest verified `108 B` `DVCH0001` voucher for zero-graph-leak settlement.
    pub fn current_voucher(&self) -> TabTickVoucher {
        self.verifier.current_voucher()
    }
}

// ================================================================================================
// CapTpVat Runtime Host (Positional Intra-Vat + Epistemic Inter-Vat + 1-RTT Promises + Xanadu)
// ================================================================================================

/// Live peer-to-peer CapTP / OCapN Vat hosting spatial [`PrefixRadixUmem`] cells, a positional
/// [`CapTable`], epistemic [`SwissCap`] export/import tables, 1-RTT [`ZkPromise`] pipelines, and
/// Project Xanadu transclusion mounts — with **zero blockchain**.
pub struct CapTpVat {
    pub vat_id: VatId,
    pub principal: PrincipalId,
    pub mldsa44_pk: [u8; MLDSA44_PK_LEN],
    pub cap_table: CapTable,
    cells: BTreeMap<CellId, VatCell>,
    exports: BTreeMap<SwissNumber, ExportEntry>,
    exports_by_hash: BTreeMap<[u8; 32], SwissNumber>,
    imports: BTreeMap<SwissNumber, SwissCap>,
    peer_pks: BTreeMap<VatId, (PrincipalId, [u8; MLDSA44_PK_LEN])>,
    consumed_handoffs: BTreeSet<[u8; 32]>,
    next_promise_id: PromiseId,
    promises: BTreeMap<PromiseId, ZkPromise>,
    /// Exactly-once resolver execution log (`H-5`): `(origin_vat, promise_id)`.
    resolved_promises: BTreeSet<(VatId, PromiseId)>,
    /// Exactly-once pipelined settlement log (`H-5`): `(origin_vat, pipelined_promise_id)`.
    settled_pipelined: BTreeSet<(VatId, PromiseId)>,
}

impl CapTpVat {
    pub fn new(
        vat_id: VatId,
        principal: PrincipalId,
        mldsa44_pk: [u8; MLDSA44_PK_LEN],
    ) -> Self {
        Self {
            vat_id,
            principal,
            mldsa44_pk,
            cap_table: CapTable::new(),
            cells: BTreeMap::new(),
            exports: BTreeMap::new(),
            exports_by_hash: BTreeMap::new(),
            imports: BTreeMap::new(),
            peer_pks: BTreeMap::new(),
            consumed_handoffs: BTreeSet::new(),
            next_promise_id: 1,
            promises: BTreeMap::new(),
            resolved_promises: BTreeSet::new(),
            settled_pipelined: BTreeSet::new(),
        }
    }

    /// Enroll a peer vat's `(principal, ML-DSA-44 public key)` for 3-party `WormholeHandoff` checks.
    pub fn enroll_peer(
        &mut self,
        peer_vat: VatId,
        peer_principal: PrincipalId,
        peer_pk: [u8; MLDSA44_PK_LEN],
    ) {
        self.peer_pks.insert(peer_vat, (peer_principal, peer_pk));
    }

    /// Host a spatial [`PrefixRadixUmem`] cell inside this vat.
    pub fn add_cell(&mut self, cell_id: CellId, target: Target, tree: PrefixRadixUmem) {
        self.cells.insert(
            cell_id,
            VatCell {
                cell_id,
                target,
                tree,
                mounted_xanadu: BTreeMap::new(),
            },
        );
    }

    pub fn cell(&self, cell_id: CellId) -> Option<&VatCell> {
        self.cells.get(&cell_id)
    }

    pub fn cell_mut(&mut self, cell_id: CellId) -> Option<&mut VatCell> {
        self.cells.get_mut(&cell_id)
    }

    /// Mint a positional self-authority capability in `self.cap_table` (bare-metal intra-vat).
    pub fn mint_local_cap(&mut self, actor: PrincipalId, slot: u32) -> Result<u64, CapTpError> {
        Ok(self.cap_table.mint_slot(actor, slot)?)
    }

    /// Delegate a positional capability inside this vat.
    pub fn delegate_local_cap(
        &mut self,
        actor: PrincipalId,
        cap_slot: u32,
        via_slot: u32,
        child: &AuthGrant,
        dst_slot: u32,
    ) -> Result<u64, CapTpError> {
        Ok(self
            .cap_table
            .delegate_slot(actor, cap_slot, via_slot, child, dst_slot)?)
    }

    /// Bare-metal intra-vat cell invocation through a positional [`CapTable`] slot (zero
    /// serialization, zero boundary crypto).
    pub fn invoke_local_cell<F, R>(
        &mut self,
        actor: PrincipalId,
        slot: u32,
        cell_id: CellId,
        op_bit: u32,
        f: F,
    ) -> Result<R, CapTpError>
    where
        F: FnOnce(&mut VatCell, &AuthGrant) -> Result<R, CapTpError>,
    {
        let target = self
            .cells
            .get(&cell_id)
            .ok_or(CapTpError::CellNotFound(cell_id))?
            .target;
        let grant = self
            .cap_table
            .invoke_via_slot(actor, slot, target, op_bit)?
            .clone();
        let cell = self
            .cells
            .get_mut(&cell_id)
            .ok_or(CapTpError::CellNotFound(cell_id))?;
        f(cell, &grant)
    }

    /// **Positional-to-Epistemic Boundary Functor `Φ`:** lift a local positional [`CapTable`] slot
    /// across the vat boundary into an unguessable [`SwissCap`] bound to a `48 B` `DRGLINK/BUS/v1`
    /// port and wrapped in every membrane of `membranes`.
    #[allow(clippy::too_many_arguments)]
    pub fn export_via_phi(
        &mut self,
        local_actor: PrincipalId,
        local_slot: u32,
        cell_id: CellId,
        region_scope: RegionScope,
        attenuated_grant: AuthGrant,
        membranes: &[MembraneId],
        registry: &MembraneRegistry,
        caller_entropy: [u8; 32],
    ) -> Result<SwissCap, CapTpError> {
        let cell = self
            .cells
            .get(&cell_id)
            .ok_or(CapTpError::CellNotFound(cell_id))?;
        let slot = self
            .cap_table
            .slot(local_actor, local_slot)
            .ok_or(CapRefusal::SlotEmpty)?;
        if slot.grant.holder != local_actor {
            return Err(CapRefusal::NotHolder.into());
        }
        if !attenuated_grant.attenuates(&slot.grant) {
            return Err(CapTpError::AttenuationViolation(
                "exported SwissCap grant does not attenuate positional CapSlot",
            ));
        }
        if !attenuated_grant.scope.covers(cell.target) {
            return Err(CapTpError::RegionScopeViolation);
        }
        registry.check_stack_live(membranes)?;

        let membrane_stack = merge_membrane_stacks(&[], membranes);
        let swiss_num = sample_bytes32(b"captp/phi/swiss-num/v1", caller_entropy)?;
        let bus_salt = sample_words4(b"captp/phi/bus-salt/v1", caller_entropy)?;
        let swiss_hash =
            digest32_ts(b"captp.swiss_hash.v1", &[&self.vat_id.to_le_bytes(), &swiss_num]);
        let payload = swiss_cap_bus_payload(
            self.vat_id,
            cell_id,
            cell.target,
            &region_scope,
            &attenuated_grant,
            &swiss_hash,
            &membrane_stack,
        );
        let bus_port = ZoleanBusWitness {
            direction: BusPortDir::Export,
            schema: CAPTP_SWISS_BUS_SCHEMA,
            payload_words: payload,
            salt: bus_salt,
        }
        .to_public();

        let cap = SwissCap {
            swiss_num,
            host_vat: self.vat_id,
            cell_id,
            target: cell.target,
            region_scope,
            grant: attenuated_grant,
            membrane_stack,
            bus_port,
        };
        self.exports_by_hash.insert(swiss_hash, swiss_num);
        self.exports.insert(
            swiss_num,
            ExportEntry {
                local_actor,
                local_slot,
                cap: cap.clone(),
                bus_salt,
            },
        );
        Ok(cap)
    }

    /// Record an imported remote [`SwissCap`] into this vat's import table.
    pub fn import_swiss_cap(&mut self, cap: SwissCap) {
        self.imports.insert(cap.swiss_num, cap);
    }

    /// Look up an imported remote [`SwissCap`] by its Swiss number.
    pub fn imported_cap(&self, swiss_num: &SwissNumber) -> Option<&SwissCap> {
        self.imports.get(swiss_num)
    }

    /// Look up a [`ZkPromise`] allocated by this vat.
    pub fn promise(&self, promise_id: PromiseId) -> Option<&ZkPromise> {
        self.promises.get(&promise_id)
    }

    /// Create a fresh revocable membrane controlled by this vat.
    pub fn create_membrane(
        &self,
        registry: &mut MembraneRegistry,
        membrane_id: MembraneId,
        policy_digest: Digest50,
    ) -> Result<(), CapTpError> {
        registry.create_membrane(membrane_id, self.vat_id, policy_digest)
    }

    /// Sever `membrane_id` (controlled by this vat) and its entire transitive capability subgraph
    /// in **`O(1)`**!
    pub fn revoke_membrane(
        &self,
        registry: &mut MembraneRegistry,
        membrane_id: MembraneId,
    ) -> Result<(), CapTpError> {
        let rec = registry
            .get(membrane_id)
            .ok_or(CapTpError::MembraneNotFound(membrane_id))?;
        if rec.controller_vat != self.vat_id {
            return Err(CapTpError::WrongHostVat {
                expected: rec.controller_vat,
                got: self.vat_id,
            });
        }
        registry.revoke_membrane(membrane_id)
    }

    /// Wrap a capability exported by this vat when passing it as an argument *into* a remote
    /// invocation through `through_cap`'s membranes (bidirectional transitive membrane wrapping!).
    pub fn pass_cap_through_membrane(
        &mut self,
        arg_cap: &SwissCap,
        through_cap: &SwissCap,
        registry: &MembraneRegistry,
        caller_entropy: [u8; 32],
    ) -> Result<SwissCap, CapTpError> {
        self.wrap_exported_cap(arg_cap, &through_cap.membrane_stack, registry, caller_entropy)
    }

    /// Transitive membrane wrapping helper: re-exports an existing exported capability wrapped with
    /// additional `extra_membranes` (preserving every prior membrane, never stripping any!).
    pub fn wrap_exported_cap(
        &mut self,
        inner: &SwissCap,
        extra_membranes: &[MembraneId],
        registry: &MembraneRegistry,
        caller_entropy: [u8; 32],
    ) -> Result<SwissCap, CapTpError> {
        if inner.host_vat != self.vat_id {
            return Err(CapTpError::WrongHostVat {
                expected: self.vat_id,
                got: inner.host_vat,
            });
        }
        let orig = self
            .exports
            .get(&inner.swiss_num)
            .ok_or(CapTpError::SwissCapUnknown)?
            .clone();
        if !inner.verify_bus_port(orig.bus_salt) || inner.bus_port != orig.cap.bus_port {
            return Err(CapTpError::SwissCapBusMismatch);
        }
        let merged = merge_membrane_stacks(&orig.cap.membrane_stack, extra_membranes);
        registry.check_stack_live(&merged)?;
        self.export_via_phi(
            orig.local_actor,
            orig.local_slot,
            orig.cap.cell_id,
            orig.cap.region_scope,
            orig.cap.grant,
            &merged,
            registry,
            caller_entropy,
        )
    }

    /// Invoke an exported [`SwissCap`] across a vat boundary, enforcing:
    /// 1. Authentic `DRGLINK/BUS/v1` port & export table match;
    /// 2. Live transitive `membrane_stack` (every membrane in the stack unrevoked!);
    /// 3. Operation bit permission + spatial [`RegionScope`] coverage;
    /// 4. **Bidirectional Mark Miller Transitive Membrane Wrapping:** every capability passed *in*
    ///    (`passed_arg_caps`) MUST already carry every membrane of `cap` (rejecting naked
    ///    capabilities with [`CapTpError::MembraneStripped`]), and every capability returned *out*
    ///    (`returned_local_caps`) is automatically wrapped in ALL membranes of `cap`!
    #[allow(clippy::too_many_arguments)]
    pub fn invoke_exported_cap<F, R>(
        &mut self,
        cap: &SwissCap,
        op_bit: u32,
        active_prefix: &BitPrefix,
        registry: &MembraneRegistry,
        passed_arg_caps: &[SwissCap],
        returned_local_caps: &[SwissCap],
        caller_entropy: [u8; 32],
        f: F,
    ) -> Result<(R, Vec<SwissCap>), CapTpError>
    where
        F: FnOnce(&mut VatCell) -> Result<R, CapTpError>,
    {
        if cap.host_vat != self.vat_id {
            return Err(CapTpError::WrongHostVat {
                expected: self.vat_id,
                got: cap.host_vat,
            });
        }
        let entry = self
            .exports
            .get(&cap.swiss_num)
            .ok_or(CapTpError::SwissCapUnknown)?
            .clone();
        if entry.cap.bus_port != cap.bus_port || !cap.verify_bus_port(entry.bus_salt) {
            return Err(CapTpError::SwissCapBusMismatch);
        }
        // Check BOTH the presented stack and the authoritative exporter stack!
        let effective_stack =
            merge_membrane_stacks(&entry.cap.membrane_stack, &cap.membrane_stack);
        registry.check_stack_live(&effective_stack)?;
        // Bidirectional membrane guard: refuse any argument capability passed across the boundary
        // that is missing any membrane in `effective_stack` or carries a revoked membrane!
        for arg_cap in passed_arg_caps {
            for &m in &effective_stack {
                if !arg_cap.membrane_stack.contains(&m) {
                    return Err(CapTpError::MembraneStripped(m));
                }
            }
            registry.check_stack_live(&arg_cap.membrane_stack)?;
        }
        if !entry.cap.grant.permits(op_bit) {
            return Err(CapRefusal::NotPermitted.into());
        }
        if !entry
            .cap
            .region_scope
            .covers_region(entry.cap.target, active_prefix)
        {
            return Err(CapTpError::RegionScopeViolation);
        }
        // Verify local positional slot still backs the export (local revocation check).
        self.cap_table.invoke_via_slot(
            entry.local_actor,
            entry.local_slot,
            entry.cap.target,
            op_bit,
        )?;

        let cell = self
            .cells
            .get_mut(&entry.cap.cell_id)
            .ok_or(CapTpError::CellNotFound(entry.cap.cell_id))?;
        let out = f(cell)?;

        // Automatically wrap EVERY returned capability with the invoked capability's transitive
        // membrane stack so zero naked capabilities can ever escape the membrane!
        let mut wrapped_returns = Vec::with_capacity(returned_local_caps.len());
        for (idx, ret_cap) in returned_local_caps.iter().enumerate() {
            let mut ent = caller_entropy;
            ent[0] ^= (idx as u8).wrapping_add(1);
            let wrapped = self.wrap_exported_cap(ret_cap, &effective_stack, registry, ent)?;
            wrapped_returns.push(wrapped);
        }
        Ok((out, wrapped_returns))
    }

    /// **3-Party `WormholeHandoff` Step 1 (Vat A / Introducer):**
    /// Given live capabilities `cap_a_to_c` (to Vat C) and `cap_a_to_b` (to Vat B), construct a
    /// post-quantum `ML-DSA-44`-signed (and optionally `Qrom148` `DagPcd`-proved)
    /// [`WormholeHandoffGive`] introducing Vat B directly to Vat C!
    #[allow(clippy::too_many_arguments)]
    pub fn create_wormhole_handoff_give(
        &self,
        signer: &dyn WormholeSigner,
        cap_a_to_c: &SwissCap,
        cap_a_to_b: &SwissCap,
        receiver_pk: &[u8; MLDSA44_PK_LEN],
        attenuated_grant: AuthGrant,
        attenuated_scope: RegionScope,
        extra_membranes: &[MembraneId],
        registry: &MembraneRegistry,
        prove_zk: bool,
        caller_entropy: [u8; 32],
    ) -> Result<WormholeHandoffGive, CapTpError> {
        if signer.public_key() != self.mldsa44_pk {
            return Err(CapTpError::HandoffRejected(
                "introducer signer public key does not match vat key",
            ));
        }
        if cap_a_to_c.grant.holder != self.principal || cap_a_to_b.grant.holder != self.principal {
            return Err(CapTpError::HandoffRejected(
                "introducer does not hold both capabilities required for 3-party handoff",
            ));
        }
        let inherited = merge_membrane_stacks(
            &merge_membrane_stacks(&cap_a_to_c.membrane_stack, &cap_a_to_b.membrane_stack),
            extra_membranes,
        );
        registry.check_stack_live(&inherited)?;
        if !attenuated_grant.attenuates(&cap_a_to_c.grant) {
            return Err(CapTpError::AttenuationViolation(
                "handoff grant does not attenuate cap_a_to_c",
            ));
        }
        if !attenuated_scope.narrows(&cap_a_to_c.region_scope) {
            return Err(CapTpError::RegionScopeViolation);
        }

        let handoff_id = sample_bytes32(b"captp/wormhole/handoff-id/v1", caller_entropy)?;
        let bus_salt = sample_words4(b"captp/wormhole/bus-salt/v1", caller_entropy)?;
        let source_swiss_hash = cap_a_to_c.swiss_hash();
        let receiver_pk_hash = sha256(receiver_pk);
        let bus_payload = [
            self.vat_id,
            cap_a_to_b.host_vat,
            cap_a_to_c.host_vat,
            first_u64_le(&handoff_id),
        ];
        let handoff_bus_port = ZoleanBusWitness {
            direction: BusPortDir::Export,
            schema: CAPTP_HANDOFF_BUS_SCHEMA,
            payload_words: bus_payload,
            salt: bus_salt,
        }
        .to_public();

        let pcd_cert = if prove_zk {
            let (cert, _) = DagPcdEngine::prove_node_zk_with_budget(
                &DagPcdNode {
                    vk_domain: VK_WORMHOLE_HANDOFF_DOMAIN,
                    parents: vec![],
                    local_delta: 0,
                    local_secret: bytes32_to_words4(&handoff_id),
                },
                DagPcdSecurityBudget::ZERO_LOSS_128_1M,
                caller_entropy,
            )?;
            Some(Box::new(cert))
        } else {
            None
        };

        let mut give = WormholeHandoffGive {
            handoff_id,
            introducer_vat: self.vat_id,
            receiver_vat: cap_a_to_b.host_vat,
            target_vat: cap_a_to_c.host_vat,
            source_swiss_hash,
            attenuated_grant,
            attenuated_scope,
            inherited_membranes: inherited,
            receiver_pk_hash,
            handoff_bus_port,
            introducer_pk: self.mldsa44_pk,
            introducer_sig: [0u8; MLDSA44_SIG_LEN],
            pcd_cert,
        };
        let msg = give.sign_message();
        give.introducer_sig = signer.sign(&msg, WORMHOLE_HANDOFF_MLDSA_CTX)?;
        Ok(give)
    }

    /// **3-Party `WormholeHandoff` Step 2 (Vat B / Receiver):**
    /// Verifies Vat A's ML-DSA-44 signature and receiver binding, then countersigns a
    /// `HandoffTake` to submit directly to Vat C (Vat A drops out!).
    pub fn countersign_wormhole_handoff(
        &self,
        signer: &dyn WormholeSigner,
        give: WormholeHandoffGive,
    ) -> Result<WormholeHandoffCert, CapTpError> {
        if give.receiver_vat != self.vat_id {
            return Err(CapTpError::HandoffRejected("handoff targets a different receiver vat"));
        }
        if signer.public_key() != self.mldsa44_pk {
            return Err(CapTpError::HandoffRejected("receiver signer key mismatch"));
        }
        if sha256(&self.mldsa44_pk) != give.receiver_pk_hash {
            return Err(CapTpError::HandoffRejected("receiver_pk_hash mismatch"));
        }
        if !mldsa44_verify(
            &give.introducer_pk,
            &give.sign_message(),
            WORMHOLE_HANDOFF_MLDSA_CTX,
            &give.introducer_sig,
        ) {
            return Err(CapTpError::HandoffRejected("invalid introducer ML-DSA-44 signature"));
        }
        let take_msg = WormholeHandoffCert::take_message(&give, self.vat_id);
        let receiver_sig = signer.sign(&take_msg, WORMHOLE_HANDOFF_MLDSA_CTX)?;
        Ok(WormholeHandoffCert {
            give,
            receiver_pk: self.mldsa44_pk,
            receiver_sig,
        })
    }

    /// **3-Party `WormholeHandoff` Step 3 (Vat C / Target):**
    /// Verifies the complete 3-party certificate (replay protection, both ML-DSA-44 signatures,
    /// attenuation, non-stripping of membranes, liveness of all membranes, and optional `Qrom148`
    /// `DagPcd` proof) and mints a fresh direct [`SwissCap`] for Vat B!
    pub fn accept_wormhole_handoff(
        &mut self,
        cert: &WormholeHandoffCert,
        registry: &MembraneRegistry,
        caller_entropy: [u8; 32],
    ) -> Result<SwissCap, CapTpError> {
        let give = &cert.give;
        if give.target_vat != self.vat_id {
            return Err(CapTpError::WrongHostVat {
                expected: self.vat_id,
                got: give.target_vat,
            });
        }
        if self.consumed_handoffs.contains(&give.handoff_id) {
            return Err(CapTpError::HandoffReplay);
        }
        let (introducer_principal, enrolled_introducer_pk) = self
            .peer_pks
            .get(&give.introducer_vat)
            .copied()
            .ok_or(CapTpError::HandoffRejected("introducer vat not enrolled"))?;
        if enrolled_introducer_pk != give.introducer_pk {
            return Err(CapTpError::HandoffRejected("introducer public key mismatch"));
        }
        let (receiver_principal, enrolled_receiver_pk) = self
            .peer_pks
            .get(&give.receiver_vat)
            .copied()
            .ok_or(CapTpError::HandoffRejected("receiver vat not enrolled"))?;
        if enrolled_receiver_pk != cert.receiver_pk
            || sha256(&cert.receiver_pk) != give.receiver_pk_hash
        {
            return Err(CapTpError::HandoffRejected("receiver public key or hash mismatch"));
        }
        if !mldsa44_verify(
            &give.introducer_pk,
            &give.sign_message(),
            WORMHOLE_HANDOFF_MLDSA_CTX,
            &give.introducer_sig,
        ) {
            return Err(CapTpError::HandoffRejected("invalid introducer ML-DSA-44 signature"));
        }
        let take_msg = WormholeHandoffCert::take_message(give, give.receiver_vat);
        if !mldsa44_verify(
            &cert.receiver_pk,
            &take_msg,
            WORMHOLE_HANDOFF_MLDSA_CTX,
            &cert.receiver_sig,
        ) {
            return Err(CapTpError::HandoffRejected("invalid receiver ML-DSA-44 signature"));
        }
        if give.handoff_bus_port.direction != BusPortDir::Export
            || give.handoff_bus_port.schema != CAPTP_HANDOFF_BUS_SCHEMA
        {
            return Err(CapTpError::HandoffRejected("invalid handoff_bus_port direction or schema"));
        }
        if let Some(pcd) = &give.pcd_cert {
            DagPcdEngine::verify_node_with_budget(
                VK_WORMHOLE_HANDOFF_DOMAIN,
                DagPcdSecurityBudget::ZERO_LOSS_128_1M,
                pcd,
            )?;
        }

        let swiss_num = self
            .exports_by_hash
            .get(&give.source_swiss_hash)
            .copied()
            .ok_or(CapTpError::SwissCapUnknown)?;
        let orig = self
            .exports
            .get(&swiss_num)
            .ok_or(CapTpError::SwissCapUnknown)?
            .clone();
        if orig.cap.grant.holder != introducer_principal {
            return Err(CapTpError::HandoffRejected(
                "source capability is not held by introducer vat",
            ));
        }
        if give.attenuated_grant.holder != receiver_principal {
            return Err(CapTpError::HandoffRejected(
                "handoff attenuated grant holder does not match receiver vat principal",
            ));
        }
        if !give.attenuated_grant.attenuates(&orig.cap.grant) {
            return Err(CapTpError::AttenuationViolation(
                "handoff grant does not attenuate original exported capability",
            ));
        }
        if !give.attenuated_scope.narrows(&orig.cap.region_scope) {
            return Err(CapTpError::RegionScopeViolation);
        }
        // Transitive Membrane Non-Stripping Law: every membrane on the original capability MUST
        // remain present in `give.inherited_membranes`!
        for &m in &orig.cap.membrane_stack {
            if !give.inherited_membranes.contains(&m) {
                return Err(CapTpError::MembraneStripped(m));
            }
        }
        registry.check_stack_live(&give.inherited_membranes)?;

        self.consumed_handoffs.insert(give.handoff_id);
        self.export_via_phi(
            orig.local_actor,
            orig.local_slot,
            orig.cap.cell_id,
            give.attenuated_scope.clone(),
            give.attenuated_grant.clone(),
            &give.inherited_membranes,
            registry,
            caller_entropy,
        )
    }

    /// **1-RTT `ZkPromise` Step 1 (`p1 = vat_a.send_eventual(vat_b_cap, op1)`):**
    /// Allocates an unresolved [`ZkPromise`] immediately (zero wait on Vat B!) backed by an
    /// `m = 0` `Qrom148` `DagPcd` origin vertex exporting `DRGLINK/BUS/v1` port `C_a`.
    pub fn send_eventual(
        &mut self,
        target_cap: &SwissCap,
        op: VatOp,
        registry: &MembraneRegistry,
        caller_entropy: [u8; 32],
    ) -> Result<(ZkPromise, EventualSendPacket), CapTpError> {
        registry.check_stack_live(&target_cap.membrane_stack)?;
        if !target_cap.grant.permits(op.op_bit) {
            return Err(CapRefusal::NotPermitted.into());
        }
        if !target_cap
            .region_scope
            .covers_region(target_cap.target, &op.target_prefix)
        {
            return Err(CapTpError::RegionScopeViolation);
        }

        let promise_id = self.next_promise_id;
        let next_pid = promise_id
            .checked_add(1)
            .ok_or(CapTpError::PromiseIdExhausted)?;
        let op_secret = promise_origin_binding_words(
            promise_id,
            self.vat_id,
            target_cap.host_vat,
            &target_cap.bus_port,
            &op,
            &target_cap.membrane_stack,
        );
        let (origin_cert, origin_open) = DagPcdEngine::prove_node_zk_with_budget(
            &DagPcdNode {
                vk_domain: CAPTP_PROMISE_VK_DOMAIN,
                parents: vec![],
                local_delta: 0,
                local_secret: op_secret,
            },
            DagPcdSecurityBudget::ZERO_LOSS_128_1M,
            caller_entropy,
        )?;
        self.next_promise_id = next_pid;

        let promise = ZkPromise {
            promise_id,
            origin_vat: self.vat_id,
            resolver_vat: target_cap.host_vat,
            origin_bus_port: origin_cert.export_bus_port.clone(),
            target_cap_port: target_cap.bus_port.clone(),
            membrane_stack: target_cap.membrane_stack.clone(),
            resolved: None,
        };
        self.promises.insert(promise_id, promise.clone());
        let packet = EventualSendPacket {
            promise: promise.clone(),
            target_cap: target_cap.clone(),
            op,
            origin_cert,
            origin_open,
        };
        Ok((promise, packet))
    }

    /// **1-RTT `ZkPromise` Step 2 (`p2 = vat_a.pipeline_send(p1, vat_c_cap, op2)`):**
    /// Immediately pipelines `op2` to Vat C wired to `p1`'s `DRGLINK/BUS/v1` origin port in the
    /// **same 1 RTT** before Vat B has replied, preserving every membrane from BOTH `p1` and
    /// `target_cap` and authenticating `p1`'s A->B membrane stack against `origin_open` (`H-6`)!
    pub fn pipeline_send(
        &mut self,
        awaited_eventual: &EventualSendPacket,
        target_cap: &SwissCap,
        op: VatOp,
        registry: &MembraneRegistry,
    ) -> Result<(ZkPromise, PipelinedSendPacket), CapTpError> {
        let p1 = &awaited_eventual.promise;
        if p1.origin_vat != self.vat_id || !self.promises.contains_key(&p1.promise_id) {
            return Err(CapTpError::PromiseUnknown(p1.promise_id));
        }
        let combined_membranes =
            merge_membrane_stacks(&p1.membrane_stack, &target_cap.membrane_stack);
        registry.check_stack_live(&combined_membranes)?;
        if !target_cap.grant.permits(op.op_bit) {
            return Err(CapRefusal::NotPermitted.into());
        }
        if !target_cap
            .region_scope
            .covers_region(target_cap.target, &op.target_prefix)
        {
            return Err(CapTpError::RegionScopeViolation);
        }

        let p2_id = self.next_promise_id;
        let next_pid = p2_id
            .checked_add(1)
            .ok_or(CapTpError::PromiseIdExhausted)?;
        self.next_promise_id = next_pid;
        let pipelined_promise = ZkPromise {
            promise_id: p2_id,
            origin_vat: self.vat_id,
            resolver_vat: target_cap.host_vat,
            origin_bus_port: p1.origin_bus_port.clone(),
            target_cap_port: target_cap.bus_port.clone(),
            membrane_stack: combined_membranes,
            resolved: None,
        };
        self.promises.insert(p2_id, pipelined_promise.clone());
        let packet = PipelinedSendPacket {
            pipelined_promise: pipelined_promise.clone(),
            awaited_promise_id: p1.promise_id,
            awaited_origin_port: p1.origin_bus_port.clone(),
            awaited_resolver_vat: p1.resolver_vat,
            awaited_target_cap_port: p1.target_cap_port.clone(),
            awaited_op: awaited_eventual.op.clone(),
            awaited_membrane_stack: p1.membrane_stack.clone(),
            target_cap: target_cap.clone(),
            op,
            origin_cert: awaited_eventual.origin_cert.clone(),
            origin_open: awaited_eventual.origin_open.clone(),
        };
        Ok((pipelined_promise, packet))
    }

    /// **1-RTT `ZkPromise` Step 3 (Vat B):**
    /// Executes `op1` on Vat B's cell through `packet.target_cap` with:
    /// - Exactly-once replay refusal (`H-5`),
    /// - Full origin `state_tag` verification over `(op, target_cap_port, membrane_stack)` (`H-6`),
    /// - Authenticated `resolved_output` binding inside `resolver_cert` (`C-4`),
    /// - Failure-atomic cell staging BEFORE proof generation (`H-5`)!
    pub fn resolve_eventual<F>(
        &mut self,
        packet: &EventualSendPacket,
        registry: &MembraneRegistry,
        caller_entropy: [u8; 32],
        exec_fn: F,
    ) -> Result<PromiseResolutionPacket, CapTpError>
    where
        F: FnOnce(&mut VatCell, &VatOp) -> Result<[u64; 4], CapTpError>,
    {
        let key = (packet.promise.origin_vat, packet.promise.promise_id);
        if self.resolved_promises.contains(&key) {
            return Err(CapTpError::PromiseAlreadyResolved(packet.promise.promise_id));
        }
        if packet.origin_cert.export_bus_port != packet.promise.origin_bus_port {
            return Err(CapTpError::PromisePortMismatch);
        }
        // Authenticate `origin_open` and verify full origin packet + membrane stack (`H-6`)!
        let origin_com = drglink_commit48(
            DAG_PCD_BUS_SCHEMA,
            packet.origin_open.payload.to_words(),
            packet.origin_open.export_salt,
        );
        if packet.origin_cert.export_bus_port.commit != origin_com {
            return Err(CapTpError::PromisePortMismatch);
        }
        let want_origin_secret = promise_origin_binding_words(
            packet.promise.promise_id,
            packet.promise.origin_vat,
            self.vat_id,
            &packet.target_cap.bus_port,
            &packet.op,
            &packet.promise.membrane_stack,
        );
        let want_origin_tag = expected_dag_pcd_state_tag(
            CAPTP_PROMISE_VK_DOMAIN,
            &[],
            want_origin_secret,
        );
        if packet.origin_open.payload.state_tag != want_origin_tag {
            return Err(CapTpError::PromisePortMismatch);
        }
        DagPcdEngine::verify_node_with_budget(
            CAPTP_PROMISE_VK_DOMAIN,
            DagPcdSecurityBudget::ZERO_LOSS_128_1M,
            &packet.origin_cert,
        )?;
        registry.check_stack_live(&packet.promise.membrane_stack)?;

        // Stage cell execution on a snapshot BEFORE proving so proof/entropy failure rolls back (`H-5`)!
        let cell_id = packet.target_cap.cell_id;
        let backup_cell = self
            .cells
            .get(&cell_id)
            .cloned()
            .ok_or(CapTpError::CellNotFound(cell_id))?;
        let op_ref = &packet.op;
        let (resolved_output, _) = self.invoke_exported_cap(
            &packet.target_cap,
            op_ref.op_bit,
            &op_ref.target_prefix,
            registry,
            &[],
            &[],
            caller_entropy,
            |cell| exec_fn(cell, op_ref),
        )?;
        let resolved_secret = promise_resolved_output_binding_words(
            packet.promise.promise_id,
            &packet.origin_cert.export_bus_port,
            resolved_output,
        );
        let proved = DagPcdEngine::prove_node_zk_with_budget(
            &DagPcdNode {
                vk_domain: CAPTP_PROMISE_VK_DOMAIN,
                parents: vec![(&packet.origin_cert, &packet.origin_open)],
                local_delta: 0,
                local_secret: resolved_secret,
            },
            DagPcdSecurityBudget::ZERO_LOSS_128_1M,
            caller_entropy,
        );
        let (resolver_cert, resolver_open) = match proved {
            Ok(pair) => pair,
            Err(e) => {
                // Rollback staged cell mutation on proof/entropy failure!
                self.cells.insert(cell_id, backup_cell);
                return Err(e.into());
            }
        };
        self.resolved_promises.insert(key);
        Ok(PromiseResolutionPacket {
            promise_id: packet.promise.promise_id,
            resolved_output,
            resolver_cert,
            resolver_open,
        })
    }

    /// **1-RTT `ZkPromise` Step 4 (Vat C):**
    /// Receives the open-ingress [`PipelinedSendPacket`] (from Vat A) and [`PromiseResolutionPacket`]
    /// (directly from Vat B) with:
    /// - Exactly-once settlement replay refusal (`H-5`),
    /// - Cryptographic authentication of `resolution.resolved_output` against `resolver_open` (`C-4`),
    /// - Cryptographic authentication of the A->B membrane stack against `origin_open` & recomputed
    ///   union with `target_cap.membrane_stack` (`H-6`: stripping A->B membrane is impossible!),
    /// - Failure-atomic cell staging BEFORE proving (`H-5`),
    /// - Bound `final_output` inside `folded_cert` (`C-4`)!
    pub fn settle_pipelined<F>(
        &mut self,
        packet: &PipelinedSendPacket,
        resolution: &PromiseResolutionPacket,
        registry: &MembraneRegistry,
        caller_entropy: [u8; 32],
        exec_fn: F,
    ) -> Result<PipelinedDiamondReceipt, CapTpError>
    where
        F: FnOnce(&mut VatCell, &VatOp, [u64; 4]) -> Result<[u64; 4], CapTpError>,
    {
        let settle_key = (
            packet.pipelined_promise.origin_vat,
            packet.pipelined_promise.promise_id,
        );
        if self.settled_pipelined.contains(&settle_key) {
            return Err(CapTpError::PromiseAlreadyResolved(
                packet.pipelined_promise.promise_id,
            ));
        }
        if resolution.promise_id != packet.awaited_promise_id {
            return Err(CapTpError::PromisePortMismatch);
        }
        if packet.origin_cert.export_bus_port != packet.awaited_origin_port {
            return Err(CapTpError::PromisePortMismatch);
        }
        // Verify `origin_open` opens `awaited_origin_port` AND authenticates `awaited_membrane_stack` (`H-6`)!
        let origin_com = drglink_commit48(
            DAG_PCD_BUS_SCHEMA,
            packet.origin_open.payload.to_words(),
            packet.origin_open.export_salt,
        );
        if packet.awaited_origin_port.commit != origin_com {
            return Err(CapTpError::PromisePortMismatch);
        }
        let want_origin_secret = promise_origin_binding_words(
            packet.awaited_promise_id,
            packet.pipelined_promise.origin_vat,
            packet.awaited_resolver_vat,
            &packet.awaited_target_cap_port,
            &packet.awaited_op,
            &packet.awaited_membrane_stack,
        );
        let want_origin_tag = expected_dag_pcd_state_tag(
            CAPTP_PROMISE_VK_DOMAIN,
            &[],
            want_origin_secret,
        );
        if packet.origin_open.payload.state_tag != want_origin_tag {
            return Err(CapTpError::PromisePortMismatch);
        }
        // Verify Vat B's resolution certificate genuinely extends Vat A's exact origin port `C_a`
        // AND cryptographically authenticates `resolution.resolved_output` (`C-4`)!
        if resolution.resolver_cert.parent_bus_ports.len() != 1
            || resolution.resolver_cert.parent_bus_ports[0] != packet.awaited_origin_port
        {
            return Err(CapTpError::PromisePortMismatch);
        }
        let res_com = drglink_commit48(
            DAG_PCD_BUS_SCHEMA,
            resolution.resolver_open.payload.to_words(),
            resolution.resolver_open.export_salt,
        );
        if resolution.resolver_cert.export_bus_port.commit != res_com {
            return Err(CapTpError::PromisePortMismatch);
        }
        let want_res_secret = promise_resolved_output_binding_words(
            resolution.promise_id,
            &packet.awaited_origin_port,
            resolution.resolved_output,
        );
        let want_res_tag = expected_dag_pcd_state_tag(
            CAPTP_PROMISE_VK_DOMAIN,
            &[packet.origin_open.payload],
            want_res_secret,
        );
        if resolution.resolver_open.payload.state_tag != want_res_tag {
            return Err(CapTpError::PromiseOutputMismatch);
        }
        DagPcdEngine::verify_node_with_budget(
            CAPTP_PROMISE_VK_DOMAIN,
            DagPcdSecurityBudget::ZERO_LOSS_128_1M,
            &resolution.resolver_cert,
        )?;
        // Recompute the authoritative membrane union from authenticated constituents (`H-6`)!
        let auth_membranes = merge_membrane_stacks(
            &packet.awaited_membrane_stack,
            &packet.target_cap.membrane_stack,
        );
        for &m in &auth_membranes {
            if !packet.pipelined_promise.membrane_stack.contains(&m) {
                return Err(CapTpError::MembraneStripped(m));
            }
        }
        registry.check_stack_live(&auth_membranes)?;

        // Stage cell mutation on a backup snapshot BEFORE proving (`H-5`)!
        let cell_id = packet.target_cap.cell_id;
        let backup_cell = self
            .cells
            .get(&cell_id)
            .cloned()
            .ok_or(CapTpError::CellNotFound(cell_id))?;
        let op_ref = &packet.op;
        let resolved_in = resolution.resolved_output;
        let (final_output, _) = self.invoke_exported_cap(
            &packet.target_cap,
            op_ref.op_bit,
            &op_ref.target_prefix,
            registry,
            &[],
            &[],
            caller_entropy,
            |cell| exec_fn(cell, op_ref, resolved_in),
        )?;

        let mut ent_pre = caller_entropy;
        ent_pre[0] ^= 0x5A;
        let c_pre_res = DagPcdEngine::prove_node_zk_with_budget(
            &DagPcdNode {
                vk_domain: CAPTP_PROMISE_VK_DOMAIN,
                parents: vec![(&packet.origin_cert, &packet.origin_open)],
                local_delta: 0,
                local_secret: promise_origin_binding_words(
                    packet.pipelined_promise.promise_id,
                    packet.pipelined_promise.origin_vat,
                    self.vat_id,
                    &packet.target_cap.bus_port,
                    &packet.op,
                    &auth_membranes,
                ),
            },
            DagPcdSecurityBudget::ZERO_LOSS_128_1M,
            ent_pre,
        );
        let (c_pre_cert, c_pre_open) = match c_pre_res {
            Ok(pair) => pair,
            Err(e) => {
                self.cells.insert(cell_id, backup_cell);
                return Err(e.into());
            }
        };

        let mut ent_merge = caller_entropy;
        ent_merge[0] ^= 0xA5;
        let final_secret = promise_final_output_binding_words(
            &resolution.resolver_cert.export_bus_port,
            &c_pre_cert.export_bus_port,
            final_output,
        );
        let merge_res = DagPcdEngine::prove_node_zk_with_budget(
            &DagPcdNode {
                vk_domain: CAPTP_PROMISE_VK_DOMAIN,
                parents: vec![
                    (&resolution.resolver_cert, &resolution.resolver_open),
                    (&c_pre_cert, &c_pre_open),
                ],
                local_delta: 0,
                local_secret: final_secret,
            },
            DagPcdSecurityBudget::ZERO_LOSS_128_1M,
            ent_merge,
        );
        let (folded_cert, folded_open) = match merge_res {
            Ok(pair) => pair,
            Err(e) => {
                self.cells.insert(cell_id, backup_cell);
                return Err(e.into());
            }
        };
        self.settled_pipelined.insert(settle_key);

        Ok(PipelinedDiamondReceipt {
            vk_domain: CAPTP_PROMISE_VK_DOMAIN,
            budget: DagPcdSecurityBudget::ZERO_LOSS_128_1M,
            origin_port: packet.awaited_origin_port.clone(),
            resolved_promise_port: resolution.resolver_cert.export_bus_port.clone(),
            pipelined_ingress_port: c_pre_cert.export_bus_port.clone(),
            folded_cert: folded_cert.clone(),
            folded_open,
            resolved_open: resolution.resolver_open.clone(),
            c_pre_open,
            final_output,
            diamond_frontier: Some(vec![
                packet.origin_cert.clone(),
                resolution.resolver_cert.clone(),
                c_pre_cert,
                folded_cert,
            ]),
        })
    }

    /// **Project Xanadu Publish (Author Vat A):**
    /// Publishes an immutable persistent (`sensory_core`) subtree into `bank`, returning a compact
    /// `50 B`-root [`XanaduCitation`].
    pub fn publish_xanadu_subtree(
        &self,
        bank: &mut XanaduSubtreeBank,
        subtree: PrefixRadixUmem,
        author_owner_root: [u8; 32],
        royalty_per_tick: u64,
        logical_words: u64,
    ) -> Result<XanaduCitation, CapTpError> {
        let content_root = bank.publish(subtree)?;
        Ok(XanaduCitation {
            author_vat: self.vat_id,
            author_owner_root,
            content_root,
            royalty_per_tick,
            logical_words,
        })
    }

    /// **Project Xanadu Mount & Automatic PayWord Session Opening (Reader Vat B):**
    /// Mounts `citation`'s `50 B` content-addressed Merkle root at `mount_prefix` inside `cell_id`
    /// (verifying persistence & exact `Digest50` match!) and opens paired `DRGPAYW/v1` `TurboSHAKE12`
    /// micro-royalty channels (`XanaduReaderChannel` + `XanaduAuthorMeter`).
    #[allow(clippy::too_many_arguments)]
    pub fn mount_xanadu_transclusion(
        &mut self,
        cell_id: CellId,
        mount_prefix: BitPrefix,
        citation: &XanaduCitation,
        bank: &XanaduSubtreeBank,
        payer_seed: [u8; 32],
        max_ticks: u64,
        expiry_slot: u64,
        payer_refund_owner_root: [u8; 32],
        max_step_ticks: u32,
    ) -> Result<(XanaduReaderChannel, XanaduAuthorMeter), CapTpError> {
        let subtree = bank
            .get(&citation.content_root)
            .ok_or(CapTpError::TransclusionNotFound(citation.content_root))?;
        if subtree.sensory_core() != *subtree {
            return Err(CapTpError::TransclusionRequiresPersistentSensory);
        }
        if subtree.root() != citation.content_root {
            return Err(CapTpError::TransclusionDigestMismatch);
        }

        // Validate & construct both PayWord channel halves BEFORE mutating `cell.tree` (`M-4`)!
        let cell_ref = self
            .cells
            .get(&cell_id)
            .ok_or(CapTpError::CellNotFound(cell_id))?;
        let staged_tree = cell_ref
            .tree
            .set_at(&mount_prefix, PrefixRadixUmem::BlindSibling(citation.content_root))?;

        let scope = xanadu_payword_scope(citation.author_vat, self.vat_id, &citation.content_root);
        let reader = XanaduReaderChannel::open(
            citation.clone(),
            self.vat_id,
            scope,
            payer_seed,
            max_ticks,
            expiry_slot,
            payer_refund_owner_root,
        )?;
        let terms = *reader.terms();
        let verifier = ShieldedPayWordVerifier::new(terms, scope, max_step_ticks)?;

        // Commit cell mount ONLY after both channel halves succeeded!
        let cell = self
            .cells
            .get_mut(&cell_id)
            .ok_or(CapTpError::CellNotFound(cell_id))?;
        cell.tree = staged_tree;
        cell.mounted_xanadu
            .insert(mount_prefix, citation.clone());
        Ok((
            reader,
            XanaduAuthorMeter {
                citation_root: citation.content_root,
                royalty_per_tick: citation.royalty_per_tick,
                verifier,
                accepted_ticks: 0,
                total_royalties_earned: 0,
            },
        ))
    }
}

// ================================================================================================
// 4. O(1) Copy-on-Write Multiverse Forking (50 B) & ConservationOfMatterFloor Border Wormhole
// ================================================================================================

/// Immutable content-addressed node inside [`MultiverseStore`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CowUmemNode {
    Empty,
    Leaf(UmemRegionSlot),
    Branch { left: Digest50, right: Digest50 },
}

/// Content-addressed item/avatar living at a [`BitPrefix`] inside a multiverse timeline.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MatterItem {
    pub item_id: u64,
    pub label: [u8; 16],
    pub mass: u64,
    pub prefix: BitPrefix,
    pub leaf_slot: UmemRegionSlot,
}

/// Canonical 32-byte nullifier for a consumed [`MatterItem`] bound to the universe's genesis
/// anchor (`C-3`: prevents reusing a consumed input item across multiple crafts).
pub fn matter_item_nullifier(genesis_commit: &[u8; 48], item: &MatterItem) -> [u8; 32] {
    let leaf_dig = item.leaf_slot.leaf_digest();
    digest32_ts(
        b"captp.multiverse.item_nullifier.v1",
        &[
            genesis_commit,
            &item.item_id.to_le_bytes(),
            &item.label,
            &item.mass.to_le_bytes(),
            &item.prefix.canonical_bytes(),
            &leaf_dig,
        ],
    )
}

/// Canonical 4-word cryptographic commitment binding a [`MatterItem`], pre/post world roots, and
/// consumed input nullifiers into `dag_pcd_node.sembook`'s `local_secret` / `state_tag` (`C-3`).
pub fn item_craft_binding_words(
    item: &MatterItem,
    pre_world_root: &Digest50,
    post_world_root: &Digest50,
    consumed_nullifiers: &[[u8; 32]],
) -> [u64; 4] {
    let leaf_dig = item.leaf_slot.leaf_digest();
    let mut nf_bytes = Vec::with_capacity(8 + consumed_nullifiers.len() * 32);
    nf_bytes.extend_from_slice(&(consumed_nullifiers.len() as u64).to_le_bytes());
    for nf in consumed_nullifiers {
        nf_bytes.extend_from_slice(nf);
    }
    let d = digest32_ts(
        b"captp.multiverse.item_bind.v2",
        &[
            &item.item_id.to_le_bytes(),
            &item.label,
            &item.mass.to_le_bytes(),
            &item.prefix.canonical_bytes(),
            &leaf_dig,
            pre_world_root,
            post_world_root,
            &nf_bytes,
        ],
    );
    bytes32_to_words4(&d)
}

/// Recompute the exact `state_tag` checked in-circuit by `dag_pcd_node.sembook` from parent
/// payloads and `local_secret`, allowing [`WormholeBorderMembrane`] to verify that the claimed
/// [`MatterItem`] matches the `Qrom148` `DagPcd` tip proof!
fn expected_dag_pcd_state_tag(
    vk_domain: u64,
    parent_payloads: &[DagPcdPayload],
    local_secret: [u64; 4],
) -> u64 {
    let mut pay_acc = [0u64; 4];
    for p in parent_payloads {
        let pw = p.to_words();
        pay_acc = ts12([
            pay_acc[0], pay_acc[1], pay_acc[2], pay_acc[3], pw[0], pw[1], pw[2], pw[3],
        ]);
    }
    let sec_fold = ts12([
        vk_domain,
        local_secret[0],
        local_secret[1],
        local_secret[2],
        local_secret[3],
        0,
        0,
        0,
    ]);
    ts12([
        vk_domain,
        pay_acc[0],
        pay_acc[1],
        pay_acc[2],
        pay_acc[3],
        sec_fold[0],
        sec_fold[1],
        sec_fold[2],
    ])[0]
}

/// One timeline inside the multiverse: represented by its `50 B` copy-on-write `world_root`,
/// physics domain, `Arc`-shared `Qrom148` `DagPcd` causal cone frontier (`P-2`: O(1) fork without
/// cloning history vectors!), live conserved matter inventory, and consumed item nullifiers (`C-3`).
#[derive(Clone, Debug)]
pub struct UniverseTimeline {
    pub universe_id: UniverseId,
    pub target: Target,
    pub physics_domain: u64,
    /// `50 B` copy-on-write root into [`MultiverseStore`].
    pub world_root: Digest50,
    pub genesis_port: ZoleanBusPort,
    pub tip_cert: DagPcdCertificate,
    pub tip_open: DagPcdPrivateOpening,
    pub frontier_certs: Arc<Vec<DagPcdCertificate>>,
    pub frontier_edges: Arc<Vec<Vec<usize>>>,
    /// Immediate parent bus openings of the current tip (checked against `tip_cert.parent_bus_ports`).
    pub tip_parent_openings: Arc<Vec<DagPcdPrivateOpening>>,
    /// Live tracked matter items indexed by `BitPrefix` (`C-3` real input accounting).
    pub live_items: Arc<BTreeMap<BitPrefix, MatterItem>>,
    /// Consumed matter-item nullifiers (`C-3` prevents double-consuming the same input!).
    pub consumed_nullifiers: Arc<BTreeSet<[u8; 32]>>,
}

/// Persistent copy-on-write Merkle CAS storing shared [`PrefixRadixUmem`] multiverse timelines.
///
/// Forking a world copies **only its `50 B` `Digest50` root** (`O(1)` time and `O(1)` space);
/// mutating a leaf allocates only `O(depth)` path-copied `Branch` nodes while every untouched
/// subtree remains structurally shared across universes.
#[derive(Clone, Debug, Default)]
pub struct MultiverseStore {
    nodes: BTreeMap<Digest50, CowUmemNode>,
}

impl MultiverseStore {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    /// Intern a full [`PrefixRadixUmem`] tree into the copy-on-write CAS, returning its `50 B` root.
    pub fn intern_tree(&mut self, tree: &PrefixRadixUmem) -> Result<Digest50, CapTpError> {
        match tree {
            PrefixRadixUmem::Empty => {
                let r = PrefixRadixUmem::Empty.root();
                self.nodes.entry(r).or_insert(CowUmemNode::Empty);
                Ok(r)
            }
            PrefixRadixUmem::Leaf(slot) => {
                let r = slot.leaf_digest();
                self.nodes
                    .entry(r)
                    .or_insert_with(|| CowUmemNode::Leaf(slot.clone()));
                Ok(r)
            }
            PrefixRadixUmem::BlindSibling(h) => Ok(*h),
            PrefixRadixUmem::Branch { left, right, .. } => {
                let lr = self.intern_tree(left)?;
                let rr = self.intern_tree(right)?;
                let r = umem_node_digest(&lr, &rr);
                self.nodes
                    .entry(r)
                    .or_insert(CowUmemNode::Branch { left: lr, right: rr });
                Ok(r)
            }
        }
    }

    /// Materialize a `50 B` root from the CAS back into a [`PrefixRadixUmem`] (using
    /// `BlindSibling` for any unopened hashes).
    pub fn materialize(&self, root: Digest50) -> PrefixRadixUmem {
        match self.nodes.get(&root) {
            None => PrefixRadixUmem::BlindSibling(root),
            Some(CowUmemNode::Empty) => PrefixRadixUmem::Empty,
            Some(CowUmemNode::Leaf(slot)) => PrefixRadixUmem::Leaf(slot.clone()),
            Some(CowUmemNode::Branch { left, right }) => {
                PrefixRadixUmem::branch(self.materialize(*left), self.materialize(*right))
            }
        }
    }

    /// Copy-on-write path update at `prefix`: allocates ONLY `O(prefix.len())` new `Branch` nodes
    /// and never mutates any existing universe root!
    pub fn set_leaf_cow(
        &mut self,
        root: Digest50,
        prefix: &BitPrefix,
        new_slot: UmemRegionSlot,
    ) -> Result<Digest50, CapTpError> {
        fn go(
            store: &mut MultiverseStore,
            cur: Digest50,
            bits: &[bool],
            new_slot: UmemRegionSlot,
        ) -> Result<Digest50, PrefixUmemError> {
            let Some((&bit, rest)) = bits.split_first() else {
                let r = new_slot.leaf_digest();
                store
                    .nodes
                    .entry(r)
                    .or_insert(CowUmemNode::Leaf(new_slot));
                return Ok(r);
            };
            let Some(CowUmemNode::Branch { left, right }) = store.nodes.get(&cur).cloned() else {
                return Err(PrefixUmemError::PrefixNotResolvable);
            };
            let (new_left, new_right) = if bit {
                (left, go(store, right, rest, new_slot)?)
            } else {
                (go(store, left, rest, new_slot)?, right)
            };
            let new_root = umem_node_digest(&new_left, &new_right);
            store.nodes.entry(new_root).or_insert(CowUmemNode::Branch {
                left: new_left,
                right: new_right,
            });
            Ok(new_root)
        }
        Ok(go(self, root, prefix.bits(), new_slot)?)
    }

    /// Build a [`BlindFrameSpine`] directly from two copy-on-write roots differing only at `prefix`.
    pub fn blind_frame_for_step(
        &self,
        target: Target,
        prefix: &BitPrefix,
        pre_root: Digest50,
        post_root: Digest50,
    ) -> Result<BlindFrameSpine, CapTpError> {
        let pre_tree = self.materialize(pre_root);
        let post_tree = self.materialize(post_root);
        Ok(BlindFrameSpine::of_step(target, prefix, &pre_tree, &post_tree, None)?)
    }

    /// Create a genesis universe timeline obeying `ConservationOfMatterFloor` (`cumulative_violation = 0`)
    /// with explicit genesis conserved `initial_items` anchored in `initial_world` (`C-3`).
    pub fn create_genesis_universe_with_items(
        &mut self,
        universe_id: UniverseId,
        target: Target,
        initial_world: &PrefixRadixUmem,
        initial_items: Vec<MatterItem>,
        caller_entropy: [u8; 32],
    ) -> Result<UniverseTimeline, CapTpError> {
        let mut live_items = BTreeMap::new();
        for item in initial_items {
            match initial_world.get_at(&item.prefix) {
                Some(PrefixRadixUmem::Leaf(slot)) if slot == &item.leaf_slot => {
                    live_items.insert(item.prefix.clone(), item);
                }
                _ => {
                    return Err(CapTpError::WormholeRefused(
                        WormholeRefusal::MissingOrSpentCraftInput,
                    ));
                }
            }
        }
        let world_root = self.intern_tree(initial_world)?;
        let root_words = bytes32_to_words4(&digest32_ts(b"captp.genesis_root.v1", &[&world_root]));
        let (tip_cert, tip_open) = DagPcdEngine::prove_node_zk_with_budget(
            &DagPcdNode {
                vk_domain: VK_CONSERVATION_FLOOR_DOMAIN,
                parents: vec![],
                local_delta: 0,
                local_secret: root_words,
            },
            DagPcdSecurityBudget::ZERO_LOSS_128_1M,
            caller_entropy,
        )?;
        let genesis_port = tip_cert.export_bus_port.clone();
        Ok(UniverseTimeline {
            universe_id,
            target,
            physics_domain: VK_CONSERVATION_FLOOR_DOMAIN,
            world_root,
            genesis_port,
            frontier_certs: Arc::new(vec![tip_cert.clone()]),
            frontier_edges: Arc::new(vec![vec![]]),
            tip_cert,
            tip_open,
            tip_parent_openings: Arc::new(vec![]),
            live_items: Arc::new(live_items),
            consumed_nullifiers: Arc::new(BTreeSet::new()),
        })
    }

    /// Create a genesis universe timeline obeying `ConservationOfMatterFloor` with no initial items.
    pub fn create_genesis_universe(
        &mut self,
        universe_id: UniverseId,
        target: Target,
        initial_world: &PrefixRadixUmem,
        caller_entropy: [u8; 32],
    ) -> Result<UniverseTimeline, CapTpError> {
        self.create_genesis_universe_with_items(
            universe_id,
            target,
            initial_world,
            Vec::new(),
            caller_entropy,
        )
    }

    /// **`O(1)` Multiverse Timeline Fork (`50 B` Copy-on-Write + `Arc` History Sharing, `P-2`):**
    /// Forks `source` into `new_universe_id` without copying a single CAS node OR cloning the
    /// frontier proof history vectors (`Arc::clone` only!).
    pub fn fork_universe(
        &self,
        source: &UniverseTimeline,
        new_universe_id: UniverseId,
    ) -> UniverseTimeline {
        let mut forked = source.clone();
        forked.universe_id = new_universe_id;
        forked
    }

    /// Execute a REAL `ConservationOfMatterFloor`-obeying craft/transform step on `timeline` (`C-3`):
    /// - Looks up EVERY prefix in `consumed_prefixes` in `timeline.live_items`,
    /// - Verifies each consumed item actually lives at that prefix in `self` (matching leaf digest!)
    ///   and its nullifier is NOT in `timeline.consumed_nullifiers`,
    /// - Sums the real masses of the consumed items and enforces `actual_consumed_mass == item.mass`,
    /// - Consumes those items (recording their nullifiers and clearing unused source slots), writes
    ///   `item`, and binds `(pre_world_root, post_world_root, consumed_nullifiers, item)` into the
    ///   `Qrom148` `DagPcd` `state_tag`!
    pub fn step_conserving_craft(
        &mut self,
        timeline: &mut UniverseTimeline,
        consumed_prefixes: &[BitPrefix],
        item: MatterItem,
        caller_entropy: [u8; 32],
    ) -> Result<WormholeCrossingRequest, CapTpError> {
        let pre_world_root = timeline.world_root;
        let pre_tree = self.materialize(pre_world_root);
        let mut consumed_mass = 0u64;
        let mut consumed_nullifiers = Vec::with_capacity(consumed_prefixes.len());
        let mut seen_prefixes = BTreeSet::new();
        for pfx in consumed_prefixes {
            if !seen_prefixes.insert(pfx.clone()) {
                return Err(CapTpError::WormholeRefused(
                    WormholeRefusal::MissingOrSpentCraftInput,
                ));
            }
            let Some(src_item) = timeline.live_items.get(pfx) else {
                return Err(CapTpError::WormholeRefused(
                    WormholeRefusal::MissingOrSpentCraftInput,
                ));
            };
            match pre_tree.get_at(pfx) {
                Some(PrefixRadixUmem::Leaf(slot)) if slot == &src_item.leaf_slot => {}
                _ => {
                    return Err(CapTpError::WormholeRefused(
                        WormholeRefusal::MissingOrSpentCraftInput,
                    ));
                }
            }
            let nf = matter_item_nullifier(&timeline.genesis_port.commit, src_item);
            if timeline.consumed_nullifiers.contains(&nf) {
                return Err(CapTpError::WormholeRefused(
                    WormholeRefusal::MissingOrSpentCraftInput,
                ));
            }
            consumed_mass = consumed_mass
                .checked_add(src_item.mass)
                .ok_or(CapTpError::WormholeRefused(
                    WormholeRefusal::UnbalancedItemCraft {
                        consumed_mass: u64::MAX,
                        produced_mass: item.mass,
                    },
                ))?;
            consumed_nullifiers.push(nf);
        }
        if consumed_mass != item.mass {
            return Err(CapTpError::WormholeRefused(
                WormholeRefusal::UnbalancedItemCraft {
                    consumed_mass,
                    produced_mass: item.mass,
                },
            ));
        }

        // Apply world-root COW update: clear any consumed prefix distinct from `item.prefix`, then write `item`.
        let mut cur_root = pre_world_root;
        for pfx in consumed_prefixes {
            if pfx != &item.prefix {
                cur_root = self.set_leaf_cow(
                    cur_root,
                    pfx,
                    UmemRegionSlot::ConfluentJoin { carrier_digest: [0u8; 50] },
                )?;
            }
        }
        let step_pre_root = cur_root;
        let post_world_root =
            self.set_leaf_cow(step_pre_root, &item.prefix, item.leaf_slot.clone())?;
        let blind_frame = self.blind_frame_for_step(
            timeline.target,
            &item.prefix,
            step_pre_root,
            post_world_root,
        )?;
        let bind_secret = item_craft_binding_words(
            &item,
            &step_pre_root,
            &post_world_root,
            &consumed_nullifiers,
        );
        let parent_open = timeline.tip_open.clone();
        let parent_idx = timeline.frontier_certs.len() - 1;

        let (next_cert, next_open) = DagPcdEngine::prove_node_zk_with_budget(
            &DagPcdNode {
                vk_domain: timeline.physics_domain,
                parents: vec![(&timeline.tip_cert, &timeline.tip_open)],
                local_delta: 0,
                local_secret: bind_secret,
            },
            DagPcdSecurityBudget::ZERO_LOSS_128_1M,
            caller_entropy,
        )?;

        let mut next_items = (*timeline.live_items).clone();
        for pfx in consumed_prefixes {
            next_items.remove(pfx);
        }
        next_items.insert(item.prefix.clone(), item.clone());
        let mut next_nfs = (*timeline.consumed_nullifiers).clone();
        for &nf in &consumed_nullifiers {
            next_nfs.insert(nf);
        }
        let mut next_certs = (*timeline.frontier_certs).clone();
        next_certs.push(next_cert.clone());
        let mut next_edges = (*timeline.frontier_edges).clone();
        next_edges.push(vec![parent_idx]);

        timeline.world_root = post_world_root;
        timeline.tip_cert = next_cert.clone();
        timeline.tip_open = next_open.clone();
        timeline.tip_parent_openings = Arc::new(vec![parent_open.clone()]);
        timeline.frontier_certs = Arc::new(next_certs);
        timeline.frontier_edges = Arc::new(next_edges);
        timeline.live_items = Arc::new(next_items);
        timeline.consumed_nullifiers = Arc::new(next_nfs);

        Ok(WormholeCrossingRequest {
            item,
            source_universe: timeline.universe_id,
            pre_world_root: step_pre_root,
            post_world_root,
            consumed_nullifiers,
            blind_frame,
            tip_cert: next_cert,
            tip_open: next_open,
            tip_parent_openings: vec![parent_open],
            frontier_certs: (*timeline.frontier_certs).clone(),
            frontier_edges: (*timeline.frontier_edges).clone(),
        })
    }

    /// Execute a "creative-mode infinite-spawn" step (`spawned_mass > 0` conjured out of thin air!).
    pub fn step_creative_spawn(
        &mut self,
        timeline: &mut UniverseTimeline,
        item: MatterItem,
        spawned_mass: u64,
        switch_to_creative_domain: bool,
        caller_entropy: [u8; 32],
    ) -> Result<WormholeCrossingRequest, CapTpError> {
        if spawned_mass == 0 {
            return Err(CapTpError::WormholeRefused(
                WormholeRefusal::UnbalancedItemCraft {
                    consumed_mass: 0,
                    produced_mass: 0,
                },
            ));
        }
        let pre_world_root = timeline.world_root;
        let post_world_root =
            self.set_leaf_cow(pre_world_root, &item.prefix, item.leaf_slot.clone())?;
        let blind_frame =
            self.blind_frame_for_step(timeline.target, &item.prefix, pre_world_root, post_world_root)?;
        let bind_secret = item_craft_binding_words(&item, &pre_world_root, &post_world_root, &[]);

        if switch_to_creative_domain {
            timeline.physics_domain = VK_CREATIVE_SPAWN_DOMAIN;
            let (next_cert, next_open) = DagPcdEngine::prove_node_zk_with_budget(
                &DagPcdNode {
                    vk_domain: VK_CREATIVE_SPAWN_DOMAIN,
                    parents: vec![],
                    local_delta: spawned_mass,
                    local_secret: bind_secret,
                },
                DagPcdSecurityBudget::ZERO_LOSS_128_1M,
                caller_entropy,
            )?;
            let mut next_items = (*timeline.live_items).clone();
            next_items.insert(item.prefix.clone(), item.clone());
            timeline.world_root = post_world_root;
            timeline.tip_cert = next_cert.clone();
            timeline.tip_open = next_open.clone();
            timeline.tip_parent_openings = Arc::new(vec![]);
            timeline.frontier_certs = Arc::new(vec![next_cert.clone()]);
            timeline.frontier_edges = Arc::new(vec![vec![]]);
            timeline.live_items = Arc::new(next_items);
            return Ok(WormholeCrossingRequest {
                item,
                source_universe: timeline.universe_id,
                pre_world_root,
                post_world_root,
                consumed_nullifiers: vec![],
                blind_frame,
                tip_cert: next_cert,
                tip_open: next_open,
                tip_parent_openings: vec![],
                frontier_certs: (*timeline.frontier_certs).clone(),
                frontier_edges: (*timeline.frontier_edges).clone(),
            });
        }

        let parent_open = timeline.tip_open.clone();
        let parent_idx = timeline.frontier_certs.len() - 1;
        let (next_cert, next_open) = DagPcdEngine::prove_node_zk_with_budget(
            &DagPcdNode {
                vk_domain: timeline.physics_domain,
                parents: vec![(&timeline.tip_cert, &timeline.tip_open)],
                local_delta: spawned_mass,
                local_secret: bind_secret,
            },
            DagPcdSecurityBudget::ZERO_LOSS_128_1M,
            caller_entropy,
        )?;

        let mut next_items = (*timeline.live_items).clone();
        next_items.insert(item.prefix.clone(), item.clone());
        let mut next_certs = (*timeline.frontier_certs).clone();
        next_certs.push(next_cert.clone());
        let mut next_edges = (*timeline.frontier_edges).clone();
        next_edges.push(vec![parent_idx]);
        timeline.world_root = post_world_root;
        timeline.tip_cert = next_cert.clone();
        timeline.tip_open = next_open.clone();
        timeline.tip_parent_openings = Arc::new(vec![parent_open.clone()]);
        timeline.frontier_certs = Arc::new(next_certs);
        timeline.frontier_edges = Arc::new(next_edges);
        timeline.live_items = Arc::new(next_items);

        Ok(WormholeCrossingRequest {
            item,
            source_universe: timeline.universe_id,
            pre_world_root,
            post_world_root,
            consumed_nullifiers: vec![],
            blind_frame,
            tip_cert: next_cert,
            tip_open: next_open,
            tip_parent_openings: vec![parent_open],
            frontier_certs: (*timeline.frontier_certs).clone(),
            frontier_edges: (*timeline.frontier_edges).clone(),
        })
    }
}

/// Proof-carrying request to move a [`MatterItem`] across a [`WormholeBorderMembrane`] from an
/// alternate timeline (`Universe_B`) into `Universe_A`.
#[derive(Clone, Debug)]
pub struct WormholeCrossingRequest {
    pub item: MatterItem,
    pub source_universe: UniverseId,
    pub pre_world_root: Digest50,
    pub post_world_root: Digest50,
    pub consumed_nullifiers: Vec<[u8; 32]>,
    pub blind_frame: BlindFrameSpine,
    pub tip_cert: DagPcdCertificate,
    pub tip_open: DagPcdPrivateOpening,
    pub tip_parent_openings: Vec<DagPcdPrivateOpening>,
    pub frontier_certs: Vec<DagPcdCertificate>,
    pub frontier_edges: Vec<Vec<usize>>,
}

/// Law-checked inter-timeline border membrane admitting an item/avatar from `Universe_B` into
/// `Universe_A` **iff**:
/// 1. Its revocable [`MembraneId`] is live;
/// 2. The crossing has NOT already been admitted (`M-3` replay guard);
/// 3. Its `Qrom148` `DagPcd` causal cone is a **connected topological DAG** where node `0` is
///    `common_ancestor_port`, every node `i > 0` has parents and is reachable from `0`, AND every
///    node reaches `tip = n - 1` (`C-2`: rejects disconnected `[ancestor, orphan_tip]` frontiers!);
/// 4. Every ancestor turn obeyed `ConservationOfMatterFloor` (`cumulative_value == 0`);
/// 5. The item's [`BlindFrameSpine`] and `state_tag` cryptographically bind `(pre_world_root,
///    post_world_root, consumed_nullifiers, item)` (`C-3`);
/// 6. Destination `live_items` and causal history advance on admission (`M-3`)!
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WormholeBorderMembrane {
    pub membrane_id: MembraneId,
    pub dest_universe: UniverseId,
    pub common_ancestor_port: ZoleanBusPort,
    pub required_physics_domain: u64,
    pub budget: DagPcdSecurityBudget,
    /// Non-replayable admitted crossing digests (`M-3`).
    pub consumed_crossings: BTreeSet<[u8; 32]>,
}

/// Enforce full connected topological reachability from pinned root `0` (`common_ancestor`) to
/// `tip = n - 1` (`C-2`):
/// - `edges[0]` is empty,
/// - every node `i > 0` has `!edges[i].is_empty()` and `∀ p ∈ edges[i], p < i`,
/// - every node `i` is reachable forward from `0`, AND every node `i` reaches `n - 1` backward.
fn verify_connected_ancestor_to_tip(edges: &[Vec<usize>]) -> Result<(), CapTpError> {
    let n = edges.len();
    if n < 2 || !edges[0].is_empty() {
        return Err(CapTpError::WormholeRefused(
            WormholeRefusal::DisconnectedCausalCone,
        ));
    }
    let mut from_root = vec![false; n];
    from_root[0] = true;
    for (i, parents) in edges.iter().enumerate().skip(1) {
        if parents.is_empty() {
            return Err(CapTpError::WormholeRefused(
                WormholeRefusal::DisconnectedCausalCone,
            ));
        }
        let mut reaches_from_root = false;
        for &p in parents {
            if p >= i {
                return Err(CapTpError::WormholeRefused(
                    WormholeRefusal::DisconnectedCausalCone,
                ));
            }
            if from_root[p] {
                reaches_from_root = true;
            }
        }
        if !reaches_from_root {
            return Err(CapTpError::WormholeRefused(
                WormholeRefusal::DisconnectedCausalCone,
            ));
        }
        from_root[i] = true;
    }
    if !from_root[n - 1] {
        return Err(CapTpError::WormholeRefused(
            WormholeRefusal::DisconnectedCausalCone,
        ));
    }
    // Also verify every listed node lies in the backward causal cone of `tip = n - 1` (no unrelated islands).
    let mut to_tip = vec![false; n];
    to_tip[n - 1] = true;
    for i in (0..n).rev() {
        if to_tip[i] {
            for &p in &edges[i] {
                to_tip[p] = true;
            }
        }
    }
    if !to_tip.into_iter().all(|b| b) {
        return Err(CapTpError::WormholeRefused(
            WormholeRefusal::DisconnectedCausalCone,
        ));
    }
    Ok(())
}

impl WormholeBorderMembrane {
    pub fn open(
        membrane_id: MembraneId,
        dest_timeline: &UniverseTimeline,
        registry: &MembraneRegistry,
    ) -> Result<Self, CapTpError> {
        if !registry.is_live(membrane_id) {
            return Err(CapTpError::WormholeRefused(
                WormholeRefusal::BorderMembraneRevoked(membrane_id),
            ));
        }
        Ok(Self {
            membrane_id,
            dest_universe: dest_timeline.universe_id,
            common_ancestor_port: dest_timeline.genesis_port.clone(),
            required_physics_domain: VK_CONSERVATION_FLOOR_DOMAIN,
            budget: DagPcdSecurityBudget::ZERO_LOSS_128_1M,
            consumed_crossings: BTreeSet::new(),
        })
    }

    /// Inspect `req` and, iff every border invariant holds (connected cone `C-2`, non-replayable
    /// crossing `M-3`, real conserved inputs `C-3`, live membrane), mount `req.item` into
    /// `dest_timeline` at `dest_mount_prefix` via copy-on-write and advance `dest_timeline`'s
    /// causal history (`M-3`)!
    pub fn admit_crossing(
        &mut self,
        registry: &MembraneRegistry,
        store: &mut MultiverseStore,
        dest_timeline: &mut UniverseTimeline,
        dest_mount_prefix: &BitPrefix,
        req: &WormholeCrossingRequest,
    ) -> Result<Digest50, CapTpError> {
        if !registry.is_live(self.membrane_id) {
            return Err(CapTpError::WormholeRefused(
                WormholeRefusal::BorderMembraneRevoked(self.membrane_id),
            ));
        }
        if dest_timeline.universe_id != self.dest_universe {
            return Err(CapTpError::WormholeRefused(
                WormholeRefusal::ItemBindingMismatch("destination universe id mismatch"),
            ));
        }
        let crossing_id = digest32_ts(
            b"captp.wormhole.crossing.v1",
            &[
                &req.source_universe.to_le_bytes(),
                &req.tip_cert.export_bus_port.commit,
                &req.post_world_root,
            ],
        );
        if self.consumed_crossings.contains(&crossing_id) {
            return Err(CapTpError::WormholeRefused(WormholeRefusal::CrossingReplay));
        }
        if req.tip_cert.vk_domain != self.required_physics_domain {
            return Err(CapTpError::WormholeRefused(
                WormholeRefusal::ForeignPhysicsDomain {
                    expected: self.required_physics_domain,
                    got: req.tip_cert.vk_domain,
                },
            ));
        }
        if req.frontier_certs.len() < 2
            || req.frontier_certs[0].export_bus_port != self.common_ancestor_port
        {
            return Err(CapTpError::WormholeRefused(
                WormholeRefusal::AncestorAnchorMismatch,
            ));
        }
        if req.frontier_certs.last().map(|c| &c.export_bus_port)
            != Some(&req.tip_cert.export_bus_port)
        {
            return Err(CapTpError::WormholeRefused(
                WormholeRefusal::ItemBindingMismatch("frontier tip does not match tip_cert"),
            ));
        }
        // Enforce FULL connected topological reachability from `0` (`common_ancestor`) to `tip` (`C-2`)!
        verify_connected_ancestor_to_tip(&req.frontier_edges)?;

        // Verify the entire linked causal-cone DAG frontier under `Qrom148` (`ZERO_LOSS_128_1M`)!
        DagPcdEngine::verify_linked_dag_frontier_with_budget(
            self.required_physics_domain,
            self.budget,
            &req.frontier_certs,
            &req.frontier_edges,
        )
        .map_err(|e| CapTpError::WormholeRefused(WormholeRefusal::InvalidCausalCone(e)))?;

        // Check `tip_open` authentically opens `tip_cert`'s `48 B` `DRGLINK/BUS/v1` port.
        let expected_com = drglink_commit48(
            DAG_PCD_BUS_SCHEMA,
            req.tip_open.payload.to_words(),
            req.tip_open.export_salt,
        );
        if req.tip_cert.export_bus_port.commit != expected_com {
            return Err(CapTpError::WormholeRefused(
                WormholeRefusal::ItemBindingMismatch("tip_open does not match tip_cert commit48"),
            ));
        }
        if req.tip_open.payload.cumulative_value != 0 {
            return Err(CapTpError::WormholeRefused(
                WormholeRefusal::ConservationFloorViolated {
                    cumulative_violation: req.tip_open.payload.cumulative_value,
                },
            ));
        }
        req.blind_frame
            .verify_climb()
            .map_err(|e| CapTpError::WormholeRefused(WormholeRefusal::InvalidBlindFrame(e)))?;
        if req.blind_frame.pre_tree_root != req.pre_world_root
            || req.blind_frame.post_tree_root != req.post_world_root
            || req.blind_frame.post_active_slot != req.item.leaf_slot
            || req.blind_frame.active_prefix != req.item.prefix
        {
            return Err(CapTpError::WormholeRefused(
                WormholeRefusal::ItemBindingMismatch("blind frame does not match claimed item"),
            ));
        }
        if req.tip_parent_openings.len() != req.tip_cert.parent_bus_ports.len() {
            return Err(CapTpError::WormholeRefused(
                WormholeRefusal::ItemBindingMismatch("tip_parent_openings count mismatch"),
            ));
        }
        let mut parent_payloads = Vec::with_capacity(req.tip_parent_openings.len());
        for (p_open, p_port) in req
            .tip_parent_openings
            .iter()
            .zip(&req.tip_cert.parent_bus_ports)
        {
            let p_com = drglink_commit48(
                DAG_PCD_BUS_SCHEMA,
                p_open.payload.to_words(),
                p_open.export_salt,
            );
            if p_port.commit != p_com || p_port.schema != DAG_PCD_BUS_SCHEMA {
                return Err(CapTpError::WormholeRefused(
                    WormholeRefusal::ItemBindingMismatch(
                        "tip_parent_openings does not match tip_cert parent_bus_ports commit48",
                    ),
                ));
            }
            parent_payloads.push(p_open.payload);
        }
        let bind_secret = item_craft_binding_words(
            &req.item,
            &req.pre_world_root,
            &req.post_world_root,
            &req.consumed_nullifiers,
        );
        let want_tag = expected_dag_pcd_state_tag(
            self.required_physics_domain,
            &parent_payloads,
            bind_secret,
        );
        if req.tip_open.payload.state_tag != want_tag {
            return Err(CapTpError::WormholeRefused(
                WormholeRefusal::ItemBindingMismatch("item craft commitment does not match DagPcd state_tag"),
            ));
        }

        let new_dest_root =
            store.set_leaf_cow(dest_timeline.world_root, dest_mount_prefix, req.item.leaf_slot.clone())?;

        // Advance `dest_timeline`'s causal history (`M-3`) with a real conservation-domain merge node!
        let mut mounted_item = req.item.clone();
        mounted_item.prefix = dest_mount_prefix.clone();
        let merge_secret = item_craft_binding_words(
            &mounted_item,
            &dest_timeline.world_root,
            &new_dest_root,
            &[crossing_id],
        );
        let dest_parent_open = dest_timeline.tip_open.clone();
        let dest_parent_idx = dest_timeline.frontier_certs.len() - 1;
        let (merge_cert, merge_open) = DagPcdEngine::prove_node_zk_with_budget(
            &DagPcdNode {
                vk_domain: dest_timeline.physics_domain,
                parents: vec![
                    (&dest_timeline.tip_cert, &dest_timeline.tip_open),
                    (&req.tip_cert, &req.tip_open),
                ],
                local_delta: 0,
                local_secret: merge_secret,
            },
            self.budget,
            crossing_id,
        )?;

        self.consumed_crossings.insert(crossing_id);
        let mut next_items = (*dest_timeline.live_items).clone();
        next_items.insert(dest_mount_prefix.clone(), mounted_item);
        let mut next_certs = (*dest_timeline.frontier_certs).clone();
        let src_tip_idx = next_certs.len();
        next_certs.push(req.tip_cert.clone());
        next_certs.push(merge_cert.clone());
        let mut next_edges = (*dest_timeline.frontier_edges).clone();
        next_edges.push(vec![]); // imported verified external tip
        next_edges.push(vec![dest_parent_idx, src_tip_idx]);

        dest_timeline.world_root = new_dest_root;
        dest_timeline.tip_cert = merge_cert;
        dest_timeline.tip_open = merge_open;
        dest_timeline.tip_parent_openings = Arc::new(vec![dest_parent_open, req.tip_open.clone()]);
        dest_timeline.frontier_certs = Arc::new(next_certs);
        dest_timeline.frontier_edges = Arc::new(next_edges);
        dest_timeline.live_items = Arc::new(next_items);
        Ok(new_dest_root)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bushel_host::GrantScope;
    use dsig_twist::UmemRoot;
    use std::time::Instant;

    fn make_world_tree(seed: u8) -> PrefixRadixUmem {
        let left_ram = UmemRegionSlot::from_twist_root(8, UmemRoot::D32([seed; 32]));
        let right_item = UmemRegionSlot::from_twist_root(8, UmemRoot::D32([seed.wrapping_add(1); 32]));
        let right_rom = UmemRegionSlot::RoShoutPage {
            log_words: 6,
            table_commit: [seed.wrapping_add(2); 50],
        };
        PrefixRadixUmem::branch(
            PrefixRadixUmem::Leaf(left_ram),
            PrefixRadixUmem::branch(
                PrefixRadixUmem::Leaf(right_item),
                PrefixRadixUmem::Leaf(right_rom),
            ),
        )
    }

    fn attenuated_grant(root: PrincipalId, holder: PrincipalId, target: Target, ops: u64) -> AuthGrant {
        AuthGrant {
            root,
            holder,
            scope: GrantScope::on(target),
            ops_mask: ops,
            offset: 0,
            cap: 1_000,
            expiry_era: 1_000,
            caveats: vec![],
        }
    }

    #[test]
    fn phi_transitive_revocable_membrane_and_3party_wormhole_handoff_e2e() {
        let signer_a = MlDsa44VatSigner::from_seed([0xA1; 32]);
        let signer_b = MlDsa44VatSigner::from_seed([0xB2; 32]);
        let signer_c = MlDsa44VatSigner::from_seed([0xC3; 32]);

        let (vat_a_id, vat_b_id, vat_c_id) = (10u64, 20u64, 30u64);
        let (prin_a, prin_b, prin_c) = (100u64, 200u64, 300u64);
        let target_b: Target = Target::index(7, 2);
        let target_c: Target = Target::index(7, 3);

        let mut vat_a = CapTpVat::new(vat_a_id, prin_a, signer_a.public_key());
        let mut vat_b = CapTpVat::new(vat_b_id, prin_b, signer_b.public_key());
        let mut vat_c = CapTpVat::new(vat_c_id, prin_c, signer_c.public_key());

        // Enroll peer ML-DSA-44 keys (zero chain!).
        vat_c.enroll_peer(vat_a_id, prin_a, signer_a.public_key());
        vat_c.enroll_peer(vat_b_id, prin_b, signer_b.public_key());

        vat_b.add_cell(1, target_b, make_world_tree(0x20));
        vat_b.mint_local_cap(prin_b, 0).unwrap();

        vat_c.add_cell(1, target_c, make_world_tree(0x30));
        vat_c.add_cell(2, target_c, make_world_tree(0x40));
        vat_c.mint_local_cap(prin_c, 0).unwrap();

        // Bare-metal intra-vat positional invocation works at native speed.
        let pre_root = vat_c
            .invoke_local_cell(prin_c, 0, 1, 0, |cell, _| Ok(cell.tree.root()))
            .unwrap();
        assert_eq!(pre_root, vat_c.cell(1).unwrap().tree.root());

        // Create two membranes: M_C (controlled by Vat C) and M_B (controlled by Vat B).
        let mut reg = MembraneRegistry::new();
        let m_c: MembraneId = 9001;
        let m_b: MembraneId = 9002;
        vat_c.create_membrane(&mut reg, m_c, [0xC0; 50]).unwrap();
        vat_b.create_membrane(&mut reg, m_b, [0xB0; 50]).unwrap();

        // Vat A also owns a local cell-1 cap that it passes AS AN ARGUMENT into Vat C through `m_c`!
        let target_a: Target = Target::index(7, 1);
        vat_a.add_cell(1, target_a, make_world_tree(0x10));
        vat_a.mint_local_cap(prin_a, 0).unwrap();
        let cap_a_callback = vat_a
            .export_via_phi(
                prin_a,
                0,
                1,
                RegionScope::Object(target_a.bushel, target_a.instance),
                attenuated_grant(prin_a, prin_c, target_a, 0b001),
                &[],
                &reg,
                [0x10; 32],
            )
            .unwrap();

        // Vat C exports `cap_ac` to Vat A through membrane `m_c`, and holds an inner cell-2 cap
        // that will be RETURNED through `cap_ac` (testing bidirectional transitive wrapping!).
        let cap_ac = vat_c
            .export_via_phi(
                prin_c,
                0,
                1,
                RegionScope::Object(target_c.bushel, target_c.instance),
                attenuated_grant(prin_c, prin_a, target_c, 0b111),
                &[m_c],
                &reg,
                [0x11; 32],
            )
            .unwrap();
        vat_a.import_swiss_cap(cap_ac.clone());
        assert_eq!(vat_a.imported_cap(&cap_ac.swiss_num), Some(&cap_ac));
        let inner_unwrapped = vat_c
            .export_via_phi(
                prin_c,
                0,
                2,
                RegionScope::Object(target_c.bushel, target_c.instance),
                attenuated_grant(prin_c, prin_a, target_c, 0b011),
                &[],
                &reg,
                [0x12; 32],
            )
            .unwrap();
        assert!(inner_unwrapped.membrane_stack.is_empty());

        // Tooth 0: Passing a NAKED argument capability through membrane `m_c` without wrapping is REFUSED!
        assert_eq!(
            vat_c
                .invoke_exported_cap(
                    &cap_ac,
                    0,
                    &BitPrefix::from_bits([false]),
                    &reg,
                    &[cap_a_callback.clone()],
                    &[],
                    [0x12; 32],
                    |cell| Ok(cell.tree.root()),
                )
                .unwrap_err(),
            CapTpError::MembraneStripped(m_c)
        );

        // Wrapping the argument capability through `cap_ac`'s membrane lets it cross cleanly, AND
        // invoking `cap_ac` returning `inner_unwrapped` transitively wraps the returned cap in `m_c`!
        let wrapped_arg_cap = vat_a
            .pass_cap_through_membrane(&cap_a_callback, &cap_ac, &reg, [0x12; 32])
            .unwrap();
        assert!(wrapped_arg_cap.membrane_stack.contains(&m_c));
        let (_, returned) = vat_c
            .invoke_exported_cap(
                &cap_ac,
                0,
                &BitPrefix::from_bits([false]),
                &reg,
                &[wrapped_arg_cap.clone()],
                &[inner_unwrapped],
                [0x13; 32],
                |cell| Ok(cell.tree.root()),
            )
            .unwrap();
        let cap_child = returned[0].clone();
        assert!(cap_child.membrane_stack.contains(&m_c));

        // Vat B exports `cap_ab` to Vat A through membrane `m_b`.
        let cap_ab = vat_b
            .export_via_phi(
                prin_b,
                0,
                1,
                RegionScope::Object(target_b.bushel, target_b.instance),
                attenuated_grant(prin_b, prin_a, target_b, 0b001),
                &[m_b],
                &reg,
                [0x14; 32],
            )
            .unwrap();

        // 3-Party `WormholeHandoff`: Vat A introduces Vat B directly to Vat C (attenuating ops
        // from `0b111` down to `0b001`, preserving BOTH `m_c` and `m_b`, with ZK `Qrom148` binding!).
        let give = vat_a
            .create_wormhole_handoff_give(
                &signer_a,
                &cap_ac,
                &cap_ab,
                &signer_b.public_key(),
                attenuated_grant(prin_c, prin_b, target_c, 0b001),
                RegionScope::Region {
                    bushel_id: target_c.bushel,
                    instance_id: target_c.instance,
                    prefix: BitPrefix::from_bits([false]),
                },
                &[],
                &reg,
                true,
                [0x15; 32],
            )
            .unwrap();
        let cert = vat_b.countersign_wormhole_handoff(&signer_b, give).unwrap();
        // Vat A can now drop completely out of the path!
        let mut vat_a_for_callback_check = vat_a;

        // Vat B redeems `cert` directly at Vat C and receives direct `cap_bc`!
        let cap_bc = vat_c
            .accept_wormhole_handoff(&cert, &reg, [0x16; 32])
            .unwrap();
        assert!(cap_bc.membrane_stack.contains(&m_c));
        assert!(cap_bc.membrane_stack.contains(&m_b));

        // Tooth 1: Replaying the same `WormholeHandoffCert` is rejected (`HandoffReplay`).
        assert_eq!(
            vat_c.accept_wormhole_handoff(&cert, &reg, [0x17; 32]),
            Err(CapTpError::HandoffReplay)
        );

        // Tooth 2: Membrane-stripping forgery attempt on handoff is rejected (`MembraneStripped` / sig)!
        let mut stripped_cert = cert.clone();
        stripped_cert.give.handoff_id[0] ^= 0xFF;
        stripped_cert.give.inherited_membranes.clear();
        assert!(vat_c
            .accept_wormhole_handoff(&stripped_cert, &reg, [0x18; 32])
            .is_err());

        // Vat B invokes Vat C directly on the permitted `[false]` prefix (op 0) — succeeds!
        vat_c
            .invoke_exported_cap(
                &cap_bc,
                0,
                &BitPrefix::from_bits([false]),
                &reg,
                &[],
                &[],
                [0x19; 32],
                |cell| Ok(cell.tree.root()),
            )
            .unwrap();

        // Tooth 3: Vat B cannot use attenuated-away op bit 1 OR sibling prefix `[true]`!
        assert_eq!(
            vat_c
                .invoke_exported_cap(
                    &cap_bc,
                    1,
                    &BitPrefix::from_bits([false]),
                    &reg,
                    &[],
                    &[],
                    [0x1A; 32],
                    |_| Ok(()),
                )
                .unwrap_err(),
            CapTpError::Cap(CapRefusal::NotPermitted)
        );
        assert_eq!(
            vat_c
                .invoke_exported_cap(
                    &cap_bc,
                    0,
                    &BitPrefix::from_bits([true]),
                    &reg,
                    &[],
                    &[],
                    [0x1B; 32],
                    |_| Ok(()),
                )
                .unwrap_err(),
            CapTpError::RegionScopeViolation
        );

        // Tooth 4: Non-controller vat (`vat_b`) cannot revoke `vat_c`'s membrane `m_c`!
        assert!(vat_b.revoke_membrane(&mut reg, m_c).is_err());

        // O(1) Transitive Membrane Revocation: `vat_c.revoke_membrane(m_c)` severs `cap_ac`,
        // `cap_child` (returned), `wrapped_arg_cap` (passed-in), AND `cap_bc` (3-party handoff)
        // simultaneously in O(1)!
        vat_c.revoke_membrane(&mut reg, m_c).unwrap();
        for dead_cap in [&cap_ac, &cap_child, &cap_bc] {
            assert_eq!(
                vat_c
                    .invoke_exported_cap(
                        dead_cap,
                        0,
                        &BitPrefix::from_bits([false]),
                        &reg,
                        &[],
                        &[],
                        [0x1C; 32],
                        |_| Ok(()),
                    )
                    .unwrap_err(),
                CapTpError::MembraneRevoked(m_c)
            );
        }
        assert_eq!(
            vat_a_for_callback_check
                .invoke_exported_cap(
                    &wrapped_arg_cap,
                    0,
                    &BitPrefix::from_bits([false]),
                    &reg,
                    &[],
                    &[],
                    [0x1D; 32],
                    |_| Ok(()),
                )
                .unwrap_err(),
            CapTpError::MembraneRevoked(m_c)
        );
    }

    #[test]
    fn promise_pipelining_1rtt_qrom148_dag_pcd_diamond_verified_by_4th_peer() {
        let signer_a = MlDsa44VatSigner::from_seed([0x21; 32]);
        let signer_b = MlDsa44VatSigner::from_seed([0x22; 32]);
        let signer_c = MlDsa44VatSigner::from_seed([0x23; 32]);

        let (va, vb, vc) = (1u64, 2u64, 3u64);
        let (pa, pb, pc) = (11u64, 22u64, 33u64);
        let (tb, tc): (Target, Target) = (Target::index(9, 2), Target::index(9, 3));

        let mut vat_a = CapTpVat::new(va, pa, signer_a.public_key());
        let mut vat_b = CapTpVat::new(vb, pb, signer_b.public_key());
        let mut vat_c = CapTpVat::new(vc, pc, signer_c.public_key());

        vat_b.add_cell(1, tb, make_world_tree(0x50));
        vat_b.mint_local_cap(pb, 0).unwrap();
        vat_c.add_cell(1, tc, make_world_tree(0x60));
        vat_c.mint_local_cap(pc, 0).unwrap();

        let mut reg = MembraneRegistry::new();
        let m_ab = 501u64;
        let m_ac = 502u64;
        reg.create_membrane(m_ab, vb, [0x51; 50]).unwrap();
        reg.create_membrane(m_ac, vc, [0x52; 50]).unwrap();

        let cap_ab = vat_b
            .export_via_phi(
                pb,
                0,
                1,
                RegionScope::Object(tb.bushel, tb.instance),
                attenuated_grant(pb, pa, tb, 0b11),
                &[m_ab],
                &reg,
                [0x61; 32],
            )
            .unwrap();
        let cap_ac = vat_c
            .export_via_phi(
                pc,
                0,
                1,
                RegionScope::Object(tc.bushel, tc.instance),
                attenuated_grant(pc, pa, tc, 0b11),
                &[m_ac],
                &reg,
                [0x62; 32],
            )
            .unwrap();

        // RTT 0: Vat A allocates `p1` AND immediately pipelines `p2` onto `p1` WITHOUT waiting for Vat B!
        let op1 = VatOp {
            op_bit: 0,
            target_prefix: BitPrefix::from_bits([false]),
            args: [7, 13, 0, 0],
        };
        let op2 = VatOp {
            op_bit: 1,
            target_prefix: BitPrefix::from_bits([true, false]),
            args: [100, 0, 0, 0],
        };
        let (p1, pkt_ab) = vat_a
            .send_eventual(&cap_ab, op1, &reg, [0x63; 32])
            .unwrap();
        assert!(p1.resolved.is_none());
        let (p2, pkt_ac) = vat_a
            .pipeline_send(&pkt_ab, &cap_ac, op2.clone(), &reg)
            .unwrap();
        assert!(p2.membrane_stack.contains(&m_ab));
        assert!(p2.membrane_stack.contains(&m_ac));

        // Vat B resolves `p1` (`7 * 13 = 91`) and forwards `C_p1` directly to Vat C!
        let res_bc = vat_b
            .resolve_eventual(&pkt_ab, &reg, [0x64; 32], |_cell, op| {
                Ok([op.args[0] * op.args[1], 1, 2, 3])
            })
            .unwrap();
        assert_eq!(res_bc.resolved_output[0], 91);

        // Vat C settles `p2` using Vat B's resolved output (`91 + 100 = 191`) and folds the 3-vat
        // causal diamond into ONE constant-size `Qrom148` receipt!
        let receipt = vat_c
            .settle_pipelined(&pkt_ac, &res_bc, &reg, [0x65; 32], |_cell, op, from_b| {
                Ok([from_b[0] + op.args[0], from_b[1], from_b[2], from_b[3]])
            })
            .unwrap();
        assert_eq!(receipt.final_output[0], 191);

        // Any 4th peer (zero chain, never saw A/B/C internals!) verifies BOTH:
        // (a) the single constant-size folded `Qrom148` receipt (no frontier replay), and
        // (b) the full 4-node linked reconvergent diamond frontier!
        let mut succinct_only = receipt.clone();
        succinct_only.diamond_frontier = None;
        let t_succ = Instant::now();
        verify_pipelined_diamond_receipt(&succinct_only).unwrap();
        let succinct_ms = t_succ.elapsed().as_secs_f64() * 1_000.0;

        let t0 = Instant::now();
        verify_pipelined_diamond_receipt(&receipt).unwrap();
        let verify_ms = t0.elapsed().as_secs_f64() * 1_000.0;
        eprintln!(
            "[captp_vat] 4th-peer Qrom148 DagPcd verify: succinct={succinct_ms:.2} ms, full-4node-frontier={verify_ms:.2} ms"
        );
        assert!(succinct_ms < 5_000.0 && verify_ms < 5_000.0);

        // Tooth 1: Revoking `m_ab` (from leg A->B!) blocks Vat C from settling pipelined `p2`!
        let mut vat_c_rev = CapTpVat::new(vc, pc, signer_c.public_key());
        vat_c_rev.add_cell(1, tc, make_world_tree(0x60));
        vat_c_rev.mint_local_cap(pc, 0).unwrap();
        let cap_ac_rev = vat_c_rev
            .export_via_phi(
                pc,
                0,
                1,
                RegionScope::Object(tc.bushel, tc.instance),
                attenuated_grant(pc, pa, tc, 0b11),
                &[m_ac],
                &reg,
                [0x62; 32],
            )
            .unwrap();
        let (_, pkt_ac_rev) = vat_a
            .pipeline_send(&pkt_ab, &cap_ac_rev, op2.clone(), &reg)
            .unwrap();
        let mut reg_revoked = reg.clone();
        reg_revoked.revoke_membrane(m_ab).unwrap();
        assert_eq!(
            vat_c_rev
                .settle_pipelined(&pkt_ac_rev, &res_bc, &reg_revoked, [0x66; 32], |_, _, x| Ok(x))
                .unwrap_err(),
            CapTpError::MembraneRevoked(m_ab)
        );

        // Tooth H-6: Stripping `m_ab` from `pkt_ac.pipelined_promise.membrane_stack` OR
        // `pkt_ac.awaited_membrane_stack` MUST be rejected!
        let mut stripped_mem_pkt = pkt_ac_rev.clone();
        stripped_mem_pkt.pipelined_promise.membrane_stack.retain(|&m| m != m_ab);
        assert_eq!(
            vat_c_rev
                .settle_pipelined(&stripped_mem_pkt, &res_bc, &reg, [0x66; 32], |_, _, x| Ok(x))
                .unwrap_err(),
            CapTpError::MembraneStripped(m_ab)
        );
        let mut stripped_awaited_pkt = pkt_ac_rev.clone();
        stripped_awaited_pkt.awaited_membrane_stack.clear();
        assert_eq!(
            vat_c_rev
                .settle_pipelined(&stripped_awaited_pkt, &res_bc, &reg, [0x66; 32], |_, _, x| Ok(x))
                .unwrap_err(),
            CapTpError::PromisePortMismatch
        );

        // Tooth C-4a: Mutating `res_bc.resolved_output` without re-proving MUST be rejected by Vat C!
        let mut tampered_res = res_bc.clone();
        tampered_res.resolved_output[0] ^= 0xDEAD;
        assert_eq!(
            vat_c_rev
                .settle_pipelined(&pkt_ac_rev, &tampered_res, &reg, [0x66; 32], |_, _, x| Ok(x))
                .unwrap_err(),
            CapTpError::PromiseOutputMismatch
        );

        // Tooth H-5: Replaying `resolve_eventual` on Vat B or `settle_pipelined` on Vat C MUST be rejected!
        assert_eq!(
            vat_b
                .resolve_eventual(&pkt_ab, &reg, [0x67; 32], |_, _| Ok([0; 4]))
                .unwrap_err(),
            CapTpError::PromiseAlreadyResolved(p1.promise_id)
        );
        assert_eq!(
            vat_c
                .settle_pipelined(&pkt_ac, &res_bc, &reg, [0x68; 32], |_, _, x| Ok(x))
                .unwrap_err(),
            CapTpError::PromiseAlreadyResolved(p2.promise_id)
        );

        // Tooth C-4b: Mutating `receipt.final_output` MUST be rejected by 4th-peer verifier!
        let mut tampered_final = receipt.clone();
        tampered_final.final_output[0] ^= 0x1337;
        assert_eq!(
            verify_pipelined_diamond_receipt(&tampered_final),
            Err(CapTpError::PromiseOutputMismatch)
        );

        // Tooth 2: Downgrading the receipt budget from `Qrom148` (`ZERO_LOSS_128_1M`) to
        // `Standard128` (`max_log2_cone_nodes = 0`) is rejected!
        let mut downgraded = receipt.clone();
        downgraded.budget = DagPcdSecurityBudget::new(128, 0);
        assert!(verify_pipelined_diamond_receipt(&downgraded).is_err());

        // Tooth 3: Tampering `resolved_promise_port` (substituting a fake promise port) rejected!
        let mut spoofed = receipt;
        spoofed.resolved_promise_port.commit[0] ^= 1;
        assert_eq!(
            verify_pipelined_diamond_receipt(&spoofed),
            Err(CapTpError::PromisePortMismatch)
        );
    }

    #[test]
    fn xanadu_transclusion_50b_sharing_and_turboshake12_payword_micro_royalties() {
        let signer_a = MlDsa44VatSigner::from_seed([0x71; 32]);
        let signer_b = MlDsa44VatSigner::from_seed([0x72; 32]);
        let vat_a = CapTpVat::new(101, 1001, signer_a.public_key());
        let mut vat_b = CapTpVat::new(202, 2002, signer_b.public_key());
        vat_b.add_cell(1, Target::index(5, 1), make_world_tree(0x10));

        let mut bank = XanaduSubtreeBank::new();

        // Tooth 1: Publishing a mutable `RwTwistPage` subtree for Xanadu transclusion is REFUSED!
        let mutable_tree = make_world_tree(0x99);
        assert_eq!(
            vat_a.publish_xanadu_subtree(&mut bank, mutable_tree.clone(), [0xAA; 32], 5, 1024),
            Err(CapTpError::TransclusionRequiresPersistentSensory)
        );

        // Projecting through `sensory_core()` (immutable `RoShoutPage` / `50 B` blind commitments)
        // publishes cleanly with exact `50 B` root preservation!
        let authored_contraption = PrefixRadixUmem::branch(
            PrefixRadixUmem::Leaf(UmemRegionSlot::RoShoutPage {
                log_words: 12,
                table_commit: [0x7A; 50],
            }),
            PrefixRadixUmem::Leaf(UmemRegionSlot::RoShoutPage {
                log_words: 10,
                table_commit: [0x7B; 50],
            }),
        );
        let citation = vat_a
            .publish_xanadu_subtree(&mut bank, authored_contraption.clone(), [0xAA; 32], 25, 5120)
            .unwrap();
        assert_eq!(citation.content_root, authored_contraption.root());

        // Vat B mounts the citation into its parcel cell at `[true, true]` (`50 B` Merkle sharing!)
        let (mut reader, mut meter) = vat_b
            .mount_xanadu_transclusion(
                1,
                BitPrefix::from_bits([true, true]),
                &citation,
                &bank,
                [0x5E; 32],
                2_048,
                9_999,
                [0xBB; 32],
                64,
            )
            .unwrap();
        assert_eq!(
            vat_b.cell(1).unwrap().tree.get_at(&BitPrefix::from_bits([true, true])),
            Some(&PrefixRadixUmem::BlindSibling(citation.content_root))
        );

        // Stream 1,024 `TurboSHAKE12` PayWord micro-royalty ticks (`108 B` `DTIK0001` frames)!
        let n_ticks = 1_024usize;
        let t_emit = Instant::now();
        let mut wires = Vec::with_capacity(n_ticks);
        for _ in 0..n_ticks {
            wires.push(reader.emit_next_tick().unwrap());
        }
        let emit_ns = t_emit.elapsed().as_nanos();

        let t_ver = Instant::now();
        for w in &wires {
            let earned = meter.accept_tick(w).unwrap();
            assert_eq!(earned, 25);
        }
        let ver_ns = t_ver.elapsed().as_nanos();
        eprintln!(
            "[captp_vat] Xanadu TurboSHAKE12 PayWord {n_ticks} ticks: emit={:.1} ns/tick, verify={:.1} ns/tick",
            emit_ns as f64 / n_ticks as f64,
            ver_ns as f64 / n_ticks as f64,
        );
        let last_wire = *wires.last().unwrap();
        assert_eq!(meter.accepted_ticks(), n_ticks as u64);
        assert_eq!(meter.total_royalties_earned(), (n_ticks as u64) * 25);
        assert_eq!(meter.current_voucher().tick, n_ticks as u32);
        assert!(emit_ns > 0 && ver_ns > 0);

        // Tooth 2: Replaying the last tick is rejected (`StaleOrReplayTick`)!
        assert!(meter.accept_tick(&last_wire).is_err());

        // Tooth M-4 & P-1: Oversized Xanadu channel open fails WITHOUT mutating cell tree!
        let pre_fail_root = vat_b.cell(1).unwrap().tree.root();
        assert!(matches!(
            vat_b.mount_xanadu_transclusion(
                1,
                BitPrefix::from_bits([false]),
                &citation,
                &bank,
                [0x5E; 32],
                MAX_XANADU_CHANNEL_TICKS + 1,
                9_999,
                [0xBB; 32],
                64,
            ),
            Err(CapTpError::XanaduChannelTooLarge { .. })
        ));
        assert_eq!(
            vat_b.cell(1).unwrap().tree.root(),
            pre_fail_root,
            "failed Xanadu open must not mutate cell tree (M-4)"
        );

        // Tooth 3: Forging a tick preimage by flipping 1 bit is rejected (`InvalidTickPreimage`)!
        let mut forged = reader.emit_next_tick().unwrap();
        forged[107] ^= 1;
        assert!(meter.accept_tick(&forged).is_err());
    }

    #[test]
    fn multiverse_o1_cow_fork_and_wormhole_border_conservation_vs_creative_spawn_e2e() {
        let mut store = MultiverseStore::new();
        let target: Target = Target::index(42, 1);
        let genesis_world = make_world_tree(0x01);
        let genesis_left = MatterItem {
            item_id: 1,
            label: *b"GENESIS_IRON____",
            mass: 50,
            prefix: BitPrefix::from_bits([false]),
            leaf_slot: UmemRegionSlot::from_twist_root(8, UmemRoot::D32([0x01; 32])),
        };
        let genesis_right = MatterItem {
            item_id: 2,
            label: *b"GENESIS_ORE_____",
            mass: 40,
            prefix: BitPrefix::from_bits([true, false]),
            leaf_slot: UmemRegionSlot::from_twist_root(8, UmemRoot::D32([0x02; 32])),
        };
        let mut universe_a = store
            .create_genesis_universe_with_items(
                1,
                target,
                &genesis_world,
                vec![genesis_left, genesis_right],
                [0x81; 32],
            )
            .unwrap();
        let nodes_at_genesis = store.node_count();

        // Fork `Universe_A` into `Universe_B` (honest timeline) and `Universe_C` (creative spawn)
        // in strictly O(1) (`50 B` root copy-on-write + `Arc` history sharing, ZERO new CAS nodes!).
        let mut universe_b = store.fork_universe(&universe_a, 2);
        let mut universe_c_foreign = store.fork_universe(&universe_a, 3);
        let mut universe_c_launder = store.fork_universe(&universe_a, 4);
        assert_eq!(store.node_count(), nodes_at_genesis, "O(1) fork allocates 0 CAS nodes");
        assert!(Arc::ptr_eq(&universe_a.frontier_certs, &universe_b.frontier_certs), "P-2: O(1) Arc history share");
        assert_eq!(universe_b.world_root, universe_a.world_root);

        // Open a `WormholeBorderMembrane` protecting `Universe_A`!
        let mut reg = MembraneRegistry::new();
        let border_m: MembraneId = 7777;
        reg.create_membrane(border_m, 1, [0x77; 50]).unwrap();
        let mut border = WormholeBorderMembrane::open(border_m, &universe_a, &reg).unwrap();

        // Tooth C-3: Zero-input arbitrary-mass "craft" MUST be rejected (`UnbalancedItemCraft`)!
        let fake_item = MatterItem {
            item_id: 999,
            label: *b"CONJURED_GOLD___",
            mass: 500,
            prefix: BitPrefix::from_bits([false]),
            leaf_slot: UmemRegionSlot::from_twist_root(8, UmemRoot::D32([0xFF; 32])),
        };
        assert_eq!(
            store
                .step_conserving_craft(&mut universe_a, &[], fake_item, [0x82; 32])
                .unwrap_err(),
            CapTpError::WormholeRefused(WormholeRefusal::UnbalancedItemCraft {
                consumed_mass: 0,
                produced_mass: 500,
            })
        );

        // Run an independent conserving craft on `Universe_A` consuming real genesis `[false]` (mass 50)!
        let a_item = MatterItem {
            item_id: 10,
            label: *b"A_IRON_INGOT____",
            mass: 50,
            prefix: BitPrefix::from_bits([false]),
            leaf_slot: UmemRegionSlot::from_twist_root(8, UmemRoot::D32([0xA0; 32])),
        };
        store
            .step_conserving_craft(
                &mut universe_a,
                &[BitPrefix::from_bits([false])],
                a_item,
                [0x82; 32],
            )
            .unwrap();

        // 1. HONEST ALTERNATE TIMELINE (`Universe_B`): 2-step conserving craft consuming real `[true, false]` (40 -> 40 -> 40)!
        let b_ore = MatterItem {
            item_id: 20,
            label: *b"B_SMELTED_STEEL_",
            mass: 40,
            prefix: BitPrefix::from_bits([true, false]),
            leaf_slot: UmemRegionSlot::from_twist_root(8, UmemRoot::D32([0xB1; 32])),
        };
        store
            .step_conserving_craft(
                &mut universe_b,
                &[BitPrefix::from_bits([true, false])],
                b_ore,
                [0x83; 32],
            )
            .unwrap();
        let b_sword = MatterItem {
            item_id: 21,
            label: *b"B_RUNIC_BLADE___",
            mass: 40,
            prefix: BitPrefix::from_bits([true, false]),
            leaf_slot: UmemRegionSlot::from_twist_root(8, UmemRoot::D32([0xB2; 32])),
        };
        let honest_req = store
            .step_conserving_craft(
                &mut universe_b,
                &[BitPrefix::from_bits([true, false])],
                b_sword.clone(),
                [0x84; 32],
            )
            .unwrap();
        assert_eq!(honest_req.tip_open.payload.cumulative_value, 0);

        // Tooth C-2: Disconnected `[common_ancestor, orphan_tip]` frontier with `edges = [[], []]`
        // MUST be strictly rejected with `DisconnectedCausalCone`!
        let orphan_world = store
            .set_leaf_cow(universe_a.world_root, &b_sword.prefix, b_sword.leaf_slot.clone())
            .unwrap();
        let orphan_frame = store
            .blind_frame_for_step(target, &b_sword.prefix, universe_a.world_root, orphan_world)
            .unwrap();
        let orphan_secret = item_craft_binding_words(&b_sword, &universe_a.world_root, &orphan_world, &[]);
        let (orphan_cert, orphan_open) = DagPcdEngine::prove_node_zk_with_budget(
            &DagPcdNode {
                vk_domain: VK_CONSERVATION_FLOOR_DOMAIN,
                parents: vec![],
                local_delta: 0,
                local_secret: orphan_secret,
            },
            DagPcdSecurityBudget::ZERO_LOSS_128_1M,
            [0xC2; 32],
        )
        .unwrap();
        let disconnected_req = WormholeCrossingRequest {
            item: b_sword.clone(),
            source_universe: 99,
            pre_world_root: universe_a.world_root,
            post_world_root: orphan_world,
            consumed_nullifiers: vec![],
            blind_frame: orphan_frame,
            tip_cert: orphan_cert.clone(),
            tip_open: orphan_open,
            tip_parent_openings: vec![],
            frontier_certs: vec![universe_a.frontier_certs[0].clone(), orphan_cert],
            frontier_edges: vec![vec![], vec![]],
        };
        assert_eq!(
            border.admit_crossing(
                &reg,
                &mut store,
                &mut universe_a,
                &BitPrefix::from_bits([true, false]),
                &disconnected_req,
            ),
            Err(CapTpError::WormholeRefused(
                WormholeRefusal::DisconnectedCausalCone
            ))
        );

        // Legitimate alternate-timeline craft crosses cleanly into `Universe_A` AND advances dest tip (`M-3`)!
        let pre_a_frontier_len = universe_a.frontier_certs.len();
        let new_a_root = border
            .admit_crossing(
                &reg,
                &mut store,
                &mut universe_a,
                &BitPrefix::from_bits([true, false]),
                &honest_req,
            )
            .unwrap();
        assert_eq!(universe_a.world_root, new_a_root);
        assert!(universe_a.frontier_certs.len() > pre_a_frontier_len, "M-3: dest causal tip must advance");
        assert_eq!(
            store
                .materialize(universe_a.world_root)
                .get_at(&BitPrefix::from_bits([true, false])),
            Some(&PrefixRadixUmem::Leaf(b_sword.leaf_slot.clone()))
        );

        // Tooth M-3: Replaying the exact same `honest_req` crossing MUST be rejected (`CrossingReplay`)!
        assert_eq!(
            border.admit_crossing(
                &reg,
                &mut store,
                &mut universe_a,
                &BitPrefix::from_bits([true, false]),
                &honest_req,
            ),
            Err(CapTpError::WormholeRefused(WormholeRefusal::CrossingReplay))
        );

        // 2. TOOTH A (Foreign Creative-Mode Physics Domain): rejected at border!
        let god_sword = MatterItem {
            item_id: 99,
            label: *b"CREATIVE_EXCAL__",
            mass: 999_999,
            prefix: BitPrefix::from_bits([true, false]),
            leaf_slot: UmemRegionSlot::from_twist_root(8, UmemRoot::D32([0xEE; 32])),
        };
        let foreign_req = store
            .step_creative_spawn(&mut universe_c_foreign, god_sword, 999_999, true, [0x85; 32])
            .unwrap();
        assert_eq!(
            border.admit_crossing(
                &reg,
                &mut store,
                &mut universe_a,
                &BitPrefix::from_bits([true, false]),
                &foreign_req,
            ),
            Err(CapTpError::WormholeRefused(
                WormholeRefusal::ForeignPhysicsDomain {
                    expected: VK_CONSERVATION_FLOOR_DOMAIN,
                    got: VK_CREATIVE_SPAWN_DOMAIN,
                }
            ))
        );

        // 3. TOOTH B (Same-Domain Creative Spawn + Multi-Hop Laundering Craft):
        let spawned_ingot = MatterItem {
            item_id: 100,
            label: *b"SPAWNED_MITHRIL_",
            mass: 5_000,
            prefix: BitPrefix::from_bits([true, false]),
            leaf_slot: UmemRegionSlot::from_twist_root(8, UmemRoot::D32([0xF1; 32])),
        };
        store
            .step_creative_spawn(&mut universe_c_launder, spawned_ingot, 5_000, false, [0x86; 32])
            .unwrap();
        let laundered_blade = MatterItem {
            item_id: 101,
            label: *b"LAUNDERED_BLADE_",
            mass: 5_000,
            prefix: BitPrefix::from_bits([true, false]),
            leaf_slot: UmemRegionSlot::from_twist_root(8, UmemRoot::D32([0xF2; 32])),
        };
        let laundered_req = store
            .step_conserving_craft(
                &mut universe_c_launder,
                &[BitPrefix::from_bits([true, false])],
                laundered_blade,
                [0x87; 32],
            )
            .unwrap();
        assert_eq!(laundered_req.tip_open.payload.cumulative_value, 5_000);
        assert_eq!(
            border.admit_crossing(
                &reg,
                &mut store,
                &mut universe_a,
                &BitPrefix::from_bits([true, false]),
                &laundered_req,
            ),
            Err(CapTpError::WormholeRefused(
                WormholeRefusal::ConservationFloorViolated {
                    cumulative_violation: 5_000,
                }
            ))
        );

        // 4. TOOTH C (Item-Swapping Attack on Honest Receipt) — tested on a fresh border instance!
        let mut border2 = WormholeBorderMembrane::open(border_m, &universe_a, &reg).unwrap();
        let mut swapped_req = honest_req.clone();
        swapped_req.item.mass = 999_999;
        assert!(matches!(
            border2.admit_crossing(
                &reg,
                &mut store,
                &mut universe_a,
                &BitPrefix::from_bits([true, false]),
                &swapped_req,
            ),
            Err(CapTpError::WormholeRefused(
                WormholeRefusal::ItemBindingMismatch(_)
            ))
        ));

        // 4b. TOOTH C2 (Tampered Parent Bus Opening Grinding Attempt):
        let mut bad_parent_req = honest_req.clone();
        bad_parent_req.tip_parent_openings[0].payload.state_tag ^= 1;
        assert!(matches!(
            border2.admit_crossing(
                &reg,
                &mut store,
                &mut universe_a,
                &BitPrefix::from_bits([true, false]),
                &bad_parent_req,
            ),
            Err(CapTpError::WormholeRefused(
                WormholeRefusal::ItemBindingMismatch(_)
            ))
        ));

        // 5. TOOTH D (O(1) Border Membrane Revocation): revoking `border_m` shuts the wormhole!
        reg.revoke_membrane(border_m).unwrap();
        assert_eq!(
            border2.admit_crossing(
                &reg,
                &mut store,
                &mut universe_a,
                &BitPrefix::from_bits([true, false]),
                &honest_req,
            ),
            Err(CapTpError::WormholeRefused(
                WormholeRefusal::BorderMembraneRevoked(border_m)
            ))
        );
    }
}
