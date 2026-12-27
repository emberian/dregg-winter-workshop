//! Asynchronous two-party **Co-Receipt / Guarded Hole (`PendingForm`)** assembly without a central
//! witness holder, matching `PanZk/Bushel/CoReceipt.lean`.
//!
//! Wires all three real Lean-emitted `ZkSlab` subsystems into one verifiable 2-party `MixedJoint`
//! turn accepted by both [`crate::bushel_host::BushelHost`] and
//! [`crate::layerless_spine::LayerlessSpineHost`]:
//!
//! 1. **Two-prover blinded cospan port composition (`dsig_slab::blinded_port`):**
//!    * Party A (`PortSide::Left`, Lean-emitted `BUYER_LEG_SLBC`) commits her private interior state
//!      `(init_bal_a, post_bal_a, limit_slack_a)` and shared port `y_port = [asset, amount, price]`
//!      against salted 50-byte `C_port = TurboShake12("BLIND_PORT_V1" || y_port || r_port)`.
//!    * Party B (`PortSide::Right`, Lean-emitted `SELLER_LEG_SLBC`) independently commits her
//!      private interior state `(init_bal_b, post_bal_b)` against the SAME `C_port`.
//!    * Neither party learns the other's private interior witness, and the verifier never sees
//!      `x_A`, `z_B`, `y_port`, or `r_port`.
//! 2. **Two-boundary `1st Futamura` residual membrane (`crate::residual_membrane`):**
//!    * Party A's [`CoReceipt`] pins a 1st-Futamura-specialized residual `.slbc` circuit
//!      `vk_residual` (100% independent of hidden state) and a [`HolePredicate`] (requiring output
//!      word `0 == 1` and optional debit cap / hole-amount binding).
//!    * Party B fills the residual `.slbc` membrane with a real hiding `ZkSlab`
//!      [`MembraneFillProof`].
//! 3. **Exact `MixedJoint` balance & Lean-emitted `conservation_k4.wprog`:**
//!    * Exact signed per-asset cancellation `Balanced(delta_a ++ delta_b)` (`i128`, no wraparound)
//!      coupled with a real hiding `ZkSlab` [`ConservationK4Proof`] burning the era-pinned fee on
//!      `native_asset` while conserving the traded asset across both legs.
//! 4. **`k`-party batch clearing (`PanZk.Bushel.BatchCoReceipt`, `2 ≤ k ≤ 8` half-turns):**
//!    * Each edge of a batch is a payer's [`CoReceipt`] and the payee's [`CounterpartyFill`],
//!      posted without any other maker's witness; an untrusted matcher checks that every
//!      membrane was filled with ONE clearing vector and that all `k` half-turns balance, and
//!      proves one `permuted_conservation_k4.slbc` turn over all their legs at the era-pinned fee
//!      ([`assemble_batch_co_receipts_with`]).
//!    * The batch rides in a `Large` envelope padded to eight slots, so `k` is not visible, and is
//!      accepted all or nothing by [`crate::bushel_host::BushelHost::accept_batch_co_receipt`] and
//!      [`crate::layerless_spine::LayerlessSpineHost`].
//!    * A batch may carry a [`crate::dark_batch::DarkFbaSettlement`]: its clearing vector is then
//!      the verified outcome of a sealed uniform-price auction, and its edges move exactly the
//!      opened fills at that price ([`assemble_dark_fba_batch_co_receipts_with`]).
//!    * A batch may pay its matcher ([`MatcherFeeClaim`],
//!      [`assemble_batch_co_receipts_with_matcher_fee`]): one edge is a maker's own co-receipt
//!      whose payee is the matcher, so the fee is exactly what that maker's signed delta, port
//!      commitment and membrane release under the batch's clearing vector, and the matcher takes
//!      part in no other half-turn.

use std::collections::BTreeMap;
use std::sync::OnceLock;

use dsig_binfield::{BIN_DIGEST_BYTES, BinDigest, BinZkProfile};
use dsig_field::keccak::turboshake256;
use dsig_field::rng::XofRng;
use dsig_slab::blinded_port::{
    BLIND_PORT_DOMAIN_BYTE, BUYER_LEG_SLBC, BlindedPortError, BlindedPortLegProof,
    BlindedPortLegSpec, MAX_BLIND_PORT_WORDS, PortAnchorTicket, PortSalt256, PortSide,
    SELLER_LEG_SLBC, compute_blinded_port_anchor, prove_blinded_port_leg,
    verify_blinded_port_composition,
};
use dsig_slab::slab_circuit::LoadedSlabCircuit;
use panzk_zktls::pqtlsn_receipt::{NotarizedFact, SeatSignature, pqtlsn_wire, statement_digest};

use crate::bushel_host::{
    AssetDelta, AuthGrant, BushelId, CapTurn, Digest50, InstanceId, PrincipalId, digest50,
    words_bytes,
};
use crate::dark_batch::{DarkBatchError, DarkFbaSettlement, DarkSettled, edge_flows, verify_dark_fba_settlement};
use crate::defeasible_intent::{
    ATOM_FILL_AUTHORIZED, DefeasiblePolicyCert, PolicyTerms, PolicyWindowInput, WfStatus, policy_program,
    status_bits, verify_defeasible_policy, wf_bits,
};
use crate::layerless_spine::{
    ConservationK4Leg, ConservationK4Proof, EnvelopeBucket, PermutedConservationK4Proof,
    PermutedRawLeg, SpineError, TurnEnvelope, TurnProof, prove_conservation_k4_proof,
    prove_permuted_conservation_k4_proof, verify_conservation_k4_proof,
    verify_permuted_conservation_k4_proof,
};
use crate::residual_membrane::{
    CapturedMembrane, MembraneError, MembraneFillProof, MembraneFillStatement, ResidualCircuitVk,
    SemDslMembraneFillProof, SemDslMembraneFillStatement, SemDslMembraneVk,
    prove_membrane_fill, verify_membrane_fill,
    verify_semdsl_membrane_fill,
};
use crate::sem_vm::{SemOutcome, SemVmStatement, SemVmZkProof};
use crate::wire::{MAX_WIRE_BYTES, WireError, WireReader, WireWriter};
use crate::zolean::{BusPortDir, ZoleanCert, ZoleanDomain, ZoleanProof};

/// Where a co-receipt's proofs go: [`crate::bushel_host::BushelHost`] and
/// [`crate::layerless_spine::LayerlessSpineHost`] check them natively, so the port legs take the
/// off-chain rows.
pub const CO_RECEIPT_DESTINATION: dsig_binfield::Destination = dsig_binfield::Destination::Offchain;

/// Buyer inner port word indices matching `Dsig.Category.BlindedPortSlab.buyerLeg`.
pub const BUYER_PORT_WORDS: [usize; 3] = [3, 4, 5];
/// Seller inner port word indices matching `Dsig.Category.BlindedPortSlab.sellerLeg`.
pub const SELLER_PORT_WORDS: [usize; 3] = [0, 1, 2];
/// Buyer per-leg spend cap fixed in Lean's `Dsig.Category.BlindedPortSlab.buyerInner`.
pub const BUYER_SPEND_CAP: u64 = 50_000;
/// Asset prefix mask enforced by Lean's `Dsig.Category.BlindedPortSlab.sellerInner`.
pub const SELLER_ASSET_PREFIX_MASK: u64 = 0xFFFF_FFFF_FFFF_0000;
/// Required asset prefix (`0xA55E_0000..=0xA55E_FFFF`) in Lean's `sellerInner`.
pub const SELLER_ASSET_PREFIX: u64 = 0xA55E_0000;

static PINNED_BUYER_LEG: OnceLock<LoadedSlabCircuit> = OnceLock::new();
static PINNED_SELLER_LEG: OnceLock<LoadedSlabCircuit> = OnceLock::new();

/// Errors produced during asynchronous 2-party co-receipt creation, filling, assembly, or verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CoReceiptError {
    InvalidWitness(&'static str),
    NonNegatableDelta,
    UnbalancedDeltas,
    InvalidPortWidth { expected: usize, got: usize },
    PortAnchorMismatch,
    LegCircuitVkMismatch { side: PortSide, expected: Digest50, got: Digest50 },
    BlindedPort(BlindedPortError),
    Membrane(MembraneError),
    MembraneVkMismatch,
    MembraneCommitmentMismatch,
    HolePredicateRejected(String),
    ExpiredCoReceipt { expiry_era: u64, current_era: u64 },
    ConservationMismatch(String),
    CapHandoffMismatch(&'static str),
    Spine(SpineError),
    /// The batch's dark auction settlement was refused.
    DarkFba(DarkBatchError),
    /// The batch's matcher fee claim is not the fee its makers authorized.
    MatcherFee(&'static str),
    /// Expressive `SemDsl` / `DRGLINK/BUS/v1` (`commit48`) membrane or theorem/oracle discharge failed.
    SemBusPredicateRejected(String),
}

impl From<DarkBatchError> for CoReceiptError {
    fn from(e: DarkBatchError) -> Self {
        Self::DarkFba(e)
    }
}

impl From<BlindedPortError> for CoReceiptError {
    fn from(e: BlindedPortError) -> Self {
        Self::BlindedPort(e)
    }
}

impl From<MembraneError> for CoReceiptError {
    fn from(e: MembraneError) -> Self {
        Self::Membrane(e)
    }
}

impl From<SpineError> for CoReceiptError {
    fn from(e: SpineError) -> Self {
        Self::Spine(e)
    }
}

/// Load the canonical Lean-emitted `SLBC` circuit for Party A (`BUYER_LEG_SLBC`).
pub fn pinned_buyer_leg_circuit() -> Result<&'static LoadedSlabCircuit, CoReceiptError> {
    if let Some(c) = PINNED_BUYER_LEG.get() {
        return Ok(c);
    }
    let parsed = LoadedSlabCircuit::from_slbc_bytes(BUYER_LEG_SLBC)
        .map_err(|e| CoReceiptError::BlindedPort(BlindedPortError::Circuit(e)))?;
    Ok(PINNED_BUYER_LEG.get_or_init(|| parsed))
}

/// Load the canonical Lean-emitted `SLBC` circuit for Party B (`SELLER_LEG_SLBC`).
pub fn pinned_seller_leg_circuit() -> Result<&'static LoadedSlabCircuit, CoReceiptError> {
    if let Some(c) = PINNED_SELLER_LEG.get() {
        return Ok(c);
    }
    let parsed = LoadedSlabCircuit::from_slbc_bytes(SELLER_LEG_SLBC)
        .map_err(|e| CoReceiptError::BlindedPort(BlindedPortError::Circuit(e)))?;
    Ok(PINNED_SELLER_LEG.get_or_init(|| parsed))
}

/// Exact two's-complement negation of a delta vector (`PanZk.Bushel.negateDeltas`),
/// rejecting `i64::MIN` (`0x8000_0000_0000_0000`) which cannot be negated in signed 64-bit arithmetic.
pub fn negate_deltas(deltas: &[AssetDelta]) -> Result<Vec<AssetDelta>, CoReceiptError> {
    let mut out = Vec::with_capacity(deltas.len());
    for d in deltas {
        if d.delta == (i64::MIN as u64) {
            return Err(CoReceiptError::NonNegatableDelta);
        }
        out.push(AssetDelta { asset: d.asset, delta: 0u64.wrapping_sub(d.delta) });
    }
    Ok(out)
}

/// Exact signed per-asset balance check (`PanZk.Bushel.Balanced`), computed in arbitrary-width
/// `i128` so 64-bit wraparound inflation can never pass.
pub fn deltas_balanced(deltas: &[AssetDelta]) -> bool {
    let mut net: BTreeMap<BushelId, i128> = BTreeMap::new();
    for d in deltas {
        *net.entry(d.asset).or_insert(0) += (d.delta as i64) as i128;
    }
    net.values().all(|&v| v == 0)
}

/// Extract the unique debit `(asset, amount)` committed by Party A's single-asset leg, if canonical.
fn single_debit(deltas: &[AssetDelta]) -> Option<(BushelId, u64)> {
    let [d] = deltas else {
        return None;
    };
    let signed = d.delta as i64;
    if signed < 0 && d.delta != (i64::MIN as u64) {
        Some((d.asset, 0u64.wrapping_sub(d.delta)))
    } else {
        None
    }
}

/// Guarded hole predicate enforced on the filled `1st Futamura` residual membrane output.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HolePredicate {
    /// Required first output word (`outputs[0] == require_accept_word`, normally `1`).
    pub require_accept_word: u64,
    /// Optional upper bound on `outputs[1]` (e.g., max debited fee/cost).
    pub max_secondary_output: Option<u64>,
    /// Optional index into `counterparty_holes` that must equal Party A's committed transfer amount.
    pub port_amount_hole_idx: Option<usize>,
}

impl Default for HolePredicate {
    fn default() -> Self {
        Self {
            require_accept_word: 1,
            max_secondary_output: None,
            port_amount_hole_idx: Some(0),
        }
    }
}

impl HolePredicate {
    pub(crate) fn to_bytes(self) -> Vec<u8> {
        let mut out = Vec::with_capacity(32);
        out.extend_from_slice(&self.require_accept_word.to_le_bytes());
        match self.max_secondary_output {
            Some(v) => {
                out.push(1);
                out.extend_from_slice(&v.to_le_bytes());
            }
            None => out.push(0),
        }
        match self.port_amount_hole_idx {
            Some(idx) => {
                out.push(1);
                out.extend_from_slice(&(idx as u64).to_le_bytes());
            }
            None => out.push(0),
        }
        out
    }

    /// Evaluate the guarded hole predicate on a verified [`MembraneFillStatement`].
    pub fn check(
        &self,
        stmt: &MembraneFillStatement,
        expected_transfer_amount: Option<u64>,
    ) -> Result<(), CoReceiptError> {
        let Some(&ok_word) = stmt.outputs.first() else {
            return Err(CoReceiptError::HolePredicateRejected("membrane emitted no output words".into()));
        };
        if ok_word != self.require_accept_word {
            return Err(CoReceiptError::HolePredicateRejected(format!(
                "hole predicate output[0] = {ok_word}, expected {}",
                self.require_accept_word
            )));
        }
        if let Some(cap) = self.max_secondary_output {
            let Some(&sec) = stmt.outputs.get(1) else {
                return Err(CoReceiptError::HolePredicateRejected(
                    "membrane missing secondary output word".into(),
                ));
            };
            if sec > cap {
                return Err(CoReceiptError::HolePredicateRejected(format!(
                    "secondary output {sec} exceeds cap {cap}"
                )));
            }
        }
        if let (Some(idx), Some(amt)) = (self.port_amount_hole_idx, expected_transfer_amount) {
            let Some(&hole_val) = stmt.counterparty_holes.get(idx) else {
                return Err(CoReceiptError::HolePredicateRejected(format!(
                    "counterparty_holes missing index {idx}"
                )));
            };
            if hole_val != amt {
                return Err(CoReceiptError::HolePredicateRejected(format!(
                    "counterparty_holes[{idx}] = {hole_val} != transfer amount {amt}"
                )));
            }
        }
        Ok(())
    }
}

/// Exact 25-byte ASCII prefix matching `PanZk.Bushel.handoffSaltDomainTag` that mixes a
/// [`CapHandoff`] digest into the 256-bit blinded-port salt.
pub const HANDOFF_SALT_DOMAIN_TAG: &[u8] = b"BLIND_PORT_CAP_HANDOFF_V1";

/// Optional capability introduction bound into an asynchronous 2-party [`CoReceipt`]
/// (`PanZk.Bushel.CapHandoff`): Party A atomically delegates an attenuated capability from
/// `cap_slot` via `via_slot` into Party B's empty `dst_slot` in the same blind turn.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CapHandoff {
    pub cap_slot: u32,
    pub via_slot: u32,
    pub child: AuthGrant,
    pub dst_slot: u32,
    /// Party A's capability-turn sequence number authenticating this `Delegate` turn.
    pub cap_turn_seq: u64,
    /// Party A's authenticator tag over `cap_turn_message(owner_a, cap_turn_seq, &self.as_cap_turn())`.
    pub cap_turn_tag: Vec<u8>,
}

impl CapHandoff {
    /// Convert this handoff into its canonical [`CapTurn::Delegate`] payload.
    pub fn as_cap_turn(&self) -> CapTurn {
        CapTurn::Delegate {
            cap_slot: self.cap_slot,
            via_slot: self.via_slot,
            child: self.child.clone(),
            dst_slot: self.dst_slot,
        }
    }

    /// Canonical 50-byte digest committing to all delegation parameters of this handoff.
    pub fn digest(&self, owner_a: PrincipalId) -> Digest50 {
        digest50(
            b"bushel.co_receipt.cap_handoff.v1",
            &[
                &words_bytes(&[
                    owner_a,
                    self.cap_slot as u64,
                    self.via_slot as u64,
                    self.dst_slot as u64,
                    self.cap_turn_seq,
                ]),
                &self.child.bytes(),
            ],
        )
    }
}

/// Mix a 50-byte [`CapHandoff`] digest into the 256-bit blinded-port salt
/// (`PanZk.Bushel.bindPortSaltWithHandoff`):
/// `r_port_bound = TurboSHAKE256("BLIND_PORT_CAP_HANDOFF_V1" || r_port_base || handoff_digest, 0x1F)[..32]`.
pub fn derive_handoff_port_salt(
    r_port_base: &PortSalt256,
    handoff_digest: &Digest50,
) -> PortSalt256 {
    let mut preimage = Vec::with_capacity(
        HANDOFF_SALT_DOMAIN_TAG.len() + r_port_base.len() + handoff_digest.len(),
    );
    preimage.extend_from_slice(HANDOFF_SALT_DOMAIN_TAG);
    preimage.extend_from_slice(r_port_base);
    preimage.extend_from_slice(handoff_digest);
    let mut out = [0u8; 32];
    turboshake256(&preimage, BLIND_PORT_DOMAIN_BYTE, &mut out);
    out
}

/// Exact 25-byte ASCII prefix binding an expressive `SemDsl` / `DRGLINK/BUS/v1` predicate pin into `r_port`.
pub const SEM_BUS_SALT_DOMAIN_TAG: &[u8] = b"BLIND_PORT_SEM_BUS_PIN_V1";

/// Mix optional [`CapHandoff`] and [`SemBusPredicatePin`] digests into `r_port`, preserving exact
/// backward compatibility when `sem_bus_digest` is `None`.
pub fn derive_bound_port_salt(
    r_port_base: &PortSalt256,
    handoff_digest: Option<&Digest50>,
    sem_bus_digest: Option<&Digest50>,
) -> PortSalt256 {
    let after_handoff = match handoff_digest {
        Some(hd) => derive_handoff_port_salt(r_port_base, hd),
        None => *r_port_base,
    };
    match sem_bus_digest {
        None => after_handoff,
        Some(sd) => {
            let mut preimage = Vec::with_capacity(
                SEM_BUS_SALT_DOMAIN_TAG.len() + after_handoff.len() + sd.len(),
            );
            preimage.extend_from_slice(SEM_BUS_SALT_DOMAIN_TAG);
            preimage.extend_from_slice(&after_handoff);
            preimage.extend_from_slice(sd);
            let mut out = [0u8; 32];
            turboshake256(&preimage, BLIND_PORT_DOMAIN_BYTE, &mut out);
            out
        }
    }
}

/// Bounds of a `PqTlsnFact` pin and discharge on the wire: a DNS name, the trust anchors and
/// certificates (DER), the chain's length, and the signed message (a statement, the server's
/// name and key, the handshake digests and one share commitment per seat).
const MAX_SERVER_NAME: usize = 253;
const MAX_TRUST_ANCHORS: usize = 64;
const MAX_CERTIFICATE: usize = 16_384;
const MAX_CHAIN: usize = 8;
const MAX_SIGNED_MESSAGE: usize = 4_096;

/// Canonical 48-byte `DRGLINK/BUS/v1` commitment of a signed `pqtlsn/statement` v1, from its
/// Keccak-256 digest (`pqtlsn_mpc::quorum::statement_digest`).
pub fn pqtlsn_statement_commit48(bus_schema: u64, statement: &[u8]) -> BinDigest {
    let d = statement_digest(statement);
    let words: [u64; 4] =
        core::array::from_fn(|i| u64::from_le_bytes(d[8 * i..8 * (i + 1)].try_into().unwrap()));
    crate::bus_commit256_to_digest48(bus_schema, words)
}

/// Expressive `SemDsl` / `.zolean` / `DefeasibleReasonsAndIntention` / `pqtlsn` predicate kind
/// pinned by a maker's [`CoReceipt`] over `DRGLINK/BUS/v1` (`48`-byte `commit48`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SemBusPredicateKind {
    /// Any Lean-emitted `SemDsl` (`SVB6` `.sembook`) residual program proved in hiding ZK.
    SemDslBook {
        vk: SemDslMembraneVk,
        /// The root that the run starts from. Only a root-bound book opens it ([`SemDslMembraneVk::opens_pre_root`]): with any other book a pin that asks for one is met by nothing.
        required_pre_root: Option<[u64; 4]>,
        bind_amount_to_arg0: bool,
    },
    /// The policy book of `DefeasibleReasonsAndIntention` (`defeasible_policy.sembook`), on inputs of the maker's terms.
    DefeasiblePolicy {
        required_supported_mask: u64,
        terms: PolicyTerms,
    },
    /// Closed `.zolean` theorem (`ZkLean` or `ZkHol`, zero `sorryAx`) exporting a `DRGLINK/BUS/v1` port.
    ZoleanTheorem {
        domain: ZoleanDomain,
        env_root: BinDigest,
        goal_expr_hash: BinDigest,
    },
    /// A fact a pqtlsn notary signed about a server: a `pqtlsn/statement` signed by at least its
    /// threshold of the pinned seats, whose preimage names `server_name` and whose certificate
    /// chain validates for that name to one of `trust_anchors` at the statement's time
    /// ([`NotarizedFact::verify`]). The pin names the server and its roots, not a leaf key: a
    /// provider that rotates its certificate key still meets it.
    PqTlsnFact {
        /// SHA3-256 of each seat's ML-DSA-87 key, seat by seat; their
        /// `pqtlsn_wire::digest::seat_keys` must be the statement's `seat_keys`.
        seat_pins: Vec<[u8; 32]>,
        /// The server's DNS name (compared ASCII case-insensitively).
        server_name: Vec<u8>,
        /// DER roots the chain must validate to.
        trust_anchors: Vec<Vec<u8>>,
        expected_template: Option<[u8; 32]>,
        min_timestamp: u64,
        max_timestamp: u64,
    },
}

/// Maker-pinned `DRGLINK/BUS/v1` (`commit48`) expressive predicate gate on a [`CoReceipt`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemBusPredicatePin {
    pub bus_schema: u64,
    pub required_commit48: Option<BinDigest>,
    pub kind: SemBusPredicateKind,
}

impl SemBusPredicatePin {
    pub fn digest(&self) -> Digest50 {
        digest50(b"bushel.co_receipt.sem_bus_pin.v1", &[&self.to_wire_bytes()])
    }

    pub fn to_wire_bytes(&self) -> Vec<u8> {
        let mut out = WireWriter::new();
        out.raw(b"SBP2");
        out.u64(self.bus_schema);
        match &self.required_commit48 {
            Some(c) => {
                out.flag(true);
                out.raw(c);
            }
            None => out.flag(false),
        }
        match &self.kind {
            SemBusPredicateKind::SemDslBook { vk, required_pre_root, bind_amount_to_arg0 } => {
                out.u8(0);
                out.blob(&vk.to_wire_bytes());
                match required_pre_root {
                    Some(pr) => {
                        out.flag(true);
                        for &w in pr {
                            out.u64(w);
                        }
                    }
                    None => out.flag(false),
                }
                out.flag(*bind_amount_to_arg0);
            }
            SemBusPredicateKind::DefeasiblePolicy { required_supported_mask, terms } => {
                out.u8(1);
                out.u64(*required_supported_mask);
                out.raw(&terms.to_bytes());
            }
            SemBusPredicateKind::ZoleanTheorem { domain, env_root, goal_expr_hash } => {
                out.u8(2);
                out.u8(match domain {
                    ZoleanDomain::ZkLean => 0,
                    ZoleanDomain::ZkHol => 1,
                });
                out.raw(env_root);
                out.raw(goal_expr_hash);
            }
            SemBusPredicateKind::PqTlsnFact {
                seat_pins,
                server_name,
                trust_anchors,
                expected_template,
                min_timestamp,
                max_timestamp,
            } => {
                out.u8(3);
                out.u32(u32::try_from(seat_pins.len()).expect("seat count fits u32"));
                for pin in seat_pins {
                    out.raw(pin);
                }
                out.blob(server_name);
                out.u32(u32::try_from(trust_anchors.len()).expect("anchor count fits u32"));
                for anchor in trust_anchors {
                    out.blob(anchor);
                }
                match expected_template {
                    Some(t) => {
                        out.flag(true);
                        out.raw(t);
                    }
                    None => out.flag(false),
                }
                out.u64(*min_timestamp);
                out.u64(*max_timestamp);
            }
        }
        out.finish()
    }

    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = WireReader::new(bytes)?;
        if r.take(4)? != b"SBP2" {
            return Err(WireError::Invalid("SemBusPredicatePin magic"));
        }
        let bus_schema = r.u64()?;
        let required_commit48 = if r.flag()? {
            let c: [u8; BIN_DIGEST_BYTES] = r.arr()?;
            Some(c)
        } else {
            None
        };
        let kind = match r.u8()? {
            0 => {
                let vk = SemDslMembraneVk::from_wire_bytes(r.blob(MAX_WIRE_BYTES)?)?;
                let required_pre_root = if r.flag()? {
                    Some([r.u64()?, r.u64()?, r.u64()?, r.u64()?])
                } else {
                    None
                };
                let bind_amount_to_arg0 = r.flag()?;
                SemBusPredicateKind::SemDslBook { vk, required_pre_root, bind_amount_to_arg0 }
            }
            1 => SemBusPredicateKind::DefeasiblePolicy { required_supported_mask: r.u64()?, terms: PolicyTerms::from_bytes(r.arr()?) },
            2 => {
                let domain = match r.u8()? {
                    0 => ZoleanDomain::ZkLean,
                    1 => ZoleanDomain::ZkHol,
                    _ => return Err(WireError::Invalid("ZoleanDomain tag")),
                };
                let env_root: [u8; BIN_DIGEST_BYTES] = r.arr()?;
                let goal_expr_hash: [u8; BIN_DIGEST_BYTES] = r.arr()?;
                SemBusPredicateKind::ZoleanTheorem { domain, env_root, goal_expr_hash }
            }
            3 => {
                let n = r.count(32, usize::from(pqtlsn_wire::statement::MAX_SEATS))?;
                let mut seat_pins = Vec::with_capacity(n);
                for _ in 0..n {
                    let pin: [u8; 32] = r.arr()?;
                    seat_pins.push(pin);
                }
                let server_name = r.blob(MAX_SERVER_NAME)?.to_vec();
                let anchors = r.count(4, MAX_TRUST_ANCHORS)?;
                let mut trust_anchors = Vec::with_capacity(anchors);
                for _ in 0..anchors {
                    trust_anchors.push(r.blob(MAX_CERTIFICATE)?.to_vec());
                }
                let expected_template = if r.flag()? {
                    let t: [u8; 32] = r.arr()?;
                    Some(t)
                } else {
                    None
                };
                let min_timestamp = r.u64()?;
                let max_timestamp = r.u64()?;
                SemBusPredicateKind::PqTlsnFact {
                    seat_pins,
                    server_name,
                    trust_anchors,
                    expected_template,
                    min_timestamp,
                    max_timestamp,
                }
            }
            _ => return Err(WireError::Invalid("SemBusPredicateKind tag")),
        };
        r.end()?;
        Ok(Self { bus_schema, required_commit48, kind })
    }
}

/// Proof payload discharging a maker's [`SemBusPredicatePin`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SemBusDischargePayload {
    SemDslBook {
        stmt: SemDslMembraneFillStatement,
        proof: SemDslMembraneFillProof,
    },
    DefeasiblePolicy(Box<DefeasiblePolicyCert>),
    ZoleanTheorem(Box<ZoleanCert>),
    /// The fact without its records: the signed message (the statement and the preimage that
    /// names the server and its key), the server's certificate chain and the seats' signatures.
    PqTlsnFact(Box<NotarizedFact>),
}

/// Verified `DRGLINK/BUS/v1` (`48`-byte `commit48`) discharge attached to a [`CounterpartyFill`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemBusPredicateDischarge {
    pub commit48: BinDigest,
    pub payload: SemBusDischargePayload,
}

impl SemBusPredicateDischarge {
    pub fn to_wire_bytes(&self) -> Vec<u8> {
        let mut out = WireWriter::new();
        out.raw(b"SBD1");
        out.raw(&self.commit48);
        match &self.payload {
            SemBusDischargePayload::SemDslBook { stmt, proof } => {
                out.u8(0);
                out.blob(&stmt.to_wire_bytes());
                out.blob(&proof.to_wire_bytes());
            }
            SemBusDischargePayload::DefeasiblePolicy(cert) => {
                out.u8(1);
                out.u8(cert.profile.id());
                out.raw(&cert.book_digest);
                out.u64(cert.statement.entry_region);
                out.u64(cert.statement.arg0);
                out.u64(cert.statement.arg1);
                out.u64(cert.statement.fuel_limit);
                for w in cert.statement.pre_root {
                    out.u64(w);
                }
                out.u64(cert.statement.ret0);
                out.u64(cert.statement.fuel_out);
                out.u64(cert.statement.outcome as u64);
                for w in cert.statement.settled_root {
                    out.u64(w);
                }
                out.u64(cert.bus_schema);
                for w in cert.bus_commit {
                    out.u64(w);
                }
                out.blob(&cert.proof.to_bytes());
            }
            SemBusDischargePayload::ZoleanTheorem(cert) => {
                out.u8(2);
                out.blob(&cert.to_bytes());
            }
            SemBusDischargePayload::PqTlsnFact(fact) => {
                out.u8(3);
                out.blob(&fact.signed_message);
                out.u32(u32::try_from(fact.certificate_chain.len()).expect("chain length fits u32"));
                for cert in &fact.certificate_chain {
                    out.blob(cert);
                }
                out.u32(u32::try_from(fact.signatures.len()).expect("signatures fit u32"));
                for s in &fact.signatures {
                    out.usize(s.seat);
                    out.blob(&s.public_key);
                    out.blob(&s.signature);
                }
            }
        }
        out.finish()
    }

    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = WireReader::new(bytes)?;
        if r.take(4)? != b"SBD1" {
            return Err(WireError::Invalid("SemBusPredicateDischarge magic"));
        }
        let commit48: [u8; BIN_DIGEST_BYTES] = r.arr()?;
        let payload = match r.u8()? {
            0 => {
                let stmt = SemDslMembraneFillStatement::from_wire_bytes(r.blob(MAX_WIRE_BYTES)?)?;
                let proof = SemDslMembraneFillProof::from_wire_bytes(r.blob(MAX_WIRE_BYTES)?)?;
                SemBusDischargePayload::SemDslBook { stmt, proof }
            }
            1 => {
                let profile = BinZkProfile::from_id(r.u8()?).ok_or(WireError::Invalid("DefeasiblePolicyCert profile"))?;
                let book_digest: [u8; BIN_DIGEST_BYTES] = r.arr()?;
                let entry_region = r.u64()?;
                let arg0 = r.u64()?;
                let arg1 = r.u64()?;
                let fuel_limit = r.u64()?;
                let pre_root = [r.u64()?, r.u64()?, r.u64()?, r.u64()?];
                let ret0 = r.u64()?;
                let fuel_out = r.u64()?;
                let outcome = SemOutcome::from_u64(r.u64()?)
                    .ok_or(WireError::Invalid("DefeasiblePolicyCert outcome"))?;
                let settled_root = [r.u64()?, r.u64()?, r.u64()?, r.u64()?];
                let bus_schema = r.u64()?;
                let bus_commit = [r.u64()?, r.u64()?, r.u64()?, r.u64()?];
                let proof = SemVmZkProof::from_bytes(r.blob(MAX_WIRE_BYTES)?)
                    .ok_or(WireError::Invalid("DefeasiblePolicyCert SemVmZkProof"))?;
                SemBusDischargePayload::DefeasiblePolicy(Box::new(DefeasiblePolicyCert {
                    profile,
                    book_digest,
                    statement: SemVmStatement {
                        entry_region,
                        arg0,
                        arg1,
                        fuel_limit,
                        pre_root,
                        ret0,
                        fuel_out,
                        outcome,
                        settled_root,
                        args: Vec::new(),
                        outs: Vec::new(),
                    },
                    proof,
                    bus_schema,
                    bus_commit,
                }))
            }
            2 => {
                let cert = ZoleanCert::from_bytes(r.blob(MAX_WIRE_BYTES)?)
                    .ok_or(WireError::Invalid("ZoleanCert"))?;
                SemBusDischargePayload::ZoleanTheorem(Box::new(cert))
            }
            3 => {
                let signed_message = r.blob(MAX_SIGNED_MESSAGE)?.to_vec();
                let certs = r.count(4, MAX_CHAIN)?;
                let mut certificate_chain = Vec::with_capacity(certs);
                for _ in 0..certs {
                    certificate_chain.push(r.blob(MAX_CERTIFICATE)?.to_vec());
                }
                let n = r.count(16, usize::from(pqtlsn_wire::statement::MAX_SEATS))?;
                let mut signatures = Vec::with_capacity(n);
                for _ in 0..n {
                    let seat = r.usize()?;
                    let public_key = r.blob(16_384)?.to_vec();
                    let signature = r.blob(32_768)?.to_vec();
                    signatures.push(SeatSignature { seat, public_key, signature });
                }
                let fact = NotarizedFact { signed_message, certificate_chain, signatures };
                fact.statement_bytes().map_err(|_| WireError::Invalid("pqtlsn signed message"))?;
                SemBusDischargePayload::PqTlsnFact(Box::new(fact))
            }
            _ => return Err(WireError::Invalid("SemBusDischargePayload tag")),
        };
        r.end()?;
        Ok(Self { commit48, payload })
    }

    /// Verify this discharge against `pin`, `traded_amount`, and `(profile, mode)`.
    pub fn verify(
        &self,
        pin: &SemBusPredicatePin,
        traded_amount: u64,
        profile: BinZkProfile,
    ) -> Result<(), CoReceiptError> {
        if let Some(req) = &pin.required_commit48 {
            if &self.commit48 != req {
                return Err(CoReceiptError::SemBusPredicateRejected(
                    "discharge commit48 does not match required_commit48".into(),
                ));
            }
        }
        match (&pin.kind, &self.payload) {
            (
                SemBusPredicateKind::SemDslBook { vk, required_pre_root, bind_amount_to_arg0 },
                SemBusDischargePayload::SemDslBook { stmt, proof },
            ) => {
                if vk.bus_schema != pin.bus_schema || stmt.bus_commit48 != self.commit48 {
                    return Err(CoReceiptError::SemBusPredicateRejected(
                        "SemDslBook schema or commit48 mismatch".into(),
                    ));
                }
                if let Some(req_pre) = required_pre_root {
                    if !vk.opens_pre_root() {
                        return Err(CoReceiptError::SemBusPredicateRejected(
                            "SemDslBook pins a pre_root that its book does not open".into(),
                        ));
                    }
                    if &stmt.sem_statement.pre_root != req_pre {
                        return Err(CoReceiptError::SemBusPredicateRejected(
                            "SemDslBook pre_root mismatch".into(),
                        ));
                    }
                }
                if *bind_amount_to_arg0 && stmt.sem_statement.arg0 != traded_amount {
                    return Err(CoReceiptError::SemBusPredicateRejected(format!(
                        "SemDslBook arg0 {} != traded_amount {traded_amount}",
                        stmt.sem_statement.arg0
                    )));
                }
                verify_semdsl_membrane_fill(vk, stmt, profile, proof)?;
                Ok(())
            }
            (
                SemBusPredicateKind::DefeasiblePolicy { required_supported_mask, terms },
                SemBusDischargePayload::DefeasiblePolicy(cert),
            ) => {
                if cert.profile != profile || cert.bus_schema != pin.bus_schema {
                    return Err(CoReceiptError::SemBusPredicateRejected(
                        "DefeasiblePolicy profile or bus_schema mismatch".into(),
                    ));
                }
                if cert.bus_commit48() != self.commit48 {
                    return Err(CoReceiptError::SemBusPredicateRejected(
                        "DefeasiblePolicy bus_commit48 mismatch".into(),
                    ));
                }
                verify_defeasible_policy(cert).map_err(|e| {
                    CoReceiptError::SemBusPredicateRejected(format!("DefeasiblePolicy rejected: {e:?}"))
                })?;
                if !terms.admit(cert.statement.arg0, cert.statement.arg1) {
                    return Err(CoReceiptError::SemBusPredicateRejected("DefeasiblePolicy inputs are not of the maker's terms".into()));
                }
                // The certified fill is the co-receipt's `traded_amount` (`M-8`).
                let win = PolicyWindowInput::unpack_raw(cert.statement.arg1);
                if u64::from(win.fill_amount) != traded_amount {
                    return Err(CoReceiptError::SemBusPredicateRejected(format!(
                        "DefeasiblePolicy fill_amount {} != traded_amount {traded_amount}",
                        win.fill_amount
                    )));
                }
                let model = wf_bits(&policy_program(cert.statement.arg0, cert.statement.arg1));
                if status_bits(model, ATOM_FILL_AUTHORIZED) != WfStatus::Supported
                    || (model.0 & *required_supported_mask) != *required_supported_mask
                {
                    return Err(CoReceiptError::SemBusPredicateRejected(
                        "DefeasiblePolicy required atoms not Supported in 3-valued VGRS model".into(),
                    ));
                }
                Ok(())
            }
            (
                SemBusPredicateKind::ZoleanTheorem { domain, env_root, goal_expr_hash },
                SemBusDischargePayload::ZoleanTheorem(cert),
            ) => {
                if &cert.domain != domain || !matches!(cert.proof, ZoleanProof::Zk(_)) {
                    return Err(CoReceiptError::SemBusPredicateRejected(
                        "ZoleanTheorem domain mismatch or non-hiding proof".into(),
                    ));
                }
                let target = dsig_slab::zk::uniform_target(profile);
                cert.verify_closed(env_root, goal_expr_hash, profile, target)
                    .map_err(|e| {
                        CoReceiptError::SemBusPredicateRejected(format!(
                            "ZoleanTheorem verify_closed failed: {e:?}"
                        ))
                    })?;
                if *domain == ZoleanDomain::ZkLean {
                    let exported = cert.bus_port_commits.iter().any(|p| {
                        p.direction == BusPortDir::Export
                            && p.schema == pin.bus_schema
                            && p.commit == self.commit48
                    });
                    if !exported {
                        return Err(CoReceiptError::SemBusPredicateRejected(
                            "ZoleanCert does not export pinned (bus_schema, commit48)".into(),
                        ));
                    }
                } else {
                    let hol_commit = crate::bus_commit256_to_digest48(
                        pin.bus_schema,
                        [
                            u64::from_le_bytes(goal_expr_hash[0..8].try_into().unwrap()),
                            u64::from_le_bytes(goal_expr_hash[8..16].try_into().unwrap()),
                            u64::from_le_bytes(goal_expr_hash[16..24].try_into().unwrap()),
                            u64::from_le_bytes(goal_expr_hash[24..32].try_into().unwrap()),
                        ],
                    );
                    if self.commit48 != hol_commit {
                        return Err(CoReceiptError::SemBusPredicateRejected(
                            "ZkHol goal commit48 mismatch".into(),
                        ));
                    }
                }
                Ok(())
            }
            (
                SemBusPredicateKind::PqTlsnFact {
                    seat_pins,
                    server_name,
                    trust_anchors,
                    expected_template,
                    min_timestamp,
                    max_timestamp,
                },
                SemBusDischargePayload::PqTlsnFact(fact),
            ) => {
                let verified = fact
                    .verify(seat_pins, trust_anchors)
                    .map_err(|e| CoReceiptError::SemBusPredicateRejected(format!("PqTlsnFact: {e:?}")))?;
                if !verified.server_name.eq_ignore_ascii_case(server_name) {
                    return Err(CoReceiptError::SemBusPredicateRejected(
                        "PqTlsnFact names another server".into(),
                    ));
                }
                let st = &verified.statement;
                if let Some(req_tmpl) = expected_template {
                    if &st.core.template != req_tmpl {
                        return Err(CoReceiptError::SemBusPredicateRejected(
                            "PqTlsnFact template mismatch".into(),
                        ));
                    }
                }
                if st.core.time_unix < *min_timestamp || st.core.time_unix > *max_timestamp {
                    return Err(CoReceiptError::SemBusPredicateRejected(
                        "PqTlsnFact timestamp outside window".into(),
                    ));
                }
                if pqtlsn_statement_commit48(pin.bus_schema, &verified.statement_bytes) != self.commit48 {
                    return Err(CoReceiptError::SemBusPredicateRejected(
                        "PqTlsnFact commit48 does not match attested statement".into(),
                    ));
                }
                Ok(())
            }
            _ => Err(CoReceiptError::SemBusPredicateRejected(
                "SemBusPredicateDischarge variant does not match SemBusPredicatePin kind".into(),
            )),
        }
    }
}

/// Party A's asynchronous half-turn **Co-Receipt / Guarded Hole (`PendingForm`)**, matching
/// `PanZk.Bushel.CoReceipt`. Carries ZERO private witness of Party A.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoReceipt {
    pub owner_a: PrincipalId,
    pub bushel_id: BushelId,
    pub instance_id: InstanceId,
    pub pre_commit_a: Digest50,
    pub post_commit_a: Digest50,
    pub delta_a: Vec<AssetDelta>,
    /// Public salted port commitment `C_port = Com(y_port; r_port)`.
    pub port_ticket: PortAnchorTicket,
    /// Canonical 50-byte `SLBC` digest (`vk`) of Party A's blinded-port leg circuit (either a
    /// `MetaBushel`-registered method `vk` or the canonical pinned `BUYER_LEG_SLBC`).
    pub leg_a_vk: Digest50,
    /// Optional inner public I/O words of Party A's leg circuit preceding the 7 `C_port` words.
    pub leg_a_inner_pub_io: Vec<u64>,
    /// Party A's hiding `BlindedPortZk` proof (`PortSide::Left`).
    pub leg_a_proof: BlindedPortLegProof,
    /// `1st Futamura` specialized residual `.slbc` verifying key (zero hidden-state leakage).
    pub membrane_vk: ResidualCircuitVk,
    /// Optional pinned hidden-state commitment `C_membrane` (e.g., an existing Bushel vault).
    pub required_c_membrane: Option<Digest50>,
    /// Guarded hole predicate checked on the filled membrane's outputs and hole arguments.
    pub hole_predicate: HolePredicate,
    /// Optional mortal expiry era (`None` = eternal `SortedGapNft`; `Some(exp)` = `MortalNullifierRing`).
    pub expiry_era: Option<u64>,
    /// Optional capability slot introduction bound into `port_ticket` and executed atomically on acceptance.
    pub cap_handoff: Option<CapHandoff>,
    /// Optional expressive `SemDsl` / `.zolean` / `DefeasiblePolicy` / `pqtlsn` `DRGLINK/BUS/v1`
    /// (`commit48`) predicate pin bound into `port_ticket` and `leg_a_statement`.
    pub sem_bus_pin: Option<SemBusPredicatePin>,
    pub profile: BinZkProfile,
}

/// Canonical alias matching the `PendingForm` terminology.
pub type PendingForm = CoReceipt;

/// Verified `DRGLINK/BUS/v1`-linked `SVB6` residual membrane discharge presented for an `AssetId`
/// whose issuer class pins `MetaState.transfer_hook = Some(hook_digest)` (`PanZk.Bushel.IssuerHookDischarge`).
///
/// Binds BOTH `action_digest` and `traded_amount` (`H-8`) so a discharge cannot be spliced or
/// replayed across different receipts or transfer sizes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IssuerHookDischarge {
    pub asset: BushelId,
    pub commit48: BinDigest,
    pub action_digest: Digest50,
    pub traded_amount: u64,
    pub stmt: SemDslMembraneFillStatement,
    pub proof: SemDslMembraneFillProof,
}

impl IssuerHookDischarge {
    pub fn to_wire_bytes(&self) -> Vec<u8> {
        let mut out = WireWriter::new();
        out.raw(b"IHD2");
        out.u64(self.asset);
        out.raw(&self.commit48);
        out.raw(&self.action_digest);
        out.u64(self.traded_amount);
        out.blob(&self.stmt.to_wire_bytes());
        out.blob(&self.proof.to_wire_bytes());
        out.finish()
    }

    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = WireReader::new(bytes)?;
        if r.take(4)? != b"IHD2" {
            return Err(WireError::Invalid("IssuerHookDischarge magic"));
        }
        let asset = r.u64()?;
        let commit48: [u8; BIN_DIGEST_BYTES] = r.arr()?;
        let action_digest: Digest50 = r.arr()?;
        let traded_amount = r.u64()?;
        let stmt = SemDslMembraneFillStatement::from_wire_bytes(r.blob(MAX_WIRE_BYTES)?)?;
        let proof = SemDslMembraneFillProof::from_wire_bytes(r.blob(MAX_WIRE_BYTES)?)?;
        r.end()?;
        Ok(Self {
            asset,
            commit48,
            action_digest,
            traded_amount,
            stmt,
            proof,
        })
    }
}

/// Canonical 50-byte action digest binding a 2-party `(CoReceipt, CounterpartyFill)` transfer
/// for one-shot action-bound [`IssuerHookDischarge`] checks (`H-8`).
pub fn co_receipt_action_digest(co: &CoReceipt, fill: &CounterpartyFill) -> Digest50 {
    let mut d_a = Vec::with_capacity(co.delta_a.len() * 16);
    for d in &co.delta_a {
        d_a.extend_from_slice(&words_bytes(&[d.asset, d.delta]));
    }
    let mut d_b = Vec::with_capacity(fill.delta_b.len() * 16);
    for d in &fill.delta_b {
        d_b.extend_from_slice(&words_bytes(&[d.asset, d.delta]));
    }
    digest50(
        b"bushel.co_receipt.action_digest.v1",
        &[
            &words_bytes(&[co.owner_a, fill.owner_b, co.bushel_id, co.instance_id]),
            &co.pre_commit_a,
            &co.post_commit_a,
            &fill.pre_commit_b,
            &fill.post_commit_b,
            &d_a,
            &d_b,
        ],
    )
}

/// Party B's independent fill of a [`CoReceipt`], generated without ever learning Party A's
/// private interior witness.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CounterpartyFill {
    pub owner_b: PrincipalId,
    pub pre_commit_b: Digest50,
    pub post_commit_b: Digest50,
    pub delta_b: Vec<AssetDelta>,
    /// Canonical 50-byte `SLBC` digest (`vk`) of Party B's blinded-port leg circuit (either a
    /// `MetaBushel`-registered method `vk` or the canonical pinned `SELLER_LEG_SLBC`).
    pub leg_b_vk: Digest50,
    /// Optional inner public I/O words of Party B's leg circuit preceding the 7 `C_port` words.
    pub leg_b_inner_pub_io: Vec<u64>,
    /// Party B's hiding `BlindedPortZk` proof (`PortSide::Right`).
    pub leg_b_proof: BlindedPortLegProof,
    /// Public statement of the filled residual `.slbc` membrane.
    pub fill_stmt: MembraneFillStatement,
    /// Real hiding `ZkSlab` proof of the filled residual `.slbc` membrane.
    pub fill_proof: MembraneFillProof,
    /// Optional verified `DRGLINK/BUS/v1` (`commit48`) discharge satisfying [`CoReceipt::sem_bus_pin`].
    pub sem_bus_discharge: Option<SemBusPredicateDischarge>,
    /// Verified `DRGLINK/BUS/v1`-linked `SVB6` discharges satisfying any moved `AssetId`'s
    /// pinned `MetaState.transfer_hook` (`IssuerHook`).
    pub issuer_hook_discharges: Vec<IssuerHookDischarge>,
}

/// Fully assembled, publicly verifiable 2-party balanced `MixedJoint` turn ready for acceptance by
/// [`crate::bushel_host::BushelHost`] and [`crate::layerless_spine::LayerlessSpineHost`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AssembledCoReceipt {
    pub co_receipt: CoReceipt,
    pub fill: CounterpartyFill,
    /// Real Lean-emitted `conservation_k4.wprog` `ZkSlab` proof binding the 2-party transfer and
    /// era-pinned burned fee.
    pub conservation: ConservationK4Proof,
}

fn deltas_encoding(deltas: &[AssetDelta]) -> Vec<u8> {
    let mut out = Vec::with_capacity(8 + deltas.len() * 16);
    out.extend_from_slice(&(deltas.len() as u64).to_le_bytes());
    for d in deltas {
        out.extend_from_slice(&d.asset.to_le_bytes());
        out.extend_from_slice(&d.delta.to_le_bytes());
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn co_receipt_leg_a_statement(
    owner_a: PrincipalId,
    bushel_id: BushelId,
    instance_id: InstanceId,
    pre_commit_a: &Digest50,
    post_commit_a: &Digest50,
    delta_a: &[AssetDelta],
    leg_a_vk: &Digest50,
    leg_a_inner_pub_io: &[u64],
    membrane_vk_digest: &Digest50,
    required_c_membrane: Option<&Digest50>,
    hole_predicate: HolePredicate,
    expiry_era: Option<u64>,
    cap_handoff_digest: Option<&Digest50>,
    sem_bus_pin_digest: Option<&Digest50>,
) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(b"panzk-zkvm/co-receipt/leg-a/v2");
    out.extend_from_slice(&words_bytes(&[owner_a, bushel_id, instance_id]));
    out.extend_from_slice(pre_commit_a);
    out.extend_from_slice(post_commit_a);
    out.extend_from_slice(&deltas_encoding(delta_a));
    out.extend_from_slice(leg_a_vk);
    out.extend_from_slice(&(leg_a_inner_pub_io.len() as u64).to_le_bytes());
    out.extend_from_slice(&words_bytes(leg_a_inner_pub_io));
    out.extend_from_slice(membrane_vk_digest);
    match required_c_membrane {
        Some(cm) => {
            out.push(1);
            out.extend_from_slice(cm);
        }
        None => out.push(0),
    }
    out.extend_from_slice(&hole_predicate.to_bytes());
    match expiry_era {
        Some(exp) => {
            out.push(1);
            out.extend_from_slice(&exp.to_le_bytes());
        }
        None => out.push(0),
    }
    match cap_handoff_digest {
        Some(hd) => {
            out.push(1);
            out.extend_from_slice(hd);
        }
        None => out.push(0),
    }
    if let Some(sd) = sem_bus_pin_digest {
        out.push(1);
        out.extend_from_slice(sd);
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn co_receipt_leg_b_statement(
    owner_b: PrincipalId,
    pre_commit_b: &Digest50,
    post_commit_b: &Digest50,
    delta_b: &[AssetDelta],
    leg_b_vk: &Digest50,
    leg_b_inner_pub_io: &[u64],
    fill_stmt: &MembraneFillStatement,
    cap_handoff_digest: Option<&Digest50>,
    sem_bus_commit48: Option<&BinDigest>,
    issuer_hook_discharges: &[IssuerHookDischarge],
) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(b"panzk-zkvm/co-receipt/leg-b/v2");
    out.extend_from_slice(&owner_b.to_le_bytes());
    out.extend_from_slice(pre_commit_b);
    out.extend_from_slice(post_commit_b);
    out.extend_from_slice(&deltas_encoding(delta_b));
    out.extend_from_slice(leg_b_vk);
    out.extend_from_slice(&(leg_b_inner_pub_io.len() as u64).to_le_bytes());
    out.extend_from_slice(&words_bytes(leg_b_inner_pub_io));
    out.extend_from_slice(&fill_stmt.to_bytes());
    match cap_handoff_digest {
        Some(hd) => {
            out.push(1);
            out.extend_from_slice(hd);
        }
        None => out.push(0),
    }
    if let Some(c48) = sem_bus_commit48 {
        out.push(1);
        out.extend_from_slice(c48);
    }
    if !issuer_hook_discharges.is_empty() {
        out.push(2);
        out.extend_from_slice(&(issuer_hook_discharges.len() as u64).to_le_bytes());
        for h in issuer_hook_discharges {
            out.extend_from_slice(&h.asset.to_le_bytes());
            out.extend_from_slice(&h.commit48);
            out.extend_from_slice(&h.action_digest);
            out.extend_from_slice(&h.traded_amount.to_le_bytes());
        }
    }
    out
}

impl CoReceipt {
    /// Canonical 50-byte digest of the bound [`CapHandoff`], if any.
    pub fn cap_handoff_digest(&self) -> Option<Digest50> {
        self.cap_handoff.as_ref().map(|h| h.digest(self.owner_a))
    }

    /// Canonical 50-byte digest of the bound [`SemBusPredicatePin`], if any.
    pub fn sem_bus_pin_digest(&self) -> Option<Digest50> {
        self.sem_bus_pin.as_ref().map(SemBusPredicatePin::digest)
    }

    fn leg_a_statement(&self) -> Vec<u8> {
        let hd = self.cap_handoff_digest();
        let sd = self.sem_bus_pin_digest();
        co_receipt_leg_a_statement(
            self.owner_a,
            self.bushel_id,
            self.instance_id,
            &self.pre_commit_a,
            &self.post_commit_a,
            &self.delta_a,
            &self.leg_a_vk,
            &self.leg_a_inner_pub_io,
            &self.membrane_vk.vk_digest,
            self.required_c_membrane.as_ref(),
            self.hole_predicate,
            self.expiry_era,
            hd.as_ref(),
            sd.as_ref(),
        )
    }

    /// Canonical 50-byte commitment to Party A's public `CoReceipt`.
    pub fn digest(&self) -> Digest50 {
        let stmt = self.leg_a_statement();
        digest50(b"bushel.co_receipt.v1", &[&stmt, &self.port_ticket.anchor])
    }
}

impl CounterpartyFill {
    fn leg_b_statement(&self, cap_handoff_digest: Option<&Digest50>) -> Vec<u8> {
        let c48 = self.sem_bus_discharge.as_ref().map(|d| &d.commit48);
        co_receipt_leg_b_statement(
            self.owner_b,
            &self.pre_commit_b,
            &self.post_commit_b,
            &self.delta_b,
            &self.leg_b_vk,
            &self.leg_b_inner_pub_io,
            &self.fill_stmt,
            cap_handoff_digest,
            c48,
            &self.issuer_hook_discharges,
        )
    }
}

impl AssembledCoReceipt {
    /// Pair of nullifiers (`[pre_commit_a, pre_commit_b]`) carried in the `Small` spine envelope.
    pub fn nfs(&self) -> [Digest50; 2] {
        [self.co_receipt.pre_commit_a, self.fill.pre_commit_b]
    }

    /// Pair of output commitments (`[post_commit_a, post_commit_b]`) carried in the `Small` envelope.
    pub fn cms(&self) -> [Digest50; 2] {
        [self.co_receipt.post_commit_a, self.fill.post_commit_b]
    }

    /// Canonical 50-byte digest of the assembled 2-party proof.
    pub fn digest(&self) -> Digest50 {
        let co_d = self.co_receipt.digest();
        let hd = self.co_receipt.cap_handoff_digest();
        let b_stmt = self.fill.leg_b_statement(hd.as_ref());
        let cons_words: Vec<u8> = ConservationK4Proof::input_words(
            self.conservation.native_asset,
            self.conservation.fee,
            &self.conservation.legs,
        )
        .into_iter()
        .flat_map(u64::to_le_bytes)
        .collect();
        digest50(
            b"bushel.co_receipt.assembled.v1",
            &[&co_d, &b_stmt, &self.conservation.anchor_tct_root, &cons_words],
        )
    }
}

/// **Party A — Create an Asynchronous [`CoReceipt`] (`PendingForm`):**
///
/// Uses ONLY Party A's private interior state (`init_bal_a`), the agreed blinded port value
/// `[port_asset, port_amount, port_price]`, and blinding salt `r_port` (Party A NEVER sees
/// Party B's private vault balance or membrane witness!).
#[allow(clippy::too_many_arguments)]
pub fn create_co_receipt(
    owner_a: PrincipalId,
    bushel_id: BushelId,
    instance_id: InstanceId,
    pre_commit_a: Digest50,
    post_commit_a: Digest50,
    init_bal_a: u64,
    port_asset: BushelId,
    port_amount: u64,
    port_price: u64,
    r_port: &PortSalt256,
    membrane_vk: ResidualCircuitVk,
    required_c_membrane: Option<Digest50>,
    hole_predicate: HolePredicate,
    expiry_era: Option<u64>,
    profile: BinZkProfile,
    seed: [u8; 32],
) -> Result<CoReceipt, CoReceiptError> {
    create_co_receipt_with_handoff(
        owner_a,
        bushel_id,
        instance_id,
        pre_commit_a,
        post_commit_a,
        init_bal_a,
        port_asset,
        port_amount,
        port_price,
        r_port,
        membrane_vk,
        required_c_membrane,
        hole_predicate,
        expiry_era,
        None,
        profile,
        seed,
    )
}

/// **Party A — Create a Parametric Asynchronous [`CoReceipt`] Using Any `MetaBushel`-Registered
/// Blinded-Port Leg Circuit `leg_a_circuit`:**
///
/// Generalizes [`create_co_receipt_with_handoff`] beyond the canonical buyer fixture so ANY
/// [`LoadedSlabCircuit`] registered as a method `vk` in a bushel's `MetaState` (binding `C_port`
/// as its trailing 7 public I/O words) can serve as Party A's blinded leg.
#[allow(clippy::too_many_arguments)]
pub fn create_co_receipt_parametric(
    owner_a: PrincipalId,
    bushel_id: BushelId,
    instance_id: InstanceId,
    pre_commit_a: Digest50,
    post_commit_a: Digest50,
    delta_a: Vec<AssetDelta>,
    leg_a_circuit: &LoadedSlabCircuit,
    port_words_a: &[usize],
    inner_witness_a: &[u64],
    inner_pub_io_a: &[u64],
    y_port: &[u64],
    r_port: &PortSalt256,
    membrane_vk: ResidualCircuitVk,
    required_c_membrane: Option<Digest50>,
    hole_predicate: HolePredicate,
    expiry_era: Option<u64>,
    cap_handoff: Option<CapHandoff>,
    profile: BinZkProfile,
    seed: [u8; 32],
) -> Result<CoReceipt, CoReceiptError> {
    create_co_receipt_parametric_with_sem_bus(
        owner_a,
        bushel_id,
        instance_id,
        pre_commit_a,
        post_commit_a,
        delta_a,
        leg_a_circuit,
        port_words_a,
        inner_witness_a,
        inner_pub_io_a,
        y_port,
        r_port,
        membrane_vk,
        required_c_membrane,
        hole_predicate,
        expiry_era,
        cap_handoff,
        None,
        profile,
        seed,
    )
}

/// Parametric [`CoReceipt`] constructor binding an optional expressive `SemDsl` / `DRGLINK/BUS/v1`
/// (`commit48`) [`SemBusPredicatePin`] into both `port_ticket` and `leg_a_statement`.
#[allow(clippy::too_many_arguments)]
pub fn create_co_receipt_parametric_with_sem_bus(
    owner_a: PrincipalId,
    bushel_id: BushelId,
    instance_id: InstanceId,
    pre_commit_a: Digest50,
    post_commit_a: Digest50,
    delta_a: Vec<AssetDelta>,
    leg_a_circuit: &LoadedSlabCircuit,
    port_words_a: &[usize],
    inner_witness_a: &[u64],
    inner_pub_io_a: &[u64],
    y_port: &[u64],
    r_port: &PortSalt256,
    membrane_vk: ResidualCircuitVk,
    required_c_membrane: Option<Digest50>,
    hole_predicate: HolePredicate,
    expiry_era: Option<u64>,
    cap_handoff: Option<CapHandoff>,
    sem_bus_pin: Option<SemBusPredicatePin>,
    profile: BinZkProfile,
    seed: [u8; 32],
) -> Result<CoReceipt, CoReceiptError> {
    if y_port.is_empty() || y_port.len() > MAX_BLIND_PORT_WORDS || port_words_a.len() != y_port.len() {
        return Err(CoReceiptError::InvalidPortWidth {
            expected: y_port.len(),
            got: port_words_a.len(),
        });
    }
    let handoff_digest = cap_handoff.as_ref().map(|h| h.digest(owner_a));
    let sem_bus_digest = sem_bus_pin.as_ref().map(SemBusPredicatePin::digest);
    let effective_salt =
        derive_bound_port_salt(r_port, handoff_digest.as_ref(), sem_bus_digest.as_ref());
    let port_ticket = PortAnchorTicket::seal(y_port, &effective_salt)
        .ok_or(CoReceiptError::InvalidWitness("failed to seal port ticket"))?;
    let leg_a_vk = *leg_a_circuit.digest50();
    let pub_stmt = co_receipt_leg_a_statement(
        owner_a,
        bushel_id,
        instance_id,
        &pre_commit_a,
        &post_commit_a,
        &delta_a,
        &leg_a_vk,
        inner_pub_io_a,
        &membrane_vk.vk_digest,
        required_c_membrane.as_ref(),
        hole_predicate,
        expiry_era,
        handoff_digest.as_ref(),
        sem_bus_digest.as_ref(),
    );
    let spec_a = BlindedPortLegSpec {
        side: PortSide::Left,
        circuit: leg_a_circuit,
        inner_pub_io: inner_pub_io_a,
        public_statement: &pub_stmt,
        profile,
        dest: CO_RECEIPT_DESTINATION,
    };
    let fresh = crate::fresh_zk_seed(b"panzk-zkvm/co_receipt/leg_a/fresh-seed/v1", seed)
        .map_err(|e| CoReceiptError::Spine(SpineError::Circuit(format!("operating-system entropy unavailable: {e}"))))?;
    let mut rng = XofRng::from_seed(fresh);
    let leg_a_proof = prove_blinded_port_leg(
        &spec_a,
        port_words_a,
        inner_witness_a,
        &effective_salt,
        &port_ticket.anchor,
        &mut rng,
    )?;
    Ok(CoReceipt {
        owner_a,
        bushel_id,
        instance_id,
        pre_commit_a,
        post_commit_a,
        delta_a,
        port_ticket,
        leg_a_vk,
        leg_a_inner_pub_io: inner_pub_io_a.to_vec(),
        leg_a_proof,
        membrane_vk,
        required_c_membrane,
        hole_predicate,
        expiry_era,
        cap_handoff,
        sem_bus_pin,
        profile,
    })
}

/// Create an asynchronous [`CoReceipt`] gated by an expressive `SemDsl` / `DRGLINK/BUS/v1`
/// (`commit48`) [`SemBusPredicatePin`].
#[allow(clippy::too_many_arguments)]
pub fn create_co_receipt_with_sem_bus(
    owner_a: PrincipalId,
    bushel_id: BushelId,
    instance_id: InstanceId,
    pre_commit_a: Digest50,
    post_commit_a: Digest50,
    init_bal_a: u64,
    port_asset: BushelId,
    port_amount: u64,
    port_price: u64,
    r_port: &PortSalt256,
    membrane_vk: ResidualCircuitVk,
    required_c_membrane: Option<Digest50>,
    hole_predicate: HolePredicate,
    expiry_era: Option<u64>,
    sem_bus_pin: SemBusPredicatePin,
    profile: BinZkProfile,
    seed: [u8; 32],
) -> Result<CoReceipt, CoReceiptError> {
    if port_amount == 0 || port_amount > BUYER_SPEND_CAP || port_amount > init_bal_a {
        return Err(CoReceiptError::InvalidWitness(
            "port_amount must be in 1..=min(BUYER_SPEND_CAP, init_bal_a)",
        ));
    }
    if port_price & 1 != 0 {
        return Err(CoReceiptError::InvalidWitness("buyer leg requires even port_price"));
    }
    let y_port = [port_asset, port_amount, port_price];
    let delta_a = vec![AssetDelta {
        asset: port_asset,
        delta: 0u64.wrapping_sub(port_amount),
    }];
    let buyer_circuit = pinned_buyer_leg_circuit()?;
    let wit_a = [
        init_bal_a,
        init_bal_a - port_amount,
        BUYER_SPEND_CAP - port_amount,
        port_asset,
        port_amount,
        port_price,
        BUYER_SPEND_CAP,
    ];
    create_co_receipt_parametric_with_sem_bus(
        owner_a,
        bushel_id,
        instance_id,
        pre_commit_a,
        post_commit_a,
        delta_a,
        buyer_circuit,
        &BUYER_PORT_WORDS,
        &wit_a,
        &[],
        &y_port,
        r_port,
        membrane_vk,
        required_c_membrane,
        hole_predicate,
        expiry_era,
        None,
        Some(sem_bus_pin),
        profile,
        seed,
    )
}

/// **Party A — Create an Asynchronous [`CoReceipt`] with an Optional Atomic [`CapHandoff`]:**
///
/// Uses Lean's canonical pinned `BUYER_LEG_SLBC` fixture. When `cap_handoff` is `Some(h)`, mixes
/// `h.digest(owner_a)` into both the salted `BlindedPort` commitment (`derive_handoff_port_salt`)
/// and Party A's pre-challenge leg statement so Party A can atomically pay/settle AND introduce
/// Party B to a capability slot in one 2-party blind turn.
#[allow(clippy::too_many_arguments)]
pub fn create_co_receipt_with_handoff(
    owner_a: PrincipalId,
    bushel_id: BushelId,
    instance_id: InstanceId,
    pre_commit_a: Digest50,
    post_commit_a: Digest50,
    init_bal_a: u64,
    port_asset: BushelId,
    port_amount: u64,
    port_price: u64,
    r_port: &PortSalt256,
    membrane_vk: ResidualCircuitVk,
    required_c_membrane: Option<Digest50>,
    hole_predicate: HolePredicate,
    expiry_era: Option<u64>,
    cap_handoff: Option<CapHandoff>,
    profile: BinZkProfile,
    seed: [u8; 32],
) -> Result<CoReceipt, CoReceiptError> {
    if port_amount == 0 || port_amount > BUYER_SPEND_CAP || port_amount > init_bal_a {
        return Err(CoReceiptError::InvalidWitness(
            "port_amount must be in 1..=min(BUYER_SPEND_CAP, init_bal_a)",
        ));
    }
    if port_price & 1 != 0 {
        return Err(CoReceiptError::InvalidWitness("buyer leg requires even port_price"));
    }
    let y_port = [port_asset, port_amount, port_price];
    let delta_a = vec![AssetDelta {
        asset: port_asset,
        delta: 0u64.wrapping_sub(port_amount),
    }];
    let buyer_circuit = pinned_buyer_leg_circuit()?;
    let wit_a = [
        init_bal_a,
        init_bal_a - port_amount,
        BUYER_SPEND_CAP - port_amount,
        port_asset,
        port_amount,
        port_price,
        BUYER_SPEND_CAP,
    ];
    create_co_receipt_parametric(
        owner_a,
        bushel_id,
        instance_id,
        pre_commit_a,
        post_commit_a,
        delta_a,
        buyer_circuit,
        &BUYER_PORT_WORDS,
        &wit_a,
        &[],
        &y_port,
        r_port,
        membrane_vk,
        required_c_membrane,
        hole_predicate,
        expiry_era,
        cap_handoff,
        profile,
        seed,
    )
}

/// **Party B — Independently Fill Party A's [`CoReceipt`] Using Any `MetaBushel`-Registered
/// Blinded-Port Leg Circuit `leg_b_circuit`:**
///
/// Generalizes [`fill_co_receipt`] so ANY [`LoadedSlabCircuit`] registered as a method `vk` in
/// the bushel's `MetaState` (binding `C_port` as its trailing 7 public I/O words) can serve as
/// Party B's blinded leg.
#[allow(clippy::too_many_arguments)]
pub fn fill_co_receipt_parametric(
    co_receipt: &CoReceipt,
    owner_b: PrincipalId,
    pre_commit_b: Digest50,
    post_commit_b: Digest50,
    leg_b_circuit: &LoadedSlabCircuit,
    port_words_b: &[usize],
    inner_witness_b: &[u64],
    inner_pub_io_b: &[u64],
    y_port: &[u64],
    r_port: &PortSalt256,
    captured_membrane: &CapturedMembrane,
    counterparty_holes: &[u64],
    seed_membrane: [u8; 32],
    seed_port: [u8; 32],
) -> Result<CounterpartyFill, CoReceiptError> {
    fill_co_receipt_parametric_with_sem_bus(
        co_receipt,
        owner_b,
        pre_commit_b,
        post_commit_b,
        leg_b_circuit,
        port_words_b,
        inner_witness_b,
        inner_pub_io_b,
        y_port,
        r_port,
        captured_membrane,
        counterparty_holes,
        None,
        seed_membrane,
        seed_port,
    )
}

/// Parametric [`CounterpartyFill`] constructor attaching an optional verified
/// [`SemBusPredicateDischarge`] matching [`CoReceipt::sem_bus_pin`].
#[allow(clippy::too_many_arguments)]
pub fn fill_co_receipt_parametric_with_sem_bus(
    co_receipt: &CoReceipt,
    owner_b: PrincipalId,
    pre_commit_b: Digest50,
    post_commit_b: Digest50,
    leg_b_circuit: &LoadedSlabCircuit,
    port_words_b: &[usize],
    inner_witness_b: &[u64],
    inner_pub_io_b: &[u64],
    y_port: &[u64],
    r_port: &PortSalt256,
    captured_membrane: &CapturedMembrane,
    counterparty_holes: &[u64],
    sem_bus_discharge: Option<SemBusPredicateDischarge>,
    seed_membrane: [u8; 32],
    seed_port: [u8; 32],
) -> Result<CounterpartyFill, CoReceiptError> {
    if y_port.len() != co_receipt.port_ticket.port_words || port_words_b.len() != y_port.len() {
        return Err(CoReceiptError::InvalidPortWidth {
            expected: co_receipt.port_ticket.port_words,
            got: port_words_b.len(),
        });
    }
    if co_receipt.sem_bus_pin.is_some() != sem_bus_discharge.is_some() {
        return Err(CoReceiptError::SemBusPredicateRejected(
            "sem_bus_pin and sem_bus_discharge presence mismatch".into(),
        ));
    }
    if let Some(h) = &co_receipt.cap_handoff {
        if h.child.holder != owner_b {
            return Err(CoReceiptError::CapHandoffMismatch(
                "cap_handoff.child.holder != owner_b",
            ));
        }
    }
    let handoff_digest = co_receipt.cap_handoff_digest();
    let sem_bus_digest = co_receipt.sem_bus_pin_digest();
    let effective_salt =
        derive_bound_port_salt(r_port, handoff_digest.as_ref(), sem_bus_digest.as_ref());
    if compute_blinded_port_anchor(y_port, &effective_salt) != co_receipt.port_ticket.anchor {
        return Err(CoReceiptError::PortAnchorMismatch);
    }
    if captured_membrane.vk_residual.vk_digest != co_receipt.membrane_vk.vk_digest {
        return Err(CoReceiptError::MembraneVkMismatch);
    }
    if let Some(req_cm) = co_receipt.required_c_membrane {
        if captured_membrane.c_membrane != req_cm {
            return Err(CoReceiptError::MembraneCommitmentMismatch);
        }
    }
    let delta_b = negate_deltas(&co_receipt.delta_a)?;
    let expected_transfer_amount = single_debit(&co_receipt.delta_a).map(|(_, amt)| amt);
    if let (Some(pin), Some(dis), Some(amt)) = (
        &co_receipt.sem_bus_pin,
        &sem_bus_discharge,
        expected_transfer_amount,
    ) {
        dis.verify(pin, amt, co_receipt.profile)?;
    }
    let (fill_stmt, fill_proof) = prove_membrane_fill(
        captured_membrane,
        counterparty_holes,
        co_receipt.profile,
        seed_membrane,
    )?;
    co_receipt.hole_predicate.check(&fill_stmt, expected_transfer_amount)?;

    let leg_b_vk = *leg_b_circuit.digest50();
    let pub_stmt_b = co_receipt_leg_b_statement(
        owner_b,
        &pre_commit_b,
        &post_commit_b,
        &delta_b,
        &leg_b_vk,
        inner_pub_io_b,
        &fill_stmt,
        handoff_digest.as_ref(),
        sem_bus_discharge.as_ref().map(|d| &d.commit48),
        &[],
    );
    let spec_b = BlindedPortLegSpec {
        side: PortSide::Right,
        circuit: leg_b_circuit,
        inner_pub_io: inner_pub_io_b,
        public_statement: &pub_stmt_b,
        profile: co_receipt.profile,
        dest: CO_RECEIPT_DESTINATION,
    };
    let fresh_b = crate::fresh_zk_seed(b"panzk-zkvm/co_receipt/leg_b/fresh-seed/v1", seed_port)
        .map_err(|e| CoReceiptError::Spine(SpineError::Circuit(format!("operating-system entropy unavailable: {e}"))))?;
    let mut rng_b = XofRng::from_seed(fresh_b);
    let leg_b_proof = prove_blinded_port_leg(
        &spec_b,
        port_words_b,
        inner_witness_b,
        &effective_salt,
        &co_receipt.port_ticket.anchor,
        &mut rng_b,
    )?;
    Ok(CounterpartyFill {
        owner_b,
        pre_commit_b,
        post_commit_b,
        delta_b,
        leg_b_vk,
        leg_b_inner_pub_io: inner_pub_io_b.to_vec(),
        leg_b_proof,
        fill_stmt,
        fill_proof,
        sem_bus_discharge,
        issuer_hook_discharges: Vec::new(),
    })
}

/// Independently fill a [`CoReceipt`] carrying an expressive `SemDsl` / `DRGLINK/BUS/v1`
/// (`commit48`) [`SemBusPredicatePin`].
#[allow(clippy::too_many_arguments)]
pub fn fill_co_receipt_with_sem_bus(
    co_receipt: &CoReceipt,
    owner_b: PrincipalId,
    pre_commit_b: Digest50,
    post_commit_b: Digest50,
    init_bal_b: u64,
    port_asset: BushelId,
    port_amount: u64,
    port_price: u64,
    r_port: &PortSalt256,
    captured_membrane: &CapturedMembrane,
    counterparty_holes: &[u64],
    sem_bus_discharge: SemBusPredicateDischarge,
    seed_membrane: [u8; 32],
    seed_port: [u8; 32],
) -> Result<CounterpartyFill, CoReceiptError> {
    if (port_asset ^ SELLER_ASSET_PREFIX) & SELLER_ASSET_PREFIX_MASK != 0 {
        return Err(CoReceiptError::InvalidWitness(
            "seller leg requires port_asset in 0xA55E_0000..=0xA55E_FFFF",
        ));
    }
    let post_bal_b = init_bal_b
        .checked_add(port_amount)
        .ok_or(CoReceiptError::InvalidWitness("seller post balance overflow"))?;
    let y_port = [port_asset, port_amount, port_price];
    let seller_circuit = pinned_seller_leg_circuit()?;
    let wit_b = [port_asset, port_amount, port_price, init_bal_b, post_bal_b, 0];
    fill_co_receipt_parametric_with_sem_bus(
        co_receipt,
        owner_b,
        pre_commit_b,
        post_commit_b,
        seller_circuit,
        &SELLER_PORT_WORDS,
        &wit_b,
        &[],
        &y_port,
        r_port,
        captured_membrane,
        counterparty_holes,
        Some(sem_bus_discharge),
        seed_membrane,
        seed_port,
    )
}

/// **Party B — Independently Fill Party A's [`CoReceipt`]:**
///
/// Uses ONLY Party A's public [`CoReceipt`], Party B's own private balance `init_bal_b`, Party B's
/// captured residual membrane [`CapturedMembrane`], Lean's canonical pinned `SELLER_LEG_SLBC`, and
/// the shared blinded port opening `(port_asset, port_amount, port_price, r_port)` — Party B NEVER
/// sees Party A's `init_bal_a`!
#[allow(clippy::too_many_arguments)]
pub fn fill_co_receipt(
    co_receipt: &CoReceipt,
    owner_b: PrincipalId,
    pre_commit_b: Digest50,
    post_commit_b: Digest50,
    init_bal_b: u64,
    port_asset: BushelId,
    port_amount: u64,
    port_price: u64,
    r_port: &PortSalt256,
    captured_membrane: &CapturedMembrane,
    counterparty_holes: &[u64],
    seed_membrane: [u8; 32],
    seed_port: [u8; 32],
) -> Result<CounterpartyFill, CoReceiptError> {
    if (port_asset ^ SELLER_ASSET_PREFIX) & SELLER_ASSET_PREFIX_MASK != 0 {
        return Err(CoReceiptError::InvalidWitness(
            "seller leg requires port_asset in 0xA55E_0000..=0xA55E_FFFF",
        ));
    }
    let post_bal_b = init_bal_b
        .checked_add(port_amount)
        .ok_or(CoReceiptError::InvalidWitness("seller post balance overflow"))?;
    let y_port = [port_asset, port_amount, port_price];
    let seller_circuit = pinned_seller_leg_circuit()?;
    let wit_b = [port_asset, port_amount, port_price, init_bal_b, post_bal_b, 0];
    fill_co_receipt_parametric(
        co_receipt,
        owner_b,
        pre_commit_b,
        post_commit_b,
        seller_circuit,
        &SELLER_PORT_WORDS,
        &wit_b,
        &[],
        &y_port,
        r_port,
        captured_membrane,
        counterparty_holes,
        seed_membrane,
        seed_port,
    )
}

/// Build the canonical sorted 4-leg `conservation_k4.wprog` vector for a 2-party transfer of
/// `(traded_asset, traded_amount)` paired with a burned `fee` on `native_asset`.
fn build_co_receipt_conservation_legs(
    native_asset: u64,
    fee: u64,
    native_fee_input: u64,
    traded_asset: u64,
    traded_amount: u64,
) -> Result<[ConservationK4Leg; 4], CoReceiptError> {
    if native_fee_input < fee {
        return Err(CoReceiptError::ConservationMismatch(
            "native_fee_input < era-pinned fee".into(),
        ));
    }
    let fee_change = native_fee_input - fee;
    if traded_asset == native_asset {
        Ok([
            ConservationK4Leg { asset: native_asset, amount: native_fee_input, is_output: false, same_next: true },
            ConservationK4Leg { asset: native_asset, amount: fee_change, is_output: true, same_next: true },
            ConservationK4Leg { asset: native_asset, amount: traded_amount, is_output: false, same_next: true },
            ConservationK4Leg { asset: native_asset, amount: traded_amount, is_output: true, same_next: false },
        ])
    } else if native_asset < traded_asset {
        Ok([
            ConservationK4Leg { asset: native_asset, amount: native_fee_input, is_output: false, same_next: true },
            ConservationK4Leg { asset: native_asset, amount: fee_change, is_output: true, same_next: false },
            ConservationK4Leg { asset: traded_asset, amount: traded_amount, is_output: false, same_next: true },
            ConservationK4Leg { asset: traded_asset, amount: traded_amount, is_output: true, same_next: false },
        ])
    } else {
        Ok([
            ConservationK4Leg { asset: traded_asset, amount: traded_amount, is_output: false, same_next: true },
            ConservationK4Leg { asset: traded_asset, amount: traded_amount, is_output: true, same_next: false },
            ConservationK4Leg { asset: native_asset, amount: native_fee_input, is_output: false, same_next: true },
            ConservationK4Leg { asset: native_asset, amount: fee_change, is_output: true, same_next: false },
        ])
    }
}

/// Verify the 2-party `(CoReceipt, CounterpartyFill)` pair against explicit caller-resolved
/// [`LoadedSlabCircuit`] leg circuits (e.g., resolved from a bushel's `MetaState.method_table`):
/// checks exact `MixedJoint` delta cancellation, circuit `vk` digest pins, two-prover
/// `BlindedPortZk` composition on `(leg_a_circuit, leg_b_circuit)`, and the `1st Futamura`
/// residual `.slbc` membrane fill + [`HolePredicate`].
pub fn verify_co_receipt_pair_with_circuits(
    co_receipt: &CoReceipt,
    fill: &CounterpartyFill,
    leg_a_circuit: &LoadedSlabCircuit,
    leg_b_circuit: &LoadedSlabCircuit,
) -> Result<(BushelId, u64), CoReceiptError> {
    if co_receipt.port_ticket.port_words == 0
        || co_receipt.port_ticket.port_words > MAX_BLIND_PORT_WORDS
    {
        return Err(CoReceiptError::InvalidPortWidth {
            expected: MAX_BLIND_PORT_WORDS,
            got: co_receipt.port_ticket.port_words,
        });
    }
    if *leg_a_circuit.digest50() != co_receipt.leg_a_vk {
        return Err(CoReceiptError::LegCircuitVkMismatch {
            side: PortSide::Left,
            expected: co_receipt.leg_a_vk,
            got: *leg_a_circuit.digest50(),
        });
    }
    if *leg_b_circuit.digest50() != fill.leg_b_vk {
        return Err(CoReceiptError::LegCircuitVkMismatch {
            side: PortSide::Right,
            expected: fill.leg_b_vk,
            got: *leg_b_circuit.digest50(),
        });
    }
    let (traded_asset, traded_amount) = single_debit(&co_receipt.delta_a)
        .ok_or(CoReceiptError::UnbalancedDeltas)?;

    let mut combined = Vec::with_capacity(co_receipt.delta_a.len() + fill.delta_b.len());
    combined.extend_from_slice(&co_receipt.delta_a);
    combined.extend_from_slice(&fill.delta_b);
    if !deltas_balanced(&combined) {
        return Err(CoReceiptError::UnbalancedDeltas);
    }

    if let Some(req_cm) = co_receipt.required_c_membrane {
        if fill.fill_stmt.c_membrane != req_cm {
            return Err(CoReceiptError::MembraneCommitmentMismatch);
        }
    }
    if fill.fill_stmt.vk_digest != co_receipt.membrane_vk.vk_digest {
        return Err(CoReceiptError::MembraneVkMismatch);
    }
    verify_membrane_fill(
        &co_receipt.membrane_vk,
        &fill.fill_stmt,
        co_receipt.profile,
        &fill.fill_proof,
    )?;
    co_receipt.hole_predicate.check(&fill.fill_stmt, Some(traded_amount))?;

    match (&co_receipt.sem_bus_pin, &fill.sem_bus_discharge) {
        (None, None) => {}
        (Some(pin), Some(dis)) => {
            dis.verify(pin, traded_amount, co_receipt.profile)?;
        }
        _ => {
            return Err(CoReceiptError::SemBusPredicateRejected(
                "sem_bus_pin and sem_bus_discharge presence mismatch".into(),
            ));
        }
    }

    if let Some(h) = &co_receipt.cap_handoff {
        if h.child.holder != fill.owner_b {
            return Err(CoReceiptError::CapHandoffMismatch(
                "cap_handoff.child.holder != fill.owner_b",
            ));
        }
    }
    let handoff_digest = co_receipt.cap_handoff_digest();
    let stmt_a = co_receipt.leg_a_statement();
    let stmt_b = fill.leg_b_statement(handoff_digest.as_ref());
    let spec_a = BlindedPortLegSpec {
        side: PortSide::Left,
        circuit: leg_a_circuit,
        inner_pub_io: &co_receipt.leg_a_inner_pub_io,
        public_statement: &stmt_a,
        profile: co_receipt.profile,
        dest: CO_RECEIPT_DESTINATION,
    };
    let spec_b = BlindedPortLegSpec {
        side: PortSide::Right,
        circuit: leg_b_circuit,
        inner_pub_io: &fill.leg_b_inner_pub_io,
        public_statement: &stmt_b,
        profile: co_receipt.profile,
        dest: CO_RECEIPT_DESTINATION,
    };
    verify_blinded_port_composition(
        &co_receipt.port_ticket.anchor,
        &spec_a,
        &co_receipt.leg_a_proof,
        &spec_b,
        &fill.leg_b_proof,
    )?;

    Ok((traded_asset, traded_amount))
}

/// Verify the 2-party `(CoReceipt, CounterpartyFill)` pair independently of any spine block
/// against the canonical pinned Lean `BUYER_LEG_SLBC` / `SELLER_LEG_SLBC` fixtures.
pub fn verify_co_receipt_pair(
    co_receipt: &CoReceipt,
    fill: &CounterpartyFill,
) -> Result<(BushelId, u64), CoReceiptError> {
    let buyer_circuit = pinned_buyer_leg_circuit()?;
    let seller_circuit = pinned_seller_leg_circuit()?;
    verify_co_receipt_pair_with_circuits(co_receipt, fill, buyer_circuit, seller_circuit)
}

/// **Public Assembler (Zero Private Witnesses!) — Assemble a Verified Parametric 2-Party [`TurnEnvelope`]:**
///
/// Like [`assemble_co_receipt_turn`], but verifies against explicit `MetaBushel`-registered
/// `(leg_a_circuit, leg_b_circuit)` circuits.
#[allow(clippy::too_many_arguments)]
pub fn assemble_co_receipt_turn_with_circuits<P>(
    co_receipt: CoReceipt,
    fill: CounterpartyFill,
    leg_a_circuit: &LoadedSlabCircuit,
    leg_b_circuit: &LoadedSlabCircuit,
    anchor_tct_root: Digest50,
    era_idx: u8,
    native_asset: u64,
    fee: u64,
    native_fee_input: u64,
    seed_conservation: [u8; 32],
) -> Result<TurnEnvelope<P>, CoReceiptError> {
    let (traded_asset, traded_amount) =
        verify_co_receipt_pair_with_circuits(&co_receipt, &fill, leg_a_circuit, leg_b_circuit)?;
    let legs = build_co_receipt_conservation_legs(
        native_asset,
        fee,
        native_fee_input,
        traded_asset,
        traded_amount,
    )?;
    let nfs = vec![co_receipt.pre_commit_a, fill.pre_commit_b];
    let cms = vec![co_receipt.post_commit_a, fill.post_commit_b];
    let conservation = prove_conservation_k4_proof(
        anchor_tct_root,
        era_idx,
        EnvelopeBucket::Small,
        &nfs,
        &cms,
        co_receipt.expiry_era,
        native_asset,
        fee,
        legs,
        co_receipt.profile,
        seed_conservation,
    )?;
    let expiry_era = co_receipt.expiry_era;
    let assembled = AssembledCoReceipt { co_receipt, fill, conservation };
    Ok(TurnEnvelope {
        nfs,
        cms,
        era_idx,
        bucket: EnvelopeBucket::Small,
        expiry_era,
        proof: TurnProof::CoReceipt(Box::new(assembled)),
    })
}

/// **Public Assembler (Zero Private Witnesses!) — Assemble a Verified 2-Party [`TurnEnvelope`]:**
///
/// Any third-party assembler holding ONLY Party A's public [`CoReceipt`] and Party B's public
/// [`CounterpartyFill`] verifies both half-turns against `BUYER_LEG_SLBC`/`SELLER_LEG_SLBC`,
/// proves `conservation_k4.wprog` at the era-pinned burned fee, and emits a ready-to-include
/// [`TurnEnvelope`] (`EnvelopeBucket::Small`) for [`crate::layerless_spine::LayerlessSpineHost`].
#[allow(clippy::too_many_arguments)]
pub fn assemble_co_receipt_turn<P>(
    co_receipt: CoReceipt,
    fill: CounterpartyFill,
    anchor_tct_root: Digest50,
    era_idx: u8,
    native_asset: u64,
    fee: u64,
    native_fee_input: u64,
    seed_conservation: [u8; 32],
) -> Result<TurnEnvelope<P>, CoReceiptError> {
    let buyer_circuit = pinned_buyer_leg_circuit()?;
    let seller_circuit = pinned_seller_leg_circuit()?;
    assemble_co_receipt_turn_with_circuits(
        co_receipt,
        fill,
        buyer_circuit,
        seller_circuit,
        anchor_tct_root,
        era_idx,
        native_asset,
        fee,
        native_fee_input,
        seed_conservation,
    )
}

/// Verify an [`AssembledCoReceipt`] end-to-end against explicit `MetaBushel`-resolved leg circuits
/// and spine envelope parameters.
#[allow(clippy::too_many_arguments)]
pub fn verify_assembled_co_receipt_with_circuits(
    assembled: &AssembledCoReceipt,
    leg_a_circuit: &LoadedSlabCircuit,
    leg_b_circuit: &LoadedSlabCircuit,
    pinned_tct_root: &Digest50,
    era_idx: u8,
    current_era: u64,
    native_asset: u64,
    expected_fee: u64,
    nfs: &[Digest50],
    cms: &[Digest50],
) -> Result<(BushelId, u64), CoReceiptError> {
    if let Some(exp) = assembled.co_receipt.expiry_era {
        if current_era > exp {
            return Err(CoReceiptError::ExpiredCoReceipt { expiry_era: exp, current_era });
        }
    }
    if nfs != assembled.nfs() || cms != assembled.cms() {
        return Err(CoReceiptError::ConservationMismatch(
            "envelope nfs/cms do not match CoReceipt pre/post commitments".into(),
        ));
    }
    let (traded_asset, traded_amount) = verify_co_receipt_pair_with_circuits(
        &assembled.co_receipt,
        &assembled.fill,
        leg_a_circuit,
        leg_b_circuit,
    )?;

    let cons = &assembled.conservation;
    if &cons.anchor_tct_root != pinned_tct_root {
        return Err(CoReceiptError::ConservationMismatch("anchor_tct_root mismatch".into()));
    }
    if cons.native_asset != native_asset || cons.fee != expected_fee {
        return Err(CoReceiptError::ConservationMismatch(
            "native_asset or era-pinned fee mismatch".into(),
        ));
    }
    // Verify that the conservation legs genuinely carry Party A's debit and Party B's credit.
    let has_in = cons
        .legs
        .iter()
        .any(|l| l.asset == traded_asset && !l.is_output && l.amount == traded_amount);
    let has_out = cons
        .legs
        .iter()
        .any(|l| l.asset == traded_asset && l.is_output && l.amount == traded_amount);
    if !has_in || !has_out {
        return Err(CoReceiptError::ConservationMismatch(
            "conservation_k4 legs do not bind the co-receipt's traded asset transfer".into(),
        ));
    }

    verify_conservation_k4_proof(
        cons,
        era_idx,
        EnvelopeBucket::Small,
        nfs,
        cms,
        assembled.co_receipt.expiry_era,
        assembled.co_receipt.profile,
    )?;

    Ok((traded_asset, traded_amount))
}

/// Verify an [`AssembledCoReceipt`] end-to-end against canonical `BUYER_LEG_SLBC`/`SELLER_LEG_SLBC`
/// and spine envelope parameters.
#[allow(clippy::too_many_arguments)]
pub fn verify_assembled_co_receipt(
    assembled: &AssembledCoReceipt,
    pinned_tct_root: &Digest50,
    era_idx: u8,
    current_era: u64,
    native_asset: u64,
    expected_fee: u64,
    nfs: &[Digest50],
    cms: &[Digest50],
) -> Result<(BushelId, u64), CoReceiptError> {
    let buyer_circuit = pinned_buyer_leg_circuit()?;
    let seller_circuit = pinned_seller_leg_circuit()?;
    verify_assembled_co_receipt_with_circuits(
        assembled,
        buyer_circuit,
        seller_circuit,
        pinned_tct_root,
        era_idx,
        current_era,
        native_asset,
        expected_fee,
        nfs,
        cms,
    )
}


// ---------------------------------------------------------------------------------------------
// `k`-party batch clearing (`PanZk.Bushel.BatchCoReceipt`)
// ---------------------------------------------------------------------------------------------

/// Most half-turns one batch carries: the eight slots of a `Large` envelope and the eight legs
/// of `permuted_conservation_k4.slbc`.
pub const MAX_BATCH_HALF_TURNS: usize = 8;

/// One edge of a batch: a payer's [`CoReceipt`] and the payee's [`CounterpartyFill`]. Each is
/// one half-turn of `PanZk.Bushel.BatchHalfTurn`; a maker in a ring is the payer of one edge and
/// the payee of another.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchEdge {
    pub co_receipt: CoReceipt,
    pub fill: CounterpartyFill,
}

/// A `k`-party batch (`2 ≤ k ≤ 8` half-turns) cleared by an untrusted matcher with one clearing
/// vector, the hole arguments of every edge's residual membrane, and one hiding proof of
/// `permuted_conservation_k4.slbc` over all its legs at the era-pinned fee.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchCoReceipt {
    pub edges: Vec<BatchEdge>,
    pub clearing: Vec<u64>,
    pub conservation: PermutedConservationK4Proof,
    /// The sealed auction this batch settles, if its clearing vector is an auction's verified
    /// outcome. `None`: the clearing vector is whatever every maker's membrane accepted.
    pub dark_fba: Option<Box<DarkFbaSettlement>>,
    /// The fee this batch pays its matcher, if any ([`verify_matcher_fee_claim`]).
    pub matcher_fee: Option<MatcherFeeClaim>,
}

/// The fee a batch pays its matcher: `amount` of `asset` into the matcher's output commitment
/// `recipient_cm`.
///
/// The fee is not a new kind of leg. It is one edge of the batch (the fee edge) whose payer is a
/// maker and whose payee is the matcher, so it rides in `permuted_conservation_k4.slbc` as that
/// edge's input and output and `recipient_cm` is that edge's `post_commit_b` among the envelope's
/// output commitments. What the claim adds is the statement, checked by every verifier, that this
/// edge is the matcher's whole part in the batch:
/// `sum(maker debits) - sum(maker credits) == amount` on `asset` and `0` on every other asset,
/// with the era-pinned spine fee burned on top as for any batch. The payer authorized the fee
/// edge the way it authorizes any payment, so the matcher cannot take a unit the makers did not
/// sign for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MatcherFeeClaim {
    pub asset: BushelId,
    pub amount: u64,
    pub recipient_cm: Digest50,
}

impl MatcherFeeClaim {
    /// The claim a fee edge supports: its traded asset and amount into the payee's output
    /// commitment.
    pub fn from_edge(edge: &BatchEdge) -> Result<Self, CoReceiptError> {
        let (asset, amount) = single_debit(&edge.co_receipt.delta_a)
            .ok_or(CoReceiptError::MatcherFee("fee edge payer has no single debit"))?;
        Ok(Self { asset, amount, recipient_cm: edge.fill.post_commit_b })
    }

    fn to_bytes(self) -> Vec<u8> {
        let mut out = Vec::with_capacity(66);
        out.extend_from_slice(&self.asset.to_le_bytes());
        out.extend_from_slice(&self.amount.to_le_bytes());
        out.extend_from_slice(&self.recipient_cm);
        out
    }
}

/// Check `claim` against the verified edges of a batch and their `trades`
/// ([`verify_batch_edges_with`]). Returns the index of the fee edge.
///
/// 1. `claim.amount` is positive and a valid signed delta.
/// 2. Exactly one edge pays into `claim.recipient_cm`, and that commitment is no other
///    half-turn's output.
/// 3. That edge trades exactly `(claim.asset, claim.amount)`.
/// 4. Its payee, the matcher, is the principal of no other half-turn.
/// 5. Every other half-turn's deltas plus the fee edge payer's, together with a credit of
///    `claim.amount` of `claim.asset`, balance per asset: the makers' net debit is the fee and
///    nothing else.
pub fn verify_matcher_fee_claim(
    edges: &[BatchEdge],
    trades: &[(BushelId, u64)],
    claim: &MatcherFeeClaim,
) -> Result<usize, CoReceiptError> {
    if claim.amount == 0 || claim.amount > i64::MAX as u64 {
        return Err(CoReceiptError::MatcherFee("fee amount is zero or not a signed delta"));
    }
    if edges.len() != trades.len() {
        return Err(CoReceiptError::MatcherFee("trades do not match the batch's edges"));
    }
    let mut fee_edges = edges.iter().enumerate().filter(|(_, e)| e.fill.post_commit_b == claim.recipient_cm);
    let Some((idx, fee_edge)) = fee_edges.next() else {
        return Err(CoReceiptError::MatcherFee("no edge pays into the recipient commitment"));
    };
    if fee_edges.next().is_some() || edges.iter().any(|e| e.co_receipt.post_commit_a == claim.recipient_cm) {
        return Err(CoReceiptError::MatcherFee("recipient commitment is the output of several half-turns"));
    }
    if trades[idx] != (claim.asset, claim.amount) {
        return Err(CoReceiptError::MatcherFee("fee edge does not trade the claimed asset and amount"));
    }
    let matcher = fee_edge.fill.owner_b;
    let elsewhere = edges
        .iter()
        .enumerate()
        .any(|(i, e)| e.co_receipt.owner_a == matcher || (i != idx && e.fill.owner_b == matcher));
    if elsewhere {
        return Err(CoReceiptError::MatcherFee("the matcher takes part in another half-turn"));
    }
    let mut maker_deltas = vec![AssetDelta { asset: claim.asset, delta: claim.amount }];
    for (i, e) in edges.iter().enumerate() {
        maker_deltas.extend_from_slice(&e.co_receipt.delta_a);
        if i != idx {
            maker_deltas.extend_from_slice(&e.fill.delta_b);
        }
    }
    if !deltas_balanced(&maker_deltas) {
        return Err(CoReceiptError::MatcherFee("the makers' net debit is not the claimed fee"));
    }
    Ok(idx)
}

/// The canonical digest of a batch's edges, which pads its envelope.
fn batch_edges_digest(edges: &[BatchEdge]) -> Digest50 {
    let mut parts: Vec<Vec<u8>> = Vec::with_capacity(edges.len());
    for e in edges {
        let hd = e.co_receipt.cap_handoff_digest();
        let mut v = e.co_receipt.digest().to_vec();
        v.extend_from_slice(&e.fill.leg_b_statement(hd.as_ref()));
        parts.push(v);
    }
    let refs: Vec<&[u8]> = parts.iter().map(|p| p.as_slice()).collect();
    digest50(b"bushel.batch_co_receipt.edges.v1", &refs)
}

/// `padTo8`: the half-turns' digests, then `pad 0, pad 1, …` up to eight slots. The padding is
/// derived from the edges, so an observer sees eight slots whatever `k` is
/// (`batchEnvelope_silhouette`).
fn pad_to_8(xs: Vec<Digest50>, label: &[u8], edges_digest: &Digest50) -> Vec<Digest50> {
    let mut out = xs;
    let mut i = 0u64;
    while out.len() < MAX_BATCH_HALF_TURNS {
        out.push(digest50(label, &[edges_digest, &i.to_le_bytes()]));
        i += 1;
    }
    out
}

/// The input commitments of the half-turns of `edges`, padded to eight slots.
pub fn batch_nfs(edges: &[BatchEdge]) -> Vec<Digest50> {
    let d = batch_edges_digest(edges);
    let xs = edges.iter().flat_map(|e| [e.co_receipt.pre_commit_a, e.fill.pre_commit_b]).collect();
    pad_to_8(xs, b"bushel.batch_co_receipt.pad.nf", &d)
}

/// The output commitments of the half-turns of `edges`, padded to eight slots.
pub fn batch_cms(edges: &[BatchEdge]) -> Vec<Digest50> {
    let d = batch_edges_digest(edges);
    let xs = edges.iter().flat_map(|e| [e.co_receipt.post_commit_a, e.fill.post_commit_b]).collect();
    pad_to_8(xs, b"bushel.batch_co_receipt.pad.cm", &d)
}

impl BatchCoReceipt {
    /// `k`, the number of half-turns.
    pub fn half_turns(&self) -> usize {
        2 * self.edges.len()
    }

    /// The input commitments of the half-turns, padded to eight slots.
    pub fn nfs(&self) -> Vec<Digest50> {
        batch_nfs(&self.edges)
    }

    /// The output commitments of the half-turns, padded to eight slots.
    pub fn cms(&self) -> Vec<Digest50> {
        batch_cms(&self.edges)
    }

    /// The expiry era shared by every edge.
    pub fn expiry_era(&self) -> Option<u64> {
        self.edges.first().and_then(|e| e.co_receipt.expiry_era)
    }

    /// Canonical 50-byte digest of the assembled batch.
    pub fn digest(&self) -> Digest50 {
        let words: Vec<u8> = PermutedConservationK4Proof::pub_io(self.conservation.target, &self.conservation.unsorted_legs)
            .into_iter()
            .flat_map(u64::to_le_bytes)
            .collect();
        let edges = batch_edges_digest(&self.edges);
        let clearing = words_bytes(&self.clearing);
        let core = match &self.dark_fba {
            None => digest50(
                b"bushel.batch_co_receipt.v1",
                &[&edges, &clearing, &self.conservation.anchor_tct_root, &words],
            ),
            Some(s) => digest50(
                b"bushel.batch_co_receipt.dark_fba.v1",
                &[&edges, &clearing, &self.conservation.anchor_tct_root, &words, &s.digest()],
            ),
        };
        match self.matcher_fee {
            None => core,
            Some(claim) => digest50(b"bushel.batch_co_receipt.matcher_fee.v1", &[&core, &claim.to_bytes()]),
        }
    }

    /// Check the matcher fee claim this batch carries, if any, against its verified `trades`
    /// ([`verify_matcher_fee_claim`]).
    pub fn verify_matcher_fee(&self, trades: &[(BushelId, u64)]) -> Result<(), CoReceiptError> {
        match &self.matcher_fee {
            None => Ok(()),
            Some(claim) => verify_matcher_fee_claim(&self.edges, trades, claim).map(|_| ()),
        }
    }

    /// Verify the dark auction settlement this batch carries, if any, against its own edges and
    /// clearing vector ([`verify_dark_fba_settlement`]).
    pub fn verify_dark_fba(&self) -> Result<Option<DarkSettled>, CoReceiptError> {
        verify_batch_dark_fba(&self.edges, &self.clearing, self.dark_fba.as_deref())
    }
}

/// [`BatchCoReceipt::verify_dark_fba`] over the parts of a batch.
pub fn verify_batch_dark_fba(
    edges: &[BatchEdge],
    clearing: &[u64],
    dark_fba: Option<&DarkFbaSettlement>,
) -> Result<Option<DarkSettled>, CoReceiptError> {
    match dark_fba {
        None => Ok(None),
        Some(s) => Ok(Some(verify_dark_fba_settlement(s, &edge_flows(edges), clearing)?)),
    }
}

/// Verify the edges of a batch against caller-resolved leg circuits (`resolve(bushel_id, vk)`):
/// `2 ≤ k ≤ 8` half-turns, one expiry era, profile and mode across the edges, every edge's
/// two-prover `BlindedPortZk` composition, membrane fill and hole predicate, every membrane
/// filled with the one clearing vector, distinct input commitments, and the deltas of all `k`
/// half-turns balanced per asset. Returns each edge's traded `(asset, amount)`.
pub fn verify_batch_edges_with<'c, R>(
    edges: &[BatchEdge],
    clearing: &[u64],
    mut resolve: R,
) -> Result<Vec<(BushelId, u64)>, CoReceiptError>
where
    R: FnMut(BushelId, &Digest50) -> Result<&'c LoadedSlabCircuit, CoReceiptError>,
{
    let k = 2 * edges.len();
    if !(2..=MAX_BATCH_HALF_TURNS).contains(&k) {
        return Err(CoReceiptError::ConservationMismatch(format!("batch of {k} half-turns outside 2..=8")));
    }
    let first = &edges[0].co_receipt;
    let mut trades = Vec::with_capacity(edges.len());
    let mut all_deltas = Vec::with_capacity(k);
    let mut seen = std::collections::BTreeSet::new();
    for e in edges {
        let co = &e.co_receipt;
        if co.expiry_era != first.expiry_era || co.profile != first.profile {
            return Err(CoReceiptError::ConservationMismatch("batch edges disagree on expiry or profile".into()));
        }
        if co.cap_handoff.is_some() {
            return Err(CoReceiptError::CapHandoffMismatch("a batch edge carries no capability handoff"));
        }
        if e.fill.fill_stmt.counterparty_holes != clearing {
            return Err(CoReceiptError::HolePredicateRejected("membrane not filled with the batch clearing vector".into()));
        }
        if !seen.insert(co.pre_commit_a) || !seen.insert(e.fill.pre_commit_b) {
            return Err(CoReceiptError::ConservationMismatch("input commitment spent twice in one batch".into()));
        }
        let leg_a = resolve(co.bushel_id, &co.leg_a_vk)?;
        let leg_b = resolve(co.bushel_id, &e.fill.leg_b_vk)?;
        trades.push(verify_co_receipt_pair_with_circuits(co, &e.fill, leg_a, leg_b)?);
        all_deltas.extend_from_slice(&co.delta_a);
        all_deltas.extend_from_slice(&e.fill.delta_b);
    }
    if !deltas_balanced(&all_deltas) {
        return Err(CoReceiptError::UnbalancedDeltas);
    }
    Ok(trades)
}

/// The eight unsorted legs of a batch: for each edge an input and an output of the traded
/// asset, the first native-asset input carrying the burned `fee` on top, then zero-amount native
/// legs. A positive fee needs a native-asset edge to burn it from.
pub fn build_batch_conservation_legs(
    trades: &[(BushelId, u64)],
    native_asset: u64,
    fee: u64,
) -> Result<[PermutedRawLeg; 8], CoReceiptError> {
    if 2 * trades.len() > MAX_BATCH_HALF_TURNS {
        return Err(CoReceiptError::ConservationMismatch("more than eight legs".into()));
    }
    let mut legs = [PermutedRawLeg { asset: native_asset, amount: 0, is_output: false }; 8];
    let mut fee_left = fee;
    for (i, &(asset, amount)) in trades.iter().enumerate() {
        let mut input = amount;
        if asset == native_asset && fee_left > 0 {
            input = amount
                .checked_add(fee_left)
                .ok_or_else(|| CoReceiptError::ConservationMismatch("fee overflow".into()))?;
            fee_left = 0;
        }
        legs[2 * i] = PermutedRawLeg { asset, amount: input, is_output: false };
        legs[2 * i + 1] = PermutedRawLeg { asset, amount, is_output: true };
    }
    if fee_left > 0 {
        return Err(CoReceiptError::ConservationMismatch("no native-asset edge to burn the fee".into()));
    }
    for (j, leg) in legs.iter_mut().enumerate().skip(2 * trades.len()) {
        leg.is_output = j % 2 == 1;
    }
    Ok(legs)
}

/// **Public matcher (zero private witnesses): assemble a `k`-party batch.** Verifies every edge
/// under the one clearing vector, proves `permuted_conservation_k4.slbc` over the batch's legs at
/// the era-pinned fee, and emits a `Large` [`TurnEnvelope`] whose eight slots hide `k`.
#[allow(clippy::too_many_arguments)]
pub fn assemble_batch_co_receipts_with<'c, P, R>(
    edges: Vec<BatchEdge>,
    clearing: Vec<u64>,
    resolve: R,
    anchor_tct_root: Digest50,
    era_idx: u8,
    native_asset: u64,
    fee: u64,
    seed_conservation: [u8; 32],
) -> Result<TurnEnvelope<P>, CoReceiptError>
where
    R: FnMut(BushelId, &Digest50) -> Result<&'c LoadedSlabCircuit, CoReceiptError>,
{
    assemble_batch(edges, clearing, None, None, resolve, anchor_tct_root, era_idx, native_asset, fee, seed_conservation)
}

/// **Public matcher paid by its makers.** [`assemble_batch_co_receipts_with`] for a batch one of
/// whose edges pays the matcher: `matcher_fee` must be the claim of that fee edge
/// ([`MatcherFeeClaim::from_edge`], [`verify_matcher_fee_claim`]). The matcher earns exactly the
/// spread its makers posted; `fee` is still the era-pinned spine fee, burned.
#[allow(clippy::too_many_arguments)]
pub fn assemble_batch_co_receipts_with_matcher_fee<'c, P, R>(
    edges: Vec<BatchEdge>,
    clearing: Vec<u64>,
    matcher_fee: MatcherFeeClaim,
    resolve: R,
    anchor_tct_root: Digest50,
    era_idx: u8,
    native_asset: u64,
    fee: u64,
    seed_conservation: [u8; 32],
) -> Result<TurnEnvelope<P>, CoReceiptError>
where
    R: FnMut(BushelId, &Digest50) -> Result<&'c LoadedSlabCircuit, CoReceiptError>,
{
    assemble_batch(
        edges,
        clearing,
        None,
        Some(matcher_fee),
        resolve,
        anchor_tct_root,
        era_idx,
        native_asset,
        fee,
        seed_conservation,
    )
}

/// **Public matcher of a dark batch.** [`assemble_batch_co_receipts_with`] for the edges that
/// settle fills of the sealed auction `settlement`: the clearing vector is not an input but the
/// auction's verified outcome ([`crate::dark_batch::dark_clearing_vector`]), and the edges must
/// move exactly the opened fills at the one clearing price.
#[allow(clippy::too_many_arguments)]
pub fn assemble_dark_fba_batch_co_receipts_with<'c, P, R>(
    edges: Vec<BatchEdge>,
    settlement: DarkFbaSettlement,
    resolve: R,
    anchor_tct_root: Digest50,
    era_idx: u8,
    native_asset: u64,
    fee: u64,
    seed_conservation: [u8; 32],
) -> Result<TurnEnvelope<P>, CoReceiptError>
where
    R: FnMut(BushelId, &Digest50) -> Result<&'c LoadedSlabCircuit, CoReceiptError>,
{
    let outcome = settlement.public.outcome;
    let price = settlement.auction.terms.price(outcome.tick).ok_or(DarkBatchError::PriceOverflow)?;
    let clearing = crate::dark_batch::dark_clearing_vector(&settlement.auction.id(), price, outcome);
    assemble_batch(
        edges,
        clearing,
        Some(Box::new(settlement)),
        None,
        resolve,
        anchor_tct_root,
        era_idx,
        native_asset,
        fee,
        seed_conservation,
    )
}

#[allow(clippy::too_many_arguments)]
fn assemble_batch<'c, P, R>(
    edges: Vec<BatchEdge>,
    clearing: Vec<u64>,
    dark_fba: Option<Box<DarkFbaSettlement>>,
    matcher_fee: Option<MatcherFeeClaim>,
    resolve: R,
    anchor_tct_root: Digest50,
    era_idx: u8,
    native_asset: u64,
    fee: u64,
    seed_conservation: [u8; 32],
) -> Result<TurnEnvelope<P>, CoReceiptError>
where
    R: FnMut(BushelId, &Digest50) -> Result<&'c LoadedSlabCircuit, CoReceiptError>,
{
    verify_batch_dark_fba(&edges, &clearing, dark_fba.as_deref())?;
    let trades = verify_batch_edges_with(&edges, &clearing, resolve)?;
    if let Some(claim) = &matcher_fee {
        verify_matcher_fee_claim(&edges, &trades, claim)?;
    }
    let legs = build_batch_conservation_legs(&trades, native_asset, fee)?;
    let (nfs, cms) = (batch_nfs(&edges), batch_cms(&edges));
    let first = &edges[0].co_receipt;
    let expiry_era = first.expiry_era;
    let conservation = prove_permuted_conservation_k4_proof(
        anchor_tct_root,
        era_idx,
        EnvelopeBucket::Large,
        &nfs,
        &cms,
        expiry_era,
        [native_asset, 0, fee],
        legs,
        first.profile,
        seed_conservation,
    )?;
    Ok(TurnEnvelope {
        nfs,
        cms,
        era_idx,
        bucket: EnvelopeBucket::Large,
        expiry_era,
        proof: TurnProof::BatchCoReceipt(Box::new(BatchCoReceipt { edges, clearing, conservation, dark_fba, matcher_fee })),
    })
}

/// [`assemble_batch_co_receipts_with`] over the pinned `BUYER_LEG_SLBC` / `SELLER_LEG_SLBC`.
#[allow(clippy::too_many_arguments)]
pub fn assemble_batch_co_receipts<P>(
    edges: Vec<BatchEdge>,
    clearing: Vec<u64>,
    anchor_tct_root: Digest50,
    era_idx: u8,
    native_asset: u64,
    fee: u64,
    seed_conservation: [u8; 32],
) -> Result<TurnEnvelope<P>, CoReceiptError> {
    assemble_batch_co_receipts_with(edges, clearing, pinned_leg_circuit, anchor_tct_root, era_idx, native_asset, fee, seed_conservation)
}

/// Resolve a leg `vk` to the pinned buyer or seller circuit.
pub fn pinned_leg_circuit(_bushel_id: BushelId, vk: &Digest50) -> Result<&'static LoadedSlabCircuit, CoReceiptError> {
    for c in [pinned_buyer_leg_circuit()?, pinned_seller_leg_circuit()?] {
        if c.digest50() == vk {
            return Ok(c);
        }
    }
    Err(CoReceiptError::LegCircuitVkMismatch { side: PortSide::Left, expected: *vk, got: [0u8; 50] })
}

/// Verify an assembled batch end to end (`batchCoReceipt_conserves_and_enforces_policies`): expiry,
/// the envelope's padded slots, the dark auction settlement if the batch carries one, every
/// edge under the one clearing vector, the matcher fee claim if the batch carries one, the conservation
/// target `[native, 0, fee]` at the era-pinned fee, legs that are exactly the batch's trades,
/// and the hiding `permuted_conservation_k4.slbc` proof bound to the envelope.
#[allow(clippy::too_many_arguments)]
pub fn verify_batch_co_receipt_with<'c, R>(
    batch: &BatchCoReceipt,
    resolve: R,
    pinned_tct_root: &Digest50,
    era_idx: u8,
    current_era: u64,
    native_asset: u64,
    expected_fee: u64,
    nfs: &[Digest50],
    cms: &[Digest50],
) -> Result<Vec<(BushelId, u64)>, CoReceiptError>
where
    R: FnMut(BushelId, &Digest50) -> Result<&'c LoadedSlabCircuit, CoReceiptError>,
{
    if let Some(exp) = batch.expiry_era() {
        if current_era > exp {
            return Err(CoReceiptError::ExpiredCoReceipt { expiry_era: exp, current_era });
        }
    }
    if batch.edges.is_empty() || nfs != batch.nfs() || cms != batch.cms() {
        return Err(CoReceiptError::ConservationMismatch("envelope slots are not the batch's padded commitments".into()));
    }
    batch.verify_dark_fba()?;
    let trades = verify_batch_edges_with(&batch.edges, &batch.clearing, resolve)?;
    batch.verify_matcher_fee(&trades)?;
    let cons = &batch.conservation;
    if &cons.anchor_tct_root != pinned_tct_root {
        return Err(CoReceiptError::ConservationMismatch("anchor_tct_root mismatch".into()));
    }
    if cons.target != [native_asset, 0, expected_fee] {
        return Err(CoReceiptError::ConservationMismatch("conservation target is not [native, 0, fee]".into()));
    }
    if cons.unsorted_legs != build_batch_conservation_legs(&trades, native_asset, expected_fee)? {
        return Err(CoReceiptError::ConservationMismatch("conservation legs do not carry the batch's trades".into()));
    }
    let first = &batch.edges[0].co_receipt;
    verify_permuted_conservation_k4_proof(
        cons,
        era_idx,
        EnvelopeBucket::Large,
        nfs,
        cms,
        first.expiry_era,
        first.profile,
    )?;
    Ok(trades)
}

/// Edges of a four-party ring for tests: party `i` pays 100 of asset `0xA55E_0001 + i` to party
/// `i + 1`, each payee filling its own membrane with the clearing vector `[100, 1, 2]`.
#[cfg(test)]
pub(crate) fn four_party_ring_edges(
    bushel_id: BushelId,
    expiry_era: Option<u64>,
    profile: BinZkProfile,
    commit: impl Fn(u8) -> Digest50,
) -> (Vec<BatchEdge>, Vec<u64>) {
    use crate::residual_membrane::{canonical_vault_caveat_spec, capture_membrane};
    use dsig_slab::blinded_port::sample_port_salt;
    let parties: [PrincipalId; 4] = [101, 202, 303, 404];
    let clearing = vec![100u64, 1, 2];
    let (tables, spec) = canonical_vault_caveat_spec();
    let mut rng = XofRng::from_seed([0x4C; 32]);
    let mut edges = Vec::with_capacity(4);
    for i in 0..4u8 {
        let asset = 0xA55E_0001 + u64::from(i);
        let payee = parties[(usize::from(i) + 1) % 4];
        let cap = capture_membrane(&tables, &spec, &[0, 0x3, 100], &[1_000 + u64::from(i), 2], [u64::from(i) + 1, 7, 8, 9])
            .expect("payee captures its membrane");
        let r_port = sample_port_salt(&mut rng);
        let tag = 4 * i;
        let co = create_co_receipt(
            parties[usize::from(i)],
            bushel_id,
            10 + u64::from(i),
            commit(tag),
            commit(tag + 1),
            75_000,
            asset,
            100,
            200,
            &r_port,
            cap.vk_residual.clone(),
            Some(cap.c_membrane),
            HolePredicate::default(),
            expiry_era,
            profile,
            [0x60 + i; 32],
        )
        .expect("payer posts its half-turn");
        let fill = fill_co_receipt(
            &co,
            payee,
            commit(tag + 2),
            commit(tag + 3),
            250_000,
            asset,
            100,
            200,
            &r_port,
            &cap,
            &clearing,
            [0x70 + i; 32],
            [0x80 + i; 32],
        )
        .expect("payee fills with the clearing vector");
        edges.push(BatchEdge { co_receipt: co, fill });
    }
    (edges, clearing)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bushel_host::{
        AnchorView, BushelHost, FloorChecker, MacKeyring, MetaState, OrderingDomain, table_digest,
    };
    use crate::residual_membrane::{canonical_vault_caveat_spec, capture_membrane};
    use dsig_slab::blinded_port::sample_port_salt;

    #[derive(Clone, Copy)]
    struct AcceptFloor;
    impl FloorChecker for AcceptFloor {
        fn check(&self, _vk: &Digest50, floor: &Digest50, cert: &[u8]) -> bool {
            cert == floor
        }
    }

    const ALICE: PrincipalId = 101;
    const BOB: PrincipalId = 202;
    const PORT_ASSET: BushelId = 0xA55E_0042;
    const NATIVE_ASSET: u64 = 1;

    fn sample_captured_membrane(hidden: [u64; 2], salt: [u64; 4]) -> CapturedMembrane {
        let (tables, spec) = canonical_vault_caveat_spec();
        capture_membrane(&tables, &spec, &[0u64, 0x3, 100], &hidden, salt).unwrap()
    }

    /// A pin with a `pre_root` is met by a run of a root-bound book from that root, and by no run of a book that does not open it, whatever its statement says.
    #[test]
    fn a_pinned_pre_root_is_one_the_book_opens() {
        use crate::defeasible_intent::{DEFEASIBLE_POLICY_SEMBOOK, PolicyFactInput};
        use crate::residual_membrane::{capture_semdsl_membrane, prove_semdsl_membrane_fill};
        use crate::sem_vm::HashSpongeKind;
        const TALLY: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/sem_vm/dag_tally.semroot");
        const SCHEMA: u64 = 7;
        let profile = BinZkProfile::Everyday80;
        let asks = |vk: &SemDslMembraneVk, root| SemBusPredicatePin {
            bus_schema: vk.bus_schema,
            required_commit48: None,
            kind: SemBusPredicateKind::SemDslBook { vk: vk.clone(), required_pre_root: root, bind_amount_to_arg0: false },
        };
        let filled = |cap: &_, args: [u64; 2]| {
            let (stmt, proof) = prove_semdsl_membrane_fill(cap, args[0], args[1], profile, [5; 32]).unwrap();
            SemBusPredicateDischarge { commit48: stmt.bus_commit48, payload: SemBusDischargePayload::SemDslBook { stmt, proof } }
        };

        // A tree of depth 16 whose leaves are all alike: the root's record in cells 0 and 1, the root node's pointer in cell 2, a node every 8 cells.
        let mut blocks = vec![[1u64; 8]];
        for d in 0..16 {
            let c = HashSpongeKind::TurboShake12.hash64(blocks[d]);
            blocks.push(core::array::from_fn(|i| c[i % 4]));
        }
        let root = HashSpongeKind::TurboShake12.hash64(blocks[16]);
        let mut arena = [&root[..], &[8], &[0; 11]].concat();
        for i in 0..=16 {
            let next = 8 * (i as u64 + 2);
            arena.extend(blocks[16 - i]);
            arena.extend([next, next, 0, 0, 0, 0, 0, 0]);
        }
        let tally = capture_semdsl_membrane(TALLY, 0, 64, SCHEMA, root, &arena, [9, 8, 7, 6]).unwrap();
        let from_root = filled(&tally, [0, 3 << 16 | 0xff]);
        from_root.verify(&asks(&tally.vk_semdsl, Some(root)), 0, profile).unwrap();
        let other = [root[0] ^ 1, root[1], root[2], root[3]];
        from_root.verify(&asks(&tally.vk_semdsl, Some(other)), 0, profile).unwrap_err();
        let mut says = from_root;
        let SemBusDischargePayload::SemDslBook { stmt, .. } = &mut says.payload else { unreachable!() };
        stmt.sem_statement.pre_root = other;
        says.verify(&asks(&tally.vk_semdsl, Some(other)), 0, profile).unwrap_err();

        // The policy's book proves under any root that the prover names.
        let facts = PolicyFactInput { base_facts: 0b1000_0011, observed_slippage_bps: 12, max_slippage_bps: 50, now_slot_low: 100 };
        let window = PolicyWindowInput { expiry_slot_low: 500, fill_amount: 100, max_fill_amount: 1_000 };
        let policy = capture_semdsl_membrane(DEFEASIBLE_POLICY_SEMBOOK, 0, 16, SCHEMA, other, &[1, 2, 3, 4], [9, 8, 7, 6]).unwrap();
        let named = filled(&policy, [facts.pack(), window.pack()]);
        named.verify(&asks(&policy.vk_semdsl, None), 0, profile).unwrap();
        let e = named.verify(&asks(&policy.vk_semdsl, Some(other)), 0, profile).unwrap_err();
        assert!(format!("{e:?}").contains("does not open"), "{e:?}");
    }

    /// A `PqTlsnFact` pin names a server and pins roots. The `zktls-oracle-price` receipt's fact
    /// (`api.oracle.example`) discharges a pin of that name under its own root, and not under the
    /// `otc-quote` fixture's root, for `otc.test`, or with the other receipt's chain.
    #[test]
    fn a_pqtlsn_fact_discharges_a_pin_naming_its_server_under_its_roots() {
        use panzk_zktls::pqtlsn_receipt::verify_receipt;
        const PRICE: &[u8] = include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm",
            "/../panzk-zktls/tests/fixtures/pqtlsn/zktls-oracle-price.pqtlsn"
        ));
        const PRICE_PINS: &str = include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm",
            "/../panzk-zktls/tests/fixtures/pqtlsn/zktls-oracle-price.pins.hex"
        ));
        const PRICE_ROOT: &[u8] = include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm",
            "/../panzk-zktls/tests/fixtures/pqtlsn/zktls-oracle-price.root.der"
        ));
        const OTC: &[u8] = include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm",
            "/../panzk-zktls/tests/fixtures/pqtlsn/otc-quote.pqtlsn"
        ));
        const OTC_PINS: &str = include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm",
            "/../panzk-zktls/tests/fixtures/pqtlsn/otc-quote.pins.hex"
        ));
        const OTC_ROOT: &[u8] = include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm",
            "/../panzk-zktls/tests/fixtures/pqtlsn/otc-quote.root.der"
        ));
        const SCHEMA: u64 = 0x5051_544C_534E;
        let pins = |hex: &str| -> Vec<[u8; 32]> {
            hex.lines()
                .map(str::trim)
                .filter(|l| !l.is_empty())
                .map(|l| core::array::from_fn(|i| u8::from_str_radix(&l[2 * i..2 * i + 2], 16).unwrap()))
                .collect()
        };
        let price = verify_receipt(PRICE, &pins(PRICE_PINS)).unwrap();
        let fact = NotarizedFact::of(&price);
        let at = price.statement.core.time_unix;
        let pin = |name: &[u8], roots: &[&[u8]]| SemBusPredicatePin {
            bus_schema: SCHEMA,
            required_commit48: None,
            kind: SemBusPredicateKind::PqTlsnFact {
                seat_pins: pins(PRICE_PINS),
                server_name: name.to_vec(),
                trust_anchors: roots.iter().map(|r| r.to_vec()).collect(),
                expected_template: Some(price.statement.core.template),
                min_timestamp: at - 300,
                max_timestamp: at + 300,
            },
        };
        let discharge = |fact: NotarizedFact| SemBusPredicateDischarge {
            commit48: pqtlsn_statement_commit48(SCHEMA, &price.statement_bytes),
            payload: SemBusDischargePayload::PqTlsnFact(Box::new(fact)),
        };
        let ok = |d: &SemBusPredicateDischarge, p: &SemBusPredicatePin| d.verify(p, 0, BinZkProfile::Everyday80).is_ok();
        let honest = discharge(fact.clone());
        let named = pin(b"api.oracle.example", &[PRICE_ROOT]);
        assert!(ok(&honest, &named));
        assert!(ok(&honest, &pin(b"API.Oracle.example", &[OTC_ROOT, PRICE_ROOT])));
        assert_eq!(SemBusPredicateDischarge::from_wire_bytes(&honest.to_wire_bytes()).unwrap(), honest);
        assert_eq!(SemBusPredicatePin::from_wire_bytes(&named.to_wire_bytes()).unwrap(), named);

        assert!(!ok(&honest, &pin(b"api.oracle.example", &[OTC_ROOT])));
        assert!(!ok(&honest, &pin(b"otc.test", &[PRICE_ROOT])));
        let otc = NotarizedFact::of(&verify_receipt(OTC, &pins(OTC_PINS)).unwrap());
        let other_chain = discharge(NotarizedFact { certificate_chain: otc.certificate_chain, ..fact.clone() });
        assert!(!ok(&other_chain, &pin(b"api.oracle.example", &[OTC_ROOT, PRICE_ROOT])));
        let one_seat = discharge(NotarizedFact { signatures: fact.signatures[..1].to_vec(), ..fact });
        assert!(!ok(&one_seat, &named));
    }

    #[test]
    fn two_party_blind_co_receipt_assembly_succeeds_and_bushel_host_accepts() {
        let profile = BinZkProfile::Everyday80;
        let mut rng = XofRng::from_seed([0x42; 32]);
        let r_port = sample_port_salt(&mut rng);

        // Party B captures her vault caveat membrane (`balance = 1000`, `tier = 2` -> `mult = 3`).
        // Notice: `vk_residual` leaks ZERO bits about Party B's hidden balance or tier!
        let cap_b = sample_captured_membrane([1_000, 2], [11, 22, 33, 44]);
        let pub_vk = cap_b.vk_residual.clone();
        let pub_c_membrane = cap_b.c_membrane;

        // Shared blinded trade parameters: `asset = 0xA55E_0042`, `amount = 100`, `price = 4200`.
        // Party A holds ONLY `init_bal_a = 90_000` (never shared with Party B!).
        let pre_a = digest50(b"alice.pre", &[&[1]]);
        let post_a = digest50(b"alice.post", &[&[2]]);
        let co = create_co_receipt(
            ALICE,
            7,
            1,
            pre_a,
            post_a,
            90_000,
            PORT_ASSET,
            100,
            4200,
            &r_port,
            pub_vk,
            Some(pub_c_membrane),
            HolePredicate {
                require_accept_word: 1,
                max_secondary_output: Some(500),
                port_amount_hole_idx: Some(0),
            },
            Some(5), // mortal co-receipt expiring at era 5!
            profile,
            [0x11; 32],
        )
        .expect("Party A creates CoReceipt without Party B's witness");

        // Party B holds ONLY `init_bal_b = 500_000` and her hidden membrane state (never sees `init_bal_a`!).
        // Hole fill `[100, 1, 2]` -> `debit = 100 * 3 + 25 = 325 < 1000 - 50 = 950` -> `outputs = [1, 325]`.
        let pre_b = digest50(b"bob.pre", &[&[3]]);
        let post_b = digest50(b"bob.post", &[&[4]]);
        let fill = fill_co_receipt(
            &co,
            BOB,
            pre_b,
            post_b,
            500_000,
            PORT_ASSET,
            100,
            4200,
            &r_port,
            &cap_b,
            &[100, 1, 2],
            [0x22; 32],
            [0x33; 32],
        )
        .expect("Party B fills CoReceipt without Party A's witness");
        assert_eq!(fill.fill_stmt.outputs, vec![1, 325]);

        // Public stateless assembler (holding ZERO private witnesses!) builds the TurnEnvelope.
        let anchor = [0xAA; 50];
        let env: TurnEnvelope = assemble_co_receipt_turn(
            co,
            fill,
            anchor,
            1,
            NATIVE_ASSET,
            10,
            50,
            [0x44; 32],
        )
        .expect("public assembler verifies and packages CoReceipt turn");

        assert!(env.well_shaped());
        assert_eq!(env.expiry_era, Some(5));
        let TurnProof::CoReceipt(assembled) = &env.proof else {
            panic!("expected TurnProof::CoReceipt");
        };
        let (asset, amt) = verify_assembled_co_receipt(
            assembled,
            &anchor,
            1,
            1,
            NATIVE_ASSET,
            10,
            &env.nfs,
            &env.cms,
        )
        .expect("assembled 2-party CoReceipt verifies end-to-end");
        assert_eq!((asset, amt), (PORT_ASSET, 100));

        // BushelHost accepts and journals the assembled CoReceipt!
        let meta = MetaState {
            vk: table_digest(&[]),
            floor_spec: [0u8; 50],
            controller: ALICE,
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
            MacKeyring::new(),
            AcceptFloor,
            meta,
            AnchorView { root_era: 1, now_era: 1 },
        );
        // A host verifies at its own profile, `Standard128` unless built otherwise.
        assert!(host.accept_co_receipt(assembled).is_err(), "an Everyday80 co-receipt at a Standard128 host");
        assert!(host.log().is_empty());
        let mut host = host.with_zk_profile(profile);
        let sub = host
            .accept_co_receipt(assembled)
            .expect("BushelHost accepts verified 2-party CoReceipt");
        let acc = sub.accepted().expect("CoReceipt accepted into BushelHost journal");
        assert_eq!(acc.nullifier, pre_a);
        assert_eq!(acc.next_commit, post_a);
        assert!(acc.deltas.is_empty(), "balanced 2-party MixedJoint nets to 0 deltas");
        assert!(host.verify_log());

        // Advancing BushelHost beyond expiry era 5 rejects re-submitting the expired CoReceipt!
        host.set_anchor(AnchorView { root_era: 6, now_era: 6 });
        assert!(host.accept_co_receipt(assembled).is_err());
    }

    #[test]
    fn co_receipt_rejects_mismatched_delta_wrong_hole_predicate_and_tampered_port() {
        let profile = BinZkProfile::Everyday80;
        let mut rng = XofRng::from_seed([0x77; 32]);
        let r_port = sample_port_salt(&mut rng);
        let cap_b = sample_captured_membrane([1_000, 2], [5, 6, 7, 8]);

        let pre_a = digest50(b"a.pre", &[&[1]]);
        let post_a = digest50(b"a.post", &[&[2]]);
        let pre_b = digest50(b"b.pre", &[&[3]]);
        let post_b = digest50(b"b.post", &[&[4]]);

        let co = create_co_receipt(
            ALICE,
            7,
            2,
            pre_a,
            post_a,
            80_000,
            PORT_ASSET,
            100,
            200,
            &r_port,
            cap_b.vk_residual.clone(),
            Some(cap_b.c_membrane),
            HolePredicate {
                require_accept_word: 1,
                max_secondary_output: Some(400),
                port_amount_hole_idx: Some(0),
            },
            None,
            profile,
            [0x51; 32],
        )
        .unwrap();

        let good_fill = fill_co_receipt(
            &co,
            BOB,
            pre_b,
            post_b,
            10_000,
            PORT_ASSET,
            100,
            200,
            &r_port,
            &cap_b,
            &[100, 1, 2],
            [0x52; 32],
            [0x53; 32],
        )
        .unwrap();
        verify_co_receipt_pair(&co, &good_fill).expect("honest baseline passes");

        // 1. Mismatched delta (`+99` instead of `+100`) MUST be rejected!
        let mut bad_delta_fill = good_fill.clone();
        bad_delta_fill.delta_b = vec![AssetDelta { asset: PORT_ASSET, delta: 99 }];
        assert_eq!(
            verify_co_receipt_pair(&co, &bad_delta_fill),
            Err(CoReceiptError::UnbalancedDeltas)
        );

        // 2. Wrong hole predicate:
        //    (a) Membrane evaluates `ok == 0` (vault balance 200 < debit 325) -> MUST fail!
        let poor_cap_b = sample_captured_membrane([200, 2], [5, 6, 7, 8]);
        let co_unpinned = create_co_receipt(
            ALICE,
            7,
            2,
            pre_a,
            post_a,
            80_000,
            PORT_ASSET,
            100,
            200,
            &r_port,
            poor_cap_b.vk_residual.clone(),
            None,
            HolePredicate::default(),
            None,
            profile,
            [0x54; 32],
        )
        .unwrap();
        let err_pred = fill_co_receipt(
            &co_unpinned,
            BOB,
            pre_b,
            post_b,
            10_000,
            PORT_ASSET,
            100,
            200,
            &r_port,
            &poor_cap_b,
            &[100, 1, 2],
            [0x55; 32],
            [0x56; 32],
        );
        assert!(matches!(err_pred, Err(CoReceiptError::HolePredicateRejected(_))));

        //    (b) Even if Party B submits a valid membrane proof with `ok == 0` directly to the
        //        verifier, `verify_co_receipt_pair` MUST reject it!
        let (bad_stmt, bad_proof) = prove_membrane_fill(
            &poor_cap_b,
            &[100, 1, 2],
            profile,
            [0x57; 32],
        )
        .unwrap();
        assert_eq!(bad_stmt.outputs[0], 0);
        let mut forged_pred_fill = good_fill.clone();
        forged_pred_fill.fill_stmt = bad_stmt;
        forged_pred_fill.fill_proof = bad_proof;
        assert!(matches!(
            verify_co_receipt_pair(&co_unpinned, &forged_pred_fill),
            Err(CoReceiptError::HolePredicateRejected(_))
        ));

        //    (c) Wrong `c_membrane` against pinned `required_c_membrane` MUST fail!
        assert_eq!(
            verify_co_receipt_pair(&co, &forged_pred_fill),
            Err(CoReceiptError::MembraneCommitmentMismatch)
        );

        // 3. Tampered port commitment (`C_port` flipped by 1 bit in the 50th byte) MUST fail!
        let mut tampered_port_co = co.clone();
        tampered_port_co.port_ticket.anchor[49] ^= 0x01;
        assert!(matches!(
            verify_co_receipt_pair(&tampered_port_co, &good_fill),
            Err(CoReceiptError::BlindedPort(_))
        ));

        // 4. Splicing Party B's proof from a DIFFERENT port value (`amount = 101`) MUST fail!
        let r_port2 = sample_port_salt(&mut rng);
        let co_other = create_co_receipt(
            ALICE,
            7,
            2,
            pre_a,
            post_a,
            80_000,
            PORT_ASSET,
            101,
            200,
            &r_port2,
            cap_b.vk_residual.clone(),
            Some(cap_b.c_membrane),
            HolePredicate::default(),
            None,
            profile,
            [0x58; 32],
        )
        .unwrap();
        let fill_other = fill_co_receipt(
            &co_other,
            BOB,
            pre_b,
            post_b,
            10_000,
            PORT_ASSET,
            101,
            200,
            &r_port2,
            &cap_b,
            &[101, 1, 2],
            [0x59; 32],
            [0x5A; 32],
        )
        .unwrap();
        assert!(verify_co_receipt_pair(&co, &fill_other).is_err());
    }

    #[test]
    fn co_receipt_with_cap_handoff_atomically_settles_and_introduces_slot_and_rejects_tamper() {
        use crate::bushel_host::{
            AuthFailure, CallAuthority, CallEvidence, CapTable, CapTurn, GrantScope, HostOp,
            LogEntry, META_BUSHEL_ID, Refusal, SignedCall, TAB_SETTLE_BIT, TabOp, TabParams,
            cap_turn_message, host_bound_message, DEFAULT_LOCAL_HOST_ID,
        };

        const ADMIN: PrincipalId = 10;
        const CAROL: PrincipalId = 303;
        const DAVE: PrincipalId = 404;
        const TAB_BUSHEL: BushelId = 7;

        let mut k = MacKeyring::new();
        for p in [ADMIN, ALICE, BOB, CAROL, DAVE] {
            k.enroll(p, [p as u8; 32]);
        }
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
        let sign = |caller: PrincipalId, target: (BushelId, InstanceId), seq: u64, op: HostOp| {
            let mut c = SignedCall {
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
            c.tag = k.tag(caller, &host_bound_message(&DEFAULT_LOCAL_HOST_ID, &c.message())).unwrap();
            c
        };

        let mut host = BushelHost::new(
            k.clone(),
            AcceptFloor,
            meta.clone(),
            AnchorView { root_era: 1, now_era: 1 },
        )
        .with_zk_profile(BinZkProfile::Everyday80);
        let reg = sign(
            ADMIN,
            (META_BUSHEL_ID, TAB_BUSHEL),
            0,
            HostOp::Register { genesis: meta, cert: vec![3u8; 50] },
        );
        assert!(host.register_bushel(&reg).unwrap().accepted().is_some());
        let params = TabParams {
            asset: TAB_BUSHEL,
            budget: 1_000,
            grace: 10,
            expiry: 100,
            payer: BOB,
            payee: CAROL,
        };
        let open = sign(BOB, (TAB_BUSHEL, 1), 0, HostOp::OpenTab(params));
        assert!(host.submit(&open).unwrap().accepted().is_some());

        let alice_bob_grant = AuthGrant {
            root: BOB,
            holder: ALICE,
            scope: GrantScope::Object(TAB_BUSHEL, dregg_authmesh::ObjectName::index(1)),
            ops_mask: 1 << TAB_SETTLE_BIT,
            offset: 0,
            cap: 500,
            expiry_era: u64::MAX,
            caveats: Vec::new(),
        };
        let alice_carol_ptr = AuthGrant {
            root: CAROL,
            holder: ALICE,
            scope: GrantScope::Any,
            ops_mask: 0,
            offset: 0,
            cap: 0,
            expiry_era: u64::MAX,
            caveats: Vec::new(),
        };
        let genesis =
            CapTable::genesis(&[(ALICE, 0, alice_bob_grant), (ALICE, 1, alice_carol_ptr)]).unwrap();
        assert!(host.install_cap_genesis(genesis));
        assert!(!host.caps().edge(CAROL, BOB));

        // Party A (ALICE) builds an attenuated CapHandoff introducing CAROL to `[0, 100)` of BOB's escrow.
        let child = AuthGrant {
            root: BOB,
            holder: CAROL,
            scope: GrantScope::Object(TAB_BUSHEL, dregg_authmesh::ObjectName::index(1)),
            ops_mask: 1 << TAB_SETTLE_BIT,
            offset: 0,
            cap: 100,
            expiry_era: u64::MAX,
            caveats: Vec::new(),
        };
        let cap_seq = host.cap_turn_seq(ALICE);
        let handoff_turn = CapTurn::Delegate {
            cap_slot: 0,
            via_slot: 1,
            child: child.clone(),
            dst_slot: 0,
        };
        let handoff = CapHandoff {
            cap_slot: 0,
            via_slot: 1,
            child,
            dst_slot: 0,
            cap_turn_seq: cap_seq,
            cap_turn_tag: k.tag(ALICE, &host_bound_message(&DEFAULT_LOCAL_HOST_ID, &cap_turn_message(ALICE, cap_seq, &handoff_turn))).unwrap(),
        };

        let profile = BinZkProfile::Everyday80;
        let mut rng = XofRng::from_seed([0x88; 32]);
        let r_port = sample_port_salt(&mut rng);
        let cap_carol = sample_captured_membrane([1_000, 2], [1, 3, 5, 7]);
        let pre_a = digest50(b"handoff.alice.pre", &[&[1]]);
        let post_a = digest50(b"handoff.alice.post", &[&[2]]);
        let pre_b = digest50(b"handoff.carol.pre", &[&[3]]);
        let post_b = digest50(b"handoff.carol.post", &[&[4]]);

        let co = create_co_receipt_with_handoff(
            ALICE,
            TAB_BUSHEL,
            1,
            pre_a,
            post_a,
            90_000,
            PORT_ASSET,
            100,
            4200,
            &r_port,
            cap_carol.vk_residual.clone(),
            Some(cap_carol.c_membrane),
            HolePredicate::default(),
            Some(10),
            Some(handoff),
            profile,
            [0x61; 32],
        )
        .expect("Party A creates CoReceipt bound to CapHandoff");

        // Wrong counterparty (DAVE) cannot fill a CapHandoff addressed to CAROL!
        let wrong_recipient = fill_co_receipt(
            &co,
            DAVE,
            pre_b,
            post_b,
            500_000,
            PORT_ASSET,
            100,
            4200,
            &r_port,
            &cap_carol,
            &[100, 1, 2],
            [0x62; 32],
            [0x63; 32],
        );
        assert!(matches!(wrong_recipient, Err(CoReceiptError::CapHandoffMismatch(_))));

        // Party B (CAROL) fills the CoReceipt, deriving the exact same handoff-salted port commitment.
        let fill = fill_co_receipt(
            &co,
            CAROL,
            pre_b,
            post_b,
            500_000,
            PORT_ASSET,
            100,
            4200,
            &r_port,
            &cap_carol,
            &[100, 1, 2],
            [0x64; 32],
            [0x65; 32],
        )
        .expect("CAROL fills CoReceipt with CapHandoff");

        // Tampering the CapHandoff cap (100 -> 200) or stripping it MUST fail blinded-port verification!
        let mut tampered_cap = co.clone();
        tampered_cap.cap_handoff.as_mut().unwrap().child.cap = 200;
        assert!(verify_co_receipt_pair(&tampered_cap, &fill).is_err());

        let mut stripped = co.clone();
        stripped.cap_handoff = None;
        assert!(verify_co_receipt_pair(&stripped, &fill).is_err());

        let anchor = [0xBB; 50];
        let env: TurnEnvelope = assemble_co_receipt_turn(
            co,
            fill,
            anchor,
            1,
            NATIVE_ASSET,
            10,
            50,
            [0x66; 32],
        )
        .expect("stateless assembler packages CoReceipt+CapHandoff");
        let TurnProof::CoReceipt(assembled) = &env.proof else {
            panic!("expected TurnProof::CoReceipt");
        };

        // Atomicity check: if CAROL's dst_slot 0 is already occupied, NOTHING is applied or journaled.
        let mut busy_host = host.clone();
        let mint_seq = busy_host.cap_turn_seq(CAROL);
        let mint_turn = CapTurn::Mint { slot: 0 };
        let mint_tag = k.tag(CAROL, &host_bound_message(&DEFAULT_LOCAL_HOST_ID, &cap_turn_message(CAROL, mint_seq, &mint_turn))).unwrap();
        busy_host.cap_turn(CAROL, mint_seq, &mint_turn, &mint_tag).unwrap();
        let log_len_before = busy_host.log().len();
        assert!(busy_host.accept_co_receipt(assembled).is_err());
        assert_eq!(busy_host.log().len(), log_len_before);
        assert!(!busy_host.caps().edge(CAROL, BOB));

        // On the honest host, accept_co_receipt atomically executes CapTurn::Delegate AND journals both!
        let log_before = host.log().len();
        let sub = host
            .accept_co_receipt(assembled)
            .expect("BushelHost atomically accepts CoReceipt + CapHandoff");
        assert!(sub.accepted().is_some());
        assert_eq!(host.log().len(), log_before + 2);
        assert!(matches!(host.log()[log_before], LogEntry::CapTurn(_)));
        assert!(matches!(host.log()[log_before + 1], LogEntry::Accepted(_)));
        assert!(host.verify_log());
        assert!(host.caps().edge(CAROL, BOB));

        // Replaying the same assembled CoReceipt fails because ALICE's cap_turn_seq was consumed.
        assert!(host.accept_co_receipt(assembled).is_err());

        // CAROL immediately invokes BOB's escrow via slot 0 within `[0, 100)`, and is refused at 150!
        let slot_call = |host: &BushelHost<MacKeyring, AcceptFloor>, tick: u64| {
            let seq = host.tab_seq(TAB_BUSHEL, 1).unwrap();
            let mut c = SignedCall {
                caller: CAROL,
                root: BOB,
                authority: CallAuthority::Slot(0),
                evidence: CallEvidence::default(),
                bushel_id: TAB_BUSHEL,
                instance_id: 1,
                seq,
                op: HostOp::Tab(TabOp::Settle { tick }),
                tag: Vec::new(),
            };
            c.tag = k.tag(CAROL, &host_bound_message(&DEFAULT_LOCAL_HOST_ID, &c.message())).unwrap();
            c
        };
        assert!(host.submit(&slot_call(&host, 60)).unwrap().accepted().is_some());
        assert_eq!(host.tab(TAB_BUSHEL, 1).unwrap().settled, 60);
        assert!(matches!(
            host.submit(&slot_call(&host, 150)).unwrap().refusal(),
            Some(Refusal::Tab(_))
        ));

        // ALICE revokes slot 0 -> CAROL's introduced slot is emptied and logged in the audit chain!
        let rev_seq = host.cap_turn_seq(ALICE);
        let rev_turn = CapTurn::Revoke { slot: 0 };
        let rev_tag = k.tag(ALICE, &host_bound_message(&DEFAULT_LOCAL_HOST_ID, &cap_turn_message(ALICE, rev_seq, &rev_turn))).unwrap();
        let rev_sub = host.cap_turn_logged(ALICE, rev_seq, &rev_turn, &rev_tag).unwrap();
        assert_eq!(rev_sub.cap_turn().unwrap().revoked_count, 1);
        assert_eq!(
            host.submit(&slot_call(&host, 80)).unwrap().refusal(),
            Some(Refusal::Auth(AuthFailure::NoCapability))
        );
        assert!(host.verify_log());
    }

    #[test]
    fn parametric_meta_bushel_vk_co_receipt_legs_accept_registered_and_reject_unregistered_vk() {
        use crate::bushel_host::{
            CallAuthority, CallEvidence, HostOp, META_BUSHEL_ID, MethodEntry, SignedCall,
            host_bound_message, DEFAULT_LOCAL_HOST_ID,
        };

        const ADMIN: PrincipalId = 10;
        const CUSTOM_BUSHEL: BushelId = 42;
        let profile = BinZkProfile::Everyday80;

        let mut k = MacKeyring::new();
        k.enroll(ADMIN, [ADMIN as u8; 32]);

        // Load BUYER_LEG_SLBC as a registered MetaBushel method vk; intentionally omit SELLER_LEG_SLBC
        // from CUSTOM_BUSHEL's method_table to prove enforcement is truly MetaState-driven!
        let custom_leg = LoadedSlabCircuit::from_slbc_bytes(BUYER_LEG_SLBC).unwrap();
        let custom_vk = *custom_leg.digest50();
        let method_table = vec![MethodEntry {
            selector: 1,
            circuit: custom_vk,
            confluent: false,
            reads_era: false,
        }];
        let custom_meta = MetaState {
            vk: table_digest(&method_table),
            floor_spec: [5u8; 50],
            controller: ADMIN,
            default_domain: Some(OrderingDomain::LocalPeer),
            min_conservation_grade: crate::bushel_host::CertGrade::ImmediateZk,
            transfer_hook: None,
            method_table,
            layout: [2u8; 50],
            layout_epoch: 0,
            ratchet_min_drop: None,
            current_measure: 0,
        };
        let root_meta = MetaState {
            vk: table_digest(&[]),
            floor_spec: [5u8; 50],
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
            root_meta,
            AnchorView { root_era: 1, now_era: 1 },
        )
        .with_zk_profile(profile);
        let mut reg = SignedCall {
            caller: ADMIN,
            root: ADMIN,
            authority: CallAuthority::Chain(Vec::new()),
            evidence: CallEvidence::default(),
            bushel_id: META_BUSHEL_ID,
            instance_id: CUSTOM_BUSHEL,
            seq: 0,
            op: HostOp::Register { genesis: custom_meta, cert: vec![5u8; 50] },
            tag: Vec::new(),
        };
        reg.tag = k.tag(ADMIN, &host_bound_message(&DEFAULT_LOCAL_HOST_ID, &reg.message())).unwrap();
        assert!(host.register_bushel(&reg).unwrap().accepted().is_some());
        assert_eq!(host.register_method_circuit(custom_leg.clone()), custom_vk);

        let mut rng = XofRng::from_seed([0xA5; 32]);
        let r_port = sample_port_salt(&mut rng);
        let cap_b = sample_captured_membrane([1_000, 2], [9, 8, 7, 6]);
        let pre_a = digest50(b"param.alice.pre", &[&[1]]);
        let post_a = digest50(b"param.alice.post", &[&[2]]);
        let pre_b = digest50(b"param.bob.pre", &[&[3]]);
        let post_b = digest50(b"param.bob.post", &[&[4]]);
        let y_port = [PORT_ASSET, 100, 4200];
        let wit_a = [
            90_000,
            90_000 - 100,
            BUYER_SPEND_CAP - 100,
            PORT_ASSET,
            100,
            4200,
            BUYER_SPEND_CAP,
        ];
        // Both Party A (Left) AND Party B (Right) run `custom_leg` (`BUYER_LEG_SLBC`), which
        // would unconditionally fail under hardcoded BUYER/SELLER legs!
        let wit_b = [
            70_000,
            70_000 - 100,
            BUYER_SPEND_CAP - 100,
            PORT_ASSET,
            100,
            4200,
            BUYER_SPEND_CAP,
        ];

        let co = create_co_receipt_parametric(
            ALICE,
            CUSTOM_BUSHEL,
            1,
            pre_a,
            post_a,
            vec![AssetDelta { asset: PORT_ASSET, delta: 0u64.wrapping_sub(100) }],
            &custom_leg,
            &BUYER_PORT_WORDS,
            &wit_a,
            &[],
            &y_port,
            &r_port,
            cap_b.vk_residual.clone(),
            Some(cap_b.c_membrane),
            HolePredicate::default(),
            Some(16),
            None,
            profile,
            [0xA1; 32],
        )
        .expect("Party A proves custom MetaBushel leg vk");

        let fill = fill_co_receipt_parametric(
            &co,
            BOB,
            pre_b,
            post_b,
            &custom_leg,
            &BUYER_PORT_WORDS,
            &wit_b,
            &[],
            &y_port,
            &r_port,
            &cap_b,
            &[100, 1, 2],
            [0xA2; 32],
            [0xA3; 32],
        )
        .expect("Party B proves custom MetaBushel leg vk on PortSide::Right");

        // Hardcoded default pair rejects because leg B is NOT SELLER_LEG_SLBC!
        assert!(matches!(
            verify_co_receipt_pair(&co, &fill),
            Err(CoReceiptError::LegCircuitVkMismatch { side: PortSide::Right, .. })
        ));

        let anchor = [0xCC; 50];
        let env: TurnEnvelope = assemble_co_receipt_turn_with_circuits(
            co.clone(),
            fill,
            &custom_leg,
            &custom_leg,
            anchor,
            1,
            NATIVE_ASSET,
            10,
            50,
            [0xA4; 32],
        )
        .expect("parametric assembler succeeds with registered custom_leg vk");
        let TurnProof::CoReceipt(assembled) = &env.proof else {
            panic!("expected TurnProof::CoReceipt");
        };
        assert!(
            host.accept_co_receipt(assembled).unwrap().accepted().is_some(),
            "BushelHost must accept MetaBushel-registered custom leg vk"
        );
        assert!(host.verify_log());

        // Negative tooth: filling the SAME CoReceipt with unregistered `SELLER_LEG_SLBC` vk is
        // rejected by `BushelHost::accept_co_receipt` because CUSTOM_BUSHEL's method_table does
        // not register SELLER_LEG_SLBC!
        let unreg_fill = fill_co_receipt(
            &co,
            BOB,
            digest50(b"param.bob.pre2", &[&[5]]),
            digest50(b"param.bob.post2", &[&[6]]),
            500_000,
            PORT_ASSET,
            100,
            4200,
            &r_port,
            &cap_b,
            &[100, 1, 2],
            [0xA6; 32],
            [0xA7; 32],
        )
        .unwrap();
        let seller_leg = pinned_seller_leg_circuit().unwrap();
        let unreg_env: TurnEnvelope = assemble_co_receipt_turn_with_circuits(
            co,
            unreg_fill,
            &custom_leg,
            seller_leg,
            anchor,
            1,
            NATIVE_ASSET,
            10,
            50,
            [0xA8; 32],
        )
        .unwrap();
        let TurnProof::CoReceipt(unreg_assembled) = &unreg_env.proof else {
            panic!("expected TurnProof::CoReceipt");
        };
        assert!(
            host.accept_co_receipt(unreg_assembled).is_err(),
            "BushelHost must reject leg vk absent from bushel MetaState.method_table"
        );
    }

    #[test]
    fn four_party_multi_asset_ring_clears_in_one_batch_and_bushel_host_accepts() {
        let profile = BinZkProfile::Everyday80;
        let native = 0xA55E_0001u64;
        let fee = 10;
        let anchor = [0xAB; 50];
        let (edges, clearing) = four_party_ring_edges(7, None, profile, |t| digest50(b"ring.commit", &[&[t]]));

        // Refused before any proving: a clearing vector some membrane was not filled with, an
        // input spent twice, more than eight half-turns, a fee with no native edge to burn it.
        assert!(matches!(
            verify_batch_edges_with(&edges, &[100, 1, 3], pinned_leg_circuit),
            Err(CoReceiptError::HolePredicateRejected(_))
        ));
        let doubled = vec![edges[0].clone(), edges[0].clone()];
        assert!(matches!(
            verify_batch_edges_with(&doubled, &clearing, pinned_leg_circuit),
            Err(CoReceiptError::ConservationMismatch(_))
        ));
        let five: Vec<BatchEdge> = edges.iter().cloned().chain([edges[0].clone()]).collect();
        assert!(verify_batch_edges_with(&five, &clearing, pinned_leg_circuit).is_err());
        assert!(build_batch_conservation_legs(&[(0xA55E_0002, 100)], native, fee).is_err());

        // The untrusted matcher holds only the public edges and the clearing vector.
        let env: TurnEnvelope = assemble_batch_co_receipts(edges.clone(), clearing.clone(), anchor, 1, native, fee, [0x55; 32])
            .expect("matcher assembles the ring");
        assert!(env.well_shaped());
        assert_eq!((env.bucket, env.nfs.len(), env.cms.len()), (EnvelopeBucket::Large, 8, 8));
        let TurnProof::BatchCoReceipt(batch) = &env.proof else {
            panic!("expected TurnProof::BatchCoReceipt");
        };
        assert_eq!(batch.half_turns(), 8);
        let trades = verify_batch_co_receipt_with(batch, pinned_leg_circuit, &anchor, 1, 0, native, fee, &env.nfs, &env.cms)
            .expect("four-party batch verifies end to end");
        assert_eq!(trades, (0..4).map(|i| (0xA55E_0001 + i, 100)).collect::<Vec<_>>());
        // The native edge burns the fee: 110 in, 100 out.
        assert_eq!(batch.conservation.unsorted_legs[0], PermutedRawLeg { asset: native, amount: 110, is_output: false });

        // Another fee, another anchor or a short envelope is refused.
        assert!(verify_batch_co_receipt_with(batch, pinned_leg_circuit, &anchor, 1, 0, native, fee + 1, &env.nfs, &env.cms).is_err());
        assert!(verify_batch_co_receipt_with(batch, pinned_leg_circuit, &[0; 50], 1, 0, native, fee, &env.nfs, &env.cms).is_err());
        assert!(verify_batch_co_receipt_with(batch, pinned_leg_circuit, &anchor, 1, 0, native, fee, &env.nfs[..7], &env.cms).is_err());
        // Dropping an edge breaks the ring: the conservation proof no longer covers the batch.
        let mut broken = (**batch).clone();
        broken.edges.pop();
        assert!(verify_batch_co_receipt_with(&broken, pinned_leg_circuit, &anchor, 1, 0, native, fee, &broken.nfs(), &broken.cms()).is_err());

        // BushelHost journals every edge of the batch, all or nothing.
        let meta = MetaState {
            vk: table_digest(&[]),
            floor_spec: [0u8; 50],
            controller: ALICE,
            default_domain: Some(OrderingDomain::LocalPeer),
            min_conservation_grade: crate::bushel_host::CertGrade::ImmediateZk,
            transfer_hook: None,
            method_table: Vec::new(),
            layout: [1u8; 50],
            layout_epoch: 0,
            ratchet_min_drop: None,
            current_measure: 0,
        };
        let mut host = BushelHost::new(MacKeyring::new(), AcceptFloor, meta, AnchorView { root_era: 0, now_era: 0 });
        let before = host.log().len();
        assert!(host.accept_batch_co_receipt(batch).is_err(), "an Everyday80 batch at a Standard128 host");
        assert_eq!(host.log().len(), before);
        let mut host = host.with_zk_profile(profile);
        // Tooth H-1: `broken` dropped 1 edge without updating `batch.conservation` — MUST be rejected!
        assert!(host.accept_batch_co_receipt(&broken).is_err(), "H-1: mismatched batch conservation proof must be refused");
        assert_eq!(host.log().len(), before);
        let mut tampered = (**batch).clone();
        tampered.clearing = vec![100, 1, 3];
        assert!(host.accept_batch_co_receipt(&tampered).is_err());
        assert_eq!(host.log().len(), before);
        host.accept_batch_co_receipt(batch).expect("BushelHost accepts the ring");
        assert_eq!(host.log().len(), before + 4);
        // Tooth H-2: Replaying a non-dark BatchCoReceipt MUST be rejected!
        assert!(host.accept_batch_co_receipt(batch).is_err(), "H-2: replayed non-dark batch co-receipt must be refused");
        assert_eq!(host.log().len(), before + 4);
        assert!(host.verify_log());

        // A one-edge batch has the same silhouette: eight slots of a large envelope.
        let single: TurnEnvelope = assemble_batch_co_receipts(vec![edges[1].clone()], clearing, anchor, 1, native, 0, [0x56; 32])
            .expect("a two-half-turn batch assembles");
        assert_eq!((single.bucket, single.nfs.len(), single.cms.len()), (EnvelopeBucket::Large, 8, 8));
    }

    #[test]
    fn matcher_fee_edge_pays_exactly_what_its_maker_posted() {
        let profile = BinZkProfile::Everyday80;
        let native = 0xA55E_0001u64;
        let anchor = [0xAB; 50];
        let (ring, clearing) = four_party_ring_edges(7, None, profile, |t| digest50(b"fee.commit", &[&[t]]));
        // Edge 0: 101 pays 202. Edge 1: 202 pays 303. Party 303 takes part in nothing else, so
        // edge 1 is a fee edge with 303 as the matcher.
        let edges = vec![ring[0].clone(), ring[1].clone()];
        let trades = verify_batch_edges_with(&edges, &clearing, pinned_leg_circuit).expect("the two edges verify");
        let claim = MatcherFeeClaim::from_edge(&edges[1]).expect("edge 1 has a single debit");
        assert_eq!((claim.asset, claim.amount), (0xA55E_0002, 100));
        assert_eq!(claim.recipient_cm, edges[1].fill.post_commit_b);
        assert_eq!(verify_matcher_fee_claim(&edges, &trades, &claim), Ok(1));

        // One unit more than the maker posted, another asset, a commitment outside the batch, no fee.
        for bad in [
            MatcherFeeClaim { amount: 101, ..claim },
            MatcherFeeClaim { asset: native, ..claim },
            MatcherFeeClaim { recipient_cm: [0x5A; 50], ..claim },
            MatcherFeeClaim { amount: 0, ..claim },
        ] {
            assert!(matches!(
                verify_matcher_fee_claim(&edges, &trades, &bad),
                Err(CoReceiptError::MatcherFee(_))
            ));
        }
        // In the full ring the payee of edge 1 also pays on edge 2: a maker, not a matcher.
        let ring_trades = verify_batch_edges_with(&ring, &clearing, pinned_leg_circuit).expect("the ring verifies");
        assert_eq!(
            verify_matcher_fee_claim(&ring, &ring_trades, &claim),
            Err(CoReceiptError::MatcherFee("the matcher takes part in another half-turn"))
        );

        let env: TurnEnvelope = assemble_batch_co_receipts_with_matcher_fee(
            edges.clone(),
            clearing.clone(),
            claim,
            pinned_leg_circuit,
            anchor,
            1,
            native,
            10,
            [0x57; 32],
        )
        .expect("a batch paying its matcher assembles");
        assert!(env.cms.contains(&claim.recipient_cm));
        let TurnProof::BatchCoReceipt(batch) = &env.proof else {
            panic!("a batch envelope carries a batch proof");
        };
        assert_eq!(batch.matcher_fee, Some(claim));
        verify_batch_co_receipt_with(batch, pinned_leg_circuit, &anchor, 1, 0, native, 10, &env.nfs, &env.cms)
            .expect("the assembled batch verifies");

        // The claim is part of what verifiers check and of the batch digest.
        let mut forged = (**batch).clone();
        forged.matcher_fee = Some(MatcherFeeClaim { amount: 101, ..claim });
        assert!(matches!(
            verify_batch_co_receipt_with(&forged, pinned_leg_circuit, &anchor, 1, 0, native, 10, &env.nfs, &env.cms),
            Err(CoReceiptError::MatcherFee(_))
        ));
        let mut stripped = (**batch).clone();
        stripped.matcher_fee = None;
        assert_ne!(stripped.digest(), batch.digest());
    }
}
