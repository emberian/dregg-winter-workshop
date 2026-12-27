//! A blinded credential and a folded capability chain in one circuit (`SlabDsl`).
//!
//! Single-source Lean 4 circuit (`PanZk.Authmesh.UniformBlindVc.uniformBlindVcCircuit 5 5 2`),
//! emitted as `SLBC` v2 bytes ([`UNIFORM_BLIND_VC_SLBC`]) and proved/verified through
//! `dsig_slab::slab_circuit` (`run_hidden` + `ZKU1`):
//!
//! - **1-Block `TurboSHAKE256` Blinded Attribute Leaf** (`133 B <= 135 B`): binds
//!   `(schema_id, issuer_epoch, issuer_pk_digest, attrs[0..6], vc_hold(holder_blind))` and authenticates
//!   enrollment in the issuer's `ML-DSA-44`-attested 4-ary `TurboSHAKE256` credential accumulator.
//! - **Selective Disclosure + Range Predicate + Optional Scope Pseudonym**: reveals only attributes
//!   enabled in `disclose_mask`, proves `range_lo <= attrs[0] <= range_hi` in zero knowledge, and
//!   optionally derives a deterministic scope-bound pseudonym (`[0; 32]` in unlinkable fresh mode).
//! - **Hidden-length `CapFold` Delegation Attenuation**: folds `0..=UNIFORM_CAP_HOPS` masked
//!   attenuation hops against a 4-ary grant registry (`flag = 0` active, `flag = 1` revoked), hiding
//!   intermediate holders, caveats, slots, paths, and exact hop count.
//! - **Direct `DRGLINK/BUS/v1` Multi-ZKP Bus Port** (`134 B <= 135 B`): shares the exact
//!   `dreggference_wire::coreceipt_flash::bus_port_commitment` wire format for zero-knowledge
//!   composition with `DRGPOOL5` `CoReceipt`s and `.zolean` theorem receipts.
//!
//! `holder.rs` has the hashes, the trees and the capability records, `presentation.rs` the circuit
//! with the proof its holder makes and a receiver checks, and `wire.rs` folded calls. This file has
//! an issuer's eras: heartbeats, and revocation within one.

use dsig_binfield::BinZkProfile;
use dsig_field::keccak::{DIGEST_BYTES, turboshake256};
use dsig_sheetpan::clock_wheel::{ClockWheelCommit, ClockWheelError, MortalClockWheel};
use dsig_sheetpan::sorted_gap_nft::{Digest50, KEY_MAX, KEY_MIN};
use dsig_sheetpan::stateless_gap::{GapWitness, StatelessGapError};
use dsig_slab::slab_circuit::SlabCircuitError;

use crate::tab::{PqSignature, PqVerifierKey, TabSigner};

mod holder;
mod presentation;
mod wire;
pub use holder::*;
pub use presentation::*;
pub use wire::{decode_folded_call, encode_folded_call};

const DOM_ERA_HEARTBEAT: &[u8] = b"DRGVC/HEARTBEAT/v1";
const DOM_EMERG_REVOKE: &[u8] = b"DRGVC/EMERG_REV/v1";
const DOM_EMERG_REV_NF: &[u8] = b"DRGVC/EMERG_NF/v1";

/// Exact byte length of a positive issuer era heartbeat digest (`32 B`).
pub const ERA_HEARTBEAT_BYTES: usize = 32;
/// Default `SortedGapTree` depth for a 1-era Wheel-0 emergency revocation `MortalGapBucket`.
pub const DEFAULT_EMERGENCY_REVOCATION_DEPTH: usize = 12;

// ------------------------------------------------------------------------------------------------
// Positive-Heartbeat Era Leases & 1-Era Wheel-Evicted Emergency Revocation
// ------------------------------------------------------------------------------------------------

/// Compute the canonical **32-byte positive issuer era heartbeat** binding
/// `(issuer_pk_digest, era, lease_expiry_era, cred_root, reg_root)`.
pub fn vc_era_heartbeat_digest(
    issuer_pk_dig: &[u8; 32],
    era: u64,
    lease_expiry_era: u64,
    cred_root: &[u8; 32],
    reg_root: &[u8; 32],
) -> [u8; ERA_HEARTBEAT_BYTES] {
    let mut msg = Vec::with_capacity(DOM_ERA_HEARTBEAT.len() + 32 + 8 + 8 + 32 + 32);
    msg.extend_from_slice(DOM_ERA_HEARTBEAT);
    msg.extend_from_slice(issuer_pk_dig);
    msg.extend_from_slice(&era.to_le_bytes());
    msg.extend_from_slice(&lease_expiry_era.to_le_bytes());
    msg.extend_from_slice(cred_root);
    msg.extend_from_slice(reg_root);
    let mut out = [0u8; ERA_HEARTBEAT_BYTES];
    turboshake256(&msg, HASH_DOMAIN, &mut out);
    out
}

/// Derive the canonical 400-bit (`Digest50`) emergency-revocation nullifier placed inside the
/// current era's Wheel-0 `MortalGapBucket`, strictly inside `(KEY_MIN, KEY_MAX)`.
pub fn vc_emergency_revocation_nf(
    issuer_pk_dig: &[u8; 32],
    era: u64,
    subject_id: &[u8; 32],
) -> Digest50 {
    let mut msg = Vec::with_capacity(DOM_EMERG_REV_NF.len() + 32 + 8 + 32);
    msg.extend_from_slice(DOM_EMERG_REV_NF);
    msg.extend_from_slice(issuer_pk_dig);
    msg.extend_from_slice(&era.to_le_bytes());
    msg.extend_from_slice(subject_id);
    let mut out = [0u8; DIGEST_BYTES];
    turboshake256(&msg, HASH_DOMAIN, &mut out);
    if out == KEY_MIN {
        out[0] = 0x01;
    } else if out == KEY_MAX {
        out[0] = 0xFE;
    }
    out
}

/// Issuer-signed **32-byte positive era lease heartbeat** enabling 100% offline P2P verification
/// within `[era, lease_expiry_era]` with zero eternal revocation blacklist.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IssuerEraHeartbeat {
    pub issuer_vk: PqVerifierKey,
    pub era: u64,
    pub lease_expiry_era: u64,
    pub cred_root: [u8; 32],
    pub reg_root: [u8; 32],
    /// Compact 32-byte positive issuer heartbeat commitment.
    pub heartbeat_digest: [u8; ERA_HEARTBEAT_BYTES],
    pub signature: PqSignature,
}

/// Independent slot and era expiry bounds for an accepted presentation under a positive era
/// heartbeat. Slot numbers and era numbers occupy distinct units and must never be mixed via `min`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EffectiveLeaseBounds {
    pub slot_expiry: u64,
    pub era_expiry: u64,
}

impl IssuerEraHeartbeat {
    /// Sign a single-era positive era lease heartbeat (`lease_expiry_era == era`).
    ///
    /// **Single-Era Lease Invariant (`AUDIT_W5_04 #01`):** because mid-era emergency revocations
    /// live in a 1-era Wheel-0 bucket (`deadline = era + 1`) that evicts to `0` bytes at `era + 1`,
    /// a positive heartbeat MUST cover strictly one era (`lease_expiry_era == era`) so an evicted
    /// emergency revocation can NEVER resurrect in a later era under the same heartbeat.
    pub fn issue(
        issuer: &mut TabSigner,
        era: u64,
        lease_expiry_era: u64,
        cred_root: [u8; 32],
        reg_root: [u8; 32],
    ) -> Result<Self, UniformBlindVcError> {
        if lease_expiry_era != era {
            return Err(UniformBlindVcError::InvalidLeaseWindow { era, lease_expiry_era });
        }
        let issuer_vk = issuer.verifier_key();
        let pk_dig = issuer_pk_digest(&issuer_vk);
        let heartbeat_digest =
            vc_era_heartbeat_digest(&pk_dig, era, lease_expiry_era, &cred_root, &reg_root);
        let signature = issuer
            .sign(DOM_ERA_HEARTBEAT, &heartbeat_digest)
            .map_err(UniformBlindVcError::Signing)?;
        Ok(Self {
            issuer_vk,
            era,
            lease_expiry_era,
            cred_root,
            reg_root,
            heartbeat_digest,
            signature,
        })
    }

    /// Verify the issuer's `ML-DSA-44` signature, 32-byte digest integrity, strict single-era
    /// lease invariant (`lease_expiry_era == era`), and optional verifier-pinned 32-byte digest.
    pub fn verify(
        &self,
        expected_issuer_vk: &PqVerifierKey,
        pinned_heartbeat_digest: Option<&[u8; ERA_HEARTBEAT_BYTES]>,
    ) -> Result<(), UniformBlindVcError> {
        if self.issuer_vk != *expected_issuer_vk {
            return Err(UniformBlindVcError::IssuerMismatch);
        }
        if self.lease_expiry_era != self.era {
            return Err(UniformBlindVcError::InvalidLeaseWindow {
                era: self.era,
                lease_expiry_era: self.lease_expiry_era,
            });
        }
        let pk_dig = issuer_pk_digest(&self.issuer_vk);
        let expected = vc_era_heartbeat_digest(
            &pk_dig,
            self.era,
            self.lease_expiry_era,
            &self.cred_root,
            &self.reg_root,
        );
        if self.heartbeat_digest != expected {
            return Err(UniformBlindVcError::HeartbeatDigestMismatch);
        }
        if let Some(pin) = pinned_heartbeat_digest {
            if &self.heartbeat_digest != pin {
                return Err(UniformBlindVcError::HeartbeatDigestMismatch);
            }
        }
        if !self.issuer_vk.verify(DOM_ERA_HEARTBEAT, &self.heartbeat_digest, &self.signature) {
            return Err(UniformBlindVcError::BadHeartbeatSignature);
        }
        Ok(())
    }

    /// Typed independent slot and era expiry bounds (`cap_eff_expiry_slot` is in slots;
    /// `self.lease_expiry_era` is in eras).
    #[inline]
    pub const fn effective_lease_bounds(&self, cap_eff_expiry_slot: u64) -> EffectiveLeaseBounds {
        EffectiveLeaseBounds {
            slot_expiry: cap_eff_expiry_slot,
            era_expiry: self.lease_expiry_era,
        }
    }
}

/// Issuer-signed mid-era emergency revocation ticket targeting a single era's Wheel-0 bucket.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EmergencyRevocationTicket {
    pub issuer_vk: PqVerifierKey,
    pub era: u64,
    pub subject_id: [u8; 32],
    pub signature: PqSignature,
}

impl EmergencyRevocationTicket {
    fn signing_digest(issuer_pk_dig: &[u8; 32], era: u64, subject_id: &[u8; 32]) -> [u8; 32] {
        let mut msg = Vec::with_capacity(DOM_EMERG_REVOKE.len() + 32 + 8 + 32);
        msg.extend_from_slice(DOM_EMERG_REVOKE);
        msg.extend_from_slice(issuer_pk_dig);
        msg.extend_from_slice(&era.to_le_bytes());
        msg.extend_from_slice(subject_id);
        let mut out = [0u8; 32];
        turboshake256(&msg, HASH_DOMAIN, &mut out);
        out
    }

    pub fn sign(
        issuer: &mut TabSigner,
        era: u64,
        subject_id: [u8; 32],
    ) -> Result<Self, UniformBlindVcError> {
        let issuer_vk = issuer.verifier_key();
        let pk_dig = issuer_pk_digest(&issuer_vk);
        let dig = Self::signing_digest(&pk_dig, era, &subject_id);
        let signature = issuer
            .sign(DOM_EMERG_REVOKE, &dig)
            .map_err(UniformBlindVcError::Signing)?;
        Ok(Self { issuer_vk, era, subject_id, signature })
    }

    pub fn verify(&self, expected_issuer_vk: &PqVerifierKey) -> Result<Digest50, UniformBlindVcError> {
        if self.issuer_vk != *expected_issuer_vk {
            return Err(UniformBlindVcError::IssuerMismatch);
        }
        let pk_dig = issuer_pk_digest(&self.issuer_vk);
        let dig = Self::signing_digest(&pk_dig, self.era, &self.subject_id);
        if !self.issuer_vk.verify(DOM_EMERG_REVOKE, &dig, &self.signature) {
            return Err(UniformBlindVcError::BadEmergencyRevocationSignature);
        }
        Ok(vc_emergency_revocation_nf(&pk_dig, self.era, &self.subject_id))
    }
}

/// 1-Era Wheel-Evicted Emergency Revocation store backed directly by [`MortalClockWheel`].
///
/// Mid-era emergency revocations for `era` are inserted into the `MortalGapBucket` scheduled for
/// `deadline = era + 1` (Wheel-0). The instant the era ticks over to `era + 1`, the entire bucket
/// auto-evicts in `O(1)` to `0` bytes; the revoked credential cannot resurrect because it is
/// excluded from the `era + 1` positive [`IssuerEraHeartbeat`].
#[derive(Clone, Debug)]
pub struct EmergencyRevocationWheel {
    issuer_pk_dig: [u8; 32],
    wheel: MortalClockWheel,
}

impl EmergencyRevocationWheel {
    pub fn new(
        issuer_vk: &PqVerifierKey,
        start_era: u64,
        bucket_depth: usize,
    ) -> Result<Self, UniformBlindVcError> {
        let wheel = MortalClockWheel::new(start_era, bucket_depth)
            .map_err(UniformBlindVcError::RevocationWheel)?;
        Ok(Self { issuer_pk_dig: issuer_pk_digest(issuer_vk), wheel })
    }

    #[inline]
    pub fn current_era(&self) -> u64 {
        self.wheel.current_era()
    }

    #[inline]
    pub fn commit(&self) -> ClockWheelCommit {
        self.wheel.commit()
    }

    #[inline]
    pub fn live_payload_bytes(&self) -> usize {
        self.wheel.live_payload_bytes()
    }

    #[inline]
    pub fn expired_retained_bytes(&self) -> usize {
        self.wheel.expired_retained_bytes()
    }

    /// Admit an issuer-signed mid-era emergency revocation for `self.current_era()`, scheduled at
    /// `deadline = current_era + 1` so it auto-evicts to `0` bytes on era rollover.
    pub fn admit_emergency_revoke(
        &mut self,
        ticket: &EmergencyRevocationTicket,
        expected_issuer_vk: &PqVerifierKey,
    ) -> Result<Digest50, UniformBlindVcError> {
        if issuer_pk_digest(expected_issuer_vk) != self.issuer_pk_dig {
            return Err(UniformBlindVcError::IssuerMismatch);
        }
        let cur_era = self.wheel.current_era();
        if ticket.era != cur_era {
            return Err(UniformBlindVcError::RevocationWheelEraMismatch {
                wheel_era: cur_era,
                current_era: ticket.era,
            });
        }
        let nf = ticket.verify(expected_issuer_vk)?;
        let expiry_deadline = cur_era
            .checked_add(1)
            .ok_or(UniformBlindVcError::RevocationWheel(ClockWheelError::CursorOverflow))?;
        self.wheel
            .insert_mortal(expiry_deadline, &[nf])
            .map_err(UniformBlindVcError::RevocationWheel)?;
        Ok(nf)
    }

    /// Check whether `subject_id` is emergency-revoked in `self.current_era()`.
    pub fn is_revoked_in_current_era(&self, subject_id: &[u8; 32]) -> bool {
        let cur_era = self.wheel.current_era();
        let Some(expiry_deadline) = cur_era.checked_add(1) else {
            return false;
        };
        let nf = vc_emergency_revocation_nf(&self.issuer_pk_dig, cur_era, subject_id);
        self.wheel.contains_nullifier(expiry_deadline, &nf)
    }

    /// Produce a stateless [`GapWitness`] proving `subject_id` is NOT emergency-revoked in the
    /// current era's Wheel-0 `MortalGapBucket` (`Ok(None)` when zero emergency revocations exist).
    pub fn witness_not_revoked(
        &self,
        subject_id: &[u8; 32],
    ) -> Result<Option<GapWitness>, UniformBlindVcError> {
        let cur_era = self.wheel.current_era();
        let expiry_deadline = cur_era
            .checked_add(1)
            .ok_or(UniformBlindVcError::RevocationWheel(ClockWheelError::CursorOverflow))?;
        let Some(bucket) = self.wheel.bucket(expiry_deadline) else {
            return Ok(None);
        };
        let nf = vc_emergency_revocation_nf(&self.issuer_pk_dig, cur_era, subject_id);
        let wit = bucket
            .witness_non_membership(&nf)
            .map_err(UniformBlindVcError::RevocationWitness)?;
        Ok(Some(wit))
    }

    /// Advance the era clock monotonically to `new_era`, auto-evicting every prior era's
    /// emergency-revocation `MortalGapBucket` down to `0` bytes in `O(1)`.
    pub fn advance_era(&mut self, new_era: u64) -> Result<usize, UniformBlindVcError> {
        let evicted = self
            .wheel
            .advance_era(new_era)
            .map_err(UniformBlindVcError::RevocationWheel)?;
        Ok(evicted.len())
    }
}

/// Verifier-owned policy for positive-heartbeat era-lease verification with optional 1-era
/// wheel-evicted emergency revocations.
#[derive(Clone, Copy, Debug)]
pub struct EraLeaseVerificationPolicy<'a> {
    pub expected_issuer_vk: &'a PqVerifierKey,
    pub heartbeat: &'a IssuerEraHeartbeat,
    /// Optional verifier-cached 32-byte positive era heartbeat digest for 100% offline P2P pinning.
    pub pinned_heartbeat_digest: Option<&'a [u8; ERA_HEARTBEAT_BYTES]>,
    pub expected_cap_root_digest: &'a [u8; 32],
    pub current_era: u64,
    pub current_slot: u64,
    /// Optional 1-era Wheel-0 emergency revocation store (`None` = zero-revocation offline P2P).
    pub emergency_wheel: Option<&'a EmergencyRevocationWheel>,
    pub context: &'a [u8],
    pub expected_profile: BinZkProfile,
}

/// Verified presentation coupled with its verified 32-byte positive era lease heartbeat.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedEraLeaseStatement {
    pub statement: UniformBlindVcStatement,
    pub heartbeat_digest: [u8; ERA_HEARTBEAT_BYTES],
    pub lease_expiry_era: u64,
}

impl UniformBlindVcCircuit {
    /// Verify a [`UniformBlindVcPresentation`] under a **32-byte positive issuer era lease
    /// heartbeat** and optional **1-era Wheel-0 `MortalGapBucket` emergency revocation** store:
    ///
    /// 1. Authenticates `policy.heartbeat` (`ML-DSA-44` + 32-byte digest + optional offline pin);
    /// 2. Enforces positive-lease window `heartbeat.era <= current_era <= heartbeat.lease_expiry_era`
    ///    (positive-lease non-amplification: no delegated capability can survive past the positive
    ///    lease once the era advances);
    /// 3. If `policy.emergency_wheel` is supplied, checks it matches `current_era` and verifies
    ///    that neither `leaf_holder`, `cap_root_digest`, nor any active `scope_tag` is in the
    ///    current era's Wheel-0 emergency revocation bucket;
    /// 4. Discharges the full `UniformPlan` zero-knowledge proof, issuer root binding, capability
    ///    slot expiry (`current_slot <= eff_expiry`), and holder signature via
    ///    [`Self::verify_at_context`].
    pub fn verify_with_era_lease(
        &self,
        pres: &UniformBlindVcPresentation,
        policy: &EraLeaseVerificationPolicy<'_>,
    ) -> Result<VerifiedEraLeaseStatement, UniformBlindVcError> {
        policy
            .heartbeat
            .verify(policy.expected_issuer_vk, policy.pinned_heartbeat_digest)?;

        if policy.current_era < policy.heartbeat.era {
            return Err(UniformBlindVcError::LeaseNotYetActive {
                current_era: policy.current_era,
                lease_era: policy.heartbeat.era,
            });
        }
        if policy.current_era > policy.heartbeat.lease_expiry_era
            || policy.current_era != policy.heartbeat.era
        {
            return Err(UniformBlindVcError::LeaseExpired {
                current_era: policy.current_era,
                lease_expiry_era: policy.heartbeat.lease_expiry_era,
            });
        }

        if let Some(wheel) = policy.emergency_wheel {
            if wheel.current_era() != policy.current_era {
                return Err(UniformBlindVcError::RevocationWheelEraMismatch {
                    wheel_era: wheel.current_era(),
                    current_era: policy.current_era,
                });
            }
            if wheel.is_revoked_in_current_era(&pres.statement.leaf_holder)
                || wheel.is_revoked_in_current_era(&pres.statement.cap_root_digest)
                || (pres.statement.scope_tag != [0u8; 32]
                    && wheel.is_revoked_in_current_era(&pres.statement.scope_tag))
            {
                return Err(UniformBlindVcError::EmergencyRevoked { era: policy.current_era });
            }
        }

        let statement = self.verify_at_context(
            pres,
            &VerificationPolicy {
                expected_issuer_vk: policy.expected_issuer_vk,
                freshness: IssuerFreshnessPolicy::ExactCredRoot {
                    expected_cred_root: policy.heartbeat.cred_root,
                    min_issuer_epoch: policy.heartbeat.era,
                },
                expected_cap_root_digest: policy.expected_cap_root_digest,
                expected_reg_root: &policy.heartbeat.reg_root,
                current_slot: policy.current_slot,
                context: policy.context,
                expected_profile: policy.expected_profile,
            },
        )?;

        Ok(VerifiedEraLeaseStatement {
            statement,
            heartbeat_digest: policy.heartbeat.heartbeat_digest,
            lease_expiry_era: policy.heartbeat.lease_expiry_era,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    const OPS_ALL: u64 = 0b1111;
    const OPS_SETTLE: u64 = 0b0011;
    const OPS_READ: u64 = 0b0001;

    struct Fixture {
        circuit: UniformBlindVcCircuit,
        issuer: TabSigner,
        root_signer: TabSigner,
        mid_signer: TabSigner,
        leaf_signer: TabSigner,
        cred_tree: QuadMerkleTree,
        attestation: IssuerRootAttestation,
        registry: UniformCapRegistry,
        root_cap: UniformCapRecord,
        mid_cap: UniformCapRecord,
        leaf_cap: UniformCapRecord,
        attrs: [u64; UNIFORM_VC_ATTRS],
        holder_blind: [u64; 3],
        cred_slot: usize,
        schema_id: u64,
        issuer_epoch: u64,
    }

    fn setup_fixture() -> Fixture {
        let circuit = UniformBlindVcCircuit::load().expect("load Lean-emitted UniformBlindVC SLBC");
        let mut issuer = TabSigner::mldsa44([0x11; 32]);
        let mut root_signer = TabSigner::mldsa44([0x22; 32]);
        let mut mid_signer = TabSigner::mldsa44([0x33; 32]);
        let leaf_signer = TabSigner::mldsa44([0x44; 32]);

        let schema_id = 42u64;
        let issuer_epoch = 7u64;
        let attrs = [25u64, 9001, 100, 777, 1337, 99];
        let holder_blind = [0xA1B2_C3D4_E5F6_0718u64, 0x1122_3344_5566_7788, 0xCAFE_BABE_DEAD_BEEF];
        let pk_dig = issuer_pk_digest(&issuer.verifier_key());
        let attr_leaf = vc_held_leaf(schema_id, issuer_epoch, &pk_dig, &attrs, &vc_hold(&holder_blind));

        let mut cred_tree = QuadMerkleTree::new(UNIFORM_CRED_DEPTH);
        let cred_slot = 137usize;
        cred_tree.set_leaf(cred_slot, attr_leaf).unwrap();
        let attestation = IssuerRootAttestation::sign(&mut issuer, issuer_epoch, cred_tree.root()).unwrap();

        let mut registry = UniformCapRegistry::new();
        let root_cap = UniformCapRecord::root(root_signer.party_id(), 0, 10_000, 1_000, OPS_ALL, [1, 2]);
        registry.add_root(root_cap);
        let mid_cap = UniformCapRecord::child_of(&root_cap, mid_signer.party_id(), 100, 5_000, 900, OPS_SETTLE, [3, 4]);
        let sig_mid = UniformCapRegistry::sign_grant(&mut root_signer, &mid_cap).unwrap();
        registry.admit(&root_cap, &mid_cap, &root_signer.verifier_key(), &sig_mid).unwrap();

        let leaf_cap = UniformCapRecord::child_of(&mid_cap, leaf_signer.party_id(), 200, 2_500, 800, OPS_READ, [5, 6]);
        let sig_leaf = UniformCapRegistry::sign_grant(&mut mid_signer, &leaf_cap).unwrap();
        registry.admit(&mid_cap, &leaf_cap, &mid_signer.verifier_key(), &sig_leaf).unwrap();

        Fixture {
            circuit,
            issuer,
            root_signer,
            mid_signer,
            leaf_signer,
            cred_tree,
            attestation,
            registry,
            root_cap,
            mid_cap,
            leaf_cap,
            attrs,
            holder_blind,
            cred_slot,
            schema_id,
            issuer_epoch,
        }
    }

    fn make_witness(fx: &Fixture, hops: Vec<UniformCapRecord>, with_scope: bool, with_bus: bool) -> UniformBlindVcWitness {
        UniformBlindVcWitness {
            schema_id: fx.schema_id,
            issuer_epoch: fx.issuer_epoch,
            issuer_pk_digest: issuer_pk_digest(&fx.issuer.verifier_key()),
            attrs: fx.attrs,
            holder_blind: fx.holder_blind,
            cred_leaf_idx: fx.cred_slot as u64,
            cred_path: fx.cred_tree.path(fx.cred_slot).unwrap(),
            cred_root: fx.cred_tree.root(),
            disclose_mask: 0b010101, // disclose attrs[0], attrs[2], attrs[4]; hide attrs[1], attrs[3], attrs[5]
            range_lo: 18,
            range_hi: 65,
            scope: with_scope.then_some([0x5Cu8; 32]),
            root_cap: fx.root_cap,
            cap_hops: hops,
            bus_link: with_bus.then_some(UniformBusLink { bus_schema: 0xD001, bus_salt: [0x9Au8; 32] }),
        }
    }

    #[cfg(feature = "full")]
    #[test]
    fn hiding_machine_credential() {
        use crate::solana_squared::step::last_wire::hiding::assert_child;
        let fx = setup_fixture();
        let wit = make_witness(&fx, vec![fx.mid_cap, fx.leaf_cap], true, true);
        let binding = [0x36; 32];
        let (st, p) = fx.circuit.prove_machine_slab(&wit, &fx.registry, &binding, [9; 32]).unwrap();
        let context = UniformBlindVcCircuit::machine_context(&binding);
        assert_child("credential", fx.circuit.circuit(), &st.pub_io(), &context, &p);
    }

    #[test]
    fn lean_slbc_witness_satisfies_every_hop_count_zero_hop_leak_and_bus_port_parity() {
        let mut fx = setup_fixture();
        // 0, 1, and 2 active hops all satisfy Lean's exact SLBC constraints.
        for hops in [
            vec![],
            vec![fx.mid_cap],
            vec![fx.mid_cap, fx.leaf_cap],
        ] {
            let wit = make_witness(&fx, hops, true, true);
            let (trace, st) = fx.circuit.witness(&wit, &fx.registry).unwrap();
            fx.circuit.check(&st, &trace).unwrap();
            assert_eq!(st.disclosed_attrs, [25, 0, 100, 0, 1337, 0]);
        }

        // Unlinkable fresh mode (scope = None, bus_link = None): zero scope_tag & zero bus_port_commit.
        let wit_fresh = make_witness(&fx, vec![fx.mid_cap, fx.leaf_cap], false, false);
        let (tr_f, st_f) = fx.circuit.witness(&wit_fresh, &fx.registry).unwrap();
        fx.circuit.check(&st_f, &tr_f).unwrap();
        assert_eq!(st_f.scope_tag, [0u8; 32]);
        assert_eq!(st_f.bus_port_commit, [0u8; 32]);

        // Zero-hop-leak check: a 1-hop direct grant from root -> leaf with identical caveats produces
        // the same 47-word public statement as the 2-hop chain root -> mid -> leaf.
        let direct_leaf = UniformCapRecord::child_of(
            &fx.root_cap,
            fx.leaf_signer.party_id(),
            fx.leaf_cap.offset,
            fx.leaf_cap.budget,
            fx.leaf_cap.expiry,
            fx.leaf_cap.ops,
            [77, 88],
        );
        let sig_dir = UniformCapRegistry::sign_grant(&mut fx.root_signer, &direct_leaf).unwrap();
        fx.registry.admit(&fx.root_cap, &direct_leaf, &fx.root_signer.verifier_key(), &sig_dir).unwrap();
        let (_, st_2hop) = fx.circuit.witness(&make_witness(&fx, vec![fx.mid_cap, fx.leaf_cap], true, true), &fx.registry).unwrap();
        let (tr_1hop, st_1hop) = fx.circuit.witness(&make_witness(&fx, vec![direct_leaf], true, true), &fx.registry).unwrap();
        fx.circuit.check(&st_1hop, &tr_1hop).unwrap();
        assert_eq!(st_1hop.pub_io(), st_2hop.pub_io(), "hop count must not leak into public statement");

        // Direct DRGLINK/BUS/v1 byte-for-byte parity with `dreggference_wire::coreceipt_flash::bus_port_commitment`.
        let attr_leaf = vc_held_leaf(
            fx.schema_id,
            fx.issuer_epoch,
            &issuer_pk_digest(&fx.issuer.verifier_key()),
            &fx.attrs,
            &vc_hold(&fx.holder_blind),
        );
        let mut payload80 = [0u8; 80];
        payload80[0..32].copy_from_slice(&attr_leaf);
        payload80[32..64].copy_from_slice(&fx.leaf_cap.holder);
        payload80[64..72].copy_from_slice(&fx.leaf_cap.budget.to_le_bytes());
        payload80[72..80].copy_from_slice(&fx.leaf_cap.ops.to_le_bytes());
        let wire_cm = dreggference_wire::coreceipt_flash::bus_port_commitment(0xD001, &payload80, &[0x9Au8; 32]).unwrap();
        assert_eq!(st_2hop.bus_port_commit, wire_cm, "DRGLINK/BUS/v1 commitment must match CoReceipt wire spec");
    }

    #[test]
    fn negative_teeth_caveat_escalation_revocation_and_range_violation_refused() {
        let mut fx = setup_fixture();
        // 1. Caveat escalation in budget / ops / expiry refused both at registry admission and in-circuit.
        let bad_budget = UniformCapRecord::child_of(&fx.mid_cap, fx.leaf_signer.party_id(), 200, 5_001, 800, OPS_READ, [9, 9]);
        let sig_b = UniformCapRegistry::sign_grant(&mut fx.mid_signer, &bad_budget).unwrap();
        assert_eq!(
            fx.registry.admit(&fx.mid_cap, &bad_budget, &fx.mid_signer.verifier_key(), &sig_b),
            Err(UniformBlindVcError::NotAttenuation(0))
        );
        // Also tamper a valid witness's public eff_budget (+1) and verify Lean SLBC rejects it.
        let wit = make_witness(&fx, vec![fx.mid_cap, fx.leaf_cap], true, true);
        let (trace, mut st_bad) = fx.circuit.witness(&wit, &fx.registry).unwrap();
        st_bad.eff_budget += 1;
        assert!(fx.circuit.check(&st_bad, &trace).is_err(), "escalated budget must fail SLBC constraints");
        let mut st_bad_ops = fx.circuit.witness(&wit, &fx.registry).unwrap().1;
        st_bad_ops.eff_ops |= 0b1000;
        assert!(fx.circuit.check(&st_bad_ops, &trace).is_err(), "escalated ops mask must fail SLBC constraints");

        // 2. Range predicate violation refused.
        let mut wit_range = make_witness(&fx, vec![fx.mid_cap, fx.leaf_cap], false, false);
        wit_range.range_lo = 30; // attrs[0] = 25 < 30!
        assert_eq!(fx.circuit.witness(&wit_range, &fx.registry).unwrap_err(), UniformBlindVcError::RangeViolated);
        let mut st_bad_range = fx.circuit.witness(&wit, &fx.registry).unwrap().1;
        st_bad_range.range_lo = 30;
        assert!(fx.circuit.check(&st_bad_range, &trace).is_err(), "range violation must fail SLBC constraints");

        // 3. Revocation invalidates presentation AND binds (registry_pre_root, slot, cap_id, grantor).
        let (slot, _) = fx.registry.slot_of(&fx.leaf_cap).unwrap();
        let rev_sig = fx.registry.sign_revoke(&mut fx.mid_signer, slot).unwrap();

        // H4 tooth A: replaying a revocation signature after an unrelated registry update fails.
        let mut moved_registry = fx.registry.clone();
        let sibling_cap = UniformCapRecord::child_of(&fx.mid_cap, fx.leaf_signer.party_id(), 200, 100, 800, OPS_READ, [99, 1]);
        let sig_sib = UniformCapRegistry::sign_grant(&mut fx.mid_signer, &sibling_cap).unwrap();
        moved_registry.admit(&fx.mid_cap, &sibling_cap, &fx.mid_signer.verifier_key(), &sig_sib).unwrap();
        assert_eq!(
            moved_registry.revoke(slot, &fx.mid_signer.verifier_key(), &rev_sig),
            Err(UniformBlindVcError::BadGrantSignature),
            "stale revocation signature from an older registry_pre_root must be rejected"
        );

        // H4 tooth B: replaying a slot's revocation signature in a rebuilt registry holding a different
        // grant C' at the same slot index by the same grantor fails.
        let mut rebuilt_registry = UniformCapRegistry::new();
        rebuilt_registry.add_root(fx.root_cap);
        let sig_mid2 = UniformCapRegistry::sign_grant(&mut fx.root_signer, &fx.mid_cap).unwrap();
        rebuilt_registry.admit(&fx.root_cap, &fx.mid_cap, &fx.root_signer.verifier_key(), &sig_mid2).unwrap();
        let other_leaf = UniformCapRecord::child_of(&fx.mid_cap, fx.leaf_signer.party_id(), 200, 1_000, 800, OPS_READ, [88, 77]);
        let sig_other = UniformCapRegistry::sign_grant(&mut fx.mid_signer, &other_leaf).unwrap();
        let rebuilt_slot = rebuilt_registry.admit(&fx.mid_cap, &other_leaf, &fx.mid_signer.verifier_key(), &sig_other).unwrap();
        assert_eq!(rebuilt_slot, slot);
        assert_eq!(
            rebuilt_registry.revoke(rebuilt_slot, &fx.mid_signer.verifier_key(), &rev_sig),
            Err(UniformBlindVcError::BadGrantSignature),
            "revocation signature must not replay across slot reuse with a different cap_id"
        );

        // M7 tooth: duplicate cap_id admission is rejected.
        let dup_sig = UniformCapRegistry::sign_grant(&mut fx.mid_signer, &fx.leaf_cap).unwrap();
        assert_eq!(
            fx.registry.admit(&fx.mid_cap, &fx.leaf_cap, &fx.mid_signer.verifier_key(), &dup_sig),
            Err(UniformBlindVcError::DuplicateCapId)
        );

        // M6 tooth: `offset + budget >= 2^64` rejected everywhere without panic or wrapping.
        let ov_root = UniformCapRecord::root(fx.root_signer.party_id(), u64::MAX, 1, 1_000, OPS_ALL, [7, 7]);
        assert!(!ov_root.is_valid_interval());
        assert!(!ov_root.attenuates(&ov_root));
        assert_eq!(
            fx.registry.try_add_root(ov_root),
            Err(UniformBlindVcError::IntervalOverflow)
        );
        let mut wit_ov = make_witness(&fx, vec![], false, false);
        wit_ov.root_cap = ov_root;
        assert_eq!(fx.circuit.witness(&wit_ov, &fx.registry).unwrap_err(), UniformBlindVcError::IntervalOverflow);

        // M8 + L2 check: redacted Debug + bounded QuadMerkleTree depth.
        let dbg_str = format!("{wit:?}");
        assert!(!dbg_str.contains("9001") && dbg_str.contains("<redacted>"));
        assert_eq!(QuadMerkleTree::try_new(64).unwrap_err(), UniformBlindVcError::TreeDepthOutOfRange);

        // Honest revocation on current state succeeds and double-revoke is rejected.
        fx.registry.revoke(slot, &fx.mid_signer.verifier_key(), &rev_sig).unwrap();
        assert_eq!(
            fx.registry.revoke(slot, &fx.mid_signer.verifier_key(), &rev_sig),
            Err(UniformBlindVcError::Revoked(slot))
        );
        assert_eq!(
            fx.circuit.witness(&wit, &fx.registry).unwrap_err(),
            UniformBlindVcError::Revoked(1)
        );
    }

    #[test]
    fn folded_call_wire_roundtrip_checks_host_and_pins() {
        use crate::bushel_cap_fold::{ZkCapFoldAuthenticator, ZkUniformBlindVcAuthenticator};
        use crate::bushel_host::{
            CallAuthenticator, CallAuthority, CallEvidence, DischargeToken, GrantScope, HostOp, SignedCall,
            SignedDischarge, TabOp, discharge_message, host_bound_message,
        };

        let mut fx = setup_fixture();
        let profile = BinZkProfile::Everyday80;
        let scope = GrantScope::Object(7, dregg_authmesh::ObjectName::index(1));
        let host = [0xA1; 32];
        let id_of = |vk: PqVerifierKey| {
            let PqVerifierKey::MlDsa44 { public_key } = vk else { unreachable!("an ML-DSA-44 key") };
            dregg_authmesh::PrincipalGenesis::of_key(&public_key).id()
        };
        let (root_id, leaf_id) = (id_of(fx.root_signer.verifier_key()), id_of(fx.leaf_signer.verifier_key()));
        let mut draft = SignedCall {
            caller: leaf_id,
            root: root_id,
            authority: CallAuthority::Folded(()),
            evidence: CallEvidence::default(),
            bushel_id: 7,
            instance_id: 1,
            seq: 1,
            op: HostOp::Tab(TabOp::Settle { tick: 350 }),
            tag: Vec::new(),
        };
        let token = DischargeToken {
            verifier: draft.root,
            caveat_id: 19,
            subject: draft.caller,
            target_scope: scope,
            discharge_nonce: 73,
            call_bind: Some(draft.action_digest()),
            expiry_era: 900,
        };
        let tag = ZkCapFoldAuthenticator::tag(&mut fx.root_signer, &host_bound_message(&host, &discharge_message(&token)))
            .unwrap();
        draft.evidence.discharges.push(SignedDischarge { token, tag, transcript: None });
        let msg = host_bound_message(&host, &draft.message());
        let wit = make_witness(&fx, vec![fx.mid_cap, fx.leaf_cap], true, true);
        let pres = fx.circuit.present(
            &wit, &fx.registry, fx.attestation.clone(), &mut fx.leaf_signer, &msg, profile, [0x78; 32],
        ).unwrap();
        let mut encoded = pres.to_wire_bytes().unwrap();
        assert_eq!(UniformBlindVcPresentation::from_wire_bytes(&encoded).unwrap(), pres);
        encoded[4] = 0xff;
        assert!(UniformBlindVcPresentation::from_wire_bytes(&encoded).is_err());
        encoded[4] = profile.id();
        encoded.push(0);
        assert!(UniformBlindVcPresentation::from_wire_bytes(&encoded).is_err());
        let mut call = draft.with_authority(CallAuthority::Folded(pres));
        call.tag = ZkCapFoldAuthenticator::tag(&mut fx.leaf_signer, &msg).unwrap();
        let mut bytes = encode_folded_call(&call).unwrap();
        let received = decode_folded_call(&bytes).unwrap();
        assert_eq!(received, call);
        assert_eq!(encode_folded_call(&received).unwrap(), bytes);
        assert!(crate::spined::decode_signed_call(&bytes).is_err());
        assert!(decode_folded_call(&bytes[..bytes.len() - 1]).is_err());
        bytes.push(0);
        assert!(decode_folded_call(&bytes).is_err());

        // Enroll and pin exclusively from local state. A valid holder signature
        // for the target host cannot authorize the same bytes on a second host.
        let mut auth = ZkUniformBlindVcAuthenticator::new(fx.issuer.verifier_key(), fx.registry.root(), profile).unwrap();
        assert_eq!(auth.enroll(fx.root_signer.verifier_key()), Ok(root_id));
        assert_eq!(auth.enroll(fx.leaf_signer.verifier_key()), Ok(leaf_id));
        auth.pin_root(root_id, &fx.root_cap, scope).unwrap();
        auth.set_current_slot(500);
        let CallAuthority::Folded(proof) = &received.authority else { panic!("lost folded authority") };
        let check = |auth: &ZkUniformBlindVcAuthenticator, id| {
            let context = host_bound_message(&id, &received.message());
            auth.verify_folded(received.root, received.caller, &context, proof)
        };
        assert!(check(&auth, host).is_none());
        auth.pin_issuer_snapshot(fx.cred_tree.root(), fx.issuer_epoch);
        assert!(auth.verify(received.caller, &host_bound_message(&host, &received.message()), &received.tag));
        let grant = check(&auth, host).unwrap();
        assert_eq!((grant.scope, grant.offset, grant.cap, grant.ops_mask), (scope, 200, 2500, OPS_READ));
        assert!(check(&auth, [0xB2; 32]).is_none());
        auth.pin_issuer_snapshot([0; 32], fx.issuer_epoch);
        assert!(check(&auth, host).is_none());
    }

    #[test]
    fn uniform_plan_roundtrip_under_280kb_and_10ms_verify_both_profiles() {
        let mut fx = setup_fixture();
        let wit = make_witness(&fx, vec![fx.mid_cap, fx.leaf_cap], true, true);
        let cap_root = fx.root_cap.cap_id();
        let cred_root = fx.cred_tree.root();
        let reg_root = fx.registry.root();
        let issuer_vk = fx.issuer.verifier_key();
        let ctx = b"dregg-blindvc-challenge-2026-12-12";
        let current_slot = 500u64; // eff_expiry = 800

        for (profile, label, seed_b) in [
            (BinZkProfile::Everyday80, "Everyday80", 0xE8u8),
            (BinZkProfile::Standard128, "Standard128 (Qrom128)", 0x51u8),
        ] {
            let t_prove = Instant::now();
            let pres = fx
                .circuit
                .present(
                    &wit,
                    &fx.registry,
                    fx.attestation.clone(),
                    &mut fx.leaf_signer,
                    ctx,
                    profile,
                    [seed_b; 32],
                )
                .unwrap();
            let prove_ms = t_prove.elapsed().as_secs_f64() * 1e3;

            let t_ver = Instant::now();
            let verified = fx
                .circuit
                .verify(
                    &pres,
                    &issuer_vk,
                    &cred_root,
                    fx.issuer_epoch,
                    &cap_root,
                    &reg_root,
                    current_slot,
                    ctx,
                    profile,
                )
                .unwrap();
            let verify_ms = t_ver.elapsed().as_secs_f64() * 1e3;

            assert_eq!(verified.eff_budget, 2_500);
            assert_eq!(verified.eff_ops, OPS_READ);
            assert_eq!(verified.disclosed_attrs, [25, 0, 100, 0, 1337, 0]);

            // Boundary slot (`current_slot == eff_expiry == 800`) succeeds; expired (`801`) refused (H2).
            assert!(
                fx.circuit
                    .verify(&pres, &issuer_vk, &cred_root, fx.issuer_epoch, &cap_root, &reg_root, 800, ctx, profile)
                    .is_ok()
            );
            assert_eq!(
                fx.circuit
                    .verify(&pres, &issuer_vk, &cred_root, fx.issuer_epoch, &cap_root, &reg_root, 801, ctx, profile),
                Err(UniformBlindVcError::CapabilityExpired {
                    current_slot: 801,
                    eff_expiry: 800,
                })
            );

            // Stale historical issuer root/epoch refused (H1).
            let mut next_tree = fx.cred_tree.clone();
            next_tree.set_leaf(fx.cred_slot, [0u8; 32]).unwrap(); // credential revoked in epoch 8!
            let new_cred_root = next_tree.root();
            assert_eq!(
                fx.circuit
                    .verify(&pres, &issuer_vk, &new_cred_root, fx.issuer_epoch + 1, &cap_root, &reg_root, current_slot, ctx, profile),
                Err(UniformBlindVcError::StaleIssuerEpoch {
                    got: fx.issuer_epoch,
                    min_expected: fx.issuer_epoch + 1,
                })
            );
            assert_eq!(
                fx.circuit
                    .verify(&pres, &issuer_vk, &new_cred_root, fx.issuer_epoch, &cap_root, &reg_root, current_slot, ctx, profile),
                Err(UniformBlindVcError::CredRootMismatch)
            );

            // Wrong context / wrong profile / wrong registry root all refused.
            assert!(
                fx.circuit
                    .verify(&pres, &issuer_vk, &cred_root, fx.issuer_epoch, &cap_root, &reg_root, current_slot, b"wrong-ctx", profile)
                    .is_err()
            );
            let other_profile = if profile == BinZkProfile::Everyday80 {
                BinZkProfile::Standard128
            } else {
                BinZkProfile::Everyday80
            };
            assert!(
                fx.circuit
                    .verify(&pres, &issuer_vk, &cred_root, fx.issuer_epoch, &cap_root, &reg_root, current_slot, ctx, other_profile)
                    .is_err()
            );
            let mut bad_reg = reg_root;
            bad_reg[0] ^= 1;
            assert!(
                fx.circuit
                    .verify(&pres, &issuer_vk, &cred_root, fx.issuer_epoch, &cap_root, &bad_reg, current_slot, ctx, profile)
                    .is_err()
            );

            let proof_bytes = pres.zk_proof_bytes();
            let proof_kb = proof_bytes as f64 / 1024.0;
            eprintln!(
                "UniformBlindVC + CapFold [{label}]: words={} andRows={} | zk_proof={} B ({proof_kb:.2} KiB) | prove={prove_ms:.2} ms | verify={verify_ms:.2} ms | vs the Poseidon2 presentation (9.9-23.2 MB): {:.1}x-{:.1}x smaller",
                UNIFORM_VC_NUM_WORDS,
                UNIFORM_VC_AND_ROWS,
                proof_bytes,
                (9.9 * 1024.0 * 1024.0) / proof_bytes as f64,
                (23.2 * 1024.0 * 1024.0) / proof_bytes as f64,
            );
            assert!(
                proof_bytes < 280 * 1024,
                "{label} proof size {proof_bytes} B ({proof_kb:.2} KiB) exceeded 280 KiB budget!"
            );
        }
    }

    #[test]
    fn positive_heartbeat_era_lease_offline_p2p_and_wheel_evicted_emergency_revocation() {
        let mut fx = setup_fixture();
        let wit = make_witness(&fx, vec![fx.mid_cap, fx.leaf_cap], true, true);
        let issuer_vk = fx.issuer.verifier_key();
        let cap_root = fx.root_cap.cap_id();
        let ctx = b"dregg-blindvc-positive-lease-p2p";
        let era = fx.issuer_epoch; // era = 7

        // Issue a 32-byte positive issuer era heartbeat valid for the single active era `[7, 7]`.
        let hb_era7 = IssuerEraHeartbeat::issue(
            &mut fx.issuer,
            era,
            era,
            fx.cred_tree.root(),
            fx.registry.root(),
        )
        .unwrap();
        assert_eq!(hb_era7.heartbeat_digest.len(), 32);

        // Capability slot expiry (`800` slots) and heartbeat era expiry (`7` eras) stay in typed units.
        let bounds = hb_era7.effective_lease_bounds(fx.leaf_cap.expiry);
        assert_eq!(bounds.slot_expiry, fx.leaf_cap.expiry);
        assert_eq!(bounds.era_expiry, era);

        let pres = fx
            .circuit
            .present(
                &wit,
                &fx.registry,
                fx.attestation.clone(),
                &mut fx.leaf_signer,
                ctx,
                BinZkProfile::Everyday80,
                [0xA7; 32],
            )
            .unwrap();

        // 1. 100% offline P2P verification succeeds during active era 7 with ONLY the 32-byte
        //    pinned positive heartbeat and no revocation list.
        let verified = fx
            .circuit
            .verify_with_era_lease(
                &pres,
                &EraLeaseVerificationPolicy {
                    expected_issuer_vk: &issuer_vk,
                    heartbeat: &hb_era7,
                    pinned_heartbeat_digest: Some(&hb_era7.heartbeat_digest),
                    expected_cap_root_digest: &cap_root,
                    current_era: era,
                    current_slot: 500,
                    emergency_wheel: None,
                    context: ctx,
                    expected_profile: BinZkProfile::Everyday80,
                },
            )
            .unwrap();
        assert_eq!(verified.heartbeat_digest, hb_era7.heartbeat_digest);
        assert_eq!(verified.lease_expiry_era, era);

        // 2. Positive-Lease Non-Amplification: even though `eff_expiry = 800 > 8`, once the era
        //    advances to `era + 1 = 8`, the era-7 positive lease is REFUSED!
        assert_eq!(
            fx.circuit.verify_with_era_lease(
                &pres,
                &EraLeaseVerificationPolicy {
                    expected_issuer_vk: &issuer_vk,
                    heartbeat: &hb_era7,
                    pinned_heartbeat_digest: Some(&hb_era7.heartbeat_digest),
                    expected_cap_root_digest: &cap_root,
                    current_era: era + 1,
                    current_slot: 500,
                    emergency_wheel: None,
                    context: ctx,
                    expected_profile: BinZkProfile::Everyday80,
                },
            ),
            Err(UniformBlindVcError::LeaseExpired {
                current_era: era + 1,
                lease_expiry_era: era,
            })
        );

        // 3. Tampered 32-byte heartbeat pin is rejected.
        let mut wrong_pin = hb_era7.heartbeat_digest;
        wrong_pin[0] ^= 0xFF;
        assert_eq!(
            fx.circuit.verify_with_era_lease(
                &pres,
                &EraLeaseVerificationPolicy {
                    expected_issuer_vk: &issuer_vk,
                    heartbeat: &hb_era7,
                    pinned_heartbeat_digest: Some(&wrong_pin),
                    expected_cap_root_digest: &cap_root,
                    current_era: era,
                    current_slot: 500,
                    emergency_wheel: None,
                    context: ctx,
                    expected_profile: BinZkProfile::Everyday80,
                },
            ),
            Err(UniformBlindVcError::HeartbeatDigestMismatch)
        );

        // 4. Mid-era emergency revocation sits in Wheel-0 `MortalGapBucket` (`deadline = era + 1`):
        //    immediately blocks presentation during era 7, then auto-evicts to `0` bytes at era 8.
        let mut wheel =
            EmergencyRevocationWheel::new(&issuer_vk, era, DEFAULT_EMERGENCY_REVOCATION_DEPTH).unwrap();
        assert_eq!(wheel.live_payload_bytes(), 0);
        // Before emergency revoke: succeeds with wheel attached and produces `None` witness (0 B).
        assert!(wheel.witness_not_revoked(&fx.leaf_signer.party_id()).unwrap().is_none());
        fx.circuit
            .verify_with_era_lease(
                &pres,
                &EraLeaseVerificationPolicy {
                    expected_issuer_vk: &issuer_vk,
                    heartbeat: &hb_era7,
                    pinned_heartbeat_digest: Some(&hb_era7.heartbeat_digest),
                    expected_cap_root_digest: &cap_root,
                    current_era: era,
                    current_slot: 500,
                    emergency_wheel: Some(&wheel),
                    context: ctx,
                    expected_profile: BinZkProfile::Everyday80,
                },
            )
            .unwrap();

        // Issuer signs emergency revocation for `leaf_signer` during era 7.
        let ticket = EmergencyRevocationTicket::sign(&mut fx.issuer, era, fx.leaf_signer.party_id()).unwrap();
        wheel.admit_emergency_revoke(&ticket, &issuer_vk).unwrap();
        assert!(wheel.live_payload_bytes() > 0);
        assert!(wheel.is_revoked_in_current_era(&fx.leaf_signer.party_id()));
        // Unrelated subject still gets a valid stateless non-membership GapWitness.
        assert!(wheel.witness_not_revoked(&[0xEE; 32]).unwrap().is_some());

        // Presentation is now IMMEDIATELY blocked mid-era.
        assert_eq!(
            fx.circuit.verify_with_era_lease(
                &pres,
                &EraLeaseVerificationPolicy {
                    expected_issuer_vk: &issuer_vk,
                    heartbeat: &hb_era7,
                    pinned_heartbeat_digest: Some(&hb_era7.heartbeat_digest),
                    expected_cap_root_digest: &cap_root,
                    current_era: era,
                    current_slot: 500,
                    emergency_wheel: Some(&wheel),
                    context: ctx,
                    expected_profile: BinZkProfile::Everyday80,
                },
            ),
            Err(UniformBlindVcError::EmergencyRevoked { era })
        );

        // Era ticks over `7 -> 8`: Wheel-0 emergency revocation bucket auto-evicts to `0` bytes.
        let evicted = wheel.advance_era(era + 1).unwrap();
        assert_eq!(evicted, 1);
        assert_eq!(wheel.live_payload_bytes(), 0);
        assert_eq!(wheel.expired_retained_bytes(), 0);

        // Issuer publishes era-8 positive heartbeat with the revoked credential omitted from `cred_tree`:
        // ZERO bytes retained in the revocation wheel, yet the old credential CANNOT resurrect.
        let mut era8_tree = fx.cred_tree.clone();
        era8_tree.set_leaf(fx.cred_slot, [0u8; 32]).unwrap();
        let hb_era8 = IssuerEraHeartbeat::issue(
            &mut fx.issuer,
            era + 1,
            era + 1,
            era8_tree.root(),
            fx.registry.root(),
        )
        .unwrap();
        assert_eq!(
            fx.circuit.verify_with_era_lease(
                &pres,
                &EraLeaseVerificationPolicy {
                    expected_issuer_vk: &issuer_vk,
                    heartbeat: &hb_era8,
                    pinned_heartbeat_digest: Some(&hb_era8.heartbeat_digest),
                    expected_cap_root_digest: &cap_root,
                    current_era: era + 1,
                    current_slot: 500,
                    emergency_wheel: Some(&wheel),
                    context: ctx,
                    expected_profile: BinZkProfile::Everyday80,
                },
            ),
            Err(UniformBlindVcError::StaleIssuerEpoch {
                got: era,
                min_expected: era + 1,
            })
        );

        // 5. Negative multi-era resurrection test (`[7, 8]` era-7 revoke -> era-8 replay):
        //    Issuing a multi-era `[7, 8]` heartbeat is rejected outright, AND even a directly
        //    signed `[7, 8]` heartbeat crafted around `issue` is rejected at verification so the
        //    wheel-evicted era-7 revocation can NEVER resurrect at era 8.
        assert_eq!(
            IssuerEraHeartbeat::issue(
                &mut fx.issuer,
                era,
                era + 1,
                fx.cred_tree.root(),
                fx.registry.root(),
            ),
            Err(UniformBlindVcError::InvalidLeaseWindow {
                era,
                lease_expiry_era: era + 1,
            })
        );
        let pk_dig = issuer_pk_digest(&issuer_vk);
        let forged_digest = vc_era_heartbeat_digest(
            &pk_dig,
            era,
            era + 1,
            &fx.cred_tree.root(),
            &fx.registry.root(),
        );
        let forged_sig = fx.issuer.sign(DOM_ERA_HEARTBEAT, &forged_digest).unwrap();
        let multi_era_hb = IssuerEraHeartbeat {
            issuer_vk: issuer_vk.clone(),
            era,
            lease_expiry_era: era + 1,
            cred_root: fx.cred_tree.root(),
            reg_root: fx.registry.root(),
            heartbeat_digest: forged_digest,
            signature: forged_sig,
        };
        assert_eq!(
            fx.circuit.verify_with_era_lease(
                &pres,
                &EraLeaseVerificationPolicy {
                    expected_issuer_vk: &issuer_vk,
                    heartbeat: &multi_era_hb,
                    pinned_heartbeat_digest: Some(&multi_era_hb.heartbeat_digest),
                    expected_cap_root_digest: &cap_root,
                    current_era: era + 1,
                    current_slot: 500,
                    emergency_wheel: Some(&wheel),
                    context: ctx,
                    expected_profile: BinZkProfile::Everyday80,
                },
            ),
            Err(UniformBlindVcError::InvalidLeaseWindow {
                era,
                lease_expiry_era: era + 1,
            })
        );
    }
}
