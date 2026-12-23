// SPDX-License-Identifier: AGPL-3.0-or-later
//! Release of one escrow to one claimant by a `(t, N)` committee, over committed ML-KEM slot keys
//! (`pqtr-sched`).
//!
//! Each seat commits, per epoch, one ML-KEM-1024 key for every slot. A slot is assigned to one
//! [`GateCondition`], and every seat signs the assignment ([`SlotAssignment`]). A sender who holds
//! all of them ([`GateSlot::new`]) seals a payload to any `t` of the seats' keys for that slot. A
//! claimant shows each seat a witness for the condition; the seat checks it, seals its slot seed to
//! the claimant's one-time key ([`SealedRelease`]), and `t` seeds open the payload.
//!
//! - **One slot, one gate.** A slot's seeds open every ciphertext sealed to the slot. Two gates on
//!   one slot would let a claimant of either open both, so a seat assigns a slot once
//!   ([`GateSeat::assign`]) and releases it only for that gate, and the sender requires the
//!   assignment of every seat, not of `t`.
//! - **Who learns what.** The seeds go to the claimant's keys, so an observer of the releases does
//!   not open the payload. (`SecGatedRelease` publishes its condition key: use it when a payload may
//!   become public once the condition holds, never for a bearer secret.) `t` colluding seats open
//!   everything sealed to them, as in any threshold escrow.
//! - **A seat's share is checkable.** A seed is checked against the seat's public commitment, so a
//!   seat has nothing to prove and there is no decryption noise. [`judge_release`] convicts a seat
//!   from its own signed message.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Mutex;

use dregg_authmesh::ConsumedDischarges;
use dsig_field::keccak::TurboShake256;
use dsig_field::rng::XofRng;
use dsig_realcrypto::mlkem1024::{self, CT_BYTES, EK_BYTES, MlKem1024DecapsKey};
pub use pqtr_sched::{Commitment, Kind, Master, PublishedKey, Release, Slot, Tag};
use pqtr_sched::{Access, Epoch, FraudProof};

use crate::authmesh_gate::{
    Admitted, AuthmeshClaim, AuthmeshGate, AuthmeshRefusal, CallAuthenticator, ReleaseRequest,
};
use crate::lwe_estimator::zeroize_bytes;
use crate::pq_adaptor_sig::{
    PqPublicKey, PqSecretKey, PqSignature, sign_with_rng as pq_sign_with_rng, verify as pq_verify,
};
use crate::sec_gated_release::{
    DEFAULT_MAX_TEMPORAL_VDF_STEPS, GateCondition, GatePredicateVerifierFn, GatePredicateWitness,
    GateReleaseError, SeatView, absorb_authmesh_claim, check_presented, claim_nullifier_hasher,
    PAYLOAD_SIV,
};

const TURBOSHAKE_DOMAIN: u8 = 0x1F;

/// What a sender must know of a seat, from an authenticated registry.
#[derive(Clone, Debug)]
pub struct SeatRecord {
    pub commitment: Commitment,
    pub auth_pk: PqPublicKey,
}

/// A seat's signed statement that slot `tag` is for the gate `gate_id` and no other.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlotAssignment {
    pub tag: Tag,
    pub gate_id: [u8; 32],
    pub signature: PqSignature,
}

fn assignment_digest(member: u32, tag: Tag, gate_id: &[u8; 32]) -> [u8; 32] {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRG/GATE-SLOT/ASSIGN/v1");
    h.absorb_u32(member);
    h.absorb(&tag.encode());
    h.absorb(gate_id);
    h.digest32()
}

/// A slot every seat of a committee has assigned to one gate, with the seats' checked slot keys.
pub struct GateSlot {
    tag: Tag,
    gate_id: [u8; 32],
    seats: Vec<SeatRecord>,
    access: Access,
}

impl GateSlot {
    /// Check every seat's slot key against its commitment and every seat's assignment of the slot
    /// to `condition`. `seats[i]` is the seat at leaf `i` of a claimant's one-time key tree.
    pub fn new(
        condition: &GateCondition,
        tag: Tag,
        threshold: usize,
        seats: Vec<(SeatRecord, PublishedKey, SlotAssignment)>,
    ) -> Result<Self, GateReleaseError> {
        condition.validate()?;
        let gate_id = condition.gate_id();
        for (i, (seat, _, assigned)) in seats.iter().enumerate() {
            let digest = assignment_digest(seat.commitment.member, tag, &gate_id);
            if assigned.tag != tag
                || assigned.gate_id != gate_id
                || !pq_verify(&seat.auth_pk, &digest, &assigned.signature)
            {
                return Err(GateReleaseError::SlotNotAssigned { seat: i });
            }
        }
        let members: Vec<_> = seats.iter().map(|(s, k, _)| (s.commitment, k.clone())).collect();
        let access =
            Access::threshold(tag, threshold, &members).map_err(|_| GateReleaseError::InvalidParameters)?;
        Ok(Self { tag, gate_id, seats: seats.into_iter().map(|(s, _, _)| s).collect(), access })
    }

    pub const fn tag(&self) -> Tag {
        self.tag
    }

    pub const fn gate_id(&self) -> &[u8; 32] {
        &self.gate_id
    }

    pub fn seats(&self) -> &[SeatRecord] {
        &self.seats
    }

    /// Seal `payload` to the slot. Encryption is randomized by the operating system.
    pub fn seal(&self, payload: &[u8]) -> Result<Vec<u8>, GateReleaseError> {
        self.access.encrypt(&self.gate_id, payload).map_err(|e| match e {
            pqtr_sched::Error::Random => GateReleaseError::Entropy,
            _ => GateReleaseError::InvalidParameters,
        })
    }

    /// Open a ciphertext with the releases of `t` seats. Releases that do not open their seat's
    /// committed key are skipped.
    pub fn open(&self, ciphertext: &[u8], releases: &[Release]) -> Result<Vec<u8>, GateReleaseError> {
        self.access.decrypt(&self.gate_id, ciphertext, releases).map_err(|e| match e {
            pqtr_sched::Error::InsufficientReleases => GateReleaseError::InsufficientOrInvalidQuorum,
            _ => GateReleaseError::DecryptionFailed,
        })
    }
}

/// How a seat judges witnesses: its clock and its limits.
#[derive(Clone)]
pub struct SeatPolicy {
    /// The seat's current era. A seat without one admits no `Authmesh` claim.
    pub era: Option<u64>,
    pub max_temporal_vdf_steps: u64,
    /// When set, the seat releases only for witnesses this accepts too.
    pub predicate_verifier: Option<GatePredicateVerifierFn>,
}

impl Default for SeatPolicy {
    fn default() -> Self {
        Self { era: None, max_temporal_vdf_steps: DEFAULT_MAX_TEMPORAL_VDF_STEPS, predicate_verifier: None }
    }
}

impl SeatPolicy {
    pub fn at_era(era: u64) -> Self {
        Self { era: Some(era), ..Self::default() }
    }

    fn view<'a>(&'a self, consumed: &'a ConsumedDischarges) -> SeatView<'a> {
        SeatView {
            max_temporal_vdf_steps: self.max_temporal_vdf_steps,
            predicate_verifier: self.predicate_verifier.as_ref(),
            era: self.era,
            consumed,
        }
    }
}

/// The claimant's one-time `ML-KEM-1024` key for one seat, opened to its `eph_root`.
#[derive(Clone, Copy)]
pub struct EphemeralKey<'a> {
    pub eph_root: &'a [u8; 32],
    pub ek: &'a [u8; EK_BYTES],
    pub path: &'a [[u8; 32]],
}

#[derive(Default)]
struct SeatState {
    assigned: BTreeMap<Tag, [u8; 32]>,
    claims: BTreeSet<[u8; 32]>,
    discharges: ConsumedDischarges,
}

impl SeatState {
    fn encode(&self, out: &mut Vec<u8>) {
        out.extend((self.assigned.len() as u64).to_le_bytes());
        for (tag, gate) in &self.assigned {
            out.extend(tag.encode());
            out.extend(gate);
        }
        out.extend((self.claims.len() as u64).to_le_bytes());
        out.extend(self.claims.iter().flatten());
        out.extend((self.discharges.iter().len() as u64).to_le_bytes());
        for (issuer, nonce) in self.discharges.iter() {
            out.extend(issuer.to_le_bytes());
            out.extend(nonce.to_le_bytes());
        }
    }

    /// The state [`Self::encode`] wrote, taken off the front of `bytes`. A repeated entry is refused.
    fn decode(bytes: &mut &[u8]) -> Option<Self> {
        fn word(bytes: &mut &[u8]) -> Option<u64> {
            Some(u64::from_le_bytes(*bytes.split_off(..8)?.as_array()?))
        }
        let mut state = Self::default();
        for _ in 0..word(bytes)? {
            let tag = Tag::decode(bytes.split_off(..Tag::LEN)?).ok()?;
            let gate = *bytes.split_off(..32)?.as_array()?;
            if state.assigned.insert(tag, gate).is_some() {
                return None;
            }
        }
        for _ in 0..word(bytes)? {
            if !state.claims.insert(*bytes.split_off(..32)?.as_array()?) {
                return None;
            }
        }
        let consumed = word(bytes)?;
        let mut keys = BTreeSet::new();
        for _ in 0..consumed {
            if !keys.insert((word(bytes)?, word(bytes)?)) {
                return None;
            }
        }
        state.discharges = keys.into_iter().collect();
        Some(state)
    }
}

/// One seat of the committee: its slot secrets, its signing key and what it has assigned and
/// released. The assignments and claims live in memory. The host writes [`GateSeat::state_bytes`] to
/// durable storage before an assignment or a release leaves it, and restarts the seat with
/// [`GateSeat::restore`]: a seat restarted without them, or with older ones, would assign a slot twice
/// or answer a claim again.
pub struct GateSeat {
    /// The seat's leaf in a claimant's one-time key tree of `n_seats` leaves.
    index: usize,
    n_seats: usize,
    master: Master,
    epoch: Epoch,
    auth_pk: PqPublicKey,
    auth_sk: PqSecretKey,
    state: Mutex<SeatState>,
}

impl GateSeat {
    /// Commit one key per slot in `tags` under `master`, as registry member `index`.
    pub fn new(
        index: usize,
        n_seats: usize,
        master: Master,
        tags: &[Tag],
        (auth_pk, auth_sk): (PqPublicKey, PqSecretKey),
    ) -> Result<Self, GateReleaseError> {
        let member = u32::try_from(index).map_err(|_| GateReleaseError::InvalidParameters)?;
        if index >= n_seats || n_seats > mlkem1024::WIBE_EPH_MAX_SEATS || auth_sk.pk != auth_pk {
            return Err(GateReleaseError::InvalidParameters);
        }
        let epoch = master.commit(member, tags).map_err(|_| GateReleaseError::InvalidParameters)?;
        Ok(Self { index, n_seats, master, epoch, auth_pk, auth_sk, state: Mutex::default() })
    }

    /// [`Self::new`] with what the seat had assigned and released, from [`Self::state_bytes`]. State
    /// of another seat, epoch or committee is refused.
    pub fn restore(
        index: usize,
        n_seats: usize,
        master: Master,
        tags: &[Tag],
        keys: (PqPublicKey, PqSecretKey),
        state: &[u8],
    ) -> Result<Self, GateReleaseError> {
        let mut seat = Self::new(index, n_seats, master, tags, keys)?;
        let mut rest = state
            .strip_prefix(&seat.state_header())
            .ok_or(GateReleaseError::InvalidParameters)?;
        let restored = SeatState::decode(&mut rest).ok_or(GateReleaseError::InvalidParameters)?;
        if !rest.is_empty() || restored.assigned.keys().any(|tag| seat.publish(*tag).is_err()) {
            return Err(GateReleaseError::InvalidParameters);
        }
        seat.state = Mutex::new(restored);
        Ok(seat)
    }

    /// What the seat has assigned and released, for [`Self::restore`]. It holds no secret.
    pub fn state_bytes(&self) -> Result<Vec<u8>, GateReleaseError> {
        let state = self.state.lock().map_err(|_| GateReleaseError::InvalidParameters)?;
        let mut out = self.state_header().to_vec();
        state.encode(&mut out);
        Ok(out)
    }

    fn state_header(&self) -> [u8; 32] {
        let c = self.epoch.commitment();
        let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
        h.absorb(b"DRG/GATE-SLOT/SEAT-STATE/v1");
        h.absorb_u64(self.n_seats as u64);
        h.absorb_u32(c.member);
        h.absorb_u64(c.chain_id);
        h.absorb_u64(c.epoch);
        h.absorb_u32(c.count);
        h.absorb(c.root.as_ref());
        h.absorb(&GatePredicateWitness::vk_anchor_digest(&self.auth_pk));
        h.digest32()
    }

    pub const fn index(&self) -> usize {
        self.index
    }

    pub fn record(&self) -> SeatRecord {
        SeatRecord { commitment: self.epoch.commitment(), auth_pk: self.auth_pk.clone() }
    }

    /// The seat's key for `tag`, with its opening to the seat's commitment.
    pub fn publish(&self, tag: Tag) -> Result<PublishedKey, GateReleaseError> {
        self.epoch.publish(tag).map_err(|_| GateReleaseError::InvalidParameters)
    }

    /// Assign `tag` to `condition` for good and sign it. Repeating an assignment signs it again; a
    /// slot already assigned to another gate is refused.
    pub fn assign(
        &self,
        tag: Tag,
        condition: &GateCondition,
        rng: &mut XofRng,
    ) -> Result<SlotAssignment, GateReleaseError> {
        condition.validate()?;
        self.publish(tag)?;
        let gate_id = condition.gate_id();
        {
            let mut state = self.state.lock().map_err(|_| GateReleaseError::InvalidParameters)?;
            if *state.assigned.entry(tag).or_insert(gate_id) != gate_id {
                return Err(GateReleaseError::SlotNotAssigned { seat: self.index });
            }
        }
        let digest = assignment_digest(self.epoch.commitment().member, tag, &gate_id);
        let signature =
            pq_sign_with_rng(&self.auth_sk, &digest, rng).map_err(|_| GateReleaseError::InvalidParameters)?;
        Ok(SlotAssignment { tag, gate_id, signature })
    }

    /// Check `witness` for `condition` and seal this seat's release of `tag` to the claimant's
    /// one-time key.
    pub fn release(
        &self,
        policy: &SeatPolicy,
        condition: &GateCondition,
        witness: &GatePredicateWitness,
        tag: Tag,
        to: EphemeralKey<'_>,
        rng: &mut XofRng,
    ) -> Result<SealedRelease, GateReleaseError> {
        let gate_id = self.assigned_gate(tag, condition)?;
        let admitted = witness.check(
            policy.view(&self.consumed()?),
            condition,
            ReleaseRequest::Slot { eph_root: to.eph_root, slot: &tag.encode() },
        )?;
        let claim = witness.claim_nullifier(condition, to.eph_root);
        self.release_checked(gate_id, tag, claim, admitted.as_ref(), to, rng)
    }

    /// [`Self::release`] for a claim on an `Authmesh` gate checked with the seat's own
    /// authenticator, which must hold the gate's root key. A folded presentation comes this way.
    #[allow(clippy::too_many_arguments)]
    pub fn release_presented<A: CallAuthenticator>(
        &self,
        policy: &SeatPolicy,
        gate: &AuthmeshGate,
        auth: &A,
        claim: &AuthmeshClaim<A::Folded>,
        tag: Tag,
        to: EphemeralKey<'_>,
        rng: &mut XofRng,
    ) -> Result<SealedRelease, GateReleaseError> {
        let gate_id = self.assigned_gate(tag, &GateCondition::AuthmeshPolicy(*gate))?;
        let admitted = check_presented(
            policy.view(&self.consumed()?),
            gate,
            &gate_id,
            auth,
            claim,
            ReleaseRequest::Slot { eph_root: to.eph_root, slot: &tag.encode() },
        )?;
        let mut h = claim_nullifier_hasher(&gate_id, to.eph_root);
        absorb_authmesh_claim(&mut h, claim);
        self.release_checked(gate_id, tag, h.digest32(), Some(&admitted), to, rng)
    }

    fn consumed(&self) -> Result<ConsumedDischarges, GateReleaseError> {
        let state = self.state.lock().map_err(|_| GateReleaseError::InvalidParameters)?;
        Ok(state.discharges.clone())
    }

    fn assigned_gate(&self, tag: Tag, condition: &GateCondition) -> Result<[u8; 32], GateReleaseError> {
        condition.validate()?;
        let gate_id = condition.gate_id();
        let state = self.state.lock().map_err(|_| GateReleaseError::InvalidParameters)?;
        if state.assigned.get(&tag) == Some(&gate_id) {
            Ok(gate_id)
        } else {
            Err(GateReleaseError::SlotNotAssigned { seat: self.index })
        }
    }

    /// Everything that can fail comes before the claim and its one-shot discharges are consumed.
    fn release_checked(
        &self,
        gate_id: [u8; 32],
        tag: Tag,
        claim_nullifier: [u8; 32],
        admitted: Option<&Admitted>,
        to: EphemeralKey<'_>,
        rng: &mut XofRng,
    ) -> Result<SealedRelease, GateReleaseError> {
        if mlkem1024::validate_ek(to.ek).is_err()
            || !mlkem1024::verify_wibe_eph_merkle_proof(to.eph_root, self.index, self.n_seats, to.ek, to.path)
        {
            return Err(GateReleaseError::PredicateUnsatisfied);
        }
        let mut release = self
            .master
            .release(&self.epoch, tag)
            .map_err(|_| GateReleaseError::InvalidParameters)?;
        let encoded = release.encode();
        zeroize_bytes(&mut release.seed);
        let mut encoded = encoded.map_err(|_| GateReleaseError::InvalidParameters)?;
        let sealed = SealedRelease::seal(&self.auth_sk, self.index as u32, gate_id, tag, to, &encoded, rng);
        zeroize_bytes(&mut encoded);
        let sealed = sealed?;

        let mut state = self.state.lock().map_err(|_| GateReleaseError::InvalidParameters)?;
        if state.claims.contains(&claim_nullifier) {
            return Err(GateReleaseError::ReplayOrDuplicateQuery);
        }
        if let Some(admitted) = admitted
            && !admitted.consume(&mut state.discharges)
        {
            return Err(AuthmeshRefusal::DischargeConsumed.into());
        }
        state.claims.insert(claim_nullifier);
        Ok(sealed)
    }
}

/// A seat's slot release, sealed to the claimant's one-time key and signed by the seat.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SealedRelease {
    pub seat: u32,
    pub gate_id: [u8; 32],
    pub tag: Tag,
    pub eph_root: [u8; 32],
    pub ek: [u8; EK_BYTES],
    pub kem_ct: [u8; CT_BYTES],
    pub body: Vec<u8>,
    pub siv: [u8; 32],
    pub signature: PqSignature,
}

impl SealedRelease {
    fn seal(
        auth_sk: &PqSecretKey,
        seat: u32,
        gate_id: [u8; 32],
        tag: Tag,
        to: EphemeralKey<'_>,
        release: &[u8],
        rng: &mut XofRng,
    ) -> Result<Self, GateReleaseError> {
        let mut coins = [0u8; 32];
        rng.fill(&mut coins);
        let sent = mlkem1024::encapsulate_deterministic(to.ek, &coins);
        zeroize_bytes(&mut coins);
        let (kem_ct, mut key) = sent.map_err(|_| GateReleaseError::InvalidParameters)?;
        let header = Self::header(seat, &gate_id, tag, to.eph_root, to.ek, &kem_ct);
        let siv = PAYLOAD_SIV.tag(&key, &header, release);
        let body = PAYLOAD_SIV.xor(&key, &header, &siv, release);
        zeroize_bytes(&mut key);
        let signature = pq_sign_with_rng(auth_sk, &Self::signed_digest(&header, &body, &siv), rng)
            .map_err(|_| GateReleaseError::InvalidParameters)?;
        Ok(Self { seat, gate_id, tag, eph_root: *to.eph_root, ek: *to.ek, kem_ct, body, siv, signature })
    }

    fn header(
        seat: u32,
        gate_id: &[u8; 32],
        tag: Tag,
        eph_root: &[u8; 32],
        ek: &[u8; EK_BYTES],
        kem_ct: &[u8; CT_BYTES],
    ) -> [u8; 32] {
        let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
        h.absorb(b"DRG/GATE-SLOT/RELEASE-HDR/v1");
        h.absorb_u32(seat);
        h.absorb(gate_id);
        h.absorb(&tag.encode());
        h.absorb(eph_root);
        h.absorb(ek);
        h.absorb(kem_ct);
        h.digest32()
    }

    fn signed_digest(header: &[u8; 32], body: &[u8], siv: &[u8; 32]) -> [u8; 32] {
        let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
        h.absorb(b"DRG/GATE-SLOT/RELEASE-SIG/v1");
        h.absorb(header);
        h.absorb_u64(body.len() as u64);
        h.absorb(body);
        h.absorb(siv);
        h.digest32()
    }

    fn own_header(&self) -> [u8; 32] {
        Self::header(self.seat, &self.gate_id, self.tag, &self.eph_root, &self.ek, &self.kem_ct)
    }

    /// Whether `seat` signed this message for `slot`. Nothing in an unsigned one is the seat's.
    pub fn verify_signature(&self, slot: &GateSlot) -> Result<(), GateReleaseError> {
        let claimed_seat = self.seat as usize;
        let seat = slot.seats.get(claimed_seat).ok_or(GateReleaseError::InsufficientOrInvalidQuorum)?;
        let digest = Self::signed_digest(&self.own_header(), &self.body, &self.siv);
        if self.tag != slot.tag
            || self.gate_id != slot.gate_id
            || !pq_verify(&seat.auth_pk, &digest, &self.signature)
        {
            return Err(GateReleaseError::UnauthenticatedPartialShare { claimed_seat });
        }
        Ok(())
    }

    /// Unseal with the claimant's one-time key for this seat and check the release against the
    /// seat's commitment.
    pub fn open(&self, slot: &GateSlot, dk: &MlKem1024DecapsKey) -> Result<Release, GateReleaseError> {
        self.verify_signature(slot)?;
        if dk.encapsulation_key() != &self.ek {
            return Err(GateReleaseError::DecryptionFailed);
        }
        let culprit = self.seat as usize;
        let abort = GateReleaseError::IdentifiableAbort { culprit };
        let header = self.own_header();
        let mut key = dk.decapsulate(&self.kem_ct).map_err(|_| abort.clone())?;
        let mut encoded = PAYLOAD_SIV.xor(&key, &header, &self.siv, &self.body);
        let siv = PAYLOAD_SIV.tag(&key, &header, &encoded);
        zeroize_bytes(&mut key);
        let release = if siv == self.siv { Release::decode(&encoded).ok() } else { None };
        zeroize_bytes(&mut encoded);
        let release = release.ok_or(abort.clone())?;
        let commitment = &slot.seats[culprit].commitment;
        // A seed under the committed leaf that does not generate the committed key is fraud too.
        if release.verify(commitment, slot.tag).is_err() || FraudProof(release.clone()).verify(commitment).is_ok() {
            return Err(abort);
        }
        Ok(release)
    }
}

/// Judge a seat by a message it signed, from the 64-byte seed `d || z` of the claimant's one-time
/// key for that seat: `Ok(true)` convicts it, `Ok(false)` finds the message good. An unsigned
/// message, or a seed that does not generate the key the message is sealed to, is an error and
/// convicts nobody. Revealing the seed shows the court this one release and nothing else.
pub fn judge_release(
    slot: &GateSlot,
    sealed: &SealedRelease,
    eph_seed: &[u8; 64],
    path: &[[u8; 32]],
) -> Result<bool, GateReleaseError> {
    sealed.verify_signature(slot)?;
    let (d, z) = eph_seed.split_at(32);
    let dk = MlKem1024DecapsKey::keygen_from_seed(
        d.try_into().expect("32 bytes"),
        z.try_into().expect("32 bytes"),
    );
    if dk.encapsulation_key() != &sealed.ek
        || !mlkem1024::verify_wibe_eph_merkle_proof(
            &sealed.eph_root,
            sealed.seat as usize,
            slot.seats.len(),
            &sealed.ek,
            path,
        )
    {
        return Err(GateReleaseError::PredicateUnsatisfied);
    }
    match sealed.open(slot, &dk) {
        Ok(_) => Ok(false),
        Err(GateReleaseError::IdentifiableAbort { .. }) => Ok(true),
        Err(e) => Err(e),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::authmesh_gate::{AuthFailure, AuthGrant, CallEvidence, PrincipalGenesis, claim_action};
    use crate::pq_adaptor_sig::PqAdaptorParams;
    use crate::sec_gated_release::tests::{MESH_MAX_ERA, SETTLE, mesh, sample_theorem_gate};
    use dsig_lattice_pcs::ring71::SecurityTier;
    use std::sync::Arc;

    const fn slot(lane: u64) -> Tag {
        Tag::new(Kind::Notarized, Slot { chain_id: 7, epoch: 3, round: lane, outcome: 0 })
    }

    fn seats(rng: &mut XofRng) -> Vec<GateSeat> {
        (0..3)
            .map(|i| {
                let keys =
                    PqSecretKey::keygen_with_rng(PqAdaptorParams::new(SecurityTier::Everyday80), rng).unwrap();
                GateSeat::new(i, 3, Master::generate().unwrap(), &[slot(0), slot(1)], keys).unwrap()
            })
            .collect()
    }

    fn assigned(
        seats: &[GateSeat],
        tag: Tag,
        condition: &GateCondition,
        rng: &mut XofRng,
    ) -> Vec<(SeatRecord, PublishedKey, SlotAssignment)> {
        seats
            .iter()
            .map(|s| (s.record(), s.publish(tag).unwrap(), s.assign(tag, condition, rng).unwrap()))
            .collect()
    }

    fn email_gate(email: &str, eph_root: [u8; 32], rng: &mut XofRng) -> (GateCondition, GatePredicateWitness) {
        let (pk, sk) =
            PqSecretKey::keygen_with_rng(PqAdaptorParams::new(SecurityTier::Everyday80), rng).unwrap();
        let anchor = GatePredicateWitness::vk_anchor_digest(&pk);
        let digest = GatePredicateWitness::email_attestation_digest(&anchor, email, &eph_root, &[]);
        (
            GateCondition::AttestedEmail { email_lc: email.into(), attestor: anchor },
            GatePredicateWitness::EmailAttestation {
                email_lc: email.into(),
                evidence: Vec::new(),
                eph_root,
                attestation: (pk, pq_sign_with_rng(&sk, &digest, rng).unwrap()),
            },
        )
    }

    fn build_test_eph_tree(
        seed_base: u8,
        n_seats: usize,
    ) -> (
        [u8; 32],
        Vec<[u8; 64]>,
        Vec<MlKem1024DecapsKey>,
        Vec<Vec<[u8; 32]>>,
    ) {
        let mut seeds = Vec::with_capacity(n_seats);
        let mut dks = Vec::with_capacity(n_seats);
        let mut leaves = Vec::with_capacity(n_seats.next_power_of_two());
        for j in 0..n_seats {
            let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
            h.absorb(b"DRG/WIBE/TEST-EPH/v1");
            h.absorb(&[seed_base]);
            h.absorb_u32(j as u32);
            let mut s = [0u8; 64];
            h.squeeze(&mut s);
            let d: [u8; 32] = s[..32].try_into().unwrap();
            let z: [u8; 32] = s[32..64].try_into().unwrap();
            let dk = MlKem1024DecapsKey::keygen_from_seed(&d, &z);
            leaves.push(mlkem1024::wibe_eph_leaf_digest(j, dk.encapsulation_key()));
            seeds.push(s);
            dks.push(dk);
        }
        let width = n_seats.next_power_of_two();
        let pad = {
            let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
            h.absorb(b"DRG/WIBE/EPH-PAD/v1");
            h.digest32()
        };
        while leaves.len() < width {
            leaves.push(pad);
        }
        let mut levels = vec![leaves];
        while levels.last().unwrap().len() > 1 {
            let cur = levels.last().unwrap();
            let mut next = Vec::with_capacity(cur.len() / 2);
            for pair in cur.chunks_exact(2) {
                next.push(mlkem1024::wibe_eph_node_digest(&pair[0], &pair[1]));
            }
            levels.push(next);
        }
        let root = levels.last().unwrap()[0];
        let mut paths = Vec::with_capacity(n_seats);
        for j in 0..n_seats {
            let mut path = Vec::with_capacity(levels.len() - 1);
            let mut idx = j;
            for lvl in 0..(levels.len() - 1) {
                path.push(levels[lvl][idx ^ 1]);
                idx >>= 1;
            }
            assert!(mlkem1024::verify_wibe_eph_merkle_proof(
                &root,
                j,
                n_seats,
                dks[j].encapsulation_key(),
                &path
            ));
            paths.push(path);
        }
        (root, seeds, dks, paths)
    }

    /// An identity claim opens through any two seats, only for the keys the receipt names.
    #[test]
    fn two_of_three_seats_release_an_escrow_to_the_keys_the_receipt_names() {
        let mut rng = XofRng::from_seed([0x31; 32]);
        let seats = seats(&mut rng);
        let (eph_root, _, dks, paths) = build_test_eph_tree(0x11, 3);
        let (other_root, _, other_dks, other_paths) = build_test_eph_tree(0x12, 3);
        let (condition, witness) = email_gate("alice@dregg.org", eph_root, &mut rng);
        let gate = GateSlot::new(&condition, slot(0), 2, assigned(&seats, slot(0), &condition, &mut rng)).unwrap();
        let ciphertext = gate.seal(b"claim_seed").unwrap();

        let policy = SeatPolicy::default();
        let thief = EphemeralKey { eph_root: &other_root, ek: other_dks[0].encapsulation_key(), path: &other_paths[0] };
        assert_eq!(
            seats[0].release(&policy, &condition, &witness, slot(0), thief, &mut rng),
            Err(GateReleaseError::PredicateUnsatisfied)
        );
        // The right root with a key that is not at this seat's leaf.
        let misplaced = EphemeralKey { eph_root: &eph_root, ek: dks[1].encapsulation_key(), path: &paths[1] };
        assert_eq!(
            seats[0].release(&policy, &condition, &witness, slot(0), misplaced, &mut rng),
            Err(GateReleaseError::PredicateUnsatisfied)
        );

        let mut ask = |i: usize| {
            let to = EphemeralKey { eph_root: &eph_root, ek: dks[i].encapsulation_key(), path: &paths[i] };
            seats[i].release(&policy, &condition, &witness, slot(0), to, &mut rng)
        };
        let sealed = [ask(0).unwrap(), ask(2).unwrap()];
        assert_eq!(ask(0), Err(GateReleaseError::ReplayOrDuplicateQuery));
        assert_eq!(sealed[0].open(&gate, &dks[1]), Err(GateReleaseError::DecryptionFailed));
        let releases = [sealed[0].open(&gate, &dks[0]).unwrap(), sealed[1].open(&gate, &dks[2]).unwrap()];
        assert_eq!(gate.open(&ciphertext, &releases[..1]), Err(GateReleaseError::InsufficientOrInvalidQuorum));
        assert_eq!(gate.open(&ciphertext, &releases).unwrap(), b"claim_seed");
    }

    /// A slot's seeds open whatever is sealed to it, so it serves one gate: a seat neither assigns
    /// nor releases it for a second, and a sender does not seal without every seat's assignment.
    #[test]
    fn a_slot_serves_one_gate() {
        let mut rng = XofRng::from_seed([0x32; 32]);
        let seats = seats(&mut rng);
        let (ours, _) = sample_theorem_gate(0x21);
        let (theirs, their_witness) = sample_theorem_gate(0x22);
        let good = assigned(&seats, slot(0), &ours, &mut rng);
        assert!(GateSlot::new(&ours, slot(0), 2, good.clone()).is_ok());
        assert_eq!(seats[1].assign(slot(0), &theirs, &mut rng), Err(GateReleaseError::SlotNotAssigned { seat: 1 }));
        // A claimant who satisfies its own gate asks for our slot.
        let (eph_root, _, dks, paths) = build_test_eph_tree(0x13, 3);
        let to = EphemeralKey { eph_root: &eph_root, ek: dks[0].encapsulation_key(), path: &paths[0] };
        assert_eq!(
            seats[0].release(&SeatPolicy::default(), &theirs, &their_witness, slot(0), to, &mut rng),
            Err(GateReleaseError::SlotNotAssigned { seat: 0 })
        );
        // Seat 2 has assigned slot 1 to the other gate; two of three assignments are not enough.
        let elsewhere = seats[2].assign(slot(1), &theirs, &mut rng).unwrap();
        let mut mixed: Vec<_> = seats[..2]
            .iter()
            .map(|s| (s.record(), s.publish(slot(1)).unwrap(), s.assign(slot(1), &ours, &mut rng).unwrap()))
            .collect();
        mixed.push((seats[2].record(), seats[2].publish(slot(1)).unwrap(), elsewhere));
        assert_eq!(GateSlot::new(&ours, slot(1), 2, mixed).err(), Some(GateReleaseError::SlotNotAssigned { seat: 2 }));
        // An assignment signed by another seat, and a key that is not the seat's committed one.
        let mut swapped = good.clone();
        swapped[0].2 = good[1].2.clone();
        assert_eq!(GateSlot::new(&ours, slot(0), 2, swapped).err(), Some(GateReleaseError::SlotNotAssigned { seat: 0 }));
        let mut wrong_key = good.clone();
        wrong_key[0].1.key = good[1].1.key;
        assert_eq!(GateSlot::new(&ours, slot(0), 2, wrong_key).err(), Some(GateReleaseError::InvalidParameters));
    }

    /// A seat that signs a release other than its committed one is convicted by the message; an
    /// honest seat is not, whatever the claimant shows.
    #[test]
    fn a_signed_release_that_misses_the_commitment_convicts_its_seat() {
        let mut rng = XofRng::from_seed([0x33; 32]);
        let seats = seats(&mut rng);
        let (condition, witness) = sample_theorem_gate(0x23);
        let gate = GateSlot::new(&condition, slot(0), 2, assigned(&seats, slot(0), &condition, &mut rng)).unwrap();
        let (eph_root, seeds, dks, paths) = build_test_eph_tree(0x14, 3);
        let to = EphemeralKey { eph_root: &eph_root, ek: dks[0].encapsulation_key(), path: &paths[0] };
        let honest = seats[0].release(&SeatPolicy::default(), &condition, &witness, slot(0), to, &mut rng).unwrap();
        assert_eq!(judge_release(&gate, &honest, &seeds[0], &paths[0]), Ok(false));
        // The claimant alters the message, or shows another key's seed: nobody is convicted.
        let mut altered = honest.clone();
        altered.body[0] ^= 1;
        assert_eq!(
            judge_release(&gate, &altered, &seeds[0], &paths[0]),
            Err(GateReleaseError::UnauthenticatedPartialShare { claimed_seat: 0 })
        );
        assert_eq!(judge_release(&gate, &honest, &seeds[1], &paths[0]), Err(GateReleaseError::PredicateUnsatisfied));

        let mut release = honest.open(&gate, &dks[0]).unwrap();
        release.seed[0] ^= 1;
        let mut forge = |bytes: &[u8]| {
            SealedRelease::seal(&seats[0].auth_sk, 0, condition.gate_id(), slot(0), to, bytes, &mut rng).unwrap()
        };
        for bad in [forge(&release.encode().unwrap()), forge(b"not a release")] {
            assert_eq!(bad.open(&gate, &dks[0]), Err(GateReleaseError::IdentifiableAbort { culprit: 0 }));
            assert_eq!(judge_release(&gate, &bad, &seeds[0], &paths[0]), Ok(true));
        }
    }

    #[test]
    fn a_restarted_seat_keeps_its_assignments_claims_and_discharges() {
        let mut rng = XofRng::from_seed([0x35; 32]);
        let keys = PqSecretKey::keygen_with_rng(PqAdaptorParams::new(SecurityTier::Everyday80), &mut rng).unwrap();
        let tags = [slot(0), slot(1)];
        let master = |b: u8| Master::from_secret([b; 32].into());
        let start = |state: Option<&[u8]>, b: u8, n: usize| match state {
            None => GateSeat::new(0, n, master(b), &tags, keys.clone()),
            Some(bytes) => GateSeat::restore(0, n, master(b), &tags, keys.clone(), bytes),
        };
        let (eph_root, _, dks, paths) = build_test_eph_tree(0x63, 3);
        let to = EphemeralKey { eph_root: &eph_root, ek: dks[0].encapsulation_key(), path: &paths[0] };
        let (condition, witness) = email_gate("a@dregg.net", eph_root, &mut rng);
        let (other, _) = email_gate("b@dregg.net", eph_root, &mut rng);

        let seat = start(None, 7, 3).unwrap();
        seat.assign(slot(0), &condition, &mut rng).unwrap();
        seat.release(&SeatPolicy::default(), &condition, &witness, slot(0), to, &mut rng).unwrap();
        seat.state.lock().unwrap().discharges = [(4, 9), (5, 1)].into_iter().collect();
        let bytes = seat.state_bytes().unwrap();

        let back = start(Some(&bytes), 7, 3).unwrap();
        assert_eq!(back.record().commitment, seat.record().commitment);
        assert_eq!(back.state_bytes().unwrap(), bytes);
        assert_eq!(back.consumed().unwrap(), seat.consumed().unwrap());
        assert_eq!(back.assign(slot(0), &other, &mut rng), Err(GateReleaseError::SlotNotAssigned { seat: 0 }));
        assert_eq!(
            back.release(&SeatPolicy::default(), &condition, &witness, slot(0), to, &mut rng),
            Err(GateReleaseError::ReplayOrDuplicateQuery)
        );
        // The state of another epoch key or committee size, cut short, or with bytes after it.
        let longer = [&bytes[..], &[0]].concat();
        for (state, b, n) in [(&bytes[..], 8, 3), (&bytes, 7, 4), (&bytes[..bytes.len() - 1], 7, 3), (&longer, 7, 3)] {
            assert_eq!(start(Some(state), b, n).err(), Some(GateReleaseError::InvalidParameters));
        }
    }

    #[test]
    fn an_authmesh_gate_releases_only_for_a_presented_grant_at_the_seats_era() {
        let m = mesh();
        let mut rng = XofRng::from_seed([0x34; 32]);
        let seats = seats(&mut rng);
        let condition = GateCondition::AuthmeshPolicy(m.gate);
        let tag = slot(0);
        let gate = GateSlot::new(&condition, tag, 2, assigned(&seats, tag, &condition, &mut rng)).unwrap();
        let ciphertext = gate.seal(b"payer-tagged link").unwrap();
        let (eph_root, _, dks, paths) = build_test_eph_tree(0x61, 3);
        let (other_root, ..) = build_test_eph_tree(0x62, 3);
        let encoded = tag.encode();
        let ours = ReleaseRequest::Slot { eph_root: &eph_root, slot: &encoded };
        let theirs = ReleaseRequest::Slot { eph_root: &other_root, slot: &encoded };
        let other_slot = slot(1).encode();
        let elsewhere_slot = ReleaseRequest::Slot { eph_root: &eph_root, slot: &other_slot };
        let mut ask = |policy: &SeatPolicy, i: usize, gate: &AuthmeshGate, claim: &AuthmeshClaim<core::convert::Infallible>| {
            let to = EphemeralKey { eph_root: &eph_root, ek: dks[i].encapsulation_key(), path: &paths[i] };
            seats[i].release_presented(policy, gate, &m.keys, claim, tag, to, &mut rng)
        };
        let refused = |r: AuthmeshRefusal| Err::<SealedRelease, _>(GateReleaseError::Authmesh(r));
        let now = SeatPolicy::at_era(MESH_MAX_ERA);

        let good = m.claim(m.payee, m.grant(m.payee, SETTLE), CallEvidence::default(), ours);
        // A seat with no era admits no claim.
        assert_eq!(ask(&SeatPolicy::default(), 0, &m.gate, &good), refused(AuthmeshRefusal::NoEra));
        // A seat past the gate's last era. The grant is still live there: the gate decides.
        let long_grant = AuthGrant { expiry_era: MESH_MAX_ERA + 10, ..m.grant(m.payee, SETTLE) };
        let long = m.claim(m.payee, long_grant, CallEvidence::default(), ours);
        let later = SeatPolicy::at_era(MESH_MAX_ERA + 1);
        assert_eq!(ask(&later, 0, &m.gate, &long), refused(AuthmeshRefusal::PolicyNotSatisfied));
        // The auditor presents the payee's link.
        let as_auditor = m.claim(m.auditor, m.grant(m.payee, SETTLE), CallEvidence::default(), ours);
        assert_eq!(ask(&now, 0, &m.gate, &as_auditor), refused(AuthmeshRefusal::Auth(AuthFailure::BadLinkTag)));
        // A grant without the required operation verifies and does not satisfy the gate.
        let read_only = m.claim(m.payee, m.grant(m.payee, 1), CallEvidence::default(), ours);
        assert_eq!(ask(&now, 0, &m.gate, &read_only), refused(AuthmeshRefusal::PolicyNotSatisfied));
        // Claims tagged for another `eph_root` and for another slot.
        for request in [theirs, elsewhere_slot] {
            let elsewhere = m.claim(m.payee, m.grant(m.payee, SETTLE), CallEvidence::default(), request);
            assert_eq!(ask(&now, 0, &m.gate, &elsewhere), refused(AuthmeshRefusal::Auth(AuthFailure::BadCallTag)));
        }
        // A gate pinning a commitment whose index is the payer's but which is not the payer's
        // key: the root is not the principal the seat holds there.
        let mut at_payer = AuthmeshGate { root_commit: PrincipalGenesis::of_key(&[0xB1; 32]).commit(), ..m.gate };
        at_payer.root_commit[..8].copy_from_slice(&m.payer.to_le_bytes());
        assert_eq!(at_payer.root(), m.payer);
        let action = claim_action(&GateCondition::AuthmeshPolicy(at_payer).gate_id(), ours);
        assert_eq!(
            at_payer.check(&m.keys, &good, action, MESH_MAX_ERA, &ConsumedDischarges::default()),
            Err(AuthmeshRefusal::RootKeyNotPinned)
        );
        // A gate that requires no operation is not a condition: no seat checks a claim on it.
        let any_root = AuthmeshGate { required_ops_mask: 0, ..m.gate };
        assert_eq!(ask(&now, 0, &any_root, &good), Err(GateReleaseError::InvalidParameters));
        // A seat with a predicate hook does not take this path.
        let hooked = SeatPolicy { predicate_verifier: Some(Arc::new(|_, _| true)), ..now.clone() };
        assert_eq!(ask(&hooked, 0, &m.gate, &good), refused(AuthmeshRefusal::HookNotConsulted));

        let sealed = [ask(&now, 0, &m.gate, &good).unwrap(), ask(&now, 2, &m.gate, &good).unwrap()];
        // The same claim again at one seat.
        assert_eq!(ask(&now, 0, &m.gate, &good), Err(GateReleaseError::ReplayOrDuplicateQuery));
        let releases = [sealed[0].open(&gate, &dks[0]).unwrap(), sealed[1].open(&gate, &dks[2]).unwrap()];
        assert_eq!(gate.open(&ciphertext, &releases).unwrap(), b"payer-tagged link");
    }
}
