// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private directory evaluation: tickets, metering and the wire around the
//! rank-twelve function of [`v4`].
//!
//! The reader blinds the hash of a name, proves the request well formed
//! (one circuit proof, [`v4::prove`]) and binds a rate ticket to the request
//! and its proof. Each seat of the quorum spends the ticket and writes that
//! to its log before it verifies the proof, so a request with a bad proof
//! costs its sender the ticket. The seat then answers with its share and a
//! proof of the share. The reader checks every share, unblinds and rounds; a
//! value that the seats' noise could move across a rounding boundary is
//! refused ([`ToprfError::AmbiguousRounding`], about one lookup in
//! 2^24 / seats), and the lookup is made again with a new ticket.
//!
//! Public parameters are pinned by the directory, and a credential is spent
//! separately at each named seat. Provision only the issuer verification pin
//! at each seat and keep its spent log. The private credential includes a
//! signing seed. Never send it to a seat.
//!
//! Test keys only. The parameters rest on lattice estimates (see [`v4`]);
//! there is no reduction for one-more unpredictability. A seat's share proof
//! is a circuit proof that the share is within the seat's noise of the
//! function of its published key ([`v4::ShareProof`]).
//!
//! A request is [`MAX_REQUEST_BYTES`] at most: 24,576 bytes of request, a
//! proof of about 295,000 bytes (its length varies with the positions it
//! opens: 293,944 to 298,984 in the proofs measured) and a ticket.
use crate::{clamp_digest50_open_domain, ct_eq_32, fresh_random_bytes, tshake32, tshake50, tshake_into, NamingError};
use dsig_sheetpan::sorted_gap_nft::Digest50;
use std::collections::{BTreeMap, BTreeSet};
use zeroize::Zeroizing;

#[cfg(test)]
mod tests;
mod ticket;
pub mod v4;

pub use ticket::*;
pub use v4::{PublicParams as ToprfPublicParams, Seat as ToprfSeat, Share as ToprfSeatShare};

pub const TOPRF_MAX_SEATS: usize = v4::MAX_SEATS;
/// The largest request proof a seat reads, and a reader sends.
pub const MAX_PROOF_BYTES: usize = 400_000;
/// The largest share proof a reader and a certifying seat read, and a seat sends.
pub const MAX_SHARE_PROOF_BYTES: usize = 400_000;
/// The largest answer of a seat to a request, which is also what a gateway passes on from a seat:
/// tag, seat, share, commitment, the proof's length and the proof.
pub const MAX_SHARE_BYTES: usize = 8 + 2 + 8 * v4::DEGREE + 32 + 4 + MAX_SHARE_PROOF_BYTES;
/// The largest issuance frame: tag, quorum, name tag, authorization key, commitment, request, the
/// shares of the largest quorum with their proofs, and the issuance proof.
pub const MAX_ISSUE_BYTES: usize = 8
    + 2
    + 32
    + dreggference_wire::mldsa44::MLDSA44_PK_LEN
    + 32
    + 8 * v4::DIM
    + TOPRF_MAX_SEATS * MAX_SHARE_BYTES
    + MAX_PROOF_BYTES;
/// Tag, epoch, request, commitment, proof with its length, ticket.
pub const MAX_REQUEST_BYTES: usize = 16 + 8 * v4::DIM + 32 + 4 + MAX_PROOF_BYTES + BoundRateToken::MAX_BYTES;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ToprfError {
    InvalidCommitteeParams(&'static str),
    InvalidQuorum(&'static str),
    EpochMismatch { expected: u64, got: u64 },
    InvalidBlindRequest(&'static str),
    RateLimitRejected(&'static str),
    CorruptSeatShare { seat_id: u16, reason: &'static str },
    RejectionSamplingExhausted,
    AmbiguousRounding,
    Locator(NamingError),
}

/// A committee dealt from one seed: its public keys and every seat's secrets.
pub struct ToprfCommitteeSetup {
    pub public: ToprfPublicParams,
    pub seats: Vec<ToprfSeat>,
}

impl ToprfCommitteeSetup {
    pub fn deal_deterministic(
        epoch: u64,
        threshold: u16,
        total_seats: u16,
        master_seed: &[u8; 32],
    ) -> Result<Self, ToprfError> {
        let (public, seats) = v4::deal(epoch, threshold, total_seats, master_seed)?;
        Ok(Self { public, seats })
    }
}

/// What a reader sends to each seat of its quorum.
#[derive(Clone, PartialEq, Eq)]
pub struct ToprfBlindRequest {
    pub epoch: u64,
    pub request: v4::ProvenRequest,
    pub rate_token: BoundRateToken,
}

/// What a reader keeps between its request and the seats' shares.
pub struct ToprfBlindState {
    scope: [u8; 32],
    epoch: u64,
    inner: v4::BlindState,
    web: Option<[u8; 32]>,
}

impl ToprfBlindState {
    fn of(p: &ToprfPublicParams, scope: &[u8], input: &[u8], inner: v4::BlindState) -> Self {
        Self {
            scope: v4::scope_tag(scope),
            web: scope.starts_with(b"WEB:").then(|| web_identity(scope, input)),
            epoch: p.epoch(),
            inner,
        }
    }
}

pub struct ToprfUnblindedKeys {
    pub name_key: Digest50,
    /// Opaque preimage of the web key, never the value or AEAD key.
    pub web_tag: Option<Digest50>,
    /// Present only for the GLOBAL scope, after all shares check.
    pub global: Option<GlobalToken>,
    pub k_enc: Zeroizing<[u8; 32]>,
    /// The function's value: one bit per coefficient.
    pub rounded: [u8; v4::OUTPUT_BYTES],
}

/// What a ticket is bound to: the committee and request (`statement`), the
/// commitment and every byte of the proof.
fn request_digest(statement: &[u8; 32], request: &v4::ProvenRequest) -> [u8; 32] {
    tshake32(&[b"DRGTOPRF/REQUEST-DIGEST/v4", statement, &request.c, &request.proof])
}

/// Capability of a blind evaluation. The public index commits to a
/// verification key derived independently from the record encryption key.
/// A proof of possession for this index never shows the OPRF output.
/// A new global registration additionally needs a threshold certificate
/// linking that key to the privately proved output under this committee.
pub struct GlobalToken {
    tag: [u8;32],
    pending: Option<(u16, [u8;32])>,
    certificate: Vec<u8>,
    secret: Zeroizing<[u8; 32]>,
    committee: Digest50,
}

impl GlobalToken {
    const CONTEXT: &'static [u8] = b"DRGNAME/GLOBAL/REGISTER/v1";

    fn signing_key(&self) -> ml_dsa::ExpandedSigningKey<ml_dsa::MlDsa44> {
        ml_dsa::ExpandedSigningKey::from_seed(&ml_dsa::Seed::from(*self.secret))
    }

    fn index(committee: &Digest50, tag: &[u8;32]) -> Digest50 {
        clamp_digest50_open_domain(tshake50(&[b"DRGNAME/GLOBAL/LOCATOR/v2", committee, tag]))
    }

    pub fn name_key(&self) -> Digest50 {
        Self::index(&self.committee, &self.tag)
    }

    pub fn authorize(&self, statement: &Digest50) -> Result<Vec<u8>, ToprfError> {
        if self.certificate.is_empty() { return Err(ToprfError::InvalidQuorum("threshold issuance required")); }
        let sk = self.signing_key();
        let mut proof = sk.verifying_key().encode().to_vec();
        proof.extend_from_slice(&sk.sign_deterministic(statement, Self::CONTEXT).expect("short context").encode());
        proof.extend_from_slice(&self.certificate);
        Ok(proof)
    }

    pub fn verify(p: &ToprfPublicParams, key: &Digest50, statement: &Digest50, proof: &[u8]) -> bool {
        use dreggference_wire::mldsa44::{MLDSA44_PK_LEN, MLDSA44_SIG_LEN, mldsa44_verify};
        let Some((pk, sig)) = proof.split_at_checked(MLDSA44_PK_LEN) else { return false };
        let Some((sig,cert)) = sig.split_at_checked(MLDSA44_SIG_LEN) else { return false };
        v4::issuance::certified(p,key,pk,cert)
            && mldsa44_verify(pk, statement, Self::CONTEXT, sig)
    }
}

fn web_identity(scope: &[u8], handle: &[u8]) -> [u8; 32] {
    tshake32(&[b"DRGNAME/WEB/IDENTITY/v1", &(scope.len() as u64).to_le_bytes(), scope, handle])
}

fn web_key(identity: &[u8; 32], tag: &Digest50) -> Digest50 {
    clamp_digest50_open_domain(tshake50(&[b"DRGNAME/WEB/LOCATOR/v1", identity, tag]))
}

/// A site can authorize keys only under its own locator. Revealing the
/// lookup tag to a verifier does not reveal the independent encryption key.
pub fn web_name_key(origin: &str, handle: &str, tag: &Digest50) -> Digest50 {
    web_key(&web_identity(format!("WEB:{origin}").as_bytes(), handle.as_bytes()), tag)
}

pub struct ToprfClient;

impl ToprfClient {
    /// Supply an independent, private 32-byte seed for every lookup.
    pub fn blind_deterministic(
        p: &ToprfPublicParams,
        scope: &[u8],
        input: &[u8],
        token: RateToken,
        blind_seed: &[u8; 32],
    ) -> Result<(ToprfBlindRequest, ToprfBlindState), ToprfError> {
        let seed = Zeroizing::new(v4::input_seed(scope, input)?);
        let (_, inner) = v4::blind(p, &seed, blind_seed);
        let request = v4::prove(p, &inner, blind_seed)?;
        if request.proof.len() > MAX_PROOF_BYTES {
            // No seat would read it. Blind again with another seed.
            return Err(ToprfError::InvalidBlindRequest("request proof too long"));
        }
        let rate_token = token.bind(p.epoch(), request_digest(&inner.statement, &request))?;
        let state = ToprfBlindState::of(p, scope, input, inner);
        Ok((
            ToprfBlindRequest {
                epoch: p.epoch(),
                request,
                rate_token,
            },
            state,
        ))
    }

    /// The keys of a look-up that was made with `blind_seed`, from the seats' answers to it. Whoever has these can make the keys
    /// again: each share has its proof, for the request that the name and the seed make.
    pub fn again(
        p: &ToprfPublicParams,
        scope: &[u8],
        input: &[u8],
        blind_seed: &[u8; 32],
        seats: &[u16],
        shares: &[ToprfSeatShare],
    ) -> Result<ToprfUnblindedKeys, ToprfError> {
        let seed = Zeroizing::new(v4::input_seed(scope, input)?);
        let (_, inner) = v4::blind(p, &seed, blind_seed);
        Self::unblind(p, &ToprfBlindState::of(p, scope, input, inner), seats, shares)
    }

    pub fn verify_seat_share(
        p: &ToprfPublicParams,
        state: &ToprfBlindState,
        quorum: u16,
        share: &ToprfSeatShare,
    ) -> Result<(), ToprfError> {
        v4::check_share(p, &state.inner, quorum, share)
    }

    pub fn unblind(
        p: &ToprfPublicParams,
        state: &ToprfBlindState,
        seats: &[u16],
        shares: &[ToprfSeatShare],
    ) -> Result<ToprfUnblindedKeys, ToprfError> {
        if p.epoch() != state.epoch {
            return Err(ToprfError::InvalidCommitteeParams("changed parameters"));
        }
        let rounded = v4::unblind(p, &state.inner, seats, shares)?;
        let epoch = state.epoch.to_le_bytes();
        // Both keys hash the scope, the key's epoch and commitment, and the value.
        let under = |tag: &'static [u8]| [tag, &state.scope[..], &epoch[..], &p.key_commit()[..], &rounded[..]];
        let name_key = clamp_digest50_open_domain(tshake50(&under(b"DRGNAME/TOPRF/KEY/v4")));
        let mut k_enc = Zeroizing::new([0; 32]);
        tshake_into(&under(b"DRGNAME/TOPRF/AEAD/v4"), &mut k_enc[..]);
        let global = (state.scope == v4::scope_tag(b"GLOBAL")).then(|| GlobalToken {
            tag: v4::issuance::tag(&rounded),
            pending: None,
            certificate: vec![],
            secret: Zeroizing::new(tshake32(&under(b"DRGNAME/GLOBAL/AUTH/v2"))),
            committee: *p.key_commit(),
        });
        let name_key = global.as_ref().map_or(name_key, GlobalToken::name_key);
        Ok(ToprfUnblindedKeys {
            global,
            web_tag: state.web.map(|_| name_key),
            name_key: state.web.map_or(name_key, |id| web_key(&id, &name_key)),
            k_enc,
            rounded,
        })
    }
}

impl ToprfSeat {
    /// Charge this seat, verify the request and return the seat's share.
    pub fn evaluate_blind(
        &self,
        p: &ToprfPublicParams,
        req: &ToprfBlindRequest,
        seats: &[u16],
        admission: &mut RateTokenAdmission,
    ) -> Result<ToprfSeatShare, ToprfError> {
        self.evaluate_metered(p, req, seats, admission, |_| Ok(()))
    }

    /// Spend the credential on these exact bytes and have `persist` write it
    /// down, then verify the request proof. A persistence failure must stop
    /// service until the operator reopens the log. A request whose proof is
    /// refused has consumed its allowance like a valid one.
    pub fn evaluate_metered(
        &self,
        p: &ToprfPublicParams,
        req: &ToprfBlindRequest,
        seats: &[u16],
        admission: &mut RateTokenAdmission,
        persist: impl FnOnce(&BoundRateToken) -> Result<(), ToprfError>,
    ) -> Result<ToprfSeatShare, ToprfError> {
        let quorum = p.quorum(seats)?;
        if !self.serves(p, quorum) {
            return Err(ToprfError::InvalidQuorum("unprovisioned committee or seat"));
        }
        if req.epoch != p.epoch() {
            return Err(ToprfError::EpochMismatch {
                expected: p.epoch(),
                got: req.epoch,
            });
        }
        let bad = ToprfError::InvalidBlindRequest("invalid request proof");
        if req.request.proof.len() > MAX_PROOF_BYTES {
            return Err(bad);
        }
        let digest = request_digest(&p.statement(&req.request.b[..]), &req.request);
        admission.spend(&req.rate_token, self.id, quorum, digest)?;
        persist(&req.rate_token)?;
        let verified = v4::VerifiedRequest::from_proof(p, &req.request).map_err(|_| bad)?;
        let entropy = fresh_random_bytes::<32>().map_err(ToprfError::Locator)?;
        self.share(p, quorum, &verified, &entropy)
    }
}
