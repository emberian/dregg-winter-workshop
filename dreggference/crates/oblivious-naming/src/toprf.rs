// SPDX-License-Identifier: AGPL-3.0-or-later
//! Experimental private directory evaluation over Z_q[X]/(X^256 + 1).
//!
//! The reader blinds six ring elements with a common rank-three secret.
//! Each seat checks both the representation and the encoded input before
//! using a subshare. Public parameters are pinned by the directory, and a
//! credential is spent separately at each named seat. This prototype has
//! no reduction for one-more unpredictability or malicious-seat soundness.
//!
//! The v3 wire format requires a newly committed setup, reissued tickets,
//! and new directory records. Old keys do not open v3 records. Provision
//! only the issuer verification pin at each seat and keep its spent log.
//! The private credential includes a signing seed. Never send it to a seat.
//! Test keys only. The current evaluation scheme has an unresolved
//! key confidentiality issue. Do not enable it on a public listener.
//! A request is up to 14,830,443 bytes before transport framing.
use crate::{
    clamp_digest50_open_domain, ct_eq_32, fresh_random_bytes, tshake32, tshake50, tshake_into, NamingError,
};
use dark_pouw::stream_reinspire::Q_STREAM;
use dsig_sheetpan::sorted_gap_nft::Digest50;
use std::collections::{BTreeMap, BTreeSet};
use zeroize::{Zeroize, Zeroizing};

mod linear;
mod request;
mod setup;
#[cfg(test)]
mod tests;
mod ticket;
pub mod v4;

pub use linear::LinearProof;
use linear::{bounded, Relation};
pub use setup::*;
use setup::{dot, owner};
pub use ticket::*;

pub const TOPRF_RING_D: usize = 256;
pub const TOPRF_RANK: usize = 3;
pub const TOPRF_Q: u64 = Q_STREAM;
pub const TOPRF_P: u64 = 4;
pub const TOPRF_MAX_SEATS: usize = 10;
pub type Signed = [i64; TOPRF_RING_D];
pub type Blocks = Box<[RingPoly256; 2 * TOPRF_RANK]>;
pub(crate) const EXACT_BYTES: usize = request::BYTES;
/// Isolated v3 test traffic, including the largest delegated ticket.
/// Tag, epoch, six ciphertexts, challenge and fifteen response polynomials.
pub const MAX_REQUEST_BYTES: usize = 16 + 22 * TOPRF_RING_D * 8 + EXACT_BYTES + BoundRateToken::MAX_BYTES;
pub(crate) const VK_COMMIT_TAG: &[u8] = b"DRGTOPRF/VK-COMMIT/v3";
const H_BOUND: i64 = (1 << 20) - 1;
const SMUDGE_BOUND: i64 = 4096;

// Short inputs with small keys would all round to zero at the original
// scale. Use a public gain so one output interval spans about 31 signed
// units of H. Account for that same gain in the margin, including wrap.
const GAIN: i64 = TOPRF_Q as i64 / (4 * 31 * H_BOUND);

// Keep the arithmetic, reduction widths and rounding model in agreement.
const _: () = assert!(TOPRF_Q == 288_230_373_735_792_641 && GAIN > 0);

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

// ------------------------------------------------------------------------------------------------
// Exact Arithmetic in `R_q = Z_q[X] / (X^256 + 1)`
// ------------------------------------------------------------------------------------------------

#[inline]
pub(crate) fn add_q(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= TOPRF_Q {
        s - TOPRF_Q
    } else {
        s
    }
}

#[inline]
pub(crate) fn sub_q(a: u64, b: u64) -> u64 {
    if a >= b {
        a - b
    } else {
        TOPRF_Q - (b - a)
    }
}

#[inline]
pub(crate) fn neg_q(a: u64) -> u64 {
    if a == 0 {
        0
    } else {
        TOPRF_Q - a
    }
}

#[inline]
pub(crate) fn mul_q(a: u64, b: u64) -> u64 {
    (((a as u128) * (b as u128)) % (TOPRF_Q as u128)) as u64
}

#[inline]
pub(crate) fn from_signed_q(v: i64) -> u64 {
    let m = (v as i128).rem_euclid(TOPRF_Q as i128);
    m as u64
}

#[inline]
pub(crate) fn center_q(v: u64) -> i64 {
    if v > TOPRF_Q / 2 {
        (v as i128 - TOPRF_Q as i128) as i64
    } else {
        v as i64
    }
}

/// Element of `R_q = Z_q[X] / (X^256 + 1)` in canonical coefficient form (`coeffs[i] < TOPRF_Q`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RingPoly256 {
    pub coeffs: [u64; TOPRF_RING_D],
}

impl RingPoly256 {
    pub const fn zero() -> Self {
        Self {
            coeffs: [0u64; TOPRF_RING_D],
        }
    }

    pub fn is_canonical(&self) -> bool {
        self.coeffs.iter().all(|&c| c < TOPRF_Q)
    }

    pub fn from_signed(src: &[i64; TOPRF_RING_D]) -> Self {
        let mut coeffs = [0u64; TOPRF_RING_D];
        for i in 0..TOPRF_RING_D {
            coeffs[i] = from_signed_q(src[i]);
        }
        Self { coeffs }
    }

    pub fn inf_norm_centered(&self) -> u64 {
        self.coeffs
            .iter()
            .map(|&c| center_q(c).unsigned_abs())
            .max()
            .unwrap_or(0)
    }

    pub fn add(&self, rhs: &Self) -> Self {
        let mut coeffs = [0u64; TOPRF_RING_D];
        for i in 0..TOPRF_RING_D {
            coeffs[i] = add_q(self.coeffs[i], rhs.coeffs[i]);
        }
        Self { coeffs }
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        let mut coeffs = [0u64; TOPRF_RING_D];
        for i in 0..TOPRF_RING_D {
            coeffs[i] = sub_q(self.coeffs[i], rhs.coeffs[i]);
        }
        Self { coeffs }
    }

    pub fn scale_signed(&self, lam: i64) -> Self {
        if lam == 1 {
            return self.clone();
        }
        if lam == -1 {
            let mut coeffs = [0u64; TOPRF_RING_D];
            for i in 0..TOPRF_RING_D {
                coeffs[i] = neg_q(self.coeffs[i]);
            }
            return Self { coeffs };
        }
        let factor = from_signed_q(lam);
        let mut coeffs = [0u64; TOPRF_RING_D];
        for i in 0..TOPRF_RING_D {
            coeffs[i] = mul_q(self.coeffs[i], factor);
        }
        Self { coeffs }
    }

    /// Exact negacyclic product `self * rhs mod (X^256 + 1, TOPRF_Q)`.
    pub fn mul(&self, rhs: &Self) -> Self {
        // Each ordinary convolution sum is below 256*q² < 2^124.
        // Delay reduction and visit every coordinate, including zeros.
        let mut acc = Zeroizing::new([0u128; 512]);
        for (i, &x) in self.coeffs.iter().enumerate() {
            for (j, &y) in rhs.coeffs.iter().enumerate() {
                acc[i + j] += u128::from(x) * u128::from(y);
            }
        }
        let reduce = |v: u128| (v % u128::from(TOPRF_Q)) as u64;
        Self {
            coeffs: std::array::from_fn(|i| sub_q(reduce(acc[i]), reduce(acc[i + 256]))),
        }
    }

    /// Isometric monomial multiplication `((-1)^neg * X^shift) * self mod (X^256 + 1)` (`shift < 256`).
    pub fn mul_monomial(&self, shift: usize, neg: bool) -> Self {
        let s = shift % TOPRF_RING_D;
        let mut out = [0u64; TOPRF_RING_D];
        for i in 0..TOPRF_RING_D {
            let v = if neg { neg_q(self.coeffs[i]) } else { self.coeffs[i] };
            let dst = i + s;
            if dst < TOPRF_RING_D {
                out[dst] = v;
            } else {
                out[dst - TOPRF_RING_D] = neg_q(v);
            }
        }
        Self { coeffs: out }
    }

    /// Exact inverse of [`Self::mul_monomial`] (`||u^{-1}||_1 = 1`: zero noise amplification!).
    pub fn inv_mul_monomial(&self, shift: usize, neg: bool) -> Self {
        let s = shift % TOPRF_RING_D;
        if s == 0 {
            return self.mul_monomial(0, neg);
        }
        // `( (-1)^neg * X^s )^{-1} = (-1)^{neg ^ 1} * X^{256 - s}` since `X^s * (-X^{256-s}) = -X^256 = 1`.
        self.mul_monomial(TOPRF_RING_D - s, !neg)
    }

    pub fn to_le_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(TOPRF_RING_D * 8);
        for &c in &self.coeffs {
            out.extend_from_slice(&c.to_le_bytes());
        }
        out
    }

    /// Round every coefficient via `floor((8 * z + q) / (2 * q)) mod 4` and pack 4 Z_4 symbols per byte (`64 B`).
    pub fn round_and_pack_z4(&self) -> [u8; TOPRF_RING_D / 4] {
        let q = TOPRF_Q as u128;
        let p = TOPRF_P as u128;
        let mut packed = [0u8; TOPRF_RING_D / 4];
        for (i, &z) in self.coeffs.iter().enumerate() {
            let sym = (((2 * p * (z as u128) + q) / (2 * q)) % p) as u8;
            packed[i / 4] |= sym << ((i % 4) * 2);
        }
        packed
    }
}

/// Expand a public CRS entry.
fn expand_uniform_poly(tag: &[u8], parts: &[&[u8]]) -> RingPoly256 {
    let mut raw = vec![0u8; TOPRF_RING_D * 16];
    let mut all = Vec::with_capacity(parts.len() + 1);
    all.push(tag);
    all.extend_from_slice(parts);
    tshake_into(&all, &mut raw);
    let mut coeffs = [0u64; TOPRF_RING_D];
    for i in 0..TOPRF_RING_D {
        let lo = u64::from_le_bytes(raw[16 * i..16 * i + 8].try_into().unwrap()) as u128;
        let hi = u64::from_le_bytes(raw[16 * i + 8..16 * i + 16].try_into().unwrap()) as u128;
        let v = (lo | (hi << 64)) % (TOPRF_Q as u128);
        coeffs[i] = v as u64;
    }
    RingPoly256 { coeffs }
}

impl Zeroize for RingPoly256 {
    fn zeroize(&mut self) {
        self.coeffs.zeroize();
    }
}

fn ternary(seed: &[u8; 32]) -> Signed {
    let mut raw = Zeroizing::new([0; 256]);
    tshake_into(&[b"DRGTOPRF/CBD1/v3", seed], &mut raw[..]);
    std::array::from_fn(|j| i64::from(raw[j] & 1) - i64::from((raw[j] >> 1) & 1))
}

#[derive(Clone, PartialEq, Eq)]
pub struct ToprfBlindRequest {
    pub epoch: u64,
    pub b: Blocks,
    pub proof: LinearProof,
    pub(crate) exact: Vec<u8>,
    pub rate_token: BoundRateToken,
}

pub struct ToprfBlindState {
    pin: Digest50,
    scope: [u8; 32],
    epoch: u64,
    r: Zeroizing<Vec<RingPoly256>>,
    shift: usize,
    neg: bool,
    b: Blocks,
    digest: [u8; 32],
}

impl Drop for ToprfBlindState {
    fn drop(&mut self) {
        self.shift.zeroize();
        self.neg.zeroize();
        self.scope.zeroize();
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ToprfSeatShare {
    pub seat_id: u16,
    pub y_i: RingPoly256,
    pub proof: LinearProof,
}

pub struct ToprfUnblindedKeys {
    pub name_key: Digest50,
    pub k_enc: Zeroizing<[u8; 32]>,
    pub rounded_z4_packed: [u8; 64],
}

fn statement(p: &ToprfPublicParams, b: &Blocks) -> [u8; 32] {
    let mut buf = Vec::with_capacity(6 * 2048);
    for poly in b.iter() {
        buf.extend(poly.to_le_bytes());
    }
    tshake32(&[
        b"DRGTOPRF/REQUEST/v3",
        &p.toprf_key_commit,
        &p.epoch.to_le_bytes(),
        &buf,
    ])
}

fn proof_digest(st: &[u8; 32], proof: &LinearProof) -> [u8; 32] {
    let mut buf = Vec::new();
    for a in std::iter::once(&proof.challenge).chain(&proof.responses) {
        for v in a {
            buf.extend(v.to_le_bytes());
        }
    }
    tshake32(&[b"DRGTOPRF/LINEAR/v3", st, &buf])
}

fn digest(st: &[u8; 32], exact: &[u8]) -> [u8; 32] {
    tshake32(&[b"DRGTOPRF/REQUEST-DIGEST/v3", st, exact])
}

fn eval_statement(request: &[u8; 32], quorum: u16, id: u16, y: &RingPoly256) -> [u8; 32] {
    tshake32(&[
        b"DRGTOPRF/EVAL/v3",
        request,
        &quorum.to_le_bytes(),
        &id.to_le_bytes(),
        &y.to_le_bytes(),
    ])
}

fn guarded_round(y: &RingPoly256, subsets: usize, seats: usize) -> Result<[u8; 64], ToprfError> {
    // Per subset, six e*k products (L1(k) = 128) and three r*e_vk
    // products (at most 256). Undoing the monomial preserves this bound.
    let radius = (subsets as u128 * (6 * 128 + 3 * 256) + seats as u128 * SMUDGE_BOUND as u128) * GAIN as u128;
    let q = u128::from(TOPRF_Q);
    let scaled = y.scale_signed(GAIN);
    let mut safe = true;
    for &z in &scaled.coeffs {
        let rem = (8 * u128::from(z) + q) % (2 * q);
        safe &= 8 * radius <= rem && rem + 8 * radius < 2 * q;
    }
    if !safe {
        return Err(ToprfError::AmbiguousRounding);
    }
    Ok(scaled.round_and_pack_z4())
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
        p.validate()?;
        if scope.is_empty() || !(1..=127).contains(&input.len()) {
            return Err(ToprfError::InvalidBlindRequest("empty scope or invalid handle length"));
        }
        let scope = tshake32(&[b"DRGTOPRF/SCOPE/v3", scope]);
        let x = request::encode(&scope, input);
        let h = request::hash(&x);
        let seed = Zeroizing::new(tshake32(&[
            b"DRGTOPRF/CLIENT/v3",
            blind_seed,
            &p.toprf_key_commit,
            &x[..],
        ]));
        let mono = Zeroizing::new(tshake32(&[b"DRGTOPRF/MONOMIAL/v3", &seed[..]]));
        let (shift, neg) = (usize::from(mono[0]), mono[1] & 1 != 0);
        let short: Zeroizing<[Signed; 9]> = Zeroizing::new(std::array::from_fn(|i| {
            ternary(&tshake32(&[b"DRGTOPRF/SHORT/v3", &seed[..], &[i as u8]]))
        }));
        let r = Zeroizing::new(short[..3].iter().map(RingPoly256::from_signed).collect::<Vec<_>>());
        let mut b = p.blind_product(&r);
        let mut w = Zeroizing::new(short.to_vec());
        for i in 0..6 {
            let m = RingPoly256::from_signed(&h[i]).mul_monomial(shift, neg);
            w.push(m.coeffs.map(center_q));
            b[i] = b[i].add(&m).add(&RingPoly256::from_signed(&short[i + 3]));
        }
        let st = statement(p, &b);
        let proof = Relation::Client.prove(p, &st, &w, &seed)?;
        let linear = proof_digest(&st, &proof);
        let trace = request::witness(&short, shift, neg, &x);
        let exact = request::prove(p, &b, &linear, &seed, &trace);
        let digest = digest(&linear, &exact);
        let rate_token = token.bind(p.epoch, digest)?;
        let state = ToprfBlindState {
            pin: p.toprf_key_commit,
            scope,
            epoch: p.epoch,
            r,
            shift,
            neg,
            b: b.clone(),
            digest,
        };
        Ok((
            ToprfBlindRequest {
                epoch: p.epoch,
                b,
                proof,
                exact,
                rate_token,
            },
            state,
        ))
    }

    pub fn verify_seat_share(
        p: &ToprfPublicParams,
        state: &ToprfBlindState,
        quorum: u16,
        share: &ToprfSeatShare,
    ) -> Result<(), ToprfError> {
        p.validate()?;
        let id = share.seat_id;
        if p.toprf_key_commit != state.pin
            || quorum >> p.total_seats != 0
            || quorum.count_ones() < u32::from(p.threshold)
            || id >= p.total_seats
            || quorum & (1 << id) == 0
            || !share.y_i.is_canonical()
        {
            return Err(ToprfError::CorruptSeatShare {
                seat_id: id,
                reason: "invalid share or context",
            });
        }
        let st = eval_statement(&state.digest, quorum, id, &share.y_i);
        let mut target = p.effective_seat_vk(quorum, id).to_vec();
        target.push(share.y_i.clone());
        if !Relation::Seat(&state.b).verify(p, &st, &target, &share.proof) {
            return Err(ToprfError::CorruptSeatShare {
                seat_id: id,
                reason: "invalid evaluation proof",
            });
        }
        Ok(())
    }

    pub fn unblind(
        p: &ToprfPublicParams,
        state: &ToprfBlindState,
        seats: &[u16],
        shares: &[ToprfSeatShare],
    ) -> Result<ToprfUnblindedKeys, ToprfError> {
        let (quorum, mut pending) = p.canonical_quorum_weights(seats)?;
        if p.epoch != state.epoch || p.toprf_key_commit != state.pin {
            return Err(ToprfError::InvalidCommitteeParams("changed parameters"));
        }
        if shares.len() != pending.len() {
            return Err(ToprfError::InvalidQuorum("missing shares"));
        }
        let mut sum = RingPoly256::zero();
        for share in shares {
            if pending.remove(&share.seat_id).is_none() {
                return Err(ToprfError::InvalidQuorum("unexpected or duplicate response"));
            }
            Self::verify_seat_share(p, state, quorum, share)?;
            sum = sum.add(&share.y_i);
        }
        let unmasked = Zeroizing::new(
            sum.sub(&dot(&state.r, &p.master_pk[..]))
                .inv_mul_monomial(state.shift, state.neg),
        );
        let rounded_z4_packed = guarded_round(&unmasked, p.subshare_vks.len(), shares.len())?;
        let epoch = state.epoch.to_le_bytes();
        let name_key = clamp_digest50_open_domain(tshake50(&[
            b"DRGNAME/TOPRF/KEY/v3",
            &state.scope,
            &epoch,
            &state.pin,
            &rounded_z4_packed,
        ]));
        let mut k_enc = Zeroizing::new([0; 32]);
        tshake_into(
            &[
                b"DRGNAME/TOPRF/AEAD/v3",
                &state.scope,
                &epoch,
                &state.pin,
                &rounded_z4_packed,
            ],
            &mut k_enc[..],
        );
        Ok(ToprfUnblindedKeys {
            name_key,
            k_enc,
            rounded_z4_packed,
        })
    }
}

impl ToprfSeat {
    /// Verify the request and charge this seat before returning its share.
    pub fn evaluate_blind(
        &self,
        p: &ToprfPublicParams,
        req: &ToprfBlindRequest,
        seats: &[u16],
        admission: &mut RateTokenAdmission,
    ) -> Result<ToprfSeatShare, ToprfError> {
        self.evaluate_metered(p, req, seats, admission, |_| Ok(()))
    }

    /// After authenticating the exact bytes, durably charge the credential
    /// before the expensive circuit check. A persistence failure must stop
    /// service until the operator reopens the log. Invalid signed circuits
    /// consume the allowance just like valid ones.
    pub fn evaluate_metered(
        &self,
        p: &ToprfPublicParams,
        req: &ToprfBlindRequest,
        seats: &[u16],
        admission: &mut RateTokenAdmission,
        persist: impl FnOnce(&BoundRateToken) -> Result<(), ToprfError>,
    ) -> Result<ToprfSeatShare, ToprfError> {
        let (quorum, weights) = p.canonical_quorum_weights(seats)?;
        if self.pin != p.toprf_key_commit || !weights.contains_key(&self.id) {
            return Err(ToprfError::InvalidQuorum("unprovisioned committee or seat"));
        }
        if req.epoch != p.epoch {
            return Err(ToprfError::EpochMismatch {
                expected: p.epoch,
                got: req.epoch,
            });
        }
        let bad = ToprfError::InvalidBlindRequest("invalid request proof");
        if !req.b.iter().all(RingPoly256::is_canonical) || req.exact.len() != EXACT_BYTES {
            return Err(bad);
        }
        let st = statement(p, &req.b);
        if !Relation::Client.verify(p, &st, &req.b[..], &req.proof) {
            return Err(bad);
        }
        let linear = proof_digest(&st, &req.proof);
        let digest = digest(&linear, &req.exact);
        admission.spend(&req.rate_token, self.id, quorum, digest)?;
        persist(&req.rate_token)?;
        if !request::verify(p, &req.b, &linear, &req.exact) {
            return Err(bad);
        }
        self.answer(p, quorum, &req.b, &digest)
    }

    fn answer(
        &self,
        p: &ToprfPublicParams,
        quorum: u16,
        b: &Blocks,
        digest: &[u8; 32],
    ) -> Result<ToprfSeatShare, ToprfError> {
        let mut w = Zeroizing::new(vec![[0i64; 256]; 9]);
        for s in &self.subshares {
            if owner(s.subset, quorum) == self.id {
                for (a, z) in w.iter_mut().flatten().zip(s.w.iter().flatten()) {
                    *a += z;
                }
            }
        }
        let seed = fresh_random_bytes::<32>().map_err(ToprfError::Locator)?;
        let context = [self.id.to_le_bytes(), quorum.to_le_bytes()].concat();
        let e = bounded(b"DRGTOPRF/SMUDGE/v3", &seed, digest, &context, SMUDGE_BOUND);
        w.push(e);
        let k = Zeroizing::new(w[..6].iter().map(RingPoly256::from_signed).collect::<Vec<_>>());
        let y_i = dot(&b[..], &k).add(&RingPoly256::from_signed(&e));
        let st = eval_statement(digest, quorum, self.id, &y_i);
        let proof = Relation::Seat(b).prove(p, &st, &w, &seed)?;
        Ok(ToprfSeatShare {
            seat_id: self.id,
            y_i,
            proof,
        })
    }
}
