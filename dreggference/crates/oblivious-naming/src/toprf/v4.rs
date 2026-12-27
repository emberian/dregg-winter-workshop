// SPDX-License-Identifier: AGPL-3.0-or-later
//! The directory function over a module of rank 12 on Z_q[X]/(X^256 + 1),
//! q = 2^64: every coefficient is a u64 and every operation wraps.
//!
//! The hash of an input is 3072 uniform 64-bit words of TurboSHAKE256, so a
//! request and what the seats return for it are module-LWE samples under
//! the key, with the seats' noise as the error. The output rounds 256
//! coefficients to one bit each. A coefficient too close to a rounding
//! boundary for the noise bound is refused, never guessed.
//!
//! Lattice estimates (lattice-estimator, Core-SVP 0.292 beta, q = 2^64,
//! ternary secret, dimension 3072): 129 bits for a request and for a
//! verification key (ternary error), 148 bits for what a reader holds
//! after 2^40 lookups (error of deviation 64, below the seats' noise
//! averaged over that many lookups). Dimension 2048 gives 73 bits.
//!
//! This module holds the function, the request relation and the proof of it
//! ([`prove`], [`VerifiedRequest::from_proof`]), and the proof a seat gives
//! of its share ([`ShareProof`]: a circuit proof that the share is within the
//! seat's noise of `<B, K>` for the key the committee published). No seat
//! evaluates a request here unless
//! its proof or its opening has been checked ([`VerifiedRequest`]). Tickets,
//! metering and the wire are the parent module's.
use super::ToprfError;
use crate::{tshake32, tshake50, tshake_into, Digest50};
use dsig_field::rng::XofRng;
use zeroize::Zeroizing;

mod request;
pub(crate) mod issuance;
mod share;
pub mod quorum_sig;
#[cfg(test)]
mod tests;

pub use request::{prove, ProvenRequest, RequestPublic, RequestWitness, U192};
pub use share::{ShareProof, SharePublic, ShareWitness, Signed};

pub const DEGREE: usize = 256;
pub const RANK: usize = 12;
pub const DIM: usize = RANK * DEGREE;
pub const MAX_SEATS: usize = 10;
/// A seat adds four independent uniform draws on [-2^28, 2^28] to a coefficient.
pub const SMUDGE_DRAW: i64 = 1 << 28;
pub const SMUDGE_BOUND: u64 = 4 << 28;
/// How many evaluations one seat may serve under one key: a reader who
/// spends that many on one input knows its value to the seats' deviation
/// over 2^20. The seat's ticket meter counts them.
pub const MAX_EVALUATIONS: u64 = 1 << 40;
pub const OUTPUT_BYTES: usize = DEGREE / 8;

pub type Poly = [u64; DEGREE];
pub type Vector = Box<[Poly; RANK]>;
/// Coefficients in {-1, 0, 1}.
pub type Short = [i8; DEGREE];
type ShortVector = Zeroizing<Vec<Short>>;

const BAD_PARAMS: ToprfError = ToprfError::InvalidCommitteeParams("committee does not match the committed setup");

fn zero() -> Vector {
    Box::new([[0; DEGREE]; RANK])
}

fn add_assign(a: &mut Poly, b: &Poly) {
    for (x, y) in a.iter_mut().zip(b) {
        *x = x.wrapping_add(*y);
    }
}

fn sub_assign(a: &mut Poly, b: &Poly) {
    for (x, y) in a.iter_mut().zip(b) {
        *x = x.wrapping_sub(*y);
    }
}

/// The product modulo X^256 + 1. Every pair of coefficients is visited.
fn mul(a: &Poly, b: &Poly) -> Poly {
    let mut acc = Zeroizing::new([0u64; 2 * DEGREE]);
    for (i, &x) in a.iter().enumerate() {
        for (j, &y) in b.iter().enumerate() {
            acc[i + j] = acc[i + j].wrapping_add(x.wrapping_mul(y));
        }
    }
    std::array::from_fn(|i| acc[i].wrapping_sub(acc[i + DEGREE]))
}

fn lift(s: &Short) -> Poly {
    s.map(|v| v as i64 as u64)
}

fn lift_all(s: &[Short]) -> Zeroizing<Vec<Poly>> {
    Zeroizing::new(s.iter().map(lift).collect())
}

fn inner(u: &[Poly], v: &[Poly]) -> Poly {
    let mut out = [0; DEGREE];
    for (a, b) in u.iter().zip(v) {
        add_assign(&mut out, &mul(a, b));
    }
    out
}

fn expand(tag: &[u8], parts: &[&[u8]]) -> Poly {
    let mut raw = [0u8; 8 * DEGREE];
    let mut all = vec![tag];
    all.extend_from_slice(parts);
    tshake_into(&all, &mut raw);
    std::array::from_fn(|i| u64::from_le_bytes(raw[8 * i..8 * i + 8].try_into().unwrap()))
}

/// Entry (i, j) of the matrix is element `RANK * i + j`.
fn derive_crs(epoch: u64) -> Vec<Poly> {
    (0..RANK * RANK)
        .map(|k| {
            expand(
                b"DRGTOPRF/CRS/v4",
                &[&epoch.to_le_bytes(), &[(k / RANK) as u8, (k % RANK) as u8]],
            )
        })
        .collect()
}

/// `(A r)[i] = sum_j A[i][j] r[j]`.
fn apply(crs: &[Poly], r: &[Poly]) -> Vector {
    let mut out = zero();
    for i in 0..RANK {
        out[i] = inner(&crs[RANK * i..RANK * i + RANK], r);
    }
    out
}

/// `(A^T k)[j] = sum_i A[i][j] k[i]`.
fn apply_transposed(crs: &[Poly], k: &[Poly]) -> Vector {
    let mut out = zero();
    for j in 0..RANK {
        for i in 0..RANK {
            add_assign(&mut out[j], &mul(&crs[RANK * i + j], &k[i]));
        }
    }
    out
}

/// The 3072 coordinates of an input: block j of 17 words is the first 136
/// bytes of TurboSHAKE256 of the tag, the block number and the seed.
pub fn hash_to_ring(seed: &[u8; 32]) -> Vector {
    let mut out = zero();
    let mut block = Zeroizing::new([0u8; 136]);
    for j in 0..DIM.div_ceil(17) {
        tshake_into(&[b"DRGTOPRF/H/v4", &(j as u64).to_le_bytes(), seed], &mut block[..]);
        for t in 0..17 {
            let i = 17 * j + t;
            if i < DIM {
                out[i / DEGREE][i % DEGREE] = u64::from_le_bytes(block[8 * t..8 * t + 8].try_into().unwrap());
            }
        }
    }
    out
}

/// A scope at a fixed width.
pub fn scope_tag(scope: &[u8]) -> [u8; 32] {
    tshake32(&[b"DRGTOPRF/SCOPE/v4", scope])
}

/// The seed of a handle in a scope. The scope is hashed to a fixed width and
/// the handle carries its length, so no two (scope, handle) pairs collide.
pub fn input_seed(scope: &[u8], input: &[u8]) -> Result<[u8; 32], ToprfError> {
    if scope.is_empty() || !(1..=127).contains(&input.len()) {
        return Err(ToprfError::InvalidBlindRequest("empty scope or invalid handle length"));
    }
    let scope = scope_tag(scope);
    let mut x = Zeroizing::new([0u8; 160]);
    x[..32].copy_from_slice(&scope);
    x[32..32 + input.len()].copy_from_slice(input);
    x[159] = input.len() as u8;
    Ok(tshake32(&[b"DRGTOPRF/SEED/v4", &x[..]]))
}

fn ternary(rng: &mut XofRng) -> Short {
    let mut out = [0i8; DEGREE];
    let mut buf = Zeroizing::new([0u8; 64]);
    let mut n = 0;
    while n < DEGREE {
        rng.fill(&mut buf[..]);
        for &b in buf.iter() {
            // 252 = 3 * 84: the accepted bytes are uniform modulo 3.
            if b < 252 && n < DEGREE {
                out[n] = (b % 3) as i8 - 1;
                n += 1;
            }
        }
    }
    out
}

fn ternary_vector(rng: &mut XofRng) -> ShortVector {
    Zeroizing::new((0..RANK).map(|_| ternary(rng)).collect())
}

fn smudge(rng: &mut XofRng) -> Poly {
    std::array::from_fn(|_| {
        let mut sum = 0i64;
        for _ in 0..4 {
            // Uniform on the 2^29 + 1 values of [-2^28, 2^28].
            let v = loop {
                let v = (rng.next_u64() & ((1 << 30) - 1)) as i64;
                if v <= 2 * SMUDGE_DRAW {
                    break v;
                }
            };
            sum += v - SMUDGE_DRAW;
        }
        sum as u64
    })
}

fn subsets(t: u16, n: u16) -> Result<Vec<u16>, ToprfError> {
    if t == 0 || t > n || usize::from(n) > MAX_SEATS {
        return Err(ToprfError::InvalidCommitteeParams("require 1 <= t <= N <= 10"));
    }
    Ok((1u16..1 << n)
        .filter(|m| m.count_ones() == u32::from(n - t + 1))
        .collect())
}

/// The seat of a quorum that answers for a subset: its lowest member there.
fn owner(subset: u16, quorum: u16) -> u16 {
    (subset & quorum).trailing_zeros() as u16
}

/// A committee's public keys. Built only by [`deal`] and
/// [`PublicParams::from_pinned_bytes`], which check it once; no field can
/// be changed afterwards.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublicParams {
    epoch: u64,
    threshold: u16,
    total_seats: u16,
    crs: Vec<Poly>,
    master_pk: Vector,
    subshare_vks: Vec<(u16, Vector)>,
    key_commit: Digest50,
    receipt_keys: Vec<Vec<u8>>,
}

const VK_MAGIC: &[u8; 8] = b"DRGVK004";
const VK_COMMIT_TAG: &[u8] = b"DRGTOPRF/VK-COMMIT/v4";
const VECTOR_BYTES: usize = 8 * DIM;

fn put_vector(out: &mut Vec<u8>, v: &[Poly]) {
    for c in v.iter().flatten() {
        out.extend(c.to_le_bytes());
    }
}

fn read_vector(b: &[u8]) -> Vector {
    let mut v = zero();
    for (c, raw) in v.iter_mut().flatten().zip(b.chunks_exact(8)) {
        *c = u64::from_le_bytes(raw.try_into().unwrap());
    }
    v
}

impl PublicParams {
    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    pub fn threshold(&self) -> u16 {
        self.threshold
    }

    pub fn total_seats(&self) -> u16 {
        self.total_seats
    }

    pub fn key_commit(&self) -> &Digest50 {
        &self.key_commit
    }

    pub fn certifies(&self) -> bool {
        self.receipt_keys.len() == usize::from(self.total_seats) && self.threshold >= 2
    }

    pub fn receipt_keys(&self) -> &[Vec<u8>] {
        &self.receipt_keys
    }

    pub fn subsets(&self) -> usize {
        self.subshare_vks.len()
    }

    /// The matrix is derived from the epoch and is not written.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = VK_MAGIC.to_vec();
        out.extend(self.epoch.to_le_bytes());
        out.extend(self.threshold.to_le_bytes());
        out.extend(self.total_seats.to_le_bytes());
        put_vector(&mut out, &self.master_pk[..]);
        for (mask, vk) in &self.subshare_vks {
            out.extend(mask.to_le_bytes());
            put_vector(&mut out, &vk[..]);
        }
        for pk in &self.receipt_keys { out.extend(pk); }
        out
    }

    pub fn from_pinned_bytes(b: &[u8], pin: &Digest50) -> Option<Self> {
        if b.len() < 20 + VECTOR_BYTES || tshake50(&[VK_COMMIT_TAG, b]) != *pin || &b[..8] != VK_MAGIC {
            return None;
        }
        let epoch = u64::from_le_bytes(b[8..16].try_into().unwrap());
        let threshold = u16::from_le_bytes(b[16..18].try_into().unwrap());
        let total_seats = u16::from_le_bytes(b[18..20].try_into().unwrap());
        let expected = subsets(threshold, total_seats).ok()?;
        let rest = &b[20 + VECTOR_BYTES..];
        let (rest, receipt) = rest.split_at_checked(expected.len() * (2 + VECTOR_BYTES))?;
        // Preserve v4 reads for pre-certificate directories. Their setup
        // cannot accept paid registrations. New pins cover all receipt keys.
        if !receipt.is_empty() && receipt.len() != usize::from(total_seats) * issuance::PK { return None; }
        let receipt_keys: Vec<_> = receipt.chunks_exact(issuance::PK).map(<[u8]>::to_vec).collect();
        if receipt_keys.iter().collect::<std::collections::BTreeSet<_>>().len() != receipt_keys.len() { return None; }
        let master_pk = read_vector(&b[20..20 + VECTOR_BYTES]);
        let mut sum = zero();
        let mut subshare_vks = Vec::with_capacity(expected.len());
        for (mask, entry) in expected.into_iter().zip(rest.chunks_exact(2 + VECTOR_BYTES)) {
            if u16::from_le_bytes(entry[..2].try_into().unwrap()) != mask {
                return None;
            }
            let vk = read_vector(&entry[2..]);
            for (s, v) in sum.iter_mut().zip(vk.iter()) {
                add_assign(s, v);
            }
            subshare_vks.push((mask, vk));
        }
        (sum == master_pk).then(|| Self {
            epoch,
            threshold,
            total_seats,
            crs: derive_crs(epoch),
            master_pk,
            subshare_vks,
            key_commit: *pin,
            receipt_keys,
        })
    }

    /// The bit set of a quorum of at least `threshold` distinct seats.
    pub fn quorum(&self, seats: &[u16]) -> Result<u16, ToprfError> {
        let mut mask = 0u16;
        for &id in seats {
            if id >= self.total_seats || mask & (1 << id) != 0 {
                return Err(ToprfError::InvalidQuorum("invalid or duplicate seat"));
            }
            mask |= 1 << id;
        }
        if seats.len() < usize::from(self.threshold) {
            return Err(ToprfError::InvalidQuorum("invalid quorum size"));
        }
        Ok(mask)
    }

    /// The sum of the keys of the subsets that `seat` answers for in `quorum`.
    pub fn effective_seat_vk(&self, quorum: u16, seat: u16) -> Vector {
        let mut sum = zero();
        for (_, vk) in self.subshare_vks.iter().filter(|(mask, _)| owner(*mask, quorum) == seat) {
            for (s, v) in sum.iter_mut().zip(vk.iter()) {
                add_assign(s, v);
            }
        }
        sum
    }

    pub(super) fn statement(&self, b: &[Poly]) -> [u8; 32] {
        let mut bytes = Vec::with_capacity(VECTOR_BYTES);
        put_vector(&mut bytes, b);
        tshake32(&[
            b"DRGTOPRF/REQUEST/v4",
            &self.key_commit,
            &self.epoch.to_le_bytes(),
            &bytes,
        ])
    }
}

#[derive(Clone)]
struct Subshare {
    subset: u16,
    key: ShortVector,
    /// The error of the subset's verification key: the seat's share proof opens it.
    err: ShortVector,
}

impl Subshare {
    fn vk(&self, crs: &[Poly]) -> Vector {
        let mut vk = apply_transposed(crs, &lift_all(&self.key));
        for (v, e) in vk.iter_mut().zip(self.err.iter()) {
            add_assign(v, &lift(e));
        }
        vk
    }
}

/// One seat's subshares. Provision it to that seat only.
#[derive(Clone)]
pub struct Seat {
    pub(super) id: u16,
    pub(super) pin: Digest50,
    subshares: Vec<Subshare>,
    receipt: Option<Zeroizing<[u8; 32]>>,
}

const SEAT_MAGIC: &[u8; 8] = b"DRGSEC04";

/// Deal a committee from one seed. Every subset of `N - t + 1` seats gets a
/// ternary key that each of its members holds.
pub fn deal(
    epoch: u64,
    threshold: u16,
    total_seats: u16,
    master_seed: &[u8; 32],
) -> Result<(PublicParams, Vec<Seat>), ToprfError> {
    let masks = subsets(threshold, total_seats)?;
    let crs = derive_crs(epoch);
    let root = Zeroizing::new(tshake32(&[
        b"DRGTOPRF/DEAL/v4",
        master_seed,
        &epoch.to_le_bytes(),
        &threshold.to_le_bytes(),
        &total_seats.to_le_bytes(),
    ]));
    let mut master_pk = zero();
    let mut subshare_vks = Vec::with_capacity(masks.len());
    let mut seats: Vec<Seat> = (0..total_seats)
        .map(|id| Seat {
            id,
            pin: [0; 50],
            subshares: Vec::new(),
            receipt: Some(Zeroizing::new(tshake32(&[b"DRGTOPRF/RECEIPT-KEY/v4", &root[..], &id.to_le_bytes()]))),
        })
        .collect();
    for subset in masks {
        let mut rng = XofRng::from_seed(tshake32(&[b"DRGTOPRF/SUB/v4", &root[..], &subset.to_le_bytes()]));
        let key = ternary_vector(&mut rng);
        let err = ternary_vector(&mut rng);
        let sub = Subshare { subset, key, err };
        let vk = sub.vk(&crs);
        for (s, v) in master_pk.iter_mut().zip(vk.iter()) {
            add_assign(s, v);
        }
        subshare_vks.push((subset, vk));
        for seat in seats.iter_mut().filter(|s| subset & (1 << s.id) != 0) {
            seat.subshares.push(sub.clone());
        }
    }
    let mut p = PublicParams {
        epoch,
        threshold,
        total_seats,
        crs,
        master_pk,
        subshare_vks,
        key_commit: [0; 50],
        receipt_keys: seats.iter().map(|s| issuance::public(s.receipt.as_ref().unwrap())).collect(),
    };
    p.key_commit = tshake50(&[VK_COMMIT_TAG, &p.to_bytes()]);
    for seat in &mut seats {
        seat.pin = p.key_commit;
    }
    Ok((p, seats))
}

/// What the reader keeps between its request and the seats' shares.
pub struct BlindState {
    seed: Zeroizing<[u8; 32]>,
    r: ShortVector,
    e: ShortVector,
    b: Vector,
    pin: Digest50,
    pub(super) statement: [u8; 32],
}

/// `B = A r + e + H(seed)` for fresh ternary `r` and `e`. Supply an
/// independent private `blind_seed` for every lookup.
pub fn blind(p: &PublicParams, seed: &[u8; 32], blind_seed: &[u8; 32]) -> (Vector, BlindState) {
    let mut rng = XofRng::from_seed(tshake32(&[b"DRGTOPRF/BLIND/v4", blind_seed, &p.key_commit, seed]));
    let r = ternary_vector(&mut rng);
    let e = ternary_vector(&mut rng);
    let mut b = apply(&p.crs, &lift_all(&r));
    let h = Zeroizing::new(*hash_to_ring(seed));
    for i in 0..RANK {
        add_assign(&mut b[i], &lift(&e[i]));
        add_assign(&mut b[i], &h[i]);
    }
    let state = BlindState {
        seed: Zeroizing::new(*seed),
        r,
        e,
        b: b.clone(),
        pin: p.key_commit,
        statement: p.statement(&b[..]),
    };
    (b, state)
}

/// A request whose opening satisfies the request relation for this
/// committee. A seat evaluates nothing else.
pub struct VerifiedRequest {
    b: Vector,
    statement: [u8; 32],
}

impl VerifiedRequest {
    /// Check an opening directly. The holder of an opening is the reader, so
    /// this is for a party that evaluates its own request and for tests.
    pub fn from_opening(p: &PublicParams, b: &Vector, c: &[u8; 32], w: &RequestWitness) -> Option<Self> {
        RequestPublic::derive(p, b, c).holds(w).then(|| Self {
            b: b.clone(),
            statement: p.statement(&b[..]),
        })
    }
}

/// One seat's answer: its share and the proof of it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Share {
    pub seat_id: u16,
    pub y: Poly,
    pub proof: ShareProof,
}

/// What a share proof is bound to: the request, the quorum, the seat and the share.
fn share_statement(request: &[u8; 32], quorum: u16, id: u16, y: &Poly) -> [u8; 32] {
    let mut bytes = Vec::with_capacity(8 * DEGREE);
    put_vector(&mut bytes, std::slice::from_ref(y));
    tshake32(&[
        b"DRGTOPRF/EVAL/v4",
        request,
        &quorum.to_le_bytes(),
        &id.to_le_bytes(),
        &bytes,
    ])
}

impl Seat {
    pub fn seat_id(&self) -> u16 {
        self.id
    }

    /// Whether this seat holds keys of committee `p` and sits in `quorum`.
    pub fn serves(&self, p: &PublicParams, quorum: u16) -> bool {
        self.pin == p.key_commit && quorum & (1 << self.id) != 0 && quorum.count_ones() >= u32::from(p.threshold)
    }

    /// `y = <B, K> + E` for the sum `K` of the subset keys this seat answers
    /// for in the quorum, with fresh noise `E`, and the proof of it.
    pub fn share(
        &self,
        p: &PublicParams,
        quorum: u16,
        req: &VerifiedRequest,
        entropy: &[u8; 32],
    ) -> Result<Share, ToprfError> {
        if !self.serves(p, quorum) {
            return Err(ToprfError::InvalidQuorum("unprovisioned committee or seat"));
        }
        // The witness of the proof: the sums of keys and of key errors, then the noise.
        let mut w = Zeroizing::new(vec![[0i64; DEGREE]; 2 * RANK + 1]);
        for s in self.subshares.iter().filter(|s| owner(s.subset, quorum) == self.id) {
            for (acc, part) in w.iter_mut().zip(s.key.iter().chain(s.err.iter())) {
                for (a, &v) in acc.iter_mut().zip(part) {
                    *a += i64::from(v);
                }
            }
        }
        let mut rng = XofRng::from_seed(tshake32(&[
            b"DRGTOPRF/SMUDGE/v4",
            entropy,
            &req.statement,
            &self.id.to_le_bytes(),
            &quorum.to_le_bytes(),
        ]));
        let noise = Zeroizing::new(smudge(&mut rng));
        w[2 * RANK] = (*noise).map(|v| v as i64);
        let key = Zeroizing::new(w[..RANK].iter().map(|k| k.map(|v| v as u64)).collect::<Vec<Poly>>());
        let mut y = inner(&req.b[..], &key);
        add_assign(&mut y, &noise);
        let statement = share_statement(&req.statement, quorum, self.id, &y);
        let mut target = p.effective_seat_vk(quorum, self.id).to_vec();
        target.push(y);
        let proof = share::prove(p, &req.b[..], &target, &statement, &w, entropy)?;
        Ok(Share {
            seat_id: self.id,
            y,
            proof,
        })
    }

    /// Provision only this seat. The export contains secrets.
    pub fn export_private(&self) -> Zeroizing<Vec<u8>> {
        let mut out = Zeroizing::new(SEAT_MAGIC.to_vec());
        out.extend(self.pin);
        out.extend(self.id.to_le_bytes());
        for s in &self.subshares {
            out.extend(s.subset.to_le_bytes());
            out.extend(s.key.iter().chain(s.err.iter()).flatten().map(|&v| (v + 1) as u8));
        }
        if let Some(seed) = &self.receipt { out.extend_from_slice(&seed[..]); }
        out
    }

    /// A seat's keys, each checked against the subset's verification key in `p`.
    pub fn from_private(p: &PublicParams, b: &[u8]) -> Option<Self> {
        let head = b.get(..60)?;
        if &head[..8] != SEAT_MAGIC || head[8..58] != p.key_commit {
            return None;
        }
        let id = u16::from_le_bytes([head[58], head[59]]);
        if id >= p.total_seats {
            return None;
        }
        let mut rest = &b[60..];
        let mut subshares = Vec::new();
        for (subset, vk) in p.subshare_vks.iter().filter(|(mask, _)| mask & (1 << id) != 0) {
            let entry = rest.get(..2 + 2 * DIM)?;
            rest = &rest[2 + 2 * DIM..];
            if u16::from_le_bytes([entry[0], entry[1]]) != *subset || entry[2..].iter().any(|&v| v > 2) {
                return None;
            }
            let short = |bytes: &[u8]| -> ShortVector {
                Zeroizing::new(
                    bytes
                        .chunks_exact(DEGREE)
                        .map(|c| std::array::from_fn(|i| c[i] as i8 - 1))
                        .collect(),
                )
            };
            let sub = Subshare {
                subset: *subset,
                key: short(&entry[2..2 + DIM]),
                err: short(&entry[2 + DIM..]),
            };
            if sub.vk(&p.crs) != *vk {
                return None;
            }
            subshares.push(sub);
        }
        let receipt = if let Some(pk) = p.receipt_keys.get(usize::from(id)) {
            let seed = Zeroizing::new(rest.try_into().ok()?);
            if &issuance::public(&seed) != pk { return None; }
            rest = &[];
            Some(seed)
        } else { None };
        rest.is_empty().then_some(Self {
            receipt,
            id,
            pin: p.key_commit,
            subshares,
        })
    }
}

/// Check one seat's share of the request behind `state` in `quorum`.
pub fn check_share(p: &PublicParams, state: &BlindState, quorum: u16, share: &Share) -> Result<(), ToprfError> {
    if state.pin != p.key_commit { return Err(BAD_PARAMS); }
    verify_response(p, &state.b, quorum, share)
}

fn verify_response(p: &PublicParams, b: &Vector, quorum: u16, share: &Share) -> Result<(), ToprfError> {
    let id = share.seat_id;
    let bad = |reason| ToprfError::CorruptSeatShare { seat_id: id, reason };
    if id >= p.total_seats
        || quorum >> p.total_seats != 0
        || quorum & (1 << id) == 0
        || quorum.count_ones() < u32::from(p.threshold)
    {
        return Err(bad("invalid share or context"));
    }
    let statement = share_statement(&p.statement(&b[..]), quorum, id, &share.y);
    let mut target = p.effective_seat_vk(quorum, id).to_vec();
    target.push(share.y);
    if !share::verify(p, &b[..], &target, &statement, &share.proof) {
        return Err(bad("invalid evaluation proof"));
    }
    Ok(())
}

/// The largest distance between what a reader unblinds and the noiseless
/// value: per subset `<e, k>` and `<r, e_vk>` are sums of 3072 products of
/// ternary coefficients each, and each seat adds at most `SMUDGE_BOUND`.
pub const fn radius(subsets: usize, seats: usize) -> u64 {
    subsets as u64 * 2 * DIM as u64 + seats as u64 * SMUDGE_BOUND
}

/// One bit per coefficient: 1 iff the nearest multiple of 2^63 is odd. A
/// coefficient within `radius` of 2^62 or 3 * 2^62 is refused.
fn round(u: &Poly, radius: u64) -> Result<[u8; OUTPUT_BYTES], ToprfError> {
    let mut out = [0u8; OUTPUT_BYTES];
    let mut clear = true;
    for (i, &z) in u.iter().enumerate() {
        let shifted = z.wrapping_add(1 << 62);
        let above = shifted & ((1 << 63) - 1);
        clear &= radius <= above && above < (1 << 63) - radius;
        out[i / 8] |= ((shifted >> 63) as u8) << (i % 8);
    }
    if clear {
        Ok(out)
    } else {
        Err(ToprfError::AmbiguousRounding)
    }
}

/// Check the quorum's shares, sum them, take off `<r, pk>` and round.
pub fn unblind(
    p: &PublicParams,
    state: &BlindState,
    seats: &[u16],
    shares: &[Share],
) -> Result<[u8; OUTPUT_BYTES], ToprfError> {
    let quorum = p.quorum(seats)?;
    if state.pin != p.key_commit {
        return Err(BAD_PARAMS);
    }
    let mut pending = quorum;
    let mut sum = [0u64; DEGREE];
    for share in shares {
        let id = share.seat_id;
        if id >= p.total_seats || pending & (1 << id) == 0 {
            return Err(ToprfError::InvalidQuorum("unexpected or duplicate response"));
        }
        pending &= !(1 << id);
        check_share(p, state, quorum, share)?;
        add_assign(&mut sum, &share.y);
    }
    if pending != 0 {
        return Err(ToprfError::InvalidQuorum("missing shares"));
    }
    let mut u = Zeroizing::new(sum);
    sub_assign(&mut u, &inner(&lift_all(&state.r), &p.master_pk[..]));
    round(&u, radius(p.subshare_vks.len(), shares.len()))
}
