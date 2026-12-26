// SPDX-License-Identifier: AGPL-3.0-or-later
//! A seat's proof that its share was made with the keys the committee
//! published for it.
//!
//! In a quorum a seat answers for some of the subsets it belongs to. With
//! `K` the sum of their keys, `e` the sum of their key errors and `E` the
//! seat's noise, the public values are `vk = A^T K + e` (the sum of those
//! subsets' verification keys) and the share `y = <B, K> + E`, modulo 2^64.
//! The proof is a Fiat-Shamir proof with aborts of a short preimage of
//! `(vk, y)` under that map: a response `mask + c w` is sent only when it
//! lies in an interval that every witness within the stated bounds reaches,
//! so its distribution does not depend on the witness.
//!
//! What it stops is a seat that answers with a key other than its own or
//! with a share that is not near `<B, K>`. No reduction of its soundness to
//! a lattice problem is claimed: two accepting transcripts give a preimage
//! of `(vk, y)` times a difference of challenges, of larger norm.
use super::*;

/// Nonzero coefficients of a challenge.
pub const WEIGHT: usize = 23;
/// The mask of a key or key-error coefficient, for each subset a seat belongs to.
const MASK_KEY: i64 = 1 << 26;
/// The mask of a noise coefficient.
const MASK_NOISE: i64 = 1 << 56;
/// Key, key error, noise.
const PARTS: usize = 2 * RANK + 1;

pub type Signed = [i64; DEGREE];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShareProof {
    pub challenge: Short,
    pub responses: Vec<Signed>,
}

impl ShareProof {
    pub const BYTES: usize = DEGREE + PARTS * 8 * DEGREE;

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(Self::BYTES);
        out.extend(self.challenge.iter().map(|&c| (c + 1) as u8));
        for v in self.responses.iter().flatten() {
            out.extend(v.to_le_bytes());
        }
        out
    }

    /// One encoding per proof: a challenge symbol is 0, 1 or 2.
    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != Self::BYTES || b[..DEGREE].iter().any(|&c| c > 2) {
            return None;
        }
        let challenge = std::array::from_fn(|i| b[i] as i8 - 1);
        let responses = b[DEGREE..]
            .chunks_exact(8 * DEGREE)
            .map(|poly| std::array::from_fn(|i| i64::from_le_bytes(poly[8 * i..8 * i + 8].try_into().unwrap())))
            .collect();
        Some(Self { challenge, responses })
    }
}

/// The mask bound and the witness bound of each part. Every seat belongs to
/// the same number of subsets, and a quorum may leave it fewer to answer for.
fn bounds(p: &PublicParams) -> [(i64, i64); PARTS] {
    let n = p.subshare_vks.iter().filter(|(mask, _)| mask & 1 != 0).count() as i64;
    let mut out = [(MASK_KEY * n, n); PARTS];
    out[PARTS - 1] = (MASK_NOISE, SMUDGE_BOUND as i64);
    out
}

fn lift_signed(s: &Signed) -> Poly {
    s.map(|v| v as u64)
}

/// `(A^T K + e, <B, K> + E)` for `x = (K, e, E)`.
fn image(p: &PublicParams, b: &[Poly], x: &[Signed]) -> Vec<Poly> {
    let lifted: Zeroizing<Vec<Poly>> = Zeroizing::new(x.iter().map(lift_signed).collect());
    let (key, rest) = lifted.split_at(RANK);
    let mut out = apply_transposed(&p.crs, key).to_vec();
    for (v, e) in out.iter_mut().zip(rest) {
        add_assign(v, e);
    }
    let mut y = inner(b, key);
    add_assign(&mut y, &rest[RANK]);
    out.push(y);
    out
}

/// `WEIGHT` signed positions, drawn from the statement and the masks' image.
fn challenge(statement: &[u8; 32], image: &[Poly]) -> Short {
    let mut bytes = Vec::with_capacity(8 * DEGREE * image.len());
    put_vector(&mut bytes, image);
    let mut raw = [0u8; 128];
    let mut c = [0i8; DEGREE];
    let mut count = 0;
    for counter in 0u32.. {
        tshake_into(
            &[b"DRGTOPRF/CHALLENGE/v4", statement, &bytes, &counter.to_le_bytes()],
            &mut raw,
        );
        for pair in raw.chunks_exact(2) {
            let at = usize::from(pair[0]);
            if c[at] == 0 {
                c[at] = 1 - 2 * (pair[1] & 1) as i8;
                count += 1;
                if count == WEIGHT {
                    return c;
                }
            }
        }
    }
    unreachable!()
}

/// `mask + c w` over the integers, modulo X^256 + 1.
fn response(mask: &Signed, c: &Short, w: &Signed) -> Signed {
    let mut s = *mask;
    for (i, &sign) in c.iter().enumerate() {
        if sign == 0 {
            continue;
        }
        for (j, &v) in w.iter().enumerate() {
            if i + j < DEGREE {
                s[i + j] += i64::from(sign) * v;
            } else {
                s[i + j - DEGREE] -= i64::from(sign) * v;
            }
        }
    }
    s
}

fn in_range(s: &[Signed], bounds: &[(i64, i64)]) -> bool {
    let mut ok = s.len() == bounds.len();
    for (a, &(mask, witness)) in s.iter().zip(bounds) {
        let limit = (mask - WEIGHT as i64 * witness) as u64;
        for v in a {
            ok &= v.unsigned_abs() <= limit;
        }
    }
    ok
}

/// Uniform on `[-bound, bound]`, by rejection.
fn bounded(seed: &[u8; 32], statement: &[u8; 32], context: &[u8], bound: i64) -> Signed {
    let mut raw = Zeroizing::new([0u8; 8 * 260]);
    let mut out = [0i64; DEGREE];
    let span = (2 * bound + 1) as u64;
    let limit = u64::MAX - u64::MAX % span;
    let mut j = 0;
    for count in 0u32.. {
        tshake_into(
            &[b"DRGTOPRF/MASK/v4", seed, statement, context, &count.to_le_bytes()],
            &mut raw[..],
        );
        for chunk in raw.chunks_exact(8) {
            let v = u64::from_le_bytes(chunk.try_into().unwrap());
            if v < limit {
                out[j] = (v % span) as i64 - bound;
                j += 1;
                if j == DEGREE {
                    return out;
                }
            }
        }
    }
    unreachable!()
}

/// Prove that `(K, e, E) = w` maps to the seat's key and share for the
/// request `b`. `seed` must be fresh and private.
pub(super) fn prove(
    p: &PublicParams,
    b: &[Poly],
    statement: &[u8; 32],
    w: &[Signed],
    seed: &[u8; 32],
) -> Result<ShareProof, ToprfError> {
    let bounds = bounds(p);
    if w.len() != PARTS
        || w.iter()
            .zip(&bounds)
            .any(|(a, &(_, bound))| a.iter().any(|x| x.unsigned_abs() > bound as u64))
    {
        return Err(ToprfError::InvalidCommitteeParams("share witness out of range"));
    }
    for attempt in 0..8u8 {
        let masks: Zeroizing<Vec<Signed>> = Zeroizing::new(
            bounds
                .iter()
                .enumerate()
                .map(|(i, &(mask, _))| bounded(seed, statement, &[attempt, i as u8], mask))
                .collect(),
        );
        let c = challenge(statement, &image(p, b, &masks));
        let s: Zeroizing<Vec<Signed>> = Zeroizing::new(masks.iter().zip(w).map(|(m, a)| response(m, &c, a)).collect());
        if in_range(&s, &bounds) {
            return Ok(ShareProof {
                challenge: c,
                responses: s.to_vec(),
            });
        }
    }
    Err(ToprfError::RejectionSamplingExhausted)
}

/// Whether `proof` shows a short preimage of `target = (vk, y)` for the request `b`.
pub(super) fn verify(p: &PublicParams, b: &[Poly], statement: &[u8; 32], target: &[Poly], proof: &ShareProof) -> bool {
    let c = &proof.challenge;
    if !in_range(&proof.responses, &bounds(p))
        || c.iter().any(|v| !(-1..=1).contains(v))
        || c.iter().filter(|&&v| v != 0).count() != WEIGHT
        || target.len() != RANK + 1
    {
        return false;
    }
    let c_poly = lift(c);
    let mut image = image(p, b, &proof.responses);
    for (v, t) in image.iter_mut().zip(target) {
        sub_assign(v, &mul(&c_poly, t));
    }
    challenge(statement, &image) == *c
}
