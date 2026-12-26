// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared Fiat-Shamir proof of representation. A response sampled from
//! [-M,M] + c*w is kept only inside the common interval [-M+κB,M-κB].
//! The exact client witness checks are separate, in request.rs.
use super::*;

const KAPPA: usize = 23;
const MASK_KEY_BOUND: i64 = 1 << 26;
const MASK_SMUDGE_BOUND: i64 = 1 << 38;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinearProof {
    pub challenge: Signed,
    pub responses: Vec<Signed>,
}

pub(super) enum Relation<'a> {
    Client,
    Seat(&'a Blocks),
}

fn challenge(statement: &[u8; 32], image: &[RingPoly256]) -> Signed {
    let mut buf = Vec::new();
    for p in image {
        buf.extend(p.to_le_bytes());
    }
    let mut raw = [0; 128];
    let mut c = [0; 256];
    let mut count = 0;
    for counter in 0u32.. {
        tshake_into(
            &[b"DRGTOPRF/CHALLENGE/v3", statement, &buf, &counter.to_le_bytes()],
            &mut raw,
        );
        for pair in raw.chunks_exact(2) {
            let pos = usize::from(pair[0]);
            if c[pos] == 0 {
                c[pos] = 1 - 2 * i64::from(pair[1] & 1);
                count += 1;
                if count == KAPPA {
                    return c;
                }
            }
        }
    }
    unreachable!()
}

fn response(mask: &Signed, c: &Signed, w: &Signed) -> Signed {
    let mut s = *mask;
    for (i, &sign) in c.iter().enumerate() {
        if sign == 0 {
            continue;
        }
        for (j, &v) in w.iter().enumerate() {
            if i + j < 256 {
                s[i + j] += sign * v;
            } else {
                s[i + j - 256] -= sign * v;
            }
        }
    }
    s
}

impl Relation<'_> {
    fn bounds(&self, p: &ToprfPublicParams) -> Vec<(i64, i64)> {
        let mut bounds = match self {
            Self::Client => vec![(MASK_KEY_BOUND, 1); 9],
            Self::Seat(_) => {
                let n = p.subshare_vks.iter().filter(|(m, _)| m & 1 != 0).count() as i64;
                // Each seat belongs to C(N-1,t-1) subsets. Scale both sides
                // by that same count, including for quorums with idle seats.
                vec![(MASK_KEY_BOUND * n, n); 9]
            }
        };
        match self {
            Self::Client => bounds.extend([(1 << 43, H_BOUND); 6]),
            Self::Seat(_) => bounds.push((MASK_SMUDGE_BOUND, SMUDGE_BOUND)),
        }
        bounds
    }

    fn apply(&self, p: &ToprfPublicParams, x: &[Signed]) -> Vec<RingPoly256> {
        let v: Vec<_> = x.iter().map(RingPoly256::from_signed).collect();
        match self {
            Self::Client => p
                .blind_product(&v[..3])
                .iter()
                .enumerate()
                .map(|(i, r)| r.add(&v[3 + i]).add(&v[9 + i]))
                .collect(),
            Self::Seat(b) => {
                let mut img = p.public_product(&v[..6], &v[6..9]).to_vec();
                img.push(dot(&b[..], &v[..6]).add(&v[9]));
                img
            }
        }
    }

    pub(super) fn prove(
        &self,
        p: &ToprfPublicParams,
        statement: &[u8; 32],
        w: &[Signed],
        seed: &[u8; 32],
    ) -> Result<LinearProof, ToprfError> {
        let bounds = self.bounds(p);
        if w.len() != bounds.len()
            || w.iter()
                .zip(&bounds)
                .any(|(a, &(_, b))| a.iter().any(|x| x.unsigned_abs() > b as u64))
        {
            return Err(ToprfError::InvalidBlindRequest("witness out of range"));
        }
        for attempt in 0..4u8 {
            let masks = Zeroizing::new(
                bounds
                    .iter()
                    .enumerate()
                    .map(|(i, &(m, _))| bounded(b"DRGTOPRF/MASK/v3", seed, statement, &[attempt, i as u8], m))
                    .collect::<Vec<_>>(),
            );
            let c = challenge(statement, &self.apply(p, &masks));
            let mut s = Zeroizing::new(Vec::with_capacity(w.len()));
            for (mask, a) in masks.iter().zip(w) {
                s.push(response(mask, &c, a));
            }
            if in_range(&s, &bounds) {
                return Ok(LinearProof {
                    challenge: c,
                    responses: std::mem::take(&mut *s),
                });
            }
        }
        Err(ToprfError::RejectionSamplingExhausted)
    }

    pub(super) fn verify(
        &self,
        p: &ToprfPublicParams,
        statement: &[u8; 32],
        target: &[RingPoly256],
        proof: &LinearProof,
    ) -> bool {
        let c = &proof.challenge;
        if !in_range(&proof.responses, &self.bounds(p))
            || c.iter().any(|v| v.unsigned_abs() > 1)
            || c.iter().filter(|&&v| v != 0).count() != KAPPA
        {
            return false;
        }
        let c_poly = RingPoly256::from_signed(c);
        let mut image = self.apply(p, &proof.responses);
        if image.len() != target.len() {
            return false;
        }
        for (v, t) in image.iter_mut().zip(target) {
            *v = v.sub(&c_poly.mul(t));
        }
        challenge(statement, &image) == *c
    }
}

fn in_range(s: &[Signed], bounds: &[(i64, i64)]) -> bool {
    let mut ok = s.len() == bounds.len();
    for (a, &(m, b)) in s.iter().zip(bounds) {
        let limit = (m - KAPPA as i64 * b) as u64;
        for v in a {
            ok &= v.unsigned_abs() <= limit;
        }
    }
    ok
}

/// Uniform bounded masks without modular bias.
pub(super) fn bounded(label: &[u8], seed: &[u8; 32], statement: &[u8; 32], context: &[u8], bound: i64) -> Signed {
    let mut raw = Zeroizing::new([0; 8 * 260]);
    let mut out = [0; 256];
    let span = (2 * bound + 1) as u64;
    let limit = u64::MAX - u64::MAX % span;
    let mut j = 0;
    for count in 0u32.. {
        tshake_into(&[label, seed, statement, context, &count.to_le_bytes()], &mut raw[..]);
        for chunk in raw.chunks_exact(8) {
            let v = u64::from_le_bytes(chunk.try_into().unwrap());
            if v < limit {
                out[j] = (v % span) as i64 - bound;
                j += 1;
                if j == 256 {
                    return out;
                }
            }
        }
    }
    unreachable!()
}
