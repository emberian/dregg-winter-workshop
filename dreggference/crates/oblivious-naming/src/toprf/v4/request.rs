// SPDX-License-Identifier: AGPL-3.0-or-later
//! The relation a reader proves about its request, and the public inputs
//! of that proof, computed the same way by the reader and by a seat.
//!
//! The reader knows a seed and ternary `r`, `e` with `B = A r + e + H(seed)`
//! modulo 2^64. It commits to them and to the carries `T` of
//! `B - M r - (H + e) = 2^64 T`, where `M` is the integer matrix of `A`
//! with centred coefficients. One challenge `lambda` in [0, 2^128)^3072 is
//! drawn from the commitment, and the relation is the single equation
//! `sum_i lambda_i (w0_i + 2^64 T'_i) + sum_j mu_j r_j = rho` modulo 2^192
//! with `mu = M^T lambda` and `rho = sum_i lambda_i (B_i + 2^64 * 128)`.
//! A commitment whose values miss the request modulo 2^64 in some
//! coordinate satisfies it for at most one value of that coordinate's
//! challenge.
use super::*;

const CODE_BITS: usize = 4;
const CARRY_OFFSET: i128 = 128;
const CHUNK_WORDS: usize = 11;

/// An integer modulo 2^192, little-endian limbs.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct U192(pub [u64; 3]);

impl U192 {
    fn add(self, o: Self) -> Self {
        let mut out = [0u64; 3];
        let mut carry = 0u128;
        for k in 0..3 {
            let s = u128::from(self.0[k]) + u128::from(o.0[k]) + carry;
            out[k] = s as u64;
            carry = s >> 64;
        }
        Self(out)
    }

    fn neg(self) -> Self {
        Self(self.0.map(|v| !v)).add(Self([1, 0, 0]))
    }

    fn shl64(self) -> Self {
        Self([0, self.0[0], self.0[1]])
    }

    /// `l * a` for a 128-bit `l` and a 64-bit `a`: the product is below 2^192.
    fn product(l: u128, a: u64) -> Self {
        let lo = u128::from(l as u64) * u128::from(a);
        let hi = u128::from((l >> 64) as u64) * u128::from(a);
        let mid = (lo >> 64) + u128::from(hi as u64);
        Self([lo as u64, mid as u64, ((hi >> 64) + (mid >> 64)) as u64])
    }
}

/// What the reader commits to. `xi[i]` codes coordinate `i` of `r` in bits
/// 0 and 1 (nonzero, negative) and of `e` in bits 2 and 3 (plus, minus);
/// `tb[i]` is the carry of coordinate `i` plus 128.
pub struct RequestWitness {
    pub(super) seed: Zeroizing<[u8; 32]>,
    pub(super) xi: Zeroizing<Vec<u64>>,
    pub(super) tb: Zeroizing<Vec<u64>>,
}

fn coefficient(crs: &[Poly], i: usize, j: usize) -> i128 {
    // Row i = (p, c) and column j = (q, d) of the map r -> A r: coefficient
    // (c - d) mod 256 of A[p][q], negated when the product wraps past X^256.
    let (p, c) = (i / DEGREE, i % DEGREE);
    let (q, d) = (j / DEGREE, j % DEGREE);
    let a = i128::from(crs[RANK * p + q][(c + DEGREE - d) % DEGREE] as i64);
    if d <= c {
        a
    } else {
        -a
    }
}

impl RequestWitness {
    /// The opening of a request made by [`blind`]. Fails (with probability
    /// far below 2^-60) when a carry leaves [-128, 127]; blind again then.
    pub fn of(p: &PublicParams, state: &BlindState) -> Result<Self, ToprfError> {
        let h = Zeroizing::new(*hash_to_ring(&state.seed));
        let mut xi = Zeroizing::new(vec![0u64; DIM]);
        let mut tb = Zeroizing::new(vec![0u64; DIM]);
        for i in 0..DIM {
            let (poly, at) = (i / DEGREE, i % DEGREE);
            let mut mr = 0i128;
            for j in 0..DIM {
                mr += coefficient(&p.crs, i, j) * i128::from(state.r[j / DEGREE][j % DEGREE]);
            }
            let e = state.e[poly][at];
            let w0 = h[poly][at].wrapping_add(e as i64 as u64);
            let rest = i128::from(state.b[poly][at]) - mr - i128::from(w0);
            let carry = (rest >> 64) + CARRY_OFFSET;
            if rest & i128::from(u64::MAX) != 0 || !(0..256).contains(&carry) {
                return Err(ToprfError::RejectionSamplingExhausted);
            }
            let r = state.r[poly][at];
            xi[i] = u64::from(r != 0) | u64::from(r < 0) << 1 | u64::from(e > 0) << 2 | u64::from(e < 0) << 3;
            tb[i] = carry as u64;
        }
        Ok(Self {
            seed: state.seed.clone(),
            xi,
            tb,
        })
    }

    /// A chain of one-block hashes over the seed, the codes packed sixteen
    /// to a word and the carries packed eight to a word.
    pub fn commitment(&self) -> [u8; 32] {
        let mut data = Zeroizing::new(Vec::with_capacity(4 + DIM / 16 + DIM / 8));
        data.extend(self.seed.chunks_exact(8).map(|b| u64::from_le_bytes(b.try_into().unwrap())));
        for codes in self.xi.chunks_exact(64 / CODE_BITS) {
            data.push(codes.iter().enumerate().fold(0, |w, (t, &x)| w | x << (CODE_BITS * t)));
        }
        for carries in self.tb.chunks_exact(8) {
            data.push(carries.iter().enumerate().fold(0, |w, (t, &x)| w | x << (8 * t)));
        }
        let mut h = [0u8; 32];
        for chunk in data.chunks(CHUNK_WORDS) {
            let mut bytes = Zeroizing::new([0u8; 8 * CHUNK_WORDS]);
            for (dst, word) in bytes.chunks_exact_mut(8).zip(chunk) {
                dst.copy_from_slice(&word.to_le_bytes());
            }
            h = tshake32(&[b"DRGTOPRF/CMT/v4", &h, &bytes[..]]);
        }
        h
    }
}

/// The public inputs of the request proof for one request and commitment.
pub struct RequestPublic {
    pub c: [u8; 32],
    pub rho: U192,
    pub lam: Vec<u128>,
    pub mu: Vec<U192>,
}

impl RequestPublic {
    /// For the request `b` of committee `p` and the reader's commitment `c`.
    pub fn derive(p: &PublicParams, b: &Vector, c: &[u8; 32]) -> Self {
        let mut raw = vec![0u8; 16 * DIM];
        tshake_into(&[b"DRGTOPRF/FS/v4", &p.statement(&b[..]), c], &mut raw);
        let lam: Vec<u128> = raw
            .chunks_exact(16)
            .map(|v| u128::from_le_bytes(v.try_into().unwrap()))
            .collect();
        let mut rho = U192::default();
        let mut mu = vec![U192::default(); DIM];
        for i in 0..DIM {
            let l = lam[i];
            rho = rho
                .add(U192::product(l, b[i / DEGREE][i % DEGREE]))
                .add(U192::product(l, CARRY_OFFSET as u64).shl64());
            for j in 0..DIM {
                let a = coefficient(&p.crs, i, j);
                let term = U192::product(l, a.unsigned_abs() as u64);
                mu[j] = mu[j].add(if a < 0 { term.neg() } else { term });
            }
        }
        Self { c: *c, rho, lam, mu }
    }

    /// The words the request circuit takes, in its order: the commitment,
    /// `rho`, two words per `lambda_i`, three per `mu_i`.
    pub fn words(&self) -> Vec<u64> {
        let mut out = Vec::with_capacity(7 + 5 * DIM);
        out.extend(self.c.chunks_exact(8).map(|b| u64::from_le_bytes(b.try_into().unwrap())));
        out.extend(self.rho.0);
        out.extend(self.lam.iter().flat_map(|l| [*l as u64, (*l >> 64) as u64]));
        out.extend(self.mu.iter().flat_map(|m| m.0));
        out
    }

    /// The relation itself, evaluated on an opening.
    pub fn holds(&self, w: &RequestWitness) -> bool {
        let h = Zeroizing::new(*hash_to_ring(&w.seed));
        let mut ok = w.xi.len() == DIM && w.tb.len() == DIM && w.commitment() == self.c;
        let mut sum = U192::default();
        for i in 0..DIM {
            if !ok {
                break;
            }
            let (x, t) = (w.xi[i], w.tb[i]);
            ok &= x < 16 && (x & 2 == 0 || x & 1 == 1) && x & 12 != 12 && t < 256;
            let e = (x >> 2 & 1).wrapping_sub(x >> 3 & 1);
            let w0 = h[i / DEGREE][i % DEGREE].wrapping_add(e);
            let l = self.lam[i];
            sum = sum.add(U192::product(l, w0)).add(U192::product(l, t).shl64());
            if x & 1 == 1 {
                sum = sum.add(if x & 2 == 2 { self.mu[i].neg() } else { self.mu[i] });
            }
        }
        ok && sum == self.rho
    }
}
