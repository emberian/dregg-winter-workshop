//! Fixed FIPS 202 `Keccak-f[1600]` characteristic-2 layer: `theta + rho + pi` as a single sparse
//! `F_2`-linear wiring map of fan-in 11, additive `iota`, and degree-2 `chi` (`(w0 ^ w2) ^ (w1 * w2)`).

use std::sync::OnceLock;

use dsig_binfield::BinExt;
use dsig_field::keccak::{PI_SRC, RHO};

use crate::layout::{BitsBlock, ROW_VARS, STATE_BITS, round_constant};

/// Marker for the fixed FIPS 202 degree-2 `chi` gate polynomial `(w0 ^ w2) ^ (w1 * w2)`.
pub(crate) struct ChiGate;

/// Precomputed bit-level linear maps for `B = pi(rho(theta(A)))` and shifted `chi` inputs
/// `(W_0, W_1, W_2)` on `0..1600`, evaluated in reverse topological order (`Flock`,
/// Bünz–Rothblum–Wang `arXiv:2607.27491` §4.5) so `A_0^T * e` uses pure XORs across `pi^T`,
/// `rho^T`, and `theta^T`.
pub(crate) struct LinearMaps {
    /// For each `j in 0..1600`, the row index in `t = theta(A)` that `B[j] = pi(rho(t))[j]` reads.
    pub rho_pi_src: [u16; STATE_BITS],
    /// For each `j in 0..1600`, `(x+1)%5`, `(x+2)%5`, `(x+4)%5`, and `(x+3)%5` neighbours in the
    /// same `(y, z)` plane (`prev1[next1[j]] == j`, `prev2[next2[j]] == j`).
    pub next1: [u16; STATE_BITS],
    pub next2: [u16; STATE_BITS],
    pub prev1: [u16; STATE_BITS],
    pub prev2: [u16; STATE_BITS],
}

pub(crate) fn maps() -> &'static LinearMaps {
    static MAPS: OnceLock<LinearMaps> = OnceLock::new();
    MAPS.get_or_init(|| {
        let mut rho_pi_src = [0u16; STATE_BITS];
        let mut next1 = [0u16; STATE_BITS];
        let mut next2 = [0u16; STATE_BITS];
        let mut prev1 = [0u16; STATE_BITS];
        let mut prev2 = [0u16; STATE_BITS];
        for y in 0..5 {
            for x in 0..5 {
                let lane = x + 5 * y;
                let src_lane = PI_SRC[lane];
                let rot = RHO[src_lane] as usize;
                for z in 0..64 {
                    let j = 64 * lane + z;
                    rho_pi_src[j] = (64 * src_lane + (z + 64 - rot) % 64) as u16;
                    next1[j] = (64 * ((x + 1) % 5 + 5 * y) + z) as u16;
                    next2[j] = (64 * ((x + 2) % 5 + 5 * y) + z) as u16;
                    prev1[j] = (64 * ((x + 4) % 5 + 5 * y) + z) as u16;
                    prev2[j] = (64 * ((x + 3) % 5 + 5 * y) + z) as u16;
                }
            }
        }
        LinearMaps { rho_pi_src, next1, next2, prev1, prev2 }
    })
}

impl ChiGate {
    /// Characteristic-2 `chi`: `w0 ^ ((1 ^ w1) * w2) = (w0 ^ w2) ^ (w1 * w2)`.
    #[inline(always)]
    pub(crate) fn eval(w0: BinExt, w1: BinExt, w2: BinExt) -> BinExt {
        (w0 ^ w2) ^ (w1 * w2)
    }

    /// Multilinear extension of the `iota` round constant at `(rx, rb)` (`rx` length 11, `rb` length `m`).
    /// Since `sum_{b in {0,1}^m} eq(rb, b) = 1` over `GF(2^320)`, only the top bit of `rb` enters
    /// when `mixed = true`.
    pub(crate) fn iota_eval(round_idx: usize, mixed: bool, hi_fixed: bool, ej: &[BinExt], rb: &[BinExt]) -> BinExt {
        let sum_rc = |rc: u64| -> BinExt {
            let mut v = rc;
            let mut s = BinExt::ZERO;
            while v != 0 {
                let z = v.trailing_zeros() as usize;
                s ^= ej[z];
                v &= v - 1;
            }
            s
        };
        if mixed {
            let h = *rb.last().expect("mixed batch has >= 1 half bit");
            let lo = sum_rc(round_constant(round_idx, false));
            let hi = sum_rc(round_constant(round_idx, true));
            lo ^ (h * (lo ^ hi))
        } else {
            sum_rc(round_constant(round_idx, hi_fixed))
        }
    }

    /// Prover's 2048-entry wiring vector `K[u] = sum_{m=0..2} gamma^m sum_{j: (j,u)} eq(rj, j)`,
    /// computed via reverse-topological `pi^T -> rho^T -> theta^T` XOR propagation (`Flock` §4.5):
    /// only `3,200` `BinExt` multiplications (`gamma` and `gamma^2` weights) + pure `BinExt` XORs.
    pub(crate) fn wiring_vector(ej: &[BinExt], gamma: BinExt) -> Vec<BinExt> {
        let m = maps();
        let g2 = gamma.square();
        // 1. Fold the three `chi` input shifts `(W_0, W_1, W_2)` onto `B = pi(rho(theta(A)))`:
        //    `W_0[j] = B[j]`, `W_1[j] = B[next1[j]]`, `W_2[j] = B[next2[j]]`, so the adjoint weight
        //    on `B[b]` is `ej[b] ^ gamma * ej[prev1[b]] ^ gamma^2 * ej[prev2[b]]`.
        // 2. Pull back through the bijection `B[b] = T[rho_pi_src[b]]` into `e_t[0..1600]`.
        let mut e_t = [BinExt::ZERO; STATE_BITS];
        for b in 0..STATE_BITS {
            let wb = ej[b] ^ (gamma * ej[m.prev1[b] as usize]) ^ (g2 * ej[m.prev2[b] as usize]);
            e_t[m.rho_pi_src[b] as usize] = wb;
        }
        // 3. Adjoint `theta^T`: forward `T[x, y, z] = A[x, y, z] ^ C[(x+4)%5, z] ^ C[(x+1)%5, (z+63)%64]`
        //    with `C[c, w] = XOR_y A[c, y, w]`, so `K[x, y, z] = e_t[x, y, z] ^ S[(x+1)%5, z] ^ S[(x+4)%5, (z+1)%64]`
        //    where `S[x, z] = XOR_{y=0..4} e_t[x, y, z]`. Zero field multiplications!
        let mut col_sum = [[BinExt::ZERO; 64]; 5];
        for x in 0..5 {
            for y in 0..5 {
                let base = 64 * (x + 5 * y);
                for z in 0..64 {
                    col_sum[x][z] ^= e_t[base + z];
                }
            }
        }
        let mut out = vec![BinExt::ZERO; 1 << ROW_VARS];
        for x in 0..5 {
            let xp1 = (x + 1) % 5;
            let xm1 = (x + 4) % 5;
            for z in 0..64 {
                let d_adj = col_sum[xp1][z] ^ col_sum[xm1][(z + 1) % 64];
                for y in 0..5 {
                    let u = 64 * (x + 5 * y) + z;
                    out[u] = e_t[u] ^ d_adj;
                }
            }
        }
        out
    }

    /// Verifier's `sum_{m=0..2} gamma^m sum_{(j,u)} eq(rj, j) eq(ru, u) = <wiring_vector(ej, gamma), eu>`.
    pub(crate) fn wiring_eval(ej: &[BinExt], eu: &[BinExt], gamma: BinExt) -> BinExt {
        let k = Self::wiring_vector(ej, gamma);
        k[..STATE_BITS]
            .iter()
            .zip(&eu[..STATE_BITS])
            .fold(BinExt::ZERO, |acc, (&ku, &eu_val)| acc ^ (ku * eu_val))
    }
}

/// Compute `B = pi(rho(theta(below)))` for 64 bitsliced instances in one `[u64; 1600]` block.
#[inline]
pub(crate) fn linear_step(below: &BitsBlock) -> BitsBlock {
    let m = maps();
    let mut c = [[0u64; 64]; 5];
    for x in 0..5 {
        for z in 0..64 {
            c[x][z] = below[64 * x + z]
                ^ below[64 * (x + 5) + z]
                ^ below[64 * (x + 10) + z]
                ^ below[64 * (x + 15) + z]
                ^ below[64 * (x + 20) + z];
        }
    }
    let mut t = *below;
    for x in 0..5 {
        let c_prev = (x + 4) % 5;
        let c_next = (x + 1) % 5;
        for z in 0..64 {
            let d = c[c_prev][z] ^ c[c_next][(z + 63) % 64];
            for y in 0..5 {
                t[64 * (x + 5 * y) + z] ^= d;
            }
        }
    }
    let mut b = [0u64; STATE_BITS];
    for j in 0..STATE_BITS {
        b[j] = t[m.rho_pi_src[j] as usize];
    }
    b
}

/// Compute `(W_0, W_1, W_2)` for 64 bitsliced instances from `below`.
#[inline]
pub(crate) fn chi_inputs(below: &BitsBlock) -> (BitsBlock, BitsBlock, BitsBlock) {
    let m = maps();
    let b = linear_step(below);
    let mut w1 = [0u64; STATE_BITS];
    let mut w2 = [0u64; STATE_BITS];
    for j in 0..STATE_BITS {
        w1[j] = b[m.next1[j] as usize];
        w2[j] = b[m.next2[j] as usize];
    }
    (b, w1, w2)
}

/// Advance a 64-instance bitsliced block by one Keccak round (`mask` = active instance mask in `u64`).
#[inline]
pub(crate) fn round_bitsliced(below: &BitsBlock, rc: u64, active_mask: u64) -> BitsBlock {
    let (w0, w1, w2) = chi_inputs(below);
    let mut out = [0u64; STATE_BITS];
    for j in 0..STATE_BITS {
        out[j] = (w0[j] ^ ((!w1[j]) & w2[j])) & active_mask;
    }
    let mut v = rc;
    while v != 0 {
        let z = v.trailing_zeros() as usize;
        out[z] ^= active_mask;
        v &= v - 1;
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::keccak::round;
    use dsig_field::rng::SplitMix64;

    #[test]
    fn bitsliced_round_and_wiring_match_scalar_keccak() {
        let mut rng = SplitMix64::new(17);
        let states: Vec<[u64; 25]> = (0..64).map(|_| [(); 25].map(|_| rng.next_u64())).collect();
        let mut blk = [0u64; STATE_BITS];
        for (inst, s) in states.iter().enumerate() {
            for j in 0..STATE_BITS {
                blk[j] |= ((s[j / 64] >> (j % 64)) & 1) << inst;
            }
        }
        let rc = dsig_field::keccak::RC[0];
        let next_blk = round_bitsliced(&blk, rc, u64::MAX);
        for (inst, s) in states.iter().enumerate() {
            let mut expect = *s;
            round(&mut expect, rc);
            for j in 0..STATE_BITS {
                assert_eq!((next_blk[j] >> inst) & 1, (expect[j / 64] >> (j % 64)) & 1);
            }
        }
        // Check reverse-topological `Flock` adjoint `wiring_vector` matches `<ej, W_m>` over `BinExt`.
        let (w0, w1, w2) = chi_inputs(&blk);
        let mut rand_ext = || {
            let mut b = [0u8; 40];
            rng.fill(&mut b);
            BinExt::from_bytes(&b)
        };
        let ej: Vec<BinExt> = (0..(1 << ROW_VARS)).map(|_| rand_ext()).collect();
        let gamma = rand_ext();
        let k_vec = ChiGate::wiring_vector(&ej, gamma);
        let mut lhs = BinExt::ZERO;
        for u in 0..STATE_BITS {
            if (blk[u] & 1) != 0 {
                lhs ^= k_vec[u];
            }
        }
        let mut rhs = BinExt::ZERO;
        let g2 = gamma.square();
        for j in 0..STATE_BITS {
            if (w0[j] & 1) != 0 {
                rhs ^= ej[j];
            }
            if (w1[j] & 1) != 0 {
                rhs ^= gamma * ej[j];
            }
            if (w2[j] & 1) != 0 {
                rhs ^= g2 * ej[j];
            }
        }
        assert_eq!(lhs, rhs);
    }
}
