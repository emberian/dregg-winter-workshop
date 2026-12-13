//! Fixed FIPS 202 `Keccak-f[1600]` characteristic-2 layer: `theta + rho + pi` as a single sparse
//! `F_2`-linear wiring map of fan-in 11, additive `iota`, and degree-2 `chi` (`(w0 ^ w2) ^ (w1 * w2)`).

use dsig_binfield::BinExt;
use dsig_field::keccak::bitsliced::maps;

use crate::layout::{ROW_VARS, STATE_BITS, round_constant};

/// Marker for the fixed FIPS 202 degree-2 `chi` gate polynomial `(w0 ^ w2) ^ (w1 * w2)`.
pub(crate) struct ChiGate;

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

    /// Prover's 2048-entry wiring vector `K[u] = sum_{m=0..2} sides[m] * sum_{j: (j,u)} eq(rj, j)`,
    /// computed via reverse-topological `pi^T -> rho^T -> theta^T` XOR propagation (`Flock` §4.5):
    /// only `BinExt` multiplications by nonzero `sides[m]` + pure `BinExt` XORs for `theta^T`.
    pub fn wiring_vector_sides(ej: &[BinExt], sides: [BinExt; 3]) -> Vec<BinExt> {
        let m = maps();
        let [s0, s1, s2] = sides;
        let mul_opt = |c: BinExt, v: BinExt| -> BinExt {
            if c == BinExt::ZERO {
                BinExt::ZERO
            } else if c == BinExt::ONE {
                v
            } else {
                c * v
            }
        };
        // 1. Fold the three `chi` input shifts `(W_0, W_1, W_2)` onto `B = pi(rho(theta(A)))`:
        //    `W_0[j] = B[j]`, `W_1[j] = B[next1[j]]`, `W_2[j] = B[next2[j]]`, so the adjoint weight
        //    on `B[b]` is `s0 * ej[b] ^ s1 * ej[prev1[b]] ^ s2 * ej[prev2[b]]`.
        // 2. Pull back through the bijection `B[b] = T[rho_pi_src[b]]` into `e_t[0..1600]`.
        let mut e_t = [BinExt::ZERO; STATE_BITS];
        for b in 0..STATE_BITS {
            let wb = mul_opt(s0, ej[b]) ^ mul_opt(s1, ej[m.prev1[b] as usize]) ^ mul_opt(s2, ej[m.prev2[b] as usize]);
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

    /// Forward `chi`-shifted `pi(rho(theta(eu)))` on a 1600-entry `BinExt` vector (padded to 2048):
    /// returns `[W_0, W_1, W_2]` such that `<wiring_vector_sides(ej, s)[..1600], eu[..1600]> ==
    /// sum_m s[m] * <ej[..1600], W_m[..1600]>`. Pure XORs, zero field multiplications.
    pub fn forward_linear_chi(eu: &[BinExt]) -> [Vec<BinExt>; 3] {
        let m = maps();
        let mut col_sum = [[BinExt::ZERO; 64]; 5];
        for x in 0..5 {
            for y in 0..5 {
                let base = 64 * (x + 5 * y);
                for z in 0..64 {
                    col_sum[x][z] ^= eu[base + z];
                }
            }
        }
        let mut t = [BinExt::ZERO; STATE_BITS];
        for x in 0..5 {
            let xm1 = (x + 4) % 5;
            let xp1 = (x + 1) % 5;
            for z in 0..64 {
                let d = col_sum[xm1][z] ^ col_sum[xp1][(z + 63) % 64];
                for y in 0..5 {
                    let u = 64 * (x + 5 * y) + z;
                    t[u] = eu[u] ^ d;
                }
            }
        }
        let mut b_state = [BinExt::ZERO; STATE_BITS];
        for b in 0..STATE_BITS {
            b_state[b] = t[m.rho_pi_src[b] as usize];
        }
        let mut w0 = vec![BinExt::ZERO; 1 << ROW_VARS];
        let mut w1 = vec![BinExt::ZERO; 1 << ROW_VARS];
        let mut w2 = vec![BinExt::ZERO; 1 << ROW_VARS];
        for j in 0..STATE_BITS {
            w0[j] = b_state[j];
            w1[j] = b_state[m.next1[j] as usize];
            w2[j] = b_state[m.next2[j] as usize];
        }
        [w0, w1, w2]
    }

    /// Prover's 2048-entry wiring vector `K[u] = sum_{m=0..2} gamma^m sum_{j: (j,u)} eq(rj, j)`,
    /// computed via reverse-topological `pi^T -> rho^T -> theta^T` XOR propagation (`Flock` §4.5):
    /// only `3,200` `BinExt` multiplications (`gamma` and `gamma^2` weights) + pure `BinExt` XORs.
    pub(crate) fn wiring_vector(ej: &[BinExt], gamma: BinExt) -> Vec<BinExt> {
        Self::wiring_vector_sides(ej, [BinExt::ONE, gamma, gamma.square()])
    }

    /// Verifier's `sum_{m=0..2} gamma^m sum_{(j,u)} eq(rj, j) eq(ru, u) = <wiring_vector(ej, gamma), eu>`.
    pub(crate) fn wiring_eval(ej: &[BinExt], eu: &[BinExt], gamma: BinExt) -> BinExt {
        let k = Self::wiring_vector(ej, gamma);
        dsig_binfield::ext::dot(&k[..STATE_BITS], &eu[..STATE_BITS])
    }
}

/// Public re-export of [`ChiGate::wiring_vector_sides`] for carried public-matrix oracles.
pub fn wiring_vector_sides(ej: &[BinExt], sides: [BinExt; 3]) -> Vec<BinExt> {
    ChiGate::wiring_vector_sides(ej, sides)
}

/// Public re-export of [`ChiGate::forward_linear_chi`] for carried public-matrix oracles.
pub fn forward_linear_chi(eu: &[BinExt]) -> [Vec<BinExt>; 3] {
    ChiGate::forward_linear_chi(eu)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::keccak::bitsliced::{chi_inputs, round as round_bitsliced};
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
