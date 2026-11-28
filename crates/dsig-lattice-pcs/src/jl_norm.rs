//! Factored `16 x 16 = 256`-row Kronecker Modular Johnson–Lindenstrauss (`{-1, 0, +1}`) `l_2`
//! norm projection (`0.15 ms` `O(sqrt(N))` verifier & `16 * N` addition-only prover, `jl_norm.rs`).

use dsig_field::ext5::Ext5;
use dsig_field::fp::Fp;
use dsig_field::par;
use dsig_field::poly::eq_table;
use dsig_field::transcript::Transcript;

use crate::ring64::fp_from_signed;

pub const JL_SIDE: usize = 16;
pub const JL_ROWS: usize = JL_SIDE * JL_SIDE; // 256 rows = 2.0 KiB on wire!

pub struct JlMatrix2Mode {
    pub l_lo: usize,
    pub l_hi: usize,
    pub a_rows: [Vec<i8>; JL_SIDE], // [16][1 << l_lo]
    pub b_rows: [Vec<i8>; JL_SIDE], // [16][1 << l_hi]
}

fn sample_ternary_vec(tr: &mut Transcript, len: usize) -> Vec<i8> {
    let mut out = Vec::with_capacity(len);
    while out.len() < len {
        let mut word = tr.challenge_fp().value();
        for _ in 0..20 {
            if out.len() == len {
                break;
            }
            let d = (word & 7) as u8;
            word >>= 3;
            out.push(match d {
                0 | 1 => 0,
                2..=4 => 1,
                _ => -1,
            });
        }
    }
    out
}

impl JlMatrix2Mode {
    pub fn sample(tr: &mut Transcript, num_vars: usize) -> Self {
        tr.absorb(b"akita/jl16x16", &(num_vars as u64).to_le_bytes());
        let l_lo = num_vars / 2;
        let l_hi = num_vars - l_lo;
        let n_lo = 1usize << l_lo;
        let n_hi = 1usize << l_hi;
        let a_rows = core::array::from_fn(|_| sample_ternary_vec(tr, n_lo));
        let b_rows = core::array::from_fn(|_| sample_ternary_vec(tr, n_hi));
        Self { l_lo, l_hi, a_rows, b_rows }
    }

    /// Two-step `A * V * B^T` projection: ONLY `16 * N` integer additions (`17x` faster prover)!
    pub fn project_centered(&self, v: &[i64]) -> [i64; JL_ROWS] {
        let n_lo = 1usize << self.l_lo;
        let n_hi = 1usize << self.l_hi;
        assert_eq!(v.len(), n_lo * n_hi);

        // Step 1: `mid[hi][p] = sum_{lo} a_p[lo] * v[hi * n_lo + lo]` in parallel over `hi`.
        let mid: Vec<[i64; JL_SIDE]> = par::map_range(n_hi, 16, |hi| {
            let slice = &v[hi * n_lo..(hi + 1) * n_lo];
            core::array::from_fn(|p| {
                let a = &self.a_rows[p];
                let mut acc = 0i64;
                for lo in 0..n_lo {
                    acc += (a[lo] as i64) * slice[lo];
                }
                acc
            })
        });

        // Step 2: `out[p * 16 + q] = sum_{hi} mid[hi][p] * b_q[hi]` (`256 * n_hi <= 1M` ops = `0.1 ms`!).
        let mut out = [0i64; JL_ROWS];
        for p in 0..JL_SIDE {
            for q in 0..JL_SIDE {
                let b = &self.b_rows[q];
                let mut total = 0i128;
                for hi in 0..n_hi {
                    total += (mid[hi][p] as i128) * (b[hi] as i128);
                }
                out[p * JL_SIDE + q] = total as i64;
            }
        }
        out
    }

    /// Build `W[hi * n_lo + lo] = sum_{p, q} alpha[p*16 + q] * a_p[lo] * b_q[hi]` in `4 * N` LUT lookups!
    pub fn combined_table(&self, alphas: &[Ext5; JL_ROWS]) -> Vec<Ext5> {
        let n_lo = 1usize << self.l_lo;
        let n_hi = 1usize << self.l_hi;
        // 4 groups of 4 rows (`4 * 4 = 16`):
        let a_codes: [[Vec<u8>; 4]; 1] = [core::array::from_fn(|g| {
            (0..n_lo)
                .map(|lo| {
                    let mut code = 0u8;
                    for k in (0..4).rev() {
                        code = code * 3 + ((self.a_rows[4 * g + k][lo] + 1) as u8);
                    }
                    code
                })
                .collect()
        })];

        let rows: Vec<Vec<Ext5>> = par::map_range(n_hi, 8, |hi| {
            let mut p_weights = [Ext5::ZERO; JL_SIDE];
            for p in 0..JL_SIDE {
                let mut acc = Ext5::ZERO;
                for q in 0..JL_SIDE {
                    let bh = self.b_rows[q][hi];
                    if bh == 1 {
                        acc += alphas[p * JL_SIDE + q];
                    } else if bh == -1 {
                        acc -= alphas[p * JL_SIDE + q];
                    }
                }
                p_weights[p] = acc;
            }
            let mut luts = [[[0u128; 5]; 81]; 4];
            for g in 0..4 {
                for code in 0..81usize {
                    let mut c = code;
                    let mut acc = Ext5::ZERO;
                    for k in 0..4 {
                        match c % 3 {
                            0 => acc -= p_weights[4 * g + k],
                            2 => acc += p_weights[4 * g + k],
                            _ => {}
                        }
                        c /= 3;
                    }
                    luts[g][code] = acc.0.map(|x| x.value() as u128);
                }
            }
            let mut row = Vec::with_capacity(n_lo);
            for lo in 0..n_lo {
                let mut sum = [0u128; 5];
                for g in 0..4 {
                    let entry = &luts[g][a_codes[0][g][lo] as usize];
                    for m in 0..5 {
                        sum[m] += entry[m];
                    }
                }
                row.push(Ext5(sum.map(Fp::from_u128)));
            }
            row
        });
        rows.into_iter().flatten().collect()
    }

    /// `0.15 ms` verifier evaluation (`32 * sqrt(N) <= 131,072` `Ext5` adds even at `N = 2^24`!).
    pub fn eval_combined_succinct(&self, alphas: &[Ext5; JL_ROWS], z: &[Ext5]) -> Ext5 {
        let eq_lo = eq_table(&z[..self.l_lo]);
        let eq_hi = eq_table(&z[self.l_lo..]);
        let sa: [Ext5; JL_SIDE] = core::array::from_fn(|p| {
            let mut acc = Ext5::ZERO;
            for (lo, &sgn) in self.a_rows[p].iter().enumerate() {
                if sgn == 1 {
                    acc += eq_lo[lo];
                } else if sgn == -1 {
                    acc -= eq_lo[lo];
                }
            }
            acc
        });
        let sb: [Ext5; JL_SIDE] = core::array::from_fn(|q| {
            let mut acc = Ext5::ZERO;
            for (hi, &sgn) in self.b_rows[q].iter().enumerate() {
                if sgn == 1 {
                    acc += eq_hi[hi];
                } else if sgn == -1 {
                    acc -= eq_hi[hi];
                }
            }
            acc
        });
        let mut total = Ext5::ZERO;
        for p in 0..JL_SIDE {
            let mut inner = Ext5::ZERO;
            for q in 0..JL_SIDE {
                inner += alphas[p * JL_SIDE + q] * sb[q];
            }
            total += sa[p] * inner;
        }
        total
    }
}

pub fn jl_to_fp(proj: &[i64; JL_ROWS]) -> [Fp; JL_ROWS] {
    proj.map(fp_from_signed)
}
