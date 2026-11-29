//! `Akita -> LaBRADOR` relation assembly (`fold_rel.rs`).
//!
//! `LaBRADOR` witness layout (all digits balanced base-`2^11`):
//! - `u2`: decomposed `tier2` and the `SIS_RANK` root blinders (`len_u2`);
//! - for each fold lane `ln`: `G^{-1}(z1_ln)` with `z1_ln = sum_{i0} c0[ln][i0] tier1_decomp[i0]`
//!   (`raw_u1_len * z1_limbs` rings);
//! - for each fold lane `ln`: `G^{-1}(w_ln)` with `w_ln = sum_{i0,i1} c0[ln][i0] c1[ln][i1] leaf[i0,i1]`
//!   (`gw * d2 * leaf_fold_limbs` rings).
//!
//! Constraints (each one ring equation, `12 + 3 * (2 * 12 + 3) = 93` in total), batched with the
//! powers of one uniform ring challenge per `LaBRADOR` lane:
//! `root = A0 u2`; `sum_{i0} c0 G u2[i0] = A1 z1_ln`; `sum_{i1} c1 G z1_ln[i1] = A2 w_ln`;
//! `eval_rings[ln][s] = <H_s, w_ln>`.
//!
//! The folded tier commitments `t2_ln = sum_{i0} c0 G u2[i0]` and `t1_ln = sum_{i1} c1 G z1_ln[i1]`
//! are not sent, and `z1_ln` and `w_ln` reach the transcript only inside the `LaBRADOR` witness
//! commitment, after `c1` and `thetas`. What fixes them earlier is computational: `u2` is bound by
//! `root` (in the header), so `t2_ln` is determined once `c0` is drawn, and an accepting `z1_ln`
//! must be a short `A1`-preimage of it; a `z1_ln` that moved with `c1` would give a short
//! `A1`-kernel vector. Likewise `t1_ln` is determined once `c1` is drawn and `w_ln` must be a
//! short `A2`-preimage of it before `thetas`. This is Module-SIS for `A1` and `A2` at the norms
//! the witness digits allow for `z1` and `w`, the same assumption the fold extraction already
//! needs; it is not the unconditional fixing that absorbing `t2_ln` and `t1_ln` gave. Those norms
//! are large (see `notes/compress.md`, finding 2).

use dsig_field::ext5::Ext5;
use dsig_field::fp::Fp;
use dsig_field::par;

use crate::commit::AkitaCommitment;
use crate::params::{AkitaParams, ColumnKind, DECOMP_BITS, DECOMP_LIMBS, SIS_RANK};
use crate::ring64::{RING_DIM, Ring64Coeff, Ring64Ntt};
use crate::sumcheck::{FOLD_LANES, Subring4Chal};

/// Radix weights `2^{11 l}` of the leaf limbs of `kind` (as `Ext5`).
pub fn limb_weights(kind: ColumnKind) -> Vec<Ext5> {
    (0..kind.limb_count())
        .map(|l| Ext5::from_base(Fp::new(1u64 << (DECOMP_BITS as usize * l))))
        .collect()
}

pub fn radix_fp<const K: usize>() -> [Fp; K] {
    core::array::from_fn(|m| Fp::new(1u64 << (DECOMP_BITS as usize * m)))
}

pub fn radix_vec(k: usize) -> Vec<Fp> {
    (0..k).map(|m| Fp::new(1u64 << (DECOMP_BITS as usize * m))).collect()
}

pub fn precompute_e_lo_conj_ntt(e_lo: &[Ext5; RING_DIM]) -> [Ring64Ntt; 5] {
    core::array::from_fn(|c| {
        let mut cf = [Fp::ZERO; RING_DIM];
        cf[0] = e_lo[0].0[c];
        for k in 1..RING_DIM {
            cf[RING_DIM - k] = -e_lo[k].0[c];
        }
        Ring64Coeff(cf).to_ntt()
    })
}

#[inline]
fn dual_theta_weights(scale_ext: Ext5, theta: &[Fp; 5]) -> [Fp; 5] {
    core::array::from_fn(|c| {
        let mut basis = [Fp::ZERO; 5];
        basis[c] = Fp::ONE;
        let prod = scale_ext * Ext5(basis);
        let mut acc = Fp::ZERO;
        for m in 0..5 {
            acc += theta[m] * prod.0[m];
        }
        acc
    })
}

/// `SuperNeo` conjugation polynomial vector `H_s` over the raw leaf layout (`len = gw * d2`).
pub fn build_superneo_shared_poly(
    e_lo: &[Ext5; RING_DIM],
    e_2: &[Ext5],
    limb_w: &[Ext5],
    theta: &[Fp; 5],
) -> Vec<Ring64Ntt> {
    let elo_ntt = precompute_e_lo_conj_ntt(e_lo);
    let d2 = e_2.len();
    debug_assert!(d2.is_power_of_two());
    let l2 = d2.trailing_zeros();
    par::map_range(limb_w.len() * d2, 256, |j| {
        let dual = dual_theta_weights(limb_w[j >> l2] * e_2[j & (d2 - 1)], theta);
        let mut acc = [0u128; RING_DIM];
        for c in 0..5 {
            let dc = dual[c].value() as u128;
            for s in 0..RING_DIM {
                acc[s] += dc * elo_ntt[c].0[s].value() as u128;
            }
        }
        Ring64Ntt(acc.map(Fp::from_u128))
    })
}

/// Add `ring * radix[m]` to `dst[base + m]` for every digit `m`.
#[inline]
fn add_scaled_limbs(dst: &mut [Ring64Ntt], base: usize, ring: &Ring64Ntt, radix: &[Fp]) {
    for (m, &s) in radix.iter().enumerate() {
        let target = &mut dst[base + m];
        for slot in 0..RING_DIM {
            target.0[slot] += ring.0[slot] * s;
        }
    }
}

/// Everything public the aggregated relation depends on.
pub struct AkitaFoldPublic<'a> {
    pub params: &'a AkitaParams,
    pub kind: ColumnKind,
    pub root: &'a AkitaCommitment,
    pub c0: &'a [Vec<Subring4Chal>; FOLD_LANES],
    pub c1: &'a [Vec<Subring4Chal>; FOLD_LANES],
    pub e_lo: &'a [Ext5; RING_DIM],
    pub e_2: &'a [Ext5],
    pub thetas: &'a [[Fp; 5]; 3],
    pub eval_rings: &'a [[Ring64Ntt; 3]; FOLD_LANES],
}

impl AkitaFoldPublic<'_> {
    pub fn witness_len(&self) -> usize {
        self.params.shape.labrador_witness_len(self.kind)
    }

    /// One `LaBRADOR` lane: all constraints batched with the powers `alpha^1, alpha^2, ...`.
    pub fn aggregated_lane(&self, alpha: &Ring64Ntt) -> (Vec<Ring64Ntt>, Ring64Ntt) {
        let params = self.params;
        let shape = params.shape;
        let (d0, d1, d2) = (shape.d0, shape.d1, shape.d2);
        let gw = self.kind.limb_count();
        let len_u2 = shape.len_u2();
        let raw_u1_len = shape.raw_u1_len();
        let k1 = shape.z1_limbs();
        let kw = shape.leaf_fold_limbs(self.kind);
        let raw_leaf = gw * d2;
        let off_z1 = len_u2;
        let off_w = len_u2 + FOLD_LANES * raw_u1_len * k1;
        debug_assert_eq!(off_w + FOLD_LANES * raw_leaf * kw, self.witness_len());

        let mut l_vec = vec![Ring64Ntt::ZERO; self.witness_len()];
        let mut rhs = Ring64Ntt::ZERO;
        let mut cur = *alpha;
        let mut next_w = || {
            let w = cur;
            cur = cur.mul(alpha);
            w
        };
        let radix6 = radix_vec(DECOMP_LIMBS);
        let radix1 = radix_vec(k1);
        let radixw = radix_vec(kw);
        let c_ntt = |c: &[Vec<Subring4Chal>; FOLD_LANES], ln: usize| -> Vec<Ring64Ntt> {
            c[ln].iter().map(|ch| ch.to_ring_coeff().to_ntt()).collect()
        };

        // root = A0 u2.
        let w_root: [Ring64Ntt; SIS_RANK] = core::array::from_fn(|r| {
            let w = next_w();
            rhs = rhs.add(&self.root.0[r].mul(&w));
            w
        });
        par::for_each_chunk_mut(&mut l_vec[..len_u2], 256, |off, part| {
            for (q, slot) in part.iter_mut().enumerate() {
                let mut acc = [0u128; RING_DIM];
                for r in 0..SIS_RANK {
                    let (a, w) = (&params.a0_ntt[r][off + q], &w_root[r]);
                    for s in 0..RING_DIM {
                        acc[s] += a.0[s].value() as u128 * w.0[s].value() as u128;
                    }
                }
                // Twelve products below `p^2 < 2^122` fit `u128`.
                *slot = Ring64Ntt(acc.map(Fp::from_u128));
            }
        });
        for ln in 0..FOLD_LANES {
            let c0n = c_ntt(self.c0, ln);
            let c1n = c_ntt(self.c1, ln);

            // sum_{i0} c0[i0] * G u2[i0] - A1 z1_ln = 0, and the `G z1_ln` half of
            // sum_{i1} c1[i1] * G z1_ln[i1] - A2 w_ln = 0, over the raw z1 layout.
            let mut z1_base = vec![Ring64Ntt::ZERO; raw_u1_len];
            for r in 0..SIS_RANK {
                let w = next_w();
                for (i0, c) in c0n.iter().enumerate().take(d0) {
                    add_scaled_limbs(&mut l_vec, (i0 * SIS_RANK + r) * DECOMP_LIMBS, &w.mul(c), &radix6);
                }
                for j in 0..raw_u1_len {
                    z1_base[j] = z1_base[j].sub(&params.a1_ntt[r][j].mul(&w));
                }
            }
            // The weights of the second constraint's rows; `A2 w_ln` enters with the opposite sign.
            let w_a2: [Ring64Ntt; SIS_RANK] = core::array::from_fn(|r| {
                let w = next_w();
                for (i1, c) in c1n.iter().enumerate().take(d1) {
                    add_scaled_limbs(&mut z1_base, (i1 * SIS_RANK + r) * DECOMP_LIMBS, &w.mul(c), &radix6);
                }
                Ring64Ntt::ZERO.sub(&w)
            });
            let base_ln = off_z1 + ln * raw_u1_len * k1;
            for (j, br) in z1_base.iter().enumerate() {
                add_scaled_limbs(&mut l_vec, base_ln + j * k1, br, &radix1);
            }

            // eval_rings[ln][s] = <H_s, w_ln>.
            let w_eval: [Ring64Ntt; 3] = core::array::from_fn(|s| {
                let w = next_w();
                rhs = rhs.add(&self.eval_rings[ln][s].mul(&w));
                w
            });
            let elo_ntt = precompute_e_lo_conj_ntt(self.e_lo);
            let elo_w: [[Ring64Ntt; 5]; 3] =
                core::array::from_fn(|s| core::array::from_fn(|c| elo_ntt[c].mul(&w_eval[s])));
            let limb_w = limb_weights(self.kind);
            let e_2 = self.e_2;
            let thetas = self.thetas;
            let leaf_coeffs: Vec<Ring64Ntt> = par::map_range(raw_leaf, 256, |j| {
                let scale_ext = limb_w[j >> shape.l2] * e_2[j & (d2 - 1)];
                let mut acc = [0u128; RING_DIM];
                for r in 0..SIS_RANK {
                    let a_ring = &params.a2_ntt[r][j];
                    let wr = &w_a2[r];
                    for slot in 0..RING_DIM {
                        acc[slot] += a_ring.0[slot].value() as u128 * wr.0[slot].value() as u128;
                    }
                }
                for s in 0..3 {
                    let dual = dual_theta_weights(scale_ext, &thetas[s]);
                    for c in 0..5 {
                        let dc = dual[c].value() as u128;
                        let er = &elo_w[s][c];
                        for slot in 0..RING_DIM {
                            acc[slot] += dc * er.0[slot].value() as u128;
                        }
                    }
                }
                Ring64Ntt(acc.map(Fp::from_u128))
            });
            let base_w = off_w + ln * raw_leaf * kw;
            for (j, br) in leaf_coeffs.iter().enumerate() {
                add_scaled_limbs(&mut l_vec, base_w + j * kw, br, &radixw);
            }
        }
        (l_vec, rhs)
    }
}
