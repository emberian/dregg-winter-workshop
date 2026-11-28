//! Outer `LaBRADOR` multi-round recursive Ring-SIS folding compressor (`labrador.rs`).
//!
//! Runs `K >= 2` `arity = 4` positive-exponent Laurent folding rounds (`64x` compression every 3
//! rounds!) with base-`2^16` re-decomposition + Ring-SIS commitment every 3 rounds so witness
//! norms stay `< 2^50 << p61/2` (zero mod-`p61` wrap) and wire proof stays `< 28 KiB` up to `2^24`!

use dsig_field::fp::Fp;
use dsig_field::par;
use dsig_field::rng::XofRng;
use dsig_field::transcript::Transcript;

use crate::challenge::{sample_labrador_challenge, sample_short_challenge};
use crate::commit::AkitaCommitment;
use crate::params::{COMMIT_WIRE_BYTES, GENERAL_LIMBS, LIMB_BITS, SIS_RANK};
use crate::ring64::{
    RING_DIM, RING_WIRE_BYTES, Ring64Coeff, Ring64Ntt, centered_fp, decompose_balanced, dot_ring_ntt,
};

pub const FINAL_MAX_ABS: i64 = (1i64 << 59) + (1i64 << 58);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LabradorRoundProof {
    pub arity: usize,
    pub block_width: usize,
    pub laurent_cross: Vec<Ring64Ntt>, // length 2 * arity - 2
    /// Present when this round performs base-`2^16` norm-reset decomposition (`every 3 rounds`).
    pub re_decomp_commit: Option<AkitaCommitment>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LabradorProof {
    pub rounds: Vec<LabradorRoundProof>,
    /// Final short witness (`<= 24` rings of 64 centered `i64`s, each `|v| <= 2^51` -> 7 bytes on wire).
    pub final_witness: Vec<[i64; RING_DIM]>,
}

pub struct LabradorCrs {
    pub mats: [Vec<Ring64Ntt>; SIS_RANK],
}

impl LabradorCrs {
    pub fn setup(max_decomp_len: usize, seed: [u8; 32]) -> Self {
        let mut rng = XofRng::from_seed(seed);
        let mats = core::array::from_fn(|_| {
            (0..max_decomp_len)
                .map(|_| Ring64Ntt(core::array::from_fn(|_| rng.fp())))
                .collect()
        });
        Self { mats }
    }

    pub fn commit_slice(&self, vec_ntt: &[Ring64Ntt]) -> AkitaCommitment {
        AkitaCommitment(core::array::from_fn(|r| {
            dot_ring_ntt(&self.mats[r][..vec_ntt.len()], vec_ntt)
        }))
    }
}

pub fn default_schedule(mut cur_len: usize) -> Vec<(usize, bool)> {
    let mut sched = Vec::new();
    let mut since_decomp = 0usize;
    while cur_len > 18 || sched.len() < 2 {
        let arity = 4usize;
        cur_len = cur_len.div_ceil(arity);
        since_decomp += 1;
        let do_decomp = since_decomp == 3 && cur_len > 18;
        if do_decomp {
            cur_len *= GENERAL_LIMBS;
            since_decomp = 0;
        }
        sched.push((arity, do_decomp));
    }
    sched
}

pub fn prove_labrador(
    crs: &LabradorCrs,
    tr: &mut Transcript,
    mut l_vec: Vec<Ring64Ntt>,
    mut u_vec: Vec<Ring64Coeff>,
    mut rhs: Ring64Ntt,
) -> LabradorProof {
    assert_eq!(l_vec.len(), u_vec.len());
    let schedule = default_schedule(u_vec.len());
    let mut rounds = Vec::with_capacity(schedule.len());

    for (rnd, &(arity, do_decomp)) in schedule.iter().enumerate() {
        let block_width = u_vec.len().div_ceil(arity);
        let padded_len = arity * block_width;
        l_vec.resize(padded_len, Ring64Ntt::ZERO);
        u_vec.resize(padded_len, Ring64Coeff::ZERO);

        let u_ntt: Vec<Ring64Ntt> = par::map_range(padded_len, 256, |j| u_vec[j].to_ntt());
        let mut laurent_cross = Vec::with_capacity(2 * arity - 2);
        for d in -((arity as isize) - 1)..=((arity as isize) - 1) {
            if d == 0 {
                continue;
            }
            let mut coeff_d = Ring64Ntt::ZERO;
            for a in 0..arity {
                let b_isize = (a as isize) - d;
                if b_isize >= 0 && (b_isize as usize) < arity {
                    let b = b_isize as usize;
                    let term = dot_ring_ntt(
                        &l_vec[a * block_width..(a + 1) * block_width],
                        &u_ntt[b * block_width..(b + 1) * block_width],
                    );
                    coeff_d = coeff_d.add(&term);
                }
            }
            laurent_cross.push(coeff_d);
        }

        for ring in &laurent_cross {
            tr.absorb(b"labrador/laurent", &ring.to_wire_bytes());
        }
        let (_, x_ntt) = sample_labrador_challenge(tr, &[rnd as u8]);
        let mut x_pow = vec![Ring64Ntt::ONE; 2 * arity - 1];
        for k in 1..x_pow.len() {
            x_pow[k] = x_pow[k - 1].mul(&x_ntt);
        }

        let mut z_folded_ntt = vec![Ring64Ntt::ZERO; block_width];
        for b in 0..arity {
            let mult = &x_pow[arity - 1 - b];
            for k in 0..block_width {
                z_folded_ntt[k] = z_folded_ntt[k].add(&u_ntt[b * block_width + k].mul(mult));
            }
        }
        let z_folded: Vec<Ring64Coeff> = z_folded_ntt.iter().map(Ring64Ntt::to_coeff).collect();

        let l_folded: Vec<Ring64Ntt> = par::map_range(block_width, 256, |k| {
            let mut acc = [0u128; RING_DIM];
            for a in 0..arity {
                let lv = &l_vec[a * block_width + k];
                let mult = &x_pow[a];
                for s in 0..RING_DIM {
                    acc[s] += lv.0[s].value() as u128 * mult.0[s].value() as u128;
                }
            }
            Ring64Ntt(acc.map(Fp::from_u128))
        });
        let mut new_rhs = rhs.mul(&x_pow[arity - 1]);
        let mut idx = 0usize;
        for d in -((arity as isize) - 1)..=((arity as isize) - 1) {
            if d == 0 {
                continue;
            }
            let exp = ((arity as isize - 1) + d) as usize;
            new_rhs = new_rhs.add(&laurent_cross[idx].mul(&x_pow[exp]));
            idx += 1;
        }

        let re_decomp_commit = if do_decomp {
            let mut z_decomp = Vec::with_capacity(block_width * GENERAL_LIMBS);
            for ring in &z_folded {
                z_decomp.extend(decompose_balanced(ring, LIMB_BITS, GENERAL_LIMBS));
            }
            let zd_ntt: Vec<Ring64Ntt> = z_decomp.iter().map(Ring64Coeff::to_ntt).collect();
            let com = crs.commit_slice(&zd_ntt);
            tr.absorb(b"labrador/commit", &com.to_wire_bytes());
            let (_, alpha_agg) = sample_short_challenge(tr, &[rnd as u8 + 64]);
            let (next_l, next_rhs) = aggregate_decomp_step(crs, &l_folded, new_rhs, &com, &alpha_agg);
            l_vec = next_l;
            u_vec = z_decomp;
            rhs = next_rhs;
            Some(com)
        } else {
            l_vec = l_folded;
            u_vec = z_folded;
            rhs = new_rhs;
            None
        };
        rounds.push(LabradorRoundProof { arity, block_width, laurent_cross, re_decomp_commit });
    }

    let final_witness = u_vec.iter().map(Ring64Coeff::centered_coeffs).collect();
    LabradorProof { rounds, final_witness }
}

pub fn aggregate_decomp_step(
    crs: &LabradorCrs,
    l_folded: &[Ring64Ntt],
    rhs: Ring64Ntt,
    commit: &AkitaCommitment,
    alpha: &Ring64Ntt,
) -> (Vec<Ring64Ntt>, Ring64Ntt) {
    let n_decomp = l_folded.len() * GENERAL_LIMBS;
    let pow16: [Fp; GENERAL_LIMBS] = core::array::from_fn(|b| Fp::new(1u64 << (LIMB_BITS as usize * b)));
    let mut alpha_pows = [Ring64Ntt::ZERO; SIS_RANK];
    let mut cur_alpha = *alpha;
    let mut next_rhs = rhs;
    for r in 0..SIS_RANK {
        alpha_pows[r] = cur_alpha;
        next_rhs = next_rhs.add(&commit.0[r].mul(&cur_alpha));
        cur_alpha = cur_alpha.mul(alpha);
    }
    let next_l = par::map_range(n_decomp, 256, |j| {
        let base = l_folded[j / GENERAL_LIMBS].scale_fp(pow16[j % GENERAL_LIMBS]);
        let mut acc = [0u128; RING_DIM];
        for s in 0..RING_DIM {
            acc[s] = base.0[s].value() as u128;
        }
        for r in 0..SIS_RANK {
            let m = &crs.mats[r][j];
            let ap = &alpha_pows[r];
            for s in 0..RING_DIM {
                acc[s] += m.0[s].value() as u128 * ap.0[s].value() as u128;
            }
        }
        Ring64Ntt(acc.map(Fp::from_u128))
    });
    (next_l, next_rhs)
}

pub fn verify_labrador(
    crs: &LabradorCrs,
    tr: &mut Transcript,
    mut l_vec: Vec<Ring64Ntt>,
    mut rhs: Ring64Ntt,
    proof: &LabradorProof,
) -> bool {
    let expected_sched = default_schedule(l_vec.len());
    if proof.rounds.len() != expected_sched.len() || proof.rounds.len() < 2 {
        return false;
    }
    for (rnd, (step, &(exp_arity, exp_decomp))) in proof.rounds.iter().zip(&expected_sched).enumerate() {
        let arity = step.arity;
        if arity != exp_arity
            || step.laurent_cross.len() != 2 * arity - 2
            || step.re_decomp_commit.is_some() != exp_decomp
        {
            return false;
        }
        let block_width = l_vec.len().div_ceil(arity);
        if step.block_width != block_width {
            return false;
        }
        l_vec.resize(arity * block_width, Ring64Ntt::ZERO);
        for ring in &step.laurent_cross {
            tr.absorb(b"labrador/laurent", &ring.to_wire_bytes());
        }
        let (_, x_ntt) = sample_labrador_challenge(tr, &[rnd as u8]);
        let mut x_pow = vec![Ring64Ntt::ONE; 2 * arity - 1];
        for k in 1..x_pow.len() {
            x_pow[k] = x_pow[k - 1].mul(&x_ntt);
        }
        let l_folded: Vec<Ring64Ntt> = par::map_range(block_width, 256, |k| {
            let mut acc = [0u128; RING_DIM];
            for a in 0..arity {
                let lv = &l_vec[a * block_width + k];
                let mult = &x_pow[a];
                for s in 0..RING_DIM {
                    acc[s] += lv.0[s].value() as u128 * mult.0[s].value() as u128;
                }
            }
            Ring64Ntt(acc.map(Fp::from_u128))
        });
        let mut new_rhs = rhs.mul(&x_pow[arity - 1]);
        let mut idx = 0usize;
        for d in -((arity as isize) - 1)..=((arity as isize) - 1) {
            if d == 0 {
                continue;
            }
            let exp = ((arity as isize - 1) + d) as usize;
            new_rhs = new_rhs.add(&step.laurent_cross[idx].mul(&x_pow[exp]));
            idx += 1;
        }

        if let Some(com) = &step.re_decomp_commit {
            tr.absorb(b"labrador/commit", &com.to_wire_bytes());
            let (_, alpha_agg) = sample_short_challenge(tr, &[rnd as u8 + 64]);
            let (next_l, next_rhs) = aggregate_decomp_step(crs, &l_folded, new_rhs, com, &alpha_agg);
            l_vec = next_l;
            rhs = next_rhs;
        } else {
            l_vec = l_folded;
            rhs = new_rhs;
        }
    }

    if proof.final_witness.len() != l_vec.len() {
        return false;
    }
    let mut final_ntt = Vec::with_capacity(l_vec.len());
    for ring_i64 in &proof.final_witness {
        if ring_i64.iter().any(|&v| v.abs() > FINAL_MAX_ABS) {
            return false;
        }
        final_ntt.push(Ring64Coeff::from_signed(*ring_i64).to_ntt());
    }
    let _ = centered_fp(Fp::ZERO);
    dot_ring_ntt(&l_vec, &final_ntt) == rhs
}

impl LabradorProof {
    pub fn wire_bytes(&self) -> usize {
        let round_bytes: usize = self
            .rounds
            .iter()
            .map(|r| {
                r.laurent_cross.len() * RING_WIRE_BYTES
                    + r.re_decomp_commit.as_ref().map_or(0, |_| COMMIT_WIRE_BYTES)
                    + 5
            })
            .sum();
        // Bitpack final centered witness using exact uniform bit-width (`1` header byte + packed bits):
        let max_abs = self
            .final_witness
            .iter()
            .flat_map(|r| r.iter())
            .map(|v| v.unsigned_abs())
            .max()
            .unwrap_or(0);
        let mag_bits = (64 - max_abs.leading_zeros() as usize).max(1);
        let signed_bits = mag_bits + 1;
        let final_bytes = (self.final_witness.len() * RING_DIM * signed_bits).div_ceil(8) + 5;
        round_bytes + final_bytes
    }
}
