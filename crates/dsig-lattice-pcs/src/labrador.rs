//! Outer `LaBRADOR`-style commit-and-fold compressor over `R_{p61}` (`labrador.rs`).
//!
//! Relation `R(n)`: a witness `u in R^n` with `||u||_inf <= LAB_INPUT_INF`, `LIN_LANES` public
//! linear forms `<l^k, u> = rhs^k`, and rank-`SIS_RANK` block commitments `T_b = A[..bw] u_b`
//! (`u = u_0 || .. || u_{a-1}`, `bw = ceil(n / a)`) that the verifier received before any challenge
//! the witness depends on.
//!
//! One round:
//! 1. the prover sends, per lane, the `2a - 2` Laurent cross terms `sum_{i - j = d} <l^k_i, u_j>`;
//! 2. fold challenge `x` ([`sample_fold_challenge`]); `z = sum_b x^{a-1-b} u_b` satisfies
//!    `A[..bw] z = T_z := sum_b x^{a-1-b} T_b` and `<sum_i x^i l^k_i, z> = x^{a-1} rhs^k + sum_d x^{a-1+d} cross^k_d`;
//! 3. final round: the prover sends `z` and the verifier checks `||z||_inf <= FINAL_MAX_ABS`, every
//!    lane, and `A[..bw] z = T_z` on all `SIS_RANK` rows;
//! 4. otherwise `u' = G^{-1}(z)` (`LAB_DECOMP_LIMBS` balanced base-`2^13` digits), the prover sends
//!    the block commitments of `u'`, and only then uniform `alpha^k` batch the `SIS_RANK` rows of
//!    `A[..bw] G u' = T_z` into lane `k`, giving `R(LAB_DECOMP_LIMBS * bw)`.
//!
//! Every vector the batched constraints are evaluated on is committed (at full rank) before its
//! batching challenge, and the last commitment is checked at full rank, so no step relies on a
//! single collapsed ring equation for binding.
//!
//! Per-round error: each lane identity is a Laurent polynomial of degree `2a - 2` in `x`; per NTT slot
//! the fold challenge takes at most `p61` values, so a single round's identity check errs with
//! probability up to `(2a - 2) / p61 ~ 2^-58.4`. The `alpha` batching has `LIN_LANES` independent
//! uniform lanes: `(SIS_RANK / p61)^3 ~ 2^-172`.

use dsig_field::fp::Fp;
use dsig_field::par;
use dsig_field::rng::XofRng;
use dsig_field::transcript::Transcript;

use crate::challenge::{FOLD_CHALLENGE_L1, sample_fold_challenge, sample_uniform_ring};
use crate::commit::AkitaCommitment;
use crate::params::{COMMIT_WIRE_BYTES, SIS_RANK, balanced_coverage};
use crate::ring64::{RING_DIM, RING_WIRE_BYTES, Ring64Coeff, Ring64Ntt, decompose_balanced, dot_ring_ntt};

pub const LAB_ARITY: usize = 4;
pub const LIN_LANES: usize = 3;
pub const LAB_DECOMP_BITS: u32 = 13;
pub const LAB_DECOMP_LIMBS: usize = 2;
/// Infinity bound of every round's input witness (balanced base-`2^13` digits are in `[-4095, 4096]`).
pub const LAB_INPUT_INF: i64 = 1 << (LAB_DECOMP_BITS - 1);

const fn fold_growth() -> i64 {
    let mut acc = 0i64;
    let mut pow = 1i64;
    let mut k = 0;
    while k < LAB_ARITY {
        acc += pow;
        pow *= FOLD_CHALLENGE_L1 as i64;
        k += 1;
    }
    acc
}

/// `||z||_inf <= (sum_{k < a} ||x||_1^k) * LAB_INPUT_INF = 4369 * 4096 ~ 2^24.1`.
pub const FINAL_MAX_ABS: i64 = fold_growth() * LAB_INPUT_INF;
const _: () = assert!(balanced_coverage(LAB_DECOMP_BITS, LAB_DECOMP_LIMBS) >= FINAL_MAX_ABS as u128);
const _: () = assert!((2 * FINAL_MAX_ABS as u64) < dsig_field::fp::P / 2);

/// Fold until the block width is at most this. Another round costs
/// `a * SIS_RANK + LIN_LANES * (2a - 2) = 66` rings (`32,208` bytes) and saves `bw / 2` final rings of
/// `64 * 26` bits (`104 * bw` bytes), which pays off only for `bw > 309`.
pub const LAB_STOP_WIDTH: usize = 309;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LabradorError {
    Shape,
    LinearLane,
    AjtaiCommitment,
    NormBound,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LabradorRoundProof {
    /// `[lane][d]`, `d` running over `-(a-1)..=(a-1)` without `0`.
    pub laurent_cross: [Vec<Ring64Ntt>; LIN_LANES],
    /// Block commitments of the next round's witness (absent in the final round).
    pub next_blocks: Option<Vec<AkitaCommitment>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LabradorProof {
    /// Block commitments of the input witness, absorbed before the caller's batching challenges.
    pub initial_blocks: Vec<AkitaCommitment>,
    pub rounds: Vec<LabradorRoundProof>,
    /// Final folded witness `z` (centered coefficients, `||z||_inf <= FINAL_MAX_ABS`).
    pub final_witness: Vec<[i64; RING_DIM]>,
}

pub struct LabradorCrs {
    pub mats: [Vec<Ring64Ntt>; SIS_RANK],
}

impl LabradorCrs {
    pub fn setup(max_block_width: usize, seed: [u8; 32]) -> Self {
        let mut rng = XofRng::from_seed(seed);
        let mats = core::array::from_fn(|_| {
            (0..max_block_width)
                .map(|_| Ring64Ntt(core::array::from_fn(|_| rng.fp())))
                .collect()
        });
        Self { mats }
    }

    pub fn max_block_width(&self) -> usize {
        self.mats[0].len()
    }

    pub fn commit_slice(&self, vec_ntt: &[Ring64Ntt]) -> AkitaCommitment {
        assert!(vec_ntt.len() <= self.max_block_width(), "LaBRADOR CRS too small");
        AkitaCommitment(core::array::from_fn(|r| dot_ring_ntt(&self.mats[r][..vec_ntt.len()], vec_ntt)))
    }
}

/// Block widths of every round for an input witness of `n0` rings.
pub fn default_schedule(n0: usize) -> Vec<usize> {
    let mut widths = Vec::new();
    let mut n = n0.max(1);
    loop {
        let bw = n.div_ceil(LAB_ARITY);
        widths.push(bw);
        if bw <= LAB_STOP_WIDTH {
            return widths;
        }
        n = LAB_DECOMP_LIMBS * bw;
    }
}

fn block_commits(crs: &LabradorCrs, u_ntt: &[Ring64Ntt], bw: usize) -> Vec<AkitaCommitment> {
    debug_assert_eq!(u_ntt.len(), LAB_ARITY * bw);
    par::map_range(LAB_ARITY, 1, |b| crs.commit_slice(&u_ntt[b * bw..(b + 1) * bw]))
}

fn absorb_blocks(tr: &mut Transcript, blocks: &[AkitaCommitment]) {
    for c in blocks {
        tr.absorb(b"labrador/blocks", &c.to_wire_bytes());
    }
}

fn round_label(rnd: usize, lane: usize) -> [u8; 8] {
    let mut out = [0u8; 8];
    out[..4].copy_from_slice(&(rnd as u32).to_le_bytes());
    out[4..].copy_from_slice(&(lane as u32).to_le_bytes());
    out
}

/// `x^0 .. x^{2a-2}`.
fn powers(x: &Ring64Ntt) -> Vec<Ring64Ntt> {
    let mut p = vec![Ring64Ntt::ONE; 2 * LAB_ARITY - 1];
    for k in 1..p.len() {
        p[k] = p[k - 1].mul(x);
    }
    p
}

/// `sum_i x^i l_i` over the `a` blocks of a padded linear form.
fn fold_linear(l: &[Ring64Ntt], bw: usize, x_pow: &[Ring64Ntt]) -> Vec<Ring64Ntt> {
    par::map_range(bw, 256, |k| {
        let mut acc = [0u128; RING_DIM];
        for a in 0..LAB_ARITY {
            let lv = &l[a * bw + k];
            let m = &x_pow[a];
            for s in 0..RING_DIM {
                acc[s] += lv.0[s].value() as u128 * m.0[s].value() as u128;
            }
        }
        Ring64Ntt(acc.map(Fp::from_u128))
    })
}

fn fold_rhs(rhs: &Ring64Ntt, cross: &[Ring64Ntt], x_pow: &[Ring64Ntt]) -> Ring64Ntt {
    let a = LAB_ARITY as isize;
    let mut out = rhs.mul(&x_pow[LAB_ARITY - 1]);
    let mut idx = 0;
    for d in -(a - 1)..=(a - 1) {
        if d == 0 {
            continue;
        }
        out = out.add(&cross[idx].mul(&x_pow[(a - 1 + d) as usize]));
        idx += 1;
    }
    out
}

fn fold_commitments(blocks: &[AkitaCommitment], x_pow: &[Ring64Ntt]) -> AkitaCommitment {
    let mut acc = AkitaCommitment::ZERO;
    for (b, t) in blocks.iter().enumerate() {
        let m = &x_pow[LAB_ARITY - 1 - b];
        for r in 0..SIS_RANK {
            acc.0[r] = acc.0[r].add(&t.0[r].mul(m));
        }
    }
    acc
}

/// Lane `k` over `u' = G^{-1}(z)`: position `p * LIMBS + m` gets
/// `2^{13 m} (lf[p] + sum_r alpha^{r+1} A[r][p])`; `rhs' = rhs_f + sum_r alpha^{r+1} T_z[r]`.
fn batch_into_lane(
    crs: &LabradorCrs,
    lf: &[Ring64Ntt],
    rhs_f: Ring64Ntt,
    t_z: &AkitaCommitment,
    alpha: &Ring64Ntt,
) -> (Vec<Ring64Ntt>, Ring64Ntt) {
    let mut a_pows = [Ring64Ntt::ZERO; SIS_RANK];
    let mut cur = *alpha;
    let mut rhs = rhs_f;
    for r in 0..SIS_RANK {
        a_pows[r] = cur;
        rhs = rhs.add(&t_z.0[r].mul(&cur));
        cur = cur.mul(alpha);
    }
    let radix: [Fp; LAB_DECOMP_LIMBS] =
        core::array::from_fn(|m| Fp::new(1u64 << (LAB_DECOMP_BITS as usize * m)));
    let base: Vec<Ring64Ntt> = par::map_range(lf.len(), 256, |p| {
        let mut acc = [0u128; RING_DIM];
        for s in 0..RING_DIM {
            acc[s] = lf[p].0[s].value() as u128;
        }
        for r in 0..SIS_RANK {
            let m = &crs.mats[r][p];
            let ap = &a_pows[r];
            for s in 0..RING_DIM {
                acc[s] += m.0[s].value() as u128 * ap.0[s].value() as u128;
            }
        }
        Ring64Ntt(acc.map(Fp::from_u128))
    });
    let mut out = Vec::with_capacity(lf.len() * LAB_DECOMP_LIMBS);
    for b in &base {
        for r in &radix {
            out.push(b.scale_fp(*r));
        }
    }
    (out, rhs)
}

/// Prover state after the input witness has been committed.
pub struct LabradorCommitted {
    n0: usize,
    u_ntt: Vec<Ring64Ntt>,
    blocks: Vec<AkitaCommitment>,
}

impl LabradorCommitted {
    pub fn blocks(&self) -> &[AkitaCommitment] {
        &self.blocks
    }
}

/// Commit the input witness in `LAB_ARITY` blocks and absorb the block commitments. Must run before
/// any challenge used to build the linear forms handed to [`prove_labrador`].
pub fn labrador_commit(crs: &LabradorCrs, tr: &mut Transcript, witness: &[Ring64Coeff]) -> LabradorCommitted {
    debug_assert!(witness.iter().all(|w| w.norm_inf() <= LAB_INPUT_INF as u64));
    let n0 = witness.len();
    let bw = default_schedule(n0)[0];
    let mut u_ntt: Vec<Ring64Ntt> = par::map_range(n0, 256, |j| witness[j].to_ntt());
    u_ntt.resize(LAB_ARITY * bw, Ring64Ntt::ZERO);
    let blocks = block_commits(crs, &u_ntt, bw);
    tr.absorb(b"labrador/n0", &(n0 as u64).to_le_bytes());
    absorb_blocks(tr, &blocks);
    LabradorCommitted { n0, u_ntt, blocks }
}

/// Verifier counterpart of [`labrador_commit`].
pub fn absorb_labrador_commit(tr: &mut Transcript, n0: usize, proof: &LabradorProof) -> Result<(), LabradorError> {
    if proof.initial_blocks.len() != LAB_ARITY {
        return Err(LabradorError::Shape);
    }
    tr.absorb(b"labrador/n0", &(n0 as u64).to_le_bytes());
    absorb_blocks(tr, &proof.initial_blocks);
    Ok(())
}

fn absorb_cross(tr: &mut Transcript, cross: &[Vec<Ring64Ntt>; LIN_LANES]) {
    for lane in cross {
        for ring in lane {
            tr.absorb(b"labrador/laurent", &ring.to_wire_bytes());
        }
    }
}

pub fn prove_labrador(
    crs: &LabradorCrs,
    tr: &mut Transcript,
    committed: LabradorCommitted,
    mut lanes: [Vec<Ring64Ntt>; LIN_LANES],
    mut rhs: [Ring64Ntt; LIN_LANES],
) -> LabradorProof {
    let LabradorCommitted { n0, mut u_ntt, blocks } = committed;
    assert!(lanes.iter().all(|l| l.len() == n0));
    let schedule = default_schedule(n0);
    let initial_blocks = blocks.clone();
    let mut blocks = blocks;
    let mut rounds = Vec::with_capacity(schedule.len());
    let a = LAB_ARITY as isize;

    for (rnd, &bw) in schedule.iter().enumerate() {
        debug_assert_eq!(u_ntt.len(), LAB_ARITY * bw);
        for l in lanes.iter_mut() {
            l.resize(LAB_ARITY * bw, Ring64Ntt::ZERO);
        }
        let laurent_cross: [Vec<Ring64Ntt>; LIN_LANES] = core::array::from_fn(|k| {
            let mut out = Vec::with_capacity(2 * LAB_ARITY - 2);
            for d in -(a - 1)..=(a - 1) {
                if d == 0 {
                    continue;
                }
                let mut coeff = Ring64Ntt::ZERO;
                for i in 0..LAB_ARITY {
                    let j = i as isize - d;
                    if (0..a).contains(&j) {
                        let j = j as usize;
                        coeff = coeff.add(&dot_ring_ntt(
                            &lanes[k][i * bw..(i + 1) * bw],
                            &u_ntt[j * bw..(j + 1) * bw],
                        ));
                    }
                }
                out.push(coeff);
            }
            out
        });
        absorb_cross(tr, &laurent_cross);
        let (_, x) = sample_fold_challenge(tr, &round_label(rnd, 0));
        let x_pow = powers(&x);

        let z_ntt: Vec<Ring64Ntt> = par::map_range(bw, 256, |j| {
            let mut acc = Ring64Ntt::ZERO;
            for b in 0..LAB_ARITY {
                acc = acc.add(&u_ntt[b * bw + j].mul(&x_pow[LAB_ARITY - 1 - b]));
            }
            acc
        });
        let lf: [Vec<Ring64Ntt>; LIN_LANES] = core::array::from_fn(|k| fold_linear(&lanes[k], bw, &x_pow));
        let rhs_f: [Ring64Ntt; LIN_LANES] = core::array::from_fn(|k| fold_rhs(&rhs[k], &laurent_cross[k], &x_pow));
        let t_z = fold_commitments(&blocks, &x_pow);
        let z_coeff: Vec<Ring64Coeff> = par::map_range(bw, 256, |j| z_ntt[j].to_coeff());

        if rnd + 1 == schedule.len() {
            rounds.push(LabradorRoundProof { laurent_cross, next_blocks: None });
            let final_witness = z_coeff.iter().map(Ring64Coeff::centered_coeffs).collect();
            return LabradorProof { initial_blocks, rounds, final_witness };
        }

        let next_bw = schedule[rnd + 1];
        let mut next_ntt: Vec<Ring64Ntt> = par::map_range(bw, 64, |j| {
            decompose_balanced(&z_coeff[j], LAB_DECOMP_BITS, LAB_DECOMP_LIMBS)
        })
        .into_iter()
        .flatten()
        .map(|c| c.to_ntt())
        .collect();
        next_ntt.resize(LAB_ARITY * next_bw, Ring64Ntt::ZERO);
        let next_blocks = block_commits(crs, &next_ntt, next_bw);
        absorb_blocks(tr, &next_blocks);

        for k in 0..LIN_LANES {
            let alpha = sample_uniform_ring(tr, &round_label(rnd, k + 1));
            let (l_next, r_next) = batch_into_lane(crs, &lf[k], rhs_f[k], &t_z, &alpha);
            lanes[k] = l_next;
            rhs[k] = r_next;
        }
        rounds.push(LabradorRoundProof { laurent_cross, next_blocks: Some(next_blocks.clone()) });
        blocks = next_blocks;
        u_ntt = next_ntt;
    }
    unreachable!("schedule is never empty")
}

/// Verify a [`LabradorProof`] after [`absorb_labrador_commit`] and the caller's lane construction.
pub fn verify_labrador(
    crs: &LabradorCrs,
    tr: &mut Transcript,
    mut lanes: [Vec<Ring64Ntt>; LIN_LANES],
    mut rhs: [Ring64Ntt; LIN_LANES],
    proof: &LabradorProof,
) -> Result<(), LabradorError> {
    let n0 = lanes[0].len();
    if lanes.iter().any(|l| l.len() != n0) || proof.initial_blocks.len() != LAB_ARITY {
        return Err(LabradorError::Shape);
    }
    let schedule = default_schedule(n0);
    if proof.rounds.len() != schedule.len() || schedule[0] > crs.max_block_width() {
        return Err(LabradorError::Shape);
    }
    let mut blocks: &[AkitaCommitment] = &proof.initial_blocks;

    for (rnd, (step, &bw)) in proof.rounds.iter().zip(&schedule).enumerate() {
        let is_final = rnd + 1 == schedule.len();
        if step.laurent_cross.iter().any(|c| c.len() != 2 * LAB_ARITY - 2)
            || step.next_blocks.is_some() == is_final
            || step.next_blocks.as_ref().is_some_and(|b| b.len() != LAB_ARITY)
        {
            return Err(LabradorError::Shape);
        }
        for l in lanes.iter_mut() {
            l.resize(LAB_ARITY * bw, Ring64Ntt::ZERO);
        }
        absorb_cross(tr, &step.laurent_cross);
        let (_, x) = sample_fold_challenge(tr, &round_label(rnd, 0));
        let x_pow = powers(&x);
        let lf: [Vec<Ring64Ntt>; LIN_LANES] = core::array::from_fn(|k| fold_linear(&lanes[k], bw, &x_pow));
        let rhs_f: [Ring64Ntt; LIN_LANES] =
            core::array::from_fn(|k| fold_rhs(&rhs[k], &step.laurent_cross[k], &x_pow));
        let t_z = fold_commitments(blocks, &x_pow);

        if is_final {
            return check_final(crs, &lf, &rhs_f, &t_z, &proof.final_witness);
        }
        let next_blocks = step.next_blocks.as_ref().expect("checked above");
        absorb_blocks(tr, next_blocks);
        for k in 0..LIN_LANES {
            let alpha = sample_uniform_ring(tr, &round_label(rnd, k + 1));
            let (l_next, r_next) = batch_into_lane(crs, &lf[k], rhs_f[k], &t_z, &alpha);
            lanes[k] = l_next;
            rhs[k] = r_next;
        }
        blocks = next_blocks;
    }
    Err(LabradorError::Shape)
}

/// Final-round checks: every linear lane, all `SIS_RANK` Ajtai rows, then the infinity norm.
pub fn check_final(
    crs: &LabradorCrs,
    lf: &[Vec<Ring64Ntt>; LIN_LANES],
    rhs_f: &[Ring64Ntt; LIN_LANES],
    t_z: &AkitaCommitment,
    final_witness: &[[i64; RING_DIM]],
) -> Result<(), LabradorError> {
    let bw = lf[0].len();
    if final_witness.len() != bw {
        return Err(LabradorError::Shape);
    }
    let z_ntt: Vec<Ring64Ntt> =
        par::map_range(bw, 256, |j| Ring64Coeff::from_signed(final_witness[j]).to_ntt());
    for k in 0..LIN_LANES {
        if dot_ring_ntt(&lf[k], &z_ntt) != rhs_f[k] {
            return Err(LabradorError::LinearLane);
        }
    }
    if crs.commit_slice(&z_ntt) != *t_z {
        return Err(LabradorError::AjtaiCommitment);
    }
    if final_witness.iter().flatten().any(|v| v.unsigned_abs() > FINAL_MAX_ABS as u64) {
        return Err(LabradorError::NormBound);
    }
    Ok(())
}

impl LabradorProof {
    pub fn wire_bytes(&self) -> usize {
        let commits = self.initial_blocks.len()
            + self.rounds.iter().map(|r| r.next_blocks.as_ref().map_or(0, Vec::len)).sum::<usize>();
        let cross: usize = self
            .rounds
            .iter()
            .map(|r| r.laurent_cross.iter().map(Vec::len).sum::<usize>())
            .sum();
        let max_abs = self.final_witness.iter().flatten().map(|v| v.unsigned_abs()).max().unwrap_or(0);
        let signed_bits = (64 - max_abs.leading_zeros() as usize).max(1) + 1;
        let final_bytes = (self.final_witness.len() * RING_DIM * signed_bits).div_ceil(8) + 1;
        commits * COMMIT_WIRE_BYTES + cross * RING_WIRE_BYTES + final_bytes
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;

    fn random_instance(n0: usize, seed: u64) -> (LabradorCrs, Vec<Ring64Coeff>, [Vec<Ring64Ntt>; LIN_LANES]) {
        let mut rng = SplitMix64::new(seed);
        let crs = LabradorCrs::setup(n0.div_ceil(LAB_ARITY), [seed as u8; 32]);
        let witness: Vec<Ring64Coeff> = (0..n0)
            .map(|_| {
                Ring64Coeff::from_signed(core::array::from_fn(|_| {
                    (rng.next_u64() % 2049) as i64 - 1024
                }))
            })
            .collect();
        let lanes = core::array::from_fn(|_| {
            (0..n0).map(|_| Ring64Ntt(core::array::from_fn(|_| rng.fp()))).collect()
        });
        (crs, witness, lanes)
    }

    fn rhs_of(lanes: &[Vec<Ring64Ntt>; LIN_LANES], witness: &[Ring64Coeff]) -> [Ring64Ntt; LIN_LANES] {
        let w_ntt: Vec<Ring64Ntt> = witness.iter().map(Ring64Coeff::to_ntt).collect();
        core::array::from_fn(|k| dot_ring_ntt(&lanes[k], &w_ntt))
    }

    fn prove(n0: usize, seed: u64) -> (LabradorCrs, [Vec<Ring64Ntt>; LIN_LANES], [Ring64Ntt; LIN_LANES], LabradorProof) {
        let (crs, witness, lanes) = random_instance(n0, seed);
        let rhs = rhs_of(&lanes, &witness);
        let mut tr = Transcript::new(b"lab-test");
        let committed = labrador_commit(&crs, &mut tr, &witness);
        let proof = prove_labrador(&crs, &mut tr, committed, lanes.clone(), rhs);
        (crs, lanes, rhs, proof)
    }

    fn verify(
        crs: &LabradorCrs,
        lanes: &[Vec<Ring64Ntt>; LIN_LANES],
        rhs: [Ring64Ntt; LIN_LANES],
        proof: &LabradorProof,
    ) -> Result<(), LabradorError> {
        let mut tr = Transcript::new(b"lab-test");
        absorb_labrador_commit(&mut tr, lanes[0].len(), proof)?;
        verify_labrador(crs, &mut tr, lanes.clone(), rhs, proof)
    }

    #[test]
    fn multi_round_completeness_and_wrong_claim_rejection() {
        for n0 in [7usize, 1500, 2600] {
            let (crs, lanes, rhs, proof) = prove(n0, n0 as u64);
            assert_eq!(proof.rounds.len(), default_schedule(n0).len());
            assert!(proof.final_witness.iter().flatten().all(|v| v.abs() <= FINAL_MAX_ABS));
            verify(&crs, &lanes, rhs, &proof).unwrap();
            let mut bad = rhs;
            bad[2] = bad[2].add(&Ring64Ntt::ONE);
            assert!(verify(&crs, &lanes, bad, &proof).is_err());
        }
        assert!(default_schedule(2600).len() >= 3);
    }

    /// The pre-fix verifier only checked `<l, z> == rhs` (one collapsed ring equation per lane) with a
    /// `3 * 2^58` norm bound. A final witness `z + delta` with `delta` in the common kernel of the
    /// folded linear forms satisfies every such equation, yet is rejected by the rank-12 check.
    #[test]
    fn tooth_forged_final_witness_satisfying_only_the_linear_forms_is_rejected() {
        let n0 = 40; // single round: bw = 10
        let (crs, witness, lanes) = random_instance(n0, 99);
        let rhs = rhs_of(&lanes, &witness);
        let mut tr = Transcript::new(b"lab-test");
        let committed = labrador_commit(&crs, &mut tr, &witness);
        let proof = prove_labrador(&crs, &mut tr, committed, lanes.clone(), rhs);
        assert_eq!(proof.rounds.len(), 1);
        verify(&crs, &lanes, rhs, &proof).unwrap();

        // Replay the verifier's folding to get the final linear forms.
        let mut vtr = Transcript::new(b"lab-test");
        absorb_labrador_commit(&mut vtr, n0, &proof).unwrap();
        let bw = default_schedule(n0)[0];
        let padded: [Vec<Ring64Ntt>; LIN_LANES] = core::array::from_fn(|k| {
            let mut l = lanes[k].clone();
            l.resize(LAB_ARITY * bw, Ring64Ntt::ZERO);
            l
        });
        absorb_cross(&mut vtr, &proof.rounds[0].laurent_cross);
        let (_, x) = sample_fold_challenge(&mut vtr, &round_label(0, 0));
        let x_pow = powers(&x);
        let lf: [Vec<Ring64Ntt>; LIN_LANES] = core::array::from_fn(|k| fold_linear(&padded[k], bw, &x_pow));
        let rhs_f: [Ring64Ntt; LIN_LANES] =
            core::array::from_fn(|k| fold_rhs(&rhs[k], &proof.rounds[0].laurent_cross[k], &x_pow));
        let t_z = fold_commitments(&proof.initial_blocks, &x_pow);
        check_final(&crs, &lf, &rhs_f, &t_z, &proof.final_witness).unwrap();

        // Slot-wise kernel of the 3 x 4 system `lf[k][0..4]`: delta_j = (-1)^j det(minor_j).
        let det3 = |m: [[Fp; 3]; 3]| {
            m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
                + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
        };
        let mut delta = [Ring64Ntt::ZERO; 4];
        for s in 0..RING_DIM {
            for j in 0..4 {
                let cols: Vec<usize> = (0..4).filter(|&c| c != j).collect();
                let m: [[Fp; 3]; 3] = core::array::from_fn(|k| core::array::from_fn(|c| lf[k][cols[c]].0[s]));
                let d = det3(m);
                delta[j].0[s] = if j % 2 == 0 { d } else { -d };
            }
        }
        let mut forged = proof.final_witness.clone();
        for j in 0..4 {
            let sum = Ring64Coeff::from_signed(forged[j]).to_ntt().add(&delta[j]);
            forged[j] = sum.to_coeff().centered_coeffs();
        }
        let forged_ntt: Vec<Ring64Ntt> = forged.iter().map(|r| Ring64Coeff::from_signed(*r).to_ntt()).collect();
        for k in 0..LIN_LANES {
            assert_eq!(dot_ring_ntt(&lf[k], &forged_ntt), rhs_f[k], "forgery satisfies lane {k}");
        }
        assert_eq!(
            check_final(&crs, &lf, &rhs_f, &t_z, &forged),
            Err(LabradorError::AjtaiCommitment)
        );
        let mut forged_proof = proof.clone();
        forged_proof.final_witness = forged;
        assert_eq!(verify(&crs, &lanes, rhs, &forged_proof), Err(LabradorError::AjtaiCommitment));
    }

    #[test]
    fn tampered_block_commitments_and_oversized_witness_are_rejected() {
        let (crs, lanes, rhs, proof) = prove(1500, 5);
        let mut bad = proof.clone();
        bad.initial_blocks[1].0[3] = bad.initial_blocks[1].0[3].add(&Ring64Ntt::ONE);
        assert!(verify(&crs, &lanes, rhs, &bad).is_err());
        let mut bad = proof.clone();
        let nb = bad.rounds[0].next_blocks.as_mut().unwrap();
        nb[0].0[0] = nb[0].0[0].add(&Ring64Ntt::ONE);
        assert!(verify(&crs, &lanes, rhs, &bad).is_err());

        // An all-zero final witness passes the Ajtai and linear checks only for the zero statement;
        // a witness above `FINAL_MAX_ABS` is rejected by the norm check even when everything else holds.
        let crs1 = LabradorCrs::setup(1, [1; 32]);
        let zero_lanes: [Vec<Ring64Ntt>; LIN_LANES] = core::array::from_fn(|_| vec![Ring64Ntt::ZERO]);
        let lf = zero_lanes.clone();
        let big = [[FINAL_MAX_ABS + 1; RING_DIM]];
        let t_z = crs1.commit_slice(&[Ring64Coeff::from_signed(big[0]).to_ntt()]);
        assert_eq!(
            check_final(&crs1, &lf, &[Ring64Ntt::ZERO; LIN_LANES], &t_z, &big),
            Err(LabradorError::NormBound)
        );
    }
}
