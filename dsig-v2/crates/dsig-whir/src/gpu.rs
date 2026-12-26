//! Optional Vulkan GPU backend for `dsig-whir` (`--features vulkan`).
//!
//! Runs round-0 Reed–Solomon low-degree extension, ZK mask-line evaluation (`params.zk() == true`),
//! and 50-byte (`400`-bit) `TurboSHAKE256` Merkle tree commitment on the GPU via `dsig-vulkan`,
//! keeping the committed fiber codeword and Merkle heap resident in VRAM for selective open
//! gathers + deduplicated Octopus siblings. Non-ZK commitments hash directly from VRAM with zero
//! host codeword bounce; ZK commitments currently pack `(tree_nonce, salt, fiber, mask)` leaves on
//! host before uploading to the GPU Merkle builder. Proofs are bit-identical to CPU [`crate::commit`]
//! / [`crate::open`] and verify under standard [`crate::verify`].

use std::fmt;

use std::sync::Arc;

use dsig_field::poly::{fold, horner};
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::quadratic_message;
use dsig_field::{Ext5, Fp, Transcript};
use dsig_vulkan::whir::GpuWhirOracle;

use crate::domain::{fiber_point, mobius, pow_point};
use crate::merkle::{Digest, TurboShake400};
use crate::params::WhirParams;
use crate::proof::{Commitment, Opening, RoundProof, WhirError, WhirProof};
use crate::prover::{Round0, Streamed, round0_with_coeffs};
use crate::sumcheck::{add_base_pow_terms, add_ext_term, fold_coeffs, powers_from_one, sumcheck_step};
use crate::verifier::{bind_statement, check_grinding, find_grinding_nonce, sample_queries};
use crate::zk::Blinding;

/// Error returned by GPU-accelerated WHIR proving.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GpuWhirError {
    Vulkan(dsig_vulkan::Error),
    Whir(WhirError),
}

impl fmt::Display for GpuWhirError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Vulkan(e) => write!(f, "Vulkan error: {e}"),
            Self::Whir(e) => write!(f, "WHIR error: {e:?}"),
        }
    }
}

impl std::error::Error for GpuWhirError {}

impl From<dsig_vulkan::Error> for GpuWhirError {
    fn from(e: dsig_vulkan::Error) -> Self {
        Self::Vulkan(e)
    }
}

impl From<WhirError> for GpuWhirError {
    fn from(e: WhirError) -> Self {
        Self::Whir(e)
    }
}

/// VRAM-resident WHIR prover state returned by [`commit_gpu`]. Consumed by value in [`open_gpu`]
/// so a zero-knowledge commitment can never be opened twice.
pub struct GpuProverState {
    params: WhirParams,
    commitment: Commitment,
    coeffs: Vec<Fp>,
    oracle: GpuWhirOracle,
    blinding: Option<Blinding>,
    mask_values: Vec<Ext5>,
}

impl GpuProverState {
    pub fn commitment(&self) -> &Commitment {
        &self.commitment
    }

    pub fn oracle(&self) -> &GpuWhirOracle {
        &self.oracle
    }
}

/// GPU-accelerated round-0 commitment for any [`WhirParams`] (both `zk = false` and `zk = true`),
/// matching [`crate::commit`] bit-for-bit (`Commitment.root` and `Commitment.tree_nonce`) while
/// keeping the fiber codeword and 50-byte (`400`-bit) Merkle heap resident in VRAM.
pub fn commit_gpu(
    dev: &dsig_vulkan::Device,
    params: &WhirParams,
    evals: &[Fp],
    rng: &mut XofRng,
) -> Result<(Commitment, GpuProverState), dsig_vulkan::Error> {
    let expected = 1usize << params.num_vars();
    if evals.len() != expected {
        return Err(dsig_vulkan::Error::Shape(format!(
            "evals len {} != 2^{}",
            evals.len(),
            params.num_vars()
        )));
    }
    let s = &params.schedule;
    let r0 = s.rounds[0];
    let mut coeffs = evals.to_vec();
    mobius(&mut coeffs);
    let fibers = r0.fibers();
    let blinding = params.zk().then(|| Blinding::sample(rng, s.blind_cells, s.mask_dim, fibers));
    let (oracle, mask_values, commitment) = match &blinding {
        Some(b) => {
            coeffs.extend_from_slice(&b.blinders);
            debug_assert_eq!(coeffs.len(), r0.dim);
            let zk = dev.whir_lde_commit_zk_fp(
                &coeffs,
                &b.mask,
                r0.log_domain,
                r0.fold_vars,
                b.tree_nonce,
                &b.salts,
            )?;
            let comm = Commitment { root: zk.root(), tree_nonce: Some(b.tree_nonce) };
            (zk.oracle, zk.mask_values, comm)
        }
        None => {
            debug_assert_eq!(coeffs.len(), r0.dim);
            let oracle = dev.whir_lde_commit_fp(&coeffs, r0.log_domain, r0.fold_vars)?;
            let comm = Commitment { root: oracle.root(), tree_nonce: None };
            (oracle, Vec::new(), comm)
        }
    };
    let state = GpuProverState {
        params: params.clone(),
        commitment,
        coeffs,
        oracle,
        blinding,
        mask_values,
    };
    Ok((commitment, state))
}

fn open_initial_gpu(
    dev: &dsig_vulkan::Device,
    state: &GpuProverState,
    queries: &[usize],
) -> Result<Opening, dsig_vulkan::Error> {
    let (base, siblings) = state.oracle.open_fp(dev, queries)?;
    let mut o = Opening { base, siblings, ..Opening::default() };
    if let Some(b) = &state.blinding {
        o.ext.reserve(queries.len());
        o.salts.reserve(queries.len());
        for &q in queries {
            o.ext.push(state.mask_values[q]);
            o.salts.push(b.salts[q]);
        }
    }
    Ok(o)
}

/// GPU-accelerated WHIR opening consuming a VRAM-resident [`GpuProverState`] (supports both plain
/// and zero-knowledge modes). Round-0 queries gather only opened fibers and Octopus siblings from
/// VRAM over PCIe; the output [`WhirProof`] verifies under standard [`crate::verify`].
pub fn open_gpu(
    dev: &dsig_vulkan::Device,
    params: &WhirParams,
    mut state: GpuProverState,
    claims: &[(Vec<Ext5>, Ext5)],
    transcript: &mut Transcript,
) -> Result<WhirProof, GpuWhirError> {
    if *params != state.params {
        return Err(WhirError::Shape.into());
    }
    let t = transcript;
    bind_statement(params, &state.commitment, claims, t)?;
    let s = &params.schedule;
    let rounds = &s.rounds;

    let mask = state.blinding.as_ref().map(|b| b.mask.as_slice());
    let Round0 { ood, first, coef, mut hyp, mut w, mut sigma, r: r0_chal, beta, .. } =
        round0_with_coeffs::<_, TurboShake400>(params, &state.coeffs, mask, claims, t);
    state.coeffs = Vec::new();

    let mut coef = Arc::new(coef);
    let mut proofs = Vec::with_capacity(rounds.len());
    let mut pow_nonces = Vec::new();
    let mut later: Option<Streamed> = None;
    let mut pending = Some(first);
    for (i, spec) in rounds.iter().enumerate() {
        let mut rp = pending.take().unwrap_or(RoundProof {
            sumcheck: Vec::new(),
            mask_claim: None,
            next_root: None,
            next_ood: Vec::new(),
            opening: Opening::default(),
        });
        let mut r_round = if i == 0 { r0_chal.clone() } else { Vec::with_capacity(spec.fold_vars) };
        if i > 0 {
            for _ in 0..spec.fold_vars {
                let msg = quadratic_message(&hyp, &w);
                let (r, next) = sumcheck_step(t, sigma, msg);
                rp.sumcheck.push(msg);
                sigma = next;
                r_round.push(r);
                hyp = fold(&hyp, r);
                w = fold(&w, r);
                coef = Arc::new(fold_coeffs(&coef, r));
            }
        }
        if i + 1 < rounds.len() {
            let next = rounds[i + 1];
            let streamed = Streamed::<TurboShake400>::new(Arc::clone(&coef), next.log_domain, next.fold_vars);
            let root: Digest = streamed.tree.root();
            t.absorb_digest(b"whir/root", &root);
            rp.next_root = Some(root);
            let omegas = t.challenge_exts(spec.ood_next);
            rp.next_ood = omegas.iter().map(|x| horner(&coef, *x)).collect();
            t.absorb_ext(b"whir/ood", &rp.next_ood);
            let nonce = find_grinding_nonce(t, spec);
            check_grinding(t, spec, nonce, i).expect("the nonce was found from this state");
            pow_nonces.extend(nonce);
            let queries = sample_queries(t, spec);
            rp.opening = match &later {
                None => open_initial_gpu(dev, &state, &queries)?,
                Some(prev) => prev.open_slice(&queries),
            };
            let ys: Vec<Fp> = queries.iter().map(|&q| fiber_point(spec.log_domain, spec.fold_vars, q)).collect();
            let shift = crate::verifier::fold_opened(
                *spec, &rp.opening, &queries, &r_round, if i == 0 { beta } else { None },
            );
            let gamma = t.challenge_ext();
            let cs = powers_from_one(gamma, omegas.len() + ys.len());
            sigma += cs.iter().zip(rp.next_ood.iter().chain(&shift)).map(|(c, v)| *c * *v).sum::<Ext5>();
            let rem = w.len().trailing_zeros() as usize;
            for (c, x) in cs.iter().zip(&omegas) {
                add_ext_term(&mut w, *c, &pow_point(*x, rem));
            }
            add_base_pow_terms(&mut w, &cs[omegas.len()..], &ys);
            later = Some(streamed);
        } else {
            t.absorb_ext(b"whir/final", &coef);
            let nonce = find_grinding_nonce(t, spec);
            check_grinding(t, spec, nonce, i).expect("the nonce was found from this state");
            pow_nonces.extend(nonce);
            let queries = sample_queries(t, spec);
            rp.opening = match &later {
                None => open_initial_gpu(dev, &state, &queries)?,
                Some(prev) => prev.open_compressed(&queries, &r_round),
            };
        }
        proofs.push(rp);
    }
    debug_assert_eq!(coef.len(), s.final_dim);
    Ok(WhirProof { ood, rounds: proofs, final_poly: Arc::unwrap_or_clone(coef), pow_nonces })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{commit, open, verify};
    use dsig_field::poly::mle_eval_base;

    #[test]
    fn cpu_reference_zk_whir_commit_matches_dsig_whir_bit_for_bit() {
        for n in [10usize, 12] {
            let params = WhirParams::new(n, true).unwrap();
            let mut rng = XofRng::from_seed([0x55; 32]);
            let evals: Vec<Fp> = (0..1 << n).map(|_| rng.fp()).collect();
            let (comm, _) = commit(&params, &evals, &mut XofRng::from_seed([0xaa; 32]));

            let mut rng2 = XofRng::from_seed([0xaa; 32]);
            let r0 = params.schedule.rounds[0];
            let mut coeffs = evals;
            mobius(&mut coeffs);
            let b = Blinding::sample(&mut rng2, params.schedule.blind_cells, params.schedule.mask_dim, r0.fibers());
            coeffs.extend_from_slice(&b.blinders);
            let cwords: Vec<u64> = coeffs.iter().map(|x| x.value()).collect();
            let (_fibers, _masks, tree) = dsig_vulkan::cpu::whir_lde_commit_zk_words(
                &cwords,
                &b.mask,
                r0.log_domain,
                r0.fold_vars,
                b.tree_nonce,
                &b.salts,
            )
            .unwrap();
            assert_eq!(tree.root(), comm.root, "ZK WHIR root mismatch at n={n}");
        }
    }

    #[test]
    fn gpu_commit_and_open_matches_cpu_for_plain_and_zk() {
        let Ok(dev) = dsig_vulkan::Device::open() else {
            return;
        };
        for zk in [false, true] {
            let params = WhirParams::new(12, zk).unwrap();
            let mut rng = XofRng::from_seed([0x19; 32]);
            let evals: Vec<Fp> = (0..1 << 12).map(|_| rng.fp()).collect();
            let z: Vec<Ext5> = (0..12).map(|_| rng.ext5()).collect();
            let v = mle_eval_base(&evals, &z);
            let claims = vec![(z, v)];

            let (cpu_comm, cpu_st) = commit(&params, &evals, &mut XofRng::from_seed([0x42; 32]));
            let (gpu_comm, gpu_st) = commit_gpu(&dev, &params, &evals, &mut XofRng::from_seed([0x42; 32])).unwrap();
            assert_eq!(gpu_comm, cpu_comm, "commitment mismatch (zk={zk})");

            let cpu_proof = open(&params, cpu_st, &claims, &mut Transcript::new(b"whir-gpu")).unwrap();
            let gpu_proof = open_gpu(&dev, &params, gpu_st, &claims, &mut Transcript::new(b"whir-gpu")).unwrap();
            assert_eq!(gpu_proof, cpu_proof, "proof bytes mismatch (zk={zk})");
            verify(&params, &gpu_comm, &claims, &gpu_proof, &mut Transcript::new(b"whir-gpu")).unwrap();
        }
    }
}
