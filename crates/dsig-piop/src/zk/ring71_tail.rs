//! Hybrid hiding PCS for unified linked two-phase proofs: 400-bit-Merkle hiding WHIR Round-0 on
//! `(batch, psi, late)` combined with a `Ring71` + Outer-Committed `LaBRADOR` (`dsig-lattice-pcs`)
//! algebraic tail over the Round-0 masked folded polynomials `(g_A, g_B, g_R)`.
//!
//! # Zero-knowledge & Soundness
//! - Each Round-0 commitment `X ∈ {batch, psi, late}` runs standard hiding WHIR Round-0
//!   (`dsig_whir::zk`), producing `g_X = Fold(Z_X, r_X) + beta_X R_X` of degree `< D_X` with
//!   400-bit (`50 B`) salted Merkle trees, `[DKT26]` `JohnsonLinear` proximity, and `>= 128`-bit
//!   `[CDHZ25]` QROM soundness across all Round-0 terms and the 3-way union-bounded shift queries.
//! - By `dsig_whir::zk` Lemma D, `(g_A, g_B, g_R)` are statistically uniform subject to their
//!   Round-0 linear claims (`<= 2^-240` distance), independent of the committed witnesses.
//! - The prover packs the `5 * (D_A + D_B + D_R)` `Fp61` limbs of `(g_A, g_B, g_R)` into a single
//!   `2^18`-element `Ring71` commitment `root_g` BEFORE PoW grinding and shift queries, then opens
//!   all `3` Round-0 linear claims and all `q_A + q_B + q_R` univariate shift evaluations in one
//!   batched linear form via `dsig_lattice_pcs` (`delta_0 <= 1.0045`, `>= 128`-bit Module-SIS).
//! - Degree bounds `deg(g_X) < D_X` hold structurally by construction (no higher coefficients
//!   exist in the committed vector), and `root_g` + `AkitaProof` are deterministic functions of
//!   the already-masked `(g_A, g_B, g_R)`, preserving exact statistical HVZK.

use std::sync::OnceLock;

use dsig_field::pack::{BitReader, BitWriter};
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp, Transcript, par, poly};
use dsig_lattice_pcs::commit::{AkitaCommitment, commit_fp_int16};
use dsig_lattice_pcs::params::{AkitaParams, ColumnKind};
use dsig_lattice_pcs::prover::{AkitaProof, LinearForm, prove_open_linear};
use dsig_lattice_pcs::verifier::verify_open_linear;
use dsig_whir::round0::{
    bind_round0, check_grind, grind_and_absorb, monomial_weights, open_round0_queries,
    prove_round0, read_opening_packed, read_sc_packed, round0_params, sample_round0_queries,
    verify_round0_opening, verify_round0_steps, write_opening_packed, write_sc_packed,
};
use dsig_whir::{Commitment as WhirCommitment, Opening, ProverState, WhirError, WhirParams};

/// Transparent CRS seed for the `Ring71` tail commitment (`AkitaParams::setup`).
const TAIL_CRS_SEED: [u8; 32] = *b"dsig-piop/ring71-whir-tail/v1\0\0\0";

/// Single PoW grinding round bits covering the 3-way shift query challenge (`A0`, `B0`, `R0`).
pub(crate) const TAIL_GRIND_BITS: usize = 26;

/// `log2` scalar length of the `Ring71` tail vector (`2^18 = 262,144 >= 5 * (D_A + D_B + D_R)`).
pub(crate) const TAIL_AKITA_VARS: usize = 18;

/// Conservative interactive challenge-round count fed into `[CDHZ25]` `qrom_bits` across all
/// Round-0 steps, shift PoW, batching challenge, and tail opening sumcheck.
const TAIL_CHALLENGE_ROUNDS: usize = 64;

const EXT5_BASIS: [Ext5; 5] = [
    Ext5([Fp::ONE, Fp::ZERO, Fp::ZERO, Fp::ZERO, Fp::ZERO]),
    Ext5([Fp::ZERO, Fp::ONE, Fp::ZERO, Fp::ZERO, Fp::ZERO]),
    Ext5([Fp::ZERO, Fp::ZERO, Fp::ONE, Fp::ZERO, Fp::ZERO]),
    Ext5([Fp::ZERO, Fp::ZERO, Fp::ZERO, Fp::ONE, Fp::ZERO]),
    Ext5([Fp::ZERO, Fp::ZERO, Fp::ZERO, Fp::ZERO, Fp::ONE]),
];

/// Cached `(A, B, R)` hiding Round-0 WHIR parameters and `Ring71` tail parameters for the
/// unified linked `(20, 17, 13)` layout.
pub(crate) struct Ring71TailPlan {
    pub whir: [WhirParams; 3],
    pub akita: AkitaParams,
}

impl Ring71TailPlan {
    /// Cached canonical plan for `(batch = 2^20, psi = 2^17, late = 2^13)` at `grind = 26`.
    pub(crate) fn linked() -> &'static Self {
        static PLAN: OnceLock<Ring71TailPlan> = OnceLock::new();
        PLAN.get_or_init(|| {
            let pa = round0_params(20, 26, 5, TAIL_GRIND_BITS, 3, TAIL_CHALLENGE_ROUNDS)
                .expect("linked batch round0 params");
            let pb = round0_params(17, 25, 3, TAIL_GRIND_BITS, 3, TAIL_CHALLENGE_ROUNDS)
                .expect("linked psi round0 params");
            let pr = round0_params(13, 23, 3, TAIL_GRIND_BITS, 3, TAIL_CHALLENGE_ROUNDS)
                .expect("linked late round0 params");
            let total_fp = 5 * (pa.schedule.final_dim + pb.schedule.final_dim + pr.schedule.final_dim);
            assert!(total_fp <= (1 << TAIL_AKITA_VARS), "folded coefficients fit in 2^{TAIL_AKITA_VARS}");
            let akita = AkitaParams::setup(TAIL_AKITA_VARS, TAIL_CRS_SEED).expect("Ring71 tail CRS");
            Ring71TailPlan { whir: [pa, pb, pr], akita }
        })
    }

    pub(crate) fn dim_folded(&self) -> [usize; 3] {
        [
            self.whir[0].schedule.final_dim,
            self.whir[1].schedule.final_dim,
            self.whir[2].schedule.final_dim,
        ]
    }
}

/// Hybrid opening proof: 3 hiding WHIR Round-0 openings (`[batch, psi, late]`) closed by one
/// `Ring71` + Outer-Committed `LaBRADOR` proof on their masked folded polynomials.
#[derive(Clone, Debug)]
pub struct Ring71TailProof {
    pub ood: [Vec<Ext5>; 3],
    pub sumcheck0: [Vec<[Ext5; 2]>; 3],
    pub mask0: [Ext5; 3],
    pub root_g: AkitaCommitment,
    pub pow_nonce: u64,
    /// Authenticated Round-0 Merkle openings for `[batch, psi, late]`.
    pub opening0: [Opening; 3],
    pub akita_proof: AkitaProof,
}

/// Compactly-bound linear form over the packed `Fp61` limbs of `(g_A, g_B, g_R)`.
struct TailLinearForm {
    binding_digest: [u8; 32],
    dims: [usize; 3],
    gamma: Ext5,
    weights: Vec<Ext5>,
}

impl LinearForm for TailLinearForm {
    fn num_weights(&self) -> usize {
        self.weights.len()
    }

    fn absorb(&self, tr: &mut Transcript) {
        tr.absorb(b"dsig-piop/zk/ring71-tail-form/v1", &self.binding_digest);
        for d in self.dims {
            tr.absorb(b"dsig-piop/zk/ring71-tail-dim", &(d as u64).to_le_bytes());
        }
        tr.absorb_ext(b"dsig-piop/zk/ring71-tail-gamma", &[self.gamma]);
    }

    fn weights(&self) -> Vec<Ext5> {
        self.weights.clone()
    }

    fn weight_at(&self, z: &[Ext5]) -> Ext5 {
        poly::mle_eval(&self.weights, z)
    }
}

fn lift_ext_weights_to_limbs(w_mono: &[Ext5], out: &mut [Ext5]) {
    assert_eq!(out.len(), 5 * w_mono.len());
    par::for_each_aligned_chunk_mut(out, 5, 512, |off, chunk| {
        let base_d = off / 5;
        for (i, slot5) in chunk.chunks_exact_mut(5).enumerate() {
            let w = w_mono[base_d + i];
            for l in 0..5 {
                slot5[l] = w * EXT5_BASIS[l];
            }
        }
    });
}

fn build_tail_weights(
    akita_scalars: usize,
    dims: [usize; 3],
    terms: &[Vec<dsig_whir::sumcheck::Term>; 3],
    rs: &[Vec<Ext5>; 3],
    ys: &[Vec<Fp>; 3],
    gamma: Ext5,
    binding_digest: [u8; 32],
) -> (TailLinearForm, [Ext5; 3], [Vec<Ext5>; 3]) {
    let total_claims = 3 + ys[0].len() + ys[1].len() + ys[2].len();
    let powers = dsig_whir::sumcheck::powers_from_one(gamma, total_claims);
    let sc_scales = [powers[0], powers[1], powers[2]];
    let mut cur = 3;
    let shift_scales: [Vec<Ext5>; 3] = core::array::from_fn(|x| {
        let len = ys[x].len();
        let slice = powers[cur..cur + len].to_vec();
        cur += len;
        slice
    });

    let mut weights = vec![Ext5::ZERO; akita_scalars];
    let mut offset = 0usize;
    for x in 0..3 {
        let w_mono = monomial_weights(&terms[x], &rs[x], dims[x], sc_scales[x], &ys[x], &shift_scales[x]);
        let limb_len = 5 * dims[x];
        lift_ext_weights_to_limbs(&w_mono, &mut weights[offset..offset + limb_len]);
        offset += limb_len;
    }

    (TailLinearForm { binding_digest, dims, gamma, weights }, sc_scales, shift_scales)
}

fn bind_tail_header(
    plan: &Ring71TailPlan,
    commitments: [&WhirCommitment; 3],
    claims: [&[(Vec<Ext5>, Ext5)]; 3],
    t: &mut Transcript,
) -> Result<(), WhirError> {
    t.absorb(b"dsig-piop/zk/ring71-tail/v1", &[plan.akita.shape.num_vars as u8]);
    t.absorb(b"dsig-piop/zk/ring71-crs", &plan.akita.transcript_descriptor());
    for x in 0..3 {
        bind_round0(&plan.whir[x], commitments[x], claims[x], t)?;
    }
    Ok(())
}

/// Open `[batch, psi, late]` via hiding WHIR Round-0 + `Ring71` / Outer-Committed `LaBRADOR` tail.
pub(crate) fn open_ring71_tail(
    plan: &Ring71TailPlan,
    mut states: [ProverState; 3],
    claims: [&[(Vec<Ext5>, Ext5)]; 3],
    rng: &mut XofRng,
    t: &mut Transcript,
) -> Result<Ring71TailProof, WhirError> {
    let comms = [
        states[0].commitment().clone(),
        states[1].commitment().clone(),
        states[2].commitment().clone(),
    ];
    bind_tail_header(plan, [&comms[0], &comms[1], &comms[2]], claims, t)?;

    let f0 = prove_round0(&plan.whir[0], &mut states[0], claims[0], t)?;
    let f1 = prove_round0(&plan.whir[1], &mut states[1], claims[1], t)?;
    let f2 = prove_round0(&plan.whir[2], &mut states[2], claims[2], t)?;
    let folded = [f0, f1, f2];
    let dims = plan.dim_folded();
    for x in 0..3 {
        assert_eq!(folded[x].coef.len(), dims[x]);
    }

    // Pack `(g_A, g_B, g_R)` limbs into one `2^18` `Fp61` vector and commit BEFORE PoW & queries.
    let mut evals = vec![Fp::ZERO; plan.akita.shape.num_scalars()];
    let mut off = 0usize;
    for x in 0..3 {
        for c in &folded[x].coef {
            evals[off..off + 5].copy_from_slice(&c.0);
            off += 5;
        }
    }
    let mut blinder_seed = [0u8; 32];
    rng.fill(&mut blinder_seed);
    let akita_state = commit_fp_int16(&plan.akita, &evals, blinder_seed);
    let root_g = akita_state.root.clone();
    t.absorb(b"dsig-piop/zk/tail-root", &root_g.to_wire_bytes());

    // Single PoW grind covering the 3-way union-bounded shift queries on `A0`, `B0`, `R0`.
    let pow_nonce = grind_and_absorb(t, &plan.whir[0].schedule.rounds[0]);
    let queries: [Vec<usize>; 3] = core::array::from_fn(|x| sample_round0_queries(t, &plan.whir[x]));
    let opening0: [Opening; 3] = core::array::from_fn(|x| open_round0_queries(&states[x], &queries[x]));

    let mut ys_vec = Vec::with_capacity(3);
    let mut shift_vals_vec = Vec::with_capacity(3);
    for x in 0..3 {
        let (ys, vals) = verify_round0_opening(
            &plan.whir[x],
            &comms[x],
            &opening0[x],
            &queries[x],
            &folded[x].r,
            folded[x].beta,
        )?;
        ys_vec.push(ys);
        shift_vals_vec.push(vals);
    }
    let ys: [Vec<Fp>; 3] = ys_vec.try_into().unwrap();
    let shift_vals: [Vec<Ext5>; 3] = shift_vals_vec.try_into().unwrap();

    let gamma = t.challenge_ext();
    let binding_digest = t.challenge_bytes32();

    let [f0, f1, f2] = folded;
    let ood = [f0.ood, f1.ood, f2.ood];
    let sumcheck0 = [f0.sumcheck0, f1.sumcheck0, f2.sumcheck0];
    let mask0 = [f0.mask0, f1.mask0, f2.mask0];
    let sigmas = [f0.sigma, f1.sigma, f2.sigma];
    let terms = [f0.terms, f1.terms, f2.terms];
    let rs = [f0.r, f1.r, f2.r];

    let (tail_form, sc_scales, shift_scales) = build_tail_weights(
        plan.akita.shape.num_scalars(),
        dims,
        &terms,
        &rs,
        &ys,
        gamma,
        binding_digest,
    );
    let expected_v: Ext5 = (0..3)
        .map(|x| {
            sc_scales[x] * sigmas[x]
                + shift_scales[x]
                    .iter()
                    .zip(&shift_vals[x])
                    .map(|(s, v)| *s * *v)
                    .sum::<Ext5>()
        })
        .sum();
    let (v_claim, akita_proof) =
        prove_open_linear(&plan.akita, &akita_state, &tail_form, t).map_err(|_| WhirError::Shape)?;
    debug_assert_eq!(v_claim, expected_v, "tail linear form must match sumcheck0 + shift claims");

    Ok(Ring71TailProof { ood, sumcheck0, mask0, root_g, pow_nonce, opening0, akita_proof })
}

/// Verify a [`Ring71TailProof`] against `[batch, psi, late]` commitments and claims.
pub(crate) fn verify_ring71_tail(
    plan: &Ring71TailPlan,
    commitments: [&WhirCommitment; 3],
    claims: [&[(Vec<Ext5>, Ext5)]; 3],
    proof: &Ring71TailProof,
    t: &mut Transcript,
) -> Result<(), WhirError> {
    if proof.root_g.0.len() != plan.akita.shape.kappa_0 {
        return Err(WhirError::Shape);
    }
    bind_tail_header(plan, commitments, claims, t)?;

    let mut terms_vec = Vec::with_capacity(3);
    let mut sigmas = [Ext5::ZERO; 3];
    let mut rs_vec = Vec::with_capacity(3);
    let mut betas = [Ext5::ZERO; 3];
    for x in 0..3 {
        let (terms, sigma, r, beta) = verify_round0_steps(
            &plan.whir[x],
            claims[x],
            &proof.ood[x],
            &proof.sumcheck0[x],
            proof.mask0[x],
            t,
        )?;
        terms_vec.push(terms);
        sigmas[x] = sigma;
        rs_vec.push(r);
        betas[x] = beta;
    }
    let terms: [Vec<dsig_whir::sumcheck::Term>; 3] = terms_vec.try_into().unwrap();
    let rs: [Vec<Ext5>; 3] = rs_vec.try_into().unwrap();

    t.absorb(b"dsig-piop/zk/tail-root", &proof.root_g.to_wire_bytes());
    check_grind(t, &plan.whir[0].schedule.rounds[0], proof.pow_nonce)?;
    let queries: [Vec<usize>; 3] = core::array::from_fn(|x| sample_round0_queries(t, &plan.whir[x]));

    let mut ys_vec = Vec::with_capacity(3);
    let mut shift_vals_vec = Vec::with_capacity(3);
    for x in 0..3 {
        let (ys, vals) = verify_round0_opening(
            &plan.whir[x],
            commitments[x],
            &proof.opening0[x],
            &queries[x],
            &rs[x],
            betas[x],
        )?;
        ys_vec.push(ys);
        shift_vals_vec.push(vals);
    }
    let ys: [Vec<Fp>; 3] = ys_vec.try_into().unwrap();
    let shift_vals: [Vec<Ext5>; 3] = shift_vals_vec.try_into().unwrap();

    let gamma = t.challenge_ext();
    let binding_digest = t.challenge_bytes32();

    let dims = plan.dim_folded();
    let (tail_form, sc_scales, shift_scales) = build_tail_weights(
        plan.akita.shape.num_scalars(),
        dims,
        &terms,
        &rs,
        &ys,
        gamma,
        binding_digest,
    );
    let v_claim: Ext5 = (0..3)
        .map(|x| {
            sc_scales[x] * sigmas[x]
                + shift_scales[x]
                    .iter()
                    .zip(&shift_vals[x])
                    .map(|(s, v)| *s * *v)
                    .sum::<Ext5>()
        })
        .sum();
    verify_open_linear(
        &plan.akita,
        &proof.root_g,
        &tail_form,
        v_claim,
        ColumnKind::GeneralFp,
        None,
        &proof.akita_proof,
        t,
    )
    .map_err(|_| WhirError::FinalClaim)
}

impl Ring71TailProof {
    /// Canonical 61-bit packed encoding of [`Ring71TailProof`].
    pub fn to_packed_bytes(&self) -> Vec<u8> {
        let mut w = BitWriter::new();
        w.put_bits(TAIL_AKITA_VARS as u64, 8);
        for x in 0..3 {
            w.put_exts(&self.ood[x]);
            write_sc_packed(&mut w, &self.sumcheck0[x]);
            w.put_ext(self.mask0[x]);
            write_opening_packed(&mut w, &self.opening0[x]);
        }
        w.put_u64(self.pow_nonce);
        let root_raw = self.root_g.to_wire_bytes();
        w.put_u32(root_raw.len());
        w.put_aligned_bytes(&root_raw);
        let akita_raw = self.akita_proof.to_bytes();
        w.put_u32(akita_raw.len());
        w.put_aligned_bytes(&akita_raw);
        w.finish()
    }

    /// Strict canonical decoder inverse to [`Ring71TailProof::to_packed_bytes`].
    pub fn from_packed_bytes(bytes: &[u8]) -> Result<Self, WhirError> {
        let mut r = BitReader::new(bytes);
        let parse = (|| -> Option<Self> {
            let nv = r.take_bits(8)? as usize;
            if nv != TAIL_AKITA_VARS {
                return None;
            }
            let plan = Ring71TailPlan::linked();
            let mut ood: [Vec<Ext5>; 3] = Default::default();
            let mut sumcheck0: [Vec<[Ext5; 2]>; 3] = Default::default();
            let mut mask0 = [Ext5::ZERO; 3];
            let mut opening0: [Opening; 3] = Default::default();
            for x in 0..3 {
                ood[x] = r.take_exts()?;
                sumcheck0[x] = read_sc_packed(&mut r)?;
                mask0[x] = r.take_ext()?;
                opening0[x] = read_opening_packed(&mut r)?;
            }
            let pow_nonce = r.take_u64()?;
            let root_len = r.take_count(8)?;
            if root_len != plan.akita.commit_wire_bytes() {
                return None;
            }
            let root_bytes = r.take_aligned_bytes(root_len)?;
            let root_g = AkitaCommitment::from_wire_bytes(plan.akita.shape.kappa_0, root_bytes)?;
            let akita_len = r.take_count(8)?;
            let akita_bytes = r.take_aligned_bytes(akita_len)?;
            r.finish()?;
            let akita_proof = AkitaProof::from_bytes(&plan.akita, ColumnKind::GeneralFp, akita_bytes)?;
            Some(Self { ood, sumcheck0, mask0, root_g, pow_nonce, opening0, akita_proof })
        })();
        parse.ok_or(WhirError::Encoding)
    }
}
