//! HVZK cross-characteristic ring-switching prover.

use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp, WordChannel, par, poly};
use dsig_whir::{stack_columns, stacked_point};

use crate::libra::{LibraMaskBank, pad_point};
use crate::params::{
    BIN_BITS, LOG_BIN_SLOTS, RingSwitchClaim, RingSwitchError, RingSwitchParams, RingSwitchProof,
    WitnessCommitment, WitnessState, sumcheck_rounds,
};
use crate::tables::{
    alpha_combined_table, beta_lambda_table, bind_statement, digit_product, draw_exts,
    mul_x_binext, mul_y_binext, powers_ext,
};

/// Produce an HVZK cross-characteristic opening proof using fresh OS entropy.
pub fn prove_ring_switch_os<T: WordChannel>(
    params: &RingSwitchParams,
    comm: &WitnessCommitment,
    state: WitnessState,
    claim: &RingSwitchClaim,
    t: &mut T,
) -> Result<RingSwitchProof, RingSwitchError> {
    let mut rng = XofRng::from_os().expect("OS CSPRNG entropy");
    prove_ring_switch(params, comm, state, claim, &mut rng, t)
}

/// Produce an HVZK cross-characteristic opening proof tying `comm` to `(r_p, v_p)` and `(r_bin, v_bin)`.
pub fn prove_ring_switch<T: WordChannel>(
    params: &RingSwitchParams,
    comm: &WitnessCommitment,
    state: WitnessState,
    claim: &RingSwitchClaim,
    rng: &mut XofRng,
    t: &mut T,
) -> Result<RingSwitchProof, RingSwitchError> {
    if claim.r_p.len() != params.log_n || claim.r_bin.len() != params.log_n {
        return Err(RingSwitchError::Shape);
    }
    let (h_col, d_cols, dp_col) = build_honest_aux_witness(params, &state.bits, &claim.r_bin);
    prove_with_aux_columns(params, comm, state, claim, h_col, d_cols, dp_col, rng, t)
}

fn build_honest_aux_witness(
    params: &RingSwitchParams,
    bits: &[u8],
    r_bin: &[dsig_binfield::BinExt],
) -> (Vec<Fp>, Vec<Vec<Fp>>, Vec<Fp>) {
    let (n1, n2, stride) = (1usize << params.l1, 1usize << params.l2, 1usize << LOG_BIN_SLOTS);
    let alphas = dsig_binfield::poly::eq_table(&r_bin[..params.l1]);
    let betas = dsig_binfield::poly::eq_table(&r_bin[params.l1..]);
    let rows0 = stride * n2;
    let mut h_u8 = vec![0u8; rows0];
    let mut h_col = vec![Fp::ZERO; rows0];
    let mut d_cols = vec![vec![Fp::ZERO; rows0]; params.k1];

    let v_rows = par::map_range(n2, 32, |v| {
        let mut counts = [0u32; BIN_BITS];
        let base = v << params.l1;
        for u in 0..n1 {
            if bits[base + u] != 0 {
                let a = alphas[u];
                for k in 0..5 {
                    let mut w = a.0[k].0;
                    while w != 0 {
                        let b = w.trailing_zeros() as usize;
                        counts[64 * k + b] += 1;
                        w &= w - 1;
                    }
                }
            }
        }
        counts
    });

    for (v, counts) in v_rows.iter().enumerate() {
        for t in 0..BIN_BITS {
            let idx = t + stride * v;
            let s = counts[t] as u64;
            h_u8[idx] = (s & 1) as u8;
            h_col[idx] = Fp::new(s & 1);
            let mut q = s >> 1;
            for col in &mut d_cols {
                col[idx] = Fp::new(q & 7);
                q >>= 3;
            }
        }
    }

    let mut s2_counts = [0u64; BIN_BITS];
    for v in 0..n2 {
        let mut yd = betas[v];
        for d in 0..5 {
            let mut cur = yd;
            for b in 0..64 {
                let t = 64 * d + b;
                if h_u8[t + stride * v] != 0 {
                    for k in 0..5 {
                        let mut w = cur.0[k].0;
                        while w != 0 {
                            let sb = w.trailing_zeros() as usize;
                            s2_counts[64 * k + sb] += 1;
                            w &= w - 1;
                        }
                    }
                }
                cur = mul_x_binext(cur);
            }
            yd = mul_y_binext(yd);
        }
    }
    let mut dp_col = vec![Fp::ZERO; rows0];
    for s in 0..BIN_BITS {
        let mut qp = s2_counts[s] >> 1;
        for v in 0..params.k2 {
            dp_col[s + stride * v] = Fp::new(qp & 7);
            qp >>= 3;
        }
    }
    (h_col, d_cols, dp_col)
}

#[doc(hidden)]
pub fn prove_with_aux_columns<T: WordChannel>(
    params: &RingSwitchParams,
    comm: &WitnessCommitment,
    state: WitnessState,
    claim: &RingSwitchClaim,
    h_z0: Vec<Fp>,
    d_z0: Vec<Vec<Fp>>,
    dp_z0: Vec<Fp>,
    rng: &mut XofRng,
    t: &mut T,
) -> Result<RingSwitchProof, RingSwitchError> {
    params.validate()?;
    if claim.r_p.len() != params.log_n || claim.r_bin.len() != params.log_n {
        return Err(RingSwitchError::Shape);
    }
    bind_statement(params, comm, claim, t);
    let (n, n2, stride) = (1usize << params.log_n, 1usize << params.l2, 1usize << LOG_BIN_SLOTS);
    let rows0 = stride * n2;
    let blind_ext = |z0: Vec<Fp>, rng: &mut XofRng| -> Vec<Fp> {
        let mut v = vec![Fp::ZERO; 2 * rows0];
        v[..rows0].copy_from_slice(&z0);
        for slot in &mut v[rows0..] {
            *slot = rng.fp();
        }
        v
    };
    let (rounds_a, rounds_b) = sumcheck_rounds(params.log_n, params.l2);
    let (bank, libra_col) = LibraMaskBank::sample_packed_column(
        rounds_a + rounds_b,
        rounds_b,
        params.aux_cols - 1,
        params.aux_cols,
        params.aux_whir.num_vars(),
        rng,
    );
    let mut aux_cols = Vec::with_capacity(params.aux_cols);
    aux_cols.push(blind_ext(h_z0, rng));
    for dk in d_z0 {
        aux_cols.push(blind_ext(dk, rng));
    }
    aux_cols.push(blind_ext(dp_z0, rng));
    aux_cols.push(libra_col);

    let aux_refs: Vec<&[Fp]> = aux_cols.iter().map(|c| c.as_slice()).collect();
    let mut aux_stacked = stack_columns(&aux_refs);
    aux_stacked.resize(1usize << params.aux_whir.num_vars(), Fp::ZERO);
    let (aux_commit, aux_state) = dsig_whir::commit(&params.aux_whir, &aux_stacked, rng);
    t.absorb_bytes(b"dsig-rs/aux-comm", &aux_commit.to_bytes());

    let sigma_v = draw_exts(t, params.l2);
    let eta = powers_ext(t.challenge::<Ext5>(), BIN_BITS);
    let lambda = powers_ext(t.challenge::<Ext5>(), BIN_BITS);
    let tau_b = draw_exts(t, params.log_n);
    let gamma_a = t.challenge::<Ext5>();
    let tau_aux_t = draw_exts(t, LOG_BIN_SLOTS);
    let tau_aux_v = draw_exts(t, params.l2);
    let gammas_b = powers_ext(t.challenge::<Ext5>(), params.k1 + 5)[1..].to_vec();

    let (s_ga, s_gb) = (bank.hypercube_sum(0, rounds_a, 2), bank.hypercube_sum(rounds_a, rounds_b, 4));
    let bridge_u0 = s_ga + s_gb;
    t.absorb_field(b"dsig-rs/bridge-u0", &[bridge_u0]);
    let rho = t.challenge::<Ext5>();

    let a_tab = alpha_combined_table(&claim.r_bin[..params.l1], &eta);
    let eq_sv = poly::eq_table(&sigma_v);
    let eq_tb = poly::eq_table(&tau_b);
    let z_a = vec![Ext5::ONE; n];
    let b_ext: Vec<Ext5> = state.padded_evals[..n].iter().map(|&x| Ext5::from_base(x)).collect();
    let mask_u = (1usize << params.l1) - 1;
    let w1_a = par::map_range(n, 4096, |x| a_tab[x & mask_u] * eq_sv[x >> params.l1]);
    let sigma_a: Ext5 = (0..n)
        .map(|x| b_ext[x] * (w1_a[x] + gamma_a * eq_tb[x] * (Ext5::ONE - b_ext[x])))
        .sum();
    let bridge_ca = sigma_a + rho * s_ga;
    t.absorb_field(b"dsig-rs/bridge-ca", &[bridge_ca]);

    let mut aux_claims = Vec::new();
    let (pt_a, fin_a, stage1_sc) = bank.prove_sumcheck(
        0,
        2,
        rho,
        vec![z_a, w1_a, eq_tb, b_ext],
        &[&state.padded_evals[n..2 * n]],
        |v| v[0] * v[3] * (v[1] + gamma_a * v[2] * (Ext5::ONE - v[3])),
        &mut aux_claims,
        t,
    );
    let b_blinded_eval = fin_a[3];
    t.absorb_field(b"dsig-rs/b-eval", &[b_blinded_eval]);

    let witness_aux_cols = &aux_cols[..params.aux_cols - 1];
    let (stage2_sc, aux_blinded_evals, pt_b) = prove_stage2_sumcheck(
        params,
        claim,
        witness_aux_cols,
        &eq_sv,
        &eta,
        &lambda,
        &tau_aux_t,
        &tau_aux_v,
        &gammas_b,
        rho,
        rounds_a,
        &bank,
        &mut aux_claims,
        t,
    );

    let mut r_p_pt = claim.r_p.clone();
    r_p_pt.push(Ext5::ZERO);
    let b_claims = vec![
        (pad_point(r_p_pt, params.b_whir.num_vars()), claim.v_p),
        (pad_point(pt_a, params.b_whir.num_vars()), b_blinded_eval),
    ];
    for (i, &val) in aux_blinded_evals.iter().enumerate() {
        let sp = pad_point(stacked_point(i, params.aux_cols, &pt_b), params.aux_whir.num_vars());
        aux_claims.push((sp, val));
    }

    let b_whir_proof = dsig_whir::open(&params.b_whir, state.whir_state, &b_claims, t).map_err(RingSwitchError::WhirBits)?;
    let aux_whir_proof = dsig_whir::open(&params.aux_whir, aux_state, &aux_claims, t).map_err(RingSwitchError::WhirAux)?;

    Ok(RingSwitchProof {
        aux_commit,
        bridge_u0,
        bridge_ca,
        stage1_sc,
        b_blinded_eval,
        stage2_sc,
        aux_blinded_evals,
        b_whir_proof,
        aux_whir_proof,
    })
}

fn prove_stage2_sumcheck<T: WordChannel>(
    params: &RingSwitchParams,
    claim: &RingSwitchClaim,
    witness_aux_cols: &[Vec<Fp>],
    eq_sv: &[Ext5],
    eta: &[Ext5],
    lambda: &[Ext5],
    tau_aux_t: &[Ext5],
    tau_aux_v: &[Ext5],
    gammas_b: &[Ext5],
    rho: Ext5,
    slot_start: usize,
    bank: &LibraMaskBank,
    aux_claims: &mut Vec<(Vec<Ext5>, Ext5)>,
    t: &mut T,
) -> (crate::params::CoupledSumcheckProof, Vec<Ext5>, Vec<Ext5>) {
    let (n2, stride) = (1usize << params.l2, 1usize << LOG_BIN_SLOTS);
    let rows0 = stride * n2;
    let z_b = vec![Ext5::ONE; rows0];
    let w_base = beta_lambda_table(&claim.r_bin[params.l1..], lambda);
    let (eq_tt, eq_tv) = (poly::eq_table(tau_aux_t), poly::eq_table(tau_aux_v));
    let mut p8 = vec![Fp::ZERO; n2];
    let mut cur8 = Fp::TWO;
    for slot in p8.iter_mut().take(params.k2) {
        *slot = cur8;
        cur8 *= Fp::new(8);
    }
    let mut s1_wt = vec![Ext5::ZERO; rows0];
    let mut p2_tab = vec![Ext5::ZERO; rows0];
    let mut eq_aux = vec![Ext5::ZERO; rows0];
    let mut top_v = vec![Ext5::ZERO; rows0];
    for v in 0..n2 {
        for ti in 0..stride {
            let idx = ti + stride * v;
            if ti < BIN_BITS {
                s1_wt[idx] = eta[ti] * eq_sv[v];
                if v < params.k2 {
                    p2_tab[idx] = lambda[ti] * p8[v];
                }
            }
            eq_aux[idx] = eq_tt[ti] * eq_tv[v];
            if v == params.k2 - 1 {
                top_v[idx] = eq_tt[ti];
            }
        }
    }
    let mut tables = vec![z_b, s1_wt, w_base, p2_tab, eq_aux, top_v];
    let mut blind_halves = Vec::with_capacity(witness_aux_cols.len());
    for col in witness_aux_cols {
        let (live, blind) = col.split_at(rows0);
        tables.push(live.iter().map(|&x| Ext5::from_base(x)).collect());
        blind_halves.push(blind);
    }
    let (k1, tr1, tr2) = (params.k1, params.top_radix1, params.top_radix2);
    let (pt_b, fin_b, sc_b) = bank.prove_sumcheck(
        slot_start,
        4,
        rho,
        tables,
        &blind_halves,
        |u| eval_stage2_point(u, k1, tr1, tr2, gammas_b),
        aux_claims,
        t,
    );
    let aux_evals = fin_b[6..].to_vec();
    t.absorb_field(b"dsig-rs/aux-evals", &aux_evals);
    (sc_b, aux_evals, pt_b)
}

pub(crate) fn eval_stage2_point(
    u: &[Ext5],
    k1: usize,
    top_radix1: usize,
    top_radix2: usize,
    gammas_b: &[Ext5],
) -> Ext5 {
    let (z_m, s1_w, w_v, p2_v, eq_a, tv_v) = (u[0], u[1], u[2], u[3], u[4], u[5]);
    let h = u[6];
    let dp = u[6 + 1 + k1];
    let (mut q_val, mut pow8) = (Ext5::ZERO, Fp::ONE);
    let mut zc = gammas_b[1] * h * (Ext5::ONE - h) + gammas_b[2 + k1] * digit_product(dp, 8);
    for k in 0..k1 {
        let dk = u[7 + k];
        q_val += dk * pow8;
        pow8 *= Fp::new(8);
        let rad = if k + 1 == k1 { top_radix1 } else { 8 };
        zc += gammas_b[2 + k] * digit_product(dk, rad);
    }
    let rhs1 = -z_m * s1_w * (h + q_val * Fp::TWO);
    let s2 = gammas_b[0] * z_m * (h * w_v - dp * p2_v);
    rhs1 + s2 + z_m * eq_a * zc + z_m * tv_v * gammas_b[3 + k1] * digit_product(dp, top_radix2)
}
