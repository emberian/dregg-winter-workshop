//! Composed `Optic + Shout` proofs of an [`OpenHypergraph`] with `Op::Lookup` hyperedges
//! ([`prove_optic_with_shout`] / [`verify_optic_with_shout`]).
//!
//! Closes the `Op::Lookup` gap in [`crate::optic_adjoint`] by cutting `Op::Lookup` hyperedges via
//! [`OpenHypergraph::stratify_cut`]:
//! 1. One WHIR table commits `[primary_inputs || cut_lookup_outputs]` (never revealing internal
//!    lookup outputs in cleartext).
//! 2. One Shout WHIR table commits the virtual `d`-dimensional one-hot indicators `ra_0..ra_{d-1}`
//!    of all `M` lookup addresses `idx_0..idx_{M-1}` (booleanity + Hamming weight force each
//!    committed address `idx_m` into `{0, ..., K - 1}`).
//! 3. A random seam point `r_sh` + linear-combination challenge `beta_addr` bind BOTH
//!    `lookup_val(r_sh) = <eq(r_sh, .), T[idx]>` AND `lookup_addr(r_sh) = <eq(r_sh, .), idx>` across
//!    the WHIR input commitment and the Shout commitment (`40`-byte `Ext5` seam, zero cleartext leak).
//!
//! The region circuits of [`crate::pancake_catena_weld`] are proved with it; their range checks
//! are 8-bit-limb lookups into one shared 256-entry table.

use dsig_field::poly::{eq_table, mle_eval, mle_eval_base};
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp, Transcript};
use dsig_whir::{Commitment, WhirError, WhirParams, WhirProof, commit, open, verify};

use crate::open_hypergraph::{HgError, Op, OpenHypergraph, QTerm};
use crate::optic_adjoint::LevelProof;
use crate::shout_lookup::{
    ShoutError, ShoutParams, ShoutProof, commit_indicators, prove_joint_eval, verify_joint_eval,
};
use dsig_field::sumcheck::{DEFAULT_ROUND_LABEL, prove_product, verify_rounds};

fn is_lookup(op: &Op) -> bool {
    let Op::Lookup { .. } = op else {
        return false;
    };
    true
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpticShoutError {
    Graph(HgError),
    Shape,
    PublicInputMismatch,
    ZeroCheckFailed { index: usize },
    Level { level: u32 },
    Inputs,
    Shout(ShoutError),
    Whir(WhirError),
}

impl From<HgError> for OpticShoutError {
    fn from(e: HgError) -> Self {
        Self::Graph(e)
    }
}

/// Proof of `outputs = hg(inputs)` when `hg` contains both algebraic edges and `Op::Lookup` edges.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpticShoutProof {
    pub cut_commitment: Commitment,
    pub shout_params: Option<ShoutParams>,
    /// `alpha_val = <eq(r_sh, .), lookup_vals>` and `alpha_addr = <eq(r_sh, .), lookup_addrs>`.
    pub seam_evals: Option<(Ext5, Ext5)>,
    pub shout_proof: Option<ShoutProof>,
    pub levels: Vec<LevelProof>,
    pub input_rounds: Vec<Vec<Ext5>>,
    pub input_value: Ext5,
    pub whir: WhirProof,
}

impl OpticShoutProof {
    pub fn size_bytes(&self) -> usize {
        let exts: usize = self
            .levels
            .iter()
            .map(|l| 3 + l.rounds.iter().map(Vec::len).sum::<usize>())
            .sum::<usize>()
            + 1
            + self.seam_evals.map_or(0, |_| 2)
            + self.input_rounds.iter().map(Vec::len).sum::<usize>();
        exts * 40
            + self.cut_commitment.to_bytes().len()
            + self.whir.to_bytes().len()
            + self.shout_proof.as_ref().map_or(0, ShoutProof::size_bytes)
    }
}

fn pad_pow2_ext(mut v: Vec<Ext5>) -> Vec<Ext5> {
    v.resize(v.len().max(1).next_power_of_two(), Ext5::ZERO);
    v
}

fn cut_table_vars(total_cells: usize) -> usize {
    (total_cells.max(1).next_power_of_two().trailing_zeros() as usize).max(7)
}

fn pull_cut_level(
    hg: &OpenHypergraph,
    edges: &[u32],
    c: &mut [Ext5],
) -> (Ext5, Vec<(Ext5, u32, u32)>) {
    let mut constant = Ext5::ZERO;
    let mut bil = Vec::new();
    for &e in edges {
        let e = e as usize;
        let (s, t) = (hg.sources(e), hg.targets(e));
        if t.iter().all(|w| c[*w as usize] == Ext5::ZERO) {
            continue;
        }
        hg.ops()[e].for_each_term(hg.payload(e), |port, term| {
            let g = c[t[port] as usize];
            if g == Ext5::ZERO {
                return;
            }
            match term {
                QTerm::Const(k) => constant += g.mul_base(k),
                QTerm::Lin(k, a) => c[s[a] as usize] += g.mul_base(k),
                QTerm::Bil(k, a, b) => bil.push((g.mul_base(k), s[a], s[b])),
            }
        });
    }
    (constant, bil)
}

fn scatter_bil(c: &mut [Ext5], bil: &[(Ext5, u32, u32)], rho: &[Ext5], l1: Ext5, l2: Ext5) {
    let eq = eq_table(rho);
    for (j, &(_, a, b)) in bil.iter().enumerate() {
        c[a as usize] += l1 * eq[j];
        c[b as usize] += l2 * eq[j];
    }
}

fn choose_shout_params(
    table_len: usize,
    num_lookups: usize,
) -> Result<ShoutParams, OpticShoutError> {
    if !table_len.is_power_of_two() || table_len < 2 {
        return Err(OpticShoutError::Shape);
    }
    let log_k = table_len.trailing_zeros() as usize;
    let (d, log_b) = if log_k.is_multiple_of(4) && log_k >= 4 {
        (4, log_k / 4)
    } else if log_k.is_multiple_of(3) && log_k >= 3 {
        (3, log_k / 3)
    } else if log_k.is_multiple_of(2) && log_k >= 2 {
        (2, log_k / 2)
    } else {
        (1, log_k)
    };
    // The stacked commitment has `log_b + log_n + column_vars(d)` variables, and WHIR's smallest
    // plan has 7. With one column (`d = 1`, a table of 2^odd entries below 16) there is no column
    // variable, so `log_n` makes up the difference.
    let min_log_n = 7usize.saturating_sub(log_b + dsig_whir::column_vars(d)).max(1);
    let log_n = (num_lookups.max(2).next_power_of_two().trailing_zeros() as usize).max(min_log_n);
    Ok(ShoutParams { d, log_b, log_n })
}

/// Concatenated multi-table layout matching `Dsig.Compiler.WRegion.concatPublicTablesFp`.
pub(crate) struct ShoutTableLayout {
    /// `(edge_idx, table_id, table_offset, table_len)` per `Op::Lookup` edge.
    pub edges: Vec<(usize, usize, usize, usize)>,
    /// Power-of-two concatenated values (`flat_vals.len() >= 2` when `!edges.is_empty()`).
    pub flat_vals: Vec<Fp>,
    /// Per-entry table-ID tag (`Fp::new(table_id)` inside each slice, `Fp::new(num_tables)` on padding).
    pub flat_tags: Vec<Fp>,
}

/// Collect every `Op::Lookup` edge and concatenate all distinct public lookup tables into one
/// power-of-two Shout table with constant prefix offsets and a table-ID tag column
/// (`Dsig.Compiler.WRegion.concatMultiTableFp_sound`).
pub(crate) fn collect_lookup_info(hg: &OpenHypergraph) -> Result<ShoutTableLayout, OpticShoutError> {
    let mut distinct: Vec<(Vec<Fp>, usize)> = Vec::new();
    let mut total_len = 0usize;
    let mut edges = Vec::new();
    for (e, op) in hg.ops().iter().enumerate() {
        if is_lookup(op) {
            let pay = hg.payload(e);
            if pay.is_empty() {
                return Err(OpticShoutError::Shape);
            }
            let (tid, offset) = if let Some((idx, (_, off))) =
                distinct.iter().enumerate().find(|(_, (t, _))| t.as_slice() == pay)
            {
                (idx, *off)
            } else {
                let idx = distinct.len();
                let off = total_len;
                total_len = total_len.checked_add(pay.len()).ok_or(OpticShoutError::Shape)?;
                distinct.push((pay.to_vec(), off));
                (idx, off)
            };
            edges.push((e, tid, offset, pay.len()));
        }
    }
    if edges.is_empty() {
        return Ok(ShoutTableLayout {
            edges,
            flat_vals: Vec::new(),
            flat_tags: Vec::new(),
        });
    }
    let padded_len = total_len.max(2).next_power_of_two();
    let mut flat_vals = Vec::with_capacity(padded_len);
    let mut flat_tags = Vec::with_capacity(padded_len);
    for (tid, (tbl, _)) in distinct.iter().enumerate() {
        flat_vals.extend_from_slice(tbl);
        flat_tags.extend(core::iter::repeat_n(Fp::new(tid as u64), tbl.len()));
    }
    let pad_tag = Fp::new(distinct.len() as u64);
    flat_vals.resize(padded_len, Fp::ZERO);
    flat_tags.resize(padded_len, pad_tag);
    Ok(ShoutTableLayout {
        edges,
        flat_vals,
        flat_tags,
    })
}

fn bind_optic_shout_statement(
    hg: &OpenHypergraph,
    public_prefix: &[Fp],
    outputs: &[Fp],
    cut_comm: &Commitment,
    shout_comm: Option<&Commitment>,
    t: &mut Transcript,
) {
    t.absorb(b"optic-shout/graph", &hg.canonical_bytes());
    t.absorb_fp(b"optic-shout/pub_in", public_prefix);
    t.absorb_fp(b"optic-shout/outputs", outputs);
    t.absorb(b"optic-shout/cut_comm", &cut_comm.to_bytes());
    if let Some(sc) = shout_comm {
        t.absorb(b"optic-shout/shout_comm", &sc.to_bytes());
    }
}

/// Evaluate `hg` on `all_inputs` (where `all_inputs[..public_prefix_len]` are public statement
/// inputs and remaining inputs are private witness / `Sort::Index` lookup wires) and produce a
/// composed `Optic + Shout` proof.
pub fn prove_optic_with_shout(
    hg: &OpenHypergraph,
    all_inputs: &[Fp],
    public_prefix_len: usize,
    t: &mut Transcript,
    rng: &mut XofRng,
) -> Result<(Vec<Fp>, OpticShoutProof), OpticShoutError> {
    let wires = hg.eval_wires(all_inputs)?;
    let outputs: Vec<Fp> = hg.outputs().iter().map(|&w| wires[w as usize]).collect();
    let proof = prove_optic_with_shout_from_wires(
        hg,
        all_inputs,
        &wires,
        public_prefix_len,
        &outputs,
        t,
        rng,
    )?;
    Ok((outputs, proof))
}

/// Prove against an explicit wire trace (used both by the honest prover and by soundness tests).
pub fn prove_optic_with_shout_from_wires(
    hg: &OpenHypergraph,
    all_inputs: &[Fp],
    wires: &[Fp],
    public_prefix_len: usize,
    claimed_outputs: &[Fp],
    t: &mut Transcript,
    rng: &mut XofRng,
) -> Result<OpticShoutProof, OpticShoutError> {
    if all_inputs.len() != hg.inputs().len()
        || public_prefix_len > all_inputs.len()
        || wires.len() != hg.num_wires()
        || claimed_outputs.len() != hg.outputs().len()
    {
        return Err(OpticShoutError::Shape);
    }
    let layers = hg.stratify_cut(is_lookup)?;
    let info = collect_lookup_info(hg)?;
    let n_in = hg.inputs().len();

    let (shout_params, shout_bundle, n_sh) = if info.edges.is_empty() {
        (None, None, 0usize)
    } else {
        let sp = choose_shout_params(info.flat_vals.len(), info.edges.len())?;
        let n_sh = 1usize << sp.log_n;
        let mut addrs = vec![0u32; n_sh];
        for (m, &(e, _tid, offset, tbl_len)) in info.edges.iter().enumerate() {
            let src_w = hg.sources(e)[0] as usize;
            let local = wires[src_w].value();
            if local >= tbl_len as u64 {
                return Err(OpticShoutError::Graph(HgError::Index { edge: e }));
            }
            addrs[m] = (offset as u64 + local) as u32;
        }
        let bundle = commit_indicators(&sp, &addrs, rng).map_err(OpticShoutError::Shout)?;
        (Some(sp), Some((bundle, addrs)), n_sh)
    };

    let vars = cut_table_vars(n_in + n_sh);
    let w_params = WhirParams::new(vars, false).map_err(|_| OpticShoutError::Shape)?;
    let mut cut_table = vec![Fp::ZERO; 1 << vars];
    for (i, &w) in hg.inputs().iter().enumerate() {
        cut_table[i] = wires[w as usize];
    }
    if !info.edges.is_empty() {
        for (m, &(e, _, _, _)) in info.edges.iter().enumerate() {
            let tgt_w = hg.targets(e)[0] as usize;
            cut_table[n_in + m] = wires[tgt_w];
        }
        for m in info.edges.len()..n_sh {
            cut_table[n_in + m] = info.flat_vals[0];
        }
    }
    let (cut_commitment, cut_state) = commit(&w_params, &cut_table, rng);

    let shout_comm_ref = shout_bundle.as_ref().map(|((c, _, _), _)| c);
    bind_optic_shout_statement(
        hg,
        &all_inputs[..public_prefix_len],
        claimed_outputs,
        &cut_commitment,
        shout_comm_ref,
        t,
    );

    // Output cotangent:
    let out_vars = claimed_outputs
        .len()
        .max(1)
        .next_power_of_two()
        .trailing_zeros() as usize;
    let eq_out = eq_table(&t.challenge_exts(out_vars));
    let mut c = vec![Ext5::ZERO; hg.num_wires()];
    for (k, &w) in hg.outputs().iter().enumerate() {
        c[w as usize] += eq_out[k];
    }

    // Optional Shout seam challenges & evaluations BEFORE pulling cotangents:
    let (seam_evals, shout_proof, seam_terms) = if let (
        Some(sp),
        Some(((s_comm, s_state, s_cols), addrs)),
    ) = (shout_params, shout_bundle)
    {
        let r_sh = t.challenge_exts(sp.log_n);
        let val_slice = &cut_table[n_in..n_in + n_sh];
        let addr_fp: Vec<Fp> = addrs.iter().map(|&a| Fp::new(a as u64)).collect();
        let alpha_val = mle_eval_base(val_slice, &r_sh);
        let alpha_addr = mle_eval_base(&addr_fp, &r_sh);
        t.absorb_ext(b"optic-shout/seam", &[alpha_val, alpha_addr]);
        let beta_addr = t.challenge_ext();
        let beta_tag = t.challenge_ext();
        let s_proof = prove_joint_eval(
            &sp,
            &info.flat_vals,
            &info.flat_tags,
            s_comm,
            s_state,
            &s_cols,
            &r_sh,
            beta_addr,
            beta_tag,
            t,
        )
        .map_err(OpticShoutError::Shout)?;
        let eta_val = t.challenge_ext();
        let eta_addr = t.challenge_ext();
        let eq_sh = eq_table(&r_sh);
        for (m, &(e, _, _, _)) in info.edges.iter().enumerate() {
            let src_w = hg.sources(e)[0] as usize;
            c[src_w] += eta_addr * eq_sh[m];
        }
        (
            Some((alpha_val, alpha_addr)),
            Some(s_proof),
            Some((eta_val, eq_sh)),
        )
    } else {
        (None, None, None)
    };

    // Public-input binding challenge (forces `cut_table[0..public_prefix_len] == public_prefix`):
    let pub_fold = if public_prefix_len > 0 {
        let p_vars = public_prefix_len.next_power_of_two().trailing_zeros() as usize;
        let eq_pub = eq_table(&t.challenge_exts(p_vars));
        let eta_pub = t.challenge_ext();
        Some((eta_pub, eq_pub))
    } else {
        None
    };

    // Walk cut layers top-down:
    let val = |w: u32| Ext5::from_base(wires[w as usize]);
    let mut levels = Vec::new();
    for l in (1..layers.depth()).rev() {
        let (_, bil) = pull_cut_level(hg, layers.layer(l), &mut c);
        if bil.is_empty() {
            continue;
        }
        let g = pad_pow2_ext(bil.iter().map(|x| x.0).collect());
        let a = pad_pow2_ext(bil.iter().map(|x| val(x.1)).collect());
        let b = pad_pow2_ext(bil.iter().map(|x| val(x.2)).collect());
        let h: Ext5 = g
            .iter()
            .zip(&a)
            .zip(&b)
            .map(|((g, a), b)| *g * *a * *b)
            .sum();
        t.absorb_ext(b"optic-shout/h", &[h]);
        let (rounds, rho, finals) = prove_product(t, DEFAULT_ROUND_LABEL, vec![g, a, b], None);
        let (av, bv) = (finals[1], finals[2]);
        t.absorb_ext(b"optic-shout/ab", &[av, bv]);
        let (l1, l2) = (t.challenge_ext(), t.challenge_ext());
        scatter_bil(&mut c, &bil, &rho, l1, l2);
        levels.push(LevelProof {
            level: l as u32,
            h,
            rounds,
            a: av,
            b: bv,
        });
    }

    // Assemble bottom cotangent over `cut_table = [inputs || lookup_outputs]`:
    let mut ct = vec![Ext5::ZERO; cut_table.len()];
    for (i, &w) in hg.inputs().iter().enumerate() {
        ct[i] = c[w as usize];
    }
    if let Some((eta_pub, eq_pub)) = &pub_fold {
        for i in 0..public_prefix_len {
            ct[i] += *eta_pub * eq_pub[i];
        }
    }
    if let Some((eta_val, eq_sh)) = &seam_terms {
        for (m, &(e, _, _, _)) in info.edges.iter().enumerate() {
            let tgt_w = hg.targets(e)[0] as usize;
            ct[n_in + m] += c[tgt_w] + *eta_val * eq_sh[m];
        }
        for m in info.edges.len()..n_sh {
            ct[n_in + m] += *eta_val * eq_sh[m];
        }
    }

    let v_ext: Vec<Ext5> = cut_table.iter().map(|&x| Ext5::from_base(x)).collect();
    let (input_rounds, rho, finals) = prove_product(t, DEFAULT_ROUND_LABEL, vec![ct, v_ext], None);
    let input_value = finals[1];
    t.absorb_ext(b"optic-shout/input", &[input_value]);
    let whir =
        open(&w_params, cut_state, &[(rho, input_value)], t).map_err(OpticShoutError::Whir)?;

    Ok(OpticShoutProof {
        cut_commitment,
        shout_params,
        seam_evals,
        shout_proof,
        levels,
        input_rounds,
        input_value,
        whir,
    })
}

/// Verify a composed `Optic + Shout` proof against `public_inputs` (the prefix of `hg.inputs`),
/// `outputs`, and optional `zero_output_indices` (output indices that must equal `Fp::ZERO`).
pub fn verify_optic_with_shout(
    hg: &OpenHypergraph,
    public_inputs: &[Fp],
    outputs: &[Fp],
    zero_output_indices: &[usize],
    proof: &OpticShoutProof,
    t: &mut Transcript,
) -> Result<(), OpticShoutError> {
    if outputs.len() != hg.outputs().len() || public_inputs.len() > hg.inputs().len() {
        return Err(OpticShoutError::Shape);
    }
    for &zi in zero_output_indices {
        if outputs.get(zi).copied() != Some(Fp::ZERO) {
            return Err(OpticShoutError::ZeroCheckFailed { index: zi });
        }
    }
    let layers = hg.stratify_cut(is_lookup)?;
    let info = collect_lookup_info(hg)?;
    let n_in = hg.inputs().len();

    let n_sh = if info.edges.is_empty() {
        if proof.shout_params.is_some() || proof.seam_evals.is_some() || proof.shout_proof.is_some()
        {
            return Err(OpticShoutError::Shape);
        }
        0usize
    } else {
        let expected_sp = choose_shout_params(info.flat_vals.len(), info.edges.len())?;
        if proof.shout_params != Some(expected_sp)
            || proof.seam_evals.is_none()
            || proof.shout_proof.is_none()
        {
            return Err(OpticShoutError::Shape);
        }
        1usize << expected_sp.log_n
    };

    let vars = cut_table_vars(n_in + n_sh);
    let w_params = WhirParams::new(vars, false).map_err(|_| OpticShoutError::Shape)?;
    let shout_comm_ref = proof.shout_proof.as_ref().map(|sp| &sp.commitment);
    bind_optic_shout_statement(
        hg,
        public_inputs,
        outputs,
        &proof.cut_commitment,
        shout_comm_ref,
        t,
    );

    let out_vars = outputs.len().max(1).next_power_of_two().trailing_zeros() as usize;
    let eq_out = eq_table(&t.challenge_exts(out_vars));
    let mut c = vec![Ext5::ZERO; hg.num_wires()];
    let mut sigma = Ext5::ZERO;
    for (k, (&w, &y)) in hg.outputs().iter().zip(outputs).enumerate() {
        c[w as usize] += eq_out[k];
        sigma += eq_out[k].mul_base(y);
    }

    let seam_terms = if let (Some(sp), Some((alpha_val, alpha_addr)), Some(s_proof)) = (
        proof.shout_params,
        proof.seam_evals,
        proof.shout_proof.as_ref(),
    ) {
        let r_sh = t.challenge_exts(sp.log_n);
        t.absorb_ext(b"optic-shout/seam", &[alpha_val, alpha_addr]);
        let beta_addr = t.challenge_ext();
        let beta_tag = t.challenge_ext();
        let eq_sh = eq_table(&r_sh);
        // Public expected tag & offset MLEs across the `n_sh` slots (padded slots have tag 0, offset 0):
        let mut expected_tag = Ext5::ZERO;
        let mut expected_offset = Ext5::ZERO;
        for (m, &(_, tid, offset, _)) in info.edges.iter().enumerate() {
            if tid != 0 {
                expected_tag += eq_sh[m].mul_base(Fp::new(tid as u64));
            }
            if offset != 0 {
                expected_offset += eq_sh[m].mul_base(Fp::new(offset as u64));
            }
        }
        let claim_joint = alpha_val + beta_addr * alpha_addr + beta_tag * expected_tag;
        verify_joint_eval(
            &sp,
            &info.flat_vals,
            &info.flat_tags,
            &r_sh,
            beta_addr,
            beta_tag,
            claim_joint,
            s_proof,
            t,
        )
        .map_err(OpticShoutError::Shout)?;
        let eta_val = t.challenge_ext();
        let eta_addr = t.challenge_ext();
        for (m, &(e, _, _, _)) in info.edges.iter().enumerate() {
            let src_w = hg.sources(e)[0] as usize;
            c[src_w] += eta_addr * eq_sh[m];
        }
        // Each lookup wire carries `local_idx_m = global_addr_m - offset_m` (and padded slots have `0`).
        sigma += eta_val * alpha_val + eta_addr * (alpha_addr - expected_offset);
        Some((eta_val, eq_sh))
    } else {
        None
    };

    let pub_fold = if !public_inputs.is_empty() {
        let p_vars = public_inputs.len().next_power_of_two().trailing_zeros() as usize;
        let eq_pub = eq_table(&t.challenge_exts(p_vars));
        let eta_pub = t.challenge_ext();
        let pub_dot: Ext5 = public_inputs
            .iter()
            .enumerate()
            .map(|(i, &x)| eq_pub[i].mul_base(x))
            .sum();
        sigma += eta_pub * pub_dot;
        Some((eta_pub, eq_pub))
    } else {
        None
    };

    let mut next_lp = proof.levels.iter();
    for l in (1..layers.depth()).rev() {
        let (constant, bil) = pull_cut_level(hg, layers.layer(l), &mut c);
        sigma -= constant;
        if bil.is_empty() {
            continue;
        }
        let lp = next_lp.next().ok_or(OpticShoutError::Shape)?;
        if lp.level != l as u32 {
            return Err(OpticShoutError::Shape);
        }
        let b_vars = bil.len().next_power_of_two().trailing_zeros() as usize;
        t.absorb_ext(b"optic-shout/h", &[lp.h]);
        let (rho, fin) = verify_rounds(t, DEFAULT_ROUND_LABEL, lp.h, &lp.rounds, b_vars, 3)
            .ok_or(OpticShoutError::Shape)?;
        let eq = eq_table(&rho);
        let g_rho: Ext5 = bil.iter().zip(&eq).map(|((g, _, _), e)| *g * *e).sum();
        if fin != g_rho * lp.a * lp.b {
            return Err(OpticShoutError::Level { level: l as u32 });
        }
        t.absorb_ext(b"optic-shout/ab", &[lp.a, lp.b]);
        let (l1, l2) = (t.challenge_ext(), t.challenge_ext());
        scatter_bil(&mut c, &bil, &rho, l1, l2);
        sigma = sigma - lp.h + l1 * lp.a + l2 * lp.b;
    }
    if next_lp.next().is_some() {
        return Err(OpticShoutError::Shape);
    }

    let mut ct = vec![Ext5::ZERO; 1 << vars];
    for (i, &w) in hg.inputs().iter().enumerate() {
        ct[i] = c[w as usize];
    }
    if let Some((eta_pub, eq_pub)) = &pub_fold {
        for i in 0..public_inputs.len() {
            ct[i] += *eta_pub * eq_pub[i];
        }
    }
    if let Some((eta_val, eq_sh)) = &seam_terms {
        for (m, &(e, _, _, _)) in info.edges.iter().enumerate() {
            let tgt_w = hg.targets(e)[0] as usize;
            ct[n_in + m] += c[tgt_w] + *eta_val * eq_sh[m];
        }
        for m in info.edges.len()..n_sh {
            ct[n_in + m] += *eta_val * eq_sh[m];
        }
    }

    let (rho, fin) = verify_rounds(t, DEFAULT_ROUND_LABEL, sigma, &proof.input_rounds, vars, 2)
        .ok_or(OpticShoutError::Shape)?;
    if fin != mle_eval(&ct, &rho) * proof.input_value {
        return Err(OpticShoutError::Inputs);
    }
    t.absorb_ext(b"optic-shout/input", &[proof.input_value]);
    verify(
        &w_params,
        &proof.cut_commitment,
        &[(rho, proof.input_value)],
        &proof.whir,
        t,
    )
    .map_err(OpticShoutError::Whir)
}

/// A public six-bit lookup and the canonical one-hot witness used by masked quadratic proofs.
///
/// `spec` remains an ordinary `Op::Lookup` hypergraph and performs happy-path evaluation. A
/// zero-knowledge condenser proof lowers that same table to `sum_i selector_i = 1`, boolean
/// selectors, `sum_i i selector_i = address`, and `sum_i table_i selector_i = value`; it therefore
/// does not inherit the unmasked sumchecks of the public-input Shout prover above.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OneHotLookup {
    spec: OpenHypergraph,
    table: [Fp; 64],
}

impl OneHotLookup {
    pub fn new(table: [Fp; 64]) -> Self {
        let spec = OpenHypergraph::singleton(Op::Lookup { len: 64, at: 0 }, &table);
        Self { spec, table }
    }

    pub fn spec(&self) -> &OpenHypergraph {
        &self.spec
    }

    pub fn table(&self) -> &[Fp; 64] {
        &self.table
    }

    /// Evaluate the actual `Lookup` and return its address, value and canonical one-hot witness.
    pub fn eval(&self, address: Fp) -> Result<(usize, Fp, [Fp; 64]), OpticShoutError> {
        let value = self.spec.eval(&[address])?[0];
        let at = address.value() as usize;
        if at >= 64 {
            return Err(OpticShoutError::Graph(HgError::Index { edge: 0 }));
        }
        let mut one_hot = [Fp::ZERO; 64];
        one_hot[at] = Fp::ONE;
        Ok((at, value, one_hot))
    }
}


#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_hot_lookup_matches_the_lookup_spec_at_every_address() {
        let table: [Fp; 64] = core::array::from_fn(|i| Fp::new((i * i + 7) as u64));
        let lookup = OneHotLookup::new(table);
        for i in 0..64 {
            let (at, value, one_hot) = lookup.eval(Fp::new(i as u64)).unwrap();
            assert_eq!(at, i);
            assert_eq!(value, table[i]);
            assert_eq!(one_hot.iter().copied().sum::<Fp>(), Fp::ONE);
            assert_eq!(one_hot[i], Fp::ONE);
            assert_eq!(one_hot.iter().filter(|&&x| x != Fp::ZERO).count(), 1);
            let address: Fp = one_hot.iter().enumerate().map(|(j, x)| Fp::new(j as u64) * *x).sum();
            let read: Fp = one_hot.iter().zip(table).map(|(s, v)| *s * v).sum();
            assert_eq!(address, Fp::new(i as u64));
            assert_eq!(read, value);
        }
        assert!(lookup.eval(Fp::new(64)).is_err());
    }

    /// Every table size from 2 to 2^16 and every lookup count up to 2^10 gets parameters whose
    /// stacked commitment WHIR has a plan for. Before, a table of 2 or 8 entries (one column)
    /// got 6 variables and no plan, and its proof failed with `Shape`.
    #[test]
    fn shout_params_have_a_whir_plan() {
        for log_k in 1..=16 {
            for lookups in [1, 2, 3, 64, 1000, 1024] {
                let p = choose_shout_params(1 << log_k, lookups).unwrap();
                assert!(p.stack_vars() >= 7, "2^{log_k} entries, {lookups} lookups: {p:?}");
                assert!(p.whir().is_ok(), "2^{log_k} entries, {lookups} lookups: {p:?}");
                assert!(1 << p.log_n >= lookups);
            }
        }
    }
}
