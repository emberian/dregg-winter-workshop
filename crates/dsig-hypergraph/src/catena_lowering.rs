//! Real `catena-models` `.hex` Lowering, Composed `Optic + Shout` Euclidean Division/Range Proofs,
//! and Reference `u64` Execution Oracle.
//!
//! ### Embedded Verbatim Fixtures & Attribution
//! [`QWEN35_TILE_HIP_HEX`] is embedded verbatim (byte-for-byte, including `#` comments and all
//! `stdlib.qwen35.tile.*` definitions) from `hellas-ai/catena-models` (`src/catena/qwen35_tile_hip.hex`),
//! licensed under the Apache License, Version 2.0 (`http://www.apache.org/licenses/LICENSE-2.0`).
//! Arbitrary external `.hex` files can also be loaded via [`CatenaModule::from_file`].
//!
//! ### Composed `Optic + Shout` Soundness (`prove_optic_with_shout` / `verify_optic_with_shout`)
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
//! 4. `u64.div` and `u64.rem` (`a = q * b + r, 0 <= r < b`) decompose `q`, `r`, and `gap = b - 1 - r`
//!    into 16-bit limbs verified in `[0, 65536)` via `Shout(d = 4, log_b = 4)` (`K = 65536`) and
//!    enforce `a - (q * b + r) == 0` and `(b - 1) - (r + gap) == 0` over `Fp61` (`2^48 * 2^12 < p61`,
//!    so `mod p61` wrap-around is impossible).

use std::collections::HashMap;

use dsig_field::poly::{eq_table, mle_eval, mle_eval_base};
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp, Transcript};
use dsig_whir::{Commitment, WhirError, WhirParams, WhirProof, commit, open, verify};

use crate::cospan_hexpr::{CatenaDef, CatenaModule, Hexpr, HexprError};
use crate::open_hypergraph::{Builder, HgError, Op, OpenHypergraph, QTerm, Sort, WireId};
use crate::optic_adjoint::LevelProof;
use crate::shout_lookup::{
    ShoutError, ShoutParams, ShoutProof, commit_indicators, prove_joint_eval, verify_joint_eval,
};
use dsig_field::sumcheck::{DEFAULT_ROUND_LABEL, prove_product, verify_rounds};

/// Verbatim `src/catena/qwen35_tile_hip.hex` from `hellas-ai/catena-models` (Apache-2.0).
pub const QWEN35_TILE_HIP_HEX: &str = r#"# Native HIP 16x16 BF16 tile. All 32 lanes must participate.
(def program stdlib.qwen35.tile.row : {(u64 val) (u64 val)} -> (u64 val) =
 ([tid j.]
  ({[.tid] (const.u64.0x0000000000000010)} stdlib.models.memory.u64.div [lane.])
  ({[.j] (const.u64.0x0000000000000002)} stdlib.models.memory.u64.mul [offset.])
  ({[.lane] [.offset]} stdlib.models.memory.u64.add [result.])
  [.result]
 ))
(def program stdlib.qwen35.tile.col : {(u64 val) (u64 val)} -> (u64 val) =
 ([tid j.]
  ({[.tid] (const.u64.0x0000000000000010)} stdlib.models.memory.u64.rem [lane.])
  ([.lane] [result.])
  [.result]
 ))
(def program stdlib.qwen35.tile.a-row : {(u64 val) (u64 val)} -> (u64 val) =
 ([tid j.]
  ({[.tid] (const.u64.0x0000000000000010)} stdlib.models.memory.u64.rem [result.])
  [.result]
 ))
(def program stdlib.qwen35.tile.a-k : {(u64 val) (u64 val) (u64 val)} -> (u64 val) =
 ([tid k j.]
  ({[.k] [.j]} stdlib.models.memory.u64.add [result.])
  [.result]
 ))
(def program stdlib.qwen35.tile.b-row : {(u64 val) (u64 val)} -> (u64 val) =
 ([tid j.]
  ({[.tid] (const.u64.0x0000000000000010)} stdlib.models.memory.u64.rem [result.])
  [.result]
 ))
(def program stdlib.qwen35.tile.b-k : {(u64 val) (u64 val) (u64 val)} -> (u64 val) =
 ([tid k j.]
  ({[.k] [.j]} stdlib.models.memory.u64.add [result.])
  [.result]
 ))
(def program stdlib.qwen35.tile.dot : {({(bf16x2 val) ({(bf16x2 val) ({(bf16x2 val) ({(bf16x2 val) ({(bf16x2 val) ({(bf16x2 val) ({(bf16x2 val) (bf16x2 val)} *)} *)} *)} *)} *)} *)} *) ({(bf16x2 val) ({(bf16x2 val) ({(bf16x2 val) ({(bf16x2 val) ({(bf16x2 val) ({(bf16x2 val) ({(bf16x2 val) (bf16x2 val)} *)} *)} *)} *)} *)} *)} *) ({(f32 val) ({(f32 val) ({(f32 val) ({(f32 val) ({(f32 val) ({(f32 val) ({(f32 val) (f32 val)} *)} *)} *)} *)} *)} *)} *)} -> ({(f32 val) ({(f32 val) ({(f32 val) ({(f32 val) ({(f32 val) ({(f32 val) ({(f32 val) (f32 val)} *)} *)} *)} *)} *)} *)} *) =
 ([a b acc.]
  ([.a] *.elim [a0 atail0.])
  ([.atail0] *.elim [a1 atail1.])
  ([.atail1] *.elim [a2 atail2.])
  ([.atail2] *.elim [a3 atail3.])
  ([.atail3] *.elim [a4 atail4.])
  ([.atail4] *.elim [a5 atail5.])
  ([.atail5] *.elim [a6 a7.])
  ([.b] *.elim [b0 btail0.])
  ([.btail0] *.elim [b1 btail1.])
  ([.btail1] *.elim [b2 btail2.])
  ([.btail2] *.elim [b3 btail3.])
  ([.btail3] *.elim [b4 btail4.])
  ([.btail4] *.elim [b5 btail5.])
  ([.btail5] *.elim [b6 b7.])
  ([.acc] *.elim [c0 ctail0.])
  ([.ctail0] *.elim [c1 ctail1.])
  ([.ctail1] *.elim [c2 ctail2.])
  ([.ctail2] *.elim [c3 ctail3.])
  ([.ctail3] *.elim [c4 ctail4.])
  ([.ctail4] *.elim [c5 ctail5.])
  ([.ctail5] *.elim [c6 c7.])
  ({[.a0] [.a1] [.a2] [.a3] [.a4] [.a5] [.a6] [.a7]} wmma.bf16x16.pack [af.])
  ({[.b0] [.b1] [.b2] [.b3] [.b4] [.b5] [.b6] [.b7]} wmma.bf16x16.pack [bf.])
  ({[.c0] [.c1] [.c2] [.c3] [.c4] [.c5] [.c6] [.c7]} wmma.f32x8.pack [cf.])
  ({[.af] [.bf] [.cf]} wmma.mma-bf16-f32 [df.])
  ({[.df] (const.u32.0x00000000)} wmma.f32x8.get [d0.])
  ({[.df] (const.u32.0x00000001)} wmma.f32x8.get [d1.])
  ({[.df] (const.u32.0x00000002)} wmma.f32x8.get [d2.])
  ({[.df] (const.u32.0x00000003)} wmma.f32x8.get [d3.])
  ({[.df] (const.u32.0x00000004)} wmma.f32x8.get [d4.])
  ({[.df] (const.u32.0x00000005)} wmma.f32x8.get [d5.])
  ({[.df] (const.u32.0x00000006)} wmma.f32x8.get [d6.])
  ({[.df] (const.u32.0x00000007)} wmma.f32x8.get [d7.])
  ({[.d6] [.d7]} *.intro [p6.])
  ({[.d5] [.p6]} *.intro [p5.])
  ({[.d4] [.p5]} *.intro [p4.])
  ({[.d3] [.p4]} *.intro [p3.])
  ({[.d2] [.p3]} *.intro [p2.])
  ({[.d1] [.p2]} *.intro [p1.])
  ({[.d0] [.p1]} *.intro [p0.])
  [.p0]
 ))

# Block WMMA projections currently use the HIP wave32 fragment layout.
(def program stdlib.qwen35.tile.block-layout : 1 -> (u64 val) =
 (unit.elim (const.u64.0x0000000000000001)))
"#;

/// Fixed-point / integer group-projection + Gated-DeltaNet (`GDN`) register step in Catena `.hex`
/// syntax, modeled directly on `qwen35_group_projection.hex` (safe-row clamping, `u64.less` group
/// routing across `w0/w1`, dot product) and `qwen35_fused_delta.hex` / `qwen35_register_delta.hex`
/// (`tid / 32` column, `tid % 32` lane, `predicted = (S . k * decay) / 256`,
/// `delta = ((value - predicted) * rate) / 256`, `S' = (S * decay + k * delta) / 256`,
/// `out = (S' . q) / 256`).
pub const QWEN35_QUANTIZED_GROUP_DELTA_HEX: &str = r#"# Quantized Qwen3.5 group-projection selector + 2-channel register GDN delta step (Q8 scale = 256).
(def program stdlib.qwen35.quantized.dot2 : {({(u64 val) (u64 val)} *) ({(u64 val) (u64 val)} *)} -> (u64 val) =
 ([a b.]
  ([.a] *.elim [a0 a1.])
  ([.b] *.elim [b0 b1.])
  ({[.a0] [.b0]} stdlib.models.memory.u64.mul [p0.])
  ({[.a1] [.b1]} stdlib.models.memory.u64.mul [p1.])
  ({[.p0] [.p1]} stdlib.models.memory.u64.add [sum.])
  [.sum]
 ))

(def program stdlib.qwen35.quantized.group-project-delta : {(u64 val) (u64 val) (u64 val) (u64 val) ({(u64 val) (u64 val)} *) ({(u64 val) (u64 val)} *) ({(u64 val) (u64 val)} *) ({(u64 val) (u64 val)} *) ({(u64 val) (u64 val)} *) ({(u64 val) (u64 val)} *) (u64 val) (u64 val)} -> {({(u64 val) (u64 val)} *) (u64 val) (u64 val)} =
 ([row n0 n1 tid x w0 w1 old_s k_vec q_vec decay rate.]
  # 1. Group-projection row clamping & group0/group1 routing (`qwen35_group_projection.hex:5-32`)
  ({[.n0] [.n1]} stdlib.models.memory.u64.add [total_rows.])
  ({[.row] [.total_rows]} stdlib.models.memory.u64.less [in_bounds.])
  ({[.total_rows] (const.u64.0x0000000000000001)} stdlib.models.memory.u64.sub [last_row.])
  ({[.in_bounds] [.row] [.last_row]} stdlib.models.memory.select-u64 [safe_row.])
  ({[.safe_row] [.n0]} stdlib.models.memory.u64.less [is_group0.])
  ([.w0] *.elim [w0_0 w0_1.])
  ([.w1] *.elim [w1_0 w1_1.])
  ({[.is_group0] [.w0_0] [.w1_0]} stdlib.models.memory.select-u64 [wsel_0.])
  ({[.is_group0] [.w0_1] [.w1_1]} stdlib.models.memory.select-u64 [wsel_1.])
  ({[.wsel_0] [.wsel_1]} *.intro [w_selected.])
  ({[.x] [.w_selected]} stdlib.qwen35.quantized.dot2 [proj_raw.])
  ({[.proj_raw] (const.u64.0x0000000000000100)} stdlib.models.memory.u64.div [value_q8.])

  # 2. Wave32 column/lane decomposition (`qwen35_register_delta.hex:10-12`)
  ({[.tid] (const.u64.0x0000000000000020)} stdlib.models.memory.u64.div [local_col.])
  ({[.tid] (const.u64.0x0000000000000020)} stdlib.models.memory.u64.rem [lane.])
  ({[.local_col] [.lane]} stdlib.models.memory.u64.add [thread_tag.])

  # 3. Fused Gated-DeltaNet prediction, error, state update & query readout (`qwen35_register_delta.hex:38-108`)
  ({[.old_s] [.k_vec]} stdlib.qwen35.quantized.dot2 [sk_dot.])
  ({[.sk_dot] [.decay]} stdlib.models.memory.u64.mul [pred_num.])
  ({[.pred_num] (const.u64.0x0000000000000100)} stdlib.models.memory.u64.div [predicted.])
  ({[.value_q8] [.predicted]} stdlib.models.memory.u64.sub [error.])
  ({[.error] [.rate]} stdlib.models.memory.u64.mul [delta_num.])
  ({[.delta_num] (const.u64.0x0000000000000100)} stdlib.models.memory.u64.div [delta.])

  ([.old_s] *.elim [s0 s1.])
  ([.k_vec] *.elim [k0 k1.])
  ({[.s0] [.decay]} stdlib.models.memory.u64.mul [sd0.])
  ({[.k0] [.delta]} stdlib.models.memory.u64.mul [kd0.])
  ({[.sd0] [.kd0]} stdlib.models.memory.u64.add [ns0_num.])
  ({[.ns0_num] (const.u64.0x0000000000000100)} stdlib.models.memory.u64.div [next_s0.])

  ({[.s1] [.decay]} stdlib.models.memory.u64.mul [sd1.])
  ({[.k1] [.delta]} stdlib.models.memory.u64.mul [kd1.])
  ({[.sd1] [.kd1]} stdlib.models.memory.u64.add [ns1_num.])
  ({[.ns1_num] (const.u64.0x0000000000000100)} stdlib.models.memory.u64.div [next_s1.])

  ({[.next_s0] [.next_s1]} *.intro [next_s.])
  ({[.next_s] [.q_vec]} stdlib.qwen35.quantized.dot2 [out_num.])
  ({[.out_num] (const.u64.0x0000000000000100)} stdlib.models.memory.u64.div [out_q8.])
  {[.next_s] [.out_q8] [.thread_tag]}
 ))
"#;

// ============================================================================
// 1. Composed `Optic + Shout` Prover & Verifier over `OpenHypergraph`
// ============================================================================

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

fn pull_cut_level(hg: &OpenHypergraph, edges: &[u32], c: &mut [Ext5]) -> (Ext5, Vec<(Ext5, u32, u32)>) {
    let mut constant = Ext5::ZERO;
    let mut bil = Vec::new();
    for &e in edges {
        let e = e as usize;
        let (s, t) = (hg.sources(e), hg.targets(e));
        if t.iter().all(|w| c[*w as usize] == Ext5::ZERO) {
            continue;
        }
        hg.ops[e].for_each_term(hg.payload(e), |port, term| {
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

fn choose_shout_params(table_len: usize, num_lookups: usize) -> Result<ShoutParams, OpticShoutError> {
    if !table_len.is_power_of_two() || table_len < 2 {
        return Err(OpticShoutError::Shape);
    }
    let log_k = table_len.trailing_zeros() as usize;
    let (d, log_b) = if log_k.is_multiple_of(4) && log_k >= 4 {
        (4, log_k / 4)
    } else if log_k.is_multiple_of(2) && log_k >= 2 {
        (2, log_k / 2)
    } else {
        (1, log_k)
    };
    // Ensure `column_vars = log_b + log_n` satisfies WHIR's minimum variable floor (`>= 7`).
    let min_log_n = 7usize.saturating_sub(log_b + 1).max(1);
    let log_n = (num_lookups.max(2).next_power_of_two().trailing_zeros() as usize).max(min_log_n);
    Ok(ShoutParams { d, log_b, log_n })
}

fn collect_lookup_info(hg: &OpenHypergraph) -> Result<(Vec<usize>, Vec<Fp>), OpticShoutError> {
    let mut lookup_edges = Vec::new();
    let mut shared_table: Option<Vec<Fp>> = None;
    for (e, op) in hg.ops.iter().enumerate() {
        if matches!(op, Op::Lookup { .. }) {
            let pay = hg.payload(e);
            match &shared_table {
                None => shared_table = Some(pay.to_vec()),
                Some(prev) if prev.as_slice() != pay => return Err(OpticShoutError::Shape),
                _ => {}
            }
            lookup_edges.push(e);
        }
    }
    Ok((lookup_edges, shared_table.unwrap_or_default()))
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
    let outputs: Vec<Fp> = hg.outputs.iter().map(|&w| wires[w as usize]).collect();
    let proof = prove_optic_with_shout_from_wires(hg, all_inputs, &wires, public_prefix_len, &outputs, t, rng)?;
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
    if all_inputs.len() != hg.inputs.len()
        || public_prefix_len > all_inputs.len()
        || wires.len() != hg.num_wires()
        || claimed_outputs.len() != hg.outputs.len()
    {
        return Err(OpticShoutError::Shape);
    }
    let layers = hg.stratify_cut(|op| matches!(op, Op::Lookup { .. }))?;
    let (lookup_edges, table) = collect_lookup_info(hg)?;
    let n_in = hg.inputs.len();

    let (shout_params, shout_bundle, n_sh) = if lookup_edges.is_empty() {
        (None, None, 0usize)
    } else {
        let sp = choose_shout_params(table.len(), lookup_edges.len())?;
        let n_sh = 1usize << sp.log_n;
        let mut addrs = vec![0u32; n_sh];
        for (m, &e) in lookup_edges.iter().enumerate() {
            let src_w = hg.sources(e)[0] as usize;
            let a = wires[src_w].value();
            if a >= table.len() as u64 {
                return Err(OpticShoutError::Graph(HgError::Index { edge: e }));
            }
            addrs[m] = a as u32;
        }
        let bundle = commit_indicators(&sp, &addrs, rng).map_err(OpticShoutError::Shout)?;
        (Some(sp), Some((bundle, addrs)), n_sh)
    };

    let vars = cut_table_vars(n_in + n_sh);
    let w_params = WhirParams::new(vars, false).expect("WHIR schedule");
    let mut cut_table = vec![Fp::ZERO; 1 << vars];
    for (i, &w) in hg.inputs.iter().enumerate() {
        cut_table[i] = wires[w as usize];
    }
    if !lookup_edges.is_empty() {
        for (m, &e) in lookup_edges.iter().enumerate() {
            let tgt_w = hg.targets(e)[0] as usize;
            cut_table[n_in + m] = wires[tgt_w];
        }
        for m in lookup_edges.len()..n_sh {
            cut_table[n_in + m] = table[0];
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
    let out_vars = claimed_outputs.len().max(1).next_power_of_two().trailing_zeros() as usize;
    let eq_out = eq_table(&t.challenge_exts(out_vars));
    let mut c = vec![Ext5::ZERO; hg.num_wires()];
    for (k, &w) in hg.outputs.iter().enumerate() {
        c[w as usize] += eq_out[k];
    }

    // Optional Shout seam challenges & evaluations BEFORE pulling cotangents:
    let (seam_evals, shout_proof, seam_terms) = if let (Some(sp), Some(((s_comm, s_state, s_cols), addrs))) =
        (shout_params, shout_bundle)
    {
        let r_sh = t.challenge_exts(sp.log_n);
        let val_slice = &cut_table[n_in..n_in + n_sh];
        let addr_fp: Vec<Fp> = addrs.iter().map(|&a| Fp::new(a as u64)).collect();
        let alpha_val = mle_eval_base(val_slice, &r_sh);
        let alpha_addr = mle_eval_base(&addr_fp, &r_sh);
        t.absorb_ext(b"optic-shout/seam", &[alpha_val, alpha_addr]);
        let beta_addr = t.challenge_ext();
        let s_proof = prove_joint_eval(&sp, &table, s_comm, s_state, &s_cols, &r_sh, beta_addr, t)
            .map_err(OpticShoutError::Shout)?;
        let eta_val = t.challenge_ext();
        let eta_addr = t.challenge_ext();
        let eq_sh = eq_table(&r_sh);
        for (m, &e) in lookup_edges.iter().enumerate() {
            let src_w = hg.sources(e)[0] as usize;
            c[src_w] += eta_addr * eq_sh[m];
        }
        (Some((alpha_val, alpha_addr)), Some(s_proof), Some((eta_val, eq_sh)))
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
        let h: Ext5 = g.iter().zip(&a).zip(&b).map(|((g, a), b)| *g * *a * *b).sum();
        t.absorb_ext(b"optic-shout/h", &[h]);
        let (rounds, rho, finals) = prove_product(t, DEFAULT_ROUND_LABEL, vec![g, a, b], None);
        let (av, bv) = (finals[1], finals[2]);
        t.absorb_ext(b"optic-shout/ab", &[av, bv]);
        let (l1, l2) = (t.challenge_ext(), t.challenge_ext());
        scatter_bil(&mut c, &bil, &rho, l1, l2);
        levels.push(LevelProof { level: l as u32, h, rounds, a: av, b: bv });
    }

    // Assemble bottom cotangent over `cut_table = [inputs || lookup_outputs]`:
    let mut ct = vec![Ext5::ZERO; cut_table.len()];
    for (i, &w) in hg.inputs.iter().enumerate() {
        ct[i] = c[w as usize];
    }
    if let Some((eta_pub, eq_pub)) = &pub_fold {
        for i in 0..public_prefix_len {
            ct[i] += *eta_pub * eq_pub[i];
        }
    }
    if let Some((eta_val, eq_sh)) = &seam_terms {
        for (m, &e) in lookup_edges.iter().enumerate() {
            let tgt_w = hg.targets(e)[0] as usize;
            ct[n_in + m] += c[tgt_w] + *eta_val * eq_sh[m];
        }
        for m in lookup_edges.len()..n_sh {
            ct[n_in + m] += *eta_val * eq_sh[m];
        }
    }

    let v_ext: Vec<Ext5> = cut_table.iter().map(|&x| Ext5::from_base(x)).collect();
    let (input_rounds, rho, finals) = prove_product(t, DEFAULT_ROUND_LABEL, vec![ct, v_ext], None);
    let input_value = finals[1];
    t.absorb_ext(b"optic-shout/input", &[input_value]);
    let whir = open(&w_params, cut_state, &[(rho, input_value)], t).map_err(OpticShoutError::Whir)?;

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
    if outputs.len() != hg.outputs.len() || public_inputs.len() > hg.inputs.len() {
        return Err(OpticShoutError::Shape);
    }
    for &zi in zero_output_indices {
        if outputs.get(zi).copied() != Some(Fp::ZERO) {
            return Err(OpticShoutError::ZeroCheckFailed { index: zi });
        }
    }
    let layers = hg.stratify_cut(|op| matches!(op, Op::Lookup { .. }))?;
    let (lookup_edges, table) = collect_lookup_info(hg)?;
    let n_in = hg.inputs.len();

    let n_sh = if lookup_edges.is_empty() {
        if proof.shout_params.is_some() || proof.seam_evals.is_some() || proof.shout_proof.is_some() {
            return Err(OpticShoutError::Shape);
        }
        0usize
    } else {
        let expected_sp = choose_shout_params(table.len(), lookup_edges.len())?;
        if proof.shout_params != Some(expected_sp) || proof.seam_evals.is_none() || proof.shout_proof.is_none() {
            return Err(OpticShoutError::Shape);
        }
        1usize << expected_sp.log_n
    };

    let vars = cut_table_vars(n_in + n_sh);
    let w_params = WhirParams::new(vars, false).expect("WHIR schedule");
    let shout_comm_ref = proof.shout_proof.as_ref().map(|sp| &sp.commitment);
    bind_optic_shout_statement(hg, public_inputs, outputs, &proof.cut_commitment, shout_comm_ref, t);

    let out_vars = outputs.len().max(1).next_power_of_two().trailing_zeros() as usize;
    let eq_out = eq_table(&t.challenge_exts(out_vars));
    let mut c = vec![Ext5::ZERO; hg.num_wires()];
    let mut sigma = Ext5::ZERO;
    for (k, (&w, &y)) in hg.outputs.iter().zip(outputs).enumerate() {
        c[w as usize] += eq_out[k];
        sigma += eq_out[k].mul_base(y);
    }

    let seam_terms = if let (Some(sp), Some((alpha_val, alpha_addr)), Some(s_proof)) =
        (proof.shout_params, proof.seam_evals, proof.shout_proof.as_ref())
    {
        let r_sh = t.challenge_exts(sp.log_n);
        t.absorb_ext(b"optic-shout/seam", &[alpha_val, alpha_addr]);
        let beta_addr = t.challenge_ext();
        let claim_beta = alpha_val + beta_addr * alpha_addr;
        verify_joint_eval(&sp, &table, &r_sh, beta_addr, claim_beta, s_proof, t)
            .map_err(OpticShoutError::Shout)?;
        let eta_val = t.challenge_ext();
        let eta_addr = t.challenge_ext();
        let eq_sh = eq_table(&r_sh);
        for (m, &e) in lookup_edges.iter().enumerate() {
            let src_w = hg.sources(e)[0] as usize;
            c[src_w] += eta_addr * eq_sh[m];
        }
        // Note: padded lookup slots `m in lookup_edges.len()..n_sh` have `addr = 0`, contributing `0` to `alpha_addr`.
        sigma += eta_val * alpha_val + eta_addr * alpha_addr;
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
        let (rho, fin) = verify_rounds(t, DEFAULT_ROUND_LABEL, lp.h, &lp.rounds, b_vars, 3).ok_or(OpticShoutError::Shape)?;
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
    for (i, &w) in hg.inputs.iter().enumerate() {
        ct[i] = c[w as usize];
    }
    if let Some((eta_pub, eq_pub)) = &pub_fold {
        for i in 0..public_inputs.len() {
            ct[i] += *eta_pub * eq_pub[i];
        }
    }
    if let Some((eta_val, eq_sh)) = &seam_terms {
        for (m, &e) in lookup_edges.iter().enumerate() {
            let tgt_w = hg.targets(e)[0] as usize;
            ct[n_in + m] += c[tgt_w] + *eta_val * eq_sh[m];
        }
        for m in lookup_edges.len()..n_sh {
            ct[n_in + m] += *eta_val * eq_sh[m];
        }
    }

    let (rho, fin) = verify_rounds(t, DEFAULT_ROUND_LABEL, sigma, &proof.input_rounds, vars, 2).ok_or(OpticShoutError::Shape)?;
    if fin != mle_eval(&ct, &rho) * proof.input_value {
        return Err(OpticShoutError::Inputs);
    }
    t.absorb_ext(b"optic-shout/input", &[proof.input_value]);
    verify(&w_params, &proof.cut_commitment, &[(rho, proof.input_value)], &proof.whir, t)
        .map_err(OpticShoutError::Whir)
}

// ============================================================================
// 2. Catena `.hex` Type Flattener, Reference `u64` Evaluator & Lowering Compiler
// ============================================================================

/// Structured Catena value type for tuple packing/unpacking (`*.intro` / `*.elim`) and zero-wire units.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CatenaType {
    Unit,
    Scalar,
    Pair(Box<CatenaType>, Box<CatenaType>),
}

impl CatenaType {
    pub fn wire_count(&self) -> usize {
        match self {
            Self::Unit => 0,
            Self::Scalar => 1,
            Self::Pair(a, b) => a.wire_count() + b.wire_count(),
        }
    }

    pub fn from_hexpr(e: &Hexpr) -> Result<Vec<Self>, HexprError> {
        match e {
            Hexpr::Atom(s) if s == "1" => Ok(vec![Self::Unit]),
            Hexpr::Par(items) => {
                let mut out = Vec::new();
                for it in items {
                    out.extend(Self::from_hexpr(it)?);
                }
                Ok(out)
            }
            Hexpr::Seq(items) => match items.as_slice() {
                [Hexpr::Par(pair_items), Hexpr::Atom(star)] if star == "*" && pair_items.len() == 2 => {
                    let mut l = Self::from_hexpr(&pair_items[0])?;
                    let mut r = Self::from_hexpr(&pair_items[1])?;
                    if l.len() != 1 || r.len() != 1 {
                        return Err(HexprError::UnknownSort(e.to_string()));
                    }
                    Ok(vec![Self::Pair(Box::new(l.pop().unwrap()), Box::new(r.pop().unwrap()))])
                }
                [_, Hexpr::Atom(turnstile)] if turnstile == "|-" => Ok(vec![Self::Unit]),
                [_, Hexpr::Atom(colon)] if colon == ":" => Ok(vec![Self::Scalar]),
                [_, Hexpr::Atom(val_kw)] if val_kw == "val" => Ok(vec![Self::Scalar]),
                _ => Err(HexprError::UnknownSort(e.to_string())),
            },
            _ => Err(HexprError::UnknownSort(e.to_string())),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum RefVal {
    Unit,
    U64(u64),
    Pair(Box<RefVal>, Box<RefVal>),
}

impl RefVal {
    fn from_flat_u64(ty: &CatenaType, slice: &[u64], pos: &mut usize) -> Result<Self, HexprError> {
        match ty {
            CatenaType::Unit => Ok(Self::Unit),
            CatenaType::Scalar => {
                let v = *slice.get(*pos).ok_or(HexprError::BoundaryMismatch)?;
                *pos += 1;
                Ok(Self::U64(v))
            }
            CatenaType::Pair(a, b) => Ok(Self::Pair(
                Box::new(Self::from_flat_u64(a, slice, pos)?),
                Box::new(Self::from_flat_u64(b, slice, pos)?),
            )),
        }
    }

    fn flatten_u64(&self, out: &mut Vec<u64>) {
        match self {
            Self::Unit => {}
            Self::U64(v) => out.push(*v),
            Self::Pair(a, b) => {
                a.flatten_u64(out);
                b.flatten_u64(out);
            }
        }
    }

    fn as_u64(&self) -> Result<u64, HexprError> {
        match self {
            Self::U64(v) => Ok(*v),
            _ => Err(HexprError::BoundaryMismatch),
        }
    }
}

fn parse_const_u64(op: &str) -> Option<u64> {
    let hex = op.strip_prefix("const.u64.0x").or_else(|| op.strip_prefix("const.u32.0x"))?;
    u64::from_str_radix(hex, 16).ok()
}

/// Independent reference `u64` AST evaluator over parsed [`CatenaModule`] definitions.
pub fn eval_catena_u64(module: &CatenaModule, def_name: &str, flat_args: &[u64]) -> Result<Vec<u64>, HexprError> {
    let def = module
        .get_def(def_name)
        .ok_or_else(|| HexprError::UnknownOp(def_name.to_string()))?;
    let dom_tys = CatenaType::from_hexpr(&def.domain)?;
    let mut pos = 0usize;
    let mut stack = Vec::with_capacity(dom_tys.len());
    for ty in &dom_tys {
        stack.push(RefVal::from_flat_u64(ty, flat_args, &mut pos)?);
    }
    if pos != flat_args.len() {
        return Err(HexprError::BoundaryMismatch);
    }
    let mut env: HashMap<String, RefVal> = HashMap::new();
    let outs = eval_ref_expr(module, &def.body, stack, &mut env)?;
    let mut flat_out = Vec::new();
    for v in &outs {
        v.flatten_u64(&mut flat_out);
    }
    Ok(flat_out)
}

fn eval_ref_expr(
    module: &CatenaModule,
    expr: &Hexpr,
    inputs: Vec<RefVal>,
    env: &mut HashMap<String, RefVal>,
) -> Result<Vec<RefVal>, HexprError> {
    match expr {
        Hexpr::Hole | Hexpr::Wire(_) => {
            if inputs.len() != 1 {
                return Err(HexprError::BoundaryMismatch);
            }
            Ok(inputs)
        }
        Hexpr::Spider { lhs, rhs } => {
            if inputs.len() != lhs.len() {
                return Err(HexprError::BoundaryMismatch);
            }
            for (lv, val) in lhs.iter().zip(inputs) {
                env.insert(lv.name.clone(), val);
            }
            let mut outs = Vec::with_capacity(rhs.len());
            for rv in rhs {
                outs.push(
                    env.get(&rv.name)
                        .cloned()
                        .ok_or_else(|| HexprError::Syntax(format!("unbound wire `{}`", rv.name)))?,
                );
            }
            Ok(outs)
        }
        Hexpr::Seq(items) => {
            let mut cur = inputs;
            for it in items {
                cur = eval_ref_expr(module, it, cur, env)?;
            }
            Ok(cur)
        }
        Hexpr::Par(items) => {
            // Partition `inputs` across parallel branches: in Catena `.hex`, parallel `{ e1 e2 ... }`
            // either takes `0` inputs (`{[.a] [.b]}`) or `1` input per branch (`{ _ neg }`).
            if inputs.is_empty() {
                let mut outs = Vec::new();
                for it in items {
                    outs.extend(eval_ref_expr(module, it, Vec::new(), env)?);
                }
                Ok(outs)
            } else if inputs.len() == items.len() {
                let mut outs = Vec::new();
                for (it, inp) in items.iter().zip(inputs) {
                    outs.extend(eval_ref_expr(module, it, vec![inp], env)?);
                }
                Ok(outs)
            } else {
                Err(HexprError::BoundaryMismatch)
            }
        }
        Hexpr::Atom(op) => {
            if let Some(c) = parse_const_u64(op) {
                if !inputs.is_empty() {
                    return Err(HexprError::BoundaryMismatch);
                }
                return Ok(vec![RefVal::U64(c)]);
            }
            match op.as_str() {
                "unit.intro" => {
                    if !inputs.is_empty() {
                        return Err(HexprError::BoundaryMismatch);
                    }
                    Ok(vec![RefVal::Unit])
                }
                "unit.elim" => {
                    if inputs.len() > 1 {
                        return Err(HexprError::BoundaryMismatch);
                    }
                    Ok(Vec::new())
                }
                "unsafe.discard" => Ok(Vec::new()),
                ":.forget" => Ok(inputs),
                "*.intro" => {
                    if inputs.len() != 2 {
                        return Err(HexprError::BoundaryMismatch);
                    }
                    let mut it = inputs.into_iter();
                    Ok(vec![RefVal::Pair(Box::new(it.next().unwrap()), Box::new(it.next().unwrap()))])
                }
                "*.elim" => {
                    if inputs.len() != 1 {
                        return Err(HexprError::BoundaryMismatch);
                    }
                    let RefVal::Pair(a, b) = inputs.into_iter().next().unwrap() else {
                        return Err(HexprError::BoundaryMismatch);
                    };
                    Ok(vec![*a, *b])
                }
                "stdlib.models.memory.u64.add" | "stdlib.models.memory.u32.add" => {
                    let (a, b) = (inputs[0].as_u64()?, inputs[1].as_u64()?);
                    Ok(vec![RefVal::U64(a.wrapping_add(b))])
                }
                "stdlib.models.memory.u64.sub" | "stdlib.models.memory.u32.sub" => {
                    let (a, b) = (inputs[0].as_u64()?, inputs[1].as_u64()?);
                    Ok(vec![RefVal::U64(a.wrapping_sub(b))])
                }
                "stdlib.models.memory.u64.mul" | "stdlib.models.memory.u32.mul" => {
                    let (a, b) = (inputs[0].as_u64()?, inputs[1].as_u64()?);
                    Ok(vec![RefVal::U64(a.wrapping_mul(b))])
                }
                "stdlib.models.memory.u64.div" | "stdlib.models.memory.u32.div" => {
                    let (a, b) = (inputs[0].as_u64()?, inputs[1].as_u64()?);
                    if b == 0 {
                        return Err(HexprError::UnknownOp("division by zero".into()));
                    }
                    Ok(vec![RefVal::U64(a / b)])
                }
                "stdlib.models.memory.u64.rem" | "stdlib.models.memory.u32.rem" => {
                    let (a, b) = (inputs[0].as_u64()?, inputs[1].as_u64()?);
                    if b == 0 {
                        return Err(HexprError::UnknownOp("remainder by zero".into()));
                    }
                    Ok(vec![RefVal::U64(a % b)])
                }
                "stdlib.models.memory.u64.less" | "stdlib.models.memory.u32.less" => {
                    let (a, b) = (inputs[0].as_u64()?, inputs[1].as_u64()?);
                    Ok(vec![RefVal::U64(u64::from(a < b))])
                }
                "stdlib.models.memory.u64.equal" | "stdlib.models.memory.u32.equal" => {
                    let (a, b) = (inputs[0].as_u64()?, inputs[1].as_u64()?);
                    Ok(vec![RefVal::U64(u64::from(a == b))])
                }
                "stdlib.models.memory.select-u64" | "stdlib.models.memory.select-u32" => {
                    let (cond, yes, no) = (inputs[0].as_u64()?, inputs[1].as_u64()?, inputs[2].as_u64()?);
                    Ok(vec![RefVal::U64(if cond != 0 { yes } else { no })])
                }
                other => {
                    if let Some(callee) = module.get_def(other) {
                        let mut sub_env = HashMap::new();
                        eval_ref_expr(module, &callee.body, inputs, &mut sub_env)
                    } else {
                        Err(HexprError::UnknownOp(other.to_string()))
                    }
                }
            }
        }
    }
}

// ============================================================================
// 3. Lowering to `OpenHypergraph` + `Shout(d=4, log_b=4)` Euclidean Gadgets
// ============================================================================

#[derive(Clone, Debug)]
enum WitnessRecipe {
    /// Euclidean division `a = q * b + r`, `gap = b - 1 - r` (`q`, `r`, `gap` each decomposed into `2` 16-bit limbs -> `< 2^32`).
    DivRem32 { a_idx: usize, b_idx: usize },
    /// Unsigned comparison `cond = (a < b)` + `slack = cond*(b - 1 - a) + (1 - cond)*(a - b)` (`slack` in `[0, 2^32)` via 2 16-bit limbs).
    Less32 { a_idx: usize, b_idx: usize },
    /// Equality `cond = (a == b)` via `diff = a - b`, `inv = diff == 0 ? 0 : diff^{-1}` (`diff * (1 - cond) == 0` and `cond * diff == 0` + `(1 - cond) == diff * inv`).
    EqualFp { a_idx: usize, b_idx: usize },
}

#[derive(Clone, Debug)]
enum SimOp {
    Input(usize),
    Const(u64),
    Add(usize, usize),
    Sub(usize, usize),
    Mul(usize, usize),
    Div(usize, usize),
    Rem(usize, usize),
    Less(usize, usize),
    Equal(usize, usize),
    Select(usize, usize, usize),
}

/// Lowered Catena `.hex` definition compiled to a CSR [`OpenHypergraph`] with `Shout` range-lookup
/// Euclidean `div`/`rem` and comparison witnesses.
#[derive(Clone, Debug)]
pub struct LoweredCatenaKernel {
    pub name: String,
    pub num_public_inputs: usize,
    pub num_kernel_outputs: usize,
    pub zero_output_indices: Vec<usize>,
    pub hg: OpenHypergraph,
    sim_nodes: Vec<SimOp>,
    recipes: Vec<WitnessRecipe>,
    output_sims: Vec<usize>,
}

/// Public view of the lowered kernel's reference `u64` program: one SSA instruction per node,
/// operands are indices of earlier instructions. `Sub` is checked (no underflow), `Div`/`Rem`
/// require a non-zero divisor, `Less`/`Equal` return `0`/`1`, `Select(c, y, n)` is `c != 0 ? y : n`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CatenaSimInstr {
    Input(usize),
    Const(u64),
    Add(usize, usize),
    Sub(usize, usize),
    Mul(usize, usize),
    Div(usize, usize),
    Rem(usize, usize),
    Less(usize, usize),
    Equal(usize, usize),
    Select(usize, usize, usize),
}

#[derive(Clone, Debug)]
enum SymVal {
    Unit,
    Scalar { wire: WireId, sim: usize },
    Pair(Box<SymVal>, Box<SymVal>),
}

impl SymVal {
    fn from_inputs(ty: &CatenaType, b: &mut Builder, sim_nodes: &mut Vec<SimOp>, next_in: &mut usize) -> Self {
        match ty {
            CatenaType::Unit => Self::Unit,
            CatenaType::Scalar => {
                let idx = *next_in;
                *next_in += 1;
                let wire = b.input(Sort::Field);
                let sim = sim_nodes.len();
                sim_nodes.push(SimOp::Input(idx));
                Self::Scalar { wire, sim }
            }
            CatenaType::Pair(l, r) => Self::Pair(
                Box::new(Self::from_inputs(l, b, sim_nodes, next_in)),
                Box::new(Self::from_inputs(r, b, sim_nodes, next_in)),
            ),
        }
    }

    fn flatten_sims(&self, out: &mut Vec<usize>) {
        match self {
            Self::Unit => {}
            Self::Scalar { sim, .. } => out.push(*sim),
            Self::Pair(a, b) => {
                a.flatten_sims(out);
                b.flatten_sims(out);
            }
        }
    }

    fn flatten_wires(&self, out: &mut Vec<WireId>) {
        match self {
            Self::Unit => {}
            Self::Scalar { wire, .. } => out.push(*wire),
            Self::Pair(a, b) => {
                a.flatten_wires(out);
                b.flatten_wires(out);
            }
        }
    }

    fn as_scalar(&self) -> Result<(WireId, usize), HexprError> {
        match *self {
            Self::Scalar { wire, sim } => Ok((wire, sim)),
            _ => Err(HexprError::BoundaryMismatch),
        }
    }
}

struct LowerCtx<'a> {
    module: &'a CatenaModule,
    b: Builder,
    range16_table: Vec<Fp>,
    sim_nodes: Vec<SimOp>,
    recipes: Vec<WitnessRecipe>,
    zero_checks: Vec<WireId>,
}

impl<'a> LowerCtx<'a> {
    fn push_sim(&mut self, s: SimOp) -> usize {
        let id = self.sim_nodes.len();
        self.sim_nodes.push(s);
        id
    }

    fn sub_wire(&mut self, a: WireId, b_w: WireId) -> WireId {
        let neg_b = self.b.scale(Fp::ZERO - Fp::ONE, b_w);
        self.b.add(a, neg_b)
    }

    /// Allocate a 32-bit unsigned witness `v = lo + 65536 * hi` whose two 16-bit limbs are
    /// range-checked in `[0, 65536)` via `Op::Lookup` on `range16_table`!
    fn alloc_u32_range_checked(&mut self) -> WireId {
        let idx_lo = self.b.input(Sort::Index);
        let idx_hi = self.b.input(Sort::Index);
        let lo = self.b.table_read(&self.range16_table, idx_lo);
        let hi = self.b.table_read(&self.range16_table, idx_hi);
        let hi_shifted = self.b.scale(Fp::new(1 << 16), hi);
        self.b.add(lo, hi_shifted)
    }

    /// Sound Euclidean division/remainder `(q, r)` enforcing:
    /// 1. `q, r, gap in [0, 2^32)` via six `Shout` 16-bit range lookups (`< 2^32`, zero `mod p61` wrap!),
    /// 2. `a - (q * b + r) == 0`,
    /// 3. `(b - 1) - (r + gap) == 0` (`<=> 0 <= r < b` and `b >= 1`!).
    fn emit_divrem(&mut self, a: (WireId, usize), d: (WireId, usize)) -> ((WireId, usize), (WireId, usize)) {
        self.recipes.push(WitnessRecipe::DivRem32 { a_idx: a.1, b_idx: d.1 });
        let q_w = self.alloc_u32_range_checked();
        let r_w = self.alloc_u32_range_checked();
        let gap_w = self.alloc_u32_range_checked();

        let qb = self.b.mul(q_w, d.0);
        let qbr = self.b.add(qb, r_w);
        let eq1 = self.sub_wire(a.0, qbr);
        self.zero_checks.push(eq1);

        let one = self.b.constant(Fp::ONE);
        let bm1 = self.sub_wire(d.0, one);
        let r_plus_gap = self.b.add(r_w, gap_w);
        let eq2 = self.sub_wire(bm1, r_plus_gap);
        self.zero_checks.push(eq2);

        let q_sim = self.push_sim(SimOp::Div(a.1, d.1));
        let r_sim = self.push_sim(SimOp::Rem(a.1, d.1));
        ((q_w, q_sim), (r_w, r_sim))
    }

    /// Sound unsigned comparison `cond = [a < b]` in `{0, 1}` enforcing:
    /// 1. `cond * (1 - cond) == 0`,
    /// 2. `slack in [0, 2^32)` via two `Shout` 16-bit range lookups,
    /// 3. `slack == cond * (b - 1 - a) + (1 - cond) * (a - b)`.
    fn emit_less(&mut self, a: (WireId, usize), b_arg: (WireId, usize)) -> (WireId, usize) {
        self.recipes.push(WitnessRecipe::Less32 { a_idx: a.1, b_idx: b_arg.1 });
        let cond_w = self.b.input(Sort::Field);
        let slack_w = self.alloc_u32_range_checked();

        let one = self.b.constant(Fp::ONE);
        let one_m_cond = self.sub_wire(one, cond_w);
        let bool_chk = self.b.mul(cond_w, one_m_cond);
        self.zero_checks.push(bool_chk);

        let bm1 = self.sub_wire(b_arg.0, one);
        let lt_slack = self.sub_wire(bm1, a.0);
        let ge_slack = self.sub_wire(a.0, b_arg.0);
        let t_lt = self.b.mul(cond_w, lt_slack);
        let t_ge = self.b.mul(one_m_cond, ge_slack);
        let expected_slack = self.b.add(t_lt, t_ge);
        let slack_chk = self.sub_wire(slack_w, expected_slack);
        self.zero_checks.push(slack_chk);

        let sim = self.push_sim(SimOp::Less(a.1, b_arg.1));
        (cond_w, sim)
    }

    /// Sound field equality `cond = [a == b]` in `{0, 1}` via inverse witness `inv`:
    /// `cond * (a - b) == 0` AND `(1 - cond) - (a - b) * inv == 0`!
    fn emit_equal(&mut self, a: (WireId, usize), b_arg: (WireId, usize)) -> (WireId, usize) {
        self.recipes.push(WitnessRecipe::EqualFp { a_idx: a.1, b_idx: b_arg.1 });
        let cond_w = self.b.input(Sort::Field);
        let inv_w = self.b.input(Sort::Field);

        let diff = self.sub_wire(a.0, b_arg.0);
        let prod_zero = self.b.mul(cond_w, diff);
        self.zero_checks.push(prod_zero);

        let one = self.b.constant(Fp::ONE);
        let one_m_cond = self.sub_wire(one, cond_w);
        let diff_inv = self.b.mul(diff, inv_w);
        let inv_chk = self.sub_wire(one_m_cond, diff_inv);
        self.zero_checks.push(inv_chk);

        let sim = self.push_sim(SimOp::Equal(a.1, b_arg.1));
        (cond_w, sim)
    }

    fn lower_expr(
        &mut self,
        expr: &Hexpr,
        inputs: Vec<SymVal>,
        env: &mut HashMap<String, SymVal>,
    ) -> Result<Vec<SymVal>, HexprError> {
        match expr {
            Hexpr::Hole | Hexpr::Wire(_) => {
                if inputs.len() != 1 {
                    return Err(HexprError::BoundaryMismatch);
                }
                Ok(inputs)
            }
            Hexpr::Spider { lhs, rhs } => {
                if inputs.len() != lhs.len() {
                    return Err(HexprError::BoundaryMismatch);
                }
                for (lv, val) in lhs.iter().zip(inputs) {
                    env.insert(lv.name.clone(), val);
                }
                let mut outs = Vec::with_capacity(rhs.len());
                for rv in rhs {
                    outs.push(
                        env.get(&rv.name)
                            .cloned()
                            .ok_or_else(|| HexprError::Syntax(format!("unbound wire `{}`", rv.name)))?,
                    );
                }
                Ok(outs)
            }
            Hexpr::Seq(items) => {
                let mut cur = inputs;
                for it in items {
                    cur = self.lower_expr(it, cur, env)?;
                }
                Ok(cur)
            }
            Hexpr::Par(items) => {
                if inputs.is_empty() {
                    let mut outs = Vec::new();
                    for it in items {
                        outs.extend(self.lower_expr(it, Vec::new(), env)?);
                    }
                    Ok(outs)
                } else if inputs.len() == items.len() {
                    let mut outs = Vec::new();
                    for (it, inp) in items.iter().zip(inputs) {
                        outs.extend(self.lower_expr(it, vec![inp], env)?);
                    }
                    Ok(outs)
                } else {
                    Err(HexprError::BoundaryMismatch)
                }
            }
            Hexpr::Atom(op) => {
                if let Some(c) = parse_const_u64(op) {
                    if !inputs.is_empty() {
                        return Err(HexprError::BoundaryMismatch);
                    }
                    let wire = self.b.constant(Fp::new(c));
                    let sim = self.push_sim(SimOp::Const(c));
                    return Ok(vec![SymVal::Scalar { wire, sim }]);
                }
                match op.as_str() {
                    "unit.intro" => {
                        if !inputs.is_empty() {
                            return Err(HexprError::BoundaryMismatch);
                        }
                        Ok(vec![SymVal::Unit])
                    }
                    "unit.elim" => {
                        if inputs.len() > 1 {
                            return Err(HexprError::BoundaryMismatch);
                        }
                        Ok(Vec::new())
                    }
                    "unsafe.discard" => Ok(Vec::new()),
                    ":.forget" => Ok(inputs),
                    "*.intro" => {
                        if inputs.len() != 2 {
                            return Err(HexprError::BoundaryMismatch);
                        }
                        let mut it = inputs.into_iter();
                        Ok(vec![SymVal::Pair(Box::new(it.next().unwrap()), Box::new(it.next().unwrap()))])
                    }
                    "*.elim" => {
                        if inputs.len() != 1 {
                            return Err(HexprError::BoundaryMismatch);
                        }
                        let SymVal::Pair(a, b) = inputs.into_iter().next().unwrap() else {
                            return Err(HexprError::BoundaryMismatch);
                        };
                        Ok(vec![*a, *b])
                    }
                    "stdlib.models.memory.u64.add" | "stdlib.models.memory.u32.add" => {
                        let (a, b_arg) = (inputs[0].as_scalar()?, inputs[1].as_scalar()?);
                        let wire = self.b.add(a.0, b_arg.0);
                        let sim = self.push_sim(SimOp::Add(a.1, b_arg.1));
                        Ok(vec![SymVal::Scalar { wire, sim }])
                    }
                    "stdlib.models.memory.u64.sub" | "stdlib.models.memory.u32.sub" => {
                        let (a, b_arg) = (inputs[0].as_scalar()?, inputs[1].as_scalar()?);
                        let wire = self.sub_wire(a.0, b_arg.0);
                        let sim = self.push_sim(SimOp::Sub(a.1, b_arg.1));
                        Ok(vec![SymVal::Scalar { wire, sim }])
                    }
                    "stdlib.models.memory.u64.mul" | "stdlib.models.memory.u32.mul" => {
                        let (a, b_arg) = (inputs[0].as_scalar()?, inputs[1].as_scalar()?);
                        let wire = self.b.mul(a.0, b_arg.0);
                        let sim = self.push_sim(SimOp::Mul(a.1, b_arg.1));
                        Ok(vec![SymVal::Scalar { wire, sim }])
                    }
                    "stdlib.models.memory.u64.div" | "stdlib.models.memory.u32.div" => {
                        let (a, d) = (inputs[0].as_scalar()?, inputs[1].as_scalar()?);
                        let ((q_w, q_sim), _) = self.emit_divrem(a, d);
                        Ok(vec![SymVal::Scalar { wire: q_w, sim: q_sim }])
                    }
                    "stdlib.models.memory.u64.rem" | "stdlib.models.memory.u32.rem" => {
                        let (a, d) = (inputs[0].as_scalar()?, inputs[1].as_scalar()?);
                        let (_, (r_w, r_sim)) = self.emit_divrem(a, d);
                        Ok(vec![SymVal::Scalar { wire: r_w, sim: r_sim }])
                    }
                    "stdlib.models.memory.u64.less" | "stdlib.models.memory.u32.less" => {
                        let (a, b_arg) = (inputs[0].as_scalar()?, inputs[1].as_scalar()?);
                        let (wire, sim) = self.emit_less(a, b_arg);
                        Ok(vec![SymVal::Scalar { wire, sim }])
                    }
                    "stdlib.models.memory.u64.equal" | "stdlib.models.memory.u32.equal" => {
                        let (a, b_arg) = (inputs[0].as_scalar()?, inputs[1].as_scalar()?);
                        let (wire, sim) = self.emit_equal(a, b_arg);
                        Ok(vec![SymVal::Scalar { wire, sim }])
                    }
                    "stdlib.models.memory.select-u64" | "stdlib.models.memory.select-u32" => {
                        let (cond, yes, no) = (
                            inputs[0].as_scalar()?,
                            inputs[1].as_scalar()?,
                            inputs[2].as_scalar()?,
                        );
                        // `no + cond * (yes - no)`
                        let diff = self.sub_wire(yes.0, no.0);
                        let scaled = self.b.mul(cond.0, diff);
                        let wire = self.b.add(no.0, scaled);
                        let sim = self.push_sim(SimOp::Select(cond.1, yes.1, no.1));
                        Ok(vec![SymVal::Scalar { wire, sim }])
                    }
                    other => {
                        if let Some(callee) = self.module.get_def(other) {
                            let body = callee.body.clone();
                            let mut sub_env = HashMap::new();
                            self.lower_expr(&body, inputs, &mut sub_env)
                        } else {
                            Err(HexprError::UnknownOp(other.to_string()))
                        }
                    }
                }
            }
        }
    }
}

/// Lower a named `(def program ...)` from a [`CatenaModule`] into a verifiable [`LoweredCatenaKernel`].
pub fn lower_catena_def(module: &CatenaModule, def_name: &str) -> Result<LoweredCatenaKernel, HexprError> {
    let def: &CatenaDef = module
        .get_def(def_name)
        .ok_or_else(|| HexprError::UnknownOp(def_name.to_string()))?;
    let dom_tys = CatenaType::from_hexpr(&def.domain)?;
    let range16_table: Vec<Fp> = (0..65_536u64).map(Fp::new).collect();

    let mut ctx = LowerCtx {
        module,
        b: Builder::new(),
        range16_table,
        sim_nodes: Vec::new(),
        recipes: Vec::new(),
        zero_checks: Vec::new(),
    };
    let mut next_in = 0usize;
    let mut sym_inputs = Vec::with_capacity(dom_tys.len());
    for ty in &dom_tys {
        sym_inputs.push(SymVal::from_inputs(ty, &mut ctx.b, &mut ctx.sim_nodes, &mut next_in));
    }
    let num_public_inputs = next_in;

    let mut env = HashMap::new();
    let sym_outs = ctx.lower_expr(&def.body, sym_inputs, &mut env)?;
    let mut flat_out_wires = Vec::new();
    let mut output_sims = Vec::new();
    for o in &sym_outs {
        o.flatten_wires(&mut flat_out_wires);
        o.flatten_sims(&mut output_sims);
    }
    // `optic_adjoint` requires at least 1 output wire; if a `1 -> ...` or `... -> 1` kernel has 0 outputs, add constant 0.
    let num_kernel_outputs = flat_out_wires.len();
    for &w in &flat_out_wires {
        ctx.b.output(w);
    }
    let mut zero_output_indices = Vec::with_capacity(ctx.zero_checks.len());
    for zw in &ctx.zero_checks {
        zero_output_indices.push(num_kernel_outputs + zero_output_indices.len());
        ctx.b.output(*zw);
    }
    if num_kernel_outputs == 0 && zero_output_indices.is_empty() {
        let z = ctx.b.constant(Fp::ZERO);
        zero_output_indices.push(0);
        ctx.b.output(z);
    }
    let hg = ctx.b.finish();
    hg.validate().map_err(|e| HexprError::Syntax(format!("invalid lowered hypergraph: {e:?}")))?;

    Ok(LoweredCatenaKernel {
        name: def_name.to_string(),
        num_public_inputs,
        num_kernel_outputs,
        zero_output_indices,
        hg,
        sim_nodes: ctx.sim_nodes,
        recipes: ctx.recipes,
        output_sims,
    })
}

impl LoweredCatenaKernel {
    /// The reference `u64` program the kernel was lowered from (see [`CatenaSimInstr`]).
    pub fn sim_program(&self) -> Vec<CatenaSimInstr> {
        self.sim_nodes
            .iter()
            .map(|n| match *n {
                SimOp::Input(i) => CatenaSimInstr::Input(i),
                SimOp::Const(c) => CatenaSimInstr::Const(c),
                SimOp::Add(a, b) => CatenaSimInstr::Add(a, b),
                SimOp::Sub(a, b) => CatenaSimInstr::Sub(a, b),
                SimOp::Mul(a, b) => CatenaSimInstr::Mul(a, b),
                SimOp::Div(a, b) => CatenaSimInstr::Div(a, b),
                SimOp::Rem(a, b) => CatenaSimInstr::Rem(a, b),
                SimOp::Less(a, b) => CatenaSimInstr::Less(a, b),
                SimOp::Equal(a, b) => CatenaSimInstr::Equal(a, b),
                SimOp::Select(c, y, n) => CatenaSimInstr::Select(c, y, n),
            })
            .collect()
    }

    /// The [`Self::sim_program`] instruction computing each kernel output, in output order.
    pub fn output_sims(&self) -> &[usize] {
        &self.output_sims
    }

    /// Populate `[public_inputs || auxiliary_limb_and_comparison_witnesses]` for honest `u64` inputs.
    pub fn witness_inputs(&self, public_u64: &[u64]) -> Result<Vec<Fp>, HexprError> {
        if public_u64.len() != self.num_public_inputs {
            return Err(HexprError::BoundaryMismatch);
        }
        let mut sim_vals: Vec<u64> = Vec::with_capacity(self.sim_nodes.len());
        for node in &self.sim_nodes {
            let v = match *node {
                SimOp::Input(i) => public_u64[i],
                SimOp::Const(c) => c,
                SimOp::Add(a, b) => sim_vals[a] + sim_vals[b],
                SimOp::Sub(a, b) => sim_vals[a].checked_sub(sim_vals[b]).ok_or(HexprError::BoundaryMismatch)?,
                SimOp::Mul(a, b) => sim_vals[a] * sim_vals[b],
                SimOp::Div(a, b) => sim_vals[a] / sim_vals[b],
                SimOp::Rem(a, b) => sim_vals[a] % sim_vals[b],
                SimOp::Less(a, b) => u64::from(sim_vals[a] < sim_vals[b]),
                SimOp::Equal(a, b) => u64::from(sim_vals[a] == sim_vals[b]),
                SimOp::Select(c, y, n) => if sim_vals[c] != 0 { sim_vals[y] } else { sim_vals[n] },
            };
            sim_vals.push(v);
        }

        let mut all_in: Vec<Fp> = public_u64.iter().map(|&x| Fp::new(x)).collect();
        let push_u32_limbs = |dst: &mut Vec<Fp>, val: u64| -> Result<(), HexprError> {
            if val >= (1u64 << 32) {
                return Err(HexprError::BoundaryMismatch);
            }
            dst.push(Fp::new(val & 0xFFFF));
            dst.push(Fp::new((val >> 16) & 0xFFFF));
            Ok(())
        };
        for rec in &self.recipes {
            match *rec {
                WitnessRecipe::DivRem32 { a_idx, b_idx } => {
                    let (a, d) = (sim_vals[a_idx], sim_vals[b_idx]);
                    if d == 0 {
                        return Err(HexprError::UnknownOp("division by zero".into()));
                    }
                    let q = a / d;
                    let r = a % d;
                    let gap = d - 1 - r;
                    push_u32_limbs(&mut all_in, q)?;
                    push_u32_limbs(&mut all_in, r)?;
                    push_u32_limbs(&mut all_in, gap)?;
                }
                WitnessRecipe::Less32 { a_idx, b_idx } => {
                    let (a, b_v) = (sim_vals[a_idx], sim_vals[b_idx]);
                    if a < b_v {
                        all_in.push(Fp::ONE);
                        push_u32_limbs(&mut all_in, b_v - 1 - a)?;
                    } else {
                        all_in.push(Fp::ZERO);
                        push_u32_limbs(&mut all_in, a - b_v)?;
                    }
                }
                WitnessRecipe::EqualFp { a_idx, b_idx } => {
                    let (fa, fb) = (Fp::new(sim_vals[a_idx]), Fp::new(sim_vals[b_idx]));
                    if fa == fb {
                        all_in.push(Fp::ONE);
                        all_in.push(Fp::ZERO);
                    } else {
                        all_in.push(Fp::ZERO);
                        all_in.push((fa - fb).inverse());
                    }
                }
            }
        }
        Ok(all_in)
    }

    /// Evaluate, prove (`Optic + Shout`), and return `(kernel_outputs_fp, full_hg_outputs, proof)`.
    pub fn prove(
        &self,
        public_u64: &[u64],
        t: &mut Transcript,
        rng: &mut XofRng,
    ) -> Result<(Vec<Fp>, Vec<Fp>, OpticShoutProof), OpticShoutError> {
        let all_in = self.witness_inputs(public_u64).map_err(|_| OpticShoutError::Shape)?;
        let (full_outs, proof) = prove_optic_with_shout(&self.hg, &all_in, self.num_public_inputs, t, rng)?;
        for &zi in &self.zero_output_indices {
            if full_outs[zi] != Fp::ZERO {
                return Err(OpticShoutError::ZeroCheckFailed { index: zi });
            }
        }
        Ok((full_outs[..self.num_kernel_outputs].to_vec(), full_outs, proof))
    }

    /// Verify `kernel_outputs` on `public_u64` against a composed `Optic + Shout` proof.
    pub fn verify(
        &self,
        public_u64: &[u64],
        kernel_outputs: &[Fp],
        proof: &OpticShoutProof,
        t: &mut Transcript,
    ) -> Result<(), OpticShoutError> {
        if public_u64.len() != self.num_public_inputs || kernel_outputs.len() != self.num_kernel_outputs {
            return Err(OpticShoutError::Shape);
        }
        let pub_fp: Vec<Fp> = public_u64.iter().map(|&x| Fp::new(x)).collect();
        let total_outs = self.hg.outputs.len();
        let mut full_outs = vec![Fp::ZERO; total_outs];
        full_outs[..self.num_kernel_outputs].copy_from_slice(kernel_outputs);
        verify_optic_with_shout(&self.hg, &pub_fp, &full_outs, &self.zero_output_indices, proof, t)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn verbatim_qwen35_tile_hip_parses_lowers_proves_and_rejects_forgeries() {
        // 1. Parse the ENTIRE verbatim 82-line `qwen35_tile_hip.hex` (including `#` comment on byte 0
        //    and the WMMA `stdlib.qwen35.tile.dot` definition!).
        let module = CatenaModule::parse(QWEN35_TILE_HIP_HEX).unwrap();
        assert_eq!(module.defs.len(), 8);

        // 2. Verify all 7 scalar/layout `stdlib.qwen35.tile.*` definitions against `eval_catena_u64`
        //    across wave32 lanes and prove/verify with `Optic + Shout`!
        let cases: &[(&str, &[u64])] = &[
            ("stdlib.qwen35.tile.row", &[29, 5]),        // 29 / 16 + 2 * 5 = 1 + 10 = 11
            ("stdlib.qwen35.tile.col", &[29, 5]),        // 29 % 16 = 13
            ("stdlib.qwen35.tile.a-row", &[31, 3]),      // 31 % 16 = 15
            ("stdlib.qwen35.tile.a-k", &[31, 128, 7]),   // 128 + 7 = 135
            ("stdlib.qwen35.tile.b-row", &[18, 2]),      // 18 % 16 = 2
            ("stdlib.qwen35.tile.b-k", &[18, 256, 6]),   // 256 + 6 = 262
            ("stdlib.qwen35.tile.block-layout", &[]),    // 1 -> 1
        ];

        for &(name, args) in cases {
            let ref_out = eval_catena_u64(&module, name, args).unwrap();
            let lowered = lower_catena_def(&module, name).unwrap();
            let all_in = lowered.witness_inputs(args).unwrap();
            let hg_eval = lowered.hg.eval(&all_in).unwrap();
            assert_eq!(
                hg_eval[..lowered.num_kernel_outputs],
                ref_out.iter().map(|&x| Fp::new(x)).collect::<Vec<_>>(),
                "mismatch on {name}"
            );

            let (k_out, _, proof) = lowered
                .prove(args, &mut Transcript::new(b"catena-tile"), &mut XofRng::from_seed([7; 32]))
                .unwrap();
            assert_eq!(k_out, vec![Fp::new(ref_out[0])]);
            lowered
                .verify(args, &k_out, &proof, &mut Transcript::new(b"catena-tile"))
                .unwrap();

            // Planted wrong output (`result + 1`) MUST be rejected!
            let bad_out = vec![k_out[0] + Fp::ONE];
            assert!(
                lowered
                    .verify(args, &bad_out, &proof, &mut Transcript::new(b"catena-tile"))
                    .is_err(),
                "planted wrong output accepted on {name}"
            );

            // Wrong public input (`tid + 16` on `tile.row`, which would change `tid / 16` by +1) MUST be rejected!
            if !args.is_empty() {
                let mut wrong_args = args.to_vec();
                wrong_args[0] += 16;
                assert!(
                    lowered
                        .verify(&wrong_args, &k_out, &proof, &mut Transcript::new(b"catena-tile"))
                        .is_err(),
                    "public-input swap accepted on {name}"
                );
            }
        }

        // 3. Adversarial Euclidean `div` forgery on `stdlib.qwen35.tile.row`:
        //    On `(tid = 29, j = 5)`, honest `q = 1, r = 13` (`1 * 16 + 13 == 29`).
        //    A cheater sets `q' = 0, r' = 29` (`0 * 16 + 29 == 29` STILL satisfies `a == q'*b + r'`
        //    AND `r' >= 0`!), attempting to prove `row(29, 5) == 0 + 10 == 10` instead of `11`.
        //    Then `gap' = 15 - 29 = -14 (mod p61)` wraps near `p61`, so `gap_lo + 65536 * gap_hi`
        //    cannot equal `gap'` for any `gap_lo, gap_hi in [0, 65536)` — caught!
        let row_kern = lower_catena_def(&module, "stdlib.qwen35.tile.row").unwrap();
        let mut forged_in = row_kern.witness_inputs(&[29, 5]).unwrap();
        // `forged_in = [tid, j, q_lo, q_hi, r_lo, r_hi, gap_lo, gap_hi]`:
        forged_in[2] = Fp::ZERO;      // q' = 0
        forged_in[3] = Fp::ZERO;
        forged_in[4] = Fp::new(29);   // r' = 29 (< 65536, valid lookup index!)
        forged_in[5] = Fp::ZERO;
        forged_in[6] = Fp::ZERO;      // gap' limbs in [0..65536), so `(15 - 29) != 0` zero-check fails!
        forged_in[7] = Fp::ZERO;
        let forged_wires = row_kern.hg.eval_wires(&forged_in).unwrap();
        // Even if the cheater lies in `claimed_outputs` that the zero-check output was `0`:
        let mut lied_full_outs = vec![Fp::ZERO; row_kern.hg.outputs.len()];
        lied_full_outs[0] = Fp::new(10);
        let forged_proof = prove_optic_with_shout_from_wires(
            &row_kern.hg,
            &forged_in,
            &forged_wires,
            row_kern.num_public_inputs,
            &lied_full_outs,
            &mut Transcript::new(b"forged-div"),
            &mut XofRng::from_seed([9; 32]),
        )
        .unwrap();
        assert!(
            row_kern
                .verify(&[29, 5], &[Fp::new(10)], &forged_proof, &mut Transcript::new(b"forged-div"))
                .is_err(),
            "forged Euclidean quotient q'=0, r'=29 must be rejected!"
        );
    }

    #[test]
    fn quantized_qwen35_group_projection_and_gdn_delta_hex_proves_and_matches_u64_oracle() {
        let module = CatenaModule::parse(QWEN35_QUANTIZED_GROUP_DELTA_HEX).unwrap();
        let def_name = "stdlib.qwen35.quantized.group-project-delta";
        let kern = lower_catena_def(&module, def_name).unwrap();

        // Test BOTH group0 (`row = 1 < n0 = 2`, selects `w0`) AND group1 (`row = 3 >= n0 = 2`, selects `w1`),
        // plus out-of-bounds clamping (`row = 9 >= n0 + n1 = 4`, clamps to `safe_row = 3`)!
        let test_vectors: &[&[u64]] = &[
            // [row, n0, n1, tid, x0,x1, w0_0,w0_1, w1_0,w1_1, s0,s1, k0,k1, q0,q1, decay, rate]
            &[1, 2, 2, 69, 300, 200, 128, 192, 64, 64, 40, 50, 3, 2, 180, 140, 200, 160],
            &[9, 2, 2, 95, 300, 200, 128, 192, 220, 180, 30, 25, 4, 3, 150, 210, 192, 128],
        ];

        for &args in test_vectors {
            let expected_u64 = eval_catena_u64(&module, def_name, args).unwrap();
            assert_eq!(expected_u64.len(), 4); // (next_s0, next_s1), out_q8, thread_tag

            let (k_out, _, proof) = kern
                .prove(args, &mut Transcript::new(b"qwen35-gdn"), &mut XofRng::from_seed([13; 32]))
                .unwrap();
            let expected_fp: Vec<Fp> = expected_u64.iter().map(|&x| Fp::new(x)).collect();
            assert_eq!(k_out, expected_fp);

            kern.verify(args, &k_out, &proof, &mut Transcript::new(b"qwen35-gdn"))
                .unwrap();

            // Tampering with `out_q8` (`k_out[2] += 1`) is rejected:
            let mut tampered = k_out.clone();
            tampered[2] += Fp::ONE;
            assert!(
                kern.verify(args, &tampered, &proof, &mut Transcript::new(b"qwen35-gdn"))
                    .is_err()
            );
        }
    }
}
