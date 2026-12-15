//! The `BinPcs` verifier as a `sem_vm` program (Lean `SemVmQueryPhase` + `SemVmTranscript`, on
//! the flipped Phase-F wire: `0x30` word duplex, coset domain, 48-byte addressed Merkle trees,
//! aligned 25-word `DuplexState` `Binding::InProof` handoff, and both `OpeningEncoding::Merged`
//! and `OpeningEncoding::CanopyPaths`).
//!
//! * All 51 KAT cases of `Dsig.Spine.BinPcsVerifyKatData` get the model's verdict (`Merged`).
//! * `c27` (3-stage `2^27` fresh) and `t13` (3-stage `2^27` `Binding::InProof` opening inside a
//!   `sem_vm` proof of `recursive_tree` depth 13) accept honest openings, refuse all 6 tamper
//!   classes, and resume cleanly from any aligned 25-word duplex state.
//! * `c18_canopy`, `c22_canopy`, and `t13_canopy` exercise `OpeningEncoding::CanopyPaths` with
//!   100% fixed activation counts, proving end-to-end (`prove_verify`) with per-check refusal teeth.

use super::tests::prove_verify;
use super::transcript_tests::{arena, kat, kat_case, queries, replay, sampled, tx_plan, Kat, TxPlan};
use super::*;
use dsig_binfield::merkle::{bin_hash_node, hash_leaf_ext, hash_leaf_gf64};
use dsig_binfield::pcs::{
    dual_x_frob_tables, dual_y_frob_tables, final_codeword, powers_alpha, OpenedFibers, OpeningEncoding,
    RingFrobCoeffs, Subspaces, TreeOpening,
};
use dsig_binfield::{BIN_DIGEST_BYTES, BinDigest, BinExt, BinPcsParams, BinPcsProof, GF2_64};

const KAT: &str = include_str!("../../../../dsig-v2/lean/Dsig/Spine/BinPcsVerifyKatData.lean");

/// `SemVmQueryPhase.encodeQpPlan`: header cell, `pow_bits`, encoding tag, bound flag, and per stage
/// `(k, h, canopy_depth, root_word_pos)`.
struct QpPlan {
    hdr: usize,
    pow_bits: usize,
    encoding: OpeningEncoding,
    is_bound: bool,
    stages: Vec<(usize, usize, usize, usize)>,
}

fn qp_plan(b: &[u8]) -> QpPlan {
    let w: Vec<usize> = b.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap()) as usize).collect();
    let encoding = match w[2] {
        0 => OpeningEncoding::Merged,
        1 => OpeningEncoding::CanopyPaths,
        x => panic!("unknown encoding tag {x}"),
    };
    let is_bound = w[3] != 0;
    let n = w[4];
    let stages = (0..n).map(|s| (w[5 + 4 * s], w[6 + 4 * s], w[7 + 4 * s], w[8 + 4 * s])).collect();
    QpPlan { hdr: w[0], pow_bits: w[1], encoding, is_bound, stages }
}

struct Shape {
    name: &'static str,
    bits: usize,
    target: BinTarget,
    encoding: OpeningEncoding,
    book: &'static [u8],
    tx: &'static [u8],
    qp: &'static [u8],
}

const C13: Shape = Shape {
    name: "c13",
    bits: 13,
    target: BinTarget::Classical128,
    encoding: OpeningEncoding::Merged,
    book: include_bytes!("../artifacts/sem_vm/vp_c13.sembook"),
    tx: include_bytes!("../artifacts/sem_vm/tx_c13.txplan"),
    qp: include_bytes!("../artifacts/sem_vm/vp_c13.qpplan"),
};
const C17: Shape = Shape {
    name: "c17",
    bits: 17,
    target: BinTarget::Classical128,
    encoding: OpeningEncoding::Merged,
    book: include_bytes!("../artifacts/sem_vm/vp_c17.sembook"),
    tx: include_bytes!("../artifacts/sem_vm/tx_c17.txplan"),
    qp: include_bytes!("../artifacts/sem_vm/vp_c17.qpplan"),
};
const C22: Shape = Shape {
    name: "c22",
    bits: 22,
    target: BinTarget::Classical128,
    encoding: OpeningEncoding::Merged,
    book: include_bytes!("../artifacts/sem_vm/vp_c22.sembook"),
    tx: include_bytes!("../artifacts/sem_vm/tx_c22.txplan"),
    qp: include_bytes!("../artifacts/sem_vm/vp_c22.qpplan"),
};
const C16: Shape = Shape {
    name: "c16",
    bits: 16,
    target: BinTarget::Classical128,
    encoding: OpeningEncoding::Merged,
    book: include_bytes!("../artifacts/sem_vm/vp_c16.sembook"),
    tx: include_bytes!("../artifacts/sem_vm/tx_c16.txplan"),
    qp: include_bytes!("../artifacts/sem_vm/vp_c16.qpplan"),
};
const OFF0: Shape = Shape {
    name: "offcode0",
    bits: 16,
    target: BinTarget::Classical128,
    encoding: OpeningEncoding::Merged,
    book: include_bytes!("../artifacts/sem_vm/vp_offcode0.sembook"),
    tx: include_bytes!("../artifacts/sem_vm/tx_offcode0.txplan"),
    qp: include_bytes!("../artifacts/sem_vm/vp_offcode0.qpplan"),
};
const OFF25: Shape = Shape {
    name: "offcode25",
    bits: 16,
    target: BinTarget::Classical128,
    encoding: OpeningEncoding::Merged,
    book: include_bytes!("../artifacts/sem_vm/vp_offcode25.sembook"),
    tx: include_bytes!("../artifacts/sem_vm/tx_offcode25.txplan"),
    qp: include_bytes!("../artifacts/sem_vm/vp_offcode25.qpplan"),
};
const Q13: Shape = Shape {
    name: "q13",
    bits: 13,
    target: BinTarget::Qrom128,
    encoding: OpeningEncoding::Merged,
    book: include_bytes!("../artifacts/sem_vm/vp_q13.sembook"),
    tx: include_bytes!("../artifacts/sem_vm/tx_q13.txplan"),
    qp: include_bytes!("../artifacts/sem_vm/vp_q13.qpplan"),
};
const Q17: Shape = Shape {
    name: "q17",
    bits: 17,
    target: BinTarget::Qrom128,
    encoding: OpeningEncoding::Merged,
    book: include_bytes!("../artifacts/sem_vm/vp_q17.sembook"),
    tx: include_bytes!("../artifacts/sem_vm/tx_q17.txplan"),
    qp: include_bytes!("../artifacts/sem_vm/vp_q17.qpplan"),
};
const Q18: Shape = Shape {
    name: "q18",
    bits: 18,
    target: BinTarget::Qrom128,
    encoding: OpeningEncoding::Merged,
    book: include_bytes!("../artifacts/sem_vm/vp_q18.sembook"),
    tx: include_bytes!("../artifacts/sem_vm/tx_q18.txplan"),
    qp: include_bytes!("../artifacts/sem_vm/vp_q18.qpplan"),
};
const C27: Shape = Shape {
    name: "c27",
    bits: 27,
    target: BinTarget::Classical128,
    encoding: OpeningEncoding::Merged,
    book: include_bytes!("../artifacts/sem_vm/vp_c27.sembook"),
    tx: include_bytes!("../artifacts/sem_vm/tx_c27.txplan"),
    qp: include_bytes!("../artifacts/sem_vm/vp_c27.qpplan"),
};
const T13: Shape = Shape {
    name: "t13",
    bits: 27,
    target: BinTarget::Classical128,
    encoding: OpeningEncoding::Merged,
    book: include_bytes!("../artifacts/sem_vm/vp_t13.sembook"),
    tx: include_bytes!("../artifacts/sem_vm/tx_t13.txplan"),
    qp: include_bytes!("../artifacts/sem_vm/vp_t13.qpplan"),
};
const C18_CANOPY: Shape = Shape {
    name: "c18_canopy",
    bits: 18,
    target: BinTarget::Classical128,
    encoding: OpeningEncoding::CanopyPaths,
    book: include_bytes!("../artifacts/sem_vm/vp_c18_canopy.sembook"),
    tx: include_bytes!("../artifacts/sem_vm/tx_c18_canopy.txplan"),
    qp: include_bytes!("../artifacts/sem_vm/vp_c18_canopy.qpplan"),
};
const C22_CANOPY: Shape = Shape {
    name: "c22_canopy",
    bits: 22,
    target: BinTarget::Classical128,
    encoding: OpeningEncoding::CanopyPaths,
    book: include_bytes!("../artifacts/sem_vm/vp_c22_canopy.sembook"),
    tx: include_bytes!("../artifacts/sem_vm/tx_c22_canopy.txplan"),
    qp: include_bytes!("../artifacts/sem_vm/vp_c22_canopy.qpplan"),
};
const T13_CANOPY: Shape = Shape {
    name: "t13_canopy",
    bits: 27,
    target: BinTarget::Classical128,
    encoding: OpeningEncoding::CanopyPaths,
    book: include_bytes!("../artifacts/sem_vm/vp_t13_canopy.sembook"),
    tx: include_bytes!("../artifacts/sem_vm/tx_t13_canopy.txplan"),
    qp: include_bytes!("../artifacts/sem_vm/vp_t13_canopy.qpplan"),
};

const SHAPES: [&Shape; 14] = [
    &C13, &C17, &C22, &C16, &OFF0, &OFF25, &Q13, &Q17, &Q18, &C27, &T13, &C18_CANOPY, &C22_CANOPY, &T13_CANOPY,
];

fn shape(name: &str) -> &'static Shape {
    SHAPES.into_iter().find(|s| s.name == name).unwrap()
}

fn params_of(sh: &Shape) -> BinPcsParams {
    BinPcsParams::for_target(sh.bits, sh.target).unwrap().with_encoding(sh.encoding)
}

/// An honest opening generated at run time: random table of `bit_vars` bits, `n_claims` claims,
/// opened on a fresh transcript under `encoding`.
fn generated_kat(name: &str, bit_vars: usize, target: BinTarget, encoding: OpeningEncoding, n_claims: usize, seed: u64) -> Kat {
    use dsig_field::rng::SplitMix64;
    let mut rng = SplitMix64::new(seed);
    let p = BinPcsParams::for_target(bit_vars, target).unwrap().with_encoding(encoding);
    let words: Vec<u64> = (0..1usize << p.word_vars).map(|_| rng.next_u64()).collect();
    let (comm, state) = dsig_binfield::pcs::commit(&p, &words);
    let claims: Vec<(Vec<BinExt>, BinExt)> = (0..n_claims)
        .map(|_| {
            let z: Vec<BinExt> = (0..bit_vars).map(|_| BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))).collect();
            let v = dsig_binfield::poly::mle_eval_bits(&words, &z);
            (z, v)
        })
        .collect();
    let proto = format!("binpcs-kat/{name}").into_bytes();
    let proof = dsig_binfield::pcs::open(&p, &state, &claims, &mut BinTranscript::new(&proto)).unwrap();
    dsig_binfield::pcs::verify(&p, &comm, &claims, &proof, &mut BinTranscript::new(&proto)).unwrap();
    kat_of(proto, &p, &comm.root, &claims, &proof, None)
}

fn kat_of(
    proto: Vec<u8>,
    p: &BinPcsParams,
    root: &BinDigest,
    claims: &[(Vec<BinExt>, BinExt)],
    proof: &BinPcsProof,
    bound_state: Option<[u64; 25]>,
) -> Kat {
    Kat {
        proto,
        desc: p.descriptor_words().into_iter().flat_map(u64::to_le_bytes).collect(),
        root: root.to_vec(),
        claims: claims.iter().map(|(z, v)| (z.iter().flat_map(|e| e.to_bytes()).collect(), v.to_bytes().to_vec())).collect(),
        proof: proof.to_bytes(),
        bound_state,
    }
}

/// The `sem_vm` proof of `recursive_tree` depth `depth`, and the `BinPcs` opening inside it under
/// `encoding` with its aligned 25-word `DuplexState` (`SemVmProgram::binpcs_opening_input_with_encoding`).
fn tree_opening(depth: usize, encoding: OpeningEncoding) -> (dsig_binfield::pcs::BoundStatement, Kat, BinTranscript) {
    if depth == 13 && encoding == OpeningEncoding::Merged {
        let prog = SemVmProgram::embedded_recursive_tree().unwrap();
        let (stmt, proof) = merged_tree_child();
        return checked_tree_opening(&prog, stmt, proof, encoding);
    }
    let (prog, e) = tree_run(depth);
    let proof = prog.prove_binpcs_with_encoding(&e, BinTarget::Classical128, encoding, [0x5a; 32]).unwrap();
    checked_tree_opening(&prog, &e.statement, &proof, encoding)
}

/// The merged opening KAT and the recursive composition test use exactly the same child.
/// Share only the statement and proof. Drop the execution, arena and prover tables.
fn merged_tree_child() -> &'static (SemVmStatement, SemVmBinPcsProof) {
    static CHILD: std::sync::OnceLock<(SemVmStatement, SemVmBinPcsProof)> = std::sync::OnceLock::new();
    CHILD.get_or_init(|| {
        let (child, e) = tree_run(13);
        let proof = child.prove_binpcs_with_encoding(&e, BinTarget::Classical128, OpeningEncoding::Merged, [0x5a; 32]).unwrap();
        (e.statement, proof)
    })
}

fn checked_tree_opening(
    prog: &SemVmProgram,
    stmt: &SemVmStatement,
    proof: &SemVmBinPcsProof,
    encoding: OpeningEncoding,
) -> (dsig_binfield::pcs::BoundStatement, Kat, BinTranscript) {
    let (bound, claims, state) = prog.binpcs_opening_bound_with_encoding(stmt, BinTarget::Classical128, encoding, proof).unwrap();
    let t = BinTranscript::from_aligned_state(state);
    let k = kat_of(Vec::new(), bound.params(), &proof.opening.commitment.root, &claims, &proof.opening.pcs, Some(state));
    dsig_binfield::pcs::verify_bound(&bound, &proof.opening.commitment, &claims, &proof.opening.pcs, &mut t.clone()).unwrap();
    (bound, k, t)
}

fn tree_run(depth: usize) -> (SemVmProgram, SemExecution) {
    tree_run_with_pre(depth, [1, 2, 3, 4])
}

/// [`tree_run`] with the statement's `pre_root` set to `pre`: the same trace shape (so the same
/// vp book applies to its opening) under a different statement and so a different opening.
fn tree_run_with_pre(depth: usize, pre: [u64; 4]) -> (SemVmProgram, SemExecution) {
    fn cons(a: &mut Vec<u64>, x: u64, y: u64) -> u64 {
        let p = (a.len() / 2) as u64;
        a.extend([x, y]);
        p
    }
    fn tree(a: &mut Vec<u64>, depth: usize, seed: u64) -> u64 {
        if depth == 0 {
            return cons(a, 0, seed);
        }
        let l = tree(a, depth - 1, seed.wrapping_mul(17).wrapping_add(3));
        let r = tree(a, depth - 1, seed.wrapping_mul(31).wrapping_add(11));
        let pair = cons(a, l, r);
        cons(a, 1, pair)
    }
    let prog = SemVmProgram::embedded_recursive_tree().unwrap();
    let mut arena = Vec::new();
    let root = tree(&mut arena, depth, 0x1234_5678_9ABC_DEF0);
    let e = prog.execute(0, root, 0, 1 << 40, pre, arena).unwrap();
    (prog, e)
}

/// [`tree_opening`] with one extra absorb before the claim batch (on both sides): moves the
/// aligned 25-word duplex state handed to `verify_bound` while remaining aligned (`t.align()`).
fn tree_opening_moved(depth: usize, encoding: OpeningEncoding) -> Kat {
    let (prog, e) = tree_run(depth);
    let target = BinTarget::Classical128;
    let tbl = prog.assemble_plain_table(&e, false).unwrap();
    let (layout, shape) = (tbl.layout, tbl.shape);
    let pcs_params = BinPcsParams::for_target(layout.committed_vars(), target).unwrap().with_encoding(encoding);
    let stmt_bytes = prog.statement_bytes(&e.statement, &shape);
    let mut t = BinTranscript::new(PROTOCOL_BINPCS);
    let mut sp = SlabProver::commit_with_params(layout.clone(), tbl.words, pcs_params.clone(), &stmt_bytes, &mut t).unwrap();
    let inner = prog.prove_transparent(&mut sp, &layout, &e.statement, &shape, &mut XofRng::from_seed([0x5a; 32]), &mut t).unwrap();
    t.absorb_header(b"moved", &[1, 2, 3, 4, 5]);
    let opening = sp.open(&mut t).unwrap();

    let mut t = BinTranscript::new(PROTOCOL_BINPCS);
    let mut sv = SlabVerifier::new_with_params(layout.clone(), &opening.commitment, pcs_params, &stmt_bytes, &mut t).unwrap();
    prog.verify_transparent(&mut sv, &layout, &e.statement, &shape, &inner, &mut t).unwrap();
    t.absorb_header(b"moved", &[1, 2, 3, 4, 5]);
    let claims = sv.opening_claims(&opening, &mut t).unwrap();
    assert!(t.is_aligned());
    dsig_binfield::pcs::verify_bound(sv.bound_statement(), &opening.commitment, &claims, &opening.pcs, &mut t.clone()).unwrap();
    kat_of(Vec::new(), sv.params(), &opening.commitment.root, &claims, &opening.pcs, Some(*t.state()))
}

#[test]
#[ignore]
fn tree_opening_probe() {
    let d: usize = std::env::var("TREE_DEPTH").map(|x| x.parse().unwrap()).unwrap_or(13);
    for enc in [OpeningEncoding::Merged, OpeningEncoding::CanopyPaths] {
        let (bound, k, _) = tree_opening(d, enc);
        let p = bound.params();
        println!("tree {d} ({enc:?}): bit_vars {} folds {:?} claims {} proof {} B",
            p.bit_vars, p.fold_schedule, k.claims.len(), k.proof.len());
    }
}

/// A 48-byte digest as six exact little-endian words.
fn dwords(d: &BinDigest) -> [u64; 6] {
    core::array::from_fn(|i| u64::from_le_bytes(d[8 * i..8 * i + 8].try_into().unwrap()))
}

fn ext_of(w: &[u64]) -> BinExt {
    BinExt(core::array::from_fn(|i| GF2_64(w[i])))
}

/// The addressed merged climb in the program's queue order.
fn queue_climb(tree: u64, h: usize, leaves: &[(u64, BinDigest)], sibs: &[BinDigest]) -> (Vec<(u64, BinDigest)>, bool) {
    let mut q: Vec<(u64, BinDigest)> = leaves.iter().map(|&(i, d)| ((1u64 << h) + i, d)).collect();
    let (mut hp, mut sp) = (0, 0);
    while hp < q.len() {
        let (n, d) = q[hp];
        let parent = n >> 1;
        let depth_from_root = (63 - parent.leading_zeros()) as usize;
        let level = (h - depth_from_root) as u32;
        let index = parent - (1u64 << depth_from_root);
        let node = if hp + 1 < q.len() && q[hp + 1].0 == n ^ 1 {
            hp += 2;
            bin_hash_node(tree, level, index, &d, &q[hp - 1].1)
        } else {
            let Some(s) = sibs.get(sp) else { break };
            sp += 1;
            hp += 1;
            if n % 2 == 0 { bin_hash_node(tree, level, index, &d, s) } else { bin_hash_node(tree, level, index, s, &d) }
        };
        q.push((parent, node));
        if parent == 1 {
            return (q, sp == sibs.len());
        }
    }
    (q, false)
}

/// Build the `2^(c + 1)`-slot addressed canopy heap (`heap[2^c + i] = canopy[i]`, `heap[1] = root`,
/// `heap[node] = bin_hash_node(tree, h - depth, idx, heap[2*node], heap[2*node+1])`).
fn build_canopy_heap(tree: u64, h: usize, c: usize, canopy: &[BinDigest]) -> Vec<[u64; 6]> {
    let mut heap = vec![[0u8; BIN_DIGEST_BYTES]; 1usize << (c + 1)];
    let base = 1usize << c;
    let take = canopy.len().min(base);
    heap[base..base + take].copy_from_slice(&canopy[..take]);
    for d in (0..c).rev() {
        let lvl = (h - d) as u32;
        let start = 1usize << d;
        for idx in 0..start {
            let node = start + idx;
            heap[node] = bin_hash_node(tree, lvl, idx as u64, &heap[2 * node], &heap[2 * node + 1]);
        }
    }
    heap.iter().map(dwords).collect()
}

/// One stage's advice (covers both `Merged` and `CanopyPaths`).
#[derive(Clone)]
struct StageAdvice {
    nbase: u64,
    next: u64,
    nsib: u64,
    ncan: u64,
    syms: Vec<u64>,
    sibs: Vec<[u64; 6]>,
    queue: Vec<(u64, [u64; 6])>,
    canopy_heap: Vec<[u64; 6]>,
    list: Vec<u64>,
    folds: Vec<[u64; 5]>,
}

#[derive(Clone)]
struct Advice {
    stages: Vec<StageAdvice>,
    fcw: Vec<[u64; 5]>,
    field: Vec<[u64; 5]>,
    stmt: [u64; 4],
    sponge: Option<[u64; 25]>,
    bound_root: Option<[u64; 6]>,
    bound_claims: Vec<u64>,
}

fn stmt_cell(qp: &QpPlan) -> usize {
    (qp.hdr + 4 * qp.stages.len() + 2) / 2 * 2
}

fn sp_cell(qp: &QpPlan) -> usize {
    stmt_cell(qp) + 2
}

fn bound_root_cell(qp: &QpPlan) -> usize {
    sp_cell(qp) + 13
}

fn bound_claims_cell(qp: &QpPlan) -> usize {
    bound_root_cell(qp) + 3
}

/// `SemVmQueryPhase.stmtDigest`: TurboSHAKE256 (domain `0x2E`, 32 bytes) of the 32-byte
/// `paramsDigest` (`0x2D` hash of `k.desc`), the aligned 25-word starting state (for `.bound`
/// openings), the 48-byte (6-word) root with no zero padding, and each claim's `(z, v)` bytes.
fn stmt_digest(k: &Kat) -> [u64; 4] {
    let mut pd = [0u8; 32];
    dsig_field::keccak::turboshake256(&k.desc, DOMAIN_BINPCS_PARAMS, &mut pd);
    let mut m: Vec<u8> = pd.to_vec();
    if let Some(st) = k.bound_state {
        m.extend(st.iter().flat_map(|w| w.to_le_bytes()));
    }
    m.extend_from_slice(&k.root);
    for (z, v) in &k.claims {
        m.extend_from_slice(z);
        m.extend_from_slice(v);
    }
    let mut out = [0u8; 32];
    dsig_field::keccak::turboshake256(&m, dsig_field::keccak::DOMAIN_SEM_STATEMENT, &mut out);
    core::array::from_fn(|i| u64::from_le_bytes(out[8 * i..8 * i + 8].try_into().unwrap()))
}

fn encodable(pf: &BinPcsProof, p: &BinPcsParams, k: &Kat, n_claims: usize) -> bool {
    k.claims.len() == n_claims
        && k.claims.iter().all(|(z, _)| z.len() == 40 * p.bit_vars)
        && pf.lane_evals.len() == n_claims
        && pf.sumcheck.len() == p.word_vars
        && pf.fold_terms.len() == p.total_folds()
        && pf.inner_roots.len() + 1 == p.fold_schedule.len()
        && pf.final_coeffs.len() == (1 << p.final_vars) + 1
        && pf.openings.len() == p.fold_schedule.len()
        && match p.encoding {
            OpeningEncoding::Merged => pf.canopies.is_empty(),
            OpeningEncoding::CanopyPaths => pf.canopies.len() == p.fold_schedule.len(),
        }
}

fn fold_challenges(native: &[Vec<u64>], p: &BinPcsParams) -> Vec<(BinExt, BinExt)> {
    (0..p.total_folds()).map(|i| (ext_of(&native[2 + 2 * i]), ext_of(&native[3 + 2 * i]))).collect()
}

/// Per stage, the folds of its fibers for `OpeningEncoding::Merged`.
fn stage_folds_merged(p: &BinPcsParams, pf: &BinPcsProof, qs: &[u64], fc: &[(BinExt, BinExt)]) -> Option<Vec<Vec<BinExt>>> {
    let d0 = p.word_vars + p.log_inv_rate;
    let subs = Subspaces::coset(d0, p.word_vars + 1);
    let of = OpenedFibers::rebuild(p, pf, qs.iter().map(|&q| q as usize).collect(), fc, &subs).ok()?;
    let mut out = Vec::new();
    for s in 0..of.stages.len() {
        if s + 1 < of.stages.len() {
            let k = p.fold_schedule[s + 1];
            let nx = &of.stages[s + 1];
            out.push(of.stages[s].queries.iter().map(|&q| {
                let j = nx.queries.iter().position(|&x| x == q >> k).unwrap();
                nx.fibers[(j << k) + (q & ((1 << k) - 1))]
            }).collect());
        } else {
            out.push(of.last_folds.iter().map(|&(_, f)| f).collect());
        }
    }
    Some(out)
}

/// Per stage, the folds of all `nq` drawn queries for `OpeningEncoding::CanopyPaths`.
fn stage_folds_canopy(p: &BinPcsParams, pf: &BinPcsProof, drawn: &[u64], fc: &[(BinExt, BinExt)]) -> Option<Vec<Vec<BinExt>>> {
    let d0 = p.word_vars + p.log_inv_rate;
    let subs = Subspaces::coset(d0, p.word_vars + 1);
    let n_stages = p.fold_schedule.len();
    let n = drawn.len();
    let mut out = vec![Vec::with_capacity(n); n_stages];
    for (j, &q) in drawn.iter().enumerate() {
        let mut one = Vec::with_capacity(n_stages);
        for (s, &k) in p.fold_schedule.iter().enumerate() {
            let op = &pf.openings[s];
            let len = if s == 0 { 1usize << k } else { (1usize << k) - 1 };
            if s == 0 {
                let slice = op.base_fibers.get(j * len..(j + 1) * len)?;
                one.push(TreeOpening { base_fibers: slice.to_vec(), ext_fibers: Vec::new(), siblings: Vec::new() });
            } else {
                let slice = op.ext_fibers.get(j * len..(j + 1) * len)?;
                one.push(TreeOpening { base_fibers: Vec::new(), ext_fibers: slice.to_vec(), siblings: Vec::new() });
            }
        }
        let of = OpenedFibers::rebuild_openings(p, &one, vec![q as usize], fc, &subs).ok()?;
        for s in 0..n_stages {
            if s + 1 < n_stages {
                let k_next = p.fold_schedule[s + 1];
                let q_s = of.stages[s].queries[0];
                let off = q_s & ((1 << k_next) - 1);
                out[s].push(of.stages[s + 1].fibers[off]);
            } else {
                out[s].push(of.last_folds[0].1);
            }
        }
    }
    Some(out)
}

fn ext_words(f: &BinExt) -> [u64; 5] {
    core::array::from_fn(|i| f.0[i].0)
}

fn bytes_to_words(b: &[u8]) -> Vec<u64> {
    assert_eq!(b.len() % 8, 0);
    b.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect()
}

/// Build honest prover advice for either `OpeningEncoding::Merged` or `OpeningEncoding::CanopyPaths`.
fn advice(
    qp: &QpPlan,
    pf: &BinPcsProof,
    qs_sorted: &[u64],
    folds: &[Vec<BinExt>],
    fcw: &[BinExt],
    field: Vec<[u64; 5]>,
    k: &Kat,
) -> Advice {
    let mut stages = Vec::new();
    let fw = |f: &BinExt| -> [u64; 5] { core::array::from_fn(|i| f.0[i].0) };
    match qp.encoding {
        OpeningEncoding::Merged => {
            let mut prev: Vec<u64> = qs_sorted.to_vec();
            for (s, &(kf, h, _, _)) in qp.stages.iter().enumerate() {
                let op = &pf.openings[s];
                let w = 1usize << kf;
                let (syms, list, leaves): (Vec<u64>, Vec<u64>, Vec<(u64, BinDigest)>) = if s == 0 {
                    let base: Vec<u64> = op.base_fibers.iter().map(|x| x.0).collect();
                    let leaves = qs_sorted
                        .iter()
                        .enumerate()
                        .map(|(j, &q)| {
                            let f: Vec<GF2_64> = (0..w).map(|t| GF2_64(base.get(j * w + t).copied().unwrap_or(0))).collect();
                            (q, hash_leaf_gf64(0, q, &f))
                        })
                        .collect();
                    (base, Vec::new(), leaves)
                } else {
                    let mut nq: Vec<u64> = prev.iter().map(|&x| x >> kf).collect();
                    nq.dedup();
                    let (mut pp, mut ep) = (0, 0);
                    let leaves = nq
                        .iter()
                        .map(|&q| {
                            let f: Vec<BinExt> = (0..w as u64)
                                .map(|t| {
                                    if pp < prev.len() && prev[pp] == (q << kf) + t {
                                        pp += 1;
                                        folds[s - 1].get(pp - 1).copied().unwrap_or(BinExt::ZERO)
                                    } else {
                                        ep += 1;
                                        op.ext_fibers.get(ep - 1).copied().unwrap_or(BinExt::ZERO)
                                    }
                                })
                                .collect();
                            (q, hash_leaf_ext(s as u64, q, &f))
                        })
                        .collect();
                    (op.ext_fibers.iter().flat_map(|e| e.0.map(|x| x.0)).collect(), nq, leaves)
                };
                let (queue, _) = queue_climb(s as u64, h, &leaves, &op.siblings);
                if s > 0 {
                    prev = list.clone();
                }
                stages.push(StageAdvice {
                    nbase: op.base_fibers.len() as u64,
                    next: op.ext_fibers.len() as u64,
                    nsib: op.siblings.len() as u64,
                    ncan: 0,
                    syms,
                    sibs: op.siblings.iter().map(dwords).collect(),
                    queue: queue.iter().map(|(n, d)| (*n, dwords(d))).collect(),
                    canopy_heap: Vec::new(),
                    list,
                    folds: folds[s].iter().map(fw).collect(),
                });
            }
        }
        OpeningEncoding::CanopyPaths => {
            for (s, &(_, h, c, _)) in qp.stages.iter().enumerate() {
                let op = &pf.openings[s];
                let can = &pf.canopies[s];
                let syms = if s == 0 {
                    op.base_fibers.iter().map(|x| x.0).collect()
                } else {
                    op.ext_fibers.iter().flat_map(|e| e.0.map(|x| x.0)).collect()
                };
                stages.push(StageAdvice {
                    nbase: op.base_fibers.len() as u64,
                    next: op.ext_fibers.len() as u64,
                    nsib: op.siblings.len() as u64,
                    ncan: can.len() as u64,
                    syms,
                    sibs: op.siblings.iter().map(dwords).collect(),
                    queue: Vec::new(),
                    canopy_heap: build_canopy_heap(s as u64, h, c, can),
                    list: Vec::new(),
                    folds: folds[s].iter().map(fw).collect(),
                });
            }
        }
    }
    let (bound_root, bound_claims) = if qp.is_bound {
        let root: BinDigest = k.root.clone().try_into().unwrap();
        let mut cw = Vec::new();
        for (z, v) in &k.claims {
            cw.extend(bytes_to_words(z));
            cw.extend(bytes_to_words(v));
        }
        (Some(dwords(&root)), cw)
    } else {
        (None, Vec::new())
    };
    Advice {
        stages,
        fcw: fcw.iter().map(ext_words).collect(),
        field,
        stmt: stmt_digest(k),
        sponge: k.bound_state,
        bound_root,
        bound_claims,
    }
}

/// Lay out the full arena: transcript arena, header cells, statement cell, bound inputs (when
/// `.bound`), per-stage opening arrays, and final codeword + field advice.
fn lay_out(mut a: Vec<u64>, qp: &QpPlan, adv: &Advice) -> Vec<u64> {
    let n = qp.stages.len();
    assert_eq!(a.len(), 2 * qp.hdr, "the header follows the transcript's arena");
    let dc = stmt_cell(qp);
    a.resize(2 * (dc + 2), 0);
    a[2 * dc..2 * dc + 4].copy_from_slice(&adv.stmt);
    if qp.is_bound {
        let sc = sp_cell(qp);
        a.resize(2 * (sc + 13), 0);
        a[2 * sc..2 * sc + 25].copy_from_slice(&adv.sponge.expect("bound sponge"));
        let rc = bound_root_cell(qp);
        a.resize(2 * (rc + 3), 0);
        a[2 * rc..2 * rc + 6].copy_from_slice(&adv.bound_root.expect("bound root"));
        let cc = bound_claims_cell(qp);
        let ccells = adv.bound_claims.len().div_ceil(2);
        a.resize(2 * (cc + ccells), 0);
        a[2 * cc..2 * cc + adv.bound_claims.len()].copy_from_slice(&adv.bound_claims);
    }
    let alloc = |a: &mut Vec<u64>, ws: &[u64]| -> u64 {
        let c = a.len() / 2;
        a.extend_from_slice(ws);
        if a.len() % 2 == 1 {
            a.push(0);
        }
        c as u64
    };
    for (s, st) in adv.stages.iter().enumerate() {
        let p_sym = alloc(&mut a, &st.syms);
        let p_sib = alloc(&mut a, &st.sibs.iter().flat_map(|d| d.iter().copied()).collect::<Vec<_>>());
        let p_f = alloc(&mut a, &st.folds.iter().flat_map(|f| f.iter().copied().chain([0])).collect::<Vec<_>>());
        let h = 2 * (qp.hdr + 4 * s);
        match qp.encoding {
            OpeningEncoding::Merged => {
                let p_q = alloc(
                    &mut a,
                    &st.queue.iter().flat_map(|(n, d)| [*n].into_iter().chain(d.iter().copied()).chain([0])).collect::<Vec<_>>(),
                );
                let p_l = if st.list.is_empty() { 0 } else { alloc(&mut a, &st.list.iter().flat_map(|&q| [q, 0]).collect::<Vec<_>>()) };
                a[h..h + 8].copy_from_slice(&[st.nbase, st.next, st.nsib, p_sib, p_sym, p_q, p_l, p_f]);
            }
            OpeningEncoding::CanopyPaths => {
                let p_can = alloc(&mut a, &st.canopy_heap.iter().flat_map(|d| d.iter().copied()).collect::<Vec<_>>());
                a[h..h + 8].copy_from_slice(&[st.nbase, st.next, st.nsib, p_sib, p_sym, p_can, st.ncan, p_f]);
            }
        }
    }
    let p_fc = alloc(&mut a, &adv.fcw.iter().chain(&adv.field).flat_map(|f| f.iter().copied().chain([0])).collect::<Vec<_>>());
    a[2 * (qp.hdr + 4 * n)] = 0;
    a[2 * (qp.hdr + 4 * n) + 1] = p_fc;
    a.resize(a.len() + 64, 0);
    a
}

fn bitrev(x: usize, bits: usize) -> usize {
    (0..bits).fold(0, |acc, i| if (x >> i) & 1 == 1 { acc | 1 << (bits - 1 - i) } else { acc })
}

fn fc_mid(p: &BinPcsParams, fin: &[BinExt], subs: &Subspaces) -> Vec<BinExt> {
    let vars = p.final_vars + 1;
    let df = p.final_vars + p.log_inv_rate;
    let r = df - vars;
    let (a, b) = (vars / 2, vars - vars / 2);
    let n = 1usize << df;
    let mut cur: Vec<BinExt> = (0..n).map(|i| fin.get(bitrev(i >> r, vars)).copied().unwrap_or(BinExt::ZERO)).collect();
    for li in 0..a {
        let s = vars - 1 - li;
        let step = p.total_folds() + s;
        let half = 1usize << (df - s - 1);
        let mut nxt = cur.clone();
        for (i, x) in nxt.iter_mut().enumerate() {
            let (base, pp) = (i / (2 * half) * (2 * half), i % (2 * half));
            let j = pp / 2;
            let o = cur[base + half + j];
            let lo = cur[base + j] ^ (o * BinExt::from_gf64(subs.twiddle(step, j)));
            *x = if pp % 2 == 0 { lo } else { lo ^ o };
        }
        cur = nxt;
    }
    let mut out = vec![BinExt::ZERO; n];
    for (arr, &v) in cur.iter().enumerate() {
        let (tpp, beta, g) = (arr & ((1 << a) - 1), (arr >> a) & ((1 << r) - 1), arr >> (a + r));
        out[(((beta << a) + tpp) << b) | bitrev(g, b)] = v;
    }
    out
}

fn field_advice(p: &BinPcsParams, pf: &BinPcsProof, k: &Kat, native: &[Vec<u64>], subs: &Subspaces) -> Vec<[u64; 5]> {
    let ext40 = |b: &[u8]| BinExt::from_bytes(b.try_into().unwrap());
    let tf = p.total_folds();
    let eta = ext_of(&native[0]);
    let alpha = ext_of(&native[1]);
    let rp: Vec<BinExt> = (0..p.word_vars)
        .map(|t| if t < tf { ext_of(&native[2 + 2 * t]) } else { ext_of(&native[2 + 2 * tf + (t - tf)]) })
        .collect();
    let mut out: Vec<BinExt> = fc_mid(p, &pf.final_coeffs, subs);
    let mut c = [BinExt::ZERO; 64];
    let mut ep = BinExt::ONE;
    for lanes in &pf.lane_evals {
        for u in 0..64 {
            c[u] ^= ep * lanes[u];
        }
        out.extend_from_slice(&c);
        ep *= eta;
    }
    let pows = powers_alpha(alpha);
    let dx = dual_x_frob_tables();
    let s_tab: Vec<BinExt> = (0..64)
        .map(|a| (0..64).fold(BinExt::ZERO, |acc, u| acc ^ (pows[u] * BinExt::from_gf64(dx[a][u]))))
        .collect();
    let dy = dual_y_frob_tables();
    let t_tab: Vec<BinExt> = (0..5)
        .map(|b| {
            let mut acc = BinExt::ZERO;
            for v in 0..5 {
                let mut cur = pows[64 * v];
                for d in 0..5 {
                    if (dy[b][v] >> d) & 1 == 1 {
                        acc ^= cur;
                    }
                    cur = cur.mul_y();
                }
            }
            acc
        })
        .collect();
    out.extend_from_slice(&s_tab);
    out.extend((0..12).map(|j| t_tab[j % 5]));
    let fc = RingFrobCoeffs::new(&pows);
    let mut ep = BinExt::ONE;
    for (z, _) in &k.claims {
        let zs: Vec<BinExt> = z.chunks_exact(40).map(ext40).collect();
        out.push(fc.eval(&rp, &zs[6..], ep));
        ep *= eta;
    }
    let mut sig = BinExt::ZERO;
    let mut ap = BinExt::ONE;
    for kk in 0..320 {
        let row = (0..64).fold(0u64, |w, u| w | (((c[u].0[kk / 64].0 >> (kk % 64)) & 1) << u));
        sig ^= ap * BinExt::from_gf64(GF2_64(row));
        ap *= alpha;
    }
    out.push(sig);
    let mut v: Vec<BinExt> = pf.final_coeffs[..1 << p.final_vars].to_vec();
    for t in 0..p.final_vars {
        v = (0..v.len() / 2).map(|j| v[2 * j] ^ (rp[tf + t] * v[2 * j + 1])).collect();
    }
    out.push(v[0]);
    out.iter().map(ext_words).collect()
}

fn field_lanes(p: &BinPcsParams, k_claims: usize) -> [usize; 8] {
    let vars = p.final_vars + 1;
    let r = p.log_inv_rate - 1;
    let (a, b) = (vars / 2, vars - vars / 2);
    [1 << (r + b), 1 << (r + a), k_claims, 40 * k_claims, 1, 5, 1 << (p.final_vars - p.final_vars.min(4)), 1]
}

/// Expected fixed activation counts for `OpeningEncoding::CanopyPaths` (independent of sampled
/// queries!).
fn canopy_expected_activations(plan: &TxPlan, qp: &QpPlan, p: &BinPcsParams, k_claims: usize) -> Vec<usize> {
    let mut want = vec![1, plan.lanes];
    for &(_, h, c, _) in &qp.stages {
        want.push(plan.nq);
        if c > 0 {
            want.push((1usize << c) - 1);
        }
        if h > c {
            want.push(plan.nq * (h - c));
        }
    }
    want.extend(field_lanes(p, k_claims));
    want
}

struct Run {
    prog: SemVmProgram,
    plan: TxPlan,
    qp: QpPlan,
    tx_arena: Vec<u64>,
    adv: Advice,
}

fn the_case(sh: &Shape, k: &Kat, honest_folds: Option<&[Vec<BinExt>]>) -> Option<(Run, BinPcsProof, Vec<u64>)> {
    let p = params_of(sh);
    let pf = BinPcsProof::from_bytes(&k.proof)?;
    let plan: TxPlan = tx_plan(sh.tx);
    let n_claims = reference(sh).claims.len();
    if !encodable(&pf, &p, k, n_claims) {
        return None;
    }
    let qp = qp_plan(sh.qp);
    assert_eq!(qp.pow_bits, p.pow_bits as usize);
    assert_eq!(qp.encoding, p.encoding);
    assert_eq!(plan.is_bound, qp.is_bound);
    let (rep, native) = replay(k, &p);
    let drawn = sampled(&native, &plan);
    let qs = queries(&drawn);
    let fc = fold_challenges(&native, &p);
    let folds = match p.encoding {
        OpeningEncoding::Merged => stage_folds_merged(&p, &pf, &qs.s, &fc),
        OpeningEncoding::CanopyPaths => stage_folds_canopy(&p, &pf, &drawn, &fc),
    }
    .or_else(|| honest_folds.map(<[_]>::to_vec))
    .expect("folds");
    let subs = Subspaces::coset(p.word_vars + p.log_inv_rate, p.word_vars + 1);
    let fcw = if pf.final_coeffs.len() == (1 << p.final_vars) + 1 { final_codeword(&p, &pf.final_coeffs, &subs) } else { Vec::new() };
    let field = field_advice(&p, &pf, k, &native, &subs);
    let adv = advice(&qp, &pf, &qs.s, &folds, &fcw, field, k);
    let prog = SemVmProgram::from_lean_book_bytes(sh.book).unwrap();
    let tx_arena = arena(&rep, &plan, &qs);
    Some((Run { prog, plan, qp, tx_arena, adv }, pf, qs.s))
}

fn reference(sh: &Shape) -> Kat {
    static C27: std::sync::OnceLock<Kat> = std::sync::OnceLock::new();
    static C18C: std::sync::OnceLock<Kat> = std::sync::OnceLock::new();
    static C22C: std::sync::OnceLock<Kat> = std::sync::OnceLock::new();

    match sh.name {
        "offcode0" => kat_case(sh.name, "hit"),
        "offcode25" => kat_case(sh.name, "missed"),
        "c27" => C27.get_or_init(|| generated_kat("c27", 27, BinTarget::Classical128, OpeningEncoding::Merged, 1, 27)).clone(),
        "t13" => t13_merged().0.clone(),
        "c18_canopy" => C18C.get_or_init(|| generated_kat("c18_canopy", 18, BinTarget::Classical128, OpeningEncoding::CanopyPaths, 1, 18)).clone(),
        "c22_canopy" => C22C.get_or_init(|| generated_kat("c22_canopy", 22, BinTarget::Classical128, OpeningEncoding::CanopyPaths, 2, 22)).clone(),
        "t13_canopy" => t13_canopy().0.clone(),
        n => kat(n),
    }
}

fn t13_merged() -> &'static (Kat, BinTranscript, dsig_binfield::pcs::BoundStatement) {
    static T13: std::sync::OnceLock<(Kat, BinTranscript, dsig_binfield::pcs::BoundStatement)> = std::sync::OnceLock::new();
    T13.get_or_init(|| {
        let (bound, k, t) = tree_opening(13, OpeningEncoding::Merged);
        (k, t, bound)
    })
}

fn t13_canopy() -> &'static (Kat, BinTranscript, dsig_binfield::pcs::BoundStatement) {
    static T13C: std::sync::OnceLock<(Kat, BinTranscript, dsig_binfield::pcs::BoundStatement)> = std::sync::OnceLock::new();
    T13C.get_or_init(|| {
        let (bound, k, t) = tree_opening(13, OpeningEncoding::CanopyPaths);
        (k, t, bound)
    })
}

fn honest(sh: &Shape) -> (Run, BinPcsProof, Vec<u64>) {
    the_case(sh, &reference(sh), None).unwrap()
}

fn exec(prog: &SemVmProgram, a: Vec<u64>) -> SemExecution {
    prog.execute(0, 0, 0, 1 << 30, [0; 4], a).unwrap()
}

fn verdict(case: &str) -> &'static str {
    let key = format!("\"case {case} ");
    let l = KAT.lines().find(|l| l.trim_start().starts_with(&key)).unwrap();
    l.trim().trim_end_matches(',').trim_matches('"').rsplit(' ').next().unwrap()
}

#[test]
fn query_phase_accepts_the_honest_openings() {
    for sh in [&C13, &C17, &C22, &C16, &OFF25, &Q13, &Q17, &Q18] {
        let (r, pf, qs) = honest(sh);
        let e = exec(&r.prog, lay_out(r.tx_arena.clone(), &r.qp, &r.adv));
        assert_eq!(e.statement.outcome, SemOutcome::Ok, "{}", sh.name);
        let mut want = Vec::new();
        for (s, st) in r.adv.stages.iter().enumerate() {
            let leaves = if s == 0 { qs.len() } else { st.list.len() };
            want.push(leaves);
            want.push(st.queue.len() - leaves);
            assert_eq!(st.nsib as usize, pf.openings[s].siblings.len());
        }
        want.extend(field_lanes(&params_of(sh), pf.lane_evals.len()));
        assert_eq!(e.statement.settled_root, r.adv.stmt, "{}: the statement is the root and the claims", sh.name);
        assert_eq!(e.activation_counts[3..], want[..], "{}", sh.name);
        println!("{}: leaf / climb lanes per stage {:?}", sh.name, want);
    }
}

#[test]
fn query_phase_refuses_the_tampered_openings() {
    let reached = [
        "c13/base_fiber", "c13/sibling_extra", "c13/sibling", "c13/sibling_missing", "c13/base_pop", "c13/base_ext",
        "c13/nonce_nonzero", "c17/ext_fiber", "c17/ext_pop", "c17/ext_push", "c17/inner_base", "c17/sibling1",
        "c22/ext_fiber",
    ];
    for case in reached {
        let (name, tag) = case.split_once('/').unwrap();
        let sh = shape(name);
        assert!(["merkle:0", "merkle:1", "shape"].contains(&verdict(case)), "{case}");
        let honest_folds = {
            let (r, _, _) = honest(sh);
            r.adv.stages.iter().map(|s| s.folds.iter().map(|f| ext_of(f)).collect()).collect::<Vec<Vec<BinExt>>>()
        };
        let (r, _, _) = the_case(sh, &kat_case(name, tag), Some(&honest_folds)).expect("encodable");
        let e = exec(&r.prog, lay_out(r.tx_arena, &r.qp, &r.adv));
        assert_eq!(e.statement.outcome, SemOutcome::Trap, "{case} ({}) traps", verdict(case));
    }
    for tag in ["lanes_short", "fold_terms_short", "final_short", "openings_short"] {
        assert_eq!(verdict(&format!("c13/{tag}")), "shape");
        assert!(the_case(&C13, &kat_case("c13", tag), None).is_none(), "{tag}: no advice of the row's layout");
    }
    assert_eq!(verdict("c13/params_queries"), "shape");
    let (h, _, _) = honest(&C13);
    let hf: Vec<Vec<BinExt>> = h.adv.stages.iter().map(|s| s.folds.iter().map(|f| ext_of(f)).collect()).collect();
    let (r, _, _) = the_case(&C13, &kat_case("c13", "params_queries"), Some(&hf)).unwrap();
    assert_eq!(exec(&r.prog, lay_out(r.tx_arena, &r.qp, &r.adv)).statement.outcome, SemOutcome::Trap, "a descriptor not the row's");
}

/// Build an otherwise-valid `c13` opening with `pow_nonce = 1` (at `pow_bits = 0`): every
/// transcript, field, leaf, Merkle, and codeword check is honest, so ONLY `ck.nonce` refuses it.
fn c13_with_nonzero_nonce() -> Kat {
    use dsig_field::rng::SplitMix64;
    let mut rng = SplitMix64::new(0xC13_0001);
    let p = BinPcsParams::for_target(13, BinTarget::Classical128).unwrap();
    assert_eq!(p.pow_bits, 0);
    assert_eq!(p.fold_schedule.len(), 1);
    let words: Vec<u64> = (0..1usize << p.word_vars).map(|_| rng.next_u64()).collect();
    let (comm, state) = dsig_binfield::pcs::commit(&p, &words);
    let z: Vec<BinExt> = (0..13).map(|_| BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))).collect();
    let v = dsig_binfield::poly::mle_eval_bits(&words, &z);
    let claims = vec![(z, v)];
    let proto = b"binpcs-kat/c13".to_vec();
    let mut proof = dsig_binfield::pcs::open(&p, &state, &claims, &mut BinTranscript::new(&proto)).unwrap();
    proof.pow_nonce = 1;
    let mut k = kat_of(proto.clone(), &p, &comm.root, &claims, &proof, None);
    let (_, native) = replay(&k, &p);
    let plan = tx_plan(C13.tx);
    let qs = queries(&sampled(&native, &plan));
    let f0 = 1usize << p.fold_schedule[0];
    // Recompute the 256-symbol stage-0 codeword and Merkle tree for `words` (`c13` is 128 words).
    let mut coeffs: Vec<GF2_64> = words.iter().map(|&w| GF2_64(w)).collect();
    let mut half = 1usize;
    while half < coeffs.len() {
        for blk in coeffs.chunks_exact_mut(half << 1) {
            let (lo, hi) = blk.split_at_mut(half);
            for (a, b) in lo.iter().zip(hi.iter_mut()) {
                *b ^= *a;
            }
        }
        half <<= 1;
    }
    let d0 = p.word_vars + p.log_inv_rate;
    let subs = p.subspaces(p.word_vars);
    let rep = 1usize << (d0 - p.word_vars);
    let mut code0 = vec![GF2_64::ZERO; 1 << d0];
    for blk in 0..(1usize << p.word_vars) {
        code0[blk * rep..(blk + 1) * rep].fill(coeffs[bitrev(blk, p.word_vars)]);
    }
    let mut next = vec![GF2_64::ZERO; 1 << d0];
    for s_local in (0..p.word_vars).rev() {
        let half = 1usize << (d0 - s_local - 1);
        let block = half << 1;
        for b in 0..(1 << s_local) {
            let base = b * block;
            for j in 0..half {
                let o = code0[base + half + j];
                let lo = code0[base + j] ^ (o * subs.twiddle(s_local, j));
                next[base + 2 * j] = lo;
                next[base + 2 * j + 1] = lo ^ o;
            }
        }
        core::mem::swap(&mut code0, &mut next);
    }
    let tree0 = dsig_binfield::merkle::tree_of_gf64_fibers(0, &code0, f0);
    assert_eq!(tree0.root(), comm.root, "recomputed stage-0 tree matches pcs::commit");
    let mut base_fibers = Vec::with_capacity(qs.s.len() * f0);
    let qs_usize: Vec<usize> = qs.s.iter().map(|&q| q as usize).collect();
    for &q in &qs_usize {
        base_fibers.extend_from_slice(&code0[q * f0..(q + 1) * f0]);
    }
    proof.openings[0] = TreeOpening { base_fibers, ext_fibers: Vec::new(), siblings: tree0.open(&qs_usize) };
    assert_eq!(
        dsig_binfield::pcs::verify(&p, &comm, &claims, &proof, &mut BinTranscript::new(&proto)),
        Err(dsig_binfield::pcs::BinPcsError::Shape)
    );
    k.proof = proof.to_bytes();
    k
}

#[test]
fn query_phase_run_proves_and_each_check_refuses_its_forgery() {
    let (r, pf, qs) = honest(&C13);
    let a0 = lay_out(r.tx_arena.clone(), &r.qp, &r.adv);
    let e = exec(&r.prog, a0.clone());
    assert_eq!(e.statement.outcome, SemOutcome::Ok);
    prove_verify(&r.prog, &e, "").unwrap();
    let k = 1usize << r.qp.stages[0].0;
    let h = r.qp.stages[0].1;
    let mut forgeries: Vec<(&str, Vec<u64>, &[u8])> = Vec::new();
    // 1. Base word changed, queue still honest.
    let mut adv = r.adv.clone();
    adv.stages[0].syms[3 * k] ^= 1;
    forgeries.push(("leaf", lay_out(r.tx_arena.clone(), &r.qp, &adv), include_bytes!("../artifacts/sem_vm/vp_c13_noleaf.sembook")));
    // 2. First sibling changed, queue still honest.
    let mut adv = r.adv.clone();
    adv.stages[0].sibs[0][2] ^= 1 << 9;
    forgeries.push(("climb", lay_out(r.tx_arena.clone(), &r.qp, &adv), include_bytes!("../artifacts/sem_vm/vp_c13_noclimb.sembook")));
    // 3. Base count one short.
    let mut adv = r.adv.clone();
    adv.stages[0].nbase -= 1;
    forgeries.push(("count", lay_out(r.tx_arena.clone(), &r.qp, &adv), include_bytes!("../artifacts/sem_vm/vp_c13_nocount.sembook")));
    // 4. One sibling more than the climb uses.
    let mut adv = r.adv.clone();
    adv.stages[0].sibs.push([5; 6]);
    adv.stages[0].nsib += 1;
    forgeries.push(("sib", lay_out(r.tx_arena.clone(), &r.qp, &adv), include_bytes!("../artifacts/sem_vm/vp_c13_nosib.sembook")));
    // 5. Nonzero nonce at a row without grinding (all Merkle/field checks consistent with nonce = 1).
    let (rn, _, _) = the_case(&C13, &c13_with_nonzero_nonce(), None).unwrap();
    forgeries.push(("nonce", lay_out(rn.tx_arena, &rn.qp, &rn.adv), include_bytes!("../artifacts/sem_vm/vp_c13_nononce.sembook")));
    for (what, a, without) in forgeries {
        assert_ne!(a, a0, "{what}");
        assert_eq!(exec(&r.prog, a.clone()).statement.outcome, SemOutcome::Trap, "{what}: the program refuses it");
        let weak = SemVmProgram::from_lean_book_bytes(without).unwrap();
        let w = exec(&weak, a);
        assert_eq!(w.statement.outcome, SemOutcome::Ok, "{what}: without the check the forgery runs");
        prove_verify(&weak, &w, "").unwrap_or_else(|x| panic!("{what}: and proves: {x}"));
    }
    let mut forged = pf.clone();
    forged.openings[0].base_fibers[3 * k] ^= GF2_64(1);
    let leaves: Vec<(u64, BinDigest)> = qs
        .iter()
        .enumerate()
        .map(|(j, &q)| (q, hash_leaf_gf64(0, q, &forged.openings[0].base_fibers[j * k..(j + 1) * k])))
        .collect();
    let (queue, used) = queue_climb(0, h, &leaves, &forged.openings[0].siblings);
    assert!(used);
    assert_ne!(queue.last().unwrap().1[..], kat("c13").root[..], "the forged opening misses the root");
    let mut e2 = e.clone();
    let i = 2 * r.qp.hdr + 8 + 64;
    assert!(i < e2.arena_words.len());
    e2.arena_words[i] ^= 1;
    let err = prove_verify(&r.prog, &e2, "").expect_err("the changed word is refused");
    assert!(err.contains("arena") || err.contains("Arena"), "{err}");
    prove_verify(&r.prog, &e2, "arena").expect("without the arena link the changed word verifies");
}

#[test]
fn query_phase_later_stage_list_and_count() {
    let (r, _, _) = honest(&C17);
    let mut adv = r.adv.clone();
    adv.stages[1].list[2] += 1;
    assert_eq!(exec(&r.prog, lay_out(r.tx_arena.clone(), &r.qp, &adv)).statement.outcome, SemOutcome::Trap, "list entry");
    let mut adv = r.adv.clone();
    adv.stages[1].next -= 1;
    let a = lay_out(r.tx_arena.clone(), &r.qp, &adv);
    assert_eq!(exec(&r.prog, a.clone()).statement.outcome, SemOutcome::Trap, "sent count");
    let weak = SemVmProgram::from_lean_book_bytes(include_bytes!("../artifacts/sem_vm/vp_c17_nocount.sembook")).unwrap();
    let w = exec(&weak, a);
    assert_eq!(w.statement.outcome, SemOutcome::Ok);
    prove_verify(&weak, &w, "").unwrap();
}

#[test]
fn query_phase_final_codeword() {
    assert_eq!(verdict("offcode0/hit"), "finalpoly");
    assert_eq!(verdict("offcode25/missed"), "ok");
    let (r, _, _) = honest(&OFF0);
    let a = lay_out(r.tx_arena.clone(), &r.qp, &r.adv);
    assert_eq!(exec(&r.prog, a.clone()).statement.outcome, SemOutcome::Trap, "offcode0/hit traps");
    let weak = SemVmProgram::from_lean_book_bytes(include_bytes!("../artifacts/sem_vm/vp_offcode0_nofold.sembook")).unwrap();
    let w = exec(&weak, a);
    assert_eq!(w.statement.outcome, SemOutcome::Ok, "without the fold check the off-code opening runs");
    prove_verify(&weak, &w, "").unwrap();
    let (r, _, qs) = honest(&C13);
    let i = (0..r.adv.fcw.len() as u64).find(|i| !qs.contains(i)).unwrap() as usize;
    let mut adv = r.adv.clone();
    adv.fcw[i][2] ^= 1;
    let a = lay_out(r.tx_arena.clone(), &r.qp, &adv);
    assert_eq!(exec(&r.prog, a.clone()).statement.outcome, SemOutcome::Trap, "an unread codeword entry changed");
    let weak = SemVmProgram::from_lean_book_bytes(include_bytes!("../artifacts/sem_vm/vp_c13_nofcw.sembook")).unwrap();
    let w = exec(&weak, a);
    assert_eq!(w.statement.outcome, SemOutcome::Ok, "without the codeword check it runs");
    prove_verify(&weak, &w, "").unwrap();
}

#[test]
fn field_advice_is_pinned() {
    let (r, pf, _) = honest(&C13);
    let a0 = lay_out(r.tx_arena.clone(), &r.qp, &r.adv);
    let weak = SemVmProgram::from_lean_book_bytes(include_bytes!("../artifacts/sem_vm/vp_c13_noadvice.sembook")).unwrap();
    let w = exec(&weak, a0);
    assert_eq!(w.statement.outcome, SemOutcome::Ok);
    let nfc = r.adv.fcw.len();
    let kc = pf.lane_evals.len();
    let comb = nfc;
    let s_tab = comb + 64 * kc;
    let t_tab = s_tab + 64;
    let w_at = t_tab + 12;
    assert_eq!(r.adv.field.len(), w_at + kc + 2);
    for (what, i) in [
        ("between the codeword's chains", 3),
        ("combined lanes", comb + 64 * (kc - 1) + 5),
        ("sTab", s_tab + 7),
        ("tTab", t_tab + 9),
        ("W", w_at),
        ("sigma", w_at + kc),
        ("P_low", w_at + kc + 1),
    ] {
        let mut adv = r.adv.clone();
        adv.field[i][1] ^= 1;
        let a = lay_out(r.tx_arena.clone(), &r.qp, &adv);
        assert_eq!(exec(&r.prog, a.clone()).statement.outcome, SemOutcome::Trap, "{what}: refused");
        let w = exec(&weak, a);
        assert_eq!(w.statement.outcome, SemOutcome::Ok, "{what}: without the field checks it runs");
        prove_verify(&weak, &w, "").unwrap_or_else(|x| panic!("{what}: and proves: {x}"));
    }
}

#[test]
fn verifier_program_gives_every_case_the_models_verdict() {
    let mut ran = Vec::new();
    let mut by_construction = Vec::new();
    let mut folds = std::collections::HashMap::new();
    for l in KAT.lines().filter(|l| l.trim_start().starts_with("\"case ")) {
        let name = l.trim_start().trim_start_matches("\"case ").split(' ').next().unwrap();
        let (sname, tag) = name.split_once('/').unwrap();
        let v = verdict(name);
        let sh = shape(sname);
        let hf: &Vec<Vec<BinExt>> = folds.entry(sname).or_insert_with(|| {
            let (r, _, _) = honest(sh);
            r.adv.stages.iter().map(|s| s.folds.iter().map(|f| ext_of(f)).collect()).collect()
        });
        match the_case(sh, &kat_case(sname, tag), Some(hf)) {
            None => {
                assert!(["decode", "claims", "shape"].contains(&v), "{name}: no advice, verdict {v}");
                by_construction.push(format!("{name} ({v})"));
            }
            Some((r, _, _)) => {
                let e = exec(&r.prog, lay_out(r.tx_arena, &r.qp, &r.adv));
                let want = if v == "ok" { SemOutcome::Ok } else { SemOutcome::Trap };
                assert_eq!(e.statement.outcome, want, "{name}: the model says {v}");
                ran.push(format!("{name} ({v})"));
            }
        }
    }
    println!("ran {}: {}", ran.len(), ran.join(", "));
    println!("no advice {}: {}", by_construction.len(), by_construction.join(", "));
    assert_eq!(ran.len() + by_construction.len(), 51);
}

#[test]
fn field_checks_refuse_on_their_own() {
    let noq = SemVmProgram::from_lean_book_bytes(include_bytes!("../artifacts/sem_vm/vp_c13_noquery.sembook")).unwrap();
    let none = SemVmProgram::from_lean_book_bytes(include_bytes!("../artifacts/sem_vm/vp_c13_noquery_nofield.sembook")).unwrap();
    let (h, _, _) = honest(&C13);
    assert_eq!(exec(&noq, lay_out(h.tx_arena.clone(), &h.qp, &h.adv)).statement.outcome, SemOutcome::Ok);
    let hf: Vec<Vec<BinExt>> = h.adv.stages.iter().map(|s| s.folds.iter().map(|f| ext_of(f)).collect()).collect();
    for tag in ["lane", "value", "sumcheck_fold", "sumcheck_tail", "fold_term", "final_low", "final_high", "root"] {
        let name = format!("c13/{tag}");
        assert!(["ringswitch", "sumcheck"].contains(&verdict(&name)), "{name}");
        let (r, _, _) = the_case(&C13, &kat_case("c13", tag), Some(&hf)).unwrap();
        let a = lay_out(r.tx_arena, &r.qp, &r.adv);
        assert_eq!(exec(&noq, a.clone()).statement.outcome, SemOutcome::Trap, "{name}: the field checks refuse it");
        let w = exec(&none, a);
        assert_eq!(w.statement.outcome, SemOutcome::Ok, "{name}: without them it runs");
    }
}

#[test]
fn verifier_program_states_the_root_and_the_claims() {
    let (r, _, _) = honest(&C13);
    let e = exec(&r.prog, lay_out(r.tx_arena.clone(), &r.qp, &r.adv));
    assert_eq!(e.statement.outcome, SemOutcome::Ok);
    assert_eq!(e.statement.settled_root, stmt_digest(&kat("c13")));
    let mut adv = r.adv.clone();
    adv.stmt[3] ^= 1;
    assert_eq!(exec(&r.prog, lay_out(r.tx_arena.clone(), &r.qp, &adv)).statement.outcome, SemOutcome::Trap);
    let (r16, _, _) = honest(&C16);
    let e16 = exec(&r16.prog, lay_out(r16.tx_arena.clone(), &r16.qp, &r16.adv));
    assert_ne!(e16.statement.settled_root, e.statement.settled_root);
}

#[test]
#[ignore]
fn query_phase_measure() {
    use dsig_field::opcount::{snapshot, OPS};
    let delta = |b: [u64; OPS.len()]| {
        let a = snapshot();
        OPS.iter().zip(b.iter().zip(a)).map(|(op, (b, a))| format!("{op:?}={}", a - b)).collect::<Vec<_>>().join(" ")
    };
    let names = std::env::var("VP_SHAPES").unwrap_or_else(|_| "c13,c17,c22,c18_canopy,c22_canopy".into());
    for sh in names.split(',').map(shape) {
        let (r, _, _) = honest(sh);
        let e = exec(&r.prog, lay_out(r.tx_arena.clone(), &r.qp, &r.adv));
        let table = r.prog.assemble_plain_table(&e, false).unwrap();
        let layout = &table.layout;
        println!("=== vp {} activations {:?} arena_words {}", sh.name, e.activation_counts, e.arena_words.len());
        println!("table logical 2^{} committed 2^{} data_bits {} pieces {}", layout.bit_vars(), layout.committed_vars(), layout.committed_data_bits(), layout.pieces());
        for (ri, rg) in r.prog.regions.iter().enumerate() {
            let live = rg.field.as_ref().map_or(String::new(), |f| format!(" body {} slots {} of {} at {}", f.body_words, f.live_slots, f.system.num_slots(), f.slot_base));
            assert!(rg.field.as_ref().is_none_or(|f| f.body_words == rg.ret0_word + 1), "the body ends at ret0");
            println!(
                "  region {ri:>2} {:<22} lanes {:>6} words {:>6} and_rows {:>6} field_rows {:>4} ports: arena {:>3} exec {:>2} adj {:>2} static {:>2} hashal {:>2}{live}",
                rg.name, e.activation_counts.get(ri).copied().unwrap_or(0), rg.system.word_count, rg.system.num_rows(),
                rg.field.as_ref().map_or(0, |f| f.system.num_rows()), rg.arena_ports.len(), rg.exec_ports.len(),
                rg.adj_ports.len(), rg.static_ports.len(), rg.effects.iter().filter(|x| matches!(x, SemEffect::HashAl { .. })).count()
            );
        }
        let t0 = std::time::Instant::now();
        let b = snapshot();
        let proof = r.prog.prove_binpcs(&e, BinTarget::Classical128, [0x5a; 32]).unwrap();
        let tp = t0.elapsed().as_secs_f64() * 1e3;
        let ops_p = delta(b);
        let t1 = std::time::Instant::now();
        let b = snapshot();
        r.prog.verify_binpcs(&e.statement, BinTarget::Classical128, &proof).unwrap();
        let tv = t1.elapsed().as_secs_f64() * 1e3;
        let ops_v = delta(b);
        let pb = proof.to_bytes();
        println!("proof {} B (opening {} B, adjacent {} B, perm {} B)",
            pb.len(),
            proof.opening.to_bytes().len(),
            proof.inner.adjacent.as_ref().map_or(0, |a| a.to_bytes().len()),
            proof.inner.perm.as_ref().map_or(0, |p| p.to_bytes().len()),
        );
        println!("prove ops: {ops_p}");
        println!("verify ops: {ops_v}");
        println!("prove_ms {tp:.1} verify_ms {tv:.2}");
    }
}

/// Measure real `sem_vm` verifier `opcount` before/after carried public-matrix claims & folding on
/// `vp_c13, vp_c17, vp_c22, vp_c27` (`VP_SHAPES`, default `c22`): compares eager verification vs
/// deferred verification (`RaggedSimdWordAndCo::verify_deferred`, `KeccakInPlaceCo::verify_deferred`,
/// `SlabVerifier::finish_deferred`) + `fold_public_matrix_claims` + `decide_public_matrix_claim`.
#[test]
#[ignore]
fn query_phase_carried_measure() {
    use dsig_field::opcount::snapshot;
    use dsig_slab::carried_public::{
        CarriedMatrixAccumulator, ClaimBatchTilingOracle, KeccakIotaOracle, KeccakThetaRhoPiOracle,
        PublicMatrixOracle, WordSystemConstOracle, WordSystemWiringOracle,
        prove_fold_public_matrix_claims,
    };

    let names = std::env::var("VP_SHAPES").unwrap_or_else(|_| "c22".into());
    for sh in names.split(',').map(shape) {
        let (r, _, _) = honest(sh);
        let e = exec(&r.prog, lay_out(r.tx_arena.clone(), &r.qp, &r.adv));
        let proof = r.prog.prove_binpcs(&e, BinTarget::Classical128, [0x5a; 32]).unwrap();
        let trace_shape = &proof.trace_shape;
        let layout = r.prog.build_plain_layout(trace_shape).unwrap();
        let pcs_params = BinPcsParams::for_target(layout.committed_vars(), BinTarget::Classical128).unwrap();
        let stmt_bytes = r.prog.statement_bytes(&e.statement, trace_shape);

        let entry = load_entry_system(r.prog.root_mode, false);
        let entry_co = WordAndCo::bound(&layout, "entry", &entry.sys).unwrap();
        let regions_co = r.prog.build_ragged_regions_co(&layout, trace_shape).unwrap();
        let field_cos = r.prog.field_cos(&layout, trace_shape).unwrap();
        let arena_link = r.prog.build_link(LinkKind::Arena, &layout, &entry, trace_shape).unwrap();
        let hash_link = r.prog.build_link(LinkKind::Hash, &layout, &entry, trace_shape).unwrap();
        let exec_co = r.prog.exec_link(&layout, &entry, trace_shape).unwrap();
        let wide_cos = r.prog.wide_exec_links(&layout, &entry, trace_shape).unwrap();
        let adjacent_co = r.prog.adjacent_co(&layout, trace_shape).unwrap();
        let perm_co = r.prog.perm_co(&layout, trace_shape).unwrap();
        let wiring_co = r.prog.build_plain_wiring(&layout, &entry, &e.statement, trace_shape).unwrap();

        // --- Pass 1: Eager verification with per-phase opcount ---
        let mut t = BinTranscript::new(PROTOCOL_BINPCS);
        let b_total = snapshot();
        let mut sv = SlabVerifier::new_with_params(layout.clone(), &proof.opening.commitment, pcs_params.clone(), &stmt_bytes, &mut t).unwrap();
        sv.run(&entry_co, &proof.inner.entry, &mut t).unwrap();
        let mut reg_advice_opt = None;
        let mut reg_eager = 0u64;
        sv.run_custom(&mut t, |l, tr| {
            let (_, adv) = regions_co.collect_deferred_advice(l, &proof.inner.regions, &mut tr.clone()).unwrap();
            reg_advice_opt = Some(adv);
            let b_reg_only = snapshot();
            let res = regions_co.verify(l, &proof.inner.regions, tr);
            reg_eager = snapshot()[0] - b_reg_only[0];
            res
        })
        .unwrap();
        let reg_advice = reg_advice_opt.unwrap();
        for (co, p) in field_cos.iter().zip(&proof.inner.fields) {
            sv.run(co, p, &mut t).unwrap();
        }
        if let (Some(co), Some(p)) = (&arena_link, &proof.inner.arena_link) {
            sv.run(co, p, &mut t).unwrap();
        }
        if let (Some(co), Some(p)) = (&hash_link, &proof.inner.hash_link) {
            sv.run(co, p, &mut t).unwrap();
        }
        sv.run(&exec_co, &proof.inner.exec_link, &mut t).unwrap();
        for (co, p) in wide_cos.iter().zip(&proof.inner.wide_exec_links) {
            sv.run(co, p, &mut t).unwrap();
        }
        let b_adj = snapshot();
        if let (Some(co), Some(p)) = (&adjacent_co, &proof.inner.adjacent) {
            sv.run(co, p, &mut t).unwrap();
        }
        let a_adj = snapshot();
        let mut perm_adv_opt = None;
        let mut perm_eager_muls = 0u64;
        let mut perm_eager_p12 = 0u64;
        if let (Some(co), Some(p)) = (&perm_co, &proof.inner.perm) {
            sv.run_custom(&mut t, |l, tr| {
                let (_, adv) = co.collect_deferred_advice(l, p, &mut tr.clone()).unwrap();
                perm_adv_opt = Some(adv);
                let bp = snapshot();
                let res = co.verify(l, p, tr);
                let ap = snapshot();
                perm_eager_muls = ap[0] - bp[0];
                perm_eager_p12 = ap[5] - bp[5];
                res
            })
            .unwrap();
        }
        sv.run(&wiring_co, &proof.inner.wiring, &mut t).unwrap();
        let tiling_advice = sv.collect_tiling_advice(&proof.opening, &mut t.clone()).unwrap();
        let b_cb = snapshot();
        let eager_open_claims = sv.opening_claims(&proof.opening, &mut t).unwrap();
        let a_cb = snapshot();
        dsig_binfield::pcs::verify_bound(sv.bound_statement(), &proof.opening.commitment, &eager_open_claims, &proof.opening.pcs, &mut t).unwrap();
        let a_total = snapshot();
        // Clean total eager run (verify_binpcs includes coprocessor construction; eager_prebuilt matches deferred setup).
        let b_clean = snapshot();
        r.prog.verify_binpcs(&e.statement, BinTarget::Classical128, &proof).unwrap();
        let a_clean = snapshot();
        let mut te = BinTranscript::new(PROTOCOL_BINPCS);
        let b_eager_pre = snapshot();
        let mut sve = SlabVerifier::new_with_params(layout.clone(), &proof.opening.commitment, pcs_params.clone(), &stmt_bytes, &mut te).unwrap();
        sve.run(&entry_co, &proof.inner.entry, &mut te).unwrap();
        sve.run(&regions_co, &proof.inner.regions, &mut te).unwrap();
        for (co, p) in field_cos.iter().zip(&proof.inner.fields) {
            sve.run(co, p, &mut te).unwrap();
        }
        if let (Some(co), Some(p)) = (&arena_link, &proof.inner.arena_link) {
            sve.run(co, p, &mut te).unwrap();
        }
        if let (Some(co), Some(p)) = (&hash_link, &proof.inner.hash_link) {
            sve.run(co, p, &mut te).unwrap();
        }
        sve.run(&exec_co, &proof.inner.exec_link, &mut te).unwrap();
        for (co, p) in wide_cos.iter().zip(&proof.inner.wide_exec_links) {
            sve.run(co, p, &mut te).unwrap();
        }
        if let (Some(co), Some(p)) = (&adjacent_co, &proof.inner.adjacent) {
            sve.run(co, p, &mut te).unwrap();
        }
        if let (Some(co), Some(p)) = (&perm_co, &proof.inner.perm) {
            sve.run(co, p, &mut te).unwrap();
        }
        sve.run(&wiring_co, &proof.inner.wiring, &mut te).unwrap();
        let eager_pre_claims = sve.opening_claims(&proof.opening, &mut te).unwrap();
        dsig_binfield::pcs::verify_bound(sve.bound_statement(), &proof.opening.commitment, &eager_pre_claims, &proof.opening.pcs, &mut te).unwrap();
        let a_eager_pre = snapshot();
        let _ = (b_total, a_total);

        // Precompute fixed public-matrix IDs (program constants, computed once on load).
        let region_ids = regions_co.matrix_ids();
        let tiling_oracle = ClaimBatchTilingOracle::new(&layout);
        let tiling_id = tiling_oracle.matrix_id();

        // --- Pass 2: Deferred verification (carried public-matrix claims) ---
        let mut acc = CarriedMatrixAccumulator::new();
        let mut td = BinTranscript::new(PROTOCOL_BINPCS);
        let b_def_total = snapshot();
        let mut svd = SlabVerifier::new_with_params(layout.clone(), &proof.opening.commitment, pcs_params.clone(), &stmt_bytes, &mut td).unwrap();
        svd.run(&entry_co, &proof.inner.entry, &mut td).unwrap();
        let b_reg_def = snapshot();
        svd.run_custom(&mut td, |l, tr| regions_co.verify_deferred(l, &proof.inner.regions, &region_ids, &reg_advice, &mut acc, tr))
            .unwrap();
        let reg_def = snapshot()[0] - b_reg_def[0];
        for (co, p) in field_cos.iter().zip(&proof.inner.fields) {
            svd.run(co, p, &mut td).unwrap();
        }
        if let (Some(co), Some(p)) = (&arena_link, &proof.inner.arena_link) {
            svd.run(co, p, &mut td).unwrap();
        }
        if let (Some(co), Some(p)) = (&hash_link, &proof.inner.hash_link) {
            svd.run(co, p, &mut td).unwrap();
        }
        svd.run(&exec_co, &proof.inner.exec_link, &mut td).unwrap();
        for (co, p) in wide_cos.iter().zip(&proof.inner.wide_exec_links) {
            svd.run(co, p, &mut td).unwrap();
        }
        if let (Some(co), Some(p)) = (&adjacent_co, &proof.inner.adjacent) {
            svd.run(co, p, &mut td).unwrap();
        }
        let b_perm_def = snapshot();
        if let (Some(co), Some(p)) = (&perm_co, &proof.inner.perm) {
            let adv = perm_adv_opt.as_ref().unwrap();
            svd.run_custom(&mut td, |l, tr| co.verify_deferred(l, p, adv, &mut acc, tr)).unwrap();
        }
        let perm_def = snapshot()[0] - b_perm_def[0];
        svd.run(&wiring_co, &proof.inner.wiring, &mut td).unwrap();
        let b_cb_def = snapshot();
        let def_open_claims = svd.opening_claims_deferred(tiling_id, &proof.opening, &tiling_advice, &mut acc, &mut td).unwrap();
        let cb_def = snapshot()[0] - b_cb_def[0];
        assert_eq!(def_open_claims, eager_open_claims);
        dsig_binfield::pcs::verify_bound(svd.bound_statement(), &proof.opening.commitment, &def_open_claims, &proof.opening.pcs, &mut td).unwrap();
        let a_def_total = snapshot();

        // --- Pass 3: Fold all carried claims per matrix_id -> 1 root claim each, and decide! ---
        let acc_len = acc.len();
        let mut pending = acc.into_grouped_by_matrix();
        let keccak_lin_oracle = KeccakThetaRhoPiOracle::new();
        let keccak_iota_oracle = KeccakIotaOracle::new();
        let reg_wiring_oracles: Vec<WordSystemWiringOracle<'_>> =
            regions_co.regions.iter().map(|rg| WordSystemWiringOracle::new(rg.system)).collect();
        let reg_const_oracles: Vec<WordSystemConstOracle<'_>> =
            regions_co.regions.iter().map(|rg| WordSystemConstOracle::new(rg.system)).collect();

        let mut fold_verify_muls = 0u64;
        let mut fold_verify_p12 = 0u64;
        let mut fold_tiling_muls = 0u64;
        let mut fold_keccak_muls = 0u64;
        let mut fold_region_muls = 0u64;
        let mut folded_roots = 0usize;
        let pending_ids: Vec<_> = pending.matrix_ids().copied().collect();
        for mid in &pending_ids {
            let (oracle, bucket): (&dyn PublicMatrixOracle, u8) = if *mid == tiling_id {
                (&tiling_oracle, 0)
            } else if *mid == keccak_lin_oracle.matrix_id() {
                (&keccak_lin_oracle, 1)
            } else if *mid == keccak_iota_oracle.matrix_id() {
                (&keccak_iota_oracle, 1)
            } else if let Some(o) = reg_wiring_oracles.iter().find(|o| o.matrix_id() == *mid) {
                (o, 2)
            } else if let Some(o) = reg_const_oracles.iter().find(|o| o.matrix_id() == *mid) {
                (o, 2)
            } else {
                panic!("unknown matrix_id");
            };
            let (fpf, _) =
                prove_fold_public_matrix_claims(oracle, pending.claims_for(mid), &mut BinTranscript::new(b"fold")).unwrap();
            let bf = snapshot();
            pending.fold(mid, &fpf, &mut BinTranscript::new(b"fold")).unwrap();
            let af = snapshot();
            let dm = af[0] - bf[0];
            fold_verify_muls += dm;
            fold_verify_p12 += af[5] - bf[5];
            match bucket {
                0 => fold_tiling_muls += dm,
                1 => fold_keccak_muls += dm,
                _ => fold_region_muls += dm,
            }
            pending.decide(oracle).expect("root decider accepts real vp claim");
            folded_roots += 1;
        }

        let pb = proof.to_bytes();
        println!("=== CARRIED-MEASURE vp {} ===", sh.name);
        println!(
            "proof {} B (opening {} B, adjacent {} B, perm {} B)",
            pb.len(),
            proof.opening.to_bytes().len(),
            proof.inner.adjacent.as_ref().map_or(0, |a| a.to_bytes().len()),
            proof.inner.perm.as_ref().map_or(0, |p| p.to_bytes().len()),
        );
        println!(
            "EAGER (verify_binpcs): extmul={} p12={}",
            a_clean[0] - b_clean[0],
            a_clean[5] - b_clean[5],
        );
        println!(
            "EAGER (pre-built cos): extmul={} p12={} (adjacent: extmul={} p12={}, perm: extmul={} p12={}, regions: {}, claim_batch: {})",
            a_eager_pre[0] - b_eager_pre[0],
            a_eager_pre[5] - b_eager_pre[5],
            a_adj[0] - b_adj[0],
            a_adj[5] - b_adj[5],
            perm_eager_muls,
            perm_eager_p12,
            reg_eager,
            a_cb[0] - b_cb[0],
        );
        println!(
            "DEFERRED (pre-built):  extmul={} p12={} (regions: {}, perm_def: {}, claim_batch_def: {})",
            a_def_total[0] - b_def_total[0],
            a_def_total[5] - b_def_total[5],
            reg_def,
            perm_def,
            cb_def,
        );
        println!(
            "FOLD ({} claims -> {} roots): fold_verify extmul={} (tiling={}, keccak={}, regions={}) p12={} | DEFERRED+FOLD total extmul={} p12={}",
            acc_len,
            folded_roots,
            fold_verify_muls,
            fold_tiling_muls,
            fold_keccak_muls,
            fold_region_muls,
            fold_verify_p12,
            (a_def_total[0] - b_def_total[0]) + fold_verify_muls,
            (a_def_total[5] - b_def_total[5]) + fold_verify_p12,
        );
    }
}

fn claims_of(k: &Kat) -> Vec<(Vec<BinExt>, BinExt)> {
    let e = |b: &[u8]| BinExt::from_bytes(b.try_into().unwrap());
    k.claims.iter().map(|(z, v)| (z.chunks_exact(40).map(e).collect(), e(v))).collect()
}

fn tampered(pf: &BinPcsProof, encoding: OpeningEncoding) -> Vec<(&'static str, BinPcsProof)> {
    let last = pf.openings.len() - 1;
    let mut out = Vec::new();
    let edits: [(&'static str, fn(&mut BinPcsProof, usize)); 6] = [
        ("lane", |p, _| p.lane_evals[0][7] ^= BinExt::ONE),
        ("round", |p, _| p.sumcheck[2][1] ^= BinExt::ONE),
        ("fiber0", |p, _| p.openings[0].base_fibers[5] ^= GF2_64(1)),
        ("fiber_later", |p, l| p.openings[l].ext_fibers[1] ^= BinExt::ONE),
        ("sibling", |p, _| p.openings[1].siblings[0][3] ^= 1),
        ("final", |p, _| p.final_coeffs[7] ^= BinExt::ONE),
    ];
    for (what, f) in edits {
        if what == "fiber_later" && last == 0 {
            continue;
        }
        if what == "sibling" && pf.openings.get(1).is_none_or(|o| o.siblings.is_empty()) {
            continue;
        }
        let mut p = pf.clone();
        f(&mut p, last);
        out.push((what, p));
    }
    if encoding == OpeningEncoding::CanopyPaths {
        let mut p = pf.clone();
        p.canopies[0][0][5] ^= 1;
        out.push(("canopy0", p));
        if last > 0 {
            let mut p = pf.clone();
            p.canopies[last][0][2] ^= 1;
            out.push(("canopy_later", p));
        }
        let mut p = pf.clone();
        p.openings[0].siblings[0][7] ^= 1;
        out.push(("sibling0", p));
    }
    out
}

fn accept_and_refuse(sh: &Shape, oracle: impl Fn(&Kat, &BinPcsProof) -> bool) {
    let (r, pf, qs) = honest(sh);
    let e = exec(&r.prog, lay_out(r.tx_arena.clone(), &r.qp, &r.adv));
    assert_eq!(e.statement.outcome, SemOutcome::Ok, "{}", sh.name);
    let k0 = reference(sh);
    assert_eq!(e.statement.settled_root, stmt_digest(&k0), "{}", sh.name);
    let p = params_of(sh);
    match sh.encoding {
        OpeningEncoding::Merged => {
            let mut want = Vec::new();
            for (s, st) in r.adv.stages.iter().enumerate() {
                let leaves = if s == 0 { qs.len() } else { st.list.len() };
                want.push(leaves);
                want.push(st.queue.len() - leaves);
            }
            want.extend(field_lanes(&p, pf.lane_evals.len()));
            assert_eq!(e.activation_counts[3..], want[..], "{}", sh.name);
        }
        OpeningEncoding::CanopyPaths => {
            let want = canopy_expected_activations(&r.plan, &r.qp, &p, pf.lane_evals.len());
            assert_eq!(e.activation_counts, want, "{}: fixed canopy activation counts", sh.name);
        }
    }
    let hf: Vec<Vec<BinExt>> = r.adv.stages.iter().map(|s| s.folds.iter().map(|f| ext_of(f)).collect()).collect();
    for (what, bad) in tampered(&pf, sh.encoding) {
        assert!(!oracle(&k0, &bad), "{}: {what}: the Rust verifier refuses it", sh.name);
        let mut k = k0.clone();
        k.proof = bad.to_bytes();
        let (r, _, _) = the_case(sh, &k, Some(&hf)).expect("encodable");
        let e = exec(&r.prog, lay_out(r.tx_arena, &r.qp, &r.adv));
        assert_eq!(e.statement.outcome, SemOutcome::Trap, "{}: {what} traps", sh.name);
    }
}

#[test]
fn verifier_program_at_the_2_27_row() {
    accept_and_refuse(&C27, |k, pf| {
        let p = params_of(&C27);
        let root: BinDigest = k.root.clone().try_into().unwrap();
        dsig_binfield::pcs::verify(&p, &dsig_binfield::BinCommitment { root }, &claims_of(k), pf, &mut BinTranscript::new(&k.proto)).is_ok()
    });
}

#[test]
fn verifier_program_on_the_opening_of_a_sem_vm_proof() {
    let (_, t, bound) = t13_merged();
    accept_and_refuse(&T13, |k, pf| {
        let root: BinDigest = k.root.clone().try_into().unwrap();
        let comm = dsig_binfield::BinCommitment { root };
        dsig_binfield::pcs::verify_bound(bound, &comm, &claims_of(k), pf, &mut t.clone()).is_ok()
    });
    let (r, _, _) = honest(&T13);
    let mut adv = r.adv.clone();
    let mut k = reference(&T13);
    let mut st = k.bound_state.unwrap();
    st[4] ^= 1 << 17;
    k.bound_state = Some(st);
    adv.sponge = Some(st);
    adv.stmt = stmt_digest(&k);
    assert_ne!(adv.stmt, r.adv.stmt, "the sponge is in the statement");
    let e = exec(&r.prog, lay_out(r.tx_arena.clone(), &r.qp, &adv));
    assert_eq!(e.statement.outcome, SemOutcome::Trap, "another starting sponge draws other challenges");
}

/// **Block-boundary alignment (`t.align()`) removes the brittle resume-position pin**:
/// an honest opening of `tree 13` with an extra absorb before the claim batch resumes from a
/// different aligned 25-word `DuplexState` and is accepted by the SAME `vp_t13` book with its own
/// `stmt_digest`, while mixing the moved proof with the unmoved state traps.
#[test]
fn verifier_program_resumes_from_any_aligned_sponge_and_binds_it() {
    let orig = reference(&T13);
    let moved = tree_opening_moved(13, OpeningEncoding::Merged);
    assert_ne!(moved.bound_state, orig.bound_state, "the extra absorb changes the aligned state");
    let (r, _, _) = the_case(&T13, &moved, None).expect("encodable");
    let e = exec(&r.prog, lay_out(r.tx_arena.clone(), &r.qp, &r.adv));
    assert_eq!(e.statement.outcome, SemOutcome::Ok, "same vp_t13 book verifies any aligned in-proof opening");
    assert_eq!(e.statement.settled_root, stmt_digest(&moved));
    assert_ne!(e.statement.settled_root, stmt_digest(&orig));
    // Mixing the moved proof with the unmoved state traps.
    let mut mixed = moved.clone();
    mixed.bound_state = orig.bound_state;
    let hf: Vec<Vec<BinExt>> = r.adv.stages.iter().map(|s| s.folds.iter().map(|f| ext_of(f)).collect()).collect();
    let (rm, _, _) = the_case(&T13, &mixed, Some(&hf)).expect("encodable");
    assert_eq!(exec(&rm.prog, lay_out(rm.tx_arena, &rm.qp, &rm.adv)).statement.outcome, SemOutcome::Trap);
}

/// **`OpeningEncoding::CanopyPaths` end-to-end (`c18_canopy`, `h=11, c=8, pathLen=3`)**:
/// honest run executes with fixed activation counts and proves (`prove_verify`); each refusal
/// (`leaf`, `path`, `canopy`, `count`) traps on the honest book and runs + proves when its check
/// is disabled.
#[test]
fn canopy_paths_program_proves_and_each_check_refuses_its_forgery() {
    let (r, pf, _) = honest(&C18_CANOPY);
    let p = params_of(&C18_CANOPY);
    let a0 = lay_out(r.tx_arena.clone(), &r.qp, &r.adv);
    let e = exec(&r.prog, a0.clone());
    assert_eq!(e.statement.outcome, SemOutcome::Ok);
    assert_eq!(e.statement.settled_root, stmt_digest(&reference(&C18_CANOPY)));
    assert_eq!(e.activation_counts, canopy_expected_activations(&r.plan, &r.qp, &p, pf.lane_evals.len()));
    prove_verify(&r.prog, &e, "").unwrap();

    let mut forgeries: Vec<(&str, Advice, &[u8])> = Vec::new();
    // 1. Base fiber word tampered (path/leaf + fold check off).
    let mut adv = r.adv.clone();
    adv.stages[0].syms[5] ^= 1;
    forgeries.push(("leaf", adv, include_bytes!("../artifacts/sem_vm/vp_c18_canopy_noleaf.sembook")));
    // 2. Path sibling tampered (path check off).
    let mut adv = r.adv.clone();
    adv.stages[0].sibs[0][3] ^= 1;
    forgeries.push(("path", adv, include_bytes!("../artifacts/sem_vm/vp_c18_canopy_nopath.sembook")));
    // 3. Internal canopy heap node tampered (canopy check off).
    let mut adv = r.adv.clone();
    adv.stages[0].canopy_heap[3][1] ^= 1;
    forgeries.push(("canopy", adv, include_bytes!("../artifacts/sem_vm/vp_c18_canopy_nocanopy.sembook")));
    // 4. Canopy count tampered (count check off).
    let mut adv = r.adv.clone();
    adv.stages[0].ncan -= 1;
    forgeries.push(("count", adv, include_bytes!("../artifacts/sem_vm/vp_c18_canopy_nocount.sembook")));
    for (what, adv, without) in forgeries {
        let a = lay_out(r.tx_arena.clone(), &r.qp, &adv);
        assert_ne!(a, a0, "{what}");
        assert_eq!(exec(&r.prog, a.clone()).statement.outcome, SemOutcome::Trap, "c18_canopy {what} traps");
        let weak = SemVmProgram::from_lean_book_bytes(without).unwrap();
        let w = exec(&weak, a);
        assert_eq!(w.statement.outcome, SemOutcome::Ok, "c18_canopy {what}: without check it runs");
        prove_verify(&weak, &w, "").unwrap_or_else(|x| panic!("c18_canopy {what}: and proves: {x}"));
    }
}

/// **Multi-stage `CanopyPaths` (`c22_canopy`, 2 stages, `pow_bits = 18`, 2 claims)**:
/// accepts honest opening with fixed activation counts and traps on every tampered class
/// (lane, round, stage-0/stage-1 fibers, stage-0/stage-1 path siblings, stage-0/stage-1 canopies,
/// final polynomial).
#[test]
fn canopy_paths_multi_stage_accepts_and_refuses_tampers() {
    accept_and_refuse(&C22_CANOPY, |k, pf| {
        let p = params_of(&C22_CANOPY);
        let root: BinDigest = k.root.clone().try_into().unwrap();
        dsig_binfield::pcs::verify(&p, &dsig_binfield::BinCommitment { root }, &claims_of(k), pf, &mut BinTranscript::new(&k.proto)).is_ok()
    });
}

/// **3-stage `2^27` `CanopyPaths` opening inside a `sem_vm` proof (`t13_canopy`, `Binding::InProof`)**:
/// proves `recursive_tree` depth 13 under `OpeningEncoding::CanopyPaths`, hands the aligned
/// 25-word `DuplexState` to `vp_t13_canopy`, checks fixed activation counts, refuses all tamper
/// classes, refuses a mutated sponge, and accepts a moved-transcript `CanopyPaths` opening with
/// the same book.
#[test]
fn verifier_program_canopy_on_the_opening_of_a_sem_vm_proof() {
    let (_, t, bound) = t13_canopy();
    accept_and_refuse(&T13_CANOPY, |k, pf| {
        let root: BinDigest = k.root.clone().try_into().unwrap();
        let comm = dsig_binfield::BinCommitment { root };
        dsig_binfield::pcs::verify_bound(bound, &comm, &claims_of(k), pf, &mut t.clone()).is_ok()
    });
    // Mutating the starting sponge traps.
    let (r, _, _) = honest(&T13_CANOPY);
    let mut adv = r.adv.clone();
    let mut k = reference(&T13_CANOPY);
    let mut st = k.bound_state.unwrap();
    st[9] ^= 1 << 3;
    k.bound_state = Some(st);
    adv.sponge = Some(st);
    adv.stmt = stmt_digest(&k);
    assert_ne!(adv.stmt, r.adv.stmt);
    assert_eq!(exec(&r.prog, lay_out(r.tx_arena.clone(), &r.qp, &adv)).statement.outcome, SemOutcome::Trap);
    // Moving the pre-opening transcript still succeeds on the exact same `vp_t13_canopy` book!
    let moved = tree_opening_moved(13, OpeningEncoding::CanopyPaths);
    let (rm, pf_m, _) = the_case(&T13_CANOPY, &moved, None).expect("encodable");
    let em = exec(&rm.prog, lay_out(rm.tx_arena, &rm.qp, &rm.adv));
    assert_eq!(em.statement.outcome, SemOutcome::Ok);
    assert_eq!(em.statement.settled_root, stmt_digest(&moved));
    assert_eq!(em.activation_counts, canopy_expected_activations(&rm.plan, &rm.qp, &params_of(&T13_CANOPY), pf_m.lane_evals.len()));
}

/// **Composition verifier (`SemVmProgram::verify_recursive_opening_step`)**: the child's native
/// prefix, the `vp_t13` book's proof that the child's in-proof opening verifies, and the link
/// `settled_root == stmtDigest(state, root, claims)` are checked in one call, and the carried
/// public-matrix obligations are bound into the parent transcript and handed to the parent
/// accumulator. Refuses: one flipped `settled_root` bit; an honest vp proof composed with
/// another valid child proof of the same shape; and a tampered carried claim fails its fold.
#[test]
fn recursive_opening_step_composes_prefix_vp_proof_and_statement_link() {
    use dsig_field::rng::SplitMix64;
    use dsig_slab::carried_public::{
        CarriedMatrixAccumulator, DenseMatrixOracle, PublicMatrixClaim, PublicMatrixOracle, prove_fold_public_matrix_claims,
    };

    let target = BinTarget::Classical128;
    let child = SemVmProgram::embedded_recursive_tree().unwrap();
    let (child_stmt, child_proof) = merged_tree_child();
    let (r, _, _) = honest(&T13);
    let ve = exec(&r.prog, lay_out(r.tx_arena.clone(), &r.qp, &r.adv));
    assert_eq!(ve.statement.outcome, SemOutcome::Ok);
    let vp_mode = SemOpeningMode::BinPcs(target);
    let vp_proof = r.prog.prove(&ve, vp_mode, [0x77; 32]).unwrap();
    let step = RecursiveOpeningStep {
        child_stmt,
        child_target: target,
        child_encoding: OpeningEncoding::Merged,
        child_proof,
        vp_book: &r.prog,
        vp_stmt: &ve.statement,
        vp_mode,
        vp_proof: &vp_proof,
    };

    // Two real obligations on a fixed public matrix, carried from the child's level.
    let mut rng = SplitMix64::new(0xC0FFEE);
    let mut ext = || BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())));
    let oracle = DenseMatrixOracle::new(b"recursive-step-test", (0..1 << 4).map(|_| ext()).collect());
    let mid = oracle.matrix_id();
    let claims: Vec<PublicMatrixClaim> = (0..2)
        .map(|_| {
            let point: Vec<BinExt> = (0..4).map(|_| ext()).collect();
            let claimed_val = oracle.eval(&point);
            PublicMatrixClaim { matrix_id: mid, kind: oracle.kind(), point, claimed_val }
        })
        .collect();
    let carried = |cs: &[PublicMatrixClaim]| {
        let mut a = CarriedMatrixAccumulator::new();
        a.extend(cs.iter().cloned());
        a
    };

    // Honest step: accepted, digest is the model's stmtDigest, obligations fold and decide.
    let mut parent_acc = CarriedMatrixAccumulator::new();
    let mut parent_t = BinTranscript::new(b"parent");
    let d = child.verify_recursive_opening_step(&step, carried(&claims), &mut parent_acc, &mut parent_t).unwrap();
    assert_eq!(d, ve.statement.settled_root);
    assert_eq!(d, stmt_digest(&reference(&T13)), "production digest is the Lean stmtDigest");
    assert_eq!(parent_acc.len(), 2, "the obligations travel to the parent");
    let mut pending = parent_acc.into_claims();
    let (fpf, _) = prove_fold_public_matrix_claims(&oracle, pending.claims_for(&mid), &mut parent_t.clone()).unwrap();
    pending.fold(&mid, &fpf, &mut parent_t.clone()).unwrap();
    pending.decide(&oracle).unwrap();

    // Hiding `ZkPcsMode::Uniform` ZK proving & recursive verification of `vpBook` (`AlignedLinkCo`
    // + companion `KeccakInPlaceCo` via `run_hidden`) under BOTH `Everyday80` AND `Standard128`!
    for (profile, seed_b) in [
        (BinZkProfile::Everyday80, 0x78u8),
        (BinZkProfile::Standard128, 0x79u8),
    ] {
        let zk_mode = SemOpeningMode::Zk(profile);
        let vp_zk_proof = r.prog.prove(&ve, zk_mode, [seed_b; 32]).unwrap();
        r.prog.verify(&ve.statement, zk_mode, &vp_zk_proof).unwrap();
        let mut acc_zk_ok = CarriedMatrixAccumulator::new();
        let mut t_zk_ok = BinTranscript::new(b"parent-zk");
        let d_zk = child
            .verify_recursive_opening_step(
                &RecursiveOpeningStep {
                    vp_mode: zk_mode,
                    vp_proof: &vp_zk_proof,
                    ..step
                },
                carried(&claims),
                &mut acc_zk_ok,
                &mut t_zk_ok,
            )
            .unwrap();
        assert_eq!(d_zk, d, "hiding {profile:?} vpBook settles the exact parameter-pinned digest");
        assert_eq!(acc_zk_ok.len(), 2);
        acc_zk_ok.discard_on_error();
    }

    let zk_mode = SemOpeningMode::Zk(BinZkProfile::Everyday80);
    let mut acc_zk = CarriedMatrixAccumulator::new();
    // A transparent proof handed in under the hiding mode is refused by the backend match.
    assert!(child
        .verify_recursive_opening_step(
            &RecursiveOpeningStep { vp_mode: zk_mode, ..step },
            CarriedMatrixAccumulator::new(),
            &mut acc_zk,
            &mut BinTranscript::new(b"parent"),
        )
        .is_err());

    // Parameter-pinning tooth: an honest `vpBook` compiled for mismatched `BinPcsParams`
    // (`T13_CANOPY`, same 27-bit Classical128 tree_run(13) program but `CanopyPaths` encoding)
    // settles a disjoint `paramsDigest`-pinned `settled_root` and is cryptographically rejected!
    let (r_can, _, _) = honest(&T13_CANOPY);
    let ve_can = exec(&r_can.prog, lay_out(r_can.tx_arena.clone(), &r_can.qp, &r_can.adv));
    assert_eq!(ve_can.statement.outcome, SemOutcome::Ok);
    let vp_can_proof = r_can.prog.prove(&ve_can, vp_mode, [0x7A; 32]).unwrap();
    let mut acc_param = CarriedMatrixAccumulator::new();
    let err_param = child
        .verify_recursive_opening_step(
            &RecursiveOpeningStep {
                vp_book: &r_can.prog,
                vp_stmt: &ve_can.statement,
                vp_proof: &vp_can_proof,
                ..step
            },
            carried(&claims),
            &mut acc_param,
            &mut BinTranscript::new(b"parent"),
        )
        .expect_err("mismatched BinPcsParams vpBook must be rejected by params_digest pin");
    assert!(matches!(err_param, SemVmError::InvalidStatement(_)), "{err_param:?}");
    assert!(acc_param.is_empty());

    // 1. One flipped settled_root bit: refused, nothing carried, parent transcript untouched.
    let mut bad = ve.statement.clone();
    bad.settled_root[2] ^= 1 << 9;
    let mut acc1 = CarriedMatrixAccumulator::new();
    let mut t1 = BinTranscript::new(b"parent");
    let err = child
        .verify_recursive_opening_step(&RecursiveOpeningStep { vp_stmt: &bad, ..step }, carried(&claims), &mut acc1, &mut t1)
        .expect_err("flipped settled_root");
    assert!(matches!(err, SemVmError::InvalidStatement(_)), "{err:?}");
    assert!(acc1.is_empty());
    assert_eq!(t1.challenge_ext(), BinTranscript::new(b"parent").challenge_ext(), "parent transcript untouched");

    // 2. Each proof valid on its own, composed across different openings: refused by the link.
    let (child2, e2) = tree_run_with_pre(13, [9, 8, 7, 6]);
    let child2_proof = child2.prove_binpcs_with_encoding(&e2, target, OpeningEncoding::Merged, [0x5a; 32]).unwrap();
    child2.verify_binpcs(&e2.statement, target, &child2_proof).unwrap();
    r.prog.verify(&ve.statement, vp_mode, &vp_proof).unwrap();
    let mut acc2 = CarriedMatrixAccumulator::new();
    let err = child2
        .verify_recursive_opening_step(
            &RecursiveOpeningStep { child_stmt: &e2.statement, child_proof: &child2_proof, ..step },
            carried(&claims),
            &mut acc2,
            &mut BinTranscript::new(b"parent"),
        )
        .expect_err("vp proof of another opening");
    assert!(matches!(err, SemVmError::InvalidStatement(_)), "{err:?}");
    assert!(acc2.is_empty());

    // 3. One carried claim tampered by one bit: the step binds it (other parent state) and the
    // fold over the parent transcript refuses it.
    let mut forged = claims.clone();
    forged[1].claimed_val.0[0].0 ^= 1;
    let mut acc3 = CarriedMatrixAccumulator::new();
    let mut t3 = BinTranscript::new(b"parent");
    child.verify_recursive_opening_step(&step, carried(&forged), &mut acc3, &mut t3).unwrap();
    assert_ne!(t3.clone().challenge_ext(), parent_t.clone().challenge_ext(), "the carried claims are in the parent transcript");
    let mut pending3 = acc3.into_claims();
    let (fpf3, _) = prove_fold_public_matrix_claims(&oracle, pending3.claims_for(&mid), &mut t3.clone()).unwrap();
    assert!(pending3.fold(&mid, &fpf3, &mut t3.clone()).is_err(), "tampered carried claim fails its fold");
    pending3.discard_on_error();
}

#[path = "fp_pcs.rs"]
pub(crate) mod fp_pcs;
