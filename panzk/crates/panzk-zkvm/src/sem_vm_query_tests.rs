//! The `BinPcs` verifier's query phase as a `sem_vm` program (Lean `SemVmQueryPhase`, the
//! hash-bound part), run after the transcript on the known-answer openings of
//! `dsig-binfield/src/pcs_verify_kat.rs`: the program accepts the honest openings and traps on every
//! opening the model (`Dsig.Spine.BinPcsVerify.queryPhase`) refuses with `merkle:0`, `merkle:1` or
//! `shape`; each check's refusal is shown to be that check's by the book without it.

use super::tests::prove_verify;
use super::transcript_tests::{arena, kat, kat_case, queries, replay, sampled, tx_plan, Kat, TxPlan};
use super::*;
use dsig_binfield::merkle::{bin_hash_node, hash_leaf_ext, hash_leaf_gf64};
use dsig_binfield::pcs::{dual_x_frob_tables, dual_y_frob_tables, final_codeword, powers_alpha, OpenedFibers, RingFrobCoeffs, Subspaces};
use dsig_binfield::{BIN_DIGEST_BYTES, BinDigest, BinExt, BinPcsParams, BinPcsProof, GF2_64};

const KAT: &str = include_str!("../../../../dsig-v2/lean/Dsig/Spine/BinPcsVerifyKatData.lean");

/// `SemVmQueryPhase.encodeQpPlan`: the header cell, `pow_bits`, per stage `(k, h, rootPos)`.
struct QpPlan {
    hdr: usize,
    pow_bits: usize,
    stages: Vec<(usize, usize, usize)>,
}

fn qp_plan(b: &[u8]) -> QpPlan {
    let w: Vec<usize> = b.chunks(8).map(|c| u64::from_le_bytes(c.try_into().unwrap()) as usize).collect();
    let n = w[2];
    QpPlan { hdr: w[0], pow_bits: w[1], stages: (0..n).map(|s| (w[3 + 3 * s], w[4 + 3 * s], w[5 + 3 * s])).collect() }
}

struct Shape {
    name: &'static str,
    bits: usize,
    target: BinTarget,
    book: &'static [u8],
    tx: &'static [u8],
    qp: &'static [u8],
}

const C13: Shape = Shape {
    name: "c13",
    bits: 13,
    target: BinTarget::Classical128,
    book: include_bytes!("../artifacts/sem_vm/vp_c13.sembook"),
    tx: include_bytes!("../artifacts/sem_vm/tx_c13.txplan"),
    qp: include_bytes!("../artifacts/sem_vm/vp_c13.qpplan"),
};
const C17: Shape = Shape {
    name: "c17",
    bits: 17,
    target: BinTarget::Classical128,
    book: include_bytes!("../artifacts/sem_vm/vp_c17.sembook"),
    tx: include_bytes!("../artifacts/sem_vm/tx_c17.txplan"),
    qp: include_bytes!("../artifacts/sem_vm/vp_c17.qpplan"),
};
const C22: Shape = Shape {
    name: "c22",
    bits: 22,
    target: BinTarget::Classical128,
    book: include_bytes!("../artifacts/sem_vm/vp_c22.sembook"),
    tx: include_bytes!("../artifacts/sem_vm/tx_c22.txplan"),
    qp: include_bytes!("../artifacts/sem_vm/vp_c22.qpplan"),
};

const C16: Shape = Shape {
    name: "c16",
    bits: 16,
    target: BinTarget::Classical128,
    book: include_bytes!("../artifacts/sem_vm/vp_c16.sembook"),
    tx: include_bytes!("../artifacts/sem_vm/tx_c16.txplan"),
    qp: include_bytes!("../artifacts/sem_vm/vp_c16.qpplan"),
};
/// The off-code openings (`pcs_verify_kat.rs`, `off_code`): the c16 row, each case its own protocol
/// label and so its own program.
const OFF0: Shape = Shape {
    name: "offcode0",
    bits: 16,
    target: BinTarget::Classical128,
    book: include_bytes!("../artifacts/sem_vm/vp_offcode0.sembook"),
    tx: include_bytes!("../artifacts/sem_vm/tx_offcode0.txplan"),
    qp: include_bytes!("../artifacts/sem_vm/vp_offcode0.qpplan"),
};
const OFF33: Shape = Shape {
    name: "offcode33",
    bits: 16,
    target: BinTarget::Classical128,
    book: include_bytes!("../artifacts/sem_vm/vp_offcode33.sembook"),
    tx: include_bytes!("../artifacts/sem_vm/tx_offcode33.txplan"),
    qp: include_bytes!("../artifacts/sem_vm/vp_offcode33.qpplan"),
};

const Q13: Shape = Shape {
    name: "q13",
    bits: 13,
    target: BinTarget::Qrom128,
    book: include_bytes!("../artifacts/sem_vm/vp_q13.sembook"),
    tx: include_bytes!("../artifacts/sem_vm/tx_q13.txplan"),
    qp: include_bytes!("../artifacts/sem_vm/vp_q13.qpplan"),
};
const Q17: Shape = Shape {
    name: "q17",
    bits: 17,
    target: BinTarget::Qrom128,
    book: include_bytes!("../artifacts/sem_vm/vp_q17.sembook"),
    tx: include_bytes!("../artifacts/sem_vm/tx_q17.txplan"),
    qp: include_bytes!("../artifacts/sem_vm/vp_q17.qpplan"),
};
const Q18: Shape = Shape {
    name: "q18",
    bits: 18,
    target: BinTarget::Qrom128,
    book: include_bytes!("../artifacts/sem_vm/vp_q18.sembook"),
    tx: include_bytes!("../artifacts/sem_vm/tx_q18.txplan"),
    qp: include_bytes!("../artifacts/sem_vm/vp_q18.qpplan"),
};
/// The `2^27`-bit row, three stages, on an opening generated at run time (`generated_kat`).
const C27: Shape = Shape {
    name: "c27",
    bits: 27,
    target: BinTarget::Classical128,
    book: include_bytes!("../artifacts/sem_vm/vp_c27.sembook"),
    tx: include_bytes!("../artifacts/sem_vm/tx_c27.txplan"),
    qp: include_bytes!("../artifacts/sem_vm/vp_c27.qpplan"),
};
/// The same row on the opening inside the `tree 13` proof: the transcript resumes the sponge the
/// rest of that proof's verifier leaves (`tree_opening`).
const T13: Shape = Shape {
    name: "t13",
    bits: 27,
    target: BinTarget::Classical128,
    book: include_bytes!("../artifacts/sem_vm/vp_t13.sembook"),
    tx: include_bytes!("../artifacts/sem_vm/tx_t13.txplan"),
    qp: include_bytes!("../artifacts/sem_vm/vp_t13.qpplan"),
};
const SHAPES: [&Shape; 11] = [&C13, &C17, &C22, &C16, &OFF0, &OFF33, &Q13, &Q17, &Q18, &C27, &T13];

fn shape(name: &str) -> &'static Shape {
    SHAPES.into_iter().find(|s| s.name == name).unwrap()
}

/// An honest opening generated at run time (a row too large for the Lean data file): a random
/// table of the row's size, `n_claims` random claims, opened on a fresh transcript on `binpcs-kat/<name>`.
fn generated_kat(name: &str, bit_vars: usize, target: BinTarget, n_claims: usize, seed: u64) -> Kat {
    use dsig_field::rng::SplitMix64;
    let mut rng = SplitMix64::new(seed);
    let p = BinPcsParams::for_target(bit_vars, target).unwrap();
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

fn kat_of(proto: Vec<u8>, p: &BinPcsParams, root: &BinDigest, claims: &[(Vec<BinExt>, BinExt)], proof: &BinPcsProof,
    start: Option<([u64; 25], usize)>) -> Kat {
    Kat {
        proto,
        desc: p.descriptor_words().into_iter().flat_map(u64::to_le_bytes).collect(),
        root: root.to_vec(),
        claims: claims.iter().map(|(z, v)| (z.iter().flat_map(|e| e.to_bytes()).collect(), v.to_bytes().to_vec())).collect(),
        proof: proof.to_bytes(),
        start,
    }
}

/// The `sem_vm` proof of the recursive-tree book on a tree of depth `depth` (the bus profile's
/// `tree <depth>` workload), and the opening inside it: its `BinPcs` proof, claims and parameters,
/// and the aligned duplex state `pcs::verify_bound` resumes from (`SemVmProgram::binpcs_opening_input`).
fn tree_opening(depth: usize) -> (BinPcsParams, Kat, BinTranscript) {
    let (prog, e) = tree_run(depth);
    let proof = prog.prove_binpcs(&e, BinTarget::Classical128, [0x5a; 32]).unwrap();
    let (p, claims, state) = prog.binpcs_opening_input(&e.statement, BinTarget::Classical128, &proof).unwrap();
    let t = BinTranscript::from_aligned_state(state);
    let k = kat_of(Vec::new(), &p, &proof.opening.commitment.root, &claims, &proof.opening.pcs, Some((state, 0)));
    let bound = dsig_binfield::pcs::BoundStatement::new(&p, &proof.opening.commitment);
    dsig_binfield::pcs::verify_bound(&bound, &proof.opening.commitment, &claims, &proof.opening.pcs, &mut t.clone()).unwrap();
    (p, k, t)
}

/// The recursive-tree book run on a tree of depth `depth`.
fn tree_run(depth: usize) -> (SemVmProgram, SemExecution) {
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
    let e = prog.execute(0, root, 0, 1 << 40, [1, 2, 3, 4], arena).unwrap();
    (prog, e)
}

/// [`tree_opening`] for a proof whose verifier absorbs one thing more before the claim batch (on
/// both sides: the steps of `prove_plain_table_binpcs` and `binpcs_opening_input`, with the extra
/// absorb), so its opening is honest and starts at another byte of the rate.
fn tree_opening_moved(depth: usize) -> Kat {
    let (prog, e) = tree_run(depth);
    let target = BinTarget::Classical128;
    let tbl = prog.assemble_plain_table(&e, false).unwrap();
    let (layout, shape) = (tbl.layout, tbl.shape);
    let stmt_bytes = prog.statement_bytes(&e.statement, &shape);
    let mut t = BinTranscript::new(PROTOCOL_BINPCS);
    let mut sp = SlabProver::commit(layout.clone(), tbl.words, target, &stmt_bytes, &mut t).unwrap();
    let inner = prog.prove_transparent(&mut sp, &layout, &e.statement, &shape, &mut XofRng::from_seed([0x5a; 32]), &mut t).unwrap();
    t.absorb_header(b"moved", &[]);
    let opening = sp.open(&mut t).unwrap();

    let mut t = BinTranscript::new(PROTOCOL_BINPCS);
    let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, target, &stmt_bytes, &mut t).unwrap();
    prog.verify_transparent(&mut sv, &layout, &e.statement, &shape, &inner, &mut t).unwrap();
    t.absorb_header(b"moved", &[]);
    let claims = sv.opening_claims(&opening, &mut t).unwrap();
    let bound = dsig_binfield::pcs::BoundStatement::new(sv.params(), &opening.commitment);
    dsig_binfield::pcs::verify_bound(&bound, &opening.commitment, &claims, &opening.pcs, &mut t.clone()).unwrap();
    kat_of(Vec::new(), sv.params(), &opening.commitment.root, &claims, &opening.pcs, Some((*t.state(), 0)))
}

#[test]
#[ignore]
fn tree_opening_probe() {
    let d: usize = std::env::var("TREE_DEPTH").map(|x| x.parse().unwrap()).unwrap_or(13);
    let (p, k, _) = tree_opening(d);
    println!("tree {d}: bit_vars {} folds {:?} claims {} pos {} proof {} B", p.bit_vars, p.fold_schedule, k.claims.len(),
        k.start.unwrap().1, k.proof.len());
}

/// A digest as the program holds it: seven little-endian words, the seventh two bytes.
fn dwords(d: &BinDigest) -> [u64; 7] {
    let mut b = [0u8; 56];
    b[..BIN_DIGEST_BYTES].copy_from_slice(d);
    core::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
}

fn ext_of(w: &[u64]) -> BinExt {
    BinExt(core::array::from_fn(|i| GF2_64(w[i])))
}

/// The climb in the program's order, natively: one queue, a node per lane (the front item with its
/// partner, or with the next sibling), until a node of index `1`. The queue, and whether every
/// sibling was used.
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

/// One stage's advice: the opening's counts and lists, the stage's list (after stage 0), the queue,
/// and the folds of its fibers (the field half's values).
#[derive(Clone)]
struct StageAdvice {
    nbase: u64,
    next: u64,
    nsib: u64,
    syms: Vec<u64>,
    sibs: Vec<[u64; 7]>,
    queue: Vec<(u64, [u64; 7])>,
    list: Vec<u64>,
    folds: Vec<[u64; 5]>,
}

#[derive(Clone)]
struct Advice {
    stages: Vec<StageAdvice>,
    nonce: u64,
    /// The final codeword (`final_codeword`), the table the last stage's folds are checked against.
    fcw: Vec<[u64; 5]>,
    /// The field half's advice after it (`SemVmQueryPhase.AdvLay`): the codeword between its two
    /// chains, the combined lanes' prefixes, `sTab`, `tTab[j mod 5]` (`j < 12`), the claims' `W`
    /// terms, `sigma`, `P_low~(r_tail)`.
    field: Vec<[u64; 5]>,
    /// The statement digest's words (`SemVmQueryPhase.stmtDigest`).
    stmt: [u64; 4],
    /// A resumed transcript's starting sponge (`SemVmQueryPhase.spCell`).
    sponge: Option<[u64; 25]>,
}

/// `SemVmQueryPhase.stmtCell`: the even cell after the header and the nonce cell.
fn stmt_cell(qp: &QpPlan) -> usize {
    (qp.hdr + 4 * qp.stages.len() + 2) / 2 * 2
}

/// `SemVmQueryPhase.spCell`: a resumed transcript's sponge, from the cell after the digest's two.
fn sp_cell(qp: &QpPlan) -> usize {
    stmt_cell(qp) + 2
}

/// `SemVmQueryPhase.stmtDigest`: TurboSHAKE256 (domain `0x2E`, 32 bytes) of the starting sponge's
/// words (a resumed transcript only), the root, six zero bytes, and per claim its point's and
/// value's bytes; as four little-endian words.
fn stmt_digest(k: &Kat) -> [u64; 4] {
    let mut m: Vec<u8> = k.start.map_or(Vec::new(), |(st, _)| st.iter().flat_map(|w| w.to_le_bytes()).collect());
    m.extend_from_slice(&k.root);
    m.extend_from_slice(&[0; 6]);
    for (z, v) in &k.claims {
        m.extend_from_slice(z);
        m.extend_from_slice(v);
    }
    let mut out = [0u8; 32];
    dsig_field::keccak::turboshake256(&m, dsig_field::keccak::DOMAIN_SEM_STATEMENT, &mut out);
    core::array::from_fn(|i| u64::from_le_bytes(out[8 * i..8 * i + 8].try_into().unwrap()))
}

/// The fixed-count fields of a proof have the row's counts: otherwise there is no advice of the
/// row's layout (the stream's positions and the program's stages are the row's).
fn encodable(pf: &BinPcsProof, p: &BinPcsParams, k: &Kat, n_claims: usize) -> bool {
    k.claims.len() == n_claims
        && k.claims.iter().all(|(z, _)| z.len() == 40 * p.bit_vars)
        && pf.lane_evals.len() == n_claims
        && pf.sumcheck.len() == p.word_vars
        && pf.fold_terms.len() == p.total_folds()
        && pf.inner_roots.len() + 1 == p.fold_schedule.len()
        && pf.final_coeffs.len() == (1 << p.final_vars) + 1
        && pf.openings.len() == p.fold_schedule.len()
}

/// The fold challenges of a replay's coins.
fn fold_challenges(native: &[Vec<u64>], p: &BinPcsParams) -> Vec<(BinExt, BinExt)> {
    (0..p.total_folds()).map(|i| (ext_of(&native[2 + 2 * i]), ext_of(&native[3 + 2 * i]))).collect()
}

/// Per stage, the folds of its fibers (`OpenedFibers::rebuild`; a stage's are the elided symbols of
/// the next, the last stage's the last folds).
fn stage_folds(p: &BinPcsParams, pf: &BinPcsProof, qs: &[u64], fc: &[(BinExt, BinExt)]) -> Option<Vec<Vec<BinExt>>> {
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

fn ext_words(f: &BinExt) -> [u64; 5] {
    core::array::from_fn(|i| f.0[i].0)
}

/// The honest prover's advice for proof `pf` at the stage-0 list `qs`, with the folds `folds` and
/// the final codeword `fcw`.
fn advice(qp: &QpPlan, pf: &BinPcsProof, qs: &[u64], folds: &[Vec<BinExt>], fcw: &[BinExt], field: Vec<[u64; 5]>, stmt: [u64; 4],
    sponge: Option<[u64; 25]>) -> Advice {
    let mut stages = Vec::new();
    let mut prev: Vec<u64> = qs.to_vec();
    for (s, &(k, h, _)) in qp.stages.iter().enumerate() {
        let op = &pf.openings[s];
        let w = 1usize << k;
        let fw = |f: &BinExt| -> [u64; 5] { core::array::from_fn(|i| f.0[i].0) };
        let (syms, list, leaves): (Vec<u64>, Vec<u64>, Vec<(u64, BinDigest)>) = if s == 0 {
            let base: Vec<u64> = op.base_fibers.iter().map(|x| x.0).collect();
            let leaves = qs.iter().enumerate().map(|(j, &q)| {
                let f: Vec<GF2_64> = (0..w).map(|t| GF2_64(base.get(j * w + t).copied().unwrap_or(0))).collect();
                (q, hash_leaf_gf64(0, q, &f))
            }).collect();
            (base, Vec::new(), leaves)
        } else {
            let mut nq: Vec<u64> = prev.iter().map(|&x| x >> k).collect();
            nq.dedup();
            let (mut pp, mut ep) = (0, 0);
            let leaves = nq.iter().map(|&q| {
                let f: Vec<BinExt> = (0..w as u64).map(|t| {
                    if pp < prev.len() && prev[pp] == (q << k) + t {
                        pp += 1;
                        folds[s - 1].get(pp - 1).copied().unwrap_or(BinExt::ZERO)
                    } else {
                        ep += 1;
                        op.ext_fibers.get(ep - 1).copied().unwrap_or(BinExt::ZERO)
                    }
                }).collect();
                (q, hash_leaf_ext(s as u64, q, &f))
            }).collect();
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
            syms,
            sibs: op.siblings.iter().map(dwords).collect(),
            queue: queue.iter().map(|(n, d)| (*n, dwords(d))).collect(),
            list,
            folds: folds[s].iter().map(fw).collect(),
        });
    }
    Advice { stages, nonce: pf.pow_nonce, fcw: fcw.iter().map(ext_words).collect(), field, stmt, sponge }
}

/// The arena: the transcript's, then the header cells and the lists (`SemVmQueryPhase.qpHdr`).
fn lay_out(mut a: Vec<u64>, qp: &QpPlan, adv: &Advice) -> Vec<u64> {
    let n = qp.stages.len();
    assert_eq!(a.len(), 2 * qp.hdr, "the header follows the transcript's arena");
    let dc = stmt_cell(qp);
    a.resize(2 * (dc + 2), 0);
    a[2 * dc..2 * dc + 4].copy_from_slice(&adv.stmt);
    if let Some(st) = adv.sponge {
        let c = sp_cell(qp);
        a.resize(2 * (c + 13), 0);
        a[2 * c..2 * c + 25].copy_from_slice(&st);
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
        let p_sib = alloc(&mut a, &st.sibs.iter().flat_map(|d| d.iter().copied().chain([0])).collect::<Vec<_>>());
        let p_q = alloc(&mut a, &st.queue.iter().flat_map(|(n, d)| [*n].into_iter().chain(d.iter().copied())).collect::<Vec<_>>());
        let p_l = if st.list.is_empty() { 0 } else { alloc(&mut a, &st.list.iter().flat_map(|&q| [q, 0]).collect::<Vec<_>>()) };
        let p_f = alloc(&mut a, &st.folds.iter().flat_map(|f| f.iter().copied().chain([0])).collect::<Vec<_>>());
        let h = 2 * (qp.hdr + 4 * s);
        a[h..h + 8].copy_from_slice(&[st.nbase, st.next, st.nsib, p_sib, p_sym, p_q, p_l, p_f]);
    }
    let p_fc = alloc(&mut a, &adv.fcw.iter().chain(&adv.field).flat_map(|f| f.iter().copied().chain([0])).collect::<Vec<_>>());
    a[2 * (qp.hdr + 4 * n)] = adv.nonce;
    a[2 * (qp.hdr + 4 * n) + 1] = p_fc;
    a.resize(a.len() + 64, 0);
    a
}


fn bitrev(x: usize, bits: usize) -> usize {
    (0..bits).fold(0, |acc, i| if (x >> i) & 1 == 1 { acc | 1 << (bits - 1 - i) } else { acc })
}

/// The final codeword after the first chain's `A = vars / 2` layers (`fcLayer`'s order), laid out
/// as the second chain reads it (`SemVmQueryPhase.fcaSrc`): array index
/// `τ'' + β 2^A + g 2^(A + r)` at `(β 2^A + τ'') 2^B + bitRev(g, B)`.
fn fc_mid(p: &BinPcsParams, fin: &[BinExt], subs: &Subspaces) -> Vec<BinExt> {
    let vars = p.final_vars + 1;
    let df = p.final_vars + p.log_inv_rate;
    let r = df - vars;
    let (a, b) = (vars / 2, vars - vars / 2);
    let n = 1usize << df;
    let mut cur: Vec<BinExt> = (0..n)
        .map(|i| fin.get(bitrev(i >> r, vars)).copied().unwrap_or(BinExt::ZERO))
        .collect();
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

/// The field half's advice for proof `pf` (claims of `k`, the replay's coins `native`):
/// `SemVmQueryPhase.AdvLay`'s tables, computed natively.
fn field_advice(p: &BinPcsParams, pf: &BinPcsProof, k: &Kat, native: &[Vec<u64>], subs: &Subspaces) -> Vec<[u64; 5]> {
    let ext40 = |b: &[u8]| BinExt::from_bytes(b.try_into().unwrap());
    let tf = p.total_folds();
    let eta = ext_of(&native[0]);
    let alpha = ext_of(&native[1]);
    let rp: Vec<BinExt> = (0..p.word_vars)
        .map(|t| if t < tf { ext_of(&native[2 + 2 * t]) } else { ext_of(&native[2 + 2 * tf + (t - tf)]) })
        .collect();
    let mut out: Vec<BinExt> = fc_mid(p, &pf.final_coeffs, subs);
    // the combined lanes' prefixes
    let mut c = [BinExt::ZERO; 64];
    let mut ep = BinExt::ONE;
    for lanes in &pf.lane_evals {
        for u in 0..64 {
            c[u] ^= ep * lanes[u];
        }
        out.extend_from_slice(&c);
        ep *= eta;
    }
    // `frobCoeffs`' tables (`RingFrobCoeffs::new`)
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
    // the claims' `W` terms
    let fc = RingFrobCoeffs::new(&pows);
    let mut ep = BinExt::ONE;
    for (z, _) in &k.claims {
        let zs: Vec<BinExt> = z.chunks(40).map(ext40).collect();
        out.push(fc.eval(&rp, &zs[6..], ep));
        ep *= eta;
    }
    // `sigma`: row `k` holds bit `k` of each combined lane
    let mut sig = BinExt::ZERO;
    let mut ap = BinExt::ONE;
    for kk in 0..320 {
        let row = (0..64).fold(0u64, |w, u| w | (((c[u].0[kk / 64].0 >> (kk % 64)) & 1) << u));
        sig ^= ap * BinExt::from_gf64(GF2_64(row));
        ap *= alpha;
    }
    out.push(sig);
    // `P_low~(r_tail) = Σ_c fin_c Π_(t ∈ c) r_t`
    let mut v: Vec<BinExt> = pf.final_coeffs[..1 << p.final_vars].to_vec();
    for t in 0..p.final_vars {
        v = (0..v.len() / 2).map(|j| v[2 * j] ^ (rp[tf + t] * v[2 * j + 1])).collect();
    }
    out.push(v[0]);
    out.iter().map(ext_words).collect()
}

/// The lanes of the field half's regions: the codeword's two chains, the claims, `W`, `frobCoeffs`,
/// `sigma`, `P_low~(r_tail)` and the end (`SemVmQueryPhase.vpBook`).
fn field_lanes(p: &BinPcsParams, k_claims: usize) -> [usize; 8] {
    let vars = p.final_vars + 1;
    let r = p.log_inv_rate - 1;
    let (a, b) = (vars / 2, vars - vars / 2);
    [1 << (r + b), 1 << (r + a), k_claims, 40 * k_claims, 1, 5, 1 << (p.final_vars - p.final_vars.min(4)), 1]
}

/// A case of a shape: the program, the transcript's plan, the query phase's plan, the proof, its
/// stream's arena and the honest prover's advice.
struct Run {
    prog: SemVmProgram,
    qp: QpPlan,
    tx_arena: Vec<u64>,
    adv: Advice,
}

fn the_case(sh: &Shape, k: &Kat, honest_folds: Option<&[Vec<BinExt>]>) -> Option<(Run, BinPcsProof, Vec<u64>)> {
    let p = BinPcsParams::for_target(sh.bits, sh.target).unwrap();
    let pf = BinPcsProof::from_bytes(&k.proof)?;
    let plan: TxPlan = tx_plan(sh.tx);
    let n_claims = reference(sh).claims.len();
    if !encodable(&pf, &p, k, n_claims) {
        return None;
    }
    let qp = qp_plan(sh.qp);
    assert_eq!(qp.pow_bits, p.pow_bits as usize);
    let (stream, native) = replay(k, &p);
    let qs = queries(&sampled(&native, &plan));
    let fc = fold_challenges(&native, &p);
    let folds = stage_folds(&p, &pf, &qs.s, &fc).or_else(|| honest_folds.map(<[_]>::to_vec)).expect("folds");
    let subs = Subspaces::coset(p.word_vars + p.log_inv_rate, p.word_vars + 1);
    let fcw = if pf.final_coeffs.len() == (1 << p.final_vars) + 1 { final_codeword(&p, &pf.final_coeffs, &subs) } else { Vec::new() };
    let field = field_advice(&p, &pf, k, &native, &subs);
    let adv = advice(&qp, &pf, &qs.s, &folds, &fcw, field, stmt_digest(k), k.start.map(|(st, _)| st));
    let prog = SemVmProgram::from_lean_book_bytes(sh.book).unwrap();
    Some((Run { prog, qp, tx_arena: arena(&stream, &plan, &qs), adv }, pf, qs.s))
}

/// A shape's reference opening: the honest one, or for an off-code label its only case; for the
/// `2^27`-bit shapes, generated once per process (`c27` a fresh opening, `t13` the opening inside
/// the `tree 13` proof).
fn reference(sh: &Shape) -> Kat {
    static C27: std::sync::OnceLock<Kat> = std::sync::OnceLock::new();

    match sh.name {
        "offcode0" => kat_case(sh.name, "hit"),
        "offcode33" => kat_case(sh.name, "missed"),
        "c27" => C27.get_or_init(|| generated_kat("c27", 27, BinTarget::Classical128, 1, 27)).clone(),
        "t13" => t13().0.clone(),
        n => kat(n),
    }
}

/// The opening inside the `tree 13` proof and the transcript `pcs::verify` starts from there.
fn t13() -> &'static (Kat, BinTranscript) {
    static T13: std::sync::OnceLock<(Kat, BinTranscript)> = std::sync::OnceLock::new();
    T13.get_or_init(|| {
        let (_, k, t) = tree_opening(13);
        (k, t)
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
    for sh in [&C13, &C17, &C22, &C16, &OFF33, &Q13, &Q17, &Q18] {
        let (r, pf, qs) = honest(sh);
        let e = exec(&r.prog, lay_out(r.tx_arena.clone(), &r.qp, &r.adv));
        assert_eq!(e.statement.outcome, SemOutcome::Ok, "{}", sh.name);
        // A leaf lane per queried fiber, a climb lane per Merkle node.
        let mut want = Vec::new();
        for (s, st) in r.adv.stages.iter().enumerate() {
            let leaves = if s == 0 { qs.len() } else { st.list.len() };
            want.push(leaves);
            want.push(st.queue.len() - leaves);
            assert_eq!(st.nsib as usize, pf.openings[s].siblings.len());
        }
        want.extend(field_lanes(&BinPcsParams::for_target(sh.bits, sh.target).unwrap(), pf.lane_evals.len()));
        assert_eq!(e.statement.settled_root, r.adv.stmt, "{}: the statement is the root and the claims", sh.name);
        assert_eq!(e.activation_counts[3..], want[..], "{}", sh.name);
        println!("{}: leaf / climb lanes per stage {:?}", sh.name, want);
    }
}

/// Every known-answer opening the model refuses in the query phase (`merkle:0`, `merkle:1`,
/// `shape`) traps; the fixed-count `shape` cases have no advice of the row's layout, and a
/// descriptor that is not the row's traps in the transcript.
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

/// The honest c13 run proves; each check refuses a forgery that is consistent everywhere else and
/// that the book without the check runs to the end and proves. A queue read by position means the
/// queue item the check pinned: a leaf item and a node item that are not the hash of what they
/// claim are each refused at that item's check.
#[test]
fn query_phase_run_proves_and_each_check_refuses_its_forgery() {
    let (r, pf, qs) = honest(&C13);
    let a0 = lay_out(r.tx_arena.clone(), &r.qp, &r.adv);
    let e = exec(&r.prog, a0.clone());
    assert_eq!(e.statement.outcome, SemOutcome::Ok);
    prove_verify(&r.prog, &e, "").unwrap();
    let k = 1usize << r.qp.stages[0].0;
    let h = r.qp.stages[0].1;
    let mut forgeries: Vec<(&str, Advice, &[u8])> = Vec::new();
    // 1. A base word changed, the queue's leaf item still the honest digest (and the climb above it);
    // its fold changes too, so the book without the check is the one without the leaf and fold checks.
    let mut adv = r.adv.clone();
    adv.stages[0].syms[3 * k] ^= 1;
    forgeries.push(("leaf", adv, include_bytes!("../artifacts/sem_vm/vp_c13_noleaf.sembook")));
    // 2. The first sibling changed, the queue still the honest one.
    let mut adv = r.adv.clone();
    adv.stages[0].sibs[0][2] ^= 1 << 9;
    forgeries.push(("climb", adv, include_bytes!("../artifacts/sem_vm/vp_c13_noclimb.sembook")));
    // 3. The base count one short, the words all there.
    let mut adv = r.adv.clone();
    adv.stages[0].nbase -= 1;
    forgeries.push(("count", adv, include_bytes!("../artifacts/sem_vm/vp_c13_nocount.sembook")));
    // 4. One sibling more than the climb uses.
    let mut adv = r.adv.clone();
    adv.stages[0].sibs.push([5; 7].map(|x: u64| x & 0xFFFF));
    adv.stages[0].nsib += 1;
    forgeries.push(("sib", adv, include_bytes!("../artifacts/sem_vm/vp_c13_nosib.sembook")));
    // 5. A nonzero nonce at a row without grinding.
    let mut adv = r.adv.clone();
    adv.nonce = 1;
    forgeries.push(("nonce", adv, include_bytes!("../artifacts/sem_vm/vp_c13_nononce.sembook")));
    for (what, adv, without) in forgeries {
        let a = lay_out(r.tx_arena.clone(), &r.qp, &adv);
        assert_ne!(a, a0, "{what}");
        assert_eq!(exec(&r.prog, a.clone()).statement.outcome, SemOutcome::Trap, "{what}: the program refuses it");
        let weak = SemVmProgram::from_lean_book_bytes(without).unwrap();
        let w = exec(&weak, a);
        assert_eq!(w.statement.outcome, SemOutcome::Ok, "{what}: without the check the forgery runs");
        prove_verify(&weak, &w, "").unwrap_or_else(|x| panic!("{what}: and proves: {x}"));
    }
    // The leaf forgery's queue is the honest one: the model's verdict on the forged opening is
    // `merkle:0`, so the book without the leaf check accepts what the model refuses.
    let mut forged = pf.clone();
    forged.openings[0].base_fibers[3 * k] ^= GF2_64(1);
    let leaves: Vec<(u64, BinDigest)> = qs.iter().enumerate()
        .map(|(j, &q)| (q, hash_leaf_gf64(0, q, &forged.openings[0].base_fibers[j * k..(j + 1) * k]))).collect();
    let (queue, used) = queue_climb(0, h, &leaves, &forged.openings[0].siblings);
    assert!(used);
    assert_ne!(queue.last().unwrap().1[..], kat("c13").root[..], "the forged opening misses the root");
    // A changed advice word after the run is refused by the arena link.
    let mut e2 = e.clone();
    let i = 2 * r.qp.hdr + 8 + 64;
    assert!(i < e2.arena_words.len());
    e2.arena_words[i] ^= 1;
    let err = prove_verify(&r.prog, &e2, "").expect_err("the changed word is refused");
    assert!(err.contains("arena") || err.contains("Arena"), "{err}");
    prove_verify(&r.prog, &e2, "arena").expect("without the arena link the changed word verifies");
}

/// A later stage's list and sent-symbol count are the ones the leaf lanes derive: a list entry
/// changed and a count one short (the symbols all there) each trap; the count forgery runs and
/// proves without the count checks.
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

/// The field half: every fiber's fold is checked, the last stage's against the final codeword.
/// The off-code opening the model refuses with `finalpoly` traps, and runs and proves under the book
/// without the fold check; its twin that misses the off-code fiber is accepted (the honest test). A
/// codeword entry no query reads, changed, is refused by the codeword table's check alone.
#[test]
fn query_phase_final_codeword() {
    assert_eq!(verdict("offcode0/hit"), "finalpoly");
    assert_eq!(verdict("offcode33/missed"), "ok");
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

/// The field half's advice is pinned: one entry of each table changed (the rest the honest
/// advice) traps, and runs and proves under the book with every field check off. Each entry is
/// checked by the one lane that computes it, and read only by later lanes.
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
    for (what, i) in [("between the codeword's chains", 3), ("combined lanes", comb + 64 * (kc - 1) + 5),
        ("sTab", s_tab + 7), ("tTab", t_tab + 9), ("W", w_at), ("sigma", w_at + kc), ("P_low", w_at + kc + 1)] {
        let mut adv = r.adv.clone();
        adv.field[i][1] ^= 1;
        let a = lay_out(r.tx_arena.clone(), &r.qp, &adv);
        assert_eq!(exec(&r.prog, a.clone()).statement.outcome, SemOutcome::Trap, "{what}: refused");
        let w = exec(&weak, a);
        assert_eq!(w.statement.outcome, SemOutcome::Ok, "{what}: without the field checks it runs");
        prove_verify(&weak, &w, "").unwrap_or_else(|x| panic!("{what}: and proves: {x}"));
    }
}

/// **Every known-answer case gets the model's verdict.** A case with advice of the program's
/// layout (the proof decodes, and its fixed counts and the claims' count and lengths are the row's)
/// runs to `Ok` exactly when `Dsig.Spine.BinPcsVerify.verifyDescriptor` accepts it; a case without
/// one is one the model refuses with `decode`, `claims` or `shape`.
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

/// The field checks refuse on their own: with the query phase not run, every c13 case the model
/// refuses with `ringswitch` or `sumcheck` traps and the honest one runs; with the column and
/// sum-check checks off as well, those cases run. (These two books leave the query phase's regions
/// without lanes, which the prover does not take; the runs are executions, not proofs.)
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

/// The statement: an accepting run's root is the digest of the commitment root and the claims,
/// computed from the words the transcript absorbed; a digest cell that is not it traps, and the
/// statement of another opening's run differs.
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

/// Counts and times of the verifier program at each shape (`VP_SHAPES`, default `c13,c17,c22`; run
/// with `-- --ignored --nocapture`, and `--features dsig-field/opcount` for the operation counts).
#[test]
#[ignore]
fn query_phase_measure() {
    use dsig_field::opcount::{snapshot, OPS};
    let delta = |b: [u64; OPS.len()]| {
        let a = snapshot();
        OPS.iter().zip(b.iter().zip(a)).map(|(op, (b, a))| format!("{op:?}={}", a - b)).collect::<Vec<_>>().join(" ")
    };
    let names = std::env::var("VP_SHAPES").unwrap_or_else(|_| "c13,c17,c22".into());
    for sh in names.split(',').map(shape) {
        let (r, _, _) = honest(sh);
        let e = exec(&r.prog, lay_out(r.tx_arena.clone(), &r.qp, &r.adv));
        let table = r.prog.assemble_plain_table(&e, false).unwrap();
        let layout = &table.layout;
        println!("=== vp {} activations {:?} arena_words {}", sh.name, e.activation_counts, e.arena_words.len());
        println!("table logical 2^{} committed 2^{} data_bits {} pieces {}", layout.bit_vars(), layout.committed_vars(), layout.committed_data_bits(), layout.pieces());
        for (si, s) in layout.segments().iter().enumerate() {
            println!("  seg {:<10} 2^{} pieces {}", s.name, s.vars, layout.segment_pieces(dsig_slab::SegId(si)));
        }
        for (ri, rg) in r.prog.regions.iter().enumerate() {
            let live = rg.field.as_ref().map_or(String::new(), |f| format!(" body {} slots {} of {} at {}", f.body_words, f.live_slots, f.system.num_slots(), f.slot_base));
            assert!(rg.field.as_ref().is_none_or(|f| f.body_words == rg.ret0_word + 1), "the body ends at ret0");
            println!("  region {ri:>2} {:<22} lanes {:>6} words {:>6} and_rows {:>6} field_rows {:>4} ports: arena {:>3} exec {:>2} adj {:>2} static {:>2} hashal {:>2}{live}",
                rg.name, e.activation_counts.get(ri).copied().unwrap_or(0), rg.system.word_count, rg.system.num_rows(),
                rg.field.as_ref().map_or(0, |f| f.system.num_rows()), rg.arena_ports.len(), rg.exec_ports.len(),
                rg.adj_ports.len(), rg.static_ports.len(), rg.effects.iter().filter(|x| matches!(x, SemEffect::HashAl { .. })).count());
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
        // Counted here: the digest printed below hashes the proof's bytes, which is not the verifier's work.
        let ops_v = delta(b);
        let pb = proof.to_bytes();
        let i = &proof.inner;
        let opt = |x: Option<Vec<u8>>| x.map_or(0, |v| v.len());
        println!(
            "proof parts: opening {} (batch {}, pcs {}) entry {} regions {} fields {} arena_link {} exec_link {} wide_exec {} adjacent {} perm {} aligned {} wiring {}",
            proof.opening.to_bytes().len(),
            opt(proof.opening.batch.as_ref().map(|b| b.to_bytes())),
            proof.opening.pcs.to_bytes().len(),
            i.entry.to_bytes().len(),
            i.regions.to_bytes().len(),
            i.fields.iter().map(|x| x.to_bytes().len()).sum::<usize>(),
            opt(i.arena_link.as_ref().map(|x| x.to_bytes())),
            i.exec_link.to_bytes().len(),
            i.wide_exec_links.iter().map(|x| x.to_bytes().len()).sum::<usize>(),
            opt(i.adjacent.as_ref().map(|x| x.to_bytes())),
            opt(i.perm.as_ref().map(|x| x.to_bytes())),
            opt(i.aligned.as_ref().map(|x| x.to_bytes())),
            i.wiring.to_bytes().len()
        );
        let mut dg = [0u8; 8];
        dsig_field::keccak::turboshake256(&pb, 0x01, &mut dg);
        println!("proof {} B (opening {} B), digest {}", pb.len(), proof.opening.to_bytes().len(),
            dg.iter().map(|b| format!("{b:02x}")).collect::<String>());
        println!("prove ops: {ops_p}");
        println!("verify ops: {ops_v}");
        println!("prove_ms {tp:.1} verify_ms {tv:.2}");
    }
}

/// The claims of a case as field values.
fn claims_of(k: &Kat) -> Vec<(Vec<BinExt>, BinExt)> {
    let e = |b: &[u8]| BinExt::from_bytes(b.try_into().unwrap());
    k.claims.iter().map(|(z, v)| (z.chunks(40).map(e).collect(), e(v))).collect()
}

/// One tampered proof per refusal class the query phase and the field checks own: a lane value,
/// a round message, a stage-0 fiber, a later stage's sent fiber, a sibling, the final polynomial.
fn tampered(pf: &BinPcsProof) -> Vec<(&'static str, BinPcsProof)> {
    let last = pf.openings.len() - 1;
    let edits: [(&'static str, fn(&mut BinPcsProof, usize)); 6] = [
        ("lane", |p, _| p.lane_evals[0][7] ^= BinExt::ONE),
        ("round", |p, _| p.sumcheck[2][1] ^= BinExt::ONE),
        ("fiber0", |p, _| p.openings[0].base_fibers[5] ^= GF2_64(1)),
        ("fiber_later", |p, l| p.openings[l].ext_fibers[1] ^= BinExt::ONE),
        ("sibling", |p, _| p.openings[1].siblings[0][3] ^= 1),
        ("final", |p, _| p.final_coeffs[7] ^= BinExt::ONE),
    ];
    edits.into_iter().map(|(what, f)| {
        let mut p = pf.clone();
        f(&mut p, last);
        (what, p)
    }).collect()
}

/// Run a shape's program on its honest opening and on each tampered one: the honest one is
/// accepted with a leaf lane per queried fiber and a climb lane per node, and its statement is
/// `stmt_digest`; each tampered one is refused by `oracle` (the Rust verifier) and traps.
fn accept_and_refuse(sh: &Shape, oracle: impl Fn(&Kat, &BinPcsProof) -> bool) {
    let (r, pf, qs) = honest(sh);
    let e = exec(&r.prog, lay_out(r.tx_arena.clone(), &r.qp, &r.adv));
    assert_eq!(e.statement.outcome, SemOutcome::Ok, "{}", sh.name);
    let k0 = reference(sh);
    assert_eq!(e.statement.settled_root, stmt_digest(&k0), "{}", sh.name);
    let p = BinPcsParams::for_target(sh.bits, sh.target).unwrap();
    assert_eq!(p.fold_schedule.len(), 3, "a three-stage row");
    let mut want = Vec::new();
    for (s, st) in r.adv.stages.iter().enumerate() {
        let leaves = if s == 0 { qs.len() } else { st.list.len() };
        want.push(leaves);
        want.push(st.queue.len() - leaves);
    }
    want.extend(field_lanes(&p, pf.lane_evals.len()));
    assert_eq!(e.activation_counts[3..], want[..], "{}", sh.name);
    println!("{}: leaf / climb / field lanes {:?}", sh.name, want);
    let hf: Vec<Vec<BinExt>> = r.adv.stages.iter().map(|s| s.folds.iter().map(|f| ext_of(f)).collect()).collect();
    for (what, bad) in tampered(&pf) {
        assert!(!oracle(&k0, &bad), "{}: {what}: the Rust verifier refuses it", sh.name);
        let mut k = k0.clone();
        k.proof = bad.to_bytes();
        let (r, _, _) = the_case(sh, &k, Some(&hf)).expect("encodable");
        let e = exec(&r.prog, lay_out(r.tx_arena, &r.qp, &r.adv));
        assert_eq!(e.statement.outcome, SemOutcome::Trap, "{}: {what} traps", sh.name);
    }
}

/// **The `2^27`-bit row** (`Classical128`, folds `[6, 3, 3]`, 117 queries, the first three-stage row
/// the program runs): an opening generated at run time is accepted, and each tampered opening
/// `pcs::verify` refuses traps. The book (`vp_c27`) is emitted by `SemVmQueryPhase.emitQpArtifacts`.
#[test]
fn verifier_program_at_the_2_27_row() {
    accept_and_refuse(&C27, |k, pf| {
        let p = BinPcsParams::for_target(27, BinTarget::Classical128).unwrap();
        let root: BinDigest = k.root.clone().try_into().unwrap();
        dsig_binfield::pcs::verify(&p, &dsig_binfield::BinCommitment { root }, &claims_of(k), pf, &mut BinTranscript::new(&k.proto)).is_ok()
    });
}

/// **The opening inside a `sem_vm` proof** (`tree 13`, its table `2^27` bits): the program starts
/// from the sponge the rest of the proof's verifier leaves (`binpcs_opening_input`), which is part
/// of its statement; the honest opening is accepted, each tampered one refused by `pcs::verify` from
/// that sponge traps, and a run whose sponge words differ (the digest recomputed to match) traps.
#[test]
fn verifier_program_on_the_opening_of_a_sem_vm_proof() {
    let t = &t13().1;
    accept_and_refuse(&T13, |k, pf| {
        let p = BinPcsParams::for_target(27, BinTarget::Classical128).unwrap();
        let root: BinDigest = k.root.clone().try_into().unwrap();
        dsig_binfield::pcs::verify(&p, &dsig_binfield::BinCommitment { root }, &claims_of(k), pf, &mut t.clone()).is_ok()
    });
    let (r, _, _) = honest(&T13);
    let mut adv = r.adv.clone();
    let mut k = reference(&T13);
    let (mut st, pos) = k.start.unwrap();
    st[4] ^= 1 << 17;
    k.start = Some((st, pos));
    adv.sponge = Some(st);
    adv.stmt = stmt_digest(&k);
    assert_ne!(adv.stmt, r.adv.stmt, "the sponge is in the statement");
    let e = exec(&r.prog, lay_out(r.tx_arena.clone(), &r.qp, &adv));
    assert_eq!(e.statement.outcome, SemOutcome::Trap, "another starting sponge draws other challenges");
}

/// **The position the opening starts at is the program's**: the byte of the rate at which the
/// transcript resumes is a constant of the book (`SemVmQueryPhase.vpShapes`, `TxStart.resume`), and
/// the program refuses an honest opening that starts at another one. Here the same `tree 13` proof
/// is made with one more absorb before the claim batch; `pcs::verify` accepts its opening from
/// the sponge that proof's verifier leaves, and the program, given that sponge, traps.
#[test]
fn verifier_program_refuses_an_opening_at_another_position() {
    let at = t13().0.start.unwrap().1;
    let k = tree_opening_moved(13);
    let moved = k.start.unwrap().1;
    assert_ne!(moved, at, "the extra absorb moves the position");
    println!("the book's position {at}, this opening's {moved}");
    let (r, _, _) = the_case(&T13, &k, None).expect("encodable");
    let e = exec(&r.prog, lay_out(r.tx_arena, &r.qp, &r.adv));
    assert_eq!(e.statement.outcome, SemOutcome::Trap, "an opening that starts at another byte of the rate");
}
