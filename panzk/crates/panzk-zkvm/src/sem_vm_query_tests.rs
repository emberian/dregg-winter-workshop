//! The `BinPcs` verifier's query phase as a `sem_vm` program (Lean `SemVmQueryPhase`, the
//! hash-bound part), run after the transcript on the known-answer openings of
//! `dsig-binfield/src/pcs_verify_kat.rs`: the program accepts the honest openings and traps on every
//! opening the model (`Dsig.Spine.BinPcsVerify.queryPhase`) refuses with `merkle:0`, `merkle:1` or
//! `shape`; each check's refusal is shown to be that check's by the book without it.

use super::tests::prove_verify;
use super::transcript_tests::{arena, kat, kat_case, queries, replay, sampled, tx_plan, Kat, TxPlan};
use super::*;
use dsig_binfield::merkle::{hash_leaf_ext, hash_leaf_gf64};
use dsig_binfield::pcs::{OpenedFibers, Subspaces};
use dsig_binfield::{BinExt, BinPcsParams, BinPcsProof, GF2_64};
use dsig_field::keccak::{hash_node, Digest};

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
    book: &'static [u8],
    tx: &'static [u8],
    qp: &'static [u8],
}

const C13: Shape = Shape {
    name: "c13",
    bits: 13,
    book: include_bytes!("../artifacts/sem_vm/vp_c13.sembook"),
    tx: include_bytes!("../artifacts/sem_vm/tx_c13.txplan"),
    qp: include_bytes!("../artifacts/sem_vm/vp_c13.qpplan"),
};
const C17: Shape = Shape {
    name: "c17",
    bits: 17,
    book: include_bytes!("../artifacts/sem_vm/vp_c17.sembook"),
    tx: include_bytes!("../artifacts/sem_vm/tx_c17.txplan"),
    qp: include_bytes!("../artifacts/sem_vm/vp_c17.qpplan"),
};
const C22: Shape = Shape {
    name: "c22",
    bits: 22,
    book: include_bytes!("../artifacts/sem_vm/vp_c22.sembook"),
    tx: include_bytes!("../artifacts/sem_vm/tx_c22.txplan"),
    qp: include_bytes!("../artifacts/sem_vm/vp_c22.qpplan"),
};

fn shape(name: &str) -> &'static Shape {
    [&C13, &C17, &C22].into_iter().find(|s| s.name == name).unwrap()
}

/// A digest as the program holds it: seven little-endian words, the seventh two bytes.
fn dwords(d: &Digest) -> [u64; 7] {
    let mut b = [0u8; 56];
    b[..50].copy_from_slice(d);
    core::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
}

fn ext_of(w: &[u64]) -> BinExt {
    BinExt(core::array::from_fn(|i| GF2_64(w[i])))
}

/// The climb in the program's order, natively: one queue, a node per lane (the front item with its
/// partner, or with the next sibling), until a node of index `1`. The queue, and whether every
/// sibling was used.
fn queue_climb(h: usize, leaves: &[(u64, Digest)], sibs: &[Digest]) -> (Vec<(u64, Digest)>, bool) {
    let mut q: Vec<(u64, Digest)> = leaves.iter().map(|&(i, d)| ((1u64 << h) + i, d)).collect();
    let (mut hp, mut sp) = (0, 0);
    while hp < q.len() {
        let (n, d) = q[hp];
        let node = if hp + 1 < q.len() && q[hp + 1].0 == n ^ 1 {
            hp += 2;
            hash_node(&d, &q[hp - 1].1)
        } else {
            let Some(s) = sibs.get(sp) else { break };
            sp += 1;
            hp += 1;
            if n % 2 == 0 { hash_node(&d, s) } else { hash_node(s, &d) }
        };
        q.push((n >> 1, node));
        if n >> 1 == 1 {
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
}

/// The fixed-count fields of a proof have the row's counts: otherwise there is no advice of the
/// row's layout (the stream's positions and the program's stages are the row's).
fn encodable(pf: &BinPcsProof, p: &BinPcsParams, n_claims: usize) -> bool {
    pf.lane_evals.len() == n_claims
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
    let subs = Subspaces::new(d0, p.word_vars + 1);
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

/// The honest prover's advice for proof `pf` at the stage-0 list `qs`, with the folds `folds`.
fn advice(qp: &QpPlan, pf: &BinPcsProof, qs: &[u64], folds: &[Vec<BinExt>]) -> Advice {
    let mut stages = Vec::new();
    let mut prev: Vec<u64> = qs.to_vec();
    for (s, &(k, h, _)) in qp.stages.iter().enumerate() {
        let op = &pf.openings[s];
        let w = 1usize << k;
        let fw = |f: &BinExt| -> [u64; 5] { core::array::from_fn(|i| f.0[i].0) };
        let (syms, list, leaves): (Vec<u64>, Vec<u64>, Vec<(u64, Digest)>) = if s == 0 {
            let base: Vec<u64> = op.base_fibers.iter().map(|x| x.0).collect();
            let leaves = qs.iter().enumerate().map(|(j, &q)| {
                let f: Vec<GF2_64> = (0..w).map(|t| GF2_64(base.get(j * w + t).copied().unwrap_or(0))).collect();
                (q, hash_leaf_gf64(&f))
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
                        folds[s - 1][pp - 1]
                    } else {
                        ep += 1;
                        op.ext_fibers.get(ep - 1).copied().unwrap_or(BinExt::ZERO)
                    }
                }).collect();
                (q, hash_leaf_ext(&f))
            }).collect();
            (op.ext_fibers.iter().flat_map(|e| e.0.map(|x| x.0)).collect(), nq, leaves)
        };
        let (queue, _) = queue_climb(h, &leaves, &op.siblings);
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
    Advice { stages, nonce: pf.pow_nonce }
}

/// The arena: the transcript's, then the header cells and the lists (`SemVmQueryPhase.qpHdr`).
fn lay_out(mut a: Vec<u64>, qp: &QpPlan, adv: &Advice) -> Vec<u64> {
    let n = qp.stages.len();
    assert_eq!(a.len(), 2 * qp.hdr, "the header follows the transcript's arena");
    a.resize(2 * (qp.hdr + 4 * n + 1), 0);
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
    a[2 * (qp.hdr + 4 * n)] = adv.nonce;
    a.resize(a.len() + 64, 0);
    a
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
    let p = BinPcsParams::for_target(sh.bits, BinTarget::Classical128).unwrap();
    let pf = BinPcsProof::from_bytes(&k.proof).expect("a proof");
    if !encodable(&pf, &p, k.claims.len()) {
        return None;
    }
    let plan: TxPlan = tx_plan(sh.tx);
    let qp = qp_plan(sh.qp);
    assert_eq!(qp.pow_bits, p.pow_bits as usize);
    let (stream, native) = replay(k, &p);
    let qs = queries(&sampled(&native, &plan));
    let fc = fold_challenges(&native, &p);
    let folds = stage_folds(&p, &pf, &qs.s, &fc).or_else(|| honest_folds.map(<[_]>::to_vec)).expect("folds");
    let adv = advice(&qp, &pf, &qs.s, &folds);
    let prog = SemVmProgram::from_lean_book_bytes(sh.book).unwrap();
    Some((Run { prog, qp, tx_arena: arena(&stream, &plan, &qs), adv }, pf, qs.s))
}

fn honest(sh: &Shape) -> (Run, BinPcsProof, Vec<u64>) {
    the_case(sh, &kat(sh.name), None).unwrap()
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
    for sh in [&C13, &C17, &C22] {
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
    // 1. A base word changed, the queue's leaf item still the honest digest (and the climb above it).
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
    let leaves: Vec<(u64, Digest)> = qs.iter().enumerate()
        .map(|(j, &q)| (q, hash_leaf_gf64(&forged.openings[0].base_fibers[j * k..(j + 1) * k]))).collect();
    let (queue, used) = queue_climb(h, &leaves, &forged.openings[0].siblings);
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

/// Counts of the verifier program through the query phase at each shape (run with
/// `--features dsig-field/opcount -- --ignored --nocapture`).
#[test]
#[ignore]
fn query_phase_measure() {
    use dsig_field::opcount::{snapshot, OPS};
    let delta = |b: [u64; OPS.len()]| {
        let a = snapshot();
        OPS.iter().zip(b.iter().zip(a)).map(|(op, (b, a))| format!("{op:?}={}", a - b)).collect::<Vec<_>>().join(" ")
    };
    for sh in [&C13, &C17, &C22] {
        let (r, _, _) = honest(sh);
        let e = exec(&r.prog, lay_out(r.tx_arena.clone(), &r.qp, &r.adv));
        let table = r.prog.assemble_plain_table(&e, false).unwrap();
        let layout = &table.layout;
        println!("=== vp {} activations {:?} arena_words {}", sh.name, e.activation_counts, e.arena_words.len());
        println!("table logical 2^{} committed 2^{} data_bits {}", layout.bit_vars(), layout.committed_vars(), layout.committed_data_bits());
        for s in layout.segments() {
            println!("  seg {:<10} 2^{}", s.name, s.vars);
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
        println!("proof {} B (opening {} B)", proof.to_bytes().len(), proof.opening.to_bytes().len());
        println!("prove ops: {ops_p}");
        println!("verify ops: {}", delta(b));
        println!("prove_ms {tp:.1} verify_ms {tv:.2}");
    }
}
