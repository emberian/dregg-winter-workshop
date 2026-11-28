//! Kripke fixtures: `Box_a p` without omission, witnessed `Dia_a q`, and the least fixpoint `mu X. p | <a> X`
//! with Before rank descent.

mod common;

use common::*;
use dsig_piop::{PiopDescriptor, VerifyError, Witness};

#[test]
fn box_honest_witness_accepted() {
    let desc = load(KRIPKE_BOX_CBOR, KRIPKE_BOX_PIN);
    let _ = run(&box_witness(&desc, &BOX_EDGES, &[0, 4, 9])).unwrap();
}

#[test]
fn box_false_claim_with_all_edges_rejected_by_gate() {
    // World 3 sees worlds 4 and 5, and p(5) = 0: with every edge present, the claim gate fails.
    let desc = load(KRIPKE_BOX_CBOR, KRIPKE_BOX_PIN);
    let r = run(&box_witness(&desc, &BOX_EDGES, &[3]));
    assert_eq!(r.unwrap_err(), Rejected::Verify(VerifyError::Zerocheck { table: "world".into() }));
}

#[test]
fn box_omitted_world_attack_rejected_by_out_deg_pin() {
    // Drop the edge (3, 5) so that every presented successor of 3 satisfies p. Every gate holds,
    // every presented edge is a real edge, and only the out_deg multiplicity pin is violated.
    let desc = load(KRIPKE_BOX_CBOR, KRIPKE_BOX_PIN);
    let edges: Vec<(u64, u64)> = BOX_EDGES.iter().copied().filter(|e| *e != (3, 5)).collect();
    assert_rejected_by(run(&box_witness(&desc, &edges, &[3])), &["box_degree"]);
}

#[test]
fn box_substituted_edge_attack_rejected_by_relation_pull() {
    // Keep the degree right by replacing (3, 5) with the non-edge (3, 6), p(6) = 1.
    let desc = load(KRIPKE_BOX_CBOR, KRIPKE_BOX_PIN);
    let edges: Vec<(u64, u64)> = BOX_EDGES.iter().map(|e| if *e == (3, 5) { (3, 6) } else { *e }).collect();
    assert_rejected_by(run(&box_witness(&desc, &edges, &[3])), &["edge_in_rel"]);
}

#[test]
fn dia_honest_witness_accepted() {
    // 1 -> 4, 7 -> 9 and 12 -> 15 all end in a q-world; Box and Dia claims are proved together.
    let desc = load(KRIPKE_BOX_CBOR, KRIPKE_BOX_PIN);
    let dia = honest_dia();
    assert_eq!((dia.wit[1], dia.wit[7], dia.wit[12], dia.wit[0]), (Some(4), Some(9), Some(15), None));
    let _ = run(&box_dia_witness(&desc, &BOX_EDGES, &[0, 4, 9], &dia, &[1, 7, 12])).unwrap();
}

#[test]
fn dia_false_claim_without_witness_rejected_by_gate() {
    // World 0 sees only 1 and 3, neither in q: with dia(0) = 0 the claim gate fails.
    let desc = load(KRIPKE_BOX_CBOR, KRIPKE_BOX_PIN);
    let r = run(&box_dia_witness(&desc, &BOX_EDGES, &[], &honest_dia(), &[0]));
    assert_eq!(r.unwrap_err(), Rejected::Verify(VerifyError::Zerocheck { table: "world".into() }));
}

#[test]
fn dia_witness_along_a_non_edge_rejected_by_relation_pull() {
    // World 0 offers the q-world 4 as its witness; q(4) = 1 checks out, (0, 4) is not an edge.
    let desc = load(KRIPKE_BOX_CBOR, KRIPKE_BOX_PIN);
    let mut dia = honest_dia();
    dia.wit[0] = Some(4);
    assert_rejected_by(run(&box_dia_witness(&desc, &BOX_EDGES, &[], &dia, &[0])), &["dia_witness_edge"]);
}

#[test]
fn dia_witness_outside_q_rejected_by_valuation_pull() {
    // World 0 offers its real successor 1 as the witness, and q(1) = 0.
    let desc = load(KRIPKE_BOX_CBOR, KRIPKE_BOX_PIN);
    let mut dia = honest_dia();
    dia.wit[0] = Some(1);
    assert_rejected_by(run(&box_dia_witness(&desc, &BOX_EDGES, &[], &dia, &[0])), &["dia_witness_val_q"]);
}

/// The frame of `kripke_mu.json`: `p` holds at 3 and 10; 5 and 6 form a cycle with no exit.
const MU_P: [usize; 2] = [3, 10];
const MU_EDGES: [(usize, usize); 10] = [(0, 1), (1, 2), (2, 3), (4, 0), (5, 6), (6, 5), (7, 10), (11, 12), (12, 13), (8, 8)];

/// The prover's choice for `mu X. p | <a> X`: membership, support successor and rank.
struct MuRun {
    x: [u64; 16],
    sup: [Option<usize>; 16],
    tau: [u64; 16],
}

/// The least fixpoint by breadth-first search from the `p` worlds: rank is distance to `p`.
fn honest_mu() -> MuRun {
    let mut run = MuRun { x: [0; 16], sup: [None; 16], tau: [0; 16] };
    for w in MU_P {
        run.x[w] = 1;
    }
    loop {
        let mut grew = false;
        for &(s, d) in &MU_EDGES {
            if run.x[s] == 0 && run.x[d] == 1 {
                run.x[s] = 1;
                run.sup[s] = Some(d);
                run.tau[s] = run.tau[d] + 1;
                grew = true;
            }
        }
        if !grew {
            return run;
        }
    }
}

fn mu_witness<'d>(desc: &'d PiopDescriptor, run: &MuRun, claim: &[usize]) -> Witness<'d> {
    let mut w = Witness::new(desc);
    let mut p = [0u64; 16];
    MU_P.iter().for_each(|&i| p[i] = 1);
    let mut claim_col = [0u64; 16];
    claim.iter().for_each(|&i| claim_col[i] = 1);
    let isup: Vec<u64> = run.sup.iter().map(|s| s.is_some() as u64).collect();
    let sup: Vec<u64> = run.sup.iter().map(|s| s.unwrap_or(0) as u64).collect();
    let sup_tau: Vec<u64> = run.sup.iter().map(|s| s.map_or(0, |u| run.tau[u])).collect();
    let mut m_w = [0u64; 16];
    let mut m_rel = [0u64; 16];
    let mut m_range = [0u64; 16];
    for (wi, s) in run.sup.iter().enumerate() {
        if let Some(u) = *s {
            m_w[u] += 1;
            if let Some(k) = MU_EDGES.iter().position(|e| *e == (wi, u)) {
                m_rel[k] += 1;
            }
            let gap = run.tau[wi] as i64 - run.tau[u] as i64 - 1;
            if (0..16).contains(&gap) {
                m_range[gap as usize] += 1;
            }
        }
    }
    let pad = |v: Vec<u64>| [v, vec![0; 16]].concat()[..16].to_vec();
    set(&mut w, "world", "p", &p);
    set(&mut w, "world", "claim", &claim_col);
    set(&mut w, "world", "x", &run.x);
    set(&mut w, "world", "isup", &isup);
    set(&mut w, "world", "sup", &sup);
    set(&mut w, "world", "sup_tau", &sup_tau);
    set(&mut w, "world", "tau", &run.tau);
    set(&mut w, "world", "m_w", &m_w);
    set(&mut w, "rel", "src", &pad(MU_EDGES.iter().map(|e| e.0 as u64).collect()));
    set(&mut w, "rel", "dst", &pad(MU_EDGES.iter().map(|e| e.1 as u64).collect()));
    set(&mut w, "rel", "live", &pad(vec![1; MU_EDGES.len()]));
    set(&mut w, "rel", "m", &m_rel);
    set(&mut w, "range", "m", &m_range);
    w
}

#[test]
fn mu_honest_witness_accepted() {
    let desc = load(KRIPKE_MU_CBOR, KRIPKE_MU_PIN);
    let run_ = honest_mu();
    assert_eq!(run_.tau[4], 4);
    let _ = run(&mu_witness(&desc, &run_, &[0, 4, 7])).unwrap();
}

#[test]
fn mu_unfounded_claim_without_support_rejected_by_gate() {
    let desc = load(KRIPKE_MU_CBOR, KRIPKE_MU_PIN);
    let mut r = honest_mu();
    r.x[5] = 1;
    let out = run(&mu_witness(&desc, &r, &[5]));
    assert_eq!(out.unwrap_err(), Rejected::Verify(VerifyError::Zerocheck { table: "world".into() }));
}

#[test]
fn mu_unfounded_cycle_rejected_by_rank_descent() {
    // 5 -> 6 -> 5 offered as mutual support with no base case. Membership, support edges and
    // support membership all check out; ranks cannot descend around a cycle.
    let desc = load(KRIPKE_MU_CBOR, KRIPKE_MU_PIN);
    for (t5, t6) in [(1, 0), (0, 0), (7, 3)] {
        let mut r = honest_mu();
        r.x[5] = 1;
        r.x[6] = 1;
        r.sup[5] = Some(6);
        r.sup[6] = Some(5);
        r.tau[5] = t5;
        r.tau[6] = t6;
        assert_rejected_by(run(&mu_witness(&desc, &r, &[5])), &["descent"]);
    }
}

#[test]
fn mu_support_along_a_non_edge_rejected() {
    // World 9 (no edges) claims support from the p-world 10.
    let desc = load(KRIPKE_MU_CBOR, KRIPKE_MU_PIN);
    let mut r = honest_mu();
    r.x[9] = 1;
    r.sup[9] = Some(10);
    r.tau[9] = 1;
    assert_rejected_by(run(&mu_witness(&desc, &r, &[9])), &["support_edge"]);
}
