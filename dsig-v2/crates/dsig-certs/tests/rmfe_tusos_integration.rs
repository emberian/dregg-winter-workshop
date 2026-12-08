//! End-to-end witness synthesis, certificate verification, and regression tests for:
//! 1. `bisim`: `BisimUpTo` spanning-cut compression, simulation/inclusion greatest fixpoints,
//!    Büchi live-lasso / ranked safety-absence dichotomy, and Alternating Finite Automata run-DAGs,
//! 2. `dpo_inet`: Monic hypergraph DPO rewriting, two-modulus canonical register relay, and
//!    PC-free Lafont `(γ, δ, ε)` interaction-net reductions,
//! 3. `tu_sos`: Hoffman–Kruskal Total Unimodularity (network, bipartite 2-coloring, unimodular
//!    inverse, zero-integrality-gap simplex) and rational SOS $L D L^\top$ / Positivstellensatz /
//!    Fiat–Shamir `Fp61` point proofs,
//! 4. `rmfe`: Cascudo–Cramer–Xing–Yuan $(3, 5)$ RMFE lane packing over both `Ext5` and `BinExt320`.

use std::collections::BTreeMap;

use dsig_certs::bisim::{
    Afa, BisimCert, BuchiAut, CoalgebraMachine, PosDag, PosNode, SumState, check_afa_game_cert,
    check_bisim_cert, check_buchi_lasso_cert, check_buchi_rank_absence_cert,
    check_lang_inclusion_cert, check_sim_cert, synthesize_afa_game_cert, synthesize_bisim_cert,
    synthesize_buchi_dichotomy, synthesize_lang_inclusion_cert, synthesize_sim_cert,
};
use dsig_certs::dpo_inet::{
    DpoEdge, DpoGraph, DpoRule, FlatCell, FlatInetStepWit, RelayInstr, RelayOp, RelayRow,
    check_dpo_step, check_flat_inet_reduction, check_relay_row_legs, check_relay_trace, glue_dpo,
    interpret_relay, lafont_combinator_system, lafont_net_wf, reg_val, synthesize_dpo_step,
    synthesize_inet_reduction, synthesize_relay_trace,
};
use dsig_certs::rmfe::{
    BinExt5, Gf2_64, PackedNfa, TripleFp, TripleGf64, check_packed3_nfa_paths_bin_ext,
    check_packed3_nfa_paths_ext5, eval_deg4_fp, phi_bin_ext, phi_ext5, psi_bin_ext, psi_ext5,
    synthesize_packed3_nfa_paths,
};
use dsig_certs::tu_sos::{
    PsatzUnsatCert, SosCert, SparsePoly, TuZeroGapCert, check_bipartite_tu, check_exact_sos_cert,
    check_network_tu, check_psatz_unsat, check_sos_at_point, check_tu_zero_gap_cert,
    check_unimodular_basis_inv, dot_i128, mat_vec_int, prove_sos_at_point, signed_subset_col_sum,
    synthesize_bipartite_coloring, synthesize_quadratic_sos_cert, synthesize_tu_zero_gap,
    synthesize_unimodular_basis_inv, verify_sos_at_point,
};
use dsig_field::fp::P;
use dsig_field::{Ext5, Fp};

// ============================================================================
// 1. BisimUpTo + Büchi / AFA Tests & Falsifiers
// ============================================================================

#[test]
fn bisim_spanning_cuts_compress_unrolled_dfa_and_regression_escalating_wallet() {
    // Minimal 2-state parity-of-ones DFA vs an unrolled 6-state parity-mod-6 DFA:
    // Equivalence classes have size 1 + 3 = 4 each, so quadratic closure would need 2 * 3 = 6
    // cross pairs (12 directed), whereas spanning-star + transitivity cuts uses only 6 generators
    // total across `Sum S T` and discharges cross transitions via `cuts`!
    let new_dfa = CoalgebraMachine::from_dfa(
        0usize,
        &[0, 1, 2, 3, 4, 5],
        &[false, true],
        |&s, &bit| if bit { (s + 1) % 6 } else { s },
        |&s| s % 2 == 1,
    );
    let old_dfa = CoalgebraMachine::from_dfa(
        0usize,
        &[0, 1],
        &[false, true],
        |&t, &bit| if bit { t ^ 1 } else { t },
        |&t| t == 1,
    );

    let cert = synthesize_bisim_cert(&new_dfa, &old_dfa).expect("mod-6 and mod-2 parity are bisimilar");
    assert_eq!(cert.generators.len(), 6, "spanning star emits |S|+|T|-2 = 6 generators");
    assert!(!cert.cuts.is_empty(), "non-hub transitions must exercise transitivity cuts");
    assert!(check_bisim_cert(&new_dfa, &old_dfa, &cert));

    // regression: Dropping the transitivity cuts breaks `check_bisim_cert`!
    let cert_no_cuts = BisimCert { generators: cert.generators.clone(), cuts: Vec::new() };
    assert!(!check_bisim_cert(&new_dfa, &old_dfa, &cert_no_cuts));

    // regression (escalating upgrade rejected from `BisimUpTo.lean`):
    // `wallet(true)` enables spend (`true`) after login (`false`), which `wallet(false)` forbids!
    let wallet = |allow_spend: bool| {
        let mut views = BTreeMap::new();
        views.insert(false, dsig_certs::bisim::View { is_final: true, edges: vec![(false, true)] });
        views.insert(
            true,
            dsig_certs::bisim::View {
                is_final: true,
                edges: if allow_spend { vec![(true, true)] } else { Vec::new() },
            },
        );
        CoalgebraMachine { initial: false, views }
    };
    assert!(synthesize_sim_cert(&wallet(false), &wallet(false)).is_some());
    assert!(synthesize_sim_cert(&wallet(true), &wallet(false)).is_none());
    assert!(synthesize_lang_inclusion_cert(&wallet(true), &wallet(false)).is_none());
    let err = synthesize_bisim_cert(&wallet(true), &wallet(false)).unwrap_err();
    assert_eq!(err.word, vec![false, true], "minimal distinguishing trace is [login, spend]");

    // regression (new final rejected): simulation ignores `is_final`, language inclusion checks it!
    let m_final = |f: bool| {
        let mut views = BTreeMap::new();
        views.insert(0usize, dsig_certs::bisim::View::<u8, usize> { is_final: f, edges: Vec::new() });
        CoalgebraMachine { initial: 0, views }
    };
    let sim_c = synthesize_sim_cert(&m_final(true), &m_final(false)).expect("sim ignores final");
    assert!(check_sim_cert(&m_final(true), &m_final(false), &sim_c));
    assert!(!check_lang_inclusion_cert(&m_final(true), &m_final(false), &sim_c));
    let _ = SumState::New::<usize, usize>(0);
}

#[test]
fn buchi_lasso_vs_rank_absence_dichotomy_and_afa_universal_falsifier() {
    // Live Büchi monitor: 0 --'a'--> 1 (accepting) --'b'--> 2 --'a'--> 1
    let live_aut = BuchiAut {
        num_states: 3,
        init: vec![true, false, false],
        accept: vec![false, true, false],
        edges: vec![(0, 'a', 1), (1, 'b', 2), (2, 'a', 1)],
    };
    let (stem, loop_w, lasso) =
        synthesize_buchi_dichotomy(&['a', 'b'], &live_aut).expect("must find live lasso");
    assert!(check_buchi_lasso_cert(&live_aut, &stem, &loop_w, &lasso));

    // Empty Büchi monitor (accepting state 1 can only move to non-accepting sink 2):
    let empty_aut = BuchiAut {
        num_states: 3,
        init: vec![true, false, false],
        accept: vec![false, true, false],
        edges: vec![(0, 'a', 1), (1, 'a', 2), (2, 'a', 2)],
    };
    let absence = synthesize_buchi_dichotomy(&['a'], &empty_aut)
        .expect_err("no cycle visits state 1 infinitely often");
    assert!(check_buchi_rank_absence_cert(&['a'], &empty_aut, &absence));

    // regression: On a 1-state accepting self-loop, rank `0` fails strict descent `<`!
    let self_loop = BuchiAut {
        num_states: 1,
        init: vec![true],
        accept: vec![true],
        edges: vec![(0, (), 0)],
    };
    assert!(!check_buchi_rank_absence_cert(
        &[()],
        &self_loop,
        &dsig_certs::bisim::BuchiRankAbsenceCert { reach: vec![true], rank: vec![0] }
    ));

    // Alternating Finite Automaton universal `.Conj` test + regression:
    let make_conj_afa = |s2_accepts: bool| {
        let mut trans = BTreeMap::new();
        trans.insert(
            (0usize, 0u8),
            PosDag {
                nodes: vec![PosNode::State(1), PosNode::State(2), PosNode::Conj(0, 1)],
                root: 2,
            },
        );
        Afa {
            num_states: 3,
            init: PosDag { nodes: vec![PosNode::State(0)], root: 0 },
            accept: vec![false, true, s2_accepts],
            trans,
        }
    };
    let afa_ok = make_conj_afa(true);
    let layers = synthesize_afa_game_cert(&afa_ok, &[0u8]).expect("both universal branches accept");
    assert!(check_afa_game_cert(&afa_ok, &[0u8], &layers));

    let afa_bad = make_conj_afa(false);
    assert!(synthesize_afa_game_cert(&afa_bad, &[0u8]).is_none());
    // regression: Forging layer 1 by dropping state 2 (`[false, true, false]`) or keeping state 2 (`[false, true, true]`) both fail!
    assert!(!check_afa_game_cert(
        &afa_bad,
        &[0u8],
        &[vec![true, false, false], vec![false, true, false]]
    ));
    assert!(!check_afa_game_cert(
        &afa_bad,
        &[0u8],
        &[vec![true, false, false], vec![false, true, true]]
    ));
}

// ============================================================================
// 2. DPO Hypergraph Rewriting, Two-Modulus Relay & Lafont Interaction Nets
// ============================================================================

#[test]
fn dpo_synthesis_and_dangling_and_freshness_falsifiers() {
    // Valid rule from `DpoAndCanonRelay.lean`: keep `[1]`, cut `[2]` + edge `4(1,2)`, paste `[3]` + edge `5(3,1)`.
    let rule = DpoRule {
        keep: DpoGraph { vertices: vec![1], edges: Vec::new() },
        cut: DpoGraph {
            vertices: vec![2],
            edges: vec![DpoEdge { label: 4, ports: vec![1, 2] }],
        },
        paste: DpoGraph {
            vertices: vec![3],
            edges: vec![DpoEdge { label: 5, ports: vec![3, 1] }],
        },
    };
    let g = DpoGraph {
        vertices: vec![10, 20, 30],
        edges: vec![
            DpoEdge { label: 9, ports: vec![10, 20] },
            DpoEdge { label: 4, ports: vec![20, 30] },
        ],
    };
    let (h, frame, sigma) = synthesize_dpo_step(&rule, &g).expect("monic DPO step must synthesize");
    assert!(check_dpo_step(&rule, &g, &h, &frame, &sigma));

    // regression 1 (dangling vertex corrupts context):
    // Deleting vertex `30` when an external context edge `9(10, 30)` is incident to `30` is rejected!
    let g_dangling = DpoGraph {
        vertices: vec![10, 20, 30],
        edges: vec![
            DpoEdge { label: 9, ports: vec![10, 30] },
            DpoEdge { label: 4, ports: vec![20, 30] },
        ],
    };
    assert!(synthesize_dpo_step(&rule, &g_dangling).is_none());

    // regression 2 (nonfresh rhs merges distinct nodes):
    // Mapping pasted vertex `7` onto an existing vertex `7` of `frame` fails `freshOK`!
    let fresh_rule = DpoRule {
        keep: DpoGraph::empty(),
        cut: DpoGraph::empty(),
        paste: DpoGraph {
            vertices: vec![7],
            edges: vec![DpoEdge { label: 1, ports: vec![7] }],
        },
    };
    let g7 = DpoGraph { vertices: vec![7], edges: Vec::new() };
    let id_sigma = BTreeMap::from([(7usize, 7usize)]);
    let forged_h = DpoGraph {
        vertices: vec![7],
        edges: vec![DpoEdge { label: 1, ports: vec![7] }],
    };
    assert!(!check_dpo_step(&fresh_rule, &g7, &forged_h, &g7, &id_sigma));
    let (real_h, real_frame, real_sigma) =
        synthesize_dpo_step(&fresh_rule, &g7).expect("fresh vertex allocated");
    assert!(check_dpo_step(&fresh_rule, &g7, &real_h, &real_frame, &real_sigma));
    assert_eq!(glue_dpo(&real_frame, &fresh_rule.keep, &fresh_rule.paste, &real_sigma), real_h);
}

#[test]
fn two_modulus_relay_synthesis_and_noncanonical_write_alias_falsifier() {
    // 4-limb byte-packed (`base = 256`) register machine computing mod `m = 1_000_003`.
    let base = 256i128;
    let modulus = 1_000_003i128;
    let init = vec![123_456i128, 654_321i128, 0i128];
    let prog = vec![
        RelayInstr { left: 0, right: 1, dst: 2, op: RelayOp::Mul },
        RelayInstr { left: 2, right: 0, dst: 2, op: RelayOp::Add },
        RelayInstr { left: 2, right: 1, dst: 0, op: RelayOp::Sub },
    ];
    let (mut banks, rows, final_st) =
        synthesize_relay_trace(base, modulus, 3, 4, &init, &prog).expect("relay trace synthesizes");
    assert!(check_relay_trace(base, modulus, 3, 4, &init, &prog, &banks, &rows));

    // Shifting an intermediate bank column by `+P` still passes (`% P` routing invariance)!
    banks[1][2][0] += P as i128;
    assert!(check_relay_trace(base, modulus, 3, 4, &init, &prog, &banks, &rows));
    for r in 0..3 {
        assert_eq!(reg_val(base, &banks[prog.len()], r), final_st[r]);
    }

    // regression (noncanonical write alias from `DpoAndCanonRelay.lean`):
    // Writing `z = [7]` (`< 256`) for `2 mod 5` satisfies `7 % 5 == 2 % 5` and limb range `< 256`,
    // yet `regVal = 7 != 2 = interpret` — rejected by the canonical `< modulus` check!
    let bad_instr = RelayInstr { left: 0, right: 0, dst: 0, op: RelayOp::Const(2) };
    let b0 = vec![vec![0i128]];
    let b1 = vec![vec![(P as i128) + 7]];
    let bad_row = RelayRow { x: vec![0], y: vec![0], z: vec![7] };
    assert_ne!(reg_val(256, &b1, 0), interpret_relay(5, &bad_instr, &[0])[0]);
    assert!(!check_relay_row_legs(256, 5, 1, 1, &bad_instr, &b0, &b1, &bad_row));
}

#[test]
fn lafont_inet_pc_free_reduction_and_non_active_pair_falsifier() {
    let (sig, rules) = lafont_combinator_system();
    // Build a binary tree of `γ(0)` and `δ(1)` cells facing an eraser `ε(2)` on principal wire `10`,
    // with leaf caps `ε(2)` on wires `20` and `30` and one free interface wire `40`!
    // Reduction cascade:
    //   `γ(p=10, a0=20, a1=21) >< ε(p=10)` --> `ε(p=20) + ε(p=21)`
    //   `ε(p=20) >< ε(p=20)` --> `∅`
    //   `δ(p=21, a0=30, a1=40) >< ε(p=21)` --> `ε(p=30) + ε(p=40)`
    //   `ε(p=30) >< ε(p=30)` --> `∅`
    // Final normal-form bag: `[ε(p=40)]` connected to free interface wire `40`!
    let init_bag = vec![
        FlatCell { sym: 0, pwire: 10, aux0: 20, aux1: 21, arity: 2 },
        FlatCell { sym: 2, pwire: 10, aux0: 0, aux1: 0, arity: 0 },
        FlatCell { sym: 2, pwire: 20, aux0: 0, aux1: 0, arity: 0 },
        FlatCell { sym: 1, pwire: 21, aux0: 30, aux1: 40, arity: 2 },
        FlatCell { sym: 2, pwire: 30, aux0: 0, aux1: 0, arity: 0 },
    ];
    assert!(lafont_net_wf(&sig, &init_bag, &[40]));

    let (final_bag, mut steps) =
        synthesize_inet_reduction(&sig, &rules, &init_bag, 16).expect("Lafont net reduces");
    assert_eq!(final_bag, vec![FlatCell { sym: 2, pwire: 40, aux0: 0, aux1: 0, arity: 0 }]);
    assert_eq!(steps.len(), 4);
    assert!(lafont_net_wf(&sig, &final_bag, &[40]));
    assert!(check_flat_inet_reduction(&sig, &rules, &init_bag, &final_bag, &steps));

    // PC-free multiset invariance: reversing the step witness list STILL passes `check_flat_inet_reduction`!
    steps.reverse();
    assert!(check_flat_inet_reduction(&sig, &rules, &init_bag, &final_bag, &steps));

    // regression (`InteractionNet.lean` `ε >< ε` non-active pair): two erasers on distinct principal wires `1` and `2`
    // cannot annihilate!
    let non_active_init = vec![
        FlatCell { sym: 2, pwire: 1, aux0: 0, aux1: 0, arity: 0 },
        FlatCell { sym: 2, pwire: 2, aux0: 0, aux1: 0, arity: 0 },
    ];
    let forged_step = FlatInetStepWit {
        cell_l: non_active_init[0].clone(),
        cell_r: non_active_init[1].clone(),
        fresh_wire: 0,
    };
    assert!(!check_flat_inet_reduction(&sig, &rules, &non_active_init, &[], &[forged_step]));
}

// ============================================================================
// 3. Hoffman–Kruskal TU Zero-Gap & Rational SOS / Positivstellensatz Tests & Falsifiers
// ============================================================================

#[test]
fn tu_simplex_zero_gap_vs_odd_cycle_integrality_gap_falsifier() {
    // Directed 4-node flow/shortest-path incidence matrix (network TU!) + unimodular basis check:
    let a_net = vec![
        vec![1i128, -1, 0, 1],
        vec![-1, 1, -1, 0],
        vec![0, 0, 1, -1],
    ];
    assert!(check_network_tu(4, &a_net));

    // Bipartite 4-cycle incidence matrix:
    let a_c4 = vec![
        vec![1i128, 1, 0, 0],
        vec![0, 1, 1, 0],
        vec![0, 0, 1, 1],
        vec![1, 0, 0, 1],
    ];
    let color = synthesize_bipartite_coloring(4, &a_c4).expect("C4 is bipartite TU");
    assert!(check_bipartite_tu(4, &a_c4, &color));

    let b_c4 = vec![1i128, 1, 1, 1];
    let c_c4 = vec![3i128, 2, 4, 1];
    let cert = synthesize_tu_zero_gap(4, &a_c4, &b_c4, &c_c4)
        .expect("Hoffman-Kruskal guarantees integral primal & dual optima on C4");
    assert!(check_tu_zero_gap_cert(4, &a_c4, &b_c4, &c_c4, &cert));
    assert_eq!(dot_i128(&c_c4, &cert.x_star), 7, "optimal matching picks x0=1, x2=1 => 3+4=7");

    // Unimodular 3x3 basis inverse synthesis:
    let uni_b = vec![
        vec![1i128, 1, 0],
        vec![0, 1, 1],
        vec![0, 0, 1],
    ];
    let (uni_u, sgn) = synthesize_unimodular_basis_inv(&uni_b).expect("det = 1");
    assert!(check_unimodular_basis_inv(3, &uni_b, &uni_u, sgn));

    // regression (odd cycle non tu integrality gap from `TuAndSos.lean`):
    // Non-TU 3-cycle `K_3`: `det = 2`, fails `check_network_tu`, fails `synthesize_bipartite_coloring`,
    // fails `synthesize_unimodular_basis_inv`, fails Ghouila-Houri on all 8 signings, and has a
    // fractional LP optimum `(1/2, 1/2, 1/2)` of value `3/2 > 1` so `synthesize_tu_zero_gap` returns `None`!
    let a_k3 = vec![
        vec![1i128, 1, 0],
        vec![0, 1, 1],
        vec![1, 0, 1],
    ];
    assert!(!check_network_tu(3, &a_k3));
    assert!(synthesize_bipartite_coloring(3, &a_k3).is_none());
    assert!(synthesize_unimodular_basis_inv(&a_k3).is_none());
    assert!(synthesize_tu_zero_gap(3, &a_k3, &[1, 1, 1], &[1, 1, 1]).is_none());

    for bits in 0..8u8 {
        let signs: Vec<i128> = (0..3)
            .map(|i| if (bits >> i) & 1 == 1 { 1 } else { -1 })
            .collect();
        let unbalanced = (0..3).any(|j| {
            let s = signed_subset_col_sum(&a_k3, &[true, true, true], &signs, j);
            !(-1..=1).contains(&s)
        });
        assert!(unbalanced, "every signing of K3 must have a column sum outside {{-1,0,1}}");
    }
    // Scaling by `d = 2`: `A * [1,1,1] = [2,2,2] <= 2 * [1,1,1]` achieves `3 > 2 * 1`!
    assert_eq!(mat_vec_int(&a_k3, &[1, 1, 1]), vec![2, 2, 2]);
    assert!(!check_tu_zero_gap_cert(
        3,
        &a_k3,
        &[1, 1, 1],
        &[1, 1, 1],
        &TuZeroGapCert { x_star: vec![1, 0, 0], y_star: vec![1, 0, 0] }
    ));
}

#[test]
fn rational_sos_gram_ldlt_synthesis_psatz_and_planted_root_falsifier() {
    // 1. Univariate rational SOS: `P(x) = x^2 + x + 1 = (1/4)(2x + 1)^2 + (3/4)*1^2`!
    let x = SparsePoly::var(0);
    let y = SparsePoly::var(1);
    let c1 = SparsePoly::constant(1);
    let p_uni = x.mul_poly(&x).add_poly(&x).add_poly(&c1);

    let cert_uni = synthesize_quadratic_sos_cert(1, &p_uni)
        .expect("x^2 + x + 1 has exact rational SOS decomposition");
    assert!(check_exact_sos_cert(&p_uni, &cert_uni));
    let pt_proof = prove_sos_at_point(&p_uni, &cert_uni).expect("Fiat-Shamir point proof succeeds");
    assert!(verify_sos_at_point(&p_uni, &cert_uni, &pt_proof));

    // 2. Bivariate rational SOS: `P(x, y) = 2x^2 + 2xy + 2y^2 - 2x + 2 >= 3/2 > 0`!
    let p_bi = x
        .mul_poly(&x)
        .scale(2)
        .add_poly(&x.mul_poly(&y).scale(2))
        .add_poly(&y.mul_poly(&y).scale(2))
        .sub_poly(&x.scale(2))
        .add_poly(&SparsePoly::constant(2));
    let cert_bi =
        synthesize_quadratic_sos_cert(2, &p_bi).expect("positive definite bivariate quadratic");
    assert!(check_exact_sos_cert(&p_bi, &cert_bi));
    let bi_proof = prove_sos_at_point(&p_bi, &cert_bi).unwrap();
    assert!(verify_sos_at_point(&p_bi, &cert_bi, &bi_proof));

    // 3. Semialgebraic Positivstellensatz refutation of `{ x - 1 >= 0, -x - 1 >= 0 }` (`2 + 0 + 1*(x-1) + 1*(-x-1) == 0`? Wait: `(1 - x) >= 0` and `(x - 2) >= 0` => `1 + (1 - x) + (x - 2) == 0`!):
    let g1 = c1.sub_poly(&x); // `1 - x >= 0`
    let g2 = x.sub_poly(&SparsePoly::constant(2)); // `x - 2 >= 0`
    // `1 + 1^2 * (1 - x) + 1^2 * (x - 2)`? No: `1 + (1 - x) + (x - 2) = 0`! Wait: `1 + (1 - x) + (x - 2) = 0`!
    let psatz = PsatzUnsatCert {
        denom: 1,
        base_sos: Vec::new(),
        hyp_multipliers: vec![vec![(1, c1.clone())], vec![(1, c1.clone())]],
    };
    assert!(check_psatz_unsat(&[g1, g2], &psatz));

    // 4. regression 1: Indefinite quadratic `x^2 - 3xy + y^2` (`P(1, 1) = -1 < 0`) is rejected by `synthesize_quadratic_sos_cert`,
    //    and negative weight `w = -1` on `-x^2` is rejected by `check_exact_sos_cert`!
    let p_indef = x
        .mul_poly(&x)
        .sub_poly(&x.mul_poly(&y).scale(3))
        .add_poly(&y.mul_poly(&y));
    assert_eq!(p_indef.eval_i128(&[1, 1]), -1);
    assert!(synthesize_quadratic_sos_cert(2, &p_indef).is_none());

    let p_neg = x.mul_poly(&x).neg_poly();
    assert!(!check_exact_sos_cert(&p_neg, &SosCert { denom: 1, terms: vec![(-1, x.clone())] }));

    // 5. regression 2 (planted evaluation root accepts false sos from `TuAndSos.lean`):
    //    For `P(x) = x - 3` (`P(0) = -3 < 0`), an UNBOUND point check at the planted root `r = 3`
    //    accepts `emptyCert = ⟨1, []⟩`, whereas Fiat–Shamir `prove_sos_at_point` / `verify_sos_at_point`
    //    squeezes a random challenge and rejects BOTH honest proving and planted-challenge forgery!
    let p_lin = x.sub_poly(&SparsePoly::constant(3));
    let empty_cert = SosCert { denom: 1, terms: Vec::new() };
    assert!(check_sos_at_point(&p_lin, &empty_cert, &[Fp::new(3)]));
    assert!(!check_sos_at_point(&p_lin, &empty_cert, &[Fp::new(4)]));
    assert!(prove_sos_at_point(&p_lin, &empty_cert).is_none());
    let forged_proof = dsig_certs::tu_sos::SosPointProof {
        challenge: vec![Fp::new(3)],
        target_eval: Fp::ZERO,
        term_evals: Vec::new(),
    };
    assert!(!verify_sos_at_point(&p_lin, &empty_cert, &forged_proof));
}

// ============================================================================
// 4. `(3, 5)` RMFE Homomorphism & Packed 3-Lane NFA Tests & Falsifiers
// ============================================================================

#[test]
fn rmfe_ext5_and_bin_ext_homomorphism_packed_nfa_and_overpack_falsifiers() {
    // 1. Exact Hadamard homomorphism `psi(phi(u) * phi(v)) == u ⊙ v` over `Ext5` and `BinExt320`:
    let u_fp = TripleFp {
        l0: Fp::new(17),
        l1: Fp::new(P - 42),
        l2: Fp::new(999_999_999),
    };
    let v_fp = TripleFp {
        l0: Fp::new(123_456),
        l1: Fp::new(77),
        l2: Fp::new(P - 5),
    };
    assert_eq!(phi_ext5(TripleFp::ONE), Ext5::ONE);
    assert_eq!(psi_ext5(phi_ext5(u_fp)), u_fp);
    assert_eq!(psi_ext5(phi_ext5(u_fp) * phi_ext5(v_fp)), u_fp.hadamard(v_fp));
    assert_eq!(phi_ext5(u_fp.add_lanes(v_fp)), phi_ext5(u_fp) + phi_ext5(v_fp));

    let u_gf = TripleGf64 {
        l0: Gf2_64(0xdead_beef_cafe_babe),
        l1: Gf2_64(0x0123_4567_89ab_cdef),
        l2: Gf2_64(0xfedc_ba98_7654_3210),
    };
    let v_gf = TripleGf64 {
        l0: Gf2_64(0x1111_2222_3333_4444),
        l1: Gf2_64(0xaaaa_5555_aaaa_5555),
        l2: Gf2_64(0x8000_0000_0000_000d),
    };
    assert_eq!(phi_bin_ext(TripleGf64::ONE), BinExt5::ONE);
    assert_eq!(psi_bin_ext(phi_bin_ext(u_gf)), u_gf);
    assert_eq!(
        psi_bin_ext(phi_bin_ext(u_gf).mul_ext(phi_bin_ext(v_gf))),
        u_gf.hadamard(v_gf)
    );

    // 2. 3-lane packed NFA path synthesis & simultaneous verification in `Ext5` and `BinExt320`:
    //    `a0`: ends with `1`, `a1`: even number of `1`s, `a2`: contains `10`.
    let a0 = PackedNfa {
        num_states: 2,
        init: vec![true, false],
        accept: vec![false, true],
        edges: vec![(0, 0u8, 0), (0, 1, 0), (0, 1, 1)],
    };
    let a1 = PackedNfa {
        num_states: 2,
        init: vec![true, false],
        accept: vec![true, false],
        edges: vec![(0, 0u8, 0), (1, 0, 1), (0, 1, 1), (1, 1, 0)],
    };
    let a2 = PackedNfa {
        num_states: 3,
        init: vec![true, false, false],
        accept: vec![false, false, true],
        edges: vec![
            (0, 0u8, 0),
            (0, 1, 0),
            (0, 1, 1),
            (1, 0, 2),
            (2, 0, 2),
            (2, 1, 2),
        ],
    };
    let w0 = vec![1u8, 0, 1, 1];
    let w1 = vec![1u8, 0, 1, 0];
    let w2 = vec![0u8, 1, 0, 1];
    let (p0, p1, p2) =
        synthesize_packed3_nfa_paths(&a0, &a1, &a2, &w0, &w1, &w2).expect("all 3 words accepted");
    assert!(check_packed3_nfa_paths_ext5(&a0, &a1, &a2, &w0, &w1, &w2, &p0, &p1, &p2));
    assert!(check_packed3_nfa_paths_bin_ext(&a0, &a1, &a2, &w0, &w1, &w2, &p0, &p1, &p2));

    // regression 1: Corrupting ONLY lane 2 (`w2_bad = [0, 0, 0, 1]` lacks `10`) causes both packed
    // verifiers (`Ext5` and `BinExt320`) to reject!
    let mut bad_p2 = p2.clone();
    bad_p2[2] = 2; // forged jump `0 --0--> 2`
    assert!(!check_packed3_nfa_paths_ext5(&a0, &a1, &a2, &w0, &w1, &[0, 0, 0, 1], &p0, &p1, &bad_p2));
    assert!(!check_packed3_nfa_paths_bin_ext(
        &a0,
        &a1,
        &a2,
        &w0,
        &w1,
        &[0, 0, 0, 1],
        &p0,
        &p1,
        &bad_p2
    ));

    // regression 2 (overpacked 4lane wraps mod quintic from `RmfePacking.lean`):
    // Overpacking a 4th lane via cubic limb `X^3` (`deg 3`, so `X^3 * X^3 = X^6 == X^2 + 5X` in `Ext5`)
    // corrupts evaluation at `t = 1` (`6 != 1`)!
    let x3 = Ext5([Fp::ZERO, Fp::ZERO, Fp::ZERO, Fp::ONE, Fp::ZERO]);
    let sq = x3 * x3;
    let [s0, s1, s2, s3, s4] = sq.0;
    assert_eq!(eval_deg4_fp(Fp::ZERO, Fp::ZERO, Fp::ZERO, Fp::ONE, Fp::ZERO, Fp::ONE), Fp::ONE);
    assert_eq!(eval_deg4_fp(s0, s1, s2, s3, s4, Fp::ONE), Fp::new(6));

    // regression 3 (scalar trace projection cancels lane errors from `RmfePacking.lean`):
    // Unweighed sum `l0 + l1 + l2` cancels `(1, -1, 0)`, whereas full `psi_ext5` catches `!= ZERO`!
    let cancel_u = TripleFp { l0: Fp::ONE, l1: -Fp::ONE, l2: Fp::ZERO };
    let projected = psi_ext5(phi_ext5(cancel_u) * phi_ext5(TripleFp::ONE));
    assert_eq!(projected.l0 + projected.l1 + projected.l2, Fp::ZERO);
    assert_ne!(projected, TripleFp::ZERO);
}
