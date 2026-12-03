use dsig_certs::lrat_farkas::*;

struct XorShift(u64);

impl XorShift {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    fn range(&mut self, lo: i128, hi: i128) -> i128 {
        lo + self.below((hi - lo + 1) as u64) as i128
    }
}

fn add(id: u64, clause: Clause, hints: Vec<u64>) -> LratStep {
    LratStep::Add { id, clause, hints }
}

fn del(ids: Vec<u64>) -> LratStep {
    LratStep::Del { ids }
}

fn pigeonhole(holes: u64) -> Cnf {
    let pigeons = holes + 1;
    let var = |p: u64, h: u64| p * holes + h;
    let mut cnf: Cnf = (0..pigeons)
        .map(|p| (0..holes).map(|h| (var(p, h), true)).collect())
        .collect();
    for h in 0..holes {
        for p in 0..pigeons {
            for q in p + 1..pigeons {
                cnf.push(vec![(var(p, h), false), (var(q, h), false)]);
            }
        }
    }
    cnf
}

fn random_3sat(rng: &mut XorShift, vars: u64, clauses: usize) -> Cnf {
    (0..clauses)
        .map(|_| {
            let mut c: Clause = Vec::new();
            while c.len() < 3 {
                let v = rng.below(vars);
                if c.iter().all(|&(u, _)| u != v) {
                    c.push((v, rng.below(2) == 1));
                }
            }
            c
        })
        .collect()
}

fn brute_force_sat(cnf: &Cnf, vars: u64) -> bool {
    (0u64..1 << vars).any(|m| satisfies(&|v: u64| (m >> v) & 1 == 1, cnf))
}

fn assert_refuted(cnf: &Cnf) -> Vec<LratStep> {
    let proof = synthesize_lrat(cnf).expect("unsatisfiable");
    assert!(
        check_lrat_unsat(cnf, &proof),
        "synthesized refutation rejected"
    );
    proof
}

fn assert_model(cnf: &Cnf) {
    match solve_cnf(cnf) {
        SatOutcome::Sat(model) => {
            let a = |v: u64| {
                model
                    .iter()
                    .find(|&&(u, _)| u == v)
                    .is_some_and(|&(_, b)| b)
            };
            assert!(satisfies(&a, cnf));
        }
        SatOutcome::Unsat(_) => panic!("satisfiable instance refuted"),
    }
}

// ---- ports of the Lean falsifiers and guards ----

#[test]
fn regression_non_rup_clause_rejected() {
    assert!(!check_lrat_unsat(
        &[vec![(0, true), (1, true)]],
        &[add(2, vec![], vec![1])]
    ));
}

#[test]
fn guard_deletion_then_refutation_accepted() {
    let f = vec![
        vec![(0, true)],
        vec![(0, false), (1, true)],
        vec![(1, false)],
    ];
    assert!(check_lrat_unsat(
        &f,
        &[
            add(4, vec![(1, true)], vec![1, 2]),
            del(vec![1, 2]),
            add(5, vec![], vec![4, 3])
        ]
    ));
}

#[test]
fn guard_hint_to_deleted_clause_rejected() {
    let f = vec![vec![(0, true)], vec![(0, false)]];
    assert!(!check_lrat_unsat(
        &f,
        &[del(vec![1]), add(3, vec![], vec![1, 2])]
    ));
}

#[test]
fn guard_reused_deleted_id_rejected() {
    let f = vec![vec![(0, true)], vec![(0, false)], vec![(1, true)]];
    assert!(!check_lrat_unsat(
        &f,
        &[del(vec![3]), add(3, vec![], vec![1, 2])]
    ));
}

#[test]
fn guard_id_zero_rejected() {
    let f = vec![vec![(0, true)], vec![(0, false)]];
    assert!(!check_lrat_unsat(&f, &[add(0, vec![], vec![1, 2])]));
}

#[test]
fn regression_negative_farkas_multiplier_unsound() {
    let r = Inequality {
        coeff: vec![0],
        bound: 1,
    };
    let zero = Inequality {
        coeff: vec![],
        bound: 0,
    };
    let forged = add_scaled(-1, &r, &zero).unwrap();
    assert!(dot(&r.coeff, &[0]).unwrap() <= r.bound);
    assert!(forged.bound < 0);
    assert_eq!(forged.coeff, vec![0]);
    assert!(!check_farkas_unsat(&[r], &[-1]));
}

#[test]
fn guard_farkas_three_rows_accepted() {
    let rows = vec![
        Inequality {
            coeff: vec![2, -1],
            bound: 0,
        },
        Inequality {
            coeff: vec![-1, 1],
            bound: -1,
        },
        Inequality {
            coeff: vec![-1],
            bound: 0,
        },
    ];
    assert!(check_farkas_unsat(&rows, &[1, 1, 1]));
    let m = synthesize_farkas(&rows).expect("infeasible");
    assert!(check_farkas_unsat(&rows, &m));
}

// ---- extra LRAT falsifiers ----

/// `a`, `¬a ∨ b`, `¬b ∨ ¬a`; ids 1, 2, 3.
fn chain_cnf() -> Cnf {
    vec![
        vec![(0, true)],
        vec![(0, false), (1, true)],
        vec![(1, false), (0, false)],
    ]
}

#[test]
fn chain_refutation_accepted() {
    assert!(check_lrat_unsat(
        &chain_cnf(),
        &[add(4, vec![], vec![1, 2, 3])]
    ));
}

#[test]
fn regression_dropped_hint_rejected() {
    let f = vec![
        vec![(0, true)],
        vec![(0, false), (1, true)],
        vec![(1, false)],
    ];
    assert!(!check_lrat_unsat(
        &f,
        &[
            add(4, vec![(1, true)], vec![2]),
            del(vec![1, 2]),
            add(5, vec![], vec![4, 3])
        ]
    ));
    assert!(!check_lrat_unsat(
        &chain_cnf(),
        &[add(4, vec![], vec![1, 3])]
    ));
}

#[test]
fn regression_dropped_hint_from_synthesized_proof_rejected() {
    let cnf = pigeonhole(2);
    let proof = assert_refuted(&cnf);
    for (k, s) in proof.iter().enumerate() {
        if let LratStep::Add { id, clause, hints } = s
            && hints.len() > 1
        {
            for drop in 0..hints.len() {
                let mut h = hints.clone();
                h.remove(drop);
                let mut bad = proof.clone();
                bad[k] = add(*id, clause.clone(), h);
                assert!(
                    !check_lrat_unsat(&cnf, &bad),
                    "step {k} accepted without hint {drop}"
                );
            }
        }
    }
}

#[test]
fn regression_non_unit_hint_order_rejected() {
    assert!(!check_lrat_unsat(
        &chain_cnf(),
        &[add(4, vec![], vec![2, 1, 3])]
    ));
}

#[test]
fn regression_hint_after_conflict_rejected() {
    assert!(!check_lrat_unsat(
        &chain_cnf(),
        &[add(4, vec![], vec![1, 2, 3, 1])]
    ));
}

#[test]
fn regression_deleted_clause_hint_rejected() {
    assert!(!check_lrat_unsat(
        &chain_cnf(),
        &[del(vec![1]), add(4, vec![], vec![1, 2, 3])]
    ));
}

#[test]
fn regression_non_increasing_id_rejected() {
    let good = [
        add(4, vec![(1, true)], vec![1, 2]),
        add(5, vec![], vec![1, 4, 3]),
    ];
    assert!(check_lrat_unsat(&chain_cnf(), &good));
    let bad = [
        add(4, vec![(1, true)], vec![1, 2]),
        add(4, vec![], vec![1, 4, 3]),
    ];
    assert!(!check_lrat_unsat(&chain_cnf(), &bad));
    let below = [add(3, vec![], vec![1, 2, 3])];
    assert!(!check_lrat_unsat(&chain_cnf(), &below));
}

#[test]
fn regression_empty_clause_not_last_rejected() {
    assert!(!check_lrat_unsat(
        &chain_cnf(),
        &[add(4, vec![], vec![1, 2, 3]), del(vec![2])]
    ));
}

#[test]
fn regression_empty_proof_and_trailing_deletion_rejected() {
    assert!(!check_lrat_unsat(&[vec![]], &[]));
    assert!(!check_lrat_unsat(&chain_cnf(), &[del(vec![1])]));
}

#[test]
fn regression_duplicate_literal_counts_twice() {
    let f = vec![vec![(0, true), (0, true)], vec![(0, false)]];
    assert!(!check_lrat_unsat(&f, &[add(3, vec![], vec![1, 2])]));
    assert!(check_lrat_unsat(&f, &[add(3, vec![], vec![2, 1])]));
    assert_refuted(&f);
}

// ---- synthesizer families ----

#[test]
fn pigeonhole_refuted() {
    for n in 2..=4 {
        let proof = assert_refuted(&pigeonhole(n));
        assert!(!proof.is_empty());
    }
}

#[test]
fn random_3sat_20_vars_refuted() {
    let mut rng = XorShift(0x9e37_79b9_7f4a_7c15);
    let mut found = 0;
    for _ in 0..20 {
        let cnf = random_3sat(&mut rng, 20, 100);
        match solve_cnf(&cnf) {
            SatOutcome::Unsat(p) => {
                assert!(check_lrat_unsat(&cnf, &p));
                found += 1;
            }
            SatOutcome::Sat(_) => assert_model(&cnf),
        }
    }
    assert!(found > 0, "no unsatisfiable instance at ratio 5");
}

#[test]
fn satisfiable_instance_yields_model() {
    let cnf = vec![
        vec![(0, true), (1, true)],
        vec![(0, false), (2, true)],
        vec![(1, false), (2, false)],
        vec![(3, true), (7, false), (7, true)],
    ];
    assert!(synthesize_lrat(&cnf).is_none());
    assert_model(&cnf);
}

#[test]
fn empty_clause_and_empty_cnf() {
    assert_refuted(&vec![vec![(0, true)], vec![]]);
    assert!(synthesize_lrat(&vec![]).is_none());
}

#[test]
fn random_small_cnfs_match_brute_force() {
    let mut rng = XorShift(0x2545_f491_4f6c_dd1d);
    for round in 0..300 {
        let vars = 3 + rng.below(10);
        let clauses = 1 + rng.below(vars * 6) as usize;
        let mut cnf = random_3sat(&mut rng, vars.max(3), clauses);
        if round % 7 == 0 {
            let v = rng.below(vars);
            cnf.push(vec![(v, true), (v, true)]);
        }
        let sat = brute_force_sat(&cnf, vars.max(3));
        match solve_cnf(&cnf) {
            SatOutcome::Unsat(p) => {
                assert!(!sat, "round {round}: refuted a satisfiable cnf");
                assert!(check_lrat_unsat(&cnf, &p), "round {round}: proof rejected");
            }
            SatOutcome::Sat(_) => {
                assert!(sat, "round {round}");
                assert_model(&cnf);
            }
        }
    }
}

// ---- Farkas ----

fn row(coeff: &[i128], bound: i128) -> Inequality {
    Inequality {
        coeff: coeff.to_vec(),
        bound,
    }
}

#[test]
fn farkas_length_mismatch_rejected() {
    let rows = vec![row(&[1], 0), row(&[-1], -1)];
    assert!(check_farkas_unsat(&rows, &[1, 1]));
    assert!(!check_farkas_unsat(&rows, &[1]));
    assert!(!check_farkas_unsat(&rows, &[1, 1, 0]));
}

#[test]
fn regression_negative_multiplier_on_feasible_system_rejected() {
    // x <= 1 and -x <= 0 are satisfied by x = 0; -1 * (x <= 1) + -1 * (-x <= 0) gives 0 <= -1.
    let rows = vec![row(&[1], 1), row(&[-1], 0)];
    let forged = combine(&rows, &[1, 1]).unwrap().unwrap();
    assert_eq!(forged.bound, 1);
    assert!(!check_farkas_unsat(&rows, &[-1, -1]));
    assert!(synthesize_farkas(&rows).is_none());
    match solve_farkas(&rows) {
        FarkasOutcome::Feasible(x) => assert!(rational_point_satisfies(&rows, &x).unwrap()),
        other => panic!("{other:?}"),
    }
}

#[test]
fn farkas_coordinates_beyond_end_are_zero() {
    let rows = vec![row(&[1, 1], 1), row(&[-1], 0), row(&[0, -1], -2)];
    let m = synthesize_farkas(&rows).expect("infeasible");
    assert!(check_farkas_unsat(&rows, &m));
}

#[test]
fn farkas_rationally_feasible_integer_infeasible() {
    let rows = vec![row(&[2], 1), row(&[-2], -1)];
    assert!(synthesize_farkas(&rows).is_none());
    match solve_farkas(&rows) {
        FarkasOutcome::Feasible(x) => {
            assert_eq!((x[0].num(), x[0].den()), (1, 2));
            assert!(rational_point_satisfies(&rows, &x).unwrap());
        }
        other => panic!("{other:?}"),
    }
}

fn integer_point_in_box(rows: &[Inequality], vars: usize, r: i128) -> bool {
    let side = (2 * r + 1) as usize;
    (0..side.pow(vars as u32)).any(|mut k| {
        let x: Vec<i128> = (0..vars)
            .map(|_| {
                let v = (k % side) as i128 - r;
                k /= side;
                v
            })
            .collect();
        rows.iter()
            .all(|row| dot(&row.coeff, &x).unwrap() <= row.bound)
    })
}

#[test]
fn random_small_systems_cross_checked() {
    let mut rng = XorShift(0xdead_beef_cafe_f00d);
    let (mut infeasible, mut feasible) = (0, 0);
    for round in 0..400 {
        let vars = 1 + rng.below(3) as usize;
        let nrows = 2 + rng.below(5) as usize;
        let rows: Vec<Inequality> = (0..nrows)
            .map(|_| {
                let len = 1 + rng.below(vars as u64) as usize;
                Inequality {
                    coeff: (0..len).map(|_| rng.range(-3, 3)).collect(),
                    bound: rng.range(-4, 3),
                }
            })
            .collect();
        match solve_farkas(&rows) {
            FarkasOutcome::Infeasible(m) => {
                assert!(m.iter().all(|&n| n >= 0));
                assert!(check_farkas_unsat(&rows, &m), "round {round}");
                assert!(!integer_point_in_box(&rows, vars, 4), "round {round}");
                infeasible += 1;
            }
            FarkasOutcome::Feasible(x) => {
                assert!(
                    rational_point_satisfies(&rows, &x).unwrap(),
                    "round {round}"
                );
                feasible += 1;
            }
            FarkasOutcome::Exhausted => panic!("round {round}: exhausted"),
        }
    }
    assert!(
        infeasible > 20 && feasible > 20,
        "{infeasible} / {feasible}"
    );
}
