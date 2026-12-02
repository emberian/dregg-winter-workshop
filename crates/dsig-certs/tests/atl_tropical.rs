use dsig_certs::atl_tropical::*;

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
}

// Bool positions are encoded false = 0, true = 1.

/// `escapeGame`: one action, two replies; reply 0 reaches `true`, reply 1 `false`.
fn escape_game() -> FiniteGame {
    FiniteGame::new(vec![vec![vec![1, 0]], vec![vec![1, 0]]], vec![false, true]).unwrap()
}

fn escape_cert(moves: &[u64]) -> AtlCert {
    let bits = compile_before_bits(32, 0);
    AtlCert {
        region: vec![0, 1],
        moves: vec![0, 0],
        rank: vec![1, 0],
        replies: vec![moves.to_vec(), moves.to_vec()],
        bits: vec![vec![bits.clone(), bits.clone()], vec![bits.clone(), bits]],
    }
}

/// `choiceGame`: `step _ move i = move || i == 0`; action 0 is `false`, 1 is `true`.
fn choice_game() -> FiniteGame {
    let row = vec![vec![1, 0], vec![1, 1]];
    FiniteGame::new(vec![row.clone(), row], vec![false, true]).unwrap()
}

#[test]
fn regression_atl_omitted_opponent_escape_rejected() {
    let g = escape_game();
    let c = escape_cert(&[0]);
    assert!(c.replies[0].iter().all(|&i| check_reply(&g, &c, 0, i)));
    assert!(!check_atl_reach_cert(&g, 0, &c));
}

#[test]
fn regression_atl_cycle_stall_rejected() {
    let g = escape_game();
    assert_eq!(g.step(0, 0, 1), 0);
    assert!(!check_atl_reach_cert(&g, 0, &escape_cert(&[0, 1])));
}

#[test]
fn regression_atl_duplicate_masks_escape() {
    let g = escape_game();
    let c = escape_cert(&[0, 0]);
    assert_eq!(c.replies[0].len(), 2);
    assert!(!check_atl_reach_cert(&g, 0, &c));
}

#[test]
fn forcing_move_accepts() {
    let g = choice_game();
    let bits = compile_before_bits(32, 0);
    let mut cert = AtlCert {
        region: vec![0, 1],
        moves: vec![1, 1],
        rank: vec![1, 0],
        replies: vec![vec![0, 1], vec![0, 1]],
        bits: vec![vec![bits.clone(), bits.clone()], vec![bits.clone(), bits]],
    };
    assert!(check_atl_reach_cert(&g, 0, &cert));
    cert.moves = vec![0, 0];
    assert!(!check_atl_reach_cert(&g, 0, &cert));
}

#[test]
fn choice_game_synthesized() {
    let g = choice_game();
    let c = synthesize_atl(&g, 0).expect("forced");
    assert!(check_atl_reach_cert(&g, 0, &c));
    assert_eq!(c.moves[0], 1);
    assert_eq!(c.rank[0], 1);
    assert!(synthesize_atl(&escape_game(), 0).is_none());
}

/// Chain 0 -> {1, 2}, 1 -> 3, 2 -> 3, 3 target.
fn chain_game() -> FiniteGame {
    FiniteGame::new(
        vec![
            vec![vec![1, 2]],
            vec![vec![3]],
            vec![vec![3]],
            vec![vec![3]],
        ],
        vec![false, false, false, true],
    )
    .unwrap()
}

#[test]
fn regression_atl_rank_not_descending_on_one_reply_rejected() {
    let g = chain_game();
    let mut c = synthesize_atl(&g, 0).expect("forced");
    assert!(check_atl_reach_cert(&g, 0, &c));
    assert_eq!(c.rank, vec![2, 1, 1, 0]);
    c.rank[2] = 2;
    c.bits[2][0] = compile_before_witness(StrictBelow {
        lhs: 0,
        rhs: 2,
        bit_width: 32,
    });
    assert!(check_reply(&g, &c, 2, 0));
    c.bits[0][1] = compile_before_witness(StrictBelow {
        lhs: 2,
        rhs: 2,
        bit_width: 32,
    });
    assert!(check_reply(&g, &c, 0, 0));
    assert!(!check_reply(&g, &c, 0, 1));
    assert!(!check_atl_reach_cert(&g, 0, &c));
    // Lifting the whole subtree back above the reply restores a valid cert.
    c.rank[0] = 3;
    for i in 0..2 {
        let u = g.step(0, 0, i);
        c.bits[0][i as usize] = compile_before_witness(StrictBelow {
            lhs: c.rank[u] as u64,
            rhs: 3,
            bit_width: 32,
        });
    }
    assert!(check_atl_reach_cert(&g, 0, &c));
}

#[test]
fn regression_atl_reply_out_of_range_rejected() {
    let g = escape_game();
    let mut c = escape_cert(&[0, 1]);
    c.rank = vec![1, 0];
    c.replies[0] = vec![0, 2];
    assert!(!check_atl_reach_cert(&g, 0, &c));
}

#[test]
fn regression_before_bits_forged_slack_rejected() {
    let c = StrictBelow {
        lhs: 3,
        rhs: 3,
        bit_width: 32,
    };
    assert!(!check_before_bound(c, &compile_before_witness(c)));
    let ok = StrictBelow {
        lhs: 2,
        rhs: 3,
        bit_width: 32,
    };
    assert!(check_before_bound(ok, &compile_before_witness(ok)));
    let mut wrong = compile_before_witness(ok);
    wrong[0] = Fp61::ONE;
    assert!(!check_before_bound(ok, &wrong));
}

#[test]
fn regression_before_wraparound_rejected() {
    let a = P61 - (1 << 60);
    let forged = compile_before_bits(60, P61 - a - 1);
    const { assert!((1u64 << 60) < P61) };
    assert_eq!(forged.len(), 60);
    assert!(forged.iter().all(|&b| bool_bit_residual(b) == Fp61::ZERO));
    assert_eq!(before_slack_residual(a, 0, &forged), Fp61::ZERO);
    assert!(!check_before_bound(
        StrictBelow {
            lhs: a,
            rhs: 0,
            bit_width: 60
        },
        &forged
    ));
}

#[test]
fn game_invariants_enforced() {
    assert_eq!(
        FiniteGame::new(vec![vec![vec![]]], vec![false]),
        Err(GameError::DeadMove { w: 0, a: 0 })
    );
    assert_eq!(
        FiniteGame::new(
            vec![vec![vec![0]], vec![vec![0], vec![1]]],
            vec![false, true]
        ),
        Err(GameError::NonUniformActions)
    );
}

fn random_game(rng: &mut XorShift) -> FiniteGame {
    let n = 1 + rng.below(5) as usize;
    let actions = 1 + rng.below(2) as usize;
    let succ = (0..n)
        .map(|_| {
            (0..actions)
                .map(|_| {
                    (0..1 + rng.below(3))
                        .map(|_| rng.below(n as u64) as usize)
                        .collect()
                })
                .collect()
        })
        .collect();
    let target = (0..n).map(|_| rng.below(4) == 0).collect();
    FiniteGame::new(succ, target).unwrap()
}

/// Brute force: the coalition forces a target within `k` rounds from `w`.
fn forces(g: &FiniteGame, w: usize, k: usize) -> bool {
    g.target(w)
        || (k > 0
            && (0..g.num_actions())
                .any(|a| (0..g.degree(w, a)).all(|i| forces(g, g.step(w, a, i), k - 1))))
}

/// Every opponent reply sequence against the fixed memoryless strategy reaches a
/// target within `fuel` rounds: the conclusion of `atlReachCert_sound`.
fn strategy_wins(g: &FiniteGame, moves: &[usize], w: usize, fuel: u32) -> bool {
    g.target(w)
        || (fuel > 0
            && (0..g.degree(w, moves[w]))
                .all(|i| strategy_wins(g, moves, g.step(w, moves[w], i), fuel - 1)))
}

#[test]
fn random_games_match_brute_force() {
    let mut rng = XorShift(0x1234_5678_9abc_def1);
    let (mut won, mut lost) = (0, 0);
    for round in 0..500 {
        let g = random_game(&mut rng);
        let n = g.num_positions();
        for start in 0..n {
            let brute = forces(&g, start, n);
            match synthesize_atl(&g, start) {
                Some(c) => {
                    assert!(brute, "round {round}");
                    assert!(check_atl_reach_cert(&g, start, &c), "round {round}");
                    let r = c.rank[start];
                    assert!(strategy_wins(&g, &c.moves, start, r));
                    assert!(forces(&g, start, r as usize));
                    assert!(
                        r == 0 || !forces(&g, start, r as usize - 1),
                        "rank not minimal"
                    );
                    won += 1;
                }
                None => {
                    assert!(!brute, "round {round}");
                    lost += 1;
                }
            }
        }
    }
    assert!(won > 50 && lost > 50, "{won} / {lost}");
}

// ---- tropical ----

fn e(src: usize, dst: usize, weight: i128) -> Edge {
    Edge { src, dst, weight }
}

fn price(last: i128) -> Vec<i128> {
    vec![0, 2, last]
}

#[test]
fn regression_suboptimal_path_rejected() {
    let g = vec![e(0, 1, 2), e(1, 2, 3), e(0, 2, 4)];
    assert_eq!(path_cost(&g, 0, 2, &[0, 1]), Ok(Some(5)));
    assert!(!check_tropical_dual_cert(
        &g,
        0,
        2,
        &DualCert {
            potential: price(5),
            path: vec![0, 1]
        }
    ));
    assert!(check_tropical_dual_cert(
        &g,
        0,
        2,
        &DualCert {
            potential: price(4),
            path: vec![2]
        }
    ));
    let c = synthesize_tropical(&g, 0, 2).unwrap();
    assert!(check_tropical_dual_cert(&g, 0, 2, &c));
    assert_eq!(c.potential[2], 4);
}

#[test]
fn regression_potential_off_by_one_on_one_edge_rejected() {
    let g = vec![e(0, 1, 2), e(1, 2, 3), e(0, 2, 4)];
    let mut c = DualCert {
        potential: price(4),
        path: vec![2],
    };
    assert!(check_tropical_dual_cert(&g, 0, 2, &c));
    c.potential[1] = 3;
    assert!(!check_tropical_dual_cert(&g, 0, 2, &c));
}

#[test]
fn regression_path_longer_than_edge_count_rejected() {
    let g = vec![e(0, 0, 0)];
    let c = DualCert {
        potential: vec![0],
        path: vec![0, 0],
    };
    assert_eq!(path_cost(&g, 0, 0, &c.path), Ok(Some(0)));
    assert!(!check_tropical_dual_cert(&g, 0, 0, &c));
    assert!(check_tropical_dual_cert(
        &g,
        0,
        0,
        &DualCert {
            potential: vec![0],
            path: vec![0]
        }
    ));
}

#[test]
fn semiring_laws_on_samples() {
    use tropical::*;
    let xs: [Cost; 4] = [None, Some(-3), Some(0), Some(5)];
    for &a in &xs {
        for &b in &xs {
            assert_eq!(best(a, b), best(b, a));
            assert_eq!(extend(a, b), extend(b, a));
            for &c in &xs {
                assert_eq!(best(best(a, b), c), best(a, best(b, c)));
                assert_eq!(
                    extend(a, best(b, c)).unwrap(),
                    best(extend(a, b).unwrap(), extend(a, c).unwrap())
                );
            }
        }
        assert_eq!(extend(Some(0), a), Ok(a));
        assert_eq!(extend(None, a), Ok(None));
        assert_eq!(best(a, a), a);
    }
    assert_eq!(extend(Some(i128::MAX), Some(1)), Err(Overflow));
}

#[test]
fn negative_cycle_detection() {
    let g = vec![e(0, 1, 1), e(1, 2, -2), e(2, 1, 1), e(2, 3, 0)];
    let cyc = negative_cycle_reachable_from(&g, 0)
        .unwrap()
        .expect("cycle");
    assert!(cyc.iter().map(|&i| g[i].weight).sum::<i128>() < 0);
    assert!(synthesize_tropical(&g, 0, 3).is_none());
    assert!(negative_cycle_reachable_from(&g, 3).unwrap().is_none());
}

/// A negative cycle unreachable from `src` still makes every certificate impossible,
/// since the potential inequality is checked on every edge of the graph.
#[test]
fn unreachable_negative_cycle_blocks_certificates() {
    let g = vec![e(0, 1, 1), e(2, 3, -1), e(3, 2, -1)];
    assert!(negative_cycle_reachable_from(&g, 0).unwrap().is_none());
    assert!(find_negative_cycle(&g).unwrap().is_some());
    assert!(synthesize_tropical(&g, 0, 1).is_none());
}

#[test]
fn unreachable_goal_has_no_certificate() {
    let g = vec![e(0, 1, 1), e(2, 0, -5)];
    assert!(synthesize_tropical(&g, 0, 2).is_none());
    let c = synthesize_tropical(&g, 0, 1).unwrap();
    assert!(check_tropical_dual_cert(&g, 0, 1, &c));
    let c = synthesize_tropical(&g, 2, 1).unwrap();
    assert!(check_tropical_dual_cert(&g, 2, 1, &c));
    assert_eq!(c.potential[1], -4);
}

fn brute_cycles_negative(g: &[Edge], n: usize) -> bool {
    fn dfs(g: &[Edge], start: usize, v: usize, cost: i128, seen: &mut Vec<bool>) -> bool {
        g.iter().any(|ed| {
            ed.src == v
                && ((ed.dst == start && cost + ed.weight < 0)
                    || (!seen[ed.dst] && {
                        seen[ed.dst] = true;
                        let r = dfs(g, start, ed.dst, cost + ed.weight, seen);
                        seen[ed.dst] = false;
                        r
                    }))
        })
    }
    (0..n).any(|s| {
        let mut seen = vec![false; n];
        seen[s] = true;
        dfs(g, s, s, 0, &mut seen)
    })
}

fn brute_shortest(g: &[Edge], n: usize, src: usize, goal: usize) -> Option<i128> {
    fn dfs(
        g: &[Edge],
        v: usize,
        goal: usize,
        cost: i128,
        seen: &mut Vec<bool>,
        best: &mut Option<i128>,
    ) {
        if v == goal {
            *best = Some(best.map_or(cost, |b: i128| b.min(cost)));
        }
        for ed in g.iter().filter(|ed| ed.src == v) {
            if !seen[ed.dst] {
                seen[ed.dst] = true;
                dfs(g, ed.dst, goal, cost + ed.weight, seen, best);
                seen[ed.dst] = false;
            }
        }
    }
    let mut seen = vec![false; n];
    seen[src] = true;
    let mut best = None;
    dfs(g, src, goal, 0, &mut seen, &mut best);
    best
}

#[test]
fn random_graphs_match_brute_force() {
    let mut rng = XorShift(0x0bad_cafe_1357_9bdf);
    let (mut certified, mut cyclic) = (0, 0);
    for round in 0..400 {
        let n = 1 + rng.below(7) as usize;
        let m = rng.below(12) as usize;
        let g: Vec<Edge> = (0..m)
            .map(|_| {
                e(
                    rng.below(n as u64) as usize,
                    rng.below(n as u64) as usize,
                    rng.below(10) as i128 - 2,
                )
            })
            .collect();
        let neg = brute_cycles_negative(&g, n);
        let found = find_negative_cycle(&g).unwrap();
        assert_eq!(found.is_some(), neg, "round {round}");
        if let Some(cyc) = found {
            assert!(cyc.iter().map(|&i| g[i].weight).sum::<i128>() < 0);
            for w in 0..cyc.len() {
                assert_eq!(g[cyc[w]].dst, g[cyc[(w + 1) % cyc.len()]].src);
            }
            cyclic += 1;
        }
        for src in 0..n {
            for goal in 0..n {
                let synth = synthesize_tropical(&g, src, goal);
                if neg {
                    assert!(synth.is_none());
                    continue;
                }
                match (brute_shortest(&g, n, src, goal), synth) {
                    (None, None) => {}
                    (Some(k), Some(c)) => {
                        assert!(check_tropical_dual_cert(&g, src, goal, &c), "round {round}");
                        assert_eq!(c.potential[goal], k, "round {round}");
                        certified += 1;
                    }
                    (b, s) => panic!("round {round}: brute {b:?} synth {s:?}"),
                }
            }
        }
    }
    assert!(certified > 100 && cyclic > 10, "{certified} / {cyclic}");
}
