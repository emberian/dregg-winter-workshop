//! `reg_aut`: mirrors of the Lean register-automaton checker, its regressions and `#guard`s, and
//! the run synthesizer against brute-force semantics.

use dsig_certs::reg_aut::*;
use dsig_field::rng::SplitMix64;

/// `Dsig.Automata.session` from `Dsig.Automata.SemiringNfa` (not [`session_protocol`]).
fn lean_session() -> RegAut {
    RegAut {
        registers: 1,
        initial: 0,
        finals: vec![0],
        moves: vec![
            (0, 0, Move { target: 0, guard: Guard::GlobalGap, write: Some(0) }),
            (0, 0, Move { target: 0, guard: Guard::LocalFresh, write: Some(0) }),
        ],
    }
}

const G: Move = Move { target: 0, guard: Guard::GlobalGap, write: Some(0) };
const L: Move = Move { target: 0, guard: Guard::LocalFresh, write: Some(0) };

#[test]
fn regression_stale_session_reused_rejected() {
    let w = [(0, 3u64), (0, 9), (0, 3)];
    assert!(check_reg_aut_run(&lean_session(), &w, &[G, G, L]));
    assert!(!check_reg_aut_run(&lean_session(), &w, &[G, G, G]));
}

#[test]
fn lean_guards() {
    assert!(check_reg_aut_run(&lean_session(), &[(0, 9u64), (0, 3), (0, 6)], &[G, G, G]));
    let a = strictly_increasing();
    let m = a.moves[0].2;
    assert!(check_reg_aut_run(&a, &[(0, 0u64), (0, 1)], &[m, m]));
    assert!(!check_reg_aut_run(&a, &[(0, 7u64), (0, 5)], &[m, m]));
}

#[test]
fn insert_seen_keeps_strictly_decreasing_without_duplicates() {
    let mut seen: Vec<u64> = Vec::new();
    for d in [5, 1, 9, 5, 7, 0, 9] {
        seen = insert_seen(&d, &seen);
        assert!(seen.windows(2).all(|p| p[0] > p[1]));
    }
    assert_eq!(seen, vec![9, 7, 5, 1, 0]);
    for d in 0..11u64 {
        assert_eq!(fresh_gap(&d, &seen), !seen.contains(&d));
    }
}

fn nullifier(rng: &mut SplitMix64) -> [u8; 32] {
    let mut n = [0u8; 32];
    rng.fill(&mut n);
    n
}

#[test]
fn nullifier_uniqueness_over_256_bit_data() {
    let a = distinct_data();
    let mut rng = SplitMix64::new(77);
    let mut w: Vec<(usize, [u8; 32])> = (0..200).map(|_| (0, nullifier(&mut rng))).collect();
    let run = synthesize(&a, &w).expect("distinct nullifiers accepted");
    assert!(check_reg_aut_run(&a, &w, &run));
    // Double spend: replay an earlier nullifier.
    w.push(w[57]);
    assert!(synthesize(&a, &w).is_none());
    let mut forged = run.clone();
    forged.push(a.moves[0].2);
    assert!(!check_reg_aut_run(&a, &w, &forged));
}

#[test]
fn regression_nullifier_differing_in_low_byte_only_is_fresh_but_exact_replay_is_not() {
    let a = distinct_data();
    let mut x = [0xabu8; 32];
    let y = x;
    x[31] ^= 1;
    let m = a.moves[0].2;
    assert!(check_reg_aut_run(&a, &[(0, y), (0, x)], &[m, m]));
    assert!(!check_reg_aut_run(&a, &[(0, y), (0, x), (0, y)], &[m, m, m]));
}

#[test]
fn session_protocol_binds_and_never_reuses_ids() {
    let a = session_protocol();
    let ok = [(0, 10u64), (1, 10), (1, 10), (2, 10), (0, 4), (2, 4)];
    let run = synthesize(&a, &ok).expect("well-formed sessions");
    assert!(check_reg_aut_run(&a, &ok, &run));
    for bad in [
        vec![(0, 10u64), (1, 11), (2, 10)],         // use with the wrong id
        vec![(0, 10u64), (2, 10), (0, 10), (2, 10)], // reopen a closed id
        vec![(0, 10u64), (1, 10)],                   // session left open
    ] {
        assert!(synthesize(&a, &bad).is_none(), "{bad:?}");
    }
}

#[test]
fn regression_move_not_offered_rejected() {
    // A well-guarded move that the automaton does not offer at this state and letter.
    let a = session_protocol();
    let fake = Move { target: 0, guard: Guard::Any, write: None };
    assert!(!check_reg_aut_run(&a, &[(1, 5u64)], &[fake]));
    let oob = Move { target: 1, guard: Guard::GlobalGap, write: Some(3) };
    let mut b = a.clone();
    b.moves.push((0, 0, oob));
    assert!(!check_reg_aut_run(&b, &[(0, 5u64), (2, 5)], &[oob, a.moves[2].2]));
}

/// Data-word semantics straight from `Guard.Allows` and `RegRun` over the raw history.
fn brute_accepts(a: &RegAut, w: &[(usize, u64)]) -> bool {
    fn allows(rs: &[Option<u64>], hist: &[u64], d: u64, g: Guard) -> bool {
        match g {
            Guard::Any => true,
            Guard::Equal(r) => rs[r] == Some(d),
            Guard::LocalFresh => rs.iter().all(|v| *v != Some(d)),
            Guard::GlobalMax => hist.iter().all(|&x| x < d),
            Guard::GlobalGap => !hist.contains(&d),
        }
    }
    fn go(a: &RegAut, q: usize, rs: Vec<Option<u64>>, hist: Vec<u64>, w: &[(usize, u64)]) -> bool {
        let Some((&(c, d), rest)) = w.split_first() else { return a.is_final(q) };
        a.moves_from(q, c).any(|m| {
            allows(&rs, &hist, d, m.guard) && {
                let mut rs2 = rs.clone();
                if let Some(r) = m.write {
                    rs2[r] = Some(d);
                }
                let mut h2 = hist.clone();
                h2.push(d);
                go(a, m.target, rs2, h2, rest)
            }
        })
    }
    go(a, a.initial, vec![None; a.registers], Vec::new(), w)
}

#[test]
fn synthesizer_matches_brute_force_semantics() {
    let guards = [Guard::Any, Guard::Equal(0), Guard::Equal(1), Guard::LocalFresh, Guard::GlobalMax, Guard::GlobalGap];
    let mut rng = SplitMix64::new(4242);
    for _ in 0..300 {
        let states = 1 + (rng.next_u64() % 3) as usize;
        let moves = (0..1 + rng.next_u64() % 6)
            .map(|_| {
                let write = match rng.next_u64() % 3 {
                    0 => None,
                    r => Some(r as usize - 1),
                };
                let m = Move {
                    target: (rng.next_u64() % states as u64) as usize,
                    guard: guards[(rng.next_u64() % 6) as usize],
                    write,
                };
                ((rng.next_u64() % states as u64) as usize, (rng.next_u64() % 2) as usize, m)
            })
            .collect();
        let a = RegAut { registers: 2, initial: 0, finals: vec![(rng.next_u64() % states as u64) as usize], moves };
        let w: Vec<(usize, u64)> = (0..rng.next_u64() % 6).map(|_| ((rng.next_u64() % 2) as usize, rng.next_u64() % 4)).collect();
        let truth = brute_accepts(&a, &w);
        match synthesize(&a, &w) {
            Some(run) => {
                assert!(truth);
                assert!(check_reg_aut_run(&a, &w, &run));
            }
            None => assert!(!truth, "{a:?} {w:?}"),
        }
    }
}
