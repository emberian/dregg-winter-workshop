//! Horn statements with committed secret facts: transitive closure over public and secret edges.
use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;
use witness_enc::horn::{build, commit, holds, Atom, Evidence, Fact, Program, Rule, Statement, Step, Term};
use witness_enc::params::Params;
use witness_enc::scheme::{decrypt, decrypt_forced, encrypt, DecryptOptions, Outcome};

const EDGE: u32 = 1;
const PATH: u32 = 2;

/// path(x, y) :- edge(x, y).   path(x, z) :- path(x, y), edge(y, z).
fn closure() -> Program {
    use Term::Var;
    Program {
        width: 2,
        rules: vec![
            Rule { head: Atom { rel: PATH, args: vec![Var(0), Var(1)] }, body: vec![Atom { rel: EDGE, args: vec![Var(0), Var(1)] }] },
            Rule {
                head: Atom { rel: PATH, args: vec![Var(0), Var(2)] },
                body: vec![Atom { rel: PATH, args: vec![Var(0), Var(1)] }, Atom { rel: EDGE, args: vec![Var(1), Var(2)] }],
            },
        ],
    }
}

fn edge(a: u32, b: u32) -> Fact {
    (EDGE, vec![a, b])
}

fn path(a: u32, b: u32) -> Fact {
    (PATH, vec![a, b])
}

/// Public edges 1 -> 2 -> 3; secret edges 3 -> 4 -> 5; goal path(1, 5).
fn setup(goal: Fact) -> (Statement, Evidence) {
    let secret = vec![edge(3, 4), edge(4, 5)];
    let st = Statement {
        program: closure(),
        public: vec![edge(1, 2), edge(2, 3)],
        secret_rels: vec![EDGE],
        secret_count: 2,
        commitment: commit(2, &secret),
        steps: 4,
        goal,
        bits: 4,
    };
    // Facts: 0, 1 public; 2, 3 secret; steps 4.. derived.
    let ev = Evidence {
        secret,
        derivation: vec![
            Step { rule: 0, env: vec![1, 2, 0], uses: vec![0, 0] },
            Step { rule: 1, env: vec![1, 2, 3], uses: vec![4, 1] },
            Step { rule: 1, env: vec![1, 3, 4], uses: vec![5, 2] },
            Step { rule: 1, env: vec![1, 4, 5], uses: vec![6, 3] },
        ],
        goal_step: 3,
    };
    (st, ev)
}

#[test]
fn a_derivation_through_committed_secret_edges_is_a_witness() {
    let (st, ev) = setup(path(1, 5));
    assert!(holds(&st, &ev).unwrap());
    let all: Vec<Fact> = st.public.iter().chain(&ev.secret).cloned().collect();
    assert!(st.program.least_model(&all).contains(&path(1, 5)));
    let (s, w) = build(&st, Some(&ev)).unwrap();
    let (s2, _) = build(&st, None).unwrap();
    assert_eq!(s, s2, "the statement must not depend on the evidence");
    s.check(&w.unwrap()).unwrap();
    eprintln!("closure statement: N = {}, n_c = {}, F_max = {}", s.unknowns, s.constraints.len(), s.fmax());
}

/// Each tampering is caught by the native check, and the honest assignment of the original
/// evidence fails the tampered statement.
#[test]
fn a_wrong_commitment_goal_or_step_is_refused() {
    let (st, ev) = setup(path(1, 5));
    let (_, w) = build(&st, Some(&ev)).unwrap();
    let w = w.unwrap();
    let mut other_commit = st.clone();
    other_commit.commitment = commit(2, &[edge(3, 4), edge(4, 6)]);
    let mut other_goal = st.clone();
    other_goal.goal = path(1, 4);
    for (name, bad) in [("commitment", &other_commit), ("goal", &other_goal)] {
        assert!(!holds(bad, &ev).unwrap(), "{name}");
        let (s, _) = build(bad, None).unwrap();
        assert!(s.check(&w).is_err(), "{name}: the old witness satisfies the changed statement");
    }
    let mut skip = ev.clone();
    skip.derivation[2].uses = vec![4, 2]; // path(1,2) with edge(3,4): no common node
    assert!(!holds(&st, &skip).unwrap());
    assert!(build(&st, Some(&skip)).is_err());
}

#[test]
fn an_unreachable_goal_is_not_in_the_least_model() {
    let (st, ev) = setup(path(1, 6));
    let all: Vec<Fact> = st.public.iter().chain(&ev.secret).cloned().collect();
    assert!(!st.program.least_model(&all).contains(&path(1, 6)));
    assert!(!holds(&st, &ev).unwrap());
}

/// A Horn statement with constraints of many products goes through the scheme: the witness
/// decrypts, and a non-witness forced through the truncating path is refused.
#[test]
fn horn_round_trip_at_toy_parameters() {
    let (st, ev) = setup(path(1, 5));
    let (s, w) = build(&st, Some(&ev)).unwrap();
    let w = w.unwrap();
    let p = Params::insecure_toy();
    let mut ct = vec![];
    encrypt(&s, &p, b"horn", &mut ct, &mut ChaCha20Rng::seed_from_u64(21)).unwrap();
    let (out, _) = decrypt(&s, &p, &w, &mut &ct[..], &DecryptOptions::default()).unwrap();
    assert!(matches!(out, Outcome::Message(ref m) if m == b"horn"));
    let mut bad = w.clone();
    let flip = s.unknowns / 2;
    bad[flip] ^= 1;
    assert!(s.check(&bad).is_err());
    let (out, _) = decrypt_forced(&s, &p, &bad, &mut &ct[..], &DecryptOptions::default()).unwrap();
    assert!(matches!(out, Outcome::Refused));
}

/// With no secret facts the commitment must be that of the empty encoding: a statement with any
/// other commitment is refused, since nothing in the system could check it.
#[test]
fn a_commitment_without_secret_facts_must_be_the_empty_one() {
    let (mut st, _) = setup(path(1, 2));
    st.secret_count = 0;
    st.secret_rels = vec![];
    st.public = vec![edge(1, 2)];
    st.steps = 1;
    st.commitment = [0u8; 32];
    assert!(build(&st, None).is_err());
    st.commitment = commit(2, &[]);
    let ev = Evidence { secret: vec![], derivation: vec![Step { rule: 0, env: vec![1, 2, 0], uses: vec![0, 0] }], goal_step: 0 };
    let (s, w) = build(&st, Some(&ev)).unwrap();
    s.check(&w.unwrap()).unwrap();
}

/// Every Boolean assignment of a small statement: q(x) :- p(x) over public p(0) and p(1), two
/// steps, one-bit values, so the fact selectors pick among two and three candidates. The system
/// is satisfiable exactly when some step can derive the goal: a q fact of the least model. The
/// public p(1) is in the least model but no step derives it, so it must be unsatisfiable (a goal
/// check that ignored the relation id would accept it).
#[test]
fn a_small_statement_is_satisfiable_exactly_for_derivable_goals() {
    let prog = Program { width: 1, rules: vec![Rule { head: Atom { rel: 1, args: vec![Term::Var(0)] }, body: vec![Atom { rel: 0, args: vec![Term::Var(0)] }] }] };
    let public: Vec<Fact> = vec![(0, vec![0]), (0, vec![1])];
    let model = prog.least_model(&public);
    for goal in [(1u32, vec![0u32]), (1, vec![1]), (0, vec![0]), (0, vec![1])] {
        let st = Statement { program: prog.clone(), public: public.clone(), secret_rels: vec![], secret_count: 0, commitment: commit(1, &[]), steps: 2, goal: goal.clone(), bits: 1 };
        let (s, _) = build(&st, None).unwrap();
        assert!(s.unknowns <= 22, "{} unknowns is too many to enumerate", s.unknowns);
        let mut w = vec![0u8; s.unknowns + 1];
        w[0] = 1;
        let sat = (0u64..1 << s.unknowns).any(|m| {
            for i in 0..s.unknowns {
                w[i + 1] = ((m >> i) & 1) as u8;
            }
            s.check(&w).is_ok()
        });
        let derivable = goal.0 == 1 && model.contains(&goal);
        assert_eq!(sat, derivable, "goal {goal:?}: {} unknowns", s.unknowns);
    }
}
