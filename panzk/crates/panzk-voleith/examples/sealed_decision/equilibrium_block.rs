//! Eight causal equilibrium decisions with an in-circuit public feedback rule.
use super::*;

type Query = [u8; N];
type Trace = [State; STEPS];

// q'[i] = q[i+1] XOR rotl8(128 | id, i mod 8), cyclically.
// Read the actual output wires. No caller-provided successor queries.
pub(super) fn feedback(query: &[Word], id: &Word) -> Vec<Word> {
    let mut byte = id.clone();
    byte.push(Lin::one());
    (0..N)
        .map(|i| {
            (0..8)
                .map(|j| query[(i + 1) % N][j].xor(&byte[(8 + j - i % 8) % 8]))
                .collect()
        })
        .collect()
}

fn advance(q: &Query, id: u8) -> Query {
    std::array::from_fn(|i| q[(i + 1) % N] ^ (128 | id).rotate_left((i % 8) as u32))
}

// A standalone receipt binds the *history*, even when two histories
// collide under the inexpensive state update. The verifier reconstructs
// these inputs itself, using only the initial public request and answers.
fn step(s: &Statement, history: &[u8], token: u8) -> Statement {
    let req = &s.requests[0];
    let mut q: Query = req.query.as_slice().try_into().unwrap();
    for &id in history {
        q = advance(&q, id);
    }
    let mut label = b"epoch27/equilibrium-block/prefix/v1".to_vec();
    label.extend(s.pin);
    label.extend(req.job);
    label.extend(&req.query);
    label.push(history.len() as u8);
    label.extend(history);
    Statement {
        pin: s.pin,
        requests: vec![Request {
            query: q.to_vec(),
            job: hash(&label),
            tokens: vec![token],
        }],
    }
}

fn prefix(s: &Statement, t: usize) -> Statement {
    let ids = &s.requests[0].tokens;
    step(s, &ids[..t], ids[t])
}

fn generate() -> (Release, Statement, Trace) {
    // Diagnostic selection only. Require the first two IDs to differ and
    // both crossed histories to admit a distinct, certifiable third answer.
    loop {
        let (release, initial) = fixture();
        let mut q = initial;
        let mut ids = Vec::new();
        let mut states = [[0; N]; STEPS];
        for y in &mut states {
            *y = solve(&release, &q, K);
            let (id, gap) = decision(y);
            if gap <= 4 {
                break;
            }
            assert_eq!(exact_decision(&release, &q), Some(id));
            ids.push(id);
            q = advance(&q, id);
        }
        if ids.len() != STEPS || ids[0] == ids[1] {
            continue;
        }
        let mut s = claim(&release, &initial, ids[0]);
        s.requests[0].tokens = ids;
        if wrong_histories(&s).iter().all(|history| {
            let altered = step(&s, history, 0);
            let (id, gap) = decision(&solve(&release, &altered.requests[0].query, K));
            gap > 4 && id != s.requests[0].tokens[2]
        }) {
            return (release, s, states);
        }
    }
}

fn wrong_histories(s: &Statement) -> [Vec<u8>; 2] {
    let ids = &s.requests[0].tokens;
    [vec![ids[1], ids[0]], vec![ids[1]]]
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Plan {
    Shared,
    Singles,
    Replay,
}

// The caller chooses the trusted graph and plan. The prover supplies no
// intermediate queries, job tags, prefix lengths, or graph descriptors.
fn verify_block(plan: Plan, g: &Circuit, s: &Statement, proofs: &[Vec<u8>]) -> bool {
    let [req] = s.requests.as_slice() else {
        return false;
    };
    if req.query.len() != N || req.tokens.len() != STEPS || req.tokens.iter().any(|&v| v >= 128) {
        return false;
    }
    if plan == Plan::Singles {
        proofs.len() == STEPS
            && proofs
                .iter()
                .enumerate()
                .all(|(t, wire)| check(g, &prefix(s, t), wire))
    } else {
        proofs.len() == 1 && check(g, s, &proofs[0])
    }
}

fn run(
    plan: Plan,
    g: &Circuit,
    s: &Statement,
    states: &Trace,
    release: &Release,
    rep: usize,
) -> Vec<Vec<u8>> {
    let count = if plan == Plan::Singles { STEPS } else { 1 };
    let mut proofs = Vec::new();
    let mut trace_ms = 0.;
    let mut prove_ms = 0.;
    for t in 0..count {
        let start = Instant::now();
        let req = if plan == Plan::Singles {
            prefix(s, t)
        } else {
            s.clone()
        };
        let ys = if plan == Plan::Singles {
            &states[t..=t]
        } else {
            &states[..]
        };
        let w = witness_steps(g, release, &req, ys);
        trace_ms += start.elapsed().as_secs_f64() * 1e3;
        assert!(satisfied(g, &req, &w));
        let start = Instant::now();
        let proof = Slab::from_instance(instance(g, &req)).issue(&req, &w);
        prove_ms += start.elapsed().as_secs_f64() * 1e3;
        proofs.push(proof);
    }
    let start = Instant::now();
    assert!(verify_block(plan, g, s, &proofs));
    let verify_ms = start.elapsed().as_secs_f64() * 1e3;
    let bytes: usize = proofs.iter().map(Vec::len).sum();
    println!(
        "equilibrium-block plan={plan:?} rep={rep} proofs={count} rows={} wires={} bytes={bytes} witness_ms={trace_ms:.3} prove_ms={prove_ms:.3} verify_ms={verify_ms:.3}",
        g.rows().len() * count,
        g.wires() * count
    );
    proofs
}

fn controls(
    release: &Release,
    s: &Statement,
    states: &Trace,
    shared: &Circuit,
    one: &Circuit,
    shared_wires: &[Vec<u8>],
    mut singles: Vec<Vec<u8>>,
) {
    reject_edits(shared, s, &shared_wires[0]);
    assert!(!verify_block(Plan::Singles, one, s, &singles[1..]));
    singles.swap(0, 1);
    assert!(!verify_block(Plan::Singles, one, s, &singles));
    singles.swap(0, 1);
    for t in 0..STEPS {
        let mut changed = s.clone();
        changed.requests[0].tokens[t] ^= 1;
        assert!(!verify_block(Plan::Shared, shared, &changed, shared_wires));
    }
    let mut short = s.clone();
    short.requests[0].tokens.pop();
    assert!(!verify_block(Plan::Shared, shared, &short, shared_wires));
    assert!(!verify_block(Plan::Singles, one, &short, &singles));
    for history in wrong_histories(s) {
        let mut wrong = step(s, &history, 0);
        let query = &wrong.requests[0].query;
        let y = solve(release, query, K);
        let id = decision(&y).0;
        assert_eq!(exact_decision(release, query), Some(id));
        assert_ne!(id, s.requests[0].tokens[2]);
        wrong.requests[0].tokens[0] = id;
        let w = witness(one, release, &wrong, &y);
        let wire = Slab::from_instance(instance(one, &wrong)).issue(&wrong, &w);
        assert!(check(one, &wrong, &wire));
        assert!(!check(one, &prefix(s, 2), &wire));
        // Even if the verifier were given the wrong third ID as well, the
        // proof's history and the private candidate both fail independently.
        let mut spliced = s.clone();
        spliced.requests[0].tokens[2] = id;
        let slot = prefix(&spliced, 2);
        assert!(!check(one, &slot, &wire));
        assert!(one.outputs()[256].eval(&witness(one, release, &slot, &y)));
        let mut altered = *states;
        altered[2] = y;
        let w = witness_steps(shared, release, &spliced, &altered);
        assert!(shared.outputs()[256].eval(&w));
        assert!(!satisfied(shared, &spliced, &w));
    }
    // The XOR state alone loses information. Flip bit 0 in the first ID
    // and bit 1 in the second. Their contributions to q_2 cancel exactly.
    let ids = &s.requests[0].tokens;
    let alias = step(s, &[ids[0] ^ 1, ids[1] ^ 2], ids[2]);
    let honest = prefix(s, 2);
    assert_eq!(alias.requests[0].query, honest.requests[0].query);
    assert_ne!(alias.requests[0].job, honest.requests[0].job);
    let w = witness(one, release, &alias, &states[2]);
    singles[2] = Slab::from_instance(instance(one, &alias)).issue(&alias, &w);
    assert!(check(one, &alias, &singles[2]));
    assert!(!verify_block(Plan::Singles, one, s, &singles));
}

pub(super) fn experiment() {
    let (release, s, states) = generate();
    let shared = graph_steps(Rule::Residual, STEPS);
    let one = graph(Rule::Residual);
    let replay = graph_steps(Rule::Replay, STEPS);
    let plans = [
        (Plan::Shared, &shared),
        (Plan::Singles, &one),
        (Plan::Replay, &replay),
    ];
    let mut receipts = Vec::new();
    let mut singles = Vec::new();
    for rep in 0..=6 {
        for offset in 0..plans.len() {
            let (plan, g) = plans[(rep + offset) % plans.len()];
            let proofs = run(plan, g, &s, &states, &release, rep);
            if plan == Plan::Shared {
                assert_ne!(receipts, proofs);
                receipts = proofs;
            } else if plan == Plan::Singles {
                singles = proofs;
            }
        }
    }
    controls(&release, &s, &states, &shared, &one, &receipts, singles);
    println!(
        "PASS equilibrium-block steps={STEPS} shared_signs=true in_circuit_feedback=true crossed_omitted_and_colliding_histories_rejected=true"
    );
}
