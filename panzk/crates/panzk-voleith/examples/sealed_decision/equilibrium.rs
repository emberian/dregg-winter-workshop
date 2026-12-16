//! --equilibrium: a contractive ReLU ring. Only the unique winner is public.
//! See docs/notes/equilibrium-slab.md for the integer bounds and controls.
use super::*;

const N: usize = 128;
const WIDTH: usize = 15;
const K: usize = 15;
const PUBLIC: usize = NSHA + N * 8 + JOB;
type Word = Vec<Lin>;
type State = [i32; N];

#[derive(Debug, PartialEq, Clone, Copy)]
enum Rule {
    Release,
    Replay,
    Residual,
    Adaptive,
    // Deliberately incomplete controls. Never used to verify the experiment.
    NoMargin,
    NoResidual,
}

// a + (neg ? -x : x). The caller supplies the signed width.
fn signed_add(b: &mut Builder, a: &[Lin], x: &[Lin], neg: &Lin) -> Word {
    assert_eq!(a.len(), x.len());
    let mut carry = neg.clone();
    let mut result = Vec::new();
    for (j, (p, q)) in a.iter().zip(x).enumerate() {
        let q = q.xor(neg);
        result.push(p.xor(&q).xor(&carry));
        if j + 1 < a.len() {
            carry = b.gate(p.xor(&carry), q.xor(&carry), carry);
        }
    }
    result
}

// G_i(y) = max(0, 256*u_i + d_i*y_(i+1)), keeping the bit below the
// solver's precision for the residual. A zero initial state needs no add.
fn numerator(b: &mut Builder, input: &Word, neg: &Lin, neighbor: Option<&Word>) -> Word {
    let mut z = vec![Lin::zero(); 8];
    z.extend_from_slice(input);
    z.push(z[15].clone());
    if let Some(x) = neighbor {
        let mut rhs = x.clone();
        rhs.resize(17, Lin::zero());
        z = signed_add(b, &z, &rhs, neg);
    }
    let keep = z[16].xor(&Lin::one());
    z[..16]
        .iter()
        .map(|v| b.gate(v.clone(), keep.clone(), Lin::zero()))
        .collect()
}

fn graph(rule: Rule) -> Circuit {
    graph_steps(rule, 1)
}

fn graph_steps(rule: Rule, steps: usize) -> Circuit {
    assert!(steps == 1 || (steps == STEPS && matches!(rule, Rule::Replay | Rule::Residual)));
    let inputs = match rule {
        Rule::Release => NSHA,
        Rule::Replay => PUBLIC,
        Rule::Residual | Rule::Adaptive | Rule::NoMargin | Rule::NoResidual => {
            PUBLIC + steps * N * WIDTH
        }
    };
    let (mut b, mut outputs, weights) = registration(inputs);
    let mut bad = outputs.pop().unwrap();
    for (pos, neg) in &weights {
        bad = b.or(&bad, &pos.xor(neg).xor(&Lin::one()));
    }
    if rule == Rule::Release {
        outputs.push(bad);
        return Circuit::from_rows(inputs, b.rows, outputs).unwrap();
    }
    let mut query: Vec<Word> = (0..N)
        .map(|i| {
            (0..8)
                .map(|j| Lin::wire((NSHA + 8 * i + j) as u32))
                .collect()
        })
        .collect();
    for t in 0..steps {
        let (invalid, id) = layer(&mut b, rule, &weights, &query, PUBLIC + t * N * WIDTH, bad);
        bad = invalid;
        if t + 1 < steps {
            query = block::feedback(&query, &id);
        }
        outputs.extend(id);
    }
    outputs.insert(256, bad);
    Circuit::from_rows(inputs, b.rows, outputs).unwrap()
}

fn layer(
    b: &mut Builder,
    rule: Rule,
    weights: &[(Lin, Lin)],
    query: &[Word],
    candidate: usize,
    mut bad: Lin,
) -> (Lin, Word) {
    let mut y: Vec<Word> = Vec::new();
    if rule == Rule::Replay {
        for _ in 0..K {
            y = (0..N)
                .map(|i| {
                    let z = numerator(b, &query[i], &weights[i].1, y.get((i + 1) % N));
                    z[1..].to_vec()
                })
                .collect();
        }
    } else {
        y = (0..N)
            .map(|i| {
                (0..WIDTH)
                    .map(|j| Lin::wire((candidate + WIDTH * i + j) as u32))
                    .collect()
            })
            .collect();
    }
    let mut any_nonzero = Lin::zero();
    let mut any_two = Lin::zero();
    if matches!(rule, Rule::Residual | Rule::Adaptive | Rule::NoMargin) {
        for i in 0..N {
            let mut z = numerator(b, &query[i], &weights[i].1, Some(&y[(i + 1) % N]));
            z.push(Lin::zero());
            let mut twice = vec![Lin::zero()];
            twice.extend_from_slice(&y[i]);
            twice.push(Lin::zero());
            let r = signed_add(b, &twice, &z, &Lin::one());
            // A two-bit signed residual, i.e. -2 <= 2*y - G(y) <= 1.
            if rule == Rule::Adaptive {
                // In the allowed range, only -2 ends in 10.
                let two = b.gate(r[1].clone(), r[0].xor(&Lin::one()), Lin::zero());
                any_two = b.or(&any_two, &two);
                let nonzero = b.or(&r[0], &r[1]);
                any_nonzero = b.or(&any_nonzero, &nonzero);
            }
            for bit in &r[2..] {
                bad = b.or(&bad, &bit.xor(&r[1]));
            }
        }
    }
    // Top two with multiplicity, so ties never produce a certificate.
    let mut best = y[0].clone();
    let mut second = vec![Lin::zero(); WIDTH];
    let mut id = vec![Lin::zero(); 7];
    for (i, v) in y.iter().enumerate().skip(1) {
        let take = b.greater(v, &best);
        let loser = b.select(&take, &best, v);
        best = b.select(&take, v, &best);
        let promote = b.greater(&loser, &second);
        second = b.select(&promote, &loser, &second);
        let index: Word = (0..7).map(|j| Lin::constant(i >> j & 1 != 0)).collect();
        id = b.select(&take, &index, &id);
    }
    if rule != Rule::NoMargin {
        let mut penalty = vec![Lin::zero(); WIDTH];
        if rule == Rule::Adaptive {
            // any_two implies any_nonzero, so the penalty is twice
            // the exact maximum absolute residual (0, 2 or 4 ticks).
            penalty[1] = any_nonzero.xor(&any_two);
            penalty[2] = any_two;
        } else {
            penalty[2] = Lin::one();
        }
        let threshold = b.add(&second, &penalty);
        best.push(Lin::zero());
        let safe = b.greater(&best, &threshold);
        bad = b.or(&bad, &safe.xor(&Lin::one()));
    }
    (bad, id.into_iter().map(|v| b.pin(v)).collect())
}

fn eval(release: &Release, query: &[u8], y: &State) -> State {
    std::array::from_fn(|i| {
        (256 * i32::from(query[i] as i8) + i32::from(release.weights[i]) * y[(i + 1) % N]).max(0)
    })
}
fn solve(release: &Release, query: &[u8], steps: usize) -> State {
    (0..steps).fold([0; N], |y, _| eval(release, query, &y).map(|z| z / 2))
}
fn decision(y: &State) -> (u8, i32) {
    let id = (0..N).rev().max_by_key(|&i| y[i]).unwrap();
    let rival = (0..N).filter(|&i| i != id).map(|i| y[i]).max().unwrap();
    (id as u8, y[id] - rival)
}
fn claim(release: &Release, query: &[u8], id: u8) -> Statement {
    Statement {
        pin: release.digest(),
        requests: vec![Request {
            query: query.to_vec(),
            job: random(),
            tokens: vec![id],
        }],
    }
}

fn instance<'a>(g: &'a Circuit, s: &Statement) -> Instance<'a> {
    let answers = if g.inputs() == NSHA {
        assert!(s.requests.is_empty());
        vec![]
    } else {
        assert_eq!(s.requests.len(), 1);
        let q = &s.requests[0];
        assert_eq!(q.query.len(), N);
        assert_eq!(257 + q.tokens.len() * 7, g.outputs().len());
        assert!(q.tokens.iter().all(|&id| usize::from(id) < N));
        q.tokens
            .iter()
            .flat_map(|&id| bits(&[id]).into_iter().take(7))
            .collect()
    };
    pinned_instance(g, &s.pin, |block| s.inputs(block), answers)
}
fn witness(g: &Circuit, release: &Release, s: &Statement, y: &State) -> Vec<bool> {
    witness_steps(g, release, s, std::slice::from_ref(y))
}
fn witness_steps(g: &Circuit, release: &Release, s: &Statement, states: &[State]) -> Vec<bool> {
    let mut input = s.inputs(&pad(&release.message())[0]);
    if g.inputs() > PUBLIC {
        for &x in states.iter().flatten() {
            assert!((0..1 << WIDTH).contains(&x));
            input.extend(bits(&x.to_le_bytes()).into_iter().take(WIDTH));
        }
    }
    g.eval(&input)
}
fn satisfied(g: &Circuit, s: &Statement, w: &[bool]) -> bool {
    let i = instance(g, s);
    i.fixed.iter().all(|&(j, v)| w[j as usize] == v)
        && i.claims.iter().all(|(f, v)| f.eval(w) == *v)
}
fn check(g: &Circuit, s: &Statement, wire: &[u8]) -> bool {
    Slab::from_instance(instance(g, s)).check(s, wire).is_some()
}

fn measure(cases: [(Rule, &Circuit, &Statement); 3], release: &Release, y: &State) -> [Vec<u8>; 3] {
    let mut runs = cases.map(|(rule, g, s)| {
        let t = Instant::now();
        let w = witness(g, release, s, y);
        let trace = t.elapsed().as_secs_f64() * 1e6;
        assert!(satisfied(g, s, &w));
        println!(
            "equilibrium rule={rule:?} rows={} wires={} segment_bits={} witness_us={trace:.3}",
            g.rows().len(),
            g.wires(),
            1usize << g.segment_vars()
        );
        let warm = Slab::from_instance(instance(g, s)).issue(s, &w);
        assert!(check(g, s, &warm));
        (w, warm)
    });
    // Rotate the three graphs so all sample the same load on the build host.
    for rep in 0..9 {
        for offset in 0..3 {
            let i = (offset + rep) % 3;
            let (rule, g, s) = cases[i];
            let (w, previous) = &mut runs[i];
            let t = Instant::now();
            let wire = Slab::from_instance(instance(g, s)).issue(s, w);
            let prove_ms = t.elapsed().as_secs_f64() * 1e3;
            let t = Instant::now();
            assert!(check(g, s, &wire));
            let verify_ms = t.elapsed().as_secs_f64() * 1e3;
            assert_ne!(wire, *previous);
            println!(
                "equilibrium rule={rule:?} rep={rep} bytes={} prove_ms={prove_ms:.3} verify_ms={verify_ms:.3}",
                wire.len()
            );
            *previous = wire;
        }
    }
    runs.map(|(_, wire)| wire)
}

// Keep all fractional bits through step 32 as a separate decision oracle.
// The real fixed point differs by at most 127 units at this scale.
fn exact_decision(release: &Release, query: &[u8]) -> Option<u8> {
    let mut v = [0i64; N];
    for t in 0..32 {
        v = std::array::from_fn(|i| {
            ((i64::from(query[i] as i8) << t) + i64::from(release.weights[i]) * v[(i + 1) % N])
                .max(0)
        });
    }
    let id = (0..N).max_by_key(|&i| v[i]).unwrap();
    (0..N)
        .all(|i| i == id || v[id] - v[i] > 254)
        .then_some(id as u8)
}

fn differential(direct: &Circuit, single: &Circuit) {
    let mut rng = XofRng::from_seed([41; 32]);
    let mut accepted = 0;
    for n in 0..64 {
        let release = Release {
            weights: std::array::from_fn(|_| if rng.next_u64() & 1 == 1 { 1 } else { -1 }),
            salt: random(),
        };
        let query: [u8; N] = match n {
            0 => [0; N],
            1 => [127; N],
            2 => [128; N],
            _ => std::array::from_fn(|_| rng.next_u64() as u8),
        };
        let y = solve(&release, &query, K);
        let (id, gap) = decision(&y);
        let s = claim(&release, &query, id);
        assert!(
            eval(&release, &query, &y)
                .iter()
                .zip(y)
                .all(|(g, v)| (-2..=1).contains(&(2 * v - g)))
        );
        for g in [direct, single] {
            let w = witness(g, &release, &s, &y);
            assert_eq!(satisfied(g, &s, &w), gap > 4);
        }
        if gap > 4 {
            assert_eq!(exact_decision(&release, &query), Some(id));
            accepted += 1;
        }
    }
    println!(
        "equilibrium differential=64 certified={accepted} abstained={}",
        64 - accepted
    );
}

fn reject_edits(g: &Circuit, s: &Statement, wire: &[u8]) {
    for which in 0..4 {
        let mut altered = s.clone();
        match which {
            0 => altered.pin[1] ^= 1,
            1 => altered.requests[0].job[0] ^= 1,
            2 => altered.requests[0].query[N - 1] ^= 1,
            _ => altered.requests[0].tokens[0] ^= 64,
        }
        assert!(!check(g, &altered, wire));
    }
    let mut broken = wire.to_vec();
    broken[wire.len() / 2] ^= 1;
    assert!(!check(g, s, &broken));
    assert!(!check(g, s, &wire[..wire.len() - 1]));
}

// A genuine proof of a false winner under the weaker rule. Also evaluate
// the same assignment against the full graph to isolate the failed check.
fn ablation(single: &Circuit, rule: Rule, release: &Release, query: &[u8], y: &State) {
    let (id, gap) = decision(y);
    assert_ne!(exact_decision(release, query).unwrap(), id);
    assert_eq!(gap > 4, rule == Rule::NoResidual);
    let s = claim(release, query, id);
    let weak = graph(rule);
    let w = witness(&weak, release, &s, y);
    assert!(satisfied(&weak, &s, &w));
    let wire = Slab::from_instance(instance(&weak, &s)).issue(&s, &w);
    assert!(check(&weak, &s, &wire));
    assert!(!check(single, &s, &wire));
    let full = witness(single, release, &s, y);
    assert!(single.outputs()[256].eval(&full));
    assert!(!satisfied(single, &s, &full));
}

fn controls(direct: &Circuit, single: &Circuit) {
    let mut release = Release {
        weights: [1; N],
        salt: random(),
    };
    let mut query = [0; N];
    query[0] = 32;
    query[64] = 32;
    query[9] = 1;
    query[63] = 128;
    query[127] = 128;
    // Scaled equilibria 4096.25 and 4096. Lowering the rounded first
    // coordinate by one still passes the residual and flips the winner.
    let mut y = solve(&release, &query, K);
    y[0] -= 1;
    ablation(single, Rule::NoMargin, &release, &query, &y);
    // The ninth successor contributes exactly a quarter of its input
    // in scaled units. Exercise the strict margin boundary in both graphs.
    for (value, accepted) in [(16, false), (20, true)] {
        query[9] = value;
        let y = solve(&release, &query, K);
        assert_eq!(decision(&y), (0, i32::from(value) / 4));
        let s = claim(&release, &query, 0);
        for g in [direct, single] {
            assert_eq!(satisfied(g, &s, &witness(g, &release, &s, &y)), accepted);
        }
    }
    query.fill(128);
    query[0] = 127;
    let mut y = solve(&release, &query, K);
    let s = claim(&release, &query, 0);
    // A non-iterate passes at residual -2. Check both sides of the range.
    for (delta, expected) in [(-2, false), (-1, true), (0, true), (1, false)] {
        y[0] = 16256 + delta;
        assert_eq!(
            satisfied(single, &s, &witness(single, &release, &s, &y)),
            expected
        );
    }
    y[0] = 16256;
    y[2] = 32767; // residual 65534 would alias -2 in signed 16 bits
    ablation(single, Rule::NoResidual, &release, &query, &y);
    release.weights[1] = 0;
    let s = claim(&release, &query, 0);
    let y = solve(&release, &query, K);
    for g in [direct, single] {
        let w = witness(g, &release, &s, &y);
        assert!(g.outputs()[256].eval(&w)); // matching pin, forbidden zero trit
    }
}

#[path = "bonsai.rs"]
pub(super) mod bonsai;

#[path = "equilibrium_block.rs"]
mod block;

pub(super) fn block_experiment() {
    block::experiment();
}

fn fixture() -> (Release, [u8; N]) {
    let mut release = Release {
        weights: random::<N>().map(|v| if v & 1 == 0 { 1 } else { -1 }),
        salt: random(),
    };
    let mut query = random::<N>().map(|v| (v % 127).wrapping_sub(63));
    // Either branch can win. Their first twelve iterates are identical.
    for base in [0, 64] {
        query[base] = 127;
        query[base + 1..base + 12].fill(80);
        query[base + 12] = 96;
        query[base + 13] = 128; // -128
        release.weights[base..base + 11].fill(1);
    }
    release.weights[75] = -release.weights[11];
    (release, query)
}

pub(super) fn experiment() {
    let (mut release, query) = fixture();
    let t = Instant::now();
    for _ in 0..4096 {
        std::hint::black_box(solve(
            std::hint::black_box(&release),
            std::hint::black_box(&query),
            K,
        ));
    }
    let solve_us = t.elapsed().as_secs_f64() * 1e6 / 4096.;
    let y = solve(&release, &query, K);
    let (id, gap) = decision(&y);
    assert_eq!(decision(&solve(&release, &query, 12)).1, 0);
    assert_eq!(gap, 6);
    assert_eq!(id, if release.weights[11] > 0 { 0 } else { 64 });
    assert_eq!(exact_decision(&release, &query), Some(id));
    let s = claim(&release, &query, id);
    let pin = Statement {
        pin: s.pin,
        requests: Vec::new(),
    };
    let base = graph(Rule::Release);
    let direct = graph(Rule::Replay);
    let single = graph(Rule::Residual);
    println!(
        "equilibrium n={N} steps={K} sha_rows={} solve_us={solve_us:.3}",
        sha256().rows().len()
    );
    let [_, replay, residual] = measure(
        [
            (Rule::Release, &base, &pin),
            (Rule::Replay, &direct, &s),
            (Rule::Residual, &single, &s),
        ],
        &release,
        &y,
    );
    assert!(!check(&direct, &s, &residual));
    assert!(!check(&single, &s, &replay));
    reject_edits(&direct, &s, &replay);
    reject_edits(&single, &s, &residual);
    release.weights.swap(11, 75);
    let switched = solve(&release, &query, K);
    assert_eq!(decision(&switched), (id ^ 64, 6));
    assert_eq!(exact_decision(&release, &query), Some(id ^ 64));
    for g in [&direct, &single] {
        let other = claim(&release, &query, id ^ 64);
        assert!(satisfied(
            g,
            &other,
            &witness(g, &release, &other, &switched)
        ));
    }
    differential(&direct, &single);
    controls(&direct, &single);
    println!(
        "PASS equilibrium replay=true residual=true altered_statements_and_proofs_rejected=true margin_and_residual_controls=true"
    );
}
