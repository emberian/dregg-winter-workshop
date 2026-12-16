//! --lossless: signed H4/2, private successor amplitudes, public argmax.
use super::*;

const T: usize = 32;
const PUBLIC: usize = NSHA + JOB + 12;
type Word = Vec<Lin>;
type State = [Word; 4];
type Trace = [[u8; 4]; T];

#[derive(Debug, Clone, Copy, PartialEq)]
enum Rule {
    Bounds,
    Direct,
    NoNorm,
    NoBounds,
}

// Fixed-width a +/- b. All calls have a signed range proof in the host
// dimensions (see lossless-proof.md), so discarding final carry is exact.
fn combine(b: &mut Builder, a: &[Lin], rhs: &[Lin], subtract: bool) -> Word {
    assert_eq!(a.len(), rhs.len());
    let inv = Lin::constant(subtract);
    let mut carry = inv.clone();
    let mut out = Vec::new();
    for (i, (x, y)) in a.iter().zip(rhs).enumerate() {
        let y = y.xor(&inv);
        out.push(x.xor(&y).xor(&carry));
        if i + 1 < a.len() {
            carry = b.gate(x.xor(&carry), y.xor(&carry), carry);
        }
    }
    out
}

// Negation of a signed word iff flip. Used for the private sign schedule
// in both graphs, and to take absolute values only in the direct graph.
fn negate(b: &mut Builder, x: &[Lin], flip: &Lin) -> Word {
    let mut carry = flip.clone();
    let mut out = Vec::new();
    for (i, bit) in x.iter().enumerate() {
        let y = bit.xor(flip);
        out.push(y.xor(&carry));
        if i + 1 < x.len() {
            carry = b.gate(y, carry, Lin::zero());
        }
    }
    out
}

fn walsh(b: &mut Builder, x: &State, signs: &[(Lin, Lin)]) -> State {
    let mut v: State = std::array::from_fn(|i| {
        let mut input = x[i].clone();
        input.resize(7, Lin::zero());
        negate(b, &input, &signs[i].1)
    });
    for bit in [1, 2] {
        v = std::array::from_fn(|i| combine(b, &v[i & !bit], &v[i | bit], i & bit != 0));
    }
    v
}

fn norm(b: &mut Builder, x: &State) -> Word {
    let squares: State = std::array::from_fn(|i| {
        let mut acc = vec![Lin::zero(); 8];
        for j in 0..4 {
            let mut term = vec![Lin::zero(); 8];
            for k in 0..4 {
                term[j + k] = b.gate(x[i][j].clone(), x[i][k].clone(), Lin::zero());
            }
            acc = b.add(&acc, &term);
            acc.pop(); // partial squares are at most 225
        }
        acc
    });
    let lo = b.add(&squares[0], &squares[1]);
    let hi = b.add(&squares[2], &squares[3]);
    b.add(&lo, &hi)
}

fn graph(rule: Rule) -> Circuit {
    let inputs = if rule == Rule::Direct {
        PUBLIC
    } else {
        PUBLIC + T * 16
    };
    let (mut b, mut outputs, weights) = registration(inputs);
    let mut bad = outputs.pop().unwrap();
    for (p, n) in &weights {
        bad = b.or(&bad, &p.xor(n).xor(&Lin::one())); // signs only
    }
    let mut state: State = std::array::from_fn(|i| {
        let mut x: Word = (0..3)
            .map(|j| Lin::wire((NSHA + JOB + 3 * i + j) as u32))
            .collect();
        x.push(Lin::zero());
        x
    });
    let start = state.clone();
    for t in 0..T {
        let sums = walsh(&mut b, &state, &weights[4 * t..4 * t + 4]);
        state = std::array::from_fn(|i| {
            let s = &sums[i];
            bad = b.or(&bad, &s[0]); // exact half
            if rule == Rule::Direct {
                let mag = negate(&mut b, s, &s[6]);
                bad = b.or(&bad, &mag[5]); // |sum| <= 60, check half fits 4 bits
                mag[1..5].to_vec()
            } else {
                let y: Word = (0..4)
                    .map(|j| Lin::wire((PUBLIC + 16 * t + 4 * i + j) as u32))
                    .collect();
                if rule != Rule::NoBounds {
                    let mut twice = vec![Lin::zero()];
                    twice.extend_from_slice(&y);
                    twice.resize(8, Lin::zero());
                    let mut signed = s.clone();
                    signed.push(s[6].clone());
                    for subtract in [false, true] {
                        let slack = combine(&mut b, &twice, &signed, subtract);
                        bad = b.or(&bad, &slack[7]);
                    }
                }
                y
            }
        });
        let mut best = state[0].clone();
        let mut id = vec![Lin::zero(); 2];
        for (j, candidate) in state.iter().enumerate().skip(1) {
            let take = b.greater(candidate, &best);
            best = b.select(&take, candidate, &best);
            id = b.select(
                &take,
                &[Lin::constant(j & 1 != 0), Lin::constant(j & 2 != 0)],
                &id,
            );
        }
        outputs.extend(id.iter().cloned().map(|v| b.pin(v)));
        if t + 1 < T {
            for (k, bit) in id.iter().enumerate() {
                state =
                    std::array::from_fn(|i| b.select(bit, &state[(i + (1 << k)) % 4], &state[i]));
            }
        }
    }
    if matches!(rule, Rule::Bounds | Rule::NoBounds) {
        let initial = norm(&mut b, &start);
        let end = norm(&mut b, &state);
        for (x, y) in initial.iter().zip(end) {
            bad = b.or(&bad, &x.xor(&y));
        }
    }
    outputs.insert(256, bad);
    Circuit::from_rows(inputs, b.rows, outputs).unwrap()
}

fn argmax(x: &[u8; 4]) -> u8 {
    (0..4).rev().max_by_key(|&i| x[i]).unwrap() as u8
}

fn reference(model: &Release, mut x: [u8; 4]) -> Trace {
    std::array::from_fn(|t| {
        let y = std::array::from_fn(|i: usize| {
            let dot: i32 = (0..4)
                .map(|j| {
                    let h = if (i & j).count_ones() % 2 == 0 { 1 } else { -1 };
                    h * i32::from(model.weights[t * 4 + j]) * i32::from(x[j])
                })
                .sum();
            assert_eq!(dot % 2, 0);
            (dot.abs() / 2) as u8
        });
        x = y;
        x.rotate_left(argmax(&y) as usize);
        y
    })
}

#[derive(Clone)]
struct Claim {
    pin: [u8; 32],
    job: [u8; 32],
    start: [u8; 4],
    ids: [u8; T],
}
impl Claim {
    fn input(&self, block: &[u8; 64]) -> Vec<bool> {
        let mut input = sha256_inputs(&H0, block);
        input.extend(bits(&self.job));
        for &x in &self.start {
            input.extend(bits(&[x]).into_iter().take(3));
        }
        input
    }
    fn instance<'a>(&self, g: &'a Circuit) -> Instance<'a> {
        let answers = self
            .ids
            .iter()
            .flat_map(|&id| [id & 1 != 0, id & 2 != 0])
            .collect();
        pinned_instance(g, &self.pin, |block| self.input(block), answers)
    }
    fn witness(&self, g: &Circuit, release: &Release, trace: &Trace) -> Vec<bool> {
        let mut input = self.input(&pad(&release.message())[0]);
        if g.inputs() > PUBLIC {
            for &y in trace.iter().flatten() {
                assert!(y < 16);
                input.extend(bits(&[y]).into_iter().take(4));
            }
        }
        g.eval(&input)
    }
    fn check(&self, g: &Circuit, wire: &[u8]) -> bool {
        if self.start.iter().any(|&x| x >= 8) || self.ids.iter().any(|&id| id >= 4) {
            return false;
        }
        let i = self.instance(g);
        let p = Params::qrom_f();
        let shape = Shape::new(&i, &p).unwrap();
        Proof::from_bytes(wire, &shape, &p).is_ok_and(|proof| verify(&i, &p, &proof).is_ok())
    }
}

// Exercise every possible sign column with zeros, ties, the maximum
// initial norm and asymmetric inputs. Compare both graphs with integer H4.
fn differential(full: &Circuit, direct: &Circuit) {
    for mask in 0..16 {
        let mut model = Release {
            weights: std::array::from_fn(|i| if mask >> (i % 4) & 1 != 0 { -1 } else { 1 }),
            salt: random(),
        };
        for start in [[0; 4], [7; 4], [1, 3, 5, 7], [0, 1, 2, 5]] {
            let trace = reference(&model, start);
            let s = Claim {
                pin: model.digest(),
                job: random(),
                start,
                ids: trace.each_ref().map(argmax),
            };
            for graph in [full, direct] {
                let w = s.witness(graph, &model, &trace);
                assert!(
                    s.instance(graph)
                        .claims
                        .iter()
                        .all(|(f, b)| f.eval(&w) == *b)
                );
            }
        }
        if mask == 0 {
            let mut s = Claim {
                pin: model.digest(),
                job: random(),
                start: [1, 0, 0, 0],
                ids: [0; T],
            };
            for graph in [full, direct] {
                let w = s.witness(graph, &model, &[[0; 4]; T]);
                assert!(graph.outputs()[256].eval(&w)); // odd input
            }
            s.start = [0; 4];
            model.weights[0] = 0;
            s.pin = model.digest();
            for graph in [full, direct] {
                let w = s.witness(graph, &model, &[[0; 4]; T]);
                assert!(graph.outputs()[256].eval(&w)); // zero is not a sign
            }
        }
    }
}

pub(super) fn experiment() {
    let mut rng = XofRng::from_seed(random());
    let release = Release {
        weights: std::array::from_fn(|_| if rng.next_u64() & 1 == 0 { 1 } else { -1 }),
        salt: random(),
    };
    let start = [1, 3, 5, 7];
    let trace = reference(&release, start);
    let claim = Claim {
        pin: release.digest(),
        job: random(),
        start,
        ids: trace.each_ref().map(argmax),
    };
    let full = graph(Rule::Bounds);
    let p = Params::qrom_f();
    for rule in [Rule::Bounds, Rule::Direct, Rule::NoNorm, Rule::NoBounds] {
        let g = graph(rule);
        let mut trail = trace;
        let last = &mut trail[T - 1];
        let best = argmax(last) as usize;
        let low = last.iter().position(|&x| x < last[best]).unwrap();
        match rule {
            Rule::NoNorm => last[low] = 15,
            Rule::NoBounds => last.swap(best, low),
            _ => {}
        }
        let mut s = claim.clone();
        s.ids[T - 1] = argmax(last);
        let bad = matches!(rule, Rule::NoBounds | Rule::NoNorm);
        assert_eq!(s.ids != claim.ids, bad);
        let shape = Shape::new(&s.instance(&g), &p).unwrap();
        let w = s.witness(&g, &release, &trail);
        let t = Instant::now();
        let wire = prove(s.instance(&g), &p, w, random())
            .unwrap()
            .to_bytes(&shape, &p)
            .unwrap();
        let elapsed = t.elapsed().as_secs_f64() * 1e3;
        let t = Instant::now();
        assert!(s.check(&g, &wire));
        let verify_ms = t.elapsed().as_secs_f64() * 1e3;
        println!(
            "lossless steps={T} rule={rule:?} rows={} committed={} bytes={} prove_ms={elapsed:.3} verify_ms={verify_ms:.3}",
            g.rows().len(),
            shape.ell,
            wire.len()
        );
        if bad {
            assert!(!s.check(&full, &wire));
            let w = s.witness(&full, &release, &trail);
            assert_eq!(
                prove(s.instance(&full), &p, w, random()).unwrap_err(),
                panzk_voleith::VoleError::Witness
            );
        }
        if rule == Rule::Bounds {
            for k in 0..4 {
                let mut wrong = s.clone();
                match k {
                    0 => wrong.pin[0] ^= 1,
                    1 => wrong.job[0] ^= 1,
                    2 => wrong.start[0] ^= 2,
                    _ => wrong.ids[T - 1] ^= 1,
                }
                assert!(!wrong.check(&full, &wire));
            }
        }
    }
    differential(&full, &graph(Rule::Direct));
    println!(
        "PASS lossless differential=64 odd_and_zero_sign_rejected=true bounds_and_norm=true direct=true slack_and_permutation_controls=true"
    );
}
