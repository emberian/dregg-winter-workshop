//! Closed-weight decision control for dsig-slab and PanZK.
//! cargo run --locked --release -p panzk-voleith --example sealed_decision
//! See docs/notes/sealed-decision.md. Public 64-byte input, private 8x8
//! ternary recurrent map and 8x8 ternary readout, one public winner.
//! Also proves a causal continuation of eight IDs. See docs/notes/trajectory-sealed.md.
use dsig_binfield::{BinTranscript, BinZkProfile};
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::{H0, pad, sha256 as hash};
use dsig_slab::Layout;
use dsig_slab::hidden::Coprocessor;
use dsig_slab::wiring::Wiring;
use dsig_slab::zk::{ZkSlabError, ZkSlabProver, ZkSlabVerifier};
use panzk_voleith::{Instance, Params, Proof, Shape, prove, verify};
use panzk_xorand::{Circuit, Lin, Row, XorAndCo, sha256, sha256_inputs, zk::MAX_GP_RETRIES};
use std::{io::Read, time::Instant};

const D: usize = 8;
const L: usize = 64;
const TAG: &[u8; 7] = b"TRITv01";
const PREFIX: usize = 7 + 16;
const NSHA: usize = 768;
const JOB: usize = 256;
const STEPS: usize = 8;

fn random<const N: usize>() -> [u8; N] {
    let mut data = [0; N];
    std::fs::File::open("/dev/urandom")
        .unwrap()
        .read_exact(&mut data)
        .unwrap();
    data
}
fn bits(data: &[u8]) -> Vec<bool> {
    data.iter()
        .flat_map(|&x| (0..8).map(move |i| x >> i & 1 != 0))
        .collect()
}
fn sha_input(byte: usize, bit: usize) -> usize {
    256 + 32 * (byte / 4) + 8 * (3 - byte % 4) + bit
}
struct Release {
    weights: [i8; 128],
    salt: [u8; 16],
}
impl Release {
    fn message(&self) -> Vec<u8> {
        let mut v = TAG.to_vec();
        v.extend(self.salt);
        for chunk in self.weights.chunks_exact(4) {
            let mut b = 0u8;
            for (i, w) in chunk.iter().enumerate() {
                b |= match w {
                    0 => 0,
                    1 => 1,
                    -1 => 2,
                    _ => panic!("bad trit"),
                } << (2 * i);
            }
            v.push(b);
        }
        v
    }
    fn digest(&self) -> [u8; 32] {
        hash(&self.message())
    }
    fn advance(&self, mut state: u8, query: &[u8]) -> u8 {
        for &v in query {
            let a = scores(&self.weights[..64], state ^ v);
            state = 0;
            for (i, s) in a.iter().enumerate() {
                state |= u8::from(*s >= 0) << i;
            }
        }
        state
    }
    fn eval(&self, query: &[u8]) -> [i8; D] {
        scores(&self.weights[64..], self.advance(0, query))
    }
    fn generate(&self, prompt: &[u8]) -> [u8; STEPS] {
        let mut h = self.advance(0, prompt);
        std::array::from_fn(|i| {
            let token = winner(scores(&self.weights[64..], h));
            if i + 1 < STEPS {
                h = self.advance(h, &[token]);
            }
            token
        })
    }
}
fn scores(w: &[i8], x: u8) -> [i8; D] {
    std::array::from_fn(|j| {
        (0..D)
            .map(|i| w[D * j + i] * if (x >> i) & 1 != 0 { 1 } else { -1 })
            .sum()
    })
}
fn winner(s: [i8; D]) -> u8 {
    (0..D).rev().max_by_key(|&i| s[i]).unwrap() as u8
}

struct Builder {
    inputs: usize,
    rows: Vec<Row>,
}
impl Builder {
    fn gate(&mut self, a: Lin, b: Lin, c: Lin) -> Lin {
        let out = (self.inputs + self.rows.len()) as u32;
        self.rows.push(Row { out, a, b, c });
        Lin::wire(out)
    }
    fn pin(&mut self, a: Lin) -> Lin {
        self.gate(Lin::zero(), Lin::zero(), a)
    }
    fn or(&mut self, a: &Lin, b: &Lin) -> Lin {
        self.gate(a.clone(), b.clone(), a.xor(b))
    }
    fn add(&mut self, a: &[Lin], b: &[Lin]) -> Vec<Lin> {
        let mut carry = Lin::zero();
        let mut result = Vec::new();
        for (x, y) in a.iter().zip(b) {
            result.push(x.xor(y).xor(&carry));
            carry = self.gate(x.xor(&carry), y.xor(&carry), carry);
        }
        result.push(carry);
        result
    }
    // Positive and negative indicator bits. Every weight is used both
    // by the model computation and by the release digest.
    fn score(&mut self, coeff: &[(Lin, Lin)], x: &[Lin]) -> Vec<Lin> {
        assert_eq!(coeff.len(), D);
        assert_eq!(x.len(), D);
        let mut terms = Vec::new();
        for ((pos, neg), bit) in coeff.iter().zip(x) {
            let swap = self.gate(pos.xor(neg), bit.clone(), Lin::zero());
            let plus = neg.xor(&swap);
            let minus = pos.xor(&swap);
            terms.push(vec![plus]);
            terms.push(vec![minus.xor(&Lin::one())]);
        }
        while terms.len() > 1 {
            terms = terms
                .chunks_exact(2)
                .map(|pair| self.add(&pair[0], &pair[1]))
                .collect();
        }
        terms.pop().unwrap() // 8 + signed dot in [0,16].
    }
    fn greater(&mut self, a: &[Lin], b: &[Lin]) -> Lin {
        // Higher differing bits supersede earlier ones, ties keep the lower ID.
        let mut gt = Lin::zero();
        for (x, y) in a.iter().zip(b) {
            gt = self.gate(x.xor(y), x.xor(&gt), gt);
        }
        gt
    }
    fn select(&mut self, choose: &Lin, left: &[Lin], right: &[Lin]) -> Vec<Lin> {
        left.iter()
            .zip(right)
            .map(|(x, y)| self.gate(choose.clone(), x.xor(y), y.clone()))
            .collect()
    }
}

fn registration(inputs: usize) -> (Builder, Vec<Lin>, Vec<(Lin, Lin)>) {
    let sha = sha256();
    assert_eq!(sha.inputs(), NSHA);
    let shift = |i: u32| {
        if (i as usize) < NSHA {
            i
        } else {
            i + (inputs - NSHA) as u32
        }
    };
    let lift = |x: &Lin| Lin {
        c: x.c,
        ws: x.ws.iter().copied().map(shift).collect(),
    };
    let mut b = Builder {
        inputs,
        rows: sha
            .rows()
            .iter()
            .map(|r| Row {
                out: shift(r.out),
                a: lift(&r.a),
                b: lift(&r.b),
                c: lift(&r.c),
            })
            .collect(),
    };
    let mut outputs: Vec<_> = sha.outputs().iter().map(lift).collect();
    let mut invalid = Lin::zero();
    let mut w = Vec::new();
    for j in 0..128 {
        let id = sha_input(PREFIX + j / 4, 2 * (j % 4)) as u32;
        let pair = (Lin::wire(id), Lin::wire(id + 1));
        let bad = b.gate(pair.0.clone(), pair.1.clone(), Lin::zero());
        invalid = b.or(&invalid, &bad);
        w.push(pair);
    }
    outputs.push(invalid);
    (b, outputs, w)
}

fn circuit(batch: usize, prompt: usize, steps: usize) -> Circuit {
    assert!((1..=8).contains(&batch));
    assert!((L..L + STEPS).contains(&prompt));
    assert!(steps == 1 || (batch == 1 && prompt == L && steps == STEPS));
    let per_job = prompt * D + JOB;
    let inputs = NSHA + per_job * batch;
    let (mut b, mut outputs, w) = registration(inputs);
    for job in 0..batch {
        let start = NSHA + job * per_job;
        let mut h = vec![Lin::zero(); D];
        for t in 0..prompt {
            let byte = std::array::from_fn(|i| Lin::wire((start + t * D + i) as u32));
            h = transition(&mut b, &w, &h, &byte);
        }
        for k in 0..steps {
            let id = readout(&mut b, &w, &h);
            outputs.extend_from_slice(&id);
            if k + 1 < steps {
                // Feed the actual pinned winner wires back as a zero-extended byte.
                let byte = std::array::from_fn(|i| id.get(i).cloned().unwrap_or_else(Lin::zero));
                h = transition(&mut b, &w, &h, &byte);
            }
        }
    }
    Circuit::from_rows(inputs, b.rows, outputs).unwrap()
}

fn transition(b: &mut Builder, w: &[(Lin, Lin)], h: &[Lin], byte: &[Lin; D]) -> Vec<Lin> {
    let x: Vec<_> = h.iter().zip(byte).map(|(v, bit)| v.xor(bit)).collect();
    w[..64]
        .chunks_exact(D)
        .map(|row| {
            let score = b.score(row, &x);
            b.or(&score[3], &score[4])
        })
        .collect()
}

fn readout(b: &mut Builder, w: &[(Lin, Lin)], h: &[Lin]) -> Vec<Lin> {
    let mut best = b.score(&w[64..72], h);
    let mut id = vec![Lin::zero(); 3];
    for j in 1..D {
        let next = b.score(&w[64 + j * D..72 + j * D], h);
        let take = b.greater(&next, &best);
        best = b.select(&take, &next, &best);
        let new_id: Vec<_> = (0..3).map(|i| Lin::constant((j >> i) & 1 != 0)).collect();
        id = b.select(&take, &new_id, &id);
    }
    id.into_iter().map(|v| b.pin(v)).collect()
}

#[derive(Clone)]
struct Request {
    query: Vec<u8>,
    job: [u8; 32],
    tokens: Vec<u8>,
}
#[derive(Clone)]
struct Statement {
    pin: [u8; 32],
    requests: Vec<Request>,
}

// The input callback ends at the last public bit. Any remaining
// graph inputs are private witness wires.
fn pinned_instance<'a>(
    graph: &'a Circuit,
    pin: &[u8; 32],
    inputs: impl FnOnce(&[u8; 64]) -> Vec<bool>,
    answers: Vec<bool>,
) -> Instance<'a> {
    // Fixed SHA initial state, format tag and padding. Salt, trits
    // and all internal wires remain private in both backends.
    let mut blank = [0u8; 55];
    blank[..TAG.len()].copy_from_slice(TAG);
    let mut public = vec![true; graph.inputs()];
    for byte in TAG.len()..blank.len() {
        for bit in 0..8 {
            public[sha_input(byte, bit)] = false;
        }
    }
    let fixed = inputs(&pad(&blank)[0])
        .into_iter()
        .enumerate()
        .filter(|(i, _)| public[*i])
        .map(|(i, x)| (i as u32, x))
        .collect();
    let mut expected = Vec::new();
    for word in pin.chunks_exact(4) {
        let v = u32::from_be_bytes(word.try_into().unwrap());
        for j in 0..32 {
            expected.push(v >> j & 1 != 0);
        }
    }
    expected.push(false);
    expected.extend(answers);
    assert_eq!(expected.len(), graph.outputs().len());
    let claims = graph.outputs().iter().cloned().zip(expected).collect();
    Instance {
        circuit: graph,
        fixed,
        claims,
    }
}

impl Statement {
    fn valid(&self, graph: &Circuit) -> bool {
        (1..=8).contains(&self.requests.len())
            && self.requests.iter().all(|req| {
                let len = req.query.len();
                let n = req.tokens.len();
                (L..L + STEPS).contains(&len)
                    && (n == 1 || (self.requests.len() == 1 && len == L && n == STEPS))
                    && graph.inputs() == NSHA + self.requests.len() * (len * D + JOB)
                    && graph.outputs().len() == 257 + self.requests.len() * n * 3
                    && req.tokens.iter().all(|&x| x < 8)
            })
    }
    fn inputs(&self, block: &[u8; 64]) -> Vec<bool> {
        let mut x = sha256_inputs(&H0, block);
        for req in &self.requests {
            x.extend(bits(&req.query));
            x.extend(bits(&req.job));
        }
        x
    }
    fn instance<'a>(&self, graph: &'a Circuit) -> Instance<'a> {
        assert!(self.valid(graph));
        let mut answers = Vec::new();
        for req in &self.requests {
            for &token in &req.tokens {
                answers.extend(bits(&[token]).into_iter().take(3));
            }
        }
        pinned_instance(graph, &self.pin, |block| self.inputs(block), answers)
    }
    fn witness(&self, graph: &Circuit, release: &Release) -> Vec<bool> {
        let msg = release.message();
        let block = pad(&msg);
        assert_eq!(block.len(), 1);
        let w = graph.eval(&self.inputs(&block[0]));
        assert!(
            self.instance(graph)
                .claims
                .iter()
                .all(|(l, v)| l.eval(&w) == *v)
        );
        w
    }
    fn transcript(&self, graph: &Circuit) -> BinTranscript {
        let mut bytes = b"epoch27/sealed-decision/slab/v1".to_vec();
        bytes.extend(graph.digest());
        bytes.extend(self.pin);
        for req in &self.requests {
            bytes.extend(&req.query);
            bytes.extend(req.job);
            bytes.extend(&req.tokens);
        }
        BinTranscript::new(&bytes)
    }
}

use dsig_binfield::wire::{Reader, Writer};
use dsig_slab::{hidden::HiddenProof, wiring::WiringProof, zk::ZkUniformOpening};
use panzk_xorand::XorAndHiddenProof;

struct Slab<'a> {
    g: &'a Circuit,
    layout: Layout,
    wiring: Wiring,
}
const PROFILE: BinZkProfile = BinZkProfile::Standard128;
const DOMAIN: &[u8] = b"sealed-decision/v1";
impl<'a> Slab<'a> {
    fn new(g: &'a Circuit, s: &Statement) -> Self {
        Self::from_instance(s.instance(g))
    }
    fn from_instance(inst: Instance<'a>) -> Self {
        let g = inst.circuit;
        let layout = Layout::new(&[("decision", g.segment_vars())]).unwrap();
        let co = XorAndCo::new(&layout, "decision", g).unwrap();
        let mut wiring = Wiring::default();
        for (i, bit) in inst.fixed {
            wiring.fix(co.position(&layout, i as usize), bit);
        }
        for (j, (_, bit)) in inst.claims.into_iter().enumerate() {
            wiring.fix(co.position(&layout, g.output_wire(j).unwrap()), bit);
        }
        Self { g, layout, wiring }
    }
    fn issue(&self, s: &Statement, w: &[bool]) -> Vec<u8> {
        let co = XorAndCo::new(&self.layout, "decision", self.g).unwrap();
        let mut data = vec![0; self.layout.words()];
        co.fill(&self.layout, w, &mut data);
        let shapes = [
            co.hidden_shape(&self.layout).mask_shape(),
            self.wiring.hidden_shape(&self.layout).mask_shape(),
        ];
        let mut rng = XofRng::from_seed(random());
        for _ in 0..MAX_GP_RETRIES {
            let mut t = s.transcript(self.g);
            let mut prover = ZkSlabProver::commit_uniform(
                self.layout.clone(),
                &data,
                &shapes,
                DOMAIN,
                PROFILE,
                &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain),
                &mut rng,
                &mut t,
            )
            .unwrap();
            let gate = prover.run_hidden(&co, &mut rng, &mut t).unwrap();
            let pins = prover.run_hidden(&self.wiring, &mut rng, &mut t).unwrap();
            let opening = match prover.open_uniform(&mut t) {
                Ok(o) => o,
                Err(ZkSlabError::GeneralPosition) => continue,
                Err(e) => panic!("open: {e:?}"),
            };
            let mut writer = Writer::new();
            let encoded = gate.to_bytes();
            writer.count(encoded.len());
            writer.part(&encoded);
            pins.write_with(&mut writer, &pins.inner().to_bytes());
            writer.part(&opening.to_bytes());
            return writer.finish();
        }
        panic!("general position retries exhausted")
    }
    fn check(&self, s: &Statement, wire: &[u8]) -> Option<()> {
        let mut reader = Reader::new(wire);
        let len = reader.count()?;
        let gate = XorAndHiddenProof::from_bytes(reader.part(len)?)?;
        let pins = HiddenProof::read_with(&mut reader, WiringProof::from_bytes)?;
        let opening = ZkUniformOpening::from_bytes(reader.rest())?;
        let co = XorAndCo::new(&self.layout, "decision", self.g).ok()?;
        let shapes = [
            co.hidden_shape(&self.layout).mask_shape(),
            self.wiring.hidden_shape(&self.layout).mask_shape(),
        ];
        let mut t = s.transcript(self.g);
        let mut v = ZkSlabVerifier::new_uniform(
            self.layout.clone(),
            &shapes,
            &opening,
            DOMAIN,
            PROFILE,
            &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain),
            &mut t,
        )
        .ok()?;
        v.run_hidden(&co, &gate, &mut t).ok()?;
        v.run_hidden(&self.wiring, &pins, &mut t).ok()?;
        v.finish_uniform(&opening, &mut t).ok()
    }
}

#[derive(Clone, Copy, Debug)]
enum Backend {
    Vole,
    Slab,
}
impl Backend {
    fn issue(self, g: &Circuit, s: &Statement, w: Vec<bool>) -> Vec<u8> {
        match self {
            Self::Vole => {
                let i = s.instance(g);
                let p = Params::qrom_f();
                let shape = Shape::new(&i, &p).unwrap();
                prove(i, &p, w, random())
                    .unwrap()
                    .to_bytes(&shape, &p)
                    .unwrap()
            }
            Self::Slab => Slab::new(g, s).issue(s, &w),
        }
    }
    fn check(self, g: &Circuit, s: &Statement, wire: &[u8]) -> bool {
        if !s.valid(g) {
            return false;
        }
        match self {
            Self::Vole => {
                let i = s.instance(g);
                let p = Params::qrom_f();
                let shape = Shape::new(&i, &p).unwrap();
                Proof::from_bytes(wire, &shape, &p)
                    .is_ok_and(|proof| verify(&i, &p, &proof).is_ok())
            }
            Self::Slab => Slab::new(g, s).check(s, wire).is_some(),
        }
    }
}

impl Statement {
    fn new(model: &Release, queries: &[[u8; L]]) -> Self {
        let requests = queries
            .iter()
            .map(|q| Request {
                query: q.to_vec(),
                job: random(),
                tokens: vec![winner(model.eval(q))],
            })
            .collect();
        Self {
            pin: model.digest(),
            requests,
        }
    }
}

fn reject_edits(backend: Backend, g: &Circuit, s: &Statement, wire: &[u8], alternate: [u8; 32]) {
    let mut wrong = s.clone();
    wrong.pin = alternate;
    assert!(!backend.check(g, &wrong, wire));
    for k in 0..3 {
        let mut altered = s.clone();
        let req = altered.requests.last_mut().unwrap();
        match k {
            0 => req.query[L - 1] ^= 1,
            1 => req.job[31] ^= 1,
            _ => req.tokens[0] ^= 1,
        }
        assert!(!backend.check(g, &altered, wire));
    }
    if s.requests.len() > 1 {
        let mut reordered = s.clone();
        reordered.requests.swap(0, 1);
        assert!(!backend.check(g, &reordered, wire));
    }
    let mut corrupted = wire.to_vec();
    corrupted[wire.len() / 2] ^= 1;
    assert!(!backend.check(g, s, &corrupted));
    assert!(!backend.check(g, s, &wire[..wire.len() - 1]));
    let mut extra = wire.to_vec();
    extra.push(0);
    assert!(!backend.check(g, s, &extra));
}

fn measure(graph: &Circuit, release: &Release, s: &Statement, other: &Release) {
    let batch = s.requests.len();
    let mut checksum = 0u64;
    let time = Instant::now();
    for _ in 0..512 {
        for q in &s.requests {
            checksum += u64::from(winner(
                std::hint::black_box(release).eval(std::hint::black_box(&q.query)),
            ));
        }
    }
    std::hint::black_box(checksum);
    let clear = time.elapsed().as_secs_f64() * 1e6 / 512.;
    let time = Instant::now();
    let w = s.witness(graph, release);
    let trace_us = time.elapsed().as_secs_f64() * 1e6;
    println!(
        "batch={batch} wires={} rows={} committed={} clear_us={clear:.3} witness_us={trace_us:.3}",
        graph.wires(),
        graph.rows().len(),
        Shape::new(&s.instance(graph), &Params::qrom_f())
            .unwrap()
            .ell
    );
    for backend in [Backend::Vole, Backend::Slab] {
        let mut previous = None;
        for rep in 0..3 {
            let t = Instant::now();
            let wire = backend.issue(graph, s, w.clone());
            let p = t.elapsed().as_secs_f64() * 1e3;
            let t = Instant::now();
            assert!(backend.check(graph, s, &wire));
            let v = t.elapsed().as_secs_f64() * 1e3;
            println!(
                "batch={batch} backend={backend:?} rep={rep} bytes={} prove_ms={p:.4} verify_ms={v:.4}",
                wire.len()
            );
            if let Some(prior) = previous {
                assert_ne!(wire, prior);
            }
            if rep == 0 {
                reject_edits(backend, graph, s, &wire, other.digest());
            }
            previous = Some(wire)
        }
        if batch == 1 {
            let other_stmt = Statement {
                pin: other.digest(),
                ..s.clone()
            };
            let alt = backend.issue(graph, &other_stmt, other_stmt.witness(graph, other));
            assert!(backend.check(graph, &other_stmt, &alt));
            assert!(!backend.check(graph, s, &alt));
        }
    }
}

// Entirely public synthetic family. The recurrence is identity on the
// XOR-mixed signs. Exactly one readout row has eight nonzero signs.
// Count distinguishable functions on the domain of valid requests.
fn answer_classes() {
    let mut partitions = vec![Vec::<u8>::new(); 256];
    let mut remaining = 256;
    let mut counts = vec![];
    for q in 0u8..=255 {
        let mut query = [0u8; L];
        query[L - 1] = q;
        for (i, profile) in partitions.iter_mut().enumerate() {
            let mut weights = [0i8; 128];
            for k in 0..D {
                weights[k * D + k] = 1;
                weights[64 + D + k] = if (i >> k) & 1 == 1 { 1 } else { -1 };
            }
            let answer = winner(
                Release {
                    weights,
                    salt: [0; 16],
                }
                .eval(&query),
            );
            assert_eq!(answer, u8::from((q ^ (i as u8)).count_ones() < 4));
            profile.push(answer);
        }
        let classes = partitions
            .iter()
            .collect::<std::collections::BTreeSet<_>>()
            .len();
        if (q as usize + 1).is_power_of_two() {
            counts.push((q as usize + 1, classes));
        }
        if classes == 256 {
            remaining = q as usize + 1;
            break;
        }
    }
    assert!(
        partitions
            .iter()
            .collect::<std::collections::BTreeSet<_>>()
            .len()
            == 256
    );
    println!("output_only_classes={counts:?} all_256_different_by_query={remaining}");
}

// Drive the actual gate graph through all final states of an identity
// recurrence. The two readouts always give the same winner. Include an
// exact zero sign test, an all-way tie and a malformed ternary code.
fn differential(graph: &Circuit, a: &Release, b: &Release) {
    let mut identity = a.weights;
    identity[..64].fill(0);
    for i in 0..D {
        identity[i * D + i] = 1;
    }
    let mut alternate = identity;
    alternate[64..].copy_from_slice(&b.weights[64..]);
    for weights in [identity, alternate] {
        let model = Release {
            weights,
            salt: random(),
        };
        for x in 0..=255u8 {
            let mut query = [0; L];
            query[L - 1] = x;
            let s = Statement::new(&model, &[query]);
            assert_eq!(s.requests[0].tokens[0], winner(scores(&weights[64..], x)));
            s.witness(graph, &model);
        }
    }
    let mut zero = Release {
        weights: [0; 128],
        salt: random(),
    };
    let tie = Statement::new(&zero, &[[0; L]]);
    assert_eq!(tie.requests[0].tokens[0], 0);
    tie.witness(graph, &zero);
    // Every recurrent dot is zero: thresholding at zero yields all +1.
    zero.weights[64 + 7 * D..].fill(1);
    let edge = Statement::new(&zero, &[[0; L]]);
    assert_eq!(edge.requests[0].tokens[0], 7);
    edge.witness(graph, &zero);
    let mut malformed = zero.message();
    malformed[PREFIX] |= 3;
    let bad = Statement {
        pin: hash(&malformed),
        ..edge
    };
    let assignments = graph.eval(&bad.inputs(&pad(&malformed)[0]));
    let claims = bad.instance(graph).claims;
    assert!(
        claims[..256]
            .iter()
            .all(|(f, y)| f.eval(&assignments) == *y)
    );
    assert_ne!(claims[256].0.eval(&assignments), claims[256].1);
    assert_eq!(
        prove(
            bad.instance(graph),
            &Params::qrom_f(),
            assignments,
            random()
        )
        .unwrap_err(),
        panzk_voleith::VoleError::Witness
    );
    println!("differential_states=512 tie=true zero_threshold=true invalid_trit_rejected=true");
}

#[path = "sealed_decision/trajectory.rs"]
mod trajectory;

#[path = "sealed_decision/lossless.rs"]
mod lossless;

#[path = "sealed_decision/equilibrium.rs"]
mod equilibrium;

fn main() {
    if std::env::args().nth(1).as_deref() == Some("--bonsai-equilibrium") {
        if let Err(e) = equilibrium::bonsai::main() {
            eprintln!("rejected: {e}");
            std::process::exit(1);
        }
        return;
    }
    if std::env::args().nth(1).as_deref() == Some("--equilibrium-block") {
        return equilibrium::block_experiment();
    }
    if std::env::args().nth(1).as_deref() == Some("--equilibrium") {
        return equilibrium::experiment();
    }
    if std::env::args().nth(1).as_deref() == Some("--lossless") {
        return lossless::experiment();
    }
    // The two models differ only in the first column of the readout.
    // The difference adds one common offset to *all* scores for any state.
    let mut rng = XofRng::from_seed(random());
    let mut weights = std::array::from_fn(|_| (rng.next_u64() % 3) as i8 - 1);
    for j in 0..D {
        weights[64 + D * j] = -(j as i8 % 2);
    }
    let release = Release {
        weights,
        salt: random(),
    };
    for j in 0..D {
        weights[64 + D * j] += 1;
    }
    let other = Release {
        weights,
        salt: random(),
    };
    assert_ne!(release.digest(), other.digest());
    for h in 0u8..=255 {
        let a = scores(&release.weights[64..], h);
        let b = scores(&other.weights[64..], h);
        assert_eq!(winner(a), winner(b));
        for i in 0..D {
            assert_eq!(b[i] - a[i], if h & 1 == 1 { 1 } else { -1 })
        }
    }
    let queries: [[u8; L]; 8] = std::array::from_fn(|_| random());
    for batch in [1, 8] {
        let g = circuit(batch, L, 1);
        let s = Statement::new(&release, &queries[..batch]);
        for req in &s.requests {
            assert_eq!(req.tokens[0], winner(other.eval(&req.query)));
        }
        measure(&g, &release, &s, &other);
        if batch == 1 {
            differential(&g, &release, &other);
        }
    }
    answer_classes();
    trajectory::experiment();
    println!(
        "PASS all_state_equal_winners=256 distinct_score_vectors=256 fresh_proofs=true altered_pin_input_job_winner_proof_rejected=true"
    );
}
