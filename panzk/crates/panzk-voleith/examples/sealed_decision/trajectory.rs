//! Same prompt, job, pin and eight claimed IDs in both protocols. Only the
//! verifier decides whether to expect a whole continuation or separate proofs.
use super::*;

fn prefix(s: &Statement, i: usize) -> Statement {
    let req = &s.requests[0];
    let mut query = req.query.clone();
    query.extend_from_slice(&req.tokens[..i]);
    Statement {
        pin: s.pin,
        requests: vec![Request {
            query,
            job: req.job,
            tokens: vec![req.tokens[i]],
        }],
    }
}

// Choose a diagnostic fixture where both removing and crossing the first
// two feedback bytes change the third decision. No selection on proof coins.
fn fixture() -> (Release, Statement) {
    let mut rng = XofRng::from_seed(random());
    loop {
        let model = Release {
            weights: std::array::from_fn(|_| (rng.next_u64() % 3) as i8 - 1),
            salt: random(),
        };
        let prompt = random::<L>();
        let tokens = model.generate(&prompt);
        let [a, b, c, ..] = tokens;
        let mut crossed = prompt.to_vec();
        crossed.extend([b, a]);
        let mut omitted = prompt.to_vec();
        omitted.push(b);
        if c != winner(model.eval(&crossed)) && c != winner(model.eval(&omitted)) {
            let s = Statement {
                pin: model.digest(),
                requests: vec![Request {
                    query: prompt.to_vec(),
                    job: random(),
                    tokens: tokens.to_vec(),
                }],
            };
            return (model, s);
        }
    }
}

// Cut feedback from ID 1 to the third decision, keeping the row count
// and outputs fixed. Hardwiring its observed value even preserves every
// claim on this fixture. Crossing to ID 0 instead can change the suffix.
fn miswired(graph: &Circuit, observed: u8, cross: bool) -> Circuit {
    let id_wire = |t: usize, bit: usize| graph.output_wire(257 + 3 * t + bit).unwrap() as u32;
    let mut rows = graph.rows().to_vec();
    for row in &mut rows {
        for form in [&mut row.a, &mut row.b, &mut row.c] {
            for bit in 0..3 {
                let old = id_wire(1, bit);
                if form.ws.contains(&old) {
                    let replacement = if cross {
                        Lin::wire(id_wire(0, bit))
                    } else {
                        Lin::constant(observed >> bit & 1 != 0)
                    };
                    *form = form.xor(&Lin::wire(old)).xor(&replacement);
                }
            }
        }
    }
    let altered = Circuit::from_rows(graph.inputs(), rows, graph.outputs().to_vec()).unwrap();
    assert_ne!(graph.digest(), altered.digest());
    altered
}

fn control(
    backend: Backend,
    model: &Release,
    s: &Statement,
    graph: &Circuit,
    wire: &[u8],
    singles: &[Circuit],
) {
    reject_edits(backend, graph, s, wire, random());
    for i in 1..STEPS {
        let mut wrong = s.clone();
        wrong.requests[0].tokens[i] ^= 1;
        assert!(!backend.check(graph, &wrong, wire));
    }
    for edit in 0..4 {
        let mut wrong = s.clone();
        let ids = &mut wrong.requests[0].tokens;
        match edit {
            0 => {
                ids.pop();
            }
            1 => ids.push(0),
            2 => ids[1] |= 8,
            _ => ids.swap(0, 1),
        }
        assert!(!backend.check(graph, &wrong, wire));
    }
    for cross in [false, true] {
        let mut test = s.clone();
        let req = &mut test.requests[0];
        let altered = miswired(graph, req.tokens[1], cross);
        if cross {
            let mut history = req.query.clone();
            history.extend([req.tokens[0]; 2]);
            req.tokens[2..].copy_from_slice(&model.generate(&history)[..STEPS - 2]);
        }
        let receipt = backend.issue(&altered, &test, test.witness(&altered, model));
        assert!(backend.check(&altered, &test, &receipt));
        assert!(!backend.check(graph, &test, &receipt));
        assert!(!backend.check(&altered, s, wire));
    }
    // Genuine receipts on two wrong histories verify in isolation. Neither
    // can occupy slot 2, whose input is reconstructed from the claimed IDs.
    let expected = prefix(s, 2);
    for omit in [false, true] {
        let mut wrong = expected.clone();
        let req = &mut wrong.requests[0];
        if omit {
            req.query.remove(L);
        } else {
            req.query.swap(L, L + 1);
        }
        let alt = winner(model.eval(&req.query));
        assert_ne!(alt, req.tokens[0]);
        req.tokens[0] = alt;
        let g = &singles[req.query.len() - L];
        let receipt = backend.issue(g, &wrong, wrong.witness(g, model));
        assert!(backend.check(g, &wrong, &receipt));
        assert!(!backend.check(&singles[2], &expected, &receipt));

        // Even with this alternative *answer*, the wrong history fails.
        let mut spliced = s.clone();
        spliced.requests[0].tokens[2] = alt;
        assert!(!backend.check(&singles[2], &prefix(&spliced, 2), &receipt));
        let w = graph.eval(&s.inputs(&pad(&model.message())[0]));
        assert!(
            spliced
                .instance(graph)
                .claims
                .iter()
                .any(|(l, bit)| l.eval(&w) != *bit)
        );
    }
}

fn measure_plan(
    backend: Backend,
    rep: usize,
    model: &Release,
    s: &Statement,
    graphs: &[Circuit],
) -> Vec<Vec<u8>> {
    let statement = |i| {
        if graphs.len() == 1 {
            s.clone()
        } else {
            prefix(s, i)
        }
    };
    let mut trace = 0.;
    let mut issue = 0.;
    let mut check = 0.;
    let mut receipts = Vec::new();
    for (i, graph) in graphs.iter().enumerate() {
        let t = Instant::now();
        let claim = statement(i);
        let w = claim.witness(graph, model);
        trace += t.elapsed().as_secs_f64() * 1e3;
        let t = Instant::now();
        let wire = backend.issue(graph, &claim, w);
        issue += t.elapsed().as_secs_f64() * 1e3;
        let t = Instant::now();
        assert!(backend.check(graph, &statement(i), &wire));
        check += t.elapsed().as_secs_f64() * 1e3;
        receipts.push(wire);
    }
    let bytes: usize = receipts.iter().map(Vec::len).sum();
    let proofs = graphs.len();
    println!(
        "trajectory={STEPS} backend={backend:?} rep={rep} proofs={proofs} bytes={bytes} witness_ms={trace:.4} prove_ms={issue:.4} verify_ms={check:.4}"
    );
    receipts
}

pub(super) fn experiment() {
    let (model, s) = fixture();
    let chain = [circuit(1, L, STEPS)];
    let singles: Vec<_> = (0..STEPS).map(|i| circuit(1, L + i, 1)).collect();
    for i in 0..STEPS {
        let req = &prefix(&s, i).requests[0];
        assert_eq!(req.tokens[0], winner(model.eval(&req.query)));
    }
    for graphs in [&chain[..], &singles[..]] {
        let rows: usize = graphs.iter().map(|g| g.rows().len()).sum();
        let t = Instant::now();
        for _ in 0..512 {
            let m = std::hint::black_box(&model);
            let prompt = std::hint::black_box(&s.requests[0].query);
            let tokens = if graphs.len() == 1 {
                m.generate(prompt)
            } else {
                let mut q = prompt.clone();
                std::array::from_fn(|_| {
                    let id = winner(m.eval(&q));
                    q.push(id);
                    id
                })
            };
            std::hint::black_box(tokens);
        }
        let clear = t.elapsed().as_secs_f64() * 1e6 / 512.;
        println!(
            "trajectory={STEPS} proofs={} rows={rows} clear_us={clear:.4}",
            graphs.len()
        );
    }
    for backend in [Backend::Vole, Backend::Slab] {
        let mut prior: Option<Vec<u8>> = None;
        for rep in 0..3 {
            let mut plans = [&chain[..], &singles[..]];
            if rep % 2 != 0 {
                plans.reverse();
            }
            for graphs in plans {
                let wires = measure_plan(backend, rep, &model, &s, graphs);
                if graphs.len() == 1 {
                    let wire = wires.into_iter().next().unwrap();
                    if let Some(previous) = prior {
                        assert_ne!(wire, previous);
                        if matches!(backend, Backend::Vole) {
                            assert_eq!(wire.len(), previous.len());
                        }
                    }
                    prior = Some(wire);
                }
            }
        }
        control(
            backend,
            &model,
            &s,
            &chain[0],
            prior.as_ref().unwrap(),
            &singles,
        );
    }
    println!(
        "PASS trajectory prefixes=8 omitted_and_crossed_history_rejected=true altered_feedback_graph_rejected=true all_positions_bound=true"
    );
}
