//! Independently issue four scoped payment histories, link a diamond
//! and check the terminal decision without any issuer files.
use dsig_sheetpan::transition::{
    State,
    join::{Graph, Node, Source, pair},
};
use panzk_zkvm::sem_vm::{HashSpongeKind, SemVmProgram};
use panzk_zkvm::word_ivc::sem::{EndpointIvc, Frontier, Invocation};
use std::{env, fs, path::Path, time::Instant};

const BOOK: &[u8] = include_bytes!("../tests/sem_payment/payment.sembook");
const H: HashSpongeKind = HashSpongeKind::TurboShake12;
const LANES: usize = 4;

// Separate public test accounts. An edge authenticates a dependency,
// never a transfer of value from the preceding account.
fn root(i: usize, b: u64, r: u64, f: u64) -> State {
    H.hash64([0x4452475041590001, b, r, f, 17 + i as u64, 19, 23, 29])
}

struct Request {
    initial: Frontier,
    calls: Vec<(Invocation, State)>,
    final_value: Frontier,
}
fn request(i: usize, key: &EndpointIvc<'_>, history: State) -> Request {
    let initial = Frontier {
        root: root(i, 1000, 0, 0),
        history,
    };
    let (mut b, mut r, mut f) = (1000, 0, 0);
    let mut calls = vec![];
    for j in 0..LANES {
        let x = 17 + (i * LANES + j) as u64;
        let y = if i % 2 == 0 && j % 2 == 1 { 23 } else { 0 };
        let fees = 1 + u64::from(y != 0);
        b -= x + y + fees;
        r += x + y;
        f += fees;
        calls.push((
            Invocation {
                entry: usize::from(y != 0),
                args: [x, y],
            },
            root(i, b, r, f),
        ));
    }
    let final_value = key.extend(initial, &calls).unwrap();
    Request {
        initial,
        calls,
        final_value,
    }
}

fn produce(i: usize, req: &Request, key: &EndpointIvc<'_>, dest: &Path, detached: bool) {
    let (mut b, mut r, mut f) = (1000, 0, 0);
    let mut lanes = vec![];
    for (op, _) in &req.calls {
        lanes.push((*op, vec![b, r, f, 0, 17 + i as u64, 19, 23, 29]));
        let [a, c] = op.args;
        let fees = 1 + u64::from(c != 0);
        b -= a + c + fees;
        r += a + c;
        f += fees;
    }
    let mut start = req.initial;
    if detached {
        start.history[0] ^= 1;
    }
    let (end, proof) = key.append(start, None, &lanes, [i as u8; 32]).unwrap();
    if !detached {
        assert_eq!(end, req.final_value);
    }
    let raw = key.unframe(&proof).unwrap();
    fs::write(dest, raw).unwrap();
    println!("issued account={i} bytes={} detached={detached}", raw.len());
}

fn main() {
    let mut args: Vec<_> = env::args().collect();
    let packed = args.get(1).is_some_and(|v| v == "--packed");
    let bridge = args.get(1).is_some_and(|v| v == "--bridge");
    if packed || bridge {
        args.remove(1);
    }
    let width = if args.get(1).is_some_and(|v| v == "--seals") {
        args.remove(1);
        args.remove(1).parse::<usize>().unwrap()
    } else {
        4
    };
    assert!((2..=4).contains(&width));
    let action = args[1].as_str();
    let program = SemVmProgram::from_lean_book_bytes(BOOK)
        .unwrap()
        .with_hash_kind(H);
    let both = EndpointIvc::register(&program, &[0, 1], LANES).unwrap();
    let single = EndpointIvc::register(&program, &[0], LANES).unwrap();
    let keys = [&both, &single, &both, &single];
    if matches!(action, "pin" | "issue" | "detach") {
        let a = request(0, &both, [70, 9, 3, 1]);
        let b = request(1, &single, a.final_value.commitment());
        let c = request(2, &both, a.final_value.commitment());
        let d = request(
            3,
            &single,
            pair(b.final_value.commitment(), c.final_value.commitment()),
        );
        let cases = [&a, &b, &c, &d];
        let expected = match width {
            2 => b.final_value.commitment(),
            3 => d.initial.history,
            _ => d.final_value.commitment(),
        };
        if action == "pin" {
            let mut bytes = vec![];
            for state in [
                a.initial.commitment(),
                b.initial.root,
                c.initial.root,
                d.initial.root,
                expected,
            ] {
                bytes.extend(state.into_iter().flat_map(u64::to_le_bytes));
            }
            fs::write(&args[2], bytes).unwrap();
            return;
        }
        let i = args[2].parse::<usize>().unwrap();
        return produce(
            i,
            cases[i],
            keys[i],
            Path::new(&args[3]),
            action == "detach",
        );
    }
    let pin: [u8; 160] = fs::read(&args[2]).unwrap().try_into().unwrap();
    let read = |i: usize| -> State {
        core::array::from_fn(|j| {
            let offset = i * 32 + j * 8;
            u64::from_le_bytes(pin[offset..offset + 8].try_into().unwrap())
        })
    };
    let expected = read(4);
    use Source::{Literal as Pin, Node as Ref};
    let seal = |from| Node::Seal {
        from,
        steps: LANES as u64,
    };
    let nodes = [
        seal(Pin(read(0))),
        Node::Pair(Pin(read(1)), Ref(0)),
        seal(Ref(1)),
        Node::Pair(Pin(read(2)), Ref(0)),
        seal(Ref(3)),
        Node::Pair(Ref(2), Ref(4)),
        Node::Pair(Pin(read(3)), Ref(5)),
        seal(Ref(6)),
    ];
    let nodes = &nodes[..match width {
        2 => 3,
        3 => 6,
        _ => 8,
    }];
    let relations = keys.map(|k| k.relation());
    let relations = &relations[..width];
    fn plan<'a>(
        packed: bool,
        bridge: bool,
        rs: &[&'a dsig_sheetpan::transition::Transition],
        graph: &[Node],
    ) -> Result<Graph<'a>, dsig_sheetpan::StepError> {
        let key = Graph::with_keys(rs, graph)?;
        if bridge {
            key.bridge()
        } else if packed {
            key.packed()
        } else {
            Ok(key)
        }
    }
    let graph = plan(packed, bridge, relations, nodes).unwrap();
    let dest = Path::new(&args[3]);
    match action {
        "join" => {
            let parts: Vec<_> = args[4..].iter().map(|s| fs::read(s).unwrap()).collect();
            let refs: Vec<_> = parts.iter().map(Vec::as_slice).collect();
            let t = Instant::now();
            let (_, merged) = graph.prove(&refs, [31; 32]).unwrap();
            fs::write(dest, &merged).unwrap();
            println!(
                "joint bytes={} sealed={} proving={:?}",
                merged.len(),
                refs.iter().map(|v| v.len()).sum::<usize>(),
                t.elapsed()
            );
        }
        "verify" | "reject" => {
            let proof = fs::read(dest).unwrap();
            let t = Instant::now();
            let result = graph.verify(expected, &proof);
            if action == "reject" {
                let e = result.unwrap_err();
                assert!(matches!(e, dsig_sheetpan::StepError::Verifier(_)));
                println!("rejected {} {e:?}", dest.display());
                return;
            }
            result.unwrap();
            println!("cold decision bytes={} time={:?}", proof.len(), t.elapsed());
            if bridge {
                let replay = graph.inspect_bridge(expected, &proof).unwrap();
                assert_eq!(replay.folds.len(), 11);
                assert_eq!(replay.raw_queries.len(), 116);
                for offset in [1, 1 + 256 * 48] {
                    let mut changed = proof.clone();
                    changed[proof.len() - offset] ^= 1;
                    assert!(graph.verify(expected, &changed).is_err());
                }
                assert!(
                    plan(true, false, relations, nodes)
                        .unwrap()
                        .verify(expected, &proof)
                        .is_err()
                );
                let mut trace = vec![];
                for (a, b) in replay.folds {
                    for e in [a, b] {
                        for limb in e.0 {
                            trace.extend(limb.0.to_le_bytes());
                        }
                    }
                }
                for q in replay.raw_queries {
                    trace.extend(q.to_le_bytes());
                }
                trace.extend(replay.opening.to_bytes());
                fs::write(dest.with_extension("fibers"), trace).unwrap();
                println!(
                    "SDW1 packed GKR recording and 116-query transcript checked, changed canopies refused"
                );
            }
            let mut swapped = nodes.to_vec();
            if width == 2 {
                swapped[1] = Node::Pair(Ref(0), Pin(read(1)));
            } else {
                swapped[5] = Node::Pair(Ref(4), Ref(2));
            }
            assert!(
                plan(packed, bridge, relations, &swapped)
                    .unwrap()
                    .verify(expected, &proof)
                    .is_err()
            );
            assert!(
                plan(packed, bridge, &[single.relation(); 4][..width], nodes)
                    .unwrap()
                    .verify(expected, &proof)
                    .is_err()
            );
            let mut wrong = expected;
            wrong[0] ^= 1;
            assert!(graph.verify(wrong, &proof).is_err());
            let mut changed = proof.clone();
            changed[8] ^= 1;
            assert!(graph.verify(expected, &changed).is_err());
            assert!(graph.verify(expected, &proof[..proof.len() - 1]).is_err());
            let mut cyclic = nodes.to_vec();
            cyclic[1] = Node::Pair(Ref(2), Ref(0));
            assert!(plan(packed, bridge, relations, &cyclic).is_err());
            println!("order, key, expected tip, intermediate, length and cycle controls passed");
        }
        _ => panic!("expected pin, issue, join, verify, detach or reject"),
    }
}
